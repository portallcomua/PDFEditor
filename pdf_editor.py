import os
import sys
import math
import io
import json
import re
import threading
import urllib.request
import webbrowser
import tkinter as tk
from tkinter import filedialog, simpledialog, messagebox, colorchooser, ttk


APP_VERSION = "1.0.1"
GITHUB_RELEASE_API = "https://api.github.com/repos/portallcomua/PDFEditor/releases/latest"


def check_for_updates(root):
    try:
        request = urllib.request.Request(
            GITHUB_RELEASE_API,
            headers={"Accept": "application/vnd.github+json", "User-Agent": "PDFEditor-Updater"},
        )
        with urllib.request.urlopen(request, timeout=8) as response:
            release = json.loads(response.read().decode("utf-8"))
        latest = str(release.get("tag_name", "")).lstrip("vV")
        latest_parts = tuple(int(x) for x in re.findall(r"\d+", latest))
        current_parts = tuple(int(x) for x in re.findall(r"\d+", APP_VERSION))
        if latest_parts > current_parts:
            url = str(release.get("html_url") or "https://github.com/portallcomua/PDFEditor/releases/latest")
            def ask_user():
                if messagebox.askyesno("PDF Editor", f"Доступна нова версія {latest}. Встановлена версія: {APP_VERSION}. Відкрити сторінку оновлення?"):
                    webbrowser.open(url)
            root.after(0, ask_user)
    except Exception:
        # Update checks must not block application startup.
        pass



from PIL import Image, ImageDraw, ImageFont, ImageTk
import pymupdf as fitz

try:
    from rapidocr_onnxruntime import RapidOCR

    OCR_AVAILABLE = True
except ImportError:
    OCR_AVAILABLE = False


def resource_path(relative_path):
    try:
        base_path = sys._MEIPASS
    except Exception:
        base_path = os.path.abspath(".")

    return os.path.join(base_path, relative_path)


SYSTEM_FONTS = {
    "Arial": "C:/Windows/Fonts/arial.ttf",
    "Times New Roman": "C:/Windows/Fonts/times.ttf",
    "Calibri": "C:/Windows/Fonts/calibri.ttf",
    "Courier New": "C:/Windows/Fonts/cour.ttf",
    "Segoe UI": "C:/Windows/Fonts/segoeui.ttf",
}


class CanvasObject:
    def __init__(
        self,
        obj_type,
        x,
        y,
        w,
        h,
        angle=0,
        text="",
        font_name="Arial",
        font_size=18,
        color="#000000",
        image=None,
        remove_bg=False,
    ):
        self.type = obj_type  # "text", "rect" або "image"
        self.x = x            # Центр X у координатах PDF
        self.y = y            # Центр Y у координатах PDF
        self.w = w            # Ширина у координатах PDF
        self.h = h            # Висота у координатах PDF
        self.angle = angle    # Кут повороту в градусах
        self.text = text
        self.font_name = font_name
        self.font_size = font_size
        self.color = color
        self.orig_image = image
        self.remove_bg = remove_bg
        self.tk_img = None

    def get_processed_pil(self, scale=1.0):
        w_px = max(4, int(self.w * scale))
        h_px = max(4, int(self.h * scale))

        if self.type == "rect":
            if self.color == "erase":
                img = Image.new("RGBA", (w_px, h_px), (255, 255, 255, 255))
            else:
                img = Image.new("RGBA", (w_px, h_px), self.color)

            return img.rotate(
                -self.angle,
                expand=True,
                resample=Image.BICUBIC,
            )

        if self.type == "image" and self.orig_image:
            img = self.orig_image.copy().convert("RGBA")

            if self.remove_bg:
                new_data = []

                for item in img.getdata():
                    # Прибираємо світлий або білий фон.
                    if item[0] > 215 and item[1] > 215 and item[2] > 215:
                        new_data.append((255, 255, 255, 0))
                    else:
                        new_data.append(item)

                img.putdata(new_data)

            img = img.resize((w_px, h_px), Image.LANCZOS)
            return img.rotate(
                -self.angle,
                expand=True,
                resample=Image.BICUBIC,
            )

        if self.type == "text":
            font_path = SYSTEM_FONTS.get(
                self.font_name,
                "C:/Windows/Fonts/arial.ttf",
            )
            scaled_font_size = max(6, int(self.font_size * scale))

            try:
                font = ImageFont.truetype(font_path, scaled_font_size)
            except Exception:
                font = ImageFont.load_default()

            dummy = Image.new("RGBA", (10, 10))
            draw = ImageDraw.Draw(dummy)
            bbox = draw.multiline_textbbox((0, 0), self.text, font=font)

            tw = max(10, bbox[2] - bbox[0] + 8)
            th = max(10, bbox[3] - bbox[1] + 8)

            self.w = tw / scale
            self.h = th / scale

            img = Image.new("RGBA", (tw, th), (0, 0, 0, 0))
            draw = ImageDraw.Draw(img)
            draw.multiline_text(
                (4 - bbox[0], 4 - bbox[1]),
                self.text,
                font=font,
                fill=self.color,
            )

            return img.rotate(
                -self.angle,
                expand=True,
                resample=Image.BICUBIC,
            )

        return Image.new("RGBA", (10, 10), (0, 0, 0, 0))


class AdvancedPDFEditor:
    def __init__(self, root):
        self.root = root
        self.root.title("PDF Editor — UAServer")
        self.root.geometry("1360x900")
        self.root.minsize(980, 680)
        self.root.configure(bg="#f3f6fa")

        try:
            self.root.iconbitmap(resource_path("icon.ico"))
        except Exception:
            pass

        self.doc = None
        self.current_page = 0
        self.zoom = 1.2
        self.page_objects = {}  # {номер_сторінки: [CanvasObject, ...]}
        self.selected_obj = None
        self.mode = "select"    # select, draw, add_rect
        self.drag_action = None
        self.drag_start = (0, 0)
        self.orig_state = None
        self.temp_rect = None
        self.last_draw = None
        self.ocr_engine = None
        self.text_edits = {}
        self.source_path = None

        self._build_ui()

    def _build_ui(self):
        # Верхня панель файлів і сторінок.
        top_bar = tk.Frame(self.root, bg="#dcdcdc", pady=4)
        top_bar.pack(side=tk.TOP, fill=tk.X)

        tk.Button(
            top_bar,
            text="📂 Відкрити",
            command=self.open_pdf,
        ).pack(side=tk.LEFT, padx=3)

        tk.Button(
            top_bar,
            text="💾 Зберегти PDF",
            command=self.save_pdf,
            bg="#c8e6c9",
        ).pack(side=tk.LEFT, padx=3)

        tk.Button(
            top_bar,
            text="◀",
            command=self.prev_page,
        ).pack(side=tk.LEFT, padx=(12, 2))

        self.page_label = tk.Label(
            top_bar,
            text="0 / 0",
            bg="#dcdcdc",
            width=8,
        )
        self.page_label.pack(side=tk.LEFT)

        tk.Button(
            top_bar,
            text="▶",
            command=self.next_page,
        ).pack(side=tk.LEFT, padx=(2, 12))

        tk.Button(
            top_bar,
            text="➕ Додати PDF",
            command=self.merge_pdf,
        ).pack(side=tk.LEFT, padx=3)

        tk.Button(
            top_bar,
            text="🗑 Видалити сторінку",
            command=self.delete_page,
        ).pack(side=tk.LEFT, padx=3)

        tk.Button(
            top_bar,
            text="🔍 Розпізнати текст (OCR)",
            command=self.run_ocr_page,
            bg="#fff9c4",
        ).pack(side=tk.LEFT, padx=10)

        # Панель інструментів.
        tool_bar = tk.Frame(self.root, bg="#eeeeee", pady=4)
        tool_bar.pack(side=tk.TOP, fill=tk.X)

        tk.Button(
            tool_bar,
            text="👆 Вибір / Рух",
            command=lambda: self.set_mode("select"),
        ).pack(side=tk.LEFT, padx=3)

        tk.Button(
            tool_bar,
            text="🔤 Додати текст",
            command=self.add_text_dialog,
        ).pack(side=tk.LEFT, padx=3)

        tk.Button(
            tool_bar,
            text="⬜ Замалювати",
            command=lambda: self.set_mode("add_rect"),
        ).pack(side=tk.LEFT, padx=3)

        tk.Button(
            tool_bar,
            text="🖼 Додати картинку",
            command=self.add_image_dialog,
        ).pack(side=tk.LEFT, padx=3)

        tk.Button(
            tool_bar,
            text="✏️ Олівець",
            command=lambda: self.set_mode("draw"),
        ).pack(side=tk.LEFT, padx=3)

        # Панель властивостей вибраного об'єкта.
        self.prop_bar = tk.Frame(self.root, bg="#e3f2fd", pady=4)
        self.prop_bar.pack(side=tk.TOP, fill=tk.X)

        tk.Label(
            self.prop_bar,
            text="Властивості:",
            bg="#e3f2fd",
            font=("Arial", 9, "bold"),
        ).pack(side=tk.LEFT, padx=5)

        self.font_var = tk.StringVar(value="Arial")
        self.font_box = ttk.Combobox(
            self.prop_bar,
            textvariable=self.font_var,
            values=list(SYSTEM_FONTS.keys()),
            width=14,
            state="readonly",
        )
        self.font_box.pack(side=tk.LEFT, padx=3)
        self.font_box.bind(
            "<<ComboboxSelected>>",
            self.update_selected_props,
        )

        tk.Label(
            self.prop_bar,
            text="Розмір:",
            bg="#e3f2fd",
        ).pack(side=tk.LEFT, padx=(6, 2))

        self.size_var = tk.IntVar(value=18)
        self.size_spin = tk.Spinbox(
            self.prop_bar,
            from_=6,
            to=150,
            textvariable=self.size_var,
            width=4,
            command=self.update_selected_props,
        )
        self.size_spin.pack(side=tk.LEFT, padx=2)
        self.size_spin.bind("<Return>", self.update_selected_props)

        tk.Button(
            self.prop_bar,
            text="🎨 Колір",
            command=self.pick_color,
        ).pack(side=tk.LEFT, padx=4)

        tk.Button(
            self.prop_bar,
            text="🧹 Затерти (білий)",
            command=self.set_erase_color,
        ).pack(side=tk.LEFT, padx=3)

        self.bg_var = tk.BooleanVar(value=False)
        self.bg_check = tk.Checkbutton(
            self.prop_bar,
            text="Прибрати фон картинки",
            variable=self.bg_var,
            bg="#e3f2fd",
            command=self.update_selected_props,
        )
        self.bg_check.pack(side=tk.LEFT, padx=6)

        tk.Button(
            self.prop_bar,
            text="✏️ Змінити текст",
            command=self.edit_selected_text,
        ).pack(side=tk.LEFT, padx=4)

        tk.Button(
            self.prop_bar,
            text="❌ Видалити об'єкт",
            command=self.delete_selected,
            bg="#ffcdd2",
        ).pack(side=tk.RIGHT, padx=6)

        # Полотно.
        self.canvas_frame = tk.Frame(self.root)
        self.canvas_frame.pack(fill=tk.BOTH, expand=True)

        self.v_scroll = tk.Scrollbar(
            self.canvas_frame,
            orient=tk.VERTICAL,
        )
        self.v_scroll.pack(side=tk.RIGHT, fill=tk.Y)

        self.h_scroll = tk.Scrollbar(
            self.canvas_frame,
            orient=tk.HORIZONTAL,
        )
        self.h_scroll.pack(side=tk.BOTTOM, fill=tk.X)

        self.canvas = tk.Canvas(
            self.canvas_frame,
            bg="#555555",
            yscrollcommand=self.v_scroll.set,
            xscrollcommand=self.h_scroll.set,
        )
        self.canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

        self.v_scroll.config(command=self.canvas.yview)
        self.h_scroll.config(command=self.canvas.xview)

        self.canvas.bind("<ButtonPress-1>", self.on_mouse_down)
        self.canvas.bind("<B1-Motion>", self.on_mouse_move)
        self.canvas.bind("<ButtonRelease-1>", self.on_mouse_up)
        self.canvas.bind("<Double-Button-1>", self.edit_pdf_text_at_event)
        self.root.bind("<Control-s>", lambda event: self.save_pdf())
        self.root.bind(
            "<Delete>",
            lambda event: self.delete_selected(),
        )

    def set_mode(self, mode):
        self.mode = mode

        if mode != "select":
            self.selected_obj = None
            self.redraw_objects()

    def open_pdf(self):
        path = filedialog.askopenfilename(
            filetypes=[("PDF файли", "*.pdf")],
        )

        if path:
            if self.doc:
                self.doc.close()
            self.doc = fitz.open(path)
            self.source_path = path
            self.text_edits = {}
            self.current_page = 0
            self.page_objects = {
                i: [] for i in range(len(self.doc))
            }
            self.selected_obj = None
            self.render_page()

    def render_page(self):
        if not self.doc or len(self.doc) == 0:
            self.canvas.delete("all")
            self.page_label.config(text="0 / 0")
            return

        page = self.doc[self.current_page]
        pix = page.get_pixmap(
            matrix=fitz.Matrix(self.zoom, self.zoom),
        )

        self.bg_tk_img = tk.PhotoImage(data=pix.tobytes("ppm"))

        self.canvas.delete("all")
        self.canvas.create_image(
            0,
            0,
            anchor=tk.NW,
            image=self.bg_tk_img,
            tags="bg",
        )
        self.canvas.config(
            scrollregion=(0, 0, pix.width, pix.height),
        )

        self.page_label.config(
            text=f"{self.current_page + 1} / {len(self.doc)}",
        )
        self.redraw_objects()

    def redraw_objects(self):
        self.canvas.delete("obj")
        self.canvas.delete("ui")

        objs = self.page_objects.get(self.current_page, [])

        for obj in objs:
            pil_img = obj.get_processed_pil(scale=self.zoom)
            obj.tk_img = ImageTk.PhotoImage(pil_img)

            cx = obj.x * self.zoom
            cy = obj.y * self.zoom

            self.canvas.create_image(
                cx,
                cy,
                image=obj.tk_img,
                tags="obj",
            )

        if self.selected_obj and self.selected_obj in objs:
            self._draw_selection_handles(self.selected_obj)

    def _rotate_pt(self, px, py, cx, cy, angle_deg):
        rad = math.radians(angle_deg)
        dx = px - cx
        dy = py - cy

        rx = cx + dx * math.cos(rad) - dy * math.sin(rad)
        ry = cy + dx * math.sin(rad) + dy * math.cos(rad)

        return rx, ry

    def _get_handles(self, obj):
        cx = obj.x * self.zoom
        cy = obj.y * self.zoom
        hw = (obj.w * self.zoom) / 2
        hh = (obj.h * self.zoom) / 2

        pts = {
            "nw": (-hw, -hh),
            "n": (0, -hh),
            "ne": (hw, -hh),
            "e": (hw, 0),
            "se": (hw, hh),
            "s": (0, hh),
            "sw": (-hw, hh),
            "w": (-hw, 0),
            "rot": (0, -hh - 28),
        }

        result = {}

        for key, (dx, dy) in pts.items():
            result[key] = self._rotate_pt(
                cx + dx,
                cy + dy,
                cx,
                cy,
                obj.angle,
            )

        return result

    def _draw_selection_handles(self, obj):
        handles = self._get_handles(obj)
        corners = [
            handles["nw"],
            handles["ne"],
            handles["se"],
            handles["sw"],
        ]
        poly_coords = [
            coord
            for point in corners
            for coord in point
        ]

        self.canvas.create_polygon(
            poly_coords,
            outline="#1976d2",
            fill="",
            width=2,
            dash=(4, 2),
            tags="ui",
        )

        self.canvas.create_line(
            handles["n"][0],
            handles["n"][1],
            handles["rot"][0],
            handles["rot"][1],
            fill="#1976d2",
            width=2,
            tags="ui",
        )

        for key, (hx, hy) in handles.items():
            color = "#ff5722" if key == "rot" else "#ffffff"
            radius = 6 if key == "rot" else 5

            self.canvas.create_oval(
                hx - radius,
                hy - radius,
                hx + radius,
                hy + radius,
                fill=color,
                outline="#1976d2",
                width=2,
                tags="ui",
            )

    def edit_pdf_text_at_event(self, event):
        """Double-click a real PDF text span and replace its text content."""
        if not self.doc or self.mode != "select":
            return
        page = self.doc[self.current_page]
        px = self.canvas.canvasx(event.x) / self.zoom
        py = self.canvas.canvasy(event.y) / self.zoom
        point = fitz.Point(px, py)
        candidates = []
        try:
            data = page.get_text("dict")
            for block in data.get("blocks", []):
                for line in block.get("lines", []):
                    for span in line.get("spans", []):
                        text = span.get("text", "").strip()
                        if not text:
                            continue
                        rect = fitz.Rect(span.get("bbox", (0, 0, 0, 0)))
                        if (rect + (-2, -2, 2, 2)).contains(point):
                            candidates.append((rect, span))
        except Exception as exc:
            messagebox.showerror("PDF Editor", f"Не вдалося прочитати текст сторінки: {exc}")
            return
        if not candidates:
            return
        rect, span = min(candidates, key=lambda item: item[0].get_area())
        original = span.get("text", "")
        replacement = simpledialog.askstring(
            "Редагування тексту PDF", "Новий текст:", initialvalue=original,
        )
        if replacement is None or replacement == original:
            return
        color_int = int(span.get("color", 0))
        color = (
            ((color_int >> 16) & 255) / 255,
            ((color_int >> 8) & 255) / 255,
            (color_int & 255) / 255,
        )
        font_name = str(span.get("font", "")).lower()
        if "times" in font_name:
            base_font = "tiro"
        elif "courier" in font_name or "mono" in font_name:
            base_font = "cour"
        else:
            base_font = "helv"
        edit = (rect, original, replacement, base_font, float(span.get("size", 11)), color)
        page_edits = self.text_edits.setdefault(self.current_page, [])
        page_edits[:] = [
            existing for existing in page_edits
            if not fitz.Rect(existing[0]).intersects(rect)
        ]
        page_edits.append(edit)
        messagebox.showinfo(
            "Текст позначено",
            "Заміна буде застосована під час збереження PDF. "
            "Зображення та векторна графіка зберігаються; "
            "складні фони під текстом можуть потребувати ручного відновлення.",
        )

    def add_text_dialog(self):
        if not self.doc:
            return

        text = simpledialog.askstring(
            "Новий текст",
            "Введіть текст:",
        )

        if text:
            obj = CanvasObject(
                "text",
                200,
                200,
                100,
                30,
                text=text,
                font_name=self.font_var.get(),
                font_size=self.size_var.get(),
            )
            self.page_objects[self.current_page].append(obj)
            self.select_object(obj)
            self.set_mode("select")

    def add_image_dialog(self):
        if not self.doc:
            return

        path = filedialog.askopenfilename(
            title="Оберіть зображення",
            filetypes=[
                ("Зображення", "*.png *.jpg *.jpeg *.bmp"),
            ],
        )

        if path:
            img = Image.open(path)
            aspect = img.height / max(1, img.width)
            w = 150
            h = w * aspect

            obj = CanvasObject(
                "image",
                220,
                220,
                w,
                h,
                image=img,
                remove_bg=self.bg_var.get(),
            )
            self.page_objects[self.current_page].append(obj)
            self.select_object(obj)
            self.set_mode("select")

    def select_object(self, obj):
        self.selected_obj = obj

        if obj:
            self.font_var.set(obj.font_name)
            self.size_var.set(obj.font_size)
            self.bg_var.set(obj.remove_bg)

        self.redraw_objects()

    def update_selected_props(self, event=None):
        if not self.selected_obj:
            return

        self.selected_obj.font_name = self.font_var.get()

        try:
            self.selected_obj.font_size = int(self.size_var.get())
        except Exception:
            pass

        self.selected_obj.remove_bg = self.bg_var.get()
        self.redraw_objects()

    def pick_color(self):
        if not self.selected_obj:
            return

        color = colorchooser.askcolor(title="Оберіть колір")[1]

        if color:
            self.selected_obj.color = color
            self.redraw_objects()

    def set_erase_color(self):
        if self.selected_obj and self.selected_obj.type == "rect":
            self.selected_obj.color = "erase"
            self.redraw_objects()

    def edit_selected_text(self):
        if self.selected_obj and self.selected_obj.type == "text":
            new_text = simpledialog.askstring(
                "Редагування тексту",
                "Змініть текст:",
                initialvalue=self.selected_obj.text,
            )

            if new_text is not None:
                self.selected_obj.text = new_text
                self.redraw_objects()

    def delete_selected(self):
        if self.selected_obj and self.doc:
            objs = self.page_objects.get(self.current_page, [])

            if self.selected_obj in objs:
                objs.remove(self.selected_obj)
                self.selected_obj = None
                self.redraw_objects()

    def on_mouse_down(self, event):
        if not self.doc:
            return

        cx = self.canvas.canvasx(event.x)
        cy = self.canvas.canvasy(event.y)

        if self.mode == "add_rect":
            self.drag_start = (cx, cy)
            self.temp_rect = self.canvas.create_rectangle(
                cx,
                cy,
                cx,
                cy,
                outline="red",
                width=2,
            )
            return

        if self.mode == "draw":
            self.last_draw = (cx / self.zoom, cy / self.zoom)
            return

        # Режим вибору: перевіряємо маркери вибраного об'єкта.
        if self.selected_obj:
            handles = self._get_handles(self.selected_obj)

            for key, (hx, hy) in handles.items():
                if math.hypot(cx - hx, cy - hy) <= 9:
                    self.drag_action = key
                    self.drag_start = (cx, cy)
                    self.orig_state = (
                        self.selected_obj.x,
                        self.selected_obj.y,
                        self.selected_obj.w,
                        self.selected_obj.h,
                        self.selected_obj.angle,
                        self.selected_obj.font_size,
                    )
                    return

        # Перевіряємо об'єкти зверху вниз.
        objs = self.page_objects.get(self.current_page, [])
        clicked_obj = None

        for obj in reversed(objs):
            ox = obj.x * self.zoom
            oy = obj.y * self.zoom

            lx, ly = self._rotate_pt(
                cx,
                cy,
                ox,
                oy,
                -obj.angle,
            )

            hw = (obj.w * self.zoom) / 2
            hh = (obj.h * self.zoom) / 2

            if (
                ox - hw <= lx <= ox + hw
                and oy - hh <= ly <= oy + hh
            ):
                clicked_obj = obj
                break

        self.select_object(clicked_obj)

        if clicked_obj:
            self.drag_action = "move"
            self.drag_start = (cx, cy)
            self.orig_state = (
                clicked_obj.x,
                clicked_obj.y,
                clicked_obj.w,
                clicked_obj.h,
                clicked_obj.angle,
                clicked_obj.font_size,
            )

    def on_mouse_move(self, event):
        if not self.doc:
            return

        cx = self.canvas.canvasx(event.x)
        cy = self.canvas.canvasy(event.y)

        if self.mode == "add_rect" and self.temp_rect:
            self.canvas.coords(
                self.temp_rect,
                self.drag_start[0],
                self.drag_start[1],
                cx,
                cy,
            )
            return

        if self.mode == "draw" and self.last_draw:
            px = cx / self.zoom
            py = cy / self.zoom
            page = self.doc[self.current_page]

            page.draw_line(
                fitz.Point(self.last_draw[0], self.last_draw[1]),
                fitz.Point(px, py),
                color=(0, 0, 1),
                width=2,
            )

            self.canvas.create_line(
                self.last_draw[0] * self.zoom,
                self.last_draw[1] * self.zoom,
                cx,
                cy,
                fill="blue",
                width=2,
            )

            self.last_draw = (px, py)
            return

        if not self.selected_obj or not self.drag_action:
            return

        ox, oy, ow, oh, original_angle, original_font_size = self.orig_state
        dx = (cx - self.drag_start[0]) / self.zoom
        dy = (cy - self.drag_start[1]) / self.zoom

        if self.drag_action == "move":
            self.selected_obj.x = ox + dx
            self.selected_obj.y = oy + dy

        elif self.drag_action == "rot":
            scx = ox * self.zoom
            scy = oy * self.zoom
            angle = math.degrees(
                math.atan2(cy - scy, cx - scx),
            ) + 90
            self.selected_obj.angle = angle

        else:
            # Зміна розміру за сторонами та кутами.
            rad = math.radians(-original_angle)
            ldx = dx * math.cos(rad) - dy * math.sin(rad)
            ldy = dx * math.sin(rad) + dy * math.cos(rad)

            new_w = ow
            new_h = oh

            if "e" in self.drag_action:
                new_w = max(15, ow + ldx * 2)

            if "w" in self.drag_action:
                new_w = max(15, ow - ldx * 2)

            if "s" in self.drag_action:
                new_h = max(15, oh + ldy * 2)

            if "n" in self.drag_action:
                new_h = max(15, oh - ldy * 2)

            # Пропорційне масштабування за куток.
            if self.drag_action in ("nw", "ne", "se", "sw"):
                ratio = max(
                    new_w / max(1, ow),
                    new_h / max(1, oh),
                )

                self.selected_obj.w = max(15, ow * ratio)
                self.selected_obj.h = max(15, oh * ratio)

                if self.selected_obj.type == "text":
                    self.selected_obj.font_size = max(
                        6,
                        int(original_font_size * ratio),
                    )
                    self.size_var.set(self.selected_obj.font_size)
            else:
                self.selected_obj.w = new_w
                self.selected_obj.h = new_h

        self.redraw_objects()

    def on_mouse_up(self, event):
        if not self.doc:
            return

        cx = self.canvas.canvasx(event.x)
        cy = self.canvas.canvasy(event.y)

        if self.mode == "add_rect" and self.temp_rect:
            self.canvas.delete(self.temp_rect)
            self.temp_rect = None

            x0 = min(self.drag_start[0], cx) / self.zoom
            y0 = min(self.drag_start[1], cy) / self.zoom
            x1 = max(self.drag_start[0], cx) / self.zoom
            y1 = max(self.drag_start[1], cy) / self.zoom

            if (x1 - x0) > 8 and (y1 - y0) > 8:
                obj = CanvasObject(
                    "rect",
                    (x0 + x1) / 2,
                    (y0 + y1) / 2,
                    x1 - x0,
                    y1 - y0,
                    color="#ffffff",
                )
                self.page_objects[self.current_page].append(obj)
                self.select_object(obj)
                self.set_mode("select")

        elif self.mode == "draw":
            self.last_draw = None
            self.drag_action = None
        else:
            self.drag_action = None

    def run_ocr_page(self):
        if not self.doc:
            return

        if not OCR_AVAILABLE:
            messagebox.showerror(
                "Помилка",
                "Бібліотека rapidocr_onnxruntime не встановлена.",
            )
            return

        if not self.ocr_engine:
            self.ocr_engine = RapidOCR()

        page = self.doc[self.current_page]
        pix = page.get_pixmap(dpi=150)
        img_bytes = pix.tobytes("png")
        scale_back = page.rect.width / pix.width

        result, _ = self.ocr_engine(img_bytes)

        if not result:
            messagebox.showinfo(
                "OCR",
                "Текст на сторінці не знайдено.",
            )
            return

        count = 0

        for item in result:
            box, text, confidence = item

            if confidence < 0.5:
                continue

            xs = [point[0] * scale_back for point in box]
            ys = [point[1] * scale_back for point in box]

            x0, x1 = min(xs), max(xs)
            y0, y1 = min(ys), max(ys)

            # Оцінюємо кут нахилу рядка.
            dx = box[1][0] - box[0][0]
            dy = box[1][1] - box[0][1]
            angle = math.degrees(math.atan2(dy, dx))

            # Затираємо старий растровий текст на фоні.
            page.add_redact_annot(
                fitz.Rect(x0, y0, x1, y1),
                fill=(1, 1, 1),
            )

            font_size = max(8, int((y1 - y0) * 0.78))

            obj = CanvasObject(
                "text",
                (x0 + x1) / 2,
                (y0 + y1) / 2,
                x1 - x0,
                y1 - y0,
                angle=angle,
                text=text,
                font_size=font_size,
            )
            self.page_objects[self.current_page].append(obj)
            count += 1

        # Remove the scanned text pixels while retaining vector lines and tables.
        page.apply_redactions(images=2, graphics=0)
        self.render_page()

        messagebox.showinfo(
            "Готово",
            f"Розпізнано та переведено в редагований текст: {count} блоків.",
        )

    def save_pdf(self):
        if not self.doc:
            return

        path = filedialog.asksaveasfilename(
            defaultextension=".pdf",
            filetypes=[("PDF файли", "*.pdf")],
        )

        if not path:
            return

        # Створюємо копію документа та додаємо до неї всі об'єкти.
        out_doc = fitz.open()
        out_doc.insert_pdf(self.doc)

        # Replace native text spans first; preserve embedded images and vector graphics.
        for page_index, edits in self.text_edits.items():
            if page_index >= len(out_doc):
                continue
            page = out_doc[page_index]
            prepared = []
            for rect, old_text, new_text, font_name, font_size, color in edits:
                # White is a predictable fallback; sampling the glyph center could
                # accidentally sample black text and paint a black patch.
                fill = (1, 1, 1)
                clean_rect = fitz.Rect(rect)
                clean_rect.x0 -= 0.6
                clean_rect.y0 -= 0.4
                clean_rect.x1 += 0.6
                clean_rect.y1 += 0.4
                page.add_redact_annot(clean_rect, fill=fill)
                prepared.append((clean_rect, new_text, font_name, font_size, color))
            if prepared:
                try:
                    page.apply_redactions(images=0, graphics=0, text=0)
                except TypeError:
                    page.apply_redactions(images=0)
                for rect, new_text, font_name, font_size, color in prepared:
                    size = max(4.0, font_size)
                    result = -1
                    while size >= 4:
                        result = page.insert_textbox(
                            rect, new_text, fontname=font_name,
                            fontsize=size, color=color, overlay=True,
                        )
                        if result >= 0:
                            break
                        size -= 0.5
                    if result < 0:
                        messagebox.showwarning(
                            "Текст не вмістився",
                            f"Не вдалося повністю розмістити текст «{new_text}». "
                            "Збільште область або скоротіть текст.",
                        )

        for page_index, objects in self.page_objects.items():
            if page_index >= len(out_doc):
                continue

            page = out_doc[page_index]

            for obj in objects:
                if obj.type == "text":
                    font_map = {
                        "Arial": "helv",
                        "Times New Roman": "tiro",
                        "Courier New": "cour",
                        "Calibri": "helv",
                        "Segoe UI": "helv",
                    }
                    font_name = font_map.get(obj.font_name, "helv")
                    color_hex = obj.color.lstrip("#")
                    try:
                        text_color = tuple(int(color_hex[i:i + 2], 16) / 255 for i in (0, 2, 4))
                    except Exception:
                        text_color = (0, 0, 0)
                    text_rect = fitz.Rect(
                        obj.x - obj.w / 2, obj.y - obj.h / 2,
                        obj.x + obj.w / 2, obj.y + obj.h / 2,
                    )
                    font_size = max(4, float(obj.font_size))
                    rotation = int(round(obj.angle / 90.0) * 90) % 360
                    result = -1
                    while font_size >= 4:
                        result = page.insert_textbox(
                            text_rect, obj.text, fontname=font_name,
                            fontsize=font_size, color=text_color,
                            rotate=rotation, overlay=True,
                        )
                        if result >= 0:
                            break
                        font_size -= 0.5
                    if result < 0:
                        messagebox.showwarning(
                            "Текст не вмістився",
                            f"Не вдалося розмістити текст «{obj.text}» на сторінці {page_index + 1}.",
                        )
                    continue

                if obj.type == "rect" and obj.color == "erase":
                    # Фізично затираємо вміст під прямокутником.
                    hw = obj.w / 2
                    hh = obj.h / 2
                    rect = fitz.Rect(
                        obj.x - hw,
                        obj.y - hh,
                        obj.x + hw,
                        obj.y + hh,
                    )
                    page.add_redact_annot(rect, fill=(1, 1, 1))
                    page.apply_redactions()

                else:
                    # Рендеримо об'єкт у високій якості.
                    pil_img = obj.get_processed_pil(scale=3.0)
                    buffer = io.BytesIO()
                    pil_img.save(buffer, format="PNG")

                    w_pdf = pil_img.width / 3.0
                    h_pdf = pil_img.height / 3.0

                    rect = fitz.Rect(
                        obj.x - w_pdf / 2,
                        obj.y - h_pdf / 2,
                        obj.x + w_pdf / 2,
                        obj.y + h_pdf / 2,
                    )

                    page.insert_image(
                        rect,
                        stream=buffer.getvalue(),
                    )

        out_doc.save(path, garbage=4, deflate=True)

        messagebox.showinfo(
            "Успіх",
            "PDF успішно збережено з усіма змінами!",
        )

    def prev_page(self):
        if self.doc and self.current_page > 0:
            self.current_page -= 1
            self.selected_obj = None
            self.render_page()

    def next_page(self):
        if self.doc and self.current_page < len(self.doc) - 1:
            self.current_page += 1
            self.selected_obj = None
            self.render_page()

    def merge_pdf(self):
        if not self.doc:
            return

        path = filedialog.askopenfilename(
            filetypes=[("PDF файли", "*.pdf")],
        )

        if path:
            old_len = len(self.doc)
            other_doc = fitz.open(path)
            self.doc.insert_pdf(other_doc)

            for index in range(old_len, len(self.doc)):
                self.page_objects[index] = []

            self.render_page()

    def delete_page(self):
        if self.doc and len(self.doc) > 1:
            self.doc.delete_page(self.current_page)

            new_objects = {}
            index = 0

            for key in sorted(self.page_objects.keys()):
                if key != self.current_page:
                    new_objects[index] = self.page_objects[key]
                    index += 1

            self.page_objects = new_objects

            if self.current_page >= len(self.doc):
                self.current_page = len(self.doc) - 1

            self.selected_obj = None
            self.render_page()


if __name__ == "__main__":
    root = tk.Tk()
    app = AdvancedPDFEditor(root)
    root.after(3000, lambda: threading.Thread(target=check_for_updates, args=(root,), daemon=True).start())
    root.mainloop()