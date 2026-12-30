#!/usr/bin/env python3
"""
Generate publication-grade PNG figures for the Kneser CFON classification and
asymptotic threshold comparisons using Pillow with 2x Lanczos supersampling.

Zero bare `assert` statements (safe under `python3 -O`).
"""

from pathlib import Path
from PIL import Image, ImageDraw, ImageFont

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "figures"

SCALE = 2  # 2x supersampling for crisp anti-aliased lines and text


def load_font(size, bold=False):
    px = int(round(size * SCALE))
    candidates = (
        [
            "/System/Library/Fonts/Supplemental/Arial Bold.ttf",
            "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
            "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf",
        ]
        if bold
        else [
            "/System/Library/Fonts/Supplemental/Arial.ttf",
            "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
            "/usr/share/fonts/truetype/liberation/LiberationSans-Regular.ttf",
        ]
    )
    for path in candidates:
        if Path(path).exists():
            return ImageFont.truetype(path, px)
    return ImageFont.load_default()


def sc(v):
    return int(round(v * SCALE))


def draw_text(draw, x, y, text, size=14, bold=False, fill="#1f2937", anchor="lt"):
    font = load_font(size, bold=bold)
    draw.text((sc(x), sc(y)), text, font=font, fill=fill, anchor=anchor)


def draw_dashed_line(draw, x0, y0, x1, y1, fill, width=1.5, dash=6, gap=4):
    import math
    dx, dy = x1 - x0, y1 - y0
    dist = math.hypot(dx, dy)
    if dist <= 0:
        return
    ux, uy = dx / dist, dy / dist
    pos = 0.0
    while pos < dist:
        end = min(pos + dash, dist)
        draw.line(
            [(sc(x0 + ux * pos), sc(y0 + uy * pos)), (sc(x0 + ux * end), sc(y0 + uy * end))],
            fill=fill,
            width=sc(width),
        )
        pos += dash + gap


def draw_dashed_polyline(draw, pts, fill, width=2.2, dash=7, gap=4):
    for (x0, y0), (x1, y1) in zip(pts, pts[1:]):
        draw_dashed_line(draw, x0, y0, x1, y1, fill=fill, width=width, dash=dash, gap=gap)


def draw_rounded_box(draw, x, y, w, h, fill="#ffffff", outline="#cbd5e1", width=1.2, radius=6):
    draw.rounded_rectangle(
        [sc(x), sc(y), sc(x + w), sc(y + h)],
        radius=sc(radius),
        fill=fill,
        outline=outline,
        width=max(1, sc(width)),
    )


def draw_marker(draw, x, y, kind, color, r=5.8, outline="#ffffff"):
    sx, sy, sr = sc(x), sc(y), sc(r)
    ow = max(1, sc(1.2))
    if kind == "circle":
        draw.ellipse([sx - sr, sy - sr, sx + sr, sy + sr], fill=color, outline=outline, width=ow)
    elif kind == "square":
        draw.rectangle([sx - sr, sy - sr, sx + sr, sy + sr], fill=color, outline=outline, width=ow)
    elif kind == "diamond":
        pts = [(sx, sy - sr - 2), (sx + sr + 2, sy), (sx, sy + sr + 2), (sx - sr - 2, sy)]
        draw.polygon(pts, fill=color, outline=outline)
    elif kind == "triangle":
        pts = [(sx, sy - sr - 2), (sx + sr + 1, sy + sr), (sx - sr - 1, sy + sr)]
        draw.polygon(pts, fill=color, outline=outline)


def make_classification_figure(out_png):
    W, H = 1600, 1040
    img = Image.new("RGB", (W * SCALE, H * SCALE), "#ffffff")
    d = ImageDraw.Draw(img)

    # Header
    draw_text(d, W / 2, 26, "Conflict-Free Open-Neighborhood Chromatic Numbers of K(n, 3) and K(n, 4)", 24, True, "#111827", "mt")
    draw_text(d, W / 2, 60, "Partial P(n, k) and Full F(n, k): Complete Classification for k = 3 and Exact Values / Narrowed Intervals for k = 4", 15, False, "#4b5563", "mt")

    # Top Legend
    ly = 104
    draw_rounded_box(d, 250, ly - 17, 1100, 34, fill="#f8fafc", outline="#e2e8f0", width=1.1, radius=6)
    draw_marker(d, 285, ly, "circle", "#1d4ed8", 5.8)
    draw_text(d, 300, ly, "Exact P(n, k) (partial)", 13.5, True, "#1e3a8a", "lm")
    draw_marker(d, 480, ly, "square", "#dc2626", 5.5)
    draw_text(d, 495, ly, "Exact F(n, k) (full)", 13.5, True, "#991b1b", "lm")
    d.line([(sc(655), sc(ly - 8)), (sc(655), sc(ly + 8))], fill="#2563eb", width=sc(4))
    draw_text(d, 670, ly, "Open interval for P(n, 4)", 13.5, False, "#1e40af", "lm")
    d.line([(sc(875), sc(ly - 8)), (sc(875), sc(ly + 8))], fill="#ea580c", width=sc(4))
    draw_text(d, 890, ly, "Open interval for F(n, 4)", 13.5, False, "#9a3412", "lm")
    d.rectangle([sc(1090), sc(ly - 7), sc(1110), sc(ly + 7)], fill="#dcfce7", outline="#16a34a", width=sc(1))
    draw_text(d, 1120, ly, "Asymptotic regime", 13.5, False, "#166534", "lm")

    # ---------------- PANEL A: K(n, 3) ----------------
    p1_x0, p1_x1 = 105, 1530
    p1_y0, p1_y1 = 175, 490
    draw_text(d, p1_x0, 146, "A. Complete Exact Classification of K(n, 3) for All n >= 6 (Zero Open Values)", 18, True, "#111827", "lt")

    n3_vals = list(range(6, 23))
    def x3(n):
        return p1_x0 + 38 + (n - 6) * ((p1_x1 - p1_x0 - 76) / 16.0)
    def y3(val):
        return p1_y1 - 24 - (val - 0.5) * ((p1_y1 - p1_y0 - 44) / 5.1)

    rx13 = x3(12.55)
    d.rectangle([sc(rx13), sc(p1_y0), sc(p1_x1), sc(p1_y1)], fill="#f0fdf4")
    draw_dashed_line(d, rx13, p1_y0, rx13, p1_y1, "#16a34a", 1.6, 6, 4)

    for v in range(1, 6):
        yv = y3(v)
        d.line([(sc(p1_x0), sc(yv)), (sc(p1_x1), sc(yv))], fill="#e2e8f0", width=sc(1))
        draw_text(d, p1_x0 - 14, yv, str(v), 13.5, False, "#374151", "rm")
    d.rectangle([sc(p1_x0), sc(p1_y0), sc(p1_x1), sc(p1_y1)], outline="#94a3b8", width=sc(1.3))
    draw_text(d, 44, (p1_y0 + p1_y1) / 2, "Colors", 14.5, True, "#374151", "mm")

    p3 = {6: 1, 7: 2, 8: 2, 9: 3, 10: 3, 11: 3, 12: 3}
    f3 = {6: 1, 7: 3, 8: 3, 9: 4, 10: 4, 11: 4, 12: 4}
    for n in range(13, 23):
        p3[n] = 4
        f3[n] = 5

    pts_p3 = [(sc(x3(n)), sc(y3(p3[n]))) for n in n3_vals]
    pts_f3 = [(sc(x3(n)), sc(y3(f3[n]))) for n in n3_vals]
    d.line(pts_p3, fill="#1d4ed8", width=sc(2.3))
    d.line(pts_f3, fill="#dc2626", width=sc(2.3))

    x21 = x3(21)
    draw_dashed_line(d, x21, p1_y0, x21, p1_y1, "#0f766e", 1.5, 4, 4)

    for n in n3_vals:
        xn = x3(n)
        d.line([(sc(xn), sc(p1_y1)), (sc(xn), sc(p1_y1 + 6))], fill="#64748b", width=sc(1.2))
        lbl = ">=22" if n == 22 else str(n)
        draw_text(d, xn, p1_y1 + 14, lbl, 13.5, n in (12, 13, 21), "#374151", "mt")
        yf = y3(f3[n] + (0.09 if n == 6 else 0.0))
        yp = y3(p3[n] - (0.09 if n == 6 else 0.0))
        draw_marker(d, xn, yf, "square", "#dc2626", 5.5)
        draw_marker(d, xn, yp, "circle", "#1d4ed8", 5.8)

    # Callout boxes in Panel A (in completely open bottom area y ~ 1..2.5)
    bx12 = x3(12) - 102
    by12 = y3(2.15)
    draw_rounded_box(d, bx12, by12, 204, 48, fill="#eff6ff", outline="#3b82f6", width=1.1, radius=5)
    draw_text(d, x3(12), by12 + 15, "n = 12: P = 3, F = 4", 13, True, "#1e3a8a", "mm")
    draw_text(d, x3(12), by12 + 34, "New 10-triple witness", 12, False, "#1e40af", "mm")
    d.line([(sc(x3(12)), sc(by12)), (sc(x3(12)), sc(y3(3) + 8))], fill="#3b82f6", width=sc(1.3))

    bx13 = x3(13.25)
    by13 = y3(2.75)
    draw_rounded_box(d, bx13, by13, 360, 52, fill="#ffffff", outline="#16a34a", width=1.2, radius=5)
    draw_text(d, bx13 + 180, by13 + 16, "Exact asymptotic cutoff: n >= 13", 13.5, True, "#166534", "mm")
    draw_text(d, bx13 + 180, by13 + 37, "P(n, 3) = 4, F(n, 3) = 5 (Lean swap-loss n >= 18)", 12, False, "#15803d", "mm")

    bx21 = x21 - 220
    by21 = y3(1.55)
    draw_rounded_box(d, bx21, by21, 210, 44, fill="#f0fdfa", outline="#0f766e", width=1.1, radius=5)
    draw_text(d, bx21 + 105, by21 + 14, "2024 partial: n >= 21", 12.5, True, "#115e59", "mm")
    draw_text(d, bx21 + 105, by21 + 31, "(Quad full repair: n >= 27)", 11.5, False, "#0f766e", "mm")

    draw_text(d, (p1_x0 + p1_x1) / 2, p1_y1 + 40, "Ground set size n (for K(n, 3))", 14, True, "#374151", "mt")

    # ---------------- PANEL B: K(n, 4) ----------------
    p2_x0, p2_x1 = 105, 1530
    p2_y0, p2_y1 = 605, 955
    draw_text(d, p2_x0, 575, "B. Exact Values, Narrowed Intervals, and Lean 4 Thresholds for K(n, 4) (n >= 8)", 18, True, "#111827", "lt")

    n4_vals = list(range(8, 32))
    def x4(n):
        return p2_x0 + 32 + (n - 8) * ((p2_x1 - p2_x0 - 64) / 23.0)
    def y4(val):
        return p2_y1 - 24 - (val - 0.5) * ((p2_y1 - p2_y0 - 44) / 6.1)

    rx28 = x4(27.55)
    d.rectangle([sc(rx28), sc(p2_y0), sc(p2_x1), sc(p2_y1)], fill="#f0fdf4")
    d.rectangle([sc(x4(12.6)), sc(p2_y0), sc(x4(18.4)), sc(p2_y1)], fill="#eff6ff")
    draw_dashed_line(d, rx28, p2_y0, rx28, p2_y1, "#16a34a", 1.6, 6, 4)
    draw_dashed_line(d, x4(19.6), p2_y0, x4(19.6), p2_y1, "#7c3aed", 1.3, 4, 4)
    draw_dashed_line(d, x4(21.6), p2_y0, x4(21.6), p2_y1, "#0284c7", 1.3, 4, 4)

    for v in range(1, 7):
        yv = y4(v)
        d.line([(sc(p2_x0), sc(yv)), (sc(p2_x1), sc(yv))], fill="#e2e8f0", width=sc(1))
        draw_text(d, p2_x0 - 14, yv, str(v), 13.5, False, "#374151", "rm")
    d.rectangle([sc(p2_x0), sc(p2_y0), sc(p2_x1), sc(p2_y1)], outline="#94a3b8", width=sc(1.3))
    draw_text(d, 44, (p2_y0 + p2_y1) / 2, "Colors", 14.5, True, "#374151", "mm")

    exact_k4 = {8: (1, 1), 9: (2, 3), 10: (2, 3), 11: (3, 4), 12: (3, 4), 28: (5, 6), 29: (5, 6), 30: (5, 6), 31: (5, 6)}
    interval_k4 = {n: ((3, 4), (4, 5)) for n in range(13, 19)}
    interval_k4[19] = ((3, 5), (4, 6))
    for n in range(20, 28):
        interval_k4[n] = ((4, 5), (5, 6))

    for n in n4_vals:
        xn = x4(n)
        d.line([(sc(xn), sc(p2_y1)), (sc(xn), sc(p2_y1 + 6))], fill="#64748b", width=sc(1.2))
        lbl = ">=31" if n == 31 else str(n)
        draw_text(d, xn, p2_y1 + 14, lbl, 13, n in (12, 18, 20, 22, 28), "#374151", "mt")
        if n in exact_k4:
            pv, fv = exact_k4[n]
            yp = y4(pv - (0.09 if n == 8 else 0.0))
            yf = y4(fv + (0.09 if n == 8 else 0.0))
            draw_marker(d, xn, yf, "square", "#dc2626", 5.5)
            draw_marker(d, xn, yp, "circle", "#1d4ed8", 5.8)
        else:
            (plo, phi), (flo, fhi) = interval_k4[n]
            xp, xf = xn - 6.5, xn + 6.5
            d.line([(sc(xp), sc(y4(plo))), (sc(xp), sc(y4(phi)))], fill="#2563eb", width=sc(4.2))
            draw_marker(d, xp, y4(plo), "circle", "#2563eb", 3.6, outline="#2563eb")
            draw_marker(d, xp, y4(phi), "circle", "#2563eb", 3.6, outline="#2563eb")
            d.line([(sc(xf), sc(y4(flo))), (sc(xf), sc(y4(fhi)))], fill="#ea580c", width=sc(4.2))
            draw_marker(d, xf, y4(flo), "square", "#ea580c", 3.4, outline="#ea580c")
            draw_marker(d, xf, y4(fhi), "square", "#ea580c", 3.4, outline="#ea580c")

    # Non-overlapping callout boxes in Panel B (placed neatly in open lower region y in [0.7, 3.3])
    b1x, b1y = x4(12.7), y4(2.45)
    draw_rounded_box(d, b1x, b1y, 338, 52, fill="#ffffff", outline="#3b82f6", width=1.1, radius=5)
    draw_text(d, b1x + 169, b1y + 16, "n = 13..18: Verified 4-color witnesses", 13, True, "#1e3a8a", "mm")
    draw_text(d, b1x + 169, b1y + 37, "P(n, 4) <= 4 (disproves P = 5 on n = 9..18)", 12, False, "#1e40af", "mm")

    b2x, b2y = x4(19.85), y4(3.45)
    draw_rounded_box(d, b2x, b2y, 345, 52, fill="#ffffff", outline="#7c3aed", width=1.1, radius=5)
    draw_text(d, b2x + 172.5, b2y + 16, "n = 20..27: P >= 4, F >= 5", 13, True, "#5b21b6", "mm")
    draw_text(d, b2x + 172.5, b2y + 37, "Tier 3 comb. at n = 20, 21; Lean 4 at n >= 22", 12, False, "#6d28d9", "mm")

    b3x, b3y = x4(24.0), y4(2.05)
    draw_rounded_box(d, b3x, b3y, 410, 54, fill="#ffffff", outline="#16a34a", width=1.2, radius=5)
    draw_text(d, b3x + 205, b3y + 17, "Lean 4 threshold: P = 5, F = 6 for ALL n >= 28", 13, True, "#166534", "mm")
    draw_text(d, b3x + 205, b3y + 38, "Beats 2024 partial (36) & quad full repair (44)", 12, False, "#15803d", "mm")

    draw_text(d, (p2_x0 + p2_x1) / 2, p2_y1 + 40, "Ground set size n (for K(n, 4))", 14, True, "#374151", "mt")

    img = img.resize((W, H), Image.LANCZOS)
    img.save(out_png)


def make_thresholds_figure(out_png):
    W, H = 1580, 880
    img = Image.new("RGB", (W * SCALE, H * SCALE), "#ffffff")
    d = ImageDraw.Draw(img)

    draw_text(d, W / 2, 26, "Sufficient Asymptotic Thresholds for P(n, k) = k + 1 and F(n, k) = k + 2 (k = 3..8)", 23, True, "#111827", "mt")
    draw_text(d, W / 2, 60, "Published Bounds, Routine Quadratic Full Repair (2k^2 + 3k), Lean 4 Padding-Barrier Bounds (2k^2 - k), and Tier 3 Extensions", 14.5, False, "#4b5563", "mt")

    # Left Panel: Chart
    cx0, cx1 = 115, 925
    cy0, cy1 = 138, 760
    draw_text(d, cx0, 110, "A. Quadratic Threshold Regime (k = 3..8; Full & Partial Cutoffs)", 17, True, "#111827", "lt")
    d.rectangle([sc(cx0), sc(cy0), sc(cx1), sc(cy1)], fill="#fafafa", outline="#94a3b8", width=sc(1.3))

    ks = [3, 4, 5, 6, 7, 8]
    def xk(k):
        return cx0 + 55 + (k - 3) * ((cx1 - cx0 - 110) / 5.0)
    def yv(val):
        return cy1 - 24 - (val / 166.0) * (cy1 - cy0 - 48)

    for yt in range(0, 161, 20):
        yy = yv(yt)
        d.line([(sc(cx0), sc(yy)), (sc(cx1), sc(yy))], fill="#e2e8f0", width=sc(1))
        draw_text(d, cx0 - 12, yy, str(yt), 13.5, False, "#374151", "rm")
    for k in ks:
        xx = xk(k)
        d.line([(sc(xx), sc(cy0)), (sc(xx), sc(cy1))], fill="#f1f5f9", width=sc(1))
        d.line([(sc(xx), sc(cy1)), (sc(xx), sc(cy1 + 6))], fill="#64748b", width=sc(1.2))
        draw_text(d, xx, cy1 + 14, f"k = {k}", 14, True, "#1f2937", "mt")
    d.rectangle([sc(cx0), sc(cy0), sc(cx1), sc(cy1)], outline="#94a3b8", width=sc(1.3))
    draw_text(d, 44, (cy0 + cy1) / 2 - 10, "Threshold", 14, True, "#374151", "mm")
    draw_text(d, 44, (cy0 + cy1) / 2 + 12, "n_0", 14, True, "#374151", "mm")
    draw_text(d, (cx0 + cx1) / 2, cy1 + 44, "Subset size k in K(n, k)", 14.5, True, "#374151", "mt")

    quad_repair = [27, 44, 65, 90, 119, 152]
    pub_partial = [21, 36, 55, 78, 105, 136]
    lean_bound  = [18, 28, 45, 66, 91, 120]
    best_bound  = [13, 28, 44, 65, 90, 119]

    # Shaded gain band between 2k^2 + 3k and Lean 4 bound
    poly = [(sc(xk(k)), sc(yv(v))) for k, v in zip(ks, quad_repair)] + \
           [(sc(xk(k)), sc(yv(v))) for k, v in reversed(list(zip(ks, lean_bound)))]
    d.polygon(poly, fill="#dbeafe")
    # Re-draw horizontal grid subtly over shaded band
    for yt in range(20, 161, 20):
        yy = yv(yt)
        d.line([(sc(cx0), sc(yy)), (sc(cx1), sc(yy))], fill="#e2e8f0", width=sc(1))

    # Plot curves
    draw_dashed_polyline(d, [(xk(k), yv(v)) for k, v in zip(ks, quad_repair)], "#64748b", 2.5, 7, 4)
    draw_dashed_polyline(d, [(xk(k), yv(v)) for k, v in zip(ks, pub_partial)], "#0d9488", 2.5, 3, 3)
    d.line([(sc(xk(k)), sc(yv(v))) for k, v in zip(ks, lean_bound)], fill="#1d4ed8", width=sc(3.0))
    draw_dashed_polyline(d, [(xk(k), yv(v)) for k, v in zip(ks, best_bound)], "#dc2626", 2.0, 2, 3)

    for k, v in zip(ks, quad_repair):
        draw_marker(d, xk(k), yv(v), "square", "#64748b", 5.2)
    for k, v in zip(ks, pub_partial):
        draw_marker(d, xk(k), yv(v), "triangle", "#0d9488", 5.5)
    for k, v in zip(ks, lean_bound):
        draw_marker(d, xk(k), yv(v), "circle", "#1d4ed8", 5.8)
    for k, v in zip(ks, best_bound):
        draw_marker(d, xk(k), yv(v), "diamond", "#dc2626", 4.6)

    # Clean non-overlapping point annotations
    draw_text(d, xk(3) - 10, yv(27) - 8, "27", 12.5, True, "#475569", "rm")
    draw_text(d, xk(3) + 4, yv(13) + 18, "13 (exact)", 12.5, True, "#b91c1c", "lm")
    draw_text(d, xk(4) - 10, yv(44) - 8, "44", 12.5, True, "#475569", "rm")
    draw_text(d, xk(4) + 10, yv(28) + 13, "28", 13, True, "#1e3a8a", "lm")
    draw_text(d, xk(6) - 10, yv(90) - 9, "90", 12.5, True, "#475569", "rm")
    draw_text(d, xk(6) + 12, yv(66) + 12, "66 / 65", 12.5, True, "#1e3a8a", "lm")
    draw_text(d, xk(8) - 10, yv(152) - 8, "152", 12.5, True, "#475569", "rm")
    draw_text(d, xk(8) + 10, yv(136), "136", 12.5, True, "#0f766e", "lm")
    draw_text(d, xk(8) + 10, yv(119) + 14, "120 / 119", 12.5, True, "#1e3a8a", "lm")

    # Legend box inside top-left open region
    lx, ly = cx0 + 18, cy0 + 16
    draw_rounded_box(d, lx, ly, 470, 152, fill="#ffffff", outline="#cbd5e1", width=1.2, radius=6)
    draw_dashed_line(d, lx + 16, ly + 24, lx + 54, ly + 24, "#64748b", 2.5, 7, 4)
    draw_marker(d, lx + 35, ly + 24, "square", "#64748b", 5.0)
    draw_text(d, lx + 66, ly + 24, "Routine quadratic full repair: 2k^2 + 3k", 13, True, "#334155", "lm")

    draw_dashed_line(d, lx + 16, ly + 52, lx + 54, ly + 52, "#0d9488", 2.5, 3, 3)
    draw_marker(d, lx + 35, ly + 52, "triangle", "#0d9488", 5.2)
    draw_text(d, lx + 66, ly + 52, "Algorithmica 2024 partial: 2k^2 + k", 13, True, "#0f766e", "lm")

    d.line([(sc(lx + 16), sc(ly + 80)), (sc(lx + 54), sc(ly + 80))], fill="#1d4ed8", width=sc(3.0))
    draw_marker(d, lx + 35, ly + 80, "circle", "#1d4ed8", 5.5)
    draw_text(d, lx + 66, ly + 80, "This work (Lean 4, partial & full): 2k^2 - k (k >= 4)", 13, True, "#1e3a8a", "lm")

    draw_dashed_line(d, lx + 16, ly + 108, lx + 54, ly + 108, "#dc2626", 2.0, 2, 3)
    draw_marker(d, lx + 35, ly + 108, "diamond", "#dc2626", 4.8)
    draw_text(d, lx + 66, ly + 108, "Best proven (k=3 exact 13; k>=5 Tier 3: 2k^2 - k - 1)", 13, True, "#991b1b", "lm")

    d.rectangle([sc(lx + 18), sc(ly + 127), sc(lx + 52), sc(ly + 140)], fill="#dbeafe", outline="#93c5fd", width=sc(1))
    draw_text(d, lx + 66, ly + 134, "Full-coloring gain over 2k^2 + 3k: 4k (44 -> 28 at k = 4)", 12.2, False, "#1e40af", "lm")

    # Right Panel: Exact Comparison Table
    tx0, tw, ty0 = 960, 580, 138
    draw_text(d, tx0, 110, "B. Complete Threshold Comparison (Including Cubic 2019 Baseline)", 17, True, "#111827", "lt")
    draw_rounded_box(d, tx0, ty0, tw, 386, fill="#ffffff", outline="#cbd5e1", width=1.2, radius=6)

    cols = [
        ("k", "", 44),
        ("2019 Full", "k(k+1)^2+1", 96),
        ("Quad Repair", "2k^2+3k", 96),
        ("2024 Part", "2k^2+k", 84),
        ("Lean 4", "2k^2-k", 78),
        ("Best Here", "(P & F)", 88),
        ("Gain vs", "2k^2+3k", 94),
    ]
    d.rectangle([sc(tx0 + 1), sc(ty0 + 1), sc(tx0 + tw - 1), sc(ty0 + 54)], fill="#f1f5f9")
    d.line([(sc(tx0), sc(ty0 + 54)), (sc(tx0 + tw), sc(ty0 + 54))], fill="#94a3b8", width=sc(1.2))
    cx = tx0
    col_centers = []
    for l1, l2, cw in cols:
        col_centers.append(cx + cw / 2)
        if not l2:
            draw_text(d, cx + cw / 2, ty0 + 27, l1, 13.5, True, "#0f172a", "mm")
        else:
            draw_text(d, cx + cw / 2, ty0 + 18, l1, 12.5, True, "#0f172a", "mm")
            draw_text(d, cx + cw / 2, ty0 + 38, l2, 11.5, False, "#475569", "mm")
        cx += cw

    rows = [
        ("3", "49",  "27",  "21",  "18*", "13*", "-14"),
        ("4", "101", "44",  "36",  "28",  "28",  "-16"),
        ("5", "181", "65",  "55",  "45",  "44+", "-20 / -21"),
        ("6", "295", "90",  "78",  "66",  "65+", "-24 / -25"),
        ("7", "449", "119", "105", "91",  "90+", "-28 / -29"),
        ("8", "649", "152", "136", "120", "119+", "-32 / -33"),
    ]
    row_h = 54
    for idx, r in enumerate(rows):
        ry = ty0 + 54 + idx * row_h
        if idx % 2 == 1:
            d.rectangle([sc(tx0 + 1), sc(ry), sc(tx0 + tw - 1), sc(ry + row_h)], fill="#f8fafc")
        if idx < len(rows) - 1:
            d.line([(sc(tx0), sc(ry + row_h)), (sc(tx0 + tw), sc(ry + row_h))], fill="#e2e8f0", width=sc(1))
        for cidx, val in enumerate(r):
            color, bold = "#111827", False
            if cidx == 0:
                bold = True
            elif cidx == 4:
                color, bold = "#1d4ed8", True
            elif cidx == 5:
                color, bold = "#b91c1c", True
            elif cidx == 6:
                color, bold = "#15803d", True
            draw_text(d, col_centers[cidx], ry + row_h / 2, val, 13.5, bold, color, "mm")

    # Notes box
    fy = ty0 + 408
    draw_rounded_box(d, tx0, fy, tw, 214, fill="#f8fafc", outline="#cbd5e1", width=1.1, radius=6)
    notes = [
        ("Notes on Baselines and Proof Tiers:", True, "#0f172a"),
        ("* k = 3: Lean swap-loss yields n >= 18; SAT/LRAT + combinatorics", False, "#334155"),
        ("  establishes the exact cutoff n >= 13 (P(12, 3) = 3, F(12, 3) = 4).", False, "#334155"),
        ("+ k >= 5: Tier 3 prose proof lowers 2k^2 - k by 1 to 2k^2 - k - 1.", False, "#334155"),
        ("2019 Full: Bhyravarapu & Kalyanasundaram Thm 19 (proof: R. Mathew).", False, "#334155"),
        ("Quad Repair: One-line pigeonhole repair gives F(n,k) = k+2 for", False, "#334155"),
        ("  n >= 2k^2 + 3k (improving largest-class tightening 34, 76, 142,", False, "#334155"),
        ("  240, 374, 551); honest full-coloring gain to 2k^2 - k is 4k.", False, "#334155"),
    ]
    for i, (line, bld, clr) in enumerate(notes):
        draw_text(d, tx0 + 18, fy + 16 + i * 24, line, 13 if bld else 12.5, bld, clr, "lt")

    img = img.resize((W, H), Image.LANCZOS)
    img.save(out_png)


def main():
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    f1 = FIG_DIR / "kneser_cfon_classification.png"
    f2 = FIG_DIR / "kneser_cfon_thresholds.png"
    make_classification_figure(f1)
    make_thresholds_figure(f2)
    print(f"Generated {f1} ({f1.stat().st_size} bytes)")
    print(f"Generated {f2} ({f2.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
