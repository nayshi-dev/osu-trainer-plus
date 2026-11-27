"""
osu-trainer+  (direct version, dark / light Aero themes)

Reads the beatmap and difficulty currently selected in osu! (stable) straight
from the game's memory, then writes a new difficulty with a different rate /
BPM, AR, OD, CS, HP and optional spacing, then hands it to osu! to import
(ffmpeg, bundled with the exe, is only used to speed the audio up or down).
"""

import copy
import glob
import hashlib
import math
import mmap
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import textwrap
import threading
import time
import tkinter as tk
import zipfile
from tkinter import messagebox, ttk


# Logo (trainer+), embedded as PNG (128, 48 and 32 px) so the program
# stays a single file.
APP_NAME = "osu!trainer+"
CREDITS = "Vibe coded by nayshi \u2022 from Seily's original program"
ICON_PNG_B64 = [
    (
        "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"
    ),
    (
        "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"
    ),
    (
        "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"
    ),
]


PLAYFIELD_W = 512.0
PLAYFIELD_H = 384.0

# Stack detection. Only PERFECT stacks (same position) are left alone by the
# spacing; a pattern whose notes are close but not on the same spot (alt
# patterns, notes spreading apart...) is spaced like any other movement.
PERFECT_STACK_PX = 0.5
# A circle on a slider head / tail has to follow its slider (explicit link).
STACK_RADIUS_PX = 3.0

# Spacing below 1.0x. Slider shapes and circle sizes do not shrink, so the
# first SHRINK_KEEP_PX of a movement are kept as they are (only what goes
# beyond is shrunk): close notes never pile up into stacks/overlaps, and the
# order of the distances inside a pattern is always kept.
SPACING_MIN_MULTIPLIER = 0.5
SHRINK_KEEP_PX = 15.0
STACK_TIME_TOLERANCE_MS = 8.0
STACK_LENIENCY_DEFAULT = 0.7


def approach_preempt(ar):
    """Approximate osu! approach-window width in milliseconds."""
    ar = max(0.0, min(10.0, ar))
    if ar < 5.0:
        return 1200.0 + 600.0 * (5.0 - ar) / 5.0
    return 1200.0 - 750.0 * (ar - 5.0) / 5.0


def parse_key_values(lines, section):
    out = {}
    inside = False
    for raw in lines:
        line = raw.strip()
        if line.startswith("[") and line.endswith("]"):
            inside = line == f"[{section}]"
            continue
        if inside and ":" in line:
            k, v = line.split(":", 1)
            out[k.strip()] = v.strip()
    return out


def parse_timing_points(lines):
    points = []
    inside = False

    for raw in lines:
        line = raw.strip()

        if line.startswith("[") and line.endswith("]"):
            inside = line == "[TimingPoints]"
            continue

        if not inside or not line or line.startswith("//"):
            continue

        p = line.split(",")
        if len(p) < 8:
            continue

        try:
            points.append({
                "time": float(p[0]),
                "beat": float(p[1]),
                "uninherited": int(p[6]) == 1,
            })
        except ValueError:
            pass

    points.sort(key=lambda x: x["time"])
    return points


def timing_at(points, time_ms):
    base = None
    inherited = None

    for point in points:
        if point["time"] > time_ms:
            break

        if point["uninherited"]:
            base = point
        else:
            inherited = point

    if base is None:
        base = {
            "time": 0.0,
            "beat": 500.0,
            "uninherited": True,
        }

    return base, inherited


def slider_end_time(obj, slider_multiplier, timing_points):
    """
    Calculate an approximate stable osu! slider end time.
    This is used only for detecting circles stacked on slider ends.
    """
    if not obj.is_slider:
        return obj.time

    base, inherited = timing_at(timing_points, obj.time)

    sv = 1.0
    if inherited is not None and inherited["beat"] < 0:
        sv = 100.0 / abs(inherited["beat"])

    spans = max(1, obj.repeats)

    if slider_multiplier <= 0:
        return obj.time

    span_ms = (
        obj.length
        / (slider_multiplier * 100.0 * sv)
        * base["beat"]
    )

    return obj.time + span_ms * spans


# ---- slider geometry --------------------------------------------------------
# The real path of a slider (not only its control points): a perfect-circle
# arc can bulge outside its 3 points, and a slider longer than its control
# polyline continues past the last point. Both decide where the slider end is.

def _bezier_eval(points, t):
    pts = list(points)

    while len(pts) > 1:
        pts = [
            ((1 - t) * a[0] + t * b[0], (1 - t) * a[1] + t * b[1])
            for a, b in zip(pts, pts[1:])
        ]

    return pts[0]


def _bezier_path(points, samples=40):
    # A duplicated point (red anchor) ends a segment and starts the next one.
    segments = []
    current = [points[0]]

    for point in points[1:]:
        if point == current[-1]:
            segments.append(current)
            current = [point]
        else:
            current.append(point)

    segments.append(current)
    segments = [seg for seg in segments if len(seg) > 1] or [points]

    path = []

    for segment in segments:
        for i in range(samples + 1):
            path.append(_bezier_eval(segment, i / samples))

    return path


def _catmull_path(points, samples=20):
    pts = [points[0]] + list(points) + [points[-1]]
    path = []

    for i in range(1, len(pts) - 2):
        p0, p1, p2, p3 = pts[i - 1], pts[i], pts[i + 1], pts[i + 2]

        for j in range(samples + 1):
            t = j / samples
            t2, t3 = t * t, t * t * t
            path.append(tuple(
                0.5 * (
                    2 * p1[k]
                    + (-p0[k] + p2[k]) * t
                    + (2 * p0[k] - 5 * p1[k] + 4 * p2[k] - p3[k]) * t2
                    + (-p0[k] + 3 * p1[k] - 3 * p2[k] + p3[k]) * t3
                )
                for k in (0, 1)
            ))

    return path


def _circle_path(p0, p1, p2, length):
    """Arc of the circle through the 3 points, `length` px long."""
    ax, ay = p0
    bx, by = p1
    cx, cy = p2
    d = 2.0 * (ax * (by - cy) + bx * (cy - ay) + cx * (ay - by))

    if abs(d) < 1e-9:
        return None                       # collinear: not a circle

    a2, b2, c2 = ax * ax + ay * ay, bx * bx + by * by, cx * cx + cy * cy
    ux = (a2 * (by - cy) + b2 * (cy - ay) + c2 * (ay - by)) / d
    uy = (a2 * (cx - bx) + b2 * (ax - cx) + c2 * (bx - ax)) / d
    radius = math.hypot(ax - ux, ay - uy)

    if radius < 1e-9 or length <= 0:
        return None

    cross = (bx - ax) * (cy - ay) - (by - ay) * (cx - ax)
    direction = 1.0 if cross > 0 else -1.0
    start = math.atan2(ay - uy, ax - ux)
    count = max(8, min(400, int(length / 2.0) + 1))

    return [
        (
            ux + radius * math.cos(start + direction * (length / radius) * i / count),
            uy + radius * math.sin(start + direction * (length / radius) * i / count),
        )
        for i in range(count + 1)
    ]


def _fit_length(path, length):
    """Cut the path at `length` px, or extend it along its last segment."""
    if length <= 0 or len(path) < 2:
        return path

    out = [path[0]]
    travelled = 0.0

    for a, b in zip(path, path[1:]):
        seg = math.hypot(b[0] - a[0], b[1] - a[1])

        if seg <= 1e-12:
            continue

        if travelled + seg >= length:
            t = (length - travelled) / seg
            out.append((a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t))
            return out

        travelled += seg
        out.append(b)

    if len(out) >= 2:
        a, b = out[-2], out[-1]
        seg = math.hypot(b[0] - a[0], b[1] - a[1])

        if seg > 1e-12:
            extra = length - travelled
            out.append((
                b[0] + (b[0] - a[0]) / seg * extra,
                b[1] + (b[1] - a[1]) / seg * extra,
            ))

    return out


def slider_polyline(head, control_points, curve_type, length):
    """Points along one span of a slider, from its head to its end."""
    pts = [tuple(head)] + [tuple(p) for p in control_points]

    if len(pts) < 2:
        return pts

    kind = (curve_type or "B").upper()

    if kind == "P" and len(pts) == 3:
        arc = _circle_path(pts[0], pts[1], pts[2], length)

        if arc is not None:
            return arc

    if kind == "L":
        path = pts
    elif kind == "C":
        path = _catmull_path(pts)
    else:
        path = _bezier_path(pts)

    return _fit_length(path, length)


class HitObject:
    def __init__(self, raw_line, line_index):
        self.raw_line = raw_line.rstrip("\n")
        self.line_index = line_index
        self.parts = self.raw_line.split(",")

        if len(self.parts) < 5:
            raise ValueError("Invalid hitobject")

        self.x = float(self.parts[0])
        self.y = float(self.parts[1])
        self.time = float(self.parts[2])
        self.type = int(self.parts[3])

        self.is_slider = bool(self.type & 2)
        self.is_spinner = bool(self.type & 8)
        self.is_circle = not self.is_slider and not self.is_spinner

        self.curve_type = None
        self.curve_points = []
        self.repeats = 1
        self.length = 0.0

        self.parse_slider()

    def parse_slider(self):
        if not self.is_slider or len(self.parts) < 8:
            return

        curve = self.parts[5]
        curve_parts = curve.split("|")

        self.curve_type = curve_parts[0]

        for point in curve_parts[1:]:
            try:
                x, y = point.split(":")
                self.curve_points.append([float(x), float(y)])
            except ValueError:
                pass

        try:
            self.repeats = max(1, int(self.parts[6]))
        except ValueError:
            self.repeats = 1

        try:
            self.length = float(self.parts[7])
        except ValueError:
            self.length = 0.0

    def start_pos(self):
        return self.x, self.y

    def end_pos(self):
        if not self.is_slider or not self.curve_points:
            return self.x, self.y

        # Odd number of spans ends at the end of the path.
        # Even number returns to the slider head.
        if self.repeats % 2 == 0:
            return self.x, self.y

        path = self.slider_relative_path()

        if path:
            return self.x + path[-1][0], self.y + path[-1][1]

        return tuple(self.curve_points[-1])

    def anchor_pos(self):
        # For aim movement, the next object is approached from the
        # slider tail, not the slider head.
        return self.end_pos() if self.is_slider else self.start_pos()

    def clone(self):
        return copy.deepcopy(self)

    def translate(self, dx, dy):
        """Translate the entire object. Slider shape is preserved."""
        self.x += dx
        self.y += dy

        if self.is_slider:
            for point in self.curve_points:
                point[0] += dx
                point[1] += dy

    def slider_relative_path(self):
        """Slider path relative to its head (cached: only the shape counts)."""
        key = (
            self.curve_type, round(self.length, 3),
            tuple(
                (round(p[0] - self.x, 4), round(p[1] - self.y, 4))
                for p in self.curve_points
            ),
        )
        cache = getattr(self, "_path_cache", None)

        if cache is None or cache[0] != key:
            try:
                path = slider_polyline(
                    (0.0, 0.0),
                    [(p[0] - self.x, p[1] - self.y)
                     for p in self.curve_points],
                    self.curve_type, self.length,
                )
            except Exception:
                path = []

            if path:
                bounds = (
                    min(q[0] for q in path), max(q[0] for q in path),
                    min(q[1] for q in path), max(q[1] for q in path),
                )
            else:
                bounds = (0.0, 0.0, 0.0, 0.0)

            cache = (key, path, bounds)
            self._path_cache = cache

        return cache[1]

    def geometry_bounds(self):
        xs = [self.x]
        ys = [self.y]

        if self.is_slider:
            xs.extend(point[0] for point in self.curve_points)
            ys.extend(point[1] for point in self.curve_points)

            # The real path and its end, not only the control points.
            if self.slider_relative_path():
                x0, x1, y0, y1 = self._path_cache[2]
                xs.extend((self.x + x0, self.x + x1))
                ys.extend((self.y + y0, self.y + y1))

        return min(xs), max(xs), min(ys), max(ys)

    def apply_to_parts(self):
        self.parts[0] = str(int(round(self.x)))
        self.parts[1] = str(int(round(self.y)))

        if self.is_slider and len(self.parts) >= 6:
            curve = [self.curve_type]
            for x, y in self.curve_points:
                curve.append(f"{x:g}:{y:g}")
            self.parts[5] = "|".join(curve)

        return ",".join(self.parts)


def dist_xy(a, b):
    return math.hypot(a[0] - b[0], a[1] - b[1])


def object_distance(previous, current):
    return dist_xy(previous.anchor_pos(), current.start_pos())


def clamp_translation(obj, dx, dy):
    """
    Reduce the translation if the object's complete geometry would leave
    the 512x384 playfield.

    Because dx and dy are reduced by the SAME fraction, the movement angle
    is preserved. For sliders, the whole slider is translated together,
    so its shape is unchanged.
    """

    def valid(fraction):
        min_x, max_x, min_y, max_y = obj.geometry_bounds()

        min_x += fraction * dx
        max_x += fraction * dx
        min_y += fraction * dy
        max_y += fraction * dy

        return (
            min_x >= -1e-6
            and max_x <= PLAYFIELD_W + 1e-6
            and min_y >= -1e-6
            and max_y <= PLAYFIELD_H + 1e-6
        )

    if valid(1.0):
        return 1.0

    if not valid(0.0):
        # The source object itself should normally be inside the playfield.
        return 0.0

    low = 0.0
    high = 1.0

    for _ in range(35):
        middle = (low + high) / 2.0

        if valid(middle):
            low = middle
        else:
            high = middle

    return low


def read_osu(path):
    with open(path, "r", encoding="utf-8-sig") as file:
        lines = file.readlines()

    return parse_osu_lines(lines)


def parse_osu_lines(lines):
    metadata = parse_key_values(lines, "Metadata")
    difficulty = parse_key_values(lines, "Difficulty")
    general = parse_key_values(lines, "General")
    timing_points = parse_timing_points(lines)

    try:
        slider_multiplier = float(
            difficulty.get("SliderMultiplier", "1.4")
        )
    except ValueError:
        slider_multiplier = 1.4

    try:
        ar = float(
            difficulty.get(
                "ApproachRate",
                difficulty.get("OverallDifficulty", "5"),
            )
        )
    except ValueError:
        ar = 5.0

    try:
        stack_leniency = float(
            general.get(
                "StackLeniency",
                str(STACK_LENIENCY_DEFAULT),
            )
        )
    except ValueError:
        stack_leniency = STACK_LENIENCY_DEFAULT

    hitobjects_start = None

    for i, line in enumerate(lines):
        if line.strip() == "[HitObjects]":
            hitobjects_start = i + 1
            break

    if hitobjects_start is None:
        raise ValueError(
            "Section [HitObjects] introuvable."
        )

    objects = []

    for i in range(hitobjects_start, len(lines)):
        raw = lines[i].strip()

        if not raw or raw.startswith("//"):
            continue

        try:
            objects.append(
                HitObject(raw, i)
            )
        except (ValueError, IndexError):
            pass

    if not objects:
        raise ValueError(
            "No hitobject found."
        )

    return {
        "lines": lines,
        "objects": objects,
        "metadata": metadata,
        "difficulty": difficulty,
        "general": general,
        "timing_points": timing_points,
        "slider_multiplier": slider_multiplier,
        "ar": ar,
        "stack_leniency": stack_leniency,
        "title": metadata.get("Title", "Unknown"),
        "artist": metadata.get("Artist", "Unknown"),
        "version": metadata.get("Version", "Unknown"),
    }


def build_stack_groups(data):
    """
    Build the groups of objects that must move together (and so keep their
    exact relative position, spacing or not).

    1. PERFECT stacks: same position + osu!'s approximate stack time window.
       Every object is compared with the FIRST one of the stack, never with
       its neighbour, so notes that slowly drift or spread apart are not
       chained into one rigid block.
    2. Explicit circle-at-slider-head/tail connections.

    This prevents stacked circles from being pulled away from their slider.
    """

    objects = data["objects"]

    stack_window = (
        approach_preempt(data["ar"])
        * data["stack_leniency"]
    )

    count = len(objects)
    parent = list(range(count))

    def find(index):
        while parent[index] != index:
            parent[index] = parent[parent[index]]
            index = parent[index]
        return index

    def union(a, b):
        root_a = find(a)
        root_b = find(b)

        if root_a != root_b:
            parent[root_b] = root_a

    # Perfect stacks (the root of a group is always its earliest object).
    for j in range(count):
        second = objects[j]
        position = second.start_pos()

        for i in range(j - 1, -1, -1):
            dt = second.time - objects[i].time

            if dt > stack_window + 50.0:
                break

            if dt < 0:
                continue

            root = find(i)

            if (
                dist_xy(objects[root].start_pos(), position)
                <= PERFECT_STACK_PX
            ):
                union(root, j)
                break

    # Explicit slider-head / slider-tail stacks.
    for i, slider in enumerate(objects):
        if not slider.is_slider:
            continue

        end_time = slider_end_time(
            slider,
            data["slider_multiplier"],
            data["timing_points"],
        )

        start_pos = slider.start_pos()
        end_pos = slider.end_pos()

        for j in range(i + 1, count):
            other = objects[j]

            if other.time > end_time + stack_window + 50.0:
                break

            if not other.is_circle:
                continue

            at_head = (
                abs(other.time - slider.time)
                <= STACK_TIME_TOLERANCE_MS
                and dist_xy(
                    other.start_pos(),
                    start_pos,
                )
                <= STACK_RADIUS_PX
            )

            at_tail = (
                abs(other.time - end_time)
                <= STACK_TIME_TOLERANCE_MS
                and dist_xy(
                    other.start_pos(),
                    end_pos,
                )
                <= STACK_RADIUS_PX
            )

            if at_head or at_tail:
                union(i, j)

    groups = {}

    for i in range(count):
        root = find(i)
        groups.setdefault(root, []).append(i)

    object_group = {}

    for members in groups.values():
        if len(members) > 1:
            for i in members:
                object_group[i] = members

    return object_group


def transform_map(data, multiplier):
    """
    Main spacing transformation.

    - Every movement is spaced by the same rule, close or far (alt patterns
      whose notes spread apart keep their progression); only perfect stacks
      are left untouched.
    - Movement angle is preserved.
    - Sliders are translated as complete shapes.
    - Stack groups receive one common translation.
    - Borders automatically reduce spacing instead of changing angles.
    """

    original = data["objects"]
    transformed = [
        obj.clone()
        for obj in original
    ]

    stack_groups = build_stack_groups(data)

    group_translation = {}
    shrinking = multiplier < 1.0 - 1e-9

    # Shrinking squeezes the map toward its first object, i.e. often into a
    # corner: scale around the centre of the map instead.
    centre_x, centre_y = bounds_centre(original)

    for i, original_obj in enumerate(original):
        members = stack_groups.get(i)
        group_key = min(members) if members else None

        # If another object from the same stack has already determined
        # the group's translation, reuse it exactly.
        if (
            group_key is not None
            and group_key in group_translation
        ):
            dx, dy = group_translation[group_key]

            transformed[i].translate(
                dx,
                dy,
            )

            continue

        if i == 0:
            dx = 0.0
            dy = 0.0

            if shrinking:
                start_x, start_y = original_obj.start_pos()
                dx = (1.0 - multiplier) * (centre_x - start_x)
                dy = (1.0 - multiplier) * (centre_y - start_y)

        else:
            previous_original = original[i - 1]
            previous_transformed = transformed[i - 1]

            previous_anchor_original = (
                previous_original.anchor_pos()
            )
            current_start_original = (
                original_obj.start_pos()
            )

            vector_x = (
                current_start_original[0]
                - previous_anchor_original[0]
            )

            vector_y = (
                current_start_original[1]
                - previous_anchor_original[1]
            )

            if original_obj.time - previous_original.time <= 0:
                factor = 1.0              # simultaneous objects
            else:
                factor = movement_factor(
                    math.hypot(vector_x, vector_y), multiplier
                )

            desired_x = vector_x * factor
            desired_y = vector_y * factor

            previous_anchor_new = (
                previous_transformed.anchor_pos()
            )

            target_x = (
                previous_anchor_new[0]
                + desired_x
            )
            target_y = (
                previous_anchor_new[1]
                + desired_y
            )

            current_start = (
                transformed[i].start_pos()
            )

            dx = target_x - current_start[0]
            dy = target_y - current_start[1]

        fraction = clamp_translation(
            transformed[i],
            dx,
            dy,
        )

        dx *= fraction
        dy *= fraction

        transformed[i].translate(
            dx,
            dy,
        )

        if group_key is not None:
            group_translation[group_key] = (
                dx,
                dy,
            )

    if shrinking:
        recentre(transformed, (centre_x, centre_y))

    return transformed


def movement_factor(length, multiplier):
    """
    Factor applied to one movement vector of the given length.

    Above 1.0x everything is multiplied. Below 1.0x the first
    SHRINK_KEEP_PX stay and only the rest shrinks: the new length is a
    continuous, strictly increasing function of the old one, so a pattern
    whose distances grow note after note keeps growing (no flat part, no
    jump), and close notes never collapse onto each other.
    """
    if multiplier >= 1.0 or length <= 1e-9:
        return multiplier

    if length <= SHRINK_KEEP_PX:
        return 1.0

    return (SHRINK_KEEP_PX + multiplier * (length - SHRINK_KEEP_PX)) / length


def bounds_centre(objects):
    """Centre of the bounding box of every object (sliders included)."""
    min_x = min_y = float("inf")
    max_x = max_y = float("-inf")

    for obj in objects:
        x0, x1, y0, y1 = obj.geometry_bounds()
        min_x, max_x = min(min_x, x0), max(max_x, x1)
        min_y, max_y = min(min_y, y0), max(max_y, y1)

    return (min_x + max_x) / 2.0, (min_y + max_y) / 2.0


def recentre(objects, target):
    """
    Move the whole map (one common translation: shapes, angles and
    distances are untouched) so it is centred on `target`, as far as it
    stays inside the 512x384 playfield.
    """
    min_x = min_y = float("inf")
    max_x = max_y = float("-inf")

    for obj in objects:
        x0, x1, y0, y1 = obj.geometry_bounds()
        min_x, max_x = min(min_x, x0), max(max_x, x1)
        min_y, max_y = min(min_y, y0), max(max_y, y1)

    dx = target[0] - (min_x + max_x) / 2.0
    dy = target[1] - (min_y + max_y) / 2.0

    dx = max(-min_x, min(PLAYFIELD_W - max_x, dx))
    dy = max(-min_y, min(PLAYFIELD_H - max_y, dy))

    for obj in objects:
        obj.translate(dx, dy)


PLAYFIELD_W = 512.0
PLAYFIELD_H = 384.0


# Mirror choices: (label in the drop-down, code used in the settings and in
# the difficulty name). Horizontal = left <-> right, Vertical = top <-> bottom
# (same meaning as Ctrl+H / Ctrl+J in the osu! editor); both = 180 degrees.
MIRROR_CHOICES = (
    ("None", ""),
    ("Horizontal", "H"),
    ("Vertical", "V"),
    ("Both", "HV"),
)
MIRROR_BY_LABEL = dict(MIRROR_CHOICES)


def mirror_objects(objects, mode):
    """
    Mirror every object across the centre lines of the playfield:
    "H" flips left/right (x), "V" flips top/bottom (y), "HV" does both
    (= the old "upside down", a 180 degree rotation). Slider control
    points are mirrored too, so slider shapes, distances, stacks and the
    whole flow are preserved.
    """
    flip_x = "H" in mode
    flip_y = "V" in mode

    for obj in objects:
        if flip_x:
            obj.x = PLAYFIELD_W - obj.x
        if flip_y:
            obj.y = PLAYFIELD_H - obj.y

        if obj.is_slider:
            for point in obj.curve_points:
                if flip_x:
                    point[0] = PLAYFIELD_W - point[0]
                if flip_y:
                    point[1] = PLAYFIELD_H - point[1]

    return objects


def update_metadata_version(lines, new_version):
    output = list(lines)
    inside = False

    for i, raw in enumerate(output):
        line = raw.rstrip("\n")

        if line == "[Metadata]":
            inside = True
            continue

        if (
            inside
            and line.startswith("[")
            and line.endswith("]")
        ):
            break

        if inside and line.startswith("Version:"):
            newline = "\n" if raw.endswith("\n") else ""
            output[i] = (
                f"Version:{new_version}{newline}"
            )
            return output

    return output


# Suffix added to [Version] by this tool; stripped before re-adding so a
# generated map can be converted again without stacking suffixes.
VERSION_SUFFIX_RE = re.compile(
    r"\s*\[(?:\d+(?:\.\d+)?x(?:\s[^\]]*)?|(?:CrossScreen|Spacing) [0-9.]+x)\]$"
)

RATE_MIN = 0.5
RATE_MAX = 2.0


def fmt_num(value):
    return f"{value:.12g}"


def fmt_rate(rate):
    return f"{rate:.3f}".rstrip("0").rstrip(".")


# ---------------------------------------------------------------------------
# Trainer part: rate (BPM), AR / OD / CS / HP
# ---------------------------------------------------------------------------

def ar_from_preempt(preempt):
    if preempt > 1200.0:
        return 5.0 - (preempt - 1200.0) * 5.0 / 600.0
    return 5.0 + (1200.0 - preempt) * 5.0 / 750.0


def compensate_ar(ar, rate):
    """AR to write in a pre-rendered rate map so it feels like DT/HT."""
    value = ar_from_preempt(approach_preempt(ar) / rate)
    return max(0.0, min(11.0, value))


def compensate_od(od, rate):
    """OD to write in a pre-rendered rate map so it feels like DT/HT."""
    window = (80.0 - 6.0 * od) / rate
    return max(0.0, min(11.0, (80.0 - window) / 6.0))


# ---- DT split --------------------------------------------------------------
# When the wanted AR/OD go above 10 (e.g. a big BPM increase), the map can't
# hold them directly. It is then generated slower (rate / 1.5) with AR/OD
# lowered so that, played with DT (x1.5), the BPM, AR and OD are the wanted ones.

DT_RATE = 1.5


def preempt_exact(ar):
    """Approach window (ms) for any AR, without the 10 cap."""
    ar = max(0.0, ar)
    if ar < 5.0:
        return 1200.0 + 600.0 * (5.0 - ar) / 5.0
    return 1200.0 - 750.0 * (ar - 5.0) / 5.0


def dt_split(settings):
    """True when the map must be generated slower and played with DT."""
    return (
        settings["rate"] > 1.0 + 1e-9
        and (
            round(settings["ar"], 2) > 10.0 + 1e-9
            or round(settings["od"], 2) > 10.0 + 1e-9
        )
    )


def file_rate_for(settings):
    """Rate really written in the generated map (and its audio)."""
    if dt_split(settings):
        return settings["rate"] / DT_RATE
    return settings["rate"]


def dt_file_ar(wanted_ar):
    """AR to write so that DT turns it into `wanted_ar`."""
    value = ar_from_preempt(preempt_exact(wanted_ar) * DT_RATE)
    return max(0.0, min(10.0, value))


def dt_file_od(wanted_od):
    """OD to write so that DT turns it into `wanted_od`."""
    window = (80.0 - 6.0 * wanted_od) * DT_RATE
    return max(0.0, min(10.0, (80.0 - window) / 6.0))


def dt_note(settings, base_bpm=None):
    """Message shown after generation when the map needs DT ('' if not)."""
    if not dt_split(settings):
        return ""

    goal = f"{settings['rate']:.1f}x"

    if base_bpm:
        goal = f"{int(math.floor(base_bpm * settings['rate'] + 0.5))} BPM"

    return (
        f"\n\nAR/OD go above 10, so the map was generated at "
        f"{file_rate_for(settings):.1f}x.\n"
        f"Play it with DT to get {goal} "
        f"(AR {settings['ar']:.1f} / OD {settings['od']:.1f})."
    )


def difficulty_values(data):
    d = data["difficulty"]

    def get(key, default):
        try:
            return float(d.get(key, default))
        except ValueError:
            return float(default)

    od = get("OverallDifficulty", 5)

    return {
        "hp": get("HPDrainRate", 5),
        "cs": get("CircleSize", 5),
        "od": od,
        "ar": get("ApproachRate", od),
    }


def main_bpm(data):
    """BPM of the timing section that covers the most map time."""
    points = [
        p for p in data["timing_points"]
        if p["uninherited"] and p["beat"] > 0
    ]

    if not points:
        return 120.0

    map_end = max(obj.time for obj in data["objects"])
    spans = {}

    for i, point in enumerate(points):
        stop = points[i + 1]["time"] if i + 1 < len(points) else map_end
        spans[point["beat"]] = (
            spans.get(point["beat"], 0.0)
            + max(0.0, stop - point["time"])
        )

    return 60000.0 / max(spans, key=spans.get)


def set_section_value(lines, section, key, value):
    """Replace `key:value` inside [section], or append it to the section."""
    output = list(lines)
    inside = False
    last_index = None

    for i, raw in enumerate(output):
        line = raw.strip()

        if line.startswith("[") and line.endswith("]"):
            if inside:
                break
            inside = line == f"[{section}]"
            if inside:
                last_index = i
            continue

        if not inside:
            continue

        if line:
            last_index = i

        if ":" in line and line.split(":", 1)[0].strip() == key:
            newline = "\n" if raw.endswith("\n") else ""
            output[i] = f"{key}:{value}{newline}"
            return output

    if last_index is not None:
        output.insert(last_index + 1, f"{key}:{value}\n")

    return output


def rate_lines(lines, rate, audio_filename):
    """
    Speed the whole map up/down by `rate` in the .osu text itself:
    hitobject times, spinner ends, timing points, breaks, video offset,
    preview time. Slider duration follows automatically because the
    uninherited beat lengths are divided by `rate`.
    """

    def scale(text_value):
        return str(int(round(float(text_value) / rate)))

    out = []
    section = None

    for raw in lines:
        line = raw.strip()
        newline = "\n" if raw.endswith("\n") else ""

        if line.startswith("[") and line.endswith("]"):
            section = line[1:-1]
            out.append(raw)
            continue

        if not line or line.startswith("//"):
            out.append(raw)
            continue

        try:
            if section == "TimingPoints":
                p = line.split(",")
                beat = float(p[1])
                uninherited = (
                    p[6].strip() == "1" if len(p) >= 7 else beat > 0
                )
                p[0] = scale(p[0])
                if uninherited:
                    p[1] = fmt_num(beat / rate)
                raw = ",".join(p) + newline

            elif section == "HitObjects":
                p = line.split(",")
                p[2] = scale(p[2])
                if int(p[3]) & 8 and len(p) > 5:
                    p[5] = scale(p[5])
                raw = ",".join(p) + newline

            elif section == "Events":
                p = line.split(",")
                if p[0] in ("2", "Break") and len(p) >= 3:
                    p[1], p[2] = scale(p[1]), scale(p[2])
                    raw = ",".join(p) + newline
                elif p[0] in ("1", "Video") and len(p) >= 2:
                    p[1] = scale(p[1])
                    raw = ",".join(p) + newline

            elif section == "General":
                key, _, value = line.partition(":")
                key = key.strip()
                value = value.strip()
                if key in ("PreviewTime", "AudioLeadIn"):
                    if float(value) > 0:
                        raw = f"{key}: {scale(value)}{newline}"
                elif key == "AudioFilename" and audio_filename:
                    raw = f"AudioFilename: {audio_filename}{newline}"

        except (ValueError, IndexError):
            pass

        out.append(raw)

    return out


def find_ffmpeg():
    """ffmpeg bundled in the exe, next to the program, or on the PATH."""
    folders = [os.path.dirname(os.path.abspath(sys.argv[0]))]

    bundle = getattr(sys, "_MEIPASS", None)
    if bundle:
        folders.insert(0, bundle)

    for folder in folders:
        for name in ("ffmpeg.exe", "ffmpeg"):
            candidate = os.path.join(folder, name)
            if os.path.isfile(candidate):
                return candidate

    found = shutil.which("ffmpeg")
    if found:
        return found

    try:                        # pip install imageio-ffmpeg
        import imageio_ffmpeg
        return imageio_ffmpeg.get_ffmpeg_exe()
    except Exception:
        return None


def make_rate_audio(source, target, rate, change_pitch, ffmpeg):
    if change_pitch:
        filters = (
            "aresample=44100,"
            f"asetrate={int(round(44100 * rate))},"
            "aresample=44100"
        )
    else:
        # atempo keeps the pitch; older ffmpeg builds only accept 0.5-2.0.
        parts = []
        remaining = rate

        while remaining > 2.0:
            parts.append("atempo=2.0")
            remaining /= 2.0

        while remaining < 0.5:
            parts.append("atempo=0.5")
            remaining *= 2.0

        parts.append(f"atempo={remaining:.6f}")
        filters = ",".join(parts)

    temp = target + ".tmp"

    command = [
        ffmpeg, "-y", "-v", "error",
        "-i", source,
        "-vn",
        "-filter:a", filters,
        "-c:a", "libmp3lame", "-q:a", "2",
        "-f", "mp3",
        temp,
    ]

    result = subprocess.run(
        command,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        errors="replace",
        creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
    )

    if result.returncode != 0:
        if os.path.exists(temp):
            os.remove(temp)
        raise RuntimeError(
            "ffmpeg failed:\n" + (result.stderr.strip()[-600:] or "?")
        )

    os.replace(temp, target)


def variant_lines(data, objects, tokens):
    """Final text of the generated difficulty (nothing is written)."""
    lines = list(data["lines"])

    if objects is not None:
        for obj in objects:
            lines[obj.line_index] = obj.apply_to_parts() + "\n"

    clean_version = VERSION_SUFFIX_RE.sub("", data["version"])
    new_version = f"{clean_version} [{' '.join(tokens)}]"

    lines = update_metadata_version(lines, new_version)

    # A new difficulty must not reuse the original online beatmap id.
    return set_section_value(lines, "Metadata", "BeatmapID", "0")


OSZ_DIR = os.path.join(tempfile.gettempdir(), "osu-trainer+")


def referenced_media(lines):
    """Background / video file names used by the [Events] section."""
    names = []
    inside = False

    for raw in lines:
        line = raw.strip()

        if line.startswith("[") and line.endswith("]"):
            inside = line == "[Events]"
            continue

        if not inside or not line or line.startswith("//"):
            continue

        parts = line.split(",")

        if parts[0] in ("0", "1", "Video", "Background") and len(parts) > 2:
            name = parts[2].strip().strip('"')

            if name:
                names.append(name)

    return names


def package_variant(data, source_path, objects, tokens, audio_file=None):
    """
    Pack the generated difficulty into an .osz (a zip osu! can import):
    the new .osu, its audio, and the background / video it uses.
    `audio_file` is the freshly encoded audio, or None to reuse the
    original one. Returns the path of the .osz.
    """
    lines = variant_lines(data, objects, tokens)
    folder = os.path.dirname(source_path)

    base = os.path.splitext(os.path.basename(source_path))[0]
    stem = "_".join(token.replace(" ", "") for token in tokens)
    osu_name = f"{base}_{stem}.osu"

    files = {}
    audio_name = data["general"].get("AudioFilename", "")

    if audio_name:
        files[audio_name] = audio_file or os.path.join(folder, audio_name)

    for name in referenced_media(lines):
        files.setdefault(name, os.path.join(folder, name))

    os.makedirs(OSZ_DIR, exist_ok=True)
    osz_path = os.path.join(OSZ_DIR, os.path.basename(folder) + ".osz")

    with zipfile.ZipFile(osz_path, "w") as archive:
        archive.writestr(
            osu_name,
            "".join(lines).encode("utf-8"),
            compress_type=zipfile.ZIP_DEFLATED,
        )

        for name, path in files.items():
            if os.path.isfile(path):
                archive.write(
                    path,
                    name.replace("\\", "/"),
                    compress_type=zipfile.ZIP_STORED,
                )

    return osz_path


def import_into_osu(osz_path, osu_exe=None):
    """Ask osu! to import the .osz, like double-clicking it."""
    if osu_exe and os.path.isfile(osu_exe):
        try:
            subprocess.Popen(
                [osu_exe, osz_path],
                cwd=os.path.dirname(osu_exe),
            )
            return
        except OSError:
            pass

    os.startfile(osz_path)


_SPACING_LOCK = threading.Lock()


def variant_flags(data, settings):
    """-> (wanted AR/OD/CS/HP, use_rate, use_spacing, changed keys)."""
    original = difficulty_values(data)

    wanted = {
        key: round(settings[key], 1)
        for key in ("ar", "od", "cs", "hp")
    }

    use_rate = abs(settings["rate"] - 1.0) > 1e-9
    use_spacing = abs(settings["multiplier"] - 1.0) > 1e-9
    changed_diff = [
        key for key in wanted
        if abs(wanted[key] - round(original[key], 1)) > 1e-9
    ]

    return wanted, use_rate, use_spacing, changed_diff


def build_variant(data, settings, audio_filename=None, status=None):
    """
    Rate -> AR/OD/CS/HP -> spacing, in memory.
    Spacing runs LAST, on the rate-scaled map, so its stream/stack
    detection works with the timings and AR the player will really get.
    -> (variant data, transformed objects or None, filename tokens)
    """
    rate = settings["rate"]                 # what the player gets
    use_dt = dt_split(settings)
    file_rate = file_rate_for(settings)     # what is written in the map
    wanted, use_rate, use_spacing, changed_diff = variant_flags(
        data, settings
    )

    written = dict(wanted)
    own = difficulty_values(data)

    # A value the user did not touch keeps the map's own (unrounded) value.
    for key in wanted:
        if key not in changed_diff:
            written[key] = own[key]

    if use_dt:
        written["ar"] = round(dt_file_ar(wanted["ar"]), 2)
        written["od"] = round(dt_file_od(wanted["od"]), 2)

    lines = rate_lines(data["lines"], file_rate, audio_filename) if use_rate \
        else list(data["lines"])

    names = {
        "hp": "HPDrainRate",
        "cs": "CircleSize",
        "od": "OverallDifficulty",
        "ar": "ApproachRate",
    }

    for key, name in names.items():
        lines = set_section_value(lines, "Difficulty", name, fmt_num(written[key]))

    # Re-parse: the spacing step now sees the new timings and the new AR.
    variant = parse_osu_lines(lines)

    objects = None

    if use_spacing:
        if status is not None:
            status("Applying spacing...")

        objects = transform_map(variant, settings["multiplier"])

    mirror = settings.get("mirror") or ""

    if mirror:
        if objects is None:
            objects = [obj.clone() for obj in variant["objects"]]

        mirror_objects(objects, mirror)

    tokens = [f"{fmt_rate(rate)}x"]

    if use_dt:
        tokens.append("DT")

    # AR/OD only appear in the name when set by hand, not when they just
    # follow the rate (DT/HT-style compensation).
    original = difficulty_values(data)
    from_rate = {
        "ar": round(compensate_ar(original["ar"], rate), 1),
        "od": round(compensate_od(original["od"], rate), 1),
    }

    for label, key in (("AR", "ar"), ("OD", "od"), ("CS", "cs"), ("HP", "hp")):
        if key in changed_diff and not (
            key in from_rate
            and abs(wanted[key] - from_rate[key]) < 1e-9
        ):
            tokens.append(f"{label}{wanted[key]:g}")

    if use_spacing:
        tokens.append(f"Spacing {fmt_rate(settings['multiplier'])}x")

    if mirror:
        tokens.append(f"Mir({mirror})")

    return variant, objects, tokens


def generate_variant(source_path, settings, status=None):
    """Full pipeline: build the new difficulty and pack it into an .osz."""
    data = read_osu(source_path)
    rate = file_rate_for(settings)      # slower than asked when DT is needed
    folder = os.path.dirname(source_path)

    _wanted, use_rate, use_spacing, changed_diff = variant_flags(
        data, settings
    )

    if not (
        use_rate or use_spacing or changed_diff or settings.get("mirror")
    ):
        raise ValueError("Nothing to change: all settings are original.")

    work_dir = None
    audio_filename = None
    audio_file = None

    try:
        if use_rate:
            audio_name = data["general"].get("AudioFilename", "")
            source_audio = os.path.join(folder, audio_name)

            if not audio_name or not os.path.isfile(source_audio):
                raise FileNotFoundError(
                    f"Audio file not found: {source_audio}"
                )

            ffmpeg = find_ffmpeg()

            if ffmpeg is None:
                raise RuntimeError(
                    "ffmpeg not found (it should be bundled with the exe)."
                )

            suffix = "_nc" if settings["pitch"] else ""
            stem = os.path.splitext(audio_name)[0]
            audio_filename = f"{stem}_{fmt_rate(rate)}x{suffix}.mp3"

            work_dir = tempfile.mkdtemp(prefix="osu-trainer-")
            audio_file = os.path.join(work_dir, audio_filename)

            if status is not None:
                status("Encoding audio with ffmpeg...")

            make_rate_audio(
                source_audio,
                audio_file,
                rate,
                settings["pitch"],
                ffmpeg,
            )

        variant, objects, tokens = build_variant(
            data, settings, audio_filename, status
        )

        return package_variant(
            variant, source_path, objects, tokens, audio_file
        )
    finally:
        if work_dir:
            shutil.rmtree(work_dir, ignore_errors=True)


# ---------------------------------------------------------------------------
# Star rating prediction
#
# The number osu! shows in game is the one it stored in osu!.db, so the
# ORIGINAL rating is read from there (exact). The rating of the generated
# map is calculated with rosu-pp (open source) and cross-checked against the
# game on the original map: when both agree, the calculator is the game's
# calculator and the prediction is exact; when they do not, it is flagged.
# ---------------------------------------------------------------------------

try:
    import rosu_pp_py
except ImportError:             # not installed / not bundled in the exe
    rosu_pp_py = None

MODS_NONE = 0
MODS_DT = 64
MODS_HT = 256
PARITY_TOLERANCE = 0.001        # calculator == game when equal to 3 decimals


def _skip_db_string(data, pos):
    marker = data[pos]

    if marker == 0x00:
        return pos + 1

    if marker != 0x0B:
        raise ValueError("bad string marker")

    length = 0
    shift = 0
    pos += 1

    while True:
        byte = data[pos]
        pos += 1
        length |= (byte & 0x7F) << shift

        if not byte & 0x80:
            return pos + length

        shift += 7


def read_db_stars(db_path, md5_hex):
    """
    Star ratings osu! stored for the map with this MD5, as {mods: stars}
    (osu!standard, in-game values), or None when the map is not in the db.
    Handles both layouts: doubles up to db version 20250107, floats after.
    """
    with open(db_path, "rb") as file:
        try:
            # osu!.db can weigh hundreds of MB: map it instead of reading it
            data = mmap.mmap(file.fileno(), 0, access=mmap.ACCESS_READ)
        except (OSError, ValueError):
            data = file.read()

        try:
            return _find_db_ratings(data, md5_hex)
        finally:
            if hasattr(data, "close"):
                data.close()


def _find_db_ratings(data, md5_hex):
    version = struct.unpack_from("<I", data, 0)[0]

    if version < 20140609:
        raise ValueError("osu!.db is too old")

    needle = b"\x0b\x20" + md5_hex.lower().encode("ascii")
    position = data.find(needle)

    while position != -1:
        try:
            pos = _skip_db_string(data, position + len(needle))  # .osu name
            # ranked status, 3 object counts, last modified, AR/CS/HP/OD,
            # slider velocity
            pos += 1 + 6 + 8 + 16 + 8

            (count,) = struct.unpack_from("<I", data, pos)
            pos += 4

            if count > 64:
                raise ValueError("implausible rating count")

            ratings = {}

            for _ in range(count):
                if data[pos] != 0x08:
                    raise ValueError("bad pair marker")

                (mods,) = struct.unpack_from("<I", data, pos + 1)
                pos += 5

                if version > 20250107:
                    if data[pos] != 0x0C:
                        raise ValueError("bad float marker")
                    (value,) = struct.unpack_from("<f", data, pos + 1)
                    pos += 5
                else:
                    if data[pos] != 0x0D:
                        raise ValueError("bad double marker")
                    (value,) = struct.unpack_from("<d", data, pos + 1)
                    pos += 9

                ratings[mods] = value

            return ratings
        except (ValueError, IndexError, struct.error):
            position = data.find(needle, position + 1)

    return None


def calc_stars(content, dt=False, ht=False):
    """Star rating of a .osu file (bytes or text), optionally with DT/HT."""
    if isinstance(content, bytes):
        beatmap = rosu_pp_py.Beatmap(bytes=content)
    else:
        beatmap = rosu_pp_py.Beatmap(content=content)

    if dt:
        difficulty = rosu_pp_py.Difficulty(mods="DT")
    elif ht:
        difficulty = rosu_pp_py.Difficulty(mods="HT")
    else:
        difficulty = rosu_pp_py.Difficulty()

    return difficulty.calculate(beatmap).stars


def fit_ratios(base):
    """game / calculator ratios of the original map at HT, NM and DT."""
    game, calc = base.get("game"), base.get("calc")

    if not game or not calc or calc <= 0:
        base["ratios"] = []
        return

    ratios = [(1.0, game / calc)]
    db = base.get("db") or {}

    # osu!.db may still hold ratings from before a rework: only use its
    # HT / DT values when its NM value agrees with the rating shown in game.
    if MODS_NONE in db and abs(db[MODS_NONE] - game) <= 0.011:
        for rate, mods, key in (
            (0.75, MODS_HT, "calc_ht"), (1.5, MODS_DT, "calc_dt"),
        ):
            game_value, calc_value = db.get(mods), base.get(key)

            if game_value and calc_value and calc_value > 0:
                ratios.append((rate, game_value / calc_value))

    base["ratios"] = sorted(ratios)


def rate_factor(ratios, rate):
    """
    game / calculator ratio at `rate`, interpolated between the ratios
    measured on the ORIGINAL map at HT (0.75x), nomod (1x) and DT (1.5x).
    `ratios` is a sorted list of (rate, ratio); None when empty.
    """
    if not ratios:
        return None

    if rate <= ratios[0][0]:
        return ratios[0][1]

    for (r1, f1), (r2, f2) in zip(ratios, ratios[1:]):
        if rate <= r2:
            t = (rate - r1) / (r2 - r1)
            return f1 + (f2 - f1) * t

    return ratios[-1][1]


def star_summary(game_original, calc_original, calc_new, factor=None):
    """
    -> (original, predicted, state)
    exact       the calculator agrees with the game on the original map
    scaled      it does not: the prediction is scaled by game / calculator
    unverified  the game's value could not be read: calculator only
    no_calc     no calculator available
    """
    if calc_new is None or calc_original is None:
        return game_original, None, "no_calc"

    if game_original is None:
        return calc_original, calc_new, "unverified"

    if calc_original <= 0:
        return game_original, None, "no_calc"

    if factor is None:
        factor = game_original / calc_original

    if (
        abs(game_original - calc_original) <= PARITY_TOLERANCE
        and abs(factor - 1.0) <= 0.001
    ):
        return game_original, calc_new, "exact"

    return game_original, calc_new * factor, "scaled"


def star_str(value):
    """Stars rounded to 2 decimals (like the osu! website)."""
    return f"{value:.2f}"


def format_stars(original, predicted, state, dt=False):
    """Final star rating only: 'x.x*' ('?' when it can't be computed)."""
    return "?" if predicted is None else f"{star_str(predicted)}*"


def osz_md5(osz_path):
    """MD5 of the .osu inside a generated .osz (what osu! will import)."""
    with zipfile.ZipFile(osz_path) as archive:
        for name in archive.namelist():
            if name.lower().endswith(".osu"):
                return hashlib.md5(archive.read(name)).hexdigest()

    return None


# ---------------------------------------------------------------------------
# Direct memory reader for osu! (stable). Windows only, standard library only.
#
# The signature and the structure offsets below are the ones used by the
# open-source tosu / OsuMemoryDataProvider projects for osu! stable. If an
# osu! update ever changes them, only these constants need to change.
# ---------------------------------------------------------------------------

OSU_PROCESS_NAME = "osu!.exe"
BASE_SIGNATURE = bytes([0xF8, 0x01, 0x74, 0x04, 0x83, 0x65])
BASE_TO_BEATMAP = 0xC     # [[base - 0xC]]    -> current beatmap object
BEATMAP_FOLDER = 0x78     # beatmap + 0x78    -> .NET string: folder name
BEATMAP_FILENAME = 0x90   # beatmap + 0x90    -> .NET string: .osu file name

PAGE_READWRITE = 0x04
PAGE_EXECUTE_READWRITE = 0x40
SCAN_CHUNK = 8 * 1024 * 1024


class _Win32:
    """The only part of the program that talks to the Windows API."""

    MEM_COMMIT = 0x1000
    PAGE_GUARD = 0x100

    def __init__(self):
        import ctypes
        from ctypes import wintypes

        self.ct = ctypes
        k = ctypes.WinDLL("kernel32", use_last_error=True)
        self.k = k
        self.invalid = ctypes.c_void_p(-1).value

        class ProcessEntry(ctypes.Structure):
            _fields_ = [
                ("dwSize", wintypes.DWORD),
                ("cntUsage", wintypes.DWORD),
                ("th32ProcessID", wintypes.DWORD),
                ("th32DefaultHeapID", ctypes.c_size_t),
                ("th32ModuleID", wintypes.DWORD),
                ("cntThreads", wintypes.DWORD),
                ("th32ParentProcessID", wintypes.DWORD),
                ("pcPriClassBase", ctypes.c_long),
                ("dwFlags", wintypes.DWORD),
                ("szExeFile", ctypes.c_wchar * 260),
            ]

        class MemInfo(ctypes.Structure):
            _fields_ = [
                ("BaseAddress", ctypes.c_void_p),
                ("AllocationBase", ctypes.c_void_p),
                ("AllocationProtect", wintypes.DWORD),
                ("PartitionId", wintypes.WORD),
                ("RegionSize", ctypes.c_size_t),
                ("State", wintypes.DWORD),
                ("Protect", wintypes.DWORD),
                ("Type", wintypes.DWORD),
            ]

        self.ProcessEntry = ProcessEntry
        self.MemInfo = MemInfo

        def proto(name, restype, *argtypes):
            function = getattr(k, name)
            function.restype = restype
            function.argtypes = list(argtypes)

        H, D, B = wintypes.HANDLE, wintypes.DWORD, wintypes.BOOL
        proto("CreateToolhelp32Snapshot", H, D, D)
        proto("Process32FirstW", B, H, ctypes.POINTER(ProcessEntry))
        proto("Process32NextW", B, H, ctypes.POINTER(ProcessEntry))
        proto("OpenProcess", H, D, B, D)
        proto("CloseHandle", B, H)
        proto(
            "ReadProcessMemory", B,
            H, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_size_t,
            ctypes.POINTER(ctypes.c_size_t),
        )
        proto(
            "VirtualQueryEx", ctypes.c_size_t,
            H, ctypes.c_void_p, ctypes.POINTER(MemInfo), ctypes.c_size_t,
        )
        proto("IsWow64Process", B, H, ctypes.POINTER(wintypes.BOOL))
        proto(
            "QueryFullProcessImageNameW", B,
            H, D, wintypes.LPWSTR, ctypes.POINTER(D),
        )
        proto("WaitForSingleObject", D, H, D)

    def find_pid(self, name):
        k, ct = self.k, self.ct
        snapshot = k.CreateToolhelp32Snapshot(0x2, 0)   # TH32CS_SNAPPROCESS

        if not snapshot or snapshot == self.invalid:
            return 0

        try:
            entry = self.ProcessEntry()
            entry.dwSize = ct.sizeof(entry)
            found = k.Process32FirstW(snapshot, ct.byref(entry))

            while found:
                if entry.szExeFile.lower() == name.lower():
                    return entry.th32ProcessID
                found = k.Process32NextW(snapshot, ct.byref(entry))
        finally:
            k.CloseHandle(snapshot)

        return 0

    def open(self, pid):
        # PROCESS_VM_READ | PROCESS_QUERY_INFORMATION
        return self.k.OpenProcess(0x0010 | 0x0400, False, pid) or 0

    def close(self, handle):
        self.k.CloseHandle(handle)

    def is_alive(self, handle):
        return self.k.WaitForSingleObject(handle, 0) == 0x102  # WAIT_TIMEOUT

    def is_wow64(self, handle):
        """True for a 32-bit process on 64-bit Windows (osu! stable)."""
        from ctypes import wintypes

        flag = wintypes.BOOL(0)

        if not self.k.IsWow64Process(handle, self.ct.byref(flag)):
            return None

        return bool(flag.value)

    def image_path(self, handle):
        from ctypes import wintypes

        buffer = self.ct.create_unicode_buffer(1024)
        size = wintypes.DWORD(len(buffer))

        if not self.k.QueryFullProcessImageNameW(
            handle, 0, buffer, self.ct.byref(size)
        ):
            return ""

        return buffer.value

    def read(self, handle, address, size):
        buffer = self.ct.create_string_buffer(size)
        got = self.ct.c_size_t(0)

        ok = self.k.ReadProcessMemory(
            handle,
            self.ct.c_void_p(address),
            buffer,
            size,
            self.ct.byref(got),
        )

        if not ok:
            return None

        return buffer.raw[:got.value]

    def regions(self, handle, protect_mask):
        """Committed regions whose protection matches `protect_mask`."""
        info = self.MemInfo()
        address = 0

        while address < 0x100000000:      # osu! stable is a 32-bit process
            if not self.k.VirtualQueryEx(
                handle,
                self.ct.c_void_p(address),
                self.ct.byref(info),
                self.ct.sizeof(info),
            ):
                break

            base = info.BaseAddress or 0
            size = info.RegionSize

            if (
                info.State == self.MEM_COMMIT
                and info.Protect & protect_mask
                and not info.Protect & self.PAGE_GUARD
            ):
                yield base, size

            if base + size <= address:
                break

            address = base + size


def _read_beatmap_directory(game_dir):
    """`BeatmapDirectory` from osu!.<user>.cfg (default: Songs)."""
    pattern = os.path.join(glob.escape(game_dir), "osu!.*.cfg")

    for path in sorted(glob.glob(pattern), key=os.path.getmtime, reverse=True):
        try:
            with open(path, encoding="utf-8", errors="replace") as file:
                for line in file:
                    key, separator, value = line.partition("=")

                    if (
                        separator
                        and key.strip() == "BeatmapDirectory"
                        and value.strip()
                    ):
                        return value.strip()
        except OSError:
            continue

    return "Songs"


def songs_directory(game_dir):
    value = _read_beatmap_directory(game_dir)

    if os.path.isabs(value):
        return value

    return os.path.join(game_dir, value)


class OsuReader:
    """Tells which beatmap is currently selected in a running osu! stable."""

    RESCAN_COOLDOWN = 4.0
    FAILED_SCANS_BEFORE_GIVING_UP = 3
    NULL_READS_BEFORE_RESCAN = 5     # osu! briefly nulls it on map change

    def __init__(self, api=None, chunk=SCAN_CHUNK):
        self.api = api
        self.chunk = chunk
        self.handle = 0
        self.exe = ""
        self.game_dir = ""
        self.base_addr = 0
        self.last_scan = 0.0
        self.failed_scans = 0
        self.null_reads = 0
        self.last_path = ""
        self.state = "not running"

    # ----- process handling ------------------------------------------------

    def attach(self):
        api = self.api
        pid = api.find_pid(OSU_PROCESS_NAME)

        if not pid:
            self.state = "not running"
            return False

        handle = api.open(pid)

        if not handle:
            self.state = "no access"
            return False

        if api.is_wow64(handle) is False:
            api.close(handle)       # 64-bit osu!.exe is osu!lazer
            self.state = "lazer"
            return False

        exe = api.image_path(handle)

        if not exe:
            api.close(handle)
            self.state = "no access"
            return False

        self.handle = handle
        self.exe = exe
        self.game_dir = os.path.dirname(exe)
        self.base_addr = 0
        self.failed_scans = 0
        self.last_scan = 0.0
        return True

    def detach(self):
        if self.handle:
            self.api.close(self.handle)

        self.handle = 0
        self.base_addr = 0

    # ----- memory helpers --------------------------------------------------

    def _u32(self, address):
        if not address or address < 0x10000:
            return None

        data = self.api.read(self.handle, address, 4)

        if data is None or len(data) < 4:
            return None

        return int.from_bytes(data, "little")

    def _string(self, address):
        """.NET string object: [method table][int32 length][UTF-16 chars]."""
        if not address:
            return ""

        length = self._u32(address + 4)

        if not length or length >= 4096:
            return ""

        data = self.api.read(self.handle, address + 8, length * 2)

        if data is None:
            return ""

        return data.decode("utf-16-le", errors="replace")

    def _search(self, start, size, pattern):
        keep = len(pattern) - 1
        offset = 0

        while offset < size:
            length = min(self.chunk + keep, size - offset)
            data = self.api.read(self.handle, start + offset, length)

            if data:
                position = data.find(pattern)

                while position != -1 and position < self.chunk:
                    yield start + offset + position
                    position = data.find(pattern, position + 1)

            offset += self.chunk

    # ----- beatmap object --------------------------------------------------

    def _beatmap_object(self):
        """Address of the current beatmap object; 0 if none; None if the
        pointer chain cannot be read."""
        first = self._u32(self.base_addr - BASE_TO_BEATMAP)

        if not first:
            return None

        return self._u32(first)

    def _candidate_ok(self, address):
        saved, self.base_addr = self.base_addr, address

        try:
            beatmap = self._beatmap_object()

            if beatmap is None:
                return False

            if beatmap == 0:
                return True

            name = self._string(self._u32(beatmap + BEATMAP_FILENAME))
            return name == "" or name.lower().endswith(".osu")
        finally:
            self.base_addr = saved

    def _find_base(self):
        # The JIT-compiled code is in read/write/execute memory: look there
        # first, then in ordinary read/write memory.
        for mask in (PAGE_EXECUTE_READWRITE, PAGE_READWRITE):
            for start, size in self.api.regions(self.handle, mask):
                for address in self._search(start, size, BASE_SIGNATURE):
                    if self._candidate_ok(address):
                        return address

        return 0

    # ----- public ----------------------------------------------------------

    def _result(self, state, path=""):
        self.state = state
        return {"state": state, "path": path, "exe": self.exe}

    def poll(self):
        """-> {"state": str, "path": str}. `path` is the .osu file of the
        beatmap selected in game ("" when there is none)."""
        if self.api is None:
            if sys.platform != "win32":
                return self._result("windows only")

            self.api = _Win32()

        if self.handle and not self.api.is_alive(self.handle):
            self.detach()

        if not self.handle and not self.attach():
            return self._result(self.state)

        if not self.base_addr:
            now = time.time()

            if now - self.last_scan < self.RESCAN_COOLDOWN:
                return self._result(self.state)

            self.last_scan = now
            self.base_addr = self._find_base()

            if not self.base_addr:
                self.failed_scans += 1
                return self._result(
                    "unreadable"
                    if self.failed_scans >= self.FAILED_SCANS_BEFORE_GIVING_UP
                    else "searching"
                )

            self.failed_scans = 0

        beatmap = self._beatmap_object()

        if beatmap is None:
            # Usually a transient read while osu! switches maps: keep the
            # last known map for a few polls. Only if it persists, assume
            # the structures moved (osu! restarted?) and search again.
            self.null_reads += 1

            if self.null_reads <= self.NULL_READS_BEFORE_RESCAN:
                return self._result("connected", self.last_path)

            self.null_reads = 0
            self.base_addr = 0
            return self._result("searching")

        self.null_reads = 0

        if beatmap == 0:
            return self._result("connected")

        filename = self._string(self._u32(beatmap + BEATMAP_FILENAME))
        folder = self._string(self._u32(beatmap + BEATMAP_FOLDER))

        if not folder or not filename.lower().endswith(".osu"):
            return self._result("connected")

        path = os.path.join(
            songs_directory(self.game_dir),
            folder,
            filename,
        )

        self.last_path = os.path.normpath(path)
        return self._result("connected", self.last_path)


# ---------------------------------------------------------------------------
# Application
# ---------------------------------------------------------------------------

STATE_HINTS = {
    "not running": "Waiting for osu! to start...",
    "no access": (
        "osu! runs with higher privileges: start osu-trainer+ "
        "as administrator too."
    ),
    "lazer": "osu!lazer is not supported, only osu! stable.",
    "unreadable": "Cannot read osu! (game updated?).",
    "windows only": "Reading osu! directly only works on Windows.",
}


def shorten(text, limit):
    return text if len(text) <= limit else text[: limit - 1] + "\u2026"


# ----- visual themes: dark (modern) / light (Windows 7 Aero) x osu! pink ----

FONT = "Segoe UI"

THEMES = {
    # Windows 7 Aero glass
    "light": {
        "BG": "#c5d9f1",            # window
        "CARD": "#f5f9fe",          # glass panel
        "CARD_HI": "#e8f1fb",
        "BORDER": "#7f9bbc",
        "FIELD": "#ffffff",         # inputs
        "FIELD_BORDER": "#9db3cc",
        "TEXT": "#1e2b3c",
        "MUTED": "#4d6078",
        "FAINT": "#7d90a8",
        "PINK": "#ff66ab",          # osu! pink
        "PINK_HI": "#ff85bf",
        "PINK_LO": "#c93a80",
        "TRACK": "#dfe8f3",
        "OK": "#2a9d4f",
        "ERR": "#d6293f",
        "IDLE": "#6f8199",
        "HILITE": "#ffffff",        # inner highlight of panels
        "HILITE_FIELD": "#e3ebf6",  # ... and of inputs
        "RADIUS": 6,                # panels (Win7 = small radii)
        "RADIUS_SM": 3,             # fields
        "RADIUS_CTRL": 4,           # buttons, segmented control
    },
    # modern dark
    "dark": {
        "BG": "#14171f",
        "CARD": "#1c202c",
        "CARD_HI": "#232839",
        "BORDER": "#262b3b",
        "FIELD": "#10131b",
        "FIELD_BORDER": "#2b3144",
        "TEXT": "#eceff8",
        "MUTED": "#8b93aa",
        "FAINT": "#5b6379",
        "PINK": "#ff66ab",
        "PINK_HI": "#ff85bf",
        "PINK_LO": "#e04a90",
        "TRACK": "#2a3042",
        "OK": "#4fdc8b",
        "ERR": "#ff5470",
        "IDLE": "#6b7389",
        "HILITE": None,
        "HILITE_FIELD": None,
        "RADIUS": 12,
        "RADIUS_SM": 8,
        "RADIUS_CTRL": 10,
    },
}
DEFAULT_THEME = "dark"
THEME_FILE = os.path.join(
    os.environ.get("APPDATA") or os.path.expanduser("~"),
    "osu-trainer+", "theme.txt",
)

THEME = DEFAULT_THEME
# Filled in by set_theme() below.
C_BG = C_CARD = C_CARD_HI = C_BORDER = C_FIELD = C_FIELD_BORDER = ""
C_TEXT = C_MUTED = C_FAINT = C_PINK = C_PINK_HI = C_PINK_LO = ""
C_TRACK = C_OK = C_ERR = C_IDLE = C_HILITE = C_HILITE_FIELD = ""
RADIUS = RADIUS_SM = RADIUS_CTRL = 0


_COLOR_KEYS = (
    "BG", "CARD", "CARD_HI", "BORDER", "FIELD", "FIELD_BORDER", "TEXT",
    "MUTED", "FAINT", "PINK", "PINK_HI", "PINK_LO", "TRACK", "OK", "ERR",
    "IDLE",
)
REMAP = {}          # previous theme colour -> same role in the new theme
_APPLIED = None


def set_theme(name):
    """Switch the module-wide palette (widgets read it when they draw)."""
    global THEME, REMAP, _APPLIED
    old = THEMES[_APPLIED] if _APPLIED else None
    new = THEMES[name]
    REMAP = {}

    if old:
        for key in _COLOR_KEYS:
            REMAP.setdefault(old[key].lower(), new[key])

    THEME = _APPLIED = name

    for key, value in new.items():
        globals()[key if key.startswith("RADIUS") else "C_" + key] = value


def remap(color):
    """Colour of the same role in the theme that was just activated."""
    return REMAP.get(str(color).lower(), color)


def load_theme_name():
    try:
        with open(THEME_FILE, encoding="utf-8") as file:
            name = file.read().strip()
    except OSError:
        return DEFAULT_THEME

    return name if name in THEMES else DEFAULT_THEME


def save_theme_name(name):
    try:
        os.makedirs(os.path.dirname(THEME_FILE), exist_ok=True)

        with open(THEME_FILE, "w", encoding="utf-8") as file:
            file.write(name)
    except OSError:
        pass


set_theme(load_theme_name())


def _hex_rgb(color):
    return tuple(int(color[i:i + 2], 16) for i in (1, 3, 5))


def _lerp_color(a, b, t):
    return "#%02x%02x%02x" % tuple(
        round(x + (y - x) * t) for x, y in zip(_hex_rgb(a), _hex_rgb(b))
    )


# Official osu! difficulty colour spectrum (star rating -> colour).
STAR_SPECTRUM = (
    (0.1, "#4290fb"), (1.25, "#4fc0ff"), (2.0, "#4fffd5"),
    (2.5, "#7cff4f"), (3.3, "#f6f05c"), (4.2, "#ff8068"),
    (4.9, "#ff4e6f"), (5.8, "#c645b8"), (6.7, "#6563de"),
    (7.7, "#18158e"), (9.0, "#000000"),
)


def star_color(value):
    """Colour of a star rating on the official osu! gradient."""
    if value <= STAR_SPECTRUM[0][0]:
        return STAR_SPECTRUM[0][1]

    for (lo, c_lo), (hi, c_hi) in zip(STAR_SPECTRUM, STAR_SPECTRUM[1:]):
        if value <= hi:
            return _lerp_color(c_lo, c_hi, (value - lo) / (hi - lo))

    return STAR_SPECTRUM[-1][1]


def star_text_color(value):
    """Dark text on bright colours, white once the gradient darkens."""
    return "#ffffff" if value >= 6.5 else "#262626"


_IMG_CACHE = {}


def _sdf_round_rect(px, py, w, h, r):
    """Signed distance (px) from a point to a rounded rectangle."""
    qx = abs(px - w / 2.0) - (w / 2.0 - r)
    qy = abs(py - h / 2.0) - (h / 2.0 - r)
    ox, oy = max(qx, 0.0), max(qy, 0.0)
    return math.hypot(ox, oy) + min(max(qx, qy), 0.0) - r


def _cover(distance):
    return max(0.0, min(1.0, 0.5 - distance))


def rounded_image(master, w, h, r, fill, outline=None, bg=None, bw=1,
                  hilite=None):
    """Anti-aliased rounded rectangle as a PhotoImage (cached)."""
    bg = C_BG if bg is None else bg
    r = max(1, min(r, w // 2, h // 2))
    key = ("rr", w, h, r, fill, outline, bg, bw, hilite)
    cached = _IMG_CACHE.get(key)

    if cached is not None:
        return cached

    def row_colors(y):
        py = y + 0.5
        colors = []

        for x in range(w):
            d = _sdf_round_rect(x + 0.5, py, w, h, r)
            color = _lerp_color(bg, outline or fill, _cover(d))

            if outline and hilite:
                color = _lerp_color(color, hilite, _cover(d + bw))
                color = _lerp_color(color, fill, _cover(d + bw + 1))
            elif outline:
                color = _lerp_color(color, fill, _cover(d + bw))

            colors.append(color)

        return "{" + " ".join(colors) + "}"

    rows = {}
    lines = []

    for y in range(h):
        # Vertical symmetry + identical straight middle rows: compute few.
        ky = min(y, h - 1 - y)
        ky = min(ky, r)

        if ky not in rows:
            rows[ky] = row_colors(ky)

        lines.append(rows[ky])

    img = tk.PhotoImage(master=master, width=w, height=h)
    img.put(" ".join(lines), to=(0, 0))

    if len(_IMG_CACHE) > 200:
        _IMG_CACHE.clear()

    _IMG_CACHE[key] = img
    return img


# (top-light, top-dark, bottom-dark, bottom-light, edge)
PINK_GLOSS = ("#ffb0d5", "#ff8cc2", "#ff66ab", "#ff85bf", "#b3306f")
PINK_GLOSS_HI = ("#ffc6e2", "#ffa3d1", "#ff7ab8", "#ff9ac9", "#c23e7e")
PINK_GLOSS_DN = ("#e65c9d", "#e04a90", "#c93a80", "#d9529a", "#8f1f55")
GREY_GLOSS = ("#f6f8fb", "#e9eef5", "#d3dce8", "#e3eaf3", "#7f93ad")
GREY_GLOSS_HI = ("#fff0f7", "#ffdcee", "#ffb9db", "#ffd0e7", "#d9558f")
GREY_GLOSS_DN = ("#e8c6d7", "#e2b2c9", "#d68fb0", "#dca3be", "#9c3c6b")
GLOSS_OFF = ("#f4f6f8", "#edf0f3", "#e1e6eb", "#e8ecf0", "#b3bcc6")


def gloss_image(master, w, h, r, palette, bg):
    """Windows 7 glass button: split gradient, dark edge, white inner line."""
    t1, t2, b1, b2, edge = palette
    r = max(1, min(r, w // 2, h // 2))
    key = ("gloss", w, h, r, palette, bg)
    cached = _IMG_CACHE.get(key)

    if cached is not None:
        return cached

    half = h / 2.0
    rows = []

    for y in range(h):
        py = y + 0.5
        base = (_lerp_color(t1, t2, py / half) if py < half
                else _lerp_color(b1, b2, (py - half) / half))
        light = _lerp_color(base, "#ffffff", 0.55)
        left = []

        for x in range((w + 1) // 2):
            d = _sdf_round_rect(x + 0.5, py, w, h, r)
            color = _lerp_color(bg, edge, _cover(d))
            color = _lerp_color(color, light, _cover(d + 1))
            left.append(_lerp_color(color, base, _cover(d + 2)))

        full = left + (left[::-1] if w % 2 == 0 else left[-2::-1])
        rows.append("{" + " ".join(full) + "}")

    img = tk.PhotoImage(master=master, width=w, height=h)
    img.put(" ".join(rows), to=(0, 0))

    if len(_IMG_CACHE) > 200:
        _IMG_CACHE.clear()

    _IMG_CACHE[key] = img
    return img


def _pixel_hex(img, x, y):
    raw = img.get(x, y)

    if isinstance(raw, str):
        raw = [int(v) for v in raw.split()]

    return "#%02x%02x%02x" % tuple(raw[:3])


def _point_in_polygon(x, y, points):
    inside = False
    n = len(points)

    for i in range(n):
        x1, y1 = points[i]
        x2, y2 = points[(i + 1) % n]

        if (y1 > y) != (y2 > y) and x < (x2 - x1) * (y - y1) / (y2 - y1) + x1:
            inside = not inside

    return inside


def _capsule_distance(px, py, xa, xb, cy, r):
    """Signed distance to a horizontal capsule (segment xa..xb, radius r)."""
    return math.hypot(px - max(xa, min(xb, px)), py - cy) - r


def slider_track_image(master, w, thumb_x, track, light, bg, c_track,
                       c_fill, c_hi):
    """Anti-aliased slider groove + filled part (+ light-theme rim and
    gloss line) as one image, `track + 4` px high, centred on the axis."""
    key = ("slider", w, thumb_x, track, light, bg, c_track, c_fill, c_hi)
    cached = _IMG_CACHE.get(key)

    if cached is not None:
        return cached

    height = track + 4
    mid = height / 2.0
    r = track / 2.0
    xa, xb = track // 2, w - track // 2
    zone = track + 3

    def colour(x, ry, filled):
        px, py = x + 0.5, ry + 0.5
        color = bg

        if light:
            color = _lerp_color(
                color, "#8ea6c2",
                _cover(_capsule_distance(px, py, xa, xb, mid, r + 1)),
            )

        color = _lerp_color(
            color, c_track, _cover(_capsule_distance(px, py, xa, xb, mid, r)),
        )

        if filled:
            cover = _cover(_capsule_distance(px, py, xa, 1e9, mid, r))
            color = _lerp_color(color, c_fill, cover)

            if light and ry == int(mid) - 1 and x >= xa + 1:
                color = _lerp_color(color, c_hi, cover)

        return color

    rows = []

    for ry in range(height):
        mid_fill = colour(zone, ry, True)
        mid_track = colour(zone, ry, False)
        colors = []

        for x in range(w):
            if zone <= x < w - zone:
                colors.append(mid_fill if x < thumb_x else mid_track)
            else:
                colors.append(colour(x, ry, x < thumb_x))

        rows.append("{" + " ".join(colors) + "}")

    img = tk.PhotoImage(master=master, width=w, height=height)
    img.put(" ".join(rows), to=(0, 0))

    if len(_IMG_CACHE) > 200:
        _IMG_CACHE.clear()

    _IMG_CACHE[key] = img
    return img


def check_box_image(master, size, palette, bg, on, c_lo, c_hi):
    """Glossy check box with an anti-aliased check mark."""
    key = ("check", size, palette, bg, on, c_lo, c_hi)
    cached = _IMG_CACHE.get(key)

    if cached is not None:
        return cached

    base = gloss_image(master, size, size, 3, palette, bg)

    if not on:
        return base

    pts = [(4, 9), (7, 13), (14, 4)]

    def stroke(px, py, dy):
        best = 1e9

        for (x1, y1), (x2, y2) in zip(pts, pts[1:]):
            y1, y2 = y1 + dy, y2 + dy
            vx, vy = x2 - x1, y2 - y1
            t = ((px - x1) * vx + (py - y1) * vy) / (vx * vx + vy * vy)
            t = max(0.0, min(1.0, t))
            best = min(best, math.hypot(px - x1 - t * vx, py - y1 - t * vy))

        return _cover(best - 1.5)

    rows = []

    for y in range(size):
        colors = []

        for x in range(size):
            color = _pixel_hex(base, x, y)
            px, py = x + 0.5, y + 0.5
            color = _lerp_color(color, c_lo, stroke(px, py, 1))
            color = _lerp_color(color, c_hi, stroke(px, py, 0))
            colors.append(color)

        rows.append("{" + " ".join(colors) + "}")

    img = tk.PhotoImage(master=master, width=size, height=size)
    img.put(" ".join(rows), to=(0, 0))
    _IMG_CACHE[key] = img
    return img


def arrow_image(master, w, color, bg):
    """Thin anti-aliased arrow pointing right, 11 px high."""
    key = ("arrow", w, color, bg)
    cached = _IMG_CACHE.get(key)

    if cached is not None:
        return cached

    h, cy = 11, 5.5
    head = [(w, cy), (w - 9, cy - 3.5), (w - 7, cy), (w - 9, cy + 3.5)]
    rows = []

    for y in range(h):
        colors = []

        for x in range(w):
            line = 0.0

            if x + 0.5 <= w - 7:
                line = _cover(abs(y + 0.5 - cy) - 0.5)

            hits = 0

            if w - 10 <= x <= w:
                hits = sum(
                    _point_in_polygon(x + (i + 0.5) / 4, y + (j + 0.5) / 4,
                                      head)
                    for i in range(4) for j in range(4)
                )

            cover = max(line, hits / 16.0)
            colors.append(_lerp_color(bg, color, cover))

        rows.append("{" + " ".join(colors) + "}")

    img = tk.PhotoImage(master=master, width=w, height=h)
    img.put(" ".join(rows), to=(0, 0))
    _IMG_CACHE[key] = img
    return img


def _knob_orb(master, size, ring, inner, halo, halo_alpha, bg):
    """Light theme thumb: glossy pink orb with a dark rim and optional halo."""
    key = ("orb", size, ring, inner, halo, halo_alpha, bg)
    cached = _IMG_CACHE.get(key)

    if cached is not None:
        return cached

    c = size / 2.0
    r_out = size / 2.0 - 2.5
    r_halo = size / 2.0 - 0.5
    rows = []

    for y in range(size):
        py = y + 0.5
        u = (py - (c - r_out)) / r_out          # 0 top -> 1 centre -> 2 bottom
        body = _lerp_color("#ffc2de", C_PINK, max(0.0, min(1.0, u / 2.0)))

        if u < 1.0:                             # glass sheen on the top half
            body = _lerp_color(body, "#ffffff", 0.55 * (1.0 - max(0.0, u)))

        colors = []

        for x in range(size):
            dist = math.hypot(x + 0.5 - c, py - c)
            color = bg

            if halo_alpha:
                fade = 1.0 - max(0.0, dist - r_out) / max(1.0, r_halo - r_out)
                color = _lerp_color(
                    color, halo, halo_alpha * max(0.0, min(1.0, fade))
                    * _cover(dist - r_halo)
                )

            color = _lerp_color(color, ring, _cover(dist - r_out))
            colors.append(_lerp_color(color, body, _cover(dist - r_out + 1.3)))

        rows.append("{" + " ".join(colors) + "}")

    img = tk.PhotoImage(master=master, width=size, height=size)
    img.put(" ".join(rows), to=(0, 0))
    _IMG_CACHE[key] = img
    return img


def _knob_ring(master, size, ring, inner, halo, halo_alpha, bg):
    """Dark theme thumb: ring + white centre + optional soft halo."""
    key = ("ring", size, ring, inner, halo, halo_alpha, bg)
    cached = _IMG_CACHE.get(key)

    if cached is not None:
        return cached

    c = size / 2.0
    r_ring, r_in = 8.0, 4.6
    r_halo = size / 2.0 - 0.5
    rows = []

    for y in range(size):
        colors = []

        for x in range(size):
            dist = math.hypot(x + 0.5 - c, y + 0.5 - c)
            color = bg

            if halo_alpha:
                fade = (1.0 - max(0.0, dist - r_ring) / max(1.0, r_halo - r_ring))
                color = _lerp_color(
                    color, halo, halo_alpha * max(0.0, min(1.0, fade))
                    * _cover(dist - r_halo)
                )

            color = _lerp_color(color, ring, _cover(dist - r_ring))
            color = _lerp_color(color, inner, _cover(dist - r_in))
            colors.append(color)

        rows.append("{" + " ".join(colors) + "}")

    img = tk.PhotoImage(master=master, width=size, height=size)
    img.put(" ".join(rows), to=(0, 0))
    _IMG_CACHE[key] = img
    return img


def knob_image(master, size, ring, inner, halo, halo_alpha, bg):
    build = _knob_orb if THEME == "light" else _knob_ring
    return build(master, size, ring, inner, halo, halo_alpha, bg)


def _icon_distance(kind, size, px, py):
    """Signed distance of a point (from the icon centre) to the sun/moon."""
    if kind == "moon":
        # crescent = disc minus a shifted disc
        r = size * 0.36
        d_disc = math.hypot(px, py) - r
        d_cut = math.hypot(px - r * 0.62, py + r * 0.5) - r * 0.82
        return max(d_disc, -d_cut)

    # sun = small disc + 8 short rays
    radius = math.hypot(px, py)
    d = radius - size * 0.19
    step = math.pi / 4
    angle = math.atan2(py, px)
    angle -= round(angle / step) * step      # fold into one ray
    qx, qy = radius * math.cos(angle), radius * math.sin(angle)
    qx = max(size * 0.31, min(size * 0.43, qx))
    ray = math.hypot(radius * math.cos(angle) - qx, qy) - size * 0.05
    return min(d, ray)


def theme_icon_image(master, kind, size, color, bg):
    """Anti-aliased sun / crescent-moon icon (cached)."""
    key = ("themeicon", kind, size, color, bg)
    cached = _IMG_CACHE.get(key)

    if cached is not None:
        return cached

    c = size / 2.0
    rows = []

    for y in range(size):
        colors = []

        for x in range(size):
            d = _icon_distance(kind, size, x + 0.5 - c, y + 0.5 - c)
            colors.append(_lerp_color(bg, color, _cover(d)))

        rows.append("{" + " ".join(colors) + "}")

    img = tk.PhotoImage(master=master, width=size, height=size)
    img.put(" ".join(rows), to=(0, 0))
    _IMG_CACHE[key] = img
    return img


class RoundedBox(tk.Frame):
    """Frame with an anti-aliased rounded background. Put widgets in .body"""

    def __init__(self, master, radius=None, fill=None, outline=None,
                 bg=None, pad=(14, 12), hilite=""):
        radius = RADIUS if radius is None else radius
        fill = C_CARD if fill is None else fill
        outline = C_BORDER if outline is None else outline
        bg = C_BG if bg is None else bg
        hilite = C_HILITE if hilite == "" else hilite
        super().__init__(master, bg=bg, bd=0, highlightthickness=0)
        self._hilite = hilite
        self._radius = radius
        self._fill = fill
        self._outline = outline
        self._bgcol = bg
        self._img = None

        self.canvas = tk.Canvas(self, bg=bg, bd=0, highlightthickness=0)
        self.canvas.place(x=0, y=0, relwidth=1, relheight=1)
        self.canvas.bind("<Configure>", self._draw)

        self.body = tk.Frame(self, bg=fill, bd=0, highlightthickness=0)
        self.body.pack(fill="both", expand=True, padx=pad[0], pady=pad[1])
        tk.Misc.lower(self.canvas)

    def style(self, fill=None, outline=None):
        self._fill = fill or self._fill
        self._outline = outline or self._outline
        self.body.configure(bg=self._fill)
        self._draw()

    def retheme(self):
        field = getattr(self, "_role", "card") == "field"
        self._radius = RADIUS_SM if field else RADIUS
        self._hilite = C_HILITE_FIELD if field else C_HILITE
        self._bgcol = remap(self._bgcol)
        self._fill = remap(self._fill)
        self._outline = remap(self._outline)
        self.configure(bg=self._bgcol)
        self.canvas.configure(bg=self._bgcol)
        self.body.configure(bg=self._fill)
        self._draw()

    def _draw(self, _event=None):
        w, h = self.canvas.winfo_width(), self.canvas.winfo_height()

        if w < 6 or h < 6:
            return

        self._img = rounded_image(
            self.canvas, w, h, self._radius, self._fill, self._outline,
            self._bgcol, hilite=self._hilite,
        )
        self.canvas.delete("all")
        self.canvas.create_image(0, 0, image=self._img, anchor="nw")


class Caption(tk.Label):
    """Small uppercase caption used above every control."""

    def __init__(self, master, text, bg=None, **kw):
        bg = C_CARD if bg is None else bg
        super().__init__(
            master, text=text.upper(), bg=bg, fg=C_MUTED,
            font=(FONT, 7, "bold"), anchor="w", **kw,
        )


class NumberField(RoundedBox):
    """Value field shared by every numeric setting: [ - ] value [ + ]."""

    def __init__(self, master, variable, low=None, high=None, step=0.1,
                 decimals=1, on_commit=None, readonly=False, suffix="",
                 width=4, bg=None):
        bg = C_CARD if bg is None else bg
        super().__init__(
            master, radius=RADIUS_SM, fill=C_FIELD, outline=C_FIELD_BORDER,
            bg=bg, pad=(3, 3), hilite=C_HILITE_FIELD,
        )
        self._role = "field"
        self._var = variable
        self._low, self._high = low, high
        self._step, self._decimals = step, decimals
        self._on_commit = on_commit
        self._readonly = readonly
        self._text = tk.StringVar()

        body = self.body

        if not readonly:
            self._minus = self._stepper(body, "\u2212", -1)
            self._minus.pack(side="left")

        self.entry = tk.Entry(
            body, textvariable=self._text, width=width, justify="center",
            bd=0, highlightthickness=0, bg=C_FIELD,
            fg=C_MUTED if readonly else C_TEXT,
            insertbackground=C_PINK, selectbackground=C_PINK,
            selectforeground="#ffffff", font=(FONT, 11, "bold"),
            readonlybackground=C_FIELD, disabledforeground=C_MUTED,
            state="readonly" if readonly else "normal",
        )
        self.entry.pack(side="left", fill="x", expand=True, ipady=0)

        if suffix:
            tk.Label(
                body, text=suffix, bg=C_FIELD, fg=C_FAINT,
                font=(FONT, 10, "bold"),
            ).pack(side="left", padx=(0, 4))

        if not readonly:
            self._plus = self._stepper(body, "+", 1)
            self._plus.pack(side="left")

            for event in ("<Return>", "<FocusOut>"):
                self.entry.bind(event, self._commit)

            self.entry.bind("<FocusIn>", lambda _e: self._focus(True))
            self.entry.bind("<FocusOut>", lambda _e: self._focus(False), "+")
            self.entry.bind("<MouseWheel>", self._wheel)

        self._var.trace_add("write", lambda *_a: self._pull())
        self._pull()

    def set_tint(self, color):
        """Colour of the value (green = lower, red = higher than the map)."""
        if not self._readonly:
            self.entry.configure(fg=color or C_TEXT)

    def _focus(self, on):
        self.style(outline=C_PINK if on else C_FIELD_BORDER)

    def _stepper(self, master, text, direction):
        label = tk.Label(
            master, text=text, bg=C_FIELD, fg=C_FAINT, width=1, padx=3,
            font=(FONT, 11, "bold"), cursor="hand2",
        )
        label.bind("<Enter>", lambda _e: label.config(fg=C_PINK))
        label.bind("<Leave>", lambda _e: label.config(fg=C_FAINT))
        label.bind("<Button-1>", lambda _e: self._nudge(direction))
        return label

    def _wheel(self, event):
        self._nudge(1 if event.delta > 0 else -1)

    # value <-> text -----------------------------------------------------

    def _pull(self):
        raw = self._var.get()

        if isinstance(self._var, tk.StringVar):
            text = str(raw)
        else:
            try:
                text = f"{float(raw):.{self._decimals}f}"
            except (tk.TclError, ValueError):
                text = ""

        self._text.set(text)

    def _number(self):
        text = self._text.get().strip().replace(",", ".")

        try:
            return float(text)
        except ValueError:
            return None

    def _store(self, value):
        if self._low is not None:
            value = max(self._low, value)

        if self._high is not None:
            value = min(self._high, value)

        value = round(value, self._decimals)

        if isinstance(self._var, tk.StringVar):
            self._var.set(
                str(int(value)) if self._decimals == 0 else str(value)
            )
        else:
            self._var.set(value)

        self._pull()

        if self._on_commit:
            self._on_commit()

    def _commit(self, _event=None):
        value = self._number()

        if value is None:
            self._pull()
            return

        self._store(value)

    def _nudge(self, direction):
        value = self._number()

        if value is None:
            return

        self._store(value + direction * self._step)


class ModernButton(tk.Canvas):
    """Flat rounded button: 'primary' (pink) or 'ghost' (outlined)."""

    @staticmethod
    def _palettes():
        if THEME == "light":       # glossy Aero buttons (gradient palettes)
            return {
                "primary": {
                    "normal": PINK_GLOSS, "hover": PINK_GLOSS_HI,
                    "down": PINK_GLOSS_DN, "text": "#ffffff",
                    "shadow": "#a02560",
                },
                "ghost": {
                    "normal": GREY_GLOSS, "hover": GREY_GLOSS_HI,
                    "down": GREY_GLOSS_DN, "text": C_TEXT, "shadow": None,
                },
                "off": {"normal": GLOSS_OFF, "text": "#8a949f",
                        "shadow": None},
            }

        return {                   # flat buttons: (fill, edge)
            "primary": {
                "normal": (C_PINK, C_PINK), "hover": (C_PINK_HI, C_PINK_HI),
                "down": (C_PINK_LO, C_PINK_LO), "text": "#ffffff",
                "shadow": None,
            },
            "ghost": {
                "normal": (C_CARD, C_FIELD_BORDER),
                "hover": (C_CARD_HI, C_PINK),
                "down": (C_FIELD, C_PINK_LO), "text": C_TEXT, "shadow": None,
            },
            "off": {"normal": ("#1b1f2c", "#1b1f2c"), "text": C_FAINT,
                    "shadow": None},
        }

    def __init__(self, master, text, command, kind="primary", height=38,
                 width=10, font=(FONT, 11, "bold"), bg=None, state="normal"):
        bg = C_BG if bg is None else bg
        self._label = text
        self._command = command
        self._kind = kind
        self._font = font
        self._bg = bg
        self._state = state
        self._hover = False
        self._down = False
        self._img = None

        super().__init__(
            master, width=width, height=height, bg=bg,
            highlightthickness=0, bd=0,
            cursor="hand2" if state != "disabled" else "arrow",
        )

        self.bind("<Configure>", self._draw)
        self.bind("<Enter>", self._on_enter)
        self.bind("<Leave>", self._on_leave)
        self.bind("<ButtonPress-1>", self._on_press)
        self.bind("<ButtonRelease-1>", self._on_release)

    def configure(self, cnf=None, **kw):
        if cnf:
            kw = {**cnf, **kw}

        if "state" in kw:
            self._state = kw.pop("state")
            self._hover = self._down = False
            tk.Canvas.configure(
                self,
                cursor="arrow" if self._state == "disabled" else "hand2",
            )

        if "text" in kw:
            self._label = kw.pop("text")

        if "command" in kw:
            self._command = kw.pop("command")

        if kw:
            tk.Canvas.configure(self, **kw)

        self._draw()

    config = configure

    def _draw(self, _event=None):
        w, h = self.winfo_width(), self.winfo_height()

        if w < 8 or h < 8:
            return

        palettes = self._palettes()

        if self._state == "disabled":
            spec = palettes["off"]
            pal = spec["normal"]
        else:
            spec = palettes[self._kind]
            pal = spec["down" if self._down else "hover" if self._hover
                       else "normal"]

        text, shadow = spec["text"], spec["shadow"]

        if THEME == "light":
            self._img = gloss_image(self, w, h, RADIUS_CTRL, pal, self._bg)
        else:
            fill, edge = pal
            self._img = rounded_image(
                self, w, h, RADIUS_CTRL, fill, edge, self._bg,
            )

        self.delete("all")
        self.create_image(0, 0, image=self._img, anchor="nw")
        dy = 1 if (self._down and THEME == "light") else 0

        if shadow:
            self.create_text(
                w // 2 + 1, h // 2 + 1 + dy, text=self._label,
                font=self._font, fill=shadow,
            )

        self.create_text(
            w // 2, h // 2 + dy, text=self._label, font=self._font, fill=text,
        )

    def retheme(self):
        self._bg = remap(self._bg)
        tk.Canvas.configure(self, bg=self._bg)
        self._draw()

    def _enabled(self):
        return self._state != "disabled"

    def _on_enter(self, _event):
        if self._enabled():
            self._hover = True
            self._draw()

    def _on_leave(self, _event):
        self._hover = self._down = False
        self._draw()

    def _on_press(self, _event):
        if self._enabled():
            self._down = True
            self._draw()

    def _on_release(self, event):
        if not self._enabled() or not self._down:
            return

        self._down = False
        self._draw()

        inside = 0 <= event.x < self.winfo_width() \
            and 0 <= event.y < self.winfo_height()

        if inside and self._command:
            self._command()


class ModernSlider(tk.Canvas):
    """Slim rounded slider: grey track, pink fill, ringed round thumb.
    Same idea as ttk.Scale (variable + command on user moves)."""

    TRACK = 6

    @property
    def KNOB(self):
        return 24

    def __init__(self, master, from_, to, variable, command=None,
                 height=24, bg=None, step=None):
        bg = C_CARD if bg is None else bg
        self._from = float(from_)
        self._to = float(to)
        self._step = float(step) if step else None
        self._var = variable
        self._command = command
        self._bgcol = bg
        self._hover = False
        self._drag = False

        super().__init__(
            master, width=10, height=height, bg=bg,
            highlightthickness=0, bd=0, cursor="hand2",
        )

        self.bind("<Configure>", self._draw)
        self.bind("<Enter>", self._on_enter)
        self.bind("<Leave>", self._on_leave)
        self.bind("<ButtonPress-1>", self._on_press)
        self.bind("<B1-Motion>", self._on_motion)
        self.bind("<ButtonRelease-1>", self._on_release)
        self.bind("<MouseWheel>", self._on_wheel)

        # Redraw when the value is changed from outside (Reset, field...).
        self._var.trace_add("write", lambda *_a: self._draw())

    def _bounds(self):
        pad = self.KNOB // 2
        return pad, max(pad + 1, self.winfo_width() - pad)

    def _value(self):
        try:
            return float(self._var.get())
        except (tk.TclError, ValueError):
            return self._from

    def _value_to_x(self, value):
        left, right = self._bounds()
        span = self._to - self._from
        fraction = 0.0 if span == 0 else (value - self._from) / span
        return left + max(0.0, min(1.0, fraction)) * (right - left)

    def _x_to_value(self, x):
        left, right = self._bounds()
        fraction = max(0.0, min(1.0, (x - left) / max(1, right - left)))
        return self._from + fraction * (self._to - self._from)

    def _draw(self, _event=None):
        w, h = self.winfo_width(), self.winfo_height()

        if w < 40 or h < 10:
            return

        self.delete("all")

        cy = h // 2
        left, right = self._bounds()
        thumb_x = int(round(self._value_to_x(self._value())))
        t = self.TRACK

        light = THEME == "light"

        # The track spans the full width (aligned with the captions and
        # fields); only the thumb is kept inside the bounds.
        self._track = slider_track_image(
            self, w, thumb_x, t, light, self._bgcol, C_TRACK, C_PINK,
            C_PINK_HI if light else C_PINK,
        )
        self.create_image(0, cy - (t + 4) // 2, image=self._track, anchor="nw")

        alpha = 0.40 if self._drag else 0.22 if self._hover else 0.0
        self._knob = knob_image(
            self, self.KNOB, C_PINK_LO if light else C_PINK, "#ffffff",
            C_PINK, alpha, self._bgcol,
        )
        self.create_image(thumb_x, cy, image=self._knob)

    def _on_enter(self, _event):
        self._hover = True
        self._draw()

    def _on_leave(self, _event):
        self._hover = False
        self._draw()

    def retheme(self):
        self._bgcol = remap(self._bgcol)
        tk.Canvas.configure(self, bg=self._bgcol)
        self._draw()

    def _set_from_x(self, x):
        self._var.set(self._x_to_value(x))

        if self._command:
            self._command(self._var.get())

        self._draw()

    def _on_press(self, event):
        self._drag = True
        self._set_from_x(event.x)

    def _on_motion(self, event):
        if self._drag:
            self._set_from_x(event.x)

    def _on_release(self, _event):
        self._drag = False
        self._draw()

    def _on_wheel(self, event):
        up = event.delta > 0

        if self._step:
            # Fixed step, always landing on the step grid (1.00 -> 1.05 ->
            # 1.10...), even if the current value is between two notches.
            q = self._value() / self._step
            n = (math.floor(q + 1e-6) + 1) if up else (math.ceil(q - 1e-6) - 1)
            value = round(n * self._step, 4)
        else:
            step = (self._to - self._from) / 20.0
            value = self._value() + (step if up else -step)

        self._var.set(max(self._from, min(self._to, value)))

        if self._command:
            self._command(self._var.get())

        self._draw()


class Toggle(tk.Frame):
    """Switch (dark) / glossy Windows 7 check box (light) + label, bound
    to a BooleanVar."""

    @property
    def W(self):
        return 34

    @property
    def H(self):
        return 20

    def __init__(self, master, text, variable, command=None, bg=None):
        bg = C_CARD if bg is None else bg
        super().__init__(master, bg=bg, bd=0, highlightthickness=0)
        self._var = variable
        self._command = command
        self._bgcol = bg
        self._img = None

        self.canvas = tk.Canvas(
            self, width=self.W, height=self.H, bg=bg, bd=0,
            highlightthickness=0, cursor="hand2",
        )
        self.canvas.pack(side="left")

        self.label = tk.Label(
            self, text=text, bg=bg, fg=C_TEXT, font=(FONT, 9),
            cursor="hand2",
        )
        self.label.pack(side="left", padx=(10, 0))

        for widget in (self.canvas, self.label):
            widget.bind("<Button-1>", self._toggle)

        self._var.trace_add("write", lambda *_a: self._draw())
        self._draw()

    def retheme(self):
        self._bgcol = remap(self._bgcol)
        self.configure(bg=self._bgcol)
        self.canvas.configure(bg=self._bgcol, width=self.W, height=self.H)
        self.label.configure(bg=self._bgcol, fg=C_TEXT)
        self._draw()

    def _toggle(self, _event=None):
        self._var.set(not self._var.get())

        if self._command:
            self._command()

    def _draw(self):
        if THEME == "light":
            self._draw_check()
        else:
            self._draw_switch()

    def _draw_switch(self):
        on = bool(self._var.get())
        key = ("toggle", on, self._bgcol)
        w, h = self.W, self.H
        img = _IMG_CACHE.get(key)

        if img is None:
            track = C_PINK if on else C_TRACK
            kx = w - h / 2.0 if on else h / 2.0
            kr = h / 2.0 - 3
            rows = []

            for y in range(h):
                colors = []

                for x in range(w):
                    d = _sdf_round_rect(x + 0.5, y + 0.5, w, h, h / 2.0)
                    color = _lerp_color(self._bgcol, track, _cover(d))
                    dk = math.hypot(x + 0.5 - kx, y + 0.5 - h / 2.0) - kr
                    colors.append(_lerp_color(color, "#ffffff", _cover(dk)))

                rows.append("{" + " ".join(colors) + "}")

            img = tk.PhotoImage(master=self.canvas, width=w, height=h)
            img.put(" ".join(rows), to=(0, 0))
            _IMG_CACHE[key] = img

        self._img = img
        self.canvas.delete("all")
        self.canvas.create_image(0, 0, image=img, anchor="nw")

    def _draw_check(self):
        on = bool(self._var.get())
        box = ("#ffffff", "#f1f4f8", "#dde5ee", "#edf1f6", "#7f93ad")
        # Same canvas as the switch (34x20): the box is centred in it so the
        # label stays exactly where it is in the dark theme.
        size = 18
        ox, oy = (self.W - size) // 2, (self.H - size) // 2
        self._img = check_box_image(
            self.canvas, size, box, self._bgcol, on, C_PINK_LO, C_PINK,
        )
        c = self.canvas
        c.delete("all")
        c.create_image(ox, oy, image=self._img, anchor="nw")


class Separator(tk.Frame):
    """Thin divider (etched in the light theme, flat in the dark one)."""

    def __init__(self, master):
        super().__init__(master, bg=C_CARD, bd=0, highlightthickness=0)
        self._build()

    def _build(self):
        for child in self.winfo_children():
            child.destroy()

        if THEME == "light":
            tk.Frame(self, bg="#c3d1e3", height=1).pack(
                fill="x", pady=(11, 0),
            )
            tk.Frame(self, bg="#ffffff", height=1).pack(
                fill="x", pady=(0, 10),
            )
        else:
            tk.Frame(self, bg=C_BORDER, height=1).pack(fill="x", pady=11)

    def retheme(self):
        self.configure(bg=C_CARD)
        self._build()
        return True                 # children already use the new colours


_RECOLOR_OPTIONS = (
    "bg", "fg", "insertbackground", "selectbackground",
    "readonlybackground", "disabledforeground",
)


def retheme_tree(widget):
    """Live theme switch: recolour every widget in place (nothing is
    destroyed, so the window never closes or flickers)."""
    method = getattr(widget, "retheme", None)

    if callable(method):
        if method():
            return
    else:
        for option in _RECOLOR_OPTIONS:
            try:
                current = str(widget.cget(option))
            except tk.TclError:
                continue

            new = remap(current)

            if new != current:
                widget.configure(**{option: new})

    for child in widget.winfo_children():
        retheme_tree(child)


class ThemeButton(tk.Canvas):
    """Small sun / moon button: switches between dark and light mode."""

    SIZE = 20

    def __init__(self, master, command, bg=None):
        bg = C_BG if bg is None else bg
        super().__init__(
            master, width=self.SIZE, height=self.SIZE, bg=bg, bd=0,
            highlightthickness=0, cursor="hand2",
        )
        self._bgcol = bg
        self._command = command
        self._hover = False
        self._img = None

        self.bind("<Enter>", self._on_enter)
        self.bind("<Leave>", self._on_leave)
        self.bind("<Button-1>", lambda _e: self._command())
        self._draw()

    def _on_enter(self, _event):
        self._hover = True
        self._draw()

    def _on_leave(self, _event):
        self._hover = False
        self._draw()

    def retheme(self):
        self._bgcol = remap(self._bgcol)
        self.configure(bg=self._bgcol)
        self._draw()

    def _draw(self):
        # The icon shows what a click switches to: sun in dark mode,
        # moon in light mode.
        kind = "sun" if THEME == "dark" else "moon"
        color = C_PINK if self._hover else C_MUTED
        self._img = theme_icon_image(self, kind, self.SIZE, color, self._bgcol)
        self.delete("all")
        self.create_image(0, 0, image=self._img, anchor="nw")


def find_background(osu_path):
    """Background image named in the [Events] section of a .osu file."""
    try:
        with open(osu_path, encoding="utf-8-sig", errors="replace") as file:
            lines = file.read().splitlines()
    except OSError:
        return None

    inside = False

    for line in lines:
        text = line.strip()

        if text.startswith("["):
            inside = text == "[Events]"
            continue

        if inside and re.match(r"0\s*,\s*0\s*,", text):
            found = re.search(r'"([^"]+)"', text)

            if found:
                name = found.group(1).replace("\\", os.sep).replace("/", os.sep)
                path = os.path.normpath(
                    os.path.join(os.path.dirname(osu_path), name)
                )
                return path if os.path.isfile(path) else None

    return None


def round_photo(img, w, h, r, bg, border):
    """Round the corners of a PhotoImage (anti-aliased) + 1px border."""
    points = set()

    for y in range(h):
        if y < r or y >= h - r:
            for x in range(r):
                points.add((x, y))
                points.add((w - 1 - x, y))

        points.add((0, y))
        points.add((w - 1, y))

    for x in range(w):
        points.add((x, 0))
        points.add((x, h - 1))

    for x, y in points:
        d = _sdf_round_rect(x + 0.5, y + 0.5, w, h, r)
        raw = img.get(x, y)

        if isinstance(raw, str):
            raw = [int(v) for v in raw.split()]

        pixel = "#%02x%02x%02x" % tuple(raw[:3])
        mixed = _lerp_color(border, pixel, _cover(d + 1))
        img.put(_lerp_color(bg, mixed, _cover(d)), to=(x, y))


class MapCard(tk.Canvas):
    """Selected-map card: the map's own background (darkened) with the
    title, difficulty and star rating drawn over it."""

    HEIGHT = 80

    @property
    def DARKEN(self):
        return 0.62 if THEME == "light" else 0.42

    def __init__(self, master, bg=None):
        bg = C_BG if bg is None else bg
        super().__init__(
            master, width=10, height=self.HEIGHT, bg=bg,
            highlightthickness=0, bd=0,
        )
        self._bgcol = bg
        self._first = ""
        self._second = ""
        self._second_style = ("#ffffff", (FONT, 11, "bold"))
        self._stars = "-"
        self._show_stars = True
        self._bg_path = None
        self._photo = None
        self._photo_size = None
        self._plain = None
        self._cache = {}
        self._badge_cache = {}
        self._badge_img = None
        self._job = 0

        self.bind("<Configure>", self._on_configure)

    # ----- content -----------------------------------------------------

    def set_text(self, first, second, color, font, stars=True):
        self._first, self._second = first, second
        self._show_stars = stars
        self._second_style = (color, font)
        self._draw()

    def set_stars(self, text):
        self._stars = text
        self._draw()

    def set_background(self, path):
        if path == self._bg_path:
            return

        self._bg_path = path
        self._photo = None
        self._draw()
        self._request()

    def retheme(self):
        self._bgcol = remap(self._bgcol)
        self.configure(bg=self._bgcol)
        # Background pictures are baked with the theme (darkening, border).
        self._cache.clear()
        self._photo = None
        self._job += 1
        self._draw()
        self._request()

    # ----- background rendering (ffmpeg crops + darkens it) -------------

    def _on_configure(self, _event=None):
        size = (self.winfo_width(), self.winfo_height())

        if self._photo is not None and self._photo_size != size:
            self._photo = None

        self._draw()

        if self._photo is None:
            self._request()

    def _request(self):
        w, h = self.winfo_width(), self.winfo_height()

        if not self._bg_path or w < 40 or h < 20:
            return

        key = (self._bg_path, w, h)
        cached = self._cache.get(key)

        if cached is not None:
            self._photo, self._photo_size = cached, (w, h)
            self._draw()
            return

        ffmpeg = find_ffmpeg()

        if not ffmpeg:
            return

        self._job += 1
        threading.Thread(
            target=self._render, args=(self._job, key, ffmpeg), daemon=True,
        ).start()

    def _render(self, job, key, ffmpeg):
        path, w, h = key
        handle, out = tempfile.mkstemp(suffix=".png", prefix="trainer_bg_")
        os.close(handle)
        k = self.DARKEN
        vf = (
            f"scale={w}:{h}:force_original_aspect_ratio=increase,"
            f"crop={w}:{h},"
            f"colorchannelmixer=rr={k}:gg={k}:bb={k}"
        )

        if THEME == "light":     # glassy sheen on the top half
            vf += ",drawbox=x=0:y=0:w=iw:h=ih/2:color=white@0.14:t=fill"

        try:
            subprocess.run(
                [
                    ffmpeg, "-nostdin", "-v", "error", "-y", "-i", path, "-vf",
                    vf,
                    "-frames:v", "1", "-pix_fmt", "rgb24", out,
                ],
                check=True, timeout=20, stdin=subprocess.DEVNULL,
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
            )
            ok = os.path.getsize(out) > 0
        except Exception:
            ok = False

        try:
            self.after(0, lambda: self._loaded(job, key, out, ok))
        except (RuntimeError, tk.TclError):
            pass

    def _loaded(self, job, key, out, ok):
        photo = None

        try:
            if ok and job == self._job and key[0] == self._bg_path:
                photo = tk.PhotoImage(master=self, file=out)
                round_photo(
                    photo, key[1], key[2], RADIUS, self._bgcol, C_BORDER,
                )
        except tk.TclError:
            photo = None
        finally:
            try:
                os.remove(out)
            except OSError:
                pass

        if photo is None:
            return

        if len(self._cache) > 12:
            self._cache.clear()

        self._cache[key] = photo
        self._photo, self._photo_size = photo, (key[1], key[2])
        self._draw()

    # ----- drawing ------------------------------------------------------

    def _fit(self, text, font, limit):
        from tkinter import font as tkfont

        measure = tkfont.Font(font=font).measure

        if measure(text) <= limit:
            return text

        while text and measure(text + "\u2026") > limit:
            text = text[:-1]

        return text + "\u2026"

    @staticmethod
    def _in_polygon(x, y, points):
        inside = False
        n = len(points)

        for i in range(n):
            x1, y1 = points[i]
            x2, y2 = points[(i + 1) % n]

            if (y1 > y) != (y2 > y) and x < (x2 - x1) * (y - y1) / (y2 - y1) + x1:
                inside = not inside

        return inside

    def _badge_image(self, base, left, top, width, height, fill, ink, star,
                     glossy=False):
        """Pill (+ star) composited anti-aliased over the card pixels."""
        key = (id(base), left, top, width, fill, ink, star, glossy)
        cached = self._badge_cache.get(key)

        if cached is not None:
            return cached[0]

        radius = height / 2.0
        bw, bh = base.width(), base.height()
        points = None

        if star:
            sx, sy = 16.0, height / 2.0
            points = []

            for i in range(10):
                angle = -math.pi / 2 + i * math.pi / 5
                rad = 6.0 if i % 2 == 0 else 2.5
                points.append((sx + rad * math.cos(angle),
                               sy + rad * math.sin(angle)))

        # Light theme: glossy Aero pill (same recipe as the buttons).
        if glossy:
            t1 = _lerp_color(fill, "#ffffff", 0.50)
            t2 = _lerp_color(fill, "#ffffff", 0.28)
            b1 = fill
            b2 = _lerp_color(fill, "#ffffff", 0.14)
            edge = _lerp_color(fill, "#000000", 0.45)

        rows = []

        for y in range(height):
            if glossy:
                py, half = y + 0.5, height / 2.0
                grad = (_lerp_color(t1, t2, py / half) if py < half
                        else _lerp_color(b1, b2, (py - half) / half))
                sheen = _lerp_color(grad, "#ffffff", 0.55)

            colors = []

            for x in range(width):
                bx, by = left + x, top + y

                if 0 <= bx < bw and 0 <= by < bh:
                    raw = base.get(bx, by)

                    if isinstance(raw, str):
                        raw = [int(v) for v in raw.split()]

                    pixel = "#%02x%02x%02x" % tuple(raw[:3])
                else:
                    pixel = self._bgcol

                d = _sdf_round_rect(x + 0.5, y + 0.5, width, height, radius)
                if glossy:
                    color = _lerp_color(pixel, edge, _cover(d))
                    color = _lerp_color(color, sheen, _cover(d + 1))
                    color = _lerp_color(color, grad, _cover(d + 2))
                else:
                    color = _lerp_color(pixel, fill, _cover(d))

                if points and abs(x - 16) <= 8 and abs(y - height / 2) <= 8:
                    hits = sum(
                        self._in_polygon(x + (i + 0.5) / 4, y + (j + 0.5) / 4,
                                         points)
                        for i in range(4) for j in range(4)
                    )

                    if hits:
                        color = _lerp_color(color, ink, hits / 16.0)

                colors.append(color)

            rows.append("{" + " ".join(colors) + "}")

        img = tk.PhotoImage(master=self, width=width, height=height)
        img.put(" ".join(rows), to=(0, 0))

        if len(self._badge_cache) > 30:
            self._badge_cache.clear()

        # Keep `base` referenced so its id() can't be reused by another image.
        self._badge_cache[key] = (img, base)
        return img

    def _draw_star_badge(self, right, cy, base):
        """osu!-website style pill: star + rating on the gradient colour.
        Returns the badge width."""
        from tkinter import font as tkfont

        match = re.search(r"\d+(?:\.\d+)?", self._stars)
        font = (FONT, 12, "bold")
        height = 26

        if not match:
            label = self._stars.replace("*", "").strip() or "?"
            width = tkfont.Font(font=font).measure(label) + 24
            fill, ink = "#3a3a3a", "#ffffff"
        else:
            label = match.group(0)
            value = float(label)
            width = tkfont.Font(font=font).measure(label) + 40
            fill, ink = star_color(value), star_text_color(value)

        left, top = int(right - width), int(cy - height // 2)

        if base is not None:
            self._badge_img = self._badge_image(
                base, left, top, int(width), height, fill, ink, bool(match),
                THEME == "light",
            )
            self.create_image(left, top, image=self._badge_img, anchor="nw")

        tx = right - 12 if match else left + width / 2
        anchor = "e" if match else "center"

        if THEME == "light" and ink != "#ffffff":
            # Soft white relief under dark text, like Aero captions.
            self.create_text(
                tx, cy + 1, text=label, font=font, anchor=anchor,
                fill=_lerp_color(fill, "#ffffff", 0.6),
            )

        self.create_text(
            tx, cy, text=label, font=font, fill=ink, anchor=anchor,
        )

        return width

    def _draw(self, _event=None):
        w, h = self.winfo_width(), self.winfo_height()

        if w < 40 or h < 20:
            return

        self.delete("all")

        if self._photo is not None:
            self.create_image(0, 0, image=self._photo, anchor="nw")
            shadow = "#000000"
        else:
            if THEME == "light":
                self._plain = gloss_image(
                    self, w, h, RADIUS, PINK_GLOSS, self._bgcol,
                )
                shadow = "#a02560"
            else:
                self._plain = rounded_image(
                    self, w, h, RADIUS, C_CARD, C_BORDER, self._bgcol,
                )
                shadow = None

            self.create_image(0, 0, image=self._plain, anchor="nw")

        def text(x, y, value, font, fill, anchor):
            if shadow:
                self.create_text(
                    x + 1, y + 1, text=value, font=font, fill=shadow,
                    anchor=anchor,
                )

            self.create_text(
                x, y, text=value, font=font, fill=fill, anchor=anchor,
            )

        stars_w = 0

        if self._show_stars and self._stars.strip() not in ("", "-"):
            stars_w = self._draw_star_badge(
                w - 18, h // 2,
                self._photo if self._photo is not None else self._plain,
            ) + 12

        limit = w - 36 - stars_w
        title_font = (FONT, 12, "bold")
        color, font = self._second_style

        text(
            18, int(h * 0.36), self._fit(self._first, title_font, limit),
            title_font, "#ffffff" if THEME == "light" else C_TEXT, "w",
        )
        text(
            18, int(h * 0.68), self._fit(self._second, font, limit),
            font, color, "w",
        )


class Segmented(tk.Frame):
    """Pill-shaped segmented control bound to a StringVar."""

    def __init__(self, master, variable, values, bg=None, height=30):
        bg = C_CARD if bg is None else bg
        super().__init__(master, bg=bg, bd=0, highlightthickness=0)
        self._var = variable
        self._values = list(values)
        self._bgcol = bg
        self._img = None
        self._hover = None

        self.canvas = tk.Canvas(
            self, width=10, height=height, bg=bg, bd=0,
            highlightthickness=0, cursor="hand2",
        )
        self.canvas.pack(fill="x")
        self.canvas.bind("<Configure>", self._draw)
        self.canvas.bind("<Button-1>", self._click)
        self.canvas.bind("<Motion>", self._motion)
        self.canvas.bind("<Leave>", self._leave)
        self._var.trace_add("write", lambda *_a: self._draw())

    def retheme(self):
        self._bgcol = remap(self._bgcol)
        self.configure(bg=self._bgcol)
        self.canvas.configure(bg=self._bgcol)
        self._draw()

    def _index_at(self, x):
        w = max(1, self.canvas.winfo_width())
        return min(len(self._values) - 1, max(0, int(x * len(self._values) / w)))

    def _click(self, event):
        self._var.set(self._values[self._index_at(event.x)])

    def _motion(self, event):
        index = self._index_at(event.x)

        if index != self._hover:
            self._hover = index
            self._draw()

    def _leave(self, _event):
        self._hover = None
        self._draw()

    def _draw(self, _event=None):
        c = self.canvas
        w, h = c.winfo_width(), c.winfo_height()

        if w < 20 or h < 10:
            return

        n = len(self._values)
        seg = w / n
        self._img = rounded_image(
            c, w, h, RADIUS_CTRL, C_FIELD, C_FIELD_BORDER, self._bgcol,
            hilite=C_HILITE_FIELD,
        )
        c.delete("all")
        c.create_image(0, 0, image=self._img, anchor="nw")

        current = self._var.get()

        for i, value in enumerate(self._values):
            x0 = int(round(i * seg))
            x1 = int(round((i + 1) * seg))
            selected = value == current

            if selected:
                inset = 2 if THEME == "light" else 3
                pw, ph = x1 - x0 - 2 * inset, h - 2 * inset

                if THEME == "light":
                    self._pill = gloss_image(
                        c, pw, ph, RADIUS_SM, PINK_GLOSS, C_FIELD,
                    )
                else:
                    self._pill = rounded_image(
                        c, pw, ph, RADIUS_SM, C_PINK, None, C_FIELD,
                    )

                # Keep a reference per segment (PhotoImage is garbage
                # collected otherwise).
                setattr(self, f"_pill{i}", self._pill)
                c.create_image(x0 + inset, inset, image=self._pill, anchor="nw")

            colour = "#ffffff" if selected else (
                C_TEXT if i == self._hover else C_MUTED
            )
            c.create_text(
                (x0 + x1) // 2, h // 2, text=value,
                font=(FONT, 9, "bold"), fill=colour,
            )


class TrainerApp:
    _link_color = C_IDLE

    def __init__(self, root):
        self.root = root
        self.root.title(APP_NAME)
        self.set_icon()

        self.selected_path = None
        self.current_path = None
        self.osu_state = "not running"
        self.is_converting = False
        self.base_bpm = None
        self.orig_diff = None

        self.rate_var = tk.DoubleVar(value=1.0)
        self.exact_rate = 1.0          # real rate: it makes the BPM a whole number
        self.bpm_var = tk.StringVar(value="-")
        self.old_bpm_var = tk.StringVar(value="-")
        self.ar_var = tk.DoubleVar(value=9.0)
        self.od_var = tk.DoubleVar(value=8.0)
        self.cs_var = tk.DoubleVar(value=4.0)
        self.hp_var = tk.DoubleVar(value=5.0)
        self.compensate_var = tk.BooleanVar(value=True)
        self.pitch_var = tk.BooleanVar(value=False)
        self.mirror_var = tk.StringVar(value=MIRROR_CHOICES[0][0])
        self.intensity_var = tk.DoubleVar(value=1.00)
        self.intensity_text_var = tk.StringVar(value="1.0x")
        self.link_status_var = tk.StringVar()
        self.status_var = tk.StringVar(value=STATE_HINTS["not running"])
        self.diff_var = tk.StringVar(value="")

        self.map_info = ""
        self.osu_exe = ""

        self.stars_var = tk.StringVar(value="-")
        self.map_data = None
        self.star_base = None          # {"game", "calc", "md5"} of the map
        self.map_gen = 0               # bumped on every map change
        self.preview_seq = 0           # bumped on every settings change
        self._stars_job = None
        self._bad_polls = 0
        self.last_prediction = None

        self.setup_style()
        self.build_ui()
        self.fit_to_smallest_size()

        for variable in (
            self.rate_var, self.ar_var, self.od_var, self.cs_var,
            self.hp_var, self.intensity_var, self.mirror_var,
        ):
            variable.trace_add("write", lambda *_: self.request_stars())

        threading.Thread(target=self._watch_loop, daemon=True).start()

    # ----- window ----------------------------------------------------------

    def set_icon(self):
        try:
            self.icons = [
                tk.PhotoImage(data="".join(parts))
                for parts in ICON_PNG_B64
            ]
            self.root.iconphoto(True, *self.icons)
        except tk.TclError:
            pass

    WINDOW_W = 378
    BPM_W = 118            # width of each BPM bubble

    def fit_to_smallest_size(self):
        """Open at the smallest size that still shows every control."""
        self.root.update_idletasks()

        width = max(self.WINDOW_W, self.root.winfo_reqwidth())
        height = self.root.winfo_reqheight()

        self.root.geometry(f"{width}x{height}")
        self.root.resizable(False, False)

        self.root.update_idletasks()
        self.dark_title_bar()
        self.root.after(150, self.dark_title_bar)

    def dark_title_bar(self, window=None):
        """Windows 10/11: title bar tinted like the current theme."""
        if sys.platform != "win32":
            return

        try:
            import ctypes

            hwnd = ctypes.windll.user32.GetParent(
                (window or self.root).winfo_id()
            )
            rgb = _hex_rgb(C_BG)
            colorref = rgb[0] | (rgb[1] << 8) | (rgb[2] << 16)

            dark = THEME == "dark"

            for attribute, value in (
                (20, int(dark)),    # immersive dark mode
                (19, int(dark)),    # same, older Windows 10 builds
                (35, colorref),     # caption colour (Windows 11)
                (36, 0x00f8efec if dark else 0x003c2b1e),  # caption text
            ):
                ctypes.windll.dwmapi.DwmSetWindowAttribute(
                    hwnd, attribute, ctypes.byref(ctypes.c_int(value)), 4,
                )
        except Exception:
            pass

    def setup_style(self):
        """Dark surface, pink accent. Every control is a custom widget, so
        there is almost nothing left to style in ttk."""
        self.root.configure(bg=C_BG)

        # Clicking anywhere that is not a text field takes the focus away
        # from the fields, which commits the value being typed.
        self.root.bind(
            "<Button-1>",
            lambda e: e.widget.focus_set()
            if not isinstance(e.widget, tk.Entry) else None,
            "+",
        )

    # ----- small layout helpers ------------------------------------------

    def _separator(self, parent):
        Separator(parent).pack(fill="x")

    def _slider_field(self, parent, caption, variable, low, high,
                      on_field, on_slide):
        """Rate and Spacing both use this: caption on top, then the value
        field with the slider right next to it. Same look, same spacing."""
        Caption(parent, caption).pack(fill="x", pady=(0, 3))

        row = tk.Frame(parent, bg=C_CARD)
        row.pack(fill="x")

        field = NumberField(
            row, variable, low=low, high=high, step=0.05, decimals=2,
            on_commit=on_field, width=4,
        )
        field.pack(side="left")

        slider = ModernSlider(
            row, from_=low, to=high, variable=variable, command=on_slide,
            height=28, step=0.05,
        )
        slider.pack(side="left", fill="x", expand=True, padx=(10, 0))

        return field, slider

    def _fields_row(self, parent, items):
        """Row of equal columns: caption on top, NumberField below."""
        row = tk.Frame(parent, bg=C_CARD)
        row.pack(fill="x")
        fields = {}

        for column, (caption, field_kwargs) in enumerate(items):
            row.columnconfigure(column, weight=1, uniform="cols")
            pad = (0 if column == 0 else 6, 0)

            cell = tk.Frame(row, bg=C_CARD)
            cell.grid(row=0, column=column, sticky="ew", padx=pad)

            Caption(cell, caption).pack(fill="x", pady=(0, 3))
            fields[caption] = NumberField(cell, width=3, **field_kwargs)
            fields[caption].pack(fill="x")

        return fields

    def build_ui(self):
        main = tk.Frame(self.root, bg=C_BG)
        main.pack(fill="both", expand=True, padx=4, pady=4)

        # ----- selected map (its background, darkened) + star rating ----
        self.map_card = MapCard(main)
        self.map_card.pack(fill="x")

        def show_stars(*_args):
            self.map_card.set_stars(self.stars_var.get())

        self.stars_var.trace_add("write", show_stars)
        show_stars()

        # Title on the first line, difficulty always on the line below.
        self.status_var.trace_add("write", self.refresh_map_card)
        self.diff_var.trace_add("write", self.refresh_map_card)
        self.refresh_map_card()

        # ----- settings -------------------------------------------------
        card = RoundedBox(main, pad=(10, 7))
        card.pack(fill="x", pady=(6, 0))
        body = card.body

        # AR / OD / CS / HP
        param_fields = self._fields_row(body, [
            (label, dict(
                variable=variable, low=low, high=high, step=0.1,
                decimals=1,
            ))
            for label, variable, low, high in (
                ("AR", self.ar_var, 0, 11),
                ("OD", self.od_var, 0, 11),
                ("CS", self.cs_var, 0, 10),
                ("HP", self.hp_var, 0, 10),
            )
        ])

        self._separator(body)

        # Tempo
        self._slider_field(
            body, "Rate", self.rate_var, RATE_MIN, RATE_MAX,
            on_field=self.on_rate_changed, on_slide=self.on_rate_scale,
        )

        # Old BPM (left edge) -> New BPM (right edge): the arrow is drawn
        # across the whole gap between the two bubbles.
        bpm = tk.Frame(body, bg=C_CARD)
        bpm.pack(fill="x", pady=(9, 0))
        bpm.columnconfigure(0, minsize=self.BPM_W)
        bpm.columnconfigure(1, weight=1)
        bpm.columnconfigure(2, minsize=self.BPM_W)

        old_cell = tk.Frame(bpm, bg=C_CARD)
        old_cell.grid(row=0, column=0, sticky="ew")
        Caption(old_cell, "Old BPM").pack(fill="x", pady=(0, 3))
        old_field = NumberField(
            old_cell, self.old_bpm_var, decimals=0, readonly=True,
            width=3,
        )
        old_field.pack(fill="x")

        arrow = tk.Canvas(
            bpm, width=10, height=10, bg=C_CARD, bd=0, highlightthickness=0,
        )
        arrow.grid(row=0, column=1, sticky="nsew", padx=10)

        def draw_arrow(_event=None):
            w, h = arrow.winfo_width(), arrow.winfo_height()

            if w < 16 or h < 10:
                return

            field_h = old_field.winfo_height()
            field_h = field_h if field_h >= 10 else 28
            cy = h - field_h // 2

            arrow.delete("all")
            arrow._img = arrow_image(arrow, w - 4, C_FAINT, C_CARD)
            arrow.create_image(2, cy - 5, image=arrow._img, anchor="nw")

        arrow.bind("<Configure>", draw_arrow)
        self._draw_arrow = draw_arrow
        old_field.bind("<Configure>", draw_arrow, "+")

        new_cell = tk.Frame(bpm, bg=C_CARD)
        new_cell.grid(row=0, column=2, sticky="ew")
        Caption(new_cell, "New BPM").pack(fill="x", pady=(0, 3))
        self.bpm_field = NumberField(
            new_cell, self.bpm_var, low=1, step=1, decimals=0,
            on_commit=self.on_bpm_entered, width=3,
        )
        self.bpm_field.pack(fill="x")

        self._separator(body)

        # Spacing intensity + mirror
        self._slider_field(
            body, "Spacing", self.intensity_var,
            SPACING_MIN_MULTIPLIER, 3.00,
            on_field=self.on_scale, on_slide=self.on_scale,
        )

        self._separator(body)

        mirror = tk.Frame(body, bg=C_CARD)
        mirror.pack(fill="x")
        Caption(mirror, "Mirror").pack(fill="x", pady=(0, 3))
        Segmented(
            mirror, self.mirror_var,
            [label for label, _code in MIRROR_CHOICES],
        ).pack(fill="x")

        self._separator(body)

        # Options
        Toggle(
            body, "Scale AR/OD",
            self.compensate_var, command=self.on_rate_changed,
        ).pack(anchor="w")

        Toggle(
            body, "Change pitch", self.pitch_var,
        ).pack(anchor="w", pady=(8, 0))

        # ----- actions: Reset (1/3) + Generate (2/3) --------------------
        actions = tk.Frame(main, bg=C_BG)
        actions.pack(fill="x", pady=(8, 0))
        actions.columnconfigure(0, weight=1, uniform="act")
        actions.columnconfigure(1, weight=2, uniform="act")

        ModernButton(
            actions, text="Reset", kind="ghost", height=42,
            font=(FONT, 10, "bold"), bg=C_BG,
            command=lambda: self.reset_trainer(spacing=True),
        ).grid(row=0, column=0, sticky="ew", padx=(0, 10))

        self.convert_button = ModernButton(
            actions, text="Generate map", kind="primary", height=42,
            font=(FONT, 11, "bold"), bg=C_BG, state="disabled",
            command=self.convert,
        )
        self.convert_button.grid(row=0, column=1, sticky="ew")

        # Footer: credits centred, light/dark switch in the bottom-right.
        footer = tk.Frame(main, bg=C_BG)
        footer.pack(fill="x", pady=(3, 0))
        footer.columnconfigure(0, minsize=ThemeButton.SIZE)
        footer.columnconfigure(1, weight=1)
        footer.columnconfigure(2, minsize=ThemeButton.SIZE)

        tk.Label(
            footer, text=CREDITS, bg=C_BG, fg=C_FAINT, font=(FONT, 7),
            anchor="center",
        ).grid(row=0, column=1, sticky="ew")

        self.theme_button = ThemeButton(footer, command=self.toggle_theme)
        self.theme_button.grid(row=0, column=2, sticky="e")

        self.ar_field = param_fields["AR"]
        self.od_field = param_fields["OD"]
        self.cs_field = param_fields["CS"]
        self.hp_field = param_fields["HP"]

        for variable in (
            self.bpm_var, self.ar_var, self.od_var, self.cs_var, self.hp_var,
        ):
            variable.trace_add("write", self.refresh_tints)

        self.refresh_tints()
        self.refresh_link_status()

    # ----- light / dark theme ------------------------------------------

    def toggle_theme(self):
        self.apply_theme("light" if THEME == "dark" else "dark")

    def apply_theme(self, name):
        """Restyle the live window: same widgets, new colours."""
        if name not in THEMES or name == THEME:
            return

        save_theme_name(name)
        set_theme(name)

        self.root.configure(bg=C_BG)
        retheme_tree(self.root)

        self._draw_arrow()
        self.refresh_tints()
        self.refresh_map_card()
        self.dark_title_bar()


    @staticmethod
    def _as_number(variable):
        try:
            return float(str(variable.get()).replace(",", "."))
        except (tk.TclError, ValueError):
            return None

    @staticmethod
    def _tint_for(current, original):
        """Green when lower than the original map, red when higher."""
        if current is None or original is None:
            return C_TEXT

        if current < original - 1e-9:
            return C_OK

        if current > original + 1e-9:
            return C_ERR

        return C_TEXT

    def refresh_tints(self, *_args):
        orig = self.orig_diff
        base_bpm = self._round_bpm(self.base_bpm) if self.base_bpm else None

        bpm = self._as_number(self.bpm_var)
        self.bpm_field.set_tint(self._tint_for(bpm, base_bpm))

        for field, variable, key in (
            (self.ar_field, self.ar_var, "ar"),
            (self.od_field, self.od_var, "od"),
            (self.cs_field, self.cs_var, "cs"),
            (self.hp_field, self.hp_var, "hp"),
        ):
            value = self._as_number(variable)
            original = round(orig[key], 1) if orig else None

            if value is not None:
                value = round(value, 1)

            field.set_tint(self._tint_for(value, original))

    def refresh_map_card(self, *_args):
        text = self.status_var.get()
        difficulty = self.diff_var.get()

        if len(text) <= 46:
            first, second = text, difficulty
            second_style = ("#ffffff", (FONT, 11, "bold"))
        else:
            # Long messages (hints, errors) use both lines.
            lines = textwrap.wrap(text, 42, break_on_hyphens=False) or [""]
            first = lines[0]
            second = shorten(" ".join(lines[1:]), 46)
            second_style = (
                "#ffe6f2" if THEME == "light" else C_MUTED, (FONT, 11),
            )

        self.map_card.set_text(
            first, second, second_style[0], second_style[1],
            stars=len(text) <= 46,
        )

    def refresh_link_status(self):
        state = self.osu_state

        if state == "connected":
            text, color = "osu! connected", C_OK
        elif state == "not running":
            text, color = "osu! not running", C_IDLE
        else:
            text, color = f"osu!: {state}", C_ERR

        self.link_status_var.set(text)
        self._link_color = color

        if getattr(self, "header", None) is not None:
            self.draw_header()

    # ----- reading the game ------------------------------------------------

    def _watch_loop(self):
        reader = OsuReader()

        while True:
            time.sleep(0.7)

            try:
                result = reader.poll()
            except Exception as error:      # keep the watcher alive
                result = {
                    "state": "unreadable",
                    "path": "",
                    "error": f"{type(error).__name__}: {error}",
                }

            try:
                self.root.after(0, lambda r=result: self._on_poll(r))
            except (RuntimeError, tk.TclError):
                return

    def _on_poll(self, result):
        state = result["state"]
        self.osu_exe = result.get("exe") or self.osu_exe

        if state == "connected":
            self._bad_polls = 0
        elif self.osu_state == "connected":
            # A short glitch (osu! switching maps) must not wipe the map
            # and the stars: only react if it lasts for a few polls.
            self._bad_polls += 1

            if self._bad_polls < 3:
                return

        if state != self.osu_state:
            self.osu_state = state
            self.refresh_link_status()

            if state in STATE_HINTS:
                self.status_var.set(STATE_HINTS[state])
            elif state == "connected" and not self.current_path:
                self.status_var.set("Select a map in osu!.")

        if state != "connected":
            self.current_path = None
            self.diff_var.set("")
            self.map_card.set_background(None)
            return

        path = result.get("path") or ""

        if path and path != self.current_path:
            self.current_path = path
            self.apply_map(path)

    def apply_map(self, path):
        """The map selected in game changed: load it into the Trainer."""
        self.selected_path = None
        self.diff_var.set("")
        self.map_gen += 1
        self.map_data = None
        self.star_base = None
        # The previous stars stay on screen until the new ones are ready
        # (blanking them here is what made the display blink).

        if not self.is_converting:
            self.convert_button.config(state="disabled")

        try:
            data = read_osu(path)
        except Exception as error:
            self.stars_var.set("-")
            self.map_card.set_background(None)
            self.status_var.set(
                f"Cannot read {os.path.basename(path)}: {error}"
            )
            return

        if str(data["general"].get("Mode", "0")).strip() != "0":
            self.stars_var.set("-")
            self.map_card.set_background(None)
            self.status_var.set(
                "This map is not osu!standard (other modes are ignored)."
            )
            return

        self.selected_path = path
        self.map_data = data
        self.base_bpm = main_bpm(data)
        self.old_bpm_var.set(
            str(self._round_bpm(self.base_bpm)) if self.base_bpm else "-"
        )
        self.orig_diff = difficulty_values(data)
        self.reset_trainer()

        self.map_info = shorten(str(data["title"]), 46)
        self.diff_var.set(shorten(str(data["version"]), 46))
        self.status_var.set(self.map_info)
        self.map_card.set_background(find_background(path))

        if not self.is_converting:
            self.convert_button.config(state="normal")

        self.start_star_base(path)

    # ----- star rating -------------------------------------------------------

    def db_path(self):
        if not self.osu_exe:
            return ""

        return os.path.join(os.path.dirname(self.osu_exe), "osu!.db")

    def start_star_base(self, path):
        """Read the game's rating of the original map, and calculate it."""
        threading.Thread(
            target=self._star_base_worker,
            args=(self.map_gen, path, self.db_path()),
            daemon=True,
        ).start()

    def _star_base_worker(self, gen, path, db_path):
        ratings = None
        base = {
            "game": None, "calc": None, "md5": None, "ratios": [],
            "db": None, "calc_ht": None, "calc_dt": None, "source": None,
        }

        try:
            with open(path, "rb") as file:
                raw = file.read()

            base["md5"] = hashlib.md5(raw).hexdigest()

            if db_path and os.path.isfile(db_path):
                try:
                    ratings = read_db_stars(db_path, base["md5"])
                except (OSError, ValueError):
                    ratings = None

                if ratings and MODS_NONE in ratings:
                    base["game"] = ratings[MODS_NONE]

            if rosu_pp_py is not None:
                base["calc"] = calc_stars(raw)

            base["db"] = ratings if db_path else None

            if rosu_pp_py is not None:
                base["calc_ht"] = calc_stars(raw, ht=True)
                base["calc_dt"] = calc_stars(raw, dt=True)

            if base["game"] is not None:
                base["source"] = "db"

            fit_ratios(base)
        except Exception:
            pass

        self.root.after(0, lambda: self._star_base_done(gen, base))

    def _star_base_done(self, gen, base):
        if gen != self.map_gen:
            return

        self.star_base = base
        self.request_stars(delay=0)

    def request_stars(self, delay=350):
        """Re-predict after the settings stopped changing for a moment."""
        if self._stars_job is not None:
            self.root.after_cancel(self._stars_job)

        self._stars_job = self.root.after(delay, self._start_stars)

    def _start_stars(self):
        self._stars_job = None

        if self.map_data is None or self.star_base is None:
            return

        settings = self.read_settings()
        self.preview_seq += 1

        threading.Thread(
            target=self._preview_worker,
            args=(
                self.map_gen, self.preview_seq,
                self.map_data, settings, self.star_base,
            ),
            daemon=True,
        ).start()

    def _preview_worker(self, gen, seq, data, settings, base):
        calc_new = None
        dt = dt_split(settings)

        if rosu_pp_py is not None:
            try:
                # The exact text that "Generate map" packs into the .osz.
                variant, objects, tokens = build_variant(data, settings)
                content = "".join(
                    variant_lines(variant, objects, tokens)
                ).encode("utf-8")
                calc_new = calc_stars(content, dt=dt)
            except Exception:
                calc_new = None

        self.root.after(
            0,
            lambda: self._preview_done(gen, seq, settings, dt, calc_new),
        )

    def _preview_done(self, gen, seq, settings, dt, calc_new):
        if gen != self.map_gen or seq != self.preview_seq:
            return

        base = self.star_base

        original, predicted, state = star_summary(
            base["game"], base["calc"], calc_new,
            rate_factor(base.get("ratios"), settings["rate"]),
        )

        self.stars_var.set(format_stars(original, predicted, state, dt))

        self.last_prediction = {
            "settings": settings,
            "value": predicted,
            "state": state,
            "dt": dt,
        }

    # ----- trainer helpers -------------------------------------------------

    def on_scale(self, _value=None):
        # Snap to 0.01x increments.
        value = round(float(self.intensity_var.get()) * 100) / 100.0
        value = max(SPACING_MIN_MULTIPLIER, min(3.0, value))

        self.intensity_var.set(value)
        self.intensity_text_var.set(f"{value:.2f}x")

    def on_rate_scale(self, _value=None):
        # Snap to 0.01x increments, then update BPM / AR / OD.
        value = round(float(self.rate_var.get()) * 100) / 100.0
        self.rate_var.set(max(RATE_MIN, min(RATE_MAX, value)))
        self.on_rate_changed()

    def round_param(self, variable):
        """AR / OD / CS / HP: one decimal, also when typed by hand."""
        try:
            value = float(variable.get())
        except (tk.TclError, ValueError):
            return

        variable.set(round(value, 1))

    def read_var(self, variable, default, low, high):
        try:
            value = float(variable.get())
        except (tk.TclError, ValueError):
            value = default

        return max(low, min(high, value))

    def read_rate(self):
        # The exact rate: the one that makes the new BPM a whole number.
        return max(RATE_MIN, min(RATE_MAX, round(self.exact_rate, 6)))

    def read_settings(self):
        return {
            "rate": self.read_rate(),
            "ar": round(self.read_var(self.ar_var, 9.0, 0.0, 11.0), 1),
            "od": round(self.read_var(self.od_var, 8.0, 0.0, 11.0), 1),
            "cs": round(self.read_var(self.cs_var, 4.0, 0.0, 10.0), 1),
            "hp": round(self.read_var(self.hp_var, 5.0, 0.0, 10.0), 1),
            "pitch": self.pitch_var.get(),
            "mirror": MIRROR_BY_LABEL.get(self.mirror_var.get(), ""),
            "multiplier": round(
                self.read_var(
                    self.intensity_var, 1.0, SPACING_MIN_MULTIPLIER, 3.0
                ) * 100
            ) / 100.0,
        }

    @staticmethod
    def _round_bpm(value):
        return int(math.floor(value + 0.5))

    def rate_for_bpm(self, bpm):
        """Rate giving exactly `bpm` (the untouched BPM keeps rate 1.0)."""
        if bpm == self._round_bpm(self.base_bpm):
            return 1.0

        # Stay inside the rate limits with a whole-number BPM.
        low = math.ceil(self.base_bpm * RATE_MIN - 1e-9)
        high = math.floor(self.base_bpm * RATE_MAX + 1e-9)

        return max(low, min(high, bpm)) / self.base_bpm

    def refresh_bpm_and_difficulty(self):
        rate = self.exact_rate

        if self.base_bpm:
            self.bpm_var.set(str(self._round_bpm(self.base_bpm * rate)))

        if self.compensate_var.get() and self.orig_diff:
            if abs(rate - 1.0) < 1e-9:
                self.ar_var.set(round(self.orig_diff["ar"], 1))
                self.od_var.set(round(self.orig_diff["od"], 1))
            else:
                self.ar_var.set(
                    round(compensate_ar(self.orig_diff["ar"], rate), 1)
                )
                self.od_var.set(
                    round(compensate_od(self.orig_diff["od"], rate), 1)
                )

    def on_rate_changed(self, _event=None):
        shown = round(
            self.read_var(self.rate_var, 1.0, RATE_MIN, RATE_MAX), 2
        )

        # Only a change of the 2-decimal rate recomputes the exact rate: a
        # BPM typed by hand keeps its own (more precise) rate.
        if abs(round(self.exact_rate, 2) - shown) > 1e-9:
            if self.base_bpm and abs(shown - 1.0) > 1e-9:
                bpm = max(1, self._round_bpm(self.base_bpm * shown))
                self.exact_rate = self.rate_for_bpm(bpm)
            else:
                self.exact_rate = shown

        self.rate_var.set(shown)
        self.refresh_bpm_and_difficulty()

    def on_bpm_entered(self, _event=None):
        if not self.base_bpm:
            return

        try:
            bpm = float(self.bpm_var.get().replace(",", "."))
        except ValueError:
            self.refresh_bpm_and_difficulty()
            return

        bpm = self._round_bpm(bpm)

        if bpm > 0:
            self.exact_rate = self.rate_for_bpm(bpm)
            self.rate_var.set(round(self.exact_rate, 2))

        self.refresh_bpm_and_difficulty()

    def reset_trainer(self, spacing=False):
        if not self.orig_diff:
            return

        if spacing:
            self.intensity_var.set(1.0)
            self.on_scale()
            self.mirror_var.set(MIRROR_CHOICES[0][0])

        self.exact_rate = 1.0
        self.rate_var.set(1.0)
        self.ar_var.set(round(self.orig_diff["ar"], 1))
        self.od_var.set(round(self.orig_diff["od"], 1))
        self.cs_var.set(round(self.orig_diff["cs"], 1))
        self.hp_var.set(round(self.orig_diff["hp"], 1))
        self.on_rate_changed()

    # ----- generation ------------------------------------------------------

    def convert(self):
        if not self.selected_path or self.is_converting:
            return

        path = self.selected_path

        settings = self.read_settings()
        prediction = self.last_prediction

        if not prediction or prediction["settings"] != settings:
            prediction = None

        self.is_converting = True
        self.dt_message = dt_note(settings, self.base_bpm)
        self.convert_button.configure(state="disabled")
        self.status_var.set("Generating map...")

        threading.Thread(
            target=self._convert_worker,
            args=(path, settings, self.osu_exe, prediction),
            daemon=True,
        ).start()

    def _convert_worker(self, path, settings, osu_exe, prediction=None):
        def status(message):
            self.root.after(0, lambda: self.status_var.set(message))

        try:
            osz = generate_variant(path, settings, status=status)
            status("Sending to osu!...")
            import_into_osu(osz, osu_exe)
        except Exception as error:
            self.root.after(
                0,
                lambda e=error: self._convert_finished(e),
            )
            return

        self.root.after(0, lambda: self._convert_finished(None))

    def _convert_finished(self, error):
        self.is_converting = False

        if self.selected_path:
            self.convert_button.configure(state="normal")

        if error is not None:
            messagebox.showerror(
                "Error during generation",
                f"{type(error).__name__}: {error}",
            )
            self.status_var.set(self.map_info or "Error during generation.")
            return

        self.status_var.set(self.map_info or "Select a map in osu!.")

        messagebox.showinfo(
            "Map generated",
            (
                "The map has been generated successfully.\n\n"
                "osu! is importing it now."
                + getattr(self, "dt_message", "")
            ),
        )


def main():
    if sys.platform == "win32":
        try:
            import ctypes

            ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID(
                "osu-trainer.plus"
            )
        except (AttributeError, OSError):
            pass

    root = tk.Tk()

    TrainerApp(root)
    root.mainloop()


if __name__ == "__main__":
    main()
