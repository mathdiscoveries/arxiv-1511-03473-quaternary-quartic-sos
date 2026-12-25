"""Discovery and proof architecture of the quaternary quartic counterexample.

Standalone: draws the path from Pasechnik's conjecture to the explicit triple,
the two mathematical arguments it rests on (the Rank-2 Reduction and the Newton polygon
argument), the main theorem, the Lean 4 formalization and the reader checks,
as a left-to-right flow of labelled boxes.
"""

# Standard Library
from pathlib import Path

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyArrowPatch  # noqa: E402
from matplotlib.patches import FancyBboxPatch  # noqa: E402

HERE = Path(__file__).resolve().parent
BLUE, ORANGE, AQUA, INK = '#257de0', '#f47230', '#00b894', '#222222'
FILL = {'compute': '#e3effc', 'proof': '#fde7dc', 'lean': '#d9f3ec'}
EDGE = {'compute': BLUE, 'proof': ORANGE, 'lean': AQUA}

BOXES = {
    # key: (x, y, w, h, kind, title, body)
    'target': (0.005, 0.56, 0.2, 0.36, 'compute', 'Target',
               'conjecture $q=a$\n(arXiv:1511.03473v4)'),
    'triple': (0.005, 0.08, 0.2, 0.36, 'compute', 'Explicit triple',
               'rank-2 $a_0$; $a_0c_0-b_0^2$\na Motzkin-type sextic'),
    'reduction': (0.24, 0.56, 0.235, 0.36, 'proof', 'Rank-2 Reduction',
                  '$a_0f$ SOS forces\n$a_0c-b^2$ SOS'),
    'newton': (0.24, 0.08, 0.235, 0.36, 'proof', 'Newton polygon',
               '$x^2y^2z^2$ has only one\nsquare source; sign is $-$'),
    'theorems': (0.515, 0.3, 0.19, 0.4, 'proof', 'Main results',
                 '$f_0\\geq 0$, homogeneous;\n$a_0f_0$ not SOS;\n'
                 'conjecture refuted'),
    'lean': (0.745, 0.56, 0.25, 0.36, 'lean', 'Lean 4 + Mathlib',
             'kernel-checked statements;\nstandard axioms only'),
    'checks': (0.745, 0.08, 0.25, 0.36, 'lean', 'Reader checks',
               'exact identities (compute.py),\n'
               'witness box, independent\nrecomputation'),
}
ARROWS = [('target', 'triple'), ('triple', 'newton'),
          ('target', 'reduction'), ('reduction', 'theorems'),
          ('newton', 'theorems'), ('theorems', 'lean'),
          ('theorems', 'checks'), ('lean', 'checks')]


def anchor(key, side):
    x, y, w, h = BOXES[key][:4]
    return {'l': (x, y + h / 2), 'r': (x + w, y + h / 2),
            't': (x + w / 2, y + h), 'b': (x + w / 2, y)}[side]


def sides(a, b):
    ax, ay, aw, ah = BOXES[a][:4]
    bx, by, bw, bh = BOXES[b][:4]
    if abs(ax - bx) < 1e-9:
        return ('b', 't') if ay > by else ('t', 'b')
    return ('r', 'l') if ax < bx else ('l', 'r')


def main():
    plt.rcParams.update({'font.size': 8, 'font.family': 'DejaVu Sans'})
    fig, ax = plt.subplots(figsize=(6.8, 2.3), dpi=300)
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis('off')
    for key, (x, y, w, h, kind, title, body) in BOXES.items():
        ax.add_patch(FancyBboxPatch((x, y), w, h,
                                    boxstyle='round,pad=0,rounding_size=0.02',
                                    fc=FILL[kind], ec=EDGE[kind], lw=1.0))
        ax.text(x + w / 2, y + h - 0.06, title, ha='center', va='top',
                fontsize=8.2, fontweight='bold', color=INK)
        ax.text(x + w / 2, y + h * 0.36, body, ha='center', va='center',
                fontsize=7.3, color=INK, linespacing=1.25)
    for a, b in ARROWS:
        sa, sb = sides(a, b)
        ax.add_patch(FancyArrowPatch(anchor(a, sa), anchor(b, sb),
                                     arrowstyle='-|>', mutation_scale=8,
                                     color='#555555', lw=0.9,
                                     shrinkA=1, shrinkB=1))
    fig.subplots_adjust(left=0.005, right=0.995, top=0.99, bottom=0.01)
    fig.savefig(HERE / 'discovery_architecture.png', dpi=300)


if __name__ == '__main__':
    main()
