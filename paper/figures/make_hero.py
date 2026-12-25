"""Hero figure: why the counterexample's product a0 f0 is not a sum of squares.

Standalone. Left panel: the Newton polygon of the sextic S0 (projected to the
x- and y-exponents; the z-exponent is 6 minus their sum), its half polygon,
and the four lattice points of the half polygon. The only way to reach the
monomial x^2 y^2 z^2 from two half-polygon points is (xyz)(xyz), so its
coefficient in any sum of squares is a sum of squares; in S0 it is -3.
Right panel: the chain of implications that turns this into the theorem.
"""

# Standard Library
from pathlib import Path

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyArrowPatch  # noqa: E402
from matplotlib.patches import FancyBboxPatch  # noqa: E402
from matplotlib.patches import Polygon  # noqa: E402

HERE = Path(__file__).resolve().parent
BLUE, ORANGE, AQUA, INK, MUTED = ('#257de0', '#f47230', '#00b894', '#222222',
                                  '#555e66')

# S0 = (144/121) x^2 z^4 + (75/44) x^4 z^2 + y^6 - 3 x^2 y^2 z^2.
TERMS = [((2, 0), r'$\frac{144}{121}x^2z^4$', (-0.06, -0.78)),
         ((4, 0), r'$\frac{75}{44}x^4z^2$', (0.20, -0.78)),
         ((0, 6), r'$y^6$', (0.48, 0.08))]
# (lattice point, label anchor, ha) for the half polygon.
HALF = [((1, 0), (0.74, 0.34), r'$xz^2$', 'right'),
        ((2, 0), (2.48, 0.76), r'$x^2z$', 'left'),
        ((0, 3), (-0.20, 3.48), r'$y^3$', 'right'),
        ((1, 1), (0.42, 1.46), r'$xyz$', 'right')]

CHAIN = [
    (r'$a_0f_0$ SOS', BLUE, '#e3effc'),
    (r'$\Delta_0=a_0c_0-b_0^2$' + '\nSOS', BLUE, '#e3effc'),
    (r'$S_0$ SOS', BLUE, '#e3effc'),
    ('coefficient of\n' + r'$x^2y^2z^2$ is $\geq 0$', ORANGE, '#fde7dc'),
]
LINKS = [
    'Rank-2\nReduction',
    r'$y\!\mapsto\!2(Y\!-\!X)$' + '\n' + r'(div. $88^2$)',
    'Newton\npolygon',
]


def newton_panel(ax):
    full = [(2, 0), (4, 0), (0, 6)]
    half = [(1, 0), (2, 0), (0, 3)]
    ax.add_patch(Polygon(full, closed=True, fc='#e3effc', ec=BLUE, lw=1.0,
                         zorder=1))
    ax.add_patch(Polygon(half, closed=True, fc='#d9f3ec', ec=AQUA, lw=1.0,
                         zorder=2))
    for (px, py), label, (dx, dy) in TERMS:
        ms = 5.2 if (px, py) == (2, 0) else 4.2
        ax.plot(px, py, 'o', ms=ms, color=BLUE, zorder=4)
        ax.text(px + dx, py + dy, label, fontsize=7.8, color=INK,
                ha='center', va='center')
    ax.plot(2, 2, 'o', ms=6.2, color=ORANGE, zorder=5)
    ax.annotate(r'$-3\,x^2y^2z^2$', xy=(2.18, 2.08), xytext=(2.95, 2.75),
                fontsize=7.8, color=ORANGE, ha='left', va='center',
                fontweight='bold',
                arrowprops=dict(arrowstyle='-', color=ORANGE, lw=0.8))
    for (px, py), (lx, ly), label, ha in HALF:
        ms = 2.9 if (px, py) == (2, 0) else 3.4
        ax.plot(px, py, 's', ms=ms, color=AQUA, zorder=5)
        if (px, py) == (2, 0):
            ax.annotate(label, xy=(2.08, 0.15), xytext=(lx, ly),
                        fontsize=7.5, color='#00785f', ha=ha, va='center',
                        arrowprops=dict(arrowstyle='-', color='#00785f',
                                        lw=0.65))
        else:
            ax.text(lx, ly, label, fontsize=7.5, color='#00785f', ha=ha,
                    va='center')
    ax.set_xlim(-0.82, 5.5)
    ax.set_ylim(-1.48, 6.7)
    ax.set_xticks(range(0, 5))
    ax.set_yticks(range(0, 7, 2))
    ax.tick_params(labelsize=6.8, length=2, pad=1.5)
    ax.set_xlabel('exponent of $x$', fontsize=7.3, labelpad=1)
    ax.set_ylabel('exponent of $y$', fontsize=7.3, labelpad=1)
    for side in ('top', 'right'):
        ax.spines[side].set_visible(False)


def chain_panel(ax):
    ax.set_xlim(-0.01, 1.01)
    ax.set_ylim(0, 1)
    ax.axis('off')
    widths = [0.125, 0.19, 0.095, 0.19]
    gap = (1 - sum(widths)) / (len(widths) - 1)
    y, h = 0.41, 0.36
    xs = [sum(widths[:i]) + i * gap for i in range(len(widths))]
    for x, w, (text, ec, fc) in zip(xs, widths, CHAIN):
        ax.add_patch(FancyBboxPatch((x, y), w, h,
                                    boxstyle='round,pad=0,rounding_size=0.02',
                                    mutation_aspect=2.5, fc=fc, ec=ec,
                                    lw=1.0))
        ax.text(x + w / 2, y + h / 2, text, ha='center', va='center',
                fontsize=7.3, color=INK, linespacing=1.2)
    for i, link in enumerate(LINKS):
        x0, x1 = xs[i] + widths[i], xs[i + 1]
        ax.add_patch(FancyArrowPatch((x0, y + h / 2), (x1, y + h / 2),
                                     arrowstyle='-|>', mutation_scale=8.5,
                                     color='#444444', lw=0.95, shrinkA=1,
                                     shrinkB=1))
        ax.text((x0 + x1) / 2, y + h / 2 - 0.06, link, ha='center',
                va='top', fontsize=6.6, color=MUTED, linespacing=1.1)
    ax.text(1.0, 0.24, r'but in $S_0$ it is $-3$',
            ha='right', va='center', fontsize=7.6, color=ORANGE,
            fontweight='bold')
    ax.text(0.0, 0.95, r'$f_0=a_0u^2+2b_0u+c_0\geq 0$ on $\mathbb{R}^4$,'
            r'  $a_0=x^2+y^2$', ha='left', va='top', fontsize=7.6,
            color=INK)
    ax.text(0.0, 0.10, 'Each arrow is an implication; the last box fails, '
            'so $a_0f_0$ is not a sum of squares.', ha='left', va='center',
            fontsize=7.1, color=MUTED)


def main():
    plt.rcParams.update({'font.size': 8, 'font.family': 'DejaVu Sans',
                         'mathtext.fontset': 'dejavusans'})
    fig = plt.figure(figsize=(6.51, 1.75), dpi=300)
    ax_n = fig.add_axes([0.06, 0.2, 0.26, 0.77])
    ax_c = fig.add_axes([0.35, 0.02, 0.645, 0.96])
    newton_panel(ax_n)
    chain_panel(ax_c)
    fig.savefig(HERE / 'hero.png', dpi=300)


if __name__ == '__main__':
    main()
