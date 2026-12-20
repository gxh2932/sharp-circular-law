"""Rebuild the example figure with Python and NumPy 2.3.5. Run from any directory."""
from pathlib import Path
import numpy as np

n, d = 1024, 16
rng = np.random.default_rng(20261220)
matrix = np.zeros((n, n))
for row in matrix:
    row[rng.choice(n, d, replace=False)] = 1
scale = np.sqrt(d * (1 - d/n))
values = np.linalg.eigvals(matrix / scale)
outlier = np.argmin(np.abs(values - d/scale))
assert np.isclose(values[outlier], d/scale)
bulk = np.delete(values, outlier)
assert np.abs(bulk).max() < 1.1
dots = '\n'.join(
    f'<circle cx="{210 + z.real * 180:.2f}" cy="{210 - z.imag * 180:.2f}" r="2.15"/>'
    for z in sorted(bulk, key=lambda w: (w.real, w.imag))
)
svg = f'''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 420 420" width="420" height="420">
<title>Normalized eigenvalues for n = {n} and d = {d}</title>
<desc>Each row has exactly {d} ones. The dashed curve shows the unit circle. The eigenvalue due to the constant row sum is omitted.</desc>
<g fill="none" stroke="#8ba1ad" stroke-width="1">
<path d="M8 210H412M210 8V412" opacity=".66"/>
<circle cx="210" cy="210" r="180" stroke-dasharray="4 4" stroke="#3e647d"/>
<path d="M30 206v8m360-8v8M206 30h8m-8 360h8"/>
</g>
<g fill="#35576e" font-family="Georgia,serif" font-size="14" font-style="italic">
<text x="396" y="201">Re</text><text x="220" y="19">Im</text>
</g>
<g fill="#185684" fill-opacity=".84">
{dots}
</g>
</svg>
'''
Path(__file__).with_suffix('.svg').write_text(svg, encoding='utf-8')
