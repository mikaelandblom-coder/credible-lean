"""Appendix B: the volumes and loadings of the whole portfolio."""
from common import cells, Out

o = Out("chB")
for j in range(1, 11):
    cs = cells({j})
    for c in cs:
        o(f"vol.{j}.{c['year']:g}", f"{c['volume']:g}")
    o(f"vol.{j}.sum", f"{sum(c['volume'] for c in cs):g}"); o(f"vol.{j}.load", f"{cs[0]['loading']:g}")
o.save()
