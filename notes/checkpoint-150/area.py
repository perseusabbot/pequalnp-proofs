"""Recompute the rational projection table and the bounds in area.md."""
from fractions import Fraction as F
import json


def require(ok):
    if not ok:
        raise ValueError('Check failed')


def projection(h, k, count):
    def gram(x, y):
        return (sum(a*b for a, b in zip(x, y, strict=True))
                - F(3*sum(x)*sum(y), 1+3*h))/4
    a = [-4]*k + [2]*(h-k)
    p = gram(a, a)
    require(p == F(9*k*(h-k), h) + F((h-3*k)**2, h*(1+3*h)))
    charges = []
    for t in range(1, count+1):
        b = [12]*k + [12+t]*(h-k)
        den = 16+2*t+t*t-gram(b, b)
        require(den > 0)
        charges.append(t*(p+(5*(t-2)-gram(a, b))**2/den))
    return p, charges


def check():
    # Counts specify how many values of t to check before using t*p alone.
    targets = {(2, 0): (4, F(4, 3)), (2, 1): (1, F(15, 2)), (2, 2): (1, F(4, 3)),
               (3, 1): (1, F(17, 2)), (3, 2): (1, F(17, 2)),
               (4, 1): (1, F(91, 10)), (4, 2): (1, F(91, 10)), (4, 3): (1, F(91, 10)),
               (5, 1): (2, F(15))}
    table = []
    for (h, k), (count, lower) in targets.items():
        p, charges = projection(h, k, count)
        require(min(*charges, (count+1)*p) >= lower)
        table.append(dict(h=h, k=k, blank=str(p), charges=list(map(str, charges)), bound=str(lower)))
    require(53*20-17*35-36*2 > 49*8 and 53*19-17*35 > 49*8)
    # 12*(12-6*sqrt(2)) > 42 is equivalent to the first squared check.
    require((144-42)**2 > 2*72**2 and (18-7)**2 > 3*6**2)
    bounds = {2: 42+4*F(15, 2)+13*F(4, 3)}
    for n, cost in [(3, F(17, 2)), (4, F(91, 10))]:
        bounds[n] = min(42*z+(12-n-2*z)*cost+9*F(4, 3) for z in (0, 1))
    for n in range(5, 12):
        bounds[n] = 36*(n-1)-F(9*n*n, 4)
    for n in range(12, 15):
        bounds[n] = min(42*z+(6-2*z)*15 for z in (0, 1))
    require(min(bounds.values()) > 84)
    return dict(table=table, scaled_budget=84, lower_by_blank_count={k: str(v) for k, v in bounds.items()})


if __name__ == '__main__':
    print(json.dumps(check(), indent=2))
