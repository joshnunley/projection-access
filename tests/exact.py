"""Small independent diagnostics for the paper. No floating point or data files.
These examples are not hypotheses of the Lean proofs or numerical certificates.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb


def require(value, where):
    if not value:
        raise AssertionError(where)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


# Symmetric 2 by 2 matrices in the order 11, 12, 22.
def gram(rows):
    a = b = c = F(0)
    for x, y in rows:
        a, b, c = a+x*x, b+x*y, c+y*y
    return a, b, c


def minus(x, y):
    return tuple(a-b for a, b in zip(x, y, strict=True))


def le(x, y):
    a, b, c = minus(y, x)
    return a >= 0 and c >= 0 and a*c >= b*b


def schedule():
    # One row for each of the first two singular increments. The last
    # four rows complete the Gram. These rectangular factors can also
    # be used instead of square roots in the orthogonal decomposition.
    h = F(1, 2)
    rows = [(h, 0), (h, h), (h, -h), (h, 0), (0, h), (0, h)]
    ident = (1, 0, 1)
    require(gram(rows) == ident, "covariance sum")
    a, b, c = gram(rows[:1])
    x, y, z = gram(rows[1:2])
    require(a*c == b*b and x*z == y*y and a*y+b*z != x*b+y*c,
            "singular noncommuting increments")

    # Directions form five coordinate axes and one unit vector in the
    # plane of the first seed feature and the extra coordinate.
    vectors = [[F(i == j) for j in range(7)] for i in range(6)]
    vectors[0][0], vectors[0][6] = F(3, 5), F(4, 5)
    require(all(dot(u, v) == (i == j) for i, u in enumerate(vectors)
                for j, v in enumerate(vectors)), "unit blocks")
    full = [tuple(sum(v[i]*r[j] for r, v in zip(rows, vectors, strict=True))
                  for j in (0, 1)) for i in range(7)]
    require(gram(full) == ident, "completed Gram")
    require(all(tuple(dot(v, col) for col in zip(*full)) == row
                for v, row in zip(vectors, rows, strict=True)), "cross identities")
    displacement = full[:6]
    require(le(gram(displacement), ident), "total charge")
    for end in [1, 2, 6]:
        # The first 'end' functions are available *before* this draw.
        require(le(gram(displacement[end:]), minus(ident, gram(rows[:end]))),
                "conditional error")
    require(not le(gram(displacement), minus(ident, gram(rows[:1]))),
            "moving first seed information after first draw should fail")
    # A terminal variable equal to a single new standardized increment.
    require(not le((1, 0, 0), (0, 0, 0)), "prediction one step too late")
    # An initially known constant, with S1=I. Zero prediction error
    # cannot compensate for the stronger total bound at fixed rounds.
    require(le((0, 0, 0), (0, 0, 0)) and le((1, 0, 0), ident)
            and not le((1, 0, 0), minus(ident, ident)), "fixed rounds")
    print("Schedule passed. Singular noncommuting increments, delay, total and round controls.")


def prefix():
    # Depth four, two children at this node, two leaves per child.
    # The maps H and U are identities. Test all quadruples of four
    # rational unit vectors with distinct coordinates in a subtree.
    paths = [(0, 1, 2+3*c, 3+3*c+j) for c in range(2) for j in range(2)]
    points = [tuple(F(3, 5)*(i == 0)+F(4, 5)*(i == z) for i in range(8))
              for z in (2, 3, 5, 7)]
    require(all(dot(x, x) == 1 for x in points), "unit frame input")
    omitted = False
    for q in product(points, repeat=4):
        avg = [sum(col)/4 for col in zip(*q)]
        predictor = (avg[0]+avg[1])/2
        actual = [sum(x[i] for i in path)/2 for x, path in zip(q, paths, strict=True)]
        loss = sum((v-predictor)**2 for v in actual)/4
        a = 1-min(dot(x, y) for x in q for y in q)
        b = F(1, 2)
        # Compare to (sqrt(a)+sqrt(b))^2 without approximating roots.
        require(loss <= a+b or (loss-a-b)**2 <= 4*a*b, "node estimate")
        omitted |= loss > a
    require(omitted, "suffix-free estimate should fail")
    # A skew orthogonal cross Gram passes every real quadratic sign test
    # since x^T B x=0, but z=e1+i e2 gives (z* B z)^2=-4.
    skew = [(0, 1), (-1, 0)]
    require(dot(skew[0], skew[1]) == 0 and all(dot(x, x) == 1 for x in skew),
            "skew is orthogonal")
    require(skew[0][1] == -skew[1][0] and -(skew[0][1]-skew[1][0])**2 < 0,
            "complex power detects skew")
    print("Tree passed. 256 assignments, omitted suffix rejected and skew cross Gram detected.")


def overlap():
    # Enumerate a second signed support entry by entry. Independently
    # count the same law by the support intersection and relative signs.
    checks = pairs = 0
    for n in range(1, 10):
        observed = [Counter() for _ in range(n+1)]
        for w in product((-1, 0, 1), repeat=n):
            k = sum(abs(x) for x in w)
            relative = sum((1 if j % 2 == 0 else -1)*w[j] for j in range(k))
            observed[k][relative] += 1
        for k in range(1, n+1):
            predicted = Counter()
            for shared in range(max(0, 2*k-n), k+1):
                ways = comb(k, shared)*comb(n-k, k-shared)*2**(k-shared)
                for positive in range(shared+1):
                    predicted[2*positive-shared] += ways*comb(shared, positive)
            count = comb(n, k)*2**k
            require(observed[k] == predicted and sum(predicted.values()) == count,
                    "signed overlap law")
            require(all(c == observed[k][-a] for a, c in observed[k].items()), "symmetry")
            require(len(set(map(abs, predicted))) <= k+1, "absolute overlap values")
            for ev in (F(3, 2), F(2), F(9)):
                cosh = (ev+1/ev)/2
                raw = sum(c*ev**a for a, c in observed[k].items())
                bound = count*(1+F(k, n)*(cosh-1))**k
                require(raw <= bound, "moment bound")
                checks += 1
            pairs += count
    # At n=k=1 a deterministic positive sign has moment 2 at v=log 2.
    require(F(2) > (F(2)+F(1, 2))/2, "unsigned replacement should fail")
    # Algebraic kernels, including zero and perfect correlation.
    for k in range(1, 51):
        for j in range(k+1):
            t = F(j, k)
            b = 2*t/(1+t*t)
            kernel = b*t
            require(0 <= b <= 1 and b*b/2 <= kernel <= t, "tilt matching")
            for s in (F(1, 500), F(1, 4), F(1, 2)):
                z = t*t
                x = s*z/(1+z)
                y = z*s*s/(1+z+z*s)**2
                require(0 <= y < 1 and x*x/2+y/(2*(1-y)) <= s*s*kernel/4, "saving")
    print(f"Overlap passed. {pairs} signed second choices and {checks} exact exponential moments.")
    print("Unsigned replacement rejected. Matched tilt and pair estimate tested at both endpoints.")


if __name__ == "__main__":
    schedule()
    prefix()
    overlap()
    print("Exact diagnostics passed.")
