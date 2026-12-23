#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Exact rational certificate for a homogeneous one-sided (mono-monostatic) convex polyhedron with 111 faces.
Pure stdlib (int / fractions.Fraction / math.isqrt).  No floating point enters any decision."""
import hashlib, json, os, platform, sys, time
sys.set_int_max_str_digits(0)
sys.dont_write_bytecode = True

from fractions import Fraction as Q
from itertools import combinations
from math import gcd, lcm, isqrt


def _need(flag, why):
    if not flag:
        raise ValueError(why)


def _dot(x, y):
    return x[0] * y[0] + x[1] * y[1] + x[2] * y[2]


def _cross(x, y):
    return (
        x[1] * y[2] - x[2] * y[1],
        x[2] * y[0] - x[0] * y[2],
        x[0] * y[1] - x[1] * y[0],
    )


def _diff(a, b):
    return tuple(a[i] * b[3] - b[i] * a[3] for i in range(3))


def _neg(a):
    return tuple(-x for x in a)


def _red(x):
    g = gcd(*x)
    return tuple(t // g for t in x)


def _hom(x):
    w = lcm(*(a.denominator for a in x))
    return tuple(int(a * w) for a in x) + (w,)


def _meet(a, b, c):
    d = _dot(_cross(a, b), c)
    _need(d != 0, "parallel")
    x, y, z = _cross(b, c), _cross(c, a), _cross(a, b)
    p = tuple(u * a[3] + v * b[3] + w * c[3] for u, v, w in zip(x, y, z)) + (d,)
    return _red(p if d > 0 else _neg(p))


def exact_hull(P):
    N = len(P)
    _need(N >= 4, "too few planes")
    _need(all(len(p) == 4 and p[3] > 0 and _dot(p, p) > 0 for p in P), "origin/normal")
    _need(len(P) == len(set(map(_red, P))), "duplicate plane")
    nxt = [{} for _ in P]
    ends = {}
    for i, j in combinations(range(N), 2):
        a, b = P[i], P[j]
        d = _cross(a, b)
        D = _dot(d, d)
        if not D:
            continue
        x = tuple(t * a[3] + s * b[3] for t, s in zip(_cross(b, d), _cross(d, a)))
        lo = hi = None
        ok = True
        for k, c in enumerate(P):
            if k == i or k == j:
                continue
            m = _dot(c, d)
            t = c[3] * D - _dot(c, x)
            if not m:
                if t < 0:
                    ok = False
                    break
                continue
            if m > 0:
                if hi is None or t * hi[1] < hi[0] * m:
                    hi = (t, m, k)
            elif lo is None or -t * lo[1] > lo[0] * (-m):
                lo = (-t, -m, k)
            if lo and hi and lo[0] * hi[1] > hi[0] * lo[1]:
                ok = False
                break
        if not ok:
            continue
        _need(lo is not None and hi is not None, "unbounded")
        _need(lo[0] * hi[1] < hi[0] * lo[1], "non-simple contact")
        u_v, v_v = (tuple(sorted((i, j, item[2]))) for item in (lo, hi))
        _need(u_v not in nxt[i] and v_v not in nxt[j], "branch")
        nxt[i][u_v] = v_v
        nxt[j][v_v] = u_v
        ends[(i, j)] = (u_v, v_v)
    T = sorted(set().union(*nxt))
    index = {x: idx for idx, x in enumerate(T)}
    V = [_meet(*(P[i] for i in tr)) for tr in T]
    for v, tr in zip(V, T):
        for i, a in enumerate(P):
            slack = a[3] * v[3] - _dot(v, a)
            _need(slack == 0 if i in tr else slack > 0, "non-strict support")
    F = []
    for i, row in enumerate(nxt):
        _need(len(row) >= 3, "redundant plane")
        p = min(row)
        f = []
        for _ in range(len(row)):
            _need(index[p] not in f, "cycle")
            f.append(index[p])
            p = row[p]
        _need(index[p] == f[0], "open face")
        for k, b in enumerate(f):
            a_v, c_v = V[f[k - 1]], V[f[(k + 1) % len(f)]]
            _need(_dot(_cross(_diff(V[b], a_v), _diff(c_v, V[b])), P[i]) > 0, "nonconvex turn")
        F.append(f)
    E = {(index[a], index[b]): ij for ij, (a, b) in ends.items()}
    _need(len(V) + len(F) == len(E) + 2 and 3 * len(V) == 2 * len(E), "Euler")
    return V, F, E, T


def exact_integrate(V, F):
    total = Q(0)
    mom = [Q(0), Q(0), Q(0)]
    for f in F:
        a = V[f[0]]
        for i, j in zip(f[1:], f[2:]):
            b, c = V[i], V[j]
            w = Q(_dot(a, _cross(b, c)), a[3] * b[3] * c[3])
            _need(w > 0, "orientation")
            total += w
            for k in range(3):
                mom[k] += w * (Q(a[k], a[3]) + Q(b[k], b[3]) + Q(c[k], c[3]))
    return total / 6, _hom([x / (4 * total) for x in mom])


def exact_integrate_barycenter(V, F, E):
    """Independent face-barycenter double-pyramid exact integration."""
    VQ = [[Q(x, w[3]) for x in w[:3]] for w in V]
    centers = [[sum(VQ[j][k] for j in f) / len(f) for k in range(3)] for f in F]
    terms = [[], [], [], []]
    for (a, b), (fi, fj) in E.items():
        for i in (fi, fj):
            x, y, z = centers[i], VQ[a], VQ[b]
            cr = (
                y[1] * z[2] - y[2] * z[1],
                y[2] * z[0] - y[0] * z[2],
                y[0] * z[1] - y[1] * z[0],
            )
            v = abs(x[0] * cr[0] + x[1] * cr[1] + x[2] * cr[2]) / 6
            _need(v > 0, "barycenter pyramid volume <= 0")
            terms[0].append(v)
            for k in range(3):
                terms[k + 1].append(v * (x[k] + y[k] + z[k]) / 4)

    def pairadd(lst):
        while len(lst) > 1:
            lst = [a + b for a, b in zip(lst[::2], lst[1::2])] + (lst[-1:] if len(lst) % 2 else [])
        return lst[0]

    vol, mx, my, mz = map(pairadd, terms)
    return vol, _hom([mx / vol, my / vol, mz / vol])


def _normal_form(n, p):
    return _red(tuple(t * p[3] for t in n) + (-_dot(n, p),))


def exact_survey_and_independent(P, V, F, E, G):
    """Run BOTH conormal/tangent-cone 10^-30 isqrt survey AND all-outside-vertex cross-check."""
    cells = {}
    rows = []
    ctr = [0, 0, 0]
    for i, p in enumerate(P):
        _need(_dot(p, G) < p[3] * G[3], "exterior center")
        cells["F" + str(i)] = []
    for a in range(len(V)):
        cells["V" + str(a)] = []
    for (a, b), (i, j) in E.items():
        name = f"E{a}-{b}"
        cells[name] = []
        for u_i, v_i, h in ((a, b, i), (b, a, j)):
            d = _diff(V[v_i], V[u_i])
            ep = _normal_form(d, V[u_i])
            co = _normal_form(_cross(P[h], d), V[u_i])
            cells[name].extend([("end" + str(u_i), ep), ("face" + str(h), co)])
            cells["V" + str(u_i)].append((name, ep))
            cells["F" + str(h)].append((name, co))

    scale = 10 ** 60
    center = tuple(x * scale // G[3] for x in G[:3])
    for name, C in cells.items():
        vals = []
        for src, n in C:
            s = _dot(n, center) + n[3] * scale
            den = _dot(n, n)
            _need(den > 0, "zero normal")
            e = abs(n[0]) + abs(n[1]) + abs(n[2])
            m = isqrt((max(abs(s) - e, 0) ** 2) // (10 ** 60 * den))
            if abs(s) <= e or isqrt(((abs(s) + e) ** 2) // (10 ** 60 * den)) != m:
                s = _dot(n, G) + n[3] * G[3]
                m = isqrt(s * s * 10 ** 60 // (G[3] ** 2 * den))
            _need(m > 0, "zero/unresolved slack at " + name + " " + src)
            vals.append((m if s > 0 else -m, src, n))
        small = min(vals)
        inside = small[0] > 0
        if inside:
            ctr["FEV".index(name[0])] += 1
        rows.append((name, inside, small, vals))
    _need(ctr[0] - ctr[1] + ctr[2] == 2, "index sum")

    # Independent all-other-planes & all-outside-vertices audit
    unit48 = 10 ** 48
    g48 = [x * unit48 // G[3] for x in G[:3]] + [unit48]

    def sign_vec(a, n):
        u_val = _dot(_diff(g48, a), n)
        if abs(u_val) <= a[3] * (abs(n[0]) + abs(n[1]) + abs(n[2])):
            u_val = _dot(_diff(G, a), n)
        return (u_val > 0) - (u_val < 0)

    ind_hits = [[], [], []]
    for i, a in enumerate(P):
        aa = _dot(a, a)
        scores = []
        for j, b in enumerate(P):
            if j == i:
                continue
            ab = _dot(a, b)
            n = (a[0] * ab - b[0] * aa, a[1] * ab - b[1] * aa, a[2] * ab - b[2] * aa)
            off = aa * b[3] - ab * a[3]
            s = _dot(n, G) + off * G[3]
            scores.append((s > 0) - (s < 0))
        _need(min(scores) != 0, "ind face zero")
        if min(scores) > 0:
            ind_hits[0].append(i)
    for i, a in enumerate(V):
        scores = [sign_vec(a, _diff(b, a)) for j, b in enumerate(V) if j != i]
        _need(min(scores) != 0, "ind vert zero")
        if min(scores) > 0:
            ind_hits[2].append(i)
    for (i, j) in E.keys():
        a, b = V[i], V[j]
        d = _diff(b, a)
        l2 = _dot(d, d)
        scores = [sign_vec(a, d), sign_vec(b, _diff(a, b))]
        for k, w in enumerate(V):
            if k in (i, j):
                continue
            r = _diff(w, a)
            h = _dot(d, r)
            scores.append(sign_vec(a, (r[0] * l2 - d[0] * h, r[1] * l2 - d[1] * h, r[2] * l2 - d[2] * h)))
        _need(min(scores) != 0, "ind edge zero")
        if min(scores) > 0:
            ind_hits[1].append((i, j))

    _need([len(ind_hits[0]), len(ind_hits[1]), len(ind_hits[2])] == ctr, "independent census mismatch")
    order = sorted((abs(m), name, src) for name, _, (m, src, _), _ in rows)
    ep = min((abs(m), name, src) for name, _, _, vals in rows if name.startswith("E") for m, src, _ in vals if src.startswith("end"))
    bound30 = min(order[0][0], ep[0])
    accepted = [name for name, inside, _, _ in rows if inside]
    return ctr, bound30, order[0], ep, accepted, ind_hits


def exact_certify_planes(P):
    """Full clean-room exact rational certification of integer half-space list P."""
    V, F, E, T = exact_hull(P)
    vol1, G1 = exact_integrate(V, F)
    vol2, G2 = exact_integrate_barycenter(V, F, E)
    _need(vol1 == vol2 and G1 == G2, "dual integration mismatch")
    ctr, bound30, worst_dec, worst_ep, accepted, ind_hits = exact_survey_and_independent(P, V, F, E, G1)
    vol_f = float(vol1)
    scale_1L = 100.0 / (vol_f ** (1.0 / 3.0))  # mm per unit at 1L (1e6 mm^3)
    min_edge_sq = min(
        Q(_dot(_diff(V[b], V[a]), _diff(V[b], V[a])), (V[a][3] * V[b][3]) ** 2)
        for (a, b) in E.keys()
    )
    min_edge_mm = (float(min_edge_sq) ** 0.5) * scale_1L
    norm_r = (bound30 / 1e30) / (vol_f ** (1.0 / 3.0))
    um_1L = norm_r * 1e5
    return dict(
        F=len(P), E=len(E), V=len(V),
        counts=ctr, accepted=accepted,
        volume_float=vol_f,
        G_float=[x / G1[3] for x in G1[:3]],
        lower30=str(bound30),
        norm_radius=norm_r,
        um_1L=um_1L,
        min_edge_mm_1L=min_edge_mm,
        worst_decision=[worst_dec[0] / 1e30, worst_dec[1], worst_dec[2]],
        worst_endpoint=[worst_ep[0] / 1e30, worst_ep[1], worst_ep[2]],
    )


def rationalize_u(u, den=10 ** 12):
    """Convert float dual vectors u (u.x <= 1) to primitive integer halfspaces (ax, ay, az, b)."""
    P = []
    for row in u:
        ax = int(round(float(row[0]) * den))
        ay = int(round(float(row[1]) * den))
        az = int(round(float(row[2]) * den))
        P.append(_red((ax, ay, az, int(den))))
    return P


PLANES = [
    (-182495632541, 842752986491, 9860197802457, 10000000000000),
    (2865597085036, 248543652932, -2235332319, 5000000000000),
    (2430689753329, 688958947571, 586517399840, 5000000000000),
    (-1887111619891, 4836594986886, 6261038734657, 10000000000000),
    (3970614139129, 110879258006, 2985386544354, 10000000000000),
    (3562927504705, 3507048198815, 1306195691383, 10000000000000),
    (6451475577135, -1228149667596, -1259598104244, 10000000000000),
    (1927198432858, 478340456155, 1522347478224, 5000000000000),
    (-2352908843894, 5670850233337, 5123748465442, 10000000000000),
    (3400622759354, 3779424528367, 1030907064013, 10000000000000),
    (6241402813822, -2272268713529, -1317618659034, 10000000000000),
    (2628725644467, 1254408511286, -5011437460134, 10000000000000),
    (2922959037366, 286265251004, 4737090637409, 10000000000000),
    (3463551649848, -600900220785, 3661802572496, 10000000000000),
    (-2969568083457, 6472990899926, 3330127149832, 10000000000000),
    (3723922582196, 2271763007814, 2477832515291, 10000000000000),
    (2515524882006, 4396021516372, -1677192239853, 10000000000000),
    (1319331671472, 2232099644183, -555235472481, 5000000000000),
    (2338065101801, 3898181984485, -2966972383189, 10000000000000),
    (5659676625133, -3610971225857, -1361705720988, 10000000000000),
    (3240537604249, 4016408727905, 692524918569, 10000000000000),
    (5319136216673, -4128217840421, -1405525818902, 10000000000000),
    (3851828651557, -5611057246835, -1453275825435, 10000000000000),
    (2387497639667, 2561381821932, -4378354931404, 10000000000000),
    (-3754492372513, 6727869834931, 600724026503, 10000000000000),
    (2270983906420, -2519286808087, -709320225728, 5000000000000),
    (3481219200362, -5860197967516, -1473673729149, 10000000000000),
    (2782043952717, 4443741009732, -571413562096, 10000000000000),
    (2317342390404, 3384359374619, -3661184743268, 10000000000000),
    (5315436291027, 1635795286891, -1351807366715, 10000000000000),
    (934460970091, -3295571912958, -788584496400, 5000000000000),
    (-3668220912945, -5681755530896, -2116618313610, 10000000000000),
    (1144008705451, -3224738838193, -773955722967, 5000000000000),
    (-747512038085, -6840543985051, -1801950709623, 10000000000000),
    (-3591524293248, 6764255145694, 1211946544765, 10000000000000),
    (3277976082576, 2190696622149, 3328373044436, 10000000000000),
    (-77023724603, -1717834321032, -439644631522, 2500000000000),
    (132294546978, -6873097846483, -1717575515280, 10000000000000),
    (-1184694711957, -6780709692811, -1847770286704, 10000000000000),
    (1442024234707, -6704644233796, -1608747208209, 10000000000000),
    (-3442266809478, 6731804736380, 1835469248375, 10000000000000),
    (2937896253004, 4346106952523, -94982662612, 10000000000000),
    (504555458403, -3394812747819, -821332692535, 5000000000000),
    (3088741527032, 4202899104727, 321294883243, 10000000000000),
    (3074090710103, 3473524058741, 1997366315740, 10000000000000),
    (2001140090132, 1166540474579, 945485340571, 5000000000000),
    (4944816592367, -4604322245050, -1423794537431, 10000000000000),
    (1051492031259, -1334218804908, -358739289265, 2500000000000),
    (2406790927798, 4219435402203, -2307957559753, 10000000000000),
    (950141557164, 717755213185, 418339557175, 2500000000000),
    (3121290522272, -2048667232145, -5579920478936, 10000000000000),
    (5977840553788, -2969011164576, -1364605697021, 10000000000000),
    (1283823732401, 952809457686, 2358873559351, 5000000000000),
    (-3863205341921, 6668012224399, 37171724693, 10000000000000),
    (2697565794382, -6280080604867, -1520941764559, 10000000000000),
    (-4244440165288, 6029460321506, -1965827156311, 10000000000000),
    (1547930839057, -3041729949608, -748107172819, 5000000000000),
    (-2212947636796, 2369404228115, -1942814532104, 5000000000000),
    (-4279370017510, 5827610165758, -2394602551103, 10000000000000),
    (1043832245338, -3853375924607, -5760098333667, 10000000000000),
    (2147379523234, -3290157960709, -5668929546322, 10000000000000),
    (571954981268, -6845831776691, -1678937439615, 10000000000000),
    (-294924680305, -616634160739, -206190000923, 1000000000000),
    (-1618364295427, -6691774998067, -1896120240871, 10000000000000),
    (-4430812700354, 4114522053782, -4494502408431, 10000000000000),
    (-4072511437671, 6410681194424, -1035918913863, 10000000000000),
    (-4176910494417, 6224638366173, -1513036109343, 10000000000000),
    (-4383199452557, 5047125710313, -3558265176434, 10000000000000),
    (-2688232398242, 6158264892215, 4192807567566, 10000000000000),
    (-3990301547557, 6546990041052, -515666293636, 10000000000000),
    (-2885209296669, -4330137363559, -5091011870078, 10000000000000),
    (-2600720476489, -5770597638574, -3457861871961, 10000000000000),
    (-1337173408353, -2760906607759, -1908842679175, 5000000000000),
    (-3216467843588, 6655326394725, 2539500377721, 10000000000000),
    (-2904389390490, -3991120955065, -5368504081196, 10000000000000),
    (-1532028494910, -1832220078349, -2762499768952, 5000000000000),
    (-3682480726739, -1879408260018, -6085327543594, 10000000000000),
    (-2047311318523, -6573598771437, -1947109687317, 10000000000000),
    (-9784730303, -2050171599500, -2893808492510, 5000000000000),
    (-4344459243781, 5572823812376, -2800595262169, 10000000000000),
    (-4396047407279, 3800364268829, -4776443301425, 10000000000000),
    (-1675519197143, -1488899999438, -2896495494825, 5000000000000),
    (-4441124167688, 4425999321250, -4199208787063, 10000000000000),
    (-4248081979506, 2023275640093, -5795785270096, 10000000000000),
    (-3769095568387, -1499506253195, -6150253420399, 10000000000000),
    (-1024538143560, -4157856919957, -5743497565213, 10000000000000),
    (2759602648302, -965479263130, 4538638283625, 10000000000000),
    (-1426889695688, -2326672200451, -2398056697568, 5000000000000),
    (-4412783957424, 3444090445658, -5006755208133, 10000000000000),
    (-961610821894, -278657278705, -1549174937404, 2500000000000),
    (-4378253922179, 5312101967944, -3188529972540, 10000000000000),
    (-2805727252224, -4961003397861, -4485910384636, 10000000000000),
    (-1263043371740, -2997901717443, -1540368031515, 5000000000000),
    (2013556399883, -1294179955179, 5259664203630, 10000000000000),
    (-4322110742484, 2375695918199, -5618508340133, 10000000000000),
    (-3213977485321, -3326403790523, -5666069243770, 10000000000000),
    (-3584770484015, -2253178642779, -6003379669988, 10000000000000),
    (-881028459630, 616994823131, -1045041513395, 2000000000000),
    (-4156814687427, 841791732415, -6102648244998, 10000000000000),
    (-3980236334153, -334441536550, -6228706162614, 10000000000000),
    (-2250769560718, -6398735170421, -2323569800491, 10000000000000),
    (-1982622712882, -4111869688402, -5605908539621, 10000000000000),
    (-3474568258782, -2619678705934, -5905630816961, 10000000000000),
    (-2744496738343, -5251181888428, -4159996717849, 10000000000000),
    (-4203639884012, 1235202720865, -6016497266708, 10000000000000),
    (-4088735278344, 453185624543, -6176221634727, 10000000000000),
    (-4374557488270, 2729006880520, -5428782756333, 10000000000000),
    (-2446095983327, -6197064327700, -2689761533160, 10000000000000),
    (-2019161457565, 29410548986, -3106356873609, 5000000000000),
    (-4235158310894, 1629649669480, -5913505671439, 10000000000000),
    (-3916431817324, -725920760418, -6223184971255, 10000000000000),
]
PLANES_SHA256 = "436071aa039b556d9de3ec2d84b2a182a50178dc0dbcf74909a0c743225cde9f"
P112_OLD = [
    (-2435636091, -706829773, -9591204653, 10000000000),
    (-4801416756, 2844173487, -6034818122, 10000000000),
    (-5386609147, 4420190482, -3902544777, 10000000000),
    (-466323281, 1585881295, 939289099, 2500000000),
    (-3238121920, -172923465, 4275265696, 10000000000),
    (676666381, 5441945649, 5140742205, 10000000000),
    (-4181360594, -1523142583, 2622144374, 10000000000),
    (-2409910460, -3216021300, 3868260281, 10000000000),
    (-990199186, -6222279685, 2253638072, 10000000000),
    (-2868568798, -4553666003, 1925238717, 10000000000),
    (-3448402401, -3453259004, -1097990781, 10000000000),
    (-3928743392, -2761392967, 1804144839, 10000000000),
    (-5225080100, 3763833343, -4869092175, 10000000000),
    (-4138813661, 6412321477, 1155301868, 10000000000),
    (-2230984810, -4409483495, -884014231, 10000000000),
    (-3850041869, 6470879287, 1610246861, 10000000000),
    (6480013388, 1470375375, 3009460765, 10000000000),
    (-3231926685, 6510323751, 2434181089, 10000000000),
    (-3546939767, 6502827630, 2036088878, 10000000000),
    (64758992, -6427017536, 2152076759, 10000000000),
    (-2218391026, 6412729423, 3465076804, 10000000000),
    (-1537874276, -5421326989, 808199988, 10000000000),
    (-4891548796, 6045135646, -403124551, 10000000000),
    (3371805206, -5871737198, 1633961047, 10000000000),
    (6278339654, 1677661912, 3342500731, 10000000000),
    (7117347651, 325979274, 1195090908, 10000000000),
    (-2907371432, 6495020749, 2805815009, 10000000000),
    (-1507843878, 6257378313, 4024935886, 10000000000),
    (6812023198, 1043443068, 2307137169, 10000000000),
    (-53463277, 5764543772, 4860662429, 10000000000),
    (3521899065, 314388673, 775353564, 5000000000),
    (-2456510765, -4078911964, -1383648038, 10000000000),
    (2946752340, -6055454427, 1715472053, 10000000000),
    (3781417577, -5658882125, 1553726889, 10000000000),
    (2507964166, -6208857403, 1797690637, 10000000000),
    (-784016088, 6038521845, 4489428075, 10000000000),
    (698886885, 2537407367, 2666705890, 5000000000),
    (-4240619517, -2655496096, 531187013, 10000000000),
    (5252035875, 2364373054, 4582731015, 10000000000),
    (6658101127, 1256519110, 2665329654, 10000000000),
    (-573574821, 3077670251, 2134467522, 5000000000),
    (5807331376, 2046962937, 3984430220, 10000000000),
    (-1342114308, -3848146689, -3027089569, 10000000000),
    (-209585383, 2953981417, 2343298067, 5000000000),
    (6053803802, 1871378995, 3667087614, 10000000000),
    (-785140573, -3871732291, -3173139447, 10000000000),
    (5539826743, 2209981601, 4290623802, 10000000000),
    (312161947, 5609007876, 5011912266, 10000000000),
    (-2609269112, 243233664, 505395797, 5000000000),
    (4547824390, -5150867930, 1399282213, 10000000000),
    (-449877756, -3373811379, -4195370963, 10000000000),
    (4173948472, -5418145766, 1475322081, 10000000000),
    (5234973021, -4541211514, 1256224017, 10000000000),
    (6979382681, -1357616324, 872729743, 10000000000),
    (6530313158, -2661269259, 974064706, 10000000000),
    (6858829370, -1802584906, 900005717, 10000000000),
    (5544444899, -4202744906, 1190295000, 10000000000),
    (-654593269, 779245005, 2690569270, 5000000000),
    (5829765269, -3843834488, 1128691193, 10000000000),
    (6323676930, -3071336279, 1020172062, 10000000000),
    (-5070218653, -433734233, 1285186636, 10000000000),
    (704888374, 1069992433, 1351248912, 2500000000),
    (3162685948, 4068515573, 5363019783, 10000000000),
    (4438852887, 3153328509, 5001724903, 10000000000),
    (2113243068, 4684361174, 5422677065, 10000000000),
    (4137670251, 3395502959, 5116374979, 10000000000),
    (1038934577, 5263795481, 5247677396, 10000000000),
    (3044924320, -1733062132, 535922711, 5000000000),
    (3823340041, 3627419159, 5216704144, 10000000000),
    (3497758554, 3851217977, 5299744395, 10000000000),
    (4725315284, 2899635078, 4874911417, 10000000000),
    (4996487631, 2635916202, 4735547257, 10000000000),
    (2489604093, 262298225, 2606204050, 5000000000),
    (4685666264, -433880079, 5390338748, 10000000000),
    (1953427691, -2815603023, 5866769008, 10000000000),
    (-4410651288, 6324416227, 669622404, 10000000000),
    (1816666185, -6363602401, 1937467445, 10000000000),
    (-2372348153, -897037927, 333173078, 5000000000),
    (-5091484997, 5843839545, -996547856, 10000000000),
    (-4662710026, 6203582003, 151091834, 10000000000),
    (-5366417121, 5287315716, -2321311550, 10000000000),
    (1078177386, -6458151030, 2028799957, 10000000000),
    (7130657203, -443658298, 839335929, 10000000000),
    (-5417705362, 4906692698, -3069901519, 10000000000),
    (3377380515, -2307077075, 5636804909, 10000000000),
    (-5109130828, -902273731, -915407922, 10000000000),
    (-4361290733, 1223802357, 2843640060, 10000000000),
    (-3801635157, -580820173, 3605313377, 10000000000),
    (-3649265733, -3436602854, -63485937, 10000000000),
    (-4322403646, -1886192345, 1897275088, 10000000000),
    (1749715589, 4872081413, 5402221911, 10000000000),
    (-4033796285, -2651076183, -2482533560, 10000000000),
    (-966947098, -2421531511, -91871803, 5000000000),
    (5162477131, 1456688700, 4943618253, 10000000000),
    (-4103116625, -1015605540, 3055972424, 10000000000),
    (-1219464512, -328805487, 269989195, 2500000000),
    (6708935542, -2237741981, 933893320, 10000000000),
    (-4457186460, -2373360624, -1118914945, 10000000000),
    (-4446156429, -2392004294, -173170865, 10000000000),
    (-2627557857, 2796313949, -817026509, 5000000000),
    (-1898458546, -1656909495, 445054704, 5000000000),
    (7070154974, -904195243, 852392485, 10000000000),
    (-1391065285, -1698453714, 5086201042, 10000000000),
    (-4575441703, 67596456, 2457855874, 10000000000),
    (2469457595, 4485456106, 5424947860, 10000000000),
    (-2666588673, 769496424, 4746340854, 10000000000),
    (4193085753, -1399228544, 5519728794, 10000000000),
    (4901543355, -4858474664, 1326125437, 10000000000),
    (-2566071908, 6463743798, 3148146949, 10000000000),
    (6940979304, 835230351, 1934166500, 10000000000),
    (7160341962, 22724280, 833927277, 10000000000),
    (7033818923, 1186945277, 867223981, 10000000000),
]


def arg(name, default=None):
    for a in sys.argv[1:]:
        if a.startswith(name + "="):
            return a[len(name) + 1:]
    return default


def sha_planes(P):
    return hashlib.sha256(("\n".join(" ".join(map(str, r)) for r in P) + "\n").encode()).hexdigest()


def solid(P):
    V, F, E, T = exact_hull(P)
    vol, G = exact_integrate(V, F)
    vol2, G2 = exact_integrate_barycenter(V, F, E)
    _need(vol == vol2 and G == G2, "two exact integrations disagree")
    return V, F, E, T, vol, G


def census_at(P, V, F, E, G):
    ctr, bound30, dec, ep, acc, ind = exact_survey_and_independent(P, V, F, E, G)
    return ctr, bound30, dec, ep, acc


def rows_of(P, V, F, E):
    """all decisive rows (edge endpoints and face conormals) as a.x + b > 0"""
    R = []
    for (a, b), (i, j) in E.items():
        for u, v, h in ((a, b, i), (b, a, j)):
            d = _diff(V[v], V[u])
            R.append(("end", "E%d-%d" % (a, b), u, _normal_form(d, V[u])))
            R.append(("face", "E%d-%d" % (a, b), h, _normal_form(_cross(P[h], d), V[u])))
    return R


def shift(G, n, t):
    """G + t * n with exact rational t"""
    return _hom([Q(G[k], G[3]) + t * n[k] for k in range(3)])


def expect_error(fn, text):
    try:
        fn()
    except ValueError as e:
        _need(text in str(e), "wrong rejection: " + str(e))
        return str(e)
    raise ValueError("control was not rejected: " + text)


def main():
    t0 = time.time()
    isa = platform.machine()
    _need(arg("isa_expect") in (None, isa), "isa mismatch " + isa)
    out = dict(verdict="FAIL", complete=False, isa=isa, python=platform.python_version(), priority="see the paper for related work")
    core = {}
    P = [tuple(r) for r in PLANES]
    _need(sha_planes(P) == PLANES_SHA256, "plane table hash")
    # 1. main certificate
    V, F, E, T, vol, G = solid(P)
    ctr, b30, dec, ep, acc = census_at(P, V, F, E, G)
    _need(ctr == [1, 0, 1], "census " + str(ctr))
    _need(len(P) == 111 and len(V) == 2 * len(P) - 4 and len(E) == 3 * len(P) - 6, "face vector of a simple polyhedron")
    # maximal faces: no two planes are parallel copies, every face has at least three strictly convex corners (checked in exact_hull)
    _need(len({_red(p[:3]) for p in P}) == len(P), "coplanar or parallel duplicate faces")
    core["solid"] = dict(F=len(P), E=len(E), V=len(V), census=ctr, accepted=acc, volume=str(vol), centroid=[str(x) for x in G], lower30=str(b30), decisive=[dec[1], dec[2]], endpoint=[ep[1], ep[2]], planes_sha256=PLANES_SHA256)
    # 2. certified radius of the fixed-shape centre ball, scaled to one litre: floor and ceiling at 1e-20 of volume^(1/3)
    def normfloor(u):
        lo, hi = 0, 10 ** 20
        v = u ** 3 * vol.denominator
        while hi - lo > 1:
            m = (lo + hi) // 2
            if m ** 3 * vol.numerator * 10 ** 30 <= v:
                lo = m
            else:
                hi = m
        return lo
    nf = normfloor(b30)
    core["radius"] = dict(normalized_floor_e20=str(nf), um_1L_floor=str(Q(nf, 10 ** 15)), um_1L=float(Q(nf, 10 ** 15)))
    # 3. sharpness: crossing the nearest decisive row changes the census or degenerates it
    R = rows_of(P, V, F, E)
    def gap2(n):
        s = _dot(n, G) + n[3] * G[3]
        return Q(s * s, _dot(n, n) * G[3] ** 2)
    near = min(R, key=lambda r: gap2(r[3]))
    n = near[3]
    s = Q(_dot(n, G) + n[3] * G[3], G[3] * _dot(n, n))
    inside = census_at(P, V, F, E, shift(G, n, -s * Q(999, 1000)))[0]
    outside = census_at(P, V, F, E, shift(G, n, -s * Q(1001, 1000)))[0]
    _need(inside == [1, 0, 1], "ball is not safe")
    core["nearest_row"] = dict(kind=near[0], edge=near[1], feature=near[2], census_before=inside, census_after=outside)
    # 4. controls that must fail
    ctl = {}
    cube = [tuple(s * int(i == j) for i in range(3)) + (1,) for j in range(3) for s in (-1, 1)]
    c = exact_certify_planes(cube)
    _need(c["counts"] == [6, 12, 8], "cube")
    ctl["cube"] = c["counts"]
    c = exact_certify_planes([tuple(r) for r in P112_OLD])
    _need(c["counts"] == [1, 0, 1] and c["F"] == 112 and abs(c["um_1L"] - 3.500482) < 1e-6, "P112")
    ctl["published_p112"] = [c["counts"], c["lower30"]]
    # fictitious origin: a deletion that looks fine about the OLD centre but fails about its true centroid
    fict = None
    dels = []
    sweep = arg("sweep", "none") == "full"  # full: every single-face deletion, refilled uniformly and tested at its own centroid
    for k in range(len(P) - 1, -1, -1):
        if not sweep and (fict is not None or len(dels) >= 12):
            break
        Pk = P[:k] + P[k + 1:]
        try:
            Vk, Fk, Ek, Tk, volk, Gk = solid(Pk)
            real = census_at(Pk, Vk, Fk, Ek, Gk)[0]
        except ValueError as e:
            dels.append([k, "degenerate: " + str(e)])
            continue
        _need(real != [1, 0, 1], "deleting plane %d still works: fewer faces are possible" % k)
        dels.append([k, real])
        if fict is None:
            old = census_at(Pk, Vk, Fk, Ek, G)[0]
            if old == [1, 0, 1]:
                fict = [k, old, real]
    core["single_deletions"] = dict(scope="all" if sweep else "sample until the fictitious-origin control is found", results=dels)
    if fict is None:
        # no single deletion fools the old centre: use a translated frame instead
        far = shift(G, n, -s * Q(3, 1))
        fict = ["shifted-centre", census_at(P, V, F, E, far)[0], ctr]
        _need(fict[1] != [1, 0, 1], "fictitious centre control")
    ctl["fictitious_origin"] = fict
    # adjacent configuration: push one decisive plane by a small amount
    bad = None
    for k in range(len(P)):
        for num in (1, -1):
            Pk = list(P)
            Pk[k] = tuple(x * 2000 for x in P[k][:3]) + (P[k][3] * 2000 + num * P[k][3],)
            try:
                Vk, Fk, Ek, Tk, volk, Gk = solid(Pk)
                ck = census_at(Pk, Vk, Fk, Ek, Gk)[0]
            except ValueError:
                continue
            if ck != [1, 0, 1]:
                bad = [k, num, ck]
                break
        if bad:
            break
    _need(bad is not None, "no failing neighbour found")
    ctl["neighbour_plane_offset_1_in_2000"] = bad
    ctl["perturbed_centroid"] = outside
    _need(outside != [1, 0, 1], "perturbed centroid still accepted")
    # exact zero margin: centre placed on the decisive row itself
    ctl["zero_margin"] = expect_error(lambda: census_at(P, V, F, E, shift(G, n, -s)), "zero")
    # collinear edge / four planes through one corner
    ctl["four_planes_in_a_corner"] = expect_error(lambda: exact_hull(cube + [(1, 1, 1, 3)]), "non-simple")
    ctl["redundant_plane"] = expect_error(lambda: exact_hull(cube + [(1, 1, 1, 9)]), "redundant")
    ctl["duplicate_plane"] = expect_error(lambda: exact_hull(cube + [(2, 0, 0, 2)]), "duplicate")
    ctl["unbounded"] = expect_error(lambda: exact_hull(cube[:-1]), "unbounded")
    # a facet split along a triangulation diagonal is a duplicate plane, not a new face
    ctl["split_facet_is_not_a_face"] = expect_error(lambda: exact_hull(P + [tuple(3 * x for x in P[0])]), "duplicate")
    core["controls"] = ctl
    out["core"] = core
    out["canonical_digest"] = hashlib.sha256(json.dumps(core, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    out["fail_closed_controls"] = sorted(k for k in ctl if k not in ("cube", "published_p112"))
    out["complete"] = True
    out["verdict"] = "PASS"
    out["wall_s"] = round(time.time() - t0, 2)
    with open(arg("out", "result.json"), "w") as f:
        json.dump(out, f)
    print("PASS F=%d E=%d V=%d census=%s um_1L=%.6f digest=%s wall=%.1f" % (len(P), len(E), len(V), ctr, core["radius"]["um_1L"], out["canonical_digest"][:16], out["wall_s"]))
    print("controls", json.dumps(ctl)[:900])
    return 0


if __name__ == "__main__":
    sys.exit(main())
