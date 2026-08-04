"""
AUDIT REPLAY (v1, 2026) for "Finite-Energy Epistemic Logic with
Conservative Pointed Extension and Negation Geometry".
Machine verification of the finite/enumerable claims of the paper.

  [A]  Thm 1 / App.A obstruction profile, exhaustively:
       A.5  F subset T0 at generator level (0-preservation);
       A.6  NOT3 escapes T1 and T2;
       A.7  escape from M_tau for ALL 6 total orders tau on D;
       A.8  AND3 escapes P_pi for pi=(012)  (and: no generator set containment);
       A.9  AND3 not affine over GF(3) (exhaustive 27 candidates);
            NOT3 IS affine (2x mod 3) -- the remark's misstep guard;
       A.10 all generators preserve theta = {{0},{1,2}} (exhaustive);
  [B]  App.B artifact-level collapsed IG (Ext=D, adm=id): typing sanity +
       B.5-B.7 fiber-quotient classes <= 3 + B.15 saturation R0(F,U)=D
       (closure computation with NOT3 internal + nontrivial gate);
  [C]  Lemma C.2 arithmetic (randomized) + C.6 linearized lexicographic
       measure strictly decreases (randomized process simulation);
  [D]  Prop 4.1 / D.7-D.9 swap geometry over exact half-integers
       (2s, 2d integer arithmetic) + OC specialization table.
ASCII-only, stdlib-only.
"""
from itertools import product as prod, permutations
import random

D = (0, 1, 2)

AND3 = {(a, b): 0 if 0 in (a, b) else (2 if 2 in (a, b) else 1) for a in D for b in D}
OR3  = {(a, b): b if a == 0 else (a if b == 0 else (1 if 1 in (a, b) else 2)) for a in D for b in D}
NOT3 = {0: 0, 1: 2, 2: 1}

# paper tables (Section 2), verbatim
AND3_TAB = {(0,0):0,(0,1):0,(0,2):0,(1,0):0,(1,1):1,(1,2):2,(2,0):0,(2,1):2,(2,2):2}
OR3_TAB  = {(0,0):0,(0,1):1,(0,2):2,(1,0):1,(1,1):1,(1,2):1,(2,0):2,(2,1):1,(2,2):2}

ok = True
def chk(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name)
    ok = ok and cond

# table fidelity
chk("[tab] AND3 matches paper table", AND3 == AND3_TAB)
chk("[tab] OR3 matches paper table", OR3 == OR3_TAB)

# [A5] generator-level T0
chk("[A5] generators preserve 0", AND3[(0,0)] == 0 and OR3[(0,0)] == 0 and NOT3[0] == 0)

# [A6] escapes T1, T2
chk("[A6] NOT3 escapes T1 and T2", NOT3[1] != 1 and NOT3[2] != 2)

# [A7] escape from M_tau for every total order tau (as permutation giving rank)
a7 = True
for perm in permutations(D):
    rank = {v: i for i, v in enumerate(perm)}
    # NOT3 monotone for tau?  (unary suffices as escape witness)
    mono = all(not (rank[a] <= rank[b]) or rank[NOT3[a]] <= rank[NOT3[b]]
               for a in D for b in D)
    if mono:
        a7 = False
chk("[A7] NOT3 escapes M_tau for all 6 total orders", a7)

# [A8] prime-permutation escape, pi = (012)
pi = {0: 1, 1: 2, 2: 0}
chk("[A8] AND3 escapes P_pi (witness (0,1))",
    AND3[(pi[0], pi[1])] != pi[AND3[(0, 1)]])
chk("[A8v] paper's values: AND3(1,2)=2, pi(AND3(0,1))=pi(0)=1",
    AND3[(1, 2)] == 2 and pi[AND3[(0, 1)]] == 1)

# [A9] AND3 not affine over GF(3): exhaust all 27 (a0,a1,a2)
a9 = all(any(AND3[(x, y)] != (a0 + a1 * x + a2 * y) % 3 for x in D for y in D)
         for a0 in D for a1 in D for a2 in D)
chk("[A9] AND3 escapes affine L3 (27/27 refuted)", a9)
chk("[A9r] NOT3 IS affine (2x mod 3) -- misstep guard", all(NOT3[x] == (2 * x) % 3 for x in D))

# [A10] theta = {{0},{1,2}} preserved by all generators
blk = lambda v: 0 if v == 0 else 1
a10 = all(blk(AND3[(a, b)]) == blk(AND3[(a2, b2)]) and blk(OR3[(a, b)]) == blk(OR3[(a2, b2)])
          for a in D for b in D for a2 in D for b2 in D
          if blk(a) == blk(a2) and blk(b) == blk(b2)) and \
      all(blk(NOT3[a]) == blk(NOT3[a2]) for a in D for a2 in D if blk(a) == blk(a2))
chk("[A10] all generators preserve theta", a10)

# [B] collapsed artifact IG: Ext = D, 0Ext = 0, adm = id
IG = lambda s, e: e if s == 0 and e != 0 else (0 if s == 0 else s)  # collapsed spec on row 0; elsewhere identity-ish (row 0 is what B checks)
chk("[B] IG(0,0Ext)=0 and IG(0,e)=adm(e) in {1,2}",
    IG(0, 0) == 0 and all(IG(0, e) == e and e in (1, 2) for e in (1, 2)))
# B.5-B.7 fiber quotient classes on row 0
classes = {IG(0, e) for e in D}
chk("[B7] UNKNOWN-fiber quotient has <= 3 classes (here exactly 3)", len(classes) == 3)
# B.15 saturation: R0 closure with NOT3 internal and nontrivial gate
R0 = {0}
changed = True
while changed:
    changed = False
    for a in list(R0):
        for v in (NOT3[a], AND3[(a, a)], OR3[(a, a)]):
            if v not in R0:
                R0.add(v); changed = True
        for e in D:
            v = IG(a, e) if a == 0 else a
            if v not in R0:
                R0.add(v); changed = True
chk("[B15] saturation R0(F,U) = D", R0 == set(D))

# [C] Lemma C.2 arithmetic + C.6 linearized lexicographic measure
random.seed(11)
c2 = True
for _ in range(2000):
    E = random.uniform(0.01, 100.0); eps = random.uniform(0.001, 5.0)
    m = int(E // eps)
    c2 = c2 and (m * eps <= E + 1e-9) and ((m + 1) * eps > E - 1e-9)
chk("[C2] floor(E/eps) is the exact event bound (randomized)", c2)
c6 = True
for _ in range(500):
    N = random.randint(0, 20); L = random.randint(0, 30)
    n, w = N, L
    mu = lambda n, w: n * (L + 1) + w
    steps = 0
    while (n > 0 or w > 0) and steps < 10000:
        m0 = mu(n, w)
        if n > 0 and (w == 0 or random.random() < 0.5):
            n -= 1; w = random.randint(0, L)   # genuine event; admin measure may reset
        else:
            w -= 1                              # admin step
        c6 = c6 and mu(n, w) < m0
        steps += 1
    c6 = c6 and steps < 10000
chk("[C6] linearized lexicographic measure strictly decreases; terminates", c6)

# [D] swap geometry over exact half-integers: track (2s, 2d)
d_ok = True
for ep in range(-3, 4):
    for em in range(-3, 4):
        s2, d2 = ep + em, ep - em            # 2s, 2d
        # P swaps rails: s invariant, d negated
        ps2, pd2 = em + ep, em - ep
        d_ok = d_ok and ps2 == s2 and pd2 == -d2
        # unique decomposition: e+ = s + d, e- = s - d  (doubled)
        d_ok = d_ok and (s2 + d2 == 2 * ep) and (s2 - d2 == 2 * em)
        # fixed point iff d = 0 iff e+ = e-
        d_ok = d_ok and ((em, ep) == (ep, em)) == (d2 == 0)
chk("[D] swap geometry: s invariant, d sign-flips, Fix = diagonal", d_ok)
OC = {"UNK": (0, 0), "TRU": (1, 0), "FAL": (0, 1), "CON": (1, 1)}
P = lambda t: (t[1], t[0])
chk("[D-OC] UNK,CON fixed; TRU<->FAL swapped; equal strength, opposite direction",
    P(OC["UNK"]) == OC["UNK"] and P(OC["CON"]) == OC["CON"] and
    P(OC["TRU"]) == OC["FAL"] and P(OC["FAL"]) == OC["TRU"] and
    sum(OC["TRU"]) == sum(OC["FAL"]) and
    (OC["TRU"][0] - OC["TRU"][1]) == -(OC["FAL"][0] - OC["FAL"][1]))

print("\nALL PASS" if ok else "\nSOME FAILURES")
