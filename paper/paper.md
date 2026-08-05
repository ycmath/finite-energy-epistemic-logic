# Finite-Energy Epistemic Logic with Conservative Pointed Extension and Negation Geometry

**Won Chul Yang** — Independent Researcher, Seoul, Republic of Korea — wcy0969@gmail.com

*Public edition v1.0 (2026). Revised from the March 2026 preprint (an earlier
draft circulated under the working title "Finite-energy epistemic logic with
T0-preserving open updates"; the present title is canonical). The Lean 4
companion described in Section 7 and Appendix E is now complete: the typed
pointed-channel layer (Theorem 2, all three parts, at full term level), the
finite-energy layer (Lemma C.2 and the canonical lexicographic termination
package), and the swap geometry (Proposition 4.1 and its OC specialization)
are machine-checked, alongside the previously mechanized obstruction core.
All Lean statements carry kernel axiom profile at most `[propext,
Quot.sound]`; no `native_decide`, no `sorry`, no mathlib.*

**Abstract.** This paper studies one exact boundary in a logic of explicit
unresolved states: when a resolved state becomes reachable from universal
internal zero under typed open update without changing the closed
T₀-preserving core. Working in the WCY-OC ternary setting, we treat internal
closure, admissible open update, finite episode cost, and negation geometry
as distinct formal layers that make this boundary explicit. We prove four
main claims. First, designated-zero preservation T₀ remains the load-bearing
obstruction law for internal unknown-resolution, while the surrounding
obstruction profile can be audited without claiming full maximal-clone
uniqueness. Second, a pointed external channel together with a compatible
information gate yields a conservative extension of the closed T₀-preserving
core: closed-core interpretations are unchanged, the mixed calculus preserves
pointed zero, and any transition from UNKNOWN at universal internal zero to
the resolved layer requires admitted nonnull external input. Third, if each
genuine void-resolution event has strictly positive cost and each reasoning
episode has finite available energy, then only finitely many such events can
occur in that episode. Fourth, realizations of negation that retain decodable
source content after complementary materialization require pair-like carrier
capacity; in the state-preserving spatial regime used by WCY-OC, this appears
as a fixed-point/flip decomposition of the dual-rail realization. The paper
is accompanied by a Lean 4 companion that machine-checks the audited
obstruction core, the typed information-gate theorem at term level, the
finite event-bound and termination lemmas, and the swap geometry used in the
negation analysis, together with an exhaustive audit replay of the finite
claims.

**Keywords.** epistemic logic; nonclassical logic; explicit unknowns;
conservative pointed extension; information gates; finite-energy reasoning;
negation geometry; formal verification; Lean 4

---

## 1 Introduction

Many reasoning systems can express beliefs, scores, or preferences, but far
fewer can express the boundary between what is known, what is contradicted,
and what remains unresolved. That boundary is not a cosmetic feature. If a
system cannot explicitly represent unresolved states, then it becomes
difficult to distinguish ignorance from contradiction, and difficult to say
when a transition from uncertainty to resolution was internally inferred or
externally grounded. This is where the present work begins.

The formal problem is sharper than ordinary uncertainty handling. A sound
internal calculus should not produce resolved content from universal
ignorance by closure alone. At the same time, practical reasoning systems
must move from unresolved to resolved states repeatedly. The tension is
therefore not between caution and usefulness; it is between internal
preservation laws and legitimate open updates. WCY-OC provides a setting in
which that tension can be formalized rather than discussed rhetorically.

The manuscript should therefore be read as a boundary paper rather than as an
ontology-maximizing one. Its chosen observable is the exact boundary between
closed T₀-preserving reasoning and typed admissible resolution from universal
internal zero. Theorems, appendix refinements, and artifact witnesses matter
here only insofar as they make that boundary sharper, more auditable, or more
explicitly costed.

The paper makes four central claims. First, in the ternary WCY-OC core, T₀ is
the load-bearing designated-zero preservation law for internal
unknown-resolution, and the surrounding obstruction profile can be audited
without claiming that no other invariant survives. Second, a pointed external
channel together with a compatible information gate yields a conservative
extension of the closed T₀-preserving core: closed-core interpretations are
unchanged, the mixed calculus preserves pointed zero, and any transition from
UNKNOWN at universal internal zero to the resolved layer requires admitted
nonnull external input. Third, finite episode energy bounds the number of
positive-cost void-resolution events. Fourth, realizations of negation that
preserve access to source and target information require dimensional
coupling, and in the dual-rail realization this requirement appears as a
fixed-point/flip decomposition that separates directionless from directional
content. Together these claims define a formal picture in which unknown
resolution, finite resources, and negation are structurally linked.

The paper sits at an intersection of several established lines of work. The
obstruction-language background comes from classical function algebra and
clone theory, especially Post's analysis of Boolean function classes and the
later finite-algebra classification tradition associated with Rosenberg and
Lau [Post, 1942; Rosenberg, 1970; Lau, 2006]. The insistence on
distinguishing unresolved from contradictory states is philosophically
adjacent to Belnap's four-valued logic, even though the present paper remains
ternary rather than bilattice-based [Belnap, 1977]. The open-update stance is
closer in spirit to explicit information-update formalisms in dynamic
epistemic logic than to hidden closure steps [van Ditmarsch et al., 2008].
The finite-energy layer is also deliberately modest: it is not a full
thermodynamic derivation, but a resource-accounting layer informed by the
classical distinction between logical irreversibility and physical cost
[Landauer, 1961; Bennett, 1973]. Likewise, the information-accounting
language is backgrounded by Shannon's classical theory rather than by a new
entropy theorem [Shannon, 1948].

The novelty of the paper is not to replace those traditions with a new
umbrella vocabulary. It is to combine a narrow algebraic claim, a
conservative typed open-update theorem, a finite-episode event theorem, and a
geometric proposition about negation into one executable logic of explicit
unresolved states. The accompanying repository contains the Lean 4 companion
`wcy_oc_lean`, which machine-checks the paper-core lemmas behind Appendix A,
Appendix B, Appendix C, and the swap geometry used by Proposition 4.1 and
Appendix D, together with an exhaustive audit replay of the finite claims;
see Section 7 and Appendix E. This is still a logic-and-mathematics paper
rather than a dataset paper; the point is to narrow the gap between the
theorem layer and machine-checked support without widening the ontology of
the main paper.

Relative to the baseline manuscript preserved elsewhere in the project, the
present extended version makes one deliberate theorem-level upgrade and
leaves the rest of the architecture largely intact. The upgrade is Claim 2:
what was previously stated as a gate-level typed open-update fact is here
lifted to a conservative pointed extension theorem for the mixed calculus
generated by F ⊆ T₀ and IG. Closed-core interpretations are preserved,
pointed zero survives throughout the mixed term language, and resolution at
universal internal zero is forced to expose nonnull external source. This
sharper formulation is the main reason for the extended version to exist, and
it should be read as a strengthening of the paper's core rather than as a
widening into a different ontology.

At appendix level, the open-update side is also sharpened beyond the baseline
by identifying a quotient hierarchy for pointed-zero mixed terms: the
one-step UNKNOWN-fiber quotient, its reachable-profile lift, and, in the
intended nontrivial WCY-OC regime, saturation to the full column quotient.
These additions remain subordinate to the main four-claim package and are not
promoted as new main-text theorems.

**What changed in this edition.** The proof and artifact layers were audited
end-to-end: every finite or enumerable claim of the paper was replayed by
machine (all seventeen checks pass; the replay ships with the artifact), and
the Lean companion was completed to match the paper's own map of it. The
mechanization now covers Theorem 2 at full term level (not only the gate-level
base cases), the finite-energy event bound together with the canonical
lexicographic termination package, and the swap geometry with its discrete OC
specialization — in addition to the previously mechanized obstruction core
and a coatom-maximality theorem for T₀ that goes beyond the claims of this
paper (see Appendix E). No mathematical error was found in any layer.

## 2 Formal Setup

### 2.1 Domain and Gate Family

Let

D = {0, 1, 2},

where 0 denotes UNKNOWN, 1 denotes the TRUE family, and 2 denotes the FALSE
family. We consider the ternary gate family generated by AND₃, OR₃, and
NOT₃, with the intended operational behavior

| AND₃ | 0 | 1 | 2 |   | OR₃ | 0 | 1 | 2 |
|---|---|---|---|---|---|---|---|---|
| **0** | 0 | 0 | 0 |   | **0** | 0 | 1 | 2 |
| **1** | 0 | 1 | 2 |   | **1** | 1 | 1 | 1 |
| **2** | 0 | 2 | 2 |   | **2** | 2 | 1 | 2 |

and

NOT₃(0) = 0, NOT₃(1) = 2, NOT₃(2) = 1.

The key asymmetry is that 0 is not merely a midpoint on a confidence axis. It
is a designated unresolved state. This matters because the fixed clause
NOT₃(0) = 0 is exactly what keeps T₀ alive in the ternary setting.

### 2.2 Preservation Language

We use T₀ in the standard preservation sense:

f ∈ T₀ ⟺ f(0, …, 0) = 0.

Operationally, T₀ says that universal internal ignorance cannot be
transformed into a resolved state by the internal operation alone. In the
present paper, T₀ is not treated as an arbitrary algebraic constraint. It is
the formal expression of the claim that resolution cannot be created from
null internal support.

We also refer to the other obstruction families that arise in the Boolean and
ternary analyses, but only in an audited and explicitly delimited sense. The
main theorem is therefore not a broad classification survey or a full
maximal-clone uniqueness theorem. Its narrower purpose is to identify the
designated-zero preservation law that remains load-bearing for internal
unknown-resolution, while Appendix A records the surrounding obstruction
profile and the ancillary invariants that still survive.

### 2.3 Typed Epistemic Traces

The logic is paired with a typed trace language whose main phases are:
observation, inference, action, exception, and explicit unknown marking.

The trace language matters because it gives a serialized witness form for the
formal objects introduced in the mathematics. In particular, explicit unknown
lines, source references, gate states, and budget tags later serve as
machine-checkable witnesses for theorems about unresolved states, open
updates, and finite-energy bounds.

### 2.4 Information Gate

We define an open-update interface

IG : D × Ext → D

where the first argument is an internal state and the second argument denotes
an external information channel. Here Ext is treated as a pointed external
domain with distinguished null input 0_Ext, together with an admissibility
map adm : Ext → D satisfying adm(0_Ext) = 0 and adm(e) ∈ {1,2} for
e ≠ 0_Ext. The defining constraints are

IG(0, 0_Ext) = 0

and

IG(0, e) = adm(e) for every e ≠ 0_Ext.

The point is not to break T₀, but to state precisely when T₀ does and does
not apply. When both the internal and external inputs are zero, the result
remains zero. When nonzero information enters through the external channel,
the compatibility clause forces the update to land in the admissible resolved
layer, so state change is permitted as an explicit open update rather than as
an illicit internal jump.

### 2.5 Geometry of Negation in the Dual-Rail Realization

To sharpen the negation theorem we temporarily move from the ternary symbol
set D to the minimal dual-rail realization that implements it. Let
P : ℝ² → ℝ² be the rail-swap involution

P(e₊, e₋) = (e₋, e₊).

Then the carrier decomposes as

ℝ² = Fix(P) ⊕ Flip(P)

with

Fix(P) = span{(1,1)}, Flip(P) = span{(1,−1)}.

Writing a state as

(e₊, e₋) = s(1,1) + d(1,−1),

we obtain the strength coordinate

s = (e₊ + e₋)/2

and the direction coordinate

d = (e₊ − e₋)/2.

The involution P preserves s and flips the sign of d. In the discretized OC
realization over {0,1}², UNKNOWN = (0,0) and CONFLICT = (1,1) lie in Fix(P),
while TRUE = (1,0) and FALSE = (0,1) share the same strength and opposite
direction. Appendix D records only the local pair-capacity argument, the
state-preserving branch, and the two-rail geometry needed for Theorem 4 and
Proposition 4.1.

### 2.6 Episode Energy

**Definition (Episode Energy).** For a finite reasoning episode τ, let E_τ
denote the total energy available over that episode, including explicitly
admitted external contributions.

This finite-episode formulation repairs a structural ambiguity in earlier
drafts. A timeless closed-world constant and an open-system increasing
quantity cannot play the same formal role. The present formulation preserves
the open-system interpretation while still allowing a precise event-bound
theorem. It should be read as a logic-level resource model, not as a full
physical reduction of computation cost.

We assume the following standing conditions.

- **A1 (Node Energy Conservation).** Each node has bounded dual-rail energy.
- **A2′ (Finite Episode Energy).** For every finite episode τ, E_τ < ∞.
- **A3 (T0 Preservation for Internal Operations).** Every internal operation
  preserves universal zero.
- **A4 (Monotone Reference Order).** Trace references point backward, so
  reasoning dependencies form an acyclic graph.

## 3 Theorem I: T₀ as the Load-Bearing Designated-Zero Obstruction

The Boolean analysis already suggests that negation is the crucial escape
operator. In a two-valued setting, adding negation breaks several classical
obstructions at once. The ternary setting changes that picture because
UNKNOWN is now a designated value and NOT₃(0) = 0. The question is therefore
whether the ternary lift reintroduces multiple obstructions or only one.

**Theorem 1** (Audited Obstruction Profile and Load-Bearing T₀). *Let
F = Clo{AND₃, OR₃, NOT₃} over D = {0,1,2} with the operations defined in
Section 2 and 0 interpreted as UNKNOWN. Then F ⊆ T₀. Moreover, F is not
contained in T₁, T₂, any total-order monotonicity family on D, the
prime-permutation class generated by the 3-cycle on D, or the affine family
over GF(3). At the same time, Appendix A records a surviving nontrivial
equivalence relation, so the present theorem does not claim full
maximal-clone uniqueness. Its point is narrower: relative to internal
unknown-resolution, T₀ is the load-bearing designated-zero preservation law
for the ternary WCY-OC core.*

*Proof.* The containment F ⊆ T₀ is Proposition A.5. Non-containment in T₁
and T₂ is Proposition A.6, with the single witness NOT₃(1) = 2 ≠ 1 and
NOT₃(2) = 1 ≠ 2. Non-containment in M_τ for every total order τ on D is
Proposition A.7: NOT₃ swaps 1 and 2, reversing whichever of the two is
ordered first. Non-containment in P_π is Proposition A.8, with the witness
AND₃(π(0), π(1)) = 2 ≠ 1 = π(AND₃(0,1)) for π = (012). Non-containment in
L₃ is Proposition A.9, with witness AND₃ (NOT₃ itself is affine over GF(3)
and cannot serve as the affine escape witness). The surviving equivalence
relation θ = {{0}, {1,2}} is Proposition A.10. Each cited proposition is
proved in full in Appendix A, and the profile is assembled as Theorem A.11.
The broader clone-theoretic backdrop is classical [Post, 1942; Rosenberg,
1970; Lau, 2006], but the present theorem is intentionally narrower than a
full Rosenberg-complete classification claim. ∎

The significance of T₀ is not that it is the only algebraic invariant of the
clone. It is that T₀ is the designated-zero preservation law that directly
governs the impossibility of internal unknown resolution. In that sense the
problem is concentrated at a single formal boundary even though ancillary
invariants may also survive.

## 4 Theorem II: Information Gates as Conservative T₀-Preserving Open Updates

Once T₀ is isolated as the load-bearing designated-zero obstruction for
internal unknown-resolution, the natural question is whether UNKNOWN
resolution can occur without violating it. The answer depends on separating
internal closure from open update. T₀ constrains operations whose relevant
inputs are all zero. It does not prohibit state change when nonzero
information arrives through an explicitly modeled external channel.

The gate-level clauses from Section 2 and Appendix B can be lifted to a mixed
term calculus built from T₀-preserving internal operations together with
typed open updates. This is the form needed to show that open resolution is
not merely a local exception, but a conservative pointed extension of the
closed internal core. Let F be a family of internal operations on D such that
F ⊆ T₀. In particular, the WCY-OC internal core isolated in Theorem 1
satisfies this hypothesis.

**Definition (Mixed Pointed Extension of the Closed Core).** Fix a pointed
external channel (Ext, 0_Ext, adm) as in Section 2, and let
IG : D × Ext → D be compatible with that channel. For internal variables
x₁, …, x_n of sort D and external token variables ε₁, …, ε_m of sort Ext,
define the mixed term language 𝓛(F, IG) inductively as follows.

1. each x_i is a D-term;
2. if f ∈ F is k-ary and t₁, …, t_k are D-terms, then f(t₁, …, t_k) is a
   D-term;
3. if t is a D-term and ε_j is an external token variable, then IG(t, ε_j)
   is a D-term.

The sublanguage generated without IG and without external variables is
called the closed core.

**Lemma (Closed-Core Embedding).** *If a term t lies in the closed core, then
its interpretation in 𝓛(F, IG) agrees exactly with its interpretation in the
internal calculus generated by F.*

*Proof.* By induction on the closed-core term t. If t = x_i, its
interpretation in both calculi is the value assigned to x_i. If
t = f(t₁, …, t_k) with f ∈ F, then by the induction hypothesis each t_i has
the same interpretation in both calculi under any fixed assignment, and both
calculi apply the same operation f to the resulting values. A closed-core
term contains no occurrence of IG and no external variable, so no other
formation clause applies. Hence the two interpretations agree for every
internal assignment and every external assignment. ∎

**Lemma (Pointed-Zero Preservation for Mixed Terms).** *Every D-term t in
𝓛(F, IG) satisfies*

t(0, …, 0; 0_Ext, …, 0_Ext) = 0.

*Proof.* By induction on term formation. The variable case is immediate:
each x_i evaluates to 0. If t = f(t₁, …, t_k) with f ∈ F, then by the induction
hypothesis each t_i evaluates to 0 at the pointed all-zero/all-null input,
and since F ⊆ T₀ one has f(0, …, 0) = 0. If t = IG(u, ε_j), then the
induction hypothesis gives u(0, …, 0; 0_Ext, …, 0_Ext) = 0, while ε_j
evaluates to 0_Ext, so compatibility yields

t(0, …, 0; 0_Ext, …, 0_Ext) = IG(0, 0_Ext) = 0. ∎

**Theorem 2** (Conservative Pointed Extension by Typed Open Update). *Let
F ⊆ T₀, let (Ext, 0_Ext, adm) be a pointed external channel, and let
IG : D × Ext → D be a compatible information gate. Then 𝓛(F, IG) is a
conservative pointed extension of the closed internal core in the following
sense.*

1. ***Closed-core conservativity.*** *If a term t lies in the closed core,
   then its interpretation in 𝓛(F, IG) agrees exactly with its
   interpretation in the internal calculus generated by F.*
2. ***Pointed-zero preservation of the extension.*** *Every D-term
   t ∈ 𝓛(F, IG) satisfies t(0, …, 0; 0_Ext, …, 0_Ext) = 0.*
3. ***External-source necessity for resolution at internal zero.*** *If for
   some external assignment (e₁, …, e_m) one has
   t(0, …, 0; e₁, …, e_m) ∈ {1, 2}, then e_j ≠ 0_Ext for at least one j.*

*In particular, adjoining IG does not create any closed-core counterexample
to T₀. Resolution from UNKNOWN to the resolved layer in the extended calculus
occurs only through admitted nonnull external input.*

*Proof.* Part (1) is the closed-core embedding lemma above. Part (2) is
the pointed-zero preservation lemma above. For part (3), suppose instead
that every external input were null, i.e. e₁ = ⋯ = e_m = 0_Ext. Then part
(2) gives t(0, …, 0; e₁, …, e_m) = 0. But 0 ∉ {1, 2}, contrary to the
hypothesis. Therefore at least one external token must be nonnull. ∎

This strengthened form is the formal heart of the paper. It explains why
explicit unknown marking is not merely good annotation practice. It is the
boundary marker required to distinguish two different kinds of state change:
internal closure in a T₀-preserving core and open resolution through admitted
external input. In that sense the proposal is closer to explicit update
semantics than to any account that treats resolution as an untyped internal
jump [van Ditmarsch et al., 2008].

**Corollary.** *Any sound account of UNKNOWN resolution in the present
framework must distinguish internal closure from typed open update.
Equivalently, any formalism that collapses the pointed null external input
with admitted nonnull external input must either abandon pointed-zero
preservation for the mixed calculus or misdescribe an open update as an
internal closure step.*

### 4.1 Restricted Dual Interface: Discrimination Gate

The current paper does not attempt a full four-valued conflict logic, but the
same typed-interface perspective suggests a narrow dual to IG for
realizations that explicitly represent conflict states.

The preceding theorem explains why IG can be promoted to a main-text theorem
while DG remains only an extension point: the IG side inherits a pointed
designated-zero law from the closed core together with typed admissibility
from the external channel, whereas the richer conflict layer has not yet been
axiomatized at comparable strength.

**Definition (Restricted Discrimination Gate).** Let C denote an explicit
conflict layer of a realization, and let Crit denote externally admitted
criteria. A restricted discrimination gate is a typed map

DG : C × Crit → (C or R)

where R is the resolved layer, zero criterion leaves the conflict state
unchanged, and nonzero criterion may map the conflict state to one of the
admissible resolved states.

In the present paper DG is only a disciplined extension point. Unlike IG, it
is not yet promoted to a full theorem because the richer conflict layer and
its preservation law are not yet axiomatized at the same level of rigor as
T₀.

## 5 Theorem III: Finite-Energy Event Bound

Open updates make legitimate resolution possible, but they do not by
themselves guarantee good behavior. A void-resolution process may recurse:
resolving one unknown can reveal another. Without a resource argument,
nothing prevents the formalism from tolerating unbounded chains of genuine
resolving acts. The finite-energy layer is introduced to exclude that failure
mode.

**Theorem 3** (Finite-Energy Event Bound). *Assume a finite episode τ with
E_τ < ∞. Assume further that each genuine void-resolution event consumes at
least ε_min > 0. Then the number of such events in τ is at most
⌊E_τ / ε_min⌋. In particular, no episode contains infinitely many
positive-cost void-resolution events.*

*Proof.* Let m be the number of genuine void-resolution events in τ. Each
such event consumes at least ε_min by hypothesis, so the total energy they
consume is at least m·ε_min; since the total available energy is at most
E_τ, we get m·ε_min ≤ E_τ, hence m ≤ E_τ/ε_min, and since m is an integer,
m ≤ ⌊E_τ/ε_min⌋. In particular m is finite, so an infinite positive-cost
resolution chain is impossible. (This is Lemma C.2; Appendix C also gives a
separate lexicographic sufficient condition for full process termination,
Lemma C.3 and Proposition C.6.) The bound is not imposed by an external
depth cap: it follows from internal resource accounting once the calculus
is placed inside a finite episode. ∎

**Remark.** This theorem bounds positive-cost resolution events, not
arbitrary zero-cost administrative steps. Full process termination therefore
requires either that every step consumes positive cost or that a separate
well-founded progress measure be supplied for the free administrative layer.
Appendix C now also records a canonical appendix-level instantiation of that
auxiliary measure under an additional finite line-budget assumption, while
leaving Theorem 3 itself unchanged.

**Proposition (Energy Incompleteness).** *There may exist truths reachable in
a richer episode that are unreachable within the energy budget of the current
episode.*

This is not a theorem about the impossibility of truth. It is a theorem about
bounded reachability. The present framework does not claim a Gödel-style
limitation of formal principle. It claims a resource limitation on what can
be reached within a finite reasoning episode. In that respect it is
compatible with the broad reversible-computation lesson that logical
structure and resource cost must be distinguished rather than collapsed into
one notion [Landauer, 1961; Bennett, 1973].

## 6 Theorem IV: Dimensional Coupling for State-Preserving Negation

The last structural question concerns negation. The dual-rail realization
suggests that negation cannot be realized while remaining on a single
undecomposed carrier if one must preserve access to both the source content
and its complement during realization. The theorem must be stated carefully.
The issue is not whether a truth table for negation exists. The issue is what
kind of carrier is required to realize it in a state-preserving way.

**Theorem 4** (Dimensional Coupling for State-Preserving Negation). *Consider
a realization of negation in which, after complementary content is produced,
the realized state must still retain a decodable source component. Any such
realization requires a carrier with at least two concurrently readable state
components. In the minimal WCY-OC realization this appears as a lift from D
to a product-like space, concretely instantiated by the dual-rail form.*

*Proof.* The state-preserving regime of the statement is formalized by
Definition D.4: a realization with encoding η, update Ñ, and readable
projections π_src, π_tgt satisfying π_src(Ñ(η(x))) = x and
π_tgt(Ñ(η(x))) = N(x) for all x ∈ D. By Lemma D.5, the joint readout
x ↦ (π_src(Ñ(η(x))), π_tgt(Ñ(η(x)))) equals x ↦ (x, N(x)) — a faithful
two-readout image in the product D × D, i.e. two concurrently readable
state components. A single readable component cannot suffice: if only one
projection π were available, the two requirements would force
π(Ñ(η(x))) = x and π(Ñ(η(x))) = N(x) simultaneously, hence N(x) = x for
every x, contradicting the nontriviality of negation. Theorem D.3 records
the same pair-capacity necessity for any classical execution of an
involution. The dual-rail construction of Section 2.5 realizes the minimal
explicit form of this two-readout support. All cited results are proved in
full in Appendix D. ∎

The point is not to insist that every abstract account of negation must
literally be written as D × D. The claim is narrower and stronger at the same
time: realizations of negation that preserve source accessibility during
execution require dimensional coupling. The WCY-OC dual-rail form is
therefore not a stylistic embellishment but a structural necessity for that
realization regime.

**Proposition 4.1** (Fixed-Point/Flip Geometry of Swap Negation). *Let P be
the rail-swap involution on the dual-rail carrier ℝ². Then*

ℝ² = Fix(P) ⊕ Flip(P)

*with Fix(P) = span{(1,1)} and Flip(P) = span{(1,−1)}. Under P, the strength
coordinate is preserved and the direction coordinate changes sign. Hence
directionless states lie on the fixed-point line, while resolved polarity
pairs occupy equal-strength opposite-direction positions.*

*Proof.* Direct computation gives P(1,1) = (1,1) and
P(1,−1) = (−1,1) = −(1,−1), so (1,1) and (1,−1) are eigenvectors of P with
eigenvalues +1 and −1 (Proposition D.8). Being linearly independent, they
form a basis of ℝ², so ℝ² = Fix(P) ⊕ Flip(P) with the stated spans. Solving
(e₊, e₋) = s(1,1) + d(1,−1) componentwise gives s + d = e₊ and s − d = e₋,
whose unique solution is s = (e₊+e₋)/2 and d = (e₊−e₋)/2 (Corollary D.9).
Applying P fixes the s-component and negates the d-component. Hence d = 0
characterizes the fixed-point line, and the resolved pair TRUE = (1,0),
FALSE = (0,1) has equal strength s = 1/2 and opposite direction d = ±1/2.
The proposition does not itself prove dimensional coupling; it identifies
what the coupled carrier preserves: a readable strength component together
with a signed direction component. ∎

## 7 Artifacts and Mechanization

The formal theory is accompanied by machine-checked companions with distinct
jobs. Neither replaces the manuscript proofs; together they make the theorem
layer inspectable and falsifiable.

**The Lean 4 companion** (`wcy_oc_lean`, shipped with this edition; core
Lean 4 only, no mathlib, no `native_decide`, no `sorry`; kernel axiom
profile at most `[propext, Quot.sound]`) covers:

- **the audited obstruction core** for AND₃, OR₃, NOT₃
  (`WcyOcLean.Ternary`, `WcyOcLean.Theory`): generator preservation, the
  clone-closure Lemma A.4 (`t0_is_clone`, `F_subset_T0`), and
  T₀ = Pol({0});
- **the typed pointed-channel theorem at full term level**
  (`WcyOcLean.InformationGate`): pointed channels and compatible gates
  (Definitions B.1–B.2), the gate-level Lemmas B.3–B.4, and **Theorem 2 in
  all three parts** — closed-core conservativity
  (`closed_core_conservative`), pointed-zero preservation (`pointed_zero`),
  and external-source necessity (`external_source_necessity`, with an
  existential form under decidable token equality) — stated for an arbitrary
  internal family F ⊆ T₀, with the WCY-OC core qualifying via
  `F_subset_T0`;
- **the finite event-bound and termination lemmas** (`WcyOcLean.Energy`):
  the event-count Lemma C.2 (`event_count_bound`), its budget-failure
  contrapositive, and the canonical lexicographic termination package of
  Lemma C.3 / Proposition C.6 via a linearized measure, including a
  constructive no-infinite-run theorem;
- **the two-rail swap geometry and the discrete OC specialization**
  (`WcyOcLean.Swap`, `WcyOcLean.OcSpecialization`): the fixed/flip
  decomposition of Proposition 4.1 in exact doubled-integer coordinates,
  the diagonal fixed-point characterization, the state-preserving branch of
  Appendix D (graph realization and readout injectivity), and the
  four-state OC table;
- **beyond the paper's claims** (`WcyOcLean.Coatom`): a self-contained
  kernel proof that T₀ is a *maximal* clone (coatom) on D — strictly more
  than Theorem 1 asserts; the paper's scope note (no full uniqueness claim)
  is unchanged.

**The audit replay** (`verification/wcy1_audit_replay_v1.py`) exhaustively
re-checks every finite or enumerable claim: the Section 2 gate tables, the
full Appendix A obstruction profile (including all six total orders and all
twenty-seven affine candidates), the Appendix B quotient hierarchy at
artifact level (fiber classes and the saturation R₀(F,U) = D of Proposition
B.15), the Appendix C arithmetic, and the Appendix D geometry with its OC
table. All seventeen checks pass; the frozen output ships alongside the
script.

The executable trace-witness layer described in earlier drafts (serialized
explicit-unknown lines, gate states, budget tags, source references) remains
a project-level artifact outside this repository; its role is witnessing, not
proof, and nothing in the theorem layer depends on it.

## 8 Limitations and Future Work

The paper should be explicit about what it does not prove. First, the theory
isolates T₀ as the load-bearing designated-zero preservation law for internal
unknown-resolution, but it does not claim that no other invariant survives;
Appendix A records a surviving nontrivial equivalence relation that blocks
any return to uniqueness rhetoric. Nor does the paper yet offer a complete
treatment of richer conflict layers. The restricted DG interface is therefore
only a typed extension point, not a completed conflict theorem.

Second, the finite-energy theorem is rigorous only at the level of
positive-cost event bounds after the energy model is fixed at the episode
level; stronger claims about full process termination or global resource
derivation remain future work. On the open-update side, the appendices now
identify both the canonical UNKNOWN-fiber quotient and its pointed-zero
mixed-term lift via the reachable-profile quotient. In the intended
nontrivial WCY-OC specialization this lift saturates to the full column
quotient, but general full-column and classwise-collapse analyses remain
beyond the current manuscript. Third, Appendix D is intentionally narrow: it
keeps only the pair-capacity argument, the state-preserving branch, and the
two-rail geometry actually used by Theorem 4 and Proposition 4.1. Fourth, the
broader continuous and spectral negation program, including κ₋, NDF, and
attention/MLP diagnostics, remains companion-note material until its
invariants and proof obligations are more stable. The Lean companion shares
that narrowness by design: it formalizes the paper-core results, not a larger
ambient carrier theory.

These are real limitations, but they no longer undermine the formal core. The
four main theorems stand independently of those expansions.

## 9 Conclusion

The central contribution of the paper is a sharpened formal picture of one
exact boundary. In the ternary WCY-OC setting, the question is not how much
ontology can be attached to unresolved states, but when resolution can
legitimately cross out of universal internal zero without changing the closed
T₀-preserving core. In that setting, T₀ is the load-bearing designated-zero
preservation law for internal unknown-resolution, and Appendix A makes the
surrounding obstruction profile explicit without overclaiming full
maximal-clone uniqueness. The main strengthening of the extended manuscript
is that typed open update is no longer treated merely as a gate-level
exception clause: a pointed external channel together with a compatible
information gate yields a conservative extension of the closed T₀-preserving
core. Closed-core interpretations remain unchanged, pointed zero is preserved
throughout the mixed calculus, and resolution from UNKNOWN at universal
internal zero forces admitted nonnull external source. Once reasoning
episodes are given finite available energy and each genuine resolving act has
positive cost, the number of such acts is bounded. Finally, the dual-rail
geometry of negation splits the carrier into a fixed-point line and a flip
line, clarifying why state-preserving realizations of negation require
dimensional coupling. At appendix level, the open-update analysis is further
refined by a quotient hierarchy for pointed-zero mixed terms, culminating in
a WCY-OC-specific saturation result under the intended nontrivial regime;
this remains an appendix refinement rather than a fifth main theorem.
Together these results give WCY-OC a defensible status as a logic of explicit
unresolved states under bounded, typed, conservative open update.

## Appendix A — Obstruction-Class Audit Behind Theorem 1

### A.1 Scope of the audit

The main theorem should not claim more classification than it actually
proves. This appendix therefore audits only the obstruction profile
explicitly needed for Theorem 1. Included in the audit are T₀, T₁, T₂, M_τ
for arbitrary total orders τ on D, the prime-permutation class P_π generated
by the 3-cycle π = (012), the affine family L₃ over GF(3), and the surviving
equivalence relation θ = {{0}, {1,2}}. The appendix is not a full
Rosenberg-complete maximal-clone classification.

### A.2 Exact generator tables

Let D = {0,1,2}, with 0 = UNKNOWN, 1 = TRUE-family, and 2 = FALSE-family. The
ternary generators are conservative conjunction with unresolved-state
propagation and false dominance, liberal disjunction with unresolved-state
ignoring and true dominance, and the involution fixing 0 and swapping 1 and
2. Their exact tables are the same as those listed in Section 2.

### A.3 Family definitions

**Definition A.1.** For an n-ary operation f : Dⁿ → D:
f ∈ T₀ iff f(0,…,0) = 0; f ∈ T₁ iff f(1,…,1) = 1; f ∈ T₂ iff
f(2,…,2) = 2.

**Definition A.2.** Let τ be any total order on D, and let ≤_τ denote the
induced componentwise product order on Dⁿ. Then f ∈ M_τ iff
a ≤_τ b ⟹ f(a) ≤_τ f(b) for all input tuples a, b of the same arity.

**Definition A.3.** Let π = (012) be the cyclic permutation of D. An n-ary
operation f : Dⁿ → D lies in P_π iff
f(π(x₁), …, π(x_n)) = π(f(x₁, …, x_n)) for all inputs.

**Definition A.4.** An n-ary map f : Dⁿ → D lies in L₃ iff it is affine over
GF(3), that is, iff there exist coefficients a₀, …, a_n ∈ GF(3) such that
f(x₁, …, x_n) = a₀ + a₁x₁ + ⋯ + a_nx_n (mod 3) for all inputs.

**Definition A.5.** Let θ be the equivalence relation on D with blocks
{{0}, {1,2}}. Then Pol(θ) denotes the family of operations preserving θ.

### A.4 Closure lemma

**Lemma A.4.** *Let K be any family of operations on D that is closed under
composition and contains all projections. If every generator in a generating
set G belongs to K, then Clo(G) ⊆ K. Equivalently, if some generator already
fails to belong to K, then Clo(G) ⊄ K.*

*Proof.* The first statement is the standard closure argument: every term
operation built from generators in G is obtained from projections and
repeated composition, so it remains in K. The contrapositive gives the second
statement. If a generator lies outside K, then the clone generated by G
cannot be contained in K because that generator itself already belongs to the
clone. ∎

### A.5 The T₀ containment witness

**Proposition A.5.** *Let F = Clo{AND₃, OR₃, NOT₃}. Then F ⊆ T₀.*

*Proof.* Each generator preserves 0: AND₃(0,0) = 0, OR₃(0,0) = 0,
NOT₃(0) = 0. Hence each generator lies in T₀. Since T₀ is closed under
composition and contains projections, Lemma A.4 implies F ⊆ T₀. ∎

### A.6 Escape from T₁ and T₂

**Proposition A.6.** *F is not contained in T₁ and is not contained in T₂.*

*Proof.* The single witness NOT₃ is enough for both claims: NOT₃(1) = 2 ≠ 1
and NOT₃(2) = 1 ≠ 2. Hence NOT₃ ∉ T₁ and NOT₃ ∉ T₂. Lemma A.4 implies
F ⊄ T₁ and F ⊄ T₂. ∎

### A.7 Escape from total-order monotonicity

**Proposition A.7.** *For every total order τ on D, F is not contained in
M_τ.*

*Proof.* Fix any total order τ on D. Since τ is total, either 1 <_τ 2 or
2 <_τ 1. But NOT₃ swaps 1 and 2. Therefore: if 1 <_τ 2, monotonicity would
require NOT₃(1) ≤_τ NOT₃(2), that is, 2 ≤_τ 1, contradiction; if 2 <_τ 1,
monotonicity would require NOT₃(2) ≤_τ NOT₃(1), that is, 1 ≤_τ 2,
contradiction. Hence NOT₃ ∉ M_τ for every total order τ on D. By Lemma A.4,
F is not contained in any such monotonicity family. ∎

For the ordinary order 0 < 1 < 2, OR₃ already fails monotonicity because
(0,2) ≤ (1,2) but OR₃(0,2) = 2 > 1 = OR₃(1,2).

### A.8 Escape from the prime-permutation class

**Proposition A.8.** *F is not contained in P_π.*

*Proof.* Take π = (012). Then AND₃(π(0), π(1)) = AND₃(1,2) = 2 while
π(AND₃(0,1)) = π(0) = 1. So AND₃(π(0), π(1)) ≠ π(AND₃(0,1)). Hence
AND₃ ∉ P_π, and by Lemma A.4, F ⊄ P_π. ∎

### A.9 Escape from the affine family

**Proposition A.9.** *F is not contained in L₃.*

*Proof.* It is enough to show that AND₃ is not affine over GF(3). Assume for
contradiction that AND₃(x,y) = a₀ + a₁x + a₂y (mod 3) for some coefficients
a₀, a₁, a₂ ∈ GF(3). From the table one obtains AND₃(0,0) = 0,
AND₃(1,0) = 0, AND₃(0,1) = 0, so a₀ = a₁ = a₂ = 0. But then the affine
expression would be identically zero, contradicting AND₃(1,1) = 1. Therefore
AND₃ ∉ L₃, and Lemma A.4 yields F ⊄ L₃. ∎

**Remark.** This also clarifies a common misstep: NOT₃ itself is affine over
GF(3) because NOT₃(x) = 2x (mod 3). Thus NOT₃ is not the affine escape
witness. AND₃ is.

### A.10 Surviving equivalence relation

**Proposition A.10.** *Let θ = {{0}, {1,2}}. Then every generator preserves
θ, and therefore F ⊆ Pol(θ).*

*Proof.* For NOT₃, the block {0} is fixed and the block {1,2} is preserved
because NOT₃ swaps 1 and 2. For AND₃, the output is 0 exactly when at least
one input is 0, and otherwise the output stays in {1,2}. For OR₃, the output
is 0 only at (0,0), and every other input pair lands in {1,2}. Hence all
generators preserve the split between the unresolved block and the resolved
block. Lemma A.4 then gives F ⊆ Pol(θ). ∎

### A.11 Audited obstruction profile

**Theorem A.11** (Audited Obstruction Profile). *Let
F = Clo{AND₃, OR₃, NOT₃} over D = {0,1,2} with the operations defined in
Section 2. Then F ⊆ T₀. Moreover, F is not contained in T₁, T₂, any
total-order monotonicity family on D, the prime-permutation class P_π for
π = (012), or L₃. At the same time, F ⊆ Pol(θ) for θ = {{0}, {1,2}}. Thus
the point of the main theorem is not full maximal-clone uniqueness. It is the
narrower claim that T₀ is the load-bearing designated-zero preservation law
for internal unknown-resolution in the present ternary core.*

*Proof.* Combine Propositions A.5 through A.10. ∎

**Scope note.** This appendix intentionally stops at the audited profile
above. It does not claim a full Rosenberg-complete uniqueness theorem. On the
contrary, Proposition A.10 records a concrete surviving invariant beyond T₀,
namely the resolved/non-resolved equivalence relation θ. (The Lean companion
additionally proves that T₀ is a maximal clone on D — see Appendix E — but
the present paper's claims do not depend on that stronger fact.)

## Appendix B — Typed Input Space for IG

This appendix records the pointed-channel support facts used by Theorem 2
together with the collapsed artifact-level specialization. Lemmas B.3–B.4 are
the gate-level base cases; the main text lifts them from single applications
of IG to arbitrary mixed terms built from F ⊆ T₀ and IG.

### B.1 Pointed external channel

**Definition B.1.** By a pointed external channel we mean a triple
(Ext, 0_Ext, adm) where Ext is a set, 0_Ext ∈ Ext is a distinguished null
token, and adm : Ext → D is an admissibility map satisfying adm(0_Ext) = 0,
and adm(e) ∈ {1,2} if e ≠ 0_Ext.

The element 0_Ext represents the absence of newly admitted external
information. Nonzero external tokens are already typed into the resolved
layer through adm.

### B.2 Typed information gate

**Definition B.2.** Given a pointed external channel (Ext, 0_Ext, adm), an
information gate compatible with that channel is a map IG : D × Ext → D such
that IG(0, 0_Ext) = 0; IG(0, e) = adm(e) for every e ≠ 0_Ext; internal
closure and open update are not identified with one another.

### B.3 Pointed-zero preservation lemma

**Lemma B.3.** *If IG : D × Ext → D satisfies IG(0, 0_Ext) = 0, then IG is
T₀-preserving at the pointed universal-zero input.*

*Proof.* The theorem does not treat Ext as another copy of D; it treats Ext
as a pointed carrier with one distinguished null token. Accordingly, the
mixed interface has exactly one input at which both the internal state is
designated zero and the external channel carries no admitted information,
namely (0, 0_Ext). By hypothesis, IG(0, 0_Ext) = 0. This is precisely the
designated-zero preservation condition relevant to the typed open-update
interface. ∎

### B.4 Open-update separation lemma

**Lemma B.4.** *Assume IG(0, 0_Ext) = 0 and IG(0, e) = adm(e) for every
e ≠ 0_Ext. Then for every nonzero external token e, one has
IG(0, e) ∈ {1,2}. Hence the transition UNKNOWN → resolved can occur without
violating the pointed-zero preservation law.*

*Proof.* Fix e ≠ 0_Ext. By the compatibility clause, IG(0, e) = adm(e). By
Definition B.1, adm(e) ∈ {1,2}. Therefore IG(0, e) lands in the resolved
layer. At the same time, the mixed input under discussion is (0, e), not
(0, 0_Ext), so the pointed universal-zero premise is not the relevant premise
for this step. The resulting state change is thus not an internal
counterexample to T₀; it is a typed open update whose effect is controlled by
admissibility and compatibility. ∎

### B.5 UNKNOWN-fiber quotient

**Definition B.5.** Let U : D × Ext → D be any map satisfying
U(0, 0_Ext) = 0 and U(0, e) ∈ {1,2} for every e ≠ 0_Ext. Define an
equivalence relation on Ext by e ∼_fib^U e′ ⟺ U(0,e) = U(0,e′). The
quotient Ext/∼_fib^U is called the UNKNOWN-fiber quotient of U.

### B.6 Canonical quotient typing on the UNKNOWN fiber

**Proposition B.6.** *Let U : D × Ext → D satisfy the hypotheses of
Definition B.5. Then the map adm_U : Ext/∼_fib^U → D, adm_U([e]) = U(0,e),
is well-defined, satisfies adm_U([0_Ext]) = 0, and maps every nonnull class
to the resolved layer {1,2}. Thus the external typing visible at the UNKNOWN
row is canonically recovered from U itself.*

*Proof.* Well-definedness is immediate from the definition of ∼_fib^U: if
[e] = [e′], then U(0,e) = U(0,e′), so adm_U([e]) = adm_U([e′]). The
null-class statement is adm_U([0_Ext]) = U(0, 0_Ext) = 0. If [e] ≠ [0_Ext],
then in particular e ≠ 0_Ext, since every element equivalent to 0_Ext must
have the same value U(0,e) = U(0,0_Ext) = 0, excluded by the second
hypothesis. Hence U(0,e) ∈ {1,2}, so adm_U([e]) lies in the resolved
layer. ∎

**Corollary B.7.** *The UNKNOWN-fiber quotient has at most three classes: the
null class, the class of tokens resolving UNKNOWN to 1, and the class of
tokens resolving UNKNOWN to 2. For a compatible information gate IG,
adm_IG([e]) = IG(0,e) = adm(e), so the theorem-level admissibility map
factors canonically through the UNKNOWN-fiber quotient.*

*Proof.* Only the values 0, 1, and 2 can occur on the UNKNOWN row, and
Definition B.5 identifies external tokens exactly by equality of those
values. The final identity is the compatibility clause from Definition
B.2. ∎

**Scope note.** This appendix-level quotient is deliberately the smallest
open-update quotient visible at the UNKNOWN row. Richer quotients that track
behavior on larger reachable state sets belong to the next expansion layer of
the extended manuscript, not to the present appendix result.

### B.8 Artifact-level specialization

The executable witness layer uses a collapsed specialization of the
theorem-level objects: Ext_art = D, 0_Ext = 0, adm = id_D. So the shipped
helper `information_gate(internal, external)` is a collapsed pointed-channel
witness for the theorem layer. At the witness level the compatibility clause
becomes the concrete identity `information_gate(0, e) = e = id_D(e)` for
every nonzero e ∈ D. This specialization is sufficient for witness
generation and sanity-checking the theorem shape, but the theorem itself
remains stated at the more abstract typed level above.

The next appendix package lifts this one-step perspective from the UNKNOWN
row to the canonical quotient governing pointed-zero evaluation of arbitrary
mixed terms.

### B.9 Reachable-Profile Quotients for Pointed-Zero Mixed Terms

The UNKNOWN-fiber quotient from Definition B.5 and Corollary B.7 is exact for
one-step open update at the 0 row. Once mixed terms are allowed to nest
internal operations and open updates, the canonical quotient must be refined
from row-0 behavior to behavior on the whole pointed-zero reachable set.

**Definition B.9.** Let F ⊆ T₀, and let U : D × Ext → D be an open-update
map. Define the zero-reachable state set R₀(F,U) ⊆ D to be the least subset
satisfying: 0 ∈ R₀(F,U); if f ∈ F is k-ary and a₁, …, a_k ∈ R₀(F,U), then
f(a₁, …, a_k) ∈ R₀(F,U); if a ∈ R₀(F,U) and e ∈ Ext, then
U(a,e) ∈ R₀(F,U).

Intuitively, R₀(F,U) is the set of values actually reachable by mixed
subterms when all internal variables start at 0.

**Lemma B.10.** *The set R₀(F,U) is exactly the set of values obtainable by
evaluating mixed terms in 𝓛(F,U) at all-zero internal input.*

*Proof.* First, every pointed-zero value of a mixed term lies in R₀(F,U),
by induction on term formation: an internal variable evaluates to
0 ∈ R₀(F,U); for t = f(t₁, …, t_k), the subterm values lie in R₀(F,U) by
the induction hypothesis and R₀(F,U) is closed under f by Definition B.9;
for t = U(s, ε_j), the value a of s lies in R₀(F,U) and R₀(F,U) is closed
under U(a, ·). Conversely, every element of R₀(F,U) is realized, by
induction on the closure construction: 0 is realized by any internal
variable at zero input. If a = f(a₁, …, a_k) with each a_i realized by a
term s_i under some external assignment, rename the external variables of
the s_i apart so that a single external assignment realizes all of them
simultaneously; then f(s₁, …, s_k) realizes a. If a = U(b, e) with b
realized by a term s, then U(s, ε) with a fresh external variable ε
assigned the token e realizes a. ∎

**Definition B.11.** Define an equivalence relation on Ext by
e ≡_{F,U}^{pt} e′ ⟺ ∀a ∈ R₀(F,U), U(a,e) = U(a,e′). Write
Q_{F,U}^{pt} := Ext/≡_{F,U}^{pt} for the reachable-profile quotient.

**Theorem B.12.** *For every mixed term
t(x₁, …, x_n; ε₁, …, ε_m) ∈ 𝓛(F,U), there exists a unique map
t̄^{pt} : (Q_{F,U}^{pt})^m → D such that for all external assignments
(e₁, …, e_m), t(0, …, 0; e₁, …, e_m) = t̄^{pt}([e₁], …, [e_m]).
Equivalently, pointed-zero evaluation of every mixed term depends only on the
reachable-profile classes of the external tokens.*

*Proof.* We first prove invariance: if e_j ≡_{F,U}^{pt} e′_j for all j,
then t(0,…,0; e₁,…,e_m) = t(0,…,0; e′₁,…,e′_m), by induction on term
formation. Internal variables evaluate to 0 under both assignments. If
t = f(t₁,…,t_k) with f ∈ F, the induction hypothesis gives equal subterm
values, and applying f preserves the equality. If t = U(s, ε_j), the
induction hypothesis gives the same pointed-zero value a for s under both
assignments; a ∈ R₀(F,U) by Lemma B.10, so the definition of ≡_{F,U}^{pt}
yields U(a, e_j) = U(a, e′_j). Invariance shows that
([e₁], …, [e_m]) ↦ t(0, …, 0; e₁, …, e_m) is a well-defined map on
(Q_{F,U}^{pt})^m; call it t̄^{pt}. It satisfies the displayed identity by
construction. For uniqueness, any two maps satisfying the identity agree on
every tuple of classes, because the quotient map Ext^m → (Q_{F,U}^{pt})^m
is surjective. ∎

**Corollary B.13.** *The relation ≡_{F,U}^{pt} is the coarsest equivalence
relation on Ext through which pointed-zero evaluation of every mixed term
factors.*

*Proof.* Theorem B.12 shows that pointed-zero evaluation factors through
≡_{F,U}^{pt}. It remains to show it is the coarsest such relation. Let ∼ be
any equivalence relation on Ext through which pointed-zero evaluation of
every mixed term factors, and suppose e ∼ e′. Fix any a ∈ R₀(F,U). By
Lemma B.10 there exist a mixed term s_a and an external assignment ē
realizing a at all-zero internal input; rename its external variables apart
from a fresh variable ε and form t(x̄; …, ε) := U(s_a, ε). Its pointed-zero
value with ε assigned e is U(a, e), and with ε assigned e′ is U(a, e′).
Since evaluation factors through ∼ and e ∼ e′, these two values are equal:
U(a, e) = U(a, e′). As a ∈ R₀(F,U) was arbitrary, e ≡_{F,U}^{pt} e′. Hence
every such ∼ refines ≡_{F,U}^{pt}, i.e. ≡_{F,U}^{pt} is the coarsest. ∎

**Corollary B.14.** *Define three equivalence relations on Ext by
e ∼_U^fib e′ ⟺ U(0,e) = U(0,e′); e ≡_{F,U}^{pt} e′ ⟺ ∀a ∈ R₀(F,U),
U(a,e) = U(a,e′); e ∼_U^col e′ ⟺ ∀x ∈ D, U(x,e) = U(x,e′). Then
∼_U^col ⊆ ≡_{F,U}^{pt} ⊆ ∼_U^fib. Consequently, the reachable-profile
quotient interpolates between the UNKNOWN-fiber quotient and the full column
quotient. Since R₀(F,U) ⊆ D and |D| = 3, one always has
|Q_{F,U}^{pt}| ≤ 3^{|R₀(F,U)|} ≤ 27.*

*Proof.* If e ∼_U^col e′, then U(a, e) = U(a, e′) for every a ∈ D, hence
in particular for every a ∈ R₀(F,U) ⊆ D, so e ≡_{F,U}^{pt} e′. If
e ≡_{F,U}^{pt} e′, then since 0 ∈ R₀(F,U) we get U(0, e) = U(0, e′), so
e ∼_U^fib e′. This proves both inclusions. For the cardinality bound, the
map e ↦ (U(a, e))_{a ∈ R₀(F,U)} induces a well-defined injection of
Q_{F,U}^{pt} into the set of maps R₀(F,U) → D (two tokens fall in the same
class precisely when their profiles agree), whence
|Q_{F,U}^{pt}| ≤ 3^{|R₀(F,U)|} ≤ 3³ = 27. ∎

**Proposition B.15.** *Assume that the internal core contains a unary
operation τ with τ(0) = 0, τ(1) = 2, τ(2) = 1. Suppose also that U is
nontrivial on the UNKNOWN fiber, i.e. there exists e ∈ Ext such that
U(0,e) ∈ {1,2}. Then R₀(F,U) = D. Consequently,
≡_{F,U}^{pt} = ∼_U^col. In particular, for the intended WCY-OC
specialization with NOT₃ internally available, any nontrivial open update
saturates pointed-zero reachability and forces the reachable-profile quotient
to coincide with the full column quotient.*

*Proof.* By definition, 0 ∈ R₀(F,U). By the nontriviality hypothesis
there exists e ∈ Ext with U(0, e) ∈ {1,2}; since 0 ∈ R₀(F,U) and R₀(F,U)
is closed under U(·, e), we get U(0, e) ∈ R₀(F,U). The internal core
contains the involution τ and R₀(F,U) is closed under internal operations,
so τ(U(0, e)) ∈ R₀(F,U); as τ swaps 1 and 2, both resolved values lie in
R₀(F,U). Hence R₀(F,U) = {0,1,2} = D. With R₀(F,U) = D, the defining
condition of ≡_{F,U}^{pt} is agreement at every a ∈ D, which is precisely
∼_U^col; combined with the inclusion ∼_U^col ⊆ ≡_{F,U}^{pt} of Corollary
B.14, the two relations coincide. ∎

**Scope note.** This package is the first genuine lift beyond the one-step
UNKNOWN-fiber quotient: it governs arbitrary pointed-zero mixed-term
evaluation, and in the WCY-OC-style nontrivial regime it can saturate to the
full column quotient. It still does not treat arbitrary internal valuations
as the ambient evaluation regime, nor does it develop classwise collapse
phenomena.

## Appendix C — Finite-Episode Event Bounds and Termination Conditions

### C.1 Genuine void-resolution events

**Definition C.1.** A genuine void-resolution event in episode τ is a
transition step that resolves an explicitly unresolved state and consumes at
least ε_min > 0 units of the episode energy budget.

The phrase "genuine event" excludes purely administrative bookkeeping steps
that may occur between such events. The purpose of the definition is to
isolate the load-bearing costed transitions from auxiliary free steps that
may still need a separate well-foundedness argument.

### C.2 Event-count lemma

**Lemma C.2.** *Assume a finite episode τ with E_τ < ∞. If each genuine
void-resolution event consumes at least ε_min > 0, then the number of such
events in τ is at most ⌊E_τ / ε_min⌋.*

*Proof.* Let m denote the number of genuine void-resolution events that occur
in τ. By Definition C.1, each such event consumes at least ε_min, so the
total energy consumed by genuine events is at least m·ε_min. Since the total
available episode energy is at most E_τ, one must have m·ε_min ≤ E_τ.
Dividing by the positive scalar ε_min yields m ≤ E_τ/ε_min, and since m is
an integer, it follows that m ≤ ⌊E_τ/ε_min⌋. ∎

### C.3 Lexicographic termination lemma

**Lemma C.3.** *Assume the hypotheses of Lemma C.2. Let W be a well-founded
set with order <_W, and suppose each step of a void-resolution process
carries an auxiliary administrative measure w ∈ W. Assume every step of the
process satisfies exactly one of the following: it is a genuine
void-resolution event and consumes at least ε_min, or it consumes no
guaranteed positive event cost but strictly decreases the administrative
measure w. Then every such process terminates.*

*Proof.* Let N_τ = ⌊E_τ/ε_min⌋. By Lemma C.2, no process satisfying the
standing energy hypothesis can contain more than N_τ genuine void-resolution
events. For each process state s, let n(s) denote the remaining number of
genuine events that can still occur along any continuation of the current run
without violating that bound. Associate to s the lexicographic measure
μ(s) = (n(s), w(s)) ∈ {0, 1, …, N_τ} × W, ordered lexicographically: first
by the natural-number coordinate, then by <_W when the first coordinate is
equal. The set {0, 1, …, N_τ} is finite, and the lexicographic product of a
finite well-founded order with another well-founded order is again
well-founded.

Now consider any single process step from state s to state s′. If the step
is genuine, then one unit of the remaining event budget is spent, so
n(s′) < n(s). If the step is administrative, then no guaranteed positive
event cost is consumed, so the first coordinate does not increase, while the
hypothesis gives w(s′) <_W w(s). In either case, μ(s′) is strictly smaller
than μ(s) in the lexicographic order. Therefore every step strictly
decreases a well-founded measure. An infinite run would produce an infinite
descending chain in a well-founded order, which is impossible. ∎

### C.4 Immediate corollaries

**Corollary C.4.** *If every step of the process consumes at least ε_min,
then the process terminates after at most ⌊E_τ/ε_min⌋ steps.*

**Corollary C.5.** *If the administrative layer is finite-state and never
revisits a previous state at fixed remaining event budget, then Lemma C.3
applies.*

**Proposition C.6** (Canonical Instantiation). *Assume additionally that
every emitted trace line in episode τ costs at least ε_line > 0, and define
L_max = ⌊E_τ/ε_line⌋. For each process state s, let L(s) denote the number
of trace lines emitted so far, and assume each administrative step advances
the trace by one line. Define the administrative measure w(s) = L_max − L(s)
on the finite well-ordered set W = {0, 1, …, L_max}. Then the hypotheses of
Lemma C.3 are satisfied. Consequently every such process terminates.*

*Proof.* The set W = {0, 1, …, L_max} is finite and therefore well-founded
in the usual order. If a step is genuine, Lemma C.3 already uses the decrease
of the remaining event budget coordinate n(s). If a step is administrative,
then by hypothesis it emits exactly one further trace line, so
L(s′) = L(s) + 1 and therefore w(s′) = L_max − L(s) − 1 = w(s) − 1 < w(s).
Thus administrative steps strictly decrease the auxiliary coordinate, while
genuine steps strictly decrease the event-budget coordinate. Lemma C.3
therefore applies with this explicit choice of W and w. ∎

Equivalently, one may take L_max as a primitive finite trace-length bound on
the episode rather than deriving it from a positive per-line cost. The
present proposition is recorded only at appendix level, because the main text
intentionally states Theorem 3 in the narrower event-bound form.

These corollaries and Proposition C.6 explain the precise boundary between
the proven event bound and stronger full-process termination claims. The
main manuscript therefore states only Lemma C.2-level content in theorem form
and leaves the lexicographic strengthening in the appendix, where its
additional hypotheses can be named explicitly.

## Appendix D — Pair Capacity, State-Preserving Branch, and Two-Rail Geometry

### D.1 Scope of the appendix

The main text keeps Theorem 4 narrow: it is about realizations of negation
that preserve concurrent readability of source and target information. This
appendix supplies only the local support needed for that claim and for
Proposition 4.1. Appendix D does three things: it identifies why executed
involutory negation requires readable pair capacity; it isolates the
state-preserving two-readout branch used by Theorem 4; and it recovers the
WCY-OC two-rail fixed/flip geometry and the OC specialization used by
Proposition 4.1. It does *not* import a broader conflict theorem package,
classify alternative carrier regimes, or develop the general ambient
rail-permutation theory as part of the present paper.

### D.2 Involutions and executed negation

**Definition D.1.** A map σ : D → D on a finite set D is an involution if
σ ∘ σ = id_D. It is nontrivial if there exists x ∈ D with σ(x) ≠ x.

**Definition D.2.** By a classical execution of an involution σ : D → D we
mean a realized process in which, at some local stage of execution, the
currently consumed input token and the produced output token are jointly
readable by the mechanism itself.

This definition concerns execution rather than bare extensional
specification. It therefore excludes merely stipulating the graph of σ
externally and destructive-overwrite descriptions that erase the input before
a readable output/input pair ever exists inside the executing medium.

### D.3 Pair-capacity necessity

**Theorem D.3** (Pair-Typed Necessity of Executed Involutory Negation). *Let
σ : D → D be a nontrivial involution on a finite domain D. Then every
classical execution of σ requires jointly readable input/output pair
capacity. More precisely, such an execution induces a readable image inside
the product type D × D, and that image contains the graph carrier
Γ_σ = {(x, σ(x)) : x ∈ D}. Accordingly, executed involutory negation cannot
be realized on a single collapsed unreadable carrier alone.*

*Proof.* Because the execution is classical in the sense of Definition D.2,
there exists a local stage at which the mechanism can read both the currently
consumed input token and the produced output token. That readable pair
already determines a map into D × D. Since the executed transformation is σ,
the readable image must include the pair (x, σ(x)) for every input that is
genuinely executed. Hence the graph carrier Γ_σ is contained in the readable
image. A single collapsed unreadable carrier cannot support that jointly
readable pair structure, so it cannot by itself realize the execution regime
under discussion. ∎

### D.4 State-preserving branch

**Definition D.4.** Let N : D → D be a negation map. An explicit
state-preserving realization of N consists of: a carrier X, an encoding
η : D → X, a realization update Ñ : X → X, a readable source projection
π_src : X → D, and a readable target projection π_tgt : X → D, such that for
every x ∈ D one has π_src(Ñ(η(x))) = x and π_tgt(Ñ(η(x))) = N(x).

**Lemma D.5** (Graph Realization of the State-Preserving Branch). *Every
explicit state-preserving realization admits a faithful two-readout image in
D × D, namely the graph carrier Γ_N = {(x, N(x)) : x ∈ D}.*

*Proof.* Apply the two readable projections to the realized state. The map
x ⟼ (π_src(Ñ(η(x))), π_tgt(Ñ(η(x)))) is exactly x ↦ (x, N(x)). Hence the
realized state has a faithful readable image in D × D. ∎

**Corollary D.6.** *If negation is required to preserve a readable source
component while simultaneously materializing readable complementary content,
then the realized state must admit at least a product-like two-readout
representation.*

*Proof.* Apply Lemma D.5. ∎

### D.5 Two-rail swap

The case used directly in WCY-OC is the two-rail swap P(e₊, e₋) = (e₋, e₊).

**Proposition D.7.** *For the two-rail swap, the fixed-point set is the
diagonal Δ = {(v,v) : v ∈ V}.*

*Proof.* By definition, P(e₊, e₋) = (e₊, e₋) iff e₊ = e₋. Hence the
fixed-point set is exactly the diagonal. ∎

In the binary OC specialization V = {0,1}, the diagonal states are (0,0) and
(1,1). These are interpreted as the directionless states UNKNOWN and
CONFLICT.

### D.6 Linear algebra of the swap involution

Now pass from the discrete carrier to ℝ². The swap map is represented by the
matrix P = [[0,1],[1,0]].

**Proposition D.8.** *The eigenspaces of P are: Fix(P) = span{(1,1)} with
eigenvalue +1; Flip(P) = span{(1,−1)} with eigenvalue −1. Hence
ℝ² = Fix(P) ⊕ Flip(P).*

*Proof.* Direct calculation gives P(1,1) = (1,1) and
P(1,−1) = (−1,1) = −(1,−1). The two vectors are linearly independent, so
they form an eigenbasis of ℝ² for the involution P. ∎

**Corollary D.9.** *Every rail state (e₊, e₋) ∈ ℝ² can be written uniquely
as (e₊, e₋) = s(1,1) + d(1,−1) with s = (e₊+e₋)/2 and d = (e₊−e₋)/2. Under
P, the strength coordinate s is preserved and the direction coordinate d
changes sign.*

*Proof.* Expand (e₊, e₋) in the eigenbasis from Proposition D.8 and solve
for the coefficients. ∎

### D.7 OC specialization and role in the main theorem

Under the binary dual-rail specialization used in the OC interpretation:
UNKNOWN = (0,0), TRUE = (1,0), FALSE = (0,1), CONFLICT = (1,1). The
unresolved and conflicting states are diagonal fixed points, while the
resolved pair has equal strength and opposite direction. This is the OC
specialization of Corollary D.9.

Accordingly, Appendix D supports the main text in three local steps: Theorem
D.3 identifies the readable pair capacity required by executed involutory
negation; Lemma D.5 and Corollary D.6 recover the state-preserving branch
used by Theorem 4; Propositions D.7, D.8, and Corollary D.9 provide the
diagonal/fixed-line and fixed/flip geometry used by Proposition 4.1. This is
the full support role of the appendix in the present paper.

## Appendix E — Artifact-to-Theory and Formalization Mapping

### E.1 Mapping table

This edition ships the completed Lean 4 companion; the mapping below reflects
the actual artifact.

| Theorem-layer object | Lean witness | What is machine-checked | Remaining paper-level part |
|---|---|---|---|
| Theorem 1 obstruction profile | `WcyOcLean.Ternary`, `WcyOcLean.Theory` (+ audit replay §A) | generator preservation, clone-closure Lemma A.4 (`t0_is_clone`), `F_subset_T0`, T₀ = Pol({0}); the escape witnesses A.6–A.9 and θ-survival A.10 are exhaustively replayed | the broader manuscript framing about obstruction scope |
| Theorem 2 typed IG | `WcyOcLean.InformationGate` | Definitions B.1–B.2 as structures; Lemmas B.3–B.4; **Theorem 2 parts (1)(2)(3) at full term level** (inductive mixed term language; arbitrary F ⊆ T₀; WCY-OC core qualifies via `F_subset_T0`) | the appendix-level quotient hierarchy B.5–B.15 (replayed at artifact level: fiber classes, saturation R₀ = D) |
| Theorem 3 event bound | `WcyOcLean.Energy` | Lemma C.2 (`event_count_bound`, exact in common units), budget-failure contrapositive, **Lemma C.3 / Proposition C.6 canonical lexicographic package** (linearized measure; constructive no-infinite-run) | the general well-founded-W form of C.3 beyond the canonical instantiation |
| Theorem 4 state-preserving negation | `WcyOcLean.Swap` (Realization, `graph_realization`, `readout_injective`) | Definition D.4; Lemma D.5; Corollary D.6 shape | Theorem D.3's execution-level premise (Definition D.2 is semi-formal by design) |
| Proposition 4.1 swap geometry | `WcyOcLean.Swap`, `WcyOcLean.OcSpecialization` | fixed/flip decomposition, unique decomposition, diagonal fixed-point test, OC four-state specialization — in exact doubled-integer coordinates (halving is a scale bijection consumed by no proof) | the ℝ²-phrasing (linear algebra over ℝ; content identical) |
| — (beyond the paper) | `WcyOcLean.Coatom` | T₀ is a maximal clone (coatom) on D, self-contained kernel proof | not claimed by this paper |

### E.2 Verification discipline

The Lean companion is core-only (no mathlib), with no `sorry`, no `axiom`
declarations, and no `native_decide`; the shipped `axcheck.log` records the
per-theorem `#print axioms` output of a clean build (every theorem at most
`[propext, Quot.sound]`; several finite facts axiom-free). The audit replay
(`verification/wcy1_audit_replay_v1.py`, frozen output alongside)
exhaustively re-checks the finite claims listed in Section 7. The
paper-level ternary negation of Section 2 is NOT₃(0) = 0, NOT₃(1) = 2,
NOT₃(2) = 1, and it is this map that all witnesses and Lean statements use.

### E.3 What remains paper-level

The quotient hierarchy of Appendix B.9–B.15 and the general well-founded form
of Lemma C.3 are stated and proved in the manuscript with standard
techniques; they are replayed at artifact level but not yet term-level
mechanized. Theorem D.3 rests on the semi-formal execution Definition D.2 by
design. Nothing else in the theorem layer is unmechanized.

## References

1. Nuel D. Belnap. *A useful four-valued logic.* In Modern Uses of
   Multiple-Valued Logic, pages 8–37. Springer, 1977.
   doi: 10.1007/978-94-010-1161-7_2.
2. Charles H. Bennett. *Logical reversibility of computation.* IBM Journal
   of Research and Development, 17(6):525–532, 1973.
   doi: 10.1147/rd.176.0525.
3. Rolf Landauer. *Irreversibility and heat generation in the computing
   process.* IBM Journal of Research and Development, 5(3):183–191, 1961.
   doi: 10.1147/rd.53.0183.
4. Dietlinde Lau. *Function Algebras on Finite Sets.* Springer, 2006.
   doi: 10.1007/3-540-36023-9.
5. Emil L. Post. *The Two-Valued Iterative Systems of Mathematical Logic.*
   Princeton University Press, 1942. doi: 10.1515/9781400882366.
6. Ivo G. Rosenberg. *Complete sets of operations for finite algebras.*
   Mathematische Nachrichten, 44(1–6):253–258, 1970.
   doi: 10.1002/mana.19700440120.
7. Claude E. Shannon. *A mathematical theory of communication.* Bell System
   Technical Journal, 27(3–4):379–423, 623–656, 1948.
   doi: 10.1002/j.1538-7305.1948.tb01338.x.
8. Hans van Ditmarsch, Wiebe van der Hoek, and Barteld Kooi. *Dynamic
   Epistemic Logic.* Springer, 2008. doi: 10.1007/978-1-4020-5839-4.

**Companion releases.** W. C. Yang, *The Price of NOT on D4* (Paper II; the
quantitative sequel on the resolved block — released alongside this paper:
https://github.com/ycmath/price-of-not-on-d4, DOI: 10.5281/zenodo.21800033);
W. C. Yang, *The cohomological price of NOT*, Zenodo,
DOI: 10.5281/zenodo.21775055 (the cohomological companion note).

---

## Authorship & provenance

Won Chul Yang, independent researcher. **This paper is the author's own
research**: the mathematical content — the definitions, theorems, and
proofs of the manuscript — is the author's original work. AI assistance
(Anthropic Claude family) was used **only for the machine-verification
layer**: the Lean 4 companion (including its completion in this edition)
and the machine audit/replay of the author's proofs, with the Lean 4 kernel
as the acceptance gate for that layer; the audit found no mathematical
error in any layer. This division of labor differs from the author's two
earlier AI-collaborative releases (cohomological-price-of-not and
inversion-wilf-spi), which were produced in an AI research loop and are
labeled accordingly. No claim of academic priority is made beyond full
disclosure of how the work was produced. Corrections are invited.

Licenses: Apache-2.0 (Lean artifacts and verification scripts),
CC BY 4.0 (text).
