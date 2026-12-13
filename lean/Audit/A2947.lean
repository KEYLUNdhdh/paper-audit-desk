import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace Audit.A2947

/-!
Formalisation of arXiv:1102.4226v2:
Petter Branden and Anders Claesson,
Mesh patterns and the expansion of permutation statistics as sums of permutation patterns.
-/

/-! ## Core definitions: mesh patterns, classical patterns, and incidence algebra -/

/-- Box coordinate of an element x relative to a k-subset S of Fin n. -/
def boxCoord {n k : ℕ} (S : Finset (Fin n)) (hcard : S.card = k) (x : Fin n) : Fin (k + 1) :=
  ⟨(S.filter (· < x)).card, by
    have hle : (S.filter (· < x)).card ≤ S.card := Finset.card_filter_le S (· < x)
    omega⟩

/-- Predicate stating that S : Finset (Fin n) is an occurrence of the mesh pattern (π, R) in τ. -/
def isMeshOcc {k n : ℕ} (π : Equiv.Perm (Fin k))
    (R : Finset (Fin (k + 1) × Fin (k + 1))) (τ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) : Prop :=
  ∃ hcard : S.card = k,
    let α : Fin k ↪o Fin n := S.orderEmbOfFin hcard
    (∀ i j : Fin k, τ (α i) < τ (α j) ↔ π i < π j) ∧
    (∀ x : Fin n, x ∉ S →
      (boxCoord S hcard x,
        boxCoord (S.image τ) (by rw [Finset.card_image_of_injective S τ.injective, hcard]) (τ x)) ∉ R)

instance instDecidableIsMeshOcc {k n : ℕ} (π : Equiv.Perm (Fin k))
    (R : Finset (Fin (k + 1) × Fin (k + 1))) (τ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) : Decidable (isMeshOcc π R τ S) := by
  unfold isMeshOcc
  infer_instance

/-- The finset of occurrences of the mesh pattern (π, R) in τ. -/
def meshOccs (k : ℕ) (π : Equiv.Perm (Fin k))
    (R : Finset (Fin (k + 1) × Fin (k + 1))) (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    Finset (Finset (Fin n)) :=
  (Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (isMeshOcc π R τ)

/-- Number of occurrences p(τ) of the mesh pattern p = (π, R) in τ. -/
def meshCount (k : ℕ) (π : Equiv.Perm (Fin k))
    (R : Finset (Fin (k + 1) × Fin (k + 1))) (n : ℕ) (τ : Equiv.Perm (Fin n)) : ℕ :=
  (meshOccs k π R n τ).card

/-- Complementary mesh restriction set R^c = [0, k]^2 \ R. -/
def meshCompl (k : ℕ) (R : Finset (Fin (k + 1) × Fin (k + 1))) :
    Finset (Fin (k + 1) × Fin (k + 1)) :=
  Finset.univ \ R

/-- Number of classical occurrences of π in τ, i.e. mesh pattern (π, ∅). -/
def classicalCount (k : ℕ) (π : Equiv.Perm (Fin k)) (n : ℕ) (τ : Equiv.Perm (Fin n)) : ℕ :=
  meshCount k π ∅ n τ

/-- The set of all finite permutations ⋃_{n ≥ 0} S_n. -/
abbrev PermObj := Σ n : ℕ, Equiv.Perm (Fin n)

/-- Pattern containment order on PermObj: σ ≤ τ iff σ(τ) > 0. -/
def permLe (σ τ : PermObj) : Prop :=
  0 < classicalCount σ.1 σ.2 τ.1 τ.2

instance instDecidablePermLe (σ τ : PermObj) : Decidable (permLe σ τ) := by
  unfold permLe
  infer_instance

/-- Incidence algebra element P(π, τ) = π(τ). -/
def P_inc (σ τ : PermObj) : ℂ :=
  (classicalCount σ.1 σ.2 τ.1 τ.2 : ℂ)

/-- Proposed inverse P_inv(π, τ) = (-1)^{|τ| - |π|} P(π, τ). -/
noncomputable def P_inv (σ τ : PermObj) : ℂ :=
  (-1 : ℂ) ^ ((τ.1 : ℤ) - (σ.1 : ℤ)) * P_inc σ τ

/-- Convolution product in the incidence algebra I(PermObj). -/
noncomputable def incMul (F G : PermObj → PermObj → ℂ) (a c : PermObj) : ℂ :=
  ∑ m ∈ Finset.Icc a.1 c.1, ∑ σ : Equiv.Perm (Fin m),
    if permLe a ⟨m, σ⟩ ∧ permLe ⟨m, σ⟩ c then F a ⟨m, σ⟩ * G ⟨m, σ⟩ c else 0

/-- Identity element δ of the incidence algebra I(PermObj). -/
def incDelta (a c : PermObj) : ℂ :=
  if a = c then 1 else 0

/-! ## Quadrants and permutation statistics (Section 3) -/

/-- Quadrant Q_1(π; π(j)): positions to the right with larger value. -/
def Q1 {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => j < i ∧ π j < π i

/-- Quadrant Q_2(π; π(j)): positions to the left with larger value. -/
def Q2 {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => i < j ∧ π j < π i

/-- Quadrant Q_3(π; π(j)): positions to the left with smaller value. -/
def Q3 {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => i < j ∧ π i < π j

/-- Quadrant Q_4(π; π(j)): positions to the right with smaller value. -/
def Q4 {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => j < i ∧ π i < π j

/-- Number of left-to-right maxima lmax(π). -/
def lmax {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun j => Q2 π j = ∅).card

/-- Number of entries with excess |Q_4| - |Q_2| = k, denoted exc_k(π). -/
def excK (k : ℤ) {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun j => ((Q4 π j).card : ℤ) - ((Q2 π j).card : ℤ) = k).card

/-- Number of fixed points fix(π): entries with |Q_2| = |Q_4|. -/
def fixCount {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun j => (Q2 π j).card = (Q4 π j).card).card

/-- Number of excedance tops exc(π): entries with |Q_4| > |Q_2|. -/
def excCount {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun j => (Q2 π j).card < (Q4 π j).card).card

/-- Number of strong fixed points sfix(π): entries with Q_2 = Q_4 = ∅. -/
def sfix {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun j => Q2 π j = ∅ ∧ Q4 π j = ∅).card

/-- Positions of skew strong fixed points (those with Q_1 = Q_3 = ∅). -/
def SSFPos {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun j => Q1 π j = ∅ ∧ Q3 π j = ∅

/-- Number of skew strong fixed points ssfix(π). -/
def ssfix {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (SSFPos π).card

/-- Standard generalized binomial coefficient C(a, b) for a, b : ℤ (0 if b < 0). -/
noncomputable def zChoose (a b : ℤ) : ℂ :=
  if 0 ≤ b then
    (∏ i ∈ Finset.range b.toNat, ((a - (i : ℤ) : ℤ) : ℂ)) / (b.toNat.factorial : ℂ)
  else 0

/-! ## Andre permutations, alternating permutations, Euler numbers, and Simsun (Section 4) -/

/-- One-line word representation of π : Equiv.Perm (Fin n) with 1-based letters 1..n. -/
def permList {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun i : Fin n => (π i).val + 1

/-- Index k lies in the λ(w[i]) window: k < i and no entry in [k, i) is < w[i]. -/
def inLam (w : List ℕ) (i k : Fin w.length) : Prop :=
  k.val < i.val ∧ ∀ j : Fin w.length, k.val ≤ j.val → j.val < i.val → w[i] ≤ w[j]

/-- Index k lies in the ρ(w[i]) window: i < k and no entry in (i, k] is < w[i]. -/
def inRho (w : List ℕ) (i k : Fin w.length) : Prop :=
  i.val < k.val ∧ ∀ j : Fin w.length, i.val < j.val → j.val ≤ k.val → w[i] ≤ w[j]

/-- Andre permutation of the first kind on a list of distinct natural numbers:
    for every position i, max λ(w[i]) ≤ max ρ(w[i]) with max ∅ = -∞. -/
def isAndreList (w : List ℕ) : Prop :=
  ∀ i : Fin w.length, ∀ k1 : Fin w.length, inLam w i k1 →
    ∃ k2 : Fin w.length, inRho w i k2 ∧ w[k1] ≤ w[k2]

/-- Andre permutation of the first kind for π ∈ S_n. -/
def isAndrePerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  isAndreList (permList π)

/-- Standard small patterns 12, 21, 321, 132, 231. -/
def pat12 : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
def pat21 : Equiv.Perm (Fin 2) := Equiv.swap 0 1
def pat321 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
def pat132 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
def pat231 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- Mesh restriction sets for Andre, the last-letter pattern, comp, and SimSun. -/
def andreR : Finset (Fin 4 × Fin 4) := {(1, 0), (1, 3), (2, 0), (2, 3)}
def lastPatR : Finset (Fin 3 × Fin 3) := {(2, 0), (2, 1), (2, 2)}
def simsunR : Finset (Fin 4 × Fin 4) := {(1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)}
def compR1 : Finset (Fin 2 × Fin 2) := {(0, 0), (0, 1), (1, 0), (1, 1)}
def compR2 : Finset (Fin 3 × Fin 3) := {(0, 1), (0, 2), (1, 1), (1, 2), (2, 0)}

/-- Alternating (down-up) permutation: π(1) > π(2) < π(3) > π(4) < ... . -/
def isAlternating {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, ∀ hi : i.val + 1 < n,
    if Even i.val then π ⟨i.val + 1, hi⟩ < π i else π i < π ⟨i.val + 1, hi⟩

instance instDecidableIsAlternating {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Decidable (isAlternating π) := by
  unfold isAlternating
  infer_instance

/-- Euler number E_n: number of alternating permutations in S_n. -/
def eulerNum (n : ℕ) : ℕ :=
  (Finset.univ.filter fun π : Equiv.Perm (Fin n) => isAlternating π).card

/-! ## Section 5 definitions: S_n(M, I), ci, ca, A^-, S_1, S_2, T_1, T_2, F_n, mix' -/

/-- Position i is a right-to-left maximum of π. -/
def isRLMaxPos {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  ∀ j : Fin n, i < j → π j < π i

instance instDecidableIsRLMaxPos {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    Decidable (isRLMaxPos π i) := by
  unfold isRLMaxPos
  infer_instance

/-- Set of positions of right-to-left maxima of π. -/
def rlmPos {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (isRLMaxPos π)

/-- Set of values of right-to-left maxima of π. -/
def rlmVal {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (rlmPos π).image π

/-- Membership in S_n(M, I): right-to-left maxima at positions I with values M. -/
def inSnMI {n : ℕ} (M I : Finset (Fin n)) (π : Equiv.Perm (Fin n)) : Prop :=
  rlmVal π = M ∧ rlmPos π = I

/-- Pair (y, x) belongs to I^+(π): an inversion (y, x) participating in some 213. -/
def isInIPlus {n : ℕ} (π : Equiv.Perm (Fin n)) (y x : Fin n) : Prop :=
  x < y ∧ π.symm y < π.symm x ∧ ∃ z : Fin n, π.symm x < π.symm z ∧ y < z

instance instDecidableIsInIPlus {n : ℕ} (π : Equiv.Perm (Fin n)) (y x : Fin n) :
    Decidable (isInIPlus π y x) := by
  unfold isInIPlus
  infer_instance

/-- Pair (x, y) belongs to A^+(π): a non-inversion (x, y) participating in some 123. -/
def isInAPlus {n : ℕ} (π : Equiv.Perm (Fin n)) (x y : Fin n) : Prop :=
  x < y ∧ π.symm x < π.symm y ∧ ∃ z : Fin n, π.symm y < π.symm z ∧ y < z

instance instDecidableIsInAPlus {n : ℕ} (π : Equiv.Perm (Fin n)) (x y : Fin n) :
    Decidable (isInAPlus π x y) := by
  unfold isInAPlus
  infer_instance

/-- ci(π)(y) = |I^+_y|. -/
def ciVal {n : ℕ} (π : Equiv.Perm (Fin n)) (y : Fin n) : ℕ :=
  (Finset.univ.filter fun x => isInIPlus π y x).card

/-- ca(π)(y) = |A^+_y|. -/
def caVal {n : ℕ} (π : Equiv.Perm (Fin n)) (y : Fin n) : ℕ :=
  (Finset.univ.filter fun x => isInAPlus π x y).card

/-- |A^-(π)|: number of non-inversions not participating in any 123 (mesh pattern (12, {(2, 2)})). -/
def AMinusCount {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  meshCount 2 pat12 {(2, 2)} n π

/-- The four statistics S_1, S_2, T_1, T_2 of Section 5. -/
def S1 {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  meshCount 2 pat12 {(1, 2)} n π

def S2 {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  meshCount 2 pat21 {(1, 2)} n π

def T1 {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  meshCount 3 pat132 {(1, 3), (2, 3)} n π

def T2 {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  meshCount 3 pat231 {(1, 3), (2, 3)} n π

/-- The statistic mix' = S_1 + T_2. -/
def mixPrime {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  S1 π + T2 π

/-- The inversion statistic inv = (21, ∅). -/
def invCount {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  classicalCount 2 pat21 n π

/-- The (q_1, q_2)-analogue [n] = ∑_{j=0}^{n-1} q_1^{n-1-j} q_2^j. -/
def qNum (q1 q2 : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range n, q1 ^ (n - 1 - j) * q2 ^ j

/-- The (q_1, q_2)-factorial [n]! = [1][2]...[n]. -/
def qFac (q1 q2 : ℂ) (n : ℕ) : ℂ :=
  ∏ i ∈ Finset.range n, qNum q1 q2 (i + 1)

/-- The (q_1, q_2)-binomial coefficient [n]! / ([k]! [n - k]!). -/
noncomputable def qBinom (q1 q2 : ℂ) (n k : ℕ) : ℂ :=
  qFac q1 q2 n / (qFac q1 q2 k * qFac q1 q2 (n - k))

/-- Joint distribution polynomial F_n(p_1, p_2, q_1, q_2). -/
def Fn (p1 p2 q1 q2 : ℂ) (n : ℕ) : ℂ :=
  ∑ π : Equiv.Perm (Fin n), p1 ^ (S1 π) * p2 ^ (S2 π) * q1 ^ (T1 π) * q2 ^ (T2 π)

/-- Scaling a formal power series: f(a x). -/
noncomputable def scalePS (a : ℂ) (f : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => a ^ n * PowerSeries.coeff n f

/-- (q_1, q_2)-exponential generating function F(x) = ∑_{n ≥ 0} F_n x^n / [n]!. -/
noncomputable def egfF (p1 p2 q1 q2 : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => Fn p1 p2 q1 q2 n / qFac q1 q2 n

/-- (q_1, q_2)-derivative (f(q_1 x) - f(q_2 x)) / (q_1 x - q_2 x) of a formal power series. -/
noncomputable def qDeriv (q1 q2 : ℂ) (f : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n =>
    (PowerSeries.coeff (n + 1) (scalePS q1 f - scalePS q2 f)) / (q1 - q2)

/-! ## Definitions for leads 13 and 14 (comp and simsun) -/

/-- Number of direct-sum components comp(τ) of a permutation τ ∈ S_n. -/
def compCount {n : ℕ} (τ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.Icc 1 n).filter fun m => ∀ i : Fin n, i.val < m → (τ i).val < m).card

/-- A word w has a double descent if there is i with w[i] > w[i+1] > w[i+2]. -/
def hasDoubleDescent (w : List ℕ) : Prop :=
  ∃ i : ℕ, ∃ h : i + 2 < w.length, w[i + 1] < w[i] ∧ w[i + 2] < w[i + 1]

/-- Word obtained by removing the i largest letters from a permutation of 1..n. -/
def removeTop (n i : ℕ) (w : List ℕ) : List ℕ :=
  w.filter fun x => x ≤ n - i

/-! ## All 14 Formalised Claims -/

/-- Theorem 1 (Reciprocity): p = ∑_σ (-1)^{|σ| - |π|} p⋆(σ) σ. -/
def claim_1 : Prop :=
  ∀ (k : ℕ) (π : Equiv.Perm (Fin k)) (R : Finset (Fin (k + 1) × Fin (k + 1)))
    (n : ℕ) (τ : Equiv.Perm (Fin n)),
    (meshCount k π R n τ : ℂ) =
      ∑ m ∈ Finset.range (n + 1), ∑ σ : Equiv.Perm (Fin m),
        (-1 : ℂ) ^ ((m : ℤ) - (k : ℤ)) *
          (meshCount k π (meshCompl k R) m σ : ℂ) *
          (classicalCount m σ n τ : ℂ)

/-- Corollary 2 (Inverse Theorem): inverse of P in I(PermObj) and Mobius inversion equivalence. -/
def claim_2 : Prop :=
  (∀ a c : PermObj, permLe a c →
    incMul P_inc P_inv a c = incDelta a c ∧ incMul P_inv P_inc a c = incDelta a c) ∧
  (∀ f g : PermObj → ℂ,
    (∀ π : PermObj, f π =
      ∑ m ∈ Finset.range (π.1 + 1), ∑ σ : Equiv.Perm (Fin m),
        if permLe ⟨m, σ⟩ π then g ⟨m, σ⟩ * P_inc ⟨m, σ⟩ π else 0) ↔
    (∀ π : PermObj, g π =
      ∑ m ∈ Finset.range (π.1 + 1), ∑ σ : Equiv.Perm (Fin m),
        if permLe ⟨m, σ⟩ π then f ⟨m, σ⟩ * (-1 : ℂ) ^ ((π.1 : ℤ) - (m : ℤ)) * P_inc ⟨m, σ⟩ π else 0))

/-- Proposition 3: expansion of lmax as a sum of classical patterns. -/
def claim_3 : Prop :=
  ∀ (n : ℕ) (τ : Equiv.Perm (Fin n)),
    (lmax τ : ℂ) =
      ∑ m ∈ Finset.Icc 1 n, ∑ π : Equiv.Perm (Fin m),
        if h : 0 < m then
          if (π ⟨m - 1, by omega⟩).val = 0 then
            (-1 : ℂ) ^ (m - 1) * (classicalCount m π n τ : ℂ)
          else 0
        else 0

/-- Proposition 4: expansions of exc_k, fix, and exc as sums of classical patterns. -/
def claim_4 : Prop :=
  (∀ (k : ℤ) (n : ℕ) (τ : Equiv.Perm (Fin n)),
    (excK k τ : ℂ) =
      ∑ m ∈ Finset.range (n + 1), ∑ π : Equiv.Perm (Fin m),
        ((-1 : ℂ) ^ ((m : ℤ) - k - 1) *
          ∑ j ∈ SSFPos π, zChoose ((m : ℤ) - 1) (((π j).val + 1 : ℤ) - k - 1)) *
          (classicalCount m π n τ : ℂ)) ∧
  (∀ (n : ℕ) (τ : Equiv.Perm (Fin n)),
    (fixCount τ : ℂ) =
      ∑ m ∈ Finset.range (n + 1), ∑ π : Equiv.Perm (Fin m),
        ((-1 : ℂ) ^ ((m : ℤ) - 1) *
          ∑ j ∈ SSFPos π, zChoose ((m : ℤ) - 1) (((π j).val + 1 : ℤ) - 1)) *
          (classicalCount m π n τ : ℂ)) ∧
  (∀ (n : ℕ) (τ : Equiv.Perm (Fin n)),
    (excCount τ : ℂ) =
      ∑ m ∈ Finset.range (n + 1), ∑ π : Equiv.Perm (Fin m),
        ((-1 : ℂ) ^ ((m : ℤ) - 2) *
          ∑ j ∈ SSFPos π, zChoose ((m : ℤ) - 2) (((π j).val + 1 : ℤ) - 2)) *
          (classicalCount m π n τ : ℂ))

/-- Proposition 5: expansion of sfix as a sum of classical patterns. -/
def claim_5 : Prop :=
  ∀ (n : ℕ) (τ : Equiv.Perm (Fin n)),
    (sfix τ : ℂ) =
      ∑ m ∈ Finset.range (n + 1), ∑ π : Equiv.Perm (Fin m),
        (-1 : ℂ) ^ ((m : ℤ) - 1) * (ssfix π : ℂ) * (classicalCount m π n τ : ℂ)

/-- Lemma 6 (label decom): recursive decomposition π = L 1 R of Andre permutations with π(n) = n. -/
def claim_6 : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)),
    (π ⟨n - 1, by omega⟩).val = n - 1 →
    let pos1 := (π.symm ⟨0, by omega⟩).val
    isAndrePerm π ↔
      isAndreList ((permList π).take pos1) ∧ isAndreList ((permList π).drop (pos1 + 1))

/-- Theorem 7: Andre permutations of the first kind are those avoiding Andre and the last-letter pattern. -/
def claim_7 : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)),
    isAndrePerm π ↔
      meshCount 3 pat321 andreR n π = 0 ∧ meshCount 2 pat21 lastPatR n π = 0

/-- Corollary 8: |S_n(Andre)| = E_{n+1}. -/
def claim_8 : Prop :=
  ∀ n : ℕ,
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
      meshCount 3 pat321 andreR n π = 0).card = eulerNum (n + 1)

/-- Lemma 9 (label code): ci and ca uniquely determine π ∈ S_n(M, I). -/
def claim_9 : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) (M I : Finset (Fin n)),
    M.card = I.card →
    ⟨n - 1, by omega⟩ ∈ M →
    ⟨n - 1, by omega⟩ ∈ I →
    ∀ (π σ : Equiv.Perm (Fin n)),
      inSnMI M I π → inSnMI M I σ →
      ((∀ y : Fin n, y ∉ M → ciVal π y = ciVal σ y) ↔ π = σ) ∧
      ((∀ y : Fin n, y ∉ M → caVal π y = caVal σ y) ↔ π = σ)

/-- Theorem 10 (label MI): existence of an involution ψ on S_n(M, I) swapping (ca, ci) and fixing |A^-|. -/
def claim_10 : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) (M I : Finset (Fin n)),
    M.card = I.card →
    ⟨n - 1, by omega⟩ ∈ M →
    ⟨n - 1, by omega⟩ ∈ I →
    ∃ ψ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n),
      (∀ π, inSnMI M I π → inSnMI M I (ψ π)) ∧
      (∀ π, inSnMI M I π → ψ (ψ π) = π) ∧
      (∀ π, inSnMI M I π → ∀ y : Fin n, y ∉ M →
        caVal π y = ciVal (ψ π) y ∧ ciVal π y = caVal (ψ π) y) ∧
      (∀ π, inSnMI M I π → AMinusCount (ψ π) = AMinusCount π)

/-- Theorem 11 (label F_n): recursion for F_{n+1} and (q_1, q_2)-derivative equation for F(x). -/
def claim_11 : Prop :=
  ∀ (p1 p2 q1 q2 : ℂ),
    q1 ≠ q2 →
    (∀ m : ℕ, 1 ≤ m → qNum q1 q2 m ≠ 0) →
    (∀ n : ℕ, Fn p1 p2 q1 q2 (n + 1) =
      ∑ k ∈ Finset.range (n + 1),
        qBinom q1 q2 n k * p1 ^ k * p2 ^ (n - k) * Fn p1 p2 q1 q2 k * Fn p1 p2 q1 q2 (n - k)) ∧
    qDeriv q1 q2 (egfF p1 p2 q1 q2) =
      scalePS p1 (egfF p1 p2 q1 q2) * scalePS p2 (egfF p1 p2 q1 q2)

/-- Corollary 12: mix' is Mahonian (equidistributed with inv on S_n for all n). -/
def claim_12 : Prop :=
  ∀ (n k : ℕ),
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => mixPrime π = k).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => invCount π = k).card

/-- Section 1.1 Mesh pattern formula for comp (lines 261-263). -/
def claim_13 : Prop :=
  ∀ (n : ℕ) (τ : Equiv.Perm (Fin n)),
    compCount τ =
      meshCount 1 (Equiv.refl (Fin 1)) compR1 n τ +
      meshCount 2 pat12 compR2 n τ

/-- Simsun definition range (Section 4): printed range 1 ≤ i ≤ n equivalence with avoiding SimSun. -/
def claim_14 : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)),
    (∀ i : ℕ, 1 ≤ i → i ≤ n → ¬ hasDoubleDescent (removeTop n i (permList π))) ↔
      meshCount 3 pat321 simsunR n π = 0


/-! ## Refutations of Leads 13 and 14 -/

theorem refute_claim_13 : ¬ claim_13 := by
  intro h
  have h2 := h 2 pat21
  have hcomp : compCount pat21 = 1 := by decide
  have hc1 : meshCount 1 (Equiv.refl (Fin 1)) compR1 2 pat21 = 0 := by
    dsimp [meshCount, meshOccs]
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    rcases hS.2 with ⟨hcard, _, hbox⟩
    have hex : ∃ x : Fin 2, x ∉ S := by
      by_contra hall
      push_neg at hall
      have hSu : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      have : S.card = 2 := by rw [hSu]; simp
      omega
    rcases hex with ⟨x, hx⟩
    have hmem : (boxCoord S hcard x,
        boxCoord (S.image pat21) (by rw [Finset.card_image_of_injective S pat21.injective, hcard]) (pat21 x)) ∈ compR1 := by
      generalize boxCoord S hcard x = a
      generalize boxCoord (S.image pat21) (by rw [Finset.card_image_of_injective S pat21.injective, hcard]) (pat21 x) = b
      fin_cases a <;> fin_cases b <;> decide
    exact hbox x hx hmem
  have hc2 : meshCount 2 pat12 compR2 2 pat21 = 0 := by
    dsimp [meshCount, meshOccs]
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    rcases hS.2 with ⟨hcard, hord, _⟩
    have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by simp [hcard])
    have h01 := (hord 0 1).mpr (by decide : pat12 0 < pat12 1)
    have hlt : S.orderEmbOfFin hcard 0 < S.orderEmbOfFin hcard 1 :=
      (S.orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 2) < 1)
    have ha0 : S.orderEmbOfFin hcard 0 = 0 := by
      have hle : (S.orderEmbOfFin hcard 0).val < (S.orderEmbOfFin hcard 1).val := hlt
      have h1 : (S.orderEmbOfFin hcard 1).val < 2 := (S.orderEmbOfFin hcard 1).isLt
      exact Fin.ext (by omega)
    have ha1 : S.orderEmbOfFin hcard 1 = 1 := by
      have hle : (S.orderEmbOfFin hcard 0).val < (S.orderEmbOfFin hcard 1).val := hlt
      have h1 : (S.orderEmbOfFin hcard 1).val < 2 := (S.orderEmbOfFin hcard 1).isLt
      exact Fin.ext (by omega)
    rw [ha0, ha1] at h01
    exact absurd h01 (by decide)
  rw [hcomp, hc1, hc2] at h2
  omega

theorem refute_claim_14 : ¬ claim_14 := by
  intro h
  have h3 := (h 3 pat321).mp
  have hlhs : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ¬ hasDoubleDescent (removeTop 3 i (permList pat321)) := by
    intro i hi1 hi3
    have hlen : (removeTop 3 i (permList pat321)).length ≤ 2 := by
      have hcases : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hcases with rfl | rfl | rfl <;> decide
    rintro ⟨idx, hlt, _, _⟩
    omega
  have hzero : meshCount 3 pat321 simsunR 3 pat321 = 0 := h3 hlhs
  have hmem : (Finset.univ : Finset (Fin 3)) ∈ meshOccs 3 pat321 simsunR 3 pat321 := by
    dsimp [meshOccs]
    have hcard : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, hcard⟩, hcard, ?_, fun x hx => absurd (Finset.mem_univ x) hx⟩
    have hid : ∀ i : Fin 3, (Finset.univ : Finset (Fin 3)).orderEmbOfFin hcard i = i := by
      have hlt01 : (Finset.univ.orderEmbOfFin hcard 0).val < (Finset.univ.orderEmbOfFin hcard 1).val :=
        (Finset.univ.orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 3) < 1)
      have hlt12 : (Finset.univ.orderEmbOfFin hcard 1).val < (Finset.univ.orderEmbOfFin hcard 2).val :=
        (Finset.univ.orderEmbOfFin hcard).strictMono (by decide : (1 : Fin 3) < 2)
      have hlt2 : (Finset.univ.orderEmbOfFin hcard 2).val < 3 := (Finset.univ.orderEmbOfFin hcard 2).isLt
      have h0 : (Finset.univ : Finset (Fin 3)).orderEmbOfFin hcard 0 = 0 := Fin.ext (by omega)
      have h1 : (Finset.univ : Finset (Fin 3)).orderEmbOfFin hcard 1 = 1 := Fin.ext (by omega)
      have h2 : (Finset.univ : Finset (Fin 3)).orderEmbOfFin hcard 2 = 2 := Fin.ext (by omega)
      intro i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    intro i j
    rw [hid i, hid j]
  have hpos : 0 < meshCount 3 pat321 simsunR 3 pat321 := Finset.card_pos.mpr ⟨Finset.univ, hmem⟩
  omega

/-! ## Core lemmas for standardization and mesh pattern occurrences -/

theorem sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (X : Finset α) :
    (∑ W ∈ X.powerset, (-1 : ℂ) ^ W.card) = if X = ∅ then 1 else 0 := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have himg : ∑ W ∈ s.powerset.image (insert a), (-1 : ℂ) ^ W.card =
          - ∑ W ∈ s.powerset, (-1 : ℂ) ^ W.card := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun W hW => ?_
          rw [Finset.mem_powerset] at hW
          have haW : a ∉ W := fun h => ha (hW h)
          rw [Finset.card_insert_of_notMem haW, pow_succ']
          ring
        · intro W₁ hW₁ W₂ hW₂ heq
          rw [Finset.mem_coe, Finset.mem_powerset] at hW₁ hW₂
          have ha1 : a ∉ W₁ := fun h => ha (hW₁ h)
          have ha2 : a ∉ W₂ := fun h => ha (hW₂ h)
          have := congrArg (fun t => t.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [himg, add_neg_cancel, if_neg (Finset.insert_ne_empty a s)]
    · rw [Finset.disjoint_left]
      intro W hWs hWi
      rw [Finset.mem_powerset] at hWs
      rw [Finset.mem_image] at hWi
      rcases hWi with ⟨U, _, rfl⟩
      exact ha (hWs (Finset.mem_insert_self a U))

theorem card_filter_lt_fin {k : ℕ} (j : Fin k) :
    (Finset.univ.filter fun i : Fin k => i < j).card = j.val := by
  have hbij : (Finset.univ.filter fun i : Fin k => i < j).card = (Finset.range j.val).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro m hm
      rw [Finset.mem_range] at hm
      refine ⟨⟨m, lt_trans hm j.isLt⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hm
  rw [hbij, Finset.card_range]

theorem card_filter_lt_lt_card {n : ℕ} (T : Finset (Fin n)) (x : Fin n) (hx : x ∈ T) :
    (T.filter (· < x)).card < T.card := by
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ T, ?_⟩
  intro h
  have : x ∈ T.filter (· < x) := by rw [h]; exact hx
  rw [Finset.mem_filter] at this
  exact lt_irrefl x this.2

theorem card_filter_lt_strictMono {n : ℕ} (T : Finset (Fin n)) {x y : Fin n}
    (hx : x ∈ T) (_hy : y ∈ T) (hxy : x < y) :
    (T.filter (· < x)).card < (T.filter (· < y)).card := by
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun z hz => ?_, fun h => ?_⟩
  · rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, lt_trans hz.2 hxy⟩
  · have : x ∈ T.filter (· < y) := Finset.mem_filter.mpr ⟨hx, hxy⟩
    rw [← h, Finset.mem_filter] at this
    exact lt_irrefl x this.2

theorem card_filter_lt_iff_lt {n : ℕ} (T : Finset (Fin n)) {x y : Fin n}
    (hx : x ∈ T) (hy : y ∈ T) :
    (T.filter (· < x)).card < (T.filter (· < y)).card ↔ x < y := by
  constructor
  · intro h
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact hlt
    · exact absurd h (lt_irrefl _)
    · exact absurd (lt_trans h (card_filter_lt_strictMono T hy hx hgt)) (lt_irrefl _)
  · exact card_filter_lt_strictMono T hx hy

/-- Rank-based standardization function of τ restricted to a k-subset S. -/
def stdPermFun {n k : ℕ} (τ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (hcard : S.card = k)
    (i : Fin k) : Fin k :=
  ⟨((S.image τ).filter (· < τ (S.orderEmbOfFin hcard i))).card, by
    have hmem : τ (S.orderEmbOfFin hcard i) ∈ S.image τ :=
      Finset.mem_image_of_mem τ (Finset.orderEmbOfFin_mem S hcard i)
    have hlt := card_filter_lt_lt_card (S.image τ) _ hmem
    rwa [Finset.card_image_of_injective S τ.injective, hcard] at hlt⟩

theorem stdPermFun_lt_iff {n k : ℕ} (τ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (hcard : S.card = k) (i j : Fin k) :
    stdPermFun τ S hcard i < stdPermFun τ S hcard j ↔
      τ (S.orderEmbOfFin hcard i) < τ (S.orderEmbOfFin hcard j) := by
  have hi : τ (S.orderEmbOfFin hcard i) ∈ S.image τ :=
    Finset.mem_image_of_mem τ (Finset.orderEmbOfFin_mem S hcard i)
  have hj : τ (S.orderEmbOfFin hcard j) ∈ S.image τ :=
    Finset.mem_image_of_mem τ (Finset.orderEmbOfFin_mem S hcard j)
  exact card_filter_lt_iff_lt (S.image τ) hi hj

theorem stdPermFun_injective {n k : ℕ} (τ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (hcard : S.card = k) : Function.Injective (stdPermFun τ S hcard) := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hne : τ (S.orderEmbOfFin hcard i) ≠ τ (S.orderEmbOfFin hcard j) :=
      fun h => ne_of_lt hlt ((S.orderEmbOfFin hcard).injective (τ.injective h))
    rcases lt_or_gt_of_ne hne with h1 | h2
    · have := (stdPermFun_lt_iff τ S hcard i j).mpr h1
      rw [hij] at this; exact absurd this (lt_irrefl _)
    · have := (stdPermFun_lt_iff τ S hcard j i).mpr h2
      rw [hij] at this; exact absurd this (lt_irrefl _)
  · rfl
  · have hne : τ (S.orderEmbOfFin hcard i) ≠ τ (S.orderEmbOfFin hcard j) :=
      fun h => ne_of_gt hgt ((S.orderEmbOfFin hcard).injective (τ.injective h))
    rcases lt_or_gt_of_ne hne with h1 | h2
    · have := (stdPermFun_lt_iff τ S hcard i j).mpr h1
      rw [hij] at this; exact absurd this (lt_irrefl _)
    · have := (stdPermFun_lt_iff τ S hcard j i).mpr h2
      rw [hij] at this; exact absurd this (lt_irrefl _)

/-- Unique standardization permutation of τ restricted to a k-subset S. -/
noncomputable def stdPerm {n k : ℕ} (τ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (hcard : S.card = k) : Equiv.Perm (Fin k) :=
  Equiv.ofBijective (stdPermFun τ S hcard)
    (Finite.injective_iff_bijective.mp (stdPermFun_injective τ S hcard))

theorem stdPerm_lt_iff {n k : ℕ} (τ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (hcard : S.card = k) (i j : Fin k) :
    stdPerm τ S hcard i < stdPerm τ S hcard j ↔
      τ (S.orderEmbOfFin hcard i) < τ (S.orderEmbOfFin hcard j) :=
  stdPermFun_lt_iff τ S hcard i j

theorem orderEmbOfFin_surj {n k : ℕ} (S : Finset (Fin n)) (hcard : S.card = k)
    {x : Fin n} (hx : x ∈ S) : ∃ i : Fin k, S.orderEmbOfFin hcard i = x := by
  have hmem : x ∈ Set.range (S.orderEmbOfFin hcard) := by
    rw [Finset.range_orderEmbOfFin S hcard]
    exact hx
  exact hmem

theorem card_filter_lt_strictMono_emb {n k : ℕ} (S : Finset (Fin n)) (f : Fin k ↪o Fin n)
    (hf : ∀ x, x ∈ S ↔ ∃ i : Fin k, f i = x) (i : Fin k) :
    (S.filter (· < f i)).card = i.val := by
  rw [← card_filter_lt_fin i]
  symm
  refine Finset.card_bij (fun j _ => f j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨(hf (f j)).mpr ⟨j, rfl⟩, f.strictMono hj⟩
  · intro j₁ _ j₂ _ h
    exact f.injective h
  · intro x hx
    rw [Finset.mem_filter] at hx
    rcases (hf x).mp hx.1 with ⟨j, rfl⟩
    refine ⟨j, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact f.lt_iff_lt.mp hx.2

theorem strictMono_emb_eq_orderEmbOfFin {n k : ℕ} (S : Finset (Fin n)) (hcard : S.card = k)
    (f : Fin k ↪o Fin n) (hf : ∀ x, x ∈ S ↔ ∃ i : Fin k, f i = x) (i : Fin k) :
    f i = S.orderEmbOfFin hcard i := by
  have h1 := card_filter_lt_strictMono_emb S f hf i
  have h2 := card_filter_lt_strictMono_emb S (S.orderEmbOfFin hcard)
    (fun x => ⟨orderEmbOfFin_surj S hcard, fun ⟨j, hj⟩ => hj ▸ Finset.orderEmbOfFin_mem S hcard j⟩) i
  have hm1 : f i ∈ S := (hf (f i)).mpr ⟨i, rfl⟩
  have hm2 : S.orderEmbOfFin hcard i ∈ S := Finset.orderEmbOfFin_mem S hcard i
  rcases lt_trichotomy (f i) (S.orderEmbOfFin hcard i) with hlt | heq | hgt
  · have := card_filter_lt_strictMono S hm1 hm2 hlt; omega
  · exact heq
  · have := card_filter_lt_strictMono S hm2 hm1 hgt; omega

theorem stdPerm_eq_iff {n k : ℕ} (τ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (hcard : S.card = k) (π : Equiv.Perm (Fin k)) :
    (∀ i j : Fin k, τ (S.orderEmbOfFin hcard i) < τ (S.orderEmbOfFin hcard j) ↔ π i < π j) ↔
      stdPerm τ S hcard = π := by
  constructor
  · intro h
    ext i
    change ((S.image τ).filter (· < τ (S.orderEmbOfFin hcard i))).card = (π i).val
    rw [← card_filter_lt_fin (π i)]
    symm
    refine Finset.card_bij (fun j _ => τ (S.orderEmbOfFin hcard (π.symm j))) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine ⟨Finset.mem_image_of_mem τ (Finset.orderEmbOfFin_mem S hcard _), ?_⟩
      rw [h (π.symm j) i, Equiv.apply_symm_apply]
      exact hj
    · intro j₁ _ j₂ _ heq
      exact π.symm.injective ((S.orderEmbOfFin hcard).injective (τ.injective heq))
    · intro y hy
      rw [Finset.mem_filter, Finset.mem_image] at hy
      rcases hy.1 with ⟨x, hxS, rfl⟩
      rcases orderEmbOfFin_surj S hcard hxS with ⟨r, rfl⟩
      refine ⟨π r, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (h r i).mp hy.2
  · intro h i j
    rw [← h]
    exact (stdPerm_lt_iff τ S hcard i j).symm

theorem isMeshOcc_empty_iff {k n : ℕ} (π : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) (hcard : S.card = k) :
    isMeshOcc π ∅ τ S ↔ stdPerm τ S hcard = π := by
  unfold isMeshOcc
  constructor
  · rintro ⟨_, hord, _⟩
    exact (stdPerm_eq_iff τ S hcard π).mp hord
  · intro h
    exact ⟨hcard, (stdPerm_eq_iff τ S hcard π).mpr h, fun _ _ => Finset.notMem_empty _⟩

theorem isMeshOcc_iff_stdPerm {k n : ℕ} (π : Equiv.Perm (Fin k))
    (R : Finset (Fin (k + 1) × Fin (k + 1))) (τ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) (hcard : S.card = k) :
    isMeshOcc π R τ S ↔
      stdPerm τ S hcard = π ∧
      ∀ x : Fin n, x ∉ S →
        (boxCoord S hcard x,
          boxCoord (S.image τ) (by rw [Finset.card_image_of_injective S τ.injective, hcard]) (τ x)) ∉ R := by
  unfold isMeshOcc
  constructor
  · rintro ⟨_, hord, hbox⟩
    exact ⟨(stdPerm_eq_iff τ S hcard π).mp hord, hbox⟩
  · rintro ⟨hstd, hbox⟩
    exact ⟨hcard, (stdPerm_eq_iff τ S hcard π).mpr hstd, hbox⟩

/-- Sum of g(σ) * classicalCount m σ n τ over σ ∈ S_m equals sum of g(stdPerm τ S) over m-subsets S. -/
theorem sum_classicalCount_mul {m n : ℕ} (τ : Equiv.Perm (Fin n)) (g : Equiv.Perm (Fin m) → ℂ) :
    (∑ σ : Equiv.Perm (Fin m), g σ * (classicalCount m σ n τ : ℂ)) =
      ∑ S ∈ (Finset.powersetCard m (Finset.univ : Finset (Fin n))).attach,
        g (stdPerm τ S.1 (Finset.mem_powersetCard.mp S.2).2) := by
  have h1 : ∀ σ : Equiv.Perm (Fin m),
      g σ * (classicalCount m σ n τ : ℂ) =
        ∑ S ∈ (Finset.powersetCard m (Finset.univ : Finset (Fin n))).attach,
          if stdPerm τ S.1 (Finset.mem_powersetCard.mp S.2).2 = σ then g σ else 0 := by
    intro σ
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    dsimp [classicalCount, meshCount, meshOccs]
    norm_cast
    refine Finset.card_bij (fun S hS => ⟨S, (Finset.mem_filter.mp hS).1⟩) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter] at hS ⊢
      have hcard := (Finset.mem_powersetCard.mp hS.1).2
      exact ⟨Finset.mem_attach _ _, (isMeshOcc_empty_iff σ τ S hcard).mp hS.2⟩
    · intro S₁ _ S₂ _ h
      exact congrArg Subtype.val h
    · intro S hS
      rw [Finset.mem_filter] at hS
      have hcard := (Finset.mem_powersetCard.mp S.2).2
      refine ⟨S.1, Finset.mem_filter.mpr ⟨S.2, (isMeshOcc_empty_iff σ τ S.1 hcard).mpr hS.2⟩, rfl⟩
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp

/-- Nested standardization: pulling back S₁ ⊆ S₂ along S₂.orderEmbOfFin preserves stdPerm and boxCoords. -/
theorem nested_stdPerm_and_box {k m n : ℕ} (τ : Equiv.Perm (Fin n))
    (S₁ S₂ : Finset (Fin n)) (hsub : S₁ ⊆ S₂) (hS₁ : S₁.card = k) (hS₂ : S₂.card = m) :
    let α₂ := S₂.orderEmbOfFin hS₂
    let σ := stdPerm τ S₂ hS₂
    let U := Finset.univ.filter fun u : Fin m => α₂ u ∈ S₁
    ∃ hU : U.card = k,
      stdPerm σ U hU = stdPerm τ S₁ hS₁ ∧
      ∀ u : Fin m, u ∉ U →
        boxCoord U hU u = boxCoord S₁ hS₁ (α₂ u) ∧
        boxCoord (U.image σ) (by rw [Finset.card_image_of_injective U σ.injective, hU]) (σ u) =
          boxCoord (S₁.image τ) (by rw [Finset.card_image_of_injective S₁ τ.injective, hS₁]) (τ (α₂ u)) := by
  intro α₂ σ U
  have hU_img : U.image α₂ = S₁ := by
    ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (Finset.mem_filter.mp hu).2
    · intro hx
      rcases orderEmbOfFin_surj S₂ hS₂ (hsub hx) with ⟨u, rfl⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hx⟩, rfl⟩
  have hU : U.card = k := by
    rw [← Finset.card_image_of_injective U α₂.injective, hU_img, hS₁]
  refine ⟨hU, ?_, ?_⟩
  · have hcomp : ∀ i : Fin k, α₂ (U.orderEmbOfFin hU i) = S₁.orderEmbOfFin hS₁ i := by
      let f : Fin k ↪o Fin n := (U.orderEmbOfFin hU).trans α₂
      have hf : ∀ x, x ∈ S₁ ↔ ∃ i : Fin k, f i = x := by
        intro x
        rw [← hU_img, Finset.mem_image]
        constructor
        · rintro ⟨u, hu, rfl⟩
          rcases orderEmbOfFin_surj U hU hu with ⟨i, rfl⟩
          exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩
          exact ⟨U.orderEmbOfFin hU i, Finset.orderEmbOfFin_mem U hU i, rfl⟩
      exact strictMono_emb_eq_orderEmbOfFin S₁ hS₁ f hf
    rw [← stdPerm_eq_iff σ U hU (stdPerm τ S₁ hS₁)]
    intro i j
    rw [stdPerm_lt_iff τ S₂ hS₂, hcomp i, hcomp j, stdPerm_lt_iff τ S₁ hS₁]
  · intro u _
    constructor
    · ext
      dsimp [boxCoord]
      refine Finset.card_bij (fun v _ => α₂ v) ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_filter] at hv ⊢
        exact ⟨(Finset.mem_filter.mp hv.1).2, α₂.strictMono hv.2⟩
      · intro v₁ _ v₂ _ h; exact α₂.injective h
      · intro x hx
        rw [Finset.mem_filter] at hx
        rcases orderEmbOfFin_surj S₂ hS₂ (hsub hx.1) with ⟨v, rfl⟩
        refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hx.1⟩, ?_⟩, rfl⟩
        exact α₂.lt_iff_lt.mp hx.2
    · ext
      dsimp [boxCoord]
      refine Finset.card_bij (fun y hy => τ (α₂ (σ.symm y))) ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_filter, Finset.mem_image] at hy
        rcases hy.1 with ⟨v, hv, rfl⟩
        rw [Equiv.symm_apply_apply]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_image_of_mem τ (Finset.mem_filter.mp hv).2, ?_⟩
        exact (stdPerm_lt_iff τ S₂ hS₂ v u).mp hy.2
      · intro y₁ _ y₂ _ h
        exact σ.symm.injective (α₂.injective (τ.injective h))
      · intro y hy
        rw [Finset.mem_filter, Finset.mem_image] at hy
        rcases hy.1 with ⟨x, hxS₁, rfl⟩
        rcases orderEmbOfFin_surj S₂ hS₂ (hsub hxS₁) with ⟨v, rfl⟩
        refine ⟨σ v, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_image_of_mem σ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hxS₁⟩), ?_⟩
          exact (stdPerm_lt_iff τ S₂ hS₂ v u).mpr hy.2
        · simp [α₂]

/-- Counting occurrences of (π, R) inside σ = stdPerm τ S₂ equals counting valid subsets S₁ ⊆ S₂. -/
theorem meshCount_stdPerm_eq {k m n : ℕ} (π : Equiv.Perm (Fin k))
    (R : Finset (Fin (k + 1) × Fin (k + 1))) (τ : Equiv.Perm (Fin n))
    (S₂ : Finset (Fin n)) (hS₂ : S₂.card = m) :
    meshCount k π R m (stdPerm τ S₂ hS₂) =
      ((S₂.powersetCard k).filter fun S₁ =>
        ∃ hS₁ : S₁.card = k,
          stdPerm τ S₁ hS₁ = π ∧
          ∀ x ∈ S₂, x ∉ S₁ →
            (boxCoord S₁ hS₁ x,
              boxCoord (S₁.image τ) (by rw [Finset.card_image_of_injective S₁ τ.injective, hS₁]) (τ x)) ∉ R).card := by
  let α₂ := S₂.orderEmbOfFin hS₂
  let σ := stdPerm τ S₂ hS₂
  dsimp [meshCount, meshOccs]
  refine Finset.card_bij (fun U _ => U.image α₂) ?_ ?_ ?_
  · intro U hU
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hU
    have hUcard : U.card = k := hU.1.2
    have hS₁card : (U.image α₂).card = k := by
      rw [Finset.card_image_of_injective U α₂.injective, hUcard]
    have hsub : U.image α₂ ⊆ S₂ := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨u, _, rfl⟩
      exact Finset.orderEmbOfFin_mem S₂ hS₂ u
    have hUeq : Finset.univ.filter (fun u : Fin m => α₂ u ∈ U.image α₂) = U := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨v, hv, heq⟩; rw [← α₂.injective heq]; exact hv
      · intro hu; exact ⟨u, hu, rfl⟩
    have hnest := nested_stdPerm_and_box τ (U.image α₂) S₂ hsub hS₁card hS₂
    dsimp only at hnest
    rw [hUeq] at hnest
    rcases hnest with ⟨_, hstd_eq, hbox_eq⟩
    have hocc := (isMeshOcc_iff_stdPerm π R σ U hUcard).mp hU.2
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨hsub, hS₁card⟩, hS₁card, hstd_eq.symm.trans hocc.1, ?_⟩
    intro x hx₂ hx₁
    rcases orderEmbOfFin_surj S₂ hS₂ hx₂ with ⟨u, rfl⟩
    have huU : u ∉ U := fun hu => hx₁ (Finset.mem_image_of_mem α₂ hu)
    have hb := hbox_eq u huU
    rw [← hb.1, ← hb.2]
    exact hocc.2 u huU
  · intro U₁ _ U₂ _ heq
    ext u
    constructor
    · intro h1
      have : α₂ u ∈ U₂.image α₂ := heq ▸ Finset.mem_image_of_mem α₂ h1
      rw [Finset.mem_image] at this
      rcases this with ⟨v, hv, hvu⟩
      rw [← α₂.injective hvu]; exact hv
    · intro h2
      have : α₂ u ∈ U₁.image α₂ := heq.symm ▸ Finset.mem_image_of_mem α₂ h2
      rw [Finset.mem_image] at this
      rcases this with ⟨v, hv, hvu⟩
      rw [← α₂.injective hvu]; exact hv
  · intro S₁ hS₁mem
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS₁mem
    rcases hS₁mem with ⟨⟨hsub, hS₁card⟩, _, hstd, hbox⟩
    let U := Finset.univ.filter fun u : Fin m => α₂ u ∈ S₁
    have hUimg : U.image α₂ = S₁ := by
      ext x
      rw [Finset.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact (Finset.mem_filter.mp hu).2
      · intro hx
        rcases orderEmbOfFin_surj S₂ hS₂ (hsub hx) with ⟨u, rfl⟩
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hx⟩, rfl⟩
    have hnest := nested_stdPerm_and_box τ S₁ S₂ hsub hS₁card hS₂
    rcases hnest with ⟨hUcard, hstd_eq, hbox_eq⟩
    refine ⟨U, ?_, hUimg⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ U, hUcard⟩, (isMeshOcc_iff_stdPerm π R σ U hUcard).mpr ?_⟩
    refine ⟨hstd_eq.trans hstd, ?_⟩
    intro u huU
    have hb := hbox_eq u huU
    rw [hb.1, hb.2]
    have hx₂ : α₂ u ∈ S₂ := Finset.orderEmbOfFin_mem S₂ hS₂ u
    have hx₁ : α₂ u ∉ S₁ := fun hx => huU (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hx⟩)
    exact hbox (α₂ u) hx₂ hx₁

/-! ## Proof of Claim 1 (Theorem 1: Reciprocity) -/

theorem prove_claim_1 : claim_1 := by
  intro k π R n τ
  have hrhs1 :
      (∑ m ∈ Finset.range (n + 1), ∑ σ : Equiv.Perm (Fin m),
        (-1 : ℂ) ^ ((m : ℤ) - (k : ℤ)) *
          (meshCount k π (meshCompl k R) m σ : ℂ) *
          (classicalCount m σ n τ : ℂ)) =
      ∑ m ∈ Finset.range (n + 1),
        ∑ S₂ ∈ (Finset.powersetCard m (Finset.univ : Finset (Fin n))).attach,
          (-1 : ℂ) ^ ((m : ℤ) - (k : ℤ)) *
            (meshCount k π (meshCompl k R) m (stdPerm τ S₂.1 (Finset.mem_powersetCard.mp S₂.2).2) : ℂ) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    exact sum_classicalCount_mul τ (fun σ => (-1 : ℂ) ^ ((m : ℤ) - (k : ℤ)) * (meshCount k π (meshCompl k R) m σ : ℂ))
  rw [hrhs1]
  -- Collapse sum over m and m-subsets S₂ into sum over all subsets S₂ of Fin n
  have hcollapse :
      (∑ m ∈ Finset.range (n + 1),
        ∑ S₂ ∈ (Finset.powersetCard m (Finset.univ : Finset (Fin n))).attach,
          (-1 : ℂ) ^ ((m : ℤ) - (k : ℤ)) *
            (meshCount k π (meshCompl k R) m (stdPerm τ S₂.1 (Finset.mem_powersetCard.mp S₂.2).2) : ℂ)) =
      ∑ S₂ ∈ (Finset.univ : Finset (Fin n)).powerset,
        ∑ S₁ ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).attach,
          if S₁.1 ⊆ S₂ ∧
              stdPerm τ S₁.1 (Finset.mem_powersetCard.mp S₁.2).2 = π ∧
              ∀ x ∈ S₂, x ∉ S₁.1 →
                (boxCoord S₁.1 (Finset.mem_powersetCard.mp S₁.2).2 x,
                  boxCoord (S₁.1.image τ)
                    (by rw [Finset.card_image_of_injective S₁.1 τ.injective, (Finset.mem_powersetCard.mp S₁.2).2]) (τ x)) ∈ R
          then (-1 : ℂ) ^ ((S₂.card : ℤ) - (k : ℤ))
          else 0 := by
    have hinner : ∀ (m : ℕ) (S₂ : Finset (Fin n)) (hS₂ : S₂.card = m),
        (-1 : ℂ) ^ ((m : ℤ) - (k : ℤ)) * (meshCount k π (meshCompl k R) m (stdPerm τ S₂ hS₂) : ℂ) =
        ∑ S₁ ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).attach,
          if S₁.1 ⊆ S₂ ∧
              stdPerm τ S₁.1 (Finset.mem_powersetCard.mp S₁.2).2 = π ∧
              ∀ x ∈ S₂, x ∉ S₁.1 →
                (boxCoord S₁.1 (Finset.mem_powersetCard.mp S₁.2).2 x,
                  boxCoord (S₁.1.image τ)
                    (by rw [Finset.card_image_of_injective S₁.1 τ.injective, (Finset.mem_powersetCard.mp S₁.2).2]) (τ x)) ∈ R
          then (-1 : ℂ) ^ ((S₂.card : ℤ) - (k : ℤ))
          else 0 := by
      intro m S₂ hS₂
      rw [meshCount_stdPerm_eq π (meshCompl k R) τ S₂ hS₂]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm, hS₂]
      congr 1
      norm_cast
      refine Finset.card_bij (fun S₁ hS₁ => ⟨S₁, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S₁, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₁).1).2⟩⟩) ?_ ?_ ?_
      · intro S₁ hS₁
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hS₁
        rw [Finset.mem_filter]
        rcases hS₁ with ⟨⟨hsub, hS₁c⟩, _, hstd, hbox⟩
        refine ⟨Finset.mem_attach _ _, hsub, hstd, fun x hx₂ hx₁ => ?_⟩
        have hnot := hbox x hx₂ hx₁
        dsimp [meshCompl] at hnot
        rw [Finset.mem_sdiff] at hnot
        push_neg at hnot
        exact hnot (Finset.mem_univ _)
      · intro S₁ _ S₁' _ h; exact congrArg Subtype.val h
      · intro S₁ hS₁
        rw [Finset.mem_filter] at hS₁
        rcases hS₁.2 with ⟨hsub, hstd, hbox⟩
        have hS₁c := (Finset.mem_powersetCard.mp S₁.2).2
        refine ⟨S₁.1, ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨hsub, hS₁c⟩, hS₁c, hstd, fun x hx₂ hx₁ => ?_⟩
        dsimp [meshCompl]
        rw [Finset.mem_sdiff]
        exact fun h => h.2 (hbox x hx₂ hx₁)
    have hrew : ∀ m ∈ Finset.range (n + 1),
        (∑ S₂ ∈ (Finset.powersetCard m (Finset.univ : Finset (Fin n))).attach,
          (-1 : ℂ) ^ ((m : ℤ) - (k : ℤ)) *
            (meshCount k π (meshCompl k R) m (stdPerm τ S₂.1 (Finset.mem_powersetCard.mp S₂.2).2) : ℂ)) =
        ∑ S₂ ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
          ∑ S₁ ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).attach,
            if S₁.1 ⊆ S₂ ∧
                stdPerm τ S₁.1 (Finset.mem_powersetCard.mp S₁.2).2 = π ∧
                ∀ x ∈ S₂, x ∉ S₁.1 →
                  (boxCoord S₁.1 (Finset.mem_powersetCard.mp S₁.2).2 x,
                    boxCoord (S₁.1.image τ)
                      (by rw [Finset.card_image_of_injective S₁.1 τ.injective, (Finset.mem_powersetCard.mp S₁.2).2]) (τ x)) ∈ R
            then (-1 : ℂ) ^ ((S₂.card : ℤ) - (k : ℤ))
            else 0 := by
      intro m _
      rw [← Finset.sum_attach (Finset.powersetCard m (Finset.univ : Finset (Fin n)))]
      refine Finset.sum_congr rfl fun S₂ _ => hinner m S₂.1 (Finset.mem_powersetCard.mp S₂.2).2
    rw [Finset.sum_congr rfl hrew]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext S₂
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        Finset.mem_powerset, Finset.subset_univ, true_and]
      constructor
      · intro _; exact trivial
      · intro _
        refine ⟨S₂.card, ?_, rfl⟩
        have hle : S₂.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S₂
        simp only [Finset.card_univ, Fintype.card_fin] at hle
        omega
    · intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S h1 h2
      rw [Finset.mem_powersetCard] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hcollapse, Finset.sum_comm]
  -- Evaluate the inner sum over S₂ for each fixed k-subset S₁
  have hS1 : ∀ S₁ ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).attach,
      (∑ S₂ ∈ (Finset.univ : Finset (Fin n)).powerset,
        if S₁.1 ⊆ S₂ ∧
            stdPerm τ S₁.1 (Finset.mem_powersetCard.mp S₁.2).2 = π ∧
            ∀ x ∈ S₂, x ∉ S₁.1 →
              (boxCoord S₁.1 (Finset.mem_powersetCard.mp S₁.2).2 x,
                boxCoord (S₁.1.image τ)
                  (by rw [Finset.card_image_of_injective S₁.1 τ.injective, (Finset.mem_powersetCard.mp S₁.2).2]) (τ x)) ∈ R
        then (-1 : ℂ) ^ ((S₂.card : ℤ) - (k : ℤ))
        else 0) =
      if isMeshOcc π R τ S₁.1 then 1 else 0 := by
    intro S₁ _
    have hS₁c : S₁.1.card = k := (Finset.mem_powersetCard.mp S₁.2).2
    by_cases hstd : stdPerm τ S₁.1 hS₁c = π
    · let X : Finset (Fin n) := Finset.univ.filter fun x =>
        x ∉ S₁.1 ∧
        (boxCoord S₁.1 hS₁c x,
          boxCoord (S₁.1.image τ) (by rw [Finset.card_image_of_injective S₁.1 τ.injective, hS₁c]) (τ x)) ∈ R
      have hsum_X :
          (∑ S₂ ∈ (Finset.univ : Finset (Fin n)).powerset,
            if S₁.1 ⊆ S₂ ∧
                stdPerm τ S₁.1 hS₁c = π ∧
                ∀ x ∈ S₂, x ∉ S₁.1 →
                  (boxCoord S₁.1 hS₁c x,
                    boxCoord (S₁.1.image τ) (by rw [Finset.card_image_of_injective S₁.1 τ.injective, hS₁c]) (τ x)) ∈ R
            then (-1 : ℂ) ^ ((S₂.card : ℤ) - (k : ℤ))
            else 0) =
          ∑ W ∈ X.powerset, (-1 : ℂ) ^ W.card := by
        rw [← Finset.sum_filter]
        refine Finset.sum_nbij' (fun S₂ => S₂ \ S₁.1) (fun W => S₁.1 ∪ W) ?_ ?_ ?_ ?_ ?_
        · intro S₂ hS₂
          rw [Finset.mem_filter] at hS₂
          rw [Finset.mem_powerset]
          intro x hx
          rw [Finset.mem_sdiff] at hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx.2, hS₂.2.2.2 x hx.1 hx.2⟩
        · intro W hW
          rw [Finset.mem_powerset] at hW
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.subset_union_left, hstd, ?_⟩
          intro x hxU hx1
          rw [Finset.mem_union] at hxU
          have hxW : x ∈ W := hxU.resolve_left hx1
          exact (Finset.mem_filter.mp (hW hxW)).2.2
        · intro S₂ hS₂
          rw [Finset.mem_filter] at hS₂
          exact Finset.union_sdiff_of_subset hS₂.2.1
        · intro W hW
          rw [Finset.mem_powerset] at hW
          have hdisj : Disjoint S₁.1 W := by
            rw [Finset.disjoint_right]
            intro x hxW
            exact (Finset.mem_filter.mp (hW hxW)).2.1
          exact Finset.union_sdiff_cancel_left hdisj
        · intro S₂ hS₂
          rw [Finset.mem_filter] at hS₂
          have hcard_eq : (S₂.card : ℤ) - (k : ℤ) = ((S₂ \ S₁.1).card : ℤ) := by
            have := Finset.card_sdiff_add_card_eq_card hS₂.2.1
            omega
          rw [hcard_eq, zpow_natCast]
      rw [hsum_X, sum_powerset_neg_one_pow]
      have hX_empty : X = ∅ ↔ isMeshOcc π R τ S₁.1 := by
        rw [isMeshOcc_iff_stdPerm π R τ S₁.1 hS₁c]
        rw [Finset.eq_empty_iff_forall_notMem]
        constructor
        · intro hX
          refine ⟨hstd, fun x hx1 hR => hX x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx1, hR⟩)⟩
        · intro hocc x hxX
          rw [Finset.mem_filter] at hxX
          exact hocc.2 x hxX.2.1 hxX.2.2
      by_cases hocc : isMeshOcc π R τ S₁.1
      · rw [if_pos (hX_empty.mpr hocc), if_pos hocc]
      · rw [if_neg (fun h => hocc (hX_empty.mp h)), if_neg hocc]
    · have hnot : ¬ isMeshOcc π R τ S₁.1 := fun h => hstd ((isMeshOcc_iff_stdPerm π R τ S₁.1 hS₁c).mp h).1
      rw [if_neg hnot]
      refine Finset.sum_eq_zero fun S₂ _ => ?_
      rw [if_neg (fun h => hstd h.2.1)]
  rw [Finset.sum_congr rfl hS1]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  dsimp [meshCount, meshOccs]
  norm_cast
  refine Finset.card_bij (fun S hS => ⟨S, (Finset.mem_filter.mp hS).1⟩) ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_filter] at hS ⊢
    exact ⟨Finset.mem_attach _ _, hS.2⟩
  · intro S₁ _ S₂ _ h; exact congrArg Subtype.val h
  · intro S hS
    rw [Finset.mem_filter] at hS
    exact ⟨S.1, Finset.mem_filter.mpr ⟨S.2, hS.2⟩, rfl⟩

/-! ## Proof of Claim 2 (Corollary 2: Inverse Theorem) -/

theorem classicalCount_eq_zero_of_lt {k n : ℕ} (π : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin n))
    (hlt : n < k) : classicalCount k π n τ = 0 := by
  dsimp [classicalCount, meshCount, meshOccs]
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro S hS
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
  have hle : S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  omega

theorem permLe_length_le {a b : PermObj} (h : permLe a b) : a.1 ≤ b.1 := by
  by_contra hlt
  rw [not_le] at hlt
  have hz := classicalCount_eq_zero_of_lt a.2 b.2 hlt
  dsimp [permLe] at h
  omega

theorem meshCount_univ_eq_delta {k n : ℕ} (π : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin n)) :
    (meshCount k π Finset.univ n τ : ℂ) = incDelta ⟨k, π⟩ ⟨n, τ⟩ := by
  dsimp [incDelta]
  by_cases heq : (⟨k, π⟩ : PermObj) = ⟨n, τ⟩
  · rw [if_pos heq]
    cases heq
    have hsing : meshOccs k π Finset.univ k π = {Finset.univ} := by
      ext S
      rw [Finset.mem_singleton]
      dsimp [meshOccs]
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨_, hcard⟩, hocc⟩
        have hbox := ((isMeshOcc_iff_stdPerm π Finset.univ π S hcard).mp hocc).2
        ext x
        simp only [Finset.mem_univ, iff_true]
        by_contra hx
        exact hbox x hx (Finset.mem_univ _)
      · rintro rfl
        have hcard : (Finset.univ : Finset (Fin k)).card = k := by simp
        refine ⟨⟨Finset.subset_univ _, hcard⟩, (isMeshOcc_iff_stdPerm π Finset.univ π Finset.univ hcard).mpr ⟨?_, fun x hx => absurd (Finset.mem_univ x) hx⟩⟩
        rw [← stdPerm_eq_iff π Finset.univ hcard π]
        have hid : ∀ i : Fin k, (Finset.univ : Finset (Fin k)).orderEmbOfFin hcard i = i := by
          intro i
          exact (strictMono_emb_eq_orderEmbOfFin Finset.univ hcard (RelEmbedding.refl (· ≤ ·)) (fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => Finset.mem_univ x⟩) i).symm
        intro i j
        rw [hid i, hid j]
    dsimp [meshCount]
    rw [hsing, Finset.card_singleton, Nat.cast_one]
  · rw [if_neg heq]
    have hemp : meshOccs k π Finset.univ n τ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S hS
      dsimp [meshOccs] at hS
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      have hcard := hS.1.2
      have hocc := (isMeshOcc_iff_stdPerm π Finset.univ τ S hcard).mp hS.2
      have hSu : S = Finset.univ := by
        ext x
        simp only [Finset.mem_univ, iff_true]
        by_contra hx
        exact hocc.2 x hx (Finset.mem_univ _)
      have hkn : k = n := by
        rw [← hcard, hSu]; simp
      subst hkn
      have hcard' : (Finset.univ : Finset (Fin k)).card = k := by simp
      have hstd : stdPerm τ Finset.univ hcard' = τ := by
        rw [← stdPerm_eq_iff τ Finset.univ hcard' τ]
        have hid : ∀ i : Fin k, (Finset.univ : Finset (Fin k)).orderEmbOfFin hcard' i = i := by
          intro i
          exact (strictMono_emb_eq_orderEmbOfFin Finset.univ hcard' (RelEmbedding.refl (· ≤ ·)) (fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => Finset.mem_univ x⟩) i).symm
        intro i j
        rw [hid i, hid j]
      have hπτ : π = τ := by
        have := hocc.1
        subst hSu
        rw [hstd] at this
        exact this.symm
      exact heq (by subst hπτ; rfl)
    dsimp [meshCount]
    rw [hemp, Finset.card_empty, Nat.cast_zero]

theorem incMul_P_inv_P_inc (a c : PermObj) :
    incMul P_inv P_inc a c = incDelta a c := by
  rcases a with ⟨k, π⟩
  rcases c with ⟨n, τ⟩
  have hrec := prove_claim_1 k π Finset.univ n τ
  rw [meshCount_univ_eq_delta] at hrec
  have hcompl : meshCompl k (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))) = ∅ := by
    dsimp [meshCompl]; exact Finset.sdiff_self Finset.univ
  rw [hcompl] at hrec
  rw [hrec]
  dsimp [incMul, P_inv, P_inc]
  -- Filter out m < k and non-comparable σ where classicalCount = 0
  have hzero_lt : ∀ m ∈ Finset.range (n + 1), m < k →
      (∑ σ : Equiv.Perm (Fin m), (-1 : ℂ) ^ ((m : ℤ) - (k : ℤ)) *
        (meshCount k π ∅ m σ : ℂ) * (classicalCount m σ n τ : ℂ)) = 0 := by
    intro m _ hlt
    refine Finset.sum_eq_zero fun σ _ => ?_
    change (-1 : ℂ) ^ ((m : ℤ) - (k : ℤ)) * (classicalCount k π m σ : ℂ) * (classicalCount m σ n τ : ℂ) = 0
    rw [classicalCount_eq_zero_of_lt π σ hlt]
    simp
  have hsplit :
      (∑ m ∈ Finset.range (n + 1), ∑ σ : Equiv.Perm (Fin m),
        (-1 : ℂ) ^ ((m : ℤ) - (k : ℤ)) * (meshCount k π ∅ m σ : ℂ) * (classicalCount m σ n τ : ℂ)) =
      ∑ m ∈ Finset.Icc k n, ∑ σ : Equiv.Perm (Fin m),
        (-1 : ℂ) ^ ((m : ℤ) - (k : ℤ)) * (classicalCount k π m σ : ℂ) * (classicalCount m σ n τ : ℂ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun m => k ≤ m)]
    have h2 : (∑ m ∈ (Finset.range (n + 1)).filter (fun m => ¬ k ≤ m),
        ∑ σ : Equiv.Perm (Fin m),
          (-1 : ℂ) ^ ((m : ℤ) - (k : ℤ)) * (meshCount k π ∅ m σ : ℂ) * (classicalCount m σ n τ : ℂ)) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_filter] at hm
      exact hzero_lt m hm.1 (not_le.mp hm.2)
    rw [h2, add_zero]
    refine Finset.sum_congr ?_ fun m _ => rfl
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hsplit]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun σ _ => ?_
  by_cases hle : permLe ⟨k, π⟩ ⟨m, σ⟩ ∧ permLe ⟨m, σ⟩ ⟨n, τ⟩
  · rw [if_pos hle]
  · rw [if_neg hle]
    dsimp [permLe] at hle
    push_neg at hle
    by_cases h1 : 0 < classicalCount k π m σ
    · have h2 : classicalCount m σ n τ = 0 := Nat.eq_zero_of_le_zero (hle h1)
      rw [h2]; simp
    · have h1' : classicalCount k π m σ = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h1)
      rw [h1']; simp

theorem incMul_P_inc_P_inv (a c : PermObj) :
    incMul P_inc P_inv a c = incDelta a c := by
  have h1 := incMul_P_inv_P_inc a c
  have hmul : incMul P_inc P_inv a c = (-1 : ℂ) ^ ((c.1 : ℤ) - (a.1 : ℤ)) * incMul P_inv P_inc a c := by
    dsimp [incMul, P_inc, P_inv]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs
    · have hpow : (-1 : ℂ) ^ ((c.1 : ℤ) - (a.1 : ℤ)) * (-1 : ℂ) ^ ((m : ℤ) - (a.1 : ℤ)) =
          (-1 : ℂ) ^ ((c.1 : ℤ) - (m : ℤ)) := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
        have hdiff : ((c.1 : ℤ) - (a.1 : ℤ)) + ((m : ℤ) - (a.1 : ℤ)) =
            ((c.1 : ℤ) - (m : ℤ)) + 2 * ((m : ℤ) - (a.1 : ℤ)) := by ring
        rw [hdiff, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
        norm_num
      calc (classicalCount a.1 a.2 m σ : ℂ) * ((-1 : ℂ) ^ ((c.1 : ℤ) - (m : ℤ)) * (classicalCount m σ c.1 c.2 : ℂ))
          = (-1 : ℂ) ^ ((c.1 : ℤ) - (m : ℤ)) * ((classicalCount a.1 a.2 m σ : ℂ) * (classicalCount m σ c.1 c.2 : ℂ)) := by ring
        _ = (-1 : ℂ) ^ ((c.1 : ℤ) - (a.1 : ℤ)) * ((-1 : ℂ) ^ ((m : ℤ) - (a.1 : ℤ)) * (classicalCount a.1 a.2 m σ : ℂ) * (classicalCount m σ c.1 c.2 : ℂ)) := by
            rw [← hpow]; ring
    · simp
  rw [hmul, h1]
  dsimp [incDelta]
  by_cases hac : a = c
  · subst hac; simp
  · rw [if_neg hac, mul_zero]

theorem prove_claim_2 : claim_2 := by
  refine ⟨fun a c _ => ⟨incMul_P_inc_P_inv a c, incMul_P_inv_P_inc a c⟩, ?_⟩
  intro f g
  constructor
  · intro hf π
    have hrew : ∀ m ∈ Finset.range (π.1 + 1), ∀ σ : Equiv.Perm (Fin m),
        (if permLe ⟨m, σ⟩ π then f ⟨m, σ⟩ * (-1 : ℂ) ^ ((π.1 : ℤ) - (m : ℤ)) * P_inc ⟨m, σ⟩ π else 0) =
        ∑ r ∈ Finset.range (π.1 + 1), ∑ ρ : Equiv.Perm (Fin r),
          if permLe ⟨r, ρ⟩ ⟨m, σ⟩ ∧ permLe ⟨m, σ⟩ π then
            g ⟨r, ρ⟩ * (P_inc ⟨r, ρ⟩ ⟨m, σ⟩ * P_inv ⟨m, σ⟩ π)
          else 0 := by
      intro m hm σ
      rw [Finset.mem_range] at hm
      by_cases hle : permLe ⟨m, σ⟩ π
      · rw [if_pos hle, hf ⟨m, σ⟩, Finset.sum_mul, Finset.sum_mul]
        have hpad :
            (∑ r ∈ Finset.range (m + 1),
              (∑ ρ : Equiv.Perm (Fin r), if permLe ⟨r, ρ⟩ ⟨m, σ⟩ then g ⟨r, ρ⟩ * P_inc ⟨r, ρ⟩ ⟨m, σ⟩ else 0) *
                (-1 : ℂ) ^ ((π.1 : ℤ) - (m : ℤ)) * P_inc ⟨m, σ⟩ π) =
            ∑ r ∈ Finset.range (π.1 + 1),
              ∑ ρ : Equiv.Perm (Fin r),
                if permLe ⟨r, ρ⟩ ⟨m, σ⟩ ∧ permLe ⟨m, σ⟩ π then
                  g ⟨r, ρ⟩ * (P_inc ⟨r, ρ⟩ ⟨m, σ⟩ * P_inv ⟨m, σ⟩ π)
                else 0 := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (π.1 + 1)) (fun r => r ≤ m)]
          have hgt0 : (∑ r ∈ (Finset.range (π.1 + 1)).filter (fun r => ¬ r ≤ m),
              ∑ ρ : Equiv.Perm (Fin r),
                if permLe ⟨r, ρ⟩ ⟨m, σ⟩ ∧ permLe ⟨m, σ⟩ π then
                  g ⟨r, ρ⟩ * (P_inc ⟨r, ρ⟩ ⟨m, σ⟩ * P_inv ⟨m, σ⟩ π)
                else 0) = 0 := by
            refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun ρ _ => ?_
            rw [Finset.mem_filter] at hr
            rw [if_neg (fun h => hr.2 (permLe_length_le h.1))]
          rw [hgt0, add_zero]
          refine Finset.sum_congr ?_ fun r _ => ?_
          · ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
          · rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun ρ _ => ?_
            by_cases hr : permLe ⟨r, ρ⟩ ⟨m, σ⟩
            · rw [if_pos hr, if_pos ⟨hr, hle⟩]; dsimp [P_inv]; ring
            · rw [if_neg hr, if_neg (fun h => hr h.1)]; ring
        exact hpad
      · rw [if_neg hle]
        symm
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun ρ _ => ?_
        rw [if_neg (fun h => hle h.2)]
    calc g π
        = ∑ r ∈ Finset.range (π.1 + 1), ∑ ρ : Equiv.Perm (Fin r), g ⟨r, ρ⟩ * incDelta ⟨r, ρ⟩ π := by
          have hpick : ∀ r ∈ Finset.range (π.1 + 1),
              (∑ ρ : Equiv.Perm (Fin r), g ⟨r, ρ⟩ * incDelta ⟨r, ρ⟩ π) =
              if r = π.1 then g π else 0 := by
            intro r _
            by_cases hr : r = π.1
            · subst hr
              rw [if_pos rfl]
              have hterm : ∀ ρ : Equiv.Perm (Fin π.1),
                  g ⟨π.1, ρ⟩ * incDelta ⟨π.1, ρ⟩ π = if ρ = π.2 then g π else 0 := by
                intro ρ
                dsimp [incDelta]
                by_cases hρ : ρ = π.2
                · subst hρ; rw [if_pos rfl, if_pos rfl, mul_one]
                · have hne : (⟨π.1, ρ⟩ : PermObj) ≠ π := fun h => hρ (by cases π; cases h; rfl)
                  rw [if_neg hne, if_neg hρ, mul_zero]
              simp_rw [hterm]
              simp
            · rw [if_neg hr]
              refine Finset.sum_eq_zero fun ρ _ => ?_
              dsimp [incDelta]
              have hne : (⟨r, ρ⟩ : PermObj) ≠ π := fun h => hr (congrArg Sigma.fst h)
              rw [if_neg hne, mul_zero]
          rw [Finset.sum_congr rfl hpick]
          simp
      _ = ∑ r ∈ Finset.range (π.1 + 1), ∑ ρ : Equiv.Perm (Fin r), g ⟨r, ρ⟩ * incMul P_inc P_inv ⟨r, ρ⟩ π := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ρ _ => ?_
          rw [incMul_P_inc_P_inv]
      _ = ∑ r ∈ Finset.range (π.1 + 1), ∑ ρ : Equiv.Perm (Fin r),
            ∑ m ∈ Finset.range (π.1 + 1), ∑ σ : Equiv.Perm (Fin m),
              if permLe ⟨r, ρ⟩ ⟨m, σ⟩ ∧ permLe ⟨m, σ⟩ π then
                g ⟨r, ρ⟩ * (P_inc ⟨r, ρ⟩ ⟨m, σ⟩ * P_inv ⟨m, σ⟩ π)
              else 0 := by
          refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun ρ _ => ?_
          dsimp [incMul]
          rw [Finset.mul_sum]
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (π.1 + 1)) (fun m => r ≤ m)]
          have hlt0 : (∑ m ∈ (Finset.range (π.1 + 1)).filter (fun m => ¬ r ≤ m),
              ∑ σ : Equiv.Perm (Fin m),
                if permLe ⟨r, ρ⟩ ⟨m, σ⟩ ∧ permLe ⟨m, σ⟩ π then
                  g ⟨r, ρ⟩ * (P_inc ⟨r, ρ⟩ ⟨m, σ⟩ * P_inv ⟨m, σ⟩ π)
                else 0) = 0 := by
            refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun σ _ => ?_
            rw [Finset.mem_filter] at hm
            rw [if_neg (fun h => hm.2 (permLe_length_le h.1))]
          rw [hlt0, add_zero]
          refine Finset.sum_congr ?_ fun m _ => ?_
          · ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> ring
      _ = ∑ m ∈ Finset.range (π.1 + 1), ∑ σ : Equiv.Perm (Fin m),
            ∑ r ∈ Finset.range (π.1 + 1), ∑ ρ : Equiv.Perm (Fin r),
              if permLe ⟨r, ρ⟩ ⟨m, σ⟩ ∧ permLe ⟨m, σ⟩ π then
                g ⟨r, ρ⟩ * (P_inc ⟨r, ρ⟩ ⟨m, σ⟩ * P_inv ⟨m, σ⟩ π)
              else 0 := by
          conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext m; arg 2; ext r; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
      _ = ∑ m ∈ Finset.range (π.1 + 1), ∑ σ : Equiv.Perm (Fin m),
            if permLe ⟨m, σ⟩ π then f ⟨m, σ⟩ * (-1 : ℂ) ^ ((π.1 : ℤ) - (m : ℤ)) * P_inc ⟨m, σ⟩ π else 0 := by
          refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun σ _ => (hrew m hm σ).symm
  · intro hg π
    have hrew : ∀ m ∈ Finset.range (π.1 + 1), ∀ σ : Equiv.Perm (Fin m),
        (if permLe ⟨m, σ⟩ π then g ⟨m, σ⟩ * P_inc ⟨m, σ⟩ π else 0) =
        ∑ r ∈ Finset.range (π.1 + 1), ∑ ρ : Equiv.Perm (Fin r),
          if permLe ⟨r, ρ⟩ ⟨m, σ⟩ ∧ permLe ⟨m, σ⟩ π then
            f ⟨r, ρ⟩ * (P_inv ⟨r, ρ⟩ ⟨m, σ⟩ * P_inc ⟨m, σ⟩ π)
          else 0 := by
      intro m hm σ
      rw [Finset.mem_range] at hm
      by_cases hle : permLe ⟨m, σ⟩ π
      · rw [if_pos hle, hg ⟨m, σ⟩, Finset.sum_mul]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (π.1 + 1)) (fun r => r ≤ m)]
        have hgt0 : (∑ r ∈ (Finset.range (π.1 + 1)).filter (fun r => ¬ r ≤ m),
            ∑ ρ : Equiv.Perm (Fin r),
              if permLe ⟨r, ρ⟩ ⟨m, σ⟩ ∧ permLe ⟨m, σ⟩ π then
                f ⟨r, ρ⟩ * (P_inv ⟨r, ρ⟩ ⟨m, σ⟩ * P_inc ⟨m, σ⟩ π)
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun ρ _ => ?_
          rw [Finset.mem_filter] at hr
          rw [if_neg (fun h => hr.2 (permLe_length_le h.1))]
        rw [hgt0, add_zero]
        refine Finset.sum_congr ?_ fun r _ => ?_
        · ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          by_cases hr : permLe ⟨r, ρ⟩ ⟨m, σ⟩
          · rw [if_pos hr, if_pos ⟨hr, hle⟩]; dsimp [P_inv]; ring
          · rw [if_neg hr, if_neg (fun h => hr h.1)]; ring
      · rw [if_neg hle]
        symm
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun ρ _ => ?_
        rw [if_neg (fun h => hle h.2)]
    calc f π
        = ∑ r ∈ Finset.range (π.1 + 1), ∑ ρ : Equiv.Perm (Fin r), f ⟨r, ρ⟩ * incDelta ⟨r, ρ⟩ π := by
          have hpick : ∀ r ∈ Finset.range (π.1 + 1),
              (∑ ρ : Equiv.Perm (Fin r), f ⟨r, ρ⟩ * incDelta ⟨r, ρ⟩ π) =
              if r = π.1 then f π else 0 := by
            intro r _
            by_cases hr : r = π.1
            · subst hr
              rw [if_pos rfl]
              have hterm : ∀ ρ : Equiv.Perm (Fin π.1),
                  f ⟨π.1, ρ⟩ * incDelta ⟨π.1, ρ⟩ π = if ρ = π.2 then f π else 0 := by
                intro ρ
                dsimp [incDelta]
                by_cases hρ : ρ = π.2
                · subst hρ; rw [if_pos rfl, if_pos rfl, mul_one]
                · have hne : (⟨π.1, ρ⟩ : PermObj) ≠ π := fun h => hρ (by cases π; cases h; rfl)
                  rw [if_neg hne, if_neg hρ, mul_zero]
              simp_rw [hterm]
              simp
            · rw [if_neg hr]
              refine Finset.sum_eq_zero fun ρ _ => ?_
              dsimp [incDelta]
              have hne : (⟨r, ρ⟩ : PermObj) ≠ π := fun h => hr (congrArg Sigma.fst h)
              rw [if_neg hne, mul_zero]
          rw [Finset.sum_congr rfl hpick]
          simp
      _ = ∑ r ∈ Finset.range (π.1 + 1), ∑ ρ : Equiv.Perm (Fin r), f ⟨r, ρ⟩ * incMul P_inv P_inc ⟨r, ρ⟩ π := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ρ _ => ?_
          rw [incMul_P_inv_P_inc]
      _ = ∑ r ∈ Finset.range (π.1 + 1), ∑ ρ : Equiv.Perm (Fin r),
            ∑ m ∈ Finset.range (π.1 + 1), ∑ σ : Equiv.Perm (Fin m),
              if permLe ⟨r, ρ⟩ ⟨m, σ⟩ ∧ permLe ⟨m, σ⟩ π then
                f ⟨r, ρ⟩ * (P_inv ⟨r, ρ⟩ ⟨m, σ⟩ * P_inc ⟨m, σ⟩ π)
              else 0 := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ρ _ => ?_
          dsimp [incMul]
          rw [Finset.mul_sum]
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (π.1 + 1)) (fun m => r ≤ m)]
          have hlt0 : (∑ m ∈ (Finset.range (π.1 + 1)).filter (fun m => ¬ r ≤ m),
              ∑ σ : Equiv.Perm (Fin m),
                if permLe ⟨r, ρ⟩ ⟨m, σ⟩ ∧ permLe ⟨m, σ⟩ π then
                  f ⟨r, ρ⟩ * (P_inv ⟨r, ρ⟩ ⟨m, σ⟩ * P_inc ⟨m, σ⟩ π)
                else 0) = 0 := by
            refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun σ _ => ?_
            rw [Finset.mem_filter] at hm
            rw [if_neg (fun h => hm.2 (permLe_length_le h.1))]
          rw [hlt0, add_zero]
          refine Finset.sum_congr ?_ fun m _ => ?_
          · ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> ring
      _ = ∑ m ∈ Finset.range (π.1 + 1), ∑ σ : Equiv.Perm (Fin m),
            ∑ r ∈ Finset.range (π.1 + 1), ∑ ρ : Equiv.Perm (Fin r),
              if permLe ⟨r, ρ⟩ ⟨m, σ⟩ ∧ permLe ⟨m, σ⟩ π then
                f ⟨r, ρ⟩ * (P_inv ⟨r, ρ⟩ ⟨m, σ⟩ * P_inc ⟨m, σ⟩ π)
              else 0 := by
          conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext m; arg 2; ext r; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
      _ = ∑ m ∈ Finset.range (π.1 + 1), ∑ σ : Equiv.Perm (Fin m),
            if permLe ⟨m, σ⟩ π then g ⟨m, σ⟩ * P_inc ⟨m, σ⟩ π else 0 := by
          refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun σ _ => (hrew m hm σ).symm



/-! ## Helper for length-1 mesh patterns and Proofs of Claims 3 and 5 -/

theorem boxCoord_singleton {n : ℕ} (j x : Fin n) (hcard : ({j} : Finset (Fin n)).card = 1) (hx : x ≠ j) :
    boxCoord ({j} : Finset (Fin n)) hcard x = if j < x then 1 else 0 := by
  ext
  dsimp [boxCoord]
  by_cases hlt : j < x
  · rw [if_pos hlt]
    have hfilt : ({j} : Finset (Fin n)).filter (· < x) = {j} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hlt⟩⟩
    rw [hfilt, Finset.card_singleton]; rfl
  · rw [if_neg hlt]
    have hfilt : ({j} : Finset (Fin n)).filter (· < x) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      rw [Finset.mem_filter, Finset.mem_singleton] at hy
      exact hlt (hy.1 ▸ hy.2)
    rw [hfilt, Finset.card_empty]; rfl

theorem meshCount_one_eq_card_filter {n : ℕ} (R : Finset (Fin 2 × Fin 2)) (τ : Equiv.Perm (Fin n)) :
    meshCount 1 (Equiv.refl (Fin 1)) R n τ =
      (Finset.univ.filter fun j : Fin n =>
        ((0, 0) ∈ R → Q3 τ j = ∅) ∧
        ((0, 1) ∈ R → Q2 τ j = ∅) ∧
        ((1, 0) ∈ R → Q4 τ j = ∅) ∧
        ((1, 1) ∈ R → Q1 τ j = ∅)).card := by
  dsimp [meshCount, meshOccs]
  refine Finset.card_bij (fun S hS => (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2).choose) ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    have hcard : S.card = 1 := hS.1.2
    have hspec := (Finset.card_eq_one.mp hcard).choose_spec
    set j := (Finset.card_eq_one.mp hcard).choose
    have hocc := (isMeshOcc_iff_stdPerm (Equiv.refl (Fin 1)) R τ S hcard).mp hS.2
    have hbox := hocc.2
    have hb1_eq : ∀ x : Fin n, x ≠ j → boxCoord S hcard x = if j < x then 1 else 0 := by
      intro x hxj
      have h1 : boxCoord S hcard x = boxCoord ({j} : Finset (Fin n)) (Finset.card_singleton j) x := by
        ext; dsimp [boxCoord]; rw [hspec]
      rw [h1, boxCoord_singleton j x _ hxj]
    have hb2_eq : ∀ x : Fin n, x ≠ j →
        boxCoord (S.image τ) (by rw [Finset.card_image_of_injective S τ.injective, hcard]) (τ x) =
          if τ j < τ x then 1 else 0 := by
      intro x hxj
      have h1 : boxCoord (S.image τ) (by rw [Finset.card_image_of_injective S τ.injective, hcard]) (τ x) =
          boxCoord ({τ j} : Finset (Fin n)) (Finset.card_singleton (τ j)) (τ x) := by
        ext; dsimp [boxCoord]; rw [hspec, Finset.image_singleton]
      rw [h1, boxCoord_singleton (τ j) (τ x) _ (fun h => hxj (τ.injective h))]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ j, ?_, ?_, ?_, ?_⟩
    · intro hR
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      dsimp [Q3] at hx; rw [Finset.mem_filter] at hx
      have hxj : x ≠ j := ne_of_lt hx.2.1
      have hxS : x ∉ S := by rw [hspec, Finset.mem_singleton]; exact hxj
      have hnot := hbox x hxS
      rw [hb1_eq x hxj, hb2_eq x hxj, if_neg (not_lt_of_gt hx.2.1), if_neg (not_lt_of_gt hx.2.2)] at hnot
      exact hnot hR
    · intro hR
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      dsimp [Q2] at hx; rw [Finset.mem_filter] at hx
      have hxj : x ≠ j := ne_of_lt hx.2.1
      have hxS : x ∉ S := by rw [hspec, Finset.mem_singleton]; exact hxj
      have hnot := hbox x hxS
      rw [hb1_eq x hxj, hb2_eq x hxj, if_neg (not_lt_of_gt hx.2.1), if_pos hx.2.2] at hnot
      exact hnot hR
    · intro hR
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      dsimp [Q4] at hx; rw [Finset.mem_filter] at hx
      have hxj : x ≠ j := ne_of_gt hx.2.1
      have hxS : x ∉ S := by rw [hspec, Finset.mem_singleton]; exact hxj
      have hnot := hbox x hxS
      rw [hb1_eq x hxj, hb2_eq x hxj, if_pos hx.2.1, if_neg (not_lt_of_gt hx.2.2)] at hnot
      exact hnot hR
    · intro hR
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      dsimp [Q1] at hx; rw [Finset.mem_filter] at hx
      have hxj : x ≠ j := ne_of_gt hx.2.1
      have hxS : x ∉ S := by rw [hspec, Finset.mem_singleton]; exact hxj
      have hnot := hbox x hxS
      rw [hb1_eq x hxj, hb2_eq x hxj, if_pos hx.2.1, if_pos hx.2.2] at hnot
      exact hnot hR
  · intro S₁ hS₁ S₂ hS₂ heq
    have hs1 := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₁).1).2).choose_spec
    have hs2 := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₂).1).2).choose_spec
    rw [hs1, hs2, heq]
  · intro j hj
    rw [Finset.mem_filter] at hj
    rcases hj.2 with ⟨h3, h2, h4, h1⟩
    refine ⟨{j}, ?_, ?_⟩
    · have hcard : ({j} : Finset (Fin n)).card = 1 := Finset.card_singleton j
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, hcard⟩, (isMeshOcc_iff_stdPerm (Equiv.refl (Fin 1)) R τ {j} hcard).mpr ⟨?_, ?_⟩⟩
      · apply Equiv.ext; intro i; exact Subsingleton.elim _ _
      · intro x hx
        rw [Finset.mem_singleton] at hx
        rw [boxCoord_singleton j x hcard hx]
        have hb2 : boxCoord (({j} : Finset (Fin n)).image τ)
            (by rw [Finset.card_image_of_injective _ τ.injective, hcard]) (τ x) =
            if τ j < τ x then 1 else 0 := by
          have himg : ({j} : Finset (Fin n)).image τ = {τ j} := Finset.image_singleton τ j
          have hq : boxCoord (({j} : Finset (Fin n)).image τ)
              (by rw [Finset.card_image_of_injective _ τ.injective, hcard]) (τ x) =
              boxCoord ({τ j} : Finset (Fin n)) (Finset.card_singleton (τ j)) (τ x) := by
            ext; dsimp [boxCoord]; rw [himg]
          rw [hq, boxCoord_singleton (τ j) (τ x) _ (fun h => hx (τ.injective h))]
        rw [hb2]
        rcases lt_or_gt_of_ne hx with hxl | hxg <;>
          rcases lt_or_gt_of_ne (fun h => hx (τ.injective h)) with hyl | hyg
        · rw [if_neg (not_lt_of_gt hxl), if_neg (not_lt_of_gt hyl)]
          intro hR
          have : x ∈ Q3 τ j := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxl, hyl⟩
          rw [h3 hR] at this; exact Finset.notMem_empty x this
        · rw [if_neg (not_lt_of_gt hxl), if_pos hyg]
          intro hR
          have : x ∈ Q2 τ j := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxl, hyg⟩
          rw [h2 hR] at this; exact Finset.notMem_empty x this
        · rw [if_pos hxg, if_neg (not_lt_of_gt hyl)]
          intro hR
          have : x ∈ Q4 τ j := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxg, hyl⟩
          rw [h4 hR] at this; exact Finset.notMem_empty x this
        · rw [if_pos hxg, if_pos hyg]
          intro hR
          have : x ∈ Q1 τ j := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxg, hyg⟩
          rw [h1 hR] at this; exact Finset.notMem_empty x this
    · have hspec := (Finset.card_eq_one.mp (Finset.card_singleton j)).choose_spec
      exact Finset.singleton_injective hspec.symm

theorem prove_claim_3 : claim_3 := by
  intro n τ
  let R : Finset (Fin 2 × Fin 2) := {(0, 1)}
  have hlhs : lmax τ = meshCount 1 (Equiv.refl (Fin 1)) R n τ := by
    rw [meshCount_one_eq_card_filter]
    dsimp [lmax, R]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h00 : ((0, 0) : Fin 2 × Fin 2) ∉ ({(0, 1)} : Finset (Fin 2 × Fin 2)) := by decide
    have h01 : ((0, 1) : Fin 2 × Fin 2) ∈ ({(0, 1)} : Finset (Fin 2 × Fin 2)) := by decide
    have h10 : ((1, 0) : Fin 2 × Fin 2) ∉ ({(0, 1)} : Finset (Fin 2 × Fin 2)) := by decide
    have h11 : ((1, 1) : Fin 2 × Fin 2) ∉ ({(0, 1)} : Finset (Fin 2 × Fin 2)) := by decide
    exact ⟨fun h2 => ⟨fun h => absurd h h00, fun _ => h2, fun h => absurd h h10, fun h => absurd h h11⟩,
      fun h => h.2.1 h01⟩
  have hrc : ∀ (m : ℕ) (π : Equiv.Perm (Fin m)),
      meshCount 1 (Equiv.refl (Fin 1)) (meshCompl 1 R) m π =
        if h : 0 < m then if (π ⟨m - 1, by omega⟩).val = 0 then 1 else 0 else 0 := by
    intro m π
    rw [meshCount_one_eq_card_filter]
    have h00 : ((0, 0) : Fin 2 × Fin 2) ∈ meshCompl 1 R := by decide
    have h01 : ((0, 1) : Fin 2 × Fin 2) ∉ meshCompl 1 R := by decide
    have h10 : ((1, 0) : Fin 2 × Fin 2) ∈ meshCompl 1 R := by decide
    have h11 : ((1, 1) : Fin 2 × Fin 2) ∈ meshCompl 1 R := by decide
    by_cases hm : 0 < m
    · rw [dif_pos hm]
      by_cases hlast : (π ⟨m - 1, by omega⟩).val = 0
      · rw [if_pos hlast]
        have hsing : (Finset.univ.filter fun j : Fin m =>
            ((0, 0) ∈ meshCompl 1 R → Q3 π j = ∅) ∧
            ((0, 1) ∈ meshCompl 1 R → Q2 π j = ∅) ∧
            ((1, 0) ∈ meshCompl 1 R → Q4 π j = ∅) ∧
            ((1, 1) ∈ meshCompl 1 R → Q1 π j = ∅)) = {⟨m - 1, by omega⟩} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hq3, _, hq4, hq1⟩
            have hq3' := hq3 h00; have hq4' := hq4 h10; have hq1' := hq1 h11
            by_contra hne
            have hlt : j < ⟨m - 1, by omega⟩ := lt_of_le_of_ne (Fin.mk_le_mk.mpr (by omega)) hne
            have hval : π ⟨m - 1, by omega⟩ < π j := by
              have hne' : π ⟨m - 1, by omega⟩ ≠ π j := fun h => hne (π.injective h).symm
              exact lt_of_le_of_ne (Fin.le_def.mpr (by rw [hlast]; exact Nat.zero_le _)) hne'
            have : ⟨m - 1, by omega⟩ ∈ Q4 π j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hval⟩
            rw [hq4'] at this; exact Finset.notMem_empty _ this
          · rintro rfl
            refine ⟨fun _ => ?_, fun h => absurd h h01, fun _ => ?_, fun _ => ?_⟩
            · rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
              dsimp [Q3] at hx; rw [Finset.mem_filter] at hx
              have : (π x).val < (π ⟨m - 1, by omega⟩).val := hx.2.2
              omega
            · rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
              dsimp [Q4] at hx; rw [Finset.mem_filter] at hx
              have : m - 1 < x.val := hx.2.1; omega
            · rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
              dsimp [Q1] at hx; rw [Finset.mem_filter] at hx
              have : m - 1 < x.val := hx.2.1; omega
        rw [hsing, Finset.card_singleton]
      · rw [if_neg hlast, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro j hj
        rw [Finset.mem_filter] at hj
        have hq3' := hj.2.1 h00; have hq4' := hj.2.2.2.1 h10; have hq1' := hj.2.2.2.2 h11
        by_cases hjlast : j = ⟨m - 1, by omega⟩
        · subst hjlast
          have hpos : 0 < (π ⟨m - 1, by omega⟩).val := by omega
          let x := π.symm ⟨0, hm⟩
          have hxne : x ≠ ⟨m - 1, by omega⟩ := fun h => by
            have := congrArg π h; simp only [x, Equiv.apply_symm_apply] at this
            exact hlast (congrArg Fin.val this.symm)
          have hlt : x < ⟨m - 1, by omega⟩ := lt_of_le_of_ne (Fin.mk_le_mk.mpr (by omega)) hxne
          have hval : π x < π ⟨m - 1, by omega⟩ := by
            simp only [x, Equiv.apply_symm_apply]; exact hpos
          have : x ∈ Q3 π ⟨m - 1, by omega⟩ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hval⟩
          rw [hq3'] at this; exact Finset.notMem_empty _ this
        · have hlt : j < ⟨m - 1, by omega⟩ := lt_of_le_of_ne (Fin.mk_le_mk.mpr (by omega)) hjlast
          rcases lt_or_gt_of_ne (fun h => hjlast (π.injective h)) with hval | hval
          · have : ⟨m - 1, by omega⟩ ∈ Q1 π j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hval⟩
            rw [hq1'] at this; exact Finset.notMem_empty _ this
          · have : ⟨m - 1, by omega⟩ ∈ Q4 π j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hval⟩
            rw [hq4'] at this; exact Finset.notMem_empty _ this
    · rw [dif_neg hm]
      have hm0 : m = 0 := by omega
      subst hm0
      simp
  rw [hlhs, prove_claim_1 1 (Equiv.refl (Fin 1)) R n τ]
  rw [Finset.sum_range_succ']
  have hz0 : (∑ σ : Equiv.Perm (Fin 0),
      (-1 : ℂ) ^ (((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) *
        (meshCount 1 (Equiv.refl (Fin 1)) (meshCompl 1 R) 0 σ : ℂ) *
        (classicalCount 0 σ n τ : ℂ)) = 0 := by
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [hrc 0 σ]; simp
  rw [hz0, add_zero]
  have hshift : (∑ k ∈ Finset.range n, ∑ σ : Equiv.Perm (Fin (k + 1)),
      (-1 : ℂ) ^ (((k + 1 : ℕ) : ℤ) - (1 : ℤ)) *
        (meshCount 1 (Equiv.refl (Fin 1)) (meshCompl 1 R) (k + 1) σ : ℂ) *
        (classicalCount (k + 1) σ n τ : ℂ)) =
      ∑ m ∈ Finset.Icc 1 n, ∑ π : Equiv.Perm (Fin m),
        if h : 0 < m then
          if (π ⟨m - 1, by omega⟩).val = 0 then
            (-1 : ℂ) ^ (m - 1) * (classicalCount m π n τ : ℂ)
          else 0
        else 0 := by
    refine Finset.sum_nbij' (fun k => k + 1) (fun m => m - 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
    · intro k _; omega
    · intro m hm; rw [Finset.mem_Icc] at hm; omega
    · intro k _
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hrc (k + 1) σ, dif_pos (Nat.succ_pos k), dif_pos (Nat.succ_pos k)]
      have hsub : (((k + 1 : ℕ) : ℤ) - (1 : ℤ)) = (k : ℤ) := by omega
      rw [hsub, zpow_natCast]
      simp only [Nat.add_sub_cancel]
      split_ifs <;> simp
  exact hshift

theorem prove_claim_5 : claim_5 := by
  intro n τ
  let R : Finset (Fin 2 × Fin 2) := {(0, 1), (1, 0)}
  have hlhs : sfix τ = meshCount 1 (Equiv.refl (Fin 1)) R n τ := by
    rw [meshCount_one_eq_card_filter]
    dsimp [sfix, R]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h00 : ((0, 0) : Fin 2 × Fin 2) ∉ ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) := by decide
    have h01 : ((0, 1) : Fin 2 × Fin 2) ∈ ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) := by decide
    have h10 : ((1, 0) : Fin 2 × Fin 2) ∈ ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) := by decide
    have h11 : ((1, 1) : Fin 2 × Fin 2) ∉ ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) := by decide
    exact ⟨fun ⟨h2, h4⟩ => ⟨fun h => absurd h h00, fun _ => h2, fun _ => h4, fun h => absurd h h11⟩,
      fun h => ⟨h.2.1 h01, h.2.2.1 h10⟩⟩
  have hrc : ∀ (m : ℕ) (π : Equiv.Perm (Fin m)),
      meshCount 1 (Equiv.refl (Fin 1)) (meshCompl 1 R) m π = ssfix π := by
    intro m π
    rw [meshCount_one_eq_card_filter]
    dsimp [ssfix, SSFPos]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h00 : ((0, 0) : Fin 2 × Fin 2) ∈ meshCompl 1 R := by decide
    have h01 : ((0, 1) : Fin 2 × Fin 2) ∉ meshCompl 1 R := by decide
    have h10 : ((1, 0) : Fin 2 × Fin 2) ∉ meshCompl 1 R := by decide
    have h11 : ((1, 1) : Fin 2 × Fin 2) ∈ meshCompl 1 R := by decide
    exact ⟨fun h => ⟨h.2.2.2 h11, h.1 h00⟩,
      fun ⟨h1, h3⟩ => ⟨fun _ => h3, fun h => absurd h h01, fun h => absurd h h10, fun _ => h1⟩⟩
  rw [hlhs, prove_claim_1 1 (Equiv.refl (Fin 1)) R n τ]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun π _ => ?_
  rw [hrc m π]
  rfl

/-! ## Proof of Claim 4 (Proposition 4: exc_k, fix, exc) -/

theorem zChoose_of_nat (a b : ℕ) : zChoose (a : ℤ) (b : ℤ) = (a.choose b : ℂ) := by
  dsimp [zChoose]
  have hprod : ∀ m : ℕ, (∏ i ∈ Finset.range m, (((a : ℤ) - (i : ℤ) : ℤ) : ℂ)) =
      (a.choose m : ℂ) * (m.factorial : ℂ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
      push_cast
      by_cases hma : m ≤ a
      · have hch := congrArg (Nat.cast : ℕ → ℂ) (Nat.choose_succ_right_eq a m)
        push_cast at hch
        rw [Nat.cast_sub hma] at hch
        calc (a.choose m : ℂ) * (m.factorial : ℂ) * ((a : ℂ) - (m : ℂ))
            = ((a.choose m : ℂ) * ((a : ℂ) - (m : ℂ))) * (m.factorial : ℂ) := by ring
          _ = ((a.choose (m + 1) : ℂ) * ((m : ℂ) + 1)) * (m.factorial : ℂ) := by rw [← hch]
          _ = (a.choose (m + 1) : ℂ) * (((m : ℂ) + 1) * (m.factorial : ℂ)) := by ring
      · rw [not_le] at hma
        rw [Nat.choose_eq_zero_of_lt hma, Nat.choose_eq_zero_of_lt (by omega : a < m + 1)]
        simp
  rw [hprod b]
  have hfac : (b.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero b
  field_simp [hfac]

theorem zChoose_pascal (a : ℤ) (j : ℕ) :
    zChoose (a - 1) ((j + 1 : ℕ) : ℤ) + zChoose (a - 1) (j : ℤ) = zChoose a ((j + 1 : ℕ) : ℤ) := by
  dsimp [zChoose]
  have hnn : (0 : ℤ) ≤ (j : ℤ) + 1 := by omega
  simp only [hnn, ↓reduceIte]
  have h1 : (∏ i ∈ Finset.range (j + 1), (((a - 1) - (i : ℤ) : ℤ) : ℂ)) =
      (∏ i ∈ Finset.range j, (((a - 1) - (i : ℤ) : ℤ) : ℂ)) * (((a - 1 - (j : ℤ)) : ℤ) : ℂ) := by
    rw [Finset.prod_range_succ]
  have h2 : (∏ i ∈ Finset.range (j + 1), ((a - (i : ℤ) : ℤ) : ℂ)) =
      (a : ℂ) * (∏ i ∈ Finset.range j, (((a - 1) - (i : ℤ) : ℤ) : ℂ)) := by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    push_cast; ring
  rw [h1, h2, Nat.factorial_succ]
  push_cast
  have hfac : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hj1 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  field_simp [hfac, hj1]
  ring

theorem sum_alt_zChoose (a : ℤ) (r : ℕ) :
    (∑ j ∈ Finset.range (r + 1), (-1 : ℂ) ^ j * zChoose a (j : ℤ)) =
      (-1 : ℂ) ^ r * zChoose (a - 1) (r : ℤ) := by
  induction r with
  | zero =>
    simp [zChoose]
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, ← zChoose_pascal a r, pow_succ' (-1 : ℂ) r]
    ring

theorem card_quadrants_stdPerm {m n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (hS : S.card = m) (i : Fin m) :
    let σ := stdPerm π S hS
    let j := S.orderEmbOfFin hS i
    (Q2 σ i).card = (Q2 π j ∩ S).card ∧ (Q4 σ i).card = (Q4 π j ∩ S).card := by
  intro σ j
  constructor
  · refine Finset.card_bij (fun r _ => S.orderEmbOfFin hS r) ?_ ?_ ?_
    · intro r hr
      dsimp [Q2] at hr ⊢
      rw [Finset.mem_inter, Finset.mem_filter]
      rw [Finset.mem_filter] at hr
      refine ⟨⟨Finset.mem_univ _, (S.orderEmbOfFin hS).strictMono hr.2.1,
        (stdPerm_lt_iff π S hS i r).mp hr.2.2⟩, Finset.orderEmbOfFin_mem S hS r⟩
    · intro r₁ _ r₂ _ h; exact (S.orderEmbOfFin hS).injective h
    · intro x hx
      dsimp [Q2] at hx
      rw [Finset.mem_inter, Finset.mem_filter] at hx
      rcases orderEmbOfFin_surj S hS hx.2 with ⟨r, rfl⟩
      refine ⟨r, ?_, rfl⟩
      dsimp [Q2]; rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ r, (S.orderEmbOfFin hS).lt_iff_lt.mp hx.1.2.1,
        (stdPerm_lt_iff π S hS i r).mpr hx.1.2.2⟩
  · refine Finset.card_bij (fun r _ => S.orderEmbOfFin hS r) ?_ ?_ ?_
    · intro r hr
      dsimp [Q4] at hr ⊢
      rw [Finset.mem_inter, Finset.mem_filter]
      rw [Finset.mem_filter] at hr
      refine ⟨⟨Finset.mem_univ _, (S.orderEmbOfFin hS).strictMono hr.2.1,
        (stdPerm_lt_iff π S hS r i).mp hr.2.2⟩, Finset.orderEmbOfFin_mem S hS r⟩
    · intro r₁ _ r₂ _ h; exact (S.orderEmbOfFin hS).injective h
    · intro x hx
      dsimp [Q4] at hx
      rw [Finset.mem_inter, Finset.mem_filter] at hx
      rcases orderEmbOfFin_surj S hS hx.2 with ⟨r, rfl⟩
      refine ⟨r, ?_, rfl⟩
      dsimp [Q4]; rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ r, (S.orderEmbOfFin hS).lt_iff_lt.mp hx.1.2.1,
        (stdPerm_lt_iff π S hS r i).mpr hx.1.2.2⟩

theorem excK_stdPerm_eq {m n : ℕ} (k : ℤ) (π : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (hS : S.card = m) :
    excK k (stdPerm π S hS) =
      (S.filter fun j => ((Q4 π j ∩ S).card : ℤ) - ((Q2 π j ∩ S).card : ℤ) = k).card := by
  dsimp [excK]
  refine Finset.card_bij (fun i _ => S.orderEmbOfFin hS i) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    have hq := card_quadrants_stdPerm π S hS i
    exact ⟨Finset.orderEmbOfFin_mem S hS i, by rw [← hq.1, ← hq.2]; exact hi.2⟩
  · intro i₁ _ i₂ _ h; exact (S.orderEmbOfFin hS).injective h
  · intro j hj
    rw [Finset.mem_filter] at hj
    rcases orderEmbOfFin_surj S hS hj.1 with ⟨i, rfl⟩
    refine ⟨i, ?_, rfl⟩
    rw [Finset.mem_filter]
    have hq := card_quadrants_stdPerm π S hS i
    exact ⟨Finset.mem_univ i, by rw [hq.1, hq.2]; exact hj.2⟩

theorem prove_claim_4_excK (k : ℤ) (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    (excK k τ : ℂ) =
      ∑ m ∈ Finset.range (n + 1), ∑ π : Equiv.Perm (Fin m),
        ((-1 : ℂ) ^ ((m : ℤ) - k - 1) *
          ∑ j ∈ SSFPos π, zChoose ((m : ℤ) - 1) (((π j).val + 1 : ℤ) - k - 1)) *
          (classicalCount m π n τ : ℂ) := by
  let f : PermObj → ℂ := fun p => (excK k p.2 : ℂ)
  let g : PermObj → ℂ := fun p =>
    (-1 : ℂ) ^ ((p.1 : ℤ) - k - 1) *
      ∑ j ∈ SSFPos p.2, zChoose ((p.1 : ℤ) - 1) (((p.2 j).val + 1 : ℤ) - k - 1)
  have hg : ∀ p : PermObj, g p =
      ∑ m ∈ Finset.range (p.1 + 1), ∑ σ : Equiv.Perm (Fin m),
        if permLe ⟨m, σ⟩ p then f ⟨m, σ⟩ * (-1 : ℂ) ^ ((p.1 : ℤ) - (m : ℤ)) * P_inc ⟨m, σ⟩ p else 0 := by
    rintro ⟨N, π⟩
    -- Drop the permLe guard since P_inc = 0 when ¬ permLe
    have hdrop :
        (∑ m ∈ Finset.range (N + 1), ∑ σ : Equiv.Perm (Fin m),
          if permLe ⟨m, σ⟩ ⟨N, π⟩ then
            f ⟨m, σ⟩ * (-1 : ℂ) ^ ((N : ℤ) - (m : ℤ)) * P_inc ⟨m, σ⟩ ⟨N, π⟩
          else 0) =
        ∑ m ∈ Finset.range (N + 1), ∑ σ : Equiv.Perm (Fin m),
          ((-1 : ℂ) ^ ((N : ℤ) - (m : ℤ)) * (excK k σ : ℂ)) * (classicalCount m σ N π : ℂ) := by
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun σ _ => ?_
      dsimp [f, P_inc]
      by_cases hle : permLe ⟨m, σ⟩ ⟨N, π⟩
      · rw [if_pos hle]; ring
      · rw [if_neg hle]
        dsimp [permLe] at hle
        have h0 : classicalCount m σ N π = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hle)
        rw [h0]; simp
    rw [hdrop]
    have hsub1 :
        (∑ m ∈ Finset.range (N + 1), ∑ σ : Equiv.Perm (Fin m),
          ((-1 : ℂ) ^ ((N : ℤ) - (m : ℤ)) * (excK k σ : ℂ)) * (classicalCount m σ N π : ℂ)) =
        ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
          (-1 : ℂ) ^ ((N : ℤ) - (S.card : ℤ)) *
            ((S.filter fun j => ((Q4 π j ∩ S).card : ℤ) - ((Q2 π j ∩ S).card : ℤ) = k).card : ℂ) := by
      have hrew : ∀ m ∈ Finset.range (N + 1),
          (∑ σ : Equiv.Perm (Fin m),
            ((-1 : ℂ) ^ ((N : ℤ) - (m : ℤ)) * (excK k σ : ℂ)) * (classicalCount m σ N π : ℂ)) =
          ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)),
            (-1 : ℂ) ^ ((N : ℤ) - (S.card : ℤ)) *
              ((S.filter fun j => ((Q4 π j ∩ S).card : ℤ) - ((Q2 π j ∩ S).card : ℤ) = k).card : ℂ) := by
        intro m _
        rw [sum_classicalCount_mul π (fun σ => (-1 : ℂ) ^ ((N : ℤ) - (m : ℤ)) * (excK k σ : ℂ))]
        rw [← Finset.sum_attach (Finset.powersetCard m (Finset.univ : Finset (Fin N)))]
        refine Finset.sum_congr rfl fun S _ => ?_
        have hSc := (Finset.mem_powersetCard.mp S.2).2
        rw [excK_stdPerm_eq k π S.1 hSc, hSc]
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_biUnion]
      · congr 1
        ext S
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
          Finset.mem_powerset, Finset.subset_univ, true_and]
        constructor
        · intro _; exact trivial
        · intro _
          refine ⟨S.card, ?_, rfl⟩
          have hle : S.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ S
          simp only [Finset.card_univ, Fintype.card_fin] at hle; omega
      · intro m₁ _ m₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro S h1 h2
        rw [Finset.mem_powersetCard] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    rw [hsub1]
    -- Expand card of filtered S as sum over j ∈ Fin N and swap sums
    have hswap :
        (∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
          (-1 : ℂ) ^ ((N : ℤ) - (S.card : ℤ)) *
            ((S.filter fun j => ((Q4 π j ∩ S).card : ℤ) - ((Q2 π j ∩ S).card : ℤ) = k).card : ℂ)) =
        ∑ j : Fin N, ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
          if j ∈ S ∧ ((Q4 π j ∩ S).card : ℤ) - ((Q2 π j ∩ S).card : ℤ) = k then
            (-1 : ℂ) ^ ((N : ℤ) - (S.card : ℤ))
          else 0 := by
      have hexp : ∀ S : Finset (Fin N),
          (-1 : ℂ) ^ ((N : ℤ) - (S.card : ℤ)) *
            ((S.filter fun j => ((Q4 π j ∩ S).card : ℤ) - ((Q2 π j ∩ S).card : ℤ) = k).card : ℂ) =
          ∑ j : Fin N,
            if j ∈ S ∧ ((Q4 π j ∩ S).card : ℤ) - ((Q2 π j ∩ S).card : ℤ) = k then
              (-1 : ℂ) ^ ((N : ℤ) - (S.card : ℤ))
            else 0 := by
        intro S
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
        congr 1; norm_cast; congr 1
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp_rw [hexp]
      exact Finset.sum_comm
    rw [hswap]
    -- Evaluate inner sum for each j : Fin N
    have hinner_j : ∀ j : Fin N,
        (∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
          if j ∈ S ∧ ((Q4 π j ∩ S).card : ℤ) - ((Q2 π j ∩ S).card : ℤ) = k then
            (-1 : ℂ) ^ ((N : ℤ) - (S.card : ℤ))
          else 0) =
        if j ∈ SSFPos π then
          (-1 : ℂ) ^ ((N : ℤ) - k - 1) * zChoose ((N : ℤ) - 1) (((π j).val + 1 : ℤ) - k - 1)
        else 0 := by
      intro j
      let U1 : Finset (Fin N) := Q1 π j ∪ Q3 π j
      let U2 : Finset (Fin N) := Q2 π j ∪ Q4 π j
      have hdisj12 : Disjoint U1 U2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        dsimp [U1, U2, Q1, Q2, Q3, Q4] at hx1 hx2
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        rcases hx1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact lt_asymm h1 h3
        · exact lt_asymm h2 h4
        · exact lt_asymm h2 h4
        · exact lt_asymm h1 h3
      have hjU1 : j ∉ U1 := by
        dsimp [U1, Q1, Q3]; simp
      have hjU2 : j ∉ U2 := by
        dsimp [U2, Q2, Q4]; simp
      have hunion : insert j (U1 ∪ U2) = Finset.univ := by
        ext x
        dsimp [U1, U2]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
        by_cases hxj : x = j
        · exact Or.inl hxj
        · right
          rcases lt_or_gt_of_ne hxj with hxl | hxg <;>
            rcases lt_or_gt_of_ne (fun h => hxj (π.injective h)) with hyl | hyg
          · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxl, hyl⟩))
          · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxl, hyg⟩))
          · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxg, hyl⟩))
          · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxg, hyg⟩))
      have hcard_u : 1 + U1.card + U2.card = N := by
        have h1 : (insert j (U1 ∪ U2)).card = N := by rw [hunion]; simp
        rw [Finset.card_insert_of_notMem (by simp [hjU1, hjU2]), Finset.card_union_of_disjoint hdisj12] at h1
        omega
      -- Factor sum over S ∋ j into A ⊆ U1 and B ⊆ U2
      have hfact :
          (∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
            if j ∈ S ∧ ((Q4 π j ∩ S).card : ℤ) - ((Q2 π j ∩ S).card : ℤ) = k then
              (-1 : ℂ) ^ ((N : ℤ) - (S.card : ℤ))
            else 0) =
          (∑ A ∈ U1.powerset, (-1 : ℂ) ^ ((U1.card : ℤ) - (A.card : ℤ))) *
          (∑ B ∈ U2.powerset,
            if ((Q4 π j ∩ B).card : ℤ) - ((Q2 π j ∩ B).card : ℤ) = k then
              (-1 : ℂ) ^ ((U2.card : ℤ) - (B.card : ℤ))
            else 0) := by
        rw [← Finset.sum_filter, Finset.sum_mul_sum]
        have hsum_rhs :
            (∑ A ∈ U1.powerset, ∑ B ∈ U2.powerset,
              (-1 : ℂ) ^ ((U1.card : ℤ) - (A.card : ℤ)) *
                if ((Q4 π j ∩ B).card : ℤ) - ((Q2 π j ∩ B).card : ℤ) = k then
                  (-1 : ℂ) ^ ((U2.card : ℤ) - (B.card : ℤ))
                else 0) =
            ∑ AB ∈ (U1.powerset ×ˢ U2.powerset).filter
                (fun AB => ((Q4 π j ∩ AB.2).card : ℤ) - ((Q2 π j ∩ AB.2).card : ℤ) = k),
              (-1 : ℂ) ^ ((U1.card : ℤ) - (AB.1.card : ℤ)) *
                (-1 : ℂ) ^ ((U2.card : ℤ) - (AB.2.card : ℤ)) := by
          rw [← Finset.sum_product', Finset.sum_filter]
          refine Finset.sum_congr rfl fun AB _ => by split_ifs <;> ring
        rw [hsum_rhs]
        refine Finset.sum_nbij' (fun S => (S ∩ U1, S ∩ U2)) (fun AB => insert j (AB.1 ∪ AB.2)) ?_ ?_ ?_ ?_ ?_
        · intro S hS
          rw [Finset.mem_filter] at hS ⊢
          rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
          have hq4 : Q4 π j ∩ (S ∩ U2) = Q4 π j ∩ S := by
            ext x; simp only [Finset.mem_inter, U2, Finset.mem_union]
            exact ⟨fun ⟨h4, hS, _⟩ => ⟨h4, hS⟩, fun ⟨h4, hS⟩ => ⟨h4, hS, Or.inr h4⟩⟩
          have hq2 : Q2 π j ∩ (S ∩ U2) = Q2 π j ∩ S := by
            ext x; simp only [Finset.mem_inter, U2, Finset.mem_union]
            exact ⟨fun ⟨h2, hS, _⟩ => ⟨h2, hS⟩, fun ⟨h2, hS⟩ => ⟨h2, hS, Or.inl h2⟩⟩
          exact ⟨⟨Finset.inter_subset_right, Finset.inter_subset_right⟩, by rw [hq4, hq2]; exact hS.2.2⟩
        · intro AB hAB
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hAB
          rw [Finset.mem_filter, Finset.mem_powerset]
          have hq4 : Q4 π j ∩ insert j (AB.1 ∪ AB.2) = Q4 π j ∩ AB.2 := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
            constructor
            · rintro ⟨h4, rfl | h1 | h2⟩
              · exact absurd (Finset.mem_union_right _ h4) hjU2
              · exact absurd (Finset.mem_union_right _ h4) (Finset.disjoint_left.mp hdisj12 (hAB.1.1 h1))
              · exact ⟨h4, h2⟩
            · rintro ⟨h4, h2⟩; exact ⟨h4, Or.inr (Or.inr h2)⟩
          have hq2 : Q2 π j ∩ insert j (AB.1 ∪ AB.2) = Q2 π j ∩ AB.2 := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
            constructor
            · rintro ⟨h2, rfl | h1 | h2'⟩
              · exact absurd (Finset.mem_union_left _ h2) hjU2
              · exact absurd (Finset.mem_union_left _ h2) (Finset.disjoint_left.mp hdisj12 (hAB.1.1 h1))
              · exact ⟨h2, h2'⟩
            · rintro ⟨h2, h2'⟩; exact ⟨h2, Or.inr (Or.inr h2')⟩
          exact ⟨Finset.subset_univ _, Finset.mem_insert_self j _, by rw [hq4, hq2]; exact hAB.2⟩
        · intro S hS
          rw [Finset.mem_filter] at hS
          ext x
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter]
          constructor
          · rintro (rfl | ⟨hxS, _⟩ | ⟨hxS, _⟩)
            · exact hS.2.1
            · exact hxS
            · exact hxS
          · intro hxS
            have hxu : x ∈ insert j (U1 ∪ U2) := by rw [hunion]; exact Finset.mem_univ x
            simp only [Finset.mem_insert, Finset.mem_union] at hxu
            rcases hxu with rfl | h1 | h2
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨hxS, h1⟩)
            · exact Or.inr (Or.inr ⟨hxS, h2⟩)
        · intro AB hAB
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hAB
          ext x
          · simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
            constructor
            · rintro ⟨rfl | h1 | h2, hx1⟩
              · exact absurd hx1 hjU1
              · exact h1
              · exact absurd (hAB.1.2 h2) (Finset.disjoint_left.mp hdisj12 hx1)
            · intro h1; exact ⟨Or.inr (Or.inl h1), hAB.1.1 h1⟩
          · simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
            constructor
            · rintro ⟨rfl | h1 | h2, hx2⟩
              · exact absurd hx2 hjU2
              · exact absurd hx2 (Finset.disjoint_left.mp hdisj12 (hAB.1.1 h1))
              · exact h2
            · intro h2; exact ⟨Or.inr (Or.inr h2), hAB.1.2 h2⟩
        · intro S hS
          rw [Finset.mem_filter] at hS
          have hScard : S.card = 1 + (S ∩ U1).card + (S ∩ U2).card := by
            have hseq : S = insert j ((S ∩ U1) ∪ (S ∩ U2)) := by
              ext x
              simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter]
              constructor
              · intro hxS
                have hxu : x ∈ insert j (U1 ∪ U2) := by rw [hunion]; exact Finset.mem_univ x
                simp only [Finset.mem_insert, Finset.mem_union] at hxu
                rcases hxu with rfl | h1 | h2
                · exact Or.inl rfl
                · exact Or.inr (Or.inl ⟨hxS, h1⟩)
                · exact Or.inr (Or.inr ⟨hxS, h2⟩)
              · rintro (rfl | ⟨hxS, _⟩ | ⟨hxS, _⟩)
                · exact hS.2.1
                · exact hxS
                · exact hxS
            have hd : Disjoint (S ∩ U1) (S ∩ U2) :=
              hdisj12.mono Finset.inter_subset_right Finset.inter_subset_right
            have hjnot : j ∉ (S ∩ U1) ∪ (S ∩ U2) := by
              simp only [Finset.mem_union, Finset.mem_inter, not_or, not_and]
              exact ⟨fun _ => hjU1, fun _ => hjU2⟩
            conv_lhs => rw [hseq]
            rw [Finset.card_insert_of_notMem hjnot, Finset.card_union_of_disjoint hd]
            omega
          rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
          congr 1
          dsimp only
          omega
      rw [hfact]
      have hU1_sum : (∑ A ∈ U1.powerset, (-1 : ℂ) ^ ((U1.card : ℤ) - (A.card : ℤ))) =
          if U1 = ∅ then 1 else 0 := by
        have hrew : ∀ A ∈ U1.powerset,
            (-1 : ℂ) ^ ((U1.card : ℤ) - (A.card : ℤ)) = (-1 : ℂ) ^ U1.card * (-1 : ℂ) ^ A.card := by
          intro A _
          rw [← zpow_natCast (-1 : ℂ) U1.card, ← zpow_natCast (-1 : ℂ) A.card,
              ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
          have : (U1.card : ℤ) + (A.card : ℤ) = ((U1.card : ℤ) - (A.card : ℤ)) + 2 * (A.card : ℤ) := by ring
          rw [this, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
          norm_num
        rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, sum_powerset_neg_one_pow]
        by_cases hU1 : U1 = ∅
        · rw [if_pos hU1, hU1, Finset.card_empty, pow_zero, mul_one]
        · rw [if_neg hU1, mul_zero]
      rw [hU1_sum]
      have hssf_iff : j ∈ SSFPos π ↔ U1 = ∅ := by
        dsimp [SSFPos, U1]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.union_eq_empty]
      by_cases hssf : j ∈ SSFPos π
      · rw [if_pos (hssf_iff.mp hssf), one_mul, if_pos hssf]
        have hU1e : U1 = ∅ := hssf_iff.mp hssf
        have hU2card : U2.card = N - 1 := by
          have : U1.card = 0 := by rw [hU1e]; simp
          omega
        have hq1e : Q1 π j = ∅ := (Finset.union_eq_empty.mp hU1e).1
        have hq3e : Q3 π j = ∅ := (Finset.union_eq_empty.mp hU1e).2
        have hdisj24 : Disjoint (Q2 π j) (Q4 π j) := by
          rw [Finset.disjoint_left]
          intro x h2 h4
          dsimp [Q2, Q4] at h2 h4
          rw [Finset.mem_filter] at h2 h4
          exact lt_asymm h2.2.1 h4.2.1
        have hq4_card : (Q4 π j).card = (π j).val := by
          rw [← card_filter_lt_fin (π j)]
          refine Finset.card_bij (fun x _ => π x) ?_ ?_ ?_
          · intro x hx
            dsimp [Q4] at hx; rw [Finset.mem_filter] at hx ⊢
            exact ⟨Finset.mem_univ _, hx.2.2⟩
          · intro x₁ _ x₂ _ h; exact π.injective h
          · intro y hy
            rw [Finset.mem_filter] at hy
            refine ⟨π.symm y, ?_, Equiv.apply_symm_apply π y⟩
            dsimp [Q4]; rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_, by simp [hy.2]⟩
            have hne : π.symm y ≠ j := fun h => ne_of_lt hy.2 (by rw [← h, Equiv.apply_symm_apply])
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exfalso
              have : π.symm y ∈ Q3 π j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by simp [hy.2]⟩
              rw [hq3e] at this; exact Finset.notMem_empty _ this
            · exact hgt
        -- Evaluate sum over B ⊆ U2 with |Q4 ∩ B| - |Q2 ∩ B| = k
        have hsign_const : ∀ B ∈ U2.powerset,
            (if ((Q4 π j ∩ B).card : ℤ) - ((Q2 π j ∩ B).card : ℤ) = k then
              (-1 : ℂ) ^ ((U2.card : ℤ) - (B.card : ℤ))
            else 0) =
            if ((Q4 π j ∩ B).card : ℤ) - ((Q2 π j ∩ B).card : ℤ) = k then
              (-1 : ℂ) ^ ((N : ℤ) - k - 1)
            else 0 := by
          intro B hB
          rw [Finset.mem_powerset] at hB
          split_ifs with hcond
          · have hBsplit : B = (Q2 π j ∩ B) ∪ (Q4 π j ∩ B) := by
              ext x; simp only [Finset.mem_union, Finset.mem_inter]
              constructor
              · intro hxB
                have hxU2 : x ∈ Q2 π j ∪ Q4 π j := hB hxB
                rw [Finset.mem_union] at hxU2
                rcases hxU2 with h2 | h4
                · exact Or.inl ⟨h2, hxB⟩
                · exact Or.inr ⟨h4, hxB⟩
              · rintro (⟨_, hxB⟩ | ⟨_, hxB⟩) <;> exact hxB
            have hBcard : B.card = (Q2 π j ∩ B).card + (Q4 π j ∩ B).card := by
              conv_lhs => rw [hBsplit]
              exact Finset.card_union_of_disjoint
                (hdisj24.mono Finset.inter_subset_left Finset.inter_subset_left)
            have hexp_eq : ((U2.card : ℤ) - (B.card : ℤ)) =
                ((N : ℤ) - k - 1) + 2 * (-((Q2 π j ∩ B).card : ℤ)) := by
              have hNpos : 1 ≤ N := Fin.pos j
              omega
            rw [hexp_eq, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
            norm_num
          · rfl
        rw [Finset.sum_congr rfl hsign_const, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, nsmul_eq_mul, mul_comm]
        congr 1
        -- Bijection from {B ⊆ U2 | |Q4 ∩ B| - |Q2 ∩ B| = k} to powersetCard ((π j).val - k) U2
        have htarget : (((π j).val + 1 : ℤ) - k - 1) = ((π j).val : ℤ) - k := by ring
        rw [htarget]
        by_cases hnonneg : 0 ≤ ((π j).val : ℤ) - k
        · set r := (((π j).val : ℤ) - k).toNat
          have hr_eq : (r : ℤ) = ((π j).val : ℤ) - k := Int.toNat_of_nonneg hnonneg
          have hNpos : 1 ≤ N := Fin.pos j
          have hN1 : ((N : ℤ) - 1) = ((N - 1 : ℕ) : ℤ) := by omega
          rw [← hr_eq, hN1, zChoose_of_nat (N - 1) r, ← hU2card, ← Finset.card_powersetCard r U2]
          norm_cast
          refine Finset.card_bij (fun B _ => (Q2 π j ∩ B) ∪ (Q4 π j \ B)) ?_ ?_ ?_
          · intro B hB
            rw [Finset.mem_filter, Finset.mem_powerset] at hB
            rw [Finset.mem_powersetCard]
            refine ⟨?_, ?_⟩
            · intro x hx
              rw [Finset.mem_union] at hx
              dsimp [U2]; rw [Finset.mem_union]
              rcases hx with h2 | h4
              · exact Or.inl (Finset.mem_inter.mp h2).1
              · exact Or.inr (Finset.mem_sdiff.mp h4).1
            · have hd : Disjoint (Q2 π j ∩ B) (Q4 π j \ B) :=
                hdisj24.mono Finset.inter_subset_left Finset.sdiff_subset
              rw [Finset.card_union_of_disjoint hd]
              have hsdiff : (Q4 π j \ B).card + (Q4 π j ∩ B).card = (Q4 π j).card := by
                rw [Finset.card_sdiff_add_card_inter]
              have hk_eq : ((Q4 π j ∩ B).card : ℤ) - ((Q2 π j ∩ B).card : ℤ) = k := by
                simpa [Int.subNatNat_eq_coe] using hB.2
              omega
          · intro B₁ hB₁ B₂ hB₂ heq
            rw [Finset.mem_filter, Finset.mem_powerset] at hB₁ hB₂
            ext x
            by_cases hx2 : x ∈ Q2 π j
            · have hmem : ∀ B, x ∈ (Q2 π j ∩ B) ∪ (Q4 π j \ B) ↔ x ∈ B := fun B => by
                simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, hx2, true_and,
                  Finset.disjoint_left.mp hdisj24 hx2, false_and, or_false]
              rw [← hmem B₁, ← hmem B₂, heq]
            · by_cases hx4 : x ∈ Q4 π j
              · have hmem : ∀ B, x ∈ (Q2 π j ∩ B) ∪ (Q4 π j \ B) ↔ x ∉ B := fun B => by
                  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, hx2, false_and,
                    false_or, hx4, true_and]
                have hiff : x ∉ B₁ ↔ x ∉ B₂ := by rw [← hmem B₁, ← hmem B₂, heq]
                tauto
              · have hxU2 : x ∉ U2 := by dsimp [U2]; rw [Finset.mem_union]; tauto
                exact ⟨fun h => absurd (hB₁.1 h) hxU2, fun h => absurd (hB₂.1 h) hxU2⟩
          · intro C hC
            rw [Finset.mem_powersetCard] at hC
            let B := (Q2 π j ∩ C) ∪ (Q4 π j \ C)
            refine ⟨B, ?_, ?_⟩
            · rw [Finset.mem_filter, Finset.mem_powerset]
              have hBU2 : B ⊆ U2 := by
                intro x hx
                dsimp [B] at hx; rw [Finset.mem_union] at hx
                dsimp [U2]; rw [Finset.mem_union]
                rcases hx with h2 | h4
                · exact Or.inl (Finset.mem_inter.mp h2).1
                · exact Or.inr (Finset.mem_sdiff.mp h4).1
              have hq2B : Q2 π j ∩ B = Q2 π j ∩ C := by
                ext x; dsimp [B]; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
                constructor
                · rintro ⟨h2, ⟨_, hC'⟩ | ⟨h4, _⟩⟩
                  · exact ⟨h2, hC'⟩
                  · exact absurd h4 (Finset.disjoint_left.mp hdisj24 h2)
                · rintro ⟨h2, hC'⟩; exact ⟨h2, Or.inl ⟨h2, hC'⟩⟩
              have hq4B : Q4 π j ∩ B = Q4 π j \ C := by
                ext x; dsimp [B]; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
                constructor
                · rintro ⟨h4, ⟨h2, _⟩ | ⟨_, hC'⟩⟩
                  · exact absurd h4 (Finset.disjoint_left.mp hdisj24 h2)
                  · exact ⟨h4, hC'⟩
                · rintro ⟨h4, hC'⟩; exact ⟨h4, Or.inr ⟨h4, hC'⟩⟩
              have hCsplit : C = (Q2 π j ∩ C) ∪ (Q4 π j ∩ C) := by
                ext x; simp only [Finset.mem_union, Finset.mem_inter]
                constructor
                · intro hxC
                  have := hC.1 hxC
                  dsimp [U2] at this; rw [Finset.mem_union] at this
                  rcases this with h2 | h4
                  · exact Or.inl ⟨h2, hxC⟩
                  · exact Or.inr ⟨h4, hxC⟩
                · rintro (⟨_, hxC⟩ | ⟨_, hxC⟩) <;> exact hxC
              have hCcard : C.card = (Q2 π j ∩ C).card + (Q4 π j ∩ C).card := by
                conv_lhs => rw [hCsplit]
                exact Finset.card_union_of_disjoint
                  (hdisj24.mono Finset.inter_subset_left Finset.inter_subset_left)
              have hsdiff : (Q4 π j \ C).card + (Q4 π j ∩ C).card = (Q4 π j).card :=
                Finset.card_sdiff_add_card_inter _ _
              have hCcr : C.card = r := hC.2
              refine ⟨hBU2, ?_⟩
              rw [hq4B, hq2B]
              have hsub : ((Q4 π j \ C).card : ℤ) - ((Q2 π j ∩ C).card : ℤ) = k := by omega
              simpa [Int.subNatNat_eq_coe] using hsub
            · ext x
              dsimp [B]
              simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
              constructor
              · rintro (⟨h2, ⟨_, hC'⟩ | ⟨h4, _⟩⟩ | ⟨h4, hnot⟩)
                · exact hC'
                · exact absurd h4 (Finset.disjoint_left.mp hdisj24 h2)
                · by_contra hxC
                  exact hnot (Or.inr ⟨h4, hxC⟩)
              · intro hxC
                have hxU2 := hC.1 hxC
                dsimp [U2] at hxU2; rw [Finset.mem_union] at hxU2
                rcases hxU2 with h2 | h4
                · exact Or.inl ⟨h2, Or.inl ⟨h2, hxC⟩⟩
                · refine Or.inr ⟨h4, ?_⟩
                  rintro (⟨h2, _⟩ | ⟨_, hnot⟩)
                  · exact absurd h4 (Finset.disjoint_left.mp hdisj24 h2)
                  · exact hnot hxC
        · rw [zChoose, if_neg hnonneg]
          have hemp : (U2.powerset.filter fun B => ((Q4 π j ∩ B).card : ℤ) - ((Q2 π j ∩ B).card : ℤ) = k) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro B hB
            rw [Finset.mem_filter] at hB
            have hle : (Q4 π j ∩ B).card ≤ (Q4 π j).card := Finset.card_le_card Finset.inter_subset_left
            omega
          rw [hemp, Finset.card_empty, Nat.cast_zero]
      · rw [if_neg (fun h => hssf (hssf_iff.mpr h)), zero_mul, if_neg hssf]
    rw [Finset.sum_congr rfl (fun j _ => hinner_j j), ← Finset.sum_filter, ← Finset.mul_sum]
    have hfilt : (Finset.univ.filter fun j : Fin N => j ∈ SSFPos π) = SSFPos π := by
      ext j; simp
    rw [hfilt]
  have hf := (prove_claim_2.2 f g).mpr hg ⟨n, τ⟩
  dsimp [f, g, P_inc] at hf
  rw [hf]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun π _ => ?_
  by_cases hle : permLe ⟨m, π⟩ ⟨n, τ⟩
  · rw [if_pos hle]
  · rw [if_neg hle]
    dsimp [permLe] at hle
    have h0 : classicalCount m π n τ = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hle)
    rw [h0]; simp

theorem prove_claim_4 : claim_4 := by
  refine ⟨prove_claim_4_excK, ?_, ?_⟩
  · intro n τ
    have hfix : fixCount τ = excK 0 τ := by
      dsimp [fixCount, excK]
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hfix, prove_claim_4_excK 0 n τ]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun π _ => ?_
    simp only [sub_zero]
  · intro n τ
    have hexc_sum : (excCount τ : ℂ) = ∑ k ∈ Finset.Icc 1 n, (excK (k : ℤ) τ : ℂ) := by
      norm_cast
      dsimp [excCount, excK]
      have hpart : (Finset.univ.filter fun j : Fin n => (Q2 τ j).card < (Q4 τ j).card) =
          (Finset.Icc 1 n).biUnion fun k =>
            Finset.univ.filter fun j : Fin n => ((Q4 τ j).card : ℤ) - ((Q2 τ j).card : ℤ) = (k : ℤ) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
        constructor
        · intro hlt
          refine ⟨(Q4 τ j).card - (Q2 τ j).card, ⟨?_, ?_⟩, ?_⟩
          · omega
          · have hle : (Q4 τ j).card ≤ n := by
              have := Finset.card_le_univ (Q4 τ j); simpa using this
            omega
          · omega
        · rintro ⟨k, ⟨hk1, _⟩, heq⟩; omega
      rw [hpart, Finset.card_biUnion]
      intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro j h1 h2
      rw [Finset.mem_filter] at h1 h2
      have : (k₁ : ℤ) = (k₂ : ℤ) := h1.2.symm.trans h2.2
      exact hne (Int.ofNat.inj this)
    rw [hexc_sum]
    simp_rw [prove_claim_4_excK _ n τ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    -- Show ∑_{k=1}^n (-1)^{m-k-1} C(m-1, x-k-1) = (-1)^{m-2} C(m-2, x-2)
    set x := (π j).val + 1
    have hx_pos : 1 ≤ x := Nat.succ_pos _
    have hx_le : x ≤ m := (π j).isLt
    have hx_cast : (((π j).val : ℤ) + 1) = (x : ℤ) := by simp [x]
    simp_rw [hx_cast]
    by_cases hx1 : x = 1
    · have hzero_lhs : (∑ k ∈ Finset.Icc 1 n,
          (-1 : ℂ) ^ ((m : ℤ) - (k : ℤ) - 1) * zChoose ((m : ℤ) - 1) ((x : ℤ) - (k : ℤ) - 1)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_Icc] at hk
        have hneg : ¬ (0 ≤ (x : ℤ) - (k : ℤ) - 1) := by omega
        rw [zChoose, if_neg hneg, mul_zero]
      have hzero_rhs : (-1 : ℂ) ^ ((m : ℤ) - 2) * zChoose ((m : ℤ) - 2) ((x : ℤ) - 2) = 0 := by
        have hneg : ¬ (0 ≤ (x : ℤ) - 2) := by omega
        rw [zChoose, if_neg hneg, mul_zero]
      rw [hzero_lhs, hzero_rhs]
    · have hx2 : 2 ≤ x := by omega
      have hsplit :
          (∑ k ∈ Finset.Icc 1 n,
            (-1 : ℂ) ^ ((m : ℤ) - (k : ℤ) - 1) * zChoose ((m : ℤ) - 1) ((x : ℤ) - (k : ℤ) - 1)) =
          ∑ r ∈ Finset.range (x - 1),
            (-1 : ℂ) ^ ((m : ℤ) - (x : ℤ) + (r : ℤ)) * zChoose ((m : ℤ) - 1) (r : ℤ) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun k => k ≤ x - 1)]
        have hgt0 : (∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ k ≤ x - 1),
            (-1 : ℂ) ^ ((m : ℤ) - (k : ℤ) - 1) * zChoose ((m : ℤ) - 1) ((x : ℤ) - (k : ℤ) - 1)) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [Finset.mem_filter, Finset.mem_Icc] at hk
          have hneg : ¬ (0 ≤ (x : ℤ) - (k : ℤ) - 1) := by omega
          rw [zChoose, if_neg hneg, mul_zero]
        rw [hgt0, add_zero]
        refine Finset.sum_nbij' (fun k => x - 1 - k) (fun r => x - 1 - r) ?_ ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_filter, Finset.mem_Icc]; omega
        · intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk; omega
        · intro r hr; rw [Finset.mem_range] at hr; omega
        · intro k hk
          rw [Finset.mem_filter, Finset.mem_Icc] at hk
          have h1 : ((x - 1 - k : ℕ) : ℤ) = (x : ℤ) - (k : ℤ) - 1 := by omega
          have h2 : (m : ℤ) - (k : ℤ) - 1 = (m : ℤ) - (x : ℤ) + ((x - 1 - k : ℕ) : ℤ) := by omega
          rw [h2, ← h1]
      rw [hsplit]
      have hfactor :
          (∑ r ∈ Finset.range (x - 1),
            (-1 : ℂ) ^ ((m : ℤ) - (x : ℤ) + (r : ℤ)) * zChoose ((m : ℤ) - 1) (r : ℤ)) =
          (-1 : ℂ) ^ ((m : ℤ) - (x : ℤ)) *
            ∑ r ∈ Finset.range ((x - 2) + 1), (-1 : ℂ) ^ r * zChoose ((m : ℤ) - 1) (r : ℤ) := by
        have hlen : x - 1 = (x - 2) + 1 := by omega
        rw [hlen, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, mul_assoc]
      rw [hfactor, sum_alt_zChoose ((m : ℤ) - 1) (x - 2)]
      have hpow : (-1 : ℂ) ^ ((m : ℤ) - (x : ℤ)) * (-1 : ℂ) ^ (x - 2) = (-1 : ℂ) ^ ((m : ℤ) - 2) := by
        rw [← zpow_natCast (-1 : ℂ) (x - 2), ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
        congr 1; omega
      have hsub1 : ((m : ℤ) - 1) - 1 = (m : ℤ) - 2 := by ring
      have hsub2 : ((x - 2 : ℕ) : ℤ) = (x : ℤ) - 2 := by omega
      rw [← mul_assoc, hpow, hsub1, hsub2]


/-! ## Proofs of Claims 6, 7, and 8 (Andre permutations and Euler numbers) -/

theorem permList_length {n : ℕ} (π : Equiv.Perm (Fin n)) : (permList π).length = n := by
  simp [permList]

theorem permList_getElem {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ) (hi : i < (permList π).length) :
    (permList π)[i] = (π ⟨i, by simpa [permList] using hi⟩).val + 1 := by
  simp [permList]

theorem permList_nodup {n : ℕ} (π : Equiv.Perm (Fin n)) : (permList π).Nodup := by
  rw [permList, List.nodup_ofFn]
  intro i j h
  have hval : (π i).val = (π j).val := Nat.succ.inj h
  exact π.injective (Fin.ext hval)

theorem isAndreList_order_iso {w1 w2 : List ℕ} (hlen : w1.length = w2.length)
    (hord : ∀ i j : Fin w1.length,
      w1[i.val] ≤ w1[j.val] ↔ w2[i.val]'(by omega) ≤ w2[j.val]'(by omega)) :
    isAndreList w1 ↔ isAndreList w2 := by
  have hl : ∀ (i k : Fin w1.length),
      inLam w1 i k ↔ inLam w2 ⟨i.val, by omega⟩ ⟨k.val, by omega⟩ := by
    intro i k
    dsimp [inLam]
    constructor
    · rintro ⟨hki, hall⟩
      refine ⟨hki, fun j hkj hji => ?_⟩
      have h := hall ⟨j.val, by omega⟩ hkj hji
      simpa only [Fin.getElem_fin] using (hord i ⟨j.val, by omega⟩).mp h
    · rintro ⟨hki, hall⟩
      refine ⟨hki, fun j hkj hji => ?_⟩
      have h := hall ⟨j.val, by omega⟩ hkj hji
      simpa only [Fin.getElem_fin] using (hord i j).mpr h
  have hr : ∀ (i k : Fin w1.length),
      inRho w1 i k ↔ inRho w2 ⟨i.val, by omega⟩ ⟨k.val, by omega⟩ := by
    intro i k
    dsimp [inRho]
    constructor
    · rintro ⟨hik, hall⟩
      refine ⟨hik, fun j hij hjk => ?_⟩
      have h := hall ⟨j.val, by omega⟩ hij hjk
      simpa only [Fin.getElem_fin] using (hord i ⟨j.val, by omega⟩).mp h
    · rintro ⟨hik, hall⟩
      refine ⟨hik, fun j hij hjk => ?_⟩
      have h := hall ⟨j.val, by omega⟩ hij hjk
      simpa only [Fin.getElem_fin] using (hord i j).mpr h
  constructor
  · intro h1 i k1 hk1
    let i1 : Fin w1.length := ⟨i.val, by omega⟩
    let k1' : Fin w1.length := ⟨k1.val, by omega⟩
    rcases h1 i1 k1' ((hl i1 k1').mpr hk1) with ⟨k2, hk2, hle⟩
    refine ⟨⟨k2.val, by omega⟩, (hr i1 k2).mp hk2, ?_⟩
    simpa only [Fin.getElem_fin] using (hord k1' k2).mp hle
  · intro h2 i k1 hk1
    rcases h2 ⟨i.val, by omega⟩ ⟨k1.val, by omega⟩ ((hl i k1).mp hk1) with ⟨k2, hk2, hle⟩
    let k2' : Fin w1.length := ⟨k2.val, by omega⟩
    refine ⟨k2', (hr i k2').mpr hk2, ?_⟩
    simpa only [Fin.getElem_fin] using (hord k1 k2').mpr hle

theorem isAndreList_last_max {w : List ℕ} (hnodup : w.Nodup) (hw : 0 < w.length)
    (hA : isAndreList w) : ∀ j : Fin w.length, w[j.val] ≤ w[w.length - 1] := by
  have huniv : (Finset.univ : Finset (Fin w.length)).Nonempty :=
    ⟨⟨0, hw⟩, Finset.mem_univ _⟩
  obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin w.length))
    (fun j => w[j.val]) huniv
  by_cases hm_last : m.val = w.length - 1
  · intro j
    have h1 := hm_max j (Finset.mem_univ j)
    have h2 : w[m.val] = w[w.length - 1] := by congr 1
    omega
  · exfalso
    have hmlt : m.val < w.length - 1 := by have := m.isLt; omega
    let T : Finset (Fin w.length) := Finset.univ.filter fun j => m.val < j.val
    have hTne : T.Nonempty := by
      refine ⟨⟨w.length - 1, by omega⟩, ?_⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hmlt
    obtain ⟨i, hiT, hi_min⟩ := Finset.exists_min_image T (fun j => w[j.val]) hTne
    rw [Finset.mem_filter] at hiT
    have hlam : inLam w i m := by
      refine ⟨hiT.2, fun j hmj hji => ?_⟩
      by_cases hjm : j.val = m.val
      · have heq : j = m := Fin.ext hjm
        rw [heq]
        simpa only [Fin.getElem_fin] using hm_max i (Finset.mem_univ i)
      · have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
        simpa only [Fin.getElem_fin] using hi_min j hjT
    obtain ⟨k2, hk2_rho, hk2_ge⟩ := hA i m hlam
    have hk2_le : w[k2.val] ≤ w[m.val] := hm_max k2 (Finset.mem_univ k2)
    have hk2_ge' : w[m.val] ≤ w[k2.val] := hk2_ge
    have heq_val : w[k2.val] = w[m.val] := le_antisymm hk2_le hk2_ge'
    have heq_idx : k2.val = m.val := (List.Nodup.getElem_inj_iff hnodup).mp heq_val
    have hlt : m.val < k2.val := lt_trans hiT.2 hk2_rho.1
    omega

theorem isAndreList_split_min {w : List ℕ} (hnodup : w.Nodup) (hw : 0 < w.length)
    (hmax : ∀ j : Fin w.length, w[j.val] ≤ w[w.length - 1])
    (p : Fin w.length) (hmin : ∀ j : Fin w.length, w[p.val] ≤ w[j.val]) :
    isAndreList w ↔
      isAndreList (w.take p.val) ∧ isAndreList (w.drop (p.val + 1)) := by
  have hp_lt_len : p.val < w.length := p.isLt
  have hlenL : (w.take p.val).length = p.val := by rw [List.length_take]; omega
  have hlenR : (w.drop (p.val + 1)).length = w.length - (p.val + 1) := by rw [List.length_drop]
  have hmin_lt : ∀ j : Fin w.length, j.val ≠ p.val → w[p.val] < w[j.val] := by
    intro j hne
    have hle := hmin j
    have hne_val : w[p.val] ≠ w[j.val] := by
      intro heq
      exact hne ((List.Nodup.getElem_inj_iff hnodup).mp heq).symm
    omega
  constructor
  · intro hA
    constructor
    · intro i k1 hk1
      have hi_lt : i.val < p.val := by have := i.isLt; omega
      have hk1_lt : k1.val < p.val := by have := k1.isLt; omega
      have hiw : i.val < w.length := by omega
      have hk1w : k1.val < w.length := by omega
      have hlam : inLam w ⟨i.val, hiw⟩ ⟨k1.val, hk1w⟩ := by
        refine ⟨hk1.1, fun j hkj hji => ?_⟩
        dsimp only at hkj hji
        have hjL : j.val < (w.take p.val).length := by omega
        have h := hk1.2 ⟨j.val, hjL⟩ hkj hji
        simpa [Fin.getElem_fin, List.getElem_take] using h
      obtain ⟨k2, hk2_rho, hk2_ge⟩ := hA ⟨i.val, hiw⟩ ⟨k1.val, hk1w⟩ hlam
      have hk2_lt : k2.val < p.val := by
        by_contra hge
        have hple : p.val ≤ k2.val := by omega
        have hle : w[i.val] ≤ w[p.val] := hk2_rho.2 p (by dsimp only; exact hi_lt) hple
        have hlt : w[p.val] < w[i.val] := hmin_lt ⟨i.val, hiw⟩ (by dsimp only; omega)
        omega
      refine ⟨⟨k2.val, by omega⟩, ⟨hk2_rho.1, fun j hij hjk => ?_⟩, ?_⟩
      · dsimp only at hij hjk
        have h := hk2_rho.2 ⟨j.val, by have := j.isLt; omega⟩ hij hjk
        simpa [Fin.getElem_fin, List.getElem_take] using h
      · simpa [Fin.getElem_fin, List.getElem_take] using hk2_ge
    · intro i k1 hk1
      have hi_lt : i.val < w.length - (p.val + 1) := by have := i.isLt; omega
      have hk1_lt : k1.val < w.length - (p.val + 1) := by have := k1.isLt; omega
      have hk1i : k1.val < i.val := hk1.1
      have hiw : p.val + 1 + i.val < w.length := by omega
      have hk1w : p.val + 1 + k1.val < w.length := by omega
      have hlam : inLam w ⟨p.val + 1 + i.val, hiw⟩ ⟨p.val + 1 + k1.val, hk1w⟩ := by
        refine ⟨by dsimp only; omega, fun j hkj hji => ?_⟩
        dsimp only at hkj hji
        have hjR : j.val - (p.val + 1) < (w.drop (p.val + 1)).length := by omega
        have h := hk1.2 ⟨j.val - (p.val + 1), hjR⟩ (by dsimp only; omega) (by dsimp only; omega)
        have hidx : p.val + 1 + (j.val - (p.val + 1)) = j.val := by omega
        simpa [Fin.getElem_fin, List.getElem_drop, hidx] using h
      obtain ⟨k2, hk2_rho, hk2_ge⟩ := hA ⟨p.val + 1 + i.val, hiw⟩ ⟨p.val + 1 + k1.val, hk1w⟩ hlam
      have hik2 : p.val + 1 + i.val < k2.val := hk2_rho.1
      have hk2_lt : k2.val < w.length := k2.isLt
      have hk2R : k2.val - (p.val + 1) < (w.drop (p.val + 1)).length := by omega
      have hk2_eq : p.val + 1 + (k2.val - (p.val + 1)) = k2.val := by omega
      refine ⟨⟨k2.val - (p.val + 1), hk2R⟩, ⟨by dsimp only; omega, fun j hij hjk => ?_⟩, ?_⟩
      · dsimp only at hij hjk
        have hj_lt : j.val < w.length - (p.val + 1) := by have := j.isLt; omega
        have h := hk2_rho.2 ⟨p.val + 1 + j.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        simpa [Fin.getElem_fin, List.getElem_drop] using h
      · simpa [Fin.getElem_fin, List.getElem_drop, hk2_eq] using hk2_ge
  · rintro ⟨hL, hR⟩ i k1 hk1
    have hk1i : k1.val < i.val := hk1.1
    have hi_len : i.val < w.length := i.isLt
    rcases lt_trichotomy i.val p.val with hip | hip | hip
    · have hiL : i.val < (w.take p.val).length := by omega
      have hk1L : k1.val < (w.take p.val).length := by omega
      have hlamL : inLam (w.take p.val) ⟨i.val, hiL⟩ ⟨k1.val, hk1L⟩ := by
        refine ⟨hk1i, fun j hkj hji => ?_⟩
        dsimp only at hkj hji
        have h := hk1.2 ⟨j.val, by have := j.isLt; omega⟩ hkj hji
        simpa [Fin.getElem_fin, List.getElem_take] using h
      obtain ⟨k2, hk2_rho, hk2_ge⟩ := hL ⟨i.val, hiL⟩ ⟨k1.val, hk1L⟩ hlamL
      have hk2_lt : k2.val < p.val := by have := k2.isLt; omega
      refine ⟨⟨k2.val, by omega⟩, ⟨hk2_rho.1, fun j hij hjk => ?_⟩, ?_⟩
      · dsimp only at hij hjk
        have h := hk2_rho.2 ⟨j.val, by omega⟩ hij hjk
        simpa [Fin.getElem_fin, List.getElem_take] using h
      · simpa [Fin.getElem_fin, List.getElem_take] using hk2_ge
    · have hlt_last : p.val < w.length - 1 := by
        by_contra hge
        have hpeq : p.val = w.length - 1 := by omega
        have hk1_le : w[k1.val] ≤ w[w.length - 1] := hmax k1
        have hp_lt : w[p.val] < w[k1.val] := hmin_lt k1 (by omega)
        have hpeq_val : w[p.val] = w[w.length - 1] := by congr 1
        omega
      refine ⟨⟨w.length - 1, by omega⟩, ⟨by dsimp only; omega, fun j _ _ => ?_⟩, ?_⟩
      · have h1 : w[i.val] = w[p.val] := by congr 1
        change w[i.val] ≤ w[j.val]
        rw [h1]
        exact hmin j
      · simpa only [Fin.getElem_fin] using hmax k1
    · have hk1_gt : p.val < k1.val := by
        by_contra hle
        have h1 : w[i.val] ≤ w[p.val] := hk1.2 p (by omega) hip
        have h2 := hmin_lt i (by omega)
        omega
      have hiR : i.val - (p.val + 1) < (w.drop (p.val + 1)).length := by omega
      have hk1R : k1.val - (p.val + 1) < (w.drop (p.val + 1)).length := by omega
      have hlamR : inLam (w.drop (p.val + 1)) ⟨i.val - (p.val + 1), hiR⟩ ⟨k1.val - (p.val + 1), hk1R⟩ := by
        refine ⟨by dsimp only; omega, fun j hkj hji => ?_⟩
        dsimp only at hkj hji
        have hj_lt : j.val < w.length - (p.val + 1) := by have := j.isLt; omega
        have h := hk1.2 ⟨p.val + 1 + j.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        have hi_eq : p.val + 1 + (i.val - (p.val + 1)) = i.val := by omega
        simpa [Fin.getElem_fin, List.getElem_drop, hi_eq] using h
      obtain ⟨k2, hk2_rho, hk2_ge⟩ := hR ⟨i.val - (p.val + 1), hiR⟩ ⟨k1.val - (p.val + 1), hk1R⟩ hlamR
      have hk2_lt : k2.val < w.length - (p.val + 1) := by have := k2.isLt; omega
      have hik2 : i.val - (p.val + 1) < k2.val := hk2_rho.1
      have hk1_eq : p.val + 1 + (k1.val - (p.val + 1)) = k1.val := by omega
      refine ⟨⟨p.val + 1 + k2.val, by omega⟩, ⟨by dsimp only; omega, fun j hij hjk => ?_⟩, ?_⟩
      · dsimp only at hij hjk
        have hjR : j.val - (p.val + 1) < (w.drop (p.val + 1)).length := by have := j.isLt; omega
        have h := hk2_rho.2 ⟨j.val - (p.val + 1), hjR⟩ (by dsimp only; omega) (by dsimp only; omega)
        have hi_eq : p.val + 1 + (i.val - (p.val + 1)) = i.val := by omega
        have hj_eq : p.val + 1 + (j.val - (p.val + 1)) = j.val := by omega
        simpa [Fin.getElem_fin, List.getElem_drop, hi_eq, hj_eq] using h
      · simpa [Fin.getElem_fin, List.getElem_drop, hk1_eq] using hk2_ge

theorem prove_claim_6 : claim_6 := by
  intro n hn π hlast
  dsimp only [isAndrePerm]
  have hw : 0 < (permList π).length := by rw [permList_length]; omega
  have hmax : ∀ j : Fin (permList π).length, (permList π)[j.val] ≤ (permList π)[(permList π).length - 1] := by
    intro j
    rw [permList_getElem, permList_getElem]
    have h1 : (π ⟨(permList π).length - 1, by rw [permList_length]; omega⟩).val = n - 1 := by
      have : (⟨(permList π).length - 1, by rw [permList_length]; omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
        Fin.ext (by simp [permList_length])
      rw [this, hlast]
    have h2 := (π ⟨j.val, by simpa [permList_length] using j.isLt⟩).isLt
    omega
  let p : Fin (permList π).length := ⟨(π.symm ⟨0, by omega⟩).val, by rw [permList_length]; exact (π.symm _).isLt⟩
  have hmin : ∀ j : Fin (permList π).length, (permList π)[p.val] ≤ (permList π)[j.val] := by
    intro j
    rw [permList_getElem, permList_getElem]
    have hp : (π ⟨p.val, by simpa [permList_length] using p.isLt⟩).val = 0 := by
      have : (⟨p.val, by simpa [permList_length] using p.isLt⟩ : Fin n) = π.symm ⟨0, by omega⟩ :=
        Fin.ext rfl
      rw [this, Equiv.apply_symm_apply]
    omega
  exact isAndreList_split_min (permList_nodup π) hw hmax p hmin

/-- Occurrence of the mesh pattern Andre = (321, {(1,0),(1,3),(2,0),(2,3)}) in a list. -/
def hasAndrePat (w : List ℕ) : Prop :=
  ∃ a b c : Fin w.length,
    a.val < b.val ∧ b.val < c.val ∧ w[c.val] < w[b.val] ∧ w[b.val] < w[a.val] ∧
    ∀ x : Fin w.length, a.val < x.val → x.val < c.val → w[c.val] ≤ w[x.val] ∧ w[x.val] ≤ w[a.val]

/-- Occurrence of the last-letter pattern (21, {(2,0),(2,1),(2,2)}) in a list. -/
def hasLastPat (w : List ℕ) : Prop :=
  ∃ _ : 0 < w.length, ∃ i : Fin w.length, i.val < w.length - 1 ∧ w[w.length - 1] < w[i.val]

theorem isAndreList_iff_not_pat_aux :
    ∀ m : ℕ, ∀ w : List ℕ, w.length = m → w.Nodup →
      (isAndreList w ↔ ¬ hasAndrePat w ∧ ¬ hasLastPat w) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro w hwlen hnodup
    by_cases h0 : m = 0
    · subst h0
      constructor
      · intro _
        constructor
        · rintro ⟨a, _⟩; have := a.isLt; omega
        · rintro ⟨hpos, _⟩; omega
      · intro _ i _ _
        have := i.isLt; omega
    · have hw : 0 < w.length := by omega
      have hlast_iff : (∀ j : Fin w.length, w[j.val] ≤ w[w.length - 1]) ↔ ¬ hasLastPat w := by
        constructor
        · intro hall ⟨_, i, _, hlt⟩
          have := hall i; omega
        · intro hnot j
          have hj_lt : j.val < w.length := j.isLt
          by_contra hlt
          by_cases hjeq : j.val = w.length - 1
          · have : w[j.val] = w[w.length - 1] := by congr 1
            omega
          · exact hnot ⟨hw, j, by omega, by omega⟩
      by_cases hmax : ∀ j : Fin w.length, w[j.val] ≤ w[w.length - 1]
      · have hnotLast : ¬ hasLastPat w := hlast_iff.mp hmax
        have huniv : (Finset.univ : Finset (Fin w.length)).Nonempty := ⟨⟨0, hw⟩, Finset.mem_univ _⟩
        obtain ⟨p, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin w.length))
          (fun j => w[j.val]) huniv
        have hp_lt_len : p.val < w.length := p.isLt
        have hmin' : ∀ j : Fin w.length, w[p.val] ≤ w[j.val] := fun j => hmin j (Finset.mem_univ j)
        have hmin_lt : ∀ j : Fin w.length, j.val ≠ p.val → w[p.val] < w[j.val] := by
          intro j hne
          have hle := hmin' j
          have hne_val : w[p.val] ≠ w[j.val] := fun heq =>
            hne ((List.Nodup.getElem_inj_iff hnodup).mp heq).symm
          omega
        set L := w.take p.val
        set R := w.drop (p.val + 1)
        have hlenL : L.length = p.val := by dsimp [L]; rw [List.length_take]; omega
        have hlenR : R.length = w.length - (p.val + 1) := by dsimp [R]; rw [List.length_drop]
        have hnodupL : L.Nodup := hnodup.take
        have hnodupR : R.Nodup := hnodup.sublist (List.drop_sublist _ _)
        have ihL := ih L.length (by omega) L rfl hnodupL
        have ihR := ih R.length (by omega) R rfl hnodupR
        rw [isAndreList_split_min hnodup hw hmax p hmin', ihL, ihR]
        suffices hpat : hasAndrePat w ↔ (hasAndrePat L ∨ hasLastPat L) ∨ (hasAndrePat R ∨ hasLastPat R) by
          tauto
        constructor
        · rintro ⟨a, b, c, hab, hbc, hcb, hba, hbox⟩
          have ha_lt := a.isLt; have hb_lt := b.isLt; have hc_lt := c.isLt
          have hpa : p.val ≠ a.val := by
            intro h; have := hmin' c; have : w[p.val] = w[a.val] := by simp [h]
            omega
          have hpb : p.val ≠ b.val := by
            intro h; have := hmin' c; have : w[p.val] = w[b.val] := by simp [h]
            omega
          have hpnotmid : ¬ (a.val < p.val ∧ p.val < c.val) := by
            rintro ⟨hap, hpc⟩
            have h1 := (hbox p hap hpc).1
            have h2 := hmin_lt c (by omega)
            omega
          by_cases hcp : c.val < p.val
          · left; left
            refine ⟨⟨a.val, by omega⟩, ⟨b.val, by omega⟩, ⟨c.val, by omega⟩, hab, hbc, ?_, ?_, ?_⟩
            · simpa [L, List.getElem_take] using hcb
            · simpa [L, List.getElem_take] using hba
            · intro x hax hxc
              dsimp only at hax hxc
              have hx_lt := x.isLt
              have h := hbox ⟨x.val, by omega⟩ hax hxc
              simpa [L, List.getElem_take] using h
          · by_cases hpc : c.val = p.val
            · left; right
              have hLpos : 0 < L.length := by omega
              refine ⟨hLpos, ⟨a.val, by omega⟩, by dsimp only; omega, ?_⟩
              by_cases hb_last : b.val = p.val - 1
              · have h1 : L[L.length - 1] = w[b.val] := by
                  have hidx : L.length - 1 = b.val := by omega
                  simp [L, List.getElem_take, hidx, hb_last]
                have h2 : L[a.val]'(by omega) = w[a.val] := by simp [L, List.getElem_take]
                dsimp only; rw [h1, h2]; exact hba
              · have hax : a.val < p.val - 1 := by omega
                have hxc : p.val - 1 < c.val := by omega
                have hle : w[p.val - 1] ≤ w[a.val] := (hbox ⟨p.val - 1, by omega⟩ hax hxc).2
                have hne_val : w[p.val - 1] ≠ w[a.val] := fun heq =>
                  (by omega : p.val - 1 ≠ a.val) ((List.Nodup.getElem_inj_iff hnodup).mp heq)
                have h1 : L[L.length - 1] = w[p.val - 1] := by
                  have hidx : L.length - 1 = p.val - 1 := by omega
                  simp [L, List.getElem_take, hidx]
                have h2 : L[a.val]'(by omega) = w[a.val] := by simp [L, List.getElem_take]
                dsimp only; rw [h1, h2]; omega
            · right; left
              have hpa_lt : p.val < a.val := by omega
              refine ⟨⟨a.val - (p.val + 1), by omega⟩, ⟨b.val - (p.val + 1), by omega⟩,
                ⟨c.val - (p.val + 1), by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_, ?_, ?_⟩
              · have hb' : p.val + 1 + (b.val - (p.val + 1)) = b.val := by omega
                have hc' : p.val + 1 + (c.val - (p.val + 1)) = c.val := by omega
                simpa [R, List.getElem_drop, hb', hc'] using hcb
              · have ha' : p.val + 1 + (a.val - (p.val + 1)) = a.val := by omega
                have hb' : p.val + 1 + (b.val - (p.val + 1)) = b.val := by omega
                simpa [R, List.getElem_drop, ha', hb'] using hba
              · intro x hax hxc
                dsimp only at hax hxc
                have hx_lt := x.isLt
                have hx := hbox ⟨p.val + 1 + x.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
                have ha' : p.val + 1 + (a.val - (p.val + 1)) = a.val := by omega
                have hc' : p.val + 1 + (c.val - (p.val + 1)) = c.val := by omega
                simpa [R, List.getElem_drop, ha', hc'] using hx
        · rintro ((hAL | hLL) | (hAR | hLR))
          · rcases hAL with ⟨a, b, c, hab, hbc, hcb, hba, hbox⟩
            have ha_lt := a.isLt; have hb_lt := b.isLt; have hc_lt := c.isLt
            refine ⟨⟨a.val, by omega⟩, ⟨b.val, by omega⟩, ⟨c.val, by omega⟩, hab, hbc, ?_, ?_, ?_⟩
            · simpa [L, List.getElem_take] using hcb
            · simpa [L, List.getElem_take] using hba
            · intro x hax hxc
              dsimp only at hax hxc
              have h := hbox ⟨x.val, by omega⟩ hax hxc
              simpa [L, List.getElem_take] using h
          · rcases hLL with ⟨hLpos, i, hilt, hlt⟩
            have hLne : (Finset.univ : Finset (Fin L.length)).Nonempty := ⟨⟨0, hLpos⟩, Finset.mem_univ _⟩
            obtain ⟨a, _, ha_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin L.length))
              (fun j => L[j.val]) hLne
            have ha_lt := a.isLt
            have halast : a.val < p.val - 1 := by
              have h1 := ha_max i (Finset.mem_univ i)
              by_contra hge
              have haeq : a.val = L.length - 1 := by omega
              have : L[a.val] = L[L.length - 1] := by congr 1
              omega
            refine ⟨⟨a.val, by omega⟩, ⟨p.val - 1, by omega⟩, p, halast, by dsimp only; omega, ?_, ?_, ?_⟩
            · exact hmin_lt ⟨p.val - 1, by omega⟩ (by dsimp only; omega)
            · have h1 := ha_max i (Finset.mem_univ i)
              have h2 : L[L.length - 1] = w[p.val - 1] := by
                have hidx : L.length - 1 = p.val - 1 := by omega
                simp [L, List.getElem_take, hidx]
              have h3 : L[a.val] = w[a.val] := by simp [L, List.getElem_take]
              dsimp only; omega
            · intro x hax hxp
              dsimp only at hax hxp
              refine ⟨hmin' x, ?_⟩
              have h1 := ha_max ⟨x.val, by omega⟩ (Finset.mem_univ _)
              simpa [L, List.getElem_take] using h1
          · rcases hAR with ⟨a, b, c, hab, hbc, hcb, hba, hbox⟩
            have ha_lt := a.isLt; have hb_lt := b.isLt; have hc_lt := c.isLt
            refine ⟨⟨p.val + 1 + a.val, by omega⟩, ⟨p.val + 1 + b.val, by omega⟩,
              ⟨p.val + 1 + c.val, by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_, ?_, ?_⟩
            · simpa [R, List.getElem_drop] using hcb
            · simpa [R, List.getElem_drop] using hba
            · intro x hax hxc
              dsimp only at hax hxc
              have hx_lt := x.isLt
              have h := hbox ⟨x.val - (p.val + 1), by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
              have hx' : p.val + 1 + (x.val - (p.val + 1)) = x.val := by omega
              simpa [R, List.getElem_drop, hx'] using h
          · exfalso
            rcases hLR with ⟨hRpos, i, _, hlt⟩
            have hi_lt := i.isLt
            have h1 : R[R.length - 1] = w[w.length - 1] := by
              have hidx : p.val + 1 + (w.length - (p.val + 1) - 1) = w.length - 1 := by omega
              simp [R, List.getElem_drop, hidx]
            have h2 : R[i.val] = w[p.val + 1 + i.val] := by simp [R, List.getElem_drop]
            have h3 : w[p.val + 1 + i.val] ≤ w[w.length - 1] := hmax ⟨p.val + 1 + i.val, by omega⟩
            omega
      · constructor
        · intro hA; exact absurd (isAndreList_last_max hnodup hw hA) hmax
        · rintro ⟨_, hnotLast⟩; exact absurd (hlast_iff.mpr hnotLast) hmax

theorem isAndreList_iff_not_pat {w : List ℕ} (hnodup : w.Nodup) :
    isAndreList w ↔ ¬ hasAndrePat w ∧ ¬ hasLastPat w :=
  isAndreList_iff_not_pat_aux w.length w rfl hnodup

theorem boxCoord_fin_card2 {n : ℕ} (S : Finset (Fin n)) (hcard : S.card = 2)
    (a b : Fin n) (hab : a < b) (hS : S = {a, b}) (x : Fin n) :
    (boxCoord S hcard x).val = 2 ↔ b < x := by
  dsimp [boxCoord]
  rw [hS]
  have hne : a ≠ b := ne_of_lt hab
  constructor
  · intro h
    by_contra hle
    have hnot : b ∉ ({a, b} : Finset (Fin n)).filter (· < x) := by
      simp [Finset.mem_filter]; omega
    have hsub : ({a, b} : Finset (Fin n)).filter (· < x) ⊆ {a} := by
      intro z hz
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_singleton]
      rcases hz.1 with rfl | rfl
      · rfl
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self z), hz.2⟩) hnot
    have hle1 : (({a, b} : Finset (Fin n)).filter (· < x)).card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    omega
  · intro hbx
    have hall : ({a, b} : Finset (Fin n)).filter (· < x) = {a, b} := by
      rw [Finset.filter_eq_self]
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact lt_trans hab hbx
      · exact hbx
    rw [hall, Finset.card_pair hne]

theorem meshCount_lastPat_eq_zero_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    meshCount 2 pat21 lastPatR n π = 0 ↔ ¬ hasLastPat (permList π) := by
  rw [meshCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro hemp ⟨hpos, i, hilt, hlt⟩
    have hn : 0 < n := by rw [permList_length] at hpos; exact hpos
    have hilt' : i.val < n - 1 := by simpa [permList_length] using hilt
    let a : Fin n := ⟨i.val, by omega⟩
    let b : Fin n := ⟨n - 1, by omega⟩
    have hab : a < b := hilt'
    let S : Finset (Fin n) := {a, b}
    have hcard : S.card = 2 := Finset.card_pair (ne_of_lt hab)
    have hemb0 : S.orderEmbOfFin hcard 0 = a := by
      have h0 := Finset.orderEmbOfFin_mem S hcard 0
      have h1 := Finset.orderEmbOfFin_mem S hcard 1
      have hlt01 : S.orderEmbOfFin hcard 0 < S.orderEmbOfFin hcard 1 :=
        (S.orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 2) < 1)
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at h0 h1
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · rw [h0, h1] at hlt01; exact absurd hlt01 (lt_irrefl _)
      · exact h0
      · rw [h0, h1] at hlt01; exact absurd (lt_trans hab hlt01) (lt_irrefl _)
      · rw [h0, h1] at hlt01; exact absurd hlt01 (lt_irrefl _)
    have hemb1 : S.orderEmbOfFin hcard 1 = b := by
      have h1 := Finset.orderEmbOfFin_mem S hcard 1
      have hlt01 : S.orderEmbOfFin hcard 0 < S.orderEmbOfFin hcard 1 :=
        (S.orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 2) < 1)
      rw [hemb0] at hlt01
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h1 | h1
      · rw [h1] at hlt01; exact absurd hlt01 (lt_irrefl _)
      · exact h1
    have hpi_lt : π b < π a := by
      rw [permList_getElem, permList_getElem] at hlt
      have hb_eq : (⟨(permList π).length - 1, by rw [permList_length]; omega⟩ : Fin n) = b :=
        Fin.ext (by simp [b, permList_length])
      have ha_eq : (⟨i.val, by simpa [permList_length] using i.isLt⟩ : Fin n) = a := Fin.ext rfl
      rw [hb_eq, ha_eq] at hlt
      exact Fin.lt_def.mpr (by omega)
    have hmem : S ∈ meshOccs 2 pat21 lastPatR n π := by
      dsimp [meshOccs]
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, hcard⟩, hcard, ?_, ?_⟩
      · intro p q
        fin_cases p <;> fin_cases q
        · simp [hemb0, pat21]
        · simp only [Fin.zero_eta, Fin.mk_one, hemb0, hemb1, pat21, Equiv.swap_apply_left,
            Equiv.swap_apply_right]
          exact ⟨fun h => absurd (lt_trans h hpi_lt) (lt_irrefl _), fun h => absurd h (by decide)⟩
        · simp [hemb0, hemb1, pat21, hpi_lt]
        · simp [hemb1, pat21]
      · intro x _ hbox
        have hx2 : (boxCoord S hcard x).val = 2 := by
          simp only [lastPatR, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hbox
          rcases hbox with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
        have hbx : b < x := (boxCoord_fin_card2 S hcard a b hab rfl x).mp hx2
        have := x.isLt
        have : b.val = n - 1 := rfl
        omega
    exact hemp S hmem
  · intro hnot S hS
    dsimp [meshOccs] at hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    rcases hS.2 with ⟨hcard, hord, hbox⟩
    let a := S.orderEmbOfFin hcard 0
    let b := S.orderEmbOfFin hcard 1
    have hab : a < b := (S.orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 2) < 1)
    have hS_eq : S = {a, b} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.orderEmbOfFin_mem S hcard 0
        · exact Finset.orderEmbOfFin_mem S hcard 1
      · rw [hcard, Finset.card_pair (ne_of_lt hab)]
    have hpi_lt : π b < π a := (hord 1 0).mpr (by decide : pat21 1 < pat21 0)
    have hb_last : b.val = n - 1 := by
      by_contra hne
      have hb_islt := b.isLt
      have hblt : b.val < n - 1 := by omega
      let x : Fin n := ⟨n - 1, by omega⟩
      have hxnot : x ∉ S := by
        rw [hS_eq, Finset.mem_insert, Finset.mem_singleton]
        rintro (hx | hx)
        · have hv := congrArg Fin.val hx; change a.val < b.val at hab; change n - 1 = a.val at hv; omega
        · have hv := congrArg Fin.val hx; change n - 1 = b.val at hv; omega
      have hx2 : boxCoord S hcard x = 2 := by
        apply Fin.ext
        exact (boxCoord_fin_card2 S hcard a b hab hS_eq x).mpr (by change b.val < n - 1; exact hblt)
      have hmemR : (boxCoord S hcard x,
          boxCoord (S.image π) (by rw [Finset.card_image_of_injective S π.injective, hcard]) (π x)) ∈ lastPatR := by
        rw [hx2]
        generalize boxCoord (S.image π) (by rw [Finset.card_image_of_injective S π.injective, hcard]) (π x) = y
        fin_cases y <;> decide
      exact hbox x hxnot hmemR
    have hn : 0 < n := by have := b.isLt; omega
    apply hnot
    refine ⟨by rw [permList_length]; exact hn, ⟨a.val, by rw [permList_length]; exact a.isLt⟩,
      by simp only [permList_length]; change a.val < b.val at hab; omega, ?_⟩
    rw [permList_getElem, permList_getElem]
    have hb_eq : (⟨(permList π).length - 1, by rw [permList_length]; omega⟩ : Fin n) = b :=
      Fin.ext (by simp [permList_length, hb_last])
    have ha_eq : (⟨a.val, a.isLt⟩ : Fin n) = a := Fin.ext rfl
    rw [hb_eq, ha_eq]
    exact Nat.add_lt_add_right hpi_lt 1

theorem boxCoord_fin_card3 {n : ℕ} (S : Finset (Fin n)) (hcard : S.card = 3)
    (a b c : Fin n) (hab : a < b) (hbc : b < c) (hS : S = {a, b, c}) (x : Fin n) :
    ((boxCoord S hcard x).val = 0 ↔ x ≤ a) ∧
    ((boxCoord S hcard x).val = 3 ↔ c < x) ∧
    (((boxCoord S hcard x).val = 1 ∨ (boxCoord S hcard x).val = 2) ↔ a < x ∧ x ≤ c) := by
  have hac : a < c := lt_trans hab hbc
  have h1 : S.filter (· < x) = ({a, b, c} : Finset (Fin n)).filter (· < x) := by rw [hS]
  have hcard3 : ({a, b, c} : Finset (Fin n)).card = 3 := by rw [← hS, hcard]
  dsimp [boxCoord]
  rw [h1]
  have hle0 : (({a, b, c} : Finset (Fin n)).filter (· < x)).card = 0 ↔ x ≤ a := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro h
      by_contra hlt
      exact h a (Finset.mem_filter.mpr ⟨by simp, by omega⟩)
    · intro hxa z hz
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz.1 with rfl | rfl | rfl
      · exact absurd hz.2 (not_lt.mpr hxa)
      · exact absurd (lt_trans hab hz.2) (not_lt.mpr hxa)
      · exact absurd (lt_trans hac hz.2) (not_lt.mpr hxa)
  have hge3 : (({a, b, c} : Finset (Fin n)).filter (· < x)).card = 3 ↔ c < x := by
    constructor
    · intro h3
      have heq : ({a, b, c} : Finset (Fin n)).filter (· < x) = {a, b, c} :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      have hc : c ∈ ({a, b, c} : Finset (Fin n)).filter (· < x) := by rw [heq]; simp
      exact (Finset.mem_filter.mp hc).2
    · intro hcx
      have heq : ({a, b, c} : Finset (Fin n)).filter (· < x) = {a, b, c} := by
        rw [Finset.filter_eq_self]
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact lt_trans hac hcx
        · exact lt_trans hbc hcx
        · exact hcx
      rw [heq, hcard3]
  have hle_all : (({a, b, c} : Finset (Fin n)).filter (· < x)).card ≤ 3 := by
    calc (({a, b, c} : Finset (Fin n)).filter (· < x)).card
        ≤ ({a, b, c} : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = 3 := hcard3
  refine ⟨hle0, hge3, ?_⟩
  constructor
  · intro h12
    have hne0 : (({a, b, c} : Finset (Fin n)).filter (· < x)).card ≠ 0 := by omega
    have hne3 : (({a, b, c} : Finset (Fin n)).filter (· < x)).card ≠ 3 := by omega
    exact ⟨not_le.mp (mt hle0.mpr hne0), not_lt.mp (mt hge3.mpr hne3)⟩
  · rintro ⟨hax, hxc⟩
    have hne0 : (({a, b, c} : Finset (Fin n)).filter (· < x)).card ≠ 0 := mt hle0.mp (not_le.mpr hax)
    have hne3 : (({a, b, c} : Finset (Fin n)).filter (· < x)).card ≠ 3 := mt hge3.mp (not_lt.mpr hxc)
    omega

theorem meshCount_andre_eq_zero_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    meshCount 3 pat321 andreR n π = 0 ↔ ¬ hasAndrePat (permList π) := by
  rw [meshCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro hemp ⟨a, b, c, hab, hbc, hcb, hba, hbox⟩
    let fa : Fin n := ⟨a.val, by simpa [permList_length] using a.isLt⟩
    let fb : Fin n := ⟨b.val, by simpa [permList_length] using b.isLt⟩
    let fc : Fin n := ⟨c.val, by simpa [permList_length] using c.isLt⟩
    have hfab : fa < fb := hab
    have hfbc : fb < fc := hbc
    have hfac : fa < fc := lt_trans hfab hfbc
    have hpicb : π fc < π fb := by
      rw [permList_getElem, permList_getElem] at hcb
      exact Fin.lt_def.mpr (by dsimp [fb, fc]; omega)
    have hpiba : π fb < π fa := by
      rw [permList_getElem, permList_getElem] at hba
      exact Fin.lt_def.mpr (by dsimp [fa, fb]; omega)
    let S : Finset (Fin n) := {fa, fb, fc}
    have hcard : S.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (ne_of_lt hfbc)]
      simp [ne_of_lt hfab, ne_of_lt hfac]
    have himg : S.image π = {π fc, π fb, π fa} := by
      ext z; simp [S]; tauto
    have hcard_img : (S.image π).card = 3 := by
      rw [Finset.card_image_of_injective S π.injective, hcard]
    have hemb : S.orderEmbOfFin hcard 0 = fa ∧ S.orderEmbOfFin hcard 1 = fb ∧ S.orderEmbOfFin hcard 2 = fc := by
      have h0 := Finset.orderEmbOfFin_mem S hcard 0
      have h1 := Finset.orderEmbOfFin_mem S hcard 1
      have h2 := Finset.orderEmbOfFin_mem S hcard 2
      have h01 : S.orderEmbOfFin hcard 0 < S.orderEmbOfFin hcard 1 :=
        (S.orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 3) < 1)
      have h12 : S.orderEmbOfFin hcard 1 < S.orderEmbOfFin hcard 2 :=
        (S.orderEmbOfFin hcard).strictMono (by decide : (1 : Fin 3) < 2)
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2
      rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
        (try exact ⟨h0, h1, h2⟩) <;>
        (rw [h0, h1] at h01; try rw [h1, h2] at h12; omega)
    have hmem : S ∈ meshOccs 3 pat321 andreR n π := by
      dsimp [meshOccs]
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, hcard⟩, hcard, ?_, ?_⟩
      · intro p q
        have hlt_ca : π fc < π fa := lt_trans hpicb hpiba
        have hp0 : pat321 0 = 2 := by decide
        have hp1 : pat321 1 = 1 := by decide
        have hp2 : pat321 2 = 0 := by decide
        have h10 : ¬ π fa < π fb := not_lt.mpr (le_of_lt hpiba)
        have h20 : ¬ π fa < π fc := not_lt.mpr (le_of_lt hlt_ca)
        have h21 : ¬ π fb < π fc := not_lt.mpr (le_of_lt hpicb)
        fin_cases p <;> fin_cases q <;>
          simp [hemb.1, hemb.2.1, hemb.2.2, hp0, hp1, hp2, hpicb, hpiba, hlt_ca, h10, h20, h21]
      · intro x hxnot hmemR
        have hx12 : (boxCoord S hcard x).val = 1 ∨ (boxCoord S hcard x).val = 2 := by
          simp only [andreR, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmemR
          rcases hmemR with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
        have hy03 : (boxCoord (S.image π) hcard_img (π x)).val = 0 ∨
            (boxCoord (S.image π) hcard_img (π x)).val = 3 := by
          simp only [andreR, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmemR
          rcases hmemR with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
        have hxac : fa < x ∧ x ≤ fc := (boxCoord_fin_card3 S hcard fa fb fc hfab hfbc rfl x).2.2.mp hx12
        have hxltc : x < fc := lt_of_le_of_ne hxac.2 (fun h => hxnot (by rw [h]; simp [S]))
        have hbox_x := hbox ⟨x.val, by rw [permList_length]; exact x.isLt⟩ hxac.1 hxltc
        rw [permList_getElem, permList_getElem, permList_getElem] at hbox_x
        have hx_eq : (⟨(⟨x.val, by rw [permList_length]; exact x.isLt⟩ : Fin (permList π).length).val,
            by simpa [permList_length] using x.isLt⟩ : Fin n) = x := Fin.ext rfl
        rw [hx_eq] at hbox_x
        have hle_c : π fc ≤ π x := Fin.le_def.mpr (by dsimp [fc]; omega)
        have hle_a : π x ≤ π fa := Fin.le_def.mpr (by dsimp [fa]; omega)
        have hne_c : π x ≠ π fc := fun h => hxnot (by rw [π.injective h]; simp [S])
        have hbx_y := boxCoord_fin_card3 (S.image π) hcard_img (π fc) (π fb) (π fa) hpicb hpiba himg (π x)
        rcases hy03 with hy0 | hy3
        · have := hbx_y.1.mp hy0
          exact hne_c (le_antisymm this hle_c)
        · have := hbx_y.2.1.mp hy3
          exact absurd (lt_of_le_of_lt hle_a this) (lt_irrefl _)
    exact hemp S hmem
  · intro hnot S hS
    dsimp [meshOccs] at hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    rcases hS.2 with ⟨hcard, hord, hbox⟩
    let a := S.orderEmbOfFin hcard 0
    let b := S.orderEmbOfFin hcard 1
    let c := S.orderEmbOfFin hcard 2
    have hab : a < b := (S.orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 3) < 1)
    have hbc : b < c := (S.orderEmbOfFin hcard).strictMono (by decide : (1 : Fin 3) < 2)
    have hac : a < c := lt_trans hab hbc
    have hS_eq : S = {a, b, c} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.orderEmbOfFin_mem S hcard 0
        · exact Finset.orderEmbOfFin_mem S hcard 1
        · exact Finset.orderEmbOfFin_mem S hcard 2
      · rw [hcard, Finset.card_insert_of_notMem, Finset.card_pair (ne_of_lt hbc)]
        simp [ne_of_lt hab, ne_of_lt hac]
    have hpicb : π c < π b := (hord 2 1).mpr (by decide : pat321 2 < pat321 1)
    have hpiba : π b < π a := (hord 1 0).mpr (by decide : pat321 1 < pat321 0)
    have himg : S.image π = {π c, π b, π a} := by
      rw [hS_eq]; ext z; simp; tauto
    have hcard_img : (S.image π).card = 3 := by
      rw [Finset.card_image_of_injective S π.injective, hcard]
    apply hnot
    refine ⟨⟨a.val, by rw [permList_length]; exact a.isLt⟩,
      ⟨b.val, by rw [permList_length]; exact b.isLt⟩,
      ⟨c.val, by rw [permList_length]; exact c.isLt⟩,
      hab, hbc, ?_, ?_, ?_⟩
    · rw [permList_getElem, permList_getElem]; exact Nat.add_lt_add_right hpicb 1
    · rw [permList_getElem, permList_getElem]; exact Nat.add_lt_add_right hpiba 1
    · intro x hax hxc
      let fx : Fin n := ⟨x.val, by simpa [permList_length] using x.isLt⟩
      rw [permList_getElem, permList_getElem, permList_getElem]
      by_cases hxb : fx = b
      · rw [show (⟨x.val, by simpa [permList_length] using x.isLt⟩ : Fin n) = b from hxb]
        exact ⟨le_of_lt (Nat.add_lt_add_right hpicb 1), le_of_lt (Nat.add_lt_add_right hpiba 1)⟩
      · have hxnot : fx ∉ S := by
          rw [hS_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h)
          · have : fx.val = a.val := congrArg Fin.val h; dsimp only [fx] at this; dsimp only at hax; omega
          · exact hxb h
          · have : fx.val = c.val := congrArg Fin.val h; dsimp only [fx] at this; dsimp only at hxc; omega
        have hx12 := (boxCoord_fin_card3 S hcard a b c hab hbc hS_eq fx).2.2.mpr ⟨by dsimp [fx]; exact hax, le_of_lt (by dsimp [fx]; exact hxc)⟩
        have hby := boxCoord_fin_card3 (S.image π) hcard_img (π c) (π b) (π a) hpicb hpiba himg (π fx)
        have hnot0 : (boxCoord (S.image π) hcard_img (π fx)).val ≠ 0 := by
          intro h0
          apply hbox fx hxnot
          rcases hx12 with h1 | h2
          · have hx1 : boxCoord S hcard fx = 1 := Fin.ext h1
            have hy0 : boxCoord (S.image π) hcard_img (π fx) = 0 := Fin.ext h0
            rw [hx1, hy0]; decide
          · have hx2 : boxCoord S hcard fx = 2 := Fin.ext h2
            have hy0 : boxCoord (S.image π) hcard_img (π fx) = 0 := Fin.ext h0
            rw [hx2, hy0]; decide
        have hnot3 : (boxCoord (S.image π) hcard_img (π fx)).val ≠ 3 := by
          intro h3
          apply hbox fx hxnot
          rcases hx12 with h1 | h2
          · have hx1 : boxCoord S hcard fx = 1 := Fin.ext h1
            have hy3 : boxCoord (S.image π) hcard_img (π fx) = 3 := Fin.ext h3
            rw [hx1, hy3]; decide
          · have hx2 : boxCoord S hcard fx = 2 := Fin.ext h2
            have hy3 : boxCoord (S.image π) hcard_img (π fx) = 3 := Fin.ext h3
            rw [hx2, hy3]; decide
        have hgt_c : π c < π fx := not_le.mp (mt hby.1.mpr hnot0)
        have hle_a : π fx ≤ π a := not_lt.mp (mt hby.2.1.mpr hnot3)
        exact ⟨le_of_lt (Nat.add_lt_add_right hgt_c 1), Nat.add_le_add_right hle_a 1⟩

theorem prove_claim_7 : claim_7 := by
  intro n π
  rw [isAndrePerm, isAndreList_iff_not_pat (permList_nodup π),
    meshCount_andre_eq_zero_iff, meshCount_lastPat_eq_zero_iff]

/-! ### Reusable permutation split bijections and proof of Claim 8 -/

/-- Extending π : S_n to S_{n+1} by appending n at the last position. -/
noncomputable def extPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective
    (fun i : Fin (n + 1) =>
      if h : i.val < n then (π ⟨i.val, h⟩).castSucc else Fin.last n)
    (Finite.injective_iff_bijective.mp fun i j hij => by
      by_cases hi : i.val < n <;> by_cases hj : j.val < n
      · rw [dif_pos hi, dif_pos hj] at hij
        have heq : π ⟨i.val, hi⟩ = π ⟨j.val, hj⟩ := Fin.ext (by simpa using congrArg Fin.val hij)
        exact Fin.ext (by simpa using congrArg Fin.val (π.injective heq))
      · rw [dif_pos hi, dif_neg hj] at hij
        have h1 := (π ⟨i.val, hi⟩).isLt
        have h2 := congrArg Fin.val hij
        change (π ⟨i.val, hi⟩).val = n at h2; omega
      · rw [dif_neg hi, dif_pos hj] at hij
        have h1 := (π ⟨j.val, hj⟩).isLt
        have h2 := congrArg Fin.val hij
        change n = (π ⟨j.val, hj⟩).val at h2; omega
      · have hi_lt := i.isLt; have hj_lt := j.isLt
        exact Fin.ext (by omega))

theorem extPerm_apply_lt {n : ℕ} (π : Equiv.Perm (Fin n)) {i : Fin (n + 1)} (hi : i.val < n) :
    extPerm π i = (π ⟨i.val, hi⟩).castSucc := by
  simp [extPerm, hi]

theorem extPerm_apply_last {n : ℕ} (π : Equiv.Perm (Fin n)) :
    extPerm π (Fin.last n) = Fin.last n := by
  simp [extPerm]

theorem extPerm_injective {n : ℕ} : Function.Injective (@extPerm n) := by
  intro π₁ π₂ h
  ext i
  have hi := congrArg (fun f => (f i.castSucc).val) h
  simpa [extPerm_apply_lt, i.isLt] using hi

theorem isAndrePerm_extPerm_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    isAndrePerm (extPerm π) ↔ meshCount 3 pat321 andreR n π = 0 := by
  rw [prove_claim_7 (n + 1) (extPerm π), meshCount_andre_eq_zero_iff, meshCount_lastPat_eq_zero_iff,
    meshCount_andre_eq_zero_iff]
  have hnotLast : ¬ hasLastPat (permList (extPerm π)) := by
    rintro ⟨_, i, _, hlt⟩
    rw [permList_getElem, permList_getElem] at hlt
    have hlast : (⟨(permList (extPerm π)).length - 1, by rw [permList_length]; omega⟩ : Fin (n + 1)) =
        Fin.last n := Fin.ext (by simp [permList_length])
    rw [hlast, extPerm_apply_last] at hlt
    have hlt2 := (extPerm π ⟨i.val, by simpa [permList_length] using i.isLt⟩).isLt
    change (Fin.last n).val + 1 < _ at hlt
    have : (Fin.last n).val = n := rfl
    omega
  refine ⟨fun ⟨h1, _⟩ hpat => h1 ?_, fun h => ⟨fun hpat => h ?_, hnotLast⟩⟩
  · rcases hpat with ⟨a, b, c, hab, hbc, hcb, hba, hbox⟩
    have ha : a.val < n := by simpa [permList_length] using a.isLt
    have hb : b.val < n := by simpa [permList_length] using b.isLt
    have hc : c.val < n := by simpa [permList_length] using c.isLt
    refine ⟨⟨a.val, by rw [permList_length (extPerm π)]; omega⟩,
      ⟨b.val, by rw [permList_length (extPerm π)]; omega⟩,
      ⟨c.val, by rw [permList_length (extPerm π)]; omega⟩, hab, hbc, ?_, ?_, ?_⟩
    · rw [permList_getElem, permList_getElem] at hcb ⊢
      rw [extPerm_apply_lt π hc, extPerm_apply_lt π hb]; exact hcb
    · rw [permList_getElem, permList_getElem] at hba ⊢
      rw [extPerm_apply_lt π hb, extPerm_apply_lt π ha]; exact hba
    · intro x hax hxc
      dsimp only at hax hxc
      have hx : x.val < n := by omega
      have h := hbox ⟨x.val, by rw [permList_length π]; exact hx⟩ hax hxc
      rw [permList_getElem, permList_getElem, permList_getElem] at h ⊢
      rw [extPerm_apply_lt π hc, extPerm_apply_lt π hx, extPerm_apply_lt π ha]
      exact h
  · rcases hpat with ⟨a, b, c, hab, hbc, hcb, hba, hbox⟩
    have hc_islt : c.val < n + 1 := by simpa [permList_length] using c.isLt
    have hc_lt : c.val < n := by
      by_contra hge
      have hce : c.val = n := by omega
      rw [permList_getElem, permList_getElem] at hcb
      have h1 : (⟨c.val, by simpa [permList_length] using c.isLt⟩ : Fin (n + 1)) = Fin.last n :=
        Fin.ext hce
      rw [h1, extPerm_apply_last] at hcb
      have h2 := (extPerm π ⟨b.val, by simpa [permList_length] using b.isLt⟩).isLt
      have : (Fin.last n).val = n := rfl
      omega
    have ha_lt : a.val < n := by omega
    have hb_lt : b.val < n := by omega
    refine ⟨⟨a.val, by rw [permList_length π]; exact ha_lt⟩,
      ⟨b.val, by rw [permList_length π]; exact hb_lt⟩,
      ⟨c.val, by rw [permList_length π]; exact hc_lt⟩, hab, hbc, ?_, ?_, ?_⟩
    · rw [permList_getElem, permList_getElem] at hcb ⊢
      rw [extPerm_apply_lt π hc_lt, extPerm_apply_lt π hb_lt] at hcb; exact hcb
    · rw [permList_getElem, permList_getElem] at hba ⊢
      rw [extPerm_apply_lt π hb_lt, extPerm_apply_lt π ha_lt] at hba; exact hba
    · intro x hax hxc
      dsimp only at hax hxc
      have hx_lt : x.val < n := by omega
      have h := hbox ⟨x.val, by rw [permList_length (extPerm π)]; omega⟩ hax hxc
      rw [permList_getElem, permList_getElem, permList_getElem] at h ⊢
      rw [extPerm_apply_lt π hc_lt, extPerm_apply_lt π hx_lt, extPerm_apply_lt π ha_lt] at h
      exact h

instance instDecidableInLam (w : List ℕ) (i k : Fin w.length) : Decidable (inLam w i k) := by
  unfold inLam; infer_instance

instance instDecidableInRho (w : List ℕ) (i k : Fin w.length) : Decidable (inRho w i k) := by
  unfold inRho; infer_instance

instance instDecidableIsAndreList (w : List ℕ) : Decidable (isAndreList w) := by
  unfold isAndreList; infer_instance

instance instDecidableIsAndrePerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Decidable (isAndrePerm π) := by
  unfold isAndrePerm; infer_instance

/-- Number of Andre permutations of the first kind in S_n. -/
def andreCount (n : ℕ) : ℕ :=
  (Finset.univ.filter fun π : Equiv.Perm (Fin n) => isAndrePerm π).card

theorem andreAvoid_card_eq_andreCount_succ (n : ℕ) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
      meshCount 3 pat321 andreR n π = 0).card = andreCount (n + 1) := by
  classical
  dsimp [andreCount]
  refine Finset.card_bij (fun π _ => extPerm π) ?_ ?_ ?_
  · intro π hπ
    rw [Finset.mem_filter] at hπ ⊢
    exact ⟨Finset.mem_univ _, (isAndrePerm_extPerm_iff π).mpr hπ.2⟩
  · intro π₁ _ π₂ _ h
    exact extPerm_injective h
  · intro σ hσ
    rw [Finset.mem_filter] at hσ
    have hlast : (σ (Fin.last n)).val = n := by
      have h1 := isAndreList_last_max (permList_nodup σ) (by rw [permList_length]; omega) hσ.2
      have h2 := h1 ⟨(σ.symm (Fin.last n)).val, by rw [permList_length]; exact (σ.symm _).isLt⟩
      rw [permList_getElem, permList_getElem] at h2
      have h3 : (⟨(σ.symm (Fin.last n)).val, (σ.symm _).isLt⟩ : Fin (n + 1)) = σ.symm (Fin.last n) :=
        Fin.ext rfl
      have h4 : (⟨(permList σ).length - 1, by rw [permList_length]; omega⟩ : Fin (n + 1)) = Fin.last n :=
        Fin.ext (by simp [permList_length])
      rw [h3, h4, Equiv.apply_symm_apply] at h2
      have hlt := (σ (Fin.last n)).isLt
      have : (Fin.last n).val = n := rfl
      omega
    have hlt_lt : ∀ i : Fin n, (σ i.castSucc).val < n := by
      intro i
      have hne : σ i.castSucc ≠ σ (Fin.last n) := fun h => by
        have := σ.injective h
        have := congrArg Fin.val this
        change i.val = n at this
        omega
      have hlt := (σ i.castSucc).isLt
      have : (σ i.castSucc).val ≠ n := fun hv => hne (Fin.ext (by omega))
      omega
    let π : Equiv.Perm (Fin n) :=
      Equiv.ofBijective (fun i : Fin n => ⟨(σ i.castSucc).val, hlt_lt i⟩)
        (Finite.injective_iff_bijective.mp fun i j hij => by
          have heq : σ i.castSucc = σ j.castSucc := Fin.ext (by simpa using congrArg Fin.val hij)
          exact Fin.castSucc_injective n (σ.injective heq))
    have hσ_eq : extPerm π = σ := by
      ext i
      by_cases hi : i.val < n
      · rw [extPerm_apply_lt π hi]
        change (σ ⟨i.val, by omega⟩).val = (σ i).val
        rfl
      · have hil : i = Fin.last n := Fin.ext (by have := i.isLt; change i.val = n; omega)
        rw [hil, extPerm_apply_last]
        exact hlast.symm
    refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hσ_eq⟩
    rw [← isAndrePerm_extPerm_iff π, hσ_eq]
    exact hσ.2

/-- Combine (k, A, πL, πR) into a permutation in S_{n+1} with maximum n at position k. -/
noncomputable def unsplitMax {n : ℕ} (k : Fin (n + 1)) (A : Finset (Fin n)) (hA : A.card = k.val)
    (πL : Equiv.Perm (Fin k.val)) (πR : Equiv.Perm (Fin (n - k.val))) : Equiv.Perm (Fin (n + 1)) :=
  have hB : Aᶜ.card = n - k.val := by rw [Finset.card_compl, Fintype.card_fin, hA]
  Equiv.ofBijective
    (fun i : Fin (n + 1) =>
      if h1 : i.val < k.val then
        (A.orderEmbOfFin hA (πL ⟨i.val, h1⟩)).castSucc
      else if h2 : i.val = k.val then
        Fin.last n
      else
        (Aᶜ.orderEmbOfFin hB (πR ⟨i.val - k.val - 1, by omega⟩)).castSucc)
    (Finite.injective_iff_bijective.mp fun i j hij => by
      by_cases hi1 : i.val < k.val <;> by_cases hj1 : j.val < k.val
      · rw [dif_pos hi1, dif_pos hj1] at hij
        have h1 : A.orderEmbOfFin hA (πL ⟨i.val, hi1⟩) = A.orderEmbOfFin hA (πL ⟨j.val, hj1⟩) :=
          Fin.ext (by simpa using congrArg Fin.val hij)
        exact Fin.ext (by simpa using congrArg Fin.val (πL.injective ((A.orderEmbOfFin hA).injective h1)))
      · by_cases hj2 : j.val = k.val
        · rw [dif_pos hi1, dif_neg hj1, dif_pos hj2] at hij
          have h1 := (A.orderEmbOfFin hA (πL ⟨i.val, hi1⟩)).isLt
          have h2 := congrArg Fin.val hij
          change (A.orderEmbOfFin hA (πL ⟨i.val, hi1⟩)).val = n at h2; omega
        · rw [dif_pos hi1, dif_neg hj1, dif_neg hj2] at hij
          have heq : A.orderEmbOfFin hA (πL ⟨i.val, hi1⟩) =
              Aᶜ.orderEmbOfFin hB (πR ⟨j.val - k.val - 1, by omega⟩) :=
            Fin.ext (by simpa using congrArg Fin.val hij)
          have hm1 := Finset.orderEmbOfFin_mem A hA (πL ⟨i.val, hi1⟩)
          have hm2 := Finset.orderEmbOfFin_mem Aᶜ hB (πR ⟨j.val - k.val - 1, by omega⟩)
          rw [heq] at hm1
          exact absurd hm1 (Finset.mem_compl.mp hm2)
      · by_cases hi2 : i.val = k.val
        · rw [dif_neg hi1, dif_pos hi2, dif_pos hj1] at hij
          have h1 := (A.orderEmbOfFin hA (πL ⟨j.val, hj1⟩)).isLt
          have h2 := congrArg Fin.val hij
          change n = (A.orderEmbOfFin hA (πL ⟨j.val, hj1⟩)).val at h2; omega
        · rw [dif_neg hi1, dif_neg hi2, dif_pos hj1] at hij
          have heq : Aᶜ.orderEmbOfFin hB (πR ⟨i.val - k.val - 1, by omega⟩) =
              A.orderEmbOfFin hA (πL ⟨j.val, hj1⟩) :=
            Fin.ext (by simpa using congrArg Fin.val hij)
          have hm1 := Finset.orderEmbOfFin_mem Aᶜ hB (πR ⟨i.val - k.val - 1, by omega⟩)
          have hm2 := Finset.orderEmbOfFin_mem A hA (πL ⟨j.val, hj1⟩)
          rw [heq] at hm1
          exact absurd hm2 (Finset.mem_compl.mp hm1)
      · by_cases hi2 : i.val = k.val <;> by_cases hj2 : j.val = k.val
        · exact Fin.ext (by omega)
        · rw [dif_neg hi1, dif_pos hi2, dif_neg hj1, dif_neg hj2] at hij
          have h1 := (Aᶜ.orderEmbOfFin hB (πR ⟨j.val - k.val - 1, by omega⟩)).isLt
          have h2 := congrArg Fin.val hij
          change n = (Aᶜ.orderEmbOfFin hB (πR ⟨j.val - k.val - 1, by omega⟩)).val at h2; omega
        · rw [dif_neg hi1, dif_neg hi2, dif_neg hj1, dif_pos hj2] at hij
          have h1 := (Aᶜ.orderEmbOfFin hB (πR ⟨i.val - k.val - 1, by omega⟩)).isLt
          have h2 := congrArg Fin.val hij
          change (Aᶜ.orderEmbOfFin hB (πR ⟨i.val - k.val - 1, by omega⟩)).val = n at h2; omega
        · rw [dif_neg hi1, dif_neg hi2, dif_neg hj1, dif_neg hj2] at hij
          have h1 : Aᶜ.orderEmbOfFin hB (πR ⟨i.val - k.val - 1, by omega⟩) =
              Aᶜ.orderEmbOfFin hB (πR ⟨j.val - k.val - 1, by omega⟩) :=
            Fin.ext (by simpa using congrArg Fin.val hij)
          have hv := congrArg Fin.val (πR.injective ((Aᶜ.orderEmbOfFin hB).injective h1))
          dsimp only at hv
          exact Fin.ext (by omega))

theorem unsplitMax_lt {n : ℕ} (k : Fin (n + 1)) (A : Finset (Fin n)) (hA : A.card = k.val)
    (πL : Equiv.Perm (Fin k.val)) (πR : Equiv.Perm (Fin (n - k.val)))
    {i : Fin (n + 1)} (hi : i.val < k.val) :
    unsplitMax k A hA πL πR i = (A.orderEmbOfFin hA (πL ⟨i.val, hi⟩)).castSucc := by
  dsimp [unsplitMax]
  rw [dif_pos hi]

theorem unsplitMax_eq {n : ℕ} (k : Fin (n + 1)) (A : Finset (Fin n)) (hA : A.card = k.val)
    (πL : Equiv.Perm (Fin k.val)) (πR : Equiv.Perm (Fin (n - k.val))) :
    unsplitMax k A hA πL πR k = Fin.last n := by
  dsimp [unsplitMax]
  rw [dif_neg (lt_irrefl _), dif_pos rfl]

theorem unsplitMax_gt {n : ℕ} (k : Fin (n + 1)) (A : Finset (Fin n)) (hA : A.card = k.val)
    (πL : Equiv.Perm (Fin k.val)) (πR : Equiv.Perm (Fin (n - k.val)))
    {i : Fin (n + 1)} (hi : k.val < i.val) :
    unsplitMax k A hA πL πR i =
      (Aᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hA])
        (πR ⟨i.val - k.val - 1, by omega⟩)).castSucc := by
  dsimp [unsplitMax]
  rw [dif_neg (by omega), dif_neg (by omega)]

theorem unsplitMax_inj {n : ℕ} {k₁ k₂ : Fin (n + 1)}
    {A₁ : Finset (Fin n)} {hA₁ : A₁.card = k₁.val}
    {A₂ : Finset (Fin n)} {hA₂ : A₂.card = k₂.val}
    {πL₁ : Equiv.Perm (Fin k₁.val)} {πR₁ : Equiv.Perm (Fin (n - k₁.val))}
    {πL₂ : Equiv.Perm (Fin k₂.val)} {πR₂ : Equiv.Perm (Fin (n - k₂.val))}
    (heq : unsplitMax k₁ A₁ hA₁ πL₁ πR₁ = unsplitMax k₂ A₂ hA₂ πL₂ πR₂) :
    k₁ = k₂ ∧ A₁ = A₂ ∧
      (∀ i : Fin k₁.val, (πL₁ i).val = (πL₂ ⟨i.val, by
        have hk : k₁ = k₂ := by
          have h1 := congrArg (fun f => f k₁) heq
          rw [unsplitMax_eq] at h1
          exact (unsplitMax k₂ A₂ hA₂ πL₂ πR₂).injective (h1.symm.trans (unsplitMax_eq _ _ _ _ _).symm)
        rw [← hk]; exact i.isLt⟩).val) ∧
      (∀ j : Fin (n - k₁.val), (πR₁ j).val = (πR₂ ⟨j.val, by
        have hk : k₁ = k₂ := by
          have h1 := congrArg (fun f => f k₁) heq
          rw [unsplitMax_eq] at h1
          exact (unsplitMax k₂ A₂ hA₂ πL₂ πR₂).injective (h1.symm.trans (unsplitMax_eq _ _ _ _ _).symm)
        rw [← hk]; exact j.isLt⟩).val) := by
  have hk : k₁ = k₂ := by
    have h1 := congrArg (fun f => f k₁) heq
    rw [unsplitMax_eq] at h1
    have h2 : unsplitMax k₂ A₂ hA₂ πL₂ πR₂ k₂ = Fin.last n := unsplitMax_eq _ _ _ _ _
    exact (unsplitMax k₂ A₂ hA₂ πL₂ πR₂).injective (h1.symm.trans h2.symm)
  subst hk
  have hAeq : A₁ = A₂ := by
    ext x
    constructor
    · intro hx
      let r : Fin k₁.val := (A₁.orderIsoOfFin hA₁).symm ⟨x, hx⟩
      have hr : A₁.orderEmbOfFin hA₁ r = x :=
        congrArg Subtype.val ((A₁.orderIsoOfFin hA₁).apply_symm_apply ⟨x, hx⟩)
      let i : Fin (n + 1) := ⟨(πL₁.symm r).val, lt_trans (πL₁.symm r).isLt k₁.isLt⟩
      have h1 := congrArg (fun f => f i) heq
      rw [unsplitMax_lt k₁ A₁ hA₁ πL₁ πR₁ (πL₁.symm r).isLt,
        unsplitMax_lt k₁ A₂ hA₂ πL₂ πR₂ (πL₁.symm r).isLt] at h1
      have h2 : A₁.orderEmbOfFin hA₁ r = A₂.orderEmbOfFin hA₂ (πL₂ (πL₁.symm r)) := by
        have h1' := congrArg Fin.val h1
        dsimp only [i] at h1'
        simp only [Fin.eta, Equiv.apply_symm_apply] at h1'
        exact Fin.ext h1'
      rw [← hr, h2]
      exact Finset.orderEmbOfFin_mem A₂ hA₂ _
    · intro hx
      let r : Fin k₁.val := (A₂.orderIsoOfFin hA₂).symm ⟨x, hx⟩
      have hr : A₂.orderEmbOfFin hA₂ r = x :=
        congrArg Subtype.val ((A₂.orderIsoOfFin hA₂).apply_symm_apply ⟨x, hx⟩)
      let i : Fin (n + 1) := ⟨(πL₂.symm r).val, lt_trans (πL₂.symm r).isLt k₁.isLt⟩
      have h1 := congrArg (fun f => f i) heq
      rw [unsplitMax_lt k₁ A₁ hA₁ πL₁ πR₁ (πL₂.symm r).isLt,
        unsplitMax_lt k₁ A₂ hA₂ πL₂ πR₂ (πL₂.symm r).isLt] at h1
      have h2 : A₁.orderEmbOfFin hA₁ (πL₁ (πL₂.symm r)) = A₂.orderEmbOfFin hA₂ r := by
        have h1' := congrArg Fin.val h1
        dsimp only [i] at h1'
        simp only [Fin.eta, Equiv.apply_symm_apply] at h1'
        exact Fin.ext h1'
      rw [← hr, ← h2]
      exact Finset.orderEmbOfFin_mem A₁ hA₁ _
  subst hAeq
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro i
    have h1 := congrArg (fun f => f ⟨i.val, lt_trans i.isLt k₁.isLt⟩) heq
    rw [unsplitMax_lt k₁ A₁ hA₁ πL₁ πR₁ i.isLt, unsplitMax_lt k₁ A₁ hA₂ πL₂ πR₂ i.isLt] at h1
    have h1' : A₁.orderEmbOfFin hA₁ (πL₁ i) = A₁.orderEmbOfFin hA₁ (πL₂ i) :=
      Fin.ext (by simpa [Fin.eta] using congrArg Fin.val h1)
    exact congrArg Fin.val ((A₁.orderEmbOfFin hA₁).injective h1')
  · intro j
    have hj : k₁.val + 1 + j.val < n + 1 := by have := j.isLt; omega
    have h1 := congrArg (fun f => f ⟨k₁.val + 1 + j.val, hj⟩) heq
    rw [unsplitMax_gt k₁ A₁ hA₁ πL₁ πR₁ (by dsimp only; omega),
      unsplitMax_gt k₁ A₁ hA₂ πL₂ πR₂ (by dsimp only; omega)] at h1
    have hB : A₁ᶜ.card = n - k₁.val := by rw [Finset.card_compl, Fintype.card_fin, hA₁]
    have hidx : (⟨k₁.val + 1 + j.val - k₁.val - 1, by omega⟩ : Fin (n - k₁.val)) = j := Fin.ext (by dsimp only; omega)
    have h1' : A₁ᶜ.orderEmbOfFin hB (πR₁ j) = A₁ᶜ.orderEmbOfFin hB (πR₂ j) := by
      have hv := congrArg Fin.val h1
      dsimp only at hv
      rw [hidx] at hv
      exact Fin.ext hv
    exact congrArg Fin.val ((A₁ᶜ.orderEmbOfFin hB).injective h1')

theorem unsplitMax_surj {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    ∃ (k : Fin (n + 1)) (A : Finset (Fin n)) (hA : A.card = k.val)
      (πL : Equiv.Perm (Fin k.val)) (πR : Equiv.Perm (Fin (n - k.val))),
      unsplitMax k A hA πL πR = σ := by
  let k : Fin (n + 1) := σ.symm (Fin.last n)
  have hlt_ne : ∀ i : Fin (n + 1), i ≠ k → (σ i).val < n := by
    intro i hne
    have hne' : σ i ≠ Fin.last n := fun h => hne (by rw [← Equiv.apply_symm_apply σ (Fin.last n)] at h; exact σ.injective h)
    have h1 := (σ i).isLt
    have h2 : (σ i).val ≠ n := fun hv => hne' (Fin.ext hv)
    omega
  let fL : Fin k.val → Fin n := fun i => ⟨(σ ⟨i.val, lt_trans i.isLt k.isLt⟩).val,
    hlt_ne _ (fun h => by have := congrArg Fin.val h; exact ne_of_lt i.isLt this)⟩
  have hfL_inj : Function.Injective fL := fun i j hij => by
    have h1 : σ ⟨i.val, lt_trans i.isLt k.isLt⟩ = σ ⟨j.val, lt_trans j.isLt k.isLt⟩ :=
      Fin.ext (by simpa [fL] using congrArg Fin.val hij)
    exact Fin.ext (by simpa using congrArg Fin.val (σ.injective h1))
  let A : Finset (Fin n) := Finset.univ.image fL
  have hA : A.card = k.val := by
    rw [Finset.card_image_of_injective _ hfL_inj, Finset.card_fin]
  have hB : Aᶜ.card = n - k.val := by rw [Finset.card_compl, Fintype.card_fin, hA]
  let fR : Fin (n - k.val) → Fin n := fun j => ⟨(σ ⟨k.val + 1 + j.val, by have := j.isLt; omega⟩).val,
    hlt_ne _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)⟩
  have hfR_inj : Function.Injective fR := fun i j hij => by
    have h1 : σ ⟨k.val + 1 + i.val, by have := i.isLt; omega⟩ =
        σ ⟨k.val + 1 + j.val, by have := j.isLt; omega⟩ :=
      Fin.ext (by simpa [fR] using congrArg Fin.val hij)
    have hv := congrArg Fin.val (σ.injective h1)
    dsimp only at hv
    exact Fin.ext (by omega)
  have hfR_mem : ∀ j : Fin (n - k.val), fR j ∈ Aᶜ := by
    intro j
    rw [Finset.mem_compl, Finset.mem_image]
    rintro ⟨i, _, hi⟩
    have h1 : σ ⟨i.val, lt_trans i.isLt k.isLt⟩ = σ ⟨k.val + 1 + j.val, by have := j.isLt; omega⟩ :=
      Fin.ext (by simpa [fL, fR] using congrArg Fin.val hi)
    have hv := congrArg Fin.val (σ.injective h1)
    dsimp only at hv
    have := i.isLt; omega
  let eL := A.orderIsoOfFin hA
  let eR := Aᶜ.orderIsoOfFin hB
  let πL : Equiv.Perm (Fin k.val) :=
    Equiv.ofBijective (fun i => eL.symm ⟨fL i, Finset.mem_image_of_mem fL (Finset.mem_univ i)⟩)
      (Finite.injective_iff_bijective.mp fun i j hij => by
        have h1 := eL.symm.injective hij
        exact hfL_inj (congrArg Subtype.val h1))
  let πR : Equiv.Perm (Fin (n - k.val)) :=
    Equiv.ofBijective (fun j => eR.symm ⟨fR j, hfR_mem j⟩)
      (Finite.injective_iff_bijective.mp fun i j hij => by
        have h1 := eR.symm.injective hij
        exact hfR_inj (congrArg Subtype.val h1))
  refine ⟨k, A, hA, πL, πR, ?_⟩
  ext i
  by_cases hi1 : i.val < k.val
  · rw [unsplitMax_lt k A hA πL πR hi1]
    have h1 : A.orderEmbOfFin hA (πL ⟨i.val, hi1⟩) = fL ⟨i.val, hi1⟩ := by
      have := congrArg Subtype.val (eL.apply_symm_apply ⟨fL ⟨i.val, hi1⟩, Finset.mem_image_of_mem fL (Finset.mem_univ _)⟩)
      exact this
    rw [h1]; rfl
  · by_cases hi2 : i.val = k.val
    · have hik : i = k := Fin.ext hi2
      rw [hik, unsplitMax_eq]
      change (Fin.last n).val = (σ (σ.symm (Fin.last n))).val
      rw [Equiv.apply_symm_apply]
    · have hik : k.val < i.val := by omega
      rw [unsplitMax_gt k A hA πL πR hik]
      have h1 : Aᶜ.orderEmbOfFin hB (πR ⟨i.val - k.val - 1, by omega⟩) = fR ⟨i.val - k.val - 1, by omega⟩ := by
        have := congrArg Subtype.val (eR.apply_symm_apply ⟨fR ⟨i.val - k.val - 1, by omega⟩, hfR_mem _⟩)
        exact this
      rw [h1]
      have hidx : (⟨k.val + 1 + (i.val - k.val - 1), by have := i.isLt; omega⟩ : Fin (n + 1)) = i :=
        Fin.ext (by dsimp only; omega)
      change (σ ⟨k.val + 1 + (i.val - k.val - 1), by have := i.isLt; omega⟩).val = (σ i).val
      rw [hidx]

/-- Combine (k, A, πL, πR) into a permutation in S_{n+1} with minimum 0 at position k. -/
noncomputable def unsplitMin {n : ℕ} (k : Fin (n + 1)) (A : Finset (Fin n)) (hA : A.card = k.val)
    (πL : Equiv.Perm (Fin k.val)) (πR : Equiv.Perm (Fin (n - k.val))) : Equiv.Perm (Fin (n + 1)) :=
  have hB : Aᶜ.card = n - k.val := by rw [Finset.card_compl, Fintype.card_fin, hA]
  Equiv.ofBijective
    (fun i : Fin (n + 1) =>
      if h1 : i.val < k.val then
        (A.orderEmbOfFin hA (πL ⟨i.val, h1⟩)).succ
      else if h2 : i.val = k.val then
        0
      else
        (Aᶜ.orderEmbOfFin hB (πR ⟨i.val - k.val - 1, by omega⟩)).succ)
    (Finite.injective_iff_bijective.mp fun i j hij => by
      by_cases hi1 : i.val < k.val <;> by_cases hj1 : j.val < k.val
      · rw [dif_pos hi1, dif_pos hj1] at hij
        have h1 := πL.injective ((A.orderEmbOfFin hA).injective (Fin.succ_injective n hij))
        exact Fin.ext (by simpa using congrArg Fin.val h1)
      · by_cases hj2 : j.val = k.val
        · rw [dif_pos hi1, dif_neg hj1, dif_pos hj2] at hij
          exact absurd hij (Fin.succ_ne_zero _)
        · rw [dif_pos hi1, dif_neg hj1, dif_neg hj2] at hij
          have heq := Fin.succ_injective n hij
          have hm1 := Finset.orderEmbOfFin_mem A hA (πL ⟨i.val, hi1⟩)
          have hm2 := Finset.orderEmbOfFin_mem Aᶜ hB (πR ⟨j.val - k.val - 1, by omega⟩)
          rw [heq] at hm1
          exact absurd hm1 (Finset.mem_compl.mp hm2)
      · by_cases hi2 : i.val = k.val
        · rw [dif_neg hi1, dif_pos hi2, dif_pos hj1] at hij
          exact absurd hij.symm (Fin.succ_ne_zero _)
        · rw [dif_neg hi1, dif_neg hi2, dif_pos hj1] at hij
          have heq := Fin.succ_injective n hij
          have hm1 := Finset.orderEmbOfFin_mem Aᶜ hB (πR ⟨i.val - k.val - 1, by omega⟩)
          have hm2 := Finset.orderEmbOfFin_mem A hA (πL ⟨j.val, hj1⟩)
          rw [heq] at hm1
          exact absurd hm2 (Finset.mem_compl.mp hm1)
      · by_cases hi2 : i.val = k.val <;> by_cases hj2 : j.val = k.val
        · exact Fin.ext (by omega)
        · rw [dif_neg hi1, dif_pos hi2, dif_neg hj1, dif_neg hj2] at hij
          exact absurd hij.symm (Fin.succ_ne_zero _)
        · rw [dif_neg hi1, dif_neg hi2, dif_neg hj1, dif_pos hj2] at hij
          exact absurd hij (Fin.succ_ne_zero _)
        · rw [dif_neg hi1, dif_neg hi2, dif_neg hj1, dif_neg hj2] at hij
          have h1 := πR.injective ((Aᶜ.orderEmbOfFin hB).injective (Fin.succ_injective n hij))
          have hv := congrArg Fin.val h1
          dsimp only at hv
          exact Fin.ext (by omega))

theorem unsplitMin_lt {n : ℕ} (k : Fin (n + 1)) (A : Finset (Fin n)) (hA : A.card = k.val)
    (πL : Equiv.Perm (Fin k.val)) (πR : Equiv.Perm (Fin (n - k.val)))
    {i : Fin (n + 1)} (hi : i.val < k.val) :
    unsplitMin k A hA πL πR i = (A.orderEmbOfFin hA (πL ⟨i.val, hi⟩)).succ := by
  dsimp [unsplitMin]
  rw [dif_pos hi]

theorem unsplitMin_eq {n : ℕ} (k : Fin (n + 1)) (A : Finset (Fin n)) (hA : A.card = k.val)
    (πL : Equiv.Perm (Fin k.val)) (πR : Equiv.Perm (Fin (n - k.val))) :
    unsplitMin k A hA πL πR k = 0 := by
  dsimp [unsplitMin]
  rw [dif_neg (lt_irrefl _), dif_pos rfl]

theorem unsplitMin_gt {n : ℕ} (k : Fin (n + 1)) (A : Finset (Fin n)) (hA : A.card = k.val)
    (πL : Equiv.Perm (Fin k.val)) (πR : Equiv.Perm (Fin (n - k.val)))
    {i : Fin (n + 1)} (hi : k.val < i.val) :
    unsplitMin k A hA πL πR i =
      (Aᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hA])
        (πR ⟨i.val - k.val - 1, by omega⟩)).succ := by
  dsimp [unsplitMin]
  rw [dif_neg (by omega), dif_neg (by omega)]

theorem unsplitMin_inj {n : ℕ} {k₁ k₂ : Fin (n + 1)}
    {A₁ : Finset (Fin n)} {hA₁ : A₁.card = k₁.val}
    {A₂ : Finset (Fin n)} {hA₂ : A₂.card = k₂.val}
    {πL₁ : Equiv.Perm (Fin k₁.val)} {πR₁ : Equiv.Perm (Fin (n - k₁.val))}
    {πL₂ : Equiv.Perm (Fin k₂.val)} {πR₂ : Equiv.Perm (Fin (n - k₂.val))}
    (heq : unsplitMin k₁ A₁ hA₁ πL₁ πR₁ = unsplitMin k₂ A₂ hA₂ πL₂ πR₂) :
    k₁ = k₂ ∧ A₁ = A₂ ∧
      (∀ i : Fin k₁.val, (πL₁ i).val = (πL₂ ⟨i.val, by
        have hk : k₁ = k₂ := by
          have h1 := congrArg (fun f => f k₁) heq
          rw [unsplitMin_eq] at h1
          exact (unsplitMin k₂ A₂ hA₂ πL₂ πR₂).injective (h1.symm.trans (unsplitMin_eq _ _ _ _ _).symm)
        rw [← hk]; exact i.isLt⟩).val) ∧
      (∀ j : Fin (n - k₁.val), (πR₁ j).val = (πR₂ ⟨j.val, by
        have hk : k₁ = k₂ := by
          have h1 := congrArg (fun f => f k₁) heq
          rw [unsplitMin_eq] at h1
          exact (unsplitMin k₂ A₂ hA₂ πL₂ πR₂).injective (h1.symm.trans (unsplitMin_eq _ _ _ _ _).symm)
        rw [← hk]; exact j.isLt⟩).val) := by
  have hk : k₁ = k₂ := by
    have h1 := congrArg (fun f => f k₁) heq
    rw [unsplitMin_eq] at h1
    exact (unsplitMin k₂ A₂ hA₂ πL₂ πR₂).injective (h1.symm.trans (unsplitMin_eq _ _ _ _ _).symm)
  subst hk
  have hAeq : A₁ = A₂ := by
    ext x
    constructor
    · intro hx
      let r : Fin k₁.val := (A₁.orderIsoOfFin hA₁).symm ⟨x, hx⟩
      have hr : A₁.orderEmbOfFin hA₁ r = x :=
        congrArg Subtype.val ((A₁.orderIsoOfFin hA₁).apply_symm_apply ⟨x, hx⟩)
      let i : Fin (n + 1) := ⟨(πL₁.symm r).val, lt_trans (πL₁.symm r).isLt k₁.isLt⟩
      have h1 := congrArg (fun f => f i) heq
      rw [unsplitMin_lt k₁ A₁ hA₁ πL₁ πR₁ (πL₁.symm r).isLt,
        unsplitMin_lt k₁ A₂ hA₂ πL₂ πR₂ (πL₁.symm r).isLt] at h1
      have h2 : A₁.orderEmbOfFin hA₁ r = A₂.orderEmbOfFin hA₂ (πL₂ (πL₁.symm r)) := by
        have h1' := Fin.succ_injective n h1
        dsimp only [i] at h1'
        simpa [Fin.eta, Equiv.apply_symm_apply] using h1'
      rw [← hr, h2]
      exact Finset.orderEmbOfFin_mem A₂ hA₂ _
    · intro hx
      let r : Fin k₁.val := (A₂.orderIsoOfFin hA₂).symm ⟨x, hx⟩
      have hr : A₂.orderEmbOfFin hA₂ r = x :=
        congrArg Subtype.val ((A₂.orderIsoOfFin hA₂).apply_symm_apply ⟨x, hx⟩)
      let i : Fin (n + 1) := ⟨(πL₂.symm r).val, lt_trans (πL₂.symm r).isLt k₁.isLt⟩
      have h1 := congrArg (fun f => f i) heq
      rw [unsplitMin_lt k₁ A₁ hA₁ πL₁ πR₁ (πL₂.symm r).isLt,
        unsplitMin_lt k₁ A₂ hA₂ πL₂ πR₂ (πL₂.symm r).isLt] at h1
      have h2 : A₁.orderEmbOfFin hA₁ (πL₁ (πL₂.symm r)) = A₂.orderEmbOfFin hA₂ r := by
        have h1' := Fin.succ_injective n h1
        dsimp only [i] at h1'
        simpa [Fin.eta, Equiv.apply_symm_apply] using h1'
      rw [← hr, ← h2]
      exact Finset.orderEmbOfFin_mem A₁ hA₁ _
  subst hAeq
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro i
    have h1 := congrArg (fun f => f ⟨i.val, lt_trans i.isLt k₁.isLt⟩) heq
    rw [unsplitMin_lt k₁ A₁ hA₁ πL₁ πR₁ i.isLt, unsplitMin_lt k₁ A₁ hA₂ πL₂ πR₂ i.isLt] at h1
    have h2 := (A₁.orderEmbOfFin hA₁).injective (Fin.succ_injective n h1)
    exact congrArg Fin.val h2
  · intro j
    have hj : k₁.val + 1 + j.val < n + 1 := by have := j.isLt; omega
    have h1 := congrArg (fun f => f ⟨k₁.val + 1 + j.val, hj⟩) heq
    rw [unsplitMin_gt k₁ A₁ hA₁ πL₁ πR₁ (by dsimp only; omega),
      unsplitMin_gt k₁ A₁ hA₂ πL₂ πR₂ (by dsimp only; omega)] at h1
    have hB : A₁ᶜ.card = n - k₁.val := by rw [Finset.card_compl, Fintype.card_fin, hA₁]
    have h2 := (A₁ᶜ.orderEmbOfFin hB).injective (Fin.succ_injective n h1)
    have hidx : (⟨k₁.val + 1 + j.val - k₁.val - 1, by omega⟩ : Fin (n - k₁.val)) = j := Fin.ext (by dsimp only; omega)
    rw [hidx] at h2
    exact congrArg Fin.val h2

theorem unsplitMin_surj {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    ∃ (k : Fin (n + 1)) (A : Finset (Fin n)) (hA : A.card = k.val)
      (πL : Equiv.Perm (Fin k.val)) (πR : Equiv.Perm (Fin (n - k.val))),
      unsplitMin k A hA πL πR = σ := by
  let k : Fin (n + 1) := σ.symm 0
  have hpos_ne : ∀ i : Fin (n + 1), i ≠ k → 0 < (σ i).val := by
    intro i hne
    have hne' : σ i ≠ 0 := fun h => hne (by rw [← Equiv.apply_symm_apply σ 0] at h; exact σ.injective h)
    have : (σ i).val ≠ 0 := fun hv => hne' (Fin.ext hv)
    omega
  let fL : Fin k.val → Fin n := fun i => ⟨(σ ⟨i.val, lt_trans i.isLt k.isLt⟩).val - 1, by
    have h1 := (σ ⟨i.val, lt_trans i.isLt k.isLt⟩).isLt
    have h2 := hpos_ne ⟨i.val, lt_trans i.isLt k.isLt⟩ (fun h => ne_of_lt i.isLt (congrArg Fin.val h))
    omega⟩
  have hfL_inj : Function.Injective fL := fun i j hij => by
    have h1 := hpos_ne ⟨i.val, lt_trans i.isLt k.isLt⟩ (fun h => ne_of_lt i.isLt (congrArg Fin.val h))
    have h2 := hpos_ne ⟨j.val, lt_trans j.isLt k.isLt⟩ (fun h => ne_of_lt j.isLt (congrArg Fin.val h))
    have hv := congrArg Fin.val hij
    dsimp [fL] at hv
    have heq : σ ⟨i.val, lt_trans i.isLt k.isLt⟩ = σ ⟨j.val, lt_trans j.isLt k.isLt⟩ := Fin.ext (by omega)
    exact Fin.ext (by simpa using congrArg Fin.val (σ.injective heq))
  let A : Finset (Fin n) := Finset.univ.image fL
  have hA : A.card = k.val := by rw [Finset.card_image_of_injective _ hfL_inj, Finset.card_fin]
  have hB : Aᶜ.card = n - k.val := by rw [Finset.card_compl, Fintype.card_fin, hA]
  let fR : Fin (n - k.val) → Fin n := fun j => ⟨(σ ⟨k.val + 1 + j.val, by have := j.isLt; omega⟩).val - 1, by
    have h1 := (σ ⟨k.val + 1 + j.val, by have := j.isLt; omega⟩).isLt
    have h2 := hpos_ne ⟨k.val + 1 + j.val, by have := j.isLt; omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
    omega⟩
  have hfR_inj : Function.Injective fR := fun i j hij => by
    have h1 := hpos_ne ⟨k.val + 1 + i.val, by have := i.isLt; omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
    have h2 := hpos_ne ⟨k.val + 1 + j.val, by have := j.isLt; omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
    have hv := congrArg Fin.val hij
    dsimp [fR] at hv
    have heq : σ ⟨k.val + 1 + i.val, by have := i.isLt; omega⟩ =
        σ ⟨k.val + 1 + j.val, by have := j.isLt; omega⟩ := Fin.ext (by omega)
    have hidx := congrArg Fin.val (σ.injective heq)
    dsimp only at hidx
    exact Fin.ext (by omega)
  have hfR_mem : ∀ j : Fin (n - k.val), fR j ∈ Aᶜ := by
    intro j
    rw [Finset.mem_compl, Finset.mem_image]
    rintro ⟨i, _, hi⟩
    have h1 := hpos_ne ⟨i.val, lt_trans i.isLt k.isLt⟩ (fun h => ne_of_lt i.isLt (congrArg Fin.val h))
    have h2 := hpos_ne ⟨k.val + 1 + j.val, by have := j.isLt; omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
    have hv := congrArg Fin.val hi
    dsimp [fL, fR] at hv
    have heq : σ ⟨i.val, lt_trans i.isLt k.isLt⟩ = σ ⟨k.val + 1 + j.val, by have := j.isLt; omega⟩ := Fin.ext (by omega)
    have hidx := congrArg Fin.val (σ.injective heq)
    dsimp only at hidx
    have := i.isLt; omega
  let eL := A.orderIsoOfFin hA
  let eR := Aᶜ.orderIsoOfFin hB
  let πL : Equiv.Perm (Fin k.val) :=
    Equiv.ofBijective (fun i => eL.symm ⟨fL i, Finset.mem_image_of_mem fL (Finset.mem_univ i)⟩)
      (Finite.injective_iff_bijective.mp fun i j hij => hfL_inj (congrArg Subtype.val (eL.symm.injective hij)))
  let πR : Equiv.Perm (Fin (n - k.val)) :=
    Equiv.ofBijective (fun j => eR.symm ⟨fR j, hfR_mem j⟩)
      (Finite.injective_iff_bijective.mp fun i j hij => hfR_inj (congrArg Subtype.val (eR.symm.injective hij)))
  refine ⟨k, A, hA, πL, πR, ?_⟩
  ext i
  by_cases hi1 : i.val < k.val
  · rw [unsplitMin_lt k A hA πL πR hi1]
    have h1 : A.orderEmbOfFin hA (πL ⟨i.val, hi1⟩) = fL ⟨i.val, hi1⟩ :=
      congrArg Subtype.val (eL.apply_symm_apply ⟨fL ⟨i.val, hi1⟩, Finset.mem_image_of_mem fL (Finset.mem_univ _)⟩)
    rw [h1]
    have hp := hpos_ne ⟨i.val, lt_trans hi1 k.isLt⟩ (fun h => ne_of_lt hi1 (congrArg Fin.val h))
    have hidx : (⟨i.val, lt_trans hi1 k.isLt⟩ : Fin (n + 1)) = i := Fin.ext rfl
    change (σ ⟨i.val, lt_trans hi1 k.isLt⟩).val - 1 + 1 = (σ i).val
    rw [hidx] at hp ⊢
    omega
  · by_cases hi2 : i.val = k.val
    · have hik : i = k := Fin.ext hi2
      rw [hik, unsplitMin_eq]
      change (0 : Fin (n + 1)).val = (σ (σ.symm 0)).val
      rw [Equiv.apply_symm_apply]
    · have hik : k.val < i.val := by omega
      rw [unsplitMin_gt k A hA πL πR hik]
      have h1 : Aᶜ.orderEmbOfFin hB (πR ⟨i.val - k.val - 1, by omega⟩) = fR ⟨i.val - k.val - 1, by omega⟩ :=
        congrArg Subtype.val (eR.apply_symm_apply ⟨fR ⟨i.val - k.val - 1, by omega⟩, hfR_mem _⟩)
      rw [h1]
      have hidx : (⟨k.val + 1 + (i.val - k.val - 1), by have := i.isLt; omega⟩ : Fin (n + 1)) = i :=
        Fin.ext (by dsimp only; omega)
      have hp := hpos_ne ⟨k.val + 1 + (i.val - k.val - 1), by have := i.isLt; omega⟩
        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
      change (σ ⟨k.val + 1 + (i.val - k.val - 1), by have := i.isLt; omega⟩).val - 1 + 1 = (σ i).val
      rw [hidx] at hp ⊢
      omega

theorem isAndrePerm_ext_unsplitMin_iff {m : ℕ} (k : Fin (m + 1)) (A : Finset (Fin m))
    (hA : A.card = k.val) (πL : Equiv.Perm (Fin k.val)) (πR : Equiv.Perm (Fin (m - k.val))) :
    isAndrePerm (extPerm (unsplitMin k A hA πL πR)) ↔
      isAndrePerm πL ∧ isAndrePerm (extPerm πR) := by
  let σ := extPerm (unsplitMin k A hA πL πR)
  have hlast : (σ ⟨m + 1, by omega⟩).val = m + 1 := by
    have : (⟨m + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := rfl
    rw [this, extPerm_apply_last]; rfl
  have h6 := prove_claim_6 (m + 2) (by omega) σ hlast
  have hpos1 : (σ.symm ⟨0, by omega⟩).val = k.val := by
    have h0 : σ k.castSucc = ⟨0, by omega⟩ := by
      rw [extPerm_apply_lt _ k.isLt]
      have hk_eq : (⟨k.castSucc.val, k.isLt⟩ : Fin (m + 1)) = k := Fin.ext rfl
      rw [hk_eq, unsplitMin_eq]; rfl
    have := σ.injective (h0.trans (Equiv.apply_symm_apply σ ⟨0, by omega⟩).symm)
    exact (congrArg Fin.val this).symm
  dsimp only at h6
  rw [h6]
  simp only [hpos1]
  have hL_iff : isAndreList ((permList σ).take k.val) ↔ isAndrePerm πL := by
    have hlenL : ((permList σ).take k.val).length = (permList πL).length := by
      simp [List.length_take, permList_length]; omega
    refine isAndreList_order_iso hlenL fun i j => ?_
    have hi : i.val < k.val := by
      have := i.isLt; simp only [List.length_take, permList_length] at this; omega
    have hj : j.val < k.val := by
      have := j.isLt; simp only [List.length_take, permList_length] at this; omega
    simp only [List.getElem_take, permList_getElem]
    rw [extPerm_apply_lt _ (lt_trans hi k.isLt), extPerm_apply_lt _ (lt_trans hj k.isLt),
      unsplitMin_lt k A hA πL πR hi, unsplitMin_lt k A hA πL πR hj]
    change (A.orderEmbOfFin hA (πL ⟨i.val, hi⟩)).val + 1 + 1 ≤
        (A.orderEmbOfFin hA (πL ⟨j.val, hj⟩)).val + 1 + 1 ↔
      (πL ⟨i.val, hi⟩).val + 1 ≤ (πL ⟨j.val, hj⟩).val + 1
    have hord := (A.orderEmbOfFin hA).le_iff_le (a := πL ⟨i.val, hi⟩) (b := πL ⟨j.val, hj⟩)
    change (A.orderEmbOfFin hA (πL ⟨i.val, hi⟩)).val ≤ (A.orderEmbOfFin hA (πL ⟨j.val, hj⟩)).val ↔
      (πL ⟨i.val, hi⟩).val ≤ (πL ⟨j.val, hj⟩).val at hord
    omega
  have hR_iff : isAndreList ((permList σ).drop (k.val + 1)) ↔ isAndrePerm (extPerm πR) := by
    have hB : Aᶜ.card = m - k.val := by rw [Finset.card_compl, Fintype.card_fin, hA]
    have hlenR : ((permList σ).drop (k.val + 1)).length = (permList (extPerm πR)).length := by
      simp [List.length_drop, permList_length]; omega
    refine isAndreList_order_iso hlenR fun i j => ?_
    have hi : i.val < m - k.val + 1 := by
      have := i.isLt; simp only [List.length_drop, permList_length] at this; omega
    have hj : j.val < m - k.val + 1 := by
      have := j.isLt; simp only [List.length_drop, permList_length] at this; omega
    simp only [List.getElem_drop, permList_getElem]
    by_cases hi' : i.val < m - k.val <;> by_cases hj' : j.val < m - k.val
    · have hil : k.val + 1 + i.val < m + 1 := by omega
      have hjl : k.val + 1 + j.val < m + 1 := by omega
      rw [extPerm_apply_lt _ hil, extPerm_apply_lt _ hjl,
        unsplitMin_gt k A hA πL πR (by dsimp only; omega), unsplitMin_gt k A hA πL πR (by dsimp only; omega),
        extPerm_apply_lt πR hi', extPerm_apply_lt πR hj']
      have hi_eq : (⟨(⟨k.val + 1 + i.val, hil⟩ : Fin (m + 1)).val - k.val - 1, by dsimp only; omega⟩ : Fin (m - k.val)) =
          ⟨i.val, hi'⟩ := Fin.ext (by dsimp only; omega)
      have hj_eq : (⟨(⟨k.val + 1 + j.val, hjl⟩ : Fin (m + 1)).val - k.val - 1, by dsimp only; omega⟩ : Fin (m - k.val)) =
          ⟨j.val, hj'⟩ := Fin.ext (by dsimp only; omega)
      rw [hi_eq, hj_eq]
      have hord := (Aᶜ.orderEmbOfFin hB).le_iff_le (a := πR ⟨i.val, hi'⟩) (b := πR ⟨j.val, hj'⟩)
      change (Aᶜ.orderEmbOfFin hB (πR ⟨i.val, hi'⟩)).val ≤ (Aᶜ.orderEmbOfFin hB (πR ⟨j.val, hj'⟩)).val ↔
        (πR ⟨i.val, hi'⟩).val ≤ (πR ⟨j.val, hj'⟩).val at hord
      change (Aᶜ.orderEmbOfFin hB (πR ⟨i.val, hi'⟩)).val + 1 + 1 ≤
          (Aᶜ.orderEmbOfFin hB (πR ⟨j.val, hj'⟩)).val + 1 + 1 ↔
        (πR ⟨i.val, hi'⟩).val + 1 ≤ (πR ⟨j.val, hj'⟩).val + 1
      omega
    · have hil : k.val + 1 + i.val < m + 1 := by omega
      have hjl : (⟨k.val + 1 + j.val, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
        Fin.ext (by change k.val + 1 + j.val = m + 1; omega)
      have hj_last : (⟨j.val, hj⟩ : Fin (m - k.val + 1)) = Fin.last (m - k.val) :=
        Fin.ext (by change j.val = m - k.val; omega)
      rw [extPerm_apply_lt _ hil, hjl, extPerm_apply_last, extPerm_apply_lt πR hi', hj_last, extPerm_apply_last]
      have h1 := (unsplitMin k A hA πL πR ⟨k.val + 1 + i.val, hil⟩).isLt
      have h2 := (πR ⟨i.val, hi'⟩).isLt
      change (unsplitMin k A hA πL πR ⟨k.val + 1 + i.val, hil⟩).val + 1 ≤ m + 1 + 1 ↔
        (πR ⟨i.val, hi'⟩).val + 1 ≤ m - k.val + 1
      omega
    · have hjl : k.val + 1 + j.val < m + 1 := by omega
      have hil : (⟨k.val + 1 + i.val, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
        Fin.ext (by change k.val + 1 + i.val = m + 1; omega)
      have hi_last : (⟨i.val, hi⟩ : Fin (m - k.val + 1)) = Fin.last (m - k.val) :=
        Fin.ext (by change i.val = m - k.val; omega)
      rw [hil, extPerm_apply_last, extPerm_apply_lt _ hjl, hi_last, extPerm_apply_last, extPerm_apply_lt πR hj']
      have h1 := (unsplitMin k A hA πL πR ⟨k.val + 1 + j.val, hjl⟩).isLt
      have h2 := (πR ⟨j.val, hj'⟩).isLt
      change m + 1 + 1 ≤ (unsplitMin k A hA πL πR ⟨k.val + 1 + j.val, hjl⟩).val + 1 ↔
        m - k.val + 1 ≤ (πR ⟨j.val, hj'⟩).val + 1
      omega
    · have hil : (⟨k.val + 1 + i.val, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
        Fin.ext (by change k.val + 1 + i.val = m + 1; omega)
      have hjl : (⟨k.val + 1 + j.val, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
        Fin.ext (by change k.val + 1 + j.val = m + 1; omega)
      have hi_last : (⟨i.val, hi⟩ : Fin (m - k.val + 1)) = Fin.last (m - k.val) :=
        Fin.ext (by change i.val = m - k.val; omega)
      have hj_last : (⟨j.val, hj⟩ : Fin (m - k.val + 1)) = Fin.last (m - k.val) :=
        Fin.ext (by change j.val = m - k.val; omega)
      rw [hil, hjl, hi_last, hj_last, extPerm_apply_last, extPerm_apply_last]
      simp
  rw [hL_iff, hR_iff]

theorem andreCount_rec (m : ℕ) :
    andreCount (m + 2) =
      ∑ k ∈ Finset.range (m + 1), m.choose k * andreCount k * andreCount (m + 1 - k) := by
  classical
  rw [← andreAvoid_card_eq_andreCount_succ (m + 1)]
  have hsum_k :
      (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
        meshCount 3 pat321 andreR (m + 1) π = 0).card =
      ∑ k : Fin (m + 1),
        (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
          meshCount 3 pat321 andreR (m + 1) π = 0 ∧ π k = 0).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h => ⟨π.symm 0, h, Equiv.apply_symm_apply π 0⟩, fun ⟨_, h, _⟩ => h⟩
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro π h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (π.injective (h1.2.2.trans h2.2.2.symm))
  have hconv :
      (∑ k : Fin (m + 1),
        (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
          meshCount 3 pat321 andreR (m + 1) π = 0 ∧ π k = 0).card) =
      ∑ k ∈ Finset.range (m + 1),
        if hk : k < m + 1 then
          (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
            meshCount 3 pat321 andreR (m + 1) π = 0 ∧ π ⟨k, hk⟩ = 0).card
        else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [k.isLt]
  rw [hsum_k, hconv]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  simp only [hk, ↓reduceDIte]
  let kf : Fin (m + 1) := ⟨k, hk⟩
  let S_A := (Finset.univ : Finset (Fin m)).powersetCard k
  let S_L := Finset.univ.filter fun πL : Equiv.Perm (Fin k) => isAndrePerm πL
  let S_R := Finset.univ.filter fun πR : Equiv.Perm (Fin (m - k)) =>
    meshCount 3 pat321 andreR (m - k) πR = 0
  have hcard_prod : (S_A ×ˢ (S_L ×ˢ S_R)).card = m.choose k * andreCount k * andreCount (m + 1 - k) := by
    rw [Finset.card_product, Finset.card_product, Finset.card_powersetCard, Finset.card_fin]
    have hRcard : S_R.card = andreCount (m - k + 1) := andreAvoid_card_eq_andreCount_succ (m - k)
    have hsub : m - k + 1 = m + 1 - k := by omega
    rw [hRcard, hsub]
    dsimp [S_L, andreCount]
    ring
  rw [← hcard_prod]
  symm
  refine Finset.card_bij
    (fun p hp =>
      unsplitMin kf p.1 ((Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2) p.2.1 p.2.2)
    ?_ ?_ ?_
  · intro ⟨A, πL, πR⟩ hp
    simp only [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_filter,
      Finset.mem_univ, true_and, S_A, S_L, S_R] at hp ⊢
    refine ⟨?_, unsplitMin_eq kf A hp.1.2 πL πR⟩
    rw [← isAndrePerm_extPerm_iff, isAndrePerm_ext_unsplitMin_iff]
    exact ⟨hp.2.1, (isAndrePerm_extPerm_iff πR).mpr hp.2.2⟩
  · intro ⟨A₁, πL₁, πR₁⟩ hp₁ ⟨A₂, πL₂, πR₂⟩ hp₂ heq
    have hA₁ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₁).1).2
    have hA₂ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₂).1).2
    have hinj := unsplitMin_inj heq
    have hAeq : A₁ = A₂ := hinj.2.1
    have hLeq : πL₁ = πL₂ := by ext i; exact hinj.2.2.1 i
    have hReq : πR₁ = πR₂ := by ext j; exact hinj.2.2.2 j
    subst hAeq; subst hLeq; subst hReq; rfl
  · intro π hπ
    rw [Finset.mem_filter] at hπ
    obtain ⟨k', A, hA, πL, πR, hπ_eq⟩ := unsplitMin_surj π
    have hk' : k' = kf := by
      have h1 : π k' = 0 := by rw [← hπ_eq, unsplitMin_eq]
      exact π.injective (h1.trans hπ.2.2.symm)
    subst hk'
    have hboth : isAndrePerm πL ∧ isAndrePerm (extPerm πR) := by
      rw [← isAndrePerm_ext_unsplitMin_iff kf A hA πL πR, hπ_eq, isAndrePerm_extPerm_iff]
      exact hπ.2.1
    refine ⟨⟨A, πL, πR⟩, ?_, hπ_eq⟩
    simp only [Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_filter, Finset.mem_univ, S_A, S_L, S_R]
    exact ⟨hA, hboth.1, (isAndrePerm_extPerm_iff πR).mp hboth.2⟩

theorem two_mul_andreCount (n : ℕ) (hn : 1 ≤ n) :
    2 * andreCount (n + 1) =
      ∑ k ∈ Finset.range (n + 1), n.choose k * andreCount k * andreCount (n - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := andreCount_rec m
  have h2 : andreCount (m + 2) =
      ∑ k ∈ Finset.Icc 1 (m + 1), m.choose (k - 1) * andreCount k * andreCount (m + 1 - k) := by
    rw [h1]
    refine Finset.sum_nbij' (fun k => m + 1 - k) (fun k => m + 1 - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k hk; rw [Finset.mem_range] at hk; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; omega
    · intro k hk
      rw [Finset.mem_range] at hk
      have hsub1 : m + 1 - k - 1 = m - k := by omega
      have hsub2 : m + 1 - (m + 1 - k) = k := by omega
      rw [hsub1, hsub2, Nat.choose_symm (by omega : k ≤ m)]
      ring
  have hsum :
      (∑ k ∈ Finset.range (m + 2), (m + 1).choose k * andreCount k * andreCount (m + 1 - k)) =
      (∑ k ∈ Finset.range (m + 1), m.choose k * andreCount k * andreCount (m + 1 - k)) +
      (∑ k ∈ Finset.Icc 1 (m + 1), m.choose (k - 1) * andreCount k * andreCount (m + 1 - k)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have hmid :
        (∑ k ∈ Finset.Icc 1 m, m.choose (k - 1) * andreCount k * andreCount (m + 1 - k)) =
        ∑ k ∈ Finset.range m, m.choose k * andreCount (k + 1) * andreCount (m - k) := by
      refine Finset.sum_nbij' (fun k => k - 1) (fun k => k + 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro k hk; rw [Finset.mem_Icc] at hk; omega
      · intro k _; omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have h1 : k - 1 + 1 = k := by omega
        have h2 : m - (k - 1) = m + 1 - k := by omega
        rw [h1, h2]
    rw [hmid]
    rw [Finset.sum_range_succ']
    have hcomb :
        (∑ k ∈ Finset.range m, (m + 1).choose (k + 1) * andreCount (k + 1) * andreCount (m + 1 - (k + 1))) =
        (∑ k ∈ Finset.range m, m.choose (k + 1) * andreCount (k + 1) * andreCount (m + 1 - (k + 1))) +
        (∑ k ∈ Finset.range m, m.choose k * andreCount (k + 1) * andreCount (m - k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : m + 1 - (k + 1) = m - k := by omega
      rw [hsub, Nat.choose_succ_succ]
      ring
    rw [hcomb]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.add_sub_cancel]
    ring
  rw [hsum, ← h1, ← h2]
  ring

/-- Reverse-alternating (up-down) permutation: π(0) < π(1) > π(2) < ... . -/
def isRevAlt {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, ∀ hi : i.val + 1 < n,
    if Even i.val then π i < π ⟨i.val + 1, hi⟩ else π ⟨i.val + 1, hi⟩ < π i

instance instDecidableIsRevAlt {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Decidable (isRevAlt π) := by
  unfold isRevAlt
  infer_instance

/-- Order-reversing involution on Fin n: x ↦ n - 1 - x. -/
def revFin (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := fun x => ⟨n - 1 - x.val, by omega⟩
  invFun := fun x => ⟨n - 1 - x.val, by omega⟩
  left_inv := fun x => Fin.ext (by dsimp only; have := x.isLt; omega)
  right_inv := fun x => Fin.ext (by dsimp only; have := x.isLt; omega)

theorem revFin_lt_iff {n : ℕ} (x y : Fin n) : revFin n x < revFin n y ↔ y < x := by
  change n - 1 - x.val < n - 1 - y.val ↔ y.val < x.val
  omega

theorem revAlt_card_eq_eulerNum (n : ℕ) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => isRevAlt π).card = eulerNum n := by
  dsimp [eulerNum]
  refine Finset.card_bij (fun π _ => π.trans (revFin n)) ?_ ?_ ?_
  · intro π hπ
    rw [Finset.mem_filter] at hπ ⊢
    refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
    have h := hπ.2 i hi
    by_cases he : Even i.val
    · simp only [he, ↓reduceIte, Equiv.trans_apply, revFin_lt_iff] at h ⊢
      exact h
    · simp only [he, ↓reduceIte, Equiv.trans_apply, revFin_lt_iff] at h ⊢
      exact h
  · intro π₁ _ π₂ _ h
    ext i
    have h1 := congrArg (fun f => f i) h
    simp only [Equiv.trans_apply] at h1
    exact congrArg Fin.val ((revFin n).injective h1)
  · intro σ hσ
    rw [Finset.mem_filter] at hσ
    refine ⟨σ.trans (revFin n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩, ?_⟩
    · have h := hσ.2 i hi
      by_cases he : Even i.val
      · simp only [he, ↓reduceIte, Equiv.trans_apply, revFin_lt_iff] at h ⊢
        exact h
      · simp only [he, ↓reduceIte, Equiv.trans_apply, revFin_lt_iff] at h ⊢
        exact h
    · ext i
      simp only [Equiv.trans_apply]
      change n - 1 - (n - 1 - (σ i).val) = (σ i).val
      omega

theorem two_mul_eulerNum (n : ℕ) (hn : 1 ≤ n) :
    2 * eulerNum (n + 1) =
      ∑ k ∈ Finset.range (n + 1), n.choose k * eulerNum k * eulerNum (n - k) := by
  let AltSet := Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => isAlternating σ
  let RevSet := Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => isRevAlt σ
  have hdisj : Disjoint AltSet RevSet := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    rw [Finset.mem_filter] at h1 h2
    have ha := h1.2 ⟨0, by omega⟩ (by dsimp only; omega)
    have hr := h2.2 ⟨0, by omega⟩ (by dsimp only; omega)
    have he0 : Even (0 : ℕ) := ⟨0, rfl⟩
    simp only [he0, ↓reduceIte] at ha hr
    exact absurd (lt_trans ha hr) (lt_irrefl _)
  have h2card : 2 * eulerNum (n + 1) = (AltSet ∪ RevSet).card := by
    rw [Finset.card_union_of_disjoint hdisj]
    have hr : RevSet.card = eulerNum (n + 1) := revAlt_card_eq_eulerNum (n + 1)
    have ha : AltSet.card = eulerNum (n + 1) := rfl
    omega
  rw [h2card]
  have hsum_k : (AltSet ∪ RevSet).card =
      ∑ k : Fin (n + 1),
        ((AltSet ∪ RevSet).filter fun σ => σ k = Fin.last n).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext σ
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun h => ⟨σ.symm (Fin.last n), h, Equiv.apply_symm_apply σ (Fin.last n)⟩, fun ⟨_, h, _⟩ => h⟩
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro σ h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (σ.injective (h1.2.trans h2.2.symm))
  have hconv :
      (∑ k : Fin (n + 1),
        ((AltSet ∪ RevSet).filter fun σ => σ k = Fin.last n).card) =
      ∑ k ∈ Finset.range (n + 1),
        if hk : k < n + 1 then
          ((AltSet ∪ RevSet).filter fun σ => σ ⟨k, hk⟩ = Fin.last n).card
        else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [k.isLt]
  rw [hsum_k, hconv]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  simp only [hk, ↓reduceDIte]
  let kf : Fin (n + 1) := ⟨k, hk⟩
  have hkf : kf.val = k := rfl
  let S_A := (Finset.univ : Finset (Fin n)).powersetCard k
  by_cases hkeven : Even k
  · let S_L := Finset.univ.filter fun πL : Equiv.Perm (Fin k) => isAlternating πL
    let S_R := Finset.univ.filter fun πR : Equiv.Perm (Fin (n - k)) => isRevAlt πR
    have hprod : (S_A ×ˢ (S_L ×ˢ S_R)).card = n.choose k * eulerNum k * eulerNum (n - k) := by
      rw [Finset.card_product, Finset.card_product, Finset.card_powersetCard, Finset.card_fin,
        revAlt_card_eq_eulerNum (n - k)]
      dsimp [S_L, eulerNum]; ring
    rw [← hprod]; symm
    refine Finset.card_bij
      (fun p hp =>
        unsplitMax kf p.1 ((Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2) p.2.1 p.2.2)
      ?_ ?_ ?_
    · intro ⟨A, πL, πR⟩ hp
      simp only [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_filter,
        Finset.mem_univ, true_and, S_A, S_L, S_R] at hp
      rw [Finset.mem_filter, Finset.mem_union]
      refine ⟨Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩), unsplitMax_eq kf A hp.1.2 πL πR⟩
      by_cases hi1 : i.val + 1 < k
      · rw [unsplitMax_lt kf A hp.1.2 πL πR (by dsimp [kf]; exact hi1),
          unsplitMax_lt kf A hp.1.2 πL πR (by dsimp [kf]; omega)]
        have hL := hp.2.1 ⟨i.val, by omega⟩ hi1
        by_cases he : Even i.val
        · simp only [he, ↓reduceIte] at hL ⊢
          exact Fin.castSucc_lt_castSucc_iff.mpr ((A.orderEmbOfFin hp.1.2).strictMono hL)
        · simp only [he, ↓reduceIte] at hL ⊢
          exact Fin.castSucc_lt_castSucc_iff.mpr ((A.orderEmbOfFin hp.1.2).strictMono hL)
      · by_cases hi2 : i.val + 1 = k
        · have hodd : ¬ Even i.val := by
            rcases hkeven with ⟨t, ht⟩
            intro ⟨s, hs⟩; omega
          simp only [hodd, ↓reduceIte]
          have heq_k : (⟨i.val + 1, hi⟩ : Fin (n + 1)) = kf := Fin.ext hi2
          rw [heq_k, unsplitMax_eq, unsplitMax_lt kf A hp.1.2 πL πR (by dsimp [kf]; omega)]
          exact Fin.castSucc_lt_last _
        · by_cases hi3 : i.val = k
          · simp only [hi3, hkeven, ↓reduceIte]
            have heq_k : i = kf := Fin.ext hi3
            rw [show unsplitMax kf A hp.1.2 πL πR i = Fin.last n by rw [heq_k, unsplitMax_eq],
              unsplitMax_gt kf A hp.1.2 πL πR (by dsimp [kf]; omega)]
            exact Fin.castSucc_lt_last _
          · have hgt : k < i.val := by omega
            have hB : Aᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hp.1.2]
            rw [unsplitMax_gt kf A hp.1.2 πL πR (by dsimp [kf]; omega),
              unsplitMax_gt kf A hp.1.2 πL πR (by dsimp [kf]; exact hgt)]
            have hR := hp.2.2 ⟨i.val - k - 1, by omega⟩ (by dsimp only; omega)
            have hidx : (⟨(⟨i.val + 1, hi⟩ : Fin (n + 1)).val - kf.val - 1, by dsimp [kf]; omega⟩ : Fin (n - kf.val)) =
                ⟨i.val - k - 1 + 1, by dsimp [kf]; omega⟩ :=
              Fin.ext (by dsimp [kf]; omega)
            rw [hidx]
            have hpar : Even (i.val - k - 1) ↔ ¬ Even i.val := by
              rcases hkeven with ⟨t, ht⟩
              constructor
              · rintro ⟨s, hs⟩ ⟨r, hr⟩; omega
              · intro hne
                have hmod : i.val % 2 = 1 := by
                  by_contra hm; apply hne; exact ⟨i.val / 2, by omega⟩
                exact ⟨(i.val - k - 1) / 2, by omega⟩
            by_cases he : Even i.val
            · have hne : ¬ Even (i.val - k - 1) := fun h => hpar.mp h he
              simp only [he, hne, ↓reduceIte] at hR ⊢
              exact Fin.castSucc_lt_castSucc_iff.mpr ((Aᶜ.orderEmbOfFin hB).strictMono hR)
            · have he' : Even (i.val - k - 1) := hpar.mpr he
              simp only [he, he', ↓reduceIte] at hR ⊢
              exact Fin.castSucc_lt_castSucc_iff.mpr ((Aᶜ.orderEmbOfFin hB).strictMono hR)
    · intro ⟨A₁, πL₁, πR₁⟩ hp₁ ⟨A₂, πL₂, πR₂⟩ hp₂ heq
      have hinj := unsplitMax_inj heq
      have hAeq : A₁ = A₂ := hinj.2.1
      have hLeq : πL₁ = πL₂ := by ext i; exact hinj.2.2.1 i
      have hReq : πR₁ = πR₂ := by ext j; exact hinj.2.2.2 j
      subst hAeq; subst hLeq; subst hReq; rfl
    · intro σ hσ
      rw [Finset.mem_filter, Finset.mem_union] at hσ
      have hAlt : isAlternating σ := by
        rcases hσ.1 with h1 | h2
        · exact (Finset.mem_filter.mp h1).2
        · exfalso
          have hrev := (Finset.mem_filter.mp h2).2
          by_cases hk0 : k = 0
          · have h0 := hrev ⟨0, by omega⟩ (by dsimp only; omega)
            have he0 : Even (0 : ℕ) := ⟨0, rfl⟩
            simp only [he0, ↓reduceIte] at h0
            have hkf0 : (⟨0, by omega⟩ : Fin (n + 1)) = kf := Fin.ext hk0.symm
            rw [show σ ⟨0, by omega⟩ = Fin.last n by rw [hkf0, hσ.2]] at h0
            have hlt := (σ ⟨1, by omega⟩).isLt
            change n < (σ ⟨1, by omega⟩).val at h0; omega
          · have hkm : ¬ Even (k - 1) := by
              rcases hkeven with ⟨t, ht⟩
              intro ⟨s, hs⟩; omega
            have h1 := hrev ⟨k - 1, by omega⟩ (by dsimp only; omega)
            simp only [hkm, ↓reduceIte] at h1
            have heq : (⟨k - 1 + 1, by omega⟩ : Fin (n + 1)) = kf := Fin.ext (by dsimp [kf]; omega)
            rw [heq, hσ.2] at h1
            have hlt := (σ ⟨k - 1, by omega⟩).isLt
            change n < (σ ⟨k - 1, by omega⟩).val at h1; omega
      obtain ⟨k', A, hA, πL, πR, hσ_eq⟩ := unsplitMax_surj σ
      have hk' : k' = kf := by
        have h1 : σ k' = Fin.last n := by rw [← hσ_eq, unsplitMax_eq]
        exact σ.injective (h1.trans hσ.2.symm)
      subst hk'
      have hB : Aᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hA]
      have hL : isAlternating πL := by
        intro i hi
        have h1 := hAlt ⟨i.val, by omega⟩ (by dsimp only; omega)
        rw [← hσ_eq, unsplitMax_lt kf A hA πL πR (by dsimp [kf]; exact hi),
          unsplitMax_lt kf A hA πL πR (by dsimp [kf]; omega)] at h1
        by_cases he : Even i.val
        · simp only [he, ↓reduceIte] at h1 ⊢
          exact (A.orderEmbOfFin hA).lt_iff_lt.mp (Fin.castSucc_lt_castSucc_iff.mp h1)
        · simp only [he, ↓reduceIte] at h1 ⊢
          exact (A.orderEmbOfFin hA).lt_iff_lt.mp (Fin.castSucc_lt_castSucc_iff.mp h1)
      have hR : isRevAlt πR := by
        intro i hi
        have h1 := hAlt ⟨k + 1 + i.val, by omega⟩ (by dsimp only; omega)
        rw [← hσ_eq, unsplitMax_gt kf A hA πL πR (by dsimp [kf]; omega),
          unsplitMax_gt kf A hA πL πR (by dsimp [kf]; omega)] at h1
        have hi1 : (⟨(⟨k + 1 + i.val, by omega⟩ : Fin (n + 1)).val - kf.val - 1, by dsimp [kf]; omega⟩ : Fin (n - kf.val)) = i :=
          Fin.ext (by dsimp [kf]; omega)
        have hi2 : (⟨(⟨k + 1 + i.val + 1, by omega⟩ : Fin (n + 1)).val - kf.val - 1, by dsimp [kf]; omega⟩ : Fin (n - kf.val)) =
            ⟨i.val + 1, hi⟩ := Fin.ext (by dsimp [kf]; omega)
        rw [hi1, hi2] at h1
        have hpar : Even (k + 1 + i.val) ↔ ¬ Even i.val := by
          rcases hkeven with ⟨t, ht⟩
          constructor
          · rintro ⟨s, hs⟩ ⟨r, hr⟩; omega
          · intro hne
            have hmod : i.val % 2 = 1 := by
              by_contra hm; apply hne; exact ⟨i.val / 2, by omega⟩
            exact ⟨(k + 1 + i.val) / 2, by omega⟩
        by_cases he : Even i.val
        · have hne : ¬ Even (k + 1 + i.val) := fun h => hpar.mp h he
          simp only [he, hne, ↓reduceIte] at h1 ⊢
          exact (Aᶜ.orderEmbOfFin hB).lt_iff_lt.mp (Fin.castSucc_lt_castSucc_iff.mp h1)
        · have he' : Even (k + 1 + i.val) := hpar.mpr he
          simp only [he, he', ↓reduceIte] at h1 ⊢
          exact (Aᶜ.orderEmbOfFin hB).lt_iff_lt.mp (Fin.castSucc_lt_castSucc_iff.mp h1)
      refine ⟨⟨A, πL, πR⟩, ?_, hσ_eq⟩
      simp only [Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_filter, Finset.mem_univ, S_A, S_L, S_R]
      exact ⟨hA, hL, hR⟩
  · let S_L := Finset.univ.filter fun πL : Equiv.Perm (Fin k) => isRevAlt πL
    let S_R := Finset.univ.filter fun πR : Equiv.Perm (Fin (n - k)) => isRevAlt πR
    have hprod : (S_A ×ˢ (S_L ×ˢ S_R)).card = n.choose k * eulerNum k * eulerNum (n - k) := by
      rw [Finset.card_product, Finset.card_product, Finset.card_powersetCard, Finset.card_fin,
        revAlt_card_eq_eulerNum k, revAlt_card_eq_eulerNum (n - k)]
      ring
    rw [← hprod]; symm
    refine Finset.card_bij
      (fun p hp =>
        unsplitMax kf p.1 ((Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2) p.2.1 p.2.2)
      ?_ ?_ ?_
    · intro ⟨A, πL, πR⟩ hp
      simp only [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_filter,
        Finset.mem_univ, true_and, S_A, S_L, S_R] at hp
      rw [Finset.mem_filter, Finset.mem_union]
      refine ⟨Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩), unsplitMax_eq kf A hp.1.2 πL πR⟩
      by_cases hi1 : i.val + 1 < k
      · rw [unsplitMax_lt kf A hp.1.2 πL πR (by dsimp [kf]; omega),
          unsplitMax_lt kf A hp.1.2 πL πR (by dsimp [kf]; exact hi1)]
        have hL := hp.2.1 ⟨i.val, by omega⟩ hi1
        by_cases he : Even i.val
        · simp only [he, ↓reduceIte] at hL ⊢
          exact Fin.castSucc_lt_castSucc_iff.mpr ((A.orderEmbOfFin hp.1.2).strictMono hL)
        · simp only [he, ↓reduceIte] at hL ⊢
          exact Fin.castSucc_lt_castSucc_iff.mpr ((A.orderEmbOfFin hp.1.2).strictMono hL)
      · by_cases hi2 : i.val + 1 = k
        · have heven_i : Even i.val := by
            have hmod : k % 2 = 1 := by
              by_contra hne; apply hkeven; exact ⟨k / 2, by omega⟩
            exact ⟨i.val / 2, by omega⟩
          simp only [heven_i, ↓reduceIte]
          have heq_k : (⟨i.val + 1, hi⟩ : Fin (n + 1)) = kf := Fin.ext hi2
          rw [heq_k, unsplitMax_eq, unsplitMax_lt kf A hp.1.2 πL πR (by dsimp [kf]; omega)]
          exact Fin.castSucc_lt_last _
        · by_cases hi3 : i.val = k
          · simp only [hi3, hkeven, ↓reduceIte]
            have heq_k : i = kf := Fin.ext hi3
            rw [show unsplitMax kf A hp.1.2 πL πR i = Fin.last n by rw [heq_k, unsplitMax_eq],
              unsplitMax_gt kf A hp.1.2 πL πR (by dsimp [kf]; omega)]
            exact Fin.castSucc_lt_last _
          · have hgt : k < i.val := by omega
            have hB : Aᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hp.1.2]
            rw [unsplitMax_gt kf A hp.1.2 πL πR (by dsimp [kf]; exact hgt),
              unsplitMax_gt kf A hp.1.2 πL πR (by dsimp [kf]; omega)]
            have hR := hp.2.2 ⟨i.val - k - 1, by omega⟩ (by dsimp only; omega)
            have hidx : (⟨(⟨i.val + 1, hi⟩ : Fin (n + 1)).val - kf.val - 1, by dsimp [kf]; omega⟩ : Fin (n - kf.val)) =
                ⟨i.val - k - 1 + 1, by dsimp [kf]; omega⟩ :=
              Fin.ext (by dsimp [kf]; omega)
            rw [hidx]
            have hkmod : k % 2 = 1 := by
              by_contra hne; apply hkeven; exact ⟨k / 2, by omega⟩
            have hpar : Even (i.val - k - 1) ↔ Even i.val := by
              constructor
              · rintro ⟨s, hs⟩; exact ⟨i.val / 2, by omega⟩
              · rintro ⟨s, hs⟩; exact ⟨(i.val - k - 1) / 2, by omega⟩
            by_cases he : Even i.val
            · have he' : Even (i.val - k - 1) := hpar.mpr he
              simp only [he, he', ↓reduceIte] at hR ⊢
              exact Fin.castSucc_lt_castSucc_iff.mpr ((Aᶜ.orderEmbOfFin hB).strictMono hR)
            · have hne : ¬ Even (i.val - k - 1) := fun h => he (hpar.mp h)
              simp only [he, hne, ↓reduceIte] at hR ⊢
              exact Fin.castSucc_lt_castSucc_iff.mpr ((Aᶜ.orderEmbOfFin hB).strictMono hR)
    · intro ⟨A₁, πL₁, πR₁⟩ hp₁ ⟨A₂, πL₂, πR₂⟩ hp₂ heq
      have hinj := unsplitMax_inj heq
      have hAeq : A₁ = A₂ := hinj.2.1
      have hLeq : πL₁ = πL₂ := by ext i; exact hinj.2.2.1 i
      have hReq : πR₁ = πR₂ := by ext j; exact hinj.2.2.2 j
      subst hAeq; subst hLeq; subst hReq; rfl
    · intro σ hσ
      rw [Finset.mem_filter, Finset.mem_union] at hσ
      have hkmod : k % 2 = 1 := by
        by_contra hne; apply hkeven; exact ⟨k / 2, by omega⟩
      have hRev : isRevAlt σ := by
        rcases hσ.1 with h1 | h2
        · exfalso
          have halt := (Finset.mem_filter.mp h1).2
          have hkm : Even (k - 1) := ⟨(k - 1) / 2, by omega⟩
          have h1 := halt ⟨k - 1, by omega⟩ (by dsimp only; omega)
          simp only [hkm, ↓reduceIte] at h1
          have heq : (⟨k - 1 + 1, by omega⟩ : Fin (n + 1)) = kf := Fin.ext (by dsimp [kf]; omega)
          rw [heq, hσ.2] at h1
          have hlt := (σ ⟨k - 1, by omega⟩).isLt
          change n < (σ ⟨k - 1, by omega⟩).val at h1; omega
        · exact (Finset.mem_filter.mp h2).2
      obtain ⟨k', A, hA, πL, πR, hσ_eq⟩ := unsplitMax_surj σ
      have hk' : k' = kf := by
        have h1 : σ k' = Fin.last n := by rw [← hσ_eq, unsplitMax_eq]
        exact σ.injective (h1.trans hσ.2.symm)
      subst hk'
      have hB : Aᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hA]
      have hL : isRevAlt πL := by
        intro i hi
        have h1 := hRev ⟨i.val, by omega⟩ (by dsimp only; omega)
        rw [← hσ_eq, unsplitMax_lt kf A hA πL πR (by dsimp [kf]; omega),
          unsplitMax_lt kf A hA πL πR (by dsimp [kf]; exact hi)] at h1
        by_cases he : Even i.val
        · simp only [he, ↓reduceIte] at h1 ⊢
          exact (A.orderEmbOfFin hA).lt_iff_lt.mp (Fin.castSucc_lt_castSucc_iff.mp h1)
        · simp only [he, ↓reduceIte] at h1 ⊢
          exact (A.orderEmbOfFin hA).lt_iff_lt.mp (Fin.castSucc_lt_castSucc_iff.mp h1)
      have hR : isRevAlt πR := by
        intro i hi
        have h1 := hRev ⟨k + 1 + i.val, by omega⟩ (by dsimp only; omega)
        rw [← hσ_eq, unsplitMax_gt kf A hA πL πR (by dsimp [kf]; omega),
          unsplitMax_gt kf A hA πL πR (by dsimp [kf]; omega)] at h1
        have hi1 : (⟨(⟨k + 1 + i.val, by omega⟩ : Fin (n + 1)).val - kf.val - 1, by dsimp [kf]; omega⟩ : Fin (n - kf.val)) = i :=
          Fin.ext (by dsimp [kf]; omega)
        have hi2 : (⟨(⟨k + 1 + i.val + 1, by omega⟩ : Fin (n + 1)).val - kf.val - 1, by dsimp [kf]; omega⟩ : Fin (n - kf.val)) =
            ⟨i.val + 1, hi⟩ := Fin.ext (by dsimp [kf]; omega)
        rw [hi1, hi2] at h1
        have hpar : Even (k + 1 + i.val) ↔ Even i.val := by
          constructor
          · rintro ⟨s, hs⟩; exact ⟨i.val / 2, by omega⟩
          · rintro ⟨s, hs⟩; exact ⟨(k + 1 + i.val) / 2, by omega⟩
        by_cases he : Even i.val
        · have he' : Even (k + 1 + i.val) := hpar.mpr he
          simp only [he, he', ↓reduceIte] at h1 ⊢
          exact (Aᶜ.orderEmbOfFin hB).lt_iff_lt.mp (Fin.castSucc_lt_castSucc_iff.mp h1)
        · have hne : ¬ Even (k + 1 + i.val) := fun h => he (hpar.mp h)
          simp only [he, hne, ↓reduceIte] at h1 ⊢
          exact (Aᶜ.orderEmbOfFin hB).lt_iff_lt.mp (Fin.castSucc_lt_castSucc_iff.mp h1)
      refine ⟨⟨A, πL, πR⟩, ?_, hσ_eq⟩
      simp only [Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_filter, Finset.mem_univ, S_A, S_L, S_R]
      exact ⟨hA, hL, hR⟩

theorem andreCount_eq_eulerNum : ∀ n : ℕ, andreCount n = eulerNum n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      have h1 : andreCount 0 = 1 := by
        dsimp [andreCount]
        have hf : (Finset.univ.filter fun π : Equiv.Perm (Fin 0) => isAndrePerm π) = Finset.univ := by
          ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          intro i _ _; have hi : i.val < 0 := by simpa [permList_length] using i.isLt
          omega
        rw [hf, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; rfl
      have h2 : eulerNum 0 = 1 := by decide
      rw [h1, h2]
    | 1 =>
      have h1 : andreCount 1 = 1 := by
        dsimp [andreCount]
        have hf : (Finset.univ.filter fun π : Equiv.Perm (Fin 1) => isAndrePerm π) = Finset.univ := by
          ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          intro i k1 hk1
          have hi : i.val < 1 := by simpa [permList_length] using i.isLt
          have hlt := hk1.1; omega
        rw [hf, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; rfl
      have h2 : eulerNum 1 = 1 := by decide
      rw [h1, h2]
    | m + 2 =>
      have ha : 2 * andreCount (m + 2) =
          ∑ k ∈ Finset.range (m + 2), (m + 1).choose k * andreCount k * andreCount (m + 1 - k) :=
        two_mul_andreCount (m + 1) (by omega)
      have he : 2 * eulerNum (m + 2) =
          ∑ k ∈ Finset.range (m + 2), (m + 1).choose k * eulerNum k * eulerNum (m + 1 - k) :=
        two_mul_eulerNum (m + 1) (by omega)
      have hsum :
          (∑ k ∈ Finset.range (m + 2), (m + 1).choose k * andreCount k * andreCount (m + 1 - k)) =
          ∑ k ∈ Finset.range (m + 2), (m + 1).choose k * eulerNum k * eulerNum (m + 1 - k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [ih k (by omega), ih (m + 1 - k) (by omega)]
      omega

theorem prove_claim_8 : claim_8 := by
  intro n
  rw [andreAvoid_card_eq_andreCount_succ, andreCount_eq_eulerNum]


/-! ## Proofs of Claims 9 and 10 (Lemma 9 and Theorem 10: S_n(M, I), ci, ca, ψ) -/

theorem inSnMI_rlm_strictAnti {n : ℕ} {M I : Finset (Fin n)} {π : Equiv.Perm (Fin n)}
    (hπ : inSnMI M I π) {i j : Fin n} (hi : i ∈ I) (hij : i < j) : π j < π i := by
  have hi' : i ∈ rlmPos π := hπ.2.symm ▸ hi
  rw [rlmPos, Finset.mem_filter] at hi'
  exact hi'.2 j hij

theorem inSnMI_mem_M_of_mem_I {n : ℕ} {M I : Finset (Fin n)} {π : Equiv.Perm (Fin n)}
    (hπ : inSnMI M I π) {i : Fin n} (hi : i ∈ I) : π i ∈ M := by
  rw [← hπ.1, rlmVal, hπ.2]
  exact Finset.mem_image_of_mem π hi

theorem inSnMI_symm_mem_I {n : ℕ} {M I : Finset (Fin n)} {π : Equiv.Perm (Fin n)}
    (hπ : inSnMI M I π) {m : Fin n} (hm : m ∈ M) : π.symm m ∈ I := by
  rw [← hπ.1, rlmVal, hπ.2, Finset.mem_image] at hm
  rcases hm with ⟨i, hi, rfl⟩
  simpa using hi

theorem inSnMI_symm_strictAnti {n : ℕ} {M I : Finset (Fin n)} {π : Equiv.Perm (Fin n)}
    (hπ : inSnMI M I π) {m₁ m₂ : Fin n} (hm₁ : m₁ ∈ M) (hm₂ : m₂ ∈ M) (hlt : m₁ < m₂) :
    π.symm m₂ < π.symm m₁ := by
  by_contra hge
  rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt'
  · have := congrArg π heq
    simp only [Equiv.apply_symm_apply] at this
    exact ne_of_lt hlt this
  · have h := inSnMI_rlm_strictAnti hπ (inSnMI_symm_mem_I hπ hm₁) hlt'
    simp only [Equiv.apply_symm_apply] at h
    exact absurd (lt_trans hlt h) (lt_irrefl _)

theorem inSnMI_eq_on_I {n : ℕ} {M I : Finset (Fin n)} {π σ : Equiv.Perm (Fin n)}
    (hπ : inSnMI M I π) (hσ : inSnMI M I σ) :
    (∀ i ∈ I, π i = σ i) ∧ (∀ m ∈ M, π.symm m = σ.symm m) := by
  have hI : ∀ i ∈ I, π i = σ i := by
    intro i hi
    have hcard_eq : ∀ τ : Equiv.Perm (Fin n), inSnMI M I τ →
        (M.filter (· < τ i)).card = (I.filter (i < ·)).card := by
      intro τ hτ
      refine Finset.card_bij (fun m _ => τ.symm m) ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_filter] at hm ⊢
        refine ⟨inSnMI_symm_mem_I hτ hm.1, ?_⟩
        have := inSnMI_symm_strictAnti hτ hm.1 (inSnMI_mem_M_of_mem_I hτ hi) hm.2
        simpa using this
      · intro m₁ _ m₂ _ h; exact τ.symm.injective h
      · intro j hj
        rw [Finset.mem_filter] at hj
        refine ⟨τ j, Finset.mem_filter.mpr ⟨inSnMI_mem_M_of_mem_I hτ hj.1,
          inSnMI_rlm_strictAnti hτ hi hj.2⟩, Equiv.symm_apply_apply τ j⟩
    have hc : (M.filter (· < π i)).card = (M.filter (· < σ i)).card :=
      (hcard_eq π hπ).trans (hcard_eq σ hσ).symm
    have h1 := inSnMI_mem_M_of_mem_I hπ hi
    have h2 := inSnMI_mem_M_of_mem_I hσ hi
    rcases lt_trichotomy (π i) (σ i) with hlt | heq | hgt
    · exact absurd ((card_filter_lt_iff_lt M h1 h2).mpr hlt) (by rw [hc]; exact lt_irrefl _)
    · exact heq
    · exact absurd ((card_filter_lt_iff_lt M h2 h1).mpr hgt) (by rw [hc]; exact lt_irrefl _)
  refine ⟨hI, fun m hm => ?_⟩
  have hi := inSnMI_symm_mem_I hπ hm
  have h1 := hI (π.symm m) hi
  simp only [Equiv.apply_symm_apply] at h1
  exact (σ.symm_apply_eq.mpr h1).symm

theorem M_filter_gt_nonempty {n : ℕ} (hn : 1 ≤ n) {M : Finset (Fin n)}
    (hMtop : ⟨n - 1, by omega⟩ ∈ M) {y : Fin n} (hy : y ∉ M) :
    (M.filter (y < ·)).Nonempty := by
  refine ⟨⟨n - 1, by omega⟩, Finset.mem_filter.mpr ⟨hMtop, ?_⟩⟩
  have hne : y ≠ ⟨n - 1, by omega⟩ := fun h => hy (h ▸ hMtop)
  have hlt := y.isLt
  have hne_val : y.val ≠ n - 1 := fun hv => hne (Fin.ext hv)
  exact Fin.lt_def.mpr (by dsimp only; omega)

/-- Smallest right-to-left maximum value in M strictly greater than y. -/
def nextRLM {n : ℕ} (hn : 1 ≤ n) (M : Finset (Fin n)) (hMtop : ⟨n - 1, by omega⟩ ∈ M)
    (y : Fin n) (hy : y ∉ M) : Fin n :=
  (M.filter (y < ·)).min' (M_filter_gt_nonempty hn hMtop hy)

theorem nextRLM_mem {n : ℕ} (hn : 1 ≤ n) {M : Finset (Fin n)} (hMtop : ⟨n - 1, by omega⟩ ∈ M)
    {y : Fin n} (hy : y ∉ M) :
    nextRLM hn M hMtop y hy ∈ M ∧ y < nextRLM hn M hMtop y hy := by
  have h := Finset.min'_mem (M.filter (y < ·)) (M_filter_gt_nonempty hn hMtop hy)
  exact Finset.mem_filter.mp h

theorem nextRLM_le {n : ℕ} (hn : 1 ≤ n) {M : Finset (Fin n)} (hMtop : ⟨n - 1, by omega⟩ ∈ M)
    {y : Fin n} (hy : y ∉ M) {m : Fin n} (hm : m ∈ M) (hym : y < m) :
    nextRLM hn M hMtop y hy ≤ m :=
  Finset.min'_le _ m (Finset.mem_filter.mpr ⟨hm, hym⟩)

theorem symm_le_symm_nextRLM {n : ℕ} (hn : 1 ≤ n) {M I : Finset (Fin n)}
    (hMtop : ⟨n - 1, by omega⟩ ∈ M) {π : Equiv.Perm (Fin n)} (hπ : inSnMI M I π)
    {y : Fin n} (hy : y ∉ M) {z : Fin n} (hyz : y < z) :
    π.symm z ≤ π.symm (nextRLM hn M hMtop y hy) := by
  let T : Finset (Fin n) := Finset.univ.filter fun j => π.symm z ≤ j
  have hTne : T.Nonempty := ⟨π.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _⟩⟩
  obtain ⟨j, hjT, hj_max⟩ := Finset.exists_max_image T π hTne
  rw [Finset.mem_filter] at hjT
  have hj_rlm : isRLMaxPos π j := by
    intro l hjl
    have hlT : l ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hjT.2 (le_of_lt hjl)⟩
    have hle := hj_max l hlT
    have hne : π l ≠ π j := fun h => ne_of_gt hjl (π.injective h)
    exact lt_of_le_of_ne hle hne
  have hjI : j ∈ I := by
    rw [← hπ.2, rlmPos]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_rlm⟩
  have hjm : π j ∈ M := inSnMI_mem_M_of_mem_I hπ hjI
  have hzj : z ≤ π j := by
    have h1 := hj_max (π.symm z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _⟩)
    simpa using h1
  have hle_m : nextRLM hn M hMtop y hy ≤ π j :=
    nextRLM_le hn hMtop hy hjm (lt_of_lt_of_le hyz hzj)
  have hj_le : j ≤ π.symm (nextRLM hn M hMtop y hy) := by
    rcases eq_or_lt_of_le hle_m with heq | hlt
    · rw [heq, Equiv.symm_apply_apply]
    · have h := inSnMI_symm_strictAnti hπ (nextRLM_mem hn hMtop hy).1 hjm hlt
      simpa using le_of_lt h
  exact le_trans hjT.2 hj_le

theorem symm_lt_symm_nextRLM {n : ℕ} (hn : 1 ≤ n) {M I : Finset (Fin n)}
    (hMtop : ⟨n - 1, by omega⟩ ∈ M) {π : Equiv.Perm (Fin n)} (hπ : inSnMI M I π)
    {y : Fin n} (hy : y ∉ M) :
    π.symm y < π.symm (nextRLM hn M hMtop y hy) := by
  have hnotI : π.symm y ∉ I := fun h => by
    have := inSnMI_mem_M_of_mem_I hπ h
    simp only [Equiv.apply_symm_apply] at this
    exact hy this
  rw [← hπ.2, rlmPos, Finset.mem_filter] at hnotI
  have hnot_rlm : ¬ isRLMaxPos π (π.symm y) := fun h => hnotI ⟨Finset.mem_univ _, h⟩
  unfold isRLMaxPos at hnot_rlm
  push_neg at hnot_rlm
  rcases hnot_rlm with ⟨j, hlt, hge⟩
  simp only [Equiv.apply_symm_apply] at hge
  have hy_lt : y < π j := lt_of_le_of_ne hge (fun h => ne_of_lt hlt (by rw [h, Equiv.symm_apply_apply]))
  have hle := symm_le_symm_nextRLM hn hMtop hπ hy hy_lt
  simp only [Equiv.symm_apply_apply] at hle
  exact lt_of_lt_of_le hlt hle

theorem isInIPlus_iff_nextRLM {n : ℕ} (hn : 1 ≤ n) {M I : Finset (Fin n)}
    (hMtop : ⟨n - 1, by omega⟩ ∈ M) {π : Equiv.Perm (Fin n)} (hπ : inSnMI M I π)
    {y : Fin n} (hy : y ∉ M) (x : Fin n) :
    isInIPlus π y x ↔
      x < y ∧ π.symm y < π.symm x ∧ π.symm x < π.symm (nextRLM hn M hMtop y hy) := by
  dsimp [isInIPlus]
  constructor
  · rintro ⟨hxy, hpos, z, hxz, hyz⟩
    exact ⟨hxy, hpos, lt_of_lt_of_le hxz (symm_le_symm_nextRLM hn hMtop hπ hy hyz)⟩
  · rintro ⟨hxy, hpos, hxp⟩
    exact ⟨hxy, hpos, nextRLM hn M hMtop y hy, hxp, (nextRLM_mem hn hMtop hy).2⟩

theorem isInAPlus_iff_of_notMem {n : ℕ} (hn : 1 ≤ n) {M I : Finset (Fin n)}
    (hMtop : ⟨n - 1, by omega⟩ ∈ M) {π : Equiv.Perm (Fin n)} (hπ : inSnMI M I π)
    {y : Fin n} (hy : y ∉ M) (x : Fin n) :
    isInAPlus π x y ↔ x < y ∧ π.symm x < π.symm y := by
  dsimp [isInAPlus]
  constructor
  · rintro ⟨hxy, hpos, _⟩; exact ⟨hxy, hpos⟩
  · rintro ⟨hxy, hpos⟩
    exact ⟨hxy, hpos, nextRLM hn M hMtop y hy, symm_lt_symm_nextRLM hn hMtop hπ hy,
      (nextRLM_mem hn hMtop hy).2⟩

theorem ciVal_eq_card_pos {n : ℕ} (hn : 1 ≤ n) {M I : Finset (Fin n)}
    (hMtop : ⟨n - 1, by omega⟩ ∈ M) {π : Equiv.Perm (Fin n)} (hπ : inSnMI M I π)
    {y : Fin n} (hy : y ∉ M) :
    ciVal π y = (Finset.univ.filter fun j : Fin n =>
      π.symm y < j ∧ j < π.symm (nextRLM hn M hMtop y hy) ∧ π j < y).card := by
  dsimp [ciVal]
  refine Finset.card_bij (fun x _ => π.symm x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    rw [isInIPlus_iff_nextRLM hn hMtop hπ hy] at hx
    refine ⟨Finset.mem_univ _, hx.2.2.1, hx.2.2.2, ?_⟩
    simpa using hx.2.1
  · intro x₁ _ x₂ _ h; exact π.symm.injective h
  · intro j hj
    rw [Finset.mem_filter] at hj
    refine ⟨π j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Equiv.symm_apply_apply π j⟩
    rw [isInIPlus_iff_nextRLM hn hMtop hπ hy]
    simpa using ⟨hj.2.2.2, hj.2.1, hj.2.2.1⟩

theorem caVal_eq_card_pos {n : ℕ} (hn : 1 ≤ n) {M I : Finset (Fin n)}
    (hMtop : ⟨n - 1, by omega⟩ ∈ M) {π : Equiv.Perm (Fin n)} (hπ : inSnMI M I π)
    {y : Fin n} (hy : y ∉ M) :
    caVal π y = (Finset.univ.filter fun j : Fin n => j < π.symm y ∧ π j < y).card := by
  dsimp [caVal]
  refine Finset.card_bij (fun x _ => π.symm x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    rw [isInAPlus_iff_of_notMem hn hMtop hπ hy] at hx
    refine ⟨Finset.mem_univ _, hx.2.2, ?_⟩
    simpa using hx.2.1
  · intro x₁ _ x₂ _ h; exact π.symm.injective h
  · intro j hj
    rw [Finset.mem_filter] at hj
    refine ⟨π j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Equiv.symm_apply_apply π j⟩
    rw [isInAPlus_iff_of_notMem hn hMtop hπ hy]
    simpa using ⟨hj.2.2, hj.2.1⟩

theorem card_filter_gt_iff_lt {n : ℕ} (T : Finset (Fin n)) {x y : Fin n}
    (hx : x ∈ T) (hy : y ∈ T) :
    (T.filter (y < ·)).card < (T.filter (x < ·)).card ↔ x < y := by
  have hmono : ∀ a b : Fin n, a ∈ T → b ∈ T → a < b →
      (T.filter (b < ·)).card < (T.filter (a < ·)).card := by
    intro a b _ hb hab
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz => ?_, fun heq => ?_⟩
    · rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, lt_trans hab hz.2⟩
    · have : b ∈ T.filter (a < ·) := Finset.mem_filter.mpr ⟨hb, hab⟩
      rw [← heq, Finset.mem_filter] at this
      exact lt_irrefl b this.2
  constructor
  · intro h
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact hlt
    · exact absurd h (lt_irrefl _)
    · exact absurd (lt_trans h (hmono y x hy hx hgt)) (lt_irrefl _)
  · exact hmono x y hx hy

theorem prove_claim_9 : claim_9 := by
  intro n hn M I _ hMtop _ π σ hπ hσ
  have hMI_eq := inSnMI_eq_on_I hπ hσ
  constructor
  · constructor
    · intro hci
      have hsymm : ∀ d : ℕ, ∀ y : Fin n, n - 1 - y.val = d → π.symm y = σ.symm y := by
        intro d
        induction d using Nat.strongRecOn with
        | ind d ih =>
          intro y hd
          by_cases hyM : y ∈ M
          · exact hMI_eq.2 y hyM
          · have hgt_eq : ∀ w : Fin n, y < w → π.symm w = σ.symm w := by
              intro w hyw
              have hwlt := w.isLt
              exact ih (n - 1 - w.val) (by change y.val < w.val at hyw; omega) w rfl
            have hgt_iff : ∀ j : Fin n, y < π j ↔ y < σ j := by
              intro j
              constructor
              · intro h
                have heq := hgt_eq (π j) h
                simp only [Equiv.symm_apply_apply] at heq
                have h2 := congrArg σ heq
                simp only [Equiv.apply_symm_apply] at h2
                rwa [h2]
              · intro h
                have heq := hgt_eq (σ j) h
                simp only [Equiv.symm_apply_apply] at heq
                have h2 := congrArg π heq
                simp only [Equiv.apply_symm_apply] at h2
                rwa [← h2]
            let m_y := nextRLM hn M hMtop y hyM
            have hm_pos : π.symm m_y = σ.symm m_y := hMI_eq.2 m_y (nextRLM_mem hn hMtop hyM).1
            let E : Finset (Fin n) := Finset.univ.filter fun j => j < π.symm m_y ∧ ¬ y < π j
            have hE_eq : E = Finset.univ.filter fun j => j < σ.symm m_y ∧ ¬ y < σ j := by
              ext j; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, hm_pos, hgt_iff]
            have hmem_pi : π.symm y ∈ E := by
              simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
              exact ⟨symm_lt_symm_nextRLM hn hMtop hπ hyM, lt_irrefl y⟩
            have hmem_si : σ.symm y ∈ E := by
              rw [hE_eq]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
              exact ⟨symm_lt_symm_nextRLM hn hMtop hσ hyM, lt_irrefl y⟩
            have hci_pi : ciVal π y = (E.filter (π.symm y < ·)).card := by
              rw [ciVal_eq_card_pos hn hMtop hπ hyM]
              congr 1; ext j
              simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, not_lt.mpr (le_of_lt h3)⟩, h1⟩
              · rintro ⟨⟨h2, hnot⟩, h1⟩
                have hne : π j ≠ y := fun h => ne_of_lt h1 (by rw [← h, Equiv.symm_apply_apply])
                exact ⟨h1, h2, lt_of_le_of_ne (not_lt.mp hnot) hne⟩
            have hci_si : ciVal σ y = (E.filter (σ.symm y < ·)).card := by
              rw [ciVal_eq_card_pos hn hMtop hσ hyM, hE_eq]
              congr 1; ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, not_lt.mpr (le_of_lt h3)⟩, h1⟩
              · rintro ⟨⟨h2, hnot⟩, h1⟩
                have hne : σ j ≠ y := fun h => ne_of_lt h1 (by rw [← h, Equiv.symm_apply_apply])
                exact ⟨h1, h2, lt_of_le_of_ne (not_lt.mp hnot) hne⟩
            have hce : (E.filter (π.symm y < ·)).card = (E.filter (σ.symm y < ·)).card := by
              rw [← hci_pi, ← hci_si, hci y hyM]
            rcases lt_trichotomy (π.symm y) (σ.symm y) with hlt | heq | hgt
            · exact absurd ((card_filter_gt_iff_lt E hmem_pi hmem_si).mpr hlt) (by rw [hce]; exact lt_irrefl _)
            · exact heq
            · exact absurd ((card_filter_gt_iff_lt E hmem_si hmem_pi).mpr hgt) (by rw [hce]; exact lt_irrefl _)
      have hsymm_eq : π.symm = σ.symm := Equiv.ext fun y => hsymm (n - 1 - y.val) y rfl
      exact Equiv.symm_bijective.injective hsymm_eq
    · rintro rfl y _; rfl
  · constructor
    · intro hca
      have hsymm : ∀ d : ℕ, ∀ y : Fin n, n - 1 - y.val = d → π.symm y = σ.symm y := by
        intro d
        induction d using Nat.strongRecOn with
        | ind d ih =>
          intro y hd
          by_cases hyM : y ∈ M
          · exact hMI_eq.2 y hyM
          · have hgt_eq : ∀ w : Fin n, y < w → π.symm w = σ.symm w := by
              intro w hyw
              have hwlt := w.isLt
              exact ih (n - 1 - w.val) (by change y.val < w.val at hyw; omega) w rfl
            have hgt_iff : ∀ j : Fin n, y < π j ↔ y < σ j := by
              intro j
              constructor
              · intro h
                have heq := hgt_eq (π j) h
                simp only [Equiv.symm_apply_apply] at heq
                have h2 := congrArg σ heq
                simp only [Equiv.apply_symm_apply] at h2
                rwa [h2]
              · intro h
                have heq := hgt_eq (σ j) h
                simp only [Equiv.symm_apply_apply] at heq
                have h2 := congrArg π heq
                simp only [Equiv.apply_symm_apply] at h2
                rwa [← h2]
            let E : Finset (Fin n) := Finset.univ.filter fun j => ¬ y < π j
            have hE_eq : E = Finset.univ.filter fun j => ¬ y < σ j := by
              ext j; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, hgt_iff]
            have hmem_pi : π.symm y ∈ E := by
              simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
              exact lt_irrefl y
            have hmem_si : σ.symm y ∈ E := by
              rw [hE_eq]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
              exact lt_irrefl y
            have hca_pi : caVal π y = (E.filter (· < π.symm y)).card := by
              rw [caVal_eq_card_pos hn hMtop hπ hyM]
              congr 1; ext j
              simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨not_lt.mpr (le_of_lt h2), h1⟩
              · rintro ⟨hnot, h1⟩
                have hne : π j ≠ y := fun h => ne_of_lt h1 (by rw [← h, Equiv.symm_apply_apply])
                exact ⟨h1, lt_of_le_of_ne (not_lt.mp hnot) hne⟩
            have hca_si : caVal σ y = (E.filter (· < σ.symm y)).card := by
              rw [caVal_eq_card_pos hn hMtop hσ hyM, hE_eq]
              congr 1; ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨not_lt.mpr (le_of_lt h2), h1⟩
              · rintro ⟨hnot, h1⟩
                have hne : σ j ≠ y := fun h => ne_of_lt h1 (by rw [← h, Equiv.symm_apply_apply])
                exact ⟨h1, lt_of_le_of_ne (not_lt.mp hnot) hne⟩
            have hce : (E.filter (· < π.symm y)).card = (E.filter (· < σ.symm y)).card := by
              rw [← hca_pi, ← hca_si, hca y hyM]
            rcases lt_trichotomy (π.symm y) (σ.symm y) with hlt | heq | hgt
            · exact absurd ((card_filter_lt_iff_lt E hmem_pi hmem_si).mpr hlt) (by rw [hce]; exact lt_irrefl _)
            · exact heq
            · exact absurd ((card_filter_lt_iff_lt E hmem_si hmem_pi).mpr hgt) (by rw [hce]; exact lt_irrefl _)
      have hsymm_eq : π.symm = σ.symm := Equiv.ext fun y => hsymm (n - 1 - y.val) y rfl
      exact Equiv.symm_bijective.injective hsymm_eq
    · rintro rfl y _; rfl

/-! ### Proof of Claim 10 (Theorem 10: explicit involution ψ on S_n(M, I)) -/

/-- Involution on Fin n that reverses the elements of P in place and fixes Fin n \ P. -/
def revPosFun {n : ℕ} (P : Finset (Fin n)) (j : Fin n) : Fin n :=
  if h : j ∈ P then
    (P.orderIsoOfFin rfl (revFin P.card ((P.orderIsoOfFin rfl).symm ⟨j, h⟩))).val
  else j

theorem revPosFun_mem {n : ℕ} (P : Finset (Fin n)) {j : Fin n} (hj : j ∈ P) :
    revPosFun P j ∈ P := by
  dsimp [revPosFun]
  rw [dif_pos hj]
  exact (P.orderIsoOfFin rfl _).property

theorem revPosFun_notMem {n : ℕ} (P : Finset (Fin n)) {j : Fin n} (hj : j ∉ P) :
    revPosFun P j = j := by
  dsimp [revPosFun]
  rw [dif_neg hj]

theorem revPosFun_invol {n : ℕ} (P : Finset (Fin n)) (j : Fin n) :
    revPosFun P (revPosFun P j) = j := by
  by_cases hj : j ∈ P
  · dsimp [revPosFun]
    rw [dif_pos hj, dif_pos (Finset.orderEmbOfFin_mem P rfl _)]
    have hsub : (⟨P.orderEmbOfFin rfl (revFin P.card ((P.orderIsoOfFin rfl).symm ⟨j, hj⟩)),
        Finset.orderEmbOfFin_mem P rfl _⟩ : P) =
        P.orderIsoOfFin rfl (revFin P.card ((P.orderIsoOfFin rfl).symm ⟨j, hj⟩)) := Subtype.ext rfl
    rw [hsub, OrderIso.symm_apply_apply]
    have hinv : revFin P.card (revFin P.card ((P.orderIsoOfFin rfl).symm ⟨j, hj⟩)) =
        (P.orderIsoOfFin rfl).symm ⟨j, hj⟩ := (revFin P.card).left_inv _
    rw [hinv]
    exact congrArg Subtype.val ((P.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)
  · rw [revPosFun_notMem P hj, revPosFun_notMem P hj]

def revPos {n : ℕ} (P : Finset (Fin n)) : Equiv.Perm (Fin n) where
  toFun := revPosFun P
  invFun := revPosFun P
  left_inv := revPosFun_invol P
  right_inv := revPosFun_invol P

theorem revPos_lt_iff_of_mem {n : ℕ} (P : Finset (Fin n)) {a b : Fin n}
    (ha : a ∈ P) (hb : b ∈ P) :
    revPos P a < revPos P b ↔ b < a := by
  change revPosFun P a < revPosFun P b ↔ b < a
  dsimp [revPosFun]
  rw [dif_pos ha, dif_pos hb]
  rw [(P.orderEmbOfFin rfl).lt_iff_lt, revFin_lt_iff]
  have h2 : (P.orderIsoOfFin rfl).symm ⟨b, hb⟩ < (P.orderIsoOfFin rfl).symm ⟨a, ha⟩ ↔
      (⟨b, hb⟩ : P) < ⟨a, ha⟩ := (P.orderIsoOfFin rfl).symm.lt_iff_lt
  exact h2

/-- Reversing the subword of σ on the set of values S (ψ_S(σ)). -/
def revSubword {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  (revPos (S.image σ.symm)).trans σ

theorem revSubword_symm_apply {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    (revSubword S σ).symm v = revPos (S.image σ.symm) (σ.symm v) := by
  rfl

theorem revSubword_apply_of_notMem {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    {j : Fin n} (hj : σ j ∉ S) : revSubword S σ j = σ j := by
  have hjP : j ∉ S.image σ.symm := by
    rw [Finset.mem_image]
    rintro ⟨v, hvS, hvj⟩
    have := congrArg σ hvj
    simp only [Equiv.apply_symm_apply] at this
    exact hj (this ▸ hvS)
  change σ (revPosFun (S.image σ.symm) j) = σ j
  rw [revPosFun_notMem _ hjP]

theorem revSubword_apply_mem {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    {j : Fin n} (hj : σ j ∈ S) : revSubword S σ j ∈ S := by
  have hjP : j ∈ S.image σ.symm := Finset.mem_image.mpr ⟨σ j, hj, Equiv.symm_apply_apply σ j⟩
  have hmem : revPosFun (S.image σ.symm) j ∈ S.image σ.symm := revPosFun_mem _ hjP
  rw [Finset.mem_image] at hmem
  rcases hmem with ⟨v, hvS, hv⟩
  change σ (revPosFun (S.image σ.symm) j) ∈ S
  rw [← hv, Equiv.apply_symm_apply]
  exact hvS

theorem revSubword_symm_of_notMem {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    {v : Fin n} (hv : v ∉ S) : (revSubword S σ).symm v = σ.symm v := by
  have hvP : σ.symm v ∉ S.image σ.symm := by
    rw [Finset.mem_image]
    rintro ⟨u, huS, hu⟩
    exact hv (σ.symm.injective hu ▸ huS)
  exact revPosFun_notMem _ hvP

theorem revSubword_symm_mem_pos {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    {v : Fin n} (hv : v ∈ S) : (revSubword S σ).symm v ∈ S.image σ.symm :=
  revPosFun_mem _ (Finset.mem_image_of_mem σ.symm hv)

theorem revSubword_symm_lt_iff_of_mem {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S) :
    (revSubword S σ).symm u < (revSubword S σ).symm v ↔ σ.symm v < σ.symm u :=
  revPos_lt_iff_of_mem (S.image σ.symm) (Finset.mem_image_of_mem σ.symm hu)
    (Finset.mem_image_of_mem σ.symm hv)

theorem revSubword_symm_lt_bound_iff {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (p : Fin n) (hS : ∀ v ∈ S, σ.symm v < p) (v : Fin n) :
    (revSubword S σ).symm v < p ↔ σ.symm v < p := by
  by_cases hv : v ∈ S
  · have h1 : σ.symm v < p := hS v hv
    have h2 : (revSubword S σ).symm v ∈ S.image σ.symm := revSubword_symm_mem_pos S σ hv
    rw [Finset.mem_image] at h2
    rcases h2 with ⟨u, huS, hu⟩
    rw [← hu]
    exact iff_of_true (hS u huS) h1
  · rw [revSubword_symm_of_notMem S σ hv]

theorem revSubword_val_lt_iff {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (y : Fin n) (hS : ∀ v ∈ S, v < y) (j : Fin n) :
    revSubword S σ j < y ↔ σ j < y := by
  by_cases hj : σ j ∈ S
  · exact iff_of_true (hS _ (revSubword_apply_mem S σ hj)) (hS _ hj)
  · rw [revSubword_apply_of_notMem S σ hj]

/-- Characterization of AMinusCount as sum over right-to-left maxima. -/
theorem AMinusCount_eq_sum_rlm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    AMinusCount σ = ∑ j ∈ rlmPos σ, (Finset.univ.filter fun i : Fin n => i < j ∧ σ i < σ j).card := by
  have hmesh : ∀ S : Finset (Fin n),
      S ∈ meshOccs 2 pat12 {(2, 2)} n σ ↔
        ∃ a b : Fin n, a < b ∧ σ a < σ b ∧ isRLMaxPos σ b ∧ S = {a, b} := by
    intro S
    dsimp [meshOccs]
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨_, hcard, hord, hbox⟩
      let a := S.orderEmbOfFin hcard 0
      let b := S.orderEmbOfFin hcard 1
      have hab : a < b := (S.orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 2) < 1)
      have hS : S = {a, b} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.orderEmbOfFin_mem S hcard 0
          · exact Finset.orderEmbOfFin_mem S hcard 1
        · rw [hcard, Finset.card_pair (ne_of_lt hab)]
      have hσ : σ a < σ b := (hord 0 1).mpr (by decide : pat12 0 < pat12 1)
      have hrlm : isRLMaxPos σ b := by
        intro x hbx
        have hxnot : x ∉ S := by
          rw [hS, Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl)
          · exact absurd (lt_trans hab hbx) (lt_irrefl _)
          · exact absurd hbx (lt_irrefl _)
        have hx2 : boxCoord S hcard x = 2 :=
          Fin.ext ((boxCoord_fin_card2 S hcard a b hab hS x).mpr hbx)
        have himg : S.image σ = {σ a, σ b} := by rw [hS]; ext z; simp
        have hcard_img : (S.image σ).card = 2 := by
          rw [Finset.card_image_of_injective S σ.injective, hcard]
        by_contra hge
        have hgt : σ b < σ x := lt_of_le_of_ne (not_lt.mp hge)
          (fun h => ne_of_lt hbx (σ.injective h))
        have hy2 : boxCoord (S.image σ) hcard_img (σ x) = 2 :=
          Fin.ext ((boxCoord_fin_card2 (S.image σ) hcard_img (σ a) (σ b) hσ himg (σ x)).mpr hgt)
        apply hbox x hxnot
        rw [hx2, hy2]; simp
      exact ⟨a, b, hab, hσ, hrlm, hS⟩
    · rintro ⟨a, b, hab, hσ, hrlm, rfl⟩
      have hcard : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair (ne_of_lt hab)
      have hemb0 : ({a, b} : Finset (Fin n)).orderEmbOfFin hcard 0 = a := by
        have h0 := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin n)) hcard 0
        have h1 := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin n)) hcard 1
        have h01 := (({a, b} : Finset (Fin n)).orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 2) < 1)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
        · rw [h0, h1] at h01; exact absurd h01 (lt_irrefl _)
        · exact h0
        · rw [h0, h1] at h01; exact absurd (lt_trans hab h01) (lt_irrefl _)
        · rw [h0, h1] at h01; exact absurd h01 (lt_irrefl _)
      have hemb1 : ({a, b} : Finset (Fin n)).orderEmbOfFin hcard 1 = b := by
        have h1 := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin n)) hcard 1
        have h01 := (({a, b} : Finset (Fin n)).orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 2) < 1)
        rw [hemb0] at h01
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h1 | h1
        · rw [h1] at h01; exact absurd h01 (lt_irrefl _)
        · exact h1
      refine ⟨⟨Finset.subset_univ _, hcard⟩, hcard, ?_, ?_⟩
      · intro p q
        fin_cases p <;> fin_cases q
        · simp [hemb0, pat12]
        · simp [hemb0, hemb1, pat12, hσ]
        · simp only [Fin.mk_one, Fin.zero_eta, hemb0, hemb1, pat12, Equiv.refl_apply]
          exact ⟨fun h => absurd (lt_trans h hσ) (lt_irrefl _), fun h => absurd h (by decide)⟩
        · simp [hemb1, pat12]
      · intro x _ hmemR
        simp only [Finset.mem_singleton, Prod.mk.injEq] at hmemR
        have hx2 : (boxCoord ({a, b} : Finset (Fin n)) hcard x).val = 2 := by rw [hmemR.1]; rfl
        have hbx : b < x := (boxCoord_fin_card2 _ hcard a b hab rfl x).mp hx2
        have himg : ({a, b} : Finset (Fin n)).image σ = {σ a, σ b} := by ext z; simp
        have hcard_img : (({a, b} : Finset (Fin n)).image σ).card = 2 := by
          rw [Finset.card_image_of_injective _ σ.injective, hcard]
        have hy2 : (boxCoord (({a, b} : Finset (Fin n)).image σ) hcard_img (σ x)).val = 2 := by
          rw [hmemR.2]; rfl
        have hgt : σ b < σ x := (boxCoord_fin_card2 _ hcard_img (σ a) (σ b) hσ himg (σ x)).mp hy2
        exact absurd (lt_trans (hrlm x hbx) hgt) (lt_irrefl _)
  dsimp [AMinusCount, meshCount]
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun p _ => ({p.2, p.1} : Finset (Fin n))) ?_ ?_ ?_
  · intro ⟨j, i⟩ hp
    rw [Finset.mem_sigma, rlmPos, Finset.mem_filter, Finset.mem_filter] at hp
    exact (hmesh _).mpr ⟨i, j, hp.2.2.1, hp.2.2.2, hp.1.2, rfl⟩
  · intro ⟨j₁, i₁⟩ hp₁ ⟨j₂, i₂⟩ hp₂ heq
    rw [Finset.mem_sigma, Finset.mem_filter] at hp₁ hp₂
    have hlt₁ : i₁ < j₁ := hp₁.2.2.1
    have hlt₂ : i₂ < j₂ := hp₂.2.2.1
    have hj : j₁ = j₂ := by
      have h1 : j₁ ∈ ({i₂, j₂} : Finset (Fin n)) := by rw [← heq]; simp
      have h2 : j₂ ∈ ({i₁, j₁} : Finset (Fin n)) := by rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · rw [h1] at hlt₁; rw [h2] at hlt₂; exact absurd (lt_trans hlt₁ hlt₂) (lt_irrefl _)
      · exact h2.symm
      · exact h1
      · exact h1
    subst hj
    have hi : i₁ = i₂ := by
      have h1 : i₁ ∈ ({i₂, j₁} : Finset (Fin n)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl
      · rfl
      · exact absurd hlt₁ (lt_irrefl _)
    subst hi; rfl
  · intro S hS
    rcases (hmesh S).mp hS with ⟨a, b, hab, hσ, hrlm, rfl⟩
    refine ⟨⟨b, a⟩, ?_, rfl⟩
    rw [Finset.mem_sigma, rlmPos, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, hrlm⟩, ⟨Finset.mem_univ _, hab, hσ⟩⟩

/-- Applying revSubword S to σ ∈ S_n(M, I) preserves inSnMI M I and AMinusCount
    whenever S consists of values < m_0 sitting at positions < σ.symm m_0 for some m_0 ∈ M. -/
theorem revSubword_preserves_MI_and_AMinus {n : ℕ} {M I : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hσ : inSnMI M I σ) {m₀ : Fin n} (hm₀ : m₀ ∈ M) {S : Finset (Fin n)}
    (hS_val : ∀ v ∈ S, v < m₀) (hS_pos : ∀ v ∈ S, σ.symm v < σ.symm m₀) :
    inSnMI M I (revSubword S σ) ∧ AMinusCount (revSubword S σ) = AMinusCount σ := by
  have hS_disj_M : ∀ m ∈ M, m ∉ S := by
    intro m hm hmS
    have h1 := hS_val m hmS
    have h2 := hS_pos m hmS
    have h3 := inSnMI_symm_strictAnti hσ hm hm₀ h1
    exact absurd (lt_trans h2 h3) (lt_irrefl _)
  have hfix_I : ∀ i ∈ I, revSubword S σ i = σ i := by
    intro i hi
    exact revSubword_apply_of_notMem S σ (hS_disj_M (σ i) (inSnMI_mem_M_of_mem_I hσ hi))
  have hrlmPos : rlmPos (revSubword S σ) = I := by
    ext i
    rw [rlmPos, Finset.mem_filter]
    constructor
    · rintro ⟨_, hrlm⟩
      by_contra hiI
      by_cases hmem : σ i ∈ S
      · have hv := revSubword_apply_mem S σ hmem
        have hpos_i : i < σ.symm m₀ := by
          have hi_eq : i = σ.symm (σ i) := (Equiv.symm_apply_apply σ i).symm
          rw [hi_eq]; exact hS_pos (σ i) hmem
        have hlt := hrlm (σ.symm m₀) hpos_i
        rw [hfix_I (σ.symm m₀) (inSnMI_symm_mem_I hσ hm₀), Equiv.apply_symm_apply] at hlt
        exact absurd (lt_trans hlt (hS_val _ hv)) (lt_irrefl _)
      · have hnot_rlm : ¬ isRLMaxPos σ i := by
          intro h; exact hiI (hσ.2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        let T : Finset (Fin n) := Finset.univ.filter fun j => i < j
        have hTne : T.Nonempty := by
          unfold isRLMaxPos at hnot_rlm; push_neg at hnot_rlm
          rcases hnot_rlm with ⟨j, hij, _⟩
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
        obtain ⟨j, hjT, hj_max⟩ := Finset.exists_max_image T σ hTne
        rw [Finset.mem_filter] at hjT
        have hj_rlm : isRLMaxPos σ j := by
          intro l hjl
          have hlT : l ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hjT.2 hjl⟩
          exact lt_of_le_of_ne (hj_max l hlT) (fun h => ne_of_gt hjl (σ.injective h))
        have hjI : j ∈ I := hσ.2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_rlm⟩
        have hlt_orig : σ i < σ j := by
          unfold isRLMaxPos at hnot_rlm; push_neg at hnot_rlm
          rcases hnot_rlm with ⟨l, hil, hge⟩
          have hlT : l ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hil⟩
          have h1 := le_trans hge (hj_max l hlT)
          exact lt_of_le_of_ne h1 (fun h => ne_of_lt hjT.2 (σ.injective h))
        have hlt_new := hrlm j hjT.2
        rw [hfix_I j hjI, revSubword_apply_of_notMem S σ hmem] at hlt_new
        exact absurd (lt_trans hlt_orig hlt_new) (lt_irrefl _)
    · intro hiI
      refine ⟨Finset.mem_univ _, fun j hij => ?_⟩
      rw [hfix_I i hiI]
      by_cases hjS : σ j ∈ S
      · have hv := revSubword_apply_mem S σ hjS
        have hj_lt_m0 : j < σ.symm m₀ := by
          have : j = σ.symm (σ j) := (Equiv.symm_apply_apply σ j).symm
          rw [this]; exact hS_pos (σ j) hjS
        have hi_lt_m0 : i < σ.symm m₀ := lt_trans hij hj_lt_m0
        have hm0_lt_i : m₀ < σ i := by
          have := inSnMI_rlm_strictAnti hσ hiI hi_lt_m0
          simpa using this
        exact lt_trans (hS_val _ hv) hm0_lt_i
      · rw [revSubword_apply_of_notMem S σ hjS]
        exact inSnMI_rlm_strictAnti hσ hiI hij
  have hrlmVal : rlmVal (revSubword S σ) = M := by
    rw [rlmVal, hrlmPos, ← hσ.1, rlmVal, hσ.2]
    exact Finset.image_congr fun i hi => hfix_I i hi
  refine ⟨⟨hrlmVal, hrlmPos⟩, ?_⟩
  rw [AMinusCount_eq_sum_rlm, AMinusCount_eq_sum_rlm, hrlmPos, hσ.2]
  refine Finset.sum_congr rfl fun j hjI => ?_
  rw [hfix_I j hjI]
  by_cases hj_le : j < σ.symm m₀
  · have hm0_lt : m₀ < σ j := by
      have := inSnMI_rlm_strictAnti hσ hjI hj_le
      simpa using this
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hij, hlt⟩
      exact ⟨hij, (revSubword_val_lt_iff S σ (σ j) (fun v hv => lt_trans (hS_val v hv) hm0_lt) i).mp hlt⟩
    · rintro ⟨hij, hlt⟩
      exact ⟨hij, (revSubword_val_lt_iff S σ (σ j) (fun v hv => lt_trans (hS_val v hv) hm0_lt) i).mpr hlt⟩
  · have hm0_le : σ.symm m₀ ≤ j := not_lt.mp hj_le
    refine Finset.card_bij (fun i _ => revPos (S.image σ.symm) i) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_, hi.2.2⟩
      by_cases hiS : i ∈ S.image σ.symm
      · have hmem := revPosFun_mem (S.image σ.symm) hiS
        rw [Finset.mem_image] at hmem
        rcases hmem with ⟨v, hvS, hv⟩
        change revPosFun (S.image σ.symm) i < j
        rw [← hv]
        exact lt_of_lt_of_le (hS_pos v hvS) hm0_le
      · change revPosFun (S.image σ.symm) i < j
        rw [revPosFun_notMem _ hiS]
        exact hi.2.1
    · intro i₁ _ i₂ _ h; exact (revPos _).injective h
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨revPos (S.image σ.symm) i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        revPosFun_invol _ i⟩
      · by_cases hiS : i ∈ S.image σ.symm
        · have hmem := revPosFun_mem (S.image σ.symm) hiS
          rw [Finset.mem_image] at hmem
          rcases hmem with ⟨v, hvS, hv⟩
          change revPosFun (S.image σ.symm) i < j
          rw [← hv]
          exact lt_of_lt_of_le (hS_pos v hvS) hm0_le
        · change revPosFun (S.image σ.symm) i < j
          rw [revPosFun_notMem _ hiS]
          exact hi.2.1
      · change σ (revPos (S.image σ.symm) (revPos (S.image σ.symm) i)) < σ j
        rw [show revPos (S.image σ.symm) (revPos (S.image σ.symm) i) = i from revPosFun_invol _ i]
        exact hi.2.2

/-- Recursive composition ψ = ψ_{B_0} ∘ ψ_{B_1 ∩ B_0} ∘ ... ∘ ψ_{B_{k-1}}. -/
def psiRec {n : ℕ} (B : ℕ → Finset (Fin n)) (k : ℕ) (π : Equiv.Perm (Fin n)) :
    ℕ → Equiv.Perm (Fin n)
  | 0 => π
  | 1 => revSubword (B (k - 1)) π
  | d + 2 =>
    let prev := psiRec B k π (d + 1)
    let mid := revSubword (B (k - d - 1) ∩ B (k - d - 2)) prev
    revSubword (B (k - d - 2)) mid

theorem prove_claim_10 : claim_10 := by
  intro n hn M I hMI_card hMtop hItop
  let k := M.card
  have hk_pos : 0 < k := Finset.card_pos.mpr ⟨⟨n - 1, by omega⟩, hMtop⟩
  let mEmb : Fin k ↪o Fin n := M.orderEmbOfFin rfl
  let Bfn (π : Equiv.Perm (Fin n)) (i : ℕ) : Finset (Fin n) :=
    if h : i < k then Finset.univ.filter fun v => v < mEmb ⟨i, h⟩ ∧ π.symm v < π.symm (mEmb ⟨i, h⟩)
    else ∅
  let ψ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun π => psiRec (Bfn π) k π k
  have hmain : ∀ π : Equiv.Perm (Fin n), inSnMI M I π →
      inSnMI M I (ψ π) ∧
      AMinusCount (ψ π) = AMinusCount π ∧
      ∀ y : Fin n, y ∉ M → caVal π y = ciVal (ψ π) y ∧ ciVal π y = caVal (ψ π) y := by
    intro π hπ
    let B := Bfn π
    let p : Fin k → Fin n := fun i => π.symm (mEmb i)
    have hp_anti : ∀ i j : Fin k, i < j → p j < p i := fun i j hij =>
      inSnMI_symm_strictAnti hπ (Finset.orderEmbOfFin_mem M rfl i)
        (Finset.orderEmbOfFin_mem M rfl j) (mEmb.strictMono hij)
    have hp_anti_le : ∀ i j : Fin k, i ≤ j → p j ≤ p i := fun i j hij => by
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_refl _
      · exact le_of_lt (hp_anti i j hlt)
    have hB_mem : ∀ (i : Fin k) (v : Fin n), v ∈ B i.val ↔ v < mEmb i ∧ π.symm v < p i := by
      intro i v
      simp [B, Bfn, i.isLt, p]
    -- Core invariant on psiRec B k π d for all d ≤ k:
    -- 1. inSnMI M I σ_d
    -- 2. AMinusCount σ_d = AMinusCount π
    -- 3. For all j < k - d and all v: σ_d.symm v < p j ↔ π.symm v < p j
    -- 4. If 1 ≤ d and π.symm v ≥ p ⟨k - d, _⟩, then σ_d.symm v = π.symm v
    have hinv : ∀ d : ℕ, d ≤ k →
        let σ := psiRec B k π d
        inSnMI M I σ ∧
        AMinusCount σ = AMinusCount π ∧
        (∀ (j : Fin k), j.val < k - d → ∀ v : Fin n, σ.symm v < p j ↔ π.symm v < p j) ∧
        (∀ (hd : 1 ≤ d) (v : Fin n), p ⟨k - d, by omega⟩ ≤ π.symm v → σ.symm v = π.symm v) := by
      intro d
      induction d with
      | zero =>
        intro _
        exact ⟨hπ, rfl, fun _ _ _ => Iff.rfl, fun hd => by omega⟩
      | succ d ih =>
        intro hdk
        match d with
        | 0 =>
          dsimp only [psiRec]
          let c : Fin k := ⟨k - 1, by omega⟩
          have hc_mem : mEmb c ∈ M := Finset.orderEmbOfFin_mem M rfl c
          have hS_val : ∀ v ∈ B (k - 1), v < mEmb c := fun v hv => ((hB_mem c v).mp hv).1
          have hS_pos : ∀ v ∈ B (k - 1), π.symm v < π.symm (mEmb c) := fun v hv => ((hB_mem c v).mp hv).2
          have hpres := revSubword_preserves_MI_and_AMinus hπ hc_mem hS_val hS_pos
          refine ⟨hpres.1, hpres.2, ?_, ?_⟩
          · intro j hj v
            have hpc_lt : p c < p j := hp_anti j c hj
            exact revSubword_symm_lt_bound_iff (B (k - 1)) π (p j)
              (fun u hu => lt_trans (hS_pos u hu) hpc_lt) v
          · intro _ v hv
            have hnot : v ∉ B (k - 1) := fun h => absurd (lt_of_le_of_lt hv (hS_pos v h)) (lt_irrefl _)
            exact revSubword_symm_of_notMem (B (k - 1)) π hnot
        | d' + 1 =>
          have ih' := ih (by omega)
          dsimp only at ih'
          dsimp only [psiRec]
          set prev := psiRec B k π (d' + 1)
          let c1 : Fin k := ⟨k - d' - 1, by omega⟩
          let c0 : Fin k := ⟨k - d' - 2, by omega⟩
          have hc0_lt_c1 : c0 < c1 := Fin.lt_def.mpr (by dsimp [c0, c1]; omega)
          have hpc1_lt_pc0 : p c1 < p c0 := hp_anti c0 c1 hc0_lt_c1
          have hprev_eq_I := inSnMI_eq_on_I ih'.1 hπ
          have hprev_pc0 : prev.symm (mEmb c0) = p c0 :=
            hprev_eq_I.2 (mEmb c0) (Finset.orderEmbOfFin_mem M rfl c0)
          have hprev_pc1 : prev.symm (mEmb c1) = p c1 :=
            hprev_eq_I.2 (mEmb c1) (Finset.orderEmbOfFin_mem M rfl c1)
          have hB0_pos_prev : ∀ v ∈ B c0.val, prev.symm v < p c0 := by
            intro v hv
            have hc0_lt : c0.val < k - (d' + 1) := by dsimp [c0]; omega
            exact (ih'.2.2.1 c0 hc0_lt v).mpr ((hB_mem c0 v).mp hv).2
          have hS1_val : ∀ v ∈ B c1.val ∩ B c0.val, v < mEmb c0 :=
            fun v hv => ((hB_mem c0 v).mp (Finset.mem_inter.mp hv).2).1
          have hS1_pos : ∀ v ∈ B c1.val ∩ B c0.val, prev.symm v < prev.symm (mEmb c0) := by
            intro v hv; rw [hprev_pc0]; exact hB0_pos_prev v (Finset.mem_inter.mp hv).2
          have hpres1 := revSubword_preserves_MI_and_AMinus ih'.1
            (Finset.orderEmbOfFin_mem M rfl c0) hS1_val hS1_pos
          set mid := revSubword (B c1.val ∩ B c0.val) prev
          have hmid_eq_I := inSnMI_eq_on_I hpres1.1 hπ
          have hmid_pc0 : mid.symm (mEmb c0) = p c0 :=
            hmid_eq_I.2 (mEmb c0) (Finset.orderEmbOfFin_mem M rfl c0)
          have hB0_pos_mid : ∀ v ∈ B c0.val, mid.symm v < mid.symm (mEmb c0) := by
            intro v hv
            rw [hmid_pc0]
            exact (revSubword_symm_lt_bound_iff _ prev (p c0)
              (fun u hu => hB0_pos_prev u (Finset.mem_inter.mp hu).2) v).mpr (hB0_pos_prev v hv)
          have hS2_val : ∀ v ∈ B c0.val, v < mEmb c0 := fun v hv => ((hB_mem c0 v).mp hv).1
          have hpres2 := revSubword_preserves_MI_and_AMinus hpres1.1
            (Finset.orderEmbOfFin_mem M rfl c0) hS2_val hB0_pos_mid
          refine ⟨hpres2.1, hpres2.2.trans (hpres1.2.trans ih'.2.1), ?_, ?_⟩
          · intro j hj v
            have hj_lt_c0 : j < c0 := Fin.lt_def.mpr (by dsimp [c0]; omega)
            have hpc0_lt_pj : p c0 < p j := hp_anti j c0 hj_lt_c0
            have h1 := revSubword_symm_lt_bound_iff (B c0.val) mid (p j)
              (fun u hu => lt_trans (hmid_pc0 ▸ hB0_pos_mid u hu) hpc0_lt_pj) v
            have h2 := revSubword_symm_lt_bound_iff (B c1.val ∩ B c0.val) prev (p j)
              (fun u hu => lt_trans (hB0_pos_prev u (Finset.mem_inter.mp hu).2) hpc0_lt_pj) v
            have h3 := ih'.2.2.1 j (by omega) v
            exact h1.trans (h2.trans h3)
          · intro _ v hv
            have hvc0 : p c0 ≤ π.symm v := by
              have : (⟨k - (d' + 1 + 1), by omega⟩ : Fin k) = c0 := Fin.ext (by dsimp [c0]; omega)
              rwa [this] at hv
            have hnot0 : v ∉ B c0.val := fun h => absurd (lt_of_le_of_lt hvc0 ((hB_mem c0 v).mp h).2) (lt_irrefl _)
            have hnot01 : v ∉ B c1.val ∩ B c0.val := fun h => hnot0 (Finset.mem_inter.mp h).2
            have hprev_v : prev.symm v = π.symm v := by
              have hvc1 : p ⟨k - (d' + 1), by omega⟩ ≤ π.symm v := by
                have hc1' : (⟨k - (d' + 1), by omega⟩ : Fin k) = c1 := Fin.ext (by dsimp [c1]; omega)
                rw [hc1']; exact le_trans (le_of_lt hpc1_lt_pc0) hvc0
              exact ih'.2.2.2 (by omega) v hvc1
            rw [revSubword_symm_of_notMem _ mid hnot0, revSubword_symm_of_notMem _ prev hnot01, hprev_v]
    have hinv_k := hinv k (le_refl k)
    refine ⟨hinv_k.1, hinv_k.2.1, fun y hy => ?_⟩
    -- Fix y ∉ M. Find s (smallest index with y < mEmb s) and r (largest index with π.symm y < p r).
    let m_y := nextRLM hn M hMtop y hy
    have hm_y_mem : m_y ∈ M := (nextRLM_mem hn hMtop hy).1
    let s : Fin k := (M.orderIsoOfFin rfl).symm ⟨m_y, hm_y_mem⟩
    have hs_eq : mEmb s = m_y := congrArg Subtype.val ((M.orderIsoOfFin rfl).apply_symm_apply ⟨m_y, hm_y_mem⟩)
    have hy_lt_m : ∀ j : Fin k, y < mEmb j ↔ s ≤ j := by
      intro j
      constructor
      · intro h
        have hle : mEmb s ≤ mEmb j := by
          rw [hs_eq]; exact nextRLM_le hn hMtop hy (Finset.orderEmbOfFin_mem M rfl j) h
        exact mEmb.le_iff_le.mp hle
      · intro h
        exact lt_of_lt_of_le (hs_eq ▸ (nextRLM_mem hn hMtop hy).2) (mEmb.monotone h)
    have hS_pos_nonempty : (Finset.univ.filter fun j : Fin k => π.symm y < p j).Nonempty := by
      refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      dsimp [p]; rw [hs_eq]; exact symm_lt_symm_nextRLM hn hMtop hπ hy
    let r : Fin k := (Finset.univ.filter fun j : Fin k => π.symm y < p j).max' hS_pos_nonempty
    have hr_lt : π.symm y < p r := (Finset.mem_filter.mp (Finset.max'_mem _ hS_pos_nonempty)).2
    have hs_le_r : s ≤ r := Finset.le_max' _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      dsimp [p]; rw [hs_eq]; exact symm_lt_symm_nextRLM hn hMtop hπ hy⟩)
    have hy_lt_p : ∀ j : Fin k, π.symm y < p j ↔ j ≤ r := by
      intro j
      constructor
      · intro h; exact Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · intro h; exact lt_of_lt_of_le hr_lt (hp_anti_le j r h)
    -- Phase 1 (γ): for d < k - r.val, y is untouched and all x < y keep order relative to y and p s
    have hphase1 : ∀ d : ℕ, d < k - r.val →
        let σ := psiRec B k π d
        σ.symm y = π.symm y ∧
        ∀ x : Fin n, x < y →
          (σ.symm x < σ.symm y ↔ π.symm x < π.symm y) ∧ (σ.symm x < p s ↔ π.symm x < p s) := by
      intro d
      induction d with
      | zero => intro _; exact ⟨rfl, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩
      | succ d ih =>
        intro hd
        have hstep_pres : ∀ (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (c : Fin k),
            r < c → (∀ v ∈ S, σ.symm v < p c) → σ.symm y = π.symm y →
            (revSubword S σ).symm y = π.symm y ∧
            ∀ x : Fin n,
              ((revSubword S σ).symm x < π.symm y ↔ σ.symm x < π.symm y) ∧
              ((revSubword S σ).symm x < p s ↔ σ.symm x < p s) := by
          intro σ S c hrc hSpos hsy
          have hpc_lt_y : p c < π.symm y := by
            have hle : p c ≤ π.symm y := not_lt.mp (fun h => not_le.mpr hrc ((hy_lt_p c).mp h))
            have hne : p c ≠ π.symm y := fun h =>
              hy (by have := congrArg π h; simp only [p, Equiv.apply_symm_apply] at this; rw [← this]; exact Finset.orderEmbOfFin_mem M rfl c)
            exact lt_of_le_of_ne hle hne
          have hpc_lt_ps : p c < p s := hp_anti s c (lt_of_le_of_lt hs_le_r hrc)
          have hynot : y ∉ S := fun h => absurd (lt_trans (hsy ▸ hSpos y h) hpc_lt_y) (lt_irrefl _)
          refine ⟨by rw [revSubword_symm_of_notMem S σ hynot, hsy], fun x =>
            ⟨revSubword_symm_lt_bound_iff S σ (π.symm y) (fun v hv => lt_trans (hSpos v hv) hpc_lt_y) x,
             revSubword_symm_lt_bound_iff S σ (p s) (fun v hv => lt_trans (hSpos v hv) hpc_lt_ps) x⟩⟩
        match d with
        | 0 =>
          dsimp only [psiRec]
          let c : Fin k := ⟨k - 1, by omega⟩
          have hrc : r < c := Fin.lt_def.mpr (by dsimp [c]; omega)
          have h := hstep_pres π (B (k - 1)) c hrc (fun v hv => ((hB_mem c v).mp hv).2) rfl
          refine ⟨h.1, fun x _ => ?_⟩
          rw [h.1]; exact h.2 x
        | d' + 1 =>
          have ih' := ih (by omega)
          dsimp only at ih'
          dsimp only [psiRec]
          set prev := psiRec B k π (d' + 1)
          let c1 : Fin k := ⟨k - d' - 1, by omega⟩
          let c0 : Fin k := ⟨k - d' - 2, by omega⟩
          have hrc0 : r < c0 := Fin.lt_def.mpr (by dsimp [c0]; omega)
          have hinv_prev := hinv (d' + 1) (by omega)
          dsimp only at hinv_prev
          have hB0_pos : ∀ v ∈ B c0.val, prev.symm v < p c0 := fun v hv =>
            (hinv_prev.2.2.1 c0 (by dsimp [c0]; omega) v).mpr ((hB_mem c0 v).mp hv).2
          have h1 := hstep_pres prev (B c1.val ∩ B c0.val) c0 hrc0
            (fun v hv => hB0_pos v (Finset.mem_inter.mp hv).2) ih'.1
          set mid := revSubword (B c1.val ∩ B c0.val) prev
          have hB0_mid : ∀ v ∈ B c0.val, mid.symm v < p c0 := fun v hv =>
            (revSubword_symm_lt_bound_iff _ prev (p c0)
              (fun u hu => hB0_pos u (Finset.mem_inter.mp hu).2) v).mpr (hB0_pos v hv)
          have h2 := hstep_pres mid (B c0.val) c0 hrc0 hB0_mid h1.1
          refine ⟨h2.1, fun x hx => ?_⟩
          rw [h2.1]
          have hihx := ih'.2 x hx
          rw [ih'.1] at hihx
          exact ⟨(h2.2 x).1.trans ((h1.2 x).1.trans hihx.1),
            (h2.2 x).2.trans ((h1.2 x).2.trans hihx.2)⟩
    -- Phase 2 (β): for k - r.val ≤ d ≤ k - s.val (let c = k - d, so s ≤ c ≤ r):
    -- σ.symm y < p c, and for all x < y:
    --   if π.symm x < p c then σ.symm x < p c ∧ (σ.symm x < σ.symm y ↔ π.symm y < π.symm x)
    --   else σ.symm x = π.symm x
    have hphase2 : ∀ t : ℕ, t ≤ r.val - s.val →
        let d := k - r.val + t
        let c : Fin k := ⟨r.val - t, by omega⟩
        let σ := psiRec B k π d
        σ.symm y < p c ∧
        ∀ x : Fin n, x < y →
          (π.symm x < p c → σ.symm x < p c ∧ (σ.symm x < σ.symm y ↔ π.symm y < π.symm x)) ∧
          (p c ≤ π.symm x → σ.symm x = π.symm x) := by
      intro t
      induction t with
      | zero =>
        intro _
        dsimp only
        have hr_idx : (⟨r.val - 0, by omega⟩ : Fin k) = r := Fin.ext (by simp)
        rw [hr_idx]
        have hyBr : y ∈ B r.val := (hB_mem r y).mpr ⟨(hy_lt_m r).mpr hs_le_r, hr_lt⟩
        have hdr_pos : 1 ≤ k - r.val := by have := r.isLt; omega
        by_cases hr_top : r.val = k - 1
        · have hd1 : k - r.val + 0 = 1 := by omega
          rw [hd1]
          dsimp only [psiRec]
          have hkr : k - 1 = r.val := hr_top.symm
          rw [hkr]
          have hBr_pos : ∀ v ∈ B r.val, π.symm v < p r := fun v hv => ((hB_mem r v).mp hv).2
          refine ⟨(revSubword_symm_lt_bound_iff _ π (p r) hBr_pos y).mpr hr_lt, fun x hx => ⟨?_, ?_⟩⟩
          · intro hxr
            have hxBr : x ∈ B r.val := (hB_mem r x).mpr ⟨lt_trans hx ((hy_lt_m r).mpr hs_le_r), hxr⟩
            exact ⟨(revSubword_symm_lt_bound_iff _ π (p r) hBr_pos x).mpr hxr,
              revSubword_symm_lt_iff_of_mem (B r.val) π hxBr hyBr⟩
          · intro hxr
            have hxnot : x ∉ B r.val := fun h => absurd (lt_of_le_of_lt hxr ((hB_mem r x).mp h).2) (lt_irrefl _)
            exact revSubword_symm_of_notMem (B r.val) π hxnot
        · obtain ⟨d', hd'⟩ : ∃ d', k - r.val + 0 = d' + 2 := ⟨k - r.val - 2, by have := r.isLt; omega⟩
          rw [hd']
          dsimp only [psiRec]
          set prev := psiRec B k π (d' + 1)
          have hc0_eq : k - d' - 2 = r.val := by omega
          have hc1_eq : k - d' - 1 = r.val + 1 := by omega
          let c1 : Fin k := ⟨r.val + 1, by have := r.isLt; omega⟩
          have hp1 := hphase1 (d' + 1) (by omega)
          dsimp only at hp1
          have hinv_prev := hinv (d' + 1) (by omega)
          dsimp only at hinv_prev
          have hBr_prev : ∀ v ∈ B r.val, prev.symm v < p r := fun v hv =>
            (hinv_prev.2.2.1 r (by omega) v).mpr ((hB_mem r v).mp hv).2
          have hBc1_prev : ∀ v ∈ B c1.val, prev.symm v < p c1 := fun v hv => by
            have h1 : ∀ u ∈ B c1.val, π.symm u < p c1 := fun u hu => ((hB_mem c1 u).mp hu).2
            have hinv_p := hinv (d' + 1) (by omega)
            dsimp only at hinv_p
            by_cases hu : p c1 ≤ π.symm v
            · exact absurd (lt_of_le_of_lt hu (h1 v hv)) (lt_irrefl _)
            · -- prev = psiRec (d' + 1), c1 = k - (d' + 1). Use hinv at d'+1? No: v ∈ B c1 could have been moved inside < p c1!
              -- Wait: prev.symm v < p c1 iff v was NOT moved out of < p c1, i.e. by induction on positions!
              -- Even simpler: by hinv (d' + 1), every w with p c1 ≤ π.symm w has prev.symm w = π.symm w ≥ p c1!
              -- Since prev.symm is a bijection, if prev.symm v ≥ p c1, let w = π (prev.symm v); then π.symm w = prev.symm v ≥ p c1, so prev.symm w = prev.symm v, hence w = v, contradicting π.symm v < p c1!
              by_contra hge
              have hge' : p c1 ≤ prev.symm v := not_lt.mp hge
              let w := π (prev.symm v)
              have hw_ge : p ⟨k - (d' + 1), by omega⟩ ≤ π.symm w := by
                have hc1' : (⟨k - (d' + 1), by omega⟩ : Fin k) = c1 := Fin.ext (by dsimp [c1]; omega)
                rw [hc1']; dsimp [w]; simpa using hge'
              have hweq := hinv_p.2.2.2 (by omega) w hw_ge
              dsimp [w] at hweq
              simp only [Equiv.symm_apply_apply] at hweq
              have hv_eq : w = v := prev.symm.injective hweq
              have : p c1 ≤ π.symm v := by rw [← hv_eq]; dsimp [w]; simpa using hge'
              exact absurd (lt_of_le_of_lt this (h1 v hv)) (lt_irrefl _)
          have hpc1_lt_y : p c1 < π.symm y := by
            have hle : p c1 ≤ π.symm y := not_lt.mp (fun h => by
              have := (hy_lt_p c1).mp h; change r.val + 1 ≤ r.val at this; omega)
            have hne : p c1 ≠ π.symm y := fun h =>
              hy (by have := congrArg π h; simp only [p, Equiv.apply_symm_apply] at this; rw [← this]; exact Finset.orderEmbOfFin_mem M rfl c1)
            exact lt_of_le_of_ne hle hne
          rw [hc1_eq, hc0_eq]
          set mid := revSubword (B c1.val ∩ B r.val) prev
          have hynot_c1 : y ∉ B c1.val ∩ B r.val := fun h => by
            have := ((hB_mem c1 y).mp (Finset.mem_inter.mp h).1).2
            exact absurd (lt_trans this hpc1_lt_y) (lt_irrefl _)
          have hmid_y : mid.symm y = π.symm y := by
            rw [revSubword_symm_of_notMem _ prev hynot_c1, hp1.1]
          have hBr_mid : ∀ v ∈ B r.val, mid.symm v < p r := fun v hv =>
            (revSubword_symm_lt_bound_iff _ prev (p r)
              (fun u hu => hBr_prev u (Finset.mem_inter.mp hu).2) v).mpr (hBr_prev v hv)
          refine ⟨(revSubword_symm_lt_bound_iff (B r.val) mid (p r) hBr_mid y).mpr (hmid_y ▸ hr_lt),
            fun x hx => ⟨?_, ?_⟩⟩
          · intro hxr
            have hxBr : x ∈ B r.val := (hB_mem r x).mpr ⟨lt_trans hx ((hy_lt_m r).mpr hs_le_r), hxr⟩
            have hmid_xy : mid.symm x < mid.symm y ↔ π.symm x < π.symm y := by
              rw [hmid_y]
              have h1 := revSubword_symm_lt_bound_iff (B c1.val ∩ B r.val) prev (π.symm y)
                (fun u hu => lt_trans (hBc1_prev u (Finset.mem_inter.mp hu).1) hpc1_lt_y) x
              have h2 := (hp1.2 x hx).1
              rw [hp1.1] at h2
              exact h1.trans h2
            refine ⟨(revSubword_symm_lt_bound_iff (B r.val) mid (p r) hBr_mid x).mpr (hBr_mid x hxBr), ?_⟩
            rw [revSubword_symm_lt_iff_of_mem (B r.val) mid hxBr hyBr]
            constructor
            · intro h
              have hne : mid.symm x ≠ mid.symm y := ne_of_gt h
              have hnot : ¬ mid.symm x < mid.symm y := not_lt.mpr (le_of_lt h)
              have hnot' : ¬ π.symm x < π.symm y := mt hmid_xy.mpr hnot
              exact lt_of_le_of_ne (not_lt.mp hnot') (fun heq => ne_of_lt hx (π.symm.injective heq.symm))
            · intro h
              have hnot' : ¬ π.symm x < π.symm y := not_lt.mpr (le_of_lt h)
              have hnot : ¬ mid.symm x < mid.symm y := mt hmid_xy.mp hnot'
              exact lt_of_le_of_ne (not_lt.mp hnot) (fun heq => ne_of_lt hx (mid.symm.injective heq.symm))
          · intro hxr
            have hxr' : p ⟨k - (d' + 2), by omega⟩ ≤ π.symm x := by
              have : (⟨k - (d' + 2), by omega⟩ : Fin k) = r := Fin.ext (by omega)
              rwa [this]
            have hinv_cur := hinv (d' + 2) (by omega)
            dsimp only at hinv_cur
            have := hinv_cur.2.2.2 (by omega) x hxr'
            simpa only [psiRec, hc1_eq, hc0_eq] using this
      | succ t ih =>
        intro hts
        have ih' := ih (by omega)
        dsimp only at ih'
        have hd_eq : k - r.val + (t + 1) = (k - r.val + t - 1) + 2 := by have := r.isLt; omega
        let d' := k - r.val + t - 1
        let c1 : Fin k := ⟨r.val - t, by omega⟩
        let c0 : Fin k := ⟨r.val - (t + 1), by omega⟩
        have hc0_lt_c1 : c0 < c1 := Fin.lt_def.mpr (by dsimp [c0, c1]; omega)
        have hpc1_lt_pc0 : p c1 < p c0 := hp_anti c0 c1 hc0_lt_c1
        have hprev_idx : d' + 1 = k - r.val + t := by dsimp [d']; have := r.isLt; omega
        have hc1_eq : k - d' - 1 = c1.val := by dsimp [d', c1]; omega
        have hc0_eq : k - d' - 2 = c0.val := by dsimp [d', c0]; omega
        dsimp only
        rw [hd_eq]
        dsimp only [psiRec]
        rw [hprev_idx, hc1_eq, hc0_eq]
        set prev := psiRec B k π (k - r.val + t)
        set mid := revSubword (B c1.val ∩ B c0.val) prev
        have hinv_prev := hinv (k - r.val + t) (by omega)
        dsimp only at hinv_prev
        have hBc0_prev : ∀ v ∈ B c0.val, prev.symm v < p c0 := fun v hv =>
          (hinv_prev.2.2.1 c0 (by dsimp [c0]; omega) v).mpr ((hB_mem c0 v).mp hv).2
        have hBc1_prev : ∀ v ∈ B c1.val, prev.symm v < p c1 := fun v hv => by
          by_contra hge
          have hge' : p c1 ≤ prev.symm v := not_lt.mp hge
          let w := π (prev.symm v)
          have hw_ge : p ⟨k - (k - r.val + t), by omega⟩ ≤ π.symm w := by
            have : (⟨k - (k - r.val + t), by omega⟩ : Fin k) = c1 := Fin.ext (by dsimp [c1]; omega)
            rw [this]; dsimp [w]; simpa using hge'
          have hweq := hinv_prev.2.2.2 (by have := r.isLt; omega) w hw_ge
          dsimp [w] at hweq; simp only [Equiv.symm_apply_apply] at hweq
          have hv_eq : w = v := prev.symm.injective hweq
          have : p c1 ≤ π.symm v := by rw [← hv_eq]; dsimp [w]; simpa using hge'
          exact absurd (lt_of_le_of_lt this ((hB_mem c1 v).mp hv).2) (lt_irrefl _)
        have hBc0_mid : ∀ v ∈ B c0.val, mid.symm v < p c0 := fun v hv =>
          (revSubword_symm_lt_bound_iff _ prev (p c0)
            (fun u hu => hBc0_prev u (Finset.mem_inter.mp hu).2) v).mpr (hBc0_prev v hv)
        have hyBc0 : y ∈ B c0.val := (hB_mem c0 y).mpr ⟨(hy_lt_m c0).mpr (by dsimp [c0]; change s.val ≤ r.val - (t + 1); omega),
          (hy_lt_p c0).mpr (by dsimp [c0]; change r.val - (t + 1) ≤ r.val; omega)⟩
        have hyBc1 : y ∈ B c1.val := (hB_mem c1 y).mpr ⟨(hy_lt_m c1).mpr (by dsimp [c1]; change s.val ≤ r.val - t; omega),
          (hy_lt_p c1).mpr (by dsimp [c1]; change r.val - t ≤ r.val; omega)⟩
        have hyB01 : y ∈ B c1.val ∩ B c0.val := Finset.mem_inter.mpr ⟨hyBc1, hyBc0⟩
        refine ⟨(revSubword_symm_lt_bound_iff (B c0.val) mid (p c0) hBc0_mid y).mpr (hBc0_mid y hyBc0),
          fun x hx => ⟨?_, ?_⟩⟩
        · intro hxc0
          have hxBc0 : x ∈ B c0.val := (hB_mem c0 x).mpr
            ⟨lt_trans hx ((hy_lt_m c0).mpr (by dsimp [c0]; change s.val ≤ r.val - (t + 1); omega)), hxc0⟩
          refine ⟨(revSubword_symm_lt_bound_iff (B c0.val) mid (p c0) hBc0_mid x).mpr (hBc0_mid x hxBc0), ?_⟩
          by_cases hxc1 : π.symm x < p c1
          · have hxBc1 : x ∈ B c1.val := (hB_mem c1 x).mpr
              ⟨lt_trans hx ((hy_lt_m c1).mpr (by dsimp [c1]; change s.val ≤ r.val - t; omega)), hxc1⟩
            have hxB01 : x ∈ B c1.val ∩ B c0.val := Finset.mem_inter.mpr ⟨hxBc1, hxBc0⟩
            rw [revSubword_symm_lt_iff_of_mem (B c0.val) mid hxBc0 hyBc0,
              revSubword_symm_lt_iff_of_mem (B c1.val ∩ B c0.val) prev hyB01 hxB01]
            exact ((ih'.2 x hx).1 hxc1).2
          · have hge1 : p c1 ≤ π.symm x := not_lt.mp hxc1
            have hxnot : x ∉ B c1.val ∩ B c0.val := fun h =>
              absurd (lt_of_le_of_lt hge1 ((hB_mem c1 x).mp (Finset.mem_inter.mp h).1).2) (lt_irrefl _)
            have hmid_x : mid.symm x = π.symm x := by
              rw [revSubword_symm_of_notMem _ prev hxnot, (ih'.2 x hx).2 hge1]
            have hmid_y : mid.symm y < p c1 :=
              (revSubword_symm_lt_bound_iff _ prev (p c1)
                (fun u hu => hBc1_prev u (Finset.mem_inter.mp hu).1) y).mpr (hBc1_prev y hyBc1)
            have hmid_lt : mid.symm y < mid.symm x := lt_of_lt_of_le hmid_y (hmid_x ▸ hge1)
            have hpi_lt : π.symm y < π.symm x := lt_of_lt_of_le ((hy_lt_p c1).mpr (by dsimp [c1]; change r.val - t ≤ r.val; omega)) hge1
            rw [revSubword_symm_lt_iff_of_mem (B c0.val) mid hxBc0 hyBc0]
            exact iff_of_true hmid_lt hpi_lt
        · intro hge0
          have hxnot0 : x ∉ B c0.val := fun h => absurd (lt_of_le_of_lt hge0 ((hB_mem c0 x).mp h).2) (lt_irrefl _)
          have hxnot01 : x ∉ B c1.val ∩ B c0.val := fun h => hxnot0 (Finset.mem_inter.mp h).2
          have hge1 : p c1 ≤ π.symm x := le_trans (le_of_lt hpc1_lt_pc0) hge0
          rw [revSubword_symm_of_notMem _ mid hxnot0, revSubword_symm_of_notMem _ prev hxnot01,
            (ih'.2 x hx).2 hge1]
    -- Evaluate Phase 2 at t = r.val - s.val (d = k - s.val, c = s):
    have hp2_end := hphase2 (r.val - s.val) (le_refl _)
    dsimp only at hp2_end
    have hidx_s : (⟨r.val - (r.val - s.val), by omega⟩ : Fin k) = s :=
      Fin.ext (by change r.val - (r.val - s.val) = s.val; have : s.val ≤ r.val := hs_le_r; omega)
    have hd_s : k - r.val + (r.val - s.val) = k - s.val := by
      have : s.val ≤ r.val := hs_le_r; have := r.isLt; omega
    rw [hidx_s, hd_s] at hp2_end
    set σs := psiRec B k π (k - s.val)
    have hσs_MI : inSnMI M I σs := (hinv (k - s.val) (by omega)).1
    have hσs_ps : σs.symm m_y = p s := by
      rw [← hs_eq]; exact (inSnMI_eq_on_I hσs_MI hπ).2 (mEmb s) (Finset.orderEmbOfFin_mem M rfl s)
    have hswap_s : caVal π y = ciVal σs y ∧ ciVal π y = caVal σs y := by
      constructor
      · dsimp [caVal, ciVal]
        congr 1; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [isInAPlus_iff_of_notMem hn hMtop hπ hy, isInIPlus_iff_nextRLM hn hMtop hσs_MI hy]
        change x < y ∧ π.symm x < π.symm y ↔ x < y ∧ σs.symm y < σs.symm x ∧ σs.symm x < σs.symm m_y
        rw [hσs_ps]
        constructor
        · rintro ⟨hxy, hlt⟩
          have hxps : π.symm x < p s := lt_trans hlt (by dsimp [p]; rw [hs_eq]; exact symm_lt_symm_nextRLM hn hMtop hπ hy)
          have h := (hp2_end.2 x hxy).1 hxps
          have hnot : ¬ σs.symm x < σs.symm y := mt h.2.mp (not_lt.mpr (le_of_lt hlt))
          exact ⟨hxy, lt_of_le_of_ne (not_lt.mp hnot) (fun heq => ne_of_lt hxy (σs.symm.injective heq.symm)), h.1⟩
        · rintro ⟨hxy, hgt, hxps_new⟩
          have hxps : π.symm x < p s := by
            by_contra hge
            have heq := (hp2_end.2 x hxy).2 (not_lt.mp hge)
            rw [heq] at hxps_new
            exact hge hxps_new
          have h := (hp2_end.2 x hxy).1 hxps
          have hnot : ¬ π.symm y < π.symm x := mt h.2.mpr (not_lt.mpr (le_of_lt hgt))
          exact ⟨hxy, lt_of_le_of_ne (not_lt.mp hnot) (fun heq => ne_of_lt hxy (π.symm.injective heq))⟩
      · dsimp [ciVal, caVal]
        congr 1; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [isInIPlus_iff_nextRLM hn hMtop hπ hy, isInAPlus_iff_of_notMem hn hMtop hσs_MI hy]
        change x < y ∧ π.symm y < π.symm x ∧ π.symm x < π.symm m_y ↔ x < y ∧ σs.symm x < σs.symm y
        have hpi_ps : π.symm m_y = p s := by dsimp [p]; rw [hs_eq]
        rw [hpi_ps]
        constructor
        · rintro ⟨hxy, hgt, hxps⟩
          exact ⟨hxy, ((hp2_end.2 x hxy).1 hxps).2.mpr hgt⟩
        · rintro ⟨hxy, hlt⟩
          have hxps : π.symm x < p s := by
            by_contra hge
            have heq := (hp2_end.2 x hxy).2 (not_lt.mp hge)
            rw [heq] at hlt
            exact absurd (lt_of_lt_of_le (lt_trans hlt hp2_end.1) (not_lt.mp hge)) (lt_irrefl _)
          exact ⟨hxy, ((hp2_end.2 x hxy).1 hxps).2.mp hlt, hxps⟩
    -- Phase 3 (α): for all t ≤ s.val (d = k - s.val + t), caVal and ciVal at y stay unchanged!
    have hphase3 : ∀ t : ℕ, t ≤ s.val →
        let σ := psiRec B k π (k - s.val + t)
        caVal σ y = caVal σs y ∧ ciVal σ y = ciVal σs y := by
      intro t
      induction t with
      | zero => intro _; simp [σs]
      | succ t ih =>
        intro hts
        have ih' := ih (by omega)
        dsimp only at ih'
        have hstep3 : ∀ (σ : Equiv.Perm (Fin n)) (hσ : inSnMI M I σ) (S : Finset (Fin n))
            (hS_lt : ∀ v ∈ S, v < y) (hrev_MI : inSnMI M I (revSubword S σ)),
            caVal (revSubword S σ) y = caVal σ y ∧ ciVal (revSubword S σ) y = ciVal σ y := by
          intro σ hσ S hS_lt hrev_MI
          have hynot : y ∉ S := fun h => absurd (hS_lt y h) (lt_irrefl y)
          have hypos : (revSubword S σ).symm y = σ.symm y := revSubword_symm_of_notMem S σ hynot
          have hmpos : (revSubword S σ).symm m_y = σ.symm m_y :=
            (inSnMI_eq_on_I hrev_MI hσ).2 m_y hm_y_mem
          constructor
          · rw [caVal_eq_card_pos hn hMtop hrev_MI hy, caVal_eq_card_pos hn hMtop hσ hy, hypos]
            congr 1; ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, revSubword_val_lt_iff S σ y hS_lt]
          · rw [ciVal_eq_card_pos hn hMtop hrev_MI hy, ciVal_eq_card_pos hn hMtop hσ hy, hypos]
            change (Finset.univ.filter fun j => σ.symm y < j ∧ j < (revSubword S σ).symm m_y ∧ revSubword S σ j < y).card =
              (Finset.univ.filter fun j => σ.symm y < j ∧ j < σ.symm m_y ∧ σ j < y).card
            rw [hmpos]
            congr 1; ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, revSubword_val_lt_iff S σ y hS_lt]
        have hd_eq : k - s.val + (t + 1) = (k - s.val + t - 1) + 2 := by have := s.isLt; omega
        let d' := k - s.val + t - 1
        let c0 : Fin k := ⟨s.val - (t + 1), by omega⟩
        let c1 : Fin k := ⟨s.val - t, by omega⟩
        have hprev_idx : d' + 1 = k - s.val + t := by dsimp [d']; have := s.isLt; omega
        have hc0_eq : k - d' - 2 = c0.val := by dsimp [d', c0]; omega
        have hc1_eq : k - d' - 1 = c1.val := by dsimp [d', c1]; omega
        have hmc0_lt_y : mEmb c0 < y := by
          have hnot : ¬ y < mEmb c0 := fun h => by
            have := (hy_lt_m c0).mp h; change s.val ≤ s.val - (t + 1) at this; omega
          have hne : mEmb c0 ≠ y := fun h => hy (h ▸ Finset.orderEmbOfFin_mem M rfl c0)
          exact lt_of_le_of_ne (not_lt.mp hnot) hne
        have hBc0_lt : ∀ v ∈ B c0.val, v < y := fun v hv => lt_trans ((hB_mem c0 v).mp hv).1 hmc0_lt_y
        dsimp only
        rw [hd_eq]
        dsimp only [psiRec]
        rw [hprev_idx, hc1_eq, hc0_eq]
        set prev := psiRec B k π (k - s.val + t)
        have hinv_prev := hinv (k - s.val + t) (by omega)
        dsimp only at hinv_prev
        have hprev_pc0 : prev.symm (mEmb c0) = p c0 :=
          (inSnMI_eq_on_I hinv_prev.1 hπ).2 (mEmb c0) (Finset.orderEmbOfFin_mem M rfl c0)
        have hBc0_pos_prev : ∀ v ∈ B c0.val, prev.symm v < prev.symm (mEmb c0) := by
          intro v hv; rw [hprev_pc0]
          exact (hinv_prev.2.2.1 c0 (by dsimp [c0]; omega) v).mpr ((hB_mem c0 v).mp hv).2
        have hmid_MI : inSnMI M I (revSubword (B c1.val ∩ B c0.val) prev) :=
          (revSubword_preserves_MI_and_AMinus hinv_prev.1 (Finset.orderEmbOfFin_mem M rfl c0)
            (fun v hv => ((hB_mem c0 v).mp (Finset.mem_inter.mp hv).2).1)
            (fun v hv => hBc0_pos_prev v (Finset.mem_inter.mp hv).2)).1
        have hfinal_MI : inSnMI M I (revSubword (B c0.val) (revSubword (B c1.val ∩ B c0.val) prev)) := by
          have hthis := (hinv (k - s.val + (t + 1)) (by omega)).1
          rw [hd_eq] at hthis
          dsimp only [psiRec] at hthis
          rw [hprev_idx, hc1_eq, hc0_eq] at hthis
          exact hthis
        have h1 := hstep3 prev hinv_prev.1 (B c1.val ∩ B c0.val)
          (fun v hv => hBc0_lt v (Finset.mem_inter.mp hv).2) hmid_MI
        have h2 := hstep3 (revSubword (B c1.val ∩ B c0.val) prev) hmid_MI (B c0.val) hBc0_lt hfinal_MI
        exact ⟨h2.1.trans (h1.1.trans ih'.1), h2.2.trans (h1.2.trans ih'.2)⟩
    have hp3_end := hphase3 s.val (le_refl _)
    dsimp only at hp3_end
    have hks : k - s.val + s.val = k := by have := s.isLt; omega
    rw [hks] at hp3_end
    exact ⟨hswap_s.1.trans hp3_end.2.symm, hswap_s.2.trans hp3_end.1.symm⟩
  refine ⟨ψ, fun π hπ => (hmain π hπ).1, ?_, fun π hπ => (hmain π hπ).2.2, fun π hπ => (hmain π hπ).2.1⟩
  intro π hπ
  have h1 := hmain π hπ
  have h2 := hmain (ψ π) h1.1
  exact ((prove_claim_9 n hn M I hMI_card hMtop hItop (ψ (ψ π)) π h2.1 hπ).2).mp
    (fun y hy => ((h2.2.2 y hy).2.symm.trans (h1.2.2 y hy).1.symm))


/-! ## Proofs of Claims 11 and 12 (Theorem 11 and Corollary 12: S_1, S_2, T_1, T_2, F_n, mix') -/

theorem boxCoord_fin_card2_eq1 {n : ℕ} (S : Finset (Fin n)) (hcard : S.card = 2)
    (a b : Fin n) (hab : a < b) (hS : S = {a, b}) (x : Fin n) :
    (boxCoord S hcard x).val = 1 ↔ a < x ∧ x ≤ b := by
  have h2 := boxCoord_fin_card2 S hcard a b hab hS x
  dsimp [boxCoord] at h2 ⊢
  rw [hS] at h2 ⊢
  have hcard2 : ({a, b} : Finset (Fin n)).card = 2 := by rw [← hS, hcard]
  have hle2 : (({a, b} : Finset (Fin n)).filter (· < x)).card ≤ 2 := by
    calc (({a, b} : Finset (Fin n)).filter (· < x)).card
        ≤ ({a, b} : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 := hcard2
  have h0 : (({a, b} : Finset (Fin n)).filter (· < x)).card = 0 ↔ x ≤ a := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro h; by_contra hlt; exact h a (Finset.mem_filter.mpr ⟨by simp, not_le.mp hlt⟩)
    · intro hxa z hz
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz.1 with rfl | rfl
      · exact absurd hz.2 (not_lt.mpr hxa)
      · exact absurd (lt_trans hab hz.2) (not_lt.mpr hxa)
  constructor
  · intro h1
    have hne0 : (({a, b} : Finset (Fin n)).filter (· < x)).card ≠ 0 := by omega
    have hne2 : (({a, b} : Finset (Fin n)).filter (· < x)).card ≠ 2 := by omega
    exact ⟨not_le.mp (mt h0.mpr hne0), not_lt.mp (mt h2.mpr hne2)⟩
  · rintro ⟨hax, hxb⟩
    have hne0 : (({a, b} : Finset (Fin n)).filter (· < x)).card ≠ 0 := mt h0.mp (not_le.mpr hax)
    have hne2 : (({a, b} : Finset (Fin n)).filter (· < x)).card ≠ 2 := mt h2.mp (not_lt.mpr hxb)
    omega

theorem mem_S1_occs_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    S ∈ meshOccs 2 pat12 {(1, 2)} n π ↔
      ∃ a b : Fin n, a < b ∧ π a < π b ∧ (∀ x : Fin n, a < x → x < b → π x < π b) ∧ S = {a, b} := by
  dsimp [meshOccs]
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨_, hcard, hord, hbox⟩
    let a := S.orderEmbOfFin hcard 0
    let b := S.orderEmbOfFin hcard 1
    have hab : a < b := (S.orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 2) < 1)
    have hS : S = {a, b} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.orderEmbOfFin_mem S hcard 0
        · exact Finset.orderEmbOfFin_mem S hcard 1
      · rw [hcard, Finset.card_pair (ne_of_lt hab)]
    have hpi : π a < π b := (hord 0 1).mpr (by decide : pat12 0 < pat12 1)
    have himg : S.image π = {π a, π b} := by rw [hS]; ext z; simp
    have hcard_img : (S.image π).card = 2 := by rw [Finset.card_image_of_injective S π.injective, hcard]
    refine ⟨a, b, hab, hpi, fun x hax hxb => ?_, hS⟩
    have hxnot : x ∉ S := by
      rw [hS, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact absurd hax (lt_irrefl _)
      · exact absurd hxb (lt_irrefl _)
    have hx1 : boxCoord S hcard x = 1 :=
      Fin.ext ((boxCoord_fin_card2_eq1 S hcard a b hab hS x).mpr ⟨hax, le_of_lt hxb⟩)
    by_contra hge
    have hgt : π b < π x := lt_of_le_of_ne (not_lt.mp hge) (fun h => ne_of_lt hxb (π.injective h.symm))
    have hy2 : boxCoord (S.image π) hcard_img (π x) = 2 :=
      Fin.ext ((boxCoord_fin_card2 (S.image π) hcard_img (π a) (π b) hpi himg (π x)).mpr hgt)
    apply hbox x hxnot
    rw [hx1, hy2]; simp
  · rintro ⟨a, b, hab, hpi, hmid, rfl⟩
    have hcard : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair (ne_of_lt hab)
    have hemb0 : ({a, b} : Finset (Fin n)).orderEmbOfFin hcard 0 = a := by
      have h0 := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin n)) hcard 0
      have h1 := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin n)) hcard 1
      have h01 := (({a, b} : Finset (Fin n)).orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 2) < 1)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · rw [h0, h1] at h01; exact absurd h01 (lt_irrefl _)
      · exact h0
      · rw [h0, h1] at h01; exact absurd (lt_trans hab h01) (lt_irrefl _)
      · rw [h0, h1] at h01; exact absurd h01 (lt_irrefl _)
    have hemb1 : ({a, b} : Finset (Fin n)).orderEmbOfFin hcard 1 = b := by
      have h1 := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin n)) hcard 1
      have h01 := (({a, b} : Finset (Fin n)).orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 2) < 1)
      rw [hemb0] at h01
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h1 | h1
      · rw [h1] at h01; exact absurd h01 (lt_irrefl _)
      · exact h1
    refine ⟨⟨Finset.subset_univ _, hcard⟩, hcard, ?_, ?_⟩
    · intro p q
      fin_cases p <;> fin_cases q
      · simp [hemb0, pat12]
      · simp [hemb0, hemb1, pat12, hpi]
      · simp only [Fin.mk_one, Fin.zero_eta, hemb0, hemb1, pat12, Equiv.refl_apply]
        exact ⟨fun h => absurd (lt_trans h hpi) (lt_irrefl _), fun h => absurd h (by decide)⟩
      · simp [hemb1, pat12]
    · intro x hxnot hmemR
      simp only [Finset.mem_singleton, Prod.mk.injEq] at hmemR
      have hx1 : (boxCoord ({a, b} : Finset (Fin n)) hcard x).val = 1 := by rw [hmemR.1]; rfl
      have haxb := (boxCoord_fin_card2_eq1 _ hcard a b hab rfl x).mp hx1
      have hxb : x < b := lt_of_le_of_ne haxb.2 (fun h => hxnot (by rw [h]; simp))
      have himg : ({a, b} : Finset (Fin n)).image π = {π a, π b} := by ext z; simp
      have hcard_img : (({a, b} : Finset (Fin n)).image π).card = 2 := by
        rw [Finset.card_image_of_injective _ π.injective, hcard]
      have hy2 : (boxCoord (({a, b} : Finset (Fin n)).image π) hcard_img (π x)).val = 2 := by rw [hmemR.2]; rfl
      have hgt := (boxCoord_fin_card2 _ hcard_img (π a) (π b) hpi himg (π x)).mp hy2
      exact absurd (lt_trans (hmid x haxb.1 hxb) hgt) (lt_irrefl _)

theorem mem_S2_occs_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    S ∈ meshOccs 2 pat21 {(1, 2)} n π ↔
      ∃ a b : Fin n, a < b ∧ π b < π a ∧ (∀ x : Fin n, a < x → x < b → π x < π a) ∧ S = {a, b} := by
  dsimp [meshOccs]
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨_, hcard, hord, hbox⟩
    let a := S.orderEmbOfFin hcard 0
    let b := S.orderEmbOfFin hcard 1
    have hab : a < b := (S.orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 2) < 1)
    have hS : S = {a, b} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.orderEmbOfFin_mem S hcard 0
        · exact Finset.orderEmbOfFin_mem S hcard 1
      · rw [hcard, Finset.card_pair (ne_of_lt hab)]
    have hpi : π b < π a := (hord 1 0).mpr (by decide : pat21 1 < pat21 0)
    have himg : S.image π = {π b, π a} := by rw [hS]; ext z; simp; tauto
    have hcard_img : (S.image π).card = 2 := by rw [Finset.card_image_of_injective S π.injective, hcard]
    refine ⟨a, b, hab, hpi, fun x hax hxb => ?_, hS⟩
    have hxnot : x ∉ S := by
      rw [hS, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact absurd hax (lt_irrefl _)
      · exact absurd hxb (lt_irrefl _)
    have hx1 : boxCoord S hcard x = 1 :=
      Fin.ext ((boxCoord_fin_card2_eq1 S hcard a b hab hS x).mpr ⟨hax, le_of_lt hxb⟩)
    by_contra hge
    have hgt : π a < π x := lt_of_le_of_ne (not_lt.mp hge) (fun h => ne_of_lt hax (π.injective h))
    have hy2 : boxCoord (S.image π) hcard_img (π x) = 2 :=
      Fin.ext ((boxCoord_fin_card2 (S.image π) hcard_img (π b) (π a) hpi himg (π x)).mpr hgt)
    apply hbox x hxnot
    rw [hx1, hy2]; simp
  · rintro ⟨a, b, hab, hpi, hmid, rfl⟩
    have hcard : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair (ne_of_lt hab)
    have hemb0 : ({a, b} : Finset (Fin n)).orderEmbOfFin hcard 0 = a := by
      have h0 := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin n)) hcard 0
      have h1 := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin n)) hcard 1
      have h01 := (({a, b} : Finset (Fin n)).orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 2) < 1)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · rw [h0, h1] at h01; exact absurd h01 (lt_irrefl _)
      · exact h0
      · rw [h0, h1] at h01; exact absurd (lt_trans hab h01) (lt_irrefl _)
      · rw [h0, h1] at h01; exact absurd h01 (lt_irrefl _)
    have hemb1 : ({a, b} : Finset (Fin n)).orderEmbOfFin hcard 1 = b := by
      have h1 := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin n)) hcard 1
      have h01 := (({a, b} : Finset (Fin n)).orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 2) < 1)
      rw [hemb0] at h01
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h1 | h1
      · rw [h1] at h01; exact absurd h01 (lt_irrefl _)
      · exact h1
    refine ⟨⟨Finset.subset_univ _, hcard⟩, hcard, ?_, ?_⟩
    · intro p q
      fin_cases p <;> fin_cases q
      · simp [hemb0, pat21]
      · simp only [Fin.zero_eta, Fin.mk_one, hemb0, hemb1, pat21, Equiv.swap_apply_left,
          Equiv.swap_apply_right]
        exact ⟨fun h => absurd (lt_trans h hpi) (lt_irrefl _), fun h => absurd h (by decide)⟩
      · simp [hemb0, hemb1, pat21, hpi]
      · simp [hemb1, pat21]
    · intro x hxnot hmemR
      simp only [Finset.mem_singleton, Prod.mk.injEq] at hmemR
      have hx1 : (boxCoord ({a, b} : Finset (Fin n)) hcard x).val = 1 := by rw [hmemR.1]; rfl
      have haxb := (boxCoord_fin_card2_eq1 _ hcard a b hab rfl x).mp hx1
      have hxb : x < b := lt_of_le_of_ne haxb.2 (fun h => hxnot (by rw [h]; simp))
      have himg : ({a, b} : Finset (Fin n)).image π = {π b, π a} := by ext z; simp; tauto
      have hcard_img : (({a, b} : Finset (Fin n)).image π).card = 2 := by
        rw [Finset.card_image_of_injective _ π.injective, hcard]
      have hy2 : (boxCoord (({a, b} : Finset (Fin n)).image π) hcard_img (π x)).val = 2 := by rw [hmemR.2]; rfl
      have hgt := (boxCoord_fin_card2 _ hcard_img (π b) (π a) hpi himg (π x)).mp hy2
      exact absurd (lt_trans (hmid x haxb.1 hxb) hgt) (lt_irrefl _)

theorem mem_T1_occs_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    S ∈ meshOccs 3 pat132 {(1, 3), (2, 3)} n π ↔
      ∃ a b c : Fin n, a < b ∧ b < c ∧ π a < π c ∧ π c < π b ∧
        (∀ x : Fin n, a < x → x < c → π x ≤ π b) ∧ S = {a, b, c} := by
  dsimp [meshOccs]
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨_, hcard, hord, hbox⟩
    let a := S.orderEmbOfFin hcard 0
    let b := S.orderEmbOfFin hcard 1
    let c := S.orderEmbOfFin hcard 2
    have hab : a < b := (S.orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 3) < 1)
    have hbc : b < c := (S.orderEmbOfFin hcard).strictMono (by decide : (1 : Fin 3) < 2)
    have hac : a < c := lt_trans hab hbc
    have hS : S = {a, b, c} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.orderEmbOfFin_mem S hcard 0
        · exact Finset.orderEmbOfFin_mem S hcard 1
        · exact Finset.orderEmbOfFin_mem S hcard 2
      · rw [hcard, Finset.card_insert_of_notMem, Finset.card_pair (ne_of_lt hbc)]
        simp [ne_of_lt hab, ne_of_lt hac]
    have hpi1 : π a < π c := (hord 0 2).mpr (by decide : pat132 0 < pat132 2)
    have hpi2 : π c < π b := (hord 2 1).mpr (by decide : pat132 2 < pat132 1)
    have himg : S.image π = {π a, π c, π b} := by rw [hS]; ext z; simp; tauto
    have hcard_img : (S.image π).card = 3 := by rw [Finset.card_image_of_injective S π.injective, hcard]
    refine ⟨a, b, c, hab, hbc, hpi1, hpi2, fun x hax hxc => ?_, hS⟩
    by_cases hxb : x = b
    · rw [hxb]
    · have hxnot : x ∉ S := by
        rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl | rfl)
        · exact absurd hax (lt_irrefl _)
        · exact hxb rfl
        · exact absurd hxc (lt_irrefl _)
      have hx12 := (boxCoord_fin_card3 S hcard a b c hab hbc hS x).2.2.mpr ⟨hax, le_of_lt hxc⟩
      by_contra hgt
      have hgt' : π b < π x := not_le.mp hgt
      have hy3 : boxCoord (S.image π) hcard_img (π x) = 3 :=
        Fin.ext ((boxCoord_fin_card3 (S.image π) hcard_img (π a) (π c) (π b) hpi1 hpi2 himg (π x)).2.1.mpr hgt')
      apply hbox x hxnot
      rcases hx12 with h1 | h2
      · have hx1 : boxCoord S hcard x = 1 := Fin.ext h1
        rw [hx1, hy3]; decide
      · have hx2 : boxCoord S hcard x = 2 := Fin.ext h2
        rw [hx2, hy3]; decide
  · rintro ⟨a, b, c, hab, hbc, hpi1, hpi2, hmid, rfl⟩
    have hac : a < c := lt_trans hab hbc
    have hcard : ({a, b, c} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (ne_of_lt hbc)]
      simp [ne_of_lt hab, ne_of_lt hac]
    have hemb : ({a, b, c} : Finset (Fin n)).orderEmbOfFin hcard 0 = a ∧
        ({a, b, c} : Finset (Fin n)).orderEmbOfFin hcard 1 = b ∧
        ({a, b, c} : Finset (Fin n)).orderEmbOfFin hcard 2 = c := by
      have h0 := Finset.orderEmbOfFin_mem ({a, b, c} : Finset (Fin n)) hcard 0
      have h1 := Finset.orderEmbOfFin_mem ({a, b, c} : Finset (Fin n)) hcard 1
      have h2 := Finset.orderEmbOfFin_mem ({a, b, c} : Finset (Fin n)) hcard 2
      have h01 := (({a, b, c} : Finset (Fin n)).orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 3) < 1)
      have h12 := (({a, b, c} : Finset (Fin n)).orderEmbOfFin hcard).strictMono (by decide : (1 : Fin 3) < 2)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2
      rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
        (try exact ⟨h0, h1, h2⟩) <;>
        (rw [h0, h1] at h01; try rw [h1, h2] at h12; omega)
    have hpi3 : π a < π b := lt_trans hpi1 hpi2
    have hp0 : pat132 0 = 0 := by decide
    have hp1 : pat132 1 = 2 := by decide
    have hp2 : pat132 2 = 1 := by decide
    refine ⟨⟨Finset.subset_univ _, hcard⟩, hcard, ?_, ?_⟩
    · intro p q
      have h10 : ¬ π c < π a := not_lt.mpr (le_of_lt hpi1)
      have h20 : ¬ π b < π c := not_lt.mpr (le_of_lt hpi2)
      have h30 : ¬ π b < π a := not_lt.mpr (le_of_lt hpi3)
      fin_cases p <;> fin_cases q <;>
        simp [hemb.1, hemb.2.1, hemb.2.2, hp0, hp1, hp2, hpi1, hpi2, hpi3, h10, h20, h30]
    · intro x hxnot hmemR
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmemR
      have hx12 : (boxCoord ({a, b, c} : Finset (Fin n)) hcard x).val = 1 ∨
          (boxCoord ({a, b, c} : Finset (Fin n)) hcard x).val = 2 := by
        rcases hmemR with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
      have hy3 : (boxCoord (({a, b, c} : Finset (Fin n)).image π)
          (by rw [Finset.card_image_of_injective _ π.injective, hcard]) (π x)).val = 3 := by
        rcases hmemR with ⟨_, h⟩ | ⟨_, h⟩ <;> exact congrArg Fin.val h
      have hxac := (boxCoord_fin_card3 _ hcard a b c hab hbc rfl x).2.2.mp hx12
      have hxc : x < c := lt_of_le_of_ne hxac.2 (fun h => hxnot (by rw [h]; simp))
      have himg : ({a, b, c} : Finset (Fin n)).image π = {π a, π c, π b} := by ext z; simp; tauto
      have hgt := (boxCoord_fin_card3 _ (by rw [Finset.card_image_of_injective _ π.injective, hcard])
        (π a) (π c) (π b) hpi1 hpi2 himg (π x)).2.1.mp hy3
      exact absurd (lt_of_le_of_lt (hmid x hxac.1 hxc) hgt) (lt_irrefl _)

theorem mem_T2_occs_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    S ∈ meshOccs 3 pat231 {(1, 3), (2, 3)} n π ↔
      ∃ a b c : Fin n, a < b ∧ b < c ∧ π c < π a ∧ π a < π b ∧
        (∀ x : Fin n, a < x → x < c → π x ≤ π b) ∧ S = {a, b, c} := by
  dsimp [meshOccs]
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨_, hcard, hord, hbox⟩
    let a := S.orderEmbOfFin hcard 0
    let b := S.orderEmbOfFin hcard 1
    let c := S.orderEmbOfFin hcard 2
    have hab : a < b := (S.orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 3) < 1)
    have hbc : b < c := (S.orderEmbOfFin hcard).strictMono (by decide : (1 : Fin 3) < 2)
    have hac : a < c := lt_trans hab hbc
    have hS : S = {a, b, c} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.orderEmbOfFin_mem S hcard 0
        · exact Finset.orderEmbOfFin_mem S hcard 1
        · exact Finset.orderEmbOfFin_mem S hcard 2
      · rw [hcard, Finset.card_insert_of_notMem, Finset.card_pair (ne_of_lt hbc)]
        simp [ne_of_lt hab, ne_of_lt hac]
    have hpi1 : π c < π a := (hord 2 0).mpr (by decide : pat231 2 < pat231 0)
    have hpi2 : π a < π b := (hord 0 1).mpr (by decide : pat231 0 < pat231 1)
    have himg : S.image π = {π c, π a, π b} := by rw [hS]; ext z; simp; tauto
    have hcard_img : (S.image π).card = 3 := by rw [Finset.card_image_of_injective S π.injective, hcard]
    refine ⟨a, b, c, hab, hbc, hpi1, hpi2, fun x hax hxc => ?_, hS⟩
    by_cases hxb : x = b
    · rw [hxb]
    · have hxnot : x ∉ S := by
        rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl | rfl)
        · exact absurd hax (lt_irrefl _)
        · exact hxb rfl
        · exact absurd hxc (lt_irrefl _)
      have hx12 := (boxCoord_fin_card3 S hcard a b c hab hbc hS x).2.2.mpr ⟨hax, le_of_lt hxc⟩
      by_contra hgt
      have hgt' : π b < π x := not_le.mp hgt
      have hy3 : boxCoord (S.image π) hcard_img (π x) = 3 :=
        Fin.ext ((boxCoord_fin_card3 (S.image π) hcard_img (π c) (π a) (π b) hpi1 hpi2 himg (π x)).2.1.mpr hgt')
      apply hbox x hxnot
      rcases hx12 with h1 | h2
      · have hx1 : boxCoord S hcard x = 1 := Fin.ext h1
        rw [hx1, hy3]; decide
      · have hx2 : boxCoord S hcard x = 2 := Fin.ext h2
        rw [hx2, hy3]; decide
  · rintro ⟨a, b, c, hab, hbc, hpi1, hpi2, hmid, rfl⟩
    have hac : a < c := lt_trans hab hbc
    have hcard : ({a, b, c} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (ne_of_lt hbc)]
      simp [ne_of_lt hab, ne_of_lt hac]
    have hemb : ({a, b, c} : Finset (Fin n)).orderEmbOfFin hcard 0 = a ∧
        ({a, b, c} : Finset (Fin n)).orderEmbOfFin hcard 1 = b ∧
        ({a, b, c} : Finset (Fin n)).orderEmbOfFin hcard 2 = c := by
      have h0 := Finset.orderEmbOfFin_mem ({a, b, c} : Finset (Fin n)) hcard 0
      have h1 := Finset.orderEmbOfFin_mem ({a, b, c} : Finset (Fin n)) hcard 1
      have h2 := Finset.orderEmbOfFin_mem ({a, b, c} : Finset (Fin n)) hcard 2
      have h01 := (({a, b, c} : Finset (Fin n)).orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 3) < 1)
      have h12 := (({a, b, c} : Finset (Fin n)).orderEmbOfFin hcard).strictMono (by decide : (1 : Fin 3) < 2)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2
      rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
        (try exact ⟨h0, h1, h2⟩) <;>
        (rw [h0, h1] at h01; try rw [h1, h2] at h12; omega)
    have hpi3 : π c < π b := lt_trans hpi1 hpi2
    have hp0 : pat231 0 = 1 := by decide
    have hp1 : pat231 1 = 2 := by decide
    have hp2 : pat231 2 = 0 := by decide
    refine ⟨⟨Finset.subset_univ _, hcard⟩, hcard, ?_, ?_⟩
    · intro p q
      have h10 : ¬ π a < π c := not_lt.mpr (le_of_lt hpi1)
      have h20 : ¬ π b < π a := not_lt.mpr (le_of_lt hpi2)
      have h30 : ¬ π b < π c := not_lt.mpr (le_of_lt hpi3)
      fin_cases p <;> fin_cases q <;>
        simp [hemb.1, hemb.2.1, hemb.2.2, hp0, hp1, hp2, hpi1, hpi2, hpi3, h10, h20, h30]
    · intro x hxnot hmemR
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmemR
      have hx12 : (boxCoord ({a, b, c} : Finset (Fin n)) hcard x).val = 1 ∨
          (boxCoord ({a, b, c} : Finset (Fin n)) hcard x).val = 2 := by
        rcases hmemR with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
      have hy3 : (boxCoord (({a, b, c} : Finset (Fin n)).image π)
          (by rw [Finset.card_image_of_injective _ π.injective, hcard]) (π x)).val = 3 := by
        rcases hmemR with ⟨_, h⟩ | ⟨_, h⟩ <;> exact congrArg Fin.val h
      have hxac := (boxCoord_fin_card3 _ hcard a b c hab hbc rfl x).2.2.mp hx12
      have hxc : x < c := lt_of_le_of_ne hxac.2 (fun h => hxnot (by rw [h]; simp))
      have himg : ({a, b, c} : Finset (Fin n)).image π = {π c, π a, π b} := by ext z; simp; tauto
      have hgt := (boxCoord_fin_card3 _ (by rw [Finset.card_image_of_injective _ π.injective, hcard])
        (π c) (π a) (π b) hpi1 hpi2 himg (π x)).2.1.mp hy3
      exact absurd (lt_of_le_of_lt (hmid x hxac.1 hxc) hgt) (lt_irrefl _)

/-- Counting pairs (u, v) ∈ A × Aᶜ with u < v (alphaA) and v < u (gammaA). -/
def alphaA {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  ((A ×ˢ Aᶜ).filter fun p => p.1 < p.2).card

def gammaA {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  ((A ×ˢ Aᶜ).filter fun p => p.2 < p.1).card

/-- Decomposition of S_1, S_2, T_1, T_2 under unsplitMax k A hA πL πR. -/
theorem stats_unsplitMax {n : ℕ} (k : Fin (n + 1)) (A : Finset (Fin n)) (hA : A.card = k.val)
    (πL : Equiv.Perm (Fin k.val)) (πR : Equiv.Perm (Fin (n - k.val))) :
    let π := unsplitMax k A hA πL πR
    S1 π = S1 πL + S1 πR + k.val ∧
    S2 π = S2 πL + S2 πR + (n - k.val) ∧
    T1 π = T1 πL + T1 πR + alphaA A ∧
    T2 π = T2 πL + T2 πR + gammaA A := by
  dsimp only
  let π := unsplitMax k A hA πL πR
  have hB : Aᶜ.card = n - k.val := by rw [Finset.card_compl, Fintype.card_fin, hA]
  let embL : Fin k.val ↪ Fin (n + 1) := ⟨fun i => ⟨i.val, lt_trans i.isLt k.isLt⟩,
    fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let embR : Fin (n - k.val) ↪ Fin (n + 1) := ⟨fun i => ⟨k.val + 1 + i.val, by have := i.isLt; omega⟩,
    fun i j h => Fin.ext (by have hv := congrArg Fin.val h; change k.val + 1 + i.val = k.val + 1 + j.val at hv; omega)⟩
  have hembR_val : ∀ i : Fin (n - k.val), (embR i).val = k.val + 1 + i.val := fun _ => rfl
  have hembR_gt : ∀ i : Fin (n - k.val), k < embR i := fun i => Fin.lt_def.mpr (by rw [hembR_val]; omega)
  have hembR_lt : ∀ i j : Fin (n - k.val), embR i < embR j ↔ i < j := fun i j => by
    simp only [Fin.lt_def, hembR_val]; omega
  have hπL : ∀ i : Fin k.val, π (embL i) = (A.orderEmbOfFin hA (πL i)).castSucc := fun i => by
    dsimp [π, embL]; rw [unsplitMax_lt k A hA πL πR i.isLt]; rfl
  have hπR : ∀ i : Fin (n - k.val), π (embR i) = (Aᶜ.orderEmbOfFin hB (πR i)).castSucc := fun i => by
    dsimp [π]; rw [unsplitMax_gt k A hA πL πR (hembR_gt i)]
    congr 2; apply congrArg πR; exact Fin.ext (by change k.val + 1 + i.val - k.val - 1 = i.val; omega)
  have hπk : π k = Fin.last n := unsplitMax_eq k A hA πL πR
  have hπL_lt : ∀ i j : Fin k.val, π (embL i) < π (embL j) ↔ πL i < πL j := fun i j => by
    rw [hπL, hπL, Fin.castSucc_lt_castSucc_iff, (A.orderEmbOfFin hA).lt_iff_lt]
  have hπR_lt : ∀ i j : Fin (n - k.val), π (embR i) < π (embR j) ↔ πR i < πR j := fun i j => by
    rw [hπR, hπR, Fin.castSucc_lt_castSucc_iff, (Aᶜ.orderEmbOfFin hB).lt_iff_lt]
  have hπ_lt_last : ∀ i : Fin (n + 1), i ≠ k → π i < Fin.last n := fun i hne => by
    have hne' : π i ≠ Fin.last n := fun h => hne (π.injective (h.trans hπk.symm))
    exact lt_of_le_of_ne (Fin.le_last _) hne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- S1 π = S1 πL + S1 πR + k.val
    let O := meshOccs 2 pat12 {(1, 2)} (n + 1) π
    let OL := O.filter fun S => ∀ x ∈ S, x < k
    let OR := O.filter fun S => ∀ x ∈ S, k < x
    let OM := O.filter fun S => k ∈ S
    have hpart : O = (OL ∪ OR) ∪ OM := by
      ext S
      simp only [Finset.mem_union, OL, OR, OM, Finset.mem_filter]
      constructor
      · intro hS
        rcases (mem_S1_occs_iff π S).mp hS with ⟨a, b, hab, hpi, hmid, rfl⟩
        rcases lt_trichotomy b k with hbk | rfl | hkb
        · left; left; refine ⟨hS, fun x hx => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact lt_trans hab hbk
          · exact hbk
        · right; exact ⟨hS, by simp⟩
        · rcases lt_trichotomy a k with hak | rfl | hka
          · exfalso
            have h1 := hmid k hak hkb
            rw [hπk] at h1
            exact absurd h1 (not_lt.mpr (Fin.le_last _))
          · exfalso
            rw [hπk] at hpi
            exact absurd hpi (not_lt.mpr (Fin.le_last _))
          · left; right; refine ⟨hS, fun x hx => ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hka
            · exact hkb
      · rintro ((⟨hS, _⟩ | ⟨hS, _⟩) | ⟨hS, _⟩) <;> exact hS
    have hdisj1 : Disjoint OL OR := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      rw [Finset.mem_filter] at h1 h2
      rcases (mem_S1_occs_iff π S).mp h1.1 with ⟨a, _, _, _, _, rfl⟩
      exact absurd (lt_trans (h1.2 a (by simp)) (h2.2 a (by simp))) (lt_irrefl _)
    have hdisj2 : Disjoint (OL ∪ OR) OM := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at h1
      rw [Finset.mem_filter] at h2
      rcases h1 with ⟨_, hlt⟩ | ⟨_, hgt⟩
      · exact absurd (hlt k h2.2) (lt_irrefl _)
      · exact absurd (hgt k h2.2) (lt_irrefl _)
    have hOL : OL.card = S1 πL := by
      dsimp [S1, meshCount]; symm
      refine Finset.card_bij (fun (S : Finset (Fin k.val)) _ => S.map embL) ?_ ?_ ?_
      · intro S hS
        rcases (mem_S1_occs_iff πL S).mp hS with ⟨a, b, hab, hpi, hmid, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨(mem_S1_occs_iff π _).mpr ⟨embL a, embL b, hab, (hπL_lt a b).mpr hpi, fun x hax hxb => ?_, by simp⟩,
          fun x hx => ?_⟩
        · have hx_lt : x.val < k.val := lt_trans hxb b.isLt
          have hx_eq : x = embL ⟨x.val, hx_lt⟩ := Fin.ext rfl
          rw [hx_eq, hπL_lt]
          exact hmid ⟨x.val, hx_lt⟩ hax hxb
        · rw [Finset.mem_map] at hx; rcases hx with ⟨i, _, rfl⟩; exact i.isLt
      · intro S₁ _ S₂ _ h; exact Finset.map_injective embL h
      · intro S hS
        rw [Finset.mem_filter] at hS
        rcases (mem_S1_occs_iff π S).mp hS.1 with ⟨a, b, hab, hpi, hmid, rfl⟩
        have ha : a.val < k.val := hS.2 a (by simp)
        have hb : b.val < k.val := hS.2 b (by simp)
        refine ⟨{⟨a.val, ha⟩, ⟨b.val, hb⟩}, (mem_S1_occs_iff πL _).mpr ⟨⟨a.val, ha⟩, ⟨b.val, hb⟩, hab,
          (hπL_lt _ _).mp hpi, fun x hax hxb => (hπL_lt _ _).mp (hmid (embL x) hax hxb), rfl⟩, by simp; ext z; simp [embL]; rfl⟩
    have hOR : OR.card = S1 πR := by
      dsimp [S1, meshCount]; symm
      refine Finset.card_bij (fun (S : Finset (Fin (n - k.val))) _ => S.map embR) ?_ ?_ ?_
      · intro S hS
        rcases (mem_S1_occs_iff πR S).mp hS with ⟨a, b, hab, hpi, hmid, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨(mem_S1_occs_iff π _).mpr ⟨embR a, embR b, (hembR_lt a b).mpr hab,
          (hπR_lt a b).mpr hpi, fun x hax hxb => ?_, by simp⟩, fun x hx => ?_⟩
        · have hx_gt : k.val < x.val := by
            have h1 := Fin.lt_def.mp hax; rw [hembR_val] at h1; omega
          have hx_lt : x.val - k.val - 1 < n - k.val := by
            have := x.isLt; omega
          have hx_eq : x = embR ⟨x.val - k.val - 1, hx_lt⟩ := Fin.ext (by rw [hembR_val]; dsimp only; omega)
          rw [hx_eq, hπR_lt]
          exact hmid ⟨x.val - k.val - 1, hx_lt⟩ ((hembR_lt _ _).mp (hx_eq ▸ hax)) ((hembR_lt _ _).mp (hx_eq ▸ hxb))
        · rw [Finset.mem_map] at hx; rcases hx with ⟨i, _, rfl⟩; exact hembR_gt i
      · intro S₁ _ S₂ _ h; exact Finset.map_injective embR h
      · intro S hS
        rw [Finset.mem_filter] at hS
        rcases (mem_S1_occs_iff π S).mp hS.1 with ⟨a, b, hab, hpi, hmid, rfl⟩
        have ha : k.val < a.val := hS.2 a (by simp)
        have hb : k.val < b.val := hS.2 b (by simp)
        let fa : Fin (n - k.val) := ⟨a.val - k.val - 1, by have := a.isLt; omega⟩
        let fb : Fin (n - k.val) := ⟨b.val - k.val - 1, by have := b.isLt; omega⟩
        have ha_eq : embR fa = a := Fin.ext (by rw [hembR_val]; dsimp [fa]; omega)
        have hb_eq : embR fb = b := Fin.ext (by rw [hembR_val]; dsimp [fb]; omega)
        refine ⟨{fa, fb}, (mem_S1_occs_iff πR _).mpr ⟨fa, fb, (hembR_lt fa fb).mp (by rw [ha_eq, hb_eq]; exact hab),
          (hπR_lt fa fb).mp (by rw [ha_eq, hb_eq]; exact hpi), (fun x hax hxb =>
            (hπR_lt x fb).mp (by
              rw [hb_eq]
              exact hmid (embR x)
                (by rw [← ha_eq]; exact (hembR_lt fa x).mpr hax)
                (by rw [← hb_eq]; exact (hembR_lt x fb).mpr hxb))), rfl⟩,
          by simp [ha_eq, hb_eq]⟩
    have hOM : OM.card = k.val := by
      have hfin : k.val = (Finset.univ : Finset (Fin k.val)).card := by simp
      rw [hfin]; symm
      refine Finset.card_bij (fun i _ => ({embL i, k} : Finset (Fin (n + 1)))) ?_ ?_ ?_
      · intro i _
        rw [Finset.mem_filter]
        refine ⟨(mem_S1_occs_iff π _).mpr ⟨embL i, k, i.isLt, by rw [hπk]; exact hπ_lt_last _ (ne_of_lt i.isLt),
          fun x _ hxk => by rw [hπk]; exact hπ_lt_last x (ne_of_lt hxk), rfl⟩, by simp⟩
      · intro i₁ _ i₂ _ heq
        have h1 : embL i₁ ∈ ({embL i₂, k} : Finset (Fin (n + 1))) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h1 | h1
        · exact embL.injective h1
        · exact absurd h1 (ne_of_lt i₁.isLt)
      · intro S hS
        rw [Finset.mem_filter] at hS
        rcases (mem_S1_occs_iff π S).mp hS.1 with ⟨a, b, hab, hpi, _, rfl⟩
        have hkb : b = k := by
          have hk := hS.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exfalso; rw [hπk] at hpi; exact absurd hpi (not_lt.mpr (Fin.le_last _))
          · rfl
        subst hkb
        refine ⟨⟨a.val, hab⟩, Finset.mem_univ _, ?_⟩
        ext z; simp [embL]; rfl
    change O.card = S1 πL + S1 πR + k.val
    rw [hpart, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1, hOL, hOR, hOM]
  · -- S2 π = S2 πL + S2 πR + (n - k.val)
    let O := meshOccs 2 pat21 {(1, 2)} (n + 1) π
    let OL := O.filter fun S => ∀ x ∈ S, x < k
    let OR := O.filter fun S => ∀ x ∈ S, k < x
    let OM := O.filter fun S => k ∈ S
    have hpart : O = (OL ∪ OR) ∪ OM := by
      ext S
      simp only [Finset.mem_union, OL, OR, OM, Finset.mem_filter]
      constructor
      · intro hS
        rcases (mem_S2_occs_iff π S).mp hS with ⟨a, b, hab, hpi, hmid, rfl⟩
        rcases lt_trichotomy a k with hak | rfl | hka
        · rcases lt_trichotomy b k with hbk | rfl | hkb
          · left; left; refine ⟨hS, fun x hx => ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          · exfalso; rw [hπk] at hpi; exact absurd hpi (not_lt.mpr (Fin.le_last _))
          · exfalso
            have h1 := hmid k hak hkb
            rw [hπk] at h1; exact absurd h1 (not_lt.mpr (Fin.le_last _))
        · right; exact ⟨hS, by simp⟩
        · left; right; refine ⟨hS, fun x hx => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hka
          · exact lt_trans hka hab
      · rintro ((⟨hS, _⟩ | ⟨hS, _⟩) | ⟨hS, _⟩) <;> exact hS
    have hdisj1 : Disjoint OL OR := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      rw [Finset.mem_filter] at h1 h2
      rcases (mem_S2_occs_iff π S).mp h1.1 with ⟨a, _, _, _, _, rfl⟩
      exact absurd (lt_trans (h1.2 a (by simp)) (h2.2 a (by simp))) (lt_irrefl _)
    have hdisj2 : Disjoint (OL ∪ OR) OM := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at h1
      rw [Finset.mem_filter] at h2
      rcases h1 with ⟨_, hlt⟩ | ⟨_, hgt⟩
      · exact absurd (hlt k h2.2) (lt_irrefl _)
      · exact absurd (hgt k h2.2) (lt_irrefl _)
    have hOL : OL.card = S2 πL := by
      dsimp [S2, meshCount]; symm
      refine Finset.card_bij (fun (S : Finset (Fin k.val)) _ => S.map embL) ?_ ?_ ?_
      · intro S hS
        rcases (mem_S2_occs_iff πL S).mp hS with ⟨a, b, hab, hpi, hmid, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨(mem_S2_occs_iff π _).mpr ⟨embL a, embL b, hab, (hπL_lt b a).mpr hpi, fun x hax hxb => ?_, by simp⟩,
          fun x hx => ?_⟩
        · have hx_lt : x.val < k.val := lt_trans hxb b.isLt
          have hx_eq : x = embL ⟨x.val, hx_lt⟩ := Fin.ext rfl
          rw [hx_eq, hπL_lt]
          exact hmid ⟨x.val, hx_lt⟩ hax hxb
        · rw [Finset.mem_map] at hx; rcases hx with ⟨i, _, rfl⟩; exact i.isLt
      · intro S₁ _ S₂ _ h; exact Finset.map_injective embL h
      · intro S hS
        rw [Finset.mem_filter] at hS
        rcases (mem_S2_occs_iff π S).mp hS.1 with ⟨a, b, hab, hpi, hmid, rfl⟩
        have ha : a.val < k.val := hS.2 a (by simp)
        have hb : b.val < k.val := hS.2 b (by simp)
        refine ⟨{⟨a.val, ha⟩, ⟨b.val, hb⟩}, (mem_S2_occs_iff πL _).mpr ⟨⟨a.val, ha⟩, ⟨b.val, hb⟩, hab,
          (hπL_lt _ _).mp hpi, fun x hax hxb => (hπL_lt _ _).mp (hmid (embL x) hax hxb), rfl⟩, by simp; ext z; simp [embL]; rfl⟩
    have hOR : OR.card = S2 πR := by
      dsimp [S2, meshCount]; symm
      refine Finset.card_bij (fun (S : Finset (Fin (n - k.val))) _ => S.map embR) ?_ ?_ ?_
      · intro S hS
        rcases (mem_S2_occs_iff πR S).mp hS with ⟨a, b, hab, hpi, hmid, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨(mem_S2_occs_iff π _).mpr ⟨embR a, embR b, (hembR_lt a b).mpr hab,
          (hπR_lt b a).mpr hpi, fun x hax hxb => ?_, by simp⟩, fun x hx => ?_⟩
        · have hx_gt : k.val < x.val := by
            have h1 := Fin.lt_def.mp hax; rw [hembR_val] at h1; omega
          have hx_lt : x.val - k.val - 1 < n - k.val := by have := x.isLt; omega
          have hx_eq : x = embR ⟨x.val - k.val - 1, hx_lt⟩ := Fin.ext (by rw [hembR_val]; dsimp only; omega)
          rw [hx_eq, hπR_lt]
          exact hmid ⟨x.val - k.val - 1, hx_lt⟩ ((hembR_lt _ _).mp (hx_eq ▸ hax)) ((hembR_lt _ _).mp (hx_eq ▸ hxb))
        · rw [Finset.mem_map] at hx; rcases hx with ⟨i, _, rfl⟩; exact hembR_gt i
      · intro S₁ _ S₂ _ h; exact Finset.map_injective embR h
      · intro S hS
        rw [Finset.mem_filter] at hS
        rcases (mem_S2_occs_iff π S).mp hS.1 with ⟨a, b, hab, hpi, hmid, rfl⟩
        have ha : k.val < a.val := hS.2 a (by simp)
        have hb : k.val < b.val := hS.2 b (by simp)
        let fa : Fin (n - k.val) := ⟨a.val - k.val - 1, by have := a.isLt; omega⟩
        let fb : Fin (n - k.val) := ⟨b.val - k.val - 1, by have := b.isLt; omega⟩
        have ha_eq : embR fa = a := Fin.ext (by rw [hembR_val]; dsimp [fa]; omega)
        have hb_eq : embR fb = b := Fin.ext (by rw [hembR_val]; dsimp [fb]; omega)
        refine ⟨{fa, fb}, (mem_S2_occs_iff πR _).mpr ⟨fa, fb, (hembR_lt fa fb).mp (by rw [ha_eq, hb_eq]; exact hab),
          (hπR_lt fb fa).mp (by rw [ha_eq, hb_eq]; exact hpi), (fun x hax hxb =>
            (hπR_lt x fa).mp (by
              rw [ha_eq]
              exact hmid (embR x)
                (by rw [← ha_eq]; exact (hembR_lt fa x).mpr hax)
                (by rw [← hb_eq]; exact (hembR_lt x fb).mpr hxb))), rfl⟩,
          by simp [ha_eq, hb_eq]⟩
    have hOM : OM.card = n - k.val := by
      have hfin : n - k.val = (Finset.univ : Finset (Fin (n - k.val))).card := by simp
      rw [hfin]; symm
      refine Finset.card_bij (fun j _ => ({k, embR j} : Finset (Fin (n + 1)))) ?_ ?_ ?_
      · intro j _
        have hkj : k < embR j := hembR_gt j
        rw [Finset.mem_filter]
        refine ⟨(mem_S2_occs_iff π _).mpr ⟨k, embR j, hkj, by rw [hπk]; exact hπ_lt_last _ (ne_of_gt hkj),
          fun x hkx _ => by rw [hπk]; exact hπ_lt_last x (ne_of_gt hkx), rfl⟩, by simp⟩
      · intro j₁ _ j₂ _ heq
        have h1 : embR j₁ ∈ ({k, embR j₂} : Finset (Fin (n + 1))) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h1 | h1
        · exact absurd h1 (ne_of_gt (hembR_gt j₁))
        · exact embR.injective h1
      · intro S hS
        rw [Finset.mem_filter] at hS
        rcases (mem_S2_occs_iff π S).mp hS.1 with ⟨a, b, hab, hpi, _, rfl⟩
        have hka : a = k := by
          have hk := hS.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · rfl
          · exfalso; rw [hπk] at hpi; exact absurd hpi (not_lt.mpr (Fin.le_last _))
        subst a
        let fb : Fin (n - k.val) := ⟨b.val - k.val - 1, by have := b.isLt; change k.val < b.val at hab; omega⟩
        have hb_eq : embR fb = b := Fin.ext (by rw [hembR_val]; dsimp [fb]; change k.val < b.val at hab; omega)
        refine ⟨fb, Finset.mem_univ _, by rw [hb_eq]⟩
    change O.card = S2 πL + S2 πR + (n - k.val)
    rw [hpart, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1, hOL, hOR, hOM]
  · -- T1 π = T1 πL + T1 πR + alphaA A
    let O := meshOccs 3 pat132 {(1, 3), (2, 3)} (n + 1) π
    let OL := O.filter fun S => ∀ x ∈ S, x < k
    let OR := O.filter fun S => ∀ x ∈ S, k < x
    let OM := O.filter fun S => k ∈ S
    have hpart : O = (OL ∪ OR) ∪ OM := by
      ext S
      simp only [Finset.mem_union, OL, OR, OM, Finset.mem_filter]
      constructor
      · intro hS
        rcases (mem_T1_occs_iff π S).mp hS with ⟨a, b, c, hab, hbc, hpi1, hpi2, hmid, rfl⟩
        by_cases hk : k = a ∨ k = b ∨ k = c
        · right; refine ⟨hS, ?_⟩
          rcases hk with rfl | rfl | rfl <;> simp
        · push_neg at hk
          rcases lt_trichotomy c k with hck | rfl | hkc
          · left; left; refine ⟨hS, fun x hx => ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact lt_trans (lt_trans hab hbc) hck
            · exact lt_trans hbc hck
            · exact hck
          · exact absurd rfl hk.2.2
          · rcases lt_trichotomy a k with hak | rfl | hka
            · exfalso
              have h1 := hmid k hak hkc
              rw [hπk] at h1
              exact absurd (hπ_lt_last b hk.2.1.symm) (not_lt.mpr h1)
            · exact absurd rfl hk.1
            · left; right; refine ⟨hS, fun x hx => ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact hka
              · exact lt_trans hka hab
              · exact hkc
      · rintro ((⟨hS, _⟩ | ⟨hS, _⟩) | ⟨hS, _⟩) <;> exact hS
    have hdisj1 : Disjoint OL OR := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      rw [Finset.mem_filter] at h1 h2
      rcases (mem_T1_occs_iff π S).mp h1.1 with ⟨a, _, _, _, _, _, _, _, rfl⟩
      exact absurd (lt_trans (h1.2 a (by simp)) (h2.2 a (by simp))) (lt_irrefl _)
    have hdisj2 : Disjoint (OL ∪ OR) OM := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at h1
      rw [Finset.mem_filter] at h2
      rcases h1 with ⟨_, hlt⟩ | ⟨_, hgt⟩
      · exact absurd (hlt k h2.2) (lt_irrefl _)
      · exact absurd (hgt k h2.2) (lt_irrefl _)
    have hOL : OL.card = T1 πL := by
      dsimp [T1, meshCount]; symm
      refine Finset.card_bij (fun (S : Finset (Fin k.val)) _ => S.map embL) ?_ ?_ ?_
      · intro S hS
        rcases (mem_T1_occs_iff πL S).mp hS with ⟨a, b, c, hab, hbc, h1, h2, hmid, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨(mem_T1_occs_iff π _).mpr ⟨embL a, embL b, embL c, hab, hbc, (hπL_lt a c).mpr h1,
          (hπL_lt c b).mpr h2, fun x hax hxc => ?_, by simp⟩, fun x hx => ?_⟩
        · have hx_lt : x.val < k.val := lt_trans hxc c.isLt
          have hx_eq : x = embL ⟨x.val, hx_lt⟩ := Fin.ext rfl
          rw [hx_eq]
          have hle := hmid ⟨x.val, hx_lt⟩ hax hxc
          rcases eq_or_lt_of_le hle with heq | hlt
          · rw [hπL, hπL, heq]
          · exact le_of_lt ((hπL_lt _ _).mpr hlt)
        · rw [Finset.mem_map] at hx; rcases hx with ⟨i, _, rfl⟩; exact i.isLt
      · intro S₁ _ S₂ _ h; exact Finset.map_injective embL h
      · intro S hS
        rw [Finset.mem_filter] at hS
        rcases (mem_T1_occs_iff π S).mp hS.1 with ⟨a, b, c, hab, hbc, h1, h2, hmid, rfl⟩
        have ha : a.val < k.val := hS.2 a (by simp)
        have hb : b.val < k.val := hS.2 b (by simp)
        have hc : c.val < k.val := hS.2 c (by simp)
        refine ⟨{⟨a.val, ha⟩, ⟨b.val, hb⟩, ⟨c.val, hc⟩}, (mem_T1_occs_iff πL _).mpr ⟨⟨a.val, ha⟩, ⟨b.val, hb⟩,
          ⟨c.val, hc⟩, hab, hbc, (hπL_lt _ _).mp h1, (hπL_lt _ _).mp h2, fun x hax hxc => ?_, rfl⟩,
          by simp; ext z; simp [embL]; rfl⟩
        have hle := hmid (embL x) hax hxc
        rcases eq_or_lt_of_le hle with heq | hlt
        · have hxb : embL x = b := π.injective heq
          have hval : x.val = b.val := congrArg Fin.val hxb
          have : x = ⟨b.val, hb⟩ := Fin.ext hval
          rw [this]
        · exact le_of_lt ((hπL_lt _ _).mp hlt)
    have hOR : OR.card = T1 πR := by
      dsimp [T1, meshCount]; symm
      refine Finset.card_bij (fun (S : Finset (Fin (n - k.val))) _ => S.map embR) ?_ ?_ ?_
      · intro S hS
        rcases (mem_T1_occs_iff πR S).mp hS with ⟨a, b, c, hab, hbc, h1, h2, hmid, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨(mem_T1_occs_iff π _).mpr ⟨embR a, embR b, embR c,
          (hembR_lt a b).mpr hab, (hembR_lt b c).mpr hbc,
          (hπR_lt a c).mpr h1, (hπR_lt c b).mpr h2, fun x hax hxc => ?_, by simp⟩, fun x hx => ?_⟩
        · have hx_gt : k.val < x.val := by
            have h1 := Fin.lt_def.mp hax; rw [hembR_val] at h1; omega
          have hx_lt : x.val - k.val - 1 < n - k.val := by have := x.isLt; omega
          have hx_eq : x = embR ⟨x.val - k.val - 1, hx_lt⟩ := Fin.ext (by rw [hembR_val]; dsimp only; omega)
          rw [hx_eq]
          have hle := hmid ⟨x.val - k.val - 1, hx_lt⟩
            ((hembR_lt _ _).mp (hx_eq ▸ hax)) ((hembR_lt _ _).mp (hx_eq ▸ hxc))
          rcases eq_or_lt_of_le hle with heq | hlt
          · rw [hπR, hπR, heq]
          · exact le_of_lt ((hπR_lt _ _).mpr hlt)
        · rw [Finset.mem_map] at hx; rcases hx with ⟨i, _, rfl⟩; exact hembR_gt i
      · intro S₁ _ S₂ _ h; exact Finset.map_injective embR h
      · intro S hS
        rw [Finset.mem_filter] at hS
        rcases (mem_T1_occs_iff π S).mp hS.1 with ⟨a, b, c, hab, hbc, h1, h2, hmid, rfl⟩
        have ha : k.val < a.val := hS.2 a (by simp)
        have hb : k.val < b.val := hS.2 b (by simp)
        have hc : k.val < c.val := hS.2 c (by simp)
        let fa : Fin (n - k.val) := ⟨a.val - k.val - 1, by have := a.isLt; omega⟩
        let fb : Fin (n - k.val) := ⟨b.val - k.val - 1, by have := b.isLt; omega⟩
        let fc : Fin (n - k.val) := ⟨c.val - k.val - 1, by have := c.isLt; omega⟩
        have ha_eq : embR fa = a := Fin.ext (by rw [hembR_val]; dsimp [fa]; omega)
        have hb_eq : embR fb = b := Fin.ext (by rw [hembR_val]; dsimp [fb]; omega)
        have hc_eq : embR fc = c := Fin.ext (by rw [hembR_val]; dsimp [fc]; omega)
        refine ⟨{fa, fb, fc}, (mem_T1_occs_iff πR _).mpr ⟨fa, fb, fc,
          (hembR_lt fa fb).mp (by rw [ha_eq, hb_eq]; exact hab),
          (hembR_lt fb fc).mp (by rw [hb_eq, hc_eq]; exact hbc),
          (hπR_lt fa fc).mp (by rw [ha_eq, hc_eq]; exact h1),
          (hπR_lt fc fb).mp (by rw [hc_eq, hb_eq]; exact h2), fun x hax hxc => ?_, rfl⟩,
          by simp [ha_eq, hb_eq, hc_eq]⟩
        have hle := hmid (embR x)
          (by rw [← ha_eq]; exact (hembR_lt fa x).mpr hax)
          (by rw [← hc_eq]; exact (hembR_lt x fc).mpr hxc)
        rw [← hb_eq] at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [embR.injective (π.injective heq)]
        · exact le_of_lt ((hπR_lt x fb).mp hlt)
    have hOM : OM.card = alphaA A := by
      dsimp [alphaA]
      symm
      refine Finset.card_bij
        (fun uv _ => ({π.symm uv.1.castSucc, k, π.symm uv.2.castSucc} : Finset (Fin (n + 1)))) ?_ ?_ ?_
      · intro ⟨u, v⟩ huv
        rw [Finset.mem_filter, Finset.mem_product] at huv
        have hu_pos : π.symm u.castSucc < k := by
          let rL := (A.orderIsoOfFin hA).symm ⟨u, huv.1.1⟩
          have hr : A.orderEmbOfFin hA rL = u := congrArg Subtype.val ((A.orderIsoOfFin hA).apply_symm_apply _)
          have h1 : π (embL (πL.symm rL)) = u.castSucc := by rw [hπL, Equiv.apply_symm_apply, hr]
          have h2 : π.symm u.castSucc = embL (πL.symm rL) := π.symm_apply_eq.mpr h1.symm
          rw [h2]; exact (πL.symm rL).isLt
        have hv_pos : k < π.symm v.castSucc := by
          let rR := (Aᶜ.orderIsoOfFin hB).symm ⟨v, huv.1.2⟩
          have hr : Aᶜ.orderEmbOfFin hB rR = v := congrArg Subtype.val ((Aᶜ.orderIsoOfFin hB).apply_symm_apply _)
          have h1 : π (embR (πR.symm rR)) = v.castSucc := by rw [hπR, Equiv.apply_symm_apply, hr]
          have h2 : π.symm v.castSucc = embR (πR.symm rR) := π.symm_apply_eq.mpr h1.symm
          rw [h2]; exact hembR_gt _
        rw [Finset.mem_filter]
        refine ⟨(mem_T1_occs_iff π _).mpr ⟨π.symm u.castSucc, k, π.symm v.castSucc, hu_pos, hv_pos,
          by simp [Fin.castSucc_lt_castSucc_iff, huv.2],
          by simp [hπk, Fin.castSucc_lt_last],
          fun x _ _ => by rw [hπk]; exact Fin.le_last _, rfl⟩, by simp⟩
      · intro ⟨u₁, v₁⟩ huv₁ ⟨u₂, v₂⟩ huv₂ heq
        rw [Finset.mem_filter, Finset.mem_product] at huv₁ huv₂
        have hu_lt : ∀ u ∈ A, π.symm u.castSucc < k := fun u hu => by
          let rL := (A.orderIsoOfFin hA).symm ⟨u, hu⟩
          have hr : A.orderEmbOfFin hA rL = u := congrArg Subtype.val ((A.orderIsoOfFin hA).apply_symm_apply _)
          have h1 : π (embL (πL.symm rL)) = u.castSucc := by rw [hπL, Equiv.apply_symm_apply, hr]
          rw [π.symm_apply_eq.mpr h1.symm]; exact (πL.symm rL).isLt
        have hv_gt : ∀ v ∈ Aᶜ, k < π.symm v.castSucc := fun v hv => by
          let rR := (Aᶜ.orderIsoOfFin hB).symm ⟨v, hv⟩
          have hr : Aᶜ.orderEmbOfFin hB rR = v := congrArg Subtype.val ((Aᶜ.orderIsoOfFin hB).apply_symm_apply _)
          have h1 : π (embR (πR.symm rR)) = v.castSucc := by rw [hπR, Equiv.apply_symm_apply, hr]
          rw [π.symm_apply_eq.mpr h1.symm]; exact hembR_gt _
        have h1 : π.symm u₁.castSucc ∈ ({π.symm u₂.castSucc, k, π.symm v₂.castSucc} : Finset (Fin (n + 1))) := by
          rw [← heq]; simp
        have h2 : π.symm v₁.castSucc ∈ ({π.symm u₂.castSucc, k, π.symm v₂.castSucc} : Finset (Fin (n + 1))) := by
          rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        have hu1 := hu_lt u₁ huv₁.1.1; have hu2 := hu_lt u₂ huv₂.1.1
        have hv1 := hv_gt v₁ huv₁.1.2; have hv2 := hv_gt v₂ huv₂.1.2
        have hueq : u₁ = u₂ := by
          rcases h1 with h | h | h
          · exact Fin.castSucc_injective n (π.symm.injective h)
          · exact absurd h (ne_of_lt hu1)
          · exact absurd (lt_trans hu1 (h ▸ hv2)) (lt_irrefl _)
        have hveq : v₁ = v₂ := by
          rcases h2 with h | h | h
          · exact absurd (lt_trans (h ▸ hu2) hv1) (lt_irrefl _)
          · exact absurd h (ne_of_gt hv1)
          · exact Fin.castSucc_injective n (π.symm.injective h)
        exact Prod.ext hueq hveq
      · intro S hS
        rw [Finset.mem_filter] at hS
        rcases (mem_T1_occs_iff π S).mp hS.1 with ⟨a, b, c, hab, hbc, h1, h2, _, rfl⟩
        have hkb : b = k := by
          have hk := hS.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl | rfl
          · exfalso; rw [hπk] at h1; exact absurd h1 (not_lt.mpr (Fin.le_last _))
          · rfl
          · exfalso; rw [hπk] at h2; exact absurd h2 (not_lt.mpr (Fin.le_last _))
        subst b
        let u : Fin n := A.orderEmbOfFin hA (πL ⟨a.val, hab⟩)
        let v : Fin n := Aᶜ.orderEmbOfFin hB (πR ⟨c.val - k.val - 1, by have := c.isLt; change k.val < c.val at hbc; omega⟩)
        have ha_val : π a = u.castSucc := unsplitMax_lt k A hA πL πR hab
        have hc_val : π c = v.castSucc := unsplitMax_gt k A hA πL πR hbc
        have huv_lt : u < v := by
          rw [ha_val, hc_val, Fin.castSucc_lt_castSucc_iff] at h1; exact h1
        refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.orderEmbOfFin_mem A hA _,
          Finset.orderEmbOfFin_mem Aᶜ hB _⟩, huv_lt⟩, ?_⟩
        simp only [← ha_val, ← hc_val, Equiv.symm_apply_apply]
    change O.card = T1 πL + T1 πR + alphaA A
    rw [hpart, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1, hOL, hOR, hOM]
  · -- T2 π = T2 πL + T2 πR + gammaA A
    let O := meshOccs 3 pat231 {(1, 3), (2, 3)} (n + 1) π
    let OL := O.filter fun S => ∀ x ∈ S, x < k
    let OR := O.filter fun S => ∀ x ∈ S, k < x
    let OM := O.filter fun S => k ∈ S
    have hpart : O = (OL ∪ OR) ∪ OM := by
      ext S
      simp only [Finset.mem_union, OL, OR, OM, Finset.mem_filter]
      constructor
      · intro hS
        rcases (mem_T2_occs_iff π S).mp hS with ⟨a, b, c, hab, hbc, hpi1, hpi2, hmid, rfl⟩
        by_cases hk : k = a ∨ k = b ∨ k = c
        · right; refine ⟨hS, ?_⟩
          rcases hk with rfl | rfl | rfl <;> simp
        · push_neg at hk
          rcases lt_trichotomy c k with hck | rfl | hkc
          · left; left; refine ⟨hS, fun x hx => ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact lt_trans (lt_trans hab hbc) hck
            · exact lt_trans hbc hck
            · exact hck
          · exact absurd rfl hk.2.2
          · rcases lt_trichotomy a k with hak | rfl | hka
            · exfalso
              have h1 := hmid k hak hkc
              rw [hπk] at h1
              exact absurd (hπ_lt_last b hk.2.1.symm) (not_lt.mpr h1)
            · exact absurd rfl hk.1
            · left; right; refine ⟨hS, fun x hx => ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact hka
              · exact lt_trans hka hab
              · exact hkc
      · rintro ((⟨hS, _⟩ | ⟨hS, _⟩) | ⟨hS, _⟩) <;> exact hS
    have hdisj1 : Disjoint OL OR := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      rw [Finset.mem_filter] at h1 h2
      rcases (mem_T2_occs_iff π S).mp h1.1 with ⟨a, _, _, _, _, _, _, _, rfl⟩
      exact absurd (lt_trans (h1.2 a (by simp)) (h2.2 a (by simp))) (lt_irrefl _)
    have hdisj2 : Disjoint (OL ∪ OR) OM := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at h1
      rw [Finset.mem_filter] at h2
      rcases h1 with ⟨_, hlt⟩ | ⟨_, hgt⟩
      · exact absurd (hlt k h2.2) (lt_irrefl _)
      · exact absurd (hgt k h2.2) (lt_irrefl _)
    have hOL : OL.card = T2 πL := by
      dsimp [T2, meshCount]; symm
      refine Finset.card_bij (fun (S : Finset (Fin k.val)) _ => S.map embL) ?_ ?_ ?_
      · intro S hS
        rcases (mem_T2_occs_iff πL S).mp hS with ⟨a, b, c, hab, hbc, h1, h2, hmid, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨(mem_T2_occs_iff π _).mpr ⟨embL a, embL b, embL c, hab, hbc, (hπL_lt c a).mpr h1,
          (hπL_lt a b).mpr h2, fun x hax hxc => ?_, by simp⟩, fun x hx => ?_⟩
        · have hx_lt : x.val < k.val := lt_trans hxc c.isLt
          have hx_eq : x = embL ⟨x.val, hx_lt⟩ := Fin.ext rfl
          rw [hx_eq]
          have hle := hmid ⟨x.val, hx_lt⟩ hax hxc
          rcases eq_or_lt_of_le hle with heq | hlt
          · rw [hπL, hπL, heq]
          · exact le_of_lt ((hπL_lt _ _).mpr hlt)
        · rw [Finset.mem_map] at hx; rcases hx with ⟨i, _, rfl⟩; exact i.isLt
      · intro S₁ _ S₂ _ h; exact Finset.map_injective embL h
      · intro S hS
        rw [Finset.mem_filter] at hS
        rcases (mem_T2_occs_iff π S).mp hS.1 with ⟨a, b, c, hab, hbc, h1, h2, hmid, rfl⟩
        have ha : a.val < k.val := hS.2 a (by simp)
        have hb : b.val < k.val := hS.2 b (by simp)
        have hc : c.val < k.val := hS.2 c (by simp)
        refine ⟨{⟨a.val, ha⟩, ⟨b.val, hb⟩, ⟨c.val, hc⟩}, (mem_T2_occs_iff πL _).mpr ⟨⟨a.val, ha⟩, ⟨b.val, hb⟩,
          ⟨c.val, hc⟩, hab, hbc, (hπL_lt _ _).mp h1, (hπL_lt _ _).mp h2, fun x hax hxc => ?_, rfl⟩,
          by simp; ext z; simp [embL]; rfl⟩
        have hle := hmid (embL x) hax hxc
        rcases eq_or_lt_of_le hle with heq | hlt
        · have hxb : embL x = b := π.injective heq
          have hval : x.val = b.val := congrArg Fin.val hxb
          have : x = ⟨b.val, hb⟩ := Fin.ext hval
          rw [this]
        · exact le_of_lt ((hπL_lt _ _).mp hlt)
    have hOR : OR.card = T2 πR := by
      dsimp [T2, meshCount]; symm
      refine Finset.card_bij (fun (S : Finset (Fin (n - k.val))) _ => S.map embR) ?_ ?_ ?_
      · intro S hS
        rcases (mem_T2_occs_iff πR S).mp hS with ⟨a, b, c, hab, hbc, h1, h2, hmid, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨(mem_T2_occs_iff π _).mpr ⟨embR a, embR b, embR c,
          (hembR_lt a b).mpr hab, (hembR_lt b c).mpr hbc,
          (hπR_lt c a).mpr h1, (hπR_lt a b).mpr h2, fun x hax hxc => ?_, by simp⟩, fun x hx => ?_⟩
        · have hx_gt : k.val < x.val := by
            have h1 := Fin.lt_def.mp hax; rw [hembR_val] at h1; omega
          have hx_lt : x.val - k.val - 1 < n - k.val := by have := x.isLt; omega
          have hx_eq : x = embR ⟨x.val - k.val - 1, hx_lt⟩ := Fin.ext (by rw [hembR_val]; dsimp only; omega)
          rw [hx_eq]
          have hle := hmid ⟨x.val - k.val - 1, hx_lt⟩
            ((hembR_lt _ _).mp (hx_eq ▸ hax)) ((hembR_lt _ _).mp (hx_eq ▸ hxc))
          rcases eq_or_lt_of_le hle with heq | hlt
          · rw [hπR, hπR, heq]
          · exact le_of_lt ((hπR_lt _ _).mpr hlt)
        · rw [Finset.mem_map] at hx; rcases hx with ⟨i, _, rfl⟩; exact hembR_gt i
      · intro S₁ _ S₂ _ h; exact Finset.map_injective embR h
      · intro S hS
        rw [Finset.mem_filter] at hS
        rcases (mem_T2_occs_iff π S).mp hS.1 with ⟨a, b, c, hab, hbc, h1, h2, hmid, rfl⟩
        have ha : k.val < a.val := hS.2 a (by simp)
        have hb : k.val < b.val := hS.2 b (by simp)
        have hc : k.val < c.val := hS.2 c (by simp)
        let fa : Fin (n - k.val) := ⟨a.val - k.val - 1, by have := a.isLt; omega⟩
        let fb : Fin (n - k.val) := ⟨b.val - k.val - 1, by have := b.isLt; omega⟩
        let fc : Fin (n - k.val) := ⟨c.val - k.val - 1, by have := c.isLt; omega⟩
        have ha_eq : embR fa = a := Fin.ext (by rw [hembR_val]; dsimp [fa]; omega)
        have hb_eq : embR fb = b := Fin.ext (by rw [hembR_val]; dsimp [fb]; omega)
        have hc_eq : embR fc = c := Fin.ext (by rw [hembR_val]; dsimp [fc]; omega)
        refine ⟨{fa, fb, fc}, (mem_T2_occs_iff πR _).mpr ⟨fa, fb, fc,
          (hembR_lt fa fb).mp (by rw [ha_eq, hb_eq]; exact hab),
          (hembR_lt fb fc).mp (by rw [hb_eq, hc_eq]; exact hbc),
          (hπR_lt fc fa).mp (by rw [ha_eq, hc_eq]; exact h1),
          (hπR_lt fa fb).mp (by rw [ha_eq, hb_eq]; exact h2), fun x hax hxc => ?_, rfl⟩,
          by simp [ha_eq, hb_eq, hc_eq]⟩
        have hle := hmid (embR x)
          (by rw [← ha_eq]; exact (hembR_lt fa x).mpr hax)
          (by rw [← hc_eq]; exact (hembR_lt x fc).mpr hxc)
        rw [← hb_eq] at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [embR.injective (π.injective heq)]
        · exact le_of_lt ((hπR_lt x fb).mp hlt)
    have hOM : OM.card = gammaA A := by
      dsimp [gammaA]
      symm
      refine Finset.card_bij
        (fun uv _ => ({π.symm uv.1.castSucc, k, π.symm uv.2.castSucc} : Finset (Fin (n + 1)))) ?_ ?_ ?_
      · intro ⟨u, v⟩ huv
        rw [Finset.mem_filter, Finset.mem_product] at huv
        have hu_pos : π.symm u.castSucc < k := by
          let rL := (A.orderIsoOfFin hA).symm ⟨u, huv.1.1⟩
          have hr : A.orderEmbOfFin hA rL = u := congrArg Subtype.val ((A.orderIsoOfFin hA).apply_symm_apply _)
          have h1 : π (embL (πL.symm rL)) = u.castSucc := by rw [hπL, Equiv.apply_symm_apply, hr]
          rw [π.symm_apply_eq.mpr h1.symm]; exact (πL.symm rL).isLt
        have hv_pos : k < π.symm v.castSucc := by
          let rR := (Aᶜ.orderIsoOfFin hB).symm ⟨v, huv.1.2⟩
          have hr : Aᶜ.orderEmbOfFin hB rR = v := congrArg Subtype.val ((Aᶜ.orderIsoOfFin hB).apply_symm_apply _)
          have h1 : π (embR (πR.symm rR)) = v.castSucc := by rw [hπR, Equiv.apply_symm_apply, hr]
          rw [π.symm_apply_eq.mpr h1.symm]; exact hembR_gt _
        rw [Finset.mem_filter]
        refine ⟨(mem_T2_occs_iff π _).mpr ⟨π.symm u.castSucc, k, π.symm v.castSucc, hu_pos, hv_pos,
          by simp [Fin.castSucc_lt_castSucc_iff, huv.2],
          by simp [hπk, Fin.castSucc_lt_last],
          fun x _ _ => by rw [hπk]; exact Fin.le_last _, rfl⟩, by simp⟩
      · intro ⟨u₁, v₁⟩ huv₁ ⟨u₂, v₂⟩ huv₂ heq
        rw [Finset.mem_filter, Finset.mem_product] at huv₁ huv₂
        have hu_lt : ∀ u ∈ A, π.symm u.castSucc < k := fun u hu => by
          let rL := (A.orderIsoOfFin hA).symm ⟨u, hu⟩
          have hr : A.orderEmbOfFin hA rL = u := congrArg Subtype.val ((A.orderIsoOfFin hA).apply_symm_apply _)
          have h1 : π (embL (πL.symm rL)) = u.castSucc := by rw [hπL, Equiv.apply_symm_apply, hr]
          rw [π.symm_apply_eq.mpr h1.symm]; exact (πL.symm rL).isLt
        have hv_gt : ∀ v ∈ Aᶜ, k < π.symm v.castSucc := fun v hv => by
          let rR := (Aᶜ.orderIsoOfFin hB).symm ⟨v, hv⟩
          have hr : Aᶜ.orderEmbOfFin hB rR = v := congrArg Subtype.val ((Aᶜ.orderIsoOfFin hB).apply_symm_apply _)
          have h1 : π (embR (πR.symm rR)) = v.castSucc := by rw [hπR, Equiv.apply_symm_apply, hr]
          rw [π.symm_apply_eq.mpr h1.symm]; exact hembR_gt _
        have h1 : π.symm u₁.castSucc ∈ ({π.symm u₂.castSucc, k, π.symm v₂.castSucc} : Finset (Fin (n + 1))) := by
          rw [← heq]; simp
        have h2 : π.symm v₁.castSucc ∈ ({π.symm u₂.castSucc, k, π.symm v₂.castSucc} : Finset (Fin (n + 1))) := by
          rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        have hu1 := hu_lt u₁ huv₁.1.1; have hu2 := hu_lt u₂ huv₂.1.1
        have hv1 := hv_gt v₁ huv₁.1.2; have hv2 := hv_gt v₂ huv₂.1.2
        have hueq : u₁ = u₂ := by
          rcases h1 with h | h | h
          · exact Fin.castSucc_injective n (π.symm.injective h)
          · exact absurd h (ne_of_lt hu1)
          · exact absurd (lt_trans hu1 (h ▸ hv2)) (lt_irrefl _)
        have hveq : v₁ = v₂ := by
          rcases h2 with h | h | h
          · exact absurd (lt_trans (h ▸ hu2) hv1) (lt_irrefl _)
          · exact absurd h (ne_of_gt hv1)
          · exact Fin.castSucc_injective n (π.symm.injective h)
        exact Prod.ext hueq hveq
      · intro S hS
        rw [Finset.mem_filter] at hS
        rcases (mem_T2_occs_iff π S).mp hS.1 with ⟨a, b, c, hab, hbc, h1, h2, _, rfl⟩
        have hkb : b = k := by
          have hk := hS.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl | rfl
          · exfalso; rw [hπk] at h2; exact absurd h2 (not_lt.mpr (Fin.le_last _))
          · rfl
          · exfalso; rw [hπk] at h1; exact absurd h1 (not_lt.mpr (Fin.le_last _))
        subst b
        let u : Fin n := A.orderEmbOfFin hA (πL ⟨a.val, hab⟩)
        let v : Fin n := Aᶜ.orderEmbOfFin hB (πR ⟨c.val - k.val - 1, by have := c.isLt; change k.val < c.val at hbc; omega⟩)
        have ha_val : π a = u.castSucc := unsplitMax_lt k A hA πL πR hab
        have hc_val : π c = v.castSucc := unsplitMax_gt k A hA πL πR hbc
        have hvu_lt : v < u := by
          rw [ha_val, hc_val, Fin.castSucc_lt_castSucc_iff] at h1; exact h1
        refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.orderEmbOfFin_mem A hA _,
          Finset.orderEmbOfFin_mem Aᶜ hB _⟩, hvu_lt⟩, ?_⟩
        simp only [← ha_val, ← hc_val, Equiv.symm_apply_apply]
    change O.card = T2 πL + T2 πR + gammaA A
    rw [hpart, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1, hOL, hOR, hOM]

/-! ### (q_1, q_2)-identities and proof of Claim 11 -/

theorem qFac_ne_zero {q1 q2 : ℂ} (hq : ∀ m : ℕ, 1 ≤ m → qNum q1 q2 m ≠ 0) (n : ℕ) :
    qFac q1 q2 n ≠ 0 := by
  dsimp [qFac]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hq (i + 1) (Nat.succ_pos i)

theorem qFac_succ (q1 q2 : ℂ) (n : ℕ) :
    qFac q1 q2 (n + 1) = qFac q1 q2 n * qNum q1 q2 (n + 1) := by
  dsimp [qFac]
  rw [Finset.prod_range_succ]

theorem qNum_add (q1 q2 : ℂ) (a b : ℕ) :
    qNum q1 q2 (a + b) = q1 ^ a * qNum q1 q2 b + q2 ^ b * qNum q1 q2 a := by
  dsimp [qNum]
  rw [Nat.add_comm a b, Finset.sum_range_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hexp : b + a - 1 - j = a + (b - 1 - j) := by omega
    rw [hexp, pow_add]; ring
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hexp : b + a - 1 - (b + i) = a - 1 - i := by omega
    rw [hexp, pow_add]; ring

theorem qNum_mul_sub (q1 q2 : ℂ) (n : ℕ) :
    (q1 - q2) * qNum q1 q2 n = q1 ^ n - q2 ^ n := by
  induction n with
  | zero => simp [qNum]
  | succ n ih =>
    have h1 := qNum_add q1 q2 1 n
    have hq1 : qNum q1 q2 1 = 1 := by simp [qNum]
    rw [hq1, pow_one, mul_one, Nat.add_comm 1 n] at h1
    rw [h1]
    calc (q1 - q2) * (q1 * qNum q1 q2 n + q2 ^ n)
        = q1 * ((q1 - q2) * qNum q1 q2 n) + (q1 - q2) * q2 ^ n := by ring
      _ = q1 * (q1 ^ n - q2 ^ n) + (q1 - q2) * q2 ^ n := by rw [ih]
      _ = q1 ^ (n + 1) - q2 ^ (n + 1) := by rw [pow_succ', pow_succ']; ring

theorem qBinom_pascal {q1 q2 : ℂ} (hq : ∀ m : ℕ, 1 ≤ m → qNum q1 q2 m ≠ 0)
    (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    q1 ^ k * qBinom q1 q2 n k + q2 ^ (n + 1 - k) * qBinom q1 q2 n (k - 1) =
      qBinom q1 q2 (n + 1) k := by
  dsimp [qBinom]
  have hf_k : qFac q1 q2 k ≠ 0 := qFac_ne_zero hq k
  have hf_km1 : qFac q1 q2 (k - 1) ≠ 0 := qFac_ne_zero hq (k - 1)
  have hf_nk : qFac q1 q2 (n - k) ≠ 0 := qFac_ne_zero hq (n - k)
  have hf_n1k : qFac q1 q2 (n + 1 - k) ≠ 0 := qFac_ne_zero hq (n + 1 - k)
  have hfk : qFac q1 q2 k = qFac q1 q2 (k - 1) * qNum q1 q2 k := by
    have hk' : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk', qFac_succ]
    rw [← hk']
  have hfnk : qFac q1 q2 (n + 1 - k) = qFac q1 q2 (n - k) * qNum q1 q2 (n + 1 - k) := by
    have hsub : n + 1 - k = (n - k) + 1 := by omega
    conv_lhs => rw [hsub, qFac_succ]
    rw [← hsub]
  have hsub2 : n - (k - 1) = n + 1 - k := by omega
  have hqadd : qNum q1 q2 (n + 1) = q1 ^ k * qNum q1 q2 (n + 1 - k) + q2 ^ (n + 1 - k) * qNum q1 q2 k := by
    have hsum : k + (n + 1 - k) = n + 1 := by omega
    conv_lhs => rw [← hsum]
    exact qNum_add q1 q2 k (n + 1 - k)
  rw [hsub2, qFac_succ, hqadd]
  field_simp [hf_k, hf_km1, hf_nk, hf_n1k]
  rw [hfk, hfnk]
  ring

theorem sum_powersetCard_qBinom {q1 q2 : ℂ} (hq : ∀ m : ℕ, 1 ≤ m → qNum q1 q2 m ≠ 0) :
    ∀ (n k : ℕ), k ≤ n →
      (∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        q1 ^ (alphaA A) * q2 ^ (gammaA A)) = qBinom q1 q2 n k := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    have hpow : (Finset.univ : Finset (Fin 0)).powersetCard 0 = {∅} := by
      ext A; simp [Finset.mem_powersetCard]
    rw [hpow, Finset.sum_singleton]
    have ha : alphaA (∅ : Finset (Fin 0)) = 0 := by simp [alphaA]
    have hg : gammaA (∅ : Finset (Fin 0)) = 0 := by simp [gammaA]
    rw [ha, hg]
    simp [qBinom, qFac]
  | succ n ih =>
    intro k hkn
    by_cases hk0 : k = 0
    · subst hk0
      have hpow : (Finset.univ : Finset (Fin (n + 1))).powersetCard 0 = {∅} := by
        ext A; simp [Finset.mem_powersetCard]
      rw [hpow, Finset.sum_singleton]
      have ha : alphaA (∅ : Finset (Fin (n + 1))) = 0 := by simp [alphaA]
      have hg : gammaA (∅ : Finset (Fin (n + 1))) = 0 := by simp [gammaA]
      rw [ha, hg]
      have hfac : qFac q1 q2 (n + 1) ≠ 0 := qFac_ne_zero hq (n + 1)
      dsimp [qBinom]
      have hf0 : qFac q1 q2 0 = 1 := by simp [qFac]
      simp only [Nat.sub_zero, hf0, one_mul, div_self hfac, pow_zero, mul_one]
    · by_cases hktop : k = n + 1
      · subst hktop
        have hpow : (Finset.univ : Finset (Fin (n + 1))).powersetCard (n + 1) = {Finset.univ} := by
          ext A
          simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hc => Finset.eq_univ_of_card A (by simpa using hc), fun h => by rw [h]; simp⟩
        rw [hpow, Finset.sum_singleton]
        have ha : alphaA (Finset.univ : Finset (Fin (n + 1))) = 0 := by simp [alphaA]
        have hg : gammaA (Finset.univ : Finset (Fin (n + 1))) = 0 := by simp [gammaA]
        rw [ha, hg]
        have hfac : qFac q1 q2 (n + 1) ≠ 0 := qFac_ne_zero hq (n + 1)
        dsimp [qBinom]
        have hf0 : qFac q1 q2 0 = 1 := by simp [qFac]
        rw [Nat.sub_self, hf0, mul_one, div_self hfac]
        simp
      · have hk1 : 1 ≤ k := by omega
        have hk_le : k ≤ n := by omega
        let P := (Finset.univ : Finset (Fin (n + 1))).powersetCard k
        rw [← Finset.sum_filter_add_sum_filter_not P (fun A => Fin.last n ∉ A)]
        have h1 : (∑ A ∈ P.filter (fun A => Fin.last n ∉ A), q1 ^ (alphaA A) * q2 ^ (gammaA A)) =
            q1 ^ k * qBinom q1 q2 n k := by
          rw [← ih k hk_le, Finset.mul_sum]
          symm
          refine Finset.sum_bij (fun A _ => A.map Fin.castSuccEmb) ?_ ?_ ?_ ?_
          · intro A hA
            rw [Finset.mem_powersetCard] at hA
            rw [Finset.mem_filter, Finset.mem_powersetCard]
            refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_map, hA.2]⟩, ?_⟩
            rw [Finset.mem_map]
            rintro ⟨x, _, hx⟩
            exact absurd hx (Fin.castSucc_ne_last x)
          · intro A₁ _ A₂ _ h; exact Finset.map_injective Fin.castSuccEmb h
          · intro A hA
            rw [Finset.mem_filter, Finset.mem_powersetCard] at hA
            let A0 : Finset (Fin n) := Finset.univ.filter fun x : Fin n => x.castSucc ∈ A
            have hmap : A0.map Fin.castSuccEmb = A := by
              ext y
              rw [Finset.mem_map]
              constructor
              · rintro ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2
              · intro hy
                have hne : y ≠ Fin.last n := fun h => hA.2 (h ▸ hy)
                have hlt : y.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp y.isLt) (fun hv => hne (Fin.ext hv))
                refine ⟨⟨y.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩, Fin.ext rfl⟩
            refine ⟨A0, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
              rw [← Finset.card_map Fin.castSuccEmb, hmap, hA.1.2]⟩, hmap⟩
          · intro A hA
            rw [Finset.mem_powersetCard] at hA
            let A' := A.map Fin.castSuccEmb
            have hcompl : A'ᶜ = insert (Fin.last n) (Aᶜ.map Fin.castSuccEmb) := by
              ext y
              simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_map, A', Fin.castSuccEmb_apply]
              by_cases hy : y = Fin.last n
              · subst hy; simp [Fin.castSucc_ne_last]
              · have hlt : y.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp y.isLt) (fun hv => hy (Fin.ext hv))
                let x : Fin n := ⟨y.val, hlt⟩
                have hxy : x.castSucc = y := Fin.ext rfl
                rw [← hxy]
                simp [Fin.castSucc_ne_last, Fin.castSucc_inj]
            have halpha : alphaA A' = alphaA A + k := by
              dsimp [alphaA]
              rw [hcompl]
              have hpart : ((A' ×ˢ insert (Fin.last n) (Aᶜ.map Fin.castSuccEmb)).filter fun p => p.1 < p.2) =
                  ((A' ×ˢ (Aᶜ.map Fin.castSuccEmb)).filter fun p => p.1 < p.2) ∪
                  (A' ×ˢ {Fin.last n}) := by
                ext ⟨a, b⟩
                simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
                  Finset.mem_union, Finset.mem_singleton]
                constructor
                · rintro ⟨⟨ha, rfl | hb⟩, hlt⟩
                  · exact Or.inr ⟨ha, rfl⟩
                  · exact Or.inl ⟨⟨ha, hb⟩, hlt⟩
                · rintro (⟨⟨ha, hb⟩, hlt⟩ | ⟨ha, rfl⟩)
                  · exact ⟨⟨ha, Or.inr hb⟩, hlt⟩
                  · rw [Finset.mem_map] at ha
                    rcases ha with ⟨x, _, rfl⟩
                    exact ⟨⟨Finset.mem_map.mpr ⟨x, by assumption, rfl⟩, Or.inl rfl⟩, Fin.castSucc_lt_last x⟩
              have hdisj : Disjoint ((A' ×ˢ (Aᶜ.map Fin.castSuccEmb)).filter fun p => p.1 < p.2)
                  (A' ×ˢ {Fin.last n}) := by
                rw [Finset.disjoint_left]
                rintro ⟨a, b⟩ h1 h2
                rw [Finset.mem_filter, Finset.mem_product] at h1
                have h1b := h1.1.2
                rw [Finset.mem_map] at h1b
                rw [Finset.mem_product, Finset.mem_singleton] at h2
                rcases h1b with ⟨x, _, hx⟩
                exact Fin.castSucc_ne_last x (hx.trans h2.2)
              rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_singleton, mul_one]
              have hcA' : A'.card = k := by rw [Finset.card_map, hA.2]
              rw [hcA']
              congr 1
              symm
              refine Finset.card_bij (fun p _ => (p.1.castSucc, p.2.castSucc)) ?_ ?_ ?_
              · intro ⟨u, v⟩ hp
                rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
                exact ⟨⟨Finset.mem_map.mpr ⟨u, hp.1.1, rfl⟩, Finset.mem_map.mpr ⟨v, hp.1.2, rfl⟩⟩,
                  Fin.castSucc_lt_castSucc_iff.mpr hp.2⟩
              · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
                simp only [Prod.mk.injEq] at heq
                exact Prod.ext (Fin.castSucc_injective n heq.1) (Fin.castSucc_injective n heq.2)
              · intro ⟨a, b⟩ hab
                rw [Finset.mem_filter, Finset.mem_product, Finset.mem_map, Finset.mem_map] at hab
                rcases hab.1.1 with ⟨u, hu, rfl⟩
                rcases hab.1.2 with ⟨v, hv, rfl⟩
                refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩,
                  Fin.castSucc_lt_castSucc_iff.mp hab.2⟩, rfl⟩
            have hgamma : gammaA A' = gammaA A := by
              dsimp [gammaA]
              rw [hcompl]
              symm
              refine Finset.card_bij (fun p _ => (p.1.castSucc, p.2.castSucc)) ?_ ?_ ?_
              · intro ⟨u, v⟩ hp
                rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
                exact ⟨⟨Finset.mem_map.mpr ⟨u, hp.1.1, rfl⟩, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨v, hp.1.2, rfl⟩)⟩,
                  Fin.castSucc_lt_castSucc_iff.mpr hp.2⟩
              · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
                simp only [Prod.mk.injEq] at heq
                exact Prod.ext (Fin.castSucc_injective n heq.1) (Fin.castSucc_injective n heq.2)
              · intro ⟨a, b⟩ hab
                rw [Finset.mem_filter, Finset.mem_product, Finset.mem_map, Finset.mem_insert] at hab
                rcases hab.1.1 with ⟨u, hu, rfl⟩
                rcases hab.1.2 with rfl | hb
                · exact absurd hab.2 (not_lt.mpr (Fin.le_last _))
                · rw [Finset.mem_map] at hb
                  rcases hb with ⟨v, hv, rfl⟩
                  refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩,
                    Fin.castSucc_lt_castSucc_iff.mp hab.2⟩, rfl⟩
            rw [halpha, hgamma, pow_add]; ring
        have h2 : (∑ A ∈ P.filter (fun A => ¬ Fin.last n ∉ A), q1 ^ (alphaA A) * q2 ^ (gammaA A)) =
            q2 ^ (n + 1 - k) * qBinom q1 q2 n (k - 1) := by
          rw [← ih (k - 1) (by omega), Finset.mul_sum]
          symm
          refine Finset.sum_bij (fun A _ => insert (Fin.last n) (A.map Fin.castSuccEmb)) ?_ ?_ ?_ ?_
          · intro A hA
            rw [Finset.mem_powersetCard] at hA
            rw [Finset.mem_filter, Finset.mem_powersetCard]
            have hnot : Fin.last n ∉ A.map Fin.castSuccEmb := by
              rw [Finset.mem_map]; rintro ⟨x, _, hx⟩; exact Fin.castSucc_ne_last x hx
            refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hA.2]; omega⟩,
              not_not.mpr (Finset.mem_insert_self _ _)⟩
          · intro A₁ _ A₂ _ heq
            have h1 : A₁.map Fin.castSuccEmb = A₂.map Fin.castSuccEmb := by
              have hnot1 : Fin.last n ∉ A₁.map Fin.castSuccEmb := by
                rw [Finset.mem_map]; rintro ⟨x, _, hx⟩; exact Fin.castSucc_ne_last x hx
              have hnot2 : Fin.last n ∉ A₂.map Fin.castSuccEmb := by
                rw [Finset.mem_map]; rintro ⟨x, _, hx⟩; exact Fin.castSucc_ne_last x hx
              have := congrArg (fun S => S.erase (Fin.last n)) heq
              simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
            exact Finset.map_injective Fin.castSuccEmb h1
          · intro A hA
            rw [Finset.mem_filter, Finset.mem_powersetCard, not_not] at hA
            let A0 : Finset (Fin n) := Finset.univ.filter fun x : Fin n => x.castSucc ∈ A
            have hmap : insert (Fin.last n) (A0.map Fin.castSuccEmb) = A := by
              ext y
              simp only [Finset.mem_insert, Finset.mem_map, A0, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro (rfl | ⟨x, hx, rfl⟩)
                · exact hA.2
                · exact hx
              · intro hy
                by_cases hyl : y = Fin.last n
                · exact Or.inl hyl
                · have hlt : y.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp y.isLt) (fun hv => hyl (Fin.ext hv))
                  exact Or.inr ⟨⟨y.val, hlt⟩, by simpa using hy, Fin.ext rfl⟩
            have hnot : Fin.last n ∉ A0.map Fin.castSuccEmb := by
              rw [Finset.mem_map]; rintro ⟨x, _, hx⟩; exact Fin.castSucc_ne_last x hx
            have hcA0 : A0.card = k - 1 := by
              have := congrArg Finset.card hmap
              rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hA.1.2] at this
              omega
            exact ⟨A0, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcA0⟩, hmap⟩
          · intro A hA
            rw [Finset.mem_powersetCard] at hA
            let A' := insert (Fin.last n) (A.map Fin.castSuccEmb)
            have hcompl : A'ᶜ = Aᶜ.map Fin.castSuccEmb := by
              ext y
              simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_map, A', Fin.castSuccEmb_apply]
              by_cases hy : y = Fin.last n
              · subst hy; simp [Fin.castSucc_ne_last]
              · have hlt : y.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp y.isLt) (fun hv => hy (Fin.ext hv))
                let x : Fin n := ⟨y.val, hlt⟩
                have hxy : x.castSucc = y := Fin.ext rfl
                rw [← hxy]
                simp [Fin.castSucc_ne_last, Fin.castSucc_inj]
            have halpha : alphaA A' = alphaA A := by
              dsimp [alphaA]
              rw [hcompl]
              symm
              refine Finset.card_bij (fun p _ => (p.1.castSucc, p.2.castSucc)) ?_ ?_ ?_
              · intro ⟨u, v⟩ hp
                rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
                exact ⟨⟨Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u, hp.1.1, rfl⟩),
                  Finset.mem_map.mpr ⟨v, hp.1.2, rfl⟩⟩, Fin.castSucc_lt_castSucc_iff.mpr hp.2⟩
              · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
                simp only [Prod.mk.injEq] at heq
                exact Prod.ext (Fin.castSucc_injective n heq.1) (Fin.castSucc_injective n heq.2)
              · intro ⟨a, b⟩ hab
                rw [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_map, Finset.mem_map] at hab
                rcases hab.1.2 with ⟨v, hv, rfl⟩
                rcases hab.1.1 with rfl | ⟨u, hu, rfl⟩
                · exact absurd hab.2 (not_lt.mpr (Fin.le_last _))
                · refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩,
                    Fin.castSucc_lt_castSucc_iff.mp hab.2⟩, rfl⟩
            have hgamma : gammaA A' = gammaA A + (n + 1 - k) := by
              dsimp [gammaA]
              rw [hcompl]
              have hpart : ((insert (Fin.last n) (A.map Fin.castSuccEmb) ×ˢ (Aᶜ.map Fin.castSuccEmb)).filter fun p => p.2 < p.1) =
                  (((A.map Fin.castSuccEmb) ×ˢ (Aᶜ.map Fin.castSuccEmb)).filter fun p => p.2 < p.1) ∪
                  ({Fin.last n} ×ˢ (Aᶜ.map Fin.castSuccEmb)) := by
                ext ⟨a, b⟩
                simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
                  Finset.mem_union, Finset.mem_singleton]
                constructor
                · rintro ⟨⟨rfl | ha, hb⟩, hlt⟩
                  · exact Or.inr ⟨rfl, hb⟩
                  · exact Or.inl ⟨⟨ha, hb⟩, hlt⟩
                · rintro (⟨⟨ha, hb⟩, hlt⟩ | ⟨rfl, hb⟩)
                  · exact ⟨⟨Or.inr ha, hb⟩, hlt⟩
                  · rw [Finset.mem_map] at hb
                    rcases hb with ⟨x, hx, rfl⟩
                    exact ⟨⟨Or.inl rfl, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩, Fin.castSucc_lt_last x⟩
              have hdisj : Disjoint (((A.map Fin.castSuccEmb) ×ˢ (Aᶜ.map Fin.castSuccEmb)).filter fun p => p.2 < p.1)
                  ({Fin.last n} ×ˢ (Aᶜ.map Fin.castSuccEmb)) := by
                rw [Finset.disjoint_left]
                rintro ⟨a, b⟩ h1 h2
                rw [Finset.mem_filter, Finset.mem_product, Finset.mem_map] at h1
                rw [Finset.mem_product, Finset.mem_singleton] at h2
                rcases h1.1.1 with ⟨x, _, hx⟩
                exact Fin.castSucc_ne_last x (hx.trans h2.1)
              rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_singleton, one_mul]
              have hcB : (Aᶜ.map Fin.castSuccEmb).card = n + 1 - k := by
                rw [Finset.card_map, Finset.card_compl, Fintype.card_fin, hA.2]; omega
              rw [hcB]
              congr 1
              symm
              refine Finset.card_bij (fun p _ => (p.1.castSucc, p.2.castSucc)) ?_ ?_ ?_
              · intro ⟨u, v⟩ hp
                rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
                exact ⟨⟨Finset.mem_map.mpr ⟨u, hp.1.1, rfl⟩, Finset.mem_map.mpr ⟨v, hp.1.2, rfl⟩⟩,
                  Fin.castSucc_lt_castSucc_iff.mpr hp.2⟩
              · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
                simp only [Prod.mk.injEq] at heq
                exact Prod.ext (Fin.castSucc_injective n heq.1) (Fin.castSucc_injective n heq.2)
              · intro ⟨a, b⟩ hab
                rw [Finset.mem_filter, Finset.mem_product, Finset.mem_map, Finset.mem_map] at hab
                rcases hab.1.1 with ⟨u, hu, rfl⟩
                rcases hab.1.2 with ⟨v, hv, rfl⟩
                refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩,
                  Fin.castSucc_lt_castSucc_iff.mp hab.2⟩, rfl⟩
            rw [halpha, hgamma, pow_add]; ring
        rw [h1, h2, qBinom_pascal hq n k hk1 hk_le]

theorem prove_claim_11 : claim_11 := by
  intro p1 p2 q1 q2 hqne hqnz
  have hrec : ∀ n : ℕ, Fn p1 p2 q1 q2 (n + 1) =
      ∑ k ∈ Finset.range (n + 1),
        qBinom q1 q2 n k * p1 ^ k * p2 ^ (n - k) * Fn p1 p2 q1 q2 k * Fn p1 p2 q1 q2 (n - k) := by
    intro n
    dsimp [Fn]
    have hsplit_k :
        (∑ π : Equiv.Perm (Fin (n + 1)), p1 ^ S1 π * p2 ^ S2 π * q1 ^ T1 π * q2 ^ T2 π) =
        ∑ k : Fin (n + 1),
          ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) => π k = Fin.last n),
            p1 ^ S1 π * p2 ^ S2 π * q1 ^ T1 π * q2 ^ T2 π := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext π
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        exact ⟨π.symm (Fin.last n), Equiv.apply_symm_apply π (Fin.last n)⟩
      · intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro π h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact hne (π.injective (h1.2.trans h2.2.symm))
    have hconv :
        (∑ k : Fin (n + 1),
          ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) => π k = Fin.last n),
            p1 ^ S1 π * p2 ^ S2 π * q1 ^ T1 π * q2 ^ T2 π) =
        ∑ k ∈ Finset.range (n + 1),
          if hk : k < n + 1 then
            ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) => π ⟨k, hk⟩ = Fin.last n),
              p1 ^ S1 π * p2 ^ S2 π * q1 ^ T1 π * q2 ^ T2 π
          else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => by simp [k.isLt]
    rw [hsplit_k, hconv]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp only [hk, ↓reduceDIte]
    let kf : Fin (n + 1) := ⟨k, hk⟩
    let S_A := (Finset.univ : Finset (Fin n)).powersetCard k
    let S_L : Finset (Equiv.Perm (Fin k)) := Finset.univ
    let S_R : Finset (Equiv.Perm (Fin (n - k))) := Finset.univ
    have hbij :
        (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) => π kf = Fin.last n),
          p1 ^ S1 π * p2 ^ S2 π * q1 ^ T1 π * q2 ^ T2 π) =
        ∑ p ∈ S_A ×ˢ (S_L ×ˢ S_R),
          (q1 ^ alphaA p.1 * q2 ^ gammaA p.1) * p1 ^ k * p2 ^ (n - k) *
            (p1 ^ S1 p.2.1 * p2 ^ S2 p.2.1 * q1 ^ T1 p.2.1 * q2 ^ T2 p.2.1) *
            (p1 ^ S1 p.2.2 * p2 ^ S2 p.2.2 * q1 ^ T1 p.2.2 * q2 ^ T2 p.2.2) := by
      symm
      refine Finset.sum_bij
        (fun p hp =>
          unsplitMax kf p.1 ((Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2) p.2.1 p.2.2)
        ?_ ?_ ?_ ?_
      · intro ⟨A, πL, πR⟩ hp
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, unsplitMax_eq kf A ((Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2) πL πR⟩
      · intro ⟨A₁, πL₁, πR₁⟩ hp₁ ⟨A₂, πL₂, πR₂⟩ hp₂ heq
        have hinj := unsplitMax_inj heq
        have hAeq : A₁ = A₂ := hinj.2.1
        have hLeq : πL₁ = πL₂ := by ext i; exact hinj.2.2.1 i
        have hReq : πR₁ = πR₂ := by ext j; exact hinj.2.2.2 j
        subst hAeq; subst hLeq; subst hReq; rfl
      · intro π hπ
        rw [Finset.mem_filter] at hπ
        obtain ⟨k', A, hA, πL, πR, hπ_eq⟩ := unsplitMax_surj π
        have hk' : k' = kf := by
          have h1 : π k' = Fin.last n := by rw [← hπ_eq, unsplitMax_eq]
          exact π.injective (h1.trans hπ.2.symm)
        subst hk'
        exact ⟨⟨A, πL, πR⟩, Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, hπ_eq⟩
      · intro ⟨A, πL, πR⟩ hp
        have hA := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
        have hst := stats_unsplitMax kf A hA πL πR
        rw [hst.1, hst.2.1, hst.2.2.1, hst.2.2.2]
        change (q1 ^ alphaA A * q2 ^ gammaA A) * p1 ^ k * p2 ^ (n - k) * _ * _ =
          p1 ^ (S1 πL + S1 πR + k) * p2 ^ (S2 πL + S2 πR + (n - k)) *
            q1 ^ (T1 πL + T1 πR + alphaA A) * q2 ^ (T2 πL + T2 πR + gammaA A)
        simp only [pow_add]
        ring
    rw [hbij, Finset.sum_product, ← sum_powersetCard_qBinom hqnz n k (by omega)]
    simp_rw [Finset.sum_product]
    have hfactor :
        (∑ A ∈ S_A, ∑ πL ∈ S_L, ∑ πR ∈ S_R,
          (q1 ^ alphaA A * q2 ^ gammaA A) * p1 ^ k * p2 ^ (n - k) *
            (p1 ^ S1 πL * p2 ^ S2 πL * q1 ^ T1 πL * q2 ^ T2 πL) *
            (p1 ^ S1 πR * p2 ^ S2 πR * q1 ^ T1 πR * q2 ^ T2 πR)) =
        (∑ A ∈ S_A, q1 ^ alphaA A * q2 ^ gammaA A) * p1 ^ k * p2 ^ (n - k) *
          (∑ πL ∈ S_L, p1 ^ S1 πL * p2 ^ S2 πL * q1 ^ T1 πL * q2 ^ T2 πL) *
          (∑ πR ∈ S_R, p1 ^ S1 πR * p2 ^ S2 πR * q1 ^ T1 πR * q2 ^ T2 πR) := by
      calc
        _ = ∑ A ∈ S_A, ∑ πL ∈ S_L,
              ((q1 ^ alphaA A * q2 ^ gammaA A) * p1 ^ k * p2 ^ (n - k) *
                (p1 ^ S1 πL * p2 ^ S2 πL * q1 ^ T1 πL * q2 ^ T2 πL)) *
                (∑ πR ∈ S_R, p1 ^ S1 πR * p2 ^ S2 πR * q1 ^ T1 πR * q2 ^ T2 πR) := by
              simp_rw [Finset.mul_sum]
        _ = ∑ A ∈ S_A,
              ((q1 ^ alphaA A * q2 ^ gammaA A) * p1 ^ k * p2 ^ (n - k)) *
                (∑ πL ∈ S_L, p1 ^ S1 πL * p2 ^ S2 πL * q1 ^ T1 πL * q2 ^ T2 πL) *
                (∑ πR ∈ S_R, p1 ^ S1 πR * p2 ^ S2 πR * q1 ^ T1 πR * q2 ^ T2 πR) := by
              refine Finset.sum_congr rfl fun A _ => ?_
              rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = _ := by
              simp_rw [← Finset.sum_mul]
    exact hfactor
  refine ⟨hrec, ?_⟩
  ext n
  dsimp [qDeriv, egfF, scalePS]
  simp only [PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_mul]
  have hanti :
      (∑ p ∈ Finset.antidiagonal n,
        (p1 ^ p.1 * (Fn p1 p2 q1 q2 p.1 / qFac q1 q2 p.1)) *
        (p2 ^ p.2 * (Fn p1 p2 q1 q2 p.2 / qFac q1 q2 p.2))) =
      ∑ k ∈ Finset.range (n + 1),
        (p1 ^ k * (Fn p1 p2 q1 q2 k / qFac q1 q2 k)) *
        (p2 ^ (n - k) * (Fn p1 p2 q1 q2 (n - k) / qFac q1 q2 (n - k))) :=
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      (p1 ^ a * (Fn p1 p2 q1 q2 a / qFac q1 q2 a)) *
      (p2 ^ b * (Fn p1 p2 q1 q2 b / qFac q1 q2 b))) n
  rw [hanti]
  have hsub_ne : q1 - q2 ≠ 0 := sub_ne_zero.mpr hqne
  have hqn1_ne : qNum q1 q2 (n + 1) ≠ 0 := hqnz (n + 1) (Nat.succ_pos n)
  have hfn_ne : qFac q1 q2 n ≠ 0 := qFac_ne_zero hqnz n
  have hlhs :
      (q1 ^ (n + 1) * (Fn p1 p2 q1 q2 (n + 1) / qFac q1 q2 (n + 1)) -
        q2 ^ (n + 1) * (Fn p1 p2 q1 q2 (n + 1) / qFac q1 q2 (n + 1))) / (q1 - q2) =
      Fn p1 p2 q1 q2 (n + 1) / qFac q1 q2 n := by
    have hnum : q1 ^ (n + 1) - q2 ^ (n + 1) = (q1 - q2) * qNum q1 q2 (n + 1) :=
      (qNum_mul_sub q1 q2 (n + 1)).symm
    rw [← sub_mul, hnum, qFac_succ]
    field_simp [hsub_ne, hqn1_ne, hfn_ne]
  rw [hlhs, hrec n, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  dsimp [qBinom]
  have hfk_ne : qFac q1 q2 k ≠ 0 := qFac_ne_zero hqnz k
  have hfnk_ne : qFac q1 q2 (n - k) ≠ 0 := qFac_ne_zero hqnz (n - k)
  field_simp [hfn_ne, hfk_ne, hfnk_ne]

/-! ### Proof of Claim 12 (Corollary 12: mix' is Mahonian) -/

theorem invCount_eq_S2_add_T2 {n : ℕ} (π : Equiv.Perm (Fin n)) :
    invCount π = S2 π + T2 π := by
  have hinv_iff : ∀ S : Finset (Fin n),
      S ∈ meshOccs 2 pat21 ∅ n π ↔ ∃ a b : Fin n, a < b ∧ π b < π a ∧ S = {a, b} := by
    intro S
    dsimp [meshOccs]
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨_, hcard, hord, _⟩
      let a := S.orderEmbOfFin hcard 0
      let b := S.orderEmbOfFin hcard 1
      have hab : a < b := (S.orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 2) < 1)
      have hS : S = {a, b} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.orderEmbOfFin_mem S hcard 0
          · exact Finset.orderEmbOfFin_mem S hcard 1
        · rw [hcard, Finset.card_pair (ne_of_lt hab)]
      exact ⟨a, b, hab, (hord 1 0).mpr (by decide : pat21 1 < pat21 0), hS⟩
    · rintro ⟨a, b, hab, hpi, rfl⟩
      have hcard : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair (ne_of_lt hab)
      have hemb0 : ({a, b} : Finset (Fin n)).orderEmbOfFin hcard 0 = a := by
        have h0 := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin n)) hcard 0
        have h1 := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin n)) hcard 1
        have h01 := (({a, b} : Finset (Fin n)).orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 2) < 1)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
        · rw [h0, h1] at h01; exact absurd h01 (lt_irrefl _)
        · exact h0
        · rw [h0, h1] at h01; exact absurd (lt_trans hab h01) (lt_irrefl _)
        · rw [h0, h1] at h01; exact absurd h01 (lt_irrefl _)
      have hemb1 : ({a, b} : Finset (Fin n)).orderEmbOfFin hcard 1 = b := by
        have h1 := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin n)) hcard 1
        have h01 := (({a, b} : Finset (Fin n)).orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 2) < 1)
        rw [hemb0] at h01
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h1 | h1
        · rw [h1] at h01; exact absurd h01 (lt_irrefl _)
        · exact h1
      refine ⟨⟨Finset.subset_univ _, hcard⟩, hcard, ?_, fun _ _ h => absurd h (Finset.notMem_empty _)⟩
      intro p q
      fin_cases p <;> fin_cases q
      · simp [hemb0, pat21]
      · simp only [Fin.zero_eta, Fin.mk_one, hemb0, hemb1, pat21, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact ⟨fun h => absurd (lt_trans h hpi) (lt_irrefl _), fun h => absurd h (by decide)⟩
      · simp [hemb0, hemb1, pat21, hpi]
      · simp [hemb1, pat21]
  let Inv := meshOccs 2 pat21 ∅ n π
  let O2 := meshOccs 2 pat21 {(1, 2)} n π
  let O3 := meshOccs 3 pat231 {(1, 3), (2, 3)} n π
  have hsub : O2 ⊆ Inv := by
    intro S hS
    rcases (mem_S2_occs_iff π S).mp hS with ⟨a, b, hab, hpi, _, rfl⟩
    exact (hinv_iff _).mpr ⟨a, b, hab, hpi, rfl⟩
  have hsdiff : (Inv \ O2).card = O3.card := by
    symm
    let outerPair : Finset (Fin n) → Finset (Fin n) := fun S =>
      if h : S.card = 3 then {S.orderEmbOfFin h 0, S.orderEmbOfFin h 2} else ∅
    refine Finset.card_bij (fun S _ => outerPair S) ?_ ?_ ?_
    · intro S hS
      rcases (mem_T2_occs_iff π S).mp hS with ⟨a, b, c, hab, hbc, hca, hab_v, hmid, rfl⟩
      have hcard : ({a, b, c} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (ne_of_lt hbc)]
        simp [ne_of_lt hab, ne_of_lt (lt_trans hab hbc)]
      have hemb : ({a, b, c} : Finset (Fin n)).orderEmbOfFin hcard 0 = a ∧
          ({a, b, c} : Finset (Fin n)).orderEmbOfFin hcard 1 = b ∧
          ({a, b, c} : Finset (Fin n)).orderEmbOfFin hcard 2 = c := by
        have h0 := Finset.orderEmbOfFin_mem ({a, b, c} : Finset (Fin n)) hcard 0
        have h1 := Finset.orderEmbOfFin_mem ({a, b, c} : Finset (Fin n)) hcard 1
        have h2 := Finset.orderEmbOfFin_mem ({a, b, c} : Finset (Fin n)) hcard 2
        have h01 := (({a, b, c} : Finset (Fin n)).orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 3) < 1)
        have h12 := (({a, b, c} : Finset (Fin n)).orderEmbOfFin hcard).strictMono (by decide : (1 : Fin 3) < 2)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2
        rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
          (try exact ⟨h0, h1, h2⟩) <;>
          (rw [h0, h1] at h01; try rw [h1, h2] at h12; omega)
      have houter : outerPair {a, b, c} = {a, c} := by
        dsimp [outerPair]; rw [dif_pos hcard, hemb.1, hemb.2.2]
      rw [houter, Finset.mem_sdiff]
      refine ⟨(hinv_iff _).mpr ⟨a, c, lt_trans hab hbc, hca, rfl⟩, fun hmem2 => ?_⟩
      rcases (mem_S2_occs_iff π _).mp hmem2 with ⟨a', c', ha'c', _, hmid2, heq⟩
      have hpair : a' = a ∧ c' = c := by
        have ha' : a' ∈ ({a, c} : Finset (Fin n)) := by rw [heq]; simp
        have hc' : c' ∈ ({a, c} : Finset (Fin n)) := by rw [heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hc'
        rcases ha' with ha' | ha' <;> rcases hc' with hc' | hc'
        · rw [ha', hc'] at ha'c'; exact absurd ha'c' (lt_irrefl _)
        · exact ⟨ha', hc'⟩
        · rw [ha', hc'] at ha'c'; exact absurd (lt_trans (lt_trans hab hbc) ha'c') (lt_irrefl _)
        · rw [ha', hc'] at ha'c'; exact absurd ha'c' (lt_irrefl _)
      rw [hpair.1, hpair.2] at hmid2
      exact absurd (lt_trans hab_v (hmid2 b hab hbc)) (lt_irrefl _)
    · intro S₁ hS₁ S₂ hS₂ heq
      rcases (mem_T2_occs_iff π S₁).mp hS₁ with ⟨a₁, b₁, c₁, hab₁, hbc₁, hca₁, habv₁, hmid₁, rfl⟩
      rcases (mem_T2_occs_iff π S₂).mp hS₂ with ⟨a₂, b₂, c₂, hab₂, hbc₂, hca₂, habv₂, hmid₂, rfl⟩
      have hcard₁ : ({a₁, b₁, c₁} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (ne_of_lt hbc₁)]
        simp [ne_of_lt hab₁, ne_of_lt (lt_trans hab₁ hbc₁)]
      have hcard₂ : ({a₂, b₂, c₂} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (ne_of_lt hbc₂)]
        simp [ne_of_lt hab₂, ne_of_lt (lt_trans hab₂ hbc₂)]
      have hemb₁ : ({a₁, b₁, c₁} : Finset (Fin n)).orderEmbOfFin hcard₁ 0 = a₁ ∧
          ({a₁, b₁, c₁} : Finset (Fin n)).orderEmbOfFin hcard₁ 2 = c₁ := by
        have h0 := Finset.orderEmbOfFin_mem ({a₁, b₁, c₁} : Finset (Fin n)) hcard₁ 0
        have h1 := Finset.orderEmbOfFin_mem ({a₁, b₁, c₁} : Finset (Fin n)) hcard₁ 1
        have h2 := Finset.orderEmbOfFin_mem ({a₁, b₁, c₁} : Finset (Fin n)) hcard₁ 2
        have h01 := (({a₁, b₁, c₁} : Finset (Fin n)).orderEmbOfFin hcard₁).strictMono (by decide : (0 : Fin 3) < 1)
        have h12 := (({a₁, b₁, c₁} : Finset (Fin n)).orderEmbOfFin hcard₁).strictMono (by decide : (1 : Fin 3) < 2)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2
        rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
          (try exact ⟨h0, h2⟩) <;>
          (rw [h0, h1] at h01; try rw [h1, h2] at h12; omega)
      have hemb₂ : ({a₂, b₂, c₂} : Finset (Fin n)).orderEmbOfFin hcard₂ 0 = a₂ ∧
          ({a₂, b₂, c₂} : Finset (Fin n)).orderEmbOfFin hcard₂ 2 = c₂ := by
        have h0 := Finset.orderEmbOfFin_mem ({a₂, b₂, c₂} : Finset (Fin n)) hcard₂ 0
        have h1 := Finset.orderEmbOfFin_mem ({a₂, b₂, c₂} : Finset (Fin n)) hcard₂ 1
        have h2 := Finset.orderEmbOfFin_mem ({a₂, b₂, c₂} : Finset (Fin n)) hcard₂ 2
        have h01 := (({a₂, b₂, c₂} : Finset (Fin n)).orderEmbOfFin hcard₂).strictMono (by decide : (0 : Fin 3) < 1)
        have h12 := (({a₂, b₂, c₂} : Finset (Fin n)).orderEmbOfFin hcard₂).strictMono (by decide : (1 : Fin 3) < 2)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2
        rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
          (try exact ⟨h0, h2⟩) <;>
          (rw [h0, h1] at h01; try rw [h1, h2] at h12; omega)
      dsimp [outerPair] at heq
      rw [dif_pos hcard₁, dif_pos hcard₂, hemb₁.1, hemb₁.2, hemb₂.1, hemb₂.2] at heq
      have hac : a₁ = a₂ ∧ c₁ = c₂ := by
        have ha : a₁ ∈ ({a₂, c₂} : Finset (Fin n)) := by rw [← heq]; simp
        have hc : c₁ ∈ ({a₂, c₂} : Finset (Fin n)) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hc
        rcases ha with ha | ha <;> rcases hc with hc | hc
        · have h1 := lt_trans hab₁ hbc₁; rw [ha, hc] at h1
          exact absurd h1 (lt_irrefl _)
        · exact ⟨ha, hc⟩
        · have h1 := lt_trans hab₁ hbc₁; rw [ha, hc] at h1
          exact absurd (lt_trans h1 (lt_trans hab₂ hbc₂)) (lt_irrefl _)
        · have h1 := lt_trans hab₁ hbc₁; rw [ha, hc] at h1
          exact absurd h1 (lt_irrefl _)
      rcases hac with ⟨rfl, rfl⟩
      have hb : b₁ = b₂ := π.injective (le_antisymm (hmid₂ b₁ hab₁ hbc₁) (hmid₁ b₂ hab₂ hbc₂))
      rw [hb]
    · intro P hP
      rw [Finset.mem_sdiff] at hP
      rcases (hinv_iff P).mp hP.1 with ⟨a, c, hac, hca, rfl⟩
      have hex : ∃ x : Fin n, a < x ∧ x < c ∧ ¬ π x < π a := by
        by_contra hall
        push_neg at hall
        exact hP.2 ((mem_S2_occs_iff π _).mpr ⟨a, c, hac, hca, hall, rfl⟩)
      let T : Finset (Fin n) := Finset.univ.filter fun x => a < x ∧ x < c
      have hTne : T.Nonempty := by
        rcases hex with ⟨x, hax, hxc, _⟩
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax, hxc⟩⟩
      obtain ⟨b, hbT, hb_max⟩ := Finset.exists_max_image T π hTne
      rw [Finset.mem_filter] at hbT
      have habv : π a < π b := by
        rcases hex with ⟨x, hax, hxc, hge⟩
        have hxT : x ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax, hxc⟩
        have h1 := le_trans (not_lt.mp hge) (hb_max x hxT)
        exact lt_of_le_of_ne h1 (fun h => ne_of_lt hbT.2.1 (π.injective h))
      have hcard : ({a, b, c} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (ne_of_lt hbT.2.2)]
        simp [ne_of_lt hbT.2.1, ne_of_lt hac]
      have hemb : ({a, b, c} : Finset (Fin n)).orderEmbOfFin hcard 0 = a ∧
          ({a, b, c} : Finset (Fin n)).orderEmbOfFin hcard 2 = c := by
        have h0 := Finset.orderEmbOfFin_mem ({a, b, c} : Finset (Fin n)) hcard 0
        have h1 := Finset.orderEmbOfFin_mem ({a, b, c} : Finset (Fin n)) hcard 1
        have h2 := Finset.orderEmbOfFin_mem ({a, b, c} : Finset (Fin n)) hcard 2
        have h01 := (({a, b, c} : Finset (Fin n)).orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 3) < 1)
        have h12 := (({a, b, c} : Finset (Fin n)).orderEmbOfFin hcard).strictMono (by decide : (1 : Fin 3) < 2)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2
        rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
          (try exact ⟨h0, h2⟩) <;>
          (rw [h0, h1] at h01; try rw [h1, h2] at h12; omega)
      refine ⟨{a, b, c}, (mem_T2_occs_iff π _).mpr ⟨a, b, c, hbT.2.1, hbT.2.2, hca, habv,
        fun x hax hxc => hb_max x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax, hxc⟩), rfl⟩,
        by dsimp [outerPair]; rw [dif_pos hcard, hemb.1, hemb.2]⟩
  have hadd := Finset.card_sdiff_add_card_eq_card hsub
  change Inv.card = O2.card + O3.card
  omega

theorem base_repr_unique (B : ℕ) (hB : 2 ≤ B) :
    ∀ (N : ℕ) (c d : ℕ → ℕ),
      (∀ k < N, c k < B) → (∀ k < N, d k < B) →
      (∑ k ∈ Finset.range N, c k * B ^ k) = (∑ k ∈ Finset.range N, d k * B ^ k) →
      ∀ k < N, c k = d k := by
  intro N
  induction N with
  | zero => intro _ _ _ _ _ k hk; omega
  | succ N ih =>
    intro c d hc hd heq
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at heq
    simp only [pow_zero, mul_one, pow_succ'] at heq
    have hmul : ∀ f : ℕ → ℕ,
        (∑ k ∈ Finset.range N, f (k + 1) * (B * B ^ k)) =
        B * ∑ k ∈ Finset.range N, f (k + 1) * B ^ k := by
      intro f
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hmul c, hmul d] at heq
    have hc0 : c 0 < B := hc 0 (Nat.succ_pos N)
    have hd0 : d 0 < B := hd 0 (Nat.succ_pos N)
    have hmod : c 0 = d 0 := by
      have h1 := congrArg (· % B) heq
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hc0, Nat.mod_eq_of_lt hd0] at h1
      exact h1
    have hrest : (∑ k ∈ Finset.range N, c (k + 1) * B ^ k) =
        ∑ k ∈ Finset.range N, d (k + 1) * B ^ k := by
      have h1 : B * ∑ k ∈ Finset.range N, c (k + 1) * B ^ k =
          B * ∑ k ∈ Finset.range N, d (k + 1) * B ^ k := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) h1
    have hsucc := ih (fun k => c (k + 1)) (fun k => d (k + 1))
      (fun k hk => hc (k + 1) (by omega)) (fun k hk => hd (k + 1) (by omega)) hrest
    intro k hk
    match k with
    | 0 => exact hmod
    | k + 1 => exact hsucc k (by omega)

theorem prove_claim_12 : claim_12 := by
  intro n k
  let B : ℕ := n.factorial + 2
  have hB2 : 2 ≤ B := by dsimp [B]; omega
  have hqne : (1 : ℂ) ≠ (B : ℂ) := by
    intro h
    have : 1 = B := Nat.cast_injective h
    omega
  have hqnz : ∀ m : ℕ, 1 ≤ m → qNum (1 : ℂ) (B : ℂ) m ≠ 0 := by
    intro m hm
    dsimp [qNum]
    have hcast : (∑ j ∈ Finset.range m, (1 : ℂ) ^ (m - 1 - j) * (B : ℂ) ^ j) =
        ((∑ j ∈ Finset.range m, B ^ j : ℕ) : ℂ) := by
      simp
    rw [hcast]
    have hpos : 0 < ∑ j ∈ Finset.range m, B ^ j := by
      have h0 : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      have hle : B ^ 0 ≤ ∑ j ∈ Finset.range m, B ^ j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
      simp only [pow_zero] at hle; omega
    exact Nat.cast_ne_zero.mpr (ne_of_gt hpos)
  have hFn_symm : ∀ m : ℕ, Fn (B : ℂ) 1 1 (B : ℂ) m = Fn 1 (B : ℂ) 1 (B : ℂ) m := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      match m with
      | 0 =>
        dsimp [Fn]
        refine Finset.sum_congr rfl fun π _ => ?_
        have hS1 : S1 π = 0 := by
          dsimp [S1, meshCount, meshOccs]
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro S hS; rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
          have hle := Finset.card_le_univ S; rw [Fintype.card_fin] at hle; have := hS.1.2; omega
        have hS2 : S2 π = 0 := by
          dsimp [S2, meshCount, meshOccs]
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro S hS; rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
          have hle := Finset.card_le_univ S; rw [Fintype.card_fin] at hle; have := hS.1.2; omega
        rw [hS1, hS2]; ring
      | m + 1 =>
        rw [(prove_claim_11 (B : ℂ) 1 1 (B : ℂ) hqne hqnz).1 m,
          (prove_claim_11 1 (B : ℂ) 1 (B : ℂ) hqne hqnz).1 m]
        refine Finset.sum_nbij' (fun j => m - j) (fun j => m - j) ?_ ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
        · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
        · intro j hj; rw [Finset.mem_range] at hj; omega
        · intro j hj; rw [Finset.mem_range] at hj; omega
        · intro j hj
          rw [Finset.mem_range] at hj
          have hsub : m - (m - j) = j := by omega
          have hqb : qBinom 1 (B : ℂ) m (m - j) = qBinom 1 (B : ℂ) m j := by
            dsimp [qBinom]; rw [hsub, mul_comm]
          rw [hsub, hqb, ih j (by omega), ih (m - j) (by omega)]
          ring
  have hFn_n := hFn_symm n
  dsimp [Fn] at hFn_n
  have hsum_eq_C :
      (∑ π : Equiv.Perm (Fin n), (B : ℂ) ^ mixPrime π) =
      ∑ π : Equiv.Perm (Fin n), (B : ℂ) ^ invCount π := by
    have hL : (∑ π : Equiv.Perm (Fin n), (B : ℂ) ^ S1 π * 1 ^ S2 π * 1 ^ T1 π * (B : ℂ) ^ T2 π) =
        ∑ π : Equiv.Perm (Fin n), (B : ℂ) ^ mixPrime π := by
      refine Finset.sum_congr rfl fun π _ => ?_
      dsimp [mixPrime]; rw [pow_add]; ring
    have hR : (∑ π : Equiv.Perm (Fin n), 1 ^ S1 π * (B : ℂ) ^ S2 π * 1 ^ T1 π * (B : ℂ) ^ T2 π) =
        ∑ π : Equiv.Perm (Fin n), (B : ℂ) ^ invCount π := by
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [invCount_eq_S2_add_T2 π, pow_add]; ring
    rw [← hL, ← hR, hFn_n]
  have hsum_eq_N :
      (∑ π : Equiv.Perm (Fin n), B ^ mixPrime π) =
      ∑ π : Equiv.Perm (Fin n), B ^ invCount π := by
    apply Nat.cast_injective (R := ℂ)
    simpa using hsum_eq_C
  let c : ℕ → ℕ := fun r => (Finset.univ.filter fun π : Equiv.Perm (Fin n) => mixPrime π = r).card
  let d : ℕ → ℕ := fun r => (Finset.univ.filter fun π : Equiv.Perm (Fin n) => invCount π = r).card
  let N : ℕ := 2 * Fintype.card (Finset (Fin n)) + 1
  have hmix_lt : ∀ π : Equiv.Perm (Fin n), mixPrime π < N := by
    intro π
    have h1 : S1 π ≤ Fintype.card (Finset (Fin n)) := by dsimp [S1, meshCount]; exact Finset.card_le_univ _
    have h2 : T2 π ≤ Fintype.card (Finset (Fin n)) := by dsimp [T2, meshCount]; exact Finset.card_le_univ _
    dsimp [mixPrime, N]; omega
  have hinv_lt : ∀ π : Equiv.Perm (Fin n), invCount π < N := by
    intro π
    have h1 : S2 π ≤ Fintype.card (Finset (Fin n)) := by dsimp [S2, meshCount]; exact Finset.card_le_univ _
    have h2 : T2 π ≤ Fintype.card (Finset (Fin n)) := by dsimp [T2, meshCount]; exact Finset.card_le_univ _
    rw [invCount_eq_S2_add_T2]; dsimp [N]; omega
  have hgroup : ∀ (stat : Equiv.Perm (Fin n) → ℕ), (∀ π, stat π < N) →
      (∑ π : Equiv.Perm (Fin n), B ^ stat π) =
      ∑ r ∈ Finset.range N, (Finset.univ.filter fun π : Equiv.Perm (Fin n) => stat π = r).card * B ^ r := by
    intro stat hlt
    have hpart : (Finset.univ : Finset (Equiv.Perm (Fin n))) =
        (Finset.range N).biUnion fun r => Finset.univ.filter fun π => stat π = r := by
      ext π
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, true_and, true_iff]
      exact ⟨stat π, hlt π, rfl⟩
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun r _ => ?_
      have hconst : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => stat π = r),
          B ^ stat π = B ^ r := fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro π h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hbase : (∑ r ∈ Finset.range N, c r * B ^ r) = ∑ r ∈ Finset.range N, d r * B ^ r := by
    rw [← hgroup mixPrime hmix_lt, ← hgroup invCount hinv_lt, hsum_eq_N]
  have hc_lt : ∀ r < N, c r < B := fun r _ => by
    have hle : c r ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card := Finset.card_le_univ _
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hle
    dsimp [B]; omega
  have hd_lt : ∀ r < N, d r < B := fun r _ => by
    have hle : d r ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card := Finset.card_le_univ _
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hle
    dsimp [B]; omega
  by_cases hkN : k < N
  · exact base_repr_unique B hB2 N c d hc_lt hd_lt hbase k hkN
  · have h1 : c k = 0 := by
      dsimp [c]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro π hπ
      rw [Finset.mem_filter] at hπ
      have := hmix_lt π; omega
    have h2 : d k = 0 := by
      dsimp [d]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro π hπ
      rw [Finset.mem_filter] at hπ
      have := hinv_lt π; omega
    exact h1.trans h2.symm

end Audit.A2947
