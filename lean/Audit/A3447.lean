import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3447

def cDiffCount {F : Type*} [Field F] [Fintype F] [DecidableEq F] (f : F → F) (c a b : F) : ℕ :=
  (Finset.univ.filter (fun x : F => f (x + a) - c * f x = b)).card

def cDiffUniformity {F : Type*} [Field F] [Fintype F] [DecidableEq F] (f : F → F) (c : F) : ℕ :=
  Finset.univ.sup (fun ab : F × F => cDiffCount f c ab.1 ab.2)

def absTrace {F : Type*} [CommRing F] (p m : ℕ) (x : F) : F :=
  ∑ j ∈ Finset.range m, x ^ (p ^ j)

def relTrace {F : Type*} [CommRing F] (q n : ℕ) (x : F) : F :=
  ∑ j ∈ Finset.range n, x ^ (q ^ j)

def evalLinPoly {F : Type*} [CommRing F] (p : ℕ) {d : ℕ} (coeff : Fin d → F) (x : F) : F :=
  ∑ i : Fin d, coeff i * x ^ (p ^ (i : ℕ))

def evalQPoly {F : Type*} [CommRing F] (q : ℕ) {d : ℕ} (coeff : Fin d → F) (x : F) : F :=
  ∑ i : Fin d, coeff i * x ^ (q ^ (i : ℕ))

def IsTwoToOneOn {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) (S : Finset α) : Prop :=
  ∀ y : β, (S.filter (fun x => f x = y)).card = 0 ∨ (S.filter (fun x => f x = y)).card = 2

def PermutesSet {α : Type*} (f : α → α) (S : Set α) : Prop :=
  Set.BijOn f S S

/-- Lemma 1 (BRS): quadratic equation over F_{2^m} has two solutions iff Tr(b/a^2) = 0. -/
def claim_1 : Prop :=
  ∀ (m : ℕ), 0 < m →
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
  Fintype.card F = 2 ^ m →
  ∀ (a b : F), a ≠ 0 →
  ((Finset.univ.filter (fun x : F => x ^ 2 + a * x + b = 0)).card = 2 ↔
    absTrace 2 m (b / a ^ 2) = 0)

/-- Theorem 1: cyclotomic piecewise function with c-differential uniformity at most 2. -/
def claim_2 : Prop :=
  ∀ (p m l : ℕ), Nat.Prime p → 0 < m → 1 < l → l ∣ p ^ m - 1 →
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
  Fintype.card F = p ^ m →
  ∀ (ω u c : F),
  (∀ x : F, x ≠ 0 → ∃ k : ℕ, x = ω ^ k) →
  u ≠ 1 → u ≠ (1 : F) - (l : F) → c ≠ 1 →
  let D0 : Set F := {x : F | ∃ k : ℕ, x = ω ^ (l * k)}
  let Ffn : F → F := fun x => x * ((∑ i ∈ Finset.Icc 1 (l - 1), x ^ ((p ^ m - 1) / l * i)) + u)
  (((1 : F) - (l : F) / ((1 - c) * (u + (l : F) - 1)) ∈ D0 ∧
    (1 : F) + (l : F) / ((1 - c) * (u - 1)) ∈ D0) ∨
   ((1 : F) + c * (l : F) / ((1 - c) * (u + (l : F) - 1)) ∈ D0 ∧
    (1 : F) - c * (l : F) / ((1 - c) * (u - 1)) ∈ D0)) →
  cDiffUniformity Ffn c ≤ 2

/-- Theorem 2: characteristic 3 function with (-1)-differential uniformity at most 2. -/
def claim_3 : Prop :=
  ∀ (k : ℕ), 0 < k →
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
  Fintype.card F = 3 ^ (3 * k) →
  ∀ (a1 a2 a3 : F),
  a1 ^ 3 = a1 → a2 ^ 3 = a2 → a3 ^ 3 = a3 →
  a1 + a2 + a3 ≠ 0 →
  cDiffUniformity
    (fun x : F => (x ^ (3 ^ k) - x) ^ ((3 ^ (3 * k) - 1) / 2 + 1) +
      a1 * x + a2 * x ^ (3 ^ k) + a3 * x ^ (3 ^ (2 * k)))
    (-1) ≤ 2

/-- Proposition 1: switch construction via absolute trace in characteristic 2. -/
def claim_4 : Prop :=
  ∀ (m δ : ℕ), 0 < m →
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
  Fintype.card F = 2 ^ m →
  ∀ (γ c : F), γ ≠ 0 → c ≠ 1 →
  ∀ (f : Polynomial F),
  cDiffUniformity (fun x => f.eval x) c = δ →
  let Ffn : F → F := fun x => f.eval x * (absTrace 2 m x + 1) + f.eval (x + γ) * absTrace 2 m x
  (absTrace 2 m γ = 0 → cDiffUniformity Ffn c = δ) ∧
  (absTrace 2 m γ ≠ 0 → cDiffUniformity Ffn c ≤ 2 * δ)

/-- Theorem 3 (HPRS Theorem 6.3 as stated in the paper): perturbation G + gamma f. -/
def claim_5 : Prop :=
  ∀ (p m : ℕ), Nat.Prime p → 0 < m →
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
  Fintype.card F = p ^ m →
  ∀ (c γ : F), c ≠ 1 →
  ∀ (G f : F → F) (invG : F → F → F),
  cDiffUniformity G c = 1 →
  (∀ a x, invG a (G (x + a) - c * G x) = x ∧ G (invG a x + a) - c * G (invG a x) = x) →
  (∀ x, f x ^ p = f x) →
  (p = 2 →
    (cDiffUniformity (fun x => G x + γ * f x) c = 1 ↔
      ∀ a y : F,
        (f (invG a (y + γ) + a) - c * f (invG a (y + γ))) =
        (f (invG a y + a) - c * f (invG a y)))) ∧
  (p ≠ 2 →
    ∀ (ζ : ℂ), IsPrimitiveRoot ζ p →
    (cDiffUniformity (fun x => G x + γ * f x) c = 1 ↔
      ∃ (H : F → F → F),
        (∀ a x, f (x + a) - c * f x = absTrace p m (H a x)) ∧
        (∀ a lam : F, ∀ (beta : ℕ), 0 < beta → beta < p →
          absTrace p m (γ * lam) = (beta : F) →
          ∃ (t : F → ℕ),
            (∀ y : F, absTrace p m ((beta : F) * H a (invG a y) + lam * y) = (t y : F)) ∧
            (∑ y : F, ζ ^ (t y)) = 0)))

/-- Corollary 1: x + gamma Tr^{q^2}_1(x^{2^k+1}) is PcN over F_{q^2}. -/
def claim_6 : Prop :=
  ∀ (k m : ℕ), 0 < m →
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
  Fintype.card F = 2 ^ (2 * m) →
  ∀ (γ c : F),
  let d := Nat.gcd (2 ^ k + 1) (2 ^ (2 * m) - 1)
  γ ^ d = 1 → c ≠ 1 → (c = 0 ∨ c ^ d = 1) →
  cDiffUniformity (fun x : F => x + γ * absTrace 2 (2 * m) (x ^ (2 ^ k + 1))) c = 1

/-- Theorem 4: L(x) + L(gamma) Tr^{q^n}_q(x)^{q-1} is PcN over F_{q^n}. -/
def claim_7 : Prop :=
  ∀ (p m n d : ℕ), Nat.Prime p → 0 < m → 0 < n →
  ∀ (E : Type) [Field E] [Fintype E] [DecidableEq E],
  Fintype.card E = (p ^ m) ^ n →
  ∀ (coeff : Fin d → E),
  (∀ i, coeff i ^ (p ^ m) = coeff i) →
  Function.Bijective (evalLinPoly p coeff) →
  ∀ (γ c : E), γ ≠ 0 →
  relTrace (p ^ m) n γ = 0 →
  c ≠ 1 →
  relTrace (p ^ m) n (evalLinPoly p coeff γ / (1 - c)) = 0 →
  cDiffUniformity
    (fun x : E => evalLinPoly p coeff x +
      evalLinPoly p coeff γ * (relTrace (p ^ m) n x) ^ (p ^ m - 1)) c = 1

/-- Theorem 5: x^{2^k+1} + gamma Tr^q_1(x) has c-differential uniformity at most 2. -/
def claim_8 : Prop :=
  ∀ (m k : ℕ), 0 < m → 0 < k → Odd (m / Nat.gcd m k) →
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
  Fintype.card F = 2 ^ m →
  ∀ (γ c : F), γ ≠ 0 →
  c ^ (2 ^ Nat.gcd m k) = c → c ≠ 1 →
  cDiffUniformity (fun x : F => x ^ (2 ^ k + 1) + γ * absTrace 2 m x) c ≤ 2

/-- Theorem 6: x^{q+1} + a0 x^q + a1 x is APcN over F_{q^2}. -/
def claim_9 : Prop :=
  ∀ (p m : ℕ), Nat.Prime p → 0 < m →
  ∀ (E : Type) [Field E] [Fintype E] [DecidableEq E],
  Fintype.card E = (p ^ m) ^ 2 →
  ∀ (a0 a1 c : E),
  a1 ≠ a0 ^ (p ^ m) →
  c ^ (p ^ m) = c → c ≠ 1 →
  cDiffUniformity (fun x : E => x ^ (p ^ m + 1) + a0 * x ^ (p ^ m) + a1 * x) c = 2

/-- Theorem 7: swapped inverse function over F_{2^m} has c-differential uniformity at most 3. -/
def claim_10 : Prop :=
  ∀ (m : ℕ), 0 < m →
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
  Fintype.card F = 2 ^ m →
  ∀ (t c : F), t ≠ 0 → c ≠ 0 → c ≠ 1 →
  absTrace 2 m c = 1 → absTrace 2 m c⁻¹ = 1 →
  let Ffn : F → F := fun x =>
    if x = t then 0 else if x = 0 then t ^ (2 ^ m - 2) else x ^ (2 ^ m - 2)
  cDiffUniformity Ffn c ≤ 3

/-- Lemma 2 (AGW criterion, additive case). -/
def claim_11 : Prop :=
  ∀ (p m n d1 d2 : ℕ), Nat.Prime p → 0 < m → 0 < n →
  ∀ (E : Type) [Field E] [Fintype E] [DecidableEq E],
  Fintype.card E = (p ^ m) ^ n →
  ∀ (c1 : Fin d1 → E) (c2 : Fin d2 → E),
  (∀ i, c1 i ^ (p ^ m) = c1 i) →
  (∀ i, c2 i ^ (p ^ m) = c2 i) →
  ∀ (g h : Polynomial E),
  let φ := evalQPoly (p ^ m) c1
  let ψ := evalQPoly (p ^ m) c2
  let S : Set E := Set.range ψ
  (∀ y ∈ S, h.eval y ≠ 0 ∧ (h.eval y) ^ (p ^ m) = h.eval y) →
  (Function.Bijective (fun x : E => h.eval (ψ x) * φ x + g.eval (ψ x)) ↔
    (∀ x : E, φ x = 0 → ψ x = 0 → x = 0) ∧
    PermutesSet (fun y : E => h.eval y * φ y + ψ (g.eval y)) S)

/-- Lemma 3 (Generalized AGW criterion for 2-to-1 maps, Mesnager-Qu). -/
def claim_12 : Prop :=
  ∀ (m n d1 d2 : ℕ), 0 < m → 0 < n →
  ∀ (E : Type) [Field E] [Fintype E] [DecidableEq E],
  Fintype.card E = (2 ^ m) ^ n →
  ∀ (c1 : Fin d1 → E) (c2 : Fin d2 → E),
  (∀ i, c1 i ^ (2 ^ m) = c1 i) →
  (∀ i, c2 i ^ (2 ^ m) = c2 i) →
  ∀ (g h : Polynomial E),
  let φ := evalQPoly (2 ^ m) c1
  let ψ := evalQPoly (2 ^ m) c2
  let S : Set E := Set.range ψ
  (∀ y ∈ S, h.eval y ≠ 0 ∧ (h.eval y) ^ (2 ^ m) = h.eval y) →
  (∃ α : E, α ≠ 0 ∧ {x : E | φ x = 0 ∧ ψ x = 0} = {0, α}) →
  PermutesSet (fun y : E => h.eval y * φ y + ψ (g.eval y)) S →
  IsTwoToOneOn (fun x : E => h.eval (ψ x) * φ x + g.eval (ψ x)) Finset.univ

/-- Theorem 8: u phi(x) + g(Tr(x))^q - g(Tr(x)) is PcN iff ker phi inter ker Tr = {0}. -/
def claim_13 : Prop :=
  ∀ (p m n d : ℕ), Nat.Prime p → 0 < m → 0 < n →
  ∀ (E : Type) [Field E] [Fintype E] [DecidableEq E],
  Fintype.card E = (p ^ m) ^ n →
  ∀ (coeff : Fin d → E),
  (∀ i, coeff i ^ (p ^ m) = coeff i) →
  evalQPoly (p ^ m) coeff 1 ≠ 0 →
  ∀ (g : Polynomial E) (u c : E),
  u ≠ 0 → u ^ (p ^ m) = u → c ^ (p ^ m) = c → c ≠ 1 →
  (cDiffUniformity
    (fun x : E => u * evalQPoly (p ^ m) coeff x +
      (g.eval (relTrace (p ^ m) n x)) ^ (p ^ m) - g.eval (relTrace (p ^ m) n x)) c = 1 ↔
    ∀ x : E, evalQPoly (p ^ m) coeff x = 0 → relTrace (p ^ m) n x = 0 → x = 0)

/-- Theorem 9: u(x^q - x) + g(Tr(x)) is PcN for any c in F_q \ {1} iff p does not divide n. -/
def claim_14 : Prop :=
  ∀ (p m n : ℕ), Nat.Prime p → 0 < m → 0 < n →
  ∀ (E : Type) [Field E] [Fintype E] [DecidableEq E],
  Fintype.card E = (p ^ m) ^ n →
  ∀ (g : Polynomial E),
  PermutesSet (fun x => g.eval x) {x : E | x ^ (p ^ m) = x} →
  ∀ (u : E), u ≠ 0 → u ^ (p ^ m) = u →
  ((∀ c : E, c ^ (p ^ m) = c → c ≠ 1 →
      cDiffUniformity (fun x : E => u * (x ^ (p ^ m) - x) + g.eval (relTrace (p ^ m) n x)) c = 1) ↔
    ¬ (p ∣ n))

/-- Theorem 10: p | n, g(F_q) subset F_q, u phi(x) + g(Tr(x)) is PcN iff ker phi inter ker Tr = {0}. -/
def claim_15 : Prop :=
  ∀ (p m n d : ℕ), Nat.Prime p → 0 < m → 0 < n → p ∣ n →
  ∀ (E : Type) [Field E] [Fintype E] [DecidableEq E],
  Fintype.card E = (p ^ m) ^ n →
  ∀ (coeff : Fin d → E),
  (∀ i, coeff i ^ (p ^ m) = coeff i) →
  evalQPoly (p ^ m) coeff 1 ≠ 0 →
  ∀ (g : Polynomial E),
  (∀ x : E, x ^ (p ^ m) = x → (g.eval x) ^ (p ^ m) = g.eval x) →
  ∀ (u c : E), u ≠ 0 → u ^ (p ^ m) = u → c ^ (p ^ m) = c → c ≠ 1 →
  (cDiffUniformity
    (fun x : E => u * evalQPoly (p ^ m) coeff x + g.eval (relTrace (p ^ m) n x)) c = 1 ↔
    ∀ x : E, evalQPoly (p ^ m) coeff x = 0 → relTrace (p ^ m) n x = 0 → x = 0)

/-- Theorem 11: u phi(x) + g(x^q - x)^{(q^n-1)/d} PcN and APcN criteria. -/
def claim_16 : Prop :=
  ∀ (p m n d dl : ℕ), Nat.Prime p → 0 < m → 0 < n → 0 < d → d ∣ p ^ m - 1 →
  ∀ (E : Type) [Field E] [Fintype E] [DecidableEq E],
  Fintype.card E = (p ^ m) ^ n →
  ∀ (u c : E), u ≠ 0 → u ^ (p ^ m) = u → c ^ (p ^ m) = c → c ≠ 1 →
  ∀ (coeff : Fin dl → E),
  (∀ i, coeff i ^ (p ^ m) = coeff i) →
  ∀ (g : Polynomial E),
  let φ := evalQPoly (p ^ m) coeff
  let J : Set E := Set.range (fun x : E => x ^ (p ^ m) - x)
  let Ffn : E → E := fun x => u * φ x + (g.eval (x ^ (p ^ m) - x)) ^ (((p ^ m) ^ n - 1) / d)
  (cDiffUniformity Ffn c = 1 ↔
    (∀ x : E, φ x = 0 → x ^ (p ^ m) = x → x = 0) ∧ PermutesSet φ J) ∧
  (p = 2 →
    IsTwoToOneOn φ (Finset.univ.filter (fun x : E => x ^ (p ^ m) = x)) →
    PermutesSet φ J →
    cDiffUniformity Ffn c = 2)

/-- Corollary 2: u phi(x) + sum_i g(x^q - x)^{(q^n-1)/d_i} PcN and APcN criteria. -/
def claim_17 : Prop :=
  ∀ (p m n t dl : ℕ), Nat.Prime p → 0 < m → 0 < n →
  ∀ (ds : Fin t → ℕ),
  (∀ i, 1 ≤ ds i ∧ ds i ≤ p ^ m - 1 ∧ ds i ∣ p ^ m - 1) →
  ∀ (E : Type) [Field E] [Fintype E] [DecidableEq E],
  Fintype.card E = (p ^ m) ^ n →
  ∀ (u c : E), u ≠ 0 → u ^ (p ^ m) = u → c ^ (p ^ m) = c → c ≠ 1 →
  ∀ (coeff : Fin dl → E),
  (∀ i, coeff i ^ (p ^ m) = coeff i) →
  ∀ (g : Polynomial E),
  let φ := evalQPoly (p ^ m) coeff
  let J : Set E := Set.range (fun x : E => x ^ (p ^ m) - x)
  let Ffn : E → E := fun x =>
    u * φ x + ∑ i : Fin t, (g.eval (x ^ (p ^ m) - x)) ^ (((p ^ m) ^ n - 1) / ds i)
  (cDiffUniformity Ffn c = 1 ↔
    (∀ x : E, φ x = 0 → x ^ (p ^ m) = x → x = 0) ∧ PermutesSet φ J) ∧
  (p = 2 →
    IsTwoToOneOn φ (Finset.univ.filter (fun x : E => x ^ (p ^ m) = x)) →
    PermutesSet φ J →
    cDiffUniformity Ffn c = 2)

/-! ### Helper Layer A: Core Finite Field & Frobenius Lemmas -/

lemma charP_of_card_pow {F : Type*} [Field F] [Fintype F] {p m : ℕ}
    (hp : Nat.Prime p) (hm : 0 < m) (hcard : Fintype.card F = p ^ m) : CharP F p := by
  obtain ⟨r, hr_char, k, hr_prime, hk_card⟩ := FiniteField.card' F
  have heq : p ^ m = r ^ (k : ℕ) := hcard.symm.trans hk_card
  have hpr : p = r := by
    have h1 : p ∣ r ^ (k : ℕ) := heq ▸ dvd_pow_self p (Nat.ne_of_gt hm)
    exact (Nat.prime_dvd_prime_iff_eq hp hr_prime).mp (hp.dvd_of_dvd_pow h1)
  subst hpr
  exact hr_char

lemma pow_card_eq {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hcard : Fintype.card F = q) (x : F) : x ^ q = x := by
  rw [← hcard]
  exact FiniteField.pow_card x

lemma pow_card_sub_one_eq_one_of_ne_zero {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hcard : Fintype.card F = q) {x : F} (hx : x ≠ 0) : x ^ (q - 1) = 1 := by
  rw [← hcard]
  exact FiniteField.pow_card_sub_one_eq_one x hx

lemma add_pow_p_pow {F : Type*} [CommRing F] {p : ℕ} (hp : Nat.Prime p) [CharP F p]
    (k : ℕ) (x y : F) : (x + y) ^ (p ^ k) = x ^ (p ^ k) + y ^ (p ^ k) := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact add_pow_char_pow (R := F) (p := p) (n := k) (x := x) (y := y)

lemma sub_pow_p_pow {F : Type*} [CommRing F] {p : ℕ} (hp : Nat.Prime p) [CharP F p]
    (k : ℕ) (x y : F) : (x - y) ^ (p ^ k) = x ^ (p ^ k) - y ^ (p ^ k) := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact sub_pow_char_pow (R := F) (p := p) (n := k) (x := x) (y := y)

lemma sum_pow_p_pow {F : Type*} [CommRing F] {p : ℕ} (hp : Nat.Prime p) [CharP F p]
    {ι : Type*} (s : Finset ι) (f : ι → F) (k : ℕ) :
    (∑ i ∈ s, f i) ^ (p ^ k) = ∑ i ∈ s, (f i) ^ (p ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [zero_pow (pow_ne_zero k hp.ne_zero)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_p_pow hp, ih, Finset.sum_insert ha]

lemma sum_pow_q_pow {F : Type*} [CommRing F] {p : ℕ} (hp : Nat.Prime p) [CharP F p]
    {ι : Type*} (s : Finset ι) (f : ι → F) (m k : ℕ) :
    (∑ i ∈ s, f i) ^ ((p ^ m) ^ k) = ∑ i ∈ s, (f i) ^ ((p ^ m) ^ k) := by
  rw [← pow_mul]
  exact sum_pow_p_pow hp s f (m * k)

lemma char2_add_self {F : Type*} [CommRing F] [CharP F 2] (x : F) : x + x = 0 := by
  have h := CharTwo.add_self_eq_zero x
  exact h

lemma char2_sub_eq_add {F : Type*} [CommRing F] [CharP F 2] (x y : F) : x - y = x + y := by
  rw [sub_eq_add_neg, CharTwo.neg_eq]

lemma cDiffUniformity_le_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : F → F) (c : F) (k : ℕ) :
    cDiffUniformity f c ≤ k ↔ ∀ a b : F, cDiffCount f c a b ≤ k := by
  unfold cDiffUniformity
  simp only [Finset.sup_le_iff, Finset.mem_univ, forall_true_left, Prod.forall]

lemma cDiffUniformity_eq_one_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : F → F) (c : F) :
    cDiffUniformity f c = 1 ↔ ∀ a : F, Function.Bijective (fun x : F => f (x + a) - c * f x) := by
  constructor
  · intro h a
    have hle : ∀ b, cDiffCount f c a b ≤ 1 := fun b =>
      (cDiffUniformity_le_iff f c 1).mp (le_of_eq h) a b
    have hinj : Function.Injective (fun x : F => f (x + a) - c * f x) := by
      intro x y hxy
      have hsub : ({x, y} : Finset F) ⊆ Finset.univ.filter (fun z : F => f (z + a) - c * f z = f (y + a) - c * f y) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hz with rfl | rfl
        · exact hxy
        · rfl
      have hcard := (Finset.card_le_card hsub).trans (hle (f (y + a) - c * f y))
      by_contra hne
      rw [Finset.card_pair hne] at hcard
      omega
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩
  · intro hbij
    apply le_antisymm
    · rw [cDiffUniformity_le_iff]
      intro a b
      rw [cDiffCount, Finset.card_le_one]
      intro x hx y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact (hbij a).1 (hx.trans hy.symm)
    · have h1 : 1 ≤ cDiffCount f c 0 (f 0 - c * f 0) := by
        unfold cDiffCount
        refine Finset.card_pos.mpr ⟨0, ?_⟩
        simp
      have h2 : cDiffCount f c 0 (f 0 - c * f 0) ≤ cDiffUniformity f c := by
        unfold cDiffUniformity
        exact Finset.le_sup (f := fun ab : F × F => cDiffCount f c ab.1 ab.2) (Finset.mem_univ (0, f 0 - c * f 0))
      exact h1.trans h2

lemma cDiffUniformity_eq_two_of_twoToOne {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : F → F) (c : F)
    (h2 : ∀ a : F, IsTwoToOneOn (fun x : F => f (x + a) - c * f x) Finset.univ) :
    cDiffUniformity f c = 2 := by
  apply le_antisymm
  · rw [cDiffUniformity_le_iff]
    intro a b
    rcases h2 a b with h0 | h2'
    · rw [cDiffCount, h0]; omega
    · rw [cDiffCount, h2']
  · have hpos : 0 < cDiffCount f c 0 (f 0 - c * f 0) := by
      unfold cDiffCount
      exact Finset.card_pos.mpr ⟨0, by simp⟩
    rcases h2 0 (f 0 - c * f 0) with h0 | h2'
    · rw [cDiffCount, h0] at hpos; omega
    · have hle : cDiffCount f c 0 (f 0 - c * f 0) ≤ cDiffUniformity f c :=
        Finset.le_sup (f := fun ab : F × F => cDiffCount f c ab.1 ab.2) (Finset.mem_univ (0, f 0 - c * f 0))
      rw [cDiffCount, h2'] at hle
      exact hle

/-! ### Helper Layer B: Trace, Subfield, Linearized and q-Polynomial Lemmas -/

lemma absTrace_add {F : Type*} [CommRing F] {p m : ℕ} (hp : Nat.Prime p) [CharP F p] (x y : F) :
    absTrace p m (x + y) = absTrace p m x + absTrace p m y := by
  unfold absTrace
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact add_pow_p_pow hp j x y

lemma absTrace_pow_p {F : Type*} [Field F] [Fintype F] {p m : ℕ}
    (hp : Nat.Prime p) (hm : 0 < m) (hcard : Fintype.card F = p ^ m) (x : F) :
    absTrace p m (x ^ p) = absTrace p m x := by
  unfold absTrace
  have h1 : ∀ j, (x ^ p) ^ (p ^ j) = x ^ (p ^ (j + 1)) := fun j => by
    rw [← pow_mul, ← pow_succ']
  simp_rw [h1]
  cases m with
  | zero => omega
  | succ m' =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have htop : x ^ (p ^ (m' + 1)) = x ^ (p ^ 0) := by
      rw [pow_zero, pow_one, pow_card_eq hcard]
    rw [htop, add_comm]

lemma absTrace_pow_p_eq_self {F : Type*} [Field F] [Fintype F] {p m : ℕ}
    (hp : Nat.Prime p) (hm : 0 < m) (hcard : Fintype.card F = p ^ m) (x : F) :
    (absTrace p m x) ^ p = absTrace p m x := by
  haveI : CharP F p := charP_of_card_pow hp hm hcard
  have hpow : (absTrace p m x) ^ p = absTrace p m (x ^ p) := by
    unfold absTrace
    have := sum_pow_p_pow hp (Finset.range m) (fun j => x ^ (p ^ j)) 1
    rw [pow_one] at this
    rw [this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_mul x, ← pow_mul x, mul_comm]
  rw [hpow, absTrace_pow_p hp hm hcard]

lemma absTrace_char2_eq_zero_or_one {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hm : 0 < m) (hcard : Fintype.card F = 2 ^ m) (x : F) :
    absTrace 2 m x = 0 ∨ absTrace 2 m x = 1 := by
  have h := absTrace_pow_p_eq_self Nat.prime_two hm hcard x
  have hfac : absTrace 2 m x * (absTrace 2 m x - 1) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

lemma absTrace_char2_sq_add_self {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hm : 0 < m) (hcard : Fintype.card F = 2 ^ m) (x : F) :
    absTrace 2 m (x ^ 2 + x) = 0 := by
  haveI : CharP F 2 := charP_of_card_pow Nat.prime_two hm hcard
  rw [absTrace_add Nat.prime_two, absTrace_pow_p Nat.prime_two hm hcard, char2_add_self]

lemma absTrace_exists_ne_zero {F : Type*} [Field F] [Fintype F] {p m : ℕ}
    (hp : Nat.Prime p) (hm : 0 < m) (hcard : Fintype.card F = p ^ m) :
    ∃ x : F, absTrace p m x ≠ 0 := by
  classical
  by_contra hall
  push_neg at hall
  let P : Polynomial F := ∑ j ∈ Finset.range m, Polynomial.X ^ (p ^ j)
  have hdeg : P.natDegree ≤ p ^ (m - 1) := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun j hj => ?_
    rw [Finset.mem_range] at hj
    dsimp only [Function.comp_apply]
    rw [Polynomial.natDegree_X_pow]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc : P.coeff (p ^ (m - 1)) = 1 := by
      dsimp [P]
      have hcs : (∑ j ∈ Finset.range m, (Polynomial.X : Polynomial F) ^ (p ^ j)).coeff (p ^ (m - 1)) =
          ∑ j ∈ Finset.range m, ((Polynomial.X : Polynomial F) ^ (p ^ j)).coeff (p ^ (m - 1)) := by
        simpa [Polynomial.lcoeff_apply] using
          (map_sum (Polynomial.lcoeff F (p ^ (m - 1))) (fun j => (Polynomial.X : Polynomial F) ^ (p ^ j)) (Finset.range m))
      rw [hcs]
      have hm1 : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (Nat.sub_lt hm Nat.one_pos)
      rw [Finset.sum_eq_single (m - 1)]
      · simp
      · intro j _ hne
        rw [Polynomial.coeff_X_pow, if_neg]
        intro hpeq
        exact hne (Nat.pow_right_injective hp.two_le hpeq.symm)
      · intro hnot; exact absurd hm1 hnot
    rw [h0, Polynomial.coeff_zero] at hc
    exact zero_ne_one hc
  have hroots : ∀ x : F, x ∈ P.roots := by
    intro x
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    dsimp [P]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X]
    exact hall x
  have hle1 : Fintype.card F ≤ P.roots.card := by
    have hsub : (Finset.univ : Finset F).val ≤ P.roots :=
      (Multiset.le_iff_subset (Finset.univ : Finset F).nodup).mpr (fun x _ => hroots x)
    exact Multiset.card_le_card hsub
  have hle2 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  have hlt : p ^ (m - 1) < p ^ m := Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt hm Nat.one_pos)
  omega

lemma relTrace_add {E : Type*} [CommRing E] {p m n : ℕ} (hp : Nat.Prime p) [CharP E p] (x y : E) :
    relTrace (p ^ m) n (x + y) = relTrace (p ^ m) n x + relTrace (p ^ m) n y := by
  unfold relTrace
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_mul]
  exact add_pow_p_pow hp (m * j) x y

lemma relTrace_smul {E : Type*} [CommRing E] {q n : ℕ} {c : E} (hc : c ^ q = c) (x : E) :
    relTrace q n (c * x) = c * relTrace q n x := by
  have hcj : ∀ j : ℕ, c ^ (q ^ j) = c := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_mul, ih, hc]
  unfold relTrace
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, hcj]

lemma relTrace_pow_q {E : Type*} [Field E] [Fintype E] {p m n : ℕ}
    (hp : Nat.Prime p) (hm : 0 < m) (hn : 0 < n) (hcard : Fintype.card E = (p ^ m) ^ n) (x : E) :
    relTrace (p ^ m) n (x ^ (p ^ m)) = relTrace (p ^ m) n x := by
  unfold relTrace
  have h1 : ∀ j, (x ^ (p ^ m)) ^ ((p ^ m) ^ j) = x ^ ((p ^ m) ^ (j + 1)) := fun j => by
    rw [← pow_mul, ← pow_succ']
  simp_rw [h1]
  cases n with
  | zero => omega
  | succ n' =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have htop : x ^ ((p ^ m) ^ (n' + 1)) = x ^ ((p ^ m) ^ 0) := by
      rw [pow_zero, pow_one, pow_card_eq hcard]
    rw [htop, add_comm]

lemma relTrace_in_subfield {E : Type*} [Field E] [Fintype E] {p m n : ℕ}
    (hp : Nat.Prime p) (hm : 0 < m) (hn : 0 < n) (hcard : Fintype.card E = (p ^ m) ^ n) (x : E) :
    (relTrace (p ^ m) n x) ^ (p ^ m) = relTrace (p ^ m) n x := by
  haveI : CharP E p := charP_of_card_pow hp (Nat.mul_pos hm hn) (by rw [hcard, ← pow_mul])
  have hpow : (relTrace (p ^ m) n x) ^ (p ^ m) = relTrace (p ^ m) n (x ^ (p ^ m)) := by
    unfold relTrace
    rw [sum_pow_p_pow hp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_mul x, ← pow_mul x, mul_comm]
  rw [hpow, relTrace_pow_q hp hm hn hcard]

lemma relTrace_of_subfield {E : Type*} [CommRing E] {q n : ℕ} {x : E} (hx : x ^ q = x) :
    relTrace q n x = (n : E) * x := by
  unfold relTrace
  have hxj : ∀ j, x ^ (q ^ j) = x := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_mul, ih, hx]
  simp [hxj]

lemma relTrace_exists_ne_zero {E : Type*} [Field E] [Fintype E] {p m n : ℕ}
    (hp : Nat.Prime p) (hm : 0 < m) (hn : 0 < n) (hcard : Fintype.card E = (p ^ m) ^ n) :
    ∃ x : E, relTrace (p ^ m) n x ≠ 0 := by
  classical
  by_contra hall
  push_neg at hall
  let q := p ^ m
  have hq1 : 1 < q := Nat.one_lt_pow (Nat.ne_of_gt hm) hp.one_lt
  let P : Polynomial E := ∑ j ∈ Finset.range n, Polynomial.X ^ (q ^ j)
  have hdeg : P.natDegree ≤ q ^ (n - 1) := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun j hj => ?_
    rw [Finset.mem_range] at hj
    dsimp only [Function.comp_apply]
    rw [Polynomial.natDegree_X_pow]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc : P.coeff (q ^ (n - 1)) = 1 := by
      dsimp [P]
      have hcs : (∑ j ∈ Finset.range n, (Polynomial.X : Polynomial E) ^ (q ^ j)).coeff (q ^ (n - 1)) =
          ∑ j ∈ Finset.range n, ((Polynomial.X : Polynomial E) ^ (q ^ j)).coeff (q ^ (n - 1)) := by
        simpa [Polynomial.lcoeff_apply] using
          (map_sum (Polynomial.lcoeff E (q ^ (n - 1))) (fun j => (Polynomial.X : Polynomial E) ^ (q ^ j)) (Finset.range n))
      rw [hcs]
      have hn1 : n - 1 ∈ Finset.range n := Finset.mem_range.mpr (Nat.sub_lt hn Nat.one_pos)
      rw [Finset.sum_eq_single (n - 1)]
      · simp
      · intro j _ hne
        rw [Polynomial.coeff_X_pow, if_neg]
        intro hqeq
        exact hne (Nat.pow_right_injective (by omega : 2 ≤ q) hqeq.symm)
      · intro hnot; exact absurd hn1 hnot
    rw [h0, Polynomial.coeff_zero] at hc
    exact zero_ne_one hc
  have hroots : ∀ x : E, x ∈ P.roots := by
    intro x
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    dsimp [P]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X]
    exact hall x
  have hle1 : Fintype.card E ≤ P.roots.card := by
    have hsub : (Finset.univ : Finset E).val ≤ P.roots :=
      (Multiset.le_iff_subset (Finset.univ : Finset E).nodup).mpr (fun x _ => hroots x)
    exact Multiset.card_le_card hsub
  have hle2 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  have hlt : q ^ (n - 1) < q ^ n := Nat.pow_lt_pow_right hq1 (Nat.sub_lt hn Nat.one_pos)
  change Fintype.card E = q ^ n at hcard
  omega

lemma range_relTrace_eq_subfield {E : Type*} [Field E] [Fintype E] {p m n : ℕ}
    (hp : Nat.Prime p) (hm : 0 < m) (hn : 0 < n) (hcard : Fintype.card E = (p ^ m) ^ n) :
    Set.range (relTrace (p ^ m) n : E → E) = {y : E | y ^ (p ^ m) = y} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact relTrace_in_subfield hp hm hn hcard x
  · intro hy
    obtain ⟨x0, hx0⟩ := relTrace_exists_ne_zero hp hm hn hcard
    have ht0 := relTrace_in_subfield hp hm hn hcard x0
    have hc : (y / relTrace (p ^ m) n x0) ^ (p ^ m) = y / relTrace (p ^ m) n x0 := by
      rw [div_pow, hy, ht0]
    refine ⟨(y / relTrace (p ^ m) n x0) * x0, ?_⟩
    rw [relTrace_smul hc, div_mul_cancel₀ _ hx0]

lemma evalQPoly_add {E : Type*} [CommRing E] {p m d : ℕ} (hp : Nat.Prime p) [CharP E p]
    (coeff : Fin d → E) (x y : E) :
    evalQPoly (p ^ m) coeff (x + y) = evalQPoly (p ^ m) coeff x + evalQPoly (p ^ m) coeff y := by
  unfold evalQPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pow_mul, add_pow_p_pow hp, mul_add]

lemma evalQPoly_sub {E : Type*} [CommRing E] {p m d : ℕ} (hp : Nat.Prime p) [CharP E p]
    (coeff : Fin d → E) (x y : E) :
    evalQPoly (p ^ m) coeff (x - y) = evalQPoly (p ^ m) coeff x - evalQPoly (p ^ m) coeff y := by
  unfold evalQPoly
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pow_mul, sub_pow_p_pow hp, mul_sub]

lemma evalQPoly_zero {E : Type*} [CommRing E] {q d : ℕ} (hq : 0 < q) (coeff : Fin d → E) :
    evalQPoly q coeff 0 = 0 := by
  unfold evalQPoly
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [zero_pow (pow_ne_zero _ (Nat.ne_of_gt hq)), mul_zero]

lemma evalQPoly_smul {E : Type*} [CommRing E] {q d : ℕ} (coeff : Fin d → E)
    {c : E} (hc : c ^ q = c) (x : E) :
    evalQPoly q coeff (c * x) = c * evalQPoly q coeff x := by
  unfold evalQPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow]
  have hci : c ^ (q ^ (i : ℕ)) = c := by
    induction (i : ℕ) with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, hc]
  rw [hci]; ring

lemma evalQPoly_on_subfield {E : Type*} [CommRing E] {q d : ℕ} (coeff : Fin d → E)
    {x : E} (hx : x ^ q = x) :
    evalQPoly q coeff x = evalQPoly q coeff 1 * x := by
  have := evalQPoly_smul coeff hx 1
  rw [mul_one] at this
  rw [this, mul_comm]

lemma evalQPoly_comm {E : Type*} [CommRing E] {p m d1 d2 : ℕ} (hp : Nat.Prime p) [CharP E p]
    (c1 : Fin d1 → E) (c2 : Fin d2 → E)
    (hc1 : ∀ i, c1 i ^ (p ^ m) = c1 i) (hc2 : ∀ j, c2 j ^ (p ^ m) = c2 j) (x : E) :
    evalQPoly (p ^ m) c1 (evalQPoly (p ^ m) c2 x) = evalQPoly (p ^ m) c2 (evalQPoly (p ^ m) c1 x) := by
  have hpow : ∀ (a : E), a ^ (p ^ m) = a → ∀ k, a ^ ((p ^ m) ^ k) = a := fun a ha k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, ha]
  unfold evalQPoly
  calc ∑ i : Fin d1, c1 i * (∑ j : Fin d2, c2 j * x ^ (p ^ m) ^ (j : ℕ)) ^ (p ^ m) ^ (i : ℕ)
      = ∑ i : Fin d1, c1 i * ∑ j : Fin d2, (c2 j * x ^ (p ^ m) ^ (j : ℕ)) ^ (p ^ m) ^ (i : ℕ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sum_pow_q_pow hp]
    _ = ∑ i : Fin d1, ∑ j : Fin d2, c1 i * c2 j * x ^ ((p ^ m) ^ ((i : ℕ) + (j : ℕ))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_pow, hpow (c2 j) (hc2 j) i, ← pow_mul x, ← pow_add, add_comm (j : ℕ) (i : ℕ)]
          ring
    _ = ∑ j : Fin d2, ∑ i : Fin d1, c2 j * c1 i * x ^ ((p ^ m) ^ ((j : ℕ) + (i : ℕ))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          rw [add_comm (i : ℕ) (j : ℕ)]; ring
    _ = ∑ j : Fin d2, c2 j * ∑ i : Fin d1, (c1 i * x ^ (p ^ m) ^ (i : ℕ)) ^ (p ^ m) ^ (j : ℕ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_pow, hpow (c1 i) (hc1 i) j, ← pow_mul x, ← pow_add, add_comm (i : ℕ) (j : ℕ)]
          ring
    _ = ∑ j : Fin d2, c2 j * (∑ i : Fin d1, c1 i * x ^ (p ^ m) ^ (i : ℕ)) ^ (p ^ m) ^ (j : ℕ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sum_pow_q_pow hp]

lemma relTrace_eq_evalQPoly {E : Type*} [CommRing E] (q n : ℕ) (x : E) :
    relTrace q n x = evalQPoly q (fun _ : Fin n => (1 : E)) x := by
  unfold relTrace evalQPoly
  rw [Fin.sum_univ_eq_sum_range (fun j => (1 : E) * x ^ (q ^ j)) n]
  simp

lemma frob_sub_eq_evalQPoly {E : Type*} [CommRing E] (q : ℕ) (x : E) :
    x ^ q - x = evalQPoly q (fun i : Fin 2 => if (i : ℕ) = 0 then (-1 : E) else 1) x := by
  unfold evalQPoly
  rw [Fin.sum_univ_two]
  simp [sub_eq_add_neg, add_comm]

/-! ### Helper Layer C: Explicit Finite Fields F4 and F25 for Refutations -/

structure F4 where
  a : ZMod 2
  b : ZMod 2
  deriving DecidableEq

def F4.equivProd : F4 ≃ ZMod 2 × ZMod 2 where
  toFun x := (x.a, x.b)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

instance : Fintype F4 := Fintype.ofEquiv (ZMod 2 × ZMod 2) F4.equivProd.symm

instance : Zero F4 := ⟨⟨0, 0⟩⟩
instance : One F4 := ⟨⟨1, 0⟩⟩
instance : Add F4 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg F4 := ⟨fun x => x⟩
instance : Mul F4 := ⟨fun x y => ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩⟩
instance : Inv F4 := ⟨fun x =>
  if x = ⟨0, 0⟩ then ⟨0, 0⟩
  else if x = ⟨1, 0⟩ then ⟨1, 0⟩
  else if x = ⟨0, 1⟩ then ⟨1, 1⟩
  else ⟨0, 1⟩⟩

instance : Field F4 :=
  Field.ofMinimalAxioms F4
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    ⟨⟨0, 0⟩, ⟨1, 0⟩, by decide⟩

structure F25 where
  a : ZMod 5
  b : ZMod 5
  deriving DecidableEq

def F25.equivProd : F25 ≃ ZMod 5 × ZMod 5 where
  toFun x := (x.a, x.b)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

instance : Fintype F25 := Fintype.ofEquiv (ZMod 5 × ZMod 5) F25.equivProd.symm

instance : Zero F25 := ⟨⟨0, 0⟩⟩
instance : One F25 := ⟨⟨1, 0⟩⟩
instance : Add F25 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg F25 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Mul F25 := ⟨fun x y => ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩⟩
def F25.invFun (x : F25) : F25 :=
  let d := x.a * x.a - 2 * x.b * x.b
  let di : ZMod 5 := if d = 0 then 0 else if d = 1 then 1 else if d = 2 then 3 else if d = 3 then 2 else 4
  ⟨x.a * di, (-x.b) * di⟩

instance : Inv F25 := ⟨F25.invFun⟩

lemma F25.ext_iff {x y : F25} : x = y ↔ x.a = y.a ∧ x.b = y.b := by
  cases x; cases y; simp

instance : Field F25 :=
  Field.ofMinimalAxioms F25
    (fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => by
      change (⟨a1 + a2 + a3, b1 + b2 + b3⟩ : F25) = ⟨a1 + (a2 + a3), b1 + (b2 + b3)⟩
      rw [F25.ext_iff]; exact ⟨by ring, by ring⟩)
    (fun ⟨a1, b1⟩ => by
      change (⟨0 + a1, 0 + b1⟩ : F25) = ⟨a1, b1⟩
      rw [F25.ext_iff]; exact ⟨by ring, by ring⟩)
    (fun ⟨a1, b1⟩ => by
      change (⟨-a1 + a1, -b1 + b1⟩ : F25) = ⟨0, 0⟩
      rw [F25.ext_iff]; exact ⟨by ring, by ring⟩)
    (fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => by
      change (⟨(a1 * a2 + 2 * b1 * b2) * a3 + 2 * (a1 * b2 + b1 * a2) * b3,
               (a1 * a2 + 2 * b1 * b2) * b3 + (a1 * b2 + b1 * a2) * a3⟩ : F25) =
             ⟨a1 * (a2 * a3 + 2 * b2 * b3) + 2 * b1 * (a2 * b3 + b2 * a3),
              a1 * (a2 * b3 + b2 * a3) + b1 * (a2 * a3 + 2 * b2 * b3)⟩
      rw [F25.ext_iff]; exact ⟨by ring, by ring⟩)
    (fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
      change (⟨a1 * a2 + 2 * b1 * b2, a1 * b2 + b1 * a2⟩ : F25) =
             ⟨a2 * a1 + 2 * b2 * b1, a2 * b1 + b2 * a1⟩
      rw [F25.ext_iff]; exact ⟨by ring, by ring⟩)
    (fun ⟨a1, b1⟩ => by
      change (⟨1 * a1 + 2 * 0 * b1, 1 * b1 + 0 * a1⟩ : F25) = ⟨a1, b1⟩
      rw [F25.ext_iff]; exact ⟨by ring, by ring⟩)
    (by decide)
    (by decide)
    (fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => by
      change (⟨a1 * (a2 + a3) + 2 * b1 * (b2 + b3), a1 * (b2 + b3) + b1 * (a2 + a3)⟩ : F25) =
             ⟨(a1 * a2 + 2 * b1 * b2) + (a1 * a3 + 2 * b1 * b3),
              (a1 * b2 + b1 * a2) + (a1 * b3 + b1 * a3)⟩
      rw [F25.ext_iff]; exact ⟨by ring, by ring⟩)
    ⟨⟨0, 0⟩, ⟨1, 0⟩, by decide⟩

lemma pow_div_in_subfield {E : Type*} [Field E] [Fintype E] {q n d : ℕ}
    (hq : 1 < q) (hn : 0 < n) (hd : 0 < d) (hdvd : d ∣ q - 1)
    (hcard : Fintype.card E = q ^ n) (y : E) :
    (y ^ ((q ^ n - 1) / d)) ^ q = y ^ ((q ^ n - 1) / d) := by
  have hqn1 : q - 1 ∣ q ^ n - 1 := Nat.sub_one_dvd_pow_sub_one q n
  have hd_qn : d ∣ q ^ n - 1 := dvd_trans hdvd hqn1
  have hqle : q - 1 ≤ q ^ n - 1 := Nat.sub_le_sub_right (Nat.le_self_pow (Nat.ne_of_gt hn) q) 1
  have hd_le : d ≤ q ^ n - 1 := (Nat.le_of_dvd (by omega) hdvd).trans hqle
  have hdiv_pos : 0 < (q ^ n - 1) / d := Nat.div_pos hd_le hd
  by_cases hy : y = 0
  · subst hy
    rw [zero_pow (Nat.ne_of_gt hdiv_pos), zero_pow (by omega)]
  · have hq1 : q = (q - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    have hmul_eq : (q ^ n - 1) / d * (q - 1) = (q ^ n - 1) * ((q - 1) / d) := by
      have h1 := Nat.div_mul_cancel hd_qn
      have h2 := Nat.div_mul_cancel hdvd
      have h3 : ((q ^ n - 1) / d * (q - 1)) * d = ((q ^ n - 1) * ((q - 1) / d)) * d := by
        calc ((q ^ n - 1) / d * (q - 1)) * d
            = ((q ^ n - 1) / d * d) * (q - 1) := by ring
          _ = (q ^ n - 1) * (q - 1) := by rw [h1]
          _ = (q ^ n - 1) * ((q - 1) / d * d) := by rw [h2]
          _ = ((q ^ n - 1) * ((q - 1) / d)) * d := by ring
      exact Nat.eq_of_mul_eq_mul_right hd h3
    calc (y ^ ((q ^ n - 1) / d)) ^ q
        = (y ^ ((q ^ n - 1) / d)) ^ ((q - 1) + 1) := by rw [← hq1]
      _ = (y ^ ((q ^ n - 1) / d)) ^ (q - 1) * y ^ ((q ^ n - 1) / d) := by rw [pow_succ]
      _ = y ^ ((q ^ n - 1) / d * (q - 1)) * y ^ ((q ^ n - 1) / d) := by rw [← pow_mul]
      _ = y ^ ((q ^ n - 1) * ((q - 1) / d)) * y ^ ((q ^ n - 1) / d) := by rw [hmul_eq]
      _ = (y ^ (q ^ n - 1)) ^ ((q - 1) / d) * y ^ ((q ^ n - 1) / d) := by rw [pow_mul]
      _ = 1 ^ ((q - 1) / d) * y ^ ((q ^ n - 1) / d) := by rw [pow_card_sub_one_eq_one_of_ne_zero hcard hy]
      _ = y ^ ((q ^ n - 1) / d) := by rw [one_pow, one_mul]

theorem prove_claim_1 : claim_1 := by
  intro m hm F _ _ _ hcard a b ha
  haveI : CharP F 2 := charP_of_card_pow Nat.prime_two hm hcard
  have hbij_card :
      (Finset.univ.filter (fun x : F => x ^ 2 + a * x + b = 0)).card =
      (Finset.univ.filter (fun y : F => y ^ 2 + y = b / a ^ 2)).card := by
    refine Finset.card_bij (fun x _ => x / a) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
      have h1 : (x / a) ^ 2 + x / a - b / a ^ 2 = (x ^ 2 + a * x - b) / a ^ 2 := by
        field_simp
      rw [char2_sub_eq_add] at h1
      have h2 : (x / a) ^ 2 + x / a + b / a ^ 2 = 0 := by
        rw [h1, char2_sub_eq_add, hx, zero_div]
      calc (x / a) ^ 2 + x / a
          = ((x / a) ^ 2 + x / a + b / a ^ 2) + b / a ^ 2 := by
              rw [add_assoc, char2_add_self, add_zero]
        _ = b / a ^ 2 := by rw [h2, zero_add]
    · intro x1 _ x2 _ h
      exact (div_left_inj' ha).mp h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨a * y, ?_, mul_div_cancel_left₀ y ha⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
      have h1 : (a * y) ^ 2 + a * (a * y) = a ^ 2 * (y ^ 2 + y) := by ring
      rw [h1, hy, mul_div_cancel₀ _ ha2, char2_add_self]
  rw [hbij_card]
  let g : F → F := fun y => y ^ 2 + y
  have hfiber : ∀ z : F,
      (Finset.univ.filter (fun y : F => g y = z)).card = 2 ↔ z ∈ Finset.univ.image g := by
    intro z
    constructor
    · intro hc
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun y : F => g y = z)).card)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact Finset.mem_image.mpr ⟨y, Finset.mem_univ y, hy⟩
    · intro hz
      obtain ⟨y0, _, rfl⟩ := Finset.mem_image.mp hz
      have hset : Finset.univ.filter (fun y : F => g y = g y0) = {y0, y0 + 1} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, g]
        constructor
        · intro hy
          have h0 : (y - y0) * (y - y0 - 1) = 0 := by
            have hd : (y ^ 2 + y) - (y0 ^ 2 + y0) = 0 := sub_eq_zero.mpr hy
            have hfac : (y - y0) * (y - y0 - 1) = (y ^ 2 + y) - (y0 ^ 2 + y0) - 2 * y0 * (y - y0) - 2 * (y - y0) := by ring
            have h20 : (2 : F) = 0 := CharP.cast_eq_zero F 2
            rw [h20] at hfac
            simpa [hd] using hfac
          rcases mul_eq_zero.mp h0 with h1 | h2
          · exact Or.inl (sub_eq_zero.mp h1)
          · right
            have h3 : y - y0 = 1 := sub_eq_zero.mp h2
            calc y = (y - y0) + y0 := (sub_add_cancel y y0).symm
              _ = 1 + y0 := by rw [h3]
              _ = y0 + 1 := add_comm _ _
        · rintro (rfl | rfl)
          · rfl
          · have h20 : (2 : F) = 0 := CharP.cast_eq_zero F 2
            calc (y0 + 1) ^ 2 + (y0 + 1) = y0 ^ 2 + y0 + 2 * y0 + 2 := by ring
              _ = y0 ^ 2 + y0 := by rw [h20]; ring
      rw [hset, Finset.card_pair]
      intro heq
      have h10 : (1 : F) = 0 := by
        have := congrArg (fun t => t - y0) heq
        simpa using this.symm
      exact one_ne_zero h10
  have himg_sub : Finset.univ.image g ⊆ Finset.univ.filter (fun z : F => absTrace 2 m z = 0) := by
    intro z hz
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
    exact absTrace_char2_sq_add_self hm hcard y
  have himg_card : 2 * (Finset.univ.image g).card = Fintype.card F := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := g) (s := (Finset.univ : Finset F))
      (t := Finset.univ.image g) (fun x _ => Finset.mem_image_of_mem g (Finset.mem_univ x))
    have hconst : ∀ z ∈ Finset.univ.image g, (Finset.univ.filter (fun y : F => g y = z)).card = 2 :=
      fun z hz => (hfiber z).mpr hz
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
    exact hsum.symm
  have hker_card : 2 * (Finset.univ.filter (fun z : F => absTrace 2 m z = 0)).card = Fintype.card F := by
    obtain ⟨x0, hx0⟩ := absTrace_exists_ne_zero Nat.prime_two hm hcard
    have hx0_one : absTrace 2 m x0 = 1 :=
      (absTrace_char2_eq_zero_or_one hm hcard x0).resolve_left hx0
    have hcomp :
        (Finset.univ.filter (fun z : F => absTrace 2 m z = 0)).card =
        (Finset.univ.filter (fun z : F => absTrace 2 m z ≠ 0)).card := by
      refine Finset.card_bij (fun z _ => z + x0) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rw [absTrace_add Nat.prime_two, hz, zero_add, hx0_one]
        exact one_ne_zero
      · intro z1 _ z2 _ h
        exact add_right_cancel h
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hw1 : absTrace 2 m w = 1 := (absTrace_char2_eq_zero_or_one hm hcard w).resolve_left hw
        refine ⟨w + x0, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [absTrace_add Nat.prime_two, hw1, hx0_one, char2_add_self]
        · rw [add_assoc, char2_add_self, add_zero]
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
      (fun z : F => absTrace 2 m z = 0)
    rw [← hcomp] at htot
    change _ + _ = Fintype.card F at htot
    omega
  have himg_eq : Finset.univ.image g = Finset.univ.filter (fun z : F => absTrace 2 m z = 0) :=
    Finset.eq_of_subset_of_card_le himg_sub (by omega)
  rw [hfiber, himg_eq]
  simp

lemma card_le_two_of_two_buckets {α : Type*} [DecidableEq α] (S : Finset α) (P : α → Prop)
    [DecidablePred P]
    (h1 : ∀ x ∈ S, ∀ y ∈ S, P x → P y → x = y)
    (h2 : ∀ x ∈ S, ∀ y ∈ S, ¬ P x → ¬ P y → x = y) : S.card ≤ 2 := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) P
  have hc1 : (S.filter P).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [Finset.mem_filter] at hx hy
    exact h1 x hx.1 y hy.1 hx.2 hy.2
  have hc2 : (S.filter (fun x => ¬ P x)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [Finset.mem_filter] at hx hy
    exact h2 x hx.1 y hy.1 hx.2 hy.2
  omega

lemma claim_2_sol_formulas {F : Type*} [Field F] {D0 : Set F} {Ffn : F → F} {α β c l a b : F}
    (hα_ne : α ≠ 0) (hβ_ne : β ≠ 0) (hδ_ne : 1 - c ≠ 0)
    (hden1_ne : (1 - c) * α - l ≠ 0) (hden2_ne : (1 - c) * β + l ≠ 0)
    (hl_eq : α - β = l)
    (hF_D0 : ∀ {x : F}, x ∈ D0 → Ffn x = α * x)
    (hF_notD0 : ∀ {x : F}, x ≠ 0 → x ∉ D0 → Ffn x = β * x)
    {x : F} (hx0 : x ≠ 0) (hxa0 : x + a ≠ 0) (hsol : Ffn (x + a) - c * Ffn x = b) :
    (x ∈ D0 → x + a ∈ D0 → x = (b - a * α) / ((1 - c) * α) ∧ x + a = (b - a * c * α) / ((1 - c) * α)) ∧
    (x ∈ D0 → x + a ∉ D0 → x = (b - a * β) / ((1 - c) * α - l) ∧ x + a = (b - a * c * α) / ((1 - c) * α - l)) ∧
    (x ∉ D0 → x + a ∈ D0 → x = (b - a * α) / ((1 - c) * β + l) ∧ x + a = (b - a * c * β) / ((1 - c) * β + l)) ∧
    (x ∉ D0 → x + a ∉ D0 → x = (b - a * β) / ((1 - c) * β) ∧ x + a = (b - a * c * β) / ((1 - c) * β)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hxD hxaD
    rw [hF_D0 hxaD, hF_D0 hxD] at hsol
    exact ⟨eq_div_of_mul_eq (mul_ne_zero hδ_ne hα_ne) (by linear_combination hsol),
           eq_div_of_mul_eq (mul_ne_zero hδ_ne hα_ne) (by linear_combination hsol)⟩
  · intro hxD hxaN
    rw [hF_notD0 hxa0 hxaN, hF_D0 hxD] at hsol
    exact ⟨eq_div_of_mul_eq hden1_ne (by linear_combination hsol + x * hl_eq),
           eq_div_of_mul_eq hden1_ne (by linear_combination hsol + (x + a) * hl_eq)⟩
  · intro hxN hxaD
    rw [hF_D0 hxaD, hF_notD0 hx0 hxN] at hsol
    exact ⟨eq_div_of_mul_eq hden2_ne (by linear_combination hsol - x * hl_eq),
           eq_div_of_mul_eq hden2_ne (by linear_combination hsol - (x + a) * hl_eq)⟩
  · intro hxN hxaN
    rw [hF_notD0 hxa0 hxaN, hF_notD0 hx0 hxN] at hsol
    exact ⟨eq_div_of_mul_eq (mul_ne_zero hδ_ne hβ_ne) (by linear_combination hsol),
           eq_div_of_mul_eq (mul_ne_zero hδ_ne hβ_ne) (by linear_combination hsol)⟩

lemma claim_2_branch1_count {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {D0 : Set F} {Ffn : F → F} {α β c l a b : F}
    (ha0 : a ≠ 0) (hα_ne : α ≠ 0) (hβ_ne : β ≠ 0) (hδ_ne : 1 - c ≠ 0)
    (hden1_ne : (1 - c) * α - l ≠ 0) (hden2_ne : (1 - c) * β + l ≠ 0)
    (hl_eq : α - β = l)
    (hD0_ne : ∀ {x : F}, x ∈ D0 → x ≠ 0)
    (hD0_mul : ∀ {x y : F}, x ∈ D0 → y ∈ D0 → x * y ∈ D0)
    (hD0_div : ∀ {x y : F}, x ∈ D0 → y ∈ D0 → x / y ∈ D0)
    (hD0_one : (1 : F) ∈ D0)
    (hD0_div_not : ∀ {x y : F}, x ∈ D0 → y ≠ 0 → y ∉ D0 → x / y ∉ D0)
    (hF_zero : Ffn 0 = 0)
    (hF_D0 : ∀ {x : F}, x ∈ D0 → Ffn x = α * x)
    (hF_notD0 : ∀ {x : F}, x ≠ 0 → x ∉ D0 → Ffn x = β * x)
    (hnot_both : ¬ (Ffn (0 + a) - c * Ffn 0 = b ∧ Ffn ((-a) + a) - c * Ffn (-a) = b))
    (hB1 : ((1 - c) * α - l) / ((1 - c) * α) ∈ D0)
    (hB2 : ((1 - c) * β + l) / ((1 - c) * β) ∈ D0) :
    (Finset.univ.filter (fun x : F => Ffn (x + a) - c * Ffn x = b)).card ≤ 2 := by
  classical
  let S := Finset.univ.filter (fun x : F => Ffn (x + a) - c * Ffn x = b)
  change S.card ≤ 2
  have hD0_le1 : ∀ x1 ∈ S, ∀ x2 ∈ S, x1 ∈ D0 → x2 ∈ D0 → x1 = x2 := by
    intro x1 hx1 x2 hx2 h1D h2D
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    by_cases h1a : x1 + a = 0
    · by_cases h2a : x2 + a = 0
      · exact (eq_neg_of_add_eq_zero_left h1a).trans (eq_neg_of_add_eq_zero_left h2a).symm
      · exfalso
        have hb : b = a * c * α := by
          rw [h1a, hF_zero, zero_sub, hF_D0 h1D, eq_neg_of_add_eq_zero_left h1a] at hx1
          linear_combination -hx1
        have hf := claim_2_sol_formulas hα_ne hβ_ne hδ_ne hden1_ne hden2_ne hl_eq hF_D0 hF_notD0 (hD0_ne h2D) h2a hx2
        by_cases h2aD : x2 + a ∈ D0
        · have hv := (hf.1 h2D h2aD).2; rw [hb, sub_self, zero_div] at hv; exact h2a hv
        · have hv := (hf.2.1 h2D h2aD).2; rw [hb, sub_self, zero_div] at hv; exact h2a hv
    · by_cases h2a : x2 + a = 0
      · exfalso
        have hb : b = a * c * α := by
          rw [h2a, hF_zero, zero_sub, hF_D0 h2D, eq_neg_of_add_eq_zero_left h2a] at hx2
          linear_combination -hx2
        have hf := claim_2_sol_formulas hα_ne hβ_ne hδ_ne hden1_ne hden2_ne hl_eq hF_D0 hF_notD0 (hD0_ne h1D) h1a hx1
        by_cases h1aD : x1 + a ∈ D0
        · have hv := (hf.1 h1D h1aD).2; rw [hb, sub_self, zero_div] at hv; exact h1a hv
        · have hv := (hf.2.1 h1D h1aD).2; rw [hb, sub_self, zero_div] at hv; exact h1a hv
      · have hf1 := claim_2_sol_formulas hα_ne hβ_ne hδ_ne hden1_ne hden2_ne hl_eq hF_D0 hF_notD0 (hD0_ne h1D) h1a hx1
        have hf2 := claim_2_sol_formulas hα_ne hβ_ne hδ_ne hden1_ne hden2_ne hl_eq hF_D0 hF_notD0 (hD0_ne h2D) h2a hx2
        by_cases h1aD : x1 + a ∈ D0 <;> by_cases h2aD : x2 + a ∈ D0
        · exact (hf1.1 h1D h1aD).1.trans (hf2.1 h2D h2aD).1.symm
        · exfalso
          have h1v := (hf1.1 h1D h1aD).2
          have h2v := (hf2.2.1 h2D h2aD).2
          have hnum : b - a * c * α ≠ 0 := fun h => h1a (by rw [h1v, h, zero_div])
          have hrat : (x1 + a) / (x2 + a) = ((1 - c) * α - l) / ((1 - c) * α) := by
            rw [h1v, h2v]; field_simp
          exact hD0_div_not h1aD h2a h2aD (hrat ▸ hB1)
        · exfalso
          have h1v := (hf1.2.1 h1D h1aD).2
          have h2v := (hf2.1 h2D h2aD).2
          have hnum : b - a * c * α ≠ 0 := fun h => h2a (by rw [h2v, h, zero_div])
          have hrat : (x2 + a) / (x1 + a) = ((1 - c) * α - l) / ((1 - c) * α) := by
            rw [h1v, h2v]; field_simp
          exact hD0_div_not h2aD h1a h1aD (hrat ▸ hB1)
        · exact (hf1.2.1 h1D h1aD).1.trans (hf2.2.1 h2D h2aD).1.symm
  have hN0_le1 : ∀ x1 ∈ S, ∀ x2 ∈ S, x1 ≠ 0 → x1 ∉ D0 → x2 ≠ 0 → x2 ∉ D0 → x1 = x2 := by
    intro x1 hx1 x2 hx2 hx10 h1N hx20 h2N
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    by_cases h1a : x1 + a = 0
    · by_cases h2a : x2 + a = 0
      · exact (eq_neg_of_add_eq_zero_left h1a).trans (eq_neg_of_add_eq_zero_left h2a).symm
      · exfalso
        have hb : b = a * c * β := by
          rw [h1a, hF_zero, zero_sub, hF_notD0 hx10 h1N, eq_neg_of_add_eq_zero_left h1a] at hx1
          linear_combination -hx1
        have hf := claim_2_sol_formulas hα_ne hβ_ne hδ_ne hden1_ne hden2_ne hl_eq hF_D0 hF_notD0 hx20 h2a hx2
        by_cases h2aD : x2 + a ∈ D0
        · have hv := (hf.2.2.1 h2N h2aD).2; rw [hb, sub_self, zero_div] at hv; exact h2a hv
        · have hv := (hf.2.2.2 h2N h2aD).2; rw [hb, sub_self, zero_div] at hv; exact h2a hv
    · by_cases h2a : x2 + a = 0
      · exfalso
        have hb : b = a * c * β := by
          rw [h2a, hF_zero, zero_sub, hF_notD0 hx20 h2N, eq_neg_of_add_eq_zero_left h2a] at hx2
          linear_combination -hx2
        have hf := claim_2_sol_formulas hα_ne hβ_ne hδ_ne hden1_ne hden2_ne hl_eq hF_D0 hF_notD0 hx10 h1a hx1
        by_cases h1aD : x1 + a ∈ D0
        · have hv := (hf.2.2.1 h1N h1aD).2; rw [hb, sub_self, zero_div] at hv; exact h1a hv
        · have hv := (hf.2.2.2 h1N h1aD).2; rw [hb, sub_self, zero_div] at hv; exact h1a hv
      · have hf1 := claim_2_sol_formulas hα_ne hβ_ne hδ_ne hden1_ne hden2_ne hl_eq hF_D0 hF_notD0 hx10 h1a hx1
        have hf2 := claim_2_sol_formulas hα_ne hβ_ne hδ_ne hden1_ne hden2_ne hl_eq hF_D0 hF_notD0 hx20 h2a hx2
        have hB2_inv : ((1 - c) * β) / ((1 - c) * β + l) ∈ D0 := by
          have heq : ((1 - c) * β) / ((1 - c) * β + l) = 1 / (((1 - c) * β + l) / ((1 - c) * β)) := by
            field_simp
          rw [heq]; exact hD0_div hD0_one hB2
        by_cases h1aD : x1 + a ∈ D0 <;> by_cases h2aD : x2 + a ∈ D0
        · exact (hf1.2.2.1 h1N h1aD).1.trans (hf2.2.2.1 h2N h2aD).1.symm
        · exfalso
          have h1v := (hf1.2.2.1 h1N h1aD).2
          have h2v := (hf2.2.2.2 h2N h2aD).2
          have hnum : b - a * c * β ≠ 0 := fun h => h1a (by rw [h1v, h, zero_div])
          have hrat : (x1 + a) / (x2 + a) = ((1 - c) * β) / ((1 - c) * β + l) := by
            rw [h1v, h2v]; field_simp
          exact hD0_div_not h1aD h2a h2aD (hrat ▸ hB2_inv)
        · exfalso
          have h1v := (hf1.2.2.2 h1N h1aD).2
          have h2v := (hf2.2.2.1 h2N h2aD).2
          have hnum : b - a * c * β ≠ 0 := fun h => h2a (by rw [h2v, h, zero_div])
          have hrat : (x2 + a) / (x1 + a) = ((1 - c) * β) / ((1 - c) * β + l) := by
            rw [h1v, h2v]; field_simp
          exact hD0_div_not h2aD h1a h1aD (hrat ▸ hB2_inv)
        · exact (hf1.2.2.2 h1N h1aD).1.trans (hf2.2.2.2 h2N h2aD).1.symm
  by_cases h0S : (0 : F) ∈ S
  · have h0eq : Ffn a = b := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, zero_add, hF_zero, mul_zero, sub_zero] at h0S
      exact h0S
    have h0S' : Ffn (0 + a) - c * Ffn 0 = b := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h0S; exact h0S
    refine card_le_two_of_two_buckets S (fun x => x = 0) (fun _ _ _ _ h1 h2 => h1.trans h2.symm) ?_
    intro x1 hx1 x2 hx2 hx10 hx20
    by_cases haD : a ∈ D0
    · have hkillD : ∀ x ∈ S, x ∉ D0 := by
        intro x hxS hxD
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxS
        have hxa0 : x + a ≠ 0 := fun h => hnot_both ⟨h0S', by rwa [← eq_neg_of_add_eq_zero_left h]⟩
        have hb : b = a * α := by rw [← h0eq, hF_D0 haD]; ring
        have hf := claim_2_sol_formulas hα_ne hβ_ne hδ_ne hden1_ne hden2_ne hl_eq hF_D0 hF_notD0 (hD0_ne hxD) hxa0 hxS
        by_cases hxaD : x + a ∈ D0
        · have hv := (hf.1 hxD hxaD).1; rw [hb, sub_self, zero_div] at hv; exact hD0_ne hxD hv
        · apply hxaD
          have hv := (hf.2.1 hxD hxaD).2
          have heq : x + a = a / (((1 - c) * α - l) / ((1 - c) * α)) := by
            rw [hv, hb, div_div_eq_mul_div]; congr 1; ring
          rw [heq]; exact hD0_div haD hB1
      exact hN0_le1 x1 hx1 x2 hx2 hx10 (hkillD x1 hx1) hx20 (hkillD x2 hx2)
    · have hkillN : ∀ x ∈ S, x ≠ 0 → x ∈ D0 := by
        intro x hxS hx0
        by_contra hxN
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxS
        have hxa0 : x + a ≠ 0 := fun h => hnot_both ⟨h0S', by rwa [← eq_neg_of_add_eq_zero_left h]⟩
        have hb : b = a * β := by rw [← h0eq, hF_notD0 ha0 haD]; ring
        have hf := claim_2_sol_formulas hα_ne hβ_ne hδ_ne hden1_ne hden2_ne hl_eq hF_D0 hF_notD0 hx0 hxa0 hxS
        by_cases hxaD : x + a ∈ D0
        · have hv := (hf.2.2.1 hxN hxaD).2
          have heq : a = (x + a) * (((1 - c) * β + l) / ((1 - c) * β)) := by
            rw [hv, hb, div_mul_div_cancel₀ hden2_ne,
              show a * β - a * c * β = a * ((1 - c) * β) by ring,
              mul_div_cancel_right₀ _ (mul_ne_zero hδ_ne hβ_ne)]
          exact haD (heq ▸ hD0_mul hxaD hB2)
        · have hv := (hf.2.2.2 hxN hxaD).1; rw [hb, sub_self, zero_div] at hv; exact hx0 hv
      exact hD0_le1 x1 hx1 x2 hx2 (hkillN x1 hx1 hx10) (hkillN x2 hx2 hx20)
  · refine card_le_two_of_two_buckets S (fun x => x ∈ D0) hD0_le1 ?_
    intro x1 hx1 x2 hx2 h1N h2N
    exact hN0_le1 x1 hx1 x2 hx2 (fun h => h0S (h ▸ hx1)) h1N (fun h => h0S (h ▸ hx2)) h2N

lemma claim_2_branch2_count {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {D0 : Set F} {Ffn : F → F} {α β c l a b : F}
    (ha0 : a ≠ 0) (hα_ne : α ≠ 0) (hβ_ne : β ≠ 0) (hδ_ne : 1 - c ≠ 0)
    (hden1_ne : (1 - c) * α - l ≠ 0) (hden2_ne : (1 - c) * β + l ≠ 0)
    (hl_eq : α - β = l)
    (hD0_ne : ∀ {x : F}, x ∈ D0 → x ≠ 0)
    (hD0_mul : ∀ {x y : F}, x ∈ D0 → y ∈ D0 → x * y ∈ D0)
    (hD0_div : ∀ {x y : F}, x ∈ D0 → y ∈ D0 → x / y ∈ D0)
    (hD0_one : (1 : F) ∈ D0)
    (hD0_div_not : ∀ {x y : F}, x ∈ D0 → y ≠ 0 → y ∉ D0 → x / y ∉ D0)
    (hF_zero : Ffn 0 = 0)
    (hF_D0 : ∀ {x : F}, x ∈ D0 → Ffn x = α * x)
    (hF_notD0 : ∀ {x : F}, x ≠ 0 → x ∉ D0 → Ffn x = β * x)
    (hnot_both : ¬ (Ffn (0 + a) - c * Ffn 0 = b ∧ Ffn ((-a) + a) - c * Ffn (-a) = b))
    (hB1 : ((1 - c) * β + l) / ((1 - c) * α) ∈ D0)
    (hB2 : ((1 - c) * α - l) / ((1 - c) * β) ∈ D0) :
    (Finset.univ.filter (fun x : F => Ffn (x + a) - c * Ffn x = b)).card ≤ 2 := by
  classical
  let S := Finset.univ.filter (fun x : F => Ffn (x + a) - c * Ffn x = b)
  change S.card ≤ 2
  have hD0_le1 : ∀ x1 ∈ S, ∀ x2 ∈ S, x1 + a ∈ D0 → x2 + a ∈ D0 → x1 = x2 := by
    intro x1 hx1 x2 hx2 h1aD h2aD
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    by_cases hx10 : x1 = 0
    · by_cases hx20 : x2 = 0
      · exact hx10.trans hx20.symm
      · exfalso
        have hb : b = a * α := by
          subst hx10; rw [zero_add, hF_zero, mul_zero, sub_zero, hF_D0 (by simpa using h1aD)] at hx1
          linear_combination -hx1
        have hf := claim_2_sol_formulas hα_ne hβ_ne hδ_ne hden1_ne hden2_ne hl_eq hF_D0 hF_notD0 hx20 (hD0_ne h2aD) hx2
        by_cases h2D : x2 ∈ D0
        · have hv := (hf.1 h2D h2aD).1; rw [hb, sub_self, zero_div] at hv; exact hx20 hv
        · have hv := (hf.2.2.1 h2D h2aD).1; rw [hb, sub_self, zero_div] at hv; exact hx20 hv
    · by_cases hx20 : x2 = 0
      · exfalso
        have hb : b = a * α := by
          subst hx20; rw [zero_add, hF_zero, mul_zero, sub_zero, hF_D0 (by simpa using h2aD)] at hx2
          linear_combination -hx2
        have hf := claim_2_sol_formulas hα_ne hβ_ne hδ_ne hden1_ne hden2_ne hl_eq hF_D0 hF_notD0 hx10 (hD0_ne h1aD) hx1
        by_cases h1D : x1 ∈ D0
        · have hv := (hf.1 h1D h1aD).1; rw [hb, sub_self, zero_div] at hv; exact hx10 hv
        · have hv := (hf.2.2.1 h1D h1aD).1; rw [hb, sub_self, zero_div] at hv; exact hx10 hv
      · have hf1 := claim_2_sol_formulas hα_ne hβ_ne hδ_ne hden1_ne hden2_ne hl_eq hF_D0 hF_notD0 hx10 (hD0_ne h1aD) hx1
        have hf2 := claim_2_sol_formulas hα_ne hβ_ne hδ_ne hden1_ne hden2_ne hl_eq hF_D0 hF_notD0 hx20 (hD0_ne h2aD) hx2
        by_cases h1D : x1 ∈ D0 <;> by_cases h2D : x2 ∈ D0
        · exact (hf1.1 h1D h1aD).1.trans (hf2.1 h2D h2aD).1.symm
        · exfalso
          have h1v := (hf1.1 h1D h1aD).1
          have h2v := (hf2.2.2.1 h2D h2aD).1
          have hnum : b - a * α ≠ 0 := fun h => hx10 (by rw [h1v, h, zero_div])
          have hrat : x1 / x2 = ((1 - c) * β + l) / ((1 - c) * α) := by
            rw [h1v, h2v]; field_simp
          exact hD0_div_not h1D hx20 h2D (hrat ▸ hB1)
        · exfalso
          have h1v := (hf1.2.2.1 h1D h1aD).1
          have h2v := (hf2.1 h2D h2aD).1
          have hnum : b - a * α ≠ 0 := fun h => hx20 (by rw [h2v, h, zero_div])
          have hrat : x2 / x1 = ((1 - c) * β + l) / ((1 - c) * α) := by
            rw [h1v, h2v]; field_simp
          exact hD0_div_not h2D hx10 h1D (hrat ▸ hB1)
        · exact (hf1.2.2.1 h1D h1aD).1.trans (hf2.2.2.1 h2D h2aD).1.symm
  have hN0_le1 : ∀ x1 ∈ S, ∀ x2 ∈ S, x1 + a ≠ 0 → x1 + a ∉ D0 → x2 + a ≠ 0 → x2 + a ∉ D0 → x1 = x2 := by
    intro x1 hx1 x2 hx2 h1a0 h1aN h2a0 h2aN
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    by_cases hx10 : x1 = 0
    · by_cases hx20 : x2 = 0
      · exact hx10.trans hx20.symm
      · exfalso
        have hb : b = a * β := by
          subst hx10; rw [zero_add, hF_zero, mul_zero, sub_zero, hF_notD0 (by simpa using h1a0) (by simpa using h1aN)] at hx1
          linear_combination -hx1
        have hf := claim_2_sol_formulas hα_ne hβ_ne hδ_ne hden1_ne hden2_ne hl_eq hF_D0 hF_notD0 hx20 h2a0 hx2
        by_cases h2D : x2 ∈ D0
        · have hv := (hf.2.1 h2D h2aN).1; rw [hb, sub_self, zero_div] at hv; exact hx20 hv
        · have hv := (hf.2.2.2 h2D h2aN).1; rw [hb, sub_self, zero_div] at hv; exact hx20 hv
    · by_cases hx20 : x2 = 0
      · exfalso
        have hb : b = a * β := by
          subst hx20; rw [zero_add, hF_zero, mul_zero, sub_zero, hF_notD0 (by simpa using h2a0) (by simpa using h2aN)] at hx2
          linear_combination -hx2
        have hf := claim_2_sol_formulas hα_ne hβ_ne hδ_ne hden1_ne hden2_ne hl_eq hF_D0 hF_notD0 hx10 h1a0 hx1
        by_cases h1D : x1 ∈ D0
        · have hv := (hf.2.1 h1D h1aN).1; rw [hb, sub_self, zero_div] at hv; exact hx10 hv
        · have hv := (hf.2.2.2 h1D h1aN).1; rw [hb, sub_self, zero_div] at hv; exact hx10 hv
      · have hf1 := claim_2_sol_formulas hα_ne hβ_ne hδ_ne hden1_ne hden2_ne hl_eq hF_D0 hF_notD0 hx10 h1a0 hx1
        have hf2 := claim_2_sol_formulas hα_ne hβ_ne hδ_ne hden1_ne hden2_ne hl_eq hF_D0 hF_notD0 hx20 h2a0 hx2
        have hB2_inv : ((1 - c) * β) / ((1 - c) * α - l) ∈ D0 := by
          have heq : ((1 - c) * β) / ((1 - c) * α - l) = 1 / (((1 - c) * α - l) / ((1 - c) * β)) := by
            field_simp
          rw [heq]; exact hD0_div hD0_one hB2
        by_cases h1D : x1 ∈ D0 <;> by_cases h2D : x2 ∈ D0
        · exact (hf1.2.1 h1D h1aN).1.trans (hf2.2.1 h2D h2aN).1.symm
        · exfalso
          have h1v := (hf1.2.1 h1D h1aN).1
          have h2v := (hf2.2.2.2 h2D h2aN).1
          have hnum : b - a * β ≠ 0 := fun h => hx10 (by rw [h1v, h, zero_div])
          have hrat : x1 / x2 = ((1 - c) * β) / ((1 - c) * α - l) := by
            rw [h1v, h2v]; field_simp
          exact hD0_div_not h1D hx20 h2D (hrat ▸ hB2_inv)
        · exfalso
          have h1v := (hf1.2.2.2 h1D h1aN).1
          have h2v := (hf2.2.1 h2D h2aN).1
          have hnum : b - a * β ≠ 0 := fun h => hx20 (by rw [h2v, h, zero_div])
          have hrat : x2 / x1 = ((1 - c) * β) / ((1 - c) * α - l) := by
            rw [h1v, h2v]; field_simp
          exact hD0_div_not h2D hx10 h1D (hrat ▸ hB2_inv)
        · exact (hf1.2.2.2 h1D h1aN).1.trans (hf2.2.2.2 h2D h2aN).1.symm
  by_cases hnaS : (-a) ∈ S
  · have hnaS' : Ffn ((-a) + a) - c * Ffn (-a) = b := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnaS; exact hnaS
    have hna0 : -a ≠ 0 := neg_ne_zero.mpr ha0
    refine card_le_two_of_two_buckets S (fun x => x + a = 0)
      (fun _ _ _ _ h1 h2 => (eq_neg_of_add_eq_zero_left h1).trans (eq_neg_of_add_eq_zero_left h2).symm) ?_
    intro x1 hx1 x2 hx2 h1a0 h2a0
    by_cases hnaD : (-a) ∈ D0
    · have hkillD : ∀ x ∈ S, x + a ∉ D0 := by
        intro x hxS hxaD
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxS
        have hx0 : x ≠ 0 := fun h => hnot_both ⟨by rwa [← h], hnaS'⟩
        have hb : b = a * c * α := by
          rw [neg_add_cancel, hF_zero, zero_sub, hF_D0 hnaD] at hnaS'; linear_combination -hnaS'
        have hf := claim_2_sol_formulas hα_ne hβ_ne hδ_ne hden1_ne hden2_ne hl_eq hF_D0 hF_notD0 hx0 (hD0_ne hxaD) hxS
        by_cases hxD : x ∈ D0
        · have hv := (hf.1 hxD hxaD).2; rw [hb, sub_self, zero_div] at hv; exact hD0_ne hxaD hv
        · apply hxD
          have hv := (hf.2.2.1 hxD hxaD).1
          have heq : x = (-a) / (((1 - c) * β + l) / ((1 - c) * α)) := by
            rw [hv, hb, div_div_eq_mul_div]; congr 1; ring
          rw [heq]; exact hD0_div hnaD hB1
      exact hN0_le1 x1 hx1 x2 hx2 h1a0 (hkillD x1 hx1) h2a0 (hkillD x2 hx2)
    · have hkillN : ∀ x ∈ S, x + a ≠ 0 → x + a ∈ D0 := by
        intro x hxS hxa0
        by_contra hxaN
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxS
        have hx0 : x ≠ 0 := fun h => hnot_both ⟨by rwa [← h], hnaS'⟩
        have hb : b = a * c * β := by
          rw [neg_add_cancel, hF_zero, zero_sub, hF_notD0 hna0 hnaD] at hnaS'; linear_combination -hnaS'
        have hf := claim_2_sol_formulas hα_ne hβ_ne hδ_ne hden1_ne hden2_ne hl_eq hF_D0 hF_notD0 hx0 hxa0 hxS
        by_cases hxD : x ∈ D0
        · have hv := (hf.2.1 hxD hxaN).1
          have heq : -a = x * (((1 - c) * α - l) / ((1 - c) * β)) := by
            rw [hv, hb, div_mul_div_cancel₀ hden1_ne,
              show a * c * β - a * β = (-a) * ((1 - c) * β) by ring,
              mul_div_cancel_right₀ _ (mul_ne_zero hδ_ne hβ_ne)]
          exact hnaD (heq ▸ hD0_mul hxD hB2)
        · have hv := (hf.2.2.2 hxD hxaN).2; rw [hb, sub_self, zero_div] at hv; exact hxa0 hv
      exact hD0_le1 x1 hx1 x2 hx2 (hkillN x1 hx1 h1a0) (hkillN x2 hx2 h2a0)
  · refine card_le_two_of_two_buckets S (fun x => x + a ∈ D0) hD0_le1 ?_
    intro x1 hx1 x2 hx2 h1N h2N
    exact hN0_le1 x1 hx1 x2 hx2
      (fun h => hnaS (eq_neg_of_add_eq_zero_left h ▸ hx1)) h1N
      (fun h => hnaS (eq_neg_of_add_eq_zero_left h ▸ hx2)) h2N

theorem prove_claim_2 : claim_2 := by
  intro p m l hp hm hl hdvd F _ _ _ hcard ω u c hω hu1 hul hc1 D0 Ffn hbranch
  haveI : CharP F p := charP_of_card_pow hp hm hcard
  let q := p ^ m
  have hq_ge3 : 3 ≤ q := by
    have h1 : 1 < q := Nat.one_lt_pow (Nat.ne_of_gt hm) hp.one_lt
    have h2 : l ≤ q - 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  let r := (q - 1) / l
  have hlr : l * r = q - 1 := Nat.mul_div_cancel' hdvd
  have hr_pos : 0 < r := Nat.pos_of_mul_pos_left (by omega : 0 < l * r)
  have hω_ne : ω ≠ 0 := by
    have hex : ∃ x : F, x ≠ 0 ∧ x ≠ 1 := by
      by_contra hall
      push_neg at hall
      have hsub : (Finset.univ : Finset F) ⊆ {0, 1} := by
        intro x _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · exact Or.inr (hall x hx0)
      have hle : Fintype.card F ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
      change Fintype.card F = q at hcard
      omega
    obtain ⟨x, hx0, hx1⟩ := hex
    obtain ⟨k, rfl⟩ := hω x hx0
    intro h0; subst h0
    cases k with
    | zero => exact hx1 (pow_zero 0)
    | succ k' => exact hx0 (zero_pow (Nat.succ_ne_zero k'))
  have hω_pow_inj : Function.Injective (fun j : Fin (q - 1) => ω ^ (j : ℕ)) := by
    have hsurj : Set.SurjOn (fun j : Fin (q - 1) => ω ^ (j : ℕ)) Set.univ {x : F | x ≠ 0} := by
      intro x hx
      obtain ⟨k, rfl⟩ := hω x hx
      refine ⟨⟨k % (q - 1), Nat.mod_lt k (by omega)⟩, trivial, ?_⟩
      have hdiv := (Nat.div_add_mod k (q - 1)).symm
      conv_rhs => rw [hdiv, pow_add, pow_mul, pow_card_sub_one_eq_one_of_ne_zero hcard hω_ne, one_pow, one_mul]
    have hcard_nz : (Finset.univ.filter (fun x : F => x ≠ 0)).card = q - 1 := by
      have h1 : (Finset.univ.filter (fun x : F => x ≠ 0)) = Finset.univ.erase (0 : F) := by
        ext x; simp [ne_comm]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _)]
      change Fintype.card F - 1 = q - 1
      rw [hcard]
    have himg : Finset.univ.image (fun j : Fin (q - 1) => ω ^ (j : ℕ)) =
        Finset.univ.filter (fun x : F => x ≠ 0) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨j, rfl⟩; exact pow_ne_zero _ hω_ne
      · intro hx; obtain ⟨j, _, hj⟩ := hsurj hx; exact ⟨j, hj⟩
    have hcard_eq : (Finset.univ.image (fun j : Fin (q - 1) => ω ^ (j : ℕ))).card =
        (Finset.univ : Finset (Fin (q - 1))).card := by
      rw [himg, hcard_nz, Finset.card_univ, Fintype.card_fin]
    have hinj := Finset.card_image_iff.mp hcard_eq
    intro j1 j2 hj
    exact hinj (Finset.mem_univ j1) (Finset.mem_univ j2) hj
  have hD0_iff : ∀ x : F, x ∈ D0 ↔ x ≠ 0 ∧ x ^ r = 1 := by
    intro x
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨pow_ne_zero _ hω_ne, ?_⟩
      rw [← pow_mul, show l * k * r = (q - 1) * k by rw [← hlr]; ring, pow_mul,
        pow_card_sub_one_eq_one_of_ne_zero hcard hω_ne, one_pow]
    · rintro ⟨hx0, hxr⟩
      obtain ⟨k, rfl⟩ := hω x hx0
      have hmod0 : (k * r) % (q - 1) = 0 := by
        have h1 : ω ^ ((k * r) % (q - 1)) = ω ^ (0 : ℕ) := by
          rw [pow_zero]
          have hdiv := (Nat.div_add_mod (k * r) (q - 1)).symm
          have hkr : ω ^ (k * r) = 1 := by rw [pow_mul]; exact hxr
          rw [hdiv, pow_add, pow_mul, pow_card_sub_one_eq_one_of_ne_zero hcard hω_ne, one_pow, one_mul] at hkr
          exact hkr
        have hj := hω_pow_inj (a₁ := ⟨(k * r) % (q - 1), Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨0, by omega⟩) h1
        exact congrArg Fin.val hj
      have hdvd1 : q - 1 ∣ k * r := Nat.dvd_of_mod_eq_zero hmod0
      rw [← hlr] at hdvd1
      obtain ⟨t, ht⟩ := hdvd1
      have hkt : k = l * t := Nat.eq_of_mul_eq_mul_right hr_pos (by rw [ht]; ring)
      exact ⟨t, by rw [hkt]⟩
  have hD0_ne : ∀ {x : F}, x ∈ D0 → x ≠ 0 := fun hx => ((hD0_iff _).mp hx).1
  have hD0_one : (1 : F) ∈ D0 := ⟨0, by simp⟩
  have hD0_mul : ∀ {x y : F}, x ∈ D0 → y ∈ D0 → x * y ∈ D0 := fun hx hy => by
    rw [hD0_iff] at hx hy ⊢; exact ⟨mul_ne_zero hx.1 hy.1, by rw [mul_pow, hx.2, hy.2, one_mul]⟩
  have hD0_div : ∀ {x y : F}, x ∈ D0 → y ∈ D0 → x / y ∈ D0 := fun hx hy => by
    rw [hD0_iff] at hx hy ⊢; exact ⟨div_ne_zero hx.1 hy.1, by rw [div_pow, hx.2, hy.2, div_one]⟩
  have hD0_div_not : ∀ {x y : F}, x ∈ D0 → y ≠ 0 → y ∉ D0 → x / y ∉ D0 := by
    intro x y hx hy0 hyn hxy
    apply hyn
    have hx0 : x ≠ 0 := hD0_ne hx
    have heq : y = x / (x / y) := by field_simp
    rw [heq]; exact hD0_div hx hxy
  let α : F := u + (l : F) - 1
  let β : F := u - 1
  have hα_ne : α ≠ 0 := fun h0 => hul (by dsimp only [α] at h0; linear_combination h0)
  have hβ_ne : β ≠ 0 := sub_ne_zero.mpr hu1
  have hδ_ne : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.symm
  have hl_eq : α - β = (l : F) := by dsimp only [α, β]; ring
  have hF_zero : Ffn 0 = 0 := by simp [Ffn]
  have hF_D0 : ∀ {x : F}, x ∈ D0 → Ffn x = α * x := by
    intro x hx
    have hxr : x ^ r = 1 := ((hD0_iff _).mp hx).2
    dsimp only [Ffn, α]
    have hsum : ∑ i ∈ Finset.Icc 1 (l - 1), x ^ (r * i) = ((l - 1 : ℕ) : F) := by
      have hterm : ∀ i ∈ Finset.Icc 1 (l - 1), x ^ (r * i) = 1 := fun i _ => by rw [pow_mul, hxr, one_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]
      simp [show l - 1 + 1 - 1 = l - 1 by omega]
    change x * ((∑ i ∈ Finset.Icc 1 (l - 1), x ^ (r * i)) + u) = (u + (l : F) - 1) * x
    rw [hsum, Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]; ring
  have hF_notD0 : ∀ {x : F}, x ≠ 0 → x ∉ D0 → Ffn x = β * x := by
    intro x hx0 hxn
    have hxr_ne : x ^ r ≠ 1 := fun h => hxn ((hD0_iff _).mpr ⟨hx0, h⟩)
    have hgeom : (x ^ r - 1) * (1 + ∑ i ∈ Finset.Icc 1 (l - 1), x ^ (r * i)) = 0 := by
      have hsum_range : 1 + ∑ i ∈ Finset.Icc 1 (l - 1), x ^ (r * i) = ∑ i ∈ Finset.range l, (x ^ r) ^ i := by
        have hsplit : Finset.range l = insert 0 (Finset.Icc 1 (l - 1)) := by
          ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp), pow_zero]
        congr 1; refine Finset.sum_congr rfl fun i _ => pow_mul x r i
      rw [hsum_range, mul_comm, geom_sum_mul, ← pow_mul, mul_comm r l, hlr,
        pow_card_sub_one_eq_one_of_ne_zero hcard hx0, sub_self]
    have hsum_neg : ∑ i ∈ Finset.Icc 1 (l - 1), x ^ (r * i) = -1 := by
      linear_combination (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hxr_ne)
    dsimp only [Ffn, β]
    change x * ((∑ i ∈ Finset.Icc 1 (l - 1), x ^ (r * i)) + u) = (u - 1) * x
    rw [hsum_neg]; ring
  have hden1_ne : (1 - c) * α - (l : F) ≠ 0 := by
    rcases hbranch with ⟨h1, _⟩ | ⟨_, h2⟩
    · intro h0; apply hD0_ne h1
      have : (1 : F) - (l : F) / ((1 - c) * α) = ((1 - c) * α - (l : F)) / ((1 - c) * α) := by field_simp
      change (1 : F) - (l : F) / ((1 - c) * α) = 0; rw [this, h0, zero_div]
    · intro h0; apply hD0_ne h2
      have : (1 : F) - c * (l : F) / ((1 - c) * β) = ((1 - c) * α - (l : F)) / ((1 - c) * β) := by
        field_simp; linear_combination (1 - c) * hl_eq
      change (1 : F) - c * (l : F) / ((1 - c) * β) = 0; rw [this, h0, zero_div]
  have hden2_ne : (1 - c) * β + (l : F) ≠ 0 := by
    rcases hbranch with ⟨_, h2⟩ | ⟨h1, _⟩
    · intro h0; apply hD0_ne h2
      have : (1 : F) + (l : F) / ((1 - c) * β) = ((1 - c) * β + (l : F)) / ((1 - c) * β) := by field_simp
      change (1 : F) + (l : F) / ((1 - c) * β) = 0; rw [this, h0, zero_div]
    · intro h0; apply hD0_ne h1
      have : (1 : F) + c * (l : F) / ((1 - c) * α) = ((1 - c) * β + (l : F)) / ((1 - c) * α) := by
        field_simp; linear_combination -(1 - c) * hl_eq
      change (1 : F) + c * (l : F) / ((1 - c) * α) = 0; rw [this, h0, zero_div]
  rw [cDiffUniformity_le_iff]
  intro a b
  unfold cDiffCount
  by_cases ha0 : a = 0
  · subst ha0
    classical
    by_cases hb0 : b = 0
    · subst hb0
      have hle1 : (Finset.univ.filter (fun x : F => Ffn (x + 0) - c * Ffn x = 0)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x hx y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_zero] at hx hy
        have hzero : ∀ z : F, Ffn z - c * Ffn z = 0 → z = 0 := by
          intro z hz
          by_contra hz0
          by_cases hzD : z ∈ D0
          · rw [hF_D0 hzD] at hz
            exact mul_ne_zero (mul_ne_zero hδ_ne hα_ne) hz0 (by linear_combination hz)
          · rw [hF_notD0 hz0 hzD] at hz
            exact mul_ne_zero (mul_ne_zero hδ_ne hβ_ne) hz0 (by linear_combination hz)
        exact (hzero x hx).trans (hzero y hy).symm
      omega
    · refine card_le_two_of_two_buckets _ (fun x => x ∈ D0) ?_ ?_
      · intro x1 hx1 x2 hx2 h1D h2D
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_zero] at hx1 hx2
        rw [hF_D0 h1D] at hx1; rw [hF_D0 h2D] at hx2
        exact mul_left_cancel₀ (mul_ne_zero hδ_ne hα_ne) (by linear_combination hx1 - hx2)
      · intro x1 hx1 x2 hx2 h1N h2N
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_zero] at hx1 hx2
        have hx10 : x1 ≠ 0 := fun h => hb0 (by rw [h, hF_zero] at hx1; linear_combination -hx1)
        have hx20 : x2 ≠ 0 := fun h => hb0 (by rw [h, hF_zero] at hx2; linear_combination -hx2)
        rw [hF_notD0 hx10 h1N] at hx1; rw [hF_notD0 hx20 h2N] at hx2
        exact mul_left_cancel₀ (mul_ne_zero hδ_ne hβ_ne) (by linear_combination hx1 - hx2)
  · have hnot_both : ¬ (Ffn (0 + a) - c * Ffn 0 = b ∧ Ffn ((-a) + a) - c * Ffn (-a) = b) := by
      rintro ⟨h0, hna⟩
      rw [zero_add, hF_zero, mul_zero, sub_zero] at h0
      rw [neg_add_cancel, hF_zero, zero_sub] at hna
      have hna0 : -a ≠ 0 := neg_ne_zero.mpr ha0
      have heq : Ffn a = -(c * Ffn (-a)) := h0.trans hna.symm
      by_cases haD : a ∈ D0 <;> by_cases hnaD : -a ∈ D0
      · rw [hF_D0 haD, hF_D0 hnaD] at heq
        exact mul_ne_zero (mul_ne_zero hδ_ne hα_ne) ha0 (by linear_combination heq)
      · rw [hF_D0 haD, hF_notD0 hna0 hnaD] at heq
        exact mul_ne_zero hden2_ne ha0 (by linear_combination heq - a * hl_eq)
      · rw [hF_notD0 ha0 haD, hF_D0 hnaD] at heq
        exact mul_ne_zero hden1_ne ha0 (by linear_combination heq + a * hl_eq)
      · rw [hF_notD0 ha0 haD, hF_notD0 hna0 hnaD] at heq
        exact mul_ne_zero (mul_ne_zero hδ_ne hβ_ne) ha0 (by linear_combination heq)
    rcases hbranch with ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩
    · refine claim_2_branch1_count ha0 hα_ne hβ_ne hδ_ne hden1_ne hden2_ne hl_eq
        hD0_ne hD0_mul hD0_div hD0_one hD0_div_not hF_zero hF_D0 hF_notD0 hnot_both ?_ ?_
      · have heq : ((1 - c) * α - (l : F)) / ((1 - c) * α) = 1 - (l : F) / ((1 - c) * α) := by field_simp
        rw [heq]; exact hB1
      · have heq : ((1 - c) * β + (l : F)) / ((1 - c) * β) = 1 + (l : F) / ((1 - c) * β) := by field_simp
        rw [heq]; exact hB2
    · refine claim_2_branch2_count ha0 hα_ne hβ_ne hδ_ne hden1_ne hden2_ne hl_eq
        hD0_ne hD0_mul hD0_div hD0_one hD0_div_not hF_zero hF_D0 hF_notD0 hnot_both ?_ ?_
      · have heq : ((1 - c) * β + (l : F)) / ((1 - c) * α) = 1 + c * (l : F) / ((1 - c) * α) := by
          field_simp; linear_combination -(1 - c) * hl_eq
        rw [heq]; exact hB1
      · have heq : ((1 - c) * α - (l : F)) / ((1 - c) * β) = 1 - c * (l : F) / ((1 - c) * β) := by
          field_simp; linear_combination (1 - c) * hl_eq
        rw [heq]; exact hB2

theorem prove_claim_3 : claim_3 := by
  intro k hk F _ _ _ hcard a1 a2 a3 ha1 ha2 ha3 hsum_ne
  have hp3 : Nat.Prime 3 := by decide
  haveI : CharP F 3 := charP_of_card_pow hp3 (by omega) hcard
  have h30 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  let s : F → F := fun x => x ^ (3 ^ k)
  let D : F → F := fun x => s x - x
  let half : ℕ := (3 ^ (3 * k) - 1) / 2
  let eps : F → F := fun z => z ^ half
  have hhalf_pos : 0 < half := by
    have : 27 ≤ 3 ^ (3 * k) := calc 27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ (3 * k) := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp only [half]; omega
  have h2half : 2 * half = 3 ^ (3 * k) - 1 := by
    have hodd : Odd (3 ^ (3 * k)) := Odd.pow (by decide : Odd 3)
    obtain ⟨r, hr⟩ := hodd
    dsimp only [half]; omega
  have hs_add : ∀ x y : F, s (x + y) = s x + s y := fun x y => add_pow_p_pow hp3 k x y
  have hs_sub : ∀ x y : F, s (x - y) = s x - s y := fun x y => sub_pow_p_pow hp3 k x y
  have hs_f3 : ∀ {c : F}, c ^ 3 = c → ∀ x : F, s (c * x) = c * s x := by
    intro c hc x
    have hiter : ∀ j : ℕ, c ^ (3 ^ j) = c := fun j => by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, pow_mul, ih, hc]
    dsimp only [s]; rw [mul_pow, hiter k]
  have hs3 : ∀ x : F, s (s (s x)) = x := by
    intro x
    dsimp only [s]
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, show k + (k + k) = 3 * k by omega]
    exact pow_card_eq hcard x
  have hD_add : ∀ x y : F, D (x + y) = D x + D y := fun x y => by
    dsimp only [D]; rw [hs_add]; ring
  have hD_sub : ∀ x y : F, D (x - y) = D x - D y := fun x y => by
    dsimp only [D]; rw [hs_sub]; ring
  have hD_f3 : ∀ {c : F}, c ^ 3 = c → ∀ x : F, D (c * x) = c * D x := fun hc x => by
    dsimp only [D]; rw [hs_f3 hc]; ring
  have hD3 : ∀ x : F, D (D (D x)) = 0 := by
    intro x
    dsimp only [D]
    rw [hs_sub, hs_sub, hs_sub, hs3]
    linear_combination (s x - s (s x)) * h30
  have heps_vals : ∀ z : F, eps z = 0 ∨ eps z = 1 ∨ eps z = -1 := by
    intro z
    by_cases hz : z = 0
    · left; subst hz; exact zero_pow (Nat.ne_of_gt hhalf_pos)
    · right
      have hsq : (eps z) ^ 2 = 1 := by
        dsimp only [eps]
        rw [← pow_mul, mul_comm, h2half]
        exact pow_card_sub_one_eq_one_of_ne_zero hcard hz
      have hfac : (eps z - 1) * (eps z + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have heps_f3 : ∀ z : F, (eps z) ^ 3 = eps z := by
    intro z
    rcases heps_vals z with h | h | h <;> rw [h] <;> ring
  have heps_s : ∀ z : F, eps (s z) = eps z := by
    intro z
    have h1 : eps (s z) = (eps z) ^ (3 ^ k) := by
      dsimp only [eps, s]; rw [← pow_mul, ← pow_mul, mul_comm]
    rw [h1]
    have hodd : Odd (3 ^ k) := Odd.pow (by decide : Odd 3)
    rcases heps_vals z with h | h | h
    · rw [h, zero_pow (pow_ne_zero k (by omega))]
    · rw [h, one_pow]
    · rw [h, hodd.neg_one_pow]
  have h2f3 : (2 : F) ^ 3 = 2 := by linear_combination 2 * h30
  let c0 : F := a1 + a2 + a3
  let c1 : F := a2 + 2 * a3
  have hc0_f3 : c0 ^ 3 = c0 := by
    dsimp only [c0]
    have h1 := add_pow_p_pow hp3 1 (a1 + a2) a3
    have h2 := add_pow_p_pow hp3 1 a1 a2
    simp only [pow_one] at h1 h2
    rw [h1, h2, ha1, ha2, ha3]
  have hc1_f3 : c1 ^ 3 = c1 := by
    dsimp only [c1]
    have h1 := add_pow_p_pow hp3 1 a2 (2 * a3)
    simp only [pow_one] at h1
    rw [h1, ha2, mul_pow, h2f3, ha3]
  have hc0_sq : c0 ^ 2 = 1 := by
    have hfac : c0 * (c0 ^ 2 - 1) = 0 := by linear_combination hc0_f3
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hsum_ne)
  have hc0_vals : c0 = 1 ∨ c0 = -1 := by
    have hfac : (c0 - 1) * (c0 + 1) = 0 := by linear_combination hc0_sq
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  let L : F → F := fun x => a1 * x + a2 * s x + a3 * s (s x)
  have hL_add : ∀ x y : F, L (x + y) = L x + L y := fun x y => by
    dsimp only [L]; rw [hs_add, hs_add]; ring
  have hL_inj : Function.Injective L := by
    have hL3 : ∀ x : F, L (L (L x)) = c0 * x := by
      intro x
      dsimp only [L, c0]
      simp only [hs_add, hs_f3 ha1, hs_f3 ha2, hs_f3 ha3, hs3]
      linear_combination
        x * ha1 + x * ha2 + x * ha3 +
        (2 * a1 * a2 * a3 * x + (a1 ^ 2 * a2 + a1 * a3 ^ 2 + a2 ^ 2 * a3) * s x +
          (a1 ^ 2 * a3 + a1 * a2 ^ 2 + a2 * a3 ^ 2) * s (s x)) * h30
    intro x y hxy
    have h1 : c0 * x = c0 * y := by rw [← hL3 x, ← hL3 y, hxy]
    exact mul_left_cancel₀ hsum_ne h1
  have hDL : ∀ x : F, D (L x) = c0 * D x + c1 * D (D x) := by
    intro x
    dsimp only [L, D, c0, c1]
    simp only [hs_add, hs_sub, hs_f3 ha1, hs_f3 ha2, hs_f3 ha3, hs3]
    linear_combination a3 * (s x - s (s x)) * h30
  let Ffn : F → F := fun x =>
    (x ^ (3 ^ k) - x) ^ (half + 1) + a1 * x + a2 * x ^ (3 ^ k) + a3 * x ^ (3 ^ (2 * k))
  have hFfn : ∀ x : F, Ffn x = eps (D x) * D x + L x := by
    intro x
    dsimp only [Ffn, eps, D, L, s]
    have hs2 : (x ^ (3 ^ k)) ^ (3 ^ k) = x ^ (3 ^ (2 * k)) := by
      rw [← pow_mul, ← pow_add, two_mul]
    rw [hs2, pow_succ]
    ring
  rw [cDiffUniformity_le_iff]
  intro a b
  unfold cDiffCount
  let u : F := D a
  let R : F := D b - D (L a)
  let α : F := 2 * c0 * R - 2 * c1 * D R
  have hD2u : D (D u) = 0 := hD3 a
  have hD2R : D (D R) = 0 := by
    dsimp only [R]
    rw [hD_sub (D b) (D (L a)), hD_sub (D (D b)) (D (D (L a))), hD3 b, hD3 (L a), sub_self]
  have h2c0_f3 : (2 * c0) ^ 3 = 2 * c0 := by rw [mul_pow, h2f3, hc0_f3]
  have h2c1_f3 : (2 * c1) ^ 3 = 2 * c1 := by rw [mul_pow, h2f3, hc1_f3]
  have hDα : D α = 2 * c0 * D R := by
    dsimp only [α]
    rw [hD_sub, hD_f3 h2c0_f3, hD_f3 h2c1_f3, hD2R, mul_zero, sub_zero]
  have hsol_y : ∀ x : F, Ffn (x + a) - (-1) * Ffn x = b →
      D x = α - 2 * c0 * eps (D x + u) * D u - (eps (D x) + eps (D x + u)) * D R := by
    intro x hx
    rw [neg_mul, one_mul, sub_neg_eq_add, hFfn, hFfn, hD_add, hL_add] at hx
    let y : F := D x
    let e0 : F := eps y
    let e1 : F := eps (y + u)
    have hD2y : D (D y) = 0 := hD3 x
    have h1 : e1 * (y + u) + e0 * y + 2 * L x + L a = b := by
      dsimp only [y, u, e0, e1]; linear_combination hx
    have hDeq : 2 * c0 * y + (2 * c1 + e0 + e1) * D y = R - e1 * D u := by
      have hD1 := congrArg D h1
      have he0_f3 : e0 ^ 3 = e0 := heps_f3 y
      have he1_f3 : e1 ^ 3 = e1 := heps_f3 (y + u)
      simp only [hD_add, hD_f3 he1_f3, hD_f3 he0_f3, hD_f3 h2f3] at hD1
      rw [hDL x] at hD1
      have h_out : 2 * (c0 * y + c1 * D y) + e1 * (D y + D u) + e0 * D y + D (L a) = D b := by
        dsimp only [y]; linear_combination hD1
      dsimp only [R]; linear_combination h_out
    have hDeq2 : D (2 * c0 * y + (2 * c1 + e0 + e1) * D y) = D (R - e1 * D u) :=
      congrArg D hDeq
    have hcoef_f3 : (2 * c1 + e0 + e1) ^ 3 = 2 * c1 + e0 + e1 := by
      have he0_f3 : e0 ^ 3 = e0 := heps_f3 y
      have he1_f3 : e1 ^ 3 = e1 := heps_f3 (y + u)
      have hadd1 := add_pow_p_pow hp3 1 (2 * c1 + e0) e1
      have hadd2 := add_pow_p_pow hp3 1 (2 * c1) e0
      simp only [pow_one] at hadd1 hadd2
      rw [hadd1, hadd2, mul_pow, h2f3, hc1_f3, he0_f3, he1_f3]
    have he1_f3 : e1 ^ 3 = e1 := heps_f3 (y + u)
    rw [hD_add, hD_f3 h2c0_f3, hD_f3 hcoef_f3, hD2y, mul_zero, add_zero,
      hD_sub R (e1 * D u), hD_f3 he1_f3, hD2u, mul_zero, sub_zero] at hDeq2
    have hDy : D y = 2 * c0 * D R := by
      linear_combination 2 * c0 * hDeq2 - D y * hc0_sq - c0 ^ 2 * D y * h30
    have hmul2 := congrArg (fun t => 2 * c0 * t) hDeq
    rw [hDy] at hmul2
    have hy_res : y = α - 2 * c0 * e1 * D u - (e0 + e1) * D R := by
      have h4c0 : (2 * c0) * (2 * c0) = 1 := by
        linear_combination hc0_sq + c0 ^ 2 * h30
      have hsub1 : (2 * c0) * (2 * c0 * y) = y := by
        calc (2 * c0) * (2 * c0 * y) = ((2 * c0) * (2 * c0)) * y := by ring
          _ = 1 * y := by rw [h4c0]
          _ = y := one_mul y
      have hsub2 : (2 * c0) * ((2 * c1 + e0 + e1) * (2 * c0 * D R)) = (2 * c1 + e0 + e1) * D R := by
        calc (2 * c0) * ((2 * c1 + e0 + e1) * (2 * c0 * D R))
            = ((2 * c0) * (2 * c0)) * ((2 * c1 + e0 + e1) * D R) := by ring
          _ = 1 * ((2 * c1 + e0 + e1) * D R) := by rw [h4c0]
          _ = (2 * c1 + e0 + e1) * D R := one_mul _
      dsimp only [α]
      have hstep : y + (2 * c1 + e0 + e1) * D R = 2 * c0 * R - 2 * c0 * e1 * D u := by
        linear_combination hmul2 - hsub1 - hsub2
      linear_combination hstep
    exact hy_res
  have hsol_uniq : ∀ x1 x2 : F,
      Ffn (x1 + a) - (-1) * Ffn x1 = b → Ffn (x2 + a) - (-1) * Ffn x2 = b →
      eps (D x1) = eps (D x2) → eps (D x1 + u) = eps (D x2 + u) → x1 = x2 := by
    intro x1 x2 hx1 hx2 he0 he1
    have hy1 := hsol_y x1 hx1
    have hy2 := hsol_y x2 hx2
    have hyeq : D x1 = D x2 := by rw [hy1, hy2, he0, he1]
    rw [neg_mul, one_mul, sub_neg_eq_add, hFfn, hFfn, hD_add, hL_add] at hx1 hx2
    have h2L : 2 * L x1 = 2 * L x2 := by
      rw [hyeq] at hx1
      linear_combination hx1 - hx2
    have h2ne : (2 : F) ≠ 0 := by
      intro h20
      have h10 : (1 : F) = 0 := by linear_combination h30 - h20
      exact one_ne_zero h10
    exact hL_inj (mul_left_cancel₀ h2ne h2L)
  have heps_shift : ∀ (z t : F), D z = 2 * c0 * D R → (t = 0 ∨ t = 1 ∨ t = -1) →
      eps (z + t * D R) = eps z := by
    intro z t hDz ht
    have hsz : s z = z + 2 * c0 * D R := by
      dsimp only [D] at hDz; linear_combination hDz
    have hsDR : s (D R) = D R := by
      have := hD2R; dsimp only [D] at this; linear_combination this
    have hs2z : s (s z) = z + c0 * D R := by
      rw [hsz, hs_add, hs_f3 h2c0_f3, hsDR, hsz]
      linear_combination c0 * D R * h30
    rcases ht with rfl | rfl | rfl
    · simp
    · rcases hc0_vals with hc1' | hc1'
      · have heq : z + 1 * D R = s (s z) := by rw [hs2z, hc1']
        rw [heq, heps_s, heps_s]
      · have heq : z + 1 * D R = s z := by rw [hsz, hc1']; linear_combination D R * h30
        rw [heq, heps_s]
    · rcases hc0_vals with hc1' | hc1'
      · have heq : z + (-1) * D R = s z := by rw [hsz, hc1']; linear_combination -D R * h30
        rw [heq, heps_s]
      · have heq : z + (-1) * D R = s (s z) := by rw [hs2z, hc1']
        rw [heq, heps_s, heps_s]
  have he1_det_e0 : ∀ x1 x2 : F,
      Ffn (x1 + a) - (-1) * Ffn x1 = b → Ffn (x2 + a) - (-1) * Ffn x2 = b →
      eps (D x1 + u) = eps (D x2 + u) → eps (D x1) = eps (D x2) := by
    intro x1 x2 hx1 hx2 he1
    let e1 := eps (D x1 + u)
    let z : F := α - 2 * c0 * e1 * D u - e1 * D R
    have hDz : D z = 2 * c0 * D R := by
      dsimp only [z]
      have h1f3 : (2 * c0 * e1) ^ 3 = 2 * c0 * e1 := by
        rw [mul_pow, mul_pow, h2f3, hc0_f3, heps_f3]
      have h2f3' : e1 ^ 3 = e1 := heps_f3 _
      rw [hD_sub, hD_sub, hDα, hD_f3 h1f3, hD_f3 h2f3', hD2u, hD2R]
      ring
    have he1_eq : eps (D x1) = eps z := by
      have hy1 := hsol_y x1 hx1
      have h1 : D x1 = z + (-eps (D x1)) * D R := by dsimp only [z, e1]; linear_combination hy1
      rw [h1]
      refine heps_shift z (-eps (D x1)) hDz ?_
      rcases heps_vals (D x1) with h | h | h <;> simp [h]
    have he2_eq : eps (D x2) = eps z := by
      have hy2 := hsol_y x2 hx2
      have h2 : D x2 = z + (-eps (D x2)) * D R := by
        dsimp only [z, e1]; rw [he1]; linear_combination hy2
      rw [h2]
      refine heps_shift z (-eps (D x2)) hDz ?_
      rcases heps_vals (D x2) with h | h | h <;> simp [h]
    exact he1_eq.trans he2_eq.symm
  have he1_zero_uniq : ∀ x0 x : F,
      Ffn (x0 + a) - (-1) * Ffn x0 = b → Ffn (x + a) - (-1) * Ffn x = b →
      eps (D x0 + u) = 0 → x = x0 := by
    intro x0 x hx0 hx he10
    have hy0_zero : D x0 + u = 0 := by
      by_contra hne
      rcases heps_vals (D x0 + u) with h | h | h
      · have hsq : (eps (D x0 + u)) ^ 2 = 1 := by
          dsimp only [eps]; rw [← pow_mul, mul_comm, h2half]
          exact pow_card_sub_one_eq_one_of_ne_zero hcard hne
        rw [h, zero_pow (by omega)] at hsq
        exact zero_ne_one hsq
      · rw [he10] at h; exact zero_ne_one h
      · rw [he10] at h; exact one_ne_zero (neg_eq_zero.mp h.symm)
    have hαu : α + u = eps (D x0) * D R := by
      have hy0 := hsol_y x0 hx0
      rw [he10] at hy0
      linear_combination -hy0 + hy0_zero
    have hDu_eq : D u = c0 * D R := by
      have h1 := congrArg D hαu
      rw [hD_add, hDα, hD_f3 (heps_f3 _), hD2R, mul_zero] at h1
      linear_combination h1 - c0 * D R * h30
    have hDx_shift : D x = D x0 + (eps (D x0) - eps (D x)) * D R := by
      have hy0 := hsol_y x0 hx0
      have hy := hsol_y x hx
      rw [he10] at hy0
      rw [hDu_eq] at hy
      linear_combination hy - hy0 - 2 * eps (D x + u) * D R * hc0_sq -
        eps (D x + u) * D R * h30
    have hDx0_D : D (D x0) = 2 * c0 * D R := by
      have hy0 := hsol_y x0 hx0
      rw [he10] at hy0
      have hhy0 : D x0 = α - eps (D x0) * D R := by linear_combination hy0
      rw [hhy0, hD_sub, hDα, hD_f3 (heps_f3 _), hD2R, mul_zero, sub_zero]
    have ht_vals : (eps (D x0) - eps (D x)) = 0 ∨ (eps (D x0) - eps (D x)) = 1 ∨ (eps (D x0) - eps (D x)) = -1 := by
      rcases heps_vals (D x0) with h1 | h1 | h1 <;> rcases heps_vals (D x) with h2 | h2 | h2
      · left; rw [h1, h2]; ring
      · right; right; rw [h1, h2]; ring
      · right; left; rw [h1, h2]; ring
      · right; left; rw [h1, h2]; ring
      · left; rw [h1, h2]; ring
      · right; right; rw [h1, h2]; linear_combination h30
      · right; right; rw [h1, h2]; ring
      · right; left; rw [h1, h2]; linear_combination -h30
      · left; rw [h1, h2]; ring
    have he0_eq : eps (D x) = eps (D x0) := by
      rw [hDx_shift]
      exact heps_shift (D x0) (eps (D x0) - eps (D x)) hDx0_D ht_vals
    have hDxu_zero : D x + u = 0 := by
      rw [hDx_shift, he0_eq, sub_self, zero_mul, add_zero]
      exact hy0_zero
    have he1_eq : eps (D x + u) = eps (D x0 + u) := by
      rw [hDxu_zero, he10]; exact zero_pow (Nat.ne_of_gt hhalf_pos)
    exact hsol_uniq x x0 hx hx0 he0_eq he1_eq
  -- Finish: at most 2 solutions!
  let S := Finset.univ.filter (fun x : F => Ffn (x + a) - (-1) * Ffn x = b)
  change S.card ≤ 2
  by_cases hex0 : ∃ x0 ∈ S, eps (D x0 + u) = 0
  · obtain ⟨x0, hx0, h0⟩ := hex0
    have hle1 : S.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x1 hx1 x2 hx2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx0 hx1 hx2
      exact (he1_zero_uniq x0 x1 hx0 hx1 h0).trans (he1_zero_uniq x0 x2 hx0 hx2 h0).symm
    omega
  · push_neg at hex0
    refine card_le_two_of_two_buckets S (fun x => eps (D x + u) = 1) ?_ ?_
    · intro x1 hx1 x2 hx2 h1 h2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact hsol_uniq x1 x2 hx1 hx2 (he1_det_e0 x1 x2 hx1 hx2 (h1.trans h2.symm)) (h1.trans h2.symm)
    · intro x1 hx1 x2 hx2 h1 h2
      have h1m : eps (D x1 + u) = -1 := by
        rcases heps_vals (D x1 + u) with h0 | h1' | hm
        · exact absurd h0 (hex0 x1 hx1)
        · exact absurd h1' h1
        · exact hm
      have h2m : eps (D x2 + u) = -1 := by
        rcases heps_vals (D x2 + u) with h0 | h2' | hm
        · exact absurd h0 (hex0 x2 hx2)
        · exact absurd h2' h2
        · exact hm
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact hsol_uniq x1 x2 hx1 hx2 (he1_det_e0 x1 x2 hx1 hx2 (h1m.trans h2m.symm)) (h1m.trans h2m.symm)
theorem prove_claim_4 : claim_4 := by
  intro m δ hm F _ _ _ hcard γ c hγ hc f hf
  haveI : CharP F 2 := charP_of_card_pow Nat.prime_two hm hcard
  let Ffn : F → F := fun x => f.eval x * (absTrace 2 m x + 1) + f.eval (x + γ) * absTrace 2 m x
  have hFfn : ∀ x : F, Ffn x = if absTrace 2 m x = 0 then f.eval x else f.eval (x + γ) := by
    intro x
    dsimp only [Ffn]
    rcases absTrace_char2_eq_zero_or_one hm hcard x with h0 | h1
    · rw [if_pos h0, h0]; ring
    · rw [if_neg (by rw [h1]; exact one_ne_zero), h1, char2_add_self]; ring
  constructor
  · intro htrγ
    have hcount : ∀ a b : F,
        cDiffCount Ffn c a b = cDiffCount (fun x => f.eval x) c (if absTrace 2 m a = 0 then a else a + γ) b := by
      intro a b
      unfold cDiffCount
      let sw : F → F := fun x => if absTrace 2 m x = 0 then x else x + γ
      have hsw_inv : ∀ x : F, sw (sw x) = x := by
        intro x
        dsimp only [sw]
        by_cases hx : absTrace 2 m x = 0
        · simp [hx]
        · have htr : absTrace 2 m (x + γ) ≠ 0 := by
            rw [absTrace_add Nat.prime_two, htrγ, add_zero]; exact hx
          simp [hx, htr, add_assoc, char2_add_self]
      have hsw_val : ∀ x : F, Ffn x = f.eval (sw x) := fun x => by
        rw [hFfn]; dsimp only [sw]; split_ifs <;> rfl
      have hsw_add : ∀ x : F, sw (x + a) = sw x + (if absTrace 2 m a = 0 then a else a + γ) := by
        intro x
        dsimp only [sw]
        have htra := absTrace_add Nat.prime_two (m := m) x a
        rcases absTrace_char2_eq_zero_or_one hm hcard x with hx0 | hx1 <;>
        rcases absTrace_char2_eq_zero_or_one hm hcard a with ha0 | ha1
        · rw [hx0, ha0, add_zero] at htra
          simp [hx0, ha0, htra]
        · rw [hx0, ha1, zero_add] at htra
          simp [hx0, ha1, htra, one_ne_zero, add_assoc]
        · rw [hx1, ha0, add_zero] at htra
          simp [hx1, ha0, htra, one_ne_zero, add_assoc, add_comm γ a]
        · rw [hx1, ha1, char2_add_self] at htra
          simp only [hx1, ha1, htra, one_ne_zero, ↓reduceIte]
          calc x + a = x + a + (γ + γ) := by rw [char2_add_self, add_zero]
            _ = x + γ + (a + γ) := by ring
      refine Finset.card_bij (fun x _ => sw x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [← hsw_add, ← hsw_val, ← hsw_val]
        exact hx
      · intro x1 _ x2 _ h
        have := congrArg sw h
        rwa [hsw_inv, hsw_inv] at this
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨sw y, ?_, hsw_inv y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hsw_val, hsw_val, hsw_add, hsw_inv]
        exact hy
    rw [← hf]
    apply le_antisymm
    · rw [cDiffUniformity_le_iff]
      intro a b
      rw [hcount]
      exact (cDiffUniformity_le_iff _ c _).mp le_rfl _ _
    · rw [cDiffUniformity_le_iff]
      intro a b
      let a' : F := if absTrace 2 m a = 0 then a else a + γ
      have ha' : (if absTrace 2 m a' = 0 then a' else a' + γ) = a := by
        dsimp only [a']
        by_cases ha : absTrace 2 m a = 0
        · simp [ha]
        · have htr : absTrace 2 m (a + γ) ≠ 0 := by
            rw [absTrace_add Nat.prime_two, htrγ, add_zero]; exact ha
          simp [ha, htr, add_assoc, char2_add_self]
      have hc' := hcount a' b
      rw [ha'] at hc'
      rw [← hc']
      exact (cDiffUniformity_le_iff _ c _).mp le_rfl a' b
  · intro htrγ_ne
    have htrγ1 : absTrace 2 m γ = 1 := (absTrace_char2_eq_zero_or_one hm hcard γ).resolve_left htrγ_ne
    rw [cDiffUniformity_le_iff]
    intro a b
    have hle_f : ∀ a' : F, cDiffCount (fun x => f.eval x) c a' b ≤ δ := fun a' =>
      (cDiffUniformity_le_iff _ c δ).mp (le_of_eq hf) a' b
    let S := Finset.univ.filter (fun x : F => Ffn (x + a) - c * Ffn x = b)
    have hsplit : S.card =
        (S.filter (fun x : F => absTrace 2 m x = 0)).card +
        (S.filter (fun x : F => absTrace 2 m x ≠ 0)).card :=
      (Finset.card_filter_add_card_filter_not (s := S) (fun x : F => absTrace 2 m x = 0)).symm
    change S.card ≤ 2 * δ
    rw [hsplit]
    have h0_le : (S.filter (fun x : F => absTrace 2 m x = 0)).card ≤ δ := by
      let a0 : F := if absTrace 2 m a = 0 then a else a + γ
      refine (Finset.card_le_card_of_injOn (fun x => x) ?_ (fun _ _ _ _ h => h)).trans (hle_f a0)
      intro x hx
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with ⟨hFeq, hx0⟩
      rw [hFfn, hFfn, if_pos hx0] at hFeq
      have htra : absTrace 2 m (x + a) = absTrace 2 m a := by
        rw [absTrace_add Nat.prime_two, hx0, zero_add]
      rw [htra] at hFeq
      dsimp only [a0]
      split_ifs at hFeq ⊢
      · exact hFeq
      · simpa [add_assoc] using hFeq
    have h1_le : (S.filter (fun x : F => absTrace 2 m x ≠ 0)).card ≤ δ := by
      let a1 : F := if absTrace 2 m a = 0 then a else a + γ
      refine (Finset.card_le_card_of_injOn (fun x => x + γ) ?_ (fun _ _ _ _ h => add_right_cancel h)).trans (hle_f a1)
      intro x hx
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with ⟨hFeq, hxne⟩
      have hx1 : absTrace 2 m x = 1 := (absTrace_char2_eq_zero_or_one hm hcard x).resolve_left hxne
      rw [hFfn, hFfn, if_neg hxne] at hFeq
      have htra : absTrace 2 m (x + a) = 1 + absTrace 2 m a := by
        rw [absTrace_add Nat.prime_two, hx1]
      dsimp only [a1]
      rcases absTrace_char2_eq_zero_or_one hm hcard a with ha0 | ha1
      · have hne' : absTrace 2 m (x + a) ≠ 0 := by rw [htra, ha0, add_zero]; exact one_ne_zero
        rw [if_neg hne'] at hFeq
        rw [if_pos ha0]
        simpa [add_assoc, add_comm a γ] using hFeq
      · have h0' : absTrace 2 m (x + a) = 0 := by rw [htra, ha1, char2_add_self]
        rw [if_pos h0'] at hFeq
        rw [if_neg (by rw [ha1]; exact one_ne_zero)]
        have hxa : x + γ + (a + γ) = x + a := by
          calc x + γ + (a + γ) = x + a + (γ + γ) := by ring
            _ = x + a := by rw [char2_add_self, add_zero]
        rw [hxa]
        exact hFeq
    omega
theorem refute_claim_5 : ¬ claim_5 := by
  intro h5
  have hcard : Fintype.card F4 = 2 ^ 2 := by decide
  let c : F4 := ⟨0, 1⟩
  let γ : F4 := ⟨1, 0⟩
  let G : F4 → F4 := fun x => x
  let f : F4 → F4 := fun x => if x.a = 0 then ⟨0, 0⟩ else ⟨1, 0⟩
  let invG : F4 → F4 → F4 := fun a y => (y + a) * ⟨0, 1⟩
  have hc : c ≠ 1 := by decide
  have hG : cDiffUniformity G c = 1 := by decide
  have hinv : ∀ a x : F4, invG a (G (x + a) - c * G x) = x ∧ G (invG a x + a) - c * G (invG a x) = x := by decide
  have hf : ∀ x : F4, f x ^ 2 = f x := by decide
  have hiff := (h5 2 2 Nat.prime_two (by omega) F4 hcard c γ hc G f invG hG hinv hf).1 rfl
  have hrhs : ∀ a y : F4,
      (f (invG a (y + γ) + a) - c * f (invG a (y + γ))) =
      (f (invG a y + a) - c * f (invG a y)) := by decide
  have hpcn : cDiffUniformity (fun x => G x + γ * f x) c = 1 := hiff.mpr hrhs
  have hne : cDiffUniformity (fun x => G x + γ * f x) c ≠ 1 := by decide
  exact hne hpcn
lemma quad_filter_card_le_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {A B C : F} (hA : A ≠ 0) :
    (Finset.univ.filter (fun x : F => A * x ^ 2 + B * x + C = 0)).card ≤ 2 := by
  by_contra hgt
  push_neg at hgt
  obtain ⟨x1, hx1, x2, hx2, x3, hx3, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2 hx3
  have h12' : A * (x2 + x1) + B = 0 := by
    have hd : (x2 - x1) * (A * (x2 + x1) + B) = 0 := by linear_combination hx2 - hx1
    exact (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr h12.symm)
  have h13' : A * (x3 + x1) + B = 0 := by
    have hd : (x3 - x1) * (A * (x3 + x1) + B) = 0 := by linear_combination hx3 - hx1
    exact (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr h13.symm)
  have h23' : A * (x3 - x2) = 0 := by linear_combination h13' - h12'
  exact h23 (sub_eq_zero.mp ((mul_eq_zero.mp h23').resolve_left hA)).symm

lemma char2_quad_no_sol_of_trace_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 0 < m) (hcard : Fintype.card F = 2 ^ m)
    {a b : F} (ha : a ≠ 0) (htr : absTrace 2 m (b / a ^ 2) ≠ 0) (x : F) :
    x ^ 2 + a * x + b ≠ 0 := by
  haveI : CharP F 2 := charP_of_card_pow Nat.prime_two hm hcard
  intro hx
  have h1 : (x / a) ^ 2 + x / a = b / a ^ 2 := by
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
    have h0 : (x / a) ^ 2 + x / a - b / a ^ 2 = (x ^ 2 + a * x - b) / a ^ 2 := by field_simp
    rw [char2_sub_eq_add, char2_sub_eq_add, hx, zero_div] at h0
    calc (x / a) ^ 2 + x / a
        = ((x / a) ^ 2 + x / a + b / a ^ 2) + b / a ^ 2 := by
            rw [add_assoc, char2_add_self, add_zero]
      _ = b / a ^ 2 := by rw [h0, zero_add]
  have htr0 := absTrace_char2_sq_add_self hm hcard (x / a)
  rw [h1] at htr0
  exact htr htr0

lemma absTrace_pow_p_pow {F : Type*} [Field F] [Fintype F] {p m : ℕ}
    (hp : Nat.Prime p) (hm : 0 < m) (hcard : Fintype.card F = p ^ m) (k : ℕ) (x : F) :
    absTrace p m (x ^ (p ^ k)) = absTrace p m x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, absTrace_pow_p hp hm hcard, ih]

lemma evalLinPoly_add {E : Type*} [CommRing E] {p d : ℕ} (hp : Nat.Prime p) [CharP E p]
    (coeff : Fin d → E) (x y : E) :
    evalLinPoly p coeff (x + y) = evalLinPoly p coeff x + evalLinPoly p coeff y := by
  unfold evalLinPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_pow_p_pow hp, mul_add]

lemma evalLinPoly_zero {E : Type*} [CommRing E] {p d : ℕ} (hp : Nat.Prime p)
    (coeff : Fin d → E) : evalLinPoly p coeff 0 = 0 := by
  unfold evalLinPoly
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [zero_pow (pow_ne_zero _ hp.ne_zero), mul_zero]

lemma evalLinPoly_pow_q {E : Type*} [CommRing E] {p m d : ℕ} (hp : Nat.Prime p) [CharP E p]
    (coeff : Fin d → E) (hcoeff : ∀ i, coeff i ^ (p ^ m) = coeff i) (x : E) :
    (evalLinPoly p coeff x) ^ (p ^ m) = evalLinPoly p coeff (x ^ (p ^ m)) := by
  unfold evalLinPoly
  rw [sum_pow_p_pow hp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, hcoeff i, ← pow_mul x, ← pow_mul x, mul_comm (p ^ (i : ℕ))]

lemma evalLinPoly_comm_relTrace {E : Type*} [CommRing E] {p m n d : ℕ} (hp : Nat.Prime p) [CharP E p]
    (coeff : Fin d → E) (hcoeff : ∀ i, coeff i ^ (p ^ m) = coeff i) (x : E) :
    relTrace (p ^ m) n (evalLinPoly p coeff x) = evalLinPoly p coeff (relTrace (p ^ m) n x) := by
  have hpowj : ∀ j : ℕ, (evalLinPoly p coeff x) ^ ((p ^ m) ^ j) = evalLinPoly p coeff (x ^ ((p ^ m) ^ j)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_mul, ih, evalLinPoly_pow_q hp coeff hcoeff, ← pow_mul, ← pow_succ]
  unfold relTrace
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → E),
      evalLinPoly p coeff (∑ j ∈ s, f j) = ∑ j ∈ s, evalLinPoly p coeff (f j) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp [evalLinPoly_zero hp]
    | insert a s ha ih => rw [Finset.sum_insert ha, evalLinPoly_add hp, ih, Finset.sum_insert ha]
  rw [hsum]
  exact Finset.sum_congr rfl fun j _ => hpowj j

theorem prove_claim_6 : claim_6 := by
  intro k m hm F _ _ _ hcard γ c d hγd hc1 hc_cond
  haveI : CharP F 2 := charP_of_card_pow Nat.prime_two (by omega) hcard
  have hd_dvd : d ∣ 2 ^ k + 1 := Nat.gcd_dvd_left _ _
  have hγk1 : γ ^ (2 ^ k + 1) = 1 := by
    obtain ⟨r, hr⟩ := hd_dvd
    rw [hr, pow_mul, hγd, one_pow]
  have hγ2k : γ ^ (2 ^ (2 * k)) = γ := by
    have hγne : γ ≠ 0 := by
      intro h0; subst h0
      have : (0 : F) = 1 := by simpa [zero_pow (by positivity : 2 ^ k + 1 ≠ 0)] using hγk1
      exact zero_ne_one this
    have h1 : γ ^ (2 ^ k) = γ⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [pow_succ] using hγk1)
    calc γ ^ (2 ^ (2 * k)) = (γ ^ (2 ^ k)) ^ (2 ^ k) := by rw [← pow_mul, ← pow_add, two_mul]
      _ = (γ⁻¹) ^ (2 ^ k) := by rw [h1]
      _ = (γ ^ (2 ^ k))⁻¹ := inv_pow γ (2 ^ k)
      _ = (γ⁻¹)⁻¹ := by rw [h1]
      _ = γ := inv_inv γ
  have h1pc_ne : (1 : F) + c ≠ 0 := by
    intro h0
    apply hc1
    calc c = (1 + c) + 1 := by rw [add_comm (1 : F) c, add_assoc, char2_add_self, add_zero]
      _ = 1 := by rw [h0, zero_add]
  have hc2k : c ^ (2 ^ (2 * k)) = c := by
    rcases hc_cond with rfl | hcd
    · exact zero_pow (by positivity)
    · have hck1 : c ^ (2 ^ k + 1) = 1 := by
        obtain ⟨r, hr⟩ := hd_dvd
        rw [hr, pow_mul, hcd, one_pow]
      have hcne : c ≠ 0 := by
        intro h0; subst h0
        have : (0 : F) = 1 := by simpa [zero_pow (by positivity : 2 ^ k + 1 ≠ 0)] using hck1
        exact zero_ne_one this
      have h1 : c ^ (2 ^ k) = c⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [pow_succ] using hck1)
      calc c ^ (2 ^ (2 * k)) = (c ^ (2 ^ k)) ^ (2 ^ k) := by rw [← pow_mul, ← pow_add, two_mul]
        _ = (c⁻¹) ^ (2 ^ k) := by rw [h1]
        _ = (c ^ (2 ^ k))⁻¹ := inv_pow c (2 ^ k)
        _ = (c⁻¹)⁻¹ := by rw [h1]
        _ = c := inv_inv c
  have htr1 : absTrace 2 (2 * m) (1 : F) = 0 := by
    unfold absTrace
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    rw [Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul]
  have htr_inv_1pc : ∀ (hcd : c ^ d = 1), absTrace 2 (2 * m) (1 / (1 + c) ^ (2 ^ k + 1)) = 0 := by
    intro hcd
    have hck1 : c ^ (2 ^ k + 1) = 1 := by
      obtain ⟨r, hr⟩ := hd_dvd
      rw [hr, pow_mul, hcd, one_pow]
    have hcne : c ≠ 0 := by
      intro h0; subst h0
      have : (0 : F) = 1 := by simpa [zero_pow (by positivity : 2 ^ k + 1 ≠ 0)] using hck1
      exact zero_ne_one this
    have hck : c ^ (2 ^ k) = c⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [pow_succ] using hck1)
    have hpow_eq : (1 + c) ^ (2 ^ k + 1) = (1 + c) ^ 2 / c := by
      have h20 : (2 : F) = 0 := CharP.cast_eq_zero F 2
      have h1 : (1 + c) ^ (2 ^ k + 1) = (1 + c) ^ (2 ^ k) * (1 + c) := pow_succ _ _
      rw [h1, add_pow_p_pow Nat.prime_two, one_pow, hck]
      field_simp
      grind
    have hdecomp : 1 / (1 + c) ^ (2 ^ k + 1) = (1 / (1 + c)) ^ 2 + (1 / (1 + c)) := by
      rw [hpow_eq]
      have h20 : (2 : F) = 0 := CharP.cast_eq_zero F 2
      field_simp
      linear_combination -h20
    rw [hdecomp]
    exact absTrace_char2_sq_add_self (by omega) hcard (1 / (1 + c))
  have htr_shift : ∀ (z t : F), (t = 0 ∨ t = 1 ∨ t = c ∨ t = 1 + c) →
      absTrace 2 (2 * m) ((z + t * γ / (1 + c)) ^ (2 ^ k + 1)) =
      absTrace 2 (2 * m) (z ^ (2 ^ k + 1)) := by
    intro z t ht
    let w : F := t * γ / (1 + c)
    have hw2k : w ^ (2 ^ (2 * k)) = w := by
      dsimp only [w]
      rw [div_pow, mul_pow, hγ2k, add_pow_p_pow Nat.prime_two, one_pow, hc2k]
      have ht2k : t ^ (2 ^ (2 * k)) = t := by
        rcases ht with rfl | rfl | rfl | rfl
        · exact zero_pow (by positivity)
        · exact one_pow _
        · exact hc2k
        · rw [add_pow_p_pow Nat.prime_two, one_pow, hc2k]
      rw [ht2k]
    have hexp : (z + w) ^ (2 ^ k + 1) = z ^ (2 ^ k + 1) + (z * w ^ (2 ^ k) + z ^ (2 ^ k) * w) + w ^ (2 ^ k + 1) := by
      have h1 : (z + w) ^ (2 ^ k + 1) = (z + w) ^ (2 ^ k) * (z + w) := pow_succ _ _
      rw [h1, add_pow_p_pow Nat.prime_two]
      have hz : z ^ (2 ^ k + 1) = z ^ (2 ^ k) * z := pow_succ _ _
      have hw : w ^ (2 ^ k + 1) = w ^ (2 ^ k) * w := pow_succ _ _
      rw [hz, hw]; ring
    have hcross : absTrace 2 (2 * m) (z * w ^ (2 ^ k) + z ^ (2 ^ k) * w) = 0 := by
      rw [absTrace_add Nat.prime_two]
      have h1 : absTrace 2 (2 * m) (z * w ^ (2 ^ k)) = absTrace 2 (2 * m) ((z * w ^ (2 ^ k)) ^ (2 ^ k)) :=
        (absTrace_pow_p_pow Nat.prime_two (by omega) hcard k _).symm
      rw [h1, mul_pow, ← pow_mul, ← pow_add, ← two_mul, hw2k, char2_add_self]
    have hw_tr : absTrace 2 (2 * m) (w ^ (2 ^ k + 1)) = 0 := by
      dsimp only [w]
      rcases ht with rfl | rfl | htc | ht1c
      · simp [zero_pow (by positivity : 2 ^ k + 1 ≠ 0), absTrace]
      · rw [one_mul, div_pow, hγk1]
        rcases hc_cond with hc0 | hcd
        · rw [hc0]; simpa [add_zero, one_pow, div_one] using htr1
        · exact htr_inv_1pc hcd
      · rw [htc]
        rcases hc_cond with hc0 | hcd
        · rw [hc0]; simp [zero_pow (by positivity : 2 ^ k + 1 ≠ 0), absTrace]
        · have hck1 : c ^ (2 ^ k + 1) = 1 := by
            obtain ⟨r, hr⟩ := hd_dvd
            rw [hr, pow_mul, hcd, one_pow]
          rw [div_pow, mul_pow, hck1, hγk1, one_mul]
          exact htr_inv_1pc hcd
      · rw [ht1c, mul_div_cancel_left₀ γ h1pc_ne, hγk1]
        exact htr1
    rw [hexp, absTrace_add Nat.prime_two, absTrace_add Nat.prime_two, hcross, hw_tr, add_zero, add_zero]
  rw [cDiffUniformity_eq_one_iff]
  intro a
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro x1 x2 heq
  let b : F := (x1 + a + γ * absTrace 2 (2 * m) ((x1 + a) ^ (2 ^ k + 1))) -
    c * (x1 + γ * absTrace 2 (2 * m) (x1 ^ (2 ^ k + 1)))
  have hsol : ∀ x : F,
      (x + a + γ * absTrace 2 (2 * m) ((x + a) ^ (2 ^ k + 1))) -
        c * (x + γ * absTrace 2 (2 * m) (x ^ (2 ^ k + 1))) = b →
      x = (a + b) / (1 + c) + (absTrace 2 (2 * m) (((a * c + b) / (1 + c)) ^ (2 ^ k + 1)) +
        c * absTrace 2 (2 * m) (((a + b) / (1 + c)) ^ (2 ^ k + 1))) * γ / (1 + c) := by
    intro x hx
    let s1 : F := absTrace 2 (2 * m) ((x + a) ^ (2 ^ k + 1))
    let s0 : F := absTrace 2 (2 * m) (x ^ (2 ^ k + 1))
    let t : F := s1 + c * s0
    have ht_cases : t = 0 ∨ t = 1 ∨ t = c ∨ t = 1 + c := by
      dsimp only [t]
      rcases absTrace_char2_eq_zero_or_one (by omega) hcard ((x + a) ^ (2 ^ k + 1)) with h1 | h1 <;>
      rcases absTrace_char2_eq_zero_or_one (by omega) hcard (x ^ (2 ^ k + 1)) with h0 | h0 <;>
      simp [s1, s0, h1, h0]
    have hx_eq : x = (a + b) / (1 + c) + t * γ / (1 + c) := by
      have hsub : (1 + c) * x = (a + b) + t * γ := by
        have hx' := hx
        rw [char2_sub_eq_add] at hx'
        have h1 : (1 + c) * x + (a + t * γ) = b := by
          dsimp only [t, s1, s0]; linear_combination hx'
        calc (1 + c) * x = ((1 + c) * x + (a + t * γ)) + (a + t * γ) := by
              rw [add_assoc, char2_add_self, add_zero]
          _ = b + (a + t * γ) := by rw [h1]
          _ = (a + b) + t * γ := by ring
      calc x = ((1 + c) * x) / (1 + c) := (mul_div_cancel_left₀ x h1pc_ne).symm
        _ = ((a + b) + t * γ) / (1 + c) := by rw [hsub]
        _ = (a + b) / (1 + c) + t * γ / (1 + c) := add_div _ _ _
    have hxa_eq : x + a = (a * c + b) / (1 + c) + t * γ / (1 + c) := by
      rw [hx_eq]
      have h20 : (2 : F) = 0 := CharP.cast_eq_zero F 2
      field_simp
      linear_combination a * h20
    have hs0_val : s0 = absTrace 2 (2 * m) (((a + b) / (1 + c)) ^ (2 ^ k + 1)) := by
      dsimp only [s0]
      rw [hx_eq]
      exact htr_shift _ t ht_cases
    have hs1_val : s1 = absTrace 2 (2 * m) (((a * c + b) / (1 + c)) ^ (2 ^ k + 1)) := by
      dsimp only [s1]
      rw [hxa_eq]
      exact htr_shift _ t ht_cases
    rw [hx_eq]
    dsimp only [t]
    rw [hs1_val, hs0_val]
  exact (hsol x1 rfl).trans (hsol x2 heq.symm).symm

theorem prove_claim_7 : claim_7 := by
  intro p m n d hp hm hn E _ _ _ hcard coeff hcoeff hLbij γ c hγ htrγ hc1 htrLγ
  haveI : CharP E p := charP_of_card_pow hp (Nat.mul_pos hm hn) (by rw [hcard, ← pow_mul])
  let q := p ^ m
  have hq1 : 1 < q := Nat.one_lt_pow (Nat.ne_of_gt hm) hp.one_lt
  let L : E → E := evalLinPoly p coeff
  let Tr : E → E := relTrace q n
  let Ffn : E → E := fun x => L x + L γ * (Tr x) ^ (q - 1)
  have hL0 : L 0 = 0 := evalLinPoly_zero hp coeff
  have hL_comm : ∀ x : E, Tr (L x) = L (Tr x) := fun x => evalLinPoly_comm_relTrace hp coeff hcoeff x
  have hTr_add : ∀ x y : E, Tr (x + y) = Tr x + Tr y := fun x y => relTrace_add hp x y
  have hTr_sub : ∀ x y : E, Tr (x - y) = Tr x - Tr y := fun x y => by
    have h := hTr_add (x - y) y
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  have hTr_neg : ∀ x : E, Tr (-x) = -Tr x := fun x => by
    have h := hTr_add (-x) x
    rw [neg_add_cancel] at h
    have h0 : Tr 0 = 0 := by
      dsimp only [Tr, relTrace]
      refine Finset.sum_eq_zero fun j _ => zero_pow (pow_ne_zero j (by omega))
    rw [h0] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have htrγ' : Tr γ = 0 := htrγ
  have htrLγ' : Tr (L γ / (1 - c)) = 0 := htrLγ
  have hTr_Lγ : Tr (L γ) = 0 := by rw [hL_comm, htrγ', hL0]
  have h1mc : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.symm
  have hTr_cLγ : Tr (c * L γ / (1 - c)) = 0 := by
    have heq : c * L γ / (1 - c) = L γ / (1 - c) - L γ := by field_simp; ring
    rw [heq, hTr_sub, htrLγ', hTr_Lγ, sub_self]
  have hTr_pow : ∀ x : E, (Tr x) ^ (q - 1) = if Tr x = 0 then 0 else 1 := by
    intro x
    by_cases hx : Tr x = 0
    · rw [if_pos hx, hx, zero_pow (by omega)]
    · rw [if_neg hx]
      have hq_eq : (Tr x) ^ q = Tr x := relTrace_in_subfield hp hm hn hcard x
      have h1 : (Tr x) ^ (q - 1) * Tr x = 1 * Tr x := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), hq_eq, one_mul]
      exact mul_right_cancel₀ hx h1
  rw [cDiffUniformity_eq_one_iff]
  intro a
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro x1 x2 heq
  let b : E := Ffn (x1 + a) - c * Ffn x1
  have hsol : ∀ x : E, Ffn (x + a) - c * Ffn x = b →
      L x = (b - L a) / (1 - c) -
        ((if Tr ((b - L a) / (1 - c)) + Tr (L a) = 0 then (0 : E) else 1) -
          c * (if Tr ((b - L a) / (1 - c)) = 0 then (0 : E) else 1)) * L γ / (1 - c) := by
    intro x hx
    let i1 : E := if Tr (x + a) = 0 then 0 else 1
    let i0 : E := if Tr x = 0 then 0 else 1
    have hLx : L x = (b - L a) / (1 - c) - (i1 - c * i0) * L γ / (1 - c) := by
      have hLadd : L (x + a) = L x + L a := evalLinPoly_add hp coeff x a
      have hFxa : Ffn (x + a) = L x + L a + i1 * L γ := by
        dsimp only [Ffn, i1]
        rw [hLadd, hTr_pow, mul_comm (L γ)]
      have hFx : Ffn x = L x + i0 * L γ := by
        dsimp only [Ffn, i0]
        rw [hTr_pow, mul_comm (L γ)]
      rw [hFxa, hFx] at hx
      have h1 : (1 - c) * L x = (b - L a) - (i1 - c * i0) * L γ := by linear_combination hx
      calc L x = ((1 - c) * L x) / (1 - c) := (mul_div_cancel_left₀ _ h1mc).symm
        _ = ((b - L a) - (i1 - c * i0) * L γ) / (1 - c) := by rw [h1]
        _ = (b - L a) / (1 - c) - (i1 - c * i0) * L γ / (1 - c) := sub_div _ _ _
    have hTr_err : Tr ((i1 - c * i0) * L γ / (1 - c)) = 0 := by
      have hsplit : (i1 - c * i0) * L γ / (1 - c) = i1 * (L γ / (1 - c)) - i0 * (c * L γ / (1 - c)) := by
        ring
      rw [hsplit, hTr_sub]
      have h1 : Tr (i1 * (L γ / (1 - c))) = 0 := by
        dsimp only [i1]; split_ifs
        · rw [zero_mul]
          dsimp only [Tr, relTrace]
          exact Finset.sum_eq_zero fun j _ => zero_pow (pow_ne_zero j (by omega))
        · rw [one_mul]; exact htrLγ'
      have h2 : Tr (i0 * (c * L γ / (1 - c))) = 0 := by
        dsimp only [i0]; split_ifs
        · rw [zero_mul]
          dsimp only [Tr, relTrace]
          exact Finset.sum_eq_zero fun j _ => zero_pow (pow_ne_zero j (by omega))
        · rw [one_mul]; exact hTr_cLγ
      rw [h1, h2, sub_self]
    have hTrLx : L (Tr x) = Tr ((b - L a) / (1 - c)) := by
      rw [← hL_comm, hLx, hTr_sub, hTr_err, sub_zero]
    have hTrLxa : L (Tr (x + a)) = Tr ((b - L a) / (1 - c)) + Tr (L a) := by
      have hLadd : L (x + a) = L x + L a := evalLinPoly_add hp coeff x a
      rw [← hL_comm, hLadd, hTr_add, hL_comm, hTrLx]
    have hi0_eq : (Tr x = 0) ↔ (Tr ((b - L a) / (1 - c)) = 0) := by
      rw [← hTrLx]
      exact ⟨fun h => by rw [h, hL0], fun h => hLbij.1 (h.trans hL0.symm)⟩
    have hi1_eq : (Tr (x + a) = 0) ↔ (Tr ((b - L a) / (1 - c)) + Tr (L a) = 0) := by
      rw [← hTrLxa]
      exact ⟨fun h => by rw [h, hL0], fun h => hLbij.1 (h.trans hL0.symm)⟩
    rw [hLx]
    dsimp only [i1, i0]
    simp only [hi0_eq, hi1_eq]
  exact hLbij.1 ((hsol x1 rfl).trans (hsol x2 heq.symm).symm)

lemma coprime_two_pow_add_one_two_pow_sub_one {m k : ℕ} (hm : 0 < m) (hodd : Odd (m / Nat.gcd m k)) :
    Nat.Coprime (2 ^ k + 1) (2 ^ m - 1) := by
  let d := Nat.gcd m k
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left k hm
  have hdm : d ∣ m := Nat.gcd_dvd_left m k
  have hdk : d ∣ k := Nat.gcd_dvd_right m k
  let g := Nat.gcd (2 ^ k + 1) (2 ^ m - 1)
  have hg1 : g ∣ 2 ^ k + 1 := Nat.gcd_dvd_left _ _
  have hg2 : g ∣ 2 ^ m - 1 := Nat.gcd_dvd_right _ _
  have h2k_fac : 2 ^ (2 * k) - 1 = (2 ^ k - 1) * (2 ^ k + 1) := by
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    zify [hpos, (Nat.one_le_two_pow : 1 ≤ 2 ^ (2 * k))]
    rw [pow_mul']; ring
  have hg_2k : g ∣ 2 ^ (2 * k) - 1 := by
    rw [h2k_fac]
    exact dvd_mul_of_dvd_right hg1 _
  have hgcd_2k_m : Nat.gcd (2 * k) m = d := by
    obtain ⟨m', hm'⟩ := hdm
    obtain ⟨k', hk'⟩ := hdk
    have hm'_eq : m / d = m' := by rw [hm', Nat.mul_div_cancel_left _ hd_pos]
    have hodd_m' : Odd m' := hm'_eq ▸ hodd
    have hcop_km : Nat.Coprime k' m' := by
      have h1 : d = Nat.gcd (d * m') (d * k') := by rw [← hm', ← hk']
      rw [Nat.gcd_mul_left] at h1
      have h2 : Nat.gcd m' k' = 1 := by
        have := congrArg (· / d) h1
        simpa [Nat.mul_div_cancel_left _ hd_pos, Nat.div_self hd_pos] using this.symm
      rw [Nat.coprime_comm]
      exact h2
    have hcop_2m : Nat.Coprime 2 m' := Nat.coprime_two_left.mpr hodd_m'
    have hcop_2km : Nat.Coprime (2 * k') m' := hcop_2m.mul_left hcop_km
    calc Nat.gcd (2 * k) m = Nat.gcd (d * (2 * k')) (d * m') := by rw [hk', hm']; ring_nf
      _ = d * Nat.gcd (2 * k') m' := Nat.gcd_mul_left d (2 * k') m'
      _ = d * 1 := by rw [hcop_2km]
      _ = d := mul_one d
  have hg_d : g ∣ 2 ^ d - 1 := by
    have h1 : g ∣ Nat.gcd (2 ^ (2 * k) - 1) (2 ^ m - 1) := Nat.dvd_gcd hg_2k hg2
    rwa [Nat.pow_sub_one_gcd_pow_sub_one, hgcd_2k_m] at h1
  have hg_ksub : g ∣ 2 ^ k - 1 := dvd_trans hg_d (Nat.pow_sub_one_dvd_pow_sub_one 2 hdk)
  have hg_2 : g ∣ 2 := by
    have hsub : (2 ^ k + 1) - (2 ^ k - 1) = 2 := by
      have := (Nat.one_le_two_pow : 1 ≤ 2 ^ k); omega
    rw [← hsub]
    exact Nat.dvd_sub hg1 hg_ksub
  have hg_odd : Odd g := by
    have h2m_odd : Odd (2 ^ m - 1) := by
      have h2m_even : Even (2 ^ m) := by
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
        exact ⟨2 ^ m', by rw [pow_succ', two_mul]⟩
      obtain ⟨r, hr⟩ := h2m_even
      have hrpos : 0 < r := by
        have : 0 < 2 ^ m := by positivity
        omega
      exact ⟨r - 1, by omega⟩
    exact h2m_odd.of_dvd_nat hg2
  rcases (Nat.dvd_prime Nat.prime_two).mp hg_2 with h1 | h2
  · exact h1
  · exfalso
    rw [h2] at hg_odd
    exact (Nat.not_odd_iff_even.mpr even_two) hg_odd

theorem prove_claim_8 : claim_8 := by
  intro m k hm hk hodd F _ _ _ hcard γ c hγ hcd hc1
  haveI : CharP F 2 := charP_of_card_pow Nat.prime_two hm hcard
  let d := Nat.gcd m k
  have hck : c ^ (2 ^ k) = c := by
    obtain ⟨r, hr⟩ := Nat.gcd_dvd_right m k
    rw [hr, pow_mul]
    have hiter : ∀ t : ℕ, c ^ ((2 ^ d) ^ t) = c := fun t => by
      induction t with
      | zero => simp
      | succ t ih => rw [pow_succ, pow_mul, ih, hcd]
    exact hiter r
  have h1pc_ne : (1 : F) + c ≠ 0 := by
    intro h0; apply hc1
    calc c = (1 + c) + 1 := by rw [add_comm (1 : F) c, add_assoc, char2_add_self, add_zero]
      _ = 1 := by rw [h0, zero_add]
  have h1pc_k : (1 + c) ^ (2 ^ k) = 1 + c := by
    rw [add_pow_p_pow Nat.prime_two, one_pow, hck]
  have hpow_inj : Function.Injective (fun z : F => z ^ (2 ^ k + 1)) := by
    by_cases hm1 : m = 1
    · subst hm1
      intro x y hxy
      dsimp only at hxy
      by_cases hx : x = 0 <;> by_cases hy : y = 0
      · rw [hx, hy]
      · have hy1 : y = 1 := by simpa using pow_card_sub_one_eq_one_of_ne_zero hcard hy
        rw [hx, hy1, zero_pow (by positivity), one_pow] at hxy
        exact absurd hxy zero_ne_one
      · have hx1 : x = 1 := by simpa using pow_card_sub_one_eq_one_of_ne_zero hcard hx
        rw [hx1, hy, zero_pow (by positivity), one_pow] at hxy
        exact absurd hxy.symm zero_ne_one
      · have hx1 : x = 1 := by simpa using pow_card_sub_one_eq_one_of_ne_zero hcard hx
        have hy1 : y = 1 := by simpa using pow_card_sub_one_eq_one_of_ne_zero hcard hy
        rw [hx1, hy1]
    · have hgt : 1 < 2 ^ m - 1 := by
        have : 4 ≤ 2 ^ m := calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hcop : Nat.Coprime (2 ^ k + 1) (2 ^ m - 1) :=
        coprime_two_pow_add_one_two_pow_sub_one hm hodd
      have hmod_inv : ∃ r : ℕ, (2 ^ k + 1) * r % (2 ^ m - 1) = 1 := by
        refine ⟨(Nat.gcdA (2 ^ k + 1) (2 ^ m - 1) % ((2 ^ m - 1 : ℕ) : ℤ)).toNat, ?_⟩
        have hbez : ((2 ^ k + 1 : ℕ) : ℤ) * Nat.gcdA (2 ^ k + 1) (2 ^ m - 1) +
            ((2 ^ m - 1 : ℕ) : ℤ) * Nat.gcdB (2 ^ k + 1) (2 ^ m - 1) = 1 := by
          have h := Nat.gcd_eq_gcd_ab (2 ^ k + 1) (2 ^ m - 1)
          rw [hcop.gcd_eq_one, Nat.cast_one] at h
          linarith
        have hqpos : (0 : ℤ) < ((2 ^ m - 1 : ℕ) : ℤ) := by omega
        let a0 : ℤ := Nat.gcdA (2 ^ k + 1) (2 ^ m - 1) % ((2 ^ m - 1 : ℕ) : ℤ)
        have ha0_nonneg : 0 ≤ a0 := Int.emod_nonneg _ (ne_of_gt hqpos)
        have ha0_cast : (a0.toNat : ℤ) = a0 := Int.toNat_of_nonneg ha0_nonneg
        have h1 : (((2 ^ k + 1) * a0.toNat : ℕ) : ℤ) % ((2 ^ m - 1 : ℕ) : ℤ) = (1 : ℤ) % ((2 ^ m - 1 : ℕ) : ℤ) := by
          rw [Nat.cast_mul, ha0_cast]
          dsimp only [a0]
          rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
          have h2 : ((2 ^ k + 1 : ℕ) : ℤ) * Nat.gcdA (2 ^ k + 1) (2 ^ m - 1) =
              1 - ((2 ^ m - 1 : ℕ) : ℤ) * Nat.gcdB (2 ^ k + 1) (2 ^ m - 1) := by
            linarith
          rw [h2]
          simp [Int.sub_emod]
        have h1' : (((2 ^ k + 1) * a0.toNat % (2 ^ m - 1) : ℕ) : ℤ) = ((1 % (2 ^ m - 1) : ℕ) : ℤ) := by
          simpa [Int.natCast_emod] using h1
        have h1'' : (2 ^ k + 1) * a0.toNat % (2 ^ m - 1) = 1 % (2 ^ m - 1) := Int.ofNat.inj h1'
        rwa [Nat.mod_eq_of_lt hgt] at h1''
      obtain ⟨r, hr⟩ := hmod_inv
      have hpow_r : ∀ z : F, (z ^ (2 ^ k + 1)) ^ r = z := by
        intro z
        by_cases hz : z = 0
        · subst hz
          have hr_ne : (2 ^ k + 1) * r ≠ 0 := by
            intro h0
            rw [h0, Nat.zero_mod] at hr
            omega
          rw [← pow_mul, zero_pow hr_ne]
        · rw [← pow_mul]
          have hdiv := (Nat.div_add_mod ((2 ^ k + 1) * r) (2 ^ m - 1)).symm
          rw [hdiv, hr, pow_add, pow_mul, pow_card_sub_one_eq_one_of_ne_zero hcard hz, one_pow, one_mul, pow_one]
      intro x y hxy
      dsimp only at hxy
      rw [← hpow_r x, ← hpow_r y, hxy]
  rw [cDiffUniformity_le_iff]
  intro a b
  let Ffn : F → F := fun x => x ^ (2 ^ k + 1) + γ * absTrace 2 m x
  have hcomplete : ∀ x : F,
      Ffn (x + a) - c * Ffn x =
      (1 + c) * (x + a / (1 + c)) ^ (2 ^ k + 1) +
        c * a ^ (2 ^ k + 1) / (1 + c) +
        γ * ((1 + c) * absTrace 2 m x + absTrace 2 m a) := by
    intro x
    dsimp only [Ffn]
    rw [char2_sub_eq_add, absTrace_add Nat.prime_two]
    have hpow1 : (x + a) ^ (2 ^ k + 1) = x ^ (2 ^ k + 1) + a * x ^ (2 ^ k) + a ^ (2 ^ k) * x + a ^ (2 ^ k + 1) := by
      have h1 : (x + a) ^ (2 ^ k + 1) = (x + a) ^ (2 ^ k) * (x + a) := pow_succ _ _
      rw [h1, add_pow_p_pow Nat.prime_two]
      have hx : x ^ (2 ^ k + 1) = x ^ (2 ^ k) * x := pow_succ _ _
      have ha : a ^ (2 ^ k + 1) = a ^ (2 ^ k) * a := pow_succ _ _
      rw [hx, ha]; ring
    have hpow2 : (x + a / (1 + c)) ^ (2 ^ k + 1) =
        x ^ (2 ^ k + 1) + (a / (1 + c)) * x ^ (2 ^ k) + (a ^ (2 ^ k) / (1 + c)) * x + a ^ (2 ^ k + 1) / (1 + c) ^ 2 := by
      have h1 : (x + a / (1 + c)) ^ (2 ^ k + 1) = (x + a / (1 + c)) ^ (2 ^ k) * (x + a / (1 + c)) := pow_succ _ _
      rw [h1, add_pow_p_pow Nat.prime_two, div_pow, h1pc_k]
      have hx : x ^ (2 ^ k + 1) = x ^ (2 ^ k) * x := pow_succ _ _
      have ha : a ^ (2 ^ k + 1) = a ^ (2 ^ k) * a := pow_succ _ _
      rw [hx, ha]; field_simp; ring
    rw [hpow1, hpow2]
    have h20 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    field_simp
    grind
  let S := Finset.univ.filter (fun x : F => Ffn (x + a) - c * Ffn x = b)
  change S.card ≤ 2
  by_contra hgt
  push_neg at hgt
  obtain ⟨x1, hx1, x2, hx2, x3, hx3, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2 hx3
  have hsame : ∀ x y : F,
      Ffn (x + a) - c * Ffn x = b → Ffn (y + a) - c * Ffn y = b →
      absTrace 2 m x = absTrace 2 m y → x = y := by
    intro x y hx hy htr
    rw [hcomplete] at hx hy
    rw [htr] at hx
    have h1 : (1 + c) * (x + a / (1 + c)) ^ (2 ^ k + 1) = (1 + c) * (y + a / (1 + c)) ^ (2 ^ k + 1) := by
      linear_combination hx - hy
    have h2 := mul_left_cancel₀ h1pc_ne h1
    have h3 := hpow_inj h2
    exact add_right_cancel h3
  rcases absTrace_char2_eq_zero_or_one hm hcard x1 with h1 | h1 <;>
  rcases absTrace_char2_eq_zero_or_one hm hcard x2 with h2 | h2 <;>
  rcases absTrace_char2_eq_zero_or_one hm hcard x3 with h3 | h3
  · exact h12 (hsame x1 x2 hx1 hx2 (h1.trans h2.symm))
  · exact h12 (hsame x1 x2 hx1 hx2 (h1.trans h2.symm))
  · exact h13 (hsame x1 x3 hx1 hx3 (h1.trans h3.symm))
  · exact h23 (hsame x2 x3 hx2 hx3 (h2.trans h3.symm))
  · exact h23 (hsame x2 x3 hx2 hx3 (h2.trans h3.symm))
  · exact h13 (hsame x1 x3 hx1 hx3 (h1.trans h3.symm))
  · exact h12 (hsame x1 x2 hx1 hx2 (h1.trans h2.symm))
  · exact h12 (hsame x1 x2 hx1 hx2 (h1.trans h2.symm))

theorem prove_claim_9 : claim_9 := by
  intro p m hp hm E _ _ _ hcard a0 a1 c ha1 hcq hc1
  haveI : CharP E p := charP_of_card_pow (m := m * 2) hp (by omega) (by rw [hcard, ← pow_mul])
  let q := p ^ m
  let Ffn : E → E := fun x => x ^ (q + 1) + a0 * x ^ q + a1 * x
  have h1mc : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.symm
  have h1mc_q : (1 - c) ^ q = 1 - c := by rw [sub_pow_p_pow hp, one_pow, hcq]
  have hq2 : ∀ z : E, (z ^ q) ^ q = z := fun z => by
    rw [← pow_mul, ← sq]
    exact pow_card_eq hcard z
  let w : E := a1 ^ q - a0
  have hw_q : w ^ q = a1 - a0 ^ q := by
    dsimp only [w]
    rw [sub_pow_p_pow hp, hq2]
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply ha1
    have h0 : w ^ q = 0 := by rw [hw0, zero_pow (pow_ne_zero m hp.ne_zero)]
    rw [hw_q] at h0
    exact sub_eq_zero.mp h0
  have hreduce : ∀ a b : E,
      let t : E := -(a0 + a / (1 - c))
      let b' : E := b - Ffn a - ((1 - c) * (t + a0) + a) * t ^ q - ((1 - c) * a1 + a ^ q) * t
      let α : E := b' / ((1 - c) * w ^ (q + 1))
      ∀ z : E, (Ffn (w * z + t + a) - c * Ffn (w * z + t) = b ↔ z ^ (q + 1) + z = α) := by
    intro a b t b' α z
    let y : E := w * z
    have hcoef_yq : (1 - c) * (t + a0) + a = 0 := by
      dsimp only [t]; field_simp; ring
    have hcoef_y : (1 - c) * t ^ q + a ^ q + (1 - c) * a1 = (1 - c) * w ^ q := by
      dsimp only [t]
      have htq : (-(a0 + a / (1 - c))) ^ q = -(a0 ^ q + a ^ q / (1 - c)) := by
        have hneg : ∀ u : E, (-u) ^ q = -(u ^ q) := fun u => by
          have := sub_pow_p_pow hp m (0 : E) u
          simpa [zero_pow (pow_ne_zero m hp.ne_zero)] using this
        rw [hneg, add_pow_p_pow hp, div_pow, h1mc_q]
      rw [htq, hw_q]
      field_simp; ring
    have hdiff : Ffn (y + t + a) - c * Ffn (y + t) - b =
        (1 - c) * y ^ (q + 1) + (1 - c) * w ^ q * y - b' := by
      have hexp : ∀ u v : E, (u + v) ^ (q + 1) = u ^ (q + 1) + v * u ^ q + v ^ q * u + v ^ (q + 1) := by
        intro u v
        have h1 : (u + v) ^ (q + 1) = (u + v) ^ q * (u + v) := pow_succ _ _
        rw [h1, add_pow_p_pow hp]
        have hu : u ^ (q + 1) = u ^ q * u := pow_succ _ _
        have hv : v ^ (q + 1) = v ^ q * v := pow_succ _ _
        rw [hu, hv]; ring
      have hF1 : Ffn (y + t + a) - c * Ffn (y + t) =
          (1 - c) * (y + t) ^ (q + 1) + (a + (1 - c) * a0) * (y + t) ^ q +
          (a ^ q + (1 - c) * a1) * (y + t) + Ffn a := by
        dsimp only [Ffn]
        rw [hexp (y + t) a, add_pow_p_pow hp m (y + t) a]
        ring
      rw [hF1, hexp y t, add_pow_p_pow hp]
      have hlin : (1 - c) * (y ^ (q + 1) + t * y ^ q + t ^ q * y + t ^ (q + 1)) +
          (a + (1 - c) * a0) * (y ^ q + t ^ q) + (a ^ q + (1 - c) * a1) * (y + t) + Ffn a - b =
          (1 - c) * y ^ (q + 1) + ((1 - c) * (t + a0) + a) * y ^ q +
          ((1 - c) * t ^ q + a ^ q + (1 - c) * a1) * y - b' := by
        dsimp only [b']
        have htq1 : t ^ (q + 1) = t ^ q * t := pow_succ _ _
        rw [htq1]; ring
      rw [hlin, hcoef_yq, hcoef_y]; ring
    have hwq1_ne : (1 - c) * w ^ (q + 1) ≠ 0 := mul_ne_zero h1mc (pow_ne_zero _ hw_ne)
    have hstep2 : (1 - c) * y ^ (q + 1) + (1 - c) * w ^ q * y - b' =
        ((1 - c) * w ^ (q + 1)) * (z ^ (q + 1) + z - α) := by
      dsimp only [y, α]
      rw [mul_pow, mul_sub, mul_div_cancel₀ _ hwq1_ne]
      have hwq1 : w ^ (q + 1) = w ^ q * w := pow_succ _ _
      rw [hwq1]; ring
    constructor
    · intro h
      have h0 : ((1 - c) * w ^ (q + 1)) * (z ^ (q + 1) + z - α) = 0 := by
        rw [← hstep2, ← hdiff, h, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hwq1_ne)
    · intro h
      have h0 : Ffn (y + t + a) - c * Ffn (y + t) - b = 0 := by
        rw [hdiff, hstep2, h, sub_self, mul_zero]
      exact sub_eq_zero.mp h0
  have hcount_le : ∀ α : E, (Finset.univ.filter (fun z : E => z ^ (q + 1) + z = α)).card ≤ 2 := by
    intro α
    refine (Finset.card_le_card_of_injOn (fun z => z - α) ?_ (fun _ _ _ _ h => sub_left_inj.mp h)).trans
      (quad_filter_card_le_two (A := (1 : E)) (B := α + α ^ q + 1) (C := α ^ (q + 1)) one_ne_zero)
    intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    let s : E := z - α
    have hs_eq : s = -(z ^ (q + 1)) := by
      dsimp only [s]; linear_combination hz
    have hs_q : s ^ q = s := by
      rw [hs_eq]
      have hneg : (-(z ^ (q + 1))) ^ q = -((z ^ (q + 1)) ^ q) := by
        have := sub_pow_p_pow hp m (0 : E) (z ^ (q + 1))
        simpa [zero_pow (pow_ne_zero m hp.ne_zero)] using this
      rw [hneg, pow_succ, mul_pow, hq2, mul_comm, ← pow_succ]
    have hz_eq : z = α + s := (add_sub_cancel α z).symm
    have hnorm : (α + s) ^ (q + 1) = s ^ 2 + (α + α ^ q) * s + α ^ (q + 1) := by
      have h1 : (α + s) ^ (q + 1) = (α + s) ^ q * (α + s) := pow_succ _ _
      rw [h1, add_pow_p_pow hp, hs_q]
      have hα : α ^ (q + 1) = α ^ q * α := pow_succ _ _
      rw [hα]; ring
    have h0 : (α + s) ^ (q + 1) + (α + s) = α := by rwa [← hz_eq]
    rw [hnorm] at h0
    linear_combination h0
  apply le_antisymm
  · rw [cDiffUniformity_le_iff]
    intro a b
    let t : E := -(a0 + a / (1 - c))
    let b' : E := b - Ffn a - ((1 - c) * (t + a0) + a) * t ^ q - ((1 - c) * a1 + a ^ q) * t
    let α : E := b' / ((1 - c) * w ^ (q + 1))
    have hbij : cDiffCount Ffn c a b = (Finset.univ.filter (fun z : E => z ^ (q + 1) + z = α)).card := by
      unfold cDiffCount
      refine Finset.card_bij (fun x _ => (x - t) / w) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [← hreduce a b]
        have hxw : w * ((x - t) / w) + t = x := by rw [mul_div_cancel₀ _ hw_ne, sub_add_cancel]
        rwa [hxw]
      · intro x1 _ x2 _ h
        exact sub_left_inj.mp ((div_left_inj' hw_ne).mp h)
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        refine ⟨w * z + t, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hreduce a b z).mpr hz
        · rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hw_ne]
    rw [hbij]
    exact hcount_le α
  · let t : E := -a0
    let b0 : E := Ffn 0 + ((1 - c) * (t + a0) + 0) * t ^ q + ((1 - c) * a1 + (0 : E) ^ q) * t
    have hle_sup : cDiffCount Ffn c 0 b0 ≤ cDiffUniformity Ffn c :=
      Finset.le_sup (f := fun ab : E × E => cDiffCount Ffn c ab.1 ab.2) (Finset.mem_univ (0, b0))
    have h2_le : 2 ≤ cDiffCount Ffn c 0 b0 := by
      unfold cDiffCount
      have hneg1_q : (-1 : E) ^ q = -1 := by
        have := sub_pow_p_pow hp m (0 : E) 1
        simpa [zero_pow (pow_ne_zero m hp.ne_zero)] using this
      have hsub : ({w * 0 + t, w * (-1) + t} : Finset E) ⊆
          Finset.univ.filter (fun x : E => Ffn (x + 0) - c * Ffn x = b0) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have ht_eq : t = -(a0 + 0 / (1 - c)) := by simp [t]
        have hb'_eq : b0 - Ffn 0 - ((1 - c) * (t + a0) + 0) * t ^ q - ((1 - c) * a1 + (0 : E) ^ q) * t = 0 := by
          dsimp only [b0]; ring
        rcases hx with rfl | rfl
        · rw [ht_eq]
          refine (hreduce 0 b0 0).mpr ?_
          rw [← ht_eq, hb'_eq, zero_div, zero_pow (by positivity), zero_add]
        · rw [ht_eq]
          refine (hreduce 0 b0 (-1)).mpr ?_
          rw [← ht_eq, hb'_eq, zero_div, pow_succ, hneg1_q]; ring
      have hne : w * 0 + t ≠ w * (-1) + t := by
        intro heq
        have h1 : w * (0 : E) = w * (-1) := add_right_cancel heq
        have h2 : (0 : E) = -1 := mul_left_cancel₀ hw_ne h1
        exact one_ne_zero (neg_eq_zero.mp h2.symm)
      calc 2 = ({w * 0 + t, w * (-1) + t} : Finset E).card := (Finset.card_pair hne).symm
        _ ≤ _ := Finset.card_le_card hsub
    exact h2_le.trans hle_sup

theorem prove_claim_10 : claim_10 := by
  intro m hm F _ _ _ hcard t c ht hc0 hc1 htrc htrci Ffn
  haveI : CharP F 2 := charP_of_card_pow Nat.prime_two hm hcard
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    subst hm1
    have hcard2 : Fintype.card F = 2 := by simpa using hcard
    have hc_eq : c ^ 1 = 1 := by simpa using pow_card_sub_one_eq_one_of_ne_zero hcard2 hc0
    exact hc1 (by simpa using hc_eq)
  have hpow_inv : ∀ x : F, x ≠ 0 → x ^ (2 ^ m - 2) = x⁻¹ := by
    intro x hx
    have hge2 : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    have h1 : x ^ (2 ^ m - 2) * x = 1 := by
      rw [← pow_succ, show 2 ^ m - 2 + 1 = 2 ^ m - 1 by omega]
      exact pow_card_sub_one_eq_one_of_ne_zero hcard hx
    exact eq_inv_of_mul_eq_one_left h1
  have hFfn : ∀ x : F, Ffn x = if x = t then 0 else if x = 0 then t⁻¹ else x⁻¹ := by
    intro x
    dsimp only [Ffn]
    split_ifs with h1 h2
    · rfl
    · exact hpow_inv t ht
    · exact hpow_inv x h2
  have h1pc : (1 : F) + c ≠ 0 := by
    intro h0; apply hc1
    calc c = (1 + c) + 1 := by rw [add_comm (1 : F) c, add_assoc, char2_add_self, add_zero]
      _ = 1 := by rw [h0, zero_add]
  have htrc_ne : absTrace 2 m c ≠ 0 := by rw [htrc]; exact one_ne_zero
  have htrci_ne : absTrace 2 m c⁻¹ ≠ 0 := by rw [htrci]; exact one_ne_zero
  have htrc2_ne : absTrace 2 m (c ^ 2) ≠ 0 := by
    rw [absTrace_pow_p Nat.prime_two hm hcard]; exact htrc_ne
  rw [cDiffUniformity_le_iff]
  intro a b
  unfold cDiffCount
  by_cases ha0 : a = 0
  · subst ha0
    have hinj : Function.Injective Ffn := by
      intro x y hxy
      rw [hFfn, hFfn] at hxy
      by_cases hx1 : x = t
      · rw [if_pos hx1] at hxy
        by_cases hy1 : y = t
        · exact hx1.trans hy1.symm
        · rw [if_neg hy1] at hxy
          by_cases hy2 : y = 0
          · rw [if_pos hy2] at hxy; exact absurd hxy.symm (inv_ne_zero ht)
          · rw [if_neg hy2] at hxy; exact absurd hxy.symm (inv_ne_zero hy2)
      · rw [if_neg hx1] at hxy
        by_cases hx2 : x = 0
        · rw [if_pos hx2] at hxy
          by_cases hy1 : y = t
          · rw [if_pos hy1] at hxy; exact absurd hxy (inv_ne_zero ht)
          · rw [if_neg hy1] at hxy
            by_cases hy2 : y = 0
            · exact hx2.trans hy2.symm
            · rw [if_neg hy2] at hxy; exact absurd (inv_injective hxy) (Ne.symm hy1)
        · rw [if_neg hx2] at hxy
          by_cases hy1 : y = t
          · rw [if_pos hy1] at hxy; exact absurd hxy (inv_ne_zero hx2)
          · rw [if_neg hy1] at hxy
            by_cases hy2 : y = 0
            · rw [if_pos hy2] at hxy; exact absurd (inv_injective hxy) hx1
            · rw [if_neg hy2] at hxy; exact inv_injective hxy
    have hle1 : (Finset.univ.filter (fun x : F => Ffn (x + 0) - c * Ffn x = b)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_zero] at hx hy
      have h1 : (1 + c) * Ffn x = (1 + c) * Ffn y := by
        rw [char2_sub_eq_add] at hx hy
        linear_combination hx - hy
      exact hinj (mul_left_cancel₀ h1pc h1)
    omega
  · have hquad_le : ∀ (S0 : Finset F),
        (∀ x ∈ S0, x ≠ 0 ∧ x ≠ a ∧ (x + a)⁻¹ + c * x⁻¹ = b) → S0.card ≤ 2 := by
      intro S0 hS0
      by_cases hb0 : b = 0
      · subst hb0
        have hle1 : S0.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro x hx y hy
          obtain ⟨hx0, hxa, hxeq⟩ := hS0 x hx
          obtain ⟨hy0, hya, hyeq⟩ := hS0 y hy
          have hxa0 : x + a ≠ 0 := fun h => hxa (by
            have := congrArg (· + a) h; simpa [add_assoc, char2_add_self] using this)
          have hya0 : y + a ≠ 0 := fun h => hya (by
            have := congrArg (· + a) h; simpa [add_assoc, char2_add_self] using this)
          have hxlin : (1 + c) * x = c * a := by
            have h1 : x + c * (x + a) = 0 := by
              have h2 := congrArg (fun u => u * (x * (x + a))) hxeq
              field_simp at h2; linear_combination h2
            have h20 : (2 : F) = 0 := CharP.cast_eq_zero F 2
            grind
          have hylin : (1 + c) * y = c * a := by
            have h1 : y + c * (y + a) = 0 := by
              have h2 := congrArg (fun u => u * (y * (y + a))) hyeq
              field_simp at h2; linear_combination h2
            have h20 : (2 : F) = 0 := CharP.cast_eq_zero F 2
            grind
          exact mul_left_cancel₀ h1pc (hxlin.trans hylin.symm)
        omega
      · refine (Finset.card_le_card (show S0 ⊆ Finset.univ.filter (fun x : F => b * x ^ 2 + (b * a + c + 1) * x + c * a = 0) from ?_)).trans
          (quad_filter_card_le_two hb0)
        intro x hx
        obtain ⟨hx0, hxa, hxeq⟩ := hS0 x hx
        have hxa0 : x + a ≠ 0 := fun h => hxa (by
          have := congrArg (· + a) h; simpa [add_assoc, char2_add_self] using this)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : x + c * (x + a) = b * (x * (x + a)) := by
          have h2 := congrArg (fun u => u * (x * (x + a))) hxeq
          field_simp at h2; linear_combination h2
        have h20 : (2 : F) = 0 := CharP.cast_eq_zero F 2
        grind
    let S := Finset.univ.filter (fun x : F => Ffn (x + a) - c * Ffn x = b)
    change S.card ≤ 3
    by_cases hat : a = t
    · subst a
      let Eset : Finset F := {0, t}
      have hsplit : S.card = (S.filter (fun x => x ∈ Eset)).card + (S.filter (fun x => x ∉ Eset)).card :=
        (Finset.card_filter_add_card_filter_not (s := S) (fun x => x ∈ Eset)).symm
      rw [hsplit]
      have hE_le : (S.filter (fun x => x ∈ Eset)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x hx y hy
        simp only [S, Eset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hx hy
        have hb_of_0 : Ffn (0 + t) - c * Ffn 0 = b → b = c * t⁻¹ := by
          intro h
          rw [zero_add, hFfn, hFfn, if_pos rfl, if_neg (Ne.symm ht), if_pos rfl, char2_sub_eq_add, zero_add] at h
          exact h.symm
        have hb_of_a : Ffn (t + t) - c * Ffn t = b → b = t⁻¹ := by
          intro h
          rw [char2_add_self, hFfn, hFfn, if_neg (Ne.symm ht), if_pos rfl, if_pos rfl, mul_zero, sub_zero] at h
          exact h.symm
        rcases hx.2 with hx0 | hxt <;> rcases hy.2 with hy0 | hyt
        · exact hx0.trans hy0.symm
        · exfalso
          have h1 := hb_of_0 (hx0 ▸ hx.1)
          have h2 := hb_of_a (hyt ▸ hy.1)
          have : c * t⁻¹ = 1 * t⁻¹ := by rw [one_mul]; exact h1.symm.trans h2
          exact hc1 (mul_right_cancel₀ (inv_ne_zero ht) this)
        · exfalso
          have h1 := hb_of_a (hxt ▸ hx.1)
          have h2 := hb_of_0 (hy0 ▸ hy.1)
          have : c * t⁻¹ = 1 * t⁻¹ := by rw [one_mul]; exact h2.symm.trans h1
          exact hc1 (mul_right_cancel₀ (inv_ne_zero ht) this)
        · exact hxt.trans hyt.symm
      have hO_le : (S.filter (fun x => x ∉ Eset)).card ≤ 2 := by
        apply hquad_le
        intro x hx
        simp only [S, Eset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hx
        obtain ⟨hFeq, hx0, hxa⟩ := hx
        refine ⟨hx0, hxa, ?_⟩
        have hxa0 : x + t ≠ 0 := fun h => hxa (by
          have := congrArg (· + t) h; simpa [add_assoc, char2_add_self] using this)
        have hxaa : x + t ≠ t := fun h => hx0 (by
          have := congrArg (· + t) h; simpa [add_assoc, char2_add_self] using this)
        rw [hFfn, hFfn, if_neg hxaa, if_neg hxa0, if_neg hxa, if_neg hx0, char2_sub_eq_add] at hFeq
        exact hFeq
      omega
    · let Eset : Finset F := {0, a, t, a + t}
      have hsplit : S.card = (S.filter (fun x => x ∈ Eset)).card + (S.filter (fun x => x ∉ Eset)).card :=
        (Finset.card_filter_add_card_filter_not (s := S) (fun x => x ∈ Eset)).symm
      rw [hsplit]
      have hO_le : (S.filter (fun x => x ∉ Eset)).card ≤ 2 := by
        apply hquad_le
        intro x hx
        simp only [S, Eset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hx
        obtain ⟨hFeq, hx0, hxa, hxt, hxat⟩ := hx
        refine ⟨hx0, hxa, ?_⟩
        have hxa0 : x + a ≠ 0 := fun h => hxa (by
          have := congrArg (· + a) h; simpa [add_assoc, char2_add_self] using this)
        have hxat' : x + a ≠ t := fun h => hxat (by
          have := congrArg (· + a) h; simpa [add_assoc, add_comm a t, char2_add_self] using this)
        rw [hFfn, hFfn, if_neg hxat', if_neg hxa0, if_neg hxt, if_neg hx0, char2_sub_eq_add] at hFeq
        exact hFeq
      have hE_le : (S.filter (fun x => x ∈ Eset)).card ≤ 1 := by
        have hat0 : a + t ≠ 0 := fun h => hat (by
          have := congrArg (· + t) h; simpa [add_assoc, char2_add_self] using this)
        have hb0 : Ffn (0 + a) - c * Ffn 0 = b → b = a⁻¹ + c * t⁻¹ := by
          intro h
          rw [zero_add, hFfn, hFfn, if_neg hat, if_neg ha0, if_neg (Ne.symm ht), if_pos rfl, char2_sub_eq_add] at h
          exact h.symm
        have hba : Ffn (a + a) - c * Ffn a = b → b = t⁻¹ + c * a⁻¹ := by
          intro h
          rw [char2_add_self, hFfn, hFfn, if_neg (Ne.symm ht), if_pos rfl, if_neg hat, if_neg ha0, char2_sub_eq_add] at h
          exact h.symm
        have hbt : Ffn (t + a) - c * Ffn t = b → b = (a + t)⁻¹ := by
          intro h
          have hta_ne_t : t + a ≠ t := fun heq => ha0 (by
            have := congrArg (· + t) heq; simpa [add_comm t a, add_assoc, char2_add_self] using this)
          rw [hFfn, hFfn, if_neg hta_ne_t, if_neg (by rwa [add_comm]), if_pos rfl, mul_zero, sub_zero, add_comm] at h
          exact h.symm
        have hbat : Ffn ((a + t) + a) - c * Ffn (a + t) = b → b = c * (a + t)⁻¹ := by
          intro h
          have hata : (a + t) + a = t := by
            rw [add_comm a t, add_assoc, char2_add_self, add_zero]
          rw [hata, hFfn, hFfn, if_pos rfl, if_neg (fun heq => ha0 (by
            have := congrArg (· + t) heq; simpa [add_assoc, char2_add_self] using this)),
            if_neg hat0, char2_sub_eq_add, zero_add] at h
          exact h.symm
        have hno_c : ∀ u v : F, u ≠ 0 → u ^ 2 + u * v + c * v ^ 2 ≠ 0 := by
          intro u v hu h0
          by_cases hv : v = 0
          · subst hv; simp [hu] at h0
          · have hquad : u ^ 2 + v * u + c * v ^ 2 = 0 := by linear_combination h0
            have htr' : absTrace 2 m ((c * v ^ 2) / v ^ 2) ≠ 0 := by
              rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hv)]; exact htrc_ne
            exact char2_quad_no_sol_of_trace_ne_zero hm hcard hv htr' u hquad
        have hno_ci : ∀ u v : F, u ≠ 0 → c * u ^ 2 + c * u * v + v ^ 2 ≠ 0 := by
          intro u v hu h0
          by_cases hv : v = 0
          · subst hv; simp [hc0, hu] at h0
          · have hquad : v ^ 2 + (c * u) * v + c * u ^ 2 = 0 := by linear_combination h0
            have htr' : absTrace 2 m ((c * u ^ 2) / (c * u) ^ 2) ≠ 0 := by
              have : (c * u ^ 2) / (c * u) ^ 2 = c⁻¹ := by field_simp
              rw [this]; exact htrci_ne
            exact char2_quad_no_sol_of_trace_ne_zero hm hcard (mul_ne_zero hc0 hu) htr' v hquad
        have hpair_0_a : a⁻¹ + c * t⁻¹ ≠ t⁻¹ + c * a⁻¹ := by
          intro heq
          have h1 : (1 + c) * (a⁻¹ + t⁻¹) = 0 := by
            have h20 : (2 : F) = 0 := CharP.cast_eq_zero F 2
            linear_combination heq + (t⁻¹ + c * a⁻¹) * h20
          rcases mul_eq_zero.mp h1 with h | h
          · exact h1pc h
          · apply hat
            have : a⁻¹ = t⁻¹ := by
              calc a⁻¹ = (a⁻¹ + t⁻¹) + t⁻¹ := by rw [add_assoc, char2_add_self, add_zero]
                _ = t⁻¹ := by rw [h, zero_add]
            exact inv_injective this
        have hpair_0_t : a⁻¹ + c * t⁻¹ ≠ (a + t)⁻¹ := by
          intro heq
          apply hno_ci a t ha0
          have h1 := congrArg (fun u => u * (a * t * (a + t))) heq
          field_simp at h1
          linear_combination h1
        have hpair_0_at : a⁻¹ + c * t⁻¹ ≠ c * (a + t)⁻¹ := by
          intro heq
          apply hno_c t a ht
          have h1 := congrArg (fun u => u * (a * t * (a + t))) heq
          field_simp at h1
          linear_combination h1
        have hpair_a_t : t⁻¹ + c * a⁻¹ ≠ (a + t)⁻¹ := by
          intro heq
          apply hno_ci t a ht
          have h1 := congrArg (fun u => u * (a * t * (a + t))) heq
          field_simp at h1
          linear_combination h1
        have hpair_a_at : t⁻¹ + c * a⁻¹ ≠ c * (a + t)⁻¹ := by
          intro heq
          apply hno_c a t ha0
          have h1 := congrArg (fun u => u * (a * t * (a + t))) heq
          field_simp at h1
          linear_combination h1
        have hpair_t_at : (a + t)⁻¹ ≠ c * (a + t)⁻¹ := by
          intro heq
          have : (1 : F) * (a + t)⁻¹ = c * (a + t)⁻¹ := by simpa using heq
          exact hc1 (mul_right_cancel₀ (inv_ne_zero hat0) this).symm
        rw [Finset.card_le_one]
        intro x hx y hy
        simp only [S, Eset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hx hy
        rcases hx.2 with rfl | rfl | rfl | rfl <;> rcases hy.2 with rfl | rfl | rfl | rfl
        · rfl
        · exact absurd ((hb0 hx.1).symm.trans (hba hy.1)) hpair_0_a
        · exact absurd ((hb0 hx.1).symm.trans (hbt hy.1)) hpair_0_t
        · exact absurd ((hb0 hx.1).symm.trans (hbat hy.1)) hpair_0_at
        · exact absurd ((hb0 hy.1).symm.trans (hba hx.1)) hpair_0_a
        · rfl
        · exact absurd ((hba hx.1).symm.trans (hbt hy.1)) hpair_a_t
        · exact absurd ((hba hx.1).symm.trans (hbat hy.1)) hpair_a_at
        · exact absurd ((hb0 hy.1).symm.trans (hbt hx.1)) hpair_0_t
        · exact absurd ((hba hy.1).symm.trans (hbt hx.1)) hpair_a_t
        · rfl
        · exact absurd ((hbt hx.1).symm.trans (hbat hy.1)) hpair_t_at
        · exact absurd ((hb0 hy.1).symm.trans (hbat hx.1)) hpair_0_at
        · exact absurd ((hba hy.1).symm.trans (hbat hx.1)) hpair_a_at
        · exact absurd ((hbt hy.1).symm.trans (hbat hx.1)) hpair_t_at
        · rfl
      omega
theorem prove_claim_11 : claim_11 := by
  intro p m n d1 d2 hp hm hn E _ _ _ hcard c1 c2 hc1 hc2 g h φ ψ S hh
  haveI : CharP E p := charP_of_card_pow hp (Nat.mul_pos hm hn) (by rw [hcard, ← pow_mul])
  have hq_pos : 0 < p ^ m := pow_pos hp.pos m
  let f : E → E := fun x => h.eval (ψ x) * φ x + g.eval (ψ x)
  let fbar : E → E := fun y => h.eval y * φ y + ψ (g.eval y)
  have hcomm : ∀ x : E, ψ (f x) = fbar (ψ x) := by
    intro x
    dsimp only [f, fbar, φ, ψ]
    rw [evalQPoly_add hp, evalQPoly_smul c2 (hh (evalQPoly (p ^ m) c2 x) ⟨x, rfl⟩).2,
      evalQPoly_comm hp c2 c1 hc2 hc1]
  constructor
  · intro hbij
    constructor
    · intro x hφx hψx
      have hfx : f x = f 0 := by
        dsimp only [f]
        rw [hφx, hψx]
        dsimp only [φ, ψ]
        rw [evalQPoly_zero hq_pos, evalQPoly_zero hq_pos]
      exact hbij.1 hfx
    · have hmaps : Set.MapsTo fbar S S := by
        rintro _ ⟨x, rfl⟩
        rw [← hcomm]
        exact ⟨f x, rfl⟩
      have hsurj : Set.SurjOn fbar S S := by
        rintro _ ⟨z, rfl⟩
        obtain ⟨x, rfl⟩ := hbij.2 z
        exact ⟨ψ x, ⟨x, rfl⟩, (hcomm x).symm⟩
      exact (Set.Finite.surjOn_iff_bijOn_of_mapsTo (Set.toFinite S) hmaps).mp hsurj
  · rintro ⟨hker, hperm⟩
    have hinj : Function.Injective f := by
      intro x y hxy
      have hψeq : ψ x = ψ y :=
        hperm.2.1 ⟨x, rfl⟩ ⟨y, rfl⟩ (by change fbar (ψ x) = fbar (ψ y); rw [← hcomm, ← hcomm, hxy])
      have hψsub : ψ (x - y) = 0 := by
        change evalQPoly (p ^ m) c2 (x - y) = 0
        rw [evalQPoly_sub hp]
        exact sub_eq_zero.mpr hψeq
      have hφeq : φ x = φ y := by
        have h1 : h.eval (ψ x) * φ x = h.eval (ψ x) * φ y := by
          have := hxy
          dsimp only [f] at this
          rw [← hψeq] at this
          exact add_right_cancel this
        exact mul_left_cancel₀ (hh (ψ x) ⟨x, rfl⟩).1 h1
      have hφsub : φ (x - y) = 0 := by
        change evalQPoly (p ^ m) c1 (x - y) = 0
        rw [evalQPoly_sub hp]
        exact sub_eq_zero.mpr hφeq
      exact sub_eq_zero.mp (hker (x - y) hφsub hψsub)
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩

theorem prove_claim_12 : claim_12 := by
  intro m n d1 d2 hm hn E _ _ _ hcard c1 c2 hc1 hc2 g h φ ψ S hh hker hperm
  haveI : CharP E 2 := charP_of_card_pow Nat.prime_two (Nat.mul_pos hm hn) (by rw [hcard, ← pow_mul])
  obtain ⟨α, hαne, hαset⟩ := hker
  have hαmem : φ α = 0 ∧ ψ α = 0 := by
    have : α ∈ ({0, α} : Set E) := Or.inr rfl
    rw [← hαset] at this
    exact this
  let f : E → E := fun x => h.eval (ψ x) * φ x + g.eval (ψ x)
  let fbar : E → E := fun y => h.eval y * φ y + ψ (g.eval y)
  have hcomm : ∀ x : E, ψ (f x) = fbar (ψ x) := by
    intro x
    dsimp only [f, fbar, φ, ψ]
    rw [evalQPoly_add Nat.prime_two, evalQPoly_smul c2 (hh (evalQPoly (2 ^ m) c2 x) ⟨x, rfl⟩).2,
      evalQPoly_comm Nat.prime_two c2 c1 hc2 hc1]
  have hf_shift : ∀ x : E, f (x + α) = f x := by
    intro x
    have hφa : φ (x + α) = φ x + φ α := evalQPoly_add Nat.prime_two c1 x α
    have hψa : ψ (x + α) = ψ x + ψ α := evalQPoly_add Nat.prime_two c2 x α
    dsimp only [f]
    rw [hφa, hψa, hαmem.1, hαmem.2, add_zero, add_zero]
  intro b
  by_cases hemp : (Finset.univ.filter (fun x : E => f x = b)).Nonempty
  · right
    obtain ⟨x0, hx0⟩ := hemp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx0
    have hset : Finset.univ.filter (fun x : E => f x = b) = {x0, x0 + α} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hy
        have hfeq : f y = f x0 := hy.trans hx0.symm
        have hψeq : ψ y = ψ x0 :=
          hperm.2.1 ⟨y, rfl⟩ ⟨x0, rfl⟩ (by change fbar (ψ y) = fbar (ψ x0); rw [← hcomm, ← hcomm, hfeq])
        have hψsub : ψ (y - x0) = 0 := by
          change evalQPoly (2 ^ m) c2 (y - x0) = 0
          rw [evalQPoly_sub Nat.prime_two]
          exact sub_eq_zero.mpr hψeq
        have hφeq : φ y = φ x0 := by
          have h1 : h.eval (ψ y) * φ y = h.eval (ψ y) * φ x0 := by
            have := hfeq
            dsimp only [f] at this
            rw [← hψeq] at this
            exact add_right_cancel this
          exact mul_left_cancel₀ (hh (ψ y) ⟨y, rfl⟩).1 h1
        have hφsub : φ (y - x0) = 0 := by
          change evalQPoly (2 ^ m) c1 (y - x0) = 0
          rw [evalQPoly_sub Nat.prime_two]
          exact sub_eq_zero.mpr hφeq
        have hmem : y - x0 ∈ ({0, α} : Set E) := by
          rw [← hαset]; exact ⟨hφsub, hψsub⟩
        rcases hmem with h0 | hα
        · exact Or.inl (sub_eq_zero.mp h0)
        · right
          calc y = x0 + (y - x0) := (add_sub_cancel x0 y).symm
            _ = x0 + α := by rw [hα]
      · rintro (rfl | rfl)
        · exact hx0
        · rw [hf_shift, hx0]
    rw [hset, Finset.card_pair]
    intro heq
    have : α = 0 := by
      have := congrArg (fun t => t - x0) heq
      simpa using this.symm
    exact hαne this
  · left
    exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)

theorem prove_claim_13 : claim_13 := by
  intro p m n d hp hm hn E _ _ _ hcard coeff hcoeff hφ1 g u c hu huq hcq hc1
  haveI : CharP E p := charP_of_card_pow hp (Nat.mul_pos hm hn) (by rw [hcard, ← pow_mul])
  let q := p ^ m
  let φ : E → E := evalQPoly q coeff
  let ψ : E → E := relTrace q n
  let Ffn : E → E := fun x => u * φ x + (g.eval (ψ x)) ^ q - g.eval (ψ x)
  have h1mc_ne : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.symm
  have h1mc_q : (1 - c) ^ q = 1 - c := by
    rw [sub_pow_p_pow hp, one_pow, hcq]
  have hu1mc_ne : u * (1 - c) ≠ 0 := mul_ne_zero hu h1mc_ne
  have hu1mc_q : (u * (1 - c)) ^ q = u * (1 - c) := by rw [mul_pow, huq, h1mc_q]
  have hS : Set.range ψ = {y : E | y ^ q = y} := range_relTrace_eq_subfield hp hm hn hcard
  have hiff_a : ∀ a : E,
      Function.Bijective (fun x : E => Ffn (x + a) - c * Ffn x) ↔
      (∀ x : E, φ x = 0 → ψ x = 0 → x = 0) := by
    intro a
    let ga : Polynomial E :=
      (g.comp (Polynomial.X + Polynomial.C (ψ a))) ^ q -
        g.comp (Polynomial.X + Polynomial.C (ψ a)) -
        Polynomial.C c * (g ^ q - g) + Polynomial.C (u * φ a)
    let ha : Polynomial E := Polynomial.C (u * (1 - c))
    have hfun : (fun x : E => Ffn (x + a) - c * Ffn x) =
        (fun x : E => ha.eval (ψ x) * φ x + ga.eval (ψ x)) := by
      ext x
      have hφadd : φ (x + a) = φ x + φ a := evalQPoly_add hp coeff x a
      have hψadd : ψ (x + a) = ψ x + ψ a := relTrace_add hp x a
      dsimp only [Ffn, ha, ga]
      rw [hφadd, hψadd]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
      ring
    rw [hfun]
    have hψeq : ψ = evalQPoly q (fun _ : Fin n => (1 : E)) := by
      ext x; exact relTrace_eq_evalQPoly q n x
    have hAGW := prove_claim_11 p m n d n hp hm hn E hcard coeff (fun _ : Fin n => (1 : E))
      hcoeff (fun _ => one_pow q) ga ha (by intro y _; simp only [ha, Polynomial.eval_C]; exact ⟨hu1mc_ne, hu1mc_q⟩)
    rw [← hψeq] at hAGW
    rw [hAGW]
    have hperm : PermutesSet (fun y : E => ha.eval y * φ y + ψ (ga.eval y)) (Set.range ψ) := by
      have hsimp : ∀ y : E, y ^ q = y →
          ha.eval y * φ y + ψ (ga.eval y) = (u * (1 - c) * φ 1) * y + ψ (u * φ a) := by
        intro y hy
        have hφy : φ y = φ 1 * y := evalQPoly_on_subfield coeff hy
        have hga : ψ (ga.eval y) = ψ (u * φ a) := by
          dsimp only [ga]
          simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
          have htr_sub : ∀ z : E, ψ (z ^ q - z) = 0 := fun z => by
            have hsub : ψ (z ^ q - z) = ψ (z ^ q) - ψ z := by
              have h1 := relTrace_add hp (m := m) (n := n) (z ^ q - z) z
              rw [sub_add_cancel] at h1
              exact eq_sub_of_add_eq h1.symm
            rw [hsub]
            dsimp only [ψ, q]
            rw [relTrace_pow_q hp hm hn hcard, sub_self]
          have h1 : (g.eval (y + ψ a)) ^ q - g.eval (y + ψ a) -
              c * ((g.eval y) ^ q - g.eval y) + u * φ a =
              ((g.eval (y + ψ a)) ^ q - g.eval (y + ψ a)) +
              ((-c) * ((g.eval y) ^ q - g.eval y)) + u * φ a := by ring
          rw [h1]
          have hnc : (-c) ^ q = -c := by
            have := sub_pow_p_pow hp m (0 : E) c
            simpa [zero_pow (pow_ne_zero m hp.ne_zero), hcq] using this
          have hadd1 : ψ (((g.eval (y + ψ a)) ^ q - g.eval (y + ψ a)) +
              (-c) * ((g.eval y) ^ q - g.eval y) + u * φ a) =
              ψ ((g.eval (y + ψ a)) ^ q - g.eval (y + ψ a)) +
              ψ ((-c) * ((g.eval y) ^ q - g.eval y)) + ψ (u * φ a) := by
            dsimp only [ψ, q]
            rw [relTrace_add hp, relTrace_add hp]
          rw [hadd1, htr_sub, zero_add]
          have hsm : ψ ((-c) * ((g.eval y) ^ q - g.eval y)) = (-c) * ψ ((g.eval y) ^ q - g.eval y) :=
            relTrace_smul hnc _
          rw [hsm, htr_sub, mul_zero, zero_add]
        dsimp only [ha]
        rw [Polynomial.eval_C, hφy, hga]
        ring
      have hcoef_ne : u * (1 - c) * φ 1 ≠ 0 := mul_ne_zero hu1mc_ne hφ1
      have hcoef_q : (u * (1 - c) * φ 1) ^ q = u * (1 - c) * φ 1 := by
        rw [mul_pow, hu1mc_q]
        have hφ1q : (φ 1) ^ q = φ 1 := by
          dsimp only [φ, evalQPoly]
          rw [sum_pow_p_pow hp]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [one_pow, mul_one, hcoeff i]
        rw [hφ1q]
      rw [hS]
      have hshift_q : (ψ (u * φ a)) ^ q = ψ (u * φ a) := relTrace_in_subfield hp hm hn hcard _
      refine ⟨?_, ?_, ?_⟩
      · intro y hy
        simp only [Set.mem_setOf_eq] at hy ⊢
        rw [hsimp y hy, add_pow_p_pow hp, mul_pow, hcoef_q, hy, hshift_q]
      · intro y1 hy1 y2 hy2 heq
        simp only [Set.mem_setOf_eq] at hy1 hy2
        dsimp only at heq
        rw [hsimp y1 hy1, hsimp y2 hy2] at heq
        exact mul_left_cancel₀ hcoef_ne (add_right_cancel heq)
      · intro z hz
        simp only [Set.mem_setOf_eq] at hz
        let y := (z - ψ (u * φ a)) / (u * (1 - c) * φ 1)
        have hy : y ^ q = y := by
          dsimp only [y]
          rw [div_pow, sub_pow_p_pow hp, hz, hshift_q, hcoef_q]
        refine ⟨y, hy, ?_⟩
        dsimp only
        rw [hsimp y hy]
        dsimp only [y]
        rw [mul_div_cancel₀ _ hcoef_ne, sub_add_cancel]
    exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, hperm⟩⟩
  rw [cDiffUniformity_eq_one_iff]
  constructor
  · intro hall
    exact (hiff_a 0).mp (hall 0)
  · intro hker a
    exact (hiff_a a).mpr hker

theorem refute_claim_14 : ¬ claim_14 := by
  intro h14
  have hcard : Fintype.card F25 = (5 ^ 1) ^ 2 := by decide
  let g : Polynomial F25 := Polynomial.X ^ 3
  have hg : PermutesSet (fun x : F25 => g.eval x) {x : F25 | x ^ (5 ^ 1) = x} := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [Set.mem_setOf_eq] at hx ⊢
      have hev : g.eval x = x ^ 3 := by simp [g]
      rw [hev, ← pow_mul, mul_comm, pow_mul, hx]
    · intro x hx y hy hxy
      simp only [Set.mem_setOf_eq] at hx hy
      dsimp only at hxy
      have hevx : g.eval x = x ^ 3 := by simp [g]
      have hevy : g.eval y = y ^ 3 := by simp [g]
      rw [hevx, hevy] at hxy
      clear hevx hevy g
      revert x y hx hy hxy; decide
    · intro y hy
      simp only [Set.mem_setOf_eq] at hy
      have hex : ∃ x : F25, x ^ 5 = x ∧ x ^ 3 = y := by
        revert y hy; decide
      obtain ⟨x, hx5, hx3⟩ := hex
      exact ⟨x, hx5, by simp [g, hx3]⟩
  have hu1 : (1 : F25) ≠ 0 := by decide
  have hu5 : (1 : F25) ^ (5 ^ 1) = 1 := by decide
  have hiff := h14 5 1 2 (by decide) (by omega) (by omega) F25 hcard g hg 1 hu1 hu5
  have hndvd : ¬ (5 ∣ 2) := by omega
  have hall := hiff.mpr hndvd
  let c : F25 := ⟨2, 0⟩
  have hc5 : c ^ (5 ^ 1) = c := by decide
  have hc1 : c ≠ 1 := by decide
  have hpcn := hall c hc5 hc1
  have hbij := (cDiffUniformity_eq_one_iff _ c).mp hpcn ⟨3, 0⟩
  have hcol :
      (fun x : F25 => (1 : F25) * (x ^ 5 - x) + g.eval (relTrace 5 2 x)) (⟨0, 0⟩ + ⟨3, 0⟩) -
        c * (fun x : F25 => (1 : F25) * (x ^ 5 - x) + g.eval (relTrace 5 2 x)) ⟨0, 0⟩ =
      (fun x : F25 => (1 : F25) * (x ^ 5 - x) + g.eval (relTrace 5 2 x)) (⟨3, 0⟩ + ⟨3, 0⟩) -
        c * (fun x : F25 => (1 : F25) * (x ^ 5 - x) + g.eval (relTrace 5 2 x)) ⟨3, 0⟩ := by
    simp only [g, Polynomial.eval_pow, Polynomial.eval_X]
    decide
  have heq := hbij.1 hcol
  have hne : (⟨0, 0⟩ : F25) ≠ ⟨3, 0⟩ := by decide
  exact hne heq

theorem prove_claim_15 : claim_15 := by
  intro p m n d hp hm hn hpn E _ _ _ hcard coeff hcoeff hφ1 g hg u c hu huq hcq hc1
  haveI : CharP E p := charP_of_card_pow hp (Nat.mul_pos hm hn) (by rw [hcard, ← pow_mul])
  let q := p ^ m
  let φ : E → E := evalQPoly q coeff
  let ψ : E → E := relTrace q n
  let Ffn : E → E := fun x => u * φ x + g.eval (ψ x)
  have h1mc_ne : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.symm
  have h1mc_q : (1 - c) ^ q = 1 - c := by rw [sub_pow_p_pow hp, one_pow, hcq]
  have hu1mc_ne : u * (1 - c) ≠ 0 := mul_ne_zero hu h1mc_ne
  have hu1mc_q : (u * (1 - c)) ^ q = u * (1 - c) := by rw [mul_pow, huq, h1mc_q]
  have hS : Set.range ψ = {y : E | y ^ q = y} := range_relTrace_eq_subfield hp hm hn hcard
  have hn0 : (n : E) = 0 := (CharP.cast_eq_zero_iff E p n).mpr hpn
  have hiff_a : ∀ a : E,
      Function.Bijective (fun x : E => Ffn (x + a) - c * Ffn x) ↔
      (∀ x : E, φ x = 0 → ψ x = 0 → x = 0) := by
    intro a
    let ga : Polynomial E :=
      g.comp (Polynomial.X + Polynomial.C (ψ a)) - Polynomial.C c * g + Polynomial.C (u * φ a)
    let ha : Polynomial E := Polynomial.C (u * (1 - c))
    have hfun : (fun x : E => Ffn (x + a) - c * Ffn x) =
        (fun x : E => ha.eval (ψ x) * φ x + ga.eval (ψ x)) := by
      ext x
      have hφadd : φ (x + a) = φ x + φ a := evalQPoly_add hp coeff x a
      have hψadd : ψ (x + a) = ψ x + ψ a := relTrace_add hp x a
      dsimp only [Ffn, ha, ga]
      rw [hφadd, hψadd]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
      ring
    rw [hfun]
    have hψeq : ψ = evalQPoly q (fun _ : Fin n => (1 : E)) := by
      ext x; exact relTrace_eq_evalQPoly q n x
    have hAGW := prove_claim_11 p m n d n hp hm hn E hcard coeff (fun _ : Fin n => (1 : E))
      hcoeff (fun _ => one_pow q) ga ha (by intro y _; simp only [ha, Polynomial.eval_C]; exact ⟨hu1mc_ne, hu1mc_q⟩)
    rw [← hψeq] at hAGW
    rw [hAGW]
    have hperm : PermutesSet (fun y : E => ha.eval y * φ y + ψ (ga.eval y)) (Set.range ψ) := by
      have hsimp : ∀ y : E, y ^ q = y →
          ha.eval y * φ y + ψ (ga.eval y) = (u * (1 - c) * φ 1) * y + ψ (u * φ a) := by
        intro y hy
        have hφy : φ y = φ 1 * y := evalQPoly_on_subfield coeff hy
        have hψa_q : (ψ a) ^ q = ψ a := relTrace_in_subfield hp hm hn hcard a
        have hyψa : (y + ψ a) ^ q = y + ψ a := by rw [add_pow_p_pow hp, hy, hψa_q]
        have hg1 : (g.eval (y + ψ a)) ^ q = g.eval (y + ψ a) := hg _ hyψa
        have hg2 : (g.eval y) ^ q = g.eval y := hg _ hy
        have hga : ψ (ga.eval y) = ψ (u * φ a) := by
          dsimp only [ga]
          simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
          have hsub_q : (g.eval (y + ψ a) - c * g.eval y) ^ q = g.eval (y + ψ a) - c * g.eval y := by
            rw [sub_pow_p_pow hp, mul_pow, hg1, hcq, hg2]
          dsimp only [ψ, q]
          rw [relTrace_add hp, relTrace_of_subfield hsub_q, hn0, zero_mul, zero_add]
        dsimp only [ha]
        rw [Polynomial.eval_C, hφy, hga]
        ring
      have hcoef_ne : u * (1 - c) * φ 1 ≠ 0 := mul_ne_zero hu1mc_ne hφ1
      have hcoef_q : (u * (1 - c) * φ 1) ^ q = u * (1 - c) * φ 1 := by
        rw [mul_pow, hu1mc_q]
        have hφ1q : (φ 1) ^ q = φ 1 := by
          dsimp only [φ, evalQPoly]
          rw [sum_pow_p_pow hp]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [one_pow, mul_one, hcoeff i]
        rw [hφ1q]
      rw [hS]
      have hshift_q : (ψ (u * φ a)) ^ q = ψ (u * φ a) := relTrace_in_subfield hp hm hn hcard _
      refine ⟨?_, ?_, ?_⟩
      · intro y hy
        simp only [Set.mem_setOf_eq] at hy ⊢
        rw [hsimp y hy, add_pow_p_pow hp, mul_pow, hcoef_q, hy, hshift_q]
      · intro y1 hy1 y2 hy2 heq
        simp only [Set.mem_setOf_eq] at hy1 hy2
        dsimp only at heq
        rw [hsimp y1 hy1, hsimp y2 hy2] at heq
        exact mul_left_cancel₀ hcoef_ne (add_right_cancel heq)
      · intro z hz
        simp only [Set.mem_setOf_eq] at hz
        let y := (z - ψ (u * φ a)) / (u * (1 - c) * φ 1)
        have hy : y ^ q = y := by
          dsimp only [y]
          rw [div_pow, sub_pow_p_pow hp, hz, hshift_q, hcoef_q]
        refine ⟨y, hy, ?_⟩
        dsimp only
        rw [hsimp y hy]
        dsimp only [y]
        rw [mul_div_cancel₀ _ hcoef_ne, sub_add_cancel]
    exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, hperm⟩⟩
  rw [cDiffUniformity_eq_one_iff]
  constructor
  · intro hall
    exact (hiff_a 0).mp (hall 0)
  · intro hker a
    exact (hiff_a a).mpr hker

theorem prove_claim_16 : claim_16 := by
  intro p m n d dl hp hm hn hd hdvd E _ _ _ hcard u c hu huq hcq hc1 coeff hcoeff g φ J Ffn
  haveI : CharP E p := charP_of_card_pow hp (Nat.mul_pos hm hn) (by rw [hcard, ← pow_mul])
  let q := p ^ m
  have hq1 : 1 < q := Nat.one_lt_pow (Nat.ne_of_gt hm) hp.one_lt
  let ψ : E → E := fun x => x ^ q - x
  have hψeq : ψ = evalQPoly q (fun i : Fin 2 => if (i : ℕ) = 0 then (-1 : E) else 1) := by
    ext x; exact frob_sub_eq_evalQPoly q x
  have hψc : ∀ i : Fin 2, (if (i : ℕ) = 0 then (-1 : E) else 1) ^ q =
      (if (i : ℕ) = 0 then (-1 : E) else 1) := by
    intro i
    fin_cases i
    · dsimp
      have := sub_pow_p_pow hp m (0 : E) 1
      simpa [zero_pow (pow_ne_zero m hp.ne_zero)] using this
    · simp
  have h1mc_ne : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.symm
  have h1mc_q : (1 - c) ^ q = 1 - c := by rw [sub_pow_p_pow hp, one_pow, hcq]
  have hu1mc_ne : u * (1 - c) ≠ 0 := mul_ne_zero hu h1mc_ne
  have hu1mc_q : (u * (1 - c)) ^ q = u * (1 - c) := by rw [mul_pow, huq, h1mc_q]
  have hψ_add : ∀ x y : E, ψ (x + y) = ψ x + ψ y := by
    intro x y; rw [hψeq]; exact evalQPoly_add hp _ x y
  have hψ_zero_of_sub : ∀ z : E, z ^ q = z → ψ z = 0 := fun z hz => sub_eq_zero.mpr hz
  have hJ_smul : ∀ w : E, w ≠ 0 → w ^ q = w →
      (PermutesSet (fun y => w * φ y) J ↔ PermutesSet φ J) := by
    intro w hw hwq
    have hmulJ : PermutesSet (fun y : E => w * y) J := by
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨x, rfl⟩
        refine ⟨w * x, ?_⟩
        dsimp only
        rw [mul_pow, hwq]; ring
      · intro y1 _ y2 _ h
        exact mul_left_cancel₀ hw h
      · rintro _ ⟨x, rfl⟩
        refine ⟨w⁻¹ * (x ^ q - x), ⟨w⁻¹ * x, ?_⟩, ?_⟩
        · dsimp only
          have hwiq : (w⁻¹) ^ q = w⁻¹ := by rw [inv_pow, hwq]
          rw [mul_pow, hwiq]; ring
        · dsimp only
          rw [← mul_assoc, mul_inv_cancel₀ hw, one_mul]
    constructor
    · intro hwf
      have hinv : PermutesSet (fun y : E => w⁻¹ * y) J := by
        refine ⟨?_, ?_, ?_⟩
        · rintro _ ⟨x, rfl⟩
          refine ⟨w⁻¹ * x, ?_⟩
          dsimp only
          have hwiq : (w⁻¹) ^ q = w⁻¹ := by rw [inv_pow, hwq]
          rw [mul_pow, hwiq]; ring
        · intro y1 _ y2 _ h
          exact mul_left_cancel₀ (inv_ne_zero hw) h
        · rintro _ ⟨x, rfl⟩
          refine ⟨w * (x ^ q - x), ⟨w * x, ?_⟩, ?_⟩
          · dsimp only; rw [mul_pow, hwq]; ring
          · dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hw, one_mul]
      have hcomp := hinv.comp hwf
      have heq : ((fun y : E => w⁻¹ * y) ∘ (fun y : E => w * φ y)) = φ := by
        ext y; simp [← mul_assoc, inv_mul_cancel₀ hw]
      rwa [heq] at hcomp
    · intro hφJ
      exact hmulJ.comp hφJ
  have hJ_shift : ∀ a : E, ∀ f0 : E → E,
      (PermutesSet (fun y : E => f0 y + ψ (u * φ a)) J ↔ PermutesSet f0 J) := by
    intro a f0
    let s := ψ (u * φ a)
    have hsJ : ∀ t : E, t ∈ J → t + s ∈ J := by
      rintro _ ⟨x, rfl⟩
      refine ⟨x + u * φ a, ?_⟩
      exact hψ_add x (u * φ a)
    have hsJ_sub : ∀ t : E, t ∈ J → t - s ∈ J := by
      rintro _ ⟨x, rfl⟩
      refine ⟨x - u * φ a, ?_⟩
      change ψ (x - u * φ a) = ψ x - ψ (u * φ a)
      rw [hψeq]; exact evalQPoly_sub hp _ x (u * φ a)
    have htr : PermutesSet (fun y : E => y + s) J :=
      ⟨fun y hy => hsJ y hy, fun _ _ _ _ h => add_right_cancel h,
       fun z hz => ⟨z - s, hsJ_sub z hz, sub_add_cancel z s⟩⟩
    have htr_inv : PermutesSet (fun y : E => y - s) J :=
      ⟨fun y hy => hsJ_sub y hy, fun _ _ _ _ h => sub_left_inj.mp h,
       fun z hz => ⟨z + s, hsJ z hz, add_sub_cancel_right z s⟩⟩
    constructor
    · intro h1
      have hcomp := htr_inv.comp h1
      have heq : ((fun y : E => y - s) ∘ (fun y : E => f0 y + s)) = f0 := by
        ext y; simp
      rwa [heq] at hcomp
    · intro h1
      exact htr.comp h1
  have hga_bar : ∀ (a : E),
      let ga : Polynomial E :=
        (g.comp (Polynomial.X + Polynomial.C (ψ a))) ^ ((q ^ n - 1) / d) -
          Polynomial.C c * (g ^ ((q ^ n - 1) / d)) + Polynomial.C (u * φ a)
      (∀ x : E, Ffn (x + a) - c * Ffn x =
        (Polynomial.C (u * (1 - c))).eval (ψ x) * φ x + ga.eval (ψ x)) ∧
      (∀ y : E, ψ (ga.eval y) = ψ (u * φ a)) := by
    intro a ga
    constructor
    · intro x
      have hφadd : φ (x + a) = φ x + φ a := evalQPoly_add hp coeff x a
      have hψadd : ψ (x + a) = ψ x + ψ a := hψ_add x a
      dsimp only [Ffn, ga]
      change u * φ (x + a) + (g.eval (ψ (x + a))) ^ ((q ^ n - 1) / d) -
        c * (u * φ x + (g.eval (ψ x)) ^ ((q ^ n - 1) / d)) = _
      rw [hφadd, hψadd]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
      ring
    · intro y
      dsimp only [ga]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
      have h1 := pow_div_in_subfield hq1 hn hd hdvd hcard (g.eval (y + ψ a))
      have h2 := pow_div_in_subfield hq1 hn hd hdvd hcard (g.eval y)
      have hsubq : ((g.eval (y + ψ a)) ^ ((q ^ n - 1) / d) - c * (g.eval y) ^ ((q ^ n - 1) / d)) ^ q =
          (g.eval (y + ψ a)) ^ ((q ^ n - 1) / d) - c * (g.eval y) ^ ((q ^ n - 1) / d) := by
        rw [sub_pow_p_pow hp, mul_pow, h1, hcq, h2]
      rw [hψ_add, hψ_zero_of_sub _ hsubq, zero_add]
  constructor
  · rw [cDiffUniformity_eq_one_iff]
    have hiff_a : ∀ a : E,
        Function.Bijective (fun x : E => Ffn (x + a) - c * Ffn x) ↔
        (∀ x : E, φ x = 0 → x ^ q = x → x = 0) ∧ PermutesSet φ J := by
      intro a
      let ga : Polynomial E :=
        (g.comp (Polynomial.X + Polynomial.C (ψ a))) ^ ((q ^ n - 1) / d) -
          Polynomial.C c * (g ^ ((q ^ n - 1) / d)) + Polynomial.C (u * φ a)
      let ha : Polynomial E := Polynomial.C (u * (1 - c))
      obtain ⟨hfun, hbar⟩ := hga_bar a
      rw [show (fun x : E => Ffn (x + a) - c * Ffn x) = (fun x => ha.eval (ψ x) * φ x + ga.eval (ψ x))
        from funext hfun]
      have hAGW := prove_claim_11 p m n dl 2 hp hm hn E hcard coeff
        (fun i : Fin 2 => if (i : ℕ) = 0 then (-1 : E) else 1) hcoeff hψc ga ha
        (by intro y _; simp only [ha, Polynomial.eval_C]; exact ⟨hu1mc_ne, hu1mc_q⟩)
      rw [← hψeq] at hAGW
      rw [hAGW]
      have hker_iff : (∀ x : E, φ x = 0 → ψ x = 0 → x = 0) ↔ (∀ x : E, φ x = 0 → x ^ q = x → x = 0) := by
        constructor <;> intro h0 x hφx hx
        · exact h0 x hφx (sub_eq_zero.mpr hx)
        · exact h0 x hφx (sub_eq_zero.mp hx)
      have hbar_eq : (fun y : E => ha.eval y * φ y + ψ (ga.eval y)) =
          (fun y : E => (u * (1 - c)) * φ y + ψ (u * φ a)) := by
        ext y; dsimp only [ha, ga]; rw [Polynomial.eval_C, hbar y]
      rw [hker_iff, hbar_eq]
      change (_ ∧ PermutesSet _ J) ↔ _
      rw [hJ_shift a (fun y => u * (1 - c) * φ y), hJ_smul (u * (1 - c)) hu1mc_ne hu1mc_q]
    constructor
    · intro hall; exact (hiff_a 0).mp (hall 0)
    · intro hcond a; exact (hiff_a a).mpr hcond
  · intro hp2 h2to1 hpermJ
    subst hp2
    apply cDiffUniformity_eq_two_of_twoToOne
    intro a
    let ga : Polynomial E :=
      (g.comp (Polynomial.X + Polynomial.C (ψ a))) ^ ((q ^ n - 1) / d) -
        Polynomial.C c * (g ^ ((q ^ n - 1) / d)) + Polynomial.C (u * φ a)
    let ha : Polynomial E := Polynomial.C (u * (1 - c))
    obtain ⟨hfun, hbar⟩ := hga_bar a
    rw [show (fun x : E => Ffn (x + a) - c * Ffn x) = (fun x => ha.eval (ψ x) * φ x + ga.eval (ψ x))
      from funext hfun]
    have hker2 : ∃ α : E, α ≠ 0 ∧ {x : E | φ x = 0 ∧ ψ x = 0} = {0, α} := by
      have h0mem : (0 : E) ∈ (Finset.univ.filter (fun x : E => x ^ q = x)).filter (fun x => φ x = 0) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨zero_pow (by omega), evalQPoly_zero (by omega) coeff⟩
      have hpos : 0 < ((Finset.univ.filter (fun x : E => x ^ (2 ^ m) = x)).filter (fun x => φ x = 0)).card :=
        Finset.card_pos.mpr ⟨0, h0mem⟩
      rcases h2to1 0 with h0 | h2
      · omega
      · obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp h2
        have h0in : (0 : E) ∈ ({x, y} : Finset E) := hpair ▸ h0mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at h0in
        rcases h0in with rfl | rfl
        · refine ⟨y, hxy.symm, ?_⟩
          ext z
          have hmem : z ∈ ({0, y} : Finset E) ↔ z ∈ (Finset.univ.filter (fun x : E => x ^ (2 ^ m) = x)).filter (fun x => φ x = 0) := by
            rw [hpair]
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
            true_and] at hmem
          simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, ψ, q, sub_eq_zero]
          tauto
        · refine ⟨x, hxy, ?_⟩
          ext z
          have hmem : z ∈ ({x, 0} : Finset E) ↔ z ∈ (Finset.univ.filter (fun x : E => x ^ (2 ^ m) = x)).filter (fun x => φ x = 0) := by
            rw [hpair]
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
            true_and] at hmem
          simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, ψ, q, sub_eq_zero]
          tauto
    have hperm_bar : PermutesSet (fun y : E => ha.eval y * φ y + ψ (ga.eval y)) J := by
      have hbar_eq : (fun y : E => ha.eval y * φ y + ψ (ga.eval y)) =
          (fun y : E => (u * (1 - c)) * φ y + ψ (u * φ a)) := by
        ext y; dsimp only [ha, ga]; rw [Polynomial.eval_C, hbar y]
      rw [hbar_eq, hJ_shift a (fun y => u * (1 - c) * φ y), hJ_smul (u * (1 - c)) hu1mc_ne hu1mc_q]
      exact hpermJ
    have hMQ := prove_claim_12 m n dl 2 hm hn E hcard coeff
      (fun i : Fin 2 => if (i : ℕ) = 0 then (-1 : E) else 1) hcoeff hψc ga ha
      (by intro y _; simp only [ha, Polynomial.eval_C]; exact ⟨hu1mc_ne, hu1mc_q⟩)
    rw [← hψeq] at hMQ
    exact hMQ hker2 hperm_bar

theorem prove_claim_17 : claim_17 := by
  intro p m n t dl hp hm hn ds hds E _ _ _ hcard u c hu huq hcq hc1 coeff hcoeff g φ J Ffn
  haveI : CharP E p := charP_of_card_pow hp (Nat.mul_pos hm hn) (by rw [hcard, ← pow_mul])
  let q := p ^ m
  have hq1 : 1 < q := Nat.one_lt_pow (Nat.ne_of_gt hm) hp.one_lt
  let ψ : E → E := fun x => x ^ q - x
  have hψeq : ψ = evalQPoly q (fun i : Fin 2 => if (i : ℕ) = 0 then (-1 : E) else 1) := by
    ext x; exact frob_sub_eq_evalQPoly q x
  have hψc : ∀ i : Fin 2, (if (i : ℕ) = 0 then (-1 : E) else 1) ^ q =
      (if (i : ℕ) = 0 then (-1 : E) else 1) := by
    intro i
    fin_cases i
    · dsimp
      have := sub_pow_p_pow hp m (0 : E) 1
      simpa [zero_pow (pow_ne_zero m hp.ne_zero)] using this
    · simp
  have h1mc_ne : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.symm
  have h1mc_q : (1 - c) ^ q = 1 - c := by rw [sub_pow_p_pow hp, one_pow, hcq]
  have hu1mc_ne : u * (1 - c) ≠ 0 := mul_ne_zero hu h1mc_ne
  have hu1mc_q : (u * (1 - c)) ^ q = u * (1 - c) := by rw [mul_pow, huq, h1mc_q]
  have hψ_add : ∀ x y : E, ψ (x + y) = ψ x + ψ y := by
    intro x y; rw [hψeq]; exact evalQPoly_add hp _ x y
  have hψ_zero_of_sub : ∀ z : E, z ^ q = z → ψ z = 0 := fun z hz => sub_eq_zero.mpr hz
  have hJ_smul : ∀ w : E, w ≠ 0 → w ^ q = w →
      (PermutesSet (fun y => w * φ y) J ↔ PermutesSet φ J) := by
    intro w hw hwq
    have hmulJ : PermutesSet (fun y : E => w * y) J := by
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨x, rfl⟩
        refine ⟨w * x, ?_⟩
        dsimp only; rw [mul_pow, hwq]; ring
      · intro y1 _ y2 _ h; exact mul_left_cancel₀ hw h
      · rintro _ ⟨x, rfl⟩
        refine ⟨w⁻¹ * (x ^ q - x), ⟨w⁻¹ * x, ?_⟩, ?_⟩
        · dsimp only
          have hwiq : (w⁻¹) ^ q = w⁻¹ := by rw [inv_pow, hwq]
          rw [mul_pow, hwiq]; ring
        · dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hw, one_mul]
    constructor
    · intro hwf
      have hinv : PermutesSet (fun y : E => w⁻¹ * y) J := by
        refine ⟨?_, ?_, ?_⟩
        · rintro _ ⟨x, rfl⟩
          refine ⟨w⁻¹ * x, ?_⟩
          dsimp only
          have hwiq : (w⁻¹) ^ q = w⁻¹ := by rw [inv_pow, hwq]
          rw [mul_pow, hwiq]; ring
        · intro y1 _ y2 _ h; exact mul_left_cancel₀ (inv_ne_zero hw) h
        · rintro _ ⟨x, rfl⟩
          refine ⟨w * (x ^ q - x), ⟨w * x, ?_⟩, ?_⟩
          · dsimp only; rw [mul_pow, hwq]; ring
          · dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hw, one_mul]
      have hcomp := hinv.comp hwf
      have heq : ((fun y : E => w⁻¹ * y) ∘ (fun y : E => w * φ y)) = φ := by
        ext y; simp [← mul_assoc, inv_mul_cancel₀ hw]
      rwa [heq] at hcomp
    · intro hφJ; exact hmulJ.comp hφJ
  have hJ_shift : ∀ a : E, ∀ f0 : E → E,
      (PermutesSet (fun y : E => f0 y + ψ (u * φ a)) J ↔ PermutesSet f0 J) := by
    intro a f0
    let s := ψ (u * φ a)
    have hsJ : ∀ z : E, z ∈ J → z + s ∈ J := by
      rintro _ ⟨x, rfl⟩; exact ⟨x + u * φ a, hψ_add x (u * φ a)⟩
    have hsJ_sub : ∀ z : E, z ∈ J → z - s ∈ J := by
      rintro _ ⟨x, rfl⟩
      refine ⟨x - u * φ a, ?_⟩
      change ψ (x - u * φ a) = ψ x - ψ (u * φ a)
      rw [hψeq]; exact evalQPoly_sub hp _ x (u * φ a)
    have htr : PermutesSet (fun y : E => y + s) J :=
      ⟨fun y hy => hsJ y hy, fun _ _ _ _ h => add_right_cancel h,
       fun z hz => ⟨z - s, hsJ_sub z hz, sub_add_cancel z s⟩⟩
    have htr_inv : PermutesSet (fun y : E => y - s) J :=
      ⟨fun y hy => hsJ_sub y hy, fun _ _ _ _ h => sub_left_inj.mp h,
       fun z hz => ⟨z + s, hsJ z hz, add_sub_cancel_right z s⟩⟩
    constructor
    · intro h1
      have hcomp := htr_inv.comp h1
      have heq : ((fun y : E => y - s) ∘ (fun y : E => f0 y + s)) = f0 := by ext y; simp
      rwa [heq] at hcomp
    · intro h1; exact htr.comp h1
  have hga_bar : ∀ (a : E),
      let ga : Polynomial E :=
        (∑ i : Fin t, (g.comp (Polynomial.X + Polynomial.C (ψ a))) ^ ((q ^ n - 1) / ds i)) -
          Polynomial.C c * (∑ i : Fin t, g ^ ((q ^ n - 1) / ds i)) + Polynomial.C (u * φ a)
      (∀ x : E, Ffn (x + a) - c * Ffn x =
        (Polynomial.C (u * (1 - c))).eval (ψ x) * φ x + ga.eval (ψ x)) ∧
      (∀ y : E, ψ (ga.eval y) = ψ (u * φ a)) := by
    intro a ga
    have hev_sum : ∀ (P : Fin t → Polynomial E) (z : E),
        (∑ i : Fin t, P i).eval z = ∑ i : Fin t, (P i).eval z := fun P z => by
      rw [← Polynomial.coe_evalRingHom, map_sum]
    constructor
    · intro x
      have hφadd : φ (x + a) = φ x + φ a := evalQPoly_add hp coeff x a
      have hψadd : ψ (x + a) = ψ x + ψ a := hψ_add x a
      dsimp only [Ffn, ga]
      change u * φ (x + a) + (∑ i : Fin t, (g.eval (ψ (x + a))) ^ ((q ^ n - 1) / ds i)) -
        c * (u * φ x + ∑ i : Fin t, (g.eval (ψ x)) ^ ((q ^ n - 1) / ds i)) = _
      rw [hφadd, hψadd]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, hev_sum, Polynomial.eval_pow, Polynomial.eval_comp, Polynomial.eval_X]
      ring
    · intro y
      dsimp only [ga]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, hev_sum, Polynomial.eval_pow, Polynomial.eval_comp, Polynomial.eval_X]
      have hsum1 : (∑ i : Fin t, (g.eval (y + ψ a)) ^ ((q ^ n - 1) / ds i)) ^ q =
          ∑ i : Fin t, (g.eval (y + ψ a)) ^ ((q ^ n - 1) / ds i) := by
        rw [sum_pow_p_pow hp]
        refine Finset.sum_congr rfl fun i _ =>
          pow_div_in_subfield hq1 hn (by have := (hds i).1; omega) (hds i).2.2 hcard _
      have hsum2 : (∑ i : Fin t, (g.eval y) ^ ((q ^ n - 1) / ds i)) ^ q =
          ∑ i : Fin t, (g.eval y) ^ ((q ^ n - 1) / ds i) := by
        rw [sum_pow_p_pow hp]
        refine Finset.sum_congr rfl fun i _ =>
          pow_div_in_subfield hq1 hn (by have := (hds i).1; omega) (hds i).2.2 hcard _
      have hsubq : ((∑ i : Fin t, (g.eval (y + ψ a)) ^ ((q ^ n - 1) / ds i)) -
            c * ∑ i : Fin t, (g.eval y) ^ ((q ^ n - 1) / ds i)) ^ q =
          (∑ i : Fin t, (g.eval (y + ψ a)) ^ ((q ^ n - 1) / ds i)) -
            c * ∑ i : Fin t, (g.eval y) ^ ((q ^ n - 1) / ds i) := by
        rw [sub_pow_p_pow hp, mul_pow, hsum1, hcq, hsum2]
      rw [hψ_add, hψ_zero_of_sub _ hsubq, zero_add]
  constructor
  · rw [cDiffUniformity_eq_one_iff]
    have hiff_a : ∀ a : E,
        Function.Bijective (fun x : E => Ffn (x + a) - c * Ffn x) ↔
        (∀ x : E, φ x = 0 → x ^ q = x → x = 0) ∧ PermutesSet φ J := by
      intro a
      let ga : Polynomial E :=
        (∑ i : Fin t, (g.comp (Polynomial.X + Polynomial.C (ψ a))) ^ ((q ^ n - 1) / ds i)) -
          Polynomial.C c * (∑ i : Fin t, g ^ ((q ^ n - 1) / ds i)) + Polynomial.C (u * φ a)
      let ha : Polynomial E := Polynomial.C (u * (1 - c))
      obtain ⟨hfun, hbar⟩ := hga_bar a
      rw [show (fun x : E => Ffn (x + a) - c * Ffn x) = (fun x => ha.eval (ψ x) * φ x + ga.eval (ψ x))
        from funext hfun]
      have hAGW := prove_claim_11 p m n dl 2 hp hm hn E hcard coeff
        (fun i : Fin 2 => if (i : ℕ) = 0 then (-1 : E) else 1) hcoeff hψc ga ha
        (by intro y _; simp only [ha, Polynomial.eval_C]; exact ⟨hu1mc_ne, hu1mc_q⟩)
      rw [← hψeq] at hAGW
      rw [hAGW]
      have hker_iff : (∀ x : E, φ x = 0 → ψ x = 0 → x = 0) ↔ (∀ x : E, φ x = 0 → x ^ q = x → x = 0) := by
        constructor <;> intro h0 x hφx hx
        · exact h0 x hφx (sub_eq_zero.mpr hx)
        · exact h0 x hφx (sub_eq_zero.mp hx)
      have hbar_eq : (fun y : E => ha.eval y * φ y + ψ (ga.eval y)) =
          (fun y : E => (u * (1 - c)) * φ y + ψ (u * φ a)) := by
        ext y; dsimp only [ha, ga]; rw [Polynomial.eval_C, hbar y]
      rw [hker_iff, hbar_eq]
      change (_ ∧ PermutesSet _ J) ↔ _
      rw [hJ_shift a (fun y => u * (1 - c) * φ y), hJ_smul (u * (1 - c)) hu1mc_ne hu1mc_q]
    constructor
    · intro hall; exact (hiff_a 0).mp (hall 0)
    · intro hcond a; exact (hiff_a a).mpr hcond
  · intro hp2 h2to1 hpermJ
    subst hp2
    apply cDiffUniformity_eq_two_of_twoToOne
    intro a
    let ga : Polynomial E :=
      (∑ i : Fin t, (g.comp (Polynomial.X + Polynomial.C (ψ a))) ^ ((q ^ n - 1) / ds i)) -
        Polynomial.C c * (∑ i : Fin t, g ^ ((q ^ n - 1) / ds i)) + Polynomial.C (u * φ a)
    let ha : Polynomial E := Polynomial.C (u * (1 - c))
    obtain ⟨hfun, hbar⟩ := hga_bar a
    rw [show (fun x : E => Ffn (x + a) - c * Ffn x) = (fun x => ha.eval (ψ x) * φ x + ga.eval (ψ x))
      from funext hfun]
    have hker2 : ∃ α : E, α ≠ 0 ∧ {x : E | φ x = 0 ∧ ψ x = 0} = {0, α} := by
      have h0mem : (0 : E) ∈ (Finset.univ.filter (fun x : E => x ^ q = x)).filter (fun x => φ x = 0) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨zero_pow (by omega), evalQPoly_zero (by omega) coeff⟩
      have hpos : 0 < ((Finset.univ.filter (fun x : E => x ^ (2 ^ m) = x)).filter (fun x => φ x = 0)).card :=
        Finset.card_pos.mpr ⟨0, h0mem⟩
      rcases h2to1 0 with h0 | h2
      · omega
      · obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp h2
        have h0in : (0 : E) ∈ ({x, y} : Finset E) := hpair ▸ h0mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at h0in
        rcases h0in with rfl | rfl
        · refine ⟨y, hxy.symm, ?_⟩
          ext z
          have hmem : z ∈ ({0, y} : Finset E) ↔ z ∈ (Finset.univ.filter (fun x : E => x ^ (2 ^ m) = x)).filter (fun x => φ x = 0) := by
            rw [hpair]
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
            true_and] at hmem
          simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, ψ, q, sub_eq_zero]
          tauto
        · refine ⟨x, hxy, ?_⟩
          ext z
          have hmem : z ∈ ({x, 0} : Finset E) ↔ z ∈ (Finset.univ.filter (fun x : E => x ^ (2 ^ m) = x)).filter (fun x => φ x = 0) := by
            rw [hpair]
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
            true_and] at hmem
          simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, ψ, q, sub_eq_zero]
          tauto
    have hperm_bar : PermutesSet (fun y : E => ha.eval y * φ y + ψ (ga.eval y)) J := by
      have hbar_eq : (fun y : E => ha.eval y * φ y + ψ (ga.eval y)) =
          (fun y : E => (u * (1 - c)) * φ y + ψ (u * φ a)) := by
        ext y; dsimp only [ha, ga]; rw [Polynomial.eval_C, hbar y]
      rw [hbar_eq, hJ_shift a (fun y => u * (1 - c) * φ y), hJ_smul (u * (1 - c)) hu1mc_ne hu1mc_q]
      exact hpermJ
    have hMQ := prove_claim_12 m n dl 2 hm hn E hcard coeff
      (fun i : Fin 2 => if (i : ℕ) = 0 then (-1 : E) else 1) hcoeff hψc ga ha
      (by intro y _; simp only [ha, Polynomial.eval_C]; exact ⟨hu1mc_ne, hu1mc_q⟩)
    rw [← hψeq] at hMQ
    exact hMQ hker2 hperm_bar

/-- Example 2 (verbatim): taking q = 2^8, l = 3, u = ω (primitive element of F_{2^8}),
the paper claims F(x) = x((∑_{i=1}^2 x^{85i}) + ω) is PcN if c = 0 and APcN otherwise
for every c ≠ 1 satisfying the Theorem 1 cyclotomic condition.
In fact, this fails for 88 out of 128 primitive elements ω ∈ F_{2^8} when c = 0
(whenever ω^85 + (ω + 1)^85 ≠ 0, F(1) = F(ω/(ω+1)) = ω so 0-differential uniformity ≥ 2). -/
def claim_18 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
  Fintype.card F = 2 ^ 8 →
  ∀ (ω c : F),
  (∀ x : F, x ≠ 0 → ∃ k : ℕ, x = ω ^ k) →
  c ≠ 1 →
  let u : F := ω
  let D0 : Set F := {x : F | ∃ k : ℕ, x = ω ^ (3 * k)}
  let Ffn : F → F := fun x => x * ((∑ i ∈ Finset.Icc 1 2, x ^ (85 * i)) + u)
  (((1 : F) - (3 : F) / ((1 - c) * (u + (3 : F) - 1)) ∈ D0 ∧
    (1 : F) + (3 : F) / ((1 - c) * (u - 1)) ∈ D0) ∨
   ((1 : F) + c * (3 : F) / ((1 - c) * (u + (3 : F) - 1)) ∈ D0 ∧
    (1 : F) - c * (3 : F) / ((1 - c) * (u - 1)) ∈ D0)) →
  (c = 0 → cDiffUniformity Ffn c ≤ 1) ∧ (c ≠ 0 → cDiffUniformity Ffn c ≤ 2)

private lemma exists_field_256_ex2 :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
      Fintype.card F = 2 ^ 8 ∧ (2 : F) = 0 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let hfin : Fintype (GaloisField 2 8) := Fintype.ofFinite _
  refine ⟨GaloisField 2 8, inferInstance, hfin, inferInstance, ?_, ?_⟩
  · rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 8 (by norm_num)
  · exact CharP.cast_eq_zero (GaloisField 2 8) 2

theorem refute_claim_18 : ¬ claim_18 := by
  intro hclaim
  obtain ⟨F, hField, hFin, hDec, hcard, h2F⟩ := exists_field_256_ex2
  let : Field F := hField
  let : Fintype F := hFin
  let : DecidableEq F := hDec
  let P : Polynomial F := Polynomial.X ^ 85 + (Polynomial.X + 1) ^ 85
  have hP0 : P.eval 0 = 1 := by simp [P]
  have hPne : P ≠ 0 := by
    intro h0
    have := congr_arg (fun q => Polynomial.eval 0 q) h0
    simp [hP0] at this
  have hPdeg : P.natDegree ≤ 84 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    dsimp [P]
    have hmon : (Polynomial.X + (1 : Polynomial F)).Monic := by
      simpa using Polynomial.monic_X_add_C (1 : F)
    have hpow_mon : ((Polynomial.X + (1 : Polynomial F)) ^ 85).Monic := hmon.pow 85
    have hpow_deg : ((Polynomial.X + (1 : Polynomial F)) ^ 85).natDegree = 85 := by
      rw [hmon.natDegree_pow]
      have h1 : (Polynomial.X + (1 : Polynomial F)).natDegree = 1 := by simp
      rw [h1, mul_one]
    by_cases h85 : n = 85
    · subst h85
      have hcoeff85 : ((Polynomial.X + (1 : Polynomial F)) ^ 85).coeff 85 = 1 := by
        simpa [hpow_deg] using hpow_mon.coeff_natDegree
      rw [Polynomial.coeff_X_pow_self, hcoeff85]
      linear_combination h2F
    · have hgt : 85 < n := by omega
      have hne : n ≠ 85 := by omega
      rw [Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun h => absurd h hne),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), add_zero]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hg_ord : orderOf g = 255 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units, hcard]
    norm_num
  let S : Finset F := (Finset.univ.filter (fun k : Fin 255 => Nat.Coprime k.1 255)).image (fun k : Fin 255 => ((g ^ k.1 : Fˣ) : F))
  have hScard : S.card = 128 := by
    rw [Finset.card_image_of_injective]
    · have hphi : (Finset.univ.filter (fun k : Fin 255 => Nat.Coprime k.1 255)).card = Nat.totient 255 := by
        rw [Nat.totient_eq_card_coprime]
        refine Finset.card_bij (fun k _ => k.1) (fun k hk => ?_) (fun _ _ _ _ h => Fin.ext h) (fun m hm => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hk ⊢
          exact ⟨k.2, hk.symm⟩
        · simp only [Finset.mem_filter, Finset.mem_range] at hm
          exact ⟨⟨m, hm.1⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hm.2.symm, rfl⟩
      rw [hphi]
      have h255 : (255 : ℕ) = 3 * (5 * 17) := by norm_num
      rw [h255, Nat.totient_mul (by decide), Nat.totient_mul (by decide),
          Nat.totient_prime (by decide), Nat.totient_prime (by decide), Nat.totient_prime (by decide)]
    · intro a b hab
      have h1 : g ^ a.1 = g ^ b.1 := Units.ext hab
      have h2 : a.1 % orderOf g = b.1 % orderOf g := pow_eq_pow_iff_modEq.mp h1
      rw [hg_ord, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at h2
      exact Fin.ext h2
  have hroot_card : P.roots.toFinset.card ≤ 84 := by
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ 84 := hPdeg
  have hnot_sub : ¬ (S ⊆ P.roots.toFinset) := by
    intro hsub
    have := Finset.card_le_card hsub
    omega
  obtain ⟨ω, hωS, hωnr⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨k, hk_mem, rfl⟩ := Finset.mem_image.mp hωS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk_mem
  set ω : F := ((g ^ k.1 : Fˣ) : F)
  have hω_ne0 : ω ≠ 0 := Units.ne_zero _
  have hω_ord : orderOf (g ^ k.1) = 255 := by
    rw [orderOf_pow, hg_ord, hk_mem.symm.gcd_eq_one, Nat.div_one]
  have hω_gen : ∀ x : F, x ≠ 0 → ∃ m : ℕ, x = ω ^ m := by
    intro x hx
    let u : Fˣ := Units.mk0 x hx
    have hmem : u ∈ Subgroup.zpowers (g ^ k.1) := by
      have htop : Subgroup.zpowers (g ^ k.1) = ⊤ := by
        apply Subgroup.eq_top_of_card_eq
        rw [Nat.card_zpowers, hω_ord, Nat.card_eq_fintype_card, Fintype.card_units, hcard]
        norm_num
      rw [htop]; trivial
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hmem
    let m : ℕ := (j % (255 : ℤ)).toNat
    have hm_cast : (m : ℤ) = j % 255 := Int.toNat_of_nonneg (Int.emod_nonneg j (by decide))
    have hpow : (g ^ k.1) ^ j = (g ^ k.1) ^ m := by
      rw [← zpow_natCast (g ^ k.1) m, hm_cast, zpow_eq_zpow_iff_modEq, hω_ord]
      exact (Int.mod_modEq j 255).symm
    refine ⟨m, ?_⟩
    have hu : (u : F) = (((g ^ k.1) ^ m : Fˣ) : F) := by rw [← hpow, hj]
    simpa [u, ω] using hu
  have hω_ne1 : ω ≠ 1 := by
    intro h1
    have hu1 : (g ^ k.1 : Fˣ) = 1 := Units.ext h1
    rw [hu1, orderOf_one] at hω_ord
    omega
  have hPω_ne : ω ^ 85 + (ω + 1) ^ 85 ≠ 0 := by
    intro h0
    apply hωnr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    simpa [P] using h0
  have hcond : (1 : F) + 0 * (3 : F) / ((1 - 0) * (ω + (3 : F) - 1)) ∈ {x : F | ∃ m : ℕ, x = ω ^ (3 * m)} ∧
               (1 : F) - 0 * (3 : F) / ((1 - 0) * (ω - 1)) ∈ {x : F | ∃ m : ℕ, x = ω ^ (3 * m)} := by
    constructor <;> (simp only [zero_mul, zero_div, add_zero, sub_zero]; exact ⟨0, by simp⟩)
  have hle1 : cDiffUniformity (fun x : F => x * ((∑ i ∈ Finset.Icc 1 2, x ^ (85 * i)) + ω)) 0 ≤ 1 :=
    (hclaim F hcard ω 0 hω_gen zero_ne_one (Or.inr hcond)).1 rfl
  set Ffn : F → F := fun x => x * ((∑ i ∈ Finset.Icc 1 2, x ^ (85 * i)) + ω)
  have hω1_ne : ω + 1 ≠ 0 := by
    intro h0
    apply hω_ne1
    linear_combination h0 - h2F
  let x2 : F := ω / (ω + 1)
  have hx2_ne0 : x2 ≠ 0 := div_ne_zero hω_ne0 hω1_ne
  have hx2_pow255 : x2 ^ 255 = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one x2 hx2_ne0
    rwa [hcard] at this
  have hx2_pow85_ne1 : x2 ^ 85 ≠ 1 := by
    intro h1
    apply hPω_ne
    have hdiv : ω ^ 85 / (ω + 1) ^ 85 = 1 := by simpa [x2, div_pow] using h1
    have heq : ω ^ 85 = (ω + 1) ^ 85 := (div_eq_one_iff_eq (pow_ne_zero 85 hω1_ne)).mp hdiv
    rw [heq]
    linear_combination (ω + 1) ^ 85 * h2F
  have hx2_ne1 : x2 ≠ 1 := by
    intro h1; rw [h1, one_pow] at hx2_pow85_ne1; exact hx2_pow85_ne1 rfl
  have hx2_sum : x2 ^ 85 + x2 ^ 170 = 1 := by
    have hfac : (x2 ^ 85 - 1) * (x2 ^ 170 + x2 ^ 85 + 1) = 0 := by
      have : (x2 ^ 85 - 1) * (x2 ^ 170 + x2 ^ 85 + 1) = x2 ^ 255 - 1 := by ring
      rw [this, hx2_pow255, sub_self]
    have h0 : x2 ^ 170 + x2 ^ 85 + 1 = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hx2_pow85_ne1)
    linear_combination h0 - h2F
  have hF1 : Ffn 1 = ω := by
    dsimp [Ffn]
    rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
    linear_combination h2F
  have hFx2 : Ffn x2 = ω := by
    dsimp [Ffn]
    rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
    have h85 : 85 * 1 = 85 := by norm_num
    have h170 : 85 * 2 = 170 := by norm_num
    rw [h85, h170, hx2_sum]
    dsimp [x2]
    rw [show (1 : F) + ω = ω + 1 by ring]
    exact div_mul_cancel₀ ω hω1_ne
  have hge2 : 2 ≤ cDiffCount Ffn 0 0 ω := by
    have hpair : ({1, x2} : Finset F) ⊆ Finset.univ.filter (fun x : F => Ffn (x + 0) - 0 * Ffn x = ω) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_zero, zero_mul, sub_zero]
      rcases hz with rfl | rfl
      · exact hF1
      · exact hFx2
    calc 2 = ({1, x2} : Finset F).card := (Finset.card_pair hx2_ne1.symm).symm
      _ ≤ (Finset.univ.filter (fun x : F => Ffn (x + 0) - 0 * Ffn x = ω)).card := Finset.card_le_card hpair
  have hsup : cDiffCount Ffn 0 0 ω ≤ cDiffUniformity Ffn 0 :=
    Finset.le_sup (f := fun ab : F × F => cDiffCount Ffn 0 ab.1 ab.2) (Finset.mem_univ (0, ω))
  omega

end Audit.A3447
