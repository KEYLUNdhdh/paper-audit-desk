import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A3394

def deltaF {F : Type} [Field F] [Fintype F] [DecidableEq F] (k q : ℕ) (b : F) : ℕ :=
  (Finset.univ.filter (fun x : F =>
    (x + 1) ^ (k * (q - 1)) - x ^ (k * (q - 1)) = b)).card

def omegaF (k q : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun b : F => deltaF k q b = i)).card

def betaF {F : Type} [Field F] [Fintype F] [DecidableEq F] (k q : ℕ) (b : F) : ℕ :=
  (Finset.univ.filter (fun xy : F × F =>
    xy.1 ^ (k * (q - 1)) - xy.2 ^ (k * (q - 1)) = b ∧
    (xy.1 + 1) ^ (k * (q - 1)) - (xy.2 + 1) ^ (k * (q - 1)) = b)).card

def nuF (k q : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun b : F => b ≠ 0 ∧ betaF k q b = i)).card

def isLocallyAPN (k q : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  (∀ b : F, b ∉ (⊥ : Subfield F) → deltaF k q b ≤ 2) ∧
  (∃ b : F, b ∉ (⊥ : Subfield F) ∧ deltaF k q b = 2)

/-- Lemma 1: For odd prime p > 3 and q = p^m (m > 0), -3 is a nonsquare in F_q^* iff q ≡ 2 (mod 3). -/
def claim_1 : Prop :=
  ∀ (p m : ℕ), Nat.Prime p → 3 < p → 0 < m →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = p ^ m →
      (p ^ m % 3 = 2 → ¬ IsSquare (-3 : F)) ∧
      (p ^ m % 3 ≠ 2 → IsSquare (-3 : F))

/-- Lemma 2: For q = 2^m (m > 0) and b in F_{q^2}^*, x^2 + b x + b^{-(q-1)} = 0 has two distinct
solutions in U_{q+1} iff Tr_1^m(b^{-(q+1)}) = 1. -/
def claim_2 : Prop :=
  ∀ (m : ℕ), 0 < m →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = (2 ^ m) ^ 2 →
      ∀ (b : F), b ≠ 0 →
        ((Finset.univ.filter (fun x : F =>
            x ^ (2 ^ m + 1) = 1 ∧ x ^ 2 + b * x + (b ^ (2 ^ m - 1))⁻¹ = 0)).card = 2 ↔
          ∑ i ∈ Finset.range m, ((b ^ (2 ^ m + 1))⁻¹) ^ (2 ^ i) = 1)

/-- Lemma 3: For odd prime p, q = p^m (m > 0), and b in F_{q^2}^*, x^2 + b x + b^{-(q-1)} = 0 has
two distinct solutions in U_{q+1} iff theta = (b^{q+1} - 4) / b^{q+1} is a nonsquare in F_q^*. -/
def claim_3 : Prop :=
  ∀ (p m : ℕ), Nat.Prime p → Odd p → 0 < m →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = (p ^ m) ^ 2 →
      ∀ (b : F), b ≠ 0 →
        let q := p ^ m
        let θ : F := (b ^ (q + 1) - 4) / b ^ (q + 1)
        ((Finset.univ.filter (fun x : F =>
            x ^ (q + 1) = 1 ∧ x ^ 2 + b * x + (b ^ (q - 1))⁻¹ = 0)).card = 2 ↔
          θ ≠ 0 ∧ ¬ ∃ t : F, t ^ q = t ∧ t ^ 2 = θ)

/-- Theorem 1 (as printed): For q = 2^m, m, k > 0, gcd(k, q+1) = 1, F(x) = x^{k(q-1)} over F_{q^2}
is locally-APN with the stated differential spectrum for even and odd m. -/
def claim_4 : Prop :=
  ∀ (m k : ℕ), 0 < m → 0 < k → Nat.Coprime k (2 ^ m + 1) →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = (2 ^ m) ^ 2 →
      isLocallyAPN k (2 ^ m) F ∧
      (Even m →
        omegaF k (2 ^ m) F 0 = 2 ^ (2 * m - 1) + 2 ^ (m - 1) - 2 ∧
        omegaF k (2 ^ m) F 2 = 2 ^ (2 * m - 1) - 2 ^ (m - 1) + 1 ∧
        omegaF k (2 ^ m) F (2 ^ m - 2) = 1 ∧
        ∀ i : ℕ, i ≠ 0 → i ≠ 2 → i ≠ 2 ^ m - 2 → omegaF k (2 ^ m) F i = 0) ∧
      (Odd m →
        omegaF k (2 ^ m) F 0 = 2 ^ (2 * m - 1) + 2 ^ (m - 1) - 1 ∧
        omegaF k (2 ^ m) F 2 = 2 ^ (2 * m - 1) - 2 ^ (m - 1) - 1 ∧
        omegaF k (2 ^ m) F 4 = 1 ∧
        omegaF k (2 ^ m) F (2 ^ m - 2) = 1 ∧
        ∀ i : ℕ, i ≠ 0 → i ≠ 2 → i ≠ 4 → i ≠ 2 ^ m - 2 → omegaF k (2 ^ m) F i = 0)

/-- Corollary 1 (as printed): For q = 2^m, m, k > 0, gcd(k, q+1) = 1, delta_F(1, w) = delta_F(1, w^2) = 0
where w is a primitive 3rd root of unity over F_{q^2}. -/
def claim_5 : Prop :=
  ∀ (m k : ℕ), 0 < m → 0 < k → Nat.Coprime k (2 ^ m + 1) →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = (2 ^ m) ^ 2 →
      ∀ (w : F), IsPrimitiveRoot w 3 →
        deltaF k (2 ^ m) w = 0 ∧ deltaF k (2 ^ m) (w ^ 2) = 0

/-- Theorem 2: For q = 2^m, m, k > 0, gcd(k, q+1) = 1, boomerang spectrum of F(x) = x^{k(q-1)} over F_{q^2}. -/
def claim_6 : Prop :=
  ∀ (m k : ℕ), 0 < m → 0 < k → Nat.Coprime k (2 ^ m + 1) →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = (2 ^ m) ^ 2 →
      (Even m →
        nuF k (2 ^ m) F 0 = 2 ^ (2 * m - 1) + 2 ^ (m - 1) - 2 ∧
        nuF k (2 ^ m) F 2 = 2 ^ (2 * m - 1) - 2 ^ (m - 1) + 1 ∧
        ∀ i : ℕ, i ≠ 0 → i ≠ 2 → nuF k (2 ^ m) F i = 0) ∧
      (Odd m →
        nuF k (2 ^ m) F 0 = 2 ^ (2 * m - 1) + 2 ^ (m - 1) - 3 ∧
        nuF k (2 ^ m) F 2 = 2 ^ (2 * m - 1) - 2 ^ (m - 1) - 1 ∧
        nuF k (2 ^ m) F 4 = 3 ∧
        ∀ i : ℕ, i ≠ 0 → i ≠ 2 → i ≠ 4 → nuF k (2 ^ m) F i = 0)

/-- Theorem 3 (as printed): For odd prime p, q = p^m, m, k > 0, gcd(k, q+1) = 1, F(x) = x^{k(q-1)}
over F_{q^2} is locally-APN with the stated differential spectrum. -/
def claim_7 : Prop :=
  ∀ (p m k : ℕ), Nat.Prime p → Odd p → 0 < m → 0 < k → Nat.Coprime k (p ^ m + 1) →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = (p ^ m) ^ 2 →
      let q := p ^ m
      isLocallyAPN k q F ∧
      (q % 3 = 2 →
        omegaF k q F 0 = (q ^ 2 - 1) / 2 - (q - 1) ∧
        omegaF k q F 1 = 3 * (q - 1) ∧
        omegaF k q F 2 = (q ^ 2 - 1) / 2 - 2 * q ∧
        omegaF k q F 3 = 2 ∧
        omegaF k q F (q - 2) = 1 ∧
        ∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ q - 2 → omegaF k q F i = 0) ∧
      (q % 3 ≠ 2 →
        omegaF k q F 0 = (q ^ 2 - 1) / 2 - (q + 1) ∧
        omegaF k q F 1 = 3 * q - 1 ∧
        omegaF k q F 2 = (q ^ 2 - 1) / 2 - 2 * (q - 1) ∧
        omegaF k q F (q - 2) = 1 ∧
        ∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ q - 2 → omegaF k q F i = 0)

/-- Corollary 2: For odd prime p, q = p^m ≡ 2 (mod 3), gcd(k, q+1) = 1, primitive 3rd root w,
if b^{q+1} - 4 = w^2 b^{q-1} then delta_F(1, b) ≠ 2. -/
def claim_8 : Prop :=
  ∀ (p m k : ℕ), Nat.Prime p → Odd p → 0 < m → 0 < k → Nat.Coprime k (p ^ m + 1) →
    p ^ m % 3 = 2 →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = (p ^ m) ^ 2 →
      ∀ (w b : F), IsPrimitiveRoot w 3 →
        b ^ (p ^ m + 1) - 4 = w ^ 2 * b ^ (p ^ m - 1) →
        deltaF k (p ^ m) b ≠ 2

/-- Theorem 4: For odd prime p, q = p^m, m, k > 0, gcd(k, q+1) = 1, boomerang spectrum of F(x) = x^{k(q-1)} over F_{q^2}. -/
def claim_9 : Prop :=
  ∀ (p m k : ℕ), Nat.Prime p → Odd p → 0 < m → 0 < k → Nat.Coprime k (p ^ m + 1) →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = (p ^ m) ^ 2 →
      let q := p ^ m
      (q % 3 = 2 →
        nuF k q F 0 = (q ^ 2 - 1) / 2 + 2 * q - 6 ∧
        nuF k q F 2 = (q ^ 2 - 1) / 2 - 2 * q + 6 ∧
        ∀ i : ℕ, i ≠ 0 → i ≠ 2 → nuF k q F i = 0) ∧
      (q % 3 ≠ 2 →
        nuF k q F 0 = (q ^ 2 - 1) / 2 + 2 * (q - 1) ∧
        nuF k q F 2 = (q ^ 2 - 1) / 2 - 2 * (q - 1) ∧
        ∀ i : ℕ, i ≠ 0 → i ≠ 2 → nuF k q F i = 0)

theorem charP_of_card_eq_pow {F : Type} [Field F] [Fintype F] {p n : ℕ}
    (hp : Nat.Prime p) (hn : 0 < n) (hcard : Fintype.card F = p ^ n) : CharP F p := by
  obtain ⟨r, hr, k, hrp, hfk⟩ := FiniteField.card' F
  have hdvd : r ∣ p ^ n := by
    rw [← hcard, hfk]
    exact dvd_pow_self _ k.pos.ne'
  have heq : r = p := (hp.eq_one_or_self_of_dvd _ (hrp.dvd_of_dvd_pow hdvd)).resolve_left hrp.ne_one
  subst heq
  exact hr

theorem exists_primitiveRoot_of_dvd {F : Type} [Field F] [Fintype F] {d : ℕ}
    (hd0 : 0 < d) (hd : d ∣ Fintype.card F - 1) : ∃ w : F, IsPrimitiveRoot w d := by
  classical
  have hcard_u : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  rw [← hcard_u] at hd
  have hcnt : (Finset.univ.filter (fun u : Fˣ => orderOf u = d)).card = Nat.totient d :=
    IsCyclic.card_orderOf_eq_totient hd
  have hpos : 0 < (Finset.univ.filter (fun u : Fˣ => orderOf u = d)).card := by
    rw [hcnt]
    exact Nat.totient_pos.mpr hd0
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  have huord : orderOf u = d := (Finset.mem_filter.mp hu).2
  refine ⟨(u : F), ?_⟩
  rw [IsPrimitiveRoot.iff_orderOf, orderOf_units, huord]

theorem pow_q_sq_eq {F : Type} [Field F] [Fintype F] {q : ℕ}
    (hcard : Fintype.card F = q ^ 2) (x : F) : x ^ (q ^ 2) = x := by
  have h := FiniteField.pow_card x
  rwa [hcard] at h

theorem norm_pow_q {F : Type} [Field F] [Fintype F] {q : ℕ}
    (hcard : Fintype.card F = q ^ 2) (b : F) : (b ^ (q + 1)) ^ q = b ^ (q + 1) := by
  calc (b ^ (q + 1)) ^ q = b ^ (q ^ 2 + q) := by rw [← pow_mul]; congr 1; ring
    _ = b ^ (q ^ 2) * b ^ q := pow_add b (q ^ 2) q
    _ = b * b ^ q := by rw [pow_q_sq_eq hcard]
    _ = b ^ (q + 1) := by rw [pow_succ']

theorem unit_pow_q_add_one {F : Type} [Field F] [Fintype F] {q : ℕ}
    (hq : 1 ≤ q) (hcard : Fintype.card F = q ^ 2) {b : F} (hb : b ≠ 0) :
    (b ^ (q - 1)) ^ (q + 1) = 1 := by
  have hmul : (q - 1) * (q + 1) = q ^ 2 - 1 := by
    zify [hq, show 1 ≤ q ^ 2 by nlinarith]
    ring
  rw [← pow_mul, hmul, ← hcard]
  exact FiniteField.pow_card_sub_one_eq_one b hb

theorem sum_pow_two_sq {F : Type} [Field F] [CharP F 2] (k : ℕ) (y : F) :
    ∑ i ∈ Finset.range k, y ^ (2 ^ (i + 1)) = (∑ i ∈ Finset.range k, y ^ (2 ^ i)) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_pow_char, ih, ← pow_mul, pow_succ 2 k]

theorem tr_char2_sq_add_self {F : Type} [Field F] [CharP F 2] (m : ℕ) (u : F) :
    (∑ i ∈ Finset.range m, u ^ (2 ^ i)) ^ 2 + ∑ i ∈ Finset.range m, u ^ (2 ^ i) = u ^ (2 ^ m) + u := by
  have hchar2 : ∀ a : F, a + a = 0 := by
    intro a
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    calc a + a = (2 : F) * a := by ring
      _ = 0 := by rw [h2, zero_mul]
  induction m with
  | zero => simp [hchar2]
  | succ k ih =>
    rw [Finset.sum_range_succ, add_pow_char]
    have hpow : (u ^ (2 ^ k)) ^ 2 = u ^ (2 ^ (k + 1)) := by
      rw [← pow_mul, pow_succ]
    rw [hpow]
    calc (∑ i ∈ Finset.range k, u ^ (2 ^ i)) ^ 2 + u ^ (2 ^ (k + 1)) +
          ((∑ i ∈ Finset.range k, u ^ (2 ^ i)) + u ^ (2 ^ k))
        = ((∑ i ∈ Finset.range k, u ^ (2 ^ i)) ^ 2 + ∑ i ∈ Finset.range k, u ^ (2 ^ i)) +
          u ^ (2 ^ (k + 1)) + u ^ (2 ^ k) := by ring
      _ = (u ^ (2 ^ k) + u) + u ^ (2 ^ (k + 1)) + u ^ (2 ^ k) := by rw [ih]
      _ = u ^ (2 ^ (k + 1)) + u + (u ^ (2 ^ k) + u ^ (2 ^ k)) := by ring
      _ = u ^ (2 ^ (k + 1)) + u := by rw [hchar2, add_zero]

theorem exists_sq_add_self_eq_char2 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 0 < m) (hcard : Fintype.card F = (2 ^ m) ^ 2)
    {c : F} (hc : c ^ (2 ^ m) = c) : ∃ y : F, y ^ 2 + y = c := by
  have hcard2 : Fintype.card F = 2 ^ (2 * m) := by
    rw [hcard, ← pow_mul, mul_comm]
  haveI : CharP F 2 := charP_of_card_eq_pow Nat.prime_two (by omega) hcard2
  have hchar2 : ∀ a : F, a + a = 0 := by
    intro a
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    calc a + a = (2 : F) * a := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hneg : ∀ a : F, -a = a := by
    intro a
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; linear_combination -(hchar2 a))
  let f : F → F := fun x => x ^ 2 + x
  let S : Finset F := Finset.univ.image f
  let T : Finset F := Finset.univ.filter (fun y : F => ∑ i ∈ Finset.range (2 * m), y ^ (2 ^ i) = 0)
  have htr_f : ∀ x : F, ∑ i ∈ Finset.range (2 * m), (x ^ 2 + x) ^ (2 ^ i) = x ^ (2 ^ (2 * m)) + x := by
    intro x
    have hstep : ∀ i : ℕ, (x ^ 2 + x) ^ (2 ^ i) = x ^ (2 ^ (i + 1)) + x ^ (2 ^ i) := by
      intro i
      rw [add_pow_char_pow, ← pow_mul, pow_succ']
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, sum_pow_two_sq (2 * m) x]
    exact tr_char2_sq_add_self (2 * m) x
  have hsub : S ⊆ T := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, -, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [f]
    rw [htr_f x]
    have hx : x ^ (2 ^ (2 * m)) = x := by
      have := FiniteField.pow_card x
      rwa [hcard2] at this
    rw [hx, hchar2]
  have hScard : S.card = 2 ^ (2 * m - 1) := by
    have hfib : ∀ y ∈ S, (Finset.univ.filter (fun x : F => f x = y)).card = 2 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x0, -, rfl⟩
      have hset : Finset.univ.filter (fun x : F => f x = f x0) = {x0, x0 + 1} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, f]
        constructor
        · intro hfx
          have hfac : (x - x0) * (x + x0 + 1) = 0 := by
            calc (x - x0) * (x + x0 + 1) = (x ^ 2 + x) - (x0 ^ 2 + x0) := by ring
              _ = 0 := by rw [hfx, sub_self]
          rcases mul_eq_zero.mp hfac with h1 | h2
          · left; exact sub_eq_zero.mp h1
          · right
            have h3 : x = -(x0 + 1) := eq_neg_of_add_eq_zero_left (by linear_combination h2)
            rw [h3, hneg]
        · rintro (rfl | rfl)
          · rfl
          · calc (x0 + 1) ^ 2 + (x0 + 1) = x0 ^ 2 + x0 + (x0 + x0) + (1 + 1) := by ring
              _ = x0 ^ 2 + x0 := by rw [hchar2 x0, hchar2 1, add_zero, add_zero]
      rw [hset, Finset.card_pair]
      intro heq
      have h10 := congrArg (fun z => z - x0) heq
      simp at h10
    have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := S)
      (fun x _ => Finset.mem_image_of_mem f (Finset.mem_univ x))
    have hsum2 : ∑ y ∈ S, (Finset.univ.filter (fun x : F => f x = y)).card = S.card * 2 := by
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    rw [hsum2, Finset.card_univ, hcard2] at hsum
    have hpow : 2 ^ (2 * m) = 2 ^ (2 * m - 1) * 2 := by
      conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ]
    omega
  have hTcard : T.card ≤ 2 ^ (2 * m - 1) := by
    let P : Polynomial F := ∑ i ∈ Finset.range (2 * m), Polynomial.X ^ (2 ^ i)
    have hPdeg : P.natDegree ≤ 2 ^ (2 * m - 1) := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
      intro i hi
      rw [Finset.mem_range] at hi
      rw [Polynomial.natDegree_X_pow]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hPne : P ≠ 0 := by
      intro h0
      have hcoef := congrArg (fun p : Polynomial F => p.coeff (2 ^ (2 * m - 1))) h0
      rw [Polynomial.coeff_zero] at hcoef
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow] at hcoef
      have hmem : 2 * m - 1 ∈ Finset.range (2 * m) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (2 * m - 1)] at hcoef
      · simp at hcoef
      · intro j hj hne
        rw [if_neg]
        intro heq
        exact hne (Nat.pow_right_injective (by norm_num : 1 < 2) heq.symm)
      · intro hnot; exact absurd hmem hnot
    have hsubR : T ⊆ P.roots.toFinset := by
      intro y hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
      have hy0 := (Finset.mem_filter.mp hy).2
      change Polynomial.evalRingHom y P = 0
      simp only [P, map_sum, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X]
      exact hy0
    calc T.card ≤ P.roots.toFinset.card := Finset.card_le_card hsubR
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ 2 ^ (2 * m - 1) := hPdeg
  have hST : S = T := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hcT : c ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hsplit : 2 * m = m + m := by omega
    rw [hsplit, Finset.sum_range_add]
    have hsecond : ∑ i ∈ Finset.range m, c ^ (2 ^ (m + i)) = ∑ i ∈ Finset.range m, c ^ (2 ^ i) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [pow_add, pow_mul, hc]
    rw [hsecond, hchar2]
  rw [← hST] at hcT
  rcases Finset.mem_image.mp hcT with ⟨y, -, hy⟩
  exact ⟨y, hy⟩

theorem prove_claim_1 : claim_1 := by
  intro p m hp hp3 hm F _ _ hcard
  letI : DecidableEq F := Classical.decEq F
  haveI : CharP F p := charP_of_card_eq_pow hp hm hcard
  have hrc : ringChar F = p := ringChar.eq F p
  have hF2 : ringChar F ≠ 2 := by omega
  have hF3 : ringChar F ≠ 3 := by omega
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hne3 : (-3 : F) ≠ 0 := by
    intro h0
    have h3 : (3 : F) = 0 := by linear_combination -h0
    have hdvd : p ∣ 3 := (CharP.cast_eq_zero_iff F p 3).mp h3
    have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hpm_ndvd3 : ¬ 3 ∣ p ^ m := by
    intro hdvd
    have h3p : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow hdvd
    have := (hp.eq_one_or_self_of_dvd 3 h3p).resolve_left (by norm_num)
    omega
  have hpm_odd : p ^ m % 2 = 1 := by
    have hp_odd : p % 2 = 1 := by
      rcases Nat.Prime.eq_two_or_odd hp with rfl | hodd
      · omega
      · exact hodd
    rw [Nat.pow_mod, hp_odd, one_pow]
    rfl
  have hqc : quadraticChar F (-3 : F) =
      ZMod.χ₄ (Fintype.card F) * quadraticChar (ZMod 3) (ZMod.χ₄ (Fintype.card F) * (Fintype.card F : ZMod 3)) := by
    have hmul : (-3 : F) = (-1 : F) * ((3 : ℕ) : F) := by norm_num
    rw [hmul, map_mul, quadraticChar_neg_one hF2, quadraticChar_odd_prime hF2 (by norm_num) hF3]
  have hchi4 : ZMod.χ₄ (Fintype.card F) = 1 ∨ ZMod.χ₄ (Fintype.card F) = -1 := by
    rw [hcard]
    have h4 : p ^ m % 4 = 1 ∨ p ^ m % 4 = 3 := by omega
    rcases h4 with h4 | h4
    · left
      rw [ZMod.χ₄_nat_eq_if_mod_four]
      simp [hpm_odd, h4]
    · right
      rw [ZMod.χ₄_nat_eq_if_mod_four]
      simp [hpm_odd, h4]
  have hq3_cases : p ^ m % 3 = 1 ∨ p ^ m % 3 = 2 := by omega
  have hval : (p ^ m % 3 = 2 → quadraticChar F (-3 : F) = -1) ∧
      (p ^ m % 3 = 1 → quadraticChar F (-3 : F) = 1) := by
    have hmod : (Fintype.card F : ZMod 3) = ((p ^ m % 3 : ℕ) : ZMod 3) := by
      rw [hcard]
      exact (ZMod.natCast_mod (p ^ m) 3).symm
    have hq3_1 : quadraticChar (ZMod 3) 1 = 1 := map_one _
    have hq3_2 : quadraticChar (ZMod 3) 2 = -1 := by
      rw [quadraticChar_neg_one_iff_not_isSquare]
      rintro ⟨x, hx⟩
      fin_cases x <;> cases hx
    have hq3_neg2 : quadraticChar (ZMod 3) (-2) = 1 := by
      have : (-2 : ZMod 3) = 1 := rfl
      rw [this, hq3_1]
    have hq3_neg1 : quadraticChar (ZMod 3) (-1) = -1 := by
      have : (-1 : ZMod 3) = 2 := rfl
      rw [this, hq3_2]
    constructor
    · intro h2
      rw [hqc]
      have hz : (Fintype.card F : ZMod 3) = (2 : ZMod 3) := by rw [hmod, h2]; norm_cast
      rcases hchi4 with hc | hc
      · rw [hc, hz]; simp only [Int.cast_one, one_mul, hq3_2]
      · rw [hc, hz]; simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, hq3_neg2]
    · intro h1
      rw [hqc]
      have hz : (Fintype.card F : ZMod 3) = (1 : ZMod 3) := by rw [hmod, h1]; norm_cast
      rcases hchi4 with hc | hc
      · rw [hc, hz]; simp only [Int.cast_one, one_mul, hq3_1]
      · rw [hc, hz]; simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, hq3_neg1]; norm_num
  constructor
  · intro h2
    exact quadraticChar_neg_one_iff_not_isSquare.mp (hval.1 h2)
  · intro hne2
    have h1 : p ^ m % 3 = 1 := by omega
    exact (quadraticChar_one_iff_isSquare hne3).mp (hval.2 h1)

theorem prove_claim_2 : claim_2 := by
  intro m hm F _ _ _ hcard b hb
  set q := 2 ^ m with hq_def
  have hq_pos : 1 ≤ q := Nat.one_le_pow m 2 (by norm_num)
  have hcard2 : Fintype.card F = 2 ^ (2 * m) := by
    rw [hcard, ← pow_mul, mul_comm]
  haveI : CharP F 2 := charP_of_card_eq_pow Nat.prime_two (by omega) hcard2
  have hchar2 : ∀ a : F, a + a = 0 := by
    intro a
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    calc a + a = (2 : F) * a := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hneg : ∀ a : F, -a = a := by
    intro a
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; linear_combination -(hchar2 a))
  set c : F := (b ^ (q + 1))⁻¹ with hc_def
  have hc_ne : c ≠ 0 := inv_ne_zero (pow_ne_zero _ hb)
  have hc_q : c ^ q = c := by
    rw [hc_def, inv_pow, norm_pow_q hcard b]
  set trc : F := ∑ i ∈ Finset.range m, c ^ (2 ^ i) with htrc_def
  have htrc_01 : trc = 0 ∨ trc = 1 := by
    have hsq := tr_char2_sq_add_self m c
    rw [← hq_def, hc_q, hchar2] at hsq
    have hfac : trc * (trc + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h0 | h1
    · left; exact h0
    · right
      have := eq_neg_of_add_eq_zero_left h1
      rwa [hneg] at this
  obtain ⟨y0, hy0⟩ := exists_sq_add_self_eq_char2 hm hcard hc_q
  have hy_roots : ∀ x : F, x ^ 2 + b * x + (b ^ (q - 1))⁻¹ = 0 ↔ x = b * y0 ∨ x = b * (y0 + 1) := by
    have hb_rel : (b ^ (q - 1))⁻¹ = b ^ 2 * c := by
      rw [hc_def]
      have hpow : b ^ (q + 1) = b ^ 2 * b ^ (q - 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow, mul_inv]
      field_simp [hb]
    intro x
    rw [hb_rel]
    constructor
    · intro hx
      have hfac : (x - b * y0) * (x - b * (y0 + 1)) = 0 := by
        have h1 : (x - b * y0) * (x - b * (y0 + 1)) =
            (x ^ 2 + b * x + b ^ 2 * c) - b * (2 * x * y0 + 2 * x) + b ^ 2 * (y0 ^ 2 + y0 - c) := by ring
        have h2z : (2 : F) = 0 := CharP.cast_eq_zero F 2
        rw [h1, hx, h2z, hy0, sub_self]
        ring
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; exact sub_eq_zero.mp h2
    · rintro (rfl | rfl)
      · calc (b * y0) ^ 2 + b * (b * y0) + b ^ 2 * c = b ^ 2 * (y0 ^ 2 + y0 + c) := by ring
          _ = b ^ 2 * (c + c) := by rw [hy0]
          _ = 0 := by rw [hchar2, mul_zero]
      · have h2z : (2 : F) = 0 := CharP.cast_eq_zero F 2
        calc (b * (y0 + 1)) ^ 2 + b * (b * (y0 + 1)) + b ^ 2 * c
            = b ^ 2 * ((y0 ^ 2 + y0) + c + 2 * y0 + 2) := by ring
          _ = b ^ 2 * ((c + c) + 2 * y0 + 2) := by rw [hy0]
          _ = 0 := by rw [hchar2, h2z]; ring
  have hy_norm : ∀ y : F, y ^ 2 + y = c → (b * y) ^ (q + 1) = 1 + c⁻¹ * (trc + 1) * y := by
    intro y hy
    have hyq : y ^ q + y = trc := by
      have htr : ∑ i ∈ Finset.range m, (y ^ 2 + y) ^ (2 ^ i) = y ^ (2 ^ m) + y := by
        have hstep : ∀ i : ℕ, (y ^ 2 + y) ^ (2 ^ i) = y ^ (2 ^ (i + 1)) + y ^ (2 ^ i) := by
          intro i
          rw [add_pow_char_pow, ← pow_mul, pow_succ']
        simp_rw [hstep]
        rw [Finset.sum_add_distrib, sum_pow_two_sq m y]
        exact tr_char2_sq_add_self m y
      rw [hy] at htr
      exact htr.symm
    have hyq_eq : y ^ q = y + trc := by
      have : y ^ q + (y + trc) = 0 := by
        calc y ^ q + (y + trc) = (y ^ q + y) + trc := by ring
          _ = trc + trc := by rw [hyq]
          _ = 0 := hchar2 trc
      rw [eq_neg_of_add_eq_zero_left this, hneg]
    have hbq1 : b ^ (q + 1) = c⁻¹ := by rw [hc_def, inv_inv]
    calc (b * y) ^ (q + 1) = b ^ (q + 1) * (y ^ q * y) := by rw [mul_pow, pow_succ y]
      _ = c⁻¹ * ((y + trc) * y) := by rw [hbq1, hyq_eq]
      _ = c⁻¹ * ((y ^ 2 + y) + (trc + 1) * y - (y + y)) := by ring
      _ = c⁻¹ * (c + (trc + 1) * y) := by rw [hy, hchar2, sub_zero]
      _ = c⁻¹ * c + c⁻¹ * (trc + 1) * y := by ring
      _ = 1 + c⁻¹ * (trc + 1) * y := by rw [inv_mul_cancel₀ hc_ne]
  have hy0_1 : (y0 + 1) ^ 2 + (y0 + 1) = c := by
    have h2z : (2 : F) = 0 := CharP.cast_eq_zero F 2
    calc (y0 + 1) ^ 2 + (y0 + 1) = (y0 ^ 2 + y0) + 2 * y0 + 2 := by ring
      _ = c := by rw [hy0, h2z]; ring
  have hdist : b * y0 ≠ b * (y0 + 1) := by
    intro heq
    have h1 : y0 = y0 + 1 := mul_left_cancel₀ hb heq
    have h10 := congrArg (fun z => z - y0) h1
    simp at h10
  constructor
  · intro hcard2_sol
    rcases htrc_01 with htr0 | htr1
    · exfalso
      have hemp : Finset.univ.filter (fun x : F =>
          x ^ (q + 1) = 1 ∧ x ^ 2 + b * x + (b ^ (q - 1))⁻¹ = 0) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
        intro hxq hquad
        rw [hy_roots] at hquad
        have hy_ne0 : ∀ y : F, y ^ 2 + y = c → y ≠ 0 := by
          intro y hy h0
          rw [h0] at hy
          simp at hy
          exact hc_ne hy.symm
        rcases hquad with rfl | rfl
        · have hn := hy_norm y0 hy0
          rw [htr0, zero_add, mul_one, hxq] at hn
          have hzero : c⁻¹ * y0 = 0 := by linear_combination -hn
          rcases mul_eq_zero.mp hzero with hci | hy0z
          · exact inv_ne_zero hc_ne hci
          · exact hy_ne0 y0 hy0 hy0z
        · have hn := hy_norm (y0 + 1) hy0_1
          rw [htr0, zero_add, mul_one, hxq] at hn
          have hzero : c⁻¹ * (y0 + 1) = 0 := by linear_combination -hn
          rcases mul_eq_zero.mp hzero with hci | hy1z
          · exact inv_ne_zero hc_ne hci
          · exact hy_ne0 (y0 + 1) hy0_1 hy1z
      rw [hemp, Finset.card_empty] at hcard2_sol
      omega
    · exact htr1
  · intro htr1
    have hset : Finset.univ.filter (fun x : F =>
        x ^ (q + 1) = 1 ∧ x ^ 2 + b * x + (b ^ (q - 1))⁻¹ = 0) = {b * y0, b * (y0 + 1)} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨_, hquad⟩
        exact (hy_roots x).mp hquad
      · rintro (rfl | rfl)
        · refine ⟨?_, (hy_roots _).mpr (Or.inl rfl)⟩
          rw [hy_norm y0 hy0, htr1, hchar2 1, mul_zero, zero_mul, add_zero]
        · refine ⟨?_, (hy_roots _).mpr (Or.inr rfl)⟩
          rw [hy_norm (y0 + 1) hy0_1, htr1, hchar2 1, mul_zero, zero_mul, add_zero]
    rw [hset, Finset.card_pair hdist]

theorem isSquare_in_Fq2_of_in_Fq {F : Type} [Field F] [Fintype F]
    {p m : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) (hm : 0 < m)
    (hcard : Fintype.card F = (p ^ m) ^ 2) {a : F} (ha : a ^ (p ^ m) = a) : IsSquare a := by
  set q := p ^ m with hq_def
  by_cases ha0 : a = 0
  · subst ha0; exact IsSquare.zero
  · haveI : CharP F p := charP_of_card_eq_pow (n := 2 * m) hp (by omega)
      (by rw [hcard, hq_def, ← pow_mul, mul_comm])
    have hrc : ringChar F = p := ringChar.eq F p
    have hF2 : ringChar F ≠ 2 := by
      rcases hp_odd with ⟨t, ht⟩
      omega
    rw [FiniteField.isSquare_iff hF2 ha0]
    have hq_odd : Odd q := Odd.pow hp_odd
    rcases hq_odd with ⟨t, ht⟩
    have hdiv : Fintype.card F / 2 = (q - 1) * (t + 1) := by
      rw [hcard, ht]
      have hsq : (2 * t + 1) ^ 2 = 2 * ((2 * t + 1 - 1) * (t + 1)) + 1 := by
        have hsub : 2 * t + 1 - 1 = 2 * t := by omega
        rw [hsub]
        ring
      omega
    have haq1 : a ^ (q - 1) = 1 := by
      have hq1 : 1 ≤ q := by omega
      have h1 : a ^ (q - 1) * a = 1 * a := by
        rw [← pow_succ, Nat.sub_add_cancel hq1, ha, one_mul]
      exact mul_right_cancel₀ ha0 h1
    rw [hdiv, pow_mul, haq1, one_pow]

theorem prove_claim_3 : claim_3 := by
  intro p m hp hp_odd hm F _ _ _ hcard b hb
  dsimp only
  set q := p ^ m with hq_def
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  haveI : CharP F p := charP_of_card_eq_pow (n := 2 * m) hp (by omega)
    (by rw [hcard, hq_def, ← pow_mul, mul_comm])
  have hrc : ringChar F = p := ringChar.eq F p
  have hp_ne2 : p ≠ 2 := by rcases hp_odd with ⟨t, ht⟩; omega
  have h2ne : (2 : F) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp h0
    have := (Nat.prime_two.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one
    exact hp_ne2 this
  have h4ne : (4 : F) ≠ 0 := by
    have : (4 : F) = (2 : F) * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2ne h2ne
  have hq_odd : Odd q := Odd.pow hp_odd
  have hq_ge : 1 ≤ q := Nat.one_le_pow m p hp.pos
  set θ : F := (b ^ (q + 1) - 4) / b ^ (q + 1) with hθ_def
  have hbq1_ne : b ^ (q + 1) ≠ 0 := pow_ne_zero _ hb
  have hθ_q : θ ^ q = θ := by
    rw [hθ_def, div_pow, sub_pow_char_pow, norm_pow_q hcard b]
    have h4q : (4 : F) ^ q = 4 := by
      have hpow_nat : ∀ n : ℕ, (n : F) ^ q = (n : F) := by
        intro n
        induction n with
        | zero => simp [show q ≠ 0 by omega]
        | succ k ih =>
          rw [Nat.cast_succ, add_pow_char_pow, ih, one_pow]
      exact hpow_nat 4
    rw [h4q]
  obtain ⟨u, hu_sq⟩ := isSquare_in_Fq2_of_in_Fq hp hp_odd hm hcard hθ_q
  have hu2 : u ^ 2 = θ := by rw [sq]; exact hu_sq.symm
  let x1 : F := b * (-1 + u) / 2
  let x2 : F := b * (-1 - u) / 2
  have hquad_iff : ∀ x : F, x ^ 2 + b * x + (b ^ (q - 1))⁻¹ = 0 ↔ x = x1 ∨ x = x2 := by
    have hprod : (b ^ (q - 1))⁻¹ = b ^ 2 * (1 - θ) / 4 := by
      rw [hθ_def]
      have hpow : b ^ (q + 1) = b ^ 2 * b ^ (q - 1) := by
        rw [← pow_add]; congr 1; omega
      field_simp [hb, hbq1_ne, h4ne]
      rw [hpow]
      ring
    intro x
    have hfac : (x - x1) * (x - x2) = x ^ 2 + b * x + (b ^ (q - 1))⁻¹ := by
      rw [hprod]
      dsimp only [x1, x2]
      have h1 : (x - b * (-1 + u) / 2) * (x - b * (-1 - u) / 2) =
          x ^ 2 + b * x + b ^ 2 * (1 - u ^ 2) / 4 := by
        field_simp [h2ne, h4ne]
        ring
      rw [h1, hu2]
    rw [← hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have huq_cases : u ^ q = u ∨ u ^ q = -u := by
    have hsq_eq : (u ^ q) ^ 2 = u ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, hu2, hθ_q]
    have hfac : (u ^ q - u) * (u ^ q + u) = 0 := by linear_combination hsq_eq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; exact eq_neg_of_add_eq_zero_left h2
  have hsq_in_Fq_iff : (∃ t : F, t ^ q = t ∧ t ^ 2 = θ) ↔ u ^ q = u := by
    constructor
    · rintro ⟨t, htq, ht2⟩
      have hfac : (t - u) * (t + u) = 0 := by linear_combination ht2 - hu2
      rcases mul_eq_zero.mp hfac with h1 | h2
      · have htu : t = u := sub_eq_zero.mp h1
        rwa [← htu]
      · have htu : t = -u := eq_neg_of_add_eq_zero_left h2
        rw [htu, Odd.neg_pow hq_odd] at htq
        exact neg_inj.mp htq
    · intro huq
      exact ⟨u, huq, hu2⟩
  by_cases hθ0 : θ = 0
  · have hu0 : u = 0 := by
      have : u ^ 2 = 0 := by rw [hu2, hθ0]
      exact sq_eq_zero_iff.mp this
    have hx12 : x1 = x2 := by dsimp only [x1, x2]; rw [hu0]; ring
    constructor
    · intro hcard2
      exfalso
      have hsub : Finset.univ.filter (fun x : F =>
          x ^ (q + 1) = 1 ∧ x ^ 2 + b * x + (b ^ (q - 1))⁻¹ = 0) ⊆ {x1} := by
        intro x hx
        have hq0 := (Finset.mem_filter.mp hx).2.2
        rw [hquad_iff, ← hx12, or_self] at hq0
        exact Finset.mem_singleton.mpr hq0
      have hle : (Finset.univ.filter (fun x : F =>
          x ^ (q + 1) = 1 ∧ x ^ 2 + b * x + (b ^ (q - 1))⁻¹ = 0)).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      omega
    · intro ⟨hneq, _⟩; exact absurd hθ0 hneq
  · have hu0 : u ≠ 0 := by
      intro h0; apply hθ0; rw [← hu2, h0]; ring
    have hx12 : x1 ≠ x2 := by
      intro heq
      dsimp only [x1, x2] at heq
      have h1 : b * u = 0 := by
        have h2 : b * (-1 + u) = b * (-1 - u) := by
          rw [← div_mul_cancel₀ (b * (-1 + u)) h2ne, ← div_mul_cancel₀ (b * (-1 - u)) h2ne, heq]
        have h2bu : (2 : F) * (b * u) = 0 := by linear_combination h2
        exact (mul_eq_zero.mp h2bu).resolve_left h2ne
      rcases mul_eq_zero.mp h1 with hb0 | hu0'
      · exact hb hb0
      · exact hu0 hu0'
    have h2q : (2 : F) ^ q = 2 := by
      have hpow_nat : ∀ n : ℕ, (n : F) ^ q = (n : F) := by
        intro n
        induction n with
        | zero => simp [show q ≠ 0 by omega]
        | succ k ih =>
          rw [Nat.cast_succ, add_pow_char_pow, ih, one_pow]
      exact hpow_nat 2
    have h1_sub_θ : b ^ (q + 1) * (1 - θ) = 4 := by
      rw [hθ_def]
      field_simp [hbq1_ne]
      ring
    rw [hsq_in_Fq_iff]
    constructor
    · intro hcard2
      refine ⟨hθ0, ?_⟩
      intro huq
      have hemp : Finset.univ.filter (fun x : F =>
          x ^ (q + 1) = 1 ∧ x ^ 2 + b * x + (b ^ (q - 1))⁻¹ = 0) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
        intro hxq hquad
        rw [hquad_iff] at hquad
        have hcheck : ∀ v : F, v ^ 2 = θ → v ^ q = v → (b * (-1 + v) / 2) ^ (q + 1) ≠ 1 := by
          intro v hv2 hvq hnorm
          have hv0 : v ≠ 0 := by intro h0; apply hθ0; rw [← hv2, h0]; ring
          have hv_q_calc : (b * (-1 + v) / 2) ^ q = b ^ q * (-1 + v) / 2 := by
            rw [div_pow, mul_pow, add_pow_char_pow, Odd.neg_pow hq_odd, one_pow, hvq, h2q]
          have hnorm2 : b ^ (q + 1) * (-1 + v) ^ 2 = 4 := by
            have hstep : (b * (-1 + v) / 2) ^ (q + 1) = b ^ (q + 1) * (-1 + v) ^ 2 / 4 := by
              rw [pow_succ, hv_q_calc, pow_succ]
              field_simp [h2ne, h4ne]
              ring
            rw [hstep] at hnorm
            have := congrArg (fun z => z * 4) hnorm
            field_simp [h4ne] at this
            simpa using this
          have hdiff : 2 * b ^ (q + 1) * v * (v - 1) = 0 := by
            have hsub0 : b ^ (q + 1) * (-1 + v) ^ 2 - b ^ (q + 1) * (1 - θ) = 0 := by
              rw [hnorm2, h1_sub_θ, sub_self]
            rw [← hv2] at hsub0
            linear_combination hsub0
          have hv1 : v = 1 := by
            rcases mul_eq_zero.mp hdiff with h1 | h2
            · rcases mul_eq_zero.mp h1 with h11 | h12
              · rcases mul_eq_zero.mp h11 with h20 | hbq0
                · exact absurd h20 h2ne
                · exact absurd hbq0 hbq1_ne
              · exact absurd h12 hv0
            · exact sub_eq_zero.mp h2
          have hθ1 : θ = 1 := by rw [← hv2, hv1]; ring
          rw [hθ1, sub_self, mul_zero] at h1_sub_θ
          exact h4ne h1_sub_θ.symm
        rcases hquad with rfl | rfl
        · exact hcheck u hu2 huq hxq
        · have hx2eq : x2 = b * (-1 + (-u)) / 2 := by dsimp only [x2]; ring
          rw [hx2eq] at hxq
          exact hcheck (-u) (by rw [neg_sq, hu2]) (by rw [Odd.neg_pow hq_odd, huq]) hxq
      rw [hemp, Finset.card_empty] at hcard2
      omega
    · rintro ⟨_, hnot_huq⟩
      have huq : u ^ q = -u := huq_cases.resolve_left hnot_huq
      have hnorm_of : ∀ v : F, v ^ 2 = θ → v ^ q = -v → (b * (-1 + v) / 2) ^ (q + 1) = 1 := by
        intro v hv2 hvq
        have hv_q_calc : (b * (-1 + v) / 2) ^ q = b ^ q * (-1 - v) / 2 := by
          rw [div_pow, mul_pow, add_pow_char_pow, Odd.neg_pow hq_odd, one_pow, hvq, h2q]
          ring
        rw [pow_succ, hv_q_calc]
        have hstep : b ^ q * (-1 - v) / 2 * (b * (-1 + v) / 2) = b ^ (q + 1) * (1 - v ^ 2) / 4 := by
          rw [pow_succ]
          field_simp [h2ne, h4ne]
          ring
        rw [hstep, hv2, h1_sub_θ, div_self h4ne]
      have hset : Finset.univ.filter (fun x : F =>
          x ^ (q + 1) = 1 ∧ x ^ 2 + b * x + (b ^ (q - 1))⁻¹ = 0) = {x1, x2} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨_, hquad⟩
          exact (hquad_iff x).mp hquad
        · rintro (rfl | rfl)
          · exact ⟨hnorm_of u hu2 huq, (hquad_iff x1).mpr (Or.inl rfl)⟩
          · refine ⟨?_, (hquad_iff x2).mpr (Or.inr rfl)⟩
            have hx2eq : x2 = b * (-1 + (-u)) / 2 := by dsimp only [x2]; ring
            rw [hx2eq]
            exact hnorm_of (-u) (by rw [neg_sq, hu2]) (by rw [Odd.neg_pow hq_odd, huq])
      rw [hset, Finset.card_pair hx12]

theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  letI : DecidableEq (GaloisField 2 2) := Classical.decEq _
  have hcard : Fintype.card (GaloisField 2 2) = (2 ^ 1) ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by norm_num)]
    norm_num
  have h1 := h 1 1 (by norm_num) (by norm_num) (Nat.coprime_one_left _) (GaloisField 2 2) hcard
  have hodd := h1.2.2 ⟨0, by norm_num⟩
  have ha : omegaF 1 (2 ^ 1) (GaloisField 2 2) 0 = 2 := by
    have := hodd.1
    norm_num at this
    exact this
  have hb : omegaF 1 (2 ^ 1) (GaloisField 2 2) 0 = 1 := by
    have := hodd.2.2.2.1
    norm_num at this
    exact this
  omega

theorem refute_claim_5 : ¬ claim_5 := by
  intro h
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 4
  letI : Fintype F := Fintype.ofFinite F
  letI : DecidableEq F := Classical.decEq _
  have hcard : Fintype.card F = (2 ^ 2) ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by norm_num)]
    norm_num
  haveI : CharP F 2 := charP_of_card_eq_pow Nat.prime_two (by norm_num : 0 < 4) (by rw [hcard]; norm_num)
  obtain ⟨w, hw⟩ := exists_primitiveRoot_of_dvd (F := F) (d := 3) (by norm_num) (by rw [hcard]; norm_num)
  have h0 : deltaF 1 (2 ^ 2) w = 0 := (h 2 1 (by norm_num) (by norm_num) (Nat.coprime_one_left _) F hcard w hw).1
  have hchar2 : ∀ a : F, a + a = 0 := by
    intro a
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    calc a + a = (2 : F) * a := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hneg : ∀ a : F, -a = a := by
    intro a
    have h2a := hchar2 a
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; linear_combination -h2a)
  have hw3 : w ^ 3 = 1 := hw.pow_eq_one
  have hwne1 : w ≠ 1 := hw.ne_one (by norm_num)
  have hw2 : w ^ 2 + w + 1 = 0 := by
    have hfac : (w - 1) * (w ^ 2 + w + 1) = 0 := by
      calc (w - 1) * (w ^ 2 + w + 1) = w ^ 3 - 1 := by ring
        _ = 0 := by rw [hw3, sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hwne1)
  let f : F → F := fun x => x ^ 2 + x
  let S : Finset F := Finset.univ.image f
  let T : Finset F := Finset.univ.filter (fun y : F => y + y ^ 2 + y ^ 4 + y ^ 8 = 0)
  have hsub : S ⊆ T := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, -, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hfrob : ∀ a b : F, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => add_pow_char a b 2
    have hx16 : x ^ 16 = x := by
      have h16 := FiniteField.pow_card x
      rw [hcard] at h16
      simpa using h16
    have heq2 : (x ^ 2 + x) ^ 2 = x ^ 4 + x ^ 2 := by
      rw [hfrob]; ring
    have heq4 : (x ^ 2 + x) ^ 4 = x ^ 8 + x ^ 4 := by
      calc (x ^ 2 + x) ^ 4 = ((x ^ 2 + x) ^ 2) ^ 2 := by ring
        _ = (x ^ 4 + x ^ 2) ^ 2 := by rw [heq2]
        _ = (x ^ 4) ^ 2 + (x ^ 2) ^ 2 := hfrob _ _
        _ = x ^ 8 + x ^ 4 := by ring
    have heq8 : (x ^ 2 + x) ^ 8 = x ^ 16 + x ^ 8 := by
      calc (x ^ 2 + x) ^ 8 = ((x ^ 2 + x) ^ 4) ^ 2 := by ring
        _ = (x ^ 8 + x ^ 4) ^ 2 := by rw [heq4]
        _ = (x ^ 8) ^ 2 + (x ^ 4) ^ 2 := hfrob _ _
        _ = x ^ 16 + x ^ 8 := by ring
    calc f x + (f x) ^ 2 + (f x) ^ 4 + (f x) ^ 8
        = (x ^ 2 + x) + (x ^ 4 + x ^ 2) + (x ^ 8 + x ^ 4) + (x ^ 16 + x ^ 8) := by
            simp only [f, heq2, heq4, heq8]
      _ = (x + x ^ 16) + (x ^ 2 + x ^ 2) + (x ^ 4 + x ^ 4) + (x ^ 8 + x ^ 8) := by ring
      _ = 0 := by rw [hx16, hchar2 x, hchar2 (x ^ 2), hchar2 (x ^ 4), hchar2 (x ^ 8)]; ring
  have hScard : S.card = 8 := by
    have hfib : ∀ y ∈ S, (Finset.univ.filter (fun x : F => f x = y)).card = 2 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x0, -, rfl⟩
      have hset : Finset.univ.filter (fun x : F => f x = f x0) = {x0, x0 + 1} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, f]
        constructor
        · intro hfx
          have hfac : (x - x0) * (x + x0 + 1) = 0 := by
            calc (x - x0) * (x + x0 + 1) = (x ^ 2 + x) - (x0 ^ 2 + x0) := by ring
              _ = 0 := by rw [hfx, sub_self]
          rcases mul_eq_zero.mp hfac with h1 | h2
          · left; exact sub_eq_zero.mp h1
          · right
            have h3 : x = -(x0 + 1) := eq_neg_of_add_eq_zero_left (by linear_combination h2)
            rw [h3, hneg]
        · rintro (rfl | rfl)
          · rfl
          · calc (x0 + 1) ^ 2 + (x0 + 1) = x0 ^ 2 + x0 + (x0 + x0) + (1 + 1) := by ring
              _ = x0 ^ 2 + x0 := by rw [hchar2, hchar2, add_zero, add_zero]
      rw [hset, Finset.card_pair]
      intro heq
      have h10 := congrArg (fun z => z - x0) heq
      simp at h10
    have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := S)
      (fun x _ => Finset.mem_image_of_mem f (Finset.mem_univ x))
    have hsum2 : ∑ y ∈ S, (Finset.univ.filter (fun x : F => f x = y)).card = S.card * 2 := by
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    rw [hsum2, Finset.card_univ, hcard] at hsum
    omega
  have hTcard : T.card ≤ 8 := by
    let P : Polynomial F := Polynomial.X ^ 8 + Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X
    have hPne : P ≠ 0 := by
      intro h0
      have hcoef := congrArg (fun q : Polynomial F => q.coeff 8) h0
      simp [P, Polynomial.coeff_X] at hcoef
    have hPdeg : P.natDegree ≤ 8 := by
      dsimp only [P]
      compute_degree!
    have hsubR : T ⊆ P.roots.toFinset := by
      intro y hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
      have hy0 := (Finset.mem_filter.mp hy).2
      simp only [Polynomial.IsRoot, P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
      linear_combination hy0
    calc T.card ≤ P.roots.toFinset.card := Finset.card_le_card hsubR
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ 8 := hPdeg
  have hST : S = T := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hw2T : w ^ 2 ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h4 : (w ^ 2) ^ 2 = w := by
      calc (w ^ 2) ^ 2 = w ^ 3 * w := by ring
        _ = w := by rw [hw3, one_mul]
    have h8 : (w ^ 2) ^ 4 = w ^ 2 := by
      calc (w ^ 2) ^ 4 = (w ^ 3) ^ 2 * w ^ 2 := by ring
        _ = w ^ 2 := by rw [hw3]; ring
    have h16 : (w ^ 2) ^ 8 = w := by
      calc (w ^ 2) ^ 8 = (w ^ 3) ^ 5 * w := by ring
        _ = w := by rw [hw3]; ring
    rw [h4, h8, h16]
    calc w ^ 2 + w + w ^ 2 + w = (w ^ 2 + w ^ 2) + (w + w) := by ring
      _ = 0 := by rw [hchar2, hchar2, add_zero]
  rw [← hST] at hw2T
  rcases Finset.mem_image.mp hw2T with ⟨x, -, hx⟩
  have hxsol : (x + 1) ^ (1 * (2 ^ 2 - 1)) - x ^ (1 * (2 ^ 2 - 1)) = w := by
    have h1 : (x + 1) ^ 3 - x ^ 3 = (x ^ 2 + x) + 1 := by
      calc (x + 1) ^ 3 - x ^ 3 = (x + 1) ^ 3 + x ^ 3 := by rw [sub_eq_add_neg, hneg]
        _ = (x ^ 3 + x ^ 3) + (x ^ 2 + x ^ 2) + x ^ 2 + (x + x) + x + 1 := by ring
        _ = (x ^ 2 + x) + 1 := by rw [hchar2 (x ^ 3), hchar2 (x ^ 2), hchar2 x]; ring
    dsimp only [f] at hx
    change (x + 1) ^ 3 - x ^ 3 = w
    rw [h1, hx]
    have hsum0 : (w ^ 2 + 1) + w = 0 := by linear_combination hw2
    calc w ^ 2 + 1 = -w := eq_neg_of_add_eq_zero_left hsum0
      _ = w := hneg w
  have hmem : x ∈ Finset.univ.filter (fun z : F => (z + 1) ^ (1 * (2 ^ 2 - 1)) - z ^ (1 * (2 ^ 2 - 1)) = w) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxsol⟩
  have hpos : 0 < deltaF 1 (2 ^ 2) w := Finset.card_pos.mpr ⟨x, hmem⟩
  omega

theorem exists_mul_mod_eq_one {k n : ℕ} (hn : 2 ≤ n) (hcop : Nat.Coprime k n) :
    ∃ a t : ℕ, k * a = n * t + 1 := by
  haveI : NeZero n := ⟨by omega⟩
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime k hcop
  let a : ℕ := (u⁻¹ : (ZMod n)ˣ).val.val
  have hmul : ((k * a : ℕ) : ZMod n) = 1 := by
    rw [Nat.cast_mul]
    have ha : (a : ZMod n) = ((u⁻¹ : (ZMod n)ˣ) : ZMod n) := ZMod.natCast_zmod_val _
    have hk : (k : ZMod n) = (u : ZMod n) := rfl
    rw [ha, hk, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hmod : (k * a) % n = 1 := by
    have h1 : ((k * a : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by simpa using hmul
    rw [ZMod.natCast_eq_natCast_iff'] at h1
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  refine ⟨a, (k * a) / n, ?_⟩
  have hdiv := Nat.div_add_mod (k * a) n
  omega

theorem u_pow_k_inj {F : Type} [Field F] {k q : ℕ}
    (hq : 1 ≤ q) (hcop : Nat.Coprime k (q + 1)) {u v : F}
    (hu : u ^ (q + 1) = 1) (hv : v ^ (q + 1) = 1) (huk : u ^ k = v ^ k) : u = v := by
  obtain ⟨a, t, hat⟩ := exists_mul_mod_eq_one (by omega : 2 ≤ q + 1) hcop
  calc u = (u ^ (q + 1)) ^ t * u := by rw [hu, one_pow, one_mul]
    _ = u ^ ((q + 1) * t + 1) := by rw [← pow_mul, pow_succ]
    _ = (u ^ k) ^ a := by rw [← hat, pow_mul]
    _ = (v ^ k) ^ a := by rw [huk]
    _ = v ^ ((q + 1) * t + 1) := by rw [← pow_mul, hat]
    _ = (v ^ (q + 1)) ^ t * v := by rw [pow_succ, pow_mul]
    _ = v := by rw [hv, one_pow, one_mul]

theorem u_pow_k_surj {F : Type} [Field F] {k q : ℕ}
    (hq : 1 ≤ q) (hcop : Nat.Coprime k (q + 1)) {y : F}
    (hy : y ^ (q + 1) = 1) : ∃ z : F, z ^ (q + 1) = 1 ∧ z ^ k = y := by
  obtain ⟨a, t, hat⟩ := exists_mul_mod_eq_one (by omega : 2 ≤ q + 1) hcop
  refine ⟨y ^ a, ?_, ?_⟩
  · rw [← pow_mul, mul_comm, pow_mul, hy, one_pow]
  · calc (y ^ a) ^ k = y ^ (k * a) := by rw [← pow_mul, mul_comm]
      _ = y ^ ((q + 1) * t + 1) := by rw [hat]
      _ = (y ^ (q + 1)) ^ t * y := by rw [pow_succ, pow_mul]
      _ = y := by rw [hy, one_pow, one_mul]

theorem card_pow_eq_one_units {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd0 : 0 < d) (hd : d ∣ Fintype.card F - 1) :
    (Finset.univ.filter (fun u : Fˣ => u ^ d = 1)).card = d := by
  have hle : (Finset.univ.filter (fun u : Fˣ => u ^ d = 1)).card ≤ d :=
    IsCyclic.card_pow_eq_one_le hd0
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have hcard_u : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  rw [hcard_u] at hg
  rcases hd with ⟨s, hs⟩
  have hsub : (Finset.range d).image (fun j => g ^ (j * s)) ⊆
      Finset.univ.filter (fun u : Fˣ => u ^ d = 1) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨j, -, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← pow_mul, show j * s * d = (d * s) * j by ring, ← hs, ← hg, pow_mul, pow_orderOf_eq_one, one_pow]
  have hinj : Set.InjOn (fun j => g ^ (j * s)) ↑(Finset.range d) := by
    intro j1 hj1 j2 hj2 heq
    rw [Finset.mem_coe, Finset.mem_range] at hj1 hj2
    wlog hle12 : j1 ≤ j2 generalizing j1 j2
    · exact (this hj2 hj1 heq.symm (by omega)).symm
    have hdiff : g ^ ((j2 - j1) * s) = 1 := by
      have hmul : g ^ (j1 * s) * g ^ ((j2 - j1) * s) = g ^ (j1 * s) * 1 := by
        dsimp only at heq
        rw [← pow_add, ← Nat.add_mul, Nat.add_sub_cancel' hle12, ← heq, mul_one]
      exact mul_left_cancel hmul
    have hdvd : orderOf g ∣ (j2 - j1) * s := orderOf_dvd_of_pow_eq_one hdiff
    rw [hg, hs] at hdvd
    have hs_pos : 0 < s := by
      by_contra hs0
      have hs0' : s = 0 := by omega
      rw [hs0', mul_zero] at hs
      have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
      omega
    have hd_dvd : d ∣ j2 - j1 := (Nat.mul_dvd_mul_iff_right hs_pos).mp hdvd
    have hzero : j2 - j1 = 0 := Nat.eq_zero_of_dvd_of_lt hd_dvd (by omega)
    omega
  have hge : d ≤ (Finset.univ.filter (fun u : Fˣ => u ^ d = 1)).card := by
    calc d = (Finset.range d).card := (Finset.card_range d).symm
      _ = ((Finset.range d).image (fun j => g ^ (j * s))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ.filter (fun u : Fˣ => u ^ d = 1)).card := Finset.card_le_card hsub
  omega

theorem card_Fq_ne_zero {F : Type} [Field F] [Fintype F] [DecidableEq F] {q : ℕ}
    (hq : 2 ≤ q) (hcard : Fintype.card F = q ^ 2) :
    (Finset.univ.filter (fun x : F => x ≠ 0 ∧ x ^ q = x)).card = q - 1 := by
  have hdvd : q - 1 ∣ Fintype.card F - 1 := by
    rw [hcard]
    refine ⟨q + 1, ?_⟩
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
    ring
  have hU := card_pow_eq_one_units (F := F) (d := q - 1) (by omega) hdvd
  rw [← hU]
  refine Finset.card_bij (fun (x : F) hx => Units.mk0 x (Finset.mem_filter.mp hx).2.1) ?_ ?_ ?_
  · intro x hx
    have ⟨hx0, hxq⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    have hmul : x ^ (q - 1) * x = 1 * x := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hxq, one_mul]
    exact mul_right_cancel₀ hx0 hmul
  · intro x1 _ x2 _ heq
    exact congrArg Units.val heq
  · intro u hu
    have huq : (u : F) ^ (q - 1) = 1 := by
      have := (Finset.mem_filter.mp hu).2
      simpa using congrArg Units.val this
    refine ⟨(u : F), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.ne_zero, ?_⟩, by ext; rfl⟩
    calc (u : F) ^ q = (u : F) ^ (q - 1) * (u : F) := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ = (u : F) := by rw [huq, one_mul]

theorem card_U_eq {F : Type} [Field F] [Fintype F] [DecidableEq F] {q : ℕ}
    (hq : 2 ≤ q) (hcard : Fintype.card F = q ^ 2) :
    (Finset.univ.filter (fun x : F => x ^ (q + 1) = 1)).card = q + 1 := by
  have hdvd : q + 1 ∣ Fintype.card F - 1 := by
    rw [hcard]
    refine ⟨q - 1, ?_⟩
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
    ring
  have hU := card_pow_eq_one_units (F := F) (d := q + 1) (by omega) hdvd
  calc (Finset.univ.filter (fun x : F => x ^ (q + 1) = 1)).card
      = (Finset.univ.filter (fun u : Fˣ => u ^ (q + 1) = 1)).card := by
        refine Finset.card_bij (fun (x : F) hx => Units.mk0 x (by
          intro h0; have hx1 := (Finset.mem_filter.mp hx).2; rw [h0, zero_pow (by omega)] at hx1; exact zero_ne_one hx1)) ?_ ?_ ?_
        · intro x hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          ext
          simpa using (Finset.mem_filter.mp hx).2
        · intro x1 _ x2 _ heq
          exact congrArg Units.val heq
        · intro u hu
          refine ⟨(u : F), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext; rfl⟩
          simpa using congrArg Units.val (Finset.mem_filter.mp hu).2
    _ = q + 1 := hU

theorem card_norm_fiber {F : Type} [Field F] [Fintype F] [DecidableEq F] {q : ℕ}
    (hq : 2 ≤ q) (hcard : Fintype.card F = q ^ 2) {a : F} (ha0 : a ≠ 0) (haq : a ^ q = a) :
    (Finset.univ.filter (fun b : F => b ^ (q + 1) = a)).card = q + 1 := by
  let S : Finset F := Finset.univ.filter (fun x : F => x ≠ 0)
  let T : Finset F := Finset.univ.filter (fun x : F => x ≠ 0 ∧ x ^ q = x)
  have hmaps : ∀ b ∈ S, b ^ (q + 1) ∈ T := by
    intro b hb
    have hb0 : b ≠ 0 := (Finset.mem_filter.mp hb).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pow_ne_zero _ hb0, norm_pow_q hcard b⟩
  have hfib_le : ∀ t ∈ T, (S.filter (fun b => b ^ (q + 1) = t)).card ≤ q + 1 := by
    intro t _
    by_cases hne : (S.filter (fun b => b ^ (q + 1) = t)).Nonempty
    · obtain ⟨b0, hb0⟩ := hne
      have hb0_ne : b0 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb0).1).2
      have hb0_eq : b0 ^ (q + 1) = t := (Finset.mem_filter.mp hb0).2
      have hcard_eq : (S.filter (fun b => b ^ (q + 1) = t)).card =
          (Finset.univ.filter (fun u : F => u ^ (q + 1) = 1)).card := by
        refine Finset.card_bij (fun b _ => b / b0) ?_ ?_ ?_
        · intro b hb
          have hb_eq : b ^ (q + 1) = t := (Finset.mem_filter.mp hb).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [div_pow, hb_eq, hb0_eq, div_self (hb0_eq ▸ pow_ne_zero _ hb0_ne)]
        · intro b1 _ b2 _ heq
          exact (div_left_inj' hb0_ne).mp heq
        · intro u hu
          have hu1 : u ^ (q + 1) = 1 := (Finset.mem_filter.mp hu).2
          have hu0 : u ≠ 0 := by intro h0; rw [h0, zero_pow (by omega)] at hu1; exact zero_ne_one hu1
          refine ⟨u * b0, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_ne_zero hu0 hb0_ne⟩, ?_⟩,
            mul_div_cancel_right₀ u hb0_ne⟩
          rw [mul_pow, hu1, one_mul, hb0_eq]
      rw [hcard_eq, card_U_eq hq hcard]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      omega
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun b : F => b ^ (q + 1)) (s := S) (t := T) hmaps
  have hScard : S.card = q ^ 2 - 1 := by
    have hcompl : S = Finset.univ.erase 0 := by
      ext x; simp [S]
    rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard]
  have hTcard : T.card = q - 1 := card_Fq_ne_zero hq hcard
  have haT : a ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0, haq⟩
  have hsum_ub : ∑ t ∈ T, (S.filter (fun b => b ^ (q + 1) = t)).card ≤ T.card * (q + 1) := by
    calc ∑ t ∈ T, (S.filter (fun b => b ^ (q + 1) = t)).card
        ≤ ∑ _t ∈ T, (q + 1) := Finset.sum_le_sum hfib_le
      _ = T.card * (q + 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hprod : (q - 1) * (q + 1) = q ^ 2 - 1 := by
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
    ring
  have hsum_eq : ∑ t ∈ T, (S.filter (fun b => b ^ (q + 1) = t)).card = ∑ _t ∈ T, (q + 1) := by
    rw [← hsum, hScard, Finset.sum_const, smul_eq_mul, hTcard, hprod]
  have hall : ∀ t ∈ T, (S.filter (fun b => b ^ (q + 1) = t)).card = q + 1 := by
    intro t ht
    by_contra hne
    have hlt : (S.filter (fun b => b ^ (q + 1) = t)).card < q + 1 :=
      lt_of_le_of_ne (hfib_le t ht) hne
    have hstrict : ∑ x ∈ T, (S.filter (fun b => b ^ (q + 1) = x)).card < ∑ _x ∈ T, (q + 1) :=
      Finset.sum_lt_sum hfib_le ⟨t, ht, hlt⟩
    omega
  have ha_eq := hall a haT
  have hfilt : Finset.univ.filter (fun b : F => b ^ (q + 1) = a) = S.filter (fun b => b ^ (q + 1) = a) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · intro hb
      refine ⟨?_, hb⟩
      intro h0
      rw [h0, zero_pow (by omega)] at hb
      exact ha0 hb.symm
    · exact And.right
  rw [hfilt, ha_eq]

theorem deltaF_p2_zero {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hcop : Nat.Coprime k (2 ^ m + 1))
    (hcard : Fintype.card F = (2 ^ m) ^ 2) :
    (∀ x : F, (x + 1) ^ (k * (2 ^ m - 1)) - x ^ (k * (2 ^ m - 1)) = 0 ↔
      x ≠ 0 ∧ x ≠ 1 ∧ x ^ (2 ^ m) = x) ∧
    deltaF k (2 ^ m) (0 : F) = 2 ^ m - 2 := by
  set q := 2 ^ m with hq_def
  have hq2 : 2 ≤ q := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have hcard2 : Fintype.card F = 2 ^ (2 * m) := by rw [hcard, hq_def, ← pow_mul, mul_comm]
  haveI : CharP F 2 := charP_of_card_eq_pow Nat.prime_two (by omega) hcard2
  have hchar2 : ∀ a : F, a + a = 0 := by
    intro a; have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    calc a + a = (2 : F) * a := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hd_pos : 0 < k * (q - 1) := Nat.mul_pos hk (by omega)
  have hiff : ∀ x : F, (x + 1) ^ (k * (q - 1)) - x ^ (k * (q - 1)) = 0 ↔
      x ≠ 0 ∧ x ≠ 1 ∧ x ^ q = x := by
    intro x
    rw [sub_eq_zero]
    constructor
    · intro hx
      have hx0 : x ≠ 0 := by
        intro h0
        rw [h0, zero_add, one_pow, zero_pow hd_pos.ne'] at hx
        exact one_ne_zero hx
      have hx1 : x ≠ 1 := by
        intro h1
        rw [h1, hchar2 1, zero_pow hd_pos.ne', one_pow] at hx
        exact zero_ne_one hx
      have hx1_ne : x + 1 ≠ 0 := by
        intro h0
        have : x = 1 := by
          have := congrArg (fun z => z + 1) h0
          simpa [add_assoc, hchar2] using this
        exact hx1 this
      have hdiv_eq : ((x + 1) / x) ^ (k * (q - 1)) = 1 := by
        rw [div_pow, hx, div_self (pow_ne_zero _ hx0)]
      have hu : ((x + 1) / x) ^ (q - 1) ∈ ({u : F | u ^ (q + 1) = 1} : Set F) :=
        unit_pow_q_add_one (by omega) hcard (div_ne_zero hx1_ne hx0)
      have hpow_k : (((x + 1) / x) ^ (q - 1)) ^ k = 1 ^ k := by
        rw [← pow_mul, mul_comm, hdiv_eq, one_pow]
      have hq1 : ((x + 1) / x) ^ (q - 1) = 1 :=
        u_pow_k_inj (by omega) hcop hu (one_pow _) hpow_k
      have hq_eq : ((x + 1) / x) ^ q = (x + 1) / x := by
        calc ((x + 1) / x) ^ q = ((x + 1) / x) ^ (q - 1) * ((x + 1) / x) := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          _ = (x + 1) / x := by rw [hq1, one_mul]
      rw [div_pow, add_pow_char_pow, one_pow] at hq_eq
      have hcross : (x ^ q + 1) * x = (x + 1) * x ^ q := by
        have hxqp : x ^ q ≠ 0 := pow_ne_zero _ hx0
        field_simp [hx0, hxqp] at hq_eq
        linear_combination hq_eq
      have hxq : x ^ q = x := by linear_combination -hcross
      exact ⟨hx0, hx1, hxq⟩
    · rintro ⟨hx0, hx1, hxq⟩
      have hx1_ne : x + 1 ≠ 0 := by
        intro h0
        have : x = 1 := by
          have := congrArg (fun z => z + 1) h0
          simpa [add_assoc, hchar2] using this
        exact hx1 this
      have hx_q1 : x ^ (q - 1) = 1 := by
        have h1 : x ^ (q - 1) * x = 1 * x := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega), hxq, one_mul]
        exact mul_right_cancel₀ hx0 h1
      have hx1_q : (x + 1) ^ q = x + 1 := by
        rw [add_pow_char_pow, hxq, one_pow]
      have hx1_q1 : (x + 1) ^ (q - 1) = 1 := by
        have h1 : (x + 1) ^ (q - 1) * (x + 1) = 1 * (x + 1) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega), hx1_q, one_mul]
        exact mul_right_cancel₀ hx1_ne h1
      rw [mul_comm, pow_mul, pow_mul, hx1_q1, hx_q1]
  refine ⟨hiff, ?_⟩
  unfold deltaF
  have hfilt : Finset.univ.filter (fun x : F => (x + 1) ^ (k * (q - 1)) - x ^ (k * (q - 1)) = 0) =
      (Finset.univ.filter (fun x : F => x ≠ 0 ∧ x ^ q = x)).erase 1 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hiff]
    tauto
  have h1mem : (1 : F) ∈ Finset.univ.filter (fun x : F => x ≠ 0 ∧ x ^ q = x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_ne_zero, one_pow q⟩
  rw [hfilt, Finset.card_erase_of_mem h1mem, card_Fq_ne_zero hq2 hcard]
  omega

theorem deltaF_p2_even {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k : ℕ} (hm : 0 < m) (hcard : Fintype.card F = (2 ^ m) ^ 2) (b : F) :
    Even (deltaF k (2 ^ m) b) := by
  have hcard2 : Fintype.card F = 2 ^ (2 * m) := by rw [hcard, ← pow_mul, mul_comm]
  haveI : CharP F 2 := charP_of_card_eq_pow Nat.prime_two (by omega) hcard2
  have hchar2 : ∀ a : F, a + a = 0 := by
    intro a; have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    calc a + a = (2 : F) * a := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hneg : ∀ a : F, -a = a := by
    intro a; exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; linear_combination -(hchar2 a))
  set S := Finset.univ.filter (fun x : F => (x + 1) ^ (k * (2 ^ m - 1)) - x ^ (k * (2 ^ m - 1)) = b)
  change Even S.card
  have hinv : ∀ x ∈ S, x + 1 ∈ S ∧ x + 1 ≠ x ∧ (x + 1) + 1 = x := by
    intro x hx
    have hxeq := (Finset.mem_filter.mp hx).2
    have hadd1 : (x + 1) + 1 = x := by rw [add_assoc, hchar2 1, add_zero]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_, hadd1⟩
    · rw [hadd1, sub_eq_add_neg, hneg]
      rw [sub_eq_add_neg, hneg] at hxeq
      rw [add_comm]
      exact hxeq
    · intro heq
      have h10 := congrArg (fun z => z - x) heq
      simp at h10
  have hpart : ∀ s : Finset F, (∀ x ∈ s, x + 1 ∈ s) → Even s.card := by
    intro s
    induction s using Finset.strongInduction with
    | H s ih =>
      intro hs
      by_cases hemp : s = ∅
      · subst hemp; simp
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hx1 : x + 1 ∈ s := hs x hx
        have hne : x + 1 ≠ x := by intro heq; have := congrArg (fun z => z - x) heq; simp at this
        have hadd1 : (x + 1) + 1 = x := by rw [add_assoc, hchar2 1, add_zero]
        let s' := (s.erase x).erase (x + 1)
        have hss : s' ⊂ s := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
          · intro heq; have : x ∈ s' := heq ▸ hx; simp [s'] at this
        have hs' : ∀ y ∈ s', y + 1 ∈ s' := by
          intro y hy
          have hy_s : y ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
          have hy_ne1 : y ≠ x + 1 := (Finset.mem_erase.mp hy).1
          have hy_ne0 : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hs y hy_s⟩⟩
          · intro h; apply hy_ne0; have := congrArg (fun z => z + 1) h; rwa [add_assoc, hchar2 1, add_zero, hadd1] at this
          · intro h; apply hy_ne1; have := congrArg (fun z => z + 1) h; rwa [add_assoc, hchar2 1, add_zero] at this
        have heven' : Even s'.card := ih s' hss hs'
        have hcard_s : s.card = s'.card + 2 := by
          have hmem1 : x + 1 ∈ s.erase x := Finset.mem_erase.mpr ⟨hne, hx1⟩
          have h1 : (s.erase x).card = s'.card + 1 := by
            dsimp only [s']
            rw [Finset.card_erase_add_one hmem1]
          have h2 : s.card = (s.erase x).card + 1 := by
            rw [Finset.card_erase_add_one hx]
          omega
        rw [hcard_s]
        rcases heven' with ⟨r, hr⟩
        exact ⟨r + 1, by omega⟩
  exact hpart S (fun x hx => (hinv x hx).1)

theorem deltaF_p2_b_ne_zero_map {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hcop : Nat.Coprime k (2 ^ m + 1))
    (hcard : Fintype.card F = (2 ^ m) ^ 2) {b : F} (hb : b ≠ 0) :
    ∀ (x : F), x ≠ 0 → x ≠ 1 → (x + 1) ^ (k * (2 ^ m - 1)) - x ^ (k * (2 ^ m - 1)) = b →
      (x ^ (k * (2 ^ m - 1))) ^ (2 ^ m + 1) = 1 ∧
      (x ^ (k * (2 ^ m - 1))) ^ 2 + b * (x ^ (k * (2 ^ m - 1))) + (b ^ (2 ^ m - 1))⁻¹ = 0 ∧
      ∀ (b' z : F), b' ^ (2 ^ m + 1) = 1 → b' ^ k = b ^ (2 ^ m - 1) →
        z ^ (2 ^ m + 1) = 1 → z ^ k = x ^ (k * (2 ^ m - 1)) →
        b' * z ^ 2 + 1 ≠ 0 ∧ x = (b' * z + 1) / (b' * z ^ 2 + 1) := by
  intro x hx0 hx1 hdx
  set q := 2 ^ m with hq_def
  have hq2 : 2 ≤ q := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have hcard2 : Fintype.card F = 2 ^ (2 * m) := by rw [hcard, hq_def, ← pow_mul, mul_comm]
  haveI : CharP F 2 := charP_of_card_eq_pow Nat.prime_two (by omega) hcard2
  have hchar2 : ∀ a : F, a + a = 0 := by
    intro a; have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    calc a + a = (2 : F) * a := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hneg : ∀ a : F, -a = a := by
    intro a; exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; linear_combination -(hchar2 a))
  have hx1_ne : x + 1 ≠ 0 := by
    intro h0; apply hx1
    have := congrArg (fun z => z + 1) h0
    simpa [add_assoc, hchar2] using this
  have hdx_add : (x + 1) ^ (k * (q - 1)) + x ^ (k * (q - 1)) = b := by
    rwa [sub_eq_add_neg, hneg] at hdx
  have hpow_mul_split : ∀ a : F, a ≠ 0 → a ^ (k * (q - 1)) * a ^ k = a ^ (k * q) := by
    intro a _
    rw [← pow_add]
    congr 1
    have : k * (q - 1) + k = k * q := by
      have h1 : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
      calc k * (q - 1) + k = k * (q - 1 + 1) := by ring
        _ = k * q := by rw [h1]
    exact this
  have heq4 : (x + 1) ^ (k * q) * x ^ k + x ^ (k * q) * (x + 1) ^ k = b * x ^ k * (x + 1) ^ k := by
    have hmul := congrArg (fun t => t * (x ^ k * (x + 1) ^ k)) hdx_add
    have hlhs : ((x + 1) ^ (k * (q - 1)) + x ^ (k * (q - 1))) * (x ^ k * (x + 1) ^ k) =
        (x + 1) ^ (k * q) * x ^ k + x ^ (k * q) * (x + 1) ^ k := by
      calc ((x + 1) ^ (k * (q - 1)) + x ^ (k * (q - 1))) * (x ^ k * (x + 1) ^ k)
          = ((x + 1) ^ (k * (q - 1)) * (x + 1) ^ k) * x ^ k + (x ^ (k * (q - 1)) * x ^ k) * (x + 1) ^ k := by ring
        _ = (x + 1) ^ (k * q) * x ^ k + x ^ (k * q) * (x + 1) ^ k := by
            rw [hpow_mul_split (x + 1) hx1_ne, hpow_mul_split x hx0]
    rw [hlhs] at hmul
    linear_combination hmul
  have heq5 : (b * x ^ k * (x + 1) ^ k) ^ q = b * x ^ k * (x + 1) ^ k := by
    rw [← heq4, add_pow_char_pow, mul_pow, mul_pow]
    have hq_sq : ∀ a : F, (a ^ (k * q)) ^ q = a ^ k := by
      intro a
      rw [← pow_mul, show k * q * q = q ^ 2 * k by ring, pow_mul, pow_q_sq_eq hcard]
    rw [hq_sq (x + 1), hq_sq x, ← pow_mul, ← pow_mul]
    ring
  have hprod_ne : b * x ^ k * (x + 1) ^ k ≠ 0 :=
    mul_ne_zero (mul_ne_zero hb (pow_ne_zero _ hx0)) (pow_ne_zero _ hx1_ne)
  have heq9 : (b * x ^ k * (x + 1) ^ k) ^ (q - 1) = 1 := by
    have h1 : (b * x ^ k * (x + 1) ^ k) ^ (q - 1) * (b * x ^ k * (x + 1) ^ k) =
        1 * (b * x ^ k * (x + 1) ^ k) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), heq5, one_mul]
    exact mul_right_cancel₀ hprod_ne h1
  set y : F := x ^ (k * (q - 1)) with hy_def
  have hyU : y ^ (q + 1) = 1 := by
    rw [hy_def, mul_comm, pow_mul, ← pow_mul, mul_comm, pow_mul, unit_pow_q_add_one (by omega) hcard hx0, one_pow]
  have hy_ne : y ≠ 0 := pow_ne_zero _ hx0
  have hbq1_ne : b ^ (q - 1) ≠ 0 := pow_ne_zero _ hb
  have heq9_split : b ^ (q - 1) * y * (x + 1) ^ (k * (q - 1)) = 1 := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at heq9
    exact heq9
  have hxp1 : (x + 1) ^ (k * (q - 1)) = (b ^ (q - 1) * y)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    exact heq9_split
  have hquad : y ^ 2 + b * y + (b ^ (q - 1))⁻¹ = 0 := by
    have h7 : (b ^ (q - 1) * y)⁻¹ + y = b := by rw [← hxp1]; exact hdx_add
    have h8 := congrArg (fun t => t * y) h7
    have hlhs : ((b ^ (q - 1) * y)⁻¹ + y) * y = (b ^ (q - 1))⁻¹ + y ^ 2 := by
      rw [add_mul, mul_inv, mul_assoc, inv_mul_cancel₀ hy_ne, mul_one, sq]
    rw [hlhs] at h8
    have : (y ^ 2 + b * y + (b ^ (q - 1))⁻¹) = ((b ^ (q - 1))⁻¹ + y ^ 2) + b * y := by ring
    rw [this, h8, hchar2]
  refine ⟨hyU, hquad, ?_⟩
  intro b' z hb'U hb'k hzU hzk
  have hxz : x ^ (q - 1) = z := by
    refine u_pow_k_inj (by omega) hcop (unit_pow_q_add_one (by omega) hcard hx0) hzU ?_
    rw [← pow_mul, mul_comm, ← hy_def, hzk]
  have hxp1_z : b' * z * (x + 1) ^ (q - 1) = 1 := by
    have hU_lhs : (b' * z * (x + 1) ^ (q - 1)) ^ (q + 1) = 1 := by
      rw [mul_pow, mul_pow, hb'U, hzU, unit_pow_q_add_one (by omega) hcard hx1_ne]
      ring
    refine u_pow_k_inj (by omega) hcop hU_lhs (one_pow _) ?_
    rw [mul_pow, mul_pow, hb'k, hzk, ← pow_mul, mul_comm (q - 1) k, one_pow]
    exact heq9_split
  have hden_ne : b' * z ^ 2 + 1 ≠ 0 := by
    intro h0
    have hbz2 : b' * z ^ 2 = 1 := by
      have := eq_neg_of_add_eq_zero_left h0
      rwa [hneg] at this
    have hpowk : b ^ (q - 1) * y ^ 2 = 1 := by
      calc b ^ (q - 1) * y ^ 2 = b' ^ k * (z ^ k) ^ 2 := by rw [hb'k, hzk]
        _ = (b' * z ^ 2) ^ k := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
        _ = 1 := by rw [hbz2, one_pow]
    have hby0 : b * y = 0 := by
      have hmul := congrArg (fun t => b ^ (q - 1) * t) hquad
      rw [mul_zero, mul_add, mul_add, mul_inv_cancel₀ hbq1_ne, hpowk] at hmul
      have : b ^ (q - 1) * (b * y) = 0 := by
        calc b ^ (q - 1) * (b * y) = (1 + b ^ (q - 1) * (b * y) + 1) - (1 + 1) := by ring
          _ = 0 := by rw [hmul, hchar2 1, sub_self]
      exact (mul_eq_zero.mp this).resolve_left hbq1_ne
    exact mul_ne_zero hb hy_ne hby0
  refine ⟨hden_ne, ?_⟩
  have hxq : x ^ q = z * x := by
    calc x ^ q = x ^ (q - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ = z * x := by rw [hxz]
  have hxp1_q : b' * z * (x + 1) ^ q = x + 1 := by
    calc b' * z * (x + 1) ^ q = b' * z * ((x + 1) ^ (q - 1) * (x + 1)) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ = (b' * z * (x + 1) ^ (q - 1)) * (x + 1) := by ring
      _ = x + 1 := by rw [hxp1_z, one_mul]
  rw [add_pow_char_pow, hxq, one_pow] at hxp1_q
  have hlin : (b' * z ^ 2 + 1) * x = b' * z + 1 := by
    have h1 : (b' * z ^ 2 + 1) * x + (b' * z + 1) = (b' * z * (z * x + 1) + (x + 1)) := by ring
    rw [hxp1_q, hchar2] at h1
    rw [eq_neg_of_add_eq_zero_left h1, hneg]
  exact eq_div_of_mul_eq hden_ne (by rw [mul_comm]; exact hlin)

theorem deltaF_p2_b_ne_01_cases {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hcop : Nat.Coprime k (2 ^ m + 1))
    (hcard : Fintype.card F = (2 ^ m) ^ 2) {b : F} (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    deltaF k (2 ^ m) b = 0 ∨ deltaF k (2 ^ m) b = 2 := by
  set q := 2 ^ m with hq_def
  have hq2 : 2 ≤ q := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have hcard2 : Fintype.card F = 2 ^ (2 * m) := by rw [hcard, hq_def, ← pow_mul, mul_comm]
  haveI : CharP F 2 := charP_of_card_eq_pow Nat.prime_two (by omega) hcard2
  have hchar2 : ∀ a : F, a + a = 0 := by
    intro a; have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    calc a + a = (2 : F) * a := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hd_pos : 0 < k * (q - 1) := Nat.mul_pos hk (by omega)
  obtain ⟨b', hb'U, hb'k⟩ := u_pow_k_surj (by omega) hcop (unit_pow_q_add_one (by omega) hcard hb0)
  let S := Finset.univ.filter (fun x : F => (x + 1) ^ (k * (q - 1)) - x ^ (k * (q - 1)) = b)
  let Q := Finset.univ.filter (fun y : F => y ^ (q + 1) = 1 ∧ y ^ 2 + b * y + (b ^ (q - 1))⁻¹ = 0)
  have hle : S.card ≤ Q.card := by
    refine Finset.card_le_card_of_injOn (fun x => x ^ (k * (q - 1))) ?_ ?_
    · intro x hx
      have hdx := (Finset.mem_filter.mp hx).2
      have hx0 : x ≠ 0 := by
        intro h0; rw [h0, zero_add, one_pow, zero_pow hd_pos.ne', sub_zero] at hdx
        exact hb1 hdx.symm
      have hx1 : x ≠ 1 := by
        intro h1; rw [h1, hchar2 1, zero_pow hd_pos.ne', one_pow, zero_sub] at hdx
        have hneg1 : (-1 : F) = 1 := by
          have := eq_neg_of_add_eq_zero_left (hchar2 1); exact this.symm
        rw [hneg1] at hdx
        exact hb1 hdx.symm
      have hmap := deltaF_p2_b_ne_zero_map hm hk hcop hcard hb0 x hx0 hx1 hdx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap.1, hmap.2.1⟩
    · intro x1 hx1 x2 hx2 hy_eq
      have hdx1 := (Finset.mem_filter.mp hx1).2
      have hdx2 := (Finset.mem_filter.mp hx2).2
      have hne01 : ∀ x : F, (x + 1) ^ (k * (q - 1)) - x ^ (k * (q - 1)) = b → x ≠ 0 ∧ x ≠ 1 := by
        intro x hdx
        refine ⟨?_, ?_⟩
        · intro h0; rw [h0, zero_add, one_pow, zero_pow hd_pos.ne', sub_zero] at hdx; exact hb1 hdx.symm
        · intro h1; rw [h1, hchar2 1, zero_pow hd_pos.ne', one_pow, zero_sub] at hdx
          have hneg1 : (-1 : F) = 1 := (eq_neg_of_add_eq_zero_left (hchar2 1)).symm
          rw [hneg1] at hdx; exact hb1 hdx.symm
      have ⟨h10, h11⟩ := hne01 x1 hdx1
      have ⟨h20, h21⟩ := hne01 x2 hdx2
      have hm1 := deltaF_p2_b_ne_zero_map hm hk hcop hcard hb0 x1 h10 h11 hdx1
      have hm2 := deltaF_p2_b_ne_zero_map hm hk hcop hcard hb0 x2 h20 h21 hdx2
      obtain ⟨z, hzU, hzk⟩ := u_pow_k_surj (by omega) hcop hm1.1
      dsimp only at hy_eq
      have heq1 := (hm1.2.2 b' z hb'U hb'k hzU hzk).2
      have heq2 := (hm2.2.2 b' z hb'U hb'k hzU (by rw [hzk, hy_eq])).2
      rw [heq1, heq2]
  have hQle : Q.card ≤ 2 := by
    let P : Polynomial F := Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C ((b ^ (q - 1))⁻¹)
    have hPne : P ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : Polynomial F => p.coeff 2) h0
      simp [P, Polynomial.coeff_X, Polynomial.coeff_C] at hc
    have hPdeg : P.natDegree ≤ 2 := by dsimp only [P]; compute_degree!
    have hsub : Q ⊆ P.roots.toFinset := by
      intro y hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
      have hy0 := (Finset.mem_filter.mp hy).2.2
      simp only [Polynomial.IsRoot, P, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      exact hy0
    calc Q.card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ 2 := hPdeg
  have heven : Even S.card := deltaF_p2_even hm hcard b
  rcases heven with ⟨r, hr⟩
  have hle2 : S.card ≤ 2 := hle.trans hQle
  change S.card = 0 ∨ S.card = 2
  omega

theorem deltaF_p2_one_and_w {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hcop : Nat.Coprime k (2 ^ m + 1))
    (hcard : Fintype.card F = (2 ^ m) ^ 2) :
    (Even m → Finset.univ.filter (fun x : F =>
        (x + 1) ^ (k * (2 ^ m - 1)) - x ^ (k * (2 ^ m - 1)) = 1) = {0, 1}) ∧
    (Odd m → ∀ w : F, IsPrimitiveRoot w 3 →
      Finset.univ.filter (fun x : F =>
        (x + 1) ^ (k * (2 ^ m - 1)) - x ^ (k * (2 ^ m - 1)) = 1) = {0, 1, w, w ^ 2} ∧
      deltaF k (2 ^ m) w = 0 ∧ deltaF k (2 ^ m) (w ^ 2) = 0) := by
  set q := 2 ^ m with hq_def
  have hq2 : 2 ≤ q := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have hcard2 : Fintype.card F = 2 ^ (2 * m) := by rw [hcard, hq_def, ← pow_mul, mul_comm]
  haveI : CharP F 2 := charP_of_card_eq_pow Nat.prime_two (by omega) hcard2
  have hchar2 : ∀ a : F, a + a = 0 := by
    intro a; have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    calc a + a = (2 : F) * a := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hneg : ∀ a : F, -a = a := by
    intro a; exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; linear_combination -(hchar2 a))
  have hd_pos : 0 < k * (q - 1) := Nat.mul_pos hk (by omega)
  have h0sol : ((0 : F) + 1) ^ (k * (q - 1)) - (0 : F) ^ (k * (q - 1)) = 1 := by
    rw [zero_add, one_pow, zero_pow hd_pos.ne', sub_zero]
  have h1sol : ((1 : F) + 1) ^ (k * (q - 1)) - (1 : F) ^ (k * (q - 1)) = 1 := by
    rw [hchar2 1, zero_pow hd_pos.ne', one_pow, zero_sub, hneg]
  constructor
  · intro heven
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hdx
      by_contra hnot
      push_neg at hnot
      have hmap := deltaF_p2_b_ne_zero_map hm hk hcop hcard one_ne_zero x hnot.1 hnot.2 hdx
      have htr : ∑ i ∈ Finset.range m, (((1 : F) ^ (q + 1))⁻¹) ^ (2 ^ i) = 0 := by
        simp only [one_pow, inv_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rcases heven with ⟨r, hr⟩
        rw [hr, Nat.cast_add, hchar2]
      have hlem2 := prove_claim_2 m hm F hcard 1 one_ne_zero
      have hcard_ne2 : (Finset.univ.filter (fun y : F =>
          y ^ (q + 1) = 1 ∧ y ^ 2 + 1 * y + ((1 : F) ^ (q - 1))⁻¹ = 0)).card ≠ 2 := by
        intro hc2
        have h1eq := hlem2.mp hc2
        rw [htr] at h1eq
        exact zero_ne_one h1eq
      set y := x ^ (k * (q - 1))
      have hy1 : y ^ (q + 1) = 1 := hmap.1
      have hyq : y ^ 2 + 1 * y + ((1 : F) ^ (q - 1))⁻¹ = 0 := hmap.2.1
      have hy_ne : y ≠ y + 1 := by intro h; have := congrArg (fun z => z - y) h; simp at this
      have hy1_U : (y + 1) ^ (q + 1) = 1 := by
        have hys : y ^ 2 + y + 1 = 0 := by simpa using hyq
        have hy_inv : y + 1 = y⁻¹ := by
          have hy0 : y ≠ 0 := by intro h0; rw [h0] at hys; simp at hys
          apply eq_inv_of_mul_eq_one_right
          have : y * (y + 1) = y ^ 2 + y := by ring
          rw [this]
          have h1 : (y ^ 2 + y) + 1 = 0 := hys
          rw [eq_neg_of_add_eq_zero_left h1, hneg]
        rw [hy_inv, inv_pow, hy1, inv_one]
      have hset : Finset.univ.filter (fun z : F =>
          z ^ (q + 1) = 1 ∧ z ^ 2 + 1 * z + ((1 : F) ^ (q - 1))⁻¹ = 0) = {y, y + 1} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨_, hz⟩
          have hys : y ^ 2 + y + 1 = 0 := by simpa using hyq
          have hzs : z ^ 2 + z + 1 = 0 := by simpa using hz
          have hfac : (z - y) * (z + y + 1) = 0 := by
            calc (z - y) * (z + y + 1) = (z ^ 2 + z + 1) - (y ^ 2 + y + 1) := by ring
              _ = 0 := by rw [hzs, hys, sub_self]
          rcases mul_eq_zero.mp hfac with h1 | h2
          · left; exact sub_eq_zero.mp h1
          · right
            have h3 : z = -(y + 1) := eq_neg_of_add_eq_zero_left (by linear_combination h2)
            rw [h3, hneg]
        · rintro (rfl | rfl)
          · exact ⟨hy1, hyq⟩
          · refine ⟨hy1_U, ?_⟩
            have hys : y ^ 2 + y + 1 = 0 := by simpa using hyq
            simp only [one_pow, inv_one, one_mul]
            calc (y + 1) ^ 2 + (y + 1) + 1 = (y ^ 2 + y + 1) + (y + y) + (1 + 1) := by ring
              _ = 0 := by rw [hys, hchar2 y, hchar2 1, add_zero, add_zero]
      exact hcard_ne2 (by rw [hset, Finset.card_pair hy_ne])
    · rintro (rfl | rfl)
      · exact h0sol
      · exact h1sol
  · intro hodd w hw
    have hw3 : w ^ 3 = 1 := hw.pow_eq_one
    have hwne1 : w ≠ 1 := hw.ne_one (by norm_num)
    have hw0 : w ≠ 0 := hw.ne_zero (by norm_num)
    have hw2_eq : w ^ 2 + w + 1 = 0 := by
      have hfac : (w - 1) * (w ^ 2 + w + 1) = 0 := by
        calc (w - 1) * (w ^ 2 + w + 1) = w ^ 3 - 1 := by ring
          _ = 0 := by rw [hw3, sub_self]
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hwne1)
    have h3dvd : 3 ∣ q + 1 := by
      rcases hodd with ⟨r, hr⟩
      have hmod : ∀ n : ℕ, 2 ^ (2 * n + 1) % 3 = 2 := by
        intro n
        induction n with
        | zero => norm_num
        | succ t ih =>
          have : 2 ^ (2 * (t + 1) + 1) = 4 * 2 ^ (2 * t + 1) := by ring
          rw [this, Nat.mul_mod, ih]
      have hmr := hmod r
      rw [hq_def, hr]
      exact Nat.dvd_iff_mod_eq_zero.mpr (by rw [Nat.add_mod, hmr])
    have h3_ndvd_k : ¬ 3 ∣ k := by
      intro h3k
      have h3g : 3 ∣ Nat.gcd k (q + 1) := Nat.dvd_gcd h3k h3dvd
      rw [hcop.gcd_eq_one] at h3g
      omega
    have hwk_add : w ^ (2 * k) + w ^ k = 1 := by
      have hmod3 : k % 3 = 1 ∨ k % 3 = 2 := by omega
      have hpow_mod : ∀ n : ℕ, w ^ n = w ^ (n % 3) := by
        intro n
        conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, hw3, one_pow, one_mul]
      rcases hmod3 with hk1 | hk2
      · have h1 : w ^ k = w := by rw [hpow_mod k, hk1, pow_one]
        have h2 : w ^ (2 * k) = w ^ 2 := by
          rw [hpow_mod (2 * k), show (2 * k) % 3 = 2 by omega]
        rw [h1, h2]
        have : (w ^ 2 + w) + 1 = 0 := hw2_eq
        rw [eq_neg_of_add_eq_zero_left this, hneg]
      · have h1 : w ^ k = w ^ 2 := by rw [hpow_mod k, hk2]
        have h2 : w ^ (2 * k) = w := by
          rw [hpow_mod (2 * k), show (2 * k) % 3 = 1 by omega, pow_one]
        rw [h1, h2]
        have : (w + w ^ 2) + 1 = 0 := by linear_combination hw2_eq
        rw [eq_neg_of_add_eq_zero_left this, hneg]
    have hw_q1 : w ^ (q - 1) = w := by
      have h3q : (q - 1) % 3 = 1 := by omega
      conv_lhs => rw [← Nat.div_add_mod (q - 1) 3, pow_add, pow_mul, hw3, one_pow, one_mul, h3q, pow_one]
    have hw_plus1 : w + 1 = w ^ 2 := by
      have : (w + 1) + w ^ 2 = 0 := by linear_combination hw2_eq
      rw [eq_neg_of_add_eq_zero_left this, hneg]
    have hw2_plus1 : w ^ 2 + 1 = w := by
      have : (w ^ 2 + 1) + w = 0 := by linear_combination hw2_eq
      rw [eq_neg_of_add_eq_zero_left this, hneg]
    have hFw_val : w ^ (k * (q - 1)) = w ^ k := by rw [mul_comm, pow_mul, hw_q1]
    have hFw2_val : (w ^ 2) ^ (k * (q - 1)) = w ^ (2 * k) := by
      rw [← pow_mul, show 2 * (k * (q - 1)) = (q - 1) * (2 * k) by ring, pow_mul, hw_q1]
    have hw_sol : (w + 1) ^ (k * (q - 1)) - w ^ (k * (q - 1)) = 1 := by
      rw [sub_eq_add_neg, hneg, hw_plus1, hFw2_val, hFw_val]
      exact hwk_add
    have hw2_sol : (w ^ 2 + 1) ^ (k * (q - 1)) - (w ^ 2) ^ (k * (q - 1)) = 1 := by
      rw [sub_eq_add_neg, hneg, hw2_plus1, hFw_val, hFw2_val, add_comm]
      exact hwk_add
    have hS1_eq : Finset.univ.filter (fun x : F => (x + 1) ^ (k * (q - 1)) - x ^ (k * (q - 1)) = 1) =
        {0, 1, w, w ^ 2} := by
      let S1 := Finset.univ.filter (fun x : F => (x + 1) ^ (k * (q - 1)) - x ^ (k * (q - 1)) = 1)
      have hsup : ({0, 1, w, w ^ 2} : Finset F) ⊆ S1 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hx with rfl | rfl | rfl | rfl
        · exact h0sol
        · exact h1sol
        · exact hw_sol
        · exact hw2_sol
      have hcard4 : ({0, 1, w, w ^ 2} : Finset F).card = 4 := by
        have hw2_ne0 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw0
        have hw2_ne1 : w ^ 2 ≠ 1 := by
          intro h1
          have : w = 1 := by
            calc w = w ^ 3 / w ^ 2 := by field_simp [hw2_ne0]
              _ = 1 := by rw [hw3, h1, div_one]
          exact hwne1 this
        have hw_ne_w2 : w ≠ w ^ 2 := by
          intro h1
          have : w * (w - 1) = 0 := by linear_combination -h1
          exact hwne1 (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hw0))
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hw_ne_w2]
        · simp [hwne1.symm, hw2_ne1.symm]
        · simp [zero_ne_one, hw0.symm, hw2_ne0.symm]
      have hS1_le : S1.card ≤ 4 := by
        let S1' := S1.filter (fun x => x ≠ 0 ∧ x ≠ 1)
        have hsub_u : S1 ⊆ {0, 1} ∪ S1' := by
          intro x hx
          by_cases h0 : x = 0
          · subst h0; simp
          · by_cases h1 : x = 1
            · subst h1; simp
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h0, h1⟩)
        have hS1'_le : S1'.card ≤ 2 := by
          let Q1 := Finset.univ.filter (fun y : F => y ^ (q + 1) = 1 ∧ y ^ 2 + 1 * y + ((1 : F) ^ (q - 1))⁻¹ = 0)
          have h1 : S1'.card ≤ Q1.card := by
            refine Finset.card_le_card_of_injOn (fun x => x ^ (k * (q - 1))) ?_ ?_
            · intro x hx
              have hdx := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
              have ⟨hx0, hx1⟩ := (Finset.mem_filter.mp hx).2
              have hmap := deltaF_p2_b_ne_zero_map hm hk hcop hcard one_ne_zero x hx0 hx1 hdx
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap.1, hmap.2.1⟩
            · intro x1 hx1 x2 hx2 hy_eq
              have hdx1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).2
              have ⟨h10, h11⟩ := (Finset.mem_filter.mp hx1).2
              have hdx2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).2
              have ⟨h20, h21⟩ := (Finset.mem_filter.mp hx2).2
              have hm1 := deltaF_p2_b_ne_zero_map hm hk hcop hcard one_ne_zero x1 h10 h11 hdx1
              have hm2 := deltaF_p2_b_ne_zero_map hm hk hcop hcard one_ne_zero x2 h20 h21 hdx2
              obtain ⟨z, hzU, hzk⟩ := u_pow_k_surj (by omega) hcop hm1.1
              dsimp only at hy_eq
              have heq1 := (hm1.2.2 1 z (one_pow _) (by simp) hzU hzk).2
              have heq2 := (hm2.2.2 1 z (one_pow _) (by simp) hzU (by rw [hzk, hy_eq])).2
              rw [heq1, heq2]
          have hQ1_le : Q1.card ≤ 2 := by
            have hsubQ : Q1 ⊆ {w, w ^ 2} := by
              intro y hy
              have hys : y ^ 2 + y + 1 = 0 := by simpa using (Finset.mem_filter.mp hy).2.2
              have hfac : (y - w) * (y - w ^ 2) = 0 := by
                have h2 : (y - w) * (y - w ^ 2) = (y ^ 2 + y + 1) - (w ^ 2 + w + 1) * y + (w ^ 3 - 1) := by ring
                rw [h2, hys, hw2_eq, hw3]; ring
              rcases mul_eq_zero.mp hfac with h1 | h2
              · simp [sub_eq_zero.mp h1]
              · simp [sub_eq_zero.mp h2]
            exact (Finset.card_le_card hsubQ).trans (Finset.card_le_two)
          exact h1.trans hQ1_le
        calc S1.card ≤ ({0, 1} ∪ S1').card := Finset.card_le_card hsub_u
          _ ≤ ({0, 1} : Finset F).card + S1'.card := Finset.card_union_le _ _
          _ ≤ 2 + 2 := by have := Finset.card_le_two (a := (0 : F)) (b := 1); omega
      exact (Finset.eq_of_subset_of_card_le hsup (by omega)).symm
    have hdelta_prim : ∀ u : F, IsPrimitiveRoot u 3 → deltaF k q u = 0 := by
      intro u hu
      have hu3 : u ^ 3 = 1 := hu.pow_eq_one
      have hune1 : u ≠ 1 := hu.ne_one (by norm_num)
      have hu0 : u ≠ 0 := hu.ne_zero (by norm_num)
      have hu2_eq : u ^ 2 + u + 1 = 0 := by
        have hfac : (u - 1) * (u ^ 2 + u + 1) = 0 := by
          calc (u - 1) * (u ^ 2 + u + 1) = u ^ 3 - 1 := by ring
            _ = 0 := by rw [hu3, sub_self]
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hune1)
      have hu_q1 : u ^ (q - 1) = u := by
        have h3q : (q - 1) % 3 = 1 := by omega
        conv_lhs => rw [← Nat.div_add_mod (q - 1) 3, pow_add, pow_mul, hu3, one_pow, one_mul, h3q, pow_one]
      have hu_inv : (u ^ (q - 1))⁻¹ = u ^ 2 := by
        rw [hu_q1]
        apply inv_eq_of_mul_eq_one_right
        calc u * u ^ 2 = u ^ 3 := by ring
          _ = 1 := hu3
      have hcases := deltaF_p2_b_ne_01_cases hm hk hcop hcard hu0 hune1
      rcases hcases with h0 | h2
      · exact h0
      · exfalso
        obtain ⟨b', hb'U, hb'k⟩ := u_pow_k_surj (by omega) hcop (unit_pow_q_add_one (by omega) hcard hu0)
        let Su := Finset.univ.filter (fun x : F => (x + 1) ^ (k * (q - 1)) - x ^ (k * (q - 1)) = u)
        have hSu2 : Su.card = 2 := h2
        have hsubQ : Su.image (fun x => x ^ (k * (q - 1))) ⊆ ({u ^ 2} : Finset F) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          have hdx := (Finset.mem_filter.mp hx).2
          have hx0 : x ≠ 0 := by
            intro h0; rw [h0, zero_add, one_pow, zero_pow hd_pos.ne', sub_zero] at hdx; exact hune1 hdx.symm
          have hx1 : x ≠ 1 := by
            intro h1; rw [h1, hchar2 1, zero_pow hd_pos.ne', one_pow, zero_sub, hneg] at hdx; exact hune1 hdx.symm
          have hmap := deltaF_p2_b_ne_zero_map hm hk hcop hcard hu0 x hx0 hx1 hdx
          have hquad := hmap.2.1
          rw [hu_inv] at hquad
          have hfac : (x ^ (k * (q - 1)) - 1) * (x ^ (k * (q - 1)) - u ^ 2) = 0 := by
            have h1 : (x ^ (k * (q - 1)) - 1) * (x ^ (k * (q - 1)) - u ^ 2) =
                ((x ^ (k * (q - 1))) ^ 2 + u * x ^ (k * (q - 1)) + u ^ 2) -
                (u ^ 2 + u + 1) * x ^ (k * (q - 1)) := by ring
            rw [h1, hquad, hu2_eq]; ring
          rcases mul_eq_zero.mp hfac with h1 | h2'
          · exfalso
            have hy1 : x ^ (k * (q - 1)) = 1 := sub_eq_zero.mp h1
            have hx_eq := (hmap.2.2 b' 1 hb'U hb'k (one_pow _) (by rw [one_pow, hy1]))
            have hden := hx_eq.1
            have hxeq := hx_eq.2
            simp only [mul_one, one_pow] at hden hxeq
            rw [div_self hden] at hxeq
            exact hx1 hxeq
          · exact Finset.mem_singleton.mpr (sub_eq_zero.mp h2')
        have hinj : Set.InjOn (fun x : F => x ^ (k * (q - 1))) ↑Su := by
          intro x1 hx1 x2 hx2 hy_eq
          have hdx1 := (Finset.mem_filter.mp hx1).2
          have hdx2 := (Finset.mem_filter.mp hx2).2
          have hne01 : ∀ x : F, (x + 1) ^ (k * (q - 1)) - x ^ (k * (q - 1)) = u → x ≠ 0 ∧ x ≠ 1 := by
            intro x hdx
            refine ⟨?_, ?_⟩
            · intro h0; rw [h0, zero_add, one_pow, zero_pow hd_pos.ne', sub_zero] at hdx; exact hune1 hdx.symm
            · intro h1; rw [h1, hchar2 1, zero_pow hd_pos.ne', one_pow, zero_sub, hneg] at hdx; exact hune1 hdx.symm
          have ⟨h10, h11⟩ := hne01 x1 hdx1
          have ⟨h20, h21⟩ := hne01 x2 hdx2
          have hm1 := deltaF_p2_b_ne_zero_map hm hk hcop hcard hu0 x1 h10 h11 hdx1
          have hm2 := deltaF_p2_b_ne_zero_map hm hk hcop hcard hu0 x2 h20 h21 hdx2
          obtain ⟨z, hzU, hzk⟩ := u_pow_k_surj (by omega) hcop hm1.1
          dsimp only at hy_eq
          have heq1 := (hm1.2.2 b' z hb'U hb'k hzU hzk).2
          have heq2 := (hm2.2.2 b' z hb'U hb'k hzU (by rw [hzk, hy_eq])).2
          rw [heq1, heq2]
        have hle1 : Su.card ≤ 1 := by
          calc Su.card = (Su.image (fun x => x ^ (k * (q - 1)))).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ ({u ^ 2} : Finset F).card := Finset.card_le_card hsubQ
            _ = 1 := Finset.card_singleton _
        omega
    have hw2_prim : IsPrimitiveRoot (w ^ 2) 3 := by
      have hcop2 : Nat.Coprime 2 3 := by decide
      exact hw.pow_of_coprime 2 hcop2
    exact ⟨hS1_eq, hdelta_prim w hw, hdelta_prim (w ^ 2) hw2_prim⟩

theorem prove_claim_6 : claim_6 := by
  intro m k hm hk hcop F _ _ _ hcard
  set q := 2 ^ m with hq_def
  have hq2 : 2 ≤ q := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have hcard2 : Fintype.card F = 2 ^ (2 * m) := by rw [hcard, hq_def, ← pow_mul, mul_comm]
  haveI : CharP F 2 := charP_of_card_eq_pow Nat.prime_two (by omega) hcard2
  have hchar2 : ∀ a : F, a + a = 0 := by
    intro a; have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    calc a + a = (2 : F) * a := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hneg : ∀ a : F, -a = a := by
    intro a; exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; linear_combination -(hchar2 a))
  let D1 : F → F := fun x => (x + 1) ^ (k * (q - 1)) - x ^ (k * (q - 1))
  let Fpow : F → F := fun x => x ^ (k * (q - 1))
  have hD1_add1 : ∀ x : F, D1 (x + 1) = D1 x := by
    intro x
    dsimp only [D1]
    have hadd1 : (x + 1) + 1 = x := by rw [add_assoc, hchar2 1, add_zero]
    rw [hadd1, sub_eq_add_neg, hneg, sub_eq_add_neg, hneg, add_comm]
  have hzero := deltaF_p2_zero hm hk hcop hcard
  have hone := deltaF_p2_one_and_w hm hk hcop hcard
  have hsum_delta : ∑ c : F, deltaF k q c = 2 ^ (2 * m) := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := D1) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, hcard2] at hfib
    exact hfib.symm
  have hboom_eq : ∀ (b : F) (xy : F × F),
      (Fpow xy.1 - Fpow xy.2 = b ∧ Fpow (xy.1 + 1) - Fpow (xy.2 + 1) = b) ↔
      (D1 xy.1 = D1 xy.2 ∧ Fpow xy.1 - Fpow xy.2 = b) := by
    intro b ⟨x, y⟩
    dsimp only [D1, Fpow]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨?_, h1⟩
      linear_combination h2 - h1
    · intro ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      linear_combination h1 + h2
  have hD1_zero_Fpow : ∀ x : F, D1 x = 0 → Fpow x = 1 := by
    intro x hx
    have ⟨hx0, _, hxq⟩ := (hzero.1 x).mp hx
    have hq1 : x ^ (q - 1) = 1 := by
      have h1 : x ^ (q - 1) * x = 1 * x := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), hxq, one_mul]
      exact mul_right_cancel₀ hx0 h1
    dsimp only [Fpow]
    rw [mul_comm, pow_mul, hq1, one_pow]
  let Ω2 : Finset F := Finset.univ.filter (fun c : F => c ≠ 0 ∧ deltaF k q c = 2)
  have hΩ2_fiber : ∀ c ∈ Ω2, ∃ x0 : F,
      Finset.univ.filter (fun x : F => D1 x = c) = {x0, x0 + 1} ∧
      x0 ≠ x0 + 1 ∧ Fpow x0 - Fpow (x0 + 1) = c ∧ Fpow (x0 + 1) - Fpow x0 = c := by
    intro c hc
    have hcard_c : (Finset.univ.filter (fun x : F => D1 x = c)).card = 2 := (Finset.mem_filter.mp hc).2.2
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun x : F => D1 x = c)).card)
    have hx0_eq : D1 x0 = c := (Finset.mem_filter.mp hx0).2
    have hne : x0 ≠ x0 + 1 := by intro h; have := congrArg (fun z => z - x0) h; simp at this
    have hsub : ({x0, x0 + 1} : Finset F) ⊆ Finset.univ.filter (fun x : F => D1 x = c) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hx with rfl | rfl
      · exact hx0_eq
      · rw [hD1_add1, hx0_eq]
    have hset : Finset.univ.filter (fun x : F => D1 x = c) = {x0, x0 + 1} :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_c, Finset.card_pair hne])).symm
    refine ⟨x0, hset, hne, ?_, hx0_eq⟩
    rw [sub_eq_add_neg, hneg, add_comm, ← hneg (Fpow x0), ← sub_eq_add_neg]
    exact hx0_eq
  constructor
  · intro heven
    have hδ1 : deltaF k q (1 : F) = 2 := by
      unfold deltaF
      rw [hone.1 heven, Finset.card_pair zero_ne_one]
    have hΩ2_card : Ω2.card = 2 ^ (2 * m - 1) - 2 ^ (m - 1) + 1 := by
      have hsplit : ∑ c : F, deltaF k q c = deltaF k q (0 : F) + ∑ c ∈ Ω2, deltaF k q c := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
        congr 1
        refine (Finset.sum_subset (fun c hc => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hc).2.1, Finset.mem_univ _⟩) ?_).symm
        intro c hc hcnot
        have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
        by_cases hc1 : c = 1
        · subst hc1
          exfalso
          exact hcnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_ne_zero, hδ1⟩)
        · rcases deltaF_p2_b_ne_01_cases hm hk hcop hcard hc0 hc1 with h0 | h2
          · exact h0
          · exfalso; exact hcnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0, h2⟩)
      have hsum_Ω2 : ∑ c ∈ Ω2, deltaF k q c = 2 * Ω2.card := by
        calc ∑ c ∈ Ω2, deltaF k q c = ∑ _c ∈ Ω2, 2 := Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2.2)
          _ = 2 * Ω2.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hsplit, hzero.2, hsum_Ω2] at hsum_delta
      have hp1 : 2 ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
        conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ, mul_comm]
      have hp2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
      have hge : 2 ^ (m - 1) ≤ 2 ^ (2 * m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hbeta : ∀ b : F, b ≠ 0 → betaF k q b = if b ∈ Ω2 then 2 else 0 := by
      intro b hb
      split_ifs with hbΩ
      · obtain ⟨x0, hfib, hne, hdiff1, hdiff2⟩ := hΩ2_fiber b hbΩ
        have hset : Finset.univ.filter (fun xy : F × F =>
            Fpow xy.1 - Fpow xy.2 = b ∧ Fpow (xy.1 + 1) - Fpow (xy.2 + 1) = b) =
            {(x0, x0 + 1), (x0 + 1, x0)} := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, hboom_eq]
          constructor
          · intro ⟨hD, hF⟩
            have hxy_ne : x ≠ y := by intro heq; subst heq; rw [sub_self] at hF; exact hb hF.symm
            set c := D1 x with hc_def
            have hc0 : c ≠ 0 := by
              intro h0
              have hxF := hD1_zero_Fpow x (hc_def ▸ h0)
              have hyF := hD1_zero_Fpow y (hD.symm.trans (hc_def ▸ h0))
              rw [hxF, hyF, sub_self] at hF
              exact hb hF.symm
            have hcΩ : c ∈ Ω2 := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0, ?_⟩
              by_cases hc1 : c = 1
              · rw [hc1, hδ1]
              · rcases deltaF_p2_b_ne_01_cases hm hk hcop hcard hc0 hc1 with h0 | h2
                · exfalso
                  have hpos : 0 < deltaF k (2 ^ m) c := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_def.symm⟩⟩
                  omega
                · exact h2
            obtain ⟨z0, hzfib, _, hz1, hz2⟩ := hΩ2_fiber c hcΩ
            have hx_in : x ∈ ({z0, z0 + 1} : Finset F) := hzfib ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_def.symm⟩
            have hy_in : y ∈ ({z0, z0 + 1} : Finset F) := hzfib ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD.symm⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in hy_in
            have hcb : c = b := by
              rcases hx_in with rfl | rfl <;> rcases hy_in with rfl | rfl
              · exact absurd rfl hxy_ne
              · rw [← hz1, hF]
              · rw [← hz2, hF]
              · exact absurd rfl hxy_ne
            subst hcb
            have hx_in' : x ∈ ({x0, x0 + 1} : Finset F) := hfib ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_def.symm⟩
            have hy_in' : y ∈ ({x0, x0 + 1} : Finset F) := hfib ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD.symm⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in' hy_in'
            rcases hx_in' with rfl | rfl <;> rcases hy_in' with rfl | rfl
            · exact absurd rfl hxy_ne
            · left; rfl
            · right; rfl
            · exact absurd rfl hxy_ne
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨(hD1_add1 x0).symm, hdiff1⟩
            · exact ⟨hD1_add1 x0, hdiff2⟩
        unfold betaF
        change (Finset.univ.filter (fun xy : F × F =>
          Fpow xy.1 - Fpow xy.2 = b ∧ Fpow (xy.1 + 1) - Fpow (xy.2 + 1) = b)).card = 2
        rw [hset, Finset.card_pair]
        intro heq
        exact hne (congrArg Prod.fst heq)
      · have hemp : Finset.univ.filter (fun xy : F × F =>
            Fpow xy.1 - Fpow xy.2 = b ∧ Fpow (xy.1 + 1) - Fpow (xy.2 + 1) = b) = ∅ := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, hboom_eq]
          intro ⟨hD, hF⟩
          have hxy_ne : x ≠ y := by intro heq; subst heq; rw [sub_self] at hF; exact hb hF.symm
          set c := D1 x with hc_def
          have hc0 : c ≠ 0 := by
            intro h0
            have hxF := hD1_zero_Fpow x (hc_def ▸ h0)
            have hyF := hD1_zero_Fpow y (hD.symm.trans (hc_def ▸ h0))
            rw [hxF, hyF, sub_self] at hF
            exact hb hF.symm
          have hcΩ : c ∈ Ω2 := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0, ?_⟩
            by_cases hc1 : c = 1
            · rw [hc1, hδ1]
            · rcases deltaF_p2_b_ne_01_cases hm hk hcop hcard hc0 hc1 with h0 | h2
              · exfalso
                have hpos : 0 < deltaF k (2 ^ m) c := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_def.symm⟩⟩
                omega
              · exact h2
          obtain ⟨z0, hzfib, _, hz1, hz2⟩ := hΩ2_fiber c hcΩ
          have hx_in : x ∈ ({z0, z0 + 1} : Finset F) := hzfib ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_def.symm⟩
          have hy_in : y ∈ ({z0, z0 + 1} : Finset F) := hzfib ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD.symm⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in hy_in
          have hcb : c = b := by
            rcases hx_in with rfl | rfl <;> rcases hy_in with rfl | rfl
            · exact absurd rfl hxy_ne
            · rw [← hz1, hF]
            · rw [← hz2, hF]
            · exact absurd rfl hxy_ne
          exact hbΩ (hcb ▸ hcΩ)
        unfold betaF
        change (Finset.univ.filter (fun xy : F × F =>
          Fpow xy.1 - Fpow xy.2 = b ∧ Fpow (xy.1 + 1) - Fpow (xy.2 + 1) = b)).card = 0
        rw [hemp, Finset.card_empty]
    have hnu2 : nuF k q F 2 = Ω2.card := by
      unfold nuF
      congr 1
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hb0, hb2⟩
        rw [hbeta b hb0] at hb2
        by_contra hnot
        simp [hnot] at hb2
      · intro hbΩ
        have hb0 : b ≠ 0 := (Finset.mem_filter.mp hbΩ).2.1
        exact ⟨hb0, by rw [hbeta b hb0, if_pos hbΩ]⟩
    have hnu0 : nuF k q F 0 = (Finset.univ.erase (0 : F)).card - Ω2.card := by
      unfold nuF
      have hset : Finset.univ.filter (fun b : F => b ≠ 0 ∧ betaF k q b = 0) =
          (Finset.univ.erase (0 : F)) \ Ω2 := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · intro ⟨hb0, hb0'⟩
          refine ⟨⟨hb0, trivial⟩, ?_⟩
          intro hbΩ
          rw [hbeta b hb0, if_pos hbΩ] at hb0'
          omega
        · intro ⟨⟨hb0, _⟩, hbnot⟩
          exact ⟨hb0, by rw [hbeta b hb0, if_neg hbnot]⟩
      rw [hset, Finset.card_sdiff_of_subset (fun b hb => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hb).2.1, Finset.mem_univ _⟩)]
    have herase : (Finset.univ.erase (0 : F)).card = 2 ^ (2 * m) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard2]
    have hp1 : 2 ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
      conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ, mul_comm]
    have hp2 : 2 ^ (m - 1) ≤ 2 ^ (2 * m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hm2 : 2 ≤ m := by rcases heven with ⟨r, hr⟩; omega
    have hge2 : 2 ≤ 2 ^ (2 * m - 1) + 2 ^ (m - 1) := by
      have h1 : 2 ≤ 2 ^ (2 * m - 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (2 * m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact le_trans h1 (Nat.le_add_right _ _)
    refine ⟨?_, ?_, ?_⟩
    · rw [hnu0, herase, hΩ2_card]; omega
    · rw [hnu2, hΩ2_card]
    · intro i hi0 hi2
      unfold nuF
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _ ⟨hb0, hbi⟩
      rw [hbeta b hb0] at hbi
      split_ifs at hbi <;> omega
  · intro hodd
    have h3dvd_q2 : 3 ∣ Fintype.card F - 1 := by
      rw [hcard2]
      have h4 : 2 ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
      rw [h4]
      have hmod : 4 ^ m % 3 = 1 := by rw [Nat.pow_mod]; norm_num
      have hge1 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
      omega
    obtain ⟨w, hw⟩ := exists_primitiveRoot_of_dvd (F := F) (d := 3) (by norm_num) h3dvd_q2
    have hw3 : w ^ 3 = 1 := hw.pow_eq_one
    have hwne1 : w ≠ 1 := hw.ne_one (by norm_num)
    have hw0 : w ≠ 0 := hw.ne_zero (by norm_num)
    have hw2_ne0 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw0
    have hw2_ne1 : w ^ 2 ≠ 1 := by
      intro h1
      have : w = 1 := by
            calc w = w ^ 3 / w ^ 2 := by field_simp [hw2_ne0]
              _ = 1 := by rw [hw3, h1, div_one]
      exact hwne1 this
    have hw_ne_w2 : w ≠ w ^ 2 := by
      intro h1
      have : w * (w - 1) = 0 := by linear_combination -h1
      exact hwne1 (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hw0))
    have hw2_eq : w ^ 2 + w + 1 = 0 := by
      have hfac : (w - 1) * (w ^ 2 + w + 1) = 0 := by
        calc (w - 1) * (w ^ 2 + w + 1) = w ^ 3 - 1 := by ring
          _ = 0 := by rw [hw3, sub_self]
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hwne1)
    have hone_w := hone.2 hodd w hw
    have hS1_eq : Finset.univ.filter (fun x : F => D1 x = 1) = {0, 1, w, w ^ 2} := hone_w.1
    have hδ1 : deltaF k q (1 : F) = 4 := by
      unfold deltaF
      change (Finset.univ.filter (fun x : F => D1 x = 1)).card = 4
      rw [hS1_eq]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hw_ne_w2]
      · simp [hwne1.symm, hw2_ne1.symm]
      · simp [zero_ne_one, hw0.symm, hw2_ne0.symm]
    have hΩ2_card : Ω2.card = 2 ^ (2 * m - 1) - 2 ^ (m - 1) - 1 := by
      have hsplit : ∑ c : F, deltaF k q c = deltaF k q (0 : F) + deltaF k q (1 : F) + ∑ c ∈ Ω2, deltaF k q c := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
        have h1mem : (1 : F) ∈ Finset.univ.erase (0 : F) := Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ h1mem, ← add_assoc]
        congr 1
        have hsubΩ : Ω2 ⊆ (Finset.univ.erase (0 : F)).erase 1 := by
          intro c hc
          have ⟨hc0, hc2⟩ := (Finset.mem_filter.mp hc).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨hc0, Finset.mem_univ _⟩⟩
          intro h1; subst h1; omega
        refine (Finset.sum_subset hsubΩ ?_).symm
        intro c hc hcnot
        have hc1 : c ≠ 1 := (Finset.mem_erase.mp hc).1
        have hc0 : c ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        rcases deltaF_p2_b_ne_01_cases hm hk hcop hcard hc0 hc1 with h0 | h2
        · exact h0
        · exfalso; exact hcnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0, h2⟩)
      have hsum_Ω2 : ∑ c ∈ Ω2, deltaF k q c = 2 * Ω2.card := by
        calc ∑ c ∈ Ω2, deltaF k q c = ∑ _c ∈ Ω2, 2 := Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2.2)
          _ = 2 * Ω2.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hsplit, hzero.2, hδ1, hsum_Ω2] at hsum_delta
      have hp1 : 2 ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
        conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ, mul_comm]
      have hp2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
      have hge : 2 ^ (m - 1) + 1 ≤ 2 ^ (2 * m - 1) := by
        have hle : 2 ^ (m - 1) ≤ 2 ^ (2 * m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 * 2 ^ (m - 1) ≤ 2 ^ (2 * m - 1) := by
          rw [← pow_succ']
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have hpos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ 2 (by norm_num)
        omega
      omega
    have hFpow_S1 : Fpow 0 = 0 ∧ Fpow 1 = 1 ∧
        ((Fpow w = w ∧ Fpow (w ^ 2) = w ^ 2) ∨ (Fpow w = w ^ 2 ∧ Fpow (w ^ 2) = w)) := by
      have hd_pos : 0 < k * (q - 1) := Nat.mul_pos hk (by omega)
      have h3dvd : 3 ∣ q + 1 := by
        rcases hodd with ⟨r, hr⟩
        have hmod : ∀ n : ℕ, 2 ^ (2 * n + 1) % 3 = 2 := by
          intro n
          induction n with
          | zero => norm_num
          | succ t ih =>
            have : 2 ^ (2 * (t + 1) + 1) = 4 * 2 ^ (2 * t + 1) := by ring
            rw [this, Nat.mul_mod, ih]
        have hmr := hmod r
        rw [hq_def, hr]
        exact Nat.dvd_iff_mod_eq_zero.mpr (by rw [Nat.add_mod, hmr])
      have h3_ndvd_k : ¬ 3 ∣ k := by
        intro h3k; have h3g := Nat.dvd_gcd h3k h3dvd; rw [hcop.gcd_eq_one] at h3g; omega
      have hw_q1 : w ^ (q - 1) = w := by
        have h3q : (q - 1) % 3 = 1 := by omega
        conv_lhs => rw [← Nat.div_add_mod (q - 1) 3, pow_add, pow_mul, hw3, one_pow, one_mul, h3q, pow_one]
      have hpow_mod : ∀ n : ℕ, w ^ n = w ^ (n % 3) := by
        intro n
        conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, hw3, one_pow, one_mul]
      refine ⟨zero_pow hd_pos.ne', one_pow _, ?_⟩
      have hFw : Fpow w = w ^ k := by dsimp only [Fpow]; rw [mul_comm, pow_mul, hw_q1]
      have hFw2 : Fpow (w ^ 2) = w ^ (2 * k) := by
        dsimp only [Fpow]; rw [← pow_mul, show 2 * (k * (q - 1)) = (q - 1) * (2 * k) by ring, pow_mul, hw_q1]
      have hmod3 : k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hmod3 with hk1 | hk2
      · left; rw [hFw, hFw2, hpow_mod k, hk1, pow_one, hpow_mod (2 * k), show (2 * k) % 3 = 2 by omega]; exact ⟨rfl, rfl⟩
      · right; rw [hFw, hFw2, hpow_mod k, hk2, hpow_mod (2 * k), show (2 * k) % 3 = 1 by omega, pow_one]; exact ⟨rfl, rfl⟩
    have hB4_disj : ∀ b ∈ ({1, w, w ^ 2} : Finset F), b ∉ Ω2 := by
      intro b hb hbΩ
      have hb2 : deltaF k q b = 2 := (Finset.mem_filter.mp hbΩ).2.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · omega
      · have := hone_w.2.1; rw [hq_def] at hb2; omega
      · have := hone_w.2.2; rw [hq_def] at hb2; omega
    have hbeta : ∀ b : F, b ≠ 0 → betaF k q b =
        if b ∈ ({1, w, w ^ 2} : Finset F) then 4 else if b ∈ Ω2 then 2 else 0 := by
      intro b hb
      have hclassify : ∀ xy : F × F,
          (Fpow xy.1 - Fpow xy.2 = b ∧ Fpow (xy.1 + 1) - Fpow (xy.2 + 1) = b) ↔
          ((xy.1 ∈ ({0, 1, w, w ^ 2} : Finset F) ∧ xy.2 ∈ ({0, 1, w, w ^ 2} : Finset F) ∧
              Fpow xy.1 - Fpow xy.2 = b) ∨
           (b ∈ Ω2 ∧ D1 xy.1 = b ∧ D1 xy.2 = b ∧ Fpow xy.1 - Fpow xy.2 = b)) := by
        intro ⟨x, y⟩
        rw [hboom_eq]
        constructor
        · intro ⟨hD, hF⟩
          have hxy_ne : x ≠ y := by intro heq; subst heq; rw [sub_self] at hF; exact hb hF.symm
          set c := D1 x with hc_def
          have hc0 : c ≠ 0 := by
            intro h0
            have hxF := hD1_zero_Fpow x (hc_def ▸ h0)
            have hyF := hD1_zero_Fpow y (hD.symm.trans (hc_def ▸ h0))
            rw [hxF, hyF, sub_self] at hF; exact hb hF.symm
          by_cases hc1 : c = 1
          · left
            have hx_in : x ∈ ({0, 1, w, w ^ 2} : Finset F) := hS1_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_def.symm.trans hc1⟩
            have hy_in : y ∈ ({0, 1, w, w ^ 2} : Finset F) := hS1_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD.symm.trans (hc_def.symm.trans hc1)⟩
            exact ⟨hx_in, hy_in, hF⟩
          · right
            have hcΩ : c ∈ Ω2 := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0, ?_⟩
              rcases deltaF_p2_b_ne_01_cases hm hk hcop hcard hc0 hc1 with h0 | h2
              · exfalso
                have hpos : 0 < deltaF k (2 ^ m) c := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_def.symm⟩⟩
                omega
              · exact h2
            obtain ⟨z0, hzfib, _, hz1, hz2⟩ := hΩ2_fiber c hcΩ
            have hx_in : x ∈ ({z0, z0 + 1} : Finset F) := hzfib ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_def.symm⟩
            have hy_in : y ∈ ({z0, z0 + 1} : Finset F) := hzfib ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD.symm⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in hy_in
            have hcb : c = b := by
              rcases hx_in with rfl | rfl <;> rcases hy_in with rfl | rfl
              · exact absurd rfl hxy_ne
              · rw [← hz1, hF]
              · rw [← hz2, hF]
              · exact absurd rfl hxy_ne
            exact ⟨hcb ▸ hcΩ, hc_def.symm.trans hcb, hD.symm.trans (hc_def.symm.trans hcb), hF⟩
        · rintro (⟨hx_in, hy_in, hF⟩ | ⟨_, hxD, hyD, hF⟩)
          · rw [← hS1_eq] at hx_in hy_in
            have hxD : D1 x = 1 := (Finset.mem_filter.mp hx_in).2
            have hyD : D1 y = 1 := (Finset.mem_filter.mp hy_in).2
            exact ⟨hxD.trans hyD.symm, hF⟩
          · exact ⟨hxD.trans hyD.symm, hF⟩
      have hS1_pairs : ∀ u : F, u ∈ ({1, w, w ^ 2} : Finset F) →
          ((({0, 1, w, w ^ 2} : Finset F) ×ˢ ({0, 1, w, w ^ 2} : Finset F)).filter
            (fun xy => Fpow xy.1 - Fpow xy.2 = u)).card = 4 := by
        intro u hu
        have hFpow_inv : ∀ x ∈ ({0, 1, w, w ^ 2} : Finset F),
            Fpow x ∈ ({0, 1, w, w ^ 2} : Finset F) ∧ Fpow (Fpow x) = x := by
          have h1 := hFpow_S1.1; have h2 := hFpow_S1.2.1; have h3 := hFpow_S1.2.2
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases h3 with ⟨hw_e, hw2_e⟩ | ⟨hw_e, hw2_e⟩ <;>
            rcases hx with hx | hx | hx | hx <;> rw [hx] <;> simp [h1, h2, hw_e, hw2_e]
        have hFpow_bij : Set.BijOn Fpow ↑({0, 1, w, w ^ 2} : Finset F) ↑({0, 1, w, w ^ 2} : Finset F) := by
          refine ⟨fun x hx => (hFpow_inv x hx).1, ?_, ?_⟩
          · intro x1 hx1 x2 hx2 heq
            calc x1 = Fpow (Fpow x1) := (hFpow_inv x1 hx1).2.symm
              _ = Fpow (Fpow x2) := by rw [heq]
              _ = x2 := (hFpow_inv x2 hx2).2
          · intro y hy
            exact ⟨Fpow y, (hFpow_inv y hy).1, (hFpow_inv y hy).2⟩
        let S0 : Finset F := {0, 1, w, w ^ 2}
        have hS0_card : S0.card = 4 := by
          dsimp only [S0]
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hw_ne_w2]
          · simp [hwne1.symm, hw2_ne1.symm]
          · simp [zero_ne_one, hw0.symm, hw2_ne0.symm]
        have hS0_add : ∀ a ∈ S0, a + u ∈ S0 := by
          intro a ha
          simp only [S0, Finset.mem_insert, Finset.mem_singleton] at ha hu ⊢
          have hw1 : w + 1 = w ^ 2 := by
            have h0 : (w + 1) + w ^ 2 = 0 := by linear_combination hw2_eq
            rw [eq_neg_of_add_eq_zero_left h0, hneg]
          have hw21 : w ^ 2 + 1 = w := by
            have h0 : (w ^ 2 + 1) + w = 0 := by linear_combination hw2_eq
            rw [eq_neg_of_add_eq_zero_left h0, hneg]
          have hww2 : w + w ^ 2 = 1 := by
            have h0 : (w + w ^ 2) + 1 = 0 := by linear_combination hw2_eq
            rw [eq_neg_of_add_eq_zero_left h0, hneg]
          rcases ha with ha | ha | ha | ha <;> rcases hu with hu | hu | hu <;> rw [ha, hu]
          · simp
          · simp
          · simp
          · simp [hchar2 1]
          · simp [add_comm (1 : F) w, hw1]
          · simp [add_comm (1 : F) (w ^ 2), hw21]
          · simp [hw1]
          · simp [hchar2 w]
          · simp [hww2]
          · simp [hw21]
          · simp [add_comm (w ^ 2) w, hww2]
          · simp [hchar2 (w ^ 2)]
        have hbij_pairs : ((S0 ×ˢ S0).filter (fun xy => Fpow xy.1 - Fpow xy.2 = u)).card = S0.card := by
          refine Finset.card_bij (fun xy _ => Fpow xy.2) ?_ ?_ ?_
          · intro ⟨x, y⟩ hxy
            have hy : y ∈ S0 := (Finset.mem_product.mp (Finset.mem_filter.mp hxy).1).2
            exact hFpow_bij.mapsTo hy
          · intro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
            have h1p := Finset.mem_product.mp (Finset.mem_filter.mp h1).1
            have h2p := Finset.mem_product.mp (Finset.mem_filter.mp h2).1
            have h1d := (Finset.mem_filter.mp h1).2
            have h2d := (Finset.mem_filter.mp h2).2
            have hy_eq : y1 = y2 := hFpow_bij.injOn h1p.2 h2p.2 heq
            have hFx_eq : Fpow x1 = Fpow x2 := by linear_combination h1d - h2d + heq
            have hx_eq : x1 = x2 := hFpow_bij.injOn h1p.1 h2p.1 hFx_eq
            exact Prod.ext hx_eq hy_eq
          · intro a ha
            obtain ⟨y, hy, hFy⟩ := hFpow_bij.surjOn ha
            obtain ⟨x, hx, hFx⟩ := hFpow_bij.surjOn (hS0_add a ha)
            refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, ?_⟩, hFy⟩
            rw [hFx, hFy, add_sub_cancel_left]
        rw [hbij_pairs, hS0_card]
      have hS1_diff_in : ∀ x ∈ ({0, 1, w, w ^ 2} : Finset F), ∀ y ∈ ({0, 1, w, w ^ 2} : Finset F),
          Fpow x - Fpow y = b → b ∈ ({1, w, w ^ 2} : Finset F) := by
        intro x hx y hy hF
        have h1 := hFpow_S1.1; have h2 := hFpow_S1.2.1; have h3 := hFpow_S1.2.2
        have hw1 : w + 1 = w ^ 2 := by
          have h0 : (w + 1) + w ^ 2 = 0 := by linear_combination hw2_eq
          rw [eq_neg_of_add_eq_zero_left h0, hneg]
        have hw21 : w ^ 2 + 1 = w := by
          have h0 : (w ^ 2 + 1) + w = 0 := by linear_combination hw2_eq
          rw [eq_neg_of_add_eq_zero_left h0, hneg]
        have hww2 : w + w ^ 2 = 1 := by
          have h0 : (w + w ^ 2) + 1 = 0 := by linear_combination hw2_eq
          rw [eq_neg_of_add_eq_zero_left h0, hneg]
        have hmem_F : ∀ z ∈ ({0, 1, w, w ^ 2} : Finset F), Fpow z ∈ ({0, 1, w, w ^ 2} : Finset F) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases h3 with ⟨hw_e, hw2_e⟩ | ⟨hw_e, hw2_e⟩ <;> rcases hz with rfl | rfl | rfl | rfl <;> simp [h1, h2, hw_e, hw2_e]
        have hFx := hmem_F x hx
        have hFy := hmem_F y hy
        rw [sub_eq_add_neg, hneg] at hF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hFx hFy ⊢
        rcases hFx with hFx | hFx | hFx | hFx <;> rcases hFy with hFy | hFy | hFy | hFy <;>
          rw [hFx, hFy] at hF
        · rw [add_zero] at hF; exact absurd hF.symm hb
        · rw [zero_add] at hF; left; exact hF.symm
        · rw [zero_add] at hF; right; left; exact hF.symm
        · rw [zero_add] at hF; right; right; exact hF.symm
        · rw [add_zero] at hF; left; exact hF.symm
        · rw [hchar2 1] at hF; exact absurd hF.symm hb
        · rw [add_comm 1 w, hw1] at hF; right; right; exact hF.symm
        · rw [add_comm 1 (w ^ 2), hw21] at hF; right; left; exact hF.symm
        · rw [add_zero] at hF; right; left; exact hF.symm
        · rw [hw1] at hF; right; right; exact hF.symm
        · rw [hchar2 w] at hF; exact absurd hF.symm hb
        · rw [hww2] at hF; left; exact hF.symm
        · rw [add_zero] at hF; right; right; exact hF.symm
        · rw [hw21] at hF; right; left; exact hF.symm
        · rw [add_comm (w ^ 2) w, hww2] at hF; left; exact hF.symm
        · rw [hchar2 (w ^ 2)] at hF; exact absurd hF.symm hb
      unfold betaF
      change (Finset.univ.filter (fun xy : F × F =>
        Fpow xy.1 - Fpow xy.2 = b ∧ Fpow (xy.1 + 1) - Fpow (xy.2 + 1) = b)).card = _
      split_ifs with hb4 hbΩ
      · have hb_notΩ : b ∉ Ω2 := hB4_disj b hb4
        have hset : Finset.univ.filter (fun xy : F × F =>
            Fpow xy.1 - Fpow xy.2 = b ∧ Fpow (xy.1 + 1) - Fpow (xy.2 + 1) = b) =
            (({0, 1, w, w ^ 2} : Finset F) ×ˢ ({0, 1, w, w ^ 2} : Finset F)).filter
              (fun xy => Fpow xy.1 - Fpow xy.2 = b) := by
          ext ⟨x, y⟩
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, hclassify]
          simp only [Finset.mem_univ, true_and, hb_notΩ, false_and, or_false]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
        rw [hset, hS1_pairs b hb4]
      · obtain ⟨x0, hfib, hne, hdiff1, hdiff2⟩ := hΩ2_fiber b hbΩ
        have hx0D : D1 x0 = b := by
          have hm : x0 ∈ ({x0, x0 + 1} : Finset F) := Finset.mem_insert_self _ _
          rw [← hfib] at hm
          exact (Finset.mem_filter.mp hm).2
        have hset : Finset.univ.filter (fun xy : F × F =>
            Fpow xy.1 - Fpow xy.2 = b ∧ Fpow (xy.1 + 1) - Fpow (xy.2 + 1) = b) =
            {(x0, x0 + 1), (x0 + 1, x0)} := by
          ext ⟨x, y⟩
          rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hclassify]
          simp only [Finset.mem_univ, true_and]
          constructor
          · rintro (⟨hx, hy, hF⟩ | ⟨_, hxD, hyD, hF⟩)
            · exact absurd (hS1_diff_in x hx y hy hF) hb4
            · have hxy_ne : x ≠ y := by intro heq; subst heq; rw [sub_self] at hF; exact hb hF.symm
              have hx_in : x ∈ ({x0, x0 + 1} : Finset F) := hfib ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxD⟩
              have hy_in : y ∈ ({x0, x0 + 1} : Finset F) := hfib ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyD⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in hy_in
              rcases hx_in with rfl | rfl <;> rcases hy_in with rfl | rfl
              · exact absurd rfl hxy_ne
              · left; rfl
              · right; rfl
              · exact absurd rfl hxy_ne
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · right
              exact ⟨hbΩ, hx0D, (hD1_add1 x0).trans hx0D, hdiff1⟩
            · right
              exact ⟨hbΩ, (hD1_add1 x0).trans hx0D, hx0D, hdiff2⟩
        rw [hset, Finset.card_pair]
        intro heq; exact hne (congrArg Prod.fst heq)
      · have hemp : Finset.univ.filter (fun xy : F × F =>
            Fpow xy.1 - Fpow xy.2 = b ∧ Fpow (xy.1 + 1) - Fpow (xy.2 + 1) = b) = ∅ := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, hclassify]
          rintro (⟨hx, hy, hF⟩ | ⟨hΩ, _, _, _⟩)
          · exact hb4 (hS1_diff_in x hx y hy hF)
          · exact hbΩ hΩ
        rw [hemp, Finset.card_empty]
    have hB4_card : ({1, w, w ^ 2} : Finset F).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hw_ne_w2]
      · simp [hwne1.symm, hw2_ne1.symm]
    have hnu4 : nuF k q F 4 = 3 := by
      unfold nuF
      have hset : Finset.univ.filter (fun b : F => b ≠ 0 ∧ betaF k q b = 4) = {1, w, w ^ 2} := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨hb0, hb4⟩
          rw [hbeta b hb0] at hb4
          by_cases h1 : b ∈ ({1, w, w ^ 2} : Finset F)
          · exact h1
          · rw [if_neg h1] at hb4
            split_ifs at hb4 <;> omega
        · intro hb4
          have hb0 : b ≠ 0 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb4
            rcases hb4 with rfl | rfl | rfl
            · exact one_ne_zero
            · exact hw0
            · exact hw2_ne0
          exact ⟨hb0, by rw [hbeta b hb0, if_pos hb4]⟩
      rw [hset, hB4_card]
    have hnu2 : nuF k q F 2 = Ω2.card := by
      unfold nuF
      congr 1
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hb0, hb2⟩
        rw [hbeta b hb0] at hb2
        by_cases h1 : b ∈ ({1, w, w ^ 2} : Finset F)
        · rw [if_pos h1] at hb2; omega
        · rw [if_neg h1] at hb2
          by_cases h2 : b ∈ Ω2
          · exact h2
          · rw [if_neg h2] at hb2; omega
      · intro hbΩ
        have hb0 : b ≠ 0 := (Finset.mem_filter.mp hbΩ).2.1
        have hbnot4 : b ∉ ({1, w, w ^ 2} : Finset F) := fun h4 => hB4_disj b h4 hbΩ
        exact ⟨hb0, by rw [hbeta b hb0, if_neg hbnot4, if_pos hbΩ]⟩
    have hnu0 : nuF k q F 0 = (Finset.univ.erase (0 : F)).card - (3 + Ω2.card) := by
      unfold nuF
      have hdisj : Disjoint ({1, w, w ^ 2} : Finset F) Ω2 :=
        Finset.disjoint_left.mpr hB4_disj
      have hsub : ({1, w, w ^ 2} : Finset F) ∪ Ω2 ⊆ Finset.univ.erase (0 : F) := by
        intro b hb
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        rcases Finset.mem_union.mp hb with hb4 | hbΩ
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hb4
          rcases hb4 with rfl | rfl | rfl
          · exact one_ne_zero
          · exact hw0
          · exact hw2_ne0
        · exact (Finset.mem_filter.mp hbΩ).2.1
      have hset : Finset.univ.filter (fun b : F => b ≠ 0 ∧ betaF k q b = 0) =
          (Finset.univ.erase (0 : F)) \ (({1, w, w ^ 2} : Finset F) ∪ Ω2) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_union]
        constructor
        · intro ⟨hb0, hb0'⟩
          refine ⟨⟨hb0, trivial⟩, ?_⟩
          rintro (h4 | hΩ)
          · rw [hbeta b hb0, if_pos h4] at hb0'; omega
          · have hnot4 : b ∉ ({1, w, w ^ 2} : Finset F) := fun h4 => hB4_disj b h4 hΩ
            rw [hbeta b hb0, if_neg hnot4, if_pos hΩ] at hb0'; omega
        · intro ⟨⟨hb0, _⟩, hnot⟩
          push_neg at hnot
          exact ⟨hb0, by rw [hbeta b hb0, if_neg hnot.1, if_neg hnot.2]⟩
      rw [hset, Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint hdisj, hB4_card]
    have herase : (Finset.univ.erase (0 : F)).card = 2 ^ (2 * m) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard2]
    have hp1 : 2 ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
      conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ, mul_comm]
    have hge : 2 ^ (m - 1) + 1 ≤ 2 ^ (2 * m - 1) := by
      have : 2 * 2 ^ (m - 1) ≤ 2 ^ (2 * m - 1) := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ 2 (by norm_num)
      omega
    have hge3 : 3 ≤ 2 ^ (2 * m - 1) + 2 ^ (m - 1) := by
      have h1 : 2 ^ 1 ≤ 2 ^ (2 * m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at h1
      have h2 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ 2 (by norm_num)
      omega
    refine ⟨?_, ?_, hnu4, ?_⟩
    · rw [hnu0, herase, hΩ2_card]; omega
    · rw [hnu2, hΩ2_card]
    · intro i hi0 hi2 hi4
      unfold nuF
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _ ⟨hb0, hbi⟩
      rw [hbeta b hb0] at hbi
      split_ifs at hbi <;> omega

theorem refute_claim_7 : ¬ claim_7 := by
  intro h
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  letI : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
  letI : DecidableEq (GaloisField 3 2) := Classical.decEq _
  have hcard : Fintype.card (GaloisField 3 2) = (3 ^ 1) ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by norm_num)]
    norm_num
  have h1 := h 3 1 1 Nat.prime_three ⟨1, by norm_num⟩ (by norm_num) (by norm_num) (Nat.coprime_one_left _)
    (GaloisField 3 2) hcard
  have hne2 := h1.2.2 (by norm_num)
  have ha : omegaF 1 (3 ^ 1) (GaloisField 3 2) 1 = 8 := by
    have := hne2.2.1
    norm_num at this
    exact this
  have hb : omegaF 1 (3 ^ 1) (GaloisField 3 2) 1 = 1 := by
    have := hne2.2.2.2.1
    norm_num at this
    exact this
  omega

theorem odd_of_coprime_even {k q : ℕ} (hq : Odd q) (hcop : Nat.Coprime k (q + 1)) : Odd k := by
  have heven : 2 ∣ q + 1 := by rcases hq with ⟨t, rfl⟩; exact ⟨t + 1, by ring⟩
  by_contra hnot
  have h2k : 2 ∣ k := by
    rw [Nat.not_odd_iff_even] at hnot
    rcases hnot with ⟨t, rfl⟩
    exact ⟨t, by ring⟩
  have h2g : 2 ∣ Nat.gcd k (q + 1) := Nat.dvd_gcd h2k heven
  rw [hcop.gcd_eq_one] at h2g
  omega

theorem podd_two_ne_zero {F : Type} [Field F] [Fintype F] {p m : ℕ}
    (hp : Nat.Prime p) (hp_odd : Odd p) (hm : 0 < m)
    (hcard : Fintype.card F = (p ^ m) ^ 2) : (2 : F) ≠ 0 := by
  haveI : CharP F p := charP_of_card_eq_pow (n := 2 * m) hp (by omega)
    (by rw [hcard, ← pow_mul, mul_comm])
  intro h0
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp h0
  have hp2 : p = 2 := (Nat.prime_two.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one
  rcases hp_odd with ⟨t, ht⟩
  omega

theorem deltaF_podd_zero {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p m k : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) (hm : 0 < m) (hk : 0 < k)
    (hcop : Nat.Coprime k (p ^ m + 1)) (hcard : Fintype.card F = (p ^ m) ^ 2) :
    (∀ x : F, (x + 1) ^ (k * (p ^ m - 1)) - x ^ (k * (p ^ m - 1)) = 0 ↔
      x ≠ 0 ∧ x ≠ -1 ∧ x ^ (p ^ m) = x) ∧
    deltaF k (p ^ m) (0 : F) = p ^ m - 2 := by
  set q := p ^ m with hq_def
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  haveI : CharP F p := charP_of_card_eq_pow (n := 2 * m) hp (by omega)
    (by rw [hcard, hq_def, ← pow_mul, mul_comm])
  have hp3 : 3 ≤ p := by rcases hp_odd with ⟨t, ht⟩; have := hp.two_le; omega
  have hq3 : 3 ≤ q := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm
  have hd_pos : 0 < k * (q - 1) := Nat.mul_pos hk (by omega)
  have hq_odd : Odd q := Odd.pow hp_odd
  have hq1_even : Even (q - 1) := by rcases hq_odd with ⟨t, ht⟩; exact ⟨t, by omega⟩
  have hneg1_pow : (-1 : F) ^ (k * (q - 1)) = 1 := by
    rw [mul_comm, pow_mul, Even.neg_pow hq1_even, one_pow, one_pow]
  have hiff : ∀ x : F, (x + 1) ^ (k * (q - 1)) - x ^ (k * (q - 1)) = 0 ↔
      x ≠ 0 ∧ x ≠ -1 ∧ x ^ q = x := by
    intro x
    rw [sub_eq_zero]
    constructor
    · intro hx
      have hx0 : x ≠ 0 := by
        intro h0
        rw [h0, zero_add, one_pow, zero_pow hd_pos.ne'] at hx
        exact one_ne_zero hx
      have hx1 : x ≠ -1 := by
        intro h1
        rw [h1, neg_add_cancel, zero_pow hd_pos.ne', hneg1_pow] at hx
        exact zero_ne_one hx
      have hx1_ne : x + 1 ≠ 0 := by
        intro h0; exact hx1 (eq_neg_of_add_eq_zero_left h0)
      have hdiv_eq : ((x + 1) / x) ^ (k * (q - 1)) = 1 := by
        rw [div_pow, hx, div_self (pow_ne_zero _ hx0)]
      have hu : ((x + 1) / x) ^ (q - 1) ∈ ({u : F | u ^ (q + 1) = 1} : Set F) :=
        unit_pow_q_add_one (by omega) hcard (div_ne_zero hx1_ne hx0)
      have hpow_k : (((x + 1) / x) ^ (q - 1)) ^ k = 1 ^ k := by
        rw [← pow_mul, mul_comm, hdiv_eq, one_pow]
      have hq1 : ((x + 1) / x) ^ (q - 1) = 1 :=
        u_pow_k_inj (by omega) hcop hu (one_pow _) hpow_k
      have hq_eq : ((x + 1) / x) ^ q = (x + 1) / x := by
        calc ((x + 1) / x) ^ q = ((x + 1) / x) ^ (q - 1) * ((x + 1) / x) := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          _ = (x + 1) / x := by rw [hq1, one_mul]
      rw [div_pow, add_pow_char_pow, one_pow] at hq_eq
      have hcross : (x ^ q + 1) * x = (x + 1) * x ^ q := by
        have hxqp : x ^ q ≠ 0 := pow_ne_zero _ hx0
        field_simp [hx0, hxqp] at hq_eq
        linear_combination hq_eq
      have hxq : x ^ q = x := by linear_combination -hcross
      exact ⟨hx0, hx1, hxq⟩
    · rintro ⟨hx0, hx1, hxq⟩
      have hx1_ne : x + 1 ≠ 0 := fun h0 => hx1 (eq_neg_of_add_eq_zero_left h0)
      have hx_q1 : x ^ (q - 1) = 1 := by
        have h1 : x ^ (q - 1) * x = 1 * x := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega), hxq, one_mul]
        exact mul_right_cancel₀ hx0 h1
      have hx1_q : (x + 1) ^ q = x + 1 := by rw [add_pow_char_pow, hxq, one_pow]
      have hx1_q1 : (x + 1) ^ (q - 1) = 1 := by
        have h1 : (x + 1) ^ (q - 1) * (x + 1) = 1 * (x + 1) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega), hx1_q, one_mul]
        exact mul_right_cancel₀ hx1_ne h1
      rw [mul_comm, pow_mul, pow_mul, hx1_q1, hx_q1]
  refine ⟨hiff, ?_⟩
  unfold deltaF
  have hfilt : Finset.univ.filter (fun x : F => (x + 1) ^ (k * (q - 1)) - x ^ (k * (q - 1)) = 0) =
      (Finset.univ.filter (fun x : F => x ≠ 0 ∧ x ^ q = x)).erase (-1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hiff]
    tauto
  have hneg1_mem : (-1 : F) ∈ Finset.univ.filter (fun x : F => x ≠ 0 ∧ x ^ q = x) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, neg_ne_zero.mpr one_ne_zero, ?_⟩
    rw [Odd.neg_pow hq_odd, one_pow]
  rw [hfilt, Finset.card_erase_of_mem hneg1_mem, card_Fq_ne_zero (by omega) hcard]
  omega

theorem deltaF_podd_neg {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p m k : ℕ} (hp_odd : Odd p) (b : F) :
    deltaF k (p ^ m) (-b) = deltaF k (p ^ m) b := by
  set q := p ^ m with hq_def
  have hq_odd : Odd q := Odd.pow hp_odd
  have hq1_even : Even (q - 1) := by rcases hq_odd with ⟨t, ht⟩; exact ⟨t, by omega⟩
  have hpow_neg : ∀ z : F, (-z) ^ (k * (q - 1)) = z ^ (k * (q - 1)) := by
    intro z
    rw [mul_comm, pow_mul, pow_mul, Even.neg_pow hq1_even]
  unfold deltaF
  refine Finset.card_bij (fun x _ => -x - 1) ?_ ?_ ?_
  · intro x hx
    have hdx := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h1 : (-x - 1) + 1 = -x := by ring
    have h2 : -x - 1 = -(x + 1) := by ring
    rw [h1, h2, hpow_neg x, hpow_neg (x + 1)]
    linear_combination -hdx
  · intro x1 _ x2 _ heq
    linear_combination -heq
  · intro y hy
    have hdy := (Finset.mem_filter.mp hy).2
    refine ⟨-y - 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ring⟩
    have h1 : (-y - 1) + 1 = -y := by ring
    have h2 : -y - 1 = -(y + 1) := by ring
    rw [h1, h2, hpow_neg y, hpow_neg (y + 1)]
    linear_combination -hdy

theorem deltaF_podd_b_ne_zero_bij {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p m k : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) (hm : 0 < m) (hk : 0 < k)
    (hcop : Nat.Coprime k (p ^ m + 1)) (hcard : Fintype.card F = (p ^ m) ^ 2)
    {b b' : F} (hb : b ≠ 0) (hb'U : b' ^ (p ^ m + 1) = 1) (hb'k : b' ^ k = b ^ (p ^ m - 1)) :
    (∀ x : F, x ≠ 0 → x ≠ -1 → (x + 1) ^ (k * (p ^ m - 1)) - x ^ (k * (p ^ m - 1)) = b →
      let y := x ^ (k * (p ^ m - 1))
      y ^ (p ^ m + 1) = 1 ∧
      y ^ 2 + b * y + (b ^ (p ^ m - 1))⁻¹ = 0 ∧
      y ≠ 1 ∧ b ^ (p ^ m - 1) * y ≠ -1 ∧
      ∀ z : F, z ^ (p ^ m + 1) = 1 → z ^ k = y →
        b' * z ^ 2 + 1 ≠ 0 ∧ x = -(b' * z + 1) / (b' * z ^ 2 + 1)) ∧
    (∀ y z : F, y ^ (p ^ m + 1) = 1 → y ^ 2 + b * y + (b ^ (p ^ m - 1))⁻¹ = 0 →
      y ≠ 1 → b ^ (p ^ m - 1) * y ≠ -1 →
      z ^ (p ^ m + 1) = 1 → z ^ k = y →
      b' * z ^ 2 + 1 ≠ 0 ∧
      let x := -(b' * z + 1) / (b' * z ^ 2 + 1)
      x ≠ 0 ∧ x ≠ -1 ∧
      (x + 1) ^ (k * (p ^ m - 1)) - x ^ (k * (p ^ m - 1)) = b ∧
      x ^ (k * (p ^ m - 1)) = y) := by
  set q := p ^ m with hq_def
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  haveI : CharP F p := charP_of_card_eq_pow (n := 2 * m) hp (by omega)
    (by rw [hcard, hq_def, ← pow_mul, mul_comm])
  have hp3 : 3 ≤ p := by rcases hp_odd with ⟨t, ht⟩; have := hp.two_le; omega
  have hq3 : 3 ≤ q := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm
  have hq_odd : Odd q := Odd.pow hp_odd
  have hk_odd : Odd k := odd_of_coprime_even hq_odd hcop
  have hbq1_ne : b ^ (q - 1) ≠ 0 := pow_ne_zero _ hb
  have hb'0 : b' ≠ 0 := by intro h0; rw [h0, zero_pow (by omega)] at hb'U; exact zero_ne_one hb'U
  have hb'q : b' ^ q = b'⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, hb'U]
  have hden_ne_of : ∀ y z : F, y ^ (q + 1) = 1 → y ^ 2 + b * y + (b ^ (q - 1))⁻¹ = 0 →
      z ^ (q + 1) = 1 → z ^ k = y → b' * z ^ 2 + 1 ≠ 0 := by
    intro y z hyU hquad hzU hzk h0
    have hbz2 : b' * z ^ 2 = -1 := eq_neg_of_add_eq_zero_left h0
    have hy0 : y ≠ 0 := by intro hyz; rw [hyz, zero_pow (by omega)] at hyU; exact zero_ne_one hyU
    have hpowk : b ^ (q - 1) * y ^ 2 = -1 := by
      calc b ^ (q - 1) * y ^ 2 = b' ^ k * (z ^ k) ^ 2 := by rw [hb'k, hzk]
        _ = (b' * z ^ 2) ^ k := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
        _ = (-1) ^ k := by rw [hbz2]
        _ = -1 := by rw [Odd.neg_pow hk_odd, one_pow]
    have hmul := congrArg (fun t => b ^ (q - 1) * t) hquad
    rw [mul_zero, mul_add, mul_add, mul_inv_cancel₀ hbq1_ne, hpowk] at hmul
    have hby0 : b ^ (q - 1) * (b * y) = 0 := by linear_combination hmul
    exact mul_ne_zero hbq1_ne (mul_ne_zero hb hy0) hby0
  constructor
  · intro x hx0 hx1 hdx
    dsimp only
    have hx1_ne : x + 1 ≠ 0 := fun h0 => hx1 (eq_neg_of_add_eq_zero_left h0)
    have hpow_split : ∀ a : F, a ^ (k * (q - 1)) * a ^ k = a ^ (k * q) := by
      intro a
      rw [← pow_add]
      congr 1
      have h1 : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
      calc k * (q - 1) + k = k * (q - 1 + 1) := by ring
        _ = k * q := by rw [h1]
    have heq3 : (x + 1) ^ (k * q) * x ^ k - x ^ (k * q) * (x + 1) ^ k = b * x ^ k * (x + 1) ^ k := by
      have hmul := congrArg (fun t => t * (x ^ k * (x + 1) ^ k)) hdx
      have hlhs : ((x + 1) ^ (k * (q - 1)) - x ^ (k * (q - 1))) * (x ^ k * (x + 1) ^ k) =
          (x + 1) ^ (k * q) * x ^ k - x ^ (k * q) * (x + 1) ^ k := by
        calc ((x + 1) ^ (k * (q - 1)) - x ^ (k * (q - 1))) * (x ^ k * (x + 1) ^ k)
            = ((x + 1) ^ (k * (q - 1)) * (x + 1) ^ k) * x ^ k - (x ^ (k * (q - 1)) * x ^ k) * (x + 1) ^ k := by ring
          _ = (x + 1) ^ (k * q) * x ^ k - x ^ (k * q) * (x + 1) ^ k := by rw [hpow_split (x + 1), hpow_split x]
      rw [hlhs] at hmul
      linear_combination hmul
    have heq4 : (b * x ^ k * (x + 1) ^ k) ^ q = -(b * x ^ k * (x + 1) ^ k) := by
      rw [← heq3, sub_pow_char_pow, mul_pow, mul_pow]
      have hq_sq : ∀ a : F, (a ^ (k * q)) ^ q = a ^ k := by
        intro a
        rw [← pow_mul, show k * q * q = q ^ 2 * k by ring, pow_mul, pow_q_sq_eq hcard]
      rw [hq_sq (x + 1), hq_sq x, ← pow_mul, ← pow_mul]
      ring
    have hprod_ne : b * x ^ k * (x + 1) ^ k ≠ 0 :=
      mul_ne_zero (mul_ne_zero hb (pow_ne_zero _ hx0)) (pow_ne_zero _ hx1_ne)
    have heq5 : (b * x ^ k * (x + 1) ^ k) ^ (q - 1) = -1 := by
      have h1 : (b * x ^ k * (x + 1) ^ k) ^ (q - 1) * (b * x ^ k * (x + 1) ^ k) =
          (-1) * (b * x ^ k * (x + 1) ^ k) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), heq4, neg_one_mul]
      exact mul_right_cancel₀ hprod_ne h1
    set y : F := x ^ (k * (q - 1)) with hy_def
    have hyU : y ^ (q + 1) = 1 := by
      rw [hy_def, mul_comm, pow_mul, ← pow_mul, mul_comm, pow_mul, unit_pow_q_add_one (by omega) hcard hx0, one_pow]
    have hy_ne : y ≠ 0 := pow_ne_zero _ hx0
    have heq5_split : b ^ (q - 1) * y * (x + 1) ^ (k * (q - 1)) = -1 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at heq5
      exact heq5
    have hxp1 : (x + 1) ^ (k * (q - 1)) = -(b ^ (q - 1) * y)⁻¹ := by
      have h1 : (-(b ^ (q - 1) * y)) * (x + 1) ^ (k * (q - 1)) = 1 := by linear_combination -heq5_split
      have h2 := eq_inv_of_mul_eq_one_right h1
      rw [h2, inv_neg]
    have hquad : y ^ 2 + b * y + (b ^ (q - 1))⁻¹ = 0 := by
      have h12 : -(b ^ (q - 1) * y)⁻¹ - y = b := by rw [← hxp1]; exact hdx
      have h13 := congrArg (fun t => t * y) h12
      have hlhs : (-(b ^ (q - 1) * y)⁻¹ - y) * y = -(b ^ (q - 1))⁻¹ - y ^ 2 := by
        rw [sub_mul, neg_mul, mul_inv, mul_assoc, inv_mul_cancel₀ hy_ne, mul_one, sq]
      rw [hlhs] at h13
      linear_combination -h13
    have hy_ne1 : y ≠ 1 := by
      intro hy1
      have hxq1 : x ^ (q - 1) = 1 :=
        u_pow_k_inj (by omega) hcop (unit_pow_q_add_one (by omega) hcard hx0) (one_pow _)
          (by rw [← pow_mul, mul_comm, ← hy_def, hy1, one_pow])
      have hxq : x ^ q = x := by
        calc x ^ q = x ^ (q - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          _ = x := by rw [hxq1, one_mul]
      have hd0 : (x + 1) ^ (k * (q - 1)) - x ^ (k * (q - 1)) = 0 :=
        ((deltaF_podd_zero hp hp_odd hm hk hcop hcard).1 x).mpr ⟨hx0, hx1, hxq⟩
      exact hb (hdx.symm.trans hd0)
    have hby_ne_neg1 : b ^ (q - 1) * y ≠ -1 := by
      intro hby
      rw [hby, neg_one_mul] at heq5_split
      have hxp1_1 : (x + 1) ^ (k * (q - 1)) = 1 := neg_inj.mp heq5_split
      have hxp1_q1 : (x + 1) ^ (q - 1) = 1 :=
        u_pow_k_inj (by omega) hcop (unit_pow_q_add_one (by omega) hcard hx1_ne) (one_pow _)
          (by rw [← pow_mul, mul_comm, hxp1_1, one_pow])
      have hxp1_q : (x + 1) ^ q = x + 1 := by
        calc (x + 1) ^ q = (x + 1) ^ (q - 1) * (x + 1) := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          _ = x + 1 := by rw [hxp1_q1, one_mul]
      rw [add_pow_char_pow, one_pow] at hxp1_q
      have hxq : x ^ q = x := add_right_cancel hxp1_q
      have hd0 : (x + 1) ^ (k * (q - 1)) - x ^ (k * (q - 1)) = 0 :=
        ((deltaF_podd_zero hp hp_odd hm hk hcop hcard).1 x).mpr ⟨hx0, hx1, hxq⟩
      exact hb (hdx.symm.trans hd0)
    refine ⟨hyU, hquad, hy_ne1, hby_ne_neg1, ?_⟩
    intro z hzU hzk
    have hden := hden_ne_of y z hyU hquad hzU hzk
    refine ⟨hden, ?_⟩
    have hxz : x ^ (q - 1) = z := by
      refine u_pow_k_inj (by omega) hcop (unit_pow_q_add_one (by omega) hcard hx0) hzU ?_
      rw [← pow_mul, mul_comm, ← hy_def, hzk]
    have hneg1_U : (-1 : F) ^ (q + 1) = 1 := by
      have hev : Even (q + 1) := by rcases hq_odd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
      rw [Even.neg_pow hev, one_pow]
    have hxp1_z : b' * z * (x + 1) ^ (q - 1) = -1 := by
      have hU_lhs : (b' * z * (x + 1) ^ (q - 1)) ^ (q + 1) = 1 := by
        rw [mul_pow, mul_pow, hb'U, hzU, unit_pow_q_add_one (by omega) hcard hx1_ne]
        ring
      refine u_pow_k_inj (by omega) hcop hU_lhs hneg1_U ?_
      rw [mul_pow, mul_pow, hb'k, hzk, ← pow_mul, mul_comm (q - 1) k, Odd.neg_pow hk_odd, one_pow]
      exact heq5_split
    have hxq : x ^ q = z * x := by
      calc x ^ q = x ^ (q - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ = z * x := by rw [hxz]
    have hxp1_q : b' * z * (x + 1) ^ q = -(x + 1) := by
      calc b' * z * (x + 1) ^ q = b' * z * ((x + 1) ^ (q - 1) * (x + 1)) := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ = (b' * z * (x + 1) ^ (q - 1)) * (x + 1) := by ring
        _ = -(x + 1) := by rw [hxp1_z, neg_one_mul]
    rw [add_pow_char_pow, hxq, one_pow] at hxp1_q
    have hlin : (b' * z ^ 2 + 1) * x = -(b' * z + 1) := by linear_combination hxp1_q
    exact eq_div_of_mul_eq hden (by rw [mul_comm]; exact hlin)
  · intro y z hyU hquad hy1 hby hzU hzk
    dsimp only
    have hden := hden_ne_of y z hyU hquad hzU hzk
    refine ⟨hden, ?_⟩
    set x : F := -(b' * z + 1) / (b' * z ^ 2 + 1) with hx_def
    have hz0 : z ≠ 0 := by intro h0; rw [h0, zero_pow (by omega)] at hzU; exact zero_ne_one hzU
    have hy0 : y ≠ 0 := by intro h0; rw [h0, zero_pow (by omega)] at hyU; exact zero_ne_one hyU
    have hz_ne1 : z ≠ 1 := by intro h1; apply hy1; rw [← hzk, h1, one_pow]
    have hbz_ne_neg1 : b' * z ≠ -1 := by
      intro h1; apply hby
      calc b ^ (q - 1) * y = b' ^ k * z ^ k := by rw [hb'k, hzk]
        _ = (b' * z) ^ k := (mul_pow b' z k).symm
        _ = (-1) ^ k := by rw [h1]
        _ = -1 := by rw [Odd.neg_pow hk_odd, one_pow]
    have hnum_ne : b' * z + 1 ≠ 0 := fun h0 => hbz_ne_neg1 (eq_neg_of_add_eq_zero_left h0)
    have hx0 : x ≠ 0 := div_ne_zero (neg_ne_zero.mpr hnum_ne) hden
    have hxp1_eq : x + 1 = b' * z * (z - 1) / (b' * z ^ 2 + 1) := by
      rw [hx_def]
      field_simp [hden]
      ring
    have hx1 : x ≠ -1 := by
      intro h1
      have h0 : x + 1 = 0 := by rw [h1, neg_add_cancel]
      rw [hxp1_eq] at h0
      have hnum0 : b' * z * (z - 1) = 0 := (div_eq_zero_iff.mp h0).resolve_right hden
      exact mul_ne_zero (mul_ne_zero hb'0 hz0) (sub_ne_zero.mpr hz_ne1) hnum0
    have hzq : z ^ q = z⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, hzU]
    have hden' : 1 + b' * z ^ 2 ≠ 0 := by rw [add_comm]; exact hden
    have hden'' : 1 + z ^ 2 * b' ≠ 0 := by rw [add_comm, mul_comm]; exact hden
    have hxq : x ^ q = z * x := by
      rw [hx_def, div_pow, Odd.neg_pow hq_odd, add_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow,
        hb'q, hzq, one_pow, ← pow_mul, mul_comm 2 q, pow_mul, hzq]
      field_simp [hb'0, hz0, hden, hden', hden'']
      ring
    have hxq1 : x ^ (q - 1) = z := by
      have h1 : x ^ (q - 1) * x = z * x := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), hxq]
      exact mul_right_cancel₀ hx0 h1
    have hFx : x ^ (k * (q - 1)) = y := by
      rw [mul_comm, pow_mul, hxq1, hzk]
    have hxp1_ne : x + 1 ≠ 0 := fun h0 => hx1 (eq_neg_of_add_eq_zero_left h0)
    have hxp1_q : (x + 1) ^ q = -(b' * z)⁻¹ * (x + 1) := by
      rw [hxp1_eq, div_pow, mul_pow, mul_pow, sub_pow_char_pow, add_pow_char_pow, mul_pow,
        hb'q, hzq, one_pow, ← pow_mul, mul_comm 2 q, pow_mul, hzq]
      field_simp [hb'0, hz0, hden, hden', hden'']
      ring
    have hxp1_q1 : (x + 1) ^ (q - 1) = -(b' * z)⁻¹ := by
      have h1 : (x + 1) ^ (q - 1) * (x + 1) = -(b' * z)⁻¹ * (x + 1) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), hxp1_q]
      exact mul_right_cancel₀ hxp1_ne h1
    have hFxp1 : (x + 1) ^ (k * (q - 1)) = -(b ^ (q - 1) * y)⁻¹ := by
      rw [mul_comm, pow_mul, hxp1_q1, Odd.neg_pow hk_odd, inv_pow, mul_pow, hb'k, hzk]
    have hdx : (x + 1) ^ (k * (q - 1)) - x ^ (k * (q - 1)) = b := by
      rw [hFxp1, hFx]
      have h1 : (-(b ^ (q - 1) * y)⁻¹ - y - b) * (b ^ (q - 1) * y) = 0 := by
        have hby0 : b ^ (q - 1) * y ≠ 0 := mul_ne_zero hbq1_ne hy0
        have hlhs : (-(b ^ (q - 1) * y)⁻¹ - y - b) * (b ^ (q - 1) * y) =
            -(b ^ (q - 1)) * (y ^ 2 + b * y + (b ^ (q - 1))⁻¹) := by
          field_simp [hbq1_ne, hy0]
          ring
        rw [hlhs, hquad, mul_zero]
      have h2 := (mul_eq_zero.mp h1).resolve_right (mul_ne_zero hbq1_ne hy0)
      linear_combination h2
    exact ⟨hx0, hx1, hdx, hFx⟩

theorem deltaF_podd_card_ne_01 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p m k : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) (hm : 0 < m) (hk : 0 < k)
    (hcop : Nat.Coprime k (p ^ m + 1)) (hcard : Fintype.card F = (p ^ m) ^ 2)
    {b : F} (hb : b ≠ 0) :
    (Finset.univ.filter (fun x : F =>
      x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ (k * (p ^ m - 1)) - x ^ (k * (p ^ m - 1)) = b)).card =
    (Finset.univ.filter (fun y : F =>
      y ^ (p ^ m + 1) = 1 ∧ y ^ 2 + b * y + (b ^ (p ^ m - 1))⁻¹ = 0 ∧
      y ≠ 1 ∧ b ^ (p ^ m - 1) * y ≠ -1)).card := by
  set q := p ^ m with hq_def
  have hq1 : 1 ≤ q := Nat.one_le_pow m p hp.pos
  obtain ⟨b', hb'U, hb'k⟩ := u_pow_k_surj hq1 hcop (unit_pow_q_add_one hq1 hcard hb)
  have hbij := deltaF_podd_b_ne_zero_bij hp hp_odd hm hk hcop hcard hb hb'U hb'k
  refine Finset.card_bij (fun x _ => x ^ (k * (q - 1))) ?_ ?_ ?_
  · intro x hx
    have ⟨hx0, hx1, hdx⟩ := (Finset.mem_filter.mp hx).2
    have hf := hbij.1 x hx0 hx1 hdx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1⟩
  · intro x1 hx1 x2 hx2 hy_eq
    have ⟨h10, h11, hd1⟩ := (Finset.mem_filter.mp hx1).2
    have ⟨h20, h21, hd2⟩ := (Finset.mem_filter.mp hx2).2
    have hf1 := hbij.1 x1 h10 h11 hd1
    have hf2 := hbij.1 x2 h20 h21 hd2
    obtain ⟨z, hzU, hzk⟩ := u_pow_k_surj hq1 hcop hf1.1
    have he1 := (hf1.2.2.2.2 z hzU hzk).2
    have he2 := (hf2.2.2.2.2 z hzU (by rw [hzk, hy_eq])).2
    rw [he1, he2]
  · intro y hy
    have ⟨hyU, hquad, hy1, hby⟩ := (Finset.mem_filter.mp hy).2
    obtain ⟨z, hzU, hzk⟩ := u_pow_k_surj hq1 hcop hyU
    have hc := hbij.2 y z hyU hquad hy1 hby hzU hzk
    refine ⟨-(b' * z + 1) / (b' * z ^ 2 + 1), ?_, hc.2.2.2.2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩

theorem isSquare_in_Fq_of_pow_half {F : Type} [Field F] [Fintype F]
    {p m : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) (hm : 0 < m)
    (hcard : Fintype.card F = (p ^ m) ^ 2) {a : F}
    (haq : a ^ (p ^ m) = a) (hhalf : a ^ ((p ^ m - 1) / 2) = 1) :
    ∃ t : F, t ^ (p ^ m) = t ∧ t ^ 2 = a := by
  set q := p ^ m with hq_def
  obtain ⟨t, ht⟩ := isSquare_in_Fq2_of_in_Fq hp hp_odd hm hcard haq
  have ht2 : t ^ 2 = a := by rw [sq]; exact ht.symm
  have hq_odd : Odd q := Odd.pow hp_odd
  have hq_eq : q = 2 * ((q - 1) / 2) + 1 := by rcases hq_odd with ⟨r, hr⟩; omega
  refine ⟨t, ?_, ht2⟩
  calc t ^ q = t ^ (2 * ((q - 1) / 2) + 1) := by conv_lhs => rw [hq_eq]
    _ = (t ^ 2) ^ ((q - 1) / 2) * t := by rw [pow_succ, pow_mul]
    _ = a ^ ((q - 1) / 2) * t := by rw [ht2]
    _ = t := by rw [hhalf, one_mul]

theorem prove_claim_8 : claim_8 := by
  intro p m k hp hp_odd hm hk hcop hq3 F _ _ _ hcard w b hw hb_eq
  set q := p ^ m with hq_def
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  haveI : CharP F p := charP_of_card_eq_pow (n := 2 * m) hp (by omega)
    (by rw [hcard, hq_def, ← pow_mul, mul_comm])
  have h2ne : (2 : F) ≠ 0 := podd_two_ne_zero hp hp_odd hm hcard
  have h4ne : (4 : F) ≠ 0 := by
    have : (4 : F) = (2 : F) * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2ne h2ne
  have hq_odd : Odd q := Odd.pow hp_odd
  have hq5 : 5 ≤ q := by
    have hp3 : 3 ≤ p := by rcases hp_odd with ⟨t, ht⟩; have := hp.two_le; omega
    have hq3' : 3 ≤ q := le_trans hp3 (by simpa using Nat.pow_le_pow_right hp.pos hm)
    omega
  have hb0 : b ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega), zero_pow (by omega), mul_zero, zero_sub] at hb_eq
    exact h4ne (neg_eq_zero.mp hb_eq)
  have hw3 : w ^ 3 = 1 := hw.pow_eq_one
  have hwne1 : w ≠ 1 := hw.ne_one (by norm_num)
  have hw0 : w ≠ 0 := hw.ne_zero (by norm_num)
  have hw2_eq : w ^ 2 + w + 1 = 0 := by
    have hfac : (w - 1) * (w ^ 2 + w + 1) = 0 := by
      calc (w - 1) * (w ^ 2 + w + 1) = w ^ 3 - 1 := by ring
        _ = 0 := by rw [hw3, sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hwne1)
  have h3dvd : 3 ∣ q + 1 := by omega
  have hwU : w ^ (q + 1) = 1 := by
    rcases h3dvd with ⟨r, hr⟩
    rw [hr, pow_mul, hw3, one_pow]
  have hs_Fq : (b ^ (q + 1) - 4) ^ q = b ^ (q + 1) - 4 := by
    rw [sub_pow_char_pow, norm_pow_q hcard b]
    have h4q : (4 : F) ^ q = 4 := by
      have hpow_nat : ∀ n : ℕ, (n : F) ^ q = (n : F) := by
        intro n; induction n with
        | zero => simp [show q ≠ 0 by omega]
        | succ t ih => rw [Nat.cast_succ, add_pow_char_pow, ih, one_pow]
      exact hpow_nat 4
    rw [h4q]
  have hs_U : (b ^ (q + 1) - 4) ^ (q + 1) = 1 := by
    rw [hb_eq, mul_pow, ← pow_mul, mul_comm 2 (q + 1), pow_mul, hwU, one_pow, one_mul,
      unit_pow_q_add_one (by omega) hcard hb0]
  have hs_sq : (b ^ (q + 1) - 4) ^ 2 = 1 := by
    calc (b ^ (q + 1) - 4) ^ 2 = (b ^ (q + 1) - 4) * (b ^ (q + 1) - 4) := sq _
      _ = (b ^ (q + 1) - 4) ^ q * (b ^ (q + 1) - 4) := by rw [hs_Fq]
      _ = (b ^ (q + 1) - 4) ^ (q + 1) := (pow_succ _ _).symm
      _ = 1 := hs_U
  have hs_cases : b ^ (q + 1) - 4 = 1 ∨ b ^ (q + 1) - 4 = -1 := by
    have hfac : (b ^ (q + 1) - 4 - 1) * (b ^ (q + 1) - 4 + 1) = 0 := by linear_combination hs_sq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; exact eq_neg_of_add_eq_zero_left h2
  have hd_pos : 0 < k * (q - 1) := Nat.mul_pos hk (by omega)
  have hq1_even : Even (q - 1) := by rcases hq_odd with ⟨t, ht⟩; exact ⟨t, by omega⟩
  have hneg1_pow : (-1 : F) ^ (k * (q - 1)) = 1 := by
    rw [mul_comm, pow_mul, Even.neg_pow hq1_even, one_pow, one_pow]
  have hdelta_eq_R : ∀ c : F, c ≠ 0 → c ≠ 1 → c ≠ -1 →
      deltaF k q c = (Finset.univ.filter (fun y : F =>
        y ^ (q + 1) = 1 ∧ y ^ 2 + c * y + (c ^ (q - 1))⁻¹ = 0 ∧
        y ≠ 1 ∧ c ^ (q - 1) * y ≠ -1)).card := by
    intro c hc0 hc1 hcm1
    rw [← deltaF_podd_card_ne_01 hp hp_odd hm hk hcop hcard hc0]
    unfold deltaF
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hdx
      refine ⟨?_, ?_, hdx⟩
      · intro h0; rw [h0, zero_add, one_pow, zero_pow hd_pos.ne', sub_zero] at hdx; exact hc1 hdx.symm
      · intro h1; rw [h1, neg_add_cancel, zero_pow hd_pos.ne', hneg1_pow, zero_sub] at hdx; exact hcm1 hdx.symm
    · exact fun ⟨_, _, hdx⟩ => hdx
  rcases hs_cases with hs1 | hsm1
  · have hbq1 : b ^ (q + 1) = 5 := by linear_combination hs1
    have hbq_1 : b ^ (q - 1) = w := by
      have h1 : w ^ 2 * b ^ (q - 1) = 1 := hb_eq.symm.trans hs1
      calc b ^ (q - 1) = w * (w ^ 2 * b ^ (q - 1)) := by rw [← mul_assoc, ← pow_succ', hw3, one_mul]
        _ = w := by rw [h1, mul_one]
    have h5ne0 : (5 : F) ≠ 0 := by rw [← hbq1]; exact pow_ne_zero _ hb0
    have hb_ne1 : b ≠ 1 := by
      intro h1; rw [h1, one_pow] at hbq1
      have : (4 : F) = 0 := by linear_combination -hbq1
      exact h4ne this
    have hb_nem1 : b ≠ -1 := by
      intro h1
      have hev : Even (q + 1) := by rcases hq_odd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
      rw [h1, Even.neg_pow hev, one_pow] at hbq1
      have : (4 : F) = 0 := by linear_combination -hbq1
      exact h4ne this
    have hb2 : b ^ 2 = 5 * w ^ 2 := by
      have hpow : b ^ (q + 1) = b ^ 2 * b ^ (q - 1) := by rw [← pow_add]; congr 1; omega
      rw [hbq1, hbq_1] at hpow
      calc b ^ 2 = (b ^ 2 * w) * w ^ 2 := by rw [mul_assoc, ← pow_succ', hw3, mul_one]
        _ = 5 * w ^ 2 := by rw [← hpow]
    have h5_half : (5 : F) ^ ((q - 1) / 2) = 1 := by
      have h6dvd : 6 ∣ q + 1 := by rcases hq_odd with ⟨t, ht⟩; omega
      have h3dvd_half : 3 ∣ (q + 1) / 2 := by omega
      have hw2_half : (w ^ 2) ^ ((q + 1) / 2) = 1 := by
        rcases h3dvd_half with ⟨r, hr⟩
        rw [hr, ← pow_mul, show 2 * (3 * r) = 3 * (2 * r) by ring, pow_mul, hw3, one_pow]
      have h5_eq : (5 : F) = (5 : F) ^ ((q - 1) / 2) * 5 := by
        have hq_add : (q + 1) / 2 = (q - 1) / 2 + 1 := by rcases hq_odd with ⟨t, ht⟩; omega
        have h2mul : 2 * ((q + 1) / 2) = q + 1 := by rcases hq_odd with ⟨t, ht⟩; omega
        calc (5 : F) = b ^ (q + 1) := hbq1.symm
          _ = (b ^ 2) ^ ((q + 1) / 2) := by rw [← pow_mul, h2mul]
          _ = (5 * w ^ 2) ^ ((q + 1) / 2) := by rw [hb2]
          _ = (5 : F) ^ ((q + 1) / 2) * (w ^ 2) ^ ((q + 1) / 2) := mul_pow _ _ _
          _ = (5 : F) ^ ((q + 1) / 2) := by rw [hw2_half, mul_one]
          _ = (5 : F) ^ ((q - 1) / 2) * 5 := by rw [hq_add, pow_succ]
      exact mul_right_cancel₀ h5ne0 (by rw [one_mul]; exact h5_eq.symm)
    have hθ_eq : (b ^ (q + 1) - 4) / b ^ (q + 1) = (5 : F)⁻¹ := by
      rw [hbq1]; ring_nf
    have h5q : (5 : F) ^ q = 5 := by
      have hpow_nat : ∀ n : ℕ, (n : F) ^ q = (n : F) := by
        intro n; induction n with
        | zero => simp [show q ≠ 0 by omega]
        | succ t ih => rw [Nat.cast_succ, add_pow_char_pow, ih, one_pow]
      exact hpow_nat 5
    have hθ_sq : ∃ t : F, t ^ q = t ∧ t ^ 2 = (b ^ (q + 1) - 4) / b ^ (q + 1) := by
      rw [hθ_eq]
      exact isSquare_in_Fq_of_pow_half hp hp_odd hm hcard
        (by rw [inv_pow, h5q]) (by rw [inv_pow, h5_half, inv_one])
    have hlem3 := prove_claim_3 p m hp hp_odd hm F hcard b hb0
    dsimp only at hlem3
    have hQ_ne2 : (Finset.univ.filter (fun y : F =>
        y ^ (q + 1) = 1 ∧ y ^ 2 + b * y + (b ^ (q - 1))⁻¹ = 0)).card ≠ 2 := by
      intro h2
      exact (hlem3.mp h2).2 hθ_sq
    have hQ_le2 : (Finset.univ.filter (fun y : F =>
        y ^ (q + 1) = 1 ∧ y ^ 2 + b * y + (b ^ (q - 1))⁻¹ = 0)).card ≤ 2 := by
      let P : Polynomial F := Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C ((b ^ (q - 1))⁻¹)
      have hPne : P ≠ 0 := by
        intro h0
        have hc := congrArg (fun g : Polynomial F => g.coeff 2) h0
        simp [P, Polynomial.coeff_X, Polynomial.coeff_C] at hc
      have hPdeg : P.natDegree ≤ 2 := by dsimp only [P]; compute_degree!
      have hsub : Finset.univ.filter (fun y : F =>
          y ^ (q + 1) = 1 ∧ y ^ 2 + b * y + (b ^ (q - 1))⁻¹ = 0) ⊆ P.roots.toFinset := by
        intro y hy
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
        have hy0 := (Finset.mem_filter.mp hy).2.2
        simp only [Polynomial.IsRoot, P, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
        exact hy0
      calc (Finset.univ.filter (fun y : F =>
            y ^ (q + 1) = 1 ∧ y ^ 2 + b * y + (b ^ (q - 1))⁻¹ = 0)).card
          ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ 2 := hPdeg
    rw [hdelta_eq_R b hb0 hb_ne1 hb_nem1]
    have hRle : (Finset.univ.filter (fun y : F =>
        y ^ (q + 1) = 1 ∧ y ^ 2 + b * y + (b ^ (q - 1))⁻¹ = 0 ∧
        y ≠ 1 ∧ b ^ (q - 1) * y ≠ -1)).card ≤
        (Finset.univ.filter (fun y : F =>
        y ^ (q + 1) = 1 ∧ y ^ 2 + b * y + (b ^ (q - 1))⁻¹ = 0)).card := by
      refine Finset.card_le_card ?_
      intro y hy
      have hy' := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'.1, hy'.2.1⟩
    omega
  · have hbq1 : b ^ (q + 1) = 3 := by linear_combination hsm1
    have hbq_1 : b ^ (q - 1) = -w := by
      have h1 : w ^ 2 * b ^ (q - 1) = -1 := hb_eq.symm.trans hsm1
      calc b ^ (q - 1) = w * (w ^ 2 * b ^ (q - 1)) := by rw [← mul_assoc, ← pow_succ', hw3, one_mul]
        _ = -w := by rw [h1, mul_neg_one]
    have hb2 : b ^ 2 = (1 - w ^ 2) ^ 2 := by
      have hpow : b ^ (q + 1) = b ^ 2 * b ^ (q - 1) := by rw [← pow_add]; congr 1; omega
      rw [hbq1, hbq_1] at hpow
      have hb2_eq : b ^ 2 = -3 * w ^ 2 := by
        calc b ^ 2 = -(b ^ 2 * (-w)) * w ^ 2 := by
              have : -(b ^ 2 * (-w)) * w ^ 2 = b ^ 2 * w ^ 3 := by ring
              rw [this, hw3, mul_one]
          _ = -3 * w ^ 2 := by rw [← hpow]
      rw [hb2_eq]
      have h4 : w ^ 4 = w := by
        calc w ^ 4 = w ^ 3 * w := by ring
          _ = w := by rw [hw3, one_mul]
      linear_combination -hw2_eq - h4
    have hb_pm : b = 1 - w ^ 2 ∨ b = -(1 - w ^ 2) := by
      have hfac : (b - (1 - w ^ 2)) * (b + (1 - w ^ 2)) = 0 := by linear_combination hb2
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; exact eq_neg_of_add_eq_zero_left h2
    have hmain : deltaF k q (1 - w ^ 2) ≠ 2 := by
      set c : F := 1 - w ^ 2 with hc_def
      have hc0 : c ≠ 0 := by
        intro h0
        have hw2_1 : w ^ 2 = 1 := (sub_eq_zero.mp h0).symm
        have hw1 : w = 1 := by
          calc w = w * w ^ 2 := by rw [hw2_1, mul_one]
            _ = w ^ 3 := by ring
            _ = 1 := hw3
        exact hwne1 hw1
      have hc_ne1 : c ≠ 1 := by
        intro h1
        have hw2_0 : w ^ 2 = 0 := by linear_combination -h1
        exact hw0 (sq_eq_zero_iff.mp hw2_0)
      have hc_nem1 : c ≠ -1 := by
        intro hm1
        have hw2_2 : w ^ 2 = 2 := by linear_combination -hm1
        have hc_q1 : c ^ (q + 1) = 3 := by
          have hc2 : c ^ 2 = b ^ 2 := hb2.symm
          have h2mul : 2 * ((q + 1) / 2) = q + 1 := by rcases hq_odd with ⟨t, ht⟩; omega
          calc c ^ (q + 1) = (c ^ 2) ^ ((q + 1) / 2) := by rw [← pow_mul, h2mul]
            _ = (b ^ 2) ^ ((q + 1) / 2) := by rw [hc2]
            _ = b ^ (q + 1) := by rw [← pow_mul, h2mul]
            _ = 3 := hbq1
        have hev : Even (q + 1) := by rcases hq_odd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
        rw [hm1, Even.neg_pow hev, one_pow] at hc_q1
        have : (2 : F) = 0 := by linear_combination -hc_q1
        exact h2ne this
      have hcq_1 : c ^ (q - 1) = -w := by
        rcases hb_pm with hpos | hneg_b
        · rw [← hpos, hbq_1]
        · rw [hneg_b, Even.neg_pow hq1_even] at hbq_1
          exact hbq_1
      have hc_inv : (c ^ (q - 1))⁻¹ = -w ^ 2 := by
        rw [hcq_1]
        apply inv_eq_of_mul_eq_one_right
        calc (-w) * (-w ^ 2) = w ^ 3 := by ring
          _ = 1 := hw3
      rw [hdelta_eq_R c hc0 hc_ne1 hc_nem1]
      have hsub : Finset.univ.filter (fun y : F =>
          y ^ (q + 1) = 1 ∧ y ^ 2 + c * y + (c ^ (q - 1))⁻¹ = 0 ∧
          y ≠ 1 ∧ c ^ (q - 1) * y ≠ -1) ⊆ ({-1} : Finset F) := by
        intro y hy
        have ⟨_, hquad, _, hcy⟩ := (Finset.mem_filter.mp hy).2
        rw [hc_inv, hc_def] at hquad
        have hfac : (y + 1) * (y - w ^ 2) = 0 := by linear_combination hquad
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact Finset.mem_singleton.mpr (eq_neg_of_add_eq_zero_left h1)
        · exfalso
          have hyw2 : y = w ^ 2 := sub_eq_zero.mp h2
          apply hcy
          rw [hcq_1, hyw2]
          calc (-w) * w ^ 2 = -w ^ 3 := by ring
            _ = -1 := by rw [hw3]
      have hle : (Finset.univ.filter (fun y : F =>
          y ^ (q + 1) = 1 ∧ y ^ 2 + c * y + (c ^ (q - 1))⁻¹ = 0 ∧
          y ≠ 1 ∧ c ^ (q - 1) * y ≠ -1)).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      omega
    rcases hb_pm with rfl | rfl
    · exact hmain
    · rw [deltaF_podd_neg hp_odd]
      exact hmain
theorem card_nonsquares_Fq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p m : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) (hm : 0 < m)
    (hcard : Fintype.card F = (p ^ m) ^ 2) :
    (Finset.univ.filter (fun a : F =>
      a ≠ 0 ∧ a ^ (p ^ m) = a ∧ ¬ ∃ t : F, t ^ (p ^ m) = t ∧ t ^ 2 = a)).card = (p ^ m - 1) / 2 := by
  set q := p ^ m with hq_def
  have h2ne : (2 : F) ≠ 0 := podd_two_ne_zero hp hp_odd hm hcard
  have hp3 : 3 ≤ p := by rcases hp_odd with ⟨t, ht⟩; have := hp.two_le; omega
  have hq3 : 3 ≤ q := le_trans hp3 (by simpa using Nat.pow_le_pow_right hp.pos hm)
  have hq_odd : Odd q := Odd.pow hp_odd
  let Fq_star : Finset F := Finset.univ.filter (fun x : F => x ≠ 0 ∧ x ^ q = x)
  let Sq : Finset F := Fq_star.image (fun t : F => t ^ 2)
  have hsub : Sq ⊆ Fq_star := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨t, ht, rfl⟩
    have ⟨ht0, htq⟩ := (Finset.mem_filter.mp ht).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, pow_ne_zero 2 ht0, ?_⟩
    rw [← pow_mul, mul_comm, pow_mul, htq]
  have hfib2 : ∀ a ∈ Sq, (Fq_star.filter (fun t : F => t ^ 2 = a)).card = 2 := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨t0, ht0, rfl⟩
    have ⟨ht0_ne, ht0_q⟩ := (Finset.mem_filter.mp ht0).2
    have hset : Fq_star.filter (fun t : F => t ^ 2 = t0 ^ 2) = {t0, -t0} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Fq_star, Finset.mem_univ, true_and]
      constructor
      · intro ⟨_, hsq⟩
        have hfac : (t - t0) * (t + t0) = 0 := by linear_combination hsq
        rcases mul_eq_zero.mp hfac with h1 | h2
        · left; exact sub_eq_zero.mp h1
        · right; exact eq_neg_of_add_eq_zero_left h2
      · rintro (rfl | rfl)
        · exact ⟨⟨ht0_ne, ht0_q⟩, rfl⟩
        · exact ⟨⟨neg_ne_zero.mpr ht0_ne, by rw [Odd.neg_pow hq_odd, ht0_q]⟩, neg_sq t0⟩
    rw [hset, Finset.card_pair]
    intro heq
    have h2t : (2 : F) * t0 = 0 := by linear_combination heq
    exact mul_ne_zero h2ne ht0_ne h2t
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun t : F => t ^ 2) (s := Fq_star) (t := Sq)
    (fun t ht => Finset.mem_image_of_mem _ ht)
  have hsum2 : ∑ a ∈ Sq, (Fq_star.filter (fun t : F => t ^ 2 = a)).card = Sq.card * 2 := by
    rw [Finset.sum_congr rfl hfib2, Finset.sum_const, smul_eq_mul]
  have hFq_card : Fq_star.card = q - 1 := card_Fq_ne_zero (by omega) hcard
  have hSq_card : Sq.card = (q - 1) / 2 := by
    rw [hsum2, hFq_card] at hsum
    rcases hq_odd with ⟨r, hr⟩
    omega
  have hnsq_eq : Finset.univ.filter (fun a : F =>
      a ≠ 0 ∧ a ^ q = a ∧ ¬ ∃ t : F, t ^ q = t ∧ t ^ 2 = a) = Fq_star \ Sq := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Fq_star, Sq, Finset.mem_image]
    constructor
    · intro ⟨ha0, haq, hnot⟩
      refine ⟨⟨ha0, haq⟩, ?_⟩
      rintro ⟨t, ⟨_, htq⟩, ht2⟩
      exact hnot ⟨t, htq, ht2⟩
    · intro ⟨⟨ha0, haq⟩, hnot⟩
      refine ⟨ha0, haq, ?_⟩
      rintro ⟨t, htq, ht2⟩
      have ht0 : t ≠ 0 := by intro h0; rw [h0, zero_pow (by norm_num)] at ht2; exact ha0 ht2.symm
      exact hnot ⟨t, ⟨ht0, htq⟩, ht2⟩
  rw [hnsq_eq, Finset.card_sdiff_of_subset hsub, hFq_card, hSq_card]
  rcases hq_odd with ⟨r, hr⟩
  omega

theorem card_b_nonsquare_theta {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p m : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) (hm : 0 < m)
    (hcard : Fintype.card F = (p ^ m) ^ 2) :
    (Finset.univ.filter (fun b : F =>
      b ≠ 0 ∧
      (b ^ (p ^ m + 1) - 4) / b ^ (p ^ m + 1) ≠ 0 ∧
      ¬ ∃ t : F, t ^ (p ^ m) = t ∧ t ^ 2 = (b ^ (p ^ m + 1) - 4) / b ^ (p ^ m + 1))).card =
      ((p ^ m) ^ 2 - 1) / 2 := by
  set q := p ^ m with hq_def
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  haveI : CharP F p := charP_of_card_eq_pow (n := 2 * m) hp (by omega)
    (by rw [hcard, hq_def, ← pow_mul, mul_comm])
  have h2ne : (2 : F) ≠ 0 := podd_two_ne_zero hp hp_odd hm hcard
  have h4ne : (4 : F) ≠ 0 := by
    have : (4 : F) = (2 : F) * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2ne h2ne
  have hp3 : 3 ≤ p := by rcases hp_odd with ⟨t, ht⟩; have := hp.two_le; omega
  have hq3 : 3 ≤ q := le_trans hp3 (by simpa using Nat.pow_le_pow_right hp.pos hm)
  have hq_odd : Odd q := Odd.pow hp_odd
  have h4q : (4 : F) ^ q = 4 := by
    have hpow_nat : ∀ n : ℕ, (n : F) ^ q = (n : F) := by
      intro n; induction n with
      | zero => simp [show q ≠ 0 by omega]
      | succ t ih => rw [Nat.cast_succ, add_pow_char_pow, ih, one_pow]
    exact hpow_nat 4
  let A : Finset F := Finset.univ.filter (fun a : F =>
    a ≠ 0 ∧ a ^ q = a ∧ (a - 4) / a ≠ 0 ∧ ¬ ∃ t : F, t ^ q = t ∧ t ^ 2 = (a - 4) / a)
  let N : Finset F := Finset.univ.filter (fun θ : F =>
    θ ≠ 0 ∧ θ ^ q = θ ∧ ¬ ∃ t : F, t ^ q = t ∧ t ^ 2 = θ)
  have hA_card : A.card = N.card := by
    refine Finset.card_bij (fun a _ => (a - 4) / a) ?_ ?_ ?_
    · intro a ha
      have ⟨ha0, haq, hθ0, hnsq⟩ := (Finset.mem_filter.mp ha).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ0, ?_, hnsq⟩
      rw [div_pow, sub_pow_char_pow, haq, h4q]
    · intro a1 ha1 a2 ha2 heq
      have ha1_0 : a1 ≠ 0 := (Finset.mem_filter.mp ha1).2.1
      have ha2_0 : a2 ≠ 0 := (Finset.mem_filter.mp ha2).2.1
      have hcross : (a1 - 4) * a2 = (a2 - 4) * a1 := by
        field_simp [ha1_0, ha2_0] at heq
        linear_combination heq
      have h4diff : (4 : F) * (a1 - a2) = 0 := by linear_combination hcross
      exact sub_eq_zero.mp ((mul_eq_zero.mp h4diff).resolve_left h4ne)
    · intro θ hθ
      have ⟨hθ0, hθq, hnsq⟩ := (Finset.mem_filter.mp hθ).2
      have hθ_ne1 : 1 - θ ≠ 0 := by
        intro h0
        have hθ1 : θ = 1 := (sub_eq_zero.mp h0).symm
        exact hnsq ⟨1, one_pow q, by rw [hθ1, one_pow]⟩
      let a : F := 4 / (1 - θ)
      have ha0 : a ≠ 0 := div_ne_zero h4ne hθ_ne1
      have haq : a ^ q = a := by
        dsimp only [a]
        rw [div_pow, sub_pow_char_pow, h4q, one_pow, hθq]
      have hval : (a - 4) / a = θ := by
        dsimp only [a]
        field_simp [h4ne, hθ_ne1]
        ring
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0, haq, ?_, ?_⟩, hval⟩
      · rwa [hval]
      · rwa [hval]
  let B : Finset F := Finset.univ.filter (fun b : F =>
    b ≠ 0 ∧ (b ^ (q + 1) - 4) / b ^ (q + 1) ≠ 0 ∧
    ¬ ∃ t : F, t ^ q = t ∧ t ^ 2 = (b ^ (q + 1) - 4) / b ^ (q + 1))
  have hmaps : ∀ b ∈ B, b ^ (q + 1) ∈ A := by
    intro b hb
    have ⟨hb0, hθ0, hnsq⟩ := (Finset.mem_filter.mp hb).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pow_ne_zero _ hb0, norm_pow_q hcard b, hθ0, hnsq⟩
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun b : F => b ^ (q + 1)) (s := B) (t := A) hmaps
  have hfib : ∀ a ∈ A, (B.filter (fun b => b ^ (q + 1) = a)).card = q + 1 := by
    intro a ha
    have ⟨ha0, haq, hθ0, hnsq⟩ := (Finset.mem_filter.mp ha).2
    have hfilt : B.filter (fun b => b ^ (q + 1) = a) = Finset.univ.filter (fun b : F => b ^ (q + 1) = a) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B]
      constructor
      · exact And.right
      · intro hb_eq
        refine ⟨⟨?_, ?_, ?_⟩, hb_eq⟩
        · intro h0; rw [h0, zero_pow (by omega)] at hb_eq; exact ha0 hb_eq.symm
        · rwa [hb_eq]
        · rwa [hb_eq]
    rw [hfilt, card_norm_fiber (by omega) hcard ha0 haq]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hA_card] at hsum
  have hN_card : N.card = (q - 1) / 2 := card_nonsquares_Fq hp hp_odd hm hcard
  rw [hN_card] at hsum
  change B.card = (q ^ 2 - 1) / 2
  rw [hsum]
  rcases hq_odd with ⟨r, hr⟩
  have h1 : (2 * r + 1 - 1) / 2 = r := by omega
  have h2 : (2 * r + 1) ^ 2 - 1 = 2 * (r * (2 * r + 2)) := by
    zify [show 1 ≤ (2 * r + 1) ^ 2 by nlinarith]
    ring
  rw [hr, h1, h2, Nat.mul_div_right _ (by norm_num)]

theorem neg_three_isSquare_in_Fq_iff {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p m : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) (hm : 0 < m)
    (hcard : Fintype.card F = (p ^ m) ^ 2) :
    (p ^ m % 3 = 2 → ¬ ∃ t : F, t ^ (p ^ m) = t ∧ t ^ 2 = -3) ∧
    (p ^ m % 3 ≠ 2 → ∃ t : F, t ^ (p ^ m) = t ∧ t ^ 2 = -3) := by
  set q := p ^ m with hq_def
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  haveI : CharP F p := charP_of_card_eq_pow (n := 2 * m) hp (by omega)
    (by rw [hcard, hq_def, ← pow_mul, mul_comm])
  have hq2 : 2 ≤ q := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm
  let K : Subfield F :=
    { carrier := {x : F | x ^ q = x}
      mul_mem' := fun {a b} ha hb => by show (a * b) ^ q = a * b; rw [mul_pow, ha, hb]
      one_mem' := by show (1 : F) ^ q = 1; exact one_pow q
      add_mem' := fun {a b} ha hb => by show (a + b) ^ q = a + b; rw [add_pow_char_pow, ha, hb]
      zero_mem' := by show (0 : F) ^ q = 0; exact zero_pow (by omega)
      neg_mem' := fun {a} ha => by
        show (-a) ^ q = -a
        have hp_odd : Odd p := by rcases hp.eq_two_or_odd with rfl | hodd; omega; exact Nat.odd_iff.mpr hodd
        rw [Odd.neg_pow (Odd.pow hp_odd), ha]
      inv_mem' := fun {a} ha => by show a⁻¹ ^ q = a⁻¹; rw [inv_pow, ha] }
  have hK_card : Fintype.card K = q := by
    have hset : (Finset.univ.filter (fun x : F => x ^ q = x)) =
        insert 0 (Finset.univ.filter (fun x : F => x ≠ 0 ∧ x ^ q = x)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hx0 : x = 0
      · subst hx0; simp [zero_pow (by omega : q ≠ 0)]
      · simp [hx0]
    have hcard_f : (Finset.univ.filter (fun x : F => x ^ q = x)).card = q := by
      rw [hset, Finset.card_insert_of_notMem (by simp), card_Fq_ne_zero hq2 hcard]
      omega
    have hcard_K : Fintype.card K = (Finset.univ.filter (fun x : F => x ^ q = x)).card := by
      rw [Fintype.card_subtype]
      rfl
    rw [hcard_K, hcard_f]
  have hlem1 := prove_claim_1 p m hp hp3 hm K hK_card
  have hiff : IsSquare (-3 : K) ↔ ∃ t : F, t ^ q = t ∧ t ^ 2 = -3 := by
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨(t : F), t.2, ?_⟩
      have hval := congrArg (fun z : K => (z : F)) ht
      rw [sq]
      exact hval.symm
    · rintro ⟨t, htq, ht2⟩
      refine ⟨⟨t, htq⟩, ?_⟩
      ext
      rw [sq] at ht2
      exact ht2.symm
  rw [← hiff]
  exact hlem1

theorem podd_R_analysis {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p m k : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) (hm : 0 < m) (hk : 0 < k)
    (hcop : Nat.Coprime k (p ^ m + 1)) (hcard : Fintype.card F = (p ^ m) ^ 2)
    {b : F} (hb0 : b ≠ 0) :
    (b ^ (p ^ m + 1) = 4 →
      (Finset.univ.filter (fun y : F =>
        y ^ (p ^ m + 1) = 1 ∧ y ^ 2 + b * y + (b ^ (p ^ m - 1))⁻¹ = 0 ∧
        y ≠ 1 ∧ b ^ (p ^ m - 1) * y ≠ -1)).card = if b = 2 ∨ b = -2 then 0 else 1) ∧
    ((b ^ (p ^ m + 1) - 4) / b ^ (p ^ m + 1) ≠ 0 →
      (¬ ∃ t : F, t ^ (p ^ m) = t ∧ t ^ 2 = (b ^ (p ^ m + 1) - 4) / b ^ (p ^ m + 1)) →
      (Finset.univ.filter (fun y : F =>
        y ^ (p ^ m + 1) = 1 ∧ y ^ 2 + b * y + (b ^ (p ^ m - 1))⁻¹ = 0 ∧
        y ≠ 1 ∧ b ^ (p ^ m - 1) * y ≠ -1)).card = 1 ∨
      (Finset.univ.filter (fun y : F =>
        y ^ (p ^ m + 1) = 1 ∧ y ^ 2 + b * y + (b ^ (p ^ m - 1))⁻¹ = 0 ∧
        y ≠ 1 ∧ b ^ (p ^ m - 1) * y ≠ -1)).card = 2) ∧
    ((b ^ (p ^ m + 1) - 4) / b ^ (p ^ m + 1) ≠ 0 →
      (∃ t : F, t ^ (p ^ m) = t ∧ t ^ 2 = (b ^ (p ^ m + 1) - 4) / b ^ (p ^ m + 1)) →
      (Finset.univ.filter (fun y : F =>
        y ^ (p ^ m + 1) = 1 ∧ y ^ 2 + b * y + (b ^ (p ^ m - 1))⁻¹ = 0 ∧
        y ≠ 1 ∧ b ^ (p ^ m - 1) * y ≠ -1)).card = 0) := by
  set q := p ^ m with hq_def
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  haveI : CharP F p := charP_of_card_eq_pow (n := 2 * m) hp (by omega)
    (by rw [hcard, hq_def, ← pow_mul, mul_comm])
  have h2ne : (2 : F) ≠ 0 := podd_two_ne_zero hp hp_odd hm hcard
  have h4ne : (4 : F) ≠ 0 := by
    have : (4 : F) = (2 : F) * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2ne h2ne
  have hp3 : 3 ≤ p := by rcases hp_odd with ⟨t, ht⟩; have := hp.two_le; omega
  have hq3 : 3 ≤ q := le_trans hp3 (by simpa using Nat.pow_le_pow_right hp.pos hm)
  have hq_odd : Odd q := Odd.pow hp_odd
  have hbq1_ne : b ^ (q + 1) ≠ 0 := pow_ne_zero _ hb0
  have hbq_1_ne : b ^ (q - 1) ≠ 0 := pow_ne_zero _ hb0
  set θ : F := (b ^ (q + 1) - 4) / b ^ (q + 1) with hθ_def
  let Q := Finset.univ.filter (fun y : F => y ^ (q + 1) = 1 ∧ y ^ 2 + b * y + (b ^ (q - 1))⁻¹ = 0)
  let R := Finset.univ.filter (fun y : F =>
    y ^ (q + 1) = 1 ∧ y ^ 2 + b * y + (b ^ (q - 1))⁻¹ = 0 ∧ y ≠ 1 ∧ b ^ (q - 1) * y ≠ -1)
  have hlem3 := prove_claim_3 p m hp hp_odd hm F hcard b hb0
  dsimp only at hlem3
  have hpow_rel : b ^ (q + 1) = b ^ 2 * b ^ (q - 1) := by rw [← pow_add]; congr 1; omega
  refine ⟨?_, ?_, ?_⟩
  · intro hbq4
    have hinv_eq : (b ^ (q - 1))⁻¹ = b ^ 2 / 4 := by
      have h1 : b ^ 2 * b ^ (q - 1) = 4 := hpow_rel.symm.trans hbq4
      field_simp [hbq_1_ne, h4ne]
      linear_combination -h1
    have hquad_iff : ∀ y : F, y ^ 2 + b * y + (b ^ (q - 1))⁻¹ = 0 ↔ y = -b / 2 := by
      intro y
      rw [hinv_eq]
      have hfac : y ^ 2 + b * y + b ^ 2 / 4 = (y - (-b / 2)) ^ 2 := by
        field_simp [h2ne, h4ne]; ring
      rw [hfac, sq_eq_zero_iff, sub_eq_zero]
    have hneg_b2_U : (-b / 2) ^ (q + 1) = 1 := by
      have hev : Even (q + 1) := by rcases hq_odd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
      have h2q : (2 : F) ^ q = 2 := by
        have hpow_nat : ∀ n : ℕ, (n : F) ^ q = (n : F) := by
          intro n; induction n with
          | zero => simp [show q ≠ 0 by omega]
          | succ t ih => rw [Nat.cast_succ, add_pow_char_pow, ih, one_pow]
        exact hpow_nat 2
      have h2q1 : (2 : F) ^ (q + 1) = 4 := by rw [pow_succ, h2q]; norm_num
      rw [div_pow, Even.neg_pow hev, hbq4, h2q1, div_self h4ne]
    have hcond1 : (-b / 2) = 1 ↔ b = -2 := by
      constructor
      · intro h1
        have := congrArg (fun z => z * 2) h1
        rw [div_mul_cancel₀ _ h2ne] at this
        linear_combination -this
      · intro hb2; rw [hb2]; field_simp [h2ne]
    have hcond2 : b ^ (q - 1) * (-b / 2) = -1 ↔ b = 2 := by
      have hprod : b ^ (q - 1) * (-b / 2) = -2 / b := by
        have h1 : b ^ 2 * b ^ (q - 1) = 4 := hpow_rel.symm.trans hbq4
        field_simp [hb0, h2ne]
        linear_combination -h1
      rw [hprod]
      constructor
      · intro h1
        have := congrArg (fun z => z * b) h1
        rw [div_mul_cancel₀ _ hb0] at this
        linear_combination this
      · intro hb2; rw [hb2]; field_simp [h2ne]
    split_ifs with hpm2
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _ ⟨_, hq0, hy1, hby⟩
      rw [hquad_iff] at hq0
      subst hq0
      rcases hpm2 with hb2 | hbm2
      · exact hby (hcond2.mpr hb2)
      · exact hy1 (hcond1.mpr hbm2)
    · push_neg at hpm2
      have hset : R = {-b / 2} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, R, hquad_iff]
        constructor
        · exact fun ⟨_, hy, _, _⟩ => hy
        · rintro rfl
          exact ⟨hneg_b2_U, rfl, mt hcond1.mp hpm2.2, mt hcond2.mp hpm2.1⟩
      change R.card = 1
      rw [hset, Finset.card_singleton]
  · intro hθ0 hnsq
    have hQ2 : Q.card = 2 := hlem3.mpr ⟨hθ0, hnsq⟩
    obtain ⟨y1, y2, hy12, hQeq⟩ := Finset.card_eq_two.mp hQ2
    have hy1_mem : y1 ∈ Q := hQeq ▸ Finset.mem_insert_self _ _
    have hy2_mem : y2 ∈ Q := hQeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hy1_q := (Finset.mem_filter.mp hy1_mem).2.2
    have hy2_q := (Finset.mem_filter.mp hy2_mem).2.2
    have hvieta_prod : y1 * y2 = (b ^ (q - 1))⁻¹ := by
      have hsum : y1 + y2 = -b := by
        have hdiff : (y1 - y2) * (y1 + y2 + b) = 0 := by linear_combination hy1_q - hy2_q
        have hsum0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hy12)
        linear_combination hsum0
      linear_combination -hy1_q + y1 * hsum
    have hRsub : R ⊆ Q := by
      intro y hy
      have h := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.1⟩
    have hRle : R.card ≤ 2 := (Finset.card_le_card hRsub).trans (le_of_eq hQ2)
    have hRpos : 0 < R.card := by
      by_contra h0
      have hR0 : R.card = 0 := by omega
      have hnot_in : ∀ y ∈ Q, y = 1 ∨ b ^ (q - 1) * y = -1 := by
        intro y hy
        by_contra hnot
        push_neg at hnot
        have hy' := (Finset.mem_filter.mp hy).2
        have hmem : y ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'.1, hy'.2, hnot.1, hnot.2⟩
        have := Finset.card_pos.mpr ⟨y, hmem⟩
        omega
      have h1 := hnot_in y1 hy1_mem
      have h2 := hnot_in y2 hy2_mem
      rcases h1 with rfl | hb1 <;> rcases h2 with rfl | hb2
      · exact hy12 rfl
      · rw [one_mul] at hvieta_prod
        rw [hvieta_prod, mul_inv_cancel₀ hbq_1_ne] at hb2
        have : (2 : F) = 0 := by linear_combination hb2
        exact h2ne this
      · rw [mul_one] at hvieta_prod
        rw [hvieta_prod, mul_inv_cancel₀ hbq_1_ne] at hb1
        have : (2 : F) = 0 := by linear_combination hb1
        exact h2ne this
      · have hy_eq : y1 = y2 := mul_left_cancel₀ hbq_1_ne (hb1.trans hb2.symm)
        exact hy12 hy_eq
    change R.card = 1 ∨ R.card = 2
    omega
  · intro hθ0 hsq
    have hQne2 : Q.card ≠ 2 := by
      intro h2
      exact (hlem3.mp h2).2 hsq
    have hQ0 : Q = ∅ := by
      by_contra hne
      obtain ⟨y1, hy1⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have ⟨hy1U, hy1q⟩ := (Finset.mem_filter.mp hy1).2
      have hy1_0 : y1 ≠ 0 := by intro h0; rw [h0, zero_pow (by omega)] at hy1q; exact inv_ne_zero hbq_1_ne (by simpa using hy1q)
      let y2 : F := (b ^ (q - 1))⁻¹ / y1
      have hy2U : y2 ^ (q + 1) = 1 := by
        dsimp only [y2]
        rw [div_pow, inv_pow, unit_pow_q_add_one (by omega) hcard hb0, inv_one, hy1U, div_one]
      have hy2q : y2 ^ 2 + b * y2 + (b ^ (q - 1))⁻¹ = 0 := by
        dsimp only [y2]
        have h1 : ((b ^ (q - 1))⁻¹ / y1) ^ 2 + b * ((b ^ (q - 1))⁻¹ / y1) + (b ^ (q - 1))⁻¹ =
            (b ^ (q - 1))⁻¹ * (y1 ^ 2 + b * y1 + (b ^ (q - 1))⁻¹) / y1 ^ 2 := by
          field_simp [hbq_1_ne, hy1_0]
          ring
        rw [h1, hy1q, mul_zero, zero_div]
      have hy12 : y1 ≠ y2 := by
        intro heq
        have hsq_y1 : y1 ^ 2 = (b ^ (q - 1))⁻¹ := by
          dsimp only [y2] at heq
          have := congrArg (fun z => z * y1) heq
          rw [div_mul_cancel₀ _ hy1_0, ← sq] at this
          exact this
        have hby1 : b * y1 = -2 * (b ^ (q - 1))⁻¹ := by linear_combination hy1q - hsq_y1
        have hbq4 : b ^ (q + 1) = 4 := by
          have hsq_by : (b * y1) ^ 2 = 4 * ((b ^ (q - 1))⁻¹) ^ 2 := by
            rw [hby1]; ring
          rw [mul_pow, hsq_y1] at hsq_by
          have h1 : b ^ 2 = 4 * (b ^ (q - 1))⁻¹ := by
            have hinv0 : (b ^ (q - 1))⁻¹ ≠ 0 := inv_ne_zero hbq_1_ne
            have h2 : b ^ 2 * (b ^ (q - 1))⁻¹ = (4 * (b ^ (q - 1))⁻¹) * (b ^ (q - 1))⁻¹ := by
              linear_combination hsq_by
            exact mul_right_cancel₀ hinv0 h2
          rw [hpow_rel, h1, mul_assoc, inv_mul_cancel₀ hbq_1_ne, mul_one]
        apply hθ0
        rw [hθ_def, hbq4, sub_self, zero_div]
      have hQeq : Q = {y1, y2} := by
        ext y
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hy
          have hyq := (Finset.mem_filter.mp hy).2.2
          have hsum_y : y1 + y2 = -b := by
            dsimp only [y2]
            have h1 : (y1 + (b ^ (q - 1))⁻¹ / y1 + b) * y1 = y1 ^ 2 + b * y1 + (b ^ (q - 1))⁻¹ := by
              field_simp [hy1_0]; ring
            have h2 : (y1 + (b ^ (q - 1))⁻¹ / y1 + b) * y1 = 0 := by rw [h1, hy1q]
            have h3 := (mul_eq_zero.mp h2).resolve_right hy1_0
            linear_combination h3
          have hprod_y : y1 * y2 = (b ^ (q - 1))⁻¹ := by
            dsimp only [y2]; exact mul_div_cancel₀ _ hy1_0
          have hfac : (y - y1) * (y - y2) = 0 := by
            calc (y - y1) * (y - y2) = y ^ 2 - (y1 + y2) * y + y1 * y2 := by ring
              _ = y ^ 2 + b * y + (b ^ (q - 1))⁻¹ := by rw [hsum_y, hprod_y]; ring
              _ = 0 := hyq
          rcases mul_eq_zero.mp hfac with h1 | h2
          · left; exact sub_eq_zero.mp h1
          · right; exact sub_eq_zero.mp h2
        · rintro (rfl | rfl)
          · exact hy1
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy2U, hy2q⟩
      exact hQne2 (by rw [hQeq, Finset.card_pair hy12])
    have hRsub : R ⊆ Q := by
      intro y hy
      have h := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.1⟩
    rw [hQ0, Finset.subset_empty] at hRsub
    change R.card = 0
    rw [hRsub, Finset.card_empty]

theorem podd_pm1_and_Omega2 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p m k : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) (hm : 0 < m) (hk : 0 < k)
    (hcop : Nat.Coprime k (p ^ m + 1)) (hcard : Fintype.card F = (p ^ m) ^ 2) :
    let q := p ^ m
    let Ω2 := Finset.univ.filter (fun c : F => c ≠ 0 ∧ c ≠ 1 ∧ c ≠ -1 ∧ deltaF k q c = 2)
    (q % 3 ≠ 2 → deltaF k q (1 : F) = 1 ∧ deltaF k q (-1 : F) = 1 ∧
      Ω2.card = (q ^ 2 - 1) / 2 - 2 * (q - 1)) ∧
    (q % 3 = 2 → ∀ w : F, IsPrimitiveRoot w 3 →
      Finset.univ.filter (fun x : F => (x + 1) ^ (k * (q - 1)) - x ^ (k * (q - 1)) = 1) = {0, -w, -w ^ 2} ∧
      Finset.univ.filter (fun x : F => (x + 1) ^ (k * (q - 1)) - x ^ (k * (q - 1)) = -1) = {-1, w - 1, w ^ 2 - 1} ∧
      deltaF k q (1 : F) = 3 ∧ deltaF k q (-1 : F) = 3 ∧
      Ω2.card = (q ^ 2 - 1) / 2 - 2 * q) := by
  dsimp only
  set q := p ^ m with hq_def
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  haveI : CharP F p := charP_of_card_eq_pow (n := 2 * m) hp (by omega)
    (by rw [hcard, hq_def, ← pow_mul, mul_comm])
  have h2ne : (2 : F) ≠ 0 := podd_two_ne_zero hp hp_odd hm hcard
  have hp3 : 3 ≤ p := by rcases hp_odd with ⟨t, ht⟩; have := hp.two_le; omega
  have hq3 : 3 ≤ q := le_trans hp3 (by simpa using Nat.pow_le_pow_right hp.pos hm)
  have hq_odd : Odd q := Odd.pow hp_odd
  have hk_odd : Odd k := odd_of_coprime_even hq_odd hcop
  have hd_pos : 0 < k * (q - 1) := Nat.mul_pos hk (by omega)
  have hq1_even : Even (q - 1) := by rcases hq_odd with ⟨t, ht⟩; exact ⟨t, by omega⟩
  have hneg1_pow : (-1 : F) ^ (k * (q - 1)) = 1 := by
    rw [mul_comm, pow_mul, Even.neg_pow hq1_even, one_pow, one_pow]
  have h1ne_neg1 : (1 : F) ≠ -1 := by
    intro h1; exact h2ne (by linear_combination h1)
  let D1 : F → F := fun x => (x + 1) ^ (k * (q - 1)) - x ^ (k * (q - 1))
  let Ω2 : Finset F := Finset.univ.filter (fun c : F => c ≠ 0 ∧ c ≠ 1 ∧ c ≠ -1 ∧ deltaF k q c = 2)
  let Ω1 : Finset F := Finset.univ.filter (fun c : F => c ≠ 0 ∧ c ≠ 1 ∧ c ≠ -1 ∧ deltaF k q c = 1)
  have hdelta_eq_R : ∀ c : F, c ≠ 0 → c ≠ 1 → c ≠ -1 →
      deltaF k q c = (Finset.univ.filter (fun y : F =>
        y ^ (q + 1) = 1 ∧ y ^ 2 + c * y + (c ^ (q - 1))⁻¹ = 0 ∧
        y ≠ 1 ∧ c ^ (q - 1) * y ≠ -1)).card := by
    intro c hc0 hc1 hcm1
    rw [← deltaF_podd_card_ne_01 hp hp_odd hm hk hcop hcard hc0]
    unfold deltaF
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hdx
      refine ⟨?_, ?_, hdx⟩
      · intro h0; rw [h0, zero_add, one_pow, zero_pow hd_pos.ne', sub_zero] at hdx; exact hc1 hdx.symm
      · intro h1; rw [h1, neg_add_cancel, zero_pow hd_pos.ne', hneg1_pow, zero_sub] at hdx; exact hcm1 hdx.symm
    · exact fun ⟨_, _, hdx⟩ => hdx
  have hdelta_1_eq : deltaF k q (1 : F) = 1 + (Finset.univ.filter (fun y : F =>
      y ^ (q + 1) = 1 ∧ y ^ 2 + 1 * y + ((1 : F) ^ (q - 1))⁻¹ = 0 ∧
      y ≠ 1 ∧ (1 : F) ^ (q - 1) * y ≠ -1)).card := by
    rw [← deltaF_podd_card_ne_01 hp hp_odd hm hk hcop hcard one_ne_zero]
    unfold deltaF
    have hset : Finset.univ.filter (fun x : F => (x + 1) ^ (k * (q - 1)) - x ^ (k * (q - 1)) = 1) =
        insert 0 (Finset.univ.filter (fun x : F => x ≠ 0 ∧ x ≠ -1 ∧
          (x + 1) ^ (k * (q - 1)) - x ^ (k * (q - 1)) = 1)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hdx
        by_cases hx0 : x = 0
        · left; exact hx0
        · right
          refine ⟨hx0, ?_, hdx⟩
          intro hm1
          rw [hm1, neg_add_cancel, zero_pow hd_pos.ne', hneg1_pow, zero_sub] at hdx
          exact h1ne_neg1 hdx.symm
      · rintro (rfl | ⟨_, _, hdx⟩)
        · rw [zero_add, one_pow, zero_pow hd_pos.ne', sub_zero]
        · exact hdx
    rw [hset, Finset.card_insert_of_notMem (by simp), add_comm]
  have hsum_delta : ∑ c : F, deltaF k q c = q ^ 2 := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := D1) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, hcard] at hfib
    exact hfib.symm
  have hdelta_le2 : ∀ c : F, c ≠ 0 → c ≠ 1 → c ≠ -1 → deltaF k q c ≤ 2 := by
    intro c hc0 hc1 hcm1
    rw [hdelta_eq_R c hc0 hc1 hcm1]
    have hR := podd_R_analysis hp hp_odd hm hk hcop hcard hc0
    rw [← hq_def] at hR
    by_cases h4 : c ^ (q + 1) = 4
    · have := hR.1 h4; split_ifs at this <;> omega
    · have hθ0 : (c ^ (q + 1) - 4) / c ^ (q + 1) ≠ 0 :=
        div_ne_zero (sub_ne_zero.mpr h4) (pow_ne_zero _ hc0)
      by_cases hsq : ∃ t : F, t ^ q = t ∧ t ^ 2 = (c ^ (q + 1) - 4) / c ^ (q + 1)
      · have := hR.2.2 hθ0 hsq; omega
      · have := hR.2.1 hθ0 hsq; omega
  have hsum_split : q ^ 2 = (q - 2) + 2 * deltaF k q (1 : F) + Ω1.card + 2 * Ω2.card := by
    have h0mem : (0 : F) ∈ Finset.univ := Finset.mem_univ _
    have h1mem : (1 : F) ∈ Finset.univ.erase (0 : F) := Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩
    have hm1mem : (-1 : F) ∈ (Finset.univ.erase (0 : F)).erase 1 :=
      Finset.mem_erase.mpr ⟨h1ne_neg1.symm, Finset.mem_erase.mpr ⟨neg_ne_zero.mpr one_ne_zero, Finset.mem_univ _⟩⟩
    let Rest := ((Finset.univ.erase (0 : F)).erase 1).erase (-1)
    have h1 : ∑ c : F, deltaF k q c = deltaF k q (0 : F) + deltaF k q (1 : F) + deltaF k q (-1 : F) +
        ∑ c ∈ Rest, deltaF k q c := by
      rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h1mem, ← Finset.add_sum_erase _ _ hm1mem]
      ring
    have hdisj : Disjoint Ω1 Ω2 := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      have h1' := (Finset.mem_filter.mp hc1).2.2.2.2
      have h2' := (Finset.mem_filter.mp hc2).2.2.2.2
      omega
    have hsub : Ω1 ∪ Ω2 ⊆ Rest := by
      intro c hc
      simp only [Rest, Finset.mem_erase, Finset.mem_univ, and_true]
      rcases Finset.mem_union.mp hc with h1' | h2'
      · have h := (Finset.mem_filter.mp h1').2; exact ⟨h.2.2.1, h.2.1, h.1⟩
      · have h := (Finset.mem_filter.mp h2').2; exact ⟨h.2.2.1, h.2.1, h.1⟩
    have hrest_sum : ∑ c ∈ Rest, deltaF k q c = Ω1.card + 2 * Ω2.card := by
      have hsub_eq : ∑ c ∈ Rest, deltaF k q c = ∑ c ∈ Ω1 ∪ Ω2, deltaF k q c := by
        refine (Finset.sum_subset hsub ?_).symm
        intro c hc hcnot
        simp only [Rest, Finset.mem_erase, Finset.mem_univ, and_true] at hc
        have hle := hdelta_le2 c hc.2.2 hc.2.1 hc.1
        have hne1 : deltaF k q c ≠ 1 := fun h1' =>
          hcnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2.2, hc.2.1, hc.1, h1'⟩))
        have hne2 : deltaF k q c ≠ 2 := fun h2' =>
          hcnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2.2, hc.2.1, hc.1, h2'⟩))
        omega
      rw [hsub_eq, Finset.sum_union hdisj]
      have hs1 : ∑ c ∈ Ω1, deltaF k q c = Ω1.card := by
        calc ∑ c ∈ Ω1, deltaF k q c = ∑ _c ∈ Ω1, 1 := Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2.2.2.2)
          _ = Ω1.card := by simp
      have hs2 : ∑ c ∈ Ω2, deltaF k q c = 2 * Ω2.card := by
        calc ∑ c ∈ Ω2, deltaF k q c = ∑ _c ∈ Ω2, 2 := Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2.2.2.2)
          _ = 2 * Ω2.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hs1, hs2]
    have hz0 := (deltaF_podd_zero hp hp_odd hm hk hcop hcard).2
    have hneg1 := deltaF_podd_neg (F := F) (k := k) (m := m) hp_odd (1 : F)
    rw [← hq_def] at hz0 hneg1
    rw [h1, hz0, hneg1, hrest_sum] at hsum_delta
    omega
  -- Count Ω1 ∪ Ω2 = {c ∉ {0, 1, -1} | deltaF k q c > 0}
  let P4 : Finset F := Finset.univ.filter (fun c : F => c ≠ 0 ∧ c ≠ 1 ∧ c ≠ -1 ∧ c ^ (q + 1) = 4 ∧ c ≠ 2 ∧ c ≠ -2)
  let PN : Finset F := Finset.univ.filter (fun c : F => c ≠ 0 ∧ c ≠ 1 ∧ c ≠ -1 ∧
    (c ^ (q + 1) - 4) / c ^ (q + 1) ≠ 0 ∧ ¬ ∃ t : F, t ^ q = t ∧ t ^ 2 = (c ^ (q + 1) - 4) / c ^ (q + 1))
  have hU_eq : Ω1 ∪ Ω2 = P4 ∪ PN := by
    ext c
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Ω1, Ω2, P4, PN]
    constructor
    · rintro (⟨hc0, hc1, hcm1, h1⟩ | ⟨hc0, hc1, hcm1, h2⟩)
      · have hpos : 0 < deltaF k q c := by omega
        rw [hdelta_eq_R c hc0 hc1 hcm1] at hpos
        have hR := podd_R_analysis hp hp_odd hm hk hcop hcard hc0
        rw [← hq_def] at hR
        by_cases h4 : c ^ (q + 1) = 4
        · left
          have hrc := hR.1 h4
          have hne2 : c ≠ 2 ∧ c ≠ -2 := by
            by_contra hnot
            have : c = 2 ∨ c = -2 := by tauto
            rw [if_pos this] at hrc; omega
          exact ⟨hc0, hc1, hcm1, h4, hne2.1, hne2.2⟩
        · right
          have hθ0 : (c ^ (q + 1) - 4) / c ^ (q + 1) ≠ 0 := div_ne_zero (sub_ne_zero.mpr h4) (pow_ne_zero _ hc0)
          refine ⟨hc0, hc1, hcm1, hθ0, ?_⟩
          intro hsq
          have := hR.2.2 hθ0 hsq
          omega
      · have hpos : 0 < deltaF k q c := by omega
        rw [hdelta_eq_R c hc0 hc1 hcm1] at hpos
        have hR := podd_R_analysis hp hp_odd hm hk hcop hcard hc0
        rw [← hq_def] at hR
        by_cases h4 : c ^ (q + 1) = 4
        · exfalso
          have hrc := hR.1 h4
          rw [hdelta_eq_R c hc0 hc1 hcm1] at h2
          split_ifs at hrc <;> omega
        · right
          have hθ0 : (c ^ (q + 1) - 4) / c ^ (q + 1) ≠ 0 := div_ne_zero (sub_ne_zero.mpr h4) (pow_ne_zero _ hc0)
          refine ⟨hc0, hc1, hcm1, hθ0, ?_⟩
          intro hsq
          have := hR.2.2 hθ0 hsq
          omega
    · rintro (⟨hc0, hc1, hcm1, h4, hc2, hcm2⟩ | ⟨hc0, hc1, hcm1, hθ0, hnsq⟩)
      · left
        have hR := podd_R_analysis hp hp_odd hm hk hcop hcard hc0
        rw [← hq_def] at hR
        refine ⟨hc0, hc1, hcm1, ?_⟩
        rw [hdelta_eq_R c hc0 hc1 hcm1, hR.1 h4, if_neg (by tauto)]
      · have hR := podd_R_analysis hp hp_odd hm hk hcop hcard hc0
        rw [← hq_def] at hR
        rcases hR.2.1 hθ0 hnsq with h1 | h2
        · left; exact ⟨hc0, hc1, hcm1, (hdelta_eq_R c hc0 hc1 hcm1).trans h1⟩
        · right; exact ⟨hc0, hc1, hcm1, (hdelta_eq_R c hc0 hc1 hcm1).trans h2⟩
  have hP4N_disj : Disjoint P4 PN := by
    rw [Finset.disjoint_left]
    intro c hc4 hcN
    have h4 := (Finset.mem_filter.mp hc4).2.2.2.2.1
    have hθ0 := (Finset.mem_filter.mp hcN).2.2.2.2.1
    apply hθ0
    rw [h4, sub_self, zero_div]
  have hP4_card : P4.card = q - 1 := by
    have h4ne : (4 : F) ≠ 0 := by
      have : (4 : F) = (2 : F) * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2ne h2ne
    have h4q : (4 : F) ^ q = 4 := by
      have hpow_nat : ∀ n : ℕ, (n : F) ^ q = (n : F) := by
        intro n; induction n with
        | zero => simp [show q ≠ 0 by omega]
        | succ t ih => rw [Nat.cast_succ, add_pow_char_pow, ih, one_pow]
      exact hpow_nat 4
    have h2q : (2 : F) ^ q = 2 := by
      have hpow_nat : ∀ n : ℕ, (n : F) ^ q = (n : F) := by
        intro n; induction n with
        | zero => simp [show q ≠ 0 by omega]
        | succ t ih => rw [Nat.cast_succ, add_pow_char_pow, ih, one_pow]
      exact hpow_nat 2
    have h2_q1 : (2 : F) ^ (q + 1) = 4 := by rw [pow_succ, h2q]; norm_num
    have hm2_q1 : (-2 : F) ^ (q + 1) = 4 := by
      have hev : Even (q + 1) := by rcases hq_odd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
      rw [Even.neg_pow hev, h2_q1]
    have h2_ne_m2 : (2 : F) ≠ -2 := by intro h; exact h4ne (by linear_combination h)
    have hset : P4 = ((Finset.univ.filter (fun c : F => c ^ (q + 1) = 4)).erase 2).erase (-2) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, P4]
      constructor
      · intro ⟨_, _, _, h4, hc2, hcm2⟩; exact ⟨hcm2, hc2, h4⟩
      · intro ⟨hcm2, hc2, h4⟩
        have hc0 : c ≠ 0 := by intro h0; rw [h0, zero_pow (by omega)] at h4; exact h4ne h4.symm
        have hc1 : c ≠ 1 := by
          intro h1; rw [h1, one_pow] at h4
          have h30 : (3 : F) = 0 := by linear_combination -h4
          exact hcm2 (by linear_combination h1 + h30)
        have hcm1 : c ≠ -1 := by
          intro hm1
          have hev : Even (q + 1) := by rcases hq_odd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
          rw [hm1, Even.neg_pow hev, one_pow] at h4
          have h30 : (3 : F) = 0 := by linear_combination -h4
          exact hc2 (by linear_combination hm1 - h30)
        exact ⟨hc0, hc1, hcm1, h4, hc2, hcm2⟩
    have h2mem : (2 : F) ∈ Finset.univ.filter (fun c : F => c ^ (q + 1) = 4) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2_q1⟩
    have hm2mem : (-2 : F) ∈ (Finset.univ.filter (fun c : F => c ^ (q + 1) = 4)).erase 2 :=
      Finset.mem_erase.mpr ⟨h2_ne_m2.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm2_q1⟩⟩
    rw [hset, Finset.card_erase_of_mem hm2mem, Finset.card_erase_of_mem h2mem,
      card_norm_fiber (by omega) hcard h4ne h4q]
    omega
  have hΩ_disj : Disjoint Ω1 Ω2 := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    have h1' := (Finset.mem_filter.mp hc1).2.2.2.2
    have h2' := (Finset.mem_filter.mp hc2).2.2.2.2
    omega
  have hcard_sum : Ω1.card + Ω2.card = (q - 1) + PN.card := by
    have h1 := congrArg Finset.card hU_eq
    rw [Finset.card_union_of_disjoint hΩ_disj, Finset.card_union_of_disjoint hP4N_disj, hP4_card] at h1
    exact h1
  let PN_all : Finset F := Finset.univ.filter (fun c : F => c ≠ 0 ∧
    (c ^ (q + 1) - 4) / c ^ (q + 1) ≠ 0 ∧ ¬ ∃ t : F, t ^ q = t ∧ t ^ 2 = (c ^ (q + 1) - 4) / c ^ (q + 1))
  have hPN_all_card : PN_all.card = (q ^ 2 - 1) / 2 := card_b_nonsquare_theta hp hp_odd hm hcard
  have h1_theta : ((1 : F) ^ (q + 1) - 4) / (1 : F) ^ (q + 1) = -3 := by simp; ring
  have hm1_theta : ((-1 : F) ^ (q + 1) - 4) / (-1 : F) ^ (q + 1) = -3 := by
    have hev : Even (q + 1) := by rcases hq_odd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
    rw [Even.neg_pow hev]; simp; ring
  constructor
  · intro hne2
    have h1_not_PN : (1 : F) ∉ PN_all ∧ (-1 : F) ∉ PN_all := by
      by_cases hp3_eq : p = 3
      · have h30 : (3 : F) = 0 := by subst hp3_eq; exact CharP.cast_eq_zero F 3
        have hm30 : (-3 : F) = 0 := by linear_combination -h30
        constructor <;> intro hmem <;> have hθ := (Finset.mem_filter.mp hmem).2.2.1
        · rw [h1_theta] at hθ; exact hθ hm30
        · rw [hm1_theta] at hθ; exact hθ hm30
      · have hsq3 := (neg_three_isSquare_in_Fq_iff hp (by omega) hm hcard).2 hne2
        constructor <;> intro hmem <;> have hnsq := (Finset.mem_filter.mp hmem).2.2.2
        · rw [h1_theta] at hnsq; exact hnsq hsq3
        · rw [hm1_theta] at hnsq; exact hnsq hsq3
    have hPN_eq : PN = PN_all := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, PN, PN_all]
      constructor
      · exact fun ⟨hc0, _, _, hθ0, hnsq⟩ => ⟨hc0, hθ0, hnsq⟩
      · intro ⟨hc0, hθ0, hnsq⟩
        have hc_in : c ∈ PN_all := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0, hθ0, hnsq⟩
        exact ⟨hc0, fun h1 => h1_not_PN.1 (h1 ▸ hc_in), fun hm1 => h1_not_PN.2 (hm1 ▸ hc_in), hθ0, hnsq⟩
    have hR1_0 : (Finset.univ.filter (fun y : F =>
        y ^ (q + 1) = 1 ∧ y ^ 2 + 1 * y + ((1 : F) ^ (q - 1))⁻¹ = 0 ∧
        y ≠ 1 ∧ (1 : F) ^ (q - 1) * y ≠ -1)).card = 0 := by
      have hR := podd_R_analysis hp hp_odd hm hk hcop hcard (one_ne_zero : (1 : F) ≠ 0)
      rw [← hq_def] at hR
      by_cases hp3_eq : p = 3
      · have h30 : (3 : F) = 0 := by subst hp3_eq; exact CharP.cast_eq_zero F 3
        have h4 : (1 : F) ^ (q + 1) = 4 := by rw [one_pow]; linear_combination -h30
        have hm2 : (1 : F) = -2 := by linear_combination h30
        rw [hR.1 h4, if_pos (Or.inr hm2)]
      · have h3ne : (3 : F) ≠ 0 := by
          intro h0
          have hdvd : p ∣ 3 := (CharP.cast_eq_zero_iff F p 3).mp h0
          have := (Nat.prime_three.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one
          exact hp3_eq this
        have hθ0 : ((1 : F) ^ (q + 1) - 4) / (1 : F) ^ (q + 1) ≠ 0 := by
          rw [h1_theta]; exact neg_ne_zero.mpr h3ne
        have hsq3 := (neg_three_isSquare_in_Fq_iff hp (by omega) hm hcard).2 hne2
        exact hR.2.2 hθ0 (by rw [h1_theta]; exact hsq3)
    have hδ1 : deltaF k q (1 : F) = 1 := by rw [hdelta_1_eq, hR1_0]
    have hδm1 : deltaF k q (-1 : F) = 1 := by rw [deltaF_podd_neg hp_odd, hδ1]
    refine ⟨hδ1, hδm1, ?_⟩
    rw [hPN_eq, hPN_all_card] at hcard_sum
    rw [hδ1] at hsum_split
    have hq2_odd : q ^ 2 - 1 = 2 * ((q ^ 2 - 1) / 2) := by
      have hq2_o : Odd (q ^ 2) := Odd.pow hq_odd
      rcases hq2_o with ⟨r, hr⟩; omega
    change Ω2.card = (q ^ 2 - 1) / 2 - 2 * (q - 1)
    omega
  · intro hq3_2 w hw
    have hp_ne3 : p ≠ 3 := by
      intro hp3'; subst hp3'
      have h3dvd : 3 ∣ 3 ^ m := dvd_pow_self 3 hm.ne'
      omega
    have h3ne : (3 : F) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 3 := (CharP.cast_eq_zero_iff F p 3).mp h0
      have := (Nat.prime_three.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one
      exact hp_ne3 this
    have hnsq3 := (neg_three_isSquare_in_Fq_iff hp (by omega) hm hcard).1 hq3_2
    have h1_in : (1 : F) ∈ PN_all := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_ne_zero, ?_, ?_⟩
      · rw [h1_theta]; exact neg_ne_zero.mpr h3ne
      · rw [h1_theta]; exact hnsq3
    have hm1_in : (-1 : F) ∈ PN_all := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, neg_ne_zero.mpr one_ne_zero, ?_, ?_⟩
      · rw [hm1_theta]; exact neg_ne_zero.mpr h3ne
      · rw [hm1_theta]; exact hnsq3
    have hPN_eq : PN = (PN_all.erase 1).erase (-1) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, PN, PN_all]
      tauto
    have hPN_card : PN.card = (q ^ 2 - 1) / 2 - 2 := by
      have hm1_in' : (-1 : F) ∈ PN_all.erase 1 := Finset.mem_erase.mpr ⟨h1ne_neg1.symm, hm1_in⟩
      rw [hPN_eq, Finset.card_erase_of_mem hm1_in', Finset.card_erase_of_mem h1_in, hPN_all_card]
      omega
    -- Compute S_1 = {0, -w, -w^2} and S_{-1} = {-1, w-1, w^2-1}
    have hw3 : w ^ 3 = 1 := hw.pow_eq_one
    have hwne1 : w ≠ 1 := hw.ne_one (by norm_num)
    have hw0 : w ≠ 0 := hw.ne_zero (by norm_num)
    have hw2_eq : w ^ 2 + w + 1 = 0 := by
      have hfac : (w - 1) * (w ^ 2 + w + 1) = 0 := by
        calc (w - 1) * (w ^ 2 + w + 1) = w ^ 3 - 1 := by ring
          _ = 0 := by rw [hw3, sub_self]
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hwne1)
    have h3dvd : 3 ∣ q + 1 := by omega
    have h3_ndvd_k : ¬ 3 ∣ k := by
      intro h3k; have h3g := Nat.dvd_gcd h3k h3dvd; rw [hcop.gcd_eq_one] at h3g; omega
    have hw_q1 : w ^ (q - 1) = w := by
      have h3q : (q - 1) % 3 = 1 := by omega
      conv_lhs => rw [← Nat.div_add_mod (q - 1) 3, pow_add, pow_mul, hw3, one_pow, one_mul, h3q, pow_one]
    have hpow_neg : ∀ z : F, (-z) ^ (k * (q - 1)) = z ^ (k * (q - 1)) := by
      intro z; rw [mul_comm, pow_mul, pow_mul, Even.neg_pow hq1_even]
    have hpow_mod : ∀ n : ℕ, w ^ n = w ^ (n % 3) := by
      intro n
      conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, hw3, one_pow, one_mul]
    have hwk_add : w ^ (2 * k) + w ^ k = -1 := by
      have hmod3 : k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hmod3 with hk1 | hk2
      · rw [hpow_mod k, hk1, pow_one, hpow_mod (2 * k), show (2 * k) % 3 = 2 by omega]
        linear_combination hw2_eq
      · rw [hpow_mod k, hk2, hpow_mod (2 * k), show (2 * k) % 3 = 1 by omega, pow_one]
        linear_combination hw2_eq
    have hw_sub1_q : (1 - w) ^ q = -(w ^ 2) * (1 - w) := by
      have hwq : w ^ q = w ^ 2 := by
        calc w ^ q = w ^ (q - 1) * w := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          _ = w ^ 2 := by rw [hw_q1, sq]
      rw [sub_pow_char_pow, one_pow, hwq]
      linear_combination -hw3
    have hw_sol : (-w + 1) ^ (k * (q - 1)) - (-w) ^ (k * (q - 1)) = 1 := by
      have h1mw_ne : 1 - w ≠ 0 := sub_ne_zero.mpr hwne1.symm
      have h1mw_q1 : (1 - w) ^ (q - 1) = -w ^ 2 := by
        have h1 : (1 - w) ^ (q - 1) * (1 - w) = (-w ^ 2) * (1 - w) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega), hw_sub1_q]
        exact mul_right_cancel₀ h1mw_ne h1
      have h1mw_F : (-w + 1) ^ (k * (q - 1)) = -w ^ (2 * k) := by
        rw [show -w + 1 = 1 - w by ring, mul_comm, pow_mul, h1mw_q1, Odd.neg_pow hk_odd, ← pow_mul, mul_comm 2 k]
      have hmw_F : (-w) ^ (k * (q - 1)) = w ^ k := by
        rw [hpow_neg, mul_comm, pow_mul, hw_q1]
      rw [h1mw_F, hmw_F]
      linear_combination -hwk_add
    have hw2_sol : (-w ^ 2 + 1) ^ (k * (q - 1)) - (-w ^ 2) ^ (k * (q - 1)) = 1 := by
      have hw2_ne1 : w ^ 2 ≠ 1 := by
        intro h1
        apply hwne1
        calc w = w * w ^ 2 := by rw [h1, mul_one]
          _ = w ^ 3 := by ring
          _ = 1 := hw3
      have h1mw2_ne : 1 - w ^ 2 ≠ 0 := sub_ne_zero.mpr hw2_ne1.symm
      have hw2q : (w ^ 2) ^ q = w := by
        calc (w ^ 2) ^ q = (w ^ (q - 1)) ^ 2 * w ^ 2 := by
              rw [← pow_mul, ← pow_mul, ← pow_add, show (q - 1) * 2 + 2 = 2 * q by omega]
          _ = w ^ 4 := by rw [hw_q1]; ring
          _ = w := by
              calc w ^ 4 = w ^ 3 * w := by ring
                _ = w := by rw [hw3, one_mul]
      have h1mw2_q : (1 - w ^ 2) ^ q = -w * (1 - w ^ 2) := by
        rw [sub_pow_char_pow, one_pow, hw2q]
        linear_combination -hw3
      have h1mw2_q1 : (1 - w ^ 2) ^ (q - 1) = -w := by
        have h1 : (1 - w ^ 2) ^ (q - 1) * (1 - w ^ 2) = (-w) * (1 - w ^ 2) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega), h1mw2_q]
        exact mul_right_cancel₀ h1mw2_ne h1
      have h1mw2_F : (-w ^ 2 + 1) ^ (k * (q - 1)) = -w ^ k := by
        rw [show -w ^ 2 + 1 = 1 - w ^ 2 by ring, mul_comm, pow_mul, h1mw2_q1, Odd.neg_pow hk_odd]
      have hmw2_F : (-w ^ 2) ^ (k * (q - 1)) = w ^ (2 * k) := by
        rw [hpow_neg, ← pow_mul, show 2 * (k * (q - 1)) = (q - 1) * (2 * k) by ring, pow_mul, hw_q1]
      rw [h1mw2_F, hmw2_F]
      linear_combination -hwk_add
    have h0sol : ((0 : F) + 1) ^ (k * (q - 1)) - (0 : F) ^ (k * (q - 1)) = 1 := by
      rw [zero_add, one_pow, zero_pow hd_pos.ne', sub_zero]
    have hcard3 : ({0, -w, -w ^ 2} : Finset F).card = 3 := by
      have hw2_ne0 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw0
      have hw_ne_w2 : w ≠ w ^ 2 := by
        intro h1; exact hwne1 (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h1 : w * (w - 1) = 0)).resolve_left hw0))
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hw_ne_w2]
      · simp [hw0, hw2_ne0]
    have hS1_eq : Finset.univ.filter (fun x : F => (x + 1) ^ (k * (q - 1)) - x ^ (k * (q - 1)) = 1) =
        {0, -w, -w ^ 2} := by
      have hsup : ({0, -w, -w ^ 2} : Finset F) ⊆
          Finset.univ.filter (fun x : F => (x + 1) ^ (k * (q - 1)) - x ^ (k * (q - 1)) = 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hx with rfl | rfl | rfl
        · exact h0sol
        · exact hw_sol
        · exact hw2_sol
      have hle3 : deltaF k q (1 : F) ≤ 3 := by
        rw [hdelta_1_eq]
        have hR := podd_R_analysis hp hp_odd hm hk hcop hcard (one_ne_zero : (1 : F) ≠ 0)
        rw [← hq_def] at hR
        have hθ0 : ((1 : F) ^ (q + 1) - 4) / (1 : F) ^ (q + 1) ≠ 0 := by
          rw [h1_theta]; exact neg_ne_zero.mpr h3ne
        have hrc := hR.2.1 hθ0 (by rw [h1_theta]; exact hnsq3)
        omega
      exact (Finset.eq_of_subset_of_card_le hsup (by rw [hcard3]; exact hle3)).symm
    have hSm1_eq : Finset.univ.filter (fun x : F => (x + 1) ^ (k * (q - 1)) - x ^ (k * (q - 1)) = -1) =
        {-1, w - 1, w ^ 2 - 1} := by
      ext x
      have hsym : (x + 1) ^ (k * (q - 1)) - x ^ (k * (q - 1)) = -1 ↔
          ((-x - 1) + 1) ^ (k * (q - 1)) - (-x - 1) ^ (k * (q - 1)) = 1 := by
        have h1 : (-x - 1) + 1 = -x := by ring
        have h2 : -x - 1 = -(x + 1) := by ring
        rw [h1, h2, hpow_neg x, hpow_neg (x + 1)]
        constructor <;> intro h <;> linear_combination -h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, hsym]
      have hmem := Finset.ext_iff.mp hS1_eq (-x - 1)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hmem
      rw [hmem]
      constructor <;> rintro (h | h | h)
      · left; linear_combination -h
      · right; left; linear_combination -h
      · right; right; linear_combination -h
      · left; linear_combination -h
      · right; left; linear_combination -h
      · right; right; linear_combination -h
    have hδ1 : deltaF k q (1 : F) = 3 := by unfold deltaF; rw [hS1_eq, hcard3]
    have hδm1 : deltaF k q (-1 : F) = 3 := by rw [deltaF_podd_neg hp_odd, hδ1]
    refine ⟨hS1_eq, hSm1_eq, hδ1, hδm1, ?_⟩
    rw [hPN_card] at hcard_sum
    rw [hδ1] at hsum_split
    have hq2_odd : q ^ 2 - 1 = 2 * ((q ^ 2 - 1) / 2) := by
      have hq2_o : Odd (q ^ 2) := Odd.pow hq_odd
      rcases hq2_o with ⟨r, hr⟩; omega
    change Ω2.card = (q ^ 2 - 1) / 2 - 2 * q
    omega

theorem boom_c_eq_pm {F : Type} [Field F] {q : ℕ} (hq : 2 ≤ q)
    {b0 c1 c2 : F} (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0)
    (h1a : b0 ^ 2 * c1 ^ (q - 1) = c1 ^ (q + 1) - 4) (h1b : b0 ^ (q - 1) = -c1 ^ (q - 1))
    (h2a : b0 ^ 2 * c2 ^ (q - 1) = c2 ^ (q + 1) - 4) (h2b : b0 ^ (q - 1) = -c2 ^ (q - 1)) :
    c1 = c2 ∨ c1 = -c2 := by
  have hq1_eq : c1 ^ (q - 1) = c2 ^ (q - 1) := neg_inj.mp (h1b.symm.trans h2b)
  have hq1_add : c1 ^ (q + 1) = c2 ^ (q + 1) := by
    have h : c1 ^ (q + 1) - 4 = c2 ^ (q + 1) - 4 := by rw [← h1a, hq1_eq, h2a]
    linear_combination h
  have hpow1 : c1 ^ (q + 1) = c1 ^ 2 * c1 ^ (q - 1) := by rw [← pow_add]; congr 1; omega
  have hpow2 : c2 ^ (q + 1) = c2 ^ 2 * c2 ^ (q - 1) := by rw [← pow_add]; congr 1; omega
  rw [hpow1, hpow2, hq1_eq] at hq1_add
  have hsq : c1 ^ 2 = c2 ^ 2 := mul_right_cancel₀ (pow_ne_zero _ hc2) hq1_add
  have hfac : (c1 - c2) * (c1 + c2) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; exact sub_eq_zero.mp h1
  · right; exact eq_neg_of_add_eq_zero_left h2

theorem prove_claim_9 : claim_9 := by
  intro p m k hp hp_odd hm hk hcop F _ _ _ hcard
  dsimp only
  set q := p ^ m with hq_def
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  haveI : CharP F p := charP_of_card_eq_pow (n := 2 * m) hp (by omega)
    (by rw [hcard, hq_def, ← pow_mul, mul_comm])
  have h2ne : (2 : F) ≠ 0 := podd_two_ne_zero hp hp_odd hm hcard
  have hp3 : 3 ≤ p := by rcases hp_odd with ⟨t, ht⟩; have := hp.two_le; omega
  have hq3 : 3 ≤ q := le_trans hp3 (by simpa using Nat.pow_le_pow_right hp.pos hm)
  have hq_odd : Odd q := Odd.pow hp_odd
  have hk_odd : Odd k := odd_of_coprime_even hq_odd hcop
  have hd_pos : 0 < k * (q - 1) := Nat.mul_pos hk (by omega)
  have hq1_even : Even (q - 1) := by rcases hq_odd with ⟨t, ht⟩; exact ⟨t, by omega⟩
  have hpow_neg : ∀ z : F, (-z) ^ (k * (q - 1)) = z ^ (k * (q - 1)) := by
    intro z; rw [mul_comm, pow_mul, pow_mul, Even.neg_pow hq1_even]
  have h1ne_neg1 : (1 : F) ≠ -1 := fun h1 => h2ne (by linear_combination h1)
  let Fpow : F → F := fun x => x ^ (k * (q - 1))
  let D1 : F → F := fun x => Fpow (x + 1) - Fpow x
  have hD1_neg : ∀ x : F, D1 (-x - 1) = -D1 x := by
    intro x
    dsimp only [D1, Fpow]
    have h1 : (-x - 1) + 1 = -x := by ring
    have h2 : -x - 1 = -(x + 1) := by ring
    rw [h1, h2, hpow_neg x, hpow_neg (x + 1)]
    ring
  have hFpow_neg : ∀ x : F, Fpow (-x - 1) = Fpow (x + 1) := by
    intro x; dsimp only [Fpow]; rw [show -x - 1 = -(x + 1) by ring, hpow_neg]
  have hboom_eq : ∀ (b : F) (xy : F × F),
      (Fpow xy.1 - Fpow xy.2 = b ∧ Fpow (xy.1 + 1) - Fpow (xy.2 + 1) = b) ↔
      (D1 xy.1 = D1 xy.2 ∧ Fpow xy.1 - Fpow xy.2 = b) := by
    intro b ⟨x, y⟩
    dsimp only [D1]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨by linear_combination h2 - h1, h1⟩
    · intro ⟨h1, h2⟩; exact ⟨h2, by linear_combination h1 + h2⟩
  have hzero := deltaF_podd_zero hp hp_odd hm hk hcop hcard
  have hD1_zero_Fpow : ∀ x : F, D1 x = 0 → Fpow x = 1 := by
    intro x hx
    have ⟨hx0, _, hxq⟩ := (hzero.1 x).mp hx
    have hq1 : x ^ (q - 1) = 1 := by
      have h1 : x ^ (q - 1) * x = 1 * x := by rw [← pow_succ, Nat.sub_add_cancel (by omega), hxq, one_mul]
      exact mul_right_cancel₀ hx0 h1
    dsimp only [Fpow]
    rw [mul_comm, pow_mul, hq1, one_pow]
  let Ω2 : Finset F := Finset.univ.filter (fun c : F => c ≠ 0 ∧ c ≠ 1 ∧ c ≠ -1 ∧ deltaF k q c = 2)
  -- For every c ∈ Ω2, characterize its 2 solutions and their boom output
  have hΩ2_prop : ∀ c ∈ Ω2, ∃ x1 x2 : F,
      Finset.univ.filter (fun x : F => D1 x = c) = {x1, x2} ∧
      x1 ≠ x2 ∧
      let b0 := Fpow x1 - Fpow x2
      b0 ≠ 0 ∧
      b0 ^ 2 * c ^ (q - 1) = c ^ (q + 1) - 4 ∧
      b0 ^ (q - 1) = -c ^ (q - 1) := by
    intro c hc
    have ⟨hc0, hc1, hcm1, hc2⟩ := (Finset.mem_filter.mp hc).2
    obtain ⟨x1, x2, hx12, hfib⟩ := Finset.card_eq_two.mp hc2
    have hx1_D : D1 x1 = c := by
      have hm : x1 ∈ ({x1, x2} : Finset F) := Finset.mem_insert_self _ _
      rw [← hfib] at hm; exact (Finset.mem_filter.mp hm).2
    have hx2_D : D1 x2 = c := by
      have hm : x2 ∈ ({x1, x2} : Finset F) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [← hfib] at hm; exact (Finset.mem_filter.mp hm).2
    have hne01 : ∀ x : F, D1 x = c → x ≠ 0 ∧ x ≠ -1 := by
      intro x hdx
      refine ⟨?_, ?_⟩
      · intro h0; dsimp only [D1, Fpow] at hdx; rw [h0, zero_add, one_pow, zero_pow hd_pos.ne', sub_zero] at hdx; exact hc1 hdx.symm
      · intro h1; dsimp only [D1, Fpow] at hdx
        have hn1 : (-1 : F) ^ (k * (q - 1)) = 1 := by rw [hpow_neg, one_pow]
        rw [h1, neg_add_cancel, zero_pow hd_pos.ne', hn1, zero_sub] at hdx; exact hcm1 hdx.symm
    obtain ⟨c', hc'U, hc'k⟩ := u_pow_k_surj (by omega) hcop (unit_pow_q_add_one (by omega) hcard hc0)
    have hbij := deltaF_podd_b_ne_zero_bij hp hp_odd hm hk hcop hcard hc0 hc'U hc'k
    have ⟨h10, h11⟩ := hne01 x1 hx1_D
    have ⟨h20, h21⟩ := hne01 x2 hx2_D
    have hf1 := hbij.1 x1 h10 h11 hx1_D
    have hf2 := hbij.1 x2 h20 h21 hx2_D
    dsimp only at hf1 hf2
    rw [← hq_def] at hf1 hf2
    set y1 := Fpow x1 with hy1_def
    set y2 := Fpow x2 with hy2_def
    have hy1_U : y1 ^ (q + 1) = 1 := hf1.1
    have hy2_U : y2 ^ (q + 1) = 1 := hf2.1
    have hy1_qeq : y1 ^ 2 + c * y1 + (c ^ (q - 1))⁻¹ = 0 := hf1.2.1
    have hy2_qeq : y2 ^ 2 + c * y2 + (c ^ (q - 1))⁻¹ = 0 := hf2.2.1
    have hy12 : y1 ≠ y2 := by
      intro heq
      obtain ⟨z, hzU, hzk⟩ := u_pow_k_surj (by omega) hcop hy1_U
      have he1 := (hf1.2.2.2.2 z hzU hzk).2
      have he2 := (hf2.2.2.2.2 z hzU (hzk.trans heq)).2
      exact hx12 (he1.trans he2.symm)
    have hsum_y : y1 + y2 = -c := by
      have hdiff : (y1 - y2) * (y1 + y2 + c) = 0 := by linear_combination hy1_qeq - hy2_qeq
      have h0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hy12)
      linear_combination h0
    have hprod_y : y1 * y2 = (c ^ (q - 1))⁻¹ := by
      linear_combination -hy1_qeq + y1 * hsum_y
    set b0 := y1 - y2 with hb0_def
    have hb0_ne : b0 ≠ 0 := sub_ne_zero.mpr hy12
    have hb0_sq : b0 ^ 2 * c ^ (q - 1) = c ^ (q + 1) - 4 := by
      have hb02 : b0 ^ 2 = c ^ 2 - 4 * (c ^ (q - 1))⁻¹ := by
        calc b0 ^ 2 = (y1 + y2) ^ 2 - 4 * (y1 * y2) := by rw [hb0_def]; ring
          _ = c ^ 2 - 4 * (c ^ (q - 1))⁻¹ := by rw [hsum_y, hprod_y]; ring
      have hpow_c : c ^ (q + 1) = c ^ 2 * c ^ (q - 1) := by rw [← pow_add]; congr 1; omega
      rw [hb02, sub_mul, ← hpow_c, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hc0), mul_one]
    have hb0_q1 : b0 ^ (q - 1) = -c ^ (q - 1) := by
      have hy1_q : y1 ^ q = y1⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hy1_U])
      have hy2_q : y2 ^ q = y2⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hy2_U])
      have hy1_ne : y1 ≠ 0 := by intro h0; rw [h0, zero_pow (by omega)] at hy1_U; exact zero_ne_one hy1_U
      have hy2_ne : y2 ≠ 0 := by intro h0; rw [h0, zero_pow (by omega)] at hy2_U; exact zero_ne_one hy2_U
      have hb0_q : b0 ^ q = (-c ^ (q - 1)) * b0 := by
        rw [hb0_def, sub_pow_char_pow, hy1_q, hy2_q]
        have hinv_prod : (y1 * y2)⁻¹ = c ^ (q - 1) := by rw [hprod_y, inv_inv]
        have h1 : y1⁻¹ - y2⁻¹ = -(y1 - y2) * (y1 * y2)⁻¹ := by
          field_simp [hy1_ne, hy2_ne]; ring
        rw [h1, hinv_prod]; ring
      have h1 : b0 ^ (q - 1) * b0 = (-c ^ (q - 1)) * b0 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), hb0_q]
      exact mul_right_cancel₀ hb0_ne h1
    exact ⟨x1, x2, hfib, hx12, hb0_ne, hb0_sq, hb0_q1⟩
  -- Define B_Omega2 = set of b ≠ 0 produced by Ω2
  let BΩ : Finset F := Finset.univ.filter (fun b : F =>
    b ≠ 0 ∧ ∃ c ∈ Ω2, b ^ 2 * c ^ (q - 1) = c ^ (q + 1) - 4 ∧ b ^ (q - 1) = -c ^ (q - 1))
  have hΩ2_neg : ∀ c ∈ Ω2, -c ∈ Ω2 := by
    intro c hc
    have ⟨hc0, hc1, hcm1, hc2⟩ := (Finset.mem_filter.mp hc).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, neg_ne_zero.mpr hc0, ?_, ?_, ?_⟩
    · intro h; exact hcm1 (by linear_combination -h)
    · intro h; exact hc1 (by linear_combination -h)
    · rw [deltaF_podd_neg hp_odd, hc2]
  have hBΩ_card : BΩ.card = Ω2.card := by
    -- Each {c, -c} in Ω2 produces exactly 2 elements {b0, -b0} in BΩ, disjoint across pairs
    -- Equivalently: count pairs (c, b) ∈ Ω2 × BΩ with rel c b = 2 * Ω2.card AND = 2 * BΩ.card!
    let E := (Ω2 ×ˢ BΩ).filter (fun cb => cb.2 ^ 2 * cb.1 ^ (q - 1) = cb.1 ^ (q + 1) - 4 ∧ cb.2 ^ (q - 1) = -cb.1 ^ (q - 1))
    have hE_left : E.card = 2 * Ω2.card := by
      have hmaps : ∀ cb ∈ E, cb.1 ∈ Ω2 := fun cb h => (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
      have hsum := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := E) (t := Ω2) hmaps
      have hfib : ∀ c ∈ Ω2, (E.filter (fun cb => cb.1 = c)).card = 2 := by
        intro c hc
        obtain ⟨x1, x2, _, _, hb0_ne, hb0_sq, hb0_q1⟩ := hΩ2_prop c hc
        set b0 := Fpow x1 - Fpow x2
        have hhc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2.1
        have hset : E.filter (fun cb => cb.1 = c) = {(c, b0), (c, -b0)} := by
          ext ⟨c', b⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, E, BΩ,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨⟨_, ⟨hb_ne, _⟩⟩, hba, hbb⟩, rfl⟩
            have hsq : b ^ 2 = b0 ^ 2 := mul_right_cancel₀ (pow_ne_zero _ hhc0) (hba.trans hb0_sq.symm)
            have hfac : (b - b0) * (b + b0) = 0 := by linear_combination hsq
            rcases mul_eq_zero.mp hfac with h1 | h2
            · left; exact Prod.ext rfl (sub_eq_zero.mp h1)
            · right; exact Prod.ext rfl (eq_neg_of_add_eq_zero_left h2)
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨⟨hc, ⟨hb0_ne, c, hc, hb0_sq, hb0_q1⟩⟩, hb0_sq, hb0_q1⟩, rfl⟩
            · have hm_sq : (-b0) ^ 2 * c ^ (q - 1) = c ^ (q + 1) - 4 := by rw [neg_sq]; exact hb0_sq
              have hm_q1 : (-b0) ^ (q - 1) = -c ^ (q - 1) := by rw [Even.neg_pow hq1_even]; exact hb0_q1
              exact ⟨⟨⟨hc, ⟨neg_ne_zero.mpr hb0_ne, c, hc, hm_sq, hm_q1⟩⟩, hm_sq, hm_q1⟩, rfl⟩
        rw [hset, Finset.card_pair]
        intro heq
        have hb_eq : b0 = -b0 := congrArg Prod.snd heq
        exact mul_ne_zero h2ne hb0_ne (by linear_combination hb_eq)
      rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    have hE_right : E.card = 2 * BΩ.card := by
      have hmaps : ∀ cb ∈ E, cb.2 ∈ BΩ := fun cb h => (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2
      have hsum := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := E) (t := BΩ) hmaps
      have hfib : ∀ b ∈ BΩ, (E.filter (fun cb => cb.2 = b)).card = 2 := by
        intro b hb
        have ⟨hb0, c0, hc0_mem, hc0_a, hc0_b⟩ := (Finset.mem_filter.mp hb).2
        have hc0_ne : c0 ≠ 0 := (Finset.mem_filter.mp hc0_mem).2.1
        have hmc0_mem : -c0 ∈ Ω2 := hΩ2_neg c0 hc0_mem
        have hset : E.filter (fun cb => cb.2 = b) = {(c0, b), (-c0, b)} := by
          ext ⟨c, b'⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, E]
          constructor
          · rintro ⟨⟨⟨hc_mem, _⟩, hca, hcb⟩, rfl⟩
            have hc_ne : c ≠ 0 := (Finset.mem_filter.mp hc_mem).2.1
            rcases boom_c_eq_pm (by omega) hc_ne hc0_ne hca hcb hc0_a hc0_b with rfl | rfl
            · left; rfl
            · right; rfl
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨⟨hc0_mem, hb⟩, hc0_a, hc0_b⟩, rfl⟩
            · have hev : Even (q + 1) := by rcases hq_odd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
              have hma : b ^ 2 * (-c0) ^ (q - 1) = (-c0) ^ (q + 1) - 4 := by
                rw [Even.neg_pow hq1_even, Even.neg_pow hev]; exact hc0_a
              have hmb : b ^ (q - 1) = -(-c0) ^ (q - 1) := by
                rw [Even.neg_pow hq1_even]; exact hc0_b
              exact ⟨⟨⟨hmc0_mem, hb⟩, hma, hmb⟩, rfl⟩
        rw [hset, Finset.card_pair]
        intro heq
        have hc_eq : c0 = -c0 := congrArg Prod.fst heq
        exact mul_ne_zero h2ne hc0_ne (by linear_combination hc_eq)
      rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  -- Count pairs from Ω2 for a given b ≠ 0
  have hΩ2_contrib : ∀ (b : F), b ≠ 0 →
      (Finset.univ.filter (fun xy : F × F =>
        D1 xy.1 ∈ Ω2 ∧ D1 xy.1 = D1 xy.2 ∧ Fpow xy.1 - Fpow xy.2 = b)).card =
      if b ∈ BΩ then 2 else 0 := by
    intro b hb0
    split_ifs with hbB
    · have ⟨_, c0, hc0_mem, hc0_a, hc0_b⟩ := (Finset.mem_filter.mp hbB).2
      have hc0_ne : c0 ≠ 0 := (Finset.mem_filter.mp hc0_mem).2.1
      obtain ⟨x1, x2, hfib, hx12, hb_orig_ne, hb_orig_a, hb_orig_b⟩ := hΩ2_prop c0 hc0_mem
      have hsq_b : b ^ 2 = (Fpow x1 - Fpow x2) ^ 2 :=
        mul_right_cancel₀ (pow_ne_zero _ hc0_ne) (hc0_a.trans hb_orig_a.symm)
      have hpm_b : b = Fpow x1 - Fpow x2 ∨ b = Fpow x2 - Fpow x1 := by
        have hfac : (b - (Fpow x1 - Fpow x2)) * (b + (Fpow x1 - Fpow x2)) = 0 := by linear_combination hsq_b
        rcases mul_eq_zero.mp hfac with h1 | h2
        · left; exact sub_eq_zero.mp h1
        · right; linear_combination h2
      have hex_pair : ∃ u1 u2 : F,
          Finset.univ.filter (fun x : F => D1 x = c0) = {u1, u2} ∧
          Fpow u1 - Fpow u2 = b := by
        rcases hpm_b with h1 | h2
        · exact ⟨x1, x2, hfib, h1.symm⟩
        · exact ⟨x2, x1, by rw [hfib, Finset.pair_comm], h2.symm⟩
      obtain ⟨u1, u2, hfib_u, hdiff_u⟩ := hex_pair
      have hu1_D : D1 u1 = c0 := by
        have hm : u1 ∈ ({u1, u2} : Finset F) := Finset.mem_insert_self _ _
        rw [← hfib_u] at hm; exact (Finset.mem_filter.mp hm).2
      have hu2_D : D1 u2 = c0 := by
        have hm : u2 ∈ ({u1, u2} : Finset F) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rw [← hfib_u] at hm; exact (Finset.mem_filter.mp hm).2
      have hmc0_mem : -c0 ∈ Ω2 := hΩ2_neg c0 hc0_mem
      have hfib_neg : Finset.univ.filter (fun x : F => D1 x = -c0) = {-u1 - 1, -u2 - 1} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        have hsym : D1 x = -c0 ↔ D1 (-x - 1) = c0 := by
          rw [hD1_neg]; constructor <;> intro h <;> linear_combination -h
        rw [hsym]
        have hm := Finset.ext_iff.mp hfib_u (-x - 1)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hm
        rw [hm]
        constructor <;> rintro (h | h)
        · left; linear_combination -h
        · right; linear_combination -h
        · left; linear_combination -h
        · right; linear_combination -h
      have hdiff_neg : Fpow (-u1 - 1) - Fpow (-u2 - 1) = b := by
        rw [hFpow_neg, hFpow_neg]
        have h1 : Fpow (u1 + 1) - Fpow u1 = c0 := hu1_D
        have h2 : Fpow (u2 + 1) - Fpow u2 = c0 := hu2_D
        linear_combination h1 - h2 + hdiff_u
      have hset : Finset.univ.filter (fun xy : F × F =>
          D1 xy.1 ∈ Ω2 ∧ D1 xy.1 = D1 xy.2 ∧ Fpow xy.1 - Fpow xy.2 = b) =
          {(u1, u2), (-u1 - 1, -u2 - 1)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨hc_mem, hD, hF⟩
          set c := D1 x with hc_def
          have hc_ne : c ≠ 0 := (Finset.mem_filter.mp hc_mem).2.1
          obtain ⟨z1, z2, hzfib, hz12, _, hza, hzb⟩ := hΩ2_prop c hc_mem
          have hx_in : x ∈ ({z1, z2} : Finset F) := hzfib ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_def.symm⟩
          have hy_in : y ∈ ({z1, z2} : Finset F) := hzfib ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD.symm⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in hy_in
          have hxy_ne : x ≠ y := by intro heq; subst heq; rw [sub_self] at hF; exact hb0 hF.symm
          have hb_eq_pm : b = Fpow z1 - Fpow z2 ∨ b = -(Fpow z1 - Fpow z2) := by
            rcases hx_in with rfl | rfl <;> rcases hy_in with rfl | rfl
            · exact absurd rfl hxy_ne
            · left; exact hF.symm
            · right; linear_combination -hF
            · exact absurd rfl hxy_ne
          have hba : b ^ 2 * c ^ (q - 1) = c ^ (q + 1) - 4 := by
            rcases hb_eq_pm with h1 | h2
            · rw [h1]; exact hza
            · rw [h2, neg_sq]; exact hza
          have hbb : b ^ (q - 1) = -c ^ (q - 1) := by
            rcases hb_eq_pm with h1 | h2
            · rw [h1]; exact hzb
            · rw [h2, Even.neg_pow hq1_even]; exact hzb
          rcases boom_c_eq_pm (by omega) hc_ne hc0_ne hba hbb hc0_a hc0_b with hcc0 | hccm0
          · left
            have hx_u : x ∈ ({u1, u2} : Finset F) := hfib_u ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_def.symm.trans hcc0⟩
            have hy_u : y ∈ ({u1, u2} : Finset F) := hfib_u ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD.symm.trans (hc_def.symm.trans hcc0)⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_u hy_u
            rcases hx_u with rfl | rfl <;> rcases hy_u with rfl | rfl
            · exact absurd rfl hxy_ne
            · rfl
            · exfalso
              have h2b : (2 : F) * b = 0 := by linear_combination -hF - hdiff_u
              exact mul_ne_zero h2ne hb0 h2b
            · exact absurd rfl hxy_ne
          · right
            have hx_u : x ∈ ({-u1 - 1, -u2 - 1} : Finset F) := hfib_neg ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_def.symm.trans hccm0⟩
            have hy_u : y ∈ ({-u1 - 1, -u2 - 1} : Finset F) := hfib_neg ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD.symm.trans (hc_def.symm.trans hccm0)⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_u hy_u
            rcases hx_u with rfl | rfl <;> rcases hy_u with rfl | rfl
            · exact absurd rfl hxy_ne
            · rfl
            · exfalso
              have h2b : (2 : F) * b = 0 := by linear_combination -hF - hdiff_neg
              exact mul_ne_zero h2ne hb0 h2b
            · exact absurd rfl hxy_ne
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hu1_D ▸ hc0_mem, hu1_D.trans hu2_D.symm, hdiff_u⟩
          · have hmu1_D : D1 (-u1 - 1) = -c0 := by rw [hD1_neg, hu1_D]
            have hmu2_D : D1 (-u2 - 1) = -c0 := by rw [hD1_neg, hu2_D]
            exact ⟨hmu1_D ▸ hmc0_mem, hmu1_D.trans hmu2_D.symm, hdiff_neg⟩
      rw [hset, Finset.card_pair]
      intro heq
      have hu_eq : u1 = -u1 - 1 := congrArg Prod.fst heq
      have hDc : c0 = -c0 := by
        calc c0 = D1 u1 := hu1_D.symm
          _ = D1 (-u1 - 1) := by rw [← hu_eq]
          _ = -D1 u1 := hD1_neg u1
          _ = -c0 := by rw [hu1_D]
      exact mul_ne_zero h2ne hc0_ne (by linear_combination hDc)
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨x, y⟩ _ ⟨hc_mem, hD, hF⟩
      set c := D1 x with hc_def
      obtain ⟨z1, z2, hzfib, _, _, hza, hzb⟩ := hΩ2_prop c hc_mem
      have hx_in : x ∈ ({z1, z2} : Finset F) := hzfib ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_def.symm⟩
      have hy_in : y ∈ ({z1, z2} : Finset F) := hzfib ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD.symm⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in hy_in
      have hxy_ne : x ≠ y := by intro heq; subst heq; rw [sub_self] at hF; exact hb0 hF.symm
      have hb_eq_pm : b = Fpow z1 - Fpow z2 ∨ b = -(Fpow z1 - Fpow z2) := by
        rcases hx_in with rfl | rfl <;> rcases hy_in with rfl | rfl
        · exact absurd rfl hxy_ne
        · left; exact hF.symm
        · right; linear_combination -hF
        · exact absurd rfl hxy_ne
      apply hbB
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb0, c, hc_mem, ?_, ?_⟩
      · rcases hb_eq_pm with h1 | h2
        · rw [h1]; exact hza
        · rw [h2, neg_sq]; exact hza
      · rcases hb_eq_pm with h1 | h2
        · rw [h1]; exact hzb
        · rw [h2, Even.neg_pow hq1_even]; exact hzb
  -- Now split into q % 3 = 2 and q % 3 ≠ 2
  have hpm1 := podd_pm1_and_Omega2 hp hp_odd hm hk hcop hcard
  dsimp only at hpm1
  rw [← hq_def] at hpm1
  have herase : (Finset.univ.erase (0 : F)).card = q ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard]
  have hq2_odd : q ^ 2 - 1 = 2 * ((q ^ 2 - 1) / 2) := by
    have hq2_o : Odd (q ^ 2) := Odd.pow hq_odd
    rcases hq2_o with ⟨r, hr⟩; omega
  have hδ_le2_outside : ∀ c : F, c ≠ 0 → c ≠ 1 → c ≠ -1 → deltaF k q c ≤ 2 := by
    intro c hc0 hc1 hcm1
    have hbij := deltaF_podd_card_ne_01 hp hp_odd hm hk hcop hcard hc0
    have hR := podd_R_analysis hp hp_odd hm hk hcop hcard hc0
    rw [← hq_def] at hbij hR
    have hdelta_eq : deltaF k q c = (Finset.univ.filter (fun x : F =>
        x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ (k * (q - 1)) - x ^ (k * (q - 1)) = c)).card := by
      unfold deltaF
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hdx
        refine ⟨?_, ?_, hdx⟩
        · intro h0; rw [h0, zero_add, one_pow, zero_pow hd_pos.ne', sub_zero] at hdx; exact hc1 hdx.symm
        · intro h1; have hn1 : (-1 : F) ^ (k * (q - 1)) = 1 := by rw [hpow_neg, one_pow]
          rw [h1, neg_add_cancel, zero_pow hd_pos.ne', hn1, zero_sub] at hdx; exact hcm1 hdx.symm
      · exact fun ⟨_, _, hdx⟩ => hdx
    rw [hdelta_eq, hbij]
    by_cases h4 : c ^ (q + 1) = 4
    · have := hR.1 h4; split_ifs at this <;> omega
    · have hθ0 : (c ^ (q + 1) - 4) / c ^ (q + 1) ≠ 0 := div_ne_zero (sub_ne_zero.mpr h4) (pow_ne_zero _ hc0)
      by_cases hsq : ∃ t : F, t ^ q = t ∧ t ^ 2 = (c ^ (q + 1) - 4) / c ^ (q + 1)
      · have := hR.2.2 hθ0 hsq; omega
      · have := hR.2.1 hθ0 hsq; omega
  constructor
  · intro hq3_2
    have hq5 : 5 ≤ q := by omega
    have h3dvd_q2 : 3 ∣ Fintype.card F - 1 := by
      rw [hcard]
      have h3dvd : 3 ∣ q + 1 := by omega
      have hmul : q ^ 2 - 1 = (q - 1) * (q + 1) := by
        zify [show 1 ≤ q by omega, Nat.one_le_pow 2 q (by omega)]; ring
      rw [hmul]
      exact dvd_mul_of_dvd_right h3dvd _
    obtain ⟨w, hw⟩ := exists_primitiveRoot_of_dvd (F := F) (d := 3) (by norm_num) h3dvd_q2
    have hw3 : w ^ 3 = 1 := hw.pow_eq_one
    have hwne1 : w ≠ 1 := hw.ne_one (by norm_num)
    have hw0 : w ≠ 0 := hw.ne_zero (by norm_num)
    have hw2_eq : w ^ 2 + w + 1 = 0 := by
      have hfac : (w - 1) * (w ^ 2 + w + 1) = 0 := by
        calc (w - 1) * (w ^ 2 + w + 1) = w ^ 3 - 1 := by ring
          _ = 0 := by rw [hw3, sub_self]
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hwne1)
    have hpm1_w := hpm1.2 hq3_2 w hw
    have hS1_eq := hpm1_w.1
    have hSm1_eq := hpm1_w.2.1
    have hΩ2_card := hpm1_w.2.2.2.2
    -- 6 special values B6 = {w, -w, w^2, -w^2, w^2 - w, w - w^2}
    let B6 : Finset F := {w, -w, w ^ 2, -w ^ 2, w ^ 2 - w, w - w ^ 2}
    have h3dvd : 3 ∣ q + 1 := by omega
    have h3_ndvd_k : ¬ 3 ∣ k := by
      intro h3k; have h3g := Nat.dvd_gcd h3k h3dvd; rw [hcop.gcd_eq_one] at h3g; omega
    have hw_q1 : w ^ (q - 1) = w := by
      have h3q : (q - 1) % 3 = 1 := by omega
      conv_lhs => rw [← Nat.div_add_mod (q - 1) 3, pow_add, pow_mul, hw3, one_pow, one_mul, h3q, pow_one]
    have hpow_mod : ∀ n : ℕ, w ^ n = w ^ (n % 3) := by
      intro n
      conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, hw3, one_pow, one_mul]
    have h7ne : (7 : F) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 7 := (CharP.cast_eq_zero_iff F p 7).mp h0
      have hp7 : p = 7 := (Nat.prime_seven.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one
      have hmod7 : 7 ^ m % 3 = 1 := by rw [Nat.pow_mod]; norm_num
      rw [hq_def, hp7] at hq3_2
      omega
    have h3ne : (3 : F) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 3 := (CharP.cast_eq_zero_iff F p 3).mp h0
      have hp3' : p = 3 := (Nat.prime_three.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one
      have h3d : 3 ∣ 3 ^ m := dvd_pow_self 3 hm.ne'
      rw [hq_def, hp3'] at hq3_2
      omega
    have hw_ne_w2 : w ≠ w ^ 2 := by
      intro h1; exact hwne1 (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h1 : w * (w - 1) = 0)).resolve_left hw0))
    have hw2_ne0 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw0
    have hw_ne_mw : w ≠ -w := fun h => mul_ne_zero h2ne hw0 (by linear_combination h)
    have hw2_ne_mw2 : w ^ 2 ≠ -w ^ 2 := fun h => mul_ne_zero h2ne hw2_ne0 (by linear_combination h)
    have hw_ne_mw2 : w ≠ -w ^ 2 := by
      intro h; have h1 : w + w ^ 2 = 0 := by linear_combination h
      have h0 : (1 : F) = 0 := by linear_combination hw2_eq - h1
      exact one_ne_zero h0
    have hdiff_ne0 : w ^ 2 - w ≠ 0 := sub_ne_zero.mpr hw_ne_w2.symm
    have hdiff_ne_neg : w ^ 2 - w ≠ w - w ^ 2 := by
      intro h; exact mul_ne_zero h2ne hdiff_ne0 (by linear_combination h)
    have hno_2w_eq_w2 : ∀ a b : F, a ^ 3 = 1 → a ≠ 1 → 2 * a ≠ a ^ 2 := by
      intro a _ ha3 ha1 h2a
      have ha0 : a ≠ 0 := by intro h0; rw [h0, zero_pow (by norm_num)] at ha3; exact zero_ne_one ha3
      have ha2 : a = 2 := by
        have : a * (a - 2) = 0 := by linear_combination -h2a
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha0)
      rw [ha2] at ha3
      exact h7ne (by linear_combination ha3)
    have hw_ne_diff : w ≠ w ^ 2 - w := fun h => hno_2w_eq_w2 w w hw3 hwne1 (by linear_combination h)
    have hw_ne_ndiff : w ≠ w - w ^ 2 := fun h => hw2_ne0 (by linear_combination h)
    have hmw_ne_diff : -w ≠ w ^ 2 - w := fun h => hw2_ne0 (by linear_combination -h)
    have hmw_ne_ndiff : -w ≠ w - w ^ 2 := fun h => hno_2w_eq_w2 w w hw3 hwne1 (by linear_combination -h)
    have hw2_ne_diff : w ^ 2 ≠ w ^ 2 - w := fun h => hw0 (by linear_combination h)
    have hw2_ne_ndiff : w ^ 2 ≠ w - w ^ 2 := by
      intro h
      have h2w2 : 2 * w ^ 2 = w := by linear_combination h
      have h2w : 2 * w = 1 := mul_left_cancel₀ hw0 (by linear_combination h2w2)
      have h8 : (8 : F) = 1 := by
        calc (8 : F) = (2 * w) ^ 3 := by rw [mul_pow, hw3]; ring
          _ = 1 := by rw [h2w, one_pow]
      exact h7ne (by linear_combination h8)
    have hmw2_ne_diff : -w ^ 2 ≠ w ^ 2 - w := by
      intro h
      have h2w2 : 2 * w ^ 2 = w := by linear_combination -h
      have h2w : 2 * w = 1 := mul_left_cancel₀ hw0 (by linear_combination h2w2)
      have h8 : (8 : F) = 1 := by
        calc (8 : F) = (2 * w) ^ 3 := by rw [mul_pow, hw3]; ring
          _ = 1 := by rw [h2w, one_pow]
      exact h7ne (by linear_combination h8)
    have hmw2_ne_ndiff : -w ^ 2 ≠ w - w ^ 2 := fun h => hw0 (by linear_combination -h)
    have hB6_card : B6.card = 6 := by
      dsimp only [B6]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hdiff_ne_neg]
      · simp [hmw2_ne_diff, hmw2_ne_ndiff]
      · simp [hw2_ne_mw2, hw2_ne_diff, hw2_ne_ndiff]
      · simp [show -w ≠ -w ^ 2 from fun h => hw_ne_w2 (by linear_combination -h),
          show -w ≠ w ^ 2 from fun h => hw_ne_mw2 (by linear_combination -h),
          hmw_ne_diff, hmw_ne_ndiff]
      · simp [hw_ne_mw, hw_ne_w2, hw_ne_mw2, hw_ne_diff, hw_ne_ndiff]
    have hB6_ne0 : ∀ b ∈ B6, b ≠ 0 := by
      intro b hb
      simp only [B6, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with hb | hb | hb | hb | hb | hb <;> rw [hb]
      · exact hw0
      · exact neg_ne_zero.mpr hw0
      · exact hw2_ne0
      · exact neg_ne_zero.mpr hw2_ne0
      · exact hdiff_ne0
      · exact sub_ne_zero.mpr hw_ne_w2
    have hB6_disj : Disjoint B6 BΩ := by
      rw [Finset.disjoint_left]
      intro b hb6 hbB
      have ⟨_, c, hc_mem, hca, hcb⟩ := (Finset.mem_filter.mp hbB).2
      have ⟨hc0, hc1, hcm1, hc2⟩ := (Finset.mem_filter.mp hc_mem).2
      have hw2_prim : IsPrimitiveRoot (w ^ 2) 3 := hw.pow_of_coprime 2 (by decide)
      simp only [B6, Finset.mem_insert, Finset.mem_singleton] at hb6
      rcases hb6 with hb6 | hb6 | hb6 | hb6 | hb6 | hb6 <;> rw [hb6] at hca hcb
      · exact prove_claim_8 p m k hp hp_odd hm hk hcop hq3_2 F hcard w c hw hca.symm hc2
      · rw [neg_sq] at hca
        exact prove_claim_8 p m k hp hp_odd hm hk hcop hq3_2 F hcard w c hw hca.symm hc2
      · exact prove_claim_8 p m k hp hp_odd hm hk hcop hq3_2 F hcard (w ^ 2) c hw2_prim hca.symm hc2
      · rw [neg_sq] at hca
        exact prove_claim_8 p m k hp hp_odd hm hk hcop hq3_2 F hcard (w ^ 2) c hw2_prim hca.symm hc2
      · -- b = w^2 - w
        have hdiff_sq : (w ^ 2 - w) ^ 2 = -3 := by
          have h4 : w ^ 4 = w := by
            calc w ^ 4 = w ^ 3 * w := by ring
              _ = w := by rw [hw3, one_mul]
          linear_combination h4 + hw2_eq - 2 * hw3
        have hdiff_q1 : (w ^ 2 - w) ^ (q - 1) = -1 := by
          have hwq : w ^ q = w ^ 2 := by
            calc w ^ q = w ^ (q - 1) * w := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
              _ = w ^ 2 := by rw [hw_q1, sq]
          have hw2q : (w ^ 2) ^ q = w := by
            rw [← pow_mul, mul_comm 2 q, pow_mul, hwq]
            calc (w ^ 2) ^ 2 = w ^ 3 * w := by ring
              _ = w := by rw [hw3, one_mul]
          have hdq : (w ^ 2 - w) ^ q = -(w ^ 2 - w) := by
            rw [sub_pow_char_pow, hw2q, hwq]; ring
          have h1 : (w ^ 2 - w) ^ (q - 1) * (w ^ 2 - w) = (-1) * (w ^ 2 - w) := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega), hdq, neg_one_mul]
          exact mul_right_cancel₀ hdiff_ne0 h1
        have h1a : (w ^ 2 - w) ^ 2 * (1 : F) ^ (q - 1) = (1 : F) ^ (q + 1) - 4 := by
          rw [hdiff_sq, one_pow, one_pow, mul_one]; ring
        have h1b : (w ^ 2 - w) ^ (q - 1) = -(1 : F) ^ (q - 1) := by
          rw [hdiff_q1, one_pow]
        rcases boom_c_eq_pm (by omega) hc0 one_ne_zero hca hcb h1a h1b with h1 | hm1
        · exact hc1 h1
        · exact hcm1 hm1
      · -- b = w - w^2 = -(w^2 - w)
        have hdiff_sq : (w - w ^ 2) ^ 2 = -3 := by
          have h4 : w ^ 4 = w := by
            calc w ^ 4 = w ^ 3 * w := by ring
              _ = w := by rw [hw3, one_mul]
          linear_combination h4 + hw2_eq - 2 * hw3
        have hdiff_q1 : (w - w ^ 2) ^ (q - 1) = -1 := by
          have hwq : w ^ q = w ^ 2 := by
            calc w ^ q = w ^ (q - 1) * w := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
              _ = w ^ 2 := by rw [hw_q1, sq]
          have hw2q : (w ^ 2) ^ q = w := by
            rw [← pow_mul, mul_comm 2 q, pow_mul, hwq]
            calc (w ^ 2) ^ 2 = w ^ 3 * w := by ring
              _ = w := by rw [hw3, one_mul]
          have hdq : (w - w ^ 2) ^ q = -(w - w ^ 2) := by
            rw [sub_pow_char_pow, hwq, hw2q]; ring
          have h1 : (w - w ^ 2) ^ (q - 1) * (w - w ^ 2) = (-1) * (w - w ^ 2) := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega), hdq, neg_one_mul]
          exact mul_right_cancel₀ (sub_ne_zero.mpr hw_ne_w2) h1
        have h1a : (w - w ^ 2) ^ 2 * (1 : F) ^ (q - 1) = (1 : F) ^ (q + 1) - 4 := by
          rw [hdiff_sq, one_pow, one_pow, mul_one]; ring
        have h1b : (w - w ^ 2) ^ (q - 1) = -(1 : F) ^ (q - 1) := by
          rw [hdiff_q1, one_pow]
        rcases boom_c_eq_pm (by omega) hc0 one_ne_zero hca hcb h1a h1b with h1 | hm1
        · exact hc1 h1
        · exact hcm1 hm1
    -- Contribution from c = ±1 (S_1 and S_{-1}): 2 pairs for each b ∈ B6, 0 otherwise!
    have hFpow_S1 : Fpow 0 = 0 ∧
        ((Fpow (-w) = w ∧ Fpow (-w ^ 2) = w ^ 2) ∨ (Fpow (-w) = w ^ 2 ∧ Fpow (-w ^ 2) = w)) := by
      refine ⟨zero_pow hd_pos.ne', ?_⟩
      have hFw : Fpow (-w) = w ^ k := by dsimp only [Fpow]; rw [hpow_neg, mul_comm, pow_mul, hw_q1]
      have hFw2 : Fpow (-w ^ 2) = w ^ (2 * k) := by
        dsimp only [Fpow]; rw [hpow_neg, ← pow_mul, show 2 * (k * (q - 1)) = (q - 1) * (2 * k) by ring, pow_mul, hw_q1]
      have hmod3 : k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hmod3 with hk1 | hk2
      · left; rw [hFw, hFw2, hpow_mod k, hk1, pow_one, hpow_mod (2 * k), show (2 * k) % 3 = 2 by omega]; exact ⟨rfl, rfl⟩
      · right; rw [hFw, hFw2, hpow_mod k, hk2, hpow_mod (2 * k), show (2 * k) % 3 = 1 by omega, pow_one]; exact ⟨rfl, rfl⟩
    have hpm1_contrib : ∀ (b : F), b ≠ 0 →
        (Finset.univ.filter (fun xy : F × F =>
          (D1 xy.1 = 1 ∨ D1 xy.1 = -1) ∧ D1 xy.1 = D1 xy.2 ∧ Fpow xy.1 - Fpow xy.2 = b)).card =
        if b ∈ B6 then 2 else 0 := by
      intro b hb0
      let S1set : Finset F := {0, -w, -w ^ 2}
      let Sm1set : Finset F := {-1, w - 1, w ^ 2 - 1}
      let P1 := (S1set ×ˢ S1set).filter (fun xy => Fpow xy.1 - Fpow xy.2 = b)
      let Pm1 := (Sm1set ×ˢ Sm1set).filter (fun xy => Fpow xy.1 - Fpow xy.2 = b)
      have hsplit : Finset.univ.filter (fun xy : F × F =>
          (D1 xy.1 = 1 ∨ D1 xy.1 = -1) ∧ D1 xy.1 = D1 xy.2 ∧ Fpow xy.1 - Fpow xy.2 = b) = P1 ∪ Pm1 := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product, P1, Pm1, S1set, Sm1set]
        have hx1 : D1 x = 1 ↔ x ∈ ({0, -w, -w ^ 2} : Finset F) := by
          have := Finset.ext_iff.mp hS1_eq x; simpa using this
        have hy1 : D1 y = 1 ↔ y ∈ ({0, -w, -w ^ 2} : Finset F) := by
          have := Finset.ext_iff.mp hS1_eq y; simpa using this
        have hxm1 : D1 x = -1 ↔ x ∈ ({-1, w - 1, w ^ 2 - 1} : Finset F) := by
          have := Finset.ext_iff.mp hSm1_eq x; simpa using this
        have hym1 : D1 y = -1 ↔ y ∈ ({-1, w - 1, w ^ 2 - 1} : Finset F) := by
          have := Finset.ext_iff.mp hSm1_eq y; simpa using this
        constructor
        · rintro ⟨h1 | hm1, hD, hF⟩
          · left; exact ⟨⟨hx1.mp h1, hy1.mp (hD.symm.trans h1)⟩, hF⟩
          · right; exact ⟨⟨hxm1.mp hm1, hym1.mp (hD.symm.trans hm1)⟩, hF⟩
        · rintro (⟨⟨hx, hy⟩, hF⟩ | ⟨⟨hx, hy⟩, hF⟩)
          · exact ⟨Or.inl (hx1.mpr hx), (hx1.mpr hx).trans (hy1.mpr hy).symm, hF⟩
          · exact ⟨Or.inr (hxm1.mpr hx), (hxm1.mpr hx).trans (hym1.mpr hy).symm, hF⟩
      have hmem_S1 : ∀ z : F, z ∈ S1set ↔ D1 z = 1 := by
        intro z; have := Finset.ext_iff.mp hS1_eq z; simpa [S1set, D1, Fpow] using this.symm
      have hmem_Sm1 : ∀ z : F, z ∈ Sm1set ↔ D1 z = -1 := by
        intro z; have := Finset.ext_iff.mp hSm1_eq z; simpa [Sm1set, D1, Fpow] using this.symm
      have hdisj_pm : Disjoint P1 Pm1 := by
        rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 hm1
        have hx1 : D1 x = 1 := (hmem_S1 x).mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
        have hxm1 : D1 x = -1 := (hmem_Sm1 x).mp (Finset.mem_product.mp (Finset.mem_filter.mp hm1).1).1
        exact h1ne_neg1 (hx1.symm.trans hxm1)
      have hPm1_eq : Pm1.card = P1.card := by
        refine Finset.card_bij (fun xy _ => (-xy.1 - 1, -xy.2 - 1)) ?_ ?_ ?_
        · intro ⟨x, y⟩ hxy
          have ⟨hprod, hF⟩ := Finset.mem_filter.mp hxy
          have ⟨hx, hy⟩ := Finset.mem_product.mp hprod
          have hxm1 : D1 x = -1 := (hmem_Sm1 x).mp hx
          have hym1 : D1 y = -1 := (hmem_Sm1 y).mp hy
          have hx1 : -x - 1 ∈ S1set := (hmem_S1 _).mpr (by rw [hD1_neg, hxm1]; ring)
          have hy1 : -y - 1 ∈ S1set := (hmem_S1 _).mpr (by rw [hD1_neg, hym1]; ring)
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx1, hy1⟩, ?_⟩
          rw [hFpow_neg, hFpow_neg]
          have h1 : Fpow (x + 1) - Fpow x = -1 := hxm1
          have h2 : Fpow (y + 1) - Fpow y = -1 := hym1
          linear_combination h1 - h2 + hF
        · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ heq
          have hx : x1 = x2 := by linear_combination -(congrArg Prod.fst heq)
          have hy : y1 = y2 := by linear_combination -(congrArg Prod.snd heq)
          exact Prod.ext hx hy
        · intro ⟨x, y⟩ hxy
          have ⟨hprod, hF⟩ := Finset.mem_filter.mp hxy
          have ⟨hx, hy⟩ := Finset.mem_product.mp hprod
          have hx1 : D1 x = 1 := (hmem_S1 x).mp hx
          have hy1 : D1 y = 1 := (hmem_S1 y).mp hy
          have hxm1 : -x - 1 ∈ Sm1set := (hmem_Sm1 _).mpr (by rw [hD1_neg, hx1])
          have hym1 : -y - 1 ∈ Sm1set := (hmem_Sm1 _).mpr (by rw [hD1_neg, hy1])
          refine ⟨(-x - 1, -y - 1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxm1, hym1⟩, ?_⟩,
            Prod.ext (by ring) (by ring)⟩
          rw [hFpow_neg, hFpow_neg]
          have h1 : Fpow (x + 1) - Fpow x = 1 := hx1
          have h2 : Fpow (y + 1) - Fpow y = 1 := hy1
          linear_combination h1 - h2 + hF
      -- Count P1: bijection from (S1set × S1set, x ≠ y) to B6 via (x, y) ↦ Fpow x - Fpow y!
      have hP1_card : P1.card = if b ∈ B6 then 1 else 0 := by
        -- Fpow maps S1set bijectively to V3 := {0, w, w^2}
        let V3 : Finset F := {0, w, w ^ 2}
        have hFpow_bij : Set.BijOn Fpow ↑S1set ↑V3 := by
          have h0f := hFpow_S1.1; have hwf := hFpow_S1.2
          refine ⟨?_, ?_, ?_⟩
          · intro x hx
            simp only [S1set, V3, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hwf with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hx with hx | hx | hx <;> rw [hx] <;> simp [h0f, ha, hb]
          · intro x1 hx1 x2 hx2 heq
            simp only [S1set, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
            rcases hwf with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
              rcases hx1 with hx1 | hx1 | hx1 <;> rcases hx2 with hx2 | hx2 | hx2 <;>
              rw [hx1, hx2] at heq ⊢ <;>
              (simp only [h0f, ha, hb] at heq;
                first | exact absurd heq hw0.symm | exact absurd heq hw0 |
                  exact absurd heq hw2_ne0.symm | exact absurd heq hw2_ne0 |
                  exact absurd heq hw_ne_w2 | exact absurd heq hw_ne_w2.symm)
          · intro y hy
            simp only [V3, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hwf with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hy with hy | hy | hy <;> rw [hy]
            · exact ⟨0, by simp [S1set], h0f⟩
            · exact ⟨-w, by simp [S1set], ha⟩
            · exact ⟨-w ^ 2, by simp [S1set], hb⟩
            · exact ⟨0, by simp [S1set], h0f⟩
            · exact ⟨-w ^ 2, by simp [S1set], hb⟩
            · exact ⟨-w, by simp [S1set], ha⟩
        have hP1_V3 : P1.card = ((V3 ×ˢ V3).filter (fun uv => uv.1 - uv.2 = b)).card := by
          refine Finset.card_bij (fun xy _ => (Fpow xy.1, Fpow xy.2)) ?_ ?_ ?_
          · intro ⟨x, y⟩ hxy
            have ⟨hp', hf⟩ := Finset.mem_filter.mp hxy
            have ⟨hx, hy⟩ := Finset.mem_product.mp hp'
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hFpow_bij.mapsTo hx, hFpow_bij.mapsTo hy⟩, hf⟩
          · intro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
            have ⟨hx1, hy1⟩ := Finset.mem_product.mp (Finset.mem_filter.mp h1).1
            have ⟨hx2, hy2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp h2).1
            exact Prod.ext (hFpow_bij.injOn hx1 hx2 (congrArg Prod.fst heq))
              (hFpow_bij.injOn hy1 hy2 (congrArg Prod.snd heq))
          · intro ⟨u, v⟩ huv
            have ⟨hp', hf⟩ := Finset.mem_filter.mp huv
            have ⟨hu, hv⟩ := Finset.mem_product.mp hp'
            obtain ⟨x, hx, hFx⟩ := hFpow_bij.surjOn hu
            obtain ⟨y, hy, hFy⟩ := hFpow_bij.surjOn hv
            exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, by rw [hFx, hFy]; exact hf⟩,
              Prod.ext hFx hFy⟩
        rw [hP1_V3]
        -- On V3 × V3, u - v takes each of the 6 distinct values in B6 once (and 0 on diagonal)
        let fsub : F × F → F := fun uv => uv.1 - uv.2
        have hoff_card : ((V3 ×ˢ V3).filter (fun uv => uv.1 ≠ uv.2)).card = 6 := by
          have hV3_card : V3.card = 3 := by
            dsimp only [V3]
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hw_ne_w2]
            · simp [hw0.symm, hw2_ne0.symm]
          have hdiag : (V3 ×ˢ V3).filter (fun uv => uv.1 = uv.2) = V3.image (fun u => (u, u)) := by
            ext ⟨u, v⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
            constructor
            · rintro ⟨⟨hu, _⟩, rfl⟩; exact ⟨u, hu, rfl⟩
            · rintro ⟨t, ht, hEq⟩; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact ⟨⟨ht, ht⟩, rfl⟩
          have hcomp := Finset.card_filter_add_card_filter_not (s := V3 ×ˢ V3) (p := fun uv : F × F => uv.1 = uv.2)
          have hne_eq : (V3 ×ˢ V3).filter (fun uv => ¬ uv.1 = uv.2) = (V3 ×ˢ V3).filter (fun uv => uv.1 ≠ uv.2) :=
            Finset.filter_congr (fun _ _ => Iff.rfl)
          have hdiag_card : (V3.image (fun u => (u, u))).card = 3 := by
            rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h), hV3_card]
          rw [hdiag, hdiag_card, hne_eq, Finset.card_product, hV3_card] at hcomp
          omega
        have hoff_maps : ∀ uv ∈ (V3 ×ˢ V3).filter (fun uv => uv.1 ≠ uv.2), fsub uv ∈ B6 := by
          intro ⟨u, v⟩ huv
          have ⟨huvp, hne⟩ := Finset.mem_filter.mp huv
          have ⟨hu, hv⟩ := Finset.mem_product.mp huvp
          simp only [V3, B6, fsub, Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
          rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> rw [hu, hv] at hne ⊢
          · exact absurd rfl hne
          · right; left; ring
          · right; right; right; left; ring
          · left; ring
          · exact absurd rfl hne
          · right; right; right; right; right; ring
          · right; right; left; ring
          · right; right; right; right; left; ring
          · exact absurd rfl hne
        have hoff_surj : ∀ z ∈ B6, ∃ uv ∈ (V3 ×ˢ V3).filter (fun uv => uv.1 ≠ uv.2), fsub uv = z := by
          intro z hz
          simp only [B6, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz | hz | hz | hz | hz <;> rw [hz]
          · exact ⟨(w, 0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by simp [V3], by simp [V3]⟩, hw0⟩, by dsimp [fsub]; ring⟩
          · exact ⟨(0, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by simp [V3], by simp [V3]⟩, hw0.symm⟩, by dsimp [fsub]; ring⟩
          · exact ⟨(w ^ 2, 0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by simp [V3], by simp [V3]⟩, hw2_ne0⟩, by dsimp [fsub]; ring⟩
          · exact ⟨(0, w ^ 2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by simp [V3], by simp [V3]⟩, hw2_ne0.symm⟩, by dsimp [fsub]; ring⟩
          · exact ⟨(w ^ 2, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by simp [V3], by simp [V3]⟩, hw_ne_w2.symm⟩, rfl⟩
          · exact ⟨(w, w ^ 2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by simp [V3], by simp [V3]⟩, hw_ne_w2⟩, rfl⟩
        have hoff_sum := Finset.card_eq_sum_card_fiberwise (f := fsub)
          (s := (V3 ×ˢ V3).filter (fun uv => uv.1 ≠ uv.2)) (t := B6) hoff_maps
        have hoff_ge1 : ∀ z ∈ B6, 1 ≤ (((V3 ×ˢ V3).filter (fun uv => uv.1 ≠ uv.2)).filter (fun uv => fsub uv = z)).card := by
          intro z hz
          obtain ⟨uv, huv, hfz⟩ := hoff_surj z hz
          exact Finset.card_pos.mpr ⟨uv, Finset.mem_filter.mpr ⟨huv, hfz⟩⟩
        have hoff_eq1 : ∀ z ∈ B6, (((V3 ×ˢ V3).filter (fun uv => uv.1 ≠ uv.2)).filter (fun uv => fsub uv = z)).card = 1 := by
          intro z hz
          by_contra hne1
          have hgt : 1 < (((V3 ×ˢ V3).filter (fun uv => uv.1 ≠ uv.2)).filter (fun uv => fsub uv = z)).card :=
            lt_of_le_of_ne (hoff_ge1 z hz) (Ne.symm hne1)
          have hstrict : ∑ _x ∈ B6, 1 < ∑ x ∈ B6, (((V3 ×ˢ V3).filter (fun uv => uv.1 ≠ uv.2)).filter (fun uv => fsub uv = x)).card :=
            Finset.sum_lt_sum hoff_ge1 ⟨z, hz, hgt⟩
          rw [← hoff_sum, hoff_card, Finset.sum_const, smul_eq_mul, mul_one, hB6_card] at hstrict
          omega
        have hfilt_eq : (V3 ×ˢ V3).filter (fun uv => uv.1 - uv.2 = b) =
            ((V3 ×ˢ V3).filter (fun uv => uv.1 ≠ uv.2)).filter (fun uv => fsub uv = b) := by
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, fsub]
          constructor
          · intro ⟨huv, hsub⟩
            refine ⟨⟨huv, ?_⟩, hsub⟩
            intro heq; rw [heq, sub_self] at hsub; exact hb0 hsub.symm
          · exact fun ⟨⟨huv, _⟩, hsub⟩ => ⟨huv, hsub⟩
        rw [hfilt_eq]
        split_ifs with hb6
        · exact hoff_eq1 b hb6
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro uv huv hfb
          exact hb6 (hfb ▸ hoff_maps uv huv)
      rw [hsplit, Finset.card_union_of_disjoint hdisj_pm, hPm1_eq, hP1_card]
      split_ifs <;> omega
    -- Total betaF for b ≠ 0
    have hbeta : ∀ b : F, b ≠ 0 → betaF k q b = if b ∈ B6 ∪ BΩ then 2 else 0 := by
      intro b hb0
      let S_all := Finset.univ.filter (fun xy : F × F =>
        Fpow xy.1 - Fpow xy.2 = b ∧ Fpow (xy.1 + 1) - Fpow (xy.2 + 1) = b)
      let S_Ω := Finset.univ.filter (fun xy : F × F =>
        D1 xy.1 ∈ Ω2 ∧ D1 xy.1 = D1 xy.2 ∧ Fpow xy.1 - Fpow xy.2 = b)
      let S_pm := Finset.univ.filter (fun xy : F × F =>
        (D1 xy.1 = 1 ∨ D1 xy.1 = -1) ∧ D1 xy.1 = D1 xy.2 ∧ Fpow xy.1 - Fpow xy.2 = b)
      have hS_eq : S_all = S_Ω ∪ S_pm := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S_all, S_Ω, S_pm, hboom_eq]
        constructor
        · intro ⟨hD, hF⟩
          have hxy_ne : x ≠ y := by intro heq; subst heq; rw [sub_self] at hF; exact hb0 hF.symm
          set c := D1 x with hc_def
          have hc0 : c ≠ 0 := by
            intro h0
            have hxF := hD1_zero_Fpow x (hc_def ▸ h0)
            have hyF := hD1_zero_Fpow y (hD.symm.trans (hc_def ▸ h0))
            rw [hxF, hyF, sub_self] at hF; exact hb0 hF.symm
          by_cases hc1 : c = 1
          · right; exact ⟨Or.inl hc1, hD, hF⟩
          · by_cases hcm1 : c = -1
            · right; exact ⟨Or.inr hcm1, hD, hF⟩
            · left
              have hge2 : 2 ≤ deltaF k q c := by
                have hsub : ({x, y} : Finset F) ⊆ Finset.univ.filter (fun z : F => D1 z = c) := by
                  intro z hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  rcases hz with rfl | rfl
                  · exact hc_def.symm
                  · exact hD.symm
                have := Finset.card_le_card hsub
                rw [Finset.card_pair hxy_ne] at this
                exact this
              have hle2 := hδ_le2_outside c hc0 hc1 hcm1
              exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0, hc1, hcm1, by omega⟩, hD, hF⟩
        · rintro (⟨_, hD, hF⟩ | ⟨_, hD, hF⟩) <;> exact ⟨hD, hF⟩
      have hS_disj : Disjoint S_Ω S_pm := by
        rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2
        have hΩ := (Finset.mem_filter.mp h1).2.1
        have hpm := (Finset.mem_filter.mp h2).2.1
        have ⟨_, hc1, hcm1, _⟩ := (Finset.mem_filter.mp hΩ).2
        rcases hpm with h | h
        · exact hc1 h
        · exact hcm1 h
      unfold betaF
      change S_all.card = _
      rw [hS_eq, Finset.card_union_of_disjoint hS_disj, hΩ2_contrib b hb0, hpm1_contrib b hb0]
      by_cases hb6 : b ∈ B6
      · have hbnotΩ : b ∉ BΩ := Finset.disjoint_left.mp hB6_disj hb6
        simp [hb6, hbnotΩ]
      · by_cases hbΩ : b ∈ BΩ
        · simp [hb6, hbΩ]
        · simp [hb6, hbΩ]
    have hU_sub : B6 ∪ BΩ ⊆ Finset.univ.erase (0 : F) := by
      intro b hb
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rcases Finset.mem_union.mp hb with h6 | hΩ
      · exact hB6_ne0 b h6
      · exact (Finset.mem_filter.mp hΩ).2.1
    have hnu2 : nuF k q F 2 = (B6 ∪ BΩ).card := by
      unfold nuF
      congr 1
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hb0, hb2⟩
        rw [hbeta b hb0] at hb2
        by_contra hnot; simp [hnot] at hb2
      · intro hbU
        have hb0 : b ≠ 0 := (Finset.mem_erase.mp (hU_sub hbU)).1
        exact ⟨hb0, by rw [hbeta b hb0, if_pos hbU]⟩
    have hnu0 : nuF k q F 0 = (Finset.univ.erase (0 : F)).card - (B6 ∪ BΩ).card := by
      unfold nuF
      have hset : Finset.univ.filter (fun b : F => b ≠ 0 ∧ betaF k q b = 0) =
          (Finset.univ.erase (0 : F)) \ (B6 ∪ BΩ) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · intro ⟨hb0, hb0'⟩
          refine ⟨⟨hb0, trivial⟩, ?_⟩
          intro hbU; rw [hbeta b hb0, if_pos hbU] at hb0'; omega
        · intro ⟨⟨hb0, _⟩, hbnot⟩
          exact ⟨hb0, by rw [hbeta b hb0, if_neg hbnot]⟩
      rw [hset, Finset.card_sdiff_of_subset hU_sub]
    have hU_card : (B6 ∪ BΩ).card = (q ^ 2 - 1) / 2 - 2 * q + 6 := by
      rw [Finset.card_union_of_disjoint hB6_disj, hB6_card, hBΩ_card, hΩ2_card]; omega
    have hge2q : 2 * q ≤ (q ^ 2 - 1) / 2 := by
      have hq5 : 5 ≤ q := by omega
      have h1 : 4 * q + 1 ≤ q ^ 2 := by
        have hsq : 5 * q ≤ q * q := Nat.mul_le_mul_right q hq5
        rw [sq]; omega
      omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hnu0, herase, hU_card]; omega
    · rw [hnu2, hU_card]
    · intro i hi0 hi2
      unfold nuF
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _ ⟨hb0, hbi⟩
      rw [hbeta b hb0] at hbi
      split_ifs at hbi <;> omega
  · intro hne2
    have ⟨hδ1, hδm1, hΩ2_card⟩ := hpm1.1 hne2
    have hbeta : ∀ b : F, b ≠ 0 → betaF k q b = if b ∈ BΩ then 2 else 0 := by
      intro b hb0
      have hS_eq : Finset.univ.filter (fun xy : F × F =>
          Fpow xy.1 - Fpow xy.2 = b ∧ Fpow (xy.1 + 1) - Fpow (xy.2 + 1) = b) =
          Finset.univ.filter (fun xy : F × F =>
            D1 xy.1 ∈ Ω2 ∧ D1 xy.1 = D1 xy.2 ∧ Fpow xy.1 - Fpow xy.2 = b) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hboom_eq]
        constructor
        · intro ⟨hD, hF⟩
          have hxy_ne : x ≠ y := by intro heq; subst heq; rw [sub_self] at hF; exact hb0 hF.symm
          set c := D1 x with hc_def
          have hc0 : c ≠ 0 := by
            intro h0
            have hxF := hD1_zero_Fpow x (hc_def ▸ h0)
            have hyF := hD1_zero_Fpow y (hD.symm.trans (hc_def ▸ h0))
            rw [hxF, hyF, sub_self] at hF; exact hb0 hF.symm
          have hge2 : 2 ≤ deltaF k q c := by
            have hsub : ({x, y} : Finset F) ⊆ Finset.univ.filter (fun z : F => D1 z = c) := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases hz with rfl | rfl
              · exact hc_def.symm
              · exact hD.symm
            have := Finset.card_le_card hsub
            rw [Finset.card_pair hxy_ne] at this
            exact this
          have hc1 : c ≠ 1 := by intro h1; rw [h1, hδ1] at hge2; omega
          have hcm1 : c ≠ -1 := by intro hm1; rw [hm1, hδm1] at hge2; omega
          have hle2 := hδ_le2_outside c hc0 hc1 hcm1
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0, hc1, hcm1, by omega⟩, hD, hF⟩
        · exact fun ⟨_, hD, hF⟩ => ⟨hD, hF⟩
      unfold betaF
      change (Finset.univ.filter (fun xy : F × F =>
        Fpow xy.1 - Fpow xy.2 = b ∧ Fpow (xy.1 + 1) - Fpow (xy.2 + 1) = b)).card = _
      rw [hS_eq, hΩ2_contrib b hb0]
    have hBΩ_sub : BΩ ⊆ Finset.univ.erase (0 : F) :=
      fun b hb => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hb).2.1, Finset.mem_univ _⟩
    have hnu2 : nuF k q F 2 = BΩ.card := by
      unfold nuF
      congr 1
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hb0, hb2⟩
        rw [hbeta b hb0] at hb2
        by_contra hnot; simp [hnot] at hb2
      · intro hbΩ
        have hb0 : b ≠ 0 := (Finset.mem_filter.mp hbΩ).2.1
        exact ⟨hb0, by rw [hbeta b hb0, if_pos hbΩ]⟩
    have hnu0 : nuF k q F 0 = (Finset.univ.erase (0 : F)).card - BΩ.card := by
      unfold nuF
      have hset : Finset.univ.filter (fun b : F => b ≠ 0 ∧ betaF k q b = 0) =
          (Finset.univ.erase (0 : F)) \ BΩ := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · intro ⟨hb0, hb0'⟩
          refine ⟨⟨hb0, trivial⟩, ?_⟩
          intro hbΩ; rw [hbeta b hb0, if_pos hbΩ] at hb0'; omega
        · intro ⟨⟨hb0, _⟩, hbnot⟩
          exact ⟨hb0, by rw [hbeta b hb0, if_neg hbnot]⟩
      rw [hset, Finset.card_sdiff_of_subset hBΩ_sub]
    have hge2q1 : 2 * (q - 1) ≤ (q ^ 2 - 1) / 2 := by
      have h1 : 4 * (q - 1) + 1 ≤ q ^ 2 := by
        rw [sq]
        have hq_cases : q = 3 ∨ 4 ≤ q := by omega
        rcases hq_cases with h3 | h4
        · rw [h3]; norm_num
        · have hsq : 4 * q ≤ q * q := Nat.mul_le_mul_right q h4
          omega
      omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hnu0, herase, hBΩ_card, hΩ2_card]; omega
    · rw [hnu2, hBΩ_card, hΩ2_card]
    · intro i hi0 hi2
      unfold nuF
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _ ⟨hb0, hbi⟩
      rw [hbeta b hb0] at hbi
      split_ifs at hbi <;> omega

end Audit.A3394
