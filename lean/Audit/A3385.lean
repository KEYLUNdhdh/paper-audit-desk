import Mathlib

set_option autoImplicit false

namespace Audit.A3385

noncomputable def probBij (t : ℕ) : ℝ := (Nat.factorial t : ℝ) / (t : ℝ) ^ t

noncomputable def probSplit {s : ℕ} (m : ℕ) (k : Fin s → ℕ) : ℝ :=
  (Nat.factorial m : ℝ) / ((m : ℝ) ^ m * ∏ i, (Nat.factorial (k i) : ℝ)) *
    ∏ i, (k i : ℝ) ^ (k i)

def claim_1 : Prop :=
  ∀ (m s : ℕ) (k : Fin s → ℕ), (∑ i, k i) = m →
    probBij m = probSplit m k * ∏ i, probBij (k i)

def claim_2 : Prop :=
  ∀ (m s : ℕ) (k : Fin s → ℕ), (∑ i, k i) = m →
    probSplit m k = probBij m * ∏ i, ((k i : ℝ) ^ (k i) / (Nat.factorial (k i) : ℝ))

def claim_3 : Prop :=
  ∀ (s : ℕ) (k : Fin s → ℕ),
    (∏ i, ((k i : ℝ) ^ (k i) / (Nat.factorial (k i) : ℝ))) * (∏ i, probBij (k i)) = 1

def claim_4 : Prop :=
  ∀ (m s : ℕ) (k : Fin s → ℕ), (∑ i, k i) = m →
    probBij m * (∏ i, ((k i : ℝ) ^ (k i) / (Nat.factorial (k i) : ℝ))) *
      (∏ i, probBij (k i)) = probBij m

theorem powNat_ne_zero (t : ℕ) : (t : ℝ) ^ t ≠ 0 := by
  cases t with
  | zero => simp
  | succ n =>
    have h : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    exact ne_of_gt (pow_pos h _)

theorem fact_ne_zero (t : ℕ) : (Nat.factorial t : ℝ) ≠ 0 := by
  exact_mod_cast (Nat.factorial_pos t).ne'

theorem prod_pow_ne_zero {s : ℕ} (k : Fin s → ℕ) :
    (∏ i, (k i : ℝ) ^ (k i)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => powNat_ne_zero (k i))

theorem prod_fact_ne_zero {s : ℕ} (k : Fin s → ℕ) :
    (∏ i, (Nat.factorial (k i) : ℝ)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => fact_ne_zero (k i))

theorem prove_claim_2 : claim_2 := by
  intro m s k _hs
  unfold probSplit probBij
  rw [Finset.prod_div_distrib]
  field_simp [powNat_ne_zero m, prod_pow_ne_zero k, prod_fact_ne_zero k]

theorem prove_claim_3 : claim_3 := by
  intro s k
  have h1 : (∏ i, probBij (k i)) =
      (∏ i, (Nat.factorial (k i) : ℝ)) / (∏ i, (k i : ℝ) ^ (k i)) := by
    unfold probBij
    rw [Finset.prod_div_distrib]
  rw [Finset.prod_div_distrib, h1]
  field_simp [prod_pow_ne_zero k, prod_fact_ne_zero k]

theorem prove_claim_4 : claim_4 := by
  intro m s k _hs
  have h3 := prove_claim_3 (s := s) (k := k)
  calc probBij m * (∏ i, ((k i : ℝ) ^ (k i) / (Nat.factorial (k i) : ℝ))) *
        (∏ i, probBij (k i))
      = probBij m * ((∏ i, ((k i : ℝ) ^ (k i) / (Nat.factorial (k i) : ℝ))) *
        (∏ i, probBij (k i))) := by ring
    _ = probBij m * 1 := by rw [h3]
    _ = probBij m := mul_one _

theorem prove_claim_1 : claim_1 := by
  intro m s k hs
  have h2 := prove_claim_2 (m := m) (s := s) (k := k) hs
  have h4 := prove_claim_4 (m := m) (s := s) (k := k) hs
  calc probBij m
      = probBij m * (∏ i, ((k i : ℝ) ^ (k i) / (Nat.factorial (k i) : ℝ))) *
        (∏ i, probBij (k i)) := h4.symm
    _ = (probBij m * ∏ i, ((k i : ℝ) ^ (k i) / (Nat.factorial (k i) : ℝ))) *
        (∏ i, probBij (k i)) := by ring
    _ = probSplit m k * ∏ i, probBij (k i) := by rw [← h2]

end Audit.A3385
