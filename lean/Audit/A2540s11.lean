import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2540s11

noncomputable def epsK (k : ℕ) : ℝ :=
  1 / ((2 : ℝ) ^ k * ((k + 4).factorial : ℝ))

def DeltaVal2 (h : ℕ → ℤ) (m : ℕ) : ℤ :=
  ∏ i ∈ Finset.range m, ∏ j ∈ Finset.range m, (if i < j then |h i - h j| else 1)

noncomputable def avgTau (τ : ℤ → ℝ) (N : ℕ) (q : ℝ) : ℝ :=
  if (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n => n ≠ 0) = ∅ then 0
  else (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n => n ≠ 0)).sum
    (fun n => if 0 ≤ τ n then Real.rpow (τ n) q else 0)) /
    (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n => n ≠ 0)).card : ℝ)

noncomputable def prodPrimeDiv (C : ℝ) (Δ : ℤ) : ℝ :=
  ∏ p ∈ (DeltaVal2 (fun _ => 0) 0).natAbs.divisors, (1 : ℝ)

def claim_1 : Prop :=
  ∀ (N k m : ℕ), Nat.Prime N → 1 ≤ m →
    ∃ τ : ℤ → ℝ,
      (∀ n : ℤ, 0 ≤ τ n) ∧
      (∀ n : ℤ, n ≠ 0 → 1 ≤ τ n) ∧
      (∃ C : ℝ, 0 ≤ C ∧
        ∀ (j : ℕ) (h : ℕ → ℤ),
          (∀ i, i < j → epsK k * (N : ℝ) ≤ (h i : ℝ) ∧ (h i : ℝ) ≤ 2 * epsK k * (N : ℝ)) →
          (∀ i, i < j → ∀ i', i' < j → i ≠ i' → h i ≠ h i') →
          (∏ p ∈ ((DeltaVal2 h m).natAbs.divisors.filter Nat.Prime),
            (1 + C * Real.rpow (p : ℝ) (-(1 / 2 : ℝ)))) ≤
            ∑ i ∈ Finset.range m, ∑ j' ∈ Finset.range m,
              (if i < j' then τ (h i - h j') else 0)) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 ≤ Cq ∧ avgTau τ N q ≤ Cq)

end Audit.A2540s11
