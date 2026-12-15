import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3834s1

noncomputable def Wval (wN : ℕ) : ℕ :=
  ∏ q ∈ Finset.filter Nat.Prime (Finset.range (wN + 1)), q

noncomputable def omegaVal (wN : ℕ) (s : ℕ) (h : Fin s → ℤ) (X : Finset (Fin s)) (p : ℕ) : ℝ :=
  ((Finset.univ.filter (fun x : Fin p => ∀ i ∈ X, ((Wval wN : ℤ) * ((x.val : ℤ) + h i) + 1) % (p : ℤ) = 0)).card : ℝ) / (p : ℝ)

noncomputable def EpVal (wN : ℕ) (s : ℕ) (h : Fin s → ℤ) (p : ℕ) (u v : Fin s → ℝ) : ℝ :=
  ∑ A ∈ Finset.powerset Finset.univ, ∑ B ∈ Finset.powerset Finset.univ,
    ((-1 : ℝ) ^ (A.card + B.card)) * omegaVal wN s h (A ∪ B) p *
      (p : ℝ) ^ (-(∑ j ∈ A, u j + ∑ j ∈ B, v j))

noncomputable def DeltaVal (s : ℕ) (h : Fin s → ℤ) : ℕ :=
  ∏ i ∈ Finset.univ, ∏ j ∈ Finset.univ.filter (fun j => i < j), (h i - h j).natAbs

def claim_1 : Prop :=
  ∀ (N wN s : ℕ), Nat.Prime N → ∀ (h : Fin s → ℤ) (X : Finset (Fin s)) (p : ℕ),
    Nat.Prime p →
    ((X.Nonempty → p ≤ wN → omegaVal wN s h X p = 0) ∧
    (p ≤ wN → ∀ u v : Fin s → ℝ, EpVal wN s h p u v = 1) ∧
    (wN < p →
      (X.card = 1 → omegaVal wN s h X p = (p : ℝ)⁻¹) ∧
      (2 ≤ X.card → omegaVal wN s h X p ≤ (p : ℝ)⁻¹ ∧ (¬ (p ∣ DeltaVal s h) → omegaVal wN s h X p = 0))))

end Audit.A3834s1
