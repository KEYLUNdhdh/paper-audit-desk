import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s12

noncomputable def E2mFun {H : Type*} [Fintype H] [DecidableEq H] [AddCommGroup H] (ω : H → ℝ) (Γ : Finset H) (m : ℕ) : ℝ :=
  ∑ u : Fin m → H, ∑ v : Fin m → H,
    (∏ i : Fin m, ω (u i)) * (∏ i : Fin m, ω (v i)) *
      (if ((∑ i : Fin m, u i) - (∑ i : Fin m, v i)) ∈ Γ then (1 : ℝ) else 0)
noncomputable def EsharpFun {H : Type*} [Fintype H] [DecidableEq H] [AddCommGroup H] (ω : H → ℝ) (Γ : Finset H) (t1 t2 : ℕ) : ℝ :=
  ∑ Δ1 ∈ Finset.powersetCard t1 (Finset.univ : Finset H),
    ∑ Δ2 ∈ Finset.powersetCard t2 (Finset.univ : Finset H),
      if Disjoint Δ1 Δ2 then
        (∏ γ ∈ Δ1 ∪ Δ2, ω γ) * (if ((∑ γ ∈ Δ1, γ) - (∑ γ ∈ Δ2, γ)) ∈ Γ then (1 : ℝ) else 0)
      else 0
noncomputable def L2Norm {H : Type*} [Fintype H] (ω : H → ℝ) : ℝ :=
  Real.sqrt (∑ γ : H, (ω γ) ^ 2)
noncomputable def claim_1 : Prop :=
  ∀ {H : Type*} [Fintype H] [DecidableEq H] [AddCommGroup H] (Γ : Finset H) (ω : H → ℝ) (m : ℕ),
    (∀ γ : H, 0 ≤ ω γ) → 2 ≤ m →
    E2mFun ω Γ m ≤ (2 : ℝ) ^ (4 * m) * ((Nat.factorial m : ℝ)) ^ 2 * (L2Norm ω) ^ (2 * m) *
      ∑ t1 ∈ Finset.range (m + 1), ∑ t2 ∈ Finset.range (m + 1),
        ((L2Norm ω) ^ (t1 + t2))⁻¹ /
          Real.sqrt (((Nat.factorial (m - t1) : ℝ)) * ((Nat.factorial (m - t2) : ℝ))) *
          ⨆ lam : H, EsharpFun ω (Γ.image (fun γ => γ + lam)) t1 t2

end Audit.A3491s12
