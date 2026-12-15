import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3804s7

noncomputable def sdim (F : Type) [Field F] (N : ℕ) (X : Submodule F (Fin N → F)) : ℕ :=
  Module.finrank F X

noncomputable def sdist (F : Type) [Field F] (N : ℕ) (A B : Submodule F (Fin N → F)) : ℕ :=
  sdim F N (A ⊔ B) - sdim F N (A ⊓ B)

noncomputable def minDist (F : Type) [Field F] (N : ℕ) (C : Set (Submodule F (Fin N → F))) : ℕ :=
  sInf {n : ℕ | ∃ X ∈ C, ∃ Y ∈ C, X ≠ Y ∧ n = sdist F N X Y}

noncomputable def codeRate (q N ℓ k : ℕ) : ℝ :=
  (Real.log k / Real.log q) / ((N : ℝ) * (ℓ : ℝ))

noncomputable def normDist (d ℓ : ℕ) : ℝ :=
  (d : ℝ) / (2 * (ℓ : ℝ))

noncomputable def claim_1 : Prop :=
  ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
    ∀ (q N ℓ : ℕ), 1 < q → 0 < ℓ → ℓ < N →
      ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = q →
        ∀ (C : Set (Submodule F (Fin N → F))),
          (∀ X ∈ C, sdim F N X = ℓ) → C.Nonempty →
            let δ : ℝ := normDist (minDist F N C) ℓ
            let lam : ℝ := (ℓ : ℝ) / (N : ℝ)
            let R : ℝ := codeRate q N ℓ (Nat.card C)
            R ≤ (1 - δ / 2) * (1 - lam * (1 + δ / 2)) + o N ∧
            ∃ C' : Set (Submodule F (Fin N → F)),
              (∀ X ∈ C', sdim F N X = ℓ) ∧ C'.Nonempty ∧
              normDist (minDist F N C') ℓ = δ ∧
              codeRate q N ℓ (Nat.card C') ≥ (1 - δ) * (1 - lam * (δ + 1)) + o N

end Audit.A3804s7
