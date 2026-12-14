import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3804s6

def gcNat (q n ℓ : ℕ) : ℕ :=
  (∏ i ∈ Finset.range ℓ, (q ^ (n - i) - 1)) / (∏ i ∈ Finset.range ℓ, (q ^ (ℓ - i) - 1))
noncomputable def distSub (F : Type) (W : Type) [Field F] [AddCommGroup W] [Module F W] (A B : Submodule F W) : ℕ :=
  Module.finrank F ↥(A ⊔ B) - Module.finrank F ↥(A ⊓ B)
noncomputable def sphereCard (F : Type) (W : Type) [Field F] [AddCommGroup W] [Module F W] (ℓ : ℕ) (V : Submodule F W) (t : ℕ) : ℕ :=
  Nat.card {U : Submodule F W // Module.finrank F ↥U = ℓ ∧ distSub F W U V ≤ 2 * t}
noncomputable def pCard (F : Type) (W : Type) [Field F] [AddCommGroup W] [Module F W] (ℓ : ℕ) : ℕ :=
  Nat.card {U : Submodule F W // Module.finrank F ↥U = ℓ}
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (W : Type) [AddCommGroup W] [Module F W] [Fintype W] [DecidableEq W]
    (N ℓ t : ℕ) (hN : Module.finrank F W = N) (hℓ : ℓ ≤ N)
    (C : Set (Submodule F W))
    (hC : ∀ U ∈ C, Module.finrank F ↥U = ℓ)
    (hD : ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → 2 * t ≤ distSub F W X Y)
    (V : Submodule F W) (hV : Module.finrank F ↥V = ℓ),
    let q := Fintype.card F
    let s := (t - 1) / 2
    ((Nat.card ↥C : ℝ) ≤ (pCard F W ℓ : ℝ) / (sphereCard F W ℓ V s : ℝ) ∧
      (pCard F W ℓ : ℝ) / (sphereCard F W ℓ V s : ℝ) = (gcNat q N ℓ : ℝ) / (sphereCard F W ℓ V s : ℝ) ∧
      (gcNat q N ℓ : ℝ) / (sphereCard F W ℓ V s : ℝ) < (gcNat q N ℓ : ℝ) / ((q : ℝ) ^ (s ^ 2) * (gcNat q ℓ s : ℝ) * (gcNat q (N - ℓ) s : ℝ)) ∧
      (gcNat q N ℓ : ℝ) / ((q : ℝ) ^ (s ^ 2) * (gcNat q ℓ s : ℝ) * (gcNat q (N - ℓ) s : ℝ)) < 4 * (q : ℝ) ^ ((ℓ - s) * (N - s - ℓ))) ∧
    (∃ C' : Set (Submodule F W),
      (∀ U ∈ C', Module.finrank F ↥U = ℓ) ∧
      (∀ X ∈ C', ∀ Y ∈ C', X ≠ Y → 2 * t ≤ distSub F W X Y) ∧
      ((Nat.card ↥C : ℝ) ≥ (pCard F W ℓ : ℝ) / (sphereCard F W ℓ V (t - 1) : ℝ) ∧
        (pCard F W ℓ : ℝ) / (sphereCard F W ℓ V (t - 1) : ℝ) = (gcNat q N ℓ : ℝ) / (sphereCard F W ℓ V (t - 1) : ℝ) ∧
        (gcNat q N ℓ : ℝ) / (sphereCard F W ℓ V (t - 1) : ℝ) > (gcNat q N ℓ : ℝ) / (((t - 1 : ℕ) : ℝ) * (q : ℝ) ^ ((t - 1) ^ 2) * (gcNat q ℓ t : ℝ) * (gcNat q (N - ℓ) (t - 1) : ℝ)) ∧
        (gcNat q N ℓ : ℝ) / (((t - 1 : ℕ) : ℝ) * (q : ℝ) ^ ((t - 1) ^ 2) * (gcNat q ℓ t : ℝ) * (gcNat q (N - ℓ) (t - 1) : ℝ)) > (1 / (16 * (t : ℝ))) * (q : ℝ) ^ ((ℓ - t + 1) * (N - t - ℓ + 1))))

end Audit.A3804s6
