import Mathlib

set_option autoImplicit false

namespace Audit.A3049s1

def detAext {I : Type} [Fintype I] [DecidableEq I] (r : ℕ) (eps : I → ℕ)
    (A : Matrix I I ℤ) (Bmat : Matrix (Fin r) I ℤ) : ℚ :=
  Matrix.det (Matrix.fromBlocks (fun i j => (A i j : ℚ))
    (fun i s => (Bmat s i : ℚ) / (eps i : ℚ)) (fun s j => (Bmat s j : ℚ)) 0)

def Pcond {I : Type} {r : ℕ} {H : Type} [AddCommGroup H] [Module ℚ H]
    (hi : I → H) (ds : Fin r → H) (lam : H →ₗ[ℚ] ℚ) : Prop :=
  (∀ i, ∃ z : ℤ, lam (hi i) = (z : ℚ)) ∧ (∀ s, ∃ z : ℤ, lam (ds s) = (z : ℚ))

def Pvcond {I : Type} {r : ℕ} {H : Type} [AddCommGroup H] [Module ℚ H]
    (alpha : I → (H →ₗ[ℚ] ℚ)) (form : H →ₗ[ℚ] H →ₗ[ℚ] ℚ)
    (ds : Fin r → H) (h : H) : Prop :=
  (∀ i, ∃ z : ℤ, alpha i h = (z : ℚ)) ∧ (∀ s, ∃ z : ℤ, form (ds s) h = (z : ℚ))

def claim_1 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (r : ℕ)
    (H : Type) [AddCommGroup H] [Module ℚ H]
    (hi : I → H) (ds : Fin r → H)
    (eps : I → ℕ) (A : Matrix I I ℤ) (Bmat : Matrix (Fin r) I ℤ)
    (alpha : I → (H →ₗ[ℚ] ℚ))
    (form : H →ₗ[ℚ] H →ₗ[ℚ] ℚ)
    (pairingDual : (H →ₗ[ℚ] ℚ) →ₗ[ℚ] (H →ₗ[ℚ] ℚ) →ₗ[ℚ] ℚ),
    LinearIndependent ℚ (Sum.elim hi ds) →
    Submodule.span ℚ (Set.range (Sum.elim hi ds)) = ⊤ →
    (∀ i, eps i ≠ 0) →
    (∀ m : ℕ, (∀ i, m ∣ eps i) → m = 1) →
    (∀ i j, (eps i : ℤ) * A i j = (eps j : ℤ) * A j i) →
    (∀ i j, alpha j (hi i) = (A i j : ℚ)) →
    (∀ s i, alpha i (ds s) = (Bmat s i : ℚ)) →
    (∀ x : H, (∀ i, alpha i x = 0) → ∃ c : Fin r → ℚ, x = ∑ s, c s • ds s) →
    (∀ c : I → ℚ, (∑ i, c i • alpha i) = 0 → ∀ i, c i = 0) →
    (∀ x y, form x y = form y x) →
    (∀ x, (∀ y, form x y = 0) → x = 0) →
    (∀ i h, form (hi i) h = alpha i h / (eps i : ℚ)) →
    (∀ s t, form (ds s) (ds t) = 0) →
    (∀ x y, pairingDual (form x) (form y) = form x y) →
    (∀ i j, pairingDual (alpha i) (alpha j) = (eps i : ℚ) * (A i j : ℚ)) →
    detAext r eps A Bmat ≠ 0 →
    (∀ lam : H →ₗ[ℚ] ℚ, Pcond hi ds lam → ∀ mu : H →ₗ[ℚ] ℚ, Pcond hi ds mu →
      ∃ z : ℤ, pairingDual lam mu = (z : ℚ) / detAext r eps A Bmat) ∧
    (∀ lam : H →ₗ[ℚ] ℚ, Pcond hi ds lam → ∀ h : H, Pvcond alpha form ds h →
      ∃ z : ℤ, pairingDual lam (form h) = (z : ℚ) / detAext r eps A Bmat)

end Audit.A3049s1
