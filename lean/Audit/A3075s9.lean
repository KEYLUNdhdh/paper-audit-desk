import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3075s9

def Code (F : Type) : Type := Set (F → F)

def Equivalent (F : Type) (C D : Code F) : Prop :=
  ∃ L₁ L₂ : F → F, ∃ rho : F ≃ F,
    D = {fun x => L₁ (rho (L₂ x)) | x : F} ∩ C

def claim_1 : Prop :=
  ∀ (q : ℕ) (F : Type) [Field F] [Fintype F],
    Fintype.card F = q →
    (∃ p : ℕ, p.Prime ∧ ∃ e : ℕ, q = p ^ e) →
    ∀ (n k s t g h : ℕ) (η θ : F)
      (norm : ℕ → ℕ → F → F)
      (H : ℕ → ℕ → ℕ → ℕ → F → Code F),
      Nat.gcd n s = 1 →
      Nat.gcd n t = 1 →
      norm (s * n) s η ≠ (-1 : F) ^ (n * k) →
      norm (t * n) t θ ≠ (-1 : F) ^ (n * k) →
      s ≠ t % n →
      s ≠ n - t % n →
      ((η = 0 ∧ θ = 0 ∧ 1 < k ∧ k < n - 1) →
        ¬ Equivalent F (H n k s g η) (H n k t h θ)) ∧
      ((η = 0 ∧ θ ≠ 0 ∧ 2 < k ∧ k < n - 2) →
        ¬ Equivalent F (H n k s g η) (H n k t h θ)) ∧
      ((η ≠ 0 ∧ θ ≠ 0 ∧ 2 < k ∧ k < n - 2) →
        ¬ Equivalent F (H n k s g η) (H n k t h θ))

end Audit.A3075s9
