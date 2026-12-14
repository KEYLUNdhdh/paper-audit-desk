import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s13

def JointCoprime {ι α : Type*} [CommRing α] (P : ι → α) : Prop :=
  ¬ ∃ q : α, Irreducible q ∧ ∀ i, q ∣ P i

noncomputable def Spec {R : Type*} [CommRing R] {D : ℕ} (p : MvPolynomial (Fin (D + 1)) R) (a : R) : MvPolynomial (Fin D) R :=
  MvPolynomial.aeval (fun i : Fin (D + 1) => if h : i.val < D then MvPolynomial.X (⟨i.val, h⟩ : Fin D) else MvPolynomial.C a) p

def claim_1 : Prop :=
  ∀ (J d : ℕ), ∃ C : ℕ, ∀ (R : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] (D : ℕ)
    (P : Fin J → MvPolynomial (Fin (D + 1)) R),
    (∀ j, P j ≠ 0) → (∀ j, (P j).totalDegree ≤ d) → JointCoprime P →
    ({a : R | ¬ ((∀ j, Spec (P j) a ≠ 0) ∧ JointCoprime (fun j => Spec (P j) a))} : Set R).Finite ∧
    ({a : R | ¬ ((∀ j, Spec (P j) a ≠ 0) ∧ JointCoprime (fun j => Spec (P j) a))} : Set R).ncard ≤ C

end Audit.A3138s13
