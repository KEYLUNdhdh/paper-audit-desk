import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s35

def IsCanonical (k n r d : ℕ) (F : Type) [Field F] [DecidableEq F]
    (C : Fin n → (Fin k → F)) : Prop :=
  ∃ (I P Q : Finset (Fin n)),
    I.card = k ∧ P.card = k / r ∧ Q.card = d - 2 ∧
    Disjoint I P ∧ Disjoint I Q ∧ Disjoint P Q ∧
    I ∪ P ∪ Q = Finset.univ ∧
    (∃ e : Fin k → Fin n, Function.Injective e ∧
      Finset.univ.image e = I ∧
      ∀ i : Fin k, C (e i) = Pi.single i 1) ∧
    (∀ j ∈ P, (Finset.univ.filter (fun i => C j i ≠ 0)).card = r) ∧
    (∀ j₁ ∈ P, ∀ j₂ ∈ P, j₁ ≠ j₂ →
      Disjoint (Finset.univ.filter (fun i => C j₁ i ≠ 0))
               (Finset.univ.filter (fun i => C j₂ i ≠ 0))) ∧
    (∀ j ∈ Q, (Finset.univ.filter (fun i => C j i ≠ 0)).card = k)

def claim_1 : Prop :=
  ∀ (k n r d : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (C : Fin n → (Fin k → F)),
    r ∣ k → r < k → n = k + k / r + d - 2 →
    IsCanonical k n r d F C →
    (∃ e : Fin k → Fin n, Function.Injective e ∧
      ∀ i : Fin k, C (e i) = Pi.single i 1) ∧
    (∃ I : Finset (Fin n), I.card = k ∧
      LinearIndependent F (fun i : (↑I : Type) => C i.val) ∧
      ∀ i ∈ I, ∃ R : Finset (Fin n), i ∉ R ∧ R.card ≤ r ∧
        C i ∈ Submodule.span F (C '' (R : Set (Fin n))))

end Audit.A3759s35
