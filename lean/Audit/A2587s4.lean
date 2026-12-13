import Mathlib

set_option autoImplicit false

namespace Audit.A2587s4

def U : Type := {x : ℝ // x ∈ Set.Icc 0 1}
def mulU (a b : U) : U :=
  ⟨a.1 * b.1,
    ⟨mul_nonneg a.2.1 b.2.1,
      by
        have h := mul_le_mul a.2.2 b.2.2 b.2.1 (zero_le_one : (0 : ℝ) ≤ 1)
        simpa using h⟩⟩
def oneU : U := ⟨1, ⟨zero_le_one, le_refl (1 : ℝ)⟩⟩
def IsTNorm (T : U → U → U) : Prop :=
  (∀ x y : U, T x y = T y x) ∧
  (∀ x y z : U, T x (T y z) = T (T x y) z) ∧
  (∀ x y z : U, y.1 ≤ z.1 → (T x y).1 ≤ (T x z).1) ∧
  (∀ x : U, T x oneU = x)
def IsGenPseudo (T F : U → U → U) : Prop :=
  IsTNorm T ∧
  (∀ x y lam : U, T (mulU lam x) (mulU lam y) = F lam (T x y))
def claim_1 : Prop :=
  ∀ T F : U → U → U, IsGenPseudo T F →
    ((∀ F' : U → U → U, IsGenPseudo T F' → F' = F) ∧
     (∀ T' : U → U → U, IsGenPseudo T' F → T' = T))

end Audit.A2587s4
