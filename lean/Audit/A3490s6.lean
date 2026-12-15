import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s6

def dot3 {N : ℕ} (x y : Fin N → ZMod 3) : ZMod 3 :=
  ∑ i, x i * y i

noncomputable def indHx {N : ℕ} (x y : Fin N → ZMod 3) : ℝ :=
  if dot3 x y = 0 then 1 else 0

noncomputable def exprBateman {N : ℕ} (x : Fin 4 → Fin N → ZMod 3) : ℝ :=
  ∑ y : Fin N → ZMod 3, ∏ a : Fin 4, (indHx (x a) y - 1 / 3)

def claim_1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (x : Fin 4 → Fin N → ZMod 3),
    (∀ a, x a ≠ 0) →
    (|exprBateman x| ≤ C * (3 : ℝ) ^ N ∧
      (exprBateman x = 0 ∨
        ∃ ε : Fin 4 → ZMod 3,
          (∀ a, ε a = 1 ∨ ε a = -1) ∧ ∑ a, ε a • x a = 0))

end Audit.A3490s6
