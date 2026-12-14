import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s6

open Classical
noncomputable def dotFun {N : ℕ} (x y : Fin N → ZMod 3) : ZMod 3 :=
  ∑ i, x i * y i
noncomputable def hyperplaneOf {N : ℕ} (x : Fin N → ZMod 3) : Set (Fin N → ZMod 3) :=
  {y | dotFun x y = 0}
noncomputable def indOf {N : ℕ} (x y : Fin N → ZMod 3) : ℝ :=
  Set.indicator (hyperplaneOf x) (fun _ => (1 : ℝ)) y
noncomputable def exprOf {N : ℕ} (x1 x2 x3 x4 : Fin N → ZMod 3) : ℝ :=
  ∑ y : Fin N → ZMod 3,
    (indOf x1 y - 1 / 3) * (indOf x2 y - 1 / 3) *
    (indOf x3 y - 1 / 3) * (indOf x4 y - 1 / 3)
noncomputable def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (x1 x2 x3 x4 : Fin N → ZMod 3),
    x1 ≠ 0 → x2 ≠ 0 → x3 ≠ 0 → x4 ≠ 0 →
    |exprOf x1 x2 x3 x4| ≤ C * (3 : ℝ) ^ N ∧
    (exprOf x1 x2 x3 x4 ≠ 0 →
      ∃ s1 s2 s3 s4 : ZMod 3,
        (s1 = 1 ∨ s1 = -1) ∧ (s2 = 1 ∨ s2 = -1) ∧
        (s3 = 1 ∨ s3 = -1) ∧ (s4 = 1 ∨ s4 = -1) ∧
        s1 • x1 + s2 • x2 + s3 • x3 + s4 • x4 = 0)

end Audit.A3490s6
