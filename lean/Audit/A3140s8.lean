import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s8

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
noncomputable abbrev K5 := GaloisField 3 5
noncomputable def tr5 (x : K5) : ZMod 3 := Algebra.trace (ZMod 3) K5 x
noncomputable def Q5 (x : K5) : ZMod 3 := tr5 (x ^ 10 - x ^ 6 - x ^ 2)
noncomputable def DQv : Type := {x : K5 // x ≠ 0 ∧ Q5 x = 0}
noncomputable def codeMap : K5 →ₗ[ZMod 3] (DQv → ZMod 3) where
  toFun b := fun d => tr5 (b * d.1)
  map_add' := by
    intro b1 b2
    funext d
    simp [tr5, add_mul]
  map_smul' := by
    intro r b
    funext d
    simp [tr5, Algebra.smul_mul_assoc]
noncomputable def Cod5 : Submodule (ZMod 3) (DQv → ZMod 3) := LinearMap.range codeMap
noncomputable def weightOf (v : DQv → ZMod 3) : ℕ := Nat.card {d // v d ≠ 0}
def claim_1 : Prop :=
  Nat.card DQv = 80 ∧
  Module.finrank (ZMod 3) Cod5 = 5 ∧
  (∀ c : Cod5, c.1 ≠ 0 → 48 ≤ weightOf c.1) ∧
  (∃ c : Cod5, c.1 ≠ 0 ∧ weightOf c.1 = 48) ∧
  Nat.card {c : Cod5 // c.1 = 0} = 1 ∧
  Nat.card {c : Cod5 // weightOf c.1 = 48} = 90 ∧
  Nat.card {c : Cod5 // weightOf c.1 = 54} = 80 ∧
  Nat.card {c : Cod5 // weightOf c.1 = 60} = 72 ∧
  ∀ c : Cod5, weightOf c.1 = 0 ∨ weightOf c.1 = 48 ∨ weightOf c.1 = 54 ∨ weightOf c.1 = 60

end Audit.A3140s8
