import Mathlib

set_option autoImplicit false

namespace Audit.A3140s10

open Classical
noncomputable def tr1m (p : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K] [Module.Free (ZMod p) K] [Module.Finite (ZMod p) K] (x : K) : ZMod p := Algebra.trace (ZMod p) K x
noncomputable def IsBentFun (p m : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K] [Module.Free (ZMod p) K] [Module.Finite (ZMod p) K] [Fintype K] (Q : K → ZMod p) : Prop := ∀ lam : K, ‖∑ x : K, (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) ^ (Q x - tr1m p K (lam * x)).val‖ = (p : ℝ) ^ (m / 2)
noncomputable def IsQuadFormFun (p : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K] (Q : K → ZMod p) : Prop := Q 0 = 0 ∧ ∀ x y : K, ∀ a b : ZMod p, Q (algebraMap (ZMod p) K a * x + algebraMap (ZMod p) K b * y) = a ^ 2 * Q x + a * b * (Q (x + y) - Q x - Q y) + b ^ 2 * Q y
noncomputable def IsQuadBent (p m : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K] [Module.Free (ZMod p) K] [Module.Finite (ZMod p) K] [Fintype K] (Q : K → ZMod p) : Prop := IsQuadFormFun p K Q ∧ IsBentFun p m K Q
noncomputable def nuFun (p : ℕ) (z : ZMod p) : ℤ := if z = 0 then (p : ℤ) - 1 else -1
noncomputable def IsTypeI (p m : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K] [Fintype K] (Q : K → ZMod p) : Prop := ∀ z : ZMod p, ((Finset.univ.filter fun x : K => Q x = z).card : ℤ) = (p : ℤ) ^ (m - 1) + nuFun p z * (p : ℤ) ^ (m - m / 2 - 1)
noncomputable def IsTypeIII (p m : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K] [Fintype K] (Q : K → ZMod p) : Prop := ∀ z : ZMod p, ((Finset.univ.filter fun x : K => Q x = z).card : ℤ) = (p : ℤ) ^ (m - 1) - nuFun p z * (p : ℤ) ^ (m - m / 2 - 1)
noncomputable def codeMapFun (p : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K] [Module.Free (ZMod p) K] [Module.Finite (ZMod p) K] (D : Finset K) : K → (↥D → ZMod p) := fun b d => tr1m p K (b * d.1)
noncomputable def weightOfFun (p : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K] [Module.Free (ZMod p) K] [Module.Finite (ZMod p) K] (D : Finset K) (b : K) : ℕ := (Finset.univ.filter fun d : ↥D => tr1m p K (b * d.1) ≠ 0).card
noncomputable def cntFun (p m : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K] [Module.Free (ZMod p) K] [Module.Finite (ZMod p) K] [Fintype K] (D : Finset K) (w : ℤ) : ℕ := Fintype.card {b : K // (weightOfFun p K D b : ℤ) = w}
noncomputable def DQFinset (p : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K] [Fintype K] (Q : K → ZMod p) : Finset K := Finset.univ.filter fun x => x ≠ 0 ∧ Q x = 0
noncomputable def HasTable1For (p m : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K] [Module.Free (ZMod p) K] [Module.Finite (ZMod p) K] [Fintype K] (D : Finset K) : Prop := Function.Injective (codeMapFun p K D) ∧ (D.card : ℤ) = (p : ℤ) ^ (m - 1) - 1 ∧ cntFun p m K D 0 = 1 ∧ (cntFun p m K D (((p : ℤ) - 1) * ((p : ℤ) ^ (m - 2) - (p : ℤ) ^ ((m - 3) / 2))) : ℤ) = (((p : ℤ) - 1) / 2) * ((p : ℤ) ^ (m - 1) + (p : ℤ) ^ ((m - 1) / 2)) ∧ (cntFun p m K D (((p : ℤ) - 1) * (p : ℤ) ^ (m - 2)) : ℤ) = (p : ℤ) ^ (m - 1) - 1 ∧ (cntFun p m K D (((p : ℤ) - 1) * ((p : ℤ) ^ (m - 2) + (p : ℤ) ^ ((m - 3) / 2))) : ℤ) = (((p : ℤ) - 1) / 2) * ((p : ℤ) ^ (m - 1) - (p : ℤ) ^ ((m - 1) / 2))
noncomputable def HasTable2For (p m : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K] [Module.Free (ZMod p) K] [Module.Finite (ZMod p) K] [Fintype K] (D : Finset K) (e : ℤ) : Prop := Function.Injective (codeMapFun p K D) ∧ (D.card : ℤ) = (p : ℤ) ^ (m - 1) + e * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1 ∧ cntFun p m K D 0 = 1 ∧ (cntFun p m K D (((p : ℤ) - 1) * (p : ℤ) ^ (m - 2)) : ℤ) = (p : ℤ) ^ (m - 1) + e * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1 ∧ (cntFun p m K D (((p : ℤ) - 1) * ((p : ℤ) ^ (m - 2) + e * (p : ℤ) ^ ((m - 2) / 2))) : ℤ) = ((p : ℤ) - 1) * ((p : ℤ) ^ (m - 1) - e * (p : ℤ) ^ ((m - 2) / 2))
noncomputable def IsPrimitiveElem (K : Type) [Field K] (a : K) : Prop := ∀ x : K, x ≠ 0 → ∃ i : ℕ, a ^ i = x
noncomputable def EpsTypeCond (p m : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K] [Fintype K] (Q : K → ZMod p) (e : ℤ) : Prop := (e = 1 ∧ IsTypeI p m K Q) ∨ (e = -1 ∧ IsTypeIII p m K Q)
def claim_1 : Prop := ∀ (p m : ℕ) (K : Type) [Fact (Nat.Prime p)] [Field K] [Algebra (ZMod p) K] [Module.Free (ZMod p) K] [Module.Finite (ZMod p) K] [Fintype K], Nat.Prime p → Odd p → 0 < m → Fintype.card K = p ^ m → ∀ (a : K) (t j : ℕ) (c : K), IsPrimitiveElem K a → a ≠ 0 → c = a ^ t → t ≤ p ^ m - 2 → 1 ≤ j ∧ j ≤ m → (((p : ℤ) ^ (Nat.gcd (2 * j) m) - 1) ∣ (((p : ℤ) ^ m - 1) / 2 - (t : ℤ) * ((p : ℤ) ^ j - 1))) → ∀ (Q : K → ZMod p), (∀ x : K, Q x = tr1m p K (c * x ^ (p ^ j + 1))) → (Odd m → HasTable1For p m K (DQFinset p K Q)) ∧ (Even m → ∃ e : ℤ, EpsTypeCond p m K Q e ∧ HasTable2For p m K (DQFinset p K Q) e)

end Audit.A3140s10
