import Mathlib

set_option autoImplicit false

namespace Audit.A3140s11

open Classical
noncomputable def tr1m (p : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K] [Module.Free (ZMod p) K] [Module.Finite (ZMod p) K] (x : K) : ZMod p := Algebra.trace (ZMod p) K x
noncomputable def codeMapFun (p : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K] [Module.Free (ZMod p) K] [Module.Finite (ZMod p) K] (D : Finset K) : K → (↥D → ZMod p) := fun b d => tr1m p K (b * d.1)
noncomputable def weightOfFun (p : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K] [Module.Free (ZMod p) K] [Module.Finite (ZMod p) K] (D : Finset K) (b : K) : ℕ := (Finset.univ.filter fun d : ↥D => tr1m p K (b * d.1) ≠ 0).card
noncomputable def cntFun (p m : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K] [Module.Free (ZMod p) K] [Module.Finite (ZMod p) K] [Fintype K] (D : Finset K) (w : ℤ) : ℕ := Fintype.card {b : K // (weightOfFun p K D b : ℤ) = w}
noncomputable def DQFinset (p : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K] [Fintype K] (Q : K → ZMod p) : Finset K := Finset.univ.filter fun x => x ≠ 0 ∧ Q x = 0
noncomputable def HasTable2For (p m : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K] [Module.Free (ZMod p) K] [Module.Finite (ZMod p) K] [Fintype K] (D : Finset K) (e : ℤ) : Prop := Function.Injective (codeMapFun p K D) ∧ (D.card : ℤ) = (p : ℤ) ^ (m - 1) + e * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1 ∧ cntFun p m K D 0 = 1 ∧ (cntFun p m K D (((p : ℤ) - 1) * (p : ℤ) ^ (m - 2)) : ℤ) = (p : ℤ) ^ (m - 1) + e * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1 ∧ (cntFun p m K D (((p : ℤ) - 1) * ((p : ℤ) ^ (m - 2) + e * (p : ℤ) ^ ((m - 2) / 2))) : ℤ) = ((p : ℤ) - 1) * ((p : ℤ) ^ (m - 1) - e * (p : ℤ) ^ ((m - 2) / 2))
def claim_1 : Prop := ∀ (p m : ℕ) (K : Type) [Fact (Nat.Prime p)] [Field K] [Algebra (ZMod p) K] [Module.Free (ZMod p) K] [Module.Finite (ZMod p) K] [Fintype K], Nat.Prime p → Odd p → 0 < m → Even m → Fintype.card K = p ^ m → ∀ (c : K) (Q : K → ZMod p), (∀ x : K, Q x = tr1m p K (c * x ^ (p ^ (m / 2) + 1))) → c + c ^ (p ^ (m / 2)) ≠ 0 → HasTable2For p m K (DQFinset p K Q) (-1)

end Audit.A3140s11
