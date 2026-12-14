import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s11

noncomputable def qFun (p m : ℕ) (K : Type*) [Field K] [Algebra (ZMod p) K] [Module.Finite (ZMod p) K] [Module.Free (ZMod p) K] (c x : K) : ZMod p :=
  Algebra.trace (ZMod p) K (c * x ^ (p ^ (m / 2) + 1))

noncomputable def dSet (p m : ℕ) (K : Type*) [Field K] [DecidableEq K] [Fintype K] [Algebra (ZMod p) K] [Module.Finite (ZMod p) K] [Module.Free (ZMod p) K] (c : K) : Finset K :=
  Finset.univ.filter fun x => x ≠ 0 ∧ qFun p m K c x = 0

noncomputable def codeFun (p m : ℕ) (K : Type*) [Field K] [DecidableEq K] [Fintype K] [Algebra (ZMod p) K] [Module.Finite (ZMod p) K] [Module.Free (ZMod p) K] (c : K) (b : K) (d : dSet p m K c) : ZMod p :=
  Algebra.trace (ZMod p) K (b * d.1)

noncomputable def wt (p m : ℕ) (K : Type*) [Field K] [DecidableEq K] [Fintype K] [Algebra (ZMod p) K] [Module.Finite (ZMod p) K] [Module.Free (ZMod p) K] (c b : K) : ℕ :=
  (Finset.univ.filter fun d => codeFun p m K c b d ≠ 0).card

noncomputable def aCount (p m : ℕ) (K : Type*) [Field K] [DecidableEq K] [Fintype K] [Algebra (ZMod p) K] [Module.Finite (ZMod p) K] [Module.Free (ZMod p) K] (c : K) (w : ℕ) : ℕ :=
  (Finset.univ.filter fun b => wt p m K c b = w).card

def claim_1 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime], p.Prime → Odd p → 0 < m → Even m →
    ∀ (K : Type*) [Field K] [DecidableEq K] [Fintype K] [Algebra (ZMod p) K] [Module.Finite (ZMod p) K] [Module.Free (ZMod p) K],
      Module.finrank (ZMod p) K = m →
    ∀ c : K, c + c ^ (p ^ (m / 2)) ≠ 0 →
      Function.Injective (codeFun p m K c) ∧
      Nat.card (Set.range (codeFun p m K c)) = p ^ m ∧
      ((dSet p m K c).card : ℤ) = (p : ℤ) ^ (m - 1) - ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1 ∧
      aCount p m K c 0 = 1 ∧
      ((aCount p m K c ((p - 1) * p ^ (m - 2)) : ℤ) = (p : ℤ) ^ (m - 1) - ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1) ∧
      ((aCount p m K c ((p - 1) * (p ^ (m - 2) - p ^ ((m - 2) / 2))) : ℤ) = ((p : ℤ) - 1) * ((p : ℤ) ^ (m - 1) + (p : ℤ) ^ ((m - 2) / 2))) ∧
      (∀ b : K, wt p m K c b = 0 ∨ wt p m K c b = (p - 1) * p ^ (m - 2) ∨ wt p m K c b = (p - 1) * (p ^ (m - 2) - p ^ ((m - 2) / 2))) ∧
      (Finset.image (wt p m K c) (Finset.univ.filter fun b => wt p m K c b ≠ 0)).card = 2

end Audit.A3140s11
