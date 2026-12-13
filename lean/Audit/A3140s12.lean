import Mathlib

set_option autoImplicit false

namespace Audit.A3140s12

noncomputable def tr3 {K : Type*} [Field K] [Algebra (ZMod 3) K] (x : K) : ZMod 3 := Algebra.trace (ZMod 3) K x
noncomputable def Qex3 {K : Type*} [Field K] [Algebra (ZMod 3) K] (x : K) : ZMod 3 := tr3 (x ^ (3 ^ 2 + 1))
noncomputable def Dset3 {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 3) K] : Finset K := Finset.univ.filter (fun x => x ≠ 0 ∧ Qex3 x = 0)
noncomputable def wtex3 {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 3) K] (b : K) : ℕ := (Dset3.filter (fun d => tr3 (b * d) ≠ 0)).card
def claim_1 : Prop := ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 3) K] [Module.Finite (ZMod 3) K] [Module.Free (ZMod 3) K], Fintype.card K = 3 ^ 4 → (Dset3 (K := K)).card = 20 ∧ Function.Injective (fun b : K => fun d : Dset3 (K := K) => tr3 (b * (d : K))) ∧ (∀ b : K, b ≠ 0 → 12 ≤ wtex3 (K := K) b) ∧ (Finset.univ.filter (fun b => wtex3 (K := K) b = 12)).card = 60 ∧ (Finset.univ.filter (fun b => wtex3 (K := K) b = 18)).card = 20 ∧ (Finset.univ.filter (fun b => wtex3 (K := K) b = 0)).card = 1

end Audit.A3140s12
