import Mathlib

set_option autoImplicit false

namespace Audit.A3140s15

noncomputable def tr3 {K : Type*} [Field K] [Algebra (ZMod 3) K] (x : K) : ZMod 3 := Algebra.trace (ZMod 3) K x
noncomputable def Hex5 {K : Type*} [Field K] [Algebra (ZMod 3) K] (x : K) : ZMod 3 := tr3 (2 * x + 2 * x ^ 5 + x ^ 41)
noncomputable def Qex5 {K : Type*} [Field K] [Algebra (ZMod 3) K] (x : K) : ZMod 3 := tr3 (2 * x ^ 2 + 2 * x ^ 10 + x ^ 82)
noncomputable def Dset5 {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 3) K] : Finset K := Finset.univ.filter (fun x => x ≠ 0 ∧ Qex5 x = 0)
noncomputable def wtex5 {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 3) K] (b : K) : ℕ := (Dset5.filter (fun d => tr3 (b * d) ≠ 0)).card
def claim_1 : Prop := ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 3) K] [Module.Finite (ZMod 3) K] [Module.Free (ZMod 3) K], Fintype.card K = 3 ^ 5 → (∀ x : K, Qex5 x = Hex5 (x ^ 2)) ∧ (Dset5 (K := K)).card = 80 ∧ Function.Injective (fun b : K => fun d : Dset5 (K := K) => tr3 (b * (d : K))) ∧ (∀ b : K, b ≠ 0 → 48 ≤ wtex5 (K := K) b) ∧ (Finset.univ.filter (fun b => wtex5 (K := K) b = 48)).card = 90 ∧ (Finset.univ.filter (fun b => wtex5 (K := K) b = 54)).card = 80 ∧ (Finset.univ.filter (fun b => wtex5 (K := K) b = 60)).card = 72 ∧ (Finset.univ.filter (fun b => wtex5 (K := K) b = 0)).card = 1

end Audit.A3140s15
