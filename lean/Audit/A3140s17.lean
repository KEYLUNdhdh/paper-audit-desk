import Mathlib

set_option autoImplicit false

namespace Audit.A3140s17

noncomputable def omegaChar3 (a : ZMod 3) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (3 : ℂ))
noncomputable def tr3 {K : Type*} [Field K] [Algebra (ZMod 3) K] (x : K) : ZMod 3 := Algebra.trace (ZMod 3) K x
noncomputable def Qex6 {K : Type*} [Field K] [Algebra (ZMod 3) K] (x : K) : ZMod 3 := tr3 (x ^ 2 + 2 * x ^ (3 + 1) + x ^ (3 ^ 2 + 1))
noncomputable def Dset6 {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 3) K] : Finset K := Finset.univ.filter (fun x => x ≠ 0 ∧ Qex6 x = 0)
noncomputable def wtex6 {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 3) K] (b : K) : ℕ := (Dset6.filter (fun d => tr3 (b * d) ≠ 0)).card
def Bent3 {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 3) K] (Q : K → ZMod 3) : Prop := ∀ lam : K, ‖∑ x : K, omegaChar3 (Q x - tr3 (lam * x))‖ = Real.sqrt ((3 : ℝ) ^ 5)
def claim_1 : Prop := ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 3) K] [Module.Finite (ZMod 3) K] [Module.Free (ZMod 3) K], Fintype.card K = 3 ^ 5 → Bent3 (K := K) Qex6 ∧ (Dset6 (K := K)).card = 80 ∧ Function.Injective (fun b : K => fun d : Dset6 (K := K) => tr3 (b * (d : K))) ∧ (∀ b : K, b ≠ 0 → 48 ≤ wtex6 (K := K) b) ∧ (Finset.univ.filter (fun b => wtex6 (K := K) b = 48)).card = 90 ∧ (Finset.univ.filter (fun b => wtex6 (K := K) b = 54)).card = 80 ∧ (Finset.univ.filter (fun b => wtex6 (K := K) b = 60)).card = 72 ∧ (Finset.univ.filter (fun b => wtex6 (K := K) b = 0)).card = 1

end Audit.A3140s17
