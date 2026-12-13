import Mathlib

set_option autoImplicit false

namespace Audit.A3140s2

noncomputable def omegaChar (p : ℕ) (a : ZMod p) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ))
def IsQuadFormK {p m : ℕ} {K : Type*} [Field K] [Algebra (ZMod p) K] (Q : K → ZMod p) : Prop := ∃ e : K ≃ₗ[ZMod p] (Fin m → ZMod p), ∃ a : Fin m → Fin m → ZMod p, ∀ x, Q x = ∑ i, ∑ j, if i ≤ j then a i j * (e x) i * (e x) j else 0
def claim_1 : Prop := ∀ (p m : ℕ) [Fact p.Prime] [NeZero p] (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K] [Module.Finite (ZMod p) K] [Module.Free (ZMod p) K] (Q : K → ZMod p), Fintype.card K = p ^ m → IsQuadFormK (p := p) (m := m) Q → (Finset.univ.filter (fun y => ∀ x, Q (x + y) - Q x - Q y = 0)).card = p ^ (m - m) → ∀ lam : K, ‖∑ x : K, omegaChar p (Q x - Algebra.trace (ZMod p) K (lam * x))‖ = Real.sqrt ((p : ℝ) ^ m)

end Audit.A3140s2
