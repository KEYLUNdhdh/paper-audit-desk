import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s36

noncomputable def claim_1 : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      3 ≤ H.chromaticNumber.toNat →
      ∃ ε : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (Nat.card {φ : W → Fin n // Function.Injective φ ∧ ∀ a b, H.Adj a b → G.Adj (φ a) (φ b)} : ℝ) ≤ ε * (n : ℝ) ^ (Fintype.card W) →
        (1 - 1 / ((H.chromaticNumber.toNat : ℝ) - 1) - ε) * (Nat.choose n 2 : ℝ) ≤ (Nat.card G.edgeSet : ℝ) →
        ∃ G' : SimpleGraph (Fin n), G' ≤ G ∧
          (Nat.card {e : Sym2 (Fin n) // e ∈ G.edgeSet ∧ e ∉ G'.edgeSet} : ℝ) ≤ δ * (n : ℝ) ^ 2 ∧
          ∃ c : Fin n → Fin (H.chromaticNumber.toNat - 1), ∀ a b, G'.Adj a b → c a ≠ c b

end Audit.A3450s36
