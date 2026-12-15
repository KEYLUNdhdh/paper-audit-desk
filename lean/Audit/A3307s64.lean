import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s64

def FolnerSeqNat (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧
  ∀ m : ℕ, Filter.Tendsto
    (fun N => ((symmDiff ((Φ N).image (fun n => n + m)) (Φ N)).card : ℝ) / ((Φ N).card : ℝ))
    Filter.atTop (nhds 0)

noncomputable def ZeroDensityNat (S : Set ℕ) : Prop :=
  ∀ Φ : ℕ → Finset ℕ, FolnerSeqNat Φ →
    Filter.Tendsto
      (fun N => ((S ∩ ((Φ N) : Set ℕ)).ncard : ℝ) / ((Φ N).card : ℝ))
      Filter.atTop (nhds 0)

def compactElementsH (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H →ₗᵢ[ℂ] H) : Set H :=
  {x : H | IsCompact (closure {y : H | ∃ n : ℕ, (U : H → H)^[n] x = y})}

def weakMixingElementsH (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H →ₗᵢ[ℂ] H) : Set H :=
  {x : H | ∀ ε : ℝ, ε > 0 → ∀ y : H,
    ZeroDensityNat {n : ℕ | ‖inner ℂ ((U : H → H)^[n] x) y‖ ≥ ε}}

def IsClosedInvariantSubspaceH (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H →ₗᵢ[ℂ] H) (S : Set H) : Prop :=
  IsClosed S ∧ (0 : H) ∈ S ∧
  (∀ x y : H, x ∈ S → y ∈ S → x + y ∈ S) ∧
  (∀ (c : ℂ) (x : H), x ∈ S → c • x ∈ S) ∧
  (∀ x : H, x ∈ S → U x ∈ S)

def claim_1 : Prop :=
  ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : H →ₗᵢ[ℂ] H),
    IsClosedInvariantSubspaceH H U (compactElementsH H U) ∧
    IsClosedInvariantSubspaceH H U (weakMixingElementsH H U)

end Audit.A3307s64
