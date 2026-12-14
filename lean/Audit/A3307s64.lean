import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s64

noncomputable def ratioSet (Φ : ℕ → Finset ℕ) (S : Set ℕ) (N : ℕ) : ℝ :=
  (S ∩ ↑(Φ N)).ncard / (Φ N).card
noncomputable def upperDens (Φ : ℕ → Finset ℕ) (S : Set ℕ) : ℝ :=
  Filter.limsup (ratioSet Φ S) Filter.atTop
def IsFolnerSeq (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N : ℕ, (Φ N).Nonempty) ∧
  ∀ m : ℕ, Filter.Tendsto (fun N : ℕ => (((Φ N).image (fun n : ℕ => n + m) \ Φ N) ∪ (Φ N \ (Φ N).image (fun n : ℕ => n + m))).card / (Φ N).card) Filter.atTop (nhds 0)
def CompactElem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : H →ₗᵢ[ℂ] H) (x : H) : Prop :=
  IsCompact (closure (Set.range (fun n : ℕ => (U : H → H)^[n] x)))
noncomputable def WeakMixElem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : H →ₗᵢ[ℂ] H) (x : H) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ y : H, ∀ Φ : ℕ → Finset ℕ, IsFolnerSeq Φ →
    upperDens Φ {n : ℕ | ε ≤ ‖@inner ℂ H _ ((U : H → H)^[n] x) y‖} = 0
noncomputable def claim_1 : Prop :=
  ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : H →ₗᵢ[ℂ] H),
    (IsClosed {x : H | CompactElem U x} ∧
     (0 : H) ∈ {x : H | CompactElem U x} ∧
     (∀ x y : H, CompactElem U x → CompactElem U y → CompactElem U (x + y)) ∧
     (∀ (a : ℂ) (x : H), CompactElem U x → CompactElem U (a • x)) ∧
     (∀ x : H, CompactElem U x → CompactElem U (U x))) ∧
    (IsClosed {x : H | WeakMixElem U x} ∧
     (0 : H) ∈ {x : H | WeakMixElem U x} ∧
     (∀ x y : H, WeakMixElem U x → WeakMixElem U y → WeakMixElem U (x + y)) ∧
     (∀ (a : ℂ) (x : H), WeakMixElem U x → WeakMixElem U (a • x)) ∧
     (∀ x : H, WeakMixElem U x → WeakMixElem U (U x)))

end Audit.A3307s64
