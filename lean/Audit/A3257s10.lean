import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3257s10

def partialSums : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | x :: y :: ys => x :: (partialSums (y :: ys)).map (fun z => x + z)

def starts : List ℕ → List ℕ
  | [] => []
  | x :: xs => 0 :: (starts xs).map (fun z => x + z)

def comps : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => ((Finset.range (n + 1)).biUnion fun k => (comps (n - k)).image fun β => (k + 1) :: β).filter fun β => β.sum = n + 1
termination_by n => n
decreasing_by omega

def Des (α : List ℕ) : Finset ℕ :=
  (partialSums α).toFinset

def compLE (α β : List ℕ) : Prop :=
  Des β ⊆ Des α

instance instDecidableCompLE (α β : List ℕ) : Decidable (compLE α β) :=
  inferInstanceAs (Decidable (Des β ⊆ Des α))

def isComp (n : ℕ) (α : List ℕ) : Prop :=
  α.sum = n ∧ α ≠ [] ∧ ∀ x ∈ α, 1 ≤ x

def blockStart (β : List ℕ) (k : ℕ) : ℕ :=
  ((starts β)[k]?).getD 0

def blockSize (β : List ℕ) (k : ℕ) : ℕ :=
  (β[k]?).getD 0

def doffOfComp (β γ : List ℕ) : ℕ :=
  ∑ k ∈ Finset.range β.length,
    (β.length - (k + 1)) *
      (((insert 0 (Des γ)).filter fun z =>
        blockStart β k ≤ z ∧ z < blockStart β k + blockSize β k).card)

def summand (α γ β : List ℕ) (q : ℚ) : ℚ :=
  ((-1 : ℚ) ^ ((α.length : ℤ) - (β.length : ℤ))) *
    (q ^ ((α.length : ℤ) - (β.length : ℤ) + (doffOfComp β γ : ℤ) -
      (doffOfComp α.reverse β.reverse : ℤ)))

def claim_1 : Prop :=
  ∀ (n : ℕ) (γ α : List ℕ) (q : ℚ),
    isComp n γ → isComp n α → compLE γ α →
    (∑ β ∈ (comps n).filter (fun β => Des β ⊆ Des γ ∧ Des α ⊆ Des β), summand α γ β q) =
      (if γ = α then (1 : ℚ) else 0)

end Audit.A3257s10
