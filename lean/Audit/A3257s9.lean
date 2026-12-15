import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3257s9

def prefixSums (α : List ℕ) : List ℕ :=
  (α.inits.map List.sum).drop 1

def Des (α : List ℕ) : Finset ℕ :=
  (prefixSums α).dropLast.toFinset

def listsUpTo : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | k + 1, m => {[]} ∪ (Finset.range (m + 1)).biUnion fun a => (listsUpTo k m).image fun t => a :: t

def compsFinset (n : ℕ) : Finset (List ℕ) :=
  (listsUpTo n n).filter fun β => β.sum = n ∧ ∀ a ∈ β, 0 < a

def armDP (β : List ℕ) : List ℕ :=
  β.flatMap List.range

def doff (α β : List ℕ) : ℕ :=
  ∑ i ∈ Finset.range β.sum, if (armDP β).getD i (β.sum + 1) = 0 then α.length - 1 - (prefixSums α).countP (fun s => decide (s < i + 1)) else 0

def claim_1 : Prop :=
  ∀ (Bsym Csym : List ℕ → Polynomial ℚ) (n : ℕ), 0 ≤ n → ∀ α : List ℕ, (∀ a ∈ α, 0 < a) → α.sum = n →
    Bsym α = ∑ β ∈ Finset.filter (fun β => Des α ⊆ Des β) (compsFinset n), Polynomial.X ^ doff α β * Csym β

end Audit.A3257s9
