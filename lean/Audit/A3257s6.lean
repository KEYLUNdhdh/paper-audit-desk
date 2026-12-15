import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3257s6

def comps : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => Finset.biUnion (Finset.range (n + 1)) fun i => (comps (n - i)).image fun l => (i + 1) :: l
  termination_by n => n
  decreasing_by omega

variable {Sym : Type} [CommRing Sym] {q : Sym} {schurHook : ℕ → ℕ → Sym} {memC : List ℕ → Sym}

def claim_1 : Prop :=
  ∀ n k : ℕ, 0 ≤ k → k < n →
    schurHook (n - k) k =
      (-q) ^ (n - k - 1) *
        ∑ α ∈ (comps n).filter (fun α => α.sum = n ∧ (∀ a ∈ α, 1 ≤ a) ∧ n - k ≤ α.headI), memC α

end Audit.A3257s6
