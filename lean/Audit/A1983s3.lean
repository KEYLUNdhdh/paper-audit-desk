import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1983s3

open Finset

def branchNum (n l : ℕ) := (n-2 + (l-3) - 1) / (l-3)

def branchLength (n l i : ℕ) :=
  let s := (n-2) % (l-3)
  if i = branchNum n l ∧ s ≠ 0 then s else l-3

def railEdges (n l : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Icc 1 (branchNum n l)).sigma (fun i => Icc 0 (branchLength n l i))

def crossEdges (n l : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  let t := branchNum n l
  (Icc 1 (l-3)).sigma fun j =>
    ((Icc 1 t) ×ˢ (Icc 1 t)).filter fun z =>
      z.1 < z.2 ∧ j ≤ branchLength n l z.1 ∧ j ≤ branchLength n l z.2

def displayedCount (n l : ℕ) : ℕ :=
  let k := l-3
  let f := (n-2)/k
  let t := branchNum n l
  n+t + Nat.choose t 2 * ((n-2) - f*k) +
    Nat.choose (t+f-t) 2 * ((l+1+f*k)-n)

def claim_1 : Prop := ∀ n l : ℕ, 7 ≤ l → 2*l ≤ n-1 →
  1 + (railEdges n l).card + (crossEdges n l).card = displayedCount n l

end Audit.A1983s3
