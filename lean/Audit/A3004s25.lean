import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3004s25

def tildeM (k : ℕ) (n : ℕ) (a : List ℕ) : ℤ := 0

def shiftedDown (a : List ℕ) (i : ℕ) : List ℕ :=
  a.set i (a.getD i 0 - 1)

def shiftedRight (a : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).map fun i =>
    if i = 0 then a.getD 0 0
    else min (a.getD i 0 - 1) (a.getD (i + 1) 0)

def operatorPart (k : ℕ) (a : List ℕ) (f : ℕ → List ℕ → ℤ) : ℤ :=
  (List.range k).foldl (fun z i =>
    z * (f (a.getD 0 0) a - f (a.getD 0 0) (shiftedDown a i))) 1

def landOfGog (k n : ℕ) (a : List ℕ) : Prop :=
  a.length = k ∧ k ≤ n ∧ n ≥ a.getD 0 0 ∧
  (List.range k).all fun i =>
    i + 1 < a.length → a.getD i 0 ≥ a.getD (i + 1) 0 ∧
    a.getD (i + 1) 0 ≥ k - (i + 2)

def overlineLandOfGog (k n : ℕ) (a : List ℕ) : Prop :=
  a.length = k ∧ k ≤ n ∧ n + 1 ≥ a.getD 0 0 ∧
  (List.range k).all fun i =>
    i + 1 < a.length → a.getD i 0 ≥ a.getD (i + 1) 0 ∧
    a.getD (i + 1) 0 ≥ k - (i + 3)

def claim_1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ n : ℕ, ∀ a : List ℕ,
      landOfGog k n a →
      operatorPart k a (fun m b => tildeM k m b) =
        tildeM k (n - 1) (shiftedRight a k) ∧
      (∀ m : ℕ, overlineLandOfGog k m a →
        ∀ i : ℕ, i < k → a.getD i 0 = k - (i + 1) →
          tildeM k m a = 0) ∧
      (∀ m : ℕ, overlineLandOfGog k m a →
        tildeM k m (a.set 0 (m + 1)) = 0) ∧
      (∀ m : ℕ, overlineLandOfGog k m a →
        tildeM k k (a.set 0 k) = tildeM (k - 1) k a.tail) ∧
      tildeM 1 1 [1] = 1

end Audit.A3004s25
