import Mathlib

set_option autoImplicit false

namespace Audit.A2861s7

def leftShift (A : Set ℕ) (n : ℕ) : Set ℕ :=
  {m | m + n ∈ A}

def pseudoPred (PA PB : Set ℕ → Prop) (A : Set ℕ) : Prop :=
  PA {n | PB (leftShift A n)}

def claim_1 : Prop :=
  (∀ (U V : Ultrafilter ℕ) (A : Set ℕ),
    pseudoPred (fun S => S ∈ U) (fun S => S ∈ V) A ↔
      {n | leftShift A n ∈ V} ∈ U) ∧
  (∀ (U V W : Ultrafilter ℕ) (A : Set ℕ),
    pseudoPred (pseudoPred (fun S => S ∈ U) (fun S => S ∈ V))
        (fun S => S ∈ W) A ↔
      pseudoPred (fun S => S ∈ U)
        (pseudoPred (fun S => S ∈ V) (fun S => S ∈ W)) A) ∧
  (¬ ∀ (U V : Ultrafilter ℕ) (A : Set ℕ),
    pseudoPred (fun S => S ∈ U) (fun S => S ∈ V) A ↔
      pseudoPred (fun S => S ∈ V) (fun S => S ∈ U) A)

end Audit.A2861s7
