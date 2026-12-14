import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3555s13

def Disk (R : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ‖p‖ ≤ R}

def Circle (R : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ‖p‖ = R}

def Fiber (I : Set ((ℝ × ℝ) × (ℝ × ℝ))) (q : ℝ × ℝ) :
    Set (ℝ × ℝ) :=
  {r : ℝ × ℝ | (q, r) ∈ I}

def Relevant (I : Set ((ℝ × ℝ) × (ℝ × ℝ))) (R : ℝ) :
    Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  I ∩ (Disk R ×ˢ Circle R)

def claim_1 : Prop :=
  ∀ R : ℝ, 0 < R →
    ∃ I : Set ((ℝ × ℝ) × (ℝ × ℝ)),
      IsOpen (Relevant I R) ∧
      (∀ ρ : ℝ × ℝ, ρ ∈ Circle R → (ρ, ρ) ∈ Relevant I R) ∧
      (∀ q : ℝ × ℝ, q ∈ Disk R →
        (Fiber I q ∩ Circle R).Nonempty ∧
        Fiber I q ∩ Circle R ≠ Set.univ ∧
        IsConnected (Fiber I q ∩ Circle R))

end Audit.A3555s13
