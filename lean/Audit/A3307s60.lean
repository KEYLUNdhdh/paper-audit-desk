import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s60

def PaperSymmetricDifference (s t : Finset Nat) : Finset Nat :=
  (s \ t) ∪ (t \ s)

def PaperSetShift (s : Finset Nat) (m : Nat) : Finset Nat :=
  s.image (fun n => n + m)

def PaperLimit (u : Nat → ℝ) (x : ℝ) : Prop :=
  ∀ ε, 0 < ε → ∃ N, ∀ n, N ≤ n → |u n - x| < ε

def PaperFolner (Phi : Nat → Finset Nat) : Prop :=
  (∀ N, (Phi N).Nonempty) ∧
  ∀ m, PaperLimit
    (fun N =>
      ((PaperSymmetricDifference (PaperSetShift (Phi N) m) (Phi N)).card : ℝ) /
        (Phi N).card)
    0

def PaperSubsequence (Phi Psi : Nat → Finset Nat) : Prop :=
  ∃ h : Nat → Nat, StrictMono h ∧ ∀ n, Psi n = Phi (h n)

noncomputable def PaperLimsup (u : Nat → ℝ) : ℝ :=
  sSup {x : ℝ | ∃ N, ∀ n, N ≤ n → u n ≤ x}

noncomputable def PaperSeminorm (Phi : Nat → Finset Nat) (f : Nat → ℂ) : ℝ :=
  Real.sqrt
    (PaperLimsup
      (fun N =>
        (∑ n ∈ Phi N, ‖f n‖ ^ 2) / (Phi N).card))

def claim_1 : Prop :=
  ∀ (Phi : Nat → Finset Nat) (f : Nat → ℂ),
    PaperFolner Phi →
    (∃ M : ℝ, PaperSeminorm Phi f ≤ M) →
    ∃ Psi : Nat → Finset Nat,
      PaperSubsequence Phi Psi ∧
      ∀ Xi : Nat → Finset Nat,
        PaperSubsequence Psi Xi →
        PaperSeminorm Xi f = PaperSeminorm Phi f

end Audit.A3307s60
