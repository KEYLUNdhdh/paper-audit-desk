import Mathlib

set_option autoImplicit false

namespace Audit.A3307s67

def folnerSeq (Phi : Nat → Finset Nat) : Prop :=
  (∀ N, (Phi N).Nonempty) ∧ ∀ m : Nat, Filter.Tendsto (fun N => (((Phi N).image (fun n => n + m) \ Phi N).card + (Phi N \ (Phi N).image (fun n => n + m)).card : ℝ) / ((Phi N).card : ℝ)) Filter.atTop (nhds 0)
noncomputable def densRatio (Phi : Nat → Finset Nat) (S : Set Nat) (N : Nat) : ℝ :=
  (Nat.card {x // x ∈ S ∧ x ∈ Phi N} : ℝ) / ((Phi N).card : ℝ)
noncomputable def upperDens (Phi : Nat → Finset Nat) (S : Set Nat) : ℝ :=
  Filter.limsup (fun N => densRatio Phi S N) Filter.atTop
def essential (Phi : Nat → Finset Nat) (p : Ultrafilter Nat) : Prop :=
  ∀ E : Set Nat, E ∈ p → 0 < upperDens Phi E
def isSubseq (Psi Phi : Nat → Finset Nat) : Prop :=
  ∃ sigma : Nat → Nat, StrictMono sigma ∧ ∀ N, Psi N = Phi (sigma N)
def claim_1 : Prop :=
  ∀ (Phi Psi : Nat → Finset Nat) (p : Ultrafilter Nat), folnerSeq Phi → isSubseq Psi Phi → folnerSeq Psi →
    (∀ E : Set Nat, E ∈ p → 0 < upperDens Psi E) ↔ essential Psi p

end Audit.A3307s67
