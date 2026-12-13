import Mathlib

set_option autoImplicit false

namespace Audit.A2974s16

def Mk (m k : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 m).powerset.filter (fun A => A.card = k)

noncomputable def Tfun (m : ℕ) (F : Finset (Finset ℕ)) : ℕ :=
  sInf {k | 1 ≤ k ∧ k ≤ m ∧ ∃ A ∈ F, A ∈ Mk m k}

def claim_1 : Prop :=
  ∀ m : ℕ, ∀ F : Finset (Finset ℕ),
    1 ≤ m →
    F ⊆ (Finset.Icc 1 m).powerset →
    F.biUnion id = Finset.Icc 1 m →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    1 ≤ Tfun m F ∧ Tfun m F ≤ m

end Audit.A2974s16
