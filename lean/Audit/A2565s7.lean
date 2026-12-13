import Mathlib

set_option autoImplicit false

namespace Audit.A2565s7

def PT (n : Nat) : Finset (Nat × Nat × Nat) :=
  ((Finset.Icc 1 n) ×ˢ ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n))).filter
    (fun t => t.1 ≤ t.2.1 ∧ t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2)

def occ (S : Finset (Nat × Nat × Nat)) (v : Nat) : Nat :=
  (S.filter (fun t => t.1 = v ∨ t.2.1 = v ∨ t.2.2 = v)).card

def Removable (S : Finset (Nat × Nat × Nat)) (t : Nat × Nat × Nat) : Prop :=
  t ∈ S ∧ (occ S t.1 = 1 ∨ occ S t.2.1 = 1 ∨ occ S t.2.2 = 1)

inductive BCEReach : Finset (Nat × Nat × Nat) → Finset (Nat × Nat × Nat) → Prop where
  | refl (S : Finset (Nat × Nat × Nat)) : BCEReach S S
  | remove {S S' : Finset (Nat × Nat × Nat)} {t : Nat × Nat × Nat}
      (hreach : BCEReach S S') (hrem : Removable S' t) :
      BCEReach S (S'.erase t)

def BCEFix (S : Finset (Nat × Nat × Nat)) : Prop :=
  ∀ t ∈ S, occ S t.1 ≠ 1 ∧ occ S t.2.1 ≠ 1 ∧ occ S t.2.2 ≠ 1

def SatTriple (σ : Nat → Bool) (t : Nat × Nat × Nat) : Prop :=
  (σ t.1 = true ∨ σ t.2.1 = true ∨ σ t.2.2 = true) ∧
  (σ t.1 = false ∨ σ t.2.1 = false ∨ σ t.2.2 = false)

def SatFormula (S : Finset (Nat × Nat × Nat)) (σ : Nat → Bool) : Prop :=
  ∀ t ∈ S, SatTriple σ t

def claim_1 : Prop :=
  (∀ n : Nat, n = 7824 ∨ n = 7825 →
    (∃ S' : Finset (Nat × Nat × Nat), BCEReach (PT n) S' ∧ BCEFix S') ∧
    ∀ S' : Finset (Nat × Nat × Nat), BCEReach (PT n) S' → BCEFix S' →
      ∀ σ : Nat → Bool, SatFormula S' σ →
        ∃ τ : Nat → Bool, SatFormula (PT n) τ) ∧
  (∀ (S : Finset (Nat × Nat × Nat)) (t : Nat × Nat × Nat),
    Removable S t → occ S t.1 = 1 →
    occ (S.erase t) t.2.1 + 1 = occ S t.2.1 ∧
    occ (S.erase t) t.2.2 + 1 = occ S t.2.2 ∧
    (occ S t.2.1 = 2 → occ (S.erase t) t.2.1 = 1) ∧
    (occ S t.2.2 = 2 → occ (S.erase t) t.2.2 = 1))

end Audit.A2565s7
