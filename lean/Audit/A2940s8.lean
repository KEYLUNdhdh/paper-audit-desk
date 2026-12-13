import Mathlib

set_option autoImplicit false

namespace Audit.A2940s8

def flipSet {n : ℕ} (w : Fin n → Bool) (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => if i ∈ S then !(w i) else w i

def sensitivityAt {n : ℕ} (f : (Fin n → Bool) → Bool) (w : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => f w ≠ f (flipSet w {i}))).card

def blockSensitivityAt {n : ℕ} (f : (Fin n → Bool) → Bool) (w : Fin n → Bool) : ℕ :=
  let fam : Finset (Finset (Finset (Fin n))) :=
    Finset.univ.filter (fun Bf => (∀ B ∈ Bf, B.Nonempty ∧ f w ≠ f (flipSet w B)) ∧ (∀ B ∈ Bf, ∀ C ∈ Bf, B ≠ C → B ∩ C = ∅))
  fam.sup Finset.card

def sensitivity {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  Finset.univ.sup (fun w => sensitivityAt f w)

def blockSensitivity {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  Finset.univ.sup (fun w => blockSensitivityAt f w)

def claim_1 : Prop :=
  ∀ n s bs : ℕ, n ≤ 12 →
    ((∃ f : (Fin n → Bool) → Bool, sensitivity f = s ∧ blockSensitivity f = bs) ↔
    ((4 ≤ n ∧ s = 2 ∧ bs = 3) ∨
    (5 ≤ n ∧ s = 3 ∧ bs = 4) ∨
    (6 ≤ n ∧ s = 4 ∧ bs = 5) ∨
    (7 ≤ n ∧ s = 3 ∧ bs = 5) ∨
    (7 ≤ n ∧ s = 5 ∧ bs = 6) ∨
    (8 ≤ n ∧ s = 4 ∧ bs = 6) ∨
    (8 ≤ n ∧ s = 6 ∧ bs = 7) ∨
    (9 ≤ n ∧ s = 3 ∧ bs = 6) ∨
    (9 ≤ n ∧ s = 5 ∧ bs = 7) ∨
    (9 ≤ n ∧ s = 7 ∧ bs = 8) ∨
    (10 ≤ n ∧ s = 4 ∧ bs = 7) ∨
    (10 ≤ n ∧ s = 6 ∧ bs = 8) ∨
    (10 ≤ n ∧ s = 8 ∧ bs = 9) ∨
    (11 ≤ n ∧ s = 5 ∧ bs = 8) ∨
    (11 ≤ n ∧ s = 7 ∧ bs = 9) ∨
    (11 ≤ n ∧ s = 9 ∧ bs = 10) ∨
    (n = 12 ∧ s = 4 ∧ bs = 8) ∨
    (n = 12 ∧ s = 6 ∧ bs = 9) ∨
    (n = 12 ∧ s = 8 ∧ bs = 10) ∨
    (n = 12 ∧ s = 10 ∧ bs = 11)))

end Audit.A2940s8
