import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3913s12

def flipSet {n : ℕ} (w : Fin n → Bool) (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => if i ∈ S then (if w i then false else true) else w i

def shiftFun {n : ℕ} (f : (Fin n → Bool) → Bool) (T : Finset (Fin n)) : (Fin n → Bool) → Bool :=
  fun x => f (flipSet x T)

def reorderFun {n : ℕ} (f : (Fin n → Bool) → Bool) (σ : Equiv.Perm (Fin n)) : (Fin n → Bool) → Bool :=
  fun x => f (fun i => x (σ i))

def bsAtLeast {n : ℕ} (f : (Fin n → Bool) → Bool) (w : Fin n → Bool) (k : ℕ) : Prop :=
  ∃ B : Fin k → Finset (Fin n),
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    ∀ i, f w ≠ f (flipSet w (B i))

def bsGe {n : ℕ} (f : (Fin n → Bool) → Bool) (k : ℕ) : Prop :=
  ∃ w, bsAtLeast f w k

def sCount {n : ℕ} (f : (Fin n → Bool) → Bool) (w : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => f w ≠ f (flipSet w {i}))).card

def sGe {n : ℕ} (f : (Fin n → Bool) → Bool) (k : ℕ) : Prop :=
  ∃ w, k ≤ sCount f w

def blockInterval {n b : ℕ} (p : Fin b → ℕ) (i : Fin b) : Finset (Fin n) :=
  Finset.univ.filter (fun idx =>
    Finset.sum (Finset.univ.filter (fun j => j < i)) p ≤ idx.val ∧
    idx.val < Finset.sum (Finset.univ.filter (fun j => j < i)) p + p i)

def claim_1 : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (bound : ℕ),
    (∀ (T : Finset (Fin n)) (k : ℕ), bsGe (shiftFun f T) k ↔ bsGe f k) ∧
    (∀ (T : Finset (Fin n)) (k : ℕ), sGe (shiftFun f T) k ↔ sGe f k) ∧
    ∃ T : Finset (Fin n),
      shiftFun f T (fun _ => false) = false ∧
      (∀ k : ℕ, bsGe (shiftFun f T) k → bsAtLeast (shiftFun f T) (fun _ => false) k) ∧
      (bsGe f bound →
        ∃ (p : Fin bound → ℕ) (σ : Equiv.Perm (Fin n)),
          (∀ i, 0 < p i) ∧
          Finset.sum Finset.univ p = n ∧
          reorderFun (shiftFun f T) σ (fun _ => false) = false ∧
          ∀ i, reorderFun (shiftFun f T) σ (flipSet (fun _ => false) (blockInterval p i)) = true)

end Audit.A3913s12
