import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s38

def wt {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (v : Fin n → F) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

def cnt {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (C : Finset (Fin n → F)) (i : ℕ) : ℕ :=
  (C.filter fun v => wt v = i).card

def codeSet {K F : Type*} [Field K] [Field F] [Fintype K] [DecidableEq F]
    (tr : K → F) (a : K) (N n : ℕ) : Finset (Fin n → F) :=
  Finset.univ.image fun β i => tr (β * a ^ (N * i.val))

def claim_1 : Prop :=
  Nat.Prime 2 ∧ (4 : ℕ) = 2 ^ 2 ∧ (64 : ℕ) = 4 ^ 3 ∧ 9 = 3 * (4 - 1) ∧
  9 ∣ 63 ∧ 7 * 9 = 63 ∧
  ∀ (K F : Type) [Field K] [Field F] [Fintype K] [Fintype F]
      [DecidableEq K] [DecidableEq F] (tr : K → F) (α : Kˣ),
    Fintype.card F = 4 → Fintype.card K = 64 → orderOf α = 63 →
    Function.Surjective tr → (∀ x y : K, tr (x + y) = tr x + tr y) →
    let C := codeSet tr (α : K) 9 7
    C.card = 4 ^ 3 ∧ cnt C 0 = 1 ∧ cnt C 4 = 21 ∧ cnt C 6 = 42 ∧
    (∀ i : ℕ, i ≠ 0 → i ≠ 4 → i ≠ 6 → cnt C i = 0) ∧
    (∀ v : Fin 7 → F, v ∈ C → v ≠ 0 → 4 ≤ wt v) ∧
    (∃ v : Fin 7 → F, v ∈ C ∧ wt v = 4)

end Audit.A3443s38
