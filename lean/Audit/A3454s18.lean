import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s18

def wt {F : Type} [Zero F] [DecidableEq F] {n : ℕ} (v : Fin n → F) : ℕ :=
  Finset.card (Finset.univ.filter fun i => v i ≠ 0)

def genRow {F : Type} [Field F] {k t : ℕ} (P : Matrix (Fin k) (Fin t) F) (a : F) (r : Fin k) : Fin (k + t) → F :=
  Fin.append (fun j : Fin k => if j = r then (1 : F) else 0) (fun j : Fin t => a * P r j)

def genCode {F : Type} [Field F] {k t : ℕ} (P : Matrix (Fin k) (Fin t) F) (a : F) : Submodule F (Fin (k + t) → F) :=
  Submodule.span F (Set.range (genRow P a))

def hermSelfOrth {F : Type} [Field F] [Fintype F] {n : ℕ} (conjF : F → F) (C : Submodule F (Fin n → F)) : Prop :=
  ∀ b c : Fin n → F, b ∈ C → c ∈ C → ∑ i : Fin n, b i * conjF (c i) = 0

def hermLCD {F : Type} [Field F] [Fintype F] {n : ℕ} (conjF : F → F) (C : Submodule F (Fin n → F)) : Prop :=
  ∀ v : Fin n → F, v ∈ C → (∀ c : Fin n → F, c ∈ C → ∑ i : Fin n, v i * conjF (c i) = 0) → v = 0

def hasParams {F : Type} [Field F] [DecidableEq F] {n k d : ℕ} (C : Submodule F (Fin n → F)) : Prop :=
  Module.finrank F C = k ∧
  (∀ v : Fin n → F, v ∈ C → v ≠ 0 → d ≤ wt v) ∧
  (∃ v : Fin n → F, v ∈ C ∧ v ≠ 0 ∧ wt v = d)

def claim_1 : Prop :=
  ∀ (p m k t d : ℕ), p.Prime → 0 < m →
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
  Fintype.card F = (p ^ m) ^ 2 →
  ∀ (P : Matrix (Fin k) (Fin t) F) (γ α : F),
  (∀ x : F, x ≠ 0 → ∃ i : ℕ, γ ^ i = x) →
  α ≠ 0 →
  ¬ (∃ i : ℕ, i ≤ p ^ m ∧ α = γ ^ ((p ^ m - 1) * i)) →
  hasParams (n := k + t) (k := k) (d := d) (genCode P 1) →
  hermSelfOrth (conjF := fun x : F => x ^ (p ^ m)) (genCode P 1) →
  hermLCD (conjF := fun x : F => x ^ (p ^ m)) (genCode P α) ∧
  hasParams (n := k + t) (k := k) (d := d) (genCode P α)

end Audit.A3454s18
