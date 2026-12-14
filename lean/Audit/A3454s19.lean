import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s19

def wt {F : Type} [Field F] [DecidableEq F] {n : ℕ} (v : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

def hasParams {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (k d : ℕ) : Prop :=
  Module.finrank F C = k ∧
  (∀ v ∈ C, v ≠ 0 → d ≤ wt v) ∧
  (k = 0 ∨ ∃ v ∈ C, v ≠ 0 ∧ wt v = d)

def isMDS {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (k : ℕ) : Prop :=
  ∀ v ∈ C, v ≠ 0 → n + 1 ≤ wt v + k

def isHermLCD {F : Type} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (τ : F → F) : Prop :=
  ∀ v ∈ C, (∀ c ∈ C, ∑ i, v i * τ (c i) = 0) → v = 0

def claim_1 : Prop :=
  ∀ (p q m₀ k n : ℕ) (E : Type) [Field E] [Fintype E] [DecidableEq E],
    p.Prime → 0 < m₀ → q = p ^ m₀ → Fintype.card E = q ^ 2 →
    0 ≤ k → k ≤ q - 2 → 0 ≤ k → k ≤ n → n ≤ q + 1 →
    (∃ C : Submodule E (Fin n → E),
      hasParams C k (n - k + 1) ∧ isMDS C k ∧
      isHermLCD C (fun x => x ^ q)) ∧
    (∃ C : Submodule E (Fin n → E),
      hasParams C (n - k) (k + 1) ∧ isMDS C (n - k) ∧
      isHermLCD C (fun x => x ^ q))

end Audit.A3454s19
