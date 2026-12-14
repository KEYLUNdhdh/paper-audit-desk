import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s40

def suppSet2 {k : ℕ} {F : Type} [Field F] (x : Fin k → F) : Set (Fin k) := {i | x i ≠ 0}
def encoderOf {k n : ℕ} {F : Type} [Field F] (c : Fin n → Fin k → F) (x : Fin k → F) : Fin n → F :=
  fun i => ∑ j, c i j * x j
def rowCode {k n : ℕ} {F : Type} [Field F] (c : Fin n → Fin k → F) (Sj : Finset (Fin k)) : Set (Fin n → F) :=
  {v | ∃ x : Fin k → F, (∀ j, x j ≠ 0 → j ∈ Sj) ∧ v = encoderOf c x}
def rowSupport {k n : ℕ} {F : Type} [Field F] (c : Fin n → Fin k → F) (Sj : Finset (Fin k)) : Set (Fin n) :=
  {i | ∃ v ∈ rowCode c Sj, v i ≠ 0}
def distAtLeast {k n d : ℕ} {F : Type} [Field F] (c : Fin n → Fin k → F) (Sj : Finset (Fin k)) : Prop :=
  ∀ x : Fin k → F, x ≠ 0 → (∀ j, x j ≠ 0 → j ∈ Sj) → d ≤ Set.ncard (suppSet2 (encoderOf c x))
def indepSymbols {k n r : ℕ} {F : Type} [Field F] (c : Fin n → Fin k → F) (Rj : Finset (Fin n)) : Prop :=
  ∀ T : Finset (Fin n), T ⊆ Rj → T.card = r → ∀ lam : Fin n → F, (∀ i, i ∉ T → lam i = 0) → (∑ i ∈ T, lam i • c i) = 0 → ∀ i ∈ T, lam i = 0
def claim_1 : Prop :=
  ∀ (k n r d : ℕ) (F : Type) [Field F] (c : Fin n → Fin k → F) (Sj : Finset (Fin k)) (Rj : Finset (Fin n))
    (p : Fin k → F) (L : Finset (Fin n)) (lam0 : Fin n → F),
    Sj.card = r → Rj.card = r + d - 1 → distAtLeast (d := d) c Sj →
    p = ∑ i ∈ L, lam0 i • c i →
    rowSupport c Sj = ↑Rj ∧
    Module.finrank F (Submodule.span F (rowCode c Sj)) = r ∧
    indepSymbols (r := r) c Rj ∧
    ∃ lam : Fin n → F, (∑ i ∈ Rj, lam i • c i) = 0 ∧ (∃ i ∈ Rj, lam i ≠ 0) ∧
      Set.ncard {i | i ∈ Rj ∧ lam i ≠ 0} ≤ (Rj ∩ L).card + 1

end Audit.A3759s40
