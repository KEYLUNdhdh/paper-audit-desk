import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s4

def suppSet {k : ℕ} {F : Type} [Field F] (x : Fin k → F) : Set (Fin k) := {i | x i ≠ 0}
def isHyperedge {k n r : ℕ} {F : Type} [Field F] (c : Fin n → Fin k → F) (S : Finset (Fin n)) : Prop :=
  S.card ≤ r + 1 ∧ ∃ lam : Fin n → F, (∀ i ∈ S, lam i ≠ 0) ∧ ∑ i ∈ S, lam i • c i = 0
def hasPerpCodeword {k n r : ℕ} {F : Type} [Field F] (c : Fin n → Fin k → F) (S : Finset (Fin n)) : Prop :=
  ∃ w : Fin n → F, (∀ i, w i • c i = w i • c i) ∧ (∑ i, w i • c i) = 0 ∧ {i | w i ≠ 0} = ↑S ∧ Set.ncard {i | w i ≠ 0} ≤ r + 1 ∧ ∀ i ∈ S, w i ≠ 0
def hasLocality {k n r : ℕ} {F : Type} [Field F] (c : Fin n → Fin k → F) : Prop :=
  ∀ i : Fin n, ∃ S : Finset (Fin n), isHyperedge (r := r) c S ∧ i ∈ S
def incidentPoints {k n r : ℕ} {F : Type} [Field F] (c : Fin n → Fin k → F) : Set (Fin k → F) :=
  {v | ∃ i, (∃ S : Finset (Fin n), isHyperedge (r := r) c S ∧ i ∈ S) ∧ v = c i}
def hasInformationLocality {k n r : ℕ} {F : Type} [Field F] (c : Fin n → Fin k → F) : Prop :=
  Submodule.span F (incidentPoints (r := r) c) = ⊤
def claim_1 : Prop :=
  ∀ (k n r : ℕ) (F : Type) [Field F] (c : Fin n → Fin k → F),
    (∀ S : Finset (Fin n), isHyperedge (r := r) c S ↔ hasPerpCodeword (r := r) c S) ∧
    (hasLocality (r := r) c ↔ ∀ i : Fin n, ∃ S : Finset (Fin n), isHyperedge (r := r) c S ∧ i ∈ S) ∧
    (hasInformationLocality (r := r) c ↔ Submodule.span F (incidentPoints (r := r) c) = ⊤)

end Audit.A3759s4
