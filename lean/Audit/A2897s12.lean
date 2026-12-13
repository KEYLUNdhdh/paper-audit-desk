import Mathlib

set_option autoImplicit false

namespace Audit.A2897s12

def outDeg {V : Type} [DecidableEq V] (A : Finset (V × V)) (x : V) : Nat :=
  (A.filter fun p => p.1 = x).card
def inDeg {V : Type} [DecidableEq V] (A : Finset (V × V)) (x : V) : Nat :=
  (A.filter fun p => p.2 = x).card
def col {V : Type} (G : Nat → V → V → Bool) (n i : Nat) (a b : V) : Prop :=
  1 ≤ i ∧ i ≤ n / 2 ∧ G i a b = true
def IsD {V : Type} (A M : Finset (V × V)) (phi : V → V → Nat) (G : Nat → V → V → Bool) (n : Nat) : Prop :=
  ∀ a b, (a, b) ∈ A ↔ ∃ z, (a, z) ∈ M ∧ col G n (phi a z) a b ∧ b ≠ z
def IsMatching {V : Type} (M : Finset (V × V)) : Prop :=
  (∀ a b, (a, b) ∈ M → (b, a) ∈ M) ∧ (∀ a, (a, a) ∉ M) ∧
  (∀ a b c, (a, b) ∈ M → (a, c) ∈ M → b = c)
def IsPartial {V : Type} (M : Finset (V × V)) (phi : V → V → Nat) (G : Nat → V → V → Bool) (n : Nat) : Prop :=
  IsMatching M ∧ (∀ a b, phi a b = phi b a) ∧
  (∀ a b, (a, b) ∈ M → col G n (phi a b) a b) ∧
  (∀ a b c d, (a, b) ∈ M → (c, d) ∈ M → phi a b = phi c d → (a = c ∧ b = d) ∨ (a = d ∧ b = c))
def DeltaCond {V : Type} [DecidableEq V] (Vall : Finset V) (G : Nat → V → V → Bool) (n : Nat) : Prop :=
  ∀ i x, 1 ≤ i → i ≤ n / 2 → x ∈ Vall → n / 2 ≤ (Vall.filter fun y => G i x y = true).card
def claim_1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (n ell : Nat) (Vall : Finset V)
    (G : Nat → V → V → Bool) (M A : Finset (V × V)) (phi : V → V → Nat),
    Even n → 2 ≤ n → ell = n / 2 - 1 → Vall.card = n →
    DeltaCond Vall G n → IsPartial M phi G n → M.card = 2 * ell →
    IsD A M phi G n →
    (∀ x ∈ Vall, x ∉ (M.image Prod.fst ∪ M.image Prod.snd) → inDeg A x ≤ ell - 1) →
    (∀ x ∈ Vall, inDeg A x ≤ ell) →
    ((M.image Prod.fst ∪ M.image Prod.snd).filter fun x => ell - 1 ≤ inDeg A x).card ≤ n / 2 - 1 →
    n / 2 - 1 = ell →
    (A.card ≤ ell ^ 2 + ell * (ell - 2) + 2 * (ell - 1) ∧
      ell ^ 2 + ell * (ell - 2) + 2 * (ell - 1) < 2 * ell ^ 2)

end Audit.A2897s12
