import Mathlib

set_option autoImplicit false

namespace Audit.A2897s16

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
def swapM {V : Type} [DecidableEq V] (M : Finset (V × V)) (x y z : V) : Finset (V × V) :=
  (M.filter fun p => ¬ ((p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x))) ∪ {(y, z), (z, y)}
def swapPhi {V : Type} [DecidableEq V] (phi : V → V → Nat) (y z : V) (i : Nat) : V → V → Nat :=
  fun a b => if (a = y ∧ b = z) ∨ (a = z ∧ b = y) then i else phi a b
def claim_1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (n ell : Nat) (Vall : Finset V)
    (G : Nat → V → V → Bool) (M A : Finset (V × V)) (phi : V → V → Nat)
    (x y z z' : V),
    Even n → 2 ≤ n → ell = n / 2 - 1 → Vall.card = n →
    DeltaCond Vall G n → IsPartial M phi G n → M.card = 2 * ell →
    IsD A M phi G n → (x, y) ∈ M → phi x y = 2 →
    (∀ a b, (a, b) ∈ M → phi a b ≠ 1) →
    Vall \ (M.image Prod.fst ∪ M.image Prod.snd) = {z, z'} →
    ell + 1 ≤ inDeg A x →
    ∀ i ∈ ({1, 2} : Finset Nat), ∀ zt : V, (zt = z ∨ zt = z') → col G n i y zt →
      ∃ A' : Finset (V × V), IsD A' (swapM M x y zt) (swapPhi phi y zt i) G n ∧ ell + 1 ≤ inDeg A' x

end Audit.A2897s16
