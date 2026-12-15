import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1744s1

abbrev TriWord := List (Fin 3)

def triAdj : TriWord → TriWord → Prop
  | a::s, b::t =>
      (a = b ∧ triAdj s t) ∨
      (a ≠ b ∧ s.length = t.length ∧ s = List.replicate s.length b ∧ t = List.replicate t.length a)
  | _, _ => False

def triPath (k : ℕ) (u v : TriWord) (l : List TriWord) : Prop :=
  l.head? = some u ∧ l.getLast? = some v ∧ l.Nodup ∧
  (∀ w ∈ l, w.length = k) ∧ l.IsChain triAdj

def claim_1 : Prop :=
  ∀ (r : ℕ) (i j : Fin 3), i ≠ j →
    ∀ (s t : TriWord), s.length = r → t.length = r →
    ∀ l : List TriWord, triPath (r+1) (j::s) (i::t) l →
    (∀ p : List TriWord, triPath (r+1) (j::s) (i::t) p → l.length ≤ p.length) →
      (i :: List.replicate r j) ∈ l ∧ (j :: List.replicate r i) ∈ l

end Audit.A1744s1
