import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3808s11

inductive Reach {V : Type} (E : Finset (V × V)) : V → V → Prop where
  | refl (v : V) : Reach E v v
  | step {a b c : V} : ((a, b) ∈ E ∨ (b, a) ∈ E) → Reach E a b → Reach E b c → Reach E a c

def degOf {V : Type} [DecidableEq V] (E : Finset (V × V)) (v : V) : ℕ :=
  (E.filter (fun e => e.1 = v ∨ e.2 = v)).card

def countOf {V : Type} [DecidableEq V] {q : ℕ} {E : Finset (V × V)}
    (s : Fin q → {e // e ∈ E}) (e : V × V) : ℝ :=
  ((Finset.univ.filter (fun i => (s i).1 = e)).card : ℝ)

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (E : Finset (V × V)) (w p : V × V → ℝ) (β : ℝ) (q : ℕ),
    (∀ u v : V, Reach E u v) →
    (∀ e ∈ E, 0 < w e) →
    (0 < β ∧ β < 1) →
    (4 * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / β < (q : ℝ)) →
    (∀ e ∈ E, β / ((Fintype.card V : ℝ) *
      min (degOf E e.1 : ℝ) (degOf E e.2 : ℝ)) ≤ p e) →
    (1 - 1 / (Fintype.card V : ℝ) ≤
      ∑ s : Fin q → {e // e ∈ E},
        (if (∀ v : V,
          ∑ e ∈ E.filter (fun e => e.1 = v ∨ e.2 = v),
            countOf s e / ((q : ℝ) * p e) ≤ 2 * (degOf E v : ℝ))
        then ∏ i : Fin q, p (s i).1 else 0))

end Audit.A3808s11
