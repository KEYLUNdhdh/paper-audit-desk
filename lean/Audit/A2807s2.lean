import Mathlib

set_option autoImplicit false

namespace Audit.A2807s2

inductive HomRel {Xf : Type} {Itype : Type}
    (r : Itype → Xf → Xf)
    (s : ∀ i : Itype, Xf → (Itype → ℤ) → (Itype → ℤ)) :
    Xf → Xf → ((Itype → ℤ) → (Itype → ℤ)) → Prop where
  | gen (i : Itype) (X : Xf) : HomRel r s X (r i X) (s i X)
  | idm (X : Xf) : HomRel r s X X (fun v => v)
  | comp {X Y Z : Xf} {f g : (Itype → ℤ) → (Itype → ℤ)} :
      HomRel r s X Y f → HomRel r s Y Z g → HomRel r s X Z (g ∘ f)

def claim_1 : Prop :=
  ∀ (Xf : Type) [Nonempty Xf] (Itype : Type) [DecidableEq Itype] [Finite Itype]
    (r : Itype → Xf → Xf)
    (Amat : Xf → Itype → Itype → ℤ),
    (∀ i X, r i (r i X) = X) →
    (∀ i X j, Amat X i j = Amat (r i X) i j) →
    ∀ (s : ∀ i : Itype, Xf → (Itype → ℤ) → (Itype → ℤ)),
      (∀ i X j,
        s i X (Pi.single j (1 : ℤ)) =
          Pi.single j (1 : ℤ) - (Amat X i j) • Pi.single i (1 : ℤ)) →
      ∀ (Δ : Xf → Set (Itype → ℤ)),
        (∀ X,
          Δ X =
            {v | v ∈ Δ X ∧ ∀ i, 0 ≤ v i} ∪
              {v | ∃ w, w ∈ Δ X ∧ (∀ i, 0 ≤ w i) ∧ v = -w}) →
        (∀ i X,
          Δ X ∩ Set.range (fun n : ℤ => n • Pi.single i (1 : ℤ)) =
            {Pi.single i (1 : ℤ), -Pi.single i (1 : ℤ)}) →
        (∀ i X, s i X '' Δ X = Δ (r i X)) →
        (∀ i j X, i ≠ j →
          ((r i ∘ r j)^[Nat.card
            ↥(Δ X ∩ {v | ∃ a b : ℕ,
              v = (a : ℤ) • Pi.single i (1 : ℤ) +
                (b : ℤ) • Pi.single j (1 : ℤ)})]) X = X) →
        ∀ X,
          {v | ∃ (i : Itype) (w : (Itype → ℤ) → (Itype → ℤ)) (Y : Xf),
            HomRel r s Y X w ∧ v = w (Pi.single i (1 : ℤ))} ⊆ Δ X

end Audit.A2807s2
