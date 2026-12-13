import Mathlib

set_option autoImplicit false

namespace Audit.A2862s1

def flagMinVal {n : ℕ} (F : Finset (Fin (n + 1))) : ℕ :=
  if h : F.Nonempty then (F.min' h).val else 0

def isInitialDescendingFlag {n k : ℕ}
    (flats : Finset (Finset (Fin (n + 1))))
    (rank : Finset (Fin (n + 1)) → ℕ)
    (F : Fin k → Finset (Fin (n + 1))) : Prop :=
  (∀ i, F i ∈ flats) ∧
  (∀ i j, i < j → F i ⊂ F j) ∧
  (∀ i, (F i).Nonempty) ∧
  (∀ i, rank (F i) = i.val + 1) ∧
  (∀ i, 0 < flagMinVal (F i)) ∧
  (∀ i : Fin k, ∀ h : i.val + 1 < k,
    flagMinVal (F ⟨i.val + 1, h⟩) < flagMinVal (F i))

noncomputable def cardInitialDescendingFlags {n : ℕ} (k : ℕ)
    (flats : Finset (Finset (Fin (n + 1))))
    (rank : Finset (Fin (n + 1)) → ℕ) : ℕ :=
  @Finset.card (Fin k → Finset (Fin (n + 1)))
    (@Finset.filter (Fin k → Finset (Fin (n + 1)))
      (fun F => isInitialDescendingFlag flats rank F)
      (Classical.decPred _)
      Finset.univ)

def claim_1 : Prop :=
  ∀ (n r k : ℕ)
    (flats : Finset (Finset (Fin (n + 1))))
    (rank : Finset (Fin (n + 1)) → ℕ)
    (mobius : Finset (Fin (n + 1)) → ℤ)
    (mu : ℕ → ℤ)
    (reducedChar : Polynomial ℤ),
    k ≤ r →
    (∅ : Finset (Fin (n + 1))) ∈ flats →
    rank ∅ = 0 →
    rank Finset.univ = r + 1 →
    (∀ F ∈ flats, ∀ G ∈ flats, F ⊆ G → rank F ≤ rank G) →
    (∀ x : Fin (n + 1), rank {x} = 1) →
    (∀ x y : Fin (n + 1), x ≠ y → rank {x, y} ≠ 1) →
    (∀ F ∈ flats,
      Finset.sum (Finset.filter (fun G => G ⊆ F) flats) mobius =
        if F = ∅ then 1 else 0) →
    reducedChar * (Polynomial.X - 1) =
      Finset.sum flats
        (fun F => Polynomial.C (mobius F) * Polynomial.X ^ (r + 1 - rank F)) →
    reducedChar =
      Finset.sum (Finset.range (r + 1))
        (fun i => Polynomial.C (((-1 : ℤ) ^ i) * mu i) * Polynomial.X ^ (r - i)) →
    mu k = (cardInitialDescendingFlags k flats rank : ℤ)

end Audit.A2862s1
