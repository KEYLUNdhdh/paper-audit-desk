import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1640s2

def isComposition (γ : List ℕ) (n : ℕ) : Prop :=
  γ.sum = n ∧ ∀ x ∈ γ, 0 < x

def isPartition (lam : List ℕ) (n : ℕ) : Prop :=
  lam.Pairwise (· ≥ ·) ∧ isComposition lam n

def zOf (n : ℕ) (lam : List ℕ) : ℚ :=
  ∏ i ∈ Finset.Icc 1 n,
    ((i : ℚ) ^ (lam.count i) * ((lam.count i).factorial : ℚ))

def basisVector {n : ℕ} (B : Finset (Fin n)) : Fin n → ℝ :=
  fun i => if i ∈ B then 1 else 0

noncomputable def indicatorPolytope {n : ℕ} (bases : Finset (Finset (Fin n))) (x : Fin n → ℝ) : ℤ :=
  Set.indicator (convexHull ℝ (basisVector '' ↑bases)) (fun _ => 1) x

def IsValuativeInvariant {A : Type} [CommRing A]
    (f : ∀ n : ℕ, Finset (Finset (Fin n)) → A) : Prop :=
  (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (bases : Finset (Finset (Fin n))),
    f n (bases.image fun T => T.image σ) = f n bases) ∧
  (∀ (n : ℕ) (s : Finset (Finset (Finset (Fin n))))
      (c : Finset (Finset (Fin n)) → ℤ),
    (∀ x : Fin n → ℝ, ∑ bases ∈ s, c bases * indicatorPolytope bases x = 0) →
    ∑ bases ∈ s, c bases • f n bases = 0)

def uniformBases (m a b : ℕ) : Finset (Finset (Fin (m * (a + b)))) :=
  Finset.univ.filter fun B => B.card = m * b

def catalanSet (n a b : ℕ) : Finset (Fin (n * (a + b))) :=
  Finset.univ.filter fun i => a ≤ i.val % (a + b)

def schubertBases {n : ℕ} (S : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun T =>
    T.card = S.card ∧ ∀ u : Fin n,
      (S.filter fun i => i ≤ u).card ≤ (T.filter fun i => i ≤ u).card

def catalanBases (n a b : ℕ) : Finset (Finset (Fin (n * (a + b)))) :=
  schubertBases (catalanSet n a b)

def uniformProduct {A : Type} [CommRing A]
    (f : ∀ n : ℕ, Finset (Finset (Fin n)) → A) (a b : ℕ) (γ : List ℕ) : A :=
  (γ.map fun m => f (m * (a + b)) (uniformBases m a b)).prod

def countsList (n : ℕ) (α : Fin n → ℕ) : List ℕ :=
  (List.finRange n).flatMap fun i => List.replicate (α i) (i.val + 1)

def zOfCounts (n : ℕ) (α : Fin n → ℕ) : ℚ :=
  ∏ i : Fin n,
    (((i.val + 1 : ℕ) : ℚ) ^ (α i) * ((α i).factorial : ℚ))

def claim_1 : Prop :=
  ∀ (A : Type) [CommRing A] [Module ℚ A]
    (f : ∀ n : ℕ, Finset (Finset (Fin n)) → A),
    IsValuativeInvariant f →
    ∀ (n a b : ℕ), 0 < a → 0 < b →
      f (n * (a + b)) (catalanBases n a b) =
        ∑ α ∈ Finset.filter
            (fun α : Fin n → ℕ => ∑ i, (i.val + 1) * α i = n)
            (Fintype.piFinset fun _ => Finset.range (n + 1)),
          (1 / zOfCounts n α) • uniformProduct f a b (countsList n α)

end Audit.A1640s2
