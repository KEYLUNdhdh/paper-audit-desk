import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3957

open scoped BigOperators

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def dset (P : Finset Plane) : Finset ℝ :=
  P.offDiag.image (fun pq => dist pq.1 pq.2)

noncomputable def fibers (P : Finset Plane) (r : ℝ) : Finset (Plane × Plane) :=
  P.offDiag.filter (fun pq => dist pq.1 pq.2 = r)

noncomputable def qset (P : Finset Plane) : Finset ((Plane × Plane) × (Plane × Plane)) :=
  ((P.product P).product (P.product P)).filter
    (fun q => dist q.1.1 q.1.2 = dist q.2.1 q.2.2 ∧ dist q.1.1 q.1.2 ≠ 0)

abbrev Mot := { f : ℂ → ℂ // ∃ (a b : ℂ), ‖a‖ = 1 ∧ ∀ z, f z = a * z + b }

/-- Lemma (Cauchy--Schwarz): |d(P)| ≥ (N^4 - 2N^3)/|Q(P)|. -/
def claim_1 : Prop :=
  ∀ P : Finset Plane,
    ((dset P).card : ℝ) ≥
      (((P.card : ℝ)^4 - 2 * (P.card : ℝ)^3) / ((qset P).card : ℝ))

/-- Proposition (rigidmotion): unique positively oriented rigid motion
    sending p1 to p3 and p2 to p4 for a distance quadruple. -/
def claim_2 : Prop :=
  ∀ (P : Finset ℂ) (p1 p2 p3 p4 : ℂ),
    p1 ∈ P → p2 ∈ P → p3 ∈ P → p4 ∈ P →
    ‖p2 - p1‖ = ‖p4 - p3‖ → p1 ≠ p2 →
    ∃! g : Mot, g.1 p1 = p3 ∧ g.1 p2 = p4

/-- Theorem 1.1 (main): a set of N points determines ≳ N/log N distinct distances. -/
def claim_3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ P : Finset Plane, 2 ≤ P.card →
    ((dset P).card : ℝ) > C * (P.card : ℝ) / Real.log (P.card : ℝ)

/-- The rigid motion determined by the formula of claim_2's proof, when the
    distance hypothesis holds, and the identity motion otherwise. -/
noncomputable def motionOf (p1 p2 p3 p4 : ℂ) : Mot :=
  if h : p2 ≠ p1 ∧ ‖p2 - p1‖ = ‖p4 - p3‖ then
    ⟨fun z => ((p4 - p3) / (p2 - p1)) * z + (p3 - ((p4 - p3) / (p2 - p1)) * p1),
      ⟨(p4 - p3) / (p2 - p1), p3 - ((p4 - p3) / (p2 - p1)) * p1,
        by
          have hne : ‖p4 - p3‖ ≠ 0 := by
            rw [← h.2]
            exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.1)
          rw [norm_div, h.2]
          exact div_self hne,
        fun z => rfl⟩⟩
  else
    ⟨fun z => z, ⟨1, 0, by norm_num, fun z => by simp⟩⟩

/-- Distance quadruples over `Finset ℂ`. -/
noncomputable def qsetC (P : Finset ℂ) : Finset ((ℂ × ℂ) × (ℂ × ℂ)) :=
  ((P.product P).product (P.product P)).filter
    (fun q => dist q.1.1 q.1.2 = dist q.2.1 q.2.2 ∧ dist q.1.1 q.1.2 ≠ 0)

/-- Partial symmetries: motions `g` with `|P ∩ gP| ≥ k`, where the intersection
    cardinality is written as `#{y ∈ P | g y ∈ P}`. -/
def GkSet (P : Finset ℂ) (k : ℕ) : Set Mot :=
  {g | k ≤ (P.filter (fun y => g.1 y ∈ P)).card}

/-- Proposition 2.2 (quadbound): |Q(P)| ≲ N^3 log N. -/
def claim_4 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ P : Finset Plane,
    ((qset P).card : ℝ) ≤ C * (P.card : ℝ) ^ 3 * Real.log (P.card : ℝ)

noncomputable def ePreimageCount (P : Finset ℂ) (g : Mot) : ℕ := by
  classical
  exact ((qsetC P).filter
    (fun q : (ℂ × ℂ) × (ℂ × ℂ) => motionOf q.1.1 q.1.2 q.2.1 q.2.2 = g)).card

/-- Lemma 2.4 (inverseimage): the number of quadruples in E^{-1}(g) is 2 * C(k,2),
    where k = |P ∩ gP|. -/
def claim_5 : Prop :=
  ∀ (P : Finset ℂ) (g : Mot),
    ePreimageCount P g
      = 2 * Nat.choose (P.filter (fun y => g.1 y ∈ P)).card 2

/-- Proposition 2.5 (partsymmbound): |G_k(P)| ≲ N^3 k^{-2} for 2 ≤ k ≤ N. -/
def claim_6 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℂ) (k : ℕ), 2 ≤ k → k ≤ P.card →
    ((GkSet P k).ncard : ℝ) ≤ C * (P.card : ℝ) ^ 3 / (k : ℝ) ^ 2

/-- Lemma 2.6 (gkincid): g lies in G_k(P) iff it lies in at least k of the
    curves S_{pq}, counted by pairs (p, q) ∈ P × P with g p = q. -/
def claim_7 : Prop :=
  ∀ (P : Finset ℂ) (g : Mot) (k : ℕ),
    g ∈ GkSet P k ↔
      k ≤ ((P.product P).filter (fun pq => g.1 pq.1 = pq.2)).card

/-- Lemma 2.12 (transbound): at most N^3 quadruples lie over translations, and
    |G_k^{trans}(P)| ≲ N^3 k^{-2}. -/
noncomputable def transQuadCount (P : Finset ℂ) : ℕ := by
  classical
  exact ((qsetC P).filter
    (fun q : (ℂ × ℂ) × (ℂ × ℂ) => ∃ b : ℂ, ∀ z, (motionOf q.1.1 q.1.2 q.2.1 q.2.2).1 z = z + b)).card

def claim_8 : Prop :=
  (∀ P : Finset ℂ, transQuadCount P ≤ P.card ^ 3)
  ∧ (∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℂ) (k : ℕ), 2 ≤ k → k ≤ P.card →
    (((GkSet P k).inter {g : Mot | ∃ b : ℂ, ∀ z, g.1 z = z + b}).ncard : ℝ)
      ≤ C * (P.card : ℝ) ^ 3 / (k : ℝ) ^ 2)

/-- A line in R^n: an affine subspace with 1-dimensional direction. -/
def IsLineN (n : ℕ) (L : AffineSubspace ℝ (Fin n → ℝ)) : Prop :=
  Module.finrank ℝ L.direction = 1

/-- Points lying on at least k lines of the finite line set L. -/
noncomputable def richPoints (n : ℕ) (L : Finset (AffineSubspace ℝ (Fin n → ℝ)))
    (k : ℕ) : Set (Fin n → ℝ) := by
  classical
  exact {x | k ≤ (L.filter (fun l => x ∈ l)).card}

/-- Number of lines of L through x. -/
noncomputable def linesThroughCount (n : ℕ) (L : Finset (AffineSubspace ℝ (Fin n → ℝ)))
    (x : Fin n → ℝ) : ℕ := by
  classical
  exact (L.filter (fun l => x ∈ l)).card

/-- Number of lines of L contained in H. -/
noncomputable def linesInPlaneCount (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ)))
    (H : AffineSubspace ℝ (Fin 3 → ℝ)) : ℕ := by
  classical
  exact (L.filter (fun l => l ≤ H)).card

/-- A plane in R^3: an affine subspace with 2-dimensional direction. -/
def IsPlane3 (H : AffineSubspace ℝ (Fin 3 → ℝ)) : Prop :=
  Module.finrank ℝ H.direction = 2

/-- Joints of L: points on n lines of L whose directions span R^n. -/
def jointsSet (n : ℕ) (L : Finset (AffineSubspace ℝ (Fin n → ℝ))) : Set (Fin n → ℝ) :=
  {x | ∃ T ⊆ L, T.card = n ∧ (∀ l ∈ T, x ∈ l)
    ∧ Module.finrank ℝ (Finset.sup (α := Submodule ℝ (Fin n → ℝ)) T (fun l => l.direction)) = n}

/-- Theorem (Szemerédi–Trotter): points on at least k lines number
    at most C (L^2 k^{-3} + L k^{-1}). -/
def claim_9 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (L : Finset (AffineSubspace ℝ (Fin 2 → ℝ))) (k : ℕ),
    (∀ l ∈ L, IsLineN 2 l) → 1 ≤ k →
    ((richPoints 2 L k).ncard : ℝ)
      ≤ C * ((L.card : ℝ) ^ 2 / (k : ℝ) ^ 3 + (L.card : ℝ) / (k : ℝ))

/-- Theorem 1.4 (joints in n dimensions, Kaplan–Sharir–Shustin / Quilodrán):
    the number of joints is at most C_n L^{(n+1)/n}. -/
def claim_10 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∃ C : ℝ, 0 < C ∧ ∀ L : Finset (AffineSubspace ℝ (Fin n → ℝ)),
      (∀ l ∈ L, IsLineN n l) →
      ((jointsSet n L).ncard : ℝ) ≤ C * (L.card : ℝ) ^ (((n : ℝ) + 1) / (n : ℝ))

/-- Theorem 2.11: for N^2 lines in R^3 with at most N in any plane, k-fold
    points (3 ≤ k ≤ N) number at most C N^3 k^{-2}. -/
def claim_11 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))),
    L.card = N ^ 2 →
    (∀ l ∈ L, IsLineN 3 l) →
    (∀ H : AffineSubspace ℝ (Fin 3 → ℝ), IsPlane3 H → linesInPlaneCount L H ≤ N) →
    ∀ k : ℕ, 3 ≤ k → k ≤ N →
      ((richPoints 3 L k).ncard : ℝ) ≤ C * (N : ℝ) ^ 3 / (k : ℝ) ^ 2

/-- Theorem 4.5 (incidence): |S| ≤ C [L^{3/2} k^{-2} + L B k^{-3} + L k^{-1}]
    for L lines in R^3 with at most B per plane and S the k-fold points. -/
def claim_12 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) (B k : ℕ),
    (∀ l ∈ L, IsLineN 3 l) → 3 ≤ k →
    (∀ H : AffineSubspace ℝ (Fin 3 → ℝ), IsPlane3 H → linesInPlaneCount L H ≤ B) →
    ((richPoints 3 L k).ncard : ℝ)
      ≤ C * ((L.card : ℝ) ^ ((3 : ℝ) / 2) / (k : ℝ) ^ 2
        + (L.card : ℝ) * (B : ℝ) / (k : ℝ) ^ 3 + (L.card : ℝ) / (k : ℝ))

/-- Theorem 4.6 (higher-dimensional Szemerédi–Trotter). -/
def claim_13 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (L : Finset (AffineSubspace ℝ (Fin n → ℝ))) (k : ℕ),
    (∀ l ∈ L, IsLineN n l) → 1 ≤ k →
    ((richPoints n L k).ncard : ℝ)
      ≤ C * ((L.card : ℝ) ^ 2 / (k : ℝ) ^ 3 + (L.card : ℝ) / (k : ℝ))

noncomputable def pointsOnLineCount (S : Finset (Fin 3 → ℝ))
    (l : AffineSubspace ℝ (Fin 3 → ℝ)) : ℕ := by
  classical
  exact (S.filter (fun x => x ∈ l)).card

/-- Proposition 4.7 (uniform case of Theorem 4.5). -/
def claim_14 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) (B k : ℕ),
    (∀ l ∈ L, IsLineN 3 l) → 3 ≤ k →
    (∀ H : AffineSubspace ℝ (Fin 3 → ℝ), IsPlane3 H → linesInPlaneCount L H ≤ B) →
    ∀ S : Finset (Fin 3 → ℝ),
      (∀ x ∈ S, k ≤ linesThroughCount 3 L x ∧ linesThroughCount 3 L x ≤ 2 * k) →
      (L.filter (fun l => (100 : ℝ) * ((pointsOnLineCount S l : ℕ) : ℝ)
        ≥ (S.card : ℝ) * (k : ℝ) / (L.card : ℝ))).card * 100 ≥ L.card →
      (S.card : ℝ) ≤ C * ((L.card : ℝ) ^ ((3 : ℝ) / 2) / (k : ℝ) ^ 2
        + (L.card : ℝ) * (B : ℝ) / (k : ℝ) ^ 3 + (L.card : ℝ) / (k : ℝ))

/-- Lemma 3.1 (Bezout for lines): more than mn+1 distinct lines in the common
    zero set of polynomials of degrees m, n force a common factor. -/
def claim_15 : Prop :=
  ∀ (p q : MvPolynomial (Fin 3) ℝ),
    p ≠ 0 → q ≠ 0 →
    ∀ L : Finset (AffineSubspace ℝ (Fin 3 → ℝ)),
      (∀ l ∈ L, IsLineN 3 l ∧ ∀ x ∈ l,
        MvPolynomial.eval x p = 0 ∧ MvPolynomial.eval x q = 0) →
      p.totalDegree * q.totalDegree < L.card →
      ∃ d : MvPolynomial (Fin 3) ℝ, d ≠ 0 ∧ d ∣ p ∧ d ∣ q ∧ ¬ IsUnit d

/-- Theorem 4.1 (polynomial cell decomposition): a degree ≲ 2^{J/n} surface
    whose complement has 2^J cells each containing ≤ 2^{-J} S points. -/
def claim_16 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (S : Finset (Fin n → ℝ)) (J : ℕ), 1 ≤ n → 1 ≤ J →
    ∃ (p : MvPolynomial (Fin n) ℝ), p ≠ 0
      ∧ (p.totalDegree : ℝ) ≤ C * (2 : ℝ) ^ ((J : ℝ) / (n : ℝ))
      ∧ ∃ O : Fin (2 ^ J) → Set (Fin n → ℝ),
        (∀ i, IsOpen (O i))
        ∧ (∀ x : Fin n → ℝ, MvPolynomial.eval x p ≠ 0 ↔ ∃! i, x ∈ O i)
        ∧ (∀ i, (((S : Set (Fin n → ℝ)) ∩ O i).ncard : ℝ)
          ≤ (S.card : ℝ) / (2 : ℝ) ^ J)

/-- Theorem 4.2 (ham sandwich): some hyperplane bisects n finite-volume
    open sets. -/
def claim_17 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (U : Fin n → Set (Fin n → ℝ)),
    (∀ i, IsOpen (U i)) → (∀ i, MeasureTheory.volume (U i) < ⊤) →
    ∃ (a : Fin n → ℝ) (b : ℝ), a ≠ 0 ∧
      ∀ i, MeasureTheory.volume (U i ∩ {x | ∑ j, a j * x j < b})
        = MeasureTheory.volume (U i ∩ {x | ∑ j, a j * x j > b})

/-- Theorem 4.3 (Stone–Tukey polynomial ham sandwich). -/
def claim_18 : Prop :=
  ∀ (n d M : ℕ), 1 ≤ d → M = Nat.choose (n + d) n - 1 →
    ∀ U : Fin M → Set (Fin n → ℝ),
      (∀ i, IsOpen (U i)) → (∀ i, MeasureTheory.volume (U i) < ⊤) →
      ∃ p : MvPolynomial (Fin n) ℝ, p ≠ 0 ∧ p.totalDegree ≤ d ∧
        ∀ i, MeasureTheory.volume (U i ∩ {x | MvPolynomial.eval x p < 0})
          = MeasureTheory.volume (U i ∩ {x | MvPolynomial.eval x p > 0})

/-- Corollary 4.4 (finite-set ham sandwich): a hypersurface of degree ≤ d
    bisects M = C(n+d,n)-1 finite sets. -/
def claim_19 : Prop :=
  ∀ (n d M : ℕ), 1 ≤ d → M = Nat.choose (n + d) n - 1 →
    ∀ S : Fin M → Finset (Fin n → ℝ),
      ∃ p : MvPolynomial (Fin n) ℝ, p ≠ 0 ∧ p.totalDegree ≤ d ∧
        ∀ i, ((S i).filter (fun x => 0 < MvPolynomial.eval x p)).card ≤ (S i).card / 2
          ∧ ((S i).filter (fun x => MvPolynomial.eval x p < 0)).card ≤ (S i).card / 2

end Audit.A3957
