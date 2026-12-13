import Mathlib.Combinatorics.Matroid.Closure
import Mathlib.Combinatorics.Matroid.Constructions
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.Matroid.Loop
import Mathlib.Combinatorics.Matroid.Map
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Combinatorics.Matroid.Rank.Finite
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.GroupTheory.Index
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Audit.A2862

open Classical

-- ============================================================================
-- Part 1: Matroids, Characteristic Polynomial, Reduced Characteristic Poly
-- ============================================================================

/-- Finite rank of a Finset in a matroid on Fin (n + 1). -/
noncomputable def rk {n : ℕ} (M : Matroid (Fin (n + 1))) (F : Finset (Fin (n + 1))) : ℕ :=
  (M.eRk (F : Set (Fin (n + 1)))).toNat

/-- A simple matroid of rank r + 1 on E = {0, ..., n}. -/
def IsSimpleRank {n : ℕ} (M : Matroid (Fin (n + 1))) (r : ℕ) : Prop :=
  M.E = Set.univ ∧
  M.eRank = r + 1 ∧
  (∀ x : Fin (n + 1), M.eRk ({x} : Set (Fin (n + 1))) = 1) ∧
  (∀ x y : Fin (n + 1), x ≠ y → M.eRk ({x, y} : Set (Fin (n + 1))) = 2)

lemma IsSimpleRank.le_n {n r : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r) :
    r ≤ n := by
  have h1 : M.eRank ≤ M.E.encard := M.eRank_le_encard_ground
  rw [hM.1, hM.2.1, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h1
  have h2 : (r + 1 : ℕ∞) ≤ (n + 1 : ℕ∞) := by simpa using h1
  have h3 : r + 1 ≤ n + 1 := Nat.cast_le.mp h2
  omega

/-- The lattice of flats of M as a Finset. -/
noncomputable def flats {n : ℕ} (M : Matroid (Fin (n + 1))) : Finset (Finset (Fin (n + 1))) :=
  Finset.univ.filter (fun F => M.IsFlat (F : Set (Fin (n + 1))))

/-- The Mobius function mu(0_hat, F) on the lattice of flats of a simple matroid. -/
noncomputable def mobius {n : ℕ} (M : Matroid (Fin (n + 1))) (F : Finset (Fin (n + 1))) : ℤ :=
  if F = ∅ then 1
  else - ∑ G ∈ ((flats M).filter (fun G => G ⊂ F)).attach, mobius M G.1
termination_by F.card
decreasing_by
  exact Finset.card_lt_card (Finset.mem_filter.mp G.2).2

lemma mobius_eq_neg_sum {n : ℕ} (M : Matroid (Fin (n + 1))) {F : Finset (Fin (n + 1))} (hF : F ≠ ∅) :
    mobius M F = - ∑ G ∈ (flats M).filter (fun G => G ⊂ F), mobius M G := by
  conv_lhs => unfold mobius
  rw [if_neg hF, Finset.sum_attach (f := mobius M)]

/-- The characteristic polynomial chi_M(q) of a rank (r + 1) matroid. -/
noncomputable def charPoly {n : ℕ} (M : Matroid (Fin (n + 1))) (r : ℕ) : Polynomial ℤ :=
  ∑ F ∈ flats M, Polynomial.C (mobius M F) * Polynomial.X ^ (r + 1 - rk M F)

/-- The reduced characteristic polynomial chi_bar_M(q) = chi_M(q) / (q - 1). -/
noncomputable def reducedCharPoly {n : ℕ} (M : Matroid (Fin (n + 1))) (r : ℕ) : Polynomial ℤ :=
  (charPoly M r) /ₘ (Polynomial.X - 1)

/-- The unsigned coefficient mu^k of (-1)^k mu^k q^(r - k) in reducedCharPoly. -/
noncomputable def muUpper {n : ℕ} (M : Matroid (Fin (n + 1))) (r k : ℕ) : ℤ :=
  (-1 : ℤ) ^ k * (reducedCharPoly M r).coeff (r - k)

/-- Initial, descending k-step flag of flats (Definition 2.3). -/
def IsInitDescFlag {n k : ℕ} (M : Matroid (Fin (n + 1)))
    (F : Fin k → Finset (Fin (n + 1))) : Prop :=
  (∀ i : Fin k, M.IsFlat (F i : Set (Fin (n + 1)))) ∧
  (∀ i : Fin k, (F i).Nonempty) ∧
  (∀ i j : Fin k, i < j → F i ⊂ F j) ∧
  (∀ i : Fin k, rk M (F i) = i.1 + 1) ∧
  (∀ (i : Fin k) (h : (F i).Nonempty), 0 < (F i).min' h) ∧
  (∀ (i j : Fin k) (hi : (F i).Nonempty) (hj : (F j).Nonempty),
    i < j → (F j).min' hj < (F i).min' hi)

/-- Truncation Trunc_k(M) of rank k + 1 (Definition 2.5). -/
noncomputable def truncMatroid {n : ℕ} (M : Matroid (Fin (n + 1))) (k : ℕ) :
    Matroid (Fin (n + 1)) :=
  (IndepMatroid.ofFinite (E := M.E) (Set.toFinite M.E)
    (fun I => M.Indep I ∧ I.ncard ≤ k + 1)
    ⟨M.empty_indep, by simp⟩
    (fun I J hJ hIJ => ⟨hJ.1.subset hIJ, (Set.ncard_le_ncard hIJ (Set.toFinite J)).trans hJ.2⟩)
    (fun I J hI hJ hlt => by
      have hfinI : I.Finite := Set.toFinite I
      have hfinJ : J.Finite := Set.toFinite J
      have henc : I.encard < J.encard := by
        rw [← hfinI.cast_ncard_eq, ← hfinJ.cast_ncard_eq]
        exact Nat.cast_lt.mpr hlt
      obtain ⟨e, ⟨heJ, heI⟩, hins⟩ := hI.1.exists_insert_of_encard_lt hJ.1 henc
      refine ⟨e, heJ, heI, hins, ?_⟩
      rw [Set.ncard_insert_of_notMem heI hfinI]
      omega)
    (fun I hI => hI.1.subset_ground)).matroid

/-- The uniform matroid U_n on {0, ..., n} of rank n + 1. -/
def unifMatroid (n : ℕ) : Matroid (Fin (n + 1)) :=
  Matroid.freeOn Set.univ

/-- Coordinate flat F_I = {w : Fin (n + 1) -> K | forall i in I, w i = 0}. -/
def coordFlat (K : Type) [Field K] {n : ℕ} (I : Finset (Fin (n + 1))) :
    Submodule K (Fin (n + 1) → K) where
  carrier := {w | ∀ i ∈ I, w i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' _ _ ha i hi := by simp [ha i hi]

/-- Realizability of a rank (r + 1) matroid over a given field K (Section 2). -/
def IsRealizableOver (K : Type) [Field K] {n : ℕ} (M : Matroid (Fin (n + 1))) (r : ℕ) : Prop :=
  ∃ W : Submodule K (Fin (n + 1) → K),
    Module.finrank K W = r + 1 ∧
    ∀ I : Finset (Fin (n + 1)),
      rk M I = Module.finrank K W - Module.finrank K (W ⊓ coordFlat K I : Submodule K (Fin (n + 1) → K))

/-- Realizability of a rank (r + 1) matroid over some field K (Section 2). -/
def IsRealizable {n : ℕ} (M : Matroid (Fin (n + 1))) (r : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K), IsRealizableOver K M r

-- ============================================================================
-- Part 2: Lattice N, Bergman Fan, Minkowski Weights, Cup Product
-- ============================================================================

/-- Lattice vector e_I in N = Z^E / <e_0 + ... + e_n> ~= Z^n, with e_0 = (-1,...,-1). -/
def eVecInt {n : ℕ} (I : Finset (Fin (n + 1))) : Fin n → ℤ :=
  fun j => (if j.succ ∈ I then 1 else 0) - (if (0 : Fin (n + 1)) ∈ I then 1 else 0)

/-- Real vector e_I in N_R ~= R^n. -/
def eVec {n : ℕ} (I : Finset (Fin (n + 1))) : Fin n → ℝ :=
  fun j => (eVecInt I j : ℝ)

/-- A d-dimensional cone of Delta_{U_n}, represented by its d-step chain of proper nonempty subsets. -/
def IsConeChain (n d : ℕ) (σ : Finset (Finset (Fin (n + 1)))) : Prop :=
  σ.card = d ∧
  (∀ F ∈ σ, F.Nonempty ∧ F ≠ Finset.univ) ∧
  (∀ F ∈ σ, ∀ G ∈ σ, F ⊆ G ∨ G ⊆ F)

/-- The geometric cone sigma_F = non-negative span of {e_F | F in sigma} in R^n. -/
def coneSet {n : ℕ} (σ : Finset (Finset (Fin (n + 1)))) : Set (Fin n → ℝ) :=
  {x | ∃ c : Finset (Fin (n + 1)) → ℝ, (∀ F ∈ σ, 0 ≤ c F) ∧ x = ∑ F ∈ σ, c F • eVec F}

/-- Sublattice N_S of N = Z^n generated by S cap N. -/
def sublatticeOfCone {n : ℕ} (S : Set (Fin n → ℝ)) : AddSubgroup (Fin n → ℤ) :=
  AddSubgroup.closure {z : Fin n → ℤ | (fun j => (z j : ℝ)) ∈ S}

/-- Sublattice N_sigma = sublattice generated by sigma cap N. -/
def coneLattice {n : ℕ} (σ : Finset (Finset (Fin (n + 1)))) : AddSubgroup (Fin n → ℤ) :=
  sublatticeOfCone (coneSet σ)

/-- Predicate for a top-dimensional cone of Delta_M (dimension d). -/
def IsTopCone {n : ℕ} (M : Matroid (Fin (n + 1))) (d : ℕ)
    (σ : Finset (Finset (Fin (n + 1)))) : Prop :=
  IsConeChain n d σ ∧ ∀ F ∈ σ, M.IsFlat (F : Set (Fin (n + 1)))

/-- Bergman fan Minkowski weight Delta_M on d-dimensional cones of Delta_{U_n}. -/
noncomputable def bergmanWeight {n : ℕ} (M : Matroid (Fin (n + 1))) (d : ℕ) :
    Finset (Finset (Fin (n + 1))) → ℤ :=
  fun σ => if IsTopCone M d σ then 1 else 0

/-- Cremona involution on chains: sigma -> {E \ F | F in sigma}, representing -sigma. -/
def cremChain {n : ℕ} (σ : Finset (Finset (Fin (n + 1)))) :
    Finset (Finset (Fin (n + 1))) :=
  σ.image (fun F => Finset.univ \ F)

/-- Cremona pullback Crem^*(c) on Minkowski weights. -/
def cremWeight {n : ℕ} (c : Finset (Finset (Fin (n + 1))) → ℤ) :
    Finset (Finset (Fin (n + 1))) → ℤ :=
  fun σ => c (cremChain σ)

/-- Piecewise linear function alpha(x) = min{0, x_1, ..., x_n} on R^n. -/
def alphaPL {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' ⟨none, Finset.mem_univ none⟩
    (fun i : Option (Fin n) => match i with | none => 0 | some j => x j)

/-- Cremona pullback of a piecewise linear function: (Crem^* f)(x) = f(-x). -/
def cremPL {n : ℕ} (f : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => f (-x)

/-- Linear function f_tau on N_tau agreeing with f on coneSet tau (Allermann-Rau). -/
noncomputable def linExtOnCone {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (τ : Finset (Finset (Fin (n + 1)))) (v : Fin n → ℝ) : ℝ :=
  if h : ∃ L : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ x ∈ coneSet τ, L x = f x then
    (Classical.choose h) v
  else 0

/-- Allermann-Rau cup product (f cup c) mapping (d + 1)-dim weights to d-dim weights. -/
noncomputable def cupPL {n : ℕ} (d : ℕ) (f : (Fin n → ℝ) → ℝ)
    (c : Finset (Finset (Fin (n + 1))) → ℝ) :
    Finset (Finset (Fin (n + 1))) → ℝ :=
  fun τ =>
    if IsConeChain n d τ then
      - ∑ σ ∈ Finset.univ.filter (fun σ => IsConeChain n (d + 1) σ ∧ τ ⊂ σ),
          c σ * linExtOnCone f σ (∑ F ∈ σ \ τ, eVec F)
      + linExtOnCone f τ
          (∑ σ ∈ Finset.univ.filter (fun σ => IsConeChain n (d + 1) σ ∧ τ ⊂ σ),
            c σ • (∑ F ∈ σ \ τ, eVec F))
    else 0

/-- Iterated Allermann-Rau cup product f^m cup c starting at dimension d. -/
noncomputable def iterCupPL {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    (d m : ℕ) → (Finset (Finset (Fin (n + 1))) → ℝ) → (Finset (Finset (Fin (n + 1))) → ℝ)
  | _, 0, c => c
  | d, m + 1, c => cupPL (d - (m + 1)) f (iterCupPL f d m c)

/-- Fulton-Sturmfels genericity of displacement vector v for Delta_{U_n}. -/
def IsGenericFan (n : ℕ) (v : Fin n → ℝ) : Prop :=
  ∀ (d₁ d₂ : ℕ) (σ₁ σ₂ : Finset (Finset (Fin (n + 1)))),
    IsConeChain n d₁ σ₁ → IsConeChain n d₂ σ₂ →
    Submodule.span ℝ (coneSet σ₁) ⊔ Submodule.span ℝ (coneSet σ₂) ≠ ⊤ →
    v ∉ Submodule.span ℝ (coneSet σ₁) ⊔ Submodule.span ℝ (coneSet σ₂)

/-- Fulton-Sturmfels fan displacement rule for deg(c1 cup c2) = (c1 cup c2)(0). -/
noncomputable def fanDisplacementDeg (n d₁ d₂ : ℕ)
    (c₁ c₂ : Finset (Finset (Fin (n + 1))) → ℤ) (v : Fin n → ℝ) : ℤ :=
  ∑ σ₁ ∈ Finset.univ.filter (IsConeChain n d₁),
    ∑ σ₂ ∈ Finset.univ.filter (IsConeChain n d₂),
      (if (coneSet σ₁ ∩ ((fun x => x + v) '' coneSet σ₂)).Nonempty then
        ((coneLattice σ₁ ⊔ coneLattice σ₂).index : ℤ)
      else 0) * c₁ σ₁ * c₂ σ₂

/-- Underlying set |Delta_{Trunc_{n-k}(U_n)}| as union of its top-dimensional cones. -/
def truncUnifSupport (n k : ℕ) : Set (Fin n → ℝ) :=
  ⋃ (σ : Finset (Finset (Fin (n + 1))))
    (_ : IsTopCone (truncMatroid (unifMatroid n) (n - k)) (n - k) σ), coneSet σ

/-- Previous flat F_{j-1} in a flag (with F_0 = empty). -/
def prevFlat {n k : ℕ} (F : Fin k → Finset (Fin (n + 1))) (j : Fin k) :
    Finset (Fin (n + 1)) :=
  if h : 0 < j.1 then F ⟨j.1 - 1, by omega⟩ else ∅

lemma diffBlock_nonempty {n k : ℕ} {M : Matroid (Fin (n + 1))}
    {F : Fin k → Finset (Fin (n + 1))} (hF : IsInitDescFlag M F) (j : Fin k) :
    (F j \ prevFlat F j).Nonempty := by
  by_cases hj : 0 < j.1
  · simp only [prevFlat, hj, ↓reduceDIte]
    have hlt : (⟨j.1 - 1, by omega⟩ : Fin k) < j := by
      simp [Fin.lt_def]; omega
    exact Finset.sdiff_nonempty.mpr (fun h => (hF.2.2.1 _ _ hlt).ne (Finset.Subset.antisymm (hF.2.2.1 _ _ hlt).subset h))
  · simp only [prevFlat, hj, ↓reduceDIte, Finset.sdiff_empty]
    exact hF.2.1 j

lemma diffMin_pos {n k : ℕ} {M : Matroid (Fin (n + 1))}
    {F : Fin k → Finset (Fin (n + 1))} (hF : IsInitDescFlag M F) (j : Fin k) :
    0 < (F j \ prevFlat F j).min' (diffBlock_nonempty hF j) := by
  have hmem : (F j \ prevFlat F j).min' (diffBlock_nonempty hF j) ∈ F j :=
    (Finset.mem_sdiff.mp (Finset.min'_mem _ _)).1
  exact lt_of_lt_of_le (hF.2.2.2.2.1 j (hF.2.1 j)) (Finset.min'_le _ _ hmem)

/-- Index l_j = min(F_j \ F_{j-1}) in {1, ..., n} represented as Fin n (0-based l_j - 1). -/
def diffMinFin {n k : ℕ} {M : Matroid (Fin (n + 1))}
    (F : Fin k → Finset (Fin (n + 1))) (hF : IsInitDescFlag M F) (j : Fin k) : Fin n :=
  ⟨((F j \ prevFlat F j).min' (diffBlock_nonempty hF j)).1 - 1, by
    have hpos := diffMin_pos hF j
    have hlt := ((F j \ prevFlat F j).min' (diffBlock_nonempty hF j)).2
    have h0 : 0 < ((F j \ prevFlat F j).min' (diffBlock_nonempty hF j)).1 := hpos
    omega⟩

-- ============================================================================
-- Part 3: Formal Statements of All 7 Claims
-- ============================================================================

/-- Proposition 2.4: mu^k = |S_k|. -/
def claim_1 : Prop :=
  ∀ (n r k : ℕ) (M : Matroid (Fin (n + 1))),
    IsSimpleRank M r → k ≤ r →
    muUpper M r k = ((Finset.univ.filter (IsInitDescFlag (k := k) M)).card : ℤ)

/-- Lemma 5.1: alpha cup Delta_M = Delta_{Trunc_{r-1}(M)} in A^*(X(Delta_{U_n})). -/
def claim_2 : Prop :=
  ∀ (n r : ℕ) (M : Matroid (Fin (n + 1))),
    IsSimpleRank M r → 1 ≤ r →
    cupPL (r - 1) alphaPL (fun σ => (bergmanWeight M r σ : ℝ)) =
      (fun τ => (bergmanWeight (truncMatroid M (r - 1)) (r - 1) τ : ℝ))

/-- Proposition 5.2: mu^k = deg(Delta_{Trunc_{n-k}(U_n)} cup Crem^*(Delta_{Trunc_k(M)})). -/
def claim_3 : Prop :=
  ∀ (n r k : ℕ) (M : Matroid (Fin (n + 1))),
    IsSimpleRank M r → k ≤ r →
    ∀ (v : Fin n → ℝ), IsGenericFan n v →
      muUpper M r k =
        fanDisplacementDeg n (n - k) k
          (bergmanWeight (truncMatroid (unifMatroid n) (n - k)) (n - k))
          (cremWeight (bergmanWeight (truncMatroid M k) k)) v

/-- Lemma 5.3 (inside proof of Proposition 5.2): equivalence of (1),(2),(3) and lattice sum = N. -/
def claim_4 : Prop :=
  ∀ (n r k : ℕ) (M : Matroid (Fin (n + 1))),
    IsSimpleRank M r → k ≤ r →
    ∀ (v : Fin n → ℝ), IsGenericFan n v → StrictMono v → (∀ i : Fin n, 0 < v i) →
    ∀ (F : Fin k → Finset (Fin (n + 1))),
      (∀ i : Fin k, (truncMatroid M k).IsFlat (F i : Set (Fin (n + 1)))) →
      (∀ i : Fin k, (F i).Nonempty) →
      (∀ i j : Fin k, i < j → F i ⊂ F j) →
      (∀ i : Fin k, rk (truncMatroid M k) (F i) = i.1 + 1) →
      let σF : Finset (Finset (Fin (n + 1))) := Finset.univ.image F
      let negConeF : Set (Fin n → ℝ) := (fun x => -x) '' coneSet σF
      let inter : Set (Fin n → ℝ) := truncUnifSupport n k ∩ ((fun x => x + v) '' negConeF)
      let cond1 : Prop := ∃! y : Fin n → ℝ, y ∈ inter
      let cond2 : Prop := inter.Nonempty
      let cond3 : Prop :=
        (∀ (i : Fin k) (h : (F i).Nonempty), 0 < (F i).min' h) ∧
        (∀ (i j : Fin k) (hi : (F i).Nonempty) (hj : (F j).Nonempty),
          i < j → (F j).min' hj < (F i).min' hi)
      (cond1 ↔ cond2) ∧ (cond2 ↔ cond3) ∧
      (cond2 →
        (∃! σI : Finset (Finset (Fin (n + 1))),
          IsTopCone (truncMatroid (unifMatroid n) (n - k)) (n - k) σI ∧
          (coneSet σI ∩ ((fun x => x + v) '' negConeF)).Nonempty) ∧
        (∀ σI : Finset (Finset (Fin (n + 1))),
          IsTopCone (truncMatroid (unifMatroid n) (n - k)) (n - k) σI →
          (coneSet σI ∩ ((fun x => x + v) '' negConeF)).Nonempty →
          sublatticeOfCone (coneSet σI) ⊔ sublatticeOfCone negConeF = ⊤))

/-- Lemma 5.3 (proof, converse display, lines 436-439) as printed with (v_{l_{k-1}} - v_k). -/
def claim_5 : Prop :=
  ∀ (n r k : ℕ) (M : Matroid (Fin (n + 1))) (hM : IsSimpleRank M r)
    (hk2 : 2 ≤ k) (hkr : k ≤ r)
    (v : Fin n → ℝ), IsGenericFan n v → StrictMono v → (∀ i : Fin n, 0 < v i) →
    ∀ (F : Fin k → Finset (Fin (n + 1))) (hF : IsInitDescFlag M F),
      let x : Fin n → ℝ :=
        fun i => ∑ j : Fin k, if i.succ ∈ F j \ prevFlat F j then v (diffMinFin F hF j) else 0
      x =
        (∑ j : Fin (k - 2),
          (v (diffMinFin F hF ⟨j.1, by omega⟩) - v (diffMinFin F hF ⟨j.1 + 1, by omega⟩)) •
            eVec (F ⟨j.1, by omega⟩)) +
        (v (diffMinFin F hF ⟨k - 2, by omega⟩) - v ⟨k - 1, by have := hM.le_n; omega⟩) •
          eVec (F ⟨k - 2, by omega⟩) +
        (v (diffMinFin F hF ⟨k - 1, by omega⟩)) • eVec (F ⟨k - 1, by omega⟩)

/-- Lemma 6.1: mu^k = deg(alpha^(r-k) cup (Crem^* alpha)^k cup Delta_M). -/
def claim_6 : Prop :=
  ∀ (n r k : ℕ) (M : Matroid (Fin (n + 1))),
    IsSimpleRank M r → k ≤ r →
    (muUpper M r k : ℝ) =
      (iterCupPL alphaPL (r - k) (r - k)
        (iterCupPL (cremPL alphaPL) r k (fun σ => (bergmanWeight M r σ : ℝ)))) ∅

/-- Theorem 6.2: If M is realizable, then mu^0, ..., mu^r form a log-concave sequence. -/
def claim_7 : Prop :=
  ∀ (n r : ℕ) (M : Matroid (Fin (n + 1))),
    IsSimpleRank M r → IsRealizable M r →
    ∀ i : ℕ, 1 ≤ i → i + 1 ≤ r →
      muUpper M r (i - 1) * muUpper M r (i + 1) ≤ (muUpper M r i) ^ 2

-- ============================================================================
-- Part 4: Matroid Helpers, Weisner's Theorem, and Proof of claim_1
-- ============================================================================

lemma coe_rk_eq_eRk {n : ℕ} (M : Matroid (Fin (n + 1))) (F : Finset (Fin (n + 1))) :
    (rk M F : ℕ∞) = M.eRk (F : Set (Fin (n + 1))) := by
  unfold rk
  have hlt : M.eRk (F : Set (Fin (n + 1))) < ⊤ :=
    lt_of_le_of_lt (M.eRk_le_encard _) (by simp)
  exact ENat.coe_toNat (ne_top_of_lt hlt)

lemma rk_mono {n : ℕ} (M : Matroid (Fin (n + 1))) {A B : Finset (Fin (n + 1))} (hAB : A ⊆ B) :
    rk M A ≤ rk M B := by
  have h : (rk M A : ℕ∞) ≤ (rk M B : ℕ∞) := by
    rw [coe_rk_eq_eRk, coe_rk_eq_eRk]
    exact M.eRk_mono (Finset.coe_subset.mpr hAB)
  exact Nat.cast_le.mp h

lemma rk_empty {n : ℕ} (M : Matroid (Fin (n + 1))) : rk M ∅ = 0 := by
  unfold rk; simp

lemma rk_le_rank {n r : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r)
    (F : Finset (Fin (n + 1))) : rk M F ≤ r + 1 := by
  have h : (rk M F : ℕ∞) ≤ (r + 1 : ℕ∞) := by
    rw [coe_rk_eq_eRk, ← hM.2.1]
    exact M.eRk_le_eRank _
  exact Nat.cast_le.mp h

lemma rk_univ {n r : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r) :
    rk M Finset.univ = r + 1 := by
  have h : (rk M Finset.univ : ℕ∞) = (r + 1 : ℕ∞) := by
    rw [coe_rk_eq_eRk, Finset.coe_univ, M.eRk_univ_eq, hM.2.1]
  exact Nat.cast_injective h

lemma isFlat_empty {n r : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r) :
    M.IsFlat ((∅ : Finset (Fin (n + 1))) : Set (Fin (n + 1))) := by
  rw [Finset.coe_empty, Matroid.isFlat_iff_closure_eq]
  apply Set.Subset.antisymm
  · intro x hx
    have h0 : M.eRk ({x} : Set (Fin (n + 1))) ≤ M.eRk (M.closure ∅) :=
      M.eRk_mono (Set.singleton_subset_iff.mpr hx)
    rw [M.eRk_closure_eq, M.eRk_empty, hM.2.2.1 x] at h0
    norm_num at h0
  · exact Set.empty_subset _

lemma isFlat_univ {n r : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r) :
    M.IsFlat ((Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1))) := by
  rw [Finset.coe_univ, ← hM.1]
  exact M.ground_isFlat

lemma isFlat_singleton {n r : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r)
    (x : Fin (n + 1)) : M.IsFlat (({x} : Finset (Fin (n + 1))) : Set (Fin (n + 1))) := by
  rw [Finset.coe_singleton, Matroid.isFlat_iff_closure_eq]
  apply Set.Subset.antisymm
  · intro y hy
    by_contra hyx
    have hsub : ({x, y} : Set (Fin (n + 1))) ⊆ M.closure {x} := by
      intro z hz
      rcases hz with hzx | hzy
      · rw [hzx]; exact M.mem_closure_self x (by rw [hM.1]; trivial)
      · rw [hzy]; exact hy
    have hle := M.eRk_mono hsub
    rw [M.eRk_closure_eq, hM.2.2.1 x, hM.2.2.2 x y (Ne.symm hyx)] at hle
    norm_num at hle
  · exact M.subset_closure {x} (by rw [hM.1]; exact Set.subset_univ _)

lemma flat_eq_of_subset_of_rk_eq {n : ℕ} {M : Matroid (Fin (n + 1))}
    {F G : Finset (Fin (n + 1))} (hF : M.IsFlat (F : Set (Fin (n + 1))))
    (hG : M.IsFlat (G : Set (Fin (n + 1)))) (hFG : F ⊆ G) (hrk : rk M F = rk M G) :
    F = G := by
  have hfin : M.IsRkFinite (F : Set (Fin (n + 1))) := by
    rw [← M.eRk_lt_top_iff]
    exact lt_of_le_of_lt (M.eRk_le_encard _) (by simp)
  have hge : M.eRk (G : Set (Fin (n + 1))) ≤ M.eRk (F : Set (Fin (n + 1))) := by
    rw [← coe_rk_eq_eRk, ← coe_rk_eq_eRk, hrk]
  have hcl := hfin.closure_eq_closure_of_subset_of_eRk_ge_eRk (Finset.coe_subset.mpr hFG) hge
  rw [hF.closure, hG.closure] at hcl
  exact Finset.coe_injective hcl

lemma rk_lt_of_flat_ssubset {n : ℕ} {M : Matroid (Fin (n + 1))}
    {F G : Finset (Fin (n + 1))} (hF : M.IsFlat (F : Set (Fin (n + 1))))
    (hG : M.IsFlat (G : Set (Fin (n + 1)))) (hFG : F ⊂ G) :
    rk M F < rk M G := by
  have hle := rk_mono M hFG.subset
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    exact hFG.ne (flat_eq_of_subset_of_rk_eq hF hG hFG.subset heq)

lemma flat_eq_empty_of_rk_zero {n r : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r)
    {F : Finset (Fin (n + 1))} (hF : M.IsFlat (F : Set (Fin (n + 1)))) (hrk : rk M F = 0) :
    F = ∅ := by
  exact (flat_eq_of_subset_of_rk_eq (by simpa using isFlat_empty hM) hF (Finset.empty_subset F)
    (by rw [rk_empty, hrk])).symm

lemma flat_eq_univ_of_rk_eq {n r : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r)
    {F : Finset (Fin (n + 1))} (hF : M.IsFlat (F : Set (Fin (n + 1)))) (hrk : rk M F = r + 1) :
    F = Finset.univ := by
  exact flat_eq_of_subset_of_rk_eq hF (by simpa using isFlat_univ hM) (Finset.subset_univ F)
    (by rw [hrk, rk_univ hM])

lemma flat_eq_singleton_of_rk_one {n r : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r)
    {F : Finset (Fin (n + 1))} (hF : M.IsFlat (F : Set (Fin (n + 1)))) (hrk : rk M F = 1) :
    ∃ x : Fin (n + 1), F = {x} := by
  have hne : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h; simp [rk_empty] at hrk
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, (flat_eq_of_subset_of_rk_eq (by simpa using isFlat_singleton hM x) hF
    (Finset.singleton_subset_iff.mpr hx) ?_).symm⟩
  have h1 : (rk M {x} : ℕ∞) = 1 := by
    rw [coe_rk_eq_eRk, Finset.coe_singleton, hM.2.2.1 x]
  have h2 : rk M {x} = 1 := by exact_mod_cast h1
  omega

/-- Closure of a Finset as a Finset. -/
noncomputable def closureFin {n : ℕ} (M : Matroid (Fin (n + 1))) (X : Finset (Fin (n + 1))) :
    Finset (Fin (n + 1)) :=
  (Set.toFinite (M.closure (X : Set (Fin (n + 1))))).toFinset

@[simp] lemma coe_closureFin {n : ℕ} (M : Matroid (Fin (n + 1))) (X : Finset (Fin (n + 1))) :
    (closureFin M X : Set (Fin (n + 1))) = M.closure (X : Set (Fin (n + 1))) := by
  simp [closureFin]

lemma isFlat_closureFin {n : ℕ} (M : Matroid (Fin (n + 1))) (X : Finset (Fin (n + 1))) :
    M.IsFlat (closureFin M X : Set (Fin (n + 1))) := by
  rw [coe_closureFin]; exact M.isFlat_closure _

lemma subset_closureFin {n : ℕ} {M : Matroid (Fin (n + 1))} (hE : M.E = Set.univ)
    (X : Finset (Fin (n + 1))) : X ⊆ closureFin M X := by
  rw [← Finset.coe_subset, coe_closureFin]
  exact M.subset_closure _ (by rw [hE]; exact Set.subset_univ _)

lemma closureFin_subset_of_flat {n : ℕ} {M : Matroid (Fin (n + 1))}
    {X F : Finset (Fin (n + 1))} (hF : M.IsFlat (F : Set (Fin (n + 1)))) (hXF : X ⊆ F) :
    closureFin M X ⊆ F := by
  rw [← Finset.coe_subset, coe_closureFin, ← hF.closure]
  exact M.closure_subset_closure (Finset.coe_subset.mpr hXF)

lemma rk_closureFin {n : ℕ} (M : Matroid (Fin (n + 1))) (X : Finset (Fin (n + 1))) :
    rk M (closureFin M X) = rk M X := by
  unfold rk; rw [coe_closureFin, M.eRk_closure_eq]

lemma rk_insert_of_notMem_flat {n : ℕ} {M : Matroid (Fin (n + 1))} (hE : M.E = Set.univ)
    {F : Finset (Fin (n + 1))} (hF : M.IsFlat (F : Set (Fin (n + 1))))
    {a : Fin (n + 1)} (ha : a ∉ F) :
    rk M (insert a F) = rk M F + 1 := by
  have h1 : (rk M (insert a F) : ℕ∞) = (rk M F : ℕ∞) + 1 := by
    rw [coe_rk_eq_eRk, coe_rk_eq_eRk, Finset.coe_insert]
    exact M.eRk_insert_eq_add_one ⟨by rw [hE]; trivial, by rwa [hF.closure]⟩
  exact Nat.cast_injective (by simpa using h1)

lemma closureFin_insert_eq_of_cover {n : ℕ} {M : Matroid (Fin (n + 1))} (hE : M.E = Set.univ)
    {F I : Finset (Fin (n + 1))} (hF : M.IsFlat (F : Set (Fin (n + 1))))
    (hI : M.IsFlat (I : Set (Fin (n + 1)))) (hFI : F ⊆ I) (hrk : rk M F + 1 = rk M I)
    {a : Fin (n + 1)} (haI : a ∈ I) (haF : a ∉ F) :
    closureFin M (insert a F) = I := by
  have hsub : closureFin M (insert a F) ⊆ I :=
    closureFin_subset_of_flat hI (Finset.insert_subset_iff.mpr ⟨haI, hFI⟩)
  have hr : rk M (closureFin M (insert a F)) = rk M I := by
    rw [rk_closureFin, rk_insert_of_notMem_flat hE hF haF, hrk]
  exact flat_eq_of_subset_of_rk_eq (isFlat_closureFin M _) hI hsub hr

/-- Defining sum identity for Mobius function on flats. -/
lemma sum_mobius_le {n r : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r)
    {F : Finset (Fin (n + 1))} (hF : M.IsFlat (F : Set (Fin (n + 1)))) :
    ∑ G ∈ (flats M).filter (fun G => G ⊆ F), mobius M G = if F = ∅ then 1 else 0 := by
  by_cases h0 : F = ∅
  · subst h0
    have hfilt : (flats M).filter (fun G => G ⊆ ∅) = {∅} := by
      ext G
      simp only [Finset.mem_filter, Finset.mem_singleton, flats, Finset.mem_univ, true_and,
        Finset.subset_empty]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ (by simpa using isFlat_empty hM), h⟩⟩
    rw [hfilt, Finset.sum_singleton]
    unfold mobius; simp
  · have hmemF : F ∈ (flats M).filter (fun G => G ⊆ F) := by
      simp [flats, hF]
    have hsplit : (flats M).filter (fun G => G ⊆ F) =
        insert F ((flats M).filter (fun G => G ⊂ F)) := by
      ext G
      simp only [Finset.mem_filter, Finset.mem_insert, ssubset_iff_subset_ne]
      constructor
      · intro ⟨hGm, hGF⟩
        by_cases heq : G = F
        · left; exact heq
        · right; exact ⟨hGm, hGF, heq⟩
      · rintro (rfl | ⟨hGm, hGF, _⟩)
        · exact ⟨by simp [flats, hF], subset_rfl⟩
        · exact ⟨hGm, hGF⟩
    have hnotmem : F ∉ (flats M).filter (fun G => G ⊂ F) := by simp
    rw [hsplit, Finset.sum_insert hnotmem, mobius_eq_neg_sum M h0]
    simp [h0]

/-- Auxiliary lemma for Weisner's theorem: sum over flats F <= I with cl(F u {a}) = I is 0. -/
lemma weisner_sum_zero {n r : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r)
    (a : Fin (n + 1)) :
    ∀ (m : ℕ) (I : Finset (Fin (n + 1))), I.card ≤ m →
      M.IsFlat (I : Set (Fin (n + 1))) → a ∈ I →
      ∑ F ∈ (flats M).filter (fun F => F ⊆ I ∧ closureFin M (insert a F) = I), mobius M F = 0 := by
  intro m
  induction m with
  | zero =>
    intro I hcard _ ha
    have : I = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst this; simp at ha
  | succ m ih =>
    intro I hcard hI ha
    have hne : I ≠ ∅ := Finset.ne_empty_of_mem ha
    have hzero : ∑ F ∈ (flats M).filter (fun F => F ⊆ I), mobius M F = 0 := by
      rw [sum_mobius_le hM hI, if_neg hne]
    let S := (flats M).filter (fun G => a ∈ G ∧ G ⊆ I)
    have hfib : ∑ F ∈ (flats M).filter (fun F => F ⊆ I), mobius M F =
        ∑ G ∈ S, ∑ F ∈ ((flats M).filter (fun F => F ⊆ I)).filter
          (fun F => closureFin M (insert a F) = G), mobius M F := by
      symm
      apply Finset.sum_fiberwise_of_maps_to
      intro F hF
      have hFm := (Finset.mem_filter.mp hF)
      have hFI : F ⊆ I := hFm.2
      simp only [S, Finset.mem_filter, flats, Finset.mem_univ, true_and]
      refine ⟨isFlat_closureFin M _, ?_, ?_⟩
      · exact subset_closureFin hM.1 (insert a F) (Finset.mem_insert_self a F)
      · exact closureFin_subset_of_flat hI (Finset.insert_subset_iff.mpr ⟨ha, hFI⟩)
    rw [hfib] at hzero
    have hI_mem : I ∈ S := by
      simp [S, flats, hI, ha]
    rw [← Finset.add_sum_erase _ _ hI_mem] at hzero
    have hrest : ∑ G ∈ S.erase I, ∑ F ∈ ((flats M).filter (fun F => F ⊆ I)).filter
        (fun F => closureFin M (insert a F) = G), mobius M F = 0 := by
      apply Finset.sum_eq_zero
      intro G hG
      have hneG : G ≠ I := (Finset.mem_erase.mp hG).1
      have hGm := Finset.mem_filter.mp (Finset.mem_erase.mp hG).2
      have hGflat : M.IsFlat (G : Set (Fin (n + 1))) := (Finset.mem_filter.mp hGm.1).2
      have haG : a ∈ G := hGm.2.1
      have hGI : G ⊆ I := hGm.2.2
      have hlt : G.card < I.card := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hGI, hneG⟩)
      have heqset : ((flats M).filter (fun F => F ⊆ I)).filter
          (fun F => closureFin M (insert a F) = G) =
          (flats M).filter (fun F => F ⊆ G ∧ closureFin M (insert a F) = G) := by
        ext F
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hFm, _⟩, hcl⟩
          refine ⟨hFm, ?_, hcl⟩
          rw [← hcl]
          exact (Finset.subset_insert a F).trans (subset_closureFin hM.1 (insert a F))
        · rintro ⟨hFm, hFG, hcl⟩
          exact ⟨⟨hFm, hFG.trans hGI⟩, hcl⟩
      rw [heqset]
      exact ih G (by omega) hGflat haG
    rw [hrest, add_zero] at hzero
    convert hzero using 1
    apply Finset.sum_congr
    · ext F; simp [and_assoc]
    · intro _ _; rfl

/-- Weisner's Theorem for simple matroids (Section 2, Proof of Proposition 2.4). -/
lemma weisner {n r : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r)
    {I : Finset (Fin (n + 1))} (hI : M.IsFlat (I : Set (Fin (n + 1))))
    {a : Fin (n + 1)} (ha : a ∈ I) :
    mobius M I = - ∑ F ∈ (flats M).filter (fun F => a ∉ F ∧ F ⊂ I ∧ rk M F + 1 = rk M I),
      mobius M F := by
  have hzero := weisner_sum_zero hM a I.card I le_rfl hI ha
  have hsplit : (flats M).filter (fun F => F ⊆ I ∧ closureFin M (insert a F) = I) =
      insert I ((flats M).filter (fun F => a ∉ F ∧ F ⊂ I ∧ rk M F + 1 = rk M I)) := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hFm, hFI, hcl⟩
      have hF : M.IsFlat (F : Set (Fin (n + 1))) := (Finset.mem_filter.mp hFm).2
      by_cases haF : a ∈ F
      · left
        have h1 : insert a F = F := Finset.insert_eq_of_mem haF
        rw [h1] at hcl
        have h2 : closureFin M F = F := by
          apply Finset.coe_injective; rw [coe_closureFin, hF.closure]
        rw [h2] at hcl
        exact hcl
      · right
        refine ⟨hFm, haF, ssubset_iff_subset_ne.mpr ⟨hFI, fun heq => haF (heq ▸ ha)⟩, ?_⟩
        rw [← hcl, rk_closureFin, rk_insert_of_notMem_flat hM.1 hF haF]
    · rintro (rfl | ⟨hFm, haF, hFI, hrk⟩)
      · refine ⟨by simp [flats, hI], subset_rfl, ?_⟩
        rw [Finset.insert_eq_of_mem ha]
        apply Finset.coe_injective; rw [coe_closureFin, hI.closure]
      · have hF : M.IsFlat (F : Set (Fin (n + 1))) := (Finset.mem_filter.mp hFm).2
        exact ⟨hFm, hFI.subset, closureFin_insert_eq_of_cover hM.1 hF hI hFI.subset hrk ha haF⟩
  have hnotmem : I ∉ (flats M).filter (fun F => a ∉ F ∧ F ⊂ I ∧ rk M F + 1 = rk M I) := by
    simp [ha]
  rw [hsplit, Finset.sum_insert hnotmem] at hzero
  linarith

/-- Sum of mobius over rank-k flats not containing y. -/
noncomputable def sumMobiusNoElem {n : ℕ} (M : Matroid (Fin (n + 1))) (y : Fin (n + 1)) (k : ℕ) : ℤ :=
  ∑ F ∈ (flats M).filter (fun F => y ∉ F ∧ rk M F = k), mobius M F

/-- Sum of mobius over rank-k flats containing y. -/
noncomputable def sumMobiusWithElem {n : ℕ} (M : Matroid (Fin (n + 1))) (y : Fin (n + 1)) (k : ℕ) : ℤ :=
  ∑ F ∈ (flats M).filter (fun F => y ∈ F ∧ rk M F = k), mobius M F

lemma sumMobiusWithElem_eq_neg {n r : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r)
    (y : Fin (n + 1)) (k : ℕ) (hk : 1 ≤ k) :
    sumMobiusWithElem M y k = - sumMobiusNoElem M y (k - 1) := by
  unfold sumMobiusWithElem sumMobiusNoElem
  have h1 : ∑ I ∈ (flats M).filter (fun I => y ∈ I ∧ rk M I = k), mobius M I =
      ∑ I ∈ (flats M).filter (fun I => y ∈ I ∧ rk M I = k),
        - ∑ F ∈ (flats M).filter (fun F => y ∉ F ∧ F ⊂ I ∧ rk M F + 1 = rk M I),
          mobius M F := by
    apply Finset.sum_congr rfl
    intro I hI
    have hIm := Finset.mem_filter.mp hI
    exact weisner hM (Finset.mem_filter.mp hIm.1).2 hIm.2.1
  rw [h1, Finset.sum_neg_distrib]
  congr 1
  have hfib : ∑ F ∈ (flats M).filter (fun F => y ∉ F ∧ rk M F = k - 1), mobius M F =
      ∑ I ∈ (flats M).filter (fun I => y ∈ I ∧ rk M I = k),
        ∑ F ∈ ((flats M).filter (fun F => y ∉ F ∧ rk M F = k - 1)).filter
          (fun F => closureFin M (insert y F) = I), mobius M F := by
    symm
    apply Finset.sum_fiberwise_of_maps_to
    intro F hF
    have hFm := Finset.mem_filter.mp hF
    have hFflat : M.IsFlat (F : Set (Fin (n + 1))) := (Finset.mem_filter.mp hFm.1).2
    simp only [Finset.mem_filter, flats, Finset.mem_univ, true_and]
    refine ⟨isFlat_closureFin M _, ?_, ?_⟩
    · exact subset_closureFin hM.1 (insert y F) (Finset.mem_insert_self y F)
    · rw [rk_closureFin, rk_insert_of_notMem_flat hM.1 hFflat hFm.2.1, hFm.2.2]
      omega
  rw [hfib]
  apply Finset.sum_congr rfl
  intro I hI
  have hIm := Finset.mem_filter.mp hI
  have hIflat : M.IsFlat (I : Set (Fin (n + 1))) := (Finset.mem_filter.mp hIm.1).2
  have hyI : y ∈ I := hIm.2.1
  have hrkI : rk M I = k := hIm.2.2
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext F
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hFm, hyF, hFI, hrk⟩
    have hFflat : M.IsFlat (F : Set (Fin (n + 1))) := (Finset.mem_filter.mp hFm).2
    refine ⟨⟨hFm, hyF, by omega⟩, closureFin_insert_eq_of_cover hM.1 hFflat hIflat hFI.subset hrk hyI hyF⟩
  · rintro ⟨⟨hFm, hyF, hrkF⟩, hcl⟩
    refine ⟨hFm, hyF, ?_, by omega⟩
    have hsub : F ⊆ I := by
      rw [← hcl]
      exact (Finset.subset_insert y F).trans (subset_closureFin hM.1 (insert y F))
    exact ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hyF (heq ▸ hyI)⟩

lemma charPoly_eq_factor {n r : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r)
    (y : Fin (n + 1)) :
    charPoly M r = (Polynomial.X - 1) *
      (∑ k ∈ Finset.range (r + 1), Polynomial.C (sumMobiusNoElem M y k) * Polynomial.X ^ (r - k)) := by
  have hpart : charPoly M r =
      ∑ k ∈ Finset.range (r + 2),
        Polynomial.C (sumMobiusNoElem M y k + sumMobiusWithElem M y k) *
          Polynomial.X ^ (r + 1 - k) := by
    unfold charPoly
    have hfib : ∑ F ∈ flats M, Polynomial.C (mobius M F) * Polynomial.X ^ (r + 1 - rk M F) =
        ∑ k ∈ Finset.range (r + 2),
          ∑ F ∈ (flats M).filter (fun F => rk M F = k),
            Polynomial.C (mobius M F) * Polynomial.X ^ (r + 1 - rk M F) := by
      symm
      apply Finset.sum_fiberwise_of_maps_to
      intro F _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (rk_le_rank hM F))
    rw [hfib]
    apply Finset.sum_congr rfl
    intro k _
    have hcongr : ∑ F ∈ (flats M).filter (fun F => rk M F = k),
        Polynomial.C (mobius M F) * Polynomial.X ^ (r + 1 - rk M F) =
        (∑ F ∈ (flats M).filter (fun F => rk M F = k), Polynomial.C (mobius M F)) *
          Polynomial.X ^ (r + 1 - k) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro F hF
      rw [(Finset.mem_filter.mp hF).2]
    rw [hcongr, ← map_sum]
    congr 1
    congr 1
    unfold sumMobiusNoElem sumMobiusWithElem
    symm
    have hdisj : Disjoint ((flats M).filter (fun F => y ∉ F ∧ rk M F = k))
        ((flats M).filter (fun F => y ∈ F ∧ rk M F = k)) := by
      rw [Finset.disjoint_filter]; intro F _ h1 h2; exact h1.1 h2.1
    rw [← Finset.sum_union hdisj]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext F; simp; tauto
  rw [hpart]
  have hb0 : sumMobiusWithElem M y 0 = 0 := by
    unfold sumMobiusWithElem
    apply Finset.sum_eq_zero
    intro F hF
    have hFm := Finset.mem_filter.mp hF
    have h0 := flat_eq_empty_of_rk_zero hM (Finset.mem_filter.mp hFm.1).2 hFm.2.2
    subst h0; simp at hFm
  have har : sumMobiusNoElem M y (r + 1) = 0 := by
    unfold sumMobiusNoElem
    apply Finset.sum_eq_zero
    intro F hF
    have hFm := Finset.mem_filter.mp hF
    have hu := flat_eq_univ_of_rk_eq hM (Finset.mem_filter.mp hFm.1).2 hFm.2.2
    subst hu; simp at hFm
  simp_rw [map_add, add_mul, Finset.sum_add_distrib]
  have hleft : ∑ k ∈ Finset.range (r + 2),
      Polynomial.C (sumMobiusNoElem M y k) * Polynomial.X ^ (r + 1 - k) =
      Polynomial.X * ∑ k ∈ Finset.range (r + 1),
        Polynomial.C (sumMobiusNoElem M y k) * Polynomial.X ^ (r - k) := by
    rw [Finset.sum_range_succ, har, map_zero, zero_mul, add_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : r + 1 - k = (r - k) + 1 := by omega
    rw [hexp, pow_succ]; ring
  have hright : ∑ k ∈ Finset.range (r + 2),
      Polynomial.C (sumMobiusWithElem M y k) * Polynomial.X ^ (r + 1 - k) =
      - ∑ k ∈ Finset.range (r + 1),
        Polynomial.C (sumMobiusNoElem M y k) * Polynomial.X ^ (r - k) := by
    rw [Finset.sum_range_succ', hb0, map_zero, zero_mul, add_zero, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [sumMobiusWithElem_eq_neg hM y (k + 1) (by omega)]
    simp [Nat.succ_sub_succ_eq_sub]
  rw [hleft, hright]; ring

lemma reducedCharPoly_eq {n r : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r)
    (y : Fin (n + 1)) :
    reducedCharPoly M r =
      ∑ k ∈ Finset.range (r + 1), Polynomial.C (sumMobiusNoElem M y k) * Polynomial.X ^ (r - k) := by
  unfold reducedCharPoly
  rw [charPoly_eq_factor hM y]
  have hmon : (Polynomial.X - 1 : Polynomial ℤ).Monic := Polynomial.monic_X_sub_C 1
  exact Polynomial.mul_divByMonic_cancel_left _ hmon

lemma muUpper_eq_sumMobiusNoElem {n r k : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r)
    (y : Fin (n + 1)) (hk : k ≤ r) :
    muUpper M r k = (-1 : ℤ) ^ k * sumMobiusNoElem M y k := by
  unfold muUpper
  rw [reducedCharPoly_eq hM y]
  congr 1
  change Polynomial.lcoeff ℤ (r - k) _ = _
  rw [map_sum]
  have hterm : ∀ i ∈ Finset.range (r + 1),
      Polynomial.lcoeff ℤ (r - k) (Polynomial.C (sumMobiusNoElem M y i) * Polynomial.X ^ (r - i)) =
      if i = k then sumMobiusNoElem M y i else 0 := by
    intro i hi
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases heq : i = k
    · subst heq; simp
    · have hne : r - k ≠ r - i := by omega
      simp [hne, heq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hk)]

lemma muUpper_eq_sumMobiusWithElem {n r k : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r)
    (y : Fin (n + 1)) (hk : k ≤ r) :
    muUpper M r k = (-1 : ℤ) ^ (k + 1) * sumMobiusWithElem M y (k + 1) := by
  rw [sumMobiusWithElem_eq_neg hM y (k + 1) (by omega)]
  simp only [Nat.add_sub_cancel, mul_neg]
  rw [pow_succ, muUpper_eq_sumMobiusNoElem hM y hk]
  ring

/-- Number of initial descending k-step flags ending at a given flat I (for k >= 1). -/
noncomputable def countInitDescEnding {n : ℕ} (M : Matroid (Fin (n + 1))) (k : ℕ)
    (I : Finset (Fin (n + 1))) : ℕ :=
  (Finset.univ.filter (fun F : Fin k → Finset (Fin (n + 1)) =>
    IsInitDescFlag M F ∧ ∀ h : 0 < k, F ⟨k - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = I)).card

lemma mobius_eq_countInitDescEnding {n r : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r) :
    ∀ k : ℕ, 1 ≤ k → ∀ I : Finset (Fin (n + 1)),
      M.IsFlat (I : Set (Fin (n + 1))) → (0 : Fin (n + 1)) ∉ I → rk M I = k →
      (-1 : ℤ) ^ k * mobius M I = (countInitDescEnding M k I : ℤ) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ I hI h0I hrkI
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨x, rfl⟩ := flat_eq_singleton_of_rk_one hM hI hrkI
      have hx0 : 0 < x := by
        have hne : x ≠ 0 := fun h => h0I (by simp [h])
        exact Fin.pos_of_ne_zero hne
      have hmob : mobius M {x} = -1 := by
        rw [mobius_eq_neg_sum M (Finset.singleton_ne_empty x)]
        have hfilt : (flats M).filter (fun G => G ⊂ {x}) = {∅} := by
          ext G
          simp only [Finset.mem_filter, Finset.mem_singleton, flats, Finset.mem_univ, true_and]
          constructor
          · intro ⟨_, hss⟩
            exact Finset.subset_singleton_iff.mp hss.subset |>.resolve_right hss.ne
          · rintro rfl
            exact ⟨isFlat_empty hM, Finset.empty_ssubset.mpr (Finset.singleton_nonempty x)⟩
        rw [hfilt, Finset.sum_singleton]
        unfold mobius; simp
      rw [hmob]
      have hcard : countInitDescEnding M 1 {x} = 1 := by
        unfold countInitDescEnding
        have hset : Finset.univ.filter (fun F : Fin 1 → Finset (Fin (n + 1)) =>
            IsInitDescFlag M F ∧ ∀ h : 0 < 1, F ⟨0, Nat.sub_lt h Nat.zero_lt_one⟩ = {x}) = {fun _ => {x}} := by
          ext F
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro ⟨_, hF0⟩
            funext i
            have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero i
            rw [hi, hF0 Nat.zero_lt_one]
          · rintro rfl
            refine ⟨⟨fun _ => hI, fun _ => Finset.singleton_nonempty x,
              fun i j hij => by omega, fun i => by simpa [Fin.eq_zero i] using hrkI,
              fun _ _ => by simpa using hx0, fun i j _ _ hij => by omega⟩, fun _ => rfl⟩
        rw [hset, Finset.card_singleton]
      rw [hcard]; norm_num
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hneI : I.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        subst h; simp [rk_empty] at hrkI
      let m := I.min' hneI
      have hmI : m ∈ I := Finset.min'_mem I hneI
      have hm_pos : 0 < m := Fin.pos_of_ne_zero (fun h => h0I (h ▸ hmI))
      rw [weisner hM hI hmI]
      have hsign : (-1 : ℤ) ^ (k + 1) * (- ∑ F ∈ (flats M).filter
          (fun F => m ∉ F ∧ F ⊂ I ∧ rk M F + 1 = rk M I), mobius M F) =
          ∑ F ∈ (flats M).filter (fun F => m ∉ F ∧ F ⊂ I ∧ rk M F + 1 = rk M I),
            (-1 : ℤ) ^ k * mobius M F := by
        rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro F _; rw [pow_succ]; ring
      rw [hsign]
      have hih : ∑ F ∈ (flats M).filter (fun F => m ∉ F ∧ F ⊂ I ∧ rk M F + 1 = rk M I),
          (-1 : ℤ) ^ k * mobius M F =
          ∑ F ∈ (flats M).filter (fun F => m ∉ F ∧ F ⊂ I ∧ rk M F + 1 = rk M I),
            (countInitDescEnding M k F : ℤ) := by
        apply Finset.sum_congr rfl
        intro F hF
        have hFm := Finset.mem_filter.mp hF
        have hFflat : M.IsFlat (F : Set (Fin (n + 1))) := (Finset.mem_filter.mp hFm.1).2
        have h0F : (0 : Fin (n + 1)) ∉ F := fun h => h0I (hFm.2.2.1.subset h)
        have hrkF : rk M F = k := by omega
        exact ih hk1 F hFflat h0F hrkF
      rw [hih, ← Nat.cast_sum]
      congr 1
      -- Bijection between (k+1)-flags ending at I and pairs (F, k-flag ending at F)
      unfold countInitDescEnding
      let S := (flats M).filter (fun F => m ∉ F ∧ F ⊂ I ∧ rk M F + 1 = rk M I)
      let T := Finset.univ.filter (fun F : Fin (k + 1) → Finset (Fin (n + 1)) =>
        IsInitDescFlag M F ∧ ∀ h : 0 < k + 1, F ⟨k, Nat.sub_lt h Nat.zero_lt_one⟩ = I)
      have hcard_eq : T.card = ∑ J ∈ S, (Finset.univ.filter (fun G : Fin k → Finset (Fin (n + 1)) =>
          IsInitDescFlag M G ∧ ∀ h : 0 < k, G ⟨k - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = J)).card := by
        rw [← Finset.card_biUnion]
        · symm
          apply Finset.card_bij (fun (G : Fin k → Finset (Fin (n + 1))) _ =>
            Fin.snoc G I)
          · intro G hG
            obtain ⟨J, hJS, hGJ⟩ := Finset.mem_biUnion.mp hG
            have hJm := Finset.mem_filter.mp hJS
            have hGm := (Finset.mem_filter.mp hGJ).2
            have hGflag := hGm.1
            have hGend : G ⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩ = J := hGm.2 hk1
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => by simp [Fin.snoc]⟩
            · intro i
              refine Fin.lastCases ?_ (fun j => ?_) i
              · simpa [Fin.snoc] using hI
              · simpa [Fin.snoc] using hGflag.1 j
            · intro i
              refine Fin.lastCases ?_ (fun j => ?_) i
              · simpa [Fin.snoc] using hneI
              · simpa [Fin.snoc] using hGflag.2.1 j
            · intro i j hij
              refine Fin.lastCases (fun hij => ?_) (fun j' hij => ?_) j hij
              · refine Fin.lastCases (fun h => absurd h (lt_irrefl _)) (fun i' _ => ?_) i hij
                simp only [Fin.snoc_castSucc, Fin.snoc_last]
                have hle : G i' ⊆ G ⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩ := by
                  by_cases heq : i' = ⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩
                  · rw [heq]
                  · exact (hGflag.2.2.1 i' ⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩
                      (lt_of_le_of_ne (by simp [Fin.le_def]; omega) heq)).subset
                rw [hGend] at hle
                exact ssubset_of_subset_of_ssubset hle hJm.2.2.1
              · refine Fin.lastCases (fun h => absurd h (not_lt.mpr (Fin.le_last _))) (fun i' h' => ?_) i hij
                simp only [Fin.snoc_castSucc]
                exact hGflag.2.2.1 i' j' (Fin.castSucc_lt_castSucc_iff.mp h')
            · intro i
              refine Fin.lastCases ?_ (fun j => ?_) i
              · simpa [Fin.snoc_last] using hrkI
              · simpa [Fin.snoc_castSucc] using hGflag.2.2.2.1 j
            · intro i hi
              refine Fin.lastCases (fun hi' => ?_) (fun j hj' => ?_) i hi
              · simp only [Fin.snoc_last]; exact hm_pos
              · simp only [Fin.snoc_castSucc]; exact hGflag.2.2.2.2.1 j (by simpa [Fin.snoc_castSucc] using hj')
            · intro i j hi hj hij
              refine Fin.lastCases (fun hj' hij => ?_) (fun j' hj' hij => ?_) j hj hij
              · refine Fin.lastCases (fun _ h => absurd h (lt_irrefl _)) (fun i' hi' _ => ?_) i hi hij
                simp only [Fin.snoc_castSucc, Fin.snoc_last]
                have hle : G i' ⊆ J := by
                  rw [← hGend]
                  by_cases heq : i' = ⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩
                  · rw [heq]
                  · exact (hGflag.2.2.1 i' ⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩
                      (lt_of_le_of_ne (by simp [Fin.le_def]; omega) heq)).subset
                have hmem : (G i').min' (hGflag.2.1 i') ∈ J := hle (Finset.min'_mem _ _)
                have hmemI : (G i').min' (hGflag.2.1 i') ∈ I := hJm.2.2.1.subset hmem
                have hne_m : (G i').min' (hGflag.2.1 i') ≠ m := fun heq => hJm.2.1 (heq ▸ hmem)
                exact lt_of_le_of_ne (Finset.min'_le I _ hmemI) (Ne.symm hne_m)
              · refine Fin.lastCases (fun _ h => absurd h (not_lt.mpr (Fin.le_last _))) (fun i' hi' h' => ?_) i hi hij
                simp only [Fin.snoc_castSucc]
                exact hGflag.2.2.2.2.2 i' j' (hGflag.2.1 i') (hGflag.2.1 j') (Fin.castSucc_lt_castSucc_iff.mp h')
          · intro G₁ _ G₂ _ heq
            funext i
            have := congr_fun heq i.castSucc
            simpa [Fin.snoc_castSucc] using this
          · intro F hF
            have hFm := (Finset.mem_filter.mp hF).2
            have hFflag := hFm.1
            have hFend : F ⟨k, Nat.lt_succ_self k⟩ = I := hFm.2 (Nat.zero_lt_succ k)
            let G : Fin k → Finset (Fin (n + 1)) := fun i => F i.castSucc
            let J := G ⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩
            refine ⟨G, Finset.mem_biUnion.mpr ⟨J, ?_, ?_⟩, ?_⟩
            · simp only [S, Finset.mem_filter, flats, Finset.mem_univ, true_and]
              have hlt : (⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩ : Fin k).castSucc < ⟨k, Nat.lt_succ_self k⟩ := by
                simp [Fin.lt_def]; omega
              have hJI : J ⊂ I := by
                rw [← hFend]; exact hFflag.2.2.1 _ _ hlt
              have hmJ : m ∉ J := by
                intro hmJ
                have hmin_lt : I.min' hneI < J.min' (hFflag.2.1 _) := by
                  have := hFflag.2.2.2.2.2 (⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩ : Fin k).castSucc ⟨k, Nat.lt_succ_self k⟩
                    (hFflag.2.1 _) (hFflag.2.1 _) hlt
                  simpa only [hFend] using this
                exact not_lt.mpr (Finset.min'_le J m hmJ) hmin_lt
              have hrkJ : rk M J + 1 = rk M I := by
                have h1 := hFflag.2.2.2.1 (⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩ : Fin k).castSucc
                have h2 := hFflag.2.2.2.1 ⟨k, Nat.lt_succ_self k⟩
                rw [hFend] at h2
                change rk M (F (⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩ : Fin k).castSucc) + 1 = rk M I
                simp only [Fin.val_castSucc] at h1
                omega
              exact ⟨hFflag.1 _, hmJ, hJI, hrkJ⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨⟨fun i => hFflag.1 i.castSucc, fun i => hFflag.2.1 i.castSucc,
                fun i j hij => hFflag.2.2.1 i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij),
                fun i => by simpa using hFflag.2.2.2.1 i.castSucc,
                fun i hi => hFflag.2.2.2.2.1 i.castSucc hi,
                fun i j hi hj hij => hFflag.2.2.2.2.2 i.castSucc j.castSucc hi hj (Fin.castSucc_lt_castSucc_iff.mpr hij)⟩,
                fun _ => rfl⟩
            · funext i
              refine Fin.lastCases ?_ (fun j => ?_) i
              · rw [Fin.snoc_last]; exact hFend.symm
              · simp [Fin.snoc_castSucc, G]
        · intro J₁ _ J₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro G h1 h2
          exact hne (((Finset.mem_filter.mp h1).2.2 hk1).symm.trans ((Finset.mem_filter.mp h2).2.2 hk1))
      exact hcard_eq.symm

theorem prove_claim_1 : claim_1 := by
  intro n r k M hM hkr
  rw [muUpper_eq_sumMobiusNoElem hM 0 hkr]
  by_cases hk0 : k = 0
  · subst hk0
    unfold sumMobiusNoElem
    have hfilt : (flats M).filter (fun F => (0 : Fin (n + 1)) ∉ F ∧ rk M F = 0) = {∅} := by
      ext F
      simp only [Finset.mem_filter, Finset.mem_singleton, flats, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hF, _, hrk⟩; exact flat_eq_empty_of_rk_zero hM hF hrk
      · rintro rfl; exact ⟨isFlat_empty hM, by simp, rk_empty M⟩
    rw [hfilt, Finset.sum_singleton]
    have hmob0 : mobius M ∅ = 1 := by unfold mobius; simp
    have hcard0 : (Finset.univ.filter (IsInitDescFlag (k := 0) M)).card = 1 := by
      have hset : Finset.univ.filter (IsInitDescFlag (k := 0) M) = {Fin.elim0} := by
        ext F
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; funext i; exact Fin.elim0 i
        · rintro rfl
          exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
            fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      rw [hset, Finset.card_singleton]
    rw [hmob0, hcard0]; norm_num
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    unfold sumMobiusNoElem
    rw [Finset.mul_sum]
    have hsum : ∑ I ∈ (flats M).filter (fun F => (0 : Fin (n + 1)) ∉ F ∧ rk M F = k),
        (-1 : ℤ) ^ k * mobius M I =
        ∑ I ∈ (flats M).filter (fun F => (0 : Fin (n + 1)) ∉ F ∧ rk M F = k),
          (countInitDescEnding M k I : ℤ) := by
      apply Finset.sum_congr rfl
      intro I hI
      have hIm := Finset.mem_filter.mp hI
      exact mobius_eq_countInitDescEnding hM k hk1 I (Finset.mem_filter.mp hIm.1).2 hIm.2.1 hIm.2.2
    rw [hsum, ← Nat.cast_sum]
    congr 1
    unfold countInitDescEnding
    rw [← Finset.card_biUnion]
    · congr 1
      ext F
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, flats]
      constructor
      · rintro ⟨I, _, hF, _⟩; exact hF
      · intro hF
        refine ⟨F ⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩, ⟨hF.1 _, ?_, ?_⟩, hF, fun _ => rfl⟩
        · intro h0
          have hle := Finset.min'_le _ _ h0
          have hpos := hF.2.2.2.2.1 ⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩ (hF.2.1 _)
          exact not_lt.mpr hle hpos
        · have h1 := hF.2.2.2.1 ⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩
          dsimp at h1; omega
    · intro I₁ _ I₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro F h1 h2
      exact hne (((Finset.mem_filter.mp h1).2.2 hk1).symm.trans ((Finset.mem_filter.mp h2).2.2 hk1))

-- ============================================================================
-- Part 5: Truncation, Piecewise Linear Extensions, Proofs of claim_2 & claim_7
-- ============================================================================

lemma truncMatroid_ground {n : ℕ} (M : Matroid (Fin (n + 1))) (k : ℕ) :
    (truncMatroid M k).E = M.E := rfl

lemma truncMatroid_indep_iff {n : ℕ} (M : Matroid (Fin (n + 1))) (k : ℕ) (I : Set (Fin (n + 1))) :
    (truncMatroid M k).Indep I ↔ M.Indep I ∧ I.ncard ≤ k + 1 := by
  unfold truncMatroid
  simp [IndepMatroid.matroid_indep_iff]

lemma truncMatroid_eRk {n : ℕ} {M : Matroid (Fin (n + 1))} (hE : M.E = Set.univ)
    (k : ℕ) (X : Set (Fin (n + 1))) :
    (truncMatroid M k).eRk X = min (M.eRk X) (k + 1) := by
  apply le_antisymm
  · rw [Matroid.eRk_le_iff]
    intro I hIX hI
    rw [truncMatroid_indep_iff] at hI
    rw [le_min_iff]
    refine ⟨hI.1.encard_le_eRk_of_subset hIX, ?_⟩
    rw [← (Set.toFinite I).cast_ncard_eq]
    exact Nat.cast_le.mpr hI.2
  · have hfin : M.eRk X < ⊤ := lt_of_le_of_lt (M.eRk_le_encard _) (Set.toFinite X).encard_lt_top
    set m : ℕ := min (M.eRk X).toNat (k + 1)
    have hmin_eq : min (M.eRk X) (k + 1) = (m : ℕ∞) := by
      have hcoe : ((M.eRk X).toNat : ℕ∞) = M.eRk X := ENat.coe_toNat (ne_top_of_lt hfin)
      rw [← hcoe]
      change min ((M.eRk X).toNat : ℕ∞) ((k + 1 : ℕ) : ℕ∞) = (m : ℕ∞)
      rcases le_total (M.eRk X).toNat (k + 1) with hle | hle
      · rw [min_eq_left (Nat.cast_le.mpr hle), show m = (M.eRk X).toNat from min_eq_left hle]
      · rw [min_eq_right (Nat.cast_le.mpr hle), show m = k + 1 from min_eq_right hle]
    rw [hmin_eq, Matroid.le_eRk_iff]
    have hm_le_rk : (m : ℕ∞) ≤ M.eRk X := by
      rw [← ENat.coe_toNat (ne_top_of_lt hfin)]
      exact Nat.cast_le.mpr (min_le_left _ _)
    obtain ⟨I, hIX, hI, hIcard⟩ := Matroid.le_eRk_iff.mp hm_le_rk
    refine ⟨I, hIX, ?_, hIcard⟩
    rw [truncMatroid_indep_iff]
    refine ⟨hI, ?_⟩
    have hnc : I.ncard = m := by
      have := (Set.toFinite I).cast_ncard_eq
      rw [hIcard] at this
      exact Nat.cast_injective this
    rw [hnc]
    exact min_le_right _ _

lemma truncMatroid_rk {n : ℕ} {M : Matroid (Fin (n + 1))} (hE : M.E = Set.univ)
    (k : ℕ) (F : Finset (Fin (n + 1))) :
    rk (truncMatroid M k) F = min (rk M F) (k + 1) := by
  have h : (rk (truncMatroid M k) F : ℕ∞) = ((min (rk M F) (k + 1) : ℕ) : ℕ∞) := by
    rw [coe_rk_eq_eRk, truncMatroid_eRk hE, ← coe_rk_eq_eRk]
    by_cases hle : rk M F ≤ k + 1
    · have hle' : (rk M F : ℕ∞) ≤ (k : ℕ∞) + 1 := by exact_mod_cast hle
      rw [min_eq_left hle', min_eq_left hle]
    · have hge : k + 1 ≤ rk M F := by omega
      have hge' : (k : ℕ∞) + 1 ≤ (rk M F : ℕ∞) := by exact_mod_cast hge
      rw [min_eq_right hge', min_eq_right hge]
      simp
  exact Nat.cast_injective h

lemma truncMatroid_isFlat_iff {n r : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r)
    {k : ℕ} (hk : k ≤ r) (F : Finset (Fin (n + 1))) :
    (truncMatroid M k).IsFlat (F : Set (Fin (n + 1))) ↔
      F = Finset.univ ∨ (M.IsFlat (F : Set (Fin (n + 1))) ∧ rk M F ≤ k) := by
  constructor
  · intro hF
    by_cases htop : rk M F ≥ k + 1
    · left
      apply Finset.eq_univ_iff_forall.mpr
      intro x
      by_contra hx
      have h1 : (truncMatroid M k).eRk (insert x (F : Set (Fin (n + 1)))) =
          (truncMatroid M k).eRk (F : Set (Fin (n + 1))) := by
        rw [truncMatroid_eRk hM.1, truncMatroid_eRk hM.1]
        have hFge : (k + 1 : ℕ∞) ≤ M.eRk (F : Set (Fin (n + 1))) := by
          rw [← coe_rk_eq_eRk]; exact Nat.cast_le.mpr htop
        have hinsge : (k + 1 : ℕ∞) ≤ M.eRk (insert x (F : Set (Fin (n + 1)))) :=
          hFge.trans (M.eRk_mono (Set.subset_insert x _))
        rw [min_eq_right hFge, min_eq_right hinsge]
      have h2 := (truncMatroid M k).eRk_insert_eq_add_one (e := x) (X := (F : Set (Fin (n + 1))))
        ⟨by rw [truncMatroid_ground, hM.1]; trivial, by rwa [hF.closure]⟩
      rw [h1] at h2
      have hfin : (truncMatroid M k).eRk (F : Set (Fin (n + 1))) ≠ ⊤ :=
        ne_top_of_lt (lt_of_le_of_lt ((truncMatroid M k).eRk_le_encard _) (Set.toFinite _).encard_lt_top)
      have h3 : ((truncMatroid M k).eRk (F : Set (Fin (n + 1)))).toNat =
          ((truncMatroid M k).eRk (F : Set (Fin (n + 1)))).toNat + 1 := by
        have := congr_arg ENat.toNat h2
        simpa [ENat.toNat_add hfin ENat.one_ne_top] using this
      omega
    · right
      have hle : rk M F ≤ k := by omega
      refine ⟨?_, hle⟩
      rw [Matroid.isFlat_iff_closure_eq]
      apply Set.Subset.antisymm
      · intro x hx
        by_contra hxF
        have h1 : (truncMatroid M k).eRk (insert x (F : Set (Fin (n + 1)))) =
            (truncMatroid M k).eRk (F : Set (Fin (n + 1))) := by
          rw [truncMatroid_eRk hM.1, truncMatroid_eRk hM.1]
          have hcl : M.eRk (insert x (F : Set (Fin (n + 1)))) = M.eRk (F : Set (Fin (n + 1))) := by
            apply le_antisymm
            · calc M.eRk (insert x (F : Set (Fin (n + 1))))
                  ≤ M.eRk (M.closure (F : Set (Fin (n + 1)))) :=
                    M.eRk_mono (Set.insert_subset_iff.mpr ⟨hx, M.subset_closure (F : Set (Fin (n + 1))) (by rw [hM.1]; exact Set.subset_univ _)⟩)
                _ = M.eRk (F : Set (Fin (n + 1))) := M.eRk_closure_eq _
            · exact M.eRk_mono (Set.subset_insert x _)
          rw [hcl]
        have h2 := (truncMatroid M k).eRk_insert_eq_add_one (e := x) (X := (F : Set (Fin (n + 1))))
          ⟨by rw [truncMatroid_ground, hM.1]; trivial, by rwa [hF.closure]⟩
        rw [h1] at h2
        have hfin : (truncMatroid M k).eRk (F : Set (Fin (n + 1))) ≠ ⊤ :=
          ne_top_of_lt (lt_of_le_of_lt ((truncMatroid M k).eRk_le_encard _) (Set.toFinite _).encard_lt_top)
        have h3 : ((truncMatroid M k).eRk (F : Set (Fin (n + 1)))).toNat =
            ((truncMatroid M k).eRk (F : Set (Fin (n + 1)))).toNat + 1 := by
          have := congr_arg ENat.toNat h2
          simpa [ENat.toNat_add hfin ENat.one_ne_top] using this
        omega
      · exact M.subset_closure (F : Set (Fin (n + 1))) (by rw [hM.1]; exact Set.subset_univ _)
  · rintro (rfl | ⟨hF, hle⟩)
    · rw [Finset.coe_univ, ← hM.1, ← truncMatroid_ground M k]
      exact (truncMatroid M k).ground_isFlat
    · rw [Matroid.isFlat_iff_closure_eq]
      apply Set.Subset.antisymm
      · intro x hx
        by_contra hxF
        have h1 : (truncMatroid M k).eRk (insert x (F : Set (Fin (n + 1)))) =
            (truncMatroid M k).eRk (F : Set (Fin (n + 1))) := by
          apply le_antisymm
          · calc (truncMatroid M k).eRk (insert x (F : Set (Fin (n + 1))))
                ≤ (truncMatroid M k).eRk ((truncMatroid M k).closure (F : Set (Fin (n + 1)))) :=
                  (truncMatroid M k).eRk_mono (Set.insert_subset_iff.mpr ⟨hx,
                    (truncMatroid M k).subset_closure (F : Set (Fin (n + 1))) (by rw [truncMatroid_ground, hM.1]; exact Set.subset_univ _)⟩)
              _ = (truncMatroid M k).eRk (F : Set (Fin (n + 1))) := (truncMatroid M k).eRk_closure_eq _
          · exact (truncMatroid M k).eRk_mono (Set.subset_insert x _)
        have h2 : rk (truncMatroid M k) (insert x F) = rk (truncMatroid M k) F := by
          unfold rk; rw [Finset.coe_insert, h1]
        rw [truncMatroid_rk hM.1, truncMatroid_rk hM.1, rk_insert_of_notMem_flat hM.1 hF hxF] at h2
        omega
      · exact (truncMatroid M k).subset_closure (F : Set (Fin (n + 1))) (by rw [truncMatroid_ground, hM.1]; exact Set.subset_univ _)

lemma unifMatroid_isSimpleRank (n : ℕ) : IsSimpleRank (unifMatroid n) n := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · unfold unifMatroid
    rw [Matroid.eRank_def, Matroid.freeOn_ground, (Matroid.freeOn_indep subset_rfl).eRk_eq_encard,
      Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    simp
  · intro x
    unfold unifMatroid
    rw [(Matroid.freeOn_indep (Set.subset_univ _)).eRk_eq_encard, Set.encard_singleton]
  · intro x y hxy
    unfold unifMatroid
    rw [(Matroid.freeOn_indep (Set.subset_univ _)).eRk_eq_encard, Set.encard_pair hxy]

lemma unifMatroid_isFlat {n : ℕ} (F : Finset (Fin (n + 1))) :
    (unifMatroid n).IsFlat (F : Set (Fin (n + 1))) := by
  rw [Matroid.isFlat_iff_closure_eq]
  apply Set.Subset.antisymm
  · intro x hx
    by_contra hxF
    have hxF' : x ∉ F := Finset.mem_coe.not.mp hxF
    have h1 : (unifMatroid n).eRk (insert x (F : Set (Fin (n + 1)))) ≤
        (unifMatroid n).eRk (F : Set (Fin (n + 1))) := by
      calc (unifMatroid n).eRk (insert x (F : Set (Fin (n + 1))))
          ≤ (unifMatroid n).eRk ((unifMatroid n).closure (F : Set (Fin (n + 1)))) :=
            (unifMatroid n).eRk_mono (Set.insert_subset_iff.mpr ⟨hx,
              (unifMatroid n).subset_closure (F : Set (Fin (n + 1))) (Set.subset_univ _)⟩)
        _ = (unifMatroid n).eRk (F : Set (Fin (n + 1))) := (unifMatroid n).eRk_closure_eq _
    have h2 : (unifMatroid n).eRk (insert x (F : Set (Fin (n + 1)))) = (F.card + 1 : ℕ∞) := by
      unfold unifMatroid
      rw [← Finset.coe_insert, (Matroid.freeOn_indep (Set.subset_univ _)).eRk_eq_encard,
        Set.encard_coe_eq_coe_finsetCard, Finset.card_insert_of_notMem hxF']; simp
    have h3 : (unifMatroid n).eRk (F : Set (Fin (n + 1))) = (F.card : ℕ∞) := by
      unfold unifMatroid
      rw [(Matroid.freeOn_indep (Set.subset_univ _)).eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard]
    rw [h2, h3] at h1
    have h4 : F.card + 1 ≤ F.card := Nat.cast_le.mp (by simpa using h1)
    omega
  · exact (unifMatroid n).subset_closure (F : Set (Fin (n + 1))) (Set.subset_univ _)

lemma unifMatroid_rk {n : ℕ} (F : Finset (Fin (n + 1))) :
    rk (unifMatroid n) F = F.card := by
  unfold rk unifMatroid
  rw [(Matroid.freeOn_indep (Set.subset_univ _)).eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard]
  simp

-- Properties of eVec, alphaPL, cremPL, and linExtOnCone

lemma eVec_empty {n : ℕ} : eVec (∅ : Finset (Fin (n + 1))) = 0 := by
  funext j; simp [eVec, eVecInt]

lemma eVec_univ {n : ℕ} : eVec (Finset.univ : Finset (Fin (n + 1))) = 0 := by
  funext j; simp [eVec, eVecInt]

lemma eVec_sdiff_univ {n : ℕ} (F : Finset (Fin (n + 1))) :
    eVec (Finset.univ \ F) = - eVec F := by
  funext j
  simp only [eVec, eVecInt, Finset.mem_sdiff, Finset.mem_univ, true_and, Pi.neg_apply]
  by_cases hj : j.succ ∈ F <;> by_cases h0 : (0 : Fin (n + 1)) ∈ F <;> simp [hj, h0]

lemma eVecInt_sdiff_univ {n : ℕ} (F : Finset (Fin (n + 1))) :
    eVecInt (Finset.univ \ F) = - eVecInt F := by
  funext j
  simp only [eVecInt, Finset.mem_sdiff, Finset.mem_univ, true_and, Pi.neg_apply]
  by_cases hj : j.succ ∈ F <;> by_cases h0 : (0 : Fin (n + 1)) ∈ F <;> simp [hj, h0]

lemma alphaPL_le_zero {n : ℕ} (x : Fin n → ℝ) : alphaPL x ≤ 0 :=
  Finset.inf'_le (f := fun i : Option (Fin n) => match i with | none => 0 | some j => x j)
    (Finset.mem_univ none)

lemma alphaPL_le_coord {n : ℕ} (x : Fin n → ℝ) (j : Fin n) : alphaPL x ≤ x j :=
  Finset.inf'_le (f := fun i : Option (Fin n) => match i with | none => 0 | some j => x j)
    (Finset.mem_univ (some j))

lemma le_alphaPL_iff {n : ℕ} (x : Fin n → ℝ) (a : ℝ) :
    a ≤ alphaPL x ↔ a ≤ 0 ∧ ∀ j : Fin n, a ≤ x j := by
  constructor
  · intro h
    exact ⟨h.trans (alphaPL_le_zero x), fun j => h.trans (alphaPL_le_coord x j)⟩
  · rintro ⟨h0, hj⟩
    unfold alphaPL
    exact Finset.le_inf' _ _ (fun i _ => by cases i with | none => exact h0 | some j => exact hj j)

lemma alphaPL_eVec {n : ℕ} {F : Finset (Fin (n + 1))} (hFne : F.Nonempty)
    (hFprop : F ≠ Finset.univ) :
    alphaPL (eVec F) = if (0 : Fin (n + 1)) ∈ F then -1 else 0 := by
  by_cases h0 : (0 : Fin (n + 1)) ∈ F
  · rw [if_pos h0]
    apply le_antisymm
    · obtain ⟨a, ha⟩ : ∃ a : Fin (n + 1), a ∉ F := by
        by_contra h; push_neg at h; exact hFprop (Finset.eq_univ_iff_forall.mpr h)
      have ha0 : a ≠ 0 := fun h => ha (h ▸ h0)
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr ha0
      calc alphaPL (eVec F) ≤ eVec F j := alphaPL_le_coord _ j
        _ = -1 := by simp [eVec, eVecInt, ha, h0]
    · rw [le_alphaPL_iff]
      refine ⟨by norm_num, fun j => ?_⟩
      by_cases hj : j.succ ∈ F <;> simp [eVec, eVecInt, hj, h0]
  · rw [if_neg h0]
    apply le_antisymm
    · exact alphaPL_le_zero _
    · rw [le_alphaPL_iff]
      refine ⟨le_rfl, fun j => ?_⟩
      by_cases hj : j.succ ∈ F <;> simp [eVec, eVecInt, hj, h0]

lemma cremPL_alphaPL_eVec {n : ℕ} {F : Finset (Fin (n + 1))} (hFne : F.Nonempty)
    (hFprop : F ≠ Finset.univ) :
    cremPL alphaPL (eVec F) = if (0 : Fin (n + 1)) ∈ F then 0 else -1 := by
  unfold cremPL
  rw [← eVec_sdiff_univ]
  have hne : (Finset.univ \ F).Nonempty := by
    rw [Finset.sdiff_nonempty]; intro h; exact hFprop (Finset.Subset.antisymm (Finset.subset_univ F) h)
  have hprop : Finset.univ \ F ≠ Finset.univ := by
    intro h
    obtain ⟨a, ha⟩ := hFne
    have : a ∈ Finset.univ \ F := by rw [h]; exact Finset.mem_univ a
    exact (Finset.mem_sdiff.mp this).2 ha
  rw [alphaPL_eVec hne hprop]
  by_cases h0 : (0 : Fin (n + 1)) ∈ F <;> simp [h0]

lemma exists_linExt_alphaPL {n d : ℕ} {τ : Finset (Finset (Fin (n + 1)))}
    (hτ : IsConeChain n d τ) :
    ∃ L : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ x ∈ coneSet τ, L x = alphaPL x := by
  by_cases h0 : ∃ F ∈ τ, (0 : Fin (n + 1)) ∈ F
  · have hτne : τ.Nonempty := by obtain ⟨F, hF, _⟩ := h0; exact ⟨F, hF⟩
    -- Largest set in the chain τ
    have hmax : ∃ M ∈ τ, ∀ F ∈ τ, F ⊆ M := by
      obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image τ Finset.card hτne
      refine ⟨M, hM, fun F hF => ?_⟩
      rcases hτ.2.2 F hF M hM with hFM | hMF
      · exact hFM
      · have hle := hmax F hF
        exact (Finset.eq_of_subset_of_card_le hMF hle).symm.subset
    obtain ⟨M, hMτ, hMmax⟩ := hmax
    have h0M : (0 : Fin (n + 1)) ∈ M := by
      obtain ⟨F, hFτ, h0F⟩ := h0
      exact hMmax F hFτ h0F
    obtain ⟨a, haM⟩ : ∃ a : Fin (n + 1), a ∉ M := by
      by_contra h; push_neg at h
      exact (hτ.2.1 M hMτ).2 (Finset.eq_univ_iff_forall.mpr h)
    have ha0 : a ≠ 0 := fun h => haM (h ▸ h0M)
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr ha0
    refine ⟨LinearMap.proj j, ?_⟩
    rintro x ⟨c, hc, rfl⟩
    simp only [LinearMap.proj_apply]
    have hxj : (∑ F ∈ τ, c F • eVec F) j = - ∑ F ∈ τ, if (0 : Fin (n + 1)) ∈ F then c F else 0 := by
      rw [Finset.sum_apply, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro F hF
      have hjF : j.succ ∉ F := fun h => haM (hMmax F hF h)
      simp only [Pi.smul_apply, smul_eq_mul, eVec, eVecInt, hjF, ↓reduceIte]
      by_cases h0F : (0 : Fin (n + 1)) ∈ F <;> simp [h0F]
    apply le_antisymm
    · rw [le_alphaPL_iff]
      refine ⟨?_, fun k => ?_⟩
      · rw [hxj]
        have : 0 ≤ ∑ F ∈ τ, if (0 : Fin (n + 1)) ∈ F then c F else 0 :=
          Finset.sum_nonneg (fun F hF => by split_ifs; exact hc F hF; exact le_rfl)
        linarith
      · rw [hxj, Finset.sum_apply, ← Finset.sum_neg_distrib]
        apply Finset.sum_le_sum
        intro F hF
        simp only [Pi.smul_apply, smul_eq_mul, eVec, eVecInt]
        have hcf := hc F hF
        by_cases hk : k.succ ∈ F <;> by_cases h0F : (0 : Fin (n + 1)) ∈ F <;> simp [hk, h0F] <;> linarith
    · exact alphaPL_le_coord _ j
  · push_neg at h0
    refine ⟨0, ?_⟩
    rintro x ⟨c, hc, rfl⟩
    simp only [LinearMap.zero_apply]
    symm
    apply le_antisymm (alphaPL_le_zero _)
    rw [le_alphaPL_iff]
    refine ⟨le_rfl, fun j => ?_⟩
    rw [Finset.sum_apply]
    apply Finset.sum_nonneg
    intro F hF
    simp only [Pi.smul_apply, smul_eq_mul, eVec, eVecInt, h0 F hF, ↓reduceIte]
    have hcf := hc F hF
    by_cases hj : j.succ ∈ F <;> simp [hj] <;> linarith

lemma cremChain_isConeChain {n d : ℕ} {σ : Finset (Finset (Fin (n + 1)))}
    (hσ : IsConeChain n d σ) : IsConeChain n d (cremChain σ) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold cremChain
    rw [Finset.card_image_of_injOn]
    · exact hσ.1
    · intro A _ B _ hAB
      have h1 : Finset.univ \ (Finset.univ \ A) = A := Finset.sdiff_sdiff_eq_self (Finset.subset_univ A)
      have h2 : Finset.univ \ (Finset.univ \ B) = B := Finset.sdiff_sdiff_eq_self (Finset.subset_univ B)
      dsimp only at hAB
      rw [← h1, ← h2, hAB]
  · intro G hG
    obtain ⟨F, hFσ, rfl⟩ := Finset.mem_image.mp hG
    refine ⟨?_, ?_⟩
    · rw [Finset.sdiff_nonempty]
      intro h; exact (hσ.2.1 F hFσ).2 (Finset.Subset.antisymm (Finset.subset_univ F) h)
    · intro h
      obtain ⟨a, ha⟩ := (hσ.2.1 F hFσ).1
      have : a ∈ Finset.univ \ F := by rw [h]; exact Finset.mem_univ a
      exact (Finset.mem_sdiff.mp this).2 ha
  · intro G₁ hG₁ G₂ hG₂
    obtain ⟨F₁, hF₁, rfl⟩ := Finset.mem_image.mp hG₁
    obtain ⟨F₂, hF₂, rfl⟩ := Finset.mem_image.mp hG₂
    rcases hσ.2.2 F₁ hF₁ F₂ hF₂ with h12 | h21
    · right; exact Finset.sdiff_subset_sdiff subset_rfl h12
    · left; exact Finset.sdiff_subset_sdiff subset_rfl h21

lemma coneSet_cremChain {n : ℕ} (σ : Finset (Finset (Fin (n + 1)))) :
    coneSet (cremChain σ) = (fun x => -x) '' coneSet σ := by
  ext x
  simp only [coneSet, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨∑ F ∈ σ, c (Finset.univ \ F) • eVec F, ⟨fun F => c (Finset.univ \ F),
      fun F hF => hc _ (Finset.mem_image_of_mem _ hF), rfl⟩, ?_⟩
    rw [← Finset.sum_neg_distrib]
    unfold cremChain
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro F _; rw [eVec_sdiff_univ, smul_neg]
    · intro A _ B _ hAB
      have h1 := Finset.sdiff_sdiff_eq_self (Finset.subset_univ A)
      have h2 := Finset.sdiff_sdiff_eq_self (Finset.subset_univ B)
      dsimp only at hAB
      rw [← h1, ← h2, hAB]
  · rintro ⟨y, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨fun G => c (Finset.univ \ G), ?_, ?_⟩
    · intro G hG
      unfold cremChain at hG
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hG
      dsimp only
      rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ F)]
      exact hc F hF
    · rw [← Finset.sum_neg_distrib]
      unfold cremChain
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro F _
        dsimp only
        rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ F), eVec_sdiff_univ, smul_neg]
      · intro A _ B _ hAB
        have h1 := Finset.sdiff_sdiff_eq_self (Finset.subset_univ A)
        have h2 := Finset.sdiff_sdiff_eq_self (Finset.subset_univ B)
        dsimp only at hAB
        rw [← h1, ← h2, hAB]

lemma exists_linExt_crem_alphaPL {n d : ℕ} {τ : Finset (Finset (Fin (n + 1)))}
    (hτ : IsConeChain n d τ) :
    ∃ L : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ x ∈ coneSet τ, L x = cremPL alphaPL x := by
  obtain ⟨L, hL⟩ := exists_linExt_alphaPL (cremChain_isConeChain hτ)
  refine ⟨-L, fun x hx => ?_⟩
  simp only [LinearMap.neg_apply, cremPL]
  have hneg : -x ∈ coneSet (cremChain τ) := by
    rw [coneSet_cremChain]; exact ⟨x, hx, rfl⟩
  have h1 := hL (-x) hneg
  rw [map_neg] at h1
  exact h1

lemma eVec_mem_coneSet {n : ℕ} {σ : Finset (Finset (Fin (n + 1)))} {F : Finset (Fin (n + 1))}
    (hF : F ∈ σ) : eVec F ∈ coneSet σ := by
  refine ⟨fun G => if G = F then 1 else 0, fun G _ => by by_cases h : G = F <;> simp [h], ?_⟩
  simp [hF]

lemma linExtOnCone_eq_of_mem {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {τ : Finset (Finset (Fin (n + 1)))} (hex : ∃ L : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ x ∈ coneSet τ, L x = f x)
    {v : Fin n → ℝ} (hv : v ∈ coneSet τ) :
    linExtOnCone f τ v = f v := by
  unfold linExtOnCone
  rw [dif_pos hex]
  exact Classical.choose_spec hex v hv

lemma linExtOnCone_map_add {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {τ : Finset (Finset (Fin (n + 1)))} (hex : ∃ L : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ x ∈ coneSet τ, L x = f x)
    (u v : Fin n → ℝ) :
    linExtOnCone f τ (u + v) = linExtOnCone f τ u + linExtOnCone f τ v := by
  simp only [linExtOnCone, dif_pos hex, map_add]

lemma linExtOnCone_map_smul {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {τ : Finset (Finset (Fin (n + 1)))} (hex : ∃ L : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ x ∈ coneSet τ, L x = f x)
    (a : ℝ) (u : Fin n → ℝ) :
    linExtOnCone f τ (a • u) = a * linExtOnCone f τ u := by
  simp only [linExtOnCone, dif_pos hex, map_smul, smul_eq_mul]

lemma linExtOnCone_map_zero {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {τ : Finset (Finset (Fin (n + 1)))} (hex : ∃ L : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ x ∈ coneSet τ, L x = f x) :
    linExtOnCone f τ 0 = 0 := by
  simp only [linExtOnCone, dif_pos hex, map_zero]

-- Partition sum identity for cover flats between two flats F <= H

lemma sum_eVec_coverFlats {n : ℕ} {M : Matroid (Fin (n + 1))} (hE : M.E = Set.univ)
    {F H : Finset (Fin (n + 1))} (hF : M.IsFlat (F : Set (Fin (n + 1))))
    (hH : M.IsFlat (H : Set (Fin (n + 1)))) (hFH : F ⊆ H) (hrk : rk M F + 1 < rk M H) :
    let covers := (flats M).filter (fun G => F ⊂ G ∧ G ⊂ H ∧ rk M G = rk M F + 1)
    ∑ G ∈ covers, eVec G = ((covers.card : ℝ) - 1) • eVec F + eVec H := by
  intro covers
  have hcover_mem : ∀ x ∈ H \ F, ∃! G ∈ covers, x ∈ G := by
    intro x hx
    have hxH := (Finset.mem_sdiff.mp hx).1
    have hxF := (Finset.mem_sdiff.mp hx).2
    let G0 := closureFin M (insert x F)
    have hG0flat : M.IsFlat (G0 : Set (Fin (n + 1))) := isFlat_closureFin M _
    have hG0rk : rk M G0 = rk M F + 1 := by
      rw [rk_closureFin, rk_insert_of_notMem_flat hE hF hxF]
    have hFG0 : F ⊂ G0 := by
      refine ssubset_iff_subset_ne.mpr ⟨(Finset.subset_insert x F).trans (subset_closureFin hE _), ?_⟩
      intro heq
      have : rk M F = rk M G0 := by rw [heq]
      omega
    have hG0H : G0 ⊂ H := by
      refine ssubset_iff_subset_ne.mpr
        ⟨closureFin_subset_of_flat hH (Finset.insert_subset_iff.mpr ⟨hxH, hFH⟩), ?_⟩
      intro heq
      have : rk M G0 = rk M H := by rw [heq]
      omega
    refine ⟨G0, ⟨by simp [covers, flats, hG0flat, hFG0, hG0H, hG0rk],
      subset_closureFin hE _ (Finset.mem_insert_self x F)⟩, ?_⟩
    rintro G ⟨hGc, hxG⟩
    have hGm := Finset.mem_filter.mp hGc
    have hGflat : M.IsFlat (G : Set (Fin (n + 1))) := (Finset.mem_filter.mp hGm.1).2
    have hsub : G0 ⊆ G :=
      closureFin_subset_of_flat hGflat (Finset.insert_subset_iff.mpr ⟨hxG, hGm.2.1.subset⟩)
    exact (flat_eq_of_subset_of_rk_eq hG0flat hGflat hsub (by omega)).symm
  have hcount : ∀ a : Fin (n + 1),
      (∑ G ∈ covers, if a ∈ G then (1 : ℝ) else 0) =
      ((covers.card : ℝ) - 1) * (if a ∈ F then 1 else 0) + (if a ∈ H then 1 else 0) := by
    intro a
    by_cases haF : a ∈ F
    · have haH : a ∈ H := hFH haF
      have hall : ∀ G ∈ covers, a ∈ G := fun G hG => (Finset.mem_filter.mp hG).2.1.subset haF
      simp only [haF, haH, ↓reduceIte, mul_one]
      rw [Finset.sum_congr rfl (fun G hG => if_pos (hall G hG))]
      simp
    · by_cases haH : a ∈ H
      · obtain ⟨G0, ⟨hG0c, haG0⟩, huniq⟩ := hcover_mem a (Finset.mem_sdiff.mpr ⟨haH, haF⟩)
        simp only [haF, haH, ↓reduceIte, mul_zero, zero_add]
        rw [Finset.sum_eq_single G0]
        · simp [haG0]
        · intro G hGc hne
          rw [if_neg]
          intro haG
          exact hne (huniq G ⟨hGc, haG⟩)
        · intro hnot; exact absurd hG0c hnot
      · simp only [haF, haH, ↓reduceIte, mul_zero, add_zero]
        apply Finset.sum_eq_zero
        intro G hG
        rw [if_neg]
        intro haG
        exact haH ((Finset.mem_filter.mp hG).2.2.1.subset haG)
  funext j
  rw [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 := hcount j.succ
  have h0 := hcount 0
  have hsum_j : ∑ G ∈ covers, eVec G j =
      (∑ G ∈ covers, if j.succ ∈ G then (1 : ℝ) else 0) -
      (∑ G ∈ covers, if (0 : Fin (n + 1)) ∈ G then (1 : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro G _
    simp [eVec, eVecInt]
  rw [hsum_j, h1, h0]
  simp only [eVec, eVecInt]
  push_cast
  ring

-- Helper: inserting a flat into a chain of flats

lemma sdiff_insert_singleton {α : Type*} [DecidableEq α] {τ : Finset α} {F : α} (hF : F ∉ τ) :
    insert F τ \ τ = {F} := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | h, hnt⟩; exact rfl; exact absurd h hnt
  · rintro rfl; exact ⟨Or.inl rfl, hF⟩

lemma coneChain_insert_iff {n d : ℕ} {τ σ : Finset (Finset (Fin (n + 1)))}
    (hτ : IsConeChain n d τ) :
    (IsConeChain n (d + 1) σ ∧ τ ⊂ σ) ↔
      ∃ F : Finset (Fin (n + 1)), F ∉ τ ∧ F.Nonempty ∧ F ≠ Finset.univ ∧
        (∀ G ∈ τ, F ⊆ G ∨ G ⊆ F) ∧ σ = insert F τ := by
  constructor
  · rintro ⟨hσ, hτσ⟩
    have hcard : (σ \ τ).card = 1 := by
      rw [Finset.card_sdiff_of_subset hτσ.subset, hσ.1, hτ.1]; omega
    obtain ⟨F, hF⟩ := Finset.card_eq_one.mp hcard
    have hFmem : F ∈ σ \ τ := by rw [hF]; exact Finset.mem_singleton_self F
    have hFσ := (Finset.mem_sdiff.mp hFmem).1
    have hFτ := (Finset.mem_sdiff.mp hFmem).2
    refine ⟨F, hFτ, (hσ.2.1 F hFσ).1, (hσ.2.1 F hFσ).2,
      fun G hG => hσ.2.2 F hFσ G (hτσ.subset hG), ?_⟩
    ext X
    simp only [Finset.mem_insert]
    constructor
    · intro hX
      by_cases hXτ : X ∈ τ
      · right; exact hXτ
      · left
        have : X ∈ σ \ τ := Finset.mem_sdiff.mpr ⟨hX, hXτ⟩
        rw [hF, Finset.mem_singleton] at this
        exact this
    · rintro (rfl | hX)
      · exact hFσ
      · exact hτσ.subset hX
  · rintro ⟨F, hFτ, hFne, hFprop, hcomp, rfl⟩
    refine ⟨⟨?_, ?_, ?_⟩, Finset.ssubset_insert hFτ⟩
    · rw [Finset.card_insert_of_notMem hFτ, hτ.1]
    · intro G hG
      rcases Finset.mem_insert.mp hG with rfl | hGτ
      · exact ⟨hFne, hFprop⟩
      · exact hτ.2.1 G hGτ
    · intro G₁ hG₁ G₂ hG₂
      rcases Finset.mem_insert.mp hG₁ with rfl | h1 <;>
      rcases Finset.mem_insert.mp hG₂ with rfl | h2
      · exact Or.inl subset_rfl
      · exact hcomp G₂ h2
      · exact (hcomp G₁ h1).symm
      · exact hτ.2.2 G₁ h1 G₂ h2

-- Unified weight W(a, b) for Lemma 5.1 and Lemma 6.1

/-- Weight W(a, b) on (r - a - b)-dimensional cones of Delta_{U_n}. -/
noncomputable def unifiedWeight {n : ℕ} (M : Matroid (Fin (n + 1))) (r a b : ℕ) :
    Finset (Finset (Fin (n + 1))) → ℝ :=
  fun τ =>
    if a + b = r then
      if τ = ∅ then (muUpper M r b : ℝ) else 0
    else if IsConeChain n (r - a - b) τ ∧
        (∀ F ∈ τ, M.IsFlat (F : Set (Fin (n + 1))) ∧ b + 1 ≤ rk M F ∧ rk M F ≤ r - a) then
      if h : ∃ F ∈ τ, rk M F = b + 1 then
        (((-1 : ℤ) ^ (b + 1) * mobius M (Classical.choose h) : ℤ) : ℝ)
      else 0
    else 0

/-- Every chain of d flats with ranks in [lo, lo + d - 1] has exact ranks lo, lo+1, ..., lo+d-1,
    and a unique minimum flat of rank lo. -/
lemma chain_flat_ranks_bijective {n d lo : ℕ} {M : Matroid (Fin (n + 1))}
    {τ : Finset (Finset (Fin (n + 1)))}
    (hτ : IsConeChain n d τ)
    (hfl : ∀ F ∈ τ, M.IsFlat (F : Set (Fin (n + 1))) ∧ lo ≤ rk M F ∧ rk M F < lo + d) :
    (∀ F ∈ τ, ∀ G ∈ τ, rk M F = rk M G → F = G) ∧
    (∀ k, lo ≤ k → k < lo + d → ∃! F ∈ τ, rk M F = k) := by
  have hinj : Set.InjOn (rk M) (τ : Set (Finset (Fin (n + 1)))) := by
    intro F hF G hG hrk
    rcases hτ.2.2 F hF G hG with hFG | hGF
    · exact flat_eq_of_subset_of_rk_eq (hfl F hF).1 (hfl G hG).1 hFG hrk
    · exact (flat_eq_of_subset_of_rk_eq (hfl G hG).1 (hfl F hF).1 hGF hrk.symm).symm
  refine ⟨fun F hF G hG hrk => hinj hF hG hrk, ?_⟩
  have himg_sub : τ.image (rk M) ⊆ Finset.Ico lo (lo + d) := by
    intro k hk
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Ico.mpr ⟨(hfl F hF).2.1, (hfl F hF).2.2⟩
  have himg_card : (τ.image (rk M)).card = (Finset.Ico lo (lo + d)).card := by
    rw [Finset.card_image_of_injOn hinj, hτ.1, Nat.card_Ico]; omega
  have himg_eq : τ.image (rk M) = Finset.Ico lo (lo + d) :=
    Finset.eq_of_subset_of_card_le himg_sub (le_of_eq himg_card.symm)
  intro k hlo hhi
  have hkmem : k ∈ τ.image (rk M) := by rw [himg_eq]; exact Finset.mem_Ico.mpr ⟨hlo, hhi⟩
  obtain ⟨F, hF, hrkF⟩ := Finset.mem_image.mp hkmem
  exact ⟨F, ⟨hF, hrkF⟩, fun G ⟨hG, hrkG⟩ => hinj hG hF (hrkG.trans hrkF.symm)⟩

lemma unifiedWeight_min_eq {n r a b : ℕ} {M : Matroid (Fin (n + 1))}
    {τ : Finset (Finset (Fin (n + 1)))} (hab : a + b < r)
    (hτ : IsConeChain n (r - a - b) τ)
    (hfl : ∀ F ∈ τ, M.IsFlat (F : Set (Fin (n + 1))) ∧ b + 1 ≤ rk M F ∧ rk M F ≤ r - a)
    {F1 : Finset (Fin (n + 1))} (hF1τ : F1 ∈ τ) (hF1rk : rk M F1 = b + 1) :
    unifiedWeight M r a b τ = (((-1 : ℤ) ^ (b + 1) * mobius M F1 : ℤ) : ℝ) := by
  unfold unifiedWeight
  have hne_ab : a + b ≠ r := by omega
  have hex : ∃ F ∈ τ, rk M F = b + 1 := ⟨F1, hF1τ, hF1rk⟩
  rw [if_neg hne_ab, if_pos ⟨hτ, hfl⟩, dif_pos hex]
  have hspec := Classical.choose_spec hex
  have hbij := chain_flat_ranks_bijective hτ
    (fun F hF => ⟨(hfl F hF).1, (hfl F hF).2.1, by have := (hfl F hF).2.2; omega⟩)
  have heq : Classical.choose hex = F1 := hbij.1 _ hspec.1 F1 hF1τ (hspec.2.trans hF1rk.symm)
  rw [heq]

lemma unifiedWeight_zero_zero {n r : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r) :
    unifiedWeight M r 0 0 = (fun σ => (bergmanWeight M r σ : ℝ)) := by
  funext σ
  by_cases hr0 : r = 0
  · subst hr0
    unfold unifiedWeight bergmanWeight IsTopCone
    simp only [add_zero, ↓reduceIte]
    by_cases hσ : σ = ∅
    · subst hσ
      have hmu0 : muUpper M 0 0 = 1 := by
        rw [muUpper_eq_sumMobiusNoElem hM 0 le_rfl]
        unfold sumMobiusNoElem
        have hfilt : (flats M).filter (fun F => (0 : Fin (n + 1)) ∉ F ∧ rk M F = 0) = {∅} := by
          ext F
          simp only [Finset.mem_filter, Finset.mem_singleton, flats, Finset.mem_univ, true_and]
          constructor
          · intro ⟨hF, _, hrk⟩; exact flat_eq_empty_of_rk_zero hM hF hrk
          · rintro rfl; exact ⟨isFlat_empty hM, by simp, rk_empty M⟩
        rw [hfilt, Finset.sum_singleton]; unfold mobius; simp
      have hchain0 : IsConeChain n 0 ∅ := ⟨rfl, by simp, by simp⟩
      simp [hmu0, hchain0]
    · have hnot : ¬ IsConeChain n 0 σ := fun h => hσ (Finset.card_eq_zero.mp h.1)
      simp [hσ, hnot]
  · have hr1 : 0 < r := Nat.pos_of_ne_zero hr0
    by_cases htop : IsTopCone M r σ
    · have hfl : ∀ F ∈ σ, M.IsFlat (F : Set (Fin (n + 1))) ∧ 1 ≤ rk M F ∧ rk M F ≤ r := by
        intro F hF
        have hFflat := htop.2 F hF
        have hFne := (htop.1.2.1 F hF).1
        have hFprop := (htop.1.2.1 F hF).2
        have hgt0 : 0 < rk M F := by
          by_contra h; push_neg at h
          exact hFne.ne_empty (flat_eq_empty_of_rk_zero hM hFflat (Nat.le_zero.mp h))
        have hltr : rk M F < r + 1 := by
          have hle := rk_le_rank hM F
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact hlt
          · exact absurd (flat_eq_univ_of_rk_eq hM hFflat heq) hFprop
        exact ⟨hFflat, hgt0, by omega⟩
      have hbij := chain_flat_ranks_bijective htop.1 (lo := 1)
        (fun F hF => ⟨(hfl F hF).1, (hfl F hF).2.1, by have := (hfl F hF).2.2; omega⟩)
      obtain ⟨F1, ⟨hF1σ, hF1rk⟩, _⟩ := hbij.2 1 le_rfl (by omega)
      rw [unifiedWeight_min_eq (a := 0) (b := 0) hr1 (by simpa using htop.1)
        (by simpa using hfl) hF1σ hF1rk]
      obtain ⟨x, rfl⟩ := flat_eq_singleton_of_rk_one hM (hfl F1 hF1σ).1 hF1rk
      have hmob : mobius M {x} = -1 := by
        rw [mobius_eq_neg_sum M (Finset.singleton_ne_empty x)]
        have hfilt : (flats M).filter (fun G => G ⊂ {x}) = {∅} := by
          ext G
          simp only [Finset.mem_filter, Finset.mem_singleton, flats, Finset.mem_univ, true_and]
          constructor
          · intro ⟨_, hss⟩
            exact Finset.subset_singleton_iff.mp hss.subset |>.resolve_right hss.ne
          · rintro rfl
            exact ⟨isFlat_empty hM, Finset.empty_ssubset.mpr (Finset.singleton_nonempty x)⟩
        rw [hfilt, Finset.sum_singleton]; unfold mobius; simp
      rw [hmob]
      simp [bergmanWeight, htop]
    · unfold unifiedWeight bergmanWeight
      rw [if_neg (by omega), if_neg, if_neg htop]
      · simp
      · rintro ⟨hch, hfl⟩
        exact htop ⟨by simpa using hch, fun F hF => (hfl F hF).1⟩

lemma unifiedWeight_trunc {n r a : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r)
    (ha : a ≤ r) :
    unifiedWeight M r a 0 = (fun σ => (bergmanWeight (truncMatroid M (r - a)) (r - a) σ : ℝ)) := by
  funext σ
  by_cases har : a = r
  · subst har
    unfold unifiedWeight bergmanWeight IsTopCone
    simp only [add_zero, Nat.sub_self, ↓reduceIte]
    by_cases hσ : σ = ∅
    · subst hσ
      have hmu0 : muUpper M a 0 = 1 := by
        rw [muUpper_eq_sumMobiusNoElem hM 0 (Nat.zero_le a)]
        unfold sumMobiusNoElem
        have hfilt : (flats M).filter (fun F => (0 : Fin (n + 1)) ∉ F ∧ rk M F = 0) = {∅} := by
          ext F
          simp only [Finset.mem_filter, Finset.mem_singleton, flats, Finset.mem_univ, true_and]
          constructor
          · intro ⟨hF, _, hrk⟩; exact flat_eq_empty_of_rk_zero hM hF hrk
          · rintro rfl; exact ⟨isFlat_empty hM, by simp, rk_empty M⟩
        rw [hfilt, Finset.sum_singleton]; unfold mobius; simp
      have hchain0 : IsConeChain n 0 ∅ := ⟨rfl, by simp, by simp⟩
      simp [hmu0, hchain0]
    · have hnot : ¬ IsConeChain n 0 σ := fun h => hσ (Finset.card_eq_zero.mp h.1)
      simp [hσ, hnot]
  · have halt : a < r := lt_of_le_of_ne ha har
    by_cases htop : IsTopCone (truncMatroid M (r - a)) (r - a) σ
    · have hfl : ∀ F ∈ σ, M.IsFlat (F : Set (Fin (n + 1))) ∧ 1 ≤ rk M F ∧ rk M F ≤ r - a := by
        intro F hF
        have hFtr := htop.2 F hF
        rw [truncMatroid_isFlat_iff hM (Nat.sub_le r a)] at hFtr
        have hFne := (htop.1.2.1 F hF).1
        have hFprop := (htop.1.2.1 F hF).2
        rcases hFtr with rfl | ⟨hFflat, hFle⟩
        · exact absurd rfl hFprop
        · have hgt0 : 0 < rk M F := by
            by_contra h; push_neg at h
            exact hFne.ne_empty (flat_eq_empty_of_rk_zero hM hFflat (Nat.le_zero.mp h))
          exact ⟨hFflat, hgt0, hFle⟩
      have hbij := chain_flat_ranks_bijective htop.1 (lo := 1)
        (fun F hF => ⟨(hfl F hF).1, (hfl F hF).2.1, by have := (hfl F hF).2.2; omega⟩)
      obtain ⟨F1, ⟨hF1σ, hF1rk⟩, _⟩ := hbij.2 1 le_rfl (by omega)
      rw [unifiedWeight_min_eq (a := a) (b := 0) (by omega) (by simpa using htop.1)
        (by simpa using hfl) hF1σ hF1rk]
      obtain ⟨x, rfl⟩ := flat_eq_singleton_of_rk_one hM (hfl F1 hF1σ).1 hF1rk
      have hmob : mobius M {x} = -1 := by
        rw [mobius_eq_neg_sum M (Finset.singleton_ne_empty x)]
        have hfilt : (flats M).filter (fun G => G ⊂ {x}) = {∅} := by
          ext G
          simp only [Finset.mem_filter, Finset.mem_singleton, flats, Finset.mem_univ, true_and]
          constructor
          · intro ⟨_, hss⟩
            exact Finset.subset_singleton_iff.mp hss.subset |>.resolve_right hss.ne
          · rintro rfl
            exact ⟨isFlat_empty hM, Finset.empty_ssubset.mpr (Finset.singleton_nonempty x)⟩
        rw [hfilt, Finset.sum_singleton]; unfold mobius; simp
      rw [hmob]
      simp [bergmanWeight, htop]
    · unfold unifiedWeight bergmanWeight
      rw [if_neg (by omega), if_neg, if_neg htop]
      · simp
      · rintro ⟨hch, hfl⟩
        apply htop
        refine ⟨by simpa using hch, fun F hF => ?_⟩
        rw [truncMatroid_isFlat_iff hM (Nat.sub_le r a)]
        right
        exact ⟨(hfl F hF).1, (hfl F hF).2.2⟩

/-- Core structural classification of (d - 1)-chains tau inside the support boundary of W(a, b). -/
lemma unifiedWeight_step_common {n r a b : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r)
    (hab : a + b < r)
    (f : (Fin n → ℝ) → ℝ)
    (hf_ext : ∀ (d : ℕ) (τ : Finset (Finset (Fin (n + 1)))), IsConeChain n d τ →
      ∃ L : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ x ∈ coneSet τ, L x = f x)
    (τ : Finset (Finset (Fin (n + 1)))) (hτ : IsConeChain n (r - a - b - 1) τ) :
    let d := r - a - b - 1
    (¬ ∀ F ∈ τ, M.IsFlat (F : Set (Fin (n + 1))) ∧ b + 1 ≤ rk M F ∧ rk M F ≤ r - a) →
    cupPL d f (unifiedWeight M r a b) τ = 0 := by
  intro d hnot
  unfold cupPL
  rw [if_pos hτ]
  have hzero_term : ∀ σ ∈ Finset.univ.filter (fun σ => IsConeChain n (d + 1) σ ∧ τ ⊂ σ),
      unifiedWeight M r a b σ = 0 := by
    intro σ hσ
    have hσm := (Finset.mem_filter.mp hσ).2
    unfold unifiedWeight
    rw [if_neg (by omega), if_neg]
    rintro ⟨_, hfl⟩
    exact hnot (fun F hF => hfl F (hσm.2.subset hF))
  have h1 : ∑ σ ∈ Finset.univ.filter (fun σ => IsConeChain n (d + 1) σ ∧ τ ⊂ σ),
      unifiedWeight M r a b σ * linExtOnCone f σ (∑ F ∈ σ \ τ, eVec F) = 0 :=
    Finset.sum_eq_zero (fun σ hσ => by rw [hzero_term σ hσ, zero_mul])
  have h2 : ∑ σ ∈ Finset.univ.filter (fun σ => IsConeChain n (d + 1) σ ∧ τ ⊂ σ),
      unifiedWeight M r a b σ • (∑ F ∈ σ \ τ, eVec F) = 0 :=
    Finset.sum_eq_zero (fun σ hσ => by rw [hzero_term σ hσ, zero_smul])
  rw [h1, h2, linExtOnCone_map_zero (hf_ext d τ hτ)]; ring

/-- When tau has d flats with ranks in [b+1, r-a] missing a unique rank g in [b+1, r-a],
    characterize all insertions F giving nonzero unifiedWeight M r a b (insert F tau). -/
lemma unifiedWeight_missing_rank {n r a b : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r)
    (hab : a + b < r)
    {τ : Finset (Finset (Fin (n + 1)))} (hτ : IsConeChain n (r - a - b - 1) τ)
    (hfl : ∀ F ∈ τ, M.IsFlat (F : Set (Fin (n + 1))) ∧ b + 1 ≤ rk M F ∧ rk M F ≤ r - a) :
    ∃! g : ℕ, b + 1 ≤ g ∧ g ≤ r - a ∧ ∀ F ∈ τ, rk M F ≠ g := by
  have hinj : Set.InjOn (rk M) (τ : Set (Finset (Fin (n + 1)))) := by
    intro F hF G hG hrk
    rcases hτ.2.2 F hF G hG with hFG | hGF
    · exact flat_eq_of_subset_of_rk_eq (hfl F hF).1 (hfl G hG).1 hFG hrk
    · exact (flat_eq_of_subset_of_rk_eq (hfl G hG).1 (hfl F hF).1 hGF hrk.symm).symm
  let I := Finset.Icc (b + 1) (r - a)
  have hsub : τ.image (rk M) ⊆ I := by
    intro k hk
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr ⟨(hfl F hF).2.1, (hfl F hF).2.2⟩
  have hcard : (I \ τ.image (rk M)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injOn hinj, hτ.1, Nat.card_Icc]
    omega
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hcard
  have hgmem : g ∈ I \ τ.image (rk M) := by rw [hg]; exact Finset.mem_singleton_self g
  have hgI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hgmem).1
  have hgnot := (Finset.mem_sdiff.mp hgmem).2
  refine ⟨g, ⟨hgI.1, hgI.2, fun F hF heq => hgnot (Finset.mem_image.mpr ⟨F, hF, heq⟩)⟩, ?_⟩
  rintro g' ⟨hg'1, hg'2, hg'not⟩
  have hg'mem : g' ∈ I \ τ.image (rk M) := by
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_Icc.mpr ⟨hg'1, hg'2⟩, ?_⟩
    intro h; obtain ⟨F, hF, hFeq⟩ := Finset.mem_image.mp h; exact hg'not F hF hFeq
  rw [hg, Finset.mem_singleton] at hg'mem
  exact hg'mem

/-- Helper 1: Weisner vector sum over rank-(rk H - 1) flats below a flat H. -/
lemma sum_mobius_eVec_covers_below {n r : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r)
    {H : Finset (Fin (n + 1))} (hH : M.IsFlat (H : Set (Fin (n + 1)))) :
    let below := (flats M).filter (fun G => G ⊂ H ∧ rk M G + 1 = rk M H)
    ∑ G ∈ below, (mobius M G : ℝ) • eVec G =
      (((∑ G ∈ below, mobius M G) + mobius M H : ℤ) : ℝ) • eVec H := by
  intro below
  have hcount : ∀ a : Fin (n + 1),
      (∑ G ∈ below, if a ∈ G then (mobius M G : ℝ) else 0) =
      (((∑ G ∈ below, mobius M G) + mobius M H : ℤ) : ℝ) * (if a ∈ H then 1 else 0) := by
    intro a
    by_cases haH : a ∈ H
    · rw [if_pos haH, mul_one]
      have hweis := weisner hM hH haH
      have hsplit : ∑ G ∈ below, mobius M G =
          (∑ G ∈ below.filter (fun G => a ∈ G), mobius M G) +
          (∑ G ∈ below.filter (fun G => a ∉ G), mobius M G) := by
        rw [Finset.sum_filter_add_sum_filter_not]
      have hfilt_eq : below.filter (fun G => a ∉ G) =
          (flats M).filter (fun G => a ∉ G ∧ G ⊂ H ∧ rk M G + 1 = rk M H) := by
        ext G; simp only [below, Finset.mem_filter]; tauto
      rw [hfilt_eq] at hsplit
      have hsum_in : ∑ G ∈ below.filter (fun G => a ∈ G), mobius M G =
          (∑ G ∈ below, mobius M G) + mobius M H := by linarith
      have hsum_ite : ∑ G ∈ below, (if a ∈ G then (mobius M G : ℝ) else 0) =
          ((∑ G ∈ below.filter (fun G => a ∈ G), mobius M G : ℤ) : ℝ) := by
        conv_rhs => rw [Finset.sum_filter, Int.cast_sum]
        apply Finset.sum_congr rfl; intro G _; split_ifs <;> simp
      rw [hsum_ite, hsum_in]
    · rw [if_neg haH, mul_zero]
      apply Finset.sum_eq_zero
      intro G hG
      rw [if_neg]
      intro haG
      exact haH ((Finset.mem_filter.mp hG).2.1.subset haG)
  funext j
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsum_j : ∑ G ∈ below, ((mobius M G : ℝ) • eVec G) j =
      (∑ G ∈ below, if j.succ ∈ G then (mobius M G : ℝ) else 0) -
      (∑ G ∈ below, if (0 : Fin (n + 1)) ∈ G then (mobius M G : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro G _
    simp only [Pi.smul_apply, smul_eq_mul, eVec, eVecInt]
    by_cases hj : j.succ ∈ G <;> by_cases h0 : (0 : Fin (n + 1)) ∈ G <;> simp [hj, h0]
  rw [hsum_j, hcount j.succ, hcount 0]
  simp only [eVec, eVecInt]
  push_cast
  ring

/-- Helper 2: Balancing at the origin: weighted sum of eVec over rank-(b+1) flats is 0. -/
lemma sum_mobius_eVec_rank {n r b : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r)
    (hb : b ≤ r) :
    ∑ G ∈ (flats M).filter (fun G => rk M G = b + 1),
      (((-1 : ℤ) ^ (b + 1) * mobius M G : ℤ) : ℝ) • eVec G = 0 := by
  funext j
  rw [Finset.sum_apply, Pi.zero_apply]
  have hsum_j : ∑ G ∈ (flats M).filter (fun G => rk M G = b + 1),
      ((((-1 : ℤ) ^ (b + 1) * mobius M G : ℤ) : ℝ) • eVec G) j =
      (((-1 : ℤ) ^ (b + 1) * sumMobiusWithElem M j.succ (b + 1) : ℤ) : ℝ) -
      (((-1 : ℤ) ^ (b + 1) * sumMobiusWithElem M 0 (b + 1) : ℤ) : ℝ) := by
    unfold sumMobiusWithElem
    have h1 : ∀ y : Fin (n + 1),
        (((-1 : ℤ) ^ (b + 1) * ∑ F ∈ (flats M).filter (fun F => y ∈ F ∧ rk M F = b + 1), mobius M F : ℤ) : ℝ) =
        ∑ G ∈ (flats M).filter (fun G => rk M G = b + 1),
          if y ∈ G then (((-1 : ℤ) ^ (b + 1) * mobius M G : ℤ) : ℝ) else 0 := by
      intro y
      rw [Finset.mul_sum, Int.cast_sum, ← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext G; simp only [Finset.mem_filter]; tauto
    rw [h1 j.succ, h1 0, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro G _
    simp only [Pi.smul_apply, smul_eq_mul, eVec, eVecInt]
    by_cases hj : j.succ ∈ G <;> by_cases h0 : (0 : Fin (n + 1)) ∈ G <;> simp [hj, h0]
  rw [hsum_j, ← muUpper_eq_sumMobiusWithElem hM j.succ hb,
    ← muUpper_eq_sumMobiusWithElem hM 0 hb, sub_self]

/-- Helper 3: Rewriting cupPL via a set Gset of insertable flats. -/
lemma cupPL_eval_insert {n d : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_ext : ∀ (k : ℕ) (σ : Finset (Finset (Fin (n + 1)))), IsConeChain n k σ →
      ∃ L : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ x ∈ coneSet σ, L x = f x)
    (c : Finset (Finset (Fin (n + 1))) → ℝ)
    {τ : Finset (Finset (Fin (n + 1)))} (hτ : IsConeChain n d τ)
    (Gset : Finset (Finset (Fin (n + 1))))
    (hGvalid : ∀ G ∈ Gset, G ∉ τ ∧ G.Nonempty ∧ G ≠ Finset.univ ∧ ∀ F ∈ τ, G ⊆ F ∨ F ⊆ G)
    (hsupp : ∀ σ, IsConeChain n (d + 1) σ → τ ⊂ σ →
      (∀ G ∈ Gset, σ ≠ insert G τ) → c σ = 0) :
    cupPL d f c τ =
      - (∑ G ∈ Gset, c (insert G τ) * f (eVec G)) +
        linExtOnCone f τ (∑ G ∈ Gset, c (insert G τ) • eVec G) := by
  unfold cupPL
  rw [if_pos hτ]
  let ext := Finset.univ.filter (fun σ => IsConeChain n (d + 1) σ ∧ τ ⊂ σ)
  let img := Gset.image (fun G => insert G τ)
  have himg_sub : img ⊆ ext := by
    intro σ hσ
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hσ
    obtain ⟨hGτ, hGne, hGprop, hcomp⟩ := hGvalid G hG
    simp only [ext, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (coneChain_insert_iff hτ).mpr ⟨G, hGτ, hGne, hGprop, hcomp, rfl⟩
  have hinj : Set.InjOn (fun G => insert G τ) (Gset : Set (Finset (Fin (n + 1)))) := by
    intro G₁ hG₁ G₂ hG₂ heq
    dsimp only at heq
    have h1 := sdiff_insert_singleton (hGvalid G₁ hG₁).1
    have h2 := sdiff_insert_singleton (hGvalid G₂ hG₂).1
    have hs : ({G₁} : Finset (Finset (Fin (n + 1)))) = {G₂} := by rw [← h1, ← h2, heq]
    exact Finset.singleton_injective hs
  have hsum1 : ∑ σ ∈ ext, c σ * linExtOnCone f σ (∑ F ∈ σ \ τ, eVec F) =
      ∑ G ∈ Gset, c (insert G τ) * f (eVec G) := by
    rw [← Finset.sum_subset himg_sub]
    · rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro G hG
      obtain ⟨hGτ, hGne, hGprop, hcomp⟩ := hGvalid G hG
      have hch : IsConeChain n (d + 1) (insert G τ) :=
        ((coneChain_insert_iff hτ).mpr ⟨G, hGτ, hGne, hGprop, hcomp, rfl⟩).1
      rw [sdiff_insert_singleton hGτ, Finset.sum_singleton,
        linExtOnCone_eq_of_mem (hf_ext (d + 1) _ hch) (eVec_mem_coneSet (Finset.mem_insert_self G τ))]
    · intro σ hσ hnot
      have hσm := (Finset.mem_filter.mp hσ).2
      have hc0 := hsupp σ hσm.1 hσm.2 (fun G hG heq => hnot (Finset.mem_image.mpr ⟨G, hG, heq.symm⟩))
      rw [hc0, zero_mul]
  have hsum2 : ∑ σ ∈ ext, c σ • (∑ F ∈ σ \ τ, eVec F) =
      ∑ G ∈ Gset, c (insert G τ) • eVec G := by
    rw [← Finset.sum_subset himg_sub]
    · rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro G hG
      rw [sdiff_insert_singleton (hGvalid G hG).1, Finset.sum_singleton]
    · intro σ hσ hnot
      have hσm := (Finset.mem_filter.mp hσ).2
      have hc0 := hsupp σ hσm.1 hσm.2 (fun G hG heq => hnot (Finset.mem_image.mpr ⟨G, hG, heq.symm⟩))
      rw [hc0, zero_smul]
  rw [hsum1, hsum2]

/-- Helper 4: In a chain tau of flats with ranks in [b+1, r-a] missing unique rank g,
    insertion of G produces a valid chain with ranks in [b+1, r-a] iff G is a flat of rank g
    between the adjacent flats of tau (with empty below and univ above). -/
lemma insert_valid_between {n r a b g : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r)
    (hab : a + b < r)
    {τ : Finset (Finset (Fin (n + 1)))} (hτ : IsConeChain n (r - a - b - 1) τ)
    (hfl : ∀ F ∈ τ, M.IsFlat (F : Set (Fin (n + 1))) ∧ b + 1 ≤ rk M F ∧ rk M F ≤ r - a)
    (hg1 : b + 1 ≤ g) (hg2 : g ≤ r - a) (hgnot : ∀ F ∈ τ, rk M F ≠ g)
    {Flo Fhi : Finset (Fin (n + 1))}
    (hFlo_rk : (Flo ∈ τ ∧ rk M Flo + 1 = g) ∨ (g = b + 1 ∧ Flo = ∅))
    (hFhi_rk : (Fhi ∈ τ ∧ g + 1 = rk M Fhi) ∨ (g = r - a ∧ Fhi = Finset.univ))
    (hFlo_char : ∀ F ∈ τ, rk M F < g → F ⊆ Flo)
    (hFhi_char : ∀ F ∈ τ, g < rk M F → Fhi ⊆ F) :
    let Gset := (flats M).filter (fun G => Flo ⊂ G ∧ G ⊂ Fhi ∧ rk M G = g)
    (∀ G ∈ Gset, G ∉ τ ∧ G.Nonempty ∧ G ≠ Finset.univ ∧ ∀ F ∈ τ, G ⊆ F ∨ F ⊆ G) ∧
    (∀ σ, IsConeChain n (r - a - b) σ → τ ⊂ σ →
      (∀ G ∈ Gset, σ ≠ insert G τ) → unifiedWeight M r a b σ = 0) := by
  intro Gset
  constructor
  · intro G hG
    have hGm := Finset.mem_filter.mp hG
    have hGrk : rk M G = g := hGm.2.2.2
    refine ⟨fun hGτ => hgnot G hGτ hGrk, ?_, ?_, ?_⟩
    · by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; subst h
      rw [rk_empty] at hGrk; omega
    · intro h; subst h; rw [rk_univ hM] at hGrk; omega
    · intro F hF
      have hFrk_ne : rk M F ≠ g := hgnot F hF
      rcases lt_or_gt_of_ne hFrk_ne with hlt | hgt
      · right; exact (hFlo_char F hF hlt).trans hGm.2.1.subset
      · left; exact hGm.2.2.1.subset.trans (hFhi_char F hF hgt)
  · intro σ hσ hτσ hnot
    unfold unifiedWeight
    rw [if_neg (by omega), if_neg]
    rintro ⟨_, hflσ⟩
    obtain ⟨G, hGτ, hGne, hGprop, hcomp, rfl⟩ :=
      (coneChain_insert_iff hτ).mp ⟨by convert hσ using 1; omega, hτσ⟩
    have hGfl := hflσ G (Finset.mem_insert_self G τ)
    have hGrk : rk M G = g := by
      have hinj : Set.InjOn (rk M) ((insert G τ : Finset (Finset (Fin (n + 1)))) : Set _) := by
        intro A hA B hB hrk
        rcases hσ.2.2 A hA B hB with hAB | hBA
        · exact flat_eq_of_subset_of_rk_eq (hflσ A hA).1 (hflσ B hB).1 hAB hrk
        · exact (flat_eq_of_subset_of_rk_eq (hflσ B hB).1 (hflσ A hA).1 hBA hrk.symm).symm
      by_contra hne
      have hexF : ∃ F ∈ τ, rk M F = rk M G := by
        by_contra hno; push_neg at hno
        obtain ⟨g0, _, hguniq⟩ := unifiedWeight_missing_rank hM hab hτ hfl
        have h1 : g = g0 := hguniq g ⟨hg1, hg2, hgnot⟩
        have h2 : rk M G = g0 := hguniq (rk M G) ⟨hGfl.2.1, hGfl.2.2, hno⟩
        exact hne (h2.trans h1.symm)
      obtain ⟨F, hFτ, hFrk⟩ := hexF
      have hGF : G = F := hinj (Finset.mem_insert_self G τ) (Finset.mem_insert_of_mem hFτ) hFrk.symm
      exact hGτ (hGF ▸ hFτ)
    have hFlo_sub : Flo ⊂ G := by
      rcases hFlo_rk with ⟨hFlo_in, hFlo_r⟩ | ⟨_, rfl⟩
      · rcases hcomp Flo hFlo_in with hGFlo | hFloG
        · exfalso; have := rk_mono M hGFlo; omega
        · exact ssubset_iff_subset_ne.mpr ⟨hFloG, fun heq => by subst heq; omega⟩
      · exact Finset.empty_ssubset.mpr hGne
    have hFhi_sub : G ⊂ Fhi := by
      rcases hFhi_rk with ⟨hFhi_in, hFhi_r⟩ | ⟨_, rfl⟩
      · rcases hcomp Fhi hFhi_in with hGFhi | hFhiG
        · exact ssubset_iff_subset_ne.mpr ⟨hGFhi, fun heq => by subst heq; omega⟩
        · exfalso; have := rk_mono M hFhiG; omega
      · exact Finset.ssubset_univ_iff.mpr hGprop
    exact hnot G (by simp [Gset, flats, hGfl.1, hFlo_sub, hFhi_sub, hGrk]) rfl

/-- Helper 5: Existence of adjacent flats in a chain tau missing rank g. -/
lemma chain_adj_flat {n r a b g k : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r)
    (hab : a + b < r)
    {τ : Finset (Finset (Fin (n + 1)))} (hτ : IsConeChain n (r - a - b - 1) τ)
    (hfl : ∀ F ∈ τ, M.IsFlat (F : Set (Fin (n + 1))) ∧ b + 1 ≤ rk M F ∧ rk M F ≤ r - a)
    (hg1 : b + 1 ≤ g) (hg2 : g ≤ r - a) (hgnot : ∀ F ∈ τ, rk M F ≠ g)
    (hk1 : b + 1 ≤ k) (hk2 : k ≤ r - a) (hkg : k ≠ g) :
    ∃ F0 ∈ τ, rk M F0 = k ∧
      (∀ F ∈ τ, rk M F ≤ k → F ⊆ F0) ∧
      (∀ F ∈ τ, k ≤ rk M F → F0 ⊆ F) := by
  have hex : ∃ F0 ∈ τ, rk M F0 = k := by
    by_contra hno; push_neg at hno
    obtain ⟨g0, _, hguniq⟩ := unifiedWeight_missing_rank hM hab hτ hfl
    exact hkg ((hguniq k ⟨hk1, hk2, hno⟩).trans (hguniq g ⟨hg1, hg2, hgnot⟩).symm)
  obtain ⟨F0, hF0τ, hF0rk⟩ := hex
  refine ⟨F0, hF0τ, hF0rk, ?_, ?_⟩
  · intro F hF hle
    rcases hτ.2.2 F hF F0 hF0τ with hFF0 | hF0F
    · exact hFF0
    · exact (flat_eq_of_subset_of_rk_eq (hfl F0 hF0τ).1 (hfl F hF).1 hF0F
        (le_antisymm (rk_mono M hF0F) (by omega))).symm.subset
  · intro F hF hge
    rcases hτ.2.2 F0 hF0τ F hF with hF0F | hFF0
    · exact hF0F
    · exact (flat_eq_of_subset_of_rk_eq (hfl F hF).1 (hfl F0 hF0τ).1 hFF0
        (le_antisymm (rk_mono M hFF0) (by omega))).symm.subset

/-- Helper 6: Constant-weight evaluation of alphaPL / cremPL alphaPL on coverFlats between Flo and Fhi. -/
lemma coverFlats_eval_alpha {n d : ℕ} {M : Matroid (Fin (n + 1))} (hE : M.E = Set.univ)
    {Flo Fhi : Finset (Fin (n + 1))} (hFlo : M.IsFlat (Flo : Set (Fin (n + 1))))
    (hFhi : M.IsFlat (Fhi : Set (Fin (n + 1)))) (hsub : Flo ⊆ Fhi) (hrk : rk M Flo + 1 < rk M Fhi)
    (hFlo_ne : Flo.Nonempty) (hFlo_prop : Flo ≠ Finset.univ)
    {τ : Finset (Finset (Fin (n + 1)))} (hτ : IsConeChain n d τ)
    (hFlo_mem : Flo ∈ τ)
    (hFhi_mem : Fhi ∈ τ ∨ Fhi = Finset.univ) :
    let covers := (flats M).filter (fun G => Flo ⊂ G ∧ G ⊂ Fhi ∧ rk M G = rk M Flo + 1)
    (- ∑ G ∈ covers, alphaPL (eVec G)) + linExtOnCone alphaPL τ (∑ G ∈ covers, eVec G) =
      if Fhi = Finset.univ then 1 else 0 := by
  intro covers
  have hvec := sum_eVec_coverFlats hE hFlo hFhi hsub hrk
  have hex := exists_linExt_alphaPL hτ
  rw [hvec, linExtOnCone_map_add hex, linExtOnCone_map_smul hex,
    linExtOnCone_eq_of_mem hex (eVec_mem_coneSet hFlo_mem), alphaPL_eVec hFlo_ne hFlo_prop]
  have hFhi_term : linExtOnCone alphaPL τ (eVec Fhi) =
      if Fhi = Finset.univ then 0 else if (0 : Fin (n + 1)) ∈ Fhi then -1 else 0 := by
    rcases hFhi_mem with hmem | rfl
    · have hne : Fhi ≠ Finset.univ := (hτ.2.1 Fhi hmem).2
      rw [if_neg hne, linExtOnCone_eq_of_mem hex (eVec_mem_coneSet hmem),
        alphaPL_eVec (hτ.2.1 Fhi hmem).1 hne]
    · rw [if_pos rfl, eVec_univ, linExtOnCone_map_zero hex]
  rw [hFhi_term]
  have hsum_alpha : ∑ G ∈ covers, alphaPL (eVec G) =
      if (0 : Fin (n + 1)) ∈ Flo then -(covers.card : ℝ)
      else if (0 : Fin (n + 1)) ∈ Fhi then -1
      else 0 := by
    have hstep : ∑ G ∈ covers, alphaPL (eVec G) =
        - ∑ G ∈ covers, if (0 : Fin (n + 1)) ∈ G then (1 : ℝ) else 0 := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro G hG
      have hGm := Finset.mem_filter.mp hG
      have hGne : G.Nonempty := hFlo_ne.mono hGm.2.1.subset
      have hGprop : G ≠ Finset.univ := fun h =>
        (h ▸ hGm.2.2.1).ne (Finset.Subset.antisymm (Finset.subset_univ Fhi) (h ▸ hGm.2.2.1).subset).symm
      rw [alphaPL_eVec hGne hGprop]
      split_ifs <;> ring
    rw [hstep]
    by_cases h0lo : (0 : Fin (n + 1)) ∈ Flo
    · rw [if_pos h0lo]
      have hall : ∀ G ∈ covers, (0 : Fin (n + 1)) ∈ G := fun G hG => (Finset.mem_filter.mp hG).2.1.subset h0lo
      rw [Finset.sum_congr rfl (fun G hG => if_pos (hall G hG))]; simp
    · rw [if_neg h0lo]
      by_cases h0hi : (0 : Fin (n + 1)) ∈ Fhi
      · rw [if_pos h0hi]
        let G0 := closureFin M (insert 0 Flo)
        have hG0c : G0 ∈ covers := by
          simp only [covers, Finset.mem_filter, flats, Finset.mem_univ, true_and]
          refine ⟨isFlat_closureFin M _, ?_, ?_, ?_⟩
          · refine ssubset_iff_subset_ne.mpr ⟨(Finset.subset_insert 0 Flo).trans (subset_closureFin hE _), fun heq => ?_⟩
            have : rk M Flo = rk M G0 := by rw [heq]
            rw [rk_closureFin, rk_insert_of_notMem_flat hE hFlo h0lo] at this; omega
          · refine ssubset_iff_subset_ne.mpr ⟨closureFin_subset_of_flat hFhi (Finset.insert_subset_iff.mpr ⟨h0hi, hsub⟩), fun heq => ?_⟩
            have : rk M G0 = rk M Fhi := by rw [heq]
            rw [rk_closureFin, rk_insert_of_notMem_flat hE hFlo h0lo] at this; omega
          · rw [rk_closureFin, rk_insert_of_notMem_flat hE hFlo h0lo]
        have h0G0 : (0 : Fin (n + 1)) ∈ G0 := subset_closureFin hE _ (Finset.mem_insert_self 0 Flo)
        rw [Finset.sum_eq_single G0]
        · simp [h0G0]
        · intro G hGc hne
          rw [if_neg]
          intro h0G
          have hGm := Finset.mem_filter.mp hGc
          have hGflat : M.IsFlat (G : Set (Fin (n + 1))) := (Finset.mem_filter.mp hGm.1).2
          have hsub0 : G0 ⊆ G := closureFin_subset_of_flat hGflat (Finset.insert_subset_iff.mpr ⟨h0G, hGm.2.1.subset⟩)
          have hrk0 : rk M G0 = rk M G := by rw [rk_closureFin, rk_insert_of_notMem_flat hE hFlo h0lo, hGm.2.2.2]
          exact hne (flat_eq_of_subset_of_rk_eq (isFlat_closureFin M _) hGflat hsub0 hrk0).symm
        · intro hnot; exact absurd hG0c hnot
      · rw [if_neg h0hi]
        have hnone : ∑ G ∈ covers, (if (0 : Fin (n + 1)) ∈ G then (1 : ℝ) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro G hG; rw [if_neg]; intro h0G; exact h0hi ((Finset.mem_filter.mp hG).2.2.1.subset h0G)
        rw [hnone]; ring
  rw [hsum_alpha]
  by_cases hu : Fhi = Finset.univ
  · subst hu
    have h0u : (0 : Fin (n + 1)) ∈ (Finset.univ : Finset (Fin (n + 1))) := Finset.mem_univ 0
    by_cases h0lo : (0 : Fin (n + 1)) ∈ Flo <;> simp [h0lo, h0u] <;> ring
  · by_cases h0lo : (0 : Fin (n + 1)) ∈ Flo
    · have h0hi : (0 : Fin (n + 1)) ∈ Fhi := hsub h0lo
      simp [hu, h0lo, h0hi]; ring
    · by_cases h0hi : (0 : Fin (n + 1)) ∈ Fhi <;> simp [hu, h0lo, h0hi] <;> ring

lemma coverFlats_eval_crem_alpha {n d : ℕ} {M : Matroid (Fin (n + 1))} (hE : M.E = Set.univ)
    {Flo Fhi : Finset (Fin (n + 1))} (hFlo : M.IsFlat (Flo : Set (Fin (n + 1))))
    (hFhi : M.IsFlat (Fhi : Set (Fin (n + 1)))) (hsub : Flo ⊆ Fhi) (hrk : rk M Flo + 1 < rk M Fhi)
    (hFlo_ne : Flo.Nonempty) (hFlo_prop : Flo ≠ Finset.univ)
    {τ : Finset (Finset (Fin (n + 1)))} (hτ : IsConeChain n d τ)
    (hFlo_mem : Flo ∈ τ)
    (hFhi_mem : Fhi ∈ τ ∨ Fhi = Finset.univ) :
    let covers := (flats M).filter (fun G => Flo ⊂ G ∧ G ⊂ Fhi ∧ rk M G = rk M Flo + 1)
    (- ∑ G ∈ covers, cremPL alphaPL (eVec G)) + linExtOnCone (cremPL alphaPL) τ (∑ G ∈ covers, eVec G) = 0 := by
  intro covers
  have hvec := sum_eVec_coverFlats hE hFlo hFhi hsub hrk
  have hex := exists_linExt_crem_alphaPL hτ
  rw [hvec, linExtOnCone_map_add hex, linExtOnCone_map_smul hex,
    linExtOnCone_eq_of_mem hex (eVec_mem_coneSet hFlo_mem), cremPL_alphaPL_eVec hFlo_ne hFlo_prop]
  have hFhi_term : linExtOnCone (cremPL alphaPL) τ (eVec Fhi) =
      if Fhi = Finset.univ then 0 else if (0 : Fin (n + 1)) ∈ Fhi then 0 else -1 := by
    rcases hFhi_mem with hmem | rfl
    · have hne : Fhi ≠ Finset.univ := (hτ.2.1 Fhi hmem).2
      rw [if_neg hne, linExtOnCone_eq_of_mem hex (eVec_mem_coneSet hmem),
        cremPL_alphaPL_eVec (hτ.2.1 Fhi hmem).1 hne]
    · rw [if_pos rfl, eVec_univ, linExtOnCone_map_zero hex]
  rw [hFhi_term]
  have hsum_crem : ∑ G ∈ covers, cremPL alphaPL (eVec G) =
      if (0 : Fin (n + 1)) ∈ Flo then 0
      else if (0 : Fin (n + 1)) ∈ Fhi then -((covers.card : ℝ) - 1)
      else -(covers.card : ℝ) := by
    have hstep : ∑ G ∈ covers, cremPL alphaPL (eVec G) =
        - (covers.card : ℝ) + ∑ G ∈ covers, if (0 : Fin (n + 1)) ∈ G then (1 : ℝ) else 0 := by
      have : ∀ G ∈ covers, cremPL alphaPL (eVec G) = -1 + if (0 : Fin (n + 1)) ∈ G then (1 : ℝ) else 0 := by
        intro G hG
        have hGm := Finset.mem_filter.mp hG
        have hGne : G.Nonempty := hFlo_ne.mono hGm.2.1.subset
        have hGprop : G ≠ Finset.univ := fun h =>
          (h ▸ hGm.2.2.1).ne (Finset.Subset.antisymm (Finset.subset_univ Fhi) (h ▸ hGm.2.2.1).subset).symm
        rw [cremPL_alphaPL_eVec hGne hGprop]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]; simp
    rw [hstep]
    by_cases h0lo : (0 : Fin (n + 1)) ∈ Flo
    · rw [if_pos h0lo]
      have hall : ∀ G ∈ covers, (0 : Fin (n + 1)) ∈ G := fun G hG => (Finset.mem_filter.mp hG).2.1.subset h0lo
      rw [Finset.sum_congr rfl (fun G hG => if_pos (hall G hG))]; simp
    · rw [if_neg h0lo]
      by_cases h0hi : (0 : Fin (n + 1)) ∈ Fhi
      · rw [if_pos h0hi]
        let G0 := closureFin M (insert 0 Flo)
        have hG0c : G0 ∈ covers := by
          simp only [covers, Finset.mem_filter, flats, Finset.mem_univ, true_and]
          refine ⟨isFlat_closureFin M _, ?_, ?_, ?_⟩
          · refine ssubset_iff_subset_ne.mpr ⟨(Finset.subset_insert 0 Flo).trans (subset_closureFin hE _), fun heq => ?_⟩
            have : rk M Flo = rk M G0 := by rw [heq]
            rw [rk_closureFin, rk_insert_of_notMem_flat hE hFlo h0lo] at this; omega
          · refine ssubset_iff_subset_ne.mpr ⟨closureFin_subset_of_flat hFhi (Finset.insert_subset_iff.mpr ⟨h0hi, hsub⟩), fun heq => ?_⟩
            have : rk M G0 = rk M Fhi := by rw [heq]
            rw [rk_closureFin, rk_insert_of_notMem_flat hE hFlo h0lo] at this; omega
          · rw [rk_closureFin, rk_insert_of_notMem_flat hE hFlo h0lo]
        have h0G0 : (0 : Fin (n + 1)) ∈ G0 := subset_closureFin hE _ (Finset.mem_insert_self 0 Flo)
        rw [Finset.sum_eq_single G0]
        · simp [h0G0]; ring
        · intro G hGc hne
          rw [if_neg]
          intro h0G
          have hGm := Finset.mem_filter.mp hGc
          have hGflat : M.IsFlat (G : Set (Fin (n + 1))) := (Finset.mem_filter.mp hGm.1).2
          have hsub0 : G0 ⊆ G := closureFin_subset_of_flat hGflat (Finset.insert_subset_iff.mpr ⟨h0G, hGm.2.1.subset⟩)
          have hrk0 : rk M G0 = rk M G := by rw [rk_closureFin, rk_insert_of_notMem_flat hE hFlo h0lo, hGm.2.2.2]
          exact hne (flat_eq_of_subset_of_rk_eq (isFlat_closureFin M _) hGflat hsub0 hrk0).symm
        · intro hnot; exact absurd hG0c hnot
      · rw [if_neg h0hi]
        have hnone : ∑ G ∈ covers, (if (0 : Fin (n + 1)) ∈ G then (1 : ℝ) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro G hG; rw [if_neg]; intro h0G; exact h0hi ((Finset.mem_filter.mp hG).2.2.1.subset h0G)
        rw [hnone]; ring
  rw [hsum_crem]
  by_cases hu : Fhi = Finset.univ
  · subst hu
    have h0u : (0 : Fin (n + 1)) ∈ (Finset.univ : Finset (Fin (n + 1))) := Finset.mem_univ 0
    by_cases h0lo : (0 : Fin (n + 1)) ∈ Flo <;> simp [h0lo, h0u] <;> ring
  · by_cases h0lo : (0 : Fin (n + 1)) ∈ Flo
    · have h0hi : (0 : Fin (n + 1)) ∈ Fhi := hsub h0lo
      simp [hu, h0lo, h0hi]
    · by_cases h0hi : (0 : Fin (n + 1)) ∈ Fhi <;> simp [hu, h0lo, h0hi] <;> ring

/-- Step lemma for alphaPL: cupPL (r - a - b - 1) alphaPL (W(a, b)) = W(a + 1, b). -/
lemma cupPL_alpha_unifiedWeight {n r a b : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r)
    (hab : a + b < r) :
    cupPL (r - a - b - 1) alphaPL (unifiedWeight M r a b) = unifiedWeight M r (a + 1) b := by
  set d := r - a - b - 1
  have hd1 : d + 1 = r - a - b := by omega
  funext τ
  by_cases hτ : IsConeChain n d τ
  · by_cases hfl : ∀ F ∈ τ, M.IsFlat (F : Set (Fin (n + 1))) ∧ b + 1 ≤ rk M F ∧ rk M F ≤ r - a
    · obtain ⟨g, ⟨hg1, hg2, hgnot⟩, hguniq⟩ := unifiedWeight_missing_rank hM hab hτ hfl
      by_cases hd0 : d = 0
      · -- Case d = 0: τ = ∅, a + b + 1 = r
        have hτ0 : τ = ∅ := Finset.card_eq_zero.mp (hτ.1.trans hd0)
        subst hτ0
        have hab1 : a + 1 + b = r := by omega
        let Gset := (flats M).filter (fun G => rk M G = b + 1)
        have hGval : ∀ G ∈ Gset, G ∉ (∅ : Finset _) ∧ G.Nonempty ∧ G ≠ Finset.univ ∧
            ∀ F ∈ (∅ : Finset _), G ⊆ F ∨ F ⊆ G := by
          intro G hG
          have hGm := Finset.mem_filter.mp hG
          refine ⟨by simp, ?_, ?_, by simp⟩
          · by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; subst h; rw [rk_empty] at hGm; omega
          · intro h; subst h; rw [rk_univ hM] at hGm; omega
        have hsupp : ∀ σ, IsConeChain n (d + 1) σ → ∅ ⊂ σ →
            (∀ G ∈ Gset, σ ≠ insert G ∅) → unifiedWeight M r a b σ = 0 := by
          intro σ hσ _ hnot
          unfold unifiedWeight; rw [if_neg (by omega), if_neg]
          rintro ⟨hch, hflσ⟩
          obtain ⟨G, rfl⟩ := Finset.card_eq_one.mp (by rw [hch.1]; omega : σ.card = 1)
          have hGfl := hflσ G (Finset.mem_singleton_self G)
          exact hnot G (by simp [Gset, flats, hGfl.1, show rk M G = b + 1 by omega]) (by simp)
        rw [cupPL_eval_insert alphaPL (fun _ _ h => exists_linExt_alphaPL h) _ hτ Gset hGval hsupp]
        have hWval : ∀ G ∈ Gset, unifiedWeight M r a b (insert G ∅) =
            (((-1 : ℤ) ^ (b + 1) * mobius M G : ℤ) : ℝ) := by
          intro G hG
          have hGm := Finset.mem_filter.mp hG
          have hGflat : M.IsFlat (G : Set (Fin (n + 1))) := (Finset.mem_filter.mp hGm.1).2
          have hch : IsConeChain n (r - a - b) (insert G ∅) := by
            have := ((coneChain_insert_iff hτ).mpr ⟨G, (hGval G hG).1, (hGval G hG).2.1,
              (hGval G hG).2.2.1, (hGval G hG).2.2.2, rfl⟩).1
            convert this using 1; omega
          exact unifiedWeight_min_eq hab hch
            (fun F hF => by
              have hFG : F = G := Finset.mem_singleton.mp (by simpa using hF)
              subst hFG; exact ⟨hGflat, by omega, by omega⟩)
            (Finset.mem_insert_self G ∅) hGm.2
        have hvec0 : ∑ G ∈ Gset, unifiedWeight M r a b (insert G ∅) • eVec G = 0 := by
          rw [Finset.sum_congr rfl (fun G hG => by rw [hWval G hG])]
          exact sum_mobius_eVec_rank hM (by omega)
        rw [hvec0, linExtOnCone_map_zero (exists_linExt_alphaPL hτ), add_zero]
        have hsum_val : - ∑ G ∈ Gset, unifiedWeight M r a b (insert G ∅) * alphaPL (eVec G) =
            (muUpper M r b : ℝ) := by
          rw [muUpper_eq_sumMobiusWithElem hM 0 (by omega)]
          unfold sumMobiusWithElem
          have hfilt_eq : Gset.filter (fun G => (0 : Fin (n + 1)) ∈ G) =
              (flats M).filter (fun G => (0 : Fin (n + 1)) ∈ G ∧ rk M G = b + 1) := by
            ext G; simp only [Gset, Finset.mem_filter]; tauto
          rw [← hfilt_eq]
          conv_rhs => rw [Finset.mul_sum, Finset.sum_filter, Int.cast_sum]
          conv_lhs => rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro G hG
          rw [hWval G hG, alphaPL_eVec (hGval G hG).2.1 (hGval G hG).2.2.1]
          by_cases h0 : (0 : Fin (n + 1)) ∈ G <;> simp [h0]
        rw [hsum_val]
        unfold unifiedWeight; rw [if_pos hab1, if_pos rfl]
      · -- Case d >= 1
        have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
        have hab1_lt : a + 1 + b < r := by omega
        by_cases hg_bot : g = b + 1
        · -- Subcase g = b + 1: gap at bottom below H of rank b + 2
          obtain ⟨H, hHτ, hHrk, hHle, hHge⟩ := chain_adj_flat hM hab hτ hfl hg1 hg2 hgnot
            (k := b + 2) (by omega) (by omega) (by omega)
          have hHflat : M.IsFlat (H : Set (Fin (n + 1))) := (hfl H hHτ).1
          have hval := insert_valid_between hM hab hτ hfl hg1 hg2 hgnot
            (Flo := ∅) (Fhi := H) (Or.inr ⟨hg_bot, rfl⟩)
            (Or.inl ⟨hHτ, by omega⟩) (fun F hF hlt => by have := (hfl F hF).2.1; omega)
            (fun F hF hgt => hHge F hF (by omega))
          let Gset := (flats M).filter (fun G => ∅ ⊂ G ∧ G ⊂ H ∧ rk M G = g)
          rw [cupPL_eval_insert alphaPL (fun _ _ h => exists_linExt_alphaPL h) _ hτ Gset hval.1
            (fun σ hσ hτσ hnot => hval.2 σ (by convert hσ using 1; omega) hτσ hnot)]
          have hGset_eq : Gset = (flats M).filter (fun G => G ⊂ H ∧ rk M G + 1 = rk M H) := by
            ext G; simp only [Gset, Finset.mem_filter, Finset.empty_ssubset]
            constructor
            · rintro ⟨hGm, _, hGH, hGrk⟩; exact ⟨hGm, hGH, by omega⟩
            · rintro ⟨hGm, hGH, hGrk⟩
              refine ⟨hGm, ?_, hGH, by omega⟩
              by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; subst h; rw [rk_empty] at hGrk; omega
          have hWval : ∀ G ∈ Gset, unifiedWeight M r a b (insert G τ) =
              (((-1 : ℤ) ^ (b + 1) * mobius M G : ℤ) : ℝ) := by
            intro G hG
            have hGm := Finset.mem_filter.mp hG
            have hGflat : M.IsFlat (G : Set (Fin (n + 1))) := (Finset.mem_filter.mp hGm.1).2
            have hch : IsConeChain n (r - a - b) (insert G τ) := by
              have := ((coneChain_insert_iff hτ).mpr ⟨G, (hval.1 G hG).1, (hval.1 G hG).2.1,
                (hval.1 G hG).2.2.1, (hval.1 G hG).2.2.2, rfl⟩).1
              convert this using 1; omega
            refine unifiedWeight_min_eq hab hch ?_ (Finset.mem_insert_self G τ) (by omega)
            intro F hF
            rcases Finset.mem_insert.mp hF with rfl | hFτ
            · exact ⟨hGflat, by omega, by omega⟩
            · exact hfl F hFτ
          have hvec : ∑ G ∈ Gset, unifiedWeight M r a b (insert G τ) • eVec G =
              (((-1 : ℤ) ^ (b + 1) * ((∑ G ∈ Gset, mobius M G) + mobius M H) : ℤ) : ℝ) • eVec H := by
            rw [Finset.sum_congr rfl (fun G hG => by rw [hWval G hG])]
            have hpull : ∑ G ∈ Gset, (((-1 : ℤ) ^ (b + 1) * mobius M G : ℤ) : ℝ) • eVec G =
                (((-1 : ℤ) ^ (b + 1) : ℤ) : ℝ) • ∑ G ∈ Gset, (mobius M G : ℝ) • eVec G := by
              rw [Finset.smul_sum]
              apply Finset.sum_congr rfl; intro G _; rw [Int.cast_mul, mul_smul]
            rw [hpull, hGset_eq, sum_mobius_eVec_covers_below hM hHflat, smul_smul]
            congr 1; push_cast; ring
          have hex := exists_linExt_alphaPL hτ
          rw [hvec, linExtOnCone_map_smul hex, linExtOnCone_eq_of_mem hex (eVec_mem_coneSet hHτ),
            alphaPL_eVec (hτ.2.1 H hHτ).1 (hτ.2.1 H hHτ).2]
          have hres0 : (- ∑ G ∈ Gset, unifiedWeight M r a b (insert G τ) * alphaPL (eVec G)) +
              (((-1 : ℤ) ^ (b + 1) * ((∑ G ∈ Gset, mobius M G) + mobius M H) : ℤ) : ℝ) *
                (if (0 : Fin (n + 1)) ∈ H then -1 else 0) = 0 := by
            by_cases h0H : (0 : Fin (n + 1)) ∈ H
            · rw [if_pos h0H]
              have hweis := weisner hM hHflat h0H
              have hsplit : ∑ G ∈ Gset, mobius M G =
                  (∑ G ∈ Gset.filter (fun G => (0 : Fin (n + 1)) ∈ G), mobius M G) +
                  (∑ G ∈ Gset.filter (fun G => (0 : Fin (n + 1)) ∉ G), mobius M G) := by
                rw [Finset.sum_filter_add_sum_filter_not]
              have hfilt_not : Gset.filter (fun G => (0 : Fin (n + 1)) ∉ G) =
                  (flats M).filter (fun G => (0 : Fin (n + 1)) ∉ G ∧ G ⊂ H ∧ rk M G + 1 = rk M H) := by
                rw [hGset_eq]; ext G; simp only [Finset.mem_filter]; tauto
              rw [hfilt_not] at hsplit
              have hsum_in : ∑ G ∈ Gset.filter (fun G => (0 : Fin (n + 1)) ∈ G), mobius M G =
                  (∑ G ∈ Gset, mobius M G) + mobius M H := by linarith
              have hleft : - ∑ G ∈ Gset, unifiedWeight M r a b (insert G τ) * alphaPL (eVec G) =
                  (((-1 : ℤ) ^ (b + 1) * ((∑ G ∈ Gset, mobius M G) + mobius M H) : ℤ) : ℝ) := by
                rw [← hsum_in]
                conv_rhs => rw [Finset.mul_sum, Finset.sum_filter, Int.cast_sum]
                conv_lhs => rw [← Finset.sum_neg_distrib]
                apply Finset.sum_congr rfl
                intro G hG
                rw [hWval G hG, alphaPL_eVec (hval.1 G hG).2.1 (hval.1 G hG).2.2.1]
                by_cases h0G : (0 : Fin (n + 1)) ∈ G <;> simp [h0G]
              rw [hleft]; ring
            · rw [if_neg h0H, mul_zero, add_zero, neg_eq_zero]
              apply Finset.sum_eq_zero
              intro G hG
              have h0G : (0 : Fin (n + 1)) ∉ G := fun h => h0H ((Finset.mem_filter.mp hG).2.2.1.subset h)
              rw [alphaPL_eVec (hval.1 G hG).2.1 (hval.1 G hG).2.2.1, if_neg h0G, mul_zero]
          rw [hres0]
          -- Show RHS unifiedWeight M r (a + 1) b τ = 0 (since τ contains H of rank b + 2, and lacks rank b + 1;
          -- wait: τ has a flat of rank r - a > r - (a + 1)!)
          symm; unfold unifiedWeight; rw [if_neg (by omega), if_neg]
          rintro ⟨_, hfl'⟩
          obtain ⟨Ftop, hFtopτ, hFtoprk, _, _⟩ := chain_adj_flat hM hab hτ hfl hg1 hg2 hgnot
            (k := r - a) (by omega) le_rfl (by omega)
          have hle := (hfl' Ftop hFtopτ).2.2
          omega
        · -- Subcase b + 1 < g
          have hg_gt : b + 1 < g := by omega
          obtain ⟨Fmin, hFminτ, hFminrk, _, _⟩ := chain_adj_flat hM hab hτ hfl hg1 hg2 hgnot
            (k := b + 1) le_rfl (by omega) (by omega)
          obtain ⟨Flo, hFloτ, hFlork, hFlole, hFloge⟩ := chain_adj_flat hM hab hτ hfl hg1 hg2 hgnot
            (k := g - 1) (by omega) (by omega) (by omega)
          by_cases hg_top : g = r - a
          · -- Subcase g = r - a (gap at top, Fhi = univ)
            have hval := insert_valid_between hM hab hτ hfl hg1 hg2 hgnot
              (Flo := Flo) (Fhi := Finset.univ) (Or.inl ⟨hFloτ, by omega⟩)
              (Or.inr ⟨hg_top, rfl⟩) (fun F hF hlt => hFlole F hF (by omega))
              (fun F hF hgt => by have := (hfl F hF).2.2; omega)
            let Gset := (flats M).filter (fun G => Flo ⊂ G ∧ G ⊂ Finset.univ ∧ rk M G = g)
            rw [cupPL_eval_insert alphaPL (fun _ _ h => exists_linExt_alphaPL h) _ hτ Gset hval.1
              (fun σ hσ hτσ hnot => hval.2 σ (by convert hσ using 1; omega) hτσ hnot)]
            have hWconst : ∀ G ∈ Gset, unifiedWeight M r a b (insert G τ) =
                (((-1 : ℤ) ^ (b + 1) * mobius M Fmin : ℤ) : ℝ) := by
              intro G hG
              have hGm := Finset.mem_filter.mp hG
              have hGflat : M.IsFlat (G : Set (Fin (n + 1))) := (Finset.mem_filter.mp hGm.1).2
              have hch : IsConeChain n (r - a - b) (insert G τ) := by
                have := ((coneChain_insert_iff hτ).mpr ⟨G, (hval.1 G hG).1, (hval.1 G hG).2.1,
                  (hval.1 G hG).2.2.1, (hval.1 G hG).2.2.2, rfl⟩).1
                convert this using 1; omega
              refine unifiedWeight_min_eq hab hch ?_ (Finset.mem_insert_of_mem hFminτ) hFminrk
              intro F hF
              rcases Finset.mem_insert.mp hF with rfl | hFτ
              · exact ⟨hGflat, by omega, by omega⟩
              · exact hfl F hFτ
            set C : ℝ := (((-1 : ℤ) ^ (b + 1) * mobius M Fmin : ℤ) : ℝ)
            have hpull1 : ∑ G ∈ Gset, unifiedWeight M r a b (insert G τ) * alphaPL (eVec G) =
                C * ∑ G ∈ Gset, alphaPL (eVec G) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun G hG => by rw [hWconst G hG])
            have hpull2 : ∑ G ∈ Gset, unifiedWeight M r a b (insert G τ) • eVec G =
                C • ∑ G ∈ Gset, eVec G := by
              rw [Finset.smul_sum]; exact Finset.sum_congr rfl (fun G hG => by rw [hWconst G hG])
            rw [hpull1, hpull2, linExtOnCone_map_smul (exists_linExt_alphaPL hτ)]
            have hfactor : -(C * ∑ G ∈ Gset, alphaPL (eVec G)) +
                C * linExtOnCone alphaPL τ (∑ G ∈ Gset, eVec G) =
                C * ((- ∑ G ∈ Gset, alphaPL (eVec G)) + linExtOnCone alphaPL τ (∑ G ∈ Gset, eVec G)) := by ring
            rw [hfactor]
            have hGset_eq : Gset = (flats M).filter (fun G => Flo ⊂ G ∧ G ⊂ Finset.univ ∧ rk M G = rk M Flo + 1) := by
              ext G; simp only [Gset, Finset.mem_filter]; constructor <;> (rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, by omega⟩)
            rw [hGset_eq, coverFlats_eval_alpha hM.1 (hfl Flo hFloτ).1 (isFlat_univ hM) (Finset.subset_univ _)
              (by rw [rk_univ hM]; omega) (hτ.2.1 Flo hFloτ).1 (hτ.2.1 Flo hFloτ).2 hτ hFloτ (Or.inr rfl),
              if_pos rfl, mul_one]
            -- Equals unifiedWeight M r (a + 1) b τ!
            symm
            have hfl' : ∀ F ∈ τ, M.IsFlat (F : Set (Fin (n + 1))) ∧ b + 1 ≤ rk M F ∧ rk M F ≤ r - (a + 1) := by
              intro F hF
              have hne := hgnot F hF
              exact ⟨(hfl F hF).1, (hfl F hF).2.1, by have := (hfl F hF).2.2; omega⟩
            exact unifiedWeight_min_eq hab1_lt (by convert hτ using 1; omega) hfl' hFminτ hFminrk
          · -- Subcase b + 1 < g < r - a (gap in middle, Fhi ∈ τ)
            obtain ⟨Fhi, hFhiτ, hFhirk, hFhile, hFhige⟩ := chain_adj_flat hM hab hτ hfl hg1 hg2 hgnot
              (k := g + 1) (by omega) (by omega) (by omega)
            have hval := insert_valid_between hM hab hτ hfl hg1 hg2 hgnot
              (Flo := Flo) (Fhi := Fhi) (Or.inl ⟨hFloτ, by omega⟩)
              (Or.inl ⟨hFhiτ, by omega⟩) (fun F hF hlt => hFlole F hF (by omega))
              (fun F hF hgt => hFhige F hF (by omega))
            let Gset := (flats M).filter (fun G => Flo ⊂ G ∧ G ⊂ Fhi ∧ rk M G = g)
            rw [cupPL_eval_insert alphaPL (fun _ _ h => exists_linExt_alphaPL h) _ hτ Gset hval.1
              (fun σ hσ hτσ hnot => hval.2 σ (by convert hσ using 1; omega) hτσ hnot)]
            have hWconst : ∀ G ∈ Gset, unifiedWeight M r a b (insert G τ) =
                (((-1 : ℤ) ^ (b + 1) * mobius M Fmin : ℤ) : ℝ) := by
              intro G hG
              have hGm := Finset.mem_filter.mp hG
              have hGflat : M.IsFlat (G : Set (Fin (n + 1))) := (Finset.mem_filter.mp hGm.1).2
              have hch : IsConeChain n (r - a - b) (insert G τ) := by
                have := ((coneChain_insert_iff hτ).mpr ⟨G, (hval.1 G hG).1, (hval.1 G hG).2.1,
                  (hval.1 G hG).2.2.1, (hval.1 G hG).2.2.2, rfl⟩).1
                convert this using 1; omega
              refine unifiedWeight_min_eq hab hch ?_ (Finset.mem_insert_of_mem hFminτ) hFminrk
              intro F hF
              rcases Finset.mem_insert.mp hF with rfl | hFτ
              · exact ⟨hGflat, by omega, by omega⟩
              · exact hfl F hFτ
            set C : ℝ := (((-1 : ℤ) ^ (b + 1) * mobius M Fmin : ℤ) : ℝ)
            have hpull1 : ∑ G ∈ Gset, unifiedWeight M r a b (insert G τ) * alphaPL (eVec G) =
                C * ∑ G ∈ Gset, alphaPL (eVec G) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun G hG => by rw [hWconst G hG])
            have hpull2 : ∑ G ∈ Gset, unifiedWeight M r a b (insert G τ) • eVec G =
                C • ∑ G ∈ Gset, eVec G := by
              rw [Finset.smul_sum]; exact Finset.sum_congr rfl (fun G hG => by rw [hWconst G hG])
            rw [hpull1, hpull2, linExtOnCone_map_smul (exists_linExt_alphaPL hτ)]
            have hfactor : -(C * ∑ G ∈ Gset, alphaPL (eVec G)) +
                C * linExtOnCone alphaPL τ (∑ G ∈ Gset, eVec G) =
                C * ((- ∑ G ∈ Gset, alphaPL (eVec G)) + linExtOnCone alphaPL τ (∑ G ∈ Gset, eVec G)) := by ring
            rw [hfactor]
            have hGset_eq : Gset = (flats M).filter (fun G => Flo ⊂ G ∧ G ⊂ Fhi ∧ rk M G = rk M Flo + 1) := by
              ext G; simp only [Gset, Finset.mem_filter]; constructor <;> (rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, by omega⟩)
            rw [hGset_eq, coverFlats_eval_alpha hM.1 (hfl Flo hFloτ).1 (hfl Fhi hFhiτ).1
              (hFloge Fhi hFhiτ (by omega)) (by omega)
              (hτ.2.1 Flo hFloτ).1 (hτ.2.1 Flo hFloτ).2 hτ hFloτ (Or.inl hFhiτ),
              if_neg (hτ.2.1 Fhi hFhiτ).2, mul_zero]
            symm; unfold unifiedWeight; rw [if_neg (by omega), if_neg]
            rintro ⟨_, hfl'⟩
            obtain ⟨Ftop, hFtopτ, hFtoprk, _, _⟩ := chain_adj_flat hM hab hτ hfl hg1 hg2 hgnot
              (k := r - a) (by omega) le_rfl (by omega)
            have hle := (hfl' Ftop hFtopτ).2.2; omega
    · rw [unifiedWeight_step_common hM hab alphaPL (fun _ _ h => exists_linExt_alphaPL h) τ hτ hfl]
      symm; unfold unifiedWeight
      by_cases hab1 : a + 1 + b = r
      · rw [if_pos hab1, if_neg]
        rintro rfl; exact hfl (by simp)
      · rw [if_neg hab1, if_neg]
        rintro ⟨_, hfl'⟩
        exact hfl (fun F hF => ⟨(hfl' F hF).1, (hfl' F hF).2.1, by have := (hfl' F hF).2.2; omega⟩)
  · unfold cupPL unifiedWeight
    rw [if_neg hτ]
    by_cases hab1 : a + 1 + b = r
    · rw [if_pos hab1, if_neg]
      rintro rfl
      apply hτ
      have hd0 : d = 0 := by omega
      rw [hd0]; exact ⟨rfl, by simp, by simp⟩
    · rw [if_neg hab1, if_neg]
      rintro ⟨hch, _⟩
      exact hτ (by convert hch using 1; omega)

/-- Step lemma for cremPL alphaPL: cupPL (r - a - b - 1) (Crem^* alpha) (W(a, b)) = W(a, b + 1). -/
lemma cupPL_crem_alpha_unifiedWeight {n r a b : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r)
    (hab : a + b < r) :
    cupPL (r - a - b - 1) (cremPL alphaPL) (unifiedWeight M r a b) = unifiedWeight M r a (b + 1) := by
  set d := r - a - b - 1
  have hd1 : d + 1 = r - a - b := by omega
  funext τ
  by_cases hτ : IsConeChain n d τ
  · by_cases hfl : ∀ F ∈ τ, M.IsFlat (F : Set (Fin (n + 1))) ∧ b + 1 ≤ rk M F ∧ rk M F ≤ r - a
    · obtain ⟨g, ⟨hg1, hg2, hgnot⟩, hguniq⟩ := unifiedWeight_missing_rank hM hab hτ hfl
      by_cases hd0 : d = 0
      · have hτ0 : τ = ∅ := Finset.card_eq_zero.mp (hτ.1.trans hd0)
        subst hτ0
        have hab1 : a + (b + 1) = r := by omega
        let Gset := (flats M).filter (fun G => rk M G = b + 1)
        have hGval : ∀ G ∈ Gset, G ∉ (∅ : Finset _) ∧ G.Nonempty ∧ G ≠ Finset.univ ∧
            ∀ F ∈ (∅ : Finset _), G ⊆ F ∨ F ⊆ G := by
          intro G hG
          have hGm := Finset.mem_filter.mp hG
          refine ⟨by simp, ?_, ?_, by simp⟩
          · by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; subst h; rw [rk_empty] at hGm; omega
          · intro h; subst h; rw [rk_univ hM] at hGm; omega
        have hsupp : ∀ σ, IsConeChain n (d + 1) σ → ∅ ⊂ σ →
            (∀ G ∈ Gset, σ ≠ insert G ∅) → unifiedWeight M r a b σ = 0 := by
          intro σ hσ _ hnot
          unfold unifiedWeight; rw [if_neg (by omega), if_neg]
          rintro ⟨hch, hflσ⟩
          obtain ⟨G, rfl⟩ := Finset.card_eq_one.mp (by rw [hch.1]; omega : σ.card = 1)
          have hGfl := hflσ G (Finset.mem_singleton_self G)
          exact hnot G (by simp [Gset, flats, hGfl.1, show rk M G = b + 1 by omega]) (by simp)
        rw [cupPL_eval_insert (cremPL alphaPL) (fun _ _ h => exists_linExt_crem_alphaPL h) _ hτ Gset hGval hsupp]
        have hWval : ∀ G ∈ Gset, unifiedWeight M r a b (insert G ∅) =
            (((-1 : ℤ) ^ (b + 1) * mobius M G : ℤ) : ℝ) := by
          intro G hG
          have hGm := Finset.mem_filter.mp hG
          have hGflat : M.IsFlat (G : Set (Fin (n + 1))) := (Finset.mem_filter.mp hGm.1).2
          have hch : IsConeChain n (r - a - b) (insert G ∅) := by
            have := ((coneChain_insert_iff hτ).mpr ⟨G, (hGval G hG).1, (hGval G hG).2.1,
              (hGval G hG).2.2.1, (hGval G hG).2.2.2, rfl⟩).1
            convert this using 1; omega
          exact unifiedWeight_min_eq hab hch
            (fun F hF => by
              have hFG : F = G := Finset.mem_singleton.mp (by simpa using hF)
              subst hFG; exact ⟨hGflat, by omega, by omega⟩)
            (Finset.mem_insert_self G ∅) hGm.2
        have hvec0 : ∑ G ∈ Gset, unifiedWeight M r a b (insert G ∅) • eVec G = 0 := by
          rw [Finset.sum_congr rfl (fun G hG => by rw [hWval G hG])]
          exact sum_mobius_eVec_rank hM (by omega)
        rw [hvec0, linExtOnCone_map_zero (exists_linExt_crem_alphaPL hτ), add_zero]
        have hsum_val : - ∑ G ∈ Gset, unifiedWeight M r a b (insert G ∅) * cremPL alphaPL (eVec G) =
            (muUpper M r (b + 1) : ℝ) := by
          rw [muUpper_eq_sumMobiusNoElem hM 0 (by omega)]
          unfold sumMobiusNoElem
          have hfilt_eq : Gset.filter (fun G => (0 : Fin (n + 1)) ∉ G) =
              (flats M).filter (fun G => (0 : Fin (n + 1)) ∉ G ∧ rk M G = b + 1) := by
            ext G; simp only [Gset, Finset.mem_filter]; tauto
          rw [← hfilt_eq]
          conv_rhs => rw [Finset.mul_sum, Finset.sum_filter, Int.cast_sum]
          conv_lhs => rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro G hG
          rw [hWval G hG, cremPL_alphaPL_eVec (hGval G hG).2.1 (hGval G hG).2.2.1]
          by_cases h0 : (0 : Fin (n + 1)) ∈ G <;> simp [h0]
        rw [hsum_val]
        unfold unifiedWeight; rw [if_pos hab1, if_pos rfl]
      · have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
        have hab1_lt : a + (b + 1) < r := by omega
        by_cases hg_bot : g = b + 1
        · obtain ⟨H, hHτ, hHrk, _, hHge⟩ := chain_adj_flat hM hab hτ hfl hg1 hg2 hgnot
            (k := b + 2) (by omega) (by omega) (by omega)
          have hHflat : M.IsFlat (H : Set (Fin (n + 1))) := (hfl H hHτ).1
          have hval := insert_valid_between hM hab hτ hfl hg1 hg2 hgnot
            (Flo := ∅) (Fhi := H) (Or.inr ⟨hg_bot, rfl⟩)
            (Or.inl ⟨hHτ, by omega⟩) (fun F hF hlt => by have := (hfl F hF).2.1; omega)
            (fun F hF hgt => hHge F hF (by omega))
          let Gset := (flats M).filter (fun G => ∅ ⊂ G ∧ G ⊂ H ∧ rk M G = g)
          rw [cupPL_eval_insert (cremPL alphaPL) (fun _ _ h => exists_linExt_crem_alphaPL h) _ hτ Gset hval.1
            (fun σ hσ hτσ hnot => hval.2 σ (by convert hσ using 1; omega) hτσ hnot)]
          have hGset_eq : Gset = (flats M).filter (fun G => G ⊂ H ∧ rk M G + 1 = rk M H) := by
            ext G; simp only [Gset, Finset.mem_filter, Finset.empty_ssubset]
            constructor
            · rintro ⟨hGm, _, hGH, hGrk⟩; exact ⟨hGm, hGH, by omega⟩
            · rintro ⟨hGm, hGH, hGrk⟩
              refine ⟨hGm, ?_, hGH, by omega⟩
              by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; subst h; rw [rk_empty] at hGrk; omega
          have hWval : ∀ G ∈ Gset, unifiedWeight M r a b (insert G τ) =
              (((-1 : ℤ) ^ (b + 1) * mobius M G : ℤ) : ℝ) := by
            intro G hG
            have hGm := Finset.mem_filter.mp hG
            have hGflat : M.IsFlat (G : Set (Fin (n + 1))) := (Finset.mem_filter.mp hGm.1).2
            have hch : IsConeChain n (r - a - b) (insert G τ) := by
              have := ((coneChain_insert_iff hτ).mpr ⟨G, (hval.1 G hG).1, (hval.1 G hG).2.1,
                (hval.1 G hG).2.2.1, (hval.1 G hG).2.2.2, rfl⟩).1
              convert this using 1; omega
            refine unifiedWeight_min_eq hab hch ?_ (Finset.mem_insert_self G τ) (by omega)
            intro F hF
            rcases Finset.mem_insert.mp hF with rfl | hFτ
            · exact ⟨hGflat, by omega, by omega⟩
            · exact hfl F hFτ
          have hvec : ∑ G ∈ Gset, unifiedWeight M r a b (insert G τ) • eVec G =
              (((-1 : ℤ) ^ (b + 1) * ((∑ G ∈ Gset, mobius M G) + mobius M H) : ℤ) : ℝ) • eVec H := by
            rw [Finset.sum_congr rfl (fun G hG => by rw [hWval G hG])]
            have hpull : ∑ G ∈ Gset, (((-1 : ℤ) ^ (b + 1) * mobius M G : ℤ) : ℝ) • eVec G =
                (((-1 : ℤ) ^ (b + 1) : ℤ) : ℝ) • ∑ G ∈ Gset, (mobius M G : ℝ) • eVec G := by
              rw [Finset.smul_sum]
              apply Finset.sum_congr rfl; intro G _; rw [Int.cast_mul, mul_smul]
            rw [hpull, hGset_eq, sum_mobius_eVec_covers_below hM hHflat, smul_smul]
            congr 1; push_cast; ring
          have hex := exists_linExt_crem_alphaPL hτ
          rw [hvec, linExtOnCone_map_smul hex, linExtOnCone_eq_of_mem hex (eVec_mem_coneSet hHτ),
            cremPL_alphaPL_eVec (hτ.2.1 H hHτ).1 (hτ.2.1 H hHτ).2]
          have hres : (- ∑ G ∈ Gset, unifiedWeight M r a b (insert G τ) * cremPL alphaPL (eVec G)) +
              (((-1 : ℤ) ^ (b + 1) * ((∑ G ∈ Gset, mobius M G) + mobius M H) : ℤ) : ℝ) *
                (if (0 : Fin (n + 1)) ∈ H then 0 else -1) =
              (((-1 : ℤ) ^ (b + 2) * mobius M H : ℤ) : ℝ) := by
            by_cases h0H : (0 : Fin (n + 1)) ∈ H
            · rw [if_pos h0H, mul_zero, add_zero]
              have hweis := weisner hM hHflat h0H
              have hfilt_not : Gset.filter (fun G => (0 : Fin (n + 1)) ∉ G) =
                  (flats M).filter (fun G => (0 : Fin (n + 1)) ∉ G ∧ G ⊂ H ∧ rk M G + 1 = rk M H) := by
                rw [hGset_eq]; ext G; simp only [Finset.mem_filter]; tauto
              have hleft : - ∑ G ∈ Gset, unifiedWeight M r a b (insert G τ) * cremPL alphaPL (eVec G) =
                  (((-1 : ℤ) ^ (b + 1) * ∑ G ∈ Gset.filter (fun G => (0 : Fin (n + 1)) ∉ G), mobius M G : ℤ) : ℝ) := by
                conv_rhs => rw [Finset.mul_sum, Finset.sum_filter, Int.cast_sum]
                conv_lhs => rw [← Finset.sum_neg_distrib]
                apply Finset.sum_congr rfl
                intro G hG
                rw [hWval G hG, cremPL_alphaPL_eVec (hval.1 G hG).2.1 (hval.1 G hG).2.2.1]
                by_cases h0G : (0 : Fin (n + 1)) ∈ G <;> simp [h0G]
              rw [hleft, hfilt_not]
              have hneg : ∑ G ∈ (flats M).filter (fun G => (0 : Fin (n + 1)) ∉ G ∧ G ⊂ H ∧ rk M G + 1 = rk M H),
                  mobius M G = - mobius M H := by linarith
              rw [hneg]; push_cast; rw [pow_succ]; ring
            · rw [if_neg h0H]
              have hleft : - ∑ G ∈ Gset, unifiedWeight M r a b (insert G τ) * cremPL alphaPL (eVec G) =
                  (((-1 : ℤ) ^ (b + 1) * ∑ G ∈ Gset, mobius M G : ℤ) : ℝ) := by
                rw [Finset.mul_sum, Int.cast_sum, ← Finset.sum_neg_distrib]
                apply Finset.sum_congr rfl
                intro G hG
                have h0G : (0 : Fin (n + 1)) ∉ G := fun h => h0H ((Finset.mem_filter.mp hG).2.2.1.subset h)
                rw [hWval G hG, cremPL_alphaPL_eVec (hval.1 G hG).2.1 (hval.1 G hG).2.2.1, if_neg h0G]
                push_cast; ring
              rw [hleft]; push_cast; rw [pow_succ]; ring
          rw [hres]
          symm
          have hfl' : ∀ F ∈ τ, M.IsFlat (F : Set (Fin (n + 1))) ∧ (b + 1) + 1 ≤ rk M F ∧ rk M F ≤ r - a := by
            intro F hF
            have hne := hgnot F hF
            exact ⟨(hfl F hF).1, by have := (hfl F hF).2.1; omega, (hfl F hF).2.2⟩
          exact unifiedWeight_min_eq hab1_lt hτ hfl' hHτ hHrk
        · -- Subcase b + 1 < g
          have hg_gt : b + 1 < g := by omega
          obtain ⟨Fmin, hFminτ, hFminrk, _, _⟩ := chain_adj_flat hM hab hτ hfl hg1 hg2 hgnot
            (k := b + 1) le_rfl (by omega) (by omega)
          obtain ⟨Flo, hFloτ, hFlork, hFlole, hFloge⟩ := chain_adj_flat hM hab hτ hfl hg1 hg2 hgnot
            (k := g - 1) (by omega) (by omega) (by omega)
          by_cases hg_top : g = r - a
          · have hval := insert_valid_between hM hab hτ hfl hg1 hg2 hgnot
              (Flo := Flo) (Fhi := Finset.univ) (Or.inl ⟨hFloτ, by omega⟩)
              (Or.inr ⟨hg_top, rfl⟩) (fun F hF hlt => hFlole F hF (by omega))
              (fun F hF hgt => by have := (hfl F hF).2.2; omega)
            let Gset := (flats M).filter (fun G => Flo ⊂ G ∧ G ⊂ Finset.univ ∧ rk M G = g)
            rw [cupPL_eval_insert (cremPL alphaPL) (fun _ _ h => exists_linExt_crem_alphaPL h) _ hτ Gset hval.1
              (fun σ hσ hτσ hnot => hval.2 σ (by convert hσ using 1; omega) hτσ hnot)]
            have hWconst : ∀ G ∈ Gset, unifiedWeight M r a b (insert G τ) =
                (((-1 : ℤ) ^ (b + 1) * mobius M Fmin : ℤ) : ℝ) := by
              intro G hG
              have hGm := Finset.mem_filter.mp hG
              have hGflat : M.IsFlat (G : Set (Fin (n + 1))) := (Finset.mem_filter.mp hGm.1).2
              have hch : IsConeChain n (r - a - b) (insert G τ) := by
                have := ((coneChain_insert_iff hτ).mpr ⟨G, (hval.1 G hG).1, (hval.1 G hG).2.1,
                  (hval.1 G hG).2.2.1, (hval.1 G hG).2.2.2, rfl⟩).1
                convert this using 1; omega
              refine unifiedWeight_min_eq hab hch ?_ (Finset.mem_insert_of_mem hFminτ) hFminrk
              intro F hF
              rcases Finset.mem_insert.mp hF with rfl | hFτ
              · exact ⟨hGflat, by omega, by omega⟩
              · exact hfl F hFτ
            set C : ℝ := (((-1 : ℤ) ^ (b + 1) * mobius M Fmin : ℤ) : ℝ)
            have hpull1 : ∑ G ∈ Gset, unifiedWeight M r a b (insert G τ) * cremPL alphaPL (eVec G) =
                C * ∑ G ∈ Gset, cremPL alphaPL (eVec G) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun G hG => by rw [hWconst G hG])
            have hpull2 : ∑ G ∈ Gset, unifiedWeight M r a b (insert G τ) • eVec G =
                C • ∑ G ∈ Gset, eVec G := by
              rw [Finset.smul_sum]; exact Finset.sum_congr rfl (fun G hG => by rw [hWconst G hG])
            rw [hpull1, hpull2, linExtOnCone_map_smul (exists_linExt_crem_alphaPL hτ)]
            have hfactor : -(C * ∑ G ∈ Gset, cremPL alphaPL (eVec G)) +
                C * linExtOnCone (cremPL alphaPL) τ (∑ G ∈ Gset, eVec G) =
                C * ((- ∑ G ∈ Gset, cremPL alphaPL (eVec G)) +
                  linExtOnCone (cremPL alphaPL) τ (∑ G ∈ Gset, eVec G)) := by ring
            rw [hfactor]
            have hGset_eq : Gset = (flats M).filter (fun G => Flo ⊂ G ∧ G ⊂ Finset.univ ∧ rk M G = rk M Flo + 1) := by
              ext G; simp only [Gset, Finset.mem_filter]; constructor <;> (rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, by omega⟩)
            rw [hGset_eq, coverFlats_eval_crem_alpha hM.1 (hfl Flo hFloτ).1 (isFlat_univ hM) (Finset.subset_univ _)
              (by rw [rk_univ hM]; omega) (hτ.2.1 Flo hFloτ).1 (hτ.2.1 Flo hFloτ).2 hτ hFloτ (Or.inr rfl),
              mul_zero]
            symm; unfold unifiedWeight; rw [if_neg (by omega), if_neg]
            rintro ⟨_, hfl'⟩
            have hge := (hfl' Fmin hFminτ).2.1; omega
          · obtain ⟨Fhi, hFhiτ, hFhirk, hFhile, hFhige⟩ := chain_adj_flat hM hab hτ hfl hg1 hg2 hgnot
              (k := g + 1) (by omega) (by omega) (by omega)
            have hval := insert_valid_between hM hab hτ hfl hg1 hg2 hgnot
              (Flo := Flo) (Fhi := Fhi) (Or.inl ⟨hFloτ, by omega⟩)
              (Or.inl ⟨hFhiτ, by omega⟩) (fun F hF hlt => hFlole F hF (by omega))
              (fun F hF hgt => hFhige F hF (by omega))
            let Gset := (flats M).filter (fun G => Flo ⊂ G ∧ G ⊂ Fhi ∧ rk M G = g)
            rw [cupPL_eval_insert (cremPL alphaPL) (fun _ _ h => exists_linExt_crem_alphaPL h) _ hτ Gset hval.1
              (fun σ hσ hτσ hnot => hval.2 σ (by convert hσ using 1; omega) hτσ hnot)]
            have hWconst : ∀ G ∈ Gset, unifiedWeight M r a b (insert G τ) =
                (((-1 : ℤ) ^ (b + 1) * mobius M Fmin : ℤ) : ℝ) := by
              intro G hG
              have hGm := Finset.mem_filter.mp hG
              have hGflat : M.IsFlat (G : Set (Fin (n + 1))) := (Finset.mem_filter.mp hGm.1).2
              have hch : IsConeChain n (r - a - b) (insert G τ) := by
                have := ((coneChain_insert_iff hτ).mpr ⟨G, (hval.1 G hG).1, (hval.1 G hG).2.1,
                  (hval.1 G hG).2.2.1, (hval.1 G hG).2.2.2, rfl⟩).1
                convert this using 1; omega
              refine unifiedWeight_min_eq hab hch ?_ (Finset.mem_insert_of_mem hFminτ) hFminrk
              intro F hF
              rcases Finset.mem_insert.mp hF with rfl | hFτ
              · exact ⟨hGflat, by omega, by omega⟩
              · exact hfl F hFτ
            set C : ℝ := (((-1 : ℤ) ^ (b + 1) * mobius M Fmin : ℤ) : ℝ)
            have hpull1 : ∑ G ∈ Gset, unifiedWeight M r a b (insert G τ) * cremPL alphaPL (eVec G) =
                C * ∑ G ∈ Gset, cremPL alphaPL (eVec G) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun G hG => by rw [hWconst G hG])
            have hpull2 : ∑ G ∈ Gset, unifiedWeight M r a b (insert G τ) • eVec G =
                C • ∑ G ∈ Gset, eVec G := by
              rw [Finset.smul_sum]; exact Finset.sum_congr rfl (fun G hG => by rw [hWconst G hG])
            rw [hpull1, hpull2, linExtOnCone_map_smul (exists_linExt_crem_alphaPL hτ)]
            have hfactor : -(C * ∑ G ∈ Gset, cremPL alphaPL (eVec G)) +
                C * linExtOnCone (cremPL alphaPL) τ (∑ G ∈ Gset, eVec G) =
                C * ((- ∑ G ∈ Gset, cremPL alphaPL (eVec G)) +
                  linExtOnCone (cremPL alphaPL) τ (∑ G ∈ Gset, eVec G)) := by ring
            rw [hfactor]
            have hGset_eq : Gset = (flats M).filter (fun G => Flo ⊂ G ∧ G ⊂ Fhi ∧ rk M G = rk M Flo + 1) := by
              ext G; simp only [Gset, Finset.mem_filter]; constructor <;> (rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, by omega⟩)
            rw [hGset_eq, coverFlats_eval_crem_alpha hM.1 (hfl Flo hFloτ).1 (hfl Fhi hFhiτ).1
              (hFloge Fhi hFhiτ (by omega)) (by omega)
              (hτ.2.1 Flo hFloτ).1 (hτ.2.1 Flo hFloτ).2 hτ hFloτ (Or.inl hFhiτ),
              mul_zero]
            symm; unfold unifiedWeight; rw [if_neg (by omega), if_neg]
            rintro ⟨_, hfl'⟩
            have hge := (hfl' Fmin hFminτ).2.1; omega
    · rw [unifiedWeight_step_common hM hab (cremPL alphaPL) (fun _ _ h => exists_linExt_crem_alphaPL h) τ hτ hfl]
      symm; unfold unifiedWeight
      by_cases hab1 : a + (b + 1) = r
      · rw [if_pos hab1, if_neg]
        rintro rfl; exact hfl (by simp)
      · rw [if_neg hab1, if_neg]
        rintro ⟨_, hfl'⟩
        exact hfl (fun F hF => ⟨(hfl' F hF).1, by have := (hfl' F hF).2.1; omega, (hfl' F hF).2.2⟩)
  · unfold cupPL unifiedWeight
    rw [if_neg hτ]
    by_cases hab1 : a + (b + 1) = r
    · rw [if_pos hab1, if_neg]
      rintro rfl
      apply hτ
      have hd0 : d = 0 := by omega
      rw [hd0]; exact ⟨rfl, by simp, by simp⟩
    · rw [if_neg hab1, if_neg]
      rintro ⟨hch, _⟩
      exact hτ hch

theorem prove_claim_2 : claim_2 := by
  intro n r M hM hr1
  have h1 := cupPL_alpha_unifiedWeight hM (a := 0) (b := 0) (by omega)
  simp only [Nat.sub_zero, zero_add] at h1
  rw [unifiedWeight_zero_zero hM, unifiedWeight_trunc hM hr1] at h1
  exact h1

lemma iterCupPL_crem_unifiedWeight {n r : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r) :
    ∀ k : ℕ, k ≤ r →
      iterCupPL (cremPL alphaPL) r k (unifiedWeight M r 0 0) = unifiedWeight M r 0 k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hkr
    unfold iterCupPL
    rw [ih (by omega)]
    have hstep := cupPL_crem_alpha_unifiedWeight hM (a := 0) (b := k) (by omega)
    simpa [Nat.sub_zero, Nat.sub_sub] using hstep

lemma iterCupPL_alpha_unifiedWeight {n r b : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r)
    (hb : b ≤ r) :
    ∀ a : ℕ, a + b ≤ r →
      iterCupPL alphaPL (r - b) a (unifiedWeight M r 0 b) = unifiedWeight M r a b := by
  intro a
  induction a with
  | zero => intro _; rfl
  | succ a ih =>
    intro hab
    unfold iterCupPL
    rw [ih (by omega)]
    have hstep := cupPL_alpha_unifiedWeight hM (a := a) (b := b) (by omega)
    convert hstep using 2
    omega

theorem prove_claim_6 : claim_6 := by
  intro n r k M hM hkr
  rw [← unifiedWeight_zero_zero hM, iterCupPL_crem_unifiedWeight hM k hkr,
    iterCupPL_alpha_unifiedWeight hM hkr (r - k) (by omega)]
  unfold unifiedWeight
  rw [if_pos (by omega), if_pos rfl]

-- ============================================================================
-- Part 6: Generic Vectors, Converse Display (claims 5 & 6), Lemma 5.3 & Prop 5.2
-- ============================================================================

/-- Lift y : Fin n -> R to Fin (n + 1) -> R with coordinate 0 equal to 0. -/
def liftR {n : ℕ} (y : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cases 0 y

/-- Lift z : Fin n -> Z to Fin (n + 1) -> Z with coordinate 0 equal to 0. -/
def liftZ {n : ℕ} (z : Fin n → ℤ) : Fin (n + 1) → ℤ :=
  Fin.cases 0 z

@[simp] lemma liftR_zero {n : ℕ} (y : Fin n → ℝ) : liftR y 0 = 0 := rfl
@[simp] lemma liftR_succ {n : ℕ} (y : Fin n → ℝ) (j : Fin n) : liftR y j.succ = y j := rfl
@[simp] lemma liftZ_zero {n : ℕ} (z : Fin n → ℤ) : liftZ z 0 = 0 := rfl
@[simp] lemma liftZ_succ {n : ℕ} (z : Fin n → ℤ) (j : Fin n) : liftZ z j.succ = z j := rfl

lemma liftR_add {n : ℕ} (x y : Fin n → ℝ) (a : Fin (n + 1)) :
    liftR (x + y) a = liftR x a + liftR y a := by
  refine Fin.cases ?_ (fun j => ?_) a <;> simp

lemma liftR_sub {n : ℕ} (x y : Fin n → ℝ) (a : Fin (n + 1)) :
    liftR (x - y) a = liftR x a - liftR y a := by
  refine Fin.cases ?_ (fun j => ?_) a <;> simp

lemma liftR_neg {n : ℕ} (x : Fin n → ℝ) (a : Fin (n + 1)) :
    liftR (-x) a = -liftR x a := by
  refine Fin.cases ?_ (fun j => ?_) a <;> simp

lemma liftR_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) (a : Fin (n + 1)) :
    liftR (c • x) a = c * liftR x a := by
  refine Fin.cases ?_ (fun j => ?_) a <;> simp

lemma liftR_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℝ) (a : Fin (n + 1)) :
    liftR (∑ i ∈ s, f i) a = ∑ i ∈ s, liftR (f i) a := by
  refine Fin.cases ?_ (fun j => ?_) a
  · simp
  · simp [Finset.sum_apply]

lemma liftR_eVec {n : ℕ} (I : Finset (Fin (n + 1))) (a : Fin (n + 1)) :
    liftR (eVec I) a = (if a ∈ I then (1 : ℝ) else 0) - (if (0 : Fin (n + 1)) ∈ I then 1 else 0) := by
  refine Fin.cases ?_ (fun j => ?_) a
  · by_cases h0 : (0 : Fin (n + 1)) ∈ I <;> simp [h0]
  · simp [eVec, eVecInt]

lemma liftZ_eVecInt {n : ℕ} (I : Finset (Fin (n + 1))) (a : Fin (n + 1)) :
    liftZ (eVecInt I) a = (if a ∈ I then (1 : ℤ) else 0) - (if (0 : Fin (n + 1)) ∈ I then 1 else 0) := by
  refine Fin.cases ?_ (fun j => ?_) a
  · by_cases h0 : (0 : Fin (n + 1)) ∈ I <;> simp [h0]
  · simp [eVecInt]

lemma eq_of_liftR_const {n : ℕ} {x y : Fin n → ℝ} {c : ℝ}
    (h : ∀ a : Fin (n + 1), liftR x a = liftR y a + c) : x = y := by
  have hc : c = 0 := by have := h 0; simp at this; linarith
  funext j
  have := h j.succ
  simpa [hc] using this

/-- Existence of a generic strictly increasing positive vector v in R^n. -/
lemma exists_generic_strictMono (n : ℕ) :
    ∃ v : Fin n → ℝ, IsGenericFan n v ∧ StrictMono v ∧ ∀ i : Fin n, 0 < v i := by
  let curve : ℝ → Fin n → ℝ := fun t i => (i.1 + 1 : ℝ) + t ^ (i.1 + 1)
  have hcurve_good : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      StrictMono (curve t) ∧ ∀ i : Fin n, 0 < curve t i := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 / 2 := ht.2
    have hpow_pos : ∀ i : Fin n, 0 < t ^ (i.1 + 1) := fun i => pow_pos ht0 _
    have hpow_lt : ∀ i : Fin n, t ^ (i.1 + 1) < 1 / 2 := by
      intro i
      have h1 : t ^ i.1 ≤ 1 := pow_le_one₀ (le_of_lt ht0) (by linarith)
      have hle : t ^ (i.1 + 1) ≤ t := by
        rw [pow_succ]; nlinarith
      linarith
    refine ⟨fun i j hij => ?_, fun i => by have := hpow_pos i; positivity⟩
    have h1 : (i.1 + 1 : ℝ) + 1 ≤ (j.1 + 1 : ℝ) := by
      have : i.1 + 1 ≤ j.1 := hij
      exact_mod_cast (show i.1 + 1 + 1 ≤ j.1 + 1 by omega)
    have h2 := hpow_lt i
    have h3 := hpow_pos j
    dsimp only [curve]
    linarith
  -- For any proper subspace W of Fin n -> R, {t | curve t in W} is finite.
  have hsub_fin : ∀ W : Submodule ℝ (Fin n → ℝ), W ≠ ⊤ →
      Set.Finite {t : ℝ | curve t ∈ W} := by
    intro W hW
    obtain ⟨u, huW⟩ : ∃ u : Fin n → ℝ, u ∉ W := by
      by_contra h; push_neg at h; exact hW (Submodule.eq_top_iff'.mpr h)
    obtain ⟨V, hcompl⟩ := Submodule.exists_isCompl W
    let pV : (Fin n → ℝ) →ₗ[ℝ] V := Submodule.projectionOnto V W hcompl.symm
    have hpu : (pV u : Fin n → ℝ) ≠ 0 := by
      intro h0
      have hpu0 : pV u = 0 := Subtype.ext h0
      have hu_mem : u ∈ LinearMap.ker pV := hpu0
      rw [Submodule.ker_projectionOnto] at hu_mem
      exact huW hu_mem
    obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, (pV u : Fin n → ℝ) i0 ≠ 0 := by
      by_contra h; push_neg at h; exact hpu (funext h)
    let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj i0).comp (V.subtype.comp pV)
    have hφW : ∀ w ∈ W, φ w = 0 := by
      intro w hw
      have hpw : pV w = 0 := by
        change w ∈ LinearMap.ker pV
        rw [Submodule.ker_projectionOnto]; exact hw
      simp [φ, hpw]
    have hφne : φ ≠ 0 := by
      intro h0
      have := congr_arg (fun f : (Fin n → ℝ) →ₗ[ℝ] ℝ => f u) h0
      simp [φ] at this
      exact hi0 this
    let c : Fin n → ℝ := fun i => φ (Pi.single i 1)
    have hc_ne : ∃ i : Fin n, c i ≠ 0 := by
      by_contra h; push_neg at h
      apply hφne
      ext i
      simpa [c] using h i
    obtain ⟨j0, hj0⟩ := hc_ne
    let P : Polynomial ℝ :=
      Polynomial.C (∑ i : Fin n, c i * (i.1 + 1 : ℝ)) +
      ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i.1 + 1)
    have hPne : P ≠ 0 := by
      intro h0
      have hcoeff : (Polynomial.lcoeff ℝ (j0.1 + 1)) P = 0 := by rw [h0, map_zero]
      dsimp only [P] at hcoeff
      rw [map_add, map_sum (Polynomial.lcoeff ℝ (j0.1 + 1))] at hcoeff
      have hC0 : (Polynomial.lcoeff ℝ (j0.1 + 1))
          (Polynomial.C (∑ i : Fin n, c i * (i.1 + 1 : ℝ))) = 0 := by
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C]; simp
      rw [hC0, zero_add] at hcoeff
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          (Polynomial.lcoeff ℝ (j0.1 + 1)) (Polynomial.C (c i) * Polynomial.X ^ (i.1 + 1)) =
          if i = j0 then c i else 0 := by
        intro i _
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases heq : i = j0
        · subst heq; simp
        · have hne : j0.1 + 1 ≠ i.1 + 1 := fun h => heq (Fin.ext (by omega))
          rw [if_neg hne, if_neg heq, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcoeff
      simp only [Finset.mem_univ, ↓reduceIte] at hcoeff
      exact hj0 hcoeff
    have heval : ∀ t : ℝ, P.eval t = φ (curve t) := by
      intro t
      have hdecomp : curve t = ∑ i : Fin n, curve t i • Pi.single i (1 : ℝ) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hdecomp, map_sum]
      have hsum_eval : Polynomial.eval t (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i.1 + 1)) =
          ∑ i : Fin n, (Polynomial.C (c i) * Polynomial.X ^ (i.1 + 1)).eval t :=
        map_sum (Polynomial.evalRingHom t) _ _
      simp only [map_smul, smul_eq_mul, P, Polynomial.eval_add, Polynomial.eval_C, hsum_eval,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [curve, c]; ring
    apply (P.roots.toFinset.finite_toSet).subset
    intro t htW
    simp only [Set.mem_setOf_eq] at htW
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne,
      Polynomial.IsRoot.def, heval]
    exact hφW _ htW
  -- Collect finitely many proper subspaces W = span σ₁ ⊔ span σ₂
  let pairs := (Finset.univ : Finset (Finset (Finset (Fin (n + 1))))) ×ˢ
    (Finset.univ : Finset (Finset (Finset (Fin (n + 1)))))
  let badPairs := pairs.filter (fun p =>
    Submodule.span ℝ (coneSet p.1) ⊔ Submodule.span ℝ (coneSet p.2) ≠ ⊤)
  have hbad_fin : Set.Finite (⋃ p ∈ (badPairs : Set (Finset (Finset (Fin (n + 1))) × Finset (Finset (Fin (n + 1))))),
      {t : ℝ | curve t ∈ Submodule.span ℝ (coneSet p.1) ⊔ Submodule.span ℝ (coneSet p.2)}) := by
    apply Set.Finite.biUnion badPairs.finite_toSet
    intro p hp
    exact hsub_fin _ (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
  have hinf : (Set.Ioo (0 : ℝ) (1 / 2)).Infinite := Set.Ioo_infinite (by norm_num)
  obtain ⟨t, htIoo, htgood⟩ := (hinf.diff hbad_fin).nonempty
  refine ⟨curve t, ?_, (hcurve_good t htIoo).1, (hcurve_good t htIoo).2⟩
  intro d₁ d₂ σ₁ σ₂ _ _ hne hmem
  apply htgood
  refine Set.mem_biUnion (show (σ₁, σ₂) ∈ (badPairs : Set _) by simp [badPairs, pairs, hne]) hmem

-- Helpers for claims 5 and 6

lemma diffMin_eq_min {n k : ℕ} {M : Matroid (Fin (n + 1))}
    {F : Fin k → Finset (Fin (n + 1))} (hF : IsInitDescFlag M F) (j : Fin k) :
    (F j \ prevFlat F j).min' (diffBlock_nonempty hF j) = (F j).min' (hF.2.1 j) := by
  apply le_antisymm
  · apply Finset.min'_le
    rw [Finset.mem_sdiff]
    refine ⟨Finset.min'_mem _ _, ?_⟩
    unfold prevFlat
    split_ifs with hj
    · intro hmem
      have hlt : (⟨j.1 - 1, by omega⟩ : Fin k) < j := by simp [Fin.lt_def]; omega
      have hmin_lt := hF.2.2.2.2.2 ⟨j.1 - 1, by omega⟩ j (hF.2.1 _) (hF.2.1 _) hlt
      exact not_lt.mpr (Finset.min'_le _ _ hmem) hmin_lt
    · simp
  · exact Finset.min'_le _ _ (Finset.mem_sdiff.mp (Finset.min'_mem _ _)).1

lemma diffMinFin_succ_eq {n k : ℕ} {M : Matroid (Fin (n + 1))}
    {F : Fin k → Finset (Fin (n + 1))} (hF : IsInitDescFlag M F) (j : Fin k) :
    (diffMinFin F hF j).succ = (F j).min' (hF.2.1 j) := by
  ext
  simp only [Fin.val_succ, diffMinFin, diffMin_eq_min hF j]
  have hpos : 0 < ((F j).min' (hF.2.1 j)).1 := hF.2.2.2.2.1 j (hF.2.1 j)
  omega

lemma diffMinFin_strictAnti {n k : ℕ} {M : Matroid (Fin (n + 1))}
    {F : Fin k → Finset (Fin (n + 1))} (hF : IsInitDescFlag M F) :
    StrictAnti (diffMinFin F hF) := by
  intro i j hij
  have h1 := hF.2.2.2.2.2 i j (hF.2.1 i) (hF.2.1 j) hij
  rw [← diffMinFin_succ_eq hF i, ← diffMinFin_succ_eq hF j] at h1
  exact Fin.succ_lt_succ_iff.mp h1

lemma zero_notMem_of_initDescFlag {n k : ℕ} {M : Matroid (Fin (n + 1))}
    {F : Fin k → Finset (Fin (n + 1))} (hF : IsInitDescFlag M F) (j : Fin k) :
    (0 : Fin (n + 1)) ∉ F j := by
  intro h0
  have hle := Finset.min'_le _ _ h0
  have hpos := hF.2.2.2.2.1 j (hF.2.1 j)
  exact not_lt.mpr hle hpos

lemma telescope_initDescFlag {n k : ℕ} {M : Matroid (Fin (n + 1))}
    (hk1 : 1 ≤ k) (v : Fin n → ℝ)
    {F : Fin k → Finset (Fin (n + 1))} (hF : IsInitDescFlag M F) :
    (fun i : Fin n => ∑ j : Fin k, if i.succ ∈ F j \ prevFlat F j then v (diffMinFin F hF j) else 0) =
      (∑ j : Fin (k - 1),
        (v (diffMinFin F hF ⟨j.1, by omega⟩) - v (diffMinFin F hF ⟨j.1 + 1, by omega⟩)) •
          eVec (F ⟨j.1, by omega⟩)) +
      (v (diffMinFin F hF ⟨k - 1, by omega⟩)) • eVec (F ⟨k - 1, by omega⟩) := by
  funext i
  rw [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hmono : ∀ a b : Fin k, a ≤ b → F a ⊆ F b := by
    intro a b hab
    rcases lt_or_eq_of_le hab with hlt | rfl
    · exact (hF.2.2.1 a b hlt).subset
    · exact subset_rfl
  have heVec_val : ∀ j : Fin k, eVec (F j) i = if i.succ ∈ F j then 1 else 0 := by
    intro j
    simp [eVec, eVecInt, zero_notMem_of_initDescFlag hF j]
  by_cases hmem : i.succ ∈ F ⟨k - 1, by omega⟩
  · -- Find smallest index j0 with i.succ ∈ F j0
    have hex : ∃ m : ℕ, ∃ hm : m < k, i.succ ∈ F ⟨m, hm⟩ := ⟨k - 1, by omega, hmem⟩
    let m0 := Nat.find hex
    have hm0_spec := Nat.find_spec hex
    obtain ⟨hm0_lt, hm0_mem⟩ := hm0_spec
    let j0 : Fin k := ⟨m0, hm0_lt⟩
    have hm0_min : ∀ j : Fin k, i.succ ∈ F j ↔ j0 ≤ j := by
      intro j
      constructor
      · intro hj
        have : m0 ≤ j.1 := Nat.find_min' hex ⟨j.2, hj⟩
        exact this
      · intro hle
        exact hmono j0 j hle hm0_mem
    have hblock : ∀ j : Fin k, i.succ ∈ F j \ prevFlat F j ↔ j = j0 := by
      intro j
      rw [Finset.mem_sdiff, hm0_min j]
      constructor
      · rintro ⟨hle, hnot⟩
        by_contra hne
        have hgt : j0.1 < j.1 := lt_of_le_of_ne hle (fun h => hne (Fin.ext h.symm))
        have hjpos : 0 < j.1 := by omega
        have hprev : prevFlat F j = F ⟨j.1 - 1, by omega⟩ := by simp [prevFlat, hjpos]
        rw [hprev, hm0_min] at hnot
        exact hnot (show j0.1 ≤ j.1 - 1 by omega)
      · rintro rfl
        refine ⟨le_rfl, ?_⟩
        unfold prevFlat
        split_ifs with hjpos
        · rw [hm0_min]; dsimp only [j0] at hjpos ⊢; change ¬ m0 ≤ m0 - 1; omega
        · simp
    have hLHS : ∑ j : Fin k, (if i.succ ∈ F j \ prevFlat F j then v (diffMinFin F hF j) else 0) =
        v (diffMinFin F hF j0) := by
      rw [Finset.sum_congr rfl (fun j _ => by rw [if_congr (hblock j) rfl rfl])]
      simp
    rw [hLHS]
    -- Compute RHS by telescoping!
    have hRHS_term : ∀ j : Fin (k - 1),
        ((v (diffMinFin F hF ⟨j.1, by omega⟩) - v (diffMinFin F hF ⟨j.1 + 1, by omega⟩)) •
          eVec (F ⟨j.1, by omega⟩)) i =
        if m0 ≤ j.1 then v (diffMinFin F hF ⟨j.1, by omega⟩) - v (diffMinFin F hF ⟨j.1 + 1, by omega⟩)
        else 0 := by
      intro j
      simp only [Pi.smul_apply, smul_eq_mul, heVec_val, hm0_min]
      change _ * (if m0 ≤ j.1 then (1 : ℝ) else 0) = _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun j _ => hRHS_term j), heVec_val, if_pos hmem, mul_one]
    -- Prove ∑_{j ∈ Fin (k-1), m0 ≤ j} (a j - a (j + 1)) + a (k - 1) = a m0
    let a : ℕ → ℝ := fun m => if h : m < k then v (diffMinFin F hF ⟨m, h⟩) else 0
    have htele : ∀ s : ℕ, s ≤ k - 1 →
        (∑ m ∈ Finset.Ico s (k - 1), (a m - a (m + 1))) + a (k - 1) = a s := by
      intro s hs
      induction hdiff : (k - 1) - s generalizing s with
      | zero =>
        have hseq : s = k - 1 := by omega
        subst hseq; simp
      | succ d ih =>
        have hlt : s < k - 1 := by omega
        rw [Finset.sum_eq_sum_Ico_succ_bot hlt, add_assoc, ih (s + 1) (by omega) (by omega)]
        ring
    have hsum_eq : ∑ j : Fin (k - 1),
        (if m0 ≤ j.1 then v (diffMinFin F hF ⟨j.1, by omega⟩) - v (diffMinFin F hF ⟨j.1 + 1, by omega⟩)
          else 0) =
        ∑ m ∈ Finset.Ico m0 (k - 1), (a m - a (m + 1)) := by
      rw [← Finset.sum_filter]
      symm
      apply Finset.sum_bij (fun m hm => ⟨m, (Finset.mem_Ico.mp hm).2⟩)
      · intro m hm; simp [(Finset.mem_Ico.mp hm).1]
      · intro m₁ _ m₂ _ h; exact congr_arg Fin.val h
      · intro j hj
        have hjm := (Finset.mem_filter.mp hj).2
        exact ⟨j.1, Finset.mem_Ico.mpr ⟨hjm, j.2⟩, rfl⟩
      · intro m hm
        have hm2 := (Finset.mem_Ico.mp hm).2
        simp [a, show m < k by omega, show m + 1 < k by omega]
    rw [hsum_eq]
    have ha_end : v (diffMinFin F hF ⟨k - 1, by omega⟩) = a (k - 1) := by
      simp only [a, dif_pos (show k - 1 < k by omega)]
    have ha_m0 : v (diffMinFin F hF j0) = a m0 := by
      dsimp only [a, j0]; rw [dif_pos hm0_lt]
    rw [ha_end, ha_m0, htele m0 (by omega)]
  · -- i.succ ∉ F ⟨k - 1, _⟩, so i.succ ∉ F j for all j
    have hnone : ∀ j : Fin k, i.succ ∉ F j := fun j hj =>
      hmem (hmono j ⟨k - 1, by omega⟩ (by simp [Fin.le_def]; omega) hj)
    have hLHS : ∑ j : Fin k, (if i.succ ∈ F j \ prevFlat F j then v (diffMinFin F hF j) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      rw [if_neg]; intro h; exact hnone j (Finset.mem_sdiff.mp h).1
    rw [hLHS, heVec_val, if_neg (hnone _), mul_zero, add_zero]
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [Pi.smul_apply, smul_eq_mul, heVec_val, if_neg (hnone _), mul_zero]

lemma converse_display_mem_cone {n r k : ℕ} {M : Matroid (Fin (n + 1))}
    (_ : IsSimpleRank M r) (hk1 : 1 ≤ k) (_ : k ≤ r)
    {v : Fin n → ℝ} (hvmono : StrictMono v) (hvpos : ∀ i : Fin n, 0 < v i)
    {F : Fin k → Finset (Fin (n + 1))} (hF : IsInitDescFlag M F) :
    (fun i : Fin n => ∑ j : Fin k, if i.succ ∈ F j \ prevFlat F j then v (diffMinFin F hF j) else 0) ∈
      coneSet (Finset.univ.image F) := by
  have heq := telescope_initDescFlag hk1 v hF
  rw [heq]
  have hFinj : Function.Injective F := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hF.2.2.1 a b hlt).ne hab
    · exact (hF.2.2.1 b a hgt).ne hab.symm
  let coeff : Fin k → ℝ := fun j =>
    if h : j.1 + 1 < k then
      v (diffMinFin F hF j) - v (diffMinFin F hF ⟨j.1 + 1, h⟩)
    else
      v (diffMinFin F hF j)
  have hcoeff_nn : ∀ j : Fin k, 0 ≤ coeff j := by
    intro j
    dsimp only [coeff]
    split_ifs with h
    · have hlt : diffMinFin F hF ⟨j.1 + 1, h⟩ < diffMinFin F hF j :=
        diffMinFin_strictAnti hF (by simp [Fin.lt_def])
      linarith [hvmono hlt]
    · exact le_of_lt (hvpos _)
  refine ⟨fun G => if h : ∃ j : Fin k, F j = G then coeff (Classical.choose h) else 0, ?_, ?_⟩
  · intro G _
    dsimp only
    split_ifs with h
    · exact hcoeff_nn _
    · exact le_rfl
  · rw [Finset.sum_image (fun a _ b _ hab => hFinj hab)]
    have hsum_eq : ∑ j : Fin k,
        (if h : ∃ j' : Fin k, F j' = F j then coeff (Classical.choose h) else 0) • eVec (F j) =
        ∑ j : Fin k, coeff j • eVec (F j) := by
      apply Finset.sum_congr rfl
      intro j _
      have hex : ∃ j' : Fin k, F j' = F j := ⟨j, rfl⟩
      rw [dif_pos hex, hFinj (Classical.choose_spec hex)]
    rw [hsum_eq]
    -- Split last element k - 1 from Fin k
    have hsplit : ∑ j : Fin k, coeff j • eVec (F j) =
        (∑ j : Fin (k - 1), coeff ⟨j.1, by omega⟩ • eVec (F ⟨j.1, by omega⟩)) +
        coeff ⟨k - 1, by omega⟩ • eVec (F ⟨k - 1, by omega⟩) := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
      change ∑ j : Fin (m + 1), coeff j • eVec (F j) =
        (∑ j : Fin m, coeff ⟨j.1, by omega⟩ • eVec (F ⟨j.1, by omega⟩)) +
        coeff ⟨m, by omega⟩ • eVec (F ⟨m, by omega⟩)
      rw [Fin.sum_univ_castSucc]; rfl
    rw [hsplit]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      have hjlt : j.1 + 1 < k := by omega
      simp [coeff, hjlt]
    · have hnot : ¬ ((k - 1) + 1 < k) := by omega
      simp [coeff, hnot]

theorem refute_claim_5 : ¬ claim_5 := by
  intro h5
  obtain ⟨v, hvgen, hvmono, hvpos⟩ := exists_generic_strictMono 4
  let F : Fin 3 → Finset (Fin 5) :=
    ![({4} : Finset (Fin 5)), ({3, 4} : Finset (Fin 5)), ({2, 3, 4} : Finset (Fin 5))]
  have hF : IsInitDescFlag (unifMatroid 4) F := by
    refine ⟨fun i => unifMatroid_isFlat (F i), ?_, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [F]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [F] <;> decide
    · intro i; fin_cases i <;> simp [F, unifMatroid_rk]
    · intro i _; fin_cases i <;> simp [F] <;> decide
    · intro i j _ _ hij; fin_cases i <;> fin_cases j <;> simp_all [F] <;> decide
  have heq := h5 4 4 3 (unifMatroid 4) (unifMatroid_isSimpleRank 4) (by omega) (by omega) v hvgen hvmono hvpos F hF
  dsimp only at heq
  -- Evaluate at coordinate i = (2 : Fin 4) (so i.succ = (3 : Fin 5))
  have h2 := congr_fun heq (2 : Fin 4)
  have hmin0 : diffMinFin F hF 0 = 3 := by
    apply Fin.succ_injective; rw [diffMinFin_succ_eq hF 0, Finset.min'_eq_iff]
    simp [F]
  have hmin1 : diffMinFin F hF 1 = 2 := by
    apply Fin.succ_injective; rw [diffMinFin_succ_eq hF 1, Finset.min'_eq_iff]
    refine ⟨by simp [F], fun b hb => ?_⟩
    simp only [F, Matrix.cons_val_one, Matrix.cons_val_zero, Finset.mem_insert,
      Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> decide
  have hmin2 : diffMinFin F hF 2 = 1 := by
    apply Fin.succ_injective; rw [diffMinFin_succ_eq hF 2, Finset.min'_eq_iff]
    refine ⟨by simp [F], fun b hb => ?_⟩
    simp only [F, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.tail_cons, Matrix.head_cons, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> decide
  have hLHS : (∑ j : Fin 3,
      if (2 : Fin 4).succ ∈ F j \ prevFlat F j then v (diffMinFin F hF j) else 0) =
      v 2 := by
    rw [Fin.sum_univ_three]
    have h0 : (2 : Fin 4).succ ∉ F 0 \ prevFlat F 0 := by simp [F, prevFlat]
    have h1 : (2 : Fin 4).succ ∈ F 1 \ prevFlat F 1 := by simp [F, prevFlat]
    have h2' : (2 : Fin 4).succ ∉ F 2 \ prevFlat F 2 := by simp [F, prevFlat]
    rw [if_neg h0, if_pos h1, if_neg h2', hmin1]; ring
  have hRHS : ((∑ j : Fin (3 - 2),
      (v (diffMinFin F hF ⟨j.1, by omega⟩) - v (diffMinFin F hF ⟨j.1 + 1, by omega⟩)) •
        eVec (F ⟨j.1, by omega⟩)) +
      (v (diffMinFin F hF ⟨3 - 2, by omega⟩) - v ⟨3 - 1, by omega⟩) •
        eVec (F ⟨3 - 2, by omega⟩) +
      (v (diffMinFin F hF ⟨3 - 1, by omega⟩)) • eVec (F ⟨3 - 1, by omega⟩)) (2 : Fin 4) =
      v 1 := by
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_one]
    have he0 : eVec (F 0) (2 : Fin 4) = 0 := by
      simp [F, eVec, eVecInt]
    have he1 : eVec (F 1) (2 : Fin 4) = 1 := by
      simp [F, eVec, eVecInt]
    have he2 : eVec (F 2) (2 : Fin 4) = 1 := by
      simp [F, eVec, eVecInt]
    change _ * eVec (F 0) (2 : Fin 4) +
      (v (diffMinFin F hF 1) - v 2) * eVec (F 1) (2 : Fin 4) +
      v (diffMinFin F hF 2) * eVec (F 2) (2 : Fin 4) = _
    rw [he0, he1, he2, hmin1, hmin2]
    ring
  rw [hLHS, hRHS] at h2
  have hlt : v 1 < v 2 := hvmono (by decide : (1 : Fin 4) < 2)
  linarith

-- ============================================================================
-- Part 7: Characterization of |Delta_{Trunc_{n-k}(U_n)}|, Proof of claim_4 (Lemma 5.3)
-- ============================================================================

/-- Minimum value of liftR y over Fin (n + 1). -/
def minLift {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (liftR y)

lemma minLift_le {n : ℕ} (y : Fin n → ℝ) (a : Fin (n + 1)) : minLift y ≤ liftR y a :=
  Finset.inf'_le (liftR y) (Finset.mem_univ a)

lemma exists_eq_minLift {n : ℕ} (y : Fin n → ℝ) : ∃ a : Fin (n + 1), liftR y a = minLift y := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (liftR y)
  exact ⟨a, ha.symm⟩

lemma topCone_truncUnif_iff {n d : ℕ} (hd : d ≤ n) (σ : Finset (Finset (Fin (n + 1)))) :
    IsTopCone (truncMatroid (unifMatroid n) d) d σ ↔
      IsConeChain n d σ ∧ ∀ I ∈ σ, I.card ≤ d := by
  unfold IsTopCone
  constructor
  · rintro ⟨hch, hfl⟩
    refine ⟨hch, fun I hI => ?_⟩
    have h1 := hfl I hI
    rw [truncMatroid_isFlat_iff (unifMatroid_isSimpleRank n) hd] at h1
    rcases h1 with hIu | ⟨_, hle⟩
    · exact absurd hIu (hch.2.1 I hI).2
    · rwa [unifMatroid_rk] at hle
  · rintro ⟨hch, hcard⟩
    refine ⟨hch, fun I hI => ?_⟩
    rw [truncMatroid_isFlat_iff (unifMatroid_isSimpleRank n) hd]
    right
    exact ⟨unifMatroid_isFlat I, by rw [unifMatroid_rk]; exact hcard I hI⟩

lemma topCone_truncUnif_cards {n d : ℕ} (hd : d ≤ n) {σ : Finset (Finset (Fin (n + 1)))}
    (hσ : IsTopCone (truncMatroid (unifMatroid n) d) d σ) :
    (∀ I ∈ σ, ∀ J ∈ σ, I.card = J.card → I = J) ∧
    (∀ m, 1 ≤ m → m ≤ d → ∃! I ∈ σ, I.card = m) := by
  have hfl := (topCone_truncUnif_iff hd σ).mp hσ
  have hinj : Set.InjOn Finset.card (σ : Set (Finset (Fin (n + 1)))) := by
    intro I hI J hJ hcard
    rcases hfl.1.2.2 I hI J hJ with hIJ | hJI
    · exact Finset.eq_of_subset_of_card_le hIJ (le_of_eq hcard.symm)
    · exact (Finset.eq_of_subset_of_card_le hJI (le_of_eq hcard)).symm
  refine ⟨fun I hI J hJ hc => hinj hI hJ hc, ?_⟩
  have hsub : σ.image Finset.card ⊆ Finset.Icc 1 d := by
    intro m hm
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (hfl.1.2.1 I hI).1, hfl.2 I hI⟩
  have hcard_eq : (σ.image Finset.card).card = (Finset.Icc 1 d).card := by
    rw [Finset.card_image_of_injOn hinj, hfl.1.1, Nat.card_Icc]; omega
  have heq : σ.image Finset.card = Finset.Icc 1 d :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
  intro m hm1 hmd
  have hmem : m ∈ σ.image Finset.card := by rw [heq]; exact Finset.mem_Icc.mpr ⟨hm1, hmd⟩
  obtain ⟨I, hI, hIm⟩ := Finset.mem_image.mp hmem
  exact ⟨I, ⟨hI, hIm⟩, fun J ⟨hJ, hJm⟩ => hinj hJ hI (hJm.trans hIm.symm)⟩

/-- Construct a chain of cards 1..d inside T containing y when all a ∉ T achieve minLift y. -/
lemma exists_topCone_of_compl_min {n : ℕ} :
    ∀ (d : ℕ), d ≤ n → ∀ (T : Finset (Fin (n + 1))), T.card = d →
      ∀ (y : Fin n → ℝ), (∀ a : Fin (n + 1), a ∉ T → liftR y a = minLift y) →
      ∃ σ : Finset (Finset (Fin (n + 1))),
        IsTopCone (truncMatroid (unifMatroid n) d) d σ ∧
        (∀ I ∈ σ, I ⊆ T) ∧
        y ∈ coneSet σ := by
  intro d
  induction d with
  | zero =>
    intro _ T hTcard y hy
    have hT0 : T = ∅ := Finset.card_eq_zero.mp hTcard
    subst hT0
    refine ⟨∅, (topCone_truncUnif_iff (Nat.zero_le n) ∅).mpr ⟨⟨rfl, by simp, by simp⟩, by simp⟩,
      by simp, ?_⟩
    have hy0 : y = 0 := by
      have h0 : minLift y = 0 := by
        have := hy 0 (by simp); simpa using this.symm
      funext j
      have := hy j.succ (by simp)
      simpa [h0] using this
    rw [hy0]
    exact ⟨fun _ => 0, by simp, by simp⟩
  | succ d ih =>
    intro hdn T hTcard y hy
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    have hTprop : T ≠ Finset.univ := by
      intro h; rw [h, Finset.card_univ, Fintype.card_fin] at hTcard; omega
    obtain ⟨a0, ha0T, ha0min⟩ := Finset.exists_min_image T (liftR y) hTne
    let cT : ℝ := liftR y a0 - minLift y
    have hcT_nn : 0 ≤ cT := sub_nonneg.mpr (minLift_le y a0)
    let T' : Finset (Fin (n + 1)) := T.erase a0
    have hT'card : T'.card = d := by rw [Finset.card_erase_of_mem ha0T, hTcard]; simp
    let y' : Fin n → ℝ := y - cT • eVec T
    let shift : ℝ := minLift y + cT * (if (0 : Fin (n + 1)) ∈ T then (1 : ℝ) else 0)
    have hy'_ge : ∀ a : Fin (n + 1), shift ≤ liftR y' a := by
      intro a
      simp only [y', liftR_sub, liftR_smul, liftR_eVec, shift]
      by_cases haT : a ∈ T
      · rw [if_pos haT]
        have := ha0min a haT
        dsimp only [cT]; linarith
      · rw [if_neg haT, hy a haT]
        linarith
    have hy'_eq : ∀ a : Fin (n + 1), a ∉ T' → liftR y' a = shift := by
      intro a haT'
      simp only [y', liftR_sub, liftR_smul, liftR_eVec, shift]
      by_cases ha0 : a = a0
      · subst ha0; rw [if_pos ha0T]; dsimp only [cT]; ring
      · have haT : a ∉ T := fun h => haT' (Finset.mem_erase.mpr ⟨ha0, h⟩)
        rw [if_neg haT, hy a haT]; ring
    have hmin_y' : minLift y' = shift := by
      apply le_antisymm
      · calc minLift y' ≤ liftR y' a0 := minLift_le y' a0
          _ = shift := hy'_eq a0 (Finset.notMem_erase a0 T)
      · exact Finset.le_inf' _ _ (fun a _ => hy'_ge a)
    obtain ⟨σ', hσ'top, hσ'sub, ⟨c', hc'nn, hy'eq⟩⟩ :=
      ih (by omega) T' hT'card y' (fun a ha => by rw [hy'_eq a ha, hmin_y'])
    have hσ'ch := ((topCone_truncUnif_iff (by omega) σ').mp hσ'top).1
    have hTnot : T ∉ σ' := by
      intro hTmem
      have hsub := hσ'sub T hTmem
      have : a0 ∈ T' := hsub ha0T
      exact (Finset.notMem_erase a0 T) this
    refine ⟨insert T σ', ?_, ?_, ?_⟩
    · rw [topCone_truncUnif_iff hdn]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hTnot, hσ'ch.1]
      · intro I hI
        rcases Finset.mem_insert.mp hI with hIT | hI'
        · rw [hIT]; exact ⟨hTne, hTprop⟩
        · exact hσ'ch.2.1 I hI'
      · intro I hI J hJ
        rcases Finset.mem_insert.mp hI with hIT | hI' <;>
        rcases Finset.mem_insert.mp hJ with hJT | hJ'
        · rw [hIT, hJT]; exact Or.inl subset_rfl
        · rw [hIT]; exact Or.inr ((hσ'sub J hJ').trans (Finset.erase_subset a0 T))
        · rw [hJT]; exact Or.inl ((hσ'sub I hI').trans (Finset.erase_subset a0 T))
        · exact hσ'ch.2.2 I hI' J hJ'
      · intro I hI
        rcases Finset.mem_insert.mp hI with hIT | hI'
        · rw [hIT]; omega
        · exact le_trans (Finset.card_le_card ((hσ'sub I hI').trans (Finset.erase_subset a0 T))) (by omega)
    · intro I hI
      rcases Finset.mem_insert.mp hI with hIT | hI'
      · rw [hIT]
      · exact (hσ'sub I hI').trans (Finset.erase_subset a0 T)
    · refine ⟨fun I => if I = T then cT else c' I, ?_, ?_⟩
      · intro I hI
        dsimp only
        rcases Finset.mem_insert.mp hI with hIT | hI'
        · rw [if_pos hIT]; exact hcT_nn
        · have hne : I ≠ T := fun h => hTnot (h ▸ hI')
          rw [if_neg hne]; exact hc'nn I hI'
      · rw [Finset.sum_insert hTnot]
        dsimp only
        rw [if_pos rfl]
        have hsum' : ∑ I ∈ σ', (if I = T then cT else c' I) • eVec I = ∑ I ∈ σ', c' I • eVec I := by
          apply Finset.sum_congr rfl
          intro I hI
          have hne : I ≠ T := fun h => hTnot (h ▸ hI)
          rw [if_neg hne]
        rw [hsum', ← hy'eq]
        dsimp only [y']; abel

lemma mem_truncUnifSupport_iff {n k : ℕ} (hkn : k ≤ n) (y : Fin n → ℝ) :
    y ∈ truncUnifSupport n k ↔
      k + 1 ≤ (Finset.univ.filter (fun a : Fin (n + 1) => liftR y a = minLift y)).card := by
  constructor
  · intro hy
    simp only [truncUnifSupport, Set.mem_iUnion] at hy
    obtain ⟨σ, hσtop, c, hc, rfl⟩ := hy
    by_cases hnk : n - k = 0
    · have hk : k = n := by omega
      have hch := ((topCone_truncUnif_iff (Nat.sub_le n k) σ).mp hσtop).1
      have hσ0 : σ = ∅ := Finset.card_eq_zero.mp (by rw [hch.1, hnk])
      subst hσ0
      have hmin0 : minLift (0 : Fin n → ℝ) = 0 := by
        apply le_antisymm (minLift_le 0 0)
        exact Finset.le_inf' _ _ (fun a _ => by cases a using Fin.cases <;> simp)
      have hfilt : Finset.univ.filter (fun a : Fin (n + 1) => liftR (0 : Fin n → ℝ) a = minLift (0 : Fin n → ℝ)) =
          Finset.univ := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmin0]
        cases a using Fin.cases <;> simp
      rw [Finset.sum_empty, hfilt, Finset.card_univ, Fintype.card_fin, hk]
    · have hpos : 1 ≤ n - k := Nat.pos_of_ne_zero hnk
      obtain ⟨Itop, ⟨hItop_mem, hItop_card⟩, _⟩ :=
        (topCone_truncUnif_cards (Nat.sub_le n k) hσtop).2 (n - k) hpos le_rfl
      have hch := ((topCone_truncUnif_iff (Nat.sub_le n k) σ).mp hσtop).1
      have hmax : ∀ I ∈ σ, I ⊆ Itop := by
        intro I hI
        rcases hch.2.2 I hI Itop hItop_mem with h1 | h2
        · exact h1
        · have hle : I.card ≤ n - k := ((topCone_truncUnif_iff (Nat.sub_le n k) σ).mp hσtop).2 I hI
          exact (Finset.eq_of_subset_of_card_le h2 (by omega)).symm.subset
      let base : ℝ := - ∑ I ∈ σ, if (0 : Fin (n + 1)) ∈ I then c I else 0
      have hge : ∀ a : Fin (n + 1), base ≤ liftR (∑ I ∈ σ, c I • eVec I) a := by
        intro a
        rw [liftR_sum]
        dsimp only [base]
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_le_sum
        intro I hI
        rw [liftR_smul, liftR_eVec]
        have hci := hc I hI
        by_cases ha : a ∈ I <;> by_cases h0 : (0 : Fin (n + 1)) ∈ I <;> simp [ha, h0] <;> linarith
      have heq_out : ∀ a : Fin (n + 1), a ∉ Itop → liftR (∑ I ∈ σ, c I • eVec I) a = base := by
        intro a ha
        rw [liftR_sum]
        dsimp only [base]
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro I hI
        have haI : a ∉ I := fun h => ha (hmax I hI h)
        rw [liftR_smul, liftR_eVec, if_neg haI]
        by_cases h0 : (0 : Fin (n + 1)) ∈ I <;> simp [h0]
      have hcompl_card : (Finset.univ \ Itop).card = k + 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ Itop), Finset.card_univ, Fintype.card_fin, hItop_card]
        omega
      obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ Itop).card)
      have ha0_out : a0 ∉ Itop := (Finset.mem_sdiff.mp ha0).2
      have hmin_eq : minLift (∑ I ∈ σ, c I • eVec I) = base := by
        apply le_antisymm
        · calc minLift _ ≤ liftR _ a0 := minLift_le _ a0
            _ = base := heq_out a0 ha0_out
        · exact Finset.le_inf' _ _ (fun a _ => hge a)
      have hsub : Finset.univ \ Itop ⊆
          Finset.univ.filter (fun a : Fin (n + 1) =>
            liftR (∑ I ∈ σ, c I • eVec I) a = minLift (∑ I ∈ σ, c I • eVec I)) := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmin_eq]
        exact heq_out a (Finset.mem_sdiff.mp ha).2
      calc k + 1 = (Finset.univ \ Itop).card := hcompl_card.symm
        _ ≤ _ := Finset.card_le_card hsub
  · intro hcard
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
    let T := Finset.univ \ S
    have hTcard : T.card = n - k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hScard]
      omega
    have hyT : ∀ a : Fin (n + 1), a ∉ T → liftR y a = minLift y := by
      intro a ha
      have haS : a ∈ S := by
        by_contra h; exact ha (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, h⟩)
      exact (Finset.mem_filter.mp (hSsub haS)).2
    obtain ⟨σ, hσtop, _, hyσ⟩ := exists_topCone_of_compl_min (n - k) (Nat.sub_le n k) T hTcard y hyT
    exact Set.mem_iUnion₂.mpr ⟨σ, hσtop, hyσ⟩

/-- Helper: span of coneSet σ has dimension at most σ.card. -/
lemma finrank_span_coneSet_le {n : ℕ} (σ : Finset (Finset (Fin (n + 1)))) :
    Module.finrank ℝ (Submodule.span ℝ (coneSet σ)) ≤ σ.card := by
  let φ : (σ → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun c => ∑ F : σ, c F • eVec F.1
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [Finset.smul_sum, smul_smul] }
  have hsub : Submodule.span ℝ (coneSet σ) ≤ LinearMap.range φ := by
    rw [Submodule.span_le]
    rintro x ⟨c, _, rfl⟩
    refine ⟨fun F => c F.1, ?_⟩
    dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_attach σ (fun F => c F • eVec F)
  calc Module.finrank ℝ (Submodule.span ℝ (coneSet σ))
      ≤ Module.finrank ℝ (LinearMap.range φ) := Submodule.finrank_mono hsub
    _ ≤ Module.finrank ℝ (σ → ℝ) := LinearMap.finrank_range_le φ
    _ = Fintype.card σ := Module.finrank_pi ℝ
    _ = σ.card := Fintype.card_coe σ

/-- Helper: if IsGenericFan n v and y ∈ coneSet σI ∩ ((-·) '' coneSet σF + v) with
    σI.card + σF.card = n, then every coefficient in y = ∑ I ∈ σI, c I • eVec I is strictly positive. -/
lemma coeff_pos_of_generic {n d₁ d₂ : ℕ} {v : Fin n → ℝ} (hv : IsGenericFan n v)
    {σ₁ σ₂ : Finset (Finset (Fin (n + 1)))}
    (hσ₁ : IsConeChain n d₁ σ₁) (hσ₂ : IsConeChain n d₂ σ₂) (hsum : d₁ + d₂ = n)
    {c₁ c₂ : Finset (Fin (n + 1)) → ℝ}
    (hc₁ : ∀ I ∈ σ₁, 0 ≤ c₁ I) (hc₂ : ∀ F ∈ σ₂, 0 ≤ c₂ F)
    (heq : ∑ I ∈ σ₁, c₁ I • eVec I = - (∑ F ∈ σ₂, c₂ F • eVec F) + v) :
    ∀ I ∈ σ₁, 0 < c₁ I := by
  intro I0 hI0
  rcases lt_or_eq_of_le (hc₁ I0 hI0) with hpos | hzero
  · exact hpos
  · exfalso
    let σ₁' := σ₁.erase I0
    have hch' : IsConeChain n (d₁ - 1) σ₁' := by
      refine ⟨by rw [Finset.card_erase_of_mem hI0, hσ₁.1],
        fun I hI => hσ₁.2.1 I (Finset.mem_of_mem_erase hI),
        fun I hI J hJ => hσ₁.2.2 I (Finset.mem_of_mem_erase hI) J (Finset.mem_of_mem_erase hJ)⟩
    have hy_mem : ∑ I ∈ σ₁, c₁ I • eVec I ∈ coneSet σ₁' := by
      refine ⟨c₁, fun I hI => hc₁ I (Finset.mem_of_mem_erase hI), ?_⟩
      rw [← Finset.add_sum_erase _ _ hI0, ← hzero, zero_smul, zero_add]
    have hx_mem : ∑ F ∈ σ₂, c₂ F • eVec F ∈ coneSet σ₂ := ⟨c₂, hc₂, rfl⟩
    have hv_mem : v ∈ Submodule.span ℝ (coneSet σ₁') ⊔ Submodule.span ℝ (coneSet σ₂) := by
      have hv_eq : v = (∑ I ∈ σ₁, c₁ I • eVec I) + (∑ F ∈ σ₂, c₂ F • eVec F) := by
        rw [heq]; abel
      rw [hv_eq]
      exact Submodule.add_mem_sup (Submodule.subset_span hy_mem) (Submodule.subset_span hx_mem)
    have hne_top : Submodule.span ℝ (coneSet σ₁') ⊔ Submodule.span ℝ (coneSet σ₂) ≠ ⊤ := by
      intro htop
      have hfin := Submodule.finrank_sup_add_finrank_inf_eq
        (Submodule.span ℝ (coneSet σ₁')) (Submodule.span ℝ (coneSet σ₂))
      rw [htop, finrank_top, Module.finrank_fin_fun] at hfin
      have h1 := finrank_span_coneSet_le σ₁'
      have h2 := finrank_span_coneSet_le σ₂
      have hc1' : σ₁'.card = d₁ - 1 := hch'.1
      have hc2' : σ₂.card = d₂ := hσ₂.1
      have hd1_pos : 1 ≤ d₁ := by
        rw [← hσ₁.1]; exact Finset.card_pos.mpr ⟨I0, hI0⟩
      omega
    exact hv (d₁ - 1) d₂ σ₁' σ₂ hch' hσ₂ hne_top hv_mem

/-- Helper: Strict superlevel property for a cone chain with all coefficients strictly positive. -/
lemma liftR_strict_superlevel {n d : ℕ} {σ : Finset (Finset (Fin (n + 1)))}
    (hσ : IsConeChain n d σ) {c : Finset (Fin (n + 1)) → ℝ}
    (hc : ∀ I ∈ σ, 0 < c I) {I : Finset (Fin (n + 1))} (hI : I ∈ σ)
    {a b : Fin (n + 1)} (ha : a ∈ I) (hb : b ∉ I) :
    liftR (∑ J ∈ σ, c J • eVec J) b < liftR (∑ J ∈ σ, c J • eVec J) a := by
  rw [liftR_sum, liftR_sum]
  apply Finset.sum_lt_sum
  · intro J hJ
    rw [liftR_smul, liftR_smul, liftR_eVec, liftR_eVec]
    have hcj := hc J hJ
    rcases hσ.2.2 I hI J hJ with hIJ | hJI
    · have haJ : a ∈ J := hIJ ha
      by_cases hbJ : b ∈ J <;> by_cases h0J : (0 : Fin (n + 1)) ∈ J <;> simp [haJ, hbJ, h0J] <;> linarith
    · have hbJ : b ∉ J := fun h => hb (hJI h)
      by_cases haJ : a ∈ J <;> by_cases h0J : (0 : Fin (n + 1)) ∈ J <;> simp [haJ, hbJ, h0J] <;> linarith
  · refine ⟨I, hI, ?_⟩
    rw [liftR_smul, liftR_smul, liftR_eVec, liftR_eVec, if_pos ha, if_neg hb]
    have hci := hc I hI
    by_cases h0I : (0 : Fin (n + 1)) ∈ I <;> simp [h0I] <;> linarith

lemma eVecInt_mem_coneLattice {n : ℕ} {σ : Finset (Finset (Fin (n + 1)))}
    {I : Finset (Fin (n + 1))} (hI : I ∈ σ) :
    eVecInt I ∈ sublatticeOfCone (coneSet σ) := by
  apply AddSubgroup.subset_closure
  exact eVec_mem_coneSet hI

lemma neg_eVecInt_mem_negConeLattice {n : ℕ} {σ : Finset (Finset (Fin (n + 1)))}
    {F : Finset (Fin (n + 1))} (hF : F ∈ σ) :
    -eVecInt F ∈ sublatticeOfCone ((fun x => -x) '' coneSet σ) := by
  apply AddSubgroup.subset_closure
  refine ⟨eVec F, eVec_mem_coneSet hF, ?_⟩
  funext j; simp [eVec]

lemma eVecInt_eq_sum_single {n : ℕ} {S : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∉ S) :
    eVecInt S = ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.succ ∈ S), Pi.single j (1 : ℤ) := by
  funext i
  rw [Finset.sum_apply]
  simp only [eVecInt, h0, ↓reduceIte, sub_zero]
  by_cases hi : i.succ ∈ S
  · rw [if_pos hi, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) hnot
  · rw [if_neg hi]
    symm; apply Finset.sum_eq_zero
    intro j hj
    have hji : i ≠ j := fun h => hi (h ▸ (Finset.mem_filter.mp hj).2)
    simp [Pi.single_eq_of_ne hji]

theorem prove_claim_4 : claim_4 := by
  intro n r k M hM hkr v hvgen hvmono hvpos F hFflat_tr hFne hFss hFrk_tr
  dsimp only
  have hkn : k ≤ n := hkr.trans hM.le_n
  -- Each F i is a proper flat of M of rank i.1 + 1
  have hFprop : ∀ i : Fin k, F i ≠ Finset.univ := by
    intro i h
    have hr := hFrk_tr i
    rw [h, truncMatroid_rk hM.1, rk_univ hM] at hr
    omega
  have hFflat : ∀ i : Fin k, M.IsFlat (F i : Set (Fin (n + 1))) := by
    intro i
    have h1 := hFflat_tr i
    rw [truncMatroid_isFlat_iff hM hkr] at h1
    exact (h1.resolve_left (hFprop i)).1
  have hFrk : ∀ i : Fin k, rk M (F i) = i.1 + 1 := by
    intro i
    have h1 := hFflat_tr i
    rw [truncMatroid_isFlat_iff hM hkr] at h1
    have hle := (h1.resolve_left (hFprop i)).2
    have hr := hFrk_tr i
    rw [truncMatroid_rk hM.1] at hr
    omega
  have hFinj : Function.Injective F := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hFss a b hlt).ne hab
    · exact (hFss b a hgt).ne hab.symm
  have hFmono : ∀ a b : Fin k, a ≤ b → F a ⊆ F b := by
    intro a b hab
    rcases lt_or_eq_of_le hab with hlt | rfl
    · exact (hFss a b hlt).subset
    · exact subset_rfl
  let σF : Finset (Finset (Fin (n + 1))) := Finset.univ.image F
  have hσFch : IsConeChain n k σF := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hFinj, Finset.card_univ, Fintype.card_fin]
    · intro G hG
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hG
      exact ⟨hFne i, hFprop i⟩
    · intro G₁ hG₁ G₂ hG₂
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hG₁
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hG₂
      rcases le_total i j with hij | hji
      · exact Or.inl (hFmono i j hij)
      · exact Or.inr (hFmono j i hji)
  let negConeF : Set (Fin n → ℝ) := (fun x => -x) '' coneSet σF
  let inter : Set (Fin n → ℝ) := truncUnifSupport n k ∩ ((fun x => x + v) '' negConeF)
  -- Define the k + 1 disjoint nonempty blocks B 0, ..., B k partitioning Fin (n + 1)
  let B : Fin (k + 1) → Finset (Fin (n + 1)) := fun j =>
    if hj : j.1 < k then F ⟨j.1, hj⟩ \ prevFlat F ⟨j.1, hj⟩
    else if hk0 : 0 < k then Finset.univ \ F ⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩
    else Finset.univ
  have hBne : ∀ j : Fin (k + 1), (B j).Nonempty := by
    intro j
    dsimp only [B]
    split_ifs with hj hk0
    · by_cases hj0 : 0 < j.1
      · simp only [prevFlat, hj0, ↓reduceDIte]
        have hlt : (⟨j.1 - 1, by omega⟩ : Fin k) < ⟨j.1, hj⟩ := show j.1 - 1 < j.1 by omega
        exact Finset.sdiff_nonempty.mpr (fun h => (hFss _ _ hlt).ne (Finset.Subset.antisymm (hFss _ _ hlt).subset h))
      · simp only [prevFlat, hj0, ↓reduceDIte, Finset.sdiff_empty]
        exact hFne ⟨j.1, hj⟩
    · rw [Finset.sdiff_nonempty]
      intro h; exact hFprop ⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩ (Finset.Subset.antisymm (Finset.subset_univ _) h)
    · exact Finset.univ_nonempty
  have hBpart : ∀ a : Fin (n + 1), ∃! j : Fin (k + 1), a ∈ B j := by
    intro a
    by_cases hex : ∃ m : ℕ, ∃ hm : m < k, a ∈ F ⟨m, hm⟩
    · let m0 := Nat.find hex
      obtain ⟨hm0_lt, hm0_mem⟩ := Nat.find_spec hex
      have hm0_min : ∀ i : Fin k, a ∈ F i ↔ m0 ≤ i.1 := by
        intro i
        constructor
        · intro hi; exact Nat.find_min' hex ⟨i.2, hi⟩
        · intro hle; exact hFmono ⟨m0, hm0_lt⟩ i hle hm0_mem
      refine ⟨⟨m0, by omega⟩, ?_, ?_⟩
      · dsimp only [B]; rw [dif_pos hm0_lt, Finset.mem_sdiff]
        refine ⟨hm0_mem, ?_⟩
        unfold prevFlat
        split_ifs with hm0p
        · rw [hm0_min]; dsimp at hm0p ⊢; omega
        · simp
      · intro j hj
        dsimp only [B] at hj
        split_ifs at hj with hjk hk0
        · rw [Finset.mem_sdiff, hm0_min] at hj
          ext
          by_contra hne
          have hgt : m0 < j.1 := lt_of_le_of_ne hj.1 (fun h => hne h.symm)
          have hjpos : 0 < j.1 := by omega
          have hprev : prevFlat F ⟨j.1, hjk⟩ = F ⟨j.1 - 1, by omega⟩ := by simp [prevFlat, hjpos]
          rw [hprev, hm0_min] at hj
          dsimp at hj; omega
        · exfalso
          have ha_top : a ∈ F ⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩ :=
            (hm0_min ⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩).mpr (by dsimp; omega)
          exact (Finset.mem_sdiff.mp hj).2 ha_top
        · omega
    · refine ⟨⟨k, Nat.lt_succ_self k⟩, ?_, ?_⟩
      · dsimp only [B]; rw [dif_neg (Nat.lt_irrefl k)]
        split_ifs with hk0
        · rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ a, fun h => hex ⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one, h⟩⟩
        · exact Finset.mem_univ a
      · intro j hj
        dsimp only [B] at hj
        split_ifs at hj with hjk hk0
        · exfalso; exact hex ⟨j.1, hjk, (Finset.mem_sdiff.mp hj).1⟩
        · exact Fin.ext (by dsimp; have := j.isLt; omega)
        · exact Fin.ext (by dsimp; have := j.isLt; omega)
  have hBmem_F : ∀ (j : Fin (k + 1)) (i : Fin k) (a : Fin (n + 1)), a ∈ B j → (a ∈ F i ↔ j.1 ≤ i.1) := by
    intro j i a haB
    dsimp only [B] at haB
    split_ifs at haB with hjk hk0
    · rw [Finset.mem_sdiff] at haB
      constructor
      · intro haFi
        by_contra hlt; push_neg at hlt
        have hjpos : 0 < j.1 := by omega
        have hprev : prevFlat F ⟨j.1, hjk⟩ = F ⟨j.1 - 1, by omega⟩ := by simp [prevFlat, hjpos]
        exact haB.2 (hprev ▸ hFmono i ⟨j.1 - 1, by omega⟩ (by simp [Fin.le_def]; omega) haFi)
      · intro hle
        exact hFmono ⟨j.1, hjk⟩ i hle haB.1
    · constructor
      · intro haFi
        exfalso
        exact (Finset.mem_sdiff.mp haB).2 (hFmono i ⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩ (by simp [Fin.le_def]; omega) haFi)
      · intro hle; omega
    · omega
  -- Key forward analysis of ANY point y ∈ inter:
  have hforward : ∀ y ∈ inter,
      let cond3 : Prop :=
        (∀ (i : Fin k) (h : (F i).Nonempty), 0 < (F i).min' h) ∧
        (∀ (i j : Fin k) (hi : (F i).Nonempty) (hj : (F j).Nonempty),
          i < j → (F j).min' hj < (F i).min' hi)
      cond3 ∧
      minLift y = 0 ∧
      (∀ j : Fin k, ∀ a ∈ B ⟨j.1, by omega⟩, liftR y a = liftR v a - liftR v ((B ⟨j.1, by omega⟩).min' (hBne _))) ∧
      (∀ a ∈ B ⟨k, Nat.lt_succ_self k⟩, liftR y a = liftR v a) := by
    intro y hy
    have hy_supp : y ∈ truncUnifSupport n k := hy.1
    obtain ⟨nx, ⟨x, ⟨c, hc, rfl⟩, rfl⟩, rfl⟩ := hy.2
    have hcard_min : k + 1 ≤ (Finset.univ.filter (fun a : Fin (n + 1) =>
        liftR (- (∑ G ∈ σF, c G • eVec G) + v) a = minLift _)).card :=
      (mem_truncUnifSupport_iff hkn _).mp hy_supp
    set x := ∑ G ∈ σF, c G • eVec G
    set y := -x + v
    let Mset := Finset.univ.filter (fun a : Fin (n + 1) => liftR y a = minLift y)
    have hMcard : k + 1 ≤ Mset.card := hcard_min
    -- On each block B j, liftR x a is constant!
    obtain ⟨s, hs0, _⟩ := hBpart 0
    let cx : Fin (k + 1) → ℝ := fun j =>
      ∑ i : Fin k, c (F i) * ((if j.1 ≤ i.1 then (1 : ℝ) else 0) - (if s.1 ≤ i.1 then 1 else 0))
    have hx_const : ∀ (j : Fin (k + 1)) (a : Fin (n + 1)), a ∈ B j → liftR x a = cx j := by
      intro j a haB
      dsimp only [x, σF]
      rw [Finset.sum_image (fun p _ q _ hpq => hFinj hpq), liftR_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [liftR_smul, liftR_eVec, if_congr (hBmem_F j i a haB) rfl rfl,
        if_congr (hBmem_F s i 0 hs0) rfl rfl]
    have hcx_anti : ∀ j₁ j₂ : Fin (k + 1), j₁ ≤ j₂ → cx j₂ ≤ cx j₁ := by
      intro j₁ j₂ hle
      apply Finset.sum_le_sum
      intro i _
      have hci : 0 ≤ c (F i) := hc (F i) (Finset.mem_image_of_mem F (Finset.mem_univ i))
      by_cases h1 : j₁.1 ≤ i.1 <;> by_cases h2 : j₂.1 ≤ i.1 <;> by_cases hs : s.1 ≤ i.1 <;>
        simp [h1, h2, hs]
      · linarith
      · linarith
      · omega
      · omega
    have hcx_s : cx s = 0 := by
      dsimp only [cx]; apply Finset.sum_eq_zero; intro i _; ring
    have hliftv_strictMono : StrictMono (liftR v) := by
      intro a b hab
      revert hab
      refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;> intro hab
      · exact absurd hab (lt_irrefl _)
      · simpa using hvpos j
      · exact absurd hab (not_lt.mpr (Fin.zero_le _))
      · exact hvmono (Fin.succ_lt_succ_iff.mp hab)
    -- In EVERY block B j, liftR y is strictly increasing, so |Mset ∩ B j| ≤ 1!
    have hBlock_le_one : ∀ j : Fin (k + 1), (Mset ∩ B j).card ≤ 1 := by
      intro j
      rw [Finset.card_le_one]
      intro a ha b hb
      have haM := (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).2
      have haB := (Finset.mem_inter.mp ha).2
      have hbM := (Finset.mem_filter.mp (Finset.mem_inter.mp hb).1).2
      have hbB := (Finset.mem_inter.mp hb).2
      have hya : liftR y a = liftR v a - cx j := by
        dsimp only [y]; rw [liftR_add, liftR_neg, hx_const j a haB]; ring
      have hyb : liftR y b = liftR v b - cx j := by
        dsimp only [y]; rw [liftR_add, liftR_neg, hx_const j b hbB]; ring
      have hvab : liftR v a = liftR v b := by linarith
      exact hliftv_strictMono.injective hvab
    -- Sum of |Mset ∩ B j| equals |Mset| >= k + 1, so each |Mset ∩ B j| = 1!
    have hMsum : ∑ j : Fin (k + 1), (Mset ∩ B j).card = Mset.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext a
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        constructor
        · rintro ⟨_, haM, _⟩; exact haM
        · intro haM; obtain ⟨j, hj, _⟩ := hBpart a; exact ⟨j, haM, hj⟩
      · intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro a h1 h2
        have h1B := (Finset.mem_inter.mp h1).2
        have h2B := (Finset.mem_inter.mp h2).2
        obtain ⟨j0, _, huniq⟩ := hBpart a
        exact hne ((huniq j₁ h1B).trans (huniq j₂ h2B).symm)
    have hBlock_eq_one : ∀ j : Fin (k + 1), (Mset ∩ B j).card = 1 := by
      intro j
      by_contra hne
      have hlt : (Mset ∩ B j).card < 1 := lt_of_le_of_ne (hBlock_le_one j) hne
      have hsum_lt : ∑ i : Fin (k + 1), (Mset ∩ B i).card < ∑ _i : Fin (k + 1), 1 :=
        Finset.sum_lt_sum (fun i _ => hBlock_le_one i) ⟨j, Finset.mem_univ j, hlt⟩
      rw [hMsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum_lt
      omega
    -- In EVERY block B j, the unique element of Mset ∩ B j MUST be (B j).min' (hBne j)!
    have hmin_in_Mset : ∀ j : Fin (k + 1), (B j).min' (hBne j) ∈ Mset := by
      intro j
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hBlock_eq_one j]; exact Nat.zero_lt_one)
      have haM := (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).2
      have haB := (Finset.mem_inter.mp ha).2
      let m := (B j).min' (hBne j)
      have hm_le_a : m ≤ a := Finset.min'_le _ a haB
      have hya : liftR y a = liftR v a - cx j := by
        dsimp only [y]; rw [liftR_add, liftR_neg, hx_const j a haB]; ring
      have hym : liftR y m = liftR v m - cx j := by
        dsimp only [y]; rw [liftR_add, liftR_neg, hx_const j m (Finset.min'_mem _ _)]; ring
      have hle_y : liftR y m ≤ liftR y a := by
        rw [hym, hya]; linarith [hliftv_strictMono.monotone hm_le_a]
      have hge_y : minLift y ≤ liftR y m := minLift_le y m
      simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and]
      linarith
    -- In block B s, 0 ∈ B s so (B s).min' = 0, hence minLift y = liftR y 0 = 0!
    have hBs_min : (B s).min' (hBne s) = 0 := by
      apply le_antisymm (Finset.min'_le _ 0 hs0) (Fin.zero_le _)
    have hminLift0 : minLift y = 0 := by
      have h0M : (0 : Fin (n + 1)) ∈ Mset := hBs_min ▸ hmin_in_Mset s
      have := (Finset.mem_filter.mp h0M).2
      simpa using this.symm
    -- For every j : Fin (k + 1), cx j = liftR v ((B j).min' (hBne j))!
    have hcx_eq : ∀ j : Fin (k + 1), cx j = liftR v ((B j).min' (hBne j)) := by
      intro j
      have hM := (Finset.mem_filter.mp (hmin_in_Mset j)).2
      rw [hminLift0] at hM
      have hyj : liftR y ((B j).min' (hBne j)) = liftR v ((B j).min' (hBne j)) - cx j := by
        dsimp only [y]; rw [liftR_add, liftR_neg, hx_const j _ (Finset.min'_mem _ _)]; ring
      linarith
    -- Therefore s MUST be ⟨k, Nat.lt_succ_self k⟩!
    have hs_eq_k : s = ⟨k, Nat.lt_succ_self k⟩ := by
      by_contra hne
      have hslt : s < ⟨k, Nat.lt_succ_self k⟩ := lt_of_le_of_ne (Fin.le_last s) hne
      have hcx_k_le : cx ⟨k, Nat.lt_succ_self k⟩ ≤ 0 := by
        rw [← hcx_s]; exact hcx_anti s ⟨k, Nat.lt_succ_self k⟩ (le_of_lt hslt)
      have h0_not_Bk : (0 : Fin (n + 1)) ∉ B ⟨k, Nat.lt_succ_self k⟩ := by
        intro h0k
        obtain ⟨j0, _, huniq⟩ := hBpart 0
        exact hne ((huniq s hs0).trans (huniq ⟨k, Nat.lt_succ_self k⟩ h0k).symm)
      have hmin_pos : 0 < (B ⟨k, Nat.lt_succ_self k⟩).min' (hBne _) :=
        Fin.pos_of_ne_zero (fun h => h0_not_Bk (h ▸ Finset.min'_mem _ _))
      have hv_pos : 0 < liftR v ((B ⟨k, Nat.lt_succ_self k⟩).min' (hBne _)) := by
        have := hliftv_strictMono hmin_pos; simpa using this
      rw [← hcx_eq ⟨k, Nat.lt_succ_self k⟩] at hv_pos
      linarith
    -- Now for all j < k, 0 ∉ B j, and l_j = (B j).min' is strictly decreasing!
    have hlj_pos : ∀ j : Fin k, 0 < (B ⟨j.1, by omega⟩).min' (hBne _) := by
      intro j
      refine Fin.pos_of_ne_zero (fun h => ?_)
      have h0j : (0 : Fin (n + 1)) ∈ B ⟨j.1, by omega⟩ := h ▸ Finset.min'_mem _ _
      obtain ⟨j0, _, huniq⟩ := hBpart 0
      have heq := (huniq ⟨j.1, by omega⟩ h0j).trans (huniq s hs0).symm
      rw [hs_eq_k] at heq
      have := congr_arg Fin.val heq
      dsimp at this; omega
    have hlj_anti : ∀ i j : Fin k, i < j →
        (B ⟨j.1, by omega⟩).min' (hBne _) < (B ⟨i.1, by omega⟩).min' (hBne _) := by
      intro i j hij
      have hle : cx ⟨j.1, by omega⟩ ≤ cx ⟨i.1, by omega⟩ :=
        hcx_anti ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (show i.1 ≤ j.1 by omega)
      rw [hcx_eq, hcx_eq] at hle
      have hne_l : (B ⟨j.1, by omega⟩).min' (hBne _) ≠ (B ⟨i.1, by omega⟩).min' (hBne _) := by
        intro heq
        have hmem_i : (B ⟨j.1, by omega⟩).min' (hBne _) ∈ B ⟨i.1, by omega⟩ :=
          heq ▸ Finset.min'_mem _ _
        obtain ⟨j0, _, huniq⟩ := hBpart ((B ⟨j.1, by omega⟩).min' (hBne _))
        have heq_idx := (huniq ⟨j.1, by omega⟩ (Finset.min'_mem _ _)).trans (huniq ⟨i.1, by omega⟩ hmem_i).symm
        have := congr_arg Fin.val heq_idx
        dsimp at this; omega
      have hlt_v : liftR v ((B ⟨j.1, by omega⟩).min' (hBne _)) <
          liftR v ((B ⟨i.1, by omega⟩).min' (hBne _)) :=
        lt_of_le_of_ne hle (fun h => hne_l (hliftv_strictMono.injective h))
      exact hliftv_strictMono.lt_iff_lt.mp hlt_v
    -- Show (F i).min' = (B i).min' for every i : Fin k!
    have hFmin_eq : ∀ i : Fin k, (F i).min' (hFne i) = (B ⟨i.1, by omega⟩).min' (hBne _) := by
      intro i
      apply le_antisymm
      · apply Finset.min'_le
        have hmem := Finset.min'_mem (B ⟨i.1, by omega⟩) (hBne _)
        exact (hBmem_F ⟨i.1, by omega⟩ i _ hmem).mpr le_rfl
      · have hmem_Fi : (F i).min' (hFne i) ∈ F i := Finset.min'_mem _ _
        obtain ⟨j0, hj0B, _⟩ := hBpart ((F i).min' (hFne i))
        have hj0_le : j0.1 ≤ i.1 := (hBmem_F j0 i _ hj0B).mp hmem_Fi
        have hj0_lt : j0.1 < k := by omega
        have hle1 : (B j0).min' (hBne j0) ≤ (F i).min' (hFne i) := Finset.min'_le _ _ hj0B
        rcases lt_or_eq_of_le hj0_le with hlt | heq
        · have hanti := hlj_anti ⟨j0.1, hj0_lt⟩ i hlt
          exact le_of_lt (lt_of_lt_of_le hanti hle1)
        · have hj0eq : j0 = ⟨i.1, by omega⟩ := Fin.ext heq
          simpa [hj0eq] using hle1
    refine ⟨⟨?_, ?_⟩, hminLift0, ?_, ?_⟩
    · intro i _; rw [hFmin_eq i]; exact hlj_pos i
    · intro i j _ _ hij; rw [hFmin_eq i, hFmin_eq j]; exact hlj_anti i j hij
    · intro j a ha
      dsimp only [y]
      rw [liftR_add, liftR_neg, hx_const ⟨j.1, by omega⟩ a ha, hcx_eq]
      ring
    · intro a ha
      dsimp only [y]
      rw [liftR_add, liftR_neg, hx_const ⟨k, Nat.lt_succ_self k⟩ a ha, ← hs_eq_k, hcx_s]
      ring
  -- Now prove (1) ↔ (2), (2) ↔ (3), and the uniqueness + lattice sum!
  have h12 : (∃! y : Fin n → ℝ, y ∈ inter) ↔ inter.Nonempty := by
    constructor
    · rintro ⟨y, hy, _⟩; exact ⟨y, hy⟩
    · rintro ⟨y, hy⟩
      refine ⟨y, hy, ?_⟩
      intro y' hy'
      obtain ⟨_, _, hyB, hyBk⟩ := hforward y hy
      obtain ⟨_, _, hy'B, hy'Bk⟩ := hforward y' hy'
      apply eq_of_liftR_const (c := 0)
      intro a
      rw [add_zero]
      obtain ⟨j, hjB, _⟩ := hBpart a
      by_cases hjk : j.1 < k
      · have h1 := hyB ⟨j.1, hjk⟩ a (by simpa using hjB)
        have h2 := hy'B ⟨j.1, hjk⟩ a (by simpa using hjB)
        rw [h1, h2]
      · have hjeq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
        rw [hy'Bk a (hjeq ▸ hjB), hyBk a (hjeq ▸ hjB)]
  have h23 : inter.Nonempty ↔
      ((∀ (i : Fin k) (h : (F i).Nonempty), 0 < (F i).min' h) ∧
       (∀ (i j : Fin k) (hi : (F i).Nonempty) (hj : (F j).Nonempty),
         i < j → (F j).min' hj < (F i).min' hi)) := by
    constructor
    · rintro ⟨y, hy⟩; exact (hforward y hy).1
    · rintro ⟨hpos, hdesc⟩
      have hFinit : IsInitDescFlag M F := ⟨hFflat, hFne, hFss, hFrk, hpos, hdesc⟩
      by_cases hk0 : k = 0
      · subst hk0
        have h0in : v ∈ inter := by
          refine ⟨?_, ⟨0, ⟨0, ⟨fun _ => 0, by simp, by simp⟩, by simp⟩, by simp⟩⟩
          rw [mem_truncUnifSupport_iff hkn]
          obtain ⟨a0, ha0⟩ := exists_eq_minLift v
          exact Finset.card_pos.mpr ⟨a0, Finset.mem_filter.mpr ⟨Finset.mem_univ a0, ha0⟩⟩
        exact ⟨v, h0in⟩
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        let x : Fin n → ℝ :=
          fun i => ∑ j : Fin k, if i.succ ∈ F j \ prevFlat F j then v (diffMinFin F hFinit j) else 0
        have hx_cone : x ∈ coneSet σF :=
          converse_display_mem_cone hM hk1 hkr hvmono hvpos hFinit
        let y : Fin n → ℝ := -x + v
        have hy_ge0 : ∀ a : Fin (n + 1), 0 ≤ liftR y a := by
          intro a
          obtain ⟨j, hjB, _⟩ := hBpart a
          by_cases hjk : j.1 < k
          · have ha_not0 : a ≠ 0 := by
              intro h; subst h
              exact zero_notMem_of_initDescFlag hFinit ⟨j.1, hjk⟩ ((hBmem_F j ⟨j.1, hjk⟩ 0 hjB).mpr le_rfl)
            obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr ha_not0
            have hx_val : x i = v (diffMinFin F hFinit ⟨j.1, hjk⟩) := by
              dsimp only [x]
              rw [Finset.sum_eq_single ⟨j.1, hjk⟩]
              · have : i.succ ∈ F ⟨j.1, hjk⟩ \ prevFlat F ⟨j.1, hjk⟩ := by
                  simpa [B, hjk] using hjB
                rw [if_pos this]
              · intro j' _ hj'ne
                rw [if_neg]; intro hmem
                have hj'B : i.succ ∈ B ⟨j'.1, by omega⟩ := by simpa [B, j'.2] using hmem
                obtain ⟨j0, _, huniq⟩ := hBpart i.succ
                have hjj' := (huniq j hjB).trans (huniq ⟨j'.1, by omega⟩ hj'B).symm
                exact hj'ne (Fin.ext (by have h := congr_arg Fin.val hjj'; dsimp at h ⊢; exact h.symm))
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            have hle_min : (diffMinFin F hFinit ⟨j.1, hjk⟩).succ ≤ i.succ := by
              rw [diffMinFin_succ_eq, ← diffMin_eq_min hFinit ⟨j.1, hjk⟩]
              exact Finset.min'_le _ _ (by simpa [B, hjk] using hjB)
            have hvle : v (diffMinFin F hFinit ⟨j.1, hjk⟩) ≤ v i :=
              hvmono.monotone (Fin.succ_le_succ_iff.mp hle_min)
            simp only [y, liftR_succ, Pi.add_apply, Pi.neg_apply, hx_val]
            linarith
          · revert hjB
            refine Fin.cases (by intro _; simp) (fun i hjB => ?_) a
            have hx0 : x i = 0 := by
              dsimp only [x]; apply Finset.sum_eq_zero; intro j' _
              rw [if_neg]; intro hmem
              have hj'B : i.succ ∈ B ⟨j'.1, by omega⟩ := by simpa [B, j'.2] using hmem
              obtain ⟨j0, _, huniq⟩ := hBpart i.succ
              have hjj' := (huniq j hjB).trans (huniq ⟨j'.1, by omega⟩ hj'B).symm
              have h := congr_arg Fin.val hjj'; dsimp at h; omega
            simp only [y, liftR_succ, Pi.add_apply, Pi.neg_apply, hx0]
            linarith [hvpos i]
        have hmin0 : minLift y = 0 := by
          apply le_antisymm (by simpa using minLift_le y 0)
          exact Finset.le_inf' _ _ (fun a _ => hy_ge0 a)
        -- The k + 1 elements {0} ∪ {(diffMinFin F hFinit j).succ | j : Fin k} all have liftR y = 0!
        let zeros : Finset (Fin (n + 1)) :=
          insert 0 (Finset.univ.image (fun j : Fin k => (diffMinFin F hFinit j).succ))
        have hzeros_card : zeros.card = k + 1 := by
          rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
          · intro a b hab
            exact (diffMinFin_strictAnti hFinit).injective (Fin.succ_injective _ hab)
          · intro h
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
            exact Fin.succ_ne_zero _ hj
        have hzeros_sub : zeros ⊆ Finset.univ.filter (fun a : Fin (n + 1) => liftR y a = minLift y) := by
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmin0]
          rcases Finset.mem_insert.mp ha with rfl | himg
          · simp
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp himg
            have hx_val : x (diffMinFin F hFinit j) = v (diffMinFin F hFinit j) := by
              dsimp only [x]
              have hmem_j : (diffMinFin F hFinit j).succ ∈ F j \ prevFlat F j := by
                rw [diffMinFin_succ_eq, ← diffMin_eq_min hFinit j]; exact Finset.min'_mem _ _
              rw [Finset.sum_eq_single j]
              · rw [if_pos hmem_j]
              · intro j' _ hj'ne
                rw [if_neg]; intro hmem'
                have hjB : (diffMinFin F hFinit j).succ ∈ B ⟨j.1, by omega⟩ := by simpa [B, j.2] using hmem_j
                have hj'B : (diffMinFin F hFinit j).succ ∈ B ⟨j'.1, by omega⟩ := by simpa [B, j'.2] using hmem'
                obtain ⟨j0, _, huniq⟩ := hBpart (diffMinFin F hFinit j).succ
                have hjj' := (huniq ⟨j.1, by omega⟩ hjB).trans (huniq ⟨j'.1, by omega⟩ hj'B).symm
                exact hj'ne (Fin.ext (by have h := congr_arg Fin.val hjj'; dsimp at h ⊢; exact h.symm))
              · intro hnot; exact absurd (Finset.mem_univ j) hnot
            simp [y, hx_val]
        refine ⟨y, ?_, ⟨-x, ⟨x, hx_cone, rfl⟩, rfl⟩⟩
        rw [mem_truncUnifSupport_iff hkn]
        calc k + 1 = zeros.card := hzeros_card.symm
          _ ≤ _ := Finset.card_le_card hzeros_sub
  refine ⟨h12, h23, ?_⟩
  intro hne
  obtain ⟨y, hy⟩ := hne
  have hy_uniq : ∀ y' ∈ inter, y' = y := by
    obtain ⟨y0, hy0, huniq⟩ := h12.mpr ⟨y, hy⟩
    intro y' hy'; rw [huniq y' hy', huniq y hy]
  obtain ⟨⟨hpos, hdesc⟩, hmin0, hyB, hyBk⟩ := hforward y hy
  have hFinit : IsInitDescFlag M F := ⟨hFflat, hFne, hFss, hFrk, hpos, hdesc⟩
  -- Existence and uniqueness of σI
  have hex_σI : ∃ σI, IsTopCone (truncMatroid (unifMatroid n) (n - k)) (n - k) σI ∧
      (coneSet σI ∩ ((fun x => x + v) '' negConeF)).Nonempty := by
    have hy_supp := hy.1
    simp only [truncUnifSupport, Set.mem_iUnion] at hy_supp
    obtain ⟨σI, hσItop, hyσI⟩ := hy_supp
    exact ⟨σI, hσItop, ⟨y, hyσI, hy.2⟩⟩
  -- For ANY σI intersecting -σF + v, it contains y with all coefficients strictly positive
  have hσI_pos : ∀ σI, IsTopCone (truncMatroid (unifMatroid n) (n - k)) (n - k) σI →
      (coneSet σI ∩ ((fun x => x + v) '' negConeF)).Nonempty →
      ∃ cI : Finset (Fin (n + 1)) → ℝ,
        (∀ I ∈ σI, 0 < cI I) ∧ y = ∑ I ∈ σI, cI I • eVec I := by
    intro σI hσItop ⟨y', hy'σI, hy'neg⟩
    have hy'in : y' ∈ inter := ⟨Set.mem_iUnion₂.mpr ⟨σI, hσItop, hy'σI⟩, hy'neg⟩
    have hy'eq : y' = y := hy_uniq y' hy'in
    subst hy'eq
    obtain ⟨cI, hcI, hyI⟩ := hy'σI
    obtain ⟨nx, ⟨x, ⟨cF, hcF, rfl⟩, rfl⟩, hyF⟩ := hy'neg
    have hchI := ((topCone_truncUnif_iff (Nat.sub_le n k) σI).mp hσItop).1
    have hpos_cI := coeff_pos_of_generic hvgen hchI hσFch (by omega) hcI hcF (hyI.symm.trans hyF.symm)
    exact ⟨cI, hpos_cI, hyI⟩
  refine ⟨?_, ?_⟩
  · -- Uniqueness of σI
    obtain ⟨σI0, hσI0_top, hσI0_ne⟩ := hex_σI
    refine ⟨σI0, ⟨hσI0_top, hσI0_ne⟩, ?_⟩
    rintro σI ⟨hσI_top, hσI_ne⟩
    obtain ⟨c0, hc0, hy0⟩ := hσI_pos σI0 hσI0_top hσI0_ne
    obtain ⟨c1, hc1, hy1⟩ := hσI_pos σI hσI_top hσI_ne
    have hch0 := ((topCone_truncUnif_iff (Nat.sub_le n k) σI0).mp hσI0_top).1
    have hch1 := ((topCone_truncUnif_iff (Nat.sub_le n k) σI).mp hσI_top).1
    have hcards0 := topCone_truncUnif_cards (Nat.sub_le n k) hσI0_top
    have hcards1 := topCone_truncUnif_cards (Nat.sub_le n k) hσI_top
    have hsub_eq : ∀ I ∈ σI, I ∈ σI0 := by
      intro I hI
      have hIcard1 : 1 ≤ I.card := Finset.card_pos.mpr (hch1.2.1 I hI).1
      have hIcard2 : I.card ≤ n - k := ((topCone_truncUnif_iff (Nat.sub_le n k) σI).mp hσI_top).2 I hI
      obtain ⟨J, ⟨hJ0, hJcard⟩, _⟩ := hcards0.2 I.card hIcard1 hIcard2
      suffices hIJ : I = J by rwa [hIJ]
      by_contra hneIJ
      have hex1 : ∃ a ∈ I, a ∉ J := by
        by_contra h; push_neg at h
        exact hneIJ (Finset.eq_of_subset_of_card_le h (by omega))
      have hex2 : ∃ b ∈ J, b ∉ I := by
        by_contra h; push_neg at h
        exact hneIJ (Finset.eq_of_subset_of_card_le h (by omega)).symm
      obtain ⟨a, haI, haJ⟩ := hex1
      obtain ⟨b, hbJ, hbI⟩ := hex2
      have hlt1 : liftR y b < liftR y a := by
        rw [hy1]; exact liftR_strict_superlevel hch1 hc1 hI haI hbI
      have hlt2 : liftR y a < liftR y b := by
        rw [hy0]; exact liftR_strict_superlevel hch0 hc0 hJ0 hbJ haJ
      linarith
    exact Finset.eq_of_subset_of_card_le hsub_eq (by rw [hch0.1, hch1.1])
  · -- Lattice sum: sublatticeOfCone (coneSet σI) ⊔ sublatticeOfCone negConeF = ⊤
    intro σI hσI_top hσI_ne
    obtain ⟨cI, hcI, hyI⟩ := hσI_pos σI hσI_top hσI_ne
    have hchI := ((topCone_truncUnif_iff (Nat.sub_le n k) σI).mp hσI_top).1
    have hcardsI := topCone_truncUnif_cards (Nat.sub_le n k) hσI_top
    let H := sublatticeOfCone (coneSet σI) ⊔ sublatticeOfCone negConeF
    -- Every I ∈ σI satisfies liftR y a > 0 for all a ∈ I (so 0 ∉ I and l_j ∉ I)
    have hI_pos_y : ∀ I ∈ σI, ∀ a ∈ I, 0 < liftR y a := by
      intro I hI a ha
      -- Pick b ∉ I (since I ≠ univ)
      obtain ⟨b, hb⟩ : ∃ b : Fin (n + 1), b ∉ I := by
        by_contra h; push_neg at h; exact (hchI.2.1 I hI).2 (Finset.eq_univ_iff_forall.mpr h)
      have hlt : liftR y b < liftR y a := by
        rw [hyI]; exact liftR_strict_superlevel hchI hcI hI ha hb
      have hge0 : 0 ≤ liftR y b := hmin0 ▸ minLift_le y b
      linarith
    -- Every a with liftR y a > 0 belongs to the top set I_top (when n - k ≥ 1), and 0 ∉ I for all I ∈ σI
    have hI_not0 : ∀ I ∈ σI, (0 : Fin (n + 1)) ∉ I := by
      intro I hI h0; have := hI_pos_y I hI 0 h0; simp at this
    -- Step 1: For every I ∈ σI and every j with j.succ ∈ I, Pi.single j 1 ∈ sublatticeOfCone (coneSet σI)!
    have hI_single : ∀ m : ℕ, m ≤ n - k → ∀ I ∈ σI, I.card = m →
        ∀ j : Fin n, j.succ ∈ I → Pi.single j (1 : ℤ) ∈ sublatticeOfCone (coneSet σI) := by
      intro m
      induction m with
      | zero =>
        intro _ I hI hc
        exact absurd (Finset.card_eq_zero.mp hc) (hchI.2.1 I hI).1.ne_empty
      | succ m ih =>
        intro hmn I hI hIcard j hjI
        by_cases hm0 : m = 0
        · subst hm0
          have hIsing : I = {j.succ} :=
            (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hjI) (by simp [hIcard])).symm
          have hev : eVecInt I = Pi.single j (1 : ℤ) := by
            rw [hIsing, eVecInt_eq_sum_single (by simp [(Fin.succ_ne_zero j).symm])]
            have hfilt : Finset.univ.filter (fun i : Fin n => i.succ ∈ ({j.succ} : Finset (Fin (n + 1)))) = {j} := by
              ext i; simp [Fin.succ_inj]
            rw [hfilt, Finset.sum_singleton]
          rw [← hev]
          exact eVecInt_mem_coneLattice hI
        · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
          obtain ⟨J, ⟨hJσ, hJcard⟩, _⟩ := hcardsI.2 m hm1 (by omega)
          have hJI : J ⊆ I := by
            rcases hchI.2.2 J hJσ I hI with h1 | h2
            · exact h1
            · exfalso; have := Finset.card_le_card h2; omega
          by_cases hjJ : j.succ ∈ J
          · exact ih (by omega) J hJσ hJcard j hjJ
          · have hdiff_card : (I \ J).card = 1 := by
              rw [Finset.card_sdiff_of_subset hJI, hIcard, hJcard]; omega
            have hdiff_eq : I \ J = {j.succ} :=
              (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hjI, hjJ⟩))
                (by simp [hdiff_card])).symm
            have hev_diff : eVecInt I - eVecInt J = Pi.single j (1 : ℤ) := by
              funext i
              simp only [Pi.sub_apply, eVecInt, hI_not0 I hI, hI_not0 J hJσ, ↓reduceIte, sub_zero, Pi.single_apply]
              by_cases hij : i = j
              · subst hij; simp [hjI, hjJ]
              · have hne_succ : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
                by_cases hiJ : i.succ ∈ J
                · simp [hJI hiJ, hiJ, hij]
                · have hiI : i.succ ∉ I := by
                    intro hiI
                    have : i.succ ∈ I \ J := Finset.mem_sdiff.mpr ⟨hiI, hiJ⟩
                    rw [hdiff_eq, Finset.mem_singleton] at this
                    exact hne_succ this
                  simp [hiI, hiJ, hij]
            rw [← hev_diff]
            exact sub_mem (eVecInt_mem_coneLattice hI) (eVecInt_mem_coneLattice hJσ)
    -- Helper: Every j : Fin n with liftR y j.succ > 0 has Pi.single j 1 ∈ sublatticeOfCone (coneSet σI)!
    have hpos_in_NI : ∀ j : Fin n, 0 < liftR y j.succ → Pi.single j (1 : ℤ) ∈ sublatticeOfCone (coneSet σI) := by
      intro j hjpos
      have hnot_zero : j.succ ∉ Finset.univ.filter (fun a : Fin (n + 1) => liftR y a = minLift y) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmin0]; linarith
      -- Since Mset has size k + 1, j.succ must belong to some I ∈ σI (namely I_top)!
      have hnk_pos : 1 ≤ n - k := by
        by_contra h0
        have hkn_eq : k = n := by omega
        -- Mset already has at least k + 1 = n + 1 elements, so Mset = univ, contradicting hnot_zero!
        have hMcard : n + 1 ≤ (Finset.univ.filter (fun a : Fin (n + 1) => liftR y a = minLift y)).card := by
          have := (mem_truncUnifSupport_iff hkn y).mp hy.1; omega
        have hMeq : Finset.univ.filter (fun a : Fin (n + 1) => liftR y a = minLift y) = Finset.univ :=
          Finset.eq_univ_of_card _ (le_antisymm
            (le_trans (Finset.card_filter_le _ _) (by simp [Finset.card_univ]))
            (by simpa using hMcard))
        exact hnot_zero (by rw [hMeq]; exact Finset.mem_univ _)
      obtain ⟨Itop, ⟨hItopσ, hItop_card⟩, _⟩ := hcardsI.2 (n - k) hnk_pos le_rfl
      have hItop_mem : j.succ ∈ Itop := by
        by_contra hnot
        have hmax : ∀ I ∈ σI, I ⊆ Itop := by
          intro I hI
          rcases hchI.2.2 I hI Itop hItopσ with h1 | h2
          · exact h1
          · exact (Finset.eq_of_subset_of_card_le h2 (by
              have := ((topCone_truncUnif_iff (Nat.sub_le n k) σI).mp hσI_top).2 I hI; omega)).symm.subset
        have hlt_eq : liftR y j.succ = 0 := by
          rw [hyI, liftR_sum]
          have h0val : liftR y 0 = 0 := rfl
          rw [hyI, liftR_sum] at h0val
          have hterm : ∀ I ∈ σI, liftR (cI I • eVec I) j.succ = 0 := by
            intro I hI
            rw [liftR_smul, liftR_eVec, if_neg (fun h => hnot (hmax I hI h)), if_neg (hI_not0 I hI)]
            ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_const_zero]
        linarith
      exact hI_single (n - k) le_rfl Itop hItopσ hItop_card j hItop_mem
    -- Step 2: By induction on j : Fin k, Pi.single (diffMinFin F hFinit j) 1 ∈ H!
    have hlj_in_H : ∀ m : ℕ, ∀ hm : m < k, Pi.single (diffMinFin F hFinit ⟨m, hm⟩) (1 : ℤ) ∈ H := by
      intro m
      induction m with
      | zero =>
        intro h0
        let j0 : Fin k := ⟨0, h0⟩
        have hF0_mem : F j0 ∈ σF := Finset.mem_image_of_mem F (Finset.mem_univ j0)
        have heF0 : eVecInt (F j0) ∈ H :=
          neg_mem_iff.mp (AddSubgroup.mem_sup_right (neg_eVecInt_mem_negConeLattice hF0_mem))
        rw [eVecInt_eq_sum_single (zero_notMem_of_initDescFlag hFinit j0)] at heF0
        let l0 := diffMinFin F hFinit j0
        have hl0_mem : l0 ∈ Finset.univ.filter (fun i : Fin n => i.succ ∈ F j0) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, l0, diffMinFin_succ_eq]
          exact Finset.min'_mem _ _
        rw [← Finset.add_sum_erase _ _ hl0_mem] at heF0
        have hrest : ∑ i ∈ (Finset.univ.filter (fun i : Fin n => i.succ ∈ F j0)).erase l0,
            Pi.single i (1 : ℤ) ∈ H := by
          apply AddSubgroup.sum_mem
          intro i hi
          have hi_ne : i ≠ l0 := (Finset.mem_erase.mp hi).1
          have hi_F0 : i.succ ∈ F j0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
          have hi_B0 : i.succ ∈ B ⟨0, by omega⟩ := by simpa [B, h0, prevFlat] using hi_F0
          have hyi : liftR y i.succ = liftR v i.succ - liftR v ((B ⟨0, by omega⟩).min' (hBne _)) :=
            hyB j0 i.succ hi_B0
          have hminB0 : (B ⟨0, by omega⟩).min' (hBne _) = l0.succ := by
            have hB0 : B ⟨0, by omega⟩ = F j0 \ prevFlat F j0 := by simp [B, h0, j0]
            simp only [hB0, l0, diffMinFin_succ_eq, ← diffMin_eq_min hFinit j0]
          have hlt_i : l0 < i := by
            have hle : l0.succ ≤ i.succ := by
              rw [← hminB0]; exact Finset.min'_le _ _ hi_B0
            exact lt_of_le_of_ne (Fin.succ_le_succ_iff.mp hle) (Ne.symm hi_ne)
          have hyi_pos : 0 < liftR y i.succ := by
            rw [hyi, hminB0]; simp only [liftR_succ]; linarith [hvmono hlt_i]
          exact AddSubgroup.mem_sup_left (hpos_in_NI i hyi_pos)
        have hsub := sub_mem heF0 hrest
        simpa using hsub
      | succ m ih =>
        intro hm1
        let jm : Fin k := ⟨m + 1, hm1⟩
        let jp : Fin k := ⟨m, by omega⟩
        have hdiff_H : eVecInt (F jm) - eVecInt (F jp) ∈ H := by
          have h1 : eVecInt (F jm) ∈ H := neg_mem_iff.mp (AddSubgroup.mem_sup_right
            (neg_eVecInt_mem_negConeLattice (Finset.mem_image_of_mem F (Finset.mem_univ jm))))
          have h2 : eVecInt (F jp) ∈ H := neg_mem_iff.mp (AddSubgroup.mem_sup_right
            (neg_eVecInt_mem_negConeLattice (Finset.mem_image_of_mem F (Finset.mem_univ jp))))
          exact sub_mem h1 h2
        have hsub_F : F jp ⊆ F jm := (hFss jp jm (show jp.1 < jm.1 by dsimp [jp, jm]; omega)).subset
        have heq_diff : eVecInt (F jm) - eVecInt (F jp) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.succ ∈ F jm \ F jp), Pi.single i (1 : ℤ) := by
          funext i
          rw [Pi.sub_apply, Finset.sum_apply]
          simp only [eVecInt, zero_notMem_of_initDescFlag hFinit jm,
            zero_notMem_of_initDescFlag hFinit jp, ↓reduceIte, sub_zero]
          by_cases hi : i.succ ∈ F jm \ F jp
          · have hi1 := (Finset.mem_sdiff.mp hi).1
            have hi2 := (Finset.mem_sdiff.mp hi).2
            rw [if_pos hi1, if_neg hi2, sub_zero, Finset.sum_eq_single i]
            · simp
            · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
            · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) hnot
          · have hzero : (if i.succ ∈ F jm then (1 : ℤ) else 0) - (if i.succ ∈ F jp then 1 else 0) = 0 := by
              by_cases h1 : i.succ ∈ F jp
              · simp [h1, hsub_F h1]
              · have h2 : i.succ ∉ F jm := fun h => hi (Finset.mem_sdiff.mpr ⟨h, h1⟩)
                simp [h1, h2]
            rw [hzero]
            symm; apply Finset.sum_eq_zero
            intro j hj
            have hji : i ≠ j := fun h => hi (h ▸ (Finset.mem_filter.mp hj).2)
            simp [Pi.single_eq_of_ne hji]
        rw [heq_diff] at hdiff_H
        let lm := diffMinFin F hFinit jm
        have hprev_eq : prevFlat F jm = F jp := by simp [prevFlat, jm, jp]
        have hlm_mem : lm ∈ Finset.univ.filter (fun i : Fin n => i.succ ∈ F jm \ F jp) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, lm, diffMinFin_succ_eq,
            ← diffMin_eq_min hFinit jm, ← hprev_eq]
          exact Finset.min'_mem _ _
        rw [← Finset.add_sum_erase _ _ hlm_mem] at hdiff_H
        have hrest : ∑ i ∈ (Finset.univ.filter (fun i : Fin n => i.succ ∈ F jm \ F jp)).erase lm,
            Pi.single i (1 : ℤ) ∈ H := by
          apply AddSubgroup.sum_mem
          intro i hi
          have hi_ne : i ≠ lm := (Finset.mem_erase.mp hi).1
          have hi_diff : i.succ ∈ F jm \ F jp := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
          have hi_Bm : i.succ ∈ B ⟨m + 1, by omega⟩ := by
            dsimp only [B]; rw [dif_pos hm1]
            change i.succ ∈ F jm \ prevFlat F jm
            rwa [hprev_eq]
          have hyi := hyB jm i.succ hi_Bm
          have hminBm : (B ⟨m + 1, by omega⟩).min' (hBne _) = lm.succ := by
            have hBm : B ⟨m + 1, by omega⟩ = F jm \ prevFlat F jm := by simp [B, hm1, jm]
            simp only [hBm, lm, diffMinFin_succ_eq, ← diffMin_eq_min hFinit jm]
          have hlt_i : lm < i := by
            have hle : lm.succ ≤ i.succ := by
              rw [← hminBm]; exact Finset.min'_le _ _ hi_Bm
            exact lt_of_le_of_ne (Fin.succ_le_succ_iff.mp hle) (Ne.symm hi_ne)
          have hyi_pos : 0 < liftR y i.succ := by
            rw [hyi, hminBm]; simp only [liftR_succ]; linarith [hvmono hlt_i]
          exact AddSubgroup.mem_sup_left (hpos_in_NI i hyi_pos)
        have hsub := sub_mem hdiff_H hrest
        simpa using hsub
    -- Step 3: Every Pi.single i 1 is in H, hence H = ⊤!
    rw [eq_top_iff]
    intro z _
    have hz_eq : z = ∑ i : Fin n, z i • Pi.single i (1 : ℤ) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hz_eq]
    apply AddSubgroup.sum_mem
    intro i _
    apply AddSubgroup.zsmul_mem
    by_cases hyi : 0 < liftR y i.succ
    · exact AddSubgroup.mem_sup_left (hpos_in_NI i hyi)
    · have hyi0 : liftR y i.succ = 0 := le_antisymm (not_lt.mp hyi) (hmin0 ▸ minLift_le y i.succ)
      obtain ⟨j, hjB, _⟩ := hBpart i.succ
      by_cases hjk : j.1 < k
      · have hyB_eq := hyB ⟨j.1, hjk⟩ i.succ (by simpa using hjB)
        rw [hyi0] at hyB_eq
        have hv_eq : liftR v i.succ = liftR v ((B ⟨j.1, by omega⟩).min' (hBne _)) := by linarith
        have hmin_succ : (B ⟨j.1, by omega⟩).min' (hBne _) = (diffMinFin F hFinit ⟨j.1, hjk⟩).succ := by
          have hBj : B ⟨j.1, by omega⟩ = F ⟨j.1, hjk⟩ \ prevFlat F ⟨j.1, hjk⟩ := by simp [B, hjk]
          simp only [hBj, diffMinFin_succ_eq, ← diffMin_eq_min hFinit ⟨j.1, hjk⟩]
        rw [hmin_succ] at hv_eq
        simp only [liftR_succ] at hv_eq
        have hi_eq : i = diffMinFin F hFinit ⟨j.1, hjk⟩ := hvmono.injective hv_eq
        rw [hi_eq]
        exact hlj_in_H j.1 hjk
      · exfalso
        have hjeq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
        have hy_eq := hyBk i.succ (hjeq ▸ hjB)
        rw [hyi0, liftR_succ] at hy_eq
        linarith [hvpos i]

-- ============================================================================
-- Part 8: Proof of claim_3 (Proposition 5.2) via Permutation Reduction
-- ============================================================================

/-- Proposition 5.2 when 0 < v_1 < ... < v_n and v is generic. -/
lemma claim_3_of_strictMono {n r k : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r)
    (hkr : k ≤ r) {v : Fin n → ℝ} (hvgen : IsGenericFan n v) (hvmono : StrictMono v)
    (hvpos : ∀ i : Fin n, 0 < v i) :
    muUpper M r k =
      fanDisplacementDeg n (n - k) k
        (bergmanWeight (truncMatroid (unifMatroid n) (n - k)) (n - k))
        (cremWeight (bergmanWeight (truncMatroid M k) k)) v := by
  rw [prove_claim_1 n r k M hM hkr]
  unfold fanDisplacementDeg
  rw [Finset.sum_comm]
  -- Reindex outer sum over σ₂ = cremChain σF
  have hcrem_invol : ∀ σ : Finset (Finset (Fin (n + 1))), cremChain (cremChain σ) = σ := by
    intro σ
    ext F
    simp only [cremChain, Finset.mem_image]
    constructor
    · rintro ⟨G, ⟨H, hH, rfl⟩, rfl⟩
      rwa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ H)]
    · intro hF
      exact ⟨Finset.univ \ F, ⟨F, hF, rfl⟩, Finset.sdiff_sdiff_eq_self (Finset.subset_univ F)⟩
  have hcrem_bij :
      ∑ σ₂ ∈ Finset.univ.filter (IsConeChain n k),
        ∑ σ₁ ∈ Finset.univ.filter (IsConeChain n (n - k)),
          (if (coneSet σ₁ ∩ ((fun x => x + v) '' coneSet σ₂)).Nonempty then
            ((coneLattice σ₁ ⊔ coneLattice σ₂).index : ℤ) else 0) *
          bergmanWeight (truncMatroid (unifMatroid n) (n - k)) (n - k) σ₁ *
          cremWeight (bergmanWeight (truncMatroid M k) k) σ₂ =
      ∑ σF ∈ Finset.univ.filter (IsTopCone (truncMatroid M k) k),
        ∑ σ₁ ∈ Finset.univ.filter (IsTopCone (truncMatroid (unifMatroid n) (n - k)) (n - k)),
          if (coneSet σ₁ ∩ ((fun x => x + v) '' ((fun x => -x) '' coneSet σF))).Nonempty then
            ((coneLattice σ₁ ⊔ sublatticeOfCone ((fun x => -x) '' coneSet σF)).index : ℤ)
          else 0 := by
    -- First reindex σ₂ by cremChain
    have h1 : ∑ σ₂ ∈ Finset.univ.filter (IsConeChain n k),
        ∑ σ₁ ∈ Finset.univ.filter (IsConeChain n (n - k)),
          (if (coneSet σ₁ ∩ ((fun x => x + v) '' coneSet σ₂)).Nonempty then
            ((coneLattice σ₁ ⊔ coneLattice σ₂).index : ℤ) else 0) *
          bergmanWeight (truncMatroid (unifMatroid n) (n - k)) (n - k) σ₁ *
          cremWeight (bergmanWeight (truncMatroid M k) k) σ₂ =
        ∑ σF ∈ Finset.univ.filter (IsConeChain n k),
          ∑ σ₁ ∈ Finset.univ.filter (IsConeChain n (n - k)),
            (if (coneSet σ₁ ∩ ((fun x => x + v) '' ((fun x => -x) '' coneSet σF))).Nonempty then
              ((coneLattice σ₁ ⊔ sublatticeOfCone ((fun x => -x) '' coneSet σF)).index : ℤ) else 0) *
            bergmanWeight (truncMatroid (unifMatroid n) (n - k)) (n - k) σ₁ *
            bergmanWeight (truncMatroid M k) k σF := by
      apply Finset.sum_bij (fun σ₂ _ => cremChain σ₂)
      · intro σ₂ hσ₂
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cremChain_isConeChain (Finset.mem_filter.mp hσ₂).2⟩
      · intro a _ b _ hab; rw [← hcrem_invol a, ← hcrem_invol b, hab]
      · intro σF hσF
        exact ⟨cremChain σF, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          cremChain_isConeChain (Finset.mem_filter.mp hσF).2⟩, hcrem_invol σF⟩
      · intro σ₂ _
        apply Finset.sum_congr rfl
        intro σ₁ _
        have hcone : (fun x => -x) '' coneSet (cremChain σ₂) = coneSet σ₂ := by
          rw [coneSet_cremChain, Set.image_image]; simp
        unfold cremWeight coneLattice
        rw [hcone]
    rw [h1]
    -- Restrict outer sum to IsTopCone (truncMatroid M k) k
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter (IsTopCone (truncMatroid M k) k))
      (s₂ := Finset.univ.filter (IsConeChain n k))]
    · apply Finset.sum_congr rfl
      intro σF hσF
      have htopF := (Finset.mem_filter.mp hσF).2
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter (IsTopCone (truncMatroid (unifMatroid n) (n - k)) (n - k)))
        (s₂ := Finset.univ.filter (IsConeChain n (n - k)))]
      · apply Finset.sum_congr rfl
        intro σ₁ hσ₁
        have htop1 := (Finset.mem_filter.mp hσ₁).2
        simp [bergmanWeight, htopF, htop1]
      · intro σ₁ hσ₁; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ₁).2.1⟩
      · intro σ₁ _ hnot
        have hnt : ¬ IsTopCone (truncMatroid (unifMatroid n) (n - k)) (n - k) σ₁ :=
          fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [bergmanWeight, hnt]
    · intro σF hσF; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσF).2.1⟩
    · intro σF _ hnot
      have hnt : ¬ IsTopCone (truncMatroid M k) k σF :=
        fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      apply Finset.sum_eq_zero; intro σ₁ _; simp [bergmanWeight, hnt]
  rw [hcrem_bij]
  -- Bijection between top cones σF of Trunc_k(M) and initial k-step flags F of M
  let InitFlags := Finset.univ.filter (fun F : Fin k → Finset (Fin (n + 1)) =>
    (∀ i : Fin k, M.IsFlat (F i : Set (Fin (n + 1)))) ∧
    (∀ i : Fin k, (F i).Nonempty) ∧
    (∀ i j : Fin k, i < j → F i ⊂ F j) ∧
    (∀ i : Fin k, rk M (F i) = i.1 + 1))
  have hflag_bij :
      ∑ σF ∈ Finset.univ.filter (IsTopCone (truncMatroid M k) k),
        ∑ σ₁ ∈ Finset.univ.filter (IsTopCone (truncMatroid (unifMatroid n) (n - k)) (n - k)),
          (if (coneSet σ₁ ∩ ((fun x => x + v) '' ((fun x => -x) '' coneSet σF))).Nonempty then
            ((coneLattice σ₁ ⊔ sublatticeOfCone ((fun x => -x) '' coneSet σF)).index : ℤ) else 0) =
      ∑ F ∈ InitFlags, if IsInitDescFlag M F then (1 : ℤ) else 0 := by
    symm
    apply Finset.sum_bij (fun F _ => Finset.univ.image F)
    · intro F hF
      have hFm := (Finset.mem_filter.mp hF).2
      have hFinj : Function.Injective F := by
        intro a b hab; by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact (hFm.2.2.1 a b h).ne hab
        · exact (hFm.2.2.1 b a h).ne hab.symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [Finset.card_image_of_injective _ hFinj, Finset.card_univ, Fintype.card_fin]
      · intro G hG; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hG
        refine ⟨hFm.2.1 i, fun hu => ?_⟩
        have := hFm.2.2.2 i; rw [hu, rk_univ hM] at this; omega
      · intro G₁ hG₁ G₂ hG₂
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hG₁
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hG₂
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact Or.inl (hFm.2.2.1 i j hlt).subset
        · exact Or.inl subset_rfl
        · exact Or.inr (hFm.2.2.1 j i hgt).subset
      · intro G hG; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hG
        rw [truncMatroid_isFlat_iff hM hkr]; right
        exact ⟨hFm.1 i, by have := hFm.2.2.2 i; omega⟩
    · intro F₁ hF₁ F₂ hF₂ himg
      have h1 := (Finset.mem_filter.mp hF₁).2
      have h2 := (Finset.mem_filter.mp hF₂).2
      funext i
      have hmem : F₁ i ∈ Finset.univ.image F₂ := by rw [← himg]; exact Finset.mem_image_of_mem F₁ (Finset.mem_univ i)
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      have hrk : j.1 + 1 = i.1 + 1 := by rw [← h2.2.2.2 j, hj, h1.2.2.2 i]
      have hji : j = i := Fin.ext (by omega)
      rw [← hj, hji]
    · intro σF hσF
      have htop := (Finset.mem_filter.mp hσF).2
      have hfl : ∀ G ∈ σF, M.IsFlat (G : Set (Fin (n + 1))) ∧ 1 ≤ rk M G ∧ rk M G < 1 + k := by
        intro G hG
        have h1 := htop.2 G hG
        rw [truncMatroid_isFlat_iff hM hkr] at h1
        rcases h1 with hGu | ⟨hGflat, hGle⟩
        · exact absurd hGu (htop.1.2.1 G hG).2
        · have hgt0 : 0 < rk M G := by
            by_contra h; push_neg at h
            exact (htop.1.2.1 G hG).1.ne_empty (flat_eq_empty_of_rk_zero hM hGflat (Nat.le_zero.mp h))
          exact ⟨hGflat, hgt0, by omega⟩
      have hbij := chain_flat_ranks_bijective htop.1 hfl
      let F : Fin k → Finset (Fin (n + 1)) := fun i =>
        Classical.choose (hbij.2 (i.1 + 1) (by omega) (by omega))
      have hFspec : ∀ i : Fin k, F i ∈ σF ∧ rk M (F i) = i.1 + 1 := fun i =>
        (Classical.choose_spec (hbij.2 (i.1 + 1) (by omega) (by omega))).1
      refine ⟨F, ?_, ?_⟩
      · simp only [InitFlags, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun i => (hfl (F i) (hFspec i).1).1, fun i => (htop.1.2.1 (F i) (hFspec i).1).1, ?_, fun i => (hFspec i).2⟩
        intro i j hij
        rcases htop.1.2.2 (F i) (hFspec i).1 (F j) (hFspec j).1 with h1 | h2
        · exact ssubset_iff_subset_ne.mpr ⟨h1, fun heq => by
            have := (hFspec i).2; have := (hFspec j).2; rw [heq] at *; omega⟩
        · exfalso; have := rk_mono M h2; have := (hFspec i).2; have := (hFspec j).2; omega
      · ext G
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact (hFspec i).1
        · intro hG
          have hGrk := hfl G hG
          refine ⟨⟨rk M G - 1, by omega⟩, ?_⟩
          have hspec := hFspec ⟨rk M G - 1, by omega⟩
          exact hbij.1 _ hspec.1 G hG (by have h := hspec.2; dsimp at h; omega)
    · intro F hF
      have hFm := (Finset.mem_filter.mp hF).2
      have hFtr : ∀ i : Fin k, (truncMatroid M k).IsFlat (F i : Set (Fin (n + 1))) := by
        intro i; rw [truncMatroid_isFlat_iff hM hkr]; right
        exact ⟨hFm.1 i, by have := hFm.2.2.2 i; omega⟩
      have hFrk_tr : ∀ i : Fin k, rk (truncMatroid M k) (F i) = i.1 + 1 := by
        intro i; rw [truncMatroid_rk hM.1, hFm.2.2.2 i]; omega
      obtain ⟨h12, h23, hlat⟩ := prove_claim_4 n r k M hM hkr v hvgen hvmono hvpos F hFtr hFm.2.1 hFm.2.2.1 hFrk_tr
      by_cases hdesc : IsInitDescFlag M F
      · rw [if_pos hdesc]
        have hinter : (truncUnifSupport n k ∩ ((fun x => x + v) '' ((fun x => -x) '' coneSet (Finset.univ.image F)))).Nonempty :=
          h23.mpr ⟨hdesc.2.2.2.2.1, hdesc.2.2.2.2.2⟩
        obtain ⟨⟨σI0, ⟨hσI0_top, hσI0_ne⟩, hσI0_uniq⟩, hlat_top⟩ := hlat hinter
        symm
        rw [Finset.sum_eq_single σI0]
        · rw [if_pos hσI0_ne]
          have htop_eq := hlat_top σI0 hσI0_top hσI0_ne
          unfold coneLattice
          rw [htop_eq, AddSubgroup.index_eq_one.mpr rfl]; norm_num
        · intro σ₁ hσ₁ hne
          rw [if_neg]
          intro hne'
          exact hne (hσI0_uniq σ₁ ⟨(Finset.mem_filter.mp hσ₁).2, hne'⟩)
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσI0_top⟩) hnot
      · rw [if_neg hdesc]
        have hnot3 : ¬ ((∀ (i : Fin k) (h : (F i).Nonempty), 0 < (F i).min' h) ∧
            (∀ (i j : Fin k) (hi : (F i).Nonempty) (hj : (F j).Nonempty),
              i < j → (F j).min' hj < (F i).min' hi)) :=
          fun h3 => hdesc ⟨hFm.1, hFm.2.1, hFm.2.2.1, hFm.2.2.2, h3.1, h3.2⟩
        have hnot2 : ¬ (truncUnifSupport n k ∩ ((fun x => x + v) '' ((fun x => -x) '' coneSet (Finset.univ.image F)))).Nonempty :=
          fun h2 => hnot3 (h23.mp h2)
        symm
        apply Finset.sum_eq_zero
        intro σ₁ hσ₁
        rw [if_neg]
        rintro ⟨y, hy1, hy2⟩
        exact hnot2 ⟨y, Set.mem_iUnion₂.mpr ⟨σ₁, (Finset.mem_filter.mp hσ₁).2, hy1⟩, hy2⟩
  rw [hflag_bij]
  have hsum_card : ∑ F ∈ InitFlags, (if IsInitDescFlag M F then (1 : ℤ) else 0) =
      ((Finset.univ.filter (IsInitDescFlag (k := k) M)).card : ℤ) := by
    rw [Finset.sum_boole]
    congr 2
    ext F
    simp only [InitFlags, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h⟩
  exact hsum_card.symm

-- Permutation action on N = Z^n and N_R = R^n for general generic v

def permActInt {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (z : Fin n → ℤ) : Fin n → ℤ :=
  fun j => liftZ z (π j.succ) - liftZ z (π 0)

def permActReal {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun j => liftR x (π j.succ) - liftR x (π 0)

lemma liftR_permActReal {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (x : Fin n → ℝ) (a : Fin (n + 1)) :
    liftR (permActReal π x) a = liftR x (π a) - liftR x (π 0) := by
  refine Fin.cases ?_ (fun j => ?_) a
  · simp
  · rfl

lemma liftZ_permActInt {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (z : Fin n → ℤ) (a : Fin (n + 1)) :
    liftZ (permActInt π z) a = liftZ z (π a) - liftZ z (π 0) := by
  refine Fin.cases ?_ (fun j => ?_) a
  · simp
  · rfl

lemma permActReal_comp {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin (n + 1))) (x : Fin n → ℝ) :
    permActReal π₁ (permActReal π₂ x) = permActReal (π₁.trans π₂) x := by
  funext j
  simp only [permActReal, liftR_permActReal, Equiv.trans_apply]
  ring

lemma permActInt_comp {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin (n + 1))) (z : Fin n → ℤ) :
    permActInt π₁ (permActInt π₂ z) = permActInt (π₁.trans π₂) z := by
  funext j
  simp only [permActInt, liftZ_permActInt, Equiv.trans_apply]
  ring

lemma permActReal_refl {n : ℕ} (x : Fin n → ℝ) : permActReal (Equiv.refl _) x = x := by
  funext j; simp [permActReal]

lemma permActInt_refl {n : ℕ} (z : Fin n → ℤ) : permActInt (Equiv.refl _) z = z := by
  funext j; simp [permActInt]

def permAddEquiv {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) : (Fin n → ℤ) ≃+ (Fin n → ℤ) where
  toFun := permActInt π
  invFun := permActInt π.symm
  left_inv z := by rw [permActInt_comp]; simp [permActInt_refl]
  right_inv z := by rw [permActInt_comp]; simp [permActInt_refl]
  map_add' x y := by
    funext j
    have h1 : ∀ a, liftZ (x + y) a = liftZ x a + liftZ y a := by
      intro a; refine Fin.cases ?_ (fun i => ?_) a <;> simp
    simp only [permActInt, Pi.add_apply, h1]; ring

def permLinEquiv {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun := permActReal π
  invFun := permActReal π.symm
  left_inv x := by rw [permActReal_comp]; simp [permActReal_refl]
  right_inv x := by rw [permActReal_comp]; simp [permActReal_refl]
  map_add' x y := by funext j; simp only [permActReal, Pi.add_apply, liftR_add]; ring
  map_smul' c x := by
    funext j; simp only [permActReal, Pi.smul_apply, smul_eq_mul, liftR_smul, RingHom.id_apply]; ring

lemma permActReal_eVec {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (I : Finset (Fin (n + 1))) :
    permActReal π (eVec I) = eVec (I.map π.symm.toEmbedding) := by
  funext j
  simp only [permActReal, liftR_eVec, eVec, eVecInt, Finset.mem_map, Equiv.coe_toEmbedding]
  have h1 : (∃ x ∈ I, π.symm x = j.succ) ↔ π j.succ ∈ I := by
    constructor
    · rintro ⟨x, hx, h⟩; rw [← h, Equiv.apply_symm_apply]; exact hx
    · intro h; exact ⟨π j.succ, h, by simp⟩
  have h0 : (∃ x ∈ I, π.symm x = 0) ↔ π 0 ∈ I := by
    constructor
    · rintro ⟨x, hx, h⟩; rw [← h, Equiv.apply_symm_apply]; exact hx
    · intro h; exact ⟨π 0, h, by simp⟩
  rw [if_congr h1 rfl rfl, if_congr h0 rfl rfl]
  by_cases ha : π j.succ ∈ I <;> by_cases hb : π 0 ∈ I <;> by_cases hc : (0 : Fin (n + 1)) ∈ I <;>
    simp [ha, hb, hc]

def permChain {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (σ : Finset (Finset (Fin (n + 1)))) : Finset (Finset (Fin (n + 1))) :=
  σ.image (fun I => I.map π.symm.toEmbedding)

lemma permChain_isConeChain {n d : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    {σ : Finset (Finset (Fin (n + 1)))} (hσ : IsConeChain n d σ) :
    IsConeChain n d (permChain π σ) := by
  have hinj : Function.Injective (fun I : Finset (Fin (n + 1)) => I.map π.symm.toEmbedding) := by
    intro A B h
    ext a
    have := congr_arg (fun S => π.symm a ∈ S) h
    simpa using this
  refine ⟨?_, ?_, ?_⟩
  · unfold permChain; rw [Finset.card_image_of_injective _ hinj, hσ.1]
  · intro J hJ
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hJ
    refine ⟨Finset.map_nonempty.mpr (hσ.2.1 I hI).1, fun hu => (hσ.2.1 I hI).2 ?_⟩
    ext a; simp only [Finset.mem_univ, iff_true]
    have : π.symm a ∈ I.map π.symm.toEmbedding := by rw [hu]; exact Finset.mem_univ _
    simpa using this
  · intro J₁ hJ₁ J₂ hJ₂
    obtain ⟨I₁, hI₁, rfl⟩ := Finset.mem_image.mp hJ₁
    obtain ⟨I₂, hI₂, rfl⟩ := Finset.mem_image.mp hJ₂
    rcases hσ.2.2 I₁ hI₁ I₂ hI₂ with h12 | h21
    · exact Or.inl (Finset.map_subset_map.mpr h12)
    · exact Or.inr (Finset.map_subset_map.mpr h21)

lemma coneSet_permChain {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (σ : Finset (Finset (Fin (n + 1)))) :
    coneSet (permChain π σ) = permLinEquiv π '' coneSet σ := by
  have hinj : Function.Injective (fun I : Finset (Fin (n + 1)) => I.map π.symm.toEmbedding) := by
    intro A B h; ext a; have := congr_arg (fun S => π.symm a ∈ S) h; simpa using this
  ext y
  simp only [coneSet, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨∑ I ∈ σ, c (I.map π.symm.toEmbedding) • eVec I,
      ⟨fun I => c (I.map π.symm.toEmbedding), fun I hI => hc _ (Finset.mem_image_of_mem _ hI), rfl⟩, ?_⟩
    rw [map_sum]
    unfold permChain
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    apply Finset.sum_congr rfl
    intro I _
    rw [map_smul]; exact congr_arg (c _ • ·) (permActReal_eVec π I)
  · rintro ⟨x, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨fun J => c (J.map π.toEmbedding), ?_, ?_⟩
    · intro J hJ
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hJ
      have hback : (I.map π.symm.toEmbedding).map π.toEmbedding = I := by
        ext a; simp
      dsimp only
      rw [hback]; exact hc I hI
    · rw [map_sum]
      unfold permChain
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      apply Finset.sum_congr rfl
      intro I _
      have hback : (I.map π.symm.toEmbedding).map π.toEmbedding = I := by
        ext a; simp
      dsimp only
      rw [hback, map_smul]; exact congr_arg (c I • ·) (permActReal_eVec π I)

lemma permActReal_isGeneric {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) {v : Fin n → ℝ}
    (hv : IsGenericFan n v) : IsGenericFan n (permActReal π v) := by
  intro d₁ d₂ σ₁ σ₂ hσ₁ hσ₂ hne hmem
  let τ₁ := permChain π.symm σ₁
  let τ₂ := permChain π.symm σ₂
  have hτ₁ : IsConeChain n d₁ τ₁ := permChain_isConeChain π.symm hσ₁
  have hτ₂ : IsConeChain n d₂ τ₂ := permChain_isConeChain π.symm hσ₂
  have hcone1 : coneSet σ₁ = permLinEquiv π '' coneSet τ₁ := by
    rw [← coneSet_permChain π τ₁]
    congr 1; ext F; simp only [permChain, τ₁, Finset.mem_image]
    constructor
    · intro hF; exact ⟨F.map π.toEmbedding, ⟨F, hF, rfl⟩, by ext a; simp⟩
    · rintro ⟨_, ⟨G, hG, rfl⟩, rfl⟩; convert hG using 1; ext a; simp
  have hcone2 : coneSet σ₂ = permLinEquiv π '' coneSet τ₂ := by
    rw [← coneSet_permChain π τ₂]
    congr 1; ext F; simp only [permChain, τ₂, Finset.mem_image]
    constructor
    · intro hF; exact ⟨F.map π.toEmbedding, ⟨F, hF, rfl⟩, by ext a; simp⟩
    · rintro ⟨_, ⟨G, hG, rfl⟩, rfl⟩; convert hG using 1; ext a; simp
  have hmap : Submodule.span ℝ (coneSet σ₁) ⊔ Submodule.span ℝ (coneSet σ₂) =
      Submodule.map (permLinEquiv π).toLinearMap
        (Submodule.span ℝ (coneSet τ₁) ⊔ Submodule.span ℝ (coneSet τ₂)) := by
    rw [Submodule.map_sup, LinearMap.map_span, LinearMap.map_span, hcone1, hcone2]; rfl
  have hne_τ : Submodule.span ℝ (coneSet τ₁) ⊔ Submodule.span ℝ (coneSet τ₂) ≠ ⊤ := by
    intro htop
    rw [hmap, htop, Submodule.map_top, LinearEquiv.range] at hne
    exact hne rfl
  rw [hmap] at hmem
  obtain ⟨u, hu, hueq⟩ := hmem
  have huv : u = v := (permLinEquiv π).injective hueq
  exact hv d₁ d₂ τ₁ τ₂ hτ₁ hτ₂ hne_τ (huv ▸ hu)

/-- Generic v has all coordinates of liftR v pairwise distinct. -/
lemma liftR_injective_of_generic {n : ℕ} {v : Fin n → ℝ} (hv : IsGenericFan n v) :
    Function.Injective (liftR v) := by
  intro a b hab
  by_contra hne
  -- Build a chain σ of length n - 1 containing {a, b} at the bottom
  let rest : Finset (Fin (n + 1)) := (Finset.univ.erase a).erase b
  have hrest_card : rest.card = n - 1 := by
    have hb_in : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ b⟩
    rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
    omega
  -- Order the elements of rest as c 0, ..., c (n - 2)
  let c : Fin (n - 1) ↪ Fin (n + 1) :=
    (rest.orderIsoOfFin hrest_card).toEmbedding.trans (Function.Embedding.subtype _)
  have hc_mem : ∀ i : Fin (n - 1), c i ∈ rest := fun i => (rest.orderIsoOfFin hrest_card i).2
  have hc_nea : ∀ i : Fin (n - 1), c i ≠ a := fun i =>
    (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hc_mem i))).1
  have hc_neb : ∀ i : Fin (n - 1), c i ≠ b := fun i => (Finset.mem_erase.mp (hc_mem i)).1
  have hc_surj : ∀ x ∈ rest, ∃ i : Fin (n - 1), c i = x := by
    intro x hx
    let f := rest.orderIsoOfFin hrest_card
    exact ⟨f.symm ⟨x, hx⟩, by simp [c, f]⟩
  -- Wait: if n = 0, a = b trivially! So n ≥ 1.
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    exact hne (Fin.ext (by have := a.isLt; have := b.isLt; omega))
  -- For m : Fin (n - 1), let I m := {a, b} ∪ {c j | j < m}
  let I : Fin (n - 1) → Finset (Fin (n + 1)) := fun m =>
    {a, b} ∪ (Finset.univ.filter (fun j : Fin (n - 1) => j.1 < m.1)).image c
  have hI_inj : Function.Injective I := by
    have hlt_ne : ∀ p q : Fin (n - 1), p.1 < q.1 → I p ≠ I q := by
      intro p q hlt heq
      have hmem : c p ∈ I q := by
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      rw [← heq] at hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rcases Finset.mem_insert.mp h1 with hca | hcb
        · exact hc_nea p hca
        · exact hc_neb p (Finset.mem_singleton.mp hcb)
      · obtain ⟨j, hj, hcj⟩ := Finset.mem_image.mp h2
        have hjm : j = p := c.injective hcj
        have hjlt := (Finset.mem_filter.mp hj).2
        rw [hjm] at hjlt; omega
    intro m₁ m₂ heq
    by_contra hne_m
    rcases lt_or_gt_of_ne (fun h => hne_m (Fin.ext h)) with hlt | hgt
    · exact hlt_ne m₁ m₂ hlt heq
    · exact hlt_ne m₂ m₁ hgt heq.symm
  let σ : Finset (Finset (Fin (n + 1))) := Finset.univ.image I
  have hσch : IsConeChain n (n - 1) σ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hI_inj, Finset.card_univ, Fintype.card_fin]
    · intro F hF
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hF
      refine ⟨⟨a, Finset.mem_union_left _ (Finset.mem_insert_self a _)⟩, ?_⟩
      intro hu
      have hm_lt : m.1 < n - 1 := m.2
      have hlast : c ⟨n - 2, by omega⟩ ∈ I m := by rw [hu]; exact Finset.mem_univ _
      rcases Finset.mem_union.mp hlast with h1 | h2
      · rcases Finset.mem_insert.mp h1 with hca | hcb
        · exact hc_nea _ hca
        · exact hc_neb _ (Finset.mem_singleton.mp hcb)
      · obtain ⟨j, hj, hcj⟩ := Finset.mem_image.mp h2
        have hjeq := congr_arg Fin.val (c.injective hcj)
        have hjlt := (Finset.mem_filter.mp hj).2
        dsimp at hjeq; omega
    · intro F₁ hF₁ F₂ hF₂
      obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp hF₁
      obtain ⟨m₂, _, rfl⟩ := Finset.mem_image.mp hF₂
      rcases le_total m₁.1 m₂.1 with h12 | h21
      · left; apply Finset.union_subset_union subset_rfl
        exact Finset.image_subset_image (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 h12⟩)
      · right; apply Finset.union_subset_union subset_rfl
        exact Finset.image_subset_image (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 h21⟩)
  -- Show v ∈ span (coneSet σ) and span (coneSet σ) ≠ ⊤!
  have hne_top : Submodule.span ℝ (coneSet σ) ⊔ Submodule.span ℝ (coneSet ∅) ≠ ⊤ := by
    intro htop
    have hfin := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span ℝ (coneSet σ)) (Submodule.span ℝ (coneSet ∅))
    rw [htop, finrank_top, Module.finrank_fin_fun] at hfin
    have h1 := finrank_span_coneSet_le σ
    have h2 := finrank_span_coneSet_le (∅ : Finset (Finset (Fin (n + 1))))
    rw [hσch.1] at h1
    rw [Finset.card_empty] at h2
    omega
  have hv_mem : v ∈ Submodule.span ℝ (coneSet σ) ⊔ Submodule.span ℝ (coneSet ∅) := by
    apply Submodule.mem_sup_left
    by_cases hn2 : n = 1
    · subst hn2
      -- Fin 2 has only 0 and 1, so {a, b} = {0, 1}, hence liftR v 0 = liftR v 1, so v 0 = 0!
      have hv0 : v = 0 := by
        funext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        change v 0 = 0
        fin_cases a <;> fin_cases b
        · exact absurd rfl hne
        · have h01 : liftR v 0 = liftR v (Fin.succ 0) := hab
          simp only [liftR_zero, liftR_succ] at h01
          exact h01.symm
        · have h10 : liftR v (Fin.succ 0) = liftR v 0 := hab
          simp only [liftR_zero, liftR_succ] at h10
          exact h10
        · exact absurd rfl hne
      rw [hv0]; exact Submodule.zero_mem _
    · have hn_ge2 : 2 ≤ n := by omega
      -- Express v as linear combination of eVec (I m) for m : Fin (n - 1)!
      let last_c : Fin (n + 1) := c ⟨n - 2, by omega⟩
      have he_ab : eVec {a, b} ∈ Submodule.span ℝ (coneSet σ) := by
        have hI0 : I ⟨0, by omega⟩ = {a, b} := by
          ext x
          simp only [I, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, Nat.not_lt_zero, false_and, exists_false, or_false]
        rw [← hI0]
        exact Submodule.subset_span (eVec_mem_coneSet (Finset.mem_image_of_mem I (Finset.mem_univ _)))
      have he_ci : ∀ j : Fin (n - 2), eVec {c ⟨j.1, by omega⟩} ∈ Submodule.span ℝ (coneSet σ) := by
        intro j
        have hdiff : eVec (I ⟨j.1 + 1, by omega⟩) - eVec (I ⟨j.1, by omega⟩) =
            eVec {c ⟨j.1, by omega⟩} := by
          apply eq_of_liftR_const (c := (if (0 : Fin (n + 1)) ∈ I ⟨j.1, by omega⟩ then (1 : ℝ) else 0) +
            (if (0 : Fin (n + 1)) ∈ ({c ⟨j.1, by omega⟩} : Finset _) then 1 else 0) -
            (if (0 : Fin (n + 1)) ∈ I ⟨j.1 + 1, by omega⟩ then 1 else 0))
          intro x
          rw [liftR_sub, liftR_eVec, liftR_eVec, liftR_eVec]
          have hx_iff : x ∈ I ⟨j.1 + 1, by omega⟩ ↔ x ∈ I ⟨j.1, by omega⟩ ∨ x = c ⟨j.1, by omega⟩ := by
            simp only [I, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (h | ⟨t, ht, rfl⟩)
              · exact Or.inl (Or.inl h)
              · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | heq
                · exact Or.inl (Or.inr ⟨t, hlt, rfl⟩)
                · exact Or.inr (congr_arg c (Fin.ext heq))
            · rintro ((h | ⟨t, ht, rfl⟩) | rfl)
              · exact Or.inl h
              · exact Or.inr ⟨t, by omega, rfl⟩
              · exact Or.inr ⟨⟨j.1, by omega⟩, by dsimp; omega, rfl⟩
          have hdisj : c ⟨j.1, by omega⟩ ∉ I ⟨j.1, by omega⟩ := by
            intro h
            rcases Finset.mem_union.mp h with h1 | h2
            · rcases Finset.mem_insert.mp h1 with hca | hcb
              · exact hc_nea _ hca
              · exact hc_neb _ (Finset.mem_singleton.mp hcb)
            · obtain ⟨t, ht, hct⟩ := Finset.mem_image.mp h2
              have hteq := congr_arg Fin.val (c.injective hct)
              have htlt := (Finset.mem_filter.mp ht).2
              dsimp at hteq htlt; omega
          by_cases hx1 : x ∈ I ⟨j.1, by omega⟩
          · have hx2 : x ∈ I ⟨j.1 + 1, by omega⟩ := hx_iff.mpr (Or.inl hx1)
            have hx3 : x ∉ ({c ⟨j.1, by omega⟩} : Finset _) := by
              rw [Finset.mem_singleton]; exact fun h => hdisj (h ▸ hx1)
            rw [if_pos hx2, if_pos hx1, if_neg hx3]; ring
          · by_cases hx3 : x = c ⟨j.1, by omega⟩
            · have hx2 : x ∈ I ⟨j.1 + 1, by omega⟩ := hx_iff.mpr (Or.inr hx3)
              have hx3' : x ∈ ({c ⟨j.1, by omega⟩} : Finset _) := Finset.mem_singleton.mpr hx3
              rw [if_pos hx2, if_neg hx1, if_pos hx3']; ring
            · have hx2 : x ∉ I ⟨j.1 + 1, by omega⟩ := fun h => by
                rcases hx_iff.mp h with h' | h'; exact hx1 h'; exact hx3 h'
              have hx3' : x ∉ ({c ⟨j.1, by omega⟩} : Finset _) := by
                rwa [Finset.mem_singleton]
              rw [if_neg hx2, if_neg hx1, if_neg hx3']; ring
        rw [← hdiff]
        exact Submodule.sub_mem _
          (Submodule.subset_span (eVec_mem_coneSet (Finset.mem_image_of_mem I (Finset.mem_univ _))))
          (Submodule.subset_span (eVec_mem_coneSet (Finset.mem_image_of_mem I (Finset.mem_univ _))))
      let w : Fin n → ℝ :=
        (liftR v a - liftR v last_c) • eVec {a, b} +
        ∑ j : Fin (n - 2), (liftR v (c ⟨j.1, by omega⟩) - liftR v last_c) • eVec {c ⟨j.1, by omega⟩}
      have hw_mem : w ∈ Submodule.span ℝ (coneSet σ) :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ he_ab)
          (Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (he_ci j)))
      have hvw : v = w := by
        apply eq_of_liftR_const (c := liftR v last_c +
          (liftR v a - liftR v last_c) * (if (0 : Fin (n + 1)) ∈ ({a, b} : Finset _) then (1 : ℝ) else 0) +
          ∑ j : Fin (n - 2), (liftR v (c ⟨j.1, by omega⟩) - liftR v last_c) *
            (if (0 : Fin (n + 1)) ∈ ({c ⟨j.1, by omega⟩} : Finset _) then (1 : ℝ) else 0))
        intro x
        dsimp only [w]
        rw [liftR_add, liftR_smul, liftR_eVec, liftR_sum]
        have hsum_x : ∑ j : Fin (n - 2), liftR ((liftR v (c ⟨j.1, by omega⟩) - liftR v last_c) •
            eVec {c ⟨j.1, by omega⟩}) x =
            (∑ j : Fin (n - 2), if x = c ⟨j.1, by omega⟩ then liftR v (c ⟨j.1, by omega⟩) - liftR v last_c else 0) -
            (∑ j : Fin (n - 2), (liftR v (c ⟨j.1, by omega⟩) - liftR v last_c) *
              (if (0 : Fin (n + 1)) ∈ ({c ⟨j.1, by omega⟩} : Finset _) then (1 : ℝ) else 0)) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          rw [liftR_smul, liftR_eVec]
          by_cases hx : x = c ⟨j.1, by omega⟩ <;>
            by_cases h0c : (0 : Fin (n + 1)) = c ⟨j.1, by omega⟩ <;>
            simp [hx, h0c] <;> ring
        rw [hsum_x]
        by_cases hxa : x = a
        · rw [hxa]
          have h0sum : ∑ j : Fin (n - 2), (if a = c ⟨j.1, by omega⟩ then liftR v (c ⟨j.1, by omega⟩) - liftR v last_c else 0) = 0 :=
            Finset.sum_eq_zero (fun j _ => if_neg (Ne.symm (hc_nea _)))
          have ha_ab : a ∈ ({a, b} : Finset (Fin (n + 1))) := by simp
          rw [h0sum, if_pos ha_ab]; ring
        · by_cases hxb : x = b
          · rw [hxb]
            have h0sum : ∑ j : Fin (n - 2), (if b = c ⟨j.1, by omega⟩ then liftR v (c ⟨j.1, by omega⟩) - liftR v last_c else 0) = 0 :=
              Finset.sum_eq_zero (fun j _ => if_neg (Ne.symm (hc_neb _)))
            have hb_ab : b ∈ ({a, b} : Finset (Fin (n + 1))) := by simp
            rw [h0sum, hab, if_pos hb_ab]; ring
          · have hxrest : x ∈ rest := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩⟩
            obtain ⟨t, rfl⟩ := hc_surj x hxrest
            have hnot_ab : c t ∉ ({a, b} : Finset (Fin (n + 1))) := by
              simp [hc_nea t, hc_neb t]
            rw [if_neg hnot_ab]
            by_cases ht_last : t.1 = n - 2
            · have hteq : t = ⟨n - 2, by omega⟩ := Fin.ext ht_last
              have h0sum : ∑ j : Fin (n - 2), (if c t = c ⟨j.1, by omega⟩ then liftR v (c ⟨j.1, by omega⟩) - liftR v last_c else 0) = 0 := by
                apply Finset.sum_eq_zero; intro j _
                rw [if_neg]; intro h; have := congr_arg Fin.val (c.injective h); dsimp at this; omega
              rw [h0sum, hteq]; dsimp only [last_c]; ring
            · have ht_lt : t.1 < n - 2 := by omega
              rw [Finset.sum_eq_single ⟨t.1, ht_lt⟩]
              · simp; ring
              · intro j _ hne_j
                rw [if_neg]; intro h
                have := congr_arg Fin.val (c.injective h); dsimp at this
                exact hne_j (Fin.ext this.symm)
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rwa [hvw]
  exact hv (n - 1) 0 σ ∅ hσch ⟨rfl, by simp, by simp⟩ hne_top hv_mem

-- Invariance of matroid invariants under mapEquiv

lemma mapEquiv_eRk {n : ℕ} (M : Matroid (Fin (n + 1))) (e : Equiv.Perm (Fin (n + 1)))
    (X : Set (Fin (n + 1))) :
    (M.mapEquiv e).eRk X = M.eRk (e.symm '' X) := by
  apply le_antisymm
  · rw [Matroid.eRk_le_iff]
    intro I hIX hI
    rw [Matroid.mapEquiv_indep_iff] at hI
    calc I.encard = (e.symm '' I).encard := (e.symm.injective.encard_image I).symm
      _ ≤ M.eRk (e.symm '' X) := hI.encard_le_eRk_of_subset (Set.image_mono hIX)
  · rw [Matroid.eRk_le_iff]
    intro I hIX hI
    have hIe : (M.mapEquiv e).Indep (e '' I) := by
      rw [Matroid.mapEquiv_indep_iff, Set.image_image]; simpa using hI
    have hsub : e '' I ⊆ X := by
      rintro y ⟨x, hx, rfl⟩
      obtain ⟨z, hz, hze⟩ := hIX hx
      have : e z = z → True := fun _ => trivial
      simpa [← hze] using hz
    calc I.encard = (e '' I).encard := (e.injective.encard_image I).symm
      _ ≤ (M.mapEquiv e).eRk X := hIe.encard_le_eRk_of_subset hsub

lemma mapEquiv_rk {n : ℕ} (M : Matroid (Fin (n + 1))) (e : Equiv.Perm (Fin (n + 1)))
    (F : Finset (Fin (n + 1))) :
    rk (M.mapEquiv e) (F.map e.toEmbedding) = rk M F := by
  unfold rk
  rw [Finset.coe_map, mapEquiv_eRk, Set.image_image]
  simp

lemma mapEquiv_isSimpleRank {n r : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r)
    (e : Equiv.Perm (Fin (n + 1))) : IsSimpleRank (M.mapEquiv e) r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matroid.mapEquiv_ground_eq, hM.1, Set.image_univ_of_surjective e.surjective]
  · rw [Matroid.eRank_def, Matroid.mapEquiv_ground_eq, mapEquiv_eRk, Set.image_image]
    simp only [Equiv.symm_apply_apply, Set.image_id', Matroid.eRk_ground]
    exact hM.2.1
  · intro x
    rw [mapEquiv_eRk, Set.image_singleton]
    exact hM.2.2.1 (e.symm x)
  · intro x y hxy
    rw [mapEquiv_eRk, Set.image_pair]
    exact hM.2.2.2 (e.symm x) (e.symm y) (fun h => hxy (e.symm.injective h))

lemma mapEquiv_isFlat_iff {n : ℕ} {M : Matroid (Fin (n + 1))} (hE : M.E = Set.univ)
    (e : Equiv.Perm (Fin (n + 1))) (F : Finset (Fin (n + 1))) :
    (M.mapEquiv e).IsFlat ((F.map e.toEmbedding : Finset (Fin (n + 1))) : Set (Fin (n + 1))) ↔
      M.IsFlat (F : Set (Fin (n + 1))) := by
  have hcl : ∀ X : Set (Fin (n + 1)), (M.mapEquiv e).closure X = e '' M.closure (e.symm '' X) := by
    intro X
    ext y
    obtain ⟨I, hI⟩ := M.exists_isBasis' (e.symm '' X)
    have hI' : (M.mapEquiv e).IsBasis (e '' I) X := by
      rw [Matroid.mapEquiv_isBasis_iff, Set.image_image]
      simp only [Equiv.symm_apply_apply, Set.image_id']
      exact hI.isBasis (by rw [hE]; exact Set.subset_univ _)
    have h1 := hI'.closure_eq_closure
    have h2 := hI.closure_eq_closure
    rw [← h1, ← h2, Set.mem_image, hI'.indep.mem_closure_iff']
    simp_rw [hI.indep.mem_closure_iff']
    simp only [Matroid.mapEquiv_ground_eq, hE, Set.image_univ_of_surjective e.surjective, Set.mem_univ,
      true_and]
    constructor
    · intro h
      refine ⟨e.symm y, ?_, by simp⟩
      intro hdep
      have hdep' : (M.mapEquiv e).Indep (insert y (e '' I)) := by
        rw [Matroid.mapEquiv_indep_iff, Set.image_insert_eq, Set.image_image]
        simpa using hdep
      obtain ⟨x, hxI, hxy⟩ := h hdep'
      rwa [← hxy, Equiv.symm_apply_apply]
    · rintro ⟨x, hx, rfl⟩ hind
      rw [Matroid.mapEquiv_indep_iff, Set.image_insert_eq, Set.image_image] at hind
      simp only [Equiv.symm_apply_apply, Set.image_id'] at hind
      exact ⟨x, hx hind, rfl⟩
  rw [Matroid.isFlat_iff_closure_eq, Matroid.isFlat_iff_closure_eq, hcl, Finset.coe_map, Set.image_image]
  simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply, Set.image_id']
  exact e.injective.image_injective.eq_iff

lemma mapEquiv_mobius {n : ℕ} {M : Matroid (Fin (n + 1))} (hE : M.E = Set.univ)
    (e : Equiv.Perm (Fin (n + 1))) :
    ∀ (m : ℕ) (F : Finset (Fin (n + 1))), F.card ≤ m →
      mobius (M.mapEquiv e) (F.map e.toEmbedding) = mobius M F := by
  intro m
  induction m with
  | zero =>
    intro F hF
    have h0 : F = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hF)
    subst h0; unfold mobius; simp
  | succ m ih =>
    intro F hF
    by_cases h0 : F = ∅
    · subst h0; unfold mobius; simp
    · have hne : F.map e.toEmbedding ≠ ∅ := by simpa using h0
      rw [mobius_eq_neg_sum _ hne, mobius_eq_neg_sum _ h0]
      congr 1
      symm
      apply Finset.sum_bij (fun G _ => G.map e.toEmbedding)
      · intro G hG
        have hGm := Finset.mem_filter.mp hG
        have hGflat : M.IsFlat (G : Set (Fin (n + 1))) := (Finset.mem_filter.mp hGm.1).2
        simp only [Finset.mem_filter, flats, Finset.mem_univ, true_and]
        exact ⟨(mapEquiv_isFlat_iff hE e G).mpr hGflat, Finset.map_ssubset_map.mpr hGm.2⟩
      · intro G₁ _ G₂ _ h
        ext a; have := congr_arg (fun S => e a ∈ S) h; simpa using this
      · intro H hH
        have hHm := Finset.mem_filter.mp hH
        have hHflat : (M.mapEquiv e).IsFlat (H : Set (Fin (n + 1))) := (Finset.mem_filter.mp hHm.1).2
        let G := H.map e.symm.toEmbedding
        have hGe : G.map e.toEmbedding = H := by ext a; simp [G]
        refine ⟨G, ?_, hGe⟩
        simp only [Finset.mem_filter, flats, Finset.mem_univ, true_and]
        refine ⟨(mapEquiv_isFlat_iff hE e G).mp (by rwa [hGe]), ?_⟩
        rw [← Finset.map_ssubset_map (f := e.toEmbedding), hGe]; exact hHm.2
      · intro G hG
        have hlt : G.card < F.card := Finset.card_lt_card (Finset.mem_filter.mp hG).2
        exact (ih G (by omega)).symm

lemma mapEquiv_muUpper {n r k : ℕ} {M : Matroid (Fin (n + 1))} (hM : IsSimpleRank M r)
    (e : Equiv.Perm (Fin (n + 1))) :
    muUpper (M.mapEquiv e) r k = muUpper M r k := by
  have hcp : charPoly (M.mapEquiv e) r = charPoly M r := by
    unfold charPoly
    symm
    apply Finset.sum_bij (fun F _ => F.map e.toEmbedding)
    · intro F hF
      simp only [flats, Finset.mem_filter, Finset.mem_univ, true_and] at hF ⊢
      exact (mapEquiv_isFlat_iff hM.1 e F).mpr hF
    · intro F₁ _ F₂ _ h
      ext a; have := congr_arg (fun S => e a ∈ S) h; simpa using this
    · intro H hH
      let F := H.map e.symm.toEmbedding
      have hFe : F.map e.toEmbedding = H := by ext a; simp [F]
      refine ⟨F, ?_, hFe⟩
      simp only [flats, Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
      exact (mapEquiv_isFlat_iff hM.1 e F).mp (by rwa [hFe])
    · intro F _
      rw [mapEquiv_mobius hM.1 e F.card F le_rfl, mapEquiv_rk M e F]
  unfold muUpper reducedCharPoly
  rw [hcp]

lemma mapEquiv_trunc {n : ℕ} (M : Matroid (Fin (n + 1))) (e : Equiv.Perm (Fin (n + 1))) (k : ℕ) :
    truncMatroid (M.mapEquiv e) k = (truncMatroid M k).mapEquiv e := by
  rw [Matroid.ext_iff_indep]
  refine ⟨rfl, fun I _ => ?_⟩
  simp only [truncMatroid_indep_iff, Matroid.mapEquiv_indep_iff]
  have hcard : (e.symm '' I).ncard = I.ncard :=
    Set.ncard_image_of_injective I e.symm.injective
  rw [hcard]

lemma coneLattice_permChain {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (σ : Finset (Finset (Fin (n + 1)))) :
    coneLattice (permChain π σ) = (coneLattice σ).map (permAddEquiv π).toAddMonoidHom := by
  unfold coneLattice sublatticeOfCone
  rw [AddMonoidHom.map_closure]
  congr 1
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_image, coneSet_permChain]
  constructor
  · rintro ⟨x, hx, hxz⟩
    refine ⟨permAddEquiv π.symm z, ?_, ?_⟩
    · have hcoe : (fun j => ((permAddEquiv π.symm z) j : ℝ)) = x := by
        apply (permLinEquiv π).injective
        rw [hxz]
        funext j
        change liftR (fun i => ((permActInt π.symm z) i : ℝ)) (π j.succ) -
          liftR (fun i => ((permActInt π.symm z) i : ℝ)) (π 0) = (z j : ℝ)
        have hlift : ∀ a : Fin (n + 1),
            liftR (fun i => ((permActInt π.symm z) i : ℝ)) a = (liftZ (permActInt π.symm z) a : ℝ) := by
          intro a; refine Fin.cases ?_ (fun i => ?_) a <;> simp
        rw [hlift, hlift, liftZ_permActInt, liftZ_permActInt]
        simp only [Equiv.symm_apply_apply, liftZ_succ, liftZ_zero, Int.cast_sub]
        ring
      rwa [hcoe]
    · change permActInt π (permActInt π.symm z) = z
      rw [permActInt_comp]; simp [permActInt_refl]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨fun j => (w j : ℝ), hw, ?_⟩
    funext j
    change liftR (fun i => (w i : ℝ)) (π j.succ) - liftR (fun i => (w i : ℝ)) (π 0) =
      ((permActInt π w) j : ℝ)
    have hlift : ∀ a : Fin (n + 1),
        liftR (fun i => (w i : ℝ)) a = (liftZ w a : ℝ) := by
      intro a; refine Fin.cases ?_ (fun i => ?_) a <;> simp
    rw [hlift, hlift]; simp [permActInt]

theorem prove_claim_3 : claim_3 := by
  intro n r k M hM hkr v hvgen
  have hinj : Function.Injective (liftR v) := liftR_injective_of_generic hvgen
  let π : Equiv.Perm (Fin (n + 1)) := Tuple.sort (liftR v)
  have hmono_π : StrictMono (liftR v ∘ π) :=
    (Tuple.monotone_sort (liftR v)).strictMono_of_injective (hinj.comp π.injective)
  let w : Fin n → ℝ := permActReal π v
  have hwgen : IsGenericFan n w := permActReal_isGeneric π hvgen
  have hwmono : StrictMono w := by
    intro i j hij
    have h := hmono_π (Fin.succ_lt_succ_iff.mpr hij)
    simp only [Function.comp_apply] at h
    dsimp only [w, permActReal]; linarith
  have hwpos : ∀ i : Fin n, 0 < w i := by
    intro i
    have h := hmono_π (Fin.succ_pos i)
    simp only [Function.comp_apply] at h
    dsimp only [w, permActReal]; linarith
  let M' := M.mapEquiv π.symm
  have hM' : IsSimpleRank M' r := mapEquiv_isSimpleRank hM π.symm
  have hmu : muUpper M r k = muUpper M' r k := (mapEquiv_muUpper hM π.symm).symm
  rw [hmu, claim_3_of_strictMono hM' hkr hwgen hwmono hwpos]
  -- Show fanDisplacementDeg for (M', w) equals fanDisplacementDeg for (M, v)!
  unfold fanDisplacementDeg
  symm
  have hperm_inv : ∀ σ : Finset (Finset (Fin (n + 1))), permChain π.symm (permChain π σ) = σ := by
    intro σ; ext F; simp only [permChain, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨G, hG, rfl⟩, rfl⟩; convert hG using 1; ext a; simp
    · intro hF; exact ⟨F.map π.symm.toEmbedding, ⟨F, hF, rfl⟩, by ext a; simp⟩
  have hperm_inv' : ∀ σ : Finset (Finset (Fin (n + 1))), permChain π (permChain π.symm σ) = σ := by
    intro σ; ext F; simp only [permChain, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨G, hG, rfl⟩, rfl⟩; convert hG using 1; ext a; simp
    · intro hF; exact ⟨F.map π.toEmbedding, ⟨F, hF, rfl⟩, by ext a; simp⟩
  apply Finset.sum_bij (fun σ₁ _ => permChain π σ₁)
  · intro σ₁ hσ₁; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, permChain_isConeChain π (Finset.mem_filter.mp hσ₁).2⟩
  · intro a _ b _ h; rw [← hperm_inv a, ← hperm_inv b, h]
  · intro τ₁ hτ₁; exact ⟨permChain π.symm τ₁,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, permChain_isConeChain π.symm (Finset.mem_filter.mp hτ₁).2⟩,
      hperm_inv' τ₁⟩
  · intro σ₁ hσ₁
    apply Finset.sum_bij (fun σ₂ _ => permChain π σ₂)
    · intro σ₂ hσ₂; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, permChain_isConeChain π (Finset.mem_filter.mp hσ₂).2⟩
    · intro a _ b _ h; rw [← hperm_inv a, ← hperm_inv b, h]
    · intro τ₂ hτ₂; exact ⟨permChain π.symm τ₂,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, permChain_isConeChain π.symm (Finset.mem_filter.mp hτ₂).2⟩,
        hperm_inv' τ₂⟩
    · intro σ₂ hσ₂
      -- 1. Nonempty intersection preserved by permLinEquiv π
      have hinter_iff :
          (coneSet σ₁ ∩ ((fun x => x + v) '' coneSet σ₂)).Nonempty ↔
          (coneSet (permChain π σ₁) ∩ ((fun x => x + w) '' coneSet (permChain π σ₂))).Nonempty := by
        rw [coneSet_permChain, coneSet_permChain]
        constructor
        · rintro ⟨y, hy1, x, hx2, rfl⟩
          refine ⟨permLinEquiv π (x + v), ⟨x + v, hy1, rfl⟩, permLinEquiv π x, ⟨x, hx2, rfl⟩, ?_⟩
          rw [map_add]; rfl
        · rintro ⟨y, ⟨u, hu1, rfl⟩, z, ⟨x, hx2, rfl⟩, heq⟩
          have hu_eq : u = x + v := (permLinEquiv π).injective (by rw [map_add]; exact heq.symm)
          exact ⟨u, hu1, x, hx2, hu_eq.symm⟩
      -- 2. Lattice index preserved by permAddEquiv π
      have hindex : (coneLattice σ₁ ⊔ coneLattice σ₂).index =
          (coneLattice (permChain π σ₁) ⊔ coneLattice (permChain π σ₂)).index := by
        rw [coneLattice_permChain, coneLattice_permChain, ← AddSubgroup.map_sup]
        exact (AddSubgroup.index_map_equiv (coneLattice σ₁ ⊔ coneLattice σ₂) (permAddEquiv π)).symm
      -- 3. bergmanWeight of Trunc_{n-k}(U_n) invariant under permChain π
      have hw1 : bergmanWeight (truncMatroid (unifMatroid n) (n - k)) (n - k) σ₁ =
          bergmanWeight (truncMatroid (unifMatroid n) (n - k)) (n - k) (permChain π σ₁) := by
        unfold bergmanWeight
        have hiff : IsTopCone (truncMatroid (unifMatroid n) (n - k)) (n - k) σ₁ ↔
            IsTopCone (truncMatroid (unifMatroid n) (n - k)) (n - k) (permChain π σ₁) := by
          rw [topCone_truncUnif_iff (Nat.sub_le n k), topCone_truncUnif_iff (Nat.sub_le n k)]
          constructor
          · rintro ⟨hch, hcards⟩
            refine ⟨permChain_isConeChain π hch, fun J hJ => ?_⟩
            obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hJ
            simpa using hcards I hI
          · rintro ⟨hch, hcards⟩
            refine ⟨by rw [← hperm_inv σ₁]; exact permChain_isConeChain π.symm hch, fun I hI => ?_⟩
            have := hcards (I.map π.symm.toEmbedding) (Finset.mem_image_of_mem _ hI)
            simpa using this
        rw [if_congr hiff rfl rfl]
      -- 4. cremWeight of bergmanWeight (Trunc_k M) invariant under permChain π
      have hw2 : cremWeight (bergmanWeight (truncMatroid M k) k) σ₂ =
          cremWeight (bergmanWeight (truncMatroid M' k) k) (permChain π σ₂) := by
        unfold cremWeight bergmanWeight
        have hcrem_perm : cremChain (permChain π σ₂) = permChain π (cremChain σ₂) := by
          ext J
          simp only [cremChain, permChain, Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨I, hI, rfl⟩, rfl⟩
            refine ⟨Finset.univ \ I, ⟨I, hI, rfl⟩, ?_⟩
            ext a; simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
              Equiv.coe_toEmbedding]
            constructor
            · rintro ⟨x, hx, rfl⟩; intro h; obtain ⟨y, hy, hyx⟩ := h; exact hx (by rwa [π.symm.injective hyx] at hy)
            · intro h; exact ⟨π a, fun hI => h ⟨π a, hI, by simp⟩, by simp⟩
          · rintro ⟨_, ⟨I, hI, rfl⟩, rfl⟩
            refine ⟨I.map π.symm.toEmbedding, ⟨I, hI, rfl⟩, ?_⟩
            ext a; simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
              Equiv.coe_toEmbedding]
            constructor
            · intro h; exact ⟨π a, fun hI => h ⟨π a, hI, by simp⟩, by simp⟩
            · rintro ⟨x, hx, rfl⟩ h; obtain ⟨y, hy, hyx⟩ := h; exact hx (by rwa [π.symm.injective hyx] at hy)
        rw [hcrem_perm]
        have hiff : IsTopCone (truncMatroid M k) k (cremChain σ₂) ↔
            IsTopCone (truncMatroid M' k) k (permChain π (cremChain σ₂)) := by
          unfold IsTopCone
          rw [mapEquiv_trunc M π.symm k]
          constructor
          · rintro ⟨hch, hfl⟩
            refine ⟨permChain_isConeChain π hch, fun J hJ => ?_⟩
            obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hJ
            exact (mapEquiv_isFlat_iff (by rw [truncMatroid_ground, hM.1]) π.symm I).mpr (hfl I hI)
          · rintro ⟨hch, hfl⟩
            refine ⟨by rw [← hperm_inv (cremChain σ₂)]; exact permChain_isConeChain π.symm hch, fun I hI => ?_⟩
            have h1 := hfl (I.map π.symm.toEmbedding) (Finset.mem_image_of_mem _ hI)
            exact (mapEquiv_isFlat_iff (by rw [truncMatroid_ground, hM.1]) π.symm I).mp h1
        rw [if_congr hiff rfl rfl]
      rw [if_congr hinter_iff (by rw [hindex]) rfl, hw1, hw2]

end Audit.A2862
