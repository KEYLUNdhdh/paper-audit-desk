import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.BigOperators.Field

set_option autoImplicit false

namespace Audit.A2823

open scoped BigOperators Matrix

/-- Trace product of two k x m matrices over F: <M, N> = Tr(M N^t) (Definition 2). -/
def traceProd {F : Type} [Field F] {k m : ℕ}
    (M N : Matrix (Fin k) (Fin m) F) : F :=
  Matrix.trace (M * Nᵀ)

/-- Dual of a Delsarte rank-metric code C <= Mat(k x m, F) (Definition 3). -/
def delsarteDual {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    Submodule F (Matrix (Fin k) (Fin m) F) where
  carrier := { N | ∀ M ∈ C, traceProd M N = 0 }
  zero_mem' := fun M _ => by simp [traceProd]
  add_mem' := fun {N₁ N₂} h₁ h₂ M hM => by
    change Matrix.trace (M * (N₁ + N₂)ᵀ) = 0
    rw [Matrix.transpose_add, Matrix.mul_add, Matrix.trace_add]
    exact (add_zero (0 : F)).symm ▸ congrArg₂ (· + ·) (h₁ M hM) (h₂ M hM)
  smul_mem' := fun c {N} hN M hM => by
    change Matrix.trace (M * (c • N)ᵀ) = 0
    rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul]
    have h0 : c • Matrix.trace (M * Nᵀ) = c • (0 : F) := congrArg (c • ·) (hN M hM)
    rwa [smul_zero] at h0

/-- Minimum rank of a Delsarte rank-metric code (Definition 3). -/
noncomputable def minrk {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) : ℕ :=
  sInf { r : ℕ | ∃ M ∈ C, Matrix.rank M = r ∧ 0 < r }

/-- Maximum rank of a Delsarte rank-metric code (Definition 3). -/
noncomputable def maxrk {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) : ℕ :=
  sSup { r : ℕ | ∃ M ∈ C, Matrix.rank M = r }

/-- Maximum rank distance (MRD) code (Definition 9). -/
def IsMRD {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) : Prop :=
  C = ⊥ ∨ Module.finrank F C = max k m * (min k m - minrk C + 1)

/-- Rank distribution A_i(C) of a Delsarte rank-metric code (Definition 11). -/
noncomputable def rankDist {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) (i : ℕ) : ℕ :=
  Nat.card { M : C // Matrix.rank M.1 = i }

/-- Rank of a vector alpha in E^k over the base field F (Definition 13). -/
noncomputable def gabRank (F : Type) {E : Type} [Field F] [Field E] [Algebra F E] {k : ℕ}
    (α : Fin k → E) : ℕ :=
  Module.finrank F (Submodule.span F (Set.range α))

/-- Minimum rank of a Gabidulin code C <= E^k (Definition 13). -/
noncomputable def gabMinrk (F : Type) {E : Type} [Field F] [Field E] [Algebra F E] {k : ℕ}
    (C : Submodule E (Fin k → E)) : ℕ :=
  sInf { r : ℕ | ∃ α ∈ C, gabRank F α = r ∧ α ≠ 0 }

/-- Maximum rank of a Gabidulin code C <= E^k (Definition 13). -/
noncomputable def gabMaxrk (F : Type) {E : Type} [Field F] [Field E] [Algebra F E] {k : ℕ}
    (C : Submodule E (Fin k → E)) : ℕ :=
  sSup { r : ℕ | ∃ α ∈ C, gabRank F α = r }

/-- Rank distribution A_i(C) of a Gabidulin code C <= E^k (Definition 13). -/
noncomputable def gabRankDist (F : Type) {E : Type} [Field F] [Field E] [Algebra F E] {k : ℕ}
    (C : Submodule E (Fin k → E)) (i : ℕ) : ℕ :=
  Nat.card { α : C // gabRank F α.1 = i }

/-- Dual of a Gabidulin code C <= E^k under the standard inner product (Definition 13). -/
def gabDual {E : Type} [Field E] {k : ℕ}
    (C : Submodule E (Fin k → E)) : Submodule E (Fin k → E) where
  carrier := { β | ∀ α ∈ C, dotProduct α β = 0 }
  zero_mem' := fun α _ => by simp
  add_mem' := fun {β₁ β₂} h₁ h₂ α hα => by
    rw [dotProduct_add, h₁ α hα, h₂ α hα, add_zero]
  smul_mem' := fun c {β} hβ α hα => by
    rw [dotProduct_smul, hβ α hα, smul_zero]

/-- Matrix M_G(alpha) associated to alpha in E^k with respect to F-basis G (Definition 14). -/
noncomputable def assocMatrix {F E : Type} [Field F] [Field E] [Algebra F E] {k m : ℕ}
    (G : Module.Basis (Fin m) F E) (α : Fin k → E) : Matrix (Fin k) (Fin m) F :=
  Matrix.of fun i j => G.repr (α i) j

/-- F-linear map sending alpha in E^k to M_G(alpha) in Mat(k x m, F). -/
noncomputable def assocMatrixLin {F E : Type} [Field F] [Field E] [Algebra F E] {k m : ℕ}
    (G : Module.Basis (Fin m) F E) : (Fin k → E) →ₗ[F] Matrix (Fin k) (Fin m) F where
  toFun := assocMatrix G
  map_add' := fun α β => by ext i j; simp [assocMatrix]
  map_smul' := fun c α => by ext i j; simp [assocMatrix]

/-- Associated Delsarte code C_G(C) of a Gabidulin code C (Definition 14). -/
noncomputable def assocCode {F E : Type} [Field F] [Field E] [Algebra F E] {k m : ℕ}
    (G : Module.Basis (Fin m) F E) (C : Submodule E (Fin k → E)) :
    Submodule F (Matrix (Fin k) (Fin m) F) :=
  Submodule.map (assocMatrixLin G) (C.restrictScalars F)

/-- Trace map Trace(alpha) = sum_{r=0}^{m-1} alpha^{q^r} on F_{q^m}/F_q (Definition 19). -/
def fieldTrace (F : Type) {E : Type} [Field F] [Fintype F] [Field E] [Algebra F E]
    (m : ℕ) (α : E) : E :=
  ∑ r : Fin m, α ^ (Fintype.card F ^ r.val)

/-- Orthogonal (dual) bases of F_{q^m} over F_q (Definition 19). -/
def AreOrthogonalBases {F E : Type} [Field F] [Fintype F] [Field E] [Algebra F E] {m : ℕ}
    (G G' : Module.Basis (Fin m) F E) : Prop :=
  ∀ i j : Fin m, fieldTrace F m (G' i * G j) = if i = j then 1 else 0

/-- Gaussian q-binomial coefficient [s ; t]_q for integers s, t (Definition 23). -/
def qBinom (q : ℕ) (s t : ℤ) : ℚ :=
  if s < 0 ∨ t < 0 ∨ t > s then 0
  else if t = 0 then 1
  else ∏ i ∈ Finset.Icc 1 t.toNat, ((q : ℚ) ^ (s.toNat - i + 1) - 1) / ((q : ℚ) ^ i - 1)

/-- Column space of a matrix M in Mat(k x m, F) (Notation 1). -/
def colsp {F : Type} [Field F] {k m : ℕ} (M : Matrix (Fin k) (Fin m) F) :
    Submodule F (Fin k → F) :=
  Submodule.span F (Set.range fun j : Fin m => fun i : Fin k => M i j)

/-- Space Mat_U(k x m, F) of matrices whose column space lies in U (Notation 25). -/
def matSubspace {F : Type} [Field F] {k : ℕ} (m : ℕ) (U : Submodule F (Fin k → F)) :
    Submodule F (Matrix (Fin k) (Fin m) F) where
  carrier := { M | colsp M ≤ U }
  zero_mem' := by
    change colsp (0 : Matrix (Fin k) (Fin m) F) ≤ U
    rw [colsp, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact U.zero_mem
  add_mem' := fun {M N} hM hN => by
    change colsp (M + N) ≤ U
    rw [colsp, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hMj : (fun i => M i j) ∈ U := hM (Submodule.subset_span ⟨j, rfl⟩)
    have hNj : (fun i => N i j) ∈ U := hN (Submodule.subset_span ⟨j, rfl⟩)
    exact U.add_mem hMj hNj
  smul_mem' := fun c {M} hM => by
    change colsp (c • M) ≤ U
    rw [colsp, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hMj : (fun i => M i j) ∈ U := hM (Submodule.subset_span ⟨j, rfl⟩)
    exact U.smul_mem c hMj

/-- Dual subspace U^perp <= F^k under the standard inner product (Notation 7). -/
def vecDual {F : Type} [Field F] {k : ℕ} (U : Submodule F (Fin k → F)) :
    Submodule F (Fin k → F) where
  carrier := { x | ∀ u ∈ U, dotProduct u x = 0 }
  zero_mem' := fun u _ => by simp
  add_mem' := fun {x y} hx hy u hu => by rw [dotProduct_add, hx u hu, hy u hu, add_zero]
  smul_mem' := fun c {x} hx u hu => by rw [dotProduct_smul, hx u hu, smul_zero]

/-- Optimal (Delsarte) anticode (Definition 48). -/
def IsOptimalAnticode {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) : Prop :=
  Module.finrank F C = max k m * maxrk C

/-- h-trace of a k x m matrix (Definition 56). -/
def hTrace {F : Type} [Field F] {k m : ℕ} (h : ℕ) (M : Matrix (Fin k) (Fin m) F) : F :=
  ∑ i : Fin k, if hi : i.val < h ∧ i.val < m then M i ⟨i.val, hi.2⟩ else 0

/-- Number n_q(k x m, r, h) of k x m matrices of rank r and zero h-trace (or all rank r if h = 0) (Notation 58). -/
noncomputable def nMat (F : Type) [Field F] (k m r h : ℕ) : ℕ :=
  Nat.card { M : Matrix (Fin k) (Fin m) F // Matrix.rank M = r ∧ (h = 0 ∨ hTrace h M = 0) }

/-- Integer binomial coefficient C(n, 2) = n * (n - 1) / 2. -/
def binom2 (n : ℤ) : ℤ :=
  n * (n - 1) / 2

/-- Lemma 5: Basic properties of Delsarte duality. -/
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k m : ℕ), 0 < k → 0 < m →
    ∀ (C D : Submodule F (Matrix (Fin k) (Fin m) F)),
      delsarteDual (delsarteDual C) = C ∧
      Module.finrank F (delsarteDual C) = k * m - Module.finrank F C ∧
      delsarteDual (C ⊓ D) = delsarteDual C ⊔ delsarteDual D ∧
      delsarteDual (C ⊔ D) = delsarteDual C ⊓ delsarteDual D

/-- Lemma 6: Trace product equals sum of column dot products. -/
def claim_2 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k m : ℕ), 0 < k → 0 < m →
    ∀ (M N : Matrix (Fin k) (Fin m) F),
      traceProd M N = ∑ j : Fin m, dotProduct (fun i => M i j) (fun i => N i j)

/-- Theorem 8: Delsarte Singleton-like bound and existence of MRD codes. -/
def claim_3 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k m : ℕ), 0 < k → 0 < m →
    (∀ (C : Submodule F (Matrix (Fin k) (Fin m) F)), C ≠ ⊥ →
      Module.finrank F C ≤ max k m * (min k m - minrk C + 1)) ∧
    (∀ d : ℕ, 1 ≤ d → d ≤ min k m →
      ∃ (C : Submodule F (Matrix (Fin k) (Fin m) F)),
        C ≠ ⊥ ∧ minrk C = d ∧ Module.finrank F C = max k m * (min k m - d + 1))

/-- Proposition 15: Delsarte code associated to a Gabidulin code. -/
def claim_4 : Prop :=
  ∀ (F E : Type) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (k m : ℕ), 0 < k → 0 < m → Module.finrank F E = m →
    ∀ (C : Submodule E (Fin k → E)) (G : Module.Basis (Fin m) F E),
      ∃ (D : Submodule F (Matrix (Fin k) (Fin m) F)),
        (D : Set (Matrix (Fin k) (Fin m) F)) = assocMatrix G '' (C : Set (Fin k → E)) ∧
        Module.finrank F D = m * Module.finrank E C ∧
        (∀ i : ℕ, rankDist D i = gabRankDist F C i) ∧
        gabMaxrk F C = maxrk D ∧
        (C ≠ ⊥ → gabMinrk F C = minrk D)

/-- Proposition 20: Existence and uniqueness of orthogonal basis. -/
def claim_5 : Prop :=
  ∀ (F E : Type) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (m : ℕ), 0 < m → Module.finrank F E = m →
    ∀ (G : Module.Basis (Fin m) F E),
      ∃! (G' : Module.Basis (Fin m) F E), AreOrthogonalBases G G'

/-- Theorem 21: Duality relation between Gabidulin and Delsarte codes via orthogonal bases. -/
def claim_6 : Prop :=
  ∀ (F E : Type) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (k m : ℕ), 0 < k → 0 < m → Module.finrank F E = m →
    ∀ (C : Submodule E (Fin k → E)) (G G' : Module.Basis (Fin m) F E),
      AreOrthogonalBases G G' →
      assocCode G' (gabDual C) = delsarteDual (assocCode G C) ∧
      (∀ i : ℕ, gabRankDist F C i = rankDist (assocCode G C) i) ∧
      (∀ i : ℕ, gabRankDist F (gabDual C) i = rankDist (delsarteDual (assocCode G C)) i)

/-- Lemma 26: Dimension of Mat_U(k x m, F_q). -/
def claim_7 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k m : ℕ), 0 < k → 0 < m →
    ∀ (U : Submodule F (Fin k → F)),
      Module.finrank F (matSubspace m U) = m * Module.finrank F U

/-- Lemma 27: Dual of Mat_U(k x m, F_q). -/
def claim_8 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k m : ℕ), 0 < k → 0 < m →
    ∀ (U : Submodule F (Fin k → F)),
      delsarteDual (matSubspace m U) = matSubspace m (vecDual U)

/-- Lemma 28: Cardinality duality identity for C cap Mat_U. -/
def claim_9 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k m : ℕ), 0 < k → 0 < m →
    ∀ (C : Submodule F (Matrix (Fin k) (Fin m) F)) (U : Submodule F (Fin k → F)),
      (Nat.card (C ⊓ matSubspace m U : Submodule F (Matrix (Fin k) (Fin m) F)) : ℚ) =
        ((Nat.card C : ℚ) / ((Fintype.card F : ℚ) ^ (m * (k - Module.finrank F U)))) *
          (Nat.card (delsarteDual C ⊓ matSubspace m (vecDual U) :
            Submodule F (Matrix (Fin k) (Fin m) F)) : ℚ)

/-- Lemma 29: Number of s-dimensional subspaces containing a t-dimensional subspace X. -/
def claim_10 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k : ℕ), 0 < k →
    ∀ (t s : ℕ), t ≤ k → s ≤ k →
      ∀ (X : Submodule F (Fin k → F)), Module.finrank F X = t →
        (Nat.card { U : Submodule F (Fin k → F) // X ≤ U ∧ Module.finrank F U = s } : ℚ) =
          qBinom (Fintype.card F) ((k : ℤ) - (t : ℤ)) ((s : ℤ) - (t : ℤ))

/-- Lemma 30: Double-counting identity for sum of |C cap Mat_U| over s-dimensional U. -/
def claim_11 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k m : ℕ), 0 < k → 0 < m →
    ∀ (C : Submodule F (Matrix (Fin k) (Fin m) F)) (s : ℕ), s ≤ k →
      (∑ U ∈ (Set.toFinite { U : Submodule F (Fin k → F) | Module.finrank F U = s }).toFinset,
        (Nat.card (C ⊓ matSubspace m U : Submodule F (Matrix (Fin k) (Fin m) F)) : ℚ)) =
      ∑ i ∈ Finset.range (k + 1),
        (rankDist C i : ℚ) * qBinom (Fintype.card F) ((k : ℤ) - (i : ℤ)) ((k : ℤ) - (s : ℤ))

/-- Theorem 31: MacWilliams moment identities for Delsarte rank-metric codes. -/
def claim_12 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k m : ℕ), 0 < k → 0 < m →
    ∀ (C : Submodule F (Matrix (Fin k) (Fin m) F)) (ν : ℕ), ν ≤ k →
      ∑ i ∈ Finset.range (k - ν + 1),
        (rankDist C i : ℚ) * qBinom (Fintype.card F) ((k : ℤ) - (i : ℤ)) (ν : ℤ) =
      ((Nat.card C : ℚ) / ((Fintype.card F : ℚ) ^ (m * ν))) *
        ∑ j ∈ Finset.range (ν + 1),
          (rankDist (delsarteDual C) j : ℚ) *
            qBinom (Fintype.card F) ((k : ℤ) - (j : ℤ)) ((ν : ℤ) - (j : ℤ))

/-- Corollary 33: Recursive formula for the dual rank distribution. -/
def claim_13 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k m : ℕ), 0 < k → 0 < m →
    ∀ (C : Submodule F (Matrix (Fin k) (Fin m) F)),
      let a : ℕ → ℚ := fun ν =>
        (((Fintype.card F : ℚ) ^ (m * ν)) / (Nat.card C : ℚ)) *
          ∑ i ∈ Finset.range (k - ν + 1),
            (rankDist C i : ℚ) * qBinom (Fintype.card F) ((k : ℤ) - (i : ℤ)) (ν : ℤ)
      rankDist (delsarteDual C) 0 = 1 ∧
      (∀ ν : ℕ, 1 ≤ ν → ν ≤ k →
        (rankDist (delsarteDual C) ν : ℚ) =
          a ν - ∑ j ∈ Finset.range ν,
            (rankDist (delsarteDual C) j : ℚ) *
              qBinom (Fintype.card F) ((k : ℤ) - (j : ℤ)) ((ν : ℤ) - (j : ℤ))) ∧
      (∀ ν : ℕ, k < ν → rankDist (delsarteDual C) ν = 0)

/-- Corollary 37: The rank distribution of C determines the rank distribution of C^perp. -/
def claim_14 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k m : ℕ), 0 < k → 0 < m →
    ∀ (C₁ C₂ : Submodule F (Matrix (Fin k) (Fin m) F)),
      (∀ i : ℕ, rankDist C₁ i = rankDist C₂ i) →
      (∀ j : ℕ, rankDist (delsarteDual C₁) j = rankDist (delsarteDual C₂) j)

/-- Corollary 41: The dual of an MRD code is MRD. -/
def claim_15 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k m : ℕ), 0 < k → 0 < m →
    ∀ (C : Submodule F (Matrix (Fin k) (Fin m) F)),
      IsMRD C → IsMRD (delsarteDual C)

/-- Proposition 43: Bound relating minrk(C) and minrk(C^perp) and MRD characterization. -/
def claim_16 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k m : ℕ), 0 < k → 0 < m →
    ∀ (C : Submodule F (Matrix (Fin k) (Fin m) F)), C ≠ ⊥ → C ≠ ⊤ →
      minrk (delsarteDual C) ≤ min k m - minrk C + 2 ∧
      (minrk (delsarteDual C) = min k m - minrk C + 2 ↔ IsMRD C)

/-- Corollary 44: The rank distribution of a non-zero MRD code depends only on k, m, minrk. -/
def claim_17 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k m : ℕ), 0 < k → 0 < m →
    ∀ (C₁ C₂ : Submodule F (Matrix (Fin k) (Fin m) F)),
      C₁ ≠ ⊥ → C₂ ≠ ⊥ → IsMRD C₁ → IsMRD C₂ → minrk C₁ = minrk C₂ →
      ∀ i : ℕ, rankDist C₁ i = rankDist C₂ i

/-- Proposition 47: Anticode upper bound and existence of optimal anticodes. -/
def claim_18 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k m : ℕ), 0 < k → 0 < m →
    (∀ (C : Submodule F (Matrix (Fin k) (Fin m) F)),
      Module.finrank F C ≤ max k m * maxrk C) ∧
    (∀ D : ℕ, D ≤ min k m →
      ∃ (C : Submodule F (Matrix (Fin k) (Fin m) F)),
        maxrk C = D ∧ Module.finrank F C = max k m * D)

/-- Proposition 49: Bound relating minrk(C) and maxrk(C^perp). -/
def claim_19 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k m : ℕ), 0 < k → 0 < m →
    ∀ (C : Submodule F (Matrix (Fin k) (Fin m) F)), C ≠ ⊥ →
      minrk C ≤ maxrk (delsarteDual C) + 1

/-- Lemma 52: Every rank between d and min(k, m) occurs in a non-zero MRD code. -/
def claim_20 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k m : ℕ), 0 < k → 0 < m →
    ∀ (C : Submodule F (Matrix (Fin k) (Fin m) F)), C ≠ ⊥ → IsMRD C →
      ∀ ℓ : ℕ, ℓ ≤ min k m - minrk C → 0 < rankDist C (minrk C + ℓ)

/-- Proposition 53: Characterization of optimal anticodes via intersection with MRD codes. -/
def claim_21 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k m : ℕ), 0 < k → 0 < m →
    ∀ (D : ℕ), D + 1 ≤ min k m →
      ∀ (C : Submodule F (Matrix (Fin k) (Fin m) F)),
        Module.finrank F C = max k m * D →
        (IsOptimalAnticode C ↔
          ∀ (D_code : Submodule F (Matrix (Fin k) (Fin m) F)),
            D_code ≠ ⊥ → IsMRD D_code → minrk D_code = D + 1 → C ⊓ D_code = ⊥)

/-- Theorem 54: The dual of an optimal anticode is an optimal anticode. -/
def claim_22 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k m : ℕ), 0 < k → 0 < m →
    ∀ (C : Submodule F (Matrix (Fin k) (Fin m) F)),
      IsOptimalAnticode C → IsOptimalAnticode (delsarteDual C)

/-- Proposition 55: Bound relating maxrk(C) and maxrk(C^perp) and optimal anticode characterization. -/
def claim_23 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k m : ℕ), 0 < k → 0 < m →
    ∀ (C : Submodule F (Matrix (Fin k) (Fin m) F)),
      min k m - maxrk (delsarteDual C) ≤ maxrk C ∧
      (maxrk C = min k m - maxrk (delsarteDual C) ↔ IsOptimalAnticode C)

/-- Lemma 59: Number of k x m matrices over F_q of rank r. -/
def claim_24 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k m r : ℕ), 1 ≤ k → k ≤ m → r ≤ k →
    (nMat F k m r 0 : ℚ) =
      qBinom (Fintype.card F) (m : ℤ) (r : ℤ) *
        ∏ i ∈ Finset.range r, ((Fintype.card F : ℚ) ^ k - (Fintype.card F : ℚ) ^ i)

/-- Theorem 62: Recursive formula for n_q(k x m, r, h). -/
def claim_25 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k m h : ℕ), 1 ≤ k → k ≤ m → 1 ≤ h → h ≤ k →
    nMat F k m 0 h = 1 ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ k - h →
      (nMat F k m r h : ℚ) =
        ((Fintype.card F : ℚ) ^ (m * r - 1)) *
          (qBinom (Fintype.card F) (k : ℤ) (r : ℤ) +
            ((Fintype.card F : ℚ) - 1) * qBinom (Fintype.card F) ((k : ℤ) - (h : ℤ)) (r : ℤ)) -
        ∑ j ∈ Finset.range r,
          (nMat F k m j h : ℚ) *
            qBinom (Fintype.card F) ((k : ℤ) - (j : ℤ)) ((r : ℤ) - (j : ℤ))) ∧
    (∀ r : ℕ, k - h + 1 ≤ r → r ≤ k →
      (nMat F k m r h : ℚ) =
        ((Fintype.card F : ℚ) ^ (m * r - 1)) *
          qBinom (Fintype.card F) (k : ℤ) (r : ℤ) -
        ∑ j ∈ Finset.range r,
          (nMat F k m j h : ℚ) *
            qBinom (Fintype.card F) ((k : ℤ) - (j : ℤ)) ((r : ℤ) - (j : ℤ)))

/-- Example 63 (Table 1): Printed values of n_4(3 x 4, r, h). -/
def claim_26 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 4 →
    nMat F 3 4 0 1 = 1 ∧ nMat F 3 4 1 1 = 2283 ∧ nMat F 3 4 2 1 = 381780 ∧ nMat F 3 4 3 1 = 3810240 ∧
    nMat F 3 4 0 2 = 1 ∧ nMat F 3 4 1 2 = 1515 ∧ nMat F 3 4 2 2 = 336468 ∧ nMat F 3 4 3 2 = 3856320 ∧
    nMat F 3 4 0 3 = 1 ∧ nMat F 3 4 1 3 = 132 ∧ nMat F 3 4 2 3 = 337428 ∧ nMat F 3 4 3 3 = 3855552

/-- Theorem 64 (Appendix A): Explicit MacWilliams identity (Delsarte Theorem 3.3). -/
def claim_27 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k m : ℕ), 0 < k → 0 < m →
    ∀ (C : Submodule F (Matrix (Fin k) (Fin m) F)) (j : ℕ), j ≤ k →
      (rankDist (delsarteDual C) j : ℚ) =
        (1 / (Nat.card C : ℚ)) *
          ∑ i ∈ Finset.range (k + 1),
            (rankDist C i : ℚ) *
              ∑ s ∈ Finset.range (k + 1),
                ((-1 : ℚ) ^ ((j : ℤ) - (s : ℤ))) *
                  ((Fintype.card F : ℚ) ^ ((m : ℤ) * (s : ℤ) + binom2 ((j : ℤ) - (s : ℤ)))) *
                  qBinom (Fintype.card F) ((k : ℤ) - (s : ℤ)) ((k : ℤ) - (j : ℤ)) *
                  qBinom (Fintype.card F) ((k : ℤ) - (i : ℤ)) (s : ℤ)

/-- Theorem 65 (Appendix A): Explicit formula for n_q(k x m, r, h). -/
def claim_28 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k m h r : ℕ), 1 ≤ k → k ≤ m → 1 ≤ h → h ≤ k → r ≤ k →
    (nMat F k m r h : ℚ) =
      (1 / (Fintype.card F : ℚ)) *
        ∑ s ∈ Finset.range (k + 1),
          ((-1 : ℚ) ^ ((r : ℤ) - (s : ℤ))) *
            ((Fintype.card F : ℚ) ^ ((m : ℤ) * (s : ℤ) + binom2 ((r : ℤ) - (s : ℤ)))) *
            qBinom (Fintype.card F) ((k : ℤ) - (s : ℤ)) ((k : ℤ) - (r : ℤ)) *
            (qBinom (Fintype.card F) (k : ℤ) (s : ℤ) +
              ((Fintype.card F : ℚ) - 1) * qBinom (Fintype.card F) ((k : ℤ) - (h : ℤ)) (s : ℤ))


/-! Layer 1: Bilinear forms and duality (Lemma 5, Lemma 6). -/

private theorem traceProd_eq_sum {F : Type} [Field F] {k m : ℕ}
    (M N : Matrix (Fin k) (Fin m) F) :
    traceProd M N = ∑ i : Fin k, ∑ j : Fin m, M i j * N i j := by
  simp [traceProd, Matrix.trace, Matrix.diag, Matrix.mul_apply]

private theorem traceProd_comm {F : Type} [Field F] {k m : ℕ}
    (M N : Matrix (Fin k) (Fin m) F) :
    traceProd M N = traceProd N M := by
  simp only [traceProd_eq_sum, mul_comm]

private def traceBilin (F : Type) [Field F] (k m : ℕ) :
    LinearMap.BilinForm F (Matrix (Fin k) (Fin m) F) :=
  LinearMap.mk₂ F traceProd
    (fun M₁ M₂ N => by simp [traceProd, Matrix.add_mul, Matrix.trace_add])
    (fun c M N => by simp [traceProd, Matrix.smul_mul, Matrix.trace_smul])
    (fun M N₁ N₂ => by simp [traceProd, Matrix.transpose_add, Matrix.mul_add, Matrix.trace_add])
    (fun c M N => by simp [traceProd, Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul])

private theorem traceBilin_isRefl {F : Type} [Field F] {k m : ℕ} :
    (traceBilin F k m).IsRefl := by
  intro M N h
  change traceProd N M = 0
  rw [traceProd_comm]
  exact h

private theorem traceBilin_nondegenerate {F : Type} [Field F] {k m : ℕ} :
    (traceBilin F k m).Nondegenerate := by
  have hleft : (traceBilin F k m).SeparatingLeft := by
    intro M hM
    ext i j
    have h := hM (Matrix.single i j 1)
    change traceProd M (Matrix.single i j 1) = 0 at h
    rw [traceProd_eq_sum] at h
    have hsum : (∑ i' : Fin k, ∑ j' : Fin m, M i' j' * (Matrix.single i j (1 : F)) i' j') = M i j := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [Matrix.single]
        · intro j' _ hj'
          simp [Matrix.single, Ne.symm hj']
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j' _ => ?_
        simp [Matrix.single, Ne.symm hi']
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rwa [hsum] at h
  exact ⟨hleft, fun N hN => hleft N fun M => by
    change traceProd N M = 0
    rw [traceProd_comm]
    exact hN M⟩

private theorem delsarteDual_eq_orthogonal {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    delsarteDual C = (traceBilin F k m).orthogonal C := by
  ext N
  rfl

private def dotBilin (F : Type) [Field F] (k : ℕ) :
    LinearMap.BilinForm F (Fin k → F) :=
  LinearMap.mk₂ F dotProduct
    (fun u₁ u₂ v => add_dotProduct u₁ u₂ v)
    (fun c u v => smul_dotProduct c u v)
    (fun u v₁ v₂ => dotProduct_add u v₁ v₂)
    (fun c u v => dotProduct_smul c u v)

private theorem dotBilin_isRefl {F : Type} [Field F] {k : ℕ} :
    (dotBilin F k).IsRefl := by
  intro u v h
  change dotProduct v u = 0
  rw [dotProduct_comm]
  exact h

private theorem dotBilin_nondegenerate {F : Type} [Field F] {k : ℕ} :
    (dotBilin F k).Nondegenerate := by
  have hleft : (dotBilin F k).SeparatingLeft := by
    intro u hu
    funext i
    have h := hu (Pi.single i 1)
    change dotProduct u (Pi.single i 1) = 0 at h
    simpa [dotProduct_single] using h
  exact ⟨hleft, fun v hv => hleft v fun u => by
    change dotProduct v u = 0
    rw [dotProduct_comm]
    exact hv u⟩

private theorem vecDual_eq_orthogonal {F : Type} [Field F] {k : ℕ}
    (U : Submodule F (Fin k → F)) :
    vecDual U = (dotBilin F k).orthogonal U := by
  ext x
  rfl

private theorem gabDual_eq_orthogonal {E : Type} [Field E] {k : ℕ}
    (C : Submodule E (Fin k → E)) :
    gabDual C = (dotBilin E k).orthogonal C := by
  ext β
  rfl

private theorem orthogonal_sup_eq_inf {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (W₁ W₂ : Submodule K V) :
    B.orthogonal (W₁ ⊔ W₂) = B.orthogonal W₁ ⊓ B.orthogonal W₂ := by
  ext x
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_inf]
  constructor
  · intro hx
    exact ⟨fun w hw => hx w (Submodule.mem_sup_left hw),
           fun w hw => hx w (Submodule.mem_sup_right hw)⟩
  · rintro ⟨h₁, h₂⟩ w hw
    rcases Submodule.mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    change B (w₁ + w₂) x = 0
    rw [map_add, LinearMap.add_apply, h₁ w₁ hw₁, h₂ w₂ hw₂, add_zero]

private theorem orthogonal_inf_eq_sup {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : LinearMap.BilinForm K V}
    (hnd : B.Nondegenerate) (hrefl : B.IsRefl) (W₁ W₂ : Submodule K V) :
    B.orthogonal (W₁ ⊓ W₂) = B.orthogonal W₁ ⊔ B.orthogonal W₂ := by
  have h1 := orthogonal_sup_eq_inf B (B.orthogonal W₁) (B.orthogonal W₂)
  rw [B.orthogonal_orthogonal hnd hrefl W₁, B.orthogonal_orthogonal hnd hrefl W₂] at h1
  rw [← h1, B.orthogonal_orthogonal hnd hrefl]

private theorem finrank_matrix_fin (F : Type) [Field F] (k m : ℕ) :
    Module.finrank F (Matrix (Fin k) (Fin m) F) = k * m := by
  rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]

private theorem delsarteDual_delsarteDual {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    delsarteDual (delsarteDual C) = C := by
  rw [delsarteDual_eq_orthogonal, delsarteDual_eq_orthogonal]
  exact (traceBilin F k m).orthogonal_orthogonal traceBilin_nondegenerate traceBilin_isRefl C

private theorem finrank_delsarteDual {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    Module.finrank F (delsarteDual C) = k * m - Module.finrank F C := by
  rw [delsarteDual_eq_orthogonal,
    (traceBilin F k m).finrank_orthogonal traceBilin_nondegenerate C, finrank_matrix_fin]

private theorem vecDual_vecDual {F : Type} [Field F] {k : ℕ}
    (U : Submodule F (Fin k → F)) :
    vecDual (vecDual U) = U := by
  rw [vecDual_eq_orthogonal, vecDual_eq_orthogonal]
  exact (dotBilin F k).orthogonal_orthogonal dotBilin_nondegenerate dotBilin_isRefl U

private theorem finrank_vecDual {F : Type} [Field F] {k : ℕ}
    (U : Submodule F (Fin k → F)) :
    Module.finrank F (vecDual U) = k - Module.finrank F U := by
  rw [vecDual_eq_orthogonal,
    (dotBilin F k).finrank_orthogonal dotBilin_nondegenerate U, Module.finrank_fin_fun]

private theorem finrank_gabDual {E : Type} [Field E] {k : ℕ}
    (C : Submodule E (Fin k → E)) :
    Module.finrank E (gabDual C) = k - Module.finrank E C := by
  rw [gabDual_eq_orthogonal,
    (dotBilin E k).finrank_orthogonal dotBilin_nondegenerate C, Module.finrank_fin_fun]

theorem prove_claim_1 : claim_1 := by
  intro F _ _ k m _ _ C D
  refine ⟨delsarteDual_delsarteDual C, finrank_delsarteDual C, ?_, ?_⟩
  · simp only [delsarteDual_eq_orthogonal]
    exact orthogonal_inf_eq_sup traceBilin_nondegenerate traceBilin_isRefl C D
  · simp only [delsarteDual_eq_orthogonal]
    exact orthogonal_sup_eq_inf (traceBilin F k m) C D

theorem prove_claim_2 : claim_2 := by
  intro F _ _ k m _ _ M N
  rw [traceProd_eq_sum, Finset.sum_comm]
  rfl

/-! Layer 2: Gabidulin codes and orthogonal bases (Proposition 15, Proposition 20, Theorem 21). -/

private noncomputable def assocMatrixEquiv {F E : Type} [Field F] [Field E] [Algebra F E]
    {k m : ℕ} (G : Module.Basis (Fin m) F E) :
    (Fin k → E) ≃ₗ[F] Matrix (Fin k) (Fin m) F :=
  LinearEquiv.ofLinear (assocMatrixLin G)
    { toFun := fun M i => ∑ j : Fin m, M i j • G j
      map_add' := fun M N => by
        funext i; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        funext i; simp [smul_smul, Finset.smul_sum] }
    (by
      ext M i j
      simp [assocMatrixLin, assocMatrix, map_sum, map_smul, G.repr_self,
        Finsupp.single_apply])
    (by
      apply LinearMap.ext; intro α; funext i
      simp only [LinearMap.comp_apply, LinearMap.id_apply, assocMatrixLin, assocMatrix,
        LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
      exact G.sum_repr (α i))

private theorem rank_assocMatrix {F E : Type} [Field F] [Field E] [Algebra F E]
    {k m : ℕ} (G : Module.Basis (Fin m) F E) (α : Fin k → E) :
    Matrix.rank (assocMatrix G α) = gabRank F α := by
  rw [Matrix.rank_eq_finrank_span_row, gabRank]
  let e : E ≃ₗ[F] (Fin m → F) := G.equivFun
  have hmap : Submodule.map e.toLinearMap (Submodule.span F (Set.range α)) =
      Submodule.span F (Set.range (assocMatrix G α).row) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [← hmap, LinearEquiv.finrank_map_eq]

private theorem assocMatrix_eq_zero_iff {F E : Type} [Field F] [Field E] [Algebra F E]
    {k m : ℕ} (G : Module.Basis (Fin m) F E) (α : Fin k → E) :
    assocMatrix G α = 0 ↔ α = 0 := by
  change (assocMatrixEquiv G) α = 0 ↔ α = 0
  exact map_eq_zero_iff (assocMatrixEquiv G) (assocMatrixEquiv G).injective

private theorem gabRank_eq_zero_iff {F E : Type} [Field F] [Field E] [Algebra F E]
    {k : ℕ} [Module.Finite F E] (α : Fin k → E) :
    gabRank F α = 0 ↔ α = 0 := by
  rw [gabRank, Submodule.finrank_eq_zero, Submodule.span_eq_bot]
  constructor
  · intro h; funext i; exact h (α i) ⟨i, rfl⟩
  · rintro rfl _ ⟨i, rfl⟩; rfl

private theorem matrix_rank_eq_zero_iff {F : Type} [Field F] {k m : ℕ}
    (M : Matrix (Fin k) (Fin m) F) :
    Matrix.rank M = 0 ↔ M = 0 := by
  rw [Matrix.rank_eq_finrank_span_row, Submodule.finrank_eq_zero, Submodule.span_eq_bot]
  constructor
  · intro h; ext i j
    have hi : M i = 0 := h (M i) ⟨i, rfl⟩
    exact congrFun hi j
  · rintro rfl _ ⟨i, rfl⟩; rfl

private theorem assocCode_props {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {k m : ℕ} (hm : Module.finrank F E = m)
    (C : Submodule E (Fin k → E)) (G : Module.Basis (Fin m) F E) :
    (assocCode G C : Set (Matrix (Fin k) (Fin m) F)) = assocMatrix G '' (C : Set (Fin k → E)) ∧
    Module.finrank F (assocCode G C) = m * Module.finrank E C ∧
    (∀ i : ℕ, rankDist (assocCode G C) i = gabRankDist F C i) ∧
    gabMaxrk F C = maxrk (assocCode G C) ∧
    (C ≠ ⊥ → gabMinrk F C = minrk (assocCode G C)) := by
  have hcarrier : (assocCode G C : Set (Matrix (Fin k) (Fin m) F)) =
      assocMatrix G '' (C : Set (Fin k → E)) := by
    ext M; rfl
  have hfinrank : Module.finrank F (assocCode G C) = m * Module.finrank E C := by
    have h1 : assocCode G C = Submodule.map (assocMatrixEquiv G).toLinearMap (C.restrictScalars F) := rfl
    rw [h1, LinearEquiv.finrank_map_eq]
    have h2 := Module.finrank_mul_finrank F E C
    rw [hm] at h2
    exact h2.symm
  have hrankDist : ∀ i : ℕ, rankDist (assocCode G C) i = gabRankDist F C i := fun i => by
    unfold rankDist gabRankDist
    symm
    refine Nat.card_congr
      { toFun := fun ⟨⟨α, hα⟩, hr⟩ =>
          ⟨⟨assocMatrix G α, ⟨α, hα, rfl⟩⟩, by rw [rank_assocMatrix]; exact hr⟩
        invFun := fun ⟨⟨M, hM⟩, hr⟩ =>
          ⟨⟨(assocMatrixEquiv G).symm M, by
            rcases hM with ⟨α, hα, rfl⟩
            change (assocMatrixEquiv G).symm ((assocMatrixEquiv G) α) ∈ C
            simpa using hα⟩, by
            rcases hM with ⟨α, hα, rfl⟩
            change gabRank F ((assocMatrixEquiv G).symm ((assocMatrixEquiv G) α)) = i
            rw [LinearEquiv.symm_apply_apply, ← rank_assocMatrix G α]
            exact hr⟩
        left_inv := fun ⟨⟨α, _⟩, _⟩ => by
          apply Subtype.ext; apply Subtype.ext
          exact (assocMatrixEquiv G).symm_apply_apply α
        right_inv := fun ⟨⟨M, _⟩, _⟩ => by
          apply Subtype.ext; apply Subtype.ext
          exact (assocMatrixEquiv G).apply_symm_apply M }
  have hset_all : { r : ℕ | ∃ α ∈ C, gabRank F α = r } =
      { r : ℕ | ∃ M ∈ assocCode G C, Matrix.rank M = r } := by
    ext r
    constructor
    · rintro ⟨α, hα, rfl⟩
      exact ⟨assocMatrix G α, ⟨α, hα, rfl⟩, rank_assocMatrix G α⟩
    · rintro ⟨M, ⟨α, hα, rfl⟩, rfl⟩
      exact ⟨α, hα, (rank_assocMatrix G α).symm⟩
  have hmax : gabMaxrk F C = maxrk (assocCode G C) := by
    unfold gabMaxrk maxrk
    rw [hset_all]
  have hmin : C ≠ ⊥ → gabMinrk F C = minrk (assocCode G C) := fun _ => by
    unfold gabMinrk minrk
    congr 1
    ext r
    constructor
    · rintro ⟨α, hα, rfl, hne⟩
      refine ⟨assocMatrix G α, ⟨α, hα, rfl⟩, rank_assocMatrix G α, ?_⟩
      exact Nat.pos_of_ne_zero (mt (gabRank_eq_zero_iff α).mp hne)
    · rintro ⟨M, ⟨α, hα, rfl⟩, rfl, hpos⟩
      refine ⟨α, hα, (rank_assocMatrix G α).symm, ?_⟩
      change 0 < Matrix.rank (assocMatrix G α) at hpos
      rw [rank_assocMatrix] at hpos
      exact mt (gabRank_eq_zero_iff α).mpr (Nat.ne_of_gt hpos)
  exact ⟨hcarrier, hfinrank, hrankDist, hmax, hmin⟩

theorem prove_claim_4 : claim_4 := by
  intro F E _ _ _ _ _ k m _ _ hm C G
  exact ⟨assocCode G C, assocCode_props hm C G⟩

private theorem add_pow_card_pow {F E : Type} [Field F] [Fintype F] [Field E] [Algebra F E]
    (x y : E) (r : ℕ) :
    (x + y) ^ (Fintype.card F ^ r) = x ^ (Fintype.card F ^ r) + y ^ (Fintype.card F ^ r) := by
  obtain ⟨p, hp⟩ := CharP.exists F
  haveI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  haveI : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  obtain ⟨n, _, hcard⟩ := FiniteField.card F p
  rw [hcard, ← pow_mul]
  exact add_pow_char_pow (R := E) (p := p) x y (n * r)

private theorem smul_pow_card_pow {F E : Type} [Field F] [Fintype F] [Field E] [Algebra F E]
    (c : F) (x : E) (r : ℕ) :
    (c • x) ^ (Fintype.card F ^ r) = c • (x ^ (Fintype.card F ^ r)) := by
  have hc : c ^ (Fintype.card F ^ r) = c := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ, pow_mul, ih, FiniteField.pow_card]
  rw [Algebra.smul_def, mul_pow, ← map_pow, hc, ← Algebra.smul_def]

private theorem fieldTrace_add {F E : Type} [Field F] [Fintype F] [Field E] [Algebra F E]
    (m : ℕ) (x y : E) :
    fieldTrace F m (x + y) = fieldTrace F m x + fieldTrace F m y := by
  unfold fieldTrace
  simp_rw [add_pow_card_pow, Finset.sum_add_distrib]

private theorem fieldTrace_smul {F E : Type} [Field F] [Fintype F] [Field E] [Algebra F E]
    (m : ℕ) (c : F) (x : E) :
    fieldTrace F m (c • x) = c • fieldTrace F m x := by
  unfold fieldTrace
  simp_rw [smul_pow_card_pow, Finset.smul_sum]

private theorem fieldTrace_pow_card {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {m : ℕ} (hm0 : 0 < m) (hm : Module.finrank F E = m) (x : E) :
    (fieldTrace F m x) ^ Fintype.card F = fieldTrace F m x := by
  unfold fieldTrace
  have hsum_pow : ∀ (s : Finset (Fin m)) (f : Fin m → E),
      (∑ i ∈ s, f i) ^ Fintype.card F = ∑ i ∈ s, (f i) ^ Fintype.card F := by
    intro s f
    induction s using Finset.cons_induction with
    | empty =>
      simp [zero_pow (Fintype.card_ne_zero (α := F))]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      have hadd := add_pow_card_pow (F := F) (f a) (∑ i ∈ s, f i) 1
      rw [pow_one] at hadd
      rw [hadd, ih]
  rw [hsum_pow]
  have hcardE : Fintype.card E = Fintype.card F ^ m := by
    rw [Module.card_eq_pow_finrank (K := F) (V := E), hm]
  have hxpow : x ^ (Fintype.card F ^ m) = x := by
    rw [← hcardE]
    exact FiniteField.pow_card x
  let e : Fin m ≃ Fin m :=
    { toFun := fun r => ⟨(r.val + 1) % m, Nat.mod_lt _ hm0⟩
      invFun := fun r => ⟨(r.val + m - 1) % m, Nat.mod_lt _ hm0⟩
      left_inv := fun r => by
        apply Fin.ext
        dsimp only
        have hr : r.val < m := r.isLt
        by_cases h1 : r.val + 1 < m
        · rw [Nat.mod_eq_of_lt h1]
          have : r.val + 1 + m - 1 = r.val + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        · have h2 : r.val + 1 = m := by omega
          rw [h2, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
      right_inv := fun r => by
        apply Fin.ext
        dsimp only
        have hr : r.val < m := r.isLt
        by_cases h0 : r.val = 0
        · have hmod : (r.val + m - 1) % m = m - 1 := by
            rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hmod, show m - 1 + 1 = m by omega, Nat.mod_self, h0]
        · have hmod : (r.val + m - 1) % m = r.val - 1 := by
            have : r.val + m - 1 = (r.val - 1) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod, show r.val - 1 + 1 = r.val by omega, Nat.mod_eq_of_lt hr] }
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← pow_mul, ← pow_succ]
  by_cases h0 : r.val = 0
  · have he : (e.symm r).val = m - 1 := by
      simp [e, h0, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
    rw [he, h0, Nat.sub_add_cancel hm0, pow_zero, pow_one, hxpow]
  · have he : (e.symm r).val = r.val - 1 := by
      have hr : r.val < m := r.isLt
      have : r.val + m - 1 = (r.val - 1) + m := by omega
      simp only [e, Equiv.coe_fn_symm_mk]
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [he, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]

private theorem mem_range_algebraMap_of_pow_card {F E : Type} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {y : E} (hy : y ^ Fintype.card F = y) :
    ∃ c : F, algebraMap F E c = y := by
  classical
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let P : Polynomial E := Polynomial.X ^ q - Polynomial.X
  have hdeg : P.natDegree = q := by
    have hlt : (Polynomial.X : Polynomial E).natDegree < (Polynomial.X ^ q : Polynomial E).natDegree := by
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]; omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  let img : Finset E := Finset.univ.image (algebraMap F E)
  have hsub : img ⊆ P.roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨c, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow]
    have hc : c ^ q = c := FiniteField.pow_card c
    rw [hc, sub_self]
  have hcard_img : img.card = q := by
    rw [Finset.card_image_of_injective _ (algebraMap F E).injective, Finset.card_univ]
  have hcard_roots : P.roots.toFinset.card ≤ q := by
    calc
      P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = q := hdeg
  have heq : img = P.roots.toFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hy_mem : y ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    change y ^ Fintype.card F - y = 0
    rw [hy, sub_self]
  rw [← heq] at hy_mem
  rcases Finset.mem_image.mp hy_mem with ⟨c, _, hc⟩
  exact ⟨c, hc⟩

private theorem fieldTrace_ne_zero {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {m : ℕ} (hm0 : 0 < m) (hm : Module.finrank F E = m) :
    ∃ x : E, fieldTrace F m x ≠ 0 := by
  classical
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let P : Polynomial E := ∑ r : Fin m, Polynomial.X ^ (q ^ r.val)
  have hcoeff : P.coeff (q ^ (m - 1)) = 1 := by
    change (Polynomial.lcoeff E (q ^ (m - 1))) P = 1
    simp only [P, map_sum, Polynomial.lcoeff_apply]
    let last : Fin m := ⟨m - 1, by omega⟩
    rw [Finset.sum_eq_single last]
    · change (Polynomial.X ^ (q ^ (m - 1)) : Polynomial E).coeff (q ^ (m - 1)) = 1
      exact Polynomial.coeff_X_pow_self _
    · intro r _ hr
      have hne : r.val ≠ m - 1 := fun h => hr (Fin.ext h)
      have hpow_ne : q ^ (m - 1) ≠ q ^ r.val := fun h =>
        hne.symm ((Nat.pow_right_injective (by omega : 2 ≤ q)) h)
      simp [Polynomial.coeff_X_pow, hpow_ne]
    · intro h; exact absurd (Finset.mem_univ last) h
  have hP0 : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.coeff_zero] at hcoeff; exact zero_ne_one hcoeff
  have hdeg : P.natDegree ≤ q ^ (m - 1) := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ => ?_
    rw [Polynomial.natDegree_X_pow]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hcardE : Fintype.card E = q ^ m := by
    rw [Module.card_eq_pow_finrank (K := F) (V := E), hm]
  have hlt : P.roots.toFinset.card < Fintype.card E := by
    calc
      P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ q ^ (m - 1) := hdeg
      _ < q ^ m := Nat.pow_lt_pow_right (by omega : 1 < q) (Nat.sub_lt hm0 Nat.zero_lt_one)
      _ = Fintype.card E := hcardE.symm
  have hne_univ : P.roots.toFinset ≠ Finset.univ := by
    intro h; rw [h, Finset.card_univ] at hlt; exact lt_irrefl _ hlt
  obtain ⟨x, hx⟩ : ∃ x : E, x ∉ P.roots.toFinset := by
    by_contra hall
    exact hne_univ (Finset.eq_univ_iff_forall.mpr fun z => by_contra fun hz => hall ⟨z, hz⟩)
  refine ⟨x, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def] at hx
  have heval : Polynomial.eval x P = fieldTrace F m x := by
    change (Polynomial.evalRingHom x) (∑ r : Fin m, Polynomial.X ^ (q ^ r.val)) = _
    rw [map_sum]
    simp [fieldTrace, q]
  rwa [heval] at hx

private noncomputable def fieldTraceF {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {m : ℕ} (hm0 : 0 < m) (hm : Module.finrank F E = m) (x : E) : F :=
  Classical.choose (mem_range_algebraMap_of_pow_card (fieldTrace_pow_card hm0 hm x))

private theorem algebraMap_fieldTraceF {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {m : ℕ} (hm0 : 0 < m) (hm : Module.finrank F E = m) (x : E) :
    algebraMap F E (fieldTraceF hm0 hm x) = fieldTrace F m x :=
  Classical.choose_spec (mem_range_algebraMap_of_pow_card (fieldTrace_pow_card hm0 hm x))

private theorem fieldTraceF_add {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {m : ℕ} (hm0 : 0 < m) (hm : Module.finrank F E = m) (x y : E) :
    fieldTraceF hm0 hm (x + y) = fieldTraceF hm0 hm x + fieldTraceF hm0 hm y := by
  apply (algebraMap F E).injective
  rw [map_add, algebraMap_fieldTraceF, algebraMap_fieldTraceF, algebraMap_fieldTraceF, fieldTrace_add]

private theorem fieldTraceF_smul {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {m : ℕ} (hm0 : 0 < m) (hm : Module.finrank F E = m) (c : F) (x : E) :
    fieldTraceF hm0 hm (c • x) = c * fieldTraceF hm0 hm x := by
  apply (algebraMap F E).injective
  rw [map_mul, algebraMap_fieldTraceF, algebraMap_fieldTraceF, fieldTrace_smul, Algebra.smul_def]

theorem prove_claim_5 : claim_5 := by
  intro F E _ _ _ _ _ m hm0 hm G
  let φ : E →ₗ[F] (Fin m → F) :=
    { toFun := fun x j => fieldTraceF hm0 hm (x * G j)
      map_add' := fun x y => by funext j; simp [add_mul, fieldTraceF_add]
      map_smul' := fun c x => by funext j; simp [smul_mul_assoc, fieldTraceF_smul] }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    obtain ⟨z, hz⟩ := fieldTrace_ne_zero (F := F) (E := E) hm0 hm
    have hall : ∀ y : E, fieldTrace F m (x * y) = 0 := by
      intro y
      rw [← G.sum_repr y, Finset.mul_sum]
      have hlin : fieldTrace F m (∑ j : Fin m, x * (G.repr y j • G j)) =
          ∑ j : Fin m, G.repr y j • fieldTrace F m (x * G j) := by
        induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
        | empty => simp [fieldTrace, zero_pow (pow_ne_zero _ (Fintype.card_ne_zero (α := F)))]
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, fieldTrace_add, mul_smul_comm, fieldTrace_smul, ih]
      rw [hlin]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hxj : fieldTraceF hm0 hm (x * G j) = 0 := congrFun hx j
      rw [← algebraMap_fieldTraceF hm0 hm, hxj, map_zero, smul_zero]
    have hcontra := hall (x⁻¹ * z)
    rw [← mul_assoc, mul_inv_cancel₀ hx0, one_mul] at hcontra
    exact hz hcontra
  have hφ_bij : Function.Bijective φ := by
    refine ⟨hφ_inj, ?_⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hm, Module.finrank_fin_fun])).mp hφ_inj
  let e : E ≃ₗ[F] (Fin m → F) := LinearEquiv.ofBijective φ hφ_bij
  let G' : Module.Basis (Fin m) F E := (Pi.basisFun F (Fin m)).map e.symm
  have hG'_orth : AreOrthogonalBases G G' := by
    intro i j
    rw [← algebraMap_fieldTraceF hm0 hm]
    have h1 : φ (G' i) j = (if i = j then (1 : F) else 0) := by
      have hev : φ (G' i) = Pi.single i (1 : F) := by
        have hgi : G' i = e.symm (Pi.single i (1 : F)) := by
          simp [G', Pi.basisFun_apply]
        rw [hgi]
        exact e.apply_symm_apply _
      rw [hev, Pi.single_apply]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    change algebraMap F E (φ (G' i) j) = _
    rw [h1]
    split_ifs <;> simp
  refine ⟨G', hG'_orth, ?_⟩
  intro H hH
  ext i
  apply hφ_inj
  funext j
  apply (algebraMap F E).injective
  simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, algebraMap_fieldTraceF]
  rw [hH i j, hG'_orth i j]

theorem prove_claim_6 : claim_6 := by
  intro F E _ _ _ _ _ k m _ hm0 hm C G G' horth
  have hC := assocCode_props hm C G
  have hCdual := assocCode_props hm (gabDual C) G'
  have hsub : assocCode G' (gabDual C) ≤ delsarteDual (assocCode G C) := by
    rintro M ⟨α, hα, rfl⟩ N ⟨β, hβ, rfl⟩
    change traceProd (assocMatrix G β) (assocMatrix G' α) = 0
    rw [traceProd_comm, traceProd_eq_sum]
    apply (algebraMap F E).injective
    rw [map_zero, map_sum]
    have hdot : dotProduct α β = 0 := by rw [dotProduct_comm]; exact hα β hβ
    have htr0 : fieldTrace F m (dotProduct α β) = 0 := by
      rw [hdot]; simp [fieldTrace, zero_pow (pow_ne_zero _ (Fintype.card_ne_zero (α := F)))]
    have hexpand : dotProduct α β =
        ∑ i : Fin k, ∑ j : Fin m, ∑ t : Fin m,
          (G'.repr (α i) j * G.repr (β i) t) • (G' j * G t) := by
      unfold dotProduct
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [← G'.sum_repr (α i), ← G.sum_repr (β i)]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [Algebra.smul_def]; ring
    have htr_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → E),
        fieldTrace F m (∑ x ∈ s, f x) = ∑ x ∈ s, fieldTrace F m (f x) := by
      intro ι s f
      induction s using Finset.cons_induction with
      | empty => simp [fieldTrace, zero_pow (pow_ne_zero _ (Fintype.card_ne_zero (α := F)))]
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, fieldTrace_add, ih]
    rw [hexpand, htr_sum Finset.univ] at htr0
    have htr_rw : ∑ i : Fin k, fieldTrace F m (∑ j : Fin m, ∑ t : Fin m,
        (G'.repr (α i) j * G.repr (β i) t) • (G' j * G t)) =
        ∑ i : Fin k, ∑ j : Fin m, ∑ t : Fin m,
          (G'.repr (α i) j * G.repr (β i) t) • (if j = t then (1 : E) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [htr_sum Finset.univ]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [htr_sum Finset.univ]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [fieldTrace_smul, horth j t]
    rw [htr_rw] at htr0
    have hsimp : ∑ i : Fin k, ∑ j : Fin m, ∑ t : Fin m,
        (G'.repr (α i) j * G.repr (β i) t) • (if j = t then (1 : E) else 0) =
        ∑ i : Fin k, algebraMap F E (∑ j : Fin m, assocMatrix G' α i j * assocMatrix G β i j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · rw [if_pos rfl, Algebra.smul_def, mul_one]; rfl
      · intro t _ ht
        have hjt : j ≠ t := Ne.symm ht
        rw [if_neg hjt, smul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [← hsimp]
    exact htr0
  have heq : assocCode G' (gabDual C) = delsarteDual (assocCode G C) := by
    apply Submodule.eq_of_le_of_finrank_eq hsub
    rw [hCdual.2.1, finrank_delsarteDual, hC.2.1, finrank_gabDual]
    have hle : Module.finrank E C ≤ k := by
      calc
        Module.finrank E C ≤ Module.finrank E (Fin k → E) := Submodule.finrank_le C
        _ = k := Module.finrank_fin_fun E
    zify [hle, show m * Module.finrank E C ≤ k * m by nlinarith]
    ring
  refine ⟨heq, fun i => (hC.2.2.1 i).symm, fun i => ?_⟩
  rw [← heq]
  exact (hCdual.2.2.1 i).symm

/-! Layer 3: Mat_U, q-binomial counting, and MacWilliams identities (Lemmas 26-30, Thm 31, Cor 33, Cor 37). -/

private noncomputable def matSubspaceEquiv {F : Type} [Field F] {k : ℕ} (m : ℕ)
    (U : Submodule F (Fin k → F)) :
    matSubspace m U ≃ₗ[F] (Fin m → U) where
  toFun := fun M j => ⟨fun i => M.1 i j, M.2 (Submodule.subset_span ⟨j, rfl⟩)⟩
  map_add' := fun M N => by funext j; apply Subtype.ext; funext i; rfl
  map_smul' := fun c M => by funext j; apply Subtype.ext; funext i; rfl
  invFun := fun f =>
    ⟨Matrix.of fun i j => (f j).1 i, by
      change colsp (Matrix.of fun i j => (f j).1 i) ≤ U
      rw [colsp, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact (f j).2⟩
  left_inv := fun M => by apply Subtype.ext; ext i j; rfl
  right_inv := fun f => by funext j; apply Subtype.ext; funext i; rfl

private theorem finrank_matSubspace {F : Type} [Field F] {k m : ℕ}
    (U : Submodule F (Fin k → F)) :
    Module.finrank F (matSubspace m U) = m * Module.finrank F U := by
  rw [(matSubspaceEquiv m U).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem prove_claim_7 : claim_7 := by
  intro F _ _ k m _ _ U
  exact finrank_matSubspace U

private theorem delsarteDual_matSubspace {F : Type} [Field F] {k m : ℕ}
    (U : Submodule F (Fin k → F)) :
    delsarteDual (matSubspace m U) = matSubspace m (vecDual U) := by
  have hsub : matSubspace m (vecDual U) ≤ delsarteDual (matSubspace m U) := by
    intro N hN M hM
    change traceProd M N = 0
    rw [traceProd_eq_sum, Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hMj : (fun i => M i j) ∈ U := hM (Submodule.subset_span ⟨j, rfl⟩)
    have hNj : (fun i => N i j) ∈ vecDual U := hN (Submodule.subset_span ⟨j, rfl⟩)
    exact hNj (fun i => M i j) hMj
  symm
  apply Submodule.eq_of_le_of_finrank_eq hsub
  rw [finrank_delsarteDual, finrank_matSubspace, finrank_matSubspace, finrank_vecDual]
  have hle : Module.finrank F U ≤ k := by
    calc
      Module.finrank F U ≤ Module.finrank F (Fin k → F) := Submodule.finrank_le U
      _ = k := Module.finrank_fin_fun F
  zify [hle, show m * Module.finrank F U ≤ k * m by nlinarith]
  ring

theorem prove_claim_8 : claim_8 := by
  intro F _ _ k m _ _ U
  exact delsarteDual_matSubspace U

private theorem natCard_submodule {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V] (W : Submodule F V) :
    Nat.card W = Fintype.card F ^ Module.finrank F W := by
  haveI : Fintype W := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := W)]

theorem prove_claim_9 : claim_9 := by
  intro F _ _ k m _ _ C U
  have hq0 : (Fintype.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [natCard_submodule, natCard_submodule, natCard_submodule]
  have hleU : Module.finrank F U ≤ k := by
    calc
      Module.finrank F U ≤ Module.finrank F (Fin k → F) := Submodule.finrank_le U
      _ = k := Module.finrank_fin_fun F
  have hdual_inf : delsarteDual (C ⊓ matSubspace m U) =
      delsarteDual C ⊔ matSubspace m (vecDual U) := by
    rw [← delsarteDual_matSubspace, delsarteDual_eq_orthogonal, delsarteDual_eq_orthogonal,
      delsarteDual_eq_orthogonal]
    exact orthogonal_inf_eq_sup traceBilin_nondegenerate traceBilin_isRefl C (matSubspace m U)
  have hdim_sup := Submodule.finrank_sup_add_finrank_inf_eq
    (delsarteDual C) (matSubspace m (vecDual U))
  rw [← hdual_inf, finrank_delsarteDual, finrank_delsarteDual, finrank_matSubspace,
    finrank_vecDual] at hdim_sup
  have hdim_C : Module.finrank F C ≤ k * m := by
    calc
      Module.finrank F C ≤ Module.finrank F (Matrix (Fin k) (Fin m) F) := Submodule.finrank_le C
      _ = k * m := finrank_matrix_fin F k m
  have hdim_int : Module.finrank F (C ⊓ matSubspace m U : Submodule F _) ≤ k * m := by
    calc
      Module.finrank F (C ⊓ matSubspace m U : Submodule F _)
          ≤ Module.finrank F (Matrix (Fin k) (Fin m) F) := Submodule.finrank_le _
      _ = k * m := finrank_matrix_fin F k m
  have hexp : Module.finrank F (C ⊓ matSubspace m U : Submodule F _) + m * (k - Module.finrank F U) =
      Module.finrank F C + Module.finrank F (delsarteDual C ⊓ matSubspace m (vecDual U) : Submodule F _) := by
    omega
  push_cast
  rw [eq_comm, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hq0), ← pow_add, ← pow_add, hexp]

private theorem qBinom_eq_prod_nat {q : ℕ} (hq : 2 ≤ q) (s t : ℕ) (hts : t ≤ s) :
    qBinom q s t =
      (∏ i ∈ Finset.range t, ((q : ℚ) ^ s - (q : ℚ) ^ i)) /
      (∏ i ∈ Finset.range t, ((q : ℚ) ^ t - (q : ℚ) ^ i)) := by
  unfold qBinom
  have hcond : ¬ ((s : ℤ) < 0 ∨ (t : ℤ) < 0 ∨ (t : ℤ) > (s : ℤ)) := by omega
  rw [if_neg hcond]
  by_cases ht0 : t = 0
  · subst ht0; simp
  · rw [if_neg (by omega : (t : ℤ) ≠ 0)]
    simp only [Int.toNat_natCast]
    have hden_ne : ∀ i ∈ Finset.range t, ((q : ℚ) ^ t - (q : ℚ) ^ i) ≠ 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hlt : (q : ℚ) ^ i < (q : ℚ) ^ t := by
        exact_mod_cast Nat.pow_lt_pow_right (by omega : 1 < q) hi
      linarith
    have hden_ne2 : ∀ j ∈ Finset.Icc 1 t, ((q : ℚ) ^ j - 1) ≠ 0 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hlt : (1 : ℚ) < (q : ℚ) ^ j := by
        exact_mod_cast one_lt_pow₀ (by omega : 1 < q) (by omega : j ≠ 0)
      linarith
    have hnum_eq : ∏ i ∈ Finset.range t, ((q : ℚ) ^ s - (q : ℚ) ^ i) =
        (∏ i ∈ Finset.range t, (q : ℚ) ^ i) *
        ∏ j ∈ Finset.Icc 1 t, ((q : ℚ) ^ (s - j + 1) - 1) := by
      have h1 : ∏ i ∈ Finset.range t, ((q : ℚ) ^ s - (q : ℚ) ^ i) =
          ∏ i ∈ Finset.range t, ((q : ℚ) ^ i * ((q : ℚ) ^ (s - i) - 1)) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' (by omega : i ≤ s)]
      rw [h1, Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
      · intro a _ b _ h; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi; rw [Finset.mem_range] at hi
        have : s - (i + 1) + 1 = s - i := by omega
        rw [this]
    have hden_eq : ∏ i ∈ Finset.range t, ((q : ℚ) ^ t - (q : ℚ) ^ i) =
        (∏ i ∈ Finset.range t, (q : ℚ) ^ i) *
        ∏ j ∈ Finset.Icc 1 t, ((q : ℚ) ^ j - 1) := by
      have h1 : ∏ i ∈ Finset.range t, ((q : ℚ) ^ t - (q : ℚ) ^ i) =
          ∏ i ∈ Finset.range t, ((q : ℚ) ^ i * ((q : ℚ) ^ (t - i) - 1)) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' (by omega : i ≤ t)]
      rw [h1, Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_bij (fun i _ => t - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
      · intro a ha b hb h; rw [Finset.mem_range] at ha hb; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨t - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _; rfl
    rw [hnum_eq, hden_eq, Finset.prod_div_distrib]
    have hqpow_ne : ∏ i ∈ Finset.range t, (q : ℚ) ^ i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero i (by positivity)
    rw [mul_div_mul_left _ _ hqpow_ne]

private theorem card_subspaces_eq_qBinom {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V] (t : ℕ) :
    (Nat.card { U : Submodule F V // Module.finrank F U = t } : ℚ) =
      qBinom (Fintype.card F) (Module.finrank F V : ℤ) (t : ℤ) := by
  classical
  let s := Module.finrank F V
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  by_cases hts : t ≤ s
  · have hlinV := card_linearIndependent (K := F) (V := V) (k := t) hts
    letI : Fintype { U : Submodule F V // Module.finrank F U = t } := Fintype.ofFinite _
    letI : Fintype { v : Fin t → V // LinearIndependent F v } := Fintype.ofFinite _
    have hfib : ∀ U : { U : Submodule F V // Module.finrank F U = t },
        Nat.card { v : { v : Fin t → V // LinearIndependent F v } //
          Submodule.span F (Set.range v.1) = U.1 } = ∏ i : Fin t, (q ^ t - q ^ i.val) := by
      intro U
      have hcardU := card_linearIndependent (K := F) (V := U.1) (k := t) (by rw [U.2])
      rw [U.2] at hcardU
      rw [← hcardU]
      refine Nat.card_congr
        { toFun := fun ⟨⟨v, hv⟩, hspan⟩ =>
            ⟨fun i => ⟨v i, by rw [← hspan]; exact Submodule.subset_span ⟨i, rfl⟩⟩, by
              have hinj : Function.Injective (U.1.subtype) := Subtype.val_injective
              exact LinearIndependent.of_comp U.1.subtype hv⟩
          invFun := fun ⟨w, hw⟩ =>
            ⟨⟨fun i => (w i).1, hw.map' U.1.subtype (Submodule.ker_subtype U.1)⟩, by
              have hle : Submodule.span F (Set.range fun i => (w i).1) ≤ U.1 := by
                rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (w i).2
              apply Submodule.eq_of_le_of_finrank_eq hle
              have hli : LinearIndependent F (fun i => (w i).1) :=
                hw.map' U.1.subtype (Submodule.ker_subtype U.1)
              rw [finrank_span_eq_card hli, Fintype.card_fin, U.2]⟩
          left_inv := fun ⟨⟨v, _⟩, _⟩ => by apply Subtype.ext; apply Subtype.ext; funext i; rfl
          right_inv := fun ⟨w, _⟩ => by apply Subtype.ext; funext i; apply Subtype.ext; rfl }
    have hcount : Nat.card { v : Fin t → V // LinearIndependent F v } =
        Nat.card { U : Submodule F V // Module.finrank F U = t } *
          ∏ i : Fin t, (q ^ t - q ^ i.val) := by
      let f : { v : Fin t → V // LinearIndependent F v } →
          { U : Submodule F V // Module.finrank F U = t } :=
        fun v => ⟨Submodule.span F (Set.range v.1), by rw [finrank_span_eq_card v.2, Fintype.card_fin]⟩
      have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Finset.card_univ, hsum]
      have hterm : ∀ U : { U : Submodule F V // Module.finrank F U = t },
          (Finset.univ.filter fun v => f v = U).card = ∏ i : Fin t, (q ^ t - q ^ i.val) := by
        intro U
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        convert hfib U using 1
        refine Nat.card_congr
          { toFun := fun ⟨v, hv⟩ => ⟨v, congrArg Subtype.val hv⟩
            invFun := fun ⟨v, hv⟩ => ⟨v, Subtype.ext hv⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [hlinV] at hcount
    have hcountQ : (∏ i ∈ Finset.range t, ((q : ℚ) ^ s - (q : ℚ) ^ i)) =
        (Nat.card { U : Submodule F V // Module.finrank F U = t } : ℚ) *
          (∏ i ∈ Finset.range t, ((q : ℚ) ^ t - (q : ℚ) ^ i)) := by
      have hcast : ((∏ i : Fin t, (q ^ s - q ^ i.val) : ℕ) : ℚ) =
          ((Nat.card { U : Submodule F V // Module.finrank F U = t } : ℕ) : ℚ) *
          ((∏ i : Fin t, (q ^ t - q ^ i.val) : ℕ) : ℚ) := by
        exact_mod_cast hcount
      rw [Fin.prod_univ_eq_prod_range (fun i => q ^ s - q ^ i) t,
        Fin.prod_univ_eq_prod_range (fun i => q ^ t - q ^ i) t] at hcast
      push_cast at hcast
      have hl : ∀ i ∈ Finset.range t, ((q ^ s - q ^ i : ℕ) : ℚ) = (q : ℚ) ^ s - (q : ℚ) ^ i := by
        intro i hi; rw [Finset.mem_range] at hi
        rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) (by omega))]; push_cast; rfl
      have hr : ∀ i ∈ Finset.range t, ((q ^ t - q ^ i : ℕ) : ℚ) = (q : ℚ) ^ t - (q : ℚ) ^ i := by
        intro i hi; rw [Finset.mem_range] at hi
        rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) (by omega))]; push_cast; rfl
      rw [Finset.prod_congr rfl hl, Finset.prod_congr rfl hr] at hcast
      exact hcast
    have hden_ne : (∏ i ∈ Finset.range t, ((q : ℚ) ^ t - (q : ℚ) ^ i)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hlt : (q : ℚ) ^ i < (q : ℚ) ^ t := by
        exact_mod_cast Nat.pow_lt_pow_right (by omega : 1 < q) hi
      linarith
    rw [qBinom_eq_prod_nat hq2 s t hts]
    exact eq_div_of_mul_eq hden_ne hcountQ.symm
  · haveI : IsEmpty { U : Submodule F V // Module.finrank F U = t } := by
      refine ⟨fun ⟨U, hU⟩ => hts ?_⟩
      rw [← hU]; exact Submodule.finrank_le U
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    unfold qBinom
    rw [if_pos (by omega)]

private theorem qBinom_symm {q : ℕ} (hq : 2 ≤ q) (s t : ℕ) (hts : t ≤ s) :
    qBinom q (s : ℤ) (t : ℤ) = qBinom q (s : ℤ) ((s - t : ℕ) : ℤ) := by
  have h1 := qBinom_eq_prod_nat hq s t hts
  have h2 := qBinom_eq_prod_nat hq s (s - t) (Nat.sub_le s t)
  rw [h1, h2]
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hden1 : ∏ i ∈ Finset.range t, ((q : ℚ) ^ t - (q : ℚ) ^ i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => by
      have : (q : ℚ) ^ i < (q : ℚ) ^ t := by
        exact_mod_cast Nat.pow_lt_pow_right (by omega : 1 < q) (Finset.mem_range.mp hi)
      linarith
  have hden2 : ∏ i ∈ Finset.range (s - t), ((q : ℚ) ^ (s - t) - (q : ℚ) ^ i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => by
      have : (q : ℚ) ^ i < (q : ℚ) ^ (s - t) := by
        exact_mod_cast Nat.pow_lt_pow_right (by omega : 1 < q) (Finset.mem_range.mp hi)
      linarith
  -- Direct q-factorial cancellation:
  have hfact : ∀ a b : ℕ, b ≤ a →
      (∏ i ∈ Finset.range b, ((q : ℚ) ^ a - (q : ℚ) ^ i)) /
      (∏ i ∈ Finset.range b, ((q : ℚ) ^ b - (q : ℚ) ^ i)) =
      (∏ j ∈ Finset.Icc 1 a, ((q : ℚ) ^ j - 1)) /
      ((∏ j ∈ Finset.Icc 1 b, ((q : ℚ) ^ j - 1)) *
       (∏ j ∈ Finset.Icc 1 (a - b), ((q : ℚ) ^ j - 1))) := by
    intro a b hba
    rw [← qBinom_eq_prod_nat hq a b hba]
    unfold qBinom
    rw [if_neg (by omega)]
    have hsplit : ∏ j ∈ Finset.Icc 1 a, ((q : ℚ) ^ j - 1) =
        (∏ j ∈ Finset.Icc 1 (a - b), ((q : ℚ) ^ j - 1)) *
        (∏ j ∈ Finset.Icc (a - b + 1) a, ((q : ℚ) ^ j - 1)) := by
      have hunion : Finset.Icc 1 a = Finset.Icc 1 (a - b) ∪ Finset.Icc (a - b + 1) a := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (a - b)) (Finset.Icc (a - b + 1) a) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        rw [Finset.mem_Icc] at h1 h2; omega
      rw [hunion, Finset.prod_union hdisj]
    have hnz : ∏ j ∈ Finset.Icc 1 (a - b), ((q : ℚ) ^ j - 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => by
        rw [Finset.mem_Icc] at hj
        have : (1 : ℚ) < (q : ℚ) ^ j := by
          exact_mod_cast one_lt_pow₀ (by omega : 1 < q) (by omega : j ≠ 0)
        linarith
    by_cases hb0 : b = 0
    · subst hb0
      simp only [Nat.cast_zero, ite_true, Nat.sub_zero]
      rw [Nat.sub_zero] at hnz
      have hemp : Finset.Icc 1 0 = ∅ := by ext x; simp
      rw [hemp, Finset.prod_empty, one_mul, div_self hnz]
    · rw [if_neg (by omega : (b : ℤ) ≠ 0)]
      simp only [Int.toNat_natCast]
      rw [Finset.prod_div_distrib, hsplit, mul_comm (∏ j ∈ Finset.Icc 1 b, _),
        mul_div_mul_left _ _ hnz]
      congr 1
      refine Finset.prod_bij (fun i _ => a - i + 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
      · intro x hx y hy h; rw [Finset.mem_Icc] at hx hy; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨a - j + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro i _; rfl
  rw [hfact s t hts, hfact s (s - t) (Nat.sub_le s t), Nat.sub_sub_self hts, mul_comm (∏ j ∈ Finset.Icc 1 (s - t), _)]

theorem prove_claim_10 : claim_10 := by
  intro F _ _ k _ t s ht hs X hX
  by_cases hts : t ≤ s
  · have hqdim : Module.finrank F ((Fin k → F) ⧸ X) = k - t := by
      have h := Submodule.finrank_quotient_add_finrank X
      rw [hX, Module.finrank_fin_fun] at h
      omega
    have hcard := card_subspaces_eq_qBinom (F := F) (V := (Fin k → F) ⧸ X) (s - t)
    rw [hqdim] at hcard
    have heq_int1 : ((k - t : ℕ) : ℤ) = (k : ℤ) - (t : ℤ) := by omega
    have heq_int2 : ((s - t : ℕ) : ℤ) = (s : ℤ) - (t : ℤ) := by omega
    rw [heq_int1, heq_int2] at hcard
    rw [← hcard]
    congr 1
    refine Nat.card_congr
      { toFun := fun ⟨U, hXU, hUs⟩ =>
          ⟨U.map X.mkQ, by
            have hker : X ≤ U := hXU
            have h1 := LinearMap.finrank_range_add_finrank_ker (X.mkQ.domRestrict U)
            have hker_eq : LinearMap.ker (X.mkQ.domRestrict U) = X.comap U.subtype := by
              ext ⟨u, hu⟩; simp [Submodule.Quotient.mk_eq_zero]
            have hker_dim : Module.finrank F (LinearMap.ker (X.mkQ.domRestrict U)) = t := by
              rw [hker_eq]
              have hequiv : X.comap U.subtype ≃ₗ[F] X :=
                { toFun := fun ⟨⟨u, _⟩, hu⟩ => ⟨u, hu⟩
                  map_add' := fun _ _ => rfl
                  map_smul' := fun _ _ => rfl
                  invFun := fun ⟨x, hx⟩ => ⟨⟨x, hXU hx⟩, hx⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              rw [hequiv.finrank_eq, hX]
            have hrange_eq : LinearMap.range (X.mkQ.domRestrict U) = U.map X.mkQ := by
              ext y; simp [Submodule.mem_map]
            rw [hrange_eq, hker_dim, hUs] at h1
            omega⟩
        invFun := fun ⟨W, hW⟩ =>
          ⟨W.comap X.mkQ, by
            intro x hx
            change X.mkQ x ∈ W
            rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero X).mpr hx]
            exact W.zero_mem, by
            have h1 := LinearMap.finrank_range_add_finrank_ker (X.mkQ.domRestrict (W.comap X.mkQ))
            have hrange : LinearMap.range (X.mkQ.domRestrict (W.comap X.mkQ)) = W := by
              ext y
              simp only [LinearMap.mem_range, LinearMap.domRestrict_apply]
              constructor
              · rintro ⟨⟨u, hu⟩, rfl⟩; exact hu
              · intro hy
                obtain ⟨u, rfl⟩ := X.mkQ_surjective y
                exact ⟨⟨u, hy⟩, rfl⟩
            have hker_dim : Module.finrank F (LinearMap.ker (X.mkQ.domRestrict (W.comap X.mkQ))) = t := by
              have hequiv : LinearMap.ker (X.mkQ.domRestrict (W.comap X.mkQ)) ≃ₗ[F] X :=
                { toFun := fun ⟨⟨u, _⟩, hu⟩ => ⟨u, (Submodule.Quotient.mk_eq_zero X).mp hu⟩
                  map_add' := fun _ _ => rfl
                  map_smul' := fun _ _ => rfl
                  invFun := fun ⟨x, hx⟩ =>
                    ⟨⟨x, by change X.mkQ x ∈ W; rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero X).mpr hx]; exact W.zero_mem⟩,
                     (Submodule.Quotient.mk_eq_zero X).mpr hx⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              rw [hequiv.finrank_eq, hX]
            rw [hrange, hW, hker_dim] at h1
            omega⟩
        left_inv := fun ⟨U, hXU, _⟩ => by
          apply Subtype.ext
          dsimp only
          rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hXU]
        right_inv := fun ⟨W, _⟩ => by
          apply Subtype.ext
          dsimp only
          exact Submodule.map_comap_eq_of_surjective X.mkQ_surjective W }
  · haveI : IsEmpty { U : Submodule F (Fin k → F) // X ≤ U ∧ Module.finrank F U = s } := by
      refine ⟨fun ⟨U, hXU, hUs⟩ => hts ?_⟩
      rw [← hX, ← hUs]; exact Submodule.finrank_mono hXU
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    unfold qBinom
    rw [if_pos (by omega)]

private theorem rank_eq_finrank_colsp {F : Type} [Field F] {k m : ℕ}
    (M : Matrix (Fin k) (Fin m) F) :
    Matrix.rank M = Module.finrank F (colsp M) := by
  rw [Matrix.rank_eq_finrank_span_cols, colsp]
  rfl

theorem prove_claim_11 : claim_11 := by
  intro F _ _ k m hk _ C s hs
  classical
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let Us := (Set.toFinite { U : Submodule F (Fin k → F) | Module.finrank F U = s }).toFinset
  letI : Fintype C := Fintype.ofFinite C
  have hlhs : (∑ U ∈ Us, (Nat.card (C ⊓ matSubspace m U : Submodule F _) : ℚ)) =
      ∑ M : C, (Nat.card { U : Submodule F (Fin k → F) // colsp M.1 ≤ U ∧ Module.finrank F U = s } : ℚ) := by
    have h1 : ∀ U ∈ Us, (Nat.card (C ⊓ matSubspace m U : Submodule F _) : ℚ) =
        ∑ M : C, if colsp M.1 ≤ U then (1 : ℚ) else 0 := by
      intro U _
      rw [Finset.sum_boole]
      congr 1
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr
        { toFun := fun ⟨M, hMC, hMU⟩ => ⟨⟨M, hMC⟩, hMU⟩
          invFun := fun ⟨⟨M, hMC⟩, hMU⟩ => ⟨M, hMC, hMU⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [Finset.sum_boole]
    congr 1
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun ⟨U, hU⟩ =>
          ⟨U, (Finset.mem_filter.mp hU).2, (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hU).1⟩
        invFun := fun ⟨U, hMU, hUs⟩ =>
          ⟨U, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hUs, hMU⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hlhs]
  have hM_term : ∀ M : C,
      (Nat.card { U : Submodule F (Fin k → F) // colsp M.1 ≤ U ∧ Module.finrank F U = s } : ℚ) =
      qBinom q ((k : ℤ) - (Matrix.rank M.1 : ℤ)) ((k : ℤ) - (s : ℤ)) := by
    intro M
    have hrk : Matrix.rank M.1 ≤ k := by
      rw [rank_eq_finrank_colsp]
      calc
        Module.finrank F (colsp M.1) ≤ Module.finrank F (Fin k → F) := Submodule.finrank_le _
        _ = k := Module.finrank_fin_fun F
    have h10 := prove_claim_10 F k hk (Matrix.rank M.1) s hrk hs (colsp M.1) (rank_eq_finrank_colsp M.1).symm
    rw [h10]
    by_cases his : Matrix.rank M.1 ≤ s
    · have hsub : (s : ℤ) - (Matrix.rank M.1 : ℤ) = ((s - Matrix.rank M.1 : ℕ) : ℤ) := by omega
      have hsubk : (k : ℤ) - (Matrix.rank M.1 : ℤ) = ((k - Matrix.rank M.1 : ℕ) : ℤ) := by omega
      rw [hsub, hsubk, qBinom_symm hq2 (k - Matrix.rank M.1) (s - Matrix.rank M.1) (by omega)]
      congr 1; omega
    · unfold qBinom
      rw [if_pos (by omega), if_pos (by omega)]
  simp_rw [hM_term]
  have hpart : (∑ M : C, qBinom q ((k : ℤ) - (Matrix.rank M.1 : ℤ)) ((k : ℤ) - (s : ℤ))) =
      ∑ i ∈ Finset.range (k + 1),
        ∑ M ∈ Finset.univ.filter (fun M : C => Matrix.rank M.1 = i),
          qBinom q ((k : ℤ) - (i : ℤ)) ((k : ℤ) - (s : ℤ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun M : C => Matrix.rank M.1) (t := Finset.range (k + 1))]
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun M hM => ?_
      rw [(Finset.mem_filter.mp hM).2]
    · intro M _
      rw [Finset.mem_range, Nat.lt_succ_iff, rank_eq_finrank_colsp]
      calc
        Module.finrank F (colsp M.1) ≤ Module.finrank F (Fin k → F) := Submodule.finrank_le _
        _ = k := Module.finrank_fin_fun F
  rw [hpart]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  unfold rankDist
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]

theorem prove_claim_12 : claim_12 := by
  intro F _ _ k m hk hm C ν hν
  classical
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have h1 := prove_claim_11 F k m hk hm C (k - ν) (Nat.sub_le k ν)
  have h2 := prove_claim_11 F k m hk hm (delsarteDual C) ν hν
  let Us1 := (Set.toFinite { U : Submodule F (Fin k → F) | Module.finrank F U = k - ν }).toFinset
  let Us2 := (Set.toFinite { U : Submodule F (Fin k → F) | Module.finrank F U = ν }).toFinset
  have hbij : ∑ U ∈ Us1, (Nat.card (C ⊓ matSubspace m U : Submodule F _) : ℚ) =
      ((Nat.card C : ℚ) / ((q : ℚ) ^ (m * ν))) *
        ∑ V ∈ Us2, (Nat.card (delsarteDual C ⊓ matSubspace m V : Submodule F _) : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun U _ => vecDual U) ?_ ?_ ?_ ?_
    · intro U hU
      have hUs : Module.finrank F U = k - ν := (Set.Finite.mem_toFinset _).mp hU
      refine (Set.Finite.mem_toFinset _).mpr ?_
      change Module.finrank F (vecDual U) = ν
      rw [finrank_vecDual, hUs]; omega
    · intro U₁ _ U₂ _ h
      rw [← vecDual_vecDual U₁, ← vecDual_vecDual U₂, h]
    · intro V hV
      have hVs : Module.finrank F V = ν := (Set.Finite.mem_toFinset _).mp hV
      refine ⟨vecDual V, (Set.Finite.mem_toFinset _).mpr ?_, vecDual_vecDual V⟩
      change Module.finrank F (vecDual V) = k - ν
      rw [finrank_vecDual, hVs]
    · intro U hU
      have hUs : Module.finrank F U = k - ν := (Set.Finite.mem_toFinset _).mp hU
      have h9 := prove_claim_9 F k m hk hm C U
      rw [hUs, Nat.sub_sub_self hν] at h9
      exact h9
  rw [h1, h2] at hbij
  have hlhs_trim : ∑ i ∈ Finset.range (k + 1),
      (rankDist C i : ℚ) * qBinom q ((k : ℤ) - (i : ℤ)) ((k : ℤ) - ((k - ν : ℕ) : ℤ)) =
      ∑ i ∈ Finset.range (k - ν + 1),
        (rankDist C i : ℚ) * qBinom q ((k : ℤ) - (i : ℤ)) (ν : ℤ) := by
    have hsub : ((k : ℤ) - ((k - ν : ℕ) : ℤ)) = (ν : ℤ) := by omega
    simp_rw [hsub]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro i hi hni
    rw [Finset.mem_range] at hi hni
    have hq0 : qBinom q ((k : ℤ) - (i : ℤ)) (ν : ℤ) = 0 := by
      unfold qBinom; rw [if_pos (by omega)]
    rw [hq0, mul_zero]
  have hrhs_trim : ∑ j ∈ Finset.range (k + 1),
      (rankDist (delsarteDual C) j : ℚ) * qBinom q ((k : ℤ) - (j : ℤ)) ((k : ℤ) - (ν : ℤ)) =
      ∑ j ∈ Finset.range (ν + 1),
        (rankDist (delsarteDual C) j : ℚ) * qBinom q ((k : ℤ) - (j : ℤ)) ((ν : ℤ) - (j : ℤ)) := by
    have hterm : ∀ j ∈ Finset.range (k + 1),
        qBinom q ((k : ℤ) - (j : ℤ)) ((k : ℤ) - (ν : ℤ)) =
        qBinom q ((k : ℤ) - (j : ℤ)) ((ν : ℤ) - (j : ℤ)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      by_cases hjν : j ≤ ν
      · have h1' : (k : ℤ) - (j : ℤ) = ((k - j : ℕ) : ℤ) := by omega
        have h2' : (k : ℤ) - (ν : ℤ) = ((k - ν : ℕ) : ℤ) := by omega
        have h3' : (ν : ℤ) - (j : ℤ) = (((k - j) - (k - ν) : ℕ) : ℤ) := by omega
        rw [h1', h2', h3', qBinom_symm hq2 (k - j) (k - ν) (by omega)]
      · unfold qBinom; rw [if_pos (by omega), if_pos (by omega)]
    rw [Finset.sum_congr rfl fun j hj => by rw [hterm j hj]]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro j hj hnj
    rw [Finset.mem_range] at hj hnj
    have hq0 : qBinom q ((k : ℤ) - (j : ℤ)) ((ν : ℤ) - (j : ℤ)) = 0 := by
      unfold qBinom; rw [if_pos (by omega)]
    rw [hq0, mul_zero]
  rw [hlhs_trim, hrhs_trim] at hbij
  exact hbij

private theorem rankDist_zero {F : Type} [Field F] [Fintype F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    rankDist C 0 = 1 := by
  unfold rankDist
  have huniq : Unique { M : C // Matrix.rank M.1 = 0 } :=
    { default := ⟨0, by simp [matrix_rank_eq_zero_iff]⟩
      uniq := fun ⟨⟨M, hM⟩, h0⟩ => by
        apply Subtype.ext; apply Subtype.ext
        exact (matrix_rank_eq_zero_iff M).mp h0 }
  exact Nat.card_unique

private theorem rankDist_eq_zero_of_gt {F : Type} [Field F] [Fintype F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) {ν : ℕ} (hν : k < ν) :
    rankDist C ν = 0 := by
  unfold rankDist
  haveI : IsEmpty { M : C // Matrix.rank M.1 = ν } := by
    refine ⟨fun ⟨M, hM⟩ => ?_⟩
    have hle : Matrix.rank M.1 ≤ k := by
      rw [rank_eq_finrank_colsp]
      calc
        Module.finrank F (colsp M.1) ≤ Module.finrank F (Fin k → F) := Submodule.finrank_le _
        _ = k := Module.finrank_fin_fun F
    omega
  exact Nat.card_of_isEmpty

theorem prove_claim_13 : claim_13 := by
  intro F _ _ k m hk hm C
  dsimp only
  refine ⟨rankDist_zero (delsarteDual C), ?_, fun ν hν => rankDist_eq_zero_of_gt (delsarteDual C) hν⟩
  intro ν hν1 hνk
  have h12 := prove_claim_12 F k m hk hm C ν hνk
  have hC0 : (Nat.card C : ℚ) ≠ 0 := by
    rw [natCard_submodule]; push_cast; exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hq0 : ((Fintype.card F : ℚ) ^ (m * ν)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have ha : (((Fintype.card F : ℚ) ^ (m * ν)) / (Nat.card C : ℚ)) *
      ∑ i ∈ Finset.range (k - ν + 1),
        (rankDist C i : ℚ) * qBinom (Fintype.card F) ((k : ℤ) - (i : ℤ)) (ν : ℤ) =
      ∑ j ∈ Finset.range (ν + 1),
        (rankDist (delsarteDual C) j : ℚ) *
          qBinom (Fintype.card F) ((k : ℤ) - (j : ℤ)) ((ν : ℤ) - (j : ℤ)) := by
    rw [h12, ← mul_assoc]
    have hcancel : (((Fintype.card F : ℚ) ^ (m * ν)) / (Nat.card C : ℚ)) *
        ((Nat.card C : ℚ) / ((Fintype.card F : ℚ) ^ (m * ν))) = 1 := by
      field_simp [hC0, hq0]
    rw [hcancel, one_mul]
  rw [ha, Finset.sum_range_succ]
  have hdiag : qBinom (Fintype.card F) ((k : ℤ) - (ν : ℤ)) ((ν : ℤ) - (ν : ℤ)) = 1 := by
    unfold qBinom
    rw [sub_self, if_neg (by omega), if_pos rfl]
  rw [hdiag, mul_one, add_sub_cancel_left]

private theorem natCard_eq_sum_rankDist {F : Type} [Field F] [Fintype F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    Nat.card C = ∑ i ∈ Finset.range (k + 1), rankDist C i := by
  classical
  letI : Fintype C := Fintype.ofFinite C
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun M : C => Matrix.rank M.1) (t := Finset.range (k + 1))]
  · refine Finset.sum_congr rfl fun i _ => ?_
    unfold rankDist
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  · intro M _
    simp only [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    rw [rank_eq_finrank_colsp]
    calc
      Module.finrank F (colsp M.1) ≤ Module.finrank F (Fin k → F) := Submodule.finrank_le _
      _ = k := Module.finrank_fin_fun F

theorem prove_claim_14 : claim_14 := by
  intro F _ _ k m hk hm C₁ C₂ hA j
  have hcard : Nat.card C₁ = Nat.card C₂ := by
    rw [natCard_eq_sum_rankDist, natCard_eq_sum_rankDist]
    exact Finset.sum_congr rfl fun i _ => hA i
  have h13_1 := prove_claim_13 F k m hk hm C₁
  have h13_2 := prove_claim_13 F k m hk hm C₂
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj0 : j = 0
    · subst hj0; rw [h13_1.1, h13_2.1]
    · by_cases hjk : j ≤ k
      · apply Nat.cast_injective (R := ℚ)
        rw [h13_1.2.1 j (Nat.pos_of_ne_zero hj0) hjk,
            h13_2.2.1 j (Nat.pos_of_ne_zero hj0) hjk]
        refine congrArg₂ (· - ·) ?_ ?_
        · rw [hcard]
          exact congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => by rw [hA i])
        · exact Finset.sum_congr rfl fun r hr => by rw [ih r (Finset.mem_range.mp hr)]
      · rw [h13_1.2.2 j (by omega), h13_2.2.2 j (by omega)]


/-! Layer 4: Transpose symmetry, Singleton bound, Gabidulin MRD codes, MRD duality, and anticodes
    (Theorem 8, Corollary 41, Proposition 43, Corollary 44, Proposition 47, Proposition 49,
     Lemma 52, Proposition 53, Theorem 54, Proposition 55). -/

private def transposeEquiv (F : Type) [Field F] (k m : ℕ) :
    Matrix (Fin k) (Fin m) F ≃ₗ[F] Matrix (Fin m) (Fin k) F where
  toFun := Matrix.transpose
  map_add' := Matrix.transpose_add
  map_smul' := Matrix.transpose_smul
  invFun := Matrix.transpose
  left_inv := Matrix.transpose_transpose
  right_inv := Matrix.transpose_transpose

private def transposeCode {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    Submodule F (Matrix (Fin m) (Fin k) F) :=
  Submodule.map (transposeEquiv F k m).toLinearMap C

private theorem finrank_transposeCode {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    Module.finrank F (transposeCode C) = Module.finrank F C :=
  LinearEquiv.finrank_map_eq (transposeEquiv F k m) C

private theorem transposeCode_eq_bot_iff {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    transposeCode C = ⊥ ↔ C = ⊥ := by
  unfold transposeCode
  constructor
  · intro h
    rw [eq_bot_iff]
    intro M hM
    have hmem : Mᵀ ∈ (⊥ : Submodule F _) := h ▸ ⟨M, hM, rfl⟩
    rw [Submodule.mem_bot] at hmem
    rw [Submodule.mem_bot, ← Matrix.transpose_transpose M, hmem, Matrix.transpose_zero]
  · rintro rfl; simp

private theorem transposeCode_eq_top_iff {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    transposeCode C = ⊤ ↔ C = ⊤ := by
  unfold transposeCode
  constructor
  · intro h
    rw [eq_top_iff]
    intro M _
    have hmem : Mᵀ ∈ Submodule.map (transposeEquiv F k m).toLinearMap C := h ▸ Submodule.mem_top
    rcases hmem with ⟨N, hN, hNM⟩
    have : N = M := by
      rw [← Matrix.transpose_transpose N, ← Matrix.transpose_transpose M]
      exact congrArg Matrix.transpose hNM
    rwa [← this]
  · rintro rfl
    rw [eq_top_iff]
    intro M _
    exact ⟨Mᵀ, Submodule.mem_top, Matrix.transpose_transpose M⟩

private theorem rankDist_transposeCode {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) (i : ℕ) :
    rankDist (transposeCode C) i = rankDist C i := by
  unfold rankDist
  refine Nat.card_congr
    { toFun := fun ⟨⟨M, hM⟩, hr⟩ =>
        ⟨⟨Mᵀ, by
          rcases hM with ⟨N, hN, rfl⟩
          change Nᵀᵀ ∈ C
          rwa [Matrix.transpose_transpose]⟩, by rw [Matrix.rank_transpose]; exact hr⟩
      invFun := fun ⟨⟨N, hN⟩, hr⟩ =>
        ⟨⟨Nᵀ, ⟨N, hN, rfl⟩⟩, by rw [Matrix.rank_transpose]; exact hr⟩
      left_inv := fun ⟨⟨M, _⟩, _⟩ => by apply Subtype.ext; apply Subtype.ext; exact Matrix.transpose_transpose M
      right_inv := fun ⟨⟨N, _⟩, _⟩ => by apply Subtype.ext; apply Subtype.ext; exact Matrix.transpose_transpose N }

private theorem minrk_transposeCode {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    minrk (transposeCode C) = minrk C := by
  unfold minrk
  congr 1
  ext r
  constructor
  · rintro ⟨M, ⟨N, hN, rfl⟩, rfl, hpos⟩
    change 0 < Nᵀ.rank at hpos
    exact ⟨N, hN, (Matrix.rank_transpose N).symm, hpos⟩
  · rintro ⟨N, hN, rfl, hpos⟩
    exact ⟨Nᵀ, ⟨N, hN, rfl⟩, Matrix.rank_transpose N, hpos⟩

private theorem maxrk_transposeCode {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    maxrk (transposeCode C) = maxrk C := by
  unfold maxrk
  congr 1
  ext r
  constructor
  · rintro ⟨M, ⟨N, hN, rfl⟩, rfl⟩
    exact ⟨N, hN, (Matrix.rank_transpose N).symm⟩
  · rintro ⟨N, hN, rfl⟩
    exact ⟨Nᵀ, ⟨N, hN, rfl⟩, Matrix.rank_transpose N⟩

private theorem traceProd_transpose {F : Type} [Field F] {k m : ℕ}
    (M N : Matrix (Fin k) (Fin m) F) :
    traceProd Mᵀ Nᵀ = traceProd M N := by
  rw [traceProd_eq_sum, traceProd_eq_sum, Finset.sum_comm]
  rfl

private theorem delsarteDual_transposeCode {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    delsarteDual (transposeCode C) = transposeCode (delsarteDual C) := by
  ext N
  constructor
  · intro hN
    refine ⟨Nᵀ, ?_, Matrix.transpose_transpose N⟩
    intro M hM
    have h := hN Mᵀ ⟨M, hM, rfl⟩
    change traceProd Mᵀ N = 0 at h
    rw [← Matrix.transpose_transpose N, traceProd_transpose] at h
    exact h
  · rintro ⟨N₀, hN₀, rfl⟩ M ⟨M₀, hM₀, rfl⟩
    change traceProd M₀ᵀ N₀ᵀ = 0
    rw [traceProd_transpose]
    exact hN₀ M₀ hM₀

private theorem isMRD_transposeCode {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    IsMRD (transposeCode C) ↔ IsMRD C := by
  unfold IsMRD
  rw [transposeCode_eq_bot_iff, finrank_transposeCode, minrk_transposeCode, max_comm, min_comm]

private theorem isOptimalAnticode_transposeCode {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    IsOptimalAnticode (transposeCode C) ↔ IsOptimalAnticode C := by
  unfold IsOptimalAnticode
  rw [finrank_transposeCode, maxrk_transposeCode, max_comm]

private theorem matrix_rank_le_left {F : Type} [Field F] {k m : ℕ}
    (M : Matrix (Fin k) (Fin m) F) :
    Matrix.rank M ≤ k := by
  rw [rank_eq_finrank_colsp]
  calc
    Module.finrank F (colsp M) ≤ Module.finrank F (Fin k → F) := Submodule.finrank_le _
    _ = k := Module.finrank_fin_fun F

private theorem matrix_rank_le_min {F : Type} [Field F] {k m : ℕ}
    (M : Matrix (Fin k) (Fin m) F) :
    Matrix.rank M ≤ min k m := by
  refine le_min (matrix_rank_le_left M) ?_
  rw [← Matrix.rank_transpose]
  exact matrix_rank_le_left Mᵀ

private theorem minrk_mem {F : Type} [Field F] {k m : ℕ}
    {C : Submodule F (Matrix (Fin k) (Fin m) F)} (hC : C ≠ ⊥) :
    ∃ M ∈ C, Matrix.rank M = minrk C ∧ 0 < minrk C := by
  have hne : { r : ℕ | ∃ M ∈ C, Matrix.rank M = r ∧ 0 < r }.Nonempty := by
    have ⟨M, hMC, hM0⟩ : ∃ M ∈ C, M ≠ 0 := by
      by_contra h
      apply hC
      rw [eq_bot_iff]
      intro M hM
      rw [Submodule.mem_bot]
      by_contra hM0
      exact h ⟨M, hM, hM0⟩
    exact ⟨Matrix.rank M, M, hMC, rfl, Nat.pos_of_ne_zero (mt (matrix_rank_eq_zero_iff M).mp hM0)⟩
  have hmem := Nat.sInf_mem hne
  rcases hmem with ⟨M, hMC, hr, hpos⟩
  exact ⟨M, hMC, hr, hpos⟩

private theorem minrk_pos {F : Type} [Field F] {k m : ℕ}
    {C : Submodule F (Matrix (Fin k) (Fin m) F)} (hC : C ≠ ⊥) :
    1 ≤ minrk C :=
  (minrk_mem hC).choose_spec.2.2

private theorem minrk_le_min {F : Type} [Field F] {k m : ℕ}
    {C : Submodule F (Matrix (Fin k) (Fin m) F)} (hC : C ≠ ⊥) :
    minrk C ≤ min k m := by
  rcases minrk_mem hC with ⟨M, _, hM, _⟩
  rw [← hM]
  exact matrix_rank_le_min M

private theorem minrk_le_rank {F : Type} [Field F] {k m : ℕ}
    {C : Submodule F (Matrix (Fin k) (Fin m) F)} {M : Matrix (Fin k) (Fin m) F}
    (hMC : M ∈ C) (hM0 : M ≠ 0) :
    minrk C ≤ Matrix.rank M := by
  apply Nat.sInf_le
  exact ⟨M, hMC, rfl, Nat.pos_of_ne_zero (mt (matrix_rank_eq_zero_iff M).mp hM0)⟩

private theorem maxrk_mem {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    ∃ M ∈ C, Matrix.rank M = maxrk C := by
  let S : Set ℕ := { r : ℕ | ∃ M ∈ C, Matrix.rank M = r }
  have hne : S.Nonempty := ⟨0, 0, C.zero_mem, by simp [matrix_rank_eq_zero_iff]⟩
  have hbdd : BddAbove S := ⟨min k m, fun r ⟨M, _, hr⟩ => hr ▸ matrix_rank_le_min M⟩
  have hmem := Nat.sSup_mem hne hbdd
  exact hmem

private theorem rank_le_maxrk {F : Type} [Field F] {k m : ℕ}
    {C : Submodule F (Matrix (Fin k) (Fin m) F)} {M : Matrix (Fin k) (Fin m) F}
    (hMC : M ∈ C) :
    Matrix.rank M ≤ maxrk C := by
  apply le_csSup
  · exact ⟨min k m, fun r ⟨N, _, hr⟩ => hr ▸ matrix_rank_le_min N⟩
  · exact ⟨M, hMC, rfl⟩

private theorem maxrk_le_min {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    maxrk C ≤ min k m := by
  rcases maxrk_mem C with ⟨M, _, hM⟩
  rw [← hM]
  exact matrix_rank_le_min M

private theorem rankDist_pos_iff {F : Type} [Field F] [Fintype F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) (i : ℕ) :
    0 < rankDist C i ↔ ∃ M ∈ C, Matrix.rank M = i := by
  unfold rankDist
  constructor
  · intro h
    have hne : Nonempty { M : C // Matrix.rank M.1 = i } := by
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      have := Nat.card_of_isEmpty (α := { M : C // Matrix.rank M.1 = i })
      omega
    rcases hne with ⟨⟨⟨M, hM⟩, hr⟩⟩
    exact ⟨M, hM, hr⟩
  · rintro ⟨M, hM, hr⟩
    haveI : Nonempty { N : C // Matrix.rank N.1 = i } := ⟨⟨⟨M, hM⟩, hr⟩⟩
    exact Nat.card_pos

private theorem rankDist_eq_zero_of_lt_minrk {F : Type} [Field F] [Fintype F] {k m : ℕ}
    {C : Submodule F (Matrix (Fin k) (Fin m) F)} {i : ℕ}
    (hi0 : 0 < i) (hi : i < minrk C) :
    rankDist C i = 0 := by
  by_contra hne
  have hpos : 0 < rankDist C i := Nat.pos_of_ne_zero hne
  rcases (rankDist_pos_iff C i).mp hpos with ⟨M, hMC, hr⟩
  have hM0 : M ≠ 0 := by
    intro h0; rw [h0] at hr
    have := (matrix_rank_eq_zero_iff (0 : Matrix (Fin k) (Fin m) F)).mpr rfl
    omega
  have hle := minrk_le_rank hMC hM0
  omega

private theorem singleton_bound_le {F : Type} [Field F] {k m : ℕ} (hkm : k ≤ m)
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) (hC : C ≠ ⊥) :
    Module.finrank F C ≤ m * (k - minrk C + 1) := by
  classical
  have hd1 : 1 ≤ minrk C := minrk_pos hC
  have hdk : minrk C ≤ k := (minrk_le_min hC).trans (min_le_left k m)
  let r := k - minrk C + 1
  let proj : Matrix (Fin k) (Fin m) F →ₗ[F] Matrix (Fin r) (Fin m) F :=
    { toFun := fun M => Matrix.of fun i j => M ⟨i.val, by omega⟩ j
      map_add' := fun M N => by ext i j; rfl
      map_smul' := fun c M => by ext i j; rfl }
  have hinj : Function.Injective (proj.domRestrict C) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨M, hMC⟩ hM0
    apply Subtype.ext
    by_contra hMne
    have hrow0 : ∀ i : Fin k, i.val < r → M.row i = 0 := by
      intro i hi
      funext j
      exact congrFun (congrFun hM0 ⟨i.val, hi⟩) j
    let S : Finset (Fin k) := Finset.univ.filter fun i : Fin k => r ≤ i.val
    have hspan : Submodule.span F (Set.range M.row) ≤
        Submodule.span F ((S.image M.row : Finset (Fin m → F)) : Set (Fin m → F)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i.val < r
      · rw [hrow0 i hi]; exact Submodule.zero_mem _
      · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩, rfl⟩))
    have hcard : S.card ≤ minrk C - 1 := by
      have hsub : S.image Fin.val ⊆ Finset.Ico r k := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        rw [Finset.mem_Ico]
        exact ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at hle
      omega
    have hrk : Matrix.rank M ≤ minrk C - 1 := by
      rw [Matrix.rank_eq_finrank_span_row]
      calc
        Module.finrank F (Submodule.span F (Set.range M.row))
            ≤ Module.finrank F (Submodule.span F ((S.image M.row : Finset (Fin m → F)) : Set (Fin m → F))) :=
          Submodule.finrank_mono hspan
        _ ≤ (S.image M.row).card := finrank_span_finset_le_card _
        _ ≤ S.card := Finset.card_image_le
        _ ≤ minrk C - 1 := hcard
    have hmin := minrk_le_rank hMC hMne
    omega
  calc
    Module.finrank F C ≤ Module.finrank F (Matrix (Fin r) (Fin m) F) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    _ = r * m := finrank_matrix_fin F r m
    _ = m * (k - minrk C + 1) := mul_comm r m

private theorem singleton_bound {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) (hC : C ≠ ⊥) :
    Module.finrank F C ≤ max k m * (min k m - minrk C + 1) := by
  by_cases hkm : k ≤ m
  · rw [max_eq_right hkm, min_eq_left hkm]
    exact singleton_bound_le hkm C hC
  · have hmk : m ≤ k := Nat.le_of_not_ge hkm
    rw [max_eq_left hmk, min_eq_right hmk, ← finrank_transposeCode C, ← minrk_transposeCode C]
    exact singleton_bound_le hmk (transposeCode C) ((transposeCode_eq_bot_iff C).not.mpr hC)

private theorem exists_finField_ext (F : Type) [Field F] [Fintype F] (m : ℕ) (hm : 0 < m) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra F E), Module.finrank F E = m := by
  classical
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let P : Polynomial F := Polynomial.X ^ (q ^ m) - Polynomial.X
  let E := P.SplittingField
  haveI : FiniteDimensional F E := Polynomial.IsSplittingField.finiteDimensional E P
  haveI : Finite E := Module.finite_of_finite F
  letI : Fintype E := Fintype.ofFinite E
  have hqm2 : 2 ≤ q ^ m := by
    calc
      2 ≤ q := hq2
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm
  have hdegP : P.natDegree = q ^ m := by
    have hlt : (Polynomial.X : Polynomial F).natDegree < (Polynomial.X ^ (q ^ m) : Polynomial F).natDegree := by
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]; omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hsep : P.Separable := by
    rw [Polynomial.Separable]
    have hder : Polynomial.derivative P = -1 := by
      unfold P
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
      obtain ⟨p, hp⟩ := CharP.exists F
      haveI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
      obtain ⟨n, _, hcard⟩ := FiniteField.card F p
      have hn : 0 < (n : ℕ) := n.pos
      have hcast : ((q ^ m : ℕ) : F) = 0 := by
        change ((Fintype.card F ^ m : ℕ) : F) = 0
        rw [hcard, ← pow_mul]
        have hpos : 0 < (n : ℕ) * m := Nat.mul_pos hn hm
        rw [← Nat.sub_add_cancel hpos, pow_succ, Nat.cast_mul, CharP.cast_eq_zero F p, mul_zero]
      simp [hcast]
    rw [hder]
    exact ⟨0, -1, by simp⟩
  have hPmap_sep : (P.map (algebraMap F E)).Separable := hsep.map
  have hnodup : (P.map (algebraMap F E)).roots.Nodup := Polynomial.nodup_roots hPmap_sep
  have hcard_roots : (P.map (algebraMap F E)).roots.card = q ^ m := by
    have hsplits : (P.map (algebraMap F E)).Splits := Polynomial.SplittingField.splits P
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits, Polynomial.natDegree_map, hdegP]
  have hroot_sub : ∀ x : E, x ∈ (P.map (algebraMap F E)).roots ↔ x ^ (q ^ m) = x := by
    intro x
    have hP0 : P.map (algebraMap F E) ≠ 0 := by
      intro h0
      have := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_map, hdegP, Polynomial.natDegree_zero] at this
      omega
    rw [Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simp only [P, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
  let K : Subalgebra F E :=
    { carrier := { x : E | x ^ (q ^ m) = x }
      mul_mem' := fun {x y} hx hy => by
        change (x * y) ^ (q ^ m) = x * y
        rw [mul_pow, hx, hy]
      add_mem' := fun {x y} hx hy => by
        change (x + y) ^ (q ^ m) = x + y
        rw [add_pow_card_pow (F := F) x y m, hx, hy]
      algebraMap_mem' := fun c => by
        change (algebraMap F E c) ^ (q ^ m) = algebraMap F E c
        rw [← map_pow]
        congr 1
        have hpow_c : ∀ r : ℕ, c ^ (Fintype.card F ^ r) = c := fun r => by
          induction r with
          | zero => simp
          | succ r ih => rw [pow_succ, pow_mul, ih, FiniteField.pow_card]
        exact hpow_c m }
  have hK_top : K = ⊤ := by
    rw [eq_top_iff]
    have hgen : Algebra.adjoin F (P.rootSet E) = ⊤ := Polynomial.SplittingField.adjoin_rootSet P
    rw [← hgen, Algebra.adjoin_le_iff]
    intro x hx
    rw [Polynomial.mem_rootSet] at hx
    exact (hroot_sub x).mp ((Polynomial.mem_roots (by
      intro h0
      have := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_map, hdegP, Polynomial.natDegree_zero] at this
      omega)).mpr (by simpa [Polynomial.IsRoot.def, Polynomial.aeval_def] using hx.2))
  have hall_root : ∀ x : E, x ∈ (P.map (algebraMap F E)).roots.toFinset := fun x => by
    rw [Multiset.mem_toFinset, hroot_sub]
    have hxK : x ∈ K := hK_top ▸ Algebra.mem_top
    exact hxK
  have hcardE : Fintype.card E = q ^ m := by
    rw [← Finset.card_univ, ← Finset.eq_univ_iff_forall.mpr hall_root,
      Multiset.toFinset_card_of_nodup hnodup, hcard_roots]
  have hfin : Module.finrank F E = m := by
    have h1 : q ^ Module.finrank F E = q ^ m := by
      rw [← Module.card_eq_pow_finrank (K := F) (V := E), hcardE]
    exact Nat.pow_right_injective hq2 h1
  exact ⟨E, inferInstance, inferInstance, inferInstance, hfin⟩

private theorem linearized_poly_eval_add {F E : Type} [Field F] [Fintype F] [Field E] [Algebra F E]
    (n : ℕ) (a : Fin n → E) (x y : E) :
    (∑ r : Fin n, a r * (x + y) ^ (Fintype.card F ^ r.val)) =
    (∑ r : Fin n, a r * x ^ (Fintype.card F ^ r.val)) +
    (∑ r : Fin n, a r * y ^ (Fintype.card F ^ r.val)) := by
  simp_rw [add_pow_card_pow (F := F), mul_add, Finset.sum_add_distrib]

private theorem linearized_poly_eval_smul {F E : Type} [Field F] [Fintype F] [Field E] [Algebra F E]
    (n : ℕ) (a : Fin n → E) (c : F) (x : E) :
    (∑ r : Fin n, a r * (c • x) ^ (Fintype.card F ^ r.val)) =
    c • (∑ r : Fin n, a r * x ^ (Fintype.card F ^ r.val)) := by
  simp_rw [smul_pow_card_pow (F := F), mul_smul_comm, Finset.smul_sum]

private theorem exists_linearized_vanishing_poly {F E : Type} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E]
    (t : ℕ) (U : Submodule F E) (ht : Module.finrank F U = t) :
    ∃ c : Fin (t + 1) → E,
      c ⟨t, Nat.lt_succ_self t⟩ = 1 ∧
      ∀ x : E, (∑ r : Fin (t + 1), c r * x ^ (Fintype.card F ^ r.val)) = 0 ↔ x ∈ U := by
  classical
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  induction t generalizing U with
  | zero =>
    have hU : U = ⊥ := Submodule.finrank_eq_zero.mp ht
    refine ⟨fun _ => 1, rfl, fun x => ?_⟩
    simp [hU]
  | succ t' ih =>
    have hU_ne : U ≠ ⊥ := by
      intro h0; rw [h0, finrank_bot] at ht; omega
    obtain ⟨b⟩ := Nonempty.intro (Module.finBasis F U)
    have hbcard : Fintype.card (Fin (Module.finrank F U)) = t' + 1 := by
      rw [Fintype.card_fin, ht]
    let eFin : Fin (t' + 1) ≃ Fin (Module.finrank F U) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, hbcard])
    let b' : Module.Basis (Fin (t' + 1)) F U := b.reindex eFin.symm
    let U' : Submodule F E :=
      Submodule.span F (Set.range fun i : Fin t' => (b' i.castSucc).1)
    let u : E := (b' (Fin.last t')).1
    have hli_all : LinearIndependent F (fun i : Fin (t' + 1) => (b' i).1) :=
      b'.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
    have hli_sub : LinearIndependent F (fun i : Fin t' => (b' i.castSucc).1) :=
      hli_all.comp Fin.castSucc (Fin.castSucc_injective t')
    have hU'_dim : Module.finrank F U' = t' := by
      rw [finrank_span_eq_card hli_sub, Fintype.card_fin]
    have hU'_le : U' ≤ U := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (b' i.castSucc).2
    have hu_mem : u ∈ U := (b' (Fin.last t')).2
    have hu_nmem : u ∉ U' := by
      intro hu'
      have hdep := hli_all
      rw [Fintype.linearIndependent_iff] at hdep
      rw [Submodule.mem_span_range_iff_exists_fun] at hu'
      rcases hu' with ⟨f, hf⟩
      let g : Fin (t' + 1) → F := Fin.snoc f (-1)
      have hsum : ∑ i : Fin (t' + 1), g i • (b' i).1 = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [g, Fin.snoc_castSucc, Fin.snoc_last, neg_smul, one_smul]
        rw [hf]
        exact add_neg_cancel u
      have h0 := hdep g hsum (Fin.last t')
      simp [g] at h0
    have hU_eq : U = U' ⊔ Submodule.span F {u} := by
      have hle : U' ⊔ Submodule.span F {u} ≤ U :=
        sup_le hU'_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem))
      symm
      apply Submodule.eq_of_le_of_finrank_eq hle
      have hdisj : U' ⊓ Submodule.span F {u} = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        rw [Submodule.mem_inf, Submodule.mem_span_singleton] at hx
        rcases hx with ⟨hxU', c, rfl⟩
        rw [Submodule.mem_bot]
        by_cases hc : c = 0
        · rw [hc, zero_smul]
        · exfalso
          apply hu_nmem
          have := U'.smul_mem c⁻¹ hxU'
          rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq U' (Submodule.span F {u})
      rw [hdisj, finrank_bot, add_zero, hU'_dim, finrank_span_singleton (by
        intro hu0; exact hu_nmem (hu0 ▸ U'.zero_mem))] at h1
      rw [h1, ht]
    obtain ⟨c', hc'_top, hc'_ker⟩ := ih U' hU'_dim
    let f' : E → E := fun x => ∑ r : Fin (t' + 1), c' r * x ^ (q ^ r.val)
    have hfu : f' u ≠ 0 := mt (hc'_ker u).mp hu_nmem
    let α : E := (f' u) ^ (q - 1)
    have hα0 : α ≠ 0 := pow_ne_zero _ hfu
    -- Define c of length t' + 2 so that ∑ c_r x^{q^r} = (f'(x))^q - α * f'(x)
    let c : Fin (t' + 2) → E := fun r =>
      if h0 : r.val = 0 then -α * c' ⟨0, Nat.zero_lt_succ t'⟩
      else if htop : r.val = t' + 1 then (c' ⟨t', Nat.lt_succ_self t'⟩) ^ q
      else (c' ⟨r.val - 1, by omega⟩) ^ q - α * c' ⟨r.val, by omega⟩
    have hsum_eq : ∀ x : E,
        (∑ r : Fin (t' + 2), c r * x ^ (q ^ r.val)) = (f' x) ^ q - α * f' x := by
      intro x
      have hf'_pow : (f' x) ^ q = ∑ r : Fin (t' + 1), (c' r) ^ q * x ^ (q ^ (r.val + 1)) := by
        have hsum_pow : ∀ (s : Finset (Fin (t' + 1))) (g : Fin (t' + 1) → E),
            (∑ i ∈ s, g i) ^ q = ∑ i ∈ s, (g i) ^ q := by
          intro s g
          induction s using Finset.cons_induction with
          | empty => simp [zero_pow (by omega : q ≠ 0)]
          | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            have hadd := add_pow_card_pow (F := F) (g a) (∑ i ∈ s, g i) 1
            rw [pow_one] at hadd
            rw [hadd, ih]
        rw [hsum_pow]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [mul_pow, ← pow_mul, ← pow_succ]
      rw [hf'_pow, Finset.mul_sum]
      have hterm1 : (∑ r : Fin (t' + 1), (c' r) ^ q * x ^ (q ^ (r.val + 1))) =
          ∑ r : Fin (t' + 2), if h0 : r.val = 0 then (0 : E) else (c' ⟨r.val - 1, by omega⟩) ^ q * x ^ (q ^ r.val) := by
        symm
        rw [Fin.sum_univ_succ (n := t' + 1)]
        have h0z : (0 : Fin (t' + 2)).val = 0 := rfl
        rw [dif_pos h0z, zero_add]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hne : r.succ.val ≠ 0 := Nat.succ_ne_zero r.val
        rw [dif_neg hne]
        have heq : (⟨r.succ.val - 1, by omega⟩ : Fin (t' + 1)) = r := Fin.ext (Nat.add_sub_cancel r.val 1)
        rw [heq, Fin.val_succ]
      have hterm2 : (∑ r : Fin (t' + 1), α * (c' r * x ^ (q ^ r.val))) =
          ∑ r : Fin (t' + 2), if htop : r.val = t' + 1 then (0 : E) else α * c' ⟨r.val, by omega⟩ * x ^ (q ^ r.val) := by
        symm
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_last, dite_true, add_zero]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hne : r.castSucc.val ≠ t' + 1 := Nat.ne_of_lt r.isLt
        rw [dif_neg hne]
        have heq : (⟨r.castSucc.val, by omega⟩ : Fin (t' + 1)) = r := Fin.ext rfl
        rw [heq, Fin.val_castSucc, mul_assoc]
      rw [hterm1, hterm2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hrlt : r.val < t' + 2 := r.isLt
      dsimp only [c]
      by_cases h0 : r.val = 0
      · have hne : r.val ≠ t' + 1 := by omega
        rw [dif_pos h0, dif_pos h0, dif_neg hne]
        have heq0 : (⟨r.val, by omega⟩ : Fin (t' + 1)) = ⟨0, Nat.zero_lt_succ t'⟩ := Fin.ext (by dsimp; omega)
        rw [heq0]; ring
      · rw [dif_neg h0, dif_neg h0]
        by_cases htop : r.val = t' + 1
        · rw [dif_pos htop, dif_pos htop, sub_zero]
          have heqt : (⟨r.val - 1, by omega⟩ : Fin (t' + 1)) = ⟨t', Nat.lt_succ_self t'⟩ := Fin.ext (by dsimp; omega)
          rw [heqt]
        · rw [dif_neg htop, dif_neg htop]; ring
    refine ⟨c, ?_, ?_⟩
    · dsimp only [c]
      rw [dif_neg (by omega), dif_pos rfl, hc'_top, one_pow]
    · intro x
      rw [hsum_eq x, sub_eq_zero]
      constructor
      · intro hx
        have hdiv : (f' x / f' u) ^ q = f' x / f' u := by
          rw [div_pow, hx]
          have h1 : α * f' x = (f' u) ^ (q - 1) * f' x := rfl
          rw [h1]
          have hpow : (f' u) ^ q = (f' u) ^ (q - 1) * f' u := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
          rw [hpow]
          field_simp [hfu]
        obtain ⟨a, ha⟩ := mem_range_algebraMap_of_pow_card hdiv
        have hf_eq : f' (x - a • u) = 0 := by
          have hlin1 := linearized_poly_eval_add (F := F) (t' + 1) c' x (-(a • u))
          have hlin2 := linearized_poly_eval_smul (F := F) (t' + 1) c' (-a) u
          have hsub_eq : x - a • u = x + (-a) • u := by rw [sub_eq_add_neg, neg_smul]
          change f' (x - a • u) = 0
          rw [hsub_eq]
          change ∑ r : Fin (t' + 1), c' r * (x + (-a) • u) ^ (q ^ r.val) = 0
          rw [linearized_poly_eval_add (F := F), linearized_poly_eval_smul (F := F)]
          change f' x + (-a) • f' u = 0
          rw [neg_smul, Algebra.smul_def, ha, div_mul_cancel₀ _ hfu, add_neg_cancel]
        have hmemU' : x - a • u ∈ U' := (hc'_ker _).mp hf_eq
        rw [hU_eq]
        have hx_eq : x = (x - a • u) + a • u := by abel
        rw [hx_eq]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hmemU')
          (Submodule.mem_sup_right (Submodule.smul_mem _ a (Submodule.subset_span rfl)))
      · intro hxU
        rw [hU_eq, Submodule.mem_sup] at hxU
        rcases hxU with ⟨y, hyU', z, hz, rfl⟩
        rw [Submodule.mem_span_singleton] at hz
        rcases hz with ⟨a, rfl⟩
        have hfy : f' y = 0 := (hc'_ker y).mpr hyU'
        have hfyz : f' (y + a • u) = a • f' u := by
          change ∑ r : Fin (t' + 1), c' r * (y + a • u) ^ (q ^ r.val) = a • f' u
          rw [linearized_poly_eval_add (F := F), linearized_poly_eval_smul (F := F)]
          change f' y + a • f' u = a • f' u
          rw [hfy, zero_add]
        have hsm := smul_pow_card_pow (F := F) a (f' u) 1
        rw [pow_one] at hsm
        rw [hfyz, show (a • f' u) ^ q = a • (f' u) ^ q from hsm, Algebra.smul_def, Algebra.smul_def]
        have hpow : (f' u) ^ q = α * f' u := by
          change (f' u) ^ q = (f' u) ^ (q - 1) * f' u
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
        rw [hpow]; ring

private theorem exists_gabidulin_mrd_with_all_ranks {F : Type} [Field F] [Fintype F]
    {k m d : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hd1 : 1 ≤ d) (hdk : d ≤ k) :
    ∃ (C : Submodule F (Matrix (Fin k) (Fin m) F)),
      C ≠ ⊥ ∧ minrk C = d ∧ Module.finrank F C = m * (k - d + 1) ∧
      ∀ ℓ : ℕ, ℓ ≤ k - d → 0 < rankDist C (d + ℓ) := by
  classical
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨E, _, _, _, hmE⟩ := exists_finField_ext F m (by omega)
  let G : Module.Basis (Fin m) F E :=
    (Module.finBasis F E).reindex (Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_fin, hmE]))
  let γ : Fin k → E := fun i => G ⟨i.val, by omega⟩
  have hγ_li : LinearIndependent F γ :=
    G.linearIndependent.comp (fun i : Fin k => (⟨i.val, by omega⟩ : Fin m))
      (fun a b h => Fin.ext (Fin.mk.inj h))
  let s := k - d + 1
  let ev : (Fin s → E) →ₗ[E] (Fin k → E) :=
    { toFun := fun a i => ∑ r : Fin s, a r * (γ i) ^ (q ^ r.val)
      map_add' := fun a b => by funext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by funext i; simp [mul_assoc, Finset.mul_sum] }
  have hev_rk : ∀ a : Fin s → E, a ≠ 0 → d ≤ gabRank F (ev a) := by
    intro a ha0
    let Γ : Submodule F E := Submodule.span F (Set.range γ)
    have hΓ_dim : Module.finrank F Γ = k := by
      rw [finrank_span_eq_card hγ_li, Fintype.card_fin]
    let L : Γ →ₗ[F] E :=
      { toFun := fun x => ∑ r : Fin s, a r * x.1 ^ (q ^ r.val)
        map_add' := fun x y => linearized_poly_eval_add (F := F) s a x.1 y.1
        map_smul' := fun c x => linearized_poly_eval_smul (F := F) s a c x.1 }
    have hrange_eq : LinearMap.range L = Submodule.span F (Set.range (ev a)) := by
      apply le_antisymm
      · rintro _ ⟨⟨x, hx⟩, rfl⟩
        rw [Submodule.mem_span_range_iff_exists_fun] at hx
        rcases hx with ⟨c, rfl⟩
        have hLsum : L ⟨∑ i : Fin k, c i • γ i, Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ =
            ∑ i : Fin k, c i • ev a i := by
          have : (⟨∑ i : Fin k, c i • γ i, Submodule.sum_mem _ fun i _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ : Γ) =
              ∑ i : Fin k, c i • (⟨γ i, Submodule.subset_span ⟨i, rfl⟩⟩ : Γ) := by
            apply Subtype.ext; simp
          rw [this, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul]; rfl
        rw [hLsum]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨⟨γ i, Submodule.subset_span ⟨i, rfl⟩⟩, rfl⟩
    let P : Polynomial E := ∑ r : Fin s, Polynomial.C (a r) * Polynomial.X ^ (q ^ r.val)
    have hP0 : P ≠ 0 := by
      obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin s, a r₀ ≠ 0 := by
        by_contra hall; apply ha0; funext r; by_contra hr; exact hall ⟨r, hr⟩
      intro h0
      have hc0 : P.coeff (q ^ r₀.val) = 0 := by rw [h0, Polynomial.coeff_zero]
      have hce : P.coeff (q ^ r₀.val) = a r₀ := by
        change (Polynomial.lcoeff E (q ^ r₀.val)) P = a r₀
        simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single r₀]
        · simp
        · intro r _ hr
          have hne : q ^ r₀.val ≠ q ^ r.val := fun h =>
            hr (Fin.ext ((Nat.pow_right_injective hq2) h).symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ r₀) h
      exact hr₀ (hce.symm.trans hc0)
    have hPdeg : P.natDegree ≤ q ^ (k - d) := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ => ?_
      calc
        (Polynomial.C (a r) * Polynomial.X ^ (q ^ r.val)).natDegree
            ≤ (Polynomial.X ^ (q ^ r.val) : Polynomial E).natDegree :=
          Polynomial.natDegree_C_mul_le _ _
        _ = q ^ r.val := Polynomial.natDegree_X_pow _
        _ ≤ q ^ (k - d) := Nat.pow_le_pow_right (by omega) (by omega)
    have hker_card : Nat.card (LinearMap.ker L) ≤ q ^ (k - d) := by
      letI : Fintype (LinearMap.ker L) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      have hinj_root : Function.Injective (fun x : LinearMap.ker L => x.1.1) :=
        fun x y h => Subtype.ext (Subtype.ext h)
      have hsub : Finset.univ.image (fun x : LinearMap.ker L => x.1.1) ⊆ P.roots.toFinset := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨⟨⟨x, hxΓ⟩, hxker⟩, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
        have heval : Polynomial.eval x P = L ⟨x, hxΓ⟩ := by
          change (Polynomial.evalRingHom x) P = _
          simp [P, L, map_sum]
        rw [heval]
        exact hxker
      calc
        Fintype.card (LinearMap.ker L) = (Finset.univ.image (fun x : LinearMap.ker L => x.1.1)).card :=
          (Finset.card_image_of_injective _ hinj_root).symm
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ q ^ (k - d) := hPdeg
    have hker_dim : Module.finrank F (LinearMap.ker L) ≤ k - d := by
      rw [natCard_submodule] at hker_card
      exact (Nat.pow_le_pow_iff_right (by omega : 1 < q)).mp hker_card
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [hrange_eq, hΓ_dim] at hrn
    change d ≤ Module.finrank F (Submodule.span F (Set.range (ev a)))
    omega
  have hev_inj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra ha0
    have hr := hev_rk a ha0
    have h0 : gabRank F (ev a) = 0 := (gabRank_eq_zero_iff (ev a)).mpr ha
    omega
  let C_gab : Submodule E (Fin k → E) := LinearMap.range ev
  have hC_gab_dim : Module.finrank E C_gab = s := by
    rw [LinearMap.finrank_range_of_inj hev_inj, Module.finrank_fin_fun]
  let C := assocCode G C_gab
  have hprops := assocCode_props hmE C_gab G
  have hC_dim : Module.finrank F C = m * (k - d + 1) := by
    rw [hprops.2.1, hC_gab_dim]
  have hC_ne : C ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hC_dim
    have : 0 < m * (k - d + 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hC_gab_ne : C_gab ≠ ⊥ := by
    intro h0; rw [h0, finrank_bot] at hC_gab_dim; omega
  have hmin_ge : d ≤ minrk C := by
    rw [← hprops.2.2.2.2 hC_gab_ne]
    apply le_csInf
    · obtain ⟨a, ha0⟩ : ∃ a : Fin s → E, a ≠ 0 := ⟨fun _ => 1, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩
      exact ⟨gabRank F (ev a), ev a, ⟨a, rfl⟩, rfl, fun h => ha0 (hev_inj (h.trans (map_zero ev).symm))⟩
    · rintro r ⟨_, ⟨a, rfl⟩, rfl, hne⟩
      have ha0 : a ≠ 0 := fun h => hne (by rw [h, map_zero])
      exact hev_rk a ha0
  have hmin_le : minrk C ≤ d := by
    have hsb := singleton_bound_le hkm C hC_ne
    rw [hC_dim] at hsb
    have hm0 : 0 < m := by omega
    have h1 : k - d + 1 ≤ k - minrk C + 1 := Nat.le_of_mul_le_mul_left hsb hm0
    have hmink : minrk C ≤ k := (minrk_le_min hC_ne).trans (min_le_left k m)
    omega
  have hmin_eq : minrk C = d := le_antisymm hmin_le hmin_ge
  refine ⟨C, hC_ne, hmin_eq, hC_dim, ?_⟩
  intro ℓ hℓ
  let t := k - d - ℓ
  let U : Submodule F E := Submodule.span F (Set.range fun i : Fin t => γ ⟨i.val, by omega⟩)
  have hU_li : LinearIndependent F (fun i : Fin t => γ ⟨i.val, by omega⟩) :=
    hγ_li.comp (fun i : Fin t => (⟨i.val, by omega⟩ : Fin k)) (fun a b h => Fin.ext (Fin.mk.inj h))
  have hU_dim : Module.finrank F U = t := by
    rw [finrank_span_eq_card hU_li, Fintype.card_fin]
  obtain ⟨c_raw, hc_top, hc_ker⟩ := exists_linearized_vanishing_poly (F := F) t U hU_dim
  have hts : t + 1 ≤ s := by omega
  let a : Fin s → E := fun r =>
    if hr : r.val < t + 1 then c_raw ⟨r.val, hr⟩ else 0
  have ha_eval : ∀ x : E, (∑ r : Fin s, a r * x ^ (q ^ r.val)) = 0 ↔ x ∈ U := by
    intro x
    have hsum_eq : (∑ r : Fin s, a r * x ^ (q ^ r.val)) =
        ∑ r : Fin (t + 1), c_raw r * x ^ (q ^ r.val) := by
      have h1 : (∑ r : Fin s, a r * x ^ (q ^ r.val)) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin s => r.val < t + 1),
            a r * x ^ (q ^ r.val) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hnr => ?_
        have hge : ¬ r.val < t + 1 := fun h => hnr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)
        simp only [a, dif_neg hge, zero_mul]
      rw [h1]
      refine Finset.sum_bij (fun r hr => (⟨r.val, (Finset.mem_filter.mp hr).2⟩ : Fin (t + 1)))
        (fun _ _ => Finset.mem_univ _)
        (fun r₁ _ r₂ _ h => Fin.ext (Fin.mk.inj h))
        (fun r _ => ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, Fin.ext rfl⟩)
        (fun r hr => by simp only [a, dif_pos (Finset.mem_filter.mp hr).2])
    rw [hsum_eq]
    exact hc_ker x
  let Γ : Submodule F E := Submodule.span F (Set.range γ)
  have hΓ_dim : Module.finrank F Γ = k := by
    rw [finrank_span_eq_card hγ_li, Fintype.card_fin]
  have hU_le_Γ : U ≤ Γ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨⟨i.val, by omega⟩, rfl⟩
  let L : Γ →ₗ[F] E :=
    { toFun := fun x => ∑ r : Fin s, a r * x.1 ^ (q ^ r.val)
      map_add' := fun x y => linearized_poly_eval_add (F := F) s a x.1 y.1
      map_smul' := fun c x => linearized_poly_eval_smul (F := F) s a c x.1 }
  have hrange_eq : LinearMap.range L = Submodule.span F (Set.range (ev a)) := by
    apply le_antisymm
    · rintro _ ⟨⟨x, hx⟩, rfl⟩
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      rcases hx with ⟨f, rfl⟩
      have hLsum : L ⟨∑ i : Fin k, f i • γ i, Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ =
          ∑ i : Fin k, f i • ev a i := by
        have : (⟨∑ i : Fin k, f i • γ i, Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ : Γ) =
            ∑ i : Fin k, f i • (⟨γ i, Submodule.subset_span ⟨i, rfl⟩⟩ : Γ) := by
          apply Subtype.ext; simp
        rw [this, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul]; rfl
      rw [hLsum]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨γ i, Submodule.subset_span ⟨i, rfl⟩⟩, rfl⟩
  have hker_dim : Module.finrank F (LinearMap.ker L) = t := by
    have hequiv : LinearMap.ker L ≃ₗ[F] U :=
      { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, (ha_eval x).mp hx⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun ⟨u, hu⟩ => ⟨⟨u, hU_le_Γ hu⟩, (ha_eval u).mpr hu⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [hequiv.finrank_eq, hU_dim]
  have hrk_a : gabRank F (ev a) = d + ℓ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [hrange_eq, hker_dim, hΓ_dim] at hrn
    change Module.finrank F (Submodule.span F (Set.range (ev a))) = d + ℓ
    omega
  rw [rankDist_pos_iff]
  exact ⟨assocMatrix G (ev a), ⟨ev a, ⟨a, rfl⟩, rfl⟩, by rw [rank_assocMatrix, hrk_a]⟩

theorem prove_claim_3 : claim_3 := by
  intro F _ _ k m hk hm
  refine ⟨fun C hC => singleton_bound C hC, ?_⟩
  intro d hd1 hdm
  by_cases hkm : k ≤ m
  · rw [min_eq_left hkm] at hdm
    rw [max_eq_right hkm, min_eq_left hkm]
    obtain ⟨C, hne, hmin, hdim, _⟩ := exists_gabidulin_mrd_with_all_ranks (F := F) hk hkm hd1 hdm
    exact ⟨C, hne, hmin, hdim⟩
  · have hmk : m ≤ k := Nat.le_of_not_ge hkm
    rw [min_eq_right hmk] at hdm
    rw [max_eq_left hmk, min_eq_right hmk]
    obtain ⟨C, hne, hmin, hdim, _⟩ := exists_gabidulin_mrd_with_all_ranks (F := F) hm hmk hd1 hdm
    exact ⟨transposeCode C, (transposeCode_eq_bot_iff C).not.mpr hne,
      by rw [minrk_transposeCode, hmin], by rw [finrank_transposeCode, hdim]⟩


private theorem qBinom_pos {q : ℕ} (hq : 2 ≤ q) {s t : ℤ} (ht0 : 0 ≤ t) (hts : t ≤ s) :
    0 < qBinom q s t := by
  unfold qBinom
  rw [if_neg (by omega)]
  by_cases h : t = 0
  · rw [if_pos h]; norm_num
  · rw [if_neg h]
    refine Finset.prod_pos fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    have hnum : (0 : ℚ) < (q : ℚ) ^ (s.toNat - i + 1) - 1 := by
      have hpos : 1 ≤ s.toNat - i + 1 := by omega
      have h1 : (1 : ℚ) < (q : ℚ) ^ (s.toNat - i + 1) := by
        exact_mod_cast one_lt_pow₀ (by omega : 1 < q) (by omega)
      linarith
    have hden : (0 : ℚ) < (q : ℚ) ^ i - 1 := by
      have h1 : (1 : ℚ) < (q : ℚ) ^ i := by
        exact_mod_cast one_lt_pow₀ (by omega : 1 < q) (by omega)
      linarith
    exact div_pos hnum hden

private theorem isMRD_top {F : Type} [Field F] {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    IsMRD (⊤ : Submodule F (Matrix (Fin k) (Fin m) F)) := by
  right
  have hne : (⊤ : Submodule F (Matrix (Fin k) (Fin m) F)) ≠ ⊥ := by
    intro h0
    have h1 := congrArg (fun S : Submodule F (Matrix (Fin k) (Fin m) F) => Module.finrank F S) h0
    rw [finrank_top, finrank_matrix_fin, finrank_bot] at h1
    have := Nat.mul_pos hk hm
    omega
  have hmin1 : minrk (⊤ : Submodule F (Matrix (Fin k) (Fin m) F)) = 1 := by
    apply le_antisymm
    · let E0 : Matrix (Fin k) (Fin m) F := Matrix.single ⟨0, hk⟩ ⟨0, hm⟩ 1
      have hE0_ne : E0 ≠ 0 := by
        intro h0
        have := congrFun (congrFun h0 ⟨0, hk⟩) ⟨0, hm⟩
        simp [E0, Matrix.single] at this
      have hE0_rk : Matrix.rank E0 = 1 := by
        have hpos : 1 ≤ Matrix.rank E0 := Nat.pos_of_ne_zero (mt (matrix_rank_eq_zero_iff E0).mp hE0_ne)
        have hle : Matrix.rank E0 ≤ 1 := by
          rw [Matrix.rank_eq_finrank_span_row]
          have hsub : Submodule.span F (Set.range E0.row) ≤ Submodule.span F {E0.row ⟨0, hk⟩} := by
            rw [Submodule.span_le]
            rintro _ ⟨i, rfl⟩
            by_cases hi : i = ⟨0, hk⟩
            · subst hi; exact Submodule.subset_span rfl
            · have h0 : E0.row i = 0 := by
                funext j; simp [E0, Matrix.single, Ne.symm hi]
              rw [h0]; exact Submodule.zero_mem _
          have h1 : Module.finrank F (Submodule.span F ({E0.row ⟨0, hk⟩} : Set (Fin m → F))) ≤ 1 := by
            by_cases hr0 : E0.row ⟨0, hk⟩ = 0
            · rw [hr0, Submodule.span_zero_singleton, finrank_bot]; omega
            · rw [finrank_span_singleton hr0]
          exact (Submodule.finrank_mono hsub).trans h1
        omega
      exact (minrk_le_rank (C := ⊤) Submodule.mem_top hE0_ne).trans (le_of_eq hE0_rk)
    · exact minrk_pos hne
  rw [finrank_top, finrank_matrix_fin, hmin1]
  have hmin_pos : 1 ≤ min k m := le_min hk hm
  have hmul : max k m * min k m = k * m := by
    by_cases h : k ≤ m
    · rw [max_eq_right h, min_eq_left h, mul_comm]
    · have h' : m ≤ k := Nat.le_of_not_ge h
      rw [max_eq_left h', min_eq_right h']
  rw [Nat.sub_add_cancel hmin_pos, hmul]

private theorem delsarteDual_eq_bot_iff {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    delsarteDual C = ⊥ ↔ C = ⊤ := by
  constructor
  · intro h
    have h1 := finrank_delsarteDual C
    rw [h, finrank_bot] at h1
    have hle : Module.finrank F C ≤ k * m := by
      calc
        Module.finrank F C ≤ Module.finrank F (Matrix (Fin k) (Fin m) F) := Submodule.finrank_le C
        _ = k * m := finrank_matrix_fin F k m
    exact Submodule.eq_top_of_finrank_eq (by rw [finrank_matrix_fin]; omega)
  · rintro rfl
    apply Submodule.finrank_eq_zero.mp
    rw [finrank_delsarteDual, finrank_top, finrank_matrix_fin, Nat.sub_self]

private theorem delsarteDual_eq_top_iff {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    delsarteDual C = ⊤ ↔ C = ⊥ := by
  rw [← delsarteDual_eq_bot_iff, delsarteDual_delsarteDual]

private theorem dualmrd_le {F : Type} [Field F] [Fintype F] {k m : ℕ}
    (hk : 0 < k) (hm : 0 < m) (hkm : k ≤ m)
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) (hC : IsMRD C) :
    IsMRD (delsarteDual C) := by
  by_cases hbot : C = ⊥
  · rw [hbot, (delsarteDual_eq_top_iff ⊥).mpr rfl]
    exact isMRD_top hk hm
  · by_cases htop : C = ⊤
    · rw [htop, (delsarteDual_eq_bot_iff ⊤).mpr rfl]
      left; rfl
    · right
      have hdual_ne : delsarteDual C ≠ ⊥ := mt (delsarteDual_eq_bot_iff C).mp htop
      have hdimC : Module.finrank F C = m * (k - minrk C + 1) := by
        rcases hC with rfl | h
        · exact absurd rfl hbot
        · rwa [max_eq_right hkm, min_eq_left hkm] at h
      let d := minrk C
      have hd1 : 1 ≤ d := minrk_pos hbot
      have hdk : d ≤ k := (minrk_le_min hbot).trans (min_le_left k m)
      have hd2 : 2 ≤ d := by
        by_contra hlt
        have hd_eq : d = 1 := by omega
        rw [show minrk C = 1 from hd_eq] at hdimC
        have htop' : C = ⊤ := Submodule.eq_top_of_finrank_eq (by
          rw [finrank_matrix_fin, hdimC]; zify [hk]; ring)
        exact htop htop'
      have hdimDual : Module.finrank F (delsarteDual C) = m * (d - 1) := by
        rw [finrank_delsarteDual, hdimC]
        change k * m - m * (k - d + 1) = m * (d - 1)
        have hle_prod : m * (k - d + 1) ≤ k * m := by
          rw [mul_comm k m]
          exact Nat.mul_le_mul_left m (by omega)
        apply Nat.cast_injective (R := ℤ)
        rw [Nat.cast_sub hle_prod, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hdk,
          Nat.cast_mul, Nat.cast_sub hd1]
        push_cast; ring
      have h12 := prove_claim_12 F k m hk hm C (k - d + 1) (by omega)
      have hcardC : (Nat.card C : ℚ) = (Fintype.card F : ℚ) ^ (m * (k - d + 1)) := by
        rw [natCard_submodule, hdimC]; push_cast; rfl
      rw [hcardC, div_self (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)), one_mul] at h12
      have hlhs : ∑ i ∈ Finset.range (k - (k - d + 1) + 1),
          (rankDist C i : ℚ) * qBinom (Fintype.card F) ((k : ℤ) - (i : ℤ)) ((k - d + 1 : ℕ) : ℤ) =
          qBinom (Fintype.card F) (k : ℤ) ((k - d + 1 : ℕ) : ℤ) := by
        have hrange : k - (k - d + 1) + 1 = d := by omega
        rw [hrange]
        rw [Finset.sum_eq_single 0]
        · rw [rankDist_zero]; simp
        · intro i hi hi0
          rw [Finset.mem_range] at hi
          rw [rankDist_eq_zero_of_lt_minrk (Nat.pos_of_ne_zero hi0) hi]
          simp
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      rw [hlhs] at h12
      rw [Finset.sum_range_succ'] at h12
      simp only [Nat.cast_zero, sub_zero, rankDist_zero, Nat.cast_one, one_mul] at h12
      have hsum0 : ∑ j ∈ Finset.range (k - d + 1),
          (rankDist (delsarteDual C) (j + 1) : ℚ) *
            qBinom (Fintype.card F) ((k : ℤ) - ((j + 1 : ℕ) : ℤ))
              (((k - d + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) = 0 := by
        linarith
      have hall0 : ∀ j ∈ Finset.range (k - d + 1), rankDist (delsarteDual C) (j + 1) = 0 := by
        intro j hj
        have hnonneg : ∀ r ∈ Finset.range (k - d + 1),
            0 ≤ (rankDist (delsarteDual C) (r + 1) : ℚ) *
              qBinom (Fintype.card F) ((k : ℤ) - ((r + 1 : ℕ) : ℤ))
                (((k - d + 1 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ)) := fun r hr => by
          rw [Finset.mem_range] at hr
          exact mul_nonneg (Nat.cast_nonneg _)
            (le_of_lt (qBinom_pos Fintype.one_lt_card (by omega) (by omega)))
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 j hj
        rw [Finset.mem_range] at hj
        have hqpos := qBinom_pos (q := Fintype.card F) Fintype.one_lt_card
          (s := (k : ℤ) - ((j + 1 : ℕ) : ℤ)) (t := ((k - d + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ))
          (by omega) (by omega)
        have hB0 : (rankDist (delsarteDual C) (j + 1) : ℚ) = 0 :=
          (mul_eq_zero.mp hterm0).resolve_right (ne_of_gt hqpos)
        exact_mod_cast hB0
      have hmin_ge : k - d + 2 ≤ minrk (delsarteDual C) := by
        by_contra hlt
        have hpos := minrk_pos hdual_ne
        have hj : minrk (delsarteDual C) - 1 ∈ Finset.range (k - d + 1) := by
          rw [Finset.mem_range]; omega
        have h0 := hall0 (minrk (delsarteDual C) - 1) hj
        rw [Nat.sub_add_cancel hpos] at h0
        rcases minrk_mem hdual_ne with ⟨M, hM, hr, _⟩
        have hposB : 0 < rankDist (delsarteDual C) (minrk (delsarteDual C)) :=
          (rankDist_pos_iff _ _).mpr ⟨M, hM, hr⟩
        omega
      have hmin_le : minrk (delsarteDual C) ≤ k - d + 2 := by
        have hsb := singleton_bound_le hkm (delsarteDual C) hdual_ne
        rw [hdimDual] at hsb
        have h1 : d - 1 ≤ k - minrk (delsarteDual C) + 1 := Nat.le_of_mul_le_mul_left hsb hm
        have hmk' : minrk (delsarteDual C) ≤ k := (minrk_le_min hdual_ne).trans (min_le_left k m)
        omega
      have hmin_eq : minrk (delsarteDual C) = k - d + 2 := le_antisymm hmin_le hmin_ge
      rw [max_eq_right hkm, min_eq_left hkm, hdimDual, hmin_eq]
      congr 1
      omega

theorem prove_claim_15 : claim_15 := by
  intro F _ _ k m hk hm C hC
  by_cases hkm : k ≤ m
  · exact dualmrd_le hk hm hkm C hC
  · have hmk : m ≤ k := Nat.le_of_not_ge hkm
    rw [← isMRD_transposeCode, ← delsarteDual_transposeCode]
    exact dualmrd_le hm hk hmk (transposeCode C) ((isMRD_transposeCode C).mpr hC)

theorem prove_claim_16 : claim_16 := by
  intro F _ _ k m hk hm C hbot htop
  have hdual_ne : delsarteDual C ≠ ⊥ := mt (delsarteDual_eq_bot_iff C).mp htop
  have h1 := singleton_bound C hbot
  have h2 := singleton_bound (delsarteDual C) hdual_ne
  rw [finrank_delsarteDual] at h2
  have hmax_pos : 0 < max k m := lt_of_lt_of_le hk (le_max_left k m)
  have hmin_mul : max k m * min k m = k * m := by
    by_cases h : k ≤ m
    · rw [max_eq_right h, min_eq_left h, mul_comm]
    · have h' : m ≤ k := Nat.le_of_not_ge h
      rw [max_eq_left h', min_eq_right h']
  have hdimC_le : Module.finrank F C ≤ k * m := by
    calc
      Module.finrank F C ≤ Module.finrank F (Matrix (Fin k) (Fin m) F) := Submodule.finrank_le C
      _ = k * m := finrank_matrix_fin F k m
  have hdC := minrk_le_min hbot
  have hdD := minrk_le_min hdual_ne
  have hdD1 := minrk_pos hdual_ne
  have hlow : max k m * (minrk (delsarteDual C) - 1) ≤ Module.finrank F C := by
    zify [hdimC_le, hdD, hdD1] at h2 ⊢
    nlinarith [hmin_mul]
  have hle : minrk (delsarteDual C) ≤ min k m - minrk C + 2 := by
    have hmul : max k m * (minrk (delsarteDual C) - 1) ≤ max k m * (min k m - minrk C + 1) :=
      hlow.trans h1
    have h3 := Nat.le_of_mul_le_mul_left hmul hmax_pos
    omega
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    right
    have heq' : max k m * (minrk (delsarteDual C) - 1) = max k m * (min k m - minrk C + 1) := by
      congr 1; omega
    exact le_antisymm h1 (heq' ▸ hlow)
  · intro hmrd
    have hdual_mrd := prove_claim_15 F k m hk hm C hmrd
    have hdimC : Module.finrank F C = max k m * (min k m - minrk C + 1) :=
      hmrd.resolve_left hbot
    have hdimD : Module.finrank F (delsarteDual C) = max k m * (min k m - minrk (delsarteDual C) + 1) :=
      hdual_mrd.resolve_left hdual_ne
    rw [finrank_delsarteDual, hdimC, ← hmin_mul] at hdimD
    have hsum : max k m * (min k m - minrk C + 1) + max k m * (min k m - minrk (delsarteDual C) + 1) =
        max k m * min k m := by
      have hle_km : max k m * (min k m - minrk C + 1) ≤ max k m * min k m := by
        rw [hmin_mul, ← hdimC]; exact hdimC_le
      omega
    rw [← mul_add] at hsum
    have hcancel := mul_left_cancel₀ (Nat.ne_of_gt hmax_pos) hsum
    omega

private theorem mrd_rankDist_eq_le {F : Type} [Field F] [Fintype F] {k m : ℕ}
    (hk : 0 < k) (hm : 0 < m) (hkm : k ≤ m)
    {C₁ C₂ : Submodule F (Matrix (Fin k) (Fin m) F)}
    (h1 : C₁ ≠ ⊥) (h2 : C₂ ≠ ⊥) (hm1 : IsMRD C₁) (hm2 : IsMRD C₂)
    (hmin : minrk C₁ = minrk C₂) :
    ∀ i : ℕ, rankDist C₁ i = rankDist C₂ i := by
  let d := minrk C₁
  have hd2_eq : minrk C₂ = d := hmin.symm
  have hd1 : 1 ≤ d := minrk_pos h1
  have hdk : d ≤ k := (minrk_le_min h1).trans (min_le_left k m)
  have hdim1 : Module.finrank F C₁ = m * (k - d + 1) := by
    have := hm1.resolve_left h1
    rwa [max_eq_right hkm, min_eq_left hkm] at this
  have hdim2 : Module.finrank F C₂ = m * (k - d + 1) := by
    have := hm2.resolve_left h2
    rwa [max_eq_right hkm, min_eq_left hkm, hd2_eq] at this
  by_cases hd_eq1 : d = 1
  · have htop1 : C₁ = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [finrank_matrix_fin, hdim1, hd_eq1]; zify [hk]; ring)
    have htop2 : C₂ = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [finrank_matrix_fin, hdim2, hd_eq1]; zify [hk]; ring)
    intro i; rw [htop1, htop2]
  · have hntop1 : C₁ ≠ ⊤ := by
      intro ht; rw [ht, finrank_top, finrank_matrix_fin] at hdim1
      have : k = k - d + 1 := Nat.eq_of_mul_eq_mul_left hm (by rw [mul_comm]; exact hdim1)
      omega
    have hntop2 : C₂ ≠ ⊤ := by
      intro ht; rw [ht, finrank_top, finrank_matrix_fin] at hdim2
      have : k = k - d + 1 := Nat.eq_of_mul_eq_mul_left hm (by rw [mul_comm]; exact hdim2)
      omega
    have hminD1 : minrk (delsarteDual C₁) = k - d + 2 := by
      have := (prove_claim_16 F k m hk hm C₁ h1 hntop1).2.mpr hm1
      rwa [min_eq_left hkm] at this
    have hminD2 : minrk (delsarteDual C₂) = k - d + 2 := by
      have := (prove_claim_16 F k m hk hm C₂ h2 hntop2).2.mpr hm2
      rwa [min_eq_left hkm, hd2_eq] at this
    have hcard_eq : Nat.card C₁ = Nat.card C₂ := by
      rw [natCard_submodule, natCard_submodule, hdim1, hdim2]
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi0 : i = 0
      · subst hi0; rw [rankDist_zero, rankDist_zero]
      · by_cases hid : i < d
        · rw [rankDist_eq_zero_of_lt_minrk (Nat.pos_of_ne_zero hi0) hid,
              rankDist_eq_zero_of_lt_minrk (Nat.pos_of_ne_zero hi0) (hd2_eq.symm ▸ hid)]
        · by_cases hik : i ≤ k
          · let ν := k - i
            have hν : ν ≤ k := Nat.sub_le k i
            have h12_1 := prove_claim_12 F k m hk hm C₁ ν hν
            have h12_2 := prove_claim_12 F k m hk hm C₂ ν hν
            have hrhs1 : ∑ j ∈ Finset.range (ν + 1),
                (rankDist (delsarteDual C₁) j : ℚ) *
                  qBinom (Fintype.card F) ((k : ℤ) - (j : ℤ)) ((ν : ℤ) - (j : ℤ)) =
                qBinom (Fintype.card F) (k : ℤ) (ν : ℤ) := by
              rw [Finset.sum_eq_single 0]
              · rw [rankDist_zero]; simp
              · intro j hj hj0
                rw [Finset.mem_range] at hj
                rw [rankDist_eq_zero_of_lt_minrk (Nat.pos_of_ne_zero hj0) (by rw [hminD1]; omega)]
                simp
              · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ ν)) h
            have hrhs2 : ∑ j ∈ Finset.range (ν + 1),
                (rankDist (delsarteDual C₂) j : ℚ) *
                  qBinom (Fintype.card F) ((k : ℤ) - (j : ℤ)) ((ν : ℤ) - (j : ℤ)) =
                qBinom (Fintype.card F) (k : ℤ) (ν : ℤ) := by
              rw [Finset.sum_eq_single 0]
              · rw [rankDist_zero]; simp
              · intro j hj hj0
                rw [Finset.mem_range] at hj
                rw [rankDist_eq_zero_of_lt_minrk (Nat.pos_of_ne_zero hj0) (by rw [hminD2]; omega)]
                simp
              · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ ν)) h
            rw [hrhs1] at h12_1
            rw [hrhs2, ← hcard_eq] at h12_2
            have heq_sum : ∑ r ∈ Finset.range (i + 1),
                (rankDist C₁ r : ℚ) * qBinom (Fintype.card F) ((k : ℤ) - (r : ℤ)) (ν : ℤ) =
                ∑ r ∈ Finset.range (i + 1),
                  (rankDist C₂ r : ℚ) * qBinom (Fintype.card F) ((k : ℤ) - (r : ℤ)) (ν : ℤ) := by
              have hrange : k - ν + 1 = i + 1 := by omega
              rw [hrange] at h12_1 h12_2
              exact h12_1.trans h12_2.symm
            rw [Finset.sum_range_succ, Finset.sum_range_succ] at heq_sum
            have hprefix : ∑ r ∈ Finset.range i,
                (rankDist C₁ r : ℚ) * qBinom (Fintype.card F) ((k : ℤ) - (r : ℤ)) (ν : ℤ) =
                ∑ r ∈ Finset.range i,
                  (rankDist C₂ r : ℚ) * qBinom (Fintype.card F) ((k : ℤ) - (r : ℤ)) (ν : ℤ) :=
              Finset.sum_congr rfl fun r hr => by rw [ih r (Finset.mem_range.mp hr)]
            rw [hprefix] at heq_sum
            have hdiag : qBinom (Fintype.card F) ((k : ℤ) - (i : ℤ)) (ν : ℤ) = 1 := by
              have hki : (k : ℤ) - (i : ℤ) = (ν : ℤ) := by omega
              rw [hki]
              have hsym := qBinom_symm (q := Fintype.card F) Fintype.one_lt_card ν 0 (Nat.zero_le ν)
              rw [Nat.sub_zero] at hsym
              rw [← hsym]
              unfold qBinom; simp
            rw [hdiag, mul_one, mul_one] at heq_sum
            have hlast : (rankDist C₁ i : ℚ) = (rankDist C₂ i : ℚ) := add_left_cancel heq_sum
            exact Nat.cast_injective hlast
          · rw [rankDist_eq_zero_of_gt C₁ (by omega), rankDist_eq_zero_of_gt C₂ (by omega)]

theorem prove_claim_17 : claim_17 := by
  intro F _ _ k m hk hm C₁ C₂ h1 h2 hm1 hm2 hmin i
  by_cases hkm : k ≤ m
  · exact mrd_rankDist_eq_le hk hm hkm h1 h2 hm1 hm2 hmin i
  · have hmk : m ≤ k := Nat.le_of_not_ge hkm
    rw [← rankDist_transposeCode C₁, ← rankDist_transposeCode C₂]
    exact mrd_rankDist_eq_le hm hk hmk
      ((transposeCode_eq_bot_iff C₁).not.mpr h1)
      ((transposeCode_eq_bot_iff C₂).not.mpr h2)
      ((isMRD_transposeCode C₁).mpr hm1)
      ((isMRD_transposeCode C₂).mpr hm2)
      (by rw [minrk_transposeCode, minrk_transposeCode, hmin]) i

private theorem anticode_bound_le {F : Type} [Field F] [Fintype F] {k m : ℕ}
    (hk : 0 < k) (hm : 0 < m) (hkm : k ≤ m)
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    Module.finrank F C ≤ m * maxrk C := by
  by_cases hD : maxrk C = k
  · rw [hD, mul_comm]
    calc
      Module.finrank F C ≤ Module.finrank F (Matrix (Fin k) (Fin m) F) := Submodule.finrank_le C
      _ = k * m := finrank_matrix_fin F k m
  · have hDk : maxrk C < k := lt_of_le_of_ne ((maxrk_le_min C).trans (min_le_left k m)) hD
    obtain ⟨D_code, hDne, hDmin, hDdim⟩ := (prove_claim_3 F k m hk hm).2 (maxrk C + 1) (by omega)
      (by rw [min_eq_left hkm]; omega)
    rw [max_eq_right hkm, min_eq_left hkm] at hDdim
    have hdisj : C ⊓ D_code = ⊥ := by
      rw [eq_bot_iff]
      intro M hM
      rw [Submodule.mem_inf] at hM
      rw [Submodule.mem_bot]
      by_contra hM0
      have h1 := rank_le_maxrk hM.1
      have h2 := minrk_le_rank hM.2 hM0
      omega
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq C D_code
    rw [hdisj, finrank_bot, add_zero, hDdim] at hsum
    have hle : Module.finrank F (C ⊔ D_code : Submodule F _) ≤ k * m := by
      calc
        Module.finrank F (C ⊔ D_code : Submodule F _)
            ≤ Module.finrank F (Matrix (Fin k) (Fin m) F) := Submodule.finrank_le _
        _ = k * m := finrank_matrix_fin F k m
    have hsub : k - (maxrk C + 1) + 1 = k - maxrk C := by omega
    rw [hsub] at hsum
    zify [hDk.le] at hsum hle ⊢
    nlinarith

private theorem exists_anticode_le {F : Type} [Field F] {k m D : ℕ}
    (hkm : k ≤ m) (hDk : D ≤ k) :
    ∃ C : Submodule F (Matrix (Fin k) (Fin m) F),
      maxrk C = D ∧ Module.finrank F C = m * D := by
  let U : Submodule F (Fin k → F) :=
    { carrier := { v | ∀ i : Fin k, D ≤ i.val → v i = 0 }
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {u v} hu hv i hi => by simp [hu i hi, hv i hi]
      smul_mem' := fun c {v} hv i hi => by simp [hv i hi] }
  have hU_dim : Module.finrank F U = D := by
    let e : U ≃ₗ[F] (Fin D → F) :=
      { toFun := fun v i => v.1 ⟨i.val, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun w => ⟨fun i => if hi : i.val < D then w ⟨i.val, hi⟩ else 0,
          fun i hi => by simp [show ¬ i.val < D by omega]⟩
        left_inv := fun v => by
          apply Subtype.ext; funext i
          by_cases hi : i.val < D
          · simp [hi]
          · simp [hi, v.2 i (by omega)]
        right_inv := fun w => by funext i; simp [i.isLt] }
    rw [e.finrank_eq, Module.finrank_fin_fun]
  let C := matSubspace m U
  refine ⟨C, ?_, by rw [finrank_matSubspace, hU_dim]⟩
  apply le_antisymm
  · rcases maxrk_mem C with ⟨M, hMC, hMrk⟩
    rw [← hMrk, rank_eq_finrank_colsp, ← hU_dim]
    exact Submodule.finrank_mono hMC
  · let M₀ : Matrix (Fin k) (Fin m) F :=
      Matrix.of fun i j => if i.val = j.val ∧ i.val < D then 1 else 0
    have hM₀_mem : M₀ ∈ C := by
      change colsp M₀ ≤ U
      rw [colsp, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      intro i hi
      simp [M₀, show ¬ i.val < D by omega]
    have hM₀_rk : Matrix.rank M₀ = D := by
      rw [rank_eq_finrank_colsp]
      have hcol_eq : colsp M₀ = U := by
        apply le_antisymm hM₀_mem
        intro v hv
        have hv_eq : v = ∑ i : Fin D, v ⟨i.val, by omega⟩ • (fun r : Fin k => M₀ r ⟨i.val, by omega⟩) := by
          funext r
          rw [Finset.sum_apply]
          by_cases hr : r.val < D
          · rw [Finset.sum_eq_single (⟨r.val, hr⟩ : Fin D)]
            · simp [M₀, hr]
            · intro i _ hi
              have hne : r.val ≠ i.val := fun h => hi (Fin.ext h.symm)
              simp [M₀, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [hv r (by omega)]
            symm
            refine Finset.sum_eq_zero fun i _ => ?_
            simp [M₀, hr]
        rw [hv_eq]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.val, by omega⟩, rfl⟩)
      rw [hcol_eq, hU_dim]
    rw [← hM₀_rk]
    exact rank_le_maxrk hM₀_mem

theorem prove_claim_18 : claim_18 := by
  intro F _ _ k m hk hm
  constructor
  · intro C
    by_cases hkm : k ≤ m
    · rw [max_eq_right hkm]; exact anticode_bound_le hk hm hkm C
    · have hmk : m ≤ k := Nat.le_of_not_ge hkm
      rw [max_eq_left hmk, ← finrank_transposeCode C, ← maxrk_transposeCode C]
      exact anticode_bound_le hm hk hmk (transposeCode C)
  · intro D hD
    by_cases hkm : k ≤ m
    · rw [min_eq_left hkm] at hD
      rw [max_eq_right hkm]
      exact exists_anticode_le hkm hD
    · have hmk : m ≤ k := Nat.le_of_not_ge hkm
      rw [min_eq_right hmk] at hD
      rw [max_eq_left hmk]
      obtain ⟨C, hmax, hdim⟩ := exists_anticode_le (F := F) hmk hD
      exact ⟨transposeCode C, by rw [maxrk_transposeCode, hmax], by rw [finrank_transposeCode, hdim]⟩

theorem prove_claim_19 : claim_19 := by
  intro F _ _ k m hk hm C hC
  have h1 := singleton_bound C hC
  have h2 := (prove_claim_18 F k m hk hm).1 (delsarteDual C)
  rw [finrank_delsarteDual] at h2
  have hmax_pos : 0 < max k m := lt_of_lt_of_le hk (le_max_left k m)
  have hmin_mul : max k m * min k m = k * m := by
    by_cases h : k ≤ m
    · rw [max_eq_right h, min_eq_left h, mul_comm]
    · have h' : m ≤ k := Nat.le_of_not_ge h
      rw [max_eq_left h', min_eq_right h']
  have hdimC_le : Module.finrank F C ≤ k * m := by
    calc
      Module.finrank F C ≤ Module.finrank F (Matrix (Fin k) (Fin m) F) := Submodule.finrank_le C
      _ = k * m := finrank_matrix_fin F k m
  have hdC := minrk_le_min hC
  have hmaxD := maxrk_le_min (delsarteDual C)
  zify [hdimC_le, hdC, hmaxD] at h1 h2 ⊢
  nlinarith [hmin_mul, hmax_pos]

theorem prove_claim_20 : claim_20 := by
  intro F _ _ k m hk hm C hC hmrd ℓ hℓ
  by_cases hkm : k ≤ m
  · rw [min_eq_left hkm] at hℓ
    obtain ⟨C₀, hC₀ne, hC₀min, hC₀dim, hC₀ranks⟩ :=
      exists_gabidulin_mrd_with_all_ranks (F := F) hk hkm (minrk_pos hC)
        ((minrk_le_min hC).trans (min_le_left k m))
    have hC₀mrd : IsMRD C₀ := Or.inr (by rw [max_eq_right hkm, min_eq_left hkm, hC₀min, hC₀dim])
    rw [prove_claim_17 F k m hk hm C C₀ hC hC₀ne hmrd hC₀mrd hC₀min.symm]
    exact hC₀ranks ℓ hℓ
  · have hmk : m ≤ k := Nat.le_of_not_ge hkm
    rw [min_eq_right hmk] at hℓ
    obtain ⟨C₀, hC₀ne, hC₀min, hC₀dim, hC₀ranks⟩ :=
      exists_gabidulin_mrd_with_all_ranks (F := F) hm hmk (minrk_pos hC)
        ((minrk_le_min hC).trans (min_le_right k m))
    have hC₀mrd : IsMRD C₀ := Or.inr (by rw [max_eq_right hmk, min_eq_left hmk, hC₀min, hC₀dim])
    rw [← rankDist_transposeCode C]
    rw [prove_claim_17 F m k hm hk (transposeCode C) C₀
      ((transposeCode_eq_bot_iff C).not.mpr hC) hC₀ne
      ((isMRD_transposeCode C).mpr hmrd) hC₀mrd
      (by rw [minrk_transposeCode, hC₀min])]
    exact hC₀ranks ℓ hℓ

private theorem exists_equiv_of_rank_eq {F : Type} [Field F] {k m : ℕ}
    {A N : Matrix (Fin k) (Fin m) F} (hrk : Matrix.rank A = Matrix.rank N) :
    ∃ (P : Matrix (Fin k) (Fin k) F) (Q : Matrix (Fin m) (Fin m) F),
      IsUnit P.det ∧ IsUnit Q.det ∧ N = P * A * Q := by
  -- Use two-sided linear equivalences on Fin m -> F and Fin k -> F
  let fA := A.mulVecLin
  let fN := N.mulVecLin
  have hrA : Module.finrank F (LinearMap.range fA) = Matrix.rank A := rfl
  have hrN : Module.finrank F (LinearMap.range fN) = Matrix.rank N := rfl
  have hker_eq : Module.finrank F (LinearMap.ker fA) = Module.finrank F (LinearMap.ker fN) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker fA
    have h2 := LinearMap.finrank_range_add_finrank_ker fN
    rw [hrA] at h1; rw [hrN, ← hrk] at h2; omega
  obtain ⟨K_A, hK_A⟩ := Submodule.exists_isCompl (LinearMap.ker fA)
  obtain ⟨K_N, hK_N⟩ := Submodule.exists_isCompl (LinearMap.ker fN)
  have hKA_dim : Module.finrank F K_A = Matrix.rank A := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker fA) K_A
    rw [hK_A.sup_eq_top, hK_A.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun] at h
    have hrn := LinearMap.finrank_range_add_finrank_ker fA
    rw [hrA, Module.finrank_fin_fun] at hrn
    omega
  have hKN_dim : Module.finrank F K_N = Matrix.rank A := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker fN) K_N
    rw [hK_N.sup_eq_top, hK_N.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun] at h
    have hrn := LinearMap.finrank_range_add_finrank_ker fN
    rw [hrN, ← hrk, Module.finrank_fin_fun] at hrn
    omega
  let e_ker : LinearMap.ker fN ≃ₗ[F] LinearMap.ker fA :=
    LinearEquiv.ofFinrankEq _ _ hker_eq.symm
  let e_comp : K_N ≃ₗ[F] K_A :=
    LinearEquiv.ofFinrankEq _ _ (hKN_dim.trans hKA_dim.symm)
  let splitN : (LinearMap.ker fN × K_N) ≃ₗ[F] (Fin m → F) :=
    Submodule.prodEquivOfIsCompl (LinearMap.ker fN) K_N hK_N
  let splitA : (LinearMap.ker fA × K_A) ≃ₗ[F] (Fin m → F) :=
    Submodule.prodEquivOfIsCompl (LinearMap.ker fA) K_A hK_A
  let eQ : (Fin m → F) ≃ₗ[F] (Fin m → F) :=
    splitN.symm.trans ((e_ker.prodCongr e_comp).trans splitA)
  -- Now map range fA to range fN matching fA (e_comp x) |-> fN x
  have hKA_inj : Function.Injective (fA.domRestrict K_A) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, hx⟩ h0
    apply Subtype.ext
    have hxker : x ∈ LinearMap.ker fA := h0
    have hinf : x ∈ LinearMap.ker fA ⊓ K_A := ⟨hxker, hx⟩
    rw [hK_A.inf_eq_bot, Submodule.mem_bot] at hinf
    exact hinf
  have hKA_surj : Function.Surjective (fA.rangeRestrict.comp K_A.subtype) := by
    rintro ⟨y, ⟨x, rfl⟩⟩
    obtain ⟨⟨u, v⟩, huv⟩ := splitA.surjective x
    refine ⟨v, Subtype.ext ?_⟩
    change fA v.1 = fA x
    rw [← huv]
    change fA v.1 = fA (u.1 + v.1)
    rw [map_add, LinearMap.mem_ker.mp u.2, zero_add]
  let isoA : K_A ≃ₗ[F] LinearMap.range fA :=
    LinearEquiv.ofBijective (fA.rangeRestrict.comp K_A.subtype)
      ⟨fun x y h => hKA_inj (congrArg Subtype.val h), hKA_surj⟩
  have hKN_inj : Function.Injective (fN.domRestrict K_N) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, hx⟩ h0
    apply Subtype.ext
    have hinf : x ∈ LinearMap.ker fN ⊓ K_N := ⟨h0, hx⟩
    rw [hK_N.inf_eq_bot, Submodule.mem_bot] at hinf
    exact hinf
  have hKN_surj : Function.Surjective (fN.rangeRestrict.comp K_N.subtype) := by
    rintro ⟨y, ⟨x, rfl⟩⟩
    obtain ⟨⟨u, v⟩, huv⟩ := splitN.surjective x
    refine ⟨v, Subtype.ext ?_⟩
    change fN v.1 = fN x
    rw [← huv]
    change fN v.1 = fN (u.1 + v.1)
    rw [map_add, LinearMap.mem_ker.mp u.2, zero_add]
  let isoN : K_N ≃ₗ[F] LinearMap.range fN :=
    LinearEquiv.ofBijective (fN.rangeRestrict.comp K_N.subtype)
      ⟨fun x y h => hKN_inj (congrArg Subtype.val h), hKN_surj⟩
  obtain ⟨R_A, hR_A⟩ := Submodule.exists_isCompl (LinearMap.range fA)
  obtain ⟨R_N, hR_N⟩ := Submodule.exists_isCompl (LinearMap.range fN)
  have hR_eq : Module.finrank F R_A = Module.finrank F R_N := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range fA) R_A
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range fN) R_N
    rw [hR_A.sup_eq_top, hR_A.inf_eq_bot, finrank_top, finrank_bot, add_zero, hrA] at h1
    rw [hR_N.sup_eq_top, hR_N.inf_eq_bot, finrank_top, finrank_bot, add_zero, hrN, ← hrk] at h2
    omega
  let e_range : LinearMap.range fA ≃ₗ[F] LinearMap.range fN :=
    isoA.symm.trans (e_comp.symm.trans isoN)
  let e_rem : R_A ≃ₗ[F] R_N := LinearEquiv.ofFinrankEq _ _ hR_eq
  let splitRA : (LinearMap.range fA × R_A) ≃ₗ[F] (Fin k → F) :=
    Submodule.prodEquivOfIsCompl (LinearMap.range fA) R_A hR_A
  let splitRN : (LinearMap.range fN × R_N) ≃ₗ[F] (Fin k → F) :=
    Submodule.prodEquivOfIsCompl (LinearMap.range fN) R_N hR_N
  let eP : (Fin k → F) ≃ₗ[F] (Fin k → F) :=
    splitRA.symm.trans ((e_range.prodCongr e_rem).trans splitRN)
  have hcomp : ∀ x : Fin m → F, eP (fA (eQ x)) = fN x := by
    intro x
    obtain ⟨⟨u, v⟩, rfl⟩ := splitN.surjective x
    have heQ : eQ (splitN (u, v)) = (e_ker u).1 + (e_comp v).1 := by
      dsimp only [eQ]
      rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply,
        LinearEquiv.prodCongr_apply]
      rfl
    rw [heQ, map_add, LinearMap.mem_ker.mp (e_ker u).2, zero_add]
    have hfA_eq : fA (e_comp v).1 = splitRA (isoA (e_comp v), 0) := by
      change fA (e_comp v).1 = (isoA (e_comp v)).1 + 0
      rw [add_zero]; rfl
    rw [hfA_eq]
    have heP : eP (splitRA (isoA (e_comp v), 0)) = (e_range (isoA (e_comp v))).1 := by
      dsimp only [eP]
      rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply,
        LinearEquiv.prodCongr_apply]
      change (e_range (isoA (e_comp v))).1 + (e_rem 0).1 = _
      rw [map_zero, ZeroMemClass.coe_zero, add_zero]
    rw [heP]
    have her : e_range (isoA (e_comp v)) = isoN v := by
      dsimp only [e_range]
      rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply,
        LinearEquiv.symm_apply_apply]
    rw [her]
    change fN v.1 = fN (u.1 + v.1)
    rw [map_add, LinearMap.mem_ker.mp u.2, zero_add]
  let P : Matrix (Fin k) (Fin k) F := LinearMap.toMatrix' eP.toLinearMap
  let Q : Matrix (Fin m) (Fin m) F := LinearMap.toMatrix' eQ.toLinearMap
  have hP_unit : IsUnit P.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    refine ⟨⟨P, LinearMap.toMatrix' eP.symm.toLinearMap, ?_, ?_⟩, rfl⟩
    · rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
    · rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  have hQ_unit : IsUnit Q.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    refine ⟨⟨Q, LinearMap.toMatrix' eQ.symm.toLinearMap, ?_, ?_⟩, rfl⟩
    · rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
    · rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  have hPAQ : N = P * A * Q := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro x
    change N *ᵥ x = (P * A * Q) *ᵥ x
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hP_mv : ∀ y, P *ᵥ y = eP y := fun y => by
      change (Matrix.toLin' (LinearMap.toMatrix' eP.toLinearMap)) y = eP y
      rw [Matrix.toLin'_toMatrix']; rfl
    have hQ_mv : ∀ y, Q *ᵥ y = eQ y := fun y => by
      change (Matrix.toLin' (LinearMap.toMatrix' eQ.toLinearMap)) y = eQ y
      rw [Matrix.toLin'_toMatrix']; rfl
    rw [hP_mv, hQ_mv]
    exact (hcomp x).symm
  exact ⟨P, Q, hP_unit, hQ_unit, hPAQ⟩

private theorem rank_mul_of_isUnit_det {F : Type} [Field F] {k m : ℕ}
    {P : Matrix (Fin k) (Fin k) F} {Q : Matrix (Fin m) (Fin m) F}
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) (M : Matrix (Fin k) (Fin m) F) :
    Matrix.rank (P * M * Q) = Matrix.rank M := by
  obtain ⟨uP, huP⟩ := (Matrix.isUnit_iff_isUnit_det P).mpr hP
  obtain ⟨uQ, huQ⟩ := (Matrix.isUnit_iff_isUnit_det Q).mpr hQ
  have h1 : Matrix.rank (P * M * Q) ≤ Matrix.rank M := by
    calc
      Matrix.rank (P * M * Q) ≤ Matrix.rank (P * M) := Matrix.rank_mul_le_left _ _
      _ ≤ Matrix.rank M := Matrix.rank_mul_le_right _ _
  have h2 : Matrix.rank M ≤ Matrix.rank (P * M * Q) := by
    have hM : M = (uP⁻¹ : Matrix (Fin k) (Fin k) F) * (P * M * Q) * (uQ⁻¹ : Matrix (Fin m) (Fin m) F) := by
      rw [← huP, ← huQ]
      simp [Matrix.mul_assoc]
    conv_lhs => rw [hM]
    calc
      Matrix.rank ((uP⁻¹ : Matrix (Fin k) (Fin k) F) * (P * M * Q) * (uQ⁻¹ : Matrix (Fin m) (Fin m) F))
          ≤ Matrix.rank ((uP⁻¹ : Matrix (Fin k) (Fin k) F) * (P * M * Q)) := Matrix.rank_mul_le_left _ _
      _ ≤ Matrix.rank (P * M * Q) := Matrix.rank_mul_le_right _ _
  exact le_antisymm h1 h2

theorem prove_claim_21 : claim_21 := by
  intro F _ _ k m hk hm D hD C hCdim
  have hmax_pos : 0 < max k m := lt_of_lt_of_le hk (le_max_left k m)
  constructor
  · intro hopt D_code hDne _ hDmin
    have hCmax : maxrk C = D := by
      unfold IsOptimalAnticode at hopt
      rw [hCdim] at hopt
      exact (mul_left_cancel₀ (Nat.ne_of_gt hmax_pos) hopt).symm
    rw [eq_bot_iff]
    intro M hM
    rw [Submodule.mem_inf] at hM
    rw [Submodule.mem_bot]
    by_contra hM0
    have h1 := rank_le_maxrk hM.1
    have h2 := minrk_le_rank hM.2 hM0
    omega
  · intro hall
    unfold IsOptimalAnticode
    by_contra hne
    have hle := (prove_claim_18 F k m hk hm).1 C
    rw [hCdim] at hle hne
    have hDle : D ≤ maxrk C := Nat.le_of_mul_le_mul_left hle hmax_pos
    have hDlt : D < maxrk C := by
      by_contra hge
      exact hne (by congr 1; omega)
    let s := maxrk C
    obtain ⟨N, hNC, hNrk⟩ := maxrk_mem C
    have hs_le : s ≤ min k m := maxrk_le_min C
    obtain ⟨D', hD'ne, hD'min, hD'dim⟩ := (prove_claim_3 F k m hk hm).2 (D + 1) (by omega) hD
    have hD'mrd : IsMRD D' := Or.inr (by rw [hD'min, hD'dim])
    have hpos := prove_claim_20 F k m hk hm D' hD'ne hD'mrd (s - (D + 1)) (by omega)
    rw [hD'min, Nat.add_sub_cancel' (by omega : D + 1 ≤ s)] at hpos
    obtain ⟨A, hAD', hArk⟩ := (rankDist_pos_iff D' s).mp hpos
    obtain ⟨P, Q, hP, hQ, hPAQ⟩ := exists_equiv_of_rank_eq (hArk.trans hNrk.symm)
    obtain ⟨uP, huP⟩ := (Matrix.isUnit_iff_isUnit_det P).mpr hP
    obtain ⟨uQ, huQ⟩ := (Matrix.isUnit_iff_isUnit_det Q).mpr hQ
    let mulEquiv : Matrix (Fin k) (Fin m) F ≃ₗ[F] Matrix (Fin k) (Fin m) F :=
      { toFun := fun M => P * M * Q
        map_add' := fun M₁ M₂ => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c M => by simp [Matrix.mul_smul, Matrix.smul_mul]
        invFun := fun M => (uP⁻¹ : Matrix (Fin k) (Fin k) F) * M * (uQ⁻¹ : Matrix (Fin m) (Fin m) F)
        left_inv := fun M => by rw [← huP, ← huQ]; simp [Matrix.mul_assoc]
        right_inv := fun M => by rw [← huP, ← huQ]; simp [Matrix.mul_assoc] }
    let D_code := Submodule.map mulEquiv.toLinearMap D'
    have hD_dim : Module.finrank F D_code = max k m * (min k m - (D + 1) + 1) := by
      rw [LinearEquiv.finrank_map_eq, hD'dim]
    have hD_ne : D_code ≠ ⊥ := by
      intro h0
      rw [h0, finrank_bot] at hD_dim
      have : 0 < max k m * (min k m - (D + 1) + 1) := Nat.mul_pos hmax_pos (by omega)
      omega
    have hD_min : minrk D_code = D + 1 := by
      rw [← hD'min]
      unfold minrk
      congr 1
      ext r
      constructor
      · rintro ⟨M, ⟨M₀, hM₀, rfl⟩, rfl, hpos'⟩
        change 0 < (P * M₀ * Q).rank at hpos'
        have hr := rank_mul_of_isUnit_det hP hQ M₀
        exact ⟨M₀, hM₀, hr.symm, hpos'⟩
      · rintro ⟨M₀, hM₀, rfl, hpos'⟩
        exact ⟨P * M₀ * Q, ⟨M₀, hM₀, rfl⟩, rank_mul_of_isUnit_det hP hQ M₀, hpos'⟩
    have hD_mrd : IsMRD D_code := Or.inr (by rw [hD_min, hD_dim])
    have hinf := hall D_code hD_ne hD_mrd hD_min
    have hN_mem : N ∈ C ⊓ D_code := ⟨hNC, ⟨A, hAD', hPAQ.symm⟩⟩
    rw [hinf, Submodule.mem_bot] at hN_mem
    have hN0 : Matrix.rank N = 0 := (matrix_rank_eq_zero_iff N).mpr hN_mem
    omega

private theorem dualanticode_le {F : Type} [Field F] [Fintype F] {k m : ℕ}
    (hk : 0 < k) (hm : 0 < m) (hkm : k ≤ m)
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) (hC : IsOptimalAnticode C) :
    IsOptimalAnticode (delsarteDual C) := by
  let D := maxrk C
  have hDk : D ≤ k := (maxrk_le_min C).trans (min_le_left k m)
  have hCdim : Module.finrank F C = m * D := by
    unfold IsOptimalAnticode at hC; rwa [max_eq_right hkm] at hC
  by_cases hDeq : D = k
  · have hCtop : C = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [finrank_matrix_fin, hCdim, hDeq, mul_comm])
    rw [hCtop, (delsarteDual_eq_bot_iff ⊤).mpr rfl]
    unfold IsOptimalAnticode
    have hmax0 : maxrk (⊥ : Submodule F (Matrix (Fin k) (Fin m) F)) = 0 := by
      rcases maxrk_mem (⊥ : Submodule F (Matrix (Fin k) (Fin m) F)) with ⟨M, hM, hMrk⟩
      rw [Submodule.mem_bot] at hM; subst hM
      rw [← hMrk, (matrix_rank_eq_zero_iff (0 : Matrix (Fin k) (Fin m) F)).mpr rfl]
    rw [finrank_bot, hmax0, mul_zero]
  · have hDlt : D + 1 ≤ k := by omega
    have hDual_dim : Module.finrank F (delsarteDual C) = m * (k - D) := by
      rw [finrank_delsarteDual, hCdim]
      zify [hDk, show m * D ≤ k * m by nlinarith]
      ring
    by_cases hD0 : D = 0
    · have hCbot : C = ⊥ := Submodule.finrank_eq_zero.mp (by rw [hCdim, hD0, mul_zero])
      rw [hCbot, (delsarteDual_eq_top_iff ⊥).mpr rfl]
      unfold IsOptimalAnticode
      have hmax_top : maxrk (⊤ : Submodule F (Matrix (Fin k) (Fin m) F)) = k := by
        apply le_antisymm ((maxrk_le_min ⊤).trans (min_le_left k m))
        obtain ⟨C', hmax', _⟩ := exists_anticode_le (F := F) hkm (le_refl k)
        rcases maxrk_mem C' with ⟨M, _, hMrk⟩
        calc
          k = maxrk C' := hmax'.symm
          _ = Matrix.rank M := hMrk.symm
          _ ≤ maxrk (⊤ : Submodule F (Matrix (Fin k) (Fin m) F)) := rank_le_maxrk Submodule.mem_top
      have htop_dim : Module.finrank F (⊤ : Submodule F (Matrix (Fin k) (Fin m) F)) = k * m := by
        rw [finrank_top, finrank_matrix_fin]
      rw [htop_dim, max_eq_right hkm, hmax_top, mul_comm]
    · have hDpos : 1 ≤ D := Nat.pos_of_ne_zero hD0
      rw [prove_claim_21 F k m hk hm (k - D) (by rw [min_eq_left hkm]; omega)
        (delsarteDual C) (by rw [max_eq_right hkm, hDual_dim])]
      intro D_code hDne hDmrd hDmin
      have hDdim : Module.finrank F D_code = m * D := by
        have h1 := hDmrd.resolve_left hDne
        rw [max_eq_right hkm, min_eq_left hkm, hDmin] at h1
        have hsub : k - (k - D + 1) + 1 = D := by omega
        rwa [hsub] at h1
      have hDntop : D_code ≠ ⊤ := by
        intro ht; rw [ht, finrank_top, finrank_matrix_fin, mul_comm k m] at hDdim
        exact hDeq (Nat.eq_of_mul_eq_mul_left hm hDdim).symm
      have hDdual_ne : delsarteDual D_code ≠ ⊥ := mt (delsarteDual_eq_bot_iff D_code).mp hDntop
      have hDdual_mrd : IsMRD (delsarteDual D_code) := prove_claim_15 F k m hk hm D_code hDmrd
      have hDdual_min : minrk (delsarteDual D_code) = D + 1 := by
        have := (prove_claim_16 F k m hk hm D_code hDne hDntop).2.mpr hDmrd
        rw [min_eq_left hkm, hDmin] at this
        omega
      have hC_inter : C ⊓ delsarteDual D_code = ⊥ :=
        (prove_claim_21 F k m hk hm D (by rw [min_eq_left hkm]; exact hDlt)
          C (by rw [max_eq_right hkm, hCdim])).mp hC (delsarteDual D_code) hDdual_ne hDdual_mrd hDdual_min
      have hsup_top : C ⊔ delsarteDual D_code = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq C (delsarteDual D_code)
        rw [hC_inter, finrank_bot, add_zero, hCdim, finrank_delsarteDual, hDdim] at hsum
        rw [finrank_matrix_fin]
        have hle : m * D ≤ k * m := by nlinarith
        omega
      have hdual_sup := (prove_claim_1 F k m hk hm C (delsarteDual D_code)).2.2.2
      rw [hsup_top, delsarteDual_delsarteDual, (delsarteDual_eq_bot_iff ⊤).mpr rfl] at hdual_sup
      exact hdual_sup.symm

theorem prove_claim_22 : claim_22 := by
  intro F _ _ k m hk hm C hC
  by_cases hkm : k ≤ m
  · exact dualanticode_le hk hm hkm C hC
  · have hmk : m ≤ k := Nat.le_of_not_ge hkm
    rw [← isOptimalAnticode_transposeCode, ← delsarteDual_transposeCode]
    exact dualanticode_le hm hk hmk (transposeCode C) ((isOptimalAnticode_transposeCode C).mpr hC)

theorem prove_claim_23 : claim_23 := by
  intro F _ _ k m hk hm C
  have h1 := (prove_claim_18 F k m hk hm).1 C
  have h2 := (prove_claim_18 F k m hk hm).1 (delsarteDual C)
  rw [finrank_delsarteDual] at h2
  have hmax_pos : 0 < max k m := lt_of_lt_of_le hk (le_max_left k m)
  have hmin_mul : max k m * min k m = k * m := by
    by_cases h : k ≤ m
    · rw [max_eq_right h, min_eq_left h, mul_comm]
    · have h' : m ≤ k := Nat.le_of_not_ge h
      rw [max_eq_left h', min_eq_right h']
  have hdimC_le : Module.finrank F C ≤ k * m := by
    calc
      Module.finrank F C ≤ Module.finrank F (Matrix (Fin k) (Fin m) F) := Submodule.finrank_le C
      _ = k * m := finrank_matrix_fin F k m
  have hmaxD := maxrk_le_min (delsarteDual C)
  have hlow : max k m * (min k m - maxrk (delsarteDual C)) ≤ Module.finrank F C := by
    zify [hdimC_le, hmaxD] at h2 ⊢
    nlinarith [hmin_mul]
  have hle : min k m - maxrk (delsarteDual C) ≤ maxrk C :=
    Nat.le_of_mul_le_mul_left (hlow.trans h1) hmax_pos
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    unfold IsOptimalAnticode
    rw [heq] at h1 ⊢
    exact le_antisymm h1 hlow
  · intro hopt
    have hoptD := prove_claim_22 F k m hk hm C hopt
    unfold IsOptimalAnticode at hopt hoptD
    rw [finrank_delsarteDual, hopt, ← hmin_mul] at hoptD
    have hsum : max k m * maxrk C + max k m * maxrk (delsarteDual C) = max k m * min k m := by
      have hle_km : max k m * maxrk C ≤ max k m * min k m := by
        rw [hmin_mul, ← hopt]; exact hdimC_le
      omega
    rw [← mul_add] at hsum
    have hcancel := mul_left_cancel₀ (Nat.ne_of_gt hmax_pos) hsum
    omega


/-! Layer 5: Matrices with given rank and h-trace, Example 63 (Table 1) refutation,
    and Appendix A explicit formulas (Lemma 59, Theorem 62, Example 63, Theorem 64, Theorem 65). -/

theorem prove_claim_24 : claim_24 := by
  intro F _ _ k m r hk hkm hrk
  classical
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hcard_nMat : nMat F k m r 0 = Nat.card { M : Matrix (Fin k) (Fin m) F // Matrix.rank M = r } := by
    unfold nMat
    refine Nat.card_congr
      { toFun := fun ⟨M, hM, _⟩ => ⟨M, hM⟩
        invFun := fun ⟨M, hM⟩ => ⟨M, hM, Or.inl rfl⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcard_nMat]
  let rowSpace : Matrix (Fin k) (Fin m) F → Submodule F (Fin m → F) :=
    fun M => Submodule.span F (Set.range M.row)
  letI : Fintype { M : Matrix (Fin k) (Fin m) F // Matrix.rank M = r } := Fintype.ofFinite _
  letI : Fintype { U : Submodule F (Fin m → F) // Module.finrank F U = r } := Fintype.ofFinite _
  let f : { M : Matrix (Fin k) (Fin m) F // Matrix.rank M = r } →
      { U : Submodule F (Fin m → F) // Module.finrank F U = r } :=
    fun M => ⟨rowSpace M.1, by rw [← Matrix.rank_eq_finrank_span_row, M.2]⟩
  have hfib : ∀ U : { U : Submodule F (Fin m → F) // Module.finrank F U = r },
      Nat.card { M : Matrix (Fin k) (Fin m) F // rowSpace M = U.1 } =
        ∏ i : Fin r, (q ^ k - q ^ i.val) := by
    intro U
    have hcard_li := card_linearIndependent (K := F) (V := Fin k → F) (k := r)
      (by rw [Module.finrank_fin_fun]; exact hrk)
    rw [Module.finrank_fin_fun] at hcard_li
    rw [← hcard_li]
    let b : Module.Basis (Fin r) F U.1 :=
      (Module.finBasis F U.1).reindex
        (Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_fin, U.2]))
    -- Bijection between matrices with rowSpace = U and r linearly independent vectors in F^k
    refine Nat.card_congr
      { toFun := fun ⟨M, hMU⟩ =>
          let rowU : Fin k → U.1 := fun i => ⟨M.row i, by rw [← hMU]; exact Submodule.subset_span ⟨i, rfl⟩⟩
          ⟨fun t i => b.repr (rowU i) t, by
            rw [Fintype.linearIndependent_iff]
            intro g hg
            have hspan_U : ∀ (u : Fin m → F) (hu : u ∈ U.1),
                ∑ t : Fin r, g t * b.repr ⟨u, hu⟩ t = 0 := by
              intro u hu
              have hu' : u ∈ rowSpace M := hMU.symm ▸ hu
              rw [Submodule.mem_span_range_iff_exists_fun] at hu'
              rcases hu' with ⟨c, hc⟩
              have hrepr : b.repr ⟨u, hu⟩ = ∑ i : Fin k, c i • b.repr (rowU i) := by
                have hu_sum : (⟨u, hu⟩ : U.1) = ∑ i : Fin k, c i • rowU i := by
                  apply Subtype.ext
                  rw [Submodule.coe_sum]
                  simp only [SetLike.val_smul, rowU]
                  exact hc.symm
                rw [hu_sum, map_sum]
                refine Finset.sum_congr rfl fun i _ => map_smul _ _ _
              have hrepr_apply : ∀ t : Fin r, b.repr ⟨u, hu⟩ t = ∑ i : Fin k, c i * b.repr (rowU i) t := fun t => by
                rw [hrepr]
                change (Finsupp.lapply (R := F) t) (∑ i : Fin k, c i • b.repr (rowU i)) = _
                rw [map_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [map_smul]; rfl
              simp_rw [hrepr_apply, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun i _ => ?_
              have hgi : ∑ t : Fin r, g t * b.repr (rowU i) t = 0 := by
                have := congrFun hg i
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
                exact this
              calc
                ∑ t : Fin r, g t * (c i * b.repr (rowU i) t)
                    = c i * ∑ t : Fin r, g t * b.repr (rowU i) t := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
                _ = 0 := by rw [hgi, mul_zero]
            intro t₀
            have ht₀ := hspan_U (b t₀).1 (b t₀).2
            rw [Finset.sum_eq_single t₀] at ht₀
            · simpa [b.repr_self] using ht₀
            · intro t _ ht
              simp [b.repr_self, Finsupp.single_apply, ht]
            · intro h; exact absurd (Finset.mem_univ t₀) h⟩
        invFun := fun ⟨A, hA⟩ =>
          ⟨Matrix.of fun i j => ∑ t : Fin r, A t i * (b t).1 j, by
            have hle : rowSpace (Matrix.of fun i j => ∑ t : Fin r, A t i * (b t).1 j) ≤ U.1 := by
              rw [Submodule.span_le]
              rintro _ ⟨i, rfl⟩
              have hrow_eq : (Matrix.of fun i j => ∑ t : Fin r, A t i * (b t).1 j).row i =
                  ∑ t : Fin r, A t i • (b t).1 := by
                funext j; simp [Matrix.row, Finset.sum_apply]
              rw [hrow_eq]
              exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (b t).2
            apply Submodule.eq_of_le_of_finrank_eq hle
            rw [U.2]
            -- Since A has r linearly independent rows in F^k, the matrix A^T has rank r,
            -- so every basis vector (b t).1 lies in the row space
            let eA : (Fin k → F) →ₗ[F] (Fin r → F) :=
              { toFun := fun c t => ∑ i : Fin k, c i * A t i
                map_add' := fun c₁ c₂ => by funext t; simp [add_mul, Finset.sum_add_distrib]
                map_smul' := fun s c => by funext t; simp [mul_assoc, Finset.mul_sum] }
            have heA_surj : Function.Surjective eA := by
              -- ker (eA^T) = 0 since A is linearly independent, so finrank range eA = r
              have hrank : Module.finrank F (LinearMap.range eA) = r := by
                let M_A : Matrix (Fin r) (Fin k) F := Matrix.of fun t i => A t i
                have hMrk : Matrix.rank M_A = r := by
                  have hrowA : M_A.row = A := rfl
                  rw [Matrix.rank_eq_finrank_span_row, hrowA, finrank_span_eq_card hA, Fintype.card_fin]
                have hrange_eq : LinearMap.range eA = LinearMap.range M_A.mulVecLin := by
                  ext y
                  simp only [LinearMap.mem_range, eA, LinearMap.coe_mk, AddHom.coe_mk]
                  constructor
                  · rintro ⟨c, rfl⟩
                    refine ⟨c, ?_⟩
                    funext t; simp [M_A, Matrix.mulVec, dotProduct, mul_comm]
                  · rintro ⟨c, rfl⟩
                    refine ⟨c, ?_⟩
                    funext t; simp [M_A, Matrix.mulVec, dotProduct, mul_comm]
                rw [hrange_eq]; exact hMrk
              have htop : LinearMap.range eA = ⊤ :=
                Submodule.eq_top_of_finrank_eq (by rw [hrank, Module.finrank_fin_fun])
              intro y
              have hy : y ∈ LinearMap.range eA := htop ▸ Submodule.mem_top
              exact hy
            have hge : U.1 ≤ rowSpace (Matrix.of fun i j => ∑ t : Fin r, A t i * (b t).1 j) := by
              intro u hu
              have hu_eq : u = ∑ t : Fin r, b.repr ⟨u, hu⟩ t • (b t).1 := by
                have h := congrArg Subtype.val (b.sum_repr ⟨u, hu⟩)
                rw [Submodule.coe_sum] at h
                simp only [SetLike.val_smul] at h
                exact h.symm
              obtain ⟨c, hc⟩ := heA_surj (fun t => b.repr ⟨u, hu⟩ t)
              have hu_comb : u = ∑ i : Fin k, c i • (Matrix.of fun i j => ∑ t : Fin r, A t i * (b t).1 j).row i := by
                rw [hu_eq]
                funext j
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row, Matrix.of_apply]
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun t _ => ?_
                have hct : ∑ i : Fin k, c i * A t i = b.repr ⟨u, hu⟩ t := congrFun hc t
                rw [← hct, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => by ring
              rw [hu_comb]
              exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
            rw [le_antisymm hle hge, U.2]⟩
        left_inv := fun ⟨M, hMU⟩ => by
          apply Subtype.ext; ext i j
          have h := congrArg (fun v : U.1 => v.1 j) (b.sum_repr ⟨M.row i, by rw [← hMU]; exact Submodule.subset_span ⟨i, rfl⟩⟩)
          rw [Submodule.coe_sum] at h
          simp only [SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
          exact h
        right_inv := fun ⟨A, hA⟩ => by
          apply Subtype.ext; funext t i
          dsimp only
          have hrow : ∀ hmem, (⟨(Matrix.of fun i j => ∑ s : Fin r, A s i * (b s).1 j).row i, hmem⟩ : U.1) =
              ∑ s : Fin r, A s i • b s := fun _ => by
            apply Subtype.ext; rw [Submodule.coe_sum]; funext j; simp [Matrix.row, Finset.sum_apply]
          rw [hrow, map_sum]
          change (Finsupp.lapply (R := F) t) (∑ s : Fin r, b.repr (A s i • b s)) = A t i
          rw [map_sum, Finset.sum_eq_single t]
          · rw [map_smul, b.repr_self, map_smul]; simp
          · intro s _ hs
            rw [map_smul, b.repr_self, map_smul]
            simp [Finsupp.lapply_apply, Finsupp.single_apply, hs]
          · intro h'; exact absurd (Finset.mem_univ t) h' }
  have hcount : Nat.card { M : Matrix (Fin k) (Fin m) F // Matrix.rank M = r } =
      Nat.card { U : Submodule F (Fin m → F) // Module.finrank F U = r } *
        ∏ i : Fin r, (q ^ k - q ^ i.val) := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Finset.card_univ, hsum]
    have hterm : ∀ U : { U : Submodule F (Fin m → F) // Module.finrank F U = r },
        (Finset.univ.filter fun M => f M = U).card = ∏ i : Fin r, (q ^ k - q ^ i.val) := by
      intro U
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← hfib U]
      refine Nat.card_congr
        { toFun := fun ⟨⟨M, _⟩, hM⟩ => ⟨M, congrArg Subtype.val hM⟩
          invFun := fun ⟨M, hM⟩ =>
            ⟨⟨M, by rw [Matrix.rank_eq_finrank_span_row, show Submodule.span F (Set.range M.row) = U.1 from hM, U.2]⟩,
             Subtype.ext hM⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hcount, Nat.cast_mul]
  have hsub_card := card_subspaces_eq_qBinom (F := F) (V := Fin m → F) r
  rw [Module.finrank_fin_fun] at hsub_card
  rw [hsub_card]
  congr 1
  rw [Fin.prod_univ_eq_prod_range (fun i => q ^ k - q ^ i) r]
  push_cast
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) (by omega))]
  push_cast; rfl

private theorem hTrace_code_props {F : Type} [Field F] [Fintype F]
    {k m h : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hh1 : 1 ≤ h) (hhk : h ≤ k) :
    let Mh : Matrix (Fin k) (Fin m) F :=
      Matrix.of fun i j => if i.val = j.val ∧ i.val < h then 1 else 0
    let C : Submodule F (Matrix (Fin k) (Fin m) F) := Submodule.span F {Mh}
    Nat.card C = Fintype.card F ∧
    rankDist C 0 = 1 ∧
    rankDist C h = Fintype.card F - 1 ∧
    (∀ i : ℕ, i ≠ 0 → i ≠ h → rankDist C i = 0) ∧
    (∀ r : ℕ, nMat F k m r h = rankDist (delsarteDual C) r) := by
  classical
  intro Mh C
  have hMh_ne : Mh ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨0, by omega⟩
    simp [Mh, show 0 < h by omega] at this
  have hC_dim : Module.finrank F C = 1 := finrank_span_singleton hMh_ne
  have hC_card : Nat.card C = Fintype.card F := by
    rw [natCard_submodule, hC_dim, pow_one]
  have hMh_rk : Matrix.rank Mh = h := by
    rw [rank_eq_finrank_colsp]
    let U : Submodule F (Fin k → F) :=
      { carrier := { v | ∀ i : Fin k, h ≤ i.val → v i = 0 }
        zero_mem' := fun _ _ => rfl
        add_mem' := fun {u v} hu hv i hi => by simp [hu i hi, hv i hi]
        smul_mem' := fun c {v} hv i hi => by simp [hv i hi] }
    have hU_dim : Module.finrank F U = h := by
      let e : U ≃ₗ[F] (Fin h → F) :=
        { toFun := fun v i => v.1 ⟨i.val, by omega⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun w => ⟨fun i => if hi : i.val < h then w ⟨i.val, hi⟩ else 0,
            fun i hi => by simp [show ¬ i.val < h by omega]⟩
          left_inv := fun v => by
            apply Subtype.ext; funext i
            by_cases hi : i.val < h
            · simp [hi]
            · simp [hi, v.2 i (by omega)]
          right_inv := fun w => by funext i; simp [i.isLt] }
      rw [e.finrank_eq, Module.finrank_fin_fun]
    have hcol_eq : colsp Mh = U := by
      apply le_antisymm
      · rw [colsp, Submodule.span_le]
        rintro _ ⟨j, rfl⟩ i hi
        simp [Mh, show ¬ i.val < h by omega]
      · intro v hv
        have hv_eq : v = ∑ i : Fin h, v ⟨i.val, by omega⟩ • (fun r : Fin k => Mh r ⟨i.val, by omega⟩) := by
          funext r
          rw [Finset.sum_apply]
          by_cases hr : r.val < h
          · rw [Finset.sum_eq_single (⟨r.val, hr⟩ : Fin h)]
            · simp [Mh, hr]
            · intro i _ hi
              have hne : r.val ≠ i.val := fun h' => hi (Fin.ext h'.symm)
              simp [Mh, hne]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          · rw [hv r (by omega)]
            symm
            refine Finset.sum_eq_zero fun i _ => ?_
            simp [Mh, hr]
        rw [hv_eq]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.val, by omega⟩, rfl⟩)
    rw [hcol_eq, hU_dim]
  have hsmul_rk : ∀ c : F, Matrix.rank (c • Mh) = if c = 0 then 0 else h := by
    intro c
    by_cases hc : c = 0
    · subst hc; simp [matrix_rank_eq_zero_iff]
    · rw [if_neg hc, ← hMh_rk]
      have hP : IsUnit ((c • (1 : Matrix (Fin k) (Fin k) F)).det) := by
        rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
        exact IsUnit.pow k (isUnit_iff_ne_zero.mpr hc)
      have hQ : IsUnit ((1 : Matrix (Fin m) (Fin m) F).det) := by
        rw [Matrix.det_one]; exact isUnit_one
      have heq : c • Mh = (c • (1 : Matrix (Fin k) (Fin k) F)) * Mh * (1 : Matrix (Fin m) (Fin m) F) := by
        simp [Matrix.smul_mul]
      rw [heq]
      exact rank_mul_of_isUnit_det hP hQ Mh
  have htrace_eq : ∀ N : Matrix (Fin k) (Fin m) F, traceProd Mh N = hTrace h N := by
    intro N
    rw [traceProd_eq_sum]
    unfold hTrace
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val < h ∧ i.val < m
    · rw [dif_pos hi]
      rw [Finset.sum_eq_single (⟨i.val, hi.2⟩ : Fin m)]
      · simp [Mh, hi.1]
      · intro j _ hj
        have hne : i.val ≠ j.val := fun h' => hj (Fin.ext h'.symm)
        simp [Mh, hne]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [dif_neg hi]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h1 : ¬ i.val < h := by omega
      simp [Mh, h1]
  have hdual_mem : ∀ N : Matrix (Fin k) (Fin m) F, N ∈ delsarteDual C ↔ hTrace h N = 0 := by
    intro N
    constructor
    · intro hN
      rw [← htrace_eq N]
      exact hN Mh (Submodule.subset_span rfl)
    · intro htr M hM
      rw [Submodule.mem_span_singleton] at hM
      rcases hM with ⟨c, rfl⟩
      change traceProd (c • Mh) N = 0
      rw [traceProd_eq_sum]
      have h1 : (∑ i : Fin k, ∑ j : Fin m, (c • Mh) i j * N i j) = c * traceProd Mh N := by
        rw [traceProd_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [mul_assoc]
      rw [h1, htrace_eq N, htr, mul_zero]
  refine ⟨hC_card, rankDist_zero C, ?_, ?_, ?_⟩
  · -- rankDist C h = q - 1
    unfold rankDist
    have hequiv : { M : C // Matrix.rank M.1 = h } ≃ { c : F // c ≠ 0 } :=
      { toFun := fun ⟨⟨M, hM⟩, hr⟩ =>
          let c := Classical.choose (Submodule.mem_span_singleton.mp hM)
          have hc : c • Mh = M := Classical.choose_spec (Submodule.mem_span_singleton.mp hM)
          ⟨c, fun hc0 => by
            rw [hc0, zero_smul] at hc
            have hM0 : M = 0 := hc.symm
            have hr' : Matrix.rank M = h := hr
            rw [hM0] at hr'
            have := (matrix_rank_eq_zero_iff (0 : Matrix (Fin k) (Fin m) F)).mpr rfl
            omega⟩
        invFun := fun ⟨c, hc⟩ =>
          ⟨⟨c • Mh, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩⟩, by rw [hsmul_rk c, if_neg hc]⟩
        left_inv := fun ⟨⟨M, hM⟩, _⟩ => by
          apply Subtype.ext; apply Subtype.ext
          exact Classical.choose_spec (Submodule.mem_span_singleton.mp hM)
        right_inv := fun ⟨c, hc⟩ => by
          apply Subtype.ext
          have hspec := Classical.choose_spec (Submodule.mem_span_singleton.mp
            (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩ : c • Mh ∈ C))
          have hsub : (Classical.choose (Submodule.mem_span_singleton.mp
            (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩ : c • Mh ∈ C)) - c) • Mh = 0 := by
            rw [sub_smul, hspec, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hMh_ne) }
    rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
  · intro i hi0 hih
    unfold rankDist
    haveI : IsEmpty { M : C // Matrix.rank M.1 = i } := by
      refine ⟨fun ⟨⟨M, hM⟩, hr⟩ => ?_⟩
      rcases Submodule.mem_span_singleton.mp hM with ⟨c, rfl⟩
      rw [hsmul_rk c] at hr
      split_ifs at hr <;> omega
    exact Nat.card_of_isEmpty
  · intro r
    unfold nMat rankDist
    refine Nat.card_congr
      { toFun := fun ⟨M, hr, htr⟩ =>
          ⟨⟨M, (hdual_mem M).mpr (htr.resolve_left (by omega))⟩, hr⟩
        invFun := fun ⟨⟨M, hM⟩, hr⟩ =>
          ⟨M, hr, Or.inr ((hdual_mem M).mp hM)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

theorem prove_claim_25 : claim_25 := by
  intro F _ _ k m h hk hkm hh1 hhk
  let Mh : Matrix (Fin k) (Fin m) F :=
    Matrix.of fun i j => if i.val = j.val ∧ i.val < h then 1 else 0
  let C : Submodule F (Matrix (Fin k) (Fin m) F) := Submodule.span F {Mh}
  have ⟨hcardC, hA0, hAh, hAother, hB⟩ := hTrace_code_props (F := F) hk hkm hh1 hhk
  have h13 := prove_claim_13 F k m hk (by omega) C
  have hq0 : (Fintype.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpow_div : ∀ r : ℕ, 1 ≤ r →
      ((Fintype.card F : ℚ) ^ (m * r)) / (Fintype.card F : ℚ) = (Fintype.card F : ℚ) ^ (m * r - 1) := by
    intro r hr
    have hmr : 1 ≤ m * r := Nat.mul_pos (by omega) hr
    rw [div_eq_iff hq0, ← pow_succ, Nat.sub_add_cancel hmr]
  refine ⟨by rw [hB 0, h13.1], ?_, ?_⟩
  · intro r hr1 hrkh
    have hrec := h13.2.1 r hr1 (by omega)
    dsimp only at hrec
    rw [hB r, hrec, hcardC]
    have hsum_A : ∑ i ∈ Finset.range (k - r + 1),
        (rankDist C i : ℚ) * qBinom (Fintype.card F) ((k : ℤ) - (i : ℤ)) (r : ℤ) =
        qBinom (Fintype.card F) (k : ℤ) (r : ℤ) +
          ((Fintype.card F : ℚ) - 1) * qBinom (Fintype.card F) ((k : ℤ) - (h : ℤ)) (r : ℤ) := by
      have h0mem : 0 ∈ Finset.range (k - r + 1) := Finset.mem_range.mpr (by omega)
      have hhmem : h ∈ Finset.range (k - r + 1) := Finset.mem_range.mpr (by omega)
      have hsub : ({0, h} : Finset ℕ) ⊆ Finset.range (k - r + 1) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ h), hA0, hAh]
        have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
        rw [Nat.cast_sub hq1]
        simp
      · intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        rw [hAother x hx.1 hx.2, Nat.cast_zero, zero_mul]
    rw [hsum_A, hpow_div r hr1]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [hB j]
  · intro r hr1 hrk
    have hrec := h13.2.1 r (by omega) hrk
    dsimp only at hrec
    rw [hB r, hrec, hcardC]
    have hsum_A : ∑ i ∈ Finset.range (k - r + 1),
        (rankDist C i : ℚ) * qBinom (Fintype.card F) ((k : ℤ) - (i : ℤ)) (r : ℤ) =
        qBinom (Fintype.card F) (k : ℤ) (r : ℤ) := by
      rw [Finset.sum_eq_single 0]
      · rw [hA0]; simp
      · intro x hx hx0
        rw [Finset.mem_range] at hx
        rw [hAother x hx0 (by omega), Nat.cast_zero, zero_mul]
      · intro h'; exact absurd (Finset.mem_range.mpr (by omega)) h'
    rw [hsum_A, hpow_div r (by omega)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [hB j]

theorem refute_claim_26 : ¬ claim_26 := by
  intro hclaim
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 2
  haveI : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by norm_num)]
    norm_num
  have htab := hclaim F hcard
  have hbad : nMat F 3 4 1 3 = 132 := htab.2.2.2.2.2.2.2.2.2.1
  have h25 := prove_claim_25 F 3 4 3 (by omega) (by omega) (by omega) (by omega)
  have h0 : nMat F 3 4 0 3 = 1 := h25.1
  have h1 := h25.2.2 1 (by omega) (by omega)
  rw [hcard, hbad] at h1
  simp only [Finset.sum_range_one, h0, Nat.cast_one, Nat.cast_zero, sub_zero, Nat.cast_ofNat] at h1
  have hqb : qBinom 4 3 1 = 21 := by
    unfold qBinom
    norm_num
  rw [hqb] at h1
  norm_num at h1

/-! Appendix A: q-Pascal identity, q-Binomial Theorem, and explicit MacWilliams formulas (Thm 64, Thm 65). -/

private theorem qBinom_eq_qfact {q : ℕ} (hq : 2 ≤ q) {s t : ℕ} (hts : t ≤ s) :
    qBinom q (s : ℤ) (t : ℤ) =
      (∏ j ∈ Finset.Icc 1 s, ((q : ℚ) ^ j - 1)) /
      ((∏ j ∈ Finset.Icc 1 t, ((q : ℚ) ^ j - 1)) *
       (∏ j ∈ Finset.Icc 1 (s - t), ((q : ℚ) ^ j - 1))) := by
  unfold qBinom
  rw [if_neg (by omega)]
  have hsplit : ∏ j ∈ Finset.Icc 1 s, ((q : ℚ) ^ j - 1) =
      (∏ j ∈ Finset.Icc 1 (s - t), ((q : ℚ) ^ j - 1)) *
      (∏ j ∈ Finset.Icc (s - t + 1) s, ((q : ℚ) ^ j - 1)) := by
    have hunion : Finset.Icc 1 s = Finset.Icc 1 (s - t) ∪ Finset.Icc (s - t + 1) s := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (s - t)) (Finset.Icc (s - t + 1) s) := by
      rw [Finset.disjoint_left]; intro j h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    rw [hunion, Finset.prod_union hdisj]
  have hnz : ∏ j ∈ Finset.Icc 1 (s - t), ((q : ℚ) ^ j - 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => by
      rw [Finset.mem_Icc] at hj
      have : (1 : ℚ) < (q : ℚ) ^ j := by
        exact_mod_cast one_lt_pow₀ (by omega : 1 < q) (by omega : j ≠ 0)
      linarith
  by_cases ht0 : t = 0
  · subst ht0
    simp only [Nat.cast_zero, ite_true, Nat.sub_zero]
    rw [Nat.sub_zero] at hnz
    have hemp : Finset.Icc 1 0 = ∅ := by ext x; simp
    rw [hemp, Finset.prod_empty, one_mul, div_self hnz]
  · rw [if_neg (by omega : (t : ℤ) ≠ 0)]
    simp only [Int.toNat_natCast]
    rw [Finset.prod_div_distrib, hsplit, mul_comm (∏ j ∈ Finset.Icc 1 t, _),
      mul_div_mul_left _ _ hnz]
    congr 1
    refine Finset.prod_bij (fun i _ => s - i + 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
    · intro x hx y hy h; rw [Finset.mem_Icc] at hx hy; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨s - j + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro i _; rfl

private theorem qfact_ne_zero {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 n, ((q : ℚ) ^ j - 1) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j hj => by
    rw [Finset.mem_Icc] at hj
    have : (1 : ℚ) < (q : ℚ) ^ j := by
      exact_mod_cast one_lt_pow₀ (by omega : 1 < q) (by omega : j ≠ 0)
    linarith

private theorem qfact_succ {q : ℕ} (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 (n + 1), ((q : ℚ) ^ j - 1) =
      ((q : ℚ) ^ (n + 1) - 1) * ∏ j ∈ Finset.Icc 1 n, ((q : ℚ) ^ j - 1) := by
  have hunion : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hunion, Finset.prod_insert (by simp)]

private theorem qBinom_pascal {q : ℕ} (hq : 2 ≤ q) (n r : ℕ) :
    qBinom q ((n + 1 : ℕ) : ℤ) (r : ℤ) =
      (q : ℚ) ^ r * qBinom q (n : ℤ) (r : ℤ) + qBinom q (n : ℤ) ((r : ℤ) - 1) := by
  by_cases hr0 : r = 0
  · subst hr0
    have hneg : qBinom q (n : ℤ) (-1) = 0 := by unfold qBinom; rw [if_pos (by omega)]
    have h1 : qBinom q ((n + 1 : ℕ) : ℤ) 0 = 1 := by unfold qBinom; rw [if_neg (by omega), if_pos rfl]
    have h2 : qBinom q (n : ℤ) 0 = 1 := by unfold qBinom; rw [if_neg (by omega), if_pos rfl]
    simp only [Nat.cast_zero, pow_zero, one_mul, zero_sub]
    rw [hneg, h1, h2, add_zero]
  · by_cases hrn : r ≤ n
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hsub : (r : ℤ) - 1 = ((r - 1 : ℕ) : ℤ) := by omega
      rw [hsub, qBinom_eq_qfact hq (by omega : r ≤ n + 1), qBinom_eq_qfact hq hrn,
        qBinom_eq_qfact hq (by omega : r - 1 ≤ n)]
      have h1 : n + 1 - r = (n - r) + 1 := by omega
      have h2 : n - (r - 1) = (n - r) + 1 := by omega
      have h3 : r = (r - 1) + 1 := by omega
      rw [h1, h2]
      conv_lhs => rw [qfact_succ n, qfact_succ (n - r)]
      conv_rhs =>
        arg 1; rw [h3, qfact_succ (r - 1)]
      conv_rhs =>
        arg 2; rw [qfact_succ (n - r)]
      have hfn := qfact_ne_zero hq n
      have hfr1 := qfact_ne_zero hq (r - 1)
      have hfnr := qfact_ne_zero hq (n - r)
      have hqr : ((q : ℚ) ^ ((r - 1) + 1) - 1) ≠ 0 := by
        have : (1 : ℚ) < (q : ℚ) ^ ((r - 1) + 1) := by
          exact_mod_cast one_lt_pow₀ (by omega : 1 < q) (by omega)
        linarith
      have hqnr : ((q : ℚ) ^ ((n - r) + 1) - 1) ≠ 0 := by
        have : (1 : ℚ) < (q : ℚ) ^ ((n - r) + 1) := by
          exact_mod_cast one_lt_pow₀ (by omega : 1 < q) (by omega)
        linarith
      rw [← h3] at hqr ⊢
      have hfr := qfact_ne_zero hq r
      have halg : ((q : ℚ) ^ (n + 1) - 1) =
          (q : ℚ) ^ r * ((q : ℚ) ^ ((n - r) + 1) - 1) + ((q : ℚ) ^ r - 1) := by
        rw [mul_sub, mul_one, ← pow_add, show r + (n - r + 1) = n + 1 by omega]; ring
      field_simp [hfr, hfr1, hfnr, hqr, hqnr]
      rw [h3, qfact_succ (r - 1), ← h3, halg]
      ring
    · by_cases hreq : r = n + 1
      · subst hreq
        have h0 : qBinom q (n : ℤ) ((n + 1 : ℕ) : ℤ) = 0 := by unfold qBinom; rw [if_pos (by omega)]
        have hsub : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
        have h1 : qBinom q ((n + 1 : ℕ) : ℤ) ((n + 1 : ℕ) : ℤ) = 1 := by
          have := qBinom_symm hq (n + 1) 0 (Nat.zero_le _)
          rw [Nat.sub_zero] at this; rw [← this]; unfold qBinom; rw [if_neg (by omega), Nat.cast_zero, if_pos rfl]
        have h2 : qBinom q (n : ℤ) (n : ℤ) = 1 := by
          have := qBinom_symm hq n 0 (Nat.zero_le _)
          rw [Nat.sub_zero] at this; rw [← this]; unfold qBinom; rw [if_neg (by omega), Nat.cast_zero, if_pos rfl]
        rw [h0, hsub, h1, h2]; ring
      · have hgt : n + 1 < r := by omega
        have h0 : qBinom q ((n + 1 : ℕ) : ℤ) (r : ℤ) = 0 := by unfold qBinom; rw [if_pos (by omega)]
        have h1 : qBinom q (n : ℤ) (r : ℤ) = 0 := by unfold qBinom; rw [if_pos (by omega)]
        have h2 : qBinom q (n : ℤ) ((r : ℤ) - 1) = 0 := by unfold qBinom; rw [if_pos (by omega)]
        rw [h0, h1, h2]; ring

private theorem binom2_nat_add (r : ℕ) : binom2 (r : ℤ) + (r : ℤ) = binom2 ((r + 1 : ℕ) : ℤ) := by
  unfold binom2
  have h1 : (r : ℤ) * ((r : ℤ) - 1) + 2 * (r : ℤ) = ((r + 1 : ℕ) : ℤ) * (((r + 1 : ℕ) : ℤ) - 1) := by
    push_cast; ring
  have heven : 2 ∣ (r : ℤ) * ((r : ℤ) - 1) := by
    rcases Int.even_or_odd (r : ℤ) with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact ⟨c * ((r : ℤ) - 1), by rw [hc]; ring⟩
    · exact ⟨(r : ℤ) * c, by rw [hc]; ring⟩
  omega

private theorem qBinom_alt_sum {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1),
      ((-1 : ℚ) ^ (r : ℤ)) * ((q : ℚ) ^ (binom2 (r : ℤ))) * qBinom q (n : ℤ) (r : ℤ) =
    if n = 0 then 1 else 0 := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Nat.cast_zero, ite_true]
    have hb : binom2 0 = 0 := by unfold binom2; norm_num
    have hqb : qBinom q 0 0 = 1 := by unfold qBinom; rw [if_neg (by omega), if_pos rfl]
    rw [hb, hqb]; norm_num
  | succ n _ =>
    rw [if_neg (Nat.succ_ne_zero n)]
    have hq0 : (q : ℚ) ≠ 0 := by positivity
    have hexpand : ∀ r ∈ Finset.range (n + 2),
        ((-1 : ℚ) ^ (r : ℤ)) * ((q : ℚ) ^ (binom2 (r : ℤ))) * qBinom q ((n + 1 : ℕ) : ℤ) (r : ℤ) =
        ((-1 : ℚ) ^ (r : ℤ)) * ((q : ℚ) ^ (binom2 ((r + 1 : ℕ) : ℤ))) * qBinom q (n : ℤ) (r : ℤ) +
        ((-1 : ℚ) ^ (r : ℤ)) * ((q : ℚ) ^ (binom2 (r : ℤ))) * qBinom q (n : ℤ) ((r : ℤ) - 1) := by
      intro r _
      rw [qBinom_pascal hq n r, mul_add]
      congr 1
      have hpow : ((q : ℚ) ^ (binom2 (r : ℤ))) * ((q : ℚ) ^ r) = (q : ℚ) ^ (binom2 ((r + 1 : ℕ) : ℤ)) := by
        rw [← zpow_natCast (q : ℚ) r, ← zpow_add₀ hq0, binom2_nat_add r]
      calc
        ((-1 : ℚ) ^ (r : ℤ)) * ((q : ℚ) ^ (binom2 (r : ℤ))) * ((q : ℚ) ^ r * qBinom q (n : ℤ) (r : ℤ))
            = ((-1 : ℚ) ^ (r : ℤ)) * (((q : ℚ) ^ (binom2 (r : ℤ))) * ((q : ℚ) ^ r)) *
              qBinom q (n : ℤ) (r : ℤ) := by ring
        _ = ((-1 : ℚ) ^ (r : ℤ)) * ((q : ℚ) ^ (binom2 ((r + 1 : ℕ) : ℤ))) *
              qBinom q (n : ℤ) (r : ℤ) := by rw [hpow]
    rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib]
    have hsum1 : ∑ r ∈ Finset.range (n + 2),
        ((-1 : ℚ) ^ (r : ℤ)) * ((q : ℚ) ^ (binom2 ((r + 1 : ℕ) : ℤ))) * qBinom q (n : ℤ) (r : ℤ) =
        ∑ r ∈ Finset.range (n + 1),
          ((-1 : ℚ) ^ (r : ℤ)) * ((q : ℚ) ^ (binom2 ((r + 1 : ℕ) : ℤ))) * qBinom q (n : ℤ) (r : ℤ) := by
      rw [Finset.sum_range_succ]
      have h0 : qBinom q (n : ℤ) ((n + 1 : ℕ) : ℤ) = 0 := by unfold qBinom; rw [if_pos (by omega)]
      rw [h0, mul_zero, add_zero]
    have hsum2 : ∑ r ∈ Finset.range (n + 2),
        ((-1 : ℚ) ^ (r : ℤ)) * ((q : ℚ) ^ (binom2 (r : ℤ))) * qBinom q (n : ℤ) ((r : ℤ) - 1) =
        - ∑ u ∈ Finset.range (n + 1),
            ((-1 : ℚ) ^ (u : ℤ)) * ((q : ℚ) ^ (binom2 ((u + 1 : ℕ) : ℤ))) * qBinom q (n : ℤ) (u : ℤ) := by
      rw [Finset.sum_range_succ']
      have h0 : qBinom q (n : ℤ) ((0 : ℕ) - 1 : ℤ) = 0 := by unfold qBinom; rw [if_pos (by omega)]
      rw [h0, mul_zero, add_zero, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hsub : ((u + 1 : ℕ) : ℤ) - 1 = (u : ℤ) := by omega
      have hsign : ((-1 : ℚ) ^ ((u + 1 : ℕ) : ℤ)) = - ((-1 : ℚ) ^ (u : ℤ)) := by
        rw [Nat.cast_add, Nat.cast_one, zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), zpow_one]; ring
      rw [hsub, hsign]; ring
    rw [hsum1, hsum2, add_neg_cancel]

private theorem qBinom_triple {q : ℕ} (hq : 2 ≤ q) {k r s j : ℕ}
    (hr : r ≤ s) (hs : s ≤ j) (hj : j ≤ k) :
    qBinom q ((k : ℤ) - (r : ℤ)) ((s : ℤ) - (r : ℤ)) *
      qBinom q ((k : ℤ) - (s : ℤ)) ((k : ℤ) - (j : ℤ)) =
    qBinom q ((k : ℤ) - (r : ℤ)) ((k : ℤ) - (j : ℤ)) *
      qBinom q ((j : ℤ) - (r : ℤ)) ((j : ℤ) - (s : ℤ)) := by
  have h1 : (k : ℤ) - (r : ℤ) = ((k - r : ℕ) : ℤ) := by omega
  have h2 : (s : ℤ) - (r : ℤ) = ((s - r : ℕ) : ℤ) := by omega
  have h3 : (k : ℤ) - (s : ℤ) = ((k - s : ℕ) : ℤ) := by omega
  have h4 : (k : ℤ) - (j : ℤ) = ((k - j : ℕ) : ℤ) := by omega
  have h5 : (j : ℤ) - (r : ℤ) = ((j - r : ℕ) : ℤ) := by omega
  have h6 : (j : ℤ) - (s : ℤ) = ((j - s : ℕ) : ℤ) := by omega
  rw [h1, h2, h3, h4, h5, h6]
  rw [qBinom_eq_qfact hq (by omega : s - r ≤ k - r),
      qBinom_eq_qfact hq (by omega : k - j ≤ k - s),
      qBinom_eq_qfact hq (by omega : k - j ≤ k - r),
      qBinom_eq_qfact hq (by omega : j - s ≤ j - r)]
  have e1 : k - r - (s - r) = k - s := by omega
  have e2 : k - s - (k - j) = j - s := by omega
  have e3 : k - r - (k - j) = j - r := by omega
  have e4 : j - r - (j - s) = s - r := by omega
  rw [e1, e2, e3, e4]
  have f1 := qfact_ne_zero hq (s - r)
  have f2 := qfact_ne_zero hq (k - s)
  have f3 := qfact_ne_zero hq (k - j)
  have f4 := qfact_ne_zero hq (j - s)
  have f5 := qfact_ne_zero hq (j - r)
  field_simp [f1, f2, f3, f4, f5]

theorem prove_claim_27 : claim_27 := by
  intro F _ _ k m hk hm C j hj
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hC0 : (Nat.card C : ℚ) ≠ 0 := by
    rw [natCard_submodule]; push_cast; exact pow_ne_zero _ hq0
  -- Sum Theorem 31 multiplied by inversion weights over s = 0..k
  have hstep : ∀ s ∈ Finset.range (k + 1),
      (1 / (Nat.card C : ℚ)) *
        ∑ i ∈ Finset.range (k + 1),
          (rankDist C i : ℚ) *
            (((-1 : ℚ) ^ ((j : ℤ) - (s : ℤ))) *
              ((q : ℚ) ^ ((m : ℤ) * (s : ℤ) + binom2 ((j : ℤ) - (s : ℤ)))) *
              qBinom q ((k : ℤ) - (s : ℤ)) ((k : ℤ) - (j : ℤ)) *
              qBinom q ((k : ℤ) - (i : ℤ)) (s : ℤ)) =
      ∑ r ∈ Finset.range (k + 1),
        (rankDist (delsarteDual C) r : ℚ) *
          (((-1 : ℚ) ^ ((j : ℤ) - (s : ℤ))) *
            ((q : ℚ) ^ (binom2 ((j : ℤ) - (s : ℤ)))) *
            qBinom q ((k : ℤ) - (s : ℤ)) ((k : ℤ) - (j : ℤ)) *
            qBinom q ((k : ℤ) - (r : ℤ)) ((s : ℤ) - (r : ℤ))) := by
    intro s hs
    have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have h12 := prove_claim_12 F k m hk hm C s hsk
    -- Extend both sums in h12 to Finset.range (k + 1)
    have hlhs_ext : ∑ i ∈ Finset.range (k - s + 1),
        (rankDist C i : ℚ) * qBinom q ((k : ℤ) - (i : ℤ)) (s : ℤ) =
        ∑ i ∈ Finset.range (k + 1),
          (rankDist C i : ℚ) * qBinom q ((k : ℤ) - (i : ℤ)) (s : ℤ) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hni => ?_
      rw [Finset.mem_range] at hi hni
      have h0 : qBinom q ((k : ℤ) - (i : ℤ)) (s : ℤ) = 0 := by unfold qBinom; rw [if_pos (by omega)]
      rw [h0, mul_zero]
    have hrhs_ext : ∑ r ∈ Finset.range (s + 1),
        (rankDist (delsarteDual C) r : ℚ) * qBinom q ((k : ℤ) - (r : ℤ)) ((s : ℤ) - (r : ℤ)) =
        ∑ r ∈ Finset.range (k + 1),
          (rankDist (delsarteDual C) r : ℚ) * qBinom q ((k : ℤ) - (r : ℤ)) ((s : ℤ) - (r : ℤ)) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun r hr hnr => ?_
      rw [Finset.mem_range] at hr hnr
      have h0 : qBinom q ((k : ℤ) - (r : ℤ)) ((s : ℤ) - (r : ℤ)) = 0 := by unfold qBinom; rw [if_pos (by omega)]
      rw [h0, mul_zero]
    rw [hlhs_ext, hrhs_ext] at h12
    let w : ℚ := ((-1 : ℚ) ^ ((j : ℤ) - (s : ℤ))) * ((q : ℚ) ^ (binom2 ((j : ℤ) - (s : ℤ)))) *
      qBinom q ((k : ℤ) - (s : ℤ)) ((k : ℤ) - (j : ℤ))
    have hpow_split : ((q : ℚ) ^ ((m : ℤ) * (s : ℤ) + binom2 ((j : ℤ) - (s : ℤ)))) =
        ((q : ℚ) ^ (m * s)) * ((q : ℚ) ^ (binom2 ((j : ℤ) - (s : ℤ)))) := by
      rw [zpow_add₀ hq0, ← zpow_natCast (q : ℚ) (m * s), Nat.cast_mul]
    have hlhs_eq : (1 / (Nat.card C : ℚ)) *
        ∑ i ∈ Finset.range (k + 1),
          (rankDist C i : ℚ) *
            (((-1 : ℚ) ^ ((j : ℤ) - (s : ℤ))) *
              ((q : ℚ) ^ ((m : ℤ) * (s : ℤ) + binom2 ((j : ℤ) - (s : ℤ)))) *
              qBinom q ((k : ℤ) - (s : ℤ)) ((k : ℤ) - (j : ℤ)) *
              qBinom q ((k : ℤ) - (i : ℤ)) (s : ℤ)) =
        (w * ((q : ℚ) ^ (m * s)) / (Nat.card C : ℚ)) *
          ∑ i ∈ Finset.range (k + 1),
            (rankDist C i : ℚ) * qBinom q ((k : ℤ) - (i : ℤ)) (s : ℤ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hpow_split]
      dsimp only [w]
      ring
    have hrhs_eq : ∑ r ∈ Finset.range (k + 1),
        (rankDist (delsarteDual C) r : ℚ) *
          (((-1 : ℚ) ^ ((j : ℤ) - (s : ℤ))) *
            ((q : ℚ) ^ (binom2 ((j : ℤ) - (s : ℤ)))) *
            qBinom q ((k : ℤ) - (s : ℤ)) ((k : ℤ) - (j : ℤ)) *
            qBinom q ((k : ℤ) - (r : ℤ)) ((s : ℤ) - (r : ℤ))) =
        w * ∑ r ∈ Finset.range (k + 1),
          (rankDist (delsarteDual C) r : ℚ) * qBinom q ((k : ℤ) - (r : ℤ)) ((s : ℤ) - (r : ℤ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [w]; ring
    rw [hlhs_eq, hrhs_eq, h12]
    have hqms : ((q : ℚ) ^ (m * s)) ≠ 0 := pow_ne_zero _ hq0
    change (w * ((q : ℚ) ^ (m * s)) / (Nat.card C : ℚ)) *
      (((Nat.card C : ℚ) / ((q : ℚ) ^ (m * s))) *
        ∑ r ∈ Finset.range (k + 1),
          (rankDist (delsarteDual C) r : ℚ) * qBinom q ((k : ℤ) - (r : ℤ)) ((s : ℤ) - (r : ℤ))) = _
    field_simp [hC0, hqms]
  have hsum_all : (1 / (Nat.card C : ℚ)) *
      ∑ i ∈ Finset.range (k + 1),
        (rankDist C i : ℚ) *
          ∑ s ∈ Finset.range (k + 1),
            ((-1 : ℚ) ^ ((j : ℤ) - (s : ℤ))) *
              ((q : ℚ) ^ ((m : ℤ) * (s : ℤ) + binom2 ((j : ℤ) - (s : ℤ)))) *
              qBinom q ((k : ℤ) - (s : ℤ)) ((k : ℤ) - (j : ℤ)) *
              qBinom q ((k : ℤ) - (i : ℤ)) (s : ℤ) =
      ∑ r ∈ Finset.range (k + 1),
        (rankDist (delsarteDual C) r : ℚ) *
          ∑ s ∈ Finset.range (k + 1),
            ((-1 : ℚ) ^ ((j : ℤ) - (s : ℤ))) *
              ((q : ℚ) ^ (binom2 ((j : ℤ) - (s : ℤ)))) *
              qBinom q ((k : ℤ) - (s : ℤ)) ((k : ℤ) - (j : ℤ)) *
              qBinom q ((k : ℤ) - (r : ℤ)) ((s : ℤ) - (r : ℤ)) := by
    have hL : (1 / (Nat.card C : ℚ)) *
        ∑ i ∈ Finset.range (k + 1),
          (rankDist C i : ℚ) *
            ∑ s ∈ Finset.range (k + 1),
              ((-1 : ℚ) ^ ((j : ℤ) - (s : ℤ))) *
                ((q : ℚ) ^ ((m : ℤ) * (s : ℤ) + binom2 ((j : ℤ) - (s : ℤ)))) *
                qBinom q ((k : ℤ) - (s : ℤ)) ((k : ℤ) - (j : ℤ)) *
                qBinom q ((k : ℤ) - (i : ℤ)) (s : ℤ) =
        ∑ s ∈ Finset.range (k + 1),
          (1 / (Nat.card C : ℚ)) *
            ∑ i ∈ Finset.range (k + 1),
              (rankDist C i : ℚ) *
                (((-1 : ℚ) ^ ((j : ℤ) - (s : ℤ))) *
                  ((q : ℚ) ^ ((m : ℤ) * (s : ℤ) + binom2 ((j : ℤ) - (s : ℤ)))) *
                  qBinom q ((k : ℤ) - (s : ℤ)) ((k : ℤ) - (j : ℤ)) *
                  qBinom q ((k : ℤ) - (i : ℤ)) (s : ℤ)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    have hR : ∑ r ∈ Finset.range (k + 1),
        (rankDist (delsarteDual C) r : ℚ) *
          ∑ s ∈ Finset.range (k + 1),
            ((-1 : ℚ) ^ ((j : ℤ) - (s : ℤ))) *
              ((q : ℚ) ^ (binom2 ((j : ℤ) - (s : ℤ)))) *
              qBinom q ((k : ℤ) - (s : ℤ)) ((k : ℤ) - (j : ℤ)) *
              qBinom q ((k : ℤ) - (r : ℤ)) ((s : ℤ) - (r : ℤ)) =
        ∑ s ∈ Finset.range (k + 1),
          ∑ r ∈ Finset.range (k + 1),
            (rankDist (delsarteDual C) r : ℚ) *
              (((-1 : ℚ) ^ ((j : ℤ) - (s : ℤ))) *
                ((q : ℚ) ^ (binom2 ((j : ℤ) - (s : ℤ)))) *
                qBinom q ((k : ℤ) - (s : ℤ)) ((k : ℤ) - (j : ℤ)) *
                qBinom q ((k : ℤ) - (r : ℤ)) ((s : ℤ) - (r : ℤ))) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hL, hR]
    exact Finset.sum_congr rfl hstep
  rw [hsum_all]
  -- Evaluate the inner sum over s for each r in 0..k
  have hdelta : ∀ r ∈ Finset.range (k + 1),
      ∑ s ∈ Finset.range (k + 1),
        ((-1 : ℚ) ^ ((j : ℤ) - (s : ℤ))) *
          ((q : ℚ) ^ (binom2 ((j : ℤ) - (s : ℤ)))) *
          qBinom q ((k : ℤ) - (s : ℤ)) ((k : ℤ) - (j : ℤ)) *
          qBinom q ((k : ℤ) - (r : ℤ)) ((s : ℤ) - (r : ℤ)) =
      if r = j then 1 else 0 := by
    intro r hr
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    by_cases hrj : r ≤ j
    · -- Only s in [r, j] are nonzero
      have htrim : ∑ s ∈ Finset.range (k + 1),
          ((-1 : ℚ) ^ ((j : ℤ) - (s : ℤ))) *
            ((q : ℚ) ^ (binom2 ((j : ℤ) - (s : ℤ)))) *
            qBinom q ((k : ℤ) - (s : ℤ)) ((k : ℤ) - (j : ℤ)) *
            qBinom q ((k : ℤ) - (r : ℤ)) ((s : ℤ) - (r : ℤ)) =
          ∑ s ∈ Finset.Icc r j,
            qBinom q ((k : ℤ) - (r : ℤ)) ((k : ℤ) - (j : ℤ)) *
              (((-1 : ℚ) ^ ((j : ℤ) - (s : ℤ))) *
                ((q : ℚ) ^ (binom2 ((j : ℤ) - (s : ℤ)))) *
                qBinom q ((j : ℤ) - (r : ℤ)) ((j : ℤ) - (s : ℤ))) := by
        have hsub : Finset.Icc r j ⊆ Finset.range (k + 1) := by
          intro s hs; rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun s hs => ?_
          rw [Finset.mem_Icc] at hs
          have htr := qBinom_triple hq2 hs.1 hs.2 hj
          calc
            ((-1 : ℚ) ^ ((j : ℤ) - (s : ℤ))) * ((q : ℚ) ^ (binom2 ((j : ℤ) - (s : ℤ)))) *
                qBinom q ((k : ℤ) - (s : ℤ)) ((k : ℤ) - (j : ℤ)) *
                qBinom q ((k : ℤ) - (r : ℤ)) ((s : ℤ) - (r : ℤ))
                = ((-1 : ℚ) ^ ((j : ℤ) - (s : ℤ))) * ((q : ℚ) ^ (binom2 ((j : ℤ) - (s : ℤ)))) *
                  (qBinom q ((k : ℤ) - (r : ℤ)) ((s : ℤ) - (r : ℤ)) *
                   qBinom q ((k : ℤ) - (s : ℤ)) ((k : ℤ) - (j : ℤ))) := by ring
            _ = ((-1 : ℚ) ^ ((j : ℤ) - (s : ℤ))) * ((q : ℚ) ^ (binom2 ((j : ℤ) - (s : ℤ)))) *
                  (qBinom q ((k : ℤ) - (r : ℤ)) ((k : ℤ) - (j : ℤ)) *
                   qBinom q ((j : ℤ) - (r : ℤ)) ((j : ℤ) - (s : ℤ))) := by rw [htr]
            _ = qBinom q ((k : ℤ) - (r : ℤ)) ((k : ℤ) - (j : ℤ)) *
                  (((-1 : ℚ) ^ ((j : ℤ) - (s : ℤ))) * ((q : ℚ) ^ (binom2 ((j : ℤ) - (s : ℤ)))) *
                   qBinom q ((j : ℤ) - (r : ℤ)) ((j : ℤ) - (s : ℤ))) := by ring
        · intro s hs hns
          rw [Finset.mem_range] at hs
          rw [Finset.mem_Icc] at hns
          by_cases hlt : s < r
          · have h0 : qBinom q ((k : ℤ) - (r : ℤ)) ((s : ℤ) - (r : ℤ)) = 0 := by
              unfold qBinom; rw [if_pos (by omega)]
            rw [h0, mul_zero]
          · have hgt : j < s := by omega
            have h0 : qBinom q ((k : ℤ) - (s : ℤ)) ((k : ℤ) - (j : ℤ)) = 0 := by
              unfold qBinom; rw [if_pos (by omega)]
            rw [h0, mul_zero, zero_mul]
      rw [htrim, ← Finset.mul_sum]
      have hreindex : ∑ s ∈ Finset.Icc r j,
          ((-1 : ℚ) ^ ((j : ℤ) - (s : ℤ))) *
            ((q : ℚ) ^ (binom2 ((j : ℤ) - (s : ℤ)))) *
            qBinom q ((j : ℤ) - (r : ℤ)) ((j : ℤ) - (s : ℤ)) =
          ∑ u ∈ Finset.range ((j - r) + 1),
            ((-1 : ℚ) ^ (u : ℤ)) * ((q : ℚ) ^ (binom2 (u : ℤ))) *
              qBinom q ((j - r : ℕ) : ℤ) (u : ℤ) := by
        refine Finset.sum_bij (fun s _ => j - s) ?_ ?_ ?_ ?_
        · intro s hs; rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega
        · intro s₁ hs₁ s₂ hs₂ h; rw [Finset.mem_Icc] at hs₁ hs₂; omega
        · intro u hu; rw [Finset.mem_range] at hu
          exact ⟨j - u, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro s hs; rw [Finset.mem_Icc] at hs
          have e1 : (j : ℤ) - (s : ℤ) = ((j - s : ℕ) : ℤ) := by omega
          have e2 : (j : ℤ) - (r : ℤ) = ((j - r : ℕ) : ℤ) := by omega
          rw [e1, e2]
      rw [hreindex, qBinom_alt_sum hq2 (j - r)]
      by_cases heq : r = j
      · subst heq
        rw [if_pos rfl, if_pos (Nat.sub_self r), mul_one]
        have h1 : (k : ℤ) - (r : ℤ) = ((k - r : ℕ) : ℤ) := by omega
        rw [h1]
        have hsym := qBinom_symm hq2 (k - r) 0 (Nat.zero_le _)
        rw [Nat.sub_zero] at hsym; rw [← hsym]; unfold qBinom; simp
      · rw [if_neg heq, if_neg (by omega), mul_zero]
    · rw [if_neg (by omega : r ≠ j)]
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hsr : s < r
      · have h0 : qBinom q ((k : ℤ) - (r : ℤ)) ((s : ℤ) - (r : ℤ)) = 0 := by
          unfold qBinom; rw [if_pos (by omega)]
        rw [h0, mul_zero]
      · have h0 : qBinom q ((k : ℤ) - (s : ℤ)) ((k : ℤ) - (j : ℤ)) = 0 := by
          unfold qBinom; rw [if_pos (by omega)]
        rw [h0, mul_zero, zero_mul]
  rw [Finset.sum_congr rfl fun r hr => by rw [hdelta r hr]]
  rw [Finset.sum_eq_single j]
  · simp
  · intro r _ hr; simp [hr]
  · intro h'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) h'

theorem prove_claim_28 : claim_28 := by
  intro F _ _ k m h r hk hkm hh1 hhk hrk
  let Mh : Matrix (Fin k) (Fin m) F :=
    Matrix.of fun i j => if i.val = j.val ∧ i.val < h then 1 else 0
  let C : Submodule F (Matrix (Fin k) (Fin m) F) := Submodule.span F {Mh}
  have ⟨hcardC, hA0, hAh, hAother, hB⟩ := hTrace_code_props (F := F) hk hkm hh1 hhk
  have h27 := prove_claim_27 F k m hk (by omega) C r hrk
  rw [hB r, h27, hcardC]
  congr 1
  have hsub : ({0, h} : Finset ℕ) ⊆ Finset.range (k + 1) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> rw [Finset.mem_range] <;> omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ h), hA0, hAh]
    have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
    rw [Nat.cast_sub hq1, Nat.cast_one, one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Nat.cast_zero, sub_zero]
    ring
  · intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rw [hAother x hx.1 hx.2, Nat.cast_zero, zero_mul]

end Audit.A2823
