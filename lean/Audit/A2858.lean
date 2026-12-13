import Mathlib

set_option autoImplicit false

namespace Audit.A2858

open scoped Matrix BigOperators

/-! Helpers for matrix representation, minors, systematic parity-check, and Support Minors. -/

/-- Matrix over Fq representing a vector in Fqm^n in an Fq-basis b of Fqm. -/
def matOfVec {Fq Fqm : Type*} [Field Fq] [Field Fqm] [Algebra Fq Fqm] {m n : ℕ}
    (b : Module.Basis (Fin m) Fq Fqm) (v : Fin n → Fqm) : Matrix (Fin m) (Fin n) Fq :=
  fun i j => b.repr (v j) i

/-- Rank weight of a vector in Fqm^n over Fq. -/
noncomputable def rankWeight {Fq Fqm : Type*} [Field Fq] [Field Fqm] [Algebra Fq Fqm] {m n : ℕ}
    (b : Module.Basis (Fin m) Fq Fqm) (v : Fin n → Fqm) : ℕ :=
  (matOfVec b v).rank

/-- Systematic parity-check matrix H = (-R^T | I_{n-k-1}). -/
def systematicParityCheck {Fqm : Type*} [Ring Fqm] {n k : ℕ} (hk : k + 1 ≤ n)
    (R : Matrix (Fin (k + 1)) (Fin (n - k - 1)) Fqm) : Matrix (Fin (n - k - 1)) (Fin n) Fqm :=
  fun i j =>
    if h : j.val < k + 1 then -R ⟨j.val, h⟩ i
    else if j.val - (k + 1) = i.val then 1 else 0

/-- Specialized coefficient matrix C = (I_r | C'). -/
def specC {Fq : Type*} [Zero Fq] [One Fq] {r n : ℕ} (hrn : r ≤ n)
    (C' : Matrix (Fin r) (Fin (n - r)) Fq) : Matrix (Fin r) (Fin n) Fq :=
  fun i j =>
    if h : j.val < r then if i.val = j.val then 1 else 0
    else C' i ⟨j.val - r, by omega⟩

/-- Specialized support matrix S = (1^T | S') with first column (1, 0, ..., 0)^T. -/
def specS {Fq : Type*} [Zero Fq] [One Fq] {m r : ℕ} (hr : 1 ≤ r)
    (S' : Matrix (Fin m) (Fin (r - 1)) Fq) : Matrix (Fin m) (Fin r) Fq :=
  fun i j =>
    if h : j.val = 0 then if i.val = 0 then 1 else 0
    else S' i ⟨j.val - 1, by omega⟩

/-- Maximal r x r minor of an r x d matrix on column subset J. -/
def colMinor {R : Type*} [CommRing R] {r d : ℕ} (M : Matrix (Fin r) (Fin d) R)
    (J : Finset (Fin d)) (hJ : J.card = r) : R :=
  (M.submatrix id (J.orderEmbOfFin hJ)).det

/-- Submatrix minor on row subset I and column subset K of equal size s. -/
def subMinor {R : Type*} [CommRing R] {a b s : ℕ} (M : Matrix (Fin a) (Fin b) R)
    (I : Finset (Fin a)) (hI : I.card = s) (K : Finset (Fin b)) (hK : K.card = s) : R :=
  (M.submatrix (I.orderEmbOfFin hI) (K.orderEmbOfFin hK)).det

/-- Shift subset T2 of Fin (n-k-1) into Fin n by adding k+1, and form T1 U (T2 + k + 1). -/
def combineSubsets {n k : ℕ} (hk : k + 1 ≤ n)
    (T1 : Finset (Fin (k + 1))) (T2 : Finset (Fin (n - k - 1))) : Finset (Fin n) :=
  T1.map ⟨fun x => ⟨x.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩ ∪
  T2.map ⟨fun y => ⟨y.val + (k + 1), by omega⟩, fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp at this; omega)⟩

theorem card_combineSubsets {n k : ℕ} (hk : k + 1 ≤ n)
    (T1 : Finset (Fin (k + 1))) (T2 : Finset (Fin (n - k - 1))) :
    (combineSubsets hk T1 T2).card = T1.card + T2.card := by
  unfold combineSubsets
  rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [Finset.mem_map] at hx1 hx2
  rcases hx1 with ⟨a, _, rfl⟩
  rcases hx2 with ⟨b, _, hb⟩
  have hval : b.val + (k + 1) = a.val := congrArg Fin.val hb
  have ha := a.isLt
  omega

/-- Generic r x n matrix of indeterminates C_{i,j} over Fqm. -/
noncomputable def genericC (Fqm : Type*) [CommRing Fqm] (r n : ℕ) :
    Matrix (Fin r) (Fin n) (MvPolynomial (Fin r × Fin n) Fqm) :=
  fun i j => MvPolynomial.X (i, j)

/-- The unfolded MaxMin matrix over Fq from Section 4.1. -/
noncomputable def maxMinMatrix {Fq Fqm : Type*} [Field Fq] [Field Fqm] [Algebra Fq Fqm]
    {m n k : ℕ} (r : ℕ) (b : Module.Basis (Fin m) Fq Fqm) (hk : k + 1 ≤ n)
    (R : Matrix (Fin (k + 1)) (Fin (n - k - 1)) Fqm) :
    Matrix ({J : Finset (Fin (n - k - 1)) // J.card = r} × Fin m)
      {T : Finset (Fin n) // T.card = r} Fq :=
  fun Ji T =>
    b.repr
      (((systematicParityCheck hk R)ᵀ.submatrix
        (T.val.orderEmbOfFin T.prop) (Ji.1.val.orderEmbOfFin Ji.1.prop)).det)
      Ji.2

/-- The initial r columns {0, ..., r-1} as a subtype of r-subsets of Fin n. -/
def initCols {r n : ℕ} (hrn : r ≤ n) : {T : Finset (Fin n) // T.card = r} :=
  ⟨Finset.univ.filter (fun x : Fin n => x.val < r), by
    have hbij : Finset.univ.filter (fun x : Fin n => x.val < r) =
        Finset.univ.map ⟨fun i : Fin r => (⟨i.val, by omega⟩ : Fin n),
          fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · intro hx; exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
      · rintro ⟨i, hi⟩
        have hval : i.val = x.val := congrArg Fin.val hi
        omega
    rw [hbij, Finset.card_map, Finset.card_fin]⟩

/-- The r-subset ({0..r-1} \ {i}) U {r + j} corresponding to {1..r}\{i} U {j'}. -/
def replaceCol {r n : ℕ} (hrn : r ≤ n) (i : Fin r) (j : Fin (n - r)) :
    {T : Finset (Fin n) // T.card = r} :=
  ⟨(Finset.univ.filter (fun x : Fin n => x.val < r ∧ x.val ≠ i.val)) ∪
      {⟨r + j.val, by omega⟩}, by
    have hdisj : Disjoint
        (Finset.univ.filter (fun x : Fin n => x.val < r ∧ x.val ≠ i.val))
        {⟨r + j.val, by omega⟩} := by
      rw [Finset.disjoint_singleton_right]
      simp
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    have hfilt : Finset.univ.filter (fun x : Fin n => x.val < r ∧ x.val ≠ i.val) =
        (Finset.univ.erase i).map ⟨fun u : Fin r => (⟨u.val, by omega⟩ : Fin n),
          fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_erase,
        and_true, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨x.val, h1⟩, fun h => h2 (congrArg Fin.val h), Fin.ext rfl⟩
      · rintro ⟨u, hu, hu_eq⟩
        have hval : u.val = x.val := congrArg Fin.val hu_eq
        exact ⟨by omega, fun h => hu (Fin.ext (by omega))⟩
    rw [hfilt, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    have hi := i.isLt
    omega⟩

/-- Stack b rows r_{j_1}, ..., r_{j_b} on top of an r x n matrix C. -/
def stackRows {R : Type*} {m n r b : ℕ}
    (rRows : Fin m → Fin n → R) (C : Matrix (Fin r) (Fin n) R)
    (j : Fin b → Fin m) : Matrix (Fin (b + r)) (Fin n) R :=
  fun u col =>
    if h : u.val < b then rRows (j ⟨u.val, h⟩) col
    else C ⟨u.val - b, by omega⟩ col

/-- Standard integer generalized binomial coefficient (a choose r). -/
def intChoose (a : ℤ) (r : ℕ) : ℤ :=
  (∏ j ∈ Finset.range r, (a - (j : ℤ))) / (Nat.factorial r : ℤ)

/-- Erase position t from an (r+1)-subset J of Fin n to get an r-subset. -/
def erasePos {n r : ℕ} (J : {J : Finset (Fin n) // J.card = r + 1}) (t : Fin (r + 1)) :
    {T : Finset (Fin n) // T.card = r} :=
  ⟨J.val.erase (J.val.orderEmbOfFin J.prop t), by
    rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J.val J.prop t), J.prop]
    omega⟩

/-- Support Minors b=1 equation in variables x_i (Sum.inl) and c_T (Sum.inr). -/
noncomputable def supportMinorsEq1 {Fq : Type*} [CommRing Fq] {m n K : ℕ} (r : ℕ)
    (M : Fin K → Matrix (Fin m) (Fin n) Fq) (j : Fin m)
    (J : {J : Finset (Fin n) // J.card = r + 1}) :
    MvPolynomial (Fin K ⊕ {T : Finset (Fin n) // T.card = r}) Fq :=
  ∑ t : Fin (r + 1),
    ((-1 : Fq) ^ t.val) •
      ((∑ i : Fin K,
          MvPolynomial.C (M i j (J.val.orderEmbOfFin J.prop t)) *
          MvPolynomial.X (Sum.inl i)) *
       MvPolynomial.X (Sum.inr (erasePos J t)))

/-- Homogeneous x-monomial corresponding to a multiset of size d in Fin K. -/
noncomputable def xMonomial {Fq : Type*} [CommRing Fq] {n r K d : ℕ}
    (α : Sym (Fin K) d) :
    MvPolynomial (Fin K ⊕ {T : Finset (Fin n) // T.card = r}) Fq :=
  (α.val.map (fun i => MvPolynomial.X (Sum.inl i))).prod

/-- Degree-b Support Minors equation obtained by multiplying a b=1 equation by a degree-(b-1) x-monomial. -/
noncomputable def supportMinorsDegEq {Fq : Type*} [CommRing Fq] {m n K : ℕ} (r : ℕ)
    (M : Fin K → Matrix (Fin m) (Fin n) Fq) (b : ℕ)
    (β : Sym (Fin K) (b - 1)) (j : Fin m)
    (J : {J : Finset (Fin n) // J.card = r + 1}) :
    MvPolynomial (Fin K ⊕ {T : Finset (Fin n) // T.card = r}) Fq :=
  xMonomial β * supportMinorsEq1 r M j J

/-- Exponent vector for the monomial x^α c_T. -/
noncomputable def monOfDeg {n r K d : ℕ} (α : Sym (Fin K) d)
    (T : {T : Finset (Fin n) // T.card = r}) :
    (Fin K ⊕ {T : Finset (Fin n) // T.card = r}) →₀ ℕ :=
  (α.val.map (fun i => Finsupp.single (Sum.inl i) 1)).sum + Finsupp.single (Sum.inr T) 1

/-- Linearized coefficient matrix of degree-b Support Minors equations on degree-b monomials x^α c_T. -/
noncomputable def supportMinorsLinMatrix {Fq : Type*} [CommRing Fq] {m n K : ℕ} (r : ℕ)
    (M : Fin K → Matrix (Fin m) (Fin n) Fq) (b : ℕ) :
    Matrix (Sym (Fin K) (b - 1) × Fin m × {J : Finset (Fin n) // J.card = r + 1})
      (Sym (Fin K) b × {T : Finset (Fin n) // T.card = r}) Fq :=
  fun row col =>
    (supportMinorsDegEq r M b row.1 row.2.1 row.2.2).coeff (monOfDeg col.1 col.2)

/-! Formalized Claims -/

/-- Proposition 1: Maximal minors of C * H^T are all equal to 0. -/
def claim_1 : Prop :=
  ∀ (Fq Fqm : Type) [Field Fq] [Fintype Fq] [Field Fqm] [Fintype Fqm] [Algebra Fq Fqm]
    (m n k r : ℕ) (α : Fqm) (b : Module.Basis (Fin m) Fq Fqm)
    (_hb : ∀ i : Fin m, b i = α ^ (i : ℕ))
    (H : Matrix (Fin (n - k - 1)) (Fin n) Fqm)
    (S : Matrix (Fin m) (Fin r) Fq)
    (C : Matrix (Fin r) (Fin n) Fq)
    (e : Fin n → Fqm)
    (_he_ne : e ≠ 0)
    (_he_eq : e = ((fun i : Fin m => α ^ (i : ℕ)) ᵥ* S.map (algebraMap Fq Fqm)) ᵥ*
      C.map (algebraMap Fq Fqm))
    (_he_rank : rankWeight b e = r)
    (_he_parity : e ᵥ* Hᵀ = 0)
    (J : Finset (Fin (n - k - 1))) (hJ : J.card = r),
    colMinor (C.map (algebraMap Fq Fqm) * Hᵀ) J hJ = 0

/-- Proposition 2: Formula and degree r for the polynomials P_J in MaxMinors(C * H^T). -/
def claim_2 : Prop :=
  ∀ (Fqm : Type) [Field Fqm] [Fintype Fqm]
    (n k r : ℕ) (hk : k + 1 ≤ n)
    (R : Matrix (Fin (k + 1)) (Fin (n - k - 1)) Fqm),
    Fintype.card {J : Finset (Fin (n - k - 1)) // J.card = r} = Nat.choose (n - k - 1) r ∧
    ∃ σ : Finset (Fin (n - k - 1)) → Finset (Fin (n - k - 1)) → ℤ,
      ∀ (J : Finset (Fin (n - k - 1))) (hJ : J.card = r),
        let PJ := colMinor
          (genericC Fqm r n * ((systematicParityCheck hk R)ᵀ.map MvPolynomial.C)) J hJ
        PJ.totalDegree = r ∧
        PJ = ∑ T1 ∈ Finset.univ.powerset,
               ∑ T2 ∈ J.powerset,
                 if hcard : T2 ⊆ J ∧ T1.card + T2.card = r then
                   MvPolynomial.C
                     (((-1 : Fqm) ^ (σ J T2)) *
                       subMinor R T1 rfl (J \ T2) (by
                         rw [Finset.card_sdiff_of_subset hcard.1, hJ]; omega)) *
                   colMinor (genericC Fqm r n) (combineSubsets hk T1 T2)
                     (by rw [card_combineSubsets, hcard.2])
                 else 0

/-- Proposition 3: V_Fq(F_M) equals the projection of V_Fq(F_C) when e is uniquely decoded of rank r. -/
def claim_3 : Prop :=
  ∀ (Fq Fqm : Type) [Field Fq] [Fintype Fq] [Field Fqm] [Fintype Fqm] [Algebra Fq Fqm]
    (m n k r : ℕ) (_hm : 1 ≤ m) (hr : 1 ≤ r) (hrn : r ≤ n) (hk : k + 1 ≤ n)
    (_hrd : r ≤ n - k - 1)
    (α : Fqm) (_hprim : IsPrimitiveRoot α (Fintype.card Fqm - 1))
    (b : Module.Basis (Fin m) Fq Fqm) (_hb : ∀ i : Fin m, b i = α ^ (i : ℕ))
    (Ccode : Submodule Fqm (Fin n → Fqm)) (_hdim : Module.finrank Fqm Ccode = k)
    (y c e : Fin n → Fqm) (_hc : c ∈ Ccode) (_hy : y = c + e) (_hrank : rankWeight b e = r)
    (_huniq : ∀ c' ∈ Ccode, ∀ e' : Fin n → Fqm,
      y = c' + e' → rankWeight b e' ≤ r → c' = c ∧ e' = e)
    (R : Matrix (Fin (k + 1)) (Fin (n - k - 1)) Fqm)
    (_hH : ∀ v : Fin n → Fqm,
      v ᵥ* (systematicParityCheck hk R)ᵀ = 0 ↔ v ∈ Ccode ⊔ Submodule.span Fqm {y}),
    {C' : Matrix (Fin r) (Fin (n - r)) Fq |
      ((specC hrn C').map (algebraMap Fq Fqm) * (systematicParityCheck hk R)ᵀ).rank < r} =
    {C' : Matrix (Fin r) (Fin (n - r)) Fq |
      ∃ S' : Matrix (Fin m) (Fin (r - 1)) Fq,
        ((fun i : Fin m => α ^ (i : ℕ)) ᵥ* (specS hr S').map (algebraMap Fq Fqm)) ᵥ*
          ((specC hrn C').map (algebraMap Fq Fqm) * (systematicParityCheck hk R)ᵀ) = 0}

/-- Proposition 4: Unique normalized right kernel vector of MaxMin recovers c_T and C_{i,j}. -/
def claim_4 : Prop :=
  ∀ (Fq Fqm : Type) [Field Fq] [Fintype Fq] [Field Fqm] [Fintype Fqm] [Algebra Fq Fqm]
    (m n k r : ℕ) (hk : k + 1 ≤ n) (hrn : r ≤ n)
    (α : Fqm) (b : Module.Basis (Fin m) Fq Fqm) (_hb : ∀ i : Fin m, b i = α ^ (i : ℕ))
    (R : Matrix (Fin (k + 1)) (Fin (n - k - 1)) Fqm)
    (C' : Matrix (Fin r) (Fin (n - r)) Fq)
    (_hsol : ∀ (J : Finset (Fin (n - k - 1))) (hJ : J.card = r),
      colMinor ((specC hrn C').map (algebraMap Fq Fqm) * (systematicParityCheck hk R)ᵀ) J hJ = 0)
    (_hrank : (maxMinMatrix r b hk R).rank = Nat.choose n r - 1),
    (∃! v : {T : Finset (Fin n) // T.card = r} → Fq,
      (maxMinMatrix r b hk R) *ᵥ v = 0 ∧ v (initCols hrn) = 1) ∧
    (∀ v : {T : Finset (Fin n) // T.card = r} → Fq,
      (maxMinMatrix r b hk R) *ᵥ v = 0 → v (initCols hrn) = 1 →
      (∀ T : {T : Finset (Fin n) // T.card = r},
        v T = colMinor (specC hrn C') T.val T.prop) ∧
      (∀ (i : Fin r) (j : Fin (n - r)),
        C' i j = (-1 : Fq) ^ (r + (i.val + 1)) * v (replaceCol hrn i j)))

/-- Proposition 6: Symmetric tensor contraction of (r+b) x (r+b) minors vanishes for b >= 2. -/
def claim_5 : Prop :=
  ∀ (Fq : Type) [Field Fq] [Fintype Fq]
    (m n r K b : ℕ) (_hb : 2 ≤ b)
    (M : Fin K → Matrix (Fin m) (Fin n) Fq)
    (S : (Fin b → Fin m) → Fq)
    (_hS : ∀ (σ : Equiv.Perm (Fin b)) (j : Fin b → Fin m), S (j ∘ σ) = S j)
    (J : Finset (Fin n)) (hJ : J.card = b + r),
    let rRows : Fin m → Fin n → MvPolynomial (Fin K ⊕ (Fin r × Fin n)) Fq :=
      fun u v => ∑ i : Fin K, MvPolynomial.X (Sum.inl i) * MvPolynomial.C (M i u v)
    let Cmat : Matrix (Fin r) (Fin n) (MvPolynomial (Fin K ⊕ (Fin r × Fin n)) Fq) :=
      fun u v => MvPolynomial.X (Sum.inr (u, v))
    (∑ j : Fin b → Fin m,
      MvPolynomial.C (S j) * colMinor (stackRows rRows Cmat j) J hJ) = 0

/-- Section 1 (Lead 3): Printed definition of puncturing parameter p over {1..n}. -/
def claim_6 : Prop :=
  ∀ (m n k r : ℕ), 1 ≤ m → 1 ≤ r → k + 1 + r ≤ n →
    m * Nat.choose (n - k - 1) r + 1 ≥ Nat.choose n r →
    ∃ p : ℕ,
      IsGreatest
        {i : ℕ | 1 ≤ i ∧ i ≤ n ∧
          (m : ℤ) * intChoose ((n : ℤ) - i - k - 1) r ≥ intChoose ((n : ℤ) - i) r - 1} p

/-- Table 1 (Lead 2): Loidreau (128, 120, 80, 4) printed puncturing parameter p = 43. -/
def claim_7 : Prop :=
  IsGreatest
    {p : ℕ | p + 80 + 1 ≤ 120 ∧
      128 * Nat.choose (120 - p - 80 - 1) 4 + 1 ≥ Nat.choose (120 - p) 4}
    43

/-- Section 5.8, Eq. (31) (Lead 1): Monomials x^α c_T in degree-b Support Minors linearization have x-degree b-1. -/
def claim_8 : Prop :=
  ∀ (Fq : Type) [Field Fq] [Fintype Fq]
    (m n r K b : ℕ) (_hb : 1 ≤ b) (_hqb : b < Fintype.card Fq) (_hbr : b < r + 2)
    (_hm : 1 ≤ m) (_hK : 1 ≤ K) (_hrn : r + 1 ≤ n)
    (M : Fin K → Matrix (Fin m) (Fin n) Fq)
    (_hsol : ∃ x : Fin K → Fq, x ≠ 0 ∧ (∑ i : Fin K, x i • M i).rank ≤ r)
    (_hlin : Module.finrank Fq (LinearMap.ker (supportMinorsLinMatrix r M b).mulVecLin) = 1)
    (β : Sym (Fin K) (b - 1)) (j : Fin m)
    (J : {J : Finset (Fin n) // J.card = r + 1})
    (mon : (Fin K ⊕ {T : Finset (Fin n) // T.card = r}) →₀ ℕ),
    mon ∈ (supportMinorsDegEq r M b β j J).support →
    (∑ i : Fin K, mon (Sum.inl i)) = b - 1

/-! Proofs and Refutations -/

/-- Proof of Proposition 1. -/
theorem prove_claim_1 : claim_1 := by
  intro Fq Fqm _ _ _ _ _ m n k r α b _ H S C e he_ne he_eq _ he_parity J hJ
  set e' : Fin r → Fqm := (fun i : Fin m => α ^ (i : ℕ)) ᵥ* S.map (algebraMap Fq Fqm)
  have he'_ne : e' ≠ 0 := by
    intro h0
    apply he_ne
    rw [he_eq, h0, Matrix.zero_vecMul]
  have hmul : e' ᵥ* ((C.map (algebraMap Fq Fqm) * Hᵀ).submatrix id (J.orderEmbOfFin hJ)) = 0 := by
    ext t
    have h0 := congrFun he_parity (J.orderEmbOfFin hJ t)
    rw [he_eq, Matrix.vecMul_vecMul] at h0
    simpa [Matrix.vecMul, dotProduct, Matrix.submatrix_apply] using h0
  by_contra hdet
  have hunit : IsUnit ((C.map (algebraMap Fq Fqm) * Hᵀ).submatrix id (J.orderEmbOfFin hJ)).det :=
    IsUnit.mk0 _ hdet
  have h0 : e' = 0 := by
    have h1 := congrArg (fun v => v ᵥ*
      ((C.map (algebraMap Fq Fqm) * Hᵀ).submatrix id (J.orderEmbOfFin hJ))⁻¹) hmul
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hunit, Matrix.vecMul_one,
      Matrix.zero_vecMul] at h1
    exact h1
  exact he'_ne h0

/-- Helper: Cauchy-Binet formula for an r x n matrix times an n x r matrix. -/
theorem det_mul_rect {R : Type*} [CommRing R] {r n : ℕ}
    (A : Matrix (Fin r) (Fin n) R) (B : Matrix (Fin n) (Fin r) R) :
    (A * B).det =
      ∑ T : {T : Finset (Fin n) // T.card = r},
        (A.submatrix id (T.val.orderEmbOfFin T.prop)).det *
        (B.submatrix (T.val.orderEmbOfFin T.prop) id).det := by
  classical
  rw [Matrix.det_apply]
  have hstep1 :
      (∑ σ : Equiv.Perm (Fin r),
        Equiv.Perm.sign σ • ∏ i : Fin r, (A * B) (σ i) i) =
      ∑ f : Fin r → Fin n,
        (A.submatrix id f).det * ∏ i : Fin r, B (f i) i := by
    have hexp : ∀ σ : Equiv.Perm (Fin r),
        ∏ i : Fin r, (A * B) (σ i) i =
        ∑ f : Fin r → Fin n, (∏ i : Fin r, A (σ i) (f i)) * (∏ i : Fin r, B (f i) i) := by
      intro σ
      simp_rw [Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]
    simp_rw [hexp, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.det_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Matrix.submatrix_apply, Units.smul_def, zsmul_eq_mul, mul_assoc]
  rw [hstep1]
  have hzero : ∀ f : Fin r → Fin n, ¬ Function.Injective f →
      (A.submatrix id f).det * ∏ i : Fin r, B (f i) i = 0 := by
    intro f hni
    rw [Function.Injective] at hni
    push_neg at hni
    rcases hni with ⟨i, j, hij, hne⟩
    have hd : (A.submatrix id f).det = 0 :=
      Matrix.det_zero_of_column_eq hne (by intro u; simp [Matrix.submatrix_apply, hij])
    rw [hd, zero_mul]
  rw [← Finset.sum_filter_of_ne (p := fun f => Function.Injective f) (by
    intro f _ hne
    by_contra hni
    exact hne (hzero f hni))]
  let g : ({T : Finset (Fin n) // T.card = r} × Equiv.Perm (Fin r)) → (Fin r → Fin n) :=
    fun p => (p.1.val.orderEmbOfFin p.1.prop) ∘ p.2
  have hg_inj : Function.Injective g := by
    rintro ⟨⟨T1, hT1⟩, τ1⟩ ⟨⟨T2, hT2⟩, τ2⟩ h
    have himg : T1 = T2 := by
      have h1 : Finset.univ.image (g (⟨T1, hT1⟩, τ1)) = T1 := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, g, Function.comp_apply]
        constructor
        · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem T1 hT1 _
        · intro hx
          obtain ⟨k, hk⟩ : x ∈ Set.range (T1.orderEmbOfFin hT1) := by
            rw [Finset.range_orderEmbOfFin]; exact hx
          exact ⟨τ1.symm k, by simp [hk]⟩
      have h2 : Finset.univ.image (g (⟨T2, hT2⟩, τ2)) = T2 := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, g, Function.comp_apply]
        constructor
        · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem T2 hT2 _
        · intro hx
          obtain ⟨k, hk⟩ : x ∈ Set.range (T2.orderEmbOfFin hT2) := by
            rw [Finset.range_orderEmbOfFin]; exact hx
          exact ⟨τ2.symm k, by simp [hk]⟩
      rw [← h1, h, h2]
    subst himg
    have hτ : τ1 = τ2 := by
      apply Equiv.ext
      intro i
      have hi := congrFun h i
      exact (T1.orderEmbOfFin hT1).injective hi
    subst hτ
    rfl
  have hbij :
      (Finset.univ.filter (fun f : Fin r → Fin n => Function.Injective f)) =
      Finset.univ.image g := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hf
      let T : Finset (Fin n) := Finset.univ.image f
      have hT : T.card = r := by
        rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
      let e := T.orderEmbOfFin hT
      have hmem : ∀ i : Fin r, ∃ k : Fin r, e k = f i := by
        intro i
        have hfi : f i ∈ (T : Set (Fin n)) := Finset.mem_image_of_mem f (Finset.mem_univ i)
        rw [← Finset.range_orderEmbOfFin T hT] at hfi
        exact hfi
      choose τ hτ using hmem
      have hτ_inj : Function.Injective τ := by
        intro a b hab
        apply hf
        rw [← hτ a, ← hτ b, hab]
      let σ : Equiv.Perm (Fin r) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj)
      refine ⟨(⟨T, hT⟩, σ), ?_⟩
      funext i
      exact hτ i
    · rintro ⟨⟨⟨T, hT⟩, τ⟩, rfl⟩
      exact (T.orderEmbOfFin hT).injective.comp τ.injective
  rw [hbij, Finset.sum_image (fun a _ b _ h => hg_inj h)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Matrix.det_apply (M := B.submatrix (T.val.orderEmbOfFin T.prop) id), Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hsub : A.submatrix id (g (T, τ)) = (A.submatrix id (T.val.orderEmbOfFin T.prop)).submatrix id τ := by
    ext u v; rfl
  rw [hsub, Matrix.det_permute']
  simp [Matrix.submatrix_apply, g, Units.smul_def, zsmul_eq_mul, mul_assoc, mul_left_comm, mul_comm]

/-- Helper: Membership lemma for splitPerm target. -/
theorem splitPerm_mem {d r : ℕ} (J : Finset (Fin d)) (hJ : J.card = r)
    (T2 : Finset (Fin d)) (hsub : T2 ⊆ J) (u : Fin r) :
    ∃ k : Fin r, J.orderEmbOfFin hJ k =
      if h : u.val < (J \ T2).card then (J \ T2).orderEmbOfFin rfl ⟨u.val, h⟩
      else T2.orderEmbOfFin rfl ⟨u.val - (J \ T2).card, by
        have := Finset.card_sdiff_of_subset hsub
        have := Finset.card_le_card hsub
        omega⟩ := by
  have hcard : (J \ T2).card + T2.card = r := by
    rw [Finset.card_sdiff_of_subset hsub, hJ]
    have := Finset.card_le_card hsub
    omega
  have ht :
      (if h : u.val < (J \ T2).card then (J \ T2).orderEmbOfFin rfl ⟨u.val, h⟩
      else T2.orderEmbOfFin rfl ⟨u.val - (J \ T2).card, by omega⟩) ∈ (J : Set (Fin d)) := by
    split_ifs with h
    · exact Finset.sdiff_subset (Finset.orderEmbOfFin_mem (J \ T2) rfl _)
    · exact hsub (Finset.orderEmbOfFin_mem T2 rfl _)
  rw [← Finset.range_orderEmbOfFin J hJ] at ht
  exact ht

/-- Helper: Canonical permutation placing J \ T2 before T2 inside J. -/
noncomputable def splitPerm {d r : ℕ} (J : Finset (Fin d)) (hJ : J.card = r)
    (T2 : Finset (Fin d)) (hsub : T2 ⊆ J) : Equiv.Perm (Fin r) := by
  classical
  have hcard : (J \ T2).card + T2.card = r := by
    rw [Finset.card_sdiff_of_subset hsub, hJ]
    have := Finset.card_le_card hsub
    omega
  let eJ := J.orderEmbOfFin hJ
  let e1 := (J \ T2).orderEmbOfFin rfl
  let e2 := T2.orderEmbOfFin rfl
  let f : Fin r → Fin r := fun u => Classical.choose (splitPerm_mem J hJ T2 hsub u)
  have hf_spec : ∀ u, eJ (f u) =
      if h : u.val < (J \ T2).card then e1 ⟨u.val, h⟩
      else e2 ⟨u.val - (J \ T2).card, by omega⟩ :=
    fun u => Classical.choose_spec (splitPerm_mem J hJ T2 hsub u)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hEq := (hf_spec a).symm.trans ((congrArg eJ hab).trans (hf_spec b))
    split_ifs at hEq with ha hb hb
    · have hfin := e1.injective hEq
      exact Fin.ext (Fin.mk.inj hfin)
    · exfalso
      have h1 := Finset.orderEmbOfFin_mem (J \ T2) rfl ⟨a.val, ha⟩
      have h2 := Finset.orderEmbOfFin_mem T2 rfl ⟨b.val - (J \ T2).card, by omega⟩
      rw [hEq] at h1
      exact (Finset.mem_sdiff.mp h1).2 h2
    · exfalso
      have h1 := Finset.orderEmbOfFin_mem T2 rfl ⟨a.val - (J \ T2).card, by omega⟩
      have h2 := Finset.orderEmbOfFin_mem (J \ T2) rfl ⟨b.val, hb⟩
      rw [← hEq] at h2
      exact (Finset.mem_sdiff.mp h2).2 h1
    · have hfin := e2.injective hEq
      have hval : a.val - (J \ T2).card = b.val - (J \ T2).card := congrArg Fin.val hfin
      exact Fin.ext (by omega)
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)

theorem splitPerm_apply {d r : ℕ} (J : Finset (Fin d)) (hJ : J.card = r)
    (T2 : Finset (Fin d)) (hsub : T2 ⊆ J) (u : Fin r) :
    J.orderEmbOfFin hJ (splitPerm J hJ T2 hsub u) =
      if h : u.val < (J \ T2).card then (J \ T2).orderEmbOfFin rfl ⟨u.val, h⟩
      else T2.orderEmbOfFin rfl ⟨u.val - (J \ T2).card, by
        have := Finset.card_sdiff_of_subset hsub
        have := Finset.card_le_card hsub
        omega⟩ := by
  classical
  exact Classical.choose_spec (splitPerm_mem J hJ T2 hsub u)

/-- Helper: Sign exponent sigma(J, T2) for Proposition 2. -/
noncomputable def sigmaExp {d : ℕ} (J T2 : Finset (Fin d)) : ℤ :=
  if hsub : T2 ⊆ J then
    (if Equiv.Perm.sign (splitPerm J rfl T2 hsub) = 1 then 0 else 1) + ((J.card - T2.card : ℕ) : ℤ)
  else 0

/-- Helper: Order embedding of combineSubsets splits into T1 followed by shifted T2. -/
theorem orderEmbOfFin_combineSubsets {n k r : ℕ} (hk : k + 1 ≤ n)
    (T1 : Finset (Fin (k + 1))) (T2 : Finset (Fin (n - k - 1)))
    (hcard : T1.card + T2.card = r) (u : Fin r) :
    (combineSubsets hk T1 T2).orderEmbOfFin (by rw [card_combineSubsets, hcard]) u =
      if h : u.val < T1.card then
        ⟨(T1.orderEmbOfFin rfl ⟨u.val, h⟩).val, by omega⟩
      else
        ⟨(T2.orderEmbOfFin rfl ⟨u.val - T1.card, by omega⟩).val + (k + 1), by omega⟩ := by
  let g : Fin r → Fin n := fun v =>
    if h : v.val < T1.card then
      ⟨(T1.orderEmbOfFin rfl ⟨v.val, h⟩).val, by omega⟩
    else
      ⟨(T2.orderEmbOfFin rfl ⟨v.val - T1.card, by omega⟩).val + (k + 1), by omega⟩
  have hg_mono : StrictMono g := by
    intro a b hab
    dsimp [g]
    split_ifs with ha hb hb
    · change (T1.orderEmbOfFin rfl ⟨a.val, ha⟩).val < (T1.orderEmbOfFin rfl ⟨b.val, hb⟩).val
      exact (T1.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hab)
    · change (T1.orderEmbOfFin rfl ⟨a.val, ha⟩).val <
        (T2.orderEmbOfFin rfl ⟨b.val - T1.card, by omega⟩).val + (k + 1)
      have := (T1.orderEmbOfFin rfl ⟨a.val, ha⟩).isLt
      omega
    · omega
    · change (T2.orderEmbOfFin rfl ⟨a.val - T1.card, by omega⟩).val + (k + 1) <
        (T2.orderEmbOfFin rfl ⟨b.val - T1.card, by omega⟩).val + (k + 1)
      have hlt : (T2.orderEmbOfFin rfl ⟨a.val - T1.card, by omega⟩) <
          (T2.orderEmbOfFin rfl ⟨b.val - T1.card, by omega⟩) :=
        (T2.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))
      exact Nat.add_lt_add_right hlt (k + 1)
  let emb : Fin r ↪o Fin n := OrderEmbedding.ofStrictMono g hg_mono
  have hrange : Set.range emb = (combineSubsets hk T1 T2 : Set (Fin n)) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe, combineSubsets, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨v, rfl⟩
      dsimp [emb, g]
      split_ifs with hv
      · left; exact ⟨T1.orderEmbOfFin rfl ⟨v.val, hv⟩, Finset.orderEmbOfFin_mem T1 rfl _, rfl⟩
      · right; exact ⟨T2.orderEmbOfFin rfl ⟨v.val - T1.card, by omega⟩,
          Finset.orderEmbOfFin_mem T2 rfl _, rfl⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · have ha' : a ∈ Set.range (T1.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact ha
        rcases ha' with ⟨i, hi⟩
        refine ⟨⟨i.val, by omega⟩, ?_⟩
        simp only [emb, OrderEmbedding.coe_ofStrictMono, g, i.isLt, dite_true, hi]
        rfl
      · have hb' : b ∈ Set.range (T2.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hb
        rcases hb' with ⟨j, hj⟩
        refine ⟨⟨T1.card + j.val, by omega⟩, ?_⟩
        have hnot : ¬ (T1.card + j.val < T1.card) := by omega
        have hsub : T1.card + j.val - T1.card = j.val := by omega
        apply Fin.ext
        change (g ⟨T1.card + j.val, by omega⟩).val = b.val + (k + 1)
        simp only [g, hnot, dite_false]
        have hj' : (⟨T1.card + j.val - T1.card, by omega⟩ : Fin T2.card) = j := Fin.ext hsub
        rw [hj', hj]
  have heq : (combineSubsets hk T1 T2).orderEmbOfFin (by rw [card_combineSubsets, hcard]) = emb := by
    exact (Finset.orderEmbOfFin_unique' (by rw [card_combineSubsets, hcard]) (f := emb) (fun v => by
      rw [← Finset.mem_coe, ← hrange]; exact Set.mem_range_self v)).symm
  rw [heq]
  rfl

/-- Helper: Determinant of the submatrix of H^T on rows T and columns J. -/
theorem det_submatrix_systematicH {Fqm : Type*} [Field Fqm] {n k r : ℕ} (hk : k + 1 ≤ n)
    (R : Matrix (Fin (k + 1)) (Fin (n - k - 1)) Fqm)
    (T1 : Finset (Fin (k + 1))) (T2 : Finset (Fin (n - k - 1)))
    (hcard : T1.card + T2.card = r)
    (J : Finset (Fin (n - k - 1))) (hJ : J.card = r) :
    ((systematicParityCheck hk R)ᵀ.submatrix
      ((combineSubsets hk T1 T2).orderEmbOfFin (by rw [card_combineSubsets, hcard]))
      (J.orderEmbOfFin hJ)).det =
    if hsub : T2 ⊆ J then
      ((-1 : Fqm) ^ (sigmaExp J T2)) *
        subMinor R T1 rfl (J \ T2) (by rw [Finset.card_sdiff_of_subset hsub, hJ]; omega)
    else 0 := by
  classical
  split_ifs with hsub
  · set M := (systematicParityCheck hk R)ᵀ.submatrix
      ((combineSubsets hk T1 T2).orderEmbOfFin (by rw [card_combineSubsets, hcard]))
      (J.orderEmbOfFin hJ)
    let π := splitPerm J hJ T2 hsub
    have hperm : (M.submatrix id π).det = (Equiv.Perm.sign π : Fqm) * M.det := by
      rw [Matrix.det_permute']
    have hs : (J \ T2).card = T1.card := by
      rw [Finset.card_sdiff_of_subset hsub, hJ]; omega
    let eqv : Fin T1.card ⊕ Fin T2.card ≃ Fin r :=
      finSumFinEquiv.trans (finCongr hcard)
    have hdet_eqv : (M.submatrix id π).det = ((M.submatrix id π).submatrix eqv eqv).det :=
      (Matrix.det_submatrix_equiv_self eqv (M.submatrix id π)).symm
    have hblocks : (M.submatrix id π).submatrix eqv eqv =
        Matrix.fromBlocks
          ((-R).submatrix (T1.orderEmbOfFin rfl) ((J \ T2).orderEmbOfFin hs))
          ((-R).submatrix (T1.orderEmbOfFin rfl) (T2.orderEmbOfFin rfl))
          0
          1 := by
      ext (a | a) (b | b)
      · simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₁, M,
          Matrix.transpose_apply, systematicParityCheck, Matrix.neg_apply]
        have ha_val : (eqv (Sum.inl a)).val = a.val := by simp [eqv, finSumFinEquiv]
        have hb_val : (eqv (Sum.inl b)).val = b.val := by simp [eqv, finSumFinEquiv]
        rw [orderEmbOfFin_combineSubsets hk T1 T2 hcard, splitPerm_apply J hJ T2 hsub]
        have ha_lt : (eqv (Sum.inl a)).val < T1.card := by omega
        have hb_lt : (eqv (Sum.inl b)).val < (J \ T2).card := by omega
        simp only [ha_lt, hb_lt, dite_true]
        have hlt_k : (T1.orderEmbOfFin rfl ⟨(eqv (Sum.inl a)).val, ha_lt⟩).val < k + 1 :=
          (T1.orderEmbOfFin rfl _).isLt
        simp only [hlt_k, dite_true]
        have ha_fin : (⟨(eqv (Sum.inl a)).val, ha_lt⟩ : Fin T1.card) = a := Fin.ext ha_val
        have hb_emb : (J \ T2).orderEmbOfFin rfl ⟨(eqv (Sum.inl b)).val, hb_lt⟩ =
            (J \ T2).orderEmbOfFin hs b := by
          let fcast : Fin T1.card ↪o Fin (n - k - 1) :=
            (Fin.castOrderIso hs.symm).toOrderEmbedding.trans ((J \ T2).orderEmbOfFin rfl)
          have hcast : (J \ T2).orderEmbOfFin hs = fcast := by
            exact (Finset.orderEmbOfFin_unique' hs (f := fcast)
              (fun x => Finset.orderEmbOfFin_mem (J \ T2) rfl _)).symm
          rw [hcast]
          simp only [fcast, RelEmbedding.trans_apply, RelIso.coe_toRelEmbedding,
            Fin.castOrderIso_apply]
          exact congrArg ((J \ T2).orderEmbOfFin rfl) (Fin.ext (by simpa using hb_val))
        rw [show (⟨(T1.orderEmbOfFin rfl ⟨(eqv (Sum.inl a)).val, ha_lt⟩).val, hlt_k⟩ : Fin (k + 1)) =
          T1.orderEmbOfFin rfl a from Fin.ext (by simp [ha_fin]), hb_emb]
      · simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₂, M,
          Matrix.transpose_apply, systematicParityCheck, Matrix.neg_apply]
        have ha_val : (eqv (Sum.inl a)).val = a.val := by simp [eqv, finSumFinEquiv]
        have hb_val : (eqv (Sum.inr b)).val = T1.card + b.val := by simp [eqv, finSumFinEquiv]
        rw [orderEmbOfFin_combineSubsets hk T1 T2 hcard, splitPerm_apply J hJ T2 hsub]
        have ha_lt : (eqv (Sum.inl a)).val < T1.card := by omega
        have hb_not : ¬ (eqv (Sum.inr b)).val < (J \ T2).card := by omega
        simp only [ha_lt, hb_not, dite_true, dite_false]
        have hlt_k : (T1.orderEmbOfFin rfl ⟨(eqv (Sum.inl a)).val, ha_lt⟩).val < k + 1 :=
          (T1.orderEmbOfFin rfl _).isLt
        simp only [hlt_k, dite_true]
        have ha_fin : (⟨(eqv (Sum.inl a)).val, ha_lt⟩ : Fin T1.card) = a := Fin.ext ha_val
        have hb_fin : (⟨(eqv (Sum.inr b)).val - (J \ T2).card, by omega⟩ : Fin T2.card) = b := by
          apply Fin.ext; dsimp; omega
        congr 1
        rw [show (⟨(T1.orderEmbOfFin rfl ⟨(eqv (Sum.inl a)).val, ha_lt⟩).val, hlt_k⟩ : Fin (k + 1)) =
          T1.orderEmbOfFin rfl a from Fin.ext (by simp [ha_fin]), hb_fin]
      · simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₁, M,
          Matrix.transpose_apply, systematicParityCheck, Matrix.zero_apply]
        have ha_val : (eqv (Sum.inr a)).val = T1.card + a.val := by simp [eqv, finSumFinEquiv]
        have hb_val : (eqv (Sum.inl b)).val = b.val := by simp [eqv, finSumFinEquiv]
        rw [orderEmbOfFin_combineSubsets hk T1 T2 hcard, splitPerm_apply J hJ T2 hsub]
        have ha_not : ¬ (eqv (Sum.inr a)).val < T1.card := by omega
        have hb_lt : (eqv (Sum.inl b)).val < (J \ T2).card := by omega
        simp only [ha_not, hb_lt, dite_false, dite_true]
        have hnot_k : ¬ ((T2.orderEmbOfFin rfl ⟨(eqv (Sum.inr a)).val - T1.card, by omega⟩).val + (k + 1) < k + 1) := by
          omega
        simp only [hnot_k, dite_false]
        have hne : (T2.orderEmbOfFin rfl ⟨(eqv (Sum.inr a)).val - T1.card, by omega⟩).val ≠
            ((J \ T2).orderEmbOfFin rfl ⟨(eqv (Sum.inl b)).val, hb_lt⟩).val := by
          intro hEq
          have h1 := Finset.orderEmbOfFin_mem T2 rfl ⟨(eqv (Sum.inr a)).val - T1.card, by omega⟩
          have h2 := Finset.orderEmbOfFin_mem (J \ T2) rfl ⟨(eqv (Sum.inl b)).val, hb_lt⟩
          have hfeq : T2.orderEmbOfFin rfl ⟨(eqv (Sum.inr a)).val - T1.card, by omega⟩ =
              (J \ T2).orderEmbOfFin rfl ⟨(eqv (Sum.inl b)).val, hb_lt⟩ := Fin.ext hEq
          rw [hfeq] at h1
          exact (Finset.mem_sdiff.mp h2).2 h1
        have hsub_add : (T2.orderEmbOfFin rfl ⟨(eqv (Sum.inr a)).val - T1.card, by omega⟩).val + (k + 1) - (k + 1) =
            (T2.orderEmbOfFin rfl ⟨(eqv (Sum.inr a)).val - T1.card, by omega⟩).val := by omega
        rw [hsub_add]
        simp [hne]
      · simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₂, M,
          Matrix.transpose_apply, systematicParityCheck, Matrix.one_apply]
        have ha_val : (eqv (Sum.inr a)).val = T1.card + a.val := by simp [eqv, finSumFinEquiv]
        have hb_val : (eqv (Sum.inr b)).val = T1.card + b.val := by simp [eqv, finSumFinEquiv]
        rw [orderEmbOfFin_combineSubsets hk T1 T2 hcard, splitPerm_apply J hJ T2 hsub]
        have ha_not : ¬ (eqv (Sum.inr a)).val < T1.card := by omega
        have hb_not : ¬ (eqv (Sum.inr b)).val < (J \ T2).card := by omega
        simp only [ha_not, hb_not, dite_false]
        have hnot_k : ¬ ((T2.orderEmbOfFin rfl ⟨(eqv (Sum.inr a)).val - T1.card, by omega⟩).val + (k + 1) < k + 1) := by
          omega
        simp only [hnot_k, dite_false]
        have hsub_add : (T2.orderEmbOfFin rfl ⟨(eqv (Sum.inr a)).val - T1.card, by omega⟩).val + (k + 1) - (k + 1) =
            (T2.orderEmbOfFin rfl ⟨(eqv (Sum.inr a)).val - T1.card, by omega⟩).val := by omega
        rw [hsub_add]
        have hidx_a : (⟨(eqv (Sum.inr a)).val - T1.card, by omega⟩ : Fin T2.card) = a := by
          apply Fin.ext; dsimp; omega
        have hidx_b : (⟨(eqv (Sum.inr b)).val - (J \ T2).card, by omega⟩ : Fin T2.card) = b := by
          apply Fin.ext; dsimp; omega
        rw [hidx_a, hidx_b]
        by_cases hab : a = b
        · subst hab; simp
        · have hne : (T2.orderEmbOfFin rfl a).val ≠ (T2.orderEmbOfFin rfl b).val := by
            intro h; exact hab ((T2.orderEmbOfFin rfl).injective (Fin.ext h))
          simp [hab, hne]
    rw [hdet_eqv, hblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one] at hperm
    have hneg_mat : (-R).submatrix (T1.orderEmbOfFin rfl) ((J \ T2).orderEmbOfFin hs) =
        -(R.submatrix (T1.orderEmbOfFin rfl) ((J \ T2).orderEmbOfFin hs)) := by
      ext u v; rfl
    rw [hneg_mat, Matrix.det_neg, Fintype.card_fin] at hperm
    have hsign_mul : (Equiv.Perm.sign π : Fqm) * (Equiv.Perm.sign π : Fqm) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1 <;> simp [h1]
    have hM : M.det = (Equiv.Perm.sign π : Fqm) * ((-1 : Fqm) ^ T1.card *
        subMinor R T1 rfl (J \ T2) hs) := by
      have h2 := congrArg (fun z => (Equiv.Perm.sign π : Fqm) * z) hperm
      have h3 : (Equiv.Perm.sign π : Fqm) * ((Equiv.Perm.sign π : Fqm) * M.det) = M.det := by
        rw [← mul_assoc, hsign_mul, one_mul]
      rw [h3] at h2
      exact h2.symm
    rw [hM, ← mul_assoc]
    congr 1
    have hpi_eq : Equiv.Perm.sign π = Equiv.Perm.sign (splitPerm J rfl T2 hsub) := by
      subst hJ; rfl
    have hcard_eq : J.card - T2.card = T1.card := by omega
    unfold sigmaExp
    rw [dif_pos hsub, hcard_eq, ← hpi_eq]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1
    · rw [h1]; simp [zpow_natCast]
    · rw [h1]
      have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simp only [hne, ite_false, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      have hpow : (-1 : Fqm) ^ ((1 : ℤ) + (T1.card : ℤ)) = (-1 : Fqm) * (-1 : Fqm) ^ T1.card := by
        rw [zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_one, zpow_natCast]
      exact hpow.symm
  · rw [Finset.not_subset] at hsub
    rcases hsub with ⟨y, hyT2, hyJ⟩
    have hy_mem : (⟨y.val + (k + 1), by omega⟩ : Fin n) ∈ combineSubsets hk T1 T2 := by
      unfold combineSubsets
      rw [Finset.mem_union]
      right
      rw [Finset.mem_map]
      exact ⟨y, hyT2, rfl⟩
    have hy_range : (⟨y.val + (k + 1), by omega⟩ : Fin n) ∈
        Set.range ((combineSubsets hk T1 T2).orderEmbOfFin (by rw [card_combineSubsets, hcard])) := by
      rw [Finset.range_orderEmbOfFin]
      exact hy_mem
    rcases hy_range with ⟨u, hu⟩
    apply Matrix.det_eq_zero_of_row_eq_zero u
    intro v
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, hu, systematicParityCheck]
    have hnot : ¬ (y.val + (k + 1) < k + 1) := by omega
    simp only [hnot, dite_false]
    have hsub_add : y.val + (k + 1) - (k + 1) = y.val := by omega
    rw [hsub_add]
    have hne : y.val ≠ (J.orderEmbOfFin hJ v).val := by
      intro hEq
      have hmem := Finset.orderEmbOfFin_mem J hJ v
      have : y = J.orderEmbOfFin hJ v := Fin.ext hEq
      rw [this] at hyJ
      exact hyJ hmem
    simp [hne]

/-- Helper: Total degree of a finite sum of MvPolynomials. -/
theorem totalDegree_sum_le {σ R ι : Type*} [CommSemiring R] [DecidableEq ι]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup (fun i => (f i).totalDegree) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih)

/-- Helper: Product of monic monomials equals a single monic monomial. -/
theorem prod_monomial_one {σ R ι : Type*} [CommSemiring R] [DecidableEq ι]
    (s : Finset ι) (f : ι → (σ →₀ ℕ)) :
    (∏ i ∈ s, MvPolynomial.monomial (f i) (1 : R)) =
      MvPolynomial.monomial (∑ i ∈ s, f i) (1 : R) := by
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul, one_mul]

/-- Helper: Pointwise evaluation of a finite sum of Finsupps. -/
theorem finsupp_sum_apply {α β ι : Type*} [AddCommMonoid β] [DecidableEq ι]
    (s : Finset ι) (f : ι → (α →₀ β)) (x : α) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

/-- Helper: Total degree of a finite product of MvPolynomials. -/
theorem totalDegree_prod_le {σ R ι : Type*} [CommSemiring R] [DecidableEq ι]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- Helper: Total degree of a maximal minor of genericC is at most r. -/
theorem totalDegree_colMinor_genericC_le {Fqm : Type*} [CommRing Fqm] {r n : ℕ}
    (T : Finset (Fin n)) (hT : T.card = r) :
    (colMinor (genericC Fqm r n) T hT).totalDegree ≤ r := by
  classical
  unfold colMinor
  rw [Matrix.det_apply]
  refine (totalDegree_sum_le _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hcz : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin r × Fin n) Fqm).totalDegree = 0 := by
    have : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin r × Fin n) Fqm) =
        MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : Fqm) := by simp
    rw [this, MvPolynomial.totalDegree_C]
  rw [hcz, zero_add]
  refine (totalDegree_prod_le _ _).trans ?_
  calc ∑ i : Fin r, (MvPolynomial.X (σ i, T.orderEmbOfFin hT i) :
          MvPolynomial (Fin r × Fin n) Fqm).totalDegree
      ≤ ∑ _i : Fin r, 1 := Finset.sum_le_sum fun i _ => by
        rw [MvPolynomial.X]
        exact (MvPolynomial.totalDegree_monomial_le
          (Finsupp.single (σ i, T.orderEmbOfFin hT i) 1) (1 : Fqm)).trans (by simp)
    _ = r := by simp

/-- Helper: Coefficient of the diagonal monomial of T0 in colMinor genericC T. -/
theorem coeff_diag_colMinor_genericC {Fqm : Type*} [CommRing Fqm] {r n : ℕ}
    (T0 : Finset (Fin n)) (hT0 : T0.card = r)
    (T : Finset (Fin n)) (hT : T.card = r) :
    (colMinor (genericC Fqm r n) T hT).coeff
      (∑ i : Fin r, Finsupp.single (i, T0.orderEmbOfFin hT0 i) 1) =
    if T = T0 then 1 else 0 := by
  unfold colMinor
  rw [Matrix.det_apply, MvPolynomial.coeff_sum]
  set m0 : (Fin r × Fin n) →₀ ℕ := ∑ i : Fin r, Finsupp.single (i, T0.orderEmbOfFin hT0 i) 1
  have hm0_apply : ∀ (u : Fin r) (v : Fin n),
      m0 (u, v) = if v = T0.orderEmbOfFin hT0 u then 1 else 0 := by
    intro u v
    dsimp only [m0]
    rw [finsupp_sum_apply]
    rw [Finset.sum_eq_single u]
    · simp [Finsupp.single_apply, Prod.ext_iff, eq_comm]
    · intro i _ hiu
      simp [Finsupp.single_apply, Prod.ext_iff, hiu]
    · intro h; exact absurd (Finset.mem_univ u) h
  have hterm : ∀ σ : Equiv.Perm (Fin r),
      (Equiv.Perm.sign σ •
        ∏ i : Fin r, genericC Fqm r n (σ i) (T.orderEmbOfFin hT i)).coeff m0 =
      if (∀ i : Fin r, (σ i, T.orderEmbOfFin hT i) = (i, T0.orderEmbOfFin hT0 i))
      then (Equiv.Perm.sign σ : Fqm) else 0 := by
    intro σ
    have hprod : (∏ i : Fin r, genericC Fqm r n (σ i) (T.orderEmbOfFin hT i)) =
        MvPolynomial.monomial
          (∑ i : Fin r, Finsupp.single (σ i, T.orderEmbOfFin hT i) 1) (1 : Fqm) := by
      simp_rw [genericC, MvPolynomial.X]
      exact prod_monomial_one Finset.univ (fun i => Finsupp.single (σ i, T.orderEmbOfFin hT i) 1)
    rw [hprod, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
    have hiff : (∑ i : Fin r, Finsupp.single (σ i, T.orderEmbOfFin hT i) 1) = m0 ↔
        ∀ i : Fin r, (σ i, T.orderEmbOfFin hT i) = (i, T0.orderEmbOfFin hT0 i) := by
      constructor
      · intro hEq i
        have hv := congrFun (congrArg DFunLike.coe hEq) (σ i, T.orderEmbOfFin hT i)
        have hpos : (∑ j : Fin r, Finsupp.single (σ j, T.orderEmbOfFin hT j) 1)
            (σ i, T.orderEmbOfFin hT i) ≥ 1 := by
          rw [finsupp_sum_apply]
          calc 1 = Finsupp.single (σ i, T.orderEmbOfFin hT i) 1 (σ i, T.orderEmbOfFin hT i) := by
                simp
            _ ≤ ∑ j : Fin r, Finsupp.single (σ j, T.orderEmbOfFin hT j) 1
                  (σ i, T.orderEmbOfFin hT i) :=
                Finset.single_le_sum
                  (f := fun j : Fin r => Finsupp.single (σ j, T.orderEmbOfFin hT j) 1
                    (σ i, T.orderEmbOfFin hT i))
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        rw [hv, hm0_apply] at hpos
        have hcol : T.orderEmbOfFin hT i = T0.orderEmbOfFin hT0 (σ i) := by
          by_contra hne
          simp [hne] at hpos
        have hT_eq : T = T0 := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            have hx' : x ∈ Set.range (T.orderEmbOfFin hT) := by
              rw [Finset.range_orderEmbOfFin]; exact hx
            rcases hx' with ⟨j, rfl⟩
            have hj := congrFun (congrArg DFunLike.coe hEq) (σ j, T.orderEmbOfFin hT j)
            have hposj : (∑ l : Fin r, Finsupp.single (σ l, T.orderEmbOfFin hT l) 1)
                (σ j, T.orderEmbOfFin hT j) ≥ 1 := by
              rw [finsupp_sum_apply]
              calc 1 = Finsupp.single (σ j, T.orderEmbOfFin hT j) 1 (σ j, T.orderEmbOfFin hT j) := by
                    simp
                _ ≤ ∑ l : Fin r, Finsupp.single (σ l, T.orderEmbOfFin hT l) 1
                      (σ j, T.orderEmbOfFin hT j) :=
                    Finset.single_le_sum
                      (f := fun l : Fin r => Finsupp.single (σ l, T.orderEmbOfFin hT l) 1
                        (σ j, T.orderEmbOfFin hT j))
                      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            rw [hj, hm0_apply] at hposj
            have hcolj : T.orderEmbOfFin hT j = T0.orderEmbOfFin hT0 (σ j) := by
              by_contra hne; simp [hne] at hposj
            rw [hcolj]
            exact Finset.orderEmbOfFin_mem T0 hT0 (σ j)
          · omega
        subst hT_eq
        have hσ : σ i = i := ((T.orderEmbOfFin hT).injective hcol).symm
        exact Prod.ext hσ (by rw [hcol, hσ])
      · intro hall
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hall i]
    split_ifs with h1 h2 h2
    · rw [Units.smul_def, zsmul_eq_mul, mul_one]
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rw [smul_zero]
  simp_rw [Matrix.submatrix_apply, id_eq]
  simp_rw [hterm]
  split_ifs with hEq
  · subst hEq
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin r))]
    · simp
    · intro σ _ hne
      rw [if_neg]
      intro hall
      apply hne
      apply Equiv.ext
      intro i
      exact (Prod.mk.inj (hall i)).1
    · intro h; exact absurd (Finset.mem_univ 1) h
  · apply Finset.sum_eq_zero
    intro σ _
    rw [if_neg]
    intro hall
    apply hEq
    ext x
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin T hT,
      ← Finset.mem_coe, ← Finset.range_orderEmbOfFin T0 hT0]
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, (Prod.mk.inj (hall i)).2.symm⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, (Prod.mk.inj (hall i)).2⟩

/-- Proof of Proposition 2. -/
theorem prove_claim_2 : claim_2 := by
  intro Fqm _ _ n k r hk R
  constructor
  · have heq_card : Fintype.card {J : Finset (Fin (n - k - 1)) // J.card = r} =
        (Finset.powersetCard r (Finset.univ : Finset (Fin (n - k - 1)))).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext J
      simp [Finset.mem_powersetCard]
    rw [heq_card, Finset.card_powersetCard, Finset.card_fin]
  · refine ⟨sigmaExp, fun J hJ => ?_⟩
    set PJ := colMinor
      (genericC Fqm r n * ((systematicParityCheck hk R)ᵀ.map MvPolynomial.C)) J hJ
    have hformula :
        PJ = ∑ T1 ∈ Finset.univ.powerset,
               ∑ T2 ∈ J.powerset,
                 if hcard : T2 ⊆ J ∧ T1.card + T2.card = r then
                   MvPolynomial.C
                     (((-1 : Fqm) ^ (sigmaExp J T2)) *
                       subMinor R T1 rfl (J \ T2) (by
                         rw [Finset.card_sdiff_of_subset hcard.1, hJ]; omega)) *
                   colMinor (genericC Fqm r n) (combineSubsets hk T1 T2)
                     (by rw [card_combineSubsets, hcard.2])
                 else 0 := by
      refine (det_mul_rect (genericC Fqm r n)
        (((systematicParityCheck hk R)ᵀ.map MvPolynomial.C).submatrix
          id (J.orderEmbOfFin hJ))).trans ?_
      -- Split each T into T1 subset {0..k} and T2 subset {0..n-k-2}
      let splitT : Finset (Fin n) → Finset (Fin (k + 1)) × Finset (Fin (n - k - 1)) :=
        fun T =>
          (Finset.univ.filter (fun x : Fin (k + 1) => (⟨x.val, by omega⟩ : Fin n) ∈ T),
           Finset.univ.filter (fun y : Fin (n - k - 1) => (⟨y.val + (k + 1), by omega⟩ : Fin n) ∈ T))
      have hcomb_split : ∀ T : Finset (Fin n),
          combineSubsets hk (splitT T).1 (splitT T).2 = T := by
        intro T
        ext x
        simp only [combineSubsets, splitT, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
          Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
        constructor
        · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) <;> assumption
        · intro hx
          by_cases hlt : x.val < k + 1
          · left; exact ⟨⟨x.val, hlt⟩, hx, Fin.ext rfl⟩
          · right
            refine ⟨⟨x.val - (k + 1), by omega⟩, ?_, ?_⟩
            · convert hx using 1
              exact Fin.ext (Nat.sub_add_cancel (by omega))
            · exact Fin.ext (Nat.sub_add_cancel (by omega))
      have hsplit_comb : ∀ (T1 : Finset (Fin (k + 1))) (T2 : Finset (Fin (n - k - 1))),
          splitT (combineSubsets hk T1 T2) = (T1, T2) := by
        intro T1 T2
        ext a
        · simp only [splitT, combineSubsets, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · rintro (⟨x, hx, hEq⟩ | ⟨y, _, hEq⟩)
            · have : x = a := Fin.ext (Fin.mk.inj hEq)
              rwa [← this]
            · exfalso
              have ha := a.isLt
              have hval : y.val + (k + 1) = a.val := Fin.mk.inj hEq
              omega
          · intro ha; left; exact ⟨a, ha, rfl⟩
        · simp only [splitT, combineSubsets, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · rintro (⟨x, _, hEq⟩ | ⟨y, hy, hEq⟩)
            · exfalso
              have hx := x.isLt
              have hval : x.val = a.val + (k + 1) := Fin.mk.inj hEq
              omega
            · have hval : y.val + (k + 1) = a.val + (k + 1) := Fin.mk.inj hEq
              have : y = a := Fin.ext (by omega)
              rwa [← this]
          · intro ha; right; exact ⟨a, ha, rfl⟩
      have hterm_map : ∀ (T1 : Finset (Fin (k + 1))) (T2 : Finset (Fin (n - k - 1)))
          (hcard : T1.card + T2.card = r),
          (((systematicParityCheck hk R)ᵀ.map (MvPolynomial.C (σ := Fin r × Fin n))).submatrix
            ((combineSubsets hk T1 T2).orderEmbOfFin (by rw [card_combineSubsets, hcard]))
            (J.orderEmbOfFin hJ)).det =
          (MvPolynomial.C (σ := Fin r × Fin n))
            (if hsub : T2 ⊆ J then
              ((-1 : Fqm) ^ (sigmaExp J T2)) *
                subMinor R T1 rfl (J \ T2) (by rw [Finset.card_sdiff_of_subset hsub, hJ]; omega)
            else 0) := by
        intro T1 T2 hcard
        have hmap :
            (((systematicParityCheck hk R)ᵀ.map (MvPolynomial.C (σ := Fin r × Fin n))).submatrix
              ((combineSubsets hk T1 T2).orderEmbOfFin (by rw [card_combineSubsets, hcard]))
              (J.orderEmbOfFin hJ)) =
            (((systematicParityCheck hk R)ᵀ.submatrix
              ((combineSubsets hk T1 T2).orderEmbOfFin (by rw [card_combineSubsets, hcard]))
              (J.orderEmbOfFin hJ)).map (MvPolynomial.C (σ := Fin r × Fin n))) := by
          ext u v; rfl
        rw [hmap]
        exact (RingHom.map_det (MvPolynomial.C (σ := Fin r × Fin n)) _).symm.trans
          (congrArg (MvPolynomial.C (σ := Fin r × Fin n))
            (det_submatrix_systematicH hk R T1 T2 hcard J hJ))
      -- Rewrite LHS as sum over all (T1, T2) with T1.card + T2.card = r
      let P := (Finset.univ : Finset (Fin (k + 1))).powerset ×ˢ
        (Finset.univ : Finset (Fin (n - k - 1))).powerset
      have hsum_eq :
          (∑ T : {T : Finset (Fin n) // T.card = r},
            (genericC Fqm r n |>.submatrix id (T.val.orderEmbOfFin T.prop)).det *
            ((((systematicParityCheck hk R)ᵀ.map MvPolynomial.C).submatrix
              id (J.orderEmbOfFin hJ)).submatrix (T.val.orderEmbOfFin T.prop) id).det) =
          ∑ p ∈ P,
            if hcard : p.1.card + p.2.card = r then
              (genericC Fqm r n |>.submatrix id
                ((combineSubsets hk p.1 p.2).orderEmbOfFin (by rw [card_combineSubsets, hcard]))).det *
              (((systematicParityCheck hk R)ᵀ.map MvPolynomial.C).submatrix
                ((combineSubsets hk p.1 p.2).orderEmbOfFin (by rw [card_combineSubsets, hcard]))
                (J.orderEmbOfFin hJ)).det
            else 0 := by
        rw [← Finset.sum_subset
          (Finset.filter_subset (fun p : Finset (Fin (k + 1)) × Finset (Fin (n - k - 1)) =>
            p.1.card + p.2.card = r) P)]
        · refine Finset.sum_bij
            (fun T _ => splitT T.val)
            (fun T _ => by
              simp only [Finset.mem_filter, P, Finset.mem_product, Finset.mem_powerset,
                Finset.subset_univ, and_self, true_and]
              have := card_combineSubsets hk (splitT T.val).1 (splitT T.val).2
              rw [hcomb_split] at this
              omega)
            (fun T1 _ T2 _ h => by
              apply Subtype.ext
              rw [← hcomb_split T1.val, ← hcomb_split T2.val, h])
            (fun p hp => by
              simp only [Finset.mem_filter, P, Finset.mem_product, Finset.mem_powerset,
                Finset.subset_univ, and_self, true_and] at hp
              refine ⟨⟨combineSubsets hk p.1 p.2, by rw [card_combineSubsets, hp]⟩,
                Finset.mem_univ _, hsplit_comb p.1 p.2⟩)
            (fun T _ => by
              have hT : combineSubsets hk (splitT T.val).1 (splitT T.val).2 = T.val :=
                hcomb_split T.val
              have hcard : (splitT T.val).1.card + (splitT T.val).2.card = r := by
                have := card_combineSubsets hk (splitT T.val).1 (splitT T.val).2
                rw [hT, T.prop] at this; exact this.symm
              have hemb : ∀ u : Fin r,
                  (combineSubsets hk (splitT T.val).1 (splitT T.val).2).orderEmbOfFin
                    (by rw [card_combineSubsets, hcard]) u = T.val.orderEmbOfFin T.prop u := by
                have hfun : (combineSubsets hk (splitT T.val).1 (splitT T.val).2).orderEmbOfFin
                    (by rw [card_combineSubsets, hcard]) = T.val.orderEmbOfFin T.prop := by
                  apply Finset.orderEmbOfFin_unique' T.prop
                  intro i
                  exact Finset.mem_of_subset hT.le (Finset.orderEmbOfFin_mem _ _ i)
                intro u; exact congrArg (fun f => f u) hfun
              rw [dif_pos hcard]
              congr 1
              · congr 1; ext u v; simp [Matrix.submatrix_apply, hemb]
              · congr 1; ext u v; simp [Matrix.submatrix_apply, hemb])
        · intro p hp hnot
          rw [Finset.mem_filter] at hnot
          exact dif_neg (fun h => hnot ⟨hp, h⟩)
      rw [hsum_eq]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun T1 _ => ?_
      rw [← Finset.sum_subset (Finset.powerset_mono.mpr (Finset.subset_univ J))]
      · refine Finset.sum_congr rfl fun T2 hT2 => ?_
        have hsub : T2 ⊆ J := Finset.mem_powerset.mp hT2
        by_cases hcard : T1.card + T2.card = r
        · rw [dif_pos hcard, dif_pos ⟨hsub, hcard⟩, hterm_map T1 T2 hcard, dif_pos hsub, mul_comm]
          rfl
        · rw [dif_neg hcard, dif_neg (fun h => hcard h.2)]
      · intro T2 _ hnot
        have hnsub : ¬ T2 ⊆ J := fun h => hnot (Finset.mem_powerset.mpr h)
        split_ifs with hcard
        · rw [hterm_map T1 T2 hcard, dif_neg hnsub, map_zero, mul_zero]
        · rfl
    refine ⟨?_, hformula⟩
    -- Prove totalDegree PJ = r
    apply le_antisymm
    · rw [hformula]
      refine (totalDegree_sum_le _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro T1 _
      refine (totalDegree_sum_le _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro T2 _
      split_ifs with hcard
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact totalDegree_colMinor_genericC_le _ _
      · simp
    · -- Coefficient of diagonal monomial of T0 = combineSubsets hk ∅ J is ±1 ≠ 0
      set T0 := combineSubsets hk ∅ J
      have hT0 : T0.card = r := by rw [card_combineSubsets, Finset.card_empty, zero_add, hJ]
      set m0 : (Fin r × Fin n) →₀ ℕ :=
        ∑ i : Fin r, Finsupp.single (i, T0.orderEmbOfFin hT0 i) 1
      have hcoeff : PJ.coeff m0 = (-1 : Fqm) ^ (sigmaExp J J) := by
        rw [hformula, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single (∅ : Finset (Fin (k + 1)))]
        · rw [MvPolynomial.coeff_sum, Finset.sum_eq_single J]
          · have hcard0 : J ⊆ J ∧ (∅ : Finset (Fin (k + 1))).card + J.card = r :=
              ⟨Finset.Subset.rfl, by simp [hJ]⟩
            rw [dif_pos hcard0, MvPolynomial.coeff_C_mul]
            rw [coeff_diag_colMinor_genericC T0 hT0 _ _, if_pos rfl, mul_one]
            have hsub0 : subMinor R (∅ : Finset (Fin (k + 1))) rfl (J \ J) (by simp) = 1 := by
              unfold subMinor
              haveI : IsEmpty (Fin (∅ : Finset (Fin (k + 1))).card) := by
                rw [Finset.card_empty]; infer_instance
              exact Matrix.det_isEmpty
            rw [hsub0, mul_one]
          · intro T2 hT2 hne
            split_ifs with hcard
            · rw [MvPolynomial.coeff_C_mul, coeff_diag_colMinor_genericC T0 hT0 _ _]
              have hTne : combineSubsets hk ∅ T2 ≠ T0 := by
                intro hEq
                apply hne
                ext y
                have hy := Finset.ext_iff.mp hEq ⟨y.val + (k + 1), by omega⟩
                simp only [T0, combineSubsets, Finset.map_empty, Finset.empty_union,
                  Finset.mem_map, Function.Embedding.coeFn_mk] at hy
                constructor
                · intro h
                  rcases hy.mp ⟨y, h, rfl⟩ with ⟨z, hz, hval⟩
                  have hval' : z.val + (k + 1) = y.val + (k + 1) := congrArg Fin.val hval
                  have : z = y := Fin.ext (by omega)
                  rwa [← this]
                · intro h
                  rcases hy.mpr ⟨y, h, rfl⟩ with ⟨z, hz, hval⟩
                  have hval' : z.val + (k + 1) = y.val + (k + 1) := congrArg Fin.val hval
                  have : z = y := Fin.ext (by omega)
                  rwa [← this]
              rw [if_neg hTne, mul_zero]
            · simp
          · intro h; exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) h
        · intro T1 _ hT1ne
          rw [MvPolynomial.coeff_sum]
          apply Finset.sum_eq_zero
          intro T2 _
          split_ifs with hcard
          · rw [MvPolynomial.coeff_C_mul, coeff_diag_colMinor_genericC T0 hT0 _ _]
            have hTne : combineSubsets hk T1 T2 ≠ T0 := by
              intro hEq
              obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hT1ne
              have hmem : (⟨a.val, by omega⟩ : Fin n) ∈ combineSubsets hk T1 T2 := by
                unfold combineSubsets
                rw [Finset.mem_union]; left
                rw [Finset.mem_map]; exact ⟨a, ha, rfl⟩
              rw [hEq] at hmem
              simp only [T0, combineSubsets, Finset.map_empty, Finset.empty_union,
                Finset.mem_map, Function.Embedding.coeFn_mk] at hmem
              rcases hmem with ⟨y, _, hval⟩
              have hval' : y.val + (k + 1) = a.val := congrArg Fin.val hval
              have ha_lt := a.isLt
              omega
            rw [if_neg hTne, mul_zero]
          · simp
        · intro h; exact absurd (Finset.empty_mem_powerset _) h
      have hmem_supp : m0 ∈ PJ.support := by
        rw [MvPolynomial.mem_support_iff, hcoeff]
        exact zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      have hdeg_m0 : m0.sum (fun _ e => e) = r := by
        simp only [m0]
        rw [Finsupp.sum_fintype]
        · have : ∑ p : Fin r × Fin n,
              (∑ i : Fin r, Finsupp.single (i, T0.orderEmbOfFin hT0 i) 1) p = r := by
            simp_rw [finsupp_sum_apply]
            rw [Finset.sum_comm]
            have hinner : ∀ i : Fin r,
                ∑ p : Fin r × Fin n, Finsupp.single (i, T0.orderEmbOfFin hT0 i) 1 p = 1 := by
              intro i
              rw [Finset.sum_eq_single (i, T0.orderEmbOfFin hT0 i)]
              · simp
              · intro p _ hp; simp [Finsupp.single_apply, hp.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp [hinner]
          exact this
        · intro _; rfl
      calc r = m0.sum (fun _ e => e) := hdeg_m0.symm
        _ ≤ PJ.totalDegree := Finset.le_sup (f := fun s => s.sum fun _ e => e) hmem_supp

/-- Refutation of Proposition 3 via GF(2^6), n=6, k=1, r=3. -/
theorem refute_claim_3 : ¬ claim_3 := by
  classical
  intro hclaim
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 6
  letI : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = 64 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 6 (by norm_num)]
    norm_num
  have hfinrankK : Module.finrank (ZMod 2) K = 6 := GaloisField.finrank 2 (by norm_num)
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Kˣ)
  let α : K := (u : K)
  have hprim : IsPrimitiveRoot α (Fintype.card K - 1) := by
    have hord_u : orderOf u = Fintype.card Kˣ := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card]
    have hcard_units : Fintype.card Kˣ = Fintype.card K - 1 := Fintype.card_units K
    have hord_α : orderOf α = Fintype.card K - 1 := by
      rw [← hcard_units, ← hord_u]
      exact orderOf_units
    exact ⟨by rw [← hord_α, pow_orderOf_eq_one], fun l hl => hord_α ▸ orderOf_dvd_of_pow_eq_one hl⟩
  -- Show IntermediateField.adjoin (ZMod 2) {α} = ⊤
  have hadj_top : IntermediateField.adjoin (ZMod 2) ({α} : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = 0
    · rw [hx]; exact zero_mem _
    · let ux : Kˣ := Units.mk0 x hx
      obtain ⟨k, hk⟩ := hu ux
      have hxk : α ^ k = x := by
        have := congrArg Units.val hk
        simpa [α, ux] using this
      rw [← hxk]
      exact zpow_mem (IntermediateField.subset_adjoin (ZMod 2) {α} (Set.mem_singleton α)) k
  let pb := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ZMod 2) α)
  have hpb_dim : pb.dim = 6 := by
    have h1 : Module.finrank (ZMod 2) (IntermediateField.adjoin (ZMod 2) ({α} : Set K)) = pb.dim :=
      pb.finrank
    have h2 : Module.finrank (ZMod 2) (IntermediateField.adjoin (ZMod 2) ({α} : Set K)) =
        Module.finrank (ZMod 2) K :=
      ((IntermediateField.equivOfEq hadj_top).toLinearEquiv.trans
        IntermediateField.topEquiv.toLinearEquiv).finrank_eq
    omega
  let topEquiv : IntermediateField.adjoin (ZMod 2) ({α} : Set K) ≃ₗ[ZMod 2] K :=
    (IntermediateField.equivOfEq hadj_top).toLinearEquiv.trans
      IntermediateField.topEquiv.toLinearEquiv
  let b : Module.Basis (Fin 6) (ZMod 2) K :=
    (pb.basis.map topEquiv).reindex (finCongr hpb_dim)
  have hb_eq : ∀ i : Fin 6, b i = α ^ (i : ℕ) := by
    intro i
    simp only [b, Module.Basis.reindex_apply, Module.Basis.map_apply,
      PowerBasis.coe_basis, topEquiv, LinearEquiv.trans_apply]
    change (((pb.gen : IntermediateField.adjoin (ZMod 2) ({α} : Set K)) ^
      ((finCongr hpb_dim).symm i : ℕ) : IntermediateField.adjoin (ZMod 2) ({α} : Set K)) : K) =
      α ^ (i : ℕ)
    simp [pb]
  -- Define c0 = (0, 1, α, 0, 0, 0) and e = y = (1, α^2, α^4, 1, α^2, α^4)
  let c0 : Fin 6 → K := ![0, 1, α, 0, 0, 0]
  let e : Fin 6 → K := ![1, α ^ 2, α ^ 4, 1, α ^ 2, α ^ 4]
  let Ccode : Submodule K (Fin 6 → K) := Submodule.span K {c0}
  have hc0_ne : c0 ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    simp [c0] at h1
  have hdimC : Module.finrank K Ccode = 1 := by
    rw [finrank_span_singleton hc0_ne]
  -- Helper: rankWeight b v equals finrank of span of entries of v
  have hrank_eq_span : ∀ v : Fin 6 → K,
      rankWeight b v = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) := by
    intro v
    unfold rankWeight matOfVec
    let M : Matrix (Fin 6) (Fin 6) (ZMod 2) := fun i j => b.repr (v j) i
    let eLin : K ≃ₗ[ZMod 2] (Fin 6 → ZMod 2) :=
      b.repr.trans (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (Fin 6))
    have hrange : LinearMap.range M.mulVecLin =
        (Submodule.span (ZMod 2) (Set.range v)).map eLin.toLinearMap := by
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_map]
      constructor
      · rintro ⟨w, rfl⟩
        refine ⟨∑ j : Fin 6, w j • v j,
          Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
            (Submodule.subset_span (Set.mem_range_self j)), ?_⟩
        ext i
        change b.repr (∑ j : Fin 6, w j • v j) i = (M.mulVecLin w) i
        rw [map_sum, finsupp_sum_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
      · rintro ⟨x, hx, rfl⟩
        rw [Submodule.mem_span_range_iff_exists_fun] at hx
        rcases hx with ⟨w, rfl⟩
        refine ⟨w, ?_⟩
        ext i
        change (M.mulVecLin w) i = b.repr (∑ j : Fin 6, w j • v j) i
        rw [map_sum, finsupp_sum_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    unfold Matrix.rank
    rw [hrange]
    exact LinearEquiv.finrank_map_eq eLin _
  -- Support of e is W = span {1, α^2, α^4}, which has finrank 3
  let W : Submodule (ZMod 2) K := Submodule.span (ZMod 2) {1, α ^ 2, α ^ 4}
  have hW_eq : Submodule.span (ZMod 2) (Set.range e) = W := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> exact Submodule.subset_span (by simp [e])
    · rw [Submodule.span_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
  have hW_dim : Module.finrank (ZMod 2) W = 3 := by
    let f : Fin 3 → Fin 6 := ![0, 2, 4]
    have hf_inj : Function.Injective f := by
      intro a b h; fin_cases a <;> fin_cases b <;> simp [f] at h <;> rfl
    have hli : LinearIndependent (ZMod 2) (b ∘ f) := b.linearIndependent.comp f hf_inj
    have hspan_eq : Submodule.span (ZMod 2) (Set.range (b ∘ f)) = W := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i <;> exact Submodule.subset_span (by simp [f, hb_eq])
      · rw [Submodule.span_le]
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact Submodule.subset_span ⟨0, by simp [f, hb_eq]⟩
        · exact Submodule.subset_span ⟨1, by simp [f, hb_eq]⟩
        · exact Submodule.subset_span ⟨2, by simp [f, hb_eq]⟩
    rw [← hspan_eq, finrank_span_eq_card hli, Fintype.card_fin]
  have he_rank : rankWeight b e = 3 := by
    rw [hrank_eq_span, hW_eq, hW_dim]
  -- Unique decoding of y = 0 + e
  have huniq : ∀ c' ∈ Ccode, ∀ e' : Fin 6 → K,
      e = c' + e' → rankWeight b e' ≤ 3 → c' = 0 ∧ e' = e := by
    intro c' hc' e' heq hrle
    rw [Submodule.mem_span_singleton] at hc'
    rcases hc' with ⟨a, rfl⟩
    have he'_eq : e' = e - a • c0 := eq_sub_of_add_eq' heq.symm
    -- W <= span (range e') because coords 3, 4, 5 of e' are 1, α^2, α^4
    have hW_le : W ≤ Submodule.span (ZMod 2) (Set.range e') := by
      rw [Submodule.span_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact Submodule.subset_span ⟨3, by simp [he'_eq, e, c0]⟩
      · exact Submodule.subset_span ⟨4, by simp [he'_eq, e, c0]⟩
      · exact Submodule.subset_span ⟨5, by simp [he'_eq, e, c0]⟩
    have hspan_eq : W = Submodule.span (ZMod 2) (Set.range e') := by
      apply Submodule.eq_of_le_of_finrank_le hW_le
      rw [hW_dim, ← hrank_eq_span]
      exact hrle
    have ha_in_W : a ∈ W := by
      have h1 : e' 1 ∈ W := hspan_eq ▸ Submodule.subset_span ⟨1, rfl⟩
      have h1' : e' 1 = α ^ 2 - a := by simp [he'_eq, e, c0]
      rw [h1'] at h1
      have hα2 : α ^ 2 ∈ W := Submodule.subset_span (by simp)
      simpa using Submodule.sub_mem W hα2 h1
    have haα_in_W : a * α ∈ W := by
      have h2 : e' 2 ∈ W := hspan_eq ▸ Submodule.subset_span ⟨2, rfl⟩
      have h2' : e' 2 = α ^ 4 - a * α := by simp [he'_eq, e, c0]
      rw [h2'] at h2
      have hα4 : α ^ 4 ∈ W := Submodule.subset_span (by simp)
      simpa using Submodule.sub_mem W hα4 h2
    -- Every element of W has coordinates 1, 3, 5 equal to 0 in basis b
    have hW_odd_zero : ∀ w ∈ W, b.repr w 1 = 0 ∧ b.repr w 3 = 0 ∧ b.repr w 5 = 0 := by
      intro w hw
      have hle : W ≤ Submodule.span (ZMod 2) {b 0, b 2, b 4} := by
        rw [Submodule.span_le]
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact Submodule.subset_span (by simp [hb_eq])
        · exact Submodule.subset_span (by simp [hb_eq])
        · exact Submodule.subset_span (by simp [hb_eq])
      have hw' := hle hw
      rw [Submodule.mem_span_insert] at hw'
      rcases hw' with ⟨r0, w1, hw1, rfl⟩
      rw [Submodule.mem_span_insert] at hw1
      rcases hw1 with ⟨r2, w2, hw2, rfl⟩
      rw [Submodule.mem_span_singleton] at hw2
      rcases hw2 with ⟨r4, rfl⟩
      simp [map_add, map_smul, Module.Basis.repr_self]
    have ha_odd := hW_odd_zero a ha_in_W
    have haα_odd := hW_odd_zero (a * α) haα_in_W
    -- Expand a in basis b: a = c0 * b 0 + c2 * b 2 + c4 * b 4
    have ha_sum : a = b.repr a 0 • b 0 + b.repr a 2 • b 2 + b.repr a 4 • b 4 := by
      have htot := (b.sum_repr a).symm
      rw [Fin.sum_univ_six] at htot
      rw [ha_odd.1, ha_odd.2.1, ha_odd.2.2] at htot
      simpa [add_assoc] using htot
    have haα_sum : a * α = b.repr a 0 • b 1 + b.repr a 2 • b 3 + b.repr a 4 • b 5 := by
      conv_lhs => rw [ha_sum]
      simp only [add_mul, Algebra.smul_def, hb_eq]
      change (algebraMap (ZMod 2) K (b.repr a 0) * α ^ 0 * α +
          algebraMap (ZMod 2) K (b.repr a 2) * α ^ 2 * α +
          algebraMap (ZMod 2) K (b.repr a 4) * α ^ 4 * α) =
        (algebraMap (ZMod 2) K (b.repr a 0) * α ^ 1 +
          algebraMap (ZMod 2) K (b.repr a 2) * α ^ 3 +
          algebraMap (ZMod 2) K (b.repr a 4) * α ^ 5)
      ring
    have hc0_0 : b.repr a 0 = 0 := by
      have h1 := haα_odd.1
      rw [haα_sum] at h1
      simpa [map_add, map_smul, Module.Basis.repr_self] using h1
    have hc2_0 : b.repr a 2 = 0 := by
      have h3 := haα_odd.2.1
      rw [haα_sum] at h3
      simpa [map_add, map_smul, Module.Basis.repr_self] using h3
    have hc4_0 : b.repr a 4 = 0 := by
      have h5 := haα_odd.2.2
      rw [haα_sum] at h5
      simpa [map_add, map_smul, Module.Basis.repr_self] using h5
    have ha0 : a = 0 := by rw [ha_sum, hc0_0, hc2_0, hc4_0]; simp
    subst ha0
    simp [he'_eq]
  -- Define R : Matrix (Fin 2) (Fin 4) K for systematic parity check H = (-R^T | I_4)
  let R : Matrix (Fin 2) (Fin 4) K := ![![α ^ 4 - α ^ 3, 1, α ^ 2, α ^ 4], ![α, 0, 0, 0]]
  have hk : 1 + 1 ≤ 6 := by omega
  have hH : ∀ v : Fin 6 → K,
      v ᵥ* (systematicParityCheck hk R)ᵀ = 0 ↔ v ∈ Ccode ⊔ Submodule.span K {e} := by
    intro v
    have hmul_iff : v ᵥ* (systematicParityCheck hk R)ᵀ = 0 ↔
        v 2 = v 0 * (α ^ 4 - α ^ 3) + v 1 * α ∧
        v 3 = v 0 ∧ v 4 = v 0 * α ^ 2 ∧ v 5 = v 0 * α ^ 4 := by
      constructor
      · intro hv
        have h0 := congrFun hv 0
        have h1 := congrFun hv 1
        have h2 := congrFun hv 2
        have h3 := congrFun hv 3
        simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_six, Matrix.transpose_apply,
          systematicParityCheck, R, Pi.zero_apply] at h0 h1 h2 h3
        norm_num at h0 h1 h2 h3
        refine ⟨?_, ?_, ?_, ?_⟩
        · linear_combination h0
        · linear_combination h1
        · linear_combination h2
        · linear_combination h3
      · rintro ⟨h2, h3, h4, h5⟩
        ext t
        fin_cases t
        · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_six, Matrix.transpose_apply,
            systematicParityCheck, R, Pi.zero_apply]
          norm_num; rw [h2]; ring
        · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_six, Matrix.transpose_apply,
            systematicParityCheck, R, Pi.zero_apply]
          norm_num; rw [h3]; ring
        · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_six, Matrix.transpose_apply,
            systematicParityCheck, R, Pi.zero_apply]
          norm_num; rw [h4]; ring
        · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_six, Matrix.transpose_apply,
            systematicParityCheck, R, Pi.zero_apply]
          norm_num; rw [h5]; ring
    rw [hmul_iff]
    constructor
    · rintro ⟨h2, h3, h4, h5⟩
      have hv_eq : v = (v 1 - v 0 * α ^ 2) • c0 + v 0 • e := by
        ext i
        fin_cases i
        · simp [c0, e]
        · simp [c0, e]
        · simp [c0, e, h2]; ring
        · simp [c0, e, h3]
        · simp [c0, e, h4]
        · simp [c0, e, h5]
      rw [hv_eq]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
    · intro hv
      rw [Submodule.mem_sup] at hv
      rcases hv with ⟨u1, hu1, u2, hu2, rfl⟩
      rw [Submodule.mem_span_singleton] at hu1 hu2
      rcases hu1 with ⟨a, rfl⟩
      rcases hu2 with ⟨b1, rfl⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [c0, e] <;> ring
  -- Instantiate claim_3!
  have heq_sets := hclaim (ZMod 2) K 6 6 1 3 (by omega) (by omega) (by omega) hk (by omega)
    α hprim b hb_eq Ccode hdimC e 0 e (Submodule.zero_mem Ccode) (by simp) he_rank huniq R hH
  -- Show C' = 0 is in LHS (V_FM)
  let Czero : Matrix (Fin 3) (Fin 3) (ZMod 2) := 0
  have hmem_lhs : ((specC (by omega : 3 ≤ 6) Czero).map (algebraMap (ZMod 2) K) *
      (systematicParityCheck hk R)ᵀ).rank < 3 := by
    set M := (specC (by omega : 3 ≤ 6) Czero).map (algebraMap (ZMod 2) K) *
      (systematicParityCheck hk R)ᵀ
    let w : Fin 3 → K := ![0, 1, α]
    have hw_ne : w ≠ 0 := by
      intro h; have h1 := congrFun h 1; simp [w] at h1
    have hw_mul : Mᵀ *ᵥ w = 0 := by
      have hvec : w ᵥ* (specC (by omega : 3 ≤ 6) Czero).map (algebraMap (ZMod 2) K) = c0 := by
        ext i
        fin_cases i <;> simp [w, specC, Czero, c0, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
      have hzero : w ᵥ* M = 0 := by
        change w ᵥ* ((specC (by omega : 3 ≤ 6) Czero).map (algebraMap (ZMod 2) K) *
          (systematicParityCheck hk R)ᵀ) = 0
        rw [← Matrix.vecMul_vecMul, hvec]
        exact (hH c0).mpr (Submodule.mem_sup_left (Submodule.subset_span rfl))
      rw [Matrix.mulVec_transpose]
      exact hzero
    rw [← Matrix.rank_transpose]
    unfold Matrix.rank
    have hker_pos : 0 < Module.finrank K (LinearMap.ker Mᵀ.mulVecLin) := by
      rw [Module.finrank_pos_iff_exists_ne_zero]
      exact ⟨⟨w, hw_mul⟩, fun h => hw_ne (congrArg Subtype.val h)⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
    rw [Module.finrank_fin_fun] at hrn
    omega
  -- Hence Czero must be in RHS (projection of V_FC)
  have hmem_rhs : ∃ S' : Matrix (Fin 6) (Fin 2) (ZMod 2),
      ((fun i : Fin 6 => α ^ (i : ℕ)) ᵥ* (specS (by omega : 1 ≤ 3) S').map (algebraMap (ZMod 2) K)) ᵥ*
        ((specC (by omega : 3 ≤ 6) Czero).map (algebraMap (ZMod 2) K) *
          (systematicParityCheck hk R)ᵀ) = 0 := by
    have h := Set.ext_iff.mp heq_sets Czero
    exact h.mp hmem_lhs
  rcases hmem_rhs with ⟨S', hS'⟩
  set v : Fin 6 → K :=
    ((fun i : Fin 6 => α ^ (i : ℕ)) ᵥ* (specS (by omega : 1 ≤ 3) S').map (algebraMap (ZMod 2) K)) ᵥ*
      (specC (by omega : 3 ≤ 6) Czero).map (algebraMap (ZMod 2) K)
  have hv_mem : v ∈ Ccode ⊔ Submodule.span K {e} := by
    rw [← hH]
    rw [Matrix.vecMul_vecMul]
    exact hS'
  have hv0 : v 0 = 1 := by
    simp only [v, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_six,
      Matrix.map_apply, specC, specS, Czero]
    norm_num
  have hv3 : v 3 = 0 := by
    simp only [v, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.map_apply, specC, Czero]
    norm_num
  rw [Submodule.mem_sup] at hv_mem
  rcases hv_mem with ⟨u1, hu1, u2, hu2, hv_eq⟩
  rw [Submodule.mem_span_singleton] at hu1 hu2
  rcases hu1 with ⟨a, rfl⟩
  rcases hu2 with ⟨b1, rfl⟩
  have h0 : b1 = 1 := by
    have := congrFun hv_eq 0
    simpa [c0, e, hv0] using this
  have h3 : b1 = 0 := by
    have := congrFun hv_eq 3
    simpa [c0, e, hv3] using this
  rw [h0] at h3
  exact one_ne_zero h3

/-- Helper: Direct sign calculation for moving index i to r-1 while keeping others in order. -/
noncomputable def shiftLastPerm {r : ℕ} (i : Fin r) : Equiv.Perm (Fin r) :=
  Equiv.ofBijective
    (fun u : Fin r =>
      if h1 : u.val < i.val then u
      else if h2 : u.val + 1 < r then ⟨u.val + 1, h2⟩
      else i)
    (Finite.injective_iff_bijective.mp (by
      intro a b hab
      dsimp at hab
      split_ifs at hab with ha1 hb1 hb2 ha2 hb1' hb2' ha2' hb1'' hb2''
      · exact hab
      · exfalso; have := congrArg Fin.val hab; dsimp at this; omega
      · exfalso; have := congrArg Fin.val hab; omega
      · exfalso; have := congrArg Fin.val hab; dsimp at this; omega
      · exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
      · exfalso; have := congrArg Fin.val hab; dsimp at this; omega
      · exfalso; have := congrArg Fin.val hab; omega
      · exfalso; have := congrArg Fin.val hab; dsimp at this; omega
      · exact Fin.ext (by omega)))

theorem sign_shiftLastPerm {r : ℕ} (i : Fin r) :
    (Equiv.Perm.sign (shiftLastPerm i) : ℤ) = (-1 : ℤ) ^ (r - 1 - i.val) := by
  -- Proof by induction on d = r - 1 - i.val
  suffices h : ∀ (d : ℕ) (i : Fin r), r - 1 - i.val = d →
      (Equiv.Perm.sign (shiftLastPerm i) : ℤ) = (-1 : ℤ) ^ d from h (r - 1 - i.val) i rfl
  intro d
  induction d with
  | zero =>
    intro i hi
    have hlast : i.val = r - 1 := by omega
    have hid : shiftLastPerm i = 1 := by
      apply Equiv.ext
      intro u
      simp only [shiftLastPerm, Equiv.ofBijective_apply, Equiv.Perm.coe_one, id_eq]
      split_ifs with h1 h2
      · rfl
      · omega
      · exact Fin.ext (by omega)
    rw [hid, map_one]
    simp
  | succ d ih =>
    intro i hi
    have hi_lt : i.val + 1 < r := by have := i.isLt; omega
    let i' : Fin r := ⟨i.val + 1, hi_lt⟩
    have hcomp : shiftLastPerm i = Equiv.swap i i' * shiftLastPerm i' := by
      apply Equiv.ext
      intro u
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, shiftLastPerm, Equiv.ofBijective_apply]
      by_cases hu1 : u.val < i.val
      · have hu1' : u.val < i'.val := by dsimp [i']; omega
        simp only [hu1, hu1', dite_true]
        rw [Equiv.swap_apply_of_ne_of_ne (fun h => by have := congrArg Fin.val h; omega)
          (fun h => by have := congrArg Fin.val h; dsimp [i'] at this; omega)]
      · by_cases hu_eq : u.val = i.val
        · have hu1' : u.val < i'.val := by dsimp [i']; omega
          have hu2 : u.val + 1 < r := by omega
          simp only [hu1, hu1', hu2, dite_false, dite_true]
          have : u = i := Fin.ext hu_eq
          have h1 : (⟨u.val + 1, hu2⟩ : Fin r) = i' := Fin.ext (by dsimp [i']; omega)
          rw [h1, this, Equiv.swap_apply_left]
        · have hu1' : ¬ u.val < i'.val := by dsimp [i']; omega
          by_cases hu2 : u.val + 1 < r
          · simp only [hu1, hu1', hu2, dite_false, dite_true]
            rw [Equiv.swap_apply_of_ne_of_ne
              (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
              (fun h => by have := congrArg Fin.val h; dsimp [i'] at this; omega)]
          · simp only [hu1, hu1', hu2, dite_false]
            rw [Equiv.swap_apply_right]
    rw [hcomp, map_mul, Units.val_mul, Equiv.Perm.sign_swap
      (fun h => by have := congrArg Fin.val h; dsimp [i'] at this; omega)]
    rw [ih i' (by dsimp [i']; omega)]
    simp [pow_succ, mul_comm]

/-- Helper: Minor of specC on replaceCol i j equals (-1)^(r + i + 1) * C' i j. -/
theorem colMinor_specC_replaceCol {Fq : Type*} [CommRing Fq] {r n : ℕ} (hrn : r ≤ n)
    (C' : Matrix (Fin r) (Fin (n - r)) Fq) (i : Fin r) (j : Fin (n - r)) :
    colMinor (specC hrn C') (replaceCol hrn i j).val (replaceCol hrn i j).prop =
      (-1 : Fq) ^ (r + (i.val + 1)) * C' i j := by
  let T := replaceCol hrn i j
  -- Characterize orderEmbOfFin of T
  let g : Fin r → Fin n := fun u =>
    if h1 : u.val < i.val then ⟨u.val, by omega⟩
    else if h2 : u.val + 1 < r then ⟨u.val + 1, by omega⟩
    else ⟨r + j.val, by omega⟩
  have hg_mono : StrictMono g := by
    intro a b hab
    dsimp [g]
    split_ifs with ha1 hb1 hb2 ha2 hb1' hb2' ha2' hb1'' hb2''
    · exact Fin.mk_lt_mk.mpr hab
    · exact Fin.mk_lt_mk.mpr (by omega)
    · exact Fin.mk_lt_mk.mpr (by omega)
    · omega
    · exact Fin.mk_lt_mk.mpr (by omega)
    · exact Fin.mk_lt_mk.mpr (by omega)
    · omega
    · omega
    · omega
  let emb : Fin r ↪o Fin n := OrderEmbedding.ofStrictMono g hg_mono
  have hemb_apply : ∀ u : Fin r, emb u = g u := fun _ => rfl
  have hemb_eq : T.val.orderEmbOfFin T.prop = emb := by
    exact (Finset.orderEmbOfFin_unique' T.prop (f := emb) (fun u => by
      simp only [T, replaceCol, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, hemb_apply, g]
      have hu := u.isLt
      have hi := i.isLt
      split_ifs with h1 h2
      · left; exact ⟨by dsimp; omega, by dsimp; omega⟩
      · left; exact ⟨by dsimp; omega, by dsimp; omega⟩
      · right; rfl)).symm
  set M := (specC hrn C').submatrix id (T.val.orderEmbOfFin T.prop)
  have hperm : (M.submatrix (shiftLastPerm i) id).det =
      (Equiv.Perm.sign (shiftLastPerm i) : Fq) * M.det := by
    rw [Matrix.det_permute]
  have hupper : (M.submatrix (shiftLastPerm i) id).BlockTriangular id := by
    intro a b hab
    simp only [id_eq] at hab
    have ha_lt := a.isLt
    have hb_lt := b.isLt
    have hi_lt := i.isLt
    have hab_val : b.val < a.val := hab
    simp only [Matrix.submatrix_apply, id_eq, M, hemb_eq, hemb_apply,
      specC, shiftLastPerm, Equiv.ofBijective_apply, g]
    have hb_last : b.val + 1 < r := by omega
    by_cases hb1 : b.val < i.val
    · have hbr : b.val < r := by omega
      simp only [hb1, dite_true, Fin.val_mk, hbr]
      by_cases ha1 : a.val < i.val
      · simp only [ha1, dite_true]
        have hne : a.val ≠ b.val := by omega
        simp only [hne, ite_false]
      · by_cases ha2 : a.val + 1 < r
        · simp only [ha1, ha2, dite_false, dite_true, Fin.val_mk]
          have hne : a.val + 1 ≠ b.val := by omega
          simp only [hne, ite_false]
        · simp only [ha1, ha2, dite_false]
          have hne : i.val ≠ b.val := by omega
          simp only [hne, ite_false]
    · simp only [hb1, hb_last, dite_false, dite_true, Fin.val_mk]
      by_cases ha1 : a.val < i.val
      · exfalso; omega
      · by_cases ha2 : a.val + 1 < r
        · simp only [ha1, ha2, dite_false, dite_true, Fin.val_mk]
          have hne : a.val + 1 ≠ b.val + 1 := by omega
          simp only [hne, ite_false]
        · simp only [ha1, ha2, dite_false]
          have hne : i.val ≠ b.val + 1 := by omega
          simp only [hne, ite_false]
  have hdet_upper : (M.submatrix (shiftLastPerm i) id).det = C' i j := by
    rw [Matrix.det_of_upperTriangular hupper]
    have hdiag : ∀ u : Fin r, (M.submatrix (shiftLastPerm i) id) u u =
        if u.val + 1 < r then 1 else C' i j := by
      intro u
      have hu_lt := u.isLt
      have hi_lt := i.isLt
      simp only [Matrix.submatrix_apply, id_eq, M, hemb_eq, hemb_apply,
        specC, shiftLastPerm, Equiv.ofBijective_apply, g]
      by_cases hu1 : u.val < i.val
      · have hu2 : u.val + 1 < r := by omega
        simp only [hu1, hu2, hu_lt, dite_true, ite_true]
      · by_cases hu2 : u.val + 1 < r
        · simp only [hu1, hu2, dite_false, dite_true, ite_true]
        · have hnot : ¬ (r + j.val < r) := by omega
          simp only [hu1, hu2, hnot, dite_false, ite_false]
          have hj_eq : (⟨r + j.val - r, by omega⟩ : Fin (n - r)) = j := Fin.ext (by dsimp; omega)
          rw [hj_eq]
    simp_rw [hdiag]
    have hr_pos : 0 < r := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i)
    rw [Finset.prod_eq_single (⟨r - 1, by omega⟩ : Fin r)]
    · have : ¬ (r - 1 + 1 < r) := by omega
      simp [this]
    · intro u _ hne
      have : u.val + 1 < r := by
        have h1 : u.val ≠ r - 1 := fun h => hne (Fin.ext h)
        omega
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdet_upper] at hperm
  have hsign : (Equiv.Perm.sign (shiftLastPerm i) : Fq) = (-1 : Fq) ^ (r + (i.val + 1)) := by
    have hz : ((Equiv.Perm.sign (shiftLastPerm i) : ℤ) : Fq) =
        (((-1 : ℤ) ^ (r - 1 - i.val) : ℤ) : Fq) := by
      rw [sign_shiftLastPerm]
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one] at hz
    rw [hz]
    have hpar : (r + (i.val + 1)) = (r - 1 - i.val) + 2 * (i.val + 1) := by omega
    rw [hpar, pow_add, pow_mul]
    simp
  rw [hsign] at hperm
  have hsq : (-1 : Fq) ^ (r + (i.val + 1)) * (-1 : Fq) ^ (r + (i.val + 1)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  have hres := congrArg (fun z => (-1 : Fq) ^ (r + (i.val + 1)) * z) hperm
  rw [← mul_assoc, hsq, one_mul] at hres
  exact hres.symm

/-- Proof of Proposition 4. -/
theorem prove_claim_4 : claim_4 := by
  intro Fq Fqm _ _ _ _ _ m n k r hk hrn α b _ R C' hsol hrank
  let v0 : {T : Finset (Fin n) // T.card = r} → Fq :=
    fun T => colMinor (specC hrn C') T.val T.prop
  -- 1. v0 is in the right kernel of maxMinMatrix r b hk R
  have hv0_ker : (maxMinMatrix r b hk R) *ᵥ v0 = 0 := by
    ext ⟨J, i⟩
    simp only [Matrix.mulVec, dotProduct, maxMinMatrix, Pi.zero_apply]
    have hdet0 : colMinor ((specC hrn C').map (algebraMap Fq Fqm) * (systematicParityCheck hk R)ᵀ)
        J.val J.prop = 0 := hsol J.val J.prop
    have hcb : colMinor ((specC hrn C').map (algebraMap Fq Fqm) * (systematicParityCheck hk R)ᵀ)
        J.val J.prop =
        ∑ T : {T : Finset (Fin n) // T.card = r},
          (v0 T) • ((systematicParityCheck hk R)ᵀ.submatrix
            (T.val.orderEmbOfFin T.prop) (J.val.orderEmbOfFin J.prop)).det := by
      unfold colMinor
      have hsub : ((specC hrn C').map (algebraMap Fq Fqm) * (systematicParityCheck hk R)ᵀ).submatrix
            id (J.val.orderEmbOfFin J.prop) =
          (specC hrn C').map (algebraMap Fq Fqm) *
            ((systematicParityCheck hk R)ᵀ.submatrix id (J.val.orderEmbOfFin J.prop)) := by
        ext u v; simp [Matrix.mul_apply, Matrix.submatrix_apply]
      rw [hsub, det_mul_rect]
      refine Finset.sum_congr rfl fun T _ => ?_
      have hmap : ((specC hrn C').map (algebraMap Fq Fqm)).submatrix id
            (T.val.orderEmbOfFin T.prop) =
          ((specC hrn C').submatrix id (T.val.orderEmbOfFin T.prop)).map (algebraMap Fq Fqm) := by
        ext u v; rfl
      rw [hmap]
      have hdet_map : (((specC hrn C').submatrix id (T.val.orderEmbOfFin T.prop)).map
          (algebraMap Fq Fqm)).det =
          algebraMap Fq Fqm ((specC hrn C').submatrix id (T.val.orderEmbOfFin T.prop)).det :=
        (RingHom.map_det (algebraMap Fq Fqm) _).symm
      rw [hdet_map, Algebra.smul_def]
      rfl
    have h0 := congrArg (fun x => b.repr x i) (hcb.symm.trans hdet0)
    rw [map_sum, finsupp_sum_apply, map_zero, Finsupp.zero_apply] at h0
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h0
    simpa [mul_comm] using h0
  -- 2. v0 (initCols hrn) = 1
  have hv0_init : v0 (initCols hrn) = 1 := by
    let emb : Fin r ↪o Fin n :=
      OrderEmbedding.ofStrictMono (fun i : Fin r => (⟨i.val, by omega⟩ : Fin n))
        (fun a b h => Fin.mk_lt_mk.mpr h)
    have hemb_apply : ∀ x : Fin r, emb x = ⟨x.val, by omega⟩ := fun _ => rfl
    have hemb : (initCols hrn).val.orderEmbOfFin (initCols hrn).prop = emb := by
      exact (Finset.orderEmbOfFin_unique' (initCols hrn).prop (f := emb) (fun i => by
        change (⟨i.val, by omega⟩ : Fin n) ∈ Finset.univ.filter (fun x : Fin n => x.val < r)
        simp [i.isLt])).symm
    have hmat : (specC hrn C').submatrix id ((initCols hrn).val.orderEmbOfFin (initCols hrn).prop) = 1 := by
      ext u v
      simp only [Matrix.submatrix_apply, id_eq, hemb, hemb_apply,
        specC, v.isLt, dite_true, Matrix.one_apply, Fin.ext_iff]
    simp [v0, colMinor, hmat]
  -- 3. C' i j = (-1)^(r + i + 1) * v0 (replaceCol hrn i j)
  have hv0_entries : ∀ (i : Fin r) (j : Fin (n - r)),
      C' i j = (-1 : Fq) ^ (r + (i.val + 1)) * v0 (replaceCol hrn i j) := by
    intro i j
    change C' i j = (-1 : Fq) ^ (r + (i.val + 1)) *
      colMinor (specC hrn C') (replaceCol hrn i j).val (replaceCol hrn i j).prop
    rw [colMinor_specC_replaceCol hrn C' i j, ← mul_assoc]
    have hsq : (-1 : Fq) ^ (r + (i.val + 1)) * (-1 : Fq) ^ (r + (i.val + 1)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    rw [hsq, one_mul]
  -- 4. Uniqueness from rank = C(n, r) - 1
  have hker_dim : Module.finrank Fq (LinearMap.ker (maxMinMatrix r b hk R).mulVecLin) = 1 := by
    have hcard : Fintype.card {T : Finset (Fin n) // T.card = r} = Nat.choose n r := by
      have heq_card : Fintype.card {T : Finset (Fin n) // T.card = r} =
          (Finset.powersetCard r (Finset.univ : Finset (Fin n))).card := by
        rw [Fintype.card_subtype]
        congr 1; ext T; simp [Finset.mem_powersetCard]
      rw [heq_card, Finset.card_powersetCard, Finset.card_fin]
    have hrn_thm := LinearMap.finrank_range_add_finrank_ker (maxMinMatrix r b hk R).mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, hcard] at hrn_thm
    have hr_pos : 1 ≤ Nat.choose n r := Nat.choose_pos hrn
    change (maxMinMatrix r b hk R).rank +
      Module.finrank Fq (LinearMap.ker (maxMinMatrix r b hk R).mulVecLin) = Nat.choose n r at hrn_thm
    rw [hrank] at hrn_thm
    omega
  have hv0_ne : v0 ≠ 0 := by
    intro h0
    have := congrFun h0 (initCols hrn)
    rw [hv0_init] at this
    exact one_ne_zero this
  have hker_span : LinearMap.ker (maxMinMatrix r b hk R).mulVecLin = Submodule.span Fq {v0} := by
    apply (Submodule.eq_of_le_of_finrank_le _ _).symm
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hv0_ker
    · rw [finrank_span_singleton hv0_ne, hker_dim]
  have huniq_v : ∀ v : {T : Finset (Fin n) // T.card = r} → Fq,
      (maxMinMatrix r b hk R) *ᵥ v = 0 → v (initCols hrn) = 1 → v = v0 := by
    intro v hv_ker hv_init
    have hv_mem : v ∈ Submodule.span Fq {v0} := by
      rw [← hker_span]; exact hv_ker
    rw [Submodule.mem_span_singleton] at hv_mem
    rcases hv_mem with ⟨c, rfl⟩
    have hc : c = 1 := by
      have := hv_init
      simp only [Pi.smul_apply, smul_eq_mul, hv0_init, mul_one] at this
      exact this
    simp [hc]
  refine ⟨⟨v0, ⟨hv0_ker, hv0_init⟩, fun v ⟨h1, h2⟩ => huniq_v v h1 h2⟩, ?_⟩
  intro v h1 h2
  rw [huniq_v v h1 h2]
  exact ⟨fun _ => rfl, hv0_entries⟩

/-- Proof of Proposition 6. -/
theorem prove_claim_5 : claim_5 := by
  classical
  intro Fq _ _ m n r K b hb M S hS J hJ rRows Cmat
  let F : (Fin b → Fin m) → MvPolynomial (Fin K ⊕ (Fin r × Fin n)) Fq :=
    fun j => MvPolynomial.C (S j) * colMinor (stackRows rRows Cmat j) J hJ
  change ∑ j : Fin b → Fin m, F j = 0
  let i0 : Fin b := ⟨0, by omega⟩
  let i1 : Fin b := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  let τ : Equiv.Perm (Fin b) := Equiv.swap i0 i1
  have hF_eq : ∀ j : Fin b → Fin m, j i0 = j i1 → F j = 0 := by
    intro j heq
    dsimp [F, colMinor]
    have hrow : (⟨0, by omega⟩ : Fin (b + r)) ≠ ⟨1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hdet : ((stackRows rRows Cmat j).submatrix id (J.orderEmbOfFin hJ)).det = 0 := by
      apply Matrix.det_zero_of_row_eq hrow
      funext v
      simp [Matrix.submatrix_apply, stackRows, show 0 < b by omega, show 1 < b by omega, i0, i1, heq]
    rw [hdet, mul_zero]
  have hF_swap : ∀ j : Fin b → Fin m, F (j ∘ τ) = - F j := by
    intro j
    dsimp [F, colMinor]
    rw [hS τ j]
    let σ : Equiv.Perm (Fin (b + r)) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    have hsub : (stackRows rRows Cmat (j ∘ τ)).submatrix id (J.orderEmbOfFin hJ) =
        ((stackRows rRows Cmat j).submatrix id (J.orderEmbOfFin hJ)).submatrix σ id := by
      refine Matrix.ext fun u v => ?_
      simp only [Matrix.submatrix_apply, id_eq, stackRows, Function.comp_apply]
      by_cases hu0 : u.val = 0
      · have hu_eq : u = ⟨0, by omega⟩ := Fin.ext hu0
        rw [hu_eq]
        simp [σ, τ, i0, i1, show 0 < b by omega, show 1 < b by omega]
      · by_cases hu1 : u.val = 1
        · have hu_eq : u = ⟨1, by omega⟩ := Fin.ext hu1
          rw [hu_eq]
          simp [σ, τ, i0, i1, show 0 < b by omega, show 1 < b by omega]
        · have hσ : σ u = u := Equiv.swap_apply_of_ne_of_ne
            (fun h => hu0 (congrArg Fin.val h)) (fun h => hu1 (congrArg Fin.val h))
          rw [hσ]
          split_ifs with hub
          · have hτ : τ ⟨u.val, hub⟩ = ⟨u.val, hub⟩ := Equiv.swap_apply_of_ne_of_ne
              (fun h => hu0 (congrArg Fin.val h)) (fun h => hu1 (congrArg Fin.val h))
            rw [hτ]
          · rfl
    rw [hsub, Matrix.det_permute, Equiv.Perm.sign_swap (by
      intro h; have := congrArg Fin.val h; dsimp at this; omega)]
    simp
  -- Partition Fin b -> Fin m into {j i0 = j i1}, {j i0 < j i1}, {j i1 < j i0}
  let sEq := Finset.univ.filter (fun j : Fin b → Fin m => j i0 = j i1)
  let sLt := Finset.univ.filter (fun j : Fin b → Fin m => j i0 < j i1)
  let sGt := Finset.univ.filter (fun j : Fin b → Fin m => j i1 < j i0)
  have hunion : (Finset.univ : Finset (Fin b → Fin m)) = sEq ∪ (sLt ∪ sGt) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff,
      sEq, sLt, sGt]
    rcases lt_trichotomy (j i0) (j i1) with h | h | h
    · right; left; exact h
    · left; exact h
    · right; right; exact h
  have hdisj1 : Disjoint sEq (sLt ∪ sGt) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [sEq, sLt, sGt, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hj1 hj2
    rcases hj2 with h | h <;> omega
  have hdisj2 : Disjoint sLt sGt := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [sLt, sGt, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    omega
  rw [hunion, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  have hsumEq : ∑ j ∈ sEq, F j = 0 :=
    Finset.sum_eq_zero fun j hj => hF_eq j (Finset.mem_filter.mp hj).2
  have hsumGt : ∑ j ∈ sGt, F j = ∑ j ∈ sLt, - F j := by
    refine Finset.sum_bij (fun j _ => j ∘ τ)
      (fun j hj => by
        simp only [sGt, sLt, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
          τ, Equiv.swap_apply_left, Equiv.swap_apply_right] at hj ⊢
        exact hj)
      (fun a _ b _ h => by
        funext x
        have := congrFun h (τ x)
        simpa [τ] using this)
      (fun j hj => by
        refine ⟨j ∘ τ, ?_, ?_⟩
        · simp only [sGt, sLt, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
            τ, Equiv.swap_apply_left, Equiv.swap_apply_right] at hj ⊢
          exact hj
        · ext x; simp [τ])
      (fun j _ => by
        rw [hF_swap j, neg_neg])
  rw [hsumEq, zero_add, hsumGt, Finset.sum_neg_distrib, add_neg_cancel]

/-- Refutation of Section 1 puncturing parameter p (Lead 3). -/
theorem refute_claim_6 : ¬ claim_6 := by
  intro h
  obtain ⟨p, hp⟩ := h 2 3 1 1 (by omega) (by omega) (by omega) (by decide)
  rcases hp.1 with ⟨hp1, hpn, hineq⟩
  have hp_cases : p = 1 ∨ p = 2 ∨ p = 3 := by omega
  rcases hp_cases with rfl | rfl | rfl <;>
    simp [intChoose] at hineq

/-- Refutation of Table 1 Loidreau puncturing parameter p = 43 (Lead 2). -/
theorem refute_claim_7 : ¬ claim_7 := by
  intro h
  have hmem := h.1
  dsimp at hmem
  omega

/-- Concrete 4x2 matrices over ZMod 3 for refuting Section 5.8 Eq. (31) at b = 2. -/
def ceM : Fin 3 → Matrix (Fin 4) (Fin 2) (ZMod 3)
  | 0 => ![![1, 1], ![1, 1], ![2, 2], ![1, 1]]
  | 1 => ![![0, 1], ![1, 0], ![0, 1], ![1, 2]]
  | 2 => ![![1, 0], ![2, 1], ![1, 2], ![2, 0]]

/-- Left elimination witness E_11 (11 x 12) over ZMod 3 proving rank = 11 for ceM at b = 2. -/
def ceE11 : Matrix (Fin 11) (Fin 12) (ZMod 3) :=
  ![![0, 2, 1, 1, 1, 1, 1, 2, 1, 0, 0, 1],
    ![1, 0, 1, 0, 2, 2, 2, 1, 2, 0, 0, 2],
    ![1, 1, 2, 0, 2, 2, 2, 1, 2, 0, 0, 2],
    ![2, 2, 2, 1, 1, 1, 1, 2, 1, 0, 0, 1],
    ![2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 1, 0, 1, 2, 2, 1, 0, 0, 0, 0],
    ![0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0],
    ![0, 2, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 2, 2, 2, 1, 0, 0, 0, 0],
    ![0, 1, 1, 0, 1, 0, 2, 0, 0, 2, 0, 1],
    ![0, 2, 2, 0, 0, 1, 2, 2, 2, 0, 0, 1]]

/-- Explicit 12x12 matrix of degree-2 Support Minors equations for ceM. -/
def ceA12 : Matrix (Fin 12) (Fin 12) (ZMod 3) :=
  let pairs : Fin 6 → Fin 3 × Fin 3 := ![(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]
  fun ridx cidx =>
    let mult : Fin 3 := ⟨ridx.val / 4, by omega⟩
    let j : Fin 4 := ⟨ridx.val % 4, by omega⟩
    let p := pairs ⟨cidx.val / 2, by omega⟩
    let cbit : Fin 2 := ⟨cidx.val % 2, by omega⟩
    ∑ i : Fin 3,
      let q : Fin 3 × Fin 3 := if mult.val ≤ i.val then (mult, i) else (i, mult)
      if q = p then
        if cbit = 1 then ceM i j 0 else -ceM i j 1
      else 0

/-- Target RREF_11 matrix over ZMod 3. -/
def ceRREF11 : Matrix (Fin 11) (Fin 12) (ZMod 3) :=
  ![![1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

theorem ceE11_mul_ceA12 : ceE11 * ceA12 = ceRREF11 := by
  decide

theorem ceA12_mulVec_v : ceA12 *ᵥ (![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ZMod 3) = 0 := by
  decide

theorem ceRREF11_mulVec_zero (u : Fin 12 → ZMod 3) (h : ceRREF11 *ᵥ u = 0) :
    ∀ c : Fin 12, u c = u 1 * (![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ZMod 3) c := by
  have hrow0 : u 0 + 2 * u 1 = 0 := by
    have h0 := congrFun h 0
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
    have h0_zero : ∀ x : Fin 12, x ∉ ({0, 1} : Finset (Fin 12)) → ceRREF11 0 x = 0 := by decide
    have hsub : ∑ x : Fin 12, ceRREF11 0 x * u x =
        ∑ x ∈ ({0, 1} : Finset (Fin 12)), ceRREF11 0 x * u x := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      rw [h0_zero x hx, zero_mul]
    rw [hsub, Finset.sum_pair (by decide)] at h0
    have hc0 : ceRREF11 0 0 = 1 := by decide
    have hc1 : ceRREF11 0 1 = 2 := by decide
    rw [hc0, hc1, one_mul] at h0
    exact h0
  have hk_one : ∀ k : Fin 10, ceRREF11 ⟨k.val + 1, by omega⟩ ⟨k.val + 2, by omega⟩ = 1 := by decide
  have hk_zero : ∀ (k : Fin 10) (x : Fin 12),
      x ≠ ⟨k.val + 2, by omega⟩ → ceRREF11 ⟨k.val + 1, by omega⟩ x = 0 := by decide
  have hv_zero : ∀ c : Fin 12, c.val ≠ 0 → c.val ≠ 1 →
      (![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ZMod 3) c = 0 := by decide
  have hrowk : ∀ k : Fin 10, u ⟨k.val + 2, by omega⟩ = 0 := by
    intro k
    have hk := congrFun h ⟨k.val + 1, by omega⟩
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hk
    rw [Finset.sum_eq_single (⟨k.val + 2, by omega⟩ : Fin 12)] at hk
    · rw [hk_one k, one_mul] at hk
      exact hk
    · intro x _ hx
      rw [hk_zero k x hx, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  intro c
  by_cases hc0 : c.val = 0
  · have : c = 0 := Fin.ext hc0
    subst this
    have h3 : (3 : ZMod 3) = 0 := by decide
    change u 0 = u 1 * 1
    linear_combination hrow0 - h3 * u 1
  · by_cases hc1 : c.val = 1
    · have : c = 1 := Fin.ext hc1
      subst this
      change u 1 = u 1 * 1
      ring
    · have hge : 2 ≤ c.val := by omega
      let k : Fin 10 := ⟨c.val - 2, by omega⟩
      have hck : c = ⟨k.val + 2, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      rw [hv_zero c hc0 hc1, mul_zero, hck]
      exact hrowk k

/-- Refutation of Section 5.8, Eq. (31) (Lead 1) via b = 2, r = 1, m = 4, n = 2, K = 3 over ZMod 3. -/
theorem refute_claim_8 : ¬ claim_8 := by
  letI : DecidableEq (Sym (Fin 3) 2) := Classical.decEq _
  letI : DecidableEq (Sym (Fin 3) 1) := Classical.decEq _
  intro hclaim
  -- 1. Show ceM has a nontrivial rank <= 1 solution x = (1, 0, 0)
  have hsol : ∃ x : Fin 3 → ZMod 3, x ≠ 0 ∧ (∑ i : Fin 3, x i • ceM i).rank ≤ 1 := by
    refine ⟨![1, 0, 0], ?_, ?_⟩
    · intro h; have := congrFun h 0; simp at this
    · have hsum : (∑ i : Fin 3, (![1, 0, 0] : Fin 3 → ZMod 3) i • ceM i) = ceM 0 := by
        simp [Fin.sum_univ_three]
      rw [hsum]
      unfold Matrix.rank
      let col0 : Fin 4 → ZMod 3 := ![1, 1, 2, 1]
      have hle : LinearMap.range (ceM 0).mulVecLin ≤ Submodule.span (ZMod 3) {col0} := by
        rintro _ ⟨w, rfl⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨w 0 + w 1, ?_⟩
        ext i
        change (w 0 + w 1) * col0 i = (ceM 0 *ᵥ w) i
        fin_cases i <;> simp [ceM, col0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
      have hcol0_ne : col0 ≠ 0 := by
        intro h; have := congrFun h 0; simp [col0] at this
      calc Module.finrank (ZMod 3) (LinearMap.range (ceM 0).mulVecLin)
          ≤ Module.finrank (ZMod 3) (Submodule.span (ZMod 3) {col0}) := Submodule.finrank_mono hle
        _ = 1 := finrank_span_singleton hcol0_ne
  -- 2. Equivalence between supportMinorsLinMatrix 1 ceM 2 and ceA12
  let J0 : {J : Finset (Fin 2) // J.card = 2} := ⟨Finset.univ, by decide⟩
  let T0 : {T : Finset (Fin 2) // T.card = 1} := ⟨{0}, by decide⟩
  let T1 : {T : Finset (Fin 2) // T.card = 1} := ⟨{1}, by decide⟩
  let rowEquiv : Fin 12 ≃
      (Sym (Fin 3) 1 × Fin 4 × {J : Finset (Fin 2) // J.card = 2}) :=
    Equiv.ofBijective
      (fun ridx : Fin 12 =>
        ((⟨{⟨ridx.val / 4, by omega⟩}, rfl⟩ : Sym (Fin 3) 1),
          (⟨ridx.val % 4, by omega⟩ : Fin 4), J0))
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
        intro a b h
        have h1 : (⟨a.val / 4, by omega⟩ : Fin 3) = ⟨b.val / 4, by omega⟩ := by
          have := congrArg (fun p => p.1.val) h
          simpa using this
        have h2 : a.val % 4 = b.val % 4 := by
          have := congrArg (fun p => p.2.1.val) h
          simpa using this
        have h1' : a.val / 4 = b.val / 4 := congrArg Fin.val h1
        exact Fin.ext (by omega), by
        rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_prod, Sym.card_sym_eq_multichoose,
          Nat.multichoose_eq, Fintype.card_fin, Fintype.card_fin]
        have hcardJ : Fintype.card {J : Finset (Fin 2) // J.card = 2} = 1 := by
          rw [Fintype.card_subtype]
          have hfilt : (Finset.univ.filter (fun J : Finset (Fin 2) => J.card = 2)) =
              Finset.powersetCard 2 Finset.univ := by
            ext J; simp [Finset.mem_powersetCard]
          rw [hfilt, Finset.card_powersetCard, Finset.card_fin]
          decide
        rw [hcardJ]; decide⟩)
  let pairs : Fin 6 → Fin 3 × Fin 3 := ![(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]
  have hpairs_le : ∀ k : Fin 6, (pairs k).1.val ≤ (pairs k).2.val := by
    intro k; fin_cases k <;> decide
  have hpairs_inj : Function.Injective pairs := by
    intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; simp [pairs] at h)
  have hmultiset_pair_iff : ∀ (a b c d : Fin 3), c.val ≤ d.val →
      (({a, b} : Multiset (Fin 3)) = {c, d} ↔
        (if a.val ≤ b.val then (a, b) else (b, a)) = (c, d)) := by
    intro a b c d hcd
    constructor
    · intro h
      have hcnt : ∀ x : Fin 3, Multiset.count x ({a, b} : Multiset (Fin 3)) =
          Multiset.count x ({c, d} : Multiset (Fin 3)) :=
        fun x => congrArg (Multiset.count x) h
      have ha_mem : a ∈ ({c, d} : Multiset (Fin 3)) := by
        rw [← h]; exact Multiset.mem_cons_self a _
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha_mem
      rcases ha_mem with hac | had
      · rw [hac] at h ⊢
        have hbd : b = d := Multiset.singleton_inj.mp ((Multiset.cons_inj_right c).mp h)
        rw [hbd, if_pos hcd]
      · rw [had] at h ⊢
        have hbc : b = c := by
          rw [Multiset.pair_comm c d] at h
          exact Multiset.singleton_inj.mp ((Multiset.cons_inj_right d).mp h)
        rw [hbc]
        split_ifs with hle
        · have : c = d := Fin.ext (by omega)
          rw [this]
        · rfl
    · intro h
      split_ifs at h with hle
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact Multiset.pair_comm _ _
  have hT01 : T0 ≠ T1 := by
    intro h; have := congrArg Subtype.val h; simp [T0, T1] at this
  let colMap : Fin 12 → (Sym (Fin 3) 2 × {T : Finset (Fin 2) // T.card = 1}) := fun cidx =>
    let p := pairs ⟨cidx.val / 2, by omega⟩
    (⟨{p.1, p.2}, rfl⟩, if cidx.val % 2 = 0 then T0 else T1)
  have hcol_inj : Function.Injective colMap := by
    intro a b h
    have h2 : (if a.val % 2 = 0 then T0 else T1) = (if b.val % 2 = 0 then T0 else T1) :=
      congrArg Prod.snd h
    have hmod : a.val % 2 = b.val % 2 := by
      by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0
      · omega
      · simp [ha, hb, hT01] at h2
      · simp [ha, hb, hT01.symm] at h2
      · omega
    have h1 : ({(pairs ⟨a.val / 2, by omega⟩).1, (pairs ⟨a.val / 2, by omega⟩).2} : Multiset (Fin 3)) =
        {(pairs ⟨b.val / 2, by omega⟩).1, (pairs ⟨b.val / 2, by omega⟩).2} :=
      congrArg (fun x => x.1.val) h
    have hp_eq : pairs ⟨a.val / 2, by omega⟩ = pairs ⟨b.val / 2, by omega⟩ := by
      have hiff := (hmultiset_pair_iff _ _ _ _ (hpairs_le ⟨b.val / 2, by omega⟩)).mp h1
      rw [if_pos (hpairs_le ⟨a.val / 2, by omega⟩)] at hiff
      exact hiff
    have hdiv : a.val / 2 = b.val / 2 := congrArg Fin.val (hpairs_inj hp_eq)
    exact Fin.ext (by omega)
  have hcard_col : Fintype.card (Sym (Fin 3) 2 × {T : Finset (Fin 2) // T.card = 1}) = 12 := by
    rw [Fintype.card_prod, Sym.card_sym_eq_multichoose, Nat.multichoose_eq, Fintype.card_fin]
    have hcardT : Fintype.card {T : Finset (Fin 2) // T.card = 1} = 2 := by
      have heq : Fintype.card {T : Finset (Fin 2) // T.card = 1} =
          (Finset.powersetCard 1 (Finset.univ : Finset (Fin 2))).card := by
        rw [Fintype.card_subtype]; congr 1; ext T; simp [Finset.mem_powersetCard]
      rw [heq, Finset.card_powersetCard, Finset.card_fin]; decide
    rw [hcardT]
    decide
  let colEquiv : Fin 12 ≃ (Sym (Fin 3) 2 × {T : Finset (Fin 2) // T.card = 1}) :=
    Equiv.ofBijective colMap (by
      rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin, hcard_col]
      exact ⟨hcol_inj, rfl⟩)
  -- Check matrix entries match: supportMinorsLinMatrix 1 ceM 2 (rowEquiv r) (colEquiv c) = ceA12 r c
  have hJ0_emb : J0.val.orderEmbOfFin J0.prop = OrderEmbedding.ofStrictMono id strictMono_id := by
    exact (Finset.orderEmbOfFin_unique' J0.prop (f := OrderEmbedding.ofStrictMono id strictMono_id)
      (fun x => Finset.mem_univ x)).symm
  have herase0 : erasePos J0 0 = T1 := by
    apply Subtype.ext
    simp [erasePos, hJ0_emb, OrderEmbedding.coe_ofStrictMono, J0, T1]
    decide
  have herase1 : erasePos J0 1 = T0 := by
    apply Subtype.ext
    simp [erasePos, hJ0_emb, OrderEmbedding.coe_ofStrictMono, J0, T0]
    decide
  have hcount_pair : ∀ (u v x : Fin 3),
      Multiset.count x ({u, v} : Multiset (Fin 3)) =
        (if u = x then 1 else 0) + (if v = x then 1 else 0) := by decide
  have hcoeff_single : ∀ (a b : Fin 3) (T : {T : Finset (Fin 2) // T.card = 1})
      (cidx : Fin 12),
      (MvPolynomial.X (Sum.inl a) *
        (MvPolynomial.X (Sum.inl b) * MvPolynomial.X (Sum.inr T)) :
        MvPolynomial (Fin 3 ⊕ {T : Finset (Fin 2) // T.card = 1}) (ZMod 3)).coeff
        (monOfDeg (colEquiv cidx).1 (colEquiv cidx).2) =
      if (if a.val ≤ b.val then (a, b) else (b, a)) = pairs ⟨cidx.val / 2, by omega⟩ ∧
          T = (colEquiv cidx).2
      then 1 else 0 := by
    intro a b T cidx
    have hmon :
        (MvPolynomial.X (Sum.inl a) *
          (MvPolynomial.X (Sum.inl b) * MvPolynomial.X (Sum.inr T)) :
          MvPolynomial (Fin 3 ⊕ {T : Finset (Fin 2) // T.card = 1}) (ZMod 3)) =
        MvPolynomial.monomial
          (Finsupp.single (Sum.inl a) 1 + Finsupp.single (Sum.inl b) 1 +
            Finsupp.single (Sum.inr T) 1) 1 := by
      simp [MvPolynomial.X, add_assoc]
    rw [hmon, MvPolynomial.coeff_monomial]
    have hiff :
        (Finsupp.single (Sum.inl a) 1 + Finsupp.single (Sum.inl b) 1 +
          Finsupp.single (Sum.inr T) 1) =
        monOfDeg (colEquiv cidx).1 (colEquiv cidx).2 ↔
        (if a.val ≤ b.val then (a, b) else (b, a)) = pairs ⟨cidx.val / 2, by omega⟩ ∧
          T = (colEquiv cidx).2 := by
      let p := pairs ⟨cidx.val / 2, by omega⟩
      have hcol1 : (colEquiv cidx).1 = ⟨{p.1, p.2}, rfl⟩ := rfl
      have hmd : monOfDeg (colEquiv cidx).1 (colEquiv cidx).2 =
          Finsupp.single (Sum.inl p.1) 1 + Finsupp.single (Sum.inl p.2) 1 +
          Finsupp.single (Sum.inr (colEquiv cidx).2) 1 := by
        unfold monOfDeg
        rw [hcol1]
        change (Multiset.map (fun i => Finsupp.single (Sum.inl i) 1) (p.1 ::ₘ {p.2})).sum +
            Finsupp.single (Sum.inr (colEquiv cidx).2) 1 = _
        rw [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
      rw [hmd]
      constructor
      · intro hEq
        have hT : T = (colEquiv cidx).2 := by
          have hval := congrFun (congrArg DFunLike.coe hEq) (Sum.inr T)
          by_contra hne
          simp [Ne.symm hne] at hval
        subst hT
        refine ⟨?_, rfl⟩
        have hm : ({a, b} : Multiset (Fin 3)) = {p.1, p.2} := by
          ext x
          rw [hcount_pair, hcount_pair]
          have hval := congrFun (congrArg DFunLike.coe hEq) (Sum.inl x)
          simp only [Finsupp.add_apply, Finsupp.single_apply, Sum.inl.injEq, reduceCtorEq,
            ite_false, add_zero] at hval
          exact hval
        exact (hmultiset_pair_iff a b p.1 p.2 (hpairs_le ⟨cidx.val / 2, by omega⟩)).mp hm
      · rintro ⟨hp, rfl⟩
        have hm : ({a, b} : Multiset (Fin 3)) = {p.1, p.2} :=
          (hmultiset_pair_iff a b p.1 p.2 (hpairs_le ⟨cidx.val / 2, by omega⟩)).mpr hp
        ext (x | y)
        · have hcnt := congrArg (Multiset.count x) hm
          rw [hcount_pair, hcount_pair] at hcnt
          simp only [Finsupp.add_apply, Finsupp.single_apply, Sum.inl.injEq, reduceCtorEq,
            ite_false, add_zero]
          exact hcnt
        · simp [Finsupp.single_apply]
    by_cases h1 :
        (Finsupp.single (Sum.inl a) 1 + Finsupp.single (Sum.inl b) 1 +
          Finsupp.single (Sum.inr T) 1) =
        monOfDeg (colEquiv cidx).1 (colEquiv cidx).2
    · rw [if_pos h1, if_pos (hiff.mp h1)]
    · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mpr h2))]
  have hmat_eq : ∀ (ridx cidx : Fin 12),
      supportMinorsLinMatrix 1 ceM 2 (rowEquiv ridx) (colEquiv cidx) = ceA12 ridx cidx := by
    intro ridx cidx
    set mult : Fin 3 := ⟨ridx.val / 4, by omega⟩
    set j : Fin 4 := ⟨ridx.val % 4, by omega⟩
    set p := pairs ⟨cidx.val / 2, by omega⟩
    have hxmon :
        (xMonomial (Fq := ZMod 3) (n := 2) (r := 1) (⟨{mult}, rfl⟩ : Sym (Fin 3) 1)) =
        MvPolynomial.X (Sum.inl mult) := by
      unfold xMonomial
      change (Multiset.map (fun i => MvPolynomial.X (Sum.inl i)) (mult ::ₘ 0)).prod = _
      simp
    have hpull : ∀ (c : ZMod 3)
        (x y z : MvPolynomial (Fin 3 ⊕ {T : Finset (Fin 2) // T.card = 1}) (ZMod 3)),
        x * (MvPolynomial.C c * y * z) = MvPolynomial.C c * (x * (y * z)) := by
      intro c x y z
      rw [mul_assoc (MvPolynomial.C c), mul_left_comm]
    have hpoly :
        supportMinorsDegEq 1 ceM 2 (rowEquiv ridx).1 (rowEquiv ridx).2.1 (rowEquiv ridx).2.2 =
        ∑ i : Fin 3,
          (MvPolynomial.C (ceM i j 0) *
            (MvPolynomial.X (Sum.inl mult) * (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr T1))) +
           -(MvPolynomial.C (ceM i j 1) *
            (MvPolynomial.X (Sum.inl mult) * (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr T0))))) := by
      unfold supportMinorsDegEq supportMinorsEq1
      have hr1 : (rowEquiv ridx).1 = ⟨{mult}, rfl⟩ := rfl
      have hr21 : (rowEquiv ridx).2.1 = j := rfl
      have hr22 : (rowEquiv ridx).2.2 = J0 := rfl
      rw [hr1, hr21, hr22, hxmon, Fin.sum_univ_two, herase0, herase1]
      simp only [hJ0_emb, OrderEmbedding.coe_ofStrictMono, id_eq, Fin.val_zero, pow_zero, one_smul,
        Fin.val_one, pow_one, neg_smul, mul_add, mul_neg, Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hpull, hpull]
    unfold supportMinorsLinMatrix
    rw [hpoly, MvPolynomial.coeff_sum]
    dsimp only [ceA12]
    have hcoeff_add_neg : ∀ (p q : MvPolynomial (Fin 3 ⊕ {T : Finset (Fin 2) // T.card = 1}) (ZMod 3))
        (m : (Fin 3 ⊕ {T : Finset (Fin 2) // T.card = 1}) →₀ ℕ),
        (p + -q).coeff m = p.coeff m - q.coeff m := by
      intro p q m
      change (MvPolynomial.lcoeff (ZMod 3) m) (p + -q) =
        (MvPolynomial.lcoeff (ZMod 3) m) p - (MvPolynomial.lcoeff (ZMod 3) m) q
      rw [map_add, map_neg, sub_eq_add_neg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcoeff_add_neg, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
      hcoeff_single, hcoeff_single]
    by_cases hmod : cidx.val % 2 = 0
    · have hc2 : (colEquiv cidx).2 = T0 := by simp [colEquiv, colMap, hmod]
      have hcb : (⟨cidx.val % 2, by omega⟩ : Fin 2) ≠ 1 := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp only [hc2, hT01.symm, hcb, and_false, and_true, ite_false, mul_zero, zero_sub]
      split_ifs <;> simp [mult, j, p]
    · have hmod1 : cidx.val % 2 = 1 := by omega
      have hc2 : (colEquiv cidx).2 = T1 := by simp [colEquiv, colMap, hmod]
      have hcb : (⟨cidx.val % 2, by omega⟩ : Fin 2) = 1 := Fin.ext hmod1
      simp only [hc2, hT01, hcb, and_false, and_true, ite_false, ite_true, mul_zero, sub_zero]
      split_ifs <;> simp [mult, j, p]
  -- 3. Prove finrank ker (supportMinorsLinMatrix 1 ceM 2).mulVecLin = 1
  have hlin : Module.finrank (ZMod 3)
      (LinearMap.ker (supportMinorsLinMatrix 1 ceM 2).mulVecLin) = 1 := by
    let v12 : Fin 12 → ZMod 3 := ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    let vcol : (Sym (Fin 3) 2 × {T : Finset (Fin 2) // T.card = 1}) → ZMod 3 :=
      v12 ∘ colEquiv.symm
    have hker_iff : ∀ w : (Sym (Fin 3) 2 × {T : Finset (Fin 2) // T.card = 1}) → ZMod 3,
        (supportMinorsLinMatrix 1 ceM 2) *ᵥ w = 0 ↔ ceA12 *ᵥ (w ∘ colEquiv) = 0 := by
      intro w
      constructor
      · intro hw
        ext ridx
        have hr := congrFun hw (rowEquiv ridx)
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hr ⊢
        rw [← Equiv.sum_comp colEquiv] at hr
        simpa [hmat_eq, Function.comp_apply] using hr
      · intro hw
        ext r
        have hr := congrFun hw (rowEquiv.symm r)
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hr ⊢
        rw [← Equiv.sum_comp colEquiv]
        have hreq : ∀ i : Fin 12, supportMinorsLinMatrix 1 ceM 2 r (colEquiv i) =
            ceA12 (rowEquiv.symm r) i := by
          intro i
          rw [← hmat_eq (rowEquiv.symm r) i, Equiv.apply_symm_apply]
        simpa [hreq, Function.comp_apply] using hr
    have hvcol_ker : (supportMinorsLinMatrix 1 ceM 2) *ᵥ vcol = 0 := by
      rw [hker_iff]
      have hcomp : vcol ∘ colEquiv = v12 := by ext i; simp [vcol]
      rw [hcomp]
      exact ceA12_mulVec_v
    have hvcol_ne : vcol ≠ 0 := by
      intro h0
      have := congrFun h0 (colEquiv 0)
      simp [vcol, v12] at this
    have hker_eq : LinearMap.ker (supportMinorsLinMatrix 1 ceM 2).mulVecLin =
        Submodule.span (ZMod 3) {vcol} := by
      apply le_antisymm
      · intro w hw
        have hAw : ceA12 *ᵥ (w ∘ colEquiv) = 0 := (hker_iff w).mp hw
        have hRREFw : ceRREF11 *ᵥ (w ∘ colEquiv) = 0 := by
          rw [← ceE11_mul_ceA12, ← Matrix.mulVec_mulVec, hAw, Matrix.mulVec_zero]
        rw [Submodule.mem_span_singleton]
        refine ⟨(w ∘ colEquiv) 1, ?_⟩
        ext col
        have hfin := ceRREF11_mulVec_zero (w ∘ colEquiv) hRREFw (colEquiv.symm col)
        simpa [vcol, v12] using hfin.symm
      · rw [Submodule.span_singleton_le_iff_mem]
        exact hvcol_ker
    rw [hker_eq, finrank_span_singleton hvcol_ne]
  -- 4. Instantiate claim_8 on β = {0}, j = 0, J = J0, mon = monOfDeg {0,0} T1
  let β0 : Sym (Fin 3) 1 := ⟨{0}, rfl⟩
  let mon0 : (Fin 3 ⊕ {T : Finset (Fin 2) // T.card = 1}) →₀ ℕ :=
    monOfDeg (colEquiv 1).1 (colEquiv 1).2
  have hmem_supp : mon0 ∈ (supportMinorsDegEq 1 ceM 2 β0 0 J0).support := by
    rw [MvPolynomial.mem_support_iff]
    have hcoeff : (supportMinorsDegEq 1 ceM 2 β0 0 J0).coeff mon0 =
        supportMinorsLinMatrix 1 ceM 2 (rowEquiv 0) (colEquiv 1) := rfl
    rw [hcoeff, hmat_eq 0 1]
    decide
  have hdeg := hclaim (ZMod 3) 4 2 1 3 2 (by omega) (by decide) (by omega)
    (by omega) (by omega) (by omega) ceM hsol hlin β0 0 J0 mon0 hmem_supp
  -- Compute ∑ i : Fin 3, mon0 (Sum.inl i) = 2 ≠ 1
  have hdeg2 : (∑ i : Fin 3, mon0 (Sum.inl i)) = 2 := by
    have hcol1 : (colEquiv 1).1 = ⟨{0, 0}, rfl⟩ := rfl
    simp [mon0, monOfDeg, hcol1, Fin.sum_univ_three]
  omega

end Audit.A2858
