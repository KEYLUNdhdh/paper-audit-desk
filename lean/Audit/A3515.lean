import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3515

open Matrix Finset

/-- Count of positive eigenvalues of a real Hermitian matrix. -/
noncomputable def posEigCard {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (hA : A.IsHermitian) : ℕ :=
  (Finset.univ.filter fun i => 0 < hA.eigenvalues i).card

/-- The matrix has exactly one positive eigenvalue. -/
def ExactlyOnePosEig {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : Prop :=
  ∃ hA : A.IsHermitian, posEigCard A hA = 1

/-- Quadratic form of a Hermitian matrix in the eigenbasis coordinates. -/
lemma quad_eq {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (x y : ι → ℝ) :
    x ⬝ᵥ A *ᵥ y = ∑ i, hA.eigenvalues i *
      (((hA.eigenvectorUnitary : Matrix ι ι ℝ).transpose *ᵥ x) i) *
      (((hA.eigenvectorUnitary : Matrix ι ι ℝ).transpose *ᵥ y) i) := by
  conv_lhs => rw [hA.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  conv_lhs => rw [← Matrix.transpose_transpose (hA.eigenvectorUnitary : Matrix ι ι ℝ), Matrix.vecMul_transpose]
  simp only [Matrix.transpose_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply, id_eq]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Signature step: a matrix with exactly one positive eigenvalue satisfies the two-by-two determinant inequality on vectors whose quadratic values are nonnegative. -/
lemma signature_det {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (h1 : posEigCard A hA = 1) (x y : ι → ℝ)
    (hx : 0 ≤ x ⬝ᵥ A *ᵥ x) (hy : 0 ≤ y ⬝ᵥ A *ᵥ y) :
    (x ⬝ᵥ A *ᵥ x) * (y ⬝ᵥ A *ᵥ y) ≤ (x ⬝ᵥ A *ᵥ y) ^ 2 := by
  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp h1
  have hpos : ∀ i, 0 < hA.eigenvalues i ↔ i = i0 := by
    intro i
    constructor
    · intro h
      have hmem : i ∈ Finset.univ.filter (fun i => 0 < hA.eigenvalues i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
      rw [hi0] at hmem
      exact Finset.mem_singleton.mp hmem
    · intro h
      have hmem : i0 ∈ Finset.univ.filter (fun i => 0 < hA.eigenvalues i) := by rw [hi0]; exact Finset.mem_singleton_self i0
      have h2 := (Finset.mem_filter.mp hmem).2
      rwa [h]
  set U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ) with hU
  set a : ι → ℝ := U.transpose *ᵥ x with ha
  set b : ι → ℝ := U.transpose *ᵥ y with hb
  set qx : ℝ := x ⬝ᵥ A *ᵥ x with hqx
  set qy : ℝ := y ⬝ᵥ A *ᵥ y with hqy
  set qxy : ℝ := x ⬝ᵥ A *ᵥ y with hqxy
  have hqx_eq : qx = ∑ i, hA.eigenvalues i * a i * a i := quad_eq hA x x
  have hqy_eq : qy = ∑ i, hA.eigenvalues i * b i * b i := quad_eq hA y y
  have hqxy_eq : qxy = ∑ i, hA.eigenvalues i * a i * b i := quad_eq hA x y
  by_contra hlt
  rw [not_le] at hlt
  have hqxpos : 0 < qx := by
    rcases hx.eq_or_lt with h | h
    · exfalso; rw [← h] at hlt; simp at hlt; nlinarith [sq_nonneg qxy]
    · exact h
  have hqypos : 0 < qy := by
    rcases hy.eq_or_lt with h | h
    · exfalso; rw [← h] at hlt; simp at hlt; nlinarith [sq_nonneg qxy]
    · exact h
  obtain ⟨s, t, hst, hw0⟩ : ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧ s * a i0 + t * b i0 = 0 := by
    by_cases ha0 : a i0 = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [ha0]⟩
    · exact ⟨b i0, -a i0, Or.inr (neg_ne_zero.mpr ha0), by ring⟩
  set z : ι → ℝ := s • x + t • y with hz
  have hzcoord : ∀ i, (U.transpose *ᵥ z) i = s * a i + t * b i := by
    intro i
    simp [hz, ha, hb, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hQsum : z ⬝ᵥ A *ᵥ z = ∑ i, hA.eigenvalues i * (s * a i + t * b i) * (s * a i + t * b i) := by
    rw [quad_eq hA z z]
    apply Finset.sum_congr rfl
    intro i _
    rw [hzcoord i]
  have hQform : z ⬝ᵥ A *ᵥ z = s ^ 2 * qx + 2 * s * t * qxy + t ^ 2 * qy := by
    rw [hQsum, hqx_eq, hqy_eq, hqxy_eq]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hQpos : 0 < z ⬝ᵥ A *ᵥ z := by
    have hdisc : 0 < qx * qy - qxy ^ 2 := by linarith [hlt]
    have hkey : qx * (z ⬝ᵥ A *ᵥ z) = (qx * s + qxy * t) ^ 2 + (qx * qy - qxy ^ 2) * t ^ 2 := by
      rw [hQform]; ring
    rcases eq_or_ne t 0 with ht | ht
    · subst ht
      simp at hkey ⊢
      rw [hQform]
      simp
      exact mul_pos (sq_pos_of_ne_zero (by rcases hst with h | h; exact h; simp at h)) hqxpos
    · have h1' : 0 < qx * (z ⬝ᵥ A *ᵥ z) := by
        rw [hkey]
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdisc (sq_pos_of_ne_zero ht))
      nlinarith [h1', hqxpos]
  have hQnonpos : z ⬝ᵥ A *ᵥ z ≤ 0 := by
    rw [hQsum]
    have hsplit := Finset.add_sum_erase Finset.univ (fun i => hA.eigenvalues i * (s * a i + t * b i) * (s * a i + t * b i)) (Finset.mem_univ i0)
    have hterm0 : hA.eigenvalues i0 * (s * a i0 + t * b i0) * (s * a i0 + t * b i0) = 0 := by
      rw [hw0]; simp
    have hrest : (∑ i ∈ Finset.univ.erase i0, hA.eigenvalues i * (s * a i + t * b i) * (s * a i + t * b i)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i hi
      have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
      have hle : hA.eigenvalues i ≤ 0 := by
        by_contra hgt
        rw [not_le] at hgt
        exact hne ((hpos i).mp hgt)
      have hterm : hA.eigenvalues i * (s * a i + t * b i) * (s * a i + t * b i) =
          hA.eigenvalues i * ((s * a i + t * b i) * (s * a i + t * b i)) := by ring
      rw [hterm]
      exact mul_nonpos_of_nonpos_of_nonneg hle (mul_self_nonneg _)
    linarith [hsplit, hterm0, hrest]
  linarith [hQpos, hQnonpos]

/-- Real symmetric matrices as a submodule. -/
def symmSub (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) where
  carrier := {M | M.IsSymm}
  add_mem' := by
    intro a b ha hb
    show (a + b).transpose = a + b
    rw [Matrix.transpose_add, ha, hb]
  zero_mem' := by
    show (0 : Matrix (Fin d) (Fin d) ℝ).transpose = 0
    rw [Matrix.transpose_zero]
  smul_mem' := by
    intro c a ha
    show (c • a).transpose = c • a
    rw [Matrix.transpose_smul, ha]

/-- Mixed discriminant of a family of square matrices, given by the row-permutation sum obtained from multilinearity of the determinant. -/
noncomputable def mixedDisc {m : ℕ} (A : Fin (m + 2) → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin (m + 2)), Matrix.det (fun i j => A (σ i) i j)

/-- Minkowski sum of scaled convex sets. -/
def minkSum {d : ℕ} (t : Fin d → ℝ) (P : Fin d → Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {x | ∃ y : Fin d → (Fin d → ℝ), (∀ i, ∃ z ∈ P i, t i • z = y i) ∧ ∑ i, y i = x}

/-- A basis of the ambient space contained in a finite configuration. -/
def configBasis (k V : Type) [Field k] [AddCommGroup V] [Module k V] (M B : Finset V) : Prop :=
  B ⊆ M ∧ LinearIndependent k (fun x : B => (x : V)) ∧ Submodule.span k (B : Set V) = ⊤

/-- Number of bases of a configuration containing a given finset. -/
noncomputable def basisCountWithin (k V : Type) [Field k] [AddCommGroup V] [Module k V] [DecidableEq V] (M S : Finset V) : ℕ :=
  Nat.card {B : Finset V // configBasis k V M B ∧ S ⊆ B}

/-- Ratios occurring in the correlation constant, for a fixed ambient space. -/
def ratioSetOver (k V : Type) [Field k] [AddCommGroup V] [Module k V] [DecidableEq V] : Set ℝ :=
  {r | ∃ (M : Finset V) (_ : Submodule.span k (M : Set V) = ⊤) (i j : V),
    i ∈ M ∧ j ∈ M ∧ i ≠ j ∧ i ≠ 0 ∧ j ≠ 0 ∧
    r = ((basisCountWithin k V M ∅ : ℝ) * (basisCountWithin k V M {i, j} : ℝ)) /
        ((basisCountWithin k V M {i} : ℝ) * (basisCountWithin k V M {j} : ℝ))}

/-- All ratios over all ambient spaces over the field. -/
def ratioSetAll (k : Type) [Field k] : Set ℝ :=
  {r | ∃ (V : Type) (hA : AddCommGroup V) (hM : @Module k V _ hA.toAddCommMonoid) (hD : DecidableEq V),
    r ∈ @ratioSetOver k V _ hA hM hD}

/-- The correlation constant as a supremum. -/
noncomputable def corrConst (k : Type) [Field k] : ℝ := sSup (ratioSetAll k)

lemma ratio_le_corrConst {k V : Type} [Field k] [AddCommGroup V] [Module k V] [DecidableEq V]
    (M : Finset V) (hspan : Submodule.span k (M : Set V) = ⊤) (i j : V)
    (hi : i ∈ M) (hj : j ∈ M) (hij : i ≠ j) (hi0 : i ≠ 0) (hj0 : j ≠ 0)
    (hbdd : BddAbove (ratioSetAll k)) :
    ((basisCountWithin k V M ∅ : ℝ) * (basisCountWithin k V M {i, j} : ℝ)) /
        ((basisCountWithin k V M {i} : ℝ) * (basisCountWithin k V M {j} : ℝ)) ≤ corrConst k := by
  apply le_csSup hbdd
  refine ⟨V, inferInstance, inferInstance, inferInstance, M, hspan, i, j, hi, hj, hij, hi0, hj0, rfl⟩

/-- The matrix in the correlation constant theorem, with zero diagonal and pair basis counts off the diagonal. -/
noncomputable def hrMat (k V : Type) [Field k] [AddCommGroup V] [Module k V] [DecidableEq V] (M : Finset V) : Matrix M M ℝ :=
  fun i j => if i = j then 0 else (basisCountWithin k V M {i.1, j.1} : ℝ)

/-- Concrete independence criterion for subsets of the Fano configuration. -/
def fanIndep (S : Finset (Fin 3 → ZMod 2)) : Prop :=
  (∀ x ∈ S, x ≠ 0) ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ∉ S) ∧
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → x + y + z ≠ 0)

lemma fanIndep_iff {S : Finset (Fin 3 → ZMod 2)} (hS : S.card ≤ 3) :
    LinearIndependent (ZMod 2) (fun x : S => (x : Fin 3 → ZMod 2)) ↔ fanIndep S := by
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hchar : ∀ a b : Fin 3 → ZMod 2, a + b = 0 → a = b := by
    intro a b h
    funext i
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.zero_apply] at hi
    have hz2' : ∀ p q : ZMod 2, p + q = 0 → p = q := by decide
    exact hz2' (a i) (b i) hi
  have hdouble : ∀ v : Fin 3 → ZMod 2, v + v = 0 := by
    intro v
    funext i
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    simpa using h2 (v i)
  constructor
  · intro hLI
    have hne : ∀ x ∈ S, x ≠ 0 := by
      intro x hx hx0
      have hg := (Fintype.linearIndependent_iff.mp hLI) (fun y : S => if y = ⟨x, hx⟩ then (1 : ZMod 2) else 0) (by simp [Finset.sum_ite_eq', hx0]) ⟨x, hx⟩
      simp at hg
    have htriple : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → x + y + z ≠ 0 := by
      intro x hx y hy z hz hxy hxz hyz hsum
      have hXY : (⟨x, hx⟩ : S) ≠ ⟨y, hy⟩ := fun h => hxy (Subtype.ext_iff.mp h)
      have hXZ : (⟨x, hx⟩ : S) ≠ ⟨z, hz⟩ := fun h => hxz (Subtype.ext_iff.mp h)
      have hYZ : (⟨y, hy⟩ : S) ≠ ⟨z, hz⟩ := fun h => hyz (Subtype.ext_iff.mp h)
      have hg := (Fintype.linearIndependent_iff.mp hLI)
        (fun w : S => (if w = ⟨x, hx⟩ then (1 : ZMod 2) else 0) + (if w = ⟨y, hy⟩ then (1 : ZMod 2) else 0) + (if w = ⟨z, hz⟩ then (1 : ZMod 2) else 0))
        (by simp [add_smul, Finset.sum_add_distrib, Finset.sum_ite_eq', hXY, hXZ, hYZ, hsum]) ⟨x, hx⟩
      simp [hXY, hXZ] at hg
    refine ⟨hne, ?_, htriple⟩
    intro x hx y hy hxy hxyS
    rcases eq_or_ne (x + y) x with h1 | h1
    · exact hne y hy (by linear_combination h1)
    · rcases eq_or_ne (x + y) y with h2 | h2
      · exact hne x hx (by linear_combination h2)
      · apply htriple x hx y hy (x + y) hxyS hxy _ _ _
        · exact fun h => h1 h.symm
        · exact fun h => h2 h.symm
        · have hsum0 : x + y + (x + y) = 0 := by
            have heq : x + y + (x + y) = (x + y) + (x + y) := by abel
            rw [heq, hdouble]
          exact hsum0
  · intro hfan
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    by_contra hgi
    set T : Finset S := Finset.univ.filter (fun y : S => g y ≠ 0) with hT
    have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgi⟩
    have hTcard_le : T.card ≤ 3 := by
      calc T.card ≤ Finset.univ.card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = S.card := by rw [Finset.card_univ, Fintype.card_coe]
        _ ≤ 3 := hS
    have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨i, hiT⟩
    have hsumT : ∑ y ∈ T, (y : Fin 3 → ZMod 2) = 0 := by
      have h1 : (∑ y ∈ T, (y : Fin 3 → ZMod 2)) = ∑ y ∈ T, g y • (y : Fin 3 → ZMod 2) := by
        apply Finset.sum_congr rfl
        intro y hy
        have hgy : g y ≠ 0 := (Finset.mem_filter.mp hy).2
        have hgy1 : g y = 1 := by
          rcases hz2 (g y) with h | h
          · exact absurd h hgy
          · exact h
        rw [hgy1]; simp
      rw [h1, Finset.sum_subset (Finset.filter_subset _ Finset.univ) (fun y _ hy => by
        have hgy0 : g y = 0 := by
          by_contra hg0
          exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hg0⟩)
        rw [hgy0]; simp)]
      exact hg
    rcases (by omega : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 ∨ T.card = 3) with h | h | h | h
    · omega
    · obtain ⟨y, hyT⟩ := Finset.card_eq_one.mp h
      rw [hyT] at hsumT
      simp at hsumT
      exact hfan.1 (y : Fin 3 → ZMod 2) y.prop hsumT
    · obtain ⟨p, q, hpq, hT2⟩ := Finset.card_eq_two.mp h
      rw [hT2, Finset.sum_pair hpq] at hsumT
      have hval : (p : Fin 3 → ZMod 2) = q := hchar _ _ hsumT
      exact hpq (Subtype.ext hval)
    · obtain ⟨p, q, r, hpq, hpr, hqr, hT3⟩ := Finset.card_eq_three.mp h
      rw [hT3, Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_pair hqr] at hsumT
      rw [← add_assoc] at hsumT
      exact hfan.2.2 (p : Fin 3 → ZMod 2) p.prop (q : Fin 3 → ZMod 2) q.prop (r : Fin 3 → ZMod 2) r.prop
        (fun hv => hpq (Subtype.ext hv)) (fun hv => hpr (Subtype.ext hv)) (fun hv => hqr (Subtype.ext hv)) hsumT

/-- Number of independent subsets of the given size in the Fano configuration. -/
noncomputable def fanIndepNum (i : ℕ) : ℕ :=
  Nat.card {S : Finset (Fin 3 → ZMod 2) // S.card = i ∧ LinearIndependent (ZMod 2) (fun x : S => (x : Fin 3 → ZMod 2))}

def fanConcreteFilter (i : ℕ) : Finset (Finset (Fin 3 → ZMod 2)) :=
  (((Finset.univ.powersetCard i).filter (fun S : Finset (Fin 3 → ZMod 2) => ∀ x ∈ S, x ≠ 0)).filter
    (fun S : Finset (Fin 3 → ZMod 2) => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ∉ S)).filter
    (fun S : Finset (Fin 3 → ZMod 2) => ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → x + y + z ≠ 0)

lemma fanIndepNum_eq (i : ℕ) (hi : i ≤ 3) : fanIndepNum i = (fanConcreteFilter i).card := by
  unfold fanIndepNum
  rw [Nat.card_congr (α := {S : Finset (Fin 3 → ZMod 2) // S.card = i ∧ LinearIndependent (ZMod 2) (fun x : S => (x : Fin 3 → ZMod 2))}) (β := {S : Finset (Fin 3 → ZMod 2) // S ∈ fanConcreteFilter i})
    ⟨fun S => ⟨S.1, by
      have hfan := (fanIndep_iff (S := S.1) (by rw [S.2.1]; exact hi)).mp S.2.2
      simp only [fanConcreteFilter, Finset.mem_filter, Finset.mem_powersetCard]
      exact And.intro (And.intro (And.intro (And.intro (Finset.subset_univ _) S.2.1) hfan.1) hfan.2.1) hfan.2.2⟩,
     fun S => ⟨S.1, by
      have hmem := S.2
      simp only [fanConcreteFilter, Finset.mem_filter, Finset.mem_powersetCard] at hmem
      exact ⟨hmem.1.1.1.2, (fanIndep_iff (S := S.1) (by rw [hmem.1.1.1.2]; exact hi)).mpr ⟨hmem.1.1.2, hmem.1.2, hmem.2⟩⟩⟩,
     fun S => Subtype.ext rfl, fun S => Subtype.ext rfl⟩]
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_ofFinset (fanConcreteFilter i) (fun x => Iff.rfl)

/-- Edges of the complete graph on four vertices, as ordered pairs. -/
def k4Edges : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p => p.1 < p.2

/-- An edge subset is operational when the resulting spanning graph is connected. -/
def k4Oper (S : Finset (Fin 4 × Fin 4)) : Prop :=
  ∀ a b : Fin 4, (SimpleGraph.fromRel (fun x y => (x, y) ∈ S)).Reachable a b

/-- Number of operational edge subsets of a given size. -/
noncomputable def k4o (i : ℕ) : ℕ :=
  Nat.card {S : Finset (Fin 4 × Fin 4) // S ⊆ k4Edges ∧ S.card = i ∧ k4Oper S}

lemma k4o_eq (i : ℕ) : k4o i =
    ((k4Edges.powersetCard i).filter (fun S => ∀ a b : Fin 4, (SimpleGraph.fromRel (fun x y => (x, y) ∈ S)).Reachable a b)).card := by
  unfold k4o
  rw [Nat.card_congr (α := {S : Finset (Fin 4 × Fin 4) // S ⊆ k4Edges ∧ S.card = i ∧ k4Oper S})
    (β := {S : Finset (Fin 4 × Fin 4) // S ∈ (k4Edges.powersetCard i).filter (fun S => ∀ a b : Fin 4, (SimpleGraph.fromRel (fun x y => (x, y) ∈ S)).Reachable a b)})
    ⟨fun S => ⟨S.1, by
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨S.2.1, S.2.2.1⟩, S.2.2.2⟩⟩,
     fun S => ⟨S.1, by
      have hmem := S.2
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hmem
      exact ⟨hmem.1.1, hmem.1.2, hmem.2⟩⟩,
     fun S => Subtype.ext rfl, fun S => Subtype.ext rfl⟩]
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_ofFinset _ (fun x => Iff.rfl)

lemma k4o_values : k4o 0 = 0 ∧ k4o 1 = 0 ∧ k4o 2 = 0 ∧ k4o 3 = 16 ∧ k4o 4 = 15 ∧ k4o 5 = 6 ∧ k4o 6 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [k4o_eq] <;> decide

/-- Proper colorings of the four-cycle. -/
def c4colorings (q : ℕ) : Finset (Fin 4 → Fin q) :=
  Finset.univ.filter fun f => f 0 ≠ f 1 ∧ f 1 ≠ f 2 ∧ f 2 ≠ f 3 ∧ f 3 ≠ f 0

lemma card_filter_ne_fin (q : ℕ) (a : Fin q) : (Finset.univ.filter (fun x : Fin q => x ≠ a)).card = q - 1 := by
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]

lemma c4_fiber_card (q : ℕ) (a b c : Fin q) (hb : b ≠ a) (hc : c ≠ a) :
    ((c4colorings q).filter (fun f => (f 0, f 1, f 3) = (a, b, c))).card =
    (Finset.univ.filter (fun d : Fin q => d ≠ b ∧ d ≠ c)).card := by
  apply Finset.card_bij (fun f _ => f 2)
  · intro f hf
    rw [Finset.mem_filter] at hf
    obtain ⟨hfcol, hφ⟩ := hf
    simp only [c4colorings, Finset.mem_filter, Finset.mem_univ, true_and] at hfcol
    obtain ⟨h01, h12, h23, -⟩ := hfcol
    have hf1 : f 1 = b := by
      have h := congrArg (fun p : Fin q × Fin q × Fin q => p.2.1) hφ; simpa using h
    have hf3 : f 3 = c := by
      have h := congrArg (fun p : Fin q × Fin q × Fin q => p.2.2) hφ; simpa using h
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun h => h12 (hf1.trans h.symm), fun h => h23 (h.trans hf3.symm)⟩
  · intro f hf g hg hfg
    rw [Finset.mem_filter] at hf hg
    obtain ⟨hfcol, hφf⟩ := hf
    obtain ⟨hgcol, hφg⟩ := hg
    have hf0 : f 0 = a := by
      have h := congrArg Prod.fst hφf; simpa using h
    have hg0 : g 0 = a := by
      have h := congrArg Prod.fst hφg; simpa using h
    have hf1 : f 1 = b := by
      have h := congrArg (fun p : Fin q × Fin q × Fin q => p.2.1) hφf; simpa using h
    have hg1 : g 1 = b := by
      have h := congrArg (fun p : Fin q × Fin q × Fin q => p.2.1) hφg; simpa using h
    have hf3 : f 3 = c := by
      have h := congrArg (fun p : Fin q × Fin q × Fin q => p.2.2) hφf; simpa using h
    have hg3 : g 3 = c := by
      have h := congrArg (fun p : Fin q × Fin q × Fin q => p.2.2) hφg; simpa using h
    funext i
    fin_cases i
    · exact hf0.trans hg0.symm
    · exact hf1.trans hg1.symm
    · exact hfg
    · exact hf3.trans hg3.symm
  · intro d hd
    rw [Finset.mem_filter] at hd
    obtain ⟨-, hd1, hd2⟩ := hd
    refine ⟨![a, b, d, c], ?_, ?_⟩
    · rw [Finset.mem_filter]
      constructor
      · simp only [c4colorings, Finset.mem_filter, Finset.mem_univ, true_and]
        simp [Ne.symm hb, Ne.symm hd1, hd2, hc]
      · simp
    · simp

lemma c4_card_eq_sum (q : ℕ) :
    (c4colorings q).card =
    ∑ a : Fin q, ∑ b ∈ Finset.univ.filter (fun x : Fin q => x ≠ a),
      ∑ c ∈ Finset.univ.filter (fun x : Fin q => x ≠ a),
      (Finset.univ.filter (fun d : Fin q => d ≠ b ∧ d ≠ c)).card := by
  have hmaps : Set.MapsTo (fun f : Fin 4 → Fin q => (f 0, f 1, f 3)) (c4colorings q)
      ((Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ).filter (fun p : Fin q × Fin q × Fin q => p.2.1 ≠ p.1 ∧ p.2.2 ≠ p.1)) := by
    intro f hf
    simp only [c4colorings, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hf
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨hf.1.symm, hf.2.2.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ p ∈ (Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ).filter (fun p : Fin q × Fin q × Fin q => p.2.1 ≠ p.1 ∧ p.2.2 ≠ p.1),
      ((c4colorings q).filter (fun f => (f 0, f 1, f 3) = p)).card =
      (Finset.univ.filter (fun d : Fin q => d ≠ p.2.1 ∧ d ≠ p.2.2)).card := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    exact c4_fiber_card q p.1 p.2.1 p.2.2 hp.1 hp.2
  rw [Finset.sum_congr rfl hfib, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_product, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : b ≠ a
  · rw [if_pos hb, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : c ≠ a <;> simp [hb, hc]
  · rw [if_neg hb]
    simp [hb]

lemma c4_inner_card_cast {q : ℕ} (hq : 2 ≤ q) (b c : Fin q) :
    ((Finset.univ.filter (fun d : Fin q => d ≠ b ∧ d ≠ c)).card : ℤ) =
    if b = c then (q : ℤ) - 1 else (q : ℤ) - 2 := by
  by_cases hbc : b = c
  · subst hbc
    rw [if_pos rfl]
    have hfilter : Finset.univ.filter (fun d : Fin q => d ≠ b ∧ d ≠ b) =
        Finset.univ.filter (fun d : Fin q => d ≠ b) := by
      ext x; simp
    rw [hfilter, card_filter_ne_fin, Nat.cast_sub (by omega : (1:ℕ) ≤ q)]; simp
  · rw [if_neg hbc]
    have hfilter : Finset.univ.filter (fun d : Fin q => d ≠ b ∧ d ≠ c) =
        (Finset.univ.erase b).erase c := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      tauto
    rw [hfilter, Finset.card_erase_of_mem (by rw [Finset.mem_erase]; exact ⟨Ne.symm hbc, Finset.mem_univ c⟩),
      Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
    have hsub : q - 1 - 1 = q - 2 := by omega
    rw [hsub, Nat.cast_sub hq]; norm_num

lemma c4_inner_sum {q : ℕ} (hq : 2 ≤ q) (a b : Fin q) (hb : b ≠ a) :
    (∑ c ∈ Finset.univ.filter (fun x : Fin q => x ≠ a), (if b = c then (q : ℤ) - 1 else (q : ℤ) - 2)) =
    ((q : ℤ) - 1) + ((q : ℤ) - 2) ^ 2 := by
  have hbmem : b ∈ Finset.univ.filter (fun x : Fin q => x ≠ a) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
  rw [← Finset.add_sum_erase _ _ hbmem, if_pos rfl]
  have herase : (∑ c ∈ (Finset.univ.filter (fun x : Fin q => x ≠ a)).erase b,
        (if b = c then (q : ℤ) - 1 else (q : ℤ) - 2)) = ((q : ℤ) - 2) ^ 2 := by
    calc (∑ c ∈ (Finset.univ.filter (fun x : Fin q => x ≠ a)).erase b,
          (if b = c then (q : ℤ) - 1 else (q : ℤ) - 2))
        = ∑ c ∈ (Finset.univ.filter (fun x : Fin q => x ≠ a)).erase b, ((q : ℤ) - 2) :=
        Finset.sum_congr rfl (fun c hc => if_neg (Ne.symm (Finset.mem_erase.mp hc).1))
      _ = ((q : ℤ) - 2) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : (((Finset.univ.filter (fun x : Fin q => x ≠ a)).erase b).card : ℤ) = (q : ℤ) - 2 := by
          rw [Finset.card_erase_of_mem hbmem, card_filter_ne_fin]
          have hsub : q - 1 - 1 = q - 2 := by omega
          rw [hsub, Nat.cast_sub hq]; norm_num
        rw [hcard]; ring
  rw [herase]

lemma c4_chromatic (q : ℕ) : ((c4colorings q).card : ℤ) =
    (q : ℤ) ^ 4 - 4 * (q : ℤ) ^ 3 + 6 * (q : ℤ) ^ 2 - 3 * (q : ℤ) := by
  rcases (by omega : q = 0 ∨ q = 1 ∨ 2 ≤ q) with rfl | rfl | hq
  · have hempty : c4colorings 0 = ∅ := by
      ext f
      simp only [c4colorings, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro _
        exact Fin.elim0 (f 0)
      · intro h
        simp at h
    rw [hempty]; simp
  · have hempty : c4colorings 1 = ∅ := by
      ext f
      simp only [c4colorings, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, -, -, -⟩
        exact (h1 (Subsingleton.elim _ _)).elim
      · intro h
        simp at h
    rw [hempty]; norm_num
  · have hcardZ : ((c4colorings q).card : ℤ) =
        ∑ a : Fin q, ∑ b ∈ Finset.univ.filter (fun x : Fin q => x ≠ a),
          ∑ c ∈ Finset.univ.filter (fun x : Fin q => x ≠ a),
          ((Finset.univ.filter (fun d : Fin q => d ≠ b ∧ d ≠ c)).card : ℤ) := by
      rw [c4_card_eq_sum q]; push_cast; rfl
    rw [hcardZ]
    have hsum1 : (∑ a : Fin q, ∑ b ∈ Finset.univ.filter (fun x : Fin q => x ≠ a),
          ∑ c ∈ Finset.univ.filter (fun x : Fin q => x ≠ a),
          ((Finset.univ.filter (fun d : Fin q => d ≠ b ∧ d ≠ c)).card : ℤ)) =
        ∑ a : Fin q, ∑ b ∈ Finset.univ.filter (fun x : Fin q => x ≠ a),
          ∑ c ∈ Finset.univ.filter (fun x : Fin q => x ≠ a),
          (if b = c then (q : ℤ) - 1 else (q : ℤ) - 2) := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _
      exact c4_inner_card_cast hq b c
    rw [hsum1]
    have hsum2 : (∑ a : Fin q, ∑ b ∈ Finset.univ.filter (fun x : Fin q => x ≠ a),
          ∑ c ∈ Finset.univ.filter (fun x : Fin q => x ≠ a),
          (if b = c then (q : ℤ) - 1 else (q : ℤ) - 2)) =
        ∑ a : Fin q, ∑ b ∈ Finset.univ.filter (fun x : Fin q => x ≠ a),
          (((q : ℤ) - 1) + ((q : ℤ) - 2) ^ 2) := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b hb
      exact c4_inner_sum hq a b (Finset.mem_filter.mp hb).2
    rw [hsum2]
    have hcardf : ∀ a : Fin q, ((Finset.univ.filter (fun x : Fin q => x ≠ a)).card : ℤ) = (q : ℤ) - 1 := by
      intro a
      rw [card_filter_ne_fin q a, Nat.cast_sub (by omega : (1:ℕ) ≤ q)]; simp
    calc (∑ a : Fin q, ∑ b ∈ Finset.univ.filter (fun x : Fin q => x ≠ a), (((q : ℤ) - 1) + ((q : ℤ) - 2) ^ 2))
        = ∑ a : Fin q, ((q : ℤ) - 1) * (((q : ℤ) - 1) + ((q : ℤ) - 2) ^ 2) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_const, nsmul_eq_mul, hcardf a]
      _ = (q : ℤ) * (((q : ℤ) - 1) * (((q : ℤ) - 1) + ((q : ℤ) - 2) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      _ = (q : ℤ) ^ 4 - 4 * (q : ℤ) ^ 3 + 6 * (q : ℤ) ^ 2 - 3 * (q : ℤ) := by ring

/-- Graph formed by a finset of edges. -/
def graphicGraph {α : Type} [DecidableEq α] (F : Finset (Sym2 α)) : SimpleGraph α :=
  SimpleGraph.fromRel (fun a b => s(a, b) ∈ F)

/-- Flat of the graphic matroid of a graph, as defined in the paper. -/
def IsGraphicFlat {α : Type} [DecidableEq α] (G : SimpleGraph α) (F : Finset (Sym2 α)) : Prop :=
  ∀ a b : α, G.Adj a b → s(a, b) ∉ F → ¬ (graphicGraph F).Reachable a b

lemma reflTransGen_eq_of_forall_not {α : Type} {r : α → α → Prop} (hr : ∀ x y, ¬ r x y) {a b : α}
    (h : Relation.ReflTransGen r a b) : a = b := by
  induction h with
  | refl => rfl
  | tail _ hstep _ => exact absurd hstep (hr _ _)

lemma graphicGraph_mono {α : Type} [DecidableEq α] {F₁ F₂ : Finset (Sym2 α)} (hF : F₁ ⊆ F₂)
    {a b : α} (h : (graphicGraph F₁).Reachable a b) : (graphicGraph F₂).Reachable a b := by
  have adj_mono : ∀ u v : α, (graphicGraph F₁).Adj u v → (graphicGraph F₂).Adj u v := by
    intro u v huv
    rw [graphicGraph, SimpleGraph.fromRel_adj] at huv ⊢
    exact ⟨huv.1, huv.2.elim (fun hh => Or.inl (hF hh)) (fun hh => Or.inr (hF hh))⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (adj_mono _ _ hstep)

lemma graphicFlat_inter {α : Type} [DecidableEq α] (G : SimpleGraph α) (F₁ F₂ : Finset (Sym2 α))
    (h1 : IsGraphicFlat G F₁) (h2 : IsGraphicFlat G F₂) : IsGraphicFlat G (F₁ ∩ F₂) := by
  intro a b hab hnot hreach
  simp only [Finset.mem_inter, not_and_or] at hnot
  have hreach1 : (graphicGraph F₁).Reachable a b := graphicGraph_mono Finset.inter_subset_left hreach
  have hreach2 : (graphicGraph F₂).Reachable a b := graphicGraph_mono Finset.inter_subset_right hreach
  rcases hnot with hf | hf
  · exact h1 a b hab hf hreach1
  · exact h2 a b hab hf hreach2

lemma graphicFlat_empty {α : Type} [DecidableEq α] (G : SimpleGraph α) : IsGraphicFlat G ∅ := by
  intro a b hab _ hreach
  have hne : a ≠ b := G.ne_of_adj hab
  rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
  have hnone : ∀ x y : α, ¬ (graphicGraph (∅ : Finset (Sym2 α))).Adj x y := by
    intro x y hxy
    rw [graphicGraph, SimpleGraph.fromRel_adj] at hxy
    simp at hxy
  exact hne (reflTransGen_eq_of_forall_not hnone hreach)

/-- Ideal defining the Chow ring of a matroid from its flats. -/
noncomputable def chowIdeal {α : Type} [Fintype α] [DecidableEq α] (ℱ : Finset (Finset α)) :
    Ideal (MvPolynomial {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ} ℝ) :=
  Ideal.span ({y | ∃ i1 i2 : α, i1 ≠ i2 ∧ y =
      (∑ F ∈ Finset.univ.filter (fun F : {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ} => i1 ∈ F.1), MvPolynomial.X F) -
      (∑ F ∈ Finset.univ.filter (fun F : {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ} => i2 ∈ F.1), MvPolynomial.X F)} ∪
    {y | ∃ F1 F2 : {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ}, ¬ F1.1 ⊆ F2.1 ∧ ¬ F2.1 ⊆ F1.1 ∧
      y = MvPolynomial.X F1 * MvPolynomial.X F2})

/-- Chow ring of a matroid. -/
noncomputable abbrev chowRing {α : Type} [Fintype α] [DecidableEq α] (ℱ : Finset (Finset α)) : Type :=
  MvPolynomial {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ} ℝ ⧸ chowIdeal ℱ

/-- Variable of a nonempty proper flat in the Chow ring. -/
noncomputable def chowX {α : Type} [Fintype α] [DecidableEq α] (ℱ : Finset (Finset α))
    (F : {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ}) : chowRing ℱ :=
  Ideal.Quotient.mk _ (MvPolynomial.X F)

lemma chowX_mul_eq_zero {α : Type} [Fintype α] [DecidableEq α] (ℱ : Finset (Finset α))
    (F1 F2 : {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ}) (h1 : ¬ F1.1 ⊆ F2.1) (h2 : ¬ F2.1 ⊆ F1.1) :
    chowX ℱ F1 * chowX ℱ F2 = 0 := by
  have hmem : MvPolynomial.X F1 * MvPolynomial.X F2 ∈ chowIdeal ℱ :=
    Ideal.subset_span (Set.mem_union_right _ ⟨F1, F2, h1, h2, rfl⟩)
  have h0 : Ideal.Quotient.mk (chowIdeal ℱ) (MvPolynomial.X F1 * MvPolynomial.X F2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  simpa [chowX, map_mul] using h0

/-- Degree piece of the Chow ring, spanned by monomials of the given degree. -/
noncomputable def chowPiece {α : Type} [Fintype α] [DecidableEq α] (ℱ : Finset (Finset α)) (q : ℕ) :
    Submodule ℝ (chowRing ℱ) :=
  Submodule.span ℝ {y | ∃ f : Fin q → {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ}, y = ∏ i, chowX ℱ (f i)}

/-- Strictly submodular functions on subsets of the ground set. -/
def strictSubmodFn {α : Type} [Fintype α] [DecidableEq α] (c : Finset α → ℝ) : Prop :=
  c ∅ = 0 ∧ c Finset.univ = 0 ∧ ∀ I1 I2 : Finset α, ¬ I1 ⊆ I2 → ¬ I2 ⊆ I1 →
    c I1 + c I2 > c (I1 ∩ I2) + c (I1 ∪ I2)

lemma cut_strictSubmod {α : Type} [DecidableEq α] (E : Finset α) (I1 I2 : Finset α)
    (h1E : I1 ⊆ E) (h2E : I2 ⊆ E) (h12 : ¬ I1 ⊆ I2) (h21 : ¬ I2 ⊆ I1) :
    ((I1.card : ℝ) * ((E \ I1).card : ℝ) + (I2.card : ℝ) * ((E \ I2).card : ℝ)) >
    ((I1 ∩ I2).card : ℝ) * ((E \ (I1 ∩ I2)).card : ℝ) + ((I1 ∪ I2).card : ℝ) * ((E \ (I1 ∪ I2)).card : ℝ) := by
  have hss1 : I1 ∩ I2 ⊂ I1 := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.inter_subset_left, ?_⟩
    intro heq
    apply h12
    rw [← heq]
    exact Finset.inter_subset_right
  have hss3 : I1 ⊂ I1 ∪ I2 := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_union_left, ?_⟩
    intro heq
    apply h21
    intro x hx
    rw [heq]
    exact Finset.mem_union_right _ hx
  have hax : (I1 ∩ I2).card < I1.card := Finset.card_lt_card hss1
  have hxb : I1.card < (I1 ∪ I2).card := Finset.card_lt_card hss3
  have hab : I1.card + I2.card = (I1 ∩ I2).card + (I1 ∪ I2).card := by
    have h := Finset.card_union_add_card_inter I1 I2
    omega
  have h1sd : ((E \ I1).card : ℝ) = (E.card : ℝ) - (I1.card : ℝ) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h1E, Nat.cast_sub (Finset.card_le_card h1E)]
  have h2sd : ((E \ I2).card : ℝ) = (E.card : ℝ) - (I2.card : ℝ) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h2E, Nat.cast_sub (Finset.card_le_card h2E)]
  have h3sd : ((E \ (I1 ∩ I2)).card : ℝ) = (E.card : ℝ) - ((I1 ∩ I2).card : ℝ) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.Subset.trans Finset.inter_subset_left h1E), Nat.cast_sub (Finset.card_le_card (Finset.Subset.trans Finset.inter_subset_left h1E))]
  have h4sd : ((E \ (I1 ∪ I2)).card : ℝ) = (E.card : ℝ) - ((I1 ∪ I2).card : ℝ) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.union_subset h1E h2E), Nat.cast_sub (Finset.card_le_card (Finset.union_subset h1E h2E))]
  rw [h1sd, h2sd, h3sd, h4sd]
  have habR : (I1.card : ℝ) + (I2.card : ℝ) = ((I1 ∩ I2).card : ℝ) + ((I1 ∪ I2).card : ℝ) := by exact_mod_cast hab
  have haxR : ((I1 ∩ I2).card : ℝ) < (I1.card : ℝ) := by exact_mod_cast hax
  have hxbR : (I1.card : ℝ) < ((I1 ∪ I2).card : ℝ) := by exact_mod_cast hxb
  have hy_eq : (I2.card : ℝ) = ((I1 ∩ I2).card : ℝ) + ((I1 ∪ I2).card : ℝ) - (I1.card : ℝ) := by linarith [habR]
  have hkey : (I1.card : ℝ) * ((E.card : ℝ) - (I1.card : ℝ)) + (I2.card : ℝ) * ((E.card : ℝ) - (I2.card : ℝ)) -
      (((I1 ∩ I2).card : ℝ) * ((E.card : ℝ) - ((I1 ∩ I2).card : ℝ)) + ((I1 ∪ I2).card : ℝ) * ((E.card : ℝ) - ((I1 ∪ I2).card : ℝ))) =
      2 * ((I1.card : ℝ) - ((I1 ∩ I2).card : ℝ)) * (((I1 ∪ I2).card : ℝ) - (I1.card : ℝ)) := by
    rw [hy_eq]; ring
  have hpos : 0 < 2 * ((I1.card : ℝ) - ((I1 ∩ I2).card : ℝ)) * (((I1 ∪ I2).card : ℝ) - (I1.card : ℝ)) := by
    apply mul_pos
    · linarith [haxR]
    · exact sub_pos.mpr hxbR
  linarith [hkey, hpos]

lemma projective_third {P : Type} (lines : Finset (Finset P))
    (h1 : ∀ L ∈ lines, ∃ x y z : P, x ∈ L ∧ y ∈ L ∧ z ∈ L ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z)
    (h2 : ∀ x y : P, x ≠ y → ∃! L, L ∈ lines ∧ x ∈ L ∧ y ∈ L)
    (x y : P) (hxy : x ≠ y) :
    ∃ L ∈ lines, x ∈ L ∧ y ∈ L ∧ ∃ z ∈ L, z ≠ x ∧ z ≠ y := by
  obtain ⟨L, hL, _⟩ := h2 x y hxy
  obtain ⟨a, b, c, haL, hbL, hcL, hab, hac, hbc⟩ := h1 L hL.1
  refine ⟨L, hL.1, hL.2.1, hL.2.2, ?_⟩
  by_cases hax : a = x
  · by_cases hbx : b = x
    · exfalso; exact hab (hax.trans hbx.symm)
    · by_cases hby : b = y
      · refine ⟨c, hcL, ?_, ?_⟩
        · intro hcx; exact hac (hax.trans hcx.symm)
        · intro hcy; exact hbc (hby.trans hcy.symm)
      · exact ⟨b, hbL, hbx, hby⟩
  · by_cases hay : a = y
    · by_cases hbx : b = x
      · refine ⟨c, hcL, ?_, ?_⟩
        · intro hcx; exact hbc (hbx.trans hcx.symm)
        · intro hcy; exact hac (hay.trans hcy.symm)
      · by_cases hby : b = y
        · exfalso; exact hab (hay.trans hby.symm)
        · exact ⟨b, hbL, hbx, hby⟩
    · exact ⟨a, haL, hax, hay⟩

def claim_1 : Prop :=
  ∀ (m : ℕ) (P : Fin m → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ),
    (∀ i, (P i).PosSemidef) →
    (∃ X : symmSub (m + 2), ∃ Y : symmSub (m + 2),
      mixedDisc (Fin.cons X.1 (Fin.cons Y.1 P)) ≠ 0) →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (symmSub (m + 2))) (A : Matrix ι ι ℝ),
      (∀ i j, A i j = mixedDisc (Fin.cons (b i).1 (Fin.cons (b j).1 P))) →
      A.IsSymm → ExactlyOnePosEig A

def claim_2 : Prop :=
  ∀ (m n : ℕ) (Vfun : (Fin (m + 2) → Set (Fin (m + 2) → ℝ)) → ℝ),
    (∀ (P : Fin (m + 2) → Set (Fin (m + 2) → ℝ)) (σ : Equiv.Perm (Fin (m + 2))), Vfun (P ∘ σ) = Vfun P) →
    (∀ (P : Fin (m + 2) → Set (Fin (m + 2) → ℝ)),
      (∀ i, IsCompact (P i) ∧ Convex ℝ (P i) ∧ (P i).Nonempty) →
      ∀ t : Fin (m + 2) → ℝ, (∀ i, 0 ≤ t i) →
      (MeasureTheory.volume (minkSum t P)).toReal =
        ∑ f : Fin (m + 2) → Fin (m + 2), Vfun (P ∘ f) * ∏ j, t (f j)) →
    ∀ (P : Fin m → Set (Fin (m + 2) → ℝ)) (η : Fin n → Set (Fin (m + 2) → ℝ)),
      (∀ i, IsCompact (P i) ∧ Convex ℝ (P i) ∧ (P i).Nonempty) →
      (∀ i, IsCompact (η i) ∧ Convex ℝ (η i) ∧ (η i).Nonempty) →
      ∀ AF : Matrix (Fin n) (Fin n) ℝ,
        (∀ i j, AF i j = Vfun (Fin.cons (η i) (Fin.cons (η j) P))) →
        AF ≠ 0 → AF.IsSymm → ExactlyOnePosEig AF

def claim_3 : Prop :=
  ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] [DecidableEq V] (M : Finset V),
    Submodule.span k (M : Set V) = ⊤ → 2 ≤ Module.finrank k V →
    ExactlyOnePosEig (hrMat k V M)

def claim_4 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (ℱ : Finset (Finset α)),
    Finset.univ ∈ ℱ →
    (∀ F1 ∈ ℱ, ∀ F2 ∈ ℱ, F1 ∩ F2 ∈ ℱ) →
    (∀ F ∈ ℱ, ∀ a : α, a ∉ F → ∃! G, G ∈ ℱ ∧ (F ⊂ G ∧ ∀ H ∈ ℱ, F ⊂ H → G ⊆ H → H = G) ∧ a ∈ G) →
    ∅ ∈ ℱ →
    ∀ (d : ℕ) (deg : chowRing ℱ →ₗ[ℝ] ℝ),
    (∀ (F : Fin d → {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ}), StrictMono (fun i => (F i).1) →
      (∀ G : {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ}, (∀ i, G.1 ⊆ (F i).1 ∨ (F i).1 ⊆ G.1) → ∃ i, G = F i) →
      deg (∏ i, chowX ℱ (F i)) = 1) →
    (∃ F : Fin d → {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ}, StrictMono (fun i => (F i).1) ∧
      (∀ G : {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ}, (∀ i, G.1 ⊆ (F i).1 ∨ (F i).1 ⊆ G.1) → ∃ i, G = F i) ∧
      deg (∏ i, chowX ℱ (F i)) = 1) →
    ∀ (q : ℕ), 2 * q ≤ d → ∀ (L : Fin (d - 2 * q + 1) → chowRing ℱ)
      (c : Fin (d - 2 * q + 1) → (Finset α → ℝ)),
      (∀ i, strictSubmodFn (c i)) →
      (∀ i, L i = ∑ F : {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ}, c i F.1 • chowX ℱ F) →
      (∀ η ∈ chowPiece ℱ q, (∀ ξ ∈ chowPiece ℱ (d - q), deg (η * ξ) = 0) → η = 0) ∧
      (∀ ξ ∈ chowPiece ℱ (d - q), (∀ η ∈ chowPiece ℱ q, deg (η * ξ) = 0) → ξ = 0) ∧
      (∀ η ∈ chowPiece ℱ q, (∏ i : Fin (d - 2 * q), L i.succ) * η = 0 → η = 0) ∧
      (∀ ξ ∈ chowPiece ℱ (d - q), ∃ η ∈ chowPiece ℱ q, (∏ i : Fin (d - 2 * q), L i.succ) * η = ξ) ∧
      (∀ η ∈ chowPiece ℱ q, (∏ i, L i) * η = 0 → η ≠ 0 →
        0 < (-1 : ℝ) ^ q * deg ((∏ i : Fin (d - 2 * q), L i.succ) * η * η))

def claim_5 : Prop :=
  ∀ B : Matrix (Fin 2) (Fin 2) ℝ, B.IsSymm → ExactlyOnePosEig B → B.det ≤ 0

def claim_6 : Prop :=
  ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] [DecidableEq V] (M : Finset V),
    Submodule.span k (M : Set V) = ⊤ → ∀ i j : V, i ∈ M → j ∈ M → i ≠ j → i ≠ 0 → j ≠ 0 →
    BddAbove (ratioSetAll k) →
    ((basisCountWithin k V M ∅ : ℝ) * (basisCountWithin k V M {i, j} : ℝ)) /
        ((basisCountWithin k V M {i} : ℝ) * (basisCountWithin k V M {j} : ℝ)) ≤ corrConst k

def claim_7 : Prop :=
  ∀ q : ℕ, ((c4colorings q).card : ℤ) =
    (q : ℤ) ^ 4 - 4 * (q : ℤ) ^ 3 + 6 * (q : ℤ) ^ 2 - 3 * (q : ℤ)

def claim_8 : Prop :=
  fanIndepNum 0 = 1 ∧ fanIndepNum 1 = 7 ∧ fanIndepNum 2 = 21 ∧ fanIndepNum 3 = 28

def claim_9 : Prop :=
  ∀ q : ℝ, (∑ i ∈ Finset.range 7, (k4o i : ℝ) * (1 - q) ^ i * q ^ (6 - i)) =
      16 * q ^ 3 * (1 - q) ^ 3 + 15 * q ^ 2 * (1 - q) ^ 4 + 6 * q * (1 - q) ^ 5 + (1 - q) ^ 6 ∧
    (16 * q ^ 3 * (1 - q) ^ 3 + 15 * q ^ 2 * (1 - q) ^ 4 + 6 * q * (1 - q) ^ 5 + (1 - q) ^ 6) =
      (1 - q) ^ 3 * (6 * q ^ 3 + 6 * q ^ 2 + 3 * q + 1)

lemma graphicGraph_adj_iff {α : Type} [DecidableEq α] (F : Finset (Sym2 α)) (a b : α) :
    (graphicGraph F).Adj a b ↔ a ≠ b ∧ s(a, b) ∈ F := by
  rw [graphicGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, by rwa [Sym2.eq_swap] at h⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

def claim_10 : Prop :=
  ∀ {α : Type} [DecidableEq α] [Fintype α] (G : SimpleGraph α) (E : Finset (Sym2 α)),
    (∀ e : Sym2 α, e ∈ E ↔ ∃ a b : α, G.Adj a b ∧ e = s(a, b)) →
    IsGraphicFlat G E ∧ IsGraphicFlat G ∅ ∧
    (∀ F1 F2 : Finset (Sym2 α), F1 ⊆ E → F2 ⊆ E →
      IsGraphicFlat G F1 → IsGraphicFlat G F2 → IsGraphicFlat G (F1 ∩ F2)) ∧
    (∀ F : Finset (Sym2 α), F ⊆ E → IsGraphicFlat G F → ∀ e ∈ E, e ∉ F →
      ∃! H : Finset (Sym2 α), H ⊆ E ∧ IsGraphicFlat G H ∧ F ⊂ H ∧ e ∈ H ∧
        (∀ H' : Finset (Sym2 α), H' ⊆ E → IsGraphicFlat G H' → F ⊂ H' → e ∈ H' → H ⊆ H'))

def claim_11 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (ℱ : Finset (Finset α)),
    chowIdeal ℱ = Ideal.span ({y | ∃ i1 i2 : α, i1 ≠ i2 ∧ y =
      (∑ F ∈ Finset.univ.filter (fun F : {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ} => i1 ∈ F.1), MvPolynomial.X F) -
      (∑ F ∈ Finset.univ.filter (fun F : {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ} => i2 ∈ F.1), MvPolynomial.X F)} ∪
    {y | ∃ F1 F2 : {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ}, ¬ F1.1 ⊆ F2.1 ∧ ¬ F2.1 ⊆ F1.1 ∧
      y = MvPolynomial.X F1 * MvPolynomial.X F2}) ∧
    ∀ (F1 F2 : {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ}),
    ¬ F1.1 ⊆ F2.1 → ¬ F2.1 ⊆ F1.1 → chowX ℱ F1 * chowX ℱ F2 = 0

def claim_12 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (ℱ : Finset (Finset α)) (c : Finset α → ℝ),
    strictSubmodFn c →
    (∑ F : {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ}, c F.1 • chowX ℱ F) ∈ chowPiece ℱ 1 ∧
    ∃ K : Set (chowRing ℱ), (∀ y, y ∈ K ↔ ∃ c' : Finset α → ℝ, strictSubmodFn c' ∧
      y = ∑ F : {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ}, c' F.1 • chowX ℱ F) ∧
      (∑ F : {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ}, c F.1 • chowX ℱ F) ∈ K

/-- Subspace of a projective space as in the paper. -/
def IsProjSubspace {P : Type} (lines : Finset (Finset P)) (S : Set P) : Prop :=
  ∀ x y : P, x ∈ S → y ∈ S → x ≠ y → ∀ L ∈ lines, x ∈ L → y ∈ L → ∀ z ∈ L, z ∈ S

def claim_13 : Prop :=
  ∀ {P : Type} (lines : Finset (Finset P)),
    (∀ L ∈ lines, ∃ x y z : P, x ∈ L ∧ y ∈ L ∧ z ∈ L ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z) →
    (∀ x y : P, x ≠ y → ∃! L, L ∈ lines ∧ x ∈ L ∧ y ∈ L) →
    (∀ x y z w : P, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      (∀ L ∈ lines, ¬ (x ∈ L ∧ y ∈ L ∧ z ∈ L)) → (∀ L ∈ lines, ¬ (x ∈ L ∧ y ∈ L ∧ w ∈ L)) →
      (∀ L ∈ lines, ¬ (x ∈ L ∧ z ∈ L ∧ w ∈ L)) → (∀ L ∈ lines, ¬ (y ∈ L ∧ z ∈ L ∧ w ∈ L)) →
      (∃ L1 ∈ lines, ∃ L2 ∈ lines, x ∈ L1 ∧ y ∈ L1 ∧ z ∈ L2 ∧ w ∈ L2 ∧ ∃ p : P, p ∈ L1 ∧ p ∈ L2) →
      ∃ L3 ∈ lines, ∃ L4 ∈ lines, x ∈ L3 ∧ z ∈ L3 ∧ y ∈ L4 ∧ w ∈ L4 ∧ ∃ p : P, p ∈ L3 ∧ p ∈ L4) →
    ∀ E : Finset P,
      ((E : Set P) ∈ {F : Set P | ∃ S : Set P, IsProjSubspace lines S ∧ F = (E : Set P) ∩ S}) ∧
      (∀ F1 ∈ {F : Set P | ∃ S : Set P, IsProjSubspace lines S ∧ F = (E : Set P) ∩ S},
        ∀ F2 ∈ {F : Set P | ∃ S : Set P, IsProjSubspace lines S ∧ F = (E : Set P) ∩ S},
        F1 ∩ F2 ∈ {F : Set P | ∃ S : Set P, IsProjSubspace lines S ∧ F = (E : Set P) ∩ S}) ∧
      (∅ ∈ {F : Set P | ∃ S : Set P, IsProjSubspace lines S ∧ F = (E : Set P) ∩ S}) ∧
      (∀ F ∈ {F : Set P | ∃ S : Set P, IsProjSubspace lines S ∧ F = (E : Set P) ∩ S},
        ∀ p ∈ (E : Set P), p ∉ F →
        ∃! G, G ∈ {F : Set P | ∃ S : Set P, IsProjSubspace lines S ∧ F = (E : Set P) ∩ S} ∧
          F ⊂ G ∧ p ∈ G ∧
          (∀ G' ∈ {F : Set P | ∃ S : Set P, IsProjSubspace lines S ∧ F = (E : Set P) ∩ S},
            F ⊂ G' → p ∈ G' → G ⊆ G'))

theorem prove_claim_5 : claim_5 := by
  intro B _hBsymm hB
  obtain ⟨hBh, hcard⟩ := hB
  have hdet : B.det = ∏ i, hBh.eigenvalues i := by
    have h := hBh.det_eq_prod_eigenvalues
    simpa using h
  rw [hdet, Fin.prod_univ_two]
  set F : Finset (Fin 2) := Finset.univ.filter (fun i => 0 < hBh.eigenvalues i) with hF
  have hcard' : F.card = 1 := hcard
  by_cases h0 : 0 < hBh.eigenvalues 0
  · have hnot1 : ¬ 0 < hBh.eigenvalues 1 := by
      intro h1
      have hsub : ({0, 1} : Finset (Fin 2)) ⊆ F := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rw [hF]
        rcases hj with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h0⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ 1, h1⟩
      have hle := Finset.card_le_card hsub
      rw [hcard'] at hle
      have hcard01 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
      omega
    exact mul_nonpos_of_nonneg_of_nonpos h0.le (le_of_not_gt hnot1)
  · have hn0 : hBh.eigenvalues 0 ≤ 0 := le_of_not_gt h0
    have h1 : 0 < hBh.eigenvalues 1 := by
      by_contra hnot1
      have hFempty : F = ∅ := by
        ext j
        fin_cases j
        · simp [hF, h0]
        · simp [hF, hnot1]
      rw [hFempty] at hcard'
      simp at hcard'
    exact mul_nonpos_of_nonpos_of_nonneg hn0 h1.le

theorem prove_claim_6 : claim_6 := by
  intro k V _ _ _ _ M hspan i j hi hj hij hi0 hj0 hbdd
  exact ratio_le_corrConst M hspan i j hi hj hij hi0 hj0 hbdd

theorem prove_claim_7 : claim_7 := by
  intro q
  exact c4_chromatic q

theorem prove_claim_8 : claim_8 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [fanIndepNum_eq _ (by norm_num)] <;> decide

theorem prove_claim_9 : claim_9 := by
  intro q
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := k4o_values
  constructor
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [h0, h1, h2, h3, h4, h5, h6]
    push_cast
    ring
  · ring

theorem prove_claim_10 : claim_10 := by
  intro α _ _ G E hE
  classical
  refine ⟨?_, graphicFlat_empty G, ?_, ?_⟩
  · intro a b hab hnot _
    exact hnot ((hE _).mpr ⟨a, b, hab, rfl⟩)
  · intro F1 F2 _ _ h1 h2
    exact graphicFlat_inter G F1 F2 h1 h2
  · intro F hFE hFflat e heE heF
    obtain ⟨a0, b0, hab0, he0⟩ := (hE e).mp heE
    set F0 : Finset (Sym2 α) := insert e F with hF0
    set H : Finset (Sym2 α) := E.filter (fun e' => ∃ a b : α, e' = s(a, b) ∧
      (graphicGraph F0).Reachable a b) with hH
    have hHmem : ∀ e' : Sym2 α, e' ∈ H ↔ e' ∈ E ∧ ∃ a b : α, e' = s(a, b) ∧
        (graphicGraph F0).Reachable a b := by
      intro e'
      simp only [hH, Finset.mem_filter]
    have reach_of_mem : ∀ {a b : α}, G.Adj a b → s(a, b) ∈ F0 →
        (graphicGraph F0).Reachable a b := by
      intro a b hab hmem
      exact ((graphicGraph_adj_iff F0 a b).mpr ⟨G.ne_of_adj hab, hmem⟩).reachable
    have hHF : ∀ {x y : α}, (graphicGraph H).Reachable x y →
        (graphicGraph F0).Reachable x y := by
      intro x y hxy
      rw [SimpleGraph.reachable_iff_reflTransGen] at hxy ⊢
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        obtain ⟨hne, hmem⟩ := (graphicGraph_adj_iff H _ _).mp hstep
        obtain ⟨-, a', b', heq, hr'⟩ := (hHmem _).mp hmem
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Relation.ReflTransGen.trans ih ((SimpleGraph.reachable_iff_reflTransGen _ _).mp hr')
        · exact Relation.ReflTransGen.trans ih ((SimpleGraph.reachable_iff_reflTransGen _ _).mp hr'.symm)
    have hHE : H ⊆ E := fun e' he' => ((hHmem e').mp he').1
    have hFH : F ⊆ H := by
      intro e' he'F
      obtain ⟨a, b, hab, rfl⟩ := (hE e').mp (hFE he'F)
      refine (hHmem _).mpr ⟨hFE he'F, a, b, rfl, ?_⟩
      apply reach_of_mem hab
      rw [hF0]
      exact Finset.mem_insert_of_mem he'F
    have heH : e ∈ H := by
      refine (hHmem e).mpr ⟨heE, a0, b0, he0, ?_⟩
      apply reach_of_mem hab0
      rw [hF0, ← he0]
      exact Finset.mem_insert_self e F
    have hneFH : F ≠ H := by
      intro hEq
      rw [← hEq] at heH
      exact heF heH
    have hFsubH : F ⊂ H := Finset.ssubset_iff_subset_ne.mpr ⟨hFH, hneFH⟩
    have hcore : ∀ H' : Finset (Sym2 α), H' ⊆ E → IsGraphicFlat G H' → F ⊆ H' → e ∈ H' →
        H ⊆ H' := by
      intro H' hH'E hH'flat hFH' heH' e' he'H
      obtain ⟨he'E, a, b, heq, hrF0⟩ := (hHmem e').mp he'H
      obtain ⟨a', b', hab', heq'⟩ := (hE e').mp he'E
      have hab : G.Adj a b := by
        rcases Sym2.eq_iff.mp (heq.symm.trans heq') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab'
        · exact hab'.symm
      have hsubF0 : F0 ⊆ H' := by
        rw [hF0]
        exact Finset.insert_subset heH' hFH'
      have hrH' : (graphicGraph H').Reachable a b := graphicGraph_mono hsubF0 hrF0
      by_contra hnot
      have hnot' : s(a, b) ∉ H' := by
        rw [← heq]
        exact hnot
      exact hH'flat a b hab hnot' hrH'
    have hHflat : IsGraphicFlat G H := by
      intro a b hab hnot hrH
      apply hnot
      exact (hHmem _).mpr ⟨(hE _).mpr ⟨a, b, hab, rfl⟩, a, b, rfl, hHF hrH⟩
    have hHmin : ∀ H' : Finset (Sym2 α), H' ⊆ E → IsGraphicFlat G H' → F ⊂ H' → e ∈ H' →
        H ⊆ H' :=
      fun H' h1 h2 h3 h4 => hcore H' h1 h2 h3.subset h4
    refine ⟨H, ⟨hHE, hHflat, hFsubH, heH, hHmin⟩, ?_⟩
    intro H' hH'
    obtain ⟨hH'E, hH'flat, hFH', heH', hH'min⟩ := hH'
    have hHH' : H ⊆ H' := hcore H' hH'E hH'flat hFH'.subset heH'
    have hH'H : H' ⊆ H := hH'min H hHE hHflat hFsubH heH
    exact Finset.Subset.antisymm hH'H hHH'

theorem prove_claim_11 : claim_11 := by
  intro α _ _ ℱ
  refine ⟨rfl, ?_⟩
  intro F1 F2 h1 h2
  exact chowX_mul_eq_zero ℱ F1 F2 h1 h2

theorem prove_claim_12 : claim_12 := by
  intro α _ _ ℱ c hc
  constructor
  · apply Submodule.sum_mem
    intro F _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨fun _ => F, ?_⟩
    simp
  · refine ⟨{y | ∃ c' : Finset α → ℝ, strictSubmodFn c' ∧ y =
      ∑ F : {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ}, c' F.1 • chowX ℱ F},
      fun y => Iff.rfl, ⟨c, hc, rfl⟩⟩

theorem prove_claim_13 : claim_13 := by
  intro P lines _ _ _ E
  have hsub_univ : IsProjSubspace lines Set.univ := by
    intro x y _ _ _ L _ _ _ z _
    exact Set.mem_univ z
  have hsub_empty : IsProjSubspace lines (∅ : Set P) := by
    intro x y hx
    simp at hx
  refine ⟨⟨Set.univ, hsub_univ, by simp⟩, ?_, ⟨∅, hsub_empty, by simp⟩, ?_⟩
  · intro F1 hF1 F2 hF2
    obtain ⟨S1, hS1, rfl⟩ := hF1
    obtain ⟨S2, hS2, rfl⟩ := hF2
    refine ⟨S1 ∩ S2, ?_, ?_⟩
    · intro x y hx hy hxy L hL hxL hyL z hzL
      exact ⟨hS1 x y hx.1 hy.1 hxy L hL hxL hyL z hzL,
        hS2 x y hx.2 hy.2 hxy L hL hxL hyL z hzL⟩
    · ext x
      simp only [Set.mem_inter_iff]
      tauto
  · intro F hF p hpE hpF
    obtain ⟨S0, hS0, rfl⟩ := hF
    set A0 : Set P := ((E : Set P) ∩ S0) ∪ {p} with hA0
    set Sstar : Set P := ⋂₀ {S : Set P | IsProjSubspace lines S ∧ A0 ⊆ S} with hSstar
    have hSstar_sub : IsProjSubspace lines Sstar := by
      intro x y hx hy hxy L hL hxL hyL z hzL
      rw [hSstar] at hx hy ⊢
      apply Set.mem_sInter.mpr
      intro S hS
      exact hS.1 x y (Set.mem_sInter.mp hx S hS) (Set.mem_sInter.mp hy S hS) hxy L hL hxL hyL z hzL
    have hA0S : A0 ⊆ Sstar := by
      intro x hx
      rw [hSstar]
      exact Set.mem_sInter.mpr (fun S hS => hS.2 hx)
    have hSstar_min : ∀ S : Set P, IsProjSubspace lines S → A0 ⊆ S → Sstar ⊆ S := by
      intro S hS1 hS2
      rw [hSstar]
      exact Set.sInter_subset_of_mem ⟨hS1, hS2⟩
    set G : Set P := (E : Set P) ∩ Sstar with hG
    have hpA0 : p ∈ A0 := Set.mem_union_right _ (by simp)
    have hpG : p ∈ G := ⟨hpE, hA0S hpA0⟩
    have hGcoll : G ∈ {F : Set P | ∃ S : Set P, IsProjSubspace lines S ∧ F = (E : Set P) ∩ S} :=
      ⟨Sstar, hSstar_sub, rfl⟩
    have hFG : ((E : Set P) ∩ S0) ⊂ G := by
      refine ⟨?_, fun h => hpF (h hpG)⟩
      intro x hx
      exact ⟨hx.1, hA0S (Set.mem_union_left _ hx)⟩
    have hcore : ∀ G' : Set P,
        (∃ S : Set P, IsProjSubspace lines S ∧ G' = (E : Set P) ∩ S) →
        ((E : Set P) ∩ S0) ⊆ G' → p ∈ G' → G ⊆ G' := by
      intro G' hG'ex hFG' hpG'
      obtain ⟨S', hS', rfl⟩ := hG'ex
      have hA0S' : A0 ⊆ S' := by
        intro x hx
        simp only [hA0, Set.mem_union, Set.mem_singleton_iff] at hx
        rcases hx with hx | rfl
        · exact (hFG' hx).2
        · exact hpG'.2
      intro x hx
      exact ⟨hx.1, hSstar_min S' hS' hA0S' hx.2⟩
    have hGmin : ∀ G' ∈ {F : Set P | ∃ S : Set P, IsProjSubspace lines S ∧ F = (E : Set P) ∩ S},
        ((E : Set P) ∩ S0) ⊂ G' → p ∈ G' → G ⊆ G' :=
      fun G' hG'coll hFG' hpG' => hcore G' hG'coll hFG'.subset hpG'
    refine ⟨G, ⟨hGcoll, hFG, hpG, hGmin⟩, ?_⟩
    intro G' hG'
    obtain ⟨hG'coll, hFG', hpG', hG'min⟩ := hG'
    have hGG' : G ⊆ G' := hcore G' hG'coll hFG'.subset hpG'
    have hG'G : G' ⊆ G := hG'min G hGcoll hFG hpG
    exact Set.Subset.antisymm hG'G hGG'

end Audit.A3515
