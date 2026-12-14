import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3568

/-!
Formalisation of arXiv:1604.07863,
Group rings, G-codes and constructions of self-dual and formally self-dual codes.

The paper works over a finite commutative Frobenius ring.  Mathlib has no Frobenius-ring
class and no coding theory over rings, so the results are formalised over an arbitrary
commutative ring R (a strict generalisation); finiteness only enters through the explicit
cardinality hypotheses, which are stated verbatim.  The matrix sigma v is
(sigma v) a b = v.coeff (a^-1 * b), i.e. equation (2) of the paper for the canonical
enumeration of the group by its own elements.
-/

open Matrix

variable {R : Type*} [CommRing R]
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-! ## The matrix of an element of the group ring -/

/-- Permutation matrix of right multiplication by g. -/
noncomputable def grRmat (g : G) : Matrix G G R := fun a b => if a * g = b then 1 else 0

theorem grRmat_one : (grRmat (1 : G) : Matrix G G R) = 1 := by
  ext a b
  simp only [grRmat, Matrix.one_apply, mul_one]

theorem grRmat_mul (g h : G) : (grRmat (g * h) : Matrix G G R) = grRmat g * grRmat h := by
  ext a b
  show (if a * (g * h) = b then (1 : R) else 0)
      = ∑ k : G, (if a * g = k then (1 : R) else 0) * (if k * h = b then 1 else 0)
  rw [Finset.sum_eq_single (a * g)]
  · simp only [ite_true, one_mul, mul_assoc]
  · intro k _ hk
    rw [if_neg (Ne.symm hk), zero_mul]
  · intro hk
    exact absurd (Finset.mem_univ _) hk

/-- g ↦ grRmat g as a monoid homomorphism. -/
noncomputable def grRmatHom : G →* Matrix G G R where
  toFun := grRmat
  map_one' := grRmat_one
  map_mul' := grRmat_mul

/-- Theorem 2.4: sigma as an algebra homomorphism R[G] → M_G(R). -/
noncomputable def grSigmaAlg : MonoidAlgebra R G →ₐ[R] Matrix G G R :=
  (MonoidAlgebra.lift R (Matrix G G R) G) grRmatHom

/-- Theorem 2.4: the matrix sigma v. -/
noncomputable def grSigma (v : MonoidAlgebra R G) : Matrix G G R := grSigmaAlg v

theorem grSigmaAlg_single (g : G) (r : R) :
    grSigmaAlg (MonoidAlgebra.single g r) = r • grRmat g := by
  simp [grSigmaAlg, MonoidAlgebra.lift_apply, grRmatHom, grRmat]

theorem grSigma_single (g : G) (r : R) :
    (grSigma (MonoidAlgebra.single g r) : Matrix G G R) = r • grRmat g :=
  grSigmaAlg_single g r

theorem grSigma_apply (v : MonoidAlgebra R G) (a b : G) :
    grSigma v a b = v.coeff (a⁻¹ * b) := by
  have hfun : grSigma v = ∑ x ∈ v.coeff.support, v.coeff x • grRmat x := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single (f := v)]
    change grSigmaAlg (∑ x ∈ v.coeff.support, MonoidAlgebra.single x (v.coeff x))
      = ∑ x ∈ v.coeff.support, v.coeff x • grRmat x
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => grSigmaAlg_single x (v.coeff x)
  have h1 : (∑ x ∈ v.coeff.support, v.coeff x • grRmat x : Matrix G G R) a b
      = ∑ x ∈ v.coeff.support, v.coeff x * (if a * x = b then (1 : R) else 0) := by
    simp [Matrix.smul_apply, smul_eq_mul, grRmat]
  calc grSigma v a b
      = (∑ x ∈ v.coeff.support, v.coeff x • grRmat x : Matrix G G R) a b := by rw [hfun]
    _ = ∑ x ∈ v.coeff.support, v.coeff x * (if a * x = b then (1 : R) else 0) := h1
    _ = v.coeff (a⁻¹ * b) := by
        rw [Finset.sum_eq_single (a⁻¹ * b)]
        · rw [if_pos (by simp), mul_one]
        · intro x _ hx
          rw [if_neg (fun h => hx (by rw [← h, inv_mul_cancel_left])), mul_zero]
        · intro hx
          rw [if_pos (by simp), mul_one, Finsupp.notMem_support_iff.1 hx]

theorem grSigma_mul (v w : MonoidAlgebra R G) :
    grSigma (v * w) = grSigma v * grSigma w := by
  simp only [grSigma]
  exact map_mul grSigmaAlg v w

theorem grSigma_one : grSigma (1 : MonoidAlgebra R G) = (1 : Matrix G G R) := by
  simp only [grSigma]
  exact map_one grSigmaAlg

theorem grSigma_add (v w : MonoidAlgebra R G) :
    grSigma (v + w) = grSigma v + grSigma w := by
  simp only [grSigma]
  exact map_add grSigmaAlg v w

/-- Theorem 2.4: sigma is injective. -/
theorem grSigma_injective : Function.Injective (grSigma (R := R) (G := G)) := by
  intro v w h
  ext g
  have h1 : grSigma v g⁻¹ 1 = grSigma w g⁻¹ 1 := by rw [h]
  simpa [grSigma_apply] using h1

/-- The coefficient map R[G] → (G → R) as a linear map. -/
noncomputable def grCoeffLin : MonoidAlgebra R G →ₗ[R] (G → R) where
  toFun := fun w g => w.coeff g
  map_add' := by intro x y; funext g; simp
  map_smul' := by intro a x; funext g; simp

theorem grCoeffLin_apply (w : MonoidAlgebra R G) (g : G) : grCoeffLin w g = w.coeff g := rfl

theorem grCoeffLin_injective : Function.Injective (grCoeffLin (R := R) (G := G)) := by
  intro x y h
  ext g
  have h1 := congrFun h g
  simpa [grCoeffLin] using h1

theorem grCoeffLin_single_mul (g : G) (v : MonoidAlgebra R G) :
    grCoeffLin (MonoidAlgebra.single g (1 : R) * v) = fun b => grSigma v g b := by
  funext b
  rw [grCoeffLin_apply, grSigma_apply, MonoidAlgebra.coeff_single_mul_apply, one_mul]

/-! ## The canonical involution and Lemma 2.5 -/

/-- v^T = sum alpha_i g_i^-1. -/
noncomputable def grTrans (v : MonoidAlgebra R G) : MonoidAlgebra R G :=
  MonoidAlgebra.ofCoeff (Finsupp.equivMapDomain (Equiv.inv G) v.coeff)

theorem grTrans_apply (v : MonoidAlgebra R G) (g : G) :
    (grTrans v).coeff g = v.coeff g⁻¹ := by
  simp [grTrans, Finsupp.equivMapDomain_apply]

/-- Lemma 2.5: sigma(v)^T = sigma(v^T). -/
theorem lemma_2_5 (v : MonoidAlgebra R G) :
    (grSigma v)ᵀ = grSigma (grTrans v) := by
  ext a b
  rw [Matrix.transpose_apply, grSigma_apply, grSigma_apply, grTrans_apply]
  congr 1
  group

/-! ## Codes and duality -/

/-- The code C(v), the row space of sigma v. -/
noncomputable def grCode (v : MonoidAlgebra R G) : Submodule R (G → R) :=
  Submodule.span R (Set.range fun g : G => grSigma v g)

/-- The dual code with respect to the standard inner product. -/
noncomputable def grDual {i : Type*} [Fintype i] (C : Submodule R (i → R)) :
    Submodule R (i → R) where
  carrier := {y | ∀ x ∈ C, x ⬝ᵥ y = 0}
  zero_mem' := by intro x _; simp
  add_mem' := by
    intro y z hy hz x hx
    rw [dotProduct_add, hy x hx, hz x hx, add_zero]
  smul_mem' := by
    intro a y hy x hx
    rw [dotProduct_smul, hy x hx, smul_zero]

/-- C = C^perp. -/
def grSelfDual {i : Type*} [Fintype i] (C : Submodule R (i → R)) : Prop := C = grDual C

theorem gr_mem_dual {i : Type*} [Fintype i] {C : Submodule R (i → R)} {y : i → R} :
    y ∈ grDual C ↔ ∀ x ∈ C, x ⬝ᵥ y = 0 := Iff.rfl

/-- Coordinate map attached to a permutation of the index set. -/
noncomputable def grMapOf {i : Type*} [Fintype i] (pi : i → i) : (i → R) →ₗ[R] (i → R) where
  toFun x := fun j => x (pi j)
  map_add' := by intro x y; rfl
  map_smul' := by intro a x; rfl

theorem grMapOf_apply {i : Type*} [Fintype i] (pi : i → i) (x : i → R) (j : i) :
    grMapOf pi x j = x (pi j) := rfl

/-- Two codes are equivalent when a coordinate permutation maps one onto the other. -/
def grEquivCodes {i : Type*} [Fintype i] (C D : Submodule R (i → R)) : Prop :=
  ∃ pi : i → i, Function.Bijective pi ∧ Submodule.map (grMapOf pi) C = D

/-! ## Lemma 2.6 and Theorem 2.7 -/

/-- The rows of sigma v are pairwise orthogonal when v^T = v and v * v = 0. -/
theorem gr_rows_orthogonal (v : MonoidAlgebra R G) (htr : grTrans v = v)
    (hsq : v * v = 0) (a b : G) : (grSigma v a) ⬝ᵥ (grSigma v b) = 0 := by
  have hsym : (grSigma v)ᵀ = grSigma v := by rw [lemma_2_5, htr]
  have hsym' : ∀ p q : G, grSigma v p q = grSigma v q p := fun p q => by
    have h := congrFun (congrFun hsym p) q
    simpa [Matrix.transpose_apply] using h.symm
  have hstep : (grSigma v a) ⬝ᵥ (grSigma v b) = (grSigma v * grSigma v) a b := by
    rw [Matrix.mul_apply, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hsym' b x]
  calc (grSigma v a) ⬝ᵥ (grSigma v b)
      = (grSigma v * grSigma v) a b := hstep
    _ = grSigma (v * v) a b := by rw [grSigma_mul]
    _ = 0 := by
      rw [hsq, show grSigma (0 : MonoidAlgebra R G) = 0 from map_zero grSigmaAlg]
      rfl

/-- Lemma 2.6: v^T = v and v^2 = 0 give a self-orthogonal code. -/
theorem lemma_2_6 (v : MonoidAlgebra R G) (htr : grTrans v = v) (hsq : v * v = 0) :
    grCode v ≤ grDual (grCode v) := by
  rw [grCode, Submodule.span_le]
  rintro _ ⟨b, rfl⟩
  exact (gr_mem_dual (C := grCode v)).2 fun x hx => by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      exact gr_rows_orthogonal v htr hsq a b
    | zero => simp
    | add x y _ _ hx' hy' => rw [add_dotProduct, hx', hy', add_zero]
    | smul c x _ hx' => rw [smul_dotProduct, hx', smul_zero]

theorem grCode_eq_range (v : MonoidAlgebra R G) (hsym : (grSigma v)ᵀ = grSigma v) :
    grCode v = (grSigma v).mulVecLin.range := by
  have hcol : (fun g : G => grSigma v g) = (grSigma v).col := by
    funext g j
    show grSigma v g j = grSigma v j g
    have h := congrFun (congrFun hsym j) g
    simpa [Matrix.transpose_apply] using h
  rw [Matrix.range_mulVecLin (grSigma v), ← hcol]
  rfl

theorem grDual_code_eq_ker (v : MonoidAlgebra R G) :
    grDual (grCode v) = (grSigma v).mulVecLin.ker := by
  ext y
  rw [gr_mem_dual, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h
    funext a
    have ha := h _ (Submodule.subset_span ⟨a, rfl⟩)
    simpa [Matrix.mulVec] using ha
  · intro h x hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, rfl⟩ := hz
      have hb := congrFun h b
      simpa [Matrix.mulVec] using hb
    | zero => simp
    | add x y _ _ hx' hy' => rw [add_dotProduct, hx', hy', add_zero]
    | smul c x _ hx' => rw [smul_dotProduct, hx', smul_zero]

/-- Cardinality of the kernel times the cardinality of the range. -/
theorem gr_card_ker_mul_range {M M₂ : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup M₂] [Module R M₂] (f : M →ₗ[R] M₂) :
    Nat.card ↥f.ker * Nat.card ↥f.range = Nat.card M := by
  have h := Submodule.card_eq_card_quotient_mul_card (R := R) (M := M) f.ker
  have hq : Nat.card (M ⧸ f.ker) = Nat.card ↥f.range :=
    Nat.card_congr (LinearMap.quotKerEquivRange f).toEquiv
  rw [h, hq]

/-- Theorem 2.7: v^T = v, v^2 = 0 and |C(v)| = |R|^(n/2) give a self-dual code. -/
theorem theorem_2_7 (v : MonoidAlgebra R G) (hR : Fintype R) (htr : grTrans v = v)
    (hsq : v * v = 0)
    (hcard : (Nat.card ↥(grCode v) : ℝ) = (Nat.card R : ℝ) ^ ((Nat.card G : ℝ) / 2)) :
    grSelfDual (grCode v) := by
  classical
  haveI : Fintype R := hR
  haveI hne : Nonempty ↥(grCode v) := ⟨0, (grCode v).zero_mem⟩
  have hsym : (grSigma v)ᵀ = grSigma v := by rw [lemma_2_5, htr]
  have hle : grCode v ≤ grDual (grCode v) := lemma_2_6 v htr hsq
  have hrange := grCode_eq_range v hsym
  have hker := grDual_code_eq_ker v
  have hprod : Nat.card ↥(grDual (grCode v)) * Nat.card ↥(grCode v)
      = Nat.card R ^ Nat.card G := by
    have h := gr_card_ker_mul_range (R := R) (grSigma v).mulVecLin
    rw [← hker, ← hrange] at h
    rw [h, Nat.card_fun]
  have hr0 : (0 : ℝ) < (Nat.card R : ℝ) := by
    have hpos : 0 < Nat.card R := Nat.card_pos
    exact_mod_cast hpos
  have hc2 : (Nat.card ↥(grCode v) : ℝ) * (Nat.card ↥(grCode v) : ℝ)
      = (Nat.card R : ℝ) ^ (Nat.card G : ℝ) := by
    rw [hcard, ← Real.rpow_add hr0]
    congr 1
    ring
  have hnat : Nat.card ↥(grCode v) * Nat.card ↥(grCode v) = Nat.card R ^ Nat.card G := by
    have hpow : ((Nat.card R ^ Nat.card G : ℕ) : ℝ)
        = (Nat.card R : ℝ) ^ (Nat.card G : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast]
    have hcast : ((Nat.card ↥(grCode v) * Nat.card ↥(grCode v) : ℕ) : ℝ)
        = ((Nat.card R ^ Nat.card G : ℕ) : ℝ) := by
      rw [Nat.cast_mul, hpow]
      exact hc2
    exact_mod_cast hcast
  have hcd : Nat.card ↥(grDual (grCode v)) = Nat.card ↥(grCode v) := by
    have h1 : Nat.card ↥(grDual (grCode v)) * Nat.card ↥(grCode v)
        = Nat.card ↥(grCode v) * Nat.card ↥(grCode v) := by rw [hprod, hnat]
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
  have hfin : Nat.card ↥(grDual (grCode v)) ≤ Nat.card ↥(grCode v) := by rw [hcd]
  refine SetLike.coe_injective (Set.eq_of_subset_of_card_le hle ?_)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact hfin

/-! ## Lemma 2.8 -/

/-- Lemma 2.8: C(v) and C(v * h) are equivalent codes. -/
theorem lemma_2_8 (v : MonoidAlgebra R G) (h : G) :
    grEquivCodes (grCode (v * MonoidAlgebra.single h 1)) (grCode v) := by
  refine ⟨fun j => j * h, ?_, ?_⟩
  · constructor
    · intro a b hab
      have h1 := congrArg (· * h⁻¹) hab
      simpa [mul_assoc] using h1
    · intro b
      exact ⟨b * h⁻¹, by simp [mul_assoc]⟩
  · have hrow : ∀ a : G, grSigma (v * MonoidAlgebra.single h 1) a
        = grMapOf (fun j : G => j * h⁻¹) (grSigma v a) := by
      intro a
      funext j
      rw [grSigma_apply, grMapOf_apply, grSigma_apply, MonoidAlgebra.coeff_mul_single_apply,
        mul_one, mul_assoc]
    have hkey : ∀ a : G, grMapOf (fun j : G => j * h) (grSigma (v * MonoidAlgebra.single h 1) a)
        = grSigma v a := by
      intro a
      funext j
      rw [grMapOf_apply, hrow a, grMapOf_apply]
      congr 1
      rw [mul_assoc, mul_inv_cancel, mul_one]
    have hset : grMapOf (fun j : G => j * h) ''
          Set.range (fun a : G => grSigma (v * MonoidAlgebra.single h 1) a)
        = Set.range (fun a : G => grSigma v a) := by
      ext z
      constructor
      · rintro ⟨y, ⟨a, rfl⟩, rfl⟩
        exact ⟨a, (hkey a).symm⟩
      · rintro ⟨a, rfl⟩
        exact ⟨grSigma (v * MonoidAlgebra.single h 1) a, ⟨a, rfl⟩, hkey a⟩
    rw [grCode, grCode, Submodule.map_span, hset]

/-! ## Concrete groups used in Sections 4 and 6 -/

/-- The group element h^(2a) of the cyclic group of order 2k. -/
noncomputable def grCycEv (k : ℕ) (a : ZMod k) : Multiplicative (ZMod (2 * k)) :=
  Multiplicative.ofAdd ((2 : ZMod (2 * k)) * (a.val : ZMod (2 * k)))

/-- The group element h^(2a+1) of the cyclic group of order 2k. -/
noncomputable def grCycOd (k : ℕ) (a : ZMod k) : Multiplicative (ZMod (2 * k)) :=
  Multiplicative.ofAdd ((2 : ZMod (2 * k)) * (a.val : ZMod (2 * k)) + 1)

/-- The block matrix [[I, A], [A, I]]. -/
noncomputable def grBlock (k : ℕ) (A : Matrix (ZMod k) (ZMod k) R) :
    Matrix (ZMod k ⊕ ZMod k) (ZMod k ⊕ ZMod k) R
  | Sum.inl a, Sum.inl b => if a = b then 1 else 0
  | Sum.inl a, Sum.inr b => A a b
  | Sum.inr a, Sum.inl b => A a b
  | Sum.inr a, Sum.inr b => if a = b then 1 else 0

/-- The enumeration (1, b^a) |-> r a, (a, a b^a) |-> sr a of the dihedral group. -/
noncomputable def grDihedralIndex (k : ℕ) : ZMod k ⊕ ZMod k → DihedralGroup k
  | Sum.inl a => DihedralGroup.r a
  | Sum.inr a => DihedralGroup.sr a

/-! ## The claims of the paper -/

/-- Theorem 2.1: the set of elements of R[G] whose coefficient vector lies in C(v) is a
left ideal of R[G]. -/
def claim_1 : Prop := ∀ (R : Type) [CommRing R] (G : Type) [Group G] [Fintype G]
    [DecidableEq G] (v a w : MonoidAlgebra R G),
  grCoeffLin w ∈ grCode v → grCoeffLin (a * w) ∈ grCode v

/-- Corollary 2.2: the automorphism group of C(v) has a subgroup isomorphic to G. -/
def claim_2 : Prop := ∀ (R : Type) [CommRing R] (G : Type) [Group G] [Fintype G]
    [DecidableEq G] (v : MonoidAlgebra R G),
  (∀ h : G, Submodule.map (grMapOf (fun j : G => h⁻¹ * j)) (grCode v) = grCode v) ∧
  Function.Injective (fun h : G => fun j : G => h⁻¹ * j)

/-- Theorem 2.4: sigma is an injective ring homomorphism. -/
def claim_3 : Prop := ∀ (R : Type) [CommRing R] (G : Type) [Group G] [Fintype G]
    [DecidableEq G],
  ∃ f : MonoidAlgebra R G →+* Matrix G G R,
    Function.Injective f ∧ ∀ v : MonoidAlgebra R G, f v = grSigma v

/-- Lemma 2.5: sigma(v)^T = sigma(v^T). -/
def claim_4 : Prop := ∀ (R : Type) [CommRing R] (G : Type) [Group G] [Fintype G]
    [DecidableEq G] (v : MonoidAlgebra R G),
  (grSigma v)ᵀ = grSigma (grTrans v)

/-- Lemma 2.6: v = v^T and v^2 = 0 imply that C(v) is self-orthogonal. -/
def claim_5 : Prop := ∀ (R : Type) [CommRing R] (G : Type) [Group G] [Fintype G]
    [DecidableEq G] (v : MonoidAlgebra R G),
  grTrans v = v → v * v = 0 → grCode v ≤ grDual (grCode v)

/-- Theorem 2.7: v = v^T, v^2 = 0 and |C(v)| = |R|^(n/2) imply that C(v) is
self-dual. -/
def claim_6 : Prop := ∀ (R : Type) [CommRing R] [Fintype R] (G : Type) [Group G] [Fintype G]
    [DecidableEq G] (v : MonoidAlgebra R G),
  grTrans v = v → v * v = 0 →
  (Nat.card ↥(grCode v) : ℝ) = (Nat.card R : ℝ) ^ ((Nat.card G : ℝ) / 2) →
  grSelfDual (grCode v)

/-- Lemma 2.8: C(v) and C(v * h) are equivalent codes. -/
def claim_7 : Prop := ∀ (R : Type) [CommRing R] (G : Type) [Group G] [Fintype G]
    [DecidableEq G] (v : MonoidAlgebra R G) (h : G),
  grEquivCodes (grCode (v * MonoidAlgebra.single h 1)) (grCode v)

/-- Theorem 4.2: if exactly one coefficient of v on the cyclic subgroup is 1 and all
others are 0, and C(v) has free rank k, then C(v) is self-dual (no hypothesis
v^2 = 0). -/
def claim_8 : Prop := ∀ (R : Type) [CommRing R] (k : ℕ) [NeZero k]
    [Fintype (DihedralGroup k)] [DecidableEq (DihedralGroup k)]
    (v : MonoidAlgebra R (DihedralGroup k)),
  (∃ a : ZMod k, v.coeff (DihedralGroup.r a) = 1 ∧
      ∀ b : ZMod k, b ≠ a → v.coeff (DihedralGroup.r b) = 0) →
  Nat.card ↥(grCode v) = Nat.card R ^ k → grSelfDual (grCode v)

/-- The remark after Theorem 4.2: with v = 1 + ab in F_2 D_{2k} and k > 2 one has
v^2 =/= 0 and C(v) is a self-dual code. -/
def claim_9 : Prop := ∀ (k : ℕ) [NeZero k], 2 < k →
  ∀ (v : MonoidAlgebra (ZMod 2) (DihedralGroup k)),
  v = 1 + MonoidAlgebra.single (DihedralGroup.sr 0) (1 : ZMod 2) *
        MonoidAlgebra.single (DihedralGroup.r 1) 1 →
  v * v ≠ 0 ∧ grSelfDual (grCode v)

/-- Theorem 4.3: a binary self-dual code generated by (I | A) with A reverse circulant
is C(v) for some v in F_2 D_{2k}. -/
def claim_10 : Prop := ∀ (k : ℕ) [NeZero k] [Fintype (DihedralGroup k)]
    [DecidableEq (DihedralGroup k)] (A : Matrix (ZMod k) (ZMod k) (ZMod 2)),
  (∃ c : ZMod k → ZMod 2, ∀ a b : ZMod k, A a b = c (a + b)) →
  ∀ (C : Submodule (ZMod 2) ((ZMod k ⊕ ZMod k) → ZMod 2)),
  C = Submodule.span (ZMod 2) (Set.range fun a : ZMod k ⊕ ZMod k => grBlock k A a) →
  grSelfDual C →
  ∃ v : MonoidAlgebra (ZMod 2) (DihedralGroup k),
    ∀ y : (ZMod k ⊕ ZMod k) → ZMod 2,
      y ∈ C ↔ ∃ x ∈ grCode v, ∀ p : ZMod k ⊕ ZMod k, y p = x (grDihedralIndex k p)

/-- Theorem 6.1: for v in R C_{2k} with exactly one nonzero even coefficient and
v_{2k-i} = v_i for odd i, |C(v)| = |R|^k implies that C(v) is self-dual. -/
def claim_11 : Prop := ∀ (R : Type) [CommRing R] (k : ℕ) [NeZero k] [NeZero (2 * k)]
    (v : MonoidAlgebra R (Multiplicative (ZMod (2 * k)))),
  (∃ a : ZMod k, v.coeff (grCycEv k a) = 1 ∧
      ∀ b : ZMod k, b ≠ a → v.coeff (grCycEv k b) = 0) →
  (∀ a : ZMod k, v.coeff (grCycOd k a) = v.coeff ((grCycOd k a)⁻¹)) →
  Nat.card ↥(grCode v) = Nat.card R ^ k → grSelfDual (grCode v)

/-! ## Proofs -/

theorem prove_claim_3 : claim_3 := by
  intro R _ G _ _ _
  exact ⟨grSigmaAlg.toRingHom, grSigma_injective, fun v => rfl⟩

theorem prove_claim_4 : claim_4 := by
  intro R _ G _ _ _ v
  exact lemma_2_5 v

theorem prove_claim_5 : claim_5 := by
  intro R _ G _ _ _ v htr hsq
  exact lemma_2_6 v htr hsq

theorem prove_claim_6 : claim_6 := by
  intro R _ _ G _ _ _ v htr hsq hcard
  exact theorem_2_7 v inferInstance htr hsq hcard

theorem prove_claim_7 : claim_7 := by
  intro R _ G _ _ _ v h
  exact lemma_2_8 v h

/-- The coefficient vector of y * v always lies in C(v). -/
theorem grCoeffLin_mul_mem (v y : MonoidAlgebra R G) :
    grCoeffLin (y * v) ∈ grCode v := by
  have hmul : y * v = ∑ x ∈ y.coeff.support,
      MonoidAlgebra.single x (y.coeff x) * v := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single (f := y)]
    rw [Finsupp.sum_mul]
    rfl
  rw [hmul, map_sum]
  refine Submodule.sum_mem _ fun x _ => ?_
  have hx : grCoeffLin (MonoidAlgebra.single x (y.coeff x) * v) = y.coeff x • grSigma v x := by
    have h1 : MonoidAlgebra.single x (y.coeff x)
        = y.coeff x • MonoidAlgebra.single x (1 : R) := by
      rw [MonoidAlgebra.smul_single', mul_one]
    rw [h1, smul_mul_assoc, map_smul, grCoeffLin_single_mul]
  rw [hx]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

/-- Every element of the span of the rows single g 1 * v is itself a * v. -/
theorem gr_mem_span_single_mul {v : MonoidAlgebra R G} {y : MonoidAlgebra R G}
    (hy : y ∈ Submodule.span R (Set.range fun g : G => MonoidAlgebra.single g (1 : R) * v)) :
    ∃ a : MonoidAlgebra R G, y = a * v := by
  induction hy using Submodule.span_induction with
  | mem z hz => obtain ⟨g, rfl⟩ := hz; exact ⟨MonoidAlgebra.single g 1, rfl⟩
  | zero => exact ⟨0, by rw [zero_mul]⟩
  | add x y _ _ ihx ihy =>
      obtain ⟨a, rfl⟩ := ihx
      obtain ⟨b, rfl⟩ := ihy
      exact ⟨a + b, by rw [add_mul]⟩
  | smul c x _ ih =>
      obtain ⟨a, rfl⟩ := ih
      exact ⟨c • a, by rw [smul_mul_assoc]⟩

theorem grCode_eq_map (v : MonoidAlgebra R G) :
    grCode v = Submodule.map grCoeffLin
      (Submodule.span R (Set.range fun g : G => MonoidAlgebra.single g (1 : R) * v)) := by
  rw [grCode, Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨MonoidAlgebra.single g (1 : R) * v, ⟨g, rfl⟩, grCoeffLin_single_mul g v⟩
  · rintro ⟨y, ⟨g, rfl⟩, hz⟩
    exact ⟨g, by simpa [grCoeffLin_single_mul] using hz⟩

theorem prove_claim_1 : claim_1 := by
  intro R _ G _ _ _ v a w hw
  have hmem : ∀ x : MonoidAlgebra R G,
      grCoeffLin x ∈ grCode v ↔ ∃ y : MonoidAlgebra R G, x = y * v := by
    intro x
    constructor
    · intro hx
      rw [grCode_eq_map] at hx
      obtain ⟨y, hy, hxy⟩ := hx
      have h1 : x = y := grCoeffLin_injective hxy.symm
      obtain ⟨a, ha⟩ := gr_mem_span_single_mul hy
      exact ⟨a, h1.trans ha⟩
    · rintro ⟨y, rfl⟩
      exact grCoeffLin_mul_mem v y
  obtain ⟨y, rfl⟩ := (hmem w).1 hw
  rw [hmem]
  exact ⟨a * y, by rw [mul_assoc]⟩

theorem prove_claim_2 : claim_2 := by
  intro R _ G _ _ _ v
  constructor
  · intro h
    have hrow : ∀ a : G, grMapOf (fun j : G => h⁻¹ * j) (grSigma v a)
        = grSigma v (h * a) := by
      intro a
      funext j
      rw [grMapOf_apply, grSigma_apply, grSigma_apply]
      congr 1
      simp [mul_assoc]
    have hset : grMapOf (fun j : G => h⁻¹ * j) '' Set.range (fun a : G => grSigma v a)
        = Set.range (fun a : G => grSigma v a) := by
      ext z
      constructor
      · rintro ⟨y, ⟨a, rfl⟩, rfl⟩
        exact ⟨h * a, (hrow a).symm⟩
      · rintro ⟨a, rfl⟩
        refine ⟨grSigma v (h⁻¹ * a), ⟨h⁻¹ * a, rfl⟩, ?_⟩
        funext j
        simp only [grMapOf_apply, grSigma_apply]
        congr 1
        group
    show Submodule.map (grMapOf (fun j : G => h⁻¹ * j))
        (Submodule.span R (Set.range fun a : G => grSigma v a))
      = Submodule.span R (Set.range fun a : G => grSigma v a)
    rw [Submodule.map_span, hset]
  · intro h k hk
    have h1 : h⁻¹ * 1 = k⁻¹ * 1 := by
      have h2 := congrFun hk 1
      simpa using h2
    have h2 : h⁻¹ = k⁻¹ := by simpa using h1
    calc h = (h⁻¹)⁻¹ := (inv_inv h).symm
      _ = (k⁻¹)⁻¹ := by rw [h2]
      _ = k := inv_inv k

/-- The printed claim of the remark after Theorem 4.2 is false: (1 + ab)^2 = 0 in
characteristic two, because ab is an involution. -/
theorem refute_claim_9 : ¬ claim_9 := by
  intro hclaim
  have h3 := hclaim 3 (by norm_num)
  set v : MonoidAlgebra (ZMod 2) (DihedralGroup 3) :=
    1 + MonoidAlgebra.single (DihedralGroup.sr (0 : ZMod 3)) (1 : ZMod 2) *
        MonoidAlgebra.single (DihedralGroup.r (1 : ZMod 3)) 1 with hv
  have hsq : v * v = 0 := by
    rw [hv]
    set s : MonoidAlgebra (ZMod 2) (DihedralGroup 3) :=
      MonoidAlgebra.single (DihedralGroup.sr (1 : ZMod 3)) (1 : ZMod 2) with hsv
    have h2 : (2 : MonoidAlgebra (ZMod 2) (DihedralGroup 3)) = 0 := by
      change ((2 : ℕ) : MonoidAlgebra (ZMod 2) (DihedralGroup 3)) = 0
      rw [← map_natCast (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) (DihedralGroup 3))) 2,
        show ((2 : ℕ) : ZMod 2) = 0 from by decide, map_zero]
    have hxx : ∀ x : MonoidAlgebra (ZMod 2) (DihedralGroup 3), x + x = 0 := by
      intro x
      rw [← two_mul, h2, zero_mul]
    have h1s : MonoidAlgebra.single (DihedralGroup.sr (0 : ZMod 3)) (1 : ZMod 2) *
        MonoidAlgebra.single (DihedralGroup.r (1 : ZMod 3)) 1 = s := by
      rw [MonoidAlgebra.single_mul_single, DihedralGroup.sr_mul_r]
      norm_num
      exact hsv.symm
    have hss : s * s = 1 := by
      rw [hsv, MonoidAlgebra.single_mul_single, DihedralGroup.sr_mul_sr]
      rw [sub_self, DihedralGroup.r_zero, mul_one]
      exact MonoidAlgebra.one_def.symm
    rw [h1s, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hss]
    rw [add_assoc 1 s (s + 1), ← add_assoc s s 1, hxx s, zero_add, hxx 1]
  have hne := (h3 v hv).1
  exact hne hsq

end Audit.A3568
