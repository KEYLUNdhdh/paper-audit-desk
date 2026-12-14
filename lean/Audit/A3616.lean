import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Equiv.Finite
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Dimension.Finrank

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3616

/-!
Formalisation of arXiv:1604.07863,
Constructions of Self-Dual and Formally Self-Dual Codes from Group Rings.

The paper works over a finite commutative Frobenius ring R, which for finite commutative
rings is equivalently characterized by self-injectivity (Module.Injective R R), as noted in
the introduction of the paper. The matrix sigma v is (sigma v) a b = v.coeff (a^-1 * b),
equation (2) of the paper for the canonical enumeration of the group by its own elements.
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
    rw [ite_eq_right (Ne.symm hk), zero_mul]
  · intro hk
    exact absurd (Finset.mem_univ _) hk

/-- g -> grRmat g as a monoid homomorphism. -/
noncomputable def grRmatHom : G →* Matrix G G R where
  toFun := grRmat
  map_one' := grRmat_one
  map_mul' := grRmat_mul

/-- Theorem 2.4: sigma as an algebra homomorphism R[G] -> M_G(R). -/
noncomputable def grSigmaAlg : MonoidAlgebra R G →ₐ[R] Matrix G G R :=
  (MonoidAlgebra.lift R (Matrix G G R) G) grRmatHom

/-- Theorem 2.4: the matrix sigma v. -/
noncomputable def grSigma (v : MonoidAlgebra R G) : Matrix G G R := grSigmaAlg v

theorem grSigmaAlg_single (g : G) (r : R) :
    grSigmaAlg (MonoidAlgebra.single g r) = r • grRmat g := by
  simp [grSigmaAlg, MonoidAlgebra.lift_apply, grRmatHom]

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
        · rw [ite_eq_left (by simp), mul_one]
        · intro x _ hx
          rw [ite_eq_right (fun h => hx (by rw [← h, inv_mul_cancel_left])), mul_zero]
        · intro hx
          rw [ite_eq_left (by simp), mul_one, Finsupp.notMem_support_iff.1 hx]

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

/-- The coefficient map R[G] -> (G -> R) as a linear map. -/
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

/-! ## Codes, duality, automorphism group, and Type II codes -/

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

/-- Coordinate map attached to a map on the index set. -/
noncomputable def grMapOf {i : Type*} [Fintype i] (pi : i → i) : (i → R) →ₗ[R] (i → R) where
  toFun x := fun j => x (pi j)
  map_add' := by intro x y; rfl
  map_smul' := by intro a x; rfl

theorem grMapOf_apply {i : Type*} [Fintype i] (pi : i → i) (x : i → R) (j : i) :
    grMapOf pi x j = x (pi j) := rfl

theorem grMapOf_comp {i : Type*} [Fintype i] (p q : i → i) (x : i → R) :
    grMapOf (R := R) p (grMapOf (R := R) q x) = grMapOf (R := R) (q ∘ p) x := rfl

/-- Two codes are equivalent when a coordinate permutation maps one onto the other. -/
def grEquivCodes {i : Type*} [Fintype i] (C D : Submodule R (i → R)) : Prop :=
  ∃ pi : i → i, Function.Bijective pi ∧ Submodule.map (grMapOf pi) C = D

/-- The automorphism group of a linear code C: coordinate permutations fixing C. -/
def grCodeAut {i : Type*} [Fintype i] (C : Submodule R (i → R)) : Subgroup (Equiv.Perm i) where
  carrier := {pi | Submodule.map (grMapOf (R := R) pi) C = C}
  one_mem' := by
    change Submodule.map (grMapOf (R := R) (1 : Equiv.Perm i)) C = C
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨x, hx, rfl⟩
  mul_mem' := by
    intro p q hp hq
    change Submodule.map (grMapOf (R := R) (p * q)) C = C
    have hcomp : grMapOf (R := R) (p * q) = (grMapOf (R := R) q).comp (grMapOf (R := R) p) := by
      ext x j; rfl
    rw [hcomp, Submodule.map_comp, hp, hq]
  inv_mem' := by
    intro p hp
    change Submodule.map (grMapOf (R := R) (p⁻¹ : Equiv.Perm i)) C = C
    have h1 : (grMapOf (R := R) (p⁻¹ : Equiv.Perm i)).comp (grMapOf (R := R) p) = LinearMap.id := by
      ext x j
      simp [grMapOf_apply]
    have h2 : Submodule.map (grMapOf (R := R) (p⁻¹ : Equiv.Perm i))
        (Submodule.map (grMapOf (R := R) p) C) = C := by
      rw [← Submodule.map_comp, h1, Submodule.map_id]
    rwa [hp] at h2

/-- Hamming weight of a vector over ZMod 2. -/
noncomputable def grHammingWeight {i : Type*} [Fintype i] (x : i → ZMod 2) : ℕ :=
  (Finset.univ.filter fun j => x j ≠ 0).card

/-- A binary Type II [n, k, d] code: self-dual, doubly-even, length n, dimension k,
minimum Hamming weight d. -/
def grIsTypeIICode {i : Type*} [Fintype i] (C : Submodule (ZMod 2) (i → ZMod 2))
    (n k d : ℕ) : Prop :=
  Fintype.card i = n ∧
  Module.finrank (ZMod 2) ↥C = k ∧
  grSelfDual C ∧
  (∀ x ∈ C, 4 ∣ grHammingWeight x) ∧
  (∀ x ∈ C, x ≠ 0 → d ≤ grHammingWeight x) ∧
  (∃ x ∈ C, x ≠ 0 ∧ grHammingWeight x = d)

/-! ## Concrete groups used in Sections 3, 4, and 6 -/

/-- Inversion automorphism of the cyclic group C_3. -/
def grInvAut3 : MulAut (Multiplicative (ZMod 3)) where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv x := inv_inv x
  right_inv x := inv_inv x
  map_mul' x y := by rw [mul_comm]; group

/-- Action of D_8 on C_3 defining SmallGroup(24, 8) = (C_6 x C_2) semidirect C_2
with presentation x^3 = y^4 = z^2 = 1, x*y = y*x^2, x*z = z*x, y*z = z*y^3. -/
def grAct24_8 : DihedralGroup 4 →* MulAut (Multiplicative (ZMod 3)) where
  toFun
    | DihedralGroup.r i => if i.val % 2 = 0 then 1 else grInvAut3
    | DihedralGroup.sr i => if i.val % 2 = 0 then 1 else grInvAut3
  map_one' := by
    change (if (0 : ZMod 4).val % 2 = 0 then (1 : MulAut _) else grInvAut3) = 1
    decide
  map_mul' a b := by
    ext x
    fin_cases a <;> fin_cases b <;> fin_cases x <;> decide

/-- The group (C_6 x C_2) semidirect C_2 of order 24 (SmallGroup(24, 8)). -/
abbrev grGroup24_8 :=
  SemidirectProduct (Multiplicative (ZMod 3)) (DihedralGroup 4) grAct24_8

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
def claim_1 : Prop := ∀ (R : Type) [CommRing R] [Fintype R] [Module.Injective R R]
    (G : Type) [Group G] [Fintype G] [DecidableEq G] (v : MonoidAlgebra R G),
  ∃ I : Submodule (MonoidAlgebra R G) (MonoidAlgebra R G),
    ∀ w : MonoidAlgebra R G, w ∈ I ↔ grCoeffLin w ∈ grCode v

/-- Corollary 2.2: the automorphism group of C(v) contains a subgroup isomorphic to G. -/
def claim_2 : Prop := ∀ (R : Type) [CommRing R] [Fintype R] [Module.Injective R R]
    (G : Type) [Group G] [Fintype G] [DecidableEq G] (v : MonoidAlgebra R G),
  ∃ H : Subgroup (Equiv.Perm G), H ≤ grCodeAut (grCode v) ∧ Nonempty (H ≃* G)

/-- Corollary 2.3: the putative [72, 36, 16] Type II code cannot be of the form C(v) for any
v in F_2 G for any group G. -/
def claim_3 : Prop := ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (v : MonoidAlgebra (ZMod 2) G),
  ¬ grIsTypeIICode (grCode v) 72 36 16

/-- Theorem 2.4: sigma is an injective ring homomorphism. -/
def claim_4 : Prop := ∀ (R : Type) [CommRing R] [Fintype R] [Module.Injective R R]
    (G : Type) [Group G] [Fintype G] [DecidableEq G],
  ∃ f : MonoidAlgebra R G →+* Matrix G G R,
    Function.Injective f ∧ ∀ v : MonoidAlgebra R G, f v = grSigma v

/-- Lemma 2.5: sigma(v)^T = sigma(v^T). -/
def claim_5 : Prop := ∀ (R : Type) [CommRing R] [Fintype R] [Module.Injective R R]
    (G : Type) [Group G] [Fintype G] [DecidableEq G] (v : MonoidAlgebra R G),
  (grSigma v)ᵀ = grSigma (grTrans v)

/-- Lemma 2.6: v = v^T and v^2 = 0 imply that C(v) is self-orthogonal. -/
def claim_6 : Prop := ∀ (R : Type) [CommRing R] [Fintype R] [Module.Injective R R]
    (G : Type) [Group G] [Fintype G] [DecidableEq G] (v : MonoidAlgebra R G),
  grTrans v = v → v * v = 0 → grCode v ≤ grDual (grCode v)

/-- Theorem 2.7: v = v^T, v^2 = 0 and |C(v)| = |R|^(n/2) imply that C(v) is self-dual. -/
def claim_7 : Prop := ∀ (R : Type) [CommRing R] [Fintype R] [Module.Injective R R]
    (G : Type) [Group G] [Fintype G] [DecidableEq G] (v : MonoidAlgebra R G),
  grTrans v = v → v * v = 0 →
  (Nat.card ↥(grCode v) : ℝ) = (Nat.card R : ℝ) ^ ((Nat.card G : ℝ) / 2) →
  grSelfDual (grCode v)

/-- Lemma 2.8 (as printed): the summation sign is missing in w = alpha_i g_i h, so w is a
single monomial; C(v) and C(w) are asserted to be equivalent codes. -/
def claim_8 : Prop := ∀ (R : Type) [CommRing R] [Fintype R] [Module.Injective R R]
    (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (v : MonoidAlgebra R G) (g h : G),
  grEquivCodes (grCode v) (grCode (MonoidAlgebra.single (g * h) (v.coeff g)))

/-- Lemma 2.8 (intended): with w = sum alpha_i g_i h = v * h, C(v) and C(w) are equivalent
codes. -/
def claim_9 : Prop := ∀ (R : Type) [CommRing R] [Fintype R] [Module.Injective R R]
    (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (v : MonoidAlgebra R G) (h : G),
  grEquivCodes (grCode v) (grCode (v * MonoidAlgebra.single h 1))

/-- Theorem 3.1: the [24, 12, 8] Type II code can be constructed in F_2 G precisely for the
groups S_4, D_24, C_3 x D_8, C_2 x A_4, and (C_6 x C_2) semidirect C_2 of order 24. -/
def claim_10 : Prop := ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
  Fintype.card G = 24 →
  ((∃ v : MonoidAlgebra (ZMod 2) G, grIsTypeIICode (grCode v) 24 12 8) ↔
    Nonempty (G ≃* Equiv.Perm (Fin 4)) ∨
    Nonempty (G ≃* DihedralGroup 12) ∨
    Nonempty (G ≃* (Multiplicative (ZMod 3) × DihedralGroup 4)) ∨
    Nonempty (G ≃* (Multiplicative (ZMod 2) × alternatingGroup (Fin 4))) ∨
    Nonempty (G ≃* grGroup24_8))

/-- Lemma 4.1: over a finite commutative Frobenius ring of characteristic 2, if C is generated
by [[I_k, B], [B, I_k]] with B symmetric and C has free rank k, then C is self-dual. -/
def claim_11 : Prop := ∀ (R : Type) [CommRing R] [Fintype R] [Module.Injective R R]
    [CharP R 2] (k : ℕ) (B : Matrix (Fin k) (Fin k) R),
  Bᵀ = B →
  let M : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R := Matrix.fromBlocks 1 B B 1
  let C : Submodule R (Fin k ⊕ Fin k → R) := Submodule.span R (Set.range fun i => M i)
  Nonempty (↥C ≃ₗ[R] (Fin k → R)) →
  grSelfDual C

/-- Theorem 4.2: over a finite commutative Frobenius ring of characteristic 2, for v in R D_2k
with exactly one coefficient 1 on the cyclic subgroup and all others 0, if C_v has free rank k
then C_v is self-dual. -/
def claim_12 : Prop := ∀ (R : Type) [CommRing R] [Fintype R] [Module.Injective R R]
    [CharP R 2] (k : ℕ) [NeZero k] (v : MonoidAlgebra R (DihedralGroup k)),
  (∃ a : ZMod k, v.coeff (DihedralGroup.r a) = 1 ∧
      ∀ b : ZMod k, b ≠ a → v.coeff (DihedralGroup.r b) = 0) →
  Nonempty (↥(grCode v) ≃ₗ[R] (Fin k → R)) →
  grSelfDual (grCode v)

/-- Remark after Theorem 4.2: with v = 1 + ab in F_2 D_2k and k > 2, one has v^2 != 0 and
C(v) is self-dual. -/
def claim_13 : Prop := ∀ (k : ℕ) [NeZero k], 2 < k →
  ∀ (v : MonoidAlgebra (ZMod 2) (DihedralGroup k)),
  v = 1 + MonoidAlgebra.single (DihedralGroup.sr 0) (1 : ZMod 2) *
        MonoidAlgebra.single (DihedralGroup.r 1) 1 →
  v * v ≠ 0 ∧ grSelfDual (grCode v)

/-- Theorem 4.3: a binary self-dual code generated by (I_k | A) with A reverse circulant is
C(v) for some v in F_2 D_2k. -/
def claim_14 : Prop := ∀ (k : ℕ) [NeZero k] (A : Matrix (ZMod k) (ZMod k) (ZMod 2)),
  (∃ c : ZMod k → ZMod 2, ∀ a b : ZMod k, A a b = c (a + b)) →
  ∀ (C : Submodule (ZMod 2) ((ZMod k ⊕ ZMod k) → ZMod 2)),
  C = Submodule.span (ZMod 2) (Set.range fun a : ZMod k => grBlock k A (Sum.inl a)) →
  grSelfDual C →
  ∃ v : MonoidAlgebra (ZMod 2) (DihedralGroup k),
    ∀ y : (ZMod k ⊕ ZMod k) → ZMod 2,
      y ∈ C ↔ ∃ x ∈ grCode v, ∀ p : ZMod k ⊕ ZMod k, y p = x (grDihedralIndex k p)

/-- Corollary 4.4: the putative [72, 36, 16] Type II code cannot be produced by (I_36 | A)
where A is a reverse circulant matrix. -/
def claim_15 : Prop := ∀ (A : Matrix (ZMod 36) (ZMod 36) (ZMod 2)),
  (∃ c : ZMod 36 → ZMod 2, ∀ a b : ZMod 36, A a b = c (a + b)) →
  ¬ grIsTypeIICode
      (Submodule.span (ZMod 2) (Set.range fun a : ZMod 36 => grBlock 36 A (Sum.inl a)))
      72 36 16

/-- Theorem 6.1: over a finite commutative Frobenius ring of characteristic 2, for v in R C_2k
with exactly one even coefficient 1 and the rest 0, if v_(2k-i) = v_i for odd i and
|C(v)| = |R|^k then C(v) is self-dual. -/
def claim_16 : Prop := ∀ (R : Type) [CommRing R] [Fintype R] [Module.Injective R R]
    [CharP R 2] (k : ℕ) [NeZero k] [NeZero (2 * k)]
    (v : MonoidAlgebra R (Multiplicative (ZMod (2 * k)))),
  (∃ a : ZMod k, v.coeff (grCycEv k a) = 1 ∧
      ∀ b : ZMod k, b ≠ a → v.coeff (grCycEv k b) = 0) →
  (∀ a : ZMod k, v.coeff (grCycOd k a) = v.coeff ((grCycOd k a)⁻¹)) →
  Nat.card ↥(grCode v) = Nat.card R ^ k → grSelfDual (grCode v)

/-! ## Helper lemmas and proofs -/

/-- Any field is self-injective as a module over itself. -/
theorem grField_injective (K : Type*) [Field K] : Module.Injective K K := by
  refine Module.Baer.injective fun I g => ?_
  rcases Ideal.eq_bot_or_top I with rfl | rfl
  · refine ⟨0, fun x hx => ?_⟩
    rw [Submodule.mem_bot] at hx
    subst hx
    exact (map_zero g).symm
  · refine ⟨g.comp (Submodule.topEquiv (R := K) (M := K)).symm.toLinearMap, fun x hx => ?_⟩
    rfl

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

theorem gr_card_ker_mul_range {M M₂ : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup M₂] [Module R M₂] (f : M →ₗ[R] M₂) :
    Nat.card ↥f.ker * Nat.card ↥f.range = Nat.card M := by
  have h := Submodule.card_eq_card_quotient_mul_card (R := R) (M := M) f.ker
  have hq : Nat.card (M ⧸ f.ker) = Nat.card ↥f.range :=
    Nat.card_congr (LinearMap.quotKerEquivRange f).toEquiv
  rw [h, hq]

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

theorem lemma_2_8_intended (v : MonoidAlgebra R G) (h : G) :
    grEquivCodes (grCode v) (grCode (v * MonoidAlgebra.single h 1)) := by
  refine ⟨fun j => j * h⁻¹, ?_, ?_⟩
  · constructor
    · intro a b hab
      have h1 := congrArg (· * h) hab
      simpa [mul_assoc] using h1
    · intro b
      exact ⟨b * h, by simp [mul_assoc]⟩
  · have hrow : ∀ a : G, grMapOf (fun j : G => j * h⁻¹) (grSigma v a)
        = grSigma (v * MonoidAlgebra.single h 1) a := by
      intro a
      funext j
      rw [grMapOf_apply, grSigma_apply, grSigma_apply, MonoidAlgebra.coeff_mul_single_apply,
        mul_one, mul_assoc]
    have hset : grMapOf (fun j : G => j * h⁻¹) '' Set.range (fun a : G => grSigma v a)
        = Set.range (fun a : G => grSigma (v * MonoidAlgebra.single h 1) a) := by
      ext z
      constructor
      · rintro ⟨y, ⟨a, rfl⟩, rfl⟩
        exact ⟨a, (hrow a).symm⟩
      · rintro ⟨a, rfl⟩
        exact ⟨grSigma v a, ⟨a, rfl⟩, hrow a⟩
    rw [grCode, grCode, Submodule.map_span, hset]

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
  intro R _ _ _ G _ _ _ v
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
  refine ⟨{
    carrier := {w | grCoeffLin w ∈ grCode v}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy
      change grCoeffLin (x + y) ∈ grCode v
      rw [map_add]
      exact (grCode v).add_mem hx hy
    smul_mem' := by
      intro a w hw
      change grCoeffLin (a * w) ∈ grCode v
      obtain ⟨y, rfl⟩ := (hmem w).1 hw
      rw [hmem]
      exact ⟨a * y, by rw [mul_assoc]⟩
  }, fun w => Iff.rfl⟩

theorem prove_claim_2 : claim_2 := by
  intro R _ _ _ G _ _ _ v
  let phi : G →* Equiv.Perm G := {
    toFun := fun h => Equiv.mulLeft h
    map_one' := by ext j; simp
    map_mul' := fun h k => by ext j; simp
  }
  have hinj : Function.Injective phi := by
    intro h k hk
    have h1 := Equiv.congr_fun hk 1
    simpa [phi] using h1
  refine ⟨phi.range, ?_, ⟨(MonoidHom.ofInjective hinj).symm⟩⟩
  rintro p ⟨h, rfl⟩
  change Submodule.map (grMapOf (R := R) (phi h)) (grCode v) = grCode v
  have hrow : ∀ a : G, grMapOf (R := R) (phi h) (grSigma v a) = grSigma v (h⁻¹ * a) := by
    intro a
    funext j
    rw [grMapOf_apply, grSigma_apply, grSigma_apply]
    congr 1
    change a⁻¹ * (h * j) = (h⁻¹ * a)⁻¹ * j
    group
  have hset : grMapOf (R := R) (phi h) '' Set.range (fun a : G => grSigma v a)
      = Set.range (fun a : G => grSigma v a) := by
    ext z
    constructor
    · rintro ⟨y, ⟨a, rfl⟩, rfl⟩
      exact ⟨h⁻¹ * a, (hrow a).symm⟩
    · rintro ⟨a, rfl⟩
      refine ⟨grSigma v (h * a), ⟨h * a, rfl⟩, ?_⟩
      rw [hrow, inv_mul_cancel_left]
  rw [grCode, Submodule.map_span, hset]

theorem prove_claim_4 : claim_4 := by
  intro R _ _ _ G _ _ _
  exact ⟨grSigmaAlg.toRingHom, grSigma_injective, fun v => rfl⟩

theorem prove_claim_5 : claim_5 := by
  intro R _ _ _ G _ _ _ v
  exact lemma_2_5 v

theorem prove_claim_6 : claim_6 := by
  intro R _ _ _ G _ _ _ v htr hsq
  exact lemma_2_6 v htr hsq

theorem prove_claim_7 : claim_7 := by
  intro R _ _ _ G _ _ _ v htr hsq hcard
  exact theorem_2_7 v inferInstance htr hsq hcard

theorem refute_claim_8 : ¬ claim_8 := by
  intro hclaim
  haveI : Module.Injective (ZMod 2) (ZMod 2) := grField_injective (ZMod 2)
  let x : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  let v : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)) :=
    MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) 1 + MonoidAlgebra.single x 1
  have hvc : v.coeff 1 = 1 := by
    have hx1 : x ≠ (1 : Multiplicative (ZMod 2)) := by decide
    simp [v, hx1]
  have heq := hclaim (ZMod 2) (Multiplicative (ZMod 2)) v 1 1
  rw [mul_one, hvc] at heq
  obtain ⟨pi, hbij, hmap⟩ := heq
  have hmem_w : (fun j : Multiplicative (ZMod 2) => if j = 1 then (1 : ZMod 2) else 0)
      ∈ grCode (MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) (1 : ZMod 2)) := by
    have hrow1 : grSigma (MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) (1 : ZMod 2)) 1
        = fun j => if j = 1 then (1 : ZMod 2) else 0 := by
      funext j
      rw [grSigma_apply, inv_one, one_mul, MonoidAlgebra.coeff_single]
      by_cases hj : j = 1
      · subst hj; simp
      · simp [hj]
    rw [← hrow1]
    exact Submodule.subset_span ⟨1, rfl⟩
  rw [← hmap] at hmem_w
  obtain ⟨y, hy, hpy⟩ := hmem_w
  have hcases : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = x := by decide
  have hequal : ∀ z ∈ grCode v, z 1 = z x := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨a, rfl⟩ := hu
      have hval : ∀ g : Multiplicative (ZMod 2), v.coeff g = 1 := by
        intro g
        rcases hcases g with rfl | rfl
        · exact hvc
        · have h1x : (1 : Multiplicative (ZMod 2)) ≠ x := by decide
          simp [v, h1x]
      change grSigma v a 1 = grSigma v a x
      rw [grSigma_apply, grSigma_apply, hval, hval]
    | zero => simp
    | add a b _ _ iha ihb => simp [iha, ihb]
    | smul c a _ iha => simp [iha]
  have h1 : y (pi 1) = (1 : ZMod 2) := by
    have := congrFun hpy 1
    simpa [grMapOf_apply] using this
  have h2 : y (pi x) = (0 : ZMod 2) := by
    have hx1 : x ≠ (1 : Multiplicative (ZMod 2)) := by decide
    have := congrFun hpy x
    simpa [grMapOf_apply, hx1] using this
  have hy_eq : y (pi 1) = y (pi x) := by
    have hy1x := hequal y hy
    rcases hcases (pi 1) with hp1 | hp1 <;> rcases hcases (pi x) with hpx | hpx <;>
      simp [hp1, hpx, hy1x]
  rw [h1, h2] at hy_eq
  exact (by decide : (1 : ZMod 2) ≠ 0) hy_eq

theorem prove_claim_9 : claim_9 := by
  intro R _ _ _ G _ _ _ v h
  exact lemma_2_8_intended v h

/-! ## Coordinate permutation invariance of self-duality and Lemma 4.1 -/

/-- Dot product is invariant under a coordinate bijection. -/
theorem gr_dotProduct_comp_equiv {i j : Type*} [Fintype i] [Fintype j]
    (e : i ≃ j) (x y : j → R) :
    (fun a => x (e a)) ⬝ᵥ (fun a => y (e a)) = x ⬝ᵥ y := by
  simp only [dotProduct]
  exact Fintype.sum_equiv e _ _ fun a => rfl

/-- Linear equivalence induced by a bijection of coordinate indices. -/
noncomputable def grReindexLin {i j : Type*} (e : i ≃ j) : (j → R) ≃ₗ[R] (i → R) where
  toFun x a := x (e a)
  invFun y b := y (e.symm b)
  left_inv x := by funext b; simp
  right_inv y := by funext a; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem grDual_map_reindex {i j : Type*} [Fintype i] [Fintype j]
    (e : i ≃ j) (C : Submodule R (j → R)) :
    grDual (Submodule.map (grReindexLin (R := R) e).toLinearMap C)
      = Submodule.map (grReindexLin (R := R) e).toLinearMap (grDual C) := by
  ext y
  rw [gr_mem_dual]
  constructor
  · intro hy
    refine ⟨(grReindexLin (R := R) e).symm y, ?_, by simp⟩
    rw [SetLike.mem_coe, gr_mem_dual]
    intro x hx
    have h1 := hy (grReindexLin (R := R) e x) ⟨x, hx, rfl⟩
    have h2 : (grReindexLin (R := R) e x) ⬝ᵥ y = x ⬝ᵥ ((grReindexLin (R := R) e).symm y) := by
      have h3 := gr_dotProduct_comp_equiv (R := R) e x ((grReindexLin (R := R) e).symm y)
      simpa [grReindexLin] using h3
    rwa [← h2]
  · rintro ⟨z, hz, rfl⟩ x ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, gr_mem_dual] at hz
    have h3 := gr_dotProduct_comp_equiv (R := R) e u z
    simpa [grReindexLin] using h3.trans (hz u hu)

theorem grSelfDual_iff_reindex {i j : Type*} [Fintype i] [Fintype j]
    (e : i ≃ j) (C : Submodule R (j → R)) :
    grSelfDual (Submodule.map (grReindexLin (R := R) e).toLinearMap C) ↔ grSelfDual C := by
  unfold grSelfDual
  rw [grDual_map_reindex]
  constructor
  · intro h
    ext x
    have h1 : grReindexLin (R := R) e x ∈ Submodule.map (grReindexLin (R := R) e).toLinearMap C
        ↔ grReindexLin (R := R) e x ∈
            Submodule.map (grReindexLin (R := R) e).toLinearMap (grDual C) := by
      rw [h]
    simpa using h1
  · intro h
    exact congrArg (Submodule.map (grReindexLin (R := R) e).toLinearMap) h

theorem grSelfDual_of_equivCodes {i : Type*} [Fintype i] {C D : Submodule R (i → R)}
    (heq : grEquivCodes C D) (hD : grSelfDual D) : grSelfDual C := by
  obtain ⟨pi, hbij, rfl⟩ := heq
  let e : i ≃ i := Equiv.ofBijective pi hbij
  have hmap : grMapOf (R := R) pi = (grReindexLin (R := R) e).toLinearMap := rfl
  rw [hmap] at hD
  exact (grSelfDual_iff_reindex (R := R) e C).mp hD

/-- Generalized Lemma 4.1 over any finite index type with CharP R 2 and |C| = |R|^|i|. -/
theorem gr_lemma_4_1_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype R] [CharP R 2] (B : Matrix ι ι R) (hB : Bᵀ = B)
    (hcard : Nat.card ↥(Submodule.span R
        (Set.range fun p : ι ⊕ ι => Matrix.fromBlocks (1 : Matrix ι ι R) B B 1 p))
      = Nat.card R ^ Fintype.card ι) :
    grSelfDual (Submodule.span R
      (Set.range fun p : ι ⊕ ι => Matrix.fromBlocks (1 : Matrix ι ι R) B B 1 p)) := by
  classical
  let M : Matrix (ι ⊕ ι) (ι ⊕ ι) R := Matrix.fromBlocks 1 B B 1
  let C : Submodule R (ι ⊕ ι → R) := Submodule.span R (Set.range fun p => M p)
  let D : Submodule R (ι ⊕ ι → R) := Submodule.span R (Set.range fun a : ι => M (Sum.inl a))
  let D' : Submodule R (ι ⊕ ι → R) := Submodule.span R (Set.range fun a : ι => M (Sum.inr a))
  have hDC : D ≤ C := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact Submodule.subset_span ⟨Sum.inl a, rfl⟩
  have hD'C : D' ≤ C := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact Submodule.subset_span ⟨Sum.inr a, rfl⟩
  let fL : (ι → R) →ₗ[R] (ι ⊕ ι → R) := {
    toFun := fun x => ∑ a : ι, x a • M (Sum.inl a)
    map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
    map_smul' := fun r x => by simp [smul_smul, Finset.smul_sum]
  }
  have hfL_inl : ∀ (x : ι → R) (j : ι), fL x (Sum.inl j) = x j := by
    intro x j
    simp only [fL, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      M, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro a _ ha; simp [ha]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  have hfL_inj : Function.Injective fL := by
    intro x y hxy
    funext j
    have := congrFun hxy (Sum.inl j)
    rwa [hfL_inl, hfL_inl] at this
  have hfL_range : fL.range = D := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      refine ⟨Pi.single a 1, ?_⟩
      simp only [fL, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro ha; exact absurd (Finset.mem_univ _) ha
  have hcardD : Nat.card ↥D = Nat.card R ^ Fintype.card ι := by
    rw [← hfL_range]
    have e : (ι → R) ≃ ↥fL.range := (LinearEquiv.ofInjective fL hfL_inj).toEquiv
    rw [← Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := ι)]
  have hC_eq_D : D = C := by
    have hfin : Nat.card ↥C ≤ Nat.card ↥D := by rw [hcardD]; exact le_of_eq hcard
    refine SetLike.coe_injective (Set.eq_of_subset_of_card_le hDC ?_)
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact hfin
  have hBsym : ∀ a b : ι, B a b = B b a := fun a b => by
    have h := congrFun (congrFun hB a) b
    simpa [Matrix.transpose_apply] using h.symm
  have hD'_eq_dual : D' = grDual D := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      rw [SetLike.mem_coe, gr_mem_dual]
      intro x hx
      induction hx using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a, rfl⟩ := hz
        simp only [dotProduct, Fintype.sum_sum_type, M,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
        have s1 : (∑ x : ι, (if a = x then (1 : R) else 0) * B b x) = B b a := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro x _ hx; simp [Ne.symm hx]
          · intro ha; exact absurd (Finset.mem_univ _) ha
        have s2 : (∑ x : ι, B a x * (if b = x then (1 : R) else 0)) = B a b := by
          rw [Finset.sum_eq_single b]
          · simp
          · intro x _ hx; simp [Ne.symm hx]
          · intro hb; exact absurd (Finset.mem_univ _) hb
        rw [s1, s2, hBsym b a, CharTwo.add_self_eq_zero]
      | zero => simp
      | add u w _ _ ihu ihw => rw [add_dotProduct, ihu, ihw, add_zero]
      | smul c u _ ihu => rw [smul_dotProduct, ihu, smul_zero]
    · intro y hy
      rw [gr_mem_dual] at hy
      have hylin : ∀ a : ι, y (Sum.inl a) = ∑ j : ι, y (Sum.inr j) * B j a := by
        intro a
        have ha := hy (M (Sum.inl a)) (Submodule.subset_span ⟨a, rfl⟩)
        simp only [dotProduct, Fintype.sum_sum_type, M,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply] at ha
        have s1 : (∑ x : ι, (if a = x then (1 : R) else 0) * y (Sum.inl x)) = y (Sum.inl a) := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro x _ hx; simp [Ne.symm hx]
          · intro ha'; exact absurd (Finset.mem_univ _) ha'
        rw [s1] at ha
        have hEq := (CharTwo.add_eq_zero (R := R)).mp ha
        rw [hEq]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hBsym a j, mul_comm]
      have hy_eq : y = ∑ j : ι, y (Sum.inr j) • M (Sum.inr j) := by
        funext p
        cases p with
        | inl a =>
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M, Matrix.fromBlocks_apply₂₁]
          exact hylin a
        | inr a =>
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M, Matrix.fromBlocks_apply₂₂,
            Matrix.one_apply]
          rw [Finset.sum_eq_single a]
          · simp
          · intro j _ hj; simp [hj]
          · intro ha; exact absurd (Finset.mem_univ _) ha
      rw [hy_eq]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let fR : (ι → R) →ₗ[R] (ι ⊕ ι → R) := {
    toFun := fun x => ∑ a : ι, x a • M (Sum.inr a)
    map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
    map_smul' := fun r x => by simp [smul_smul, Finset.smul_sum]
  }
  have hfR_inr : ∀ (x : ι → R) (j : ι), fR x (Sum.inr j) = x j := by
    intro x j
    simp only [fR, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      M, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro a _ ha; simp [ha]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  have hfR_inj : Function.Injective fR := by
    intro x y hxy
    funext j
    have := congrFun hxy (Sum.inr j)
    rwa [hfR_inr, hfR_inr] at this
  have hfR_range : fR.range = D' := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      refine ⟨Pi.single a 1, ?_⟩
      simp only [fR, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro ha; exact absurd (Finset.mem_univ _) ha
  have hcardD' : Nat.card ↥D' = Nat.card R ^ Fintype.card ι := by
    rw [← hfR_range]
    have e : (ι → R) ≃ ↥fR.range := (LinearEquiv.ofInjective fR hfR_inj).toEquiv
    rw [← Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := ι)]
  have hD'_eq_C : D' = C := by
    have hfin : Nat.card ↥C ≤ Nat.card ↥D' := by rw [hcardD']; exact le_of_eq hcard
    refine SetLike.coe_injective (Set.eq_of_subset_of_card_le hD'C ?_)
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact hfin
  show C = grDual C
  rw [← hC_eq_D, ← hD'_eq_dual, hD'_eq_C, hC_eq_D]

theorem prove_claim_11 : claim_11 := by
  intro R _ _ _ _ k B hB M C ⟨e⟩
  have hcard : Nat.card ↥C = Nat.card R ^ Fintype.card (Fin k) := by
    rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin k)]
  exact gr_lemma_4_1_gen B hB hcard

/-! ## Proof of Theorem 4.2, Remark after Theorem 4.2, and Theorem 4.3 -/

noncomputable def grDihedralEquiv (k : ℕ) : (ZMod k ⊕ ZMod k) ≃ DihedralGroup k where
  toFun := grDihedralIndex k
  invFun
    | DihedralGroup.r a => Sum.inl a
    | DihedralGroup.sr a => Sum.inr a
  left_inv p := by cases p <;> rfl
  right_inv g := by cases g <;> rfl

theorem prove_claim_12 : claim_12 := by
  intro R _ _ _ _ k _ v ⟨a, ha1, ha0⟩ ⟨e⟩
  let w : MonoidAlgebra R (DihedralGroup k) :=
    v * MonoidAlgebra.single (DihedralGroup.r (-a)) 1
  have heq : grEquivCodes (grCode v) (grCode w) := lemma_2_8_intended v (DihedralGroup.r (-a))
  refine grSelfDual_of_equivCodes heq ?_
  have hw_r : ∀ b : ZMod k, w.coeff (DihedralGroup.r b) = if b = 0 then 1 else 0 := by
    intro b
    rw [show w = v * MonoidAlgebra.single (DihedralGroup.r (-a)) 1 from rfl,
      MonoidAlgebra.coeff_mul_single_apply, mul_one]
    have hinv : (DihedralGroup.r (-a))⁻¹ = DihedralGroup.r a := by simp
    rw [hinv, DihedralGroup.r_mul_r]
    by_cases hb : b = 0
    · subst hb; simp [ha1]
    · have hba : b + a ≠ a := by
        intro h
        exact hb (by simpa using congrArg (· - a) h)
      simp [hb, ha0 (b + a) hba]
  let B : Matrix (ZMod k) (ZMod k) R := fun u t => w.coeff (DihedralGroup.sr (u + t))
  have hB : Bᵀ = B := by
    ext u t
    rw [Matrix.transpose_apply]
    simp only [B, add_comm]
  let eD : (ZMod k ⊕ ZMod k) ≃ DihedralGroup k := grDihedralEquiv k
  have hsig : ∀ p q : ZMod k ⊕ ZMod k,
      grSigma w (eD p) (eD q) = Matrix.fromBlocks (1 : Matrix (ZMod k) (ZMod k) R) B B 1 p q := by
    intro p q
    cases p with
    | inl u =>
      cases q with
      | inl t =>
        rw [grSigma_apply]
        change w.coeff ((DihedralGroup.r u)⁻¹ * DihedralGroup.r t) = if u = t then 1 else 0
        have hmul : (DihedralGroup.r u)⁻¹ * DihedralGroup.r t = DihedralGroup.r (t - u) := by
          simp [DihedralGroup.r_mul_r, sub_eq_neg_add]
        rw [hmul, hw_r]
        by_cases hut : u = t
        · subst hut; simp
        · have htu : t - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hut)
          simp [hut, htu]
      | inr t =>
        rw [grSigma_apply]
        change w.coeff ((DihedralGroup.r u)⁻¹ * DihedralGroup.sr t) = B u t
        have hmul : (DihedralGroup.r u)⁻¹ * DihedralGroup.sr t = DihedralGroup.sr (u + t) := by
          simp [DihedralGroup.r_mul_sr, add_comm]
        rw [hmul]
    | inr u =>
      cases q with
      | inl t =>
        rw [grSigma_apply]
        change w.coeff ((DihedralGroup.sr u)⁻¹ * DihedralGroup.r t) = B u t
        have hmul : (DihedralGroup.sr u)⁻¹ * DihedralGroup.r t = DihedralGroup.sr (u + t) := by
          simp [DihedralGroup.sr_mul_r]
        rw [hmul]
      | inr t =>
        rw [grSigma_apply]
        change w.coeff ((DihedralGroup.sr u)⁻¹ * DihedralGroup.sr t) = if u = t then 1 else 0
        have hmul : (DihedralGroup.sr u)⁻¹ * DihedralGroup.sr t = DihedralGroup.r (t - u) := by
          simp [DihedralGroup.sr_mul_sr]
        rw [hmul, hw_r]
        by_cases hut : u = t
        · subst hut; simp
        · have htu : t - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hut)
          simp [hut, htu]
  have hmap_eq : Submodule.map (grReindexLin (R := R) eD).toLinearMap (grCode w)
      = Submodule.span R
          (Set.range fun p : ZMod k ⊕ ZMod k => Matrix.fromBlocks (1 : Matrix (ZMod k) (ZMod k) R) B B 1 p) := by
    rw [grCode, Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨y, ⟨g, rfl⟩, rfl⟩
      refine ⟨eD.symm g, ?_⟩
      funext q
      have h1 := hsig (eD.symm g) q
      simpa [grReindexLin] using h1.symm
    · rintro ⟨p, rfl⟩
      refine ⟨grSigma w (eD p), ⟨eD p, rfl⟩, ?_⟩
      funext q
      exact hsig p q
  rw [← grSelfDual_iff_reindex (R := R) eD (grCode w), hmap_eq]
  apply gr_lemma_4_1_gen B hB
  rw [← hmap_eq]
  obtain ⟨pi, hbij, hpi_map⟩ := heq
  let epi : (DihedralGroup k) ≃ (DihedralGroup k) := Equiv.ofBijective pi hbij
  have hcard_w : Nat.card ↥(grCode w) = Nat.card ↥(grCode v) := by
    rw [← hpi_map]
    have hmap2 : grMapOf (R := R) pi = (grReindexLin (R := R) epi).toLinearMap := rfl
    rw [hmap2]
    exact Nat.card_congr
      ((grReindexLin (R := R) epi).submoduleMap (grCode v)).symm.toEquiv
  have hcard_map : Nat.card ↥(Submodule.map (grReindexLin (R := R) eD).toLinearMap (grCode w))
      = Nat.card ↥(grCode w) :=
    Nat.card_congr ((grReindexLin (R := R) eD).submoduleMap (grCode w)).symm.toEquiv
  rw [hcard_map, hcard_w, Nat.card_congr e.toEquiv, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin, ZMod.card]

theorem refute_claim_13 : ¬ claim_13 := by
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
  exact (h3 v hv).1 hsq

theorem prove_claim_14 : claim_14 := by
  intro k _ A ⟨c, hc⟩ C hC hSD
  let v : MonoidAlgebra (ZMod 2) (DihedralGroup k) :=
    MonoidAlgebra.single (DihedralGroup.r 0) (1 : ZMod 2) +
    ∑ j : ZMod k, MonoidAlgebra.single (DihedralGroup.sr j) (c j)
  have hv_r : ∀ u : ZMod k, v.coeff (DihedralGroup.r u) = if u = 0 then 1 else 0 := by
    intro u
    change grCoeffLin v (DihedralGroup.r u) = if u = 0 then 1 else 0
    dsimp only [v]
    rw [map_add, Pi.add_apply, map_sum, Finset.sum_apply]
    simp only [grCoeffLin_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hsum0 : (∑ j : ZMod k, if DihedralGroup.sr j = DihedralGroup.r u then c j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : DihedralGroup.sr j ≠ DihedralGroup.r u := by intro h; cases h
      rw [ite_eq_right hne]
    rw [hsum0, add_zero]
    by_cases hu : u = 0
    · subst hu; simp
    · have h0u : DihedralGroup.r (0 : ZMod k) ≠ DihedralGroup.r u := by
        intro h; exact hu (DihedralGroup.r.inj h).symm
      rw [ite_eq_right h0u, ite_eq_right hu]
  have hv_sr : ∀ u : ZMod k, v.coeff (DihedralGroup.sr u) = c u := by
    intro u
    change grCoeffLin v (DihedralGroup.sr u) = c u
    dsimp only [v]
    rw [map_add, Pi.add_apply, map_sum, Finset.sum_apply]
    simp only [grCoeffLin_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hne : DihedralGroup.r (0 : ZMod k) ≠ DihedralGroup.sr u := by intro h; cases h
    rw [ite_eq_right hne, zero_add, Finset.sum_eq_single u]
    · simp
    · intro j _ hj
      have hne2 : DihedralGroup.sr j ≠ DihedralGroup.sr u := fun h => hj (DihedralGroup.sr.inj h)
      rw [ite_eq_right hne2]
    · intro hu; exact absurd (Finset.mem_univ _) hu
  have hsig : ∀ p q : ZMod k ⊕ ZMod k,
      grSigma v (grDihedralIndex k p) (grDihedralIndex k q) = grBlock k A p q := by
    intro p q
    cases p with
    | inl u =>
      cases q with
      | inl t =>
        rw [grSigma_apply]
        change v.coeff ((DihedralGroup.r u)⁻¹ * DihedralGroup.r t) = if u = t then 1 else 0
        have hmul : (DihedralGroup.r u)⁻¹ * DihedralGroup.r t = DihedralGroup.r (t - u) := by
          simp [DihedralGroup.r_mul_r, sub_eq_neg_add]
        rw [hmul, hv_r]
        by_cases hut : u = t
        · subst hut; simp
        · have htu : t - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hut)
          simp [hut, htu]
      | inr t =>
        rw [grSigma_apply]
        change v.coeff ((DihedralGroup.r u)⁻¹ * DihedralGroup.sr t) = A u t
        have hmul : (DihedralGroup.r u)⁻¹ * DihedralGroup.sr t = DihedralGroup.sr (u + t) := by
          simp [DihedralGroup.r_mul_sr, add_comm]
        rw [hmul, hv_sr, hc]
    | inr u =>
      cases q with
      | inl t =>
        rw [grSigma_apply]
        change v.coeff ((DihedralGroup.sr u)⁻¹ * DihedralGroup.r t) = A u t
        have hmul : (DihedralGroup.sr u)⁻¹ * DihedralGroup.r t = DihedralGroup.sr (u + t) := by
          simp [DihedralGroup.sr_mul_r]
        rw [hmul, hv_sr, hc]
      | inr t =>
        rw [grSigma_apply]
        change v.coeff ((DihedralGroup.sr u)⁻¹ * DihedralGroup.sr t) = if u = t then 1 else 0
        have hmul : (DihedralGroup.sr u)⁻¹ * DihedralGroup.sr t = DihedralGroup.r (t - u) := by
          simp [DihedralGroup.sr_mul_sr]
        rw [hmul, hv_r]
        by_cases hut : u = t
        · subst hut; simp
        · have htu : t - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hut)
          simp [hut, htu]
  have hbot_mem : ∀ b : ZMod k, grBlock k A (Sum.inr b) ∈ C := by
    intro b
    rw [hSD, gr_mem_dual, hC]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, rfl⟩ := hz
      simp only [dotProduct, Fintype.sum_sum_type, grBlock]
      have s1 : (∑ x : ZMod k, (if a = x then (1 : ZMod 2) else 0) * A b x) = A b a := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro x _ hx; simp [Ne.symm hx]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      have s2 : (∑ x : ZMod k, A a x * (if b = x then (1 : ZMod 2) else 0)) = A a b := by
        rw [Finset.sum_eq_single b]
        · simp
        · intro x _ hx; simp [Ne.symm hx]
        · intro hb; exact absurd (Finset.mem_univ _) hb
      rw [s1, s2, hc b a, hc a b, add_comm b a, CharTwo.add_self_eq_zero]
    | zero => simp
    | add u w _ _ ihu ihw => rw [add_dotProduct, ihu, ihw, add_zero]
    | smul r u _ ihu => rw [smul_dotProduct, ihu, smul_zero]
  have hC_all : C = Submodule.span (ZMod 2)
      (Set.range fun p : ZMod k ⊕ ZMod k => grBlock k A p) := by
    apply le_antisymm
    · rw [hC, Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact Submodule.subset_span ⟨Sum.inl a, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      cases p with
      | inl a => rw [hC]; exact Submodule.subset_span ⟨a, rfl⟩
      | inr b => exact hbot_mem b
  let eD : (ZMod k ⊕ ZMod k) ≃ DihedralGroup k := grDihedralEquiv k
  have hmap_eq : Submodule.map (grReindexLin (R := ZMod 2) eD).toLinearMap (grCode v) = C := by
    rw [hC_all, grCode, Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨y, ⟨g, rfl⟩, rfl⟩
      refine ⟨eD.symm g, ?_⟩
      funext q
      have h1 := hsig (eD.symm g) q
      have hg : grDihedralIndex k (eD.symm g) = g := eD.apply_symm_apply g
      rw [hg] at h1
      exact h1.symm
    · rintro ⟨p, rfl⟩
      refine ⟨grSigma v (eD p), ⟨eD p, rfl⟩, ?_⟩
      funext q
      exact hsig p q
  refine ⟨v, fun y => ?_⟩
  rw [← hmap_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, fun p => rfl⟩
  · rintro ⟨x, hx, hxy⟩
    refine ⟨x, hx, ?_⟩
    funext p
    exact (hxy p).symm


/-! ## Proof of Theorem 6.1 -/

theorem grCycEv_add (k : ℕ) [NeZero k] (x y : ZMod k) :
    grCycEv k (x + y) = grCycEv k x * grCycEv k y := by
  simp only [grCycEv, ← ofAdd_add]
  congr 1
  have hdiv : (x.val + y.val) % k + k * ((x.val + y.val) / k) = x.val + y.val :=
    Nat.mod_add_div (x.val + y.val) k
  have hval : (x + y).val = (x.val + y.val) % k := ZMod.val_add x y
  have hmul : 2 * (x + y).val + (2 * k) * ((x.val + y.val) / k) = 2 * x.val + 2 * y.val := by
    calc 2 * (x + y).val + (2 * k) * ((x.val + y.val) / k)
        = 2 * ((x.val + y.val) % k + k * ((x.val + y.val) / k)) := by rw [hval]; ring
      _ = 2 * (x.val + y.val) := by rw [hdiv]
      _ = 2 * x.val + 2 * y.val := by ring
  have hcast : ((2 * (x + y).val + (2 * k) * ((x.val + y.val) / k) : ℕ) : ZMod (2 * k))
      = ((2 * x.val + 2 * y.val : ℕ) : ZMod (2 * k)) := congrArg Nat.cast hmul
  push_cast at hcast
  have h2k : ((2 : ZMod (2 * k)) * (k : ZMod (2 * k))) = 0 := by
    have h0 : ((2 * k : ℕ) : ZMod (2 * k)) = 0 := ZMod.natCast_self (2 * k)
    rw [Nat.cast_mul, Nat.cast_ofNat] at h0
    exact h0
  rw [h2k, zero_mul, add_zero] at hcast
  exact hcast

theorem grCycEv_zero (k : ℕ) : grCycEv k 0 = 1 := by
  simp [grCycEv]

theorem grCycEv_one (k : ℕ) [NeZero k] :
    grCycEv k 1 = Multiplicative.ofAdd (2 : ZMod (2 * k)) := by
  simp only [grCycEv]
  congr 1
  by_cases hk : k = 1
  · subst hk
    decide
  · have hlt : 1 < k := by
      have hne : k ≠ 0 := NeZero.ne k
      omega
    have hval : (1 : ZMod k).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast_of_lt hlt]
    rw [hval]
    simp

theorem grCycEv_neg (k : ℕ) [NeZero k] (x : ZMod k) :
    (grCycEv k x)⁻¹ = grCycEv k (-x) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← grCycEv_add, add_neg_cancel, grCycEv_zero]

theorem grCycOd_eq (k : ℕ) (x : ZMod k) :
    grCycOd k x = grCycEv k x * Multiplicative.ofAdd (1 : ZMod (2 * k)) := by
  simp [grCycOd, grCycEv, ← ofAdd_add]

theorem grCycOd_inv (k : ℕ) [NeZero k] (x : ZMod k) :
    (grCycOd k x)⁻¹ = grCycOd k (-x - 1) := by
  apply inv_eq_of_mul_eq_one_right
  rw [grCycOd_eq, grCycOd_eq]
  have h11 : Multiplicative.ofAdd (1 : ZMod (2 * k)) * Multiplicative.ofAdd (1 : ZMod (2 * k))
      = grCycEv k 1 := by
    rw [grCycEv_one, ← ofAdd_add]
    congr 1
    ring
  calc grCycEv k x * Multiplicative.ofAdd 1 * (grCycEv k (-x - 1) * Multiplicative.ofAdd 1)
      = (grCycEv k x * grCycEv k (-x - 1)) *
          (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1) := by
        rw [mul_assoc, ← mul_assoc (Multiplicative.ofAdd 1), mul_comm (Multiplicative.ofAdd 1),
          mul_assoc, ← mul_assoc]
    _ = grCycEv k (x + (-x - 1)) * grCycEv k 1 := by rw [← grCycEv_add, h11]
    _ = grCycEv k (x + (-x - 1) + 1) := by rw [← grCycEv_add]
    _ = 1 := by
        have h0 : x + (-x - 1) + 1 = 0 := by ring
        rw [h0, grCycEv_zero]

noncomputable def grCycEquiv (k : ℕ) [NeZero k] [NeZero (2 * k)] :
    (ZMod k ⊕ ZMod k) ≃ Multiplicative (ZMod (2 * k)) where
  toFun
    | Sum.inl x => grCycEv k x
    | Sum.inr x => grCycOd k x
  invFun g :=
    let m := (Multiplicative.toAdd g).val
    if m % 2 = 0 then Sum.inl ((m / 2 : ℕ) : ZMod k) else Sum.inr ((m / 2 : ℕ) : ZMod k)
  left_inv p := by
    cases p with
    | inl x =>
      have hlt : 2 * x.val < 2 * k := by
        have hx := ZMod.val_lt x
        omega
      have hval : (Multiplicative.toAdd (grCycEv k x)).val = 2 * x.val := by
        change ((2 : ZMod (2 * k)) * (x.val : ZMod (2 * k))).val = 2 * x.val
        rw [show (2 : ZMod (2 * k)) * (x.val : ZMod (2 * k)) = ((2 * x.val : ℕ) : ZMod (2 * k))
          by push_cast; rfl]
        exact ZMod.val_natCast_of_lt hlt
      dsimp only
      rw [hval]
      have hev : 2 * x.val % 2 = 0 := by omega
      have hdiv : 2 * x.val / 2 = x.val := by omega
      rw [ite_eq_left hev, hdiv, ZMod.natCast_zmod_val]
    | inr x =>
      have hlt : 2 * x.val + 1 < 2 * k := by
        have hx := ZMod.val_lt x
        omega
      have hval : (Multiplicative.toAdd (grCycOd k x)).val = 2 * x.val + 1 := by
        change ((2 : ZMod (2 * k)) * (x.val : ZMod (2 * k)) + 1).val = 2 * x.val + 1
        rw [show (2 : ZMod (2 * k)) * (x.val : ZMod (2 * k)) + 1
          = ((2 * x.val + 1 : ℕ) : ZMod (2 * k)) by push_cast; rfl]
        exact ZMod.val_natCast_of_lt hlt
      dsimp only
      rw [hval]
      have hod : (2 * x.val + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * x.val + 1) / 2 = x.val := by omega
      rw [ite_eq_right hod, hdiv, ZMod.natCast_zmod_val]
  right_inv g := by
    set m := (Multiplicative.toAdd g).val with hm
    have hmlt : m < 2 * k := ZMod.val_lt (Multiplicative.toAdd g)
    have hdivlt : m / 2 < k := by omega
    have hval_div : ((m / 2 : ℕ) : ZMod k).val = m / 2 := ZMod.val_natCast_of_lt hdivlt
    by_cases hev : m % 2 = 0
    · dsimp only
      rw [← hm, ite_eq_left hev]
      simp only [grCycEv, hval_div]
      have h2m : 2 * (m / 2) = m := by omega
      have hcast : (2 : ZMod (2 * k)) * ((m / 2 : ℕ) : ZMod (2 * k)) = (m : ZMod (2 * k)) := by
        have hc : ((2 * (m / 2) : ℕ) : ZMod (2 * k)) = (m : ZMod (2 * k)) := congrArg Nat.cast h2m
        simpa [Nat.cast_mul] using hc
      rw [hcast, hm, ZMod.natCast_zmod_val]
      rfl
    · dsimp only
      rw [← hm, ite_eq_right hev]
      simp only [grCycOd, hval_div]
      have h2m : 2 * (m / 2) + 1 = m := by omega
      have hcast : (2 : ZMod (2 * k)) * ((m / 2 : ℕ) : ZMod (2 * k)) + 1
          = (m : ZMod (2 * k)) := by
        have hc : ((2 * (m / 2) + 1 : ℕ) : ZMod (2 * k)) = (m : ZMod (2 * k)) :=
          congrArg Nat.cast h2m
        simpa [Nat.cast_add, Nat.cast_mul] using hc
      rw [hcast, hm, ZMod.natCast_zmod_val]
      rfl

/-- In characteristic 2, summing an involution-invariant function cancels all non-fixed points. -/
theorem gr_sum_involution_char2 {k : ℕ} [NeZero k] [CharP R 2]
    (tau : ZMod k → ZMod k) (htau : ∀ s, tau (tau s) = s)
    (f : ZMod k → R) (hf : ∀ s, f (tau s) = f s) :
    (∑ s : ZMod k, f s) = ∑ s ∈ Finset.univ.filter (fun s => tau s = s), f s := by
  classical
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun s : ZMod k => tau s = s) f).symm
  rw [hsplit]
  suffices hzero : (∑ s ∈ Finset.univ.filter (fun s : ZMod k => ¬ tau s = s), f s) = 0 by
    rw [hzero, add_zero]
  let S1 := Finset.univ.filter (fun s : ZMod k => s.val < (tau s).val)
  let S2 := Finset.univ.filter (fun s : ZMod k => (tau s).val < s.val)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_filter]
    intro s _ h1 h2
    omega
  have hunion : Finset.univ.filter (fun s : ZMod k => ¬ tau s = s) = S1 ∪ S2 := by
    ext s
    simp only [S1, S2, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · intro hne
      have hvalne : s.val ≠ (tau s).val := fun h => hne (ZMod.val_injective k h).symm
      omega
    · rintro (h | h) heq
      · rw [heq] at h; exact lt_irrefl _ h
      · rw [heq] at h; exact lt_irrefl _ h
  have hbij : (∑ s ∈ S2, f s) = ∑ s ∈ S1, f s := by
    refine Finset.sum_bij (fun s _ => tau s) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      rwa [htau s]
    · intro s1 _ s2 _ heq
      have := congrArg tau heq
      rwa [htau s1, htau s2] at this
    · intro s hs
      refine ⟨tau s, ?_, htau s⟩
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      rwa [htau s]
    · intro s _
      exact (hf s).symm
  rw [hunion, Finset.sum_union hdisj, hbij, CharTwo.add_self_eq_zero]

theorem prove_claim_16 : claim_16 := by
  classical
  intro R _ _ _ _ k _ _ v ⟨a, ha1, ha0⟩ hodd hcard
  have h1ne0 : (1 : R) ≠ 0 := by
    intro h
    have h2 : 2 ∣ 1 := (CharP.cast_eq_zero_iff R 2 1).mp (by simpa using h)
    omega
  let b : ZMod k → R := fun t => v.coeff (grCycOd k t)
  have hb_sym : ∀ t : ZMod k, b (-t - 1) = b t := by
    intro t
    dsimp only [b]
    rw [← grCycOd_inv k t, ← hodd t]
  let eC : (ZMod k ⊕ ZMod k) ≃ Multiplicative (ZMod (2 * k)) := grCycEquiv k
  let M : Matrix (ZMod k ⊕ ZMod k) (ZMod k ⊕ ZMod k) R :=
    fun p q => grSigma v (eC p) (eC q)
  have hM_ll : ∀ i j : ZMod k, M (Sum.inl i) (Sum.inl j) = if j - i = a then 1 else 0 := by
    intro i j
    change grSigma v (grCycEv k i) (grCycEv k j) = if j - i = a then 1 else 0
    rw [grSigma_apply, grCycEv_neg, ← grCycEv_add, show -i + j = j - i by ring]
    by_cases h : j - i = a
    · rw [h, ha1, ite_eq_left rfl]
    · rw [ha0 (j - i) h, ite_eq_right h]
  have hM_lr : ∀ i j : ZMod k, M (Sum.inl i) (Sum.inr j) = b (j - i) := by
    intro i j
    change grSigma v (grCycEv k i) (grCycOd k j) = v.coeff (grCycOd k (j - i))
    rw [grSigma_apply, grCycEv_neg, grCycOd_eq, ← mul_assoc, ← grCycEv_add,
      show -i + j = j - i by ring, ← grCycOd_eq]
  have hM_rl : ∀ i j : ZMod k, M (Sum.inr i) (Sum.inl j) = b (i - j) := by
    intro i j
    change grSigma v (grCycOd k i) (grCycEv k j) = b (i - j)
    rw [grSigma_apply, grCycOd_inv, grCycOd_eq]
    have hmul : grCycEv k (-i - 1) * Multiplicative.ofAdd 1 * grCycEv k j
        = grCycOd k (j - i - 1) := by
      rw [mul_assoc, mul_comm (Multiplicative.ofAdd 1), ← mul_assoc, ← grCycEv_add, ← grCycOd_eq]
      congr 1
      ring
    rw [hmul]
    have hsym := hb_sym (i - j)
    have heq : -(i - j) - 1 = j - i - 1 := by ring
    rwa [heq] at hsym
  have hM_rr : ∀ i j : ZMod k, M (Sum.inr i) (Sum.inr j) = if j - i = a then 1 else 0 := by
    intro i j
    change grSigma v (grCycOd k i) (grCycOd k j) = if j - i = a then 1 else 0
    rw [grSigma_apply, grCycOd_eq, grCycOd_eq]
    have hmul : (grCycEv k i * Multiplicative.ofAdd 1)⁻¹ *
        (grCycEv k j * Multiplicative.ofAdd 1) = grCycEv k (j - i) := by
      have hcancel : (grCycEv k i * Multiplicative.ofAdd (1 : ZMod (2 * k)))⁻¹ *
          (grCycEv k j * Multiplicative.ofAdd (1 : ZMod (2 * k)))
          = (grCycEv k i)⁻¹ * grCycEv k j := by
        rw [mul_inv, mul_comm (grCycEv k j), mul_assoc, ← mul_assoc (Multiplicative.ofAdd 1)⁻¹,
          inv_mul_cancel, one_mul]
      rw [hcancel, grCycEv_neg, ← grCycEv_add]
      congr 1
      ring
    rw [hmul]
    by_cases h : j - i = a
    · rw [h, ha1, ite_eq_left rfl]
    · rw [ha0 (j - i) h, ite_eq_right h]
  let C' : Submodule R (ZMod k ⊕ ZMod k → R) :=
    Submodule.map (grReindexLin (R := R) eC).toLinearMap (grCode v)
  have hC'_span : C' = Submodule.span R (Set.range fun p : ZMod k ⊕ ZMod k => M p) := by
    dsimp only [C']
    rw [grCode, Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨y, ⟨g, rfl⟩, rfl⟩
      refine ⟨eC.symm g, ?_⟩
      funext q
      change grSigma v (eC (eC.symm g)) (eC q) = grSigma v g (eC q)
      rw [eC.apply_symm_apply]
    · rintro ⟨p, rfl⟩
      exact ⟨grSigma v (eC p), ⟨eC p, rfl⟩, rfl⟩
  have hcardC' : Nat.card ↥C' = Nat.card R ^ k := by
    have h1 : Nat.card ↥C' = Nat.card ↥(grCode v) :=
      Nat.card_congr ((grReindexLin (R := R) eC).submoduleMap (grCode v)).symm.toEquiv
    rw [h1, hcard]
  let Top : Submodule R (ZMod k ⊕ ZMod k → R) :=
    Submodule.span R (Set.range fun i : ZMod k => M (Sum.inl i))
  have hTop_le : Top ≤ C' := by
    rw [hC'_span, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
  let fL : (ZMod k → R) →ₗ[R] (ZMod k ⊕ ZMod k → R) := {
    toFun := fun x => ∑ i : ZMod k, x i • M (Sum.inl i)
    map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
    map_smul' := fun r x => by simp [smul_smul, Finset.smul_sum]
  }
  have hfL_inl : ∀ (x : ZMod k → R) (j : ZMod k), fL x (Sum.inl j) = x (j - a) := by
    intro x j
    simp only [fL, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      hM_ll]
    rw [Finset.sum_eq_single (j - a)]
    · have h0 : j - (j - a) = a := by ring
      rw [ite_eq_left h0, mul_one]
    · intro i _ hi
      have hne : j - i ≠ a := by
        intro h
        apply hi
        calc i = j - (j - i) := by ring
          _ = j - a := by rw [h]
      rw [ite_eq_right hne, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  have hfL_inj : Function.Injective fL := by
    intro x y hxy
    funext i
    have h1 := congrFun hxy (Sum.inl (i + a))
    rw [hfL_inl, hfL_inl, show i + a - a = i by ring] at h1
    exact h1
  have hfL_range : fL.range = Top := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      simp only [fL, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hi; exact absurd (Finset.mem_univ _) hi
  have hcardTop : Nat.card ↥Top = Nat.card R ^ k := by
    rw [← hfL_range]
    have e : (ZMod k → R) ≃ ↥fL.range := (LinearEquiv.ofInjective fL hfL_inj).toEquiv
    rw [← Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := ZMod k), ZMod.card]
  have hTop_eq : Top = C' := by
    have hfin : Nat.card ↥C' ≤ Nat.card ↥Top := by rw [hcardTop, hcardC']
    refine SetLike.coe_injective (Set.eq_of_subset_of_card_le hTop_le ?_)
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact hfin
  have hbot0 : M (Sum.inr 0) ∈ fL.range := by
    rw [hfL_range, hTop_eq, hC'_span]
    exact Submodule.subset_span ⟨Sum.inr 0, rfl⟩
  obtain ⟨x, hx⟩ := hbot0
  have hx_val : ∀ i : ZMod k, x i = b (-(i + a)) := by
    intro i
    have h1 := congrFun hx (Sum.inl (i + a))
    rw [hfL_inl, show i + a - a = i by ring, hM_rl, zero_sub] at h1
    exact h1
  have hsum : ∀ m : ZMod k,
      (∑ s : ZMod k, b (m + a - 1 - s) * b s) = if m = a then 1 else 0 := by
    intro m
    have h1 := congrFun hx (Sum.inr m)
    rw [hM_rr, sub_zero] at h1
    simp only [fL, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      hM_lr, hx_val] at h1
    rw [← h1]
    refine Fintype.sum_equiv (Equiv.subLeft m) _ _ fun s => ?_
    change b (m + a - 1 - s) * b s = b (-(m - s + a)) * b (m - (m - s))
    have harg1 : -(m - s + a) = -(m + a - 1 - s) - 1 := by ring
    have harg2 : m - (m - s) = s := by ring
    rw [harg1, harg2, hb_sym]
  have hsum_neg3a : (∑ s : ZMod k, b (-3 * a + a - 1 - s) * b s) = 1 := by
    have h1 := hsum a
    rw [ite_eq_left rfl] at h1
    rw [← h1]
    refine Fintype.sum_equiv
      { toFun := fun s : ZMod k => -s - 1
        invFun := fun s : ZMod k => -s - 1
        left_inv := fun s => by ring
        right_inv := fun s => by ring } _ _ fun s => ?_
    change b (-3 * a + a - 1 - s) * b s = b (a + a - 1 - (-s - 1)) * b (-s - 1)
    rw [hb_sym s]
    have harg : -3 * a + a - 1 - s = -(a + a - 1 - (-s - 1)) - 1 := by ring
    rw [harg, hb_sym]
  have h4a : (4 : ZMod k) * a = 0 := by
    have h1 := hsum (-3 * a)
    rw [hsum_neg3a] at h1
    by_cases h : -3 * a = a
    · calc (4 : ZMod k) * a = a - (-3 * a) := by ring
        _ = a - a := by rw [h]
        _ = 0 := sub_self a
    · rw [ite_eq_right h] at h1
      exact absurd h1 h1ne0
  have hex_s : ∃ s : ZMod k, 2 * s = 2 * a - 1 := by
    have h1 := hsum a
    rw [ite_eq_left rfl] at h1
    have hfix := gr_sum_involution_char2 (R := R) (k := k)
      (fun s => a + a - 1 - s) (fun s => by ring)
      (fun s => b (a + a - 1 - s) * b s) (fun s => by
        have harg : a + a - 1 - (a + a - 1 - s) = s := by ring
        rw [harg, mul_comm])
    rw [hfix] at h1
    by_contra hno
    push Not at hno
    have hemp : Finset.univ.filter (fun s : ZMod k => a + a - 1 - s = s) = ∅ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h
      apply hno s
      calc 2 * s = s + s := by ring
        _ = (a + a - 1 - s) + s := congrArg (· + s) h.symm
        _ = 2 * a - 1 := by ring
    rw [hemp, Finset.sum_empty] at h1
    exact h1ne0 h1.symm
  obtain ⟨s, hs⟩ := hex_s
  have ha_zero : a = 0 := by
    let u : ZMod k := a - s
    have h2u : 2 * u = 1 := by
      calc 2 * u = 2 * a - 2 * s := by dsimp only [u]; ring
        _ = 2 * a - (2 * a - 1) := by rw [hs]
        _ = 1 := by ring
    calc a = (2 * u) * (2 * u) * a := by rw [h2u, one_mul, one_mul]
      _ = u * u * ((4 : ZMod k) * a) := by ring
      _ = 0 := by rw [h4a, mul_zero]
  let Bot : Submodule R (ZMod k ⊕ ZMod k → R) :=
    Submodule.span R (Set.range fun i : ZMod k => M (Sum.inr i))
  have hBot_le : Bot ≤ C' := by
    rw [hC'_span, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨Sum.inr i, rfl⟩
  let fR : (ZMod k → R) →ₗ[R] (ZMod k ⊕ ZMod k → R) := {
    toFun := fun y => ∑ i : ZMod k, y i • M (Sum.inr i)
    map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
    map_smul' := fun r x => by simp [smul_smul, Finset.smul_sum]
  }
  have hfR_inr : ∀ (y : ZMod k → R) (j : ZMod k), fR y (Sum.inr j) = y j := by
    intro y j
    simp only [fR, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      hM_rr, ha_zero]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      have hne : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
      rw [ite_eq_right hne, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  have hfR_inj : Function.Injective fR := by
    intro y1 y2 hy
    funext j
    have h1 := congrFun hy (Sum.inr j)
    rwa [hfR_inr, hfR_inr] at h1
  have hfR_range : fR.range = Bot := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      simp only [fR, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hi; exact absurd (Finset.mem_univ _) hi
  have hcardBot : Nat.card ↥Bot = Nat.card R ^ k := by
    rw [← hfR_range]
    have e : (ZMod k → R) ≃ ↥fR.range := (LinearEquiv.ofInjective fR hfR_inj).toEquiv
    rw [← Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := ZMod k), ZMod.card]
  have hBot_eq : Bot = C' := by
    have hfin : Nat.card ↥C' ≤ Nat.card ↥Bot := by rw [hcardBot, hcardC']
    refine SetLike.coe_injective (Set.eq_of_subset_of_card_le hBot_le ?_)
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact hfin
  have hBot_dual : Bot = grDual Top := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, gr_mem_dual]
      intro z hz
      induction hz using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨i, rfl⟩ := hu
        simp only [dotProduct, Fintype.sum_sum_type, hM_ll, hM_lr, hM_rl, hM_rr, ha_zero]
        have s1 : (∑ t : ZMod k, (if t - i = 0 then (1 : R) else 0) * b (j - t)) = b (j - i) := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro t _ ht
            have hne : t - i ≠ 0 := sub_ne_zero.mpr ht
            rw [ite_eq_right hne, zero_mul]
          · intro hi; exact absurd (Finset.mem_univ _) hi
        have s2 : (∑ t : ZMod k, b (t - i) * (if t - j = 0 then (1 : R) else 0)) = b (j - i) := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro t _ ht
            have hne : t - j ≠ 0 := sub_ne_zero.mpr ht
            rw [ite_eq_right hne, mul_zero]
          · intro hj; exact absurd (Finset.mem_univ _) hj
        rw [s1, s2, CharTwo.add_self_eq_zero]
      | zero => simp
      | add u w _ _ ihu ihw => rw [add_dotProduct, ihu, ihw, add_zero]
      | smul r u _ ihu => rw [smul_dotProduct, ihu, smul_zero]
    · intro y hy
      rw [gr_mem_dual] at hy
      have hylin : ∀ i : ZMod k, y (Sum.inl i) = ∑ j : ZMod k, y (Sum.inr j) * b (j - i) := by
        intro i
        have hi := hy (M (Sum.inl i)) (Submodule.subset_span ⟨i, rfl⟩)
        simp only [dotProduct, Fintype.sum_sum_type, hM_ll, hM_lr, ha_zero] at hi
        have s1 : (∑ t : ZMod k, (if t - i = 0 then (1 : R) else 0) * y (Sum.inl t))
            = y (Sum.inl i) := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro t _ ht
            have hne : t - i ≠ 0 := sub_ne_zero.mpr ht
            rw [ite_eq_right hne, zero_mul]
          · intro hi'; exact absurd (Finset.mem_univ _) hi'
        rw [s1] at hi
        have hEq := (CharTwo.add_eq_zero (R := R)).mp hi
        rw [hEq]
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hy_eq : y = ∑ j : ZMod k, y (Sum.inr j) • M (Sum.inr j) := by
        funext p
        cases p with
        | inl i =>
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hM_rl]
          exact hylin i
        | inr i =>
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hM_rr, ha_zero]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj
            have hne : i - j ≠ 0 := sub_ne_zero.mpr (Ne.symm hj)
            rw [ite_eq_right hne, mul_zero]
          · intro hi'; exact absurd (Finset.mem_univ _) hi'
      rw [hy_eq]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [← grSelfDual_iff_reindex (R := R) eC (grCode v)]
  show C' = grDual C'
  rw [← hTop_eq, ← hBot_dual, hBot_eq, hTop_eq]


/-! ## Proof of Corollary 4.4 -/

def grAll1 (p : Bool → Bool) : Bool := p false && p true

theorem grAll1_spec (p : Bool → Bool) (h : grAll1 p = true) (b : Bool) : p b = true := by
  cases b
  · exact (Bool.and_eq_true _ _ |>.mp h).1
  · exact (Bool.and_eq_true _ _ |>.mp h).2

def grAll9 (p : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  grAll1 fun a0 => grAll1 fun a1 => grAll1 fun a2 => grAll1 fun a3 =>
  grAll1 fun a4 => grAll1 fun a5 => grAll1 fun a6 => grAll1 fun a7 =>
  grAll1 fun a8 => p a0 a1 a2 a3 a4 a5 a6 a7 a8

theorem grAll9_spec (p : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool)
    (h : grAll9 p = true) (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) :
    p b0 b1 b2 b3 b4 b5 b6 b7 b8 = true :=
  grAll1_spec _ (grAll1_spec _ (grAll1_spec _ (grAll1_spec _
    (grAll1_spec _ (grAll1_spec _ (grAll1_spec _ (grAll1_spec _
      (grAll1_spec _ h b0) b1) b2) b3) b4) b5) b6) b7) b8

def grGet9 (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : Fin 9 → Bool
  | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3
  | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5 | ⟨6, _⟩ => b6 | ⟨7, _⟩ => b7 | ⟨8, _⟩ => b8

theorem grGet9_eq (f : Fin 9 → Bool) :
    grGet9 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) = f := by
  funext i
  fin_cases i <;> rfl

def grXor9 (f : Fin 9 → Bool) : Bool :=
  xor (f 0) (xor (f 1) (xor (f 2) (xor (f 3) (xor (f 4) (xor (f 5) (xor (f 6) (xor (f 7) (f 8))))))))

def grOrtho9B (f : Fin 9 → Bool) : Bool :=
  grXor9 f &&
  !(grXor9 fun u => f u && f (u + 1)) &&
  !(grXor9 fun u => f u && f (u + 2)) &&
  !(grXor9 fun u => f u && f (u + 3)) &&
  !(grXor9 fun u => f u && f (u + 4))

def grR0 : Fin 9 → Bool
  | ⟨0, _⟩ => true | ⟨1, _⟩ => true | ⟨3, _⟩ => true | ⟨4, _⟩ => true | ⟨6, _⟩ => true | _ => false

def grIsWt1 (f : Fin 9 → Bool) : Bool :=
  (List.finRange 9).any fun s => (List.finRange 9).all fun u => f u == (u == s)

def grIsR0Orb (f : Fin 9 → Bool) : Bool :=
  (List.finRange 9).any fun s =>
    ((List.finRange 9).all fun u => f (u + s) == grR0 u) ||
    ((List.finRange 9).all fun u => f (s - u) == grR0 u)

def grPred9B (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : Bool :=
  let f := grGet9 b0 b1 b2 b3 b4 b5 b6 b7 b8
  !grOrtho9B f || grIsWt1 f || grIsR0Orb f

theorem grCheck9B_ok : grAll9 grPred9B = true := by decide

def grC18Of (q : Fin 9 → Bool) (i : Fin 18) : Bool :=
  let u : Fin 9 := ⟨i.val % 9, Nat.mod_lt _ (by decide)⟩
  if i.val < 9 then q u else xor (q u) (grR0 u)

def grXor18 (f : Fin 18 → Bool) : Bool :=
  xor (f 0) (xor (f 1) (xor (f 2) (xor (f 3) (xor (f 4) (xor (f 5)
    (xor (f 6) (xor (f 7) (xor (f 8) (xor (f 9) (xor (f 10) (xor (f 11)
      (xor (f 12) (xor (f 13) (xor (f 14) (xor (f 15) (xor (f 16) (f 17)))))))))))))))))

def grOrtho18B (q : Fin 9 → Bool) : Bool :=
  let g := grC18Of q
  !(grXor18 fun u => g u && g (u + 1)) &&
  !(grXor18 fun u => g u && g (u + 2)) &&
  !(grXor18 fun u => g u && g (u + 3)) &&
  !(grXor18 fun u => g u && g (u + 4)) &&
  !(grXor18 fun u => g u && g (u + 5)) &&
  !(grXor18 fun u => g u && g (u + 6)) &&
  !(grXor18 fun u => g u && g (u + 7)) &&
  !(grXor18 fun u => g u && g (u + 8)) &&
  !(grXor18 fun u => g u && g (u + 9))

def grWt18B (f : Fin 18 → Bool) : ℕ :=
  (if f 0 then 1 else 0) + (if f 1 then 1 else 0) + (if f 2 then 1 else 0) +
  (if f 3 then 1 else 0) + (if f 4 then 1 else 0) + (if f 5 then 1 else 0) +
  (if f 6 then 1 else 0) + (if f 7 then 1 else 0) + (if f 8 then 1 else 0) +
  (if f 9 then 1 else 0) + (if f 10 then 1 else 0) + (if f 11 then 1 else 0) +
  (if f 12 then 1 else 0) + (if f 13 then 1 else 0) + (if f 14 then 1 else 0) +
  (if f 15 then 1 else 0) + (if f 16 then 1 else 0) + (if f 17 then 1 else 0)

def grWitList18 : List (List (Fin 18)) :=
  [[0], [0, 6], [0, 6, 12], [0, 2, 7], [0, 2, 15], [0, 1, 8], [0, 3, 11], [0, 1, 5], [0, 1, 4]]

def grPred18B (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : Bool :=
  let q := grGet9 b0 b1 b2 b3 b4 b5 b6 b7 b8
  let g := grC18Of q
  !grOrtho18B q ||
  grWitList18.any fun ws =>
    ws.length + grWt18B (fun j => ws.foldl (fun acc u => xor acc (g (u + j))) false) ≤ 6

theorem grCheck18B_ok : grAll9 grPred18B = true := by decide

def grZ2B (x : ZMod 2) : Bool := decide (x = 1)

theorem grZ2B_zero : grZ2B 0 = false := by decide
theorem grZ2B_one : grZ2B 1 = true := by decide
theorem grZ2B_add (x y : ZMod 2) : grZ2B (x + y) = xor (grZ2B x) (grZ2B y) := by
  fin_cases x <;> fin_cases y <;> decide
theorem grZ2B_mul (x y : ZMod 2) : grZ2B (x * y) = (grZ2B x && grZ2B y) := by
  fin_cases x <;> fin_cases y <;> decide
theorem grZ2B_eq_true_iff (x : ZMod 2) : grZ2B x = true ↔ x ≠ 0 := by
  revert x; decide

theorem grZ2_mul_self (x : ZMod 2) : x * x = x := by
  revert x; decide

theorem grZ2B_sum9 (f : Fin 9 → ZMod 2) :
    grZ2B (∑ u : Fin 9, f u) = grXor9 (fun u => grZ2B (f u)) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, grZ2B_add, grXor9]
  rfl

theorem grZ2B_sum18 (f : Fin 18 → ZMod 2) :
    grZ2B (∑ u : Fin 18, f u) = grXor18 (fun u => grZ2B (f u)) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, grZ2B_add, grXor18]
  rfl

theorem grWt18B_eq_card (f : Fin 18 → Bool) :
    (Finset.univ.filter fun j : Fin 18 => f j = true).card = grWt18B f := by
  rw [Finset.card_filter]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, grWt18B]
  change (if f 0 then 1 else 0) + ((if f 1 then 1 else 0) + ((if f 2 then 1 else 0) +
    ((if f 3 then 1 else 0) + ((if f 4 then 1 else 0) + ((if f 5 then 1 else 0) +
    ((if f 6 then 1 else 0) + ((if f 7 then 1 else 0) + ((if f 8 then 1 else 0) +
    ((if f 9 then 1 else 0) + ((if f 10 then 1 else 0) + ((if f 11 then 1 else 0) +
    ((if f 12 then 1 else 0) + ((if f 13 then 1 else 0) + ((if f 14 then 1 else 0) +
    ((if f 15 then 1 else 0) + ((if f 16 then 1 else 0) + (if f 17 then 1 else 0))))))))))))))))) = _
  ring

theorem grZ2B_foldl_xor (ws : List (Fin 18)) (f : Fin 18 → ZMod 2) (init : ZMod 2) :
    grZ2B (ws.foldl (fun acc u => acc + f u) init)
      = ws.foldl (fun acc u => xor acc (grZ2B (f u))) (grZ2B init) := by
  induction ws generalizing init with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.foldl_cons]
    rw [ih, grZ2B_add]

theorem grSum_filter_eq_foldl (ws : List (Fin 18)) (hnd : ws.Nodup) (f : Fin 18 → ZMod 2) :
    (∑ u : Fin 18, (if u ∈ ws then (1 : ZMod 2) else 0) * f u)
      = ws.foldl (fun acc u => acc + f u) 0 := by
  have h1 : (∑ u : Fin 18, (if u ∈ ws then (1 : ZMod 2) else 0) * f u)
      = ∑ u ∈ ws.toFinset, f u := by
    have hfilt : ws.toFinset = Finset.univ.filter (fun u : Fin 18 => u ∈ ws) := by
      ext u; simp
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ ws
    · simp [hu]
    · simp [hu]
  rw [h1, List.sum_toFinset _ hnd]
  have hfold : ∀ (l : List (Fin 18)) (acc : ZMod 2),
      l.foldl (fun a u => a + f u) acc = acc + (l.map f).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, add_assoc]
  rw [hfold ws 0, zero_add]

def grEmb18L (u : Fin 18) : ZMod 36 := (u.val : ZMod 36)
def grEmb18R (u : Fin 18) : ZMod 36 := ((u.val + 18 : ℕ) : ZMod 36)

def grEquiv36 : (Fin 18 ⊕ Fin 18) ≃ ZMod 36 where
  toFun
    | Sum.inl u => grEmb18L u
    | Sum.inr u => grEmb18R u
  invFun j :=
    if h : j.val < 18 then Sum.inl ⟨j.val, h⟩
    else Sum.inr ⟨j.val - 18, by have := ZMod.val_lt j; omega⟩
  left_inv p := by
    cases p with
    | inl u =>
      have hu : u.val < 18 := u.isLt
      have hv : (grEmb18L u).val = u.val := ZMod.val_natCast_of_lt (by omega)
      dsimp only
      rw [dite_eq_left (by omega)]
      congr 1; ext; exact hv
    | inr u =>
      have hu : u.val < 18 := u.isLt
      have hv : (grEmb18R u).val = u.val + 18 := ZMod.val_natCast_of_lt (by omega)
      dsimp only
      rw [dite_eq_right (by omega)]
      congr 1; ext; dsimp only; omega
  right_inv j := by
    have hj : j.val < 36 := ZMod.val_lt j
    by_cases h : j.val < 18
    · dsimp only
      rw [dite_eq_left h]
      simp only [grEmb18L, ZMod.natCast_zmod_val]
    · dsimp only
      rw [dite_eq_right h]
      simp only [grEmb18R]
      have hsub : j.val - 18 + 18 = j.val := by omega
      rw [hsub, ZMod.natCast_zmod_val]

def grEmb9L (u : Fin 9) : Fin 18 := ⟨u.val, by omega⟩
def grEmb9R (u : Fin 9) : Fin 18 := ⟨u.val + 9, by omega⟩

def grEquiv18 : (Fin 9 ⊕ Fin 9) ≃ Fin 18 where
  toFun
    | Sum.inl u => grEmb9L u
    | Sum.inr u => grEmb9R u
  invFun j :=
    if h : j.val < 9 then Sum.inl ⟨j.val, h⟩
    else Sum.inr ⟨j.val - 9, by omega⟩
  left_inv p := by
    cases p with
    | inl u =>
      dsimp only [grEmb9L]
      rw [dite_eq_left u.isLt]
    | inr u =>
      dsimp only [grEmb9R]
      rw [dite_eq_right (by omega)]
      simp only [Nat.add_sub_cancel]
  right_inv j := by
    by_cases h : j.val < 9
    · dsimp only
      rw [dite_eq_left h]
      rfl
    · dsimp only
      rw [dite_eq_right h]
      ext; dsimp only [grEmb9R]; omega

theorem gr_fold18_shift (c : ZMod 36 → ZMod 2) (u d : Fin 18) :
    c (grEmb18L (u + d)) + c (grEmb18R (u + d))
      = c (grEmb18L u + grEmb18L d) + c (grEmb18R u + grEmb18L d) := by
  have hu := u.isLt
  have hd := d.isLt
  have hadd : (u + d).val = (u.val + d.val) % 18 := rfl
  by_cases hlt : u.val + d.val < 18
  · have hmod : (u + d).val = u.val + d.val := by rw [hadd]; exact Nat.mod_eq_of_lt hlt
    have h1 : grEmb18L (u + d) = grEmb18L u + grEmb18L d := by
      simp only [grEmb18L, hmod, Nat.cast_add]
    have h2 : grEmb18R (u + d) = grEmb18R u + grEmb18L d := by
      simp only [grEmb18R, grEmb18L, hmod, Nat.cast_add]
      ring
    rw [h1, h2]
  · have hmod : (u + d).val = u.val + d.val - 18 := by rw [hadd]; omega
    have h1 : grEmb18L (u + d) = grEmb18R u + grEmb18L d := by
      simp only [grEmb18L, grEmb18R, hmod]
      have h36 : ((u.val + d.val - 18 : ℕ) : ZMod 36) + (36 : ZMod 36)
          = ((u.val + 18 : ℕ) : ZMod 36) + (d.val : ZMod 36) := by
        have hn : (u.val + d.val - 18) + 36 = (u.val + 18) + d.val := by omega
        have hc := congrArg (Nat.cast (R := ZMod 36)) hn
        simpa [Nat.cast_add] using hc
      have h0 : (36 : ZMod 36) = 0 := by decide
      rw [h0, add_zero] at h36
      exact h36
    have h2 : grEmb18R (u + d) = grEmb18L u + grEmb18L d := by
      simp only [grEmb18R, grEmb18L, hmod]
      have hn : (u.val + d.val - 18) + 18 = u.val + d.val := by omega
      have hc := congrArg (Nat.cast (R := ZMod 36)) hn
      simpa [Nat.cast_add] using hc
    rw [h1, h2, add_comm]

theorem gr_fold18_shift_R (c : ZMod 36 → ZMod 2) (u d : Fin 18) :
    c (grEmb18L (u + d)) + c (grEmb18R (u + d))
      = c (grEmb18L u + grEmb18R d) + c (grEmb18R u + grEmb18R d) := by
  rw [gr_fold18_shift]
  have h1 : grEmb18L u + grEmb18R d = grEmb18R u + grEmb18L d := by
    simp only [grEmb18L, grEmb18R, Nat.cast_add]; ring
  have h2 : grEmb18R u + grEmb18R d = grEmb18L u + grEmb18L d := by
    simp only [grEmb18L, grEmb18R, Nat.cast_add]
    have h36 : (18 : ZMod 36) + 18 = 0 := by decide
    calc (u.val : ZMod 36) + 18 + ((d.val : ZMod 36) + 18)
        = (u.val : ZMod 36) + (d.val : ZMod 36) + ((18 : ZMod 36) + 18) := by ring
      _ = (u.val : ZMod 36) + (d.val : ZMod 36) := by rw [h36, add_zero]
  rw [h1, h2, add_comm]

theorem gr_fold9_shift (g : Fin 18 → ZMod 2) (u d : Fin 9) :
    g (grEmb9L (u + d)) + g (grEmb9R (u + d))
      = g (grEmb9L u + grEmb9L d) + g (grEmb9R u + grEmb9L d) := by
  have hu := u.isLt
  have hd := d.isLt
  have hadd9 : (u + d).val = (u.val + d.val) % 9 := rfl
  by_cases hlt : u.val + d.val < 9
  · have h1 : grEmb9L (u + d) = grEmb9L u + grEmb9L d := by
      ext; change (u.val + d.val) % 9 = (u.val + d.val) % 18; omega
    have h2 : grEmb9R (u + d) = grEmb9R u + grEmb9L d := by
      ext; change (u.val + d.val) % 9 + 9 = (u.val + 9 + d.val) % 18; omega
    rw [h1, h2]
  · have h1 : grEmb9L (u + d) = grEmb9R u + grEmb9L d := by
      ext; change (u.val + d.val) % 9 = (u.val + 9 + d.val) % 18; omega
    have h2 : grEmb9R (u + d) = grEmb9L u + grEmb9L d := by
      ext; change (u.val + d.val) % 9 + 9 = (u.val + d.val) % 18; omega
    rw [h1, h2, add_comm]

theorem gr_c18_no_min8 (g : Fin 18 → ZMod 2)
    (hortho : ∀ d : Fin 18, (∑ u : Fin 18, g u * g (u + d)) = if d = 0 then 1 else 0)
    (hr0 : ∀ u : Fin 9, grZ2B (g (grEmb9L u) + g (grEmb9R u)) = grR0 u)
    (hmin : ∀ a : Fin 18 → ZMod 2, a ≠ 0 →
      8 ≤ (Finset.univ.filter fun u : Fin 18 => a u ≠ 0).card +
          (Finset.univ.filter fun j : Fin 18 => (∑ u : Fin 18, a u * g (u + j)) ≠ 0).card) :
    False := by
  let q : Fin 9 → Bool := fun u => grZ2B (g (grEmb9L u))
  have hg_eq : ∀ i : Fin 18, grZ2B (g i) = grC18Of q i := by
    intro i
    dsimp only [grC18Of, q]
    by_cases h : i.val < 9
    · rw [ite_eq_left h]
      congr 1
      have hi : i = grEmb9L ⟨i.val % 9, Nat.mod_lt _ (by decide)⟩ := by
        ext; dsimp only [grEmb9L]; omega
      rw [← hi]
    · rw [ite_eq_right h]
      let u : Fin 9 := ⟨i.val % 9, Nat.mod_lt _ (by decide)⟩
      change grZ2B (g i) = xor (grZ2B (g (grEmb9L u))) (grR0 u)
      have hi : i = grEmb9R u := by ext; dsimp only [grEmb9R, u]; omega
      have hru := hr0 u
      rw [grZ2B_add] at hru
      rw [hi, ← hru]
      cases grZ2B (g (grEmb9L u)) <;> cases grZ2B (g (grEmb9R u)) <;> rfl
  have hortho18 : grOrtho18B q = true := by
    have hd : ∀ d : Fin 18, d ≠ 0 → (grXor18 fun u => grC18Of q u && grC18Of q (u + d)) = false := by
      intro d hd0
      have h1 := hortho d
      rw [ite_eq_right hd0] at h1
      have h2 := congrArg grZ2B h1
      rw [grZ2B_zero, grZ2B_sum18] at h2
      have hfun : (fun u : Fin 18 => grZ2B (g u * g (u + d)))
          = (fun u : Fin 18 => grC18Of q u && grC18Of q (u + d)) := by
        funext u
        rw [grZ2B_mul, hg_eq, hg_eq]
      rwa [hfun] at h2
    simp only [grOrtho18B, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hd 1 (by decide), hd 2 (by decide)⟩, hd 3 (by decide)⟩, hd 4 (by decide)⟩,
      hd 5 (by decide)⟩, hd 6 (by decide)⟩, hd 7 (by decide)⟩, hd 8 (by decide)⟩, hd 9 (by decide)⟩
  have hpred := grAll9_spec grPred18B grCheck18B_ok
    (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) (q 8)
  rw [grPred18B, grGet9_eq q, hortho18] at hpred
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at hpred
  obtain ⟨ws, hws_mem, hws_le⟩ := hpred
  have hws_props : ws ≠ [] ∧ ws.Nodup := by
    have hall : ∀ l ∈ grWitList18, l ≠ [] ∧ l.Nodup := by decide
    exact hall ws hws_mem
  let a : Fin 18 → ZMod 2 := fun u => if u ∈ ws then 1 else 0
  have ha_ne : a ≠ 0 := by
    obtain ⟨u0, tl, hcons⟩ := List.exists_cons_of_ne_nil hws_props.1
    intro h0
    have hu0 : a u0 = 0 := congrFun h0 u0
    have hmem : u0 ∈ ws := by rw [hcons]; simp
    simp [a, hmem] at hu0
  have hwt_a : (Finset.univ.filter fun u : Fin 18 => a u ≠ 0).card = ws.length := by
    have hset : Finset.univ.filter (fun u : Fin 18 => a u ≠ 0) = ws.toFinset := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, a]
      by_cases hu : u ∈ ws
      · simp [hu]
      · simp [hu]
    rw [hset, List.toFinset_card_of_nodup hws_props.2]
  have hwt_b : (Finset.univ.filter fun j : Fin 18 => (∑ u : Fin 18, a u * g (u + j)) ≠ 0).card
      = grWt18B (fun j => ws.foldl (fun acc u => xor acc (grC18Of q (u + j))) false) := by
    rw [← grWt18B_eq_card]
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← grZ2B_eq_true_iff, grSum_filter_eq_foldl ws hws_props.2 (fun u => g (u + j)),
      grZ2B_foldl_xor, grZ2B_zero]
    have hfl : ws.foldl (fun acc u => xor acc (grZ2B (g (u + j)))) false
        = ws.foldl (fun acc u => xor acc (grC18Of q (u + j))) false := by
      have hfn : (fun acc u => xor acc (grZ2B (g (u + j))))
          = (fun acc u => xor acc (grC18Of q (u + j))) := by
        funext acc u; rw [hg_eq]
      rw [hfn]
    rw [hfl]
  have h8 := hmin a ha_ne
  rw [hwt_a, hwt_b] at h8
  omega

theorem gr_fold9_sub (c18 : Fin 18 → ZMod 2) (s u : Fin 9) :
    c18 (grEmb9L s - grEmb9L u) + c18 (grEmb9L s - grEmb9R u)
      = c18 (grEmb9L (s - u)) + c18 (grEmb9R (s - u)) := by
  have h : (grEmb9L s - grEmb9L u = grEmb9L (s - u) ∧ grEmb9L s - grEmb9R u = grEmb9R (s - u)) ∨
      (grEmb9L s - grEmb9L u = grEmb9R (s - u) ∧ grEmb9L s - grEmb9R u = grEmb9L (s - u)) := by
    revert s u; decide
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, add_comm]
theorem gr_c18_to_r9 (c18 : Fin 18 → ZMod 2)
    (hc18_ortho : ∀ d : Fin 18, (∑ u : Fin 18, c18 u * c18 (u + d)) = if d = 0 then 1 else 0) :
    ∀ d : Fin 9, (∑ u : Fin 9, (c18 (grEmb9L u) + c18 (grEmb9R u)) *
      (c18 (grEmb9L (u + d)) + c18 (grEmb9R (u + d)))) = if d = 0 then 1 else 0 := by
  intro d
  have hexp : ∀ u : Fin 9,
      (c18 (grEmb9L u) + c18 (grEmb9R u)) * (c18 (grEmb9L (u + d)) + c18 (grEmb9R (u + d)))
      = (c18 (grEmb9L u) * c18 (grEmb9L u + grEmb9L d) +
         c18 (grEmb9R u) * c18 (grEmb9R u + grEmb9L d)) +
        (c18 (grEmb9L u) * c18 (grEmb9L u + grEmb9R d) +
         c18 (grEmb9R u) * c18 (grEmb9R u + grEmb9R d)) := by
    intro u
    rw [gr_fold9_shift c18 u d]
    have h1 : grEmb9L u + grEmb9R d = grEmb9R u + grEmb9L d := by
      ext; change (u.val + (d.val + 9)) % 18 = ((u.val + 9) + d.val) % 18; ring_nf
    have h2 : grEmb9R u + grEmb9R d = grEmb9L u + grEmb9L d := by
      ext; change ((u.val + 9) + (d.val + 9)) % 18 = (u.val + d.val) % 18; omega
    rw [h1, h2]
    ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsum1 : (∑ u : Fin 9, c18 (grEmb9L u) * c18 (grEmb9L u + grEmb9L d)) +
      (∑ u : Fin 9, c18 (grEmb9R u) * c18 (grEmb9R u + grEmb9L d))
      = ∑ j : Fin 18, c18 j * c18 (j + grEmb9L d) := by
    rw [← Fintype.sum_equiv grEquiv18 _ _ (fun _ => rfl), Fintype.sum_sum_type]
    rfl
  have hsum2 : (∑ u : Fin 9, c18 (grEmb9L u) * c18 (grEmb9L u + grEmb9R d)) +
      (∑ u : Fin 9, c18 (grEmb9R u) * c18 (grEmb9R u + grEmb9R d))
      = ∑ j : Fin 18, c18 j * c18 (j + grEmb9R d) := by
    rw [← Fintype.sum_equiv grEquiv18 _ _ (fun _ => rfl), Fintype.sum_sum_type]
    rfl
  rw [hsum1, hsum2, hc18_ortho (grEmb9L d), hc18_ortho (grEmb9R d)]
  have hRne : grEmb9R d ≠ 0 := by
    intro h; have hv := congrArg Fin.val h; dsimp only [grEmb9R] at hv; omega
  rw [ite_eq_right hRne, add_zero]
  have hL0 : grEmb9L d = 0 ↔ d = 0 := by
    constructor
    · intro h; have hv := congrArg Fin.val h; exact Fin.ext hv
    · intro h; subst h; rfl
  by_cases hd0 : d = 0
  · rw [ite_eq_left (hL0.mpr hd0), ite_eq_left hd0]
  · rw [ite_eq_right (mt hL0.mp hd0), ite_eq_right hd0]

theorem gr_c18_wt1_false (c18 : Fin 18 → ZMod 2) (s : Fin 9)
    (hs : ∀ u : Fin 9, grZ2B (c18 (grEmb9L u) + c18 (grEmb9R u)) = (u == s))
    (hc18_min : ∀ a : Fin 18 → ZMod 2, a ≠ 0 →
      8 ≤ (Finset.univ.filter fun u : Fin 18 => a u ≠ 0).card +
          (Finset.univ.filter fun j : Fin 18 => (∑ u : Fin 18, a u * c18 (u + j)) ≠ 0).card) :
    False := by
  let a : Fin 18 → ZMod 2 := fun u => if u = 0 ∨ u = 9 then 1 else 0
  have ha_ne : a ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [a] at this
  have hwt_a : (Finset.univ.filter fun u : Fin 18 => a u ≠ 0).card = 2 := by
    have hset : Finset.univ.filter (fun u : Fin 18 => a u ≠ 0) = {0, 9} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, a]
      by_cases h : u = 0 ∨ u = 9 <;> simp [h]
    rw [hset]; decide
  have hsum_j : ∀ j : Fin 18, (∑ u : Fin 18, a u * c18 (u + j))
      = c18 (grEmb9L ⟨j.val % 9, Nat.mod_lt _ (by decide)⟩) +
        c18 (grEmb9R ⟨j.val % 9, Nat.mod_lt _ (by decide)⟩) := by
    intro j
    have hpair : (∑ u : Fin 18, a u * c18 (u + j)) = c18 j + c18 (9 + j) := by
      have hsub : (∑ u : Fin 18, a u * c18 (u + j))
          = ∑ u ∈ ({(0 : Fin 18), (9 : Fin 18)} : Finset (Fin 18)), a u * c18 (u + j) := by
        refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
        intro u _ hu
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        simp [a, hu.1, hu.2]
      rw [hsub, Finset.sum_pair (by decide)]
      simp [a]
    rw [hpair]
    by_cases hlt : j.val < 9
    · have h1 : grEmb9L ⟨j.val % 9, Nat.mod_lt _ (by decide)⟩ = j := by
        ext; dsimp only [grEmb9L]; omega
      have h2 : grEmb9R ⟨j.val % 9, Nat.mod_lt _ (by decide)⟩ = 9 + j := by
        ext; change j.val % 9 + 9 = (9 + j.val) % 18; omega
      rw [h1, h2]
    · have h1 : grEmb9L ⟨j.val % 9, Nat.mod_lt _ (by decide)⟩ = 9 + j := by
        ext; change j.val % 9 = (9 + j.val) % 18; omega
      have h2 : grEmb9R ⟨j.val % 9, Nat.mod_lt _ (by decide)⟩ = j := by
        ext; dsimp only [grEmb9R]; omega
      rw [h1, h2, add_comm]
  have hwt_b : (Finset.univ.filter fun j : Fin 18 =>
      (∑ u : Fin 18, a u * c18 (u + j)) ≠ 0).card = 2 := by
    have hset : Finset.univ.filter (fun j : Fin 18 => (∑ u : Fin 18, a u * c18 (u + j)) ≠ 0)
        = {grEmb9L s, grEmb9R s} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hsum_j, ← grZ2B_eq_true_iff]
      rw [hs ⟨j.val % 9, Nat.mod_lt _ (by decide)⟩, beq_iff_eq]
      constructor
      · intro heq
        have hv := congrArg Fin.val heq
        dsimp only at hv
        by_cases hlt : j.val < 9
        · left; ext; dsimp only [grEmb9L]; omega
        · right; ext; dsimp only [grEmb9R]; omega
      · rintro (rfl | rfl)
        · ext; dsimp only [grEmb9L]; exact Nat.mod_eq_of_lt s.isLt
        · ext; dsimp only [grEmb9R]; omega
    rw [hset, Finset.card_pair]
    intro h; have hv := congrArg Fin.val h; dsimp only [grEmb9L, grEmb9R] at hv; omega
  have h8 := hc18_min a ha_ne
  rw [hwt_a, hwt_b] at h8
  omega

theorem gr_c18_rev_false (c18 : Fin 18 → ZMod 2) (s : Fin 9)
    (hc18_ortho : ∀ d : Fin 18, (∑ u : Fin 18, c18 u * c18 (u + d)) = if d = 0 then 1 else 0)
    (hc18_min : ∀ a : Fin 18 → ZMod 2, a ≠ 0 →
      8 ≤ (Finset.univ.filter fun u : Fin 18 => a u ≠ 0).card +
          (Finset.univ.filter fun j : Fin 18 => (∑ u : Fin 18, a u * c18 (u + j)) ≠ 0).card)
    (hs_rev : ∀ u : Fin 9, grZ2B (c18 (grEmb9L (s - u)) + c18 (grEmb9R (s - u))) = grR0 u) :
    False := by
  let s18 : Fin 18 := grEmb9L s
  let g : Fin 18 → ZMod 2 := fun i => c18 (s18 - i)
  refine gr_c18_no_min8 g ?_ ?_ ?_
  · intro d
    have h1 := hc18_ortho (-d)
    have hd0 : (-d = (0 : Fin 18)) ↔ d = 0 := neg_eq_zero
    have h1' : (∑ u : Fin 18, c18 u * c18 (u + (-d))) = if d = 0 then 1 else 0 := by
      rw [h1]
      by_cases hd : d = 0
      · rw [ite_eq_left (hd0.mpr hd), ite_eq_left hd]
      · rw [ite_eq_right (mt hd0.mp hd), ite_eq_right hd]
    rw [← h1']
    refine Fintype.sum_equiv (Equiv.subLeft s18) _ _ fun u => ?_
    change c18 (s18 - u) * c18 (s18 - (u + d)) = c18 (s18 - u) * c18 (s18 - u + -d)
    rw [sub_add_eq_sub_sub, sub_eq_add_neg (s18 - u) d]
  · intro u
    rw [← hs_rev u]
    dsimp only [g, s18]
    rw [gr_fold9_sub c18 s u]
  · intro a ha
    let a' : Fin 18 → ZMod 2 := fun u => a (-u)
    have ha'_ne : a' ≠ 0 := by
      intro h0
      apply ha
      funext u
      have := congrFun h0 (-u)
      simpa [a'] using this
    have h8 := hc18_min a' ha'_ne
    have hwt_a : (Finset.univ.filter fun u : Fin 18 => a u ≠ 0).card
        = (Finset.univ.filter fun u : Fin 18 => a' u ≠ 0).card := by
      refine Finset.card_bij (fun u _ => -u) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, a', neg_neg] at hu ⊢
        exact hu
      · intro _ _ _ _ heq; exact neg_injective heq
      · intro u hu
        refine ⟨-u, ?_, neg_neg u⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, a'] at hu ⊢
        exact hu
    have hwt_b : (Finset.univ.filter fun j : Fin 18 => (∑ u : Fin 18, a u * g (u + j)) ≠ 0).card
        = (Finset.univ.filter fun j : Fin 18 => (∑ u : Fin 18, a' u * c18 (u + j)) ≠ 0).card := by
      refine Finset.card_bij (fun j _ => s18 - j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g] at hj ⊢
        have heq : (∑ u : Fin 18, a u * c18 (s18 - (u + j)))
            = ∑ u : Fin 18, a' u * c18 (u + (s18 - j)) := by
          refine Fintype.sum_equiv (Equiv.neg (Fin 18)) _ _ fun u => ?_
          change a u * c18 (s18 - (u + j)) = a (-(-u)) * c18 (-u + (s18 - j))
          rw [neg_neg]
          congr 2
          abel
        rwa [← heq]
      · intro j1 _ j2 _ heq
        have := congrArg (fun x => s18 - x) heq
        simpa [sub_sub_cancel] using this
      · intro j hj
        refine ⟨s18 - j, ?_, sub_sub_cancel s18 j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g] at hj ⊢
        have heq : (∑ u : Fin 18, a u * c18 (s18 - (u + (s18 - j))))
            = ∑ u : Fin 18, a' u * c18 (u + j) := by
          refine Fintype.sum_equiv (Equiv.neg (Fin 18)) _ _ fun u => ?_
          change a u * c18 (s18 - (u + (s18 - j))) = a (-(-u)) * c18 (-u + j)
          rw [neg_neg]
          congr 2
          abel
        rwa [heq]
    rwa [hwt_a, hwt_b]
theorem gr_c18_false (c18 : Fin 18 → ZMod 2)
    (hc18_ortho : ∀ d : Fin 18, (∑ u : Fin 18, c18 u * c18 (u + d)) = if d = 0 then 1 else 0)
    (hc18_min : ∀ a : Fin 18 → ZMod 2, a ≠ 0 →
      8 ≤ (Finset.univ.filter fun u : Fin 18 => a u ≠ 0).card +
          (Finset.univ.filter fun j : Fin 18 => (∑ u : Fin 18, a u * c18 (u + j)) ≠ 0).card) :
    False := by
  let r : Fin 9 → ZMod 2 := fun u => c18 (grEmb9L u) + c18 (grEmb9R u)
  have hr_ortho : ∀ d : Fin 9, (∑ u : Fin 9, r u * r (u + d)) = if d = 0 then 1 else 0 :=
    gr_c18_to_r9 c18 hc18_ortho
  let rB : Fin 9 → Bool := fun u => grZ2B (r u)
  have hortho9 : grOrtho9B rB = true := by
    have h0 : grXor9 rB = true := by
      have h1 := hr_ortho 0
      rw [ite_eq_left rfl] at h1
      simp only [add_zero, grZ2_mul_self] at h1
      have h2 := congrArg grZ2B h1
      rwa [grZ2B_one, grZ2B_sum9] at h2
    have hd : ∀ d : Fin 9, d ≠ 0 → (grXor9 fun u => rB u && rB (u + d)) = false := by
      intro d hd0
      have h1 := hr_ortho d
      rw [ite_eq_right hd0] at h1
      have h2 := congrArg grZ2B h1
      rw [grZ2B_zero, grZ2B_sum9] at h2
      have hfn : (fun u : Fin 9 => grZ2B (r u * r (u + d)))
          = (fun u : Fin 9 => rB u && rB (u + d)) := by
        funext u; exact grZ2B_mul _ _
      rwa [hfn] at h2
    simp only [grOrtho9B, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨⟨⟨⟨h0, hd 1 (by decide)⟩, hd 2 (by decide)⟩, hd 3 (by decide)⟩, hd 4 (by decide)⟩
  have hpred9 := grAll9_spec grPred9B grCheck9B_ok
    (rB 0) (rB 1) (rB 2) (rB 3) (rB 4) (rB 5) (rB 6) (rB 7) (rB 8)
  rw [grPred9B, grGet9_eq rB, hortho9] at hpred9
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at hpred9
  rcases hpred9 with hwt1 | horb
  · simp only [grIsWt1, List.any_eq_true, List.all_eq_true, beq_iff_eq] at hwt1
    obtain ⟨s, _, hs⟩ := hwt1
    exact gr_c18_wt1_false c18 s (fun u => hs u (List.mem_finRange u)) hc18_min
  · simp only [grIsR0Orb, List.any_eq_true, Bool.or_eq_true, List.all_eq_true, beq_iff_eq] at horb
    obtain ⟨s, _, hs_fwd | hs_rev⟩ := horb
    · let s18 : Fin 18 := grEmb9L s
      let g : Fin 18 → ZMod 2 := fun i => c18 (i + s18)
      refine gr_c18_no_min8 g ?_ ?_ ?_
      · intro d
        have h1 := hc18_ortho d
        rw [← h1]
        refine Fintype.sum_equiv (Equiv.addRight s18) _ _ fun u => ?_
        change c18 (u + s18) * c18 (u + d + s18) = c18 (u + s18) * c18 (u + s18 + d)
        rw [add_right_comm u d s18]
      · intro u
        have h1 := hs_fwd u (List.mem_finRange u)
        rw [← h1]
        dsimp only [rB, r, g, s18]
        congr 1
        exact (gr_fold9_shift c18 u s).symm
      · intro a ha
        have h8 := hc18_min a ha
        have hcard_eq : (Finset.univ.filter fun j : Fin 18 => (∑ u : Fin 18, a u * g (u + j)) ≠ 0).card
            = (Finset.univ.filter fun j : Fin 18 => (∑ u : Fin 18, a u * c18 (u + j)) ≠ 0).card := by
          refine Finset.card_bij (fun j _ => j + s18) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, g] at hj ⊢
            simpa [add_assoc] using hj
          · intro _ _ _ _ heq; exact add_right_cancel heq
          · intro j hj
            refine ⟨j - s18, ?_, sub_add_cancel j s18⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, g] at hj ⊢
            simpa [add_assoc, sub_add_cancel] using hj
        rwa [hcard_eq]
    · exact gr_c18_rev_false c18 s hc18_ortho hc18_min (fun u => hs_rev u (List.mem_finRange u))

theorem prove_claim_15 : claim_15 := by
  intro A ⟨c, hc⟩ hT
  set C : Submodule (ZMod 2) ((ZMod 36 ⊕ ZMod 36) → ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range fun a : ZMod 36 => grBlock 36 A (Sum.inl a))
  have hSD : grSelfDual C := hT.2.2.1
  have hMin : ∀ x ∈ C, x ≠ 0 → 16 ≤ grHammingWeight x := hT.2.2.2.2.1
  have hc_ortho : ∀ d : ZMod 36, (∑ j : ZMod 36, c j * c (j + d)) = if d = 0 then 1 else 0 := by
    intro d
    have h0mem : grBlock 36 A (Sum.inl 0) ∈ C := Submodule.subset_span ⟨0, rfl⟩
    have hdmem : grBlock 36 A (Sum.inl d) ∈ grDual C := by
      rw [← hSD]; exact Submodule.subset_span ⟨d, rfl⟩
    have hdot := (gr_mem_dual (C := C)).mp hdmem (grBlock 36 A (Sum.inl 0)) h0mem
    simp only [dotProduct, Fintype.sum_sum_type, grBlock, hc] at hdot
    have s1 : (∑ x : ZMod 36, (if (0 : ZMod 36) = x then (1 : ZMod 2) else 0) *
        (if d = x then 1 else 0)) = if d = 0 then 1 else 0 := by
      rw [Finset.sum_eq_single (0 : ZMod 36)]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [s1] at hdot
    have hEq := (CharTwo.add_eq_zero (R := ZMod 2)).mp hdot
    rw [hEq]
    refine Finset.sum_congr rfl fun j _ => by rw [zero_add, add_comm d j]
  let c18 : Fin 18 → ZMod 2 := fun u => c (grEmb18L u) + c (grEmb18R u)
  have hc18_ortho : ∀ d : Fin 18, (∑ u : Fin 18, c18 u * c18 (u + d)) = if d = 0 then 1 else 0 := by
    intro d
    have hexp : ∀ u : Fin 18, c18 u * c18 (u + d)
        = (c (grEmb18L u) * c (grEmb18L u + grEmb18L d) +
           c (grEmb18R u) * c (grEmb18R u + grEmb18L d)) +
          (c (grEmb18L u) * c (grEmb18L u + grEmb18R d) +
           c (grEmb18R u) * c (grEmb18R u + grEmb18R d)) := by
      intro u
      dsimp only [c18]
      rw [gr_fold18_shift c u d]
      have h1 : grEmb18L u + grEmb18R d = grEmb18R u + grEmb18L d := by
        simp only [grEmb18L, grEmb18R, Nat.cast_add]; ring
      have h2 : grEmb18R u + grEmb18R d = grEmb18L u + grEmb18L d := by
        simp only [grEmb18L, grEmb18R, Nat.cast_add]
        have h36 : (18 : ZMod 36) + 18 = 0 := by decide
        calc (u.val : ZMod 36) + 18 + ((d.val : ZMod 36) + 18)
            = (u.val : ZMod 36) + (d.val : ZMod 36) + ((18 : ZMod 36) + 18) := by ring
          _ = (u.val : ZMod 36) + (d.val : ZMod 36) := by rw [h36, add_zero]
      rw [h1, h2]
      ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsum1 : (∑ u : Fin 18, c (grEmb18L u) * c (grEmb18L u + grEmb18L d)) +
        (∑ u : Fin 18, c (grEmb18R u) * c (grEmb18R u + grEmb18L d))
        = ∑ j : ZMod 36, c j * c (j + grEmb18L d) := by
      rw [← Fintype.sum_equiv grEquiv36 _ _ (fun _ => rfl), Fintype.sum_sum_type]
      rfl
    have hsum2 : (∑ u : Fin 18, c (grEmb18L u) * c (grEmb18L u + grEmb18R d)) +
        (∑ u : Fin 18, c (grEmb18R u) * c (grEmb18R u + grEmb18R d))
        = ∑ j : ZMod 36, c j * c (j + grEmb18R d) := by
      rw [← Fintype.sum_equiv grEquiv36 _ _ (fun _ => rfl), Fintype.sum_sum_type]
      rfl
    rw [hsum1, hsum2, hc_ortho (grEmb18L d), hc_ortho (grEmb18R d)]
    have hRne : grEmb18R d ≠ 0 := by
      intro h
      have hv := congrArg ZMod.val h
      have hlt : d.val + 18 < 36 := by omega
      rw [show (grEmb18R d).val = d.val + 18 from ZMod.val_natCast_of_lt hlt,
        ZMod.val_zero] at hv
      omega
    rw [ite_eq_right hRne, add_zero]
    have hL0 : grEmb18L d = 0 ↔ d = 0 := by
      constructor
      · intro h
        have hv := congrArg ZMod.val h
        have hlt : d.val < 36 := by omega
        rw [show (grEmb18L d).val = d.val from ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
        exact Fin.ext hv
      · intro h; subst h; rfl
    by_cases hd0 : d = 0
    · rw [ite_eq_left (hL0.mpr hd0), ite_eq_left hd0]
    · rw [ite_eq_right (mt hL0.mp hd0), ite_eq_right hd0]
  have hc18_min : ∀ a : Fin 18 → ZMod 2, a ≠ 0 →
      8 ≤ (Finset.univ.filter fun u : Fin 18 => a u ≠ 0).card +
          (Finset.univ.filter fun j : Fin 18 => (∑ u : Fin 18, a u * c18 (u + j)) ≠ 0).card := by
    intro a ha
    let w : ZMod 36 ⊕ ZMod 36 → ZMod 2 :=
      ∑ u : Fin 18, a u • (grBlock 36 A (Sum.inl (grEmb18L u)) +
                           grBlock 36 A (Sum.inl (grEmb18R u)))
    have hw_mem : w ∈ C := by
      refine Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ ?_
      exact C.add_mem (Submodule.subset_span ⟨grEmb18L u, rfl⟩)
        (Submodule.subset_span ⟨grEmb18R u, rfl⟩)
    have hLR_ne : ∀ u v : Fin 18, grEmb18L u ≠ grEmb18R v := by
      intro u v h
      have hv := congrArg ZMod.val h
      rw [show (grEmb18L u).val = u.val from ZMod.val_natCast_of_lt (by omega),
        show (grEmb18R v).val = v.val + 18 from ZMod.val_natCast_of_lt (by omega)] at hv
      omega
    have hL_inj : ∀ u v : Fin 18, grEmb18L u = grEmb18L v ↔ u = v := by
      intro u v
      constructor
      · intro h
        have hv := congrArg ZMod.val h
        rw [show (grEmb18L u).val = u.val from ZMod.val_natCast_of_lt (by omega),
          show (grEmb18L v).val = v.val from ZMod.val_natCast_of_lt (by omega)] at hv
        exact Fin.ext hv
      · intro h; rw [h]
    have hR_inj : ∀ u v : Fin 18, grEmb18R u = grEmb18R v ↔ u = v := by
      intro u v
      constructor
      · intro h
        have hv := congrArg ZMod.val h
        rw [show (grEmb18R u).val = u.val + 18 from ZMod.val_natCast_of_lt (by omega),
          show (grEmb18R v).val = v.val + 18 from ZMod.val_natCast_of_lt (by omega)] at hv
        exact Fin.ext (by omega)
      · intro h; rw [h]
    have hw_inlL : ∀ j : Fin 18, w (Sum.inl (grEmb18L j)) = a j := by
      intro j
      simp only [w, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, grBlock]
      rw [Finset.sum_eq_single j]
      · rw [ite_eq_left rfl, ite_eq_right (Ne.symm (hLR_ne j j)), add_zero, mul_one]
      · intro u _ huj
        rw [ite_eq_right (mt (hL_inj u j).mp huj), ite_eq_right (Ne.symm (hLR_ne j u)),
          add_zero, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ _) hj
    have hw_inlR : ∀ j : Fin 18, w (Sum.inl (grEmb18R j)) = a j := by
      intro j
      simp only [w, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, grBlock]
      rw [Finset.sum_eq_single j]
      · rw [ite_eq_right (hLR_ne j j), ite_eq_left rfl, zero_add, mul_one]
      · intro u _ huj
        rw [ite_eq_right (hLR_ne u j), ite_eq_right (mt (hR_inj u j).mp huj),
          add_zero, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ _) hj
    have hw_inrL : ∀ j : Fin 18, w (Sum.inr (grEmb18L j)) = ∑ u : Fin 18, a u * c18 (u + j) := by
      intro j
      simp only [w, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, grBlock, hc]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← gr_fold18_shift c u j]
    have hw_inrR : ∀ j : Fin 18, w (Sum.inr (grEmb18R j)) = ∑ u : Fin 18, a u * c18 (u + j) := by
      intro j
      simp only [w, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, grBlock, hc]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← gr_fold18_shift_R c u j]
    have hw_ne : w ≠ 0 := by
      intro h0
      apply ha
      funext j
      have h1 := congrFun h0 (Sum.inl (grEmb18L j))
      rwa [hw_inlL] at h1
    have hcard_w : grHammingWeight w
        = 2 * ((Finset.univ.filter fun u : Fin 18 => a u ≠ 0).card +
               (Finset.univ.filter fun j : Fin 18 => (∑ u : Fin 18, a u * c18 (u + j)) ≠ 0).card) := by
      unfold grHammingWeight
      rw [Finset.card_filter, Fintype.sum_sum_type]
      have hsumL : (∑ x : ZMod 36, if w (Sum.inl x) ≠ 0 then 1 else 0)
          = 2 * (Finset.univ.filter fun u : Fin 18 => a u ≠ 0).card := by
        rw [← Fintype.sum_equiv grEquiv36 _ _ (fun _ => rfl), Fintype.sum_sum_type]
        simp only [grEquiv36, Equiv.coe_fn_mk, hw_inlL, hw_inlR, Finset.card_filter]
        omega
      have hsumR : (∑ x : ZMod 36, if w (Sum.inr x) ≠ 0 then 1 else 0)
          = 2 * (Finset.univ.filter fun j : Fin 18 => (∑ u : Fin 18, a u * c18 (u + j)) ≠ 0).card := by
        rw [← Fintype.sum_equiv grEquiv36 _ _ (fun _ => rfl), Fintype.sum_sum_type]
        simp only [grEquiv36, Equiv.coe_fn_mk, hw_inrL, hw_inrR, Finset.card_filter]
        omega
      rw [hsumL, hsumR]
      omega
    have h16 := hMin w hw_mem hw_ne
    rw [hcard_w] at h16
    omega
  exact gr_c18_false c18 hc18_ortho hc18_min

end Audit.A3616
