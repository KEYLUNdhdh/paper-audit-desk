import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3458

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.BraidedCategory CategoryTheory.HasRightDual

-- Representatives of all simples and finite semisimple decompositions.
def simpleList {n : ℕ} {C : Type} [Category.{0} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [HasFiniteBiproducts C] (V : Fin n → C) : Prop :=
  Simple (𝟙_ C) ∧ (∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) ∧
  (∀ i, Simple (V i)) ∧
  (∀ i j, Nonempty (V i ≅ V j) → i = j) ∧
  (∀ X : C, Simple X → ∃ i, Nonempty (X ≅ V i)) ∧
  (∀ X : C, ∃ (k : ℕ) (a : Fin k → Fin n), Nonempty (X ≅ ⨁ fun t => V (a t)))

-- The dual with coevaluation into X tensor X* is called rightDual here.
noncomputable def ribbonTrace {C : Type} [Category.{0} C] [MonoidalCategory C]
    [RigidCategory C] [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) {X : C} (f : X ⟶ X) :
    (𝟙_ C ⟶ 𝟙_ C) :=
  η_ X (rightDual X) ≫ ((f ≫ θ.hom.app X) ▷ (rightDual X)) ≫
    (β_ X (rightDual X)).hom ≫ ε_ X (rightDual X)

structure RankedModular (n : ℕ) where
  Obj : Type
  [cat : Category.{0} Obj]
  [ab : Abelian Obj]
  [bips : HasFiniteBiproducts Obj]
  [lin : Linear ℂ Obj]
  [mon : MonoidalCategory Obj]
  [preadd : MonoidalPreadditive Obj]
  [mlin : MonoidalLinear ℂ Obj]
  [rigid : RigidCategory Obj]
  [braid : BraidedCategory Obj]
  V : Fin n → Obj
  simples : simpleList V
  twist : 𝟭 Obj ≅ 𝟭 Obj
  balance : ∀ X Y : Obj, twist.hom.app (X ⊗ Y) =
    (β_ X Y).hom ≫ (β_ Y X).hom ≫ (twist.hom.app X ⊗ₘ twist.hom.app Y)
  dual : ∀ X : Obj, rightAdjointMate (twist.hom.app X) = twist.hom.app (rightDual X)
  nonsingular : ∃ S : Matrix (Fin n) (Fin n) ℂ, S.det ≠ 0 ∧
    ∀ i j, S i j • 𝟙 (𝟙_ Obj) =
      ribbonTrace twist ((β_ (rightDual (V i)) (V j)).hom ≫ (β_ (V j) (rightDual (V i))).hom)

def ribbonEquivalent {n : ℕ} (A B : RankedModular n) : Prop :=
  letI := A.cat
  letI := A.ab
  letI := A.lin
  letI := A.mon
  letI := A.braid
  letI := B.cat
  letI := B.ab
  letI := B.lin
  letI := B.mon
  letI := B.braid
  ∃ (F : A.Obj ⥤ B.Obj) (_ : F.Monoidal),
    F.IsEquivalence ∧ F.Linear ℂ ∧ Nonempty F.Braided ∧
    ∀ X, F.map (A.twist.hom.app X) = B.twist.hom.app (F.obj X)

-- Sum over roots with algebraic multiplicities, in the ring of algebraic integers.
theorem rootSumCongruence {q : ℕ} (hq : q.Prime) (s : Multiset ℂ)
    (hs : ∀ x ∈ s, x ^ q = 1) :
    IsIntegral ℤ s.sum ∧ IsIntegral ℤ ((s.sum ^ q - (s.card : ℂ)) / (q : ℂ)) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne_zero
  induction s using Multiset.induction_on with
  | empty => simp [zero_pow hq.ne_zero, isIntegral_zero]
  | @cons x s ih =>
    have hx : x ^ q = 1 := hs x (by simp)
    have xi : IsIntegral ℤ x := IsIntegral.of_pow hq.pos (by rw [hx]; exact isIntegral_one)
    obtain ⟨si, hi⟩ := ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy))
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_succ]
    refine ⟨xi.add si, ?_⟩
    let A := integralClosure ℤ ℂ
    let a : A := ⟨x, xi⟩
    let b : A := ⟨s.sum, si⟩
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hq a b
    have he : (x + s.sum) ^ q = x ^ q + s.sum ^ q + (q : ℂ) * x * s.sum * (r : ℂ) := by
      simpa only [map_add, map_pow, map_mul, map_natCast, Subalgebra.coe_val, a, b]
        using congrArg A.val hr
    have ht : IsIntegral ℤ (r : ℂ) := r.property
    convert hi.add ((xi.mul si).mul ht) using 1
    rw [he, hx]
    field_simp
    ring

-- Positive dimension character on the Grothendieck ring, as in 2.2.
-- fpLargest proves the largest-real-eigenvalue characterization for the fusion matrices.
def fpDimension {n : ℕ} {C : Type} [Category.{0} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [HasFiniteBiproducts C] (V : Fin n → C) (d : C → ℝ) : Prop :=
  (∀ i, 0 < d (V i)) ∧ (∀ X Y, d (X ⊗ Y) = d X * d Y) ∧
  (∀ X Y, Nonempty (X ≅ Y) → d X = d Y) ∧
  (∀ (k : ℕ) (a : Fin k → Fin n), d (⨁ fun t => V (a t)) = ∑ t, d (V (a t)))

theorem homBiprodDims {C : Type} [Category.{0} C] [Abelian C] [Linear ℂ C]
    [HasFiniteBiproducts C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    {k : ℕ} (X : C) (W : Fin k → C) :
    Module.finrank ℂ (X ⟶ ⨁ W) = (∑ t, Module.finrank ℂ (X ⟶ W t)) ∧
    Module.finrank ℂ (⨁ W ⟶ X) = ∑ t, Module.finrank ℂ (W t ⟶ X) := by
  let e : (X ⟶ ⨁ W) ≃ₗ[ℂ] (∀ t, X ⟶ W t) :=
    { toFun := fun f t => f ≫ biproduct.π W t
      invFun := fun p => biproduct.lift p
      left_inv := by intro f; apply biproduct.hom_ext; intro j; simp
      right_inv := by intro f; funext j; simp
      map_add' := by intros; funext j; simp
      map_smul' := by intros; funext j; simp }
  let e' : (⨁ W ⟶ X) ≃ₗ[ℂ] (∀ t, W t ⟶ X) :=
    { toFun := fun f t => biproduct.ι W t ≫ f
      invFun := fun p => biproduct.desc p
      left_inv := by intro f; apply biproduct.hom_ext'; intro j; simp
      right_inv := by intro f; funext j; simp
      map_add' := by intros; funext j; simp
      map_smul' := by intros; funext j; simp }
  exact ⟨e.finrank_eq.trans (Module.finrank_pi_fintype ℂ),
    e'.finrank_eq.trans (Module.finrank_pi_fintype ℂ)⟩

theorem fpDecompose {n : ℕ} {C : Type} [Category.{0} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [HasFiniteBiproducts C] {V : Fin n → C}
    (hV : simpleList V) {d : C → ℝ} (hd : fpDimension V d) (X : C) :
    d X = (∑ i, (Module.finrank ℂ (V i ⟶ X) : ℝ) * d (V i)) ∧
    d X = ∑ i, (Module.finrank ℂ (X ⟶ V i) : ℝ) * d (V i) := by
  classical
  obtain ⟨_, hfin, hs, hinj, _, hsplit⟩ := hV
  let : ∀ Y Z : C, FiniteDimensional ℂ (Y ⟶ Z) := hfin
  let : ∀ i, Simple (V i) := hs
  obtain ⟨k, a, ⟨e⟩⟩ := hsplit X
  have schur (i j : Fin n) : Module.finrank ℂ (V i ⟶ V j) = if i = j then 1 else 0 := by
    rw [finrank_hom_simple_simple]
    have heq : Nonempty (V i ≅ V j) ↔ i = j :=
      ⟨hinj i j, fun h => by subst j; exact ⟨Iso.refl _⟩⟩
    simp only [heq]
  have mult (i : Fin n) :
      Module.finrank ℂ (V i ⟶ X) = (∑ t, if i = a t then 1 else 0) ∧
      Module.finrank ℂ (X ⟶ V i) = ∑ t, if i = a t then 1 else 0 := by
    rw [(Linear.homCongr ℂ (Iso.refl (V i)) e).finrank_eq,
      (Linear.homCongr ℂ e (Iso.refl (V i))).finrank_eq]
    have hh := homBiprodDims (V i) (fun t => V (a t))
    simpa only [schur, eq_comm (a := i)] using hh
  have hh : d X = ∑ i, (↑(∑ t, if i = a t then 1 else 0 : ℕ) : ℝ) * d (V i) := by
    rw [hd.2.2.1 X _ ⟨e⟩, hd.2.2.2 k a]
    simp only [Nat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp
  constructor
  · simpa only [fun i => (mult i).1] using hh
  · simpa only [fun i => (mult i).2] using hh

noncomputable def fusionEntry {n : ℕ} {C : Type} [Category.{0} C] [Abelian C]
    [Linear ℂ C] [MonoidalCategory C] (V : Fin n → C) (X : C) (i j : Fin n) : ℝ :=
  Module.finrank ℂ (V i ⟶ X ⊗ V j)

theorem dualAdjointDim {C : Type} [Category.{0} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [RigidCategory C] (X Y Z : C) :
    Module.finrank ℂ ((rightDual Y) ⊗ X ⟶ Z) = Module.finrank ℂ (X ⟶ Y ⊗ Z) := by
  let e : ((rightDual Y) ⊗ X ⟶ Z) ≃ₗ[ℂ] (X ⟶ Y ⊗ Z) :=
    { tensorLeftHomEquiv X Y (rightDual Y) Z with
      map_add' := by intros; simp [tensorLeftHomEquiv]
      map_smul' := by intros; simp [tensorLeftHomEquiv] }
  exact e.finrank_eq

-- Pair the positive right and left eigenvectors to identify their eigenvalues.
theorem positivePair {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (u v : ℝ)
    (hx : ∀ i, 0 < x i)
    (col : ∀ j, (∑ i, A i j * x i) = u * x j)
    (row : ∀ i, (∑ j, A i j * x j) = v * x i) (a : Fin n) :
    v = u := by
  have nz : 0 < ∑ i, x i * x i := Finset.sum_pos
    (fun i _ => mul_pos (hx i) (hx i)) ⟨a, Finset.mem_univ _⟩
  apply mul_right_cancel₀ nz.ne'
  calc
    v * ∑ i, x i * x i = ∑ i, ∑ j, A i j * x j * x i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_mul, row, mul_assoc]
    _ = ∑ j, ∑ i, A i j * x j * x i := Finset.sum_comm
    _ = u * ∑ j, x j * x j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc, ← col j, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem fpRows {n : ℕ} {C : Type} [Category.{0} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [HasFiniteBiproducts C] {V : Fin n → C} (hV : simpleList V) {d : C → ℝ}
    (hd : fpDimension V d) (X : C) :
    (∀ j, (∑ i, fusionEntry V X i j * d (V i)) = d X * d (V j)) ∧
    (∀ i, (∑ j, fusionEntry V X i j * d (V j)) = d (rightDual X) * d (V i)) := by
  constructor
  · intro j
    exact (fpDecompose hV hd (X ⊗ V j)).1.symm.trans (hd.2.1 _ _)
  · intro i
    rw [← hd.2.1, (fpDecompose hV hd (rightDual X ⊗ V i)).2]
    apply Finset.sum_congr rfl
    intro j _
    rw [dualAdjointDim]
    rfl

def realEigenvalues {n : ℕ} (A : Fin n → Fin n → ℝ) : Set ℝ :=
  {μ | ∃ y : Fin n → ℝ, y ≠ 0 ∧ ∀ i, (∑ j, A i j * y j) = μ * y i}

theorem fpLargest {n : ℕ} {C : Type} [Category.{0} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [HasFiniteBiproducts C] {V : Fin n → C} (hV : simpleList V) {d : C → ℝ}
    (hd : fpDimension V d) (a : Fin n) :
    IsGreatest (realEigenvalues (fusionEntry V (V a))) (d (V a)) := by
  let A := fusionEntry V (V a)
  let x := fun i => d (V i)
  have pos : ∀ i, 0 < x i := hd.1
  have nn : ∀ i j, 0 ≤ A i j := fun i j => Nat.cast_nonneg _
  obtain ⟨col,row⟩ := fpRows hV hd (V a)
  have eq := positivePair A x _ _ pos col row a
  rw [eq] at row
  refine ⟨⟨x, fun h => (pos a).ne' (congrFun h a), row⟩, ?_⟩
  rintro μ ⟨y, hy, ey⟩
  obtain ⟨k,hk⟩ : ∃ i, y i ≠ 0 := by
    by_contra! hh
    exact hy (funext hh)
  have nz : 0 < ∑ i, |y i| * x i :=
    Finset.sum_pos' (fun i _ => mul_nonneg (abs_nonneg _) (pos i).le)
      ⟨k, Finset.mem_univ _, mul_pos (abs_pos.mpr hk) (pos k)⟩
  apply le_of_mul_le_mul_right _ nz
  calc
    μ * ∑ i, |y i| * x i ≤ ∑ i, ∑ j, A i j * |y j| * x i := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (pos i).le
      calc
        μ * |y i| ≤ |μ * y i| := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
        _ = |∑ j, A i j * y j| := congrArg abs (ey i).symm
        _ ≤ ∑ j, |A i j * y j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, A i j * |y j| := by simp only [abs_mul, abs_of_nonneg (nn i _)]
    _ = ∑ j, ∑ i, A i j * |y j| * x i := Finset.sum_comm
    _ = d (V a) * ∑ j, |y j| * x j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change _ = d (V a) * (|y j| * d (V j))
      rw [mul_comm |y j|, ← mul_assoc, ← col, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      change A i j * |y j| * x i = A i j * x i * |y j|
      ring

-- Compare single terms in the two eigenvector equations, then a maximal coordinate.
theorem entryEstimate {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (u v : ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hx : ∀ i, 0 < x i) (hu : 0 < u)
    (col : ∀ j, (∑ i, A i j * x i) = u * x j)
    (row : ∀ i, (∑ j, A i j * x j) = v * x i) (a : Fin n) :
    ∃ M : ℝ, IsGreatest (Set.range (fun ij : Fin n × Fin n => A ij.1 ij.2)) M ∧
      M ≤ u ∧ u ≤ (n : ℝ) * M := by
  have eq := positivePair A x u v hx col row a
  subst v
  obtain ⟨⟨k,l⟩, _, hM⟩ := Finset.exists_max_image Finset.univ
    (fun ij : Fin n × Fin n => A ij.1 ij.2) ⟨(a,a), Finset.mem_univ _⟩
  have bound : ∀ i j, A i j ≤ A k l := fun i j => hM (i,j) (Finset.mem_univ _)
  refine ⟨A k l, ⟨⟨(k,l),rfl⟩, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨⟨i,j⟩, rfl⟩
    exact bound i j
  · rcases le_total (x k) (x l) with h | h
    · apply le_of_mul_le_mul_right _ (hx l)
      exact (Finset.single_le_sum (f := fun j => A k j * x j)
        (fun j _ => mul_nonneg (hA k j) (hx j).le) (Finset.mem_univ l)).trans
          ((row k).le.trans (mul_le_mul_of_nonneg_left h hu.le))
    · apply le_of_mul_le_mul_right _ (hx k)
      exact (Finset.single_le_sum (f := fun i => A i l * x i)
        (fun i _ => mul_nonneg (hA i l) (hx i).le) (Finset.mem_univ k)).trans
          ((col l).le.trans (mul_le_mul_of_nonneg_left h hu.le))
  · obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ x ⟨a, Finset.mem_univ _⟩
    apply le_of_mul_le_mul_right _ (hx j)
    calc
      u * x j = ∑ i, A i j * x i := (col j).symm
      _ ≤ ∑ _i : Fin n, A k l * x j :=
        Finset.sum_le_sum fun i hi => mul_le_mul (bound i j) (hj i hi) (hx i).le (hA k l)
      _ = (n : ℝ) * A k l * x j := by simp [mul_assoc]

theorem oneSummand {n : ℕ} {C : Type} [Category.{0} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [HasFiniteBiproducts C] {V : Fin n → C} (hV : simpleList V)
    {d : C → ℝ} (hd : fpDimension V d) (hunit : d (𝟙_ C) = 1)
    (Y : C) (hy : d Y = 1) (f : 𝟙_ C ⟶ Y) (hf : f ≠ 0) : Nonempty (Y ≅ 𝟙_ C) := by
  obtain ⟨hu, _, hs, _, _, split⟩ := hV
  obtain ⟨k, a, ⟨e⟩⟩ := split Y
  let W : Fin k → C := fun t => V (a t)
  obtain ⟨j, hj⟩ : ∃ j, (f ≫ e.hom) ≫ biproduct.π W j ≠ 0 := by
    by_contra! h
    apply hf
    apply (cancel_mono e.hom).mp
    apply biproduct.hom_ext
    intro j
    simpa only [zero_comp] using h j
  let : Simple (𝟙_ C) := hu
  let : Simple (W j) := hs _
  let g := (f ≫ e.hom) ≫ biproduct.π W j
  have hg : IsIso g := isIso_of_hom_simple hj
  have hjOne : d (W j) = 1 := (hd.2.2.1 _ _ ⟨(asIso g).symm⟩).trans hunit
  have hsum : ∑ t, d (W t) = 1 :=
    (hd.2.2.2 k a).symm.trans ((hd.2.2.1 _ _ ⟨e.symm⟩).trans hy)
  have unique (t : Fin k) : t = j := by
    by_contra ht
    have hlt := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i => d (W i)) (Finset.subset_univ ({t,j} : Finset (Fin k)))
      (fun i _ _ => (hd.1 (a i)).le)
    rw [Finset.sum_pair ht, hjOne, hsum] at hlt
    exact (not_le.mpr (hd.1 (a t))) (by simpa [W] using hlt)
  let : Unique (Fin k) := { default := j, uniq := unique }
  exact ⟨e ≪≫ biproductUniqueIso W ≪≫ (asIso g).symm⟩

-- Restriction of the additive valuations to the primes in S.
open NumberField IsDedekindDomain

noncomputable def finiteValuations (K : Type) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) : Additive Kˣ →+ (S → ℤ) where
  toFun x v := WithZero.log (v.val.valuation K (x.toMul : K))
  map_zero' := by
    funext v
    change WithZero.log (v.val.valuation K (1 : K)) = 0
    rw [map_one, WithZero.log_one]
  map_add' x y := by
    funext v
    change WithZero.log (v.val.valuation K ((x.toMul : K) * (y.toMul : K))) = _
    rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).mpr x.toMul.ne_zero)
      ((Valuation.ne_zero_iff _).mpr y.toMul.ne_zero)]
    rfl

-- The kernel on S-units consists of ordinary units.
theorem allPlacesOne (K : Type) [Field K] [NumberField K] (x : Kˣ)
    (hx : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K (x : K) = 1) :
    ∃ u : (𝓞 K)ˣ, Units.map (algebraMap (𝓞 K) K).toMonoidHom u = x := by
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K (x : K)
    (fun v => (hx v).le)
  have hi : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K ((x⁻¹ : Kˣ) : K) ≤ 1 := by
    intro v
    rw [Units.val_inv_eq_inv_val, map_inv₀, hx, inv_one]
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K _ hi
  have hab : a * b = 1 := by
    apply IsFractionRing.injective (𝓞 K) K
    rw [map_mul, ha, hb, map_one, Units.mul_inv]
  exact ⟨⟨a, b, hab, (mul_comm b a).trans hab⟩, Units.ext ha⟩

-- Remark 2.2 (invertibility criterion)
def claim_1 : Prop :=
  ∀ (n : ℕ) (C : Type) [Category.{0} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [HasFiniteBiproducts C] (V : Fin n → C), simpleList V →
    ∀ d : C → ℝ, fpDimension V d → ∀ X : C,
      d X = 1 ↔ Nonempty (X ⊗ rightDual X ≅ 𝟙_ C)

theorem prove_claim_1 : claim_1 := by
  intro n C _ _ _ _ _ _ _ _ V hV d hd X
  obtain ⟨a, _⟩ := hV.2.2.2.2.1 _ hV.1
  have hunit : d (𝟙_ C) = 1 := by
    apply mul_right_cancel₀ (hd.1 a).ne'
    rw [one_mul, ← hd.2.1]
    exact hd.2.2.1 _ _ ⟨λ_ (V a)⟩
  have hdual : d (rightDual X) = d X :=
    positivePair (fusionEntry V X) (fun i => d (V i)) _ _ hd.1
      (fpRows hV hd X).1 (fpRows hV hd X).2 a
  have hx : 0 ≤ d X := by
    rw [(fpDecompose hV hd X).1]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hd.1 i).le)
  constructor
  · intro hone
    have hn : 𝟙 X ≠ 0 := by
      intro h
      have : d X = 0 := by
        rw [(fpDecompose hV hd X).1]
        apply Finset.sum_eq_zero
        intro i _
        let : Subsingleton (V i ⟶ X) :=
          ⟨fun u v => by rw [← Category.comp_id u, ← Category.comp_id v, h, comp_zero, comp_zero]⟩
        rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, zero_mul]
      exact one_ne_zero (hone.symm.trans this)
    let e := tensorRightHomEquiv (𝟙_ C) X (rightDual X) X
    apply oneSummand hV hd hunit _ (by rw [hd.2.1, hdual, hone, one_mul]) (e (λ_ X).hom)
    intro he
    have hz : e 0 = 0 := by simp [e, tensorRightHomEquiv]
    have hl := e.injective (he.trans hz.symm)
    apply hn
    rw [← (λ_ X).inv_hom_id, hl, comp_zero]
  · intro h
    have hh := (hd.2.2.1 _ _ h).trans hunit
    rw [hd.2.1, hdual] at hh
    nlinarith

-- Theorem 3.1
def claim_2 : Prop :=
  ∀ r : ℕ, ∃ (m : ℕ) (representatives : Fin m → RankedModular r),
    ∀ C : RankedModular r, ∃ i, ribbonEquivalent C (representatives i)

-- Lemma 3.2
def claim_3 : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (E : Module.End ℂ W) (q : ℕ), q.Prime → E ^ q = 1 →
    let t := LinearMap.trace ℂ W E
    let m := (Module.finrank ℂ W : ℂ)
    IsIntegral ℤ t ∧ IsIntegral ℤ ((t ^ q - m) / (q : ℂ)) ∧
      ((∃ z : ℤ, (z : ℂ) = t) → IsIntegral ℤ ((t - m) / (q : ℂ)))

theorem prove_claim_3 : claim_3 := by
  intro W _ _ _ E q hq hE
  let : Fact q.Prime := ⟨hq⟩
  have spl := IsAlgClosed.splits E.charpoly
  have roots : ∀ x ∈ E.charpoly.roots, x ^ q = 1 := by
    intro x hx
    have hev := (Module.End.hasEigenvalue_iff_isRoot_charpoly E x).mpr
      (Polynomial.isRoot_of_mem_roots hx)
    obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
    have h := hv.pow_apply q
    rw [hE, one_apply_eq_self] at h
    exact smul_left_injective ℂ hv.2 (h.symm.trans (one_smul ℂ v).symm)
  have h := rootSumCongruence hq _ roots
  rw [← Module.End.trace_eq_sum_roots_charpoly_of_splits spl,
    ← spl.natDegree_eq_card_roots, LinearMap.charpoly_natDegree] at h
  refine ⟨h.1, h.2, ?_⟩
  rintro ⟨z, hz⟩
  have hd : (q : ℤ) ∣ z ^ q - z := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, ZMod.pow_card, sub_self]
  obtain ⟨a, ha⟩ := hd
  have ha' : LinearMap.trace ℂ W E ^ q - LinearMap.trace ℂ W E = (q : ℂ) * a := by
    change (z : ℂ) = LinearMap.trace ℂ W E at hz
    rw [← hz]
    exact_mod_cast ha
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hi : IsIntegral ℤ (a : ℂ) := isIntegral_intCast a

  convert h.2.sub hi using 1
  field_simp
  linear_combination -ha'

-- Remark 3.10 (prime divisors)
def claim_4 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime →
    (p ∣ Nat.card G ↔ p ∣ Monoid.exponent G)

theorem prove_claim_4 : claim_4 := by
  intro G _ _ p hp
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hd
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hd
    exact hg ▸ Monoid.order_dvd_exponent g
  · intro hd
    exact hd.trans Group.exponent_dvd_nat_card

-- Lemma 3.14
def claim_5 : Prop :=
  ∀ (n : ℕ) (C : Type) [Category.{0} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [HasFiniteBiproducts C] (V : Fin n → C), simpleList V →
    ∀ d : C → ℝ, fpDimension V d → ∀ a : Fin n,
      ∃ M : ℝ, IsGreatest (Set.range (fun ij : Fin n × Fin n => fusionEntry V (V a) ij.1 ij.2)) M ∧
        M ≤ d (V a) ∧ d (V a) ≤ (n : ℝ) * M

theorem prove_claim_5 : claim_5 := by
  intro n C _ _ _ _ _ _ _ _ V hV d hd a
  obtain ⟨col,row⟩ := fpRows hV hd (V a)
  exact entryEstimate (fusionEntry V (V a)) (fun i => d (V i)) _ _
    (fun i j => Nat.cast_nonneg _) hd.1 (hd.1 a) col row a

-- Remark 3.17
def claim_6 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))),
    S.Finite → Group.FG (S.unit K)

theorem prove_claim_6 : claim_6 := by
  intro K _ _ S hs
  let := hs.fintype
  let f := (finiteValuations K S).toIntLinearMap
  let g := (Units.map (algebraMap (𝓞 K) K).toMonoidHom).toAdditive.toIntLinearMap
  rw [Group.fg_iff_subgroup_fg, Subgroup.fg_iff_add_fg,
    ← AddSubgroup.toIntSubmodule_toAddSubgroup (S.unit K).toAddSubgroup,
    ← Submodule.fg_iff_addSubgroup_fg]
  refine Submodule.fg_of_fg_map_of_fg_inf_ker f (IsNoetherian.noetherian _) ?_
  have sub : (S.unit K).toAddSubgroup.toIntSubmodule ⊓ LinearMap.ker f ≤
      LinearMap.range g := by
    intro x hx
    have h : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K (x.toMul : K) = 1 := by
      intro v
      by_cases hv : v ∈ S
      · have eq := congrFun (LinearMap.mem_ker.mp hx.2) (⟨v,hv⟩ : S)
        change WithZero.log (v.valuation K (x.toMul : K)) = 0 at eq
        rw [← WithZero.exp_log ((Valuation.ne_zero_iff (v.valuation K)).mpr x.toMul.ne_zero),
          eq, WithZero.exp_zero]
      · have hh : x.toMul ∈ S.unit K := hx.1
        exact hh v hv
    obtain ⟨u, hu⟩ := allPlacesOne K x.toMul h
    exact ⟨Additive.ofMul u, congrArg Additive.ofMul hu⟩
  exact (Submodule.fg_range g).of_le sub

-- Theorem 3.19
def claim_7 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))),
    S.Finite → ∀ n : ℕ, 0 < n →
    {P : Projectivization K (Fin (n+1) → K) |
      ∃ (x : Fin (n+1) → K) (hx : x ≠ 0), Projectivization.mk K x hx = P ∧
        (∀ i, ∃ u : Kˣ, u ∈ S.unit K ∧ (u : K) = x i) ∧
        (∑ i, x i) = 0 ∧
        ∀ I : Finset (Fin (n+1)), I.Nonempty → I ⊂ Finset.univ → (∑ i ∈ I, x i) ≠ 0}.Finite

end Audit.A3458
