import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Log

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3804

open Submodule

noncomputable def ncDistance {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (A B : Submodule K W) : ℕ :=
  Module.finrank K ↥(A ⊔ B) - Module.finrank K ↥(A ⊓ B)

theorem ncDistanceDim {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
    (A B : Submodule K W) :
    ncDistance A B + 2 * Module.finrank K ↥(A ⊓ B) = Module.finrank K A + Module.finrank K B := by
  have hi := Submodule.finrank_mono (show A ⊓ B ≤ A ⊔ B from inf_le_left.trans le_sup_left)
  have hd := Submodule.finrank_sup_add_finrank_inf_eq A B
  unfold ncDistance
  omega

theorem ncDistanceZero {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
    (A B : Submodule K W) : ncDistance A B = 0 ↔ A=B := by
  constructor
  · intro h
    have hl := Submodule.finrank_mono (show A ⊓ B ≤ A ⊔ B from inf_le_left.trans le_sup_left)
    have hd : Module.finrank K ↥(A ⊓ B) = Module.finrank K ↥(A ⊔ B) := by
      unfold ncDistance at h
      omega
    have hs : A ⊓ B = A ⊔ B := Submodule.eq_of_le_of_finrank_eq
      (show A ⊓ B ≤ A ⊔ B from inf_le_left.trans le_sup_left) hd
    exact le_antisymm ((show A ≤ A ⊔ B from le_sup_left).trans (hs.symm.le.trans inf_le_right))
      ((show B ≤ A ⊔ B from le_sup_right).trans (hs.symm.le.trans inf_le_left))
  · intro h
    subst B
    rw [ncDistance, sup_idem, inf_idem, Nat.sub_self]

theorem ncDistanceSymm {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (A B : Submodule K W) : ncDistance A B = ncDistance B A := by
  change Module.finrank K ↥(A ⊔ B) - Module.finrank K ↥(A ⊓ B) =
    Module.finrank K ↥(B ⊔ A) - Module.finrank K ↥(B ⊓ A)
  rw [sup_comm A B, inf_comm A B]

theorem ncDistanceTriangle {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
    (A B X : Submodule K W) : ncDistance A B ≤ ncDistance A X + ncDistance X B := by
  have h1 := Submodule.finrank_mono (show (A ⊓ X) ⊔ (B ⊓ X) ≤ X from
    sup_le inf_le_right inf_le_right)
  have h2 := Submodule.finrank_mono (show (A ⊓ X) ⊓ (B ⊓ X) ≤ A ⊓ B from
    le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ X) (B ⊓ X)
  have e1 := ncDistanceDim A B
  have e2 := ncDistanceDim A X
  have e3 := ncDistanceDim X B
  rw [inf_comm X B] at e3
  omega

def ncPrintedMetric : Prop :=
  ∀ (K W : Type) [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Module.Finite K W],
  ∀ A B X : Submodule K W,
    0 ≤ ncDistance A B ∧ (ncDistance A B = 0 ↔ A=B) ∧
    ncDistance A B = ncDistance B A ∧ ncDistance A B ≤ ncDistance A X + ncDistance X B

theorem ncProvePrintedMetric : ncPrintedMetric := by
  intro K W _ _ _ _ _ A B X
  exact ⟨Nat.zero_le _,ncDistanceZero A B,ncDistanceSymm A B,ncDistanceTriangle A B X⟩

def ncCodeSeparation {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (code : Finset (Submodule K W)) (d : ℕ) : Prop :=
  ∀ A ∈ code, ∀ B ∈ code, A ≠ B → d ≤ ncDistance A B

def ncMinimumDecoder {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (code : Finset (Submodule K W)) (received decoded : Submodule K W) : Prop :=
  decoded ∈ code ∧ ∀ A ∈ code, ncDistance received decoded ≤ ncDistance received A

def ncCodeMaxDim {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (code : Finset (Submodule K W)) (m : ℕ) : Prop :=
  (∀ A ∈ code, Module.finrank K A ≤ m) ∧ ∃ A ∈ code, Module.finrank K A=m

theorem ncContainedDistance {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (A B : Submodule K W) (h : A≤B) :
    ncDistance A B = Module.finrank K B - Module.finrank K A := by
  have e : A ⊔ B = B := sup_eq_right.mpr h
  have f : A ⊓ B = A := inf_eq_left.mpr h
  rw [ncDistance,e,f]

theorem ncDisjointRank {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
    {A B : Submodule K W} (h : Disjoint A B) :
    Module.finrank K ↥(A⊔B) = Module.finrank K A + Module.finrank K B := by
  have d := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [h.eq_bot, finrank_bot,add_zero] at d
  exact d

theorem ncUniquenessRadius {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
    (code : Finset (Submodule K W)) (d : ℕ)
    (ch : ncCodeSeparation code d) (V U decoded : Submodule K W)
    (v : V∈code) (hm : ncMinimumDecoder code U decoded) (dist : 2*ncDistance U V<d) :
    decoded=V := by
  by_contra ne
  have bound := ch decoded hm.1 V v ne
  have triangle := ncDistanceTriangle decoded V U
  have minimum := hm.2 V v
  rw [ncDistanceSymm decoded U] at triangle
  omega

def ncPrintedDecoding : Prop :=
  ∀ (K W : Type) [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Module.Finite K W],
  ∀ (code : Finset (Submodule K W)) (D maxdim k : ℕ)
    (V V' E decoded : Submodule K W),
    V ∈ code → ncCodeSeparation code D → ncCodeMaxDim code maxdim →
    V' ≤ V → Module.finrank K V' = min k (Module.finrank K V) → Disjoint V' E →
    ncMinimumDecoder code (V' ⊔ E) decoded →
    2*(Module.finrank K E + (maxdim-k)) < D → decoded=V

theorem ncProvePrintedDecoding : ncPrintedDecoding := by
  intro K W _ _ _ _ _ code D m k V V' E decoded hv hcode hmax hsub htrunc hdisj hdec hrad
  apply ncUniquenessRadius code D hcode V (V'⊔E) decoded hv hdec
  have hdist := ncDistanceTriangle (V'⊔E) V V'
  rw [ncDistanceSymm (V'⊔E) V',ncContainedDistance V' (V'⊔E) le_sup_left,
      ncContainedDistance V' V hsub,ncDisjointRank hdisj] at hdist
  have hdim := hmax.1 V hv
  omega

def ncPrintedNoErrorsOrNoErasures : Prop :=
  ∀ (K W : Type) [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Module.Finite K W],
  ∀ (code : Finset (Submodule K W)) (D maxdim k : ℕ) (V V' E decoded : Submodule K W),
    V∈code → ncCodeSeparation code D → ncCodeMaxDim code maxdim →
    ((Disjoint V E → ncMinimumDecoder code (V ⊔ E) decoded →
      2*Module.finrank K E<D → decoded=V) ∧
    (V'≤V → Module.finrank K V'=min k (Module.finrank K V) →
      ncMinimumDecoder code V' decoded → 2*(maxdim-k)<D → decoded=V))

theorem ncProvePrintedNoErrorsOrNoErasures : ncPrintedNoErrorsOrNoErasures := by
  intro K W _ _ _ _ _ code D m k V V' E decoded hv hcode hmax
  constructor
  · intro hdisj hdec hrad
    apply ncUniquenessRadius code D hcode V (V⊔E) decoded hv hdec
    rw [ncDistanceSymm (V⊔E) V,ncContainedDistance V (V⊔E) le_sup_left,
      ncDisjointRank hdisj]
    omega
  · intro hsub hdim hdec hrad
    apply ncUniquenessRadius code D hcode V V' decoded hv hdec
    rw [ncContainedDistance _ _ hsub,hdim]
    have hbound := hmax.1 V hv
    omega


open LinearMap

def ncDotForm (K : Type) [Field K] (n : ℕ) : LinearMap.BilinForm K (Fin n → K) :=
  dotProductBilin K K

theorem ncDotIsSymm (K : Type) [Field K] (n : ℕ) : (ncDotForm K n).IsSymm := by
  refine ⟨?_⟩
  intro x y
  exact dotProduct_comm x y

theorem ncDotNondegenerate (K : Type) [Field K] (n : ℕ) :
    (ncDotForm K n).Nondegenerate := by
  apply ((ncDotIsSymm K n).isRefl.nondegenerate_iff_separatingLeft).2
  intro x hx
  funext i
  specialize hx (Pi.single i 1)
  change dotProduct x (Pi.single i 1) = 0 at hx
  have h : dotProduct x (Pi.single i 1) = x i := by simp [dotProduct,Pi.single_apply]
  rw [h] at hx
  exact hx

lemma ncOrthogonalSup {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (B : LinearMap.BilinForm K W) (A C : Submodule K W) :
    B.orthogonal (A⊔C) = B.orthogonal A ⊓ B.orthogonal C := by
  ext x
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_inf]
  constructor
  · intro f
    exact ⟨fun u hu => f u ((show A ≤ A⊔C from le_sup_left) hu),fun u hu => f u ((show C ≤ A⊔C from le_sup_right) hu)⟩
  · rintro ⟨f,g⟩ u hu
    rcases Submodule.mem_sup.mp hu with ⟨a,ha,c,hc,rfl⟩
    simp [f a ha,g c hc]

lemma ncOrthoFlip {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
    (B : LinearMap.BilinForm K W) (nondeg : B.Nondegenerate) (sym : B.IsRefl) (A C : Submodule K W) :
    B.orthogonal (A⊓C) = B.orthogonal A ⊔ B.orthogonal C := by
  have eq := congrArg B.orthogonal (ncOrthogonalSup B (B.orthogonal A) (B.orthogonal C))
  rwa [B.orthogonal_orthogonal nondeg sym A, B.orthogonal_orthogonal nondeg sym C,
    B.orthogonal_orthogonal nondeg sym (B.orthogonal A ⊔ B.orthogonal C),eq_comm] at eq

theorem ncOrthogonalIsometry {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
    (B : LinearMap.BilinForm K W) (nondeg : B.Nondegenerate) (sym : B.IsRefl) (A C : Submodule K W) :
    ncDistance (B.orthogonal A) (B.orthogonal C) = ncDistance A C := by
  unfold ncDistance
  rw [← ncOrthogonalSup,← ncOrthoFlip B nondeg sym]
  rw [LinearMap.BilinForm.finrank_orthogonal nondeg,LinearMap.BilinForm.finrank_orthogonal nondeg]
  have h := Submodule.finrank_le (A ⊔ C)
  have h' := Submodule.finrank_mono (show A⊓C ≤ A⊔C from inf_le_left.trans le_sup_left)
  omega

def ncPrintedOrthogonalDistance : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (n : ℕ) (A C : Submodule K (Fin n → K)),
    let B := ncDotForm K n
    Module.finrank K (B.orthogonal A) = n - Module.finrank K A ∧
    B.orthogonal (B.orthogonal A) = A ∧
    B.orthogonal (A⊔C) = B.orthogonal A ⊓ B.orthogonal C ∧
    B.orthogonal (A⊓C) = B.orthogonal A ⊔ B.orthogonal C ∧
    ncDistance (B.orthogonal A) (B.orthogonal C) = ncDistance A C

theorem ncProvePrintedOrthogonalDistance : ncPrintedOrthogonalDistance := by
  intro K _ _ n A C B
  have ND : B.Nondegenerate := ncDotNondegenerate K n
  have S : B.IsRefl := (ncDotIsSymm K n).isRefl
  refine ⟨?_,B.orthogonal_orthogonal ND S A,ncOrthogonalSup B A C,ncOrthoFlip B ND S A C,
    ncOrthogonalIsometry B ND S A C⟩
  rw [LinearMap.BilinForm.finrank_orthogonal ND,Module.finrank_pi,Fintype.card_fin]

def ncAttainedMinimum {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (code : Finset (Submodule K W)) (d : ℕ) : Prop :=
  ncCodeSeparation code d ∧ ∃ A∈code, ∃ B∈code, A≠B ∧ ncDistance A B=d

noncomputable def ncPrintedComplementaryCode : Prop :=
  open Classical in ∀ (K : Type) [Field K] [Fintype K] (n ℓ d : ℕ) (code : Finset (Submodule K (Fin n → K))),
    (∀ A∈code,Module.finrank K A=ℓ) → ncAttainedMinimum code d →
    let B := ncDotForm K n
    let opposite := code.image B.orthogonal
    opposite.card=code.card ∧ (∀ A∈opposite,Module.finrank K A=n-ℓ) ∧ ncAttainedMinimum opposite d

theorem ncProvePrintedComplementaryCode : ncPrintedComplementaryCode := by
  classical
  intro K _ _ n ℓ d code dimensions ⟨sep,A,hA,C,hC,ne,hd⟩ B opposite
  have ND : B.Nondegenerate := ncDotNondegenerate K n
  have S : B.IsRefl := (ncDotIsSymm K n).isRefl
  have inj : Function.Injective B.orthogonal := by
    intro a b h
    have e := congrArg B.orthogonal h
    simpa only [B.orthogonal_orthogonal ND S] using e
  have mem (a : Submodule K (Fin n → K)) (ha : a ∈ code) : B.orthogonal a∈opposite :=
    Finset.mem_image.mpr ⟨a,ha,rfl⟩
  refine ⟨Finset.card_image_of_injective _ inj,?_,?_,⟨B.orthogonal A,mem A hA,
    B.orthogonal C,mem C hC,fun eq => ne (inj eq),(ncOrthogonalIsometry B ND S A C).trans hd⟩⟩
  · intro U hU
    obtain ⟨W,hW,rfl⟩ := Finset.mem_image.mp hU
    rw [LinearMap.BilinForm.finrank_orthogonal ND, Module.finrank_pi, Fintype.card_fin,dimensions W hW]
  · intro U hU V hV hne
    obtain ⟨U',hU',rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨V',hV',rfl⟩ := Finset.mem_image.mp hV
    rw [ncOrthogonalIsometry B ND S U' V']
    exact sep U' hU' V' hV' (fun eq => hne (congrArg B.orthogonal eq))

def ncPrintedDimensionStopping : Prop :=
  ∀ (K W : Type) [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Module.Finite K W],
  ∀ (code : Finset (Submodule K W)) (D ℓ t : ℕ) (V V' E decoded : Submodule K W),
    V∈code → 0<D → (∀ A∈code,Module.finrank K A=ℓ) → ncCodeSeparation code D →
    Module.finrank K E=t →
    ((V'≤V → Module.finrank K V' = min (ℓ-t) (Module.finrank K V) → Disjoint V' E →
      ncMinimumDecoder code (V' ⊔ E) decoded → t≤(D-1)/4 → decoded=V) ∧
    (Disjoint V E → ncMinimumDecoder code (V⊔E) decoded → t≤(D-1)/2 → decoded=V))

theorem ncProvePrintedDimensionStopping : ncPrintedDimensionStopping := by
  intro K W _ _ _ _ _ code D ℓ t V V' E decoded hv hD unif hsep hE
  have hm : ncCodeMaxDim code ℓ := ⟨fun A hA => (unif A hA).le,⟨V,hv,unif V hv⟩⟩
  constructor
  · intro hsub hdim hdisj hmin hrad
    apply ncProvePrintedDecoding K W code D ℓ (ℓ-t) V V' E decoded hv hsep hm hsub hdim hdisj hmin
    rw [hE]
    omega
  · intro hdisj hd hrad
    apply (ncProvePrintedNoErrorsOrNoErasures K W code D ℓ ℓ V V' E decoded hv hsep hm).1 hdisj hd
    rw [hE]
    omega


def ncHasseGraph (K W : Type) [Field K] [AddCommGroup W] [Module K W] :
    SimpleGraph (Submodule K W) where
  Adj A B := (A ≤ B ∧ Module.finrank K B = Module.finrank K A+1) ∨
    (B ≤ A ∧ Module.finrank K A = Module.finrank K B+1)
  symm := ⟨fun {_ _} h => h.symm⟩
  loopless := ⟨fun A h => by rcases h with ⟨_,h⟩|⟨_,h⟩ <;> omega⟩

noncomputable def ncGrassmannGraph (K W : Type) [Field K] [AddCommGroup W] [Module K W] (l : ℕ) :
    SimpleGraph {A : Submodule K W // Module.finrank K A = l} where
  Adj A B := ncDistance A.val B.val = 2
  symm := ⟨fun {A B} h => by rwa [ncDistanceSymm B.val A.val]⟩
  loopless := ⟨fun A h => by
    have hn : ncDistance A.val A.val=0 := by rw [ncDistance,sup_idem,inf_idem,Nat.sub_self]
    omega⟩

lemma ncHasseAdjacentUnit {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (A B : Submodule K W) (h : (ncHasseGraph K W).Adj A B) : ncDistance A B = 1 := by
  rcases h with ⟨le,dim⟩|⟨le,dim⟩
  · rw [ncContainedDistance A B le,dim]; omega
  · rw [ncDistanceSymm A B,ncContainedDistance B A le,dim]; omega

lemma ncHasseWalkBound {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
    {A B : Submodule K W} (p : (ncHasseGraph K W).Walk A B) :
    ncDistance A B ≤ p.length := by
  induction p with
  | nil => exact Nat.le_of_eq ((ncDistanceZero _ _).2 rfl)
  | @cons A B C h path ih =>
    have b := ncDistanceTriangle A C B
    rw [ncHasseAdjacentUnit A B h] at b
    simpa only [SimpleGraph.Walk.length_cons,add_comm] using (show ncDistance A C≤path.length+1 by omega)

lemma ncExtendStep {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
    {A B : Submodule K W} (h : A < B) :
    ∃ S : Submodule K W, A ≤ S ∧ S ≤ B ∧ Module.finrank K S = Module.finrank K A+1 := by
  obtain ⟨w,hm,hn⟩ : ∃ w ∈ B, w∉ A := by
    by_contra hh
    push_neg at hh
    exact (not_le_of_gt h) hh
  refine ⟨A⊔Submodule.span K {w},le_sup_left,sup_le h.le ?_,Submodule.finrank_sup_span_singleton hn⟩
  exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hm)

lemma ncHassePathNested {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
    (A B : Submodule K W) (h : A≤B) :
    ∃ p : (ncHasseGraph K W).Walk A B, p.length = Module.finrank K B - Module.finrank K A := by
  generalize hh : Module.finrank K B - Module.finrank K A = k
  induction k generalizing A with
  | zero =>
    have leDim := Submodule.finrank_mono h
    have hd : Module.finrank K A = Module.finrank K B := by omega
    have hAB := Submodule.eq_of_le_of_finrank_eq h hd
    subst B
    exact ⟨.nil,rfl⟩
  | succ k ih =>
    have h' : A<B := by
      refine lt_of_le_of_ne h ?_
      intro e
      rw [e,Nat.sub_self] at hh
      omega
    obtain ⟨S,hs,hs',hS⟩ := ncExtendStep h'
    obtain ⟨p,e⟩ := ih S hs' (by omega)
    have hadj : (ncHasseGraph K W).Adj A S := Or.inl ⟨hs,hS⟩
    exact ⟨.cons hadj p, by simp [e]⟩

def ncPrintedHasseDistance : Prop :=
  ∀ (K W : Type) [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Module.Finite K W],
  ∀ A B : Submodule K W, (ncHasseGraph K W).dist A B = ncDistance A B

theorem ncProvePrintedHasseDistance : ncPrintedHasseDistance := by
  intro K W _ _ _ _ _ A B
  obtain ⟨left,hleft⟩ := ncHassePathNested (A⊓B) A inf_le_left
  obtain ⟨right,hright⟩ := ncHassePathNested (A⊓B) B inf_le_right
  let path := left.reverse.append right
  have pathlength : path.length = ncDistance A B := by
    simp only [path,SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_reverse,hleft,hright]
    have hA := Submodule.finrank_mono (show A⊓B≤A from inf_le_left)
    have hB := Submodule.finrank_mono (show A⊓B≤B from inf_le_right)
    have hDim := ncDistanceDim A B
    omega
  have hreach : (ncHasseGraph K W).Reachable A B := ⟨path⟩
  obtain ⟨short,hshort⟩ := hreach.exists_walk_length_eq_dist
  refine le_antisymm ?_ ?_
  · rw [← pathlength]; exact SimpleGraph.dist_le path
  · rw [← hshort]; exact ncHasseWalkBound short
lemma ncExtendToRank {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
    (A B : Submodule K W) (h : A ≤ B) (l : ℕ)
    (lo : Module.finrank K A ≤ l) (hi : l≤Module.finrank K B) :
    ∃ Z : Submodule K W, A≤Z ∧ Z≤B ∧ Module.finrank K Z = l := by
  generalize hg : l - Module.finrank K A = k
  induction k generalizing A with
  | zero => exact ⟨A,le_rfl,h,by omega⟩
  | succ k ih =>
    have lt : A<B := by
      refine lt_of_le_of_ne h ?_
      intro e
      rw [e] at hg
      omega
    obtain ⟨S,hAs,hSb,hd⟩ := ncExtendStep lt
    obtain ⟨Z,hSz,hZb,hez⟩ := ih S hSb (by omega) (by omega)
    exact ⟨Z,hAs.trans hSz,hZb,hez⟩

lemma ncExchangeIntersection {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    {S A : Submodule K W} (inc : S≤A) {v : W} (outside : v∉A) :
    A ⊓ (S⊔Submodule.span K {v}) = S := by
  apply le_antisymm
  · intro x hx
    have hxA : x∈A := hx.1
    obtain ⟨s,hs,y,hy,rfl⟩ := Submodule.mem_sup.mp hx.2
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hav : a • v ∈ A := by
      have hsub := A.sub_mem hxA (inc hs : s∈A)
      simpa only [add_sub_cancel_left] using hsub
    by_cases haz : a=0
    · simpa [haz] using hs
    · have vA := A.smul_mem a⁻¹ hav
      rw [smul_smul,inv_mul_cancel₀ haz,one_smul] at vA
      exact (outside vA).elim
  · exact le_inf inc le_sup_left

lemma ncGrassExchange {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
    (l : ℕ) (A B : {U : Submodule K W // Module.finrank K U=l}) (ne : A≠B) :
    ∃ C : {U : Submodule K W // Module.finrank K U=l}, (ncGrassmannGraph K W l).Adj A C ∧
      Module.finrank K ↥(A.val ⊓ B.val) < Module.finrank K ↥(C.val ⊓ B.val) := by
  have hAB : A.val≠B.val := fun h => ne (Subtype.ext h)
  have he : A.val ⊓ B.val < A.val := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro he
    exact hAB (Submodule.eq_of_le_of_finrank_eq (he ▸ (show A.val⊓B.val≤B.val from inf_le_right))
      (A.property.trans B.property.symm))
  have hDim := Submodule.finrank_lt_finrank_of_lt he
  have hl := A.property
  obtain ⟨S,his,hs,hdS⟩ := ncExtendToRank (A.val⊓B.val) A.val inf_le_left (l-1) (by omega) (by omega)
  obtain ⟨v,hv,hvA⟩ : ∃ v ∈ B.val, v ∉ A.val := by
    by_contra hn
    push_neg at hn
    exact hAB (Submodule.eq_of_le_of_finrank_eq (show B.val≤A.val from hn)
      (B.property.trans A.property.symm)).symm
  let V := Submodule.span K {v}
  have hnot : v∉S := fun h => hvA (hs h)
  have hC : Module.finrank K ↥(S⊔V)=l := by
    rw [Submodule.finrank_sup_span_singleton hnot]
    omega
  let C := (⟨S⊔V,hC⟩ : {U : Submodule K W // Module.finrank K U=l})
  refine ⟨C,?_,?_⟩
  · change ncDistance A.val C.val=2
    have hI : A.val ⊓ C.val = S := ncExchangeIntersection hs hvA
    have e := ncDistanceDim A.val C.val
    rw [hI,hdS,hl,C.property] at e
    omega
  · have hV : V≤B.val := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)
    have hsub : (A.val⊓B.val)⊔V ≤ C.val⊓B.val :=
      le_inf (sup_le (his.trans le_sup_left) le_sup_right) (sup_le inf_le_right hV)
    have m := Submodule.finrank_mono hsub
    have hvI : v ∉ A.val⊓B.val := fun h => hvA h.1
    rw [Submodule.finrank_sup_span_singleton hvI] at m
    omega

lemma ncGrassWalkLower {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
    {l : ℕ} {A B : {U : Submodule K W // Module.finrank K U=l}}
    (p : (ncGrassmannGraph K W l).Walk A B) : ncDistance A.val B.val ≤ 2*p.length := by
  induction p with
  | nil => simp only [SimpleGraph.Walk.length_nil, mul_zero]; exact Nat.le_of_eq ((ncDistanceZero _ _).2 rfl)
  | @cons A B C h p ih =>
    have b := ncDistanceTriangle A.val C.val B.val
    have h2 : ncDistance A.val B.val=2 := h
    rw [h2] at b
    simp only [SimpleGraph.Walk.length_cons]
    omega

lemma ncGrassWalkUpper {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
    (l : ℕ) (A B : {U : Submodule K W // Module.finrank K U=l}) :
    ∃ w : (ncGrassmannGraph K W l).Walk A B, w.length ≤ l-Module.finrank K ↥(A.val⊓B.val) := by
  generalize he : l-Module.finrank K ↥(A.val⊓B.val)=s
  induction s using Nat.strongRecOn generalizing A with
  | ind k ih =>
    by_cases h : A=B
    · subst B
      exact ⟨.nil,by simp⟩
    · obtain ⟨C,hAdj,Cinc⟩ := ncGrassExchange l A B h
      have mon : Module.finrank K ↥(C.val⊓B.val) ≤ l :=
        (Submodule.finrank_mono (show C.val⊓B.val≤B.val from inf_le_right)).trans B.property.le
      let m := l-Module.finrank K ↥(C.val⊓B.val)
      have mlt : m<k := by dsimp [m]; omega
      obtain ⟨w,hW⟩ := ih m mlt C rfl
      exact ⟨.cons hAdj w,by simp only [SimpleGraph.Walk.length_cons]; omega⟩

def ncPrintedGrassmannDistance : Prop :=
  ∀ (K W : Type) [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Module.Finite K W],
  ∀ (l : ℕ) (A B : {U : Submodule K W // Module.finrank K U=l}),
    ncDistance A.val B.val = 2*(ncGrassmannGraph K W l).dist A B

theorem ncProvePrintedGrassmannDistance : ncPrintedGrassmannDistance := by
  intro K W _ _ _ _ _ l A B
  obtain ⟨p,hp⟩ := ncGrassWalkUpper l A B
  have hreach : (ncGrassmannGraph K W l).Reachable A B := ⟨p⟩
  obtain ⟨r,hr⟩ := hreach.exists_walk_length_eq_dist
  have hlow := ncGrassWalkLower r
  rw [hr] at hlow
  have hqu := SimpleGraph.dist_le p
  have e := ncDistanceDim A.val B.val
  rw [A.property,B.property] at e
  have hb := (Submodule.finrank_mono (show A.val⊓B.val≤B.val from inf_le_right)).trans B.property.le
  omega

def ncPrintedGrassmannScheme : Prop :=
  ∀ (K W : Type) [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Module.Finite K W],
    ∀ (ℓ i j k : ℕ), ℓ ≤ Module.finrank K W → ∃ c : ℕ,
    ∀ A B : Submodule K W, Module.finrank K A = ℓ → Module.finrank K B = ℓ →
      ncDistance A B = 2*k →
      Nat.card {C : Submodule K W // Module.finrank K C = ℓ ∧
        ncDistance A C = 2*i ∧ ncDistance C B = 2*j} = c


open scoped BigOperators

noncomputable def nkGaussian (q n ell : ℕ) : ℝ :=
  if ell ≤ n then
    ∏ i ∈ Finset.range ell, ((q : ℝ)^(n-ell+(i+1))-1) / ((q:ℝ)^(i+1)-1)
  else 0

@[simp] theorem nkGaussianZero (q n : ℕ) : nkGaussian q n 0 = 1 := by simp [nkGaussian]

theorem nkHalfProductLower (k : ℕ) (hk : 0 < k) :
    1/4 + (1/2:ℝ)^(k+1) ≤ ∏ i ∈ Finset.range k, (1-(1/2:ℝ)^(i+1)) := by
  rcases k with _ | k
  · omega
  clear hk
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ]
    let a := (1/2:ℝ)^(k+2)
    have nonneg : 0 ≤ a := by positivity
    have quarter : a ≤ 1/4 := by
      change (1/2:ℝ)^(k+2) ≤ 1/4
      rw [show (1/4:ℝ) = (1/2:ℝ)^2 by norm_num]
      exact (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).2 (by omega)
    have guard : 0 ≤ 1-a := by linarith
    have step := mul_le_mul_of_nonneg_right ih guard
    have hpow : (1/2:ℝ)^(k+1+1+1) = a/2 := by
      change (1/2:ℝ)^((k+2)+1) = _
      rw [pow_succ]; ring
    change 1/4 + (1/2:ℝ)^(k+1+1+1) ≤ (∏ i ∈ Finset.range (k+1), (1-(1/2:ℝ)^(i+1))) * (1-a)
    rw [hpow]
    have z : 0 ≤ a*(1/4-a) := mul_nonneg nonneg (by linarith)
    have step' : (1/4+a)*(1-a) ≤ _ := step
    nlinarith [z,step']

theorem nkGeometricDenominator (q ell : ℕ) (hq : 2 ≤ q) (he : 0 < ell) :
    1/4 < ∏ i ∈ Finset.range ell, (1-((q:ℝ)⁻¹)^(i+1)) := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have rinv : (q:ℝ)⁻¹ ≤ 1/2 := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hq'
    simpa [one_div] using hh
  have pow_nonneg (i : ℕ) : 0 ≤ (1/2:ℝ)^(i+1) := by positivity
  have factor_nonneg (i : ℕ) : 0 ≤ 1-(1/2:ℝ)^(i+1) :=
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have comp :
      (∏ i ∈ Finset.range ell, (1-(1/2:ℝ)^(i+1))) ≤
      ∏ i ∈ Finset.range ell, (1-((q:ℝ)⁻¹)^(i+1)) := by
    apply Finset.prod_le_prod₀ (fun i _ => factor_nonneg i)
    intro i _
    exact sub_le_sub_left (pow_le_pow_left₀ (by positivity) rinv _) 1
  exact (lt_add_of_pos_right (1/4:ℝ) (by positivity : 0 < (1/2:ℝ)^(ell+1))).trans_le
    ((nkHalfProductLower ell he).trans comp)

theorem nkGaussianNormalized (q n ell : ℕ) (hq : 2 ≤ q) (he : ell ≤ n) :
    nkGaussian q n ell / (q:ℝ)^(ell*(n-ell)) =
    ∏ i ∈ Finset.range ell, (1-((q:ℝ)⁻¹)^(n-ell+(i+1))) / (1-((q:ℝ)⁻¹)^(i+1)) := by
  have hq' : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have qnonzero : (q:ℝ) ≠ 0 := by positivity
  have hf (i : ℕ) :
      (((q:ℝ)^(n-ell+(i+1))-1) / ((q:ℝ)^(i+1)-1)) =
      (q:ℝ)^(n-ell) * ((1-((q:ℝ)⁻¹)^(n-ell+(i+1))) / (1-((q:ℝ)⁻¹)^(i+1))) := by
    let a := (q:ℝ)^(n-ell)
    let b := (q:ℝ)^(i+1)
    have ha : a ≠ 0 := pow_ne_zero _ qnonzero
    have hb : (1:ℝ) < b := one_lt_pow₀ hq' (by omega)
    have hb0 : b ≠ 0 := by linarith
    have d : b-1 ≠ 0 := by linarith
    have d' : 1-b⁻¹ ≠ 0 := by
      have h := inv_lt_one_of_one_lt₀ hb
      linarith
    rw [inv_pow,inv_pow,show (q:ℝ)^(n-ell+(i+1)) = a*b from pow_add _ _ _]
    change (a*b-1)/(b-1) = a*((1-(a*b)⁻¹)/(1-b⁻¹))
    field_simp [ha,hb0,d,d']
    <;> ring
  simp only [nkGaussian,if_pos he,hf,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range]
  rw [← pow_mul,Nat.mul_comm (n-ell) ell, mul_div_cancel_left₀]
  positivity

theorem nkGaussianNormBounds (q n ell : ℕ) (hq : 2 ≤ q) (h0 : 0 < ell) (h1 : ell < n) :
    1 < nkGaussian q n ell / (q:ℝ)^(ell*(n-ell)) ∧
    nkGaussian q n ell / (q:ℝ)^(ell*(n-ell)) < 4 := by
  rw [nkGaussianNormalized q n ell hq h1.le]
  let r := (q:ℝ)⁻¹
  have rpos : 0 < r := by dsimp [r]; positivity
  have rlt : r < 1 := by
    dsimp [r]
    apply inv_lt_one_of_one_lt₀
    exact_mod_cast (show 1 < q by omega)
  have den (i : ℕ) : 0 < 1-r^(i+1) :=
    sub_pos.mpr (pow_lt_one₀ rpos.le rlt (by omega))
  have num (i : ℕ) : 0 < 1-r^(n-ell+(i+1)) :=
    sub_pos.mpr (pow_lt_one₀ rpos.le rlt (by omega))
  change (1 < ∏ i ∈ Finset.range ell, (1-r^(n-ell+(i+1)))/(1-r^(i+1))) ∧
    (∏ i ∈ Finset.range ell, (1-r^(n-ell+(i+1)))/(1-r^(i+1))) < 4
  constructor
  · have fac (i : ℕ) (hi : i ∈ Finset.range ell) :
        1 < (1-r^(n-ell+(i+1)))/(1-r^(i+1)) := by
      apply (lt_div_iff₀ (den i)).2
      have hpow : r^(n-ell+(i+1)) < r^(i+1) :=
        pow_lt_pow_right_of_lt_one₀ rpos rlt (by omega)
      linarith
    simpa using Finset.prod_lt_prod_of_nonempty₀
      (f := fun _ => (1:ℝ)) (fun i (_ : i ∈ Finset.range ell) => zero_lt_one)
      fac ⟨0,Finset.mem_range.2 h0⟩
  · rw [Finset.prod_div_distrib]
    have du : (1/4:ℝ) < ∏ i ∈ Finset.range ell, (1-r^(i+1)) :=
      nkGeometricDenominator q ell hq h0
    have nu : ∏ i ∈ Finset.range ell, (1-r^(n-ell+(i+1))) ≤ 1 := by
      apply Finset.prod_le_one₀ (fun i _ => (num i).le)
      intro i _
      exact sub_le_self _ (by positivity)
    apply (div_lt_iff₀ (show 0 < _ by linarith)).2
    linarith

noncomputable def nkThetaShape (q n ell : ℕ) : ℝ :=
  let w := (ell:ℝ)/n
  (q:ℝ)^((n:ℝ)^2*w*(1-w))

theorem nkThetaShapeEq (q n ell : ℕ) (h0 : 0 < n) (h1 : ell ≤ n) :
    nkThetaShape q n ell = (q:ℝ)^(ell*(n-ell)) := by
  change (q:ℝ)^((n:ℝ)^2*((ell:ℝ)/(n:ℝ))*(1-((ell:ℝ)/(n:ℝ)))) = _
  have hn : (n:ℝ) ≠ 0 := by positivity
  have hx : (n:ℝ)^2*((ell:ℝ)/(n:ℝ))*(1-((ell:ℝ)/(n:ℝ))) =
      (((ell*(n-ell)):ℕ):ℝ) := by
    push_cast [Nat.cast_sub h1]
    field_simp
    <;> ring
  rw [hx,Real.rpow_natCast]

def nkPrintedGaussian : Prop :=
  (∀ (q n ell : ℕ), 2 ≤ q → 0 < ell → ell < n →
    1 < nkGaussian q n ell / (q:ℝ)^(ell*(n-ell)) ∧
    nkGaussian q n ell / (q:ℝ)^(ell*(n-ell)) < 4) ∧
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (q n ell : ℕ), 2 ≤ q → 0 < ell → ell < n →
      c*nkThetaShape q n ell ≤ nkGaussian q n ell ∧
      nkGaussian q n ell ≤ C*nkThetaShape q n ell

theorem nkProvePrintedGaussian : nkPrintedGaussian := by
  refine ⟨nkGaussianNormBounds,1,4,by norm_num,by norm_num,?_⟩
  intro q n ell hq hl hn
  rw [nkThetaShapeEq q n ell (by omega) hn.le]
  have pos : (0:ℝ) < (q:ℝ)^(ell*(n-ell)) := by positivity
  obtain ⟨lo,hi⟩ := nkGaussianNormBounds q n ell hq hl hn
  exact ⟨le_of_lt ((lt_div_iff₀ pos).1 lo),le_of_lt ((div_lt_iff₀ pos).1 hi)⟩

open Submodule

def nkConstantDim {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (C : Finset (Submodule K W)) (ell : ℕ) : Prop :=
  ∀ U ∈ C, Module.finrank K U = ell

def nkExactMin {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (C : Finset (Submodule K W)) (D : ℕ) : Prop :=
  ncCodeSeparation C D ∧ ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ ncDistance A B = D

theorem nkExistsSubmoduleOfDim {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] (V : Submodule K W) (k : ℕ) (h : k ≤ Module.finrank K V) :
    ∃ U : Submodule K W, U ≤ V ∧ Module.finrank K U = k := by
  classical
  let b := Module.finBasis K V
  let f : Fin k → V := fun i => b (Fin.castLE h i)
  have f_ind : LinearIndependent K f :=
    b.linearIndependent.comp (Fin.castLE h) (Fin.castLE_injective h)
  have ind : LinearIndependent K (V.subtype ∘ f) :=
    f_ind.map' V.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  refine ⟨Submodule.span K (Set.range (V.subtype ∘ f)), Submodule.span_le.2 ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (f i).property
  · simpa using finrank_span_eq_card ind

def nkPunctureRule {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (C : Finset (Submodule K W)) (ell : ℕ) (H : Submodule K W)
    (f : Submodule K W → Submodule K W) : Prop :=
  ∀ U ∈ C, f U ≤ U ⊓ H ∧ Module.finrank K (f U) = ell-1

theorem nkPunctureExists {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] (C : Finset (Submodule K W)) (N ell : ℕ)
    (H : Submodule K W) (dim : Module.finrank K W = N) (hN : 0 < N)
    (codim : Module.finrank K H = N-1) (cDim : nkConstantDim C ell) :
    ∃ f, nkPunctureRule C ell H f := by
  classical
  have candidates (U : Submodule K W) (mem : U ∈ C) :
      ∃ A : Submodule K W, A ≤ U ⊓ H ∧ Module.finrank K A = ell-1 := by
    apply nkExistsSubmoduleOfDim
    have eq := Submodule.finrank_sup_add_finrank_inf_eq U H
    have sup_leW : Module.finrank K ↥(U⊔H) ≤ N := by rw [← dim]; exact Submodule.finrank_le _
    have du := cDim U mem
    omega
  let f (U : Submodule K W) :=
    if h : U ∈ C then Classical.choose (candidates U h) else ⊥
  refine ⟨f,?_⟩
  intro U mem
  have eqF : f U = Classical.choose (candidates U mem) := dif_pos mem
  rw [eqF]
  exact Classical.choose_spec (candidates U mem)

lemma nkPuncturedPairDistance {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] (U V U' V' : Submodule K W) (ell : ℕ)
    (du : Module.finrank K U = ell) (dv : Module.finrank K V = ell)
    (du' : Module.finrank K U' = ell-1) (dv' : Module.finrank K V' = ell-1)
    (hu : U' ≤ U) (hv : V' ≤ V) :
    ncDistance U V - 2 ≤ ncDistance U' V' := by
  have e₁ := ncDistanceDim U V
  have e₂ := ncDistanceDim U' V'
  have int := Submodule.finrank_mono (inf_le_inf hu hv)
  omega

theorem nkPuncturePreserves {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] [DecidableEq (Submodule K W)] (C : Finset (Submodule K W))
    (ell D : ℕ) (H : Submodule K W) (cDim : nkConstantDim C ell)
    (sep : ncCodeSeparation C D) (large : 2 < D) (f : Submodule K W → Submodule K W)
    (rule : nkPunctureRule C ell H f) :
    (C.image f).card = C.card ∧ (∀ U ∈ C.image f, U ≤ H) ∧
    nkConstantDim (C.image f) (ell-1) ∧ ncCodeSeparation (C.image f) (D-2) := by
  have bound (U : Submodule K W) (um : U ∈ C) (V : Submodule K W) (vm : V ∈ C)
      (ne : U ≠ V) : D-2 ≤ ncDistance (f U) (f V) :=
    (Nat.sub_le_sub_right (sep U um V vm ne) 2).trans
      (nkPuncturedPairDistance U V (f U) (f V) ell (cDim U um) (cDim V vm)
        (rule U um).2 (rule V vm).2 ((rule U um).1.trans inf_le_left)
        ((rule V vm).1.trans inf_le_left))
  have inj : Set.InjOn f (C : Set (Submodule K W)) := by
    intro U um V vm eq
    by_contra ne
    have h := bound U um V vm ne
    rw [eq, (ncDistanceZero (f V) (f V)).mpr rfl] at h
    omega
  refine ⟨Finset.card_image_of_injOn inj,?_,?_,?_⟩
  · intro U um
    rcases Finset.mem_image.1 um with ⟨V,vm,rfl⟩
    exact (rule V vm).1.trans inf_le_right
  · intro U um
    rcases Finset.mem_image.1 um with ⟨V,vm,rfl⟩
    exact (rule V vm).2
  · intro U um V vm ne
    rcases Finset.mem_image.1 um with ⟨A,am,rfl⟩
    rcases Finset.mem_image.1 vm with ⟨B,bm,rfl⟩
    exact bound A am B bm (fun h => ne (congrArg f h))

noncomputable def nkPrintedPuncture : Prop := by
  classical
  exact ∀ (K W : Type) [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Module.Finite K W],
    ∀ (C : Finset (Submodule K W)) (N ell D : ℕ) (H : Submodule K W),
      Module.finrank K W = N → 0 < N → Module.finrank K H = N-1 →
      nkConstantDim C ell → nkExactMin C D → 2 < D →
      (∃ f, nkPunctureRule C ell H f) ∧
      ∀ f, nkPunctureRule C ell H f →
        (C.image f).card = C.card ∧ (∀ U ∈ C.image f, U ≤ H) ∧
        nkConstantDim (C.image f) (ell-1) ∧
        ∃ D', nkExactMin (C.image f) D' ∧ D-2 ≤ D'

theorem nkProvePrintedPuncture : nkPrintedPuncture := by
  classical
  intro K W _ _ _ _ _ C N ell D H dim npos codim cDim exactMin large
  refine ⟨nkPunctureExists C N ell H dim npos codim cDim, ?_⟩
  intro f rule
  have ⟨card,ambient,newDim,sep⟩ := nkPuncturePreserves C ell D H cDim exactMin.1 large f rule
  refine ⟨card,ambient,newDim,?_⟩
  let Pairs : Finset (Submodule K W × Submodule K W) :=
    ((C.image f) ×ˢ (C.image f)).filter (fun p => p.1 ≠ p.2)
  have hn : Pairs.Nonempty := by
    obtain ⟨U,um,V,vm,ne,hd⟩ := exactMin.2
    have um' : f U ∈ C.image f := Finset.mem_image_of_mem f um
    have vm' : f V ∈ C.image f := Finset.mem_image_of_mem f vm
    have ne' : f U ≠ f V := by
      intro eq
      have drop := nkPuncturedPairDistance U V (f U) (f V) ell (cDim U um) (cDim V vm)
        (rule U um).2 (rule V vm).2 ((rule U um).1.trans inf_le_left)
        ((rule V vm).1.trans inf_le_left)
      rw [hd,eq,(ncDistanceZero (f V) (f V)).mpr rfl] at drop
      omega
    exact ⟨(f U,f V),by simp [Pairs,um',vm',ne']⟩
  obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image Pairs (fun t => ncDistance t.1 t.2) hn
  have hm : p.1 ∈ C.image f ∧ p.2 ∈ C.image f ∧ p.1 ≠ p.2 := by
    simpa [Pairs,and_assoc] using hp
  refine ⟨ncDistance p.1 p.2,⟨?_,p.1,hm.1,p.2,hm.2.1,hm.2.2,rfl⟩,sep p.1 hm.1 p.2 hm.2.1 hm.2.2⟩
  intro A am B bm ne
  exact hmin (A,B) (by simp [Pairs,am,bm,ne])

open scoped BigOperators

def nkGrassmann {K W : Type} [Field K] [AddCommGroup W] [Module K W] (ell : ℕ) :=
  {U : Submodule K W // Module.finrank K U = ell}

def nkSphere {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (V : Submodule K W) (ell t : ℕ) :=
  {U : Submodule K W // Module.finrank K U = ell ∧ ncDistance U V ≤ 2*t}

theorem nkSphereZero {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] (V : Submodule K W) (ell : ℕ) (vd : Module.finrank K V = ell) :
    Nat.card (nkSphere V ell 0) = 1 := by
  letI : Unique (nkSphere V ell 0) :=
    { default := ⟨V,vd,by simp [(ncDistanceZero V V).mpr rfl]⟩
      uniq := by
        intro w
        apply Subtype.ext
        apply (ncDistanceZero w.val V).mp
        have h := w.property.2
        omega }
  exact Nat.card_unique

def nkPrintedSphereSize : Prop :=
  ∀ (K W : Type) [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Module.Finite K W],
    ∀ (N ell t : ℕ) (V : Submodule K W),
      Module.finrank K W = N → Module.finrank K V = ell → t ≤ ell →
      (Nat.card (nkSphere V ell t):ℝ) =
        ∑ i ∈ Finset.range (t+1), (Fintype.card K:ℝ)^(i^2) *
          nkGaussian (Fintype.card K) ell i * nkGaussian (Fintype.card K) (N-ell) i

noncomputable def nkPrintedPackingCovering : Prop :=
  ∀ (K W : Type) [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Module.Finite K W],
    ∀ (N ell t D : ℕ) (V : Submodule K W) (C : Finset (Submodule K W)),
      Module.finrank K W = N → Module.finrank K V = ell → 0 < t → t ≤ ell →
      nkConstantDim C ell → nkExactMin C D → 2*t ≤ D →
      let q := Fintype.card K
      let s := (t-1)/2
      let u := (Nat.card (nkSphere V ell s):ℝ)
      let v := (Nat.card (nkSphere V ell (t-1)):ℝ)
      (C.card:ℝ) ≤ (Nat.card (nkGrassmann (K := K) (W := W) ell):ℝ)/u ∧
      (Nat.card (nkGrassmann (K := K) (W := W) ell):ℝ)/u = nkGaussian q N ell/u ∧
      nkGaussian q N ell/u <
        nkGaussian q N ell / ((q:ℝ)^(s^2)*nkGaussian q ell s*nkGaussian q (N-ell) s) ∧
      nkGaussian q N ell / ((q:ℝ)^(s^2)*nkGaussian q ell s*nkGaussian q (N-ell) s) <
        4*(q:ℝ)^((ell-s)*(N-s-ell)) ∧
      ∃ C' : Finset (Submodule K W), nkConstantDim C' ell ∧ ncCodeSeparation C' (2*t) ∧
        (Nat.card (nkGrassmann (K := K) (W := W) ell):ℝ)/v ≤ (C'.card:ℝ) ∧
        (Nat.card (nkGrassmann (K := K) (W := W) ell):ℝ)/v = nkGaussian q N ell/v ∧
        nkGaussian q N ell /
          (((t-1 : ℕ):ℝ)*(q:ℝ)^((t-1)^2)*nkGaussian q ell t*nkGaussian q (N-ell) (t-1)) <
          nkGaussian q N ell/v ∧
        (1/((16:ℝ)*t))*(q:ℝ)^((ell-t+1)*(N-t-ell+1)) <
          nkGaussian q N ell /
            (((t-1 : ℕ):ℝ)*(q:ℝ)^((t-1)^2)*nkGaussian q ell t*nkGaussian q (N-ell) (t-1))

theorem nkSphereZeroRefutesStrictBound (q n ell : ℕ) {K W : Type} [Field K] [AddCommGroup W]
    [Module K W] [Module.Finite K W] (V : Submodule K W) (vd : Module.finrank K V = ell) :
    ¬ nkGaussian q n ell/(Nat.card (nkSphere V ell 0):ℝ) <
      nkGaussian q n ell / ((q:ℝ)^(0^2 : ℕ)*nkGaussian q ell 0*nkGaussian q (n-ell) 0) := by
  rw [nkSphereZero V ell vd]
  simp

theorem nkRefutePrintedPackingCovering : ¬ nkPrintedPackingCovering := by
  classical
  intro H
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  let K := ZMod 2
  let W := K × K
  let in₁ : K →ₗ[K] W := LinearMap.inl K K K
  let in₂ : K →ₗ[K] W := LinearMap.inr K K K
  let A := LinearMap.range in₁
  let B := LinearMap.range in₂
  have n : Module.finrank K W = 2 := by simp [W,Module.finrank_prod]
  have ra : Module.finrank K A = 1 := by
    rw [← (LinearEquiv.ofInjective in₁ (by intro u v h; exact congrArg Prod.fst h)).finrank_eq]
    exact Module.finrank_self K
  have rb : Module.finrank K B = 1 := by
    rw [← (LinearEquiv.ofInjective in₂ (by intro u v h; exact congrArg Prod.snd h)).finrank_eq]
    exact Module.finrank_self K
  have ne : A ≠ B := by
    intro h
    have m : in₁ 1 ∈ B := h ▸ LinearMap.mem_range_self in₁ 1
    obtain ⟨b,e⟩ := m
    have z := congrArg Prod.fst e
    change (0:K) = 1 at z
    exact zero_ne_one z
  have meet : A ⊓ B = ⊥ := by
    apply le_antisymm _ bot_le
    rintro w ⟨wa,wb⟩
    obtain ⟨a,pa⟩ := wa
    obtain ⟨b,pb⟩ := wb
    have eq : (a,0) = ((0:K),b) := pa.trans pb.symm
    have z : a = 0 := congrArg Prod.fst eq
    change w = 0
    rw [← pa,z,map_zero]
  have d : ncDistance A B = 2 := by
    have e := ncDistanceDim A B
    rw [ra,rb,meet] at e
    simp at e
    omega
  let C : Finset (Submodule K W) := {A,B}
  have dimC : nkConstantDim C 1 := by
    intro U mem
    have hh : U=A ∨ U=B := by simpa [C] using mem
    rcases hh with rfl | rfl <;> assumption
  have distC : nkExactMin C 2 := by
    have ma : A ∈ C := by simp [C]
    have mb : B ∈ C := by simp [C]
    refine ⟨?_,A,ma,B,mb,ne,d⟩
    intro U um V vm uv
    have mU : U=A ∨ U=B := by simpa [C] using um
    have mV : V=A ∨ V=B := by simpa [C] using vm
    rcases mU with rfl | rfl <;> rcases mV with rfl | rfl
    · exact False.elim (uv rfl)
    · exact d.ge
    · rw [ncDistanceSymm B A,d]
    · exact False.elim (uv rfl)
  have result := H K W 2 1 1 2 A C n ra (by decide) (by decide) dimC distC (by decide)
  have strict := result.2.2.1
  exact nkSphereZeroRefutesStrictBound (Fintype.card K) 2 1 A ra strict

open scoped BigOperators
open Submodule

abbrev NkIndependent (K W : Type) [Field K] [AddCommGroup W] [Module K W] (ell : ℕ) :=
  {f : Fin ell → W // LinearIndependent K f}

noncomputable def nkSpanOfIndependent {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] {ell : ℕ} (s : NkIndependent K W ell) :
    nkGrassmann (K := K) (W := W) ell :=
  ⟨Submodule.span K (Set.range s.val),by simpa using finrank_span_eq_card s.property⟩

noncomputable def nkIndepSpanFiberEquiv {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] (ell : ℕ) (U : nkGrassmann (K := K) (W := W) ell) :
    {s : NkIndependent K W ell // nkSpanOfIndependent s = U} ≃ NkIndependent K U.val ell := by
  classical
  let lift (s : {s : NkIndependent K W ell // nkSpanOfIndependent s = U}) (i : Fin ell) : U.val :=
    ⟨s.val.val i, by
      have eq : Submodule.span K (Set.range s.val.val) = U.val := congrArg Subtype.val s.property
      rw [← eq]
      exact Submodule.subset_span (Set.mem_range_self i)⟩
  let embed (s : NkIndependent K U.val ell) : NkIndependent K W ell :=
    ⟨U.val.subtype ∘ s.val, s.property.map' U.val.subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)⟩
  have embedSpan (s : NkIndependent K U.val ell) : nkSpanOfIndependent (embed s) = U := by
    apply Subtype.ext
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.2
      rintro _ ⟨i,rfl⟩
      exact (s.val i).property
    · have e := finrank_span_eq_card (embed s).property
      exact (e.trans (Fintype.card_fin ell)).trans U.property.symm
  exact
    { toFun := fun s => ⟨lift s,LinearIndependent.of_comp U.val.subtype s.val.property⟩
      invFun := fun s => ⟨embed s,embedSpan s⟩
      left_inv := fun s => Subtype.ext (Subtype.ext (funext (fun i => rfl)))
      right_inv := fun s => Subtype.ext (funext (fun i => Subtype.ext rfl)) }

theorem nkNatCardIndependentGrassmann {K W : Type} [Field K] [Fintype K] [AddCommGroup W]
    [Module K W] [Module.Finite K W] (ell : ℕ) :
    Nat.card (NkIndependent K W ell) =
      Nat.card (nkGrassmann (K := K) (W := W) ell) *
        ∏ i : Fin ell, ((Fintype.card K)^ell - (Fintype.card K)^i.val) := by
  classical
  letI : Finite W := Finite.of_injective (Module.finBasis K W).equivFun
    (Module.finBasis K W).equivFun.injective
  letI : Finite (Submodule K W) := Finite.of_injective
    (fun V : Submodule K W => fun w : W => decide (w ∈ V)) (by
      intro A B h
      ext x
      have e := congrFun h x
      by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> simp_all)
  letI : Finite (nkGrassmann (K := K) (W := W) ell) :=
    Finite.of_injective (fun x => x.val) Subtype.val_injective
  letI : Fintype (nkGrassmann (K := K) (W := W) ell) := Fintype.ofFinite _
  letI (U : nkGrassmann (K := K) (W := W) ell) :
      Fintype {s : NkIndependent K W ell // nkSpanOfIndependent s = U} := Fintype.ofFinite _
  letI : Fintype (NkIndependent K W ell) := Fintype.ofFinite _
  have size (U : nkGrassmann (K := K) (W := W) ell) :
      Nat.card {s : NkIndependent K W ell // nkSpanOfIndependent s = U} =
        ∏ i : Fin ell, (Fintype.card K ^ ell - Fintype.card K ^ i.val) := by
    rw [Nat.card_congr (nkIndepSpanFiberEquiv ell U)]
    rw [card_linearIndependent (K := K) (V := U.val) (by rw [U.property]), U.property]
  calc
    _ = ∑ U : nkGrassmann (K := K) (W := W) ell,
        Nat.card {s : NkIndependent K W ell // nkSpanOfIndependent s = U} := by
      rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (fun s : NkIndependent K W ell =>
        nkSpanOfIndependent s)), Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp [Nat.card_eq_fintype_card]
    _ = ∑ _U : nkGrassmann (K := K) (W := W) ell,
        ∏ i : Fin ell, (Fintype.card K ^ ell - Fintype.card K ^ i.val) :=
      Finset.sum_congr rfl (fun U _ => size U)
    _ = _ := by simp [Nat.card_eq_fintype_card,nsmul_eq_mul]

theorem nkGaussianProductRatio (q n ell : ℕ) (hq : 2 ≤ q) (h : ell ≤ n) :
    nkGaussian q n ell =
      (∏ i : Fin ell, ((q:ℝ)^n - (q:ℝ)^i.val)) /
        (∏ i : Fin ell, ((q:ℝ)^ell - (q:ℝ)^i.val)) := by
  rw [← Finset.prod_div_distrib]
  let f (i : ℕ) := ((q:ℝ)^n - (q:ℝ)^i) / ((q:ℝ)^ell - (q:ℝ)^i)
  change nkGaussian q n ell = ∏ i : Fin ell, f i.val
  rw [Fin.prod_univ_eq_prod_range f ell]
  unfold f
  unfold nkGaussian
  rw [if_pos h,← Finset.prod_range_reflect]
  apply Finset.prod_congr rfl
  intro i hi
  have ilt := Finset.mem_range.mp hi
  rw [show n-ell+(ell-1-i+1)=n-i by omega,show ell-1-i+1=ell-i by omega]
  have a : (q:ℝ)^n = (q:ℝ)^i*(q:ℝ)^(n-i) := by rw [← pow_add, Nat.add_sub_of_le (ilt.le.trans h)]
  have b : (q:ℝ)^ell = (q:ℝ)^i*(q:ℝ)^(ell-i) := by rw [← pow_add,Nat.add_sub_of_le ilt.le]
  rw [a,b,← mul_sub_one,← mul_sub_one]
  exact (mul_div_mul_left _ _ (by positivity)).symm

theorem nkGrassmannCount {K W : Type} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] (ell : ℕ) (h : ell ≤ Module.finrank K W) :
    (Nat.card (nkGrassmann (K := K) (W := W) ell):ℝ) = nkGaussian (Fintype.card K) (Module.finrank K W) ell := by
  classical
  let n := Module.finrank K W
  let q := Fintype.card K
  have hk : 1 < q := Fintype.one_lt_card
  have hkr : (1:ℝ) < q := by exact_mod_cast hk
  letI : Finite W := Finite.of_injective (Module.finBasis K W).equivFun
    (Module.finBasis K W).equivFun.injective
  have e := nkNatCardIndependentGrassmann (K := K) (W := W) ell
  rw [card_linearIndependent (K := K) (V := W) h] at e
  change (∏ i : Fin ell, (q^n - q^i.val)) =
    Nat.card (nkGrassmann (K := K) (W := W) ell) * ∏ i : Fin ell, (q^ell - q^i.val) at e
  have er := congrArg (fun t : ℕ => (t:ℝ)) e
  have castN (i : Fin ell) :
      ((q^n - q^i.val : ℕ):ℝ) = (q:ℝ)^n - (q:ℝ)^i.val := by
    rw [Nat.cast_sub (pow_le_pow_right₀ (by omega) (i.isLt.le.trans h)),Nat.cast_pow,Nat.cast_pow]
  have castE (i : Fin ell) :
      ((q^ell - q^i.val : ℕ):ℝ) = (q:ℝ)^ell - (q:ℝ)^i.val := by
    rw [Nat.cast_sub (pow_le_pow_right₀ (by omega) i.isLt.le),Nat.cast_pow,Nat.cast_pow]
  push_cast only [Nat.cast_mul,Nat.cast_prod] at er
  simp only [castN,castE] at er
  rw [nkGaussianProductRatio q n ell (by omega) h]
  apply (eq_div_iff (show (∏ i : Fin ell, ((q:ℝ)^ell - (q:ℝ)^i.val)) ≠ 0 by
    exact (Finset.prod_pos (fun i _ => sub_pos.mpr (pow_lt_pow_right₀ hkr i.isLt))).ne')).2
  exact er.symm

open scoped BigOperators

abbrev NkCoords (K : Type) (n : ℕ) := Fin n → K
abbrev NkPacketSpace (K : Type) (N ell : ℕ) := NkCoords K ell × NkCoords K (N-ell)

def nkHeaderCode (K : Type) [Field K] (N ell : ℕ) : Set (Submodule K (NkPacketSpace K N ell)) :=
  Set.range (fun f : NkCoords K ell →ₗ[K] NkCoords K (N-ell) => f.graph)

theorem nkGraphInjection {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] :
    Function.Injective (fun f : X →ₗ[K] Y => f.graph) := by
  intro f g eq
  ext x
  have m : (x,f x) ∈ f.graph := rfl
  change f.graph = g.graph at eq
  rw [eq] at m
  exact (LinearMap.mem_graph_iff _ _).1 m

theorem nkGraphFinrank {K X Y : Type} [Field K] [AddCommGroup X] [Module K X] [Module.Finite K X]
    [AddCommGroup Y] [Module K Y] (f : X →ₗ[K] Y) :
    Module.finrank K f.graph = Module.finrank K X := by
  rw [LinearMap.graph_eq_range_prod]
  exact (LinearEquiv.ofInjective (LinearMap.id.prod f)
    (by intro u v h; exact congrArg Prod.fst h)).finrank_eq.symm

theorem nkHeaderCard (K : Type) [Field K] [Fintype K] (N ell : ℕ) :
    Nat.card ↥(nkHeaderCode K N ell) = (Fintype.card K)^(ell*(N-ell)) := by
  classical
  let F := NkCoords K ell →ₗ[K] NkCoords K (N-ell)
  let count : F ≃ Matrix (Fin (N-ell)) (Fin ell) K :=
    (LinearMap.toMatrix (Pi.basisFun K (Fin ell)) (Pi.basisFun K (Fin (N-ell)))).toEquiv
  let graphs : F ≃ ↥(nkHeaderCode K N ell) := Equiv.ofInjective _ nkGraphInjection
  rw [← Nat.card_congr graphs, Nat.card_congr count]
  change Nat.card (Fin (N-ell) → Fin ell → K) = _
  rw [Nat.card_fun,Nat.card_fun, Nat.card_fin,Nat.card_fin,Nat.card_eq_fintype_card,← pow_mul]

theorem nkGraphZeroInfKerFinrank {K X Y : Type} [Field K] [AddCommGroup X] [Module K X] [Module.Finite K X]
    [AddCommGroup Y] [Module K Y] (f : X →ₗ[K] Y) :
    Module.finrank K ↥((0 : X →ₗ[K] Y).graph ⊓ f.graph) = Module.finrank K (LinearMap.ker f) := by
  let hom : LinearMap.ker f →ₗ[K] ((0 : X →ₗ[K] Y).graph ⊓ f.graph :
      Submodule K (X × Y)) :=
    (LinearMap.inl K X Y ∘ₗ (LinearMap.ker f).subtype).codRestrict _ (by
      intro u
      constructor
      · rfl
      · change (0 : Y) = f u.val
        exact u.property.symm)
  have hI : Function.Injective hom := by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun z => z.val.1) h
  have hS : Function.Surjective hom := by
    intro w
    obtain ⟨h0,hf⟩ := w.property
    change w.val.2 = (0 : Y) at h0
    change w.val.2 = f w.val.1 at hf
    refine ⟨⟨w.val.1,hf.symm.trans h0⟩,?_⟩
    apply Subtype.ext
    exact Prod.ext rfl h0.symm
  exact (LinearEquiv.ofBijective hom ⟨hI,hS⟩).finrank_eq.symm

theorem nkHeaderPair (K : Type) [Field K] [Fintype K] (N ell : ℕ) (h0 : 0 < ell) (h : ell < N) :
    ∃ U ∈ nkHeaderCode K N ell, ∃ V ∈ nkHeaderCode K N ell, U ≠ V ∧ ncDistance U V = 2 := by
  classical
  let X := NkCoords K ell
  let Y := NkCoords K (N-ell)
  let i : Fin ell := ⟨0,h0⟩
  let j : Fin (N-ell) := ⟨0,by omega⟩
  let p : X →ₗ[K] K := LinearMap.proj i
  let s : K →ₗ[K] Y := LinearMap.toSpanSingleton K Y (Pi.single j 1)
  let f := s.comp p
  have pS : Function.Surjective p := by
    intro a
    let v : X := Pi.single i a
    refine ⟨v,?_⟩
    change v i = a
    simp [v]
  have sI : Function.Injective s := by
    intro a b h
    change (a • Pi.single j (1:K)) = b • Pi.single j (1:K) at h
    simpa [Pi.smul_apply] using congrFun h j
  have sFin : Module.finrank K s.range = 1 := by
    rw [← (LinearEquiv.ofInjective s sI).finrank_eq]
    exact Module.finrank_self K
  have fFin : Module.finrank K f.range = 1 := by
    have rf : f.range = s.range := by rw [LinearMap.range_comp_of_range_eq_top s (LinearMap.range_eq_top.mpr pS)]
    rw [rf]
    exact sFin
  have fk : Module.finrank K f.ker + 1 = ell := by
    have e := f.finrank_range_add_finrank_ker
    rw [fFin] at e
    have dx : Module.finrank K X = ell := by simp [X,NkCoords,Module.finrank_pi]
    omega
  let U := (0 : X →ₗ[K] Y).graph
  let V := f.graph
  have du : Module.finrank K U = ell := by
    rw [nkGraphFinrank (0 : X →ₗ[K] Y)]
    simp [X,NkCoords,Module.finrank_pi]
  have dv : Module.finrank K V = ell := by
    rw [nkGraphFinrank f]
    simp [X,NkCoords,Module.finrank_pi]
  have meet : Module.finrank K ↥(U ⊓ V) = Module.finrank K f.ker := nkGraphZeroInfKerFinrank f
  have dist : ncDistance U V = 2 := by
    have e := ncDistanceDim U V
    rw [du,dv,meet] at e
    omega
  refine ⟨U,⟨0,rfl⟩,V,⟨f,rfl⟩,?_,dist⟩
  intro eq
  have z := (ncDistanceZero U V).mpr eq
  omega

noncomputable def nkRate (q M N ell : ℕ) : ℝ :=
  Real.log (M:ℝ)/(Real.log (q:ℝ)*(N:ℝ)*(ell:ℝ))

noncomputable def nkPrintedHeaderExample : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (N ell : ℕ), 0 < ell → ell < N →
    let C := nkHeaderCode K N ell
    let q := Fintype.card K
    let lam := (ell:ℝ)/N
    (∀ U ∈ C, Module.finrank K U = ell) ∧
    (∀ U ∈ C, ∀ V ∈ C, U ≠ V →
      Module.finrank K ↥(U⊓V) ≤ ell-1 ∧ 2 ≤ ncDistance U V) ∧
    (∃ U ∈ C, ∃ V ∈ C, U ≠ V ∧ ncDistance U V = 2) ∧
    Nat.card ↥C = q^(ell*(N-ell)) ∧
    Real.log (Nat.card ↥C:ℝ) / Real.log (q:ℝ) = (ell:ℝ)*(N-ell:ℕ) ∧
    nkRate q (Nat.card ↥C) N ell = 1-lam ∧
    (2:ℝ)/(2*ell) = 1/(lam*N)

theorem nkProvePrintedHeaderExample : nkPrintedHeaderExample := by
  classical
  intro K _ _ N ell h0 hi C q lam
  have dim (U : Submodule K (NkPacketSpace K N ell)) (hu : U ∈ C) : Module.finrank K U = ell := by
    rcases hu with ⟨f,rfl⟩
    rw [nkGraphFinrank f]
    simp [NkCoords,Module.finrank_pi]
  have hd := nkHeaderPair K N ell h0 hi
  have hc : Nat.card ↥C = q^(ell*(N-ell)) := nkHeaderCard K N ell
  have hq : 1 < q := Fintype.one_lt_card
  have lq : 0 < Real.log (q:ℝ) := Real.log_pos (by exact_mod_cast hq)
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have he : (ell:ℝ) ≠ 0 := by positivity
  refine ⟨dim,?_,hd,hc,?_,?_,?_⟩
  · intro U um V vm ne
    have e := ncDistanceDim U V
    rw [dim U um,dim V vm] at e
    have pos : ncDistance U V ≠ 0 := fun h => ne ((ncDistanceZero U V).mp h)
    omega
  · rw [hc]
    push_cast
    rw [Real.log_pow]
    push_cast
    field_simp [lq.ne']
  · unfold nkRate
    rw [hc]
    push_cast
    rw [Real.log_pow]
    push_cast [Nat.cast_sub hi.le]
    change ((ell:ℝ)*((N:ℝ)-ell)*Real.log (q:ℝ)) / (Real.log (q:ℝ)*N*ell) =
      1-(ell:ℝ)/N
    field_simp [lq.ne',hn,he]
    <;> ring
  · change (2:ℝ)/(2*ell) = 1/((ell:ℝ)/N*N)
    field_simp [hn,he]

noncomputable def nkPrintedGrassmannExample : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (N ell : ℕ), 0 < ell → ell < N →
    let W := NkPacketSpace K N ell
    let C := nkGrassmann (K := K) (W := W) ell
    (∀ A B : C, A ≠ B → 2 ≤ ncDistance A.val B.val) ∧
    (∃ A B : C, A ≠ B ∧ ncDistance A.val B.val = 2) ∧
    Nat.card ↥(nkHeaderCode K N ell) < Nat.card C ∧
    (Nat.card C:ℝ) = nkGaussian (Fintype.card K) N ell

theorem nkProvePrintedGrassmannExample : nkPrintedGrassmannExample := by
  classical
  intro K _ _ N ell h0 h W C
  have n : Module.finrank K W = N := by
    change Module.finrank K (NkCoords K ell × NkCoords K (N-ell)) = N
    simp [NkCoords,Module.finrank_prod,Nat.add_sub_of_le h.le]
  have card : (Nat.card C:ℝ) = nkGaussian (Fintype.card K) N ell := by
    have r := nkGrassmannCount (K := K) (W := W) ell (by rw [n]; exact h.le)
    rw [n] at r
    exact r
  have one : 1 < Fintype.card K := Fintype.one_lt_card
  have strict := (nkGaussianNormBounds (Fintype.card K) N ell (by omega) h0 h).1
  refine ⟨?_,?_,?_,card⟩
  · intro A B ne
    have d := ncDistanceDim A.val B.val
    rw [A.property,B.property] at d
    have nz : ncDistance A.val B.val ≠ 0 := fun h => ne (Subtype.ext ((ncDistanceZero _ _).1 h))
    omega
  · obtain ⟨A,am,B,bm,ne,d⟩ := nkHeaderPair K N ell h0 h
    have eU : Module.finrank K A = ell := by rcases am with ⟨f,rfl⟩; simp [nkGraphFinrank,NkCoords]
    have eV : Module.finrank K B = ell := by rcases bm with ⟨f,rfl⟩; simp [nkGraphFinrank,NkCoords]
    exact ⟨⟨A,eU⟩,⟨B,eV⟩,(fun e => ne (congrArg Subtype.val e)),d⟩
  · have den : (0:ℝ) < (Fintype.card K:ℝ)^(ell*(N-ell)) := by positivity
    have r := (lt_div_iff₀ den).1 strict
    rw [one_mul,← card] at r
    rw [nkHeaderCard K N ell]
    exact_mod_cast r

open Submodule

theorem nkGrassmannDualCard {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] (ell : ℕ) (h : ell ≤ Module.finrank K W) :
    Nat.card (nkGrassmann (K := K) (W := W) ell) =
      Nat.card (nkGrassmann (K := K) (W := Module.Dual K W) (Module.finrank K W-ell)) := by
  let f : nkGrassmann (K := K) (W := W) ell ≃
      nkGrassmann (K := K) (W := Module.Dual K W) (Module.finrank K W-ell) :=
    { toFun := fun A => ⟨A.val.dualAnnihilator,by
        have d := Subspace.finrank_add_finrank_dualAnnihilator_eq A.val
        rw [A.property] at d
        omega⟩
      invFun := fun A => ⟨A.val.dualCoannihilator,by
        have d := Subspace.finrank_add_finrank_dualCoannihilator_eq A.val
        rw [A.property] at d
        omega⟩
      left_inv := fun A => Subtype.ext Subspace.dualAnnihilator_dualCoannihilator_eq
      right_inv := fun A => Subtype.ext Subspace.dualCoannihilator_dualAnnihilator_eq }
  exact Nat.card_congr f

theorem nkGrassmannGaussianSymm {K W : Type} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] (ell : ℕ) (h : ell ≤ Module.finrank K W) :
    nkGaussian (Fintype.card K) (Module.finrank K W) ell =
      nkGaussian (Fintype.card K) (Module.finrank K W) (Module.finrank K W-ell) := by
  rw [← nkGrassmannCount (K := K) (W := W) ell h, nkGrassmannDualCard ell h]
  have hd := nkGrassmannCount (K := K) (W := Module.Dual K W) (Module.finrank K W-ell)
    (by rw [Subspace.dual_finrank_eq]; omega)
  rwa [Subspace.dual_finrank_eq] at hd

theorem nkDualDistance {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] (A B : Submodule K W) :
    ncDistance A.dualAnnihilator B.dualAnnihilator = ncDistance A B := by
  unfold ncDistance
  rw [← Subspace.dualAnnihilator_inf_eq, ← Submodule.dualAnnihilator_sup_eq]
  have hi := Subspace.finrank_add_finrank_dualAnnihilator_eq (A⊓B)
  have hs := Subspace.finrank_add_finrank_dualAnnihilator_eq (A⊔B)
  omega

theorem nkFiniteGrassmann {K W : Type} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] (ell : ℕ) : Finite (nkGrassmann (K := K) (W := W) ell) := by
  classical
  letI : Finite W := Finite.of_injective (Module.finBasis K W).equivFun
    (Module.finBasis K W).equivFun.injective
  exact Finite.of_injective (fun (V : nkGrassmann (K := K) (W := W) ell) w => decide (w ∈ V.val)) (by
    intro A B h
    apply Subtype.ext
    ext x
    have e := congrFun h x
    by_cases a : x ∈ A.val <;> by_cases b : x ∈ B.val <;> simp_all)

theorem nkMultiPunctureSingleton {K W : Type} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] (C : Finset (Submodule K W)) (ell D k : ℕ)
    (codeDim : nkConstantDim C ell) (hn : C.Nonempty) (sep : ncCodeSeparation C D)
    (hk : k ≤ ell) (hkn : k ≤ Module.finrank K W) (strict : 2*k < D) :
    (C.card:ℝ) ≤ nkGaussian (Fintype.card K) (Module.finrank K W-k) (Module.finrank K W-ell) := by
  classical
  let N := Module.finrank K W
  obtain ⟨H,_,ambient⟩ := nkExistsSubmoduleOfDim (⊤ : Submodule K W) (N-k)
    (by rw [finrank_top]; dsimp [N]; omega)
  have canChoose (U : C) : ∃ V : Submodule K W, V ≤ U.val ⊓ H ∧ Module.finrank K V = ell-k := by
    apply nkExistsSubmoduleOfDim
    have dim_sum := Submodule.finrank_sup_add_finrank_inf_eq U.val H
    have sup_leW := Submodule.finrank_le (U.val ⊔ H)
    have du := codeDim U.val U.property
    change Module.finrank K ↥(U.val⊓H) ≥ ell-k
    dsimp [N] at ambient
    omega
  let f (U : C) := Classical.choose (canChoose U)
  have pick (U : C) : f U ≤ U.val ⊓ H ∧ Module.finrank K (f U) = ell-k :=
    Classical.choose_spec (canChoose U)
  let g (U : C) : nkGrassmann (K := K) (W := H) (ell-k) :=
    ⟨(f U).comap H.subtype,by
      rw [← Submodule.finrank_map_subtype_eq H,Submodule.map_comap_eq,Submodule.range_subtype,
        inf_eq_right.mpr ((pick U).1.trans inf_le_right), (pick U).2]⟩
  have inj : Function.Injective g := by
    intro U V eq
    apply Subtype.ext
    by_contra ne
    have ds := sep U.val U.property V.val V.property ne
    have e₁ := ncDistanceDim U.val V.val
    rw [codeDim U.val U.property,codeDim V.val V.property] at e₁
    have hUF : f U ≤ U.val := (pick U).1.trans inf_le_left
    have hVF : f V ≤ V.val := (pick V).1.trans inf_le_left
    have leI := Submodule.finrank_mono (inf_le_inf hUF hVF)
    have e₂ := ncDistanceDim (f U) (f V)
    rw [(pick U).2,(pick V).2] at e₂
    have gg : (f U).comap H.subtype = (f V).comap H.subtype := congrArg Subtype.val eq
    have ff : f U = f V := by
      have ee := congrArg (Submodule.map H.subtype) gg
      simpa [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr ((pick U).1.trans inf_le_right),
        inf_eq_right.mpr ((pick V).1.trans inf_le_right)] using ee
    have zz := (ncDistanceZero (f U) (f V)).mpr ff
    omega
  letI : Finite (nkGrassmann (K := K) (W := H) (ell-k)) := nkFiniteGrassmann (ell-k)
  have card := Nat.card_le_card_of_injective g inj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at card
  have eln : ell ≤ N := by
    obtain ⟨U,um⟩ := hn
    rw [← codeDim U um]
    exact Submodule.finrank_le U
  have count := nkGrassmannCount (K := K) (W := H) (ell-k) (by rw [ambient]; omega)
  have sym := nkGrassmannGaussianSymm (K := K) (W := H) (ell-k) (by rw [ambient]; omega)
  rw [ambient,show N-k-(ell-k)=N-ell by omega] at sym
  rw [ambient] at count
  have rc : (C.card:ℝ) ≤ Nat.card (nkGrassmann (K := K) (W := H) (ell-k)) := by exact_mod_cast card
  exact rc.trans_eq (count.trans sym)

noncomputable def nkPrintedSingleton : Prop :=
  ∀ (K W : Type) [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Module.Finite K W],
    ∀ (C : Finset (Submodule K W)) (N ell D : ℕ),
      Module.finrank K W = N → nkConstantDim C ell → nkExactMin C D →
      (C.card:ℝ) ≤ nkGaussian (Fintype.card K) (N-(D-2)/2) (max ell (N-ell))

theorem nkProvePrintedSingleton : nkPrintedSingleton := by
  classical
  intro K W _ _ _ _ _ C N ell D dim codeDim exMin
  obtain ⟨A,am,B,bm,ne,d⟩ := exMin.2
  have eq := ncDistanceDim A B
  rw [d,codeDim A am,codeDim B bm] at eq
  have nz : 0 < D := Nat.pos_of_ne_zero (fun z => ne ((ncDistanceZero A B).1 (d.trans z)))
  have ellN : ell ≤ N := by rw [← codeDim A am,← dim]; exact Submodule.finrank_le _
  have hk : (D-2)/2 ≤ ell := by omega
  have hN : (D-2)/2 ≤ Module.finrank K W := by rw [dim]; omega
  have strict : 2*((D-2)/2) < D := by omega
  by_cases hsmall : ell ≤ N-ell
  · rw [max_eq_right hsmall]
    simpa [dim] using nkMultiPunctureSingleton C ell D ((D-2)/2) codeDim ⟨A,am⟩ exMin.1 hk hN strict
  · rw [max_eq_left (le_of_not_ge hsmall)]
    let dual := C.image (fun U : Submodule K W => U.dualAnnihilator)
    have card : dual.card = C.card := Finset.card_image_of_injOn (fun U _ V _ e =>
      Subspace.dualAnnihilator_inj.mp e)
    have dd : nkConstantDim dual (N-ell) := by
      intro U mem
      rcases Finset.mem_image.1 mem with ⟨V,vm,rfl⟩
      have e := Subspace.finrank_add_finrank_dualAnnihilator_eq V
      rw [codeDim V vm,dim] at e
      omega
    have sep : ncCodeSeparation dual D := by
      intro U um V vm h
      rcases Finset.mem_image.1 um with ⟨A,am,rfl⟩
      rcases Finset.mem_image.1 vm with ⟨B,bm,rfl⟩
      rw [nkDualDistance]
      exact exMin.1 A am B bm (fun e => h (congrArg Submodule.dualAnnihilator e))
    have da := Subspace.finrank_add_finrank_dualAnnihilator_eq A
    have db := Subspace.finrank_add_finrank_dualAnnihilator_eq B
    have eq' := ncDistanceDim A.dualAnnihilator B.dualAnnihilator
    rw [nkDualDistance,d] at eq'
    rw [codeDim A am,dim] at da
    rw [codeDim B bm,dim] at db
    have eN : Module.finrank K (Module.Dual K W) = N := Subspace.dual_finrank_eq.trans dim
    have bound := nkMultiPunctureSingleton dual (N-ell) D ((D-2)/2) dd ⟨A.dualAnnihilator,Finset.mem_image_of_mem _ am⟩ sep
      (by omega) (by rw [eN]; omega) strict
    rw [card,eN,show N-(N-ell)=ell by omega] at bound
    exact bound

theorem nkNormalizedSingletonFinite {K W : Type} [Field K] [Fintype K] [AddCommGroup W]
    [Module K W] [Module.Finite K W] (C : Finset (Submodule K W)) (N ell D : ℕ)
    (dim : Module.finrank K W = N) (hsmall : 2*ell ≤ N)
    (codeDim : nkConstantDim C ell) (exactMin : nkExactMin C D) :
    let q := Fintype.card K
    let lam := (ell:ℝ)/N
    let delta := (D:ℝ)/(2*ell)
    nkRate q C.card N ell ≤
      (1-delta)*(1-lam) + (1/(lam*N))*(1-lam+2/(N:ℝ)) := by
  classical
  intro q lam delta
  obtain ⟨A,am,B,bm,ne,d⟩ := exactMin.2
  let s := (D-2)/2
  let exponent := (N-ell)*(ell-s)
  have dpos : 0 < D := Nat.pos_of_ne_zero (fun z => ne ((ncDistanceZero A B).1 (d.trans z)))
  have dims := ncDistanceDim A B
  rw [d,codeDim A am,codeDim B bm] at dims
  have dEq : D = 2*s+2 := by dsimp [s]; omega
  have he : 0 < ell := by omega
  have hn : 0 < N := by omega
  have hs : s < ell := by omega
  have qgt : 1 < q := Fintype.one_lt_card
  have logq : 0 < Real.log (q:ℝ) := Real.log_pos (by exact_mod_cast qgt)
  have singleton := nkProvePrintedSingleton K W C N ell D dim codeDim exactMin
  rw [max_eq_right (by omega)] at singleton
  have gaussian := (nkGaussianNormBounds q (N-s) (N-ell) (by omega)
    (by omega) (by omega)).2
  rw [show N-s-(N-ell)=ell-s by omega] at gaussian
  change nkGaussian q (N-s) (N-ell)/(q:ℝ)^exponent < 4 at gaussian
  have qpow : (0:ℝ) < (q:ℝ)^exponent := by positivity
  have hu : (C.card:ℝ) < 4*(q:ℝ)^exponent := singleton.trans_lt ((div_lt_iff₀ qpow).1 gaussian)
  have cpos : (0:ℝ) < C.card := by exact_mod_cast Finset.card_pos.mpr ⟨A,am⟩
  have step := Real.log_le_log cpos hu.le
  rw [Real.log_mul (by norm_num) qpow.ne',Real.log_pow] at step
  have l4 : Real.log (4:ℝ) ≤ 2*Real.log (q:ℝ) := by
    have logTwo := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ q by exact_mod_cast (show 2 ≤ q by omega))
    rw [show (4:ℝ) = (2:ℝ)^2 by norm_num, Real.log_pow]
    norm_num
    linarith
  have rateStep : nkRate q C.card N ell ≤ ((exponent:ℝ)+2)/((N:ℝ)*ell) := by
    unfold nkRate
    have npos : (0:ℝ) < N := by exact_mod_cast hn
    have ellpos : (0:ℝ) < ell := by exact_mod_cast he
    have prod : (0:ℝ) < (N:ℝ)*ell := mul_pos npos ellpos
    rw [mul_assoc]
    apply (div_le_div_iff₀ (mul_pos logq prod) prod).2
    calc
      _ = Real.log (C.card:ℝ) * ((N:ℝ)*ell) := by ring
      _ ≤ (((exponent:ℝ)+2)*Real.log (q:ℝ)) * ((N:ℝ)*ell) :=
        mul_le_mul_of_nonneg_right (by linarith) prod.le
      _ = _ := by ring
  apply rateStep.trans_eq
  dsimp [exponent, lam, delta]
  have ec : ((D:ℝ)) = 2*(s:ℝ)+2 := by exact_mod_cast dEq
  have n0 : (N:ℝ) ≠ 0 := by positivity
  have e0 : (ell:ℝ) ≠ 0 := by positivity
  push_cast [Nat.cast_sub (show ell ≤ N by omega),Nat.cast_sub hs.le]
  rw [ec]
  field_simp [n0,e0]
  <;> ring

noncomputable def nkPrintedNormalizedSingleton : Prop :=
  ∃ error : ℕ → ℝ, (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → |error N| < ε) ∧
    ∀ (K W : Type) [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Module.Finite K W],
      ∀ (C : Finset (Submodule K W)) (N ell D : ℕ),
        Module.finrank K W = N → 2*ell ≤ N → nkConstantDim C ell → nkExactMin C D →
        let lam := (ell:ℝ)/N
        let delta := (D:ℝ)/(2*ell)
        nkRate (Fintype.card K) C.card N ell ≤
          (1-delta)*(1-lam) + (1/(lam*N))*(1-lam+error N)

theorem nkProvePrintedNormalizedSingleton : nkPrintedNormalizedSingleton := by
  refine ⟨fun N => 2/(N:ℝ),?_,?_⟩
  · intro ε hε
    obtain ⟨N₀,hN₀⟩ := exists_nat_gt (2/ε)
    refine ⟨N₀,?_⟩
    intro N h
    have small := hN₀.trans_le (show (N₀:ℝ) ≤ N by exact_mod_cast h)
    have npos : (0:ℝ) < N := (div_pos (by norm_num) hε).trans small
    rw [abs_of_pos (div_pos (by norm_num) npos)]
    exact (div_lt_iff₀ npos).2 (by linarith [(div_lt_iff₀ hε).1 small])
  · intro K W _ _ _ _ _ C N ell D dim hsmall hd hm
    exact nkNormalizedSingletonFinite C N ell D dim hsmall hd hm

def nkVanishes (a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → |a N| < ε

def nkPrintedNormalizedPacking : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < 1 →
  ∃ upperError lowerError : ℕ → ℝ, nkVanishes upperError ∧ nkVanishes lowerError ∧
    ∀ (K W : Type) [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Module.Finite K W],
      ∀ (C : Finset (Submodule K W)) (N ell D : ℕ),
        Module.finrank K W = N → (ell:ℝ)/N = lam →
        nkConstantDim C ell → nkExactMin C D →
        let q := Fintype.card K
        let delta := (D:ℝ)/(2*ell)
        nkRate q C.card N ell ≤ (1-delta/2)*(1-lam*(1+delta/2)) + upperError N ∧
        ∃ C' : Finset (Submodule K W), nkConstantDim C' ell ∧ nkExactMin C' D ∧
          (1-delta)*(1-lam*(delta+1)) + lowerError N ≤ nkRate q C'.card N ell

def nkUniformNormalizedPackingUpper : Prop :=
  ∃ error : ℕ → ℝ, nkVanishes error ∧
    ∀ (K W : Type) [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Module.Finite K W],
      ∀ (C : Finset (Submodule K W)) (N ell D : ℕ),
        Module.finrank K W = N → 0 < ell → 2*ell ≤ N →
        nkConstantDim C ell → nkExactMin C D →
        let lam := (ell:ℝ)/N
        let delta := (D:ℝ)/(2*ell)
        nkRate (Fintype.card K) C.card N ell ≤ (1-delta/2)*(1-lam*(1+delta/2)) + error N

theorem nkRefuteUniformNormalizedPackingUpper : ¬ nkUniformNormalizedPackingUpper := by
  classical
  rintro ⟨error,vanish,H⟩
  obtain ⟨N₀,small⟩ := vanish (1/8) (by norm_num)
  let n := N₀+8
  have hn : 8 ≤ n := by dsimp [n]; omega
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have one : 1 < n := by omega
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  let K := ZMod 2
  let W := NkPacketSpace K n 1
  let F := NkCoords K 1 →ₗ[K] NkCoords K (n-1)
  letI : Fintype F := Fintype.ofEquiv _ ((LinearMap.toMatrix (Pi.basisFun K (Fin 1))
    (Pi.basisFun K (Fin (n-1)))).toEquiv.symm)
  let C : Finset (Submodule K W) := (Finset.univ : Finset F).image (fun f => f.graph)
  have cs : (C : Set (Submodule K W)) = nkHeaderCode K n 1 := by
    ext U
    change U ∈ C ↔ _
    simp [C,nkHeaderCode,Finset.mem_image]
    <;> rfl
  have card : C.card = Nat.card ↥(nkHeaderCode K n 1) := by
    have e := congrArg (fun s : Set (Submodule K W) => Nat.card ↥s) cs
    simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using e
  have dim : Module.finrank K W = n := by
    change Module.finrank K (NkCoords K 1 × NkCoords K (n-1)) = n
    simp [NkCoords,Module.finrank_prod,Nat.add_sub_of_le one.le]
  have ⟨all,lo,hit,_count,_log,rate,_comp⟩ := nkProvePrintedHeaderExample K n 1 (by decide) one
  have cm (U : Submodule K W) (m : U ∈ C) : U ∈ nkHeaderCode K n 1 := by
    rw [← cs]; exact m
  have cb : nkConstantDim C 1 := fun U um => all U (cm U um)
  have dm : nkExactMin C 2 := by
    refine ⟨fun A am B bm ne => (lo A (cm A am) B (cm B bm) ne).2,?_⟩
    obtain ⟨A,am,B,bm,ne,d⟩ := hit
    rw [← cs] at am bm
    exact ⟨A,am,B,bm,ne,d⟩
  have k := H K W C n 1 2 dim (by decide) (by omega) cb dm
  rw [card,rate] at k
  norm_num at k
  have se := small n (by dsimp [n]; omega)
  rw [abs_lt] at se
  have reciprocal : (1:ℝ)/n ≤ 1/8 :=
    one_div_le_one_div_of_le (by norm_num) hn'
  have recNonneg : (0:ℝ) ≤ 1/n := by positivity
  simp only [one_div] at reciprocal recNonneg
  linarith [se.2]

def nkPrintedSphereComplement : Prop :=
  ∀ (K W : Type) [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Module.Finite K W],
    ∀ (N ell t : ℕ) (V : Submodule K W),
      Module.finrank K W = N → Module.finrank K V = ell →
      Nat.card (nkSphere V ell t) = Nat.card (nkSphere V.dualAnnihilator (N-ell) t)

theorem nkProvePrintedSphereComplement : nkPrintedSphereComplement := by
  intro K W _ _ _ _ _ N ell t V dim fin
  have ellN : ell ≤ N := by rw [← fin,← dim]; exact Submodule.finrank_le V
  let f : nkSphere V ell t ≃ nkSphere V.dualAnnihilator (N-ell) t :=
    { toFun := fun U => ⟨U.val.dualAnnihilator,by
        have h := Subspace.finrank_add_finrank_dualAnnihilator_eq U.val
        rw [U.property.1,dim] at h
        exact ⟨by omega, by rw [nkDualDistance]; exact U.property.2⟩⟩
      invFun := fun U => ⟨U.val.dualCoannihilator,by
        have h := Subspace.finrank_add_finrank_dualCoannihilator_eq U.val
        rw [U.property.1,dim] at h
        refine ⟨by omega,?_⟩
        rw [← nkDualDistance U.val.dualCoannihilator V,
          Subspace.dualCoannihilator_dualAnnihilator_eq]
        exact U.property.2⟩
      left_inv := fun U => Subtype.ext Subspace.dualAnnihilator_dualCoannihilator_eq
      right_inv := fun U => Subtype.ext Subspace.dualCoannihilator_dualAnnihilator_eq }
  exact Nat.card_congr f

noncomputable def nkPrintedCoverDenominator (q N ell t : ℕ) : ℝ :=
  (t-1:ℕ) * (q:ℝ)^((t-1)^2) * nkGaussian q ell t * nkGaussian q (N-ell) (t-1)

theorem nkCoverDenominatorAsymmetry :
    nkPrintedCoverDenominator 2 5 2 2 = 14 ∧ nkPrintedCoverDenominator 2 5 3 2 = 42 := by
  norm_num [nkPrintedCoverDenominator,nkGaussian,Finset.prod_range_succ]

def nkPrintedTerminalBoundSymmetry : Prop :=
  ∀ (q N ell s t : ℕ), 2 ≤ q → ell ≤ N → s ≤ min ell (N-ell) → 0<t → t ≤ min ell (N-ell) →
    4*(q:ℝ)^((ell-s)*(N-s-ell)) =
      4*(q:ℝ)^(((N-ell)-s)*(N-s-(N-ell))) ∧
    (1/((16:ℝ)*t))*(q:ℝ)^((ell-t+1)*(N-t-ell+1)) =
      (1/((16:ℝ)*t))*(q:ℝ)^(((N-ell)-t+1)*(N-t-(N-ell)+1))

theorem nkProvePrintedTerminalBoundSymmetry : nkPrintedTerminalBoundSymmetry := by
  intro q N ell s t _ h0 _ _ _
  have hs1 : N-s-ell = N-ell-s := by omega
  have hs2 : N-s-(N-ell) = ell-s := by omega
  have ht1 : N-t-ell = N-ell-t := by omega
  have ht2 : N-t-(N-ell) = ell-t := by omega
  rw [hs1,hs2,ht1,ht2,mul_comm (ell-s),mul_comm (ell-t+1)]
  exact ⟨rfl,rfl⟩

theorem nkMaximumNormalizedDistance {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] (C : Finset (Submodule K W)) (ell D : ℕ)
    (dimensions : nkConstantDim C ell) (minimum : nkExactMin C D) :
    D ≤ 2*ell := by
  obtain ⟨A,am,B,bm,_,dist⟩ := minimum.2
  have e := ncDistanceDim A B
  rw [dimensions A am,dimensions B bm,dist] at e
  omega
def nkPrintedGaussianCardinality : Prop :=
  ∀ (K W : Type) [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Module.Finite K W],
    ∀ (N ell : ℕ), Module.finrank K W = N → ell ≤ N →
      (Nat.card (nkGrassmann (K := K) (W := W) ell):ℝ) = nkGaussian (Fintype.card K) N ell

theorem nkProvePrintedGaussianCardinality : nkPrintedGaussianCardinality := by
  intro K W _ _ _ _ _ N ell dim hell
  rw [← dim]
  exact nkGrassmannCount ell (dim.symm ▸ hell)

def nkPrintedDistanceCeiling : Prop :=
  ∀ (K W : Type) [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Module.Finite K W],
    ∀ (C : Finset (Submodule K W)) (ell D : ℕ), 0 < ell →
      nkConstantDim C ell → nkExactMin C D → (D:ℝ)/(2*ell) ≤ 1

theorem nkProvePrintedDistanceCeiling : nkPrintedDistanceCeiling := by
  intro K W _ _ _ _ _ C ell D h0 hC hD
  have h := nkMaximumNormalizedDistance C ell D hC hD
  apply (div_le_iff₀ (by positivity)).2
  simpa using (show (D:ℝ) ≤ (2:ℝ)*ell by exact_mod_cast h)

noncomputable def nkPrintedPackCoverSymmetry : Prop :=
  nkPrintedTerminalBoundSymmetry ∧
    ∀ (K W : Type) [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Module.Finite K W],
      ∀ (N ell t : ℕ) (V : Submodule K W),
        Module.finrank K W = N → Module.finrank K V = ell → ell ≤ N →
        let s := (t-1)/2
        let size := (Nat.card (nkGrassmann (K := K) (W := W) ell):ℝ)
        let dualSize := (Nat.card (nkGrassmann (K := K) (W := Module.Dual K W) (N-ell)):ℝ)
        size/(Nat.card (nkSphere V ell s):ℝ) =
          dualSize/(Nat.card (nkSphere V.dualAnnihilator (N-ell) s):ℝ) ∧
        size/(Nat.card (nkSphere V ell (t-1)):ℝ) =
          dualSize/(Nat.card (nkSphere V.dualAnnihilator (N-ell) (t-1)):ℝ)

theorem nkProvePrintedPackCoverSymmetry : nkPrintedPackCoverSymmetry := by
  refine ⟨nkProvePrintedTerminalBoundSymmetry,?_⟩
  intro K W _ _ _ _ _ N ell t V dim fin el
  have numerator := nkGrassmannDualCard (K := K) (W := W) ell (dim.symm ▸ el)
  rw [dim] at numerator
  have pack := nkProvePrintedSphereComplement K W N ell ((t-1)/2) V dim fin
  have cover := nkProvePrintedSphereComplement K W N ell (t-1) V dim fin
  dsimp only
  rw [numerator,pack,cover]
  exact ⟨rfl,rfl⟩



open scoped BigOperators

noncomputable def ntPolynomial (R F : Type) [Field R] [Fintype R] [Field F]
    {k : ℕ} (coefficients : Fin k → F) : Polynomial F :=
  ∑ j : Fin k, Polynomial.monomial (Fintype.card R ^ (j : ℕ)) (coefficients j)

def ntLinearized (R F : Type) [Field R] [Fintype R] [Field F] (p : Polynomial F) : Prop :=
  ∃ k : ℕ, ∃ coefficients : Fin k → F, p = ntPolynomial R F coefficients

noncomputable def ntMonomialMap (R K : Type) [Field R] [Fintype R] [CommRing K] [Algebra R K]
    (i : ℕ) : K →ₗ[R] K :=
  ((FiniteField.frobeniusAlgHom R K)^i).toLinearMap

theorem ntMonomialMap_apply (R K : Type) [Field R] [Fintype R] [CommRing K] [Algebra R K]
    (i : ℕ) (x : K) : ntMonomialMap R K i x = x ^ (Fintype.card R^i) := by
  change ((FiniteField.frobeniusAlgHom R K)^i) x = _
  simp_rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

noncomputable def ntEvaluationLinear (R F K : Type) [Field R] [Fintype R] [Field F] [CommRing K]
    [Algebra R K] [Algebra F K] {k : ℕ} (coefficients : Fin k → F) : K →ₗ[R] K :=
  ∑ j, (algebraMap F K (coefficients j)) • ntMonomialMap R K (j : ℕ)

theorem ntEvaluationLinear_apply (R F K : Type) [Field R] [Fintype R] [Field F] [CommRing K]
    [Algebra R K] [Algebra F K] {k : ℕ} (coefficients : Fin k → F) (x : K) :
    ntEvaluationLinear R F K coefficients x = (ntPolynomial R F coefficients).eval₂ (algebraMap F K) x := by
  simp [ntEvaluationLinear, ntPolynomial, LinearMap.sum_apply, ntMonomialMap_apply, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_monomial, Algebra.smul_def]

theorem ntPolynomial_coeff (R F : Type) [Field R] [Fintype R] [Field F]
    {k : ℕ} (a : Fin k → F) (i : Fin k) :
    (ntPolynomial R F a).coeff (Fintype.card R ^ (i : ℕ)) = a i := by
  classical
  have q1 : 1 < Fintype.card R := Fintype.one_lt_card
  rw [← Polynomial.lcoeff_apply, ntPolynomial, map_sum]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have hne : Fintype.card R ^ (j : ℕ) ≠ Fintype.card R ^ (i : ℕ) := by
      intro h
      exact hj (Fin.ext ((pow_right_injective₀ (by omega) (by omega)) h))
    simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hne, Ne.symm hne]
  · simp

theorem ntPolynomial_injective (R F : Type) [Field R] [Fintype R] [Field F] (k : ℕ) :
    Function.Injective (@ntPolynomial R F _ _ _ k) := by
  intro a b eq
  funext i
  rw [← ntPolynomial_coeff R F a i, ← ntPolynomial_coeff R F b i, eq]

theorem ntPolynomial_degree (R F : Type) [Field R] [Fintype R] [Field F]
    {k : ℕ} (a : Fin k → F) :
    (ntPolynomial R F a).degree < (Fintype.card R^k : ℕ) := by
  have q1 : 1 < Fintype.card R := Fintype.one_lt_card
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro n hn
  rw [← Polynomial.lcoeff_apply, ntPolynomial, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hi : Fintype.card R^(i : ℕ) < Fintype.card R^k := Nat.pow_lt_pow_right q1 i.isLt
  have hne : Fintype.card R^(i : ℕ) ≠ n := ne_of_lt (hi.trans_le hn)
  simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hne, Ne.symm hne]

theorem ntRootComparison (R F K : Type) [Field R] [Fintype R] [Field F] [Field K]
    [Algebra R K] [Algebra F K] {d : ℕ} (f g : Polynomial F)
    (hf : ntLinearized R F f) (hg : ntLinearized R F g)
    (hfdeg : f.degree < (Fintype.card R^d : ℕ)) (hgdeg : g.degree < (Fintype.card R^d : ℕ))
    (α : Fin d → K) (hli : LinearIndependent R α)
    (agreement : ∀ i, f.eval₂ (algebraMap F K) (α i) = g.eval₂ (algebraMap F K) (α i)) :
    f = g := by
  classical
  rcases hf with ⟨a,fa,rfl⟩
  rcases hg with ⟨b,ga,rfl⟩
  let P : Polynomial K := (ntPolynomial R F fa - ntPolynomial R F ga).map (algebraMap F K)
  by_contra hne
  have hP : P ≠ 0 := by
    change Polynomial.map (algebraMap F K) _ ≠ 0
    exact Polynomial.map_ne_zero (sub_ne_zero.mpr hne)
  let T := Finset.univ.image (fun c : Fin d → R => ∑ i, c i • α i)
  have hCard : T.card = Fintype.card R^d := by
    have hinj : Function.Injective (fun c : Fin d → R => ∑ i, c i • α i) := by
      intro c c' hc
      funext i
      have hz : (∑ j, (c j - c' j) • α j) = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr hc
      exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hli) _ hz i)
    simp [T, Finset.card_image_of_injective Finset.univ hinj, Fintype.card_fun]
  have hRoots : T ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot]
    unfold P
    rw [Polynomial.eval_map, Polynomial.eval₂_sub, ← ntEvaluationLinear_apply R F K,
      ← ntEvaluationLinear_apply R F K, map_sum, map_sum]
    simp only [map_smul]
    rw [Finset.sum_congr rfl]
    · exact sub_self _
    · intro i _
      rw [ntEvaluationLinear_apply, ntEvaluationLinear_apply, agreement i]
  have hupper : T.card ≤ P.natDegree :=
    (Finset.card_le_card hRoots).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  have hdegree : P.degree < (Fintype.card R^d : ℕ) := by
    unfold P
    rw [Polynomial.degree_map_eq_of_injective (algebraMap F K).injective]
    exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt hfdeg hgdeg)
  rw [hCard] at hupper
  rw [Polynomial.degree_eq_natDegree hP] at hdegree
  exact (not_lt_of_ge hupper) (WithBot.coe_lt_coe.mp hdegree)

def ntPrintedCoincidence : Prop :=
  ∀ (R F K : Type) [Field R] [Fintype R] [Field F] [Fintype F] [Field K]
    [Algebra R F] [Algebra F K] [Algebra R K] [IsScalarTower R F K],
    ∀ (d : ℕ) (f g : Polynomial F) (α : Fin d → K),
      0 < d → ntLinearized R F f → ntLinearized R F g →
      f.degree < (Fintype.card R^d : ℕ) → g.degree < (Fintype.card R^d : ℕ) →
      LinearIndependent R α →
      (∀ i, f.eval₂ (algebraMap F K) (α i) = g.eval₂ (algebraMap F K) (α i)) →
      f = g

theorem ntProveCoincidence : ntPrintedCoincidence := by
  intro R F K _ _ _ _ _ _ _ _ _ d f g α _ hf hg hfdeg hgdeg ha agree
  exact ntRootComparison R F K f g hf hg hfdeg hgdeg α ha agree



abbrev ntAlphaSpan (R F : Type) [Field R] [Field F] [Algebra R F] {ℓ : ℕ}
    (A : Fin ℓ → F) := Submodule.span R (Set.range A)

abbrev ntAmbient (R F : Type) [Field R] [Field F] [Algebra R F] {ℓ : ℕ}
    (A : Fin ℓ → F) := (ntAlphaSpan R F A) × F

noncomputable def ntPoint (R F : Type) [Field R] [Field F] [Algebra R F] {ℓ : ℕ}
    (A : Fin ℓ → F) (i : Fin ℓ) : ntAlphaSpan R F A :=
  ⟨A i, Submodule.subset_span (Set.mem_range_self i)⟩

noncomputable def ntRestrictedEval (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    {ℓ k : ℕ} (A : Fin ℓ → F) (f : Fin k → F) : ntAlphaSpan R F A →ₗ[R] F :=
  (ntEvaluationLinear R F F f).comp (ntAlphaSpan R F A).subtype

noncomputable def ntEvalGraph (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    {ℓ k : ℕ} (A : Fin ℓ → F) (f : Fin k → F) : Submodule R (ntAmbient R F A) :=
  (ntRestrictedEval R F A f).graph

noncomputable def ntLiftGenerates (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    {ℓ k : ℕ} (A : Fin ℓ → F) (f : Fin k → F) : Submodule R (ntAmbient R F A) :=
  Submodule.span R (Set.range (fun i => (ntPoint R F A i,
    ntEvaluationLinear R F F f (A i))))

theorem ntFinrankSpan (R F : Type) [Field R] [Field F] [Algebra R F]
    {ℓ : ℕ} (A : Fin ℓ → F) (hA : LinearIndependent R A) :
    Module.finrank R (ntAlphaSpan R F A) = ℓ := by
  simpa [ntAlphaSpan] using finrank_span_eq_card hA

theorem ntLiftGraphSpan (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    {ℓ k : ℕ} (A : Fin ℓ → F) (hA : LinearIndependent R A) (f : Fin k → F) :
    ntEvalGraph R F A f = ntLiftGenerates R F A f := by
  unfold ntEvalGraph ntLiftGenerates
  rw [LinearMap.graph_eq_range_prod]
  let p : ntAlphaSpan R F A →ₗ[R] ntAmbient R F A :=
    LinearMap.id.prod (ntRestrictedEval R F A f)
  change LinearMap.range p = _
  have hB : Submodule.span R (Set.range (ntPoint R F A)) = ⊤ := by
    have hb : ntPoint R F A = ⇑(Module.Basis.span hA) := by
      funext i
      exact (Module.Basis.span_apply hA i).symm
    rw [hb]
    exact (Module.Basis.span hA).span_eq
  rw [LinearMap.range_eq_map, ← hB, Submodule.map_span]
  congr
  ext x
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,hi⟩
    exact ⟨i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨_,⟨i,rfl⟩,hi⟩

theorem ntGraphRank (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    {ℓ k : ℕ} (A : Fin ℓ → F) (hA : LinearIndependent R A) (f : Fin k → F) :
    Module.finrank R (ntEvalGraph R F A f) = ℓ := by
  unfold ntEvalGraph
  rw [LinearMap.graph_eq_range_prod]
  have hinj : Function.Injective (LinearMap.id.prod (ntRestrictedEval R F A f)) := by
    intro a b h
    exact congrArg Prod.fst h
  exact (LinearEquiv.ofInjective _ hinj).finrank_eq.symm.trans (ntFinrankSpan R F A hA)

noncomputable def ntGrassEv (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    {ℓ k : ℕ} (A : Fin ℓ → F) (hA : LinearIndependent R A) (f : Fin k → F) :
    {W : Submodule R (ntAmbient R F A) // Module.finrank R W = ℓ} :=
  ⟨ntEvalGraph R F A f, ntGraphRank R F A hA f⟩

theorem ntGraphWithEqualCoordinates (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    {ℓ k : ℕ} (A : Fin ℓ → F) (f g : Fin k → F)
    (h : ntEvalGraph R F A f = ntEvalGraph R F A g) :
    ∀ i, (ntPolynomial R F f).eval₂ (algebraMap F F) (A i) =
      (ntPolynomial R F g).eval₂ (algebraMap F F) (A i) := by
  intro i
  let x := ntPoint R F A i
  let y := ntRestrictedEval R F A f x
  have hf : (x,y) ∈ ntEvalGraph R F A f :=
    (LinearMap.mem_graph_iff _ _).2 rfl
  rw [h] at hf
  rw [← ntEvaluationLinear_apply R F F, ← ntEvaluationLinear_apply R F F]
  exact (LinearMap.mem_graph_iff _ _).1 hf

theorem ntEvalGraph_injective (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    {ℓ k : ℕ} (A : Fin ℓ → F) (hA : LinearIndependent R A) (hℓ : k ≤ ℓ) :
    Function.Injective (@ntEvalGraph R F _ _ _ _ ℓ k A) := by
  intro f g eq
  apply ntPolynomial_injective R F k
  let inj := Fin.castLE hℓ
  have hi : Function.Injective inj := Fin.castLE_injective hℓ
  have hal := hA.comp inj hi
  apply ntRootComparison R F F _ _
    ⟨k,f,rfl⟩ ⟨k,g,rfl⟩ (ntPolynomial_degree R F f) (ntPolynomial_degree R F g)
    (A ∘ inj) hal
  exact fun i => ntGraphWithEqualCoordinates R F A f g eq (inj i)

def ntPrintedEvaluationInjective : Prop :=
  ∀ (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F] [Algebra R F],
    ∀ (ℓ k : ℕ) (A : Fin ℓ → F) (hA : LinearIndependent R A), k ≤ ℓ →
      Function.Injective (@ntGrassEv R F _ _ _ _ ℓ k A hA)

theorem ntProveEvaluationInjective : ntPrintedEvaluationInjective := by
  intro R F _ _ _ _ _ ℓ k A hA hk f g eq
  exact ntEvalGraph_injective R F A hA hk (congrArg Subtype.val eq)

theorem ntProjectionOfLiftIndependent (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    {ℓ r : ℕ} (A : Fin ℓ → F) (p : Polynomial F) (hp : ntLinearized R F p)
    (pairs : Fin r → ntAmbient R F A) (hli : LinearIndependent R pairs)
    (he : ∀ i, (pairs i).2 = p.eval₂ (algebraMap F F) (pairs i).1.val) :
    LinearIndependent R (fun i => (pairs i).1.val) := by
  rcases hp with ⟨k,f,rfl⟩
  let L : F →ₗ[R] F × F := LinearMap.id.prod (ntEvaluationLinear R F F f)
  let J : ntAmbient R F A →ₗ[R] F × F :=
    ((ntAlphaSpan R F A).subtype.comp (LinearMap.fst R _ _)).prod (LinearMap.snd R _ _)
  have hj : Function.Injective J := by
    intro a b h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun y : F × F => y.2) h)
  have hc := hli.map' J (LinearMap.ker_eq_bot.mpr hj)
  apply LinearIndependent.of_comp L
  convert hc using 1
  funext i
  apply Prod.ext
  · rfl
  · change ntEvaluationLinear R F F f (pairs i).1.val = (pairs i).2
    rw [ntEvaluationLinear_apply]
    exact (he i).symm

def ntPrintedLiftIndependent : Prop :=
  ∀ (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F] [Algebra R F],
    ∀ (ℓ r : ℕ) (A : Fin ℓ → F), LinearIndependent R A →
      ∀ (pairs : Fin r → ntAmbient R F A) (p : Polynomial F),
      ntLinearized R F p → LinearIndependent R pairs →
      (∀ i, (pairs i).2 = p.eval₂ (algebraMap F F) (pairs i).1.val) →
      LinearIndependent R (fun i => (pairs i).1.val)

theorem ntProveLiftIndependent : ntPrintedLiftIndependent := by
  intro R F _ _ _ _ _ ℓ r A _ pairs p hp hli he
  exact ntProjectionOfLiftIndependent R F A p hp pairs hli he


open scoped BigOperators

abbrev NtBivariate (F : Type) [Field F] := (Bool × ℕ) →₀ F

def ntWeightKey (k : ℕ) (s : Bool × ℕ) : ℕ :=
  1 + 2 * (s.2 + if s.1 then k - 1 else 0) + if s.1 then 1 else 0

theorem ntWeightKey_pos (k : ℕ) (s : Bool × ℕ) : 0 < ntWeightKey k s := by
  unfold ntWeightKey
  omega

theorem ntWeightKey_injective (k : ℕ) : Function.Injective (ntWeightKey k) := by
  rintro ⟨u,i⟩ ⟨v,j⟩ h
  cases u <;> cases v <;> simp [ntWeightKey] at h ⊢ <;> omega

noncomputable def ntLeadKey (F : Type) [Field F] (k : ℕ) (p : NtBivariate F) : ℕ :=
  p.support.sup (ntWeightKey k)

def ntPrecedes (F : Type) [Field F] (k : ℕ) (p q : NtBivariate F) : Prop :=
  ntLeadKey F k p < ntLeadKey F k q

noncomputable def ntWeightedDegree (F : Type) [Field F] (k : ℕ) (p : NtBivariate F) : ℕ :=
  (ntLeadKey F k p - 1) / 2

theorem ntLeadKey_pos (F : Type) [Field F] (k : ℕ) (p : NtBivariate F) (hp : p ≠ 0) :
    0 < ntLeadKey F k p := by
  classical
  have he : p.support.Nonempty := by simpa using hp
  obtain ⟨a,ha⟩ := he
  exact (ntWeightKey_pos k a).trans_le (Finset.le_sup (f := ntWeightKey k) ha)

theorem ntLeadKey_attained (F : Type) [Field F] (k : ℕ) (p : NtBivariate F) (hp : p ≠ 0) :
    ∃ a ∈ p.support, ntWeightKey k a = ntLeadKey F k p := by
  classical
  have he : p.support.Nonempty := by simpa using hp
  obtain ⟨a,ha,hmax⟩ := Finset.exists_mem_eq_sup p.support he (ntWeightKey k)
  exact ⟨a,ha,hmax.symm⟩

theorem ntCancelEqualLeadingNonzero (F : Type) [Field F] (k : ℕ) (p q : NtBivariate F)
    (hp : p ≠ 0) (hq : q ≠ 0)
    (hnp : ¬ ntPrecedes F k p q) (hnq : ¬ ntPrecedes F k q p) :
    ∃ γ : F, ntPrecedes F k (p + γ • q) p ∧ ntPrecedes F k (p + γ • q) q := by
  classical
  have heq : ntLeadKey F k p = ntLeadKey F k q := by
    unfold ntPrecedes at hnp hnq
    omega
  obtain ⟨a, ha, hla⟩ := ntLeadKey_attained F k p hp
  obtain ⟨b, hb, hlb⟩ := ntLeadKey_attained F k q hq
  have hrab : ntWeightKey k a = ntWeightKey k b := hla.trans (heq.trans hlb.symm)
  have hab : a = b := ntWeightKey_injective k hrab
  subst b
  let γ := -(p a / q a)
  have hq0 : q a ≠ 0 := Finsupp.mem_support_iff.mp hb
  have hzero : (p + γ • q) a = 0 := by
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, γ]
    field_simp
    <;> ring
  have hbound : ntLeadKey F k (p + γ • q) ≤ ntLeadKey F k p - 1 := by
    apply Finset.sup_le
    intro i hi
    have hci : (p + γ • q) i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hin : i ∈ p.support ∨ i ∈ q.support := by
      by_contra no
      push_neg at no
      have p0 : p i = 0 := Finsupp.notMem_support_iff.mp no.1
      have q0 : q i = 0 := Finsupp.notMem_support_iff.mp no.2
      exact hci (by simp [p0,q0])
    have hle : ntWeightKey k i ≤ ntLeadKey F k p := by
      rcases hin with hin | hin
      · exact Finset.le_sup hin
      · rw [heq]
        exact Finset.le_sup hin
    have hne : ntWeightKey k i ≠ ntLeadKey F k p := by
      intro heq'
      have hia : i = a := ntWeightKey_injective k (heq'.trans hla.symm)
      exact hci (by simpa [hia] using hzero)
    omega
  have hpos := ntLeadKey_pos F k p hp
  have hlt : ntPrecedes F k (p + γ • q) p := by
    unfold ntPrecedes
    omega
  exact ⟨γ,hlt,by simpa only [ntPrecedes, ← heq] using hlt⟩

def ntPrintedCancellation : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], ∀ (k : ℕ), 0 < k → ∀ (p q : NtBivariate F),
    ¬ ntPrecedes F k p q → ¬ ntPrecedes F k q p →
    ∃ γ : F, ntPrecedes F k (p + γ • q) p ∧ ntPrecedes F k (p + γ • q) q

theorem ntRefutePrintedCancellation : ¬ ntPrintedCancellation := by
  intro h
  obtain ⟨γ,hp,_⟩ := h (ZMod 2) 1 (by decide) 0 0
    (by simp [ntPrecedes]) (by simp [ntPrecedes])
  simpa [ntPrecedes] using hp




noncomputable def ntSubspaceDistance (R M : Type) [Field R] [AddCommGroup M] [Module R M]
    (U V : Submodule R M) : ℕ :=
  Module.finrank R U + Module.finrank R V - 2 * Module.finrank R (U ⊓ V : Submodule R M)

noncomputable def ntActualCode (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    {ℓ : ℕ} (A : Fin ℓ → F) (k : ℕ) : Set (Submodule R (ntAmbient R F A)) :=
  Set.range (@ntEvalGraph R F _ _ _ _ ℓ k A)

theorem ntIndependentSubmoduleFamily (R M : Type) [Field R] [AddCommGroup M] [Module R M]
    [FiniteDimensional R M] (Q : Submodule R M) (k : ℕ) (hk : k ≤ Module.finrank R Q) :
    ∃ v : Fin k → M, LinearIndependent R v ∧ ∀ i, v i ∈ Q := by
  let B : Module.Basis (Fin (Module.finrank R Q)) R Q := Module.finBasis R Q
  let b : Fin k → Q := B ∘ Fin.castLE hk
  have hL : LinearIndependent R b := B.linearIndependent.comp _ (Fin.castLE_injective hk)
  exact ⟨Q.subtype ∘ b, hL.map' Q.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective),
    fun i => (b i).property⟩

set_option maxHeartbeats 1200000 in
theorem ntCodeIntersectionSmall (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F]
    [Algebra R F] {ℓ k : ℕ} (A : Fin ℓ → F) (f g : Fin k → F) (hne : f ≠ g) :
    Module.finrank R ((ntEvalGraph R F A f) ⊓ (ntEvalGraph R F A g) :
      Submodule R (ntAmbient R F A)) < k := by
  let Q : Submodule R (ntAmbient R F A) := ntEvalGraph R F A f ⊓ ntEvalGraph R F A g
  change Module.finrank R Q < k
  by_contra h
  have hk : k ≤ Module.finrank R Q := Nat.le_of_not_gt h
  obtain ⟨v,hV,hmem⟩ := ntIndependentSubmoduleFamily R (ntAmbient R F A) Q k hk

  have hF : ∀ i, (v i).2 = (ntPolynomial R F f).eval₂ (algebraMap F F) (v i).1.val := by
    intro i
    have hp := (LinearMap.mem_graph_iff _ _).1 (Submodule.mem_inf.1 (hmem i)).1
    rw [← ntEvaluationLinear_apply R F F]
    exact hp
  have hG : ∀ i, (v i).2 = (ntPolynomial R F g).eval₂ (algebraMap F F) (v i).1.val := by
    intro i
    have hp := (LinearMap.mem_graph_iff _ _).1 (Submodule.mem_inf.1 (hmem i)).2
    rw [← ntEvaluationLinear_apply R F F]
    exact hp
  have hproj := ntProjectionOfLiftIndependent R F A (ntPolynomial R F f) ⟨k,f,rfl⟩ v hV hF
  apply hne
  apply ntPolynomial_injective R F k
  exact ntRootComparison R F F _ _ ⟨k,f,rfl⟩ ⟨k,g,rfl⟩
    (ntPolynomial_degree R F f) (ntPolynomial_degree R F g) _ hproj
    (fun i => (hF i).symm.trans (hG i))

theorem ntCodeIntersectionLargeWitness (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F]
    [Algebra R F] {ℓ k : ℕ} (A : Fin ℓ → F) (hA : LinearIndependent R A)
    (hk : 0 < k) (hkl : k ≤ ℓ) :
    ∃ f g : Fin k → F, f ≠ g ∧
      k-1 ≤ Module.finrank R ((ntEvalGraph R F A f) ⊓ (ntEvalGraph R F A g) :
        Submodule R (ntAmbient R F A)) := by
  let I := Fin.castLE (show k-1 ≤ ℓ by omega)
  have hI : Function.Injective I := Fin.castLE_injective _
  let E : (Fin k → F) → (Fin (k-1) → F) :=
    fun p i => ntEvaluationLinear R F F p (A (I i))
  have hnE : ¬ Function.Injective E := by
    intro hi
    have hcard := Fintype.card_le_of_injective E hi
    simp only [Fintype.card_fun, Fintype.card_fin] at hcard
    have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
    have hp := Nat.pow_lt_pow_right hq1 (show k-1 < k by omega)
    omega
  obtain ⟨f,g,heq,hne⟩ := Function.not_injective_iff.mp hnE
  refine ⟨f,g,hne,?_⟩
  let Q : Submodule R (ntAmbient R F A) := ntEvalGraph R F A f ⊓ ntEvalGraph R F A g
  let v : Fin (k-1) → ntAmbient R F A := fun i =>
    (ntPoint R F A (I i), ntEvaluationLinear R F F f (A (I i)))
  let pi : ntAmbient R F A →ₗ[R] F := (ntAlphaSpan R F A).subtype.comp (LinearMap.fst R _ _)
  have hLI : LinearIndependent R v := by
    apply LinearIndependent.of_comp pi
    exact hA.comp I hI
  have hM (i : Fin (k-1)) : v i ∈ Q := by
    have hf : v i ∈ ntEvalGraph R F A f := (LinearMap.mem_graph_iff _ _).2 rfl
    have hg : v i ∈ ntEvalGraph R F A g :=
      (LinearMap.mem_graph_iff _ _).2 (congrFun heq i)
    exact Submodule.mem_inf.mpr ⟨hf,hg⟩
  let w (i : Fin (k-1)) : Q := ⟨v i,hM i⟩
  have hw : LinearIndependent R w := LinearIndependent.of_comp Q.subtype hLI
  simpa using hw.fintype_card_le_finrank

def ntPrintedCodeParameters : Prop :=
  ∀ (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F] [Algebra R F],
    ∀ (m ℓ k : ℕ) (A : Fin ℓ → F),
      Module.finrank R F = m → LinearIndependent R A → 0 < k → k ≤ ℓ →
      let C := ntActualCode R F A k
      Module.finrank R (ntAmbient R F A) = ℓ+m ∧
      (∀ V ∈ C, Module.finrank R V = ℓ) ∧ C.ncard = Fintype.card R^(m*k) ∧
      (∀ U ∈ C, ∀ V ∈ C, U ≠ V → 2*(ℓ-k+1) ≤ ntSubspaceDistance R _ U V) ∧
      (∃ U ∈ C, ∃ V ∈ C, U ≠ V ∧ ntSubspaceDistance R _ U V = 2*(ℓ-k+1))

theorem ntProveCodeParameters : ntPrintedCodeParameters := by
  intro R F _ _ _ _ _ m ℓ k A hm hA hk hkl
  have hF : Fintype.card F = Fintype.card R ^ m := by
    simpa [hm, Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := R) (V := F)
  have hcard : (ntActualCode R F A k).ncard = Fintype.card R ^ (m*k) := by
    unfold ntActualCode
    rw [Set.ncard_range_of_injective (ntEvalGraph_injective R F A hA hkl),
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, hF, pow_mul]
  have hAmbient : Module.finrank R (ntAmbient R F A) = ℓ+m := by
    unfold ntAmbient
    rw [Module.finrank_prod, ntFinrankSpan R F A hA, hm]
  refine ⟨hAmbient,?_,hcard,?_,?_⟩
  · rintro V ⟨f,rfl⟩
    exact ntGraphRank R F A hA f
  · rintro U ⟨f,rfl⟩ V ⟨g,rfl⟩ hUV
    have hfg : f≠g := fun he => hUV (congrArg (ntEvalGraph R F A) he)
    have hs := ntCodeIntersectionSmall R F A f g hfg
    unfold ntSubspaceDistance
    rw [ntGraphRank R F A hA, ntGraphRank R F A hA]
    omega
  · obtain ⟨f,g,hfg,hL⟩ := ntCodeIntersectionLargeWitness R F A hA hk hkl
    have hUV : ntEvalGraph R F A f ≠ ntEvalGraph R F A g :=
      fun h => hfg (ntEvalGraph_injective R F A hA hkl h)
    have hs := ntCodeIntersectionSmall R F A f g hfg
    refine ⟨_,Set.mem_range_self f,_,Set.mem_range_self g,hUV,?_⟩
    unfold ntSubspaceDistance
    rw [ntGraphRank R F A hA,ntGraphRank R F A hA]
    omega



noncomputable def ntByVariable (F : Type) [Field F] (side : Bool) : NtBivariate F :=
  Finsupp.single (side, 0) 1

noncomputable def ntBivEvaluate (R F : Type) [Field R] [Fintype R] [Field F]
    (p : NtBivariate F) (x y : F) : F :=
  p.sum (fun m c => c * (if m.1 then y else x) ^ (Fintype.card R ^ m.2))

def ntShiftTag (m : Bool × ℕ) : Bool × ℕ := (m.1,m.2+1)

noncomputable def ntBivQPower (R F : Type) [Field R] [Fintype R] [Field F]
    (p : NtBivariate F) : NtBivariate F :=
  (p.mapRange (fun c => c ^ Fintype.card R) (zero_pow Fintype.card_pos.ne')).mapDomain ntShiftTag

noncomputable def ntInterpolationStep (R F : Type) [Field R] [Fintype R] [Field F]
    (k : ℕ) (state : NtBivariate F × NtBivariate F) (point : F × F) :
    NtBivariate F × NtBivariate F := by
  classical
  let Δ₀ := ntBivEvaluate R F state.1 point.1 point.2
  let Δ₁ := ntBivEvaluate R F state.2 point.1 point.2
  let bump := fun (f : NtBivariate F) (Δ : F) => ntBivQPower R F f - (Δ ^ (Fintype.card R-1)) • f
  let cmb := Δ₁ • state.1 - Δ₀ • state.2
  exact if Δ₀ = 0 then (state.1, bump state.2 Δ₁)
    else if Δ₁ = 0 then (bump state.1 Δ₀, state.2)
    else if ntWeightedDegree F k state.1 ≤ ntWeightedDegree F k state.2
      then (bump state.1 Δ₀,cmb)
      else (cmb,bump state.2 Δ₁)

noncomputable def ntInterpolationState (R F : Type) [Field R] [Fintype R] [Field F]
    (k : ℕ) (points : List (F × F)) : NtBivariate F × NtBivariate F :=
  points.foldl (ntInterpolationStep R F k) (ntByVariable F false,ntByVariable F true)

noncomputable def ntInterpolationOutput (R F : Type) [Field R] [Fintype R] [Field F]
    (k : ℕ) (points : List (F × F)) : NtBivariate F :=
  let state := ntInterpolationState R F k points
  if ntWeightedDegree F k state.2 < ntWeightedDegree F k state.1
    then state.2 else state.1

def ntLeadSide (F : Type) [Field F] (k : ℕ) (p : NtBivariate F) (side : Bool) : Prop :=
  ∃ n : ℕ, p (side,n) ≠ 0 ∧ ntLeadKey F k p = ntWeightKey k (side,n)

def ntVanishesAt (R F : Type) [Field R] [Fintype R] [Field F]
    (p : NtBivariate F) (points : List (F × F)) : Prop :=
  ∀ x ∈ points, ntBivEvaluate R F p x.1 x.2 = 0

def ntSideMinimal (R F : Type) [Field R] [Fintype R] [Field F]
    (k : ℕ) (p : NtBivariate F) (points : List (F × F)) (side : Bool) : Prop :=
  p ≠ 0 ∧ ntVanishesAt R F p points ∧ ntLeadSide F k p side ∧
    ∀ q : NtBivariate F, q ≠ 0 → ntVanishesAt R F q points → ntLeadSide F k q side →
      ¬ ntPrecedes F k q p

def ntPrintedInterpolate : Prop :=
  ∀ (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F] [Algebra R F],
    ∀ (ℓ k r : ℕ) (A : Fin ℓ → F) (basis : Fin r → ntAmbient R F A),
      LinearIndependent R A → 0 < k → k ≤ ℓ → LinearIndependent R basis →
      let points := List.ofFn (fun i => ((basis i).1.val, (basis i).2))
      let state := ntInterpolationState R F k points
      ntSideMinimal R F k state.1 points false ∧ ntSideMinimal R F k state.2 points true



def ntPrintedEvaluationLinearity : Prop :=
  ∀ (R F K : Type) [Field R] [Fintype R] [Field F] [Fintype F] [Field K]
    [Algebra R F] [Algebra F K] [Algebra R K] [IsScalarTower R F K],
    ∀ (p : Polynomial F), ntLinearized R F p →
    ∀ (c₁ c₂ : R) (x₁ x₂ : K),
      p.eval₂ (algebraMap F K) (c₁ • x₁+c₂ • x₂) =
        c₁ • p.eval₂ (algebraMap F K) x₁ + c₂ • p.eval₂ (algebraMap F K) x₂

theorem ntProveEvaluationLinearity : ntPrintedEvaluationLinearity := by
  intro R F K _ _ _ _ _ _ _ _ _ p hp c₁ c₂ x₁ x₂
  rcases hp with ⟨k,c,rfl⟩
  simp only [← ntEvaluationLinear_apply R F K, map_add, map_smul]

def ntPrintedDecodableEquivalence : Prop :=
  ∀ (ℓ k ρ t : ℕ), 0 < k → k ≤ ℓ → ρ ≤ ℓ →
    let r := ℓ-ρ+t
    ((∃ τ : ℕ, (r : ℤ) < 2*(τ : ℤ)-k+1 ∧ τ ≤ ℓ-ρ) ↔
      (ρ+t : ℤ) < (ℓ : ℤ)-k+1) ∧
    ((ρ+t : ℤ) < (ℓ : ℤ)-k+1 →
      let τ := (r+k+1)/2
      (r : ℤ) < 2*(τ : ℤ)-k+1 ∧ τ ≤ ℓ-ρ)

theorem ntProveDecodableEquivalence : ntPrintedDecodableEquivalence := by
  intro ℓ k ρ t hk hkl hρ
  dsimp
  constructor
  · constructor
    · rintro ⟨τ,h₁,h₂⟩
      omega
    · intro h
      exact ⟨ℓ-ρ,by omega,le_rfl⟩
  · intro h
    omega

noncomputable def ntCoeffValue (R F : Type) [Field R] [Fintype R] [Field F]
    {k : ℕ} (a : Fin k → F) (x : F) : F :=
  ∑ i, a i * x^(Fintype.card R^(i : ℕ))

theorem ntCoeffValue_sub (R F : Type) [Field R] [Fintype R] [Field F]
    {k : ℕ} (a b : Fin k → F) (x : F) :
    ntCoeffValue R F (a-b) x = ntCoeffValue R F a x - ntCoeffValue R F b x := by
  simp [ntCoeffValue, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem ntCoeffValue_eq_eval (R F : Type) [Field R] [Fintype R] [Field F]
    {k : ℕ} (a : Fin k → F) (x : F) :
    ntCoeffValue R F a x = (ntPolynomial R F a).eval x := by
  simp [ntPolynomial, ntCoeffValue, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

def ntPrintedHomogeneousInterpolation : Prop :=
  ∀ (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F] [Algebra R F],
    ∀ (r τ k : ℕ) (samples : Fin r → F × F),
      0 < k → k ≤ τ → r < 2*τ-k+1 →
      ∃ (a : Fin τ → F) (b : Fin (τ-k+1) → F),
        ((ntPolynomial R F a) ≠ 0 ∨ (ntPolynomial R F b) ≠ 0) ∧
        ∀ i, (ntPolynomial R F a).eval (samples i).1 +
          (ntPolynomial R F b).eval (samples i).2 = 0

theorem ntProveHomogeneousInterpolation : ntPrintedHomogeneousInterpolation := by
  intro R F _ _ _ _ _ r τ k samples hk hτ hr
  classical
  let eval : ((Fin τ → F) × (Fin (τ-k+1) → F)) → (Fin r → F) :=
    fun u i => ntCoeffValue R F u.1 (samples i).1 + ntCoeffValue R F u.2 (samples i).2
  have nh : ¬ Function.Injective eval := by
    intro H
    have hcard := Fintype.card_le_of_injective eval H
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add] at hcard
    have hF : 1 < Fintype.card F := Fintype.one_lt_card
    have hpow := Nat.pow_lt_pow_right hF (show r < τ+(τ-k+1) by omega)
    omega
  obtain ⟨⟨a₁,b₁⟩,⟨a₂,b₂⟩,hes,hne⟩ := Function.not_injective_iff.mp nh
  refine ⟨a₁-a₂,b₁-b₂,?_,?_⟩
  · by_contra no
    push_neg at no
    have hza : ntPolynomial R F (0 : Fin τ → F) = 0 := by simp [ntPolynomial]
    have hzb : ntPolynomial R F (0 : Fin (τ-k+1) → F) = 0 := by simp [ntPolynomial]
    have ha := ntPolynomial_injective R F τ (no.1.trans hza.symm)
    have hb := ntPolynomial_injective R F (τ-k+1) (no.2.trans hzb.symm)
    exact hne (Prod.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb))
  · intro i
    simp only [← ntCoeffValue_eq_eval, ntCoeffValue_sub]
    have he := congrFun hes i
    change ntCoeffValue R F a₁ (samples i).1 + ntCoeffValue R F b₁ (samples i).2 =
      ntCoeffValue R F a₂ (samples i).1 + ntCoeffValue R F b₂ (samples i).2 at he
    linear_combination he




def ntPrintedExactInterpolationDegree : Prop :=
  ∀ (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F] [Algebra R F],
    ∀ (ℓ k r ρ t : ℕ) (A : Fin ℓ → F) (points : Fin r → ntAmbient R F A),
      LinearIndependent R A → 0 < k → k ≤ ℓ → ρ ≤ ℓ →
      r = ℓ-ρ+t → ρ+t < ℓ-k+1 → LinearIndependent R points →
      let coordinates := List.ofFn (fun i => ((points i).1.val, (points i).2))
      let τ := (r+k+1)/2
      ∃ Q : NtBivariate F, Q ≠ 0 ∧ ntVanishesAt R F Q coordinates ∧
        ntWeightedDegree F k Q = τ-1 ∧
        ∀ H : NtBivariate F, H ≠ 0 → ntVanishesAt R F H coordinates →
          ntWeightedDegree F k Q ≤ ntWeightedDegree F k H

theorem ntDegreeYOne (F : Type) [Field F] : ntWeightedDegree F 1 (ntByVariable F true) = 0 := by
  simp [ntWeightedDegree, ntLeadKey, ntByVariable, ntWeightKey]

theorem ntYNonzero (F : Type) [Field F] : ntByVariable F true ≠ 0 := by
  simp [ntByVariable]

theorem ntYZeroSecond (R F : Type) [Field R] [Fintype R] [Field F] (x : F) :
    ntBivEvaluate R F (ntByVariable F true) x 0 = 0 := by
  simp [ntBivEvaluate, ntByVariable, Finsupp.sum_single_index]

theorem ntRefutePrintedExactInterpolationDegree : ¬ ntPrintedExactInterpolationDegree := by
  intro H
  let R := ZMod 2
  let F := GaloisField 2 2
  letI : Fintype F := Fintype.ofFinite F
  have hD : Module.finrank R F = 2 := GaloisField.finrank 2 (by decide)
  let B := Module.finBasis R F
  let A : Fin 2 → F := B ∘ Fin.cast hD.symm
  have hA : LinearIndependent R A :=
    B.linearIndependent.comp _ (Fin.cast_injective hD.symm)
  let pairs : Fin 2 → ntAmbient R F A := fun i => (ntPoint R F A i,0)
  have hv : LinearIndependent R pairs := by
    let P : ntAmbient R F A →ₗ[R] F := (ntAlphaSpan R F A).subtype.comp (LinearMap.fst R _ _)
    exact LinearIndependent.of_comp P hA
  obtain ⟨Q,_,_,hdeg,hmin⟩ := H R F 2 1 2 0 0 A pairs hA
    (by decide) (by decide) (by decide) (by decide) (by decide) hv
  let points := List.ofFn (fun i => ((pairs i).1.val,(pairs i).2))
  have hy : ntVanishesAt R F (ntByVariable F true) points := by
    intro x hx
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hx
    rw [← hi]
    exact ntYZeroSecond R F (pairs i).1.val
  have hsmall := hmin (ntByVariable F true) (ntYNonzero F) hy
  rw [ntDegreeYOne] at hsmall
  norm_num at hdeg
  omega




theorem ntPolynomial_zero_eval (R F : Type) [Field R] [Fintype R] [Field F]
    {k : ℕ} (a : Fin k → F) : (ntPolynomial R F a).eval 0 = 0 := by
  simp [ntPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    zero_pow (pow_pos Fintype.card_pos _).ne']

def ntPrintedCompositionNoZeroDivisors : Prop :=
  ∀ (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F] [Algebra R F],
    ∀ (p q : Polynomial F), ntLinearized R F p → ntLinearized R F q →
      p ≠ 0 → q ≠ 0 → p.comp q ≠ 0

theorem ntProveCompositionNoZeroDivisors : ntPrintedCompositionNoZeroDivisors := by
  intro R F _ _ _ _ _ p q hp hq hP hQ hzero
  rcases hp with ⟨a,c,rfl⟩
  rcases hq with ⟨b,d,rfl⟩
  have hpositive (P : Polynomial F) (hP : P ≠ 0) (he : P.eval 0 = 0) : 0 < P.natDegree := by
    apply Polynomial.natDegree_pos_iff_degree_pos.mpr
    apply Polynomial.degree_pos_of_eval₂_root hP (RingHom.id F) he (fun _ h => h)
  have hposP := hpositive _ hP (ntPolynomial_zero_eval R F c)
  have hposQ := hpositive _ hQ (ntPolynomial_zero_eval R F d)
  have hpos : 0 < (ntPolynomial R F c).natDegree * (ntPolynomial R F d).natDegree :=
    Nat.mul_pos hposP hposQ
  rw [← Polynomial.natDegree_comp, hzero, Polynomial.natDegree_zero] at hpos
  exact (Nat.lt_irrefl 0 hpos).elim

theorem ntLinearized_variable (R F : Type) [Field R] [Fintype R] [Field F] :
    ntLinearized R F (Polynomial.X : Polynomial F) := by
  refine ⟨1,fun _ => 1,?_⟩
  simp [ntPolynomial, Fin.sum_univ_one, Polynomial.monomial_one_one_eq_X]

def ntPrintedOrdinaryProductNonclosure : Prop :=
  ¬ (∀ (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F] [Algebra R F],
    ∀ p q : Polynomial F, ntLinearized R F p → ntLinearized R F q → ntLinearized R F (p*q))

theorem ntProveOrdinaryProductNonclosure : ntPrintedOrdinaryProductNonclosure := by
  intro h
  have hw := h (ZMod 3) (ZMod 3) Polynomial.X Polynomial.X
    (ntLinearized_variable _ _) (ntLinearized_variable _ _)
  revert hw
  rintro ⟨k,a,ha⟩
  have hcoef : (ntPolynomial (ZMod 3) (ZMod 3) a).coeff 2 = 0 := by
    rw [← Polynomial.lcoeff_apply, ntPolynomial, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    have hi : (3:ℕ) ^ (i : ℕ) ≠ 2 := by
      by_cases h : i.val=0
      · simp [h]
      · intro he
        have hL := Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ i.val by omega)
        simp [he] at hL
    simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, ZMod.card, hi, Ne.symm hi]
  rw [← ha, ← pow_two, Polynomial.coeff_X_pow] at hcoef
  norm_num at hcoef

def ntPrintedDivisionSides : Prop :=
  ∀ (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F] [Algebra R F],
    ∀ a b : Polynomial F, ntLinearized R F a → ntLinearized R F b → b ≠ 0 →
      (∃! qr : Polynomial F × Polynomial F, ntLinearized R F qr.1 ∧
        ntLinearized R F qr.2 ∧ a = qr.1.comp b + qr.2 ∧ qr.2.degree < b.degree) ∧
      (∃! qr : Polynomial F × Polynomial F, ntLinearized R F qr.1 ∧
        ntLinearized R F qr.2 ∧ a = b.comp qr.1 + qr.2 ∧ qr.2.degree < b.degree)



noncomputable def ncPrintedTrial {F : Type} [Field F] (right : Bool) (q m : ℕ)
    (a b : Polynomial F) : Polynomial F :=
  let gap := a.natDegree - b.natDegree
  let rightExponent := ((m : ℤ) - (b.natDegree : ℤ)) % (m : ℤ)
  let k := if right then (a.leadingCoeff / b.leadingCoeff) ^ (q ^ rightExponent.toNat)
    else a.leadingCoeff / b.leadingCoeff ^ (q ^ gap)
  Polynomial.monomial (q ^ gap) k

noncomputable def ncPrintedRemainder {F : Type} [Field F] (right : Bool) (q m : ℕ)
    (a b : Polynomial F) : Polynomial F :=
  let t := ncPrintedTrial right q m a b
  a - (if right then b.comp t else t.comp b)

inductive ncPrintedDivision {F : Type} [Field F] (right : Bool) (q m : ℕ)
    (b : Polynomial F) : Polynomial F → Polynomial F → Polynomial F → Prop
  | stop (a : Polynomial F) (small : a.degree < b.degree) : ncPrintedDivision right q m b a 0 a
  | step (a s r : Polynomial F) (large : b.degree ≤ a.degree)
      (tail : ncPrintedDivision right q m b (ncPrintedRemainder right q m a b) s r) :
      ncPrintedDivision right q m b a (ncPrintedTrial right q m a b + s) r

def ncPrintedDivisionTerminates (right : Bool) : Prop :=
  ∀ (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F] [Algebra R F]
      [FiniteDimensional R F],
    ∀ a b : Polynomial F, ntLinearized R F a → ntLinearized R F b → b ≠ 0 →
      ∃ s r : Polynomial F, ntLinearized R F s ∧ ntLinearized R F r ∧
        ncPrintedDivision right (Fintype.card R) (Module.finrank R F) b a s r ∧
        a = (if right then b.comp s else s.comp b) + r ∧ (r = 0 ∨ r.degree < b.degree)

private theorem ncPowStep (n : ℕ) (h : 3 ≤ n) : n < 2 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hn : 3 ≤ n
      · have hf := ih hn
        rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ]
        omega
      · have he : n = 2 := by omega
        subst n
        decide

private theorem ncPrintedDivisionGrows {F : Type} [Field F] (right : Bool) {q m : ℕ}
    {a b : Polynomial F} (hq : 2 ≤ q) (hb : b.natDegree = 1) (h : 3 ≤ a.natDegree) :
    a.natDegree < (ncPrintedRemainder right q m a b).natDegree := by
  have ha : a ≠ 0 := by intro hz; simp [hz] at h
  have hb0 : b ≠ 0 := by intro hz; simp [hz] at hb
  have hc : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha
  have hd : b.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hb0
  have ht : (ncPrintedTrial right q m a b).natDegree = q ^ (a.natDegree - 1) := by
    cases right <;> unfold ncPrintedTrial <;> rw [hb] <;> apply Polynomial.natDegree_monomial_eq
    · exact div_ne_zero hc (pow_ne_zero _ hd)
    · exact pow_ne_zero _ (div_ne_zero hc hd)
  have hsmall : a.natDegree < q ^ (a.natDegree - 1) :=
    (ncPowStep _ h).trans_le (Nat.pow_le_pow_left hq _)
  have hcomp : (if right then b.comp (ncPrintedTrial right q m a b)
      else (ncPrintedTrial right q m a b).comp b).natDegree = q ^ (a.natDegree - 1) := by
    cases right <;> simp [Polynomial.natDegree_comp, ht, hb]
  unfold ncPrintedRemainder
  rwa [Polynomial.natDegree_sub_eq_right_of_natDegree_lt (hcomp ▸ hsmall), hcomp]

theorem ncNoPrintedDivision {F : Type} [Field F] {right : Bool} {q m : ℕ}
    {a b s r : Polynomial F} (hq : 2 ≤ q) (hb : b.natDegree = 1)
    (run : ncPrintedDivision right q m b a s r) : ¬ 3 ≤ a.natDegree := by
  induction run with
  | stop a h =>
      intro ha
      have hd := (Polynomial.natDegree_le_natDegree h.le)
      rw [hb] at hd
      omega
  | step a s r h tail ih =>
      intro ha
      have hg := ncPrintedDivisionGrows (m := m) right hq hb ha
      exact ih (by omega)

private theorem ncX4Linearized : ntLinearized (ZMod 2) (ZMod 2) (Polynomial.X ^ 4) := by
  refine ⟨3,fun i => if i=2 then 1 else 0,?_⟩
  simp [ntPolynomial, Fin.sum_univ_succ, ZMod.card, Polynomial.X_pow_eq_monomial 4]

theorem ncRefutePrintedDivision (right : Bool) : ¬ ncPrintedDivisionTerminates right := by
  intro h
  obtain ⟨s,r,_,_,run,_,_⟩ := h (ZMod 2) (ZMod 2) (Polynomial.X ^ 4) Polynomial.X
    ncX4Linearized (ntLinearized_variable _ _) Polynomial.X_ne_zero
  have hh : Module.finrank (ZMod 2) (ZMod 2) = 1 := Module.finrank_self _
  rw [ZMod.card,hh] at run
  exact (ncNoPrintedDivision (by decide) (by simp) run) (by simp)


def ncPrintedRootSpace : Prop :=
  ∀ (R F K : Type) [Field R] [Fintype R] [Field F] [Fintype F] [Field K]
    [Algebra R F] [Algebra R K] [Algebra F K],
    ∀ (p : Polynomial F) (d : ℕ), ntLinearized R F p → p.degree = (Fintype.card R^d : ℕ) →
      let P := p.map (algebraMap F K)
      P.Splits → ∃ V : Submodule R K, (∀ x : K, x ∈ V ↔ P.IsRoot x) ∧
        Module.finrank R V ≤ d ∧ ((∃ x : K, 1 < P.rootMultiplicity x) ↔ p.coeff 1 = 0)

private theorem ncLinearizedDerivative (R F : Type) [Field R] [Fintype R] [Field F]
    [Algebra R F] {k : ℕ} (a : Fin k → F) :
    (ntPolynomial R F a).derivative = Polynomial.C ((ntPolynomial R F a).coeff 1) := by
  classical
  have hq : (Fintype.card R : F) = 0 := by
    rw [← map_natCast (algebraMap R F), FiniteField.cast_card_eq_zero, map_zero]
  rw [ntPolynomial, Polynomial.derivative_sum, ← Polynomial.lcoeff_apply, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val = 0
  · simp [hj, Polynomial.derivative_monomial, Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  · have hp : (Fintype.card R : F)^j.val = 0 := by simp [hq, hj]
    have hs : 1 < Fintype.card R ^ j.val := one_lt_pow₀ Fintype.one_lt_card hj
    simp [Polynomial.derivative_monomial, Polynomial.lcoeff_apply, Polynomial.coeff_monomial,
      Nat.cast_pow, hp, hs.ne, Ne.symm hs.ne]

theorem ncProvePrintedRootSpace : ncPrintedRootSpace := by
  classical
  intro R F K _ _ _ _ _ _ _ _ p d hp degree P _
  obtain ⟨k,a,rfl⟩ := hp
  have hdeg : P.degree = (Fintype.card R ^ d : ℕ) := by
    dsimp [P]
    rwa [Polynomial.degree_map_eq_of_injective (algebraMap F K).injective]
  have hnz : P ≠ 0 := by
    intro hz
    rw [hz, Polynomial.degree_zero] at hdeg
    exact WithBot.bot_ne_coe hdeg
  let V := (ntEvaluationLinear R F K a).ker
  have hv (x : K) : x ∈ V ↔ P.IsRoot x := by
    simp [V,LinearMap.mem_ker,ntEvaluationLinear_apply,P,Polynomial.IsRoot,Polynomial.eval_map]
  let f : V ↪ {x : K // x ∈ P.roots.toFinset} :=
    ⟨fun x => ⟨x.val, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hnz).mpr ((hv x).mp x.property))⟩,
      fun x y h => Subtype.ext (congrArg (fun z : {x : K // x ∈ P.roots.toFinset} => z.val) h)⟩
  letI : Fintype V := Fintype.ofInjective f f.injective
  have hCard : Fintype.card V ≤ P.natDegree :=
    (Fintype.card_le_of_injective f f.injective).trans (by
      rw [Fintype.card_coe]
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
  have hpower : Fintype.card R ^ Module.finrank R V ≤ Fintype.card R ^ d := by
    have hd : P.natDegree = Fintype.card R ^ d :=
      WithBot.coe_inj.mp ((Polynomial.degree_eq_natDegree hnz).symm.trans hdeg)
    rw [← Module.card_eq_pow_finrank (K := R), ← hd]
    exact hCard
  refine ⟨V,hv,(Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hpower,?_⟩
  have hder : P.derivative = Polynomial.C (algebraMap F K ((ntPolynomial R F a).coeff 1)) := by
    dsimp [P]
    rw [Polynomial.derivative_map, ncLinearizedDerivative R F a, Polynomial.map_C]
  constructor
  · rintro ⟨x,hx⟩
    have hroot := ((Polynomial.one_lt_rootMultiplicity_iff_isRoot hnz).mp hx).2
    simpa [hder,Polynomial.IsRoot] using hroot
  · intro hz
    refine ⟨0, (Polynomial.one_lt_rootMultiplicity_iff_isRoot hnz).mpr ⟨?_,?_⟩⟩
    · exact (hv 0).mp (Submodule.zero_mem V)
    · simp [hder,hz,Polynomial.IsRoot]

def ncPrintedSubspacePolynomial : Prop :=
  open Classical in
  ∀ (R K : Type) [Field R] [Fintype R] [Field K] [Algebra R K]
    (V : Submodule R K) [Module.Finite R V],
      haveI : Finite V := Nat.finite_of_card_ne_zero (by
        rw [Module.natCard_eq_pow_finrank (K := R), Nat.card_eq_fintype_card]
        exact pow_ne_zero _ Fintype.card_pos.ne')
      letI : Fintype V := Fintype.ofFinite V
      let P := ∏ x : V, (Polynomial.X - Polynomial.C (x.val : K))
      P.Monic ∧ ntLinearized R K P


noncomputable def ntSparsePoly (R F : Type) [Field R] [Fintype R] [Field F]
    (a : ℕ →₀ F) : Polynomial F :=
  a.sum (fun d c => Polynomial.monomial (Fintype.card R^d) c)

noncomputable def ntConvolution (R F : Type) [Field R] [Fintype R] [Field F]
    (a b : ℕ →₀ F) : ℕ →₀ F :=
  a.sum fun i ai => b.sum fun j bj => Finsupp.single (i+j) (ai*bj^(Fintype.card R^i))

theorem ntSparsePoly_linearized (R F : Type) [Field R] [Fintype R] [Field F]
    (a : ℕ →₀ F) : ntLinearized R F (ntSparsePoly R F a) := by
  classical
  let k := a.support.sup id + 1
  refine ⟨k,fun i => a i,?_⟩
  unfold ntSparsePoly ntPolynomial Finsupp.sum
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.monomial (Fintype.card R^i) (a i)) k]
  apply Finset.sum_subset
  · intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  · intro i _ hi
    simp [Finsupp.notMem_support_iff.mp hi]

theorem ntPowerRingMap (R M : Type) [Field R] [Fintype R] [CommRing M] [Algebra R M]
    (i : ℕ) (x : M) : ((FiniteField.frobeniusAlgHom R M)^i) x =
      x ^ (Fintype.card R^i) := by
  simp_rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

theorem ntSparsePoly_comp_formula (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (a b : ℕ →₀ F) :
    (ntSparsePoly R F a).comp (ntSparsePoly R F b) =
      a.sum (fun i ai => b.sum (fun j bj =>
        Polynomial.monomial (Fintype.card R^(i+j)) (ai * bj^(Fintype.card R^i)))) := by
  classical
  unfold ntSparsePoly Finsupp.sum
  rw [Polynomial.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.monomial_comp]
  let E := (FiniteField.frobeniusAlgHom R (Polynomial F))^i
  have hp : (∑ j ∈ b.support, Polynomial.monomial (Fintype.card R ^ j) (b j))^
      (Fintype.card R^i) = ∑ j ∈ b.support,
        (Polynomial.monomial (Fintype.card R ^ j) (b j))^(Fintype.card R^i) := by
    simpa only [E,ntPowerRingMap] using map_sum E (fun j => Polynomial.monomial (Fintype.card R^j) (b j)) b.support
  rw [hp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.monomial_pow, Polynomial.C_mul_monomial]
  simp [pow_add, mul_comm]

def ntPrintedCompositionFormula : Prop :=
  ∀ (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F] [Algebra R F],
    ∀ a b : ℕ →₀ F,
      (ntSparsePoly R F a).comp (ntSparsePoly R F b) = ntSparsePoly R F (ntConvolution R F a b) ∧
      ntLinearized R F ((ntSparsePoly R F a).comp (ntSparsePoly R F b)) ∧
      ∀ d₁ d₂ : ℕ,
        (ntSparsePoly R F a).degree = (Fintype.card R^d₁ : ℕ) →
        (ntSparsePoly R F b).degree = (Fintype.card R^d₂ : ℕ) →
        ((ntSparsePoly R F a).comp (ntSparsePoly R F b)).degree = (Fintype.card R^(d₁+d₂) : ℕ) ∧
        ((ntSparsePoly R F b).comp (ntSparsePoly R F a)).degree = (Fintype.card R^(d₁+d₂) : ℕ)

theorem ntSparsePoly_additive (R F : Type) [Field R] [Fintype R] [Field F]
    (a b : ℕ →₀ F) :
    ntSparsePoly R F (a+b) = ntSparsePoly R F a + ntSparsePoly R F b := by
  unfold ntSparsePoly
  rw [Finsupp.sum_add_index]
  · intro i
    simp
  · intro i _ x y
    exact map_add (Polynomial.monomial (R:=F) (Fintype.card R^i)) x y

theorem ntSparsePoly_single (R F : Type) [Field R] [Fintype R] [Field F] (i : ℕ) (a : F) :
    ntSparsePoly R F (Finsupp.single i a) = Polynomial.monomial (Fintype.card R^i) a := by
  unfold ntSparsePoly
  rw [Finsupp.sum_single_index]
  simp

theorem ntProveCompositionFormula : ntPrintedCompositionFormula := by
  intro R F _ _ _ _ _ a b
  have hc : (ntSparsePoly R F a).comp (ntSparsePoly R F b) = ntSparsePoly R F (ntConvolution R F a b) := by
    rw [ntSparsePoly_comp_formula]
    let e : (ℕ →₀ F) →+ Polynomial F :=
      { toFun := ntSparsePoly R F
        map_zero' := by simp [ntSparsePoly]
        map_add' := ntSparsePoly_additive R F }
    change _ = e _
    unfold ntConvolution Finsupp.sum
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact (ntSparsePoly_single R F (i+j) (a i*b j^(Fintype.card R^i))).symm
  refine ⟨hc,hc.symm ▸ ntSparsePoly_linearized R F _,?_⟩
  intro d₁ d₂ h₁ h₂
  have hd₁ : 0 < (ntSparsePoly R F a).degree := by
    rw [h₁]
    exact WithBot.coe_pos.mpr (pow_pos Fintype.card_pos _)
  have hd₂ : 0 < (ntSparsePoly R F b).degree := by
    rw [h₂]
    exact WithBot.coe_pos.mpr (pow_pos Fintype.card_pos _)
  constructor
  · rw [Polynomial.degree_comp hd₂, h₁, h₂, pow_add]
    norm_cast
  · rw [Polynomial.degree_comp hd₁, h₁, h₂, pow_add]
    norm_cast
    exact Nat.mul_comm _ _



theorem ntSparsePoly_smul (R F : Type) [Field R] [Fintype R] [Field F]
    (c : F) (a : ℕ →₀ F) : ntSparsePoly R F (c • a) = c • ntSparsePoly R F a := by
  unfold ntSparsePoly
  rw [Finsupp.sum_smul_index']
  · simp [Finsupp.sum, Finset.smul_sum, Polynomial.smul_monomial]
  · intro
    simp

theorem ntPolynomial_hasSparseForm (R F : Type) [Field R] [Fintype R] [Field F]
    {k : ℕ} (v : Fin k → F) :
    ntPolynomial R F v = ntSparsePoly R F (∑ i : Fin k, Finsupp.single (i:ℕ) (v i)) := by
  let E : (ℕ →₀ F) →+ Polynomial F :=
    { toFun := ntSparsePoly R F
      map_zero' := by simp [ntSparsePoly]
      map_add' := ntSparsePoly_additive R F }
  change ntPolynomial R F v = E _
  rw [map_sum]
  unfold ntPolynomial
  apply Finset.sum_congr rfl
  intro i _
  exact (ntSparsePoly_single R F (i:ℕ) (v i)).symm

def ntPrintedScaleAdd : Prop :=
  ∀ (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F] [Algebra R F],
    ∀ (p q : Polynomial F) (a b : F), ntLinearized R F p → ntLinearized R F q →
      ntLinearized R F (a • p + b • q)

theorem ntProveScaleAdd : ntPrintedScaleAdd := by
  intro R F _ _ _ _ _ p q a b hp hq
  rcases hp with ⟨m,c,rfl⟩
  rcases hq with ⟨n,d,rfl⟩
  rw [ntPolynomial_hasSparseForm R F c, ntPolynomial_hasSparseForm R F d,
    ← ntSparsePoly_smul R F, ← ntSparsePoly_smul R F, ← ntSparsePoly_additive R F]
  apply ntSparsePoly_linearized

theorem ntCompSubOfLinearized (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (p x y : Polynomial F) (hp : ntLinearized R F p) :
    p.comp (x-y) = p.comp x - p.comp y := by
  rcases hp with ⟨n,a,rfl⟩
  change (ntPolynomial R F a).eval₂ (algebraMap F (Polynomial F)) (x-y) =
    (ntPolynomial R F a).eval₂ (algebraMap F (Polynomial F)) x -
    (ntPolynomial R F a).eval₂ (algebraMap F (Polynomial F)) y
  simp only [← ntEvaluationLinear_apply R F (Polynomial F), map_sub]

theorem ntLinearizedCompClosed (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F]
    [Algebra R F] (p q : Polynomial F) (hp : ntLinearized R F p) (hq : ntLinearized R F q) :
    ntLinearized R F (p.comp q) := by
  rcases hp with ⟨m,a,rfl⟩
  rcases hq with ⟨n,b,rfl⟩
  rw [ntPolynomial_hasSparseForm R F a, ntPolynomial_hasSparseForm R F b]
  exact (ntProveCompositionFormula R F _ _).2.1


def ncPrintedCompositionRingLaws : Prop :=
  ∀ (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F] [Algebra R F],
    ntLinearized R F (0 : Polynomial F) ∧ ntLinearized R F (Polynomial.X : Polynomial F) ∧
    ∀ p s t : Polynomial F, ntLinearized R F p → ntLinearized R F s → ntLinearized R F t →
      ntLinearized R F (p + s) ∧ ntLinearized R F (-p) ∧ ntLinearized R F (p.comp s) ∧
      (p.comp s).comp t = p.comp (s.comp t) ∧
      (p+s).comp t = p.comp t + s.comp t ∧ p.comp (s+t) = p.comp s + p.comp t ∧
      p.comp Polynomial.X = p ∧ Polynomial.X.comp p = p ∧
      (0 : Polynomial F).comp p = 0 ∧ p.comp 0 = 0 ∧
      (p ≠ 0 → s ≠ 0 → p.comp s ≠ 0 ∧ 0 < p.natDegree ∧
        (p.comp s).natDegree = p.natDegree * s.natDegree)

private theorem ncProveCompositionRingLaws : ncPrintedCompositionRingLaws := by
  intro R F _ _ _ _ _
  have hz : ntLinearized R F (0 : Polynomial F) := ⟨0, Fin.elim0, by simp [ntPolynomial]⟩
  refine ⟨hz, ntLinearized_variable R F,?_⟩
  intro p s t hp hs ht
  have hadd : p.comp (s+t) = p.comp s + p.comp t := by
    obtain ⟨k,a,rfl⟩ := hp
    change (ntPolynomial R F a).eval₂ (algebraMap F (Polynomial F)) (s+t) =
      (ntPolynomial R F a).eval₂ (algebraMap F (Polynomial F)) s +
        (ntPolynomial R F a).eval₂ (algebraMap F (Polynomial F)) t
    simp only [← ntEvaluationLinear_apply R F (Polynomial F), map_add]
  have hp0 : p.eval 0 = 0 := by
    obtain ⟨k,a,rfl⟩ := hp
    exact ntPolynomial_zero_eval R F a
  refine ⟨?_, ?_, ntLinearizedCompClosed R F p s hp hs, Polynomial.comp_assoc p s t,
    Polynomial.add_comp, hadd, Polynomial.comp_X, Polynomial.X_comp,
    Polynomial.zero_comp, by rw [Polynomial.comp_zero,hp0,Polynomial.C_0],?_⟩
  · simpa using ntProveScaleAdd R F p s 1 1 hp hs
  · simpa using ntProveScaleAdd R F p (0 : Polynomial F) (-1) 0 hp hz
  · intro hp' hs'
    refine ⟨ntProveCompositionNoZeroDivisors R F p s hp hs hp' hs', ?_, Polynomial.natDegree_comp⟩
    apply Polynomial.natDegree_pos_iff_degree_pos.mpr
    exact Polynomial.degree_pos_of_eval₂_root hp' (RingHom.id F) hp0 (fun _ h => h)

def ncCompositionCanBeNoncommutative : Prop :=
  ∀ (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F] [Algebra R F],
    Fintype.card R < Fintype.card F →
    ∃ p s : Polynomial F, ntLinearized R F p ∧ ntLinearized R F s ∧ p.comp s ≠ s.comp p

private theorem ncProveCompositionCanBeNoncommutative : ncCompositionCanBeNoncommutative := by
  classical
  intro R F _ _ _ _ _ hcard
  let q := Fintype.card R
  have hq : 1 < q := Fintype.one_lt_card
  let f : Polynomial F := Polynomial.X ^ q - Polynomial.X
  have he : f.natDegree = q := by
    have hh : (Polynomial.X : Polynomial F).natDegree < (Polynomial.X ^ q : Polynomial F).natDegree := by
      simpa [Polynomial.natDegree_pow] using hq
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hh,Polynomial.natDegree_pow]
    simp
  have hf : f ≠ 0 := by intro hz; rw [hz,Polynomial.natDegree_zero] at he; omega
  obtain ⟨c,hc⟩ : ∃ c : F, c ^ q ≠ c := by
    by_contra! hall
    have hsub : (Finset.univ : Finset F) ⊆ f.roots.toFinset := by
      intro a _
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot]
      simp [f,hall a]
    have hle := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f))
    rw [Finset.card_univ, he] at hle
    exact (not_le_of_gt hcard) hle
  let p : Polynomial F := Polynomial.X ^ q
  let s : Polynomial F := Polynomial.C c * Polynomial.X
  have hp : ntLinearized R F p := by
    refine ⟨2,fun i => if i=1 then 1 else 0,?_⟩
    simp [p,q,ntPolynomial,Fin.sum_univ_succ,Polynomial.monomial_one_right_eq_X_pow]
  have hs : ntLinearized R F s := by
    refine ⟨1,fun _ => c,?_⟩
    simp [s,ntPolynomial,Polynomial.C_mul_X_eq_monomial]
  refine ⟨p,s,hp,hs,?_⟩
  intro hh
  apply hc
  have hh' := congrArg (fun P : Polynomial F => P.eval 1) hh
  simpa [p,s,Polynomial.eval_comp] using hh'

def ncPrintedCompositionRing : Prop := ncPrintedCompositionRingLaws ∧ ncCompositionCanBeNoncommutative

theorem ncProvePrintedCompositionRing : ncPrintedCompositionRing :=
  ⟨ncProveCompositionRingLaws, ncProveCompositionCanBeNoncommutative⟩



def ntPrintedNormalizedRate : Prop :=
  ∀ (ℓ m k : ℕ), 0 < ℓ → 0 < m → 0 < k → k ≤ ℓ →
    let N := (ℓ+m : ℕ)
    let frac := (ℓ:ℝ) / N
    let dist := (ℓ-k+1 : ℕ)/(ℓ:ℝ)
    let rate := (m*k : ℕ)/((N:ℝ)*ℓ)
    rate = (1-frac)*(1-dist+1/(frac*N))

theorem ntProveNormalizedRate : ntPrintedNormalizedRate := by
  intro ℓ m k hl hm _ hk
  dsimp
  have hlR : (ℓ:ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  have hN : (ℓ:ℝ) + (m:ℝ) ≠ 0 := by positivity
  push_cast [Nat.cast_sub hk]
  field_simp [hlR,hN]
  <;> ring

noncomputable def ntHeaderSpace (R F : Type) [Field R] [Field F] [Algebra R F]
    {ℓ : ℕ} (A : Fin ℓ → F) (y : Fin ℓ → F) : Submodule R (ntAmbient R F A) :=
  Submodule.span R (Set.range (fun i => (ntPoint R F A i, y i)))

def ntPrintedHeaderSpecialCase : Prop :=
  ∀ (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F] [Algebra R F],
    ∀ (ℓ : ℕ) (A : Fin ℓ → F), LinearIndependent R A →
      Set.range (@ntEvalGraph R F _ _ _ _ ℓ ℓ A) = Set.range (ntHeaderSpace R F A)

theorem ntProveHeaderSpecialCase : ntPrintedHeaderSpecialCase := by
  intro R F _ _ _ _ _ ℓ A hA
  let E : (Fin ℓ → F) → (Fin ℓ → F) :=
    fun f i => ntEvaluationLinear R F F f (A i)
  have hEinj : Function.Injective E := by
    intro a b eq
    apply ntPolynomial_injective R F ℓ
    apply ntRootComparison R F F _ _ ⟨ℓ,a,rfl⟩ ⟨ℓ,b,rfl⟩
      (ntPolynomial_degree R F a) (ntPolynomial_degree R F b) A hA
    intro i
    simpa only [← ntEvaluationLinear_apply R F F] using congrFun eq i
  have hEsurj : Function.Surjective E := Finite.surjective_of_injective hEinj
  ext V
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨E a,(ntLiftGraphSpan R F A hA a).symm⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨a,rfl⟩ := hEsurj y
    exact ⟨a,ntLiftGraphSpan R F A hA a⟩



def ntPrintedCodeSingletonGap : Prop :=
  ∀ (q ℓ m k : ℕ), 2 ≤ q → 0 < k → k ≤ ℓ → 0 < m →
    let N := ℓ+m
    let D := 2*(ℓ-k+1)
    nkGaussian q (N-(D-2)/2) (ℓ-(D-2)/2) = nkGaussian q (m+k) k ∧
    nkGaussian q (m+k) k < 4*(q:ℝ)^(m*k) ∧
    let frac := (ℓ:ℝ)/N
    let dist := (ℓ-k+1 : ℕ)/(ℓ:ℝ)
    let rate := (m*k : ℕ)/((N:ℝ)*ℓ)
    rate = (1-frac)*(1-dist+1/(frac*N))

theorem ntProveCodeSingletonGap : ntPrintedCodeSingletonGap := by
  intro q ℓ m k hq hk hkl hm
  dsimp
  have hD : (2*(ℓ-k+1)-2)/2 = ℓ-k := by omega
  have hN : ℓ+m-(ℓ-k)=m+k := by omega
  have hL : ℓ-(ℓ-k)=k := by omega
  rw [hD,hN,hL]
  refine ⟨rfl,?_,ntProveNormalizedRate ℓ m k (by omega) hm hk hkl⟩
  have upper := (nkGaussianNormBounds q (m+k) k hq hk (by omega)).2
  rw [Nat.add_sub_cancel_right, Nat.mul_comm k m] at upper
  have hp : (0:ℝ) < (q:ℝ)^(m*k) := by
    have hq0 : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
    positivity
  exact (div_lt_iff₀ hp).mp upper



theorem ntPolynomial_natDegreeBound (R F : Type) [Field R] [Fintype R] [Field F]
    {d : ℕ} (a : Fin d → F) :
    (ntPolynomial R F a).natDegree ≤ Fintype.card R^(d-1) := by
  have q1 : 1 < Fintype.card R := Fintype.one_lt_card
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro n hn
  rw [← Polynomial.lcoeff_apply, ntPolynomial, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hi : Fintype.card R^(i : ℕ) ≤ Fintype.card R^(d-1) :=
    Nat.pow_le_pow_right (by omega) (by have := i.isLt; omega)
  have hne : Fintype.card R^(i : ℕ) ≠ n := ne_of_lt (hi.trans_lt hn)
  simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Ne.symm hne]

def ntPrintedKeyEquation : Prop :=
  ∀ (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F] [Algebra R F],
    ∀ (ℓ k τ : ℕ) (A : Fin ℓ → F) (U : Submodule R (ntAmbient R F A))
      (f : Fin k → F) (a : Fin τ → F) (b : Fin (τ-k+1) → F),
      0 < k → k ≤ τ → k ≤ ℓ → LinearIndependent R A →
      τ ≤ Module.finrank R (U ⊓ ntEvalGraph R F A f : Submodule R (ntAmbient R F A)) →
      ((ntPolynomial R F a) ≠ 0 ∨ (ntPolynomial R F b) ≠ 0) →
      (∀ v ∈ U, (ntPolynomial R F a).eval v.1.val + (ntPolynomial R F b).eval v.2 = 0) →
      (ntPolynomial R F b) ≠ 0 ∧
      (ntPolynomial R F a) + (ntPolynomial R F b).comp (ntPolynomial R F f) = 0 ∧
      ∀ g : Polynomial F, ntLinearized R F g →
        (ntPolynomial R F a) + (ntPolynomial R F b).comp g = 0 →
        g = ntPolynomial R F f

theorem ntProveKeyEquation : ntPrintedKeyEquation := by
  intro R F _ _ _ _ _ ℓ k τ A U f a b hk hτ _ _ hdim hnon vanish
  let fx := ntPolynomial R F f
  let qx := ntPolynomial R F a
  let qy := ntPolynomial R F b
  let h := qx + qy.comp fx
  have hf : ntLinearized R F fx := ⟨k,f,rfl⟩
  have hx : ntLinearized R F qx := ⟨τ,a,rfl⟩
  have hy : ntLinearized R F qy := ⟨τ-k+1,b,rfl⟩
  have hl : ntLinearized R F h := by
    have hc := ntLinearizedCompClosed R F qy fx hy hf
    simpa [h] using ntProveScaleAdd R F qx (qy.comp fx) 1 1 hx hc
  have ht : 0 < τ := by omega
  have hd : h.degree < (Fintype.card R^τ : ℕ) := by
    have hyf : (qy.comp fx).natDegree ≤ Fintype.card R^(τ-1) := by
      rw [Polynomial.natDegree_comp]
      have hm := Nat.mul_le_mul (ntPolynomial_natDegreeBound R F b) (ntPolynomial_natDegreeBound R F f)
      have exp : (τ-k+1-1)+(k-1)=τ-1 := by omega
      simpa only [← pow_add, exp] using hm
    have hs : h.natDegree ≤ Fintype.card R^(τ-1) :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (ntPolynomial_natDegreeBound R F a) hyf)
    have hq1 : 1 < Fintype.card R := Fintype.one_lt_card
    have hlt := hs.trans_lt (Nat.pow_lt_pow_right hq1 (show τ-1 < τ by omega))
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hlt)
  obtain ⟨v,hv,hmem⟩ := ntIndependentSubmoduleFamily R (ntAmbient R F A)
    (U ⊓ ntEvalGraph R F A f) τ hdim
  have hF (i : Fin τ) : (v i).2 = fx.eval₂ (algebraMap F F) (v i).1.val := by
    rw [← ntEvaluationLinear_apply R F F]
    exact (LinearMap.mem_graph_iff _ _).1 (Submodule.mem_inf.mp (hmem i)).2
  have hF' (i : Fin τ) : (v i).2 = fx.eval (v i).1.val := by
    simpa only [Algebra.algebraMap_self, Polynomial.eval₂_id] using hF i
  have hli := ntProjectionOfLiftIndependent R F A fx hf v hv hF
  have h0 : h = 0 := by
    have hdeg0 : (0 : Polynomial F).degree < (Fintype.card R^τ : ℕ) := by simp
    have hlin0 : ntLinearized R F (0 : Polynomial F) := ⟨0,fun _ => 0,by simp [ntPolynomial]⟩
    apply ntRootComparison R F F _ _ hl hlin0 hd hdeg0 _ hli
    intro i
    have hz := vanish (v i) (Submodule.mem_inf.mp (hmem i)).1
    simp only [Polynomial.eval₂_zero]
    change h.eval (v i).1.val = 0
    unfold h
    rw [Polynomial.eval_add, Polynomial.eval_comp, ← hF' i]
    exact hz
  have hY : qy ≠ 0 := by
    intro hy0
    have hx0 : qx = 0 := by simpa [h, hy0] using h0
    exact hnon.elim (fun H => H hx0) (fun H => H hy0)
  refine ⟨hY,h0,?_⟩
  intro g hg hgzero
  by_contra hne
  have hc : qy.comp (g-fx) = 0 := by
    rw [ntCompSubOfLinearized R F qy g fx hy]
    have ha : qx + qy.comp g = 0 := hgzero
    have hb : qx + qy.comp fx = 0 := h0
    linear_combination ha - hb
  have hs : ntLinearized R F (g-fx) := by
    simpa [sub_eq_add_neg] using ntProveScaleAdd R F g fx 1 (-1) hg hf
  exact ntProveCompositionNoZeroDivisors R F qy (g-fx) hy hs hY (sub_ne_zero.mpr hne) hc



noncomputable def ntAxis (F : Type) [Field F] (side : Bool) (i : ℕ) : NtBivariate F :=
  Finsupp.single (side,i) 1

theorem ntBivEvaluate_single (R F : Type) [Field R] [Fintype R] [Field F]
    (u : Bool × ℕ) (c x y : F) :
    ntBivEvaluate R F (Finsupp.single u c) x y =
      c * (if u.1 then y else x)^(Fintype.card R^u.2) := by
  simp [ntBivEvaluate, Finsupp.sum_single_index]

noncomputable def ntEvalBivAdd (R F : Type) [Field R] [Fintype R] [Field F] (x y : F) :
    NtBivariate F →+ F where
  toFun p := ntBivEvaluate R F p x y
  map_zero' := by simp [ntBivEvaluate]
  map_add' p q := by
    unfold ntBivEvaluate
    rw [Finsupp.sum_add_index]
    · intro
      simp
    · intro m _ u v
      exact add_mul u v _

theorem ntBivEvaluate_sub (R F : Type) [Field R] [Fintype R] [Field F]
    (p q : NtBivariate F) (x y : F) :
    ntBivEvaluate R F (p-q) x y = ntBivEvaluate R F p x y - ntBivEvaluate R F q x y :=
  map_sub (ntEvalBivAdd R F x y) p q

theorem ntBivQPower_single (R F : Type) [Field R] [Fintype R] [Field F]
    (u : Bool × ℕ) (a : F) : ntBivQPower R F (Finsupp.single u a) =
      Finsupp.single (ntShiftTag u) (a^Fintype.card R) := by
  simp [ntBivQPower, Finsupp.mapRange_single, Finsupp.mapDomain_single]

theorem ntBivQPower_sub (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (p q : NtBivariate F) :
    ntBivQPower R F (p-q) = ntBivQPower R F p - ntBivQPower R F q := by
  let φ : F →+ F := (FiniteField.frobeniusAlgHom R F).toRingHom.toAddMonoidHom
  let E : NtBivariate F →+ NtBivariate F :=
    (Finsupp.mapDomain.addMonoidHom ntShiftTag).comp (Finsupp.mapRange.addMonoidHom φ)
  exact map_sub E p q

theorem ntLeadKey_two (F : Type) [Field F] (k : ℕ) (s t : Bool × ℕ) (hs : s≠t)
    (a b : F) (ha : a≠0) (hb : b≠0) :
    ntLeadKey F k (Finsupp.single s a + Finsupp.single t b) =
      max (ntWeightKey k s) (ntWeightKey k t) := by
  classical
  unfold ntLeadKey
  have hdis : Disjoint (Finsupp.single s a).support (Finsupp.single t b).support := by
    simpa [Finsupp.support_single_ne_zero, ha,hb] using hs
  rw [Finsupp.support_add_eq hdis, Finset.sup_union]
  simp [Finsupp.support_single_ne_zero,ha,hb]

theorem ntBivEvalAxis (R F : Type) [Field R] [Fintype R] [Field F] (side : Bool) (i : ℕ)
    (x y : F) :
    ntBivEvaluate R F (ntAxis F side i) x y = (if side then y else x)^(Fintype.card R^i) := by
  simp [ntAxis,ntBivEvaluate_single]

theorem ntBivQPowerAxis (R F : Type) [Field R] [Fintype R] [Field F] (side : Bool) (i : ℕ) :
    ntBivQPower R F (ntAxis F side i) = ntAxis F side (i+1) := by
  simp [ntAxis,ntBivQPower_single,ntShiftTag]

theorem ntInitialWeightX (F : Type) [Field F] :
    ntWeightedDegree F 2 (ntAxis F false 0) = 0 := by
  simp [ntWeightedDegree,ntLeadKey,ntWeightKey,ntAxis]

theorem ntInitialWeightY (F : Type) [Field F] :
    ntWeightedDegree F 2 (ntAxis F true 0) = 1 := by
  simp [ntWeightedDegree,ntLeadKey,ntWeightKey,ntAxis]

theorem ntFirstStepWeightX (F : Type) [Field F] :
    ntWeightedDegree F 2 (ntAxis F false 1 - ntAxis F false 0) = 1 := by
  rw [sub_eq_add_neg]
  simp only [ntAxis, ← Finsupp.single_neg, ntWeightedDegree]
  rw [ntLeadKey_two _ _ _ _ (by decide) 1 (-1) one_ne_zero (neg_ne_zero.mpr one_ne_zero)]
  decide

theorem ntFirstStepWeightY (F : Type) [Field F] :
    ntWeightedDegree F 2 (ntAxis F false 0 - ntAxis F true 0) = 1 := by
  rw [sub_eq_add_neg]
  simp only [ntAxis, ← Finsupp.single_neg, ntWeightedDegree]
  rw [ntLeadKey_two _ _ _ _ (by decide) 1 (-1) one_ne_zero (neg_ne_zero.mpr one_ne_zero)]
  decide

theorem ntSecondStepLeadLower (F : Type) [Field F] (c : F) :
    5 ≤ ntLeadKey F 2
      (ntAxis F false 2 - ntAxis F false 1 - c • (ntAxis F false 1 - ntAxis F false 0)) := by
  have hh : (false,2) ∈
      (ntAxis F false 2 - ntAxis F false 1 - c • (ntAxis F false 1 - ntAxis F false 0)).support := by
    rw [Finsupp.mem_support_iff]
    simp [ntAxis, Finsupp.single_apply, Finsupp.smul_apply, Finsupp.sub_apply]
  exact (Finset.le_sup (f := ntWeightKey 2) hh)

theorem ntSecondStepWeightY (F : Type) [Field F] (c : F) (hc : c≠0) :
    ntWeightedDegree F 2 (c • (ntAxis F true 0 - ntAxis F false 1)) = 1 := by
  rw [smul_sub,sub_eq_add_neg]
  simp only [ntAxis, Finsupp.smul_single, ← Finsupp.single_neg, smul_eq_mul, mul_one, ntWeightedDegree]
  rw [ntLeadKey_two _ _ _ _ (by decide) c (-c) hc (neg_ne_zero.mpr hc)]
  decide

theorem ntLiteralInterpolationTwoPoints (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (a : F) (ha : a^Fintype.card R ≠ a) :
    ntInterpolationOutput R F 2 [(1,1),(a,a^Fintype.card R)] =
      (a^Fintype.card R-a) • (ntAxis F true 0 - ntAxis F false 1) := by
  classical
  let X0 := ntAxis F false 0
  let X1 := ntAxis F false 1
  let X2 := ntAxis F false 2
  let Y0 := ntAxis F true 0
  let δ := a^Fintype.card R-a
  have hd : δ ≠ 0 := sub_ne_zero.mpr ha
  have hs1 : ntInterpolationStep R F 2 (X0,Y0) (1,1) = (X1-X0,X0-Y0) := by
    have h₁ : ntBivEvaluate R F X0 1 1 = 1 := by simp [X0,ntBivEvalAxis]
    have h₂ : ntBivEvaluate R F Y0 1 1 = 1 := by simp [Y0,ntBivEvalAxis]
    have hw₁ : ntWeightedDegree F 2 X0 = 0 := ntInitialWeightX F
    have hw₂ : ntWeightedDegree F 2 Y0 = 1 := ntInitialWeightY F
    unfold ntInterpolationStep
    dsimp only
    simp [h₁,h₂,hw₁,hw₂, X0, X1,ntBivQPowerAxis]
  have hs2 : ntInterpolationStep R F 2 (X1-X0,X0-Y0) (a,a^Fintype.card R) =
      (X2-X1-δ^(Fintype.card R-1) • (X1-X0), δ • (Y0-X1)) := by
    have h₁ : ntBivEvaluate R F (X1-X0) a (a^Fintype.card R) = δ := by
      simp [ntBivEvaluate_sub, X0, X1, ntBivEvalAxis,δ]
    have h₂ : ntBivEvaluate R F (X0-Y0) a (a^Fintype.card R) = -δ := by
      simp [ntBivEvaluate_sub, X0, Y0, ntBivEvalAxis,δ]
    have hw₁ : ntWeightedDegree F 2 (X1-X0) = 1 := ntFirstStepWeightX F
    have hw₂ : ntWeightedDegree F 2 (X0-Y0) = 1 := ntFirstStepWeightY F
    unfold ntInterpolationStep
    dsimp only
    simp only [h₁,h₂,hd,neg_eq_zero,ite_eq_right_iff,if_false,hw₁,hw₂,le_refl,if_true,
      ntBivQPower_sub R F, X0, X1, X2,ntBivQPowerAxis]
    apply Prod.ext
    · rfl
    · simp only [smul_sub, neg_smul]
      abel
  have hWX : 1 < ntWeightedDegree F 2 (X2-X1-δ^(Fintype.card R-1) • (X1-X0)) := by
    have hh := ntSecondStepLeadLower F (δ^(Fintype.card R-1))
    unfold ntWeightedDegree
    dsimp only [X2,X1,X0]
    omega
  have hWY : ntWeightedDegree F 2 (δ • (Y0-X1))=1 := ntSecondStepWeightY F δ hd
  unfold ntInterpolationOutput ntInterpolationState
  change (if ntWeightedDegree F 2 (ntInterpolationStep R F 2
      (ntInterpolationStep R F 2 (X0,Y0) (1,1)) (a,a^Fintype.card R)).2 <
    ntWeightedDegree F 2 (ntInterpolationStep R F 2
      (ntInterpolationStep R F 2 (X0,Y0) (1,1)) (a,a^Fintype.card R)).1
    then (ntInterpolationStep R F 2 (ntInterpolationStep R F 2 (X0,Y0) (1,1)) (a,a^Fintype.card R)).2
    else (ntInterpolationStep R F 2 (ntInterpolationStep R F 2 (X0,Y0) (1,1)) (a,a^Fintype.card R)).1) = _
  simp [hs1,hs2,hWY,hWX,δ,X1,Y0]



noncomputable def ntBivariatePart (R F : Type) [Field R] [Fintype R] [Field F]
    (side : Bool) : NtBivariate F →ₗ[F] Polynomial F :=
  Finsupp.linearCombination F
    (fun monomial : Bool × ℕ =>
      if monomial.1=side then Polynomial.X^(Fintype.card R^monomial.2) else 0)

theorem ntBivariatePart_axis (R F : Type) [Field R] [Fintype R] [Field F]
    (side selected : Bool) (i : ℕ) :
    ntBivariatePart R F selected (ntAxis F side i) =
      if side=selected then Polynomial.X^(Fintype.card R^i) else 0 := by
  simp [ntBivariatePart,ntAxis,Finsupp.linearCombination_single]

noncomputable def ntDecoderDividend (R F : Type) [Field R] [Fintype R] [Field F]
    (k : ℕ) (points : List (F × F)) : Polynomial F :=
  -ntBivariatePart R F false (ntInterpolationOutput R F k points)

noncomputable def ntDecoderDivisor (R F : Type) [Field R] [Fintype R] [Field F]
    (k : ℕ) (points : List (F × F)) : Polynomial F :=
  ntBivariatePart R F true (ntInterpolationOutput R F k points)

def ntDecodedLiterally (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (k : ℕ) (points : List (F × F)) (f r : Polynomial F) : Prop :=
  ncPrintedDivision true (Fintype.card R) (Module.finrank R F)
    (ntDecoderDivisor R F k points) (ntDecoderDividend R F k points) f r

theorem ntTwoPointDivisionPolynomials (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (hq : Fintype.card R = 3) (x : F) (hx : x^3≠x) :
    ntDecoderDivisor R F 2 [(1,1),(x,x^3)] = Polynomial.monomial 1 (x^3-x) ∧
    ntDecoderDividend R F 2 [(1,1),(x,x^3)] = Polynomial.monomial 3 (x^3-x) := by
  let δ := x^3-x
  have hd : δ≠0 := sub_ne_zero.mpr hx
  have hp : ntInterpolationOutput R F 2 [(1,1),(x,x^3)] =
      δ • (ntAxis F true 0 - ntAxis F false 1) := by
    simpa only [hq,δ] using ntLiteralInterpolationTwoPoints R F x (by simpa only [hq] using hx)
  unfold ntDecoderDivisor ntDecoderDividend
  rw [hp]
  have hy : ntBivariatePart R F true (δ • (ntAxis F true 0 - ntAxis F false 1)) =
      Polynomial.monomial 1 δ := by
    simp [map_smul,map_sub,ntBivariatePart_axis,hq,Polynomial.smul_monomial,
      Polynomial.X_pow_eq_monomial 1]
  have hx' : -(ntBivariatePart R F false (δ • (ntAxis F true 0 - ntAxis F false 1))) =
      Polynomial.monomial 3 δ := by
    simp [map_smul,map_sub,ntBivariatePart_axis,hq,Polynomial.smul_monomial,
      Polynomial.X_pow_eq_monomial 3]
  exact ⟨hy,hx'⟩

theorem ntTwoPointDivisionNoRun (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (hq : Fintype.card R = 3) (x : F) (hx : x^3≠x) :
    ntDecoderDivisor R F 2 [(1,1),(x,x^3)] ≠ 0 ∧
    ∀ f r : Polynomial F, ¬ ntDecodedLiterally R F 2 [(1,1),(x,x^3)] f r := by
  let δ := x^3-x
  have hd : δ≠0 := sub_ne_zero.mpr hx
  obtain ⟨hy,hx'⟩ := ntTwoPointDivisionPolynomials R F hq x hx
  refine ⟨?_,?_⟩
  · rw [hy]
    intro hz
    apply hd
    simpa using congrArg (fun p : Polynomial F => p.coeff 1) hz
  intro f r h
  unfold ntDecodedLiterally at h
  rw [hy,hx',hq] at h
  have hdegB : (Polynomial.monomial 1 δ).natDegree = 1 := Polynomial.natDegree_monomial_eq _ hd
  have hdegA : (Polynomial.monomial 3 δ).natDegree = 3 := Polynomial.natDegree_monomial_eq _ hd
  exact ncNoPrintedDivision (by decide) hdegB h (by rw [hdegA])

theorem ntNotFixedExists (m : ℕ) (hm : 1 < m) :
    ∃ a : GaloisField 3 m, a^3≠a := by
  let F := GaloisField 3 m
  letI : Fintype F := Fintype.ofFinite F
  let p : Polynomial F := Polynomial.X^3-Polynomial.X
  have hd : p.natDegree = 3 := by
    unfold p
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> norm_num
  have hp : p≠0 := by intro h; rw [h,Polynomial.natDegree_zero] at hd; omega
  have hn : 3 < Fintype.card F := by
    have hi : 3^1 < 3^m := Nat.pow_lt_pow_right (by decide) hm
    have eq := GaloisField.card 3 m (by omega)
    rw [Nat.card_eq_fintype_card] at eq
    rw [show Fintype.card F = 3^m from eq]
    simpa using hi
  have hc : (p.natDegree : Cardinal) < Cardinal.mk F := by
    rw [Cardinal.mk_fintype, hd]
    exact_mod_cast hn
  obtain ⟨a,ha⟩ := Polynomial.exists_eval_ne_zero_of_natDegree_lt_card p hp hc
  refine ⟨a,?_⟩
  simpa [p,sub_ne_zero] using ha

theorem ntOneAndMovedIndependent (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (x : F) (hx : x^Fintype.card R≠x) :
    LinearIndependent R ![(1:F),x] := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c h i
  have h0 : (algebraMap R F (c 0)) + (algebraMap R F (c 1))*x = 0 := by
    simpa [Fin.sum_univ_two, Algebra.smul_def] using h
  let φ := FiniteField.frobeniusAlgHom R F
  have hp := congrArg φ h0
  have hmap : (algebraMap R F (c 0)) + (algebraMap R F (c 1))*x^Fintype.card R = 0 := by
    simpa only [map_add,map_mul,map_zero,AlgHom.commutes,φ,FiniteField.coe_frobeniusAlgHom] using hp
  have hz : (algebraMap R F (c 1))*(x^Fintype.card R-x) = 0 := by
    linear_combination hmap-h0
  have hc₁ : c 1 = 0 := (algebraMap R F).injective (by
    simpa only [map_zero] using (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hx))
  have hc₀ : c 0 = 0 := (algebraMap R F).injective (by simpa [hc₁] using h0)
  fin_cases i
  · exact hc₀
  · exact hc₁

noncomputable def ntDecoderDistance (R F : Type) [Field R] [Field F] [Algebra R F]
    {ℓ : ℕ} (A : Fin ℓ → F) (U V : Submodule R (ntAmbient R F A)) : ℕ :=
  Module.finrank R (U ⊔ V : Submodule R (ntAmbient R F A)) -
  Module.finrank R (U ⊓ V : Submodule R (ntAmbient R F A))

def ntPrintedDecoderSuccess : Prop :=
  ∀ (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F] [Algebra R F],
    ∀ (ℓ k r ρ t : ℕ) (A : Fin ℓ → F) (points : Fin r → ntAmbient R F A)
      (f : Fin k → F),
      LinearIndependent R A → 0 < k → k ≤ ℓ → LinearIndependent R points →
      ρ ≤ ℓ → r=ℓ-ρ+t →
      Module.finrank R
        ((Submodule.span R (Set.range points)) ⊓ ntEvalGraph R F A f :
          Submodule R (ntAmbient R F A)) = ℓ-ρ →
      ρ+t < ℓ-k+1 →
      let U := Submodule.span R (Set.range points)
      let data := List.ofFn (fun i => ((points i).1.val,(points i).2))
      ∃ g : Fin k → F,
        ntDecodedLiterally R F k data (ntPolynomial R F g) 0 ∧
        ntDecoderDistance R F A U (ntEvalGraph R F A g) < ℓ-k+1 ∧ g = f

theorem ntWitnessDecoderFailure (m : ℕ) (hm : 1 < m) :
    let R := ZMod 3
    let F := GaloisField 3 m
    ∃ (A : Fin 2 → F) (points : Fin 2 → ntAmbient R F A) (f : Fin 2 → F),
      LinearIndependent R A ∧ LinearIndependent R points ∧
      Module.finrank R ((Submodule.span R (Set.range points)) ⊓ ntEvalGraph R F A f :
        Submodule R (ntAmbient R F A)) = 2 ∧
      let data := List.ofFn (fun i => ((points i).1.val,(points i).2))
      ntDecoderDivisor R F 2 data ≠ 0 ∧
      ∀ g r : Polynomial F, ¬ ntDecodedLiterally R F 2 data g r := by
  let R := ZMod 3
  let F := GaloisField 3 m
  obtain ⟨x,hx⟩ := ntNotFixedExists m hm
  have hq : Fintype.card R = 3 := ZMod.card 3
  let A : Fin 2 → F := ![(1:F),x]
  let f : Fin 2 → F := ![0,1]
  have hf : ntPolynomial R F f = Polynomial.X^3 := by
    simp [ntPolynomial,Fin.sum_univ_two,hq,f,Polynomial.X_pow_eq_monomial 3]
  let points : Fin 2 → ntAmbient R F A := fun i =>
    (ntPoint R F A i, ntEvaluationLinear R F F f (A i))
  have hA := ntOneAndMovedIndependent R F x (by simpa only [hq] using hx)
  have hP : LinearIndependent R points := by
    exact LinearIndependent.of_comp
      ((ntAlphaSpan R F A).subtype.comp (LinearMap.fst R _ _)) hA
  refine ⟨A,points,f,hA,hP,?_ ,?_⟩
  · change Module.finrank R (ntLiftGenerates R F A f ⊓ ntEvalGraph R F A f :
      Submodule R (ntAmbient R F A)) = 2
    rw [← ntLiftGraphSpan R F A hA f, inf_idem]
    exact ntGraphRank R F A hA f
  · have hd : List.ofFn (fun i => ((points i).1.val,(points i).2)) = [(1,1),(x,x^3)] := by
      have hfc (i : Fin 2) : ntEvaluationLinear R F F f (A i) = (A i)^3 := by
        rw [ntEvaluationLinear_apply, hf, Polynomial.eval₂_pow, Polynomial.eval₂_X]
      simp [List.ofFn_succ, A, points, hfc,ntPoint]
    rw [hd]
    exact ntTwoPointDivisionNoRun R F hq x hx

theorem ntRefutePrintedDecoderSuccess : ¬ ntPrintedDecoderSuccess := by
  intro h
  let R := ZMod 3
  let F := GaloisField 3 2
  letI : Fintype F := Fintype.ofFinite F
  obtain ⟨A,P,f,hA,hP,hrank,_,hno⟩ := ntWitnessDecoderFailure 2 (by decide)
  obtain ⟨g,run,_,_⟩ := h R F 2 2 2 0 0 A P f hA (by decide) (by decide) hP (by decide)
    (by decide) hrank (by decide)
  exact hno (ntPolynomial R F g) 0 run



inductive ntRightDivisionSteps {F : Type} [Field F] (q m : ℕ) (b : Polynomial F) :
    Polynomial F → Polynomial F → Polynomial F → ℕ → Prop
  | stop (a : Polynomial F) (small : a.degree < b.degree) : ntRightDivisionSteps q m b a 0 a 0
  | step (a s r : Polynomial F) (j : ℕ) (large : b.degree ≤ a.degree)
      (tail : ntRightDivisionSteps q m b (ncPrintedRemainder true q m a b) s r j) :
      ntRightDivisionSteps q m b a (ncPrintedTrial true q m a b+s) r (j+1)

theorem ntRightDivisionSteps_erases {F : Type} [Field F] {q m : ℕ} {b a s r : Polynomial F}
    {j : ℕ} (h : ntRightDivisionSteps q m b a s r j) :
    ncPrintedDivision true q m b a s r := by
  induction h with
  | stop a hs => exact ncPrintedDivision.stop a hs
  | step a s r j hl _ ih => exact ncPrintedDivision.step a s r hl ih

structure NtDecoderFieldCosts (F : Type) [Field F] where
  interpolationStep : ℕ → NtBivariate F × NtBivariate F → F × F → ℕ
  division : Polynomial F → Polynomial F → ℕ → ℕ
  verification : ℕ → List (F × F) → Polynomial F → ℕ
  division_charges_each_step : ∀ a b j, j ≤ division a b j

noncomputable def ntInterpolationFieldOperations (R F : Type) [Field R] [Fintype R] [Field F]
    (costs : NtDecoderFieldCosts F) (k : ℕ) (points : List (F × F)) : ℕ :=
  (points.foldl (fun acc xy =>
    (ntInterpolationStep R F k acc.1 xy, acc.2 + costs.interpolationStep k acc.1 xy))
    ((ntByVariable F false, ntByVariable F true),0)).2

def ntDecoderFieldOperationTrace (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (costs : NtDecoderFieldCosts F) (k : ℕ) (points : List (F × F))
    (interpolation division verification : ℕ) : Prop :=
  let a := ntDecoderDividend R F k points
  let b := ntDecoderDivisor R F k points
  interpolation = ntInterpolationFieldOperations R F costs k points ∧
    ((b=0 ∧ division=0 ∧ verification=0) ∨
      (b≠0 ∧ ∃ (s r : Polynomial F) (j : ℕ),
        ntRightDivisionSteps (Fintype.card R) (Module.finrank R F) b a s r j ∧
        division = costs.division a b j ∧
        ((r=0 ∧ verification=costs.verification k points s) ∨ (r≠0 ∧ verification=0))))

def ntPrintedDecoderRuntime : Prop :=
  ∀ (R : Type) [Field R] [Fintype R],
    ∃ (costs : ∀ (F : Type) [Field F] [Fintype F] [Algebra R F], NtDecoderFieldCosts F),
    ∃ (C : ℝ), 0 < C ∧ ∃ N₀ : ℕ,
    ∀ (F : Type) [Field F] [Fintype F] [Algebra R F],
    ∀ (ℓ k r ρ t : ℕ) (A : Fin ℓ → F) (points : Fin r → ntAmbient R F A)
      (f : Fin k → F),
      N₀ ≤ ℓ+Module.finrank R F →
      LinearIndependent R A → 0 < k → k ≤ ℓ → LinearIndependent R points →
      ρ ≤ ℓ → r=ℓ-ρ+t →
      Module.finrank R
        ((Submodule.span R (Set.range points)) ⊓ ntEvalGraph R F A f :
          Submodule R (ntAmbient R F A)) = ℓ-ρ →
      ∃ (I D V : ℕ),
        ntDecoderFieldOperationTrace R F (costs F) k
          (List.ofFn (fun i => ((points i).1.val,(points i).2))) I D V ∧
        (I : ℝ) ≤ C*((ℓ : ℝ)+Module.finrank R F)^2 ∧
        (I : ℝ)+(D : ℝ)+(V : ℝ) ≤ C*((I : ℝ)+1)

theorem ntRefutePrintedDecoderRuntime : ¬ ntPrintedDecoderRuntime := by
  intro h
  let R := ZMod 3
  obtain ⟨costs,C,hC,N₀,hN⟩ := h R
  let m := N₀+2
  let F := GaloisField 3 m
  letI : Fintype F := Fintype.ofFinite F
  have hm : 1 < m := by dsimp [m]; omega
  have hD : Module.finrank R F = m := GaloisField.finrank 3 (by omega)
  have hlarge : N₀ ≤ 2+Module.finrank R F := by rw [hD]; dsimp [m]; omega
  obtain ⟨A,P,f,hA,hP,hrank,hb,hno⟩ := ntWitnessDecoderFailure m hm
  obtain ⟨I,D,V,run,_,_⟩ := hN F 2 2 2 0 0 A P f hlarge hA (by decide) (by decide) hP
    (by decide) (by decide) hrank
  obtain ⟨_,hz|⟨_,s,r,j,hj,_,_⟩⟩ := run
  · exact hb hz.1
  · exact hno s r (ntRightDivisionSteps_erases hj)

def ncPrintedExactInterpolationOutput : Prop :=
  ∀ (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F] [Algebra R F],
    ∀ (ℓ k r ρ t : ℕ) (A : Fin ℓ → F) (points : Fin r → ntAmbient R F A),
      LinearIndependent R A → 0 < k → k ≤ ℓ → ρ ≤ ℓ → r = ℓ-ρ+t →
      ρ+t < ℓ-k+1 → LinearIndependent R points →
      let coordinates := List.ofFn (fun i => ((points i).1.val, (points i).2))
      let τ := (r+k+1)/2
      let Q := ntInterpolationOutput R F k coordinates
      Q ≠ 0 ∧ ntVanishesAt R F Q coordinates ∧ ntWeightedDegree F k Q = τ-1 ∧
        ∀ H : NtBivariate F, H ≠ 0 → ntVanishesAt R F H coordinates →
          ntWeightedDegree F k Q ≤ ntWeightedDegree F k H

theorem ncRefutePrintedExactInterpolationOutput : ¬ ncPrintedExactInterpolationOutput := by
  intro h
  apply ntRefutePrintedExactInterpolationDegree
  intro R F _ _ _ _ _ ell k r rho t A points hA hk hkl hrho hr correct hp
  exact ⟨ntInterpolationOutput R F k (List.ofFn (fun i => ((points i).1.val,(points i).2))),
    h R F ell k r rho t A points hA hk hkl hrho hr correct hp⟩


noncomputable def claim_1 : Prop := ncPrintedMetric

theorem prove_claim_1 : claim_1 := ncProvePrintedMetric

noncomputable def claim_2 : Prop := ncPrintedDecoding

theorem prove_claim_2 : claim_2 := ncProvePrintedDecoding

noncomputable def claim_3 : Prop := ncPrintedNoErrorsOrNoErasures

theorem prove_claim_3 : claim_3 := ncProvePrintedNoErrorsOrNoErasures

noncomputable def claim_4 : Prop := nkPrintedGaussian

theorem prove_claim_4 : claim_4 := nkProvePrintedGaussian

noncomputable def claim_5 : Prop := nkPrintedSphereSize




noncomputable def claim_8 : Prop := nkPrintedPuncture

theorem prove_claim_8 : claim_8 := nkProvePrintedPuncture

noncomputable def claim_9 : Prop := nkPrintedSingleton

theorem prove_claim_9 : claim_9 := nkProvePrintedSingleton

noncomputable def claim_10 : Prop := nkPrintedNormalizedSingleton

theorem prove_claim_10 : claim_10 := nkProvePrintedNormalizedSingleton

noncomputable def claim_11 : Prop := ntPrintedCoincidence

theorem prove_claim_11 : claim_11 := ntProveCoincidence

noncomputable def claim_12 : Prop := ntPrintedEvaluationInjective

theorem prove_claim_12 : claim_12 := ntProveEvaluationInjective

noncomputable def claim_13 : Prop := ntPrintedLiftIndependent

theorem prove_claim_13 : claim_13 := ntProveLiftIndependent

noncomputable def claim_14 : Prop := ntPrintedCodeParameters

theorem prove_claim_14 : claim_14 := ntProveCodeParameters



noncomputable def claim_16 : Prop := ntPrintedInterpolate

noncomputable def claim_17 : Prop := nkPrintedHeaderExample

theorem prove_claim_17 : claim_17 := nkProvePrintedHeaderExample

noncomputable def claim_18 : Prop := nkPrintedGrassmannExample

theorem prove_claim_18 : claim_18 := nkProvePrintedGrassmannExample

noncomputable def claim_19 : Prop := ncPrintedHasseDistance

theorem prove_claim_19 : claim_19 := ncProvePrintedHasseDistance

noncomputable def claim_20 : Prop := ncPrintedOrthogonalDistance

theorem prove_claim_20 : claim_20 := ncProvePrintedOrthogonalDistance

noncomputable def claim_21 : Prop := ncPrintedComplementaryCode

theorem prove_claim_21 : claim_21 := ncProvePrintedComplementaryCode

noncomputable def claim_22 : Prop := ncPrintedGrassmannDistance

theorem prove_claim_22 : claim_22 := ncProvePrintedGrassmannDistance



noncomputable def claim_24 : Prop := ntPrintedOrdinaryProductNonclosure

theorem prove_claim_24 : claim_24 := ntProveOrdinaryProductNonclosure

noncomputable def claim_25 : Prop := ncPrintedCompositionRing

theorem prove_claim_25 : claim_25 := ncProvePrintedCompositionRing

noncomputable def claim_26 : Prop := ntPrintedDivisionSides

noncomputable def claim_27 : Prop := ntPrintedEvaluationLinearity

theorem prove_claim_27 : claim_27 := ntProveEvaluationLinearity

noncomputable def claim_28 : Prop := ntPrintedHomogeneousInterpolation

theorem prove_claim_28 : claim_28 := ntProveHomogeneousInterpolation

noncomputable def claim_29 : Prop := ntPrintedDecodableEquivalence

theorem prove_claim_29 : claim_29 := ntProveDecodableEquivalence









noncomputable def claim_34 : Prop := nkPrintedPackCoverSymmetry

theorem prove_claim_34 : claim_34 := nkProvePrintedPackCoverSymmetry

noncomputable def claim_35 : Prop := nkPrintedGaussianCardinality

theorem prove_claim_35 : claim_35 := nkProvePrintedGaussianCardinality

noncomputable def claim_36 : Prop := nkPrintedDistanceCeiling

theorem prove_claim_36 : claim_36 := nkProvePrintedDistanceCeiling

noncomputable def claim_37 : Prop := ncPrintedRootSpace

theorem prove_claim_37 : claim_37 := ncProvePrintedRootSpace

noncomputable def claim_38 : Prop := ncPrintedSubspacePolynomial

noncomputable def claim_39 : Prop := ntPrintedScaleAdd

theorem prove_claim_39 : claim_39 := ntProveScaleAdd

noncomputable def claim_40 : Prop := ntPrintedCompositionFormula

theorem prove_claim_40 : claim_40 := ntProveCompositionFormula

noncomputable def claim_41 : Prop := ntPrintedHeaderSpecialCase

theorem prove_claim_41 : claim_41 := ntProveHeaderSpecialCase

noncomputable def claim_42 : Prop := ntPrintedKeyEquation

theorem prove_claim_42 : claim_42 := ntProveKeyEquation

noncomputable def claim_43 : Prop := ntPrintedCodeSingletonGap

theorem prove_claim_43 : claim_43 := ntProveCodeSingletonGap





noncomputable def claim_46 : Prop := ncPrintedGrassmannScheme


def ntPrintedLeadingCancellation : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k : ℕ), 0 < k →
    ∀ (p q : NtBivariate F), p ≠ 0 → q ≠ 0 →
      ¬ ntPrecedes F k p q → ¬ ntPrecedes F k q p →
      ∃ γ : F, (p + γ • q = 0) ∨
        (p + γ • q ≠ 0 ∧ ntPrecedes F k (p + γ • q) p ∧ ntPrecedes F k (p + γ • q) q)

theorem ntProveLeadingCancellation : ntPrintedLeadingCancellation := by
  intro F _ _ k hk p q hp hq hnp hnq
  obtain ⟨γ,hp',hq'⟩ := ntCancelEqualLeadingNonzero F k p q hp hq hnp hnq
  refine ⟨γ,?_⟩
  by_cases hzero : p + γ • q = 0
  · exact Or.inl hzero
  · exact Or.inr ⟨hzero,hp',hq'⟩

def ncPrintedStoppingWithDisjointErrors : Prop :=
  ∀ (K W : Type) [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Module.Finite K W],
  ∀ (code : Finset (Submodule K W)) (D ℓ t : ℕ) (V V' E : Submodule K W),
    V∈code → 0<D → nkConstantDim code ℓ → nkExactMin code D →
    Module.finrank K E=t → Disjoint V E →
    ((t ≤ ℓ → V'≤V → Module.finrank K V'=ℓ-t →
      Module.finrank K (V'⊔E : Submodule K W)=ℓ ∧
      (∀ decoded, ncMinimumDecoder code (V'⊔E) decoded → t≤(D-1)/4 → decoded=V)) ∧
    (Module.finrank K (V⊔E : Submodule K W)=ℓ+t ∧
      (∀ decoded, ncMinimumDecoder code (V⊔E) decoded → t≤(D-1)/2 → decoded=V)))

theorem ncProveStoppingWithDisjointErrors : ncPrintedStoppingWithDisjointErrors := by
  intro K W _ _ _ _ _ code D ℓ t V V' E hv hD unif hsep hE hdisj
  have sz (S : Submodule K W) (hs : Disjoint S E) :
      Module.finrank K (S⊔E : Submodule K W) = Module.finrank K S + t := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq S E
    rw [hs.eq_bot, finrank_bot, add_zero, hE] at h
    exact h
  constructor
  · intro ht hsub hdim
    have hd' := hdisj.mono_left hsub
    refine ⟨by rw [sz V' hd',hdim]; omega,?_⟩
    intro decoded hdec hrad
    have claim := ncProvePrintedDimensionStopping K W code D ℓ t V V' E decoded hv hD unif hsep.1 hE
    apply claim.1 hsub _ hd' hdec hrad
    rw [hdim,unif V hv,min_eq_left (Nat.sub_le _ _)]
  · refine ⟨by rw [sz V hdisj,unif V hv],?_⟩
    intro decoded hdec hrad
    exact (ncProvePrintedDimensionStopping K W code D ℓ t V V' E decoded hv hD unif hsep.1 hE).2 hdisj hdec hrad


/-- Corollary 7. Each error sequence may depend on the fixed field and both
fixed normalizations. The covering construction guarantees the target
distance from below, while the source's exact wording is retained separately. -/
def nkNormalizedPackingAtFixedParameters (exactLowerDistance : Bool) : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (lam delta : ℝ),
    0 < lam → lam ≤ 1/2 → 0 < delta → delta ≤ 1 →
    ∃ upperError lowerError : ℕ → ℝ, nkVanishes upperError ∧ nkVanishes lowerError ∧
    ∀ (W : Type) [AddCommGroup W] [Module K W] [Module.Finite K W],
      ∀ (C : Finset (Submodule K W)) (N ell D : ℕ),
        0 < N → 0 < ell → Module.finrank K W = N →
        (ell : ℝ)/N = lam → (D : ℝ)/(2*ell) = delta →
        nkConstantDim C ell → nkExactMin C D →
        let q := Fintype.card K
        nkRate q C.card N ell ≤ (1-delta/2)*(1-lam*(1+delta/2)) + upperError N ∧
        ∃ (C' : Finset (Submodule K W)) (D' : ℕ), nkConstantDim C' ell ∧ nkExactMin C' D' ∧
          (if exactLowerDistance then (D' : ℝ)/(2*ell)=delta else delta≤(D' : ℝ)/(2*ell)) ∧
          (1-delta)*(1-lam*(delta+1)) + lowerError N ≤ nkRate q C'.card N ell

def nkSourceNormalizedPacking : Prop := nkNormalizedPackingAtFixedParameters false

def nkLiteralExactNormalizedPacking : Prop := nkNormalizedPackingAtFixedParameters true


/-- Weight monotonicity under the leading-term order including its tie-break. -/
theorem ntDegreeMonoFromLeadKey (F : Type) [Field F] (k : ℕ) (a b : NtBivariate F)
    (h : ntLeadKey F k a ≤ ntLeadKey F k b) : ntWeightedDegree F k a ≤ ntWeightedDegree F k b := by
  unfold ntWeightedDegree
  omega

/-- Theorem 16's two minimality conclusions imply global minimality of the
stated output selection rule. This is separate from proving either invariant. -/
theorem ntOutputMinimalFromBothSides (R F : Type) [Field R] [Fintype R] [Field F]
    (k : ℕ) (points : List (F × F))
    (hx : ntSideMinimal R F k (ntInterpolationState R F k points).1 points false)
    (hy : ntSideMinimal R F k (ntInterpolationState R F k points).2 points true) :
    let Q := ntInterpolationOutput R F k points
    Q ≠ 0 ∧ ntVanishesAt R F Q points ∧
      ∀ H : NtBivariate F, H ≠ 0 → ntVanishesAt R F H points →
        ntWeightedDegree F k Q ≤ ntWeightedDegree F k H := by
  let s := ntInterpolationState R F k points
  let Q := ntInterpolationOutput R F k points
  have hSelect : Q = if ntWeightedDegree F k s.2 < ntWeightedDegree F k s.1 then s.2 else s.1 := rfl
  have hmin : ntWeightedDegree F k Q ≤ ntWeightedDegree F k s.1 ∧
      ntWeightedDegree F k Q ≤ ntWeightedDegree F k s.2 := by
    rw [hSelect]
    split_ifs <;> omega
  have van : Q ≠ 0 ∧ ntVanishesAt R F Q points := by
    rw [hSelect]
    split_ifs
    · exact ⟨hy.1,hy.2.1⟩
    · exact ⟨hx.1,hx.2.1⟩
  refine ⟨van.1,van.2,?_⟩
  intro H hH hV
  obtain ⟨⟨side,j⟩,hj,hkey⟩ := ntLeadKey_attained F k H hH
  cases side
  · have hh := hx.2.2.2 H hH hV ⟨j,Finsupp.mem_support_iff.mp hj,hkey.symm⟩
    exact hmin.1.trans (ntDegreeMonoFromLeadKey F k s.1 H (not_lt.mp hh))
  · have hh := hy.2.2.2 H hH hV ⟨j,Finsupp.mem_support_iff.mp hj,hkey.symm⟩
    exact hmin.2.trans (ntDegreeMonoFromLeadKey F k s.2 H (not_lt.mp hh))

theorem ntWeightedDegreeCapControlsBothParts (F : Type) [Field F] (k τ : ℕ)
    (p : NtBivariate F) (hdeg : ntWeightedDegree F k p ≤ τ-1) :
    (∀ i, p (false,i) ≠ 0 → i ≤ τ-1) ∧ (∀ i, p (true,i) ≠ 0 → i+k-1 ≤ τ-1) := by
  constructor
  · intro i hi
    have h : ntWeightKey k (false,i) ≤ ntLeadKey F k p :=
      Finset.le_sup (f := ntWeightKey k) (Finsupp.mem_support_iff.mpr hi)
    simp only [ntWeightKey, Prod.fst, Prod.snd, Bool.false_eq_true, ite_false, add_zero] at h
    unfold ntWeightedDegree at hdeg
    omega
  · intro i hi
    have h : ntWeightKey k (true,i) ≤ ntLeadKey F k p :=
      Finset.le_sup (f := ntWeightKey k) (Finsupp.mem_support_iff.mpr hi)
    simp only [ntWeightKey, Prod.fst, Prod.snd, ite_true] at h
    unfold ntWeightedDegree at hdeg
    omega

/-- The interpolation output characterized by Equation (defQ) and the selection
rule. The separately printed exact-equality reading remains
`ncPrintedExactInterpolationOutput`. -/
def ncPrintedBoundedInterpolationOutput : Prop :=
  ∀ (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F] [Algebra R F],
    ∀ (ℓ k r ρ t : ℕ) (A : Fin ℓ → F) (points : Fin r → ntAmbient R F A),
      LinearIndependent R A → 0 < k → k ≤ ℓ → ρ ≤ ℓ → r = ℓ-ρ+t →
      ρ+t < ℓ-k+1 → LinearIndependent R points →
      let coordinates := List.ofFn (fun i => ((points i).1.val, (points i).2))
      let τ := (r+k+1)/2
      let Q := ntInterpolationOutput R F k coordinates
      Q ≠ 0 ∧
      (∀ z : ntAmbient R F A, z ∈ Submodule.span R (Set.range points) →
        ntBivEvaluate R F Q z.1.val z.2 = 0) ∧
      ntWeightedDegree F k Q ≤ τ-1 ∧
      ∀ H : NtBivariate F, H ≠ 0 → ntVanishesAt R F H coordinates →
        ntWeightedDegree F k Q ≤ ntWeightedDegree F k H


/-- A total extension of the radius formula to every centre V in W, retaining
the same printed centre on both sides. The sphere definition only calls it a
Grassmannian sphere when the centre has the matching dimension. -/
def nkPrintedSameCentreSphere : Prop :=
  ∀ (K W : Type) [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Module.Finite K W],
    ∀ (N ell t : ℕ) (V : Submodule K W),
      Module.finrank K W = N → Module.finrank K V = ell →
      Nat.card (nkSphere V ell t) = Nat.card (nkSphere V (N-ell) t)

theorem nkSameCentreDefinitionsRequireEqualDimensions {K W : Type} [Field K]
    [AddCommGroup W] [Module K W] (N ell : ℕ) (V : Submodule K W) (hV : Module.finrank K V = ell) :
    (Module.finrank K V = ell ∧ Module.finrank K V = N-ell) ↔ ell = N-ell := by simp [hV]

theorem nkSameCentreZeroSphereOfDifferentDimension {K W : Type} [Field K] [AddCommGroup W]
    [Module K W] [Module.Finite K W] (V : Submodule K W) (k : ℕ) (hV : Module.finrank K V ≠ k) :
    Nat.card (nkSphere V k 0) = 0 := by
  letI : IsEmpty (nkSphere V k 0) := ⟨fun U => by
    have zero : ncDistance U.val V = 0 := by have h := U.property.2; omega
    have eq := (ncDistanceZero U.val V).mp zero
    exact hV (eq ▸ U.property.1)⟩
  exact Nat.card_of_isEmpty

theorem nkRefutePrintedSameCentreSphere : ¬ nkPrintedSameCentreSphere := by
  intro H
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  let K := ZMod 2
  let W := K × (K × K)
  let f : K →ₗ[K] W := LinearMap.inl K K (K × K)
  let V : Submodule K W := LinearMap.range f
  have hW : Module.finrank K W=3 := by simp [W,Module.finrank_prod]
  have hV : Module.finrank K V=1 := by
    rw [← (LinearEquiv.ofInjective f (by intro x y h; exact congrArg Prod.fst h)).finrank_eq]
    exact Module.finrank_self K
  have h := H K W 3 1 0 V hW hV
  rw [nkSphereZero V 1 hV, nkSameCentreZeroSphereOfDifferentDimension V (3-1) (by rw [hV]; decide)] at h
  omega


noncomputable def nkCoverMiddle (q N ell t : ℕ) : Option ℝ := by
  classical
  let divisor := (((t-1 : ℕ) : ℝ)*(q:ℝ)^((t-1)^2)*nkGaussian q ell t*nkGaussian q (N-ell) (t-1))
  exact if divisor = 0 then none else some (nkGaussian q N ell / divisor)

theorem nkCoverMiddleAtOne (q N ell : ℕ) : nkCoverMiddle q N ell 1 = none := by
  simp [nkCoverMiddle]

/-- Theorem 6, retaining the strict packing comparison at every source radius
and treating the middle covering fraction as undefined at a zero denominator. -/
def nkSourcePackingCovering : Prop :=
  ∀ (K W : Type) [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Module.Finite K W],
    ∀ (N ell t D : ℕ) (V : Submodule K W) (C : Finset (Submodule K W)),
      Module.finrank K W = N → Module.finrank K V = ell → 0 < t → t ≤ ell →
      nkConstantDim C ell → nkExactMin C D → 2*t ≤ D →
      let q := Fintype.card K
      let s := (t-1)/2
      let Gc := (Nat.card (nkGrassmann (K := K) (W := W) ell):ℝ)
      let u := (Nat.card (nkSphere V ell s):ℝ)
      let w := (Nat.card (nkSphere V ell (t-1)):ℝ)
      let p := (q:ℝ)^(s^2)*nkGaussian q ell s*nkGaussian q (N-ell) s
      (0 < u → 0 < p →
        (C.card:ℝ) ≤ Gc/u ∧ Gc/u = nkGaussian q N ell/u ∧
        nkGaussian q N ell/u < nkGaussian q N ell/p ∧
        nkGaussian q N ell/p < 4*(q:ℝ)^((ell-s)*(N-s-ell))) ∧
      ∃ C' : Finset (Submodule K W), nkConstantDim C' ell ∧ ncCodeSeparation C' (2*t) ∧
        (0 < w → Gc/w ≤ (C'.card:ℝ) ∧ Gc/w = nkGaussian q N ell/w ∧
          ∀ middle, nkCoverMiddle q N ell t = some middle →
            (1/((16:ℝ)*t))*(q:ℝ)^((ell-t+1)*(N-t-ell+1)) < middle ∧
            middle < nkGaussian q N ell/w)

theorem nkRefuteSourcePackingCovering : ¬ nkSourcePackingCovering := by
  classical
  intro H
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  let K := ZMod 2
  let W := K × K
  let in₁ : K →ₗ[K] W := LinearMap.inl K K K
  let in₂ : K →ₗ[K] W := LinearMap.inr K K K
  let A := LinearMap.range in₁
  let B := LinearMap.range in₂
  have n : Module.finrank K W = 2 := by simp [W,Module.finrank_prod]
  have ra : Module.finrank K A = 1 := by
    rw [← (LinearEquiv.ofInjective in₁ (by intro u v h; exact congrArg Prod.fst h)).finrank_eq]
    exact Module.finrank_self K
  have rb : Module.finrank K B = 1 := by
    rw [← (LinearEquiv.ofInjective in₂ (by intro u v h; exact congrArg Prod.snd h)).finrank_eq]
    exact Module.finrank_self K
  have ne : A ≠ B := by
    intro h
    have m : in₁ 1 ∈ B := h ▸ LinearMap.mem_range_self in₁ 1
    obtain ⟨b,e⟩ := m
    have z := congrArg Prod.fst e
    change (0:K) = 1 at z
    exact zero_ne_one z
  have meet : A ⊓ B = ⊥ := by
    apply le_antisymm _ bot_le
    rintro w ⟨wa,wb⟩
    obtain ⟨a,pa⟩ := wa
    obtain ⟨b,pb⟩ := wb
    have eq : (a,0) = ((0:K),b) := pa.trans pb.symm
    have z : a = 0 := congrArg Prod.fst eq
    change w = 0
    rw [← pa,z,map_zero]
  have d : ncDistance A B = 2 := by
    have e := ncDistanceDim A B
    rw [ra,rb,meet] at e
    simp at e
    omega
  let C : Finset (Submodule K W) := {A,B}
  have dimC : nkConstantDim C 1 := by
    intro U mem
    have hh : U=A ∨ U=B := by simpa [C] using mem
    rcases hh with rfl | rfl <;> assumption
  have distC : nkExactMin C 2 := by
    have ma : A ∈ C := by simp [C]
    have mb : B ∈ C := by simp [C]
    refine ⟨?_,A,ma,B,mb,ne,d⟩
    intro U um V vm uv
    have mU : U=A ∨ U=B := by simpa [C] using um
    have mV : V=A ∨ V=B := by simpa [C] using vm
    rcases mU with rfl | rfl <;> rcases mV with rfl | rfl
    · exact False.elim (uv rfl)
    · exact d.ge
    · rw [ncDistanceSymm B A,d]
    · exact False.elim (uv rfl)
  have result := H K W 2 1 1 2 A C n ra (by decide) (by decide) dimC distC (by decide)
  have upos : 0 < (Nat.card (nkSphere A 1 0) : ℝ) := by rw [nkSphereZero A 1 ra]; norm_num
  have ppos : 0 < (Fintype.card K : ℝ)^(0^2 : ℕ) * nkGaussian (Fintype.card K) 1 0 * nkGaussian (Fintype.card K) (2-1) 0 := by simp
  have strict := (result.1 upos ppos).2.2.1
  exact nkSphereZeroRefutesStrictBound (Fintype.card K) 2 1 A ra strict




theorem ntQIndexExists (R F : Type) [Field R] [Fintype R] [Field F]
    (p : Polynomial F) (hlin : ntLinearized R F p) (hp : p≠0) :
    ∃ i : ℕ, p.natDegree=Fintype.card R^i := by
  classical
  obtain ⟨k,c,rfl⟩ := hlin
  let n := (ntPolynomial R F c).natDegree
  have hn : (ntPolynomial R F c).coeff n ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hp
  by_contra h
  push Not at h
  apply hn
  rw [← Polynomial.lcoeff_apply, ntPolynomial, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  change (Finsupp.single (Fintype.card R ^ i.val) (c i)) n=0
  exact Finsupp.single_eq_of_ne (h i.val)

noncomputable def ntQDivisionTrial (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F]
    [Algebra R F] (right : Bool) (a b : Polynomial F) : Polynomial F :=
  let e := Nat.log (Fintype.card R) b.natDegree
  let j := Nat.log (Fintype.card R) a.natDegree - e
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic R F
  let c := if right then (φ^e).symm (a.leadingCoeff / b.leadingCoeff)
    else a.leadingCoeff / b.leadingCoeff^(Fintype.card R^j)
  Polynomial.monomial (Fintype.card R^j) c

noncomputable def ntQDivisionProduct {F : Type} [Field F] (right : Bool) (b t : Polynomial F) :
    Polynomial F := if right then b.comp t else t.comp b

theorem ntQTrialCancels (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F]
    [Algebra R F] (right : Bool) (a b : Polynomial F)
    (hla : ntLinearized R F a) (hlb : ntLinearized R F b) (hb : b≠0)
    (hle : b.degree ≤ a.degree) :
    let t := ntQDivisionTrial R F right a b
    ntLinearized R F t ∧
    (a - ntQDivisionProduct right b t).degree < a.degree := by
  have ha : a≠0 := by
    intro hz
    rw [hz,Polynomial.degree_zero] at hle
    exact hb (Polynomial.degree_eq_bot.mp (le_bot_iff.mp hle))
  obtain ⟨d,hd⟩ := ntQIndexExists R F a hla ha
  obtain ⟨e,he⟩ := ntQIndexExists R F b hlb hb
  let q := Fintype.card R
  have hq : 1 < q := Fintype.one_lt_card
  change a.natDegree=q^d at hd
  change b.natDegree=q^e at he
  have hde : e≤d := by
    apply (Nat.pow_le_pow_iff_right hq).mp
    rw [← he, ← hd]
    exact Polynomial.natDegree_le_natDegree hle
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic R F
  let c := if right then (φ^e).symm (a.leadingCoeff/b.leadingCoeff)
    else a.leadingCoeff/b.leadingCoeff^(q^(d-e))
  have ht : ntQDivisionTrial R F right a b = Polynomial.monomial (q^(d-e)) c := by
    unfold ntQDivisionTrial
    change Polynomial.monomial (q^(Nat.log q a.natDegree-Nat.log q b.natDegree)) _ = _
    rw [he,hd,Nat.log_pow hq,Nat.log_pow hq]
  let t := ntQDivisionTrial R F right a b
  have hc : c≠0 := by
    have hA := Polynomial.leadingCoeff_ne_zero.mpr ha
    have hB := Polynomial.leadingCoeff_ne_zero.mpr hb
    cases right <;> simp only [c,Bool.false_eq_true, ↓reduceIte]
    · exact div_ne_zero hA (pow_ne_zero _ hB)
    · intro hz
      have h := (φ^e).symm.injective (by simpa using hz : (φ^e).symm (a.leadingCoeff / b.leadingCoeff) = (φ^e).symm 0)
      exact div_ne_zero hA hB h
  change ntLinearized R F t ∧ (a-ntQDivisionProduct right b t).degree<a.degree
  have ht' : t=Polynomial.monomial (q^(d-e)) c := ht
  have htd : t.natDegree=q^(d-e) := by rw [ht', Polynomial.natDegree_monomial_eq _ hc]
  have htLC : t.leadingCoeff=c := by rw [ht',Polynomial.leadingCoeff_monomial]
  have hbpos : b.natDegree≠0 := by rw [he]; exact pow_ne_zero _ Fintype.card_pos.ne'
  have htpos : t.natDegree≠0 := by rw [htd]; exact pow_ne_zero _ Fintype.card_pos.ne'
  have hpd : (ntQDivisionProduct right b t).natDegree=a.natDegree := by
    cases right <;> simp only [ntQDivisionProduct, ↓reduceIte, Bool.false_eq_true,Polynomial.natDegree_comp,
      hd,he,htd, ← pow_add] <;> congr 1 <;> omega
  have hB := Polynomial.leadingCoeff_ne_zero.mpr hb
  have hpl : (ntQDivisionProduct right b t).leadingCoeff=a.leadingCoeff := by
    cases right <;> simp only [ntQDivisionProduct, ↓reduceIte, Bool.false_eq_true] at c htLC ⊢
    · rw [Polynomial.leadingCoeff_comp hbpos, htLC, htd]
      change (a.leadingCoeff/b.leadingCoeff^(q^(d-e)))*b.leadingCoeff^(q^(d-e))=a.leadingCoeff
      exact div_mul_cancel₀ _ (pow_ne_zero _ hB)
    · rw [Polynomial.leadingCoeff_comp htpos, htLC, he]
      change b.leadingCoeff*((φ^e).symm (a.leadingCoeff/b.leadingCoeff))^(q^e)=a.leadingCoeff
      have hpw (x : F) : (φ^e) x = x^(q^e) := by
        rw [show φ=FiniteField.frobeniusAlgEquivOfAlgebraic R F from rfl,AlgEquiv.coe_pow,
          FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
      rw [← hpw, AlgEquiv.apply_symm_apply,mul_comm,div_mul_cancel₀ _ hB]
  have hprodNZ : ntQDivisionProduct right b t ≠ 0 := by
    intro hh
    exact (Polynomial.leadingCoeff_ne_zero.mpr ha) (by rw [← hpl,hh,Polynomial.leadingCoeff_zero])
  refine ⟨?_,Polynomial.degree_sub_lt_left ?_ ha hpl.symm⟩
  · rw [ht',← ntSparsePoly_single R F (d-e) c]
    exact ntSparsePoly_linearized R F _
  · rw [Polynomial.degree_eq_natDegree ha,Polynomial.degree_eq_natDegree hprodNZ,hpd]



theorem ntQDivisionTrialFormula (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F]
    [Algebra R F] [FiniteDimensional R F] (x : F) (e : ℕ) :
    let φ := FiniteField.frobeniusAlgEquivOfAlgebraic R F
    let m := Module.finrank R F
    (φ^e).symm x = x^(Fintype.card R^(m-e%m)) := by
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic R F
  let m := Module.finrank R F
  have hm : 0<m := Module.finrank_pos
  have horder : orderOf φ=m := FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic R F
  have hp : φ^(m-e%m) * φ^e=1 := by
    conv_lhs => enter [2]; rw [← pow_mod_orderOf, horder]
    rw [← pow_add,show m-e%m+e%m=m by have := Nat.mod_lt e hm; omega,
      ← horder,pow_orderOf_eq_one]
  have hi : φ^(m-e%m) = (φ^e)⁻¹ := eq_inv_of_mul_eq_one_left hp
  change (φ^e).symm x = x^(Fintype.card R^(m-e%m))
  rw [← show (φ^e)⁻¹ = (φ^e).symm from rfl, ← hi,
    show φ = FiniteField.frobeniusAlgEquivOfAlgebraic R F from rfl,
    AlgEquiv.coe_pow,FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]

theorem ntQDivisionProductAdd (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (right : Bool) (b s t : Polynomial F) (hb : ntLinearized R F b) :
    ntQDivisionProduct right b (t+s)=ntQDivisionProduct right b t+ntQDivisionProduct right b s := by
  cases right
  · exact Polynomial.add_comp
  · obtain ⟨k,c,rfl⟩ := hb
    change (ntPolynomial R F c).eval₂ (algebraMap F (Polynomial F)) (t+s)=
      (ntPolynomial R F c).eval₂ (algebraMap F (Polynomial F)) t+
      (ntPolynomial R F c).eval₂ (algebraMap F (Polynomial F)) s
    simp only [← ntEvaluationLinear_apply R F (Polynomial F), map_add]

theorem ntQDivisionProductZero (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (right : Bool) (b : Polynomial F) (hb : ntLinearized R F b) :
    ntQDivisionProduct right b 0=0 := by
  cases right
  · exact Polynomial.zero_comp (p:=b)
  · obtain ⟨k,c,rfl⟩ := hb
    change (ntPolynomial R F c).comp 0=0
    rw [Polynomial.comp_zero,ntPolynomial_zero_eval,Polynomial.C_0]

inductive NtQDivision (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F] [Algebra R F]
    (right : Bool) (b : Polynomial F) : Polynomial F → Polynomial F → Polynomial F → ℕ → Prop
  | stop (a : Polynomial F) (small : a.degree < b.degree) : NtQDivision R F right b a 0 a 0
  | step (a s r : Polynomial F) (j : ℕ) (large : b.degree ≤ a.degree)
      (tail : NtQDivision R F right b (a-ntQDivisionProduct right b (ntQDivisionTrial R F right a b)) s r j) :
      NtQDivision R F right b a (ntQDivisionTrial R F right a b+s) r (j+1)

theorem ntQDivisionComplete (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F] [Algebra R F]
    (right : Bool) (a b : Polynomial F) (hla : ntLinearized R F a) (hlb : ntLinearized R F b)
    (hb : b≠0) :
    ∃ (s r : Polynomial F) (j : ℕ), NtQDivision R F right b a s r j ∧
      ntLinearized R F s ∧ ntLinearized R F r ∧
      a = ntQDivisionProduct right b s+r ∧ r.degree<b.degree ∧
      (a=0 → j=0) ∧ j ≤ Nat.log (Fintype.card R) a.natDegree + 1 := by
  classical
  let q := Fintype.card R
  have hq : 1<q := Fintype.one_lt_card
  obtain ⟨e,he⟩ := ntQIndexExists R F b hlb hb
  have hbp : 0<b.natDegree := by rw [he]; exact pow_pos Fintype.card_pos _
  induction hA : a.natDegree using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases hstop : a.degree<b.degree
    · refine ⟨0,a,0,NtQDivision.stop a hstop,⟨0,Fin.elim0,by simp [ntPolynomial]⟩,hla,?_,hstop,fun _ => rfl,by omega⟩
      rw [ntQDivisionProductZero R F right b hlb,zero_add]
    · have hlarge : b.degree≤a.degree := le_of_not_gt hstop
      have ha : a≠0 := by
        intro hz
        rw [hz, Polynomial.degree_zero] at hlarge
        exact hb (Polynomial.degree_eq_bot.mp (le_bot_iff.mp hlarge))
      obtain ⟨d,hd⟩ := ntQIndexExists R F a hla ha
      let t := ntQDivisionTrial R F right a b
      let ar := a-ntQDivisionProduct right b t
      have htrial := ntQTrialCancels R F right a b hla hlb hb hlarge
      have ht : ntLinearized R F t := htrial.1
      have hdec : ar.degree<a.degree := htrial.2
      have hlp : ntLinearized R F (ntQDivisionProduct right b t) := by
        cases right
        · exact ntLinearizedCompClosed R F t b ht hlb
        · exact ntLinearizedCompClosed R F b t hlb ht
      have hlar : ntLinearized R F ar := by
        simpa [ar,sub_eq_add_neg] using ntProveScaleAdd R F a (ntQDivisionProduct right b t) 1 (-1) hla hlp
      have hlt : ar.natDegree<a.natDegree := by
        by_cases hrz : ar=0
        · rw [hrz, Polynomial.natDegree_zero,hd]; exact pow_pos Fintype.card_pos _
        · exact (Polynomial.natDegree_lt_iff_degree_lt hrz).mpr ((Polynomial.degree_eq_natDegree ha) ▸ hdec)
      obtain ⟨s,r,j,hJ,hs,hr,heq,hrs,hjzero,hj⟩ := ih ar.natDegree (hA ▸ hlt) ar hlar rfl
      refine ⟨t+s,r,j+1,NtQDivision.step a s r j hlarge hJ,?_,hr,?_,hrs,fun h => (ha h).elim,?_⟩
      · simpa using ntProveScaleAdd R F t s 1 1 ht hs
      · rw [ntQDivisionProductAdd R F right b s t hlb,add_assoc,← heq]
        simp [ar]
      · rw [← hA,hd,Nat.log_pow hq]
        by_cases har : ar=0
        · have hj' : j=0 := hjzero har
          omega
        · obtain ⟨d',hd'⟩ := ntQIndexExists R F ar hlar har
          have hlt' : d'<d := (Nat.pow_lt_pow_iff_right hq).mp (by simpa only [hd,hd'] using hlt)
          rw [hd',Nat.log_pow hq] at hj
          omega



theorem ntQDivisionProductSub (R F : Type) [Field R] [Fintype R] [Field F] [Algebra R F]
    (right : Bool) (b s t : Polynomial F) (hb : ntLinearized R F b) :
    ntQDivisionProduct right b (s-t)=ntQDivisionProduct right b s-ntQDivisionProduct right b t := by
  cases right
  · exact Polynomial.sub_comp
  · exact ntCompSubOfLinearized R F b s t hb

theorem ntQDivisionUniqueness (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F] [Algebra R F]
    (right : Bool) (a b s r t u : Polynomial F)
    (hlb : ntLinearized R F b) (hb : b≠0)
    (hls : ntLinearized R F s) (hlt : ntLinearized R F t)
    (hrs : r.degree<b.degree) (hru : u.degree<b.degree)
    (ha1 : a=ntQDivisionProduct right b s+r) (ha2 : a=ntQDivisionProduct right b t+u) :
    s=t ∧ r=u := by
  have hs : s=t := by
    by_contra hne
    have hδ := sub_ne_zero.mpr hne
    let δ := s-t
    have hlδ : ntLinearized R F δ := by
      simpa [δ,sub_eq_add_neg] using ntProveScaleAdd R F s t 1 (-1) hls hlt
    have hPne : ntQDivisionProduct right b δ ≠ 0 := by
      cases right
      · exact ntProveCompositionNoZeroDivisors R F δ b hlδ hlb hδ hb
      · exact ntProveCompositionNoZeroDivisors R F b δ hlb hlδ hb hδ
    obtain ⟨d,hd⟩ := ntQIndexExists R F δ hlδ hδ
    have hdp : b.natDegree ≤ (ntQDivisionProduct right b δ).natDegree := by
      have hpos : 1 ≤ δ.natDegree := by rw [hd]; exact pow_pos Fintype.card_pos _
      have hm := Nat.mul_le_mul_right b.natDegree hpos
      cases right <;> simp only [ntQDivisionProduct, Bool.false_eq_true, ↓reduceIte,
        Polynomial.natDegree_comp] <;> simpa [mul_comm] using hm
    have hpd : b.degree ≤ (ntQDivisionProduct right b δ).degree := by
      rw [Polynomial.degree_eq_natDegree hb,Polynomial.degree_eq_natDegree hPne]
      exact WithBot.coe_le_coe.mpr hdp
    have he : ntQDivisionProduct right b δ=u-r := by
      rw [show δ=s-t from rfl, ntQDivisionProductSub R F right b s t hlb]
      linear_combination ha2-ha1
    rw [he] at hpd
    exact (not_lt_of_ge hpd) ((Polynomial.degree_sub_le u r).trans_lt (max_lt hru hrs))
  subst t
  exact ⟨rfl, add_left_cancel (ha1.symm.trans ha2)⟩

theorem ntQCorrectedDecodingOfInterpolation (R F : Type) [Field R] [Fintype R]
    [Field F] [Fintype F] [Algebra R F] (ℓ k τ : ℕ) (A : Fin ℓ → F)
    (U : Submodule R (ntAmbient R F A)) (f : Fin k → F) (a : Fin τ → F)
    (b : Fin (τ-k+1) → F)
    (hk : 0<k) (hτ : k≤τ) (hkl : k≤ℓ) (hA : LinearIndependent R A)
    (hrank : τ≤Module.finrank R (U ⊓ ntEvalGraph R F A f : Submodule R (ntAmbient R F A)))
    (hn : ntPolynomial R F a≠0 ∨ ntPolynomial R F b≠0)
    (hv : ∀ v ∈ U, (ntPolynomial R F a).eval v.1.val+(ntPolynomial R F b).eval v.2=0)
    (hd : ntDecoderDistance R F A U (ntEvalGraph R F A f)<ℓ-k+1) :
    ∃ j, NtQDivision R F true (ntPolynomial R F b) (-ntPolynomial R F a) (ntPolynomial R F f) 0 j ∧
      ntDecoderDistance R F A U (ntEvalGraph R F A f)<ℓ-k+1 := by
  obtain ⟨hb,hkey,_⟩ := ntProveKeyEquation R F ℓ k τ A U f a b hk hτ hkl hA hrank hn hv
  have ha : ntLinearized R F (ntPolynomial R F a) := ⟨τ,a,rfl⟩
  have hb' : ntLinearized R F (ntPolynomial R F b) := ⟨τ-k+1,b,rfl⟩
  have hf : ntLinearized R F (ntPolynomial R F f) := ⟨k,f,rfl⟩
  have hna : ntLinearized R F (-ntPolynomial R F a) := by
    simpa using ntProveScaleAdd R F _ _ (-1) 0 ha ha
  obtain ⟨s,r,j,run,hs,hr,hcorrect,hsmall,_,_⟩ :=
    ntQDivisionComplete R F true (-ntPolynomial R F a) (ntPolynomial R F b) hna hb' hb
  have hzero : (0:Polynomial F).degree < (ntPolynomial R F b).degree := by
    rw [Polynomial.degree_zero]
    exact bot_lt_iff_ne_bot.mpr (fun h => hb (Polynomial.degree_eq_bot.mp h))
  have h : -ntPolynomial R F a =
      ntQDivisionProduct true (ntPolynomial R F b) (ntPolynomial R F f) + 0 := by
    change -ntPolynomial R F a = (ntPolynomial R F b).comp (ntPolynomial R F f) + 0
    linear_combination -hkey
  obtain ⟨rfl,rfl⟩ := ntQDivisionUniqueness R F true _ _ _ _ _ _ hb' hb hs hf hsmall hzero hcorrect h
  exact ⟨j,run,hd⟩



def ntRepeatedPowerMultiplications (exponent : ℕ) : ℕ := exponent-1

def ntFrobeniusMultiplications (q iteration : ℕ) : ℕ :=
  iteration*ntRepeatedPowerMultiplications q

def ntBivariateEvaluationOperations {F : Type} [Field F] (q : ℕ) (p : NtBivariate F) : ℕ :=
  ∑ m ∈ p.support, ntFrobeniusMultiplications q m.2 + 2

noncomputable def ntBivariateBumpOperations (R F : Type) [Field R] [Fintype R] [Field F]
    (p : NtBivariate F) : ℕ := by
  classical
  let q := Fintype.card R
  exact ntRepeatedPowerMultiplications (q-1) +
    p.support.card*(ntRepeatedPowerMultiplications q+1) +
    (p.support ∪ (ntBivQPower R F p).support).card

noncomputable def ntBivariateCombinationOperations (F : Type) [Field F]
    (p q : NtBivariate F) : ℕ := by
  classical
  exact p.support.card+q.support.card+(p.support∪q.support).card

noncomputable def ntInterpolationStepOperations (R F : Type) [Field R] [Fintype R] [Field F]
    (k : ℕ) (state : NtBivariate F × NtBivariate F) (point : F × F) : ℕ := by
  classical
  let d0 := ntBivEvaluate R F state.1 point.1 point.2
  let d1 := ntBivEvaluate R F state.2 point.1 point.2
  let I := ntBivariateEvaluationOperations (Fintype.card R) state.1 +
    ntBivariateEvaluationOperations (Fintype.card R) state.2
  let bump := ntBivariateBumpOperations R F
  let mixed := ntBivariateCombinationOperations F state.1 state.2
  exact I + if d0=0 then bump state.2 else if d1=0 then bump state.1
    else if ntWeightedDegree F k state.1 ≤ ntWeightedDegree F k state.2
      then mixed+bump state.1 else mixed+bump state.2

noncomputable def ntInterpolationOperationCount (R F : Type) [Field R] [Fintype R] [Field F]
    (k : ℕ) (points : List (F × F)) : ℕ :=
  (points.foldl (fun (z : (NtBivariate F × NtBivariate F) × ℕ) p =>
    (ntInterpolationStep R F k z.1 p, z.2+ntInterpolationStepOperations R F k z.1 p))
    ((ntByVariable F false,ntByVariable F true),0)).2

noncomputable def ntLiteralDivisionStepOperations {F : Type} [Field F] (q m : ℕ)
    (a b s : Polynomial F) : ℕ := by
  classical
  let e := ((m : ℤ)-(b.natDegree : ℤ)) % (m : ℤ)
  let t := ncPrintedTrial true q m a b
  let bt := b.comp t
  exact 1+ntFrobeniusMultiplications q e.toNat +
    (∑ i ∈ b.support, ntFrobeniusMultiplications q (Nat.log q i) + 1) +
    (a.support∪bt.support).card + (t.support∪s.support).card

inductive NtMeasuredLiteralRDiv {F : Type} [Field F] (q m : ℕ) (b : Polynomial F) :
    Polynomial F → Polynomial F → Polynomial F → ℕ → Prop
  | stop (a : Polynomial F) (small : a.degree<b.degree) : NtMeasuredLiteralRDiv q m b a 0 a 0
  | step (a s r : Polynomial F) (j : ℕ) (large : b.degree≤a.degree)
      (tail : NtMeasuredLiteralRDiv q m b (ncPrintedRemainder true q m a b) s r j) :
      NtMeasuredLiteralRDiv q m b a (ncPrintedTrial true q m a b+s) r
        (ntLiteralDivisionStepOperations q m a b s+j)

theorem ntMeasuredLiteralRDivErases {F : Type} [Field F] {q m : ℕ} {b a s r : Polynomial F}
    {I : ℕ} (h : NtMeasuredLiteralRDiv q m b a s r I) :
    ncPrintedDivision true q m b a s r := by
  induction h with
  | stop a hs => exact ncPrintedDivision.stop a hs
  | step a s r j hl ht ih => exact ncPrintedDivision.step a s r hl ih

noncomputable def ntCountEliminateRow (R : Type) [Field R] (pivot row : List R) : List R × ℕ := by
  classical
  let lead := row.headD 0
  exact if lead=0 then (row.tail,0) else
    let c := lead/pivot.headD 0
    let result := row.tail.zipWith (fun x y => x-c*y) pivot.tail
    (result, 1 + 2*result.length)

noncomputable def ntCountRowEchelon (R : Type) [Field R] : ℕ → List (List R) → ℕ × ℕ
  | 0, _ => (0,0)
  | columns+1, rows => by
    classical
    let isZero (r : List R) := decide (r.headD 0=0)
    exact match rows.dropWhile isZero with
      | [] => ntCountRowEchelon R columns (rows.map List.tail)
      | p::after =>
        let updates := (rows.takeWhile isZero ++ after).map (ntCountEliminateRow R p)
        let tailCount := ntCountRowEchelon R columns (updates.map Prod.fst)
        (tailCount.1+1, tailCount.2+(updates.map Prod.snd).sum)

noncomputable def ntRawPolynomialEvaluationOperations {F : Type} [Field F]
    (q : ℕ) (p : Polynomial F) : ℕ :=
  ∑ i ∈ p.support, ntFrobeniusMultiplications q (Nat.log q i)+2

noncomputable def ntOutputVerificationOperationCount (R F : Type) [Field R] [Fintype R] [Field F]
    [Fintype F] [Algebra R F] [FiniteDimensional R F] {ℓ r : ℕ}
    (A : Fin ℓ → F) (hA : LinearIndependent R A) (points : Fin r → ntAmbient R F A)
    (k : ℕ) (s : Polynomial F) : ℕ := by
  classical
  let q := Fintype.card R
  let m := Module.finrank R F
  let toRow (p : ntAmbient R F A) : List R :=
    List.ofFn ((Module.Basis.span hA).equivFun p.1) ++ List.ofFn ((Module.finBasis R F).equivFun p.2)
  let graphs := List.ofFn (fun i : Fin ℓ => toRow (ntPoint R F A i,s.eval (A i)))
  let received := List.ofFn (fun j : Fin r => toRow (points j))
  exact if s.degree < (q^k : ℕ) then
    ℓ*ntRawPolynomialEvaluationOperations q s+(ntCountRowEchelon R (ℓ+m) (received++graphs)).2
  else 0

def ntLiteralDecoderMeasuredRun (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F]
    [Algebra R F] [FiniteDimensional R F] {ℓ r : ℕ} (A : Fin ℓ → F) (hA : LinearIndependent R A)
    (points : Fin r → ntAmbient R F A) (k I D V : ℕ) : Prop :=
  let coords := List.ofFn (fun i => ((points i).1.val,(points i).2))
  let a := ntDecoderDividend R F k coords
  let b := ntDecoderDivisor R F k coords
  I=ntInterpolationOperationCount R F k coords ∧
    ((b=0 ∧ a≠0 ∧ D=0 ∧ V=0) ∨
      (b≠0 ∧ ∃ (s remainder : Polynomial F),
        NtMeasuredLiteralRDiv (Fintype.card R) (Module.finrank R F) b a s remainder D ∧
        ((remainder=0 ∧ V=ntOutputVerificationOperationCount R F A hA points k s) ∨
          (remainder≠0 ∧ V=0))))

def ntPrintedMeasuredDecoderRuntime : Prop :=
  ∀ (R : Type) [Field R] [Fintype R], ∃ (C : ℝ), 0<C ∧ ∃ N₀ : ℕ,
  ∀ (F : Type) [Field F] [Fintype F] [Algebra R F] [FiniteDimensional R F],
  ∀ (ℓ k r ρ t : ℕ) (A : Fin ℓ → F) (points : Fin r → ntAmbient R F A) (f : Fin k → F),
    N₀≤ℓ+Module.finrank R F →
    ∀ hA : LinearIndependent R A, 0<k → k≤ℓ → LinearIndependent R points →
    ρ≤ℓ → r=ℓ-ρ+t →
    Module.finrank R ((Submodule.span R (Set.range points)) ⊓ ntEvalGraph R F A f :
      Submodule R (ntAmbient R F A))=ℓ-ρ →
    ∃ (I D V : ℕ), ntLiteralDecoderMeasuredRun R F A hA points k I D V ∧
      (I : ℝ)≤C*((ℓ : ℝ)+Module.finrank R F)^2 ∧
      (I : ℝ)+(D : ℝ)+(V : ℝ)≤C*((I : ℝ)+1)

theorem ntRefutePrintedMeasuredDecoderRuntime : ¬ ntPrintedMeasuredDecoderRuntime := by
  intro h
  let R := ZMod 3
  obtain ⟨C,hC,N₀,hN⟩ := h R
  let m := N₀+2
  let F := GaloisField 3 m
  letI : Fintype F := Fintype.ofFinite F
  have hm : 1<m := by dsimp [m]; omega
  have hD : Module.finrank R F=m := GaloisField.finrank 3 (by omega)
  have hlarge : N₀≤2+Module.finrank R F := by rw [hD]; dsimp [m]; omega
  obtain ⟨A,P,f,hA,hP,hrank,hb,hno⟩ := ntWitnessDecoderFailure m hm
  obtain ⟨I,D,V,run,_,_⟩ := hN F 2 2 2 0 0 A P f hlarge hA (by decide) (by decide) hP
    (by decide) (by decide) hrank
  obtain ⟨_,hz|⟨_,s,r,hj,_⟩⟩ := run
  · exact hb hz.1
  · exact hno s r (ntMeasuredLiteralRDivErases hj)



theorem ntQDecoderReturnsOnLiteralObstruction (R F : Type) [Field R] [Fintype R]
    [Field F] [Fintype F] [Algebra R F] (hq : Fintype.card R=3)
    (x : F) (hx : x^3≠x) :
    let points : List (F × F) := [(1,1),(x,x^3)]
    ∃ j, NtQDivision R F true (ntDecoderDivisor R F 2 points)
      (ntDecoderDividend R F 2 points) (Polynomial.X^3) 0 j := by
  obtain ⟨hb,ha⟩ := ntTwoPointDivisionPolynomials R F hq x hx
  dsimp only
  rw [hb,ha]
  let δ := x^3-x
  let a := Polynomial.monomial 3 δ
  let b := Polynomial.monomial 1 δ
  have hmon (i : ℕ) (c : F) : ntLinearized R F (Polynomial.monomial (Fintype.card R^i) c) :=
    (ntSparsePoly_single R F i c) ▸ ntSparsePoly_linearized R F (Finsupp.single i c)
  have hla : ntLinearized R F a := by simpa [a,hq] using hmon 1 δ
  have hlb : ntLinearized R F b := by simpa [b] using hmon 0 δ
  have hlf : ntLinearized R F (Polynomial.X^3) := by
    simpa [hq,← Polynomial.X_pow_eq_monomial] using hmon 1 (1:F)
  have hbne : b≠0 := by
    intro hz
    have hm := congrArg (fun p : Polynomial F => p.coeff 1) hz
    exact sub_ne_zero.mpr hx (by simpa [b] using hm)
  have hzero : (0:Polynomial F).degree<b.degree := by
    rw [Polynomial.degree_zero]
    exact bot_lt_iff_ne_bot.mpr (fun h => hbne (Polynomial.degree_eq_bot.mp h))
  have heq : a=ntQDivisionProduct true b (Polynomial.X^3)+0 := by
    change Polynomial.monomial 3 δ = (Polynomial.monomial 1 δ).comp (Polynomial.X^3)+0
    simp [Polynomial.monomial_comp,Polynomial.C_mul_X_pow_eq_monomial]
  obtain ⟨s,r,j,run,hs,hr,he,hsmall,_,_⟩ := ntQDivisionComplete R F true a b hla hlb hbne
  obtain ⟨rfl,rfl⟩ :=
    ntQDivisionUniqueness R F true a b s r (Polynomial.X^3) 0 hlb hbne hs hlf hsmall hzero he heq
  exact ⟨j, run⟩



def ntPrintedQIndexedDivision (side : Bool) : Prop :=
  ∀ (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F] [Algebra R F] [FiniteDimensional R F],
    ∀ a b : Polynomial F, ntLinearized R F a → ntLinearized R F b → b≠0 →
      ∃ (s r : Polynomial F) (j : ℕ), NtQDivision R F side b a s r j ∧
        ntLinearized R F s ∧ ntLinearized R F r ∧
        a=ntQDivisionProduct side b s+r ∧ r.degree<b.degree

theorem ntProvePrintedQIndexedDivision (side : Bool) : ntPrintedQIndexedDivision side := by
  intro R F _ _ _ _ _ _ a b ha hb hn
  obtain ⟨s,r,j,run,hs,hr,hvalue,hsmall,_,_⟩ := ntQDivisionComplete R F side a b ha hb hn
  exact ⟨s,r,j,run,hs,hr,hvalue,hsmall⟩

def ntPrintedQIndexedDecoderSuccess : Prop :=
  ∀ (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F] [Algebra R F] [FiniteDimensional R F],
    ∀ (ℓ k r ρ t : ℕ) (A : Fin ℓ → F) (points : Fin r → ntAmbient R F A)
      (f : Fin k → F),
      LinearIndependent R A → 0<k → k≤ℓ → LinearIndependent R points →
      ρ≤ℓ → r=ℓ-ρ+t →
      Module.finrank R ((Submodule.span R (Set.range points)) ⊓ ntEvalGraph R F A f :
        Submodule R (ntAmbient R F A))=ℓ-ρ →
      ρ+t<ℓ-k+1 →
      let U := Submodule.span R (Set.range points)
      let data := List.ofFn (fun i => ((points i).1.val,(points i).2))
      let a := ntDecoderDividend R F k data
      let b := ntDecoderDivisor R F k data
      ∃ (g : Fin k → F) (j : ℕ),
        b≠0 ∧ NtQDivision R F true b a (ntPolynomial R F g) 0 j ∧
        a=b.comp (ntPolynomial R F g) ∧
        ntDecoderDistance R F A U (ntEvalGraph R F A g)<ℓ-k+1 ∧ g=f

noncomputable def ntQIndexedRightDivisionStepOperations (R F : Type) [Field R] [Fintype R] [Field F]
    [Fintype F] [Algebra R F] [FiniteDimensional R F] (a b s : Polynomial F) : ℕ := by
  classical
  let q := Fintype.card R
  let m := Module.finrank R F
  let e := Nat.log q b.natDegree
  let trial := ntQDivisionTrial R F true a b
  let product := b.comp trial
  exact 1+ntFrobeniusMultiplications q (m-e%m) +
    (∑ i ∈ b.support, ntFrobeniusMultiplications q (Nat.log q i)+1) +
    (a.support∪product.support).card+(trial.support∪s.support).card

inductive NtMeasuredQIndexedRDiv (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F]
    [Algebra R F] [FiniteDimensional R F] (b : Polynomial F) : Polynomial F → Polynomial F → Polynomial F → ℕ → Prop
  | stop (a : Polynomial F) (small : a.degree<b.degree) : NtMeasuredQIndexedRDiv R F b a 0 a 0
  | step (a s r : Polynomial F) (j : ℕ) (large : b.degree≤a.degree)
      (tail : NtMeasuredQIndexedRDiv R F b (a-b.comp (ntQDivisionTrial R F true a b)) s r j) :
      NtMeasuredQIndexedRDiv R F b a (ntQDivisionTrial R F true a b+s) r
        (ntQIndexedRightDivisionStepOperations R F a b s+j)

theorem ntMeasuredQIndexedRDivErases (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F]
    [Algebra R F] [FiniteDimensional R F] {b a s r : Polynomial F} {op : ℕ}
    (h : NtMeasuredQIndexedRDiv R F b a s r op) : ∃ j, NtQDivision R F true b a s r j := by
  induction h with
  | stop a hs => exact ⟨0,NtQDivision.stop a hs⟩
  | step a s r op hl tail ih =>
    obtain ⟨j,hJ⟩ := ih
    exact ⟨j+1,NtQDivision.step a s r j hl hJ⟩

def ntQIndexedDecoderMeasuredRun (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F]
    [Algebra R F] [FiniteDimensional R F] {ℓ r : ℕ} (A : Fin ℓ → F) (hA : LinearIndependent R A)
    (points : Fin r → ntAmbient R F A) (k I D V : ℕ) : Prop :=
  let coords := List.ofFn (fun i => ((points i).1.val,(points i).2))
  let a := ntDecoderDividend R F k coords
  let b := ntDecoderDivisor R F k coords
  I=ntInterpolationOperationCount R F k coords ∧
    ((b=0 ∧ a≠0 ∧ D=0 ∧ V=0) ∨
      (b≠0 ∧ ∃ (s remainder : Polynomial F), NtMeasuredQIndexedRDiv R F b a s remainder D ∧
        ((remainder=0 ∧ V=ntOutputVerificationOperationCount R F A hA points k s) ∨
          (remainder≠0 ∧ V=0))))

def ntPrintedQIndexedMeasuredDecoderRuntime : Prop :=
  ∀ (R : Type) [Field R] [Fintype R], ∃ (C : ℝ), 0<C ∧ ∃ N₀ : ℕ,
  ∀ (F : Type) [Field F] [Fintype F] [Algebra R F] [FiniteDimensional R F],
  ∀ (ℓ k r ρ t : ℕ) (A : Fin ℓ → F) (points : Fin r → ntAmbient R F A) (f : Fin k → F),
    N₀≤ℓ+Module.finrank R F →
    ∀ hA : LinearIndependent R A, 0<k → k≤ℓ → LinearIndependent R points →
    ρ≤ℓ → r=ℓ-ρ+t →
    Module.finrank R ((Submodule.span R (Set.range points)) ⊓ ntEvalGraph R F A f :
      Submodule R (ntAmbient R F A))=ℓ-ρ →
    ∃ (I D V : ℕ), ntQIndexedDecoderMeasuredRun R F A hA points k I D V ∧
      (I : ℝ)≤C*((ℓ : ℝ)+Module.finrank R F)^2 ∧
      (I : ℝ)+(D : ℝ)+(V : ℝ)≤C*((I : ℝ)+1)







noncomputable def claim_23 : Prop := ncPrintedStoppingWithDisjointErrors

theorem prove_claim_23 : claim_23 := ncProveStoppingWithDisjointErrors













def nxPrintedPackingCovering : Prop :=
  ∀ (K W : Type) [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Module.Finite K W],
    ∀ (N ell t D : ℕ) (V : Submodule K W) (C : Finset (Submodule K W)),
      Module.finrank K W = N → Module.finrank K V = ell → 0 < t → t ≤ ell →
      nkConstantDim C ell → nkExactMin C D → 2*t ≤ D →
      let q := Fintype.card K
      let s := (t-1)/2
      let Gc := (Nat.card (nkGrassmann (K := K) (W := W) ell):ℝ)
      let u := (Nat.card (nkSphere V ell s):ℝ)
      let w := (Nat.card (nkSphere V ell (t-1)):ℝ)
      let p := (q:ℝ)^(s^2)*nkGaussian q ell s*nkGaussian q (N-ell) s
      ((C.card:ℝ) ≤ Gc/u ∧ Gc/u = nkGaussian q N ell/u ∧
        nkGaussian q N ell/u < nkGaussian q N ell/p ∧
        nkGaussian q N ell/p < 4*(q:ℝ)^((ell-s)*(N-s-ell))) ∧
      ∃ C' : Finset (Submodule K W), C'.Nonempty ∧
        nkConstantDim C' ell ∧ ncCodeSeparation C' (2*t) ∧
        Gc/w ≤ (C.card:ℝ) ∧ Gc/w = nkGaussian q N ell/w ∧
        (1/((16:ℝ)*t))*(q:ℝ)^((ell-t+1)*(N-t-ell+1)) < (C.card:ℝ) ∧
        (1/((16:ℝ)*t))*(q:ℝ)^((ell-t+1)*(N-t-ell+1)) < (C'.card:ℝ) ∧
        ∀ middle, nkCoverMiddle q N ell t = some middle →
          (1/((16:ℝ)*t))*(q:ℝ)^((ell-t+1)*(N-t-ell+1)) < middle ∧
          middle < nkGaussian q N ell/w

theorem nxRefutePrintedPackingCovering : ¬ nxPrintedPackingCovering := by
  classical
  intro H
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  let K := ZMod 2
  let W := K × K
  let in₁ : K →ₗ[K] W := LinearMap.inl K K K
  let in₂ : K →ₗ[K] W := LinearMap.inr K K K
  let A := LinearMap.range in₁
  let B := LinearMap.range in₂
  have n : Module.finrank K W = 2 := by simp [W,Module.finrank_prod]
  have ra : Module.finrank K A = 1 := by
    rw [← (LinearEquiv.ofInjective in₁ (by intro u v h; exact congrArg Prod.fst h)).finrank_eq]
    exact Module.finrank_self K
  have rb : Module.finrank K B = 1 := by
    rw [← (LinearEquiv.ofInjective in₂ (by intro u v h; exact congrArg Prod.snd h)).finrank_eq]
    exact Module.finrank_self K
  have ne : A ≠ B := by
    intro h
    have m : in₁ 1 ∈ B := h ▸ LinearMap.mem_range_self in₁ 1
    obtain ⟨b,e⟩ := m
    have z := congrArg Prod.fst e
    change (0:K) = 1 at z
    exact zero_ne_one z
  have meet : A ⊓ B = ⊥ := by
    apply le_antisymm _ bot_le
    rintro w ⟨wa,wb⟩
    obtain ⟨a,pa⟩ := wa
    obtain ⟨b,pb⟩ := wb
    have eq : (a,0) = ((0:K),b) := pa.trans pb.symm
    have z : a = 0 := congrArg Prod.fst eq
    change w = 0
    rw [← pa,z,map_zero]
  have d : ncDistance A B = 2 := by
    have e := ncDistanceDim A B
    rw [ra,rb,meet] at e
    simp at e
    omega
  let C : Finset (Submodule K W) := {A,B}
  have dimC : nkConstantDim C 1 := by
    intro U mem
    have hh : U=A ∨ U=B := by simpa [C] using mem
    rcases hh with rfl | rfl <;> assumption
  have distC : nkExactMin C 2 := by
    have ma : A ∈ C := by simp [C]
    have mb : B ∈ C := by simp [C]
    refine ⟨?_,A,ma,B,mb,ne,d⟩
    intro U um V vm uv
    have mU : U=A ∨ U=B := by simpa [C] using um
    have mV : V=A ∨ V=B := by simpa [C] using vm
    rcases mU with rfl | rfl <;> rcases mV with rfl | rfl
    · exact False.elim (uv rfl)
    · exact d.ge
    · rw [ncDistanceSymm B A,d]
    · exact False.elim (uv rfl)
  have result := H K W 2 1 1 2 A C n ra (by decide) (by decide) dimC distC (by decide)
  have strict := result.1.2.2.1
  exact nkSphereZeroRefutesStrictBound (Fintype.card K) 2 1 A ra strict






def nxPrintedExactNormalizedRate : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (lam delta : ℝ), 0<lam → lam≤1 → 0<delta → delta≤1 →
    ∃ (upperError lowerError : ℕ → ℝ) (N₀ : ℕ), nkVanishes upperError ∧ nkVanishes lowerError ∧
    ∀ (W : Type) [AddCommGroup W] [Module K W] [Module.Finite K W] (N ell : ℕ),
      0<N → 0<ell → N₀≤N → Module.finrank K W=N → ((ell : ℝ)/N)=lam →
      (∀ (D : ℕ) (C : Finset (Submodule K W)), (D : ℝ)/(2*ell)=delta →
        nkConstantDim C ell → nkExactMin C D →
        nkRate (Fintype.card K) C.card N ell ≤ (1-delta/2)*(1-lam*(1+delta/2)) + upperError N) ∧
      ∃ (C' : Finset (Submodule K W)) (D' : ℕ), nkConstantDim C' ell ∧ nkExactMin C' D' ∧
        (D' : ℝ)/(2*ell)=delta ∧
        (1-delta)*(1-lam*(delta+1))+lowerError N ≤ nkRate (Fintype.card K) C'.card N ell

theorem nxRefuteExactNormalizedRate : ¬ nxPrintedExactNormalizedRate := by
  intro H
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨_,_,N₀,_,_,h⟩ := H (ZMod 2) (1/2) (1/3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  let ell := 3*N₀+1
  let N := 2*ell
  let W := Fin N → ZMod 2
  have hs : 0<ell := by dsimp [ell]; omega
  have hn : 0<N := by dsimp [N]; omega
  have hb : N₀≤N := by dsimp [N,ell]; omega
  have hd : Module.finrank (ZMod 2) W = N := by simp [W]
  have hreal : (ell : ℝ)/N=(1:ℝ)/2 := by
    have ht : 0 < (ell : ℝ) := by exact_mod_cast hs
    change (ell : ℝ)/((2*ell : ℕ) : ℝ)=_
    push_cast
    field_simp
  obtain ⟨C,D,_,_,hD,_⟩ := (h W N ell hn hs hb hd hreal).2
  have hp : (2 : ℝ)*ell ≠ 0 := by exact_mod_cast (by omega : (2 : ℕ)*ell ≠ 0)
  have hD' := (div_eq_iff hp).1 hD
  have hreal' : (3 : ℝ)*D = 2*ell := by linarith
  have hnat : 3*D = 2*ell := by exact_mod_cast hreal'
  dsimp [ell] at hnat
  omega

def nxPrintedStrictCancellation : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k : ℕ), 0 < k →
    ∀ (p q : NtBivariate F), p ≠ 0 → q ≠ 0 →
      ¬ ntPrecedes F k p q → ¬ ntPrecedes F k q p →
      ∃ γ : F, p+γ • q≠0 ∧ ntPrecedes F k (p+γ • q) p ∧ ntPrecedes F k (p+γ • q) q

theorem nxRefutePrintedStrictCancellation : ¬ nxPrintedStrictCancellation := by
  classical
  intro H
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  let P : NtBivariate (ZMod 2) := Finsupp.single (false,0) 1
  have hP : P≠0 := by simp [P]
  obtain ⟨γ,hNZ,hL,_⟩ := H (ZMod 2) 1 (by decide) P P hP hP
    (by exact lt_irrefl _) (by exact lt_irrefl _)
  have split : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide
  rcases split γ with H0|H1
  · subst γ
    simpa [ntPrecedes] using hL
  · subst γ
    apply hNZ
    rw [one_smul]
    ext i
    exact (by decide : ∀ a : ZMod 2, a+a=0) (P i)

def nxPrintedDecodingInterpolation : Prop :=
  ∀ (R F : Type) [Field R] [Fintype R] [Field F] [Fintype F] [Algebra R F],
    ∀ (ℓ k r ρ t : ℕ) (A : Fin ℓ → F) (points : Fin r → ntAmbient R F A) (f : Fin k → F),
      LinearIndependent R A → 0<k → k≤ℓ → ρ≤ℓ → r=ℓ-ρ+t →
      LinearIndependent R points →
      Module.finrank R ((Submodule.span R (Set.range points)) ⊓ ntEvalGraph R F A f :
        Submodule R (ntAmbient R F A))=ℓ-ρ → ρ+t<ℓ-k+1 →
      let coordinates := List.ofFn (fun i => ((points i).1.val,(points i).2))
      let τ := (r+k+1)/2
      let Q := ntInterpolationOutput R F k coordinates
      Q ≠ 0 ∧
      (∀ z : ntAmbient R F A, z ∈ Submodule.span R (Set.range points) →
        ntBivEvaluate R F Q z.1.val z.2 = 0) ∧
      ntWeightedDegree F k Q ≤ τ-1 ∧
      ∀ H : NtBivariate F, H ≠ 0 → ntVanishesAt R F H coordinates →
        ntWeightedDegree F k Q ≤ ntWeightedDegree F k H

def nxPrintedContextualSphere : Prop :=
  nkPrintedSphereComplement ∧
  ∀ (K W : Type) [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
    (N ell t : ℕ) (V : Submodule K W), Module.finrank K V = ell →
    (Module.finrank K V = N-ell ↔ ell=N-ell) ∧
    (ell=N-ell → Nat.card (nkSphere V ell t)=Nat.card (nkSphere V (N-ell) t))

theorem nxProvePrintedContextualSphere : nxPrintedContextualSphere := by
  refine ⟨nkProvePrintedSphereComplement,?_⟩
  intro K W _ _ _ _ N ell t V hv
  refine ⟨by rw [hv],?_⟩
  intro h
  rw [← h]

def nxPrintedInterpolationQuadratic : Prop :=
  ∀ (R : Type) [Field R] [Fintype R], ∃ C : ℝ, 0<C ∧ ∃ N₀ : ℕ,
    ∀ (F : Type) [Field F] [Fintype F] [Algebra R F] [FiniteDimensional R F],
    ∀ (ℓ k r ρ t : ℕ) (A : Fin ℓ → F) (points : Fin r → ntAmbient R F A) (f : Fin k → F),
      N₀≤ℓ+Module.finrank R F → LinearIndependent R A → 0<k → k≤ℓ →
      LinearIndependent R points → ρ≤ℓ → r=ℓ-ρ+t →
      Module.finrank R ((Submodule.span R (Set.range points)) ⊓ ntEvalGraph R F A f :
        Submodule R (ntAmbient R F A))=ℓ-ρ →
      let coords := List.ofFn (fun i => ((points i).1.val,(points i).2))
      ((ntInterpolationOperationCount R F k coords : ℕ) : ℝ) ≤
        C*((ℓ : ℝ)+Module.finrank R F)^2


noncomputable def claim_6 : Prop := nxPrintedPackingCovering
theorem refute_claim_6 : ¬ claim_6 := nxRefutePrintedPackingCovering

noncomputable def claim_7 : Prop := nxPrintedExactNormalizedRate
theorem refute_claim_7 : ¬ claim_7 := nxRefuteExactNormalizedRate

noncomputable def claim_15 : Prop := nxPrintedStrictCancellation
theorem refute_claim_15 : ¬ claim_15 := nxRefutePrintedStrictCancellation

noncomputable def claim_30 : Prop := nxPrintedDecodingInterpolation

noncomputable def claim_31 : Prop := ntPrintedQIndexedDivision true
theorem prove_claim_31 : claim_31 := ntProvePrintedQIndexedDivision true

noncomputable def claim_32 : Prop := ntPrintedQIndexedDivision false
theorem prove_claim_32 : claim_32 := ntProvePrintedQIndexedDivision false

noncomputable def claim_33 : Prop := nxPrintedContextualSphere
theorem prove_claim_33 : claim_33 := nxProvePrintedContextualSphere

noncomputable def claim_44 : Prop := ntPrintedQIndexedDecoderSuccess

noncomputable def claim_45 : Prop := nxPrintedInterpolationQuadratic

end Audit.A3804
