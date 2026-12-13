import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Projectivization
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences

set_option autoImplicit false

namespace Audit.A2816

open scoped LinearAlgebra.Projectivization

def projHyperplane (n : ℕ) (φ : StrongDual ℝ (Fin n → ℝ)) : Set (ℙ ℝ (Fin n → ℝ)) :=
  {x | φ x.rep = 0}

noncomputable def dualHyperplane (n : ℕ) (z : ℙ ℝ (StrongDual ℝ (Fin n → ℝ))) :
    Set (ℙ ℝ (Fin n → ℝ)) :=
  projHyperplane n z.rep

def projImage (n : ℕ) (s : Set (Fin n → ℝ)) : Set (ℙ ℝ (Fin n → ℝ)) :=
  {x | ∃ v ∈ s, ∃ hv : v ≠ 0, Projectivization.mk ℝ v hv = x}

def affineLift (n : ℕ) (φ : StrongDual ℝ (Fin n → ℝ)) (S : Set (ℙ ℝ (Fin n → ℝ))) :
    Set (Fin n → ℝ) :=
  {v | φ v = 1 ∧ ∃ hv : v ≠ 0, Projectivization.mk ℝ v hv ∈ S}

def IsProjConvexInChart (n : ℕ) (φ : StrongDual ℝ (Fin n → ℝ)) (S : Set (ℙ ℝ (Fin n → ℝ))) :
    Prop :=
  φ ≠ 0 ∧ Disjoint S (projHyperplane n φ) ∧ Convex ℝ (affineLift n φ S)

def IsProjConvex (n : ℕ) (S : Set (ℙ ℝ (Fin n → ℝ))) : Prop :=
  ∃ φ : StrongDual ℝ (Fin n → ℝ), IsProjConvexInChart n φ S

def IsProperlyConvex (n : ℕ) (S : Set (ℙ ℝ (Fin n → ℝ))) : Prop :=
  ∃ φ : StrongDual ℝ (Fin n → ℝ),
    φ ≠ 0 ∧ Disjoint (closure S) (projHyperplane n φ) ∧
    Convex ℝ (affineLift n φ S) ∧ Convex ℝ (affineLift n φ (closure S))

def affineConvexHull (n : ℕ) (φ : StrongDual ℝ (Fin n → ℝ)) (L : Set (ℙ ℝ (Fin n → ℝ))) :
    Set (ℙ ℝ (Fin n → ℝ)) :=
  projImage n (convexHull ℝ (affineLift n φ L))

def SLpm (n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ) where
  carrier := {g | |Matrix.det g.val| = 1}
  mul_mem' {a b} ha hb := by
    show |Matrix.det (a.val * b.val)| = 1
    rw [Matrix.det_mul, abs_mul, ha, hb, mul_one]
  one_mem' := by
    show |Matrix.det (1 : Matrix (Fin n) (Fin n) ℝ)| = 1
    simp
  inv_mem' {a} ha := by
    show |Matrix.det a⁻¹.val| = 1
    have hmul : Matrix.det a.val * Matrix.det a⁻¹.val = 1 := by
      rw [← Matrix.det_mul]
      change Matrix.det (a * a⁻¹).val = 1
      simp
    have habs : |Matrix.det a.val| * |Matrix.det a⁻¹.val| = 1 := by
      rw [← abs_mul, hmul, abs_one]
    rw [ha, one_mul] at habs
    exact habs

def scalarSubgroup (n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ) where
  carrier := {g | ∃ c : ℝˣ, g.val = (c : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)}
  mul_mem' {a b} := by
    rintro ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    refine ⟨c₁ * c₂, ?_⟩
    change a.val * b.val = _
    rw [h₁, h₂, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, smul_smul]
    rfl
  one_mem' := ⟨1, by change (1 : Matrix (Fin n) (Fin n) ℝ) = _; simp⟩
  inv_mem' {a} := by
    rintro ⟨c, hc⟩
    refine ⟨c⁻¹, ?_⟩
    have hinv : a.val * a⁻¹.val = 1 := by
      change (a * a⁻¹).val = 1
      simp
    calc a⁻¹.val = 1 * a⁻¹.val := (one_mul _).symm
      _ = ((((c⁻¹ : ℝˣ) : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) * a.val) * a⁻¹.val := by
          congr 1
          rw [hc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, smul_smul]
          simp
      _ = (((c⁻¹ : ℝˣ) : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) * (a.val * a⁻¹.val) :=
          Matrix.mul_assoc _ _ _
      _ = ((c⁻¹ : ℝˣ) : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by rw [hinv, mul_one]

instance scalarSubgroup_normal (n : ℕ) : (scalarSubgroup n).Normal where
  conj_mem g hg h := by
    rcases hg with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    change h.val * g.val * h⁻¹.val = _
    rw [hc, Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc]
    have hhh : h.val * h⁻¹.val = 1 := by
      change (h * h⁻¹).val = 1
      simp
    rw [hhh]

abbrev PGL (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℝ ⧸ scalarSubgroup n

private theorem gl_mulVec_injective {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    Function.Injective (Matrix.toLin' g.val) := by
  intro v w hvw
  have h1 : Matrix.mulVec g⁻¹.val (Matrix.mulVec g.val v) =
      Matrix.mulVec g⁻¹.val (Matrix.mulVec g.val w) := congrArg (Matrix.mulVec g⁻¹.val) hvw
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h1
  have hinv : g⁻¹.val * g.val = 1 := by
    change (g⁻¹ * g).val = 1
    simp
  simpa [hinv] using h1

noncomputable def glAct (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ) :=
  Projectivization.map (Matrix.toLin' g.val) (gl_mulVec_injective g)

noncomputable def pglAct (n : ℕ) (g : PGL n) : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ) :=
  Quotient.liftOn' g (glAct n) (by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab
    rcases hab with ⟨c, hc⟩
    have hba : b.val = a.val * ((c : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
      have h1 : a.val * (a⁻¹ * b).val = b.val := by
        change (a * (a⁻¹ * b)).val = b.val
        simp
      rw [← h1, hc]
    funext x
    refine Projectivization.ind (fun v hv => ?_) x
    simp only [glAct, Projectivization.map_mk]
    have heq : Matrix.toLin' b.val v = (c : ℝ) • Matrix.toLin' a.val v := by
      change Matrix.mulVec b.val v = (c : ℝ) • Matrix.mulVec a.val v
      rw [hba, Algebra.mul_smul_comm, mul_one, Matrix.smul_mulVec]
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨c⁻¹, ?_⟩
    rw [Units.smul_def, heq, smul_smul]
    simp)

noncomputable def hilbertDistVec {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set E) (x y : E) : ℝ :=
  open Classical in
  if x = y then 0
  else
    let α := sSup {s : ℝ | 0 < s ∧ x - s • (y - x) ∈ Ω}
    let β := sSup {s : ℝ | 1 < s ∧ x + s • (y - x) ∈ Ω}
    (1 / 2 : ℝ) * Real.log (((1 + α) * β) / (α * (β - 1)))

noncomputable def hilbertDistEuc {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin m)))
    (x y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  hilbertDistVec Ω x y

noncomputable def hilbertDistPP {n : ℕ} (Ω : Set (ℙ ℝ (Fin n → ℝ)))
    (hΩ : IsProperlyConvex n Ω) (x y : ℙ ℝ (Fin n → ℝ)) : ℝ :=
  let φ := Classical.choose hΩ
  hilbertDistVec (affineLift n φ Ω) ((φ x.rep)⁻¹ • x.rep) ((φ y.rep)⁻¹ • y.rep)

/-- Lemma 3.3: uniform divergence of orbits of a discrete subgroup of SL+-(V) on a properly convex open cone. -/
def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (Γ : Subgroup (SLpm n)), DiscreteTopology Γ →
      ∀ (Ωc : Set (Fin n → ℝ)),
        IsOpen Ωc → Convex ℝ Ωc →
        (∀ t : ℝ, 0 < t → ∀ v ∈ Ωc, t • v ∈ Ωc) →
        IsProperlyConvex n (projImage n Ωc) →
        (∀ g ∈ Γ, ∀ v ∈ Ωc, Matrix.mulVec g.1.val v ∈ Ωc) →
        ∀ (γ : ℕ → Γ), Function.Injective γ →
          (∀ v ∈ Ωc, v ≠ 0 →
            Filter.Tendsto (fun m => ‖Matrix.mulVec (γ m).1.1.val v‖)
              Filter.atTop Filter.atTop) ∧
          (∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ Ωc →
            ∀ M : ℝ, ∃ N : ℕ, ∀ m ≥ N, ∀ v ∈ K,
              M ≤ ‖Matrix.mulVec (γ m).1.1.val v‖)

/-- Lemma 3.5: R/2-Lipschitz comparison between Hilbert metric and Euclidean metric. -/
def claim_2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))),
      IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω →
      0 < Metric.diam Ω →
      ∀ x ∈ Ω, ∀ y ∈ Ω,
        dist x y ≤ (Metric.diam Ω / 2) * hilbertDistEuc Ω x y

/-- Corollary 3.6: sequences at vanishing Hilbert distance approaching a boundary point have the same limit. -/
def claim_3 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (Ω : Set (ℙ ℝ (Fin n → ℝ))),
      IsOpen Ω → ∀ (hΩ : IsProperlyConvex n Ω),
        ∀ (x y : ℕ → ℙ ℝ (Fin n → ℝ)) (z : ℙ ℝ (Fin n → ℝ)),
          (∀ m, x m ∈ Ω) → (∀ m, y m ∈ Ω) → z ∈ frontier Ω →
          Filter.Tendsto x Filter.atTop (nhds z) →
          Filter.Tendsto (fun m => hilbertDistPP Ω hΩ (x m) (y m)) Filter.atTop (nhds 0) →
          Filter.Tendsto y Filter.atTop (nhds z)

/-- Lemma 3.8: closedness of the ideal boundary for properly discontinuous cocompact actions. -/
def claim_4 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (Γ : Subgroup (PGL n)), DiscreteTopology Γ →
      ∀ (C : Set (ℙ ℝ (Fin n → ℝ))),
        IsProjConvex n C →
        (∀ g ∈ Γ, ∀ x ∈ C, pglAct n g x ∈ C) →
        (∀ K : Set (ℙ ℝ (Fin n → ℝ)), IsCompact K → K ⊆ C →
          Set.Finite {g : Γ | (K ∩ pglAct n g.1 '' K).Nonempty}) →
        (∃ D : Set (ℙ ℝ (Fin n → ℝ)), IsCompact D ∧ D ⊆ C ∧
          C = ⋃ g : Γ, pglAct n g.1 '' D) →
        IsClosed (closure C \ C)

/-- Lemma 3.15: well-definedness of convex hulls of closed connected sets and dual hyperplane complement. -/
def claim_5 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    (∀ (L : Set (ℙ ℝ (Fin n → ℝ))) (φ ψ : StrongDual ℝ (Fin n → ℝ)),
      IsClosed L → IsConnected L →
      φ ≠ 0 → ψ ≠ 0 →
      projHyperplane n φ ≠ projHyperplane n ψ →
      Disjoint L (projHyperplane n φ) →
      Disjoint L (projHyperplane n ψ) →
      affineConvexHull n φ L = affineConvexHull n ψ L) ∧
    (∀ (L_dual : Set (ℙ ℝ (StrongDual ℝ (Fin n → ℝ)))),
      IsClosed L_dual → IsConnected L_dual →
      let U : Set (ℙ ℝ (Fin n → ℝ)) :=
        {x | ∀ z ∈ L_dual, x ∉ dualHyperplane n z}
      IsOpen U ∧ IsPreconnected U ∧ IsProjConvex n U)

private theorem mk_smul_eq {V : Type} [AddCommGroup V] [Module ℝ V]
    (v : V) (hv : v ≠ 0) {c : ℝ} (hc : c ≠ 0) (hcv : c • v ≠ 0) :
    Projectivization.mk ℝ (c • v) hcv = Projectivization.mk ℝ v hv :=
  (Projectivization.mk_eq_mk_iff ℝ (c • v) v hcv hv).mpr ⟨Units.mk0 c hc, rfl⟩

private theorem mk_smul_rep {V : Type} [AddCommGroup V] [Module ℝ V]
    (x : ℙ ℝ V) {c : ℝ} (hc : c ≠ 0) (hcx : c • x.rep ≠ 0) :
    Projectivization.mk ℝ (c • x.rep) hcx = x :=
  (mk_smul_eq x.rep x.rep_ne_zero hc hcx).trans (Projectivization.mk_rep x)

private theorem rep_mk_eq_smul {V : Type} [AddCommGroup V] [Module ℝ V]
    (v : V) (hv : v ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ (Projectivization.mk ℝ v hv).rep = c • v := by
  rcases (Projectivization.mk_eq_mk_iff ℝ _ v _ hv).mp
    (Projectivization.mk_rep (Projectivization.mk ℝ v hv)) with ⟨u, hu⟩
  exact ⟨u.val, Units.ne_zero u, hu.symm⟩

private theorem continuousOn_of_open_quotient {V α : Type}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousConstSMul ℝˣ V]
    [TopologicalSpace α] {U : Set (ℙ ℝ V)} (hU : IsOpen U) {f : ℙ ℝ V → α}
    (hf : ContinuousOn (f ∘ Projectivization.mk' ℝ) (Projectivization.mk' ℝ ⁻¹' U)) :
    ContinuousOn f U := by
  rw [continuousOn_open_iff hU]
  intro s hs
  have hopen : IsOpen (Projectivization.mk' ℝ ⁻¹' (U ∩ f ⁻¹' s)) := by
    have h1 : Projectivization.mk' ℝ ⁻¹' (U ∩ f ⁻¹' s) =
        (Projectivization.mk' ℝ ⁻¹' U) ∩ (f ∘ Projectivization.mk' ℝ) ⁻¹' s := rfl
    rw [h1]
    exact (continuousOn_open_iff (hU.preimage Projectivization.continuous_mk')).mp hf s hs
  exact Projectivization.isQuotientMap_mk'.isOpen_preimage.mp hopen

private theorem projHyperplane_mk_iff {n : ℕ} (φ : StrongDual ℝ (Fin n → ℝ))
    (v : Fin n → ℝ) (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ projHyperplane n φ ↔ φ v = 0 := by
  change φ (Projectivization.mk ℝ v hv).rep = 0 ↔ φ v = 0
  rcases rep_mk_eq_smul v hv with ⟨c, hc, hrep⟩
  rw [hrep, map_smul, smul_eq_mul, mul_eq_zero]
  simp [hc]

private theorem dualHyperplane_mk_iff {n : ℕ} (φ : StrongDual ℝ (Fin n → ℝ)) (hφ : φ ≠ 0)
    (v : Fin n → ℝ) (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ dualHyperplane n (Projectivization.mk ℝ φ hφ) ↔ φ v = 0 := by
  rw [dualHyperplane, projHyperplane_mk_iff]
  rcases rep_mk_eq_smul φ hφ with ⟨c, hc, hrep⟩
  rw [hrep, ContinuousLinearMap.smul_apply, smul_eq_mul, mul_eq_zero]
  simp [hc]

private theorem proj_t2 (n : ℕ) : T2Space (ℙ ℝ (Fin n → ℝ)) := by
  refine ⟨fun x y hxy => ?_⟩
  let u : Fin n → ℝ := ‖x.rep‖⁻¹ • x.rep
  let v : Fin n → ℝ := ‖y.rep‖⁻¹ • y.rep
  have hx0 : ‖x.rep‖ ≠ 0 := norm_ne_zero_iff.mpr x.rep_ne_zero
  have hy0 : ‖y.rep‖ ≠ 0 := norm_ne_zero_iff.mpr y.rep_ne_zero
  have huv_ne : u ≠ v := by
    intro h
    apply hxy
    have h1 : x.rep = (‖x.rep‖ * ‖y.rep‖⁻¹) • y.rep := by
      have h2 := congrArg (‖x.rep‖ • ·) h
      simp only [u, v, smul_smul, mul_inv_cancel₀ hx0, one_smul] at h2
      exact h2
    have hmk : Projectivization.mk ℝ ((‖x.rep‖ * ‖y.rep‖⁻¹) • y.rep)
        (smul_ne_zero (by positivity) y.rep_ne_zero) = y :=
      mk_smul_rep y (by positivity) _
    rw [← Projectivization.mk_rep x, ← hmk, Projectivization.mk_eq_mk_iff]
    exact ⟨1, by rw [one_smul]; exact h1.symm⟩
  have huv_neg : u ≠ -v := by
    intro h
    apply hxy
    have h1 : x.rep = (-(‖x.rep‖ * ‖y.rep‖⁻¹)) • y.rep := by
      have h2 := congrArg (‖x.rep‖ • ·) h
      simp only [u, v, smul_neg, neg_smul, smul_smul, mul_inv_cancel₀ hx0, one_smul] at h2
      simpa [neg_smul] using h2
    have hneg_ne : -(‖x.rep‖ * ‖y.rep‖⁻¹) ≠ 0 := by
      have : 0 < ‖x.rep‖ * ‖y.rep‖⁻¹ := by positivity
      linarith
    have hmk : Projectivization.mk ℝ ((-(‖x.rep‖ * ‖y.rep‖⁻¹)) • y.rep)
        (smul_ne_zero hneg_ne y.rep_ne_zero) = y :=
      mk_smul_rep y hneg_ne _
    rw [← Projectivization.mk_rep x, ← hmk, Projectivization.mk_eq_mk_iff]
    exact ⟨1, by rw [one_smul]; exact h1.symm⟩
  have hd1 : 0 < ‖u - v‖ := norm_sub_pos_iff.mpr huv_ne
  have hd2 : 0 < ‖u + v‖ := by
    rw [← sub_neg_eq_add]
    exact norm_sub_pos_iff.mpr huv_neg
  set δ : ℝ := min ‖u - v‖ ‖u + v‖ / 2
  have hδ : 0 < δ := by positivity
  let unitVec : {w : Fin n → ℝ // w ≠ 0} → (Fin n → ℝ) := fun w => ‖w.1‖⁻¹ • w.1
  have hcont : Continuous unitVec := by
    change Continuous (fun w : {w : Fin n → ℝ // w ≠ 0} => ‖w.1‖⁻¹ • w.1)
    exact (Continuous.inv₀ (continuous_norm.comp continuous_subtype_val)
      (fun w => norm_ne_zero_iff.mpr w.2)).smul continuous_subtype_val
  let U₀ : Set {w : Fin n → ℝ // w ≠ 0} :=
    {w | ‖unitVec w - u‖ < δ ∨ ‖unitVec w + u‖ < δ}
  let V₀ : Set {w : Fin n → ℝ // w ≠ 0} :=
    {w | ‖unitVec w - v‖ < δ ∨ ‖unitVec w + v‖ < δ}
  have hU₀ : IsOpen U₀ :=
    (isOpen_lt ((hcont.sub continuous_const).norm) continuous_const).union
      (isOpen_lt ((hcont.add continuous_const).norm) continuous_const)
  have hV₀ : IsOpen V₀ :=
    (isOpen_lt ((hcont.sub continuous_const).norm) continuous_const).union
      (isOpen_lt ((hcont.add continuous_const).norm) continuous_const)
  refine ⟨Projectivization.mk' ℝ '' U₀, Projectivization.mk' ℝ '' V₀,
    Projectivization.isOpenMap_mk' U₀ hU₀, Projectivization.isOpenMap_mk' V₀ hV₀,
    ?_, ?_, ?_⟩
  · refine ⟨⟨x.rep, x.rep_ne_zero⟩, Or.inl ?_, Projectivization.mk_rep x⟩
    simp [unitVec, u, hδ]
  · refine ⟨⟨y.rep, y.rep_ne_zero⟩, Or.inl ?_, Projectivization.mk_rep y⟩
    simp [unitVec, v, hδ]
  · rw [Set.disjoint_left]
    rintro p ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hmk⟩
    rcases (Projectivization.mk_eq_mk_iff ℝ w₂.1 w₁.1 w₂.2 w₁.2).mp hmk with ⟨c, hc⟩
    rw [Units.smul_def] at hc
    have hc0 : (c : ℝ) ≠ 0 := Units.ne_zero c
    have hunit : unitVec w₂ = unitVec w₁ ∨ unitVec w₂ = -unitVec w₁ := by
      have hw2 : ‖w₂.1‖ = |(c : ℝ)| * ‖w₁.1‖ := by
        rw [← hc, norm_smul, Real.norm_eq_abs]
      have hcalc : unitVec w₂ = (|(c : ℝ)|⁻¹ * (c : ℝ)) • unitVec w₁ := by
        dsimp only [unitVec]
        rw [← hc, norm_smul, Real.norm_eq_abs, mul_inv, smul_smul, smul_smul]
        congr 1
        ring
      rcases lt_or_gt_of_ne hc0 with hneg | hpos
      · right
        rw [hcalc, abs_of_neg hneg]
        have : (-(c : ℝ))⁻¹ * (c : ℝ) = -1 := by field_simp [hc0]
        rw [this, neg_one_smul]
      · left
        rw [hcalc, abs_of_pos hpos]
        have : (c : ℝ)⁻¹ * (c : ℝ) = 1 := inv_mul_cancel₀ hc0
        rw [this, one_smul]
    have hdisj_vec : ∀ z : Fin n → ℝ,
        (‖z - u‖ < δ ∨ ‖z + u‖ < δ) → ¬ (‖z - v‖ < δ ∨ ‖z + v‖ < δ) := by
      intro z h1 h2
      have hδ1 : 2 * δ ≤ ‖u - v‖ := by
        dsimp only [δ]
        have := min_le_left ‖u - v‖ ‖u + v‖
        linarith
      have hδ2 : 2 * δ ≤ ‖u + v‖ := by
        dsimp only [δ]
        have := min_le_right ‖u - v‖ ‖u + v‖
        linarith
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · have htri : ‖u - v‖ ≤ ‖z - u‖ + ‖z - v‖ := by
          calc ‖u - v‖ = ‖(z - v) - (z - u)‖ := by congr 1; abel
            _ ≤ ‖z - v‖ + ‖z - u‖ := norm_sub_le _ _
            _ = ‖z - u‖ + ‖z - v‖ := add_comm _ _
        linarith
      · have htri : ‖u + v‖ ≤ ‖z - u‖ + ‖z + v‖ := by
          calc ‖u + v‖ = ‖(z + v) - (z - u)‖ := by congr 1; abel
            _ ≤ ‖z + v‖ + ‖z - u‖ := norm_sub_le _ _
            _ = ‖z - u‖ + ‖z + v‖ := add_comm _ _
        linarith
      · have htri : ‖u + v‖ ≤ ‖z + u‖ + ‖z - v‖ := by
          calc ‖u + v‖ = ‖(z + u) - (z - v)‖ := by congr 1; abel
            _ ≤ ‖z + u‖ + ‖z - v‖ := norm_sub_le _ _
        linarith
      · have htri : ‖u - v‖ ≤ ‖z + u‖ + ‖z + v‖ := by
          calc ‖u - v‖ = ‖(z + u) - (z + v)‖ := by congr 1; abel
            _ ≤ ‖z + u‖ + ‖z + v‖ := norm_sub_le _ _
        linarith
    have hw₁' : ‖unitVec w₁ - u‖ < δ ∨ ‖unitVec w₁ + u‖ < δ := hw₁
    have hw₂' : ‖unitVec w₂ - v‖ < δ ∨ ‖unitVec w₂ + v‖ < δ := hw₂
    rcases hunit with heq | hneg
    · rw [heq] at hw₂'
      exact hdisj_vec (unitVec w₁) hw₁' hw₂'
    · rw [hneg] at hw₂'
      have hw₂'' : ‖unitVec w₁ - v‖ < δ ∨ ‖unitVec w₁ + v‖ < δ := by
        rcases hw₂' with h1 | h1
        · right
          have : ‖-unitVec w₁ - v‖ = ‖unitVec w₁ + v‖ := by
            rw [← norm_neg]; congr 1; abel
          linarith
        · left
          have : ‖-unitVec w₁ + v‖ = ‖unitVec w₁ - v‖ := by
            rw [← norm_neg]; congr 1; abel
          linarith
      exact hdisj_vec (unitVec w₁) hw₁' hw₂''

private theorem proj_firstCountable (n : ℕ) : FirstCountableTopology (ℙ ℝ (Fin n → ℝ)) := by
  refine ⟨fun x => ?_⟩
  have hq := Projectivization.isOpenQuotientMap_mk' (K := ℝ) (V := Fin n → ℝ)
  have hmap : Filter.map (Projectivization.mk' ℝ) (nhds ⟨x.rep, x.rep_ne_zero⟩) = nhds x := by
    simpa [Projectivization.mk_rep x] using hq.map_nhds_eq ⟨x.rep, x.rep_ne_zero⟩
  rw [← hmap]
  infer_instance

private theorem proj_compact_of_proper {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] : CompactSpace (ℙ ℝ V) := by
  refine ⟨?_⟩
  have hsub : Set.univ ⊆ (fun w : {f : V // f ≠ 0} => Projectivization.mk' ℝ w) ''
      {w : {f : V // f ≠ 0} | ‖w.1‖ = 1} := by
    intro z _
    have hz : ‖z.rep‖ ≠ 0 := norm_ne_zero_iff.mpr z.rep_ne_zero
    have hne : ‖z.rep‖⁻¹ • z.rep ≠ 0 := smul_ne_zero (inv_ne_zero hz) z.rep_ne_zero
    refine ⟨⟨‖z.rep‖⁻¹ • z.rep, hne⟩, by simp [norm_smul, hz], ?_⟩
    exact mk_smul_rep z (inv_ne_zero hz) hne
  have hcomp_sub : IsCompact ({w : {f : V // f ≠ 0} | ‖w.1‖ = 1}) := by
    have hind : Topology.IsInducing (Subtype.val : {f : V // f ≠ 0} → V) := ⟨rfl⟩
    rw [hind.isCompact_iff]
    have himg : Subtype.val '' {w : {f : V // f ≠ 0} | ‖w.1‖ = 1} =
        Metric.sphere (0 : V) 1 := by
      ext f
      simp only [Set.mem_image, Set.mem_ofPred_eq, Metric.mem_sphere, dist_zero_right]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro hf
        have hne : f ≠ 0 := by intro h0; simp [h0] at hf
        exact ⟨⟨f, hne⟩, hf, rfl⟩
    rw [himg]
    exact isCompact_sphere 0 1
  exact (hcomp_sub.image Projectivization.continuous_mk').of_isClosed_subset isClosed_univ hsub

private theorem pglAct_continuous (n : ℕ) (g : PGL n) : Continuous (pglAct n g) := by
  refine Quotient.inductionOn' g fun a => ?_
  exact Projectivization.continuous_map (gl_mulVec_injective a)
    (LinearMap.continuous_of_finiteDimensional _)

private theorem pglAct_mul (n : ℕ) (g₁ g₂ : PGL n) (x : ℙ ℝ (Fin n → ℝ)) :
    pglAct n (g₁ * g₂) x = pglAct n g₁ (pglAct n g₂ x) := by
  refine Quotient.inductionOn₂' g₁ g₂ fun a b => ?_
  refine Projectivization.ind (fun v hv => ?_) x
  change Projectivization.map (Matrix.toLin' (a * b).val) (gl_mulVec_injective (a * b))
      (Projectivization.mk ℝ v hv) =
    Projectivization.map (Matrix.toLin' a.val) (gl_mulVec_injective a)
      (Projectivization.map (Matrix.toLin' b.val) (gl_mulVec_injective b)
        (Projectivization.mk ℝ v hv))
  simp only [Projectivization.map_mk]
  rw [Projectivization.mk_eq_mk_iff]
  exact ⟨1, by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec]⟩

private theorem pglAct_one (n : ℕ) (x : ℙ ℝ (Fin n → ℝ)) : pglAct n 1 x = x := by
  refine Projectivization.ind (fun v hv => ?_) x
  change Projectivization.map (Matrix.toLin' (1 : Matrix.GeneralLinearGroup (Fin n) ℝ).val)
      (gl_mulVec_injective 1) (Projectivization.mk ℝ v hv) =
    Projectivization.mk ℝ v hv
  simp only [Projectivization.map_mk]
  rw [Projectivization.mk_eq_mk_iff]
  exact ⟨1, by simp [Matrix.toLin'_apply]⟩

private theorem log_ratio_ge_two_mul {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    2 * s ≤ Real.log ((1 + s) / (1 - s)) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hmono : MonotoneOn f (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) (continuous_const.mul continuous_id).continuousOn
      · refine ContinuousOn.log (continuous_const.add continuous_id).continuousOn fun t ht => ?_
        linarith [ht.1]
      · refine ContinuousOn.log (continuous_const.sub continuous_id).continuousOn fun t ht => ?_
        linarith [ht.2]
    · intro t ht
      rw [interior_Ico] at ht
      have h1 : 0 < 1 + t := by linarith [ht.1]
      have h2 : 0 < 1 - t := by linarith [ht.2]
      have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
        have := (hasDerivAt_id t).const_add (1 : ℝ)
        simpa using this.log h1.ne'
      have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - t)) t := by
        have := (hasDerivAt_id t).const_sub (1 : ℝ)
        simpa using this.log h2.ne'
      have hd3 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      exact ((hd1.sub hd2).sub hd3).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have h1 : 0 < 1 + t := by linarith [ht.1]
      have h2 : 0 < 1 - t := by linarith [ht.2]
      have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
        have := (hasDerivAt_id t).const_add (1 : ℝ)
        simpa using this.log h1.ne'
      have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - t)) t := by
        have := (hasDerivAt_id t).const_sub (1 : ℝ)
        simpa using this.log h2.ne'
      have hd3 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have hderiv : deriv f t = 1 / (1 + t) - (-1) / (1 - t) - 2 :=
        ((hd1.sub hd2).sub hd3).deriv
      rw [hderiv]
      have hEq : 1 / (1 + t) - (-1) / (1 - t) - 2 = 2 * t ^ 2 / ((1 + t) * (1 - t)) := by
        field_simp [h1.ne', h2.ne']
        ring
      rw [hEq]
      positivity
  have hf0 : f 0 = 0 := by simp [f]
  have hle : f 0 ≤ f s := hmono ⟨le_refl 0, zero_lt_one⟩ ⟨hs0, hs1⟩ hs0
  rw [hf0] at hle
  have h1 : (1 + s : ℝ) ≠ 0 := by linarith
  have h2 : (1 - s : ℝ) ≠ 0 := by linarith
  have hlog : Real.log ((1 + s) / (1 - s)) = Real.log (1 + s) - Real.log (1 - s) :=
    Real.log_div h1 h2
  dsimp only [f] at hle
  linarith

private theorem hilbertDistVec_lipschitz {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_line_open : ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y →
      (∃ s : ℝ, 0 < s ∧ x - s • (y - x) ∈ Ω) ∧ (∃ s : ℝ, 1 < s ∧ x + s • (y - x) ∈ Ω))
    {R : ℝ} (hR : Metric.diam Ω ≤ R) (hR_pos : 0 < R)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    dist x y ≤ (R / 2) * hilbertDistVec Ω x y := by
  by_cases hxy : x = y
  · subst hxy
    simp [hilbertDistVec]
  · simp only [hilbertDistVec, ite_eq_right_iff]
    rw [if_neg hxy]
    set S₁ : Set ℝ := {s : ℝ | 0 < s ∧ x - s • (y - x) ∈ Ω}
    set S₂ : Set ℝ := {s : ℝ | 1 < s ∧ x + s • (y - x) ∈ Ω}
    set α : ℝ := sSup S₁
    set β : ℝ := sSup S₂
    rcases hΩ_line_open x hx y hy hxy with ⟨⟨s₁0, hs₁0, hs₁0_mem⟩, ⟨s₂0, hs₂0, hs₂0_mem⟩⟩
    have hne_yx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr hne_yx
    have hS₁_bdd : BddAbove S₁ := by
      refine ⟨Metric.diam Ω / ‖y - x‖, fun s hs => ?_⟩
      have hd : dist (x - s • (y - x)) x ≤ Metric.diam Ω :=
        Metric.dist_le_diam_of_mem hΩ_bdd hs.2 hx
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos hs.1] at hd
      exact (le_div_iff₀ hnorm_pos).mpr hd
    have hS₂_bdd : BddAbove S₂ := by
      refine ⟨Metric.diam Ω / ‖y - x‖, fun s hs => ?_⟩
      have hd : dist (x + s • (y - x)) x ≤ Metric.diam Ω :=
        Metric.dist_le_diam_of_mem hΩ_bdd hs.2 hx
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (lt_trans zero_lt_one hs.1)] at hd
      exact (le_div_iff₀ hnorm_pos).mpr hd
    have hα_pos : 0 < α := lt_of_lt_of_le hs₁0 (le_csSup hS₁_bdd ⟨hs₁0, hs₁0_mem⟩)
    have hβ_gt1 : 1 < β := lt_of_lt_of_le hs₂0 (le_csSup hS₂_bdd ⟨hs₂0, hs₂0_mem⟩)
    have hsum_le : (α + β) * ‖y - x‖ ≤ R := by
      have hpair : ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂, (s₁ + s₂) * ‖y - x‖ ≤ Metric.diam Ω := by
        intro s₁ hs₁ s₂ hs₂
        have hd : dist (x + s₂ • (y - x)) (x - s₁ • (y - x)) ≤ Metric.diam Ω :=
          Metric.dist_le_diam_of_mem hΩ_bdd hs₂.2 hs₁.2
        have hdiff : (x + s₂ • (y - x)) - (x - s₁ • (y - x)) = (s₁ + s₂) • (y - x) := by
          rw [add_smul]; abel
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith [hs₁.1, hs₂.1])] at hd
        exact hd
      have hαβ_le : α + β ≤ Metric.diam Ω / ‖y - x‖ := by
        have h1 : ∀ s₁ ∈ S₁, s₁ + β ≤ Metric.diam Ω / ‖y - x‖ := by
          intro s₁ hs₁
          have h2 : β ≤ Metric.diam Ω / ‖y - x‖ - s₁ := by
            refine csSup_le ⟨s₂0, hs₂0, hs₂0_mem⟩ fun s₂ hs₂ => ?_
            have := (le_div_iff₀ hnorm_pos).mpr (hpair s₁ hs₁ s₂ hs₂)
            linarith
          linarith
        have h3 : α ≤ Metric.diam Ω / ‖y - x‖ - β := by
          refine csSup_le ⟨s₁0, hs₁0, hs₁0_mem⟩ fun s₁ hs₁ => ?_
          linarith [h1 s₁ hs₁]
        linarith
      have hmul := (le_div_iff₀ hnorm_pos).mp hαβ_le
      linarith
    set t : ℝ := ‖y - x‖
    set u : ℝ := α * t
    set v : ℝ := (β - 1) * t
    set L : ℝ := u + t + v
    have hu_pos : 0 < u := mul_pos hα_pos hnorm_pos
    have hv_pos : 0 < v := mul_pos (sub_pos.mpr hβ_gt1) hnorm_pos
    have hL_eq : L = (α + β) * t := by dsimp [L, u, v]; ring
    have hL_le : L ≤ R := hL_eq ▸ hsum_le
    have ht_lt_L : t < L := by dsimp [L]; linarith
    have ht_lt_R : t < R := lt_of_lt_of_le ht_lt_L hL_le
    have hcr_eq : ((1 + α) * β) / (α * (β - 1)) = ((t + u) * (t + v)) / (u * v) := by
      dsimp [u, v]
      field_simp [hnorm_pos.ne', hα_pos.ne', (sub_pos.mpr hβ_gt1).ne']
      ring
    have hcr_ge1 : ((L + t) / (L - t)) ^ 2 ≤ ((t + u) * (t + v)) / (u * v) := by
      have hLmt_pos : 0 < L - t := sub_pos.mpr ht_lt_L
      have huv_le : 4 * (u * v) ≤ (L - t) ^ 2 := by
        have h1 : L - t = u + v := by dsimp [L]; ring
        rw [h1]
        nlinarith [sq_nonneg (u - v)]
      have hstep1 : 1 + 4 * t * L / (L - t) ^ 2 ≤ 1 + t * L / (u * v) := by
        have hdiv : 4 * t * L / (L - t) ^ 2 ≤ t * L / (u * v) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hLmt_pos) (mul_pos hu_pos hv_pos)]
          nlinarith [mul_pos hnorm_pos (lt_trans hnorm_pos ht_lt_L)]
        linarith
      have hLHS : 1 + 4 * t * L / (L - t) ^ 2 = ((L + t) / (L - t)) ^ 2 := by
        field_simp [hLmt_pos.ne']
        ring
      have hRHS : 1 + t * L / (u * v) = ((t + u) * (t + v)) / (u * v) := by
        dsimp [L]
        field_simp [hu_pos.ne', hv_pos.ne']
        ring
      linarith
    have hcr_ge2 : ((R + t) / (R - t)) ^ 2 ≤ ((L + t) / (L - t)) ^ 2 := by
      have hRmt_pos : 0 < R - t := sub_pos.mpr ht_lt_R
      have hLmt_pos : 0 < L - t := sub_pos.mpr ht_lt_L
      have hbase : (R + t) / (R - t) ≤ (L + t) / (L - t) := by
        rw [div_le_div_iff₀ hRmt_pos hLmt_pos]
        nlinarith
      have hnn : 0 ≤ (R + t) / (R - t) := by positivity
      exact pow_le_pow_left₀ hnn hbase 2
    have hcr_ge : ((R + t) / (R - t)) ^ 2 ≤ ((1 + α) * β) / (α * (β - 1)) := by
      linarith
    have hlog_ge : 2 * Real.log ((R + t) / (R - t)) ≤ Real.log (((1 + α) * β) / (α * (β - 1))) := by
      have hpos_base : 0 < (R + t) / (R - t) := div_pos (by linarith) (sub_pos.mpr ht_lt_R)
      have hlog_sq : Real.log (((R + t) / (R - t)) ^ 2) = 2 * Real.log ((R + t) / (R - t)) := by
        rw [Real.log_pow]
        norm_num
      rw [← hlog_sq]
      exact Real.log_le_log (sq_pos_of_pos hpos_base) hcr_ge
    have hs_log : 2 * (t / R) ≤ Real.log ((R + t) / (R - t)) := by
      have heq : (1 + t / R) / (1 - t / R) = (R + t) / (R - t) := by
        field_simp [hR_pos.ne', (sub_pos.mpr ht_lt_R).ne']
      rw [← heq]
      exact log_ratio_ge_two_mul (by positivity) ((div_lt_one hR_pos).mpr ht_lt_R)
    have hdist_eq : dist x y = t := by rw [dist_comm, dist_eq_norm]
    rw [hdist_eq]
    have hmul := mul_le_mul_of_nonneg_left (le_trans hs_log (by linarith : Real.log ((R + t) / (R - t)) ≤
      (1 / 2 : ℝ) * Real.log (((1 + α) * β) / (α * (β - 1))))) (by positivity : 0 ≤ R / 2)
    have hsimp : (R / 2) * (2 * (t / R)) = t := by field_simp [hR_pos.ne']
    linarith

theorem prove_claim_1 : claim_1 := by
  intro n hn Γ hDisc Ωc hOpen hConv hCone hProp hInv γ hInj
  have hMain : ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ Ωc →
      ∀ M : ℝ, ∃ N : ℕ, ∀ m ≥ N, ∀ v ∈ K,
        M ≤ ‖Matrix.mulVec (γ m).1.1.val v‖ := by
    intro K hK_comp hK_sub M
    by_cases hK_empty : K = ∅
    · exact ⟨0, fun _ _ v hv => (hK_empty ▸ hv).elim⟩
    have hK_ne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_empty
    rcases hK_ne with ⟨v₀, hv₀K⟩
    have hv₀Ω : v₀ ∈ Ωc := hK_sub hv₀K
    rcases hProp with ⟨φ₀, hφ₀_ne, hDisj, _, _⟩
    have h0_not : (0 : Fin n → ℝ) ∉ Ωc := by
      intro h0
      rcases Metric.isOpen_iff.mp hOpen 0 h0 with ⟨ε, hε, hball⟩
      have hker_ne : ∃ w : Fin n → ℝ, w ≠ 0 ∧ φ₀ w = 0 := by
        let i0 : Fin n := ⟨0, by omega⟩
        let i1 : Fin n := ⟨1, by omega⟩
        have hi01 : i0 ≠ i1 := by
          intro h
          have := congrArg Fin.val h
          simp [i0, i1] at this
        let e0 : Fin n → ℝ := Pi.single i0 1
        let e1 : Fin n → ℝ := Pi.single i1 1
        have he0 : e0 ≠ 0 := by
          intro h
          have := congrFun h i0
          simp [e0] at this
        have he1 : e1 ≠ 0 := by
          intro h
          have := congrFun h i1
          simp [e1] at this
        by_cases h0' : φ₀ e0 = 0
        · exact ⟨e0, he0, h0'⟩
        · refine ⟨(φ₀ e1) • e0 - (φ₀ e0) • e1, ?_, ?_⟩
          · intro h
            have := congrFun h i1
            simp [e0, e1, Pi.single_eq_of_ne hi01.symm] at this
            exact h0' this
          · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            ring
      rcases hker_ne with ⟨w, hwne, hφw⟩
      have hw_norm : 0 < ‖w‖ := norm_pos_iff.mpr hwne
      let t : ℝ := ε / (2 * ‖w‖)
      have ht_pos : 0 < t := by positivity
      have htw_mem : t • w ∈ Ωc := by
        apply hball
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        dsimp [t]
        have : ε / (2 * ‖w‖) * ‖w‖ = ε / 2 := by field_simp [hw_norm.ne']
        linarith
      have htw_ne : t • w ≠ 0 := smul_ne_zero ht_pos.ne' hwne
      have hmk_cl : Projectivization.mk ℝ (t • w) htw_ne ∈ closure (projImage n Ωc) :=
        subset_closure ⟨t • w, htw_mem, htw_ne, rfl⟩
      have hmk_hp : Projectivization.mk ℝ (t • w) htw_ne ∈ projHyperplane n φ₀ := by
        rw [projHyperplane_mk_iff, map_smul, hφw, smul_eq_mul, mul_zero]
      exact Set.disjoint_left.mp hDisj hmk_cl hmk_hp
    have hφ₀_nz : ∀ w ∈ closure Ωc, w ≠ 0 → φ₀ w ≠ 0 := by
      intro w hw hwne hzero
      have hmk_cl : Projectivization.mk ℝ w hwne ∈ closure (projImage n Ωc) := by
        have hmem : (⟨w, hwne⟩ : {u : Fin n → ℝ // u ≠ 0}) ∈
            closure {u : {u : Fin n → ℝ // u ≠ 0} | u.1 ∈ Ωc} := by
          rw [mem_closure_iff] at hw ⊢
          intro o ho hwo
          rw [isOpen_induced_iff] at ho
          rcases ho with ⟨U, hU_open, rfl⟩
          rcases hw U hU_open hwo with ⟨u, huU, huΩ⟩
          have hune : u ≠ 0 := fun h => h0_not (h ▸ huΩ)
          exact ⟨⟨u, hune⟩, huU, huΩ⟩
        have himg := image_closure_subset_closure_image (Projectivization.continuous_mk' (K := ℝ))
          (Set.mem_image_of_mem _ hmem)
        refine closure_mono ?_ himg
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨u.1, hu, u.2, rfl⟩
      have hmk_hp : Projectivization.mk ℝ w hwne ∈ projHyperplane n φ₀ :=
        (projHyperplane_mk_iff φ₀ w hwne).mpr hzero
      exact Set.disjoint_left.mp hDisj hmk_cl hmk_hp
    have hv₀_ne : v₀ ≠ 0 := fun h => h0_not (h ▸ hv₀Ω)
    have hφ₀_v₀ : φ₀ v₀ ≠ 0 := hφ₀_nz v₀ (subset_closure hv₀Ω) hv₀_ne
    have hpos_dual : ∃ φ : StrongDual ℝ (Fin n → ℝ),
        ∀ w ∈ closure Ωc, w ≠ 0 → 0 < φ w := by
      have hconst_sign : ∀ w ∈ Ωc, (0 < φ₀ v₀ → 0 < φ₀ w) ∧ (φ₀ v₀ < 0 → φ₀ w < 0) := by
        intro w hw
        let g : ℝ → ℝ := fun t => φ₀ ((1 - t) • v₀ + t • w)
        have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
          refine (φ₀.continuous.comp ?_).continuousOn
          exact ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        have hg_nz : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ 0 := by
          intro t ht
          have hmem : (1 - t) • v₀ + t • w ∈ Ωc :=
            hConv hv₀Ω hw (by linarith [ht.2]) ht.1 (by ring)
          exact hφ₀_nz _ (subset_closure hmem) (fun h => h0_not (h ▸ hmem))
        have hg0 : g 0 = φ₀ v₀ := by simp [g]
        have hg1 : g 1 = φ₀ w := by simp [g]
        constructor
        · intro hpos
          by_contra hle
          push Not at hle
          have hlt : g 1 < 0 := lt_of_le_of_ne (hg1.symm ▸ hle) (hg_nz 1 ⟨zero_le_one, le_refl 1⟩)
          have h0_mem : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := ⟨hlt.le, hg0.symm ▸ hpos.le⟩
          rcases intermediate_value_Icc' zero_le_one hg_cont h0_mem with ⟨t, ht, hgt⟩
          exact hg_nz t ht hgt
        · intro hneg
          by_contra hge
          push Not at hge
          have hgt : 0 < g 1 := lt_of_le_of_ne (hg1.symm ▸ hge) (hg_nz 1 ⟨zero_le_one, le_refl 1⟩).symm
          have h0_mem : (0 : ℝ) ∈ Set.Icc (g 0) (g 1) := ⟨hg0.symm ▸ hneg.le, hgt.le⟩
          rcases intermediate_value_Icc zero_le_one hg_cont h0_mem with ⟨t, ht, hgt⟩
          exact hg_nz t ht hgt
      rcases lt_or_gt_of_ne hφ₀_v₀ with hneg | hpos
      · refine ⟨-φ₀, fun w hw hwne => ?_⟩
        have hle : φ₀ w ≤ 0 :=
          (isClosed_le φ₀.continuous continuous_const).closure_subset_iff.mpr
            (fun u hu => ((hconst_sign u hu).2 hneg).le) hw
        have hne : φ₀ w ≠ 0 := hφ₀_nz w hw hwne
        simp only [neg_apply, neg_pos]
        exact lt_of_le_of_ne hle hne
      · refine ⟨φ₀, fun w hw hwne => ?_⟩
        have hge : 0 ≤ φ₀ w :=
          (isClosed_le continuous_const φ₀.continuous).closure_subset_iff.mpr
            (fun u hu => ((hconst_sign u hu).1 hpos).le) hw
        exact lt_of_le_of_ne hge (hφ₀_nz w hw hwne).symm
    rcases hpos_dual with ⟨φ, hφ_pos⟩
    have hc_exists : ∃ c : ℝ, 0 < c ∧ ∀ w ∈ Ωc, c * ‖w‖ ≤ φ w := by
      let S : Set (Fin n → ℝ) := closure Ωc ∩ Metric.sphere 0 1
      have hS_comp : IsCompact S := (isCompact_sphere (0 : Fin n → ℝ) 1).inter_left isClosed_closure
      have hS_ne : S.Nonempty := by
        have hnv : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
        refine ⟨‖v₀‖⁻¹ • v₀, subset_closure (hCone ‖v₀‖⁻¹ (inv_pos.mpr hnv) v₀ hv₀Ω), ?_⟩
        simp [Metric.mem_sphere, norm_smul, hnv.ne']
      rcases hS_comp.exists_isMinOn hS_ne φ.continuous.continuousOn with ⟨w₀, hw₀S, hw₀_min⟩
      have hw₀_ne : w₀ ≠ 0 := by
        intro h0
        have := hw₀S.2
        simp [Metric.mem_sphere, h0] at this
      have hc_pos : 0 < φ w₀ := hφ_pos w₀ hw₀S.1 hw₀_ne
      refine ⟨φ w₀, hc_pos, fun w hw => ?_⟩
      have hw_ne : w ≠ 0 := fun h => h0_not (h ▸ hw)
      have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      have hmem : ‖w‖⁻¹ • w ∈ S :=
        ⟨subset_closure (hCone ‖w‖⁻¹ (inv_pos.mpr hwn) w hw),
          by simp [Metric.mem_sphere, norm_smul, hwn.ne']⟩
      have hmin : φ w₀ ≤ φ (‖w‖⁻¹ • w) := hw₀_min hmem
      rw [map_smul, smul_eq_mul] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin hwn.le
      have hsimp : ‖w‖⁻¹ * φ w * ‖w‖ = φ w := by field_simp [hwn.ne']
      linarith
    rcases hc_exists with ⟨c, hc_pos, hc_bound⟩
    have hr_exists : ∃ r : ℝ, 0 < r ∧ ∀ v ∈ K, ∀ u : Fin n → ℝ, ‖u‖ ≤ r → v + u ∈ Ωc := by
      rcases hK_comp.exists_thickening_subset_open hOpen hK_sub with ⟨δ, hδ, hthick⟩
      refine ⟨δ / 2, by positivity, fun v hv u hu => ?_⟩
      apply hthick
      rw [Metric.mem_thickening_iff]
      refine ⟨v, hv, ?_⟩
      rw [dist_eq_norm, add_sub_cancel_left]
      linarith
    rcases hr_exists with ⟨r, hr_pos, hr_ball⟩
    have hφ_norm_pos : 0 < ‖φ‖ := by
      by_contra hle
      push Not at hle
      have h0 : ‖φ‖ = 0 := le_antisymm hle (norm_nonneg φ)
      have hφ0 : φ = 0 := norm_eq_zero.mp h0
      have := hφ_pos v₀ (subset_closure hv₀Ω) hv₀_ne
      simp [hφ0] at this
    have hmat_bound : ∀ (m : ℕ) (v : Fin n → ℝ), v ∈ K → ∀ (i j : Fin n),
        |(γ m).1.1.val i j| ≤ (‖φ‖ / (c * r)) * ‖Matrix.mulVec (γ m).1.1.val v‖ := by
      intro m v hv i j
      let u : Fin n → ℝ := Pi.single j r
      have hu_norm : ‖u‖ ≤ r := by
        rw [pi_norm_le_iff_of_nonneg hr_pos.le]
        intro k
        by_cases hkj : k = j
        · subst hkj; simp [u, Real.norm_eq_abs, abs_of_pos hr_pos]
        · simp [u, Pi.single_eq_of_ne hkj, hr_pos.le]
      have hneg_norm : ‖-u‖ ≤ r := by simpa [norm_neg] using hu_norm
      have hvp : v + u ∈ Ωc := hr_ball v hv u hu_norm
      have hvm : v - u ∈ Ωc := by simpa [sub_eq_add_neg] using hr_ball v hv (-u) hneg_norm
      set A := (γ m).1.1.val
      have hAp : Matrix.mulVec A (v + u) ∈ Ωc := hInv (γ m).1 (γ m).2 (v + u) hvp
      have hAm : Matrix.mulVec A (v - u) ∈ Ωc := hInv (γ m).1 (γ m).2 (v - u) hvm
      have h1 : c * ‖Matrix.mulVec A (v + u)‖ ≤ φ (Matrix.mulVec A (v + u)) := hc_bound _ hAp
      have h2 : c * ‖Matrix.mulVec A (v - u)‖ ≤ φ (Matrix.mulVec A (v - u)) := hc_bound _ hAm
      have hdiff : Matrix.mulVec A (v + u) - Matrix.mulVec A (v - u) = (2 : ℝ) • Matrix.mulVec A u := by
        rw [Matrix.mulVec_add, Matrix.mulVec_sub]
        ext k
        simp [two_mul]
      have htri : 2 * ‖Matrix.mulVec A u‖ ≤ ‖Matrix.mulVec A (v + u)‖ + ‖Matrix.mulVec A (v - u)‖ := by
        have hnorm2 : 2 * ‖Matrix.mulVec A u‖ = ‖Matrix.mulVec A (v + u) - Matrix.mulVec A (v - u)‖ := by
          rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
        rw [hnorm2]
        exact norm_sub_le _ _
      have hlin : φ (Matrix.mulVec A (v + u)) + φ (Matrix.mulVec A (v - u)) =
          2 * φ (Matrix.mulVec A v) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_sub, map_add, map_sub]
        ring
      have hφ_le : φ (Matrix.mulVec A v) ≤ ‖φ‖ * ‖Matrix.mulVec A v‖ :=
        le_trans (le_abs_self _) (φ.le_opNorm _)
      have hAu_le : ‖Matrix.mulVec A u‖ ≤ (‖φ‖ / c) * ‖Matrix.mulVec A v‖ := by
        have hstep2 : c * ‖Matrix.mulVec A u‖ ≤ ‖φ‖ * ‖Matrix.mulVec A v‖ := by nlinarith
        rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]
        linarith
      have hcoord : r * |A i j| ≤ ‖Matrix.mulVec A u‖ := by
        have hle := norm_le_pi_norm (Matrix.mulVec A u) i
        have heval : Matrix.mulVec A u i = A i j * r := by
          simp only [Matrix.mulVec, dotProduct, u]
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        rw [heval, Real.norm_eq_abs, abs_mul, abs_of_pos hr_pos, mul_comm] at hle
        exact hle
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc_pos hr_pos)]
      have h1' : r * c * |A i j| ≤ c * ‖Matrix.mulVec A u‖ := by nlinarith
      have h2' : c * ‖Matrix.mulVec A u‖ ≤ ‖φ‖ * ‖Matrix.mulVec A v‖ := by
        have := (le_div_iff₀ hc_pos).mp (by simpa [div_mul_eq_mul_div] using hAu_le)
        linarith
      linarith
    set B : ℝ := max 1 ((‖φ‖ / (c * r)) * max 1 M)
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hfin : Set.Finite {m : ℕ | ∀ i j : Fin n, |(γ m).1.1.val i j| ≤ B} := by
      by_contra hinf
      have hinf' : {m : ℕ | ∀ i j : Fin n, |(γ m).1.1.val i j| ≤ B}.Infinite := hinf
      have hex_gt : ∀ N : ℕ, ∃ m > N, ∀ i j : Fin n, |(γ m).1.1.val i j| ≤ B := by
        intro N
        rcases hinf'.exists_gt N with ⟨m, hm, hgt⟩
        exact ⟨m, hgt, hm⟩
      let seq : ℕ → ℕ := Nat.rec (Classical.choose hinf'.nonempty)
        (fun _ prev => Classical.choose (hex_gt prev))
      have hseq_mem : ∀ k, ∀ i j : Fin n, |(γ (seq k)).1.1.val i j| ≤ B := by
        intro k
        cases k with
        | zero => exact Classical.choose_spec hinf'.nonempty
        | succ k => exact (Classical.choose_spec (hex_gt (seq k))).2
      have hseq_mono : StrictMono seq :=
        strictMono_nat_of_lt_succ fun k => (Classical.choose_spec (hex_gt (seq k))).1
      have hseq_inj : Function.Injective seq := hseq_mono.injective
      let mats : ℕ → (Fin n → Fin n → ℝ) := fun k => (γ (seq k)).1.1.val
      have hcomp_box : IsCompact {A : Fin n → Fin n → ℝ | ∀ i j, |A i j| ≤ B} := by
        have heq : {A : Fin n → Fin n → ℝ | ∀ i j, |A i j| ≤ B} =
            Metric.closedBall (0 : Fin n → Fin n → ℝ) B := by
          ext A
          simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
            pi_norm_le_iff_of_nonneg hB_pos.le, Real.norm_eq_abs]
        rw [heq]
        exact isCompact_closedBall 0 B
      rcases hcomp_box.tendsto_subseq hseq_mem with ⟨A_fn, _, ψ, hψ_mono, hψ_lim⟩
      let A : Matrix (Fin n) (Fin n) ℝ := A_fn
      let M : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k => (γ (seq (ψ k))).1.1.val
      have hM_lim : Filter.Tendsto M Filter.atTop (nhds A) := hψ_lim
      have hdet_lim : Filter.Tendsto (fun k => |Matrix.det (M k)|) Filter.atTop
          (nhds |Matrix.det A|) :=
        (continuous_abs.comp (continuous_id.matrix_det)).continuousAt.tendsto.comp hM_lim
      have hdet_one : ∀ k, |Matrix.det (M k)| = 1 := fun k => (γ (seq (ψ k))).1.2
      have hdetA : |Matrix.det A| = 1 :=
        tendsto_nhds_unique hdet_lim (by simpa [hdet_one] using tendsto_const_nhds)
      have hdetA_ne : Matrix.det A ≠ 0 := by
        intro h0; simp [h0] at hdetA
      have hinv_eq : ∀ k, ((γ (seq (ψ k))).1.1)⁻¹.val = (M k)⁻¹ := by
        intro k
        have hmul : M k * ((γ (seq (ψ k))).1.1)⁻¹.val = 1 := by
          change ((γ (seq (ψ k))).1.1 * ((γ (seq (ψ k))).1.1)⁻¹).val = 1
          simp
        have hdetk : IsUnit (Matrix.det (M k)) := by
          rw [isUnit_iff_ne_zero]
          intro h0
          have := hdet_one k
          simp [h0] at this
        calc ((γ (seq (ψ k))).1.1)⁻¹.val
            = 1 * ((γ (seq (ψ k))).1.1)⁻¹.val := (one_mul _).symm
          _ = ((M k)⁻¹ * M k) * ((γ (seq (ψ k))).1.1)⁻¹.val := by
              rw [Matrix.nonsing_inv_mul _ hdetk]
          _ = (M k)⁻¹ * (M k * ((γ (seq (ψ k))).1.1)⁻¹.val) :=
              Matrix.mul_assoc _ _ _
          _ = (M k)⁻¹ := by rw [hmul, mul_one]
      have hinv_cont : ContinuousAt (fun X : Matrix (Fin n) (Fin n) ℝ => X⁻¹) A := by
        have hdet_cont : ContinuousAt (fun X : Matrix (Fin n) (Fin n) ℝ => (Matrix.det X)⁻¹) A :=
          (continuous_id.matrix_det).continuousAt.inv₀ hdetA_ne
        have hadj_cont : ContinuousAt (fun X : Matrix (Fin n) (Fin n) ℝ => Matrix.adjugate X) A := by
          have hcont : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => Matrix.adjugate X) := by
            refine continuous_matrix fun i j => ?_
            simp only [Matrix.adjugate_apply]
            refine Continuous.matrix_det ?_
            refine continuous_matrix fun r s => ?_
            by_cases hr : r = j
            · subst hr; simp [Matrix.updateRow_apply]; exact continuous_const
            · simp [Matrix.updateRow_apply, hr]
              exact (continuous_apply s).comp (continuous_apply r)
          exact hcont.continuousAt
        have hsmul_cont : ContinuousAt (fun X : Matrix (Fin n) (Fin n) ℝ =>
            (Matrix.det X)⁻¹ • Matrix.adjugate X) A := hdet_cont.smul hadj_cont
        have h_eq : (fun X : Matrix (Fin n) (Fin n) ℝ => X⁻¹) =
            (fun X => (Matrix.det X)⁻¹ • Matrix.adjugate X) := by
          funext X
          rw [Matrix.inv_def, Ring.inverse_eq_inv']
        rw [h_eq]
        exact hsmul_cont
      have hMinv_lim : Filter.Tendsto (fun k => (M k)⁻¹) Filter.atTop (nhds A⁻¹) :=
        hinv_cont.tendsto.comp hM_lim
      have hM_shift : Filter.Tendsto (fun k => M (k + 1)) Filter.atTop (nhds A) :=
        hM_lim.comp (Filter.tendsto_add_atTop_nat 1)
      have hMinv_shift : Filter.Tendsto (fun k => (M (k + 1))⁻¹) Filter.atTop (nhds A⁻¹) :=
        hMinv_lim.comp (Filter.tendsto_add_atTop_nat 1)
      have hA_inv_mul : A⁻¹ * A = 1 :=
        Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdetA_ne)
      have hGL_quot_lim : Filter.Tendsto
          (fun k => ((γ (seq (ψ k))).1.1)⁻¹ * (γ (seq (ψ (k + 1)))).1.1) Filter.atTop (nhds 1) := by
        rw [Units.isInducing_embedProduct.tendsto_nhds_iff, Prod.tendsto_iff]
        constructor
        · have heq : (fun k => (((γ (seq (ψ k))).1.1)⁻¹ * (γ (seq (ψ (k + 1)))).1.1).val) =
              (fun k => (M k)⁻¹ * M (k + 1)) := by
            funext k
            change ((γ (seq (ψ k))).1.1)⁻¹.val * (γ (seq (ψ (k + 1)))).1.1.val = _
            rw [hinv_eq k]
          change Filter.Tendsto (fun k => (((γ (seq (ψ k))).1.1)⁻¹ * (γ (seq (ψ (k + 1)))).1.1).val)
            Filter.atTop (nhds 1)
          rw [heq, ← hA_inv_mul]
          exact hMinv_lim.mul hM_shift
        · have heq : (fun k =>
              ((((γ (seq (ψ k))).1.1)⁻¹ * (γ (seq (ψ (k + 1)))).1.1)⁻¹).val) =
              (fun k => (M (k + 1))⁻¹ * M k) := by
            funext k
            rw [mul_inv_rev, inv_inv]
            change ((γ (seq (ψ (k + 1)))).1.1)⁻¹.val * (γ (seq (ψ k))).1.1.val = _
            rw [hinv_eq (k + 1)]
          have h2 : Filter.Tendsto
              (fun k => ((((γ (seq (ψ k))).1.1)⁻¹ * (γ (seq (ψ (k + 1)))).1.1)⁻¹).val)
              Filter.atTop (nhds 1) := by
            rw [heq, ← hA_inv_mul]
            exact hMinv_shift.mul hM_lim
          have h2_op : Filter.Tendsto
              (fun k => MulOpposite.op ((((γ (seq (ψ k))).1.1)⁻¹ * (γ (seq (ψ (k + 1)))).1.1)⁻¹).val)
              Filter.atTop (nhds (MulOpposite.op (1 : Matrix (Fin n) (Fin n) ℝ))) :=
            (MulOpposite.continuous_op.tendsto (1 : Matrix (Fin n) (Fin n) ℝ)).comp h2
          exact h2_op
      have hΓ_lim : Filter.Tendsto
          (fun k => (γ (seq (ψ k)))⁻¹ * γ (seq (ψ (k + 1)))) Filter.atTop (nhds (1 : Γ)) := by
        rw [tendsto_subtype_rng, tendsto_subtype_rng]
        exact hGL_quot_lim
      have hopen1 : IsOpen ({(1 : Γ)} : Set Γ) := isOpen_discrete _
      have hev := (tendsto_nhds.mp hΓ_lim) {(1 : Γ)} hopen1 (Set.mem_singleton 1)
      rcases Filter.eventually_atTop.mp hev with ⟨k, hk⟩
      have heq1 : (γ (seq (ψ k)))⁻¹ * γ (seq (ψ (k + 1))) = 1 := hk k (le_refl k)
      have heqγ : γ (seq (ψ k)) = γ (seq (ψ (k + 1))) := inv_mul_eq_one.mp heq1
      have heq_idx : k = k + 1 := hψ_mono.injective (hseq_inj (hInj heqγ))
      omega
    rcases hfin.bddAbove with ⟨N₀, hN₀⟩
    refine ⟨N₀ + 1, fun m hm v hv => ?_⟩
    have hnot : ¬ (∀ i j : Fin n, |(γ m).1.1.val i j| ≤ B) := by
      intro hall
      have hle : m ≤ N₀ := hN₀ hall
      omega
    push Not at hnot
    rcases hnot with ⟨i, j, hij⟩
    have hmb := hmat_bound m v hv i j
    have hcoef_pos : 0 < ‖φ‖ / (c * r) := by positivity
    have hB_ge : (‖φ‖ / (c * r)) * M ≤ B := by
      calc (‖φ‖ / (c * r)) * M ≤ (‖φ‖ / (c * r)) * max 1 M :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) hcoef_pos.le
        _ ≤ B := le_max_right _ _
    have hlt : (‖φ‖ / (c * r)) * M < (‖φ‖ / (c * r)) * ‖Matrix.mulVec (γ m).1.1.val v‖ :=
      lt_of_le_of_lt hB_ge (lt_of_lt_of_le hij hmb)
    exact le_of_lt (lt_of_mul_lt_mul_left hlt hcoef_pos.le)
  refine ⟨fun v hv _ => ?_, hMain⟩
  rw [Filter.tendsto_atTop_atTop]
  intro M
  rcases hMain {v} isCompact_singleton (Set.singleton_subset_iff.mpr hv) M with ⟨N, hN⟩
  exact ⟨N, fun m hm => hN m hm v (Set.mem_singleton v)⟩

theorem prove_claim_2 : claim_2 := by
  intro n _ Ω hOpen _ hBdd hDiam x hx y hy
  refine hilbertDistVec_lipschitz hBdd ?_ (le_refl _) hDiam hx hy
  intro u hu v hv _
  constructor
  · have hcont : Continuous (fun s : ℝ => u - s • (v - u)) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have h0 : (0 : ℝ) ∈ (fun s : ℝ => u - s • (v - u)) ⁻¹' Ω := by simpa using hu
    rcases Metric.isOpen_iff.mp (hOpen.preimage hcont) 0 h0 with ⟨ε, hε, hball⟩
    refine ⟨ε / 2, by positivity, hball ?_⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  · have hcont : Continuous (fun s : ℝ => u + s • (v - u)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h1 : (1 : ℝ) ∈ (fun s : ℝ => u + s • (v - u)) ⁻¹' Ω := by simpa using hv
    rcases Metric.isOpen_iff.mp (hOpen.preimage hcont) 1 h1 with ⟨ε, hε, hball⟩
    refine ⟨1 + ε / 2, by linarith, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have : 1 + ε / 2 - 1 = ε / 2 := by ring
    rw [this, abs_of_pos (by positivity)]
    linarith

theorem prove_claim_3 : claim_3 := by
  intro n _ Ω hOpen hΩ x y z hx hy hz hxz hd0
  set φ : StrongDual ℝ (Fin n → ℝ) := Classical.choose hΩ
  have hspec := Classical.choose_spec hΩ
  have hDisj : Disjoint (closure Ω) (projHyperplane n φ) := hspec.2.1
  let liftPt : ℙ ℝ (Fin n → ℝ) → (Fin n → ℝ) := fun p => (φ p.rep)⁻¹ • p.rep
  have hlift_nz : ∀ p ∈ closure Ω, φ p.rep ≠ 0 :=
    fun p hp h0 => Set.disjoint_left.mp hDisj hp h0
  have hlift_mem : ∀ p ∈ Ω, liftPt p ∈ affineLift n φ Ω := by
    intro p hp
    have hnz : φ p.rep ≠ 0 := hlift_nz p (subset_closure hp)
    have hne : liftPt p ≠ 0 := smul_ne_zero (inv_ne_zero hnz) p.rep_ne_zero
    refine ⟨by simp [liftPt, map_smul, smul_eq_mul, inv_mul_cancel₀ hnz], hne, ?_⟩
    rw [mk_smul_rep p (inv_ne_zero hnz) hne]
    exact hp
  have hU_open : IsOpen (projHyperplane n φ)ᶜ := by
    rw [← Projectivization.isQuotientMap_mk'.isOpen_preimage]
    have hpre : Projectivization.mk' ℝ ⁻¹' (projHyperplane n φ)ᶜ =
        {v : {w : Fin n → ℝ // w ≠ 0} | φ v.1 ≠ 0} := by
      ext v
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq]
      exact (projHyperplane_mk_iff φ v.1 v.2).not
    rw [hpre]
    exact isOpen_ne_fun (φ.continuous.comp continuous_subtype_val) continuous_const
  have hlift_cont : ContinuousOn liftPt (projHyperplane n φ)ᶜ := by
    refine continuousOn_of_open_quotient hU_open ?_
    have heq : Set.EqOn (liftPt ∘ Projectivization.mk' ℝ)
        (fun v : {w : Fin n → ℝ // w ≠ 0} => (φ v.1)⁻¹ • v.1)
        (Projectivization.mk' ℝ ⁻¹' (projHyperplane n φ)ᶜ) := by
      intro v hv
      have hφv : φ v.1 ≠ 0 := fun h0 => hv ((projHyperplane_mk_iff φ v.1 v.2).mpr h0)
      rcases rep_mk_eq_smul v.1 v.2 with ⟨c, hc, hrep⟩
      change (φ (Projectivization.mk ℝ v.1 v.2).rep)⁻¹ • (Projectivization.mk ℝ v.1 v.2).rep = _
      rw [hrep, map_smul, smul_eq_mul, mul_inv, smul_smul]
      congr 1
      field_simp [hc, hφv]
    refine ContinuousOn.congr ?_ heq
    have hinv_cont : ContinuousOn (fun v : {w : Fin n → ℝ // w ≠ 0} => (φ v.1)⁻¹)
        (Projectivization.mk' ℝ ⁻¹' (projHyperplane n φ)ᶜ) :=
      ContinuousOn.inv₀ (φ.continuous.comp continuous_subtype_val).continuousOn fun v hv h0 =>
        hv ((projHyperplane_mk_iff φ v.1 v.2).mpr h0)
    exact hinv_cont.smul continuous_subtype_val.continuousOn
  haveI : CompactSpace (ℙ ℝ (Fin n → ℝ)) := proj_compact_of_proper
  have hcl_comp : IsCompact (closure Ω) := isClosed_closure.isCompact
  have hAff_bdd : Bornology.IsBounded (affineLift n φ Ω) := by
    have hsub : affineLift n φ Ω ⊆ liftPt '' closure Ω := by
      rintro v ⟨hφv, hvne, hmk⟩
      refine ⟨Projectivization.mk ℝ v hvne, subset_closure hmk, ?_⟩
      rcases rep_mk_eq_smul v hvne with ⟨c, hc, hrep⟩
      change (φ (Projectivization.mk ℝ v hvne).rep)⁻¹ • (Projectivization.mk ℝ v hvne).rep = v
      rw [hrep, map_smul, hφv, smul_eq_mul, mul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hcomp_img : IsCompact (liftPt '' closure Ω) :=
      hcl_comp.image_of_continuousOn (hlift_cont.mono hDisj.subset_compl_right)
    exact hcomp_img.isBounded.subset hsub
  set R : ℝ := Metric.diam (affineLift n φ Ω) + 1
  have hR_pos : 0 < R := by
    have : 0 ≤ Metric.diam (affineLift n φ Ω) := Metric.diam_nonneg
    linarith
  have hLine_open : ∀ u ∈ affineLift n φ Ω, ∀ v ∈ affineLift n φ Ω, u ≠ v →
      (∃ s : ℝ, 0 < s ∧ u - s • (v - u) ∈ affineLift n φ Ω) ∧
      (∃ s : ℝ, 1 < s ∧ u + s • (v - u) ∈ affineLift n φ Ω) := by
    intro u hu v hv _
    have hφ_sub : ∀ s : ℝ, φ (u - s • (v - u)) = 1 := by
      intro s; rw [map_sub, map_smul, map_sub, hu.1, hv.1]; ring
    have hφ_add : ∀ s : ℝ, φ (u + s • (v - u)) = 1 := by
      intro s; rw [map_add, map_smul, map_sub, hu.1, hv.1]; ring
    constructor
    · have hnz : ∀ s : ℝ, u - s • (v - u) ≠ 0 := by
        intro s h0; have := hφ_sub s; simp [h0] at this
      have hcont : Continuous (fun s : ℝ => Projectivization.mk ℝ (u - s • (v - u)) (hnz s)) :=
        Projectivization.continuous_mk
          (continuous_const.sub (continuous_id.smul continuous_const)) hnz
      have h0 : (0 : ℝ) ∈ (fun s => Projectivization.mk ℝ (u - s • (v - u)) (hnz s)) ⁻¹' Ω := by
        simpa using hu.2.2
      rcases Metric.isOpen_iff.mp (hOpen.preimage hcont) 0 h0 with ⟨ε, hε, hball⟩
      refine ⟨ε / 2, by positivity, hφ_sub _, hnz _, hball ?_⟩
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    · have hnz : ∀ s : ℝ, u + s • (v - u) ≠ 0 := by
        intro s h0; have := hφ_add s; simp [h0] at this
      have hcont : Continuous (fun s : ℝ => Projectivization.mk ℝ (u + s • (v - u)) (hnz s)) :=
        Projectivization.continuous_mk
          (continuous_const.add (continuous_id.smul continuous_const)) hnz
      have h1 : (1 : ℝ) ∈ (fun s => Projectivization.mk ℝ (u + s • (v - u)) (hnz s)) ⁻¹' Ω := by
        have : u + (1 : ℝ) • (v - u) = v := by simp
        simpa [this] using hv.2.2
      rcases Metric.isOpen_iff.mp (hOpen.preimage hcont) 1 h1 with ⟨ε, hε, hball⟩
      refine ⟨1 + ε / 2, by linarith, hφ_add _, hnz _, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq]
      have : 1 + ε / 2 - 1 = ε / 2 := by ring
      rw [this, abs_of_pos (by positivity)]
      linarith
  have hdist_le : ∀ m, dist (liftPt (x m)) (liftPt (y m)) ≤
      (R / 2) * hilbertDistPP Ω hΩ (x m) (y m) := by
    intro m
    exact hilbertDistVec_lipschitz hAff_bdd hLine_open (by linarith : Metric.diam _ ≤ R) hR_pos
      (hlift_mem (x m) (hx m)) (hlift_mem (y m) (hy m))
  have hdist_zero : Filter.Tendsto (fun m => dist (liftPt (x m)) (liftPt (y m)))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) hdist_le ?_
    simpa using hd0.const_mul (R / 2)
  have hz_cl : z ∈ closure Ω := hz.1
  have hz_compl : z ∈ (projHyperplane n φ)ᶜ := hDisj.subset_compl_right hz_cl
  have hlift_x : Filter.Tendsto (fun m => liftPt (x m)) Filter.atTop (nhds (liftPt z)) :=
    (hlift_cont.continuousAt (hU_open.mem_nhds hz_compl)).tendsto.comp hxz
  have hlift_y : Filter.Tendsto (fun m => liftPt (y m)) Filter.atTop (nhds (liftPt z)) := by
    rw [Metric.tendsto_nhds] at hlift_x hdist_zero ⊢
    intro ε hε
    filter_upwards [hlift_x (ε / 2) (by positivity), hdist_zero (ε / 2) (by positivity)] with m h1 h2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h2
    calc dist (liftPt (y m)) (liftPt z)
        ≤ dist (liftPt (y m)) (liftPt (x m)) + dist (liftPt (x m)) (liftPt z) := dist_triangle _ _ _
      _ = dist (liftPt (x m)) (liftPt (y m)) + dist (liftPt (x m)) (liftPt z) := by rw [dist_comm]
      _ < ε / 2 + ε / 2 := add_lt_add h2 h1
      _ = ε := add_halves ε
  have hz_lift_ne : liftPt z ≠ 0 := smul_ne_zero (inv_ne_zero (hlift_nz z hz_cl)) z.rep_ne_zero
  have hy_lift_ne : ∀ m, liftPt (y m) ≠ 0 := fun m =>
    smul_ne_zero (inv_ne_zero (hlift_nz (y m) (subset_closure (hy m)))) (y m).rep_ne_zero
  have hmk_y : ∀ m, Projectivization.mk ℝ (liftPt (y m)) (hy_lift_ne m) = y m := fun m =>
    mk_smul_rep (y m) (inv_ne_zero (hlift_nz (y m) (subset_closure (hy m)))) (hy_lift_ne m)
  have hmk_z : Projectivization.mk ℝ (liftPt z) hz_lift_ne = z :=
    mk_smul_rep z (inv_ne_zero (hlift_nz z hz_cl)) hz_lift_ne
  have hsub_y : Filter.Tendsto
      (fun m => (⟨liftPt (y m), hy_lift_ne m⟩ : {v : Fin n → ℝ // v ≠ 0}))
      Filter.atTop (nhds ⟨liftPt z, hz_lift_ne⟩) := by
    rw [tendsto_subtype_rng]
    exact hlift_y
  have hfinal := ((Projectivization.continuous_mk' (K := ℝ)).tendsto ⟨liftPt z, hz_lift_ne⟩).comp hsub_y
  have hfun_eq : (Projectivization.mk' ℝ ∘ fun m => (⟨liftPt (y m), hy_lift_ne m⟩ :
      {v : Fin n → ℝ // v ≠ 0})) = y := by
    funext m
    exact hmk_y m
  rw [hfun_eq] at hfinal
  simpa [hmk_z] using hfinal

theorem prove_claim_4 : claim_4 := by
  intro n _ Γ _ C _ hInv hProp hCocomp
  classical
  haveI : T2Space (ℙ ℝ (Fin n → ℝ)) := proj_t2 n
  haveI : FirstCountableTopology (ℙ ℝ (Fin n → ℝ)) := proj_firstCountable n
  rcases hCocomp with ⟨D, hD_comp, hD_sub, hC_eq⟩
  rw [← closure_subset_iff_isClosed]
  intro z hz
  refine ⟨closure_mono Set.sdiff_subset hz |> fun h => by rwa [closure_closure] at h, ?_⟩
  intro hzC
  rcases Filter.exists_antitone_basis (nhds z) with ⟨U, hU_basis, hU_anti⟩
  have hstep : ∀ (m : ℕ) (F : Finset Γ),
      ∃ y ∈ U m ∩ C, ∃ g : Γ, pglAct n g.1 y ∈ D ∧ g ∉ F := by
    intro m F
    have hUm_nhds : U m ∈ nhds z := hU_basis.mem_of_mem trivial
    rcases mem_nhds_iff.mp hUm_nhds with ⟨V, hVU, hV_open, hzV⟩
    rcases mem_closure_iff.mp hz V hV_open hzV with ⟨z_m, hz_mV, hz_m_cl, hz_m_nC⟩
    by_contra hno
    push Not at hno
    let S_F : Set (ℙ ℝ (Fin n → ℝ)) := ⋃ g ∈ F, pglAct n g.1 ⁻¹' D
    have hSF_closed : IsClosed S_F :=
      isClosed_biUnion_finset fun g _ => hD_comp.isClosed.preimage (pglAct_continuous n g.1)
    have hSF_sub : S_F ⊆ C := by
      intro x hx
      simp only [S_F, Set.mem_iUnion, Set.mem_preimage] at hx
      rcases hx with ⟨g, _, hgx⟩
      have h1 : pglAct n g.1⁻¹ (pglAct n g.1 x) ∈ C :=
        hInv g.1⁻¹ (Γ.inv_mem g.2) _ (hD_sub hgx)
      simpa [← pglAct_mul, inv_mul_cancel, pglAct_one] using h1
    have hVC_sub : V ∩ C ⊆ S_F := by
      rintro y ⟨hyV, hyC⟩
      have hyU : y ∈ U m ∩ C := ⟨hVU hyV, hyC⟩
      rw [hC_eq] at hyC
      rcases Set.mem_iUnion.mp hyC with ⟨g, d, hdD, hgd⟩
      have hact : pglAct n g.1⁻¹ y ∈ D := by
        rw [← hgd, ← pglAct_mul, inv_mul_cancel, pglAct_one]
        exact hdD
      have hmemF : (g⁻¹ : Γ) ∈ F := hno y hyU g⁻¹ hact
      exact Set.mem_iUnion₂.mpr ⟨g⁻¹, hmemF, hact⟩
    have hzm_cl_VC : z_m ∈ closure (V ∩ C) := by
      rw [mem_closure_iff]
      intro W hW_open hzmW
      rcases mem_closure_iff.mp hz_m_cl (W ∩ V) (hW_open.inter hV_open) ⟨hzmW, hz_mV⟩ with
        ⟨y, ⟨hyW, hyV⟩, hyC⟩
      exact ⟨y, hyW, hyV, hyC⟩
    exact hz_m_nC (hSF_sub (hSF_closed.closure_subset_iff.mpr hVC_sub hzm_cl_VC))
  let nextPair : ℕ → List (ℙ ℝ (Fin n → ℝ) × Γ) → (ℙ ℝ (Fin n → ℝ) × Γ) := fun m prev =>
    let F : Finset Γ := (prev.map Prod.snd).toFinset
    let y := Classical.choose (hstep m F)
    let g := Classical.choose (Classical.choose_spec (hstep m F)).2
    (y, g)
  let buildList : ℕ → List (ℙ ℝ (Fin n → ℝ) × Γ) :=
    Nat.rec [] (fun m prev => prev ++ [nextPair m prev])
  have hbuild_len : ∀ m, (buildList m).length = m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => simp [buildList, ih]
  let yg : ℕ → (ℙ ℝ (Fin n → ℝ) × Γ) := fun m => nextPair m (buildList m)
  have hbuild_mem_eq : ∀ m k, k < m → (buildList m)[k]? = some (yg k) := by
    intro m
    induction m with
    | zero => intro k hk; omega
    | succ m ih =>
      intro k hk
      change (buildList m ++ [yg m])[k]? = some (yg k)
      by_cases hkm : k < m
      · rw [List.getElem?_append_left (by rw [hbuild_len]; exact hkm)]
        exact ih k hkm
      · have hkeq : k = m := by omega
        subst hkeq
        rw [List.getElem?_append_right (by rw [hbuild_len])]
        simp [hbuild_len]
  have hyg_mem : ∀ m, (yg m).1 ∈ U m ∩ C := fun m =>
    (Classical.choose_spec (hstep m ((buildList m).map Prod.snd).toFinset)).1
  have hyg_D : ∀ m, pglAct n (yg m).2.1 (yg m).1 ∈ D := fun m =>
    (Classical.choose_spec (Classical.choose_spec (hstep m ((buildList m).map Prod.snd).toFinset)).2).1
  have hyg_fresh : ∀ m, (yg m).2 ∉ ((buildList m).map Prod.snd).toFinset := fun m =>
    (Classical.choose_spec (Classical.choose_spec (hstep m ((buildList m).map Prod.snd).toFinset)).2).2
  have hyg_inj : Function.Injective (fun m => (yg m).2) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply hyg_fresh j
      rw [List.mem_toFinset, List.mem_map]
      refine ⟨yg i, ?_, hij⟩
      exact List.mem_of_getElem? (hbuild_mem_eq j i hlt)
    · apply hyg_fresh i
      rw [List.mem_toFinset, List.mem_map]
      refine ⟨yg j, ?_, hij.symm⟩
      exact List.mem_of_getElem? (hbuild_mem_eq i j hgt)
  have htend : Filter.Tendsto (fun m => (yg m).1) Filter.atTop (nhds z) := by
    rw [hU_basis.tendsto_right_iff]
    intro m _
    rw [Filter.eventually_atTop]
    exact ⟨m, fun k hk => hU_anti hk (hyg_mem k).1⟩
  let K : Set (ℙ ℝ (Fin n → ℝ)) := insert z (Set.range (fun m => (yg m).1)) ∪ D
  have hK_comp : IsCompact K := (htend.isCompact_insert_range).union hD_comp
  have hK_sub : K ⊆ C := by
    refine Set.union_subset ?_ hD_sub
    refine Set.insert_subset hzC ?_
    rintro _ ⟨m, rfl⟩
    exact (hyg_mem m).2
  have hfin := hProp K hK_comp hK_sub
  have hsub_inf : Set.range (fun m => (yg m).2) ⊆
      {g : Γ | (K ∩ pglAct n g.1 '' K).Nonempty} := by
    rintro _ ⟨m, rfl⟩
    refine ⟨pglAct n (yg m).2.1 (yg m).1, Or.inr (hyg_D m),
      (yg m).1, Or.inl (Or.inr ⟨m, rfl⟩), rfl⟩
  exact Set.infinite_range_of_injective hyg_inj (hfin.subset hsub_inf)

theorem prove_claim_5 : claim_5 := by
  intro n _
  constructor
  · intro L φ ψ hL_closed hL_conn hφ hψ _ hDisjφ hDisjψ
    have hU_open : IsOpen (projHyperplane n ψ)ᶜ := by
      rw [← Projectivization.isQuotientMap_mk'.isOpen_preimage]
      have hpre : Projectivization.mk' ℝ ⁻¹' (projHyperplane n ψ)ᶜ =
          {v : {w : Fin n → ℝ // w ≠ 0} | ψ v.1 ≠ 0} := by
        ext v
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq]
        exact (projHyperplane_mk_iff ψ v.1 v.2).not
      rw [hpre]
      exact isOpen_ne_fun (ψ.continuous.comp continuous_subtype_val) continuous_const
    have hratio_cont : ContinuousOn (fun x : ℙ ℝ (Fin n → ℝ) => φ x.rep / ψ x.rep) L := by
      refine ContinuousOn.mono ?_ hDisjψ.subset_compl_right
      refine continuousOn_of_open_quotient hU_open ?_
      have heq : Set.EqOn ((fun x : ℙ ℝ (Fin n → ℝ) => φ x.rep / ψ x.rep) ∘ Projectivization.mk' ℝ)
          (fun v : {w : Fin n → ℝ // w ≠ 0} => φ v.1 / ψ v.1)
          (Projectivization.mk' ℝ ⁻¹' (projHyperplane n ψ)ᶜ) := by
        intro v _
        rcases rep_mk_eq_smul v.1 v.2 with ⟨c, hc, hrep⟩
        change φ (Projectivization.mk ℝ v.1 v.2).rep / ψ (Projectivization.mk ℝ v.1 v.2).rep = _
        rw [hrep, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        exact mul_div_mul_left _ _ hc
      refine ContinuousOn.congr ?_ heq
      refine ContinuousOn.div
        (φ.continuous.comp continuous_subtype_val).continuousOn
        (ψ.continuous.comp continuous_subtype_val).continuousOn fun v hv h0 => ?_
      exact hv ((projHyperplane_mk_iff ψ v.1 v.2).mpr h0)
    have hratio_nz : ∀ x ∈ L, φ x.rep / ψ x.rep ≠ 0 := fun x hx =>
      div_ne_zero (fun h0 => Set.disjoint_left.mp hDisjφ hx h0)
        (fun h0 => Set.disjoint_left.mp hDisjψ hx h0)
    have hsign : (∀ x ∈ L, 0 < φ x.rep / ψ x.rep) ∨ (∀ x ∈ L, φ x.rep / ψ x.rep < 0) := by
      have himg_conn : IsConnected ((fun x : ℙ ℝ (Fin n → ℝ) => φ x.rep / ψ x.rep) '' L) :=
        hL_conn.image _ hratio_cont
      rcases hL_conn.nonempty with ⟨x₀, hx₀⟩
      rcases lt_or_gt_of_ne (hratio_nz x₀ hx₀) with hneg | hpos
      · right
        intro x hx
        by_contra hge
        push Not at hge
        have hgt : 0 < φ x.rep / ψ x.rep := lt_of_le_of_ne hge (hratio_nz x hx).symm
        have h0_mem : (0 : ℝ) ∈ Set.Icc (φ x₀.rep / ψ x₀.rep) (φ x.rep / ψ x.rep) :=
          ⟨hneg.le, hgt.le⟩
        have h0_img : (0 : ℝ) ∈ (fun x : ℙ ℝ (Fin n → ℝ) => φ x.rep / ψ x.rep) '' L :=
          himg_conn.isPreconnected.Icc_subset ⟨x₀, hx₀, rfl⟩ ⟨x, hx, rfl⟩ h0_mem
        rcases h0_img with ⟨y, hyL, hy0⟩
        exact hratio_nz y hyL hy0
      · left
        intro x hx
        by_contra hle
        push Not at hle
        have hlt : φ x.rep / ψ x.rep < 0 := lt_of_le_of_ne hle (hratio_nz x hx)
        have h0_mem : (0 : ℝ) ∈ Set.Icc (φ x.rep / ψ x.rep) (φ x₀.rep / ψ x₀.rep) :=
          ⟨hlt.le, hpos.le⟩
        have h0_img : (0 : ℝ) ∈ (fun x : ℙ ℝ (Fin n → ℝ) => φ x.rep / ψ x.rep) '' L :=
          himg_conn.isPreconnected.Icc_subset ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩ h0_mem
        rcases h0_img with ⟨y, hyL, hy0⟩
        exact hratio_nz y hyL hy0
    have hone_dir : ∀ (α β : StrongDual ℝ (Fin n → ℝ)),
        (∀ x ∈ L, 0 < α x.rep / β x.rep) →
        affineConvexHull n α L ⊆ affineConvexHull n β L := by
      intro α β hpos
      rintro p ⟨v, hv_hull, hv_ne, rfl⟩
      rw [convexHull_eq] at hv_hull
      rcases hv_hull with ⟨ι, t, w, z, hw0, hw1, hz_mem, rfl⟩
      have hβz_pos : ∀ i ∈ t, 0 < β (z i) := by
        intro i hi
        rcases hz_mem i hi with ⟨hαz, hzne, hmkL⟩
        have hp := hpos _ hmkL
        rcases rep_mk_eq_smul (z i) hzne with ⟨c, hc, hrep⟩
        rw [hrep, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          mul_div_mul_left _ _ hc, hαz, one_div, inv_pos] at hp
        exact hp
      set S : ℝ := ∑ i ∈ t, w i * β (z i)
      have hS_pos : 0 < S := by
        have hex : ∃ i ∈ t, 0 < w i := by
          by_contra hall
          push Not at hall
          have hsum0 : ∑ i ∈ t, w i ≤ 0 := Finset.sum_nonpos hall
          linarith
        rcases hex with ⟨i₀, hi₀, hwi₀⟩
        exact Finset.sum_pos' (fun i hi => mul_nonneg (hw0 i hi) (hβz_pos i hi).le)
          ⟨i₀, hi₀, mul_pos hwi₀ (hβz_pos i₀ hi₀)⟩
      let w' : ι → ℝ := fun i => (w i * β (z i)) / S
      let z' : ι → (Fin n → ℝ) := fun i => (β (z i))⁻¹ • z i
      have hw'1 : ∑ i ∈ t, w' i = 1 := by
        dsimp [w']
        rw [← Finset.sum_div, div_self hS_pos.ne']
      have hv'_eq : S⁻¹ • (t.centerMass w z) = t.centerMass w' z' := by
        rw [t.centerMass_eq_of_sum_1 z hw1, t.centerMass_eq_of_sum_1 z' hw'1, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        dsimp [w', z']
        rw [smul_smul, smul_smul]
        congr 1
        have hβne : β (z i) ≠ 0 := (hβz_pos i hi).ne'
        field_simp [hS_pos.ne', hβne]
      have hv'_ne : S⁻¹ • t.centerMass w z ≠ 0 := smul_ne_zero (inv_ne_zero hS_pos.ne') hv_ne
      refine ⟨S⁻¹ • t.centerMass w z, ?_, hv'_ne, ?_⟩
      · rw [hv'_eq, convexHull_eq]
        refine ⟨ι, t, w', z', fun i hi => div_nonneg (mul_nonneg (hw0 i hi) (hβz_pos i hi).le) hS_pos.le,
          hw'1, fun i hi => ?_, rfl⟩
        rcases hz_mem i hi with ⟨_, hzne, hmkL⟩
        have hβne : β (z i) ≠ 0 := (hβz_pos i hi).ne'
        have hz'ne : z' i ≠ 0 := smul_ne_zero (inv_ne_zero hβne) hzne
        refine ⟨by simp [z', map_smul, smul_eq_mul, inv_mul_cancel₀ hβne], hz'ne, ?_⟩
        rw [show Projectivization.mk ℝ (z' i) hz'ne = Projectivization.mk ℝ (z i) hzne from
          mk_smul_eq (z i) hzne (inv_ne_zero hβne) hz'ne]
        exact hmkL
      · exact mk_smul_eq (t.centerMass w z) hv_ne (inv_ne_zero hS_pos.ne') hv'_ne
    have hneg_hull : ∀ α : StrongDual ℝ (Fin n → ℝ),
        affineConvexHull n (-α) L = affineConvexHull n α L := by
      intro α
      have hlift_neg : affineLift n (-α) L = (fun v => -v) '' affineLift n α L := by
        ext v
        simp only [affineLift, Set.mem_ofPred_eq, neg_apply, Set.mem_image]
        constructor
        · rintro ⟨hα, hvne, hmk⟩
          have hneg_eq : (-1 : ℝ) • v = -v := neg_one_smul ℝ v
          refine ⟨-v, ⟨by rw [map_neg]; linarith, neg_ne_zero.mpr hvne, ?_⟩, neg_neg v⟩
          have heq : Projectivization.mk ℝ (-v) (neg_ne_zero.mpr hvne) =
              Projectivization.mk ℝ v hvne := by
            rw [Projectivization.mk_eq_mk_iff]
            exact ⟨-1, by simp⟩
          rwa [heq]
        · rintro ⟨w, ⟨hα, hwne, hmk⟩, rfl⟩
          refine ⟨by rw [map_neg]; linarith, neg_ne_zero.mpr hwne, ?_⟩
          have heq : Projectivization.mk ℝ (-w) (neg_ne_zero.mpr hwne) =
              Projectivization.mk ℝ w hwne := by
            rw [Projectivization.mk_eq_mk_iff]
            exact ⟨-1, by simp⟩
          rwa [heq]
      have hconv_neg : convexHull ℝ (affineLift n (-α) L) =
          (fun v : Fin n → ℝ => -v) '' convexHull ℝ (affineLift n α L) := by
        rw [hlift_neg]
        exact (((-LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).image_convexHull _)).symm
      ext p
      simp only [affineConvexHull, projImage, hconv_neg, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨v, ⟨w, hw, rfl⟩, hvne, rfl⟩
        have hwne : w ≠ 0 := neg_ne_zero.mp hvne
        refine ⟨w, hw, hwne, ?_⟩
        rw [Projectivization.mk_eq_mk_iff]
        exact ⟨-1, by simp⟩
      · rintro ⟨w, hw, hwne, rfl⟩
        refine ⟨-w, ⟨w, hw, rfl⟩, neg_ne_zero.mpr hwne, ?_⟩
        rw [Projectivization.mk_eq_mk_iff]
        exact ⟨-1, by simp⟩
    rcases hsign with hpos | hneg
    · exact Set.Subset.antisymm (hone_dir φ ψ hpos)
        (hone_dir ψ φ fun x hx => by
          have := hpos x hx
          simpa [inv_div] using inv_pos.mpr this)
    · rw [← hneg_hull ψ]
      have hpos' : ∀ x ∈ L, 0 < φ x.rep / (-ψ) x.rep := by
        intro x hx
        have := hneg x hx
        simp only [neg_apply, div_neg]
        linarith
      exact Set.Subset.antisymm (hone_dir φ (-ψ) hpos')
        (hone_dir (-ψ) φ fun x hx => by
          have := hpos' x hx
          simpa [inv_div] using inv_pos.mpr this)
  · intro L_dual hLd_closed hLd_conn
    dsimp only
    set U : Set (ℙ ℝ (Fin n → ℝ)) := {x | ∀ z ∈ L_dual, x ∉ dualHyperplane n z}
    haveI : CompactSpace (ℙ ℝ (StrongDual ℝ (Fin n → ℝ))) := proj_compact_of_proper
    have hLd_comp : IsCompact L_dual := hLd_closed.isCompact
    have hU_open : IsOpen U := by
      have hpair_open : IsOpen {p : ℙ ℝ (StrongDual ℝ (Fin n → ℝ)) × ℙ ℝ (Fin n → ℝ) |
          p.2 ∉ dualHyperplane n p.1} := by
        have hq1 := Projectivization.isOpenQuotientMap_mk'
          (K := ℝ) (V := StrongDual ℝ (Fin n → ℝ))
        have hq2 := Projectivization.isOpenQuotientMap_mk'
          (K := ℝ) (V := Fin n → ℝ)
        have hqprod : IsOpenQuotientMap (Prod.map (Projectivization.mk' ℝ) (Projectivization.mk' ℝ) :
            {f : StrongDual ℝ (Fin n → ℝ) // f ≠ 0} × {v : Fin n → ℝ // v ≠ 0} →
            ℙ ℝ (StrongDual ℝ (Fin n → ℝ)) × ℙ ℝ (Fin n → ℝ)) := hq1.prodMap hq2
        rw [← hqprod.isQuotientMap.isOpen_preimage]
        have hpre : Prod.map (Projectivization.mk' ℝ) (Projectivization.mk' ℝ) ⁻¹'
            {p | p.2 ∉ dualHyperplane n p.1} =
            {q | q.1.1 q.2.1 ≠ 0} := by
          ext ⟨⟨f, hf⟩, ⟨v, hv⟩⟩
          simp only [Set.mem_preimage, Prod.map_apply, Set.mem_ofPred_eq]
          exact (dualHyperplane_mk_iff f hf v hv).not
        rw [hpre]
        have heval_cont : Continuous (fun q : {f : StrongDual ℝ (Fin n → ℝ) // f ≠ 0} ×
            {v : Fin n → ℝ // v ≠ 0} => q.1.1 q.2.1) :=
          isBoundedBilinearMap_apply.continuous.comp
            ((continuous_subtype_val.comp continuous_fst).prodMk
              (continuous_subtype_val.comp continuous_snd))
        exact isOpen_ne_fun heval_cont continuous_const
      rw [isOpen_iff_mem_nhds]
      intro x hx
      have hsub : L_dual ×ˢ {x} ⊆ {p | p.2 ∉ dualHyperplane n p.1} := by
        rintro ⟨z, y⟩ ⟨hz, hy⟩
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact hx z hz
      rcases generalized_tube_lemma hLd_comp isCompact_singleton hpair_open hsub with
        ⟨W₁, W₂, _, hW₂_open, hLW₁, hxW₂, hprod⟩
      refine Filter.mem_of_superset (hW₂_open.mem_nhds (hxW₂ (Set.mem_singleton x))) fun y hy z hz => ?_
      exact hprod (a := (z, y)) ⟨hLW₁ hz, hy⟩
    rcases hLd_conn.nonempty with ⟨z₀, hz₀⟩
    set φ : StrongDual ℝ (Fin n → ℝ) := z₀.rep
    have hφ_ne : φ ≠ 0 := z₀.rep_ne_zero
    have hU_disj : Disjoint U (projHyperplane n φ) := by
      rw [Set.disjoint_left]
      intro x hx hhp
      exact hx z₀ hz₀ hhp
    have hU_conv : Convex ℝ (affineLift n φ U) := by
      intro v₁ hv₁ v₂ hv₂ a b ha hb hab
      have hφ_comb : φ (a • v₁ + b • v₂) = 1 := by
        rw [map_add, map_smul, map_smul, hv₁.1, hv₂.1]; simp [hab]
      have hcomb_ne : a • v₁ + b • v₂ ≠ 0 := by
        intro h0; simp [h0] at hφ_comb
      refine ⟨hφ_comb, hcomb_ne, ?_⟩
      intro z hz hmem
      have hz_v₁ : z.rep v₁ ≠ 0 := fun h0 => hv₁.2.2 z hz ((projHyperplane_mk_iff z.rep v₁ hv₁.2.1).mpr h0)
      have hz_v₂ : z.rep v₂ ≠ 0 := fun h0 => hv₂.2.2 z hz ((projHyperplane_mk_iff z.rep v₂ hv₂.2.1).mpr h0)
      have hV_open : IsOpen {w : ℙ ℝ (StrongDual ℝ (Fin n → ℝ)) | w.rep v₂ ≠ 0} := by
        rw [← Projectivization.isQuotientMap_mk'.isOpen_preimage]
        have hpre : Projectivization.mk' ℝ ⁻¹'
            {w : ℙ ℝ (StrongDual ℝ (Fin n → ℝ)) | w.rep v₂ ≠ 0} =
            {f : {g : StrongDual ℝ (Fin n → ℝ) // g ≠ 0} | f.1 v₂ ≠ 0} := by
          ext ⟨f, hf⟩
          simp only [Set.mem_preimage, Set.mem_ofPred_eq]
          have h := dualHyperplane_mk_iff f hf v₂ hv₂.2.1
          have h2 := projHyperplane_mk_iff (Projectivization.mk ℝ f hf).rep v₂ hv₂.2.1
          tauto
        rw [hpre]
        have hev : Continuous (fun f : {g : StrongDual ℝ (Fin n → ℝ) // g ≠ 0} => f.1 v₂) :=
          (ContinuousLinearMap.apply ℝ ℝ v₂).continuous.comp continuous_subtype_val
        exact isOpen_ne_fun hev continuous_const
      have hratio_cont : ContinuousOn (fun w : ℙ ℝ (StrongDual ℝ (Fin n → ℝ)) =>
          w.rep v₁ / w.rep v₂) L_dual := by
        have hLd_sub : L_dual ⊆ {w : ℙ ℝ (StrongDual ℝ (Fin n → ℝ)) | w.rep v₂ ≠ 0} :=
          fun w hw h0 => hv₂.2.2 w hw ((projHyperplane_mk_iff w.rep v₂ hv₂.2.1).mpr h0)
        refine ContinuousOn.mono ?_ hLd_sub
        refine continuousOn_of_open_quotient hV_open ?_
        have heq : Set.EqOn
            ((fun w : ℙ ℝ (StrongDual ℝ (Fin n → ℝ)) => w.rep v₁ / w.rep v₂) ∘
              Projectivization.mk' ℝ)
            (fun f : {g : StrongDual ℝ (Fin n → ℝ) // g ≠ 0} => f.1 v₁ / f.1 v₂)
            (Projectivization.mk' ℝ ⁻¹' {w | w.rep v₂ ≠ 0}) := by
          intro ⟨f, hf⟩ _
          rcases rep_mk_eq_smul f hf with ⟨c, hc, hrep⟩
          change (Projectivization.mk ℝ f hf).rep v₁ / (Projectivization.mk ℝ f hf).rep v₂ = _
          rw [hrep, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
            smul_eq_mul, smul_eq_mul]
          exact mul_div_mul_left _ _ hc
        refine ContinuousOn.congr ?_ heq
        refine ContinuousOn.div
          ((ContinuousLinearMap.apply ℝ ℝ v₁).continuous.comp continuous_subtype_val).continuousOn
          ((ContinuousLinearMap.apply ℝ ℝ v₂).continuous.comp continuous_subtype_val).continuousOn ?_
        rintro ⟨f, hf⟩ hfv h0
        have hiff := dualHyperplane_mk_iff f hf v₂ hv₂.2.1
        have hiff2 := projHyperplane_mk_iff (Projectivization.mk ℝ f hf).rep v₂ hv₂.2.1
        exact hfv (hiff2.mp (hiff.mpr h0))
      have hratio_z₀ : z₀.rep v₁ / z₀.rep v₂ = 1 := by
        change φ v₁ / φ v₂ = 1
        rw [hv₁.1, hv₂.1, div_one]
      have hratio_pos : 0 < z.rep v₁ / z.rep v₂ := by
        by_contra hle
        push Not at hle
        have hlt : z.rep v₁ / z.rep v₂ < 0 := lt_of_le_of_ne hle (div_ne_zero hz_v₁ hz_v₂)
        have h0_mem : (0 : ℝ) ∈ Set.Icc (z.rep v₁ / z.rep v₂) (z₀.rep v₁ / z₀.rep v₂) :=
          ⟨hlt.le, by linarith⟩
        have himg_pre := hLd_conn.isPreconnected.image _ hratio_cont
        rcases himg_pre.Icc_subset ⟨z, hz, rfl⟩ ⟨z₀, hz₀, rfl⟩ h0_mem with ⟨w, hwL, hw0⟩
        have hw1 : w.rep v₁ ≠ 0 :=
          fun h0 => hv₁.2.2 w hwL ((projHyperplane_mk_iff w.rep v₁ hv₁.2.1).mpr h0)
        have hw2 : w.rep v₂ ≠ 0 :=
          fun h0 => hv₂.2.2 w hwL ((projHyperplane_mk_iff w.rep v₂ hv₂.2.1).mpr h0)
        exact div_ne_zero hw1 hw2 hw0
      have hcomb_zero : z.rep (a • v₁ + b • v₂) = 0 :=
        (projHyperplane_mk_iff z.rep (a • v₁ + b • v₂) hcomb_ne).mp hmem
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hcomb_zero
      have hdiv0 : a * (z.rep v₁ / z.rep v₂) + b = 0 := by
        have h1 : (a * z.rep v₁ + b * z.rep v₂) / z.rep v₂ = 0 := by rw [hcomb_zero, zero_div]
        have h2 : a * (z.rep v₁ / z.rep v₂) + b = (a * z.rep v₁ + b * z.rep v₂) / z.rep v₂ := by
          field_simp [hz_v₂]
        linarith
      by_cases ha0 : a = 0
      · rw [ha0] at hdiv0 hab
        linarith
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith
    have hU_preconn : IsPreconnected U := by
      have hsub : U = (fun v : {w : Fin n → ℝ // w ≠ 0} => Projectivization.mk' ℝ v) ''
          {v : {w : Fin n → ℝ // w ≠ 0} | v.1 ∈ affineLift n φ U} := by
        ext x
        simp only [Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · intro hx
          have hφx : φ x.rep ≠ 0 := fun h0 => Set.disjoint_left.mp hU_disj hx h0
          have hne : (φ x.rep)⁻¹ • x.rep ≠ 0 := smul_ne_zero (inv_ne_zero hφx) x.rep_ne_zero
          refine ⟨⟨(φ x.rep)⁻¹ • x.rep, hne⟩, ⟨?_, hne, ?_⟩, ?_⟩
          · simp [map_smul, smul_eq_mul, inv_mul_cancel₀ hφx]
          · rw [mk_smul_rep x (inv_ne_zero hφx) hne]
            exact hx
          · exact mk_smul_rep x (inv_ne_zero hφx) hne
        · rintro ⟨⟨v, hvne⟩, ⟨_, _, hmk⟩, rfl⟩
          exact hmk
      have hpre_sub : IsPreconnected {v : {w : Fin n → ℝ // w ≠ 0} | v.1 ∈ affineLift n φ U} := by
        have hconv_pre : IsPreconnected (affineLift n φ U) := hU_conv.isPreconnected
        rw [isPreconnected_iff_subset_of_disjoint_closed]
        intro A B hA hB hsubAB hdisj
        rw [isClosed_induced_iff] at hA hB
        rcases hA with ⟨A', hA'_cl, rfl⟩
        rcases hB with ⟨B', hB'_cl, rfl⟩
        have hsub' : affineLift n φ U ⊆ A' ∪ B' := by
          intro v hv
          exact hsubAB (a := ⟨v, hv.2.1⟩) hv
        have hdisj' : (affineLift n φ U ∩ (A' ∩ B')).Nonempty → False := by
          rintro ⟨v, hv, hvA, hvB⟩
          have hne : ({w : {u : Fin n → ℝ // u ≠ 0} | w.1 ∈ affineLift n φ U} ∩
              (Subtype.val ⁻¹' A' ∩ Subtype.val ⁻¹' B')).Nonempty :=
            ⟨⟨v, hv.2.1⟩, hv, hvA, hvB⟩
          rw [hdisj] at hne
          exact Set.not_nonempty_empty hne
        have hdisj_eq : affineLift n φ U ∩ (A' ∩ B') = ∅ :=
          Set.not_nonempty_iff_eq_empty.mp hdisj'
        rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hconv_pre) A' B' hA'_cl hB'_cl
            hsub' hdisj_eq with h1 | h2
        · left; intro v hv; exact h1 hv
        · right; intro v hv; exact h2 hv
      rw [hsub]
      exact hpre_sub.image _ Projectivization.continuous_mk'.continuousOn
    exact ⟨hU_open, hU_preconn, φ, hφ_ne, hU_disj, hU_conv⟩

end Audit.A2816
