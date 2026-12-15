import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic.FunProp
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Basic.Real.Star
import Mathlib.Data.Set.Finite.Range
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Field.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.Algebra.Ring.GeomSum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4037

open scoped BigOperators
open Finset

abbrev GqBit := ZMod 2
abbrev GqBinary (n : ℕ) := Fin n → GqBit
abbrev GqError (n : ℕ) := GqBinary n × GqBinary n
abbrev GqVector (n : ℕ) := GqBinary n → ℂ
abbrev GqWord (n : ℕ) := Fin n → GqBit × GqBit

lemma gqBitTwice (x : GqBit) : x+x=0 := by
  have h : (2 : GqBit) = 0 := by decide
  rw [← two_mul,h,zero_mul]

lemma gqAddSelf {n : ℕ} (a : GqBinary n) : a+a=0 := by
  funext i
  exact gqBitTwice (a i)

def gqDot {n : ℕ} (a b : GqBinary n) : GqBit := ∑ i, a i*b i

lemma gqDotSymm {n : ℕ} (a b : GqBinary n) : gqDot a b = gqDot b a := by
  unfold gqDot
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma gqDotAdd {n : ℕ} (a b c : GqBinary n) :
    gqDot a (b+c) = gqDot a b+gqDot a c := by
  simp [gqDot,mul_add,sum_add_distrib]

lemma gqDotAddLeft {n : ℕ} (a b c : GqBinary n) :
    gqDot (a+b) c = gqDot a c+gqDot b c := by
  rw [gqDotSymm,gqDotAdd,gqDotSymm c a,gqDotSymm c b]

def gqSymp {n : ℕ} (u v : GqError n) : GqBit :=
  gqDot u.1 v.2 + gqDot v.1 u.2

noncomputable def gqWeight {n : ℕ} (u : GqError n) : ℕ := by
  classical
  exact (univ.filter fun i => u.1 i ≠ 0 ∨ u.2 i ≠ 0).card

noncomputable def gqPhase (x : GqBit) : ℂ := if x=0 then 1 else -1

lemma gqPhaseAdd (x y : GqBit) : gqPhase (x+y) = gqPhase x*gqPhase y := by
  have casesBit (v : GqBit) : v=0 ∨ v=1 := by
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  have flip : (1:GqBit)+1=0 := by decide
  rcases casesBit x with hx | hx <;> rcases casesBit y with hy | hy <;>
    subst x <;> subst y <;> simp [gqPhase,flip]

lemma gqPhaseNe (x : GqBit) : gqPhase x ≠ 0 := by
  unfold gqPhase
  split <;> simp

lemma gqPhaseOne (x : GqBit) : gqPhase x = 1 ↔ x=0 := by
  by_cases h : x=0
  · simp [gqPhase,h]
  · norm_num [gqPhase,h]

noncomputable def gqPauli {n : ℕ} (u : GqError n) (v : GqVector n) : GqVector n :=
  fun x => gqPhase (gqDot u.2 (x+u.1))*v (x+u.1)

noncomputable def gqPauliPhase {n : ℕ} (aPhase : Fin 4) (u : GqError n) (v : GqVector n) : GqVector n :=
  fun x => Complex.I^aPhase.val * gqPauli u v x

lemma gqCompose {n : ℕ} (u v : GqError n) (z : GqVector n) (x : GqBinary n) :
    gqPauli u (gqPauli v z) x = gqPhase (gqDot u.2 v.1) * gqPauli (u+v) z x := by
  let y := x+u.1+v.1
  have same : x+(u+v).1 = y := by simp [y,add_assoc]
  unfold gqPauli
  rw [same, ← mul_assoc, ← mul_assoc, ← gqPhaseAdd, ← gqPhaseAdd]
  change gqPhase (gqDot u.2 (x+u.1)+gqDot v.2 y)*z y =
    gqPhase (gqDot u.2 v.1+gqDot (u.2+v.2) y)*z y
  have portion : gqDot u.2 y = gqDot u.2 (x+u.1)+gqDot u.2 v.1 := gqDotAdd _ _ _
  rw [gqDotAddLeft,portion]
  congr 2
  have cancel := gqBitTwice (gqDot u.2 v.1)
  calc
    _ = gqDot u.2 (x+u.1)+gqDot v.2 y+(gqDot u.2 v.1+gqDot u.2 v.1) := by rw [cancel,add_zero]
    _ = _ := by ac_rfl

lemma gqPhasePauliScale {n : ℕ} (u : GqError n) (z : GqVector n) (μ : ℂ) (x : GqBinary n) :
    gqPauli u (fun y => μ*z y) x = μ*gqPauli u z x := by
  unfold gqPauli
  ring

lemma gqComm {n : ℕ} (aPhase μ : Fin 4) (u v : GqError n) (z : GqVector n) (x : GqBinary n) :
    gqPauliPhase aPhase u (gqPauliPhase μ v z) x =
      gqPhase (gqSymp u v) * gqPauliPhase μ v (gqPauliPhase aPhase u z) x := by
  unfold gqPauliPhase
  rw [gqPhasePauliScale,gqPhasePauliScale,gqCompose,gqCompose,add_comm v u]
  have h : gqSymp u v + gqDot v.2 u.1 = gqDot u.2 v.1 := by
    unfold gqSymp
    rw [gqDotSymm u.1 v.2, gqDotSymm v.1 u.2]
    calc
      _ = gqDot u.2 v.1+(gqDot v.2 u.1+gqDot v.2 u.1) := by ac_rfl
      _ = _ := by rw [gqBitTwice,add_zero]
  have hh : gqPhase (gqSymp u v)*gqPhase (gqDot v.2 u.1) = gqPhase (gqDot u.2 v.1) := by
    rw [←gqPhaseAdd,h]
  calc
    _ = Complex.I^μ.val*Complex.I^aPhase.val*(gqPhase (gqDot u.2 v.1)*gqPauli (u+v) z x) := by ring
    _ = _ := by rw [←hh]; ring

noncomputable def qcoreCommutation : Prop :=
  ∀ (n : ℕ) (aPhase μ : Fin 4) (u v : GqError n),
    (∀ z x, gqPauliPhase aPhase u (gqPauliPhase μ v z) x =
      gqPhase (gqSymp u v)*gqPauliPhase μ v (gqPauliPhase aPhase u z) x) ∧
    ((∀ z x, gqPauliPhase aPhase u (gqPauliPhase μ v z) x =
      gqPauliPhase μ v (gqPauliPhase aPhase u z) x) ↔ gqSymp u v = 0)

theorem qcoreProveCommutation : qcoreCommutation := by
  intro n aPhase μ u v
  refine ⟨gqComm aPhase μ u v,?_⟩
  constructor
  · intro h
    let z : GqVector n := fun _ => 1
    let x : GqBinary n := 0
    have hc := gqComm aPhase μ u v z x
    rw [h z x] at hc
    have nz : gqPauliPhase μ v (gqPauliPhase aPhase u z) x ≠ 0 := by
      simp only [gqPauliPhase,gqPauli,z,mul_one]
      exact mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
        (mul_ne_zero (gqPhaseNe _) (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (gqPhaseNe _)))
    have eq : gqPhase (gqSymp u v)=1 := by
      exact mul_right_cancel₀ nz (hc.symm.trans (one_mul _).symm)
    exact (gqPhaseOne _).1 eq
  · intro h z x
    rw [gqComm,h,gqPhase,if_pos rfl,one_mul]

noncomputable def qcoreSymplectic : Prop :=
  ∀ (n : ℕ) (u v t : GqError n),
    gqSymp u u=0 ∧ gqSymp (u+v) t=gqSymp u t+gqSymp v t ∧
    gqSymp u (v+t)=gqSymp u v+gqSymp u t ∧
    gqWeight u=(Finset.univ.filter fun i => u.1 i ≠ 0 ∨ u.2 i ≠ 0).card

theorem qcoreProveSymplectic : qcoreSymplectic := by
  intro n u v t
  refine ⟨gqBitTwice _,?_,?_,rfl⟩
  · change gqDot (u.1+v.1) t.2+gqDot t.1 (u.2+v.2) = _
    rw [gqDotAddLeft,gqDotAdd]
    unfold gqSymp
    ac_rfl
  · change gqDot u.1 (v.2+t.2)+gqDot (v.1+t.1) u.2 = _
    rw [gqDotAdd,gqDotAddLeft]
    unfold gqSymp
    ac_rfl

noncomputable def gqClassicalCorrects {n : ℕ} (C : Submodule GqBit (GqBinary n))
    (S : Set (GqBinary n)) : Prop :=
  ∀ (c c' : GqBinary n), c ∈ C → c' ∈ C →
    ∀ e ∈ S, ∀ e' ∈ S, c+e=c'+e' → c=c'

def qcoreClassical : Prop :=
  ∀ (n : ℕ) (C : Submodule GqBit (GqBinary n)) (S : Set (GqBinary n)),
    (∀ e : GqBinary n, (∀ c : GqBinary n, c ∈ C → c+e ∈ C) ↔ e ∈ C) ∧
    (gqClassicalCorrects C S ↔ ∀ e ∈ S, ∀ e' ∈ S, e+e' ∈ C → e+e'=0)

theorem qcoreProveClassical : qcoreClassical := by
  intro n C S
  refine ⟨?_,?_⟩
  · intro e
    exact ⟨fun h => by simpa using h 0 C.zero_mem, fun he c hc => C.add_mem hc he⟩
  · constructor
    · intro h e he e' he' hm
      have q : (e+e')+e'=0+e := by
        rw [add_assoc,gqAddSelf,add_zero,zero_add]
      simpa using h (e+e') 0 hm C.zero_mem e' he' e he q
    · intro h c c' hc hc' e he e' he' eq
      have ge : (c+c') = (e+e') := by
        have a := congrArg (fun x => x+(c'+e)) eq
        calc
          _ = (c+e)+(c'+e) := by
            rw [show (c+e)+(c'+e) = (c+c')+(e+e) by ac_rfl,gqAddSelf,add_zero]
          _ = (c'+e')+(c'+e) := a
          _ = _ := by
            rw [show (c'+e')+(c'+e) = (c'+c')+(e+e') by ac_rfl,gqAddSelf,zero_add]
      have zz := h e he e' he' (ge ▸ C.add_mem hc hc')
      have q : c+c'=0 := ge.trans zz
      calc
        c = (c+c')+c' := by rw [add_assoc,gqAddSelf,add_zero]
        _ = c' := by rw [q,zero_add]

def gqMul (u v : GqBit × GqBit) : GqBit × GqBit :=
  (u.1*v.1+u.2*v.2,u.1*v.2+u.2*v.1+u.2*v.2)
def gqConj (u : GqBit × GqBit) : GqBit × GqBit := (u.1+u.2,u.2)
def gqTr (u : GqBit × GqBit) : GqBit := u.2
def gqOmega : GqBit × GqBit := (0,1)

def qcoreField : Prop :=
  gqMul gqOmega gqOmega = gqOmega+(1,0) ∧
  gqMul (gqMul gqOmega gqOmega) gqOmega = (1,0) ∧
  (∀ u : GqBit × GqBit, gqConj u = gqMul u u ∧ u+gqConj u=(gqTr u,0)) ∧
  ∀ u v : GqBit × GqBit, gqConj (gqMul u v)=gqMul (gqConj u) (gqConj v)

theorem qcoreProveField : qcoreField := by
  refine ⟨by decide,by decide,?_,?_⟩
  · intro u
    fin_cases u <;> decide
  · intro u v
    fin_cases u <;> fin_cases v <;> decide

def gqPhi {n : ℕ} (u : GqError n) : GqWord n :=
  fun i => (u.2 i,u.1 i+u.2 i)
def gqPhiInverse {n : ℕ} (u : GqWord n) : GqError n :=
  (fun i => (u i).2+(u i).1,fun i => (u i).1)

lemma gqTracePair (a b c d : GqBit) :
    gqTr (gqMul (b,a+b) (gqConj (d,c+d))) = a*d+c*b := by
  decide +revert

noncomputable def gqFieldWeight {n : ℕ} (u : GqWord n) : ℕ := by
  classical
  exact (univ.filter fun i => u i ≠ 0).card

lemma gqPhiWeight {n : ℕ} (u : GqError n) : gqWeight u=gqFieldWeight (gqPhi u) := by
  classical
  unfold gqWeight gqFieldWeight
  congr 1
  apply Finset.filter_congr
  intro i _
  have eq : (u.2 i,u.1 i+u.2 i) = (0 : GqBit × GqBit) ↔ u.1 i=0 ∧ u.2 i=0 := by
    constructor
    · intro h
      have a := congrArg Prod.fst h
      have b := congrArg Prod.snd h
      change u.2 i=0 at a
      change u.1 i+u.2 i=0 at b
      rw [a,add_zero] at b
      exact ⟨b,a⟩
    · rintro ⟨a,b⟩
      simp [a,b]
  change (u.1 i ≠ 0 ∨ u.2 i ≠ 0) ↔ (u.2 i,u.1 i+u.2 i) ≠ 0
  simp only [ne_eq,eq,not_and_or]

lemma gqPhiAdd {n : ℕ} (u v : GqError n) : gqPhi (u+v)=gqPhi u+gqPhi v := by
  funext i
  apply Prod.ext
  · rfl
  · change (u.1 i+v.1 i)+(u.2 i+v.2 i) = (u.1 i+u.2 i)+(v.1 i+v.2 i)
    ac_rfl

lemma gqPhiNeg {n : ℕ} (u : GqError n) : gqPhi (-u)= -gqPhi u := by
  funext i
  apply Prod.ext
  · rfl
  · change -u.1 i + -u.2 i = -(u.1 i+u.2 i)
    rw [neg_add_rev,add_comm]

lemma gqPhiPair {n : ℕ} (u v : GqError n) :
    gqSymp u v = ∑ i, gqTr (gqMul (gqPhi u i) (gqConj (gqPhi v i))) := by
  unfold gqSymp gqDot
  rw [←sum_add_distrib]
  exact sum_congr rfl fun i _ => (gqTracePair (u.1 i) (u.2 i) (v.1 i) (v.2 i)).symm

lemma gqPhiLeftInverse {n : ℕ} (u : GqError n) : gqPhiInverse (gqPhi u)=u := by
  apply Prod.ext
  · funext i
    change (u.1 i+u.2 i)+u.2 i=u.1 i
    rw [add_assoc,gqBitTwice,add_zero]
  · rfl

lemma gqPhiRightInverse {n : ℕ} (u : GqWord n) : gqPhi (gqPhiInverse u)=u := by
  funext i
  apply Prod.ext
  · rfl
  · change ((u i).2+(u i).1)+(u i).1=(u i).2
    rw [add_assoc,gqBitTwice,add_zero]

noncomputable def qcorePhi : Prop := ∀ (n : ℕ) (u v : GqError n),
  gqWeight u=gqFieldWeight (gqPhi u) ∧ gqWeight (u-v)=gqFieldWeight (gqPhi u-gqPhi v) ∧
  gqSymp u v = ∑ i, gqTr (gqMul (gqPhi u i) (gqConj (gqPhi v i)))

theorem qcoreProvePhi : qcorePhi := by
  intro n u v
  refine ⟨gqPhiWeight u,?_,gqPhiPair u v⟩
  rw [gqPhiWeight,sub_eq_add_neg,gqPhiAdd,gqPhiNeg,←sub_eq_add_neg]

def gqIsotropic {n : ℕ} (S : Submodule GqBit (GqError n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, gqSymp u v=0

def gqDualMem {n : ℕ} (S : Submodule GqBit (GqError n)) (e : GqError n) : Prop :=
  ∀ u ∈ S, gqSymp e u=0

def qcoreCentralizer : Prop :=
  ∀ (n : ℕ) (S : Submodule GqBit (GqError n)) (e : GqError n) (aPhase : Fin 4),
  (gqDualMem S e ↔ ∀ s ∈ S, ∀ μ : Fin 4, ∀ z x,
    gqPauliPhase aPhase e (gqPauliPhase μ s z) x = gqPauliPhase μ s (gqPauliPhase aPhase e z) x)

theorem qcoreProveCentralizer : qcoreCentralizer := by
  intro n S e aPhase
  constructor
  · intro h s hs μ
    exact (qcoreProveCommutation n aPhase μ e s).2.2 (h s hs)
  · intro h s hs
    exact (qcoreProveCommutation n aPhase 0 e s).2.1 (h s hs 0)


noncomputable def gqInner {n : ℕ} (u v : GqVector n) : ℂ :=
  ∑ x, star (u x)*v x

def gqGroupMultiply {n : ℕ} (e f : Fin 4 × GqError n) : Fin 4 × GqError n :=
  (e.1+f.1+⟨(2*(gqDot e.2.2 f.2.1).val)%4,Nat.mod_lt _ (by decide)⟩,e.2+f.2)

def gqCharacter {n : ℕ} (S : Submodule GqBit (GqError n))
    (χ : Fin 4 × GqError n → ℂ) : Prop :=
  χ (1,0)=Complex.I ∧ χ (0,0)=1 ∧
  (∀ e, e.2 ∈ S → χ e ≠ 0) ∧
  ∀ e f, e.2 ∈ S → f.2 ∈ S → χ (gqGroupMultiply e f)=χ e*χ f

def gqEigenspace {n : ℕ} (S : Submodule GqBit (GqError n))
    (χ : Fin 4 × GqError n → ℂ) (v : GqVector n) : Prop :=
  ∀ e, e.2 ∈ S → ∀ x, gqPauliPhase e.1 e.2 v x=χ e*v x

def gqOrthBasis {n K : ℕ} (B : Fin K → GqVector n) : Prop :=
  ∀ i j, gqInner (B i) (B j) = if i=j then 1 else 0

def gqSpans {n K : ℕ} (Q : GqVector n → Prop) (B : Fin K → GqVector n) : Prop :=
  ∀ v, Q v ↔ ∃ c : Fin K → ℂ, ∀ a, v a = ∑ i, c i * B i a

def gqCorrects {n K : ℕ} (B : Fin K → GqVector n) (Es : Set (Fin 4 × GqError n)) : Prop :=
  ∀ e∈Es, ∀ f∈Es, ∃ c : ℂ, ∀ i j,
    gqInner (gqPauliPhase e.1 e.2 (B i)) (gqPauliPhase f.1 f.2 (B j)) = if i=j then c else 0

def gqErrorsLe (n t : ℕ) : Set (Fin 4 × GqError n) := { e | gqWeight e.2 ≤ t }

def gqStabilizerDistance {n : ℕ} (S : Submodule GqBit (GqError n)) (d : ℕ) : Prop :=
  ∀ u, gqDualMem S u → u ∉ S → ¬ gqWeight u ≤ d-1

def qcoreThm1 : Prop := ∀ (n k d : ℕ) (S : Submodule GqBit (GqError n)),
  k ≤ n → 0 < d → Module.finrank GqBit S = n-k → gqIsotropic S →
  gqStabilizerDistance S d →
    ∃ B : Fin (2^k) → GqVector n, gqOrthBasis B ∧ gqCorrects B (gqErrorsLe n ((d-1)/2))

def qcoreThm1b : Prop := ∀ (n k d : ℕ) (S : Submodule GqBit (GqError n)),
  k ≤ n → 0 < d → Module.finrank GqBit S = n-k → gqIsotropic S →
  gqStabilizerDistance S d →
  ∀ χ, gqCharacter S χ →
    ∃ B : Fin (2^k) → GqVector n, gqOrthBasis B ∧
      gqSpans (gqEigenspace S χ) B ∧ gqCorrects B (gqErrorsLe n ((d-1)/2))

def gqLinearPhi (n : ℕ) : GqError n →ₗ[GqBit] GqWord n where
  toFun := gqPhi
  map_add' := gqPhiAdd
  map_smul' := by
    intro r x
    funext i
    apply Prod.ext
    · rfl
    · exact (mul_add r (x.1 i) (x.2 i)).symm

def gqTraceInner {n : ℕ} (u v : GqWord n) : GqBit :=
  ∑ i, gqTr (gqMul (u i) (gqConj (v i)))

def gqFieldDualMem {n : ℕ} (C : Submodule GqBit (GqWord n)) (x : GqWord n) : Prop :=
  ∀ c ∈ C, gqTraceInner x c = 0

def qcoreThm2 : Prop := ∀ (n k d : ℕ) (C : Submodule GqBit (GqWord n)),
  0 < d → Nat.card C=2^k → (∀ c ∈ C, gqFieldDualMem C c) →
  (∀ c, gqFieldDualMem C c → c ∉ C → ¬ gqFieldWeight c ≤ d-1) →
  let S := C.comap (gqLinearPhi n)
  k ≤ n ∧ ∀ χ, gqCharacter S χ →
    ∃ B : Fin (2^(n-k)) → GqVector n, gqOrthBasis B ∧
      gqSpans (gqEigenspace S χ) B ∧
      gqCorrects B (gqErrorsLe n ((d-1)/2))

def qcoreLemma1 : Prop := ∀ (n K : ℕ) (S : Submodule GqBit (GqError n))
    (B : Fin K → GqVector n) (χ : Fin 4 × GqError n → ℂ)
    (Es : Set (Fin 4 × GqError n)),
    0 < K → gqIsotropic S → gqCharacter S χ → gqOrthBasis B →
    gqSpans (gqEigenspace S χ) B →
      (gqCorrects B Es ↔ ∀ e ∈ Es, ∀ f ∈ Es, gqDualMem S (e.2+f.2) → e.2+f.2 ∈ S)

def qcoreDualCard : Prop := ∀ (n k : ℕ) (C : Submodule GqBit (GqWord n)),
  Nat.card C=2^k → k ≤ 2*n ∧ Nat.card {u : GqWord n // gqFieldDualMem C u}=2^(2*n-k)

def gqBasisOne {n : ℕ} (x : GqBinary n) : GqVector n :=
  fun y => if y=x then 1 else 0

noncomputable def gqPauliMatrix {n : ℕ} (aPhase : Fin 4) (u : GqError n) :
    Matrix (GqBinary n) (GqBinary n) ℂ :=
  fun x y => gqPauliPhase aPhase u (gqBasisOne y) x

noncomputable def gqErrorMatrices (n : ℕ) : Set (Matrix (GqBinary n) (GqBinary n) ℂ) :=
  Set.range (fun e : Fin 4 × GqError n => gqPauliMatrix e.1 e.2)

def qcoreErrorGroup : Prop := ∀ n : ℕ,
  Function.Injective (fun e : Fin 4 × GqError n => gqPauliMatrix e.1 e.2) ∧
  (gqErrorMatrices n).ncard=2^(2*n+2) ∧
  (∀ (aPhase : Fin 4) (u : GqError n),
    (∀ (μ : Fin 4) (v : GqError n) z x,
      gqPauliPhase aPhase u (gqPauliPhase μ v z) x=gqPauliPhase μ v (gqPauliPhase aPhase u z) x) ↔ u=0) ∧
  Nat.card (GqError n)=2^(2*n)

def qcorePauliBasis : Prop := ∀ n : ℕ,
  let P := fun u : GqError n => gqPauliMatrix 0 u
  LinearIndependent ℂ P ∧
  Submodule.span ℂ (Set.range P) = ⊤


lemma gqDotZero {n : ℕ} (b : GqBinary n) : gqDot b 0 = 0 := by
  simp [gqDot]

def gqUnitBit {n : ℕ} (i : Fin n) : GqBinary n :=
  fun j => if j=i then 1 else 0

lemma gqDotUnit {n : ℕ} (b : GqBinary n) (i : Fin n) : gqDot b (gqUnitBit i)=b i := by
  unfold gqDot gqUnitBit
  simp [mul_ite]

lemma gqBitZOrO (v : GqBit) : v=0 ∨ v=1 := by
  fin_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma gqPhaseInj : Function.Injective gqPhase := by
  intro u v eq
  rcases gqBitZOrO u with hu | hu <;> rcases gqBitZOrO v with hv | hv <;>
    subst u <;> subst v
  · rfl
  · have no : (1:GqBit)≠0 := by decide
    norm_num [gqPhase,no] at eq
  · have no : (1:GqBit)≠0 := by decide
    norm_num [gqPhase,no] at eq
  · rfl

lemma gqIPowerInj : Function.Injective (fun k : Fin 4 => Complex.I^k.val) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> norm_num at *
  all_goals
    first
    | rfl
    | have re := congrArg Complex.re h
      have im := congrArg Complex.im h
      norm_num [pow_succ,Complex.mul_re,Complex.mul_im] at re <;>
        norm_num [pow_succ,Complex.mul_re,Complex.mul_im] at im

lemma gqMatrixInjective (n : ℕ) :
    Function.Injective (fun e : Fin 4 × GqError n => gqPauliMatrix e.1 e.2) := by
  rintro ⟨q,⟨a,b⟩⟩ ⟨r,⟨c,d⟩⟩ h
  have zer : a+c=0 := by
    by_contra no
    have eq := congrFun (congrFun h a) 0
    have nz := pow_ne_zero q.val Complex.I_ne_zero
    change Complex.I^q.val * (gqPhase (gqDot b (a+a)) * (if a+a=0 then 1 else 0)) =
      Complex.I^r.val * (gqPhase (gqDot d (a+c)) * (if a+c=0 then 1 else 0)) at eq
    simp [gqAddSelf,gqDotZero,gqPhase,no,nz] at eq
  have hh : c=a := by
    have eq := congrArg (fun y => a+y) zer
    simpa [←add_assoc,gqAddSelf] using eq
  subst c
  have eq (x : GqBinary n) :
      Complex.I^q.val*gqPhase (gqDot b x)=Complex.I^r.val*gqPhase (gqDot d x) := by
    have he := congrFun (congrFun h (x+a)) x
    change Complex.I^q.val*(gqPhase (gqDot b (x+a+a))*(if x+a+a=x then 1 else 0)) =
      Complex.I^r.val*(gqPhase (gqDot d (x+a+a))*(if x+a+a=x then 1 else 0)) at he
    simpa [add_assoc,gqAddSelf] using he
  have equalPhase : q=r := by
    apply gqIPowerInj
    simpa [gqDotZero,gqPhase] using eq 0
  subst r
  have hbd : b=d := by
    funext i
    have he := eq (gqUnitBit i)
    rw [gqDotUnit,gqDotUnit] at he
    exact gqPhaseInj (mul_left_cancel₀ (pow_ne_zero _ Complex.I_ne_zero) he)
  subst d
  rfl

lemma gqSymplecticNondegenerate {n : ℕ} (u : GqError n) :
    (∀ v, gqSymp u v=0) ↔ u=0 := by
  constructor
  · intro h
    apply Prod.ext
    · funext i
      have hh := h (0,gqUnitBit i)
      change gqDot u.1 (gqUnitBit i)+gqDot 0 u.2=0 at hh
      have hz : gqDot 0 u.2=0 := by simp [gqDot]
      rwa [gqDotUnit,hz,add_zero] at hh
    · funext i
      have hh := h (gqUnitBit i,0)
      change gqDot u.1 0+gqDot (gqUnitBit i) u.2=0 at hh
      rwa [gqDotZero,zero_add,gqDotSymm (gqUnitBit i) u.2,gqDotUnit] at hh
  · intro h v
    subst u
    simp [gqSymp,gqDot]

theorem qcoreProveErrorGroup : qcoreErrorGroup := by
  intro n
  refine ⟨gqMatrixInjective n,?_,?_,?_⟩
  · unfold gqErrorMatrices
    rw [Set.ncard_range_of_injective (gqMatrixInjective n)]
    simp only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_fun,ZMod.card]
    rw [show (4:ℕ)=2^2 by decide, ←pow_add, ←pow_add]
    congr 1
    omega
  · intro aPhase u
    refine ⟨fun h => (gqSymplecticNondegenerate u).1 (fun v =>
      (qcoreProveCommutation n aPhase 0 u v).2.1 (h 0 v)),?_⟩
    intro h bPhase v
    exact (qcoreProveCommutation n aPhase bPhase u v).2.2 ((gqSymplecticNondegenerate u).2 h v)
  · simp only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    rw [←pow_add]
    congr 1
    omega



theorem qcoreCharacterSum {n : ℕ} (b : GqBinary n) :
    (∑ y : GqBinary n, gqPhase (gqDot b y)) =
      if b = 0 then (Fintype.card (GqBinary n) : ℂ) else 0 := by
  classical
  by_cases hz : b = 0
  · subst b
    simp [gqDot, gqPhase]
  · rw [if_neg hz]
    have hi : ∃ i, b i ≠ 0 := by
      by_contra! hc
      exact hz (funext hc)
    obtain ⟨i,hi⟩ := hi
    have h1 := (gqBitZOrO (b i)).resolve_left hi
    let s := gqUnitBit i
    have hs : gqDot b s = 1 := (gqDotUnit b i).trans h1
    let f (y : GqBinary n) := gqPhase (gqDot b y)
    have hf (y : GqBinary n) : f (y+s) = -f y := by
      change gqPhase (gqDot b (y+s)) = -gqPhase (gqDot b y)
      rw [gqDotAdd,hs,gqPhaseAdd,show gqPhase (1 : GqBit) = -1 by norm_num [gqPhase]]
      ring
    have ht := Equiv.sum_comp (Equiv.addRight s) f
    change (∑ y : GqBinary n, f (y+s)) = ∑ y : GqBinary n, f y at ht
    simp only [hf,Finset.sum_neg_distrib] at ht
    change (∑ y, f y)=0
    linear_combination -1/2 * ht

noncomputable def qcorePauliTrace {n : ℕ} (u : GqError n) :
    Matrix (GqBinary n) (GqBinary n) ℂ →ₗ[ℂ] ℂ where
  toFun M := ∑ y, gqPhase (gqDot u.2 y) * M (y+u.1) y
  map_add' M N := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c M := by simp [Finset.mul_sum, mul_left_comm]

theorem qcorePauliTraceOrthogonal {n : ℕ} (u v : GqError n) :
    qcorePauliTrace u (gqPauliMatrix 0 v) =
      if u=v then (Fintype.card (GqBinary n) : ℂ) else 0 := by
  classical
  have pos (a y : GqBinary n) : y+a+a=y := by rw [add_assoc,gqAddSelf,add_zero]
  change (∑ y, gqPhase (gqDot u.2 y) * gqPauliMatrix 0 v (y+u.1) y) = _
  by_cases ha : u.1=v.1
  · have entry (y : GqBinary n) : gqPauliMatrix 0 v (y+u.1) y = gqPhase (gqDot v.2 y) := by
      simp [gqPauliMatrix,gqPauliPhase,gqPauli,ha,pos,gqBasisOne]
    simp only [entry]
    simp_rw [← gqPhaseAdd, ← gqDotAddLeft]
    rw [qcoreCharacterSum]
    have hb : u.2+v.2=0 ↔ u=v := by
      constructor
      · intro h
        apply Prod.ext ha
        exact (calc u.2 = (u.2+v.2)+v.2 := (pos v.2 u.2).symm
                    _ = v.2 := by rw [h,zero_add])
      · intro h
        rw [h,gqAddSelf]
    simp [hb]
  · have hne : u≠v := fun h => ha (congrArg Prod.fst h)
    rw [if_neg hne]
    apply Finset.sum_eq_zero
    intro y _
    have hy : y+u.1+v.1 ≠ y := by
      intro h
      apply ha
      have hh := congrArg (fun z => z+v.1) h
      rw [pos] at hh
      exact add_left_cancel hh
    simp [gqPauliMatrix,gqPauliPhase,gqPauli,gqBasisOne,hy]

theorem qcoreProvePauliBasis : qcorePauliBasis := by
  classical
  intro n
  let P (u : GqError n) := gqPauliMatrix 0 u
  have hi : LinearIndependent ℂ P := by
    rw [Fintype.linearIndependent_iff]
    intro c h i
    have hh := congrArg (qcorePauliTrace i) h
    simp only [map_sum,map_smul,map_zero] at hh
    have hc : c i * (Fintype.card (GqBinary n) : ℂ) = 0 := by
      simpa [P, qcorePauliTraceOrthogonal, smul_eq_mul, mul_ite] using hh
    have hpos : 0 < Fintype.card (GqBinary n) := Fintype.card_pos
    exact (mul_eq_zero.mp hc).resolve_right (by exact_mod_cast hpos.ne')
  refine ⟨hi,?_⟩
  apply hi.span_eq_top_of_card_eq_finrank
  change Fintype.card (GqBinary n × GqBinary n) = Module.finrank ℂ (Matrix (GqBinary n) (GqBinary n) ℂ)
  simp only [Module.finrank_matrix,Fintype.card_prod,Module.finrank_self,mul_one]


theorem qgInner_smul_left {n : ℕ} (c : ℂ) (x y : GqVector n) :
    gqInner (fun i => c*x i) y = star c * gqInner x y := by
  unfold gqInner
  simp [star_mul,Finset.mul_sum,mul_assoc,mul_left_comm]

theorem qgInner_smul_right {n : ℕ} (c : ℂ) (x y : GqVector n) :
    gqInner x (fun i => c*y i) = c * gqInner x y := by
  unfold gqInner
  simp [Finset.mul_sum,mul_left_comm]

private theorem qgSign_star (b : GqBit) : star (gqPhase b) = gqPhase b := by
  by_cases h : b=0 <;> simp [gqPhase,h]

private theorem qgSign_square (b : GqBit) : gqPhase b * gqPhase b=1 := by
  by_cases h : b=0 <;> simp [gqPhase,h]

private theorem qgPauli_invariant {n : ℕ} (u : GqError n) (x y : GqVector n) :
    gqInner (gqPauli u x) (gqPauli u y) = gqInner x y := by
  classical
  unfold gqInner
  calc
    _ = ∑ i : GqBinary n, star (x (i+u.1))*y (i+u.1) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold gqPauli
      rw [star_mul,qgSign_star]
      rw [show star (x (i+u.1)) * gqPhase (gqDot u.2 (i+u.1)) *
          (gqPhase (gqDot u.2 (i+u.1))*y (i+u.1)) =
          (gqPhase (gqDot u.2 (i+u.1))*gqPhase (gqDot u.2 (i+u.1))) *
          (star (x (i+u.1))*y (i+u.1)) by ring]
      rw [qgSign_square,one_mul]
    _ = _ := Equiv.sum_comp (Equiv.addRight u.1) (fun i => star (x i)*y i)

theorem qgRelativeInner {n : ℕ} (e f : Fin 4 × GqError n) (x y : GqVector n) :
    gqInner (gqPauliPhase e.1 e.2 x) (gqPauliPhase f.1 f.2 y) =
      (star (Complex.I^e.1.val) * Complex.I^f.1.val *
        gqPhase (gqDot e.2.2 e.2.1 + gqDot e.2.2 f.2.1)) *
      gqInner x (gqPauli (e.2+f.2) y) := by
  unfold gqPauliPhase
  rw [qgInner_smul_left,qgInner_smul_right,← qgPauli_invariant e.2 (gqPauli e.2 x) (gqPauli f.2 y)]
  have hself : gqPauli e.2 (gqPauli e.2 x) = fun i => gqPhase (gqDot e.2.2 e.2.1)*x i := by
    funext i
    rw [gqCompose]
    have hz : e.2 + e.2 = 0 := Prod.ext (gqAddSelf _) (gqAddSelf _)
    simp [hz,gqPauli,gqDot,gqPhase]
  have hcross : gqPauli e.2 (gqPauli f.2 y) =
      fun i => gqPhase (gqDot e.2.2 f.2.1)*gqPauli (e.2+f.2) y i := by
    funext i
    exact gqCompose e.2 f.2 y i
  rw [hself,hcross,qgInner_smul_left,qgInner_smul_right,qgSign_star,gqPhaseAdd]
  ring

def qgSympForm (n : ℕ) : LinearMap.BilinForm GqBit (GqError n) where
  toFun u := {
    toFun := gqSymp u
    map_add' := by intro v w; simp [gqSymp,gqDotAdd,gqDotAddLeft]; abel
    map_smul' := by
      intro a v
      rcases gqBitZOrO a with h | h <;> rw [h] <;> simp [gqSymp,gqDot] }
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro w
    change gqSymp (u+v) w = gqSymp u w + gqSymp v w
    simp [gqSymp,gqDotAdd,gqDotAddLeft]
    abel
  map_smul' := by
    intro a u
    apply LinearMap.ext
    intro v
    change gqSymp (a • u) v = a * gqSymp u v
    rcases gqBitZOrO a with h | h <;> rw [h] <;> simp [gqSymp,gqDot]

theorem qgSympFormSymm (n : ℕ) : (qgSympForm n).IsSymm := by
  constructor
  intro u v
  change gqSymp u v = gqSymp v u
  exact add_comm _ _

theorem qgSympFormNondegenerate (n : ℕ) : (qgSympForm n).Nondegenerate := by
  constructor
  · intro u h
    exact (gqSymplecticNondegenerate u).mp h
  · intro u h
    exact (gqSymplecticNondegenerate u).mp (fun v => ((qgSympFormSymm n).eq u v).trans (h v))

theorem qgDoubleDual {n : ℕ} (S : Submodule GqBit (GqError n)) (r : GqError n)
    (h : ∀ t, gqDualMem S t → gqSymp r t = 0) : r ∈ S := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  let B := qgSympForm n
  have hr : r ∈ B.orthogonal (B.orthogonal S) := by
    intro t ht
    have hbt : gqDualMem S t := by
      intro s hs
      exact ((qgSympFormSymm n).eq t s).trans (ht s hs)
    exact ((qgSympFormSymm n).eq t r).trans (h t hbt)
  have he : B.orthogonal (B.orthogonal S) = S :=
    LinearMap.BilinForm.orthogonal_orthogonal (K := GqBit) (V := GqError n) (B := B)
      (qgSympFormNondegenerate n) (qgSympFormSymm n).isRefl S
  exact (congrArg (fun T : Submodule GqBit (GqError n) => r ∈ T) he).mp hr

private theorem qgPhaseZero {n : ℕ} (u : GqError n) (v : GqVector n) :
    gqPauliPhase 0 u v = gqPauli u v := by
  funext x
  simp [gqPauliPhase]

private theorem qgPauliCommuteOrNegate {n : ℕ} (r s : GqError n) (a : Fin 4)
    (v : GqVector n) :
    gqPauli r (gqPauliPhase a s v) =
      fun x => gqPhase (gqSymp r s) * gqPauliPhase a s (gqPauli r v) x := by
  funext x
  simpa only [qgPhaseZero] using gqComm 0 a r s v x

private theorem qgDualPreserves {n : ℕ} {S : Submodule GqBit (GqError n)}
    {χ : Fin 4 × GqError n → ℂ} {r : GqError n} (hr : gqDualMem S r)
    {v : GqVector n} (hv : gqEigenspace S χ v) : gqEigenspace S χ (gqPauli r v) := by
  intro e he x
  have hh := congrFun (qgPauliCommuteOrNegate r e.2 e.1 v) x
  rw [hr e.2 he,show gqPhase (0 : GqBit) = 1 by simp [gqPhase],one_mul] at hh
  rw [← hh]
  have heig : gqPauliPhase e.1 e.2 v = fun y => χ e*v y := funext (hv e he)
  rw [heig,gqPhasePauliScale]

private theorem qgPauliOffDiagonalSpace {n : ℕ}
    {S : Submodule GqBit (GqError n)} {χ : Fin 4 × GqError n → ℂ} {r : GqError n}
    (hr : ¬ gqDualMem S r) {v w : GqVector n}
    (hnorm : gqInner v v=1) (hv : gqEigenspace S χ v) (hw : gqEigenspace S χ w) :
    gqInner v (gqPauli r w) = 0 := by
  classical
  simp only [gqDualMem,not_forall] at hr
  obtain ⟨s,hs,hcomm⟩ := hr
  have hsr : gqSymp s r = 1 := by
    rw [show gqSymp s r = gqSymp r s by exact add_comm _ _]
    exact (gqBitZOrO _).resolve_left hcomm
  have hv' : gqPauli s v = fun z => χ (0,s)*v z := by
    funext z
    simpa [gqPauliPhase] using hv (0,s) hs z
  have hw' : gqPauli s w = fun z => χ (0,s)*w z := by
    funext z
    simpa [gqPauliPhase] using hw (0,s) hs z
  have hanti : gqPauli s (gqPauli r w) = fun z => -(χ (0,s)*gqPauli r w z) := by
    have hc := qgPauliCommuteOrNegate s r 0 w
    funext z
    have hz := congrFun hc z
    have hsign : gqPhase (1 : GqBit) = -1 := by norm_num [gqPhase]
    simp only [qgPhaseZero,hsr,hsign,neg_one_mul] at hz
    rw [hz,hw',gqPhasePauliScale]
  have hinv := qgPauli_invariant s v (gqPauli r w)
  rw [hv',hanti,qgInner_smul_left] at hinv
  have heq : star (χ (0,s)) * (χ (0,s) * gqInner v (gqPauli r w)) = gqInner v (gqPauli r w) := by
    have hunit := qgPauli_invariant s v v
    rw [hv',qgInner_smul_left,qgInner_smul_right,hnorm,mul_one] at hunit
    rw [← mul_assoc,hunit,one_mul]
  have hneg : (fun z => -(χ (0,s)*gqPauli r w z)) =
      (fun z => (-χ (0,s))*gqPauli r w z) := by funext z; ring
  rw [hneg,qgInner_smul_right,neg_mul,mul_neg,heq] at hinv
  linear_combination -1/2 * hinv

private theorem qgBasisMember {n K : ℕ} {B : Fin K → GqVector n} {Q : GqVector n → Prop}
    (h : gqSpans Q B) (i : Fin K) : Q (B i) := by
  classical
  refine (h (B i)).mpr ⟨fun j => if j=i then 1 else 0,?_⟩
  intro a
  simp [ite_mul,Finset.sum_ite_eq']

private theorem qgBasisCoefficient {n K : ℕ} {B : Fin K → GqVector n} (hb : gqOrthBasis B)
    (c : Fin K → ℂ) (v : GqVector n) (hv : ∀ x, v x = ∑ j, c j*B j x) (i : Fin K) :
    gqInner (B i) v = c i := by
  classical
  unfold gqInner
  simp_rw [hv,Finset.mul_sum]
  rw [Finset.sum_comm]
  change (∑ j, ∑ x, star (B i x)*(c j*B j x)) = c i
  calc
    _ = ∑ j, c j*gqInner (B i) (B j) := by
      apply Finset.sum_congr rfl
      intro j _
      simp [gqInner,Finset.mul_sum,mul_left_comm]
    _ = c i := by
      rw [Finset.sum_eq_single i]
      · simp [hb i i]
      · intro j _ hj
        simp [hb i j, Ne.symm hj]
      · simp

private theorem qgScalarOnSpace {n K : ℕ} {S : Submodule GqBit (GqError n)}
    {χ : Fin 4 × GqError n → ℂ} {B : Fin K → GqVector n} {r : GqError n}
    (hb : gqOrthBasis B) (hs : gqSpans (gqEigenspace S χ) B)
    (hr : gqDualMem S r) {c : ℂ}
    (hc : ∀ i j, gqInner (B i) (gqPauli r (B j)) = if i=j then c else 0) :
    ∀ v, gqEigenspace S χ v → gqPauli r v = fun a => c*v a := by
  classical
  have hvec (j : Fin K) : gqPauli r (B j) = fun a => c*B j a := by
    obtain ⟨k,hk⟩ := (hs _).mp (qgDualPreserves hr (qgBasisMember hs j))
    have hk' (i) : k i = if i=j then c else 0 :=
      (qgBasisCoefficient hb k _ hk i).symm.trans (hc i j)
    funext x
    simp [hk x,hk',ite_mul,Finset.sum_ite_eq']
  intro v hv
  obtain ⟨k,hk⟩ := (hs v).mp hv
  funext x
  rw [gqPauli,hk _,hk _]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have eq := congrFun (hvec j) x
  unfold gqPauli at eq
  linear_combination k j * eq

private theorem qgScalarDualInStabilizer {n K : ℕ} {S : Submodule GqBit (GqError n)}
    {χ : Fin 4 × GqError n → ℂ} {B : Fin K → GqVector n} {r : GqError n}
    (hK : 0 < K) (hb : gqOrthBasis B) (hs : gqSpans (gqEigenspace S χ) B)
    (hr : gqDualMem S r) {c : ℂ}
    (hc : ∀ i j, gqInner (B i) (gqPauli r (B j)) = if i=j then c else 0) : r ∈ S := by
  classical
  let i : Fin K := ⟨0,hK⟩
  let v := B i
  have hnorm : gqInner v v = 1 := by simpa [v] using hb i i
  have hv := qgBasisMember hs i
  have hscalar := qgScalarOnSpace hb hs hr hc
  have hcr : c ≠ 0 := by
    intro hz
    have hinv := qgPauli_invariant r v v
    rw [hscalar v hv,qgInner_smul_left,qgInner_smul_right,hnorm,hz,zero_mul,star_zero,zero_mul] at hinv
    norm_num at hinv
  apply qgDoubleDual S r
  intro t ht
  by_contra hne
  let w := gqPauli t v
  have hw : gqEigenspace S χ w := qgDualPreserves ht hv
  have hnormw : gqInner w w = 1 := (qgPauli_invariant t v v).trans hnorm
  have hm := congrFun (qgPauliCommuteOrNegate r t 0 v)
  have hs1 : gqSymp r t = 1 := (gqBitZOrO _).resolve_left hne
  have hp1 : gqPhase (1 : GqBit) = -1 := by norm_num [gqPhase]
  have hcontra : (fun x => c*w x) = (fun x => (-c)*w x) := by
    funext x
    have hx := hm x
    simp only [qgPhaseZero,hs1,hp1,neg_one_mul] at hx
    change gqPauli r w x = -gqPauli t (gqPauli r v) x at hx
    rw [hscalar w hw, hscalar v hv, gqPhasePauliScale] at hx
    simpa only [w,neg_mul] using hx
  have hh := congrArg (gqInner w) hcontra
  rw [qgInner_smul_right,qgInner_smul_right,hnormw,mul_one,mul_one] at hh
  exact hcr (by linear_combination 1/2 * hh)

theorem qcoreProveQuantumCorrection : qcoreLemma1 := by
  classical
  intro n K S B χ Es hK _ hχ hb hs
  let phaseFactor (e f : Fin 4 × GqError n) : ℂ :=
    star (Complex.I^e.1.val) * Complex.I^f.1.val *
      gqPhase (gqDot e.2.2 e.2.1 + gqDot e.2.2 f.2.1)
  have hfactor (e f) : phaseFactor e f ≠ 0 :=
    mul_ne_zero (mul_ne_zero (star_ne_zero.mpr (pow_ne_zero _ Complex.I_ne_zero))
      (pow_ne_zero _ Complex.I_ne_zero)) (gqPhaseNe _)
  constructor
  · intro h e he f hf hr
    obtain ⟨c,hc⟩ := h e he f hf
    apply qgScalarDualInStabilizer hK hb hs hr (c := c/phaseFactor e f)
    intro i j
    have hi := (qgRelativeInner e f (B i) (B j)).symm.trans (hc i j)
    change phaseFactor e f * gqInner (B i) (gqPauli (e.2+f.2) (B j)) = _ at hi
    apply mul_left_cancel₀ (hfactor e f)
    rw [hi]
    by_cases h' : i=j
    · simp only [if_pos h']
      field_simp [hfactor e f]
    · simp [h']
  · intro h e he f hf
    by_cases hr : gqDualMem S (e.2+f.2)
    · have hS := h e he f hf hr
      refine ⟨phaseFactor e f * χ (0,e.2+f.2),?_⟩
      intro i j
      have hij := qgBasisMember hs j (0,e.2+f.2) hS
      have hvec : gqPauli (e.2+f.2) (B j) = fun x => χ (0,e.2+f.2)*B j x := by
        funext x
        simpa [gqPauliPhase] using hij x
      rw [qgRelativeInner,hvec,qgInner_smul_right,hb]
      change phaseFactor e f * (χ (0,e.2+f.2)*(if i=j then 1 else 0)) = _
      by_cases h' : i=j <;> simp [h']
    · refine ⟨0,?_⟩
      intro i j
      have hnorm : gqInner (B i) (B i)=1 := by simpa using hb i i
      rw [qgRelativeInner,qgPauliOffDiagonalSpace hr hnorm (qgBasisMember hs i) (qgBasisMember hs j)]
      simp


noncomputable def qgPauliLinear {n : ℕ} (u : GqError n) : GqVector n →ₗ[ℂ] GqVector n where
  toFun := gqPauli u
  map_add' v w := by
    funext x
    simp [gqPauli,mul_add]
  map_smul' c v := by
    funext x
    exact gqPhasePauliScale u v c x

private theorem qgCharacterCenter {n : ℕ} {S : Submodule GqBit (GqError n)}
    {χ : Fin 4 × GqError n → ℂ} (hχ : gqCharacter S χ) (a : Fin 4) :
    χ (a,0) = Complex.I^a.val := by
  have hstep (j : Fin 4) : χ (j+1,0) = χ (j,0)*χ (1,0) := by
    have ht := hχ.2.2.2 (j,0) (1,0) S.zero_mem S.zero_mem
    simpa [gqGroupMultiply,gqDot] using ht
  fin_cases a
  · exact hχ.2.1.trans (pow_zero _).symm
  · simpa using hχ.1
  · simpa [hχ.1,pow_succ] using hstep 1
  · have hh := hstep 2
    have hh' := hstep 1
    change χ ((3:Fin 4),0) = χ ((2:Fin 4),0)*χ ((1:Fin 4),0) at hh
    change χ ((2:Fin 4),0) = χ ((1:Fin 4),0)*χ ((1:Fin 4),0) at hh'
    change χ ((3:Fin 4),0) = Complex.I^3
    rw [hh,hh',hχ.1]
    simp [pow_succ]

private theorem qgCharacterAllPhases {n : ℕ} {S : Submodule GqBit (GqError n)}
    {χ : Fin 4 × GqError n → ℂ} (hχ : gqCharacter S χ) {u : GqError n} (hu : u ∈ S)
    (a : Fin 4) : χ (a,u) = Complex.I^a.val*χ (0,u) := by
  have h := hχ.2.2.2 (a,0) (0,u) S.zero_mem hu
  simpa [gqGroupMultiply,gqDot,qgCharacterCenter hχ] using h

private theorem qgCharactersCompose {n : ℕ} {S : Submodule GqBit (GqError n)}
    {χ : Fin 4 × GqError n → ℂ} (hχ : gqCharacter S χ) (u v : S) :
    gqPhase (gqDot u.val.2 v.val.1) * χ (0,(u+v).val) = χ (0,u.val)*χ (0,v.val) := by
  have h := hχ.2.2.2 (0,u.val) (0,v.val) u.property v.property
  have hsum : u.val + v.val ∈ S := S.add_mem u.property v.property
  have hu : (u+v).val = u.val+v.val := rfl
  dsimp [gqGroupMultiply] at h
  rw [qgCharacterAllPhases hχ hsum] at h
  have hh (b : GqBit) : Complex.I ^ (2*b.val % 4) = gqPhase b := by
    rcases gqBitZOrO b with hb | hb
    · rw [hb]
      norm_num [gqPhase]
    · rw [hb,show (1:GqBit).val = 1 by decide]
      norm_num [gqPhase,Complex.I_sq]
  simpa only [hu,zero_add,Fin.val_mk,hh] using h

noncomputable def qgAdjustedAction {n : ℕ} {S : Submodule GqBit (GqError n)}
    (χ : Fin 4 × GqError n → ℂ) (u : S) : GqVector n →ₗ[ℂ] GqVector n :=
  (χ (0,u.val))⁻¹ • qgPauliLinear u.val

theorem qgAdjustedActionMul {n : ℕ} {S : Submodule GqBit (GqError n)}
    {χ : Fin 4 × GqError n → ℂ} (hχ : gqCharacter S χ) (u v : S) :
    (qgAdjustedAction χ u).comp (qgAdjustedAction χ v) = qgAdjustedAction χ (u+v) := by
  apply LinearMap.ext
  intro x
  funext i
  change (χ (0,u.val))⁻¹*gqPauli u.val ((fun z => (χ (0,v.val))⁻¹*gqPauli v.val x z)) i = _
  rw [gqPhasePauliScale,gqCompose]
  change (χ (0,u.val))⁻¹ * ((χ (0,v.val))⁻¹ *
    (gqPhase (gqDot u.val.2 v.val.1) * gqPauli (u.val+v.val) x i)) =
    (χ (0,(u+v).val))⁻¹ * gqPauli (u.val+v.val) x i
  have h := qgCharactersCompose hχ u v
  have hu := hχ.2.2.1 (0,u.val) u.property
  have hv := hχ.2.2.1 (0,v.val) v.property
  have hw := hχ.2.2.1 (0,(u+v).val) (u+v).property
  field_simp [hu,hv,hw]
  linear_combination gqPauli (u.val+v.val) x i * h

noncomputable def qgProjector {n : ℕ} {S : Submodule GqBit (GqError n)}
    (χ : Fin 4 × GqError n → ℂ) : GqVector n →ₗ[ℂ] GqVector n :=
  letI : Fintype S := Fintype.ofFinite S
  (Fintype.card S : ℂ)⁻¹ • ∑ u : S, qgAdjustedAction χ u

theorem qgProjectorAction {n : ℕ} {S : Submodule GqBit (GqError n)}
    {χ : Fin 4 × GqError n → ℂ} (hχ : gqCharacter S χ) (u : S) (v : GqVector n) :
    qgAdjustedAction χ u (qgProjector (S := S) χ v) = qgProjector (S := S) χ v := by
  classical
  letI : Fintype S := Fintype.ofFinite S
  change qgAdjustedAction χ u (((Fintype.card S : ℂ)⁻¹ • ∑ t : S, qgAdjustedAction χ t) v) = _
  change qgAdjustedAction χ u (((Fintype.card S : ℂ)⁻¹ • ∑ t : S, qgAdjustedAction χ t) v) =
    ((Fintype.card S : ℂ)⁻¹ • ∑ t : S, qgAdjustedAction χ t) v
  simp only [LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum]
  congr 1
  have eq (t : S) : qgAdjustedAction χ u (qgAdjustedAction χ t v) = qgAdjustedAction χ (u+t) v :=
    congrArg (fun A : GqVector n →ₗ[ℂ] GqVector n => A v) (qgAdjustedActionMul hχ u t)
  simp_rw [eq]
  exact Equiv.sum_comp (Equiv.addLeft u) (fun t : S => qgAdjustedAction χ t v)

theorem qgFixedIff {n : ℕ} {S : Submodule GqBit (GqError n)}
    {χ : Fin 4 × GqError n → ℂ} (hχ : gqCharacter S χ) (v : GqVector n) :
    (∀ u : S, qgAdjustedAction χ u v = v) ↔ gqEigenspace S χ v := by
  constructor
  · intro h e he x
    have ht := congrFun (h ⟨e.2,he⟩) x
    change (χ (0,e.2))⁻¹*gqPauli e.2 v x = v x at ht
    have hn := hχ.2.2.1 (0,e.2) he
    have hpauli : gqPauli e.2 v x = χ (0,e.2)*v x := by
      field_simp [hn] at ht
      linear_combination ht
    have hχe : χ e = Complex.I^e.1.val*χ (0,e.2) := qgCharacterAllPhases hχ he e.1
    rw [hχe,gqPauliPhase,hpauli]
    ring
  · intro h u
    have hn := hχ.2.2.1 (0,u.val) u.property
    funext x
    have hx := h (0,u.val) u.property x
    simp only [qgPhaseZero] at hx
    change (χ (0,u.val))⁻¹ * gqPauli u.val v x = v x
    rw [hx,← mul_assoc,inv_mul_cancel₀ hn,one_mul]

theorem qgProjectorFix {n : ℕ} {S : Submodule GqBit (GqError n)}
    {χ : Fin 4 × GqError n → ℂ} (hχ : gqCharacter S χ) (v : GqVector n)
    (h : gqEigenspace S χ v) : qgProjector (S := S) χ v = v := by
  classical
  letI : Fintype S := Fintype.ofFinite S
  have hf := (qgFixedIff hχ v).mpr h
  change (((Fintype.card S : ℂ)⁻¹ • ∑ t : S, qgAdjustedAction χ t) v) = v
  simp only [LinearMap.smul_apply,LinearMap.sum_apply,hf,Finset.sum_const,Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← mul_smul]
  have hS : 0 < Fintype.card S := Fintype.card_pos
  have cast : (Fintype.card S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  rw [inv_mul_cancel₀ cast,one_smul]

theorem qgProjectorRange {n : ℕ} {S : Submodule GqBit (GqError n)}
    {χ : Fin 4 × GqError n → ℂ} (hχ : gqCharacter S χ) (v : GqVector n) :
    v ∈ (qgProjector (S := S) χ).range ↔ gqEigenspace S χ v := by
  constructor
  · rintro ⟨w,rfl⟩
    exact (qgFixedIff hχ _).mp (fun u => qgProjectorAction hχ u w)
  · exact fun h => ⟨v,qgProjectorFix hχ v h⟩

theorem qgPauliLinearTrace {n : ℕ} (u : GqError n) :
    LinearMap.trace ℂ (GqVector n) (qgPauliLinear u) =
      if u=0 then (Fintype.card (GqBinary n) : ℂ) else 0 := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (GqBinary n))]
  have hentry (i : GqBinary n) :
      LinearMap.toMatrix (Pi.basisFun ℂ (GqBinary n)) (Pi.basisFun ℂ (GqBinary n))
        (qgPauliLinear u) i i = gqPauli u (gqBasisOne i) i := by
    have h : (Pi.single i (1:ℂ)) = gqBasisOne i := by
      funext j
      by_cases hj : j=i <;> simp [hj,gqBasisOne]
    simp [LinearMap.toMatrix_apply,Pi.basisFun_apply,qgPauliLinear,h]
  unfold Matrix.trace Matrix.diag
  simp_rw [hentry]
  by_cases hs : u.1=0
  · simp only [gqPauli,hs,add_zero,gqBasisOne,if_true,mul_one,qcoreCharacterSum]
    have he : u.2=0 ↔ u=0 := ⟨fun h => Prod.ext hs h, fun h => congrArg Prod.snd h⟩
    by_cases hx : u=0
    · simp [hx,he.mpr hx]
    · rw [if_neg (mt he.mp hx),if_neg hx]
  · have hu : u≠0 := fun h => hs (congrArg Prod.fst h)
    rw [if_neg hu]
    apply Finset.sum_eq_zero
    intro i _
    have hh : i+u.1 ≠ i := by
      intro h
      exact hs (add_left_cancel (h.trans (add_zero i).symm))
    simp [gqPauli,gqBasisOne,hh]

theorem qgProjectorTrace {n : ℕ} {S : Submodule GqBit (GqError n)}
    {χ : Fin 4 × GqError n → ℂ} (hχ : gqCharacter S χ) :
    LinearMap.trace ℂ (GqVector n) (qgProjector (S := S) χ) =
      (Nat.card (GqBinary n) : ℂ)/(Nat.card S : ℂ) := by
  classical
  letI : Fintype S := Fintype.ofFinite S
  simp only [qgProjector,qgAdjustedAction,map_smul,map_sum,smul_eq_mul,qgPauliLinearTrace]
  rw [Finset.sum_eq_single (0 : S)]
  · simp [hχ.2.1,div_eq_mul_inv,mul_comm,Nat.card_eq_fintype_card]
  · intro u _ hu
    have huv : u.val≠0 := fun h => hu (Subtype.ext h)
    simp [huv]
  · simp

theorem qgProjectorRank {n : ℕ} {S : Submodule GqBit (GqError n)}
    {χ : Fin 4 × GqError n → ℂ} (hχ : gqCharacter S χ) (k : ℕ)
    (hk : k ≤ n) (hd : Nat.card S = 2^(n-k)) :
    Module.finrank ℂ (qgProjector (S := S) χ).range = 2^k := by
  classical
  let P := qgProjector (S := S) χ
  let r : GqVector n →ₗ[ℂ] P.range := P.rangeRestrict
  let j : P.range →ₗ[ℂ] GqVector n := Submodule.subtype P.range
  have hcomp : j.comp r = P := LinearMap.ext (fun _ => rfl)
  have hid : r.comp j = LinearMap.id := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact qgProjectorFix hχ v.val ((qgProjectorRange hχ _).mp v.property)
  have ht := LinearMap.trace_comp_comm' r j
  rw [hcomp,hid,LinearMap.trace_id,qgProjectorTrace hχ,hd] at ht
  have hn : Nat.card (GqBinary n) = 2^n := by
    simp [GqBinary,GqBit,Nat.card_fun,Nat.card_zmod]
  rw [hn] at ht
  push_cast at ht
  have hp : (2:ℂ)^n = (2:ℂ)^(n-k)*(2:ℂ)^k := by
    rw [← pow_add,Nat.sub_add_cancel hk]
  rw [hp,mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0))] at ht
  have hh : (Module.finrank ℂ P.range : ℂ) = (2 : ℂ)^k := ht.symm
  exact_mod_cast hh


theorem qgBasisOfCharacter {n k : ℕ} (S : Submodule GqBit (GqError n)) (hk : k≤n)
    (hd : Module.finrank GqBit S = n-k) {χ : Fin 4 × GqError n → ℂ} (hχ : gqCharacter S χ) :
    ∃ B : Fin (2^k) → GqVector n, gqOrthBasis B ∧ gqSpans (gqEigenspace S χ) B := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  let P := qgProjector (S := S) χ
  let V := P.range
  let E := WithLp.linearEquiv 2 ℂ (GqVector n)
  let W := V.map E.symm.toLinearMap
  let F : V ≃ₗ[ℂ] W := V.equivMapOfInjective E.symm.toLinearMap E.symm.injective
  have hc : Nat.card S = 2^(n-k) := by
    rw [Module.natCard_eq_pow_finrank (K := GqBit),hd]
    simp [GqBit,Nat.card_eq_fintype_card,ZMod.card]
  have hdim : Module.finrank ℂ W = 2^k := F.finrank_eq.symm.trans (qgProjectorRank hχ k hk hc)
  let b := (stdOrthonormalBasis ℂ W).reindex (finCongr hdim)
  let B (i : Fin (2^k)) : GqVector n := (F.symm (b i)).val
  have hWF (w : W) : E.symm (F.symm w).val = w.val := by
    change (F (F.symm w)).val = w.val
    rw [F.apply_symm_apply]
  refine ⟨B,?_,?_⟩
  · intro i j
    have h := b.inner_eq_ite i j
    change inner ℂ (b i).val (b j).val = _ at h
    rw [← hWF (b i), ← hWF (b j)] at h
    have hc (x y : GqVector n) : inner ℂ (E.symm x) (E.symm y) = gqInner x y := by
      change inner ℂ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = _
      rw [EuclideanSpace.inner_toLp_toLp]
      simp [dotProduct,gqInner,mul_comm]
    simpa only [hc,B] using h
  · intro v
    rw [← qgProjectorRange hχ]
    constructor
    · intro hv
      let w := F ⟨v,hv⟩
      refine ⟨fun i => b.toBasis.repr w i,?_⟩
      intro a
      have he := b.toBasis.sum_repr w
      have hx := congrArg (fun z : W => (F.symm z).val a) he
      simpa [B,w,map_sum,map_smul,Pi.smul_apply,smul_eq_mul] using hx.symm
    · rintro ⟨a,ha⟩
      have hv : v = ∑ i, a i • B i := by
        funext x
        simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using ha x
      rw [hv]
      exact V.sum_mem (fun i _ => V.smul_mem (a i) (F.symm (b i)).property)

theorem qgWeightAddLe {n : ℕ} (u v : GqError n) : gqWeight (u+v) ≤ gqWeight u + gqWeight v := by
  classical
  let support (x : GqError n) := Finset.univ.filter fun i => x.1 i ≠ 0 ∨ x.2 i ≠ 0
  change (support (u+v)).card ≤ (support u).card + (support v).card
  have hs : support (u+v) ⊆ support u ∪ support v := by
    intro i hi
    by_contra hn
    have hu : u.1 i=0 ∧ u.2 i=0 := by
      have hh : i ∉ support u := fun h => hn (Finset.mem_union_left _ h)
      simpa [support] using hh
    have hv : v.1 i=0 ∧ v.2 i=0 := by
      have hh : i ∉ support v := fun h => hn (Finset.mem_union_right _ h)
      simpa [support] using hh
    simp [support,hu.1,hu.2,hv.1,hv.2] at hi
  exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

theorem qcoreProveEigenspaceCorrection : qcoreThm1b := by
  intro n k d S hk hd hdim his hdist χ hχ
  obtain ⟨B,hB,hspan⟩ := qgBasisOfCharacter S hk hdim hχ
  refine ⟨B,hB,hspan,?_⟩
  apply (qcoreProveQuantumCorrection n (2^k) S B χ (gqErrorsLe n ((d-1)/2))
    (by positivity) his hχ hB hspan).mpr
  intro e he f hf hdual
  by_contra hnonmem
  have he' : gqWeight e.2 ≤ (d-1)/2 := he
  have hf' : gqWeight f.2 ≤ (d-1)/2 := hf
  have hsum := qgWeightAddLe e.2 f.2
  exact hdist (e.2+f.2) hdual hnonmem (by omega)

noncomputable def qgPhiEquiv (n : ℕ) : GqError n ≃ₗ[GqBit] GqWord n :=
  LinearEquiv.ofBijective (gqLinearPhi n)
    ⟨fun _ _ h => (gqPhiLeftInverse _).symm.trans ((congrArg gqPhiInverse h).trans (gqPhiLeftInverse _)),
      fun w => ⟨gqPhiInverse w,gqPhiRightInverse w⟩⟩

noncomputable def qgCodeComapEquiv {n : ℕ} (C : Submodule GqBit (GqWord n)) :
    (C.comap (gqLinearPhi n)) ≃ₗ[GqBit] C :=
  { toFun := fun v => ⟨gqPhi v.val,v.property⟩
    invFun := fun v => ⟨gqPhiInverse v.val,show gqPhi (gqPhiInverse v.val) ∈ C by rw [gqPhiRightInverse]; exact v.property⟩
    left_inv := fun v => Subtype.ext (gqPhiLeftInverse v.val)
    right_inv := fun v => Subtype.ext (gqPhiRightInverse v.val)
    map_add' := fun x y => Subtype.ext (gqPhiAdd x.val y.val)
    map_smul' := fun r x => Subtype.ext ((gqLinearPhi n).map_smul r x.val) }

private theorem qgCodeComapDual {n : ℕ} (C : Submodule GqBit (GqWord n)) (x : GqError n) :
    gqDualMem (C.comap (gqLinearPhi n)) x ↔ gqFieldDualMem C (gqPhi x) := by
  constructor
  · intro h c hc
    have hs : gqPhiInverse c ∈ C.comap (gqLinearPhi n) := by
      change gqPhi (gqPhiInverse c) ∈ C
      rwa [gqPhiRightInverse]
    have ht := h (gqPhiInverse c) hs
    rw [gqPhiPair,gqPhiRightInverse] at ht
    exact ht
  · intro h y hy
    rw [gqPhiPair]
    exact h (gqPhi y) hy

private theorem qgCodeComapRank {n k : ℕ} (C : Submodule GqBit (GqWord n))
    (hc : Nat.card C = 2^k) : Module.finrank GqBit (C.comap (gqLinearPhi n)) = k := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  rw [(qgCodeComapEquiv C).finrank_eq]
  have h : 2^(Module.finrank GqBit C) = 2^k := by
    rw [Module.natCard_eq_pow_finrank (K := GqBit)] at hc
    simpa [GqBit,Nat.card_eq_fintype_card,ZMod.card] using hc
  exact pow_right_injective₀ (by decide : 0 < (2:ℕ)) (by decide : 2 ≠ (1:ℕ)) h

private theorem qgIsotropicRankLe {n : ℕ} (S : Submodule GqBit (GqError n))
    (hs : gqIsotropic S) : Module.finrank GqBit S ≤ n := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  let F := qgSympForm n
  have le : S ≤ F.orthogonal S := by
    intro v hv u hu
    exact hs u hu v hv
  have hl := Submodule.finrank_mono le
  have r : Module.finrank GqBit (F.orthogonal S) = Module.finrank GqBit (GqError n)-Module.finrank GqBit S :=
    LinearMap.BilinForm.finrank_orthogonal (K := GqBit) (V := GqError n) (B := F) (qgSympFormNondegenerate n) S
  have dim : Module.finrank GqBit (GqError n) = 2*n := by
    simp [GqError,GqBinary,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,two_mul]
  rw [r,dim] at hl
  omega

def qgQuantumDistanceCondition {n K : ℕ} (d : ℕ) (B : Fin K → GqVector n) : Prop :=
  ∀ r : GqError n, gqWeight r < d → ∃ c : ℂ, ∀ i j,
    gqInner (B i) (gqPauli r (B j)) = if i=j then c else 0

theorem qgBasisDistanceOfStabilizer {n K : ℕ} {S : Submodule GqBit (GqError n)}
    {χ : Fin 4 × GqError n → ℂ} (hχ : gqCharacter S χ) {B : Fin K → GqVector n}
    (hB : gqOrthBasis B) (hspan : gqSpans (gqEigenspace S χ) B)
    {d : ℕ} (hd : gqStabilizerDistance S d) : qgQuantumDistanceCondition d B := by
  classical
  intro r hr
  by_cases hD : gqDualMem S r
  · have hS : r ∈ S := by
      by_contra hno
      exact hd r hD hno (by omega)
    refine ⟨χ (0,r),?_⟩
    intro i j
    have hech := qgBasisMember hspan j (0,r) hS
    have he : gqPauli r (B j) = fun x => χ (0,r) * B j x := by
      funext x
      simpa only [qgPhaseZero] using hech x
    rw [he,qgInner_smul_right,hB]
    simp [mul_ite]
  · refine ⟨0,?_⟩
    intro i j
    have hnorm : gqInner (B i) (B i) = 1 := by simpa using hB i i
    rw [qgPauliOffDiagonalSpace hD hnorm (qgBasisMember hspan i) (qgBasisMember hspan j)]
    simp

def qgPrintedFieldToQuantum : Prop :=
  ∀ (n k d : ℕ) (C : Submodule GqBit (GqWord n)),
    0 < d → Nat.card C=2^k → (∀ c ∈ C, gqFieldDualMem C c) →
    (∀ c, gqFieldDualMem C c → c ∉ C → ¬ gqFieldWeight c ≤ d-1) →
    let S := C.comap (gqLinearPhi n)
    k ≤ n ∧ ∀ χ, gqCharacter S χ →
      ∃ B : Fin (2^(n-k)) → GqVector n, gqOrthBasis B ∧
        gqSpans (gqEigenspace S χ) B ∧ qgQuantumDistanceCondition d B ∧
        gqCorrects B (gqErrorsLe n ((d-1)/2))

theorem qgProvePrintedFieldToQuantum : qgPrintedFieldToQuantum := by
  intro n k d C hd hc horth hweight S
  have hdim : Module.finrank GqBit S = k := qgCodeComapRank C hc
  have hs : gqIsotropic S := by
    intro v hv
    exact (qgCodeComapDual C v).mpr (horth (gqPhi v) hv)
  have hl : k≤n := by simpa [hdim] using qgIsotropicRankLe S hs
  have hSD : gqStabilizerDistance S d := by
    intro v hv hnot hsmall
    exact hweight (gqPhi v) ((qgCodeComapDual C v).mp hv) hnot ((gqPhiWeight v) ▸ hsmall)
  refine ⟨hl,fun χ hχ => ?_⟩
  have hdimS : Module.finrank GqBit S = n-(n-k) := by omega
  obtain ⟨B,hob,hspan,hcor⟩ := qcoreProveEigenspaceCorrection n (n-k) d S (Nat.sub_le _ _) hd hdimS hs hSD χ hχ
  exact ⟨B,hob,hspan,qgBasisDistanceOfStabilizer hχ hob hspan hSD,hcor⟩


theorem qdpPauliLinearSquare {n : ℕ} (u : GqError n) (v : GqVector n) :
    qgPauliLinear u (qgPauliLinear u v) = gqPhase (gqDot u.2 u.1) • v := by
  funext x
  change gqPauli u (gqPauli u v) x = gqPhase (gqDot u.2 u.1)*v x
  rw [gqCompose,show u+u=0 from Prod.ext (gqAddSelf u.1) (gqAddSelf u.2)]
  simp [gqPauli,gqDot,gqPhase]

theorem qdpPauliLinearSquareRoot {n : ℕ} (u : GqError n) :
    ∃ a : ℂ, a^2=gqPhase (gqDot u.2 u.1) := by
  by_cases hs : gqDot u.2 u.1=0
  · exact ⟨1,by simp [gqPhase,hs]⟩
  · exact ⟨Complex.I,by simp [gqPhase,hs,Complex.I_sq]⟩

theorem qdpPauliLinearCommute {n : ℕ} {S : Submodule GqBit (GqError n)}
    (hS : gqIsotropic S) (s u : S) (v : GqVector n) :
    qgPauliLinear s.val (qgPauliLinear u.val v) = qgPauliLinear u.val (qgPauliLinear s.val v) := by
  funext x
  have h := gqComm 0 0 s.val u.val v x
  have hz (r : GqError n) (w : GqVector n) : gqPauliPhase 0 r w=gqPauli r w := by
    funext y
    simp [gqPauliPhase]
  simpa [hz,qgPauliLinear,hS s.val s.property u.val u.property,gqPhase] using h

theorem qdpPauliJointEigenvectorsList {n : ℕ} {S : Submodule GqBit (GqError n)}
    (hS : gqIsotropic S) (l : List S) :
    ∃ v : GqVector n, v≠0 ∧ ∀ u ∈ l, ∃ a : ℂ, qgPauliLinear u.val v=a•v := by
  induction l with
  | nil => exact ⟨fun _ => 1, fun hv => one_ne_zero (congrFun hv 0), by simp⟩
  | cons u tail ih =>
    obtain ⟨v,hv,hev⟩ := ih
    obtain ⟨a,ha⟩ := qdpPauliLinearSquareRoot u.val
    let A := qgPauliLinear u.val
    let w := A v+a•v
    by_cases hw : w=0
    · refine ⟨v,hv,?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl|hs'
      · refine ⟨-a,?_⟩
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left hw
      · exact hev s hs'
    · refine ⟨w,hw,?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl|hs'
      · refine ⟨a,?_⟩
        change A (A v+a•v)=a•(A v+a•v)
        rw [map_add,map_smul,qdpPauliLinearSquare,smul_add,smul_smul,← pow_two,ha,add_comm]
      · obtain ⟨b,hb⟩ := hev s hs'
        refine ⟨b,?_⟩
        change qgPauliLinear s.val (A v+a•v)=b•(A v+a•v)
        rw [map_add,map_smul,qdpPauliLinearCommute hS s u,hb,map_smul,smul_add,smul_comm a b]

theorem qdpPauliJointEigenvectors {n : ℕ} (S : Submodule GqBit (GqError n)) (hS : gqIsotropic S) :
    ∃ v : GqVector n, v≠0 ∧ ∀ u ∈ S, ∃ a : ℂ, qgPauliLinear u v=a•v := by
  classical
  letI : Fintype S := Fintype.ofFinite S
  let l : List S := (Finset.univ : Finset S).toList
  obtain ⟨v,hv,hev⟩ := qdpPauliJointEigenvectorsList hS l
  exact ⟨v,hv,fun u hu => hev ⟨u,hu⟩ (by simp [l])⟩

theorem qdpPauliPhaseProduct {n : ℕ} (e f : Fin 4 × GqError n) (v : GqVector n) :
    gqPauliPhase (gqGroupMultiply e f).1 (gqGroupMultiply e f).2 v =
      gqPauliPhase e.1 e.2 (gqPauliPhase f.1 f.2 v) := by
  have hI4 : Complex.I^4=1 := by
    rw [show 4=2*2 by decide,pow_mul,Complex.I_sq]
    norm_num
  have hmod (j : ℕ) : Complex.I^(j%4)=Complex.I^j :=
    pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hI4
  have hbit (b : GqBit) : Complex.I^(2*b.val)=gqPhase b := by
    rcases gqBitZOrO b with hb|hb
    · simp [hb,gqPhase]
    · simp [hb,gqPhase,show (1:GqBit).val=1 by decide,Complex.I_sq]
  funext x
  unfold gqPauliPhase gqGroupMultiply
  rw [gqPhasePauliScale,gqCompose]
  simp only [Fin.val_add, Fin.val_mk,hmod,pow_add,hbit]
  ring

theorem qdpPauliPhaseSmul {n : ℕ} (e : Fin 4 × GqError n) (c : ℂ) (v : GqVector n) :
    gqPauliPhase e.1 e.2 (c•v) = c•gqPauliPhase e.1 e.2 v := by
  funext x
  change Complex.I^e.1.val*gqPauli e.2 (fun y => c*v y) x =
    c*(Complex.I^e.1.val*gqPauli e.2 v x)
  rw [gqPhasePauliScale]
  ring

theorem qdpCharacterExists {n : ℕ} (S : Submodule GqBit (GqError n)) (hS : gqIsotropic S) :
    ∃ (χ : Fin 4 × GqError n → ℂ) (v : GqVector n), v≠0 ∧ gqCharacter S χ ∧ gqEigenspace S χ v := by
  classical
  obtain ⟨v,hv,hev⟩ := qdpPauliJointEigenvectors S hS
  have hph (e : Fin 4 × GqError n) (he : e.2∈S) :
      ∃ c : ℂ, gqPauliPhase e.1 e.2 v=c•v := by
    obtain ⟨a,ha⟩ := hev e.2 he
    exact ⟨Complex.I^e.1.val*a,by
      change (Complex.I^e.1.val:ℂ)•qgPauliLinear e.2 v = (Complex.I^e.1.val*a)•v
      rw [ha,smul_smul]⟩
  let χ (e : Fin 4 × GqError n) : ℂ := if he : e.2∈S then Classical.choose (hph e he) else 0
  have heχ (e : Fin 4 × GqError n) (he : e.2∈S) : gqPauliPhase e.1 e.2 v=χ e•v := by
    simpa [χ,he] using Classical.choose_spec (hph e he)
  have hinj := smul_left_injective ℂ hv
  have hcenter (a : Fin 4) : χ (a,0)=Complex.I^a.val := by
    apply hinj
    change χ (a,0)•v = (Complex.I^a.val:ℂ)•v
    rw [← heχ (a,0) S.zero_mem]
    funext x
    simp [gqPauliPhase,gqPauli,gqDot,gqPhase]
  refine ⟨χ,v,hv,⟨?_,?_,?_,?_⟩,?_⟩
  · simpa using hcenter 1
  · simpa using hcenter 0
  · intro e he hzero
    have hp := heχ e he
    rw [hzero,zero_smul] at hp
    change ((Complex.I^e.1.val:ℂ) • qgPauliLinear e.2 v) = 0 at hp
    have hz := (smul_eq_zero.mp hp).resolve_left (pow_ne_zero _ Complex.I_ne_zero)
    have hs := qdpPauliLinearSquare e.2 v
    rw [hz,map_zero] at hs
    exact hv ((smul_eq_zero.mp hs.symm).resolve_left (gqPhaseNe _))
  · intro e f he hf
    have hef : (gqGroupMultiply e f).2 ∈ S := S.add_mem he hf
    apply hinj
    change χ (gqGroupMultiply e f)•v = (χ e*χ f)•v
    rw [← heχ _ hef,qdpPauliPhaseProduct,heχ f hf,qdpPauliPhaseSmul,heχ e he,smul_smul,
      mul_comm (χ f)]
  · intro e he x
    exact congrFun (heχ e he) x



open scoped BigOperators

abbrev GcBit := ZMod 2
abbrev GcFour := GcBit × GcBit
abbrev GcWord (I : Type*) := I → GcFour

def gcOne : GcFour := (1, 0)
def gcOmega : GcFour := (0, 1)
def gcOmega2 : GcFour := (1, 1)

def gcMul (u v : GcFour) : GcFour :=
  (u.1 * v.1 + u.2 * v.2, u.1 * v.2 + u.2 * v.1 + u.2 * v.2)

def gcConj (u : GcFour) : GcFour := (u.1 + u.2, u.2)

def gcTracePair (u v : GcFour) : GcBit := u.1 * v.2 + u.2 * v.1

def gcHermFirst (u v : GcFour) : GcBit :=
  u.1 * (v.1 + v.2) + u.2 * v.2

def gcRot {I : Type*} (u : GcWord I) : GcWord I := fun i => gcMul gcOmega (u i)

def gcTraceDot {I : Type*} [Fintype I] (u v : GcWord I) : GcBit :=
  ∑ i, gcTracePair (u i) (v i)

def gcHermDot {I : Type*} [Fintype I] (u v : GcWord I) : GcFour :=
  (∑ i, gcHermFirst (u i) (v i), gcTraceDot u v)

def gcSupport {I : Type*} [Fintype I] (u : GcWord I) : Finset I :=
  Finset.univ.filter fun i => u i ≠ 0

def gcWeight {I : Type*} [Fintype I] (u : GcWord I) : ℕ := (gcSupport u).card

def gcAsSet {X : Type*} (C : Finset X) : Set X := {u | u ∈ C}

def gcAdditive {I : Type*} (C : Set (GcWord I)) : Prop :=
  0 ∈ C ∧ ∀ u ∈ C, ∀ v ∈ C, u + v ∈ C

def gcLinear {I : Type*} (C : Set (GcWord I)) : Prop :=
  gcAdditive C ∧ ∀ u ∈ C, gcRot u ∈ C

def gcDual {I : Type*} [Fintype I] (C : Set (GcWord I)) : Set (GcWord I) :=
  {u | ∀ v ∈ C, gcTraceDot u v = 0}

def gcSelfOrth {I : Type*} [Fintype I] (C : Set (GcWord I)) : Prop := C ⊆ gcDual C

def gcEven {I : Type*} [Fintype I] (C : Set (GcWord I)) : Prop :=
  ∀ u ∈ C, Even (gcWeight u)

lemma gcTraceRot (u v : GcFour) : gcTracePair u (gcMul gcOmega v) = gcHermFirst u v := by
  change u.1 * (0 * v.2 + 1 * v.1 + 1 * v.2) +
    u.2 * (0 * v.1 + 1 * v.2) = u.1 * (v.1 + v.2) + u.2 * v.2
  simp

def claim_3 : Prop :=
  ∀ (n : ℕ) (C : Set (GcWord (Fin n))), gcLinear C →
    (gcSelfOrth C ↔ ∀ u ∈ C, ∀ v ∈ C, gcHermDot u v = 0)

theorem prove_claim_3 : claim_3 := by
  intro n C hLin
  constructor
  · intro h u hu v hv
    have h1 := h hu v hv
    have h2 := h hu (gcRot v) (hLin.2 v hv)
    have heq : gcTraceDot u (gcRot v) = ∑ i, gcHermFirst (u i) (v i) := by
      unfold gcTraceDot gcRot
      simp only [gcTraceRot]
    rw [heq] at h2
    exact Prod.ext h2 h1
  · intro h u hu v hv
    exact congrArg Prod.snd (h u hu v hv)

def gcBitWeight (u : GcFour) : GcBit := if u = 0 then 0 else 1

lemma gcBitWeightAdd : ∀ u v : GcFour,
    gcBitWeight (u + v) = gcBitWeight u + gcBitWeight v + gcTracePair u v := by decide

lemma gcTracePairRot : ∀ u : GcFour, gcTracePair u (gcMul gcOmega u) = gcBitWeight u := by decide

lemma gcWeightCast {I : Type*} [Fintype I] (u : GcWord I) :
    (gcWeight u : GcBit) = ∑ i, gcBitWeight (u i) := by
  unfold gcWeight gcSupport
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp [gcBitWeight]

lemma gcWeightAdd {I : Type*} [Fintype I] (u v : GcWord I) :
    (gcWeight (u + v) : GcBit) = gcWeight u + gcWeight v + gcTraceDot u v := by
  simp only [gcWeightCast, gcTraceDot, Pi.add_apply, gcBitWeightAdd, Finset.sum_add_distrib]

lemma gcTraceDotRot {I : Type*} [Fintype I] (u : GcWord I) :
    gcTraceDot u (gcRot u) = (gcWeight u : GcBit) := by
  simp only [gcTraceDot, gcRot, gcTracePairRot, gcWeightCast]

lemma gcEvenCast (m : ℕ) : Even m ↔ (m : GcBit) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  exact even_iff_two_dvd

def claim_4 : Prop :=
  ∀ (n : ℕ) (C : Set (GcWord (Fin n))),
    (gcAdditive C → gcEven C → gcSelfOrth C) ∧
    (gcLinear C → gcSelfOrth C → gcEven C)

lemma gcEvenAdditiveOrth {I : Type*} [Fintype I] {C : Set (GcWord I)}
    (ha : gcAdditive C) (he : gcEven C) : gcSelfOrth C := by
  intro u hu v hv
  have h := gcWeightAdd u v
  rw [(gcEvenCast _).mp (he (u + v) (ha.2 u hu v hv)),
    (gcEvenCast _).mp (he u hu), (gcEvenCast _).mp (he v hv), zero_add, zero_add] at h
  exact h.symm

theorem prove_claim_4 : claim_4 := by
  intro n C
  refine ⟨fun ha he => gcEvenAdditiveOrth ha he, ?_⟩
  intro hl ho u hu
  have h := ho hu (gcRot u) (hl.2 u hu)
  change gcTraceDot u (gcRot u) = 0 at h
  rw [gcTraceDotRot] at h
  exact (gcEvenCast _).mpr h

def gcRestricted {I : Type*} (S : Set I) (u : GcWord I) : GcWord S :=
  fun i => u i.1

noncomputable def gcSelectWeight {I : Type*} [Fintype I] (S : Set I) (u : GcWord I) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => i ∈ S ∧ u i ≠ 0).card

noncomputable def gcSectionEven {I : Type*} [Fintype I] (S : Set I) (C : Set (GcWord I)) : Prop :=
  ∀ u ∈ C, Even (gcSelectWeight S u)

def gcDeleted {I : Type*} (S : Set I) (C : Set (GcWord I)) : Set (GcWord (↑(Sᶜ : Set I))) :=
  gcRestricted Sᶜ '' C

lemma gcRestrictWeight {I : Type*} [Fintype I] (S : Set I) [Fintype S]
    (u : GcWord I) :
    gcWeight (gcRestricted S u) = gcSelectWeight S u := by
  classical
  unfold gcWeight gcSupport gcSelectWeight
  symm
  apply Finset.card_bij (fun i hi => ⟨i, ((Finset.mem_filter.mp hi).2).1⟩)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2).2⟩
  · intro i hi j hj eq
    exact congrArg Subtype.val eq
  · intro i hi
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2,
      (Finset.mem_filter.mp hi).2⟩, rfl⟩

noncomputable def claim_26 : Prop := ∀ (n : ℕ) (C : Set (GcWord (Fin n)))
    (S : Set (Fin n)) [DecidablePred (fun i => i ∈ S)],
    gcLinear C → gcSelfOrth C → gcSectionEven S C → gcSelfOrth (gcDeleted S C)

theorem prove_claim_26 : claim_26 := by
  classical
  intro n C S hFinite hLin hOrth hEven
  have good : gcAdditive (gcRestricted S '' C) := by
    constructor
    · exact ⟨0, hLin.1.1, rfl⟩
    · rintro u ⟨a, ha, rfl⟩ v ⟨b, hb, rfl⟩
      exact ⟨a + b, hLin.1.2 a ha b hb, rfl⟩
  have eve : gcEven (gcRestricted S '' C) := by
    rintro u ⟨a, ha, rfl⟩
    rw [gcRestrictWeight]
    exact hEven a ha
  have small := gcEvenAdditiveOrth good eve
  unfold gcSelfOrth gcDual gcDeleted
  rintro u ⟨a, ha, rfl⟩ v ⟨b, hb, rfl⟩
  have z := hOrth ha b hb
  have zs := small ⟨a, ha, rfl⟩ (gcRestricted S b) ⟨b, hb, rfl⟩
  change (∑ i : Fin n, gcTracePair (a i) (b i)) = 0 at z
  change (∑ i : S, gcTracePair (a i) (b i)) = 0 at zs
  change (∑ i : (↑(Sᶜ : Set (Fin n))), gcTracePair (a i) (b i)) = 0
  have hp := Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ S) (fun i => gcTracePair (a i) (b i))
  rw [z, zs, zero_add] at hp
  exact hp



def gcSign (b : GcBit) : ℚ := if b = 0 then 1 else -1

lemma gcSignAdd (a b : GcBit) : gcSign (a+b) = gcSign a * gcSign b := by
  have cases : ∀ t : GcBit, t = 0 ∨ t = 1 := by decide
  have htwo : (1+1:GcBit) = 0 := by decide
  rcases cases a with rfl | rfl <;> rcases cases b with rfl | rfl <;>
    simp [gcSign, htwo]

lemma gcPairAdd (u v w : GcFour) :
    gcTracePair u (v + w) = gcTracePair u v + gcTracePair u w := by
  simp only [gcTracePair, Prod.fst_add, Prod.snd_add]
  ring

lemma gcDotAdd {I : Type*} [Fintype I] (u v w : GcWord I) :
    gcTraceDot u (v+w) = gcTraceDot u v + gcTraceDot u w := by
  simp only [gcTraceDot, Pi.add_apply, gcPairAdd, Finset.sum_add_distrib]

lemma gcSignSum {I : Type*} (f : I → GcBit) (s : Finset I) :
    gcSign (∑ i ∈ s, f i) = ∏ i ∈ s, gcSign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gcSign]
  | insert a t ha ih => simp [Finset.sum_insert ha, Finset.prod_insert ha, gcSignAdd, ih]

def gcElemMon (x y : ℚ) (u : GcFour) : ℚ := if u = 0 then x else y

def gcMon {I : Type*} [Fintype I] (x y : ℚ) (u : GcWord I) : ℚ :=
  ∏ i, gcElemMon x y (u i)

def gcEnumerator {I : Type*} [Fintype I] (C : Finset (GcWord I)) (x y : ℚ) : ℚ :=
  ∑ u ∈ C, gcMon x y u

lemma gcMonWeight {I : Type*} [Fintype I] (x y : ℚ) (u : GcWord I) :
    gcMon x y u = x ^ (Fintype.card I - gcWeight u) * y ^ gcWeight u := by
  classical
  unfold gcMon gcElemMon gcWeight gcSupport
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 1
  · rw [← Finset.card_univ]
    have he : (Finset.univ.filter fun i => u i = 0).card +
        (Finset.univ.filter fun i => u i ≠ 0).card = (Finset.univ : Finset I).card :=
      Finset.card_filter_add_card_filter_not _
    rw [← he, Nat.add_sub_cancel_right]

lemma gcZModTwoUniv : (Finset.univ : Finset GcBit) = {0, 1} := by decide

lemma gcElemFourSum (p : GcFour → ℚ) :
    (∑ a, p a) = p (0,0) + p (0,1) + (p (1,0) + p (1,1)) := by
  rw [Fintype.sum_prod_type]
  simp [gcZModTwoUniv, Finset.sum_insert]

lemma gcOneCoordinate (x y : ℚ) (c : GcFour) :
    (∑ a : GcFour, gcSign (gcTracePair a c) * gcElemMon x y a) =
      gcElemMon (x+3*y) (x-y) c := by
  rw [gcElemFourSum]
  have h : c = (0,0) ∨ c = (0,1) ∨ c = (1,0) ∨ c = (1,1) := by
    exact (show ∀ c : GcFour, c = (0,0) ∨ c = (0,1) ∨ c = (1,0) ∨ c = (1,1) by decide) c
  have htwo : (2:GcBit)=0 := by decide
  have hadd : (1+1:GcBit)=0 := by decide
  rcases h with e | e | e | e <;> rw [e] <;>
    simp [gcTracePair, gcSign, gcElemMon, Prod.ext_iff, hadd] <;> ring

lemma gcFourierProduct {I : Type*} [Fintype I] [DecidableEq I] (x y : ℚ) (c : GcWord I) :
    (∑ a : GcWord I, gcSign (gcTraceDot a c) * gcMon x y a) =
       gcMon (x+3*y) (x-y) c := by
  classical
  unfold gcMon gcTraceDot
  simp_rw [gcSignSum, ← Finset.prod_mul_distrib]
  have h := (Fintype.prod_sum (fun (i : I) (b : GcFour) =>
      gcSign (gcTracePair b (c i)) * gcElemMon x y b)).symm
  simpa only [gcOneCoordinate] using h

lemma gcTraceAddSelf : ∀ u : GcFour, u + u = 0 := by decide

lemma gcSumChar {I : Type*} [Fintype I] (C : Finset (GcWord I))
    (hC : gcAdditive (gcAsSet C)) (u : GcWord I) [Decidable (u ∈ gcDual (gcAsSet C))] :
    (∑ c ∈ C, gcSign (gcTraceDot u c)) =
      if u ∈ gcDual (gcAsSet C) then (C.card : ℚ) else 0 := by
  classical
  by_cases hd : u ∈ gcDual (gcAsSet C)
  · rw [if_pos hd]
    calc
      _ = ∑ _j ∈ C, (1 : ℚ) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [gcSign, hd j hj]
      _ = _ := by simp
  · rw [if_neg hd]
    have hne : ∃ c ∈ C, gcTraceDot u c ≠ 0 := by
      change ¬ (∀ c ∈ C, gcTraceDot u c = 0) at hd
      push_neg at hd
      exact hd
    obtain ⟨v, hv, hn⟩ := hne
    have hInv (c : GcWord I) : (c + v) + v = c := by
      funext i
      simp only [Pi.add_apply, add_assoc, gcTraceAddSelf, add_zero]
    have heq : (∑ c ∈ C, gcSign (gcTraceDot u c)) =
        ∑ c ∈ C, gcSign (gcTraceDot u (c+v)) := by
      symm
      refine Finset.sum_bij' (fun c _ => c+v) (fun c _ => c+v) ?_ ?_ ?_ ?_ ?_
      · intro c hc
        exact hC.2 c hc v hv
      · intro c hc
        exact hC.2 c hc v hv
      · intro c hc
        exact hInv c
      · intro c hc
        exact hInv c
      · intro c hc
        rfl
    have hflip : gcSign (gcTraceDot u v) = -1 := if_neg hn
    simp_rw [gcDotAdd, gcSignAdd, hflip, ← Finset.sum_mul] at heq
    linarith

noncomputable def gcDualEnum {I : Type*} [Fintype I] [DecidableEq I]
    (C : Finset (GcWord I)) : Finset (GcWord I) := by
  classical
  exact Finset.univ.filter fun u => u ∈ gcDual (gcAsSet C)

noncomputable def claim_5 : Prop :=
  ∀ (n k : ℕ) (C : Finset (GcWord (Fin n))), gcAdditive (gcAsSet C) →
    C.card = 2^k → ∀ x y : ℚ,
      gcEnumerator (gcDualEnum C) x y =
        (2^k : ℚ)⁻¹ * gcEnumerator C (x+3*y) (x-y)

theorem prove_claim_5 : claim_5 := by
  classical
  intro n k C hC hk x y
  have eq : gcEnumerator C (x+3*y) (x-y) =
      (C.card : ℚ) * gcEnumerator (gcDualEnum C) x y := calc
    _ = ∑ c ∈ C, ∑ a : GcWord (Fin n), gcSign (gcTraceDot a c) * gcMon x y a :=
      Finset.sum_congr rfl fun c _ => (gcFourierProduct x y c).symm
    _ = ∑ a : GcWord (Fin n), (∑ c ∈ C, gcSign (gcTraceDot a c)) * gcMon x y a := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      simp_rw [gcSumChar C hC, ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      unfold gcDualEnum gcEnumerator
      rw [Finset.mul_sum]
  have nz : (C.card : ℚ) ≠ 0 := by rw [hk, Nat.cast_pow]; positivity
  rw [eq, ← mul_assoc]
  change gcEnumerator (gcDualEnum C) x y = ((2^k : ℚ)⁻¹ * (C.card : ℚ)) * _
  rw [hk, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ (by simpa [hk] using nz), one_mul]


def gcMinOf {I : Type*} [Fintype I] (C : Set (GcWord I)) (d : ℕ) : Prop :=
  (∃ u ∈ C, u ≠ 0 ∧ gcWeight u = d) ∧
  ∀ u ∈ C, u ≠ 0 → d ≤ gcWeight u

def gcCodeOn {I : Type*} [Fintype I] (k d : ℕ) (C : Finset (GcWord I)) : Prop :=
  k ≤ Fintype.card I ∧
  gcAdditive (gcAsSet C) ∧ gcSelfOrth (gcAsSet C) ∧ C.card = 2^(Fintype.card I-k) ∧
  (∀ u ∈ gcDual (gcAsSet C), u ∉ C → d ≤ gcWeight u) ∧
  (k = 0 → gcDual (gcAsSet C) = gcAsSet C ∧ gcMinOf (gcAsSet C) d)

def gcPureAt {I : Type*} [Fintype I] (C : Finset (GcWord I)) (d : ℕ) : Prop :=
  ∀ u ∈ gcDual (gcAsSet C), u ≠ 0 → d ≤ gcWeight u

def gcCode (n k d : ℕ) : Prop :=
  ∃ C : Finset (GcWord (Fin n)), gcCodeOn k d C

def gcPureCode (n k d : ℕ) : Prop :=
  ∃ C : Finset (GcWord (Fin n)), gcCodeOn k d C ∧ gcPureAt C d

def gcLinearCode (n k d : ℕ) : Prop :=
  ∃ C : Finset (GcWord (Fin n)), gcCodeOn k d C ∧ gcLinear (gcAsSet C)

lemma gcWeightPos {I : Type*} [Fintype I] {u : GcWord I}
    (hu : u ≠ 0) : 0 < gcWeight u := by
  classical
  unfold gcWeight gcSupport
  apply Finset.card_pos.mpr
  by_contra! all
  have hz : ∀ i, u i = 0 := by
    intro i
    by_contra h
    have hi : i ∈ Finset.univ.filter (fun j => u j ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    simpa [all] using hi
  exact hu (funext hz)

lemma gcFullPureCode (n : ℕ) (hn : 0 < n) : gcPureCode n n 1 := by
  classical
  let C : Finset (GcWord (Fin n)) := {0}
  have hOrth : gcSelfOrth (gcAsSet C) := by
    intro u hu v hv
    have eu : u = 0 := Finset.mem_singleton.mp hu
    have ev : v = 0 := Finset.mem_singleton.mp hv
    subst u
    subst v
    simp [gcTraceDot, gcTracePair]
  refine ⟨C, ⟨by simp, ?_, hOrth, by simp [C], ?_, by omega⟩, ?_⟩
  · constructor
    · exact Finset.mem_singleton_self _
    · intro u hu v hv
      have eu : u = 0 := Finset.mem_singleton.mp hu
      have ev : v = 0 := Finset.mem_singleton.mp hv
      simp [gcAsSet,C,eu,ev]
  · intro u _ h
    exact gcWeightPos (fun e => h (Finset.mem_singleton.mpr e))
  · exact fun u _ hu => gcWeightPos hu

def claim_6 : Prop :=
  ∀ (n k d : ℕ) (C : Finset (GcWord (Fin n))), gcCodeOn k d C →
      (0 < k → gcCode (n+1) k d) ∧
      (gcPureAt C d → 2 ≤ n → gcCode (n-1) (k+1) (d-1)) ∧
      ((1 < k ∨ k = 1 ∧ gcPureAt C d) → gcCode n (k-1) d) ∧
      (2 ≤ n → gcCode (n-1) k (d-1)) ∧
      (2 ≤ n → (∃ u ∈ C, gcWeight u = 1) → gcCode (n-1) k d)

theorem refute_claim_6 : ¬ claim_6 := by
  intro h
  obtain ⟨C,hC,hCp⟩ := gcFullPureCode 2 (by decide)
  obtain ⟨B,hB⟩ : gcCode 1 3 0 := (h 2 2 1 C hC).2.1 hCp (by decide)
  have impossible : 3 ≤ Fintype.card (Fin 1) := hB.1
  simpa using impossible

abbrev gcBinaryWord (n : ℕ) := Fin n → GcBit

def gcBinaryDot {n : ℕ} (a b : gcBinaryWord n) : GcBit :=
  ∑ i, a i * b i

def gcBinarySupport {n : ℕ} (u : GcWord (Fin n)) : gcBinaryWord n :=
  fun i => gcBitWeight (u i)

def gcBinaryWeight {n : ℕ} (a : gcBinaryWord n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => a i ≠ 0).card

def claim_7 : Prop :=
  ∀ (n k d : ℕ) (C : Finset (GcWord (Fin n))), gcCodeOn k d C → gcLinear (gcAsSet C) →
  ∀ (m : ℕ) (a : gcBinaryWord n), gcBinaryWeight a = m →
    (∀ u ∈ C, gcBinaryDot a (gcBinarySupport u) = 0) →
    ∃ k' d', k-m ≤ k' ∧ d ≤ d' ∧ gcLinearCode (n-m) k' d'

def claim_8 : Prop :=
  ∀ n₁ k₁ d₁ n₂ k₂ d₂ : ℕ,
    gcCode n₁ k₁ d₁ → gcCode n₂ k₂ d₂ → k₂ ≤ n₁ →
      ∃ d, min d₁ (d₁+d₂-k₂) ≤ d ∧ gcCode (n₁+n₂-k₂) k₁ d

def gcBinaryAdditive {n : ℕ} (C : Set (gcBinaryWord n)) : Prop :=
  0 ∈ C ∧ ∀ a ∈ C, ∀ b ∈ C, a + b ∈ C

def gcBinaryDual {n : ℕ} (C : Set (gcBinaryWord n)) : Set (gcBinaryWord n) :=
  {u | ∀ v ∈ C, gcBinaryDot u v = 0}

def gcCSSWord {n : ℕ} (a b : gcBinaryWord n) : GcWord (Fin n) :=
  fun i => gcMul gcOmega (a i, 0) + gcMul gcOmega2 (b i, 0)

def gcCSSSet {n : ℕ} (C D : Set (gcBinaryWord n)) : Set (GcWord (Fin n)) :=
  {u | ∃ a ∈ C, ∃ b ∈ D, u = gcCSSWord a b}

def gcCSSDistance {n : ℕ} (R S : Set (gcBinaryWord n)) (d : ℕ) : Prop :=
  (∀ a ∈ R, d ≤ gcBinaryWeight a) ∧
  (∀ a ∈ S, d ≤ gcBinaryWeight a) ∧
  ∃ a, (a ∈ R ∨ a ∈ S) ∧ gcBinaryWeight a = d

def claim_9 : Prop :=
  ∀ (n k₁ k₂ : ℕ) (C₁ C₂ : Finset (gcBinaryWord n)),
    gcBinaryAdditive (gcAsSet C₁) → gcBinaryAdditive (gcAsSet C₂) → C₁ ⊆ C₂ →
    C₁.card = 2^k₁ → C₂.card = 2^k₂ →
      ∃ (d : ℕ) (C : Finset (GcWord (Fin n))),
        gcAsSet C = gcCSSSet (gcAsSet C₁) (gcBinaryDual (gcAsSet C₂)) ∧
        gcCSSDistance (gcAsSet C₂ \ gcAsSet C₁)
          (gcBinaryDual (gcAsSet C₁) \ gcBinaryDual (gcAsSet C₂)) d ∧ gcCodeOn (k₂-k₁) d C

def gcSimplexWord {m : ℕ} (a : gcBinaryWord m) : GcWord (gcBinaryWord m) :=
  fun i => (gcBinaryDot a i, 0)

def gcSimplexGenerated {m : ℕ} (f : gcBinaryWord m ≃+ gcBinaryWord m) (u : GcWord (gcBinaryWord m)) : Prop :=
  ∃ (a : gcBinaryWord m) (s t : GcBit), ∀ i,
      u i = gcSimplexWord a i + gcMul gcOmega (gcSimplexWord (f a) i) + (s,t)

noncomputable def claim_10 : Prop :=
  ∀ (m : ℕ) (f : gcBinaryWord m ≃+ gcBinaryWord m),
    0 < m → (∀ a : gcBinaryWord m, f a = a → a = 0) →
    ∃ C : Finset (GcWord (gcBinaryWord m)),
      (∀ u : GcWord (gcBinaryWord m), u ∈ C ↔ gcSimplexGenerated f u) ∧
      C.card = 2^(m+2) ∧ gcCodeOn (2^m-m-2) 3 C

def gcHammingLength (m : ℕ) : ℕ :=
  if Even m then ∑ i ∈ Finset.range (m/2+1), 2^(2*i)
  else ∑ i ∈ Finset.Icc 1 ((m-1)/2), 2^(2*i+1)

def claim_11 : Prop :=
  ∀ m : ℕ, 2 ≤ m → gcCode (gcHammingLength m) (gcHammingLength m-m-2) 3

def gcDoubledLowerStatement : Prop :=
  ∀ (n k₁ k₂ d₁ d₂ delta : ℕ) (C₁ C₂ : Finset (GcWord (Fin n))),
    gcCodeOn k₁ d₁ C₁ → gcPureAt C₁ d₁ → gcCodeOn k₂ d₂ C₂ → gcPureAt C₂ d₂ →
    C₁ ⊆ C₂ → gcMinOf (gcAsSet C₂) delta → gcPureCode (2*n) (k₁-k₂) (min (2*d₁) delta)


theorem refute_claim_9 : ¬ claim_9 := by
  classical
  intro h
  let X : Finset (gcBinaryWord 1) := {0}
  have ax : gcBinaryAdditive (gcAsSet X) := by
    refine ⟨Finset.mem_singleton_self _, ?_⟩
    intro a ha b hb
    have ha0 := Finset.mem_singleton.mp ha
    have hb0 := Finset.mem_singleton.mp hb
    simp [gcAsSet, X, ha0, hb0]
  obtain ⟨d,C,_,hd,_⟩ := h 1 0 0 X X ax ax (Finset.Subset.rfl) (by simp [X]) (by simp [X])
  obtain ⟨a, ha | ha, _⟩ := hd.2.2
  · exact ha.2 ha.1
  · exact ha.2 ha.1

noncomputable def gcRepeatTwo : Finset (GcWord (Fin 2)) := by
  classical
  exact Finset.univ.image fun a : GcFour => (fun _ => a)

lemma gcRepeatMember (u : GcWord (Fin 2)) : u ∈ gcRepeatTwo ↔ u 0 = u 1 := by
  classical
  unfold gcRepeatTwo
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨a, _, rfl⟩
    rfl
  · intro h
    apply Finset.mem_image.mpr
    refine ⟨u 0, Finset.mem_univ _, ?_⟩
    funext i
    fin_cases i
    · rfl
    · exact h

lemma gcAddBitZero : ∀ a b : GcBit, a + b = 0 ↔ a = b := by decide

lemma gcRepeatDual : gcDual (gcAsSet gcRepeatTwo) = gcAsSet gcRepeatTwo := by
  ext u
  change (∀ v ∈ gcAsSet gcRepeatTwo, gcTraceDot u v = 0) ↔ u ∈ gcRepeatTwo
  rw [gcRepeatMember]
  constructor
  · intro h
    have hb := h (fun _ => gcOne) ((gcRepeatMember _).mpr rfl)
    have ha := h (fun _ => gcOmega) ((gcRepeatMember _).mpr rfl)
    change gcTraceDot u (fun _ => gcOne) = 0 at hb
    change gcTraceDot u (fun _ => gcOmega) = 0 at ha
    simp [gcTraceDot, Fin.sum_univ_two, gcTracePair, gcOne] at hb
    simp [gcTraceDot, Fin.sum_univ_two, gcTracePair, gcOmega] at ha
    exact Prod.ext ((gcAddBitZero _ _).mp ha) ((gcAddBitZero _ _).mp hb)
  · intro hu v hv
    have vv := (gcRepeatMember _).mp hv
    rw [gcTraceDot, Fin.sum_univ_two, hu, vv]
    exact (gcAddBitZero _ _).mpr rfl

lemma gcRepeatCard : gcRepeatTwo.card = 4 := by
  classical
  unfold gcRepeatTwo
  rw [Finset.card_image_of_injective _ (fun a b e => congrFun e (0 : Fin 2))]
  decide

lemma gcRepeatLinear : gcLinear (gcAsSet gcRepeatTwo) := by
  constructor
  · constructor
    · exact (gcRepeatMember _).mpr rfl
    · intro a ha b hb
      exact (gcRepeatMember _).mpr (congrArg₂ (·+·) ((gcRepeatMember _).mp ha) ((gcRepeatMember _).mp hb))
  · intro a ha
    exact (gcRepeatMember _).mpr (congrArg (gcMul gcOmega) ((gcRepeatMember _).mp ha))

lemma gcRepeatNonzeroWeight {u : GcWord (Fin 2)} (h : u ∈ gcRepeatTwo) (ne : u ≠ 0) :
    gcWeight u = 2 := by
  classical
  have hconst := (gcRepeatMember _).mp h
  have h0 : u 0 ≠ 0 := by
    intro eq
    apply ne
    funext j
    fin_cases j
    · exact eq
    · simpa using hconst.symm.trans eq
  have every (i : Fin 2) : u i ≠ 0 := by
    fin_cases i
    · exact h0
    · exact hconst ▸ h0
  simp [gcWeight, gcSupport, every]

lemma gcRepeatCode : gcCodeOn 0 2 gcRepeatTwo := by
  refine ⟨by omega, gcRepeatLinear.1, ?_, by simp [gcRepeatCard], ?_, fun _ => ?_⟩
  · simpa [gcSelfOrth, gcRepeatDual]
  · intro u hu hn
    rw [gcRepeatDual] at hu
    exact False.elim (hn hu)
  · refine ⟨gcRepeatDual, ⟨?_, ?_⟩⟩
    · let u : GcWord (Fin 2) := fun _ => gcOne
      have hu : u ∈ gcRepeatTwo := (gcRepeatMember _).mpr rfl
      have ne : u ≠ 0 := by
        intro hz
        have h := congrFun hz (0 : Fin 2)
        exact (show gcOne ≠ 0 by decide) h
      exact ⟨u, hu, ne, gcRepeatNonzeroWeight hu ne⟩
    · intro u hu hn
      exact (gcRepeatNonzeroWeight hu hn).ge

theorem refute_claim_7 : ¬ claim_7 := by
  intro h
  let a : gcBinaryWord 2 := fun _ => 1
  have hw : gcBinaryWeight a = 2 := by decide
  have hd (u : GcWord (Fin 2)) (hu : u ∈ gcRepeatTwo) :
      gcBinaryDot a (gcBinarySupport u) = 0 := by
    rw [gcBinaryDot, Fin.sum_univ_two]
    have hconst := (gcRepeatMember _).mp hu
    simp [a,gcBinarySupport,hconst,gcAddBitZero]
  obtain ⟨k,d,_,_,C,hC,_⟩ := h 2 0 2 gcRepeatTwo gcRepeatCode gcRepeatLinear 2 a hw hd
  have hk : k = 0 := by
    have cap : k ≤ Fintype.card (Fin 0) := hC.1
    simpa using cap
  obtain ⟨u,_,hne,_⟩ := (hC.2.2.2.2.2 hk).2.1
  exact hne (funext fun i => Fin.elim0 i)


def gcRotate2 (a : gcBinaryWord 2) : gcBinaryWord 2 :=
  fun i => if i.val = 0 then a 1 else a 0 + a 1

def gcRotate2Inv (a : gcBinaryWord 2) : gcBinaryWord 2 :=
  fun i => if i.val = 0 then a 0 + a 1 else a 0

def gcAuto2 : gcBinaryWord 2 ≃+ gcBinaryWord 2 where
  toFun := gcRotate2
  invFun := gcRotate2Inv
  left_inv := by decide
  right_inv := by decide
  map_add' := by decide

def gcSmallA : gcBinaryWord 2 := fun i => if i.val = 0 then 0 else 1
def gcSmallB : gcBinaryWord 2 := fun i => if i.val = 0 then 1 else 0

def gcSampleSmall (a : gcBinaryWord 2) : GcWord (gcBinaryWord 2) := fun i =>
  gcSimplexWord a i + gcMul gcOmega (gcSimplexWord (gcAuto2 a) i) + (0,0)

theorem refute_claim_10 : ¬ claim_10 := by
  classical
  intro h
  have fixed : ∀ a : gcBinaryWord 2, gcAuto2 a = a → a = 0 := by decide
  obtain ⟨C,hC,_,hc⟩ := h 2 gcAuto2 (by decide) fixed
  have aC : gcSampleSmall gcSmallA ∈ C := (hC _).mpr ⟨gcSmallA,0,0,fun _ => rfl⟩
  have bC : gcSampleSmall gcSmallB ∈ C := (hC _).mpr ⟨gcSmallB,0,0,fun _ => rfl⟩
  have eq : gcTraceDot (gcSampleSmall gcSmallA) (gcSampleSmall gcSmallB) = 1 := by decide
  have bad := hc.2.2.1 aC _ bC
  exact (show (1:GcBit) ≠ 0 by decide) (eq.symm.trans bad)



def gcRightShift {α : Type*} {m : ℕ} (wrap : α → α) (u : Fin (m+1) → α) :
    Fin (m+1) → α :=
  Fin.cons (wrap (u (Fin.last m))) (fun i => u i.castSucc)

def gcConstaClosed {m : ℕ} (κ : GcFour) (C : Set (GcWord (Fin (m+1)))) : Prop :=
  ∀ u ∈ C, gcRightShift (gcMul κ) u ∈ C

def gcConjuClosed {m : ℕ} (C : Set (GcWord (Fin (m+1)))) : Prop :=
  ∀ u ∈ C, gcRightShift gcConj u ∈ C

def gcGenerated (m : ℕ) (κ : GcFour) (g : GcWord (Fin (m+1))) :
    Set (GcWord (Fin (m+1))) :=
  ⋂₀ {C | gcLinear C ∧ gcConstaClosed κ C ∧ g ∈ C}

def gcDagger {m : ℕ} (κ : GcFour) (g : GcWord (Fin (m+1))) : GcWord (Fin (m+1)) :=
  fun j => if h : j.val = 0 then gcMul κ (gcConj (g j))
    else gcConj (g ⟨m+1-j.val, by omega⟩)

def gcRemainderCoeff {m : ℕ} (κ : GcFour) (g h : GcWord (Fin (m+1)))
    (i : Fin (m+1)) : GcFour :=
  ∑ j : Fin (m+1), ∑ l : Fin (m+1),
    if (j.val+l.val) % (m+1) = i.val then
      if m+1 ≤ j.val+l.val then gcMul κ (gcMul (g j) (h l)) else gcMul (g j) (h l)
    else 0

abbrev GcBinPoly := Polynomial GcBit
abbrev GcPoly := GcBinPoly × GcBinPoly

noncomputable def gcPolyMul (f g : GcPoly) : GcPoly :=
  (f.1*g.1+f.2*g.2, f.1*g.2+f.2*g.1+f.2*g.2)

noncomputable def gcPolyTerms {n : ℕ} (u : GcWord (Fin n)) : GcPoly :=
  (∑ j, Polynomial.monomial j.val (u j).1, ∑ j, Polynomial.monomial j.val (u j).2)

noncomputable def gcConstaMod (n : ℕ) (κ : GcFour) : GcPoly :=
  (Polynomial.X^n - Polynomial.C κ.1, - Polynomial.C κ.2)

noncomputable def claim_13 : Prop :=
  ∀ (m : ℕ) (κ : GcFour) (g : GcWord (Fin (m+1))) (C : Set (GcWord (Fin (m+1)))),
    Odd (m+1) → κ ≠ 0 → gcLinear C → gcConstaClosed κ C → C = gcGenerated m κ g →
    (∃ h : GcPoly, gcPolyMul (gcPolyTerms g) h = gcConstaMod (m+1) κ) →
      (gcSelfOrth C ↔ ∀ j : Fin (m+1), gcRemainderCoeff κ g (gcDagger κ g) j = 0)

noncomputable def gcBinMod (n : ℕ) : GcBinPoly := Polynomial.X^n - 1

def gcBinCongruent (f g modulus : GcBinPoly) : Prop := modulus ∣ f-g

noncomputable def gcCyclicRep {m : ℕ} (C : Finset (GcWord (Fin (m+1))))
    (k : ℕ) (p q r : GcBinPoly) : Prop :=
  let modulus := gcBinMod (m+1)
  p ∣ modulus ∧ r ∣ modulus ∧
  r ∣ q*(modulus /ₘ p) ∧ k=2*(m+1)-p.natDegree-r.natDegree ∧
  ∀ u : GcWord (Fin (m+1)), u ∈ C ↔ ∃ a b : GcBinPoly,
    gcBinCongruent (gcPolyTerms u).1 (a*q+b*r) modulus ∧
    gcBinCongruent (gcPolyTerms u).2 (a*p) modulus

noncomputable def gcReciprocalArg (n : ℕ) (f : GcBinPoly) : GcBinPoly :=
  f.comp (Polynomial.X^(n-1))

noncomputable def claim_14 : Prop :=
  ∀ (m k : ℕ) (C : Finset (GcWord (Fin (m+1)))), gcAdditive (gcAsSet C) →
    gcConstaClosed gcOne (gcAsSet C) → C.card = 2^k →
      (∃ p q r, gcCyclicRep C k p q r) ∧
      (∀ p q r p' q' r', gcCyclicRep C k p q r → gcCyclicRep C k p' q' r' →
        p' = p ∧ r'=r ∧ gcBinCongruent q' q r) ∧
      (∀ p q r, gcCyclicRep C k p q r →
        (gcSelfOrth (gcAsSet C) ↔
          gcBinCongruent (p*gcReciprocalArg (m+1) r) 0 (gcBinMod (m+1)) ∧
          gcBinCongruent (gcReciprocalArg (m+1) p*r) 0 (gcBinMod (m+1)) ∧
          gcBinCongruent (p*gcReciprocalArg (m+1) q) (gcReciprocalArg (m+1) p*q) (gcBinMod (m+1))))

def gcTraceTwin {n : ℕ} (u : GcWord (Fin n)) : gcBinaryWord n × gcBinaryWord n :=
  (fun i => (gcMul gcOmega (u i)).2, fun i => (gcMul gcOmega2 (u i)).2)

def gcTwinRotate {m : ℕ} (u : gcBinaryWord (m+1) × gcBinaryWord (m+1)) :
    gcBinaryWord (m+1) × gcBinaryWord (m+1) :=
  (Fin.cons (u.2 (Fin.last m)) (fun i => u.1 i.castSucc),
   Fin.cons (u.1 (Fin.last m)) (fun i => u.2 i.castSucc))

def gcTwinDot {n : ℕ} (u v : gcBinaryWord n × gcBinaryWord n) : GcBit :=
  ∑ i, (u.1 i*v.1 i+u.2 i*v.2 i)

def gcConjWord {I : Type*} (u : GcWord I) : GcWord I := fun i => gcConj (u i)

lemma gcTwinFirstConj : ∀ a : GcFour, (gcMul gcOmega (gcConj a)).2 = (gcMul gcOmega2 a).2 := by decide
lemma gcTwinSecondConj : ∀ a : GcFour, (gcMul gcOmega2 (gcConj a)).2 = (gcMul gcOmega a).2 := by decide
lemma gcConjInvol : ∀ a : GcFour, gcConj (gcConj a) = a := by decide

lemma gcConjTwinRotate {m : ℕ} (u : GcWord (Fin (m+1))) :
    gcTraceTwin (gcRightShift gcConj u) = gcTwinRotate (gcTraceTwin u) := by
  apply Prod.ext
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact gcTwinFirstConj _
    · rfl
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact gcTwinSecondConj _
    · rfl

lemma gcMulTraceAdd : ∀ a b c : GcFour,
    (gcMul a (b+c)).2 = (gcMul a b).2 + (gcMul a c).2 := by decide

lemma gcTraceTwinAdd {n : ℕ} (u v : GcWord (Fin n)) :
    gcTraceTwin (u+v) = gcTraceTwin u + gcTraceTwin v := by
  apply Prod.ext <;> funext i <;> exact gcMulTraceAdd _ _ _

lemma gcTraceMixed : ∀ a b : GcFour,
    (gcMul gcOmega a).2 * (gcMul gcOmega (gcConj b)).2 +
    (gcMul gcOmega2 a).2 * (gcMul gcOmega2 (gcConj b)).2 =
    gcTracePair a b := by decide

lemma gcTraceSwapDot {n : ℕ} (u v : GcWord (Fin n)) :
    gcTwinDot (gcTraceTwin u) (gcTraceTwin (gcConjWord v)) = gcTraceDot u v := by
  exact Finset.sum_congr rfl fun i _ => gcTraceMixed (u i) (v i)

def gcAdvance {m : ℕ} (u : GcWord (Fin (m+1))) (t : ℕ) (ht : t ≤ m+1) :
    GcWord (Fin (m+1)) :=
  fun i => if h : i.val < t then gcConj (u ⟨m+1+i.val-t, by omega⟩)
    else u ⟨i.val-t, by omega⟩

lemma gcAdvanceZero {m : ℕ} (u : GcWord (Fin (m+1))) : gcAdvance u 0 (by omega) = u := by
  funext i
  simp [gcAdvance]

lemma gcAdvanceAll {m : ℕ} (u : GcWord (Fin (m+1))) :
    gcAdvance u (m+1) le_rfl = gcConjWord u := by
  funext i
  rw [gcAdvance, dif_pos i.isLt]
  unfold gcConjWord
  congr 2
  exact Fin.ext (by change m+1+i.val-(m+1)=i.val; omega)

lemma gcAdvanceStep {m t : ℕ} (u : GcWord (Fin (m+1))) (ht : t < m+1) :
    gcRightShift gcConj (gcAdvance u t ht.le) = gcAdvance u (t+1) (by omega) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change gcConj (gcAdvance u t ht.le (Fin.last m)) = gcAdvance u (t+1) (by omega) 0
    unfold gcAdvance
    rw [dif_neg (show ¬ (Fin.last m).val < t by simp; omega),
      dif_pos (show (0 : Fin (m+1)).val < t+1 by simp)]
    apply congrArg gcConj
    apply congrArg u
    exact Fin.ext (by simp <;> omega)
  · change gcAdvance u t ht.le j.castSucc = gcAdvance u (t+1) (by omega) j.succ
    by_cases hj : j.val < t
    · rw [gcAdvance, gcAdvance, dif_pos (show j.castSucc.val < t from hj),
        dif_pos (show j.succ.val < t+1 by simp; omega)]
      apply congrArg gcConj
      apply congrArg u
      exact Fin.ext (by simp <;> omega)
    · rw [gcAdvance, gcAdvance, dif_neg (show ¬ j.castSucc.val < t from hj),
        dif_neg (show ¬ j.succ.val < t+1 by simp; omega)]
      apply congrArg u
      exact Fin.ext (by simp <;> omega)

lemma gcClosedConj {m : ℕ} {C : Set (GcWord (Fin (m+1)))} (hC : gcConjuClosed C)
    {u : GcWord (Fin (m+1))} (hu : u ∈ C) : gcConjWord u ∈ C := by
  have steps (t : ℕ) (ht : t ≤ m+1) : gcAdvance u t ht ∈ C := by
    induction t with
    | zero => rw [gcAdvanceZero]; exact hu
    | succ t ih =>
        rw [← gcAdvanceStep u (show t < m+1 by omega)]
        exact hC _ (ih (by omega))
  rw [← gcAdvanceAll]
  exact steps (m+1) le_rfl

def claim_15 : Prop :=
  ∀ (m k : ℕ) (C : Finset (GcWord (Fin (m+1)))), gcAdditive (gcAsSet C) →
    gcConjuClosed (gcAsSet C) → C.card = 2^k →
      let D := gcTraceTwin '' gcAsSet C
      (0 ∈ D ∧ ∀ a ∈ D, ∀ b ∈ D, a+b ∈ D) ∧ (∀ a ∈ D, gcTwinRotate a ∈ D) ∧
      ((∀ a ∈ D, ∀ b ∈ D, gcTwinDot a b = 0) ↔ gcSelfOrth (gcAsSet C))

theorem prove_claim_15 : claim_15 := by
  intro m k C hAdd hC _
  refine ⟨⟨⟨0,hAdd.1,rfl⟩,?_⟩, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v,hv,rfl⟩
    exact ⟨u+v,hAdd.2 u hu v hv,gcTraceTwinAdd u v⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨gcRightShift gcConj u,hC u hu,gcConjTwinRotate u⟩
  · constructor
    · intro hb u hu v hv
      rw [← gcTraceSwapDot]
      exact hb (gcTraceTwin u) ⟨u,hu,rfl⟩ (gcTraceTwin (gcConjWord v))
        ⟨gcConjWord v,gcClosedConj hC hv,rfl⟩
    · intro hs _ hu _ hv
      rcases hu with ⟨u,hu,rfl⟩
      rcases hv with ⟨v,hv,rfl⟩
      have h := hs hu (gcConjWord v) (gcClosedConj hC hv)
      have hInv : gcConjWord (gcConjWord v) = v := funext fun i => gcConjInvol (v i)
      change gcTraceDot u (gcConjWord v) = 0 at h
      rw [← gcTraceSwapDot, hInv] at h
      exact h


def gcTraceScalar (a : GcFour) (b : GcBit) : GcFour := (a.1*b, a.2*b)

def gcPrintedTraceInverse (u : GcFour) : GcFour :=
  gcTraceScalar gcOmega (gcMul gcOmega u).2 + gcTraceScalar gcOmega2 (gcMul gcOmega u).2

def claim_65 : Prop := ∀ u : GcFour, gcPrintedTraceInverse u = u

theorem refute_claim_65 : ¬ claim_65 := by
  intro h
  have test : gcPrintedTraceInverse gcOmega ≠ gcOmega := by decide
  exact test (h gcOmega)

theorem gcTraceInverseCorrect : ∀ u : GcFour,
    gcTraceScalar gcOmega (gcMul gcOmega u).2 +
    gcTraceScalar gcOmega2 (gcMul gcOmega2 u).2 = u := by decide

def gcJoin {I J : Type*} (u : GcWord I) (v : GcWord J) : GcWord (I ⊕ J) :=
  Sum.elim u v

def gcLeft {I J : Type*} (w : GcWord (I ⊕ J)) : GcWord I :=
  fun i => w (Sum.inl i)

def gcRight {I J : Type*} (w : GcWord (I ⊕ J)) : GcWord J :=
  fun j => w (Sum.inr j)

lemma gcJoinSplit {I J : Type*} (u : GcWord (I ⊕ J)) :
    gcJoin (gcLeft u) (gcRight u) = u := by
  funext i
  cases i <;> rfl

def gcJoinEmbed (I J : Type*) : (GcWord I × GcWord J) ↪ GcWord (I ⊕ J) where
  toFun w := gcJoin w.1 w.2
  inj' := by
    intro a b h
    apply Prod.ext
    · exact congrArg gcLeft h
    · exact congrArg gcRight h

def gcDirect {I J : Type*} (C : Finset (GcWord I)) (D : Finset (GcWord J)) :
    Finset (GcWord (I ⊕ J)) :=
  (C.product D).map (gcJoinEmbed I J)

lemma gcDirectMember {I J : Type*} (C : Finset (GcWord I)) (D : Finset (GcWord J))
    (w : GcWord (I ⊕ J)) :
    w ∈ gcDirect C D ↔ gcLeft w ∈ C ∧ gcRight w ∈ D := by
  simp only [gcDirect, Finset.mem_map]
  constructor
  · rintro ⟨⟨u,v⟩, hm, rfl⟩
    exact Finset.mem_product.mp hm
  · intro h
    exact ⟨(gcLeft w,gcRight w), Finset.mem_product.mpr h, gcJoinSplit w⟩

lemma gcDotSplit {I J : Type*} [Fintype I] [Fintype J] (u v : GcWord (I ⊕ J)) :
    gcTraceDot u v = gcTraceDot (gcLeft u) (gcLeft v) + gcTraceDot (gcRight u) (gcRight v) := by
  exact Fintype.sum_sum_type _

lemma gcTraceRightZero {I : Type*} [Fintype I] (u : GcWord I) : gcTraceDot u 0 = 0 := by
  simp [gcTraceDot,gcTracePair]

lemma gcWeightIndicator {I : Type*} [Fintype I] (u : GcWord I) :
    gcWeight u = ∑ i, if u i ≠ 0 then 1 else 0 := by
  rw [gcWeight,gcSupport,Finset.card_eq_sum_ones,Finset.sum_filter]

lemma gcWeightSplit {I J : Type*} [Fintype I] [Fintype J] (u : GcWord (I ⊕ J)) :
    gcWeight u = gcWeight (gcLeft u) + gcWeight (gcRight u) := by
  simp only [gcWeightIndicator, Fintype.sum_sum_type, gcLeft,gcRight]
  rfl

lemma gcWeightZero {I : Type*} [Fintype I] : gcWeight (0 : GcWord I) = 0 := by
  simp [gcWeight,gcSupport]

lemma gcDirectDualMember {I J : Type*} [Fintype I] [Fintype J]
    {C : Finset (GcWord I)} {D : Finset (GcWord J)} (hzC : 0 ∈ C) (hzD : 0 ∈ D)
    (u : GcWord (I ⊕ J)) :
    u ∈ gcDual (gcAsSet (gcDirect C D)) ↔
      gcLeft u ∈ gcDual (gcAsSet C) ∧ gcRight u ∈ gcDual (gcAsSet D) := by
  constructor
  · intro h
    constructor
    · intro v hv
      have e := h (gcJoin v 0) ((gcDirectMember _ _ _).mpr ⟨hv,hzD⟩)
      change gcTraceDot u (gcJoin v 0) = 0 at e
      rw [gcDotSplit] at e
      change gcTraceDot (gcLeft u) v + gcTraceDot (gcRight u) 0 = 0 at e
      simpa [gcTraceRightZero] using e
    · intro v hv
      have e := h (gcJoin 0 v) ((gcDirectMember _ _ _).mpr ⟨hzC,hv⟩)
      change gcTraceDot u (gcJoin 0 v) = 0 at e
      rw [gcDotSplit] at e
      change gcTraceDot (gcLeft u) 0 + gcTraceDot (gcRight u) v = 0 at e
      simpa [gcTraceRightZero] using e
  · rintro ⟨hL,hR⟩ v hv
    change gcTraceDot u v = 0
    obtain ⟨hl,hr⟩ := (gcDirectMember _ _ _).mp hv
    rw [gcDotSplit,hL _ hl,hR _ hr,zero_add]

lemma gcJoinMin {I J : Type*} [Fintype I] [Fintype J]
    {C : Finset (GcWord I)} {D : Finset (GcWord J)} {d e : ℕ}
    (hzC : 0 ∈ C) (hzD : 0 ∈ D) (hc : gcMinOf (gcAsSet C) d) (hd : gcMinOf (gcAsSet D) e) :
    gcMinOf (gcAsSet (gcDirect C D)) (min d e) := by
  constructor
  · by_cases he : d ≤ e
    · obtain ⟨u, hu, hne, hwt⟩ := hc.1
      refine ⟨gcJoin u 0, (gcDirectMember _ _ _).mpr ⟨hu,hzD⟩, ?_, ?_⟩
      · intro z
        exact hne (congrArg gcLeft z)
      · rw [gcWeightSplit, min_eq_left he]
        change gcWeight u + gcWeight (0 : GcWord J) = d
        rw [gcWeightZero,add_zero,hwt]
    · have hed : e ≤ d := by omega
      obtain ⟨v, hv, hne, hwt⟩ := hd.1
      refine ⟨gcJoin 0 v, (gcDirectMember _ _ _).mpr ⟨hzC,hv⟩, ?_, ?_⟩
      · intro z
        exact hne (congrArg gcRight z)
      · rw [gcWeightSplit, min_eq_right hed]
        change gcWeight (0 : GcWord I) + gcWeight v = e
        rw [gcWeightZero,zero_add,hwt]
  · intro u hu hne
    obtain ⟨hl,hr⟩ := (gcDirectMember _ _ _).mp hu
    rw [gcWeightSplit]
    by_cases h : gcLeft u = 0
    · have hnR : gcRight u ≠ 0 := by
        intro hr0
        apply hne
        rw [← gcJoinSplit u,h,hr0]
        funext z
        cases z <;> rfl
      exact (min_le_right ..).trans ((hd.2 _ hr hnR).trans (Nat.le_add_left _ _))
    · exact (min_le_left ..).trans ((hc.2 _ hl h).trans (Nat.le_add_right _ _))

lemma gcDirectCode {I J : Type*} [Fintype I] [Fintype J]
    {C : Finset (GcWord I)} {D : Finset (GcWord J)} {k l d e : ℕ}
    (hc : gcCodeOn k d C) (hd : gcCodeOn l e D) :
    gcCodeOn (k+l) (min d e) (gcDirect C D) := by
  obtain ⟨kc,ac,oc,cc,lc,pc⟩ := hc
  obtain ⟨kd,ad,od,cd,ld,pd⟩ := hd
  have dual (u : GcWord (I ⊕ J)) := gcDirectDualMember ac.1 ad.1 u
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add kc kd
  · constructor
    · exact (gcDirectMember _ _ _).mpr ⟨ac.1,ad.1⟩
    · intro u hu v hv
      have hu' := (gcDirectMember _ _ _).mp hu
      have hv' := (gcDirectMember _ _ _).mp hv
      exact (gcDirectMember _ _ _).mpr
        ⟨ac.2 _ hu'.1 _ hv'.1,ad.2 _ hu'.2 _ hv'.2⟩
  · intro u hu
    obtain ⟨hl,hr⟩ := (gcDirectMember _ _ _).mp hu
    exact (dual u).mpr ⟨oc hl,od hr⟩
  · rw [gcDirect,Finset.card_map]
    change (C ×ˢ D).card = _
    rw [Finset.card_product,cc,cd,Fintype.card_sum,←pow_add]
    have exp : Fintype.card I - k + (Fintype.card J-l) =
        Fintype.card I + Fintype.card J - (k+l) := by omega
    rw [exp]
  · intro u hu hne
    obtain ⟨du,dv⟩ := (dual u).mp hu
    rw [gcWeightSplit]
    by_cases hun : gcLeft u ∈ C
    · have hvn : gcRight u ∉ D := fun h => hne ((gcDirectMember _ _ _).mpr ⟨hun,h⟩)
      exact (min_le_right ..).trans ((ld _ dv hvn).trans (Nat.le_add_left _ _))
    · exact (min_le_left ..).trans ((lc _ du hun).trans (Nat.le_add_right _ _))
  · intro hz
    have k0 : k=0 := by omega
    have l0 : l=0 := by omega
    obtain ⟨eqC,minC⟩ := pc k0
    obtain ⟨eqD,minD⟩ := pd l0
    refine ⟨?_,gcJoinMin ac.1 ad.1 minC minD⟩
    ext u
    change u ∈ gcDual (gcAsSet (gcDirect C D)) ↔ u ∈ gcDirect C D
    rw [dual,eqC,eqD,gcDirectMember]
    rfl

def gcExtraDirect : Prop :=
  ∀ (n m k l d e : ℕ) (C : Finset (GcWord (Fin n))) (D : Finset (GcWord (Fin m))),
    gcCodeOn k d C → gcCodeOn l e D →
      Fintype.card (Fin n ⊕ Fin m) = n+m ∧ gcCodeOn (k+l) (min d e) (gcDirect C D)

theorem gcProveExtraDirect : gcExtraDirect := by
  intro n m k l d e C D hc hd
  exact ⟨by simp, gcDirectCode hc hd⟩


def gcRelabelWord {I J : Type*} (E : I ≃ J) : GcWord I ≃ GcWord J where
  toFun u := u ∘ E.symm
  invFun v := v ∘ E
  left_inv u := funext fun i => congrArg u (E.symm_apply_apply i)
  right_inv u := funext fun j => congrArg u (E.apply_symm_apply j)

lemma gcRelabelTrace {I J : Type*} [Fintype I] [Fintype J] (E : I ≃ J) (u v : GcWord I) :
    gcTraceDot (gcRelabelWord E u) (gcRelabelWord E v) = gcTraceDot u v := by
  unfold gcTraceDot
  exact Fintype.sum_equiv E.symm _ _ (fun _ => rfl)

lemma gcRelabelWeight {I J : Type*} [Fintype I] [Fintype J] (E : I ≃ J) (u : GcWord I) :
    gcWeight (gcRelabelWord E u) = gcWeight u := by
  simp only [gcWeightIndicator]
  exact Fintype.sum_equiv E.symm _ _ (fun _ => rfl)

lemma gcRelabelCode {I J : Type*} [Fintype I] [Fintype J] (E : I ≃ J)
    {C : Finset (GcWord I)} {k d : ℕ} (hc : gcCodeOn k d C) :
    gcCodeOn k d (C.map (gcRelabelWord E).toEmbedding) := by
  classical
  let R := gcRelabelWord E
  let D := C.map R.toEmbedding
  have dmem (u : GcWord I) : R u ∈ D ↔ u ∈ C := by
    simp [D]
  have tdot (u v : GcWord I) : gcTraceDot (R u) (R v) = gcTraceDot u v :=
    gcRelabelTrace E u v
  have pD (u : GcWord I) : R u ∈ gcDual (gcAsSet D) ↔ u ∈ gcDual (gcAsSet C) := by
    constructor
    · intro h v hv
      have t := h (R v) ((dmem v).mpr hv)
      rwa [tdot] at t
    · intro h v hv
      obtain ⟨w,rfl⟩ := R.surjective v
      change gcTraceDot (R u) (R w) = 0
      rw [tdot]
      exact h w ((dmem w).mp hv)
  have wR (u : GcWord I) : gcWeight (R u) = gcWeight u := gcRelabelWeight E u
  have r0 : R 0 = 0 := rfl
  obtain ⟨hD,hadd,horth,hcard,hlo,hk⟩ := hc
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rwa [← Fintype.card_congr E]
  · constructor
    · rw [←r0]
      exact (dmem _).mpr hadd.1
    · intro u hu v hv
      obtain ⟨x,rfl⟩ := R.surjective u
      obtain ⟨y,rfl⟩ := R.surjective v
      apply (dmem (x+y)).mpr
      exact hadd.2 _ ((dmem _).mp hu) _ ((dmem _).mp hv)
  · intro u hu
    obtain ⟨x,rfl⟩ := R.surjective u
    exact (pD _).mpr (horth ((dmem _).mp hu))
  · change D.card = _
    change (C.map R.toEmbedding).card = _
    rw [Finset.card_map, ← Fintype.card_congr E, hcard]
  · intro u hu hnc
    obtain ⟨x,rfl⟩ := R.surjective u
    rw [wR]
    exact hlo _ ((pD _).mp hu) (fun h => hnc ((dmem _).mpr h))
  · intro k0
    obtain ⟨eqC,minC⟩ := hk k0
    constructor
    · ext u
      obtain ⟨x,rfl⟩ := R.surjective u
      change R x ∈ gcDual (gcAsSet D) ↔ R x ∈ D
      rw [pD, eqC, dmem]
      rfl
    · constructor
      · obtain ⟨u,hu,hne,hwt⟩ := minC.1
        exact ⟨R u, (dmem _).mpr hu, fun h => hne (R.injective (h.trans r0.symm)), (wR _).trans hwt⟩
      · intro u hu hne
        obtain ⟨x,rfl⟩ := R.surjective u
        rw [wR]
        exact minC.2 _ ((dmem _).mp hu) (fun hx => hne (hx ▸ r0))

def gcBinaryAxis {n : ℕ} (u : gcBinaryWord n) : GcWord (Fin n) := fun i => (u i,0)

def gcBinaryAxisCode (n : ℕ) : Finset (GcWord (Fin n)) :=
  Finset.univ.image gcBinaryAxis

lemma gcBinaryAxisMem {n : ℕ} (u : GcWord (Fin n)) :
    u ∈ gcBinaryAxisCode n ↔ ∀ i, (u i).2 = 0 := by
  unfold gcBinaryAxisCode
  constructor
  · rintro h
    rcases Finset.mem_image.mp h with ⟨v,_,rfl⟩
    intro i
    rfl
  · intro h
    refine Finset.mem_image.mpr ⟨(fun i => (u i).1),Finset.mem_univ _,?_⟩
    funext i
    exact Prod.ext rfl (h i).symm

lemma gcAxisDual (n : ℕ) : gcDual (gcAsSet (gcBinaryAxisCode n)) = gcAsSet (gcBinaryAxisCode n) := by
  classical
  ext u
  change (∀ v ∈ gcAsSet (gcBinaryAxisCode n), gcTraceDot u v = 0) ↔ u ∈ gcBinaryAxisCode n
  rw [gcBinaryAxisMem]
  constructor
  · intro h i
    let v : GcWord (Fin n) := fun j => if j = i then gcOne else 0
    have hv : v ∈ gcBinaryAxisCode n := by
      apply (gcBinaryAxisMem _).mpr
      intro j
      by_cases hi : j=i <;> simp [v,hi,gcOne]
    have he (j : Fin n) : gcTracePair (u j) (v j) =
        if j = i then (u i).2 else 0 := by
      by_cases hj : j=i <;> simp [v,hj,gcTracePair,gcOne]
    have hz := h v hv
    unfold gcTraceDot at hz
    simp only [he, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hz
    exact hz
  · intro h v hv
    have help := (gcBinaryAxisMem _).mp hv
    simp [gcTraceDot,gcTracePair,h,help]

lemma gcAxisCode (n : ℕ) (hn : 0 < n) : gcCodeOn 0 1 (gcBinaryAxisCode n) := by
  classical
  have subset : gcSelfOrth (gcAsSet (gcBinaryAxisCode n)) := by
    simp [gcSelfOrth,gcAxisDual]
  refine ⟨by simp,?_,subset,?_,?_,?_⟩
  · constructor
    · exact (gcBinaryAxisMem _).mpr (fun _ => rfl)
    · intro x hx y hy
      exact (gcBinaryAxisMem _).mpr (fun i => by
        have hX := (gcBinaryAxisMem _).mp hx i
        have hY := (gcBinaryAxisMem _).mp hy i
        change (x i).2+(y i).2=0
        rw [hX,hY,zero_add])
  · unfold gcBinaryAxisCode
    rw [Finset.card_image_of_injective _ (fun x y h => funext fun j => congrArg Prod.fst (congrFun h j)),Finset.card_univ]
    simp [Fintype.card_fun,ZMod.card]
  · intro u hu hn
    rw [gcAxisDual] at hu
    exact False.elim (hn hu)
  · intro _
    refine ⟨gcAxisDual _, ⟨?_,?_⟩⟩
    · let z : Fin n := ⟨0, hn⟩
      let v : GcWord (Fin n) := fun i => if i=z then gcOne else 0
      have mem : v ∈ gcBinaryAxisCode n := (gcBinaryAxisMem _).mpr
        (fun i => by by_cases hi : i=z <;> simp [v,hi,gcOne])
      have vz : v z=gcOne := by simp [v]
      refine ⟨v,mem,?_,?_⟩
      · intro hz
        exact (show gcOne ≠ 0 by decide) (vz.symm.trans (congrFun hz z))
      · rw [gcWeightIndicator]
        have hv (j : Fin n) : (if v j ≠ 0 then (1 : ℕ) else 0) = if j=z then 1 else 0 := by
          have nz : gcOne ≠ 0 := by decide
          by_cases h : j=z <;> simp [v,h,nz]
        simp only [hv,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    · exact fun u _ hz => gcWeightPos hz

def gcExtraDistanceOne : Prop :=
  ∀ n k : ℕ, 1 ≤ n → k ≤ n → gcCode n k 1

theorem gcProveDistanceOne : gcExtraDistanceOne := by
  intro n k hn hk
  by_cases k0 : k=0
  · subst k
    exact ⟨_, gcAxisCode n hn⟩
  by_cases e : k=n
  · subst k
    obtain ⟨C,hC,_⟩ := gcFullPureCode n hn
    exact ⟨C,hC⟩
  obtain ⟨D,hD,_⟩ := gcFullPureCode k (by omega)
  have hA := gcAxisCode (n-k) (by omega)
  have hBoth := gcDirectCode hA hD
  rw [zero_add,min_self] at hBoth
  let E : Fin (n-k) ⊕ Fin k ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hk))
  exact ⟨_, gcRelabelCode E hBoth⟩


abbrev GcEvenCoords (k t : ℕ) := Fin (k+1) ⊕ (Fin t ⊕ Unit)
abbrev GcEvenInput (t : ℕ) := GcBit × (gcBinaryWord t × GcBit)

def gcLastEven (k t : ℕ) : GcEvenCoords k t := Sum.inr (Sum.inr ())

def gcEvenParity (k : ℕ) {t : ℕ} (c : GcBit) (b : gcBinaryWord t) : GcBit :=
  ((k+1 : ℕ):GcBit)*c + ∑ j, b j

def gcEvenWord (k t : ℕ) (y : GcEvenInput t) : GcWord (GcEvenCoords k t) :=
  Sum.elim (fun _ => (y.1,y.2.2))
    (Sum.elim (fun j => (y.2.1 j,y.2.2)) (fun _ => (gcEvenParity k y.1 y.2.1,y.2.2)))

def gcEvenCode (k t : ℕ) : Finset (GcWord (GcEvenCoords k t)) :=
  Finset.univ.image (gcEvenWord k t)

lemma gcEvenMember {k t : ℕ} (v : GcWord (GcEvenCoords k t)) :
    v ∈ gcEvenCode k t ↔ ∃ a, gcEvenWord k t a = v := by
  classical
  simp [gcEvenCode]

lemma gcEvenImage {k t : ℕ} (y : GcEvenInput t) : gcEvenWord k t y ∈ gcEvenCode k t :=
  (gcEvenMember _).mpr ⟨_,rfl⟩

lemma gcEvenBlockSize (k t : ℕ) : Fintype.card (GcEvenCoords k t) = k+t+2 := by
  simp [GcEvenCoords]
  omega

lemma gcEvenSetSize (k t : ℕ) : (gcEvenCode k t).card = 2^(t+2) := by
  classical
  unfold gcEvenCode
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_univ]
    simp only [GcEvenInput, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_add]
    ring
  · intro u v h
    have e : gcEvenWord k t u (Sum.inl ⟨0, by omega⟩) =
        gcEvenWord k t v (Sum.inl ⟨0, by omega⟩) := congrFun h _
    change (u.1,u.2.2) = (v.1,v.2.2) at e
    have e1 : u.1 = v.1 := congrArg (fun z : GcFour => z.1) e
    have e2 : u.2.2 = v.2.2 := congrArg (fun z : GcFour => z.2) e
    refine Prod.ext e1 (Prod.ext ?_ e2)
    funext j
    exact congrArg Prod.fst (congrFun h (Sum.inr (Sum.inl j)))

lemma gcEvenSecond {k t : ℕ} (y : GcEvenInput t) (i : GcEvenCoords k t) :
    (gcEvenWord k t y i).2 = y.2.2 := by
  rcases i with i | (i|_) <;> rfl

lemma gcEvenFirstSum {k t : ℕ} (y : GcEvenInput t) :
    (∑ i, (gcEvenWord k t y i).1) = 0 := by
  have hun : Fintype.card Unit = 1 := by simp
  simp only [gcEvenWord,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    hun,Nat.cast_one,one_mul,gcEvenParity]
  let a : GcBit := ((k+1 : ℕ):GcBit)*y.1
  let b : GcBit := ∑ j, y.2.1 j
  change a+(b+(a+b))=0
  rw [show a+(b+(a+b))=(a+b)+(a+b) by ring]
  exact (gcAddBitZero _ _).mpr rfl

lemma gcEvenPlus (k t : ℕ) (u v : GcEvenInput t) :
    gcEvenWord k t (u+v) = gcEvenWord k t u + gcEvenWord k t v := by
  funext j
  rcases j with j | (j|_) <;> try rfl
  apply Prod.ext
  · simp only [gcEvenWord, Sum.elim_inr, gcEvenParity, Prod.fst_add, Prod.snd_add,
      Pi.add_apply, Finset.sum_add_distrib]
    ring
  · rfl

lemma gcEvenOrigin (k t : ℕ) : gcEvenWord k t 0 = 0 := by
  funext j
  rcases j with j | (j|_) <;> simp [gcEvenWord, gcEvenParity]

lemma gcEvenTrace (k t : ℕ) (u v : GcEvenInput t) :
    gcTraceDot (gcEvenWord k t u) (gcEvenWord k t v) = 0 := by
  simp only [gcTraceDot,gcTracePair,gcEvenSecond,Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, gcEvenFirstSum,zero_mul,mul_zero,zero_add]

def gcEvenSpike {t : ℕ} (j : Fin t) : gcBinaryWord t :=
  fun i => if i=j then 1 else 0

lemma gcEvenSpikeSum {t : ℕ} (j : Fin t) : (∑ i, gcEvenSpike j i) = 1 := by
  simp [gcEvenSpike]

lemma gcEvenSeen (k t : ℕ) (gate : 0<t ∨ Even (k+t+2)) (i : GcEvenCoords k t) :
    ∃ y : GcEvenInput t, (gcEvenWord k t y i) = gcOne := by
  rcases i with i | (j|_)
  · exact ⟨(1,0,0),rfl⟩
  · exact ⟨(0,gcEvenSpike j,0), by simp [gcEvenWord,gcEvenSpike,gcOne]⟩
  · by_cases ht : 0<t
    · let j : Fin t := ⟨0,ht⟩
      exact ⟨(0,gcEvenSpike j,0), by simp [gcEvenWord,gcEvenParity,gcEvenSpikeSum,gcOne]⟩
    · have hz : t=0 := by omega
      have hk : Even (k+t+2) := gate.resolve_left ht
      obtain ⟨z, hz'⟩ := hk
      have hk' : Even k := ⟨z-1, by omega⟩
      have hk0 : (k:GcBit)=0 := (gcEvenCast _).mp hk'
      exact ⟨(1,0,0),by simp [gcEvenWord,gcEvenParity,gcOne,Nat.cast_add,hk0]⟩

lemma gcEvenOmegaAll (k t : ℕ) (i : GcEvenCoords k t) :
    gcEvenWord k t (0,0,1) i = gcOmega := by
  rcases i with i | (j|_) <;> simp [gcEvenWord,gcEvenParity,gcOmega]

lemma gcEvenTraceSingle {I : Type*} [Fintype I] (u v : GcWord I) (z : I)
    (hz : ∀ i, i ≠ z → u i = 0) :
    gcTraceDot u v = gcTracePair (u z) (v z) := by
  classical
  unfold gcTraceDot
  rw [Finset.sum_eq_single z]
  · intro j _ hn
    simp [hz j hn,gcTracePair]
  · simp

lemma gcEvenPure (k t : ℕ) (gate : 0<t ∨ Even (k+t+2)) :
    gcPureAt (gcEvenCode k t) 2 := by
  classical
  intro u hu hune
  by_contra! small
  have pos := gcWeightPos hune
  have one : (gcSupport u).card = 1 := by
    have hm : gcWeight u = 1 := by omega
    exact hm
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp one
  have nz : u z ≠ 0 := by
    have hm : z ∈ gcSupport u := hz.symm ▸ Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp hm).2
  have off (i : GcEvenCoords k t) (h : i ≠ z) : u i=0 := by
    by_contra hn
    have hm : i ∈ gcSupport u := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
    exact h (Finset.mem_singleton.mp (hz ▸ hm))
  have e₁ := hu (gcEvenWord k t (0,0,1)) (gcEvenImage _)
  change gcTraceDot u (gcEvenWord k t (0,0,1)) = 0 at e₁
  rw [gcEvenTraceSingle _ _ z off, gcEvenOmegaAll] at e₁
  simp [gcOmega,gcTracePair] at e₁
  obtain ⟨y,hy⟩ := gcEvenSeen k t gate z
  have e₂ := hu (gcEvenWord k t y) (gcEvenImage _)
  change gcTraceDot u (gcEvenWord k t y) = 0 at e₂
  rw [gcEvenTraceSingle _ _ z off,hy] at e₂
  simp [gcOne,gcTracePair] at e₂
  exact nz (Prod.ext e₁ e₂)

lemma gcEvenAxisDual (t : ℕ) : gcDual (gcAsSet (gcEvenCode 0 t)) = gcAsSet (gcEvenCode 0 t) := by
  classical
  ext u
  constructor
  · intro hu
    let a0 : GcEvenCoords 0 t := Sum.inl (0:Fin 1)
    let aL : GcEvenCoords 0 t := gcLastEven 0 t
    have sumA := hu (gcEvenWord 0 t (0,0,1)) (gcEvenImage _)
    change gcTraceDot u (gcEvenWord 0 t (0,0,1)) = 0 at sumA
    simp only [gcTraceDot,gcTracePair,gcEvenOmegaAll,gcOmega,mul_one,mul_zero,add_zero] at sumA
    have first := hu (gcEvenWord 0 t (1,0,0)) (gcEvenImage _)
    change gcTraceDot u (gcEvenWord 0 t (1,0,0)) = 0 at first
    simp [gcTraceDot,gcTracePair,gcEvenWord,gcEvenParity,Fintype.sum_sum_type, a0,aL,gcLastEven] at first
    have mid (j : Fin t) : (u (Sum.inr (Sum.inl j))).2 + (u aL).2 = 0 := by
      have e := hu (gcEvenWord 0 t (0,gcEvenSpike j,0)) (gcEvenImage _)
      change gcTraceDot u (gcEvenWord 0 t (0,gcEvenSpike j,0)) = 0 at e
      simpa [gcTraceDot,gcTracePair,gcEvenWord,gcEvenParity,Fintype.sum_sum_type,
        gcEvenSpikeSum,gcEvenSpike,mul_ite,aL,gcLastEven] using e
    have lastA : ((u a0).1 + ∑ j : Fin t, (u (Sum.inr (Sum.inl j))).1) + (u aL).1 = 0 := by
      simpa [Fintype.sum_sum_type,add_assoc,a0,aL,gcLastEven] using sumA
    let y : GcEvenInput t := ((u a0).1, (fun j => (u (Sum.inr (Sum.inl j))).1), (u aL).2)
    apply (gcEvenMember _).mpr
    refine ⟨y,?_⟩
    funext i
    rcases i with i|(j|dummy)
    · have iz : i=0 := Fin.ext (by have hi := i.isLt; simp at hi; omega)
      subst i
      exact Prod.ext rfl ((gcAddBitZero _ _).mp first).symm
    · exact Prod.ext rfl ((gcAddBitZero _ _).mp (mid j)).symm
    · cases dummy
      apply Prod.ext
      · simpa [gcEvenWord,gcEvenParity,y, aL,gcLastEven] using ((gcAddBitZero _ _).mp lastA)
      · rfl
  · intro hu
    rcases (gcEvenMember _).mp hu with ⟨x, rfl⟩
    intro v hv
    rcases (gcEvenMember _).mp hv with ⟨y, rfl⟩
    exact gcEvenTrace _ _ _ _

lemma gcEvenCodeProof (k t : ℕ) (gate : 0<t ∨ Even (k+t+2)) :
    gcCodeOn k 2 (gcEvenCode k t) := by
  classical
  have hd : gcAdditive (gcAsSet (gcEvenCode k t)) := by
    constructor
    · rw [← gcEvenOrigin k t]
      exact gcEvenImage _
    · intro u hu v hv
      obtain ⟨x,rfl⟩ := (gcEvenMember _).mp hu
      obtain ⟨y,rfl⟩ := (gcEvenMember _).mp hv
      rw [← gcEvenPlus]
      exact gcEvenImage _
  refine ⟨by rw [gcEvenBlockSize]; omega,hd,?_,?_,?_,?_⟩
  · intro u hu v hv
    obtain ⟨x,rfl⟩ := (gcEvenMember _).mp hu
    obtain ⟨y,rfl⟩ := (gcEvenMember _).mp hv
    exact gcEvenTrace _ _ _ _
  · rw [gcEvenSetSize, gcEvenBlockSize]
    congr 1
    omega
  · intro u hu h
    exact gcEvenPure k t gate _ hu (fun e => h (e ▸ hd.1))
  · intro k0
    subst k
    refine ⟨gcEvenAxisDual t, ⟨?_, ?_⟩⟩
    · let v := gcEvenWord 0 t (1,0,0)
      have mem : v ∈ gcEvenCode 0 t := gcEvenImage _
      have hz : v (Sum.inl (0:Fin 1)) = gcOne := rfl
      refine ⟨v,mem,fun h => (show gcOne ≠ 0 by decide) (hz.symm.trans (congrFun h _)),?_⟩
      rw [gcWeightIndicator, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have first (i : Fin 1) : v (Sum.inl i) = gcOne := rfl
      have mid (i : Fin t) : v (Sum.inr (Sum.inl i)) = 0 := rfl
      have last (i : Unit) : v (Sum.inr (Sum.inr i)) = gcOne := by
        simp [v,gcEvenWord,gcEvenParity,gcOne]
      simp [first,mid,last,show gcOne ≠ 0 by decide]
    · intro u hu hn
      exact gcEvenPure 0 t gate u ((gcEvenAxisDual t).symm ▸ hu) hn

def gcExtraDistanceTwo : Prop :=
  ∀ n k : ℕ,
    ((2 ≤ n ∧ Even n ∧ k ≤ n-2) ∨ (3 ≤ n ∧ Odd n ∧ k ≤ n-3)) →
    gcCode n k 2

theorem gcProveDistanceTwo : gcExtraDistanceTwo := by
  intro n k ht
  let t := n-k-2
  have nT : k+t+2=n := by rcases ht with h|h <;> (dsimp [t]; omega)
  have cond : 0 < t ∨ Even (k+t+2) := by
    rcases ht with h|h
    · exact Or.inr (nT.symm ▸ h.2.1)
    · exact Or.inl (by dsimp [t]; omega)
  let E : GcEvenCoords k t ≃ Fin n :=
    Fintype.equivFinOfCardEq ((gcEvenBlockSize k t).trans nT)
  exact ⟨_, gcRelabelCode E (gcEvenCodeProof k t cond)⟩


noncomputable def gcHamming5Polynomial : GcPoly :=
  (Polynomial.X^2 + 1, Polynomial.X)

noncomputable def gcHamming5Factor : GcPoly :=
  (Polynomial.X^3 + 1, Polynomial.X^2 + Polynomial.X)

def gcHamming5Row (a b : GcFour) : GcWord (Fin 5) := fun i =>
  match i.val with
  | 0 => b
  | 1 => a
  | 2 => a+b
  | 3 => a+gcMul b gcOmega
  | _ => a+gcMul b gcOmega2

noncomputable def gcHamming5Stab : Finset (GcWord (Fin 5)) := by
  classical
  exact Finset.univ.image (fun ab : GcFour × GcFour => gcHamming5Row ab.1 ab.2)

lemma gcHamming5Mem (u : GcWord (Fin 5)) :
    u ∈ gcHamming5Stab ↔ ∃ a b : GcFour, u = gcHamming5Row a b := by
  classical
  unfold gcHamming5Stab
  constructor
  · rintro h
    rcases Finset.mem_image.mp h with ⟨⟨a,b⟩,_,rfl⟩
    exact ⟨a,b,rfl⟩
  · rintro ⟨a,b,rfl⟩
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_univ _,rfl⟩

lemma gcFiveCard : gcHamming5Stab.card = 16 := by
  classical
  unfold gcHamming5Stab
  rw [Finset.card_image_of_injective]
  · decide
  · intro a b h
    exact Prod.ext (congrFun h (1 : Fin 5)) (congrFun h (0 : Fin 5))

lemma gcFiveAdd : ∀ a b c d : GcFour, gcHamming5Row a b + gcHamming5Row c d =
    gcHamming5Row (a+c) (b+d) := by decide

lemma gcFiveZero : gcHamming5Row 0 0 = 0 := by decide

set_option maxHeartbeats 5000000 in
lemma gcFiveOrth : ∀ a b c d : GcFour, gcTraceDot (gcHamming5Row a b) (gcHamming5Row c d) = 0 := by
  decide

def gcFiveTests (u : GcWord (Fin 5)) : Prop :=
  gcTraceDot u (gcHamming5Row gcOne 0) = 0 ∧
  gcTraceDot u (gcHamming5Row gcOmega 0) = 0 ∧
  gcTraceDot u (gcHamming5Row 0 gcOne) = 0 ∧
  gcTraceDot u (gcHamming5Row 0 gcOmega) = 0

instance (u : GcWord (Fin 5)) : Decidable (gcFiveTests u) := by
  unfold gcFiveTests
  infer_instance

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 12000 in
lemma gcFiveBound : ∀ u : GcWord (Fin 5), gcFiveTests u → u = 0 ∨ 3 ≤ gcWeight u := by
  decide

lemma gcHamming5Proof : gcCodeOn 1 3 gcHamming5Stab ∧ gcPureAt gcHamming5Stab 3 := by
  have space : gcAdditive (gcAsSet gcHamming5Stab) := by
    refine ⟨(gcHamming5Mem _).mpr ⟨0,0,gcFiveZero.symm⟩, ?_⟩
    intro u hu v hv
    obtain ⟨a,b,rfl⟩ := (gcHamming5Mem _).mp hu
    obtain ⟨c,d,rfl⟩ := (gcHamming5Mem _).mp hv
    exact (gcHamming5Mem _).mpr ⟨a+c,b+d,gcFiveAdd a b c d⟩
  have hpure : gcPureAt gcHamming5Stab 3 := by
    intro u hu hz
    have ht : gcFiveTests u :=
      ⟨hu _ ((gcHamming5Mem _).mpr ⟨gcOne,0,rfl⟩),
       hu _ ((gcHamming5Mem _).mpr ⟨gcOmega,0,rfl⟩),
       hu _ ((gcHamming5Mem _).mpr ⟨0,gcOne,rfl⟩),
       hu _ ((gcHamming5Mem _).mpr ⟨0,gcOmega,rfl⟩)⟩
    exact (gcFiveBound _ ht).resolve_left hz
  refine ⟨⟨by simp,space,?_,by simp [gcFiveCard],?_,by omega⟩,hpure⟩
  · intro u hu v hv
    obtain ⟨a,b,rfl⟩ := (gcHamming5Mem _).mp hu
    obtain ⟨c,d,rfl⟩ := (gcHamming5Mem _).mp hv
    exact gcFiveOrth a b c d
  · intro u hu h
    exact hpure _ hu (fun z => h (z ▸ space.1))

noncomputable def gcExtraHamming5 : Prop :=
  gcPolyMul gcHamming5Polynomial gcHamming5Factor = gcConstaMod 5 gcOne ∧
  gcCodeOn 1 3 gcHamming5Stab ∧ gcPureAt gcHamming5Stab 3

theorem gcProveExtraHamming5 : gcExtraHamming5 := by
  have two : (2:GcBinPoly) = 0 := by
    exact CharP.cast_eq_zero GcBinPoly 2
  have negOne : -(1:GcBinPoly) = 1 := by
    calc
      -(1:GcBinPoly) = (1:GcBinPoly)-(1+1) := by ring
      (1:GcBinPoly)-(1+1) = 1 := by rw [one_add_one_eq_two,two,sub_zero]
  refine ⟨?_, gcHamming5Proof⟩
  apply Prod.ext
  · simp [gcHamming5Polynomial,gcHamming5Factor,gcOne,gcConstaMod,gcPolyMul]
    ring_nf
    simp [two,negOne]
  · simp [gcHamming5Polynomial,gcHamming5Factor,gcOne,gcConstaMod,gcPolyMul]
    ring_nf
    simp [two,negOne]


def gcExtraClassicalHammingFamily : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    let n := (4^m-1)/3
    ∃ H : Finset (GcWord (Fin n)), gcLinear (gcAsSet H) ∧
      H.card = 4^(n-m) ∧ gcMinOf (gcAsSet H) 3

theorem gcRefuteClassicalHammingFamily : ¬ gcExtraClassicalHammingFamily := by
  intro h
  obtain ⟨H, _, _, hmin⟩ := h 1 (by decide)
  obtain ⟨u, _, _, hw⟩ := hmin.1
  have le : gcWeight u ≤ 1 := by
    unfold gcWeight gcSupport
    have hcard := Finset.card_filter_le (s := (Finset.univ : Finset (Fin 1)))
      (p := fun i => u i ≠ 0)
    simpa using hcard
  omega

def gcExtraQuantumHammingFamily : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    let n := (4^m-1)/3
    ∃ (k : ℕ) (H C : Finset (GcWord (Fin n))),
      gcLinear (gcAsSet H) ∧ H.card = 4^(n-m) ∧
      gcAsSet C = gcDual (gcAsSet H) ∧ gcLinear (gcAsSet C) ∧
      gcCodeOn k 3 C ∧ (k : ℤ) = (n : ℤ)-2*(m : ℤ)

theorem gcRefuteQuantumHammingFamily : ¬ gcExtraQuantumHammingFamily := by
  intro h
  obtain ⟨k, H, C, _, _, _, _, _, hk⟩ := h 1 (by decide)
  norm_num at hk

noncomputable def gcHamming21Polynomial : GcPoly :=
  (Polynomial.X^3 + Polynomial.X^2 + Polynomial.X, 1)

noncomputable def gcHamming21Factor : GcPoly :=
  let x : GcBinPoly := Polynomial.X
  (1 + x + x^2 + x^7 + x^10 + x^14 + x^15 + x^17 + x^18,
   x + x^3 + x^5 + x^8 + x^9 + x^10 + x^11 + x^12 + x^13 + x^15)

noncomputable def gcExtraHamming21Divisibility : Prop :=
  ∃ h : GcPoly, gcPolyMul gcHamming21Polynomial h = gcConstaMod 21 gcOmega

theorem gcProveHamming21Divisibility : gcExtraHamming21Divisibility := by
  have two : (2:GcBinPoly) = 0 := CharP.cast_eq_zero GcBinPoly 2
  have four : (4:GcBinPoly) = 0 := by
    rw [show (4:GcBinPoly) = 2*2 by norm_num, two, zero_mul]
  have negOne : -(1:GcBinPoly) = 1 := by
    calc
      -(1:GcBinPoly) = (1:GcBinPoly)-(1+1) := by ring
      (1:GcBinPoly)-(1+1) = 1 := by rw [one_add_one_eq_two,two,sub_zero]
  refine ⟨gcHamming21Factor, Prod.ext ?_ ?_⟩ <;>
    simp [gcHamming21Polynomial,gcHamming21Factor,gcOmega,gcConstaMod,gcPolyMul] <;>
    ring_nf <;> simp [two,four,negOne]

def gcHamming5Multiple (a b c : GcFour) : GcWord (Fin 5) := fun i =>
  match i.val with
  | 0 => a
  | 1 => b+gcMul gcOmega a
  | 2 => c+gcMul gcOmega b+a
  | 3 => gcMul gcOmega c+b
  | _ => c

noncomputable def gcHamming5ClassicalCode : Finset (GcWord (Fin 5)) := by
  classical
  exact Finset.univ.image (fun v : GcFour × GcFour × GcFour => gcHamming5Multiple v.1 v.2.1 v.2.2)

lemma gcFiveClassicalMem (u : GcWord (Fin 5)) : u ∈ gcHamming5ClassicalCode ↔
    ∃ a b c : GcFour, u = gcHamming5Multiple a b c := by
  classical
  unfold gcHamming5ClassicalCode
  constructor
  · intro hu
    obtain ⟨⟨a,b,c⟩,_,rfl⟩ := Finset.mem_image.mp hu
    exact ⟨a,b,c,rfl⟩
  · rintro ⟨a,b,c,rfl⟩
    exact Finset.mem_image.mpr ⟨(a,b,c),Finset.mem_univ _,rfl⟩

lemma gcFiveClassicalCard : gcHamming5ClassicalCode.card = 64 := by
  classical
  unfold gcHamming5ClassicalCode
  rw [Finset.card_image_of_injective]
  · decide
  · intro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
    have h₁ : a = a' := congrFun h (0 : Fin 5)
    have h₂ : c = c' := congrFun h (4 : Fin 5)
    subst a' c'
    have hb : b+gcMul gcOmega a = b'+gcMul gcOmega a := congrFun h (1 : Fin 5)
    have eq : b=b' := add_right_cancel hb
    subst b'
    rfl

set_option maxHeartbeats 15000000 in
lemma gcFiveClassicalAdd : ∀ a b c d e f : GcFour,
    gcHamming5Multiple a b c + gcHamming5Multiple d e f = gcHamming5Multiple (a+d) (b+e) (c+f) := by
  decide

lemma gcFiveClassicalScalar : ∀ a b c : GcFour,
    gcRot (gcHamming5Multiple a b c) =
      gcHamming5Multiple (gcMul gcOmega a) (gcMul gcOmega b) (gcMul gcOmega c) := by
  decide

lemma gcFiveClassicalShift : ∀ a b c : GcFour,
    gcRightShift (gcMul gcOne) (gcHamming5Multiple a b c) =
      gcHamming5Multiple c (a+gcMul gcOmega c) (b+gcMul gcOmega c) := by
  decide

lemma gcFiveClassicalWeight : ∀ a b c : GcFour,
    gcHamming5Multiple a b c = 0 ∨ 3 ≤ gcWeight (gcHamming5Multiple a b c) := by
  decide

def gcExtraHamming5Classical : Prop :=
  gcLinear (gcAsSet gcHamming5ClassicalCode) ∧ gcHamming5ClassicalCode.card = 64 ∧
    gcConstaClosed gcOne (gcAsSet gcHamming5ClassicalCode) ∧
    gcMinOf (gcAsSet gcHamming5ClassicalCode) 3

theorem gcProveHamming5Classical : gcExtraHamming5Classical := by
  refine ⟨⟨⟨(gcFiveClassicalMem 0).mpr ⟨0,0,0,by decide⟩,?_⟩,?_⟩,gcFiveClassicalCard,?_,?_,?_⟩
  · intro u hu v hv
    obtain ⟨a,b,c,rfl⟩ := (gcFiveClassicalMem u).mp hu
    obtain ⟨d,e,f,rfl⟩ := (gcFiveClassicalMem v).mp hv
    exact (gcFiveClassicalMem _).mpr ⟨a+d,b+e,c+f,gcFiveClassicalAdd a b c d e f⟩
  · intro u hu
    obtain ⟨a,b,c,rfl⟩ := (gcFiveClassicalMem u).mp hu
    exact (gcFiveClassicalMem _).mpr ⟨_,_,_,gcFiveClassicalScalar a b c⟩
  · intro u hu
    obtain ⟨a,b,c,rfl⟩ := (gcFiveClassicalMem u).mp hu
    exact (gcFiveClassicalMem _).mpr ⟨_,_,_,gcFiveClassicalShift a b c⟩
  · exact ⟨gcHamming5Multiple gcOne 0 0, (gcFiveClassicalMem _).mpr ⟨gcOne,0,0,rfl⟩,
      by decide, by decide⟩
  · intro u hu hn
    obtain ⟨a,b,c,rfl⟩ := (gcFiveClassicalMem u).mp hu
    exact (gcFiveClassicalWeight a b c).resolve_left hn

noncomputable def gcHamming5Multiplier (a b c : GcFour) : GcPoly :=
  let poly (r s t : GcBit) := Polynomial.C r + Polynomial.C s * Polynomial.X +
    Polynomial.C t * Polynomial.X^2
  (poly a.1 b.1 c.1, poly a.2 b.2 c.2)

lemma gcFiveClassicalMultiply (a b c : GcFour) :
    gcPolyTerms (gcHamming5Multiple a b c) =
      gcPolyMul gcHamming5Polynomial (gcHamming5Multiplier a b c) := by
  apply Prod.ext <;>
    simp [gcPolyTerms,gcHamming5Multiple,gcPolyMul,gcHamming5Multiplier,gcHamming5Polynomial,
      Fin.sum_univ_succ,gcMul,gcOmega, ← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.C_add] <;>
    ring

noncomputable def gcExtraHamming5Generator : Prop :=
  (∃ f : GcPoly, gcPolyMul gcHamming5Polynomial f = gcConstaMod 5 gcOne) ∧
  gcExtraHamming5Classical ∧
  ∀ u : GcWord (Fin 5), u ∈ gcHamming5ClassicalCode ↔
    ∃ a b c : GcFour, gcPolyTerms u =
      gcPolyMul gcHamming5Polynomial (gcHamming5Multiplier a b c)

theorem gcProveHamming5Generator : gcExtraHamming5Generator := by
  have inj : Function.Injective (@gcPolyTerms 5) := by
    intro u v h
    funext i
    have hinj (f : GcFour → GcBit) (e : (∑ j : Fin 5, Polynomial.monomial (j : ℕ) (f (u j))) =
        ∑ j : Fin 5, Polynomial.monomial (j : ℕ) (f (v j))) : f (u i) = f (v i) := by
      have ident (w : GcWord (Fin 5)) :
          (∑ j : Fin 5, Polynomial.monomial (j : ℕ) (f (w j))).coeff (i : ℕ) = f (w i) := by
        rw [Polynomial.finsetSum_coeff]
        trans ∑ j : Fin 5, if j = i then f (w j) else 0
        · apply Finset.sum_congr rfl
          intro j _
          by_cases h : j = i
          · subst j
            simp
          · have hj : (j : ℕ) ≠ (i : ℕ) := fun e => h (Fin.ext e)
            simp [Polynomial.coeff_monomial,Finsupp.single_apply,h,hj,Ne.symm hj]
        · simp
      exact (ident u).symm.trans ((congrArg (fun p : GcBinPoly => p.coeff (i : ℕ)) e).trans (ident v))
    exact Prod.ext (hinj Prod.fst (congrArg Prod.fst h)) (hinj Prod.snd (congrArg Prod.snd h))
  refine ⟨⟨gcHamming5Factor,gcProveExtraHamming5.1⟩,gcProveHamming5Classical,?_⟩
  intro u
  rw [gcFiveClassicalMem]
  constructor
  · rintro ⟨a,b,c,rfl⟩
    exact ⟨a,b,c,gcFiveClassicalMultiply a b c⟩
  · rintro ⟨a,b,c,h⟩
    exact ⟨a,b,c,inj (h.trans (gcFiveClassicalMultiply a b c).symm)⟩

def gcExtraConstaLinear : Prop :=
  ∀ (m : ℕ) (κ : GcFour) (C : Set (GcWord (Fin (m+1)))),
    (κ = gcOmega ∨ κ = gcOmega2) → gcAdditive C → gcConstaClosed κ C → gcLinear C

def gcPartialConstaShift {m : ℕ} (κ : GcFour) (j : ℕ) (u : GcWord (Fin (m+1))) :
    GcWord (Fin (m+1)) := fun i =>
  if h : j ≤ i.val then u ⟨i.val-j,by omega⟩
  else if h' : j ≤ m+1 then gcMul κ (u ⟨m+1+i.val-j,by omega⟩)
  else 0

lemma gcPartialShiftStep {m j : ℕ} (h : j ≤ m) (κ : GcFour) (u : GcWord (Fin (m+1))) :
    gcPartialConstaShift κ (j+1) u = gcRightShift (gcMul κ) (gcPartialConstaShift κ j u) := by
  funext i
  refine Fin.cases ?_ (fun l => ?_) i
  · simp only [gcRightShift,Fin.cons_zero,gcPartialConstaShift,Fin.val_zero,Fin.val_last,
      dif_neg (by omega : ¬j+1≤0),dif_pos (by omega : j+1≤m+1),dif_pos h]
    congr 2
    apply Fin.ext
    change m+1+0-(j+1) = m-j
    omega
  · simp only [gcRightShift,Fin.cons_succ,gcPartialConstaShift,Fin.val_succ,Fin.val_castSucc]
    by_cases q : j ≤ l.val
    · rw [dif_pos (by omega : j+1 ≤ l.val+1),dif_pos q]
      congr 1
      exact Fin.ext (by change l.val+1-(j+1) = l.val-j; omega)
    · rw [dif_neg (by omega : ¬j+1 ≤ l.val+1),dif_neg q,dif_pos (by omega : j+1 ≤ m+1),
        dif_pos (by omega : j ≤ m+1)]
      congr 2
      apply Fin.ext
      change m+1+(l.val+1)-(j+1) = m+1+l.val-j
      omega

lemma gcMulFromConsta {m : ℕ} {κ : GcFour} {C : Set (GcWord (Fin (m+1)))}
    (hc : gcConstaClosed κ C) {u : GcWord (Fin (m+1))} (hu : u ∈ C) :
    (fun i => gcMul κ (u i)) ∈ C := by
  have it (j : ℕ) (bound : j ≤ m+1) : gcPartialConstaShift κ j u ∈ C := by
    induction j with
    | zero =>
        have eq : gcPartialConstaShift κ 0 u = u := by
          funext i
          simp [gcPartialConstaShift]
        rwa [eq]
    | succ j ih =>
        rw [gcPartialShiftStep (by omega : j ≤ m)]
        exact hc _ (ih (by omega))
  have eq : gcPartialConstaShift κ (m+1) u = fun i => gcMul κ (u i) := by
    funext i
    simp [gcPartialConstaShift,show ¬ m+1 ≤ i.val by omega]
  rw [← eq]
  exact it (m+1) le_rfl

lemma gcTwoOmega2 : ∀ x : GcFour, gcMul gcOmega2 (gcMul gcOmega2 x) = gcMul gcOmega x := by
  decide

theorem gcProveExtraConstaLinear : gcExtraConstaLinear := by
  intro m κ C hκ hadd hclosed
  refine ⟨hadd, ?_⟩
  intro u hu
  rcases hκ with rfl | rfl
  · exact gcMulFromConsta hclosed hu
  · have once := gcMulFromConsta hclosed hu
    have twice := gcMulFromConsta hclosed once
    change (fun i => gcMul gcOmega (u i)) ∈ C
    simpa only [gcTwoOmega2] using twice


open scoped BigOperators

abbrev gbSym := ZMod 2 × ZMod 2
abbrev gbWord (n : ℕ) := Fin n → gbSym
abbrev gbWords (n : ℕ) := Finset (gbWord n)

def gbTracePair (u v : gbSym) : ZMod 2 :=
  u.1 * v.2 + u.2 * v.1

def gbDot {n : ℕ} (u v : gbWord n) : ZMod 2 :=
  ∑ i, gbTracePair (u i) (v i)

def gbWeight {n : ℕ} (w : gbWord n) : ℕ :=
  (Finset.univ.filter (fun i => w i ≠ 0)).card

def gbAdditive {n : ℕ} (C : gbWords n) : Prop :=
  0 ∈ C ∧ ∀ u ∈ C, ∀ v ∈ C, u + v ∈ C

noncomputable def gbDual {n : ℕ} (C : gbWords n) : gbWords n := by
  classical
  exact Finset.univ.filter (fun w => ∀ v ∈ C, gbDot w v = 0)

theorem gbMemDual {n : ℕ} {C : gbWords n} {w : gbWord n} :
    w ∈ gbDual C ↔ ∀ v ∈ C, gbDot w v = 0 := by
  classical
  simp [gbDual]

def gbSelfOrthogonal {n : ℕ} (C : gbWords n) : Prop :=
  C ⊆ gbDual C

def gbSelfDual {n : ℕ} (C : gbWords n) : Prop :=
  gbAdditive C ∧ gbDual C = C

def gbEven {n : ℕ} (C : gbWords n) : Prop :=
  ∀ w ∈ C, Even (gbWeight w)

def gbDistanceAtLeast {n : ℕ} (C : gbWords n) (d : ℕ) : Prop :=
  ∀ w ∈ C, w ≠ 0 → d ≤ gbWeight w

def gbMinWeight {n : ℕ} (C : gbWords n) (d : ℕ) : Prop :=
  gbDistanceAtLeast C d ∧ ∃ w ∈ C, w ≠ 0 ∧ gbWeight w = d

def gbQCode (n k d : ℕ) (C : gbWords n) : Prop :=
  k ≤ n ∧ 0 < d ∧ gbAdditive C ∧ gbSelfOrthogonal C ∧
    C.card = 2 ^ (n - k) ∧ (gbDual C).card = 2 ^ (n+k) ∧
    (if k = 0 then gbDual C = C ∧ gbMinWeight C d else
      ∀ w ∈ gbDual C, w ∉ C → d ≤ gbWeight w)

def gbPure (n k d : ℕ) (C : gbWords n) : Prop :=
  gbQCode n k d C ∧ gbDistanceAtLeast (gbDual C) d

def gbWeightEnumerator {n : ℕ} (C : gbWords n) (x y : ℚ) : ℚ :=
  ∑ w ∈ C, x^(n-gbWeight w) * y^(gbWeight w)

inductive gbPoly
  | c (q : ℚ)
  | x | y
  | add (a b : gbPoly)
  | mul (a b : gbPoly)

def gbPolyEval (x y : ℚ) : gbPoly → ℚ
  | .c q => q
  | .x => x
  | .y => y
  | .add a b => gbPolyEval x y a + gbPolyEval x y b
  | .mul a b => gbPolyEval x y a * gbPolyEval x y b

def gbPolynomialIn (W : ℚ → ℚ → ℚ) (p q : ℚ → ℚ → ℚ) : Prop :=
  ∃ f : gbPoly, ∀ x y, W x y = gbPolyEval (p x y) (q x y) f


abbrev gbLocalEquiv := {e : Equiv.Perm gbSym // e 0 = 0}
abbrev gbCodeAction (n : ℕ) := Equiv.Perm (Fin n) × (Fin n → gbLocalEquiv)

def gbAct {n : ℕ} (act : gbCodeAction n) (w : gbWord n) : gbWord n :=
  fun i => act.2 i |>.val (w (act.1 i))

def gbEquivalent {n : ℕ} (C D : gbWords n) : Prop :=
  ∃ act : gbCodeAction n, ∀ w, w ∈ C ↔ gbAct act w ∈ D

noncomputable def gbAutomorphismCount {n : ℕ} (C : gbWords n) : ℕ := by
  classical
  letI : Fintype (gbCodeAction n) := Fintype.ofFinite _
  exact (Finset.univ.filter (fun act : gbCodeAction n =>
    ∀ w, w ∈ C ↔ gbAct act w ∈ C)).card

noncomputable def gbSelfDualCodes (n : ℕ) : Finset (gbWords n) := by
  classical
  exact Finset.univ.filter gbSelfDual

def gbRepresentatives {n : ℕ} (R : Finset (gbWords n)) : Prop :=
  R ⊆ gbSelfDualCodes n ∧
    ∀ C ∈ gbSelfDualCodes n, ∃! D, D ∈ R ∧ gbEquivalent C D

def gbDCode {n : ℕ} (plus : Bool) (w : gbWord n) : Prop :=
  ∃ z : gbSym,
    (z = 0 ∨ plus = true ∧ z = (0, 1)) ∧
    (∀ i, w i + z = 0 ∨ w i + z = (1, 0)) ∧
    Even (gbWeight (fun i => w i + z))

def gbClaim16 : Prop :=
  ∀ (n : ℕ) (C : gbWords n), gbSelfDual C →
  (∀ x y : ℚ, gbWeightEnumerator C ((x+3*y)/2) ((x-y)/2) = gbWeightEnumerator C x y) ∧
    gbPolynomialIn (gbWeightEnumerator C) (fun x y => x+y) (fun x y => x^2+3*y^2) ∧
    ∀ d, gbMinWeight C d → d ≤ n/2 + 1

def gbClaim17 : Prop :=
  ∀ (n : ℕ) (C : gbWords n), gbSelfDual C → gbEven C →
    gbPolynomialIn (gbWeightEnumerator C)
      (fun x y => x^2+3*y^2) (fun x y => y^2 * (x^2-y^2)^2) ∧
    ∀ d, gbMinWeight C d → d ≤ 2*(n/6)+2

def gbClaim18 : Prop :=
  ∀ (n : ℕ) (C : gbWords n) (c : ℤ), gbSelfDual C →
    1 < c → (∀ w ∈ C, c ∣ (gbWeight w : ℤ)) → c = 2

def gbClaim19 : Prop :=
  ∀ n : ℕ,
    (gbSelfDualCodes n).card = ∏ j ∈ Finset.Icc 1 n, (2^j + 1) ∧
    ∃ R : Finset (gbWords n), gbRepresentatives R ∧
      ∑ C ∈ R, (1 : ℚ) / gbAutomorphismCount C =
        (∏ j ∈ Finset.Icc 1 n, ((2 : ℚ)^j+1)) / (6^n*(n.factorial : ℚ))

def gbClaim20 : Prop :=
  ∀ (n : ℕ) (C : gbWords n),
    gbAdditive C → gbSelfOrthogonal C →
    (∀ i : Fin n, ∃ u ∈ C, u i ≠ 0) →
    (∀ w ∈ C, ∃ T : gbWords n, T ⊆ C ∧ (∀ u ∈ T, gbWeight u = 2) ∧
      w = ∑ u ∈ T, u) →
    ∃ (m : ℕ) (sizes : Fin m → ℕ) (hasPlus : Fin m → Bool)
      (coords : (Σ i : Fin m, Fin (sizes i)) ≃ Fin n)
      (symbols : Fin n → gbLocalEquiv),
      (∀ i, 2 ≤ sizes i ∧ (hasPlus i = true → sizes i = 2)) ∧
        ∀ w, w ∈ C ↔ ∀ i, gbDCode (hasPlus i)
          (fun j => (symbols (coords ⟨i,j⟩)).val (w (coords ⟨i,j⟩)))

def gbKrawtchouk (j r n : ℕ) : ℚ :=
  ∑ s ∈ Finset.range (j+1),
    (-1 : ℚ)^s * 3^(j-s) * (r.choose s : ℚ) * ((n-r).choose (j-s) : ℚ)

def gbLPFeasible (n k d : ℕ) (A Ap : ℕ → ℚ) : Prop :=
  (∀ j, n < j → A j = 0 ∧ Ap j = 0) ∧
  A 0 = 1 ∧ A 1 = 0 ∧
  (∀ j, 2 ≤ j → j ≤ n → 0 ≤ A j) ∧
  (∑ j ∈ Finset.range (n+1), A j) = 2^(n-k) ∧
  (∀ j ≤ n, Ap j = (1 / 2^(n-k)) *
    ∑ r ∈ Finset.range (n+1), gbKrawtchouk j r n * A r) ∧
  (∀ j, j < d → A j = Ap j) ∧
  (∀ j, d ≤ j → j ≤ n → A j ≤ Ap j) ∧
  (let evenMass := ∑ r ∈ Finset.range (n+1), A (2*r)
   evenMass = ((2 : ℚ) ^ (n-k))/2 ∨ evenMass = (2 : ℚ) ^ (n-k)) ∧
  ∀ j ≤ n, (2/(2 : ℚ)^(n-k)) *
    (∑ r ∈ Finset.range (n+1), gbKrawtchouk j (2*r) n * A (2*r)) ≥ Ap j

def gbClaim21 : Prop :=
  ∀ (n k d : ℕ) (C : gbWords n), gbQCode n k d C →
    (∀ w ∈ C, gbWeight w ≠ 1) →
    ∃ A Ap : ℕ → ℚ, gbLPFeasible n k d A Ap

def gbCoefficients (n : ℕ) (A : Fin (n+1) → ℚ) (x y : ℚ) : ℚ :=
  ∑ j : Fin (n+1), A j * x^(n-j.val) * y^j.val

def gbClaim22 : Prop :=
  ∀ (n k d : ℕ), (∃ C : gbWords n, gbQCode n k d C) →
    ∃ W Wp S : Fin (n+1) → ℚ,
      gbCoefficients n W 1 0 = 1 ∧ gbCoefficients n Wp 1 0 = 1 ∧
      (∀ x y, gbCoefficients n Wp x y =
        2^k * gbCoefficients n W ((x+3*y)/2) ((x-y)/2)) ∧
      (∀ x y, gbCoefficients n S x y =
        2^k * gbCoefficients n W ((x+3*y)/2) ((y-x)/2)) ∧
      (∀ j : Fin (n+1), j.val < d → Wp j - W j = 0) ∧
      ∀ j : Fin (n+1), 0 ≤ W j ∧ 0 ≤ Wp j - W j ∧ 0 ≤ S j

def gbClaim23 : Prop :=
  ∀ (n k d : ℕ), (∃ C : gbWords n, gbPure n k d C) →
    (k : ℤ) ≤ n - 2*d + 2

def gbMDSProfile (n k d : ℕ) : Prop :=
  (1 ≤ n ∧ k = n ∧ d = 1) ∨
  (2 ≤ n ∧ Even n ∧ k+2=n ∧ d=2) ∨
  (n=5 ∧ k=1 ∧ d=3) ∨ (n=6 ∧ k=0 ∧ d=4)

def gbClaim24 : Prop :=
  (∀ (n k d : ℕ) (C : gbWords n), gbPure n k d C →
    (k : ℤ) = n-2*d+2 → gbMDSProfile n k d) ∧
  ∀ (n k d : ℕ), gbMDSProfile n k d →
    ∃ (C : gbWords n), gbPure n k d C ∧
      ∀ D : gbWords n, gbPure n k d D → gbEquivalent C D

theorem gbWeightBound {n : ℕ} (w : gbWord n) : gbWeight w ≤ n := by
  unfold gbWeight
  simpa using Finset.card_filter_le Finset.univ (fun i : Fin n => w i ≠ 0)

theorem gbDotZero {n : ℕ} (u : gbWord n) : gbDot 0 u = 0 := by
  simp [gbDot, gbTracePair]

theorem gbDotAddRight {n : ℕ} (u v w : gbWord n) :
    gbDot u (v+w) = gbDot u v + gbDot u w := by
  simp only [gbDot, gbTracePair, Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem gbCharTwo (x : ZMod 2) : x + x = 0 := by
  have fall : ∀ x : ZMod 2, x+x=0 := by decide
  exact fall x

theorem gbWordTwo {n : ℕ} (x : gbWord n) : x+x=0 := by
  funext i
  exact Prod.ext (gbCharTwo (x i).1) (gbCharTwo (x i).2)

theorem gbSingleton {n d : ℕ} (C : gbWords n) (hd : d ≤ n+1)
    (hadd : gbAdditive C) (hmin : gbDistanceAtLeast C d) :
    C.card ≤ 4^(n+1-d) := by
  classical
  let m := n+1-d
  by_cases hd0 : d = 0
  · subst d
    calc
      C.card ≤ Fintype.card (gbWord n) := Finset.card_le_univ C
      _ = 4^n := by simp [gbWord, gbSym, Fintype.card_pi_const, Fintype.card_prod]
      _ ≤ 4^(n+1-0) := by gcongr; omega
  have hm : m ≤ n := by dsimp [m]; omega
  let cut (w : gbWord n) : Fin m → gbSym := fun i => w (Fin.castLE hm i)
  have inj : Set.InjOn cut ↑C := by
    intro u hu v hv huv
    by_contra huv'
    have hwne : u+v ≠ 0 := by
      intro E
      have E' : u+v+v = 0+v := congrArg (· + v) E
      rw [add_assoc, gbWordTwo, add_zero, zero_add] at E'
      exact huv' E'
    have hlow : gbWeight (u+v) ≤ n-m := by
      have hsub : (Finset.univ.filter (fun i : Fin n => (u+v) i ≠ 0)) ⊆
          (Finset.univ.filter (fun i : Fin n => m ≤ i.val)) := by
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra! hlt
        have eqUV := congrFun huv ⟨i.val,hlt⟩
        change u i = v i at eqUV
        exact hi.2 (by change (u i + v i) = 0; rw [eqUV]; exact congrFun (gbWordTwo v) i)
      have hcard : (Finset.univ.filter (fun i : Fin n => m ≤ i.val)).card = n-m := by
        let tail (j : Fin (n-m)) : Fin n := ⟨m+j.val, by omega⟩
        have himage : Finset.univ.image tail = Finset.univ.filter (fun i : Fin n => m ≤ i.val) := by
          ext i
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨j, rfl⟩
            exact Nat.le_add_right m _
          · intro hi
            refine ⟨⟨i.val-m, by omega⟩, ?_⟩
            apply Fin.ext
            simp [tail]
            omega
        rw [← himage, Finset.card_image_of_injective _]
        · simp
        · intro a b hab
          apply Fin.ext
          have hh := congrArg Fin.val hab
          simp [tail] at hh
          omega
      rw [← hcard]
      exact Finset.card_le_card hsub
    have hh := hmin (u+v) (hadd.2 u hu v hv) hwne
    dsimp [m] at hlow
    omega
  calc
    C.card = (C.image cut).card := (Finset.card_image_of_injOn inj).symm
    _ ≤ Fintype.card (Fin m → gbSym) := Finset.card_le_univ _
    _ = 4^m := by simp [gbSym, Fintype.card_pi_const, Fintype.card_prod]

theorem gbProve23 : gbClaim23 := by
  intro n k d hex
  obtain ⟨C, hq, hp⟩ := hex
  have hc : (gbDual C).card = 2^(n+k) := hq.2.2.2.2.2.1
  have hdual : gbAdditive (gbDual C) := by
    refine ⟨gbMemDual.mpr (fun v hv => gbDotZero v), ?_⟩
    intro u hu v hv
    apply gbMemDual.mpr
    intro w hw
    have symm (a b : gbWord n) : gbDot a b = gbDot b a := by
      unfold gbDot
      apply Finset.sum_congr rfl
      intro i _
      unfold gbTracePair
      ring
    rw [symm (u+v) w, gbDotAddRight, symm w u, symm w v,
      gbMemDual.mp hu w hw, gbMemDual.mp hv w hw, add_zero]
  have hd : d ≤ n+1 := by
    have h0 := hdual.1
    have hn0 : 0 < n+k := by
      by_contra! hz
      have hz' : n=0 ∧ k=0 := by omega
      have hmin := (if_pos hz'.2 : (if k=0 then gbDual C = C ∧ gbMinWeight C d else
        ∀ w ∈ gbDual C, w ∉ C → d ≤ gbWeight w) = (gbDual C=C ∧ gbMinWeight C d))
      have hn := hq.2.2.2.2.2.2
      rw [hmin] at hn
      obtain ⟨w, hw, hwne, _⟩ := hn.2.2
      apply hwne
      have hzero : n = 0 := hz'.1
      funext i
      have injury := i.isLt
      omega
    have hh : 1 < (gbDual C).card := by
      rw [hc]
      exact one_lt_pow₀ (by decide : (1:ℕ)<2) hn0.ne'
    have he : ∃ w ∈ gbDual C, w ≠ 0 := by
      by_contra! hall
      have hsub : gbDual C ⊆ {0} := fun w hw => Finset.mem_singleton.mpr (hall w hw)
      have := Finset.card_le_card hsub
      simp at this
      omega
    obtain ⟨w,hw,hwne⟩ := he
    exact le_trans (hp w hw hwne) (le_trans (gbWeightBound w) (Nat.le_succ _))
  have H := gbSingleton (gbDual C) hd hdual hp
  rw [hc] at H
  have hh : 2^(n+k) ≤ 2^(2*(n+1-d)) := by
    rw [pow_mul]
    exact H
  have hExp : n+k ≤ 2*(n+1-d) := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 hh
  omega



def gbSingletonRelation : Prop :=
  ∀ (n k d : ℕ), 0 < d →
    (Odd d → ((k : ℤ) ≤ n-2*d+2 ↔ k + 4*((d-1)/2) ≤ n)) ∧
    (Even d → (k : ℤ) ≤ n-2*d+2 → k + 4*((d-1)/2) + 2 ≤ n)

theorem gbProveSingletonRelation : gbSingletonRelation := by
  intro n k d hd
  constructor
  · rintro ⟨a, ha⟩
    omega
  · rintro ⟨a, ha⟩
    omega

theorem gbLengthZeroCase :
    ∃ C : gbWords 0, gbSelfDual C ∧ ∀ w ∈ C, (3 : ℤ) ∣ (gbWeight w : ℤ) := by
  classical
  let C : gbWords 0 := {0}
  have zeroOnly (w : gbWord 0) : w = 0 := funext (fun i => Fin.elim0 i)
  refine ⟨C, ⟨⟨Finset.mem_singleton_self _, ?_⟩, ?_⟩, ?_⟩
  · intro u hu v hv
    unfold C
    exact Finset.mem_singleton.mpr (zeroOnly (u+v))
  · ext w
    rw [gbMemDual]
    change (∀ v ∈ C, gbDot w v = 0) ↔ w ∈ ({0} : gbWords 0)
    have h : w = 0 := zeroOnly w
    constructor
    · intro _; simpa [h]
    · intro _ v hv; rw [h]; exact gbDotZero v
  · intro w hw
    have h : gbWeight w = 0 := by simpa using gbWeightBound w
    simp [h]



noncomputable def gbDiagonal : gbWords 2 := Finset.univ.image (fun a : gbSym => (fun _ : Fin 2 => a))

theorem gbMemDiagonal (w : gbWord 2) : w ∈ gbDiagonal ↔ w 0 = w 1 := by
  classical
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    rfl
  · intro h
    apply Finset.mem_image.mpr
    refine ⟨w 0, Finset.mem_univ _, ?_⟩
    funext i
    fin_cases i
    · rfl
    · exact h

theorem gbEqTwoCases {u v : gbWord 2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

theorem gbWeight2 (w : gbWord 2) :
    gbWeight w = (if w 0 = 0 then 0 else 1) + (if w 1 = 0 then 0 else 1) := by
  classical
  unfold gbWeight
  rw [Finset.card_filter, Fin.sum_univ_two]
  by_cases h0 : w 0 = 0 <;> by_cases h1 : w 1 = 0 <;> simp [h0,h1]

theorem gbTraceNondegenerate (a : gbSym) :
    (∀ b, gbTracePair a b = 0) → a = 0 := by
  have generic : ∀ a : gbSym, (∀ b, gbTracePair a b = 0) → a = 0 := by decide
  exact generic a

theorem gbDotDiagonal (w : gbWord 2) (a : gbSym) :
    gbDot w (fun _ => a) = gbTracePair (w 0 + w 1) a := by
  rw [gbDot, Fin.sum_univ_two]
  simp only [gbTracePair, Prod.fst_add, Prod.snd_add]
  ring

theorem gbDiagonalDual : gbDual gbDiagonal = gbDiagonal := by
  ext w
  rw [gbMemDual, gbMemDiagonal]
  constructor
  · intro hw
    have H : w 0 + w 1 = 0 := by
      apply gbTraceNondegenerate
      intro a
      rw [← gbDotDiagonal]
      exact hw _ ((gbMemDiagonal _).2 rfl)
    have H' := congrArg (· + w 1) H
    rw [add_assoc, (show w 1 + w 1 = 0 from congrFun (gbWordTwo w) 1), add_zero, zero_add] at H'
    exact H'
  · intro h v hv
    have e := (gbMemDiagonal _).1 hv
    rw [gbEqTwoCases (v:=fun _ => v 0) (u:=v) rfl e.symm, gbDotDiagonal, h]
    rw [show w 1 + w 1 = 0 from congrFun (gbWordTwo w) 1]
    simp [gbTracePair]

theorem gbDiagonalCode : gbQCode 2 0 2 gbDiagonal := by
  have hg : gbDiagonal.card = 4 := by
    unfold gbDiagonal
    rw [Finset.card_image_of_injective]
    · simp [gbSym]
    · exact fun a b h => congrFun h 0
  have ha : gbAdditive gbDiagonal := by
    refine ⟨(gbMemDiagonal _).2 rfl, ?_⟩
    intro u hu v hv
    apply (gbMemDiagonal _).2
    simp only [Pi.add_apply, (gbMemDiagonal _).1 hu, (gbMemDiagonal _).1 hv]
  have hmin : gbMinWeight gbDiagonal 2 := by
    constructor
    · intro u hu hu0
      have same := (gbMemDiagonal _).1 hu
      have hn0 : u 0 ≠ 0 := by
        intro z
        exact hu0 (gbEqTwoCases z (same ▸ z))
      simp [gbWeight2, ←same, hn0]
    · let w : gbWord 2 := fun _ => (1,0)
      refine ⟨w, (gbMemDiagonal _).2 rfl, ?_, ?_⟩
      · intro h
        have hh := congrArg Prod.fst (congrFun h 0)
        change (1 : ZMod 2) = 0 at hh
        exact one_ne_zero hh
      · have hn : ((1, 0) : gbSym) ≠ 0 := by decide
        simp [gbWeight2, w, hn]
  refine ⟨by decide, by decide, ha, ?_, by simpa using hg, ?_, ?_⟩
  · rw [gbSelfOrthogonal, gbDiagonalDual]
  · simpa [gbDiagonalDual] using hg
  · simpa using And.intro gbDiagonalDual hmin

theorem gbCode2Inj (C : gbWords 2) (hC : gbQCode 2 0 2 C) (i : Fin 2) :
    Function.Injective (fun w : ↥C => w.val i) := by
  intro u v he
  change u.val i = v.val i at he
  have addMem := hC.2.2.1.2 u.val u.property v.val v.property
  have hMin : gbDistanceAtLeast C 2 := by
    have hh := hC.2.2.2.2.2.2
    simp only [ite_cond_eq_true, eq_self] at hh
    exact hh.2.1
  have Hz : u.val + v.val = 0 := by
    by_contra hne
    have hwt := hMin (u.val+v.val) addMem hne
    have Hi : (u.val+v.val) i = 0 := by
      change u.val i + v.val i = 0
      rw [he]
      exact congrFun (gbWordTwo v.val) i
    have hsmall : gbWeight (u.val+v.val) ≤ 1 := by
      rw [gbWeight2]
      fin_cases i
      · have hh : (u.val+v.val) 0 = 0 := Hi
        simp [hh]
        split <;> decide
      · have hh : (u.val+v.val) 1 = 0 := Hi
        simp [hh]
        split <;> decide
    omega
  have Hz' := congrArg (· + v.val) Hz
  rw [add_assoc, gbWordTwo, add_zero, zero_add] at Hz'
  exact Subtype.ext Hz'

theorem gbUniqueCode2 (C : gbWords 2) (hC : gbQCode 2 0 2 C) : gbEquivalent C gbDiagonal := by
  classical
  have card : Fintype.card ↥C = Fintype.card gbSym := by
    simpa [gbSym] using hC.2.2.2.2.1
  let e0 : ↥C ≃ gbSym := Equiv.ofBijective (fun w : ↥C => w.val 0)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨gbCode2Inj C hC 0, card⟩)
  let e1 : ↥C ≃ gbSym := Equiv.ofBijective (fun w : ↥C => w.val 1)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨gbCode2Inj C hC 1, card⟩)
  let a0 : ↥C := ⟨0,hC.2.2.1.1⟩
  have hz0 : e0 a0 = 0 := rfl
  have hz1 : e1 a0 = 0 := rfl
  let e : Equiv.Perm gbSym := e1.symm.trans e0
  have he0 : e 0 = 0 := by
    rw [← hz1]
    change e0 (e1.symm (e1 a0)) = 0
    rw [e1.symm_apply_apply, hz0]
  let D : gbCodeAction 2 := (Equiv.refl _, fun i =>
    if i=0 then ⟨Equiv.refl _,rfl⟩ else ⟨e,he0⟩)
  refine ⟨D, fun w => ?_⟩
  rw [gbMemDiagonal]
  have hD0 : gbAct D w 0 = w 0 := by simp [gbAct,D]
  have hD1 : gbAct D w 1 = e (w 1) := by simp [gbAct,D]
  rw [hD0, hD1]
  constructor
  · intro hw
    change e0 ⟨w,hw⟩ = e0 (e1.symm (e1 ⟨w,hw⟩))
    rw [e1.symm_apply_apply]
  · intro hw
    let u : ↥C := e1.symm (w 1)
    have hu0 : u.val 0 = w 0 := hw.symm
    have hu1 : u.val 1 = w 1 := by
      change e1 (e1.symm (w 1)) = w 1
      exact e1.apply_symm_apply (w 1)
    have eq := gbEqTwoCases hu0 hu1
    simpa [←eq] using u.property

abbrev gbTwoQState := Fin 2 → Fin 2 → ℂ

def gbFlip2 (i : Fin 2) : Fin 2 := if i=0 then 1 else 0

def gbIsBellSinglet (v : gbTwoQState) : Prop :=
  (∀ i j, v (gbFlip2 i) (gbFlip2 j) = -v i j) ∧
  (∀ i j, (if i=j then (1:ℂ) else -1) * v i j = -v i j)

noncomputable def gbBellSinglet : gbTwoQState := fun i j =>
  let a : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  if i=0 ∧ j=1 then a else if i=1 ∧ j=0 then -a else 0

def gbEPR : Prop :=
  gbQCode 2 0 2 gbDiagonal ∧
  (∀ C : gbWords 2, gbQCode 2 0 2 C → gbEquivalent C gbDiagonal) ∧
  gbIsBellSinglet gbBellSinglet ∧
  (∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (gbBellSinglet i j)) = 1 ∧
  ∀ v : gbTwoQState, gbIsBellSinglet v →
    ∃! c : ℂ, ∀ i j, v i j = c * gbBellSinglet i j

theorem gbProveEPR : gbEPR := by
  have positive := Real.sqrt_pos.2 (show (0:ℝ)<2 by norm_num)
  let a : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have a_ne : a ≠ 0 := Complex.ofReal_ne_zero.mpr (one_div_ne_zero positive.ne')
  refine ⟨gbDiagonalCode, gbUniqueCode2, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [gbFlip2, gbBellSinglet, a]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [gbBellSinglet, a]
  · simp only [Fin.sum_univ_two]
    norm_num [gbBellSinglet, Complex.normSq_ofReal]
  · intro v hp
    have h00 := hp.2 0 0
    have h11 := hp.2 1 1
    have h10 := hp.1 0 1
    simp at h00 h11
    have z00 : v 0 0 = 0 := by
      have E : (2:ℂ) * v 0 0 = 0 := by linear_combination h00
      exact (mul_eq_zero.mp E).resolve_left (by norm_num)
    have z11 : v 1 1 = 0 := by
      have E : (2:ℂ) * v 1 1 = 0 := by linear_combination h11
      exact (mul_eq_zero.mp E).resolve_left (by norm_num)
    have z10 : v 1 0 = -v 0 1 := by simpa [gbFlip2] using h10
    have eq : (v 0 1 / a) * a = v 0 1 := div_mul_cancel₀ _ a_ne
    refine ⟨v 0 1 / a, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j
      · simpa [gbBellSinglet] using z00
      · simpa [gbBellSinglet,a] using eq.symm
      · simpa [gbBellSinglet,z10,a] using congrArg Neg.neg eq.symm
      · simpa [gbBellSinglet] using z11
    · intro b hb
      have hh := hb 0 1
      change v 0 1 = b * a at hh
      exact (eq_div_iff a_ne).2 hh.symm



def gbSign (b : ZMod 2) : ℚ := if b = 0 then 1 else -1

theorem gbSignAdd (a b : ZMod 2) : gbSign (a+b) = gbSign a * gbSign b := by
  let h : ∀ a b : ZMod 2, gbSign (a+b) = gbSign a * gbSign b := by decide +kernel
  exact h a b

theorem gbSignSum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) :
    gbSign (∑ i ∈ s, f i) = ∏ i ∈ s, gbSign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gbSign]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, gbSignAdd, ih]

theorem gbDotSymmetric {n : ℕ} (u v : gbWord n) : gbDot u v = gbDot v u := by
  unfold gbDot
  apply Finset.sum_congr rfl
  intro i _
  unfold gbTracePair
  ring

theorem gbCharacterDual {n : ℕ} (C : gbWords n) (w : gbWord n)
    (hc : gbAdditive C) :
    ∑ u ∈ C, gbSign (gbDot w u) = if w ∈ gbDual C then (C.card : ℚ) else 0 := by
  classical
  by_cases h : w ∈ gbDual C
  · rw [if_pos h]
    calc
      _ = ∑ _u ∈ C, (1:ℚ) := by
        apply Finset.sum_congr rfl
        intro u hu
        simp [gbSign, gbMemDual.mp h u hu]
      _ = _ := by simp
  · rw [if_neg h]
    rw [gbMemDual] at h
    push_neg at h
    obtain ⟨u0, hu0, hneg⟩ := h
    have hs : gbSign (gbDot w u0) = -1 := if_neg hneg
    have H : (∑ u ∈ C, gbSign (gbDot w (u+u0))) = ∑ u ∈ C, gbSign (gbDot w u) := by
      refine Finset.sum_bij' (fun u _ => u+u0) (fun u _ => u+u0)
        (fun u hu => hc.2 u hu u0 hu0) (fun u hu => hc.2 u hu u0 hu0)
        (fun u _ => ?_) (fun u _ => ?_) (fun u _ => rfl)
      · rw [add_assoc, gbWordTwo, add_zero]
      · rw [add_assoc, gbWordTwo, add_zero]
    simp_rw [gbDotAddRight, gbSignAdd, hs, ← Finset.sum_mul] at H
    linear_combination (-1/2 : ℚ) * H

theorem gbWeightProduct {n : ℕ} (w : gbWord n) (x y : ℚ) :
    ∏ i : Fin n, (if w i = 0 then x else y) =
      x^(n-gbWeight w) * y^gbWeight w := by
  classical
  let notzero (i : Fin n) : Prop := w i ≠ 0
  have split := Finset.prod_filter_mul_prod_filter_not Finset.univ notzero
    (fun i : Fin n => if w i = 0 then x else y)
  have cardEq : (Finset.univ.filter (fun i : Fin n => ¬notzero i)).card =
      n-gbWeight w := by
    have H := Finset.card_filter_add_card_filter_not (s := Finset.univ) notzero
    have hn : (Finset.univ : Finset (Fin n)).card = n := by simp
    change gbWeight w + _ = _ at H
    rw [hn] at H
    omega
  have H1 : ∏ i ∈ Finset.univ.filter notzero, (if w i = 0 then x else y) =
      y^gbWeight w := by
    rw [show gbWeight w = (Finset.univ.filter notzero).card from rfl, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    exact if_neg (Finset.mem_filter.mp hi).2
  have H2 : ∏ i ∈ Finset.univ.filter (fun i => ¬notzero i), (if w i = 0 then x else y) =
      x^(n-gbWeight w) := by
    rw [← cardEq, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    exact if_pos (Classical.not_not.mp (Finset.mem_filter.mp hi).2)
  rw [H1,H2] at split
  rw [←split, mul_comm]

theorem gbLocalFourier (a : gbSym) (x y : ℚ) :
    ∑ b : gbSym, gbSign (gbTracePair b a) * (if b=0 then x else y) =
      if a=0 then x+3*y else x-y := by
  classical
  let e (b : gbSym) : ℚ := if b=0 then 1 else 0
  let ne (b : gbSym) : ℚ := if b=0 then 0 else 1
  have coeffs : ∀ a : gbSym,
      (∑ b : gbSym, gbSign (gbTracePair b a) * (if b=0 then 1 else 0)) = 1 ∧
      (∑ b : gbSym, gbSign (gbTracePair b a) * (if b=0 then 0 else 1)) =
        (if a=0 then 3 else -1) := by decide +kernel
  have hc : ∀ b : gbSym, (if b=0 then x else y) =
      e b * x + ne b * y := by
    intro b
    by_cases h : b=0 <;> simp [e,ne,h]
  simp_rw [hc, mul_add, ←mul_assoc, Finset.sum_add_distrib, ←Finset.sum_mul]
  change (∑ b : gbSym, gbSign (gbTracePair b a) * e b)*x +
    (∑ b : gbSym, gbSign (gbTracePair b a) * ne b)*y =
      (if a = 0 then x+3*y else x-y)
  have hs := coeffs a
  change (∑ b : gbSym, gbSign (gbTracePair b a) * e b) = 1 ∧
    (∑ b : gbSym, gbSign (gbTracePair b a) * ne b) = (if a=0 then 3 else -1) at hs
  rw [hs.1,hs.2]
  by_cases ha : a=0 <;> simp [ha, sub_eq_add_neg]

theorem gbWordFourier {n : ℕ} (u : gbWord n) (x y : ℚ) :
    ∑ w : gbWord n,
      gbSign (gbDot w u) * (x^(n-gbWeight w)*y^gbWeight w) =
    (x+3*y)^(n-gbWeight u)*(x-y)^gbWeight u := by
  classical
  simp_rw [gbDot, gbSignSum, ← gbWeightProduct _ x y, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (a : gbSym) => gbSign (gbTracePair a (u i)) * (if a=0 then x else y))]
  simp_rw [gbLocalFourier]
  exact gbWeightProduct u (x+3*y) (x-y)

theorem gbMacWilliams {n : ℕ} (C : gbWords n) (hc : gbAdditive C) (x y : ℚ) :
    (C.card : ℚ) * gbWeightEnumerator (gbDual C) x y =
      gbWeightEnumerator C (x+3*y) (x-y) := by
  classical
  calc
    _ = ∑ w : gbWord n, (if w ∈ gbDual C then (C.card : ℚ) else 0) *
        (x^(n-gbWeight w) * y^gbWeight w) := by
      simp [gbWeightEnumerator, gbDual, Finset.sum_filter, ite_mul, Finset.mul_sum]
    _ = ∑ w : gbWord n, ∑ u ∈ C, gbSign (gbDot w u) *
        (x^(n-gbWeight w) * y^gbWeight w) := by
      apply Finset.sum_congr rfl
      intro w _
      rw [← gbCharacterDual C w hc, Finset.sum_mul]
    _ = ∑ u ∈ C, ∑ w : gbWord n, gbSign (gbDot w u) *
        (x^(n-gbWeight w) * y^gbWeight w) := Finset.sum_comm
    _ = _ := by
      rw [gbWeightEnumerator]
      simp only [gbWordFourier]

theorem gbSelfDualCard {n : ℕ} {C : gbWords n} (hc : gbSelfDual C) :
    C.card = 2^n := by
  have h := gbMacWilliams C hc.1 1 1
  rw [hc.2] at h
  have hzero (u : gbWord n) : gbWeight u = 0 ↔ u=0 := by
    constructor
    · intro hu
      funext i
      have hf := Finset.card_eq_zero.mp hu
      by_contra hz
      have hm : i ∈ Finset.univ.filter (fun j : Fin n => u j ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
      rw [hf] at hm
      exact Finset.notMem_empty i hm
    · intro hu
      subst u
      simp [gbWeight]
  have rhs : gbWeightEnumerator C 4 0 = (4 : ℚ)^n := by
    unfold gbWeightEnumerator
    rw [Finset.sum_eq_single 0]
    · simp [gbWeight]
    · intro b hb hn
      rw [zero_pow (fun h => hn ((hzero b).1 h)), mul_zero]
    · intro hn
      exact False.elim (hn hc.1.1)
  norm_num [gbWeightEnumerator] at h
  have hh : (C.card : ℚ)^2 = (4 : ℚ)^n := by
    rw [pow_two, ←rhs]
    convert h using 1
    unfold gbWeightEnumerator
    simp
  have hpow : (4 : ℚ)^n = (2^n : ℚ)^2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hCnon : (0 : ℚ) ≤ C.card := by positivity
  have hp : (0 : ℚ) ≤ 2^n := by positivity
  have E : (C.card : ℚ) = 2^n := by
    rw [hpow] at hh
    nlinarith [sq_nonneg ((C.card : ℚ) - 2^n)]
  exact_mod_cast E

theorem gbWeightScale {n : ℕ} (C : gbWords n) (t x y : ℚ) :
    gbWeightEnumerator C (t*x) (t*y) = t^n * gbWeightEnumerator C x y := by
  unfold gbWeightEnumerator
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  have hN : n - gbWeight w + gbWeight w = n := Nat.sub_add_cancel (gbWeightBound w)
  calc
    _ = t^(n-gbWeight w + gbWeight w) * (x^(n-gbWeight w) * y^gbWeight w) := by
      rw [pow_add, mul_pow, mul_pow]
      ring
    _ = _ := by rw [hN]

theorem gbFixedSelfDual {n : ℕ} {C : gbWords n} (hc : gbSelfDual C) (x y : ℚ) :
    gbWeightEnumerator C ((x+3*y)/2) ((x-y)/2) = gbWeightEnumerator C x y := by
  have h := gbMacWilliams C hc.1 x y
  rw [hc.2, gbSelfDualCard hc] at h
  push_cast at h
  have H := gbWeightScale C (2:ℚ) ((x+3*y)/2) ((x-y)/2)
  have hx : (2:ℚ)*((x+3*y)/2) = x+3*y := by ring
  have hy : (2:ℚ)*((x-y)/2) = x-y := by ring
  rw [hx,hy,←h] at H
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) H.symm


def gbClaim5 : Prop :=
  ∀ (n k : ℕ) (C : gbWords n), gbAdditive C → C.card = 2^k →
    ∀ x y : ℚ, gbWeightEnumerator (gbDual C) x y =
      (1/(2:ℚ)^k) * gbWeightEnumerator C (x+3*y) (x-y)

theorem gbProve5 : gbClaim5 := by
  intro n k C hc hcard x y
  have H := gbMacWilliams C hc x y
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at H
  rw [← H]
  have h2 : (2:ℚ)^k ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp


def gbPolyPow (p : gbPoly) : ℕ → gbPoly
  | 0 => .c 1
  | n+1 => .mul (gbPolyPow p n) p

theorem gbPolyEvalPow (p : gbPoly) (n : ℕ) (x y : ℚ) :
    gbPolyEval x y (gbPolyPow p n) = (gbPolyEval x y p)^n := by
  induction n with
  | zero => simp [gbPolyPow, gbPolyEval]
  | succ n ih => simp [gbPolyPow, gbPolyEval, pow_succ, ih]

def gbPolyCompose (a b : gbPoly) : gbPoly → gbPoly
  | .c q => .c q
  | .x => a
  | .y => b
  | .add p q => .add (gbPolyCompose a b p) (gbPolyCompose a b q)
  | .mul p q => .mul (gbPolyCompose a b p) (gbPolyCompose a b q)

theorem gbPolyEvalCompose (p a b : gbPoly) (x y : ℚ) :
    gbPolyEval x y (gbPolyCompose a b p) =
      gbPolyEval (gbPolyEval x y a) (gbPolyEval x y b) p := by
  induction p <;> simp_all [gbPolyCompose, gbPolyEval]

theorem gbPolyEvenOdd (p : gbPoly) :
    ∃ E O : gbPoly, ∀ s t, gbPolyEval s t p =
      gbPolyEval s (t*t) E + t * gbPolyEval s (t*t) O := by
  induction p with
  | c q => exact ⟨.c q, .c 0, fun s t => by simp [gbPolyEval]⟩
  | x => exact ⟨.x, .c 0, fun s t => by simp [gbPolyEval]⟩
  | y => exact ⟨.c 0, .c 1, fun s t => by simp [gbPolyEval]⟩
  | add p q hp hq =>
    obtain ⟨Ep,Op,hp⟩ := hp
    obtain ⟨Eq,Oq,hq⟩ := hq
    exact ⟨.add Ep Eq, .add Op Oq, fun s t => by
      simp only [gbPolyEval, hp s t, hq s t]
      ring⟩
  | mul p q hp hq =>
    obtain ⟨Ep,Op,hp⟩ := hp
    obtain ⟨Eq,Oq,hq⟩ := hq
    exact ⟨.add (.mul Ep Eq) (.mul .y (.mul Op Oq)),
      .add (.mul Ep Oq) (.mul Op Eq), fun s t => by
      simp only [gbPolyEval, hp s t, hq s t]
      ring⟩

theorem gbWeightPolyRep {n : ℕ} (C : gbWords n) :
    ∃ p : gbPoly, ∀ s t, gbPolyEval s t p =
      gbWeightEnumerator C ((3*s+t)/4) ((s-t)/4) := by
  classical
  let P : gbPoly := .mul (.c (1/4)) (.add (.mul (.c 3) .x) .y)
  let Q : gbPoly := .mul (.c (1/4)) (.add .x (.mul (.c (-1)) .y))
  have hp (s t : ℚ) : gbPolyEval s t P = (3*s+t)/4 := by simp [P, gbPolyEval]; ring
  have hq (s t : ℚ) : gbPolyEval s t Q = (s-t)/4 := by simp [Q, gbPolyEval]; ring
  induction C using Finset.induction_on with
  | empty => exact ⟨.c 0, fun s t => by simp [gbPolyEval, gbWeightEnumerator]⟩
  | @insert u C hu ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨.add (.mul (gbPolyPow P (n-gbWeight u)) (gbPolyPow Q (gbWeight u))) e, ?_⟩
    intro s t
    simp [gbPolyEval, gbPolyEvalPow, hp, hq, he, gbWeightEnumerator, Finset.sum_insert hu]

theorem gbInvariantGenerator {n : ℕ} {C : gbWords n} (hc : gbSelfDual C) :
    gbPolynomialIn (gbWeightEnumerator C) (fun x y => x+y) (fun x y => x^2+3*y^2) := by
  obtain ⟨p,hp⟩ := gbWeightPolyRep C
  obtain ⟨E,O,h⟩ := gbPolyEvenOdd p
  let r : gbPoly := .add (.mul (.c 4) .y) (.mul (.c (-3)) (.mul .x .x))
  refine ⟨gbPolyCompose .x r E, ?_⟩
  intro x y
  let s := x+y
  let t := x-3*y
  have hx : (3*s+t)/4=x := by dsimp [s,t]; ring
  have hy : (s-t)/4=y := by dsimp [s,t]; ring
  have hx' : (3*s + (-t))/4=(x+3*y)/2 := by dsimp [s,t]; ring
  have hy' : (s-(-t))/4=(x-y)/2 := by dsimp [s,t]; ring
  have ht : (-t)*(-t)=t*t := by ring
  have H1 := hp s t
  rw [hx,hy,h s t] at H1
  have H2 := hp s (-t)
  rw [hx',hy',gbFixedSelfDual hc x y, h s (-t),ht] at H2
  have keep : gbWeightEnumerator C x y = gbPolyEval s (t*t) E := by
    linear_combination (-1/2 : ℚ) * H1 + (-1/2 : ℚ) * H2
  rw [gbPolyEvalCompose]
  have eq : gbPolyEval s (x^2+3*y^2) r = t*t := by
    simp [r, gbPolyEval, s, t]
    ring
  change gbWeightEnumerator C x y = gbPolyEval s (gbPolyEval s (x^2+3*y^2) r) E
  rwa [eq]

theorem gbProve16 : gbClaim16 := by
  intro n C hc
  refine ⟨gbFixedSelfDual hc, gbInvariantGenerator hc, ?_⟩
  intro d hd
  obtain ⟨w, hw, hne, hW⟩ := hd.2
  have hh : d ≤ n+1 := by rw [←hW]; exact (gbWeightBound w).trans (Nat.le_succ _)
  have H := gbSingleton C hh hc.1 hd.1
  rw [gbSelfDualCard hc] at H
  have E : 2^n ≤ 2^(2*(n+1-d)) := by rw [pow_mul]; exact H
  have D := (Nat.pow_le_pow_iff_right (by decide : 1<2)).1 E
  omega



theorem gbParityField (a b : gbSym) :
    (if a+b=0 then 0 else 1 : ZMod 2) =
      (if a=0 then 0 else 1) + (if b=0 then 0 else 1) + gbTracePair a b := by
  have h : ∀ a b : gbSym,
    (if a+b=0 then 0 else 1 : ZMod 2) =
      (if a=0 then 0 else 1) + (if b=0 then 0 else 1) + gbTracePair a b := by decide +kernel
  exact h a b

def gbParity {n : ℕ} (u : gbWord n) : ZMod 2 := gbWeight u

theorem gbParitySum {n : ℕ} (u : gbWord n) :
    gbParity u = ∑ i, (if u i=0 then 0 else 1 : ZMod 2) := by
  unfold gbParity gbWeight
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : u i=0 <;> simp [h]

theorem gbParityAdd {n : ℕ} (u v : gbWord n) :
    gbParity (u+v) = gbParity u + gbParity v + gbDot u v := by
  simp only [gbParitySum, gbDot, Pi.add_apply, gbParityField, Finset.sum_add_distrib]

theorem gbSignParity {n : ℕ} (u : gbWord n) :
    gbSign (gbParity u) = (-1 : ℚ)^gbWeight u := by
  unfold gbParity
  generalize gbWeight u = m
  induction m with
  | zero => simp [gbSign]
  | succ m ih =>
    rw [Nat.cast_succ, gbSignAdd, ih, pow_succ]
    rfl

noncomputable def gbShadow {n : ℕ} (C : gbWords n) : gbWords n := by
  classical
  exact Finset.univ.filter (fun w => ∀ v ∈ C, gbDot w v = gbParity v)

theorem gbMemShadow {n : ℕ} {C : gbWords n} {w : gbWord n} :
    w ∈ gbShadow C ↔ ∀ v ∈ C, gbDot w v = gbParity v := by
  classical
  simp [gbShadow]

theorem gbZMod2Eq {a b : ZMod 2} : a+b=0 ↔ a=b := by
  have h : ∀ a b : ZMod 2, a+b=0 ↔ a=b := by decide +kernel
  exact h a b

theorem gbShadowCharacter {n : ℕ} (C : gbWords n) (w : gbWord n)
    (hc : gbAdditive C) (ho : gbSelfOrthogonal C) :
    ∑ u ∈ C, gbSign (gbDot w u + gbParity u) =
      if w ∈ gbShadow C then (C.card : ℚ) else 0 := by
  classical
  by_cases h : w ∈ gbShadow C
  · rw [if_pos h]
    calc
      _ = ∑ _u ∈ C, (1:ℚ) := by
        apply Finset.sum_congr rfl
        intro u hu
        have hz := gbZMod2Eq.2 (gbMemShadow.mp h u hu)
        simp [gbSign,hz]
      _ = _ := by simp
  · rw [if_neg h, gbMemShadow] at *
    push_neg at h
    obtain ⟨u0,hu0,hs⟩ := h
    have hneg : gbSign (gbDot w u0 + gbParity u0) = -1 := if_neg
      (fun hz => hs (gbZMod2Eq.1 hz))
    have H : (∑ u ∈ C, gbSign (gbDot w (u+u0) + gbParity (u+u0))) =
        ∑ u ∈ C, gbSign (gbDot w u + gbParity u) := by
      refine Finset.sum_bij' (fun u _ => u+u0) (fun u _ => u+u0)
        (fun u hu => hc.2 u hu u0 hu0) (fun u hu => hc.2 u hu u0 hu0)
        (fun u _ => ?_) (fun u _ => ?_) (fun u _ => rfl)
      · rw [add_assoc, gbWordTwo, add_zero]
      · rw [add_assoc, gbWordTwo, add_zero]
    have Hd : ∀ u ∈ C, gbSign (gbDot w (u+u0) + gbParity (u+u0)) =
        gbSign (gbDot w u + gbParity u) * (-1) := by
      intro u hu
      rw [gbDotAddRight, gbParityAdd, gbMemDual.mp (ho hu) u0 hu0, add_zero]
      rw [show gbDot w u + gbDot w u0 + (gbParity u + gbParity u0) =
        (gbDot w u + gbParity u) + (gbDot w u0 + gbParity u0) by abel, gbSignAdd,hneg]
    rw [Finset.sum_congr rfl Hd, ←Finset.sum_mul] at H
    linear_combination (-1/2 : ℚ) * H

theorem gbShadowTransform {n : ℕ} (C : gbWords n) (hc : gbAdditive C)
    (ho : gbSelfOrthogonal C) (x y : ℚ) :
    (C.card : ℚ) * gbWeightEnumerator (gbShadow C) x y =
      gbWeightEnumerator C (x+3*y) (y-x) := by
  classical
  calc
    _ = ∑ w : gbWord n, (if w ∈ gbShadow C then (C.card : ℚ) else 0) *
        (x^(n-gbWeight w) * y^gbWeight w) := by
      simp [gbWeightEnumerator, gbShadow, Finset.sum_filter, ite_mul, Finset.mul_sum]
    _ = ∑ w : gbWord n, ∑ u ∈ C, gbSign (gbDot w u + gbParity u) *
        (x^(n-gbWeight w) * y^gbWeight w) := by
      apply Finset.sum_congr rfl
      intro w _
      rw [← gbShadowCharacter C w hc ho, Finset.sum_mul]
    _ = ∑ u ∈ C, ∑ w : gbWord n, gbSign (gbDot w u + gbParity u) *
        (x^(n-gbWeight w) * y^gbWeight w) := Finset.sum_comm
    _ = ∑ u ∈ C, gbSign (gbParity u) *
        (∑ w : gbWord n, gbSign (gbDot w u) * (x^(n-gbWeight w)*y^gbWeight w)) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w hw
      rw [gbSignAdd]
      ring
    _ = _ := by
      rw [gbWeightEnumerator]
      apply Finset.sum_congr rfl
      intro u hu
      rw [gbWordFourier, gbSignParity, show y-x= -1*(x-y) by ring, mul_pow]
      ring

def gbCountWeight {n : ℕ} (C : gbWords n) (j : ℕ) : ℕ :=
  (C.filter (fun w => gbWeight w = j)).card

theorem gbWeightAsCoefficients {n : ℕ} (C : gbWords n) (x y : ℚ) :
    gbCoefficients n (fun j => gbCountWeight C j.val) x y = gbWeightEnumerator C x y := by
  classical
  let f (w : gbWord n) : Fin (n+1) := ⟨gbWeight w, Nat.lt_succ_of_le (gbWeightBound w)⟩
  let term (j : Fin (n+1)) := x^(n-j.val) * y^j.val
  unfold gbCoefficients gbWeightEnumerator
  simp only [mul_assoc]
  change (∑ j : Fin (n+1), (gbCountWeight C j.val : ℚ) * term j) = ∑ w ∈ C, term (f w)
  rw [← Finset.sum_fiberwise_of_maps_to' (fun w hw => Finset.mem_univ (f w)) term]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.sum_const, nsmul_eq_mul]
  congr 2


theorem gbWeightZero {n : ℕ} (u : gbWord n) : gbWeight u = 0 ↔ u=0 := by
  constructor
  · intro h
    funext i
    have hf := Finset.card_eq_zero.mp h
    by_contra hz
    have hm : i ∈ Finset.univ.filter (fun j : Fin n => u j ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
    rw [hf] at hm
    exact Finset.notMem_empty _ hm
  · intro h
    simp [h,gbWeight]

theorem gbWeightUnit {n : ℕ} {C : gbWords n} (h : 0 ∈ C) :
    gbWeightEnumerator C 1 0 = 1 := by
  classical
  unfold gbWeightEnumerator
  rw [Finset.sum_eq_single 0]
  · simp [gbWeight]
  · intro u hu hne
    rw [zero_pow (fun hz => hne ((gbWeightZero u).1 hz)), mul_zero]
  · intro h'
    exact False.elim (h' h)

theorem gbScaleCard {n k : ℕ} (h : k ≤ n) {C D : gbWords n}
    (hcard : C.card = 2^(n-k)) (x y X Y : ℚ)
    (hT : (C.card : ℚ)*gbWeightEnumerator D x y = gbWeightEnumerator C X Y) :
    gbWeightEnumerator D x y = 2^k * gbWeightEnumerator C (X/2) (Y/2) := by
  have e := gbWeightScale C (2:ℚ) (X/2) (Y/2)
  rw [show (2:ℚ)*(X/2)=X by ring, show (2:ℚ)*(Y/2)=Y by ring] at e
  rw [e, hcard] at hT
  push_cast at hT
  apply mul_left_cancel₀ (a := (2:ℚ)^(n-k)) (pow_ne_zero _ (by norm_num))
  rw [hT, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h]

theorem gbProve22 : gbClaim22 := by
  classical
  intro n k d hC
  obtain ⟨C,hk,hd,hc,ho,hcard,hdual,hmin⟩ := hC
  let W (j : Fin (n+1)) : ℚ := gbCountWeight C j.val
  let Wp (j : Fin (n+1)) : ℚ := gbCountWeight (gbDual C) j.val
  let S (j : Fin (n+1)) : ℚ := gbCountWeight (gbShadow C) j.val
  refine ⟨W,Wp,S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (gbWeightAsCoefficients _ _ _).trans (gbWeightUnit hc.1)
  · exact (gbWeightAsCoefficients _ _ _).trans
      (gbWeightUnit (gbMemDual.mpr (fun v _ => gbDotZero v)))
  · intro x y
    simp only [W,Wp, gbWeightAsCoefficients]
    exact gbScaleCard hk hcard _ _ _ _ (gbMacWilliams C hc x y)
  · intro x y
    simp only [W,S, gbWeightAsCoefficients]
    exact gbScaleCard hk hcard _ _ _ _ (gbShadowTransform C hc ho x y)
  · intro j hj
    have eq : (gbDual C).filter (fun w => gbWeight w = j.val) =
        C.filter (fun w => gbWeight w = j.val) := by
      ext w
      simp only [Finset.mem_filter]
      refine ⟨?_,fun h=>⟨ho h.1, h.2⟩⟩
      intro hw
      refine ⟨?_,hw.2⟩
      by_cases H : k=0
      · rw [if_pos H] at hmin
        simpa [hmin.1] using hw.1
      · rw [if_neg H] at hmin
        by_contra hnot
        have H := hmin w hw.1 hnot
        rw [hw.2] at H
        omega
    simp [Wp,W,gbCountWeight,eq]
  · intro j
    have hsub : C.filter (fun w => gbWeight w = j.val) ⊆
        (gbDual C).filter (fun w => gbWeight w = j.val) := by
      intro w hw
      have h := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨ho h.1, h.2⟩
    refine ⟨by positivity, sub_nonneg.mpr ?_, by positivity⟩
    dsimp [W,Wp,gbCountWeight]
    exact_mod_cast Finset.card_le_card hsub



open Polynomial

noncomputable def gbKrawPoly (n r : ℕ) : ℚ[X] :=
  (1 + C 3 * X)^(n-r) * (1 + C (-1) * X)^r

theorem gbCoeffsOneAddLinear (b : ℚ) (r j : ℕ) :
    ((1 + C b * X)^r).coeff j = b^j * (r.choose j : ℚ) := by
  rw [add_comm, add_pow, finsetSum_coeff]
  simp only [one_pow, mul_one, mul_pow, ← C_eq_natCast, ← C_pow, coeff_mul_C, coeff_C_mul, coeff_X_pow, mul_ite, mul_zero]
  rw [Finset.sum_eq_single j]
  · simp only [if_true, eq_self]
  · intro k hk hne
    simp [hne, Ne.symm hne]
  · intro hJ
    rw [Nat.choose_eq_zero_of_lt (by simpa using hJ)]
    simp

theorem gbKrawPolyCoeff (n r j : ℕ) : (gbKrawPoly n r).coeff j = gbKrawtchouk j r n := by
  rw [gbKrawPoly, mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, gbKrawtchouk]
  apply Finset.sum_congr rfl
  intro s _
  simp only [gbCoeffsOneAddLinear]
  ring

noncomputable def gbWeightAsPoly {n : ℕ} (code : gbWords n) : ℚ[X] :=
  ∑ u ∈ code, X^(gbWeight u)

theorem gbWeightAsPolyCoeff {n : ℕ} (code : gbWords n) (j : ℕ) :
    (gbWeightAsPoly code).coeff j = gbCountWeight code j := by
  classical
  rw [gbWeightAsPoly, finsetSum_coeff, gbCountWeight, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [coeff_X_pow]
  by_cases h : j=gbWeight u
  · simp [h]
  · simp [h, Ne.symm h]

theorem gbMacWilliamsKraw {n : ℕ} (code : gbWords n) (hc : gbAdditive code) (j : ℕ) :
    (code.card : ℚ) * (gbCountWeight (gbDual code) j : ℚ) =
      ∑ u ∈ code, gbKrawtchouk j (gbWeight u) n := by
  have H : Polynomial.C (code.card : ℚ) * gbWeightAsPoly (gbDual code) =
      ∑ u ∈ code, gbKrawPoly n (gbWeight u) := by
    apply Polynomial.funext
    intro y
    simp only [Polynomial.eval_mul, eval_C, gbWeightAsPoly, gbKrawPoly, eval_finsetSum,
      eval_pow, eval_X, eval_add, eval_one]
    simpa [gbWeightEnumerator, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      (gbMacWilliams code hc 1 y)
  have H' := congrArg (fun W : ℚ[X] => W.coeff j) H
  simpa only [Polynomial.coeff_C_mul, finsetSum_coeff, gbWeightAsPolyCoeff, gbKrawPolyCoeff] using H'

theorem gbShadowKraw {n : ℕ} (code : gbWords n) (hc : gbAdditive code) (ho : gbSelfOrthogonal code)
    (j : ℕ) :
    (code.card : ℚ) * (gbCountWeight (gbShadow code) j : ℚ) =
      ∑ u ∈ code, gbSign (gbParity u)*gbKrawtchouk j (gbWeight u) n := by
  have H : Polynomial.C (code.card : ℚ) * gbWeightAsPoly (gbShadow code) =
      ∑ u ∈ code, Polynomial.C (gbSign (gbParity u)) * gbKrawPoly n (gbWeight u) := by
    apply Polynomial.funext
    intro y
    simp only [Polynomial.eval_mul, eval_C, gbWeightAsPoly, gbKrawPoly, eval_finsetSum,
      eval_pow, eval_X, eval_add, eval_one]
    have E := gbShadowTransform code hc ho 1 y
    unfold gbWeightEnumerator at E
    simp only [one_pow, one_mul] at E
    rw [E]
    apply Finset.sum_congr rfl
    intro u hu
    have eq : y - 1 = (-1 : ℚ)*(1 + (-1)*y) := by ring
    rw [eq, mul_pow, gbSignParity]
    ring
  have H' := congrArg (fun W : ℚ[X] => W.coeff j) H
  simpa only [Polynomial.coeff_C_mul, finsetSum_coeff, gbWeightAsPolyCoeff, gbKrawPolyCoeff] using H'



theorem gbSumCount {n : ℕ} (D : gbWords n) (a : ℕ → ℚ) :
    ∑ j ∈ Finset.range (n+1), (gbCountWeight D j : ℚ) * a j =
      ∑ w ∈ D, a (gbWeight w) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to'
    (g:=gbWeight) (t:=Finset.range (n+1))
    (fun w hw => Finset.mem_range.mpr (Nat.lt_succ_of_le (gbWeightBound w))) a]
  simp only [Finset.sum_const, nsmul_eq_mul, gbCountWeight]

def gbEvenPart {n : ℕ} (D : gbWords n) : gbWords n :=
  D.filter (fun w => gbParity w = 0)

theorem gbParityEven {n : ℕ} (w : gbWord n) : gbParity w = 0 ↔ Even (gbWeight w) :=
  ZMod.natCast_eq_zero_iff_even

theorem gbSumEvenCount {n : ℕ} (D : gbWords n) (a : ℕ → ℚ) :
    ∑ r ∈ Finset.range (n+1), (gbCountWeight D (2*r) : ℚ) * a (2*r) =
      ∑ w ∈ gbEvenPart D, a (gbWeight w) := by
  classical
  let f (w : gbWord n) : ℕ := gbWeight w / 2
  have hf (w : gbWord n) (h : w ∈ gbEvenPart D) : f w ∈ Finset.range (n+1) := by
    apply Finset.mem_range.mpr
    have hwt := gbWeightBound w
    unfold f
    omega
  have eqw (w : gbWord n) (h : w ∈ gbEvenPart D) : 2*f w=gbWeight w := by
    have he := (gbParityEven w).1 ((Finset.mem_filter.1 h).2)
    obtain ⟨m,hm⟩ := he
    unfold f
    omega
  rw [show (∑ w ∈ gbEvenPart D, a (gbWeight w)) =
      ∑ w ∈ gbEvenPart D, a (2*f w) by
    apply Finset.sum_congr rfl
    intro w hw
    rw [eqw w hw]]
  rw [← Finset.sum_fiberwise_of_maps_to' (g:=f) hf (fun r => a (2*r))]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.sum_const, nsmul_eq_mul]
  have hset : (gbEvenPart D).filter (fun w => f w = r) =
      D.filter (fun w => gbWeight w = 2*r) := by
    ext w
    simp only [Finset.mem_filter, gbEvenPart, and_assoc]
    constructor
    · rintro ⟨hw,he,hr⟩
      have hE := eqw w (Finset.mem_filter.mpr ⟨hw,he⟩)
      exact ⟨hw, by rw [← hE, hr]⟩
    · rintro ⟨hw,hr⟩
      refine ⟨hw,(gbParityEven w).2 ⟨r,by omega⟩, ?_⟩
      unfold f
      omega
  rw [hset, gbCountWeight]

theorem gbTwiceEven {n : ℕ} (D : gbWords n) (G : gbWord n → ℚ) :
    2*(∑ w ∈ gbEvenPart D, G w) =
      (∑ w ∈ D, G w) + ∑ w ∈ D, gbSign (gbParity w) * G w := by
  classical
  unfold gbEvenPart
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : gbParity w = 0 <;> simp [h,gbSign] <;> ring

theorem gbProve21 : gbClaim21 := by
  classical
  intro n k d C hQ hno
  obtain ⟨hk,hd,hc,ho,hcard,hdual,hmin⟩ := hQ
  let A (j : ℕ) : ℚ := gbCountWeight C j
  let Ap (j : ℕ) : ℚ := gbCountWeight (gbDual C) j
  let m : ℚ := 2^(n-k)
  have hM : (C.card : ℚ) = m := by simp [hcard,m]
  have m0 : m ≠ 0 := pow_ne_zero _ (by norm_num)
  have mass : (∑ j ∈ Finset.range (n+1), A j) = m := by
    simpa [A,hM] using gbSumCount C (fun _ => (1:ℚ))
  have Km (j : ℕ) : m * Ap j =
      ∑ u ∈ C, gbKrawtchouk j (gbWeight u) n := by
    simpa [Ap,hM] using gbMacWilliamsKraw C hc j
  have Ks (j : ℕ) : m * (gbCountWeight (gbShadow C) j : ℚ) =
      ∑ u ∈ C, gbSign (gbParity u)*gbKrawtchouk j (gbWeight u) n := by
    simpa [hM] using gbShadowKraw C hc ho j
  have ha0 : A 0 = 1 := by
    have hset : C.filter (fun w => gbWeight w = 0) = {0} := by
      ext w
      simp [gbWeightZero, and_iff_right_iff_imp]
      rintro rfl
      exact hc.1
    simp [A, gbCountWeight,hset]
  have ha1 : A 1 = 0 := by
    have he : C.filter (fun w => gbWeight w = 1) = ∅ := by
      ext w
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      exact fun hw => hno w hw.1 hw.2
    simp [A,gbCountWeight,he]
  refine ⟨A,Ap, ?_, ha0,ha1,fun j _ _ => by positivity,mass, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have empty (D : gbWords n) : D.filter (fun w => gbWeight w = j) = ∅ := by
      ext w
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      intro h
      have := gbWeightBound w
      omega
    simp [A,Ap,gbCountWeight,empty]
  · intro j hj
    change Ap j = 1 / m * ∑ r ∈ Finset.range (n+1), (gbKrawtchouk j r n * A r)
    simp_rw [mul_comm (gbKrawtchouk j _ n)]
    have H := gbSumCount C (fun r => gbKrawtchouk j r n)
    change (∑ r ∈ Finset.range (n+1), A r * gbKrawtchouk j r n) = _ at H
    rw [H, ←Km]
    field_simp
  · intro j hj
    have eq : (gbDual C).filter (fun w => gbWeight w = j) =
        C.filter (fun w => gbWeight w = j) := by
      ext w
      simp only [Finset.mem_filter]
      refine ⟨?_,fun h=>⟨ho h.1, h.2⟩⟩
      intro hw
      refine ⟨?_,hw.2⟩
      by_cases H : k=0
      · rw [if_pos H] at hmin
        simpa [hmin.1] using hw.1
      · rw [if_neg H] at hmin
        by_contra hnot
        have G := hmin w hw.1 hnot
        rw [hw.2] at G
        omega
    simp [A,Ap,gbCountWeight,eq]
  · intro j hj hj'
    have hsub : C.filter (fun w => gbWeight w = j) ⊆
        (gbDual C).filter (fun w => gbWeight w = j) := by
      intro w hw
      have h := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨ho h.1, h.2⟩
    dsimp [A,Ap,gbCountWeight]
    exact_mod_cast Finset.card_le_card hsub
  · have H := gbShadowCharacter C 0 hc ho
    simp only [gbDotZero,zero_add] at H
    have E := gbTwiceEven C (fun _ => (1:ℚ))
    rw [show (∑ r ∈ Finset.range (n+1), A (2*r)) =
       ∑ w ∈ gbEvenPart C, (1:ℚ) by
      simpa [A] using gbSumEvenCount C (fun _ => (1:ℚ))]
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at E
    simp only [hM, mul_one] at H E
    by_cases hm : (0 : gbWord n) ∈ gbShadow C
    · right
      rw [if_pos hm] at H
      simp
      linarith
    · left
      rw [if_neg hm] at H
      simp
      linarith
  · intro j hj
    change 2 / m * (∑ r ∈ Finset.range (n+1), gbKrawtchouk j (2*r) n * A (2*r)) ≥ Ap j
    have H := gbSumEvenCount C (fun r => gbKrawtchouk j r n)
    change (∑ r ∈ Finset.range (n+1), A (2*r) * gbKrawtchouk j (2*r) n) = _ at H
    simp_rw [mul_comm (gbKrawtchouk j _ n)]
    rw [H]
    have eq : 2 * (∑ w ∈ gbEvenPart C, gbKrawtchouk j (gbWeight w) n) =
        m*(Ap j + gbCountWeight (gbShadow C) j) := by
      rw [gbTwiceEven, ←Km, ←Ks, mul_add]
    have eq' : 2/m * (∑ w ∈ gbEvenPart C, gbKrawtchouk j (gbWeight w) n) =
        Ap j + gbCountWeight (gbShadow C) j := by
      field_simp
      rw [eq]
    rw [eq']
    exact le_add_of_nonneg_right (by positivity)



def gbNoSelfDual13 : Prop := ¬ ∃ C : gbWords 13, gbQCode 13 0 6 C

def gbMW13Coeff (j r : ℕ) : ℚ :=
  gbKrawtchouk j r 13 - (if r = j then 8192 else 0)

def gbSH13Coeff (j r : ℕ) : ℚ := (-1)^r * gbKrawtchouk j r 13

def gbCong13Coeff (r : ℕ) : ℚ :=
  39*gbMW13Coeff 0 r + 9*gbMW13Coeff 1 r + 9*gbMW13Coeff 2 r -
  gbMW13Coeff 3 r + gbMW13Coeff 4 r - gbMW13Coeff 5 r -
  48*gbSH13Coeff 1 r - 8*gbSH13Coeff 3 r

theorem gbVerifiedCong13Coeff : ∀ r : Fin 14, r.val < 5 ∧ 0 < r.val ∨
    gbCong13Coeff r = 16384 * ((if r.val = 5 then 1 else 0) - (if r.val = 0 then 39 else 0)) := by
  decide +kernel

theorem gbLength13Congruence (C : gbWords 13) (hC : gbSelfDual C)
    (hD : gbDistanceAtLeast C 5) :
    gbCountWeight C 5 + 24 * gbCountWeight (gbShadow C) 1 +
      4 * gbCountWeight (gbShadow C) 3 = 39 := by
  classical
  let A (j : ℕ) : ℚ := gbCountWeight C j
  let B (j : ℕ) : ℚ := gbCountWeight (gbShadow C) j
  have hCard : (C.card : ℚ) = 8192 := by
    rw [gbSelfDualCard hC]
    norm_num
  have ho : gbSelfOrthogonal C := by
    rw [gbSelfOrthogonal,hC.2]
  have hM (j : ℕ) : 8192 * A j =
      ∑ r ∈ Finset.range 14, A r * gbKrawtchouk j r 13 := by
    calc
      _ = ∑ u ∈ C, gbKrawtchouk j (gbWeight u) 13 := by
        simpa only [hCard,hC.2,A] using gbMacWilliamsKraw C hC.1 j
      _ = _ := (gbSumCount C (fun r => gbKrawtchouk j r 13)).symm
  have hS (j : ℕ) : 8192 * B j =
      ∑ r ∈ Finset.range 14, A r * ((-1 : ℚ)^r * gbKrawtchouk j r 13) := by
    calc
      _ = ∑ u ∈ C, (-1 : ℚ)^gbWeight u * gbKrawtchouk j (gbWeight u) 13 := by
        simpa only [hCard,B,gbSignParity] using gbShadowKraw C hC.1 ho j
      _ = _ := (gbSumCount C (fun r => (-1)^r * gbKrawtchouk j r 13)).symm
  have hA0 : A 0 = 1 := by
    have hSet : C.filter (fun w => gbWeight w = 0) = {0} := by
      ext w
      simp [gbWeightZero, and_iff_right_iff_imp]
      rintro rfl
      exact hC.1.1
    simp [A,gbCountWeight,hSet]
  have hZ (j : ℕ) (h1 : 0 < j) (h5 : j < 5) : A j = 0 := by
    have hSet : C.filter (fun w => gbWeight w = j) = ∅ := by
      ext w
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hw,he⟩
      have hn : w ≠ 0 := by
        intro hz
        have h := (gbWeightZero w).mpr hz
        omega
      have h := hD w hw hn
      omega
    simp [A,gbCountWeight,hSet]
  have MW (j : ℕ) (hj : j < 14) :
      (∑ r ∈ Finset.range 14, A r * gbMW13Coeff j r) = 0 := by
    have he (r : ℕ) : A r * (if r=j then (8192:ℚ) else 0) =
        if r=j then A j*8192 else 0 := by
      by_cases h : r=j <;> simp_all
    simp only [gbMW13Coeff, mul_sub, Finset.sum_sub_distrib, he, Finset.sum_ite_eq',
      Finset.mem_range.mpr hj, if_true]
    rw [← hM j]
    ring
  have left :
      (∑ r ∈ Finset.range 14, A r * gbCong13Coeff r) = -48*(8192*B 1) - 8*(8192*B 3) := by
    simp only [gbCong13Coeff, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp_rw [← mul_assoc, show ∀ a b c : ℚ, a*b*c = b*(a*c) by intros; ring, ← Finset.mul_sum]
    rw [MW 0 (by decide),MW 1 (by decide),MW 2 (by decide),MW 3 (by decide),
      MW 4 (by decide),MW 5 (by decide)]
    simp only [zero_mul, mul_zero, zero_add, sub_zero]
    unfold gbSH13Coeff
    rw [←hS 1, ←hS 3]
    ring
  have right :
      (∑ r ∈ Finset.range 14, A r * gbCong13Coeff r) = 16384*(A 5 - 39) := by
    have hR (r : ℕ) (hr : r ∈ Finset.range 14) : A r * gbCong13Coeff r =
        16384 * ((if r = 5 then A 5 else 0) - (if r = 0 then 39 else 0)) := by
      rcases gbVerifiedCong13Coeff ⟨r,Finset.mem_range.mp hr⟩ with hn|hv
      · change r < 5 ∧ 0 < r at hn
        rw [hZ r hn.2 hn.1]
        have h5 : r ≠ 5 := by omega
        have h0 : r ≠ 0 := by omega
        simp [h5,h0]
      · rw [hv]
        by_cases h5 : r=5
        · simp [h5,mul_comm]
        · by_cases h0 : r=0
          · simp [h0,hA0]
          · simp [h0,h5]
    rw [Finset.sum_congr rfl hR, ←Finset.mul_sum, Finset.sum_sub_distrib]
    simp
  have hQ : A 5 + 24 * B 1 + 4 * B 3 = 39 := by
    linear_combination (1/16384 : ℚ) * (right.symm.trans left)
  dsimp [A,B] at hQ
  exact_mod_cast hQ

theorem gbProveNoSelfDual13 : gbNoSelfDual13 := by
  rintro ⟨C,hQ⟩
  obtain ⟨_,_,ha,_,_,_,hmin⟩ := hQ
  have ⟨he,hmin⟩ : gbDual C = C ∧ gbMinWeight C 6 := by simpa using hmin
  have hd : gbDistanceAtLeast C 5 := fun w hw hn => (by decide : 5 ≤ 6).trans (hmin.1 w hw hn)
  have h := gbLength13Congruence C ⟨ha,he⟩ hd
  have h0 : gbCountWeight C 5 = 0 := by
    have hSet : C.filter (fun w => gbWeight w = 5) = ∅ := by
      ext w
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hw,heq⟩
      have hn : w ≠ 0 := by
        intro hz
        have hh := (gbWeightZero w).mpr hz
        omega
      have hh := hmin.1 w hw hn
      omega
    simp [gbCountWeight,hSet]
  omega



def gbMW18Coeff (j r : ℕ) : ℚ :=
  gbKrawtchouk j r 18 - (if r = j then 64 else 0)

def gbSH18Coeff (r : ℕ) : ℚ := (-1)^r * gbKrawtchouk 1 r 18

def gbCert18Coeff (r : ℕ) : ℚ :=
  21*gbMW18Coeff 0 r + gbMW18Coeff 1 r + gbMW18Coeff 2 r - 2*gbSH18Coeff r

def gbDist18Weights : Finset ℕ := {0,12,13,14,15}

theorem gbVerifiedCert18 : ∀ r : Fin 19, 0 ≤ gbCert18Coeff r ∧
    (r.val ∈ gbDist18Weights ↔ gbCert18Coeff r = 0) := by
  decide +kernel

def gbDist18Even (j : ℕ) : ℕ :=
  if j=0 then 1 else if j=12 then 9 else if j=14 then 54 else 0

def gbDist18Odd (j : ℕ) : ℕ :=
  if j=0 then 1 else if j=12 then 1 else if j=13 then 24 else if j=14 then 30 else
  if j=15 then 8 else 0

def gbDistribution18 : Prop := ∀ C : gbWords 18, gbQCode 18 12 3 C →
  (∀ j, gbCountWeight C j = gbDist18Even j) ∨ (∀ j, gbCountWeight C j = gbDist18Odd j)

theorem gbProveDistribution18 : gbDistribution18 := by
  classical
  intro C hC
  obtain ⟨_,_,ha,ho,hCard,_,hMin⟩ := hC
  have hDist : ∀ w ∈ gbDual C, w ∉ C → 3 ≤ gbWeight w := by
    simpa using hMin
  let A (j : ℕ) : ℚ := gbCountWeight C j
  have hNonneg (j : ℕ) : 0 ≤ A j := by unfold A; positivity
  have hC64 : (C.card : ℚ) = 64 := by rw [hCard]; norm_num
  have ha0 : A 0 = 1 := by
    have hSet : C.filter (fun w => gbWeight w = 0) = {0} := by
      ext w
      simp [gbWeightZero, and_iff_right_iff_imp]
      rintro rfl
      exact ha.1
    simp [A,gbCountWeight,hSet]
  have hM (j : ℕ) (hj : j < 3) : 64 * A j = ∑ r ∈ Finset.range 19, A r * gbKrawtchouk j r 18 := by
    have hEq : gbCountWeight (gbDual C) j = gbCountWeight C j := by
      unfold gbCountWeight
      congr 1
      ext w
      simp only [Finset.mem_filter]
      refine ⟨?_,fun h=>⟨ho h.1,h.2⟩⟩
      intro h
      exact ⟨by by_contra hn; have := hDist w h.1 hn; omega,h.2⟩
    calc
      _ = ∑ u ∈ C, gbKrawtchouk j (gbWeight u) 18 := by
        simpa only [A,hC64,hEq] using gbMacWilliamsKraw C ha j
      _ = _ := (gbSumCount C (fun r => gbKrawtchouk j r 18)).symm
  have hSH : 64*(gbCountWeight (gbShadow C) 1 : ℚ) =
      ∑ r ∈ Finset.range 19, A r * gbSH18Coeff r := by
    calc
      _ = ∑ u ∈ C, gbSH18Coeff (gbWeight u) := by
        simpa only [gbSH18Coeff,hC64,gbSignParity] using gbShadowKraw C ha ho 1
      _ = _ := (gbSumCount C gbSH18Coeff).symm
  have MW (j : ℕ) (hj : j < 3) : (∑ r ∈ Finset.range 19, A r * gbMW18Coeff j r) = 0 := by
    have he (r : ℕ) : A r * (if r=j then (64:ℚ) else 0) = if r=j then A j*64 else 0 := by
      by_cases h : r=j <;> simp_all
    simp only [gbMW18Coeff, mul_sub, Finset.sum_sub_distrib, he, Finset.sum_ite_eq',
      Finset.mem_range.mpr (by omega : j < 19), if_true]
    rw [← hM j hj]
    ring
  have hCertSum : (∑ r ∈ Finset.range 19, A r * gbCert18Coeff r) =
      -2*(64*(gbCountWeight (gbShadow C) 1 : ℚ)) := by
    simp only [gbCert18Coeff,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    simp_rw [← mul_assoc, show ∀ a b c : ℚ, a*b*c = b*(a*c) by intros; ring, ← Finset.mul_sum]
    rw [MW 0 (by decide), MW 1 (by decide), MW 2 (by decide), ←hSH]
    ring
  have hSupp (r : ℕ) (hr : r ∉ gbDist18Weights) : A r = 0 := by
    by_cases h19 : r<19
    · have hpos : 0 < gbCert18Coeff r := by
        obtain ⟨hle,he⟩ := gbVerifiedCert18 ⟨r,h19⟩
        exact lt_of_le_of_ne hle fun h => hr (he.mpr h.symm)
      have hle : A r * gbCert18Coeff r ≤ ∑ i ∈ Finset.range 19, A i * gbCert18Coeff i := by
        exact Finset.single_le_sum (fun i hi => mul_nonneg (hNonneg i)
          (gbVerifiedCert18 ⟨i,Finset.mem_range.mp hi⟩).1) (Finset.mem_range.mpr h19)
      rw [hCertSum] at hle
      have hN : 0 ≤ A r := hNonneg r
      have hN' : 0 ≤ (gbCountWeight (gbShadow C) 1 : ℚ) := by positivity
      by_contra hne
      have hp := mul_pos (lt_of_le_of_ne hN (Ne.symm hne)) hpos
      linarith
    · have hSet : C.filter (fun w => gbWeight w = r) = ∅ := by
        ext w
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨_,h⟩
        have := gbWeightBound w
        omega
      simp [A,gbCountWeight,hSet]
  have hReduce (f : ℕ → ℚ) :
      (∑ r ∈ Finset.range 19, A r * f r) = ∑ r ∈ gbDist18Weights, A r * f r := by
    symm
    apply Finset.sum_subset
    · decide +kernel
    · intro r hr hn
      simp [hSupp r hn]
  have hSig (s : ℕ) (hn : s<19) (hj : s ∈ gbDist18Weights) :
      A s = (gbCountWeight C s : ℚ) := rfl
  have hMass := gbSumCount C (fun _ => (1:ℚ))
  change (∑ r ∈ Finset.range 19, A r * 1) = _ at hMass
  rw [hReduce] at hMass
  have h1 := hM 1 (by decide)
  have h2 := hM 2 (by decide)
  rw [hReduce, hSupp 1 (by decide)] at h1
  rw [hReduce, hSupp 2 (by decide)] at h2
  have hEM : A 0 + A 12 + A 14 = (gbEvenPart C).card := by
    have E := gbSumEvenCount C (fun _ => (1:ℚ))
    change (∑ r ∈ Finset.range 19, A (2*r) * 1) = _ at E
    have R : (∑ r ∈ Finset.range 19, A (2*r) * 1) = ∑ r ∈ ({0,6,7} : Finset ℕ), A (2*r)*1 := by
      symm
      apply Finset.sum_subset
      · decide +kernel
      · intro r hr hn
        simp [hSupp (2*r) (by simp [gbDist18Weights] at hn ⊢; omega)]
    rw [R] at E
    norm_num [Finset.sum_insert, Finset.sum_singleton] at E
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, add_assoc] using E
  have hEven : A 0 + A 12 + A 14 = 32 ∨ A 0 + A 12 + A 14 = 64 := by
    rw [hEM]
    have H := gbShadowCharacter C 0 ha ho
    simp only [gbDotZero,zero_add,hC64,mul_one] at H
    have E := gbTwiceEven C (fun _ => (1:ℚ))
    simp only [mul_one,Finset.sum_const,nsmul_eq_mul,hC64] at E
    by_cases h : (0 : gbWord 18) ∈ gbShadow C
    · right
      rw [if_pos h] at H
      linarith
    · left
      rw [if_neg h] at H
      linarith
  have hk11 : gbKrawtchouk 1 0 18 = 54 ∧ gbKrawtchouk 1 12 18 = 6 ∧
    gbKrawtchouk 1 13 18 = 2 ∧ gbKrawtchouk 1 14 18 = -2 ∧ gbKrawtchouk 1 15 18 = -6 := by decide +kernel
  have hk22 : gbKrawtchouk 2 0 18 = 1377 ∧ gbKrawtchouk 2 12 18 = -15 ∧
    gbKrawtchouk 2 13 18 = -27 ∧ gbKrawtchouk 2 14 18 = -23 ∧ gbKrawtchouk 2 15 18 = -3 := by decide +kernel
  obtain ⟨k10,k112,k113,k114,k115⟩ := hk11
  obtain ⟨k20,k212,k213,k214,k215⟩ := hk22
  norm_num [gbDist18Weights,Finset.sum_insert,Finset.sum_singleton,ha0,
    hC64,k10,k112,k113,k114,k115,k20,k212,k213,k214,k215] at hMass h1 h2
  simp only [ha0] at hEven
  rcases hEven with hOdd|hEven
  · right
    have h12 : A 12 = 1 := by linarith
    have h13 : A 13 = 24 := by linarith
    have h14 : A 14 = 30 := by linarith
    have h15 : A 15 = 8 := by linarith
    dsimp [A] at ha0 h12 h13 h14 h15
    intro j
    by_cases hJ : j ∈ gbDist18Weights
    · simp only [gbDist18Weights, Finset.mem_insert, Finset.mem_singleton] at hJ
      rcases hJ with (rfl|rfl|rfl|rfl|rfl) <;> norm_num [gbDist18Odd] <;>
        first | exact_mod_cast ha0 | exact_mod_cast h12 | exact_mod_cast h13 |
          exact_mod_cast h14 | exact_mod_cast h15
    · have hz := hSupp j hJ
      have hT : gbDist18Odd j = 0 := by
        simp only [gbDist18Weights, Finset.mem_insert, Finset.mem_singleton, not_or] at hJ
        simp [gbDist18Odd,hJ.1,hJ.2.1,hJ.2.2.1,hJ.2.2.2.1,hJ.2.2.2.2]
      rw [hT]
      dsimp [A] at hz
      exact_mod_cast hz
  · left
    have h13 : A 13 = 0 := by linarith [hNonneg 13,hNonneg 15]
    have h15 : A 15 = 0 := by linarith
    have h12 : A 12 = 9 := by linarith
    have h14 : A 14 = 54 := by linarith
    dsimp [A] at ha0 h12 h13 h14 h15
    intro j
    by_cases hJ : j ∈ gbDist18Weights
    · simp only [gbDist18Weights, Finset.mem_insert, Finset.mem_singleton] at hJ
      rcases hJ with (rfl|rfl|rfl|rfl|rfl) <;> norm_num [gbDist18Even] <;>
        first | exact_mod_cast ha0 | exact_mod_cast h12 | exact_mod_cast h13 |
          exact_mod_cast h14 | exact_mod_cast h15
    · have hz := hSupp j hJ
      have hT : gbDist18Even j = 0 := by
        simp only [gbDist18Weights, Finset.mem_insert, Finset.mem_singleton, not_or] at hJ
        simp [gbDist18Even,hJ.1,hJ.2.1,hJ.2.2.2.1]
      rw [hT]
      dsimp [A] at hz
      exact_mod_cast hz



def gb186Site {n : ℕ} (i : Fin n) (a : gbSym) : gbWord n :=
  fun j => if j=i then a else 0

theorem gb186SiteDot {n : ℕ} (i : Fin n) (a : gbSym) (w : gbWord n) :
    gbDot (gb186Site i a) w = gbTracePair a (w i) := by
  unfold gbDot
  simp only [gb186Site]
  have eq (j : Fin n) : gbTracePair (if j=i then a else 0) (w j) =
      if j=i then gbTracePair a (w i) else 0 := by
    by_cases h : j=i <;> simp [h,gbTracePair]
  simp [eq]

theorem gb186LocalTrace (a b : gbSym) :
    (a ≠ 0 → ((if b=0 then (1:ℚ) else 0)-(if b=a then 1 else 0))^2 =
      (1+gbSign (gbTracePair a b))/2) ∧
    ∑ z ∈ (Finset.univ.filter (fun z : gbSym => gbTracePair z a = 1)), gbSign (gbTracePair z b) =
      2 * (if a=0 then 0 else ((if b=0 then (1:ℚ) else 0)-(if b=a then 1 else 0))) := by
  decide +revert +kernel

def gb186Loc (a b : gbSym) : ℚ :=
  if a=0 then 0 else ((if b=0 then 1 else 0) - (if b=a then 1 else 0))

theorem gb186TraceNeutral {n : ℕ} {C : gbWords n} (hC : gbAdditive C)
    (hd : gbDistanceAtLeast (gbDual C) 3) (i j : Fin n) (a b : gbSym)
    (hi : a ≠ 0) (hj : i ≠ j) :
    ∑ w ∈ C, gbSign (gbTracePair a (w i)) * gbSign (gbTracePair b (w j)) = 0 := by
  classical
  let s := gb186Site i a + gb186Site j b
  have hs : s ≠ 0 := by
    intro h
    have he := congrFun h i
    simp [s,gb186Site,hj] at he
    exact hi he
  have hwt : gbWeight s < 3 := by
    have hsub : Finset.univ.filter (fun i => s i ≠ 0) ⊆ ({i,j} : Finset (Fin n)) := by
      intro k hk
      by_contra h
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
      have hz : s k=0 := by simp [s,gb186Site,h.1,h.2]
      exact (Finset.mem_filter.mp hk).2 hz
    have hle := Finset.card_le_card hsub
    simpa [gbWeight,hj] using (lt_of_le_of_lt hle (by simp [hj] : ({i,j} : Finset (Fin n)).card < 3))
  have hn : s ∉ gbDual C := by
    intro h
    have := hd s h hs
    omega
  have H := gbCharacterDual C s hC
  rw [if_neg hn] at H
  unfold s at H
  rw [show (∑ w ∈ C, gbSign (gbDot (gb186Site i a + gb186Site j b) w)) =
      ∑ w ∈ C, gbSign (gbTracePair a (w i)) * gbSign (gbTracePair b (w j)) by
    apply Finset.sum_congr rfl
    intro w _
    rw [gbDotSymmetric _ w,gbDotAddRight,gbSignAdd,gbDotSymmetric w (gb186Site i a),
      gbDotSymmetric w (gb186Site j b),gb186SiteDot,gb186SiteDot]] at H
  exact H

theorem gb186TraceOne {n : ℕ} {C : gbWords n} (hC : gbAdditive C)
    (hd : gbDistanceAtLeast (gbDual C) 3) (i : Fin n) (a : gbSym) (ha : a ≠ 0) :
    ∑ w ∈ C, gbSign (gbTracePair a (w i)) = 0 := by
  classical
  let s := gb186Site i a
  have hs : s ≠ 0 := by
    intro h
    have he := congrFun h i
    exact ha (by simpa [s,gb186Site] using he)
  have hwt : gbWeight s < 3 := by
    have hsub : Finset.univ.filter (fun i => s i ≠ 0) ⊆ ({i} : Finset (Fin n)) := by
      intro k hk
      by_contra h
      simp only [Finset.mem_singleton] at h
      exact (Finset.mem_filter.mp hk).2 (by simp [s,gb186Site,h])
    have hle := Finset.card_le_card hsub
    simpa [gbWeight] using (lt_of_le_of_lt hle (by simp : ({i} : Finset (Fin n)).card < 3))
  have hn : s ∉ gbDual C := by
    intro h
    have := hd s h hs
    omega
  simpa only [s,gb186SiteDot,if_neg hn] using gbCharacterDual C s hC

theorem gb186Cross {n : ℕ} {C : gbWords n} (hC : gbAdditive C)
    (hd : gbDistanceAtLeast (gbDual C) 3) (u : gbWord n) (i j : Fin n) (hj : i ≠ j) :
    ∑ w ∈ C, gb186Loc (u i) (w i) * gb186Loc (u j) (w j) = 0 := by
  classical
  let U (i : Fin n) : Finset gbSym := Finset.univ.filter (fun z => gbTracePair z (u i) = 1)
  have hLoc (i : Fin n) (w : gbWord n) :
      2 * gb186Loc (u i) (w i) = ∑ z ∈ U i, gbSign (gbTracePair z (w i)) :=
    (gb186LocalTrace (u i) (w i)).2.symm
  have H : (∑ w ∈ C, (2*gb186Loc (u i) (w i))*(2*gb186Loc (u j) (w j))) = 0 := by
    simp_rw [hLoc,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a ha
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro b hb
    have hz : a ≠ 0 := by
      intro h
      have h1 := (Finset.mem_filter.mp ha).2
      simp [h,gbTracePair] at h1
    exact gb186TraceNeutral hC hd i j a b hz hj
  have hmul (w : gbWord n) :
      (2*gb186Loc (u i) (w i))*(2*gb186Loc (u j) (w j)) =
        4 * (gb186Loc (u i) (w i)*gb186Loc (u j) (w j)) := by ring
  simp_rw [hmul, ← Finset.mul_sum] at H
  linarith

theorem gb186Square {n : ℕ} {C : gbWords n} (hC : gbAdditive C)
    (hd : gbDistanceAtLeast (gbDual C) 3) (u : gbWord n) (i : Fin n) :
    ∑ w ∈ C, gb186Loc (u i) (w i)^2 = if u i=0 then 0 else (C.card : ℚ)/2 := by
  classical
  by_cases hi : u i=0
  · simp [gb186Loc,hi]
  rw [if_neg hi]
  have hSq (w : gbWord n) : gb186Loc (u i) (w i)^2 =
      (1+gbSign (gbTracePair (u i) (w i)))/2 := by
    simpa only [gb186Loc,if_neg hi] using (gb186LocalTrace (u i) (w i)).1 hi
  simp_rw [hSq]
  simp_rw [div_eq_mul_inv, ←Finset.sum_mul]
  rw [Finset.sum_add_distrib, gb186TraceOne hC hd i (u i) hi]
  simp

theorem gb186WeightDiff {n : ℕ} (u w : gbWord n) :
    ∑ i : Fin n, gb186Loc (u i) (w i) = (gbWeight (w+u) : ℚ) - gbWeight w := by
  classical
  have hw (v : gbWord n) : (gbWeight v : ℚ) = ∑ i, if v i=0 then 0 else 1 := by
    unfold gbWeight
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : v i=0 <;> simp [h]
  rw [hw,hw,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact (by decide +kernel : ∀ a b : gbSym, gb186Loc a b =
    ((if b+a=0 then (0:ℚ) else 1)-(if b=0 then 0 else 1))) (u i) (w i)

theorem gb186SecondMoment {n : ℕ} {C : gbWords n} (hC : gbAdditive C)
    (hd : gbDistanceAtLeast (gbDual C) 3) (u : gbWord n) :
    ∑ w ∈ C, ((gbWeight (w+u) : ℚ)-gbWeight w)^2 = (gbWeight u : ℚ) * ((C.card : ℚ)/2) := by
  classical
  simp_rw [←gb186WeightDiff, pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (i : Fin n) : (∑ w ∈ C, ∑ j : Fin n, gb186Loc (u i) (w i)*gb186Loc (u j) (w j)) =
      if u i=0 then 0 else (C.card : ℚ)/2 := by
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single i]
    · simp_rw [←pow_two]
      exact gb186Square hC hd u i
    · intro j hj hne
      exact gb186Cross hC hd u i j hne.symm
    · simp
  simp_rw [h]
  simp_rw [show ∀ i : Fin n, (if u i=0 then (0:ℚ) else (C.card : ℚ)/2) =
      if u i≠0 then (C.card : ℚ)/2 else 0 by intro i; by_cases hi : u i=0 <;> simp [hi]]
  rw [←Finset.sum_filter]
  simp [gbWeight, Finset.sum_const, nsmul_eq_mul]



def gb186Vals (even : Bool) (j : ℕ) :=
  if even then j=12 ∨ j=14 else j=12 ∨ j=13 ∨ j=14 ∨ j=15

def gb186Marked (even : Bool) (j : ℕ) := j=12 ∨ (even=false ∧ j=15)

instance gb186DecidableMarked (e : Bool) (j : ℕ) : Decidable (gb186Marked e j) := by
  unfold gb186Marked
  infer_instance

def gb186Counts (even : Bool) (j : ℕ) : ℕ :=
  if even then gbDist18Even j else gbDist18Odd j

instance gb186DecidableVals (e : Bool) (j : ℕ) : Decidable (gb186Vals e j) := by
  unfold gb186Vals
  infer_instance

theorem gb186PairCheck :
    ∀ (e : Bool) (a b : Fin 19), gb186Vals e a → gb186Vals e b → a.val % 2 = b.val % 2 →
    ((b.val : ℚ)-a.val)^2 ≤ 4 * ((if gb186Marked e a.val then 1 else 0) +
      (if gb186Marked e b.val then 1 else 0)) := by
  intro e a b ha hb hP
  cases e
  · change a.val=12 ∨ a.val=13 ∨ a.val=14 ∨ a.val=15 at ha
    change b.val=12 ∨ b.val=13 ∨ b.val=14 ∨ b.val=15 at hb
    rcases ha with hA|hA|hA|hA <;> rcases hb with hB|hB|hB|hB <;>
      rw [hA,hB] at hP ⊢ <;> norm_num [gb186Marked] at hP <;> norm_num [gb186Marked]
  · change a.val=12 ∨ a.val=14 at ha
    change b.val=12 ∨ b.val=14 at hb
    rcases ha with hA|hA <;> rcases hb with hB|hB <;>
      rw [hA,hB] at hP ⊢ <;> norm_num [gb186Marked] at hP <;> norm_num [gb186Marked]

theorem gb186CountsImp (e : Bool) (r : ℕ) (h0 : r ≠ 0) :
    0 < gb186Counts e r → gb186Vals e r := by
  intro h
  by_contra hn
  cases e
  · simp only [gb186Vals, Bool.false_eq_true, if_false,not_or] at hn
    simp [gb186Counts,gbDist18Odd,h0,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2] at h
  · simp only [gb186Vals, if_true,not_or] at hn
    simp [gb186Counts,gbDist18Even,h0,hn.1,hn.2] at h

def gbNoCode18 : Prop := ¬ ∃ C : gbWords 18, gbQCode 18 12 3 C

theorem gbProveNoCode18 : gbNoCode18 := by
  classical
  rintro ⟨C,hC⟩
  obtain ⟨e,hE⟩ : ∃ e : Bool, ∀ j, gbCountWeight C j = gb186Counts e j := by
    rcases gbProveDistribution18 C hC with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  obtain ⟨_,_,ha,ho,hCard,_,hm⟩ := hC
  have hCard' : (C.card : ℚ) = 64 := by rw [hCard]; norm_num
  have hMin : ∀ w ∈ gbDual C, w ∉ C → 3 ≤ gbWeight w := by simpa using hm
  have hAt (w : gbWord 18) (hw : w ∈ C) (hn : w ≠ 0) : gb186Vals e (gbWeight w) := by
    apply gb186CountsImp e (gbWeight w) (fun h => hn ((gbWeightZero w).mp h))
    rw [←hE]
    apply Finset.card_pos.mpr
    exact ⟨w,Finset.mem_filter.mpr ⟨hw,rfl⟩⟩
  have hDual : gbDistanceAtLeast (gbDual C) 3 := by
    intro w hw hn
    by_cases h : w ∈ C
    · have H := hAt w h hn
      cases e <;> simp [gb186Vals] at H <;> omega
    · exact hMin w hw h
  have hx : (C.filter (fun w => gbWeight w=12)).Nonempty := by
    apply Finset.card_pos.mp
    change 0 < gbCountWeight C 12
    rw [hE]
    cases e <;> decide
  obtain ⟨u,hu⟩ := hx
  have huC := (Finset.mem_filter.mp hu).1
  have hu12 := (Finset.mem_filter.mp hu).2
  have hz : gbWeight (0 : gbWord 18) = 0 := (gbWeightZero _).mpr rfl
  have hu0 : u ≠ 0 := by intro h; rw [h,hz] at hu12; omega
  let I (w : gbWord 18) : ℚ := if gb186Marked e (gbWeight w) then 1 else 0
  let J (w : gbWord 18) : ℚ := (if w=0 then 1 else 0)+(if w=u then 1 else 0)
  have Ipos (w : gbWord 18) : 0 ≤ I w := by unfold I; split <;> norm_num
  have hP (w : gbWord 18) (hw : w∈C) :
      gbWeight (w+u) % 2 = gbWeight w % 2 := by
    have hp : gbParity u = 0 := by unfold gbParity; rw [hu12]; decide
    have e := gbParityAdd w u
    rw [hp, gbMemDual.mp (ho hw) u huC, add_zero, add_zero] at e
    simpa only [gbParity,ZMod.val_natCast] using congrArg ZMod.val e
  have hPoint (w : gbWord 18) (hw : w∈C) :
      ((gbWeight (w+u) : ℚ)-gbWeight w)^2 ≤ 144*J w + 4*(I w+I (w+u)) := by
    have hI := Ipos w
    have hI' := Ipos (w+u)
    by_cases h0 : w=0
    · subst w
      norm_num [J,hz,hu12,Ne.symm hu0]
      linarith [Ipos 0,Ipos u]
    by_cases hU : w=u
    · subst w
      norm_num [J,hu0,gbWordTwo,hz,hu12]
      linarith [Ipos 0,Ipos u]
    have hNZ : w+u ≠ 0 := by
      intro h
      apply hU
      have he := congrArg (fun z => z+u) h
      simpa [add_assoc,gbWordTwo] using he
    have hWX := hAt w hw h0
    have hWZ := hAt (w+u) (ha.2 w hw u huC) hNZ
    have hB := gb186PairCheck e
      ⟨gbWeight w,Nat.lt_succ_of_le (gbWeightBound w)⟩
      ⟨gbWeight (w+u),Nat.lt_succ_of_le (gbWeightBound (w+u))⟩ hWX hWZ (hP w hw).symm
    simpa [J,I,h0,hU] using hB
  have hQ := Finset.sum_le_sum hPoint
  have hM := gb186SecondMoment ha hDual u
  rw [hu12,hCard'] at hM
  have hJ : ∑ w ∈ C, J w = 2 := by
    norm_num [J,Finset.sum_add_distrib,ha.1,huC]
  have hCount (j : ℕ) : (∑ w ∈ C, if gbWeight w=j then (1:ℚ) else 0) =
      (gbCountWeight C j : ℚ) := by
    rw [←Finset.sum_filter]
    simp [gbCountWeight]
  have hIeq (w : gbWord 18) :
      I w = (if gbWeight w=12 then 1 else 0) + (if e=false ∧ gbWeight w=15 then 1 else 0) := by
    by_cases h12 : gbWeight w=12
    · simp [I,gb186Marked,h12]
    · simp [I,gb186Marked,h12]
  have hI : (∑ w ∈ C, I w) ≤ 9 := by
    simp_rw [hIeq, Finset.sum_add_distrib]
    cases e <;> norm_num [hCount,hE,gb186Counts,gbDist18Even,gbDist18Odd]
  have hT : (∑ w ∈ C, I (w+u)) = ∑ w ∈ C, I w := by
    refine Finset.sum_bij' (fun w _ => w+u) (fun w _ => w+u)
      (fun w hw => ha.2 w hw u huC) (fun w hw => ha.2 w hw u huC) ?_ ?_ (fun w _ => rfl)
    · intro w _
      rw [add_assoc,gbWordTwo,add_zero]
    · intro w _
      rw [add_assoc,gbWordTwo,add_zero]
  simp only [Finset.sum_add_distrib, ←Finset.mul_sum] at hQ
  rw [hJ,hM,hT] at hQ
  norm_num at hQ
  linarith



abbrev gtWord := Nat × Nat

def gtPack : List Nat → gtWord
  | [] => (0, 0)
  | a :: as =>
    let p := gtPack as
    (a % 2 + 2 * p.1, a / 2 + 2 * p.2)

def gtPlus (u v : gtWord) : gtWord := (u.1 ^^^ v.1, u.2 ^^^ v.2)

def gtOmega (u : gtWord) : gtWord := (u.2, u.1 ^^^ u.2)

def gtParity : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, v => v % 2 ^^^ gtParity k (v / 2)

def gtTr (n : Nat) (u v : gtWord) : Nat :=
  gtParity n ((u.1 &&& v.2) ^^^ (u.2 &&& v.1))

def gtWeight : Nat → gtWord → Nat
  | 0, _ => 0
  | k+1, (a,b) =>
    (if a % 2 = 0 ∧ b % 2 = 0 then 0 else 1) + gtWeight k (a / 2,b / 2)

def gtLineRows (M : List gtWord) : List gtWord := M ++ M.map gtOmega

def gtSpan (M : List gtWord) : List gtWord :=
  M.foldl (fun L a => L ++ L.map (gtPlus a)) [(0,0)]

def gtIsSelfOrthogonal (n : Nat) (M : List gtWord) : Bool :=
  M.all fun u => M.all fun v => gtTr n u v == 0

def gtInDual (n : Nat) (M : List gtWord) (w : gtWord) : Bool :=
  M.all fun u => gtTr n u w == 0

def gtLow : Nat → Nat → List gtWord
  | 0, _ => [(0,0)]
  | _ + 1, 0 => [(0,0)]
  | n + 1, d + 1 =>
      (gtLow n (d+1)).map (fun (a,b) => (2*a,2*b)) ++
      ((gtLow n d).flatMap (fun (a,b) => [(2*a+1,2*b),(2*a,2*b+1),(2*a+1,2*b+1)]))

def gtNoBadWords (M : List gtWord) (n k d : Nat) : Bool :=
  (gtLow n (d-1)).all fun w =>
    if k = 0 then (! gtInDual n M w || w == (0,0))
    else (! gtInDual n M w || (gtSpan M).contains w)

def gtAtDistance (M : List gtWord) (n k d : Nat) (w : gtWord) : Prop :=
  w.1 < 2 ^ n ∧ w.2 < 2 ^ n ∧ gtWeight n w = d ∧ gtInDual n M w = true ∧
  (if k = 0 then w ≠ (0,0) else (gtSpan M).contains w = false)

def gtRankInsert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≥ y then x :: y :: ys else y :: gtRankInsert x ys

def gtRank (n : Nat) (M : List gtWord) : Nat :=
  (M.foldl
    (fun rows v =>
      let u := rows.foldl (fun x y => min x (x ^^^ y)) (v.1 ||| (v.2 <<< n))
      if u = 0 then rows else gtRankInsert u rows)
    []).length

def gtStabilizerCheck (M : List gtWord) (n k d : Nat) : Prop :=
  gtIsSelfOrthogonal n M = true ∧ gtRank n M = n-k ∧ gtNoBadWords M n k d = true ∧
  ∃ w, gtAtDistance M n k d w

def gtShift {α : Type} (L : List α) (i : Nat) : List α := L.drop i ++ L.take i

def gtCyclicRows (n : Nat) (C : List (List Nat)) : List gtWord :=
  C.flatMap fun v => (List.range n).map (gtPack ∘ gtShift v)

def gtQuasiRows (C : List (List Nat)) (b : Nat) : List gtWord :=
  gtLineRows ((List.range b).map fun t => gtPack (C.flatMap fun v => gtShift v t))

def gtFieldMul (a b : Nat) : Nat :=
  let a0 := a % 2
  let a1 := a / 2
  let b0 := b % 2
  let b1 := b / 2
  (a0*b0 ^^^ a1*b1) + 2*(a0*b1 ^^^ a1*b0 ^^^ a1*b1)

def gtFieldTrace (a : Nat) : Nat := a / 2

def gtTraceRecovery : Prop :=
  ∀ u : Fin 4,
    gtFieldMul 2 (gtFieldTrace (gtFieldMul 2 u.val)) ^^^
    gtFieldMul 3 (gtFieldTrace (gtFieldMul 2 u.val)) = u.val

theorem gtRefuteTraceRecovery : ¬ gtTraceRecovery := by
  intro h
  have hf := h (2 : Fin 4)
  change 1 = 2 at hf
  exact (by decide : ¬ (1 : Nat) = 2) hf

theorem gtCorrectedTraceRecovery :
    ∀ u : Fin 4,
      gtFieldMul 2 (gtFieldTrace (gtFieldMul 2 u.val)) ^^^
      gtFieldMul 3 (gtFieldTrace (gtFieldMul 3 u.val)) = u.val := by
  decide

theorem gtParity_mod_pow (n v : Nat) : gtParity n (v % 2^n) = gtParity n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [gtParity, gtParity, Nat.pow_succ, Nat.mod_mul_left_mod,
      Nat.mod_mul_left_div_self, ih]

theorem gtParity_split (n m v : Nat) :
    gtParity (n+m) v = gtParity n v ^^^ gtParity m (v / 2^n) := by
  induction n generalizing v with
  | zero => simp [gtParity]
  | succ n ih =>
    rw [Nat.succ_add, gtParity, ih, gtParity,
      Nat.xor_assoc, Nat.div_div_eq_div_mul, Nat.pow_succ']

def gtNibbleParity (v : Nat) : Nat := (27030 >>> (v % 16)) % 2

theorem gtNibbleFinite : ∀ i : Fin 16, gtParity 4 i.val = (27030 >>> i.val) % 2 := by
  decide

theorem gtParity_nibble (v : Nat) : gtParity 4 v = gtNibbleParity v := by
  unfold gtNibbleParity
  rw [← gtParity_mod_pow 4 v]
  exact gtNibbleFinite ⟨v % 16, Nat.mod_lt _ (by decide)⟩

theorem gtParity11_fast (v : Nat) :
    gtParity 11 v = gtNibbleParity v ^^^ (gtNibbleParity (v / 16) ^^^ gtParity 3 (v / 256)) := by
  change gtParity (4 + 7) v = _
  rw [gtParity_split 4 7, gtParity_nibble]
  change _ ^^^ gtParity (4 + 3) (v/16) = _
  rw [gtParity_split 4 3, gtParity_nibble, Nat.div_div_eq_div_mul] <;> rfl

theorem gtParityZeroWord (n : Nat) : gtParity n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [gtParity,ih]

def gtWideParity : Nat → Nat → Nat → Nat
  | 0, m, v => gtParity m v
  | k+1, m, v =>
    if v = 0 then 0 else gtNibbleParity v ^^^ gtWideParity k m (v/16)

theorem gtWideParityEq (k m v : Nat) : gtParity (4*k+m) v = gtWideParity k m v := by
  induction k generalizing v with
  | zero => simp [gtWideParity]
  | succ k ih =>
    by_cases h : v = 0
    · simp [h,gtWideParity,gtParityZeroWord]
    · have e : 4 * (k+1) + m = 4 + (4*k+m) := by omega
      rw [e,gtParity_split 4 (4*k+m),gtParity_nibble,ih]
      simp [gtWideParity,h]

theorem gtParity40_wide (v : Nat) : gtParity 40 v = gtWideParity 10 0 v :=
  gtWideParityEq 10 0 v

def gtFigure1 : List (List Nat) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 2, 3],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 2, 3, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 1, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 0, 1, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 1, 3, 2, 0, 0, 1, 3, 2, 0, 0, 1, 3, 2, 0, 0, 1, 3, 2],
   [0, 0, 1, 3, 2, 0, 0, 0, 0, 0, 0, 0, 1, 3, 2, 0, 0, 2, 1, 3, 0, 0, 3, 2, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 2, 0, 0, 3, 2, 1, 0, 0, 2, 1, 3]]

def gtFigure2 : List (List Nat) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
   [0, 0, 1, 3, 2, 2, 3, 1, 2, 0, 1, 0, 1, 3, 2, 2, 3, 1, 0, 1, 0, 2, 3, 1, 0, 2, 3, 2, 3, 1, 0, 0, 1, 3, 2, 3, 2, 0, 1, 3],
   [0, 1, 2, 2, 1, 0, 3, 3, 0, 2, 0, 0, 2, 0, 2, 3, 1, 3, 1, 1, 3, 1, 3, 3, 1, 3, 1, 1, 3, 1, 3, 2, 0, 2, 0, 0, 2, 0, 2, 2],
   [0, 2, 0, 3, 1, 3, 1, 2, 0, 1, 1, 0, 0, 1, 1, 2, 2, 3, 3, 2, 2, 3, 3, 0, 0, 1, 1, 0, 0, 1, 1, 2, 2, 3, 3, 2, 2, 3, 3, 0],
   [1, 0, 2, 0, 2, 3, 1, 3, 0, 0, 0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 3, 3, 3, 0, 0, 0, 0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 3, 3, 3, 0],
   [2, 0, 2, 1, 3, 1, 3, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 2, 2, 2, 2, 3, 3, 3, 3, 0]]

def gtTableCyclic : List (Nat × Nat × Nat × List (List Nat)) :=
  [(15, 0, 6, [[2, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1]]),
   (21, 0, 8, [[3, 3, 1, 2, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0], [1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0]]),
   (23, 0, 8, [[2, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0]]),
   (23, 12, 4, [[3, 3, 2, 3, 2, 1, 1, 3, 1, 1, 2, 1, 2, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0]]),
   (25, 0, 8, [[1, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]])]

def gtTableQuasi : List (Nat × Nat × Nat × List (List Nat)) :=
  [(14, 0, 6, [[1, 0, 0, 0, 0, 0, 0], [3, 1, 3, 2, 0, 0, 2]]),
   (14, 8, 3, [[1, 0, 1, 1, 1, 0, 0], [1, 3, 2, 2, 1, 0, 3]]),
   (15, 5, 4, [[1, 0, 0, 0, 0], [1, 1, 3, 0, 0], [1, 1, 2, 2, 0]]),
   (18, 6, 5, [[1, 1, 0, 0, 0, 0], [1, 0, 1, 3, 0, 0], [1, 1, 2, 1, 2, 0]]),
   (20, 10, 4, [[1, 0, 0, 0, 0], [1, 3, 1, 0, 0], [1, 1, 1, 1, 2], [1, 1, 3, 2, 3]]),
   (25, 15, 4, [[1, 0, 0, 0, 0], [1, 2, 1, 2, 0], [0, 1, 0, 1, 3], [1, 2, 3, 2, 1], [1, 0, 2, 2, 0]]),
   (28, 14, 5, [[2, 2, 3, 1, 0, 0, 0], [3, 0, 3, 1, 0, 0, 0], [1, 3, 3, 1, 2, 3, 0], [3, 2, 3, 2, 2, 0, 0]]),
   (30, 20, 4, [[1, 1, 1, 0, 0], [1, 0, 2, 0, 0], [1, 1, 3, 2, 0], [1, 2, 1, 2, 3], [1, 0, 2, 1, 0], [1, 2, 1, 0, 0]]),
   (40, 30, 4, [[0, 0, 1, 2, 2], [0, 1, 1, 2, 1], [0, 0, 1, 0, 3], [0, 0, 1, 2, 1], [0, 0, 1, 0, 1], [1, 2, 1, 2, 3], [1, 1, 1, 3, 2], [0, 1, 2, 1, 3]])]


def gtFigOneStabilizer := gtLineRows ((gtFigure1.take 12).map gtPack)
def gtFigOneDual := gtLineRows (gtFigure1.map gtPack)
def gtFigTwoStabilizer := gtFigure2.map gtPack

def gtQF1 : Prop :=
  gtFigure1.length = 13 ∧ gtFigure1.all (fun g => g.length == 25) = true ∧
  gtRank 25 gtFigOneDual = 26 ∧
  gtFigOneDual.all (gtInDual 25 gtFigOneStabilizer) = true ∧
  gtStabilizerCheck gtFigOneStabilizer 25 1 9

theorem gtQF1MatrixChecks :
    gtFigure1.length = 13 ∧ gtFigure1.all (fun g => g.length == 25) = true ∧
    gtRank 25 gtFigOneDual = 26 ∧ gtRank 25 gtFigOneStabilizer = 24 ∧
    gtFigOneDual.all (gtInDual 25 gtFigOneStabilizer) = true := by
  decide

def gtQF2 : Prop :=
  gtFigure2.length = 7 ∧ gtFigure2.all (fun g => g.length == 40) = true ∧
  gtStabilizerCheck gtFigTwoStabilizer 40 33 3

theorem gtQF2MatrixChecks :
    gtFigure2.length = 7 ∧ gtFigure2.all (fun g => g.length == 40) = true ∧
    gtRank 40 gtFigTwoStabilizer = 7 ∧ gtIsSelfOrthogonal 40 gtFigTwoStabilizer = true := by
  decide

def gtQCyclic (r : Nat × Nat × Nat × List (List Nat)) : Prop :=
  let (n,k,d,G) := r
  G.all (fun v => v.length == n) = true ∧ gtStabilizerCheck (gtCyclicRows n G) n k d

def gtQQuasi (r : Nat × Nat × Nat × List (List Nat)) : Prop :=
  let (n,k,d,G) := r
  let b := G.head!.length
  G.all (fun v => v.length == b) = true ∧ b * G.length = n ∧
  gtStabilizerCheck (gtQuasiRows G b) n k d

def gtQB1 : Prop := ∀ r ∈ gtTableCyclic, gtQCyclic r

def gtQB2 : Prop := ∀ r ∈ gtTableQuasi, gtQQuasi r

def gtCyclicStructural : Bool :=
  gtTableCyclic.all fun (n,k,_,G) =>
    let S := gtCyclicRows n G
    G.all (fun v => v.length == n) && (gtRank n S == n-k) && gtIsSelfOrthogonal n S

def gtQuasiStructural : Bool :=
  gtTableQuasi.all fun (n,k,_,G) =>
    let S := gtQuasiRows G G.head!.length
    G.all (fun v => v.length == G.head!.length) && (G.length * G.head!.length == n) &&
    (gtRank n S == n-k) && gtIsSelfOrthogonal n S

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem gtCyclicMatrixChecks : gtCyclicStructural = true := by
  decide

set_option maxHeartbeats 8000000 in
theorem gtQuasiMatrixChecks : gtQuasiStructural = true := by
  decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 18000 in
theorem gtFigureTwoNoShortLogical : gtNoBadWords gtFigTwoStabilizer 40 33 3 = true := by
  change (gtLow 40 2).all (fun w => ! gtInDual 40 gtFigTwoStabilizer w ||
    (gtSpan gtFigTwoStabilizer).contains w) = true
  simp only [gtInDual, gtTr, gtParity40_wide]
  decide

theorem gtProveQF2 : gtQF2 := by
  rcases gtQF2MatrixChecks with ⟨h1,h2,h3,h4⟩
  exact ⟨h1,h2,h4,h3,gtFigureTwoNoShortLogical,⟨(5,3),by unfold gtAtDistance; decide⟩⟩

theorem gtLowZero (n : Nat) : gtLow n 0 = [(0,0)] := by cases n <;> rfl

theorem gtLowComplete (n d a b : Nat) (ha : a < 2^n) (hb : b < 2^n)
    (hw : gtWeight n (a,b) ≤ d) : (a,b) ∈ gtLow n d := by
  induction n generalizing d a b with
  | zero =>
    have hA : a = 0 := by simp at ha; omega
    have hB : b = 0 := by simp at hb; omega
    simp [gtLow,hA,hB]
  | succ n ih =>
    have ha' : a / 2 < 2^n := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2
      simpa [Nat.pow_succ] using ha
    have hb' : b / 2 < 2^n := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2
      simpa [Nat.pow_succ] using hb
    have ea : 2*(a/2) + a%2 = a := by omega
    have eb : 2*(b/2) + b%2 = b := by omega
    change (if a % 2 = 0 ∧ b % 2 = 0 then 0 else 1) + gtWeight n (a/2,b/2) ≤ d at hw
    cases d with
    | zero =>
      have hz : a%2 = 0 ∧ b%2 = 0 := by
        by_contra h
        rw [if_neg h] at hw
        omega
      have p := ih 0 (a/2) (b/2) ha' hb' (by simpa [if_pos hz] using hw)
      simp [gtLowZero] at p ⊢
      obtain ⟨pa,pb⟩ := p
      exact ⟨by omega,by omega⟩
    | succ d =>
      by_cases hz : a%2 = 0 ∧ b%2 = 0
      · have hmem := ih (d+1) (a/2) (b/2) ha' hb' (by simpa [if_pos hz] using hw)
        apply List.mem_append_left
        refine List.mem_map.mpr ⟨(a/2,b/2),hmem,?_⟩
        change (2*(a/2),2*(b/2)) = (a,b)
        exact Prod.ext (by dsimp; omega) (by dsimp; omega)
      · have hmem := ih d (a/2) (b/2) ha' hb' (by rw [if_neg hz] at hw; omega)
        apply List.mem_append_right
        apply List.mem_flatMap.mpr
        refine ⟨(a/2,b/2),hmem,?_⟩
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
        by_cases az : a%2 = 0
        · have bn : b%2 = 1 := by omega
          exact Or.inr (Or.inl ⟨by omega,by omega⟩)
        · by_cases bz : b%2 = 0
          · exact Or.inl ⟨by omega,by omega⟩
          · exact Or.inr (Or.inr ⟨by omega,by omega⟩)

theorem gtFigureTwoNoUndetectableBelowThree
    (a b : Nat) (ha : a < 2^40) (hb : b < 2^40)
    (hw : gtWeight 40 (a,b) < 3) (hd : gtInDual 40 gtFigTwoStabilizer (a,b) = true) :
    (gtSpan gtFigTwoStabilizer).contains (a,b) = true := by
  have hm := gtLowComplete 40 2 a b ha hb (by omega)
  have hk := List.all_eq_true.mp gtFigureTwoNoShortLogical _ hm
  simpa [hd] using hk

def gtBinaryKey (n : Nat) (v : gtWord) : Nat := v.1 ||| (v.2 <<< n)

def gtBinaryBasis (n : Nat) (M : List gtWord) : List Nat :=
  M.foldl (fun rows v =>
    let u := rows.foldl (fun x y => min x (x ^^^ y)) (gtBinaryKey n v)
    if u = 0 then rows else gtRankInsert u rows) []

def gtBinaryMember (n : Nat) (rows : List Nat) (v : gtWord) : Bool :=
  rows.foldl (fun x y => min x (x ^^^ y)) (gtBinaryKey n v) == 0

def gtInnerHamming := gtLineRows ([[0,1,1,1,1],[1,0,1,2,3]].map gtPack)

def gtTakeBlock (u : gtWord) (i : Nat) : gtWord :=
  ((u.1 >>> (5*i)) % 32, (u.2 >>> (5*i)) % 32)

def gtBlockMin (coset : gtWord) : Nat :=
  (gtSpan gtInnerHamming).foldl (fun t u => min t (gtWeight 5 (gtPlus coset u))) 6

def gtFigOneOuterChoices := gtSpan (gtLineRows ((gtFigure1.drop 10).map gtPack))

def gtFigOneBlockDistance : Nat :=
  let rows := gtBinaryBasis 25 gtFigOneStabilizer
  (gtFigOneOuterChoices.filter fun u => !gtBinaryMember 25 rows u).foldl
    (fun m u => min m ((List.range 5).foldl (fun w i => w + gtBlockMin (gtTakeBlock u i)) 0)) 26

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 6000 in
theorem gtFigOneDistanceByBlocks : gtFigOneBlockDistance = 9 := by decide

def gtHexacodeRows := gtLineRows ([[0,0,1,1,1,1],[0,1,0,1,2,3],[1,0,0,1,3,2]].map gtPack)

def gtHexaWeightData : Prop :=
  gtRank 6 gtHexacodeRows = 6 ∧
  gtIsSelfOrthogonal 6 gtHexacodeRows = true ∧
  (gtSpan gtHexacodeRows).eraseDups.length = 64 ∧
  ((gtSpan gtHexacodeRows).filter fun v => gtWeight 6 v == 4).length = 45 ∧
  ((gtSpan gtHexacodeRows).filter fun v => gtWeight 6 v == 6).length = 18 ∧
  ((gtSpan gtHexacodeRows).all fun v => gtWeight 6 v == 0 || decide (4 ≤ gtWeight 6 v)) = true

theorem gtProveHexaWeightData : gtHexaWeightData := by
  unfold gtHexaWeightData
  decide

def gtPrintedBounds : List (Nat × List (Nat × List (Nat × Nat × Nat × Nat))) :=
  [(0, [
   (3, [(2,2,0,0),(1,1,0,0),(1,1,0,0),(1,1,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (4, [(2,2,0,0),(2,2,0,0),(2,2,0,0),(1,1,0,0),(1,1,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (5, [(3,3,0,0),(3,3,8,0),(2,2,0,0),(1,1,0,0),(1,1,0,0),(1,1,0,0),(0,0,0,0),(0,0,0,0)]),
   (6, [(4,4,1,0),(3,3,0,1),(2,2,0,0),(2,2,0,0),(2,2,0,0),(1,1,0,0),(1,1,0,0),(0,0,0,0)]),
   (7, [(3,3,0,2),(3,3,19,0),(2,2,0,0),(2,2,0,0),(2,2,0,0),(1,1,0,0),(1,1,0,0),(1,1,0,0)]),
   (8, [(4,4,2,0),(3,3,19,0),(3,3,19,0),(3,3,6,0),(2,2,0,0),(2,2,0,0),(2,2,0,0),(1,1,0,0)]),
   (9, [(4,4,0,0),(3,3,19,0),(3,3,19,0),(3,3,19,0),(2,2,0,0),(2,2,0,0),(2,2,0,0),(1,1,0,0)]),
   (10, [(4,4,2,0),(4,4,0,0),(4,4,0,0),(3,3,19,0),(3,3,19,0),(2,2,0,0),(2,2,0,0),(2,2,0,0)]),
   (11, [(5,5,0,0),(5,5,0,0),(4,4,0,0),(3,3,19,0),(3,3,19,0),(3,3,19,0),(2,2,0,0),(2,2,0,0)]),
   (12, [(6,6,5,0),(5,5,0,1),(4,4,0,0),(4,4,0,0),(4,4,9,0),(3,3,19,0),(3,3,19,0),(2,2,0,0)]),
   (13, [(5,5,0,2),(5,5,0,0),(4,4,0,0),(4,4,0,0),(4,4,0,0),(3,4,0,0),(3,3,19,0),(3,3,19,0)]),
   (14, [(6,6,2,0),(5,5,0,0),(4,5,0,0),(4,5,0,0),(4,4,0,0),(4,4,0,0),(4,4,9,0),(3,3,19,0)]),
   (15, [(6,6,3,0),(5,5,0,0),(5,5,0,0),(5,5,0,0),(4,4,7,2),(4,4,0,0),(4,4,0,0),(3,3,19,2)]),
   (16, [(6,6,2,0),(6,6,0,0),(6,6,0,0),(5,5,0,0),(4,5,0,0),(4,5,0,0),(4,4,0,0),(3,4,0,0)]),
   (17, [(7,7,0,0),(7,7,0,0),(6,6,0,0),(5,6,0,0),(4,5,0,0),(4,5,0,0),(4,5,0,0),(4,4,0,0)]),
   (18, [(8,8,2,0),(7,7,0,0),(6,6,0,0),(5,6,0,0),(5,6,0,0),(5,5,0,0),(5,5,7,0),(4,4,0,0)]),
   (19, [(7,8,0,0),(7,7,0,0),(6,6,0,0),(5,6,0,0),(5,6,0,0),(5,6,0,0),(5,5,0,0),(4,5,0,0)]),
   (20, [(8,8,2,0),(7,7,0,0),(6,7,0,0),(5,7,0,0),(5,6,0,0),(5,6,0,0),(5,6,0,0),(4,5,0,0)]),
   (21, [(8,8,3,0),(7,7,0,0),(6,7,0,0),(5,7,0,0),(5,7,0,0),(5,6,0,0),(5,6,0,0),(4,6,0,1)]),
   (22, [(8,8,2,0),(7,8,0,0),(6,8,0,0),(5,7,0,0),(5,7,0,0),(5,7,0,0),(5,6,0,0),(4,6,0,0)]),
   (23, [(8,9,3,0),(7,9,0,0),(6,8,0,0),(5,8,0,0),(5,7,0,0),(5,7,0,0),(5,7,0,0),(5,6,0,0)]),
   (24, [(8,10,2,0),(8,9,0,1),(6,8,0,0),(6,8,0,0),(6,8,0,0),(6,7,0,0),(6,7,0,0),(5,7,0,0)]),
   (25, [(8,9,3,2),(9,9,4,0),(7,8,0,0),(7,8,0,0),(7,8,0,0),(7,8,0,0),(6,7,0,0),(5,7,0,0)]),
   (26, [(8,10,0,0),(9,9,0,0),(8,9,0,0),(8,9,0,0),(8,8,0,0),(7,8,0,0),(6,8,0,0),(5,8,0,0)]),
   (27, [(9,10,0,0),(9,9,0,0),(9,9,0,0),(9,9,0,0),(8,9,0,0),(7,8,0,0),(6,8,0,0),(5,8,0,0)]),
   (28, [(10,10,0,0),(10,10,0,0),(10,10,0,0),(9,9,0,0),(8,9,0,0),(7,9,0,0),(6,8,0,0),(6,8,0,0)]),
   (29, [(11,11,0,0),(11,11,0,0),(10,10,0,0),(9,10,0,0),(8,9,0,0),(7,9,0,0),(6,9,0,0),(6,8,0,0)]),
   (30, [(12,12,2,0),(11,11,0,1),(10,10,0,0),(9,10,0,0),(8,10,0,0),(7,9,0,0),(6,9,0,0),(6,9,0,0)])
  ]),
   (8, [
   (3, [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (4, [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (5, [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (6, [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (7, [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (8, [(1,1,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (9, [(1,1,0,0),(1,1,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (10, [(2,2,0,0),(1,1,0,0),(1,1,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (11, [(2,2,0,0),(1,1,0,0),(1,1,0,0),(1,1,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (12, [(2,2,0,0),(2,2,0,0),(2,2,0,0),(1,1,0,0),(1,1,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (13, [(2,2,0,0),(2,2,0,0),(2,2,0,0),(1,1,0,0),(1,1,0,0),(1,1,0,0),(0,0,0,0),(0,0,0,0)]),
   (14, [(3,3,19,0),(2,2,0,0),(2,2,0,0),(2,2,0,0),(2,2,0,0),(1,1,0,0),(1,1,0,0),(0,0,0,0)]),
   (15, [(3,3,19,0),(3,3,19,0),(2,2,0,0),(2,2,0,0),(2,2,0,0),(1,1,0,0),(1,1,0,0),(1,1,0,0)]),
   (16, [(3,3,19,2),(3,3,19,0),(3,3,19,0),(2,2,0,0),(2,2,0,0),(2,2,0,0),(2,2,0,0),(1,1,0,0)]),
   (17, [(4,4,0,0),(4,4,10,0),(3,3,19,0),(3,3,22,0),(2,2,0,0),(2,2,0,0),(2,2,0,0),(1,1,0,0)]),
   (18, [(4,4,0,0),(4,4,0,0),(3,3,19,0),(3,3,19,0),(2,2,0,2),(2,2,0,0),(2,2,0,0),(2,2,0,0)]),
   (19, [(4,4,0,3),(4,4,0,0),(3,4,0,0),(3,3,19,0),(3,3,19,0),(2,2,0,2),(2,2,0,0),(2,2,0,0)]),
   (20, [(4,5,0,0),(4,4,0,0),(4,4,7,0),(3,4,0,0),(3,3,19,0),(3,3,19,0),(2,2,0,0),(2,2,0,0)]),
   (21, [(4,5,0,0),(4,5,0,0),(4,4,0,0),(4,4,19,0),(3,4,0,0),(3,3,19,0),(3,3,19,0),(3,3,8,0)]),
   (22, [(4,6,0,0),(4,5,0,0),(4,5,0,0),(4,4,0,0),(4,4,19,0),(3,4,0,0),(3,3,19,2),(3,3,19,0)]),
   (23, [(4,6,0,0),(4,6,0,0),(4,5,0,0),(4,5,0,0),(4,4,3,0),(4,4,19,0),(3,4,0,0),(3,3,19,0)]),
   (24, [(4,6,0,0),(4,6,0,0),(4,6,0,0),(4,5,0,0),(4,5,0,0),(4,4,0,0),(4,4,19,0),(3,4,0,0)]),
   (25, [(4,7,0,0),(4,6,0,0),(4,6,0,0),(4,6,0,0),(4,5,0,0),(4,5,0,0),(4,4,0,0),(4,4,7,0)]),
   (26, [(4,7,0,0),(4,7,0,0),(4,6,0,0),(4,6,0,0),(4,6,0,0),(4,5,0,0),(4,5,0,0),(4,4,0,0)]),
   (27, [(4,8,0,0),(5,7,0,0),(4,7,0,0),(4,6,0,0),(4,6,0,0),(4,5,0,0),(4,5,0,0),(4,5,0,0)]),
   (28, [(6,8,21,0),(5,8,0,0),(5,7,0,0),(5,7,0,0),(5,6,0,0),(5,6,0,0),(5,6,7,0),(4,5,0,0)]),
   (29, [(6,8,0,0),(5,8,0,0),(5,7,0,0),(5,7,0,0),(5,6,0,0),(5,6,0,0),(5,6,0,0),(4,5,0,0)]),
   (30, [(6,8,0,0),(5,8,0,0),(5,8,0,0),(5,7,0,0),(5,7,0,0),(5,6,0,0),(5,6,0,0),(4,6,0,0)])
  ]),
   (16, [
   (3, [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (4, [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (5, [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (6, [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (7, [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (8, [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (9, [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (10, [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (11, [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (12, [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (13, [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (14, [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (15, [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (15, [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (16, [(1,1,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (17, [(1,1,0,0),(1,1,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (18, [(2,2,0,0),(1,1,0,0),(1,1,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (19, [(2,2,0,0),(1,1,0,0),(1,1,0,0),(1,1,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (20, [(2,2,0,0),(2,2,0,0),(2,2,0,0),(1,1,0,0),(1,1,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]),
   (21, [(2,2,0,0),(2,2,0,0),(2,2,0,0),(1,1,0,0),(1,1,0,0),(1,1,0,0),(0,0,0,0),(0,0,0,0)]),
   (22, [(2,2,0,0),(2,2,0,0),(2,2,0,0),(2,2,0,0),(2,2,0,0),(1,1,0,0),(1,1,0,0),(0,0,0,0)]),
   (23, [(3,3,19,0),(2,2,0,0),(2,2,0,0),(2,2,0,0),(2,2,0,0),(1,1,0,0),(1,1,0,0),(1,1,0,0)]),
   (24, [(3,3,19,0),(3,3,19,0),(2,2,0,0),(2,2,0,0),(2,2,0,0),(2,2,0,0),(2,2,0,0),(1,1,0,0)]),
   (25, [(3,4,0,0),(3,3,19,0),(3,3,19,0),(2,2,0,0),(2,2,0,0),(2,2,0,0),(2,2,0,0),(1,1,0,0)]),
   (26, [(4,4,19,0),(3,4,0,0),(3,3,19,0),(3,3,19,0),(2,2,0,0),(2,2,0,0),(2,2,0,0),(2,2,0,0)]),
   (27, [(4,4,0,0),(4,4,19,0),(3,4,0,0),(3,3,19,0),(3,3,19,0),(2,2,0,0),(2,2,0,0),(2,2,0,0)]),
   (28, [(4,4,0,0),(4,4,0,0),(4,4,19,0),(3,4,0,0),(3,3,19,0),(3,3,19,0),(2,2,0,0),(2,2,0,0)]),
   (29, [(4,5,0,0),(4,4,0,0),(4,4,0,0),(3,4,0,0),(3,4,0,0),(3,3,19,0),(3,3,19,0),(2,2,0,0)]),
   (30, [(4,5,0,0),(4,5,0,0),(4,4,0,0),(4,4,0,0),(4,4,7,0),(3,4,0,0),(3,3,19,0),(3,3,19,0)])
  ])]
def gtBoundsCells : List (Nat × Nat × (Nat × Nat × Nat × Nat)) :=
  gtPrintedBounds.flatMap fun (offset, rows) =>
    rows.flatMap fun (n, cells) => cells.zipIdx.map (fun (cell,j) => (n,offset+j,cell))

def gtPrintedBoundCells : List (Nat × Nat × (Nat × Nat × Nat × Nat)) :=
  gtBoundsCells.filter fun (_, _, lo, _, _, _) => lo != 0

def gtQB3 : Prop :=
    gtPrintedBounds.map Prod.fst = [0, 8, 16] ∧
    gtPrintedBounds.map (fun s => s.2.length) = [28, 28, 29] ∧
    (gtPrintedBounds[2]!.2.filter fun x => x.1 == 15).length = 2 ∧
    gtPrintedBoundCells.length = 462 ∧
    (gtPrintedBoundCells.all fun (n,k,lo,hi,_,_) => decide (k ≤ n ∧ 0 < lo ∧ lo ≤ hi ∧ hi ≤ n)) = true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
theorem gtProveQB3 : gtQB3 := by unfold gtQB3; decide

def gtSpecialUpperMarks : List (Nat × Nat × (Nat × Nat × Nat × Nat)) :=
  gtPrintedBoundCells.filter fun (_, _, _, _, _, mark) => mark == 2 || mark == 3

theorem gtCountAllButTenExceptions : gtSpecialUpperMarks.length = 10 := by decide

def gtReportedPeriodSix : Bool :=
  gtPrintedBoundCells.all fun (n,k,_,hi,_,mark) =>
    if k != 0 || mark == 2 || n+6 > 30 then true
    else
      match gtPrintedBoundCells.find? (fun (m,l,_,_,_,_) => m == n+6 && l == 0) with
      | some (_,_,_,hh,_,mark') => mark' == 2 || hh == hi+2
      | none => false

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
theorem gtProvePrintedPeriodSix : gtReportedPeriodSix = true := by decide

inductive gtCandidateStatus where
  | constructed
  | openExistence
  | openMustBeNonadditive
  deriving DecidableEq, BEq

def gtTableIVFinite : List (Nat × Nat × Nat × gtCandidateStatus) :=
  [(5,1,3,.constructed), (11,1,5,.constructed), (17,1,7,.constructed),
   (23,1,9,.openExistence), (29,1,11,.constructed),
   (35,1,13,.openExistence), (41,1,15,.openExistence),
   (18,12,3,.openMustBeNonadditive), (16,8,4,.openMustBeNonadditive), (17,9,4,.constructed),
   (22,14,4,.openMustBeNonadditive), (27,15,5,.openExistence),
   (28,14,6,.openExistence), (40,6,13,.openExistence)]

def gtTableIVEvenFamily (m : Nat) : Nat × Nat × Nat := (2*m, 2^(2*m-2), 2)
def gtTableIVHammingFamily (m : Nat) : Nat × Nat × Nat :=
  let n := (4^m-1)/3
  (n, 2^(n-2*m), 3)

def gtQB4 : Prop :=
  gtTableIVFinite.length = 14 ∧
  (gtTableIVFinite.all fun (n,e,d,_) => decide (n ≤ 45 ∧ 0 < e ∧ e < n ∧ 2 ≤ d ∧ d ≤ n)) = true ∧
  (gtTableIVFinite.filter fun (_,_,_,s) => s == .constructed).length = 5 ∧
  (gtTableIVFinite.filter fun (_,_,_,s) => s == .openExistence).length = 6 ∧
  (gtTableIVFinite.filter fun (_,_,_,s) => s == .openMustBeNonadditive).length = 3 ∧
  (∀ m, 1 ≤ m → (gtTableIVEvenFamily m).2.1 = 2^(2*m-2)) ∧
  (∀ m, 2 ≤ m → let n := (4^m-1)/3; (gtTableIVHammingFamily m).2.1 = 2^(n-2*m))

theorem gtProveQB4 : gtQB4 := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,fun _ _ => rfl,fun _ _ => rfl⟩

def gtOtherCandidates : List (Nat × Nat × Nat) :=
  [(10,24,3), (13,40,4), (21,7168,4), (24,49152,4), (22,384,6), (22,56,7), (24,24,8), (39,24,13)]

theorem gtOtherCandidatesAreNotPowers :
  (gtOtherCandidates.all fun (n,K,d) =>
    decide (n ≤ 45 ∧ 1 < K ∧ 2 < d) &&
    ((List.range 17).all fun e => K != 2^e)) = true := by decide

def gtInnerRowsAsPrinted : List (List Nat) := [[0,1,1,1,1],[1,0,1,2,3]]

def gtFiveBlockCopies : List (List Nat) :=
  (List.range 5).reverse.flatMap fun i =>
    gtInnerRowsAsPrinted.map fun g => List.replicate (5*i) 0 ++ g ++ List.replicate (5*(4-i)) 0

def gtQF1Factored : Prop :=
  gtFigure1.length = 13 ∧ gtFigure1.all (fun g => g.length == 25) = true ∧
  gtFigure1.take 10 = gtFiveBlockCopies ∧ gtRank 25 gtFigOneDual = 26 ∧
  gtRank 25 gtFigOneStabilizer = 24 ∧
  gtFigOneDual.all (gtInDual 25 gtFigOneStabilizer) = true ∧
  gtFigOneBlockDistance = 9

theorem gtProveQF1Factored : gtQF1Factored := by
  rcases gtQF1MatrixChecks with ⟨h1,h2,h3,h4,h5⟩
  exact ⟨h1,h2,by decide,h3,h4,h5,gtFigOneDistanceByBlocks⟩

def gtFirstSixStabilizer : List gtWord :=
  gtLineRows ([[0,0,1,1,1,1],[0,1,0,1,2,3]].map gtPack) ++ [(1,0)]

def gtSecondSixStabilizer : List gtWord :=
  [[0,0,0,0,1,1],[0,1,1,1,1,0],[0,2,2,2,2,2],[1,0,1,2,3,2],[2,0,2,3,1,0]].map gtPack

def gtSixSymbol (v : gtWord) (i : Fin 6) : Fin 4 :=
  ⟨(v.1 / 2 ^ i.val) % 2 + 2 * ((v.2 / 2 ^ i.val) % 2), by omega⟩

def gtSixEquivalent (C D : List gtWord) : Prop :=
  ∃ π : Equiv.Perm (Fin 6), ∃ σ : Fin 6 → Equiv.Perm (Fin 4), (∀ i, σ i 0 = 0) ∧
    (∀ z ∈ D, ∃ y ∈ C, ∀ i, gtSixSymbol z i = σ i (gtSixSymbol y (π i))) ∧
    (∀ y ∈ C, ∃ z ∈ D, ∀ i, gtSixSymbol z i = σ i (gtSixSymbol y (π i)))

def gtFirstSixCode : Prop :=
  gtStabilizerCheck gtFirstSixStabilizer 6 1 3 ∧
  (gtSpan gtFirstSixStabilizer).contains (1,0) = true ∧ gtWeight 6 (1,0) = 1

def gtSecondSixCode : Prop :=
  gtStabilizerCheck gtSecondSixStabilizer 6 1 3 ∧
  (gtSpan gtSecondSixStabilizer).contains (48,0) = true ∧ gtWeight 6 (48,0) = 2 ∧
  ¬ gtSixEquivalent (gtSpan gtFirstSixStabilizer) (gtSpan gtSecondSixStabilizer)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 9000 in
theorem gtProveFirstSixCode : gtFirstSixCode := by
  unfold gtFirstSixCode gtStabilizerCheck
  exact ⟨⟨by decide,by decide,by decide,⟨(14,0),by unfold gtAtDistance; decide⟩⟩,by decide,by decide⟩

theorem gtSecondSixNoSingletonBits :
    (gtSpan gtSecondSixStabilizer).all (fun v => decide
      (∀ i : Fin 6, gtSixSymbol v i ≠ 0 → ∃ j : Fin 6, j ≠ i ∧ gtSixSymbol v j ≠ 0)) = true := by
  decide

theorem gtTwoSixNotEquivalent :
    ¬ gtSixEquivalent (gtSpan gtFirstSixStabilizer) (gtSpan gtSecondSixStabilizer) := by
  rintro ⟨π,σ,hσ,_,h⟩
  obtain ⟨z,hz,hact⟩ := h (1,0) (by decide)
  let i := π.symm 0
  have hπ : π i = 0 := π.apply_symm_apply _
  have hnonzero : gtSixSymbol z i ≠ 0 := by
    rw [hact i, hπ]
    intro e
    have e' : σ i (gtSixSymbol (1,0) 0) = σ i 0 := e.trans (hσ i).symm
    have e'' := (σ i).injective e'
    exact (by decide : gtSixSymbol (1,0) 0 ≠ 0) e''
  have hall := List.all_eq_true.mp gtSecondSixNoSingletonBits z hz
  obtain ⟨j,hjne,hj⟩ := (of_decide_eq_true hall) i hnonzero
  have hjπ : π j ≠ 0 := by
    intro eq
    apply hjne
    exact π.injective (eq.trans hπ.symm)
  have hfirst : ∀ a : Fin 6, a ≠ 0 → gtSixSymbol (1,0) a = 0 := by decide
  rw [hact j, hfirst _ hjπ, hσ] at hj
  exact hj rfl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 9000 in
theorem gtProveSecondSixCode : gtSecondSixCode := by
  unfold gtSecondSixCode gtStabilizerCheck
  exact ⟨⟨by decide,by decide,by decide,⟨(7,0),by unfold gtAtDistance; decide⟩⟩,
    by decide,by decide,gtTwoSixNotEquivalent⟩

def gtEightCodeStabilizer : List gtWord :=
  (List.range 7).map (fun i => gtPack (gtShift [0,1,2,2,3,1,3] i ++ [0])) ++
    [gtPack (List.replicate 8 1),gtPack (List.replicate 8 2)]

def gtEightCode : Prop := gtStabilizerCheck gtEightCodeStabilizer 8 3 3

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 9000 in
theorem gtProveEightCode : gtEightCode := by
  unfold gtEightCode gtStabilizerCheck
  exact ⟨by decide,by decide,by decide,⟨(5,3),by unfold gtAtDistance; decide⟩⟩

def gtDodecaMatrix : List (List Nat) :=
  [[0,0,0,0,0,0,1,1,1,1,1,1],[0,0,0,0,0,0,2,2,2,2,2,2],
   [1,1,1,1,1,1,0,0,0,0,0,0],[2,2,2,2,2,2,0,0,0,0,0,0],
   [0,0,0,1,2,3,0,0,0,1,2,3],[0,0,0,2,3,1,0,0,0,2,3,1],
   [1,3,2,0,0,0,1,3,2,0,0,0],[2,1,3,0,0,0,2,1,3,0,0,0],
   [0,0,0,1,3,2,2,3,1,0,0,0],[0,0,0,2,1,3,1,2,3,0,0,0],
   [1,2,3,0,0,0,0,0,0,3,2,1],[3,1,2,0,0,0,0,0,0,1,3,2]]

def gtDodecaFirstShortening : List gtWord :=
  let rows := gtDodecaMatrix.map gtPack
  let one := rows[2]!
  let omega := rows[3]!
  (rows.take 2 ++ rows.drop 4).map fun w =>
    let cleared := gtPlus (if w.1 % 2 = 1 then one else (0,0))
                   (gtPlus (if w.2 % 2 = 1 then omega else (0,0)) w)
    (cleared.1 / 2, cleared.2 / 2)

def gtElevenCode : Prop := gtStabilizerCheck gtDodecaFirstShortening 11 1 5


def gtPrefixCheck : Nat → Nat → Nat → (gtWord → Bool) → Bool
  | 0,n,d,test => (gtLow n d).all test
  | _+1,0,_,test => test (0,0)
  | _+1,_+1,0,test => test (0,0)
  | h+1,n+1,d+1,test =>
    gtPrefixCheck h n (d+1) (fun (a,b) => test (2*a,2*b)) &&
    gtPrefixCheck h n d (fun (a,b) => test (2*a+1,2*b) &&
      (test (2*a,2*b+1) && test (2*a+1,2*b+1)))

theorem gtPrefixSame (h n d : Nat) (f : gtWord → Bool) :
    gtPrefixCheck h n d f = (gtLow n d).all f := by
  induction h generalizing n d f with
  | zero => rfl
  | succ h ih =>
    cases n <;> cases d <;>
      simp only [gtPrefixCheck,gtLow,ih,List.all_append,List.all_map,List.all_flatMap,
                 List.all_cons,List.all_nil,Bool.and_true,Function.comp_def]

set_option maxHeartbeats 160000000 in
theorem gtParityXor (n v w : Nat) : gtParity n (v ^^^ w) = gtParity n v ^^^ gtParity n w := by
  induction n generalizing v w with
  | zero => simp [gtParity]
  | succ n ih =>
    have h : (v ^^^ w) % 2 = (v % 2) ^^^ (w % 2) := Nat.xor_mod_two_pow (n := 1)
    simp only [gtParity, h, Nat.xor_div_two, ih, Nat.xor_assoc]
    congr 1
    rw [← Nat.xor_assoc, Nat.xor_comm (w % 2), Nat.xor_assoc]

def gtFoldedParity11 (v : Nat) : Nat :=
  gtNibbleParity (v ^^^ (v / 16 ^^^ (v / 256 % 8)))

theorem gtParity11_fold (v : Nat) : gtParity 11 v = gtFoldedParity11 v := by
  have hLast : gtParity 3 (v / 256) = gtParity 4 (v / 256 % 8) := by
    rw [show 4 = 3+1 from rfl,gtParity_split]
    have h3 : v / 256 % 8 / 2^3 = 0 := Nat.div_eq_of_lt (Nat.mod_lt _ (by decide))
    rw [h3,gtParityZeroWord,Nat.xor_zero]
    exact (gtParity_mod_pow 3 (v / 256)).symm
  rw [gtParity11_fast, hLast, gtFoldedParity11,
    ← gtParity_nibble (v ^^^ (v / 16 ^^^ v / 256 % 8)), gtParityXor, gtParityXor,
    gtParity_nibble v, gtParity_nibble (v / 16)]


set_option maxRecDepth 22000 in
theorem gtElevenLowNibble : gtNoBadWords gtDodecaFirstShortening 11 1 5 = true := by
  change (gtLow 11 4).all (fun w => ! gtInDual 11 gtDodecaFirstShortening w ||
    (gtSpan gtDodecaFirstShortening).contains w) = true
  rw [← gtPrefixSame 4 11 4]
  simp only [gtInDual, gtTr, gtParity11_fold]
  decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem gtProveElevenCode : gtElevenCode := by
  unfold gtElevenCode gtStabilizerCheck
  exact ⟨by decide,by decide,gtElevenLowNibble,⟨(31,0),by unfold gtAtDistance; decide⟩⟩

def gtHammingFiveRows : List (List Nat) :=
  [[0,1,1,1,1],[1,0,1,2,3],[0,2,2,2,2],[2,0,2,3,1]]

def gtRepetitionLift (v : List Nat) : gtWord :=
  let x := v[4]!
  gtPack (v.take 4 ++ [2*(x/2),x])

def gtConcatenatedSixStabilizer : List gtWord :=
  gtPack [0,0,0,0,1,1] :: gtHammingFiveRows.map gtRepetitionLift

def gtQuotientRepetition (a b : Fin 4) : Nat :=
  (a.val ^^^ b.val) % 2 + 2*(a.val/2)

def gtRepetitionQuotientCheck : Prop :=
  (∀ a b : Fin 4, gtTr 2 (gtPack [1,1]) (gtPack [a.val,b.val]) = 0 ↔
    a.val/2 = b.val/2) ∧
  (∀ a b : Fin 4, a.val/2 = b.val/2 →
    let x := gtQuotientRepetition a b
    (a.val,b.val) = (2*(x/2),x) ∨ (a.val,b.val) = (2*(x/2) ^^^ 1,x ^^^ 1))

def gtSecondViaConcatenation : Prop :=
  gtRepetitionQuotientCheck ∧
  ((gtSpan gtConcatenatedSixStabilizer).all (gtSpan gtSecondSixStabilizer).contains = true) ∧
  ((gtSpan gtSecondSixStabilizer).all (gtSpan gtConcatenatedSixStabilizer).contains = true)

theorem gtProveSecondViaConcatenation : gtSecondViaConcatenation := by
  unfold gtSecondViaConcatenation gtRepetitionQuotientCheck
  decide

def gtSixClassification : Prop :=
  ∀ M : List gtWord,
    (∀ v ∈ M, v.1 < 2^6 ∧ v.2 < 2^6) → gtStabilizerCheck M 6 1 3 →
    gtSixEquivalent (gtSpan M) (gtSpan gtFirstSixStabilizer) ∨
    gtSixEquivalent (gtSpan M) (gtSpan gtSecondSixStabilizer)

def gtPureSixEnumeratorImpossible : Prop :=
  ¬ ∃ a3 a4 a5 a6 s1 : ℤ,
    0 ≤ a3 ∧ 0 ≤ a4 ∧ 0 ≤ a5 ∧ 0 ≤ a6 ∧ 0 ≤ s1 ∧
    a3 + a4 + a5 + a6 = 31 ∧
    18 + 6*a3 + 2*a4 - 2*a5 - 6*a6 = 0 ∧
    135 + 3*a3 - 9*a4 - 5*a5 + 15*a6 = 0 ∧
    (1 + a4 + a6 = 16 ∨ 1 + a4 + a6 = 32) ∧
    32*s1 = 18 - 6*a3 + 2*a4 + 2*a5 - 6*a6

theorem gtProvePureSixEnumeratorImpossible : gtPureSixEnumeratorImpossible := by
  rintro ⟨a3,a4,a5,a6,s1,h3,h4,h5,h6,hs,hm,hA,hB,hpar,hS⟩
  rcases hpar with hpar | hpar <;> omega

def gtNoteITwelveRows : List gtWord := gtLineRows <| List.map gtPack
  [[0,0,0,0,0,0,1,1,1,1,1,1], [0,0,1,1,1,1,0,0,1,1,2,2],
   [0,1,0,1,2,3,0,1,0,2,1,2], [1,0,0,1,3,2,0,1,2,0,2,1]]

def gtNoteIFourteenRows : List gtWord := gtLineRows <| List.map gtPack
  [[0,0,0,0,0,0,1,1,1,1,1,1,1,1], [0,0,1,1,1,1,0,0,0,0,1,1,1,1],
   [0,1,0,1,2,3,0,1,2,3,0,1,2,3], [1,0,0,1,3,2,0,1,3,2,1,0,2,3]]

def gtNoteITwelveCode : Prop := gtStabilizerCheck gtNoteITwelveRows 12 4 4

def gtNoteIFourteenCode : Prop := gtStabilizerCheck gtNoteIFourteenRows 14 6 4

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
theorem gtNoteITwelveLow : gtNoBadWords gtNoteITwelveRows 12 4 4 = true := by
  change (gtLow 12 3).all (fun w => ! gtInDual 12 gtNoteITwelveRows w ||
    (gtSpan gtNoteITwelveRows).contains w) = true
  rw [← gtPrefixSame 4 12 3]
  decide

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
theorem gtNoteIFourteenLow : gtNoBadWords gtNoteIFourteenRows 14 6 4 = true := by
  change (gtLow 14 3).all (fun w => ! gtInDual 14 gtNoteIFourteenRows w ||
    (gtSpan gtNoteIFourteenRows).contains w) = true
  rw [← gtPrefixSame 5 14 3]
  decide

set_option maxRecDepth 5000 in
theorem gtProveNoteITwelve : gtNoteITwelveCode := by
  unfold gtNoteITwelveCode gtStabilizerCheck
  exact ⟨by decide,by decide,gtNoteITwelveLow,⟨(15,0),by unfold gtAtDistance; decide⟩⟩

set_option maxRecDepth 5000 in
theorem gtProveNoteIFourteen : gtNoteIFourteenCode := by
  unfold gtNoteIFourteenCode gtStabilizerCheck
  exact ⟨by decide,by decide,gtNoteIFourteenLow,⟨(15,0),by unfold gtAtDistance; decide⟩⟩

def gtNoteIInputOne : List gtWord :=
  gtLineRows [gtPack [1,1,1,1,1,1]]

def gtNoteIInputTwo : List gtWord := gtLineRows <| List.map gtPack
  [[0,0,3,3,2,2],[0,1,0,3,3,1],[1,0,0,3,1,3]]

def gtNoteIStack (a b : gtWord) : gtWord := (a.1 + 64*b.1,a.2 + 64*b.2)

def gtNoteIJoined : List gtWord :=
  (gtNoteIInputTwo.map fun a => gtNoteIStack a a) ++
  (gtNoteIInputOne.map fun b => gtNoteIStack (0,0) b)

def gtNoteILayout : List (Nat × Nat) :=
  [(0,1),(1,1),(2,3),(3,3),(4,2),(5,2),(8,3),(9,3),(6,3),(7,3),(10,3),(11,3)]

def gtNoteIRecode (w : gtWord) : gtWord :=
  gtPack (gtNoteILayout.map fun (i,s) =>
    gtFieldMul s ((w.1 / 2^i)%2 + 2*((w.2 / 2^i)%2)))

def gtNoteIConstructed : Prop :=
  gtStabilizerCheck gtNoteIInputOne 6 4 2 ∧
  gtStabilizerCheck gtNoteIInputTwo 6 0 4 ∧
  gtNoBadWords gtNoteIInputOne 6 0 2 = true ∧
  (gtSpan gtNoteIInputOne).all (gtSpan gtNoteIInputTwo).contains = true ∧
  ((gtSpan gtNoteIJoined).all fun w =>
    ((gtSpan gtNoteITwelveRows).map gtNoteIRecode).contains w) = true ∧
  (((gtSpan gtNoteITwelveRows).map gtNoteIRecode).all fun w =>
    (gtSpan gtNoteIJoined).contains w) = true

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 22000 in
theorem gtProveNoteIConstructed : gtNoteIConstructed := by
  unfold gtNoteIConstructed gtStabilizerCheck
  exact ⟨⟨by decide,by decide,by decide,⟨(3,0),by unfold gtAtDistance; decide⟩⟩,
    ⟨by decide,by decide,by decide,⟨(3,15),by unfold gtAtDistance; decide⟩⟩,
    by decide,by decide,by decide,by decide⟩

def gtPeriodSixStatement : Prop := gtReportedPeriodSix = true

def gtCodeWithDistanceAtLeast (M : List gtWord) (n k d : Nat) : Prop :=
  (∀ w ∈ M, w.1 < 2^n ∧ w.2 < 2^n) ∧
  gtIsSelfOrthogonal n M = true ∧ gtRank n M = n-k ∧ gtNoBadWords M n k d = true

def gtSixEarliestFailureOfPurity : Prop :=
  ∀ n k d : Nat, 1 ≤ n → n < 6 → k ≤ n → 1 ≤ d →
    (∃ M, gtCodeWithDistanceAtLeast M n k d) →
    ∃ N, gtCodeWithDistanceAtLeast N n k d ∧ gtNoBadWords N n 0 d = true


def gtBoundsDodecaMatrix : List (List Nat) :=
  [[0,0,0,0,0,0,1,1,1,1,1,1],
   [0,0,0,0,0,0,2,2,2,2,2,2],
   [1,1,1,1,1,1,0,0,0,0,0,0],
   [2,2,2,2,2,2,0,0,0,0,0,0],
   [0,0,0,1,2,3,0,0,0,1,2,3],
   [0,0,0,2,3,1,0,0,0,2,3,1],
   [1,3,2,0,0,0,1,3,2,0,0,0],
   [2,1,3,0,0,0,2,1,3,0,0,0],
   [0,0,0,1,3,2,2,3,1,0,0,0],
   [0,0,0,2,1,3,1,2,3,0,0,0],
   [1,2,3,0,0,0,0,0,0,3,2,1],
   [3,1,2,0,0,0,0,0,0,1,3,2]]

def gtDodecaRows : List gtWord := gtBoundsDodecaMatrix.map gtPack

def gtDodecaGen : List Nat := [2,1,0,1,0,0,1,0,0,1,0,1]

def gtDodecaCyclic : List gtWord := gtCyclicRows 12 [gtDodecaGen]

def gtDodecaEnumerate : List Nat :=
  let weights := (gtSpan gtDodecaRows).map (gtWeight 12)
  (List.range 13).map fun j => weights.count j

def gtDodecaMatrixClaim : Prop :=
  gtRank 12 gtDodecaRows = 12 ∧ gtIsSelfOrthogonal 12 gtDodecaRows = true ∧
  gtDodecaEnumerate = [1,0,0,0,0,0,396,0,1485,0,1980,0,234]

theorem gtProveDodecaMatrix : gtDodecaMatrixClaim := by
  unfold gtDodecaMatrixClaim
  decide +kernel

def gtDodecaPerm : List Nat := [0,4,8,1,9,5,7,11,3,2,10,6]

def gtDodecaSymbols : List (List Nat) :=
  [[0,2,3,1],[0,1,2,3],[0,3,1,2],[0,3,2,1],
   [0,2,1,3],[0,1,3,2],[0,1,3,2],[0,2,1,3],
   [0,3,2,1],[0,2,3,1],[0,3,1,2],[0,1,2,3]]

def gtDodecaLetter (w : gtWord) (i : Nat) : Nat :=
  ((w.1 >>> i) &&& 1) + 2 * ((w.2 >>> i) &&& 1)

def gtDodecaTransform (p : List Nat) (maps : List (List Nat)) (w : gtWord) : gtWord :=
  (List.range 12).foldl (fun (a,b) i =>
    let u := (maps[i]?.getD [])[gtDodecaLetter w i]?.getD 0
    let j := p[i]?.getD 0
    (a ||| ((u &&& 1) <<< j), b ||| ((u >>> 1) <<< j))) (0,0)

def gtDodecaIsoClaim : Prop :=
  ∃ p : List Nat, ∃ maps : List (List Nat),
    p.Perm (List.range 12) ∧ maps.length = 12 ∧
    (∀ m ∈ maps, m.Perm [0,1,2,3] ∧ m[0]?.getD 1 = 0) ∧
    let transformed := gtDodecaRows.map (gtDodecaTransform p maps)
    let target := gtSpan gtDodecaCyclic
    transformed.all target.contains = true ∧
    gtRank 12 transformed = 12 ∧ gtRank 12 gtDodecaCyclic = 12

theorem gtProveDodecaIso : gtDodecaIsoClaim := by
  refine ⟨gtDodecaPerm, gtDodecaSymbols, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · change ∀ m ∈ [[0,2,3,1],[0,1,2,3],[0,3,1,2],[0,3,2,1],
                  [0,2,1,3],[0,1,3,2],[0,1,3,2],[0,2,1,3],
                  [0,3,2,1],[0,2,3,1],[0,3,1,2],[0,1,2,3]],
               m.Perm [0,1,2,3] ∧ m[0]?.getD 1 = 0
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide
  · decide +kernel



def gtFiveQubitLP (K : ℝ) (a0 a1 a2 a3 a4 a5 : ℝ) : Prop :=
  a0 = 1 ∧ 0 ≤ a1 ∧ 0 ≤ a2 ∧ 0 ≤ a3 ∧
  K*(a0+a1+a2+a3+a4+a5) = 32 ∧
  K*(15*a0+11*a1+7*a2+3*a3-a4-5*a5) = 32*a1 ∧
  0 ≤ a0-a1+a2-a3+a4-a5

theorem gtFiveQubitLPBound {K a0 a1 a2 a3 a4 a5 : ℝ}
    (hK : 2 ≤ K) (h : gtFiveQubitLP K a0 a1 a2 a3 a4 a5) : K ≤ 6 := by
  rcases h with ⟨h0,h1,h2,h3,hMass,hMatch,hShadow⟩
  have hSlope : 0 ≤ (16*K-32)*a1 := mul_nonneg (by linarith) h1
  have h2Term : 0 ≤ K*a2 := mul_nonneg (by linarith) h2
  have h3Term : 0 ≤ K*a3 := mul_nonneg (by linarith) h3
  have hS : 0 ≤ K*(a0-a1+a2-a3+a4-a5) := mul_nonneg (by linarith) hShadow
  rw [h0] at hMass hMatch hS
  linarith [show K*(1-a1+a2-a3+a4-a5) =
    K-K*a1+K*a2-K*a3+K*a4-K*a5 by ring,
    show K*(1+a1+a2+a3+a4+a5) = K+K*a1+K*a2+K*a3+K*a4+K*a5 by ring,
    show K*(15*1+11*a1+7*a2+3*a3-a4-5*a5) =
      15*K+11*K*a1+7*K*a2+3*K*a3-K*a4-5*K*a5 by ring,
    show (16*K-32)*a1 = 16*K*a1-32*a1 by ring]

def gtQFiveSevenImpossible : Prop :=
  ¬ ∃ a0 a1 a2 a3 a4 a5 : ℝ, gtFiveQubitLP 7 a0 a1 a2 a3 a4 a5

theorem gtProveFiveSevenImpossible : gtQFiveSevenImpossible := by
  rintro ⟨a0,a1,a2,a3,a4,a5,h⟩
  have hb := gtFiveQubitLPBound (K := 7) (by norm_num) h
  norm_num at hb

lemma gbZeroWeightInterior {n : ℕ} (w : gbWord n) : gbWeight w=0 ↔ w=0 := by
  constructor
  · intro h
    funext i
    by_contra no
    change w i ≠ 0 at no
    have lin : i ∈ (Finset.univ.filter (fun j => w j ≠ 0)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,no⟩
    exact (Finset.card_pos.mpr ⟨i,lin⟩).ne' h
  · rintro rfl
    simp [gbWeight]

lemma gbFourZeroEnumerator {n : ℕ} (C : gbWords n) (hc : gbAdditive C) :
    gbWeightEnumerator C 4 0 = 4^n := by
  classical
  rw [gbWeightEnumerator, Finset.sum_eq_single 0]
  · simp [(gbZeroWeightInterior (0 : gbWord n)).2 rfl]
  · intro x hx h0
    have hw : gbWeight x ≠ 0 := fun z => h0 ((gbZeroWeightInterior x).1 z)
    rw [zero_pow hw,mul_zero]
  · exact fun h => False.elim (h hc.1)

lemma gbDualCardAll {n : ℕ} (C : gbWords n) (hc : gbAdditive C) :
    C.card * (gbDual C).card = 4^n := by
  have h := gbMacWilliams C hc 1 1
  norm_num [show 1+3*(1:ℚ)=4 by norm_num, gbFourZeroEnumerator C hc] at h
  unfold gbWeightEnumerator at h
  simp only [one_pow,mul_one,Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

def qcoreDualCount : Prop := ∀ (n k : ℕ) (C : gbWords n), gbAdditive C →
    C.card=2^k → gbAdditive (gbDual C) ∧ k ≤ 2*n ∧ (gbDual C).card=2^(2*n-k)

theorem qcoreProveDualCount : qcoreDualCount := by
  intro n k C hc hk
  have total := gbDualCardAll C hc
  have cube : (4:ℕ)^n=2^(2*n) := by rw [pow_mul]; rfl
  have bound : C.card ≤ 4^n := by
    have le := Finset.card_le_card (Finset.subset_univ C)
    simpa [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card] using le
  have hkb : k ≤ 2*n := by
    rw [hk,cube] at bound
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).1 bound
  have hd : (gbDual C).card=2^(2*n-k) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2))
    rw [←hk,total,cube,hk,←pow_add]
    congr 1
    omega
  refine ⟨⟨?_,?_⟩,hkb,hd⟩
  · rw [gbMemDual]
    intro v hv
    simp [gbDot,gbTracePair]
  · intro u hu v hv
    rw [gbMemDual] at hu hv ⊢
    intro w hw
    have e1 := hu w hw
    have e2 := hv w hw
    have ht : gbDot (u+v) w=gbDot u w+gbDot v w := by
      unfold gbDot gbTracePair
      rw [←Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      change ((u i).1+(v i).1)*(w i).2+((u i).2+(v i).2)*(w i).1=_
      ring
    rw [ht,e1,e2,add_zero]


noncomputable def gqAxis (n : ℕ) (a : Bool) : gbWords n :=
  Finset.univ.image (fun b : GqBinary n => fun i => if a then (b i,0) else (0,b i))

lemma gqAxisFacts (n : ℕ) (a : Bool) :
    gbAdditive (gqAxis n a) ∧ gbSelfOrthogonal (gqAxis n a) ∧ (gqAxis n a).card=2^n := by
  classical
  cases a <;>
    simp only [gqAxis,Bool.false_eq_true, ↓reduceIte, Finset.mem_image, Finset.mem_univ,
      true_and, gbAdditive, gbSelfOrthogonal]
  · constructor
    · refine ⟨?_,?_⟩
      · exact ⟨0,rfl⟩
      · rintro x ⟨u,rfl⟩ y ⟨v,rfl⟩
        exact ⟨u+v,rfl⟩
    · constructor
      · rintro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨u,_,rfl⟩ := hx
        rw [gbMemDual]
        intro y hy
        rw [Finset.mem_image] at hy
        obtain ⟨v,_,rfl⟩ := hy
        simp [gbDot,gbTracePair]
      · rw [Finset.card_image_of_injective]
        · simp [Fintype.card_fun,ZMod.card]
        · intro u v h
          funext i
          exact congrArg Prod.snd (congrFun h i)
  · constructor
    · refine ⟨?_,?_⟩
      · exact ⟨0,rfl⟩
      · rintro x ⟨u,rfl⟩ y ⟨v,rfl⟩
        exact ⟨u+v,rfl⟩
    · constructor
      · rintro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨u,_,rfl⟩ := hx
        rw [gbMemDual]
        intro y hy
        rw [Finset.mem_image] at hy
        obtain ⟨v,_,rfl⟩ := hy
        simp [gbDot,gbTracePair]
      · rw [Finset.card_image_of_injective]
        · simp [Fintype.card_fun,ZMod.card]
        · intro u v h
          funext i
          exact congrArg Prod.fst (congrFun h i)

noncomputable def qcoreIso : Prop := ∀ n k : ℕ, ∀ C : gbWords n,
    gbAdditive C → gbSelfOrthogonal C → C.card=2^k →
      k≤n ∧ ∀ a, gbAdditive (gqAxis n a) ∧ gbSelfOrthogonal (gqAxis n a) ∧ (gqAxis n a).card=2^n

theorem qcoreProveIso : qcoreIso := by
  intro n k C ha hs hk
  obtain ⟨_,hk2,hdual⟩ := qcoreProveDualCount n k C ha hk
  have count := Finset.card_le_card hs
  rw [hk,hdual] at count
  have exponents := (Nat.pow_le_pow_iff_right (by decide : 1<2)).1 count
  exact ⟨by omega,gqAxisFacts n⟩

noncomputable def qcoreOrbits : Prop := ∀ (n k : ℕ) (S : Submodule GqBit (GqError n)),
  k≤n → Module.finrank GqBit S=n-k → gqIsotropic S →
  (∀ χ ψ, gqCharacter S χ → gqCharacter S ψ →
    ∃ e : GqError n, ∀ s : Fin 4 × GqError n, s.2∈S → ψ s=gqPhase (gqSymp e s.2)*χ s) ∧
  ∀ χ, gqCharacter S χ → ∃ B : Fin (2^k) → GqVector n,
    gqOrthBasis B ∧ gqSpans (gqEigenspace S χ) B

def gqPureB {n K : ℕ} (B : Fin K → GqVector n) (Es : Finset (GqError n)) : Prop :=
  ∀ e∈Es, ∀ f∈Es, e≠f → ∀ i j,
    gqInner (gqPauli e (B i)) (gqPauli f (B j))=0

def gqNondegenerateB {n K : ℕ} (B : Fin K → GqVector n) (Es : Finset (GqError n)) : Prop :=
  LinearIndependent ℂ (fun p : Es × Fin K => gqPauli p.1 (B p.2))

def gqAllPhases {n : ℕ} (Es : Finset (GqError n)) : Set (Fin 4 × GqError n) :=
  {e | e.2∈Es}

def qcorePureVsNondegenerate : Prop :=
  (∀ (n K : ℕ) (B : Fin K → GqVector n) (Es : Finset (GqError n)),
    0<K → gqOrthBasis B → gqCorrects B (gqAllPhases Es) →
    gqPureB B Es → gqNondegenerateB B Es) ∧
  (∀ (n K : ℕ) (B : Fin K → GqVector n) (Es : Finset (GqError n))
    (S : Submodule GqBit (GqError n)) (χ : Fin 4 × GqError n → ℂ),
    0<K → gqOrthBasis B → gqCorrects B (gqAllPhases Es) → gqIsotropic S →
    gqCharacter S χ → gqSpans (gqEigenspace S χ) B →
    (gqPureB B Es ↔ gqNondegenerateB B Es)) ∧
  ∃ (n K : ℕ) (B : Fin K → GqVector n) (Es : Finset (GqError n)),
    0<K ∧ gqOrthBasis B ∧ gqCorrects B (gqAllPhases Es) ∧
      gqNondegenerateB B Es ∧ ¬ gqPureB B Es

def gqPureDetectionB {n K : ℕ} (B : Fin K → GqVector n) (d : ℕ) : Prop :=
  ∀ u : GqError n, u≠0 → gqWeight u<d → ∀ i j,
    gqInner (B i) (gqPauli u (B j))=0

def qcorePureField : Prop := ∀ (n k d : ℕ)
    (C : Submodule GqBit (GqWord n)) (χ : Fin 4 × GqError n → ℂ)
    (B : Fin (2^(n-k)) → GqVector n),
  k≤n → 0<d → Nat.card C=2^k → (∀ c ∈ C, gqFieldDualMem C c) →
  (∀ c, gqFieldDualMem C c → c∉C → d≤gqFieldWeight c) →
  let S := C.comap (gqLinearPhi n)
  gqCharacter S χ → gqOrthBasis B → gqSpans (gqEigenspace S χ) B →
    (gqPureDetectionB B d ↔ ∀ c, gqFieldDualMem C c → c≠0 → d≤gqFieldWeight c)



noncomputable def gclEta : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℝ)

noncomputable def gclCoefficientRing : Subalgebra ℚ ℂ :=
  Algebra.adjoin ℚ ({gclEta} : Set ℂ)

theorem gclEtaSq : gclEta ^ 2 = Complex.I := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (2 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [gclEta, div_pow, hsq]
  linear_combination (1 / 2 : ℂ) * Complex.I_sq

theorem gclIMem : Complex.I ∈ gclCoefficientRing := by
  have h : gclEta ∈ gclCoefficientRing := Algebra.subset_adjoin (by simp)
  simpa only [gclEtaSq] using gclCoefficientRing.pow_mem h 2

noncomputable def gclRationalCircle (t : ℚ) : ℂ :=
  (((1 - t^2) / (1 + t^2) : ℚ) : ℂ) +
    (((2*t) / (1 + t^2) : ℚ) : ℂ) * Complex.I

theorem gclCircleCoeff (t : ℚ) : gclRationalCircle t ∈ gclCoefficientRing :=
  gclCoefficientRing.add_mem (gclCoefficientRing.algebraMap_mem _)
    (gclCoefficientRing.mul_mem (gclCoefficientRing.algebraMap_mem _) gclIMem)

theorem gclPositiveSquare (t : ℝ) : 0 < 1 + t^2 := by positivity

theorem gclCircleRe (t : ℚ) : (gclRationalCircle t).re = (1-(t:ℝ)^2)/(1+(t:ℝ)^2) := by
  simp only [gclRationalCircle, Complex.add_re, Complex.mul_re, Complex.ratCast_re,
    Complex.ratCast_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  push_cast
  rfl

theorem gclCircleIm (t : ℚ) : (gclRationalCircle t).im = 2*(t:ℝ)/(1+(t:ℝ)^2) := by
  simp only [gclRationalCircle, Complex.add_im, Complex.mul_im, Complex.ratCast_re,
    Complex.ratCast_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
  push_cast
  rfl

theorem gclCircleUnit (t : ℚ) : gclRationalCircle t * star (gclRationalCircle t) = 1 := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.one_re, gclCircleRe, gclCircleIm]
    field_simp [(gclPositiveSquare (t : ℝ)).ne']
    ring
  · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_im]
    ring

theorem gclCircleDecode (t : ℚ) :
    (gclRationalCircle t).im / (1 + (gclRationalCircle t).re) = (t : ℝ) := by
  rw [gclCircleIm, gclCircleRe]
  have h := (gclPositiveSquare (t : ℝ)).ne'
  have e : 1 + (1 - (t:ℝ)^2)/(1+(t:ℝ)^2) = 2/(1+(t:ℝ)^2) := by
    field_simp [h]
    ring
  rw [e]
  field_simp [h]

theorem gclCircleInjective : Function.Injective gclRationalCircle := by
  intro s t h
  have e := congrArg (fun z : ℂ => z.im / (1 + z.re)) h
  change (gclRationalCircle s).im / (1 + (gclRationalCircle s).re) =
    (gclRationalCircle t).im / (1 + (gclRationalCircle t).re) at e
  rw [gclCircleDecode, gclCircleDecode] at e
  exact_mod_cast e

open scoped Matrix

noncomputable def gclComplexNormalizer {N : Type} [Fintype N] [DecidableEq N]
    (E : Set (Matrix N N ℂ)) : Set (Matrix N N ℂ) :=
  {U | U * Uᴴ = 1 ∧ (∀ i j, U i j ∈ gclCoefficientRing) ∧
    ∀ A, U * A * Uᴴ ∈ E ↔ A ∈ E}

theorem gclScalarFixes {N : Type} [Fintype N] [DecidableEq N] (t : ℚ) (A : Matrix N N ℂ) :
    (gclRationalCircle t • (1 : Matrix N N ℂ)) * A *
      (gclRationalCircle t • (1 : Matrix N N ℂ))ᴴ = A := by
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, one_mul,
    Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, gclCircleUnit, one_smul]

theorem gclScalarIn {N : Type} [Fintype N] [DecidableEq N]
    (E : Set (Matrix N N ℂ)) (t : ℚ) :
    gclRationalCircle t • (1 : Matrix N N ℂ) ∈ gclComplexNormalizer E := by
  refine ⟨?_,?_,?_⟩
  · simpa only [mul_one] using gclScalarFixes t (1 : Matrix N N ℂ)
  · intro i j
    by_cases h : i = j
    · subst j
      simpa [Matrix.smul_apply] using gclCircleCoeff t
    · simp [Matrix.smul_apply, h, gclCoefficientRing.zero_mem]
  · intro A
    rw [gclScalarFixes]

theorem gclNormalizerInfinite {N : Type} [Fintype N] [DecidableEq N] [Nonempty N]
    (E : Set (Matrix N N ℂ)) : Infinite (gclComplexNormalizer E : Type) := by
  let f (t : ℕ) : (gclComplexNormalizer E : Type) :=
    ⟨gclRationalCircle (t : ℚ) • (1 : Matrix N N ℂ), gclScalarIn E (t : ℚ)⟩
  apply Infinite.of_injective f
  intro s t h
  obtain ⟨i⟩ := (inferInstance : Nonempty N)
  have e := congrArg (fun m : (gclComplexNormalizer E : Type) => m.val i i) h
  have eq : (s : ℚ) = (t : ℚ) := gclCircleInjective (by simpa [f, Matrix.smul_apply] using e)
  exact_mod_cast eq

theorem gclNormalizerNotFinite {N : Type} [Fintype N] [DecidableEq N] [Nonempty N]
    (E : Set (Matrix N N ℂ)) : ¬ (gclComplexNormalizer E).Finite := by
  intro h
  have := h.to_subtype
  exact (gclNormalizerInfinite E).false

abbrev GclErrorLinear (n : ℕ) := GqError n ≃ₗ[GqBit] GqError n

def gclSymplectic (n : ℕ) : Subgroup (GclErrorLinear n) where
  carrier := {f | ∀ u v, gqSymp (f u) (f v) = gqSymp u v}
  one_mem' := by intro u v; rfl
  mul_mem' := by
    intro f g hf hg u v
    change ∀ a b, gqSymp (f a) (f b) = gqSymp a b at hf
    change ∀ a b, gqSymp (g a) (g b) = gqSymp a b at hg
    change gqSymp (f (g u)) (f (g v)) = gqSymp u v
    rw [hf,hg]
  inv_mem' := by
    intro f hf u v
    change ∀ a b, gqSymp (f a) (f b) = gqSymp a b at hf
    change gqSymp (f.symm u) (f.symm v) = gqSymp u v
    simpa only [f.apply_symm_apply] using (hf (f.symm u) (f.symm v)).symm

def gclPlusQuadratic {n : ℕ} (u : GqError n) : GqBit := gqDot u.1 u.2

def gclOrthogonalPlus (n : ℕ) : Subgroup (GclErrorLinear n) where
  carrier := {f | ∀ u, gclPlusQuadratic (f u) = gclPlusQuadratic u}
  one_mem' := by intro u; rfl
  mul_mem' := by
    intro f g hf hg u
    change ∀ a, gclPlusQuadratic (f a) = gclPlusQuadratic a at hf
    change ∀ a, gclPlusQuadratic (g a) = gclPlusQuadratic a at hg
    change gclPlusQuadratic (f (g u)) = gclPlusQuadratic u
    rw [hf,hg]
  inv_mem' := by
    intro f hf u
    change ∀ a, gclPlusQuadratic (f a) = gclPlusQuadratic a at hf
    change gclPlusQuadratic (f.symm u) = gclPlusQuadratic u
    simpa only [f.apply_symm_apply] using (hf (f.symm u)).symm

noncomputable def gclRealPauli {n : ℕ} (p : Bool) (u : GqError n) :
    Matrix (GqBinary n) (GqBinary n) ℝ :=
  fun x y => (if p then -1 else 1) *
    if x + u.1 = y then (if gqDot u.2 y = 0 then 1 else -1) else 0

noncomputable def gclEReal (n : ℕ) : Subgroup (Matrix.unitaryGroup (GqBinary n) ℝ) :=
  Subgroup.closure {U | ∃ p : Bool, ∃ u : GqError n, U.val = gclRealPauli p u}

noncomputable def gclLReal (n : ℕ) : Subgroup (Matrix.unitaryGroup (GqBinary n) ℝ) :=
  Subgroup.normalizer (gclEReal n)

noncomputable def gclRealQuotient (n : ℕ) : Prop := by
  letI : ((gclEReal n).subgroupOf (gclLReal n)).Normal := by
    unfold gclLReal
    infer_instance
  exact Nonempty ((gclLReal n ⧸ (gclEReal n).subgroupOf (gclLReal n)) ≃* gclOrthogonalPlus n)

open scoped BigOperators

noncomputable def gclPrintedCliffordReal : Prop :=
  ∀ n : ℕ, 1 ≤ n → gclRealQuotient n ∧
    Nat.card (gclLReal n : Type) = 2 * Nat.card (gclOrthogonalPlus n : Type) * 2^(2*n) ∧
    Nat.card (gclLReal n : Type) = 2^(n^2+n+2) * (2^n-1) * ∏ j ∈ Finset.Ico 1 n, (4^j-1)

noncomputable def gclRealHadAt {n : ℕ} (i : Fin n) : Matrix (GqBinary n) (GqBinary n) ℝ :=
  fun x y => if ∀ j, j ≠ i → x j = y j then
    (if x i ≠ 0 ∧ y i ≠ 0 then -1 else 1) / Real.sqrt 2 else 0

def gclQuadraticBinary {n : ℕ} (q : GqBinary n → GqBit) : Prop :=
  q 0 = 0 ∧ ∃ B : GqBinary n →ₗ[GqBit] (GqBinary n →ₗ[GqBit] GqBit),
    ∀ x y, q (x+y) = q x + q y + B x y

noncomputable def gclRealGateGeneration : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    gclLReal n = Subgroup.closure {U | U ∈ gclEReal n ∨
      (∃ i : Fin n, U.val = gclRealHadAt i) ∨
      ∃ q : GqBinary n → GqBit, gclQuadraticBinary q ∧
        U.val = Matrix.diagonal (fun x => (-1 : ℝ) ^ (q x).val)}

noncomputable def gclPrintedComplexOrder : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Nat.card (gclComplexNormalizer (gqErrorMatrices n) : Type) =
      8 * Nat.card (gclSymplectic n : Type) * 2^(2*n) ∧
    Nat.card (gclComplexNormalizer (gqErrorMatrices n) : Type) =
      2^(n^2+2*n+3) * ∏ j ∈ Finset.Icc 1 n, (4^j-1)

theorem gclRefutePrintedComplexOrder : ¬ gclPrintedComplexOrder := by
  intro h
  have h1 := (h 1 (by decide)).2
  have := gclNormalizerInfinite (gqErrorMatrices 1)
  rw [Nat.card_eq_zero_of_infinite] at h1
  have hf : (Finset.Icc 1 1 : Finset ℕ) = {1} := by ext j; simp
  rw [hf,Finset.prod_singleton] at h1
  norm_num at h1

def gclMovesCode {n : ℕ} (T : GqVector n → GqVector n)
    (Q R : GqVector n → Prop) : Prop :=
  ∀ w, R w ↔ ∃ v, Q v ∧ T v = w

def gclStandardCode (n k : ℕ) (v : GqVector n) : Prop :=
  ∀ x, (∃ j : Fin n, k ≤ j.val ∧ x j ≠ 0) → v x = 0

noncomputable def gclCliffordEncoding : Prop :=
  (∀ n (S T : Submodule GqBit (GqError n)), gqIsotropic S → gqIsotropic T →
    Module.finrank GqBit S = Module.finrank GqBit T →
    ∃ f : gclSymplectic n, ∀ v, v ∈ S ↔ f.val v ∈ T) ∧
  (∀ n (S : Submodule GqBit (GqError n)) (χ ψ : Fin 4 × GqError n → ℂ),
    gqIsotropic S → gqCharacter S χ → gqCharacter S ψ →
    ∃ e : Fin 4 × GqError n, gclMovesCode (gqPauliPhase e.1 e.2)
      (gqEigenspace S χ) (gqEigenspace S ψ)) ∧
  (∀ n k (S T : Submodule GqBit (GqError n)) (χ ψ : Fin 4 × GqError n → ℂ),
    k ≤ n → gqIsotropic S → gqIsotropic T →
    Module.finrank GqBit S = n-k → Module.finrank GqBit T = n-k →
    gqCharacter S χ → gqCharacter T ψ →
    ∃ U ∈ gclComplexNormalizer (gqErrorMatrices n),
      gclMovesCode U.mulVec (gqEigenspace S χ) (gqEigenspace T ψ)) ∧
  (∀ n k (S : Submodule GqBit (GqError n)) (χ : Fin 4 × GqError n → ℂ),
    k ≤ n → gqIsotropic S → Module.finrank GqBit S = n-k → gqCharacter S χ →
    ∃ U ∈ gclComplexNormalizer (gqErrorMatrices n),
      ∃ V ∈ gclComplexNormalizer (gqErrorMatrices n), U ≠ V ∧
        gclMovesCode U.mulVec (gclStandardCode n k) (gqEigenspace S χ) ∧
        gclMovesCode V.mulVec (gclStandardCode n k) (gqEigenspace S χ))

abbrev GclMat (n : ℕ) := Matrix (GqBinary n) (GqBinary n) ℂ
abbrev GclFull (n : ℕ) := ↥(gclComplexNormalizer (gqErrorMatrices n))

def gclCosetMate {n : ℕ} (A B : GclMat n) : Prop :=
  ∃ j : Fin 8, ∃ P ∈ gqErrorMatrices n, B = (gclEta ^ j.val) • (P*A)

theorem gclNoFiniteCosets (n : ℕ) (R : Finset (GclMat n)) :
    ¬ ∀ B ∈ gclComplexNormalizer (gqErrorMatrices n), ∃ A ∈ R, gclCosetMate A B := by
  intro covers
  let f : Fin 8 × (Fin 4 × GqError n) × ↑R → GclMat n := fun (j,e,A) =>
    (gclEta ^ j.val) • (gqPauliMatrix e.1 e.2 * A.val)
  have incl : gclComplexNormalizer (gqErrorMatrices n) ⊆ Set.range f := by
    intro B hB
    obtain ⟨A,hA,j,P,⟨e,rfl⟩,rfl⟩ := covers B hB
    exact ⟨(j,e,⟨A,hA⟩),rfl⟩
  exact gclNormalizerNotFinite (gqErrorMatrices n) ((Set.finite_range f).subset incl)

noncomputable def gclPrintedComplexQuotient : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ f : GclFull n → (gclSymplectic n : Type),
    Function.Surjective f ∧
    (∀ U V W, W.val = U.val * V.val → f W = f U * f V) ∧
    ∀ U V, f U = f V ↔ gclCosetMate U.val V.val

theorem gclRefutePrintedComplexQuotient : ¬ gclPrintedComplexQuotient := by
  classical
  intro H
  obtain ⟨f,hs,_,hf⟩ := H 1 (by decide)
  let : Finite (gclSymplectic 1 : Type) :=
    Finite.of_injective (fun (g : gclSymplectic 1) (x : GqError 1) => g.val x) (by
      intro a b e
      apply Subtype.ext
      apply LinearEquiv.ext
      intro x
      exact congrFun e x)
  let := Fintype.ofFinite (gclSymplectic 1 : Type)
  let rep (s : (gclSymplectic 1 : Type)) := Classical.choose (hs s)
  let R : Finset (GclMat 1) := Finset.univ.image (fun s => (rep s).val)
  apply gclNoFiniteCosets 1 R
  intro B hB
  let U : GclFull 1 := ⟨B,hB⟩
  refine ⟨(rep (f U)).val, Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
  exact (hf (rep (f U)) U).1 (Classical.choose_spec (hs (f U)))

noncomputable def gclPrintedComplexClifford : Prop :=
  gclPrintedComplexQuotient ∧ gclPrintedComplexOrder

theorem gclRefutePrintedComplexClifford : ¬ gclPrintedComplexClifford :=
  fun h => gclRefutePrintedComplexQuotient h.1

abbrev GclOneMatrix := Matrix (Fin 2) (Fin 2) ℂ

noncomputable def gclXOne : GclOneMatrix := !![0, 1; 1, 0]
noncomputable def gclZOne : GclOneMatrix := !![1, 0; 0, -1]

noncomputable def gclHadOne : GclOneMatrix :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • !![1, 1; 1, -1]

noncomputable def gclPauliOne (j : ℕ) (a b : Bool) : GclOneMatrix :=
  (Complex.I ^ j) • ((if a then gclXOne else 1) * (if b then gclZOne else 1))

noncomputable def gclEOne : Set GclOneMatrix := {M | ∃ j a b, M = gclPauliOne j a b}

theorem gclIFourth : Complex.I ^ 4 = 1 := by
  rw [show 4 = 2*2 from rfl, pow_mul, Complex.I_sq]
  norm_num

theorem gclPauliOneDet (j : ℕ) (a b : Bool) : (gclPauliOne j a b).det ^ 4 = 1 := by
  have h : ((Complex.I ^ j) ^ 2) ^ 4 = 1 := by
    rw [pow_right_comm _ _ 4, pow_right_comm Complex.I j 4, gclIFourth]
    norm_num
  simp only [gclPauliOne, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, mul_pow, h]
  cases a <;> cases b <;> norm_num [gclXOne,gclZOne,Matrix.det_fin_two]

theorem gclHadOneDet : gclHadOne.det ^ 4 = 1 := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (2 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [gclHadOne, Matrix.det_smul, Fintype.card_fin, inv_pow, hsq, Matrix.det_fin_two]
  norm_num

theorem gclDiagonalDet (e : Fin 2 → ℕ) :
    (Matrix.diagonal (fun i => Complex.I ^ e i)).det ^ 4 = 1 := by
  rw [Matrix.det_diagonal, Fin.prod_univ_two, mul_pow,
    pow_right_comm Complex.I (e 0) 4, pow_right_comm Complex.I (e 1) 4, gclIFourth]
  norm_num

noncomputable def gclOnePhaseGenerators : Set GclOneMatrix :=
  {M | M ∈ gclEOne ∨ M = gclHadOne ∨ ∃ e : Fin 2 → ℕ,
    M = Matrix.diagonal (fun i => Complex.I ^ e i)}

noncomputable def gclDetFourthSubgroup : Subgroup GclOneMatrixˣ where
  carrier := {U | U.val.det ^ 4 = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change a.val.det ^ 4 = 1 at ha
    change b.val.det ^ 4 = 1 at hb
    change (a.val*b.val).det ^ 4 = 1
    rw [Matrix.det_mul, mul_pow, ha, hb, one_mul]
  inv_mem' := by
    intro a ha
    change a.val.det ^ 4 = 1 at ha
    have ab : a.val.det * a.inv.det = 1 := by
      rw [← Matrix.det_mul, a.val_inv, Matrix.det_one]
    have e := congrArg (fun z : ℂ => z ^ 4) ab
    change (a.val.det * a.inv.det) ^ 4 = 1 ^ 4 at e
    rw [mul_pow,ha,one_mul,one_pow] at e
    exact e

theorem gclAllOnePrintedGeneratorsInDetFourth :
    {U : GclOneMatrixˣ | U.val ∈ gclOnePhaseGenerators} ⊆ gclDetFourthSubgroup := by
  intro U h
  change U.val.det ^ 4 = 1
  rcases h with (⟨j,a,b,h⟩ | h | ⟨e,h⟩) <;> rw [h]
  · exact gclPauliOneDet j a b
  · exact gclHadOneDet
  · exact gclDiagonalDet e

noncomputable def gclExampleOneScalar : GclOneMatrix := gclRationalCircle (1/2) • (1 : GclOneMatrix)

theorem gclNotFourthDet : gclExampleOneScalar.det ^ 4 ≠ 1 := by
  intro h
  have hr := congrArg Complex.re h
  simp only [gclExampleOneScalar, Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
    mul_one, Complex.one_re] at hr
  rw [← pow_mul] at hr
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im, gclCircleRe, gclCircleIm] at hr

theorem gclGenerationCounterexampleOneQubit :
    gclExampleOneScalar ∈ gclComplexNormalizer gclEOne ∧
    ¬ (∃ U ∈ Subgroup.closure {U : GclOneMatrixˣ | U.val ∈ gclOnePhaseGenerators},
      U.val = gclExampleOneScalar) := by
  refine ⟨gclScalarIn gclEOne _,?_⟩
  rintro ⟨U,hU,h⟩
  have hs : Subgroup.closure {U : GclOneMatrixˣ | U.val ∈ gclOnePhaseGenerators} ≤
      gclDetFourthSubgroup := (Subgroup.closure_le gclDetFourthSubgroup).2
        gclAllOnePrintedGeneratorsInDetFourth
  have hdet : U.val.det ^ 4 = 1 := hs hU
  rw [h] at hdet
  exact gclNotFourthDet hdet

def gclHadRaw : GclOneMatrix := !![1, 1; 1, -1]
def gclPhaseOne : GclOneMatrix := !![1, 0; 0, Complex.I]
def gclHadPhaseRaw : GclOneMatrix := !![1, Complex.I; 1, -Complex.I]

theorem gclRawProduct : gclHadRaw * gclPhaseOne = gclHadPhaseRaw := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gclHadRaw,gclPhaseOne,gclHadPhaseRaw,Matrix.mul_apply,Fin.sum_univ_two]

theorem gclCubedRaw :
    gclHadPhaseRaw^3 = ((2:ℂ)+2*Complex.I) • (1 : GclOneMatrix) := by
  have h3 : Complex.I^3 = - Complex.I := by
    rw [pow_succ, Complex.I_sq]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gclHadPhaseRaw,pow_succ,Matrix.mul_apply,Fin.sum_univ_two] <;>
    ring_nf <;> simp only [Complex.I_sq,h3] <;> ring

def gclPrintedHadCube : Prop := (gclHadOne*gclPhaseOne)^3 = gclEta • (1 : GclOneMatrix)

theorem gclProveHadCube : gclPrintedHadCube := by
  let s : ℂ := (Real.sqrt 2 : ℝ)
  have hsq : s^2=(2:ℂ) := by
    dsimp [s]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hn : s ≠ 0 := by
    intro h
    rw [h] at hsq
    norm_num at hsq
  change ((s⁻¹ • gclHadRaw) * gclPhaseOne)^3 = gclEta • (1 : GclOneMatrix)
  rw [Matrix.smul_mul,gclRawProduct,smul_pow,gclCubedRaw,smul_smul]
  congr 1
  change (s⁻¹)^3*(2+2*Complex.I) = (1+Complex.I)/s
  field_simp [hn]
  linear_combination -(1+Complex.I)*hsq

theorem gclLeastRationalCoefficientRing (R : Subalgebra ℚ ℂ)
    (hH : ∀ i j, gclHadOne i j ∈ R) (hP : ∀ i j, gclPhaseOne i j ∈ R) :
    gclCoefficientRing ≤ R := by
  have hI : Complex.I ∈ R := hP 1 1
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ∈ R := by
    simpa [gclHadOne,Matrix.smul_apply] using hH 0 0
  apply (Algebra.adjoin_le_iff).2
  intro z hz
  have hz' : z = gclEta := by simpa only [Set.mem_singleton_iff] using hz
  rw [hz',gclEta,div_eq_mul_inv]
  exact R.mul_mem (R.add_mem R.one_mem hI) hs

theorem gclInvSqrtInCoefficientRing : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ∈ gclCoefficientRing := by
  let s : ℂ := (Real.sqrt 2 : ℝ)
  have hη : gclEta ∈ gclCoefficientRing := Algebra.subset_adjoin (by simp)
  have hhalf : ((1/2 : ℚ) : ℂ) ∈ gclCoefficientRing :=
    gclCoefficientRing.algebraMap_mem _
  have h := gclCoefficientRing.mul_mem hη
    (gclCoefficientRing.mul_mem (gclCoefficientRing.sub_mem gclCoefficientRing.one_mem gclIMem) hhalf)
  have e : gclEta * ((1-Complex.I)*((1/2 : ℚ) : ℂ)) = s⁻¹ := by
    change (1+Complex.I)/s * ((1-Complex.I)*((1/2 : ℚ) : ℂ)) = s⁻¹
    push_cast
    calc
      _ = (((1+Complex.I)*(1-Complex.I))/2)*s⁻¹ := by ring
      _ = _ := by
        rw [show (1+Complex.I)*(1-Complex.I) = 2 by linear_combination - Complex.I_sq]
        norm_num
  simpa only [e] using h

theorem gclAllCoefficients :
    (∀ i j, gclHadOne i j ∈ gclCoefficientRing) ∧
    (∀ i j, gclPhaseOne i j ∈ gclCoefficientRing) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [gclHadOne,Matrix.smul_apply,gclInvSqrtInCoefficientRing,
        gclCoefficientRing.neg_mem gclInvSqrtInCoefficientRing]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [gclPhaseOne,gclIMem]

noncomputable def gclPrintedCubeAndCoefficientRing : Prop :=
  gclPrintedHadCube ∧ (∀ i j, gclHadOne i j ∈ gclCoefficientRing) ∧
    (∀ i j, gclPhaseOne i j ∈ gclCoefficientRing) ∧
    ∀ R : Subalgebra ℚ ℂ, (∀ i j, gclHadOne i j ∈ R) → (∀ i j, gclPhaseOne i j ∈ R) →
      gclCoefficientRing ≤ R

theorem gclProveCubeAndCoefficientRing : gclPrintedCubeAndCoefficientRing :=
  ⟨gclProveHadCube,gclAllCoefficients.1,gclAllCoefficients.2,gclLeastRationalCoefficientRing⟩
abbrev GclRegister (n : ℕ) := Fin (2^n)
abbrev GclGateMat (n : ℕ) := Matrix (GclRegister n) (GclRegister n) ℂ

def gclRegisterBits {n : ℕ} (x : GclRegister n) : GqBinary n :=
  fun i => if x.val.testBit i.val then 1 else 0

noncomputable def gclGatePauli {n : ℕ} (j : ℕ) (a b : GclRegister n) : GclGateMat n :=
  fun x y => (Complex.I ^ j) * (if x.val ^^^ a.val = y.val then
    gqPhase (gqDot (gclRegisterBits b) (gclRegisterBits y)) else 0)

noncomputable def gclGateE (n : ℕ) : Set (GclGateMat n) :=
  {M | ∃ j a b, M = gclGatePauli j a b}

noncomputable def gclGateHadAt {n : ℕ} (i : Fin n) : GclGateMat n :=
  fun x y => if ∀ j : Fin n, j ≠ i → x.val.testBit j.val = y.val.testBit j.val then
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if x.val.testBit i.val && y.val.testBit i.val then -1 else 1)
  else 0

def gclQuadraticZ4 {n : ℕ} (q : GqBinary n → ZMod 4) : Prop :=
  q 0 = 0 ∧ ∃ B : GqBinary n →ₗ[GqBit] (GqBinary n →ₗ[GqBit] GqBit),
    ∀ x y, q (x+y) = q x + q y + ((2*(B x y).val : ℕ) : ZMod 4)

noncomputable def gclComplexGateSet (n : ℕ) : Set (GclGateMat n) :=
  {U | U ∈ gclGateE n ∨ (∃ i : Fin n, U = gclGateHadAt i) ∨
    ∃ q : GqBinary n → ZMod 4, gclQuadraticZ4 q ∧
      U = Matrix.diagonal (fun v => Complex.I ^ (q (gclRegisterBits v)).val)}

noncomputable def gclComplexGateGeneration : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ U : GclGateMat n,
    U ∈ gclComplexNormalizer (gclGateE n) ↔
      ∃ V ∈ Subgroup.closure {V : (GclGateMat n)ˣ | V.val ∈ gclComplexGateSet n}, V.val = U

theorem gclGatePauliOne (j : ℕ) (a b : GclRegister 1) :
    gclGatePauli j a b = gclPauliOne j (a.val != 0) (b.val != 0) := by
  ext x y
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
    norm_num [gclGatePauli,gclPauliOne,gclRegisterBits,gclXOne,gclZOne,gqPhase,gqDot,
      Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_one,Fin.sum_univ_two]

theorem gclGateEOne : gclGateE 1 = gclEOne := by
  ext M
  constructor
  · rintro ⟨j,a,b,rfl⟩
    exact ⟨j,_,_,gclGatePauliOne j a b⟩
  · rintro ⟨j,a,b,rfl⟩
    let x : GclRegister 1 := if a then 1 else 0
    let y : GclRegister 1 := if b then 1 else 0
    have ha : (x.val != 0) = a := by cases a <;> rfl
    have hb : (y.val != 0) = b := by cases b <;> rfl
    refine ⟨j,x,y,?_⟩
    rw [gclGatePauliOne,ha,hb]

theorem gclGateHadOne (i : Fin 1) : gclGateHadAt i = gclHadOne := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  ext x y
  have hj : ∀ j : Fin 1, j = 0 := fun j => Subsingleton.elim _ _
  fin_cases x <;> fin_cases y <;>
    simp [gclGateHadAt,gclHadOne,hj,Matrix.smul_apply]

theorem gclFullOneGenLe :
    {U : GclOneMatrixˣ | U.val ∈ gclComplexGateSet 1} ⊆
      {U : GclOneMatrixˣ | U.val ∈ gclOnePhaseGenerators} := by
  intro U h
  rcases h with (h | ⟨i,hi⟩ | ⟨q,_,hq⟩)
  · exact Or.inl (gclGateEOne ▸ h)
  · exact Or.inr (Or.inl (hi.trans (gclGateHadOne i)))
  · exact Or.inr (Or.inr ⟨fun v => (q (gclRegisterBits v)).val,hq⟩)

theorem gclRefuteComplexGateGeneration : ¬ gclComplexGateGeneration := by
  intro H
  have hz := gclGenerationCounterexampleOneQubit
  have hg : gclExampleOneScalar ∈ gclComplexNormalizer (gclGateE 1) := by
    rw [gclGateEOne]
    exact hz.1
  obtain ⟨U,hU,hEq⟩ := (H 1 (by decide) gclExampleOneScalar).1 hg
  exact hz.2 ⟨U,Subgroup.closure_mono gclFullOneGenLe hU,hEq⟩

noncomputable def gclPrintedGateGeneration : Prop :=
  gclComplexGateGeneration ∧ gclRealGateGeneration

theorem gclRefutePrintedGateGeneration : ¬ gclPrintedGateGeneration :=
  fun H => gclRefuteComplexGateGeneration H.1


def gbWordPermutation {n : ℕ} (a : gbCodeAction n) : Equiv.Perm (gbWord n) where
  toFun := gbAct a
  invFun := fun w j => (a.2 (a.1.symm j)).val.symm (w (a.1.symm j))
  left_inv := by
    intro w
    funext j
    simp [gbAct]
  right_inv := by
    intro w
    funext j
    simp [gbAct]

def gbLocalIdentity : gbLocalEquiv := ⟨Equiv.refl _, rfl⟩

def gbLocalAt {n : ℕ} (i : Fin n) (e : gbLocalEquiv) : gbCodeAction n :=
  (Equiv.refl _, fun j => if j=i then e else gbLocalIdentity)

def gbLocalOmega : gbLocalEquiv :=
  ⟨{ toFun := fun a => (a.2,a.1+a.2)
     invFun := fun a => (a.1+a.2,a.1)
     left_inv := by decide +kernel
     right_inv := by decide +kernel }, by decide +kernel⟩

def gbLocalConjugation : gbLocalEquiv :=
  ⟨{ toFun := fun a => (a.1+a.2,a.2)
     invFun := fun a => (a.1+a.2,a.2)
     left_inv := by decide +kernel
     right_inv := by decide +kernel }, by decide +kernel⟩

def gbPrintedGenerators (n : ℕ) : Set (Equiv.Perm (gbWord n)) :=
  {p | (∃ σ : Equiv.Perm (Fin n), p = gbWordPermutation (σ, fun _ => gbLocalIdentity)) ∨
       (∃ i, p = gbWordPermutation (gbLocalAt i gbLocalOmega)) ∨
       (∃ i, p = gbWordPermutation (gbLocalAt i gbLocalConjugation))}

noncomputable def gbEquivalentCodes {n : ℕ} (C : gbWords n) : Finset (gbWords n) := by
  classical
  exact Finset.univ.filter (gbEquivalent C)

def gbStabilizes {n : ℕ} (a : gbCodeAction n) (C : gbWords n) : Prop :=
  ∀ w, w ∈ C ↔ gbAct a w ∈ C

def gbPreservesHammingTrace : Prop :=
  ∀ (n : ℕ) (a : gbCodeAction n) (v w : gbWord n),
    gbWeight (gbAct a v) = gbWeight v ∧ gbDot (gbAct a v) (gbAct a w) = gbDot v w

def gbCore19 : Prop :=
  gbPreservesHammingTrace ∧
  ∀ n : ℕ, Nat.card (gbCodeAction n) = 6^n*n.factorial ∧
    Function.Injective (@gbWordPermutation n) ∧
    (∀ p : Equiv.Perm (gbWord n), p ∈ Subgroup.closure (gbPrintedGenerators n) ↔
      ∃ a : gbCodeAction n, gbWordPermutation a = p) ∧
    ∀ C : gbWords n, gbAdditive C →
      0 < gbAutomorphismCount C ∧
      (gbEquivalentCodes C).card = (6^n*n.factorial)/gbAutomorphismCount C

theorem gbTraceLocalClass :
    ∀ a b : gbSym, gbTracePair a b = if a=0 ∨ b=0 ∨ a=b then 0 else 1 := by
  decide +kernel

theorem gbLocalPreservesZero (a : gbLocalEquiv) (u : gbSym) :
    a.val u = 0 ↔ u = 0 := by
  exact ⟨fun h => a.val.injective (h.trans a.property.symm), fun h => h ▸ a.property⟩

theorem gbLocalPreservesTrace (a : gbLocalEquiv) (u v : gbSym) :
    gbTracePair (a.val u) (a.val v) = gbTracePair u v := by
  simp only [gbTraceLocalClass,gbLocalPreservesZero,a.val.injective.eq_iff]

theorem gbProveHammingTrace : gbPreservesHammingTrace := by
  classical
  intro n a v w
  constructor
  · unfold gbWeight
    rw [Finset.card_filter,Finset.card_filter]
    have hz (i : Fin n) : gbAct a v i ≠ 0 ↔ v (a.1 i) ≠ 0 :=
      not_congr (gbLocalPreservesZero (a.2 i) _)
    simp only [hz]
    exact Equiv.sum_comp a.1 (fun i => if v i ≠ 0 then 1 else 0)
  · unfold gbDot
    simp only [gbAct,gbLocalPreservesTrace]
    exact Equiv.sum_comp a.1 (fun i => gbTracePair (v i) (w i))

abbrev gbBetaCoords (n : ℕ) := Fin n × Fin 3
abbrev gbBinaryWord (n : ℕ) := gbBetaCoords n → ZMod 2

def gbBetaLetter (a : gbSym) (i : Fin 3) : ZMod 2 :=
  if i=0 then a.2 else if i=1 then a.1 else a.1+a.2

def gbBeta {n : ℕ} (w : gbWord n) : gbBinaryWord n :=
  fun i => gbBetaLetter (w i.1) i.2

def gbBetaCode {n : ℕ} (C : gbWords n) : Finset (gbBinaryWord n) :=
  C.image gbBeta

def gbBinaryStabilizes {n : ℕ} (p : Equiv.Perm (gbBetaCoords n)) (B : Finset (gbBinaryWord n)) :
    Prop := ∀ w, w ∈ B ↔ (fun i => w (p i)) ∈ B

def gbCore20 : Prop :=
  (∀ n : ℕ, Fintype.card (gbBetaCoords n) = 3*n) ∧
  ∀ n : ℕ, ∃ f : gbCodeAction n ≃
      {p : Equiv.Perm (gbBetaCoords n) // gbBinaryStabilizes p (gbBetaCode (Finset.univ : gbWords n))},
    (∀ (a : gbCodeAction n) (w : gbWord n) (i : gbBetaCoords n),
      gbBeta (gbAct a w) i = gbBeta w ((f a).val i)) ∧
    ∀ (k : ℕ) (C : gbWords n), gbAdditive C → C.card=2^k →
      ((0 : gbBinaryWord n) ∈ gbBetaCode C ∧
        (∀ u ∈ gbBetaCode C, ∀ v ∈ gbBetaCode C, u+v ∈ gbBetaCode C) ∧
        (gbBetaCode C).card = 2^k) ∧
      ∀ a : gbCodeAction n, gbStabilizes a C ↔ gbBinaryStabilizes (f a).val (gbBetaCode C)

theorem gbBetaInjective (n : ℕ) : Function.Injective (@gbBeta n) := by
  intro a b h
  funext i
  refine Prod.ext ?_ ?_
  · have eq := congrFun h (i,1)
    simpa [gbBeta,gbBetaLetter] using eq
  · have eq := congrFun h (i,0)
    simpa [gbBeta,gbBetaLetter] using eq

theorem gbBetaAdds {n : ℕ} (u v : gbWord n) : gbBeta (u+v) = gbBeta u + gbBeta v := by
  funext ⟨i,j⟩
  fin_cases j <;> simp [gbBeta,gbBetaLetter] <;> abel

theorem gbBetaSizeAndClosure {n k : ℕ} {C : gbWords n} (ha : gbAdditive C) (hk : C.card=2^k) :
    (0 : gbBinaryWord n) ∈ gbBetaCode C ∧
      (∀ u ∈ gbBetaCode C, ∀ v ∈ gbBetaCode C, u+v ∈ gbBetaCode C) ∧
      (gbBetaCode C).card = 2^k := by
  unfold gbBetaCode
  refine ⟨Finset.mem_image.mpr ⟨0,ha.1,?_⟩,?_,?_⟩
  · funext ⟨i,j⟩
    simp [gbBeta,gbBetaLetter]
  · intro u hu v hv
    rcases Finset.mem_image.mp hu with ⟨a,ha',rfl⟩
    rcases Finset.mem_image.mp hv with ⟨b,hb',rfl⟩
    exact Finset.mem_image.mpr ⟨a+b,ha.2 a ha' b hb',gbBetaAdds a b⟩
  · rw [Finset.card_image_of_injective _ (gbBetaInjective n),hk]

noncomputable def gbSpanRows {R : Type} [Fintype R] {n : ℕ} (g : R → gbWord n) : gbWords n := by
  classical
  exact Finset.univ.image (fun x : R → ZMod 2 => ∑ i, if x i=0 then 0 else g i)

def gbBinarySym (a : ZMod 2) : gbSym := (a,0)
def gbOmegaSym (a : ZMod 2) : gbSym := (0,a)

abbrev gbCanonicalIndex (k₀ k₁ m : ℕ) := Fin k₀ ⊕ (Fin k₁ ⊕ Fin m)
abbrev gbCanonicalRows (k₀ k₁ : ℕ) := Fin k₀ ⊕ (Fin k₀ ⊕ Fin k₁)

def gbCanonicalEntry {k₀ k₁ m : ℕ}
    (A₁ A₂ : Fin k₀ → Fin m → gbSym) (B₁ B₂ : Fin k₀ → Fin k₁ → ZMod 2)
    (B₃ : Fin k₁ → Fin m → ZMod 2) :
    gbCanonicalRows k₀ k₁ → gbCanonicalIndex k₀ k₁ m → gbSym
  | .inl i, .inl j => if i=j then (1,0) else 0
  | .inl i, .inr (.inl j) => gbOmegaSym (B₁ i j)
  | .inl i, .inr (.inr j) => A₁ i j
  | .inr (.inl i), .inl j => if i=j then (0,1) else 0
  | .inr (.inl i), .inr (.inl j) => gbOmegaSym (B₂ i j)
  | .inr (.inl i), .inr (.inr j) => A₂ i j
  | .inr (.inr _), .inl _ => 0
  | .inr (.inr i), .inr (.inl j) => if i=j then (1,0) else 0
  | .inr (.inr i), .inr (.inr j) => gbBinarySym (B₃ i j)

def gbCore21 : Prop :=
  ∀ (n k : ℕ) (C : gbWords n), gbAdditive C → C.card=2^k →
    ∃ k₀ k₁ m : ℕ, k=2*k₀+k₁ ∧ n=k₀+k₁+m ∧
      ∃ (cols : Fin n ≃ gbCanonicalIndex k₀ k₁ m)
        (A₁ A₂ : Fin k₀ → Fin m → gbSym) (B₁ B₂ : Fin k₀ → Fin k₁ → ZMod 2)
        (B₃ : Fin k₁ → Fin m → ZMod 2),
        gbEquivalent C
          (gbSpanRows (fun i j => gbCanonicalEntry A₁ A₂ B₁ B₂ B₃ i (cols j)))

def gbNearMDS : Prop :=
  ∀ (n k d : ℕ) (C : gbWords n), gbPure n k d C → (k : ℤ) = n-2*d+1 →
    (d=1 ∧ 1≤n ∧ k=n-1) ∨ (d=2 ∧ 3≤n ∧ k=n-3) ∨
    (n=5 ∧ k=0 ∧ d=3) ∨ (n=8 ∧ k=3 ∧ d=3)

def gbIsDirectProduct {n : ℕ} (C : gbWords n) : Prop :=
  ∃ (a b : ℕ) (coords : Fin n ≃ (Fin a ⊕ Fin b)), 0<a ∧ 0<b ∧
    ∃ (A : gbWords a) (B : gbWords b), gbAdditive A ∧ gbAdditive B ∧
      ∀ w, w ∈ C ↔
        (fun i => w (coords.symm (.inl i))) ∈ A ∧
        (fun j => w (coords.symm (.inr j))) ∈ B

def gbSmallT (n : ℕ) : ℕ := ([1,2,3,6,11] : List ℕ)[n-1]?.getD 0
def gbSmallI (n : ℕ) : ℕ := ([1,1,1,2,4] : List ℕ)[n-1]?.getD 0

def gbSmallSelfDualCounts : Prop :=
  ∀ n : ℕ, 1≤n → n≤5 → ∃ R : Finset (gbWords n), gbRepresentatives R ∧
    R.card=gbSmallT n ∧ ∃ I : Finset (gbWords n),
      (∀ C, C ∈ I ↔ C ∈ R ∧ ¬ gbIsDirectProduct C) ∧ I.card=gbSmallI n


def gbRestrictNonzero (a : gbLocalEquiv) : Equiv.Perm {z : gbSym // z ≠ 0} :=
  a.val.subtypeEquiv fun z => not_congr (gbLocalPreservesZero a z).symm

def gbExtendNonzero (a : Equiv.Perm {z : gbSym // z ≠ 0}) : gbLocalEquiv :=
  ⟨{ toFun := fun z => if h:z=0 then 0 else (a ⟨z,h⟩).val
     invFun := fun z => if h:z=0 then 0 else (a.symm ⟨z,h⟩).val
     left_inv := by
       intro z
       by_cases h : z=0
       · subst z
         simp
       · have hz := (a ⟨z,h⟩).property
         simp [h,hz]
     right_inv := by
       intro z
       by_cases h : z=0
       · subst z
         simp
       · have hz := (a.symm ⟨z,h⟩).property
         simp [h,hz] }, by simp⟩

def gbLocalNonzeroEquiv : gbLocalEquiv ≃ Equiv.Perm {z : gbSym // z ≠ 0} where
  toFun := gbRestrictNonzero
  invFun := gbExtendNonzero
  left_inv := by
    intro a
    apply Subtype.ext
    apply Equiv.ext
    intro z
    by_cases h : z=0
    · subst z
      simpa [gbExtendNonzero] using a.property.symm
    · simp [gbExtendNonzero,gbRestrictNonzero,h]
  right_inv := by
    intro a
    apply Equiv.ext
    intro z
    apply Subtype.ext
    simp [gbExtendNonzero,gbRestrictNonzero,z.property]

theorem gbCore19Order (n : ℕ) : Nat.card (gbCodeAction n) = 6^n*n.factorial := by
  classical
  letI : Fintype gbLocalEquiv := Fintype.ofEquiv _ gbLocalNonzeroEquiv.symm
  have h3 : Fintype.card {z : gbSym // z ≠ 0} = 3 := by decide +kernel
  have h6 : Fintype.card gbLocalEquiv = 6 := by
    rw [Fintype.card_congr gbLocalNonzeroEquiv, Fintype.card_perm,h3]
    decide
  rw [Nat.card_eq_fintype_card]
  change Fintype.card ((Equiv.Perm (Fin n)) × (Fin n → gbLocalEquiv)) = _
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fun,Fintype.card_fin,h6,mul_comm]

theorem gbCore19Faithful (n : ℕ) : Function.Injective (@gbWordPermutation n) := by
  intro a b h
  have H (w : gbWord n) (i : Fin n) : gbAct a w i = gbAct b w i :=
    congrFun (congrArg (fun e : Equiv.Perm (gbWord n) => e w) h) i
  have hcoord (i : Fin n) : a.1 i = b.1 i := by
    by_contra hn
    let z : gbSym := (1,0)
    let w : gbWord n := fun j => if j=a.1 i then z else 0
    have hz : z ≠ 0 := by
      intro hzero
      have h1 := congrArg Prod.fst hzero
      simp [z] at h1
    have e := H w i
    simp [gbAct,w,Ne.symm hn,(b.2 i).property] at e
    exact hz ((gbLocalPreservesZero (a.2 i) _).mp e)
  apply Prod.ext
  · exact Equiv.ext hcoord
  · funext i
    apply Subtype.ext
    exact Equiv.ext (fun z => H (fun _ => z) i)

theorem gbBinaryPreservesFromIntertwining {n : ℕ} (a : gbCodeAction n)
    (p : Equiv.Perm (gbBetaCoords n)) (C : gbWords n)
    (h : ∀ w i, gbBeta (gbAct a w) i = gbBeta w (p i)) :
    gbStabilizes a C ↔ gbBinaryStabilizes p (gbBetaCode C) := by
  have hEq (w : gbWord n) : gbBeta (gbAct a w) = fun i => gbBeta w (p i) := funext (h w)
  have hMem (w : gbWord n) : gbBeta w ∈ gbBetaCode C ↔ w ∈ C := by
    unfold gbBetaCode
    rw [Finset.mem_image]
    refine ⟨?_,fun hw => ⟨w,hw,rfl⟩⟩
    rintro ⟨u,hu,he⟩
    simpa [gbBetaInjective n he] using hu
  constructor
  · intro hs w
    constructor
    · intro hw
      rcases Finset.mem_image.mp hw with ⟨u,hu,rfl⟩
      rw [← hEq]
      exact (hMem _).mpr ((hs _).1 hu)
    · intro hw
      obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hw
      obtain ⟨v,hv⟩ := (gbWordPermutation a).surjective u
      change gbAct a v = u at hv
      have hh : v ∈ C := (hs _).2 (hv ▸ hu)
      have ww : w = gbBeta v := by
        funext i
        have ei := congrFun he (p.symm i)
        rw [←hv,hEq] at ei
        simpa using ei.symm
      exact ww ▸ (hMem _).mpr hh
  · intro hs w
    rw [←hMem w, ←hMem (gbAct a w), hEq]
    exact hs (gbBeta w)


def gbActionComp {n : ℕ} (a b : gbCodeAction n) : gbCodeAction n :=
  (a.1.trans b.1, fun i => ⟨(b.2 (a.1 i)).val.trans (a.2 i).val,
    by simp [(b.2 (a.1 i)).property,(a.2 i).property]⟩)

def gbActionInv {n : ℕ} (a : gbCodeAction n) : gbCodeAction n :=
  (a.1.symm, fun i => ⟨(a.2 (a.1.symm i)).val.symm, by
    have h := congrArg (a.2 (a.1.symm i)).val.symm (a.2 (a.1.symm i)).property
    exact (by simpa using h.symm)⟩)

def gbWordGroup (n : ℕ) : Subgroup (Equiv.Perm (gbWord n)) where
  carrier := {p | ∃ a, gbWordPermutation a = p}
  one_mem' := ⟨(Equiv.refl _,fun _ => gbLocalIdentity),rfl⟩
  mul_mem' := by
    rintro x y ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨gbActionComp a b,Equiv.ext (fun _ => rfl)⟩
  inv_mem' := by
    rintro x ⟨a,rfl⟩
    exact ⟨gbActionInv a,Equiv.ext (fun _ => rfl)⟩

noncomputable def gbWordGroupIso (n : ℕ) : gbCodeAction n ≃ gbWordGroup n :=
  Equiv.ofBijective (fun a => ⟨gbWordPermutation a,⟨a,rfl⟩⟩) ⟨
    fun _ _ h => gbCore19Faithful n (congrArg Subtype.val h),
    fun ⟨p,⟨a,h⟩⟩ => ⟨a,Subtype.ext h⟩⟩

def gbWordGroupAction (n : ℕ) : MulAction (gbWordGroup n) (gbWords n) where
  smul g C := C.map g.val.toEmbedding
  one_smul C := by
    change C.map (Function.Embedding.refl _) = C
    exact Finset.map_refl
  mul_smul x y C := by
    change C.map (x.val*y.val).toEmbedding = (C.map y.val.toEmbedding).map x.val.toEmbedding
    rw [Finset.map_map]
    rfl

theorem gbWordImage {n : ℕ} (C D : gbWords n) (a : gbCodeAction n) :
    (C.map (gbWordPermutation a).toEmbedding = D) ↔
      (∀ w, w ∈ C ↔ gbAct a w ∈ D) := by
  constructor
  · rintro rfl w
    change w ∈ C ↔ (gbWordPermutation a) w ∈ C.map (gbWordPermutation a).toEmbedding
    rw [Finset.mem_map_equiv,Equiv.symm_apply_apply]
  · intro h
    ext u
    obtain ⟨w,rfl⟩ := (gbWordPermutation a).surjective u
    rw [Finset.mem_map_equiv,Equiv.symm_apply_apply]
    exact h w

theorem gbCore19Orbit (n : ℕ) (C : gbWords n) :
    0 < gbAutomorphismCount C ∧
      (gbEquivalentCodes C).card = (6^n*n.factorial)/gbAutomorphismCount C := by
  classical
  letI : MulAction (gbWordGroup n) (gbWords n) := gbWordGroupAction n
  letI : Fintype (gbWordGroup n) := Fintype.ofFinite _
  letI : Fintype (MulAction.orbit (gbWordGroup n) C) := Fintype.ofFinite _
  letI : Fintype (MulAction.stabilizer (gbWordGroup n) C) := Fintype.ofFinite _
  letI : Fintype (gbCodeAction n) := Fintype.ofFinite _
  have image (a : gbCodeAction n) (D : gbWords n) :
      gbWordGroupIso n a • C = D ↔ (∀ w, w ∈ C ↔ gbAct a w ∈ D) :=
    gbWordImage C D a
  let o : (gbEquivalentCodes C) ≃ (MulAction.orbit (gbWordGroup n) C) :=
    (Equiv.refl (gbWords n)).subtypeEquiv fun D => by
      change _ ↔ D ∈ MulAction.orbit (gbWordGroup n) C
      rw [MulAction.mem_orbit_iff]
      simp only [gbEquivalentCodes,Finset.mem_filter,Finset.mem_univ,true_and,gbEquivalent]
      constructor
      · rintro ⟨a,h⟩
        exact ⟨gbWordGroupIso n a,(image a D).2 h⟩
      · rintro ⟨g,h⟩
        obtain ⟨a,rfl⟩ := (gbWordGroupIso n).surjective g
        exact ⟨a,(image a D).1 h⟩
  let p : (Finset.univ.filter (fun a : gbCodeAction n => gbStabilizes a C) : Finset _) ≃
      (MulAction.stabilizer (gbWordGroup n) C) :=
    (gbWordGroupIso n).subtypeEquiv fun a => by
      change a ∈ (Finset.univ.filter (fun a : gbCodeAction n => gbStabilizes a C) : Finset _) ↔
        gbWordGroupIso n a ∈ MulAction.stabilizer (gbWordGroup n) C
      rw [Finset.mem_filter,MulAction.mem_stabilizer_iff]
      simp only [Finset.mem_univ,true_and]
      exact (image a C).symm
  have ho : Fintype.card (MulAction.orbit (gbWordGroup n) C) = (gbEquivalentCodes C).card := by
    rw [←Fintype.card_congr o,Fintype.card_coe]
  have hp : Fintype.card (MulAction.stabilizer (gbWordGroup n) C) = gbAutomorphismCount C := by
    rw [←Fintype.card_congr p,Fintype.card_coe]
    unfold gbAutomorphismCount
    congr 1
    apply Finset.ext
    intro a
    rw [Finset.mem_filter,Finset.mem_filter]
    simp [gbStabilizes]
  have hg : Fintype.card (gbWordGroup n) = 6^n*n.factorial := by
    rw [←Nat.card_eq_fintype_card,←Nat.card_congr (gbWordGroupIso n)]
    exact gbCore19Order n
  have hpos : 0 < gbAutomorphismCount C := by
    rw [←hp]
    exact Fintype.card_pos_iff.mpr ⟨1⟩
  have heq := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G := gbWordGroup n) C
  rw [ho,hp,hg] at heq
  exact ⟨hpos, by rw [←heq,Nat.mul_div_cancel _ hpos]⟩


def gbLocalComp (a b : gbLocalEquiv) : gbLocalEquiv :=
  ⟨b.val.trans a.val,by simp [a.property,b.property]⟩

def gbSixLocal (i : Fin 6) : gbLocalEquiv :=
  if i=0 then gbLocalIdentity else
  if i=1 then gbLocalOmega else
  if i=2 then gbLocalComp gbLocalOmega gbLocalOmega else
  if i=3 then gbLocalConjugation else
  if i=4 then gbLocalComp gbLocalOmega gbLocalConjugation else
    gbLocalComp gbLocalOmega (gbLocalComp gbLocalOmega gbLocalConjugation)

theorem gbFourthSymbol :
    ∀ a b c d : gbSym, a ≠ 0 → b ≠ 0 → a ≠ b →
    c ≠ 0 → c ≠ a → c ≠ b → d ≠ 0 → d ≠ a → d ≠ b → c=d := by
  intro a b c d ha hb hab hc hca hcb hd hda hdb
  by_contra hcd
  classical
  have h0 : 0 ∉ ({a,b,c,d} : Finset gbSym) := by
    simp [Ne.symm ha,Ne.symm hb,Ne.symm hc,Ne.symm hd]
  have ha' : a ∉ ({b,c,d} : Finset gbSym) := by
    simp [hab,Ne.symm hca,Ne.symm hda]
  have hb' : b ∉ ({c,d} : Finset gbSym) := by
    simp [Ne.symm hcb,Ne.symm hdb]
  have hc' : c ∉ ({d} : Finset gbSym) := by simp [hcd]
  have h4 : Fintype.card gbSym = 4 := by decide +kernel
  have hle := Finset.card_le_univ ({0,a,b,c,d} : Finset gbSym)
  rw [Finset.card_insert_of_notMem h0,Finset.card_insert_of_notMem ha',
    Finset.card_insert_of_notMem hb',Finset.card_insert_of_notMem hc',
    Finset.card_singleton,h4] at hle
  omega

theorem gbLocalSixCertain :
    ∀ u v : gbSym, u ≠ 0 → v ≠ 0 → u ≠ v →
      ∃ i : Fin 6, (gbSixLocal i).val (1,0) = u ∧ (gbSixLocal i).val (0,1) = v := by
  decide +kernel

theorem gbSymbolsFour :
    ∀ z : gbSym, z=0 ∨ z=(1,0) ∨ z=(0,1) ∨ z=(1,1) := by
  decide +kernel

theorem gbLocalDetermined {a b : gbLocalEquiv}
    (hX : a.val (1,0)=b.val (1,0)) (hY : a.val (0,1)=b.val (0,1)) : a=b := by
  apply Subtype.ext
  apply Equiv.ext
  intro z
  rcases gbSymbolsFour z with hz|hz|hz|hz
  · simp [hz,a.property,b.property]
  · simpa [hz] using hX
  · simpa [hz] using hY
  · rw [hz]
    have neZ (e : gbLocalEquiv) (u : gbSym) (hu : u ≠ 0) : e.val u ≠ 0 :=
      fun h => hu ((gbLocalPreservesZero e u).1 h)
    have hne (e : gbLocalEquiv) (u v : gbSym) (h : u ≠ v) : e.val u ≠ e.val v :=
      fun eq => h (e.val.injective eq)
    refine gbFourthSymbol (a.val (1,0)) (a.val (0,1)) _ _ (neZ a _ (by decide)) (neZ a _ (by decide))
      (hne a _ _ (by decide)) (neZ a _ (by decide)) (hne a _ _ (by decide))
      (hne a _ _ (by decide)) (neZ b _ (by decide)) ?_ ?_
    · rw [hX]
      exact hne b _ _ (by decide)
    · rw [hY]
      exact hne b _ _ (by decide)

theorem gbLocalGenerated (a : gbLocalEquiv) : ∃ i, gbSixLocal i=a := by
  have ha (u : gbSym) (hu : u ≠ 0) : a.val u ≠ 0 := fun h => hu ((gbLocalPreservesZero a u).1 h)
  have hab : a.val (1,0) ≠ a.val (0,1) := fun e => (by decide : ((1,0) : gbSym) ≠ (0,1)) (a.val.injective e)
  obtain ⟨i,h0,h1⟩ := gbLocalSixCertain _ _ (ha _ (by decide)) (ha _ (by decide)) hab
  exact ⟨i,gbLocalDetermined h0 h1⟩

theorem gbLocalAtMul {n : ℕ} (i : Fin n) (a b : gbLocalEquiv) :
    gbWordPermutation (gbLocalAt i (gbLocalComp a b)) =
      gbWordPermutation (gbLocalAt i a) * gbWordPermutation (gbLocalAt i b) := by
  apply Equiv.ext
  intro w
  funext j
  change gbAct (gbLocalAt i (gbLocalComp a b)) w j =
      gbAct (gbLocalAt i a) (gbAct (gbLocalAt i b) w) j
  by_cases h : j=i <;> simp [gbAct,gbLocalAt,gbLocalComp,gbLocalIdentity,h]

theorem gbOneSiteGenerated {n : ℕ} (i : Fin n) (a : gbLocalEquiv) :
    gbWordPermutation (gbLocalAt i a) ∈ Subgroup.closure (gbPrintedGenerators n) := by
  obtain ⟨r,rfl⟩ := gbLocalGenerated a
  have hO : gbWordPermutation (gbLocalAt i gbLocalOmega) ∈ Subgroup.closure (gbPrintedGenerators n) :=
    Subgroup.subset_closure (Or.inr (Or.inl ⟨i,rfl⟩))
  have hJ : gbWordPermutation (gbLocalAt i gbLocalConjugation) ∈ Subgroup.closure (gbPrintedGenerators n) :=
    Subgroup.subset_closure (Or.inr (Or.inr ⟨i,rfl⟩))
  have h1 : gbWordPermutation (gbLocalAt i gbLocalIdentity) = 1 := by
    apply Equiv.ext
    intro w
    funext j
    change gbAct (gbLocalAt i gbLocalIdentity) w j = w j
    simp [gbAct,gbLocalAt,gbLocalIdentity]
  fin_cases r <;> simp [gbSixLocal,gbLocalAtMul,h1,
    (Subgroup.closure (gbPrintedGenerators n)).one_mem,hO,hJ,
    (Subgroup.closure (gbPrintedGenerators n)).mul_mem]

theorem gbAllSitesGenerated {n : ℕ} (f : Fin n → gbLocalEquiv) :
    gbWordPermutation (Equiv.refl _, f) ∈ Subgroup.closure (gbPrintedGenerators n) := by
  classical
  let localOn (S : Finset (Fin n)) : gbCodeAction n :=
    (Equiv.refl _,fun i => if i ∈ S then f i else gbLocalIdentity)
  have h (S : Finset (Fin n)) : gbWordPermutation (localOn S) ∈ Subgroup.closure (gbPrintedGenerators n) := by
    induction S using Finset.induction_on with
    | empty =>
      have e : gbWordPermutation (localOn ∅) = 1 := by
        apply Equiv.ext
        intro w
        funext j
        change gbAct (localOn ∅) w j = w j
        simp [localOn,gbAct,gbLocalIdentity]
      rw [e]
      exact (Subgroup.closure (gbPrintedGenerators n)).one_mem
    | @insert i S hi ih =>
      have e : gbWordPermutation (localOn (insert i S)) =
          gbWordPermutation (gbLocalAt i (f i))*gbWordPermutation (localOn S) := by
        apply Equiv.ext
        intro w
        funext j
        change gbAct (localOn (insert i S)) w j =
          gbAct (gbLocalAt i (f i)) (gbAct (localOn S) w) j
        by_cases hj : j=i
        · subst j
          simp [localOn,gbAct,gbLocalAt,gbLocalIdentity,hi]
        · simp [localOn,gbAct,gbLocalAt,gbLocalIdentity,hj] <;> rfl
      rw [e]
      exact (Subgroup.closure (gbPrintedGenerators n)).mul_mem (gbOneSiteGenerated i (f i)) ih
  simpa [localOn] using h Finset.univ

theorem gbCore19Generated (n : ℕ) (p : Equiv.Perm (gbWord n)) :
    p ∈ Subgroup.closure (gbPrintedGenerators n) ↔ ∃ a : gbCodeAction n, gbWordPermutation a=p := by
  constructor
  · intro hp
    have hd : Subgroup.closure (gbPrintedGenerators n) ≤ gbWordGroup n := by
      apply (Subgroup.closure_le (gbWordGroup n)).2
      rintro x (⟨a,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩) <;> exact ⟨_,rfl⟩
    exact hd hp
  · rintro ⟨a,rfl⟩
    have e : gbWordPermutation a = gbWordPermutation (Equiv.refl _,a.2) *
        gbWordPermutation (a.1,fun _ => gbLocalIdentity) := by
      apply Equiv.ext
      intro w
      funext j
      change gbAct a w j = gbAct (Equiv.refl _,a.2) (gbAct (a.1,fun _ => gbLocalIdentity) w) j
      rfl
    rw [e]
    exact (Subgroup.closure (gbPrintedGenerators n)).mul_mem (gbAllSitesGenerated a.2)
      (Subgroup.subset_closure (Or.inl ⟨a.1,rfl⟩))

theorem gbProveCore19 : gbCore19 := by
  refine ⟨gbProveHammingTrace,?_⟩
  intro n
  exact ⟨gbCore19Order n,gbCore19Faithful n,gbCore19Generated n,fun C _ => gbCore19Orbit n C⟩


theorem gbBetaParity (a : gbSym) : ∑ i : Fin 3, gbBetaLetter a i = 0 := by
  revert a
  decide +kernel

theorem gbBetaLettersInjective : Function.Injective gbBetaLetter := by
  intro a b h
  exact Prod.ext (by simpa [gbBetaLetter] using congrFun h 1)
    (by simpa [gbBetaLetter] using congrFun h 0)

theorem gbBetaFullMembership {n : ℕ} (w : gbBinaryWord n) :
    w ∈ gbBetaCode (Finset.univ : gbWords n) ↔ ∀ i : Fin n, ∑ j : Fin 3, w (i,j)=0 := by
  unfold gbBetaCode
  constructor
  · rintro hw i
    rcases Finset.mem_image.mp hw with ⟨u,_,rfl⟩
    exact gbBetaParity (u i)
  · intro hw
    apply Finset.mem_image.mpr
    refine ⟨fun i => (w (i,1),w (i,0)),Finset.mem_univ _,?_⟩
    funext ⟨i,j⟩
    have h := hw i
    rw [Fin.sum_univ_three] at h
    fin_cases j
    · simp [gbBeta,gbBetaLetter]
    · simp [gbBeta,gbBetaLetter]
    · simpa [gbBeta,gbBetaLetter,add_comm] using (gbZMod2Eq).1 h

def gbBetaPair {n : ℕ} (x y : gbBetaCoords n) : gbBinaryWord n :=
  fun i => if i=x ∨ i=y then 1 else 0

theorem gbBetaPairIff {n : ℕ} (x y : gbBetaCoords n) (hn : x ≠ y) :
    gbBetaPair x y ∈ gbBetaCode (Finset.univ : gbWords n) ↔ x.1=y.1 := by
  classical
  rw [gbBetaFullMembership]
  constructor
  · intro h
    by_contra he
    have hH := h x.1
    have e (j : Fin 3) : gbBetaPair x y (x.1,j) = if j=x.2 then 1 else 0 := by
      simp [gbBetaPair,Prod.ext_iff,he]
    simp only [e] at hH
    simp at hH
  · intro h i
    by_cases hi : i=x.1
    · have hxy : x.2 ≠ y.2 := fun hh => hn (Prod.ext h hh)
      have e (j : Fin 3) : gbBetaPair x y (i,j) =
          (if j=x.2 then 1 else 0) + (if j=y.2 then 1 else 0) := by
        by_cases hx : j=x.2
        · subst j
          simp [gbBetaPair,Prod.ext_iff,hi,h,hxy]
        · by_cases hy : j=y.2 <;> simp [gbBetaPair,Prod.ext_iff,hi,h,hx,hy,Ne.symm hxy]
      simp [e, Finset.sum_add_distrib,gbCharTwo]
    · have hiy : i ≠ y.1 := fun he => hi (he.trans h.symm)
      simp [gbBetaPair,Prod.ext_iff,hi,hiy]

theorem gbBetaBlockIff {n : ℕ} {p : Equiv.Perm (gbBetaCoords n)}
    (hp : gbBinaryStabilizes p (gbBetaCode (Finset.univ : gbWords n))) (x y : gbBetaCoords n) :
    (p x).1=(p y).1 ↔ x.1=y.1 := by
  by_cases hx : x=y
  · simp [hx]
  have e : (fun i => gbBetaPair (p x) (p y) (p i)) = gbBetaPair x y := by
    funext i
    simp [gbBetaPair,p.injective.eq_iff]
  rw [←gbBetaPairIff (p x) (p y) (fun h => hx (p.injective h)),←gbBetaPairIff x y hx]
  simpa only [e] using hp (gbBetaPair (p x) (p y))

def gbLocalFromBits (p : Equiv.Perm (Fin 3)) (a : gbSym) : gbSym :=
  (gbBetaLetter a (p 1), gbBetaLetter a (p 0))

theorem gbLocalFromBitsBeta (p : Equiv.Perm (Fin 3)) (a : gbSym) (j : Fin 3) :
    gbBetaLetter (gbLocalFromBits p a) j = gbBetaLetter a (p j) := by
  have H := (Equiv.sum_comp p (gbBetaLetter a)).trans (gbBetaParity a)
  rw [Fin.sum_univ_three] at H
  fin_cases j
  · simp [gbLocalFromBits,gbBetaLetter]
  · simp [gbLocalFromBits,gbBetaLetter]
  · change gbBetaLetter a (p 1)+gbBetaLetter a (p 0)=gbBetaLetter a (p 2)
    rw [add_comm]
    exact (gbZMod2Eq.1 H)

def gbLocalBitEquiv (p : Equiv.Perm (Fin 3)) : gbLocalEquiv :=
  ⟨{ toFun := gbLocalFromBits p
     invFun := gbLocalFromBits p.symm
     left_inv := by
       intro a
       apply gbBetaLettersInjective
       funext j
       simp only [gbLocalFromBitsBeta,Equiv.apply_symm_apply]
     right_inv := by
       intro a
       apply gbBetaLettersInjective
       funext j
       simp only [gbLocalFromBitsBeta,Equiv.symm_apply_apply] },by simp [gbLocalFromBits,gbBetaLetter]⟩

theorem gbLocalBitsFaithful : Function.Injective gbLocalBitEquiv := by
  intro p q h
  apply Equiv.ext
  intro j
  have hj : ∀ a : gbSym, gbBetaLetter a (p j) = gbBetaLetter a (q j) := by
    intro a
    have hh := congrArg (fun t : gbLocalEquiv => gbBetaLetter (t.val a) j) h
    change gbBetaLetter (gbLocalFromBits p a) j = gbBetaLetter (gbLocalFromBits q a) j at hh
    simpa only [gbLocalFromBitsBeta] using hh
  have hUnique : ∀ x y : Fin 3, (∀ a : gbSym, gbBetaLetter a x=gbBetaLetter a y) → x=y := by
    decide +kernel
  exact hUnique _ _ hj

noncomputable def gbLocalBitIso : (Equiv.Perm (Fin 3)) ≃ gbLocalEquiv := by
  classical
  letI : Fintype gbLocalEquiv := Fintype.ofEquiv _ gbLocalNonzeroEquiv.symm
  have h3 : Fintype.card {z : gbSym // z≠0} = 3 := by decide +kernel
  have hc : Fintype.card (Equiv.Perm (Fin 3)) = Fintype.card gbLocalEquiv := by
    rw [Fintype.card_congr gbLocalNonzeroEquiv, Fintype.card_perm, Fintype.card_perm,h3,Fintype.card_fin]
  exact Equiv.ofBijective gbLocalBitEquiv
    ⟨gbLocalBitsFaithful,(Fintype.bijective_iff_injective_and_card _).2 ⟨gbLocalBitsFaithful,hc⟩ |>.2⟩

def gbCoordPermProduct {n : ℕ} (p : Equiv.Perm (Fin n)) (q : Fin n → Equiv.Perm (Fin 3)) :
    Equiv.Perm (gbBetaCoords n) where
  toFun := fun i => (p i.1,q i.1 i.2)
  invFun := fun j => (p.symm j.1,(q (p.symm j.1)).symm j.2)
  left_inv := by
    rintro ⟨i,j⟩
    simp
  right_inv := by
    rintro ⟨i,j⟩
    simp

noncomputable def gbBetaPermFromAction {n : ℕ} (a : gbCodeAction n) :
    Equiv.Perm (gbBetaCoords n) := gbCoordPermProduct a.1 (fun i => gbLocalBitIso.symm (a.2 i))

theorem gbBetaPermIntertwines {n : ℕ} (a : gbCodeAction n) (w : gbWord n) (i : gbBetaCoords n) :
    gbBeta (gbAct a w) i = gbBeta w (gbBetaPermFromAction a i) := by
  have h : gbLocalBitEquiv (gbLocalBitIso.symm (a.2 i.1)) = a.2 i.1 :=
    gbLocalBitIso.apply_symm_apply _
  have e := gbLocalFromBitsBeta (gbLocalBitIso.symm (a.2 i.1)) (w (a.1 i.1)) i.2
  change gbBetaLetter ((gbLocalBitEquiv (gbLocalBitIso.symm (a.2 i.1))).val (w (a.1 i.1))) i.2 = _ at e
  rw [h] at e
  exact e

theorem gbBetaPermFaithful (n : ℕ) : Function.Injective (@gbBetaPermFromAction n) := by
  intro a b h
  apply gbCore19Faithful n
  apply Equiv.ext
  intro w
  apply gbBetaInjective n
  funext i
  exact (gbBetaPermIntertwines a w i).trans (h ▸ (gbBetaPermIntertwines b w i).symm)

noncomputable def gbBetaPermIso (n : ℕ) : gbCodeAction n ≃
    {p : Equiv.Perm (gbBetaCoords n) // gbBinaryStabilizes p (gbBetaCode (Finset.univ : gbWords n))} := by
  classical
  let f (a : gbCodeAction n) :
      {p : Equiv.Perm (gbBetaCoords n) // gbBinaryStabilizes p (gbBetaCode (Finset.univ : gbWords n))} :=
    ⟨gbBetaPermFromAction a, (gbBinaryPreservesFromIntertwining a _ _ (gbBetaPermIntertwines a)).1
      (fun _ => by simp)⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    exact gbBetaPermFaithful n (congrArg Subtype.val h)
  · rintro ⟨p,hp⟩
    have hBlock := gbBetaBlockIff hp
    let Q (i : Fin n) : Fin n := (p (i,0)).1
    have hQ : Function.Injective Q := by
      intro i j h
      exact (hBlock (i,0) (j,0)).1 h
    let σ := Equiv.ofBijective Q ⟨hQ,Finite.surjective_of_injective hQ⟩
    let T (i : Fin n) (j : Fin 3) : Fin 3 := (p (i,j)).2
    have hh (i : Fin n) (j : Fin 3) : (p (i,j)).1 = Q i := (hBlock (i,j) (i,0)).2 rfl
    have hT (i : Fin n) : Function.Injective (T i) := by
      intro j k hx
      have eq : p (i,j)=p (i,k) := Prod.ext ((hh i j).trans (hh i k).symm) hx
      exact congrArg Prod.snd (p.injective eq)
    let τ (i : Fin n) := Equiv.ofBijective (T i) ⟨hT i,Finite.surjective_of_injective (hT i)⟩
    refine ⟨(σ,fun i => gbLocalBitIso (τ i)),?_⟩
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨i,j⟩
    exact Prod.ext (hh i j).symm (congrArg (fun e : Equiv.Perm (Fin 3) => e j)
      (gbLocalBitIso.symm_apply_apply (τ i)))

theorem gbProveCore20 : gbCore20 := by
  refine ⟨fun n => by simp [gbBetaCoords,Nat.mul_comm],?_⟩
  intro n
  refine ⟨gbBetaPermIso n,gbBetaPermIntertwines,?_⟩
  intro k C ha hk
  exact ⟨gbBetaSizeAndClosure ha hk,
    fun a => gbBinaryPreservesFromIntertwining a _ C (gbBetaPermIntertwines a)⟩


def gbNumeralSym (s : ℕ) : gbSym := ((s % 2 : ℕ), (s/2 : ℕ))

noncomputable def gbPrintedRows (n : ℕ) (L : List (List ℕ)) : gbWords n :=
  gbSpanRows (fun (i : Fin L.length) (j : Fin n) => gbNumeralSym (L[i][j.val]?.getD 0))

def gbHexacodeRows : List (List ℕ) :=
  [[0,0,1,1,1,1], [0,1,0,1,2,3], [1,0,0,1,3,2],
   [0,0,2,2,2,2], [0,2,0,2,3,1], [2,0,0,2,1,3]]

noncomputable def gbShortHexacode {n : ℕ} : gbWords n :=
  ((gbPrintedRows 6 gbHexacodeRows).filter (fun w => w 0=0 ∨ w 0=(1,0))).image
    (fun w i => if h : i.val+1 < 6 then w ⟨i.val+1,h⟩ else 0)

def gbSmallRepresentative {n : ℕ} (D : gbWords n) : Prop :=
  (n=1 ∧ D=gbPrintedRows n [[1]]) ∨
  (2≤n ∧ ∀ w, w ∈ D ↔ gbDCode true w) ∨
  (n=4 ∧ D=gbPrintedRows n [[1,1,0,0],[0,0,1,1],[2,2,2,2],[0,1,2,3]]) ∨
  (n=5 ∧ D=gbPrintedRows n [[1,1,0,0,0],[0,0,1,1,0],[0,0,1,0,1],[0,1,2,2,2],[2,2,0,0,1]]) ∨
  (n=5 ∧ D=gbPrintedRows n [[1,1,0,0,0],[0,0,1,1,0],[1,0,1,0,1],[2,2,0,0,2],[0,0,2,2,2]]) ∨
  (n=5 ∧ D=gbShortHexacode ∧ gbMinWeight D 3)

def gbSmallSelfDualRepresentativeList : Prop :=
  ∀ (n : ℕ) (C : gbWords n), 1≤n → n≤5 → gbSelfDual C →
    (¬ gbIsDirectProduct C ↔ ∃ D : gbWords n, gbSmallRepresentative D ∧ gbEquivalent C D)

-- QX19 uses the printed wreath action, with all nonzero local symbols permuted and 0 fixed.
-- QX20 recovers the block partition from the weight-two binary words in beta(Omega).
-- QX21 uses three column blocks and three row blocks. The A blocks have GF(4) entries.
-- The classification of the canonical form, the two small-code statements, and the near-MDS
-- classification are stated here in full and await proofs.


private theorem qgCharacterSq {n : ℕ} {S : Submodule GqBit (GqError n)}
    {χ : Fin 4 × GqError n → ℂ} (hχ : gqCharacter S χ) (u : S) :
    χ (0,u.val)^2 = gqPhase (gqDot u.val.2 u.val.1) := by
  have he := qgCharactersCompose hχ u u
  have hz : (u+u).val = 0 := Prod.ext (gqAddSelf _) (gqAddSelf _)
  rw [hz,hχ.2.1,mul_one,← pow_two] at he
  exact he.symm

theorem qcoreProveCharacterOrbits : qcoreOrbits := by
  classical
  intro n k S hk hd _
  refine ⟨?_,fun χ hχ => qgBasisOfCharacter S hk hd hχ⟩
  intro χ ψ hχ hψ
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  let η (s : S) : GqBit := if ψ (0,s.val)=χ (0,s.val) then 0 else 1
  have hη (s : S) : ψ (0,s.val) = gqPhase (η s)*χ (0,s.val) := by
    have hs : ψ (0,s.val)^2=χ (0,s.val)^2 :=
      (qgCharacterSq hψ s).trans (qgCharacterSq hχ s).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with eq | neg
    · simp [η,eq,gqPhase]
    · by_cases he : ψ (0,s.val)=χ (0,s.val)
      · simp [η,he,gqPhase]
      · simp [η,he,gqPhase,neg]
  have hadd (s t : S) : η (s+t) = η s + η t := by
    apply gqPhaseInj
    apply mul_right_cancel₀ (hχ.2.2.1 (0,(s+t).val) (s+t).property)
    rw [← hη (s+t),gqPhaseAdd]
    have hp := qgCharactersCompose hψ s t
    rw [hη s,hη t] at hp
    have hc := qgCharactersCompose hχ s t
    apply mul_left_cancel₀ (gqPhaseNe (gqDot s.val.2 t.val.1))
    linear_combination hp + (gqPhase (η s) * gqPhase (η t)) * (-hc)
  let f : S →ₗ[GqBit] GqBit :=
    { toFun := η
      map_add' := hadd
      map_smul' := by
        intro r u
        rcases gqBitZOrO r with h | h <;> rw [h] <;> simp [η,hχ.2.1,hψ.2.1] }
  obtain ⟨F,hF⟩ := f.exists_extend
  let D := (qgSympForm n).toDual (qgSympFormNondegenerate n)
  let e := D.symm F
  refine ⟨e,?_⟩
  intro s hs
  have he : gqSymp e s.2 = η ⟨s.2,hs⟩ := by
    have eq := congrFun (congrArg DFunLike.coe (D.apply_symm_apply F)) s.2
    have hs' := LinearMap.congr_fun hF ⟨s.2,hs⟩
    exact eq.trans hs'
  have hc : χ s = Complex.I^s.1.val*χ (0,s.2) := qgCharacterAllPhases hχ hs s.1
  have hp : ψ s = Complex.I^s.1.val*ψ (0,s.2) := qgCharacterAllPhases hψ hs s.1
  rw [hp,hc,he,hη ⟨s.2,hs⟩]
  ring

theorem qcoreProvePureField : qcorePureField := by
  intro n k d C χ B hk hd hcard hord hmin S hχ hB hspan
  constructor
  · intro pure c hc hcz
    by_contra hlt
    let r := gqPhiInverse c
    have hp : gqPhi r = c := gqPhiRightInverse c
    have hD : gqDualMem S r := (qgCodeComapDual C r).mpr (hp ▸ hc)
    have hr : r ≠ 0 := by
      intro h0
      apply hcz
      rw [← hp,h0]
      exact (gqLinearPhi n).map_zero
    have hwt : gqWeight r < d := by
      rw [gqPhiWeight,hp]
      omega
    have hs := qgScalarOnSpace hB hspan hD (c := 0) (by
      intro i j
      simp [pure r hr hwt i j])
    let i : Fin (2^(n-k)) := ⟨0, by positivity⟩
    have hi : gqInner (B i) (B i)=1 := by simpa using hB i i
    have inv := qgPauli_invariant r (B i) (B i)
    rw [hs _ (qgBasisMember hspan i),qgInner_smul_left,qgInner_smul_right,hi] at inv
    norm_num at inv
  · intro h r hr hw i j
    have hn : ¬ gqDualMem S r := by
      intro hD
      have hphi : gqPhi r ≠ 0 := by
        intro hz
        apply hr
        apply (qgPhiEquiv n).injective
        exact hz.trans ((qgPhiEquiv n).map_zero).symm
      have hc := h (gqPhi r) ((qgCodeComapDual C r).mp hD) hphi
      rw [← gqPhiWeight] at hc
      omega
    have hi : gqInner (B i) (B i)=1 := by simpa using hB i i
    exact qgPauliOffDiagonalSpace hn hi (qgBasisMember hspan i) (qgBasisMember hspan j)

theorem qcoreProveStabilizerCode : qcoreThm1 := by
  intro n k d S hk hd hdim his hdist
  obtain ⟨χ,_,_,hχ,_⟩ := qdpCharacterExists S his
  obtain ⟨B,hB,_,hcor⟩ := qcoreProveEigenspaceCorrection n k d S hk hd hdim his hdist χ hχ
  exact ⟨B,hB,hcor⟩

private theorem qgPureImpliesIndependent {n K : ℕ} {B : Fin K → GqVector n}
    {Es : Finset (GqError n)} (hb : gqOrthBasis B) (hp : gqPureB B Es) : gqNondegenerateB B Es := by
  classical
  let E := WithLp.linearEquiv 2 ℂ (GqVector n)
  let F (p : Es × Fin K) := gqPauli p.1.val (B p.2)
  let V (p : Es × Fin K) := E.symm (F p)
  have hor : Orthonormal ℂ V := by
    rw [orthonormal_iff_ite]
    intro a b
    have hc (x y : GqVector n) : inner ℂ (E.symm x) (E.symm y) = gqInner x y := by
      change inner ℂ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = _
      rw [EuclideanSpace.inner_toLp_toLp]
      simp [dotProduct,gqInner,mul_comm]
    rw [show inner ℂ (V a) (V b) = gqInner (F a) (F b) from hc (F a) (F b)]
    by_cases h : a.1.val=b.1.val
    · have he : a.1=b.1 := Subtype.ext h
      have hi : a.2=b.2 ↔ a=b := ⟨fun h' => Prod.ext he h',fun h' => congrArg Prod.snd h'⟩
      change gqInner (gqPauli a.1.val (B a.2)) (gqPauli b.1.val (B b.2)) = _
      rw [h,qgPauli_invariant,hb]
      by_cases h' : a=b
      · rw [if_pos (hi.mpr h'),if_pos h']
      · rw [if_neg (mt hi.mp h'),if_neg h']
    · have hab : a≠b := fun he => h (congrArg (fun p : Es × Fin K => p.1.val) he)
      rw [if_neg hab]
      exact hp a.1.val a.1.property b.1.val b.1.property h a.2 b.2
  simpa [gqNondegenerateB,F,V,Function.comp_def] using
    hor.linearIndependent.map' E.toLinearMap (LinearMap.ker_eq_bot.mpr E.injective)

private theorem qgAdditiveIndependentImpliesPure {n K : ℕ} {B : Fin K → GqVector n}
    {Es : Finset (GqError n)} {S : Submodule GqBit (GqError n)} {χ : Fin 4 × GqError n → ℂ}
    (hK : 0 < K) (hb : gqOrthBasis B) (hc : gqCorrects B (gqAllPhases Es))
    (hi : gqIsotropic S) (hχ : gqCharacter S χ) (hs : gqSpans (gqEigenspace S χ) B)
    (hli : gqNondegenerateB B Es) : gqPureB B Es := by
  classical
  intro e he f hf hef i j
  let r := e+f
  have hnot : ¬ gqDualMem S r := by
    intro hd
    have hS := (qcoreProveQuantumCorrection n K S B χ (gqAllPhases Es) hK hi hχ hb hs).mp hc
      (0,e) he (0,f) hf hd
    let p : Es × Fin K := (⟨e,he⟩,i)
    let q : Es × Fin K := (⟨f,hf⟩,i)
    have hker : gqPauli r (B i) = fun x => χ (0,r)*B i x := by
      funext x
      simpa only [qgPhaseZero] using qgBasisMember hs i (0,r) hS x
    have hr : e+r=f := by dsimp [r]; rw [← add_assoc]; change (e+e)+f=f; rw [show e+e=0 from Prod.ext (gqAddSelf _) (gqAddSelf _),zero_add]
    have relation : χ (0,r) • gqPauli e (B i) = gqPhase (gqDot e.2 r.1) • gqPauli f (B i) := by
      funext x
      have hh := gqCompose e r (B i) x
      rw [hker,gqPhasePauliScale,hr] at hh
      exact hh
    have eq := LinearIndependent.eq_of_smul_apply_eq_smul_apply hli (χ (0,r))
      (gqPhase (gqDot e.2 r.1)) p q (hχ.2.2.1 (0,r) hS) relation
    exact hef (congrArg (fun p : Es × Fin K => p.1.val) eq)
  have hn : gqInner (B i) (B i)=1 := by simpa using hb i i
  have hh := qgRelativeInner (0,e) (0,f) (B i) (B j)
  simp only [qgPhaseZero] at hh
  rw [hh,qgPauliOffDiagonalSpace hnot hn (qgBasisMember hs i) (qgBasisMember hs j),mul_zero]

private def qgBitOne : GqBinary 1 := fun _ => 1

private theorem qgBitOneNeZero : qgBitOne ≠ (0 : GqBinary 1) := by
  intro h
  have hh : (1:GqBit)=0 := congrFun h 0
  exact (by decide : (1:GqBit)≠0) hh

private theorem qgOneCoordinateCases (v : GqBinary 1) : v=0 ∨ v=qgBitOne := by
  rcases gqBitZOrO (v 0) with h | h
  · left
    funext i
    have hi : i=0 := Subsingleton.elim _ _
    simpa [hi] using h
  · right
    funext i
    have hi : i=0 := Subsingleton.elim _ _
    simpa [hi,qgBitOne] using h

private theorem qgOneQubitInner (v w : GqVector 1) :
    gqInner v w = star (v 0)*w 0 + star (v qgBitOne)*w qgBitOne := by
  classical
  have hu : (Finset.univ : Finset (GqBinary 1)) = {0,qgBitOne} := by
    ext x
    simpa using qgOneCoordinateCases x
  unfold gqInner
  rw [hu]
  simp [qgBitOneNeZero,Ne.symm qgBitOneNeZero]

private noncomputable def qgExampleState : GqVector 1 :=
  fun j => if j = 0 then (3:ℂ)/5 else 4/5

private def qgExampleError : GqError 1 := (0,qgBitOne)

private theorem qgExampleErrorNeZero : qgExampleError≠0 :=
  fun h => qgBitOneNeZero (congrArg Prod.snd h)

private theorem qgZAtOne : gqDot qgBitOne qgBitOne = 1 := by simp [gqDot,qgBitOne,Fin.sum_univ_one]

private theorem qgExampleNonadditive : ∃ (n K : ℕ) (B : Fin K → GqVector n) (Es : Finset (GqError n)),
    0<K ∧ gqOrthBasis B ∧ gqCorrects B (gqAllPhases Es) ∧
      gqNondegenerateB B Es ∧ ¬ gqPureB B Es := by
  classical
  let B : Fin 1 → GqVector 1 := fun _ => qgExampleState
  let Es : Finset (GqError 1) := {0,qgExampleError}
  let a : Es × Fin 1 := (⟨0,by simp [Es]⟩,0)
  let b : Es × Fin 1 := (⟨qgExampleError,by simp [Es]⟩,0)
  have hba : b≠a := fun h => qgExampleErrorNeZero (congrArg (fun x : Es × Fin 1 => x.1.val) h)
  have hu : (Finset.univ : Finset (Es × Fin 1)) = {a,b} := by
    ext p
    have hm : p.1.val ∈ ({0,qgExampleError} : Finset (GqError 1)) := p.1.property
    have hp := (Finset.mem_insert.mp hm).imp id Finset.mem_singleton.mp
    simp only [Finset.mem_univ]
    refine ⟨fun _ => ?_,fun _ => trivial⟩
    rcases hp with h | h
    · have hp' : p=a := Prod.ext (Subtype.ext h) (Subsingleton.elim _ _)
      simp [hp']
    · have hp' : p=b := Prod.ext (Subtype.ext h) (Subsingleton.elim _ _)
      simp [hp']
  have h0 (i : Fin 1) : gqPauli (0 : GqError 1) (B i) = qgExampleState := by
    funext x
    simp [gqPauli,gqDot,gqPhase,B]
  have hz0 (i : Fin 1) : gqPauli qgExampleError (B i) 0 = 3/5 := by
    simp [gqPauli,qgExampleState,qgExampleError,gqDotZero,gqPhase,B]
  have hz1 (i : Fin 1) : gqPauli qgExampleError (B i) qgBitOne = -(4/5) := by
    norm_num [gqPauli,qgExampleState,qgExampleError,qgBitOneNeZero,qgZAtOne,gqPhase,B]
  refine ⟨1,1,B,Es,by decide,?_,?_,?_,?_⟩
  · intro i j
    have eq : i=j := Subsingleton.elim _ _
    rw [if_pos eq,qgOneQubitInner]
    norm_num [B,qgExampleState,qgBitOneNeZero]
  · intro e _ f _
    refine ⟨gqInner (gqPauliPhase e.1 e.2 (B 0)) (gqPauliPhase f.1 f.2 (B 0)),?_⟩
    intro i j
    rw [show i=0 from Subsingleton.elim _ _, show j=0 from Subsingleton.elim _ _,if_pos rfl]
  · unfold gqNondegenerateB
    rw [Fintype.linearIndependent_iff]
    intro c h p
    rw [hu,Finset.sum_insert (by simp [Ne.symm hba]),Finset.sum_singleton] at h
    have hfirst := congrFun h 0
    have hsecond := congrFun h qgBitOne
    change c a*gqPauli 0 (B 0) 0+c b*gqPauli qgExampleError (B 0) 0 = 0 at hfirst
    change c a*gqPauli 0 (B 0) qgBitOne+c b*gqPauli qgExampleError (B 0) qgBitOne=0 at hsecond
    rw [h0 0,hz0 0] at hfirst
    rw [h0 0,hz1 0] at hsecond
    simp [qgExampleState,qgBitOneNeZero] at hfirst hsecond
    have ha : c a = 0 := by linear_combination 5/6*hfirst+5/8*hsecond
    have hb : c b = 0 := by linear_combination 5/6*hfirst-5/8*hsecond
    have hp : p ∈ ({a,b} : Finset (Es × Fin 1)) := hu ▸ Finset.mem_univ p
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with h' | h' <;> simpa [h',ha,hb]
  · intro h
    have hh := h 0 (by simp [Es]) qgExampleError (by simp [Es]) (Ne.symm qgExampleErrorNeZero) 0 0
    rw [qgOneQubitInner,h0 0,hz0 0,hz1 0] at hh
    norm_num [qgExampleState,qgBitOneNeZero] at hh

theorem qcoreProvePureVsNondegenerate : qcorePureVsNondegenerate := by
  refine ⟨?_,?_,qgExampleNonadditive⟩
  · intro n K B Es _ hb _ hp
    exact qgPureImpliesIndependent hb hp
  · intro n K B Es S χ hK hb hc hi hχ hs
    exact ⟨qgPureImpliesIndependent hb, qgAdditiveIndependentImpliesPure hK hb hc hi hχ hs⟩


noncomputable def qcsRestrictions {n : ℕ} (S : Submodule GqBit (GqError n)) : Set (S → ℂ) :=
  {f | ∃ χ : Fin 4 × GqError n → ℂ, gqCharacter S χ ∧ f=fun s => χ (0,s.val)}

noncomputable def qcsRestrictedPairing {n : ℕ} (S : Submodule GqBit (GqError n)) :
    GqError n →ₗ[GqBit] Module.Dual GqBit S where
  toFun e := ((qgSympForm n) e).comp S.subtype
  map_add' e f := by
    ext s
    change (qgSympForm n) (e+f) s.val =
      (qgSympForm n) e s.val + (qgSympForm n) f s.val
    rw [map_add]
    rfl
  map_smul' a e := by
    ext s
    change (qgSympForm n) (a • e) s.val = a * (qgSympForm n) e s.val
    rw [map_smul]
    rfl

theorem qcsPairingOnto {n : ℕ} (S : Submodule GqBit (GqError n)) :
    Function.Surjective (qcsRestrictedPairing S) := by
  intro f
  obtain ⟨F,hF⟩ := f.exists_extend
  let E := (qgSympForm n).toDual (qgSympFormNondegenerate n)
  refine ⟨E.symm F,?_⟩
  ext s
  have h := congrFun (congrArg DFunLike.coe (E.apply_symm_apply F)) s.val
  exact h.trans (DFunLike.congr_fun hF s)

noncomputable def qcsTwist {n : ℕ} (S : Submodule GqBit (GqError n))
    (χ : Fin 4 × GqError n → ℂ) (e : GqError n) : Fin 4 × GqError n → ℂ :=
  fun s => gqPhase (gqSymp e s.2)*χ s

theorem qcsTwistCharacter {n : ℕ} {S : Submodule GqBit (GqError n)}
    {χ : Fin 4 × GqError n → ℂ} (h : gqCharacter S χ) (e : GqError n) :
    gqCharacter S (qcsTwist S χ e) := by
  have hz : gqSymp e 0 = 0 := ((qgSympForm n) e).map_zero
  refine ⟨?_,?_,?_,?_⟩
  · simp [qcsTwist,hz,gqPhase,h.1]
  · simp [qcsTwist,hz,gqPhase,h.2.1]
  · intro s hs
    exact mul_ne_zero (gqPhaseNe _) (h.2.2.1 s hs)
  · intro s t hs ht
    have hab : gqSymp e (s.2+t.2) = gqSymp e s.2 + gqSymp e t.2 :=
      ((qgSympForm n) e).map_add _ _
    change gqPhase (gqSymp e (s.2+t.2))*χ (gqGroupMultiply s t) =
      (gqPhase (gqSymp e s.2)*χ s)*(gqPhase (gqSymp e t.2)*χ t)
    rw [hab,gqPhaseAdd,h.2.2.2 s t hs ht]
    ring

noncomputable def qcsParameter {n : ℕ} (S : Submodule GqBit (GqError n))
    (χ : Fin 4 × GqError n → ℂ) (f : Module.Dual GqBit S) : S → ℂ :=
  fun s => gqPhase (f s)*χ (0,s.val)

theorem qcsParameterInjective {n : ℕ} {S : Submodule GqBit (GqError n)}
    {χ : Fin 4 × GqError n → ℂ} (h : gqCharacter S χ) :
    Function.Injective (qcsParameter S χ) := by
  intro f g hfg
  ext s
  apply gqPhaseInj
  apply mul_right_cancel₀ (h.2.2.1 (0,s.val) s.property)
  exact congrFun hfg s

theorem qcsRestrictionRange {n k : ℕ} (S : Submodule GqBit (GqError n))
    (hk : k≤n) (hr : Module.finrank GqBit S=n-k) (hI : gqIsotropic S)
    {χ : Fin 4 × GqError n → ℂ} (hχ : gqCharacter S χ) :
    qcsRestrictions S = Set.range (qcsParameter S χ) := by
  ext f
  constructor
  · rintro ⟨ψ,hψ,rfl⟩
    obtain ⟨e,he⟩ := (qcoreProveCharacterOrbits n k S hk hr hI).1 χ ψ hχ hψ
    exact ⟨qcsRestrictedPairing S e, funext (fun s => (he (0,s.val) s.property).symm)⟩
  · rintro ⟨f,rfl⟩
    obtain ⟨e,rfl⟩ := qcsPairingOnto S f
    exact ⟨qcsTwist S χ e,qcsTwistCharacter hχ e,rfl⟩

theorem qcsOrbitKernel {n : ℕ} (S : Submodule GqBit (GqError n))
    {χ : Fin 4 × GqError n → ℂ} (hχ : gqCharacter S χ) (e f : GqError n) :
    qcsParameter S χ (qcsRestrictedPairing S e) =
        qcsParameter S χ (qcsRestrictedPairing S f) ↔
      gqDualMem S (e+f) := by
  have htwo (a b : GqBit) : a+b=0 ↔ a=b := by
    rcases gqBitZOrO a with h | h <;> rcases gqBitZOrO b with h' | h' <;>
      subst a <;> subst b <;> decide
  constructor
  · intro h s hs
    have he := DFunLike.congr_fun (qcsParameterInjective hχ h) ⟨s,hs⟩
    change gqSymp e s = gqSymp f s at he
    change ((qgSympForm n) (e+f)) s=0
    rw [map_add]
    exact (htwo _ _).2 he
  · intro h
    apply congrArg (qcsParameter S χ)
    ext s
    apply (htwo _ _).1
    have he := h s.val s.property
    change ((qgSympForm n) e) s.val + ((qgSympForm n) f) s.val = 0
    simpa only [gqDualMem,show gqSymp (e+f) s.val = ((qgSympForm n) (e+f)) s.val from rfl,
      map_add, LinearMap.add_apply] using he

theorem qcsDifferentOrthogonal {n : ℕ} {S : Submodule GqBit (GqError n)}
    {χ ψ : Fin 4 × GqError n → ℂ} (hχ : gqCharacter S χ) (hψ : gqCharacter S ψ)
    {v w : GqVector n} (hv : gqEigenspace S χ v) (hw : gqEigenspace S ψ w)
    (hnorm : gqInner v v=1)
    (hne : (fun s : S => χ (0,s.val)) ≠ (fun s : S => ψ (0,s.val))) :
    gqInner v w=0 := by
  obtain ⟨s,hs⟩ : ∃ s : S, χ (0,s.val) ≠ ψ (0,s.val) := by
    by_contra! hh
    exact hne (funext hh)
  have he : ψ (0,s.val) = -χ (0,s.val) := by
    have hsq : ψ (0,s.val)^2 = χ (0,s.val)^2 :=
      (qgCharacterSq hψ s).trans (qgCharacterSq hχ s).symm
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left (Ne.symm hs)
  have hv' : gqPauli s.val v = fun z => χ (0,s.val)*v z :=
    funext (fun z => by simpa [gqPauliPhase] using hv (0,s.val) s.property z)
  have hw' : gqPauli s.val w = fun z => -(χ (0,s.val))*w z :=
    funext (fun z => by simpa [gqPauliPhase,he] using hw (0,s.val) s.property z)
  have hn := qgPauli_invariant s.val v v
  rw [hv',qgInner_smul_left,qgInner_smul_right,hnorm,mul_one] at hn
  have h := qgPauli_invariant s.val v w
  rw [hv',hw',qgInner_smul_left,qgInner_smul_right,neg_mul,mul_neg,← mul_assoc,hn,one_mul] at h
  linear_combination -1/2 * h

noncomputable def qcsInnerLinear {n : ℕ} (x : GqVector n) : GqVector n →ₗ[ℂ] ℂ where
  toFun := gqInner x
  map_add' y z := by simp [gqInner,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c y := qgInner_smul_right c x y

noncomputable def qcsPrintedEigenspaces : Prop :=
  ∀ (n k : ℕ) (S : Submodule GqBit (GqError n)),
    k≤n → Module.finrank GqBit S=n-k → gqIsotropic S →
    Nat.card (qcsRestrictions S) = 2^(n-k) ∧
    Nat.card (GqError n ⧸ (qcsRestrictedPairing S).ker) = 2^(n-k) ∧
    (∀ χ, gqCharacter S χ →
      (∀ s, s.2∈S → (qcsTwist S χ 0) s=χ s) ∧
      (∀ e f, qcsParameter S χ (qcsRestrictedPairing S e) =
        qcsParameter S χ (qcsRestrictedPairing S f) ↔ gqDualMem S (e+f)) ∧
      Set.range (fun e : GqError n => qcsParameter S χ (qcsRestrictedPairing S e)) =
        qcsRestrictions S) ∧
    ∃ (B : qcsRestrictions S → Fin (2^k) → GqVector n)
      (lift : qcsRestrictions S → Fin 4 × GqError n → ℂ),
      (∀ χ, gqCharacter S (lift χ) ∧
        (∀ s : S, χ.val s = lift χ (0,s.val)) ∧
        gqSpans (gqEigenspace S (lift χ)) (B χ)) ∧
      (∀ i j : qcsRestrictions S × Fin (2^k),
        gqInner (B i.1 i.2) (B j.1 j.2) = @ite ℂ (i=j) (Classical.propDecidable _) 1 0) ∧
      Submodule.span ℂ (Set.range (fun i : qcsRestrictions S × Fin (2^k) => B i.1 i.2)) = ⊤

set_option maxHeartbeats 2500000 in
theorem qcsProvePrintedEigenspaces : qcsPrintedEigenspaces := by
  classical
  intro n k S hk hr hI
  obtain ⟨χ,_,_,hχ,_⟩ := qdpCharacterExists S hI
  have hEq := qcsRestrictionRange S hk hr hI hχ
  letI : Finite (Module.Dual GqBit S) :=
    Finite.of_injective (fun f : Module.Dual GqBit S => (f : S → GqBit)) DFunLike.coe_injective
  letI : Fintype (Module.Dual GqBit S) := Fintype.ofFinite _
  let E : Module.Dual GqBit S ≃ qcsRestrictions S :=
    (Equiv.ofInjective _ (qcsParameterInjective hχ)).trans (Equiv.subtypeEquivRight (fun f => by rw [hEq]))
  have hdim : Nat.card (Module.Dual GqBit S) = 2^(n-k) := by
    rw [Nat.card_eq_fintype_card, @Module.card_eq_pow_finrank (K := GqBit), Subspace.dual_finrank_eq, hr, ZMod.card]
  have hcount : Nat.card (qcsRestrictions S) = 2^(n-k) :=
    (Nat.card_congr E.symm).trans hdim
  let W := (qcsRestrictedPairing S).quotKerEquivOfSurjective (qcsPairingOnto S)
  letI : Finite (qcsRestrictions S) := Finite.of_equiv _ E
  letI : Fintype (qcsRestrictions S) := Fintype.ofFinite _
  letI : Nonempty (qcsRestrictions S) := ⟨⟨_,⟨χ,hχ,rfl⟩⟩⟩
  letI : NeZero (2^k : ℕ) := ⟨by positivity⟩
  refine ⟨hcount,(Nat.card_congr W.toEquiv).trans hdim,?_,?_⟩
  · intro ψ hψ
    refine ⟨?_,qcsOrbitKernel S hψ,?_⟩
    · intro s _
      simp [qcsTwist,show gqSymp (0 : GqError n) s.2 = 0 by
        change ((qgSympForm n) 0) s.2 = 0
        simp,gqPhase]
    · rw [qcsRestrictionRange S hk hr hI hψ]
      ext f
      constructor
      · rintro ⟨e,rfl⟩
        exact ⟨qcsRestrictedPairing S e,rfl⟩
      · rintro ⟨u,rfl⟩
        obtain ⟨e,rfl⟩ := qcsPairingOnto S u
        exact ⟨e,rfl⟩
  · have hLift (ψ : qcsRestrictions S) := ψ.property
    choose lift hlift using hLift
    have hb (ψ : qcsRestrictions S) := qgBasisOfCharacter S hk hr (hlift ψ).1
    choose B hOB hspan using hb
    let b (i : qcsRestrictions S × Fin (2^k)) := B i.1 i.2
    have ho (i j : qcsRestrictions S × Fin (2^k)) :
        gqInner (b i) (b j) = if i=j then 1 else 0 := by
      obtain ⟨a,i⟩ := i
      obtain ⟨c,j⟩ := j
      by_cases h : a=c
      · subst c
        simpa [b,Prod.mk.injEq] using hOB a i j
      · have hn : (fun s : S => lift a (0,s.val)) ≠ (fun s : S => lift c (0,s.val)) := by
          intro he
          exact h (Subtype.ext ((hlift a).2.trans (he.trans (hlift c).2.symm)))
        have hi : gqInner (B a i) (B a i)=1 := by simpa using hOB a i i
        have hz := qcsDifferentOrthogonal (hlift a).1 (hlift c).1
          (qgBasisMember (hspan a) i) (qgBasisMember (hspan c) j) hi hn
        simpa [b,Prod.mk.injEq,h] using hz
    refine ⟨B,lift,fun ψ => ⟨(hlift ψ).1,fun s => congrFun (hlift ψ).2 s,hspan ψ⟩,?_,?_⟩
    · intro i j
      by_cases hh : i=j <;> simpa [b,hh] using ho i j
    · have hLI : LinearIndependent ℂ b := by
        rw [Fintype.linearIndependent_iff]
        intro c h i
        have he := congrArg (qcsInnerLinear (b i)) h
        simp only [map_sum,map_zero,map_smul] at he
        change (∑ j, c j * gqInner (b i) (b j)) = 0 at he
        simp only [ho,mul_ite,mul_one,mul_zero] at he
        have he' : (∑ j, if j=i then c j else 0) = 0 := by
          simpa only [eq_comm] using he.symm
        have eq : (∑ j, if j=i then c j else 0) = c i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj
            exact if_neg hj
          · simp
        exact eq.symm.trans he'
      apply hLI.span_eq_top_of_card_eq_finrank
      rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, hcount, Fintype.card_fin, ← pow_add]
      simp [GqVector,GqBinary,GqBit, Module.finrank_pi, Fintype.card_fun, Fintype.card_fin,
        ZMod.card, Nat.sub_add_cancel hk]


def qtableIIIActual : Prop :=
  ∀ cell ∈ gtPrintedBoundCells,
    (∃ C : gbWords cell.1, gbQCode cell.1 cell.2.1 cell.2.2.1 C) ∧
      ∀ d (C : gbWords cell.1),
        gbQCode cell.1 cell.2.1 d C → d ≤ cell.2.2.2.1

def qfigureOneImpure : Prop :=
  ∃ w ∈ gtFigOneStabilizer, w ≠ (0,0) ∧
    gtInDual 25 gtFigOneStabilizer w = true ∧ gtWeight 25 w < 9

theorem qproveFigureOneImpure : qfigureOneImpure := by
  refine ⟨gtPack (gtFigure1[0]!), ?_⟩
  decide


def qfrHammingSphere : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    let n := (4^m-1)/3
    (∑ j ∈ Finset.range 2, 3^j * n.choose j) = 2^(2*m)

theorem qfrPowerFourForm (m : ℕ) : ∃ q : ℕ, 4^m = 3*q+1 := by
  induction m with
  | zero => exact ⟨0, by decide⟩
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨4*q+1, ?_⟩
    rw [pow_succ, hq]
    ring

theorem qfrProveHammingSphere : qfrHammingSphere := by
  intro m hm
  obtain ⟨q,hq⟩ := qfrPowerFourForm m
  simp [Finset.sum_range_succ, hq, pow_mul, Nat.add_comm]


local instance : Fact (Nat.Prime 2) := ⟨by decide⟩


open Polynomial in
def qfrConstaDistinct : Prop :=
  ∀ n : ℕ, Odd n → ∀ κ : GaloisField 2 2, κ ≠ 0 →
    Squarefree ((X ^ n : Polynomial (GaloisField 2 2)) - C κ)

open Polynomial in
theorem qfrProveConstaDistinct : qfrConstaDistinct := by
  intro n hodd κ hκ
  have hn : ¬ 2 ∣ n := by
    obtain ⟨a, ha⟩ := hodd
    omega
  exact (separable_X_pow_sub_C' 2 n κ hn hκ).squarefree

def qfrPropagateCodes : Prop :=
  ∀ n k d : ℕ, 0 < k → gcCode n k d → ∀ m : ℕ, n ≤ m → gcCode m k d

theorem qfrPadOne {n k d : ℕ} (hk : 0<k) (hc : gcCode n k d) :
    gcCode (n+1) k d := by
  obtain ⟨C,hC⟩ := hc
  have hA := gcAxisCode 1 (by decide)
  have combOld := gcDirectCode hC hA
  rw [Nat.add_zero] at combOld
  have comb : gcCodeOn k d (gcDirect C (gcBinaryAxisCode 1)) := by
    refine ⟨combOld.1,combOld.2.1,combOld.2.2.1,combOld.2.2.2.1,?_,by omega⟩
    intro u du nmem
    have ud := (gcDirectDualMember hC.2.1.1 hA.2.1.1 u).mp du
    have vmem : gcRight u ∈ gcBinaryAxisCode 1 := by
      change gcRight u ∈ gcAsSet (gcBinaryAxisCode 1)
      exact gcAxisDual 1 ▸ ud.2
    have ni : gcLeft u ∉ C := fun h => nmem ((gcDirectMember _ _ _).mpr ⟨h,vmem⟩)
    rw [gcWeightSplit]
    exact (hC.2.2.2.2.1 _ ud.1 ni).trans (Nat.le_add_right _ _)
  exact ⟨_, gcRelabelCode finSumFinEquiv comb⟩

theorem qfrProvePropagateCodes : qfrPropagateCodes := by
  intro n k d hk hc m hm
  induction m, hm using Nat.le_induction with
  | base => exact hc
  | succ j hj ih => exact qfrPadOne hk ih


open scoped BigOperators

def qfrSimplexForm {m : ℕ} (f : gcBinaryWord m ≃+ gcBinaryWord m)
    (a : gcBinaryWord m) (s t : GcBit) : GcWord (gcBinaryWord m) :=
  fun i => (gcBinaryDot a i+s, gcBinaryDot (f a) i+t)

lemma qfrSimplexGeneratedIff {m : ℕ} (f : gcBinaryWord m ≃+ gcBinaryWord m)
    (u : GcWord (gcBinaryWord m)) :
    gcSimplexGenerated f u ↔ ∃ a s t, u = qfrSimplexForm f a s t := by
  constructor
  · rintro ⟨a,s,t,h⟩
    refine ⟨a,s,t,?_⟩
    funext i
    rw [h]
    simp [qfrSimplexForm,gcSimplexWord,gcMul,gcOmega,Prod.mk_add_mk]
  · rintro ⟨a,s,t,rfl⟩
    refine ⟨a,s,t,?_⟩
    intro i
    simp [qfrSimplexForm,gcSimplexWord,gcMul,gcOmega,Prod.mk_add_mk]

lemma qfrBinaryDotAdd {m : ℕ} (a b i : gcBinaryWord m) :
    gcBinaryDot (a+b) i = gcBinaryDot a i + gcBinaryDot b i := by
  simp [gcBinaryDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma qfrBinaryDotZero {m : ℕ} (a : gcBinaryWord m) :
    gcBinaryDot a 0 = 0 ∧ gcBinaryDot 0 a = 0 := by
  simp [gcBinaryDot]

lemma qfrBinaryDotInj {m : ℕ} {a b : gcBinaryWord m}
    (h : ∀ i, gcBinaryDot a i = gcBinaryDot b i) : a=b := by
  funext i
  simpa [gcBinaryDot, Pi.single_apply, mul_ite] using h (Pi.single i 1)

lemma qfrBitAddSelf (a : GcBit) : a+a = 0 := by
  fin_cases a <;> decide

lemma qfrSimplexGcRot {m : ℕ} (u : GcWord (gcBinaryWord m)) (i : gcBinaryWord m) :
    (gcRot u i).1 = (u i).2 ∧ (gcRot u i).2 = (u i).1+(u i).2 := by
  simp [gcRot,gcMul,gcOmega]

def qfrSimplexLinear : Prop :=
  ∀ (m : ℕ) (f : gcBinaryWord m ≃+ gcBinaryWord m),
    0 < m → (∀ a, f a = a → a = 0) →
      (gcLinear {u | gcSimplexGenerated f u} ↔
        ∀ a, f (f a) + f a + a = 0)

theorem qfrProveSimplexLinear : qfrSimplexLinear := by
  intro m f _ _
  constructor
  · intro h a
    have ha : qfrSimplexForm f a 0 0 ∈ {u | gcSimplexGenerated f u} :=
      (qfrSimplexGeneratedIff f _).2 ⟨a,0,0,rfl⟩
    obtain ⟨b,s,t,hb⟩ := (qfrSimplexGeneratedIff f _).1 (h.2 _ ha)
    have hh (i : gcBinaryWord m) := qfrSimplexGcRot (qfrSimplexForm f a 0 0) i
    have hx := congrFun hb 0
    have hs : s = 0 := by
      have hf := (hh 0).1
      rw [hx] at hf
      simpa [qfrSimplexForm, qfrBinaryDotZero] using hf
    have ht : t = 0 := by
      have hf := (hh 0).2
      rw [hx] at hf
      simpa [qfrSimplexForm, qfrBinaryDotZero] using hf
    have hbfa : b = f a := by
      apply qfrBinaryDotInj
      intro i
      have hh1 := (hh i).1
      rw [congrFun hb i] at hh1
      simpa [qfrSimplexForm, hs] using hh1
    have hfb : f b = a+f a := by
      apply qfrBinaryDotInj
      intro i
      have hh2 := (hh i).2
      rw [congrFun hb i] at hh2
      simpa [qfrSimplexForm, ht, qfrBinaryDotAdd] using hh2
    rw [hbfa] at hfb
    rw [hfb]
    ext i
    simp only [Pi.add_apply, Pi.zero_apply]
    calc
      a i+f a i+f a i+a i = (a i+a i)+(f a i+f a i) := by ac_rfl
      _ = 0 := by simp [qfrBitAddSelf]
  · intro h
    refine ⟨⟨?_,?_⟩,?_⟩
    · exact (qfrSimplexGeneratedIff f _).2 ⟨0,0,0,by
        funext i
        simpa [qfrSimplexForm, qfrBinaryDotZero] using (show (0 : GcFour) = (0,0) from rfl)⟩
    · intro a ha b hb
      obtain ⟨x,s,t,rfl⟩ := (qfrSimplexGeneratedIff f _).1 ha
      obtain ⟨y,u,v,rfl⟩ := (qfrSimplexGeneratedIff f _).1 hb
      refine (qfrSimplexGeneratedIff f _).2 ⟨x+y,s+u,t+v,?_⟩
      funext i
      simp only [qfrSimplexForm, Pi.add_apply, Prod.mk_add_mk, qfrBinaryDotAdd, map_add]
      congr 1 <;> ac_rfl
    · intro u hu
      obtain ⟨a,s,t,rfl⟩ := (qfrSimplexGeneratedIff f _).1 hu
      refine (qfrSimplexGeneratedIff f _).2 ⟨f a,t,s+t,?_⟩
      funext i
      have hff : f (f a) = a+f a := by
        have e := h a
        funext j
        have e' := congrFun e j
        simp only [Pi.add_apply, Pi.zero_apply] at e' ⊢
        calc
          f (f a) j = f (f a) j + ((a j+a j)+(f a j+f a j)) := by
            simp [qfrBitAddSelf]
          _ = (f (f a) j + f a j + a j) + (a j+f a j) := by ac_rfl
          _ = a j+f a j := by rw [e',zero_add]
      apply Prod.ext
      · exact (qfrSimplexGcRot (qfrSimplexForm f a s t) i).1
      · rw [(qfrSimplexGcRot (qfrSimplexForm f a s t) i).2]
        simp only [qfrSimplexForm,hff,qfrBinaryDotAdd]
        ac_rfl


lemma qfrBinaryDotRightAdd {m : ℕ} (a i j : gcBinaryWord m) :
    gcBinaryDot a (i+j) = gcBinaryDot a i + gcBinaryDot a j := by
  simp [gcBinaryDot,Pi.add_apply,mul_add,Finset.sum_add_distrib]

lemma qfrBitCases (a : GcBit) : a = 0 ∨ a = 1 := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  exact h a

lemma qfrDotNonzero {m : ℕ} {a : gcBinaryWord m} (ha : a ≠ 0) :
    ∃ i, gcBinaryDot a i = 1 := by
  by_contra! h
  apply ha
  apply qfrBinaryDotInj
  intro i
  exact ((qfrBitCases (gcBinaryDot a i)).resolve_right (h i)).trans (qfrBinaryDotZero i).2.symm

def qfrEval2 {m : ℕ} (a b i : gcBinaryWord m) : GcFour :=
  (gcBinaryDot a i,gcBinaryDot b i)

lemma qfrEval2Add {m : ℕ} (a b i j : gcBinaryWord m) :
    qfrEval2 a b (i+j) = qfrEval2 a b i + qfrEval2 a b j := by
  simp [qfrEval2,qfrBinaryDotRightAdd,Prod.mk_add_mk]

lemma qfrEval2Zero {m : ℕ} (a b : gcBinaryWord m) : qfrEval2 a b 0 = 0 := by
  simp [qfrEval2,qfrBinaryDotZero]

lemma qfrEval2Surj {m : ℕ} {a b : gcBinaryWord m} (ha : a≠0) (hb : b≠0) (hab : a≠b) :
    Function.Surjective (qfrEval2 a b) := by
  obtain ⟨u,hu⟩ := qfrDotNonzero ha
  obtain ⟨v,hv⟩ := qfrDotNonzero hb
  obtain ⟨w,hw⟩ : ∃ i, gcBinaryDot a i ≠ gcBinaryDot b i := by
    by_contra! h
    exact hab (qfrBinaryDotInj h)
  have p (i : gcBinaryWord m) (s t : GcBit) (hs : gcBinaryDot a i = s) (ht : gcBinaryDot b i = t) :
      qfrEval2 a b i = (s,t) := Prod.ext hs ht
  obtain ⟨x,hx,y,hy⟩ :
      ∃ x : gcBinaryWord m, qfrEval2 a b x = (1,0) ∧
      ∃ y : gcBinaryWord m, qfrEval2 a b y = (0,1) := by
    rcases qfrBitCases (gcBinaryDot b u) with hu0 | hu1
    · refine ⟨u,p u 1 0 hu hu0,?_⟩
      rcases qfrBitCases (gcBinaryDot a v) with hv0 | hv1
      · exact ⟨v,p v 0 1 hv0 hv⟩
      · refine ⟨u+v,?_⟩
        rw [qfrEval2Add,p u 1 0 hu hu0,p v 1 1 hv1 hv]
        decide
    · rcases qfrBitCases (gcBinaryDot a w) with hw0 | hw1
      · have hb1 := (qfrBitCases (gcBinaryDot b w)).resolve_left (fun z => hw (hw0.trans z.symm))
        refine ⟨u+w,?_,w,p w 0 1 hw0 hb1⟩
        rw [qfrEval2Add,p u 1 1 hu hu1,p w 0 1 hw0 hb1]
        decide
      · have hb0 := (qfrBitCases (gcBinaryDot b w)).resolve_right (fun z => hw (hw1.trans z.symm))
        refine ⟨w,p w 1 0 hw1 hb0,u+w,?_⟩
        rw [qfrEval2Add,p u 1 1 hu hu1,p w 1 0 hw1 hb0]
        decide
  rintro ⟨s,t⟩
  rcases qfrBitCases s with rfl | rfl <;> rcases qfrBitCases t with rfl | rfl
  · exact ⟨0,qfrEval2Zero a b⟩
  · exact ⟨y,hy⟩
  · exact ⟨x,hx⟩
  · refine ⟨x+y,?_⟩
    rw [qfrEval2Add,hx,hy]
    decide

lemma qfrFullIffNonzero {m : ℕ} (w : GcWord (gcBinaryWord m)) :
    gcWeight w = 2^m ↔ ∀ i, w i ≠ 0 := by
  have card : Fintype.card (gcBinaryWord m) = 2^m := by
    simp [gcBinaryWord,GcBit,ZMod.card]
  rw [←card]
  unfold gcWeight gcSupport
  constructor
  · intro h i
    have hU := Finset.eq_univ_of_card (Finset.univ.filter (fun i => w i ≠ 0)) h
    have hi : i ∈ (Finset.univ.filter (fun i => w i ≠ 0)) := by
      rw [hU]
      exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  · intro h
    simp [h]

def qfrConstLinearMap (m : ℕ) : GcFour →ₗ[GcBit] GcWord (gcBinaryWord m) where
  toFun := fun a _ => a
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

lemma qfrConstMapInj (m : ℕ) : Function.Injective (qfrConstLinearMap m) := by
  intro a b h
  exact congrFun h 0

noncomputable def qfrTopWeightModule {m : ℕ} (f : gcBinaryWord m ≃+ gcBinaryWord m) :
    Submodule GcBit (GcWord (gcBinaryWord m)) :=
  Submodule.span GcBit {w | gcSimplexGenerated f w ∧ gcWeight w = 2^m}

def qfrSimplexTopDimension : Prop :=
  ∀ (m : ℕ) (f : gcBinaryWord m ≃+ gcBinaryWord m),
    0<m → (∀ a, f a = a → a = 0) → Module.finrank GcBit (qfrTopWeightModule f) = 2

theorem qfrSimplexTopRange {m : ℕ} (f : gcBinaryWord m ≃+ gcBinaryWord m)
    (hf : ∀ a, f a = a → a = 0) : qfrTopWeightModule f = LinearMap.range (qfrConstLinearMap m) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro w hw
    obtain ⟨hw1,hw2⟩ := hw
    obtain ⟨a,s,t,rfl⟩ := (qfrSimplexGeneratedIff f _).1 hw1
    by_cases haz : a = 0
    · subst a
      use (s,t)
      funext i
      simp [qfrConstLinearMap,qfrSimplexForm,qfrBinaryDotZero]
    · have hb : f a ≠ 0 := fun z => haz (f.injective (z.trans f.map_zero.symm))
      have hne : a ≠ f a := fun z => haz (hf a z.symm)
      obtain ⟨i,hi⟩ := qfrEval2Surj haz hb hne (s,t)
      have s0 := congrArg Prod.fst hi
      have t0 := congrArg Prod.snd hi
      change gcBinaryDot a i = s at s0
      change gcBinaryDot (f a) i = t at t0
      have bad := (qfrFullIffNonzero _).mp hw2 i
      exact False.elim (bad (by simp [qfrSimplexForm,s0,t0,qfrBitAddSelf]))
  · rintro _ ⟨a,rfl⟩
    by_cases ha : a=0
    · subst a
      exact (qfrTopWeightModule f).zero_mem
    · apply Submodule.subset_span
      refine ⟨(qfrSimplexGeneratedIff f _).2 ⟨0,a.1,a.2,?_⟩,
        (qfrFullIffNonzero _).2 (fun _ => ha)⟩
      funext i
      simp [qfrConstLinearMap,qfrSimplexForm,qfrBinaryDotZero]

theorem qfrProveSimplexTopDimension : qfrSimplexTopDimension := by
  intro m f _ hf
  rw [qfrSimplexTopRange f hf]
  rw [← LinearEquiv.finrank_eq (LinearEquiv.ofInjective (qfrConstLinearMap m) (qfrConstMapInj m))]
  simp [GcFour,Module.finrank_prod]


open scoped BigOperators

def qfrLPWValue (n : ℕ) (A : Fin (n+1) → ℝ) (x y : ℝ) : ℝ :=
  ∑ j, A j * x^(n-j.val) * y^j.val

def qfrGeneralLPW (n d : ℕ) (K : ℝ) (W Wp S : Fin (n+1) → ℝ) : Prop :=
  W 0 = 1 ∧ Wp 0 = 1 ∧
  (∀ x y, qfrLPWValue n Wp x y = K * qfrLPWValue n W ((x+3*y)/2) ((x-y)/2)) ∧
  (∀ x y, qfrLPWValue n S x y = K * qfrLPWValue n W ((x+3*y)/2) ((y-x)/2)) ∧
  (∀ j : Fin (n+1), j.val < d → Wp j = W j) ∧
  ∀ j : Fin (n+1), 0 ≤ W j ∧ 0 ≤ Wp j - W j ∧ 0 ≤ S j

def qfrLPExists (n d : ℕ) (K : ℝ) : Prop :=
  ∃ W Wp S, qfrGeneralLPW n d K W Wp S

def qfrLPMax (n d : ℕ) (K : ℝ) : Prop :=
  1 < K ∧ qfrLPExists n d K ∧ ∀ L, 1 < L → qfrLPExists n d L → L ≤ K

def qfrLPPure (n d : ℕ) (W : Fin (n+1) → ℝ) : Prop :=
  ∀ j : Fin (n+1), 0 < j.val → j.val < d → W j = 0

def qfrPurityConjectureAt (n d : ℕ) : Prop :=
  ∀ K, qfrLPMax n d K → ∀ W Wp S,
    qfrGeneralLPW n d K W Wp S → qfrLPPure n d W

def qfrPurityConjecture : Prop := ∀ n d, qfrPurityConjectureAt n d

def qfrPurityN50 : Prop := ∀ n d, n ≤ 50 → qfrPurityConjectureAt n d

def qfrRawQuantumCode (n K d : ℕ) : Prop :=
  0 < K ∧ 0 < d ∧ ∃ B : Fin K → GqVector n, gqOrthBasis B ∧
  ∀ e : GqError n, 0 < gqWeight e → gqWeight e < d →
    ∃ c : ℂ, (K = 1 → c = 0) ∧ ∀ a b,
      gqInner (B a) (gqPauli e (B b)) = if a=b then c else 0

def qfrNonadditiveLP : Prop :=
  ∀ n K d, qfrRawQuantumCode n K d → qfrLPExists n d (K : ℝ)

def qfrPrintedNonadditiveUpper : Prop :=
  gtSpecialUpperMarks.length = 10 ∧
  ∀ (n k lo hi lower upper : ℕ),
    (n,k,lo,hi,lower,upper) ∈ gtPrintedBoundCells → upper ≠ 2 → upper ≠ 3 →
    ∀ d, qfrRawQuantumCode n (2^k) d → d ≤ hi

def qfrPureLPEqualAcrossTable : Prop :=
  ∀ (n k lo hi lower upper : ℕ),
    (n,k,lo,hi,lower,upper) ∈ gtPrintedBoundCells →
    ∀ d, (∃ A Ap, gbLPFeasible n k d A Ap) ↔
      ∃ A Ap, gbLPFeasible n k d A Ap ∧ ∀ j, 2 ≤ j → j < d → A j = 0

def qfrTableAlphaImpure : Prop :=
  ∀ (n k lo hi lower : ℕ), (n,k,lo,hi,lower,1) ∈ gtPrintedBoundCells →
    ∀ C : gbWords n, gbQCode n k hi C → ¬ gbPure n k hi C

def qfrNoShortK1 : Prop :=
  ∀ n : ℕ, n ≤ 10 → ¬ ∃ C : gbWords n, gbQCode n 1 5 C

def qfrSevenImpossible : Prop :=
  ∀ (n k d : ℕ), (n,k,d) ∈ ([(7,0,4),(15,4,5),(15,7,4),(16,8,4),
    (19,3,3),(22,14,4),(25,0,10)] : List (ℕ × ℕ × ℕ)) →
    ¬ ∃ C : gbWords n, gbQCode n k d C

def qfrLength24Even : Prop :=
  ∀ C : gbWords 24, gbSelfDual C → gbMinWeight C 10 → gbEven C

def qfrClassicalLinear {n : ℕ} (C : gbWords n) : Prop :=
  gbAdditive C ∧ ∀ w ∈ C, (fun i => ((w i).2,(w i).1+(w i).2) : gbWord n) ∈ C

def qfrClassical30 (C : gbWords 30) : Prop :=
  qfrClassicalLinear C ∧ C.card = 4^18 ∧ gbMinWeight C 8

def qfrConditional30 : Prop :=
  (∃ C : gbWords 30, qfrClassical30 C) ∧
  ∀ C : gbWords 30, qfrClassical30 C → gbDual C ⊆ C → gbQCode 30 6 8 (gbDual C)

def qfrEvenEquality : Prop :=
  ∀ n, n ∈ ([(2 : ℕ),4,6,8,10,12,14,16,18,20,22,28,30] : List ℕ) →
    ∃ C : gbWords n, gbSelfDual C ∧ gbEven C ∧ gbMinWeight C (2*(n/6)+2) ∧
      (n ≠ 12 → qfrClassicalLinear C)


open scoped BigOperators

inductive qfrTerm where
  | mass | dual (j : ℕ) | shadow (j : ℕ)
  deriving DecidableEq

def qfrTermCoeff (n k : ℕ) (r : ℕ) : qfrTerm → ℚ
  | .mass => if r=0 then 1 - 2^(n-k) else 1
  | .dual j => gbKrawtchouk j r n - if j=r then 2^(n-k) else 0
  | .shadow j => (-1)^r * gbKrawtchouk j r n

def qfrAdmissible (d : ℕ) (u : qfrTerm × ℚ) : Prop :=
  match u.1 with
  | .mass => True
  | .dual j => j < d ∨ 0 ≤ u.2
  | .shadow _ => 0 ≤ u.2

abbrev qfrLPCertificate := List (qfrTerm × ℚ)

def qfrCombo (n k r : ℕ) (cert : qfrLPCertificate) : ℚ :=
  (cert.map (fun (t,w) => w*qfrTermCoeff n k r t)).sum

lemma qfrMassZero {n k : ℕ} {C : gbWords n} (h : gbQCode n k 5 C) :
    (gbCountWeight C 0 : ℚ) = 1 := by
  have hset : C.filter (fun w => gbWeight w = 0) = {0} := by
    ext w
    simp [gbWeightZero, and_iff_right_iff_imp]
    rintro rfl
    exact h.2.2.1.1
  simp [gbCountWeight,hset]

lemma qfrSumTerm {n k d : ℕ} {C : gbWords n} (h : gbQCode n k d C)
    (h0 : (gbCountWeight C 0 : ℚ) = 1) (t : qfrTerm) :
    (∑ r ∈ Finset.range (n+1), qfrTermCoeff n k r t * (gbCountWeight C r : ℚ)) =
      match t with
      | .mass => 0
      | .dual j => if j≤n then (2^(n-k) : ℚ) *
           ((gbCountWeight (gbDual C) j : ℚ) - gbCountWeight C j)
           else (2^(n-k) : ℚ) * gbCountWeight (gbDual C) j
      | .shadow j => (2^(n-k) : ℚ) * gbCountWeight (gbShadow C) j := by
  obtain ⟨hk, hd, hc, ho, hcard, hdual, hmin⟩ := h
  have hM : (C.card : ℚ) = 2^(n-k) := by simp [hcard]
  let a (r : ℕ) : ℚ := gbCountWeight C r
  let m : ℚ := 2^(n-k)
  have mass : (∑ j ∈ Finset.range (n+1), a j) = m := by
    simpa [a,hM,m] using gbSumCount C (fun _ => (1:ℚ))
  cases t with
  | mass =>
    unfold qfrTermCoeff
    change (∑ r ∈ Finset.range (n+1), (if r=0 then 1-m else 1)*a r) = _
    simp_rw [show ∀ r : ℕ, (if r=0 then 1-m else 1)*a r =
        a r - if r=0 then m*a r else 0 by
      intro r
      split <;> ring]
    rw [Finset.sum_sub_distrib,mass]
    simp [h0,a]
  | dual j =>
    unfold qfrTermCoeff
    change (∑ r ∈ Finset.range (n+1), (gbKrawtchouk j r n-(if j=r then m else 0))*a r) = _
    simp_rw [sub_mul, ite_mul, zero_mul]
    rw [Finset.sum_sub_distrib]
    have H := gbSumCount C (fun r => gbKrawtchouk j r n)
    simp_rw [mul_comm (gbKrawtchouk j _ n)]
    change (∑ r ∈ Finset.range (n+1), a r * gbKrawtchouk j r n) = _ at H
    rw [H, ←gbMacWilliamsKraw C hc j, hM]
    by_cases hj : j≤n
    · have hjr : j ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
      simp [hjr,hj,m,a]
      ring
    · have hjr : j ∉ Finset.range (n+1) := by simpa using hj
      simp [hjr,hj,m,a]
  | shadow j =>
    unfold qfrTermCoeff
    have H := gbSumCount C (fun r => (-1 : ℚ)^r * gbKrawtchouk j r n)
    change (∑ r ∈ Finset.range (n+1), a r * ((-1 : ℚ)^r * gbKrawtchouk j r n)) = _ at H
    simp_rw [mul_comm ((-1 : ℚ)^_ * _)]
    change (∑ r ∈ Finset.range (n+1), a r * ((-1 : ℚ)^r * gbKrawtchouk j r n)) = _
    rw [H]
    simpa only [hM, gbSignParity] using (gbShadowKraw C hc ho j).symm

lemma qfrCountDiff {n k d : ℕ} {C : gbWords n} (h : gbQCode n k d C) (j : ℕ) :
    (gbCountWeight C j : ℚ) ≤ gbCountWeight (gbDual C) j := by
  have hh : C.filter (fun w => gbWeight w = j) ⊆ (gbDual C).filter (fun w => gbWeight w = j) := by
    intro w hw
    obtain ⟨hwC,hwt⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨h.2.2.2.1 hwC,hwt⟩
  unfold gbCountWeight
  exact_mod_cast Finset.card_le_card hh

lemma qfrCountDiffZero {n k d : ℕ} {C : gbWords n} (h : gbQCode n k d C)
    (j : ℕ) (hj : j<d) :
    (gbCountWeight C j : ℚ) = gbCountWeight (gbDual C) j := by
  have eq : (gbDual C).filter (fun w => gbWeight w = j) =
      C.filter (fun w => gbWeight w = j) := by
    ext w
    simp only [Finset.mem_filter]
    refine ⟨?_,fun t => ⟨h.2.2.2.1 t.1,t.2⟩⟩
    rintro ⟨hw,hwt⟩
    refine ⟨?_,hwt⟩
    have hmin := h.2.2.2.2.2.2
    by_cases hK : k=0
    · rw [if_pos hK] at hmin
      simpa [hmin.1] using hw
    · rw [if_neg hK] at hmin
      by_contra hn
      have G := hmin w hw hn
      rw [hwt] at G
      omega
  simp [gbCountWeight,eq]

lemma qfrCertNonneg {n k d : ℕ} {C : gbWords n} (h : gbQCode n k d C)
    (h0 : (gbCountWeight C 0 : ℚ) = 1) (cert : qfrLPCertificate)
    (hs : ∀ u ∈ cert, qfrAdmissible d u) :
    0 ≤ ∑ r ∈ Finset.range (n+1), qfrCombo n k r cert * (gbCountWeight C r : ℚ) := by
  induction cert with
  | nil => simp [qfrCombo]
  | cons u rest ih =>
    have hu := hs u (List.mem_cons_self)
    have hr : 0 ≤ ∑ r ∈ Finset.range (n+1), qfrCombo n k r rest * (gbCountWeight C r : ℚ) :=
      ih (fun v hv => hs v (List.mem_cons_of_mem _ hv))
    have eq (r : ℕ) : qfrCombo n k r (u::rest) =
        u.2*qfrTermCoeff n k r u.1 + qfrCombo n k r rest := rfl
    simp_rw [eq, add_mul]
    rw [Finset.sum_add_distrib]
    refine add_nonneg ?_ hr
    simp_rw [mul_assoc]
    rw [←Finset.mul_sum, qfrSumTerm h h0]
    rcases u with ⟨term,c⟩
    cases term with
    | mass => simp
    | shadow j => exact mul_nonneg hu (by positivity)
    | dual j =>
      dsimp only
      by_cases hj : j≤n
      · rw [if_pos hj]
        rcases hu with hjd | hc
        · rw [qfrCountDiffZero h j hjd, sub_self, mul_zero, mul_zero]
        · exact mul_nonneg hc (mul_nonneg (by positivity) (sub_nonneg.mpr (qfrCountDiff h j)))
      · rw [if_neg hj]
        by_cases hE : gbCountWeight (gbDual C) j = 0
        · simp [hE]
        · exfalso
          apply hE
          unfold gbCountWeight
          have he : (gbDual C).filter (fun u => gbWeight u = j) = ∅ := by
            ext w
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
            rintro ⟨_,hw⟩
            have H := gbWeightBound w
            omega
          simp [he]

lemma qfrCertForbidsCode {n k : ℕ} {C : gbWords n} (h : gbQCode n k 5 C)
    (cert : qfrLPCertificate) (ha : ∀ u ∈ cert, qfrAdmissible 5 u)
    (hneg : qfrCombo n k 0 cert < 0)
    (hc : ∀ r : Fin (n+1), 0 < r.val → qfrCombo n k r.val cert ≤ 0) : False := by
  have h0 := qfrMassZero h
  have hpos := qfrCertNonneg h h0 cert ha
  have sumBound :
      (∑ r ∈ Finset.range (n+1), qfrCombo n k r cert*(gbCountWeight C r : ℚ)) ≤
        ∑ r ∈ Finset.range (n+1), (if r=0 then qfrCombo n k 0 cert else 0) := by
    apply Finset.sum_le_sum
    intro r hr
    by_cases hzr : r=0
    · subst r
      simp [h0]
    · have rf : r < n+1 := Finset.mem_range.mp hr
      rw [if_neg hzr]
      exact mul_nonpos_of_nonpos_of_nonneg (hc ⟨r,rf⟩ (Nat.pos_of_ne_zero hzr)) (by positivity)
  simp at sumBound
  linarith
def qfrK1Cert1 : qfrLPCertificate := [(.mass, -2), (.dual 1, -1)]

theorem qfrNoK1N1 (C : gbWords 1) : ¬ gbQCode 1 1 5 C := by
  intro h
  exact qfrCertForbidsCode h qfrK1Cert1
    (by simp [qfrK1Cert1,qfrAdmissible] <;> norm_num)
    (by norm_num [qfrK1Cert1,qfrCombo,qfrTermCoeff,gbKrawtchouk,Finset.sum_range_succ,Nat.choose])
    (by intro r hr; fin_cases r <;>
        norm_num [qfrK1Cert1,qfrCombo,qfrTermCoeff,gbKrawtchouk,Finset.sum_range_succ,Nat.choose] at *)

def qfrK1Cert2 : qfrLPCertificate := [(.mass, -2), (.dual 1, -1)]

theorem qfrNoK1N2 (C : gbWords 2) : ¬ gbQCode 2 1 5 C := by
  intro h
  exact qfrCertForbidsCode h qfrK1Cert2
    (by simp [qfrK1Cert2,qfrAdmissible] <;> norm_num)
    (by norm_num [qfrK1Cert2,qfrCombo,qfrTermCoeff,gbKrawtchouk,Finset.sum_range_succ,Nat.choose])
    (by intro r hr; fin_cases r <;>
        norm_num [qfrK1Cert2,qfrCombo,qfrTermCoeff,gbKrawtchouk,Finset.sum_range_succ,Nat.choose] at *)

def qfrK1Cert3 : qfrLPCertificate := [(.mass, -8), (.dual 1, -1), (.dual 3, -1)]

theorem qfrNoK1N3 (C : gbWords 3) : ¬ gbQCode 3 1 5 C := by
  intro h
  exact qfrCertForbidsCode h qfrK1Cert3
    (by simp [qfrK1Cert3,qfrAdmissible] <;> norm_num)
    (by norm_num [qfrK1Cert3,qfrCombo,qfrTermCoeff,gbKrawtchouk,Finset.sum_range_succ,Nat.choose])
    (by intro r hr; fin_cases r <;>
        norm_num [qfrK1Cert3,qfrCombo,qfrTermCoeff,gbKrawtchouk,Finset.sum_range_succ,Nat.choose] at *)

def qfrK1Cert4 : qfrLPCertificate := [(.mass, -8), (.dual 1, -1), (.dual 3, -1)]

theorem qfrNoK1N4 (C : gbWords 4) : ¬ gbQCode 4 1 5 C := by
  intro h
  exact qfrCertForbidsCode h qfrK1Cert4
    (by simp [qfrK1Cert4,qfrAdmissible] <;> norm_num)
    (by norm_num [qfrK1Cert4,qfrCombo,qfrTermCoeff,gbKrawtchouk,Finset.sum_range_succ,Nat.choose])
    (by intro r hr; fin_cases r <;>
        norm_num [qfrK1Cert4,qfrCombo,qfrTermCoeff,gbKrawtchouk,Finset.sum_range_succ,Nat.choose] at *)

def qfrK1Cert5 : qfrLPCertificate := [(.mass, -25), (.dual 1, -8), (.dual 2, -3), (.dual 3, -2), (.dual 4, -1)]

theorem qfrNoK1N5 (C : gbWords 5) : ¬ gbQCode 5 1 5 C := by
  intro h
  exact qfrCertForbidsCode h qfrK1Cert5
    (by simp [qfrK1Cert5,qfrAdmissible] <;> norm_num)
    (by norm_num [qfrK1Cert5,qfrCombo,qfrTermCoeff,gbKrawtchouk,Finset.sum_range_succ,Nat.choose])
    (by intro r hr; fin_cases r <;>
        norm_num [qfrK1Cert5,qfrCombo,qfrTermCoeff,gbKrawtchouk,Finset.sum_range_succ,Nat.choose] at *)

def qfrK1Cert6 : qfrLPCertificate := [(.mass, -103), (.dual 1, -14), (.dual 4, -3)]

theorem qfrNoK1N6 (C : gbWords 6) : ¬ gbQCode 6 1 5 C := by
  intro h
  exact qfrCertForbidsCode h qfrK1Cert6
    (by simp [qfrK1Cert6,qfrAdmissible] <;> norm_num)
    (by norm_num [qfrK1Cert6,qfrCombo,qfrTermCoeff,gbKrawtchouk,Finset.sum_range_succ,Nat.choose])
    (by intro r hr; fin_cases r <;>
        norm_num [qfrK1Cert6,qfrCombo,qfrTermCoeff,gbKrawtchouk,Finset.sum_range_succ,Nat.choose] at *)

def qfrK1Cert7 : qfrLPCertificate := [(.mass, -49), (.dual 1, -14), (.dual 2, -4), (.dual 3, -2), (.dual 4, -1)]

theorem qfrNoK1N7 (C : gbWords 7) : ¬ gbQCode 7 1 5 C := by
  intro h
  exact qfrCertForbidsCode h qfrK1Cert7
    (by simp [qfrK1Cert7,qfrAdmissible] <;> norm_num)
    (by norm_num [qfrK1Cert7,qfrCombo,qfrTermCoeff,gbKrawtchouk,Finset.sum_range_succ,Nat.choose])
    (by intro r hr; fin_cases r <;>
        norm_num [qfrK1Cert7,qfrCombo,qfrTermCoeff,gbKrawtchouk,Finset.sum_range_succ,Nat.choose] at *)

def qfrK1Cert8 : qfrLPCertificate := [(.mass, -8), (.dual 1, -5), (.dual 2, -2), (.dual 3, -1), (.shadow 1, 4)]

theorem qfrNoK1N8 (C : gbWords 8) : ¬ gbQCode 8 1 5 C := by
  intro h
  exact qfrCertForbidsCode h qfrK1Cert8
    (by simp [qfrK1Cert8,qfrAdmissible] <;> norm_num)
    (by norm_num [qfrK1Cert8,qfrCombo,qfrTermCoeff,gbKrawtchouk,Finset.sum_range_succ,Nat.choose])
    (by intro r hr; fin_cases r <;>
        norm_num [qfrK1Cert8,qfrCombo,qfrTermCoeff,gbKrawtchouk,Finset.sum_range_succ,Nat.choose] at *)

def qfrK1Cert9 : qfrLPCertificate := [(.mass, -516), (.dual 1, -304), (.dual 2, -157), (.dual 3, -60), (.dual 4, -18), (.dual 6, 1), (.shadow 1, 64)]

theorem qfrNoK1N9 (C : gbWords 9) : ¬ gbQCode 9 1 5 C := by
  intro h
  exact qfrCertForbidsCode h qfrK1Cert9
    (by simp [qfrK1Cert9,qfrAdmissible] <;> norm_num)
    (by norm_num [qfrK1Cert9,qfrCombo,qfrTermCoeff,gbKrawtchouk,Finset.sum_range_succ,Nat.choose])
    (by intro r hr; fin_cases r <;>
        norm_num [qfrK1Cert9,qfrCombo,qfrTermCoeff,gbKrawtchouk,Finset.sum_range_succ,Nat.choose] at *)

def qfrK1Cert10 : qfrLPCertificate := [(.mass, -40), (.dual 1, -32), (.dual 2, -12), (.dual 3, -7), (.dual 4, -2), (.shadow 0, 20), (.shadow 2, 4), (.shadow 3, 3)]

theorem qfrNoK1N10 (C : gbWords 10) : ¬ gbQCode 10 1 5 C := by
  intro h
  exact qfrCertForbidsCode h qfrK1Cert10
    (by simp [qfrK1Cert10,qfrAdmissible] <;> norm_num)
    (by norm_num [qfrK1Cert10,qfrCombo,qfrTermCoeff,gbKrawtchouk,Finset.sum_range_succ,Nat.choose])
    (by intro r hr; fin_cases r <;>
        norm_num [qfrK1Cert10,qfrCombo,qfrTermCoeff,gbKrawtchouk,Finset.sum_range_succ,Nat.choose] at *)


theorem qfrProveNoShortK1 : qfrNoShortK1 := by
  intro n hn
  interval_cases n
  · rintro ⟨C,h⟩
    have := h.1
    omega
  · rintro ⟨C,h⟩
    exact qfrNoK1N1 C h
  · rintro ⟨C,h⟩
    exact qfrNoK1N2 C h
  · rintro ⟨C,h⟩
    exact qfrNoK1N3 C h
  · rintro ⟨C,h⟩
    exact qfrNoK1N4 C h
  · rintro ⟨C,h⟩
    exact qfrNoK1N5 C h
  · rintro ⟨C,h⟩
    exact qfrNoK1N6 C h
  · rintro ⟨C,h⟩
    exact qfrNoK1N7 C h
  · rintro ⟨C,h⟩
    exact qfrNoK1N8 C h
  · rintro ⟨C,h⟩
    exact qfrNoK1N9 C h
  · rintro ⟨C,h⟩
    exact qfrNoK1N10 C h

def qfr24Cert : qfrLPCertificate :=
  [(.mass,3960),(.dual 1,6270),(.dual 3,1500),(.dual 4,-120),(.dual 5,240),
   (.dual 6,-48),(.dual 7,12),(.dual 8,-8),(.dual 9,-3),(.shadow 4,240),
   (.shadow 6,96),(.shadow 8,16)]

def qfr24Low (r : ℕ) : ℚ :=
  ([0,210386288640,0,50331648000,-4026531840,8053063680,-1610612736,
    402653184,-268435456,-100663296] : List ℚ)[r]?.getD 0

def qfr24Odd (r : ℕ) : ℚ := (if r % 2 = 0 then 2 else 0) - (if r=0 then 2^24 else 0)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 4000 in
lemma qfr24Check (r : Fin 25) :
    qfrCombo 24 0 r.val qfr24Cert + qfr24Low r.val - 2640*qfr24Odd r.val =
      if r.val=0 then -44291850240 else 0 := by
  fin_cases r <;> norm_num [qfrCombo,qfr24Cert,qfrTermCoeff,qfr24Low,qfr24Odd,
    gbKrawtchouk,Finset.sum_range_succ,Nat.choose]

private theorem qfr24CountAt0 {C : gbWords 24} (hc : gbSelfDual C) :
    (gbCountWeight C 0 : ℚ) = 1 := by
  have hset : C.filter (fun w => gbWeight w = 0) = {0} := by
    ext w
    simp [gbWeightZero, and_iff_right_iff_imp]
    rintro rfl
    exact hc.1.1
  simp [gbCountWeight,hset]

theorem qfrProveLength24Even : qfrLength24Even := by
  intro C hc hm
  by_contra neven
  have how : gbSelfOrthogonal C := by
    intro w hw
    simpa [hc.2] using hw
  have hCard := gbSelfDualCard hc
  have qcode : gbQCode 24 0 10 C := by
    refine ⟨by decide,by decide,hc.1,how,?_,?_,?_⟩
    · simpa using hCard
    · simpa [hc.2] using hCard
    · simp [hc.2,hm]
  have h0 := qfr24CountAt0 hc
  have hal := qfrCertNonneg qcode h0 qfr24Cert (by
    simp [qfr24Cert,qfrAdmissible] <;> norm_num)
  have hlo (r : ℕ) : (gbCountWeight C r : ℚ) * qfr24Low r = 0 := by
    by_cases hcase : r < 10
    · by_cases hz : r = 0
      · subst r
        simp [qfr24Low]
      · have hset : C.filter (fun w => gbWeight w = r) = ∅ := by
          ext w
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          intro hh
          have wn : w ≠ 0 := by
            intro hw0
            subst w
            exact hz (hh.2.symm.trans ((gbWeightZero _).2 rfl))
          have hge := hm.1 w hh.1 wn
          omega
        simp [gbCountWeight,hset]
    · have hn : ([(0 : ℚ),210386288640,0,50331648000,-4026531840,8053063680,-1610612736,
        402653184,-268435456,-100663296] : List ℚ)[r]? = none := by
        apply List.getElem?_eq_none
        simpa using (Nat.le_of_not_gt hcase)
      simp [qfr24Low,hn]
  have hNo0 : (0 : gbWord 24) ∉ gbShadow C := by
    intro hh
    apply neven
    intro w hw
    apply (gbParityEven w).1
    have hp := gbMemShadow.mp hh w hw
    simpa only [gbDotZero] using hp.symm
  have hsh := gbShadowCharacter C 0 hc.1 how
  rw [if_neg hNo0] at hsh
  simp only [gbDotZero,zero_add] at hsh
  have hev := gbTwiceEven C (fun _ => (1 : ℚ))
  have cardRat : (C.card : ℚ) = 2^24 := by exact_mod_cast hCard
  have hev' : 2 * (∑ w ∈ gbEvenPart C, (1 : ℚ)) = 2^24 := by
    have h1 : (∑ w ∈ C, (1 : ℚ)) = 2^24 := by norm_num [hCard]
    rw [h1] at hev
    simpa only [mul_one,hsh,add_zero] using hev
  have evenSum : (∑ r ∈ Finset.range 25, qfr24Odd r * (gbCountWeight C r : ℚ)) = 0 := by
    calc
      _ = (∑ r ∈ Finset.range 25, (gbCountWeight C r : ℚ)*(if r%2=0 then 2 else 0)) -
            ∑ r ∈ Finset.range 25, (if r=0 then (2^24 : ℚ) * gbCountWeight C r else 0) := by
        simp only [qfr24Odd, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro r _
        split <;> ring
      _ = (2 * (∑ w ∈ gbEvenPart C, (1 : ℚ))) - 2^24 := by
        rw [gbSumCount]
        simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, if_pos, h0, mul_one]
        unfold gbEvenPart
        rw [Finset.mul_sum, Finset.sum_filter]
        congr 1
        apply Finset.sum_congr rfl
        intro w _
        have hyp : (gbWeight w % 2 = 0) ↔ gbParity w = 0 := by
          rw [gbParityEven, Nat.even_iff]
        by_cases hr : gbWeight w % 2 = 0
        · simp [hr,hyp.mp hr]
        · have hh := mt hyp.mpr hr
          simp [hr,hh]
      _ = 0 := by rw [hev',sub_self]
  have Hexact : (∑ r ∈ Finset.range 25, (qfrCombo 24 0 r qfr24Cert + qfr24Low r -
      2640*qfr24Odd r) * (gbCountWeight C r : ℚ)) = -44291850240 := by
    calc
      _ = ∑ r ∈ Finset.range 25, (if r=0 then (-44291850240 : ℚ) else 0) * (gbCountWeight C r : ℚ) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [qfr24Check ⟨r,Finset.mem_range.mp hr⟩]
      _ = _ := by
        simp [ite_mul,h0]
  have hLowSum : (∑ r ∈ Finset.range 25, qfr24Low r*(gbCountWeight C r : ℚ)) = 0 := by
    simp_rw [mul_comm (qfr24Low _),hlo]
    simp
  have hOddSum : (∑ r ∈ Finset.range 25, 2640*qfr24Odd r*(gbCountWeight C r : ℚ)) = 0 := by
    simp_rw [mul_assoc]
    rw [←Finset.mul_sum,evenSum,mul_zero]
  simp only [sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib] at Hexact
  rw [hLowSum,hOddSum,add_zero,sub_zero] at Hexact
  linarith

def qfrPackedPure (M : List gtWord) (n d : ℕ) : Prop :=
  ∀ a b : ℕ, a < 2^n → b < 2^n → gtWeight n (a,b) < d →
    gtInDual n M (a,b) = true → (a,b) = (0,0)

def qfrConcatImpurity : Prop :=
  qfrPackedPure gtInnerHamming 5 3 ∧ ¬ qfrPackedPure gtFigOneStabilizer 25 9

theorem qfrProveConcatImpurity : qfrConcatImpurity := by
  constructor
  · intro a b ha hb hw hin
    have hmem := gtLowComplete 5 2 a b ha hb (by omega)
    have hAll : (gtLow 5 2).all
        (fun w => !gtInDual 5 gtInnerHamming w || w == (0,0)) = true := by decide
    have hz := List.all_eq_true.mp hAll _ hmem
    simpa [hin] using hz
  · intro h
    let a : ℕ := 31457280
    have hz := h a 0 (by decide) (by decide) (by decide) (by decide)
    exact (show (a,0) ≠ (0,0) by decide) hz


open scoped BigOperators

abbrev qfrKernelFiber {m : ℕ} (a b : gcBinaryWord m) (v : GcFour) :=
  {i : gcBinaryWord m // qfrEval2 a b i = v}

lemma qfrWordAddSelf {m : ℕ} (a : gcBinaryWord m) : a+a=0 := by
  ext i
  exact qfrBitAddSelf (a i)

lemma qfrPairAddSelf (a : GcFour) : a+a=0 := by
  rcases a with ⟨s,t⟩
  apply Prod.ext
  · exact qfrBitAddSelf s
  · exact qfrBitAddSelf t

noncomputable def qfrFiberEquiv {m : ℕ} {a b : gcBinaryWord m}
    (hs : Function.Surjective (qfrEval2 a b)) (v : GcFour) :
    qfrKernelFiber a b v ≃ qfrKernelFiber a b 0 := by
  obtain ⟨pre,hpre⟩ := Classical.indefiniteDescription _ (hs v)
  refine ⟨fun i => ⟨i.val+pre,?_⟩, fun i => ⟨i.val+pre,?_⟩, ?_, ?_⟩
  · rw [qfrEval2Add,i.property,hpre,qfrPairAddSelf]
  · rw [qfrEval2Add,i.property,hpre,zero_add]
  · intro i
    apply Subtype.ext
    simp [add_assoc,qfrWordAddSelf]
  · intro i
    apply Subtype.ext
    simp [add_assoc,qfrWordAddSelf]

noncomputable def qfrSplitEquiv {m : ℕ} {a b : gcBinaryWord m}
    (hs : Function.Surjective (qfrEval2 a b)) :
    gcBinaryWord m ≃ qfrKernelFiber a b 0 × GcFour := by
  let v (c : GcFour) : gcBinaryWord m := Classical.choose (hs c)
  have hv (c) : qfrEval2 a b (v c) = c := Classical.choose_spec (hs c)
  refine ⟨fun i => (⟨i+v (qfrEval2 a b i),?_⟩,qfrEval2 a b i),
    fun u => u.1.val+v u.2,?_,?_⟩
  · rw [qfrEval2Add,hv,qfrPairAddSelf]
  · intro i
    change i+v (qfrEval2 a b i)+v (qfrEval2 a b i) = i
    rw [add_assoc,qfrWordAddSelf,add_zero]
  · rintro ⟨i,c⟩
    have H : qfrEval2 a b (i.val + v c) = c := by
      rw [qfrEval2Add,i.property,hv,zero_add]
    apply Prod.ext
    · apply Subtype.ext
      change (i.val + v c) + v (qfrEval2 a b (i.val + v c)) = i.val
      rw [H,add_assoc,qfrWordAddSelf,add_zero]
    · exact H

lemma qfrFinsetFiberCard {m : ℕ} {a b : gcBinaryWord m}
    (hs : Function.Surjective (qfrEval2 a b)) (v : GcFour) :
    (Finset.univ.filter (fun i => qfrEval2 a b i = v)).card = 2^(m-2) := by
  classical
  letI (u : GcFour) : Fintype (qfrKernelFiber a b u) := Fintype.ofFinite _
  have card (u : GcFour) :
      Fintype.card (qfrKernelFiber a b u) =
      (Finset.univ.filter (fun i => qfrEval2 a b i = u)).card := by
    let e : qfrKernelFiber a b u ≃ ↑(Finset.univ.filter (fun i => qfrEval2 a b i = u)) :=
      {toFun := fun i => ⟨i.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.property⟩⟩
       invFun := fun i => ⟨i.val,(Finset.mem_filter.mp i.property).2⟩
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl}
    rw [Fintype.card_congr e,Fintype.card_coe]
  have eq0 := Fintype.card_congr (qfrSplitEquiv hs)
  have wordCard : Fintype.card (gcBinaryWord m) = 2^m := by
    simp [gcBinaryWord,GcBit,ZMod.card]
  have fourCard : Fintype.card GcFour = 4 := by decide
  rw [wordCard,Fintype.card_prod,fourCard] at eq0
  let z := Fintype.card (qfrKernelFiber a b 0)
  have hz : 0 < z := Fintype.card_pos_iff.mpr ⟨⟨0,qfrEval2Zero a b⟩⟩
  have hm : 2≤m := by
    by_contra! H
    interval_cases m <;> norm_num at eq0 ⊢ <;> omega
  rw [←card v,Fintype.card_congr (qfrFiberEquiv hs v)]
  change 2^m = z*4 at eq0
  have exp : (2 : ℕ)^m = 2^(m-2)*4 := by
    calc
      _ = 2^((m-2)+2) := congrArg (fun t : ℕ => 2^t) (by omega)
      _ = _ := by rw [pow_add]; rfl
  omega

lemma qfrWeightPosMessage {m : ℕ} (f : gcBinaryWord m ≃+ gcBinaryWord m)
    (hf : ∀ a, f a = a → a = 0) (a : gcBinaryWord m) (ha : a ≠ 0)
    (s t : GcBit) :
    gcWeight (qfrSimplexForm f a s t) = 3*2^(m-2) := by
  classical
  have heF : f a ≠ 0 := fun h => ha (f.injective (h.trans f.map_zero.symm))
  have hne : a ≠ f a := fun h => ha (hf a h.symm)
  have hs := qfrEval2Surj ha heF hne
  have hc := qfrFinsetFiberCard hs (s,t)
  have wordCard : Fintype.card (gcBinaryWord m) = 2^m := by
    simp [gcBinaryWord,GcBit,ZMod.card]
  have hlarge : 4 ≤ 2^m := by
    have hsurj := Fintype.card_le_of_surjective _ hs
    simp only [wordCard] at hsurj
    have hfour : Fintype.card GcFour = 4 := by decide
    rwa [hfour] at hsurj
  have hm : 2≤m := by
    by_contra! H
    interval_cases m <;> norm_num at hlarge
  have eqpoint (i : gcBinaryWord m) :
      qfrSimplexForm f a s t i = 0 ↔ qfrEval2 a (f a) i = (s,t) := by
    constructor
    · intro h
      have e (x y : GcBit) (hxy : x+y=0) : x=y := by
        calc
          x = (x+y)+y := by rw [add_assoc,qfrBitAddSelf,add_zero]
          _ = y := by rw [hxy,zero_add]
      apply Prod.ext
      · exact e _ _ (congrArg Prod.fst h)
      · exact e _ _ (congrArg Prod.snd h)
    · intro h
      have h1 : gcBinaryDot a i = s := congrArg Prod.fst h
      have h2 : gcBinaryDot (f a) i = t := congrArg Prod.snd h
      simp [qfrSimplexForm,h1,h2,qfrBitAddSelf]
  have hfilter : (Finset.univ.filter (fun i => qfrSimplexForm f a s t i = 0)).card = 2^(m-2) := by
    have e : (Finset.univ.filter (fun i => qfrSimplexForm f a s t i = 0)) =
        Finset.univ.filter (fun i => qfrEval2 a (f a) i = (s,t)) := by
      ext i
      simp [eqpoint i]
    exact e ▸ hc
  have eq := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (gcBinaryWord m))) (fun i => qfrSimplexForm f a s t i = 0)
  rw [hfilter,Finset.card_univ,wordCard] at eq
  have sameSupport : (Finset.univ.filter (fun i => qfrSimplexForm f a s t i ≠ 0)) =
      gcSupport (qfrSimplexForm f a s t) := by
    ext i
    simp [gcSupport]
  rw [sameSupport] at eq
  have exp : (2 : ℕ)^m = 2^(m-2)*4 := by
    calc
      _ = 2^((m-2)+2) := congrArg (fun t : ℕ => 2^t) (by omega)
      _ = _ := by rw [pow_add]; rfl
  apply Nat.add_left_cancel (n := 2^(m-2))
  change 2^(m-2)+gcWeight (qfrSimplexForm f a s t) = 2^(m-2)+3*2^(m-2)
  change 2^(m-2)+gcWeight (qfrSimplexForm f a s t) = 2^m at eq
  rw [eq,exp]
  omega

def qfrSimplexPacked {m : ℕ} (f : gcBinaryWord m ≃+ gcBinaryWord m)
    (b : gcBinaryWord m × GcFour) : GcWord (gcBinaryWord m) :=
  qfrSimplexForm f b.1 b.2.1 b.2.2

lemma qfrSimplexPackedInj {m : ℕ} (f : gcBinaryWord m ≃+ gcBinaryWord m) :
    Function.Injective (qfrSimplexPacked f) := by
  rintro ⟨a,s,t⟩ ⟨b,u,v⟩ he
  have zero := congrFun he 0
  have hst : (s,t) = (u,v) := by
    simpa [qfrSimplexPacked,qfrSimplexForm,qfrBinaryDotZero] using zero
  injection hst with hs ht
  subst u
  subst v
  have ha : a=b := by
    apply qfrBinaryDotInj
    intro i
    exact add_right_cancel (congrArg Prod.fst (congrFun he i))
  subst b
  rfl

def qfrSimplexEnumerated {m : ℕ} (f : gcBinaryWord m ≃+ gcBinaryWord m) :
    Finset (GcWord (gcBinaryWord m)) :=
  Finset.univ.map ⟨qfrSimplexPacked f,qfrSimplexPackedInj f⟩

lemma qfrSimplexEnumeratesWords {m : ℕ} (f : gcBinaryWord m ≃+ gcBinaryWord m)
    (w : GcWord (gcBinaryWord m)) :
    w ∈ qfrSimplexEnumerated f ↔ gcSimplexGenerated f w := by
  rw [qfrSimplexGeneratedIff]
  simp only [qfrSimplexEnumerated,Finset.mem_map,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨a,s,t⟩,rfl⟩
    exact ⟨a,s,t,rfl⟩
  · rintro ⟨a,s,t,rfl⟩
    exact ⟨(a,s,t),rfl⟩

def qfrSimplexWeight : Prop :=
  ∀ (m : ℕ) (f : gcBinaryWord m ≃+ gcBinaryWord m),
    0 < m → (∀ a, f a = a → a = 0) → ∀ x y : ℚ,
      (∑ w ∈ qfrSimplexEnumerated f, x^(2^m-gcWeight w)*y^gcWeight w) =
        x^(2^m) + 4*(2^m-1)*x^(2^(m-2))*y^(3*2^(m-2)) + 3*y^(2^m)

lemma qfrWordCount (m : ℕ) : Fintype.card (gcBinaryWord m) = 2^m := by
  simp [gcBinaryWord,GcBit,ZMod.card]

lemma qfrFourCount : Fintype.card GcFour = 4 := by decide

lemma qfrMinSimplexLength {m : ℕ} (f : gcBinaryWord m ≃+ gcBinaryWord m)
    (hm : 0 < m) (hf : ∀ a, f a = a → a = 0) : 2 ≤ m := by
  let i : Fin m := ⟨0,hm⟩
  let a : gcBinaryWord m := Pi.single i 1
  have ha : a≠0 := by
    intro H
    have H' := congrFun H i
    have G : (1 : GcBit) = 0 := by simpa [a] using H'
    exact one_ne_zero G
  have hb : f a ≠ 0 := fun z => ha (f.injective (z.trans f.map_zero.symm))
  have hc : a ≠ f a := fun z => ha (hf a z.symm)
  have H := Fintype.card_le_of_surjective _ (qfrEval2Surj ha hb hc)
  rw [qfrWordCount,qfrFourCount] at H
  by_contra! S
  interval_cases m <;> norm_num at H

lemma qfrFourSum (P Q : ℚ) :
    (∑ c : GcFour, if c=0 then P else Q) = P+3*Q := by
  classical
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ (0 : GcFour))]
  have hcard : ((Finset.univ : Finset GcFour).erase 0).card = 3 := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ (0 : GcFour)),qfrFourCount]
  have eq : ∑ c ∈ (Finset.univ : Finset GcFour).erase 0, (if c=0 then P else Q) =
      ∑ _c ∈ (Finset.univ : Finset GcFour).erase 0, Q := by
    apply Finset.sum_congr rfl
    intro c hc
    exact if_neg (Finset.mem_erase.mp hc).1
  rw [eq]
  simp [hcard]
  ring

theorem qfrProveSimplexWeight : qfrSimplexWeight := by
  classical
  intro m f hm hf x y
  have hm2 := qfrMinSimplexLength f hm hf
  have exp : (2 : ℕ)^m = 2^(m-2)*4 := by
    calc
      _ = 2^((m-2)+2) := congrArg (fun t : ℕ => 2^t) (by omega)
      _ = _ := by rw [pow_add]; rfl
  let P (a : gcBinaryWord m) (c : GcFour) :=
    x^(2^m-gcWeight (qfrSimplexPacked f (a,c)))*y^gcWeight (qfrSimplexPacked f (a,c))
  unfold qfrSimplexEnumerated
  rw [Finset.sum_map]
  change (∑ h : gcBinaryWord m × GcFour, P h.1 h.2) = _
  rw [Fintype.sum_prod_type]
  have hP0 : ∀ c : GcFour, P 0 c = if c=0 then x^2^m else y^2^m := by
    intro c
    have hconst : qfrSimplexPacked f (0,c) = fun _ => c := by
      funext i
      simp [qfrSimplexPacked,qfrSimplexForm,qfrBinaryDotZero]
    by_cases hc : c=0
    · have hw : gcWeight (qfrSimplexPacked f (0,c)) = 0 := by
        rw [hconst,hc]
        simp [gcWeight,gcSupport]
      simp [if_pos hc,P,hw]
    · have hw : gcWeight (qfrSimplexPacked f (0,c)) = 2^m :=
        (qfrFullIffNonzero _).2 (by simpa only [hconst] using fun _ => hc)
      simp [if_neg hc,P,hw]
  have hPn (a : gcBinaryWord m) (ha : a≠0) (c : GcFour) :
      P a c = x^(2^(m-2)) * y^(3*2^(m-2)) := by
    have w := qfrWeightPosMessage f hf a ha c.1 c.2
    have eW : 2^m - 3*2^(m-2) = 2^(m-2) := by omega
    simp only [P,qfrSimplexPacked,w,eW]
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ (0 : gcBinaryWord m))]
  simp_rw [hP0,qfrFourSum]
  let T := x^(2^(m-2))*y^(3*2^(m-2))
  have heq : (∑ a ∈ (Finset.univ : Finset (gcBinaryWord m)).erase 0, ∑ c, P a c) =
      ∑ _a ∈ (Finset.univ : Finset (gcBinaryWord m)).erase 0, (4 : ℚ)*T := by
    apply Finset.sum_congr rfl
    intro a ha
    simp [hPn a (Finset.mem_erase.mp ha).1,qfrFourCount,T]
  rw [heq]
  have hcard : ((Finset.univ : Finset (gcBinaryWord m)).erase 0).card = 2^m-1 := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ (0 : gcBinaryWord m)),qfrWordCount]
  have hm1 : 1 ≤ (2 : ℕ)^m := Nat.one_le_pow _ _ (by decide)
  simp [hcard,nsmul_eq_mul,Nat.cast_sub hm1,T]
  ring


open scoped BigOperators

lemma qfrBinaryWordCard (m : ℕ) : Fintype.card (gcBinaryWord m) = 2^m := by
  simp [gcBinaryWord,GcBit,ZMod.card]

noncomputable def qfrCodeCoord (m : ℕ) : gcBinaryWord m ≃ Fin (2^m) :=
  Fintype.equivFinOfCardEq (qfrBinaryWordCard m)

noncomputable def qfrSimplexCode {m : ℕ} (f : gcBinaryWord m ≃+ gcBinaryWord m) : gbWords (2^m) := by
  classical
  exact Finset.univ.filter (fun w => gcSimplexGenerated f (w ∘ qfrCodeCoord m))

def qfrLinearConjugate {m : ℕ} (f g : AddAut (gcBinaryWord m)) : Prop :=
  ∃ e : AddAut (gcBinaryWord m), ∀ a, e (f a) = g (e a)

def qfrNoFixed {m : ℕ} (f : AddAut (gcBinaryWord m)) : Prop :=
  ∀ a, f a = a → a=0

def qfrSixCandidates {m : ℕ} (f g : AddAut (gcBinaryWord m)) : Prop :=
  (∀ a, g a = f a) ∨ (∀ a, g a = a-f a) ∨ (∀ a, g a = f.symm a) ∨
  (∀ a, g a = a-f.symm a) ∨ (∀ a, g a-f (g a) = a) ∨
  (∀ a, g a-f (g a) = f a)

def qfrSimplexEquiv : Prop :=
  ∀ (m : ℕ) (f g : AddAut (gcBinaryWord m)), 0<m →
    qfrNoFixed f → qfrNoFixed g →
    (gbEquivalent (qfrSimplexCode f) (qfrSimplexCode g) ↔
      ∃ h, qfrSixCandidates f h ∧ qfrLinearConjugate h g)

noncomputable def qfrCodeAutomorphisms {n : ℕ} (C : gbWords n) : Subgroup (gbWordGroup n) := by
  letI : MulAction (gbWordGroup n) (gbWords n) := gbWordGroupAction n
  exact MulAction.stabilizer _ C

def qfrCodeTransitive {n : ℕ} (C : gbWords n) : Prop :=
  ∀ i j : Fin n, ∃ p : gbCodeAction n, p.1 i = j ∧
    ∀ w, w ∈ C ↔ gbAct p w ∈ C

def qfrSimplexCentralizer {m : ℕ} (f : AddAut (gcBinaryWord m)) :
    Subgroup (Multiplicative (AddAut (gcBinaryWord m))) where
  carrier := {g | Commute g (Multiplicative.ofAdd f)}
  one_mem' := Commute.one_left _
  mul_mem' := fun ha hb => Commute.mul_left ha hb
  inv_mem' := Commute.inv_left

def qfrIsSemidirect (G N M : Type) [Group G] [Group N] [Group M] : Prop :=
  ∃ A B : Subgroup G, A.Normal ∧ Nonempty (A ≃* N) ∧ Nonempty (B ≃* M) ∧
    (∀ g, g ∈ A → g ∈ B → g=1) ∧ ∀ g : G, ∃ a : A, ∃ b : B, a.val*b.val=g

def qfrSimplexAut : Prop :=
  ∀ (m : ℕ) (f : AddAut (gcBinaryWord m)), 0<m → qfrNoFixed f →
    ∃ H : Subgroup (qfrCodeAutomorphisms (qfrSimplexCode f)), H.Normal ∧
      qfrIsSemidirect H (Multiplicative (gcBinaryWord m)) (qfrSimplexCentralizer f) ∧
      Nat.card (qfrCodeAutomorphisms (qfrSimplexCode f)) / Nat.card H = Nat.card {h : AddAut (gcBinaryWord m) //
        qfrSixCandidates f h ∧ qfrLinearConjugate f h}

def qfrCompanion {m : ℕ} (hm : 0<m) (c : Fin m → GcBit) (a : gcBinaryWord m) :
    gcBinaryWord m :=
  fun (i : Fin m) => (if h : 0 < i.val then a ⟨i.val-1,by omega⟩ else 0) +
    c i * a ⟨m-1,by omega⟩

def qfrCompanionBlock {m : ℕ} (c : Fin m → GcBit) (a : gcBinaryWord m) :
    gcBinaryWord m :=
  if h : 0<m then qfrCompanion h c a else 0

def qfrBlockCompanions {n m : ℕ} (c : Fin n → GcBit) (e : Fin m → GcBit)
    (a : gcBinaryWord (n+m)) : gcBinaryWord (n+m) :=
  let a₁ : gcBinaryWord n := fun i => a (Fin.castAdd m i)
  let a₂ : gcBinaryWord m := fun i => a (Fin.natAdd n i)
  fun i => ((finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n+m)).symm i).elim (qfrCompanionBlock c a₁) (qfrCompanionBlock e a₂)

def qfrSimilarTo {m : ℕ} (f : AddAut (gcBinaryWord m))
    (A : gcBinaryWord m → gcBinaryWord m) : Prop :=
  ∃ e : AddAut (gcBinaryWord m), ∀ x, e (f x) = A (e x)

def qfrC2 : Fin 2 → GcBit := ![1,1]
def qfrC3 : Fin 3 → GcBit := ![1,1,0]
def qfrC4square : Fin 4 → GcBit := ![1,0,1,0]
def qfrC4irreducible : Fin 4 → GcBit := ![1,1,0,0]
def qfrC5 : Fin 5 → GcBit := ![1,0,1,0,0]

noncomputable def qfrAutoOrder {n : ℕ} (C : gbWords n) := Nat.card (qfrCodeAutomorphisms C)

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

noncomputable def qfrAffine8 : Subgroup (Equiv.Perm (GaloisField 2 3)) where
  carrier := {e | ∃ a b : GaloisField 2 3, a ≠ 0 ∧ ∀ x, e x = a*x+b}
  one_mem' := by exact ⟨1,0,one_ne_zero,by simp⟩
  mul_mem' := by
    rintro e f ⟨a,b,ha,hab⟩ ⟨c,d,hc,hcd⟩
    refine ⟨a*c,a*d+b,mul_ne_zero ha hc,?_⟩
    intro x
    rw [Equiv.Perm.mul_apply,hab,hcd]
    ring
  inv_mem' := by
    rintro e ⟨a,b,ha,hab⟩
    refine ⟨a⁻¹,-a⁻¹*b,inv_ne_zero ha,?_⟩
    intro x
    have h := hab (e.symm x)
    rw [e.apply_symm_apply] at h
    calc
      e.symm x = a⁻¹*(a*e.symm x+b) + -a⁻¹*b := by
        field_simp
        ring
      _ = _ := by rw [←h]

def qfrSimplex3 : Prop :=
  ∃ f : AddAut (gcBinaryWord 3), qfrNoFixed f ∧
    qfrSimilarTo f (qfrCompanionBlock qfrC3) ∧
    gbQCode 8 3 3 (qfrSimplexCode f) ∧
    qfrAutoOrder (qfrSimplexCode f) = 168 ∧
    qfrIsSemidirect (qfrCodeAutomorphisms (qfrSimplexCode f)) qfrAffine8 (Multiplicative (ZMod 3)) ∧
    ∀ g : AddAut (gcBinaryWord 3), qfrNoFixed g →
      gbEquivalent (qfrSimplexCode g) (qfrSimplexCode f)

def qfrSimplex4 : Prop :=
  ∃ a b c : AddAut (gcBinaryWord 4),
    qfrNoFixed a ∧ qfrNoFixed b ∧ qfrNoFixed c ∧
    qfrSimilarTo a (qfrBlockCompanions qfrC2 qfrC2) ∧
    qfrSimilarTo b (qfrCompanionBlock qfrC4square) ∧
    qfrSimilarTo c (qfrCompanionBlock qfrC4irreducible) ∧
    gbQCode 16 10 3 (qfrSimplexCode a) ∧ gbQCode 16 10 3 (qfrSimplexCode b) ∧
    gbQCode 16 10 3 (qfrSimplexCode c) ∧ qfrClassicalLinear (qfrSimplexCode a) ∧
    qfrAutoOrder (qfrSimplexCode a) = 17280 ∧ qfrAutoOrder (qfrSimplexCode b) = 1152 ∧
    qfrAutoOrder (qfrSimplexCode c) = 480 ∧
    ¬gbEquivalent (qfrSimplexCode a) (qfrSimplexCode b) ∧
    ¬gbEquivalent (qfrSimplexCode a) (qfrSimplexCode c) ∧
    ¬gbEquivalent (qfrSimplexCode b) (qfrSimplexCode c) ∧
    ∀ g : AddAut (gcBinaryWord 4), qfrNoFixed g →
      gbEquivalent (qfrSimplexCode g) (qfrSimplexCode a) ∨
        gbEquivalent (qfrSimplexCode g) (qfrSimplexCode b) ∨
        gbEquivalent (qfrSimplexCode g) (qfrSimplexCode c)

def qfrSimplex5 : Prop :=
  ∃ a b : AddAut (gcBinaryWord 5), qfrNoFixed a ∧ qfrNoFixed b ∧
    qfrSimilarTo a (qfrBlockCompanions qfrC3 qfrC2) ∧
    qfrSimilarTo b (qfrCompanionBlock qfrC5) ∧
    gbQCode 32 25 3 (qfrSimplexCode a) ∧ gbQCode 32 25 3 (qfrSimplexCode b) ∧
    qfrAutoOrder (qfrSimplexCode a) = 2016 ∧ qfrAutoOrder (qfrSimplexCode b) = 992 ∧
    ¬gbEquivalent (qfrSimplexCode a) (qfrSimplexCode b) ∧
    ∀ g : AddAut (gcBinaryWord 5), qfrNoFixed g →
      gbEquivalent (qfrSimplexCode g) (qfrSimplexCode a) ∨
        gbEquivalent (qfrSimplexCode g) (qfrSimplexCode b)

def qfrGottesmanPacked (m a : ℕ) : ℕ :=
  let s := gtParity m a
  ((a >>> 1) ||| (s <<< (m-1))) ^^^ (if m%2=1 then s else 0)

def qfrCompanionPacked (m coeff a : ℕ) : ℕ :=
  (a <<< 1) % 2^m ^^^ (if (a >>> (m-1)) % 2=1 then coeff else 0)

def qfrSimplexPackedList (m : ℕ) (f : ℕ → ℕ) : List gtWord :=
  (List.range (2^m)).flatMap fun a =>
    (List.range 4).map fun c =>
      gtPack <| (List.range (2^m)).map fun i =>
        let x := gtParity m (a &&& i) ^^^ (c%2)
        let y := gtParity m (f a &&& i) ^^^ (c/2)
        x+2*y

def qfrSymbolRecode (p t : List ℕ) (w : gtWord) : gtWord :=
  gtPack <| p.map fun i =>
    t[((w.1 >>> i)%2+2*((w.2 >>> i)%2))]!

def qfrIsPermutationLists (n : ℕ) (p q : List ℕ) : Prop :=
  p.length=n ∧ q.length=n ∧
    ∀ i : Fin n, p[i.val]! < n ∧ q[i.val]! < n ∧ p[q[i.val]!]! = i.val ∧ q[p[i.val]!]! = i.val

def qfrPackedSetsEqualThrough (n : ℕ) (C D : List gtWord) : Prop :=
  ∃ p q t u : List ℕ,
    qfrIsPermutationLists n p q ∧ qfrIsPermutationLists 4 t u ∧ t[0]! = 0 ∧
    (∀ w ∈ C, qfrSymbolRecode p t w ∈ D) ∧
    (∀ w ∈ D, qfrSymbolRecode q u w ∈ C)

def qfrGottesmanCases : Prop :=
  qfrPackedSetsEqualThrough 16 (qfrSimplexPackedList 4 (qfrGottesmanPacked 4))
    (qfrSimplexPackedList 4 (qfrCompanionPacked 4 3)) ∧
  qfrPackedSetsEqualThrough 32 (qfrSimplexPackedList 5 (qfrGottesmanPacked 5))
    (qfrSimplexPackedList 5 (qfrCompanionPacked 5 5))

private theorem qfrPresentPackedEquiv {n : ℕ} {C D : List gtWord}
    (p q t u : List ℕ)
    (hp : qfrIsPermutationLists n p q) (ht : qfrIsPermutationLists 4 t u)
    (hz : t[0]! = 0)
    (hf : C.all (fun w => D.contains (qfrSymbolRecode p t w)) = true)
    (hb : D.all (fun w => C.contains (qfrSymbolRecode q u w)) = true) :
    qfrPackedSetsEqualThrough n C D := by
  refine ⟨p,q,t,u,hp,ht,hz,?_,?_⟩
  · intro w hw
    simpa using List.all_eq_true.mp hf w hw
  · intro w hw
    simpa using List.all_eq_true.mp hb w hw

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
theorem qfrProveGottesmanCases : qfrGottesmanCases := by
  constructor
  · exact qfrPresentPackedEquiv
      [0,1,2,3,6,7,4,5,10,11,8,9,12,13,14,15]
      [0,1,2,3,6,7,4,5,10,11,8,9,12,13,14,15]
      [0,3,1,2] [0,2,3,1] (by unfold qfrIsPermutationLists; decide)
      (by unfold qfrIsPermutationLists; decide) (by decide) (by decide) (by decide)
  · exact qfrPresentPackedEquiv
      [0,1,14,15,24,25,22,23,20,21,26,27,12,13,2,3,30,31,16,17,6,7,8,9,10,11,4,5,18,19,28,29]
      [0,1,14,15,26,27,20,21,22,23,24,25,12,13,2,3,18,19,28,29,8,9,6,7,4,5,10,11,30,31,16,17]
      [0,1,3,2] [0,1,3,2] (by unfold qfrIsPermutationLists; decide)
      (by unfold qfrIsPermutationLists; decide) (by decide) (by decide) (by decide)

def qfrExtSimplexWord (m : ℕ) (f : ℕ → ℕ) (a c : ℕ) : gtWord :=
  gtPack <| (List.range (2^m)).map fun i =>
    let x := gtParity m (a &&& i) ^^^ (c%2)
    let y := gtParity m (f a &&& i) ^^^ (c/2)
    x+2*y

def qfrBinaryPermPacked (m : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ a : Fin (2^m), f a.val < 2^m) ∧
  (∀ a b : Fin (2^m), f (a.val ^^^ b.val) = (f a.val ^^^ f b.val)) ∧
  (∀ a b : Fin (2^m), f a.val = f b.val → a=b) ∧
  (∀ a : Fin (2^m), f a.val = a.val → a.val=0)

def qfrInnerQuotientIso (C : List gtWord) (m : ℕ) (φ : gtWord → ℕ) : Prop :=
  (∀ w ∈ C, φ w < 2^m) ∧
  (∀ a : Fin (2^m), ∃! w, w ∈ C ∧ φ w=a.val) ∧
  (∀ w v : gtWord, w ∈ C → v ∈ C → φ (gtPlus w v) = (φ w ^^^ φ v))

def qfrPackedCat (n : ℕ) (a b : gtWord) : gtWord :=
  (a.1 ||| (b.1 <<< n), a.2 ||| (b.2 <<< n))

def qfrGlueExt (m n : ℕ) (C : List gtWord) (f : ℕ → ℕ) (φ : gtWord → ℕ) :
    List gtWord :=
  C.flatMap fun w =>
    (List.range 4).map fun c => qfrPackedCat n w (qfrExtSimplexWord m f (φ w) c)

inductive qfrExtendedFamily : (m n : ℕ) → List gtWord → Prop
  | baseTwo : qfrExtendedFamily 2 5 (gtSpan gtInnerHamming)
  | baseThree :
      qfrExtendedFamily 3 8 (qfrSimplexPackedList 3 (qfrCompanionPacked 3 3))
  | glue (m n : ℕ) (C : List gtWord) (f : ℕ → ℕ) (φ : gtWord → ℕ)
      (hm : 3 < m) (hC : qfrExtendedFamily (m-2) n C) (hf : qfrBinaryPermPacked m f)
      (hφ : qfrInnerQuotientIso C m φ) :
      qfrExtendedFamily m (n+2^m) (qfrGlueExt m n C f φ)

def qfrExtWE (n : ℕ) (C : List gtWord) (x y : ℚ) : ℚ :=
  (C.eraseDups.map fun w => x^(n-gtWeight n w)*y^(gtWeight n w)).sum

def qfrExtendedWeight : Prop :=
  ∀ (m n : ℕ) (C : List gtWord), qfrExtendedFamily m n C → ∀ x y : ℚ,
    qfrExtWE n C x y =
      if m%2=0 then x^n+(2^(m+2)-1)*x^(n-2^m)*y^(2^m)
      else x^n+(2^(m+2)-2^m)*x^(n-2^m+2)*y^(2^m-2)+(2^m-1)*x^(n-2^m)*y^(2^m)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 18000000 in
theorem qfrRefuteExtendedWeight : ¬ qfrExtendedWeight := by
  intro h
  let f := qfrCompanionPacked 3 3
  have H := h 3 8 (qfrSimplexPackedList 3 f) qfrExtendedFamily.baseThree 1 2
  have hactual : qfrExtWE 8 (qfrSimplexPackedList 3 f) 1 2 = 2561 := by
    have hweights : (qfrSimplexPackedList 3 (qfrCompanionPacked 3 3)).eraseDups.map
        (gtWeight 8) = [0,8,8,8] ++ List.replicate 28 6 := by decide
    calc
      _ = (((qfrSimplexPackedList 3 (qfrCompanionPacked 3 3)).eraseDups.map
          (gtWeight 8)).map (fun r => (2 : ℚ)^r)).sum := by
            simp only [f,qfrExtWE,one_pow,one_mul,List.map_map,Function.comp_def]
      _ = _ := by
        rw [hweights]
        norm_num [List.replicate,List.sum]
  rw [hactual] at H
  norm_num at H

def qfrPackedDualFamily (n : ℕ) (C : List gtWord) (w : gtWord) : Prop :=
  w.1 < 2^n ∧ w.2 < 2^n ∧ gtInDual n C w = true

def qfrExtendedDual : Prop :=
  ∀ (m n : ℕ) (C : List gtWord), qfrExtendedFamily m n C →
    (∀ w : gtWord, qfrPackedDualFamily n C w → w ≠ (0,0) → 3≤gtWeight n w) ∧
    ∃ w : gtWord, qfrPackedDualFamily n C w ∧ gtWeight n w=3

def qfrPackedAdditive (C : List gtWord) : Prop :=
  (0,0) ∈ C ∧ ∀ u ∈ C, ∀ v ∈ C, gtPlus u v ∈ C

def qfrPackedLinear (C : List gtWord) : Prop :=
  qfrPackedAdditive C ∧ ∀ w ∈ C, gtOmega w ∈ C

def qfrExtendedPurity : Prop :=
  (∀ (m n : ℕ) (C : List gtWord), qfrExtendedFamily m n C →
    qfrPackedAdditive C ∧ gtIsSelfOrthogonal n C = true ∧
      ∀ w, qfrPackedDualFamily n C w → w ≠ (0,0) → 3 ≤ gtWeight n w) ∧
  ∃ m n : ℕ, m%2=0 ∧ ∃ C D : List gtWord,
    qfrExtendedFamily m n C ∧ qfrExtendedFamily m n D ∧ qfrPackedLinear C ∧ ¬qfrPackedLinear D

def qfrFigTwoActualWeights : Prop :=
  let C := (gtSpan gtFigTwoStabilizer).eraseDups
  C.length = 128 ∧
  (C.filter (fun w => gtWeight 40 w == 0)).length = 1 ∧
  (C.filter (fun w => gtWeight 40 w == 30)).length = 112 ∧
  (C.filter (fun w => gtWeight 40 w == 32)).length = 15

set_option maxRecDepth 5000 in
set_option maxHeartbeats 18000000 in
theorem qfrProveFigTwoActualWeights : qfrFigTwoActualWeights := by
  unfold qfrFigTwoActualWeights
  decide

def qfrPackedSymbol (z : gtWord) (i : Nat) : gbSym :=
  (((z.1 >>> i)%2 : ℕ),((z.2 >>> i)%2 : ℕ))

def qfrPackedCode (n : ℕ) (rows : List gtWord) : gbWords n := by
  exact (gtSpan rows).toFinset.image (fun z i => qfrPackedSymbol z i.val)

def qfrEightClassification : Prop :=
  let C := qfrPackedCode 8 gtEightCodeStabilizer
  gbQCode 8 3 3 C ∧
  (∀ D : gbWords 8, gbQCode 8 3 3 D → gbEquivalent D C) ∧
  (∃ f : AddAut (gcBinaryWord 3), qfrNoFixed f ∧ gbEquivalent (qfrSimplexCode f) C) ∧
  qfrAutoOrder C = 168 ∧
  qfrIsSemidirect (qfrCodeAutomorphisms C) qfrAffine8 (Multiplicative (ZMod 3))

def qfrNoteIAut : Prop :=
  let A := qfrPackedCode 12 gtNoteITwelveRows
  let B := qfrPackedCode 14 gtNoteIFourteenRows
  qfrAutoOrder A = 720 ∧ qfrAutoOrder B = 8064 ∧
    qfrCodeTransitive A ∧ qfrCodeTransitive B

def qfrDodecaAut : Prop :=
  let C := qfrPackedCode 12 (gtDodecaMatrix.map gtPack)
  qfrAutoOrder C = 648 ∧ qfrCodeTransitive C

def qfrHexaAut : Prop :=
  let C := qfrPackedCode 6 gtHexacodeRows
  qfrAutoOrder C = 2160 ∧
  ∃ f : qfrCodeAutomorphisms C →* Equiv.Perm (Fin 6), Function.Surjective f ∧
    Nonempty (f.ker ≃* Multiplicative (ZMod 3))

def qfrRandom17Rows : List gtWord := [[0,0,1,0,2,3,2,3,1,1,2,3,0,0,1,1,3],
  [0,0,2,1,0,2,0,3,3,3,1,1,2,3,3,1,1],
  [0,1,0,0,1,2,1,2,3,3,3,0,3,1,2,0,3],
  [0,2,0,2,2,0,3,1,3,1,2,3,2,1,2,2,1],
  [1,0,0,2,3,0,0,1,2,2,3,1,3,2,0,3,1],
  [2,0,0,1,3,3,3,0,3,0,3,1,0,1,1,2,3]].map gtPack

def qfrRandom17 : Prop :=
  let C := qfrPackedCode 17 qfrRandom17Rows
  C.card = 2^6 ∧ qfrAutoOrder C = 1

def qfrCyclicCode {n : ℕ} (hd : 0<n) (κ : gbSym) (C : gbWords n) : Prop :=
  ∀ w ∈ C, (fun i : Fin n =>
    if hi : i.val = 0 then gcMul κ (w ⟨n-1,by omega⟩)
    else w ⟨i.val-1,by omega⟩) ∈ C

def qfrOddHamming : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    let n := (4^m-1)/3
    ∀ (hn : 0<n) (H : gbWords n),
      qfrClassicalLinear H → H.card = 4^(n-m) → gbMinWeight H 3 →
      ((Even m) → qfrCyclicCode hn gcOne H ∧ qfrCyclicCode hn gcOne (gbDual H)) ∧
      ((Odd m) → ∃ a b : gbSym, (a=gcOmega ∨ a=gcOmega2) ∧
          (b=gcOmega ∨ b=gcOmega2) ∧ qfrCyclicCode hn a H ∧ qfrCyclicCode hn b (gbDual H))

def qfrNonadditive5 : Prop :=
  qfrRawQuantumCode 5 6 2 ∧ ¬ qfrRawQuantumCode 5 7 2 ∧
  (∃ C : gbWords 5, gbQCode 5 2 2 C) ∧
  (∀ k : ℕ, 2 < k → ¬ ∃ C : gbWords 5, gbQCode 5 k 2 C) ∧
  ∀ m : ℕ, 2 ≤ m → qfrRawQuantumCode (2*m+1) (3*2^(2*m-3)) 2

def qfrBCHFamily : Prop :=
  ∀ m : ℕ, 4≤m →
    let n := (4^m-1)/3
    ∀ (r d : ℕ), (r,d) ∈ ([(1,3),(2,4),(3,5),(4,7)] : List (ℕ×ℕ)) →
      ∃ (hn : 0<n) (C : gbWords n), qfrClassicalLinear C ∧ gbQCode n (n-2*r*m) d C ∧
        ∃ κ : gbSym, (κ=gcOne ∨ κ=gcOmega ∨ κ=gcOmega2) ∧ qfrCyclicCode hn κ C

def qfrLPUpperException : Prop :=
  gtSpecialUpperMarks.length = 10 ∧
  ∀ (n k lo hi lower upper : ℕ), (n,k,lo,hi,lower,upper) ∈ gtPrintedBoundCells →
    if upper=2 ∨ upper=3 then
      qfrLPExists n (hi+1) (2^k) ∧ ¬ qfrLPExists n (hi+2) (2^k)
    else ¬ qfrLPExists n (hi+1) (2^k)

def qfrSomeExtremaPure : Prop :=
  ∃ n₁ k₁ n₂ k₂ : ℕ, (n₁,k₁) ≠ (n₂,k₂) ∧
    ∀ (n k : ℕ), (n,k) = (n₁,k₁) ∨ (n,k) = (n₂,k₂) →
      ∃ lo hi lower upper : ℕ, (n,k,lo,hi,lower,upper) ∈ gtPrintedBoundCells ∧
        qfrLPExists n hi (2^k) ∧ ¬qfrLPExists n (hi+1) (2^k) ∧
        ∀ W Wp S, qfrGeneralLPW n hi (2^k) W Wp S → qfrLPPure n hi W
def qfrLinearRows {n s : ℕ} (G : Fin s → gbWord n) : gbWords n := by
  exact Finset.univ.image (fun (c : Fin s → gbSym) (i : Fin n) =>
    ∑ j, gcMul (c j) (G j i))

def qfrOvoidColumns (G : Fin 4 → gbWord 17) : Prop :=
  (∀ i : Fin 17, ∃ r, G r i ≠ 0) ∧
  ∀ i j k : Fin 17, i≠j → i≠k → j≠k →
    ∀ a b c : gbSym, (∀ r, gcMul a (G r i) + gcMul b (G r j) + gcMul c (G r k) = 0) →
      a=0 ∧ b=0 ∧ c=0

def qfrOvoidCode : Prop :=
  ∃ G : Fin 4 → gbWord 17, qfrOvoidColumns G ∧
    let C := qfrLinearRows G
    gbQCode 17 9 4 C ∧ gbMinWeight C 12 ∧
    qfrCyclicCode (by decide) gcOne C ∧
    qfrCyclicCode (by decide) gcOne (gbDual C) ∧
    gbDual C = qfrPackedCode 17 (gtLineRows (gtCyclicRows 17 [[1,2,1,2,1] ++ List.replicate 12 0])) ∧
    (∀ j, gbCountWeight C j = if j=0 then 1 else if j=12 then 204 else if j=16 then 51 else 0) ∧
    qfrAutoOrder C = 48960
def qfrLPIntegralCandidates : Prop :=
  ∀ n K d : ℕ, 1≤n → n≤45 → 3≤d → d≤n → 1<K →
    (¬ ∃ k : ℕ, K=2^k) →
    (qfrLPMax n d (K : ℝ) ↔
      (n,K,d) ∈ ([(10,24,3),(13,40,4),(21,7168,4),(24,49152,4),
        (22,384,6),(22,56,7),(24,24,8),(39,24,13)] : List (ℕ × ℕ × ℕ)))


open Polynomial
open scoped BigOperators

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

abbrev QhcFour := GaloisField 2 2
abbrev QhcWord (n : ℕ) := ZMod n → QhcFour
abbrev QhcSyndrome (m : ℕ) := Fin m → QhcFour

noncomputable def qhcShift (n : ℕ) : Module.End QhcFour (QhcWord n) where
  toFun w i := w (i-1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem qhcShiftPow (n k : ℕ) (w : QhcWord n) (i : ZMod n) :
    ((qhcShift n)^k : Module.End QhcFour (QhcWord n)) w i = w (i-k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change ((qhcShift n)^k : Module.End QhcFour (QhcWord n)) w (i-1) = _
    rw [ih]
    congr 1
    push_cast
    ring

noncomputable def qhcColumn {n m : ℕ} (P : QhcWord n →ₗ[QhcFour] QhcSyndrome m)
    (i : ZMod n) : QhcSyndrome m := P (Pi.single i 1)

def qhcProjectiveParity {n m : ℕ} (P : QhcWord n →ₗ[QhcFour] QhcSyndrome m) : Prop :=
  (∀ i, qhcColumn P i ≠ 0) ∧
  (∀ x : QhcSyndrome m, x ≠ 0 → ∃ (i : ZMod n) (a : QhcFour), a ≠ 0 ∧ x = a • qhcColumn P i) ∧
  (∀ i j (a : QhcFour), a ≠ 0 → qhcColumn P i = a • qhcColumn P j → i = j)

noncomputable def qhcTwistedShift {n : ℕ} (a : QhcFour) (w : QhcWord n) : QhcWord n :=
  fun i => if i = 0 then a * w (i-1) else w (i-1)

def qhcHermitianDual {n : ℕ} [NeZero n] (C : Set (QhcWord n)) : Set (QhcWord n) :=
  {u | ∀ w ∈ C, ∑ i : ZMod n, (u i)^2 * w i = 0}

def qhcPrintedHammingShift : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    let n := (4^m-1)/3
    ∀ hn : 0 < n,
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    ∃ P : QhcWord n →ₗ[QhcFour] QhcSyndrome m,
      qhcProjectiveParity P ∧
      let H : Set (QhcWord n) := {w | P w = 0}
      let C := qhcHermitianDual H
      (Even m → (∀ w ∈ H, qhcShift n w ∈ H) ∧ (∀ w ∈ C, qhcShift n w ∈ C)) ∧
      (Odd m → ∃ a b : QhcFour, a ≠ 0 ∧ b ≠ 0 ∧
        (∀ w ∈ H, qhcTwistedShift a w ∈ H) ∧ (∀ w ∈ C, qhcTwistedShift b w ∈ C))

theorem qhcFourCube (a : QhcFour) (ha : a ≠ 0) : a^3 = 1 := by
  classical
  haveI : Fintype QhcFour := Fintype.ofFinite _
  have h := FiniteField.pow_card_sub_one_eq_one a ha
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)] at h
  exact h

theorem qhcCubicEigenvector {V : Type} [AddCommGroup V] [Module QhcFour V]
    (S : Module.End QhcFour V) (hS : S^3 = 1) (x : V) (hx : x ≠ 0) :
    ∃ c : QhcFour, ∃ y : V, y ≠ 0 ∧ S y = c • y := by
  classical
  haveI : Fintype QhcFour := Fintype.ofFinite _
  have hc : Fintype.card QhcFour = 4 := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 2 (by decide)]
    norm_num
  have hω : ∃ ω : QhcFour, ω ≠ 0 ∧ ω ≠ 1 := by
    by_contra! h
    have hsub : (Finset.univ : Finset QhcFour) ⊆ {0,1} := by
      intro a _
      by_cases ha : a=0
      · simp [ha]
      · simp [h a ha]
    have hle := Finset.card_le_card hsub
    simpa [hc] using hle
  obtain ⟨ω,hω0,hω1⟩ := hω
  have hpow := qhcFourCube ω hω0
  have hωsum : 1 + ω + ω^2 = 0 := by
    have hmul : (ω-1)*(1+ω+ω^2) = 0 := by
      calc
        _ = ω^3-1 := by ring
        _ = 0 := by simp [hpow]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hω1)
  have hfactor : (X - C (1 : QhcFour)) * (X - C ω) * (X - C (ω^2)) = X^3 - 1 := by
    have hr : C (1 + ω + ω^2) = (0 : Polynomial QhcFour) := by rw [hωsum,map_zero]
    have hsum : (1 : Polynomial QhcFour) + C ω + (C ω)^2 = 0 := by simpa using hr
    have hpw : (C ω)^3 = (1 : Polynomial QhcFour) := by rw [← map_pow,hpow,map_one]
    have hw : C ω + (C ω)^2 = (-1 : Polynomial QhcFour) := by
      linear_combination hsum
    rw [map_one,map_pow]
    calc
      _ = X^3 - 1 - X^2 * (1 + C ω + (C ω)^2) +
        X * (C ω + (C ω)^2 + (C ω)^3) + (1 - (C ω)^3) := by ring
      _ = X^3 - 1 := by rw [hsum,hpw,hw]; simp
  have hprod := congrArg (Polynomial.aeval S) hfactor
  simp only [map_mul,map_sub,aeval_X,aeval_C,map_pow,map_one,hS,sub_self] at hprod
  let B := S - algebraMap QhcFour (Module.End QhcFour V) ω
  let D := S - algebraMap QhcFour (Module.End QhcFour V) (ω^2)
  have hzero : (S-1) (B (D x)) = 0 := by
    change ((S-1)*B*D) x = 0
    have h : (S-1)*B*D = 0 := by simpa [B,D,map_pow] using hprod
    rw [h]
    rfl
  by_cases hD : D x = 0
  · refine ⟨ω^2,x,hx,sub_eq_zero.mp ?_⟩
    exact hD
  by_cases hB : B (D x) = 0
  · refine ⟨ω,D x,hD,sub_eq_zero.mp ?_⟩
    exact hB
  refine ⟨1,B (D x),hB,sub_eq_zero.mp ?_⟩
  simpa using hzero

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem qhcNoCyclicMultipleOfThree {n m r : ℕ} [NeZero n] (hn : n = 3*r) (hr : 0 < r)
    (P : QhcWord n →ₗ[QhcFour] QhcSyndrome m)
    (hp : qhcProjectiveParity P) (hs : ∀ w, P w = 0 → P (qhcShift n w) = 0) : False := by
  classical
  obtain ⟨hcol,hcover,hunique⟩ := hp
  have hsurj : Function.Surjective P := by
    intro x
    by_cases hx : x=0
    · exact ⟨0,by simpa using hx.symm⟩
    obtain ⟨i,a,_,h⟩ := hcover x hx
    refine ⟨a • Pi.single i 1, ?_⟩
    rw [P.map_smul, ← qhcColumn]
    exact h.symm
  have hker : P.ker ≤ (P.comp (qhcShift n)).ker := by
    intro w h
    exact hs w h
  let L := P.ker.liftQ (P.comp (qhcShift n)) hker
  let e := P.quotKerEquivOfSurjective hsurj
  let T : Module.End QhcFour (QhcSyndrome m) := L.comp e.symm.toLinearMap
  have hT (w) : T (P w) = P (qhcShift n w) := by
    change L (e.symm (P w)) = _
    rw [← P.quotKerEquivOfSurjective_apply_mk hsurj w]
    change L (e.symm (e (Submodule.Quotient.mk w))) = _
    rw [e.symm_apply_apply]
    rfl
  have ht (k : ℕ) (w : QhcWord n) :
      (T^k : Module.End QhcFour (QhcSyndrome m)) (P w) =
        P ((qhcShift n^k : Module.End QhcFour (QhcWord n)) w) := by
    induction k generalizing w with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, hT, ih]
  have hperiod : T^n = 1 := by
    apply LinearMap.ext
    intro x
    obtain ⟨w,rfl⟩ := hsurj x
    rw [ht,Module.End.one_apply]
    congr 1
    ext i
    rw [qhcShiftPow, ZMod.natCast_self, sub_zero]
  have hinj (k : ℕ) (hk : k ≤ n) :
      Function.Injective (T^k : Module.End QhcFour (QhcSyndrome m)) := by
    intro a b h
    have hh := congrArg (fun x => (T^(n-k) : Module.End QhcFour (QhcSyndrome m)) x) h
    change (T^(n-k) * T^k) a = (T^(n-k) * T^k) b at hh
    rwa [← pow_add, Nat.sub_add_cancel hk, hperiod, Module.End.one_apply, Module.End.one_apply] at hh
  have hiterate (k : ℕ) : (T^k : Module.End QhcFour (QhcSyndrome m)) (qhcColumn P 0) =
      qhcColumn P (k : ZMod n) := by
    unfold qhcColumn
    rw [ht]
    congr 1
    ext i
    rw [qhcShiftPow]
    simp [Pi.single_apply, sub_eq_zero]
  let S := T^r
  have hS : S^3 = 1 := by
    dsimp [S]
    rw [← pow_mul]
    simpa only [Nat.mul_comm r 3, ← hn] using hperiod
  obtain ⟨c,y,hy,hev⟩ := qhcCubicEigenvector S hS (qhcColumn P 0) (hcol 0)
  obtain ⟨i,a,_,hrep⟩ := hcover y hy
  have hrep' : y = a • (T^i.val : Module.End QhcFour (QhcSyndrome m)) (qhcColumn P 0) := by
    rw [hiterate,ZMod.natCast_zmod_val]
    exact hrep
  have hk : i.val ≤ n := Nat.le_of_lt i.val_lt
  have hcomm : S * T^i.val = T^i.val * S := by
    dsimp [S]
    rw [← pow_add, ← pow_add, Nat.add_comm r]
  have hrn : r < n := by omega
  have hc : c ≠ 0 := by
    intro hc
    apply hy
    apply hinj r hrn.le
    simpa [S,hc] using hev
  have haeq : S (qhcColumn P 0) = c • qhcColumn P 0 := by
    apply hinj i.val hk
    have hcomm' : S ((T^i.val : Module.End QhcFour (QhcSyndrome m)) (qhcColumn P 0)) =
        (T^i.val : Module.End QhcFour (QhcSyndrome m)) (S (qhcColumn P 0)) :=
      DFunLike.congr_fun hcomm (qhcColumn P 0)
    have hr := (T^i.val : Module.End QhcFour (QhcSyndrome m)).map_smul c (qhcColumn P 0)
    rw [hrep',S.map_smul,hcomm',← smul_comm a c,← hr] at hev
    have ha : a ≠ 0 := by
      intro ha
      apply hy
      simp [hrep',ha]
    have hh := congrArg (fun x : QhcSyndrome m => a⁻¹ • x) hev
    simpa [smul_smul, ← mul_assoc, inv_mul_cancel₀ ha] using hh
  have he := hiterate r
  change S (qhcColumn P 0) = _ at he
  have hh := hunique (r : ZMod n) 0 c hc (he.symm.trans haeq)
  have hval := congrArg ZMod.val hh
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hrn, ZMod.val_zero] at hval
  omega

theorem qhcRefutePrintedHammingShift : ¬ qhcPrintedHammingShift := by
  intro h
  obtain ⟨P,hproj,hshift,_⟩ := h 6 (by decide) (by decide)
  have hEven : Even 6 := ⟨3,by decide⟩
  letI : NeZero 1365 := ⟨by decide⟩
  exact qhcNoCyclicMultipleOfThree (n := 1365) (m := 6) (r := 455) (by decide) (by decide) P hproj (fun w hw => (hshift hEven).1 w hw)



open scoped BigOperators


theorem qfrEndpointLP4 (d : ℕ) (hd : 2 ≤ d) (W Wp S : Fin 5 → ℝ)
    (h : qfrGeneralLPW 4 d 4 W Wp S) :
    W 1 = 0 ∧ W 2 = 0 ∧ Wp 2 = 18 := by
  obtain ⟨hz,hpz,hdual,_,hbelow,hn⟩ := h
  have h1 : Wp 1 = W 1 := hbelow 1 (by change 1 < d; omega)
  have hm : W 1 + W 2 + W 3 + W 4 = 3 := by
    have hh := hdual 1 0
    norm_num [qfrLPWValue, Fin.sum_univ_succ] at hh
    linear_combination -4 * hh + 4 * hpz - hz
  have hAt0 := hdual 1 0
  have hAt1 := hdual 1 1
  have hAt2 := hdual 1 2
  have hAt3 := hdual 1 3
  have hAt4 := hdual 1 4
  norm_num [qfrLPWValue, Fin.sum_univ_succ] at hAt0 hAt1 hAt2 hAt3 hAt4
  have hcoef1 : 4 * Wp 1 = (12) * W 0 + (8) * W 1 + (4) * W 2 + (-4) * W 4 := by
    linear_combination (4 / 12 : ℝ) * ((-25) * hAt0 + (48) * hAt1 + (-36) * hAt2 + (16) * hAt3 + (-3) * hAt4)
  have hcoef2 : 4 * Wp 2 = (54) * W 0 + (18) * W 1 + (-2) * W 2 + (-6) * W 3 + (6) * W 4 := by
    linear_combination (4 / 24 : ℝ) * ((35) * hAt0 + (-104) * hAt1 + (114) * hAt2 + (-56) * hAt3 + (11) * hAt4)
  have hnon1 : 0 ≤ W 1 := (hn 1).1
  have hnon2 : 0 ≤ W 2 := (hn 2).1
  have hnon3 : 0 ≤ W 3 := (hn 3).1
  have hw1 : W 1 = 0 := by linarith
  have hw2 : W 2 = 0 := by linarith
  have hw3 : W 3 = 0 := by linarith
  have hw4 : W 4 = 3 := by linarith
  refine ⟨hw1, hw2, ?_⟩
  linarith

theorem qfrEndpointFeasible4 : qfrLPExists 4 2 4 := by
  let A : Fin 5 → ℝ := ![1, 0, 0, 0, 3]
  let B : Fin 5 → ℝ := ![1, 0, 18, 24, 21]
  refine ⟨A,B,B,?_,?_,?_,?_,?_,?_⟩
  · rfl
  · rfl
  · intro x y
    norm_num [qfrLPWValue, Fin.sum_univ_succ, A, B]
    <;> ring
  · intro x y
    norm_num [qfrLPWValue, Fin.sum_univ_succ, A, B]
    <;> ring
  · intro j hj
    fin_cases j <;> norm_num at hj <;> norm_num [A, B]
  · intro j
    fin_cases j <;> norm_num [A,B]

theorem qfrEndpointExact4 : qfrLPExists 4 2 4 ∧ ¬ qfrLPExists 4 3 4 ∧
    ∀ W Wp S, qfrGeneralLPW 4 2 4 W Wp S → qfrLPPure 4 2 W := by
  refine ⟨qfrEndpointFeasible4,?_,?_⟩
  · rintro ⟨W,Wp,S,h⟩
    have ⟨_,hW,hWp⟩ := qfrEndpointLP4 3 (by decide) W Wp S h
    have he := h.2.2.2.2.1 2 (by decide)
    rw [hW,hWp] at he
    norm_num at he
  · intro W Wp S h j hj hj'
    have hidx : j = 1 := Fin.ext (by change j.val = 1; omega)
    rw [hidx]
    exact (qfrEndpointLP4 2 (by decide) W Wp S h).1


theorem qfrEndpointLP6 (d : ℕ) (hd : 2 ≤ d) (W Wp S : Fin 7 → ℝ)
    (h : qfrGeneralLPW 6 d 16 W Wp S) :
    W 1 = 0 ∧ W 2 = 0 ∧ Wp 2 = 45 := by
  obtain ⟨hz,hpz,hdual,_,hbelow,hn⟩ := h
  have h1 : Wp 1 = W 1 := hbelow 1 (by change 1 < d; omega)
  have hm : W 1 + W 2 + W 3 + W 4 + W 5 + W 6 = 3 := by
    have hh := hdual 1 0
    norm_num [qfrLPWValue, Fin.sum_univ_succ] at hh
    linear_combination -4 * hh + 4 * hpz - hz
  have hAt0 := hdual 1 0
  have hAt1 := hdual 1 1
  have hAt2 := hdual 1 2
  have hAt3 := hdual 1 3
  have hAt4 := hdual 1 4
  have hAt5 := hdual 1 5
  have hAt6 := hdual 1 6
  norm_num [qfrLPWValue, Fin.sum_univ_succ] at hAt0 hAt1 hAt2 hAt3 hAt4 hAt5 hAt6
  have hcoef1 : 4 * Wp 1 = (18) * W 0 + (14) * W 1 + (10) * W 2 + (6) * W 3 + (2) * W 4 + (-2) * W 5 + (-6) * W 6 := by
    linear_combination (4 / 60 : ℝ) * ((-147) * hAt0 + (360) * hAt1 + (-450) * hAt2 + (400) * hAt3 + (-225) * hAt4 + (72) * hAt5 + (-10) * hAt6)
  have hcoef2 : 4 * Wp 2 = (135) * W 0 + (75) * W 1 + (31) * W 2 + (3) * W 3 + (-9) * W 4 + (-5) * W 5 + (15) * W 6 := by
    linear_combination (4 / 360 : ℝ) * ((812) * hAt0 + (-3132) * hAt1 + (5265) * hAt2 + (-5080) * hAt3 + (2970) * hAt4 + (-972) * hAt5 + (137) * hAt6)
  have hnon1 : 0 ≤ W 1 := (hn 1).1
  have hnon2 : 0 ≤ W 2 := (hn 2).1
  have hnon3 : 0 ≤ W 3 := (hn 3).1
  have hnon4 : 0 ≤ W 4 := (hn 4).1
  have hnon5 : 0 ≤ W 5 := (hn 5).1
  have hw1 : W 1 = 0 := by linarith
  have hw2 : W 2 = 0 := by linarith
  have hw3 : W 3 = 0 := by linarith
  have hw4 : W 4 = 0 := by linarith
  have hw5 : W 5 = 0 := by linarith
  have hw6 : W 6 = 3 := by linarith
  refine ⟨hw1, hw2, ?_⟩
  linarith

theorem qfrEndpointFeasible6 : qfrLPExists 6 2 16 := by
  let A : Fin 7 → ℝ := ![1, 0, 0, 0, 0, 0, 3]
  let B : Fin 7 → ℝ := ![1, 0, 45, 120, 315, 360, 183]
  refine ⟨A,B,B,?_,?_,?_,?_,?_,?_⟩
  · rfl
  · rfl
  · intro x y
    norm_num [qfrLPWValue, Fin.sum_univ_succ, A, B]
    <;> ring
  · intro x y
    norm_num [qfrLPWValue, Fin.sum_univ_succ, A, B]
    <;> ring
  · intro j hj
    fin_cases j <;> norm_num at hj <;> norm_num [A, B]
  · intro j
    fin_cases j <;> norm_num [A,B]

theorem qfrEndpointExact6 : qfrLPExists 6 2 16 ∧ ¬ qfrLPExists 6 3 16 ∧
    ∀ W Wp S, qfrGeneralLPW 6 2 16 W Wp S → qfrLPPure 6 2 W := by
  refine ⟨qfrEndpointFeasible6,?_,?_⟩
  · rintro ⟨W,Wp,S,h⟩
    have ⟨_,hW,hWp⟩ := qfrEndpointLP6 3 (by decide) W Wp S h
    have he := h.2.2.2.2.1 2 (by decide)
    rw [hW,hWp] at he
    norm_num at he
  · intro W Wp S h j hj hj'
    have hidx : j = 1 := Fin.ext (by change j.val = 1; omega)
    rw [hidx]
    exact (qfrEndpointLP6 2 (by decide) W Wp S h).1

theorem qfrProveSomeExtremaPure : qfrSomeExtremaPure := by
  refine ⟨4,2,6,4,by decide,?_⟩
  intro n k h
  rcases h with h|h
  · cases Prod.mk.inj h with
    | intro h₁ h₂ =>
      subst n
      subst k
      refine ⟨2,2,0,0,by decide,?_⟩
      simpa only [show (2 : ℝ)^2 = 4 by norm_num] using qfrEndpointExact4
  · cases Prod.mk.inj h with
    | intro h₁ h₂ =>
      subst n
      subst k
      refine ⟨2,2,0,0,by decide,?_⟩
      simpa only [show (2 : ℝ)^4 = 16 by norm_num] using qfrEndpointExact6


open scoped BigOperators

abbrev QvMessage := Fin 6 → ZMod 2

def qvBits (a : Fin 64) : QvMessage :=
  fun i => (if a.val.testBit i.val then 1 else 0)

def qvXor (a b : Fin 64) : Fin 64 :=
  Fin.ofNat 64 (a.val ^^^ b.val)

def qvRows : Fin 6 → List ℕ :=
  ![[0,0,1,0,2,3,2,3,1,1,2,3,0,0,1,1,3],
    [0,0,2,1,0,2,0,3,3,3,1,1,2,3,3,1,1],
    [0,1,0,0,1,2,1,2,3,3,3,0,3,1,2,0,3],
    [0,2,0,2,2,0,3,1,3,1,2,3,2,1,2,2,1],
    [1,0,0,2,3,0,0,1,2,2,3,1,3,2,0,3,1],
    [2,0,0,1,3,3,3,0,3,0,3,1,0,1,1,2,3]]

def qvRow (r : Fin 6) (i : Fin 17) : gbSym :=
  let d := (qvRows r)[i.val]!
  (((d%2 : ℕ) : ZMod 2),((d/2 : ℕ) : ZMod 2))

def qvColumnEval (i : Fin 17) (a : QvMessage) : gbSym :=
  ∑ r, a r • qvRow r i

def qvVector (a : QvMessage) : gbWord 17 := fun i => qvColumnEval i a

def qvEnc (a : Fin 64) : gbWord 17 := qvVector (qvBits a)

def qvRepresented : gbWords 17 := Finset.univ.image qvEnc

lemma qvAdd (a b : QvMessage) : qvVector (a+b) = qvVector a + qvVector b := by
  funext i
  simp [qvVector,qvColumnEval,Pi.add_apply,add_smul,Finset.sum_add_distrib]

set_option maxHeartbeats 12000000 in
lemma qvBitsInj : Function.Injective qvBits := by
  have h : ∀ a b : Fin 64, ((List.finRange 6).map (qvBits a)) =
      ((List.finRange 6).map (qvBits b)) → a=b := by decide
  intro a b he
  exact h a b (congrArg (List.map · (List.finRange 6)) he)

lemma qvBitsSurj : Function.Surjective qvBits := by
  apply (Finite.injective_iff_surjective_of_equiv _).mp qvBitsInj
  exact Fintype.equivOfCardEq (by simp [QvMessage,ZMod.card])

lemma qvEncAdd (a b : Fin 64) : qvEnc (qvXor a b) = qvEnc a + qvEnc b := by
  have h : ∀ i : Fin 6, qvBits (qvXor a b) i = qvBits a i + qvBits b i := by
    intro i
    have hlt : a.val ^^^ b.val < 64 := by
      exact Nat.xor_lt_two_pow (n := 6) a.isLt b.isLt
    simp [qvBits,qvXor,Fin.ofNat, Nat.mod_eq_of_lt hlt,Nat.testBit_xor]
    cases a.val.testBit i.val <;> cases b.val.testBit i.val <;> decide
  have hfn : qvBits (qvXor a b) = qvBits a+qvBits b := funext h
  unfold qvEnc
  rw [hfn,qvAdd]

set_option maxHeartbeats 18000000 in
lemma qvEncInj : Function.Injective qvEnc := by
  have h : ∀ a b : Fin 64, ((List.finRange 3).map (fun i => qvEnc a (Fin.castLE (by decide) i))) =
      ((List.finRange 3).map (fun i => qvEnc b (Fin.castLE (by decide) i))) → a=b := by
    decide
  intro a b hab
  exact h a b (congrArg (fun w : gbWord 17 => (List.finRange 3).map (fun i => w (Fin.castLE (by decide) i))) hab)

set_option maxHeartbeats 24000000 in
lemma qvPackedReadback :
    ∀ a : Fin 64, ∀ i : Fin 17,
      qvEnc a i = qfrPackedSymbol ((gtSpan qfrRandom17Rows)[a.val]!) i.val := by
  decide

lemma qvCodeEq : qvRepresented = qfrPackedCode 17 qfrRandom17Rows := by
  have hlength : (gtSpan qfrRandom17Rows).length = 64 := by decide
  ext w
  simp only [qvRepresented,Finset.mem_image,Finset.mem_univ,true_and,qfrPackedCode,List.mem_toFinset]
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨(gtSpan qfrRandom17Rows)[a.val]!,?_,?_⟩
    · have hlt : a.val < (gtSpan qfrRandom17Rows).length := by omega
      rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hlt,Option.getD_some]
      exact List.getElem_mem _
    · exact (funext (qvPackedReadback a)).symm
  · rintro ⟨z,hz,h⟩
    obtain ⟨i,hi,hit⟩ := List.mem_iff_getElem.mp hz
    let a : Fin 64 := ⟨i,by omega⟩
    refine ⟨a,?_⟩
    rw [←h]
    funext j
    rw [qvPackedReadback a j]
    change qfrPackedSymbol (gtSpan qfrRandom17Rows)[i]! j.val = _
    rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,hit]

noncomputable def qvIso : Fin 64 ≃ ↑qvRepresented :=
  Equiv.ofBijective (fun a => ⟨qvEnc a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun _ _ e => qvEncInj (congrArg Subtype.val e), by
       rintro ⟨w,hw⟩
       obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hw
       exact ⟨a,rfl⟩⟩

lemma qvLocalAdd (p : gbLocalEquiv) (a b : gbSym) : p.val (a+b) = p.val a+p.val b := by
  obtain ⟨i,rfl⟩ := gbLocalGenerated p
  have h : ∀ (i : Fin 6) (a b : gbSym),
      (gbSixLocal i).val (a+b) = (gbSixLocal i).val a + (gbSixLocal i).val b := by decide
  exact h i a b

lemma qvActAdd (p : gbCodeAction 17) (a b : gbWord 17) :
    gbAct p (a+b) = gbAct p a + gbAct p b := by
  funext i
  exact qvLocalAdd (p.2 i) (a (p.1 i)) (b (p.1 i))

noncomputable def qvInduced (p : gbCodeAction 17) (hp : gbStabilizes p qvRepresented) :
    Equiv.Perm (Fin 64) :=
  qvIso.trans ((gbWordPermutation p).subtypeEquiv hp) |>.trans qvIso.symm

lemma qvInducedAction (p : gbCodeAction 17) (hp : gbStabilizes p qvRepresented) (a : Fin 64) :
    qvEnc (qvInduced p hp a) = gbAct p (qvEnc a) := by
  change (qvIso (qvIso.symm _)).val = _
  rw [qvIso.apply_symm_apply]
  rfl

def qvWeights : List ℕ := [0, 12, 13, 13, 12, 14, 13, 13, 14, 12, 13, 13, 12, 12, 13, 13, 12, 16, 13, 13, 14, 12, 13, 13, 12, 14, 13, 13, 12, 12, 13, 13, 12, 12, 13, 13, 12, 14, 13, 13, 12, 14, 13, 13, 14, 14, 13, 13, 12, 12, 13, 13, 14, 12, 13, 13, 14, 12, 13, 13, 14, 14, 13, 13]
def qvZeroMasks : List ℕ := [65535, 4222189076152335, 1229782938247303441, 14699750060766265395, 722071964740487685, 9404222467855171905, 405330153900974085, 675645536033857545, 2918967064828318785, 1452554095849669185, 4792151164602303105, 2454893099818951185, 13848582064413084675, 13838439259909926915, 2612690600125864065, 28878674614812825, 1317382133714813985]

def qvW (a : Fin 64) : ℕ := qvWeights[a.val]!
def qvZ (a : Fin 64) (i : Fin 17) : Bool := qvZeroMasks[i.val]!.testBit a.val

set_option maxHeartbeats 16000000 in
lemma qvWeightChecked : ∀ a : Fin 64, qvW a = gbWeight (qvEnc a) := by decide

set_option maxHeartbeats 16000000 in
lemma qvZeroChecked :
    ∀ (a : Fin 64) (i : Fin 17), qvZ a i = true ↔ qvEnc a i = 0 := by decide

def qvColumnSig (xs : List (Fin 64)) (i : Fin 17) : ℕ :=
  xs.foldr (fun x b => (if qvZ x i then 1 else 0)+2*b) 0

def qvSigs (xs : List (Fin 64)) : List ℕ :=
  (List.finRange 17).map (qvColumnSig xs)

def qvWeightComp (xs ys : List (Fin 64)) : Bool :=
  xs.map qvW == ys.map qvW

def qvCompatible (xs ys : List (Fin 64)) : Bool :=
  qvWeightComp xs ys && (qvSigs xs).isPerm (qvSigs ys)

def qvExpand (xs : List (Fin 64)) (a : Fin 64) : List (Fin 64) :=
  xs ++ xs.map (qvXor a)

def qvRun (xs : List (Fin 64)) : List (Fin 64) → List (Fin 64)
  | [] => xs
  | a::rest => qvRun (qvExpand xs a) rest

def qvIndependent (xs : List (Fin 64)) : List (Fin 64) → Prop
  | [] => True
  | a::rest => a∉xs ∧ qvIndependent (qvExpand xs a) rest

def qvSearch (xs ys : List (Fin 64)) : List (Fin 64) → List (List (Fin 64))
  | [] => [ys]
  | a::rest =>
    let ax := qvExpand xs a
    ((List.finRange 64).filter fun b => !ys.contains b && qvCompatible ax (qvExpand ys b))
      |>.flatMap fun b => qvSearch ax (qvExpand ys b) rest

lemma qvWeightedMap (h : Equiv.Perm (Fin 64)) (w : ∀ a, qvW (h a) = qvW a)
    (xs : List (Fin 64)) : qvWeightComp xs (xs.map h) = true := by
  have he : xs.map qvW = (xs.map h).map qvW := by
    rw [List.map_map]
    congr 1
    funext i
    exact (w i).symm
  show (xs.map qvW == (xs.map h).map qvW) = true
  rw [he]
  simp

lemma qvSigColumnEq (h : Equiv.Perm (Fin 64)) (p : Equiv.Perm (Fin 17))
    (z : ∀ a i, qvZ (h a) i = qvZ a (p i)) (xs : List (Fin 64)) (i : Fin 17) :
    qvColumnSig (xs.map h) i = qvColumnSig xs (p i) := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    change (if qvZ (h b) i then 1 else 0) + 2*qvColumnSig (rest.map h) i =
      (if qvZ b (p i) then 1 else 0) + 2*qvColumnSig rest (p i)
    rw [z,ih]

lemma qvSigMap (h : Equiv.Perm (Fin 64)) (p : Equiv.Perm (Fin 17))
    (z : ∀ a i, qvZ (h a) i = qvZ a (p i)) (xs : List (Fin 64)) :
    (qvSigs xs).Perm (qvSigs (xs.map h)) := by
  have he : qvSigs (xs.map h) = ((List.finRange 17).map p).map (qvColumnSig xs) := by
    unfold qvSigs
    rw [List.map_map]
    congr 1
    funext i
    exact qvSigColumnEq h p z xs i
  rw [he]
  exact (p.map_finRange_perm.map (qvColumnSig xs)).symm

lemma qvExpandMap (h : Equiv.Perm (Fin 64)) (ha : ∀ a b, h (qvXor a b) = qvXor (h a) (h b))
    (xs : List (Fin 64)) (a : Fin 64) :
    (qvExpand xs a).map h = qvExpand (xs.map h) (h a) := by
  simp only [qvExpand,List.map_append,List.map_map]
  congr 2
  funext i
  exact ha a i

lemma qvSearchLift (h : Equiv.Perm (Fin 64)) (w : ∀ a, qvW (h a) = qvW a)
    (ha : ∀ a b, h (qvXor a b) = qvXor (h a) (h b))
    (p : Equiv.Perm (Fin 17)) (z : ∀ a i, qvZ (h a) i = qvZ a (p i))
    (todo xs : List (Fin 64)) (hs : qvIndependent xs todo) :
    (qvRun xs todo).map h ∈ qvSearch xs (xs.map h) todo := by
  induction todo generalizing xs with
  | nil => simp [qvRun,qvSearch]
  | cons a rest ih =>
    simp only [qvSearch] 
    apply List.mem_flatMap.mpr
    refine ⟨h a, ?_, ?_⟩
    · apply List.mem_filter.mpr
      refine ⟨by simp,?_⟩
      have notmem : h a ∉ xs.map h := by
        intro HH
        obtain ⟨x,hx,he⟩ := List.mem_map.mp HH
        exact hs.1 ((h.injective he) ▸ hx)
      rw [←qvExpandMap h ha]
      simp [qvCompatible,qvWeightedMap h w,qvSigMap h p z,List.isPerm_iff,notmem]
    · rw [←qvExpandMap h ha]
      exact ih _ hs.2

def qvBasis : List (Fin 64) := [17,5,8,32,1,2]

lemma qvIndependentBasis : qvIndependent [0] qvBasis := by simp only [qvBasis,qvIndependent]; decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma qvSearchCertificate : qvSearch [0] [0] qvBasis = [qvRun [0] qvBasis] := by decide

lemma qvBasisEnumeration : ∀ a : Fin 64, a ∈ qvRun [0] qvBasis := by decide

lemma qvMapFixed {h : Equiv.Perm (Fin 64)} {xs : List (Fin 64)}
    (hf : xs.map h = xs) : ∀ a ∈ xs, h a = a := by
  induction xs with
  | nil => simp
  | cons u rest ih =>
    have H : h u :: rest.map h = u :: rest := hf
    obtain ⟨hu,hr⟩ := List.cons.inj H
    intro a ha
    rcases List.mem_cons.mp ha with e | e
    · exact e ▸ hu
    · exact ih hr a e

lemma qvKernelsDistinct :
    ∀ i j : Fin 17, qvZeroMasks[i.val]! = qvZeroMasks[j.val]! → i=j := by decide

lemma qvMaskMapHint :
    ∀ i j : Fin 17,
      (List.finRange 64).map (fun a => qvZ a i) = (List.finRange 64).map (fun a => qvZ a j) →
      i = j := by decide

lemma qvColumnOnto : ∀ i : Fin 17, ∀ s : gbSym, ∃ a : Fin 64, qvEnc a i = s := by decide

lemma qvInducedZero {p : gbCodeAction 17} {hp : gbStabilizes p qvRepresented} :
    qvInduced p hp 0 = 0 := by
  apply qvEncInj
  rw [qvInducedAction]
  have H : qvEnc 0 = 0 := by
    funext i
    norm_num [qvEnc,qvVector,qvBits,qvColumnEval]
  rw [H]
  funext i
  exact (p.2 i).property

lemma qvInducedId (p : gbCodeAction 17) (hp : gbStabilizes p qvRepresented) :
    ∀ a, qvInduced p hp a = a := by
  let h := qvInduced p hp
  have ha (a b : Fin 64) : h (qvXor a b) = qvXor (h a) (h b) := by
    apply qvEncInj
    simp only [qvEncAdd,h,qvInducedAction,qvActAdd]
  have hw (a : Fin 64) : qvW (h a) = qvW a := by
    simp only [qvWeightChecked,h,qvInducedAction]
    exact (gbProveHammingTrace 17 p (qvEnc a) 0).1
  have hz (a : Fin 64) (i : Fin 17) : qvZ (h a) i = qvZ a (p.1 i) := by
    apply Bool.eq_iff_iff.mpr
    rw [qvZeroChecked,qvZeroChecked]
    rw [qvInducedAction p hp]
    exact gbLocalPreservesZero _ _
  have hmem := qvSearchLift h hw ha p.1 hz qvBasis [0] qvIndependentBasis
  have h0 : h 0 = 0 := qvInducedZero
  simp only [List.map_cons,List.map_nil,h0,qvSearchCertificate,List.mem_singleton] at hmem
  intro a
  exact qvMapFixed hmem a (qvBasisEnumeration a)

lemma qvIdentityAction (p : gbCodeAction 17) (hp : gbStabilizes p qvRepresented) :
    gbWordPermutation p = 1 := by
  have ha (a : Fin 64) : gbAct p (qvEnc a) = qvEnc a := by
    rw [←qvInducedAction p hp, qvInducedId p hp]
  have he (i : Fin 17) : p.1 i = i := by
    apply qvMaskMapHint
    congr 1
    funext a
    apply Bool.eq_iff_iff.mpr
    rw [qvZeroChecked,qvZeroChecked]
    have e := congrFun (ha a) i
    change (p.2 i).val (qvEnc a (p.1 i)) = qvEnc a i at e
    rw [←e,gbLocalPreservesZero]
  have hf (i : Fin 17) (b : gbSym) : (p.2 i).val b = b := by
    obtain ⟨a,hh⟩ := qvColumnOnto i b
    have hz := congrFun (ha a) i
    change (p.2 i).val (qvEnc a (p.1 i)) = qvEnc a i at hz
    simpa [he i,hh] using hz
  apply Equiv.ext
  intro v
  funext i
  change (p.2 i).val (v (p.1 i)) = v i
  rw [he,hf]

theorem qvTrivialActualGroup (g : qfrCodeAutomorphisms qvRepresented) : g = 1 := by
  have hSet := g.property
  obtain ⟨p,e⟩ := g.val.property
  change qvRepresented.map g.val.val.toEmbedding = qvRepresented at hSet
  rw [←e] at hSet
  have hp : gbStabilizes p qvRepresented := by
    intro w
    constructor
    · intro hw
      change gbWordPermutation p w ∈ qvRepresented
      rw [←hSet]
      exact Finset.mem_map.mpr ⟨w,hw,rfl⟩
    · intro hw
      change gbWordPermutation p w ∈ qvRepresented at hw
      rw [←hSet] at hw
      obtain ⟨u,hu,huv⟩ := Finset.mem_map.mp hw
      have he := (gbWordPermutation p).injective huv
      exact he ▸ hu
  apply Subtype.ext
  apply Subtype.ext
  exact e.symm.trans (qvIdentityAction p hp)

theorem qfrProveRandom17 : qfrRandom17 := by
  unfold qfrRandom17
  simp only [←qvCodeEq]
  refine ⟨?_,?_⟩
  · simp [qvRepresented, Finset.card_image_of_injective _ qvEncInj]
  · unfold qfrAutoOrder
    let G := qfrCodeAutomorphisms qvRepresented
    haveI : Finite G := inferInstance
    letI : Fintype G := Fintype.ofFinite G
    change Nat.card G = 1
    rw [Nat.card_eq_fintype_card,Fintype.card_eq_one_iff]
    exact ⟨1,qvTrivialActualGroup⟩

open scoped Matrix

def qfrConjugatesPauli {n : ℕ} (U : GclMat n) (f : GclErrorLinear n) : Prop :=
  ∀ (p : Fin 4) (a : GqError n), ∃ t : Fin 4,
    U * gqPauliMatrix p a * Uᴴ = gqPauliMatrix t (f a)

def qfrConjugatesRealPauli {n : ℕ}
    (U : Matrix (GqBinary n) (GqBinary n) ℝ) (f : GclErrorLinear n) : Prop :=
  ∀ (p : Bool) (a : GqError n), ∃ t : Bool,
    U * gclRealPauli p a * Uᴴ = gclRealPauli t (f a)

def qfrCliffordQuotientAction : Prop :=
  ∀ n : ℕ, 1≤n →
    (∀ U : GclFull n, ∃! f : gclSymplectic n, qfrConjugatesPauli U.val f.val) ∧
    (∀ f : gclSymplectic n, ∃ U : GclFull n, qfrConjugatesPauli U.val f.val) ∧
    (∀ U : gclLReal n, ∃! f : gclOrthogonalPlus n, qfrConjugatesRealPauli U.val.val f.val) ∧
    (∀ f : gclOrthogonalPlus n, ∃ U : gclLReal n, qfrConjugatesRealPauli U.val.val f.val)


open Polynomial
open scoped BigOperators

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

abbrev QfrFourField := GaloisField 2 2
abbrev QfrPoly := Polynomial QfrFourField

noncomputable def qfrReverseConjMonic (p : QfrPoly) : QfrPoly :=
  let q := (p.map (frobenius QfrFourField 2)).reverse
  C (q.leadingCoeff⁻¹)*q

def qfrDaggerFactors (n : ℕ) (κ : QfrFourField) (ps qs : List QfrPoly) : Prop :=
  (X^n - C κ) = ps.prod*(qs.map (fun q => q*qfrReverseConjMonic q)).prod ∧
  (ps ++ qs ++ qs.map qfrReverseConjMonic).Nodup ∧
  (∀ p ∈ ps ++ qs ++ qs.map qfrReverseConjMonic, p.Monic ∧ Irreducible p) ∧
  (∀ p ∈ ps, qfrReverseConjMonic p = p)

def qfrConstaPartition : Prop :=
  ∀ n : ℕ, Odd n → ∀ κ : QfrFourField, κ ≠ 0 →
    ∃ ps qs : List QfrPoly, qfrDaggerFactors n κ ps qs

noncomputable def qfrPrintedDag (n : ℕ) (κ : QfrFourField) (g : QfrPoly) : QfrPoly :=
  C (κ * ((g.coeff 0)^2)) +
    ∑ j ∈ Finset.Ico 1 n, C ((g.coeff (n-j))^2)*X^j

def qfrConstaCriterion : Prop :=
  ∀ n : ℕ, Odd n → ∀ κ : QfrFourField, κ ≠ 0 →
    ∀ ps qs : List QfrPoly, qfrDaggerFactors n κ ps qs →
      ∀ g : QfrPoly, g ∣ X^n-C κ → g.natDegree < n →
        ((X^n-C κ) ∣ g*qfrPrintedDag n κ g ↔
          (∀ p ∈ ps, p ∣ g) ∧ (∀ q ∈ qs, q ∣ g ∨ qfrReverseConjMonic q ∣ g))

noncomputable def qfrPolynomialWord {n : ℕ} (w : Fin n → QfrFourField) : QfrPoly :=
  ∑ j, C (w j)*X^j.val

noncomputable def qfrPolyWordWeight {n : ℕ} (w : Fin n → QfrFourField) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n)).filter (fun j => w j ≠ 0)).card

def qfrBCHPolynomialCode (n : ℕ) (g : QfrPoly) : Set (Fin n → QfrFourField) :=
  {w | g ∣ qfrPolynomialWord w}

def qfrBCHDual {n : ℕ} (B : Set (Fin n → QfrFourField)) : Set (Fin n → QfrFourField) :=
  {u | ∀ w ∈ B, ∑ j, (u j)^2 * w j = 0}

def qfrBCHBound : Prop :=
  ∀ n d : ℕ, Odd n → 1 ≤ d →
    ∀ (L : Type) [Field L] [Finite L] [Algebra QfrFourField L],
    ∀ ξ : L, IsPrimitiveRoot ξ n →
    ∀ (s e : ℕ), Nat.Coprime e n →
    ∀ (g : QfrPoly) (qs χs : List QfrPoly),
      qfrDaggerFactors n 1 χs qs →
      g.Monic → g ∣ X^n-C 1 →
      (∀ p : QfrPoly, p.Monic → Irreducible p → p ∣ g →
           qfrReverseConjMonic p ≠ p ∧ ¬qfrReverseConjMonic p ∣ g) →
      (∀ j : Fin (d-1), (g.map (algebraMap QfrFourField L)).eval (ξ^(s+e*j.val)) = 0) →
      (∀ r : QfrPoly, r.Monic → r ∣ g → r ≠ g →
        ∃ j : Fin (d-1), (r.map (algebraMap QfrFourField L)).eval (ξ^(s+e*j.val)) ≠ 0) →
      let B := qfrBCHPolynomialCode n g
      qfrBCHDual B ⊆ B ∧ (∀ w ∈ B, w ≠ 0 → d ≤ qfrPolyWordWeight w) ∧
        2*g.natDegree ≤ n

noncomputable def qfrConjLaurentResidue (n : ℕ) (κ : QfrFourField) (g : QfrPoly) : QfrPoly :=
  C ((g.coeff 0)^2) +
    ∑ j ∈ Finset.Ico 1 n, C (κ⁻¹ * (g.coeff (n-j))^2)*X^j

def qfrConstaReciprocal : Prop :=
  ∀ n : ℕ, Odd n → ∀ κ : QfrFourField, κ ≠ 0 →
    ∀ g : QfrPoly, g ∣ X^n-C κ → g.natDegree < n →
      (X^n-C κ) ∣ (qfrPrintedDag n κ g - qfrConjLaurentResidue n κ g)

theorem qfrChooseNontrivialUnit : ∃ κ : QfrFourField, κ ≠ 0 ∧ κ ≠ 1 := by
  classical
  by_contra! h
  letI : Fintype QfrFourField := Fintype.ofFinite _
  let f (x : QfrFourField) : Bool := decide (x=0)
  have injective : Function.Injective f := by
    intro a b hab
    have hzero : (a=0) ↔ (b=0) := by
      change decide (a=0) = decide (b=0) at hab
      constructor
      · intro e
        exact of_decide_eq_true (hab.symm.trans (decide_eq_true e))
      · intro e
        exact of_decide_eq_true (hab.trans (decide_eq_true e))
    by_cases h0 : a=0
    · exact h0.trans (hzero.mp h0).symm
    · exact (h _ h0).trans (h _ (mt hzero.mpr h0)).symm
  have hh := Fintype.card_le_of_injective f injective
  have h4 : Fintype.card QfrFourField = 4 := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 2 (by decide : (2 : ℕ) ≠ 0)
  rw [h4] at hh
  norm_num at hh

theorem qfrRefuteConstaReciprocal : ¬ qfrConstaReciprocal := by
  intro h
  obtain ⟨κ,hκ0,hκ1⟩ := qfrChooseNontrivialUnit
  obtain ⟨b,hb⟩ := h 1 (by decide) κ hκ0 1 (one_dvd _) (by simp)
  have h0 := congrArg (eval κ) hb
  simp [qfrPrintedDag,qfrConjLaurentResidue] at h0
  exact hκ1 (sub_eq_zero.mp h0)

theorem qfrCorrectConstaReciprocal (n : ℕ) (κ : QfrFourField) (hκ : κ ≠ 0) (g : QfrPoly) :
    qfrPrintedDag n κ g = C κ * qfrConjLaurentResidue n κ g := by
  simp only [qfrPrintedDag,qfrConjLaurentResidue,mul_add,Finset.mul_sum,C_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have h : κ*(κ⁻¹*(g.coeff (n-j))^2) = (g.coeff (n-j))^2 := by
    rw [←mul_assoc, mul_inv_cancel₀ hκ, one_mul]
  calc
    _ = C (κ*(κ⁻¹*(g.coeff (n-j))^2)) * X^j := by rw [h]
    _ = _ := by simp only [Polynomial.C_mul,mul_assoc]

lemma qfrFourCases : ∀ a : GcFour, a=0 ∨ a=gcOne ∨ a=gcOmega ∨ a=gcOmega2 := by decide
lemma qfrGFOneMul : ∀ a : GcFour, gcMul gcOne a = a := by decide
lemma qfrGFZeroMul : ∀ a : GcFour, gcMul 0 a = 0 := by decide
lemma qfrGFMulZero : ∀ a : GcFour, gcMul a 0 = 0 := by decide
lemma qfrGFOmega2 : gcMul gcOmega gcOmega = gcOmega2 := by decide
lemma qfrGFMulAssoc : ∀ a b c : GcFour, gcMul a (gcMul b c) = gcMul (gcMul a b) c := by decide
lemma qfrGFMulAdd : ∀ a b c : GcFour, gcMul a (b+c) = gcMul a b + gcMul a c := by decide
lemma qfrGFAddMul : ∀ a b c : GcFour, gcMul (a+b) c = gcMul a c + gcMul b c := by decide
lemma qfrGFMulConj : ∀ a : GcFour, a≠0 → gcMul a (gcConj a) = gcOne := by decide
lemma qfrGFMulZeroIff : ∀ a b : GcFour, a≠0 → (gcMul a b = 0 ↔ b=0) := by decide

def qfrVecScale {n : ℕ} (a : GcFour) (v : GcWord (Fin n)) : GcWord (Fin n) :=
  fun i => gcMul a (v i)

lemma qfrVecScaleZero {n : ℕ} (a : GcFour) : qfrVecScale a (0 : GcWord (Fin n)) = 0 :=
  funext fun _ => qfrGFMulZero a
lemma qfrVecZeroScale {n : ℕ} (v : GcWord (Fin n)) : qfrVecScale 0 v = 0 :=
  funext fun i => qfrGFZeroMul (v i)
lemma qfrVecOneScale {n : ℕ} (v : GcWord (Fin n)) : qfrVecScale gcOne v = v :=
  funext fun i => qfrGFOneMul (v i)

lemma qfrVecScaleMul {n : ℕ} (a b : GcFour) (v : GcWord (Fin n)) :
    qfrVecScale a (qfrVecScale b v) = qfrVecScale (gcMul a b) v :=
  funext fun i => qfrGFMulAssoc a b (v i)

lemma qfrVecScaleSum {n : ℕ} (a : GcFour) (u v : GcWord (Fin n)) :
    qfrVecScale a (u+v) = qfrVecScale a u + qfrVecScale a v :=
  funext fun i => qfrGFMulAdd a (u i) (v i)

lemma qfrVecScalarsSum {n : ℕ} (a b : GcFour) (v : GcWord (Fin n)) :
    qfrVecScale (a+b) v = qfrVecScale a v + qfrVecScale b v :=
  funext fun i => qfrGFAddMul a b (v i)

lemma qfrClosedScalars {n : ℕ} {C : Set (GcWord (Fin n))} (h : gcLinear C)
    (a : GcFour) {v : GcWord (Fin n)} (hv : v∈C) : qfrVecScale a v ∈ C := by
  rcases qfrFourCases a with z|o|w|w2
  · simpa [z,qfrVecZeroScale] using h.1.1
  · simpa [o,qfrVecOneScale] using hv
  · exact w ▸ h.2 v hv
  · have hh := h.2 (gcRot v) (h.2 v hv)
    change qfrVecScale gcOmega (qfrVecScale gcOmega v) ∈ C at hh
    simpa [qfrVecScaleMul,qfrGFOmega2,w2] using hh

def qfrAddOneGenerator {n : ℕ} (D : Set (GcWord (Fin n))) (v : GcWord (Fin n)) :
    Set (GcWord (Fin n)) :=
  {w | ∃ u∈D, ∃ b : GcBit, w=u+qfrVecScale (b,0) v}

def qfrLinearOneGenerator {n : ℕ} (D : Set (GcWord (Fin n))) (v : GcWord (Fin n)) :
    Set (GcWord (Fin n)) :=
  {w | ∃ u∈D, ∃ a : GcFour, w=u+qfrVecScale a v}

def qfrOneGeneratorDistance : Prop :=
  ∀ (n k d : ℕ) (D D' : Finset (GcWord (Fin n))) (v : GcWord (Fin n)),
    gcLinear (gcAsSet D) → D.card=2^(n+k) → D'.card=2^(n+k+1) →
    gcAsSet D' = qfrAddOneGenerator (gcAsSet D) v → gcMinOf (gcAsSet D') d →
      gcLinear (qfrLinearOneGenerator (gcAsSet D) v) ∧
        gcMinOf (qfrLinearOneGenerator (gcAsSet D) v) d

lemma qfrWeightScaleNonzero {n : ℕ} {a : GcFour} (ha : a ≠ 0) (v : GcWord (Fin n)) :
    gcWeight (qfrVecScale a v) = gcWeight v := by
  have eq : gcSupport (qfrVecScale a v) = gcSupport v := by
    unfold gcSupport
    ext i
    rw [Finset.mem_filter,Finset.mem_filter]
    exact and_congr Iff.rfl (not_congr (qfrGFMulZeroIff a (v i) ha))
  simp only [gcWeight,eq]

theorem qfrProveOneGeneratorDistance : qfrOneGeneratorDistance := by
  intro n k d D D' v hd _ _ hD hm
  constructor
  · refine ⟨⟨?_,?_⟩,?_⟩
    · exact ⟨0,hd.1.1,0,by rw [qfrVecZeroScale,zero_add]⟩
    · rintro x ⟨u,hu,a,rfl⟩ y ⟨w,hw,b,rfl⟩
      refine ⟨u+w,hd.1.2 u hu w hw,a+b,?_⟩
      rw [qfrVecScalarsSum]
      ac_rfl
    · rintro x ⟨u,hu,a,rfl⟩
      refine ⟨qfrVecScale gcOmega u,qfrClosedScalars hd _ hu,gcMul gcOmega a,?_⟩
      change qfrVecScale gcOmega (u+qfrVecScale a v) = _
      rw [qfrVecScaleSum,qfrVecScaleMul]
  · rw [hD] at hm
    constructor
    · obtain ⟨w,⟨u,hu,a,rfl⟩,hn,hw⟩ := hm.1
      exact ⟨_,⟨u,hu,(a,0),rfl⟩,hn,hw⟩
    · rintro w ⟨u,hu,a,rfl⟩ hneq
      by_cases hq : a=0
      · subst a
        exact hm.2 _ ⟨u,hu,0,rfl⟩ hneq
      · let z := qfrVecScale (gcConj a) u+v
        have hz : z ∈ qfrAddOneGenerator (gcAsSet D) v := by
          refine ⟨qfrVecScale (gcConj a) u,qfrClosedScalars hd _ hu,1,?_⟩
          exact congrArg (qfrVecScale (gcConj a) u + ·) (qfrVecOneScale v).symm
        have hw : qfrVecScale a z = u+qfrVecScale a v := by
          unfold z
          rw [qfrVecScaleSum,qfrVecScaleMul,qfrGFMulConj a hq,qfrVecOneScale]
        have hzn : z≠0 := by
          intro e
          apply hneq
          rw [←hw,e,qfrVecScaleZero]
        rw [←hw,qfrWeightScaleNonzero hq]
        exact hm.2 _ hz hzn


open scoped Matrix


theorem qdpBCHEvaluation {n : ℕ} {L : Type} [Field L] [Algebra QfrFourField L]
    (x : L) (w : Fin n → QfrFourField) :
    ((qfrPolynomialWord w).map (algebraMap QfrFourField L)).eval x =
      ∑ j, (algebraMap QfrFourField L (w j)) * x^j.val := by
  simp [qfrPolynomialWord, Polynomial.map_sum, Polynomial.eval_finsetSum]

theorem qdpAffineBCHDistance (n d : ℕ) {L : Type} [Field L] [Algebra QfrFourField L]
    {ξ : L} (hξ : IsPrimitiveRoot ξ n) (hn : 0<n) (β : L) (hβ : β≠0) (s e : ℕ) (he : e.Coprime n)
    (g : QfrPoly)
    (roots : ∀ j : Fin (d-1), (g.map (algebraMap QfrFourField L)).eval (β*ξ^(s+e*j.val)) = 0)
    (w : Fin n → QfrFourField) (hw : w ∈ qfrBCHPolynomialCode n g) (hnon : w ≠ 0) :
    d ≤ qfrPolyWordWeight w := by
  classical
  by_contra hsmall
  push Not at hsmall
  let S := (Finset.univ : Finset (Fin n)).filter (fun i => w i ≠ 0)
  have hd : S.card ≤ d-1 := by change qfrPolyWordWeight w ≤ d-1; omega
  let en : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let pos : Fin S.card → Fin n := fun i => (en i).val
  let v : Fin S.card → L := fun i => (ξ^e)^(pos i).val
  let a : Fin S.card → L := fun i =>
    (algebraMap QfrFourField L (w (pos i))) * (β*ξ^s)^(pos i).val
  have hpos : Function.Injective pos := Subtype.val_injective.comp en.injective
  have hve : IsPrimitiveRoot (ξ^e) n := hξ.pow_of_coprime e he
  have hv : Function.Injective v := by
    intro i j h
    exact hpos (Fin.ext (hve.pow_inj (pos i).isLt (pos j).isLt h))
  have hdet : (Matrix.vandermonde v).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hv
  have hcoeff (j : Fin S.card) : ∑ i, a i * v i^j.val = 0 := by
    have hev : ((qfrPolynomialWord w).map (algebraMap QfrFourField L)).eval (β*ξ^(s+e*j.val)) = 0 := by
      obtain ⟨p,hp⟩ := hw
      rw [hp, Polynomial.map_mul, Polynomial.eval_mul, roots ⟨j, lt_of_lt_of_le j.isLt hd⟩, zero_mul]
    rw [qdpBCHEvaluation] at hev
    calc
      ∑ i, a i * v i^j.val =
          ∑ i : S, (algebraMap QfrFourField L (w i.val)) * (β*ξ^(s+e*j.val))^i.val.val := by
        apply Fintype.sum_equiv en
        intro i
        simp only [a,v,pos,pow_add,mul_pow,← pow_mul]
        rw [show e*(en i).val.val*j.val = e*j.val*(en i).val.val by ring]
        ac_rfl
      _ = ∑ i ∈ S, (algebraMap QfrFourField L (w i)) * (β*ξ^(s+e*j.val))^i.val :=
        Finset.sum_coe_sort S (fun i : Fin n => (algebraMap QfrFourField L (w i)) * (β*ξ^(s+e*j.val))^i.val)
      _ = ∑ i, (algebraMap QfrFourField L (w i)) * (β*ξ^(s+e*j.val))^i.val := by
        apply Finset.sum_subset (Finset.subset_univ S)
        intro i _ hi
        have hz : w i = 0 := by simpa [S] using hi
        simp [hz]
      _ = 0 := hev
  have hvm : a ᵥ* Matrix.vandermonde v = 0 := by
    funext j
    exact hcoeff j
  have hazero : a = 0 := Matrix.eq_zero_of_vecMul_eq_zero hdet hvm
  apply hnon
  funext j
  by_contra hj
  change w j ≠ 0 at hj
  have hm : j ∈ S := by simp [S,hj]
  let i := en.symm ⟨j,hm⟩
  have hi : pos i = j := by simp [pos,i]
  have ha := congrFun hazero i
  change (algebraMap QfrFourField L (w (pos i))) * (β*ξ^s)^(pos i).val = 0 at ha
  rw [hi] at ha
  have hpow : (β*ξ^s)^j.val ≠ 0 := pow_ne_zero _ (mul_ne_zero hβ (pow_ne_zero _ (hξ.ne_zero hn.ne')))
  have heval := (mul_eq_zero.mp ha).resolve_right hpow
  apply hj
  exact (algebraMap QfrFourField L).injective (by simpa using heval)


theorem qdpBCHDistance (n d : ℕ) {L : Type} [Field L] [Algebra QfrFourField L]
    {ξ : L} (hξ : IsPrimitiveRoot ξ n) (hn : 0<n) (s e : ℕ) (he : e.Coprime n)
    (g : QfrPoly)
    (roots : ∀ j : Fin (d-1), (g.map (algebraMap QfrFourField L)).eval (ξ^(s+e*j.val)) = 0)
    (w : Fin n → QfrFourField) (hw : w ∈ qfrBCHPolynomialCode n g) (hnon : w ≠ 0) :
    d ≤ qfrPolyWordWeight w :=
  qdpAffineBCHDistance n d hξ hn 1 one_ne_zero s e he g (fun j => by simpa using roots j) w hw hnon



noncomputable def qdpCyclotomicCoset {n : ℕ} (a : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j => ∃ t : ℕ, j.val ≡ a.val*4^t [MOD n])

theorem qdpFourCard : Nat.card QfrFourField = 4 := by
  simpa using GaloisField.card 2 2 (by decide)

theorem qdpRootPowerIff {L : Type} [Field L] {n : ℕ} {ξ : L}
    (hξ : IsPrimitiveRoot ξ n) (hn : 0<n) (a b : ℕ) :
    ξ^a = ξ^b ↔ a ≡ b [MOD n] := by
  rw [(hξ.isOfFinOrder hn.ne').pow_eq_pow_iff_modEq, hξ.eq_orderOf]

theorem qdpEveryFactorSplits {n : ℕ} {L : Type} [Field L] [Algebra QfrFourField L]
    {ξ : L} (hξ : IsPrimitiveRoot ξ n) (hn : 0<n)
    {q : QfrPoly} (hq : q ∣ X^n - C 1) :
    ((q.map (algebraMap QfrFourField L))).Splits := by
  have hs : (X^n - C (1:L)).Splits := by
    rw [splits_iff_card_roots, ← nthRoots, hξ.card_nthRoots_one, natDegree_X_pow_sub_C]
  have hm := map_dvd (Polynomial.mapRingHom (algebraMap QfrFourField L)) hq
  exact hs.of_dvd (X_pow_sub_C_ne_zero hn 1) (by simpa using hm)

theorem qdpRootIsPower {n : ℕ} {L : Type} [Field L] [Algebra QfrFourField L]
    {ξ : L} (hξ : IsPrimitiveRoot ξ n) (hn : 0<n)
    {q : QfrPoly} (hq : q ∣ X^n - C 1) {x : L}
    (hx : (q.map (algebraMap QfrFourField L)).eval x = 0) : ∃ j : Fin n, ξ^j.val = x := by
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨h,hh⟩ := hq
  have he := congrArg ((evalRingHom x).comp (mapRingHom (algebraMap QfrFourField L))) hh
  have hxn : x^n=1 := sub_eq_zero.mp (by simpa [hx] using he)
  obtain ⟨j,hj,heq⟩ := hξ.eq_pow_of_pow_eq_one hxn
  exact ⟨⟨j,hj⟩,heq⟩

theorem qdpRootsAreCyclotomicCoset {n : ℕ} {L : Type} [Field L] [Finite L]
    [Algebra QfrFourField L] {ξ : L} (hξ : IsPrimitiveRoot ξ n) (hn : 0<n)
    {q : QfrPoly} (hq : q ∣ X^n - C 1) (hm : q.Monic) (hirr : Irreducible q) :
    ∃ a : Fin n, ∀ j : Fin n,
      (q.map (algebraMap QfrFourField L)).eval (ξ^j.val) = 0 ↔ j ∈ qdpCyclotomicCoset a := by
  classical
  obtain ⟨x,hx⟩ := (qdpEveryFactorSplits hξ hn hq).exists_eval_eq_zero (by
    rw [degree_map]
    exact (degree_pos_of_irreducible hirr).ne')
  obtain ⟨a,ha⟩ := qdpRootIsPower hξ hn hq hx
  letI : Fintype QfrFourField := Fintype.ofFinite QfrFourField
  have hcard : Fintype.card QfrFourField = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact qdpFourCard
  have hx' : aeval x q = 0 := by simpa [aeval_def,eval_map] using hx
  have hmin := minpoly.eq_of_irreducible_of_monic hirr hx' hm
  refine ⟨a, fun j => ?_⟩
  rw [show ((q.map (algebraMap QfrFourField L)).eval (ξ^j.val) = 0) ↔
    aeval (ξ^j.val) q = 0 by simp [aeval_def,eval_map],
    ← minpoly.eq_iff_aeval_eq_zero hirr hm]
  simp only [qdpCyclotomicCoset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hh
    have orbit := (Normal.minpoly_eq_iff_mem_orbit (F := QfrFourField) L).mp (hh.symm.trans hmin)
    obtain ⟨σ,hσ⟩ := orbit
    change σ x = ξ^j.val at hσ
    obtain ⟨t,ht⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow QfrFourField L).surjective σ
    have hσ' : σ x = x^(4^t.val) := by
      rw [← ht, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, hcard]
    refine ⟨t.val, (qdpRootPowerIff hξ hn _ _).mp ?_⟩
    rw [pow_mul, ha, ← hσ']
    exact hσ.symm
  · rintro ⟨t,ht⟩
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic QfrFourField L ^ t
    have hσ' : σ x = x^(4^t) := by
      rw [show σ = FiniteField.frobeniusAlgEquivOfAlgebraic QfrFourField L ^ t from rfl,
        AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, hcard]
    have heq : σ x = ξ^j.val := by
      rw [hσ',← ha,← pow_mul]
      exact ((qdpRootPowerIff hξ hn _ _).mpr ht).symm
    rw [← heq, hmin, minpoly.algEquiv_eq]


theorem qdpDaggerRootIff {L : Type} [Field L] [Algebra QfrFourField L]
    (q : QfrPoly) (hq : q ≠ 0) (x : L) (hx : x ≠ 0) :
    ((qfrReverseConjMonic q).map (algebraMap QfrFourField L)).eval ((x^2)⁻¹) = 0 ↔
      (q.map (algebraMap QfrFourField L)).eval x = 0 := by
  letI : CharP L 2 := charP_of_injective_algebraMap' QfrFourField 2
  letI : Invertible (x^2) := invertibleOfNonzero (pow_ne_zero _ hx)
  let m := algebraMap QfrFourField L
  let p := q.map (frobenius QfrFourField 2)
  have hp : p.reverse ≠ 0 := by
    intro hz
    exact hq ((Polynomial.map_eq_zero_iff (frobenius QfrFourField 2).injective).mp
      (Polynomial.reverse_eq_zero.mp hz))
  have hlead : m (p.reverse.leadingCoeff⁻¹) ≠ 0 :=
    fun h => (inv_ne_zero (leadingCoeff_ne_zero.mpr hp)) (m.injective (by simpa using h))
  have hsq : p.eval₂ m (x^2) = (q.eval₂ m x)^2 := by
    have h := hom_eval₂ q m (frobenius L 2) x
    rw [← RingHom.frobenius_comm] at h
    simpa [p, eval₂_map, frobenius_def] using h.symm
  change ((C (p.reverse.leadingCoeff⁻¹)*p.reverse).map m).eval ((x^2)⁻¹) = 0 ↔
    (q.map m).eval x = 0
  simp only [Polynomial.map_mul, map_C, eval_mul, eval_C, eval_map]
  rw [(mul_eq_zero_iff_left hlead), ← invOf_eq_inv, eval₂_reverse_eq_zero_iff, hsq,
    pow_eq_zero_iff (by decide : 2 ≠ 0)]


theorem qdpCyclotomicFactorizationAt {n : ℕ} {L : Type} [Field L] [Finite L]
    [Algebra QfrFourField L] {ξ : L} (hξ : IsPrimitiveRoot ξ n) (hn : Odd n)
    {q : QfrPoly} (hq : q ∣ X^n - C 1) (hm : q.Monic) (a : Fin n)
    (ha : ∀ j : Fin n, (q.map (algebraMap QfrFourField L)).eval (ξ^j.val)=0 ↔
      j ∈ qdpCyclotomicCoset a) :
    (q.map (algebraMap QfrFourField L)) = ∏ j ∈ qdpCyclotomicCoset a, (X - C (ξ^j.val)) := by
  classical
  letI : CharP L 2 := charP_of_injective_algebraMap' QfrFourField 2
  have hnpos : 0<n := by obtain ⟨k,hk⟩ := hn; omega
  let m := algebraMap QfrFourField L
  let p := q.map m
  let S := qdpCyclotomicCoset a
  have hpm : p.Monic := hm.map m
  have hdiv : p ∣ X^n-C (1:L) := by simpa [p,m] using map_dvd (Polynomial.mapRingHom m) hq
  have hsep : p.Separable :=
    (separable_X_pow_sub_C' 2 n 1 hn.not_two_dvd_nat one_ne_zero).of_dvd hdiv
  have hpow : Function.Injective (fun j : Fin n => ξ^j.val) := by
    intro i j h
    exact Fin.ext (hξ.pow_inj i.isLt j.isLt h)
  have hroots : p.roots = S.val.map (fun j : Fin n => ξ^j.val) := by
    apply (Multiset.Nodup.ext (Polynomial.nodup_roots hsep)
      ((Multiset.nodup_map_iff_of_injective hpow).2 S.nodup)).2
    intro x
    rw [mem_roots hpm.ne_zero, IsRoot.def,Multiset.mem_map]
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := qdpRootIsPower hξ hnpos hq hx
      exact ⟨j, (ha j).mp (hj.symm ▸ hx),hj⟩
    · rintro ⟨j,hj,rfl⟩
      exact (ha j).mpr hj
  have hsplit := qdpEveryFactorSplits hξ hnpos hq
  rw [hsplit.eq_prod_roots_of_monic hpm, hroots, Multiset.map_map]
  rfl

theorem qdpCyclotomicFactorization {n : ℕ} {L : Type} [Field L] [Finite L]
    [Algebra QfrFourField L] {ξ : L} (hξ : IsPrimitiveRoot ξ n) (hn : Odd n)
    {q : QfrPoly} (hq : q ∣ X^n - C 1) (hm : q.Monic) (hirr : Irreducible q) :
    ∃ a : Fin n, (q.map (algebraMap QfrFourField L)) =
      ∏ j ∈ qdpCyclotomicCoset a, (X - C (ξ^j.val)) := by
  have hnpos : 0<n := by obtain ⟨k,hk⟩ := hn; omega
  obtain ⟨a,ha⟩ := qdpRootsAreCyclotomicCoset hξ hnpos hq hm hirr
  exact ⟨a,qdpCyclotomicFactorizationAt hξ hn hq hm a ha⟩

def qdpNegTwo {n : ℕ} (hn : 0<n) (j : Fin n) : Fin n :=
  ⟨(n-(2*j.val)%n)%n, Nat.mod_lt _ hn⟩

theorem qdpNegTwoPower {n : ℕ} {L : Type} [Field L] {ξ : L}
    (hξ : IsPrimitiveRoot ξ n) (hn : 0<n) (j : Fin n) :
    ξ^(qdpNegTwo hn j).val = ((ξ^j.val)^2)⁻¹ := by
  let r := (2*j.val)%n
  have hr : r<n := Nat.mod_lt _ hn
  have h1 : ξ^(qdpNegTwo hn j).val = ξ^(n-r) :=
    (qdpRootPowerIff hξ hn _ _).mpr (Nat.mod_modEq _ _)
  have h2 : ξ^r = (ξ^j.val)^2 := by
    rw [← pow_mul, Nat.mul_comm]
    exact (qdpRootPowerIff hξ hn _ _).mpr (Nat.mod_modEq _ _)
  apply eq_inv_of_mul_eq_one_left
  rw [h1, ← h2, ← pow_add, Nat.sub_add_cancel hr.le, hξ.pow_eq_one]

theorem qdpDaggerRootSet {n : ℕ} {L : Type} [Field L] [Finite L]
    [Algebra QfrFourField L] {ξ : L} (hξ : IsPrimitiveRoot ξ n) (hn : Odd n)
    {q : QfrPoly} (hq : q ≠ 0) (a : Fin n)
    (hzero : ∀ j : Fin n, (q.map (algebraMap QfrFourField L)).eval (ξ^j.val) = 0 ↔
      j ∈ qdpCyclotomicCoset a) :
    ∀ (hnpos : 0<n) (k : Fin n),
      ((qfrReverseConjMonic q).map (algebraMap QfrFourField L)).eval (ξ^k.val) = 0 ↔
        k ∈ (qdpCyclotomicCoset a).image (qdpNegTwo hnpos) := by
  classical
  intro hnpos k
  have hi : Function.Injective (qdpNegTwo hnpos) := by
    intro i j h
    have hp := congrArg (fun z : Fin n => ξ^z.val) h
    rw [qdpNegTwoPower hξ, qdpNegTwoPower hξ, inv_inj, ← pow_mul, ← pow_mul,
      Nat.mul_comm i.val, Nat.mul_comm j.val, pow_mul, pow_mul] at hp
    apply Fin.ext
    exact (hξ.pow_of_coprime 2 hn.coprime_two_left).pow_inj i.isLt j.isLt hp
  obtain ⟨j,rfl⟩ := (Finite.injective_iff_surjective.mp hi) k
  rw [qdpNegTwoPower hξ, qdpDaggerRootIff q hq _ (pow_ne_zero _ (hξ.ne_zero hnpos.ne')),
    hzero, Finset.mem_image]
  exact ⟨fun hj => ⟨j,hj,rfl⟩, fun ⟨i,hi',he⟩ => hi he ▸ hi'⟩



noncomputable def qdpWordPolynomial {F : Type} [Field F] {n : ℕ}
    (w : Fin n → F) : Polynomial F := ∑ j, C (w j)*X^j.val

theorem qdpWordCoeff {F : Type} [Field F] {n : ℕ} (w : Fin n → F) (i : Fin n) :
    (qdpWordPolynomial w).coeff i.val = w i := by
  classical
  rw [qdpWordPolynomial,finsetSum_coeff,Finset.sum_eq_single i]
  · simp [C_mul_X_pow_eq_monomial]
  · intro j _ hj
    simpa [C_mul_X_pow_eq_monomial,coeff_monomial,
      show j.val≠i.val from fun h => hj (Fin.ext h)]
  · simp

theorem qdpWordDegree {F : Type} [Field F] {n : ℕ} (hn : 0<n) (w : Fin n → F) :
    (qdpWordPolynomial w).natDegree < n := by
  rw [qdpWordPolynomial]
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ ?_) (show n-1<n by omega)
  intro j hj
  by_cases h : w j = 0
  · simp [h]
  · rw [C_mul_X_pow_eq_monomial, natDegree_monomial_eq _ h]
    exact Nat.le_pred_of_lt j.isLt

theorem qdpPolynomialFromWord {F : Type} [Field F] {n : ℕ}
    (p : Polynomial F) (hp : p.natDegree<n) :
    qdpWordPolynomial (fun i : Fin n => p.coeff i.val) = p := by
  unfold qdpWordPolynomial
  exact (Fin.sum_univ_eq_sum_range (fun j : ℕ => C (p.coeff j)*X^j) n).trans
    (p.as_sum_range_C_mul_X_pow' hp).symm

theorem qdpDvdUnderRootInclusion {L : Type} [Field L] {g p : Polynomial L}
    (hG : g.Monic) (hsep : g.Separable) (hs : g.Splits)
    (h : ∀ x : L, g.eval x=0 → p.eval x=0) : g ∣ p := by
  by_cases hp : p=0
  · rw [hp]; exact dvd_zero _
  apply hs.dvd_of_roots_le_roots hG.ne_zero
  apply (Multiset.le_iff_subset (Polynomial.nodup_roots hsep)).2
  intro x hx
  exact (mem_roots hp).mpr (h x ((mem_roots hG.ne_zero).mp hx))

theorem qdpOrthogonalToExtension {n : ℕ} {L : Type} [Field L] [Algebra QfrFourField L]
    (g : QfrPoly) (hg : g.Monic) (u : Fin n → QfrFourField)
    (hu : u ∈ qfrBCHDual (qfrBCHPolynomialCode n g)) {p : Polynomial L}
    (hp : p.natDegree<n) (hd : g.map (algebraMap QfrFourField L) ∣ p) :
    ∑ i : Fin n, (algebraMap QfrFourField L (u i))^2 * p.coeff i.val = 0 := by
  let m := algebraMap QfrFourField L
  let Λ : Polynomial L →ₗ[L] L := ∑ i : Fin n, ((m (u i))^2) • Polynomial.lcoeff L i.val
  have hΛ (f : Polynomial L) : Λ f = ∑ i : Fin n, (m (u i))^2 * f.coeff i.val := by
    simp [Λ,LinearMap.sum_apply, smul_eq_mul]
  change (∑ i : Fin n, (m (u i))^2 * p.coeff i.val)=0
  rw [← hΛ]
  by_cases hz : p=0
  · simp [hz]
  obtain ⟨r,hr⟩ := hd
  have hrne : r≠0 := by intro h; simp [h] at hr; exact hz hr
  have hdeg : g.natDegree + r.natDegree < n := by
    rwa [hr,natDegree_mul (hg.map m).ne_zero hrne,natDegree_map] at hp
  have hbase (j : ℕ) (hj : j ≤ r.natDegree) : Λ ((g.map m)*X^j)=0 := by
    let w : Fin n → QfrFourField := fun i => (g*X^j).coeff i.val
    have hw' : qfrPolynomialWord w = g*X^j := by
      apply qdpPolynomialFromWord
      rw [natDegree_mul_X_pow _ hg.ne_zero]
      omega
    have hw : w ∈ qfrBCHPolynomialCode n g := by
      change g ∣ qfrPolynomialWord w
      rw [hw']
      exact dvd_mul_right _ _
    have orth := congrArg m (hu w hw)
    rw [map_sum,map_zero] at orth
    rw [hΛ, ← show (X^j : QfrPoly).map m = X^j by simp, ← Polynomial.map_mul]
    simpa only [w,map_mul,map_pow,coeff_map] using orth
  have hs := r.as_sum_range_C_mul_X_pow
  rw [hr, hs, Finset.mul_sum, map_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have hc : C (r.coeff j)*((g.map m)*X^j) = (g.map m)*(C (r.coeff j)*X^j) := by ring
  rw [← hc, ← smul_eq_C_mul, map_smul, hbase j (by simpa using hj), smul_zero]

theorem qdpBCHDualFromDisjointRoots {n : ℕ} {L : Type} [Field L] [Finite L]
    [Algebra QfrFourField L] {ξ : L} (hξ : IsPrimitiveRoot ξ n) (hn : Odd n)
    {g : QfrPoly} (hg : g.Monic) (hdiv : g ∣ X^n-C 1)
    (hdis : ∀ a : L, (g.map (algebraMap QfrFourField L)).eval a=0 →
      (g.map (algebraMap QfrFourField L)).eval ((a^2)⁻¹)≠0) :
    qfrBCHDual (qfrBCHPolynomialCode n g) ⊆ qfrBCHPolynomialCode n g := by
  classical
  let m := algebraMap QfrFourField L
  let G := g.map m
  letI : CharP L 2 := charP_of_injective_algebraMap' QfrFourField 2
  have hnpos : 0<n := by obtain ⟨k,hk⟩ := hn; omega
  have hG : G.Monic := hg.map m
  have hgd : G ∣ X^n-C (1:L) := by simpa [G,m] using map_dvd (Polynomial.mapRingHom m) hdiv
  have hsep : G.Separable :=
    (separable_X_pow_sub_C' 2 n 1 hn.not_two_dvd_nat one_ne_zero).of_dvd hgd
  have hs := qdpEveryFactorSplits hξ hnpos hdiv
  intro u hu
  change g ∣ qfrPolynomialWord u
  apply (map_dvd_map' m).mp
  apply qdpDvdUnderRootInclusion hG hsep hs
  intro a ha
  obtain ⟨ja,hja⟩ := qdpRootIsPower hξ hnpos hdiv ha
  have han : a^n=1 := by rw [← hja, ← pow_mul, Nat.mul_comm, pow_mul, hξ.pow_eq_one,one_pow]
  have hane : a ≠ 0 := by
    intro hz
    simp [hz,zero_pow hnpos.ne'] at han
  let p := qdpWordPolynomial (fun i : Fin n => (a^2)^i.val)
  have hpdeg := qdpWordDegree hnpos (fun i : Fin n => (a^2)^i.val)
  have hpd : G ∣ p := by
    apply qdpDvdUnderRootInclusion hG hsep hs
    intro b hb
    obtain ⟨jb,hjb⟩ := qdpRootIsPower hξ hnpos hdiv hb
    have hbn : b^n=1 := by rw [← hjb, ← pow_mul, Nat.mul_comm, pow_mul, hξ.pow_eq_one,one_pow]
    have hzn : (a^2*b)^n=1 := by rw [mul_pow, ← pow_mul, Nat.mul_comm 2, pow_mul,han,hbn]; norm_num
    have hzne : a^2*b≠1 := by
      intro hz
      have hz' : b=(a^2)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using hz)
      exact hdis a ha (hz' ▸ hb)
    have hsum := geom_sum_mul (a^2*b) n
    rw [hzn,sub_self] at hsum
    have hsum0 := (mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr hzne)
    simpa [p,qdpWordPolynomial,eval_finsetSum, ← mul_pow, ← Fin.sum_univ_eq_sum_range] using hsum0
  have horth := qdpOrthogonalToExtension g hg u hu hpdeg hpd
  conv at horth => enter [1,2,i]; rw [qdpWordCoeff]
  have hsq : (((qfrPolynomialWord u).map m).eval a)^2 =
      ∑ i : Fin n, (m (u i))^2*(a^2)^i.val := by
    rw [qdpBCHEvaluation, ← frobenius_def (R:=L) 2, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_mul,map_pow,frobenius_def]
    rfl
  exact (pow_eq_zero_iff (by decide : 2≠0)).mp (hsq.trans horth)


theorem qdpListMonic (l : List QfrPoly) (hm : ∀ p ∈ l, Monic p) : l.prod.Monic := by
  induction l with
  | nil => simp
  | cons p rest ih =>
    rw [List.prod_cons]
    exact (hm p (by simp)).mul (ih (fun q hq => hm q (by simp [hq])))

theorem qdpDaggerDegree (n : ℕ) (hn : 0<n) {κ : QfrFourField} (hκ : κ≠0) (q : QfrPoly) (hq : q ∣ X^n-C κ) :
    (qfrReverseConjMonic q).natDegree = q.natDegree := by
  have hq0 : q.coeff 0≠0 := by
    intro hz
    obtain ⟨a,ha⟩ := hq
    have hc := congrArg (fun p : QfrPoly => p.coeff 0) ha
    exact hκ (by simpa [mul_coeff_zero,hz,hn.ne',Ne.symm hn.ne'] using hc)
  let p := q.map (frobenius QfrFourField 2)
  have hp0 : p.coeff 0≠0 := by
    rw [show p = q.map (frobenius QfrFourField 2) from rfl,coeff_map]
    exact fun hh => hq0 ((frobenius QfrFourField 2).injective (by simpa using hh))
  have hpt : p.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hp0)
  have hpl : p.reverse.leadingCoeff ≠ 0 := by
    rw [reverse_leadingCoeff,trailingCoeff,hpt]; exact hp0
  change (C (p.reverse.leadingCoeff⁻¹)*p.reverse).natDegree=q.natDegree
  rw [natDegree_C_mul (inv_ne_zero hpl), reverse_natDegree,hpt,Nat.sub_zero,natDegree_map]

theorem qdpDaggerListDegree (n : ℕ) (hn : 0<n) {κ : QfrFourField} (hκ : κ≠0) (l : List QfrPoly)
    (hm : ∀ p ∈ l, Monic p ∧ Monic (qfrReverseConjMonic p) ∧ p ∣ X^n-C κ) :
    ((l.map qfrReverseConjMonic).prod).natDegree = l.prod.natDegree := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    have hx := hm x (by simp)
    have ht : ∀ p ∈ rest, Monic p ∧ Monic (qfrReverseConjMonic p) ∧ p ∣ X^n-C κ :=
      fun p hp => hm p (by simp [hp])
    have hlo := qdpListMonic rest (fun p hp => (ht p hp).1)
    have hld := qdpListMonic (rest.map qfrReverseConjMonic) (by
      intro a ha
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      exact (ht p hp).2.1)
    simp only [List.map_cons,List.prod_cons]
    rw [natDegree_mul hx.2.1.ne_zero hld.ne_zero, natDegree_mul hx.1.ne_zero hlo.ne_zero,
      ih ht, qdpDaggerDegree n hn hκ x hx.2.2]

theorem qdpPairProd (l : List QfrPoly) :
    (l.map (fun q => q*qfrReverseConjMonic q)).prod = l.prod * (l.map qfrReverseConjMonic).prod := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.prod_cons,ih]; ring

theorem qdpRootOfListProd {L : Type} [Field L] [Algebra QfrFourField L] (l : List QfrPoly) (a : L) :
    (l.prod.map (algebraMap QfrFourField L)).eval a=0 ↔
      ∃ p ∈ l, (p.map (algebraMap QfrFourField L)).eval a=0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.prod_cons,Polynomial.map_mul,eval_mul,mul_eq_zero,ih,List.mem_cons]
    aesop

theorem qdpBCHSelectedFactorsData {n : ℕ} (hn : 0<n)
    (κ : QfrFourField) (hκ : κ≠0) (L : Type) [Field L] [Algebra QfrFourField L]
    (ps qs : List QfrPoly) (partition : qfrDaggerFactors n κ ps qs)
    (chosen : List QfrPoly) (hsel : chosen.Sublist qs)
    (hno : ∀ q ∈ chosen, qfrReverseConjMonic q ∉ chosen) :
    let g := chosen.prod
    let m := algebraMap QfrFourField L
    g.Monic ∧ g ∣ X^n-C κ ∧ 2*g.natDegree ≤ n ∧
      (∀ a : L, (g.map m).eval a=0 → (g.map m).eval ((a^2)⁻¹)≠0) := by
  obtain ⟨hprod,_,hmem,_⟩ := partition
  let m := algebraMap QfrFourField L
  let g := chosen.prod
  have hFactors (q : QfrPoly) (hq : q ∈ qs) : q.Monic ∧ Irreducible q ∧
      (qfrReverseConjMonic q).Monic ∧ Irreducible (qfrReverseConjMonic q) := by
    have hf := hmem q (by simp [hq])
    have hfd := hmem (qfrReverseConjMonic q) (by
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨q,hq,rfl⟩)))
    exact ⟨hf.1,hf.2,hfd.1,hfd.2⟩
  have hg : Monic g := qdpListMonic chosen (fun p hp => (hFactors p (hsel.subset hp)).1)
  let gdag := (chosen.map qfrReverseConjMonic).prod
  have hgd : Monic gdag := qdpListMonic _ (by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact (hFactors q (hsel.subset hq)).2.2.1)
  have hpairDiv : g*gdag ∣ X^n-C κ := by
    rw [show g*gdag=(chosen.map fun q => q*qfrReverseConjMonic q).prod from (qdpPairProd chosen).symm,
      hprod]
    exact ((hsel.map _).prod_dvd_prod).trans (dvd_mul_left _ _)
  have hdiv : g ∣ X^n-C κ := (dvd_mul_right g gdag).trans hpairDiv
  have hdegree : gdag.natDegree=g.natDegree := by
    apply qdpDaggerListDegree n hn hκ
    intro q hq
    have hf := hFactors q (hsel.subset hq)
    exact ⟨hf.1,hf.2.2.1,(List.dvd_prod hq).trans hdiv⟩
  have hcast : 2*g.natDegree≤n := by
    have h := natDegree_le_of_dvd hpairDiv (X_pow_sub_C_ne_zero hn κ)
    rw [natDegree_mul hg.ne_zero hgd.ne_zero,natDegree_X_pow_sub_C,hdegree] at h
    omega
  have hdis : ∀ a : L, (g.map m).eval a=0 → (g.map m).eval ((a^2)⁻¹)≠0 := by
    intro a ha hb
    obtain ⟨u,hu,hur⟩ := (qdpRootOfListProd chosen a).mp ha
    obtain ⟨v,hv,hvr⟩ := (qdpRootOfListProd chosen ((a^2)⁻¹)).mp hb
    have ha0 : a≠0 := by
      intro hzero
      subst a
      obtain ⟨h,hh⟩ := hdiv
      have hc := congrArg ((evalRingHom (0:L)).comp (mapRingHom m)) hh
      have hm0 : m κ=0 := by simpa [m,ha,zero_pow hn.ne'] using hc
      exact hκ (m.injective (by simpa using hm0))
    have hud := (qdpDaggerRootIff u (hFactors u (hsel.subset hu)).1.ne_zero a ha0).mpr hur
    have hf := hFactors u (hsel.subset hu)
    have hf' := hFactors v (hsel.subset hv)
    have heq1 := minpoly.eq_of_irreducible_of_monic hf.2.2.2
      (show aeval ((a^2)⁻¹) (qfrReverseConjMonic u)=0 by simpa [aeval_def,eval_map] using hud)
      hf.2.2.1
    have heq2 := minpoly.eq_of_irreducible_of_monic hf'.2.1
      (show aeval ((a^2)⁻¹) v=0 by simpa [aeval_def,eval_map] using hvr) hf'.1
    exact hno u hu (heq1.trans heq2.symm ▸ hv)
  exact ⟨hg,hdiv,hcast,hdis⟩

theorem qdpCyclicBCHClassical {n d : ℕ} (hn : 0<n) (hodd : Odd n)
    (L : Type) [Field L] [Finite L] [Algebra QfrFourField L] (ξ : L)
    (hξ : IsPrimitiveRoot ξ n) (ps qs : List QfrPoly) (partition : qfrDaggerFactors n 1 ps qs)
    (chosen : List QfrPoly) (hsel : chosen.Sublist qs) (start step : ℕ)
    (hstep : step.Coprime n)
    (hprog : ∀ j : Fin (d-1),
      ∃ q ∈ chosen, (q.map (algebraMap QfrFourField L)).eval (ξ^(start+step*j.val))=0)
    (hno : ∀ q ∈ chosen, qfrReverseConjMonic q ∉ chosen) :
    let g := chosen.prod
    let B := qfrBCHPolynomialCode n g
    qfrBCHDual B ⊆ B ∧ (∀ w ∈ B, w ≠ 0 → d ≤ qfrPolyWordWeight w) ∧
      2*g.natDegree ≤ n := by
  obtain ⟨hg,hdiv,hcast,hdis⟩ := qdpBCHSelectedFactorsData hn 1 one_ne_zero L ps qs partition chosen hsel hno
  exact ⟨qdpBCHDualFromDisjointRoots hξ hodd hg hdiv hdis, fun w hw hne =>
    qdpBCHDistance n d hξ hn start step hstep chosen.prod
      (fun j => (qdpRootOfListProd chosen _).mpr (hprog j)) w hw hne, hcast⟩


def qdpBCHProgression {n : ℕ} (L : Type) [Field L] [Algebra QfrFourField L]
    (ξ : L) (d : ℕ) (chosen : List QfrPoly) : Prop :=
  ∃ s e : ℕ, e.Coprime n ∧ ∀ j : Fin (d-1),
    ∃ q ∈ chosen, (q.map (algebraMap QfrFourField L)).eval (ξ^(s+e*j.val))=0

def qdpBCHHasFactorRootSets {n : ℕ} (L : Type) [Field L] [Algebra QfrFourField L]
    (ξ : L) (hn : 0<n) (qs : List QfrPoly) : Prop :=
  ∀ q ∈ qs, ∃ a : Fin n,
    q.map (algebraMap QfrFourField L) = ∏ j ∈ qdpCyclotomicCoset a, (X-C (ξ^j.val)) ∧
    (∀ j : Fin n, (q.map (algebraMap QfrFourField L)).eval (ξ^j.val)=0 ↔
        j ∈ qdpCyclotomicCoset a) ∧
    (∀ j : Fin n, ((qfrReverseConjMonic q).map (algebraMap QfrFourField L)).eval (ξ^j.val)=0 ↔
        j ∈ (qdpCyclotomicCoset a).image (qdpNegTwo hn))

def qdpPrintedCyclicBCH : Prop :=
  ∀ (n : ℕ) (hn : 0<n), Odd n →
    ∀ (L : Type) [Field L] [Finite L] [Algebra QfrFourField L],
    ∀ ξ : L, IsPrimitiveRoot ξ n →
    ∀ ps qs : List QfrPoly, qfrDaggerFactors n 1 ps qs →
      qdpBCHHasFactorRootSets L ξ hn qs ∧
      ∀ (d : ℕ) (chosen : List QfrPoly), 0<d → chosen.Sublist qs →
        qdpBCHProgression (n:=n) L ξ d chosen →
        (∀ q ∈ chosen, qfrReverseConjMonic q ∉ chosen) →
        (∀ proper : List QfrPoly, proper.Sublist chosen → proper ≠ chosen →
          ¬ qdpBCHProgression (n:=n) L ξ d proper) →
        let g : QfrPoly := chosen.prod
        let B := qfrBCHPolynomialCode n g
        qfrBCHDual B ⊆ B ∧
        (∀ w ∈ B, w ≠ 0 → d ≤ qfrPolyWordWeight w) ∧
        2*g.natDegree ≤ n ∧ qfrRawQuantumCode n (2^(n-2*g.natDegree)) d


theorem qdpCubeOfNonzero (κ : QfrFourField) (hκ : κ≠0) : κ^3=1 := by
  letI : Fintype QfrFourField := Fintype.ofFinite QfrFourField
  have hF : Fintype.card QfrFourField = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact qdpFourCard
  simpa [hF] using FiniteField.pow_card_sub_one_eq_one κ hκ

theorem qdpConstaTwistRootIndices {n : ℕ} {L : Type} [Field L] [Algebra QfrFourField L]
    {ξ : L} (hξ : IsPrimitiveRoot ξ (3*n)) (hn : 0<n)
    {κ : QfrFourField} (hκ : κ≠0) (hκ1 : κ≠1) :
    ∃ a : Fin 3, a.val≠0 ∧
      ∀ x : L, x^n=algebraMap QfrFourField L κ ↔
        ∃ j : Fin n, x=ξ^(a.val+3*j.val) := by
  let m := algebraMap QfrFourField L
  have h3 : IsPrimitiveRoot (ξ^n) 3 := by
    have h := hξ.pow_of_dvd hn.ne' (show n∣3*n from dvd_mul_left _ _)
    rwa [Nat.mul_div_cancel _ hn] at h
  have hz : IsPrimitiveRoot (ξ^3) n := by
    have h := hξ.pow_of_dvd (by decide : 3≠0) (show 3∣3*n from dvd_mul_right _ _)
    rwa [Nat.mul_div_cancel_left _ (by decide : 0<3)] at h
  have hm : (m κ)^3=1 := by rw [← map_pow,qdpCubeOfNonzero κ hκ,map_one]
  obtain ⟨a,ha,heq⟩ := h3.eq_pow_of_pow_eq_one hm
  have hane : a≠0 := by
    intro h
    apply hκ1
    apply m.injective
    rw [h,pow_zero] at heq
    simpa using heq.symm
  refine ⟨⟨a,ha⟩,hane,?_⟩
  have hη : (ξ^a)^n=m κ := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,heq]
  have hη0 : ξ^a≠0 := pow_ne_zero _ (hξ.ne_zero (Nat.mul_ne_zero (by decide) hn.ne'))
  intro x
  constructor
  · intro hx
    have hxn : (x/ξ^a)^n=1 := by
      rw [div_pow,hη,hx, div_self (fun hh => hκ (m.injective (by simpa using hh)))]
    letI : NeZero n := ⟨hn.ne'⟩
    obtain ⟨j,hj,he⟩ := hz.eq_pow_of_pow_eq_one hxn
    refine ⟨⟨j,hj⟩,?_⟩
    change x=ξ^(a+3*j)
    rw [pow_add,pow_mul,he,mul_div_cancel₀ _ hη0]
  · rintro ⟨j,rfl⟩
    change (ξ^(a+3*j.val))^n=m κ
    rw [pow_add,pow_mul,mul_pow,hη,← pow_mul,Nat.mul_comm j.val n,pow_mul,hz.pow_eq_one,one_pow,mul_one]

theorem qdpConstaDividesCyclic {n : ℕ} (κ : QfrFourField) (hκ : κ≠0) :
    X^n-C κ ∣ X^(3*n)-C (1:QfrFourField) := by
  refine ⟨(X^n)^2+C κ*X^n+(C κ)^2,?_⟩
  have hκ3 : (C κ : QfrPoly)^3 = C 1 := by rw [← C_pow,qdpCubeOfNonzero κ hκ]
  rw [pow_mul']
  linear_combination hκ3

def qdpBCHConstaProgression {n : ℕ} (L : Type) [Field L] [Algebra QfrFourField L]
    (ξ : L) (d a : ℕ) (chosen : List QfrPoly) : Prop :=
  ∃ s e : ℕ, e.Coprime n ∧ ∀ j : Fin (d-1),
    ∃ q ∈ chosen, (q.map (algebraMap QfrFourField L)).eval (ξ^(a+3*(s+e*j.val)))=0

noncomputable def qdpConstacyclicShift {n : ℕ} (κ : QfrFourField) (hn : 0<n)
    (w : Fin n → QfrFourField) (i : Fin n) : QfrFourField :=
  if h : i.val=0 then κ*w ⟨n-1,by omega⟩ else w ⟨i.val-1,by omega⟩

def qdpPrintedConstacyclicBCH : Prop :=
  ∀ (n : ℕ) (hn : 0<n), Odd n →
    ∀ κ : QfrFourField, κ≠0 → κ≠1 →
    ∀ (L : Type) [Field L] [Finite L] [Algebra QfrFourField L],
    ∀ ξ : L, IsPrimitiveRoot ξ (3*n) →
      ∃ a : Fin 3, a.val≠0 ∧
      (∀ x : L, x^n=algebraMap QfrFourField L κ ↔ ∃ j : Fin n, x=ξ^(a.val+3*j.val)) ∧
      ∀ ps qs : List QfrPoly, qfrDaggerFactors n κ ps qs →
      qdpBCHHasFactorRootSets L ξ (show 0<3*n by omega) qs ∧
      ∀ (d : ℕ) (chosen : List QfrPoly), 0<d → chosen.Sublist qs →
        qdpBCHConstaProgression (n:=n) L ξ d a.val chosen →
        (∀ q ∈ chosen, qfrReverseConjMonic q ∉ chosen) →
        (∀ proper : List QfrPoly, proper.Sublist chosen → proper ≠ chosen →
          ¬ qdpBCHConstaProgression (n:=n) L ξ d a.val proper) →
        let g : QfrPoly := chosen.prod
        let B := qfrBCHPolynomialCode n g
        (∀ w ∈ B, qdpConstacyclicShift κ hn w ∈ B) ∧ qfrBCHDual B ⊆ B ∧
        (∀ w ∈ B, w ≠ 0 → d ≤ qfrPolyWordWeight w) ∧
        2*g.natDegree ≤ n ∧ qfrRawQuantumCode n (2^(n-2*g.natDegree)) d


theorem qdpNontrivialOmegaExists : ∃ ω : QfrFourField, ω≠0 ∧ ω≠1 := by
  classical
  letI : Fintype QfrFourField := Fintype.ofFinite QfrFourField
  by_contra hnone
  push Not at hnone
  have hh : (Finset.univ : Finset QfrFourField) ⊆ {0,1} := by
    intro x _
    by_cases hx : x=0
    · simp [hx]
    · simp [hnone x hx]
  have hcard := Finset.card_le_card hh
  rw [Finset.card_univ,← Nat.card_eq_fintype_card,qdpFourCard] at hcard
  have hle : ({0,1}:Finset QfrFourField).card≤2 := by simp
  omega

theorem qdpOmegaSquare (ω : QfrFourField) (hω : ω≠0) (hω1 : ω≠1) :
    ω^2=ω+1 := by
  have hp := qdpCubeOfNonzero ω hω
  have hmul : (ω-1)*(ω^2+ω+1)=0 := by linear_combination hp
  have he := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hω1)
  have ht : (2:QfrFourField)=0 := CharP.cast_eq_zero QfrFourField 2
  calc
    ω^2 = -(ω+1) := by linear_combination he
    _ = ω+1 := by apply neg_eq_iff_add_eq_zero.mpr; rw [← two_mul,ht,zero_mul]

noncomputable def qdpSymbolMap (ω : QfrFourField) : (GqBit × GqBit) →ₗ[GqBit] QfrFourField where
  toFun x := algebraMap GqBit QfrFourField x.1 + algebraMap GqBit QfrFourField x.2*ω
  map_add' a b := by simp only [Prod.fst_add,Prod.snd_add,map_add]; ring
  map_smul' t x := by
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [Algebra.smul_def]
    simp only [map_mul]
    ring

theorem qdpSymbolMapInjective (ω : QfrFourField) (hω : ω≠0) (hω1 : ω≠1) :
    Function.Injective (qdpSymbolMap ω) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  intro u hu
  obtain ⟨a,b⟩ := u
  change algebraMap GqBit QfrFourField a + algebraMap GqBit QfrFourField b*ω=0 at hu
  have bits (x : GqBit) : x=0 ∨ x=1 := by decide +revert
  have hs : (1:QfrFourField)+ω≠0 := by
    intro hh
    apply hω1
    have ht : (2:QfrFourField)=0 := CharP.cast_eq_zero QfrFourField 2
    linear_combination hh-ht
  rcases bits a with rfl|rfl <;> rcases bits b with rfl|rfl <;> simp [hω,hs] at hu ⊢

noncomputable def qdpSymbolEquiv (ω : QfrFourField) (hω : ω≠0) (hω1 : ω≠1) :
    (GqBit × GqBit) ≃ₗ[GqBit] QfrFourField :=
  LinearEquiv.ofBijective (qdpSymbolMap ω) (by
    classical
    letI : Fintype QfrFourField := Fintype.ofFinite QfrFourField
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨qdpSymbolMapInjective ω hω hω1,?_⟩
    rw [← Nat.card_eq_fintype_card (α:=QfrFourField),qdpFourCard,Fintype.card_prod,ZMod.card]
)

theorem qdpSymbolMapMul (ω : QfrFourField) (hω : ω≠0) (hω1 : ω≠1)
    (u v : GqBit × GqBit) :
    qdpSymbolMap ω (gqMul u v) = (qdpSymbolMap ω u)*(qdpSymbolMap ω v) := by
  let m := algebraMap GqBit QfrFourField
  change m (u.1*v.1+u.2*v.2) + m (u.1*v.2+u.2*v.1+u.2*v.2)*ω =
    (m u.1+m u.2*ω)*(m v.1+m v.2*ω)
  simp only [map_add,map_mul]
  linear_combination -(m u.2*m v.2)*qdpOmegaSquare ω hω hω1

theorem qdpSymbolMapInvol (ω : QfrFourField) (hω : ω≠0) (hω1 : ω≠1)
    (u : GqBit × GqBit) :
    qdpSymbolMap ω (gqConj u) = (qdpSymbolMap ω u)^2 := by
  rw [(qcoreProveField.2.2.1 u).1, qdpSymbolMapMul ω hω hω1, pow_two]

theorem qdpSymbolMapTrace (ω : QfrFourField) (hω : ω≠0) (hω1 : ω≠1)
    (u : GqBit × GqBit) :
    algebraMap GqBit QfrFourField (gqTr u) = qdpSymbolMap ω u + (qdpSymbolMap ω u)^2 := by
  rw [← qdpSymbolMapInvol ω hω hω1, ← map_add, (qcoreProveField.2.2.1 u).2]
  simp [qdpSymbolMap]

noncomputable def qdpWordSymbolEquiv (ω : QfrFourField) (hω : ω≠0) (hω1 : ω≠1) (n : ℕ) :
    GqWord n ≃ₗ[GqBit] (Fin n → QfrFourField) :=
  LinearEquiv.piCongrRight fun _ => qdpSymbolEquiv ω hω hω1

theorem qdpWordSymbolWeight (ω : QfrFourField) (hω : ω≠0) (hω1 : ω≠1) {n : ℕ}
    (u : GqWord n) :
    qfrPolyWordWeight (qdpWordSymbolEquiv ω hω hω1 n u) = gqFieldWeight u := by
  classical
  unfold qfrPolyWordWeight gqFieldWeight
  congr 1
  apply Finset.filter_congr
  intro i _
  change qdpSymbolEquiv ω hω hω1 (u i) ≠ 0 ↔ u i ≠ 0
  constructor
  · intro h hz
    exact h (by rw [hz,map_zero])
  · intro h hz
    apply h
    apply (qdpSymbolEquiv ω hω hω1).injective
    rwa [map_zero]


noncomputable def qdpTrace4 (x : QfrFourField) : QfrFourField := x+x^2

theorem qdpTrace4MapSum {α : Type} (s : Finset α) (f : α → QfrFourField) :
    qdpTrace4 (∑ i ∈ s, f i) = ∑ i ∈ s, qdpTrace4 (f i) := by
  simp only [qdpTrace4, Finset.sum_add_distrib, ← frobenius_def (R:=QfrFourField) 2, map_sum]

theorem qdpTrace4Separates (ω : QfrFourField) (hω : ω≠0) (hω1 : ω≠1) (z : QfrFourField)
    (ht : qdpTrace4 z=0) (hs : qdpTrace4 (ω*z)=0) : z=0 := by
  obtain ⟨u,hu⟩ := (qdpSymbolEquiv ω hω hω1).surjective z
  change qdpSymbolMap ω u=z at hu
  let m := algebraMap GqBit QfrFourField
  have h0 : u.2=0 := by
    apply m.injective
    rw [map_zero,← ht,← hu,qdpTrace4]
    exact qdpSymbolMapTrace ω hω hω1 u
  have h1 : u.1+u.2=0 := by
    apply m.injective
    rw [map_zero, ← hs, ← hu]
    have hw : qdpSymbolMap ω gqOmega=ω := by simp [gqOmega,qdpSymbolMap]
    have hmω : qdpSymbolMap ω (gqMul gqOmega u) = ω*qdpSymbolMap ω u := by
      rw [qdpSymbolMapMul ω hω hω1,hw]
    rw [← hmω]
    simpa [gqTr,gqMul,gqOmega,qdpTrace4,m] using
      qdpSymbolMapTrace ω hω hω1 (gqMul gqOmega u)
  rw [h0,add_zero] at h1
  simpa [← hu, qdpSymbolMap,h0,h1]

theorem qdpBitTraceInnerSymm {n : ℕ} (u v : GqWord n) :
    gqTraceInner u v = gqTraceInner v u := by
  rw [← gqPhiRightInverse u, ← gqPhiRightInverse v]
  change (∑ i, gqTr (gqMul (gqPhi (gqPhiInverse u) i) (gqConj (gqPhi (gqPhiInverse v) i)))) =
    ∑ i, gqTr (gqMul (gqPhi (gqPhiInverse v) i) (gqConj (gqPhi (gqPhiInverse u) i)))
  rw [← gqPhiPair, ← gqPhiPair]
  exact add_comm _ _

theorem qdpCompareTraceInners (ω : QfrFourField) (hω : ω≠0) (hω1 : ω≠1) {n : ℕ}
    (u v : GqWord n) :
    algebraMap GqBit QfrFourField (gqTraceInner v u) =
      qdpTrace4 (∑ i, (qdpWordSymbolEquiv ω hω hω1 n u i)^2 * qdpWordSymbolEquiv ω hω hω1 n v i) := by
  let E := qdpWordSymbolEquiv ω hω hω1 n
  rw [qdpTrace4MapSum, gqTraceInner, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [qdpSymbolMapTrace ω hω hω1, qdpSymbolMapMul ω hω hω1, qdpSymbolMapInvol ω hω hω1]
  change qdpTrace4 (qdpSymbolMap ω (v i) * (qdpSymbolMap ω (u i))^2) =
    qdpTrace4 ((qdpSymbolMap ω (u i))^2 * qdpSymbolMap ω (v i))
  rw [mul_comm]

noncomputable def qdpBitsOfSubspace (ω : QfrFourField) (hω : ω≠0) (hω1 : ω≠1)
    {n : ℕ} (C : Submodule QfrFourField (Fin n → QfrFourField)) : Submodule GqBit (GqWord n) :=
  (C.restrictScalars GqBit).comap (qdpWordSymbolEquiv ω hω hω1 n).toLinearMap

theorem qdpTraceDualIff (ω : QfrFourField) (hω : ω≠0) (hω1 : ω≠1) {n : ℕ}
    (C : Submodule QfrFourField (Fin n → QfrFourField)) (u : GqWord n) :
    gqFieldDualMem (qdpBitsOfSubspace ω hω hω1 C) u ↔
      qdpWordSymbolEquiv ω hω hω1 n u ∈ qfrBCHDual (C : Set (Fin n → QfrFourField)) := by
  let E := qdpWordSymbolEquiv ω hω hω1 n
  let m := algebraMap GqBit QfrFourField
  constructor
  · intro h w hw
    obtain ⟨v,hv⟩ := E.surjective w
    obtain ⟨v',hv'⟩ := E.surjective (ω • w)
    have h0 := h v (show E v∈C by rwa [hv])
    have h1 := h v' (show E v'∈C by rw [hv']; exact C.smul_mem ω hw)
    rw [qdpBitTraceInnerSymm u v] at h0
    rw [qdpBitTraceInnerSymm u v'] at h1
    have ht := qdpCompareTraceInners ω hω hω1 u v
    have hs := qdpCompareTraceInners ω hω hω1 u v'
    change m (gqTraceInner v u) = qdpTrace4 (∑ i, (E u i)^2*E v i) at ht
    change m (gqTraceInner v' u) = qdpTrace4 (∑ i, (E u i)^2*E v' i) at hs
    rw [h0,hv,map_zero] at ht
    rw [h1,hv',map_zero] at hs
    apply qdpTrace4Separates ω hω hω1 _ ht.symm
    rw [Finset.mul_sum]
    convert hs.symm using 2
    apply Finset.sum_congr rfl
    intro i _
    change ω*((E u i)^2*w i) = (E u i)^2*(ω*w i)
    ring
  · intro h v hv
    rw [qdpBitTraceInnerSymm u v]
    apply m.injective
    rw [map_zero, qdpCompareTraceInners ω hω hω1, h (E v) hv]
    simp [qdpTrace4]


noncomputable def qdpWordPolyLinear (n : ℕ) : (Fin n → QfrFourField) →ₗ[QfrFourField] QfrPoly :=
  ∑ i : Fin n, (LinearMap.proj i : (Fin n → QfrFourField) →ₗ[QfrFourField] QfrFourField).smulRight (X^i.val)

theorem qdpWordPolyLinearApply {n : ℕ} (w : Fin n → QfrFourField) :
    qdpWordPolyLinear n w = qfrPolynomialWord w := by
  simp [qdpWordPolyLinear,qfrPolynomialWord,LinearMap.sum_apply,Polynomial.smul_eq_C_mul]

noncomputable def qdpBCHLinearCode (n : ℕ) (g : QfrPoly) :
    Submodule QfrFourField (Fin n → QfrFourField) :=
  ((Ideal.span ({g}:Set QfrPoly)).restrictScalars QfrFourField).comap (qdpWordPolyLinear n)

theorem qdpBCHLinearMem {n : ℕ} (g : QfrPoly) (w : Fin n → QfrFourField) :
    w ∈ qdpBCHLinearCode n g ↔ w ∈ qfrBCHPolynomialCode n g := by
  change qdpWordPolyLinear n w ∈ Ideal.span ({g}:Set QfrPoly) ↔ g ∣ qfrPolynomialWord w
  rw [Ideal.mem_span_singleton,qdpWordPolyLinearApply]

noncomputable def qdpBCHCoefficients (n : ℕ) (g : QfrPoly) (hn : 0<n)
    (hg : g≠0) :
    (Fin (n-g.natDegree) → QfrFourField) ≃ qdpBCHLinearCode n g := by
  classical
  let k := n-g.natDegree
  let P (w : Fin k → QfrFourField) : QfrPoly := g*qdpWordPolynomial w
  have hdeg (w : Fin k → QfrFourField) : (P w).natDegree<n := by
    by_cases hk : 0<k
    · by_cases hq : qdpWordPolynomial w=0
      · simpa [P,hq] using hn
      · have hw := qdpWordDegree hk w
        rw [show P w=g*qdpWordPolynomial w from rfl,natDegree_mul hg hq]
        dsimp [k] at hk hw
        omega
    · have hk0 : k=0 := by omega
      haveI : IsEmpty (Fin k) := by rw [hk0]; infer_instance
      simp [P,qdpWordPolynomial,Finset.univ_eq_empty,hn]
  let toWord (w : Fin k → QfrFourField) : qdpBCHLinearCode n g :=
    ⟨fun i => (P w).coeff i.val, (qdpBCHLinearMem g _).mpr (by
      change g ∣ qdpWordPolynomial (fun i : Fin n => (P w).coeff i.val)
      rw [qdpPolynomialFromWord (P w) (hdeg w)]
      exact dvd_mul_right _ _)⟩
  apply Equiv.ofBijective toWord
  constructor
  · intro v w he
    have hh := congrArg (fun u : qdpBCHLinearCode n g => qdpWordPolynomial u.val) he
    change qdpWordPolynomial (fun i : Fin n => (P v).coeff i.val) =
      qdpWordPolynomial (fun i : Fin n => (P w).coeff i.val) at hh
    rw [qdpPolynomialFromWord (P v) (hdeg v),qdpPolynomialFromWord (P w) (hdeg w)] at hh
    have h := mul_left_cancel₀ hg hh
    funext i
    simpa only [qdpWordCoeff] using congrArg (fun p : QfrPoly => p.coeff i.val) h
  · intro w
    obtain ⟨r,hr⟩ := (qdpBCHLinearMem g w.val).mp w.property
    by_cases hr0 : r=0
    · refine ⟨0,Subtype.ext ?_⟩
      funext i
      have h := congrArg (fun p : QfrPoly => p.coeff i.val) hr
      change (qdpWordPolynomial w.val).coeff i.val = (g*r).coeff i.val at h
      rw [qdpWordCoeff,hr0,mul_zero,coeff_zero] at h
      change (g*qdpWordPolynomial (0 : Fin k → QfrFourField)).coeff i.val = w.val i
      simp [qdpWordPolynomial,h]
    · have hd := qdpWordDegree hn w.val
      change (qfrPolynomialWord w.val).natDegree<n at hd
      rw [hr,natDegree_mul hg hr0] at hd
      have hkr : r.natDegree<k := by dsimp [k]; omega
      refine ⟨fun i => r.coeff i.val,Subtype.ext ?_⟩
      funext i
      have h := congrArg (fun p : QfrPoly => p.coeff i.val) hr
      change (qdpWordPolynomial w.val).coeff i.val = (g*r).coeff i.val at h
      rw [qdpWordCoeff] at h
      change (g*qdpWordPolynomial (fun i : Fin k => r.coeff i.val)).coeff i.val = w.val i
      rwa [qdpPolynomialFromWord r hkr, eq_comm]

theorem qdpBCHCardinal (n : ℕ) (g : QfrPoly) (hn : 0<n) (hg : g≠0) :
    Nat.card (qdpBCHLinearCode n g) = 2^(2*(n-g.natDegree)) := by
  rw [← Nat.card_congr (qdpBCHCoefficients n g hn hg), Nat.card_fun, Nat.card_fin, qdpFourCard,
    pow_mul]
  rfl


noncomputable def qdpPauliWordEquiv (ω : QfrFourField) (hω : ω≠0) (hω1 : ω≠1) (n : ℕ) :
    GqError n ≃ₗ[GqBit] (Fin n → QfrFourField) :=
  (LinearEquiv.ofBijective (gqLinearPhi n)
    ⟨(Function.LeftInverse.injective gqPhiLeftInverse),fun w => ⟨gqPhiInverse w,gqPhiRightInverse w⟩⟩).trans
    (qdpWordSymbolEquiv ω hω hω1 n)

theorem qdpPauliWordWeight (ω : QfrFourField) (hω : ω≠0) (hω1 : ω≠1) {n : ℕ} (r : GqError n) :
    qfrPolyWordWeight (qdpPauliWordEquiv ω hω hω1 n r) = gqWeight r := by
  change qfrPolyWordWeight (qdpWordSymbolEquiv ω hω hω1 n (gqPhi r)) = gqWeight r
  rw [qdpWordSymbolWeight, gqPhiWeight]

theorem qdpBCHStabilizer (n d : ℕ) (hn : 0<n) (g : QfrPoly) (hg : g≠0)
    (hgn : 2*g.natDegree≤n)
    (hcont : qfrBCHDual (qfrBCHPolynomialCode n g) ⊆ qfrBCHPolynomialCode n g)
    (hdist : ∀ w ∈ qfrBCHPolynomialCode n g, w≠0 → d≤qfrPolyWordWeight w) :
    ∃ S : Submodule GqBit (GqError n), Module.finrank GqBit S=2*g.natDegree ∧ gqIsotropic S ∧
      ∀ r : GqError n, gqDualMem S r → r≠0 → d≤gqWeight r := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨ω,hω,hω1⟩ := qdpNontrivialOmegaExists
  let E := qdpPauliWordEquiv ω hω hω1 n
  let C := qdpBCHLinearCode n g
  let T : Submodule GqBit (GqError n) := (C.restrictScalars GqBit).comap E.toLinearMap
  let B := qgSympForm n
  let S := B.orthogonal T
  have hmem (u : GqError n) : u ∈ S ↔ gqDualMem T u := by
    change (∀ v ∈ T, gqSymp v u=0) ↔ ∀ v ∈ T, gqSymp u v=0
    exact ⟨fun h v hv => (add_comm _ _).trans (h v hv), fun h v hv => (add_comm _ _).trans (h v hv)⟩
  have hPhi (u : GqError n) :
      gqDualMem T u ↔ gqFieldDualMem (qdpBitsOfSubspace ω hω hω1 C) (gqPhi u) := by
    constructor
    · intro h v hv
      let r := gqPhiInverse v
      have hr : r∈T := by
        change qdpWordSymbolEquiv ω hω hω1 n (gqPhi r)∈C
        change qdpWordSymbolEquiv ω hω hω1 n v∈C at hv
        rwa [show gqPhi r=v from gqPhiRightInverse v]
      have hh := h r hr
      rwa [gqPhiPair,show gqPhi r=v from gqPhiRightInverse v] at hh
    · intro h r hr
      rw [gqPhiPair]
      exact h (gqPhi r) hr
  have hst (u : GqError n) : u∈S → u∈T := by
    intro hu
    have hx := (qdpTraceDualIff ω hω hω1 C (gqPhi u)).mp ((hPhi u).mp ((hmem u).mp hu))
    change E u∈C
    apply (qdpBCHLinearMem g _).mpr
    apply hcont
    intro w hw
    exact hx w ((qdpBCHLinearMem g w).mpr hw)
  have heq : B.orthogonal S=T :=
    LinearMap.BilinForm.orthogonal_orthogonal (qgSympFormNondegenerate n) (qgSympFormSymm n).isRefl T
  have hef : T ≃ C := Equiv.subtypeEquiv E.toEquiv (fun _ => Iff.rfl)
  have hct : Nat.card T = 2^(2*(n-g.natDegree)) :=
    (Nat.card_congr hef).trans (qdpBCHCardinal n g hn hg)
  rw [Module.natCard_eq_pow_finrank (K:=GqBit), Nat.card_zmod] at hct
  have ht : Module.finrank GqBit T=2*(n-g.natDegree) := (Nat.pow_right_injective (by decide : 1<2)) hct
  have hspace : Module.finrank GqBit (GqError n)=2*n := by simp [Module.finrank_prod]; omega
  have hs : Module.finrank GqBit S=2*g.natDegree := by
    change Module.finrank GqBit (B.orthogonal T)=2*g.natDegree
    rw [LinearMap.BilinForm.finrank_orthogonal (qgSympFormNondegenerate n), hspace, ht]
    omega
  refine ⟨S,hs,?_,?_⟩
  · intro u hu v hv
    exact (hmem u).mp hu v (hst v hv)
  · intro r hr hnr
    have hr' : r∈B.orthogonal S := by
      intro t ht'
      exact (add_comm _ _).trans (hr t ht')
    have hm : r∈T := by rwa [heq] at hr'
    have hb : E r∈qfrBCHPolynomialCode n g := (qdpBCHLinearMem g _).mp hm
    exact qdpPauliWordWeight ω hω hω1 r ▸ hdist _ hb (fun h => hnr (E.injective (by simpa using h)))

def qdpPureBasisExistence : Prop :=
  ∀ n k : ℕ, ∀ S : Submodule GqBit (GqError n), k≤n → Module.finrank GqBit S=n-k → gqIsotropic S →
    ∃ (χ : Fin 4 × GqError n → ℂ) (basis : Fin (2^k) → GqVector n),
      gqCharacter S χ ∧ gqOrthBasis basis ∧ ∀ i, gqEigenspace S χ (basis i)

theorem qdpPhysicalBCHOfPureBasisExistence (hexists : qdpPureBasisExistence)
    (n d : ℕ) (hn : 0<n) (hd : 0<d) (g : QfrPoly) (hg : g≠0) (hgn : 2*g.natDegree≤n)
    (hcont : qfrBCHDual (qfrBCHPolynomialCode n g) ⊆ qfrBCHPolynomialCode n g)
    (hdist : ∀ w ∈ qfrBCHPolynomialCode n g, w≠0 → d≤qfrPolyWordWeight w) :
    qfrRawQuantumCode n (2^(n-2*g.natDegree)) d := by
  obtain ⟨S,hS,his,hnorm⟩ := qdpBCHStabilizer n d hn g hg hgn hcont hdist
  let k := n-2*g.natDegree
  have hk : k≤n := Nat.sub_le _ _
  have hrank : Module.finrank GqBit S=n-k := by rw [hS]; dsimp [k]; omega
  obtain ⟨χ,B,hχ,hB,heig⟩ := hexists n k S hk hrank his
  refine ⟨by positivity,hd,B,hB,?_⟩
  intro r hr hr'
  have hne : r≠0 := by intro hz; subst hz; simp [gqWeight] at hr
  have hout : ¬ gqDualMem S r := fun hh => (not_le_of_gt hr') (hnorm r hh hne)
  refine ⟨0,fun _ => rfl, ?_⟩
  intro i j
  have hi : gqInner (B i) (B i)=1 := by simpa using hB i i
  have hzero := qgPauliOffDiagonalSpace hout hi (heig i) (heig j)
  simp [hzero]


theorem qdpPairedBCHRootSets {n N : ℕ} (hN : 0<N) (hNodd : Odd N)
    (κ : QfrFourField) (L : Type) [Field L] [Finite L] [Algebra QfrFourField L]
    (ξ : L) (hξ : IsPrimitiveRoot ξ N) (ps qs : List QfrPoly) (pp : qfrDaggerFactors n κ ps qs)
    (hdiv : X^n-C κ ∣ X^N-C 1) :
    qdpBCHHasFactorRootSets L ξ hN qs := by
  obtain ⟨hprod,_,hmono,_⟩ := pp
  intro q hq
  have hqdiv : q ∣ X^N-C 1 := calc
    q ∣ q*qfrReverseConjMonic q := dvd_mul_right _ _
    _ ∣ (qs.map (fun q => q*qfrReverseConjMonic q)).prod := List.dvd_prod (List.mem_map.mpr ⟨q,hq,rfl⟩)
    _ ∣ X^n-C κ := by rw [hprod]; exact dvd_mul_left _ _
    _ ∣ X^N-C 1 := hdiv
  obtain ⟨hm,hi⟩ := hmono q (by simp [hq])
  obtain ⟨a,ha⟩ := qdpRootsAreCyclotomicCoset hξ hN hqdiv hm hi
  exact ⟨a,qdpCyclotomicFactorizationAt hξ hNodd hqdiv hm a ha,ha,qdpDaggerRootSet hξ hNodd hm.ne_zero a ha hN⟩

theorem qdpCyclicBCHOfPureBasisExistence (hexists : qdpPureBasisExistence) : qdpPrintedCyclicBCH := by
  intro n hn hodd L _ _ _ ξ hξ ps qs hps
  refine ⟨qdpPairedBCHRootSets hn hodd 1 L ξ hξ ps qs hps (dvd_rfl),?_⟩
  intro d chosen hd hsel hprogress hdis _
  obtain ⟨s,e,he,hprog⟩ := hprogress
  obtain ⟨hcont,hdist,hgdeg⟩ := qdpCyclicBCHClassical hn hodd L ξ hξ ps qs hps chosen hsel s e he hprog hdis
  have hmonic : chosen.prod.Monic := qdpListMonic chosen (by
    intro q hq
    exact (hps.2.2.1 q (by simp [hsel.subset hq])).1)
  exact ⟨hcont,hdist,hgdeg,qdpPhysicalBCHOfPureBasisExistence hexists n d hn hd _ hmonic.ne_zero hgdeg hcont hdist⟩


theorem qdpProvePureBasisExistence : qdpPureBasisExistence := by
  classical
  intro n k S hk hrank his
  obtain ⟨χ,v,hv,hχ,heig⟩ := qdpCharacterExists S his
  obtain ⟨B,hB,hspan⟩ := qgBasisOfCharacter S hk hrank hχ
  refine ⟨χ,B,hχ,hB,fun i => (hspan (B i)).mpr ⟨fun j => if j=i then 1 else 0,?_⟩⟩
  intro a
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem qdpProvePrintedCyclicBCH : qdpPrintedCyclicBCH :=
  qdpCyclicBCHOfPureBasisExistence qdpProvePureBasisExistence

theorem qdpBCHDualFromConstaRoots {n : ℕ} {L : Type} [Field L] [Finite L]
    [Algebra QfrFourField L] {ξ : L} (hξ : IsPrimitiveRoot ξ (3*n)) (hn : Odd n)
    {κ : QfrFourField} (hκ : κ≠0) {g : QfrPoly} (hg : g.Monic) (hdiv : g ∣ X^n-C κ)
    (hdis : ∀ a : L, (g.map (algebraMap QfrFourField L)).eval a=0 →
      (g.map (algebraMap QfrFourField L)).eval ((a^2)⁻¹)≠0) :
    qfrBCHDual (qfrBCHPolynomialCode n g) ⊆ qfrBCHPolynomialCode n g := by
  classical
  let m := algebraMap QfrFourField L
  let G := g.map m
  letI : CharP L 2 := charP_of_injective_algebraMap' QfrFourField 2
  have hnpos : 0<n := by obtain ⟨k,hk⟩ := hn; omega
  have hG : G.Monic := hg.map m
  have hgd : G ∣ X^n-C (m κ) := by simpa [G,m] using map_dvd (Polynomial.mapRingHom m) hdiv
  have hκL : m κ≠0 := fun h => hκ (m.injective (by simpa using h))
  have hsep : G.Separable :=
    (separable_X_pow_sub_C' 2 n (m κ) hn.not_two_dvd_nat hκL).of_dvd hgd
  have hs := qdpEveryFactorSplits hξ (by omega : 0<3*n) (hdiv.trans (qdpConstaDividesCyclic κ hκ))
  have rootN (a : L) (ha : G.eval a=0) : a^n=m κ := by
    obtain ⟨t,ht⟩ := hgd
    have hev := congrArg (evalRingHom a) ht
    exact sub_eq_zero.mp (by simpa [ha] using hev)
  intro u hu
  change g ∣ qfrPolynomialWord u
  apply (map_dvd_map' m).mp
  apply qdpDvdUnderRootInclusion hG hsep hs
  intro a ha
  have han := rootN a ha
  let p := qdpWordPolynomial (fun i : Fin n => (a^2)^i.val)
  have hpdeg := qdpWordDegree hnpos (fun i : Fin n => (a^2)^i.val)
  have hpd : G ∣ p := by
    apply qdpDvdUnderRootInclusion hG hsep hs
    intro b hb
    have hbn := rootN b hb
    have hzn : (a^2*b)^n=1 := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm 2, pow_mul,han,hbn, ← pow_succ, ← map_pow,
        qdpCubeOfNonzero κ hκ,map_one]
    have hzne : a^2*b≠1 := by
      intro hz
      have hz' : b=(a^2)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using hz)
      exact hdis a ha (hz' ▸ hb)
    have hsum := geom_sum_mul (a^2*b) n
    rw [hzn,sub_self] at hsum
    have hsum0 := (mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr hzne)
    simpa [p,qdpWordPolynomial,eval_finsetSum, ← mul_pow, ← Fin.sum_univ_eq_sum_range] using hsum0
  have horth := qdpOrthogonalToExtension g hg u hu hpdeg hpd
  conv at horth => enter [1,2,i]; rw [qdpWordCoeff]
  have hsq : (((qfrPolynomialWord u).map m).eval a)^2 =
      ∑ i : Fin n, (m (u i))^2*(a^2)^i.val := by
    rw [qdpBCHEvaluation, ← frobenius_def (R:=L) 2, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_mul,map_pow,frobenius_def]
    rfl
  exact (pow_eq_zero_iff (by decide : 2≠0)).mp (hsq.trans horth)


theorem qdpConstaBCHClassical {n d : ℕ} (hn : 0<n) (hodd : Odd n)
    (κ : QfrFourField) (hκ : κ≠0) (L : Type) [Field L] [Finite L] [Algebra QfrFourField L] (ξ : L)
    (hξ : IsPrimitiveRoot ξ (3*n)) (ps qs : List QfrPoly) (partition : qfrDaggerFactors n κ ps qs)
    (chosen : List QfrPoly) (hsel : chosen.Sublist qs) (a start step : ℕ)
    (hstep : step.Coprime n)
    (hprog : ∀ j : Fin (d-1),
      ∃ q ∈ chosen, (q.map (algebraMap QfrFourField L)).eval (ξ^(a+3*(start+step*j.val)))=0)
    (hno : ∀ q ∈ chosen, qfrReverseConjMonic q ∉ chosen) :
    let g := chosen.prod
    let B := qfrBCHPolynomialCode n g
    qfrBCHDual B ⊆ B ∧ (∀ w ∈ B, w ≠ 0 → d ≤ qfrPolyWordWeight w) ∧
      2*g.natDegree ≤ n := by
  obtain ⟨hg,hdiv,hcast,hdis⟩ := qdpBCHSelectedFactorsData hn κ hκ L ps qs partition chosen hsel hno
  have hz : IsPrimitiveRoot (ξ^3) n := by
    have h := hξ.pow_of_dvd (by decide : 3≠0) (show 3∣3*n from dvd_mul_right _ _)
    rwa [Nat.mul_div_cancel_left _ (by decide : 0<3)] at h
  have hβ : ξ^a≠0 := pow_ne_zero _ (hξ.ne_zero (Nat.mul_ne_zero (by decide) hn.ne'))
  exact ⟨qdpBCHDualFromConstaRoots hξ hodd hκ hg hdiv hdis, fun w hw hne =>
    qdpAffineBCHDistance n d hz hn (ξ^a) hβ start step hstep chosen.prod
      (fun j => (qdpRootOfListProd chosen _).mpr (by simpa only [pow_add,pow_mul] using hprog j)) w hw hne, hcast⟩


theorem qdpConstacyclicShiftPolynomial {n : ℕ} (κ : QfrFourField) (hn : 0<n)
    (w : Fin n → QfrFourField) :
    qdpWordPolynomial (qdpConstacyclicShift κ hn w) =
      X*qdpWordPolynomial w - C (w ⟨n-1,by omega⟩)*(X^n-C κ) := by
  cases n with
  | zero => omega
  | succ n =>
    have h0 : qdpConstacyclicShift κ hn w 0 = κ*w (Fin.last n) := rfl
    have hs (i : Fin n) : qdpConstacyclicShift κ hn w i.succ = w i.castSucc := by
      unfold qdpConstacyclicShift
      rw [dif_neg (by simp : i.succ.val≠0)]
      congr 1
    have hw : qdpWordPolynomial w =
        ∑ i : Fin n, C (w i.castSucc)*X^i.val + C (w (Fin.last n))*X^n := by
      unfold qdpWordPolynomial
      exact Fin.sum_univ_castSucc _
    have hsum : ∑ i : Fin n, C (w i.castSucc)*X^(i.val+1) =
        X*(∑ i : Fin n, C (w i.castSucc)*X^i.val) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    rw [hw,qdpWordPolynomial,Fin.sum_univ_succ,h0]
    simp only [Fin.val_zero,pow_zero,mul_one,hs,Fin.val_succ]
    rw [hsum,C_mul,pow_succ]
    change C κ*C (w (Fin.last n))+_ = X*(_+C (w (Fin.last n))*X^n)-
      C (w (Fin.last n))*(X^n*X-C κ)
    ring

theorem qdpConstacyclicCodeClosed {n : ℕ} (κ : QfrFourField) (hn : 0<n) (g : QfrPoly)
    (hdiv : g∣X^n-C κ) (w : Fin n → QfrFourField) (hw : w ∈ qfrBCHPolynomialCode n g) :
    qdpConstacyclicShift κ hn w ∈ qfrBCHPolynomialCode n g := by
  change g ∣ qdpWordPolynomial (qdpConstacyclicShift κ hn w)
  change g ∣ qdpWordPolynomial w at hw
  rw [qdpConstacyclicShiftPolynomial]
  exact dvd_sub (dvd_mul_of_dvd_right hw _) (dvd_mul_of_dvd_right hdiv _)


theorem qdpProvePrintedConstacyclicBCH : qdpPrintedConstacyclicBCH := by
  intro n hn hodd κ hκ hκ1 L _ _ _ ξ hξ
  obtain ⟨a,ha,hindices⟩ := qdpConstaTwistRootIndices hξ hn hκ hκ1
  refine ⟨a,ha,hindices,?_⟩
  intro ps qs hps
  refine ⟨qdpPairedBCHRootSets (by omega : 0<3*n) ((by decide : Odd 3).mul hodd)
    κ L ξ hξ ps qs hps (qdpConstaDividesCyclic κ hκ),?_⟩
  intro d chosen hd hsel hprog hno _
  obtain ⟨s,e,he,hroots⟩ := hprog
  obtain ⟨hg,hdiv,_,_⟩ := qdpBCHSelectedFactorsData hn κ hκ L ps qs hps chosen hsel hno
  obtain ⟨hcont,hdist,hgdeg⟩ := qdpConstaBCHClassical hn hodd κ hκ L ξ hξ
    ps qs hps chosen hsel a.val s e he hroots hno
  refine ⟨fun w hw => qdpConstacyclicCodeClosed κ hn _ hdiv w hw,hcont,hdist,hgdeg,?_⟩
  exact qdpPhysicalBCHOfPureBasisExistence qdpProvePureBasisExistence n d hn hd _ hg.ne_zero hgdeg hcont hdist


noncomputable def qdpRawConjReverse (p : QfrPoly) : QfrPoly :=
  (p.map (frobenius QfrFourField 2)).reverse

theorem qdpDaggerEq (p : QfrPoly) :
    qfrReverseConjMonic p=C ((qdpRawConjReverse p).leadingCoeff⁻¹)*qdpRawConjReverse p := rfl

theorem qdpFrobenius4Involutive (x : QfrFourField) :
    frobenius QfrFourField 2 (frobenius QfrFourField 2 x)=x := by
  change (x^2)^2=x
  by_cases hx : x=0
  · simp [hx]
  · rw [← pow_mul,show (2*2:ℕ)=3+1 by decide,pow_succ,qdpCubeOfNonzero x hx,one_mul]

theorem qdpRawConjReverseNeZero {p : QfrPoly} (hp : p≠0) :
    qdpRawConjReverse p≠0 := by
  exact fun h => hp ((Polynomial.map_eq_zero_iff (frobenius QfrFourField 2).injective).mp
    (Polynomial.reverse_eq_zero.mp h))

theorem qdpRawConjReverseConst {p : QfrPoly} (hp : p≠0) :
    (qdpRawConjReverse p).coeff 0≠0 := by
  unfold qdpRawConjReverse
  rw [coeff_zero_reverse,leadingCoeff_map_of_injective (frobenius QfrFourField 2).injective]
  exact fun h => (leadingCoeff_ne_zero.mpr hp) ((frobenius QfrFourField 2).injective (by simpa using h))

theorem qdpRawConjReverseDegree {p : QfrPoly} (hp : p.coeff 0≠0) :
    (qdpRawConjReverse p).natDegree=p.natDegree := by
  have hc : (p.map (frobenius QfrFourField 2)).coeff 0≠0 := by
    rw [coeff_map]
    exact fun h => hp ((frobenius QfrFourField 2).injective (by simpa using h))
  unfold qdpRawConjReverse
  rw [reverse_natDegree,natTrailingDegree_eq_zero.mpr (Or.inr hc),Nat.sub_zero,natDegree_map]

theorem qdpRawConjReverseMul (p q : QfrPoly) :
    qdpRawConjReverse (p*q) = qdpRawConjReverse p*qdpRawConjReverse q := by
  simp [qdpRawConjReverse]

theorem qdpRawConjReverseC (c : QfrFourField) :
    qdpRawConjReverse (C c)=C (c^2) := by
  simp only [qdpRawConjReverse,map_C,reverse_C,frobenius_def]

theorem qdpRawConjReverseTwice {p : QfrPoly} (hp : p.coeff 0≠0) :
    qdpRawConjReverse (qdpRawConjReverse p)=p := by
  ext j
  change ((qdpRawConjReverse p).map (frobenius QfrFourField 2)).reverse.coeff j=p.coeff j
  rw [coeff_reverse,natDegree_map,qdpRawConjReverseDegree hp,coeff_map]
  change frobenius QfrFourField 2
    ((p.map (frobenius QfrFourField 2)).reverse.coeff (revAt p.natDegree j)) = p.coeff j
  rw [coeff_reverse,natDegree_map,revAt_invol,coeff_map,qdpFrobenius4Involutive]

theorem qdpDaggerMonic {p : QfrPoly} (hp : p≠0) : (qfrReverseConjMonic p).Monic := by
  rw [Monic,qdpDaggerEq,leadingCoeff_mul,leadingCoeff_C,inv_mul_cancel₀]
  exact leadingCoeff_ne_zero.mpr (qdpRawConjReverseNeZero hp)

theorem qdpDaggerConst {p : QfrPoly} (hp : p≠0) : (qfrReverseConjMonic p).coeff 0≠0 := by
  rw [qdpDaggerEq,coeff_C_mul]
  exact mul_ne_zero (inv_ne_zero (leadingCoeff_ne_zero.mpr (qdpRawConjReverseNeZero hp)))
    (qdpRawConjReverseConst hp)

theorem qdpDaggerNatDegree {p : QfrPoly} (hp : p.coeff 0≠0) :
    (qfrReverseConjMonic p).natDegree=p.natDegree := by
  have hn : p≠0 := fun h => hp (by simp [h])
  rw [qdpDaggerEq,natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr (qdpRawConjReverseNeZero hn))),
    qdpRawConjReverseDegree hp]

theorem qdpDaggerMul (p q : QfrPoly) :
    qfrReverseConjMonic (p*q) = qfrReverseConjMonic p*qfrReverseConjMonic q := by
  simp only [qdpDaggerEq,qdpRawConjReverseMul,leadingCoeff_mul,mul_inv,C_mul]
  ring

theorem qdpDaggerUnitC {c : QfrFourField} (hc : c≠0) : qfrReverseConjMonic (C c)=1 := by
  rw [qdpDaggerEq,qdpRawConjReverseC,leadingCoeff_C,← C_mul,inv_mul_cancel₀ (pow_ne_zero _ hc),C_1]

theorem qdpDaggerInvolutive {p : QfrPoly} (hm : p.Monic) (hp : p.coeff 0≠0) :
    qfrReverseConjMonic (qfrReverseConjMonic p)=p := by
  conv_lhs => enter [1]; rw [qdpDaggerEq]
  rw [qdpDaggerMul,qdpDaggerUnitC (inv_ne_zero (leadingCoeff_ne_zero.mpr
      (qdpRawConjReverseNeZero hm.ne_zero))),one_mul,qdpDaggerEq,
    qdpRawConjReverseTwice hp,hm.leadingCoeff,inv_one,C_1,one_mul]

theorem qdpDaggerIsUnitIff {p : QfrPoly} (hp : p.coeff 0≠0) :
    IsUnit (qfrReverseConjMonic p) ↔ IsUnit p := by
  have hn : p≠0 := fun h => hp (by simp [h])
  rw [isUnit_iff_degree_eq_zero,isUnit_iff_degree_eq_zero,
    degree_eq_natDegree (qdpDaggerMonic hn).ne_zero,degree_eq_natDegree hn,qdpDaggerNatDegree hp]

theorem qdpDaggerIrreducible {p : QfrPoly} (hm : p.Monic) (hp : p.coeff 0≠0)
    (hi : Irreducible p) : Irreducible (qfrReverseConjMonic p) := by
  refine ⟨fun hu => hi.not_isUnit ((qdpDaggerIsUnitIff hp).mp hu),?_⟩
  intro a b hab
  have hconst : a.coeff 0*b.coeff 0≠0 := by
    rw [← mul_coeff_zero,← hab]
    exact qdpDaggerConst hm.ne_zero
  have hd := congrArg qfrReverseConjMonic hab
  rw [qdpDaggerInvolutive hm hp,qdpDaggerMul] at hd
  exact (hi.isUnit_or_isUnit hd).imp (qdpDaggerIsUnitIff (left_ne_zero_of_mul hconst)).mp
    (qdpDaggerIsUnitIff (right_ne_zero_of_mul hconst)).mp

theorem qdpConstaModulusFixed {n : ℕ} (hn : 0<n) {κ : QfrFourField} (hκ : κ≠0) :
    qfrReverseConjMonic (X^n-C κ)=X^n-C κ := by
  let P : QfrPoly := X^n-C κ
  have hP : P.Monic := monic_X_pow_sub_C κ hn.ne'
  have hnat : P.natDegree=n := natDegree_X_pow_sub_C κ
  have hscale : (-(κ^2))*κ = -1 := by
    have h := qdpCubeOfNonzero κ hκ
    linear_combination -h
  have hraw : qdpRawConjReverse P=C (-(κ^2))*P := by
    change ((P.map (frobenius QfrFourField 2)).reflect (P.map (frobenius QfrFourField 2)).natDegree)
      = C (-(κ^2))*P
    rw [natDegree_map,hnat]
    change (((X^n-C κ : QfrPoly).map (frobenius QfrFourField 2)).reflect n) =
      C (-(κ^2))*(X^n-C κ)
    simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,frobenius_def]
    rw [reflect_sub,reflect_monomial,revAt_le le_rfl,Nat.sub_self,pow_zero,reflect_C,
      mul_sub,← C_mul,hscale]
    simp only [C_neg,C_1]
    ring
  change qfrReverseConjMonic P=P
  rw [qdpDaggerEq,hraw,leadingCoeff_mul,leadingCoeff_C,hP.leadingCoeff,mul_one,← mul_assoc,
    ← C_mul,inv_mul_cancel₀ (neg_ne_zero.mpr (pow_ne_zero _ hκ)),C_1,one_mul]

theorem qdpConstaDivisorConst {n : ℕ} (hn : 0<n) {κ : QfrFourField} (hκ : κ≠0) {p : QfrPoly}
    (h : p∣X^n-C κ) : p.coeff 0≠0 := by
  intro hz
  obtain ⟨q,hq⟩ := h
  have h0 := congrArg (fun f : QfrPoly => f.coeff 0) hq
  exact hκ (by simpa [mul_coeff_zero,hz,hn.ne',Ne.symm hn.ne'] using h0)

theorem qdpDaggerDivisor {n : ℕ} (hn : 0<n) {κ : QfrFourField} (hκ : κ≠0) {p : QfrPoly}
    (h : p∣X^n-C κ) : qfrReverseConjMonic p ∣ X^n-C κ := by
  obtain ⟨q,hq⟩ := h
  refine ⟨qfrReverseConjMonic q,?_⟩
  have h := congrArg qfrReverseConjMonic hq
  rwa [qdpConstaModulusFixed hn hκ,qdpDaggerMul] at h


theorem qdpDaggerOrbitPartition {α : Type} (s : Finset α) (f : α → α)
    (hmem : ∀ a∈s, f a∈s) (hinv : ∀ a∈s, f (f a)=a) :
    ∃ ps qs : List α, s.toList.Perm (ps++qs++qs.map f) ∧
      (ps++qs++qs.map f).Nodup ∧ (∀ p∈ps, f p=p) := by
  classical
  let idx := Fintype.equivFin {a : α // a∈s}
  let rank (a : α) : ℕ := if ha : a∈s then (idx ⟨a,ha⟩).val else 0
  have hinj {a b : α} (ha : a∈s) (hb : b∈s) (h : rank a=rank b) : a=b := by
    unfold rank at h
    rw [dif_pos ha,dif_pos hb] at h
    exact congrArg Subtype.val (idx.injective (Fin.ext h))
  let ps := (s.filter fun a => f a=a).toList
  let qs := (s.filter fun a => rank a<rank (f a)).toList
  have hp (a : α) : a∈ps ↔ a∈s ∧ f a=a := by simp [ps]
  have hq (a : α) : a∈qs ↔ a∈s ∧ rank a<rank (f a) := by simp [qs]
  have hm (a : α) : a∈qs.map f ↔ a∈s ∧ rank (f a)<rank a := by
    constructor
    · intro ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      obtain ⟨hb,hr⟩ := (hq b).mp hb
      refine ⟨hmem b hb,?_⟩
      rw [hinv b hb]
      exact hr
    · rintro ⟨ha,hr⟩
      exact List.mem_map.mpr ⟨f a,(hq _).mpr ⟨hmem a ha,by rwa [hinv a ha]⟩,hinv a ha⟩
  have hpq : ps.Disjoint qs := by
    intro a ha hb
    have hf := ((hp a).mp ha).2
    have hl := ((hq a).mp hb).2
    rw [hf] at hl
    exact (lt_irrefl _) hl
  have hpqm : (ps++qs).Disjoint (qs.map f) := by
    intro a ha hc
    have hl := ((hm a).mp hc).2
    rcases List.mem_append.mp ha with ha|ha
    · rw [((hp a).mp ha).2] at hl
      exact (lt_irrefl _) hl
    · exact (not_lt_of_ge ((hq a).mp ha).2.le) hl
  have hqn : qs.Nodup := Finset.nodup_toList _
  have hmn : (qs.map f).Nodup := hqn.map_on (by
    intro a ha b hb hh
    rw [← hinv a ((hq a).mp ha).1,← hinv b ((hq b).mp hb).1,hh])
  have hnodup : (ps++qs++qs.map f).Nodup :=
    ((Finset.nodup_toList _).append hqn hpq).append hmn hpqm
  refine ⟨ps,qs,(List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnodup).mpr ?_,
    hnodup,fun a ha => ((hp a).mp ha).2⟩
  intro a
  simp only [Finset.mem_toList,List.mem_append,hp,hq,hm]
  constructor
  · intro ha
    rcases lt_trichotomy (rank a) (rank (f a)) with h|h|h
    · exact Or.inl (Or.inr ⟨ha,h⟩)
    · exact Or.inl (Or.inl ⟨ha,(hinj ha (hmem a ha) h).symm⟩)
    · exact Or.inr ⟨ha,h⟩
  · rintro ((ha|ha)|ha) <;> exact ha.1

theorem qdpConstaSeparable {n : ℕ} (hn : Odd n) {κ : QfrFourField} (hκ : κ≠0) :
    (X^n-C κ).Separable :=
  separable_X_pow_sub_C' 2 n κ hn.not_two_dvd_nat hκ

theorem qdpProveConstaPartition : qfrConstaPartition := by
  classical
  intro n hn κ hκ
  have hnpos : 0<n := by obtain ⟨i,hi⟩ := hn; omega
  let P : QfrPoly := X^n-C κ
  have hP : P.Monic := monic_X_pow_sub_C κ hnpos.ne'
  have hSep : P.Separable := qdpConstaSeparable hn hκ
  let factors := UniqueFactorizationMonoid.normalizedFactors P
  have hN : factors.Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hP.ne_zero).mp hSep.squarefree
  let s := factors.toFinset
  have hset (a : QfrPoly) : a∈s ↔ Irreducible a ∧ a.Monic ∧ a∣P := by
    change a∈factors.toFinset ↔ _
    rw [Multiset.mem_toFinset,Polynomial.mem_normalizedFactors_iff hP.ne_zero]
  have hmap (a : QfrPoly) (ha : a∈s) : qfrReverseConjMonic a∈s := by
    obtain ⟨hi,hm,hd⟩ := (hset a).mp ha
    exact (hset _).mpr ⟨qdpDaggerIrreducible hm (qdpConstaDivisorConst hnpos hκ hd) hi,
      qdpDaggerMonic hm.ne_zero,qdpDaggerDivisor hnpos hκ hd⟩
  have hinv (a : QfrPoly) (ha : a∈s) : qfrReverseConjMonic (qfrReverseConjMonic a)=a := by
    obtain ⟨_,hm,hd⟩ := (hset a).mp ha
    exact qdpDaggerInvolutive hm (qdpConstaDivisorConst hnpos hκ hd)
  obtain ⟨ps,qs,hperm,hnd,hfix⟩ := qdpDaggerOrbitPartition s qfrReverseConjMonic hmap hinv
  refine ⟨ps,qs,?_,hnd,?_,hfix⟩
  · have hprod : factors.prod=P := by
      rw [UniqueFactorizationMonoid.prod_normalizedFactors_eq hP.ne_zero,hP.normalize_eq_self]
    have hsf : s.val=factors := Multiset.dedup_eq_self.mpr hN
    calc
      P = s.toList.prod := by
        rw [Finset.prod_toList,Finset.prod,hsf]
        change P = (factors.map id).prod
        rw [Multiset.map_id,hprod]
      _ = (ps++qs++qs.map qfrReverseConjMonic).prod := hperm.prod_eq
      _ = ps.prod*(qs.map (fun q => q*qfrReverseConjMonic q)).prod := by
        rw [List.prod_append,List.prod_append,qdpPairProd,mul_assoc]
  · intro p hp
    have hs := (hset p).mp (Finset.mem_toList.mp (hperm.mem_iff.mpr hp))
    exact ⟨hs.2.1,hs.1⟩


theorem qdpPrintedDagCoefficient (n : ℕ) (κ : QfrFourField) (g : QfrPoly) (j : ℕ) :
    (qfrPrintedDag n κ g).coeff j =
      (if j=0 then κ*(g.coeff 0)^2 else 0) +
      (if 1≤j ∧ j<n then (g.coeff (n-j))^2 else 0) := by
  classical
  simp only [qfrPrintedDag,coeff_add,coeff_C,finsetSum_coeff]
  congr 1
  by_cases hj : j ∈ Finset.Ico 1 n
  · have hj' : 1≤j ∧ j<n := Finset.mem_Ico.mp hj
    rw [if_pos hj',Finset.sum_eq_single_of_mem j hj]
    · simp only [C_mul_X_pow_eq_monomial,coeff_monomial,Finsupp.single_eq_same]
    · intro i _ hi
      rw [C_mul_X_pow_eq_monomial,coeff_monomial]
      exact Finsupp.single_eq_of_ne' hi
  · have hj' : ¬ (1≤j ∧ j<n) := fun h => hj (Finset.mem_Ico.mpr h)
    rw [if_neg hj']
    apply Finset.sum_eq_zero
    intro i hi
    have hne : i≠j := fun he => hj (he ▸ hi)
    rw [C_mul_X_pow_eq_monomial,coeff_monomial]
    exact Finsupp.single_eq_of_ne' hne

theorem qdpPrintedDagReflect (n : ℕ) (κ : QfrFourField) (g : QfrPoly) (hd : g.natDegree<n) :
    qfrPrintedDag n κ g = (g.map (frobenius QfrFourField 2)).reflect n -
      C ((g.coeff 0)^2)*(X^n-C κ) := by
  have hn : 0<n := by omega
  ext j
  rw [qdpPrintedDagCoefficient,coeff_sub,coeff_C_mul,coeff_sub,coeff_reflect,coeff_map,
    frobenius_def,coeff_X_pow,coeff_C]
  rcases eq_or_ne j 0 with rfl|h0
  · rw [revAt_zero,coeff_eq_zero_of_natDegree_lt hd]
    simp [hn.ne',Ne.symm hn.ne',mul_comm]
  · rcases lt_trichotomy j n with hlt|rfl|hgt
    · rw [revAt_le hlt.le]
      simp [h0,show 1≤j by omega,hlt,hlt.ne,hlt.ne']
    · rw [revAt_le le_rfl,Nat.sub_self]
      simp [h0]
    · have hj : revAt n j=j := by
        rw [← revAtFun_eq]
        simp [revAtFun,not_le_of_gt hgt]
      rw [hj,coeff_eq_zero_of_natDegree_lt (hd.trans hgt)]
      simp [h0,hgt.ne,hgt.ne',not_lt_of_ge hgt.le]

theorem qdpReflectMulShift {R : Type} [Semiring R] (p : Polynomial R) {n : ℕ}
    (hd : p.natDegree≤n) :
    p.reflect n=p.reverse*X^(n-p.natDegree) := by
  have h := reflect_mul p (1 : Polynomial R) (le_refl p.natDegree)
    (show (1 : Polynomial R).natDegree≤n-p.natDegree by simp)
  have h1 : (1 : Polynomial R).reflect (n-p.natDegree)=X^(n-p.natDegree) := by
    simpa using (reflect_C (1:R) (n-p.natDegree))
  simpa only [mul_one,tsub_add_cancel_of_le hd,add_comm p.natDegree (n-p.natDegree),
    reverse,h1] using h

theorem qdpDaggerDvdImage {p g : QfrPoly} (h : p∣g) :
    qfrReverseConjMonic p ∣ qfrReverseConjMonic g := by
  obtain ⟨x,rfl⟩ := h
  rw [qdpDaggerMul]
  exact dvd_mul_right _ _

theorem qdpDaggerTwiceNonMonic {p : QfrPoly} (hp : p.coeff 0≠0) :
    qfrReverseConjMonic (qfrReverseConjMonic p)=C (p.leadingCoeff⁻¹)*p := by
  have hn : p≠0 := fun h => hp (by simp [h])
  conv_lhs => enter [1]; rw [qdpDaggerEq]
  rw [qdpDaggerMul,qdpDaggerUnitC (inv_ne_zero (leadingCoeff_ne_zero.mpr
    (qdpRawConjReverseNeZero hn))),one_mul,qdpDaggerEq,qdpRawConjReverseTwice hp]

theorem qdpDaggerDivisibility {p g : QfrPoly} (hp : p.Monic) (hp0 : p.coeff 0≠0) (hg0 : g.coeff 0≠0) :
    p∣qfrReverseConjMonic g ↔ qfrReverseConjMonic p∣g := by
  constructor
  · intro h
    have h' := qdpDaggerDvdImage h
    rw [qdpDaggerTwiceNonMonic hg0] at h'
    have hg : g≠0 := fun h => hg0 (by simp [h])
    have hu : IsUnit (C (g.leadingCoeff⁻¹)) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hg)))
    exact (hu.dvd_mul_left.mp h')
  · intro h
    have h' := qdpDaggerDvdImage h
    rwa [qdpDaggerInvolutive hp hp0] at h'

theorem qdpPrintedDagDvd {n : ℕ} (hn : 0<n) {κ : QfrFourField} (hκ : κ≠0)
    {g p : QfrPoly} (hg : g ∣ X^n-C κ) (hd : g.natDegree<n) (hm : p.Monic)
    (hi : Irreducible p) (hp : p∣X^n-C κ) :
    p ∣ qfrPrintedDag n κ g ↔ qfrReverseConjMonic p∣g := by
  have hp0 := qdpConstaDivisorConst hn hκ hp
  have hg0 := qdpConstaDivisorConst hn hκ hg
  have hgn : g≠0 := fun h => hg0 (by simp [h])
  have hsub : p∣C ((g.coeff 0)^2)*(X^n-C κ) := dvd_mul_of_dvd_right hp _
  have hX : ¬ p∣ (X : QfrPoly) := by
    intro h
    have he : p=X := eq_of_monic_of_associated hm monic_X
      (hi.associated_of_dvd irreducible_X h)
    exact hp0 (by simp [he])
  have hpow : ¬ p∣ (X : QfrPoly)^(n-g.natDegree) :=
    fun h => hX (hi.prime.dvd_of_dvd_pow h)
  have hunit : IsUnit (C ((qdpRawConjReverse g).leadingCoeff⁻¹)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr
      (inv_ne_zero (leadingCoeff_ne_zero.mpr (qdpRawConjReverseNeZero hgn))))
  rw [qdpPrintedDagReflect n κ g hd]
  constructor
  · intro h
    have h₁ := dvd_add h hsub
    rw [sub_add_cancel] at h₁
    rw [qdpReflectMulShift _ (by simpa only [natDegree_map] using hd.le : (g.map (frobenius QfrFourField 2)).natDegree≤n)] at h₁
    rw [natDegree_map] at h₁
    have h₂ := (hi.prime.dvd_mul.mp h₁).resolve_right hpow
    apply (qdpDaggerDivisibility hm hp0 hg0).mp
    rw [qdpDaggerEq]
    exact hunit.dvd_mul_left.mpr h₂
  · intro h
    have h₁ := (qdpDaggerDivisibility hm hp0 hg0).mpr h
    rw [qdpDaggerEq] at h₁
    have h₂ := hunit.dvd_mul_left.mp h₁
    apply dvd_sub _ hsub
    rw [qdpReflectMulShift _ (by simpa only [natDegree_map] using hd.le : (g.map (frobenius QfrFourField 2)).natDegree≤n)]
    exact dvd_mul_of_dvd_left h₂ _

theorem qdpModulusDvdOfAllPrimeFactors {n : ℕ} (hn : Odd n) {κ : QfrFourField} (hκ : κ≠0)
    (v : QfrPoly) (h : ∀ p : QfrPoly, p.Monic → Irreducible p → p∣X^n-C κ → p∣v) :
    X^n-C κ∣v := by
  classical
  let P : QfrPoly := X^n-C κ
  have hn0 : n≠0 := by obtain ⟨i,hi⟩ := hn; omega
  have hP : P≠0 := (monic_X_pow_sub_C κ hn0).ne_zero
  by_cases hv : v=0
  · rw [hv]; exact dvd_zero _
  apply (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hP hv).mpr
  apply (Multiset.le_iff_subset
    ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hP).mp
      (qdpConstaSeparable hn hκ).squarefree)).2
  intro p hp
  obtain ⟨hi,hm,hd⟩ := (Polynomial.mem_normalizedFactors_iff hP).mp hp
  exact (Polynomial.mem_normalizedFactors_iff hv).mpr ⟨hi,hm,h p hm hi hd⟩

theorem qdpProveConstaCriterion : qfrConstaCriterion := by
  classical
  intro n hn κ hκ ps qs hpart g hg hd
  have hnpos : 0<n := by obtain ⟨i,hi⟩ := hn; omega
  obtain ⟨hprod,_,hall,hfixed⟩ := hpart
  let l := ps++qs++qs.map qfrReverseConjMonic
  have hprod' : (X^n-C κ : QfrPoly)=l.prod := by
    rw [hprod,qdpPairProd]
    simp [l,List.prod_append,mul_assoc]
  have hlocal (p : QfrPoly) (hp : p∈l) :
      p ∣ g*qfrPrintedDag n κ g ↔ p∣g ∨ qfrReverseConjMonic p∣g := by
    obtain ⟨hm,hi⟩ := hall p hp
    have hdiv : p∣X^n-C κ := by rw [hprod']; exact List.dvd_prod hp
    rw [hi.prime.dvd_mul,qdpPrintedDagDvd hnpos hκ hg hd hm hi hdiv]
  constructor
  · intro hb
    refine ⟨?_,?_⟩
    · intro p hp
      have hpl : p∈l := by simp [l,hp]
      have hP : p∣X^n-C κ := by rw [hprod']; exact List.dvd_prod hpl
      have hp' := (hlocal p hpl).mp (hP.trans hb)
      rwa [hfixed p hp,or_self] at hp'
    · intro q hq
      have hql : q∈l := by simp [l,hq]
      have hQ : q∣X^n-C κ := by rw [hprod']; exact List.dvd_prod hql
      exact (hlocal q hql).mp (hQ.trans hb)
  · rintro ⟨hf,hq⟩
    apply qdpModulusDvdOfAllPrimeFactors hn hκ
    intro p hm hi hdiv
    have hP : (X^n-C κ : QfrPoly)≠0 := (monic_X_pow_sub_C κ hnpos.ne').ne_zero
    have hnF : (UniqueFactorizationMonoid.normalizedFactors (X^n-C κ : QfrPoly)) = (l : Multiset QfrPoly) := by
      rw [hprod',← Multiset.prod_coe,
        UniqueFactorizationMonoid.normalizedFactors_prod_eq _ (fun q h => (hall q h).2)]
      have hi : (l : Multiset QfrPoly).map normalize=(l : Multiset QfrPoly).map id :=
        Multiset.map_congr rfl (fun q h => (hall q h).1.normalize_eq_self)
      simpa using hi
    have hpl : p∈l := by
      have hz := (Polynomial.mem_normalizedFactors_iff hP).mpr ⟨hi,hm,hdiv⟩
      rwa [hnF] at hz
    apply (hlocal p hpl).mpr
    rcases List.mem_append.mp hpl with hm|hm
    · rcases List.mem_append.mp hm with hm|hm
      · exact Or.inl (hf p hm)
      · exact hq p hm
    · obtain ⟨q,hqm,rfl⟩ := List.mem_map.mp hm
      have hql : q∈l := by simp [l,hqm]
      have hQ : q∣X^n-C κ := by rw [hprod']; exact List.dvd_prod hql
      rw [qdpDaggerInvolutive (hall q hql).1 (qdpConstaDivisorConst hnpos hκ hQ)]
      exact (hq q hqm).symm


def qdpPrintedConstaAllDivisorsCriterion : Prop :=
  ∀ n : ℕ, Odd n → ∀ κ : QfrFourField, κ≠0 →
    ∀ ps qs : List QfrPoly, qfrDaggerFactors n κ ps qs →
      ∀ g : QfrPoly, g ∣ X^n-C κ →
        ((X^n-C κ) ∣ g*qfrPrintedDag n κ g ↔
          (∀ p∈ps, p∣g) ∧ (∀ q∈qs, q∣g ∨ qfrReverseConjMonic q∣g))

theorem qdpProveConstaAllDivisorsCriterion : qdpPrintedConstaAllDivisorsCriterion := by
  intro n hn κ hκ ps qs hp g hg
  by_cases hd : g.natDegree<n
  · exact qdpProveConstaCriterion n hn κ hκ ps qs hp g hg hd
  have hn0 : n≠0 := by obtain ⟨i,hi⟩ := hn; omega
  have hP : (X^n-C κ).Monic := monic_X_pow_sub_C κ hn0
  have hdP : (X^n-C κ).natDegree≤g.natDegree := by
    rw [natDegree_X_pow_sub_C]; omega
  have hPg : X^n-C κ∣g :=
    (associated_of_dvd_of_natDegree_le hg hP.ne_zero hdP).dvd'
  let l := ps++qs++qs.map qfrReverseConjMonic
  have heq : (X^n-C κ : QfrPoly)=l.prod := by
    rw [hp.1,qdpPairProd]
    simp [l,List.prod_append]
  have hdiv (p : QfrPoly) (h : p∈l) : p∣g := by
    apply dvd_trans _ hPg
    rw [heq]
    exact List.dvd_prod h
  exact ⟨fun _ => ⟨fun p hp' => hdiv p (by simp [l,hp']),
    fun q hq => Or.inl (hdiv q (by simp [l,hq]))⟩,
    fun _ => hPg.trans (dvd_mul_right _ _)⟩


theorem qdpGcMulComm (a b : GcFour) : gcMul a b = gcMul b a := by decide +revert
theorem qdpGcMulAssoc (a b c : GcFour) : gcMul (gcMul a b) c = gcMul a (gcMul b c) := by decide +revert
theorem qdpGcMulAdd (a b c : GcFour) : gcMul a (b+c) = gcMul a b + gcMul a c := by decide +revert
theorem qdpGcMulZero (a : GcFour) : gcMul a 0 = 0 := by decide +revert
theorem qdpGcConjAdd (a b : GcFour) : gcConj (a+b) = gcConj a+gcConj b := by decide +revert
theorem qdpGcConjZero : gcConj 0 = 0 := by decide
theorem qdpGcConjMul (a b : GcFour) : gcConj (gcMul a b) = gcMul (gcConj a) (gcConj b) := by
  decide +revert
theorem qdpGcConstaUnit (a : GcFour) (ha : a≠0) : gcMul a (gcConj a)=gcOne := by decide +revert
theorem qdpGcMulOne (a : GcFour) : gcMul gcOne a=a := by decide +revert
theorem qdpGcMulLeftInj (a b c : GcFour) (ha : a≠0) :
    gcMul a b=gcMul a c → b=c := by decide +revert
theorem qdpGcConjNonzero (a : GcFour) (ha : a≠0) : gcConj a≠0 := by decide +revert

theorem qdpGcMulSum {I : Type} (s : Finset I) (a : GcFour) (f : I → GcFour) :
    gcMul a (∑ i ∈ s, f i)=∑ i ∈ s, gcMul a (f i) := by
  let F : GcFour →+ GcFour := ⟨⟨gcMul a,qdpGcMulZero a⟩,qdpGcMulAdd a⟩
  exact map_sum F f s

theorem qdpGcHermSymbol (a b : GcFour) :
    gcMul a (gcConj b)=(gcHermFirst a b,gcTracePair a b) := by decide +revert

theorem qdpGcHermAsSum {I : Type} [Fintype I] (u v : GcWord I) :
    gcHermDot u v=∑ i, gcMul (u i) (gcConj (v i)) := by
  apply Prod.ext
  · change _ = (AddMonoidHom.fst GcBit GcBit) (∑ i, gcMul (u i) (gcConj (v i)))
    rw [map_sum]
    simp only [qdpGcHermSymbol]
    rfl
  · change _ = (AddMonoidHom.snd GcBit GcBit) (∑ i, gcMul (u i) (gcConj (v i)))
    rw [map_sum]
    simp only [qdpGcHermSymbol]
    rfl

theorem qdpGcHermAddLeft {I : Type} [Fintype I] (u v w : GcWord I) :
    gcHermDot (u+v) w=gcHermDot u w+gcHermDot v w := by
  simp only [qdpGcHermAsSum,Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [qdpGcMulComm (u i+v i),qdpGcMulAdd,qdpGcMulComm (gcConj (w i)),qdpGcMulComm (gcConj (w i))]

theorem qdpGcHermAddRight {I : Type} [Fintype I] (u v w : GcWord I) :
    gcHermDot u (v+w)=gcHermDot u v+gcHermDot u w := by
  simp only [qdpGcHermAsSum,Pi.add_apply,qdpGcConjAdd,qdpGcMulAdd,Finset.sum_add_distrib]

theorem qdpGcHermZeroLeft {I : Type} [Fintype I] (v : GcWord I) :
    gcHermDot 0 v=0 := by
  rw [qdpGcHermAsSum]
  exact Finset.sum_eq_zero (fun i _ => by
    change gcMul 0 (gcConj (v i))=0
    rw [qdpGcMulComm,qdpGcMulZero])

theorem qdpGcHermZeroRight {I : Type} [Fintype I] (v : GcWord I) : gcHermDot v 0=0 := by
  simp [qdpGcHermAsSum,qdpGcConjZero,qdpGcMulZero]

theorem qdpGcHermScaleLeft {I : Type} [Fintype I] (a : GcFour) (u v : GcWord I) :
    gcHermDot (fun i => gcMul a (u i)) v=gcMul a (gcHermDot u v) := by
  simp only [qdpGcHermAsSum,qdpGcMulAssoc,qdpGcMulSum]

theorem qdpGcHermScaleRight {I : Type} [Fintype I] (a : GcFour) (u v : GcWord I) :
    gcHermDot u (fun i => gcMul a (v i))=gcMul (gcConj a) (gcHermDot u v) := by
  simp only [qdpGcHermAsSum,qdpGcConjMul,qdpGcMulSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← qdpGcMulAssoc,qdpGcMulComm (u i) (gcConj a),qdpGcMulAssoc]

theorem qdpGcHermShiftInvariant {m : ℕ} (κ : GcFour) (hκ : κ≠0)
    (u v : GcWord (Fin (m+1))) :
    gcHermDot (gcRightShift (gcMul κ) u) (gcRightShift (gcMul κ) v)=gcHermDot u v := by
  rw [qdpGcHermAsSum,qdpGcHermAsSum,Fin.sum_univ_succ,Fin.sum_univ_castSucc]
  simp only [gcRightShift,Fin.cons_zero,Fin.cons_succ]
  have h (a b : GcFour) : gcMul (gcMul κ a) (gcConj (gcMul κ b))=gcMul a (gcConj b) := by
    exact (by decide +revert : ∀ κ a b : GcFour, κ≠0 →
      gcMul (gcMul κ a) (gcConj (gcMul κ b))=gcMul a (gcConj b)) κ a b hκ
  rw [h,add_comm]

theorem qdpGcShiftZero {m : ℕ} (κ : GcFour) (u : GcWord (Fin (m+1))) :
    gcPartialConstaShift κ 0 u=u := by
  funext i
  simp [gcPartialConstaShift]

theorem qdpGcShiftFull {m : ℕ} (κ : GcFour) (u : GcWord (Fin (m+1))) :
    gcPartialConstaShift κ (m+1) u=fun i => gcMul κ (u i) := by
  funext i
  simp [gcPartialConstaShift,show ¬ (m+1 ≤ i.val) by omega]

theorem qdpGcGeneratedSubset {m : ℕ} {κ : GcFour} {g : GcWord (Fin (m+1))}
    {D : Set (GcWord (Fin (m+1)))} (hl : gcLinear D) (hC : gcConstaClosed κ D) (hg : g∈D) :
    gcGenerated m κ g ⊆ D :=
  Set.sInter_subset_of_mem ⟨hl,hC,hg⟩

theorem qdpGcShiftMem {m : ℕ} {κ : GcFour} {C : Set (GcWord (Fin (m+1)))}
    (hc : gcConstaClosed κ C) (u : GcWord (Fin (m+1))) (hu : u∈C) :
    ∀ i : ℕ, i ≤ m+1 → gcPartialConstaShift κ i u∈C := by
  intro i
  induction i with
  | zero => simpa only [qdpGcShiftZero] using fun _ => hu
  | succ i ih =>
    intro hi
    rw [gcPartialShiftStep (by omega)]
    exact hc _ (ih (by omega))

theorem qdpGcShiftSurjOn {m : ℕ} {κ : GcFour} (hκ : κ≠0)
    {C : Set (GcWord (Fin (m+1)))} (hc : gcConstaClosed κ C) (u : GcWord (Fin (m+1)))
    (hu : u∈C) : ∃ v∈C, gcRightShift (gcMul κ) v=u := by
  let shift : C → C := fun u => ⟨gcRightShift (gcMul κ) u.val,hc _ u.property⟩
  have hI : Function.Injective shift := by
    intro a b h
    have h' := congrArg Subtype.val h
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · apply qdpGcMulLeftInj κ _ _ hκ
      exact congrFun h' (0 : Fin (m+1))
    · exact congrFun h' j.succ
  obtain ⟨v,hv⟩ := (Finite.injective_iff_surjective.mp hI) ⟨u,hu⟩
  exact ⟨v.val,v.property,congrArg Subtype.val hv⟩


theorem qdpGcConjugateWrap (κ a b : GcFour) (hκ : κ≠0) :
    gcMul κ (gcMul a (gcConj (gcMul κ b)))=gcMul a (gcConj b) := by decide +revert

theorem qdpGcConvolveRemainderBridge {m : ℕ} (κ : GcFour) (hκ : κ≠0)
    (g : GcWord (Fin (m+1))) (i : Fin (m+1)) :
    gcRemainderCoeff κ g (gcDagger κ g) i=
      gcMul κ (gcHermDot g (gcPartialConstaShift κ i.val g)) := by
  classical
  rw [gcRemainderCoeff,qdpGcHermAsSum,qdpGcMulSum]
  apply Finset.sum_congr rfl
  intro j _
  let l : Fin (m+1) :=
    ⟨if j.val ≤ i.val then i.val-j.val else m+1+i.val-j.val,by split <;> omega⟩
  have modId (k : Fin (m+1)) : (j.val+k.val)%(m+1)=i.val ↔ k=l := by
    have hl : l.val=(if j.val ≤ i.val then i.val-j.val else m+1+i.val-j.val) := rfl
    by_cases hsum : j.val+k.val<m+1
    · rw [Nat.mod_eq_of_lt hsum]
      constructor
      · intro h
        apply Fin.ext
        rw [hl,if_pos (by omega)]
        omega
      · intro h
        have hk := congrArg Fin.val h
        rw [hl] at hk
        split at hk <;> omega
    · have ht : j.val+k.val-(m+1)<m+1 := by omega
      rw [Nat.mod_eq_sub_mod (by omega : m+1 ≤ j.val+k.val),Nat.mod_eq_of_lt ht]
      constructor
      · intro h
        apply Fin.ext
        rw [hl,if_neg (by omega)]
        omega
      · intro h
        have hk := congrArg Fin.val h
        rw [hl] at hk
        split at hk <;> omega
  rw [Finset.sum_eq_single l]
  · rw [if_pos ((modId l).mpr rfl)]
    rcases lt_trichotomy j.val i.val with hj|heq|hj
    · have hl : l.val=i.val-j.val := by simp [l,hj.le]
      have hlt : j.val+l.val<m+1 := by omega
      have hln : l.val≠0 := by omega
      rw [if_neg (not_le_of_gt hlt),gcDagger,dif_neg hln,gcPartialConstaShift,
        dif_neg (not_le_of_gt hj),dif_pos i.isLt.le]
      rw [qdpGcConjugateWrap κ _ _ hκ]
      congr 3
      exact Fin.ext (by change m+1-l.val=m+1+j.val-i.val; omega)
    · have hj : j=i := Fin.ext heq
      subst j
      have hl : l=0 := by apply Fin.ext; simp [l]
      have hh : ¬ (m+1 ≤ i.val+(0 : Fin (m+1)).val) := by
        simp only [Fin.val_zero,add_zero]
        omega
      rw [hl,if_neg hh]
      have hz : (⟨i.val-i.val,by omega⟩ : Fin (m+1))=0 := Fin.ext (by simp)
      simp only [gcDagger,gcPartialConstaShift,Fin.val_zero,le_refl, ↓reduceDIte,hz]
      rw [← qdpGcMulAssoc κ,qdpGcMulComm κ (g i),qdpGcMulAssoc]
    · have hl : l.val=m+1+i.val-j.val := by simp [l,not_le_of_gt hj]
      have hwrap : m+1 ≤ j.val+l.val := by omega
      have hln : l.val≠0 := by omega
      rw [if_pos hwrap,gcDagger,dif_neg hln,gcPartialConstaShift,dif_pos hj.le]
      congr 4
      exact Fin.ext (by change m+1-l.val=j.val-i.val; omega)
  · intro k _ hk
    rw [if_neg (fun h => hk ((modId k).mp h))]
  · simp

theorem qdpGcHermCriterion {m : ℕ} (κ : GcFour) (hκ : κ≠0)
    (g : GcWord (Fin (m+1))) (C : Set (GcWord (Fin (m+1))))
    (hLin : gcLinear C) (hClosed : gcConstaClosed κ C) (hgen : C = gcGenerated m κ g) :
    gcSelfOrth C ↔ ∀ j : Fin (m+1), gcRemainderCoeff κ g (gcDagger κ g) j=0 := by
  classical
  have hg : g∈C := by
    rw [hgen, gcGenerated,Set.mem_sInter]
    intro D hD
    exact hD.2.2
  rw [prove_claim_3 _ C hLin]
  constructor
  · intro h j
    rw [qdpGcConvolveRemainderBridge κ hκ g j]
    exact (h g hg _ (qdpGcShiftMem hClosed g hg j.val j.isLt.le)) ▸ qdpGcMulZero κ
  · intro h u hu v hv
    have hbase (j : ℕ) (hj : j ≤ m) : gcHermDot g (gcPartialConstaShift κ j g)=0 := by
      have he := h ⟨j,by omega⟩
      rw [qdpGcConvolveRemainderBridge κ hκ] at he
      exact qdpGcMulLeftInj κ _ 0 hκ (he.trans (qdpGcMulZero κ).symm)
    let E : Set (GcWord (Fin (m+1))) :=
      {w | ∀ j : ℕ, j ≤ m → gcHermDot w (gcPartialConstaShift κ j g)=0}
    have hEL : gcLinear E := by
      refine ⟨⟨fun _ _ => qdpGcHermZeroLeft _,?_⟩,?_⟩
      · intro a ha b hb j hj
        exact (qdpGcHermAddLeft a b _).trans (by rw [ha j hj,hb j hj,add_zero])
      · intro a ha j hj
        exact (qdpGcHermScaleLeft gcOmega a _).trans (by rw [ha j hj,qdpGcMulZero])
    have hEC : gcConstaClosed κ E := by
      intro a ha j hj
      cases j with
      | zero =>
        have he : gcHermDot (gcRightShift (gcMul κ) a) (gcPartialConstaShift κ (m+1) g)=0 := by
          rw [gcPartialShiftStep (show m ≤ m from le_rfl),qdpGcHermShiftInvariant κ hκ]
          exact ha m le_rfl
        rw [qdpGcShiftFull,qdpGcHermScaleRight] at he
        rw [qdpGcShiftZero]
        exact qdpGcMulLeftInj (gcConj κ) _ 0 (qdpGcConjNonzero κ hκ)
          (he.trans (qdpGcMulZero _).symm)
      | succ j =>
        rw [gcPartialShiftStep (by omega),qdpGcHermShiftInvariant κ hκ]
        exact ha j (by omega)
    have hCE : C⊆E := hgen ▸ qdpGcGeneratedSubset hEL hEC hbase
    let D : Set (GcWord (Fin (m+1))) := {w | ∀ a∈C, gcHermDot a w=0}
    have hDL : gcLinear D := by
      refine ⟨⟨fun a _ => qdpGcHermZeroRight a,?_⟩,?_⟩
      · intro a ha b hb x hx
        exact (qdpGcHermAddRight x a b).trans (by rw [ha x hx,hb x hx,add_zero])
      · intro a ha x hx
        exact (qdpGcHermScaleRight gcOmega x a).trans (by rw [ha x hx,qdpGcMulZero])
    have hDC : gcConstaClosed κ D := by
      intro a ha x hx
      obtain ⟨y,hy,rfl⟩ := qdpGcShiftSurjOn hκ hClosed x hx
      rw [qdpGcHermShiftInvariant κ hκ]
      exact ha y hy
    have hDg : g∈D := by
      intro a ha
      have hz := hCE ha 0 (Nat.zero_le _)
      rwa [qdpGcShiftZero] at hz
    exact (hgen ▸ qdpGcGeneratedSubset hDL hDC hDg : C⊆D) hv u hu

theorem qdpProveConstaSelfOrthogonality : claim_13 := by
  intro m κ g C _ hκ hLin hClosed hgen _
  exact qdpGcHermCriterion κ hκ g C hLin hClosed hgen


lemma qptAddSelf {I : Type*} (w : GcWord I) : w+w=0 := by
  funext i
  exact gcTraceAddSelf (w i)

lemma qptTraceSymm {I : Type*} [Fintype I] (u v : GcWord I) :
    gcTraceDot u v = gcTraceDot v u := by
  unfold gcTraceDot
  apply Finset.sum_congr rfl
  intro i _
  unfold gcTracePair
  ring

lemma qptTraceAddLeft {I : Type*} [Fintype I] (u v w : GcWord I) :
    gcTraceDot (u+v) w = gcTraceDot u w + gcTraceDot v w := by
  rw [qptTraceSymm _ w, gcDotAdd, qptTraceSymm w u, qptTraceSymm w v]

lemma qptDualAdd {I : Type*} [Fintype I] {C : Set (GcWord I)} :
    gcAdditive (gcDual C) := by
  refine ⟨?_,?_⟩
  · intro v _
    rw [qptTraceSymm, gcTraceRightZero]
  · intro u hu v hv w hw
    change gcTraceDot (u+v) w = 0
    rw [qptTraceAddLeft, hu _ hw, hv _ hw, add_zero]

lemma qptDualFinset {n : ℕ} (C : Finset (GcWord (Fin n))) :
    gcAsSet (gbDual C) = gcDual (gcAsSet C) := by
  ext w
  exact gbMemDual

lemma qptDualDual {n : ℕ} (C : Finset (GcWord (Fin n))) (hC : gcAdditive (gcAsSet C)) :
    gcDual (gcDual (gcAsSet C)) = gcAsSet C := by
  have hA : gbAdditive C := hC
  have hB : gbAdditive (gbDual C) := by
    change gcAdditive (gcAsSet (gbDual C))
    rw [qptDualFinset]
    exact qptDualAdd
  have hCard := gbDualCardAll C hA
  have hCard' := gbDualCardAll (gbDual C) hB
  rw [← qptDualFinset, ← qptDualFinset]
  have hSub : C ⊆ gbDual (gbDual C) := by
    intro u hu
    apply gbMemDual.mpr
    intro v hv
    have he := (gbMemDual.mp hv) u hu
    change gcTraceDot v u = 0 at he
    change gcTraceDot u v = 0
    rwa [qptTraceSymm]
  have hPos : 0 < (gbDual C).card := Finset.card_pos.mpr ⟨0,hB.1⟩
  have hEq : C.card = (gbDual (gbDual C)).card := by
    apply Nat.eq_of_mul_eq_mul_right hPos
    rw [hCard, mul_comm, hCard']
  exact congrArg gcAsSet (Finset.eq_of_subset_of_card_le hSub hEq.ge).symm

def qptPlotEmbedding (n : ℕ) : (GcWord (Fin n) × GcWord (Fin n)) ↪
    GcWord (Fin n ⊕ Fin n) where
  toFun p := gcJoin p.1 (p.1+p.2)
  inj' := by
    intro p q h
    have he := congrArg gcLeft h
    change p.1=q.1 at he
    have hf := congrArg gcRight h
    change p.1+p.2=q.1+q.2 at hf
    rw [he] at hf
    exact Prod.ext he (add_left_cancel hf)

def qptPlot (n : ℕ) (A B : Finset (GcWord (Fin n))) : Finset (GcWord (Fin n ⊕ Fin n)) :=
  (A.product B).map (qptPlotEmbedding n)

lemma qptPlotMem {n : ℕ} (A B : Finset (GcWord (Fin n))) (w : GcWord (Fin n ⊕ Fin n)) :
    w ∈ qptPlot n A B ↔ gcLeft w ∈ A ∧ gcLeft w + gcRight w ∈ B := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,hmem,rfl⟩ := Finset.mem_map.mp h
    have hv := (Finset.mem_product.mp hmem).2
    change u ∈ A ∧ u+(u+v) ∈ B
    rw [← add_assoc,qptAddSelf,zero_add]
    exact ⟨(Finset.mem_product.mp hmem).1,hv⟩
  · rintro ⟨hu,hv⟩
    apply Finset.mem_map.mpr
    refine ⟨(gcLeft w,gcLeft w+gcRight w),Finset.mem_product.mpr ⟨hu,hv⟩,?_⟩
    change gcJoin (gcLeft w) (gcLeft w+(gcLeft w+gcRight w)) = w
    rw [← add_assoc,qptAddSelf,zero_add,gcJoinSplit]

lemma qptPairing {n : ℕ} (w : GcWord (Fin n ⊕ Fin n)) (a b : GcWord (Fin n)) :
    gcTraceDot w (gcJoin a (a+b)) =
      gcTraceDot (gcLeft w+gcRight w) a + gcTraceDot (gcRight w) b := by
  rw [gcDotSplit,qptTraceAddLeft]
  change gcTraceDot (gcLeft w) a + gcTraceDot (gcRight w) (a+b) = _
  rw [gcDotAdd, add_assoc]

lemma qptDualPlotMem {n : ℕ} (A B : Finset (GcWord (Fin n))) (hA : 0∈A) (hB : 0∈B)
    (w : GcWord (Fin n ⊕ Fin n)) :
    w ∈ gcDual (gcAsSet (qptPlot n A B)) ↔
      gcRight w ∈ gcDual (gcAsSet B) ∧ gcLeft w + gcRight w ∈ gcDual (gcAsSet A) := by
  constructor
  · intro h
    constructor
    · intro b hb
      have hm : gcJoin 0 (0+b) ∈ qptPlot n A B := Finset.mem_map.mpr ⟨(0,b),Finset.mem_product.mpr ⟨hA,hb⟩,rfl⟩
      have he := h (gcJoin 0 (0+b)) hm
      change gcTraceDot w (gcJoin 0 (0+b)) = 0 at he
      rwa [qptPairing,gcTraceRightZero,zero_add] at he
    · intro a ha
      have hm : gcJoin a (a+0) ∈ qptPlot n A B := Finset.mem_map.mpr ⟨(a,0),Finset.mem_product.mpr ⟨ha,hB⟩,rfl⟩
      have he := h (gcJoin a (a+0)) hm
      change gcTraceDot w (gcJoin a (a+0)) = 0 at he
      rwa [qptPairing,gcTraceRightZero,add_zero] at he
  · rintro ⟨hr,hd⟩ x hx
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_map.mp hx
    have ⟨ha,hb⟩ := Finset.mem_product.mp hab
    change gcTraceDot w (gcJoin a (a+b)) = 0
    rw [qptPairing,hd a ha,hr b hb,add_zero]

lemma qptWeightTriangle {I : Type*} [Fintype I] (u v : GcWord I) :
    gcWeight (u+v) ≤ gcWeight u + gcWeight v := by
  simp only [gcWeightIndicator,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hu : u i=0 <;> by_cases hv : v i=0
  · simp [Pi.add_apply,hu,hv]
  · simp [Pi.add_apply,hu,hv]
  · simp [Pi.add_apply,hu,hv]
  · simp only [hu,hv,ne_eq,not_false_eq_true,if_true]
    split <;> omega

lemma qptPureRelabel {I J : Type*} [Fintype I] [Fintype J] (E : I ≃ J)
    (C : Finset (GcWord I)) (d : ℕ)
    (h : gcMinOf (gcDual (gcAsSet C)) d) :
    gcMinOf (gcDual (gcAsSet (C.map (gcRelabelWord E).toEmbedding))) d := by
  let R := gcRelabelWord E
  let T := C.map R.toEmbedding
  have eq (u : GcWord I) : R u ∈ gcDual (gcAsSet T) ↔ u ∈ gcDual (gcAsSet C) := by
    constructor
    · intro hn x hx
      have he := hn (R x) (Finset.mem_map.mpr ⟨x,hx,rfl⟩)
      exact (gcRelabelTrace E u x).symm.trans he
    · intro hn x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
      exact (gcRelabelTrace E u y).trans (hn y hy)
  have rz : R 0 = 0 := rfl
  obtain ⟨⟨x,hx,hne,hw⟩,hle⟩ := h
  constructor
  · refine ⟨R x,(eq _).2 hx,?_,(gcRelabelWeight E x).trans hw⟩
    intro hz
    exact hne (R.injective (hz.trans rz.symm))
  · intro y hy hn
    obtain ⟨x,rfl⟩ := R.surjective y
    rw [gcRelabelWeight E x]
    exact hle x ((eq _).1 hy) (fun h => hn (h ▸ rz))

def qptPrintedDoubledCode : Prop :=
  ∀ (n k₁ k₂ d₁ d₂ δ : ℕ) (C₁ C₂ : Finset (GcWord (Fin n))),
    gcCodeOn k₁ d₁ C₁ → gcMinOf (gcDual (gcAsSet C₁)) d₁ →
    gcCodeOn k₂ d₂ C₂ → gcMinOf (gcDual (gcAsSet C₂)) d₂ →
    C₁ ⊆ C₂ → gcMinOf (gcAsSet C₂) δ →
    ∃ C : Finset (GcWord (Fin (2*n))), gcCodeOn (k₁-k₂) (min (2*d₁) δ) C ∧
      gcMinOf (gcDual (gcAsSet C)) (min (2*d₁) δ)

set_option maxHeartbeats 3000000 in
theorem qptProvePrintedDoubledCode : qptPrintedDoubledCode := by
  classical
  intro n k₁ k₂ d₁ d₂ δ C₁ C₂ h₁ hmin₁ h₂ _ hsub hmin₂
  obtain ⟨hk₁,ha₁,ho₁,hc₁,_,_⟩ := h₁
  obtain ⟨hk₂,ha₂,ho₂,hc₂,_,_⟩ := h₂
  simp only [Fintype.card_fin] at hk₁ hk₂ hc₁ hc₂
  have hk : k₂≤k₁ := by
    have hle := Finset.card_le_card hsub
    rw [hc₁,hc₂] at hle
    have he := (Nat.pow_le_pow_iff_right (by decide : 1<2)).1 hle
    omega
  let A := gbDual C₂
  let T := qptPlot n A C₁
  let d := min (2*d₁) δ
  have hA : gcAsSet A = gcDual (gcAsSet C₂) := qptDualFinset C₂
  have hAA : gcAdditive (gcAsSet A) := by rw [hA]; exact qptDualAdd
  have zoA : 0 ∈ A := hAA.1
  have zo1 : 0 ∈ C₁ := ha₁.1
  have hb : gcDual (gcAsSet A) = gcAsSet C₂ := by
    rw [hA]
    exact qptDualDual C₂ ha₂
  have dual (w : GcWord (Fin n ⊕ Fin n)) :
      w ∈ gcDual (gcAsSet T) ↔
        gcRight w ∈ gcDual (gcAsSet C₁) ∧ gcLeft w+gcRight w ∈ gcAsSet C₂ := by
    change w ∈ gcDual (gcAsSet (qptPlot n A C₁)) ↔ _
    rw [qptDualPlotMem A C₁ zoA zo1, hb]
  have hC₂D₁ : gcAsSet C₂ ⊆ gcDual (gcAsSet C₁) :=
    fun {_} h w hw => ho₂ h w (hsub hw)
  have hA₁ : gcAsSet A ⊆ gcDual (gcAsSet C₁) := by
    rw [hA]
    exact fun {_} u w hw => u w (hsub hw)
  have hmin : gcMinOf (gcDual (gcAsSet T)) d := by
    constructor
    · by_cases hh : 2*d₁ ≤ δ
      · obtain ⟨x,hx,hne,hw⟩ := hmin₁.1
        refine ⟨gcJoin x x,(dual _).2 ⟨hx,?_⟩,?_,?_⟩
        · change x+x ∈ gcAsSet C₂
          rw [qptAddSelf]
          exact ha₂.1
        · intro h
          exact hne (congrArg gcLeft h)
        · rw [gcWeightSplit]
          change gcWeight x + gcWeight x = d
          simp [d,min_eq_left hh,hw,two_mul]
      · obtain ⟨x,hx,hne,hw⟩ := hmin₂.1
        refine ⟨gcJoin 0 x,(dual _).2 ⟨hC₂D₁ hx,?_⟩,?_,?_⟩
        · change 0+x ∈ gcAsSet C₂
          simpa using hx
        · intro h
          exact hne (congrArg gcRight h)
        · rw [gcWeightSplit]
          change gcWeight (0 : GcWord (Fin n)) + gcWeight x = d
          simp [gcWeightZero,d,min_eq_right (by omega : δ≤2*d₁),hw]
    · intro w hw hz
      obtain ⟨hr,hs⟩ := (dual _).1 hw
      by_cases hdiff : gcLeft w+gcRight w=0
      · have he : gcLeft w=gcRight w := by
          have t := congrArg (fun y => y+gcRight w) hdiff
          rwa [add_assoc,qptAddSelf,add_zero,zero_add] at t
        have hne : gcRight w ≠ 0 := by
          intro h
          apply hz
          rw [← gcJoinSplit w,he,h]
          funext i
          cases i <;> rfl
        have hlow := hmin₁.2 _ hr hne
        rw [gcWeightSplit,he]
        exact (min_le_left _ _).trans (by omega)
      · have hlow := hmin₂.2 _ hs hdiff
        rw [gcWeightSplit]
        exact (min_le_right _ _).trans (hlow.trans (qptWeightTriangle _ _))
  have hzT : (0 : GcWord (Fin n ⊕ Fin n)) ∈ T := by
    apply (qptPlotMem A C₁ 0).2
    refine ⟨zoA,?_⟩
    change (0 : GcWord (Fin n)) + 0 ∈ C₁
    simpa only [add_zero] using zo1
  have hcode : gcCodeOn (k₁-k₂) d T := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · simp only [Fintype.card_sum,Fintype.card_fin]
      omega
    · constructor
      · exact hzT
      · intro x hx y hy
        obtain ⟨hx₁,hx₂⟩ := (qptPlotMem A C₁ x).1 hx
        obtain ⟨hy₁,hy₂⟩ := (qptPlotMem A C₁ y).1 hy
        have he :
            gcLeft (x+y)+gcRight (x+y) = (gcLeft x+gcRight x)+(gcLeft y+gcRight y) := by
          change (gcLeft x+gcLeft y)+(gcRight x+gcRight y) = _
          abel
        exact (qptPlotMem A C₁ _).2 ⟨hAA.2 _ hx₁ _ hy₁,he ▸ ha₁.2 _ hx₂ _ hy₂⟩
    · intro w hw
      obtain ⟨hl,hd⟩ := (qptPlotMem A C₁ w).1 hw
      have hh : gcLeft w+(gcLeft w+gcRight w)=gcRight w := by
        rw [← add_assoc,qptAddSelf,zero_add]
      have hr := (qptDualAdd (C := gcAsSet C₁)).2 _ (hA₁ hl) _ (hC₂D₁ (hsub hd))
      exact (dual _).2 ⟨hh ▸ hr,hsub hd⟩
    · have hAc : A.card = 2^(2*n-(n-k₂)) := (qcoreProveDualCount n (n-k₂) C₂ ha₂ hc₂).2.2
      have he : 2*n-(n-k₂)+(n-k₁) = n+n-(k₁-k₂) := by omega
      change ((A.product C₁).map (qptPlotEmbedding n)).card =
        2^(Fintype.card (Fin n ⊕ Fin n)-(k₁-k₂))
      rw [Finset.card_map]
      change (A ×ˢ C₁).card = _
      rw [Finset.card_product,hAc,hc₁,Fintype.card_sum,Fintype.card_fin,←pow_add,he]
    · intro w hw hout
      exact hmin.2 _ hw (fun h => hout (h.symm ▸ hzT))
    · intro h
      have heq : C₂=C₁ := by
        apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
        rw [hc₁,hc₂]
        have hkk : k₁=k₂ := by omega
        rw [hkk]
      have eh : gcDual (gcAsSet T) = gcAsSet T := by
        ext w
        change w ∈ gcDual (gcAsSet T) ↔ w ∈ qptPlot n A C₁
        rw [dual,qptPlotMem]
        constructor
        · rintro ⟨hr,hs⟩
          have hs' : gcLeft w+gcRight w ∈ gcAsSet C₁ := heq ▸ hs
          refine ⟨?_,hs'⟩
          have hd := (qptDualAdd (C := gcAsSet C₁)).2 _ (ho₁ hs') _ hr
          have ht : (gcLeft w+gcRight w)+gcRight w=gcLeft w := by rw [add_assoc,qptAddSelf,add_zero]
          have hl := ht ▸ hd
          change gcLeft w ∈ gcAsSet A
          rw [hA,heq]
          exact hl
        · rintro ⟨hl,hs⟩
          have hl' : gcLeft w ∈ gcDual (gcAsSet C₁) := hA₁ hl
          have hh : gcLeft w+(gcLeft w+gcRight w)=gcRight w := by
            rw [← add_assoc,qptAddSelf,zero_add]
          exact ⟨hh ▸ (qptDualAdd (C := gcAsSet C₁)).2 _ hl' _ (ho₁ hs), hsub hs⟩
      exact ⟨eh,eh ▸ hmin⟩
  let E : Fin n ⊕ Fin n ≃ Fin (2*n) :=
    finSumFinEquiv.trans (finCongr (by omega))
  exact ⟨T.map (gcRelabelWord E).toEmbedding,gcRelabelCode E hcode,qptPureRelabel E T d hmin⟩



noncomputable def qdpColumnMap {K V E I : Type} [Field K] [AddCommMonoid V] [Module K V]
    [AddCommGroup E] [Module K E] (L : V →ₗ[K] (I → E)) (s : Finset I) : V →ₗ[K] (s → E) :=
  LinearMap.pi fun j : s => (LinearMap.proj j.val).comp L

theorem qdpColumnExtendSurjective {K V E I : Type} [Field K] [AddCommMonoid V] [Module K V]
    [AddCommGroup E] [Module K E] [DecidableEq I] (L : V →ₗ[K] (I → E)) (s : Finset I) (i : I)
    (hi : i∉s) (hsurj : Function.Surjective (qdpColumnMap L s))
    (hiSurj : Function.Surjective (fun v : LinearMap.ker (qdpColumnMap L s) => L v i)) :
    Function.Surjective (qdpColumnMap L (insert i s)) := by
  intro y
  obtain ⟨u,hu⟩ := hsurj (fun j => y ⟨j,Finset.mem_insert_of_mem j.property⟩)
  let j0 : (insert i s : Finset I) := ⟨i,Finset.mem_insert_self i s⟩
  obtain ⟨v,hv⟩ := hiSurj (y j0-L u i)
  refine ⟨u+v.val,?_⟩
  funext j
  change L (u+v.val) j.val=y j
  rw [map_add,Pi.add_apply]
  rcases Finset.mem_insert.mp j.property with hj|hj
  · have hh : j=j0 := Subtype.ext hj
    rw [hh]
    change L u i+L v i=y j0
    change L v i = y j0 - L u i at hv
    rw [hv]
    abel
  · have hV := congrFun (LinearMap.mem_ker.mp v.property) (⟨j.val,hj⟩ : s)
    change L v.val j.val=0 at hV
    exact (by rw [hV,add_zero]; exact congrFun hu ⟨j.val,hj⟩)

theorem qdpMaxColumns {K V E I : Type} [Field K] [AddCommMonoid V] [Module K V]
    [AddCommGroup E] [Module K E] [Finite I] (L : V →ₗ[K] (I → E)) :
    ∃ s : Finset I, Function.Surjective (qdpColumnMap L s) ∧
      ∀ i∉s, ¬ Function.Surjective (fun v : LinearMap.ker (qdpColumnMap L s) => L v i) := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  let sets := (Finset.univ : Finset (Finset I)).filter (fun s => Function.Surjective (qdpColumnMap L s))
  have hempty : (∅ : Finset I)∈sets := by
    simp only [sets,Finset.mem_filter,Finset.mem_univ,true_and]
    exact fun y => ⟨0,by funext j; exact False.elim (Finset.notMem_empty _ j.property)⟩
  obtain ⟨s,hs,hmax⟩ := Finset.exists_max_image sets Finset.card ⟨∅,hempty⟩
  have hsurj := (Finset.mem_filter.mp hs).2
  refine ⟨s,hsurj,fun i hi hgood => ?_⟩
  have hins : insert i s∈sets := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,qdpColumnExtendSurjective L s i hi hsurj hgood⟩
  have hc := hmax (insert i s) hins
  rw [Finset.card_insert_of_notMem hi] at hc
  omega

theorem qdpBinaryPivotColumns {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
    [Finite I] (L : V →ₗ[K] (I → K)) (hL : Function.Injective L) :
    ∃ s : Finset I, Function.Bijective (qdpColumnMap L s) := by
  classical
  obtain ⟨s,hs,hmax⟩ := qdpMaxColumns L
  refine ⟨s,?_,hs⟩
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro v hv
  change v∈LinearMap.ker (qdpColumnMap L s) at hv
  by_contra hzero
  have hLz : L v≠0 := fun h => hzero (hL (by simpa using h))
  have hi : ∃ i, L v i≠0 := by
    by_contra! h
    exact hLz (funext h)
  obtain ⟨i,hi⟩ := hi
  have hs' : i∉s := by
    intro him
    exact hi (congrFun (LinearMap.mem_ker.mp hv) (⟨i,him⟩ : s))
  apply hmax i hs'
  intro t
  let z : LinearMap.ker (qdpColumnMap L s) := ⟨v,hv⟩
  refine ⟨(t/L v i)•z,?_⟩
  change L ((t/L v i)•v) i=t
  rw [map_smul,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hi]




noncomputable def qdpAdditiveSubmodule {n : ℕ} (C : gbWords n) (h : gbAdditive C) :
    Submodule (ZMod 2) (gbWord n) where
  carrier := C
  zero_mem' := h.1
  add_mem' := fun hu hv => h.2 _ hu _ hv
  smul_mem' := by
    intro a u hu
    have ha : a=0 ∨ a=1 := by decide +revert
    rcases ha with rfl|rfl
    · simpa using h.1
    · simpa using hu

noncomputable def qdpSymSwap : gbSym ≃ₗ[ZMod 2] gbSym where
  toEquiv := Equiv.prodComm _ _
  map_add' := by decide
  map_smul' := by decide

noncomputable def qdpSymShear : gbSym ≃ₗ[ZMod 2] gbSym where
  toFun v := (v.1,v.1+v.2)
  invFun v := (v.1,v.1+v.2)
  left_inv := by decide
  right_inv := by decide
  map_add' := by decide
  map_smul' := by decide

theorem qdpSymAnyNonzeroToOne (a : gbSym) (ha : a≠0) :
    ∃ A : gbSym ≃ₗ[ZMod 2] gbSym, A a=(1,0) := by
  have h : a=(1,0) ∨ a=(0,1) ∨ a=(1,1) := by
    exact (by decide : ∀ a : gbSym, a≠0 → a=(1,0) ∨ a=(0,1) ∨ a=(1,1)) a ha
  rcases h with rfl|rfl|rfl
  · exact ⟨LinearEquiv.refl _ _,rfl⟩
  · exact ⟨qdpSymSwap,rfl⟩
  · exact ⟨qdpSymShear,rfl⟩

theorem qdpProperSymbolRangeOnAxis {V : Type} [AddCommMonoid V] [Module (ZMod 2) V]
    (L : V →ₗ[ZMod 2] gbSym) (hL : ¬ Function.Surjective L) :
    ∃ A : gbSym ≃ₗ[ZMod 2] gbSym, ∀ v, (A (L v)).2=0 := by
  classical
  by_cases hz : ∀ v, L v=0
  · exact ⟨LinearEquiv.refl _ _,fun v => by simp [hz v]⟩
  push Not at hz
  obtain ⟨a,ha⟩ := hz
  obtain ⟨A,hA⟩ := qdpSymAnyNonzeroToOne (L a) ha
  refine ⟨A,?_⟩
  intro v
  by_cases h0 : L v=0
  · simp [h0]
  by_cases h1 : L v=L a
  · rw [h1,hA]
  apply False.elim
  apply hL
  intro t
  have exhaust : t=0 ∨ t=L a ∨ t=L v ∨ t=L a+L v :=
    (by decide : ∀ (p q z : gbSym), p≠0 → q≠0 → q≠p → z=0 ∨ z=p ∨ z=q ∨ z=p+q)
      (L a) (L v) t ha h0 h1
  rcases exhaust with rfl|rfl|rfl|rfl
  · exact ⟨0,map_zero _⟩
  · exact ⟨a,rfl⟩
  · exact ⟨v,rfl⟩
  · exact ⟨a+v,map_add _ _ _⟩

noncomputable def qdpFirstScalar : gbSym →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.fst _ _ _

noncomputable def qdpSecondScalar : gbSym →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.snd _ _ _

def qdpNonPivot {n : ℕ} (s : Finset (Fin n)) := {j : Fin n // j∉s}

noncomputable def qdpResidualBinary {n : ℕ} (s : Finset (Fin n))
    (E : qdpNonPivot s → gbSym ≃ₗ[ZMod 2] gbSym) (V : Submodule (ZMod 2) (gbWord n)) :
    LinearMap.ker (qdpColumnMap V.subtype s) →ₗ[ZMod 2] (qdpNonPivot s → ZMod 2) :=
  LinearMap.pi fun i => qdpFirstScalar.comp ((E i).toLinearMap.comp
    ((LinearMap.proj i.val).comp (V.subtype.comp (LinearMap.ker (qdpColumnMap V.subtype s)).subtype)))

theorem qdpResidualBinaryInjective {n : ℕ} (s : Finset (Fin n))
    (E : qdpNonPivot s → gbSym ≃ₗ[ZMod 2] gbSym) (V : Submodule (ZMod 2) (gbWord n))
    (hE : ∀ (i : qdpNonPivot s) (u : LinearMap.ker (qdpColumnMap V.subtype s)),
      (E i (u.val.val i.val)).2=0) :
    Function.Injective (qdpResidualBinary s E V) := by
  classical
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  funext j
  by_cases hj : j∈s
  · have hx := congrFun (LinearMap.mem_ker.mp x.property) (⟨j,hj⟩ : s)
    have hy := congrFun (LinearMap.mem_ker.mp y.property) (⟨j,hj⟩ : s)
    exact hx.trans hy.symm
  · let i : qdpNonPivot s := ⟨j,hj⟩
    apply (E i).injective
    apply Prod.ext
    · exact congrFun h i
    · exact (hE i x).trans (hE i y).symm

noncomputable def qdpWholeSystematicProjection {n : ℕ} (s : Finset (Fin n))
    (E : qdpNonPivot s → gbSym ≃ₗ[ZMod 2] gbSym) (V : Submodule (ZMod 2) (gbWord n))
    (t : Finset (qdpNonPivot s)) : V →ₗ[ZMod 2] ((s → gbSym) × (t → ZMod 2)) :=
  (qdpColumnMap V.subtype s).prod
    (LinearMap.pi fun i : t => qdpFirstScalar.comp ((E i.val).toLinearMap.comp
      ((LinearMap.proj i.val.val).comp V.subtype)))

theorem qdpWholeProjectionBijective {n : ℕ} (s : Finset (Fin n))
    (E : qdpNonPivot s → gbSym ≃ₗ[ZMod 2] gbSym) (V : Submodule (ZMod 2) (gbWord n))
    (t : Finset (qdpNonPivot s))
    (hs : Function.Surjective (qdpColumnMap V.subtype s))
    (ht : Function.Bijective (qdpColumnMap (qdpResidualBinary s E V) t)) :
    Function.Bijective (qdpWholeSystematicProjection s E V t) := by
  constructor
  · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro u hu
    have h₁ : qdpColumnMap V.subtype s u=0 := congrArg Prod.fst hu
    have h₂ : (qdpWholeSystematicProjection s E V t u).2=0 := congrArg Prod.snd hu
    let x : LinearMap.ker (qdpColumnMap V.subtype s) := ⟨u,h₁⟩
    have h₃ : qdpColumnMap (qdpResidualBinary s E V) t x=0 := h₂
    have hx : x=0 := ht.1 (by rwa [map_zero])
    exact congrArg Subtype.val hx
  · intro z
    obtain ⟨u,hu⟩ := hs z.1
    let v := (qdpWholeSystematicProjection s E V t u).2
    obtain ⟨x,hx⟩ := ht.2 (z.2-v)
    refine ⟨u+x.val,?_⟩
    rw [map_add,Prod.ext_iff,Prod.fst_add,Prod.snd_add]
    constructor
    · change qdpColumnMap V.subtype s u+qdpColumnMap V.subtype s x.val=z.1
      rw [hu,LinearMap.mem_ker.mp x.property,add_zero]
    · change v+qdpColumnMap (qdpResidualBinary s E V) t x=z.2
      rw [hx]
      abel


noncomputable def qdpPivotBits {S T : Type} {k₀ k₁ : ℕ}
    (left : S ≃ Fin k₀) (middle : T ≃ Fin k₁) :
    ((S → gbSym) × (T → ZMod 2)) ≃ₗ[ZMod 2] (gbCanonicalRows k₀ k₁ → ZMod 2) where
  toFun b
    | .inl i => (b.1 (left.symm i)).1
    | .inr (.inl i) => (b.1 (left.symm i)).2
    | .inr (.inr j) => b.2 (middle.symm j)
  invFun v :=
    (fun i => (v (.inl (left i)),v (.inr (.inl (left i)))),fun j => v (.inr (.inr (middle j))))
  left_inv := by
    intro z
    simp only [Equiv.symm_apply_apply]
  right_inv := by
    intro v
    funext i
    rcases i with i|i
    · change v (.inl (left (left.symm i)))=v (.inl i)
      rw [Equiv.apply_symm_apply]
    · rcases i with i|i
      · change v (.inr (.inl (left (left.symm i))))=v (.inr (.inl i))
        rw [Equiv.apply_symm_apply]
      · change v (.inr (.inr (middle (middle.symm i))))=v (.inr (.inr i))
        rw [Equiv.apply_symm_apply]
  map_add' := by
    intro x y
    funext i
    rcases i with i|i
    · rfl
    · rcases i with i|i <;> rfl
  map_smul' := by
    intro a x
    funext i
    rcases i with i|i
    · rfl
    · rcases i with i|i <;> rfl

noncomputable def qdpWordEquiv {n : ℕ} (s : Finset (Fin n))
    (E : qdpNonPivot s → gbSym ≃ₗ[ZMod 2] gbSym) : gbWord n ≃ₗ[ZMod 2] gbWord n :=
  LinearEquiv.piCongrRight (fun i => if h : i∈s then LinearEquiv.refl _ _ else E ⟨i,h⟩)

theorem qdpWordEquiv_left {n : ℕ} (s : Finset (Fin n))
    (E : qdpNonPivot s → gbSym ≃ₗ[ZMod 2] gbSym) (w : gbWord n) (i : s) :
    qdpWordEquiv s E w i.val=w i.val := by
  change (if h : i.val∈s then LinearEquiv.refl _ _ else E ⟨i.val,h⟩) (w i.val)=w i.val
  rw [dite_eq_left i.property]
  rfl

theorem qdpWordEquiv_right {n : ℕ} (s : Finset (Fin n))
    (E : qdpNonPivot s → gbSym ≃ₗ[ZMod 2] gbSym) (w : gbWord n) (i : qdpNonPivot s) :
    qdpWordEquiv s E w i.val=E i (w i.val) := by
  change (if h : i.val∈s then LinearEquiv.refl _ _ else E ⟨i.val,h⟩) (w i.val)=E i (w i.val)
  rw [dite_eq_right i.property]
  rfl

noncomputable def qdpWordEquivAction {n : ℕ} (s : Finset (Fin n))
    (E : qdpNonPivot s → gbSym ≃ₗ[ZMod 2] gbSym) : gbCodeAction n :=
  ⟨Equiv.refl _,fun i =>
    let L : gbSym ≃ₗ[ZMod 2] gbSym := if h : i∈s then LinearEquiv.refl _ _ else E ⟨i,h⟩
    ⟨L.toEquiv,L.map_zero⟩⟩

theorem qdpWordEquivAction_apply {n : ℕ} (s : Finset (Fin n))
    (E : qdpNonPivot s → gbSym ≃ₗ[ZMod 2] gbSym) (w : gbWord n) :
    gbAct (qdpWordEquivAction s E) w=qdpWordEquiv s E w := rfl

def qdpRowDelta {R : Type} [DecidableEq R] (r : R) : R → ZMod 2 :=
  fun j => if j=r then 1 else 0

theorem qdpExpandOnDeltas {R : Type} [DecidableEq R] [Fintype R] (z : R → ZMod 2) :
    (∑ i : R, z i • qdpRowDelta i)=z := by
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp [qdpRowDelta]
  · intro i hi hij
    simp [qdpRowDelta,Ne.symm hij]
  · simp

theorem qdpMatrixGeneratesImage {R : Type} [Fintype R] [DecidableEq R] {n : ℕ}
    (C : gbWords n) (hC : gbAdditive C)
    (T : gbWord n ≃ₗ[ZMod 2] gbWord n)
    (B : qdpAdditiveSubmodule C hC ≃ₗ[ZMod 2] (R → ZMod 2)) (w : gbWord n) :
    w∈C ↔ T w∈gbSpanRows (fun i : R => T (B.symm (qdpRowDelta i)).val) := by
  classical
  let row := fun i : R => T (B.symm (qdpRowDelta i)).val
  let f := T.toLinearMap.comp ((qdpAdditiveSubmodule C hC).subtype.comp B.symm.toLinearMap)
  have hsum (x : R → ZMod 2) : (∑ i, if x i=0 then 0 else row i)=f x := by
    have hs (i : R) : (if x i=0 then 0 else row i)=x i • row i := by
      have hx : x i=0 ∨ x i=1 := (by decide : ∀ a : ZMod 2, a=0 ∨ a=1) _
      rcases hx with hx|hx <;> simp [hx]
    calc
      _ = ∑ i, x i • row i := Finset.sum_congr rfl (fun i _ => hs i)
      _ = ∑ i, f (x i • qdpRowDelta i) := Finset.sum_congr rfl (fun i _ => (f.map_smul _ _).symm)
      _ = f _ := (map_sum f _ _).symm
      _ = f x := by rw [qdpExpandOnDeltas]
  unfold gbSpanRows
  rw [Finset.mem_image]
  constructor
  · intro h
    let u : qdpAdditiveSubmodule C hC := ⟨w,h⟩
    refine ⟨B u,?_,(hsum (B u)).trans ?_⟩
    · exact @Finset.mem_univ (R → ZMod 2)
        (@Pi.instFintype R (fun _ => ZMod 2) (fun a b => Classical.propDecidable (a=b))
          ‹Fintype R› (fun _ => inferInstance)) (B u)
    · change T (B.symm (B u)).val=T w
      rw [LinearEquiv.symm_apply_apply]
  · rintro ⟨x,_,hx⟩
    have hz := T.injective ((hsum x).symm.trans hx)
    rw [← hz]
    exact (B.symm x).property




theorem qdpProveAdditiveCanonicalMatrix : gbCore21 := by
  classical
  unfold gbCore21
  intro n k C hC hk
  let V := qdpAdditiveSubmodule C hC
  obtain ⟨s,hs,hmax⟩ := qdpMaxColumns V.subtype
  let D := (qdpColumnMap V.subtype s).ker
  have hE (i : qdpNonPivot s) : ∃ E : gbSym ≃ₗ[ZMod 2] gbSym,
      ∀ u : D, (E (u.val.val i.val)).2=0 := by
    let L : D →ₗ[ZMod 2] gbSym := (LinearMap.proj i.val).comp (V.subtype.comp D.subtype)
    exact qdpProperSymbolRangeOnAxis L (hmax i.val i.property)
  choose E hE using hE
  letI : Finite (qdpNonPivot s) := inferInstanceAs (Finite {i : Fin n // i∉s})
  obtain ⟨t,ht⟩ := qdpBinaryPivotColumns (K:=ZMod 2) (V:=D) (qdpResidualBinary s E V)
    (qdpResidualBinaryInjective s E V hE)
  let M := {j : qdpNonPivot s // j∉t}
  letI : Fintype M := Fintype.ofFinite M
  let k₀ := s.card
  let k₁ := t.card
  let m := Fintype.card M
  let e₀ : s ≃ Fin k₀ := s.equivFin
  let e₁ : t ≃ Fin k₁ := t.equivFin
  let e₂ : M ≃ Fin m := Fintype.equivFin M
  let lt : (t : Type) ⊕ M ≃ qdpNonPivot s := Equiv.sumCompl (fun j : qdpNonPivot s => j∈t)
  let ls : (s : Type) ⊕ qdpNonPivot s ≃ Fin n := Equiv.sumCompl (fun j : Fin n => j∈s)
  let colSource : gbCanonicalIndex k₀ k₁ m ≃ Fin n :=
    (e₀.symm.sumCongr ((e₁.symm.sumCongr e₂.symm).trans lt)).trans ls
  let cols := colSource.symm
  let P := qdpWholeSystematicProjection s E V t
  let L := LinearEquiv.ofBijective P (qdpWholeProjectionBijective s E V t hs ht)
  let Q := qdpPivotBits e₀ e₁
  let B := L.trans Q
  let T := qdpWordEquiv s E
  let v (r : gbCanonicalRows k₀ k₁) := B.symm (qdpRowDelta r)
  let row (r : gbCanonicalRows k₀ k₁) := T (v r).val
  have hp (r : gbCanonicalRows k₀ k₁) : P (v r)=Q.symm (qdpRowDelta r) := by
    apply Q.injective
    change B (B.symm (qdpRowDelta r))=Q (Q.symm (qdpRowDelta r))
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  have hleft (r : gbCanonicalRows k₀ k₁) (j : Fin k₀) :
      row r (colSource (.inl j))=(qdpRowDelta r (.inl j),qdpRowDelta r (.inr (.inl j))) := by
    change T (v r).val (e₀.symm j).val=_
    unfold T
    rw [qdpWordEquiv_left s E (v r).val (e₀.symm j)]
    have h := congrArg (fun z : (s → gbSym) × (t → ZMod 2) => z.1 (e₀.symm j)) (hp r)
    change (v r).val (e₀.symm j).val =
       (qdpRowDelta r (.inl (e₀ (e₀.symm j))),qdpRowDelta r (.inr (.inl (e₀ (e₀.symm j))))) at h
    simpa only [Equiv.apply_symm_apply] using h
  have hfirst (r : gbCanonicalRows k₀ k₁) (j : Fin k₁) :
      (row r (colSource (.inr (.inl j)))).1=qdpRowDelta r (.inr (.inr j)) := by
    change (T (v r).val (e₁.symm j).val.val).1=_
    unfold T
    rw [qdpWordEquiv_right s E (v r).val (e₁.symm j).val]
    have h := congrArg (fun z : (s → gbSym) × (t → ZMod 2) => z.2 (e₁.symm j)) (hp r)
    change (E (e₁.symm j).val ((v r).val (e₁.symm j).val.val)).1 =
        qdpRowDelta r (.inr (.inr (e₁ (e₁.symm j)))) at h
    simpa only [Equiv.apply_symm_apply] using h
  have hbottom (i : Fin k₁) (j : qdpNonPivot s) :
      (row (.inr (.inr i)) j.val).2=0 := by
    let r : gbCanonicalRows k₀ k₁ := .inr (.inr i)
    have hD : v r ∈ D := by
      apply LinearMap.mem_ker.mpr
      funext u
      change (v r).val u.val = (0,0)
      have h := congrArg (fun z : (s → gbSym) × (t → ZMod 2) => z.1 u) (hp r)
      change (v r).val u.val =
        (qdpRowDelta r (.inl (e₀ u)),qdpRowDelta r (.inr (.inl (e₀ u)))) at h
      simpa [r,qdpRowDelta] using h
    change (T (v r).val j.val).2=0
    unfold T
    rw [qdpWordEquiv_right s E (v r).val j]
    exact hE j ⟨v r,hD⟩
  let A₁ i j := row (.inl i) (colSource (.inr (.inr j)))
  let A₂ i j := row (.inr (.inl i)) (colSource (.inr (.inr j)))
  let B₁ i j := (row (.inl i) (colSource (.inr (.inl j)))).2
  let B₂ i j := (row (.inr (.inl i)) (colSource (.inr (.inl j)))).2
  let B₃ i j := (row (.inr (.inr i)) (colSource (.inr (.inr j)))).1
  have hm (r : gbCanonicalRows k₀ k₁) (c : gbCanonicalIndex k₀ k₁ m) :
      row r (colSource c)=gbCanonicalEntry A₁ A₂ B₁ B₂ B₃ r c := by
    rcases r with i|r
    · rcases c with j|c
      · rw [hleft]
        by_cases h : i=j <;> simp [qdpRowDelta,gbCanonicalEntry,h,Ne.symm]
      · rcases c with j|j
        · apply Prod.ext
          · simpa [qdpRowDelta,gbCanonicalEntry,gbOmegaSym] using hfirst (.inl i) j
          · rfl
        · rfl
    · rcases r with i|i
      · rcases c with j|c
        · rw [hleft]
          by_cases h : i=j <;> simp [qdpRowDelta,gbCanonicalEntry,h,Ne.symm]
        · rcases c with j|j
          · apply Prod.ext
            · simpa [qdpRowDelta,gbCanonicalEntry,gbOmegaSym] using hfirst (.inr (.inl i)) j
            · rfl
          · rfl
      · rcases c with j|c
        · rw [hleft]
          simp [qdpRowDelta,gbCanonicalEntry]
        · rcases c with j|j
          · apply Prod.ext
            · have h := hfirst (.inr (.inr i)) j
              by_cases hne : i=j <;> simpa [qdpRowDelta,gbCanonicalEntry,hne,Ne.symm] using h
            · have hc : colSource (.inr (.inl j))=(e₁.symm j).val.val := rfl
              rw [hc]
              by_cases heq : i=j <;>
                simpa [gbCanonicalEntry,heq] using hbottom i (e₁.symm j).val
          · exact Prod.ext rfl (hbottom i (e₂.symm j).val)
  have hr : row=(fun i j => gbCanonicalEntry A₁ A₂ B₁ B₂ B₃ i (cols j)) := by
    funext i j
    have h := hm i (cols j)
    rwa [Equiv.apply_symm_apply] at h
  letI : Fintype V := Finset.Subtype.fintype C
  have hV : Fintype.card V=C.card := Fintype.card_coe C
  have hk' : 2^k=2^(2*k₀+k₁) := calc
    _ = Fintype.card V := hk.symm.trans hV.symm
    _ = Fintype.card (gbCanonicalRows k₀ k₁ → ZMod 2) := Fintype.card_congr B.toEquiv
    _ = _ := by rw [Fintype.card_fun,ZMod.card]; simp [two_mul,Nat.add_assoc]
  have hn : n=k₀+k₁+m := by
    have h := Fintype.card_congr cols
    simpa [Nat.add_assoc] using h
  refine ⟨k₀,k₁,m,pow_right_injective₀ (by decide : (0:ℕ)<2) (by decide) hk',hn,
    cols,A₁,A₂,B₁,B₂,B₃,?_⟩
  refine ⟨qdpWordEquivAction s E,fun w => ?_⟩
  rw [qdpWordEquivAction_apply,← hr]
  exact qdpMatrixGeneratesImage C hC T B w



theorem qdpPlusComm (u v : gtWord) : gtPlus u v=gtPlus v u :=
  Prod.ext (Nat.xor_comm _ _) (Nat.xor_comm _ _)

theorem qdpPlusAssoc (u v w : gtWord) : gtPlus (gtPlus u v) w=gtPlus u (gtPlus v w) :=
  Prod.ext (Nat.xor_assoc _ _ _) (Nat.xor_assoc _ _ _)

@[simp] theorem qdpPlusZero (u : gtWord) : gtPlus u (0,0)=u := by
  rcases u with ⟨a,b⟩; simp [gtPlus]

@[simp] theorem qdpZeroPlus (u : gtWord) : gtPlus (0,0) u=u := by
  rw [qdpPlusComm,qdpPlusZero]

@[simp] theorem qdpPlusSelf (u : gtWord) : gtPlus u u=(0,0) := by
  rcases u with ⟨a,b⟩; simp [gtPlus]

theorem qdpSpanSnoc (A : List gtWord) (a : gtWord) :
    gtSpan (A++[a])=(gtSpan A)++(gtSpan A).map (gtPlus a) := by
  simp [gtSpan,List.foldl_append]

theorem qdpSpanZero (M : List gtWord) : (0,0)∈gtSpan M := by
  induction M using List.reverseRecOn with
  | nil => simp [gtSpan]
  | append_singleton M a ih =>
    rw [qdpSpanSnoc]
    exact List.mem_append_left _ ih

theorem qdpSpanAdd (M : List gtWord) {u v : gtWord} (hu : u∈gtSpan M) (hv : v∈gtSpan M) :
    gtPlus u v∈gtSpan M := by
  induction M using List.reverseRecOn generalizing u v with
  | nil =>
    have eu : u=(0,0) := by simpa [gtSpan] using hu
    have ev : v=(0,0) := by simpa [gtSpan] using hv
    subst u; subst v; simpa using qdpSpanZero []
  | append_singleton M a ih =>
    simp only [qdpSpanSnoc,List.mem_append,List.mem_map] at hu hv ⊢
    rcases hu with hu|⟨u,hu,rfl⟩ <;> rcases hv with hv|⟨v,hv,rfl⟩
    · exact Or.inl (ih hu hv)
    · refine Or.inr ⟨gtPlus u v,ih hu hv,?_⟩
      rw [← qdpPlusAssoc,qdpPlusComm a u,qdpPlusAssoc]
    · exact Or.inr ⟨gtPlus u v,ih hu hv,(qdpPlusAssoc _ _ _).symm⟩
    · refine Or.inl ?_
      have e : gtPlus (gtPlus a u) (gtPlus a v)=gtPlus u v := by
        rw [qdpPlusComm a u,qdpPlusAssoc,← qdpPlusAssoc a a,qdpPlusSelf,qdpZeroPlus]
      rw [e]
      exact ih hu hv

theorem qdpRowMemSpan {M : List gtWord} {a : gtWord} (h : a∈M) : a∈gtSpan M := by
  induction M using List.reverseRecOn with
  | nil => simp at h
  | append_singleton M b ih =>
    rw [qdpSpanSnoc]
    rcases List.mem_append.mp h with h|h
    · exact List.mem_append_left _ (ih h)
    · have hb : a=b := by simpa using h
      subst b
      exact List.mem_append_right _ (List.mem_map.mpr ⟨(0,0),qdpSpanZero M,qdpPlusZero _⟩)

theorem qdpSpanClosure {f : gtWord → Prop} {M : List gtWord} (h0 : f (0,0))
    (hadd : ∀ u v, f u → f v → f (gtPlus u v)) (hM : ∀ u∈M, f u) {x : gtWord}
    (hx : x∈gtSpan M) : f x := by
  induction M using List.reverseRecOn generalizing x with
  | nil =>
    have e : x=(0,0) := by simpa [gtSpan] using hx
    rwa [e]
  | append_singleton M a ih =>
    rw [qdpSpanSnoc] at hx
    have hrows u (hu : u∈M) := hM u (List.mem_append_left _ hu)
    rcases List.mem_append.mp hx with hx|hx
    · exact ih hrows hx
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      exact hadd a v (hM a (List.mem_append_right _ (by simp))) (ih hrows hv)

theorem qdpTraceXor (n : Nat) (u v w : gtWord) :
    gtTr n u (gtPlus v w)=gtTr n u v ^^^ gtTr n u w := by
  simp only [gtTr,gtPlus,Nat.and_xor_distrib_left,gtParityXor,Nat.xor_assoc]
  congr 1
  rw [← Nat.xor_assoc,Nat.xor_comm (gtParity n (u.1 &&& w.2)),Nat.xor_assoc]

theorem qdpSpanOrtho (n : Nat) (u : gtWord) {M : List gtWord}
    (h : ∀ w∈M, gtTr n u w=0) {w : gtWord} (hw : w∈gtSpan M) :
    gtTr n u w=0 :=
  qdpSpanClosure (f:=fun w => gtTr n u w=0)
    (by simp [gtTr,gtParityZeroWord])
    (fun v w hv hw => by rw [qdpTraceXor,hv,hw]; rfl) h hw

theorem qdpTraceComm (n : Nat) (u v : gtWord) : gtTr n u v=gtTr n v u := by
  unfold gtTr
  rw [Nat.and_comm u.1,Nat.and_comm u.2,Nat.xor_comm]

theorem qdpMemSpanMono {A B : List gtWord} (h : ∀ a∈A, a∈B) {w : gtWord}
    (hw : w∈gtSpan A) : w∈gtSpan B :=
  qdpSpanClosure (qdpSpanZero B) (fun _ _ => qdpSpanAdd B) (fun a ha => qdpRowMemSpan (h a ha)) hw

def qdpBlockLow (n : Nat) (w : gtWord) : gtWord := (w.1 % 2^n,w.2 % 2^n)
def qdpBlockHigh (n : Nat) (w : gtWord) : gtWord := (w.1 / 2^n,w.2 / 2^n)

theorem qdpTraceSplit (n m : Nat) (u v : gtWord) :
    gtTr (n+m) u v=gtTr n (qdpBlockLow n u) (qdpBlockLow n v) ^^^
      gtTr m (qdpBlockHigh n u) (qdpBlockHigh n v) := by
  unfold gtTr
  rw [gtParity_split,← gtParity_mod_pow n ((u.1 &&& v.2) ^^^ (u.2 &&& v.1))]
  simp only [qdpBlockLow,qdpBlockHigh,Nat.xor_div_two_pow,Nat.and_div_two_pow,
    Nat.xor_mod_two_pow,Nat.and_mod_two_pow]

theorem qdpWeightSplit (n m : Nat) (w : gtWord) :
    gtWeight (n+m) w=gtWeight n (qdpBlockLow n w)+gtWeight m (qdpBlockHigh n w) := by
  induction n generalizing w with
  | zero => simp [qdpBlockHigh,gtWeight]
  | succ n ih =>
    obtain ⟨a,b⟩ := w
    rw [Nat.succ_add]
    simp only [gtWeight]
    rw [ih]
    simp only [qdpBlockLow,qdpBlockHigh,Nat.pow_succ,Nat.mod_mul_left_div_self,
      Nat.mod_mul_left_mod,Nat.div_div_eq_div_mul]
    rw [Nat.mul_comm 2 (2^n),add_assoc]


abbrev qdpSmall (n : ℕ) (u : gtWord) : Prop := u.1<2^n ∧ u.2<2^n

theorem qdpLowSmall (n : ℕ) (w : gtWord) : qdpSmall n (qdpBlockLow n w) :=
  ⟨Nat.mod_lt _ (Nat.two_pow_pos _),Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem qdpSmallPlus {n : ℕ} {u v : gtWord} (hu : qdpSmall n u) (hv : qdpSmall n v) :
    qdpSmall n (gtPlus u v) := ⟨Nat.xor_lt_two_pow hu.1 hv.1,Nat.xor_lt_two_pow hu.2 hv.2⟩

theorem qdpLowPlus (n : ℕ) (u v : gtWord) :
    qdpBlockLow n (gtPlus u v)=gtPlus (qdpBlockLow n u) (qdpBlockLow n v) :=
  Prod.ext Nat.xor_mod_two_pow Nat.xor_mod_two_pow

theorem qdpHighPlus (n : ℕ) (u v : gtWord) :
    qdpBlockHigh n (gtPlus u v)=gtPlus (qdpBlockHigh n u) (qdpBlockHigh n v) :=
  Prod.ext Nat.xor_div_two_pow Nat.xor_div_two_pow

theorem qdpHighHigh (n m : ℕ) (w : gtWord) :
    qdpBlockHigh m (qdpBlockHigh n w)=qdpBlockHigh (n+m) w := by
  simp [qdpBlockHigh,Nat.div_div_eq_div_mul,← Nat.pow_add]

theorem qdpTraceLeftZero (n : ℕ) (v : gtWord) : gtTr n (0,0) v=0 := by
  simp [gtTr,gtParityZeroWord]

def qdpJoin (n : ℕ) (u v : gtWord) : gtWord :=
  (u.1+2^n*v.1,u.2+2^n*v.2)

theorem qdpJoinLow (n : ℕ) {u : gtWord} (hu : qdpSmall n u) (v : gtWord) :
    qdpBlockLow n (qdpJoin n u v)=u :=
  Prod.ext (by simp [qdpBlockLow,qdpJoin,Nat.mod_eq_of_lt hu.1])
    (by simp [qdpBlockLow,qdpJoin,Nat.mod_eq_of_lt hu.2])

theorem qdpJoinHigh (n : ℕ) {u : gtWord} (hu : qdpSmall n u) (v : gtWord) :
    qdpBlockHigh n (qdpJoin n u v)=v :=
  Prod.ext (by simp [qdpBlockHigh,qdpJoin,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hu.1]) (by simp [qdpBlockHigh,qdpJoin,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hu.2])

theorem qdpJoinSplit (n : ℕ) (w : gtWord) :
    qdpJoin n (qdpBlockLow n w) (qdpBlockHigh n w)=w :=
  Prod.ext (by simpa only [qdpJoin,qdpBlockLow,qdpBlockHigh,add_comm] using Nat.div_add_mod w.1 (2^n))
    (by simpa only [qdpJoin,qdpBlockLow,qdpBlockHigh,add_comm] using Nat.div_add_mod w.2 (2^n))

theorem qdpJoinPlus (n : ℕ) {u u' : gtWord} (hu : qdpSmall n u) (hu' : qdpSmall n u')
    (v v' : gtWord) :
    gtPlus (qdpJoin n u v) (qdpJoin n u' v') = qdpJoin n (gtPlus u u') (gtPlus v v') := by
  conv_lhs => rw [← qdpJoinSplit n (gtPlus _ _)]
  rw [qdpLowPlus,qdpHighPlus,qdpJoinLow _ hu _,qdpJoinLow _ hu' _,
    qdpJoinHigh _ hu _,qdpJoinHigh _ hu' _]

def qdpEmbed (i : ℕ) (u : gtWord) : gtWord := (u.1 <<< (5*i),u.2 <<< (5*i))

theorem qdpEmbedPlus (i : ℕ) (u v : gtWord) :
    qdpEmbed i (gtPlus u v)=gtPlus (qdpEmbed i u) (qdpEmbed i v) :=
  Prod.ext Nat.shiftLeft_xor_distrib Nat.shiftLeft_xor_distrib

@[simp] theorem qdpEmbedZero (i : ℕ) : qdpEmbed i (0,0)=(0,0) := by simp [qdpEmbed]

theorem qdpJoinAsPlus {u : gtWord} (hu : qdpSmall 5 u) (v : gtWord) :
    qdpJoin 5 u v=gtPlus u (qdpEmbed 1 v) := by
  have h0 : qdpSmall 5 (0,0) := by decide
  have e := qdpJoinPlus 5 hu h0 (0,0) v
  simpa [qdpJoin,Nat.shiftLeft_eq,Nat.mul_comm,qdpEmbed] using e.symm

theorem qdpEmbedCompose (i j : ℕ) (u : gtWord) :
    qdpEmbed i (qdpEmbed j u)=qdpEmbed (j+i) u := by
  simp [qdpEmbed,Nat.shiftLeft_eq,Nat.mul_add,Nat.pow_add,Nat.mul_assoc]

def qdpMerge : List gtWord → gtWord
  | [] => (0,0)
  | u::L => qdpJoin 5 u (qdpMerge L)

def qdpSlices : ℕ → gtWord → List gtWord
  | 0, _ => []
  | n+1, w => qdpBlockLow 5 w :: qdpSlices n (qdpBlockHigh 5 w)

theorem qdpMergeSlices (n : ℕ) (w : gtWord) (hw : qdpSmall (5*n) w) :
    qdpMerge (qdpSlices n w)=w := by
  induction n generalizing w with
  | zero =>
    obtain ⟨a,b⟩ := w
    change a<1 ∧ b<1 at hw
    change ((0,0) : gtWord)=(a,b)
    exact Prod.ext (by simp; omega) (by simp; omega)
  | succ n ih =>
    have hz : qdpSmall (5*n) (qdpBlockHigh 5 w) := by
      have e : 2^(5*(n+1))=32*2^(5*n) := by
        rw [Nat.mul_add,Nat.pow_add,Nat.mul_one,Nat.mul_comm]
      rw [qdpSmall,e] at hw
      exact ⟨(Nat.div_lt_iff_lt_mul (by decide : 0<32)).mpr (by simpa [Nat.mul_comm] using hw.1),
        (Nat.div_lt_iff_lt_mul (by decide : 0<32)).mpr (by simpa [Nat.mul_comm] using hw.2)⟩
    simp only [qdpSlices,qdpMerge,ih _ hz,qdpJoinSplit]

theorem qdpSlicesWeight (n : ℕ) (w : gtWord) :
    gtWeight (5*n) w=((qdpSlices n w).map (gtWeight 5)).sum := by
  induction n generalizing w with
  | zero => simp [qdpSlices,gtWeight]
  | succ n ih =>
    have e : 5*(n+1)=5+5*n := by omega
    rw [e,qdpWeightSplit,ih]
    rfl

theorem qdpMergePlusLists {A B : List gtWord} (h : List.Forall₂ (fun a b => qdpSmall 5 a ∧ qdpSmall 5 b) A B) :
    gtPlus (qdpMerge A) (qdpMerge B)=qdpMerge (List.zipWith gtPlus A B) := by
  induction h with
  | nil => rfl
  | @cons a b A B hab _ ih =>
    rw [qdpMerge,qdpMerge,qdpJoinPlus 5 hab.1 hab.2,ih]
    rfl

theorem qdpMergeEmbeddedRows {M : List gtWord}
    (L : List gtWord) (i : ℕ)
    (hs : ∀ w∈L, qdpSmall 5 w)
    (hm : ∀ (j : ℕ) (hj : j<L.length), qdpEmbed (i+j) (L[j]'hj)∈gtSpan M) :
    qdpEmbed i (qdpMerge L)∈gtSpan M := by
  induction L generalizing i with
  | nil => simpa [qdpMerge] using qdpSpanZero M
  | cons a L ih =>
    rw [qdpMerge,qdpJoinAsPlus (hs a (by simp)),qdpEmbedPlus,qdpEmbedCompose,Nat.add_comm 1 i]
    apply qdpSpanAdd M
    · have h₀ : 0<(a::L).length := Nat.zero_lt_succ _
      have h := hm (0:ℕ) h₀
      have hhead : (a::L)[0]'h₀=a := rfl
      rw [Nat.add_zero,hhead] at h
      exact h
    · apply ih (i+1) (fun w hw => hs w (List.mem_cons_of_mem _ hw))
      intro j hj
      have h := hm (j+1) (by simpa : j+1 < (a::L).length)
      have e : i+(j+1)=i+1+j := by omega
      rwa [e] at h

theorem qdpTraceEmbedFive (i : ℕ) (hi : i<5) {u : gtWord} (hu : qdpSmall 5 u)
    (w : gtWord) : gtTr 25 (qdpEmbed i u) w =
        gtTr 5 u (qdpBlockLow 5 (qdpBlockHigh (5*i) w)) := by
  have e : 25=5*i+(5+(20-5*i)) := by omega
  have hzero (n : ℕ) : qdpSmall n (0,0) := ⟨Nat.two_pow_pos _,Nat.two_pow_pos _⟩
  have embed : qdpEmbed i u=qdpJoin (5*i) (0,0) u := by
    simp [qdpEmbed,qdpJoin,Nat.shiftLeft_eq,Nat.mul_comm]
  have hl : qdpBlockLow 5 u=u :=
    Prod.ext (Nat.mod_eq_of_lt hu.1) (Nat.mod_eq_of_lt hu.2)
  have hh : qdpBlockHigh 5 u=(0,0) :=
    Prod.ext (Nat.div_eq_of_lt hu.1) (Nat.div_eq_of_lt hu.2)
  calc
    _ = gtTr (5*i+(5+(20-5*i))) (qdpEmbed i u) w := congrArg (fun n => gtTr n (qdpEmbed i u) w) e
    _ = _ := by
      rw [qdpTraceSplit,embed,qdpJoinLow _ (hzero _) _,qdpJoinHigh _ (hzero _) _,
        qdpTraceLeftZero,Nat.zero_xor,qdpTraceSplit,hl,hh,qdpTraceLeftZero,Nat.xor_zero]

theorem qdpSlicesLength (n : ℕ) (w : gtWord) : (qdpSlices n w).length=n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp [qdpSlices,ih]

theorem qdpSlicesGet (n : ℕ) (w : gtWord) (i : ℕ) (hi : i<n) :
    (qdpSlices n w)[i]'(by rwa [qdpSlicesLength]) =
        qdpBlockLow 5 (qdpBlockHigh (5*i) w) := by
  induction n generalizing i w with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [qdpSlices,qdpBlockHigh]
    | succ i =>
      change (qdpSlices n (qdpBlockHigh 5 w))[i]'(by rw [qdpSlicesLength]; omega)=_
      rw [ih _ _ (by omega),qdpHighHigh]
      congr 2
      omega

def qdpReps : List gtWord := [(0,0),(12,24),(24,20),(20,12)]

def qdpChooseRep (w : gtWord) : gtWord :=
  (qdpReps.find? (fun r => (gtSpan gtInnerHamming).contains (gtPlus w r))).getD (0,0)

def qdpClassBound (r : gtWord) : ℕ := if r=(0,0) then 0 else 3

def qdpInnerCheck (w : gtWord) : Bool :=
  !gtInDual 5 gtInnerHamming w ||
    ((qdpReps.contains (qdpChooseRep w) && (gtSpan gtInnerHamming).contains (gtPlus w (qdpChooseRep w))) &&
    decide (qdpClassBound (qdpChooseRep w)≤gtWeight 5 w))

set_option maxRecDepth 14000 in
set_option maxHeartbeats 55000000 in
theorem qdpInnerAll :
    ((List.range 32).all fun a => (List.range 32).all fun b => qdpInnerCheck (a,b))=true := by
  decide

theorem qdpInnerClass (w : gtWord) (hs : qdpSmall 5 w) (hd : gtInDual 5 gtInnerHamming w=true) :
    qdpChooseRep w∈qdpReps ∧ gtPlus w (qdpChooseRep w)∈gtSpan gtInnerHamming ∧
      qdpClassBound (qdpChooseRep w)≤gtWeight 5 w := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp qdpInnerAll _ (List.mem_range.mpr hs.1))
    _ (List.mem_range.mpr hs.2)
  obtain ⟨a,b⟩ := w
  simp only [qdpInnerCheck,hd,Bool.not_true,Bool.false_or,Bool.and_eq_true,
    List.contains_iff_mem,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

def qdpAllClassLists : ℕ → List (List gtWord)
  | 0 => [[]]
  | n+1 => qdpReps.flatMap fun r => (qdpAllClassLists n).map (List.cons r)

theorem qdpAllClassesComplete (L : List gtWord) (h : ∀ r∈L, r∈qdpReps) :
    L∈qdpAllClassLists L.length := by
  induction L with
  | nil => simp [qdpAllClassLists]
  | cons a L ih =>
    apply List.mem_flatMap.mpr
    exact ⟨a,h a (by simp),List.mem_map.mpr ⟨L,ih (fun r hr => h r (List.mem_cons_of_mem _ hr)),rfl⟩⟩

def qdpFigOneOuterStab : List gtWord := gtLineRows (((gtFigure1.take 12).drop 10).map gtPack)
def qdpFigOneOuterDual : List gtWord := gtLineRows ((gtFigure1.drop 10).map gtPack)

def qdpFastDual25 (M : List gtWord) (w : gtWord) : Bool :=
  M.all fun u => gtWideParity 6 1 ((u.1 &&& w.2) ^^^ (u.2 &&& w.1)) == 0

theorem qdpFastDual25Eq (M : List gtWord) (w : gtWord) :
    qdpFastDual25 M w=gtInDual 25 M w := by
  simp only [qdpFastDual25,gtInDual,gtTr,← gtWideParityEq 6 1]

def qdpOuterCheck (L : List gtWord) : Bool :=
  !qdpFastDual25 qdpFigOneOuterStab (qdpMerge L) ||
    ((gtSpan qdpFigOneOuterDual).contains (qdpMerge L) &&
      (decide (9≤(L.map qdpClassBound).sum) || decide (qdpMerge L=(0,0))))

set_option maxRecDepth 14000 in
set_option maxHeartbeats 65000000 in
theorem qdpOuterAll :
    (qdpAllClassLists 5).all qdpOuterCheck=true := by
  decide

theorem qdpOuterClass (L : List gtWord) (hL : L.length=5) (hR : ∀ r∈L, r∈qdpReps)
    (hD : gtInDual 25 qdpFigOneOuterStab (qdpMerge L)=true) :
    qdpMerge L∈gtSpan qdpFigOneOuterDual ∧ (9≤(L.map qdpClassBound).sum ∨ qdpMerge L=(0,0)) := by
  have h := qdpAllClassesComplete L hR
  rw [hL] at h
  have hcheck := List.all_eq_true.mp qdpOuterAll L h
  simpa [qdpOuterCheck,qdpFastDual25Eq,hD,List.contains_iff_mem] using hcheck

theorem qdpEmbedRowsStab (i : Fin 5) (u : gtWord) (hu : u∈gtInnerHamming) :
    qdpEmbed i.val u∈gtFigOneStabilizer := by
  have hc : ((List.range 5).all fun i => gtInnerHamming.all fun u =>
      gtFigOneStabilizer.contains (qdpEmbed i u))=true := by decide
  have h := List.all_eq_true.mp (List.all_eq_true.mp hc _ (List.mem_range.mpr i.isLt)) _ hu
  exact List.contains_iff_mem.mp h

theorem qdpEmbedRowsDual (i : Fin 5) (u : gtWord) (hu : u∈gtInnerHamming) :
    qdpEmbed i.val u∈gtFigOneDual := by
  have hc : ((List.range 5).all fun i => gtInnerHamming.all fun u =>
      gtFigOneDual.contains (qdpEmbed i u))=true := by decide
  have h := List.all_eq_true.mp (List.all_eq_true.mp hc _ (List.mem_range.mpr i.isLt)) _ hu
  exact List.contains_iff_mem.mp h

theorem qdpStabRowsInDual : ∀ u∈gtFigOneStabilizer, u∈gtFigOneDual := by
  intro u hu
  have h : (gtFigOneStabilizer.all gtFigOneDual.contains)=true := by decide
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h u hu)

theorem qdpOuterStabRows : ∀ u∈qdpFigOneOuterStab, u∈gtFigOneStabilizer := by
  intro u hu
  have h : (qdpFigOneOuterStab.all gtFigOneStabilizer.contains)=true := by decide
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h u hu)

theorem qdpOuterDualRows : ∀ u∈qdpFigOneOuterDual, u∈gtFigOneDual := by
  intro u hu
  have h : (qdpFigOneOuterDual.all gtFigOneDual.contains)=true := by decide
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h u hu)

theorem qdpInnerRowsSmall : ∀ u∈gtInnerHamming, qdpSmall 5 u := by
  intro u hu
  have h : (gtInnerHamming.all (fun u => decide (qdpSmall 5 u)))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h u hu)

theorem qdpInnerSpanSmall {u : gtWord} (hu : u∈gtSpan gtInnerHamming) : qdpSmall 5 u :=
  qdpSpanClosure (by decide) (fun _ _ => qdpSmallPlus) qdpInnerRowsSmall hu

theorem qdpRepSmall : ∀ u∈qdpReps, qdpSmall 5 u := by
  intro u hu
  have h : (qdpReps.all (fun u => decide (qdpSmall 5 u)))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h u hu)


theorem qdpFiveBlockInnerClause (w : gtWord) (hD : gtInDual 25 gtFigOneStabilizer w=true)
    (u : gtWord) (hu : u∈qdpSlices 5 w) : qdpSmall 5 u ∧ gtInDual 5 gtInnerHamming u=true := by
  obtain ⟨i,hi,huEq⟩ := List.mem_iff_getElem.mp hu
  rw [qdpSlicesLength] at hi
  rw [qdpSlicesGet 5 w i hi] at huEq
  rw [← huEq]
  refine ⟨qdpLowSmall _ _,List.all_eq_true.mpr (fun a ha => ?_)⟩
  have hh := List.all_eq_true.mp hD _ (qdpEmbedRowsStab ⟨i,hi⟩ a ha)
  have hh' : gtTr 25 (qdpEmbed i a) w=0 := beq_iff_eq.mp hh
  rw [qdpTraceEmbedFive i hi (qdpInnerRowsSmall a ha)] at hh'
  exact beq_iff_eq.mpr hh'

theorem qdpZipReps (W : List gtWord) :
    List.zipWith gtPlus (W.map (fun u => gtPlus u (qdpChooseRep u))) (W.map qdpChooseRep)=W := by
  induction W with
  | nil => rfl
  | cons u W ih =>
    change gtPlus (gtPlus u (qdpChooseRep u)) (qdpChooseRep u) ::
        List.zipWith gtPlus (W.map (fun u => gtPlus u (qdpChooseRep u))) (W.map qdpChooseRep) = u::W
    rw [ih,qdpPlusAssoc,qdpPlusSelf,qdpPlusZero]

theorem qdpRepCorrectionsSum (W : List gtWord)
    (hs : ∀ u∈W, qdpSmall 5 u ∧ gtInDual 5 gtInnerHamming u=true) :
    gtPlus (qdpMerge (W.map (fun u => gtPlus u (qdpChooseRep u))))
           (qdpMerge (W.map qdpChooseRep))=qdpMerge W := by
  have hsmallR u (hu : u∈W) := qdpRepSmall _ (qdpInnerClass u (hs u hu).1 (hs u hu).2).1
  have hf : List.Forall₂ (fun a b => qdpSmall 5 a ∧ qdpSmall 5 b)
      (W.map (fun u => gtPlus u (qdpChooseRep u))) (W.map qdpChooseRep) := by
    induction W with
    | nil => exact .nil
    | cons u W ih =>
      have h := hsmallR u (by simp)
      exact .cons ⟨qdpSmallPlus (hs u (by simp)).1 h,h⟩
        (ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))
          (fun x hx => hsmallR x (List.mem_cons_of_mem _ hx)))
  rw [qdpMergePlusLists hf,qdpZipReps]

theorem qdpRepCorrectionsSpan (W : List gtWord) (hW : W.length=5)
    (hs : ∀ u∈W, qdpSmall 5 u ∧ gtInDual 5 gtInnerHamming u=true) :
    qdpMerge (W.map (fun u => gtPlus u (qdpChooseRep u))) ∈ gtSpan gtFigOneStabilizer := by
  let M := gtFigOneStabilizer
  let L := W.map (fun u => gtPlus u (qdpChooseRep u))
  have hL : L.length=5 := by simp [L,hW]
  have hMem (u : gtWord) (hu : u∈L) : u∈gtSpan gtInnerHamming := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact (qdpInnerClass v (hs v hv).1 (hs v hv).2).2.1
  have h := qdpMergeEmbeddedRows (M:=M) L 0 (fun u hu => qdpInnerSpanSmall (hMem u hu))
    (fun j hj => by
      have hz : j<5 := hL ▸ hj
      have hj' : L[j]∈gtSpan gtInnerHamming := hMem _ (List.getElem_mem hj)
      rw [Nat.zero_add]
      change qdpEmbed j L[j]∈gtSpan gtFigOneStabilizer
      exact qdpSpanClosure (f:=fun u => qdpEmbed j u∈gtSpan gtFigOneStabilizer)
        (by rw [qdpEmbedZero]; exact qdpSpanZero _)
        (fun u v hu hv => by rw [qdpEmbedPlus]; exact qdpSpanAdd _ hu hv)
        (fun u hu => qdpRowMemSpan (qdpEmbedRowsStab ⟨j,hz⟩ u hu)) hj')
  simpa [L,M,qdpEmbed] using h

theorem qdpLowerSum (W : List gtWord)
    (hs : ∀ u∈W, qdpSmall 5 u ∧ gtInDual 5 gtInnerHamming u=true) :
    ((W.map qdpChooseRep).map qdpClassBound).sum ≤ (W.map (gtWeight 5)).sum := by
  induction W with
  | nil => rfl
  | cons u W ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (qdpInnerClass u (hs u (by simp)).1 (hs u (by simp)).2).2.2
      (ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)))

theorem qdpFigureOneAllDual (w : gtWord) (hs : qdpSmall 25 w)
    (hd : gtInDual 25 gtFigOneStabilizer w=true) :
    (gtWeight 25 w<9 → w∈gtSpan gtFigOneStabilizer) ∧ w∈gtSpan gtFigOneDual := by
  let W := qdpSlices 5 w
  let R := W.map qdpChooseRep
  let c := qdpMerge (W.map (fun u => gtPlus u (qdpChooseRep u)))
  let r := qdpMerge R
  have hW : W.length=5 := qdpSlicesLength 5 w
  have hI : ∀ u∈W, qdpSmall 5 u ∧ gtInDual 5 gtInnerHamming u=true :=
    fun u hu => qdpFiveBlockInnerClause w hd u hu
  have hw : gtPlus c r=w := (qdpRepCorrectionsSum W hI).trans (qdpMergeSlices 5 w hs)
  have hc : c∈gtSpan gtFigOneStabilizer := qdpRepCorrectionsSpan W hW hI
  have hr : gtInDual 25 qdpFigOneOuterStab r=true := by
    apply List.all_eq_true.mpr
    intro a ha
    have haStab := qdpOuterStabRows a ha
    have haw : gtTr 25 a w=0 := beq_iff_eq.mp (List.all_eq_true.mp hd _ haStab)
    have haDual := List.all_eq_true.mp gtQF1MatrixChecks.2.2.2.2 _ (qdpStabRowsInDual a haStab)
    have hac : gtTr 25 a c=0 := qdpSpanOrtho 25 a
      (fun x hx => (qdpTraceComm 25 a x).trans
        (beq_iff_eq.mp (List.all_eq_true.mp haDual _ hx))) hc
    rw [← hw,qdpTraceXor,hac,Nat.zero_xor] at haw
    exact beq_iff_eq.mpr haw
  have hR : ∀ u∈R, u∈qdpReps := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact (qdpInnerClass v (hI v hv).1 (hI v hv).2).1
  have H := qdpOuterClass R (by simp [R,hW]) hR hr
  refine ⟨?_,?_⟩
  · intro hshort
    have hmin : (R.map qdpClassBound).sum≤gtWeight 25 w :=
      (qdpLowerSum W hI).trans_eq (qdpSlicesWeight 5 w).symm
    have hz : r=(0,0) := H.2.resolve_left (by omega)
    rw [hz,qdpPlusZero] at hw
    rwa [← hw]
  · rw [← hw]
    exact qdpSpanAdd _ (qdpMemSpanMono qdpStabRowsInDual hc) (qdpMemSpanMono qdpOuterDualRows H.1)

theorem qdpFigureOneActualDual (w : gtWord) (hs : qdpSmall 25 w) :
    gtInDual 25 gtFigOneStabilizer w=true ↔ w∈gtSpan gtFigOneDual := by
  refine ⟨fun hd => (qdpFigureOneAllDual w hs hd).2,?_⟩
  intro hw
  apply List.all_eq_true.mpr
  intro a ha
  apply beq_iff_eq.mpr
  exact qdpSpanOrtho 25 a
    (fun x hx => beq_iff_eq.mp
      (List.all_eq_true.mp (List.all_eq_true.mp gtQF1MatrixChecks.2.2.2.2 _ hx) _ ha)) hw

theorem qdpLowSound (n d : ℕ) {w : gtWord} (hw : w∈gtLow n d) :
    qdpSmall n w ∧ gtWeight n w≤d := by
  induction n generalizing d w with
  | zero =>
    have e : w=(0,0) := by simpa [gtLow] using hw
    subst w
    simp [gtWeight,qdpSmall]
  | succ n ih =>
    cases d with
    | zero =>
      have e : w=(0,0) := by simpa [gtLow] using hw
      subst w
      have hz (i : ℕ) : gtWeight i (0,0)=0 := by
        induction i with
        | zero => rfl
        | succ i ih => simpa [gtWeight] using ih
      simpa [qdpSmall,hz] using (Nat.two_pow_pos (n+1))
    | succ d =>
      rw [gtLow] at hw
      rcases List.mem_append.mp hw with hw|hw
      · obtain ⟨⟨a,b⟩,h,rfl⟩ := List.mem_map.mp hw
        obtain ⟨⟨ha,hb⟩,hW⟩ := ih _ h
        change a<2^n at ha
        change b<2^n at hb
        simp [qdpSmall,gtWeight,Nat.pow_succ,show 2*a/2=a by omega,show 2*b/2=b by omega]
        omega
      · obtain ⟨⟨a,b⟩,h,hm⟩ := List.mem_flatMap.mp hw
        obtain ⟨⟨ha,hb⟩,hW⟩ := ih _ h
        change a<2^n at ha
        change b<2^n at hb
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with rfl|rfl|rfl <;>
          simp [qdpSmall,gtWeight,Nat.pow_succ,show (2*a+1)/2=a by omega,show 2*a/2=a by omega,
            show (2*b+1)/2=b by omega,show 2*b/2=b by omega] <;> omega

theorem qdpFigOneNoShortWord : gtNoBadWords gtFigOneStabilizer 25 1 9=true := by
  apply List.all_eq_true.mpr
  intro w hw
  have hL := qdpLowSound 25 8 hw
  by_cases hd : gtInDual 25 gtFigOneStabilizer w=true
  · have hm := (qdpFigureOneAllDual w hL.1 hd).1 (Nat.lt_succ_of_le hL.2)
    simpa [hd] using (List.contains_iff_mem.mpr hm :
      (gtSpan gtFigOneStabilizer).contains w=true)
  · simp [hd]

theorem qdpFigOneWitness : gtAtDistance gtFigOneStabilizer 25 1 9 (25833472,21389312) := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  change (gtSpan gtFigOneStabilizer).contains (25833472,21389312)=false
  apply Bool.eq_false_iff.mpr
  intro hw
  have hx : gtInDual 25 gtFigOneStabilizer (21389312,13389824)=true := by decide
  have h := qdpSpanOrtho 25 (21389312,13389824)
    (fun a ha => (qdpTraceComm 25 _ a).trans (beq_iff_eq.mp (List.all_eq_true.mp hx _ ha)))
    (List.contains_iff_mem.mp hw)
  have hz : gtTr 25 (21389312,13389824) (25833472,21389312)≠0 := by decide
  exact hz h

theorem qdpProveFigureOne : gtQF1 := by
  rcases gtQF1MatrixChecks with ⟨h₁,h₂,h₃,h₄,h₅⟩
  exact ⟨h₁,h₂,h₃,h₅,by decide,h₄,qdpFigOneNoShortWord,⟨_,qdpFigOneWitness⟩⟩


theorem qdpSpanLength (M : List gtWord) : (gtSpan M).length=2^M.length := by
  induction M using List.reverseRecOn with
  | nil => rfl
  | append_singleton M a ih =>
    simp [qdpSpanSnoc,ih,Nat.pow_succ,Nat.mul_two]

def qdpTraceSeparation (n : ℕ) (M : List gtWord) : Prop :=
  ∀ a∈M, ∃ w, gtTr n w a=1 ∧ ∀ b∈M, b≠a → gtTr n w b=0

theorem qdpSpanNodupFromSeparation (n : ℕ) (M : List gtWord) (hM : M.Nodup)
    (hp : qdpTraceSeparation n M) : (gtSpan M).Nodup := by
  induction M using List.reverseRecOn with
  | nil => decide
  | append_singleton M a ih =>
    have hm := List.nodup_append.mp hM
    have ha : a∉M := fun h => hm.2.2 a h a (by simp) rfl
    have hmp : ∀ b∈M, b∈M++[a] := fun b hb => List.mem_append_left _ hb
    have hN := ih hm.1 (fun b hb => by
      obtain ⟨w,h₁,h₂⟩ := hp b (hmp b hb)
      exact ⟨w,h₁,fun x hx hne => h₂ x (hmp x hx) hne⟩)
    obtain ⟨p,hp₁,hp₂⟩ := hp a (by simp)
    have hzero b (hb : b∈gtSpan M) : gtTr n p b=0 :=
      qdpSpanOrtho n p (fun x hx => hp₂ x (hmp x hx) (fun he => ha (he ▸ hx))) hb
    rw [qdpSpanSnoc,List.nodup_append]
    refine ⟨hN,hN.map (fun u v h => ?_),fun x hx y hy hxy => ?_⟩
    · have e := congrArg (gtPlus a) h
      simpa [← qdpPlusAssoc] using e
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
      have h := hzero x hx
      rw [hxy,qdpTraceXor,hp₁,hzero b hb,Nat.xor_zero] at h
      contradiction

def qdpFigureOneSeparatingWords : List gtWord :=
  [(0,2097152),(0,1048576),(0,65536),(0,32768),(0,2048),(0,1024),(0,64),(0,32),
   (0,2),(0,1),(0,224),(0,7),(0,7399),(2097152,0),(33,10493354),(65536,0),(33,433485),
   (2048,0),(32,240039),(64,0),(32,0),(2,0),(1,0),(32,416),(1,13),(1,236554)]

theorem qdpFigureOneSeparationDual : qdpTraceSeparation 25 gtFigOneDual := by
  let Z := List.zip gtFigOneDual qdpFigureOneSeparatingWords
  have he : Z.map Prod.fst=gtFigOneDual := by decide
  have hcert : (Z.all (fun (a,w) => (gtTr 25 w a == 1) &&
      (gtFigOneDual.all fun b => (b==a) || (gtTr 25 w b==0))))=true := by decide
  intro a ha
  rw [← he] at ha
  obtain ⟨⟨a',w⟩,h,ha'⟩ := List.mem_map.mp ha
  change a'=a at ha'
  subst a'
  have hc := List.all_eq_true.mp hcert _ h
  change ((gtTr 25 w a == 1) &&
    gtFigOneDual.all (fun b => (b==a) || (gtTr 25 w b==0)))=true at hc
  simp only [Bool.and_eq_true] at hc
  refine ⟨w,beq_iff_eq.mp hc.1,fun b hb hne => ?_⟩
  have hB := List.all_eq_true.mp hc.2 _ hb
  simpa [hne] using hB

theorem qdpFigureOneSpansCardinality :
    (gtSpan gtFigOneStabilizer).Nodup ∧ (gtSpan gtFigOneDual).Nodup ∧
    (gtSpan gtFigOneStabilizer).length=2^24 ∧ (gtSpan gtFigOneDual).length=2^26 := by
  have hDual := qdpFigureOneSeparationDual
  have hStab : qdpTraceSeparation 25 gtFigOneStabilizer := by
    intro a ha
    obtain ⟨w,h1,h2⟩ := hDual a (qdpStabRowsInDual a ha)
    exact ⟨w,h1,fun b hb => h2 b (qdpStabRowsInDual b hb)⟩
  refine ⟨qdpSpanNodupFromSeparation 25 _ (by decide) hStab,
    qdpSpanNodupFromSeparation 25 _ (by decide) hDual,(qdpSpanLength _).trans ?_,
    (qdpSpanLength _).trans ?_⟩ <;> rfl

theorem qdpOmegaPlus (u v : gtWord) :
    gtOmega (gtPlus u v)=gtPlus (gtOmega u) (gtOmega v) := by
  apply Prod.ext
  · rfl
  · change (u.1 ^^^ v.1) ^^^ (u.2 ^^^ v.2)=(u.1 ^^^ u.2) ^^^ (v.1 ^^^ v.2)
    simp only [Nat.xor_assoc]
    congr 1
    rw [← Nat.xor_assoc,Nat.xor_comm v.1 u.2,Nat.xor_assoc]

theorem qdpFigureOmegaSquare (u : gtWord) :
    gtOmega (gtOmega u) = gtPlus u (gtOmega u) := by
  apply Prod.ext
  · rfl
  · change u.2 ^^^ (u.1 ^^^ u.2) = u.2 ^^^ (u.1 ^^^ u.2)
    rfl

theorem qdpLineSpanClosedOmega (M : List gtWord) {u : gtWord} (hu : u∈gtSpan (gtLineRows M)) :
    gtOmega u∈gtSpan (gtLineRows M) := by
  apply qdpSpanClosure (f:=fun w => gtOmega w∈gtSpan (gtLineRows M)) _ _ _ hu
  · exact qdpSpanZero _
  · intro a b ha hb
    rw [qdpOmegaPlus]; exact qdpSpanAdd _ ha hb
  · intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact qdpRowMemSpan (List.mem_append_right _ (List.mem_map.mpr ⟨a,ha,rfl⟩))
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      rw [qdpFigureOmegaSquare]
      exact qdpSpanAdd _ (qdpRowMemSpan (List.mem_append_left _ hb))
        (qdpRowMemSpan (List.mem_append_right _ (List.mem_map.mpr ⟨b,hb,rfl⟩)))

theorem qdpFigureOneLinear :
    (∀ u∈gtSpan gtFigOneStabilizer, gtOmega u∈gtSpan gtFigOneStabilizer) ∧
    (∀ u∈gtSpan gtFigOneDual, gtOmega u∈gtSpan gtFigOneDual) :=
  ⟨fun _ => qdpLineSpanClosedOmega _,fun _ => qdpLineSpanClosedOmega _⟩

def qdpFigureOnePrinted : Prop :=
  gtQF1 ∧
  (gtSpan gtFigOneStabilizer).Nodup ∧ (gtSpan gtFigOneDual).Nodup ∧
  (gtSpan gtFigOneStabilizer).length=2^24 ∧ (gtSpan gtFigOneDual).length=2^26 ∧
  (∀ u∈gtSpan gtFigOneStabilizer, gtOmega u∈gtSpan gtFigOneStabilizer) ∧
  (∀ u∈gtSpan gtFigOneDual, gtOmega u∈gtSpan gtFigOneDual) ∧
  ∀ w, qdpSmall 25 w → (gtInDual 25 gtFigOneStabilizer w=true ↔ w∈gtSpan gtFigOneDual)

theorem qdpProveFigureOnePrinted : qdpFigureOnePrinted :=
  ⟨qdpProveFigureOne,qdpFigureOneSpansCardinality.1,qdpFigureOneSpansCardinality.2.1,
    qdpFigureOneSpansCardinality.2.2.1,qdpFigureOneSpansCardinality.2.2.2,
    qdpFigureOneLinear.1,qdpFigureOneLinear.2,qdpFigureOneActualDual⟩


def qdpFiveBaseWords : List (GcWord (Fin 5)) :=
  (gtSpan gtInnerHamming).map fun z i => qfrPackedSymbol z i.val

def qdpFiveBaseCode : Finset (GcWord (Fin 5)) := qdpFiveBaseWords.toFinset

theorem qdpFiveBaseMember (u : GcWord (Fin 5)) : u∈qdpFiveBaseCode ↔ u∈qdpFiveBaseWords :=
  List.mem_toFinset

def qdpFiveDualTest (u : GcWord (Fin 5)) : Bool :=
  decide (3≤gcWeight u) || (!qdpFiveBaseWords.all (fun v => gcTraceDot u v == 0) ||
    qdpFiveBaseWords.contains u)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 140000000 in
theorem qdpFiveBaseDistanceCheck :
    ∀ u : GcWord (Fin 5), qdpFiveDualTest u=true := by decide

theorem qdpFiveBaseCodeValid : gcCodeOn 1 3 qdpFiveBaseCode := by
  have hz : (0 : GcWord (Fin 5))∈qdpFiveBaseCode := by decide
  have hAdd : (qdpFiveBaseWords.all (fun u =>
      qdpFiveBaseWords.all (fun v => qdpFiveBaseWords.contains (u+v))))=true := by decide
  have hSelf : (qdpFiveBaseWords.all (fun u =>
      qdpFiveBaseWords.all (fun v => gcTraceDot u v == 0)))=true := by decide
  refine ⟨by decide,⟨hz,?_⟩,?_,by decide,?_,fun h => False.elim (by omega)⟩
  · intro u hu v hv
    have hu' := (qdpFiveBaseMember u).mp hu
    have hv' := (qdpFiveBaseMember v).mp hv
    exact (qdpFiveBaseMember (u+v)).mpr (List.contains_iff_mem.mp
      (List.all_eq_true.mp (List.all_eq_true.mp hAdd _ hu') _ hv'))
  · intro u hu v hv
    have hu' := (qdpFiveBaseMember u).mp hu
    have hv' := (qdpFiveBaseMember v).mp hv
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hSelf _ hu') _ hv')
  · intro u hu hn
    have hal : (qdpFiveBaseWords.all (fun v => gcTraceDot u v == 0))=true :=
      List.all_eq_true.mpr (fun v hv => beq_iff_eq.mpr (hu v ((qdpFiveBaseMember v).mpr hv)))
    have ho : qdpFiveBaseWords.contains u = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact hn ((qdpFiveBaseMember u).mpr (List.contains_iff_mem.mp h))
    simpa only [qdpFiveDualTest,hal,ho,Bool.not_true,Bool.false_or,Bool.or_false,decide_eq_true_eq]
      using qdpFiveBaseDistanceCheck u

theorem qdpFifteenThreeCode : gcCode 15 3 3 := by
  have h := gcDirectCode (gcDirectCode qdpFiveBaseCodeValid qdpFiveBaseCodeValid) qdpFiveBaseCodeValid
  let E : ((Fin 5 ⊕ Fin 5) ⊕ Fin 5) ≃ Fin 15 :=
    (finSumFinEquiv.sumCongr (Equiv.refl (Fin 5))).trans finSumFinEquiv
  exact ⟨_,gcRelabelCode E h⟩

set_option maxRecDepth 4000 in
theorem qdpNineteenThreeCode : ∃ C : gbWords 19, gbQCode 19 3 3 C := by
  obtain ⟨C,hC⟩ := qfrProvePropagateCodes 15 3 3 (by decide) qdpFifteenThreeCode 19 (by decide)
  have ha : gbAdditive C := hC.2.1
  have horth : gbSelfOrthogonal C := by
    intro u hu
    apply (gbMemDual (C:=C) (w:=u)).mpr
    intro v hv
    change gcTraceDot u v=0
    have hgc : u∈gcDual (gcAsSet C) := hC.2.2.1 hu
    exact hgc v hv
  have hcard : C.card=2^16 := hC.2.2.2.1
  have he : gbWeightEnumerator C 4 0 = (4 : ℚ)^19 := by
    unfold gbWeightEnumerator
    rw [Finset.sum_eq_single 0]
    · simp [gbWeight]
    · intro w hw hn
      rw [zero_pow (fun hz => hn ((gbWeightZero w).1 hz)), mul_zero]
    · intro hn
      exact False.elim (hn ha.1)
  have hdu : (gbDual C).card=2^22 := by
    have h := gbMacWilliams C ha 1 1
    rw [show (1 + 3*1 : ℚ)=4 by norm_num,show (1-1 : ℚ)=0 by norm_num] at h
    have hs (D : gbWords 19) : gbWeightEnumerator D 1 1=(D.card : ℚ) := by
      simp [gbWeightEnumerator]
    rw [he,hcard,hs] at h
    have hcq : ((gbDual C).card : ℚ)=2^22 := by
      norm_num at h ⊢
      linarith
    exact_mod_cast hcq
  refine ⟨C,by decide,by decide,ha,horth,hcard,hdu,?_⟩
  intro u hu hnot
  have hgc : u∈gcDual (gcAsSet C) := by
    intro v hv
    change gbDot u v=0
    exact (gbMemDual (C:=C) (w:=u)).mp hu v hv
  exact hC.2.2.2.2.1 u hgc hnot

theorem qdpRefuteSevenImpossible : ¬ qfrSevenImpossible := by
  intro h
  exact h 19 3 3 (by decide) qdpNineteenThreeCode



noncomputable def claim_1 : Prop := qcoreThm1

theorem prove_claim_1 : claim_1 := qcoreProveStabilizerCode

noncomputable def claim_2 : Prop := qgPrintedFieldToQuantum

theorem prove_claim_2 : claim_2 := qgProvePrintedFieldToQuantum

noncomputable def claim_25 : Prop := qcoreThm1b

theorem prove_claim_25 : claim_25 := qcoreProveEigenspaceCorrection

noncomputable def claim_27 : Prop := qcoreLemma1

theorem prove_claim_27 : claim_27 := qcoreProveQuantumCorrection

noncomputable def claim_12 : Prop := qptPrintedDoubledCode

theorem prove_claim_12 : claim_12 := qptProvePrintedDoubledCode

theorem prove_claim_13 : claim_13 := qdpProveConstaSelfOrthogonality

noncomputable def claim_16 : Prop := gbClaim16

theorem prove_claim_16 : claim_16 := gbProve16

noncomputable def claim_17 : Prop := gbClaim17

noncomputable def claim_18 : Prop := gbClaim18

noncomputable def claim_19 : Prop := gbClaim19

noncomputable def claim_20 : Prop := gbClaim20

noncomputable def claim_21 : Prop := gbClaim21

theorem prove_claim_21 : claim_21 := gbProve21

noncomputable def claim_22 : Prop := gbClaim22

theorem prove_claim_22 : claim_22 := gbProve22

noncomputable def claim_23 : Prop := gbClaim23

theorem prove_claim_23 : claim_23 := gbProve23

noncomputable def claim_24 : Prop := gbClaim24

noncomputable def claim_28 : Prop := qdpFigureOnePrinted

theorem prove_claim_28 : claim_28 := qdpProveFigureOnePrinted

noncomputable def claim_29 : Prop := gtQF2

theorem prove_claim_29 : claim_29 := gtProveQF2

noncomputable def claim_30 : Prop := gtQB1

noncomputable def claim_31 : Prop := gtQB2




noncomputable def claim_34 : Prop := qcorePauliBasis

theorem prove_claim_34 : claim_34 := qcoreProvePauliBasis

noncomputable def claim_35 : Prop := qcoreSymplectic

theorem prove_claim_35 : claim_35 := qcoreProveSymplectic

noncomputable def claim_36 : Prop := qcoreClassical

theorem prove_claim_36 : claim_36 := qcoreProveClassical

noncomputable def claim_37 : Prop := qcoreErrorGroup

theorem prove_claim_37 : claim_37 := qcoreProveErrorGroup

noncomputable def claim_38 : Prop := qcoreCommutation

theorem prove_claim_38 : claim_38 := qcoreProveCommutation

noncomputable def claim_40 : Prop := qcoreCentralizer

theorem prove_claim_40 : claim_40 := qcoreProveCentralizer

noncomputable def claim_39 : Prop := qcoreIso

theorem prove_claim_39 : claim_39 := qcoreProveIso

noncomputable def claim_41 : Prop := qcsPrintedEigenspaces

theorem prove_claim_41 : claim_41 := qcsProvePrintedEigenspaces

noncomputable def claim_42 : Prop := gclPrintedCubeAndCoefficientRing

theorem prove_claim_42 : claim_42 := gclProveCubeAndCoefficientRing

noncomputable def claim_43 : Prop := gclPrintedComplexClifford

theorem refute_claim_43 : ¬ claim_43 := gclRefutePrintedComplexClifford

noncomputable def claim_44 : Prop := gclPrintedCliffordReal

noncomputable def claim_45 : Prop := gclPrintedGateGeneration

theorem refute_claim_45 : ¬ claim_45 := gclRefutePrintedGateGeneration

noncomputable def claim_46 : Prop := gclCliffordEncoding



noncomputable def claim_56 : Prop := qcorePureField

theorem prove_claim_56 : claim_56 := qcoreProvePureField

noncomputable def claim_57 : Prop := gbCore19

theorem prove_claim_57 : claim_57 := gbProveCore19

noncomputable def claim_58 : Prop := gbCore20

theorem prove_claim_58 : claim_58 := gbProveCore20

noncomputable def claim_59 : Prop := gbCore21

theorem prove_claim_59 : claim_59 := qdpProveAdditiveCanonicalMatrix

noncomputable def claim_53 : Prop := qcoreField

theorem prove_claim_53 : claim_53 := qcoreProveField

noncomputable def claim_54 : Prop := qcorePhi

theorem prove_claim_54 : claim_54 := qcoreProvePhi

noncomputable def claim_55 : Prop := qcoreDualCount

theorem prove_claim_55 : claim_55 := qcoreProveDualCount

noncomputable def claim_66 : Prop := gcExtraDirect

theorem prove_claim_66 : claim_66 := gcProveExtraDirect

noncomputable def claim_67 : Prop := gtFirstSixCode

theorem prove_claim_67 : claim_67 := gtProveFirstSixCode

noncomputable def claim_68 : Prop := gtSecondSixCode

theorem prove_claim_68 : claim_68 := gtProveSecondSixCode



noncomputable def claim_70 : Prop := gtSixClassification


noncomputable def claim_72 : Prop := gtSecondViaConcatenation

theorem prove_claim_72 : claim_72 := gtProveSecondViaConcatenation

noncomputable def claim_73 : Prop := gcExtraDistanceOne

theorem prove_claim_73 : claim_73 := gcProveDistanceOne

noncomputable def claim_74 : Prop := gcExtraDistanceTwo

theorem prove_claim_74 : claim_74 := gcProveDistanceTwo

noncomputable def claim_75 : Prop := gcExtraClassicalHammingFamily

theorem refute_claim_75 : ¬ claim_75 := gcRefuteClassicalHammingFamily

noncomputable def claim_76 : Prop := gcExtraQuantumHammingFamily

theorem refute_claim_76 : ¬ claim_76 := gcRefuteQuantumHammingFamily

noncomputable def claim_77 : Prop := gcExtraHamming5Generator

theorem prove_claim_77 : claim_77 := gcProveHamming5Generator

noncomputable def claim_78 : Prop := gcExtraHamming21Divisibility

theorem prove_claim_78 : claim_78 := gcProveHamming21Divisibility

noncomputable def claim_79 : Prop := gcExtraConstaLinear

theorem prove_claim_79 : claim_79 := gcProveExtraConstaLinear

noncomputable def claim_80 : Prop := gtEightCode

theorem prove_claim_80 : claim_80 := gtProveEightCode

noncomputable def claim_81 : Prop := gtElevenCode

theorem prove_claim_81 : claim_81 := gtProveElevenCode

noncomputable def claim_82 : Prop := gtNoteITwelveCode

theorem prove_claim_82 : claim_82 := gtProveNoteITwelve

noncomputable def claim_83 : Prop := gtNoteIFourteenCode

theorem prove_claim_83 : claim_83 := gtProveNoteIFourteen

noncomputable def claim_84 : Prop := gtNoteIConstructed

theorem prove_claim_84 : claim_84 := gtProveNoteIConstructed

noncomputable def claim_85 : Prop := gbEPR

theorem prove_claim_85 : claim_85 := gbProveEPR





noncomputable def claim_88 : Prop := gbNoCode18

theorem prove_claim_88 : claim_88 := gbProveNoCode18

noncomputable def claim_89 : Prop := gtDodecaMatrixClaim

theorem prove_claim_89 : claim_89 := gtProveDodecaMatrix

noncomputable def claim_90 : Prop := gtDodecaIsoClaim

theorem prove_claim_90 : claim_90 := gtProveDodecaIso

noncomputable def claim_91 : Prop := gtHexaWeightData

theorem prove_claim_91 : claim_91 := gtProveHexaWeightData

noncomputable def claim_92 : Prop := gtPeriodSixStatement

theorem prove_claim_92 : claim_92 := gtProvePrintedPeriodSix

noncomputable def claim_93 : Prop := qfrConcatImpurity

theorem prove_claim_93 : claim_93 := qfrProveConcatImpurity

noncomputable def claim_94 : Prop := qfrHammingSphere

theorem prove_claim_94 : claim_94 := qfrProveHammingSphere

noncomputable def claim_95 : Prop := qfrSimplexLinear

theorem prove_claim_95 : claim_95 := qfrProveSimplexLinear

noncomputable def claim_96 : Prop := qfrPropagateCodes

theorem prove_claim_96 : claim_96 := qfrProvePropagateCodes

noncomputable def claim_97 : Prop := qfrPurityConjecture

noncomputable def claim_98 : Prop := qfrPurityN50




noncomputable def claim_102 : Prop := qfrConditional30


noncomputable def claim_104 : Prop := qfrNoShortK1

theorem prove_claim_104 : claim_104 := qfrProveNoShortK1

noncomputable def claim_105 : Prop := qfrSevenImpossible

theorem refute_claim_105 : ¬ claim_105 := qdpRefuteSevenImpossible

noncomputable def claim_106 : Prop := qfrLength24Even

theorem prove_claim_106 : claim_106 := qfrProveLength24Even

noncomputable def claim_107 : Prop := qfrEvenEquality

noncomputable def claim_108 : Prop := qfrSimplexTopDimension

theorem prove_claim_108 : claim_108 := qfrProveSimplexTopDimension

noncomputable def claim_109 : Prop := qfrSimplexWeight

theorem prove_claim_109 : claim_109 := qfrProveSimplexWeight

noncomputable def claim_110 : Prop := qfrSimplexEquiv

noncomputable def claim_111 : Prop := qfrSimplexAut

noncomputable def claim_112 : Prop := qfrSimplex3

noncomputable def claim_113 : Prop := qfrSimplex4

noncomputable def claim_114 : Prop := qfrSimplex5



noncomputable def claim_116 : Prop := qfrExtendedWeight

theorem refute_claim_116 : ¬ claim_116 := qfrRefuteExtendedWeight

noncomputable def claim_117 : Prop := qfrExtendedDual


noncomputable def claim_119 : Prop := qfrNoteIAut

noncomputable def claim_120 : Prop := qfrEightClassification

noncomputable def claim_121 : Prop := qfrOvoidCode

noncomputable def claim_122 : Prop := qfrRandom17

theorem prove_claim_122 : claim_122 := qfrProveRandom17

noncomputable def claim_123 : Prop := qfrNonadditive5


noncomputable def claim_125 : Prop := qfrDodecaAut



noncomputable def claim_127 : Prop := qfrBCHFamily




noncomputable def claim_130 : Prop := gbSmallSelfDualCounts

noncomputable def claim_131 : Prop := gbSmallSelfDualRepresentativeList


noncomputable def claim_133 : Prop := qfrLPIntegralCandidates

noncomputable def claim_134 : Prop := qfrCliffordQuotientAction

noncomputable def claim_135 : Prop := qfrConstaPartition

theorem prove_claim_135 : claim_135 := qdpProveConstaPartition

noncomputable def claim_136 : Prop := qfrConstaCriterion

theorem prove_claim_136 : claim_136 := qdpProveConstaCriterion

noncomputable def claim_137 : Prop := qfrConstaReciprocal

theorem refute_claim_137 : ¬ claim_137 := qfrRefuteConstaReciprocal

noncomputable def claim_138 : Prop := qfrOneGeneratorDistance

theorem prove_claim_138 : claim_138 := qfrProveOneGeneratorDistance

noncomputable def claim_139 : Prop := qdpPrintedCyclicBCH

theorem prove_claim_139 : claim_139 := qdpProvePrintedCyclicBCH

noncomputable def claim_140 : Prop := qdpPrintedConstacyclicBCH

theorem prove_claim_140 : claim_140 := qdpProvePrintedConstacyclicBCH

def qRepairExactAdditive (n k d : ℕ) (C : gbWords n) : Prop :=
  gbQCode n k d C ∧ (k = 0 ∨ ∃ w ∈ gbDual C, w ∉ C ∧ gbWeight w = d)

def qRepairDetects {n K : ℕ} (B : Fin K → GqVector n) (d : ℕ) : Prop :=
  ∀ e : GqError n, 0 < gqWeight e → gqWeight e < d →
    ∃ c : ℂ, (K = 1 → c = 0) ∧ ∀ a b,
      gqInner (B a) (gqPauli e (B b)) = if a = b then c else 0

def qRepairExactQuantum (n K d : ℕ) : Prop :=
  0 < K ∧ 0 < d ∧ ∃ B : Fin K → GqVector n,
    gqOrthBasis B ∧ qRepairDetects B d ∧ ¬ qRepairDetects B (d+1)

def claim_32 : Prop :=
  (27,23,2,2,0,0) ∈ gtPrintedBoundCells ∧
  ∀ (n k lo hi lower upper : ℕ), (n,k,lo,hi,lower,upper) ∈ gtPrintedBoundCells →
    (∃ C : gbWords n, qRepairExactAdditive n k lo C) ∧
    (∀ d (C : gbWords n), qRepairExactAdditive n k d C → d ≤ hi) ∧
    (upper = 1 → ∀ C : gbWords n, qRepairExactAdditive n k hi C → ¬ gbPure n k hi C) ∧
    (∀ d, qRepairExactQuantum n (2^k) d → d ≤ if upper = 2 ∨ upper = 3 then hi+1 else hi)

def claim_33 : Prop :=
  (∀ (n k d : ℕ), (n,k,d,.constructed) ∈ gtTableIVFinite → qRepairExactQuantum n (2^k) d) ∧
  (∀ (n k d : ℕ), (n,k,d,.openMustBeNonadditive) ∈ gtTableIVFinite →
    ¬ ∃ C : gbWords n, qRepairExactAdditive n k d C) ∧
  (∀ m : ℕ, 1 ≤ m → qRepairExactQuantum (2*m) (2^(2*m-2)) 2) ∧
  (∀ m : ℕ, 2 ≤ m → let n := (4^m-1)/3; qRepairExactQuantum n (2^(n-2*m)) 3)

def qRepairCoordinateRecode (p : List ℕ) (t : ℕ → List ℕ) (w : gtWord) : gtWord :=
  gtPack <| p.map fun i => (t i)[((w.1 >>> i)%2+2*((w.2 >>> i)%2))]!

def qRepairCoordinateEquivalence (n : ℕ) (C D : List gtWord) : Prop :=
  ∃ p q : List ℕ, ∃ t u : ℕ → List ℕ,
    qfrIsPermutationLists n p q ∧
    (∀ i : Fin n, qfrIsPermutationLists 4 (t i.val) (u q[i.val]!) ∧ (t i.val)[0]! = 0) ∧
    (∀ w ∈ C, qRepairCoordinateRecode p t w ∈ D) ∧
    (∀ w ∈ D, qRepairCoordinateRecode q u w ∈ C)

lemma qRepairFromUniform {n : ℕ} {C D : List gtWord}
    (h : qfrPackedSetsEqualThrough n C D) : qRepairCoordinateEquivalence n C D := by
  obtain ⟨p, q, t, u, hp, ht, hzero, hforward, hback⟩ := h
  exact ⟨p, q, fun _ => t, fun _ => u, hp, fun _ => ⟨ht, hzero⟩, hforward, hback⟩

def claim_115 : Prop :=
  qRepairCoordinateEquivalence 16 (qfrSimplexPackedList 4 (qfrGottesmanPacked 4))
    (qfrSimplexPackedList 4 (qfrCompanionPacked 4 3)) ∧
  qRepairCoordinateEquivalence 32 (qfrSimplexPackedList 5 (qfrGottesmanPacked 5))
    (qfrSimplexPackedList 5 (qfrCompanionPacked 5 5))

theorem prove_claim_115 : claim_115 :=
  ⟨qRepairFromUniform qfrProveGottesmanCases.1, qRepairFromUniform qfrProveGottesmanCases.2⟩

def claim_47 : Prop :=
  (∀ (n K : ℕ) (B : Fin K → GqVector n) (E : Finset (GqError n)),
    gqOrthBasis B → gqPureB B E → gqNondegenerateB B E) ∧
  (∀ (n K : ℕ) (B : Fin K → GqVector n) (E : Finset (GqError n))
    (S : Submodule GqBit (GqError n)) (χ : Fin 4 × GqError n → ℂ),
    0 < K → gqOrthBasis B → gqIsotropic S →
    gqCharacter S χ → gqSpans (gqEigenspace S χ) B →
    (∀ e ∈ E, ∀ f ∈ E, gqDualMem S (e+f) → e+f ∈ S) →
    (gqPureB B E ↔ gqNondegenerateB B E)) ∧
  ∃ (n K : ℕ) (B : Fin K → GqVector n) (E : Finset (GqError n)),
    0 < K ∧ gqOrthBasis B ∧ gqCorrects B (gqAllPhases E) ∧
      gqNondegenerateB B E ∧ ¬ gqPureB B E

theorem prove_claim_47 : claim_47 := by
  refine ⟨fun n K B E hB hPure => qgPureImpliesIndependent hB hPure, ?_, qgExampleNonadditive⟩
  intro n K B E S χ hK hB hIso hChar hSpan hCode
  apply qcoreProvePureVsNondegenerate.2.1 n K B E S χ hK hB ?_ hIso hChar hSpan
  apply (qcoreProveQuantumCorrection n K S B χ (gqAllPhases E) hK hIso hChar hB hSpan).2
  intro e he f hf hd
  exact hCode e.2 he f.2 hf hd

def claim_118 : Prop :=
  (∀ (m n : ℕ) (C : List gtWord), qfrExtendedFamily m n C →
    qfrPackedAdditive C ∧ gtIsSelfOrthogonal n C = true ∧
      (∀ w, qfrPackedDualFamily n C w → w ≠ (0,0) → 3 ≤ gtWeight n w) ∧
      ∃ w, qfrPackedDualFamily n C w ∧ gtWeight n w = 3) ∧
  (∀ m : ℕ, 2 ≤ m → Even m →
    let n := gcHammingLength m
    ∃ C D : List gtWord, qfrExtendedFamily m n C ∧ qfrExtendedFamily m n D ∧
      qfrPackedLinear C ∧ ¬ qfrPackedLinear D ∧
      gtStabilizerCheck C n (n-m-2) 3 ∧ gtStabilizerCheck D n (n-m-2) 3) ∧
  ∀ m : ℕ, 3 ≤ m → Odd m →
    let n := gcHammingLength m
    ∃ C : List gtWord, qfrExtendedFamily m n C ∧ gtStabilizerCheck C n (n-m-2) 3

theorem refute_claim_118 : ¬ claim_118 := by
  intro h
  obtain ⟨C,D,hC,hD,hLinear,hNonlinear,_,_⟩ := h.2.1 2 (by decide) (by decide)
  have hC' : qfrExtendedFamily 2 5 C := by simpa only [show gcHammingLength 2 = 5 by decide] using hC
  have hD' : qfrExtendedFamily 2 5 D := by simpa only [show gcHammingLength 2 = 5 by decide] using hD
  have base (E : List gtWord) (hE : qfrExtendedFamily 2 5 E) : E = gtSpan gtInnerHamming := by
    cases hE with
    | baseTwo => rfl
    | glue _ _ _ hWidth _ _ => omega
  exact hNonlinear (base D hD' ▸ base C hC' ▸ hLinear)

def claim_71 : Prop :=
  (∃ C : gbWords 6, qRepairExactAdditive 6 1 3 C ∧ ¬ gbPure 6 1 3 C) ∧
  (¬ ∃ C : gbWords 6, qRepairExactAdditive 6 1 3 C ∧ gbPure 6 1 3 C) ∧
  ∀ n k d : ℕ, 1 ≤ n → n < 6 →
    (∃ C : gbWords n, qRepairExactAdditive n k d C ∧ ¬ gbPure n k d C) →
    ∃ C : gbWords n, qRepairExactAdditive n k d C ∧ gbPure n k d C

def claim_86 : Prop :=
  (∀ (n k d : ℕ) (C : gbWords n), qRepairExactAdditive n k d C → gbPure n k d C →
    (k : ℤ) ≤ n-2*d+2) ∧ gbSingletonRelation

theorem prove_claim_86 : claim_86 :=
  ⟨fun n k d C _ hPure => gbProve23 n k d ⟨C,hPure⟩, gbProveSingletonRelation⟩

def claim_87 : Prop :=
  ¬ ∃ C : gbWords 13, gbSelfDual C ∧ gbDistanceAtLeast C 6

theorem prove_claim_87 : claim_87 := by
  rintro ⟨C,hSelfDual,hDist⟩
  have hCong := gbLength13Congruence C hSelfDual (fun w hw hn => (by decide : 5 ≤ 6).trans (hDist w hw hn))
  have hZero : gbCountWeight C 5 = 0 := by
    have hEmpty : C.filter (fun w => gbWeight w = 5) = ∅ := by
      ext w
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hw,hWeight⟩
      have hn : w ≠ 0 := by
        intro he
        have he' := (gbWeightZero w).2 he
        omega
      have hw' := hDist w hw hn
      omega
    simp [gbCountWeight,hEmpty]
  omega

def claim_101 : Prop :=
  ∀ (n k lo hi lower : ℕ), (n,k,lo,hi,lower,1) ∈ gtPrintedBoundCells →
    ∀ C : gbWords n, qRepairExactAdditive n k hi C → ¬ gbPure n k hi C

def qRepairAdditiveLP (n k d : ℕ) : Prop :=
  d ≤ n ∧ ∃ A Ap, gbLPFeasible n k d A Ap ∧
    (k = 0 → ∀ j, 2 ≤ j → j < d → A j = 0)

def qRepairPureLP (n k d : ℕ) : Prop :=
  d ≤ n ∧ ∃ A Ap, gbLPFeasible n k d A Ap ∧ ∀ j, 2 ≤ j → j < d → A j = 0

def qRepairLPUpper (P : ℕ → Prop) (d : ℕ) : Prop :=
  P d ∧ ∀ e, P e → e ≤ d

def claim_103 : Prop :=
  ∀ (n k lo hi lower upper : ℕ), (n,k,lo,hi,lower,upper) ∈ gtPrintedBoundCells →
    ∃ d, qRepairLPUpper (qRepairAdditiveLP n k) d ∧ qRepairLPUpper (qRepairPureLP n k) d

def claim_132 : Prop :=
  ∀ (n k d : ℕ) (C : gbWords n), qRepairExactAdditive n k d C → gbPure n k d C →
    (k : ℤ) = n-2*d+1 →
    (d=1 ∧ 1≤n ∧ k=n-1) ∨ (d=2 ∧ 3≤n ∧ k=n-3) ∨
    (n=5 ∧ k=0 ∧ d=3) ∨ (n=8 ∧ k=3 ∧ d=3)

private lemma qRepairCountBelow {n : ℕ} {C : gbWords n} {d j : ℕ}
    (hDist : gbDistanceAtLeast C d) (hj : 0 < j ∧ j < d) : gbCountWeight C j = 0 := by
  have hEmpty : C.filter (fun w => gbWeight w = j) = ∅ := by
    ext w
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨hw, hWeight⟩
    have hn : w ≠ 0 := fun he => hj.1.ne' (hWeight.symm.trans ((gbWeightZero w).2 he))
    exact (Nat.not_le_of_lt hj.2) (hWeight ▸ hDist w hw hn)
  simp [gbCountWeight,hEmpty]

private lemma qRepairCountZero {n : ℕ} {C : gbWords n} (hZero : 0 ∈ C) :
    (gbCountWeight C 0 : ℚ) = 1 := by
  have hOnly : C.filter (fun w => gbWeight w = 0) = {0} := by
    ext w
    simp [gbWeightZero, and_iff_right_iff_imp]
    rintro rfl
    exact hZero
  simp [gbCountWeight,hOnly]

def claim_69 : Prop := ¬ ∃ C : gbWords 6, gbPure 6 1 3 C

theorem prove_claim_69 : claim_69 := by
  rintro ⟨C, hCode, hPure⟩
  have hAdd := hCode.2.2.1
  have hOrth := hCode.2.2.2.1
  have hCard : (C.card : ℚ) = 32 := by exact_mod_cast hCode.2.2.2.2.1
  have hCd : gbDistanceAtLeast C 3 := fun w hw hn => hPure w (hOrth hw) hn
  let A (j : ℕ) : ℚ := gbCountWeight C j
  let S (j : ℕ) : ℚ := gbCountWeight (gbShadow C) j
  have hA0 : A 0 = 1 := qRepairCountZero hAdd.1
  have hA1 : A 1 = 0 := by simp [A, qRepairCountBelow hCd (j := 1) (by decide)]
  have hA2 : A 2 = 0 := by simp [A, qRepairCountBelow hCd (j := 2) (by decide)]
  have hDual1 := qRepairCountBelow hPure (j := 1) (by decide)
  have hDual2 := qRepairCountBelow hPure (j := 2) (by decide)
  have hMass : A 3 + A 4 + A 5 + A 6 = 31 := by
    have h := gbSumCount C (fun _ => (1 : ℚ))
    change (∑ j ∈ Finset.range 7, A j * (1 : ℚ)) = _ at h
    norm_num [Finset.sum_range_succ, hA0, hA1, hA2, hCard] at h
    linarith
  have hMW (j : ℕ) : (C.card : ℚ) * (gbCountWeight (gbDual C) j : ℚ) =
      ∑ t ∈ Finset.range 7, A t * gbKrawtchouk j t 6 :=
    (gbMacWilliamsKraw C hAdd j).trans (gbSumCount C (fun t => gbKrawtchouk j t 6)).symm
  have h1 : 18 + 6*A 3 + 2*A 4 - 2*A 5 - 6*A 6 = 0 := by
    have h := hMW 1
    norm_num [Finset.sum_range_succ, gbKrawtchouk, hA0, hA1, hA2, hDual1] at h
    linarith
  have h2 : 135 + 3*A 3 - 9*A 4 - 5*A 5 + 15*A 6 = 0 := by
    have h := hMW 2
    norm_num [Finset.sum_range_succ, gbKrawtchouk, hA0, hA1, hA2, hDual2] at h
    norm_num [show Nat.choose 4 2 = 6 by decide, show Nat.choose 5 2 = 10 by decide,
      show Nat.choose 6 2 = 15 by decide] at h
    linarith
  have hS (j : ℕ) : 32 * S j = ∑ t ∈ Finset.range 7,
      A t * (-1 : ℚ)^t * gbKrawtchouk j t 6 := by
    have h := gbShadowKraw C hAdd hOrth j
    rw [hCard] at h
    simp_rw [gbSignParity] at h
    have e := gbSumCount C (fun t => (-1 : ℚ)^t * gbKrawtchouk j t 6)
    simpa only [mul_assoc] using h.trans e.symm
  have parity (j : ℕ) : j = 0 → S j = 0 ∨ S j = 1 := by
    rintro rfl
    by_cases h : (0 : gbWord 6) ∈ gbShadow C
    · exact Or.inr (qRepairCountZero h)
    · left
      have hz : (gbShadow C).filter (fun w => gbWeight w = 0) = ∅ := by
        ext w
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, gbWeightZero]
        rintro ⟨hw, rfl⟩
        exact h hw
      simp [S,gbCountWeight,hz]
  have hEven : 1 + A 4 + A 6 = 16 ∨ 1 + A 4 + A 6 = 32 := by
    have h := hS 0
    norm_num [Finset.sum_range_succ, gbKrawtchouk, hA0, hA1, hA2] at h
    rcases parity 0 rfl with hZero | hOne
    · left; linarith
    · right; linarith
  rcases hEven with hOdd | hEven
  · have h := hS 1
    norm_num [Finset.sum_range_succ, gbKrawtchouk, hA0, hA1, hA2] at h
    have hValue : S 1 = 3/2 := by linarith
    have hInteger : 2 * gbCountWeight (gbShadow C) 1 = 3 := by
      have hRat : (2 : ℚ) * (gbCountWeight (gbShadow C) 1 : ℚ) = 3 := by
        change (2 : ℚ) * S 1 = 3
        linarith
      exact_mod_cast hRat
    omega
  · have hNonNeg3 : 0 ≤ A 3 := by positivity
    have hNonNeg5 : 0 ≤ A 5 := by positivity
    linarith

noncomputable def qRepairWeightErrors (n j : ℕ) : Finset (GqError n) :=
  Finset.univ.filter fun e => gqWeight e = j

noncomputable def qRepairWeight {n K : ℕ} (B : Fin K → GqVector n) (j : Fin (n+1)) : ℝ :=
  (∑ e ∈ qRepairWeightErrors n j.val,
    Complex.normSq (∑ b, gqInner (B b) (gqPauli e (B b)))) / (K : ℝ)^2

noncomputable def qRepairDualWeight {n K : ℕ} (B : Fin K → GqVector n) (j : Fin (n+1)) : ℝ :=
  (∑ e ∈ qRepairWeightErrors n j.val,
    ∑ a, ∑ b, Complex.normSq (gqInner (B a) (gqPauli e (B b)))) / (K : ℝ)

noncomputable def qRepairSpinFlip {n : ℕ} (v : GqVector n) : GqVector n :=
  gqPauli ((fun _ => 1), (fun _ => 1)) (fun x => star (v x))

noncomputable def qRepairShadowWeight {n K : ℕ} (B : Fin K → GqVector n) (j : Fin (n+1)) : ℝ :=
  (∑ e ∈ qRepairWeightErrors n j.val,
    ∑ a, ∑ b, Complex.normSq (gqInner (B a) (gqPauli e (qRepairSpinFlip (B b))))) / (K : ℝ)

def claim_99 : Prop :=
  ∀ (n K d : ℕ) (B : Fin K → GqVector n), 0 < K → 0 < d →
    gqOrthBasis B → qRepairDetects B d →
    qfrGeneralLPW n d (K : ℝ) (qRepairWeight B) (qRepairDualWeight B) (qRepairShadowWeight B)

def claim_100 : Prop :=
  gtSpecialUpperMarks.length = 10 ∧
  ∀ (n k lo hi lower upper : ℕ), (n,k,lo,hi,lower,upper) ∈ gtPrintedBoundCells →
    upper ≠ 2 → upper ≠ 3 → ∀ (K d : ℕ),
      (k = 0 ∧ K = 1 ∨ 0 < k ∧ 2^k ≤ K) → qRepairExactQuantum n K d → d ≤ hi

def claim_124 : Prop :=
  let C := qfrPackedCode 6 gtHexacodeRows
  qfrAutoOrder C = 2160 ∧
  ∃ π : qfrCodeAutomorphisms C →* Equiv.Perm (Fin 6),
    Function.Surjective π ∧
    (∀ g : qfrCodeAutomorphisms C, ∀ a : gbCodeAction 6,
      g.val.val = gbWordPermutation a → π g = a.1) ∧
    Nonempty (π.ker ≃* Multiplicative (ZMod 3)) ∧
    (∀ g : qfrCodeAutomorphisms C, ∀ z : π.ker,
      g * (z : qfrCodeAutomorphisms C) * g⁻¹ =
        if Equiv.Perm.sign (π g) = 1 then (z : qfrCodeAutomorphisms C) else (z : qfrCodeAutomorphisms C)⁻¹) ∧
    ¬ ∃ s : Equiv.Perm (Fin 6) →* qfrCodeAutomorphisms C, π.comp s = MonoidHom.id _

noncomputable def qRepairHammingWeight {n : ℕ} [NeZero n] (w : QhcWord n) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => w i ≠ 0).card

def qRepairHammingMinimum {n : ℕ} [NeZero n] (D : Set (QhcWord n)) (d : ℕ) : Prop :=
  (∀ w ∈ D, w ≠ 0 → d ≤ qRepairHammingWeight w) ∧
  ∃ w ∈ D, w ≠ 0 ∧ qRepairHammingWeight w = d

def claim_126 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    let n := (4^m-1)/3
    ∀ hn : 0 < n,
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    ∃ P : QhcWord n →ₗ[QhcFour] QhcSyndrome m,
      qhcProjectiveParity P ∧
      let H : Set (QhcWord n) := {w | P w = 0}
      let C := qhcHermitianDual H
      H.ncard = 4^(n-m) ∧ qRepairHammingMinimum H 3 ∧ C ⊆ qhcHermitianDual C ∧
      (∃ k : ℕ, (k : ℤ) = (n : ℤ)-2*(m : ℤ) ∧ C.ncard = 2^(n-k) ∧
        qRepairHammingMinimum (if k=0 then C else qhcHermitianDual C \ C) 3) ∧
      (Even m → (∀ w ∈ H, qhcShift n w ∈ H) ∧ (∀ w ∈ C, qhcShift n w ∈ C)) ∧
      (Odd m → ∃ a b : QhcFour, a ≠ 0 ∧ b ≠ 0 ∧
        (∀ w ∈ H, qhcTwistedShift a w ∈ H) ∧ (∀ w ∈ C, qhcTwistedShift b w ∈ C))

theorem refute_claim_126 : ¬ claim_126 := by
  intro h
  apply qhcRefutePrintedHammingShift
  intro m hm
  dsimp only
  intro hn
  obtain ⟨P,hParity,_,_,_,_,hEven,hOdd⟩ := h m (by omega) hn
  exact ⟨P,hParity,hEven,hOdd⟩

def qRepairNonadditiveLP (n k d : ℕ) : Prop :=
  d ≤ n ∧ ∃ W Wp S, qfrGeneralLPW n d (2^k) W Wp S ∧ (k = 0 → qfrLPPure n d W)

def claim_128 : Prop :=
  (gtSpecialUpperMarks.filter (fun (_,_,_,_,_,mark) => mark == 2)).length = 9 ∧
  (gtSpecialUpperMarks.filter (fun (_,_,_,_,_,mark) => mark == 3)).length = 1 ∧
  ∀ (n k lo hi lower upper : ℕ), (n,k,lo,hi,lower,upper) ∈ gtSpecialUpperMarks →
    qRepairLPUpper (qRepairNonadditiveLP n k) (hi+1)

private lemma qRepairRealMacWilliams {n k : ℕ} (C D : gbWords n)
    (h : ∀ x y : ℚ,
      gbCoefficients n (fun j => gbCountWeight D j.val) x y = 2^k *
        gbCoefficients n (fun j => gbCountWeight C j.val) ((x+3*y)/2) ((x-y)/2)) :
    ∀ x y : ℝ, qfrLPWValue n (fun j => gbCountWeight D j.val) x y = 2^k *
      qfrLPWValue n (fun j => gbCountWeight C j.val) ((x+3*y)/2) ((x-y)/2) := by
  let P (x y : ℝ) : Prop := qfrLPWValue n (fun j => gbCountWeight D j.val) x y = 2^k *
    qfrLPWValue n (fun j => gbCountWeight C j.val) ((x+3*y)/2) ((x-y)/2)
  intro x y
  refine DenseRange.induction_on₂ (p := P) Rat.denseRange_cast ?_ ?_ x y
  · unfold P
    apply isClosed_eq <;> unfold qfrLPWValue <;> fun_prop
  · intro a b
    have hRat := h a b
    unfold gbCoefficients at hRat
    unfold P qfrLPWValue
    have hReal := congrArg (fun q : ℚ => (q : ℝ)) hRat
    push_cast [Rat.cast_sum] at hReal
    exact hReal

private lemma qRepairRealShadow {n k : ℕ} (C D : gbWords n)
    (h : ∀ x y : ℚ,
      gbCoefficients n (fun j => gbCountWeight D j.val) x y = 2^k *
        gbCoefficients n (fun j => gbCountWeight C j.val) ((x+3*y)/2) ((y-x)/2)) :
    ∀ x y : ℝ, qfrLPWValue n (fun j => gbCountWeight D j.val) x y = 2^k *
      qfrLPWValue n (fun j => gbCountWeight C j.val) ((x+3*y)/2) ((y-x)/2) := by
  let P (x y : ℝ) : Prop := qfrLPWValue n (fun j => gbCountWeight D j.val) x y = 2^k *
    qfrLPWValue n (fun j => gbCountWeight C j.val) ((x+3*y)/2) ((y-x)/2)
  intro x y
  refine DenseRange.induction_on₂ (p := P) Rat.denseRange_cast ?_ ?_ x y
  · unfold P
    apply isClosed_eq <;> unfold qfrLPWValue <;> fun_prop
  · intro a b
    have hRat := h a b
    unfold gbCoefficients at hRat
    unfold P qfrLPWValue
    have hReal := congrArg (fun q : ℚ => (q : ℝ)) hRat
    push_cast [Rat.cast_sum] at hReal
    exact hReal

private lemma qRepairActualLP {n k d : ℕ} {C : gbWords n} (h : gbQCode n k d C) :
    qfrGeneralLPW n d (2^k) (fun j => gbCountWeight C j.val)
      (fun j => gbCountWeight (gbDual C) j.val) (fun j => gbCountWeight (gbShadow C) j.val) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change (gbCountWeight C 0 : ℝ) = 1
    exact_mod_cast qRepairCountZero h.2.2.1.1
  · change (gbCountWeight (gbDual C) 0 : ℝ) = 1
    have hZero : (0 : gbWord n) ∈ gbDual C := gbMemDual.mpr (fun v _ => gbDotZero v)
    exact_mod_cast qRepairCountZero hZero
  · apply qRepairRealMacWilliams
    intro x y
    simp only [gbWeightAsCoefficients]
    exact gbScaleCard h.1 h.2.2.2.2.1 _ _ _ _ (gbMacWilliams C h.2.2.1 x y)
  · apply qRepairRealShadow
    intro x y
    simp only [gbWeightAsCoefficients]
    exact gbScaleCard h.1 h.2.2.2.2.1 _ _ _ _ (gbShadowTransform C h.2.2.1 h.2.2.2.1 x y)
  · intro j hj
    change (gbCountWeight (gbDual C) j.val : ℝ) = gbCountWeight C j.val
    exact_mod_cast (qfrCountDiffZero h j.val hj).symm
  · intro j
    refine ⟨by positivity, sub_nonneg.mpr ?_, by positivity⟩
    change (gbCountWeight C j.val : ℝ) ≤ gbCountWeight (gbDual C) j.val
    exact_mod_cast qfrCountDiff h j.val

private lemma qRepairPureAtTwo {n k : ℕ} {C : gbWords n} (h : gbQCode n k 2 C)
    (hW : gbCountWeight C 1 = 0) : gbPure n k 2 C := by
  refine ⟨h,?_⟩
  intro w hw hn
  by_contra! hWeight
  have hWeightNonzero : gbWeight w ≠ 0 := fun he => hn ((gbWeightZero w).1 he)
  have hOne : gbWeight w = 1 := by omega
  have hCount : gbCountWeight (gbDual C) 1 = 0 := by
    have hEq := (qfrCountDiffZero h 1 (by decide)).symm
    rw [hW] at hEq
    exact_mod_cast hEq
  have hMem : w ∈ (gbDual C).filter (fun u => gbWeight u = 1) := Finset.mem_filter.mpr ⟨hw,hOne⟩
  have hPos := Finset.card_pos.mpr ⟨w,hMem⟩
  change 0 < gbCountWeight (gbDual C) 1 at hPos
  omega

def claim_129 : Prop :=
  ∃ n₁ k₁ n₂ k₂ : ℕ, (n₁,k₁) ≠ (n₂,k₂) ∧
    ∀ (n k : ℕ), (n,k) = (n₁,k₁) ∨ (n,k) = (n₂,k₂) →
      ∃ d lower upper : ℕ, 1 < d ∧ (n,k,d,d,lower,upper) ∈ gtPrintedBoundCells ∧
        qfrLPExists n d (2^k) ∧ ¬ qfrLPExists n (d+1) (2^k) ∧
        ∀ C : gbWords n, qRepairExactAdditive n k d C → gbPure n k d C

theorem prove_claim_129 : claim_129 := by
  refine ⟨4,2,6,4,by decide,?_⟩
  intro n k hc
  rcases hc with hc | hc
  · obtain ⟨hn,hk⟩ := Prod.mk.inj hc
    subst n
    subst k
    refine ⟨2,0,0,by decide,by decide,?_,?_,?_⟩
    · simpa only [show (2 : ℝ)^2 = 4 by norm_num] using qfrEndpointExact4.1
    · simpa only [show (2 : ℝ)^2 = 4 by norm_num] using qfrEndpointExact4.2.1
    · intro C hC
      apply qRepairPureAtTwo hC.1
      have hL := qRepairActualLP hC.1
      rw [show (2 : ℝ)^2 = 4 by norm_num] at hL
      have hz := (qfrEndpointLP4 2 (by decide) _ _ _ hL).1
      exact_mod_cast hz
  · obtain ⟨hn,hk⟩ := Prod.mk.inj hc
    subst n
    subst k
    refine ⟨2,0,0,by decide,by decide,?_,?_,?_⟩
    · simpa only [show (2 : ℝ)^4 = 16 by norm_num] using qfrEndpointExact6.1
    · simpa only [show (2 : ℝ)^4 = 16 by norm_num] using qfrEndpointExact6.2.1
    · intro C hC
      apply qRepairPureAtTwo hC.1
      have hL := qRepairActualLP hC.1
      rw [show (2 : ℝ)^4 = 16 by norm_num] at hL
      have hz := (qfrEndpointLP6 2 (by decide) _ _ _ hL).1
      exact_mod_cast hz

end Audit.A4037
