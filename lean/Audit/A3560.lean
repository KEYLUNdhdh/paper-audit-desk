import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560

open scoped BigOperators Classical Matrix

structure Multigraph (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] where
  src : E → V
  dst : E → V
  loopless : ∀ e, src e ≠ dst e
  nonempty : Nonempty V
  connected : ∀ u v : V,
    Relation.ReflTransGen
      (fun x y => ∃ e : E, (src e = x ∧ dst e = y) ∨ (src e = y ∧ dst e = x)) u v

def incEdge {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (v : V) (e : E) : Prop :=
  G.src e = v ∨ G.dst e = v

def vertDeg {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (v : V) : ℕ :=
  (Finset.univ.filter fun e : E => G.src e = v ∨ G.dst e = v).card

def outdeg {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (A : Finset V) (v : V) : ℕ :=
  (Finset.univ.filter fun e : E =>
    (G.src e = v ∧ G.dst e ∉ A) ∨ (G.dst e = v ∧ G.src e ∉ A)).card

def cutSize {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (A : Finset V) : ℕ :=
  (Finset.univ.filter fun e : E =>
    (G.src e ∈ A ∧ G.dst e ∉ A) ∨ (G.dst e ∈ A ∧ G.src e ∉ A)).card

def divDeg {V : Type} [Fintype V] (D : V → ℤ) : ℤ :=
  ∑ v : V, D v

def charFn {V : Type} [DecidableEq V] (A : Finset V) : V → ℤ :=
  fun v => if v ∈ A then 1 else 0

def lapInt {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (f : V → ℤ) : V → ℤ :=
  fun v => ∑ e : E,
    if G.src e = v then f v - f (G.dst e)
    else if G.dst e = v then f v - f (G.src e)
    else 0

def lapRat {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (f : V → ℚ) : V → ℚ :=
  fun v => ∑ e : E,
    if G.src e = v then f v - f (G.dst e)
    else if G.dst e = v then f v - f (G.src e)
    else 0

def lapMatInt {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) : Matrix V V ℤ :=
  Matrix.of fun u v =>
    if u = v then (vertDeg G u : ℤ)
    else -((Finset.univ.filter fun e : E =>
      (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)).card : ℤ)

def lapMatRat {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) : Matrix V V ℚ :=
  Matrix.of fun u v => (lapMatInt G u v : ℚ)

def redLapInt {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) : Matrix {v : V // v ≠ q} {v : V // v ≠ q} ℤ :=
  Matrix.of fun u v => lapMatInt G u.1 v.1

def redLapRat {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) : Matrix {v : V // v ≠ q} {v : V // v ≠ q} ℚ :=
  Matrix.of fun u v => lapMatRat G u.1 v.1

noncomputable def genInvQ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) : Matrix V V ℚ :=
  Matrix.of fun u v =>
    if hu : u ≠ q then
      if hv : v ≠ q then (redLapRat G q)⁻¹ ⟨u, hu⟩ ⟨v, hv⟩ else 0
    else 0

noncomputable def jFunc {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q p v : V) : ℚ :=
  genInvQ G q p v

def subDegQ {V : Type} [Fintype V] [DecidableEq V] (q : V) (D : V → ℤ) : V → ℤ :=
  fun v => D v - if v = q then divDeg D else 0

noncomputable def energyPairing {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (D₁ D₂ : V → ℤ) : ℚ :=
  letI := G.nonempty
  dotProduct (fun v => (D₁ v : ℚ)) ((genInvQ G (Classical.arbitrary V)).mulVec (fun v => (D₂ v : ℚ)))

noncomputable def energyPairingQ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (D₁ D₂ : V → ℤ) : ℚ :=
  energyPairing G (subDegQ q D₁) (subDegQ q D₂)

noncomputable def E_q {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (D : V → ℤ) : ℚ :=
  energyPairingQ G q D D

noncomputable def b_q {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (D : V → ℤ) : ℚ :=
  energyPairingQ G q (fun _ => 1) D

def linEquiv {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (D₁ D₂ : V → ℤ) : Prop :=
  ∃ f : V → ℤ, ∀ v : V, D₁ v - D₂ v = lapInt G f v

def inDq {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (D E' : V → ℤ) : Prop :=
  linEquiv G E' D ∧ ∀ v : V, v ≠ q → 0 ≤ E' v

def isQReduced {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (D : V → ℤ) : Prop :=
  (∀ v : V, v ≠ q → 0 ≤ D v) ∧
  ∀ A : Finset V, A.Nonempty → q ∉ A → ∃ v ∈ A, D v < (outdeg G A v : ℤ)

def isConnectedSubgraph {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (T : Finset E) : Prop :=
  ∀ u v : V,
    Relation.ReflTransGen
      (fun x y => ∃ e ∈ T, (G.src e = x ∧ G.dst e = y) ∨ (G.dst e = x ∧ G.src e = y)) u v

def isSpanningTree {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (T : Finset E) : Prop :=
  isConnectedSubgraph G T ∧ T.card + 1 = Fintype.card V

def walkVerts {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) : V → List E → List V
  | u, [] => [u]
  | u, e :: es =>
      let w := if G.src e = u then G.dst e else G.src e
      u :: walkVerts G w es

def isWalkIn {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (T : Finset E) : V → V → List E → Prop
  | u, v, [] => u = v
  | u, v, e :: es =>
      e ∈ T ∧ incEdge G u e ∧
      isWalkIn G T (if G.src e = u then G.dst e else G.src e) v es

def isSimplePath {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (T : Finset E) (u v : V) (p : List E) : Prop :=
  isWalkIn G T u v p ∧ (walkVerts G u p).Nodup

def isExternallyActive {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [LinearOrder E] (G : Multigraph V E) (T : Finset E) (e : E) : Prop :=
  e ∉ T ∧ ∀ p : List E, isSimplePath G T (G.src e) (G.dst e) p → ∀ e' ∈ p, e' < e

def isExternallyPassive {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [LinearOrder E] (G : Multigraph V E) (T : Finset E) (e : E) : Prop :=
  e ∉ T ∧ ¬ isExternallyActive G T e

def cutCand {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (X : Finset V) (R : Finset E) : Finset E :=
  Finset.univ.filter fun e : E =>
    e ∉ R ∧ ((G.src e ∈ X ∧ G.dst e ∉ X) ∨ (G.dst e ∈ X ∧ G.src e ∉ X))

noncomputable def alg2Aux {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
    (G : Multigraph V E) (D : V → ℤ) (X : Finset V) (R T : Finset E) :
    Finset V × Finset E × Finset E :=
  if hX : X = Finset.univ then (X, R, T)
  else
    let cand := cutCand G X R
    if hc : cand.Nonempty then
      let f := cand.min' hc
      let v := if G.src f ∈ X then G.dst f else G.src f
      let burntInc := (R.filter fun e => incEdge G v e).card
      let X' := if D v = (burntInc : ℤ) then insert v X else X
      let T' := if D v = (burntInc : ℤ) then insert f T else T
      alg2Aux G D X' (insert f R) T'
    else (X, R, T)
termination_by Fintype.card E - R.card
decreasing_by
  have hf : cand.min' hc ∉ R := (Finset.mem_filter.mp (Finset.min'_mem cand hc)).2.1
  have hcard : (insert (cand.min' hc) R).card = R.card + 1 := Finset.card_insert_of_notMem hf
  have hle : (insert (cand.min' hc) R).card ≤ Fintype.card E := Finset.card_le_univ _
  change Fintype.card E - (insert (cand.min' hc) R).card < Fintype.card E - R.card
  omega

noncomputable def alg2Run {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
    (G : Multigraph V E) (q : V) (D : V → ℤ) : Finset V × Finset E × Finset E :=
  alg2Aux G D {q} ∅ ∅

noncomputable def alg2Tree {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
    (G : Multigraph V E) (q : V) (D : V → ℤ) : Finset E :=
  (alg2Run G q D).2.2

noncomputable def alg2R {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
    (G : Multigraph V E) (q : V) (D : V → ℤ) : Finset E :=
  (alg2Run G q D).2.1

noncomputable def alg3Aux {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
    (G : Multigraph V E) (T : Finset E) (X : Finset V) (R : Finset E) (a : V → ℤ) :
    Finset V × Finset E × (V → ℤ) :=
  if hX : X = Finset.univ then (X, R, a)
  else
    let cand := cutCand G X R
    if hc : cand.Nonempty then
      let f := cand.min' hc
      if f ∈ T then
        let v := if G.src f ∈ X then G.dst f else G.src f
        let burntInc := (R.filter fun e => incEdge G v e).card
        alg3Aux G T (insert v X) (insert f R) (Function.update a v (burntInc : ℤ))
      else
        alg3Aux G T X (insert f R) a
    else (X, R, a)
termination_by Fintype.card E - R.card
decreasing_by
  · have hf : cand.min' hc ∉ R := (Finset.mem_filter.mp (Finset.min'_mem cand hc)).2.1
    have hcard : (insert (cand.min' hc) R).card = R.card + 1 := Finset.card_insert_of_notMem hf
    have hle : (insert (cand.min' hc) R).card ≤ Fintype.card E := Finset.card_le_univ _
    change Fintype.card E - (insert (cand.min' hc) R).card < Fintype.card E - R.card
    omega
  · have hf : cand.min' hc ∉ R := (Finset.mem_filter.mp (Finset.min'_mem cand hc)).2.1
    have hcard : (insert (cand.min' hc) R).card = R.card + 1 := Finset.card_insert_of_notMem hf
    have hle : (insert (cand.min' hc) R).card ≤ Fintype.card E := Finset.card_le_univ _
    change Fintype.card E - (insert (cand.min' hc) R).card < Fintype.card E - R.card
    omega

noncomputable def alg3Run {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
    (G : Multigraph V E) (q : V) (T : Finset E) : Finset V × Finset E × (V → ℤ) :=
  alg3Aux G T {q} ∅ (fun _ => 0)

noncomputable def alg3Div {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
    (G : Multigraph V E) (q : V) (d : ℤ) (T : Finset E) : V → ℤ :=
  let a := (alg3Run G q T).2.2
  Function.update a q (d - ∑ v ∈ Finset.univ.erase q, a v)

noncomputable def alg3R {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
    (G : Multigraph V E) (q : V) (T : Finset E) : Finset E :=
  (alg3Run G q T).2.1

noncomputable def alg4Step1 {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (D : V → ℤ) : V → ℤ :=
  let fl : V → ℤ := fun u => Int.floor (((genInvQ G q).mulVec (fun w => (D w : ℚ))) u)
  fun v => D v - lapInt G fl v

inductive Step2Step {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) : (V → ℤ) → (V → ℤ) → Prop where
  | borrow (D : V → ℤ) (v : V) (hvq : v ≠ q) (hneg : D v < 0) :
      Step2Step G q D (fun u => D u + lapInt G (charFn {v}) u)

inductive Step2Run {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) : ℕ → (V → ℤ) → (V → ℤ) → Prop where
  | done (D : V → ℤ) (heff : ∀ v : V, v ≠ q → 0 ≤ D v) : Step2Run G q 0 D D
  | step {k : ℕ} {D₁ D₂ D₃ : V → ℤ} :
      Step2Step G q D₁ D₂ → Step2Run G q k D₂ D₃ → Step2Run G q (k + 1) D₁ D₃

inductive Step3Step {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) : ℕ → (V → ℤ) → (V → ℤ) → Prop where
  | fireSet (D : V → ℤ) (A : Finset V) (hAne : A.Nonempty) (hqA : q ∉ A)
      (hvalid : ∀ v ∈ A, (outdeg G A v : ℤ) ≤ D v) :
      Step3Step G q A.card D (fun u => D u - lapInt G (charFn A) u)

inductive Step3Run {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) : ℕ → (V → ℤ) → (V → ℤ) → Prop where
  | done (D : V → ℤ) (hred : isQReduced G q D) : Step3Run G q 0 D D
  | step {m k : ℕ} {D₁ D₂ D₃ : V → ℤ} :
      Step3Step G q m D₁ D₂ → Step3Run G q k D₂ D₃ → Step3Run G q (m + k) D₁ D₃

inductive Alg4Burn {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (D : V → ℤ) : Finset V → Finset V → Prop where
  | refl (A : Finset V) : Alg4Burn G D A A
  | burn (A : Finset V) (v : V) (hv : v ∈ A) (hlt : D v < (outdeg G A v : ℤ))
      (B : Finset V) : Alg4Burn G D (A.erase v) B → Alg4Burn G D A B

inductive Alg4Step3Step {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) : ℕ → (V → ℤ) → (V → ℤ) → Prop where
  | fireBurn (D : V → ℤ) (A : Finset V)
      (hburn : Alg4Burn G D (Finset.univ.erase q) A)
      (hAne : A.Nonempty)
      (hblock : ∀ v ∈ A, (outdeg G A v : ℤ) ≤ D v) :
      Alg4Step3Step G q A.card D (fun u => D u - lapInt G (charFn A) u)

inductive Alg4Step3Run {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) : ℕ → (V → ℤ) → (V → ℤ) → Prop where
  | done (D : V → ℤ) (hburn : Alg4Burn G D (Finset.univ.erase q) ∅) :
      Alg4Step3Run G q 0 D D
  | step {m k : ℕ} {D₁ D₂ D₃ : V → ℤ} :
      Alg4Step3Step G q m D₁ D₂ → Alg4Step3Run G q k D₂ D₃ → Alg4Step3Run G q (m + k) D₁ D₃

def Div0Sub {V : Type} [Fintype V] : Submodule ℤ (V → ℤ) where
  carrier := {D | divDeg D = 0}
  add_mem' {x y} hx hy := by
    show divDeg (x + y) = 0
    simp only [divDeg, Pi.add_apply, Finset.sum_add_distrib]
    change divDeg x + divDeg y = 0
    rw [hx, hy, add_zero]
  zero_mem' := by simp [divDeg]
  smul_mem' c {x} hx := by
    show divDeg (c • x) = 0
    simp only [divDeg, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    change c * divDeg x = 0
    rw [hx, mul_zero]

def lapLinear {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) : (V → ℤ) →ₗ[ℤ] (V → ℤ) where
  toFun := lapInt G
  map_add' f g := by
    funext v
    simp only [lapInt, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  map_smul' c f := by
    funext v
    simp only [lapInt, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring

def PrinSub {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) : Submodule ℤ (Div0Sub (V := V)) :=
  (LinearMap.range (lapLinear G)).comap (Div0Sub (V := V)).subtype

abbrev Jac {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) :=
  Div0Sub (V := V) ⧸ PrinSub G

def jacMk {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (D : Div0Sub (V := V)) : Jac G :=
  Submodule.Quotient.mk D

noncomputable def uniqueQReduced {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (D : V → ℤ) : V → ℤ :=
  if h : ∃ D' : V → ℤ, linEquiv G D' D ∧ isQReduced G q D' then Classical.choose h else D

def claim_1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (L : Matrix V V ℚ),
    lapMatRat G * L * lapMatRat G = lapMatRat G →
    ∀ D : V → ℤ, divDeg D = 0 →
      0 ≤ dotProduct (fun v => (D v : ℚ)) (L.mulVec (fun v => (D v : ℚ))) ∧
      (dotProduct (fun v => (D v : ℚ)) (L.mulVec (fun v => (D v : ℚ))) = 0 ↔ D = 0)

def claim_2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (f : V → ℤ),
    let Amax : Finset V := Finset.univ.filter fun v => ∀ w : V, f w ≤ f v
    let Amin : Finset V := Finset.univ.filter fun v => ∀ w : V, f v ≤ f w
    (∀ v ∈ Amax, (outdeg G Amax v : ℤ) ≤ lapInt G f v) ∧
    (∀ v ∈ Amin, lapInt G f v ≤ -(outdeg G Amin v : ℤ))

def claim_3 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (f : V → ℤ),
    (∃ u w : V, f u ≠ f w) →
    (∃ v : V, (∀ w : V, f w ≤ f v) ∧ 0 < lapInt G f v) ∧
    (∃ v : V, (∀ w : V, f v ≤ f w) ∧ lapInt G f v < 0)

def claim_4 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (D : V → ℤ),
    (∀ f : V → ℤ,
      let E' : V → ℤ := fun v => D v + lapInt G f v
      E_q G q E' = E_q G q D +
        (∑ v : V, ((D v + E' v : ℤ) : ℚ) * (f v : ℚ)) -
        2 * (divDeg E' : ℚ) * (f q : ℚ)) ∧
    (∀ A : Finset V, q ∉ A →
      let E' : V → ℤ := fun v => D v - lapInt G (charFn A) v
      E_q G q E' = E_q G q D - (∑ v ∈ A, ((D v + E' v : ℤ) : ℚ)) ∧
      ((∀ v ∈ A, 0 ≤ E' v) → E_q G q E' ≤ E_q G q D - (cutSize G A : ℚ)))

def claim_5 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (D : V → ℤ),
    (∀ f : V → ℤ,
      let E' : V → ℤ := fun v => D v + lapInt G f v
      b_q G q E' = b_q G q D + ∑ v : V, ((f v - f q : ℤ) : ℚ)) ∧
    (∀ A : Finset V, q ∉ A →
      let E' : V → ℤ := fun v => D v - lapInt G (charFn A) v
      b_q G q E' = b_q G q D - (A.card : ℚ))

def claim_6 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V),
    (∃! gq : V → ℚ,
      (∀ v : V, lapRat G gq v = 1 - if v = q then (Fintype.card V : ℚ) else 0) ∧
      gq q = 0) ∧
    (∀ gq : V → ℚ,
      (∀ v : V, lapRat G gq v = 1 - if v = q then (Fintype.card V : ℚ) else 0) →
      gq q = 0 →
      (∀ v : V, gq v = ∑ p : V, jFunc G q p v) ∧
      (∀ D : V → ℤ,
        b_q G q D = (∑ v : V, gq v * (D v : ℚ)) ∧
        b_q G q D = (∑ v : V, ∑ p : V, jFunc G q p v * (D v : ℚ)) ∧
        ((∀ v : V, v ≠ q → 0 ≤ D v) → 0 ≤ b_q G q D)))

def claim_7 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (D : V → ℤ),
    ∃ E' : V → ℤ, inDq G q D E'

def claim_8 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (D E' f : V → ℤ),
    isQReduced G q D →
    (∀ v : V, D v = E' v + lapInt G f v) →
    (inDq G q D E' → ∀ v : V, f v ≤ f q) ∧
    (∀ g : V → ℤ, inDq G q D (fun v => E' v + lapInt G g v) →
      ∀ v : V, f v - f q ≤ g v - g q)

def claim_9 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (D : V → ℤ),
    isQReduced G q D ↔
      inDq G q D D ∧ ∀ D' : V → ℤ, inDq G q D D' → D' ≠ D → E_q G q D < E_q G q D'

def claim_10 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (D : V → ℤ),
    ∃! D' : V → ℤ, linEquiv G D' D ∧ isQReduced G q D'

def claim_11 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (D : V → ℤ),
    isQReduced G q D ↔
      inDq G q D D ∧ ∀ D' : V → ℤ, inDq G q D D' → D' ≠ D → b_q G q D < b_q G q D'

def claim_12 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
    (G : Multigraph V E) (q : V) (d : ℤ),
    (∀ D : V → ℤ, isQReduced G q D → divDeg D = d →
      isSpanningTree G (alg2Tree G q D)) ∧
    (∀ T : Finset E, isSpanningTree G T →
      isQReduced G q (alg3Div G q d T) ∧ divDeg (alg3Div G q d T) = d) ∧
    (∀ T : Finset E, isSpanningTree G T →
      alg2Tree G q (alg3Div G q d T) = T) ∧
    (∀ D : V → ℤ, isQReduced G q D → divDeg D = d →
      alg3Div G q d (alg2Tree G q D) = D) ∧
    (∀ T : Finset E, isSpanningTree G T →
      alg2R G q (alg3Div G q d T) = alg3R G q T) ∧
    (∀ D : V → ℤ, isQReduced G q D → divDeg D = d →
      alg3R G q (alg2Tree G q D) = alg2R G q D) ∧
    (∀ T : Finset E, isSpanningTree G T →
      (∀ e : E, e ∈ Finset.univ \ alg3R G q T ↔ isExternallyActive G T e) ∧
      (∀ e : E, e ∈ alg3R G q T \ T ↔ isExternallyPassive G T e)) ∧
    (∀ T : Finset E, isSpanningTree G T →
      let exT : ℤ := ((Finset.univ.filter fun e : E => isExternallyActive G T e).card : ℤ)
      let g : ℤ := (Fintype.card E : ℤ) - (Fintype.card V : ℤ) + 1
      (∑ v ∈ Finset.univ.erase q, alg3Div G q d T v) = g - exT ∧
      alg3Div G q d T q = d - g + exT)

def claim_13 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (D : V → ℤ) (v : V),
    v ≠ q → |alg4Step1 G q D v| < (vertDeg G v : ℤ)

def claim_14 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (D : V → ℤ),
    let D₁ := alg4Step1 G q D
    let Kplus : V → ℤ := fun v => (vertDeg G v : ℤ) - 1
    ((∃ k D₂, Step2Run G q k D₁ D₂) ∧
      ∀ k D₂, Step2Run G q k D₁ D₂ → (k : ℚ) ≤ b_q G q (fun v => Kplus v - D₁ v)) ∧
    (∀ k₂ D₂, Step2Run G q k₂ D₁ D₂ →
      (∃ k₃ D₃, Step3Run G q k₃ D₂ D₃) ∧
      ∀ k₃ D₃, Step3Run G q k₃ D₂ D₃ → (k₃ : ℚ) ≤ b_q G q D₂)

def claim_15 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (D : V → ℤ),
    let D₁ := alg4Step1 G q D
    (∃ k₂ D₂, Step2Run G q k₂ D₁ D₂) ∧
    (¬ ∃ f : ℕ → (V → ℤ), f 0 = D₁ ∧ ∀ n, Step2Step G q (f n) (f (n + 1))) ∧
    (∀ k₂ D₂, Step2Run G q k₂ D₁ D₂ →
      (∃ k₃ D₃, Alg4Step3Run G q k₃ D₂ D₃) ∧
      (¬ ∃ (f : ℕ → (V → ℤ)) (m : ℕ → ℕ), f 0 = D₂ ∧ ∀ n, Alg4Step3Step G q (m n) (f n) (f (n + 1))) ∧
      (∀ k₃ D₃, Alg4Step3Run G q k₃ D₂ D₃ →
        ((k₂ + k₃ : ℕ) : ℚ) < 3 * ∑ v : V, ∑ p : V, jFunc G q p v * (vertDeg G v : ℚ)))

def claim_16 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V),
    Fintype.card {T : Finset E // isSpanningTree G T} = (redLapInt G q).det.natAbs

def claim_17 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
    (G : Multigraph V E) (q : V) (s : ℕ) (n : Fin s → ℕ)
    (_hn : ∀ i : Fin s, 2 ≤ n i)
    (_hdiv : ∀ i : Fin s, (hi : i.val + 1 < s) → n i ∣ n ⟨i.val + 1, hi⟩)
    (g : Fin s → Div0Sub (V := V))
    (_hiso : Function.Bijective (fun a : (i : Fin s) → Fin (n i) =>
      ∑ i : Fin s, (a i : ℤ) • jacMk G (g i)))
    (hs : 0 < s),
    ∀ T : {T : Finset E // isSpanningTree G T},
      ((Finset.univ.filter fun a : (i : Fin s) → Fin (n i) =>
          alg2Tree G q (uniqueQReduced G q
            (fun v => ∑ i : Fin s, ((a i : ℕ) : ℤ) * (g ⟨s - 1, by omega⟩).1 v)) = T.1).card : ℚ) /
        (Fintype.card ((i : Fin s) → Fin (n i)) : ℚ) =
      1 / (Fintype.card {T : Finset E // isSpanningTree G T} : ℚ)


lemma lapInt_cast_rat {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (f : V → ℤ) (v : V) :
    ((lapInt G f v : ℤ) : ℚ) = lapRat G (fun u => (f u : ℚ)) v := by
  simp only [lapInt, lapRat, Int.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

lemma dot_lapRat {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (g f : V → ℚ) :
    ∑ v : V, g v * lapRat G f v =
      ∑ e : E, (g (G.src e) - g (G.dst e)) * (f (G.src e) - f (G.dst e)) := by
  simp_rw [lapRat, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hne : G.src e ≠ G.dst e := G.loopless e
  have hsum : ∑ v : V, g v * (if G.src e = v then f v - f (G.dst e)
      else if G.dst e = v then f v - f (G.src e) else 0) =
      g (G.src e) * (f (G.src e) - f (G.dst e)) +
      g (G.dst e) * (f (G.dst e) - f (G.src e)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (G.src e))]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ (G.dst e)⟩)]
    have hrest : ∑ v ∈ (Finset.univ.erase (G.src e)).erase (G.dst e),
        g v * (if G.src e = v then f v - f (G.dst e)
          else if G.dst e = v then f v - f (G.src e) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      have h1 : G.src e ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1.symm
      have h2 : G.dst e ≠ v := (Finset.mem_erase.mp hv).1.symm
      simp [h1, h2]
    rw [hrest, add_zero, if_pos rfl, if_neg hne, if_pos rfl]
  rw [hsum]
  ring

lemma sum_lapRat {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (f : V → ℚ) :
    ∑ v : V, lapRat G f v = 0 := by
  have h := dot_lapRat G (fun _ => 1) f
  simp at h
  exact h

lemma sum_lapInt {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (f : V → ℤ) :
    divDeg (lapInt G f) = 0 := by
  have h : ((divDeg (lapInt G f) : ℤ) : ℚ) = 0 := by
    simp only [divDeg, Int.cast_sum, lapInt_cast_rat, sum_lapRat]
  exact_mod_cast h

lemma lapRat_symm {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (g f : V → ℚ) :
    ∑ v : V, g v * lapRat G f v = ∑ v : V, f v * lapRat G g v := by
  rw [dot_lapRat, dot_lapRat]
  refine Finset.sum_congr rfl fun e _ => by ring

lemma lapMatRat_mulVec {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (f : V → ℚ) :
    (lapMatRat G).mulVec f = lapRat G f := by
  funext u
  simp only [Matrix.mulVec, dotProduct, lapMatRat, lapMatInt, Matrix.of_apply, lapRat]
  have hdiag : ((vertDeg G u : ℤ) : ℚ) * f u =
      ∑ e : E, if G.src e = u ∨ G.dst e = u then f u else 0 := by
    simp [vertDeg, Finset.sum_ite]
  have hoff : ∀ v : V, v ≠ u →
      ((-(Finset.univ.filter fun e : E =>
        (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)).card : ℤ) : ℚ) * f v =
      ∑ e : E, if (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u) then -f v else 0 := by
    intro v _
    simp only [Int.cast_neg, Int.cast_natCast, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_const_zero, add_zero]
    ring
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  rw [if_pos rfl, hdiag]
  have herase : ∑ v ∈ Finset.univ.erase u,
      ((if u = v then (vertDeg G u : ℤ) else -((Finset.univ.filter fun e : E =>
        (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)).card : ℤ) : ℤ) : ℚ) * f v =
      ∑ v ∈ Finset.univ.erase u, ∑ e : E,
        if (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u) then -f v else 0 := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
    rw [if_neg hvu.symm]
    exact hoff v hvu
  rw [herase, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hne : G.src e ≠ G.dst e := G.loopless e
  by_cases hs : G.src e = u
  · have hd : G.dst e ≠ u := by rw [← hs]; exact hne.symm
    rw [if_pos (Or.inl hs), if_pos hs]
    have hinner : ∑ v ∈ Finset.univ.erase u,
        (if (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u) then -f v else 0) =
        -f (G.dst e) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hd, Finset.mem_univ (G.dst e)⟩)]
      have h0 : ∑ v ∈ (Finset.univ.erase u).erase (G.dst e),
          (if (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u) then -f v else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro v hv
        have hv1 : v ≠ G.dst e := (Finset.mem_erase.mp hv).1
        rw [if_neg]
        rintro (⟨_, h⟩ | ⟨_, h⟩)
        · exact hv1 h.symm
        · exact hd h
      rw [h0, add_zero, if_pos (Or.inl ⟨hs, rfl⟩)]
    rw [hinner]
    ring
  · by_cases hd : G.dst e = u
    · rw [if_pos (Or.inr hd), if_neg hs, if_pos hd]
      have hinner : ∑ v ∈ Finset.univ.erase u,
          (if (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u) then -f v else 0) =
          -f (G.src e) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ (G.src e)⟩)]
        have h0 : ∑ v ∈ (Finset.univ.erase u).erase (G.src e),
            (if (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u) then -f v else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro v hv
          have hv1 : v ≠ G.src e := (Finset.mem_erase.mp hv).1
          rw [if_neg]
          rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact hs h
          · exact hv1 h.symm
        rw [h0, add_zero, if_pos (Or.inr ⟨rfl, hd⟩)]
      rw [hinner]
      ring
    · rw [if_neg (by tauto), if_neg hs, if_neg hd]
      have hinner : ∑ v ∈ Finset.univ.erase u,
          (if (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u) then -f v else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro v _
        rw [if_neg]
        rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact hs h
        · exact hd h
      rw [hinner, add_zero]

lemma lapMatRat_symm {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) : (lapMatRat G)ᵀ = lapMatRat G := by
  ext u v
  simp only [Matrix.transpose_apply, lapMatRat, lapMatInt, Matrix.of_apply]
  by_cases huv : u = v
  · subst huv; simp
  · rw [if_neg huv, if_neg (Ne.symm huv)]
    congr 4
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto

lemma redLapRat_symm {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) : (redLapRat G q)ᵀ = redLapRat G q := by
  ext u v
  simp only [Matrix.transpose_apply, redLapRat, Matrix.of_apply]
  have h := congrFun (congrFun (lapMatRat_symm G) u.1) v.1
  simpa [Matrix.transpose_apply] using h

lemma lapRat_eq_zero_iff_const {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (f : V → ℚ) :
    lapRat G f = 0 ↔ ∀ u v : V, f u = f v := by
  constructor
  · intro h0
    have hdot : ∑ e : E, (f (G.src e) - f (G.dst e)) ^ 2 = 0 := by
      have h := dot_lapRat G f f
      rw [h0] at h
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
      have hsq : ∀ e : E, (f (G.src e) - f (G.dst e)) ^ 2 =
          (f (G.src e) - f (G.dst e)) * (f (G.src e) - f (G.dst e)) := fun e => sq _
      simp_rw [hsq]
      exact h.symm
    have hedge : ∀ e : E, f (G.src e) = f (G.dst e) := by
      intro e
      have hnn : ∀ e' ∈ (Finset.univ : Finset E), 0 ≤ (f (G.src e') - f (G.dst e')) ^ 2 :=
        fun e' _ => sq_nonneg _
      have he0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdot e (Finset.mem_univ e)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp he0)
    intro u v
    induction G.connected u v with
    | refl => rfl
    | tail _ hstep ih =>
      rcases hstep with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ih.trans (hedge e)
      · exact ih.trans (hedge e).symm
  · intro hconst
    funext v
    simp only [lapRat, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro e _
    split_ifs
    · rw [hconst v (G.dst e), sub_self]
    · rw [hconst v (G.src e), sub_self]
    · rfl

lemma redLapRat_mulVec_injective {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) :
    Function.Injective (redLapRat G q).mulVec := by
  intro x y hxy
  have hsub : (redLapRat G q).mulVec (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  let f : V → ℚ := fun v => if hv : v ≠ q then (x - y) ⟨v, hv⟩ else 0
  have hfq : f q = 0 := by simp [f]
  have hlap_ne : ∀ v : V, (hv : v ≠ q) → lapRat G f v = 0 := by
    intro v hv
    rw [← lapMatRat_mulVec]
    have hmul : (lapMatRat G).mulVec f v = (redLapRat G q).mulVec (x - y) ⟨v, hv⟩ := by
      simp only [Matrix.mulVec, dotProduct, redLapRat, Matrix.of_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q), hfq, mul_zero, zero_add]
      refine Finset.sum_bij (fun w hw => ⟨w, (Finset.mem_erase.mp hw).1⟩) ?_ ?_ ?_ ?_
      · intro w _; exact Finset.mem_univ _
      · intro w₁ _ w₂ _ h; exact congrArg Subtype.val h
      · intro w _; exact ⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩
      · intro w hw
        have hne : w ≠ q := (Finset.mem_erase.mp hw).1
        simp [f, hne]
    rw [hmul, hsub, Pi.zero_apply]
  have hlap_q : lapRat G f q = 0 := by
    have hsum := sum_lapRat G f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)] at hsum
    have herase : ∑ v ∈ Finset.univ.erase q, lapRat G f v = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      exact hlap_ne v (Finset.mem_erase.mp hv).1
    rw [herase, add_zero] at hsum
    exact hsum
  have hlap0 : lapRat G f = 0 := by
    funext v
    by_cases hv : v = q
    · subst hv; exact hlap_q
    · exact hlap_ne v hv
  have hconst := (lapRat_eq_zero_iff_const G f).mp hlap0
  funext u
  have hfu : f u.1 = 0 := (hconst u.1 q).trans hfq
  have : (x - y) u = 0 := by simpa [f, u.2] using hfu
  exact sub_eq_zero.mp this

lemma redLapRat_isUnit_det {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) :
    IsUnit (redLapRat G q).det := by
  have hinj : Function.Injective (Matrix.mulVecLin (redLapRat G q)) :=
    redLapRat_mulVec_injective G q
  have hbij : Function.Bijective (Matrix.mulVecLin (redLapRat G q)) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hdet_ne : (redLapRat G q).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hmul0 : (redLapRat G q).mulVec v = (redLapRat G q).mulVec 0 := by
      rw [hv0, Matrix.mulVec_zero]
    exact hv_ne (redLapRat_mulVec_injective G q hmul0)
  exact isUnit_iff_ne_zero.mpr hdet_ne

lemma genInvQ_symm {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) : (genInvQ G q)ᵀ = genInvQ G q := by
  have hinv_symm : ((redLapRat G q)⁻¹)ᵀ = (redLapRat G q)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, redLapRat_symm]
  ext u v
  simp only [Matrix.transpose_apply, genInvQ, Matrix.of_apply]
  split_ifs with hv hu hu
  · have h := congrFun (congrFun hinv_symm ⟨u, hu⟩) ⟨v, hv⟩
    simpa [Matrix.transpose_apply] using h
  · rfl
  · rfl
  · rfl

lemma lapMatRat_mul_genInvQ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (u v : V) :
    (lapMatRat G * genInvQ G q) u v =
      (if u = v then 1 else 0) - (if u = q then 1 else 0) := by
  have hunit := redLapRat_isUnit_det G q
  have hmul : redLapRat G q * (redLapRat G q)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have hcol_sum : ∀ w : V, ∑ x : V, lapMatRat G x w = 0 := by
    intro w
    have h := sum_lapRat G (Pi.single w (1 : ℚ))
    rw [← lapMatRat_mulVec] at h
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h
  by_cases hu : u = q
  · subst u
    have hrow_sum : ∑ x : V, (lapMatRat G * genInvQ G q) x v = 0 := by
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro w _
      rw [← Finset.sum_mul, hcol_sum w, zero_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)] at hrow_sum
    have hother : ∀ x : V, x ≠ q → (lapMatRat G * genInvQ G q) x v =
        if x = v then 1 else 0 := by
      intro x hx
      simp only [Matrix.mul_apply, genInvQ, Matrix.of_apply]
      by_cases hv : v = q
      · subst v
        have h0 : ∑ w : V, lapMatRat G x w * (if hw : w ≠ q then if hq : q ≠ q then
            (redLapRat G q)⁻¹ ⟨w, hw⟩ ⟨q, hq⟩ else 0 else 0) = 0 := by
          apply Finset.sum_eq_zero; intro w _; simp
        rw [h0, if_neg hx]
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
        simp only [ne_eq, not_true_eq_false, ↓reduceDIte, mul_zero, zero_add]
        have hbij : ∑ w ∈ Finset.univ.erase q,
            lapMatRat G x w * (if hw : w ≠ q then if hv' : v ≠ q then
              (redLapRat G q)⁻¹ ⟨w, hw⟩ ⟨v, hv'⟩ else 0 else 0) =
            (redLapRat G q * (redLapRat G q)⁻¹) ⟨x, hx⟩ ⟨v, hv⟩ := by
          simp only [Matrix.mul_apply, redLapRat, Matrix.of_apply]
          refine Finset.sum_bij (fun w hw => ⟨w, (Finset.mem_erase.mp hw).1⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro w _; exact ⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩
          · intro w hw
            have hne : w ≠ q := (Finset.mem_erase.mp hw).1
            simp [hne, hv]
        rw [hbij, hmul, Matrix.one_apply]
        by_cases hxv : x = v
        · subst hxv; simp
        · simp [hxv]
    have herase : ∑ x ∈ Finset.univ.erase q, (lapMatRat G * genInvQ G q) x v =
        if q = v then 0 else 1 := by
      rw [Finset.sum_congr rfl fun x hx => hother x (Finset.mem_erase.mp hx).1]
      by_cases hqv : q = v
      · subst hqv
        rw [if_pos rfl]
        apply Finset.sum_eq_zero
        intro x hx
        rw [if_neg (Finset.mem_erase.mp hx).1]
      · rw [if_neg hqv]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hqv, Finset.mem_univ v⟩)]
        have h0 : ∑ x ∈ (Finset.univ.erase q).erase v, (if x = v then (1 : ℚ) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          rw [if_neg (Finset.mem_erase.mp hx).1]
        rw [h0, add_zero, if_pos rfl]
    rw [herase] at hrow_sum
    by_cases hqv : q = v
    · subst hqv; simp at hrow_sum ⊢; linarith
    · simp [hqv] at hrow_sum ⊢; linarith
  · simp only [Matrix.mul_apply, genInvQ, Matrix.of_apply, if_neg hu, sub_zero]
    by_cases hv : v = q
    · subst hv
      rw [if_neg hu]
      apply Finset.sum_eq_zero; intro w _; simp
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
      simp only [ne_eq, not_true_eq_false, ↓reduceDIte, mul_zero, zero_add]
      have hbij : ∑ w ∈ Finset.univ.erase q,
          lapMatRat G u w * (if hw : w ≠ q then if hv' : v ≠ q then
            (redLapRat G q)⁻¹ ⟨w, hw⟩ ⟨v, hv'⟩ else 0 else 0) =
          (redLapRat G q * (redLapRat G q)⁻¹) ⟨u, hu⟩ ⟨v, hv⟩ := by
        simp only [Matrix.mul_apply, redLapRat, Matrix.of_apply]
        refine Finset.sum_bij (fun w hw => ⟨w, (Finset.mem_erase.mp hw).1⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro w _; exact ⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩
        · intro w hw
          have hne : w ≠ q := (Finset.mem_erase.mp hw).1
          simp [hne, hv]
      rw [hbij, hmul, Matrix.one_apply]
      by_cases huv : u = v
      · subst huv; simp
      · simp [huv]

lemma lapRat_genInvQ_mulVec {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (D : V → ℚ) :
    lapRat G ((genInvQ G q).mulVec D) =
      fun u => D u - if u = q then ∑ v : V, D v else 0 := by
  rw [← lapMatRat_mulVec, Matrix.mulVec_mulVec]
  funext u
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [lapMatRat_mul_genInvQ G q u]
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  split_ifs <;> simp

lemma genInvQ_mulVec_apply_q {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (D : V → ℚ) :
    (genInvQ G q).mulVec D q = 0 := by
  simp [Matrix.mulVec, dotProduct, genInvQ]

lemma lapMatRat_mul_genInvQ_mul {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) :
    lapMatRat G * genInvQ G q * lapMatRat G = lapMatRat G := by
  ext u v
  rw [Matrix.mul_apply]
  simp_rw [lapMatRat_mul_genInvQ G q u]
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hcol : ∑ x : V, lapMatRat G x v = 0 := by
    have h := sum_lapRat G (Pi.single v (1 : ℚ))
    rw [← lapMatRat_mulVec] at h
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h
  split_ifs
  · rw [hcol, sub_zero]
  · simp

lemma exists_lapRat_eq {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (D : V → ℚ) (hdeg : ∑ v : V, D v = 0) :
    ∃ f : V → ℚ, lapRat G f = D ∧ f q = 0 := by
  refine ⟨(genInvQ G q).mulVec D, ?_, genInvQ_mulVec_apply_q G q D⟩
  rw [lapRat_genInvQ_mulVec G q D, hdeg]
  funext u; simp

lemma energy_indep_genInv {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (L : Matrix V V ℚ)
    (hL : lapMatRat G * L * lapMatRat G = lapMatRat G)
    (D₁ D₂ f₁ f₂ : V → ℚ)
    (hf₁ : lapRat G f₁ = D₁) (hf₂ : lapRat G f₂ = D₂) :
    dotProduct D₁ (L.mulVec D₂) = ∑ v : V, f₁ v * lapRat G f₂ v := by
  rw [← hf₁, ← hf₂, ← lapMatRat_mulVec, ← lapMatRat_mulVec]
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, lapMatRat_symm,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hL, lapMatRat_mulVec]
  rfl

theorem prove_claim_1 : claim_1 := by
  intro V E _ _ _ _ G L hL D hdeg
  haveI := G.nonempty
  let q : V := Classical.arbitrary V
  have hdegQ : ∑ v : V, (D v : ℚ) = 0 := by
    have : ((divDeg D : ℤ) : ℚ) = 0 := by rw [hdeg]; rfl
    simpa [divDeg] using this
  obtain ⟨f, hf, _⟩ := exists_lapRat_eq G q (fun v => (D v : ℚ)) hdegQ
  have heq : dotProduct (fun v => (D v : ℚ)) (L.mulVec (fun v => (D v : ℚ))) =
      ∑ e : E, (f (G.src e) - f (G.dst e)) ^ 2 := by
    rw [energy_indep_genInv G L hL _ _ f f hf hf, dot_lapRat]
    refine Finset.sum_congr rfl fun e _ => by ring
  rw [heq]
  constructor
  · exact Finset.sum_nonneg fun e _ => sq_nonneg _
  · constructor
    · intro h0
      have hedge : ∀ e : E, f (G.src e) = f (G.dst e) := by
        intro e
        have he0 := (Finset.sum_eq_zero_iff_of_nonneg (fun e' _ => sq_nonneg _)).mp
          h0 e (Finset.mem_univ e)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp he0)
      have hconst : ∀ u v : V, f u = f v := by
        intro u v
        induction G.connected u v with
        | refl => rfl
        | tail _ hstep ih =>
          rcases hstep with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ih.trans (hedge e)
          · exact ih.trans (hedge e).symm
      have hlap0 : lapRat G f = 0 := (lapRat_eq_zero_iff_const G f).mpr hconst
      rw [hf] at hlap0
      funext v
      have : (D v : ℚ) = 0 := congrFun hlap0 v
      exact_mod_cast this
    · intro hD0
      have hlap0 : lapRat G f = 0 := by rw [hf, hD0]; funext v; simp
      have hconst := (lapRat_eq_zero_iff_const G f).mp hlap0
      apply Finset.sum_eq_zero
      intro e _
      rw [hconst (G.src e) (G.dst e), sub_self, zero_pow two_ne_zero]

lemma outdeg_eq_sum_indicator {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (A : Finset V) (v : V) :
    (outdeg G A v : ℤ) = ∑ e : E,
      if G.src e = v ∧ G.dst e ∉ A then (1 : ℤ)
      else if G.dst e = v ∧ G.src e ∉ A then 1
      else 0 := by
  simp only [outdeg]
  have h1 : ((Finset.univ.filter fun e : E =>
      (G.src e = v ∧ G.dst e ∉ A) ∨ (G.dst e = v ∧ G.src e ∉ A)).card : ℤ) =
      ∑ e : E, if (G.src e = v ∧ G.dst e ∉ A) ∨ (G.dst e = v ∧ G.src e ∉ A) then (1 : ℤ) else 0 := by
    simp [Finset.sum_ite]
  rw [h1]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h1' : G.src e = v ∧ G.dst e ∉ A
  · simp [h1']
  · by_cases h2' : G.dst e = v ∧ G.src e ∉ A
    · simp [h1', h2']
    · simp [h1', h2']

lemma lapInt_charFn_on_mem {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (A : Finset V) (v : V) (hv : v ∈ A) :
    lapInt G (charFn A) v = (outdeg G A v : ℤ) := by
  rw [outdeg_eq_sum_indicator]
  simp only [lapInt, charFn]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hne : G.src e ≠ G.dst e := G.loopless e
  by_cases hs : G.src e = v
  · have hd : G.dst e ≠ v := by rw [← hs]; exact hne.symm
    rw [if_pos hs]
    by_cases hda : G.dst e ∈ A
    · simp [hs, hd, hv, hda]
    · simp [hs, hv, hda]
  · by_cases hd : G.dst e = v
    · rw [if_neg hs, if_pos hd]
      by_cases hsa : G.src e ∈ A
      · simp [hs, hd, hv, hsa]
      · simp [hs, hd, hv, hsa]
    · simp [hs, hd]

lemma cutSize_eq_sum_outdeg {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (A : Finset V) :
    (cutSize G A : ℤ) = ∑ v ∈ A, (outdeg G A v : ℤ) := by
  simp_rw [outdeg_eq_sum_indicator]
  rw [Finset.sum_comm]
  have hcut : (cutSize G A : ℤ) =
      ∑ e : E, if (G.src e ∈ A ∧ G.dst e ∉ A) ∨ (G.dst e ∈ A ∧ G.src e ∉ A) then (1 : ℤ) else 0 := by
    simp [cutSize, Finset.sum_ite]
  rw [hcut]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hs : G.src e ∈ A
  · by_cases hd : G.dst e ∈ A
    · rw [if_neg (by tauto)]
      symm
      apply Finset.sum_eq_zero
      intro v _
      simp [hs, hd]
    · rw [if_pos (Or.inl ⟨hs, hd⟩)]
      symm
      rw [← Finset.add_sum_erase _ _ hs]
      have h0 : ∑ v ∈ A.erase (G.src e),
          (if G.src e = v ∧ G.dst e ∉ A then (1 : ℤ)
            else if G.dst e = v ∧ G.src e ∉ A then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro v hv
        have hne : v ≠ G.src e := (Finset.mem_erase.mp hv).1
        simp [hne.symm, hs]
      rw [h0, add_zero, if_pos ⟨rfl, hd⟩]
  · by_cases hd : G.dst e ∈ A
    · rw [if_pos (Or.inr ⟨hd, hs⟩)]
      symm
      rw [← Finset.add_sum_erase _ _ hd]
      have h0 : ∑ v ∈ A.erase (G.dst e),
          (if G.src e = v ∧ G.dst e ∉ A then (1 : ℤ)
            else if G.dst e = v ∧ G.src e ∉ A then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro v hv
        have hne : v ≠ G.dst e := (Finset.mem_erase.mp hv).1
        have hne2 : G.src e ≠ v := fun h => hs (h ▸ (Finset.mem_erase.mp hv).2)
        simp [hne2, hne.symm]
      rw [h0, add_zero, if_neg (fun h : G.src e = G.dst e ∧ G.dst e ∉ A => G.loopless e h.1),
          if_pos ⟨rfl, hs⟩]
    · rw [if_neg (by tauto)]
      symm
      apply Finset.sum_eq_zero
      intro v hv
      have h1 : G.src e ≠ v := fun h => hs (h ▸ hv)
      have h2 : G.dst e ≠ v := fun h => hd (h ▸ hv)
      simp [h1, h2]

theorem prove_claim_2 : claim_2 := by
  intro V E _ _ _ _ G f
  dsimp only
  constructor
  · intro v hv
    have hvmax : ∀ w : V, f w ≤ f v := (Finset.mem_filter.mp hv).2
    rw [outdeg_eq_sum_indicator]
    simp only [lapInt]
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases hs : G.src e = v
    · rw [if_pos hs]
      by_cases hd : G.dst e ∈ Finset.univ.filter fun u => ∀ w : V, f w ≤ f u
      · have hnot : ¬ (G.src e = v ∧ G.dst e ∉ Finset.univ.filter fun u => ∀ w : V, f w ≤ f u) :=
          by simp [hd]
        have hnot2 : ¬ (G.dst e = v ∧ G.src e ∉ Finset.univ.filter fun u => ∀ w : V, f w ≤ f u) :=
          by intro h; exact G.loopless e (hs.trans h.1.symm)
        rw [if_neg hnot, if_neg hnot2]
        have := hvmax (G.dst e)
        omega
      · rw [if_pos ⟨hs, hd⟩]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hd
        rcases hd with ⟨w, hw⟩
        have := hvmax w
        omega
    · by_cases hd : G.dst e = v
      · rw [if_neg hs, if_pos hd]
        by_cases hsa : G.src e ∈ Finset.univ.filter fun u => ∀ w : V, f w ≤ f u
        · rw [if_neg (by simp [hs]), if_neg (by simp [hsa])]
          have := hvmax (G.src e)
          omega
        · rw [if_neg (by simp [hs]), if_pos ⟨hd, hsa⟩]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hsa
          rcases hsa with ⟨w, hw⟩
          have := hvmax w
          omega
      · rw [if_neg hs, if_neg hd, if_neg (by simp [hs]), if_neg (by simp [hd])]
  · intro v hv
    have hvmin : ∀ w : V, f v ≤ f w := (Finset.mem_filter.mp hv).2
    rw [outdeg_eq_sum_indicator, ← Finset.sum_neg_distrib]
    simp only [lapInt]
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases hs : G.src e = v
    · rw [if_pos hs]
      by_cases hd : G.dst e ∈ Finset.univ.filter fun u => ∀ w : V, f u ≤ f w
      · have hnot : ¬ (G.src e = v ∧ G.dst e ∉ Finset.univ.filter fun u => ∀ w : V, f u ≤ f w) :=
          by simp [hd]
        have hnot2 : ¬ (G.dst e = v ∧ G.src e ∉ Finset.univ.filter fun u => ∀ w : V, f u ≤ f w) :=
          by intro h; exact G.loopless e (hs.trans h.1.symm)
        rw [if_neg hnot, if_neg hnot2, neg_zero]
        have := hvmin (G.dst e)
        omega
      · rw [if_pos ⟨hs, hd⟩]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hd
        rcases hd with ⟨w, hw⟩
        have := hvmin w
        omega
    · by_cases hd : G.dst e = v
      · rw [if_neg hs, if_pos hd]
        by_cases hsa : G.src e ∈ Finset.univ.filter fun u => ∀ w : V, f u ≤ f w
        · rw [if_neg (by simp [hs]), if_neg (by simp [hsa]), neg_zero]
          have := hvmin (G.src e)
          omega
        · rw [if_neg (by simp [hs]), if_pos ⟨hd, hsa⟩]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hsa
          rcases hsa with ⟨w, hw⟩
          have := hvmin w
          omega
      · rw [if_neg hs, if_neg hd, if_neg (by simp [hs]), if_neg (by simp [hd]), neg_zero]

lemma exists_cut_edge {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (A : Finset V) (hAne : A.Nonempty) (hAneq : A ≠ Finset.univ) :
    ∃ v ∈ A, 0 < outdeg G A v := by
  obtain ⟨u, hu⟩ := hAne
  have hnot : ∃ w : V, w ∉ A := by
    by_contra hall
    push_neg at hall
    apply hAneq
    ext x
    simp [hall x]
  obtain ⟨w, hw⟩ := hnot
  have hstep : ∀ x y : V,
      Relation.ReflTransGen
        (fun a b => ∃ e : E, (G.src e = a ∧ G.dst e = b) ∨ (G.src e = b ∧ G.dst e = a)) x y →
      x ∈ A → y ∉ A → ∃ v ∈ A, 0 < outdeg G A v := by
    intro x y hrel
    induction hrel with
    | refl => intro hx hy; exact absurd hx hy
    | @tail b c _ hxy ih =>
      intro hx hc
      by_cases hb : b ∈ A
      · refine ⟨b, hb, ?_⟩
        rcases hxy with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨h1, h2 ▸ hc⟩⟩⟩
        · exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨h2, h1 ▸ hc⟩⟩⟩
      · exact ih hx hb
  exact hstep u w (G.connected u w) hu hw

theorem prove_claim_3 : claim_3 := by
  intro V E _ _ _ _ G f ⟨u₀, w₀, hne⟩
  haveI := G.nonempty
  have h2 := prove_claim_2 V E G f
  dsimp only at h2
  constructor
  · obtain ⟨vmax, _, hmax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    let Amax : Finset V := Finset.univ.filter fun v => ∀ w : V, f w ≤ f v
    have hneA : Amax.Nonempty := ⟨vmax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w => hmax w (Finset.mem_univ w)⟩⟩
    have hneqA : Amax ≠ Finset.univ := by
      intro hall
      have hu : u₀ ∈ Amax := hall ▸ Finset.mem_univ u₀
      have hw : w₀ ∈ Amax := hall ▸ Finset.mem_univ w₀
      have h1 := (Finset.mem_filter.mp hu).2 w₀
      have h2' := (Finset.mem_filter.mp hw).2 u₀
      exact hne (le_antisymm h2' h1)
    obtain ⟨v, hv, hout⟩ := exists_cut_edge G Amax hneA hneqA
    have hge : (outdeg G Amax v : ℤ) ≤ lapInt G f v := h2.1 v hv
    exact ⟨v, (Finset.mem_filter.mp hv).2, by omega⟩
  · obtain ⟨vmin, _, hmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    let Amin : Finset V := Finset.univ.filter fun v => ∀ w : V, f v ≤ f w
    have hneA : Amin.Nonempty := ⟨vmin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w => hmin w (Finset.mem_univ w)⟩⟩
    have hneqA : Amin ≠ Finset.univ := by
      intro hall
      have hu : u₀ ∈ Amin := hall ▸ Finset.mem_univ u₀
      have hw : w₀ ∈ Amin := hall ▸ Finset.mem_univ w₀
      have h1 := (Finset.mem_filter.mp hu).2 w₀
      have h2' := (Finset.mem_filter.mp hw).2 u₀
      exact hne (le_antisymm h1 h2')
    obtain ⟨v, hv, hout⟩ := exists_cut_edge G Amin hneA hneqA
    have hle : lapInt G f v ≤ -(outdeg G Amin v : ℤ) := h2.2 v hv
    exact ⟨v, (Finset.mem_filter.mp hv).2, by omega⟩

lemma energyPairing_eq_genInvQ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (D₁ D₂ : V → ℤ)
    (h1 : divDeg D₁ = 0) (h2 : divDeg D₂ = 0) :
    energyPairing G D₁ D₂ =
      dotProduct (fun v => (D₁ v : ℚ)) ((genInvQ G q).mulVec (fun v => (D₂ v : ℚ))) := by
  haveI := G.nonempty
  have hd1 : ∑ v : V, (D₁ v : ℚ) = 0 := by
    have : ((divDeg D₁ : ℤ) : ℚ) = 0 := by rw [h1]; rfl
    simpa [divDeg] using this
  have hd2 : ∑ v : V, (D₂ v : ℚ) = 0 := by
    have : ((divDeg D₂ : ℤ) : ℚ) = 0 := by rw [h2]; rfl
    simpa [divDeg] using this
  obtain ⟨f₁, hf₁, _⟩ := exists_lapRat_eq G q (fun v => (D₁ v : ℚ)) hd1
  obtain ⟨f₂, hf₂, _⟩ := exists_lapRat_eq G q (fun v => (D₂ v : ℚ)) hd2
  have hA := energy_indep_genInv G (genInvQ G (Classical.arbitrary V))
    (lapMatRat_mul_genInvQ_mul G _) _ _ f₁ f₂ hf₁ hf₂
  have hB := energy_indep_genInv G (genInvQ G q)
    (lapMatRat_mul_genInvQ_mul G q) _ _ f₁ f₂ hf₁ hf₂
  exact hA.trans hB.symm

lemma divDeg_subDegQ {V : Type} [Fintype V] [DecidableEq V] (q : V) (D : V → ℤ) :
    divDeg (subDegQ q D) = 0 := by
  simp [divDeg, subDegQ, Finset.sum_sub_distrib]

lemma energyPairingQ_eq_sum_jFunc {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (D₁ D₂ : V → ℤ) :
    energyPairingQ G q D₁ D₂ =
      ∑ u : V, ∑ v : V, (D₁ u : ℚ) * jFunc G q u v * (D₂ v : ℚ) := by
  unfold energyPairingQ
  rw [energyPairing_eq_genInvQ G q _ _ (divDeg_subDegQ q D₁) (divDeg_subDegQ q D₂)]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, jFunc]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases hu : u = q
  · subst hu; simp [genInvQ]
  · by_cases hv : v = q
    · subst hv; simp [genInvQ]
    · simp [subDegQ, hu, hv]; ring

lemma energyPairingQ_symm {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (D₁ D₂ : V → ℤ) :
    energyPairingQ G q D₁ D₂ = energyPairingQ G q D₂ D₁ := by
  rw [energyPairingQ_eq_sum_jFunc, energyPairingQ_eq_sum_jFunc, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have hsymm : jFunc G q v u = jFunc G q u v := by
    have h := congrFun (congrFun (genInvQ_symm G q) u) v
    simpa [jFunc, Matrix.transpose_apply] using h
  rw [hsymm]; ring

lemma energyPairingQ_add_left {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (D₁ D₂ D₃ : V → ℤ) :
    energyPairingQ G q (fun v => D₁ v + D₂ v) D₃ =
      energyPairingQ G q D₁ D₃ + energyPairingQ G q D₂ D₃ := by
  simp only [energyPairingQ_eq_sum_jFunc, Int.cast_add, add_mul, Finset.sum_add_distrib]

lemma energyPairingQ_add_right {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (D₁ D₂ D₃ : V → ℤ) :
    energyPairingQ G q D₁ (fun v => D₂ v + D₃ v) =
      energyPairingQ G q D₁ D₂ + energyPairingQ G q D₁ D₃ := by
  rw [energyPairingQ_symm, energyPairingQ_add_left, energyPairingQ_symm, energyPairingQ_symm G q D₃ D₁]

lemma energyPairingQ_lapInt_right {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (D f : V → ℤ) :
    energyPairingQ G q D (lapInt G f) =
      ∑ v : V, (D v : ℚ) * (f v : ℚ) - (divDeg D : ℚ) * (f q : ℚ) := by
  unfold energyPairingQ
  rw [energyPairing_eq_genInvQ G q _ _ (divDeg_subDegQ q D) (divDeg_subDegQ q (lapInt G f))]
  have hsub : subDegQ q (lapInt G f) = lapInt G f := by
    funext v; simp [subDegQ, sum_lapInt]
  rw [hsub]
  have hd : ∑ v : V, ((subDegQ q D v : ℤ) : ℚ) = 0 := by
    have : ((divDeg (subDegQ q D) : ℤ) : ℚ) = 0 := by rw [divDeg_subDegQ]; rfl
    simpa [divDeg] using this
  obtain ⟨g, hg, _⟩ := exists_lapRat_eq G q (fun v => (subDegQ q D v : ℚ)) hd
  have hlapf : lapRat G (fun v => (f v : ℚ)) = fun v => (lapInt G f v : ℚ) := by
    funext v; exact (lapInt_cast_rat G f v).symm
  rw [energy_indep_genInv G (genInvQ G q) (lapMatRat_mul_genInvQ_mul G q) _ _ g _ hg hlapf]
  rw [lapRat_symm, hg]
  simp only [subDegQ, Int.cast_sub, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
    Int.cast_ite, Int.cast_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [mul_comm (f q : ℚ) (divDeg D : ℚ)]
  refine congrArg (· - (divDeg D : ℚ) * (f q : ℚ)) ?_
  refine Finset.sum_congr rfl fun v _ => by ring

theorem prove_claim_4 : claim_4 := by
  intro V E _ _ _ _ G q D
  constructor
  · intro f
    dsimp only
    let E' : V → ℤ := fun v => D v + lapInt G f v
    have hdegE : divDeg E' = divDeg D := by
      simp only [E', divDeg, Finset.sum_add_distrib]
      change divDeg D + divDeg (lapInt G f) = divDeg D
      rw [sum_lapInt, add_zero]
    unfold E_q
    change energyPairingQ G q (fun v => D v + lapInt G f v) (fun v => D v + lapInt G f v) = _
    rw [energyPairingQ_add_left, energyPairingQ_add_right, energyPairingQ_add_right]
    rw [energyPairingQ_symm G q (lapInt G f) D]
    have hcombine :
        energyPairingQ G q D (lapInt G f) +
        (energyPairingQ G q D (lapInt G f) + energyPairingQ G q (lapInt G f) (lapInt G f)) =
        energyPairingQ G q (fun v => D v + (D v + lapInt G f v)) (lapInt G f) := by
      rw [energyPairingQ_add_left, energyPairingQ_add_left]
    have hcalc : energyPairingQ G q D D + energyPairingQ G q D (lapInt G f) +
        (energyPairingQ G q D (lapInt G f) + energyPairingQ G q (lapInt G f) (lapInt G f)) =
        energyPairingQ G q D D +
        energyPairingQ G q (fun v => D v + (D v + lapInt G f v)) (lapInt G f) := by
      rw [← hcombine]; ring
    rw [hcalc, energyPairingQ_lapInt_right]
    have hdegSum : divDeg (fun v => D v + (D v + lapInt G f v)) = 2 * divDeg E' := by
      have : divDeg (fun v => D v + E' v) = divDeg D + divDeg E' := by
        simp [divDeg, Finset.sum_add_distrib]
      change divDeg (fun v => D v + E' v) = 2 * divDeg E'
      rw [this, hdegE]; ring
    rw [hdegSum]
    push_cast
    ring
  · intro A hqA
    dsimp only
    let E' : V → ℤ := fun v => D v - lapInt G (charFn A) v
    have hneg : ∀ v : V, lapInt G (fun u => -charFn A u) v = -lapInt G (charFn A) v := by
      intro v
      simp only [lapInt, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    have hE' : E' = fun v => D v + lapInt G (fun u => -charFn A u) v := by
      funext v; simp [E', hneg, sub_eq_add_neg]
    have hparta := by
      have h1 : E_q G q (fun v => D v + lapInt G (fun u => -charFn A u) v) =
          E_q G q D +
            (∑ v : V, ((D v + (D v + lapInt G (fun u => -charFn A u) v) : ℤ) : ℚ) *
              ((-charFn A v : ℤ) : ℚ)) -
            2 * (divDeg (fun v => D v + lapInt G (fun u => -charFn A u) v) : ℚ) *
              ((-charFn A q : ℤ) : ℚ) := by
        unfold E_q
        rw [energyPairingQ_add_left, energyPairingQ_add_right, energyPairingQ_add_right,
            energyPairingQ_symm G q (lapInt G _) D]
        have hcomb : energyPairingQ G q D D + energyPairingQ G q D (lapInt G (fun u => -charFn A u)) +
            (energyPairingQ G q D (lapInt G (fun u => -charFn A u)) +
              energyPairingQ G q (lapInt G (fun u => -charFn A u)) (lapInt G (fun u => -charFn A u))) =
            energyPairingQ G q D D +
            energyPairingQ G q (fun v => D v + (D v + lapInt G (fun u => -charFn A u) v))
              (lapInt G (fun u => -charFn A u)) := by
          rw [energyPairingQ_add_left, energyPairingQ_add_left]; ring
        rw [hcomb, energyPairingQ_lapInt_right]
        have hdeg1 : divDeg (fun v => D v + lapInt G (fun u => -charFn A u) v) = divDeg D := by
          simp only [divDeg, Finset.sum_add_distrib]
          change divDeg D + divDeg (lapInt G _) = divDeg D
          rw [sum_lapInt, add_zero]
        have hdeg2 : divDeg (fun v => D v + (D v + lapInt G (fun u => -charFn A u) v)) =
            2 * divDeg (fun v => D v + lapInt G (fun u => -charFn A u) v) := by
          simp only [divDeg, Finset.sum_add_distrib]
          change divDeg D + (divDeg D + divDeg (lapInt G _)) = 2 * (divDeg D + divDeg (lapInt G _))
          rw [sum_lapInt]; ring
        rw [hdeg2]; push_cast; ring
      exact h1
    rw [← hE'] at hparta
    have hq0 : charFn A q = 0 := by simp [charFn, hqA]
    rw [hq0, neg_zero, Int.cast_zero, mul_zero, sub_zero] at hparta
    have hsumA : (∑ v : V, ((D v + (D v + lapInt G (fun u => -charFn A u) v) : ℤ) : ℚ) *
        ((-charFn A v : ℤ) : ℚ)) = -(∑ v ∈ A, ((D v + E' v : ℤ) : ℚ)) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_subset (Finset.subset_univ A)]
      · refine Finset.sum_congr rfl fun v hv => ?_
        have hEv : D v + lapInt G (fun u => -charFn A u) v = E' v := congrFun hE'.symm v
        rw [hEv]; simp [charFn, hv]
      · intro v _ hv
        simp [charFn, hv]
    rw [hsumA] at hparta
    have heq_b : E_q G q E' = E_q G q D - ∑ v ∈ A, ((D v + E' v : ℤ) : ℚ) := by
      linarith
    refine ⟨heq_b, ?_⟩
    intro heff
    rw [heq_b]
    have hineq : (cutSize G A : ℚ) ≤ ∑ v ∈ A, ((D v + E' v : ℤ) : ℚ) := by
      have hcutZ : (cutSize G A : ℤ) ≤ ∑ v ∈ A, (D v + E' v) := by
        rw [cutSize_eq_sum_outdeg]
        refine Finset.sum_le_sum fun v hv => ?_
        have hlapv := lapInt_charFn_on_mem G A v hv
        have hEv : E' v = D v - (outdeg G A v : ℤ) := by
          dsimp [E']; rw [hlapv]
        have hpos := heff v hv
        omega
      have hcast : ((cutSize G A : ℤ) : ℚ) ≤ ((∑ v ∈ A, (D v + E' v) : ℤ) : ℚ) := by
        exact_mod_cast hcutZ
      simpa using hcast
    linarith

theorem prove_claim_5 : claim_5 := by
  intro V E _ _ _ _ G q D
  constructor
  · intro f
    dsimp only
    unfold b_q
    rw [energyPairingQ_add_right, energyPairingQ_lapInt_right]
    have h1 : divDeg (fun _ : V => (1 : ℤ)) = (Fintype.card V : ℤ) := by simp [divDeg]
    rw [h1]
    simp only [Int.cast_one, one_mul, Int.cast_sub, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Int.cast_natCast]
  · intro A hqA
    dsimp only
    have hneg : ∀ v : V, lapInt G (fun u => -charFn A u) v = -lapInt G (charFn A) v := by
      intro v
      simp only [lapInt, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    have hE' : (fun v => D v - lapInt G (charFn A) v) =
        fun v => D v + lapInt G (fun u => -charFn A u) v := by
      funext v; simp [hneg, sub_eq_add_neg]
    rw [hE']
    unfold b_q
    rw [energyPairingQ_add_right, energyPairingQ_lapInt_right]
    have hq0 : charFn A q = 0 := by simp [charFn, hqA]
    rw [hq0, neg_zero, Int.cast_zero, mul_zero, sub_zero]
    have hsum : (∑ v : V, ((1 : ℤ) : ℚ) * ((-charFn A v : ℤ) : ℚ)) = -(A.card : ℚ) := by
      simp only [Int.cast_one, one_mul, Int.cast_neg, Finset.sum_neg_distrib]
      congr 1
      simp [charFn, Finset.sum_ite]
    rw [hsum, sub_eq_add_neg]

lemma lapRat_jFunc {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q p : V) :
    lapRat G (jFunc G q p) = fun v => (if v = p then (1 : ℚ) else 0) - if v = q then 1 else 0 := by
  have hj : jFunc G q p = (genInvQ G q).mulVec (fun w => if w = p then (1 : ℚ) else 0) := by
    funext v
    have hsymm : jFunc G q p v = genInvQ G q v p := by
      have h := congrFun (congrFun (genInvQ_symm G q) v) p
      simpa [jFunc, Matrix.transpose_apply] using h
    rw [hsymm]
    simp [Matrix.mulVec, dotProduct]
  rw [hj, lapRat_genInvQ_mulVec]
  funext v
  simp

lemma jFunc_nonneg {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q p v : V) : 0 ≤ jFunc G q p v := by
  haveI := G.nonempty
  obtain ⟨vmin, _, hmin⟩ := Finset.exists_min_image Finset.univ (jFunc G q p) Finset.univ_nonempty
  let Amin : Finset V := Finset.univ.filter fun u => ∀ w : V, jFunc G q p u ≤ jFunc G q p w
  have hmin_mem : vmin ∈ Amin :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w => hmin w (Finset.mem_univ w)⟩
  suffices hq_mem : q ∈ Amin by
    have hle := (Finset.mem_filter.mp hq_mem).2 v
    have hq0 : jFunc G q p q = 0 := by simp [jFunc, genInvQ]
    linarith
  by_contra hq_not
  have hne : Amin ≠ Finset.univ := fun hall => hq_not (hall ▸ Finset.mem_univ q)
  obtain ⟨u, hu, hout⟩ := exists_cut_edge G Amin ⟨vmin, hmin_mem⟩ hne
  have humin : ∀ w : V, jFunc G q p u ≤ jFunc G q p w := (Finset.mem_filter.mp hu).2
  have huq : u ≠ q := fun h => hq_not (h ▸ hu)
  have hlap_ge : 0 ≤ lapRat G (jFunc G q p) u := by
    rw [lapRat_jFunc G q p]
    simp [huq]
    split_ifs <;> norm_num
  have hlap_lt : lapRat G (jFunc G q p) u < 0 := by
    simp only [lapRat]
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hout
    have he₀' := (Finset.mem_filter.mp he₀).2
    have hle0 : ∀ e ∈ (Finset.univ : Finset E),
        (if G.src e = u then jFunc G q p u - jFunc G q p (G.dst e)
          else if G.dst e = u then jFunc G q p u - jFunc G q p (G.src e) else 0) ≤ 0 := by
      intro e _
      split_ifs
      · linarith [humin (G.dst e)]
      · linarith [humin (G.src e)]
      · exact le_rfl
    have hlt0 : (if G.src e₀ = u then jFunc G q p u - jFunc G q p (G.dst e₀)
        else if G.dst e₀ = u then jFunc G q p u - jFunc G q p (G.src e₀) else 0) < 0 := by
      rcases he₀' with ⟨hs, hdnot⟩ | ⟨hd, hsnot⟩
      · rw [if_pos hs]
        simp only [Amin, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hdnot
        rcases hdnot with ⟨w, hw⟩
        linarith [humin w]
      · have hsne : G.src e₀ ≠ u := fun h => G.loopless e₀ (h.trans hd.symm)
        rw [if_neg hsne, if_pos hd]
        simp only [Amin, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hsnot
        rcases hsnot with ⟨w, hw⟩
        linarith [humin w]
    exact Finset.sum_lt_sum hle0 ⟨e₀, Finset.mem_univ e₀, hlt0⟩ |>.trans_eq (by simp)
  linarith

theorem prove_claim_6 : claim_6 := by
  intro V E _ _ _ _ G q
  let g₀ : V → ℚ := fun v => ∑ p : V, jFunc G q p v
  have hg₀_lap : ∀ v : V, lapRat G g₀ v = 1 - if v = q then (Fintype.card V : ℚ) else 0 := by
    intro v
    have hlin : lapRat G g₀ v = ∑ p : V, lapRat G (jFunc G q p) v := by
      simp only [g₀, lapRat]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> simp [Finset.sum_sub_distrib]
    rw [hlin]
    simp_rw [lapRat_jFunc G q]
    simp [Finset.sum_sub_distrib]
  have hg₀_q : g₀ q = 0 := by
    simp [g₀, jFunc, genInvQ]
  have huniq : ∀ gq : V → ℚ,
      (∀ v : V, lapRat G gq v = 1 - if v = q then (Fintype.card V : ℚ) else 0) →
      gq q = 0 → gq = g₀ := by
    intro gq hlap hq0
    have hdiff : lapRat G (fun v => gq v - g₀ v) = 0 := by
      funext v
      simp only [Pi.zero_apply]
      have hlin : lapRat G (fun u => gq u - g₀ u) v = lapRat G gq v - lapRat G g₀ v := by
        simp only [lapRat, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> ring
      rw [hlin, hlap v, hg₀_lap v, sub_self]
    have hconst := (lapRat_eq_zero_iff_const G _).mp hdiff
    funext v
    have h := hconst v q
    rw [hq0, hg₀_q, sub_self] at h
    linarith
  refine ⟨⟨g₀, ⟨hg₀_lap, hg₀_q⟩, fun gq h => huniq gq h.1 h.2⟩, ?_⟩
  intro gq hlap hq0
  have heq : gq = g₀ := huniq gq hlap hq0
  refine ⟨fun v => by rw [heq], ?_⟩
  intro D
  have hb : b_q G q D = ∑ v : V, ∑ p : V, jFunc G q p v * (D v : ℚ) := by
    unfold b_q
    rw [energyPairingQ_eq_sum_jFunc, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun p _ => by simp
  have hb1 : b_q G q D = ∑ v : V, gq v * (D v : ℚ) := by
    rw [hb, heq]
    refine Finset.sum_congr rfl fun v _ => by simp [g₀, Finset.sum_mul]
  refine ⟨hb1, hb, ?_⟩
  intro heff
  rw [hb]
  refine Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun p _ => ?_
  by_cases hvq : v = q
  · subst hvq; simp [jFunc, genInvQ]
  · exact mul_nonneg (jFunc_nonneg G q p v) (by exact_mod_cast heff v hvq)

lemma linEquiv_refl {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (D : V → ℤ) : linEquiv G D D :=
  ⟨0, fun v => by simp [lapInt]⟩

lemma linEquiv_symm {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) {D₁ D₂ : V → ℤ} (h : linEquiv G D₁ D₂) : linEquiv G D₂ D₁ := by
  rcases h with ⟨f, hf⟩
  refine ⟨-f, fun v => ?_⟩
  have h1 := hf v
  have hneg : lapInt G (-f) v = -lapInt G f v := by
    simp only [lapInt, Pi.neg_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  rw [hneg]; omega

lemma linEquiv_trans {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) {D₁ D₂ D₃ : V → ℤ}
    (h1 : linEquiv G D₁ D₂) (h2 : linEquiv G D₂ D₃) : linEquiv G D₁ D₃ := by
  rcases h1 with ⟨f₁, hf₁⟩
  rcases h2 with ⟨f₂, hf₂⟩
  refine ⟨f₁ + f₂, fun v => ?_⟩
  have hadd : lapInt G (f₁ + f₂) v = lapInt G f₁ v + lapInt G f₂ v := by
    simp only [lapInt, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  rw [hadd, ← hf₁ v, ← hf₂ v]; ring

lemma exists_eff_outside_set {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (D : V → ℤ) :
    ∀ k : ℕ, ∀ S : Finset V, S.Nonempty → Fintype.card V - S.card = k →
      ∃ E' : V → ℤ, linEquiv G E' D ∧ ∀ v : V, v ∉ S → 0 ≤ E' v := by
  intro k
  induction k with
  | zero =>
    intro S _ hcard
    have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by
      have := Finset.card_le_univ S; omega)
    exact ⟨D, linEquiv_refl G D, fun v hv => absurd (hSu ▸ Finset.mem_univ v) hv⟩
  | succ k ih =>
    intro S hSne hcard
    have hneq : S ≠ Finset.univ := by
      intro h; rw [h, Finset.card_univ] at hcard; omega
    obtain ⟨w, hwS, hout⟩ := exists_cut_edge G S hSne hneq
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hout
    have he₀' := (Finset.mem_filter.mp he₀).2
    let u : V := if G.src e₀ = w then G.dst e₀ else G.src e₀
    have hu_not : u ∉ S := by
      dsimp [u]
      rcases he₀' with ⟨hs, hd⟩ | ⟨hd, hs⟩
      · rw [if_pos hs]; exact hd
      · rw [if_neg (fun h => G.loopless e₀ (h.trans hd.symm))]; exact hs
    have hedge_uw : (G.src e₀ = w ∧ G.dst e₀ = u) ∨ (G.dst e₀ = w ∧ G.src e₀ = u) := by
      dsimp [u]
      rcases he₀' with ⟨hs, _⟩ | ⟨hd, _⟩
      · rw [if_pos hs]; exact Or.inl ⟨hs, rfl⟩
      · rw [if_neg (fun h => G.loopless e₀ (h.trans hd.symm))]; exact Or.inr ⟨hd, rfl⟩
    let S' : Finset V := insert u S
    have hS'card : Fintype.card V - S'.card = k := by
      rw [Finset.card_insert_of_notMem hu_not]; omega
    obtain ⟨E₁, hE₁eq, hE₁eff⟩ := ih S' (Finset.insert_nonempty u S) hS'card
    let c : ℤ := max 0 (-E₁ u)
    let f : V → ℤ := fun x => if x = w then -c else 0
    let E₂ : V → ℤ := fun x => E₁ x + lapInt G f x
    refine ⟨E₂, linEquiv_trans G ⟨f, fun v => by simp [E₂]⟩ hE₁eq, ?_⟩
    intro v hvS
    have hvw : v ≠ w := fun h => hvS (h ▸ hwS)
    have hlap_ge : ∀ x : V, x ≠ w →
        lapInt G f x = c * ((Finset.univ.filter fun e : E =>
          (G.src e = w ∧ G.dst e = x) ∨ (G.dst e = w ∧ G.src e = x)).card : ℤ) := by
      intro x hxw
      simp only [lapInt, f]
      have h1 : c * ((Finset.univ.filter fun e : E =>
          (G.src e = w ∧ G.dst e = x) ∨ (G.dst e = w ∧ G.src e = x)).card : ℤ) =
          ∑ e : E, if (G.src e = w ∧ G.dst e = x) ∨ (G.dst e = w ∧ G.src e = x) then c else 0 := by
        simp [Finset.sum_ite, mul_comm]
      rw [h1]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hs : G.src e = x
      · rw [if_pos hs, if_neg hxw]
        by_cases hd : G.dst e = w
        · rw [if_pos hd, if_pos (Or.inr ⟨hd, hs⟩)]; ring
        · rw [if_neg hd, if_neg]; · ring
          rintro (⟨h1', _⟩ | ⟨h1', _⟩)
          · exact hxw (hs ▸ h1')
          · exact hd h1'
      · by_cases hd : G.dst e = x
        · rw [if_neg hs, if_pos hd, if_neg hxw]
          by_cases hsw : G.src e = w
          · rw [if_pos hsw, if_pos (Or.inl ⟨hsw, hd⟩)]; ring
          · rw [if_neg hsw, if_neg]; · ring
            rintro (⟨h1', _⟩ | ⟨h1', _⟩)
            · exact hsw h1'
            · exact hxw (hd ▸ h1')
        · rw [if_neg hs, if_neg hd, if_neg]
          rintro (⟨_, h2'⟩ | ⟨_, h2'⟩)
          · exact hd h2'
          · exact hs h2'
    by_cases hvu : v = u
    · subst hvu
      dsimp [E₂]
      rw [hlap_ge u hvw]
      have hpos_card : 1 ≤ (Finset.univ.filter fun e : E =>
          (G.src e = w ∧ G.dst e = u) ∨ (G.dst e = w ∧ G.src e = u)).card :=
        Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hedge_uw⟩⟩
      have hc0 : 0 ≤ c := le_max_left 0 (-E₁ u)
      have hcm : -E₁ u ≤ c := le_max_right 0 (-E₁ u)
      have hmul : c ≤ c * ((Finset.univ.filter fun e : E =>
          (G.src e = w ∧ G.dst e = u) ∨ (G.dst e = w ∧ G.src e = u)).card : ℤ) := by
        nlinarith
      linarith
    · have hvS' : v ∉ S' := by simp [S', hvu, hvS]
      have hE1v := hE₁eff v hvS'
      dsimp [E₂]
      rw [hlap_ge v hvw]
      have hc0 : 0 ≤ c := le_max_left 0 (-E₁ u)
      have hnn : 0 ≤ c * ((Finset.univ.filter fun e : E =>
          (G.src e = w ∧ G.dst e = v) ∨ (G.dst e = w ∧ G.src e = v)).card : ℤ) :=
        mul_nonneg hc0 (Int.natCast_nonneg _)
      linarith

theorem prove_claim_7 : claim_7 := by
  intro V E _ _ _ _ G q D
  obtain ⟨E', hEq, heff⟩ := exists_eff_outside_set G D (Fintype.card V - ({q} : Finset V).card)
    {q} (Finset.singleton_nonempty q) rfl
  exact ⟨E', hEq, fun v hv => heff v (by simpa using hv)⟩

theorem prove_claim_8 : claim_8 := by
  intro V E _ _ _ _ G q D E' f hred hDE
  have hpartA : ∀ (E₁ f₁ : V → ℤ),
      (∀ v : V, D v = E₁ v + lapInt G f₁ v) → inDq G q D E₁ → ∀ v : V, f₁ v ≤ f₁ q := by
    intro E₁ f₁ hDE₁ hE₁
    haveI := G.nonempty
    obtain ⟨vmax, _, hmax⟩ := Finset.exists_max_image Finset.univ f₁ Finset.univ_nonempty
    let Amax : Finset V := Finset.univ.filter fun v => ∀ w : V, f₁ w ≤ f₁ v
    have hAne : Amax.Nonempty := ⟨vmax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w => hmax w (Finset.mem_univ w)⟩⟩
    suffices hq : q ∈ Amax by exact (Finset.mem_filter.mp hq).2
    by_contra hqnot
    obtain ⟨u, huA, hDlt⟩ := hred.2 Amax hAne hqnot
    have h2 : (outdeg G Amax u : ℤ) ≤ lapInt G f₁ u := (prove_claim_2 V E G f₁).1 u huA
    have huq : u ≠ q := fun h => hqnot (h ▸ huA)
    have hE1u := hE₁.2 u huq
    have hDEu := hDE₁ u
    omega
  refine ⟨hpartA E' f hDE, ?_⟩
  intro g hEg v
  have hfg : ∀ u : V, D u = (E' u + lapInt G g u) + lapInt G (f - g) u := by
    intro u
    have hsub : lapInt G (f - g) u = lapInt G f u - lapInt G g u := by
      simp only [lapInt, Pi.sub_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    rw [hsub, hDE u]; ring
  have hle := hpartA (fun u => E' u + lapInt G g u) (f - g) hfg hEg v
  simp only [Pi.sub_apply] at hle
  omega

lemma isQReduced_unique_of_eq {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) {D₁ D₂ : V → ℤ}
    (h1 : isQReduced G q D₁) (h2 : isQReduced G q D₂) (heq : linEquiv G D₁ D₂) :
    D₁ = D₂ := by
  rcases heq with ⟨f, hf⟩
  have h12 : ∀ v : V, D₁ v = D₂ v + lapInt G f v := fun v => by linarith [hf v]
  have h21 : ∀ v : V, D₂ v = D₁ v + lapInt G (-f) v := by
    intro v
    have hneg : lapInt G (-f) v = -lapInt G f v := by
      simp only [lapInt, Pi.neg_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    rw [hneg]; linarith [hf v]
  have hle1 := (prove_claim_8 V E G q D₁ D₂ f h1 h12).1 ⟨linEquiv_symm G ⟨f, hf⟩, h2.1⟩
  have hle2 := (prove_claim_8 V E G q D₂ D₁ (-f) h2 h21).1 ⟨⟨f, hf⟩, h1.1⟩
  have hconst : ∀ v : V, f v = f q := by
    intro v
    have a := hle1 v
    have b := hle2 v
    simp only [Pi.neg_apply] at b
    omega
  funext v
  have hlap0 : lapInt G f v = 0 := by
    simp only [lapInt]
    apply Finset.sum_eq_zero
    intro e _
    split_ifs <;> simp [hconst]
  linarith [h12 v]

theorem prove_claim_9 : claim_9 := by
  intro V E _ _ _ _ G q D
  constructor
  · intro hred
    refine ⟨⟨linEquiv_refl G D, hred.1⟩, ?_⟩
    intro D' hD' hne
    rcases linEquiv_symm G hD'.1 with ⟨f₀, hf₀⟩
    let f : V → ℤ := fun v => f₀ v - f₀ q
    have hlapf : ∀ v : V, lapInt G f v = lapInt G f₀ v := by
      intro v
      simp only [lapInt, f]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    have hDD' : ∀ v : V, D v = D' v + lapInt G f v := fun v => by
      rw [hlapf v]; linarith [hf₀ v]
    have hfq : f q = 0 := by simp [f]
    have hle := (prove_claim_8 V E G q D D' f hred hDD').1 hD'
    have h4a : E_q G q D = E_q G q D' +
        (∑ v : V, ((D' v + D v : ℤ) : ℚ) * (f v : ℚ)) - 2 * (divDeg D : ℚ) * (f q : ℚ) := by
      have htmp := (prove_claim_4 V E G q D').1 f
      dsimp only at htmp
      simp_rw [← hDD'] at htmp
      exact htmp
    rw [hfq, Int.cast_zero, mul_zero, sub_zero] at h4a
    have hsum_le : ∑ v : V, ((D' v + D v : ℤ) : ℚ) * (f v : ℚ) ≤ 0 := by
      refine Finset.sum_nonpos fun v _ => ?_
      by_cases hvq : v = q
      · subst hvq; simp [hfq]
      · have h1 : 0 ≤ D' v := hD'.2 v hvq
        have h2 : 0 ≤ D v := hred.1 v hvq
        have h3 : f v ≤ 0 := by linarith [hle v]
        have h1q : (0 : ℚ) ≤ ((D' v + D v : ℤ) : ℚ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ D' v + D v)
        have h3q : (f v : ℚ) ≤ 0 := by exact_mod_cast h3
        exact mul_nonpos_of_nonneg_of_nonpos h1q h3q
    have hEle : E_q G q D ≤ E_q G q D' := by linarith
    refine lt_of_le_of_ne hEle ?_
    intro hEeq
    have hD'red : isQReduced G q D' := by
      refine ⟨hD'.2, ?_⟩
      intro A hAne hqA
      by_contra hnot
      push_neg at hnot
      let D₁ : V → ℤ := fun v => D' v - lapInt G (charFn A) v
      have hD1in : inDq G q D D₁ := by
        refine ⟨linEquiv_trans G ⟨fun u => -charFn A u, fun v => ?_⟩ hD'.1, ?_⟩
        · dsimp [D₁]
          have hneg : lapInt G (fun u => -charFn A u) v = -lapInt G (charFn A) v := by
            simp only [lapInt, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun e _ => ?_
            split_ifs <;> ring
          rw [hneg]; ring
        · intro v hvq
          dsimp [D₁]
          by_cases hvA : v ∈ A
          · rw [lapInt_charFn_on_mem G A v hvA]; linarith [hnot v hvA]
          · have hlap_le : lapInt G (charFn A) v ≤ 0 := by
              simp only [lapInt, charFn]
              refine Finset.sum_nonpos fun e _ => ?_
              split_ifs <;> simp [hvA]
            linarith [hD'.2 v hvq]
      have hD1effA : ∀ v ∈ A, 0 ≤ D₁ v := fun v hv => hD1in.2 v (fun h => hqA (h ▸ hv))
      have h4b := ((prove_claim_4 V E G q D').2 A hqA).2 hD1effA
      have hcutpos : 0 < cutSize G A := by
        have hneqU : A ≠ Finset.univ := fun h => hqA (h ▸ Finset.mem_univ q)
        obtain ⟨v, hv, hout⟩ := exists_cut_edge G A hAne hneqU
        have hsum := cutSize_eq_sum_outdeg G A
        have hle' : (outdeg G A v : ℤ) ≤ ∑ u ∈ A, (outdeg G A u : ℤ) :=
          Finset.single_le_sum (fun u _ => Int.natCast_nonneg _) hv
        omega
      have hD1le : E_q G q D ≤ E_q G q D₁ := by
        rcases linEquiv_symm G hD1in.1 with ⟨g₀, hg₀⟩
        let g : V → ℤ := fun v => g₀ v - g₀ q
        have hlapg : ∀ v : V, lapInt G g v = lapInt G g₀ v := by
          intro v; simp only [lapInt, g]
          refine Finset.sum_congr rfl fun e _ => ?_; split_ifs <;> ring
        have hDD1 : ∀ v : V, D v = D₁ v + lapInt G g v := fun v => by
          rw [hlapg v]; linarith [hg₀ v]
        have hgle := (prove_claim_8 V E G q D D₁ g hred hDD1).1 hD1in
        have h4a' : E_q G q D = E_q G q D₁ +
            (∑ v : V, ((D₁ v + D v : ℤ) : ℚ) * (g v : ℚ)) - 2 * (divDeg D : ℚ) * (g q : ℚ) := by
          have htmp := (prove_claim_4 V E G q D₁).1 g
          dsimp only at htmp
          simp_rw [← hDD1] at htmp
          exact htmp
        have hgq : g q = 0 := by simp [g]
        rw [hgq, Int.cast_zero, mul_zero, sub_zero] at h4a'
        have hsum_le' : ∑ v : V, ((D₁ v + D v : ℤ) : ℚ) * (g v : ℚ) ≤ 0 := by
          refine Finset.sum_nonpos fun v _ => ?_
          by_cases hvq : v = q
          · subst hvq; simp [hgq]
          · have h1q : (0 : ℚ) ≤ ((D₁ v + D v : ℤ) : ℚ) := by
              exact_mod_cast (by linarith [hD1in.2 v hvq, hred.1 v hvq] : (0 : ℤ) ≤ D₁ v + D v)
            have h3q : (g v : ℚ) ≤ 0 := by exact_mod_cast (by linarith [hgle v] : g v ≤ 0)
            exact mul_nonpos_of_nonneg_of_nonpos h1q h3q
        linarith
      have hcutQ : (1 : ℚ) ≤ (cutSize G A : ℚ) := by exact_mod_cast hcutpos
      linarith
    exact hne (isQReduced_unique_of_eq G q hD'red hred hD'.1)
  · rintro ⟨hDin, hmin⟩
    refine ⟨hDin.2, ?_⟩
    intro A hAne hqA
    by_contra hnot
    push_neg at hnot
    let D₁ : V → ℤ := fun v => D v - lapInt G (charFn A) v
    have hD1in : inDq G q D D₁ := by
      refine ⟨⟨fun u => -charFn A u, fun v => ?_⟩, ?_⟩
      · dsimp [D₁]
        have hneg : lapInt G (fun u => -charFn A u) v = -lapInt G (charFn A) v := by
          simp only [lapInt, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> ring
        rw [hneg]; ring
      · intro v hvq
        dsimp [D₁]
        by_cases hvA : v ∈ A
        · rw [lapInt_charFn_on_mem G A v hvA]; linarith [hnot v hvA]
        · have hlap_le : lapInt G (charFn A) v ≤ 0 := by
            simp only [lapInt, charFn]
            refine Finset.sum_nonpos fun e _ => ?_
            split_ifs <;> simp [hvA]
          linarith [hDin.2 v hvq]
    have hD1effA : ∀ v ∈ A, 0 ≤ D₁ v := fun v hv => hD1in.2 v (fun h => hqA (h ▸ hv))
    have h4b := ((prove_claim_4 V E G q D).2 A hqA).2 hD1effA
    have hcutpos : 0 < cutSize G A := by
      have hneqU : A ≠ Finset.univ := fun h => hqA (h ▸ Finset.mem_univ q)
      obtain ⟨v, hv, hout⟩ := exists_cut_edge G A hAne hneqU
      have hsum := cutSize_eq_sum_outdeg G A
      have hle' : (outdeg G A v : ℤ) ≤ ∑ u ∈ A, (outdeg G A u : ℤ) :=
        Finset.single_le_sum (fun u _ => Int.natCast_nonneg _) hv
      omega
    have hcutQ : (1 : ℚ) ≤ (cutSize G A : ℚ) := by exact_mod_cast hcutpos
    have hD1ne : D₁ ≠ D := by
      intro heq
      change E_q G q D₁ ≤ E_q G q D - (cutSize G A : ℚ) at h4b
      rw [heq] at h4b
      linarith
    have hlt := hmin D₁ hD1in hD1ne
    linarith

theorem prove_claim_11 : claim_11 := by
  intro V E _ _ _ _ G q D
  constructor
  · intro hred
    refine ⟨⟨linEquiv_refl G D, hred.1⟩, ?_⟩
    intro D' hD' hne
    rcases linEquiv_symm G hD'.1 with ⟨f₀, hf₀⟩
    let f : V → ℤ := fun v => f₀ v - f₀ q
    have hlapf : ∀ v : V, lapInt G f v = lapInt G f₀ v := by
      intro v; simp only [lapInt, f]
      refine Finset.sum_congr rfl fun e _ => ?_; split_ifs <;> ring
    have hDD' : ∀ v : V, D v = D' v + lapInt G f v := fun v => by
      rw [hlapf v]; linarith [hf₀ v]
    have hfq : f q = 0 := by simp [f]
    have hle := (prove_claim_8 V E G q D D' f hred hDD').1 hD'
    have h5a := (prove_claim_5 V E G q D').1 f
    have hEqD : (fun v => D' v + lapInt G f v) = D := funext fun v => (hDD' v).symm
    rw [hEqD, hfq] at h5a
    have hsum_le : ∑ v : V, ((f v - 0 : ℤ) : ℚ) ≤ 0 := by
      refine Finset.sum_nonpos fun v _ => ?_
      have : f v ≤ 0 := by linarith [hle v]
      exact_mod_cast (by omega : f v - 0 ≤ 0)
    have hble : b_q G q D ≤ b_q G q D' := by linarith
    refine lt_of_le_of_ne hble ?_
    intro hbeq
    have hsum0 : ∑ v : V, ((f v - 0 : ℤ) : ℚ) = 0 := by linarith
    have hf0 : ∀ v : V, f v = 0 := by
      intro v
      have hnn : ∀ u ∈ (Finset.univ : Finset V), 0 ≤ -((f u - 0 : ℤ) : ℚ) := by
        intro u _
        have : f u ≤ 0 := by linarith [hle u]
        have : ((f u - 0 : ℤ) : ℚ) ≤ 0 := by exact_mod_cast (by omega : f u - 0 ≤ 0)
        linarith
      have hneg0 : ∑ u : V, -((f u - 0 : ℤ) : ℚ) = 0 := by
        rw [Finset.sum_neg_distrib, hsum0, neg_zero]
      have hv0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hneg0 v (Finset.mem_univ v)
      have : ((f v : ℤ) : ℚ) = 0 := by linarith [show ((f v - 0 : ℤ) : ℚ) = (f v : ℚ) by simp]
      exact_mod_cast this
    apply hne
    funext v
    have hlap0 : lapInt G f v = 0 := by
      simp only [lapInt]; apply Finset.sum_eq_zero; intro e _; split_ifs <;> simp [hf0]
    linarith [hDD' v]
  · rintro ⟨hDin, hmin⟩
    refine ⟨hDin.2, ?_⟩
    intro A hAne hqA
    by_contra hnot
    push_neg at hnot
    let D₁ : V → ℤ := fun v => D v - lapInt G (charFn A) v
    have hD1in : inDq G q D D₁ := by
      refine ⟨⟨fun u => -charFn A u, fun v => ?_⟩, ?_⟩
      · dsimp [D₁]
        have hneg : lapInt G (fun u => -charFn A u) v = -lapInt G (charFn A) v := by
          simp only [lapInt, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> ring
        rw [hneg]; ring
      · intro v hvq
        dsimp [D₁]
        by_cases hvA : v ∈ A
        · rw [lapInt_charFn_on_mem G A v hvA]; linarith [hnot v hvA]
        · have hlap_le : lapInt G (charFn A) v ≤ 0 := by
            simp only [lapInt, charFn]
            refine Finset.sum_nonpos fun e _ => ?_
            split_ifs <;> simp [hvA]
          linarith [hDin.2 v hvq]
    have h5b := (prove_claim_5 V E G q D).2 A hqA
    dsimp only at h5b
    have hApos : (1 : ℚ) ≤ (A.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr hAne
    have hD1ne : D₁ ≠ D := by
      intro heq
      change b_q G q D₁ = b_q G q D - (A.card : ℚ) at h5b
      rw [heq] at h5b
      linarith
    have hlt := hmin D₁ hD1in hD1ne
    linarith

lemma b_q_nonneg_of_eff {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (D : V → ℤ) (heff : ∀ v : V, v ≠ q → 0 ≤ D v) :
    0 ≤ b_q G q D := by
  have h6 := prove_claim_6 V E G q
  rcases h6.1 with ⟨gq, ⟨hlap, hq0⟩, _⟩
  exact ((h6.2 gq hlap hq0).2 D).2.2 heff

theorem prove_claim_10 : claim_10 := by
  intro V E _ _ _ _ G q D
  obtain ⟨E₀, hE₀⟩ := prove_claim_7 V E G q D
  have hbq_int : ∀ E' : V → ℤ, inDq G q D E' →
      ∃ m : ℤ, b_q G q E' = b_q G q E₀ + (m : ℚ) := by
    intro E' hE'
    rcases linEquiv_trans G hE'.1 (linEquiv_symm G hE₀.1) with ⟨f, hf⟩
    have hEq : E' = fun v => E₀ v + lapInt G f v := funext fun v => by linarith [hf v]
    have h5a := (prove_claim_5 V E G q E₀).1 f
    rw [← hEq] at h5a
    refine ⟨∑ v : V, (f v - f q), ?_⟩
    simpa using h5a
  let C : ℤ := Int.ceil (b_q G q E₀)
  have hC : b_q G q E₀ ≤ (C : ℚ) := Int.le_ceil _
  let P : ℕ → Prop := fun k =>
    ∃ E' : V → ℤ, inDq G q D E' ∧ b_q G q E' = b_q G q E₀ + ((k : ℚ) - (C : ℚ))
  have hPex : ∃ k : ℕ, P k := by
    have h0 : 0 ≤ b_q G q E₀ := b_q_nonneg_of_eff G q E₀ hE₀.2
    have hC0 : (0 : ℤ) ≤ C := by
      have : (0 : ℚ) ≤ (C : ℚ) := le_trans h0 hC
      exact_mod_cast this
    refine ⟨C.toNat, E₀, hE₀, ?_⟩
    have htoNat : (C.toNat : ℚ) = (C : ℚ) := by
      have : (C.toNat : ℤ) = C := Int.toNat_of_nonneg hC0
      exact_mod_cast this
    simp [htoNat]
  let kmin := Nat.find hPex
  obtain ⟨D', hD'in, hD'val⟩ := Nat.find_spec hPex
  have hD'min : ∀ E' : V → ℤ, inDq G q D E' → b_q G q D' ≤ b_q G q E' := by
    intro E' hE'
    obtain ⟨m, hm⟩ := hbq_int E' hE'
    have hE'nn : 0 ≤ b_q G q E' := b_q_nonneg_of_eff G q E' hE'.2
    have hmC : (0 : ℤ) ≤ m + C := by
      have : (0 : ℚ) ≤ ((m + C : ℤ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    have hPk : P (m + C).toNat := by
      refine ⟨E', hE', ?_⟩
      have htoNat : ((m + C).toNat : ℚ) = ((m + C : ℤ) : ℚ) := by
        have : ((m + C).toNat : ℤ) = m + C := Int.toNat_of_nonneg hmC
        exact_mod_cast this
      rw [hm, htoNat]; push_cast; ring
    have hle : kmin ≤ (m + C).toNat := Nat.find_min' hPex hPk
    have hleQ : (kmin : ℚ) ≤ (m : ℚ) + (C : ℚ) := by
      have htoNat : ((m + C).toNat : ℤ) = m + C := Int.toNat_of_nonneg hmC
      have : (kmin : ℤ) ≤ m + C := by omega
      have hq : ((kmin : ℤ) : ℚ) ≤ ((m + C : ℤ) : ℚ) := by exact_mod_cast this
      push_cast at hq
      exact hq
    linarith
  have hD'red : isQReduced G q D' := by
    refine ⟨hD'in.2, ?_⟩
    intro A hAne hqA
    by_contra hnot
    push_neg at hnot
    let D₁ : V → ℤ := fun v => D' v - lapInt G (charFn A) v
    have hD1in : inDq G q D D₁ := by
      refine ⟨linEquiv_trans G ⟨fun u => -charFn A u, fun v => ?_⟩ hD'in.1, ?_⟩
      · dsimp [D₁]
        have hneg : lapInt G (fun u => -charFn A u) v = -lapInt G (charFn A) v := by
          simp only [lapInt, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> ring
        rw [hneg]; ring
      · intro v hvq
        dsimp [D₁]
        by_cases hvA : v ∈ A
        · rw [lapInt_charFn_on_mem G A v hvA]; linarith [hnot v hvA]
        · have hlap_le : lapInt G (charFn A) v ≤ 0 := by
            simp only [lapInt, charFn]
            refine Finset.sum_nonpos fun e _ => ?_
            split_ifs <;> simp [hvA]
          linarith [hD'in.2 v hvq]
    have h5b := (prove_claim_5 V E G q D').2 A hqA
    have hApos : (1 : ℚ) ≤ (A.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr hAne
    have hle := hD'min D₁ hD1in
    linarith
  refine ⟨D', ⟨hD'in.1, hD'red⟩, ?_⟩
  intro D'' ⟨hEq'', hred''⟩
  exact isQReduced_unique_of_eq G q hred'' hD'red (linEquiv_trans G hEq'' (linEquiv_symm G hD'in.1))

theorem prove_claim_13 : claim_13 := by
  intro V E _ _ _ _ G q D v hvq
  let LqD : V → ℚ := (genInvQ G q).mulVec (fun w => (D w : ℚ))
  let fl : V → ℤ := fun u => Int.floor (LqD u)
  let frac : V → ℚ := fun u => LqD u - (fl u : ℚ)
  have hfrac_ge : ∀ u : V, 0 ≤ frac u := fun u => sub_nonneg.mpr (Int.floor_le (LqD u))
  have hfrac_lt : ∀ u : V, frac u < 1 := fun u => sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (LqD u))
  have hD' : ((alg4Step1 G q D v : ℤ) : ℚ) = lapRat G frac v := by
    simp only [alg4Step1, Int.cast_sub, lapInt_cast_rat]
    have h1 : lapRat G LqD v = (D v : ℚ) := by
      rw [lapRat_genInvQ_mulVec G q (fun w => (D w : ℚ))]
      simp [hvq]
    have hlin : lapRat G frac v = lapRat G LqD v - lapRat G (fun u => (fl u : ℚ)) v := by
      simp only [lapRat, frac, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    rw [hlin, h1]
  have hdeg_pos : 0 < vertDeg G v := by
    obtain ⟨u, hu, hout⟩ := exists_cut_edge G {v} (Finset.singleton_nonempty v)
      (fun h => hvq (Finset.mem_singleton.mp (h ▸ Finset.mem_univ q)).symm)
    have huv : u = v := Finset.mem_singleton.mp hu
    subst huv
    obtain ⟨e, he⟩ := Finset.card_pos.mp hout
    have he' := (Finset.mem_filter.mp he).2
    refine Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rcases he' with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  let incFin : Finset E := Finset.univ.filter fun e : E => G.src e = v ∨ G.dst e = v
  have hinc_ne : incFin.Nonempty := Finset.card_pos.mp hdeg_pos
  have hlap_eq : lapRat G frac v = ∑ e ∈ incFin,
      if G.src e = v then frac v - frac (G.dst e) else frac v - frac (G.src e) := by
    simp only [lapRat]
    rw [← Finset.sum_subset (Finset.subset_univ incFin)]
    · refine Finset.sum_congr rfl fun e he => ?_
      have he' := (Finset.mem_filter.mp he).2
      by_cases hs : G.src e = v
      · simp [hs]
      · rcases he' with h | hd
        · exact absurd h hs
        · simp [hs, hd]
    · intro e _ he
      simp only [incFin, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at he
      simp [he.1, he.2]
  have hlt_upper : lapRat G frac v < (vertDeg G v : ℚ) := by
    rw [hlap_eq]
    have hcard : (vertDeg G v : ℚ) = ∑ _e ∈ incFin, (1 : ℚ) := by
      simp [vertDeg, incFin]
    rw [hcard]
    refine Finset.sum_lt_sum_of_nonempty hinc_ne fun e _ => ?_
    split_ifs <;> linarith [hfrac_ge (G.dst e), hfrac_lt (G.dst e), hfrac_ge (G.src e), hfrac_lt (G.src e), hfrac_ge v, hfrac_lt v]
  have hgt_lower : -(vertDeg G v : ℚ) < lapRat G frac v := by
    rw [hlap_eq]
    have hcard : -(vertDeg G v : ℚ) = ∑ _e ∈ incFin, (-1 : ℚ) := by
      simp [vertDeg, incFin]
    rw [hcard]
    refine Finset.sum_lt_sum_of_nonempty hinc_ne fun e _ => ?_
    split_ifs <;> linarith [hfrac_ge (G.dst e), hfrac_lt (G.dst e), hfrac_ge (G.src e), hfrac_lt (G.src e), hfrac_ge v, hfrac_lt v]
  rw [← hD'] at hlt_upper hgt_lower
  have h1 : alg4Step1 G q D v < (vertDeg G v : ℤ) := by exact_mod_cast hlt_upper
  have h2 : -(vertDeg G v : ℤ) < alg4Step1 G q D v := by exact_mod_cast hgt_lower
  rw [abs_lt]
  exact ⟨h2, h1⟩

lemma step2Step_preserves_upper {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) {D₁ D₂ : V → ℤ}
    (hstep : Step2Step G q D₁ D₂)
    (hup : ∀ u : V, u ≠ q → D₁ u < (vertDeg G u : ℤ)) :
    (∀ u : V, u ≠ q → D₂ u < (vertDeg G u : ℤ)) ∧ b_q G q D₂ = b_q G q D₁ + 1 := by
  cases hstep with
  | borrow v hvq hneg =>
    constructor
    · intro u huq
      by_cases huv : u = v
      · subst huv
        have hlapv : lapInt G (charFn {u}) u = (vertDeg G u : ℤ) := by
          rw [lapInt_charFn_on_mem G {u} u (Finset.mem_singleton_self u)]
          congr 1
          simp only [outdeg, vertDeg]
          congr 1
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
            · exact Or.inl h1
            · exact Or.inr h1
          · rintro (h1 | h1)
            · exact Or.inl ⟨h1, fun h2 => G.loopless e (h1.trans h2.symm)⟩
            · exact Or.inr ⟨h1, fun h2 => G.loopless e (h2.trans h1.symm)⟩
        dsimp only
        rw [hlapv]
        omega
      · have hlap_le : lapInt G (charFn {v}) u ≤ 0 := by
          simp only [lapInt, charFn]
          refine Finset.sum_nonpos fun e _ => ?_
          by_cases hs : G.src e = u
          · rw [if_pos hs, if_neg (by simp [huv])]; split_ifs <;> omega
          · by_cases hd : G.dst e = u
            · rw [if_neg hs, if_pos hd, if_neg (by simp [huv])]; split_ifs <;> omega
            · rw [if_neg hs, if_neg hd]
        dsimp only
        linarith [hup u huq]
    · have h5a := (prove_claim_5 V E G q D₁).1 (charFn {v})
      dsimp only at h5a
      have hsum : ∑ u : V, ((charFn {v} u - charFn {v} q : ℤ) : ℚ) = 1 := by
        have hq0 : charFn {v} q = 0 := by simp [charFn, hvq.symm]
        rw [hq0]
        simp [charFn]
      rw [hsum] at h5a
      exact h5a

lemma step2Run_bound_and_upper {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) :
    ∀ {k : ℕ} {D₁ D₂ : V → ℤ},
      Step2Run G q k D₁ D₂ →
      (∀ u : V, u ≠ q → D₁ u < (vertDeg G u : ℤ)) →
      (∀ u : V, u ≠ q → 0 ≤ D₂ u ∧ D₂ u < (vertDeg G u : ℤ)) ∧
      b_q G q D₂ = b_q G q D₁ + (k : ℚ) := by
  intro k D₁ D₂ hrun
  induction hrun with
  | done D heff =>
    intro hup
    exact ⟨fun u hu => ⟨heff u hu, hup u hu⟩, by simp⟩
  | step hstep hrest ih =>
    rename_i k' D₁' D₂' D₃'
    intro hup
    obtain ⟨hup2, hb2⟩ := step2Step_preserves_upper G q hstep hup
    obtain ⟨hbd3, hb3⟩ := ih hup2
    refine ⟨hbd3, ?_⟩
    rw [hb3, hb2]
    push_cast
    ring

lemma exists_step2Run {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) :
    ∀ (N : ℕ) (D : V → ℤ),
      (∀ u : V, u ≠ q → D u < (vertDeg G u : ℤ)) →
      b_q G q (fun u => (vertDeg G u : ℤ) - 1 - D u) ≤ (N : ℚ) →
      ∃ k D₂, Step2Run G q k D D₂ := by
  intro N
  induction N with
  | zero =>
    intro D hup hle
    by_cases heff : ∀ v : V, v ≠ q → 0 ≤ D v
    · exact ⟨0, D, Step2Run.done D heff⟩
    · push_neg at heff
      rcases heff with ⟨v, hvq, hneg⟩
      let D' : V → ℤ := fun u => D u + lapInt G (charFn {v}) u
      have hstep : Step2Step G q D D' := Step2Step.borrow D v hvq hneg
      obtain ⟨hup', hb'⟩ := step2Step_preserves_upper G q hstep hup
      have hdiff_nn : 0 ≤ b_q G q (fun u => (vertDeg G u : ℤ) - 1 - D' u) :=
        b_q_nonneg_of_eff G q _ (fun u hu => by have := hup' u hu; omega)
      have hdiff_eq : b_q G q (fun u => (vertDeg G u : ℤ) - 1 - D' u) =
          b_q G q (fun u => (vertDeg G u : ℤ) - 1 - D u) - 1 := by
        have hlin : ∀ X : V → ℤ,
            b_q G q (fun u => (vertDeg G u : ℤ) - 1 - X u) + b_q G q X =
            b_q G q (fun u => (vertDeg G u : ℤ) - 1) := by
          intro X
          unfold b_q
          rw [← energyPairingQ_add_right]
          congr 1; funext u; ring
        have h1 := hlin D'
        have h2 := hlin D
        linarith
      simp at hle
      linarith
  | succ N ih =>
    intro D hup hle
    by_cases heff : ∀ v : V, v ≠ q → 0 ≤ D v
    · exact ⟨0, D, Step2Run.done D heff⟩
    · push_neg at heff
      rcases heff with ⟨v, hvq, hneg⟩
      let D' : V → ℤ := fun u => D u + lapInt G (charFn {v}) u
      have hstep : Step2Step G q D D' := Step2Step.borrow D v hvq hneg
      obtain ⟨hup', hb'⟩ := step2Step_preserves_upper G q hstep hup
      have hdiff_eq : b_q G q (fun u => (vertDeg G u : ℤ) - 1 - D' u) =
          b_q G q (fun u => (vertDeg G u : ℤ) - 1 - D u) - 1 := by
        have hlin : ∀ X : V → ℤ,
            b_q G q (fun u => (vertDeg G u : ℤ) - 1 - X u) + b_q G q X =
            b_q G q (fun u => (vertDeg G u : ℤ) - 1) := by
          intro X; unfold b_q; rw [← energyPairingQ_add_right]; congr 1; funext u; ring
        linarith [hlin D', hlin D]
      have hle' : b_q G q (fun u => (vertDeg G u : ℤ) - 1 - D' u) ≤ (N : ℚ) := by
        push_cast at hle; linarith
      obtain ⟨k, D₂, hrun⟩ := ih D' hup' hle'
      exact ⟨k + 1, D₂, Step2Run.step hstep hrun⟩

lemma step3Step_preserves_eff {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) {m : ℕ} {D₁ D₂ : V → ℤ}
    (hstep : Step3Step G q m D₁ D₂)
    (heff : ∀ u : V, u ≠ q → 0 ≤ D₁ u) :
    (∀ u : V, u ≠ q → 0 ≤ D₂ u) ∧ b_q G q D₂ = b_q G q D₁ - (m : ℚ) ∧ 1 ≤ m := by
  induction hstep with
  | fireSet D A hAne hqA hvalid =>
    refine ⟨?_, (prove_claim_5 V E G q D).2 A hqA, Finset.card_pos.mpr hAne⟩
    intro u huq
    dsimp only
    by_cases huA : u ∈ A
    · rw [lapInt_charFn_on_mem G A u huA]; linarith [hvalid u huA]
    · have hlap_le : lapInt G (charFn A) u ≤ 0 := by
        simp only [lapInt, charFn]
        refine Finset.sum_nonpos fun e _ => ?_
        split_ifs <;> simp [huA]
      linarith [heff u huq]

lemma step3Run_bound {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) :
    ∀ {k : ℕ} {D₁ D₂ : V → ℤ},
      Step3Run G q k D₁ D₂ →
      (∀ u : V, u ≠ q → 0 ≤ D₁ u) →
      (∀ u : V, u ≠ q → 0 ≤ D₂ u) ∧ b_q G q D₂ = b_q G q D₁ - (k : ℚ) := by
  intro k D₁ D₂ hrun
  induction hrun with
  | done D hred =>
    intro _; exact ⟨hred.1, by simp⟩
  | step hstep hrest ih =>
    rename_i m k' D₁' D₂' D₃'
    intro heff
    obtain ⟨heff2, hb2, _⟩ := step3Step_preserves_eff G q hstep heff
    obtain ⟨heff3, hb3⟩ := ih heff2
    refine ⟨heff3, ?_⟩
    rw [hb3, hb2]; push_cast; ring

lemma exists_step3Run {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) :
    ∀ (N : ℕ) (D : V → ℤ),
      (∀ u : V, u ≠ q → 0 ≤ D u) →
      b_q G q D ≤ (N : ℚ) →
      ∃ k D₃, Step3Run G q k D D₃ := by
  intro N
  induction N with
  | zero =>
    intro D heff hle
    by_cases hred : isQReduced G q D
    · exact ⟨0, D, Step3Run.done D hred⟩
    · have hnot : ¬ ∀ A : Finset V, A.Nonempty → q ∉ A → ∃ v ∈ A, D v < (outdeg G A v : ℤ) :=
        fun h => hred ⟨heff, h⟩
      push_neg at hnot
      rcases hnot with ⟨A, hAne, hqA, hvalid⟩
      let D' : V → ℤ := fun u => D u - lapInt G (charFn A) u
      have hstep : Step3Step G q A.card D D' := Step3Step.fireSet D A hAne hqA hvalid
      obtain ⟨heff', hb', hm1⟩ := step3Step_preserves_eff G q hstep heff
      have hnn : 0 ≤ b_q G q D' := b_q_nonneg_of_eff G q D' heff'
      have hA1 : (1 : ℚ) ≤ (A.card : ℚ) := by exact_mod_cast hm1
      simp at hle
      linarith
  | succ N ih =>
    intro D heff hle
    by_cases hred : isQReduced G q D
    · exact ⟨0, D, Step3Run.done D hred⟩
    · have hnot : ¬ ∀ A : Finset V, A.Nonempty → q ∉ A → ∃ v ∈ A, D v < (outdeg G A v : ℤ) :=
        fun h => hred ⟨heff, h⟩
      push_neg at hnot
      rcases hnot with ⟨A, hAne, hqA, hvalid⟩
      let D' : V → ℤ := fun u => D u - lapInt G (charFn A) u
      have hstep : Step3Step G q A.card D D' := Step3Step.fireSet D A hAne hqA hvalid
      obtain ⟨heff', hb', hm1⟩ := step3Step_preserves_eff G q hstep heff
      have hA1 : (1 : ℚ) ≤ (A.card : ℚ) := by exact_mod_cast hm1
      have hle' : b_q G q D' ≤ (N : ℚ) := by push_cast at hle; linarith
      obtain ⟨k, D₃, hrun⟩ := ih D' heff' hle'
      exact ⟨A.card + k, D₃, Step3Run.step hstep hrun⟩

theorem prove_claim_14 : claim_14 := by
  intro V E _ _ _ _ G q D
  dsimp only
  let D₁ := alg4Step1 G q D
  let Kplus : V → ℤ := fun v => (vertDeg G v : ℤ) - 1
  have hD1up : ∀ u : V, u ≠ q → D₁ u < (vertDeg G u : ℤ) := fun u hu =>
    (abs_lt.mp (prove_claim_13 V E G q D u hu)).2
  constructor
  · constructor
    · let N : ℕ := (Int.ceil (b_q G q (fun v => Kplus v - D₁ v))).toNat
      have hnn : 0 ≤ b_q G q (fun v => Kplus v - D₁ v) :=
        b_q_nonneg_of_eff G q _ (fun u hu => by dsimp [Kplus]; have := hD1up u hu; omega)
      have hle : b_q G q (fun v => Kplus v - D₁ v) ≤ (N : ℚ) := by
        have h1 : b_q G q (fun v => Kplus v - D₁ v) ≤ (Int.ceil (b_q G q (fun v => Kplus v - D₁ v)) : ℚ) :=
          Int.le_ceil _
        have h2 : (0 : ℤ) ≤ Int.ceil (b_q G q (fun v => Kplus v - D₁ v)) := by
          have : (0 : ℚ) ≤ (Int.ceil (b_q G q (fun v => Kplus v - D₁ v)) : ℚ) := le_trans hnn h1
          exact_mod_cast this
        have h3 : (N : ℤ) = Int.ceil (b_q G q (fun v => Kplus v - D₁ v)) := Int.toNat_of_nonneg h2
        have h4 : (N : ℚ) = (Int.ceil (b_q G q (fun v => Kplus v - D₁ v)) : ℚ) := by exact_mod_cast h3
        linarith
      exact exists_step2Run G q N D₁ hD1up hle
    · intro k D₂ hrun
      obtain ⟨hbd2, hb2⟩ := step2Run_bound_and_upper G q hrun hD1up
      have hnn : 0 ≤ b_q G q (fun v => Kplus v - D₂ v) :=
        b_q_nonneg_of_eff G q _ (fun u hu => by dsimp [Kplus]; have := (hbd2 u hu).2; omega)
      have hlin : ∀ X : V → ℤ,
          b_q G q (fun u => Kplus u - X u) + b_q G q X = b_q G q Kplus := by
        intro X; unfold b_q; rw [← energyPairingQ_add_right]; congr 1; funext u; ring
      linarith [hlin D₁, hlin D₂]
  · intro k₂ D₂ hrun2
    obtain ⟨hbd2, _⟩ := step2Run_bound_and_upper G q hrun2 hD1up
    have heff2 : ∀ u : V, u ≠ q → 0 ≤ D₂ u := fun u hu => (hbd2 u hu).1
    constructor
    · let N : ℕ := (Int.ceil (b_q G q D₂)).toNat
      have hnn : 0 ≤ b_q G q D₂ := b_q_nonneg_of_eff G q D₂ heff2
      have hle : b_q G q D₂ ≤ (N : ℚ) := by
        have h1 : b_q G q D₂ ≤ (Int.ceil (b_q G q D₂) : ℚ) := Int.le_ceil _
        have h2 : (0 : ℤ) ≤ Int.ceil (b_q G q D₂) := by
          have : (0 : ℚ) ≤ (Int.ceil (b_q G q D₂) : ℚ) := le_trans hnn h1
          exact_mod_cast this
        have h3 : (N : ℤ) = Int.ceil (b_q G q D₂) := Int.toNat_of_nonneg h2
        have h4 : (N : ℚ) = (Int.ceil (b_q G q D₂) : ℚ) := by exact_mod_cast h3
        linarith
      exact exists_step3Run G q N D₂ heff2 hle
    · intro k₃ D₃ hrun3
      obtain ⟨heff3, hb3⟩ := step3Run_bound G q hrun3 heff2
      have hnn : 0 ≤ b_q G q D₃ := b_q_nonneg_of_eff G q D₃ heff3
      linarith

theorem refute_claim_15 : ¬ claim_15 := by
  intro h
  let G1 : Multigraph Unit Empty :=
    { src := Empty.elim
      dst := Empty.elim
      loopless := fun e => Empty.elim e
      nonempty := ⟨()⟩
      connected := fun u v => by cases u; cases v; exact Relation.ReflTransGen.refl }
  have h15 := h Unit Empty G1 () (fun _ => 0)
  dsimp only at h15
  set D₁ := alg4Step1 G1 () (fun _ => 0)
  have hrun2 : Step2Run G1 () 0 D₁ D₁ :=
    Step2Run.done D₁ (fun v hv => absurd (Subsingleton.elim v ()) hv)
  have hburn0 : Alg4Burn G1 D₁ ((Finset.univ : Finset Unit).erase ()) ∅ := by
    rw [show (Finset.univ : Finset Unit).erase () = ∅ by decide]
    exact Alg4Burn.refl ∅
  have hrun3 : Alg4Step3Run G1 () 0 D₁ D₁ := Alg4Step3Run.done D₁ hburn0
  have hlt := (h15.2.2 0 D₁ hrun2).2.2 0 D₁ hrun3
  have hrhs : (3 : ℚ) * ∑ v : Unit, ∑ p : Unit, jFunc G1 () p v * (vertDeg G1 v : ℚ) = 0 := by
    simp [jFunc, genInvQ]
  rw [hrhs] at hlt
  simp at hlt


def adjIn {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (S : Finset E) (x y : V) : Prop :=
  ∃ e ∈ S, (G.src e = x ∧ G.dst e = y) ∨ (G.dst e = x ∧ G.src e = y)

lemma adjIn_symm {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (S : Finset E) {x y : V} (h : adjIn G S x y) : adjIn G S y x := by
  rcases h with ⟨e, he, h1 | h2⟩
  · exact ⟨e, he, Or.inr ⟨h1.2, h1.1⟩⟩
  · exact ⟨e, he, Or.inl ⟨h2.2, h2.1⟩⟩

lemma reflTrans_adjIn_symm {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (S : Finset E) {x y : V}
    (h : Relation.ReflTransGen (adjIn G S) x y) :
    Relation.ReflTransGen (adjIn G S) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (adjIn_symm G S hstep) ih

lemma reflTrans_adjIn_mono {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) {S₁ S₂ : Finset E} (hsub : S₁ ⊆ S₂) {x y : V}
    (h : Relation.ReflTransGen (adjIn G S₁) x y) :
    Relation.ReflTransGen (adjIn G S₂) x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨e, he, hxy⟩
    exact Relation.ReflTransGen.tail ih ⟨e, hsub he, hxy⟩

noncomputable def compOf {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (S : Finset E) (u : V) : Finset V :=
  Finset.univ.filter fun v => Relation.ReflTransGen (adjIn G S) u v

lemma compOf_eq_of_rel {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (S : Finset E) {u v : V}
    (h : Relation.ReflTransGen (adjIn G S) u v) :
    compOf G S u = compOf G S v := by
  ext w
  simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h1 => Relation.ReflTransGen.trans (reflTrans_adjIn_symm G S h) h1,
    fun h1 => Relation.ReflTransGen.trans h h1⟩

lemma comps_card_add_edges_ge {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (S : Finset E) :
    Fintype.card V ≤ (Finset.univ.image (compOf G S)).card + S.card := by
  induction S using Finset.induction_on with
  | empty =>
    have hinj : Function.Injective (compOf G ∅) := by
      intro u v heq
      have hu : u ∈ compOf G ∅ u := by
        simp [compOf, Relation.ReflTransGen.refl]
      rw [heq] at hu
      have hrel := (Finset.mem_filter.mp hu).2
      cases hrel with
      | refl => rfl
      | tail _ hstep => rcases hstep with ⟨e, he, _⟩; exact absurd he (Finset.notMem_empty e)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Finset.card_empty, add_zero]
  | @insert e S heS ih =>
    rw [Finset.card_insert_of_notMem heS]
    let f : Finset V → Finset V := fun C =>
      if C = compOf G S (G.src e) ∨ C = compOf G S (G.dst e) then
        compOf G (insert e S) (G.src e)
      else C
    have hrel_step : ∀ u v : V, Relation.ReflTransGen (adjIn G (insert e S)) u v →
        Relation.ReflTransGen (adjIn G S) u v ∨
        ((Relation.ReflTransGen (adjIn G S) u (G.src e) ∨ Relation.ReflTransGen (adjIn G S) u (G.dst e)) ∧
         (Relation.ReflTransGen (adjIn G S) v (G.src e) ∨ Relation.ReflTransGen (adjIn G S) v (G.dst e))) := by
      intro u v h
      induction h with
      | refl => exact Or.inl Relation.ReflTransGen.refl
      | @tail b c _ hstep ih' =>
        rcases hstep with ⟨e', he', hbc⟩
        rcases Finset.mem_insert.mp he' with heq | he'S
        · subst e'
          right
          have hb_sd : Relation.ReflTransGen (adjIn G S) b (G.src e) ∨
              Relation.ReflTransGen (adjIn G S) b (G.dst e) := by
            rcases hbc with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inl (h1 ▸ Relation.ReflTransGen.refl)
            · exact Or.inr (h1 ▸ Relation.ReflTransGen.refl)
          have hc_sd : Relation.ReflTransGen (adjIn G S) c (G.src e) ∨
              Relation.ReflTransGen (adjIn G S) c (G.dst e) := by
            rcases hbc with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact Or.inr (h2 ▸ Relation.ReflTransGen.refl)
            · exact Or.inl (h2 ▸ Relation.ReflTransGen.refl)
          refine ⟨?_, hc_sd⟩
          rcases ih' with hub | ⟨hu_sd, _⟩
          · rcases hb_sd with h1 | h2
            · exact Or.inl (hub.trans h1)
            · exact Or.inr (hub.trans h2)
          · exact hu_sd
        · have hbcS : adjIn G S b c := ⟨e', he'S, hbc⟩
          rcases ih' with hub | ⟨hu_sd, hb_sd⟩
          · exact Or.inl (Relation.ReflTransGen.tail hub hbcS)
          · right
            refine ⟨hu_sd, ?_⟩
            rcases hb_sd with h1 | h2
            · exact Or.inl (Relation.ReflTransGen.head (adjIn_symm G S hbcS) h1)
            · exact Or.inr (Relation.ReflTransGen.head (adjIn_symm G S hbcS) h2)
    have hcomp_eq : ∀ u : V, compOf G (insert e S) u = f (compOf G S u) := by
      intro u
      dsimp only [f]
      by_cases hsd : compOf G S u = compOf G S (G.src e) ∨ compOf G S u = compOf G S (G.dst e)
      · rw [if_pos hsd]
        have hu_rel : Relation.ReflTransGen (adjIn G (insert e S)) u (G.src e) := by
          rcases hsd with h1 | h2
          · have hmem : u ∈ compOf G S (G.src e) := by rw [← h1]; simp [compOf, Relation.ReflTransGen.refl]
            exact reflTrans_adjIn_symm G _ (reflTrans_adjIn_mono G (Finset.subset_insert e S)
              (Finset.mem_filter.mp hmem).2)
          · have hmem : u ∈ compOf G S (G.dst e) := by rw [← h2]; simp [compOf, Relation.ReflTransGen.refl]
            have h1 := reflTrans_adjIn_symm G _ (reflTrans_adjIn_mono G (Finset.subset_insert e S)
              (Finset.mem_filter.mp hmem).2)
            exact Relation.ReflTransGen.tail h1 ⟨e, Finset.mem_insert_self e S, Or.inr ⟨rfl, rfl⟩⟩
        exact compOf_eq_of_rel G (insert e S) hu_rel
      · rw [if_neg hsd]
        ext w
        simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hrel
          rcases hrel_step u w hrel with hS | ⟨hu_sd, _⟩
          · exact hS
          · exfalso; apply hsd
            rcases hu_sd with h1 | h2
            · exact Or.inl (compOf_eq_of_rel G S h1)
            · exact Or.inr (compOf_eq_of_rel G S h2)
        · exact reflTrans_adjIn_mono G (Finset.subset_insert e S)
    by_cases hsame : compOf G S (G.src e) = compOf G S (G.dst e)
    · have hle : (Finset.univ.image (compOf G (insert e S))).card = (Finset.univ.image (compOf G S)).card := by
        have hrel_e : Relation.ReflTransGen (adjIn G S) (G.src e) (G.dst e) := by
          have : G.dst e ∈ compOf G S (G.src e) := by rw [hsame]; simp [compOf, Relation.ReflTransGen.refl]
          exact (Finset.mem_filter.mp this).2
        have hce : ∀ u : V, compOf G (insert e S) u = compOf G S u := by
          intro u
          ext w
          simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hrel
            rcases hrel_step u w hrel with hS | ⟨hu_sd, hw_sd⟩
            · exact hS
            · have h1 : Relation.ReflTransGen (adjIn G S) u (G.src e) := by
                rcases hu_sd with h | h; exact h; exact h.trans (reflTrans_adjIn_symm G S hrel_e)
              have h2 : Relation.ReflTransGen (adjIn G S) (G.src e) w := by
                rcases hw_sd with h | h
                · exact reflTrans_adjIn_symm G S h
                · exact hrel_e.trans (reflTrans_adjIn_symm G S h)
              exact h1.trans h2
          · exact reflTrans_adjIn_mono G (Finset.subset_insert e S)
        have himg : Finset.univ.image (compOf G (insert e S)) = Finset.univ.image (compOf G S) :=
          Finset.image_congr fun u _ => hce u
        rw [himg]
      omega
    · have hmem : compOf G S (G.dst e) ∈ Finset.univ.image (compOf G S) :=
        Finset.mem_image.mpr ⟨G.dst e, Finset.mem_univ _, rfl⟩
      have hsub' : Finset.univ.image (compOf G (insert e S)) ⊆
          ((Finset.univ.image (compOf G S)).erase (compOf G S (G.dst e))).image f := by
        intro C hC
        rw [Finset.mem_image] at hC
        rcases hC with ⟨u, _, rfl⟩
        rw [hcomp_eq u, Finset.mem_image]
        by_cases hdst : compOf G S u = compOf G S (G.dst e)
        · exact ⟨compOf G S (G.src e),
            Finset.mem_erase.mpr ⟨hsame, Finset.mem_image.mpr ⟨G.src e, Finset.mem_univ _, rfl⟩⟩,
            by simp [f, hdst]⟩
        · exact ⟨compOf G S u,
            Finset.mem_erase.mpr ⟨hdst, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩, rfl⟩
      have hle1 : (Finset.univ.image (compOf G (insert e S))).card ≤
          ((Finset.univ.image (compOf G S)).erase (compOf G S (G.dst e))).card :=
        le_trans (Finset.card_le_card hsub') Finset.card_image_le
      have hle2 : ((Finset.univ.image (compOf G S)).erase (compOf G S (G.dst e))).card + 1 =
          (Finset.univ.image (compOf G S)).card :=
        Finset.card_erase_add_one hmem
      have hpos : 1 ≤ (Finset.univ.image (compOf G (insert e S))).card := by
        haveI := G.nonempty
        exact Finset.card_pos.mpr ⟨compOf G (insert e S) (Classical.arbitrary V),
          Finset.mem_image.mpr ⟨Classical.arbitrary V, Finset.mem_univ _, rfl⟩⟩
      have hge_one : (Finset.univ.image (compOf G S)).card ≤
          (Finset.univ.image (compOf G (insert e S))).card + 1 := by
        have hsurj : Finset.univ.image (compOf G S) ⊆
            insert (compOf G S (G.dst e))
              (insert (compOf G S (G.src e)) (Finset.univ.image (compOf G (insert e S)))) := by
          intro C hC
          rw [Finset.mem_image] at hC
          rcases hC with ⟨u, _, rfl⟩
          by_cases h1 : compOf G S u = compOf G S (G.dst e)
          · exact Finset.mem_insert.mpr (Or.inl h1)
          · by_cases h2 : compOf G S u = compOf G S (G.src e)
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl h2)))
            · have heq := hcomp_eq u
              dsimp only [f] at heq
              rw [if_neg (by tauto)] at heq
              exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
                (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, heq⟩))))
        have hmem_src : compOf G (insert e S) (G.src e) ∈ Finset.univ.image (compOf G (insert e S)) :=
          Finset.mem_image.mpr ⟨G.src e, Finset.mem_univ _, rfl⟩
        have hnot_mem : compOf G S (G.src e) ∉ Finset.univ.image (compOf G (insert e S)) := by
          intro hm
          rw [Finset.mem_image] at hm
          rcases hm with ⟨u, _, hu⟩
          have hdst_in : G.dst e ∈ compOf G (insert e S) u := by
            have h1 : G.src e ∈ compOf G (insert e S) u := by rw [hu]; simp [compOf, Relation.ReflTransGen.refl]
            have hrel := (Finset.mem_filter.mp h1).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Relation.ReflTransGen.tail hrel ⟨e, Finset.mem_insert_self e S, Or.inl ⟨rfl, rfl⟩⟩⟩
          rw [hu] at hdst_in
          have hrel_sd := (Finset.mem_filter.mp hdst_in).2
          exact hsame (compOf_eq_of_rel G S hrel_sd)
        have hnot_mem2 : compOf G S (G.dst e) ∉ Finset.univ.image (compOf G (insert e S)) := by
          intro hm
          rw [Finset.mem_image] at hm
          rcases hm with ⟨u, _, hu⟩
          have hsrc_in : G.src e ∈ compOf G (insert e S) u := by
            have h1 : G.dst e ∈ compOf G (insert e S) u := by rw [hu]; simp [compOf, Relation.ReflTransGen.refl]
            have hrel := (Finset.mem_filter.mp h1).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Relation.ReflTransGen.tail hrel ⟨e, Finset.mem_insert_self e S, Or.inr ⟨rfl, rfl⟩⟩⟩
          rw [hu] at hsrc_in
          have hrel_ds := (Finset.mem_filter.mp hsrc_in).2
          exact hsame (compOf_eq_of_rel G S hrel_ds).symm
        have hsub2 : (Finset.univ.image (compOf G S)).erase (compOf G S (G.dst e)) ⊆
            insert (compOf G S (G.src e))
              ((Finset.univ.image (compOf G (insert e S))).erase (compOf G (insert e S) (G.src e))) := by
          intro C hC
          have hne_dst : C ≠ compOf G S (G.dst e) := (Finset.mem_erase.mp hC).1
          have hCin := (Finset.mem_erase.mp hC).2
          rw [Finset.mem_image] at hCin
          rcases hCin with ⟨u, _, rfl⟩
          by_cases h2 : compOf G S u = compOf G S (G.src e)
          · exact Finset.mem_insert.mpr (Or.inl h2)
          · have heq := hcomp_eq u
            dsimp only [f] at heq
            rw [if_neg (by tauto)] at heq
            refine Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨?_,
              Finset.mem_image.mpr ⟨u, Finset.mem_univ _, heq⟩⟩))
            intro hbad
            have hsrc_in : G.src e ∈ compOf G (insert e S) (G.src e) := by simp [compOf, Relation.ReflTransGen.refl]
            rw [← hbad] at hsrc_in
            exact h2 (compOf_eq_of_rel G S (Finset.mem_filter.mp hsrc_in).2)
        have hc1 := Finset.card_le_card hsub2
        have hc2 : (insert (compOf G S (G.src e))
            ((Finset.univ.image (compOf G (insert e S))).erase (compOf G (insert e S) (G.src e)))).card ≤
            (Finset.univ.image (compOf G (insert e S))).card := by
          have := Finset.card_erase_add_one hmem_src
          have := Finset.card_insert_le (compOf G S (G.src e))
            ((Finset.univ.image (compOf G (insert e S))).erase (compOf G (insert e S) (G.src e)))
          omega
        omega
      omega

lemma card_le_add_one_of_connected {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (S : Finset E) (hconn : isConnectedSubgraph G S) :
    Fintype.card V ≤ S.card + 1 := by
  haveI := G.nonempty
  have h1 := comps_card_add_edges_ge G S
  have hcomp : Finset.univ.image (compOf G S) = {Finset.univ} := by
    ext C
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨u, rfl⟩
      ext v
      simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hconn u v
    · rintro rfl
      refine ⟨Classical.arbitrary V, ?_⟩
      ext v
      simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hconn (Classical.arbitrary V) v
  rw [hcomp, Finset.card_singleton] at h1
  omega

lemma spanningTree_erase_not_connected {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : Multigraph V E) {T : Finset E}
    (hT : isSpanningTree G T) {e : E} (he : e ∈ T) :
    ¬ Relation.ReflTransGen (adjIn G (T.erase e)) (G.src e) (G.dst e) := by
  intro hrel
  have hconn : isConnectedSubgraph G (T.erase e) := by
    intro u v
    induction hT.1 u v with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨e', he', hbc⟩
      by_cases hee : e' = e
      · subst hee
        rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ih.trans hrel
        · exact ih.trans (reflTrans_adjIn_symm G _ hrel)
      · exact Relation.ReflTransGen.tail ih ⟨e', Finset.mem_erase.mpr ⟨hee, he'⟩, hbc⟩
  have hle := card_le_add_one_of_connected G (T.erase e) hconn
  have hcard : (T.erase e).card + 1 = T.card := Finset.card_erase_add_one he
  have hTcard := hT.2
  omega

def IsTreeOn {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (X : Finset V) (S : Finset E) : Prop :=
  (∀ u ∈ X, ∀ v ∈ X, Relation.ReflTransGen (adjIn G S) u v) ∧
  (∀ e ∈ S, G.src e ∈ X ∧ G.dst e ∈ X) ∧
  S.card + 1 = X.card

lemma isTreeOn_singleton {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) : IsTreeOn G {q} ∅ := by
  refine ⟨fun u hu v hv => ?_, fun e he => absurd he (Finset.notMem_empty e), by simp⟩
  rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]

lemma isTreeOn_insert {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) {X : Finset V} {S : Finset E} (h : IsTreeOn G X S)
    {f : E} {u v : V} (hu : u ∈ X) (hv : v ∉ X)
    (hf : (G.src f = u ∧ G.dst f = v) ∨ (G.dst f = u ∧ G.src f = v)) :
    IsTreeOn G (insert v X) (insert f S) := by
  have hfS : f ∉ S := by
    intro hmem
    have h2 := h.2.1 f hmem
    rcases hf with ⟨_, hdv⟩ | ⟨_, hsv⟩
    · exact hv (hdv ▸ h2.2)
    · exact hv (hsv ▸ h2.1)
  have hvu : Relation.ReflTransGen (adjIn G (insert f S)) v u :=
    Relation.ReflTransGen.single ⟨f, Finset.mem_insert_self f S,
      by rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy
    have htoU : ∀ z ∈ insert v X, Relation.ReflTransGen (adjIn G (insert f S)) z u := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzX
      · exact hvu
      · exact reflTrans_adjIn_mono G (Finset.subset_insert f S) (h.1 z hzX u hu)
    exact (htoU x hx).trans (reflTrans_adjIn_symm G _ (htoU y hy))
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | heS
    · rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ Finset.mem_insert_of_mem hu, h2 ▸ Finset.mem_insert_self v X⟩
      · exact ⟨h2 ▸ Finset.mem_insert_self v X, h1 ▸ Finset.mem_insert_of_mem hu⟩
    · have h2 := h.2.1 e heS
      exact ⟨Finset.mem_insert_of_mem h2.1, Finset.mem_insert_of_mem h2.2⟩
  · rw [Finset.card_insert_of_notMem hfS, Finset.card_insert_of_notMem hv]
    have := h.2.2
    omega

lemma cutCand_nonempty_of_isQReduced {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : Multigraph V E) (q : V) (D : V → ℤ)
    (hred : isQReduced G q D) (X : Finset V) (R : Finset E)
    (hqX : q ∈ X) (hXne : X ≠ Finset.univ)
    (hR_end : ∀ e ∈ R, G.src e ∈ X ∨ G.dst e ∈ X)
    (hR_le : ∀ v : V, v ∉ X → ((R.filter fun e => incEdge G v e).card : ℤ) ≤ D v) :
    (cutCand G X R).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  let A : Finset V := Finset.univ \ X
  have hAne : A.Nonempty := by
    by_contra hA0
    rw [Finset.not_nonempty_iff_eq_empty] at hA0
    apply hXne
    ext v
    simp only [Finset.mem_univ, iff_true]
    by_contra hvX
    have : v ∈ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvX⟩
    rw [hA0] at this
    exact Finset.notMem_empty v this
  have hqA : q ∉ A := by simp [A, hqX]
  obtain ⟨v, hvA, hvlt⟩ := hred.2 A hAne hqA
  have hvX : v ∉ X := (Finset.mem_sdiff.mp hvA).2
  have hsub : (Finset.univ.filter fun e : E =>
      (G.src e = v ∧ G.dst e ∉ A) ∨ (G.dst e = v ∧ G.src e ∉ A)) ⊆
      (R.filter fun e => incEdge G v e) := by
    intro e he
    have he' := (Finset.mem_filter.mp he).2
    have hinc : incEdge G v e := by
      rcases he' with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1
    refine Finset.mem_filter.mpr ⟨?_, hinc⟩
    by_contra heR
    have hcross : (G.src e ∈ X ∧ G.dst e ∉ X) ∨ (G.dst e ∈ X ∧ G.src e ∉ X) := by
      rcases he' with ⟨hs, hdA⟩ | ⟨hd, hsA⟩
      · have hdX : G.dst e ∈ X := by
          by_contra h; exact hdA (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
        exact Or.inr ⟨hdX, hs ▸ hvX⟩
      · have hsX : G.src e ∈ X := by
          by_contra h; exact hsA (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
        exact Or.inl ⟨hsX, hd ▸ hvX⟩
    have hmem : e ∈ cutCand G X R := Finset.mem_filter.mpr ⟨Finset.mem_univ e, heR, hcross⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty e hmem
  have hle1 : (outdeg G A v : ℤ) ≤ ((R.filter fun e => incEdge G v e).card : ℤ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hle2 := hR_le v hvX
  omega

lemma alg2Aux_inv {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
    (G : Multigraph V E) (q : V) (D : V → ℤ) (hred : isQReduced G q D) :
    ∀ (k : ℕ) (X : Finset V) (R T : Finset E),
      Fintype.card E - R.card = k →
      q ∈ X →
      IsTreeOn G X T →
      T ⊆ R →
      (∀ e ∈ R, G.src e ∈ X ∨ G.dst e ∈ X) →
      (∀ v : V, v ∉ X → ((R.filter fun e => incEdge G v e).card : ℤ) ≤ D v) →
      (alg2Aux G D X R T).1 = Finset.univ ∧
      isSpanningTree G (alg2Aux G D X R T).2.2 ∧
      (alg2Aux G D X R T).2.2 ⊆ (alg2Aux G D X R T).2.1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro X R T hk hqX htree hTR hRend hRle
    rw [alg2Aux]
    by_cases hX : X = Finset.univ
    · rw [dif_pos hX]
      subst hX
      refine ⟨rfl, ⟨fun u v => htree.1 u (Finset.mem_univ u) v (Finset.mem_univ v), ?_⟩, hTR⟩
      simpa using htree.2.2
    · rw [dif_neg hX]
      have hc : (cutCand G X R).Nonempty :=
        cutCand_nonempty_of_isQReduced G q D hred X R hqX hX hRend hRle
      rw [dif_pos hc]
      let f := (cutCand G X R).min' hc
      have hfmem := Finset.mem_filter.mp (Finset.min'_mem (cutCand G X R) hc)
      have hfR : f ∉ R := hfmem.2.1
      have hfcross := hfmem.2.2
      let v : V := if G.src f ∈ X then G.dst f else G.src f
      have hvX : v ∉ X := by
        dsimp [v]
        rcases hfcross with ⟨hs, hd⟩ | ⟨hd, hs⟩
        · rw [if_pos hs]; exact hd
        · rw [if_neg hs]; exact hs
      have huX : (if G.src f ∈ X then G.src f else G.dst f) ∈ X := by
        rcases hfcross with ⟨hs, _⟩ | ⟨hd, hs⟩
        · rw [if_pos hs]; exact hs
        · rw [if_neg hs]; exact hd
      have hfv : (G.src f = (if G.src f ∈ X then G.src f else G.dst f) ∧ G.dst f = v) ∨
          (G.dst f = (if G.src f ∈ X then G.src f else G.dst f) ∧ G.src f = v) := by
        dsimp [v]
        rcases hfcross with ⟨hs, _⟩ | ⟨_, hs⟩
        · rw [if_pos hs, if_pos hs]; exact Or.inl ⟨rfl, rfl⟩
        · rw [if_neg hs, if_neg hs]; exact Or.inr ⟨rfl, rfl⟩
      have hcard_lt : Fintype.card E - (insert f R).card < k := by
        have h1 : (insert f R).card = R.card + 1 := Finset.card_insert_of_notMem hfR
        have h2 : (insert f R).card ≤ Fintype.card E := Finset.card_le_univ _
        omega
      let burntInc := (R.filter fun e => incEdge G v e).card
      by_cases hhit : D v = (burntInc : ℤ)
      · have hhit' := hhit
        dsimp only [v, burntInc, f] at hhit'
        dsimp only
        simp only [hhit', ↓reduceIte]
        refine ih (Fintype.card E - (insert f R).card) hcard_lt
          (insert v X) (insert f R) (insert f T) rfl
          (Finset.mem_insert_of_mem hqX)
          (isTreeOn_insert G htree huX hvX hfv)
          (Finset.insert_subset_insert f hTR) ?_ ?_
        · intro e he
          rcases Finset.mem_insert.mp he with rfl | heR
          · rcases hfcross with ⟨hs, _⟩ | ⟨hd, _⟩
            · exact Or.inl (Finset.mem_insert_of_mem hs)
            · exact Or.inr (Finset.mem_insert_of_mem hd)
          · rcases hRend e heR with h1 | h2
            · exact Or.inl (Finset.mem_insert_of_mem h1)
            · exact Or.inr (Finset.mem_insert_of_mem h2)
        · intro w hw
          have hwv : w ≠ v := fun h => hw (h ▸ Finset.mem_insert_self v X)
          have hwX : w ∉ X := fun h => hw (Finset.mem_insert_of_mem h)
          have hnotinc : ¬ incEdge G w f := by
            rintro (h1 | h2)
            · rcases hfcross with ⟨hs, _⟩ | ⟨_, hs⟩
              · exact hwX (h1 ▸ hs)
              · apply hwv; dsimp [v]; rw [if_neg hs]; exact h1.symm
            · rcases hfcross with ⟨hs, _⟩ | ⟨hd, _⟩
              · apply hwv; dsimp [v]; rw [if_pos hs]; exact h2.symm
              · exact hwX (h2 ▸ hd)
          have hfeq : (insert f R).filter (fun e => incEdge G w e) = R.filter (fun e => incEdge G w e) := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | heR, hinc⟩
              · exact absurd hinc hnotinc
              · exact ⟨heR, hinc⟩
            · rintro ⟨heR, hinc⟩; exact ⟨Or.inr heR, hinc⟩
          rw [hfeq]
          exact hRle w hwX
      · have hhit' := hhit
        dsimp only [v, burntInc, f] at hhit'
        dsimp only
        simp only [hhit', ↓reduceIte]
        refine ih (Fintype.card E - (insert f R).card) hcard_lt
          X (insert f R) T rfl hqX htree (subset_trans hTR (Finset.subset_insert f R)) ?_ ?_
        · intro e he
          rcases Finset.mem_insert.mp he with rfl | heR
          · rcases hfcross with ⟨hs, _⟩ | ⟨hd, _⟩
            · exact Or.inl hs
            · exact Or.inr hd
          · exact hRend e heR
        · intro w hwX
          by_cases hwv : w = v
          · rw [hwv]
            have hle_v := hRle v hvX
            have hcard_le : ((insert f R).filter (fun e => incEdge G v e)).card ≤ burntInc + 1 := by
              have hsub : (insert f R).filter (fun e => incEdge G v e) ⊆
                  insert f (R.filter (fun e => incEdge G v e)) := by
                intro e he
                rcases Finset.mem_filter.mp he with ⟨he', hinc⟩
                rcases Finset.mem_insert.mp he' with rfl | heR
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨heR, hinc⟩)
              exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
            omega
          · have hnotinc : ¬ incEdge G w f := by
              rintro (h1 | h2)
              · rcases hfcross with ⟨hs, _⟩ | ⟨_, hs⟩
                · exact hwX (h1 ▸ hs)
                · apply hwv; dsimp [v]; rw [if_neg hs]; exact h1.symm
              · rcases hfcross with ⟨hs, _⟩ | ⟨hd, _⟩
                · apply hwv; dsimp [v]; rw [if_pos hs]; exact h2.symm
                · exact hwX (h2 ▸ hd)
            have hfeq : (insert f R).filter (fun e => incEdge G w e) = R.filter (fun e => incEdge G w e) := by
              ext e
              simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | heR, hinc⟩
                · exact absurd hinc hnotinc
                · exact ⟨heR, hinc⟩
              · rintro ⟨heR, hinc⟩; exact ⟨Or.inr heR, hinc⟩
            rw [hfeq]
            exact hRle w hwX

lemma cutCand_nonempty_of_tree {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : Multigraph V E) (T : Finset E)
    (hT : isSpanningTree G T) (X : Finset V) (R : Finset E)
    (hXne : X.Nonempty) (hXuniv : X ≠ Finset.univ)
    (hTR_end : ∀ e ∈ T ∩ R, G.src e ∈ X ∧ G.dst e ∈ X) :
    (cutCand G X R).Nonempty := by
  obtain ⟨u, hu⟩ := hXne
  have hnot : ∃ w : V, w ∉ X := by
    by_contra hall; push_neg at hall; apply hXuniv; ext x; simp [hall x]
  obtain ⟨w, hw⟩ := hnot
  have hwalk : ∀ x y : V, Relation.ReflTransGen (adjIn G T) x y → x ∈ X → y ∉ X →
      ∃ e ∈ T, (G.src e ∈ X ∧ G.dst e ∉ X) ∨ (G.dst e ∈ X ∧ G.src e ∉ X) := by
    intro x y hrel
    induction hrel with
    | refl => intro hx hy; exact absurd hx hy
    | @tail b c _ hstep ih =>
      intro hx hc
      by_cases hb : b ∈ X
      · rcases hstep with ⟨e, heT, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact ⟨e, heT, Or.inl ⟨by rw [h1]; exact hb, by rw [h2]; exact hc⟩⟩
        · exact ⟨e, heT, Or.inr ⟨by rw [h1]; exact hb, by rw [h2]; exact hc⟩⟩
      · exact ih hx hb
  obtain ⟨e, heT, hcross⟩ := hwalk u w (hT.1 u w) hu hw
  have heR : e ∉ R := by
    intro hmem
    have hboth := hTR_end e (Finset.mem_inter.mpr ⟨heT, hmem⟩)
    rcases hcross with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2 hboth.2
    · exact h2 hboth.1
  exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, heR, hcross⟩⟩

lemma walk_edges_mem {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (T : Finset E) :
    ∀ {u v : V} {p : List E}, isWalkIn G T u v p → ∀ e ∈ p, e ∈ T := by
  intro u v p
  induction p generalizing u with
  | nil => intro _ e he; simp at he
  | cons hd tl ih =>
    intro ⟨h1, _, h2⟩ e he
    rcases List.mem_cons.mp he with rfl | hetl
    · exact h1
    · exact ih h2 e hetl

lemma walk_to_rel {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (T : Finset E) :
    ∀ {u v : V} {p : List E}, isWalkIn G T u v p →
      Relation.ReflTransGen (adjIn G T) u v := by
  intro u v p
  induction p generalizing u with
  | nil => intro h; subst h; exact Relation.ReflTransGen.refl
  | cons hd tl ih =>
    intro ⟨hmem, hinc, hrest⟩
    have hadj : adjIn G T u (if G.src hd = u then G.dst hd else G.src hd) := by
      refine ⟨hd, hmem, ?_⟩
      rcases hinc with hs | hd'
      · rw [if_pos hs]; exact Or.inl ⟨hs, rfl⟩
      · rw [if_neg (fun h => G.loopless hd (h.trans hd'.symm))]; exact Or.inr ⟨hd', rfl⟩
    exact Relation.ReflTransGen.head hadj (ih hrest)

lemma exists_walk_of_rel {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (T : Finset E) {u v : V}
    (h : Relation.ReflTransGen (adjIn G T) u v) :
    ∃ p : List E, isWalkIn G T u v p := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], rfl⟩
  | @head a b hstep _ ih =>
    rcases ih with ⟨p, hp⟩
    rcases hstep with ⟨e, heT, ⟨hs, hd⟩ | ⟨hd, hs⟩⟩
    · refine ⟨e :: p, heT, Or.inl hs, ?_⟩
      rw [if_pos hs, hd]; exact hp
    · refine ⟨e :: p, heT, Or.inr hd, ?_⟩
      rw [if_neg (fun h' => G.loopless e (h'.trans hd.symm)), hs]; exact hp

lemma walkVerts_head {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (u : V) (p : List E) :
    u ∈ walkVerts G u p := by
  cases p <;> simp [walkVerts]

lemma walk_split_at_mem_verts {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (T : Finset E) :
    ∀ {u v : V} {p : List E}, isWalkIn G T u v p →
      ∀ w ∈ walkVerts G u p,
        ∃ p₁ p₂ : List E, p = p₁ ++ p₂ ∧ isWalkIn G T u w p₁ ∧ isWalkIn G T w v p₂ := by
  intro u v p
  induction p generalizing u with
  | nil =>
    intro h w hw
    simp only [walkVerts, List.mem_singleton] at hw
    subst hw; subst h
    exact ⟨[], [], rfl, rfl, rfl⟩
  | cons e es ih =>
    intro ⟨heT, hinc, hrest⟩ w hw
    simp only [walkVerts, List.mem_cons] at hw
    rcases hw with rfl | hwtl
    · exact ⟨[], e :: es, rfl, rfl, heT, hinc, hrest⟩
    · obtain ⟨p₁, p₂, heq, h1, h2⟩ := ih hrest w hwtl
      exact ⟨e :: p₁, p₂, by simp [heq], ⟨heT, hinc, h1⟩, h2⟩

lemma exists_simplePath_of_rel {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (T : Finset E) {u v : V}
    (h : Relation.ReflTransGen (adjIn G T) u v) :
    ∃ p : List E, isSimplePath G T u v p := by
  have hex : ∃ n : ℕ, ∃ p : List E, p.length = n ∧ isWalkIn G T u v p := by
    obtain ⟨p, hp⟩ := exists_walk_of_rel G T h
    exact ⟨p.length, p, rfl, hp⟩
  let nmin := Nat.find hex
  obtain ⟨p, hplen, hpwalk⟩ := Nat.find_spec hex
  refine ⟨p, hpwalk, ?_⟩
  have hnodup : ∀ {x y : V} (l : List E), isWalkIn G T x y l →
      (∀ l' : List E, isWalkIn G T x y l' → l.length ≤ l'.length) →
      (walkVerts G x l).Nodup := by
    intro x y l
    induction l generalizing x with
    | nil => intro _ _; simp [walkVerts]
    | cons e es ih =>
      intro ⟨heT, hinc, hrest⟩ hmin
      simp only [walkVerts, List.nodup_cons]
      constructor
      · intro hxmem
        obtain ⟨p₁, p₂, heq, _, h2⟩ := walk_split_at_mem_verts G T hrest x hxmem
        have hlen := hmin p₂ h2
        have hlt : p₂.length < (e :: es).length := by
          simp [heq]
        omega
      · apply ih hrest
        intro l' hl'
        have h1 := hmin (e :: l') ⟨heT, hinc, hl'⟩
        simp at h1
        omega
  exact hnodup p hpwalk (fun l' hl' => by rw [hplen]; exact Nat.find_min' hex ⟨l', rfl, hl'⟩)

lemma walk_cross_cut {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (T : Finset E) (X : Finset V) :
    ∀ {u v : V} {p : List E}, isWalkIn G T u v p →
      ((u ∈ X ∧ v ∉ X) ∨ (v ∈ X ∧ u ∉ X)) →
      ∃ e ∈ p, (G.src e ∈ X ∧ G.dst e ∉ X) ∨ (G.dst e ∈ X ∧ G.src e ∉ X) := by
  intro u v p
  induction p generalizing u with
  | nil =>
    intro h hcross
    subst h
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd h1 h2
  | cons e es ih =>
    intro ⟨_, hinc, hrest⟩ hcross
    let w := if G.src e = u then G.dst e else G.src e
    have he_ends : (G.src e = u ∧ G.dst e = w) ∨ (G.dst e = u ∧ G.src e = w) := by
      dsimp [w]
      rcases hinc with hs | hd
      · rw [if_pos hs]; exact Or.inl ⟨hs, rfl⟩
      · rw [if_neg (fun h => G.loopless e (h.trans hd.symm))]; exact Or.inr ⟨hd, rfl⟩
    by_cases hwu : (u ∈ X ∧ w ∉ X) ∨ (w ∈ X ∧ u ∉ X)
    · refine ⟨e, List.mem_cons_self, ?_⟩
      rcases he_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hwu with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨h1 ▸ ha, h2 ▸ hb⟩
        · exact Or.inr ⟨h2 ▸ ha, h1 ▸ hb⟩
      · rcases hwu with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inr ⟨h1 ▸ ha, h2 ▸ hb⟩
        · exact Or.inl ⟨h2 ▸ ha, h1 ▸ hb⟩
    · have hcross' : (w ∈ X ∧ v ∉ X) ∨ (v ∈ X ∧ w ∉ X) := by
        by_cases hu : u ∈ X <;> by_cases hw : w ∈ X <;> tauto
      obtain ⟨e', he'es, hc⟩ := ih hrest hcross'
      exact ⟨e', List.mem_cons_of_mem e he'es, hc⟩

lemma simplePath_nodup_edges_in_tree {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : Multigraph V E) {T : Finset E}
    (hT : isSpanningTree G T) :
    ∀ {u v : V} {p : List E}, isSimplePath G T u v p →
      ∀ e ∈ p, ∃ p₁ p₂ : List E,
        (∀ x ∈ p₁, x ∈ p ∧ x ≠ e) ∧
        (∀ x ∈ p₂, x ∈ p ∧ x ≠ e) ∧
        ((isWalkIn G (T.erase e) u (G.src e) p₁ ∧ isWalkIn G (T.erase e) (G.dst e) v p₂) ∨
         (isWalkIn G (T.erase e) u (G.dst e) p₁ ∧ isWalkIn G (T.erase e) (G.src e) v p₂)) := by
  intro u v p
  induction p generalizing u with
  | nil => intro _ e he; simp at he
  | cons hd tl ih =>
    intro ⟨⟨hmem, hinc, hrest⟩, hnodup⟩ e he
    let w := if G.src hd = u then G.dst hd else G.src hd
    have hhd_ends : (G.src hd = u ∧ G.dst hd = w) ∨ (G.dst hd = u ∧ G.src hd = w) := by
      dsimp [w]
      rcases hinc with hs | hd'
      · rw [if_pos hs]; exact Or.inl ⟨hs, rfl⟩
      · rw [if_neg (fun h => G.loopless hd (h.trans hd'.symm))]; exact Or.inr ⟨hd', rfl⟩
    simp only [walkVerts, List.nodup_cons] at hnodup
    have hnot_hd_tl : hd ∉ tl := by
      intro hhd_in
      have hsub_walk : ∀ {a b : V} (l : List E), isWalkIn G T a b l → hd ∈ l →
          G.src hd ∈ walkVerts G a l ∧ G.dst hd ∈ walkVerts G a l := by
        intro a b l
        induction l generalizing a with
        | nil => intro _ h; simp at h
        | cons x xs ihw =>
          intro ⟨_, hxinc, hxrest⟩ hxin
          rcases List.mem_cons.mp hxin with hxe | hxrest_in
          · subst x
            rcases hxinc with hs | hd'
            · refine ⟨by rw [hs]; exact walkVerts_head G _ _, ?_⟩
              simp only [walkVerts, List.mem_cons, if_pos hs]
              exact Or.inr (walkVerts_head G _ _)
            · refine ⟨?_, by rw [hd']; exact walkVerts_head G _ _⟩
              have hne_s : G.src hd ≠ a := fun h => G.loopless hd (h.trans hd'.symm)
              simp only [walkVerts, List.mem_cons, if_neg hne_s]
              exact Or.inr (walkVerts_head G _ _)
          · obtain ⟨h1, h2⟩ := ihw hxrest hxrest_in
            simp only [walkVerts, List.mem_cons]
            exact ⟨Or.inr h1, Or.inr h2⟩
      obtain ⟨hs_in, hd_in⟩ := hsub_walk tl hrest hhd_in
      rcases hinc with hs | hd'
      · exact hnodup.1 (hs ▸ hs_in)
      · exact hnodup.1 (hd' ▸ hd_in)
    have hwalk_erase : ∀ {a b : V} (l : List E) (x : E),
        isWalkIn G T a b l → x ∉ l → isWalkIn G (T.erase x) a b l := by
      intro a b l x
      induction l generalizing a with
      | nil => intro h _; exact h
      | cons y ys ihw =>
        intro ⟨hyT, hyinc, hyrest⟩ hnot
        have hyne : y ≠ x := fun h => hnot (h ▸ List.mem_cons_self)
        have hnot' : x ∉ ys := fun h => hnot (List.mem_cons_of_mem y h)
        exact ⟨Finset.mem_erase.mpr ⟨hyne, hyT⟩, hyinc, ihw hyrest hnot'⟩
    rcases List.mem_cons.mp he with heq | hetl
    · subst e
      refine ⟨[], tl, fun x hx => by simp at hx,
        fun x hx => ⟨List.mem_cons_of_mem hd hx, fun h => hnot_hd_tl (h ▸ hx)⟩, ?_⟩
      have htl_er := hwalk_erase tl hd hrest hnot_hd_tl
      rcases hhd_ends with ⟨hs, hd'⟩ | ⟨hd', hs⟩
      · exact Or.inl ⟨hs.symm, hd' ▸ htl_er⟩
      · exact Or.inr ⟨hd'.symm, hs ▸ htl_er⟩
    · have hne : hd ≠ e := fun h => hnot_hd_tl (h ▸ hetl)
      obtain ⟨p₁, p₂, hp₁, hp₂, hcases⟩ := ih ⟨hrest, hnodup.2⟩ e hetl
      refine ⟨hd :: p₁, p₂, ?_, fun x hx => ⟨List.mem_cons_of_mem hd (hp₂ x hx).1, (hp₂ x hx).2⟩, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxp₁
        · exact ⟨List.mem_cons_self, hne⟩
        · exact ⟨List.mem_cons_of_mem hd (hp₁ x hxp₁).1, (hp₁ x hxp₁).2⟩
      · rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨⟨Finset.mem_erase.mpr ⟨hne, hmem⟩, hinc, h1⟩, h2⟩
        · exact Or.inr ⟨⟨Finset.mem_erase.mpr ⟨hne, hmem⟩, hinc, h1⟩, h2⟩

lemma alg3Aux_inv {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
    (G : Multigraph V E) (q : V) (T : Finset E) (hT : isSpanningTree G T) :
    ∀ (k : ℕ) (X : Finset V) (R : Finset E) (a : V → ℤ),
      Fintype.card E - R.card = k →
      q ∈ X →
      IsTreeOn G X (T ∩ R) →
      (∀ e ∈ R, G.src e ∈ X ∨ G.dst e ∈ X) →
      (∀ v ∈ X.erase q, 0 ≤ a v) →
      (∀ A : Finset V, A.Nonempty → q ∉ A → (A ∩ X).Nonempty → ∃ v ∈ A ∩ X, a v < (outdeg G A v : ℤ)) →
      (∑ u ∈ X.erase q, a u) + (∑ u ∈ Finset.univ \ X, ((R.filter fun e => incEdge G u e).card : ℤ)) =
        ((R \ T).card : ℤ) →
      let res := alg3Aux G T X R a
      res.1 = Finset.univ ∧
      T ⊆ res.2.1 ∧
      R ⊆ res.2.1 ∧
      (∀ v ∈ X.erase q, res.2.2 v = a v) ∧
      (∀ v : V, v ≠ q → 0 ≤ res.2.2 v) ∧
      (∀ v : V, v ∉ X → ((R.filter fun e => incEdge G v e).card : ℤ) ≤ res.2.2 v) ∧
      (∀ A : Finset V, A.Nonempty → q ∉ A → ∃ v ∈ A, res.2.2 v < (outdeg G A v : ℤ)) ∧
      (∑ u ∈ Finset.univ.erase q, res.2.2 u) = ((res.2.1 \ T).card : ℤ) ∧
      (∀ e : E, e ∉ T → e ∉ R →
        (∀ p : List E, isSimplePath G T (G.src e) (G.dst e) p → ∀ e' ∈ p, e' < e) →
        e ∉ res.2.1) ∧
      (∀ e : E, e ∉ T → ∀ p : List E, isSimplePath G T (G.src e) (G.dst e) p →
        ∀ emax ∈ p, (∀ e' ∈ p, e' ≤ emax) → e < emax → (emax ∉ R ∨ e ∈ R) →
        e ∈ res.2.1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro X R a hk hqX htree hRend hann hred_part hsum_inv
    rw [alg3Aux]
    by_cases hX : X = Finset.univ
    · rw [dif_pos hX]
      subst hX
      have hTR_eq : T ∩ R = T := by
        apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        have h1 := htree.2.2
        have h2 := hT.2
        simp only [Finset.card_univ] at h1
        omega
      have hTsubR : T ⊆ R := Finset.inter_eq_left.mp hTR_eq
      refine ⟨rfl, hTsubR, Finset.Subset.refl _, fun _ _ => rfl,
        fun v hv => hann v (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩),
        fun v hv => absurd (Finset.mem_univ v) hv,
        fun A hAne hqA => by
          obtain ⟨v, hv, hlt⟩ := hred_part A hAne hqA (by simpa using hAne)
          exact ⟨v, (Finset.mem_inter.mp hv).1, hlt⟩,
        by simpa using hsum_inv,
        fun e _ heR _ => heR,
        fun e _ p hp emax hemax _ _ hor => ?_⟩
      rcases hor with hnotR | hR
      · exact absurd (hTsubR (walk_edges_mem G T hp.1 emax hemax)) hnotR
      · exact hR
    · rw [dif_neg hX]
      have hc : (cutCand G X R).Nonempty :=
        cutCand_nonempty_of_tree G T hT X R ⟨q, hqX⟩ hX htree.2.1
      rw [dif_pos hc]
      let f := (cutCand G X R).min' hc
      have hfmem := Finset.mem_filter.mp (Finset.min'_mem (cutCand G X R) hc)
      have hfR : f ∉ R := hfmem.2.1
      have hfcross := hfmem.2.2
      let v : V := if G.src f ∈ X then G.dst f else G.src f
      let u : V := if G.src f ∈ X then G.src f else G.dst f
      have hvX : v ∉ X := by
        dsimp [v]
        rcases hfcross with ⟨hs, hd⟩ | ⟨hd, hs⟩
        · rw [if_pos hs]; exact hd
        · rw [if_neg hs]; exact hs
      have huX : u ∈ X := by
        dsimp [u]
        rcases hfcross with ⟨hs, _⟩ | ⟨hd, hs⟩
        · rw [if_pos hs]; exact hs
        · rw [if_neg hs]; exact hd
      have hfv : (G.src f = u ∧ G.dst f = v) ∨ (G.dst f = u ∧ G.src f = v) := by
        dsimp [u, v]
        rcases hfcross with ⟨hs, _⟩ | ⟨_, hs⟩
        · rw [if_pos hs, if_pos hs]; exact Or.inl ⟨rfl, rfl⟩
        · rw [if_neg hs, if_neg hs]; exact Or.inr ⟨rfl, rfl⟩
      have hcard_lt : Fintype.card E - (insert f R).card < k := by
        have h1 : (insert f R).card = R.card + 1 := Finset.card_insert_of_notMem hfR
        have h2 : (insert f R).card ≤ Fintype.card E := Finset.card_le_univ _
        omega
      have hnotinc_other : ∀ w : V, w ∉ X → w ≠ v → ¬ incEdge G w f := by
        intro w hwX hwv hinc
        rcases hinc with h1 | h2
        · rcases hfv with ⟨hs, _⟩ | ⟨_, hs⟩
          · exact hwX (h1 ▸ hs ▸ huX)
          · exact hwv (h1.symm.trans hs)
        · rcases hfv with ⟨_, hd⟩ | ⟨hd, _⟩
          · exact hwv (h2.symm.trans hd)
          · exact hwX (h2 ▸ hd ▸ huX)
      have hinc_v : incEdge G v f := by
        rcases hfv with ⟨_, hd⟩ | ⟨_, hs⟩
        · exact Or.inr hd
        · exact Or.inl hs
      have hfilt_other : ∀ w : V, w ∉ X → w ≠ v →
          (insert f R).filter (fun e => incEdge G w e) = R.filter (fun e => incEdge G w e) := by
        intro w hwX hwv
        ext e
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | heR, hinc⟩
          · exact absurd hinc (hnotinc_other w hwX hwv)
          · exact ⟨heR, hinc⟩
        · rintro ⟨heR, hinc⟩; exact ⟨Or.inr heR, hinc⟩
      have hfilt_v : (insert f R).filter (fun e => incEdge G v e) =
          insert f (R.filter (fun e => incEdge G v e)) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | heR, hinc⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨heR, hinc⟩
        · rintro (rfl | ⟨heR, hinc⟩)
          · exact ⟨Or.inl rfl, hinc_v⟩
          · exact ⟨Or.inr heR, hinc⟩
      have hf_not_filt_v : f ∉ R.filter (fun e => incEdge G v e) := fun h =>
        hfR (Finset.mem_filter.mp h).1
      have hact_f : ∀ e : E, e ∉ T → e ∉ R →
          (∀ p : List E, isSimplePath G T (G.src e) (G.dst e) p → ∀ e' ∈ p, e' < e) →
          e ≠ f := by
        intro e _ heR hact hef
        have hecross : (G.src e ∈ X ∧ G.dst e ∉ X) ∨ (G.dst e ∈ X ∧ G.src e ∉ X) := by
          rw [hef]; exact hfcross
        obtain ⟨p, hp⟩ := exists_simplePath_of_rel G T (hT.1 (G.src e) (G.dst e))
        obtain ⟨e', he'p, he'cross⟩ := walk_cross_cut G T X hp.1 hecross
        have he'T : e' ∈ T := walk_edges_mem G T hp.1 e' he'p
        have he'notR : e' ∉ R := by
          intro hm
          have hboth := htree.2.1 e' (Finset.mem_inter.mpr ⟨he'T, hm⟩)
          rcases he'cross with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact h2 hboth.2
          · exact h2 hboth.1
        have he'cand : e' ∈ cutCand G X R := Finset.mem_filter.mpr ⟨Finset.mem_univ e', he'notR, he'cross⟩
        have hle : e ≤ e' := by rw [hef]; exact Finset.min'_le (cutCand G X R) e' he'cand
        have hlt : e' < e := hact p hp e' he'p
        exact not_lt_of_ge hle hlt
      have hpas_f : ∀ e : E, e ∉ T → ∀ p : List E, isSimplePath G T (G.src e) (G.dst e) p →
          ∀ emax ∈ p, (∀ e' ∈ p, e' ≤ emax) → e < emax → emax ∉ R → e ∉ R → emax ≠ f := by
        intro e heT p hp emax hemax hmax hlt hemaxR heR hfeq
        have hemax_cross : (G.src emax ∈ X ∧ G.dst emax ∉ X) ∨ (G.dst emax ∈ X ∧ G.src emax ∉ X) := by
          rw [hfeq]; exact hfcross
        have hemaxT : emax ∈ T := walk_edges_mem G T hp.1 emax hemax
        obtain ⟨p₁, p₂, hp₁, hp₂, hsplit⟩ := simplePath_nodup_edges_in_tree G hT hp emax hemax
        have hcheck : ∀ (x y z₁ z₂ : V) (q₁ q₂ : List E),
            (G.src emax = x ∧ G.dst emax = y) ∨ (G.dst emax = x ∧ G.src emax = y) →
            (G.src e = z₁ ∧ G.dst e = z₂) ∨ (G.dst e = z₁ ∧ G.src e = z₂) →
            x ∈ X → y ∉ X →
            (∀ w ∈ q₁, w ∈ p ∧ w ≠ emax) →
            isWalkIn G (T.erase emax) z₁ x q₁ →
            isWalkIn G (T.erase emax) y z₂ q₂ → False := by
          intro x y z₁ z₂ q₁ q₂ hxy hze hxX hyX hq₁_sub hq₁ hq₂
          have hz₂_not : z₂ ∉ X := by
            intro hz₂X
            have hrel_xz2 : Relation.ReflTransGen (adjIn G (T ∩ R)) x z₂ := htree.1 x hxX z₂ hz₂X
            have hsub_er : T ∩ R ⊆ T.erase emax := by
              intro w hw
              rw [Finset.mem_inter] at hw
              exact Finset.mem_erase.mpr ⟨fun h => hemaxR (h ▸ hw.2), hw.1⟩
            have hrel1 : Relation.ReflTransGen (adjIn G (T.erase emax)) x z₂ :=
              reflTrans_adjIn_mono G hsub_er hrel_xz2
            have hrel2 : Relation.ReflTransGen (adjIn G (T.erase emax)) z₂ y :=
              reflTrans_adjIn_symm G _ (walk_to_rel G _ hq₂)
            have hrel_xy := hrel1.trans hrel2
            rcases hxy with ⟨hs, hd⟩ | ⟨hd, hs⟩
            · exact spanningTree_erase_not_connected G hT hemaxT (hs ▸ hd ▸ hrel_xy)
            · exact spanningTree_erase_not_connected G hT hemaxT (hs ▸ hd ▸ reflTrans_adjIn_symm G _ hrel_xy)
          have hz₁_in : z₁ ∈ X := by
            by_contra hz₁not
            obtain ⟨e', he'q1, he'cross⟩ := walk_cross_cut G (T.erase emax) X hq₁ (Or.inr ⟨hxX, hz₁not⟩)
            have he'T : e' ∈ T := (Finset.mem_erase.mp (walk_edges_mem G _ hq₁ e' he'q1)).2
            have he'notR : e' ∉ R := by
              intro hm
              have hboth := htree.2.1 e' (Finset.mem_inter.mpr ⟨he'T, hm⟩)
              rcases he'cross with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact h2 hboth.2
              · exact h2 hboth.1
            have he'cand : e' ∈ cutCand G X R := Finset.mem_filter.mpr ⟨Finset.mem_univ e', he'notR, he'cross⟩
            have hle1 : emax ≤ e' := by rw [hfeq]; exact Finset.min'_le (cutCand G X R) e' he'cand
            have hlt1 : e' < emax := lt_of_le_of_ne (hmax e' (hq₁_sub e' he'q1).1) (hq₁_sub e' he'q1).2
            exact not_lt_of_ge hle1 hlt1
          have hecross : (G.src e ∈ X ∧ G.dst e ∉ X) ∨ (G.dst e ∈ X ∧ G.src e ∉ X) := by
            rcases hze with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1 ▸ hz₁_in, h2 ▸ hz₂_not⟩
            · exact Or.inr ⟨h1 ▸ hz₁_in, h2 ▸ hz₂_not⟩
          have hecand : e ∈ cutCand G X R := Finset.mem_filter.mpr ⟨Finset.mem_univ e, heR, hecross⟩
          have hle_e : emax ≤ e := by rw [hfeq]; exact Finset.min'_le (cutCand G X R) e hecand
          exact not_lt_of_ge hle_e hlt
        have walk_rev : ∀ {a b : V} (l : List E), isWalkIn G (T.erase emax) a b l →
            ∃ l' : List E, (∀ x ∈ l', x ∈ l) ∧ isWalkIn G (T.erase emax) b a l' := by
          intro a b l
          induction l generalizing a with
          | nil => intro h; subst h; exact ⟨[], fun _ h => h, rfl⟩
          | cons x xs ihw =>
            intro ⟨hxT, hxinc, hxrest⟩
            obtain ⟨l', hl'sub, hl'walk⟩ := ihw hxrest
            have hwalk_append : ∀ {c d y : V} (r₁ r₂ : List E),
                isWalkIn G (T.erase emax) c d r₁ → isWalkIn G (T.erase emax) d y r₂ →
                isWalkIn G (T.erase emax) c y (r₁ ++ r₂) := by
              intro c d y r₁ r₂
              induction r₁ generalizing c with
              | nil => intro h1 h2; subst h1; exact h2
              | cons z zs ih2 =>
                intro ⟨hz1, hz2, hz3⟩ h2
                exact ⟨hz1, hz2, ih2 hz3 h2⟩
            let nxt := if G.src x = a then G.dst x else G.src x
            have hstep_back : isWalkIn G (T.erase emax) nxt a [x] := by
              dsimp [nxt]
              rcases hxinc with hs | hd'
              · rw [if_pos hs]
                have hne : G.src x ≠ G.dst x := fun h => G.loopless x h
                refine ⟨hxT, Or.inr rfl, ?_⟩
                change (if G.src x = G.dst x then G.dst x else G.src x) = a
                rw [if_neg hne, hs]
              · have hne : G.src x ≠ a := fun h => G.loopless x (h.trans hd'.symm)
                rw [if_neg hne]
                refine ⟨hxT, Or.inl rfl, ?_⟩
                change (if G.src x = G.src x then G.dst x else G.src x) = a
                rw [if_pos rfl, hd']
            refine ⟨l' ++ [x], fun z hz => ?_, hwalk_append l' [x] hl'walk hstep_back⟩
            rcases List.mem_append.mp hz with hz1 | hz2
            · exact List.mem_cons_of_mem x (hl'sub z hz1)
            · simp only [List.mem_singleton] at hz2; subst hz2; exact List.mem_cons_self
        rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hemax_cross with ⟨hsX, hdX⟩ | ⟨hdX, hsX⟩
          · exact hcheck (G.src emax) (G.dst emax) (G.src e) (G.dst e) p₁ p₂
              (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hsX hdX hp₁ h1 h2
          · obtain ⟨q₁, hq₁sub, hq₁⟩ := walk_rev p₂ h2
            obtain ⟨q₂, hq₂sub, hq₂⟩ := walk_rev p₁ h1
            exact hcheck (G.dst emax) (G.src emax) (G.dst e) (G.src e) q₁ q₂
              (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) hdX hsX
              (fun w hw => hp₂ w (hq₁sub w hw)) hq₁ hq₂
        · rcases hemax_cross with ⟨hsX, hdX⟩ | ⟨hdX, hsX⟩
          · obtain ⟨q₁, hq₁sub, hq₁⟩ := walk_rev p₂ h2
            obtain ⟨q₂, hq₂sub, hq₂⟩ := walk_rev p₁ h1
            exact hcheck (G.src emax) (G.dst emax) (G.dst e) (G.src e) q₁ q₂
              (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) hsX hdX
              (fun w hw => hp₂ w (hq₁sub w hw)) hq₁ hq₂
          · exact hcheck (G.dst emax) (G.src emax) (G.src e) (G.dst e) p₁ p₂
              (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hdX hsX hp₁ h1 h2
      by_cases hfT : f ∈ T
      · rw [if_pos hfT]
        let burntInc := (R.filter fun e => incEdge G v e).card
        let a' := Function.update a v (burntInc : ℤ)
        have hTR' : T ∩ insert f R = insert f (T ∩ R) := by
          ext e; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
          · rintro ⟨heT, rfl | heR⟩; exact Or.inl rfl; exact Or.inr ⟨heT, heR⟩
          · rintro (rfl | ⟨heT, heR⟩); exact ⟨hfT, Or.inl rfl⟩; exact ⟨heT, Or.inr heR⟩
        have hvq : v ≠ q := fun h => hvX (h ▸ hqX)
        have hsum' : (∑ w ∈ (insert v X).erase q, a' w) +
            (∑ w ∈ Finset.univ \ insert v X, (((insert f R).filter fun e => incEdge G w e).card : ℤ)) =
            (((insert f R) \ T).card : ℤ) := by
          have hsdiff_eq : (insert f R) \ T = R \ T := by
            ext e; simp only [Finset.mem_sdiff, Finset.mem_insert]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun he => h2 (he ▸ hfT)), h2⟩,
              fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
          rw [hsdiff_eq, ← hsum_inv]
          have h1 : (insert v X).erase q = insert v (X.erase q) := Finset.erase_insert_of_ne hvq
          have hv_not_er : v ∉ X.erase q := fun h => hvX (Finset.mem_erase.mp h).2
          rw [h1, Finset.sum_insert hv_not_er]
          have hsum_X : ∑ w ∈ X.erase q, a' w = ∑ w ∈ X.erase q, a w := by
            refine Finset.sum_congr rfl fun w hw => ?_
            have hne : w ≠ v := fun h => hvX (h ▸ (Finset.mem_erase.mp hw).2)
            exact Function.update_of_ne hne _ _
          have ha'v : a' v = (burntInc : ℤ) := Function.update_self v _ a
          have hv_in_sdiff : v ∈ Finset.univ \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvX⟩
          have h2 : Finset.univ \ X = insert v (Finset.univ \ insert v X) := by
            ext w; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hwv : w = v <;> simp [hwv, hvX]
          have hv_not_sdiff2 : v ∉ Finset.univ \ insert v X := by simp
          have hsum_rest : ∑ w ∈ Finset.univ \ insert v X,
              (((insert f R).filter fun e => incEdge G w e).card : ℤ) =
              ∑ w ∈ Finset.univ \ insert v X, ((R.filter fun e => incEdge G w e).card : ℤ) := by
            refine Finset.sum_congr rfl fun w hw => ?_
            have hne : w ≠ v := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ Finset.mem_insert_self v X)
            have hwX : w ∉ X := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem h)
            rw [hfilt_other w hwX hne]
          rw [hsum_X, ha'v, hsum_rest, h2, Finset.sum_insert hv_not_sdiff2]
          dsimp [burntInc]; ring
        have hrec := ih (Fintype.card E - (insert f R).card) hcard_lt
          (insert v X) (insert f R) a' rfl
          (Finset.mem_insert_of_mem hqX)
          (by rw [hTR']; exact isTreeOn_insert G htree huX hvX hfv)
          (fun e he => by
            rcases Finset.mem_insert.mp he with rfl | heR
            · rcases hfcross with ⟨hs, _⟩ | ⟨hd, _⟩
              · exact Or.inl (Finset.mem_insert_of_mem hs)
              · exact Or.inr (Finset.mem_insert_of_mem hd)
            · rcases hRend e heR with h1 | h2
              · exact Or.inl (Finset.mem_insert_of_mem h1)
              · exact Or.inr (Finset.mem_insert_of_mem h2))
          (fun w hw => by
            by_cases hwv : w = v
            · subst hwv; simp [a']
            · rw [show a' w = a w from Function.update_of_ne hwv _ _]
              have hwX : w ∈ X.erase q := Finset.mem_erase.mpr
                ⟨(Finset.mem_erase.mp hw).1, (Finset.mem_insert.mp (Finset.mem_erase.mp hw).2).resolve_left hwv⟩
              exact hann w hwX)
          (fun A hAne hqA hAX' => by
            by_cases hAX : (A ∩ X).Nonempty
            · obtain ⟨w, hw, hlt⟩ := hred_part A hAne hqA hAX
              have hwv : w ≠ v := fun h => hvX (h ▸ (Finset.mem_inter.mp hw).2)
              refine ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
                Finset.mem_insert_of_mem (Finset.mem_inter.mp hw).2⟩, ?_⟩
              rw [show a' w = a w from Function.update_of_ne hwv _ _]
              exact hlt
            · rw [Finset.not_nonempty_iff_eq_empty] at hAX
              have hvA : v ∈ A := by
                obtain ⟨w, hw⟩ := hAX'
                rcases Finset.mem_inter.mp hw with ⟨hwA, hwX'⟩
                rcases Finset.mem_insert.mp hwX' with rfl | hwX
                · exact hwA
                · exfalso
                  have : w ∈ A ∩ X := Finset.mem_inter.mpr ⟨hwA, hwX⟩
                  rw [hAX] at this
                  exact Finset.notMem_empty w this
              refine ⟨v, Finset.mem_inter.mpr ⟨hvA, Finset.mem_insert_self v X⟩, ?_⟩
              have ha'v : a' v = (burntInc : ℤ) := Function.update_self v _ a
              rw [ha'v]
              have hdisj : ∀ x ∈ X, x ∉ A := fun x hx hxA => by
                have : x ∈ A ∩ X := Finset.mem_inter.mpr ⟨hxA, hx⟩
                rw [hAX] at this
                exact Finset.notMem_empty x this
              have hsub_out : insert f (R.filter fun e => incEdge G v e) ⊆
                  Finset.univ.filter fun e : E =>
                    (G.src e = v ∧ G.dst e ∉ A) ∨ (G.dst e = v ∧ G.src e ∉ A) := by
                intro e he
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
                rcases Finset.mem_insert.mp he with rfl | heR
                · rcases hfv with ⟨hs, hd⟩ | ⟨hd, hs⟩
                  · exact Or.inr ⟨hd, hdisj u huX ∘ (hs ▸ ·)⟩
                  · exact Or.inl ⟨hs, hdisj u huX ∘ (hd ▸ ·)⟩
                · rcases Finset.mem_filter.mp heR with ⟨heR', hinc⟩
                  rcases hinc with hs | hd
                  · refine Or.inl ⟨hs, ?_⟩
                    have hdX : G.dst e ∈ X := (hRend e heR').resolve_left (fun h => hvX (hs ▸ h))
                    exact hdisj _ hdX
                  · refine Or.inr ⟨hd, ?_⟩
                    have hsX : G.src e ∈ X := (hRend e heR').resolve_right (fun h => hvX (hd ▸ h))
                    exact hdisj _ hsX
              have hcard_lt' : burntInc < outdeg G A v := by
                have h1 := Finset.card_le_card hsub_out
                rw [Finset.card_insert_of_notMem hf_not_filt_v] at h1
                exact Nat.lt_of_succ_le h1
              exact_mod_cast hcard_lt')
          hsum'
        dsimp only at hrec ⊢
        refine ⟨hrec.1, hrec.2.1, subset_trans (Finset.subset_insert f R) hrec.2.2.1,
          fun w hw => by
            have hne : w ≠ v := fun h => hvX (h ▸ (Finset.mem_erase.mp hw).2)
            have h1 := hrec.2.2.2.1 w (Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hw).1, Finset.mem_insert_of_mem (Finset.mem_erase.mp hw).2⟩)
            rw [h1]; exact Function.update_of_ne hne _ _,
          hrec.2.2.2.2.1,
          fun w hwX => by
            by_cases hwv : w = v
            · rw [hwv]
              have h1 := hrec.2.2.2.1 v (Finset.mem_erase.mpr ⟨hvq, Finset.mem_insert_self v X⟩)
              rw [h1]
              dsimp only [a']
              rw [Function.update_self]
            · have hwX' : w ∉ insert v X := by simp [hwv, hwX]
              have h1 := hrec.2.2.2.2.2.1 w hwX'
              rw [hfilt_other w hwX hwv] at h1
              exact h1,
          hrec.2.2.2.2.2.2.1,
          hrec.2.2.2.2.2.2.2.1,
          fun e heT heR hact =>
            hrec.2.2.2.2.2.2.2.2.1 e heT (fun hm =>
              (Finset.mem_insert.mp hm).elim (hact_f e heT heR hact) heR) hact,
          fun e heT p hp emax hemax hmax hlt hor =>
            hrec.2.2.2.2.2.2.2.2.2 e heT p hp emax hemax hmax hlt (by
              rcases hor with hemaxR | heR
              · by_cases heR' : e ∈ R
                · exact Or.inr (Finset.mem_insert_of_mem heR')
                · left
                  intro hm
                  rcases Finset.mem_insert.mp hm with heq | hmR
                  · exact hpas_f e heT p hp emax hemax hmax hlt hemaxR heR' heq
                  · exact hemaxR hmR
              · exact Or.inr (Finset.mem_insert_of_mem heR))⟩
      · rw [if_neg hfT]
        have hTR' : T ∩ insert f R = T ∩ R := by
          ext e; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.resolve_left (fun he => hfT (he ▸ h1))⟩,
            fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩⟩
        have hsum' : (∑ w ∈ X.erase q, a w) +
            (∑ w ∈ Finset.univ \ X, (((insert f R).filter fun e => incEdge G w e).card : ℤ)) =
            (((insert f R) \ T).card : ℤ) := by
          have hsdiff_eq : (insert f R) \ T = insert f (R \ T) := by
            ext e; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | heR, hnotT⟩; exact Or.inl rfl; exact Or.inr ⟨heR, hnotT⟩
            · rintro (rfl | ⟨heR, hnotT⟩); exact ⟨Or.inl rfl, hfT⟩; exact ⟨Or.inr heR, hnotT⟩
          have hf_not_sdiff : f ∉ R \ T := fun h => hfR (Finset.mem_sdiff.mp h).1
          rw [hsdiff_eq, Finset.card_insert_of_notMem hf_not_sdiff, Nat.cast_add, Nat.cast_one, ← hsum_inv]
          have hv_in : v ∈ Finset.univ \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvX⟩
          rw [← Finset.add_sum_erase _ _ hv_in, ← Finset.add_sum_erase _ _ hv_in]
          rw [hfilt_v, Finset.card_insert_of_notMem hf_not_filt_v, Nat.cast_add, Nat.cast_one]
          have hrest_eq : ∑ w ∈ (Finset.univ \ X).erase v,
              (((insert f R).filter fun e => incEdge G w e).card : ℤ) =
              ∑ w ∈ (Finset.univ \ X).erase v, ((R.filter fun e => incEdge G w e).card : ℤ) := by
            refine Finset.sum_congr rfl fun w hw => ?_
            have hne : w ≠ v := (Finset.mem_erase.mp hw).1
            have hwX : w ∉ X := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hw).2).2
            rw [hfilt_other w hwX hne]
          rw [hrest_eq]; ring
        have hrec := ih (Fintype.card E - (insert f R).card) hcard_lt
          X (insert f R) a rfl hqX (by rw [hTR']; exact htree)
          (fun e he => by
            rcases Finset.mem_insert.mp he with rfl | heR
            · rcases hfcross with ⟨hs, _⟩ | ⟨hd, _⟩
              · exact Or.inl hs
              · exact Or.inr hd
            · exact hRend e heR)
          hann hred_part hsum'
        dsimp only at hrec ⊢
        refine ⟨hrec.1, hrec.2.1, subset_trans (Finset.subset_insert f R) hrec.2.2.1,
          hrec.2.2.2.1, hrec.2.2.2.2.1,
          fun w hwX => by
            have h1 := hrec.2.2.2.2.2.1 w hwX
            have hle : (R.filter fun e => incEdge G w e).card ≤
                ((insert f R).filter fun e => incEdge G w e).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert f R))
            have hleZ : ((R.filter fun e => incEdge G w e).card : ℤ) ≤
                (((insert f R).filter fun e => incEdge G w e).card : ℤ) := by exact_mod_cast hle
            exact le_trans hleZ h1,
          hrec.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.1,
          fun e heT heR hact =>
            hrec.2.2.2.2.2.2.2.2.1 e heT (fun hm =>
              (Finset.mem_insert.mp hm).elim (hact_f e heT heR hact) heR) hact,
          fun e heT p hp emax hemax hmax hlt hor =>
            hrec.2.2.2.2.2.2.2.2.2 e heT p hp emax hemax hmax hlt (by
              rcases hor with hemaxR | heR
              · by_cases heR' : e ∈ R
                · exact Or.inr (Finset.mem_insert_of_mem heR')
                · by_cases hef : e = f
                  · exact Or.inr (hef ▸ Finset.mem_insert_self f R)
                  · left
                    intro hm
                    rcases Finset.mem_insert.mp hm with heq | hmR
                    · exact hpas_f e heT p hp emax hemax hmax hlt hemaxR heR' heq
                    · exact hemaxR hmR
              · exact Or.inr (Finset.mem_insert_of_mem heR))⟩

lemma alg2_alg3_lockstep {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [LinearOrder E] (G : Multigraph V E) (q : V) (d : ℤ) (T : Finset E) (hT : isSpanningTree G T) :
    ∀ (k : ℕ) (X : Finset V) (R : Finset E) (a : V → ℤ),
      Fintype.card E - R.card = k →
      q ∈ X →
      IsTreeOn G X (T ∩ R) →
      (∀ e ∈ R, G.src e ∈ X ∨ G.dst e ∈ X) →
      (∀ v ∈ X.erase q, 0 ≤ a v) →
      (∀ A : Finset V, A.Nonempty → q ∉ A → (A ∩ X).Nonempty → ∃ v ∈ A ∩ X, a v < (outdeg G A v : ℤ)) →
      (∑ u ∈ X.erase q, a u) + (∑ u ∈ Finset.univ \ X, ((R.filter fun e => incEdge G u e).card : ℤ)) =
        ((R \ T).card : ℤ) →
      let D := Function.update (alg3Aux G T X R a).2.2 q
        (d - ∑ v ∈ Finset.univ.erase q, (alg3Aux G T X R a).2.2 v)
      (alg2Aux G D X R (T ∩ R)).2.2 = T ∧
      (alg2Aux G D X R (T ∩ R)).2.1 = (alg3Aux G T X R a).2.1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro X R a hk hqX htree hRend hann hred_part hsum_inv
    dsimp only
    by_cases hX : X = Finset.univ
    · subst hX
      rw [alg2Aux, dif_pos rfl, alg3Aux, dif_pos rfl]
      have hTR_eq : T ∩ R = T := by
        apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        have h1 := htree.2.2
        have h2 := hT.2
        simp only [Finset.card_univ] at h1
        omega
      exact ⟨hTR_eq, rfl⟩
    · have hc : (cutCand G X R).Nonempty :=
        cutCand_nonempty_of_tree G T hT X R ⟨q, hqX⟩ hX htree.2.1
      let f := (cutCand G X R).min' hc
      have hfmem := Finset.mem_filter.mp (Finset.min'_mem (cutCand G X R) hc)
      have hfR : f ∉ R := hfmem.2.1
      have hfcross := hfmem.2.2
      let v : V := if G.src f ∈ X then G.dst f else G.src f
      let u : V := if G.src f ∈ X then G.src f else G.dst f
      have hvX : v ∉ X := by
        dsimp [v]; rcases hfcross with ⟨hs, hd⟩ | ⟨_, hs⟩
        · rw [if_pos hs]; exact hd
        · rw [if_neg hs]; exact hs
      have huX : u ∈ X := by
        dsimp [u]; rcases hfcross with ⟨hs, _⟩ | ⟨hd, hs⟩
        · rw [if_pos hs]; exact hs
        · rw [if_neg hs]; exact hd
      have hfv : (G.src f = u ∧ G.dst f = v) ∨ (G.dst f = u ∧ G.src f = v) := by
        dsimp [u, v]; rcases hfcross with ⟨hs, _⟩ | ⟨_, hs⟩
        · rw [if_pos hs, if_pos hs]; exact Or.inl ⟨rfl, rfl⟩
        · rw [if_neg hs, if_neg hs]; exact Or.inr ⟨rfl, rfl⟩
      have hvq : v ≠ q := fun h => hvX (h ▸ hqX)
      have hcard_lt : Fintype.card E - (insert f R).card < k := by
        have h1 : (insert f R).card = R.card + 1 := Finset.card_insert_of_notMem hfR
        have h2 : (insert f R).card ≤ Fintype.card E := Finset.card_le_univ _
        omega
      have hinc_v : incEdge G v f := by
        rcases hfv with ⟨_, hd⟩ | ⟨_, hs⟩; exact Or.inr hd; exact Or.inl hs
      have hnotinc_other : ∀ w : V, w ∉ X → w ≠ v → ¬ incEdge G w f := by
        intro w hwX hwv hinc
        rcases hinc with h1 | h2
        · rcases hfv with ⟨hs, _⟩ | ⟨_, hs⟩
          · exact hwX (h1 ▸ hs ▸ huX)
          · exact hwv (h1.symm.trans hs)
        · rcases hfv with ⟨_, hd⟩ | ⟨hd, _⟩
          · exact hwv (h2.symm.trans hd)
          · exact hwX (h2 ▸ hd ▸ huX)
      have hfilt_other : ∀ w : V, w ∉ X → w ≠ v →
          (insert f R).filter (fun e => incEdge G w e) = R.filter (fun e => incEdge G w e) := by
        intro w hwX hwv; ext e; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨h1, hinc⟩ => ⟨h1.resolve_left (fun he => hnotinc_other w hwX hwv (he ▸ hinc)), hinc⟩,
          fun ⟨h1, hinc⟩ => ⟨Or.inr h1, hinc⟩⟩
      have hfilt_v : (insert f R).filter (fun e => incEdge G v e) =
          insert f (R.filter (fun e => incEdge G v e)) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨h1, hinc⟩ => h1.elim (fun he => Or.inl he) (fun he => Or.inr ⟨he, hinc⟩),
          fun h => h.elim (fun he => ⟨Or.inl he, he ▸ hinc_v⟩) (fun ⟨he, hinc⟩ => ⟨Or.inr he, hinc⟩)⟩
      have hf_not_filt_v : f ∉ R.filter (fun e => incEdge G v e) := fun h =>
        hfR (Finset.mem_filter.mp h).1
      let burntInc := (R.filter fun e => incEdge G v e).card
      by_cases hfT : f ∈ T
      · let a' := Function.update a v (burntInc : ℤ)
        have hTR' : T ∩ insert f R = insert f (T ∩ R) := by
          ext e; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ => h2.elim (fun he => Or.inl he) (fun he => Or.inr ⟨h1, he⟩),
            fun h => h.elim (fun he => ⟨he ▸ hfT, Or.inl he⟩) (fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩)⟩
        have hstep3 : alg3Aux G T X R a = alg3Aux G T (insert v X) (insert f R) a' := by
          conv_lhs => rw [alg3Aux]
          rw [dif_neg hX, dif_pos hc, if_pos hfT]
        have hsum' : (∑ w ∈ (insert v X).erase q, a' w) +
            (∑ w ∈ Finset.univ \ insert v X, (((insert f R).filter fun e => incEdge G w e).card : ℤ)) =
            (((insert f R) \ T).card : ℤ) := by
          have hsdiff_eq : (insert f R) \ T = R \ T := by
            ext e; simp only [Finset.mem_sdiff, Finset.mem_insert]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun he => h2 (he ▸ hfT)), h2⟩,
              fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
          rw [hsdiff_eq, ← hsum_inv, Finset.erase_insert_of_ne hvq,
            Finset.sum_insert (fun h => hvX (Finset.mem_erase.mp h).2)]
          have hsum_X : ∑ w ∈ X.erase q, a' w = ∑ w ∈ X.erase q, a w :=
            Finset.sum_congr rfl fun w hw => by
              dsimp [a']
              exact Function.update_of_ne (fun (h : w = v) => hvX (h ▸ (Finset.mem_erase.mp hw).2)) _ _
          have ha'v : a' v = (burntInc : ℤ) := Function.update_self v _ a
          have h2 : Finset.univ \ X = insert v (Finset.univ \ insert v X) := by
            ext w; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hwv : w = v <;> simp [hwv, hvX]
          have hsum_rest : ∑ w ∈ Finset.univ \ insert v X,
              (((insert f R).filter fun e => incEdge G w e).card : ℤ) =
              ∑ w ∈ Finset.univ \ insert v X, ((R.filter fun e => incEdge G w e).card : ℤ) :=
            Finset.sum_congr rfl fun w hw => by
              rw [hfilt_other w (fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem h))
                (fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ Finset.mem_insert_self v X))]
          rw [hsum_X, ha'v, hsum_rest, h2, Finset.sum_insert (by simp)]
          dsimp [burntInc]; ring
        have hrend' : ∀ e ∈ insert f R, G.src e ∈ insert v X ∨ G.dst e ∈ insert v X := by
          intro e he
          rcases Finset.mem_insert.mp he with rfl | heR
          · rcases hfcross with ⟨hs, _⟩ | ⟨hd, _⟩
            · exact Or.inl (Finset.mem_insert_of_mem hs)
            · exact Or.inr (Finset.mem_insert_of_mem hd)
          · rcases hRend e heR with h1 | h2
            · exact Or.inl (Finset.mem_insert_of_mem h1)
            · exact Or.inr (Finset.mem_insert_of_mem h2)
        have hann' : ∀ w ∈ (insert v X).erase q, 0 ≤ a' w := by
          intro w hw
          by_cases hwv : w = v
          · rw [hwv]; simp [a']
          · rw [show a' w = a w from Function.update_of_ne hwv _ _]
            exact hann w (Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hw).1, (Finset.mem_insert.mp (Finset.mem_erase.mp hw).2).resolve_left hwv⟩)
        have hred' : ∀ A : Finset V, A.Nonempty → q ∉ A → (A ∩ insert v X).Nonempty →
            ∃ w ∈ A ∩ insert v X, a' w < (outdeg G A w : ℤ) := by
          intro A hAne hqA hAX'
          by_cases hAX : (A ∩ X).Nonempty
          · obtain ⟨w, hw, hlt⟩ := hred_part A hAne hqA hAX
            have hwv : w ≠ v := fun h => hvX (h ▸ (Finset.mem_inter.mp hw).2)
            refine ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
              Finset.mem_insert_of_mem (Finset.mem_inter.mp hw).2⟩, ?_⟩
            rw [show a' w = a w from Function.update_of_ne hwv _ _]; exact hlt
          · rw [Finset.not_nonempty_iff_eq_empty] at hAX
            have hvA : v ∈ A := by
              obtain ⟨w, hw⟩ := hAX'
              rcases Finset.mem_inter.mp hw with ⟨hwA, hwX'⟩
              rcases Finset.mem_insert.mp hwX' with rfl | hwX
              · exact hwA
              · exfalso; have : w ∈ A ∩ X := Finset.mem_inter.mpr ⟨hwA, hwX⟩
                rw [hAX] at this; exact Finset.notMem_empty w this
            refine ⟨v, Finset.mem_inter.mpr ⟨hvA, Finset.mem_insert_self v X⟩, ?_⟩
            rw [show a' v = (burntInc : ℤ) from Function.update_self v _ a]
            have hdisj : ∀ x ∈ X, x ∉ A := fun x hx hxA => by
              have : x ∈ A ∩ X := Finset.mem_inter.mpr ⟨hxA, hx⟩
              rw [hAX] at this; exact Finset.notMem_empty x this
            have hsub_out : insert f (R.filter fun e => incEdge G v e) ⊆
                Finset.univ.filter fun e : E =>
                  (G.src e = v ∧ G.dst e ∉ A) ∨ (G.dst e = v ∧ G.src e ∉ A) := by
              intro e he; refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
              rcases Finset.mem_insert.mp he with rfl | heR
              · rcases hfv with ⟨hs, hd⟩ | ⟨hd, hs⟩
                · exact Or.inr ⟨hd, hdisj u huX ∘ (hs ▸ ·)⟩
                · exact Or.inl ⟨hs, hdisj u huX ∘ (hd ▸ ·)⟩
              · rcases Finset.mem_filter.mp heR with ⟨heR', hinc⟩
                rcases hinc with hs | hd
                · exact Or.inl ⟨hs, hdisj _ ((hRend e heR').resolve_left (fun h => hvX (hs ▸ h)))⟩
                · exact Or.inr ⟨hd, hdisj _ ((hRend e heR').resolve_right (fun h => hvX (hd ▸ h)))⟩
            have h1 := Finset.card_le_card hsub_out
            rw [Finset.card_insert_of_notMem hf_not_filt_v] at h1
            exact_mod_cast Nat.lt_of_succ_le h1
        have hinv' := alg3Aux_inv G q T hT (Fintype.card E - (insert f R).card)
          (insert v X) (insert f R) a' rfl (Finset.mem_insert_of_mem hqX)
          (by rw [hTR']; exact isTreeOn_insert G htree huX hvX hfv) hrend' hann' hred' hsum'
        dsimp only at hinv'
        have hDv : Function.update (alg3Aux G T X R a).2.2 q
            (d - ∑ w ∈ Finset.univ.erase q, (alg3Aux G T X R a).2.2 w) v = (burntInc : ℤ) := by
          rw [Function.update_of_ne hvq, hstep3]
          have h1 := hinv'.2.2.2.1 v (Finset.mem_erase.mpr ⟨hvq, Finset.mem_insert_self v X⟩)
          rw [h1]; exact Function.update_self v _ a
        have hrec := ih (Fintype.card E - (insert f R).card) hcard_lt
          (insert v X) (insert f R) a' rfl (Finset.mem_insert_of_mem hqX)
          (by rw [hTR']; exact isTreeOn_insert G htree huX hvX hfv) hrend' hann' hred' hsum'
        dsimp only at hrec
        let D' := Function.update (alg3Aux G T (insert v X) (insert f R) a').2.2 q
            (d - ∑ w ∈ Finset.univ.erase q, (alg3Aux G T (insert v X) (insert f R) a').2.2 w)
        have hDv' : D' v = (burntInc : ℤ) := by
          dsimp only [D']; rw [← hstep3]; exact hDv
        have hstep2 : alg2Aux G D' X R (T ∩ R) =
            alg2Aux G D' (insert v X) (insert f R) (insert f (T ∩ R)) := by
          conv_lhs => rw [alg2Aux]
          rw [dif_neg hX, dif_pos hc]
          simp [f, v, burntInc, hDv']
        rw [hstep3]
        change (alg2Aux G D' X R (T ∩ R)).2.2 = T ∧
          (alg2Aux G D' X R (T ∩ R)).2.1 = (alg3Aux G T (insert v X) (insert f R) a').2.1
        rw [hstep2, ← hTR']
        exact hrec
      · have hTR' : T ∩ insert f R = T ∩ R := by
          ext e; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.resolve_left (fun he => hfT (he ▸ h1))⟩,
            fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩⟩
        have hstep3 : alg3Aux G T X R a = alg3Aux G T X (insert f R) a := by
          conv_lhs => rw [alg3Aux]
          rw [dif_neg hX, dif_pos hc, if_neg hfT]
        have hsum' : (∑ w ∈ X.erase q, a w) +
            (∑ w ∈ Finset.univ \ X, (((insert f R).filter fun e => incEdge G w e).card : ℤ)) =
            (((insert f R) \ T).card : ℤ) := by
          have hsdiff_eq : (insert f R) \ T = insert f (R \ T) := by
            ext e; simp only [Finset.mem_sdiff, Finset.mem_insert]
            exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun he => Or.inl he) (fun he => Or.inr ⟨he, h2⟩),
              fun h => h.elim (fun he => ⟨Or.inl he, he ▸ hfT⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩)⟩
          rw [hsdiff_eq, Finset.card_insert_of_notMem (fun h => hfR (Finset.mem_sdiff.mp h).1),
            Nat.cast_add, Nat.cast_one, ← hsum_inv]
          have hv_in : v ∈ Finset.univ \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvX⟩
          rw [← Finset.add_sum_erase _ _ hv_in, ← Finset.add_sum_erase _ _ hv_in,
            hfilt_v, Finset.card_insert_of_notMem hf_not_filt_v, Nat.cast_add, Nat.cast_one]
          have hrest_eq : ∑ w ∈ (Finset.univ \ X).erase v,
              (((insert f R).filter fun e => incEdge G w e).card : ℤ) =
              ∑ w ∈ (Finset.univ \ X).erase v, ((R.filter fun e => incEdge G w e).card : ℤ) :=
            Finset.sum_congr rfl fun w hw => by
              rw [hfilt_other w (Finset.mem_sdiff.mp (Finset.mem_erase.mp hw).2).2 (Finset.mem_erase.mp hw).1]
          rw [hrest_eq]; ring
        have hrend' : ∀ e ∈ insert f R, G.src e ∈ X ∨ G.dst e ∈ X := by
          intro e he
          rcases Finset.mem_insert.mp he with rfl | heR
          · rcases hfcross with ⟨hs, _⟩ | ⟨hd, _⟩; exact Or.inl hs; exact Or.inr hd
          · exact hRend e heR
        have hinv' := alg3Aux_inv G q T hT (Fintype.card E - (insert f R).card)
          X (insert f R) a rfl hqX (by rw [hTR']; exact htree) hrend' hann hred_part hsum'
        dsimp only at hinv'
        have hDv_gt : (burntInc : ℤ) < Function.update (alg3Aux G T X (insert f R) a).2.2 q
            (d - ∑ w ∈ Finset.univ.erase q, (alg3Aux G T X (insert f R) a).2.2 w) v := by
          rw [Function.update_of_ne hvq]
          have h1 := hinv'.2.2.2.2.2.1 v hvX
          rw [hfilt_v, Finset.card_insert_of_notMem hf_not_filt_v, Nat.cast_add, Nat.cast_one] at h1
          dsimp [burntInc]; omega
        have hrec := ih (Fintype.card E - (insert f R).card) hcard_lt
          X (insert f R) a rfl hqX (by rw [hTR']; exact htree) hrend' hann hred_part hsum'
        dsimp only at hrec
        let D' := Function.update (alg3Aux G T X (insert f R) a).2.2 q
            (d - ∑ w ∈ Finset.univ.erase q, (alg3Aux G T X (insert f R) a).2.2 w)
        have hDv_ne : D' v ≠ (burntInc : ℤ) := ne_of_gt hDv_gt
        have hstep2 : alg2Aux G D' X R (T ∩ R) = alg2Aux G D' X (insert f R) (T ∩ R) := by
          conv_lhs => rw [alg2Aux]
          rw [dif_neg hX, dif_pos hc]
          simp [f, v, burntInc, hDv_ne]
        rw [hstep3]
        change (alg2Aux G D' X R (T ∩ R)).2.2 = T ∧
          (alg2Aux G D' X R (T ∩ R)).2.1 = (alg3Aux G T X (insert f R) a).2.1
        rw [hstep2, ← hTR']
        exact hrec

lemma alg3_alg2_lockstep {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [LinearOrder E] (G : Multigraph V E) (q : V) (D : V → ℤ) (hred : isQReduced G q D) :
    ∀ (k : ℕ) (X : Finset V) (R T : Finset E) (a : V → ℤ),
      Fintype.card E - R.card = k →
      q ∈ X →
      IsTreeOn G X T →
      T ⊆ R →
      (∀ e ∈ R, G.src e ∈ X ∨ G.dst e ∈ X) →
      (∀ v : V, v ∉ X → ((R.filter fun e => incEdge G v e).card : ℤ) ≤ D v) →
      (∀ v ∈ X.erase q, a v = D v) →
      let Tfin := (alg2Aux G D X R T).2.2
      (∀ e ∈ Tfin, e ∈ T ∨ e ∉ R) ∧
      (∀ v : V, v ≠ q → (alg3Aux G Tfin X R a).2.2 v = D v) ∧
      (alg3Aux G Tfin X R a).2.1 = (alg2Aux G D X R T).2.1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro X R T a hk hqX htree hTR hRend hRle ha_eq
    dsimp only
    by_cases hX : X = Finset.univ
    · subst hX
      rw [alg2Aux, dif_pos rfl, alg3Aux, dif_pos rfl]
      exact ⟨fun e he => Or.inl he, fun v hv => ha_eq v (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩), rfl⟩
    · have hc : (cutCand G X R).Nonempty :=
        cutCand_nonempty_of_isQReduced G q D hred X R hqX hX hRend hRle
      let f := (cutCand G X R).min' hc
      have hfmem := Finset.mem_filter.mp (Finset.min'_mem (cutCand G X R) hc)
      have hfR : f ∉ R := hfmem.2.1
      have hfcross := hfmem.2.2
      let v : V := if G.src f ∈ X then G.dst f else G.src f
      let u : V := if G.src f ∈ X then G.src f else G.dst f
      have hvX : v ∉ X := by
        dsimp [v]; rcases hfcross with ⟨hs, hd⟩ | ⟨_, hs⟩
        · rw [if_pos hs]; exact hd
        · rw [if_neg hs]; exact hs
      have huX : u ∈ X := by
        dsimp [u]; rcases hfcross with ⟨hs, _⟩ | ⟨hd, hs⟩
        · rw [if_pos hs]; exact hs
        · rw [if_neg hs]; exact hd
      have hfv : (G.src f = u ∧ G.dst f = v) ∨ (G.dst f = u ∧ G.src f = v) := by
        dsimp [u, v]; rcases hfcross with ⟨hs, _⟩ | ⟨_, hs⟩
        · rw [if_pos hs, if_pos hs]; exact Or.inl ⟨rfl, rfl⟩
        · rw [if_neg hs, if_neg hs]; exact Or.inr ⟨rfl, rfl⟩
      have hcard_lt : Fintype.card E - (insert f R).card < k := by
        have h1 : (insert f R).card = R.card + 1 := Finset.card_insert_of_notMem hfR
        have h2 : (insert f R).card ≤ Fintype.card E := Finset.card_le_univ _
        omega
      have hnotinc_other : ∀ w : V, w ∉ X → w ≠ v → ¬ incEdge G w f := by
        intro w hwX hwv hinc
        rcases hinc with h1 | h2
        · rcases hfv with ⟨hs, _⟩ | ⟨_, hs⟩
          · exact hwX (h1 ▸ hs ▸ huX)
          · exact hwv (h1.symm.trans hs)
        · rcases hfv with ⟨_, hd⟩ | ⟨hd, _⟩
          · exact hwv (h2.symm.trans hd)
          · exact hwX (h2 ▸ hd ▸ huX)
      have hfilt_other : ∀ w : V, w ∉ X → w ≠ v →
          (insert f R).filter (fun e => incEdge G w e) = R.filter (fun e => incEdge G w e) := by
        intro w hwX hwv; ext e; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨h1, hinc⟩ => ⟨h1.resolve_left (fun he => hnotinc_other w hwX hwv (he ▸ hinc)), hinc⟩,
          fun ⟨h1, hinc⟩ => ⟨Or.inr h1, hinc⟩⟩
      let burntInc := (R.filter fun e => incEdge G v e).card
      have hTsub : ∀ (k' : ℕ) (X' : Finset V) (R' T' : Finset E),
          Fintype.card E - R'.card = k' → T' ⊆ (alg2Aux G D X' R' T').2.2 := by
        intro k'
        induction k' using Nat.strong_induction_on with
        | ind k' ih' =>
          intro X' R' T' hk'
          rw [alg2Aux]
          by_cases h1 : X' = Finset.univ
          · rw [dif_pos h1]
          · rw [dif_neg h1]
            by_cases h2 : (cutCand G X' R').Nonempty
            · rw [dif_pos h2]
              dsimp only
              have hf' : (cutCand G X' R').min' h2 ∉ R' :=
                (Finset.mem_filter.mp (Finset.min'_mem _ h2)).2.1
              have hlt' : Fintype.card E - (insert ((cutCand G X' R').min' h2) R').card < k' := by
                have := Finset.card_insert_of_notMem hf'
                have := Finset.card_le_univ (insert ((cutCand G X' R').min' h2) R')
                omega
              let f' := (cutCand G X' R').min' h2
              let v' := if G.src f' ∈ X' then G.dst f' else G.src f'
              by_cases hcond : D v' = ((R'.filter fun e => incEdge G v' e).card : ℤ)
              · simp only [f', v'] at hcond
                simp only [hcond, ↓reduceIte]
                exact subset_trans (Finset.subset_insert _ _) (ih' _ hlt' _ _ _ rfl)
              · simp only [f', v'] at hcond
                simp only [hcond, ↓reduceIte]
                exact ih' _ hlt' _ _ _ rfl
            · rw [dif_neg h2]
      by_cases hhit : D v = (burntInc : ℤ)
      · have hstep2 : alg2Aux G D X R T = alg2Aux G D (insert v X) (insert f R) (insert f T) := by
          conv_lhs => rw [alg2Aux]
          rw [dif_neg hX, dif_pos hc]
          simp [f, v, burntInc, hhit]
        have hrec := ih (Fintype.card E - (insert f R).card) hcard_lt
          (insert v X) (insert f R) (insert f T) (Function.update a v (burntInc : ℤ)) rfl
          (Finset.mem_insert_of_mem hqX)
          (isTreeOn_insert G htree huX hvX hfv)
          (Finset.insert_subset_insert f hTR)
          (fun e he => by
            rcases Finset.mem_insert.mp he with rfl | heR
            · rcases hfcross with ⟨hs, _⟩ | ⟨hd, _⟩
              · exact Or.inl (Finset.mem_insert_of_mem hs)
              · exact Or.inr (Finset.mem_insert_of_mem hd)
            · rcases hRend e heR with h1 | h2
              · exact Or.inl (Finset.mem_insert_of_mem h1)
              · exact Or.inr (Finset.mem_insert_of_mem h2))
          (fun w hw => by
            have hwv : w ≠ v := fun h => hw (h ▸ Finset.mem_insert_self v X)
            have hwX : w ∉ X := fun h => hw (Finset.mem_insert_of_mem h)
            rw [hfilt_other w hwX hwv]; exact hRle w hwX)
          (fun w hw => by
            by_cases hwv : w = v
            · rw [hwv, Function.update_self]; exact hhit.symm
            · rw [Function.update_of_ne hwv]
              exact ha_eq w (Finset.mem_erase.mpr
                ⟨(Finset.mem_erase.mp hw).1, (Finset.mem_insert.mp (Finset.mem_erase.mp hw).2).resolve_left hwv⟩))
        dsimp only at hrec
        have hf_in_Tfin : f ∈ (alg2Aux G D (insert v X) (insert f R) (insert f T)).2.2 :=
          hTsub _ _ _ _ rfl (Finset.mem_insert_self f T)
        rw [hstep2]
        refine ⟨fun e he => ?_, ?_, ?_⟩
        · rcases hrec.1 e he with h1 | h2
          · rcases Finset.mem_insert.mp h1 with rfl | heT
            · exact Or.inr hfR
            · exact Or.inl heT
          · exact Or.inr (fun hm => h2 (Finset.mem_insert_of_mem hm))
        · intro w hw
          rw [alg3Aux, dif_neg hX, dif_pos hc, if_pos hf_in_Tfin]
          exact hrec.2.1 w hw
        · rw [alg3Aux, dif_neg hX, dif_pos hc, if_pos hf_in_Tfin]
          exact hrec.2.2
      · have hstep2 : alg2Aux G D X R T = alg2Aux G D X (insert f R) T := by
          conv_lhs => rw [alg2Aux]
          rw [dif_neg hX, dif_pos hc]
          simp [f, v, burntInc, hhit]
        have hrec := ih (Fintype.card E - (insert f R).card) hcard_lt
          X (insert f R) T a rfl hqX htree (subset_trans hTR (Finset.subset_insert f R))
          (fun e he => by
            rcases Finset.mem_insert.mp he with rfl | heR
            · rcases hfcross with ⟨hs, _⟩ | ⟨hd, _⟩; exact Or.inl hs; exact Or.inr hd
            · exact hRend e heR)
          (fun w hwX => by
            by_cases hwv : w = v
            · rw [hwv]
              have hle_v := hRle v hvX
              have hcard_le : ((insert f R).filter (fun e => incEdge G v e)).card ≤ burntInc + 1 := by
                have hsub : (insert f R).filter (fun e => incEdge G v e) ⊆
                    insert f (R.filter (fun e => incEdge G v e)) := by
                  intro e he
                  rcases Finset.mem_filter.mp he with ⟨he', hinc⟩
                  rcases Finset.mem_insert.mp he' with rfl | heR
                  · exact Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨heR, hinc⟩)
                exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
              omega
            · rw [hfilt_other w hwX hwv]; exact hRle w hwX)
          ha_eq
        dsimp only at hrec
        have hf_not_Tfin : f ∉ (alg2Aux G D X (insert f R) T).2.2 := by
          intro hm
          rcases hrec.1 f hm with hfT | hfnot
          · exact hfR (hTR hfT)
          · exact hfnot (Finset.mem_insert_self f R)
        rw [hstep2]
        refine ⟨fun e he => ?_, ?_, ?_⟩
        · rcases hrec.1 e he with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (fun hm => h2 (Finset.mem_insert_of_mem hm))
        · intro w hw
          rw [alg3Aux, dif_neg hX, dif_pos hc, if_neg hf_not_Tfin]
          exact hrec.2.1 w hw
        · rw [alg3Aux, dif_neg hX, dif_pos hc, if_neg hf_not_Tfin]
          exact hrec.2.2

theorem prove_claim_12 : claim_12 := by
  intro V E _ _ _ _ _ G q d
  have hinv3 : ∀ T : Finset E, isSpanningTree G T →
      let res := alg3Run G q T
      res.1 = Finset.univ ∧
      T ⊆ res.2.1 ∧
      (∀ v : V, v ≠ q → 0 ≤ res.2.2 v) ∧
      (∀ A : Finset V, A.Nonempty → q ∉ A → ∃ v ∈ A, res.2.2 v < (outdeg G A v : ℤ)) ∧
      (∑ u ∈ Finset.univ.erase q, res.2.2 u) = ((res.2.1 \ T).card : ℤ) ∧
      (∀ e : E, e ∉ T →
        (∀ p : List E, isSimplePath G T (G.src e) (G.dst e) p → ∀ e' ∈ p, e' < e) →
        e ∉ res.2.1) ∧
      (∀ e : E, e ∉ T → ∀ p : List E, isSimplePath G T (G.src e) (G.dst e) p →
        ∀ emax ∈ p, (∀ e' ∈ p, e' ≤ emax) → e < emax → e ∈ res.2.1) := by
    intro T hT
    have h := alg3Aux_inv G q T hT (Fintype.card E - (∅ : Finset E).card)
      {q} ∅ (fun _ => 0) rfl (Finset.mem_singleton_self q)
      (by simpa using isTreeOn_singleton G q)
      (fun e he => absurd he (Finset.notMem_empty e))
      (fun v hv => by simp at hv)
      (fun A _ hqA hne => by
        obtain ⟨v, hv⟩ := hne
        have hvq : v = q := Finset.mem_singleton.mp (Finset.mem_inter.mp hv).2
        exact absurd (hvq ▸ (Finset.mem_inter.mp hv).1) hqA)
      (by simp)
    dsimp only at h
    exact ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
      fun e heT hact => h.2.2.2.2.2.2.2.2.1 e heT (Finset.notMem_empty e) hact,
      fun e heT p hp emax hemax hmax hlt =>
        h.2.2.2.2.2.2.2.2.2 e heT p hp emax hemax hmax hlt (Or.inl (Finset.notMem_empty emax))⟩
  have hpart1 : ∀ D : V → ℤ, isQReduced G q D → divDeg D = d →
      isSpanningTree G (alg2Tree G q D) := by
    intro D hred _
    exact (alg2Aux_inv G q D hred (Fintype.card E - (∅ : Finset E).card)
      {q} ∅ ∅ rfl (Finset.mem_singleton_self q) (isTreeOn_singleton G q) (Finset.Subset.refl ∅)
      (fun e he => absurd he (Finset.notMem_empty e))
      (fun v hv => by
        simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
        exact hred.1 v (fun h => hv (h ▸ Finset.mem_singleton_self q)))).2.1
  have hpart2 : ∀ T : Finset E, isSpanningTree G T →
      isQReduced G q (alg3Div G q d T) ∧ divDeg (alg3Div G q d T) = d := by
    intro T hT
    have h := hinv3 T hT
    dsimp only at h
    constructor
    · refine ⟨fun v hv => by simp [alg3Div, Function.update_of_ne hv, h.2.2.1 v hv],
        fun A hAne hqA => ?_⟩
      obtain ⟨v, hvA, hlt⟩ := h.2.2.2.1 A hAne hqA
      have hvq : v ≠ q := fun he => hqA (he ▸ hvA)
      exact ⟨v, hvA, by simpa [alg3Div, Function.update_of_ne hvq] using hlt⟩
    · simp only [divDeg, alg3Div]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q), Function.update_self]
      have her : ∑ v ∈ Finset.univ.erase q, Function.update (alg3Run G q T).2.2 q
          (d - ∑ w ∈ Finset.univ.erase q, (alg3Run G q T).2.2 w) v =
          ∑ v ∈ Finset.univ.erase q, (alg3Run G q T).2.2 v :=
        Finset.sum_congr rfl fun v hv => Function.update_of_ne (Finset.mem_erase.mp hv).1 _ _
      rw [her]; ring
  have hlock23 : ∀ T : Finset E, isSpanningTree G T →
      alg2Tree G q (alg3Div G q d T) = T ∧ alg2R G q (alg3Div G q d T) = alg3R G q T := by
    intro T hT
    have h := alg2_alg3_lockstep G q d T hT (Fintype.card E - (∅ : Finset E).card)
      {q} ∅ (fun _ => 0) rfl (Finset.mem_singleton_self q)
      (by simpa using isTreeOn_singleton G q)
      (fun e he => absurd he (Finset.notMem_empty e))
      (fun v hv => by simp at hv)
      (fun A _ hqA hne => by
        obtain ⟨v, hv⟩ := hne
        exact absurd ((Finset.mem_singleton.mp (Finset.mem_inter.mp hv).2) ▸ (Finset.mem_inter.mp hv).1) hqA)
      (by simp)
    simpa [alg2Tree, alg2R, alg2Run, alg3Div, alg3R, alg3Run] using h
  have hlock32 : ∀ D : V → ℤ, isQReduced G q D → divDeg D = d →
      alg3Div G q d (alg2Tree G q D) = D ∧ alg3R G q (alg2Tree G q D) = alg2R G q D := by
    intro D hred hdeg
    have h := alg3_alg2_lockstep G q D hred (Fintype.card E - (∅ : Finset E).card)
      {q} ∅ ∅ (fun _ => 0) rfl (Finset.mem_singleton_self q) (isTreeOn_singleton G q) (Finset.Subset.refl ∅)
      (fun e he => absurd he (Finset.notMem_empty e))
      (fun v hv => by
        simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
        exact hred.1 v (fun he => hv (he ▸ Finset.mem_singleton_self q)))
      (fun v hv => by simp at hv)
    dsimp only at h
    refine ⟨?_, h.2.2⟩
    funext v
    by_cases hvq : v = q
    · subst hvq
      simp only [alg3Div, Function.update_self, alg3Run]
      have her : ∑ w ∈ Finset.univ.erase v, (alg3Aux G (alg2Tree G v D) {v} ∅ (fun _ => 0)).2.2 w =
          ∑ w ∈ Finset.univ.erase v, D w :=
        Finset.sum_congr rfl fun w hw => h.2.1 w (Finset.mem_erase.mp hw).1
      rw [her, ← hdeg]
      simp only [divDeg]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      ring
    · simp only [alg3Div, Function.update_of_ne hvq, alg3Run]
      exact h.2.1 v hvq
  have hpart5 : ∀ T : Finset E, isSpanningTree G T →
      (∀ e : E, e ∈ Finset.univ \ alg3R G q T ↔ isExternallyActive G T e) ∧
      (∀ e : E, e ∈ alg3R G q T \ T ↔ isExternallyPassive G T e) := by
    intro T hT
    have h := hinv3 T hT
    dsimp only at h
    have hTsub : T ⊆ alg3R G q T := h.2.1
    have hact_iff : ∀ e : E, e ∈ Finset.univ \ alg3R G q T ↔ isExternallyActive G T e := by
      intro e
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, isExternallyActive]
      constructor
      · intro henotR
        have henotT : e ∉ T := fun hm => henotR (hTsub hm)
        refine ⟨henotT, ?_⟩
        intro p hp e' he'p
        by_contra hnotlt
        have hpne : p ≠ [] := by intro hnil; subst hnil; simp at he'p
        let pfin : Finset E := p.toFinset
        have hpfin_ne : pfin.Nonempty := ⟨e', List.mem_toFinset.mpr he'p⟩
        let emax := pfin.max' hpfin_ne
        have hemax_p : emax ∈ p := List.mem_toFinset.mp (Finset.max'_mem pfin hpfin_ne)
        have hmax : ∀ x ∈ p, x ≤ emax := fun x hx => Finset.le_max' pfin x (List.mem_toFinset.mpr hx)
        have hle_max : e' ≤ emax := hmax e' he'p
        have he_ne_max : e ≠ emax := fun heq => henotT (heq ▸ walk_edges_mem G T hp.1 emax hemax_p)
        have he_lt_max : e < emax := lt_of_le_of_ne (le_trans (le_of_not_gt hnotlt) hle_max) he_ne_max
        exact henotR (h.2.2.2.2.2.2 e henotT p hp emax hemax_p hmax he_lt_max)
      · rintro ⟨henotT, hact⟩
        exact h.2.2.2.2.2.1 e henotT hact
    refine ⟨hact_iff, ?_⟩
    intro e
    simp only [Finset.mem_sdiff, isExternallyPassive]
    have h1 := hact_iff e
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at h1
    rw [← h1, not_not]
    exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩
  refine ⟨hpart1, hpart2, fun T hT => (hlock23 T hT).1, fun D hred hdeg => (hlock32 D hred hdeg).1,
    fun T hT => (hlock23 T hT).2, fun D hred hdeg => (hlock32 D hred hdeg).2, hpart5, ?_⟩
  intro T hT
  dsimp only
  have h := hinv3 T hT
  dsimp only at h
  have hTsub : T ⊆ alg3R G q T := h.2.1
  have hact_eq : Finset.univ.filter (fun e : E => isExternallyActive G T e) = Finset.univ \ alg3R G q T := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ((hpart5 T hT).1 e).symm
  have hsum_a : ∑ v ∈ Finset.univ.erase q, alg3Div G q d T v =
      ∑ v ∈ Finset.univ.erase q, (alg3Run G q T).2.2 v :=
    Finset.sum_congr rfl fun v hv => by simp [alg3Div, Function.update_of_ne (Finset.mem_erase.mp hv).1]
  have hcard1 : (alg3R G q T \ T).card + T.card = (alg3R G q T).card := Finset.card_sdiff_add_card_eq_card hTsub
  have hcard2 : (Finset.univ \ alg3R G q T).card + (alg3R G q T).card = Fintype.card E := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (alg3R G q T))
    simpa using this
  have hTcard := hT.2
  have hsum_eq : ∑ v ∈ Finset.univ.erase q, alg3Div G q d T v =
      ((Fintype.card E : ℤ) - (Fintype.card V : ℤ) + 1) -
      ((Finset.univ.filter fun e : E => isExternallyActive G T e).card : ℤ) := by
    rw [hsum_a, h.2.2.2.2.1, hact_eq]
    change ((alg3R G q T \ T).card : ℤ) = _
    omega
  refine ⟨hsum_eq, ?_⟩
  simp only [alg3Div, Function.update_self]
  rw [← hsum_a, hsum_eq]
  ring

lemma lapInt_eq_redLapInt_mulVec {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (q : V) (f : V → ℤ) (hfq : f q = 0) (u : {v : V // v ≠ q}) :
    lapInt G f u.1 = (redLapInt G q).mulVec (fun w : {v : V // v ≠ q} => f w.1) u := by
  have hcast : ((lapInt G f u.1 : ℤ) : ℚ) =
      (((redLapInt G q).mulVec (fun w : {v : V // v ≠ q} => f w.1) u : ℤ) : ℚ) := by
    rw [lapInt_cast_rat, ← lapMatRat_mulVec]
    simp only [Matrix.mulVec, dotProduct, redLapInt, lapMatRat, Matrix.of_apply, Int.cast_sum,
      Int.cast_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q), hfq, Int.cast_zero, mul_zero, zero_add]
    refine Finset.sum_bij (fun w hw => ⟨w, (Finset.mem_erase.mp hw).1⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro w _; exact ⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩
    · intro _ _; rfl
  exact_mod_cast hcast

theorem prove_claim_16 : claim_16 := by
  intro V E _ _ _ _ G q
  letI : LinearOrder E := LinearOrder.lift' (Fintype.equivFin E) (Fintype.equivFin E).injective
  have h12 := prove_claim_12 V E G q 0
  let eTreeRed : {T : Finset E // isSpanningTree G T} ≃ {D : V → ℤ // divDeg D = 0 ∧ isQReduced G q D} :=
    { toFun := fun T => ⟨alg3Div G q 0 T.1, (h12.2.1 T.1 T.2).2, (h12.2.1 T.1 T.2).1⟩
      invFun := fun D => ⟨alg2Tree G q D.1, h12.1 D.1 D.2.2 D.2.1⟩
      left_inv := fun T => Subtype.ext (h12.2.2.1 T.1 T.2)
      right_inv := fun D => Subtype.ext (h12.2.2.2.1 D.1 D.2.2 D.2.1) }
  have huniq : ∀ D : V → ℤ, ∃! D' : V → ℤ, linEquiv G D' D ∧ isQReduced G q D' :=
    prove_claim_10 V E G q
  have hred_deg : ∀ {D D' : V → ℤ}, linEquiv G D' D → divDeg D = 0 → divDeg D' = 0 := by
    intro D D' ⟨f, hf⟩ hD
    have hEq : D' = fun v => D v + lapInt G f v := funext fun v => by linarith [hf v]
    rw [hEq]
    simp only [divDeg, Finset.sum_add_distrib]
    change divDeg D + divDeg (lapInt G f) = 0
    rw [hD, sum_lapInt, add_zero]
  have hjac_eq_iff : ∀ D₁ D₂ : Div0Sub (V := V), jacMk G D₁ = jacMk G D₂ ↔ linEquiv G D₁.1 D₂.1 := by
    intro D₁ D₂
    unfold jacMk
    rw [Submodule.Quotient.eq]
    constructor
    · intro hmem
      rcases hmem with ⟨f, hf⟩
      refine ⟨f, fun v => ?_⟩
      have hv := congrFun hf v
      simpa [lapLinear] using hv.symm
    · rintro ⟨f, hf⟩
      refine ⟨f, funext fun v => ?_⟩
      simpa [lapLinear] using (hf v).symm
  have hred_surj : Function.Surjective (fun D : {D : V → ℤ // divDeg D = 0 ∧ isQReduced G q D} =>
      jacMk G ⟨D.1, D.2.1⟩) := by
    intro x
    obtain ⟨D, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨D', ⟨hEq, hred⟩, _⟩ := huniq D.1
    refine ⟨⟨D', hred_deg hEq D.2, hred⟩, ?_⟩
    exact (hjac_eq_iff _ _).mpr hEq
  have hred_inj : Function.Injective (fun D : {D : V → ℤ // divDeg D = 0 ∧ isQReduced G q D} =>
      jacMk G ⟨D.1, D.2.1⟩) := by
    intro D₁ D₂ heq
    have hlin := (hjac_eq_iff _ _).mp heq
    exact Subtype.ext (isQReduced_unique_of_eq G q D₁.2.2 D₂.2.2 hlin)
  let eRedJac : {D : V → ℤ // divDeg D = 0 ∧ isQReduced G q D} ≃ Jac G :=
    Equiv.ofBijective _ ⟨hred_inj, hred_surj⟩
  let eDiv0 : Div0Sub (V := V) ≃ₗ[ℤ] ({v : V // v ≠ q} → ℤ) :=
    { toFun := fun D u => D.1 u.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x =>
        ⟨fun v => if hv : v ≠ q then x ⟨v, hv⟩ else -∑ u : {w : V // w ≠ q}, x u, by
          show divDeg _ = 0
          simp only [divDeg]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q), dif_neg (not_not.mpr rfl)]
          have her : ∑ v ∈ Finset.univ.erase q,
              (if hv : v ≠ q then x ⟨v, hv⟩ else -∑ u : {w : V // w ≠ q}, x u) =
              ∑ u : {w : V // w ≠ q}, x u := by
            refine Finset.sum_bij (fun w hw => ⟨w, (Finset.mem_erase.mp hw).1⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro _ _ _ _ h; exact congrArg Subtype.val h
            · intro u _; exact ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩
            · intro w hw; simp [(Finset.mem_erase.mp hw).1]
          rw [her]; ring⟩
      left_inv := fun D => by
        apply Subtype.ext
        funext v
        by_cases hv : v = q
        · subst hv
          simp only [ne_eq, not_true_eq_false, ↓reduceDIte]
          have hD := D.2
          simp only [Div0Sub, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
            Set.mem_setOf_eq, divDeg] at hD
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at hD
          have her : ∑ u : {w : V // w ≠ v}, D.1 u.1 = ∑ w ∈ Finset.univ.erase v, D.1 w := by
            refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
            · intro u _; exact Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩
            · intro _ _ _ _ h; exact Subtype.ext h
            · intro w hw; exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩
            · intro _ _; rfl
          rw [her]; linarith
        · simp [hv]
      right_inv := fun x => by funext u; simp [u.2] }
  let N : Submodule ℤ ({v : V // v ≠ q} → ℤ) := LinearMap.range (Matrix.mulVecLin (redLapInt G q))
  have hmap_prin : (PrinSub G).map eDiv0.toLinearMap = N := by
    ext x
    simp only [Submodule.mem_map, PrinSub, Submodule.mem_comap, Submodule.coe_subtype,
      LinearMap.mem_range, N, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨D, ⟨f, hf⟩, rfl⟩
      refine ⟨fun u => f u.1 - f q, ?_⟩
      funext u
      let f' : V → ℤ := fun v => f v - f q
      have hlapf' : lapInt G f' = lapInt G f := by
        funext v; simp only [lapInt, f']
        refine Finset.sum_congr rfl fun e _ => ?_; split_ifs <;> ring
      have h1 := lapInt_eq_redLapInt_mulVec G q f' (by simp [f']) u
      rw [hlapf'] at h1
      have h2 := congrFun hf u.1
      simpa [eDiv0, lapLinear, f', ← h2] using h1.symm
    · rintro ⟨y, hy⟩
      let f : V → ℤ := fun v => if hv : v ≠ q then y ⟨v, hv⟩ else 0
      refine ⟨⟨lapInt G f, sum_lapInt G f⟩, ⟨f, rfl⟩, ?_⟩
      funext u
      have h1 := lapInt_eq_redLapInt_mulVec G q f (by simp [f]) u
      have hfy : (fun w : {v : V // v ≠ q} => f w.1) = y := by funext w; simp [f, w.2]
      rw [hfy, hy] at h1
      exact h1
  let eJacQuot : Jac G ≃ ({v : V // v ≠ q} → ℤ) ⧸ N :=
    (Submodule.Quotient.equiv (PrinSub G) N eDiv0 hmap_prin).toEquiv
  have hinj_int : Function.Injective (Matrix.mulVecLin (redLapInt G q)) := by
    intro x y hxy
    have hrat : (redLapRat G q).mulVec (fun u => (x u : ℚ)) =
        (redLapRat G q).mulVec (fun u => (y u : ℚ)) := by
      funext u
      have h1 := congrFun hxy u
      have h2 : (((redLapInt G q).mulVec x u : ℤ) : ℚ) = (((redLapInt G q).mulVec y u : ℤ) : ℚ) := by
        exact_mod_cast h1
      simpa [Matrix.mulVec, dotProduct, redLapRat, redLapInt, lapMatRat, Int.cast_sum, Int.cast_mul] using h2
    have heq := redLapRat_mulVec_injective G q hrat
    funext u
    exact_mod_cast congrFun heq u
  let bE : Module.Basis {v : V // v ≠ q} ℤ ({v : V // v ≠ q} → ℤ) := Pi.basisFun ℤ {v : V // v ≠ q}
  let eN : ({v : V // v ≠ q} → ℤ) ≃ₗ[ℤ] N :=
    LinearEquiv.ofInjective (Matrix.mulVecLin (redLapInt G q)) hinj_int
  let bN : Module.Basis {v : V // v ≠ q} ℤ N := bE.map eN
  have hcard_quot : Nat.card (({v : V // v ≠ q} → ℤ) ⧸ N) = (redLapInt G q).det.natAbs := by
    rw [← Submodule.natAbs_det_basis_change bE N bN]
    congr 1
    rw [Module.Basis.det_apply]
    have hmat : bE.toMatrix ((↑) ∘ bN) = redLapInt G q := by
      ext u v
      rw [Module.Basis.toMatrix_apply]
      simp only [bE, bN, eN, Function.comp_apply, Module.Basis.map_apply,
        Pi.basisFun_repr, Pi.basisFun_apply]
      change (redLapInt G q).mulVec (Pi.single v 1) u = redLapInt G q u v
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hmat]
  calc
    Fintype.card {T : Finset E // isSpanningTree G T}
        = Nat.card {T : Finset E // isSpanningTree G T} := (Nat.card_eq_fintype_card).symm
    _ = Nat.card (Jac G) := Nat.card_congr (eTreeRed.trans eRedJac)
    _ = Nat.card (({v : V // v ≠ q} → ℤ) ⧸ N) := Nat.card_congr eJacQuot
    _ = (redLapInt G q).det.natAbs := hcard_quot

def k4Src : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]

def k4Dst : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

def k4Graph : Multigraph (Fin 4) (Fin 6) where
  src := k4Src
  dst := k4Dst
  loopless := by decide
  nonempty := ⟨0⟩
  connected := by
    have h0 : ∀ v : Fin 4, Relation.ReflTransGen
        (fun x y => ∃ e : Fin 6, (k4Src e = x ∧ k4Dst e = y) ∨ (k4Src e = y ∧ k4Dst e = x)) 0 v := by
      intro v
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
      · exact Relation.ReflTransGen.single ⟨1, Or.inl ⟨rfl, rfl⟩⟩
      · exact Relation.ReflTransGen.single ⟨2, Or.inl ⟨rfl, rfl⟩⟩
    have hsymm : ∀ {x y : Fin 4}, Relation.ReflTransGen
        (fun a b => ∃ e : Fin 6, (k4Src e = a ∧ k4Dst e = b) ∨ (k4Src e = b ∧ k4Dst e = a)) x y →
        Relation.ReflTransGen
          (fun a b => ∃ e : Fin 6, (k4Src e = a ∧ k4Dst e = b) ∨ (k4Src e = b ∧ k4Dst e = a)) y x := by
      intro x y h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        refine Relation.ReflTransGen.head ?_ ih
        rcases hstep with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact ⟨e, Or.inr ⟨h1, h2⟩⟩
        · exact ⟨e, Or.inl ⟨h1, h2⟩⟩
    intro u v
    exact (hsymm (h0 u)).trans (h0 v)

theorem refute_claim_17 : ¬ claim_17 := by
  intro h
  let n : Fin 2 → ℕ := ![4, 4]
  let g0 : Div0Sub (V := Fin 4) :=
    ⟨fun v => if v = 1 then 1 else if v = 0 then -1 else 0, by
      show divDeg _ = 0; decide⟩
  let g1 : Div0Sub (V := Fin 4) :=
    ⟨fun v => if v = 2 then 1 else if v = 0 then -1 else 0, by
      show divDeg _ = 0; decide⟩
  let g : Fin 2 → Div0Sub (V := Fin 4) := ![g0, g1]
  have hlap_k4 : ∀ (f : Fin 4 → ℤ),
      lapInt k4Graph f 1 = 3 * f 1 - f 0 - f 2 - f 3 ∧
      lapInt k4Graph f 2 = 3 * f 2 - f 0 - f 1 - f 3 ∧
      lapInt k4Graph f 3 = 3 * f 3 - f 0 - f 1 - f 2 := by
    intro f
    simp [lapInt, Fin.sum_univ_six, k4Graph, k4Src, k4Dst]
    refine ⟨by ring, by ring, by ring⟩
  let phi : Div0Sub (V := Fin 4) →+ (ZMod 4 × ZMod 4) :=
    { toFun := fun D => (((D.1 1 - D.1 3 : ℤ) : ZMod 4), ((D.1 2 - D.1 3 : ℤ) : ZMod 4))
      map_zero' := by simp
      map_add' := fun x y => by ext <;> simp <;> ring }
  have hphi_prin : ∀ D ∈ PrinSub k4Graph, phi D = 0 := by
    intro D hD
    rcases hD with ⟨f, hf⟩
    have hf1 := congrFun hf 1
    have hf2 := congrFun hf 2
    have hf3 := congrFun hf 3
    have hlk := hlap_k4 f
    have h1 : D.1 1 - D.1 3 = 4 * (f 1 - f 3) := by
      have : lapInt k4Graph f 1 = D.1 1 := hf1
      have : lapInt k4Graph f 3 = D.1 3 := hf3
      linarith [hlk.1, hlk.2.2]
    have h2 : D.1 2 - D.1 3 = 4 * (f 2 - f 3) := by
      have : lapInt k4Graph f 2 = D.1 2 := hf2
      have : lapInt k4Graph f 3 = D.1 3 := hf3
      linarith [hlk.2.1, hlk.2.2]
    ext
    · change ((D.1 1 - D.1 3 : ℤ) : ZMod 4) = 0
      rw [h1, Int.cast_mul, show ((4 : ℤ) : ZMod 4) = 0 by decide, zero_mul]
    · change ((D.1 2 - D.1 3 : ℤ) : ZMod 4) = 0
      rw [h2, Int.cast_mul, show ((4 : ℤ) : ZMod 4) = 0 by decide, zero_mul]
  let Phi : Jac k4Graph →+ (ZMod 4 × ZMod 4) :=
    QuotientAddGroup.lift (PrinSub k4Graph).toAddSubgroup phi hphi_prin
  have hPhi_g0 : Phi (jacMk k4Graph g0) = (1, 0) := by
    change phi g0 = (1, 0)
    simp [phi, g0]
  have hPhi_g1 : Phi (jacMk k4Graph g1) = (0, 1) := by
    change phi g1 = (0, 1)
    simp [phi, g1]
  have hPhi_sum : ∀ a : (i : Fin 2) → Fin (n i),
      Phi (∑ i : Fin 2, ((a i : ℕ) : ℤ) • jacMk k4Graph (g i)) =
        (((a 0 : ℕ) : ZMod 4), ((a 1 : ℕ) : ZMod 4)) := by
    intro a
    rw [Fin.sum_univ_two, map_add, map_zsmul, map_zsmul]
    change (((a 0 : ℕ) : ℤ) • Phi (jacMk k4Graph g0)) + (((a 1 : ℕ) : ℤ) • Phi (jacMk k4Graph g1)) = _
    rw [hPhi_g0, hPhi_g1]
    ext <;> simp
  have hiso : Function.Bijective (fun a : (i : Fin 2) → Fin (n i) =>
      ∑ i : Fin 2, ((a i : ℕ) : ℤ) • jacMk k4Graph (g i)) := by
    constructor
    · intro a₁ a₂ heq
      have h1 := congrArg Phi heq
      rw [hPhi_sum a₁, hPhi_sum a₂] at h1
      have h0 : ((a₁ 0 : ℕ) : ZMod 4) = ((a₂ 0 : ℕ) : ZMod 4) := congrArg Prod.fst h1
      have h2 : ((a₁ 1 : ℕ) : ZMod 4) = ((a₂ 1 : ℕ) : ZMod 4) := congrArg Prod.snd h1
      have hm0 : (a₁ 0 : ℕ) % 4 = (a₂ 0 : ℕ) % 4 := by
        simpa [ZMod.natCast_eq_natCast_iff'] using h0
      have hm1 : (a₁ 1 : ℕ) % 4 = (a₂ 1 : ℕ) % 4 := by
        simpa [ZMod.natCast_eq_natCast_iff'] using h2
      funext i
      fin_cases i
      · apply Fin.ext
        have ha1 : (a₁ 0 : ℕ) < 4 := (a₁ 0).isLt
        have ha2 : (a₂ 0 : ℕ) < 4 := (a₂ 0).isLt
        rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hm0
        exact hm0
      · apply Fin.ext
        have ha1 : (a₁ 1 : ℕ) < 4 := (a₁ 1).isLt
        have ha2 : (a₂ 1 : ℕ) < 4 := (a₂ 1).isLt
        rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hm1
        exact hm1
    · intro x
      obtain ⟨D, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      let r0 : ℕ := ((D.1 1 - D.1 3) % 4).toNat
      let r1 : ℕ := ((D.1 2 - D.1 3) % 4).toNat
      have hr0_lt : r0 < 4 := by
        dsimp [r0]
        have h1 : 0 ≤ (D.1 1 - D.1 3) % 4 := Int.emod_nonneg _ (by norm_num)
        have h2 : (D.1 1 - D.1 3) % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
        omega
      have hr1_lt : r1 < 4 := by
        dsimp [r1]
        have h1 : 0 ≤ (D.1 2 - D.1 3) % 4 := Int.emod_nonneg _ (by norm_num)
        have h2 : (D.1 2 - D.1 3) % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
        omega
      let a : (i : Fin 2) → Fin (n i) := fun i =>
        match i with
        | ⟨0, _⟩ => ⟨r0, hr0_lt⟩
        | ⟨1, _⟩ => ⟨r1, hr1_lt⟩
      refine ⟨a, ?_⟩
      dsimp only
      rw [Fin.sum_univ_two]
      change jacMk k4Graph ((r0 : ℤ) • g0 + (r1 : ℤ) • g1) = jacMk k4Graph D
      rw [jacMk, jacMk, Submodule.Quotient.eq]
      change ((r0 : ℤ) • g0 + (r1 : ℤ) • g1 - D) ∈ PrinSub k4Graph
      let u : ℤ := ((r0 : ℤ) - (D.1 1 - D.1 3)) / 4
      let v : ℤ := ((r1 : ℤ) - (D.1 2 - D.1 3)) / 4
      have hu : 4 * u = (r0 : ℤ) - (D.1 1 - D.1 3) := by
        dsimp [u, r0]
        have h1 : 0 ≤ (D.1 1 - D.1 3) % 4 := Int.emod_nonneg _ (by norm_num)
        have hto : (((D.1 1 - D.1 3) % 4).toNat : ℤ) = (D.1 1 - D.1 3) % 4 := Int.toNat_of_nonneg h1
        rw [hto]
        have hdiv := Int.emod_add_mul_ediv (D.1 1 - D.1 3) 4
        omega
      have hv : 4 * v = (r1 : ℤ) - (D.1 2 - D.1 3) := by
        dsimp [v, r1]
        have h1 : 0 ≤ (D.1 2 - D.1 3) % 4 := Int.emod_nonneg _ (by norm_num)
        have hto : (((D.1 2 - D.1 3) % 4).toNat : ℤ) = (D.1 2 - D.1 3) % 4 := Int.toNat_of_nonneg h1
        rw [hto]
        have hdiv := Int.emod_add_mul_ediv (D.1 2 - D.1 3) 4
        omega
      let w : ℤ := -D.1 3 + u + v
      let f : Fin 4 → ℤ := ![0, u + w, v + w, w]
      refine ⟨f, ?_⟩
      have hlk := hlap_k4 f
      have hDsum : D.1 0 + D.1 1 + D.1 2 + D.1 3 = 0 := by
        have hD := D.2
        simp only [Div0Sub, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
          Set.mem_setOf_eq, divDeg, Fin.sum_univ_four] at hD
        linarith
      funext x
      have hf_vals : f 0 = 0 ∧ f 1 = u + w ∧ f 2 = v + w ∧ f 3 = w := ⟨rfl, rfl, rfl, rfl⟩
      fin_cases x
      · have hsum0 := sum_lapInt k4Graph f
        simp only [divDeg, Fin.sum_univ_four] at hsum0
        change lapInt k4Graph f 0 = (r0 : ℤ) * g0.1 0 + (r1 : ℤ) * g1.1 0 - D.1 0
        have hg00 : g0.1 0 = -1 := rfl
        have hg10 : g1.1 0 = -1 := rfl
        rw [hg00, hg10]
        linarith [hlk.1, hlk.2.1, hlk.2.2, hf_vals.1, hf_vals.2.1, hf_vals.2.2.1, hf_vals.2.2.2]
      · change lapInt k4Graph f 1 = (r0 : ℤ) * g0.1 1 + (r1 : ℤ) * g1.1 1 - D.1 1
        have hg01 : g0.1 1 = 1 := rfl
        have hg11 : g1.1 1 = 0 := rfl
        rw [hg01, hg11]
        linarith [hlk.1, hf_vals.1, hf_vals.2.1, hf_vals.2.2.1, hf_vals.2.2.2]
      · change lapInt k4Graph f 2 = (r0 : ℤ) * g0.1 2 + (r1 : ℤ) * g1.1 2 - D.1 2
        have hg02 : g0.1 2 = 0 := rfl
        have hg12 : g1.1 2 = 1 := rfl
        rw [hg02, hg12]
        linarith [hlk.2.1, hf_vals.1, hf_vals.2.1, hf_vals.2.2.1, hf_vals.2.2.2]
      · change lapInt k4Graph f 3 = (r0 : ℤ) * g0.1 3 + (r1 : ℤ) * g1.1 3 - D.1 3
        have hg03 : g0.1 3 = 0 := rfl
        have hg13 : g1.1 3 = 0 := rfl
        rw [hg03, hg13]
        linarith [hlk.2.2, hf_vals.1, hf_vals.2.1, hf_vals.2.2.1, hf_vals.2.2.2]
  have h10 := prove_claim_10 (Fin 4) (Fin 6) k4Graph 0
  have h12 := prove_claim_12 (Fin 4) (Fin 6) k4Graph 0 0
  have huq_spec : ∀ D : Fin 4 → ℤ,
      linEquiv k4Graph (uniqueQReduced k4Graph 0 D) D ∧
      isQReduced k4Graph 0 (uniqueQReduced k4Graph 0 D) := by
    intro D
    have hex : ∃ D', linEquiv k4Graph D' D ∧ isQReduced k4Graph 0 D' := by
      obtain ⟨D', h1, _⟩ := h10 D; exact ⟨D', h1⟩
    simp only [uniqueQReduced, dif_pos hex]
    exact Classical.choose_spec hex
  have hdeg_lin : ∀ {D₁ D₂ : Fin 4 → ℤ}, linEquiv k4Graph D₁ D₂ → divDeg D₂ = 0 → divDeg D₁ = 0 := by
    intro D₁ D₂ ⟨f, hf⟩ h2
    have hEq : D₁ = fun v => D₂ v + lapInt k4Graph f v := funext fun v => by linarith [hf v]
    rw [hEq]; simp only [divDeg, Finset.sum_add_distrib]
    change divDeg D₂ + divDeg (lapInt k4Graph f) = 0
    rw [h2, sum_lapInt, add_zero]
  let D0red := uniqueQReduced k4Graph 0 g0.1
  have hD0_tree : isSpanningTree k4Graph (alg2Tree k4Graph 0 D0red) :=
    h12.1 D0red (huq_spec g0.1).2 (hdeg_lin (huq_spec g0.1).1 g0.2)
  let T₀ : {T : Finset (Fin 6) // isSpanningTree k4Graph T} := ⟨alg2Tree k4Graph 0 D0red, hD0_tree⟩
  have hspec := h (Fin 4) (Fin 6) k4Graph 0 2 n
    (fun i => by fin_cases i <;> decide)
    (fun i hi => by fin_cases i <;> simp [n] at hi ⊢)
    g hiso (by omega) T₀
  have hfilt_empty : (Finset.univ.filter fun a : (i : Fin 2) → Fin (n i) =>
      alg2Tree k4Graph 0 (uniqueQReduced k4Graph 0
        (fun v => ∑ i : Fin 2, ((a i : ℕ) : ℤ) * (g ⟨2 - 1, by omega⟩).1 v)) = T₀.1) = ∅ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro heq
    let Da : Fin 4 → ℤ := fun v => ∑ i : Fin 2, ((a i : ℕ) : ℤ) * (g ⟨2 - 1, by omega⟩).1 v
    have hDa_deg : divDeg Da = 0 := by
      simp only [Da, divDeg]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      rw [← Finset.mul_sum]
      change ((a i : ℕ) : ℤ) * divDeg g1.1 = 0
      rw [show divDeg g1.1 = 0 from g1.2, mul_zero]
    have hDared_eq : uniqueQReduced k4Graph 0 Da = D0red := by
      have h1 := h12.2.2.2.1 (uniqueQReduced k4Graph 0 Da) (huq_spec Da).2
        (hdeg_lin (huq_spec Da).1 hDa_deg)
      have h2 := h12.2.2.2.1 D0red (huq_spec g0.1).2 (hdeg_lin (huq_spec g0.1).1 g0.2)
      rw [← h1, ← h2]
      exact congrArg (alg3Div k4Graph 0 0) heq
    have hlin : linEquiv k4Graph Da g0.1 :=
      linEquiv_trans k4Graph (linEquiv_symm k4Graph (huq_spec Da).1)
        (hDared_eq ▸ (huq_spec g0.1).1)
    have hjac_eq : jacMk k4Graph ⟨Da, hDa_deg⟩ = jacMk k4Graph g0 := by
      rw [jacMk, jacMk, Submodule.Quotient.eq]
      rcases hlin with ⟨f, hf⟩
      refine ⟨f, funext fun v => ?_⟩
      change lapInt k4Graph f v = Da v - g0.1 v
      exact (hf v).symm
    have hDa_smul : (⟨Da, hDa_deg⟩ : Div0Sub (V := Fin 4)) =
        (((a 0 : ℕ) : ℤ) + ((a 1 : ℕ) : ℤ)) • g1 := by
      apply Subtype.ext; funext v
      have hg1 : g ⟨2 - 1, by omega⟩ = g1 := rfl
      simp only [Da, hg1, Fin.sum_univ_two]
      change ((a 0 : ℕ) : ℤ) * g1.1 v + ((a 1 : ℕ) : ℤ) * g1.1 v =
        (((a 0 : ℕ) : ℤ) + ((a 1 : ℕ) : ℤ)) * g1.1 v
      ring
    have hPhi_eq := congrArg Phi hjac_eq
    rw [hDa_smul, show jacMk k4Graph ((((a 0 : ℕ) : ℤ) + ((a 1 : ℕ) : ℤ)) • g1) =
        (((a 0 : ℕ) : ℤ) + ((a 1 : ℕ) : ℤ)) • jacMk k4Graph g1 from rfl,
      map_zsmul, hPhi_g1, hPhi_g0] at hPhi_eq
    have hfst := congrArg Prod.fst hPhi_eq
    simp only [Prod.smul_fst, smul_zero] at hfst
    exact absurd hfst (by decide)
  rw [hfilt_empty, Finset.card_empty, Nat.cast_zero, zero_div] at hspec
  have hcard_pos : (0 : ℚ) < (Fintype.card {T : Finset (Fin 6) // isSpanningTree k4Graph T} : ℚ) := by
    have h1 : 0 < Fintype.card {T : Finset (Fin 6) // isSpanningTree k4Graph T} :=
      Fintype.card_pos_iff.mpr ⟨T₀⟩
    exact_mod_cast h1
  have hrhs_pos : (0 : ℚ) < 1 / (Fintype.card {T : Finset (Fin 6) // isSpanningTree k4Graph T} : ℚ) :=
    div_pos one_pos hcard_pos
  linarith

end Audit.A3560
