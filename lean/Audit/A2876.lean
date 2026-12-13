import Mathlib

set_option autoImplicit false

namespace Audit.A2876

open scoped BigOperators ENNReal

abbrev ProjectionChain {n : ℕ} (X : Type) (A : Fin n → Type)
    (f : ∀ i, X → A i) :=
  {v : Fin (n+1) → X // ∀ i : Fin n, f i (v i.castSucc) = f i (v i.succ)}

noncomputable def chainCount {n : ℕ} (X : Type) (A : Fin n → Type)
    (f : ∀ i, X → A i) : ℕ :=
  Nat.card (ProjectionChain X A f)

/-- Predecessor on `Fin (n+1)` used to state the printed quantifier range `0 ≤ i ≤ n`
of (7).  There is no `x_{-1}` in the printed tuple, so `predIndex 0 = 0`; for
`i ≥ 1`, `predIndex i = i - 1`. -/
def predIndex {n : ℕ} (i : Fin (n+1)) : Fin (n+1) :=
  if _ : i.val = 0 then 0 else ⟨i.val - 1, by omega⟩

theorem predIndex_zero {n : ℕ} : predIndex (0 : Fin (n+1)) = 0 := by
  simp [predIndex]

theorem predIndex_succ {n : ℕ} (i : Fin n) :
    predIndex (i.succ : Fin (n+1)) = i.castSucc := by
  ext
  simp [predIndex]

/-- The chain set of (7) with its printed quantifier range.  The paper defines
`f_i` only for `1 ≤ i ≤ n` but writes the condition for `0 ≤ i ≤ n`; here the
family is indexed by `Fin (n+1)` (so `f_0` is present) and the condition is
stated for every `i : Fin (n+1)`.  At `i = 0` the printed `x_{i-1}` has no
coordinate, so `predIndex` reads it as `x_0`: the `i = 0` instance is the
tautology `f_0 x_0 = f_0 x_0` and adds no constraint. -/
abbrev PrintedProjectionChain {n : ℕ} (X : Type) (A : Fin (n+1) → Type)
    (f : ∀ i, X → A i) :=
  {v : Fin (n+1) → X // ∀ i : Fin (n+1), f i (v (predIndex i)) = f i (v i)}

noncomputable def printedChainCount {n : ℕ} (X : Type) (A : Fin (n+1) → Type)
    (f : ∀ i, X → A i) : ℕ :=
  Nat.card (PrintedProjectionChain X A f)

/-- The printed chain of (7) is the adjacent chain `1 ≤ i ≤ n` together with the
vacuous `i = 0` instance. -/
def printedChainEquiv {n : ℕ} {X : Type} {A : Fin (n+1) → Type}
    (f : ∀ i, X → A i) :
    PrintedProjectionChain X A f ≃
      ProjectionChain X (fun i : Fin n => A i.succ) (fun i => f i.succ) where
  toFun v := ⟨v.val, by
    intro i
    have h := v.property i.succ
    rwa [predIndex_succ] at h⟩
  invFun v := ⟨v.val, by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [predIndex]
    · simpa [predIndex_succ] using v.property j⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem printedChainCount_eq {n : ℕ} {X : Type} {A : Fin (n+1) → Type}
    (f : ∀ i, X → A i) :
    printedChainCount X A f =
      chainCount X (fun i : Fin n => A i.succ) (fun i => f i.succ) :=
  Nat.card_congr (printedChainEquiv f)

def claim_1 : Prop :=
  ∀ (n : ℕ) (X : Type) (A : Fin (n+1) → Type) [Finite X] [∀ i, Finite (A i)]
    (f : ∀ i, X → A i), (∀ i, 0 < Nat.card (A i)) →
    ∀ M : ℕ, 0 < M →
      (printedChainCount X A f : ℚ)^M ≤
        ((1 : ℚ)/2)^n * (((Nat.card X : ℚ)^(n+1)) /
          (∏ i : Fin n, (Nat.card (A i.succ) : ℚ)))^M

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  let A : Fin 2 → Type := fun _ => Unit
  let f : ∀ i, Unit → A i := fun _ _ => ()
  have hcount : printedChainCount Unit A f = 1 := by
    let e : PrintedProjectionChain Unit A f ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨fun _ => (), by intro i; simp [f]⟩
        left_inv := fun x => Subtype.ext (funext fun i => Subsingleton.elim _ _)
        right_inv := fun x => Subsingleton.elim _ _ }
    exact (Nat.card_congr e).trans (by simp)
  have hM (M : ℕ) (hpos : 0 < M) :=
    h 1 Unit A f (by intro i; simp [A]) M hpos
  have bad := hM 20 (by decide)
  norm_num [hcount, A] at bad

def projectionHypotheses {Z : Type} [AddCommGroup Z] [DecidableEq Z]
    (A B : Finset Z) (G : Finset (Z × Z)) (N : ℕ) : Prop :=
  0 < N ∧ G ⊆ A.product B ∧ A.card ≤ N ∧ B.card ≤ N ∧
    (G.image fun ab => ab.1+ab.2).card ≤ N ∧
    Set.InjOn (fun ab : Z × Z => ab.1-ab.2) (G : Set (Z × Z))

abbrev ProjectionFork {Z : Type} (G : Finset (Z × Z)) :=
  {v : Z × Z × Z // (v.1,v.2.1) ∈ G ∧ (v.1,v.2.2) ∈ G}

def KatzTaoPath {Z : Type} [AddCommGroup Z] {G : Finset (Z × Z)}
    (v₀ v₁ v₂ v₃ : ProjectionFork G) : Prop :=
  v₀.val.1+v₀.val.2.1 = v₁.val.1+v₁.val.2.1 ∧
  v₀.val.1+v₀.val.2.2 = v₁.val.1+v₁.val.2.2 ∧
  v₁.val.2 = v₂.val.2 ∧
  v₂.val.1+v₂.val.2.1 = v₃.val.1+v₃.val.2.1 ∧
  v₂.val.2.2 = v₃.val.2.2

def claim_2 : Prop :=
  ∀ (Z : Type) [AddCommGroup Z] [DecidableEq Z] (A B : Finset Z)
    (G : Finset (Z × Z)) (N : ℕ), projectionHypotheses A B G N →
    ∀ v₀ v₁ v₂ v₃ : ProjectionFork G, KatzTaoPath v₀ v₁ v₂ v₃ →
      v₀.val.1+v₀.val.2.1 = v₁.val.1+v₁.val.2.1 ∧
      v₀.val.1+v₀.val.2.2 = v₁.val.1+v₁.val.2.2 ∧
      v₁.val.2.1 = v₂.val.2.1 ∧ v₂.val.2.1 = v₂.val.2.2

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  let A : Finset ℤ := {0}
  let B : Finset ℤ := {0,1}
  let G := A.product B
  have hy : projectionHypotheses A B G 2 := by
    change 0 < 2 ∧ G ⊆ A.product B ∧ A.card ≤ 2 ∧ B.card ≤ 2 ∧
      (G.image fun ab => ab.1+ab.2).card ≤ 2 ∧ _
    refine ⟨by decide, fun _ hz => hz,by decide,by decide,by decide,?_⟩
    intro x hx y hy eq
    have hx₀ : x.1 = 0 := by simpa [G,A,B] using (Finset.mem_product.mp hx).1
    have hy₀ : y.1 = 0 := by simpa [G,A,B] using (Finset.mem_product.mp hy).1
    apply Prod.ext (hx₀.trans hy₀.symm)
    dsimp at eq
    omega
  let v : ProjectionFork G := ⟨(0,0,1),by decide⟩
  have hp : KatzTaoPath v v v v := ⟨rfl,rfl,rfl,rfl,rfl⟩
  have he := (h ℤ A B G 2 hy v v v v hp).2.2.2
  change (0 : ℤ) = 1 at he
  omega

abbrev EqualFiberPairs {X T : Type} (f : X → T) :=
  {p : X × X // f p.1 = f p.2}

def equalFiberPairsEquiv {X T : Type} (f : X → T) :
    EqualFiberPairs f ≃ Σ a : T, {x : X // f x = a} × {x : X // f x = a} where
  toFun p := ⟨f p.val.1, ⟨p.val.1,rfl⟩, ⟨p.val.2,p.property.symm⟩⟩
  invFun p := ⟨(p.2.1.val,p.2.2.val), p.2.1.property.trans p.2.2.property.symm⟩
  left_inv p := by cases p; rfl
  right_inv p := by
    rcases p with ⟨a,⟨x,hx⟩,⟨y,hy⟩⟩
    cases hx
    rfl

theorem card_equalFiberPairs_lower {X T : Type} [Finite X] [Finite T] (f : X → T) :
    (Nat.card X)^2 ≤ Nat.card T * Nat.card (EqualFiberPairs f) := by
  classical
  let := Fintype.ofFinite T
  let m (a : T) := Nat.card {x : X // f x = a}
  have total : Nat.card X = ∑ a, m a := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  have pairs : Nat.card (EqualFiberPairs f) = ∑ a, m a ^ 2 := by
    rw [Nat.card_congr (equalFiberPairsEquiv f), Nat.card_sigma]
    simp [m, Nat.card_prod, pow_two]
  rw [total,pairs,Nat.card_eq_fintype_card]
  simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := m))

def forkEquivFiberPairs {Z : Type} (G : Finset (Z × Z)) :
    ProjectionFork G ≃ EqualFiberPairs (fun x : G => x.val.1) where
  toFun v := ⟨(⟨(v.val.1,v.val.2.1),v.property.1⟩,
    ⟨(v.val.1,v.val.2.2),v.property.2⟩),rfl⟩
  invFun p := ⟨(p.val.1.val.1,p.val.1.val.2,p.val.2.val.2),
    p.val.1.property, by
      change (p.val.1.val.1,p.val.2.val.2) ∈ G
      have eq : p.val.1.val.1 = p.val.2.val.1 := p.property
      rw [eq]
      exact p.val.2.property⟩
  left_inv v := by cases v; rfl
  right_inv p := by
    rcases p with ⟨⟨⟨⟨a,b⟩,hab⟩,⟨⟨a',b'⟩,hab'⟩⟩,h⟩
    change a = a' at h
    subst a'
    rfl

theorem finset_nat_card {T : Type} (s : Finset T) : Nat.card s = s.card := by
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]

theorem fork_count_lower {Z : Type} [DecidableEq Z] {A B : Finset Z}
    {G : Finset (Z × Z)} (sub : G ⊆ A.product B) :
    G.card^2 ≤ A.card * Nat.card (ProjectionFork G) := by
  let f (a : G) : A := ⟨a.val.1,(Finset.mem_product.mp (sub a.property)).1⟩
  have h := card_equalFiberPairs_lower f
  have same : EqualFiberPairs f ≃ EqualFiberPairs (fun x : G => x.val.1) :=
    Equiv.subtypeEquivRight fun p =>
      ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  simpa only [finset_nat_card, ← Nat.card_congr (forkEquivFiberPairs G),
    Nat.card_congr same] using h

def forkFirst {Z : Type} {G : Finset (Z × Z)} (v : ProjectionFork G) : Z := v.val.1
def forkSecond {Z : Type} {G : Finset (Z × Z)} (v : ProjectionFork G) : Z := v.val.2.1
def forkThird {Z : Type} {G : Finset (Z × Z)} (v : ProjectionFork G) : Z := v.val.2.2

theorem fork_ext {Z : Type} {G : Finset (Z × Z)} {u v : ProjectionFork G}
    (a : forkFirst u = forkFirst v) (b : forkSecond u = forkSecond v)
    (c : forkThird u = forkThird v) : u = v :=
  Subtype.ext (Prod.ext a (Prod.ext b c))

def doubledProjection {Z : Type} [AddCommGroup Z] {G : Finset (Z × Z)}
    (v : ProjectionFork G) : Z :=
  forkFirst v + 2 • forkSecond v

abbrev FourthFiberPairs {Z : Type} [AddCommGroup Z] (G : Finset (Z × Z)) :=
  EqualFiberPairs (fun v : ProjectionFork G => (doubledProjection v,forkThird v))

def fourthFiberEncode {Z : Type} [AddCommGroup Z] {G : Finset (Z × Z)}
    (v : FourthFiberPairs G) : Z × Z × Z :=
  let u := v.val.1
  (forkFirst u + forkSecond u, forkFirst u + forkThird u, forkSecond v.val.2)

theorem fourthFiberEncode_injective {Z : Type} [AddCommGroup Z] {G : Finset (Z × Z)}
    (hinj : Set.InjOn (fun ab : Z × Z => ab.1-ab.2) (G : Set (Z × Z))) :
    Function.Injective (fourthFiberEncode (G := G)) := by
  intro x y h
  have hs₁ := congrArg Prod.fst h
  have hs₂ := congrArg (fun q : Z × Z × Z => q.2.1) h
  have hb₁ := congrArg (fun q : Z × Z × Z => q.2.2) h
  change forkFirst x.val.1 + forkSecond x.val.1 = forkFirst y.val.1 + forkSecond y.val.1 at hs₁
  change forkFirst x.val.1 + forkThird x.val.1 = forkFirst y.val.1 + forkThird y.val.1 at hs₂
  change forkSecond x.val.2 = forkSecond y.val.2 at hb₁
  have hdiff (t : FourthFiberPairs G) :
      forkFirst t.val.2 - forkThird t.val.2 =
        2 • (forkFirst t.val.1 + forkSecond t.val.1) -
        2 • forkSecond t.val.2 - (forkFirst t.val.1 + forkThird t.val.1) := by
    have hd := congrArg Prod.fst t.property
    have hc := congrArg Prod.snd t.property
    change doubledProjection t.val.1 = doubledProjection t.val.2 at hd
    change forkThird t.val.1 = forkThird t.val.2 at hc
    unfold doubledProjection at hd
    calc
      _ = (forkFirst t.val.2 + 2 • forkSecond t.val.2) -
          2 • forkSecond t.val.2 - forkThird t.val.1 := by rw [hc]; abel
      _ = _ := by rw [← hd]; abel
  have he : (forkFirst x.val.2, forkThird x.val.2) =
      (forkFirst y.val.2, forkThird y.val.2) := by
    apply hinj x.val.2.property.2 y.val.2.property.2
    change forkFirst x.val.2 - forkThird x.val.2 = forkFirst y.val.2 - forkThird y.val.2
    rw [hdiff x, hdiff y, hs₁, hs₂, hb₁]
  have hright : x.val.2 = y.val.2 := by
    have aeq := congrArg (fun p : Z × Z => p.1) he
    have ceq := congrArg (fun p : Z × Z => p.2) he
    exact fork_ext aeq hb₁ ceq
  have hd : doubledProjection x.val.1 = doubledProjection y.val.1 := by
    calc
      _ = doubledProjection x.val.2 := congrArg Prod.fst x.property
      _ = doubledProjection y.val.2 := congrArg doubledProjection hright
      _ = _ := (congrArg Prod.fst y.property).symm
  have hv (v : ProjectionFork G) :
      forkSecond v = doubledProjection v - (forkFirst v + forkSecond v) := by
    unfold doubledProjection
    abel
  have hb₀ : forkSecond x.val.1 = forkSecond y.val.1 := by
    rw [hv x.val.1, hv y.val.1, hd, hs₁]
  have ha₀ : forkFirst x.val.1 = forkFirst y.val.1 := by
    rw [hb₀] at hs₁
    exact add_right_cancel hs₁
  have hc₀ : forkThird x.val.1 = forkThird y.val.1 := by
    rw [ha₀] at hs₂
    exact add_left_cancel hs₂
  exact Subtype.ext (Prod.ext (fork_ext ha₀ hb₀ hc₀) hright)

theorem Finite_projectionFork {Z : Type} (G : Finset (Z × Z)) :
    Finite (ProjectionFork G) :=
  Finite.of_equiv _ (forkEquivFiberPairs G).symm

theorem fourthPairs_card_lower {Z : Type} [AddCommGroup Z] [DecidableEq Z]
    {A B : Finset Z} {G : Finset (Z × Z)} (sub : G ⊆ A.product B) :
    (Nat.card (ProjectionFork G))^2 ≤
      ((G.image fun ab => ab.1 + 2 • ab.2).card * B.card) * Nat.card (FourthFiberPairs G) := by
  classical
  let := Finite_projectionFork G
  let D := G.image fun ab => ab.1 + 2 • ab.2
  let F (v : ProjectionFork G) : D × B :=
    (⟨doubledProjection v, Finset.mem_image.mpr
      ⟨(v.val.1,v.val.2.1),v.property.1,rfl⟩⟩,
      ⟨forkThird v,(Finset.mem_product.mp (sub v.property.2)).2⟩)
  have same : EqualFiberPairs F ≃ FourthFiberPairs G :=
    Equiv.subtypeEquivRight fun p =>
      ⟨fun h => Prod.ext (congrArg (fun z : D × B => z.1.val) h)
        (congrArg (fun z : D × B => z.2.val) h),
      fun h => by
        have ha := congrArg (fun z : Z × Z => z.1) h
        have hb := congrArg (fun z : Z × Z => z.2) h
        exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)⟩
  simpa only [Nat.card_prod, finset_nat_card,Nat.card_congr same] using card_equalFiberPairs_lower F

theorem fourthPairs_card_upper {Z : Type} [AddCommGroup Z] [DecidableEq Z]
    {A B : Finset Z} {G : Finset (Z × Z)} (sub : G ⊆ A.product B)
    (hinj : Set.InjOn (fun ab : Z × Z => ab.1-ab.2) (G : Set (Z × Z))) :
    Nat.card (FourthFiberPairs G) ≤ (G.image fun ab => ab.1+ab.2).card^2 * B.card := by
  let C := G.image fun ab => ab.1+ab.2
  let encode (v : FourthFiberPairs G) : C × C × B := (
    ⟨_, Finset.mem_image.mpr ⟨(v.val.1.val.1,v.val.1.val.2.1), v.val.1.property.1,rfl⟩⟩,
    ⟨_, Finset.mem_image.mpr ⟨(v.val.1.val.1,v.val.1.val.2.2), v.val.1.property.2,rfl⟩⟩,
    ⟨_, (Finset.mem_product.mp (sub v.val.2.property.1)).2⟩)
  have i : Function.Injective encode := by
    intro x y h
    apply fourthFiberEncode_injective hinj
    exact congrArg (fun (z : C × C × B) => (z.1.val,z.2.1.val,z.2.2.val)) h
  have hh := Nat.card_le_card_of_injective encode i
  simpa only [Nat.card_prod, finset_nat_card, pow_two, C, mul_assoc] using hh

theorem difference_representatives {Z : Type} [AddCommGroup Z] [DecidableEq Z]
    (G : Finset (Z × Z)) :
    ∃ H ⊆ G, Set.InjOn (fun ab : Z × Z => ab.1-ab.2) (H : Set (Z × Z)) ∧
      H.card = (G.image fun ab => ab.1-ab.2).card := by
  classical
  let d (ab : Z × Z) : Z := ab.1-ab.2
  let S := G.image d
  have ex : ∀ b : S, ∃ a : Z × Z, a ∈ G ∧ d a = b.val := fun b =>
    Finset.mem_image.mp b.property
  choose p hp hdp using ex
  have pinj : Function.Injective p := by
    intro x y eq
    apply Subtype.ext
    rw [← hdp x,← hdp y,eq]
  refine ⟨Finset.univ.image p,?_,?_,?_⟩
  · intro a ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    exact hp b
  · intro a ha b hb eq
    obtain ⟨a',_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b',_,rfl⟩ := Finset.mem_image.mp hb
    have : a' = b' := Subtype.ext ((hdp a').symm.trans (eq.trans (hdp b')))
    rw [this]
  · rw [Finset.card_image_of_injective _ pinj,Finset.card_univ,Fintype.card_coe]

def claim_3 : Prop :=
  ∀ (Z : Type) [AddCommGroup Z] [DecidableEq Z] (A B : Finset Z)
    (G : Finset (Z × Z)) (N : ℕ), 0 < N → G ⊆ A.product B → A.card ≤ N → B.card ≤ N →
    (G.image fun ab => ab.1 + ab.2).card ≤ N →
    (G.image fun ab => ab.1 + 2 • ab.2).card ≤ N →
      ((G.image fun ab => ab.1 - ab.2).card : ℝ) ≤ (N : ℝ) ^ (2 - (1 : ℝ)/4)

theorem prove_claim_3 : claim_3 := by
  intro Z _ _ A B G N _ sub hA hB hC hD
  obtain ⟨H,hHG,hinj,hcard⟩ := difference_representatives G
  have sub' := hHG.trans sub
  have hC' : (H.image fun ab => ab.1+ab.2).card ≤ N :=
    (Finset.card_le_card (Finset.image_subset_image hHG)).trans hC
  have hD' : (H.image fun ab => ab.1+2 • ab.2).card ≤ N :=
    (Finset.card_le_card (Finset.image_subset_image hHG)).trans hD
  let V := Nat.card (ProjectionFork H)
  let T := Nat.card (FourthFiberPairs H)
  have a : H.card^2 ≤ N*V :=
    (fork_count_lower sub').trans (by gcongr)
  have b : V^2 ≤ (N*N)*T :=
    (fourthPairs_card_lower sub').trans (by gcongr)
  have c : T ≤ N^2*N :=
    (fourthPairs_card_upper sub' hinj).trans (by gcongr)
  have exactBound : H.card^4 ≤ N^7 := by
    calc
      H.card^4 = (H.card^2)^2 := by ring
      _ ≤ (N*V)^2 := by gcongr
      _ = N^2*V^2 := by ring
      _ ≤ N^2*((N*N)*T) := by gcongr
      _ ≤ N^2*((N*N)*(N^2*N)) := by gcongr
      _ = N^7 := by ring
  rw [← hcard]
  apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) (show (0 : ℝ) < 4 by norm_num)).mp
  rw [← Real.rpow_mul (by positivity : 0 ≤ (N : ℝ)), show (2-(1:ℝ)/4)*4 = (7:ℕ) by norm_num]
  rw [show (4:ℝ) = (4:ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  exact_mod_cast exactBound

def tensorProjectionChain {n : ℕ} {X : Type} {A : Fin n → Type}
    (f : ∀ i, X → A i) (M : ℕ) :
    ProjectionChain (Fin M → X) (fun i => Fin M → A i) (fun i x j => f i (x j)) ≃
      (Fin M → ProjectionChain X A f) where
  toFun t j := ⟨fun k => t.val k j, fun i => congrFun (t.property i) j⟩
  invFun t := ⟨fun k j => (t j).val k, fun i => funext fun j => (t j).property i⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_tensorProjectionChain {n : ℕ} {X : Type} {A : Fin n → Type}
    (f : ∀ i, X → A i) (M : ℕ) :
    chainCount (Fin M → X) (fun i => Fin M → A i) (fun i x j => f i (x j)) =
      (chainCount X A f)^M := by
  unfold chainCount
  rw [Nat.card_congr (tensorProjectionChain f M), Nat.card_fun, Nat.card_fin]

theorem exactChainBound_of_uniform_loss (n K : ℕ)
    (weak : ∀ (X : Type) (A : Fin n → Type) [Finite X] [∀ i, Finite (A i)]
      (f : ∀ i, X → A i),
      Nat.card X^(n+1) ≤ K * (chainCount X A f * ∏ i, Nat.card (A i))) :
    ∀ (X : Type) (A : Fin n → Type) [Finite X] [∀ i, Finite (A i)]
      (f : ∀ i, X → A i), Nat.card X^(n+1) ≤ chainCount X A f * ∏ i, Nat.card (A i) := by
  classical
  intro X A _ _ f
  let x : ℕ := Nat.card X^(n+1)
  let y : ℕ := chainCount X A f * ∏ i, Nat.card (A i)
  change x ≤ y
  by_contra! h
  have hx : 0 < (x : ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le y) h
  have ratio : (y : ℝ) / x < 1 :=
    (div_lt_one hx).mpr (by exact_mod_cast h)
  have limit := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (Nat.cast_nonneg y) hx.le) ratio
  have limit' : Filter.Tendsto (fun M : ℕ => (K : ℝ)*((y : ℝ)/x)^M)
      Filter.atTop (nhds 0) := by
    simpa using limit.const_mul (K : ℝ)
  obtain ⟨M,hm⟩ := (limit'.eventually (gt_mem_nhds (show (0 : ℝ)<1 by norm_num))).exists
  have natBound : x^M ≤ K*y^M := by
    have w := weak (Fin M → X) (fun i => Fin M → A i) (fun i t j => f i (t j))
    simp only [Nat.card_fun, Nat.card_fin, card_tensorProjectionChain, Finset.prod_pow] at w
    unfold x y
    rw [mul_pow, ← pow_mul, Nat.mul_comm (n+1) M, pow_mul]
    exact w
  have realBound : (x : ℝ)^M ≤ (K : ℝ)*(y : ℝ)^M := by exact_mod_cast natBound
  change (K : ℝ)*((y : ℝ)/x)^M < 1 at hm
  rw [div_pow, ← mul_div_assoc] at hm
  have less := (div_lt_iff₀ (pow_pos hx M)).mp hm
  rw [one_mul] at less
  exact (not_lt_of_ge realBound) less

def fiberPartEquiv {X A : Type} (f : X → A) (P : A → Prop) :
    {x : X // P (f x)} ≃ Σ a : {a : A // P a}, {x : X // f x = a.val} where
  toFun x := ⟨⟨f x.val,x.property⟩,⟨x.val,rfl⟩⟩
  invFun t := ⟨t.2.val,t.2.property.symm ▸ t.1.property⟩
  left_inv _ := rfl
  right_inv t := by
    rcases t with ⟨⟨a,ha⟩,⟨x,hx⟩⟩
    cases hx
    rfl

def PopularFiber {X A : Type} (f : X → A) (a : A) : Prop :=
  Nat.card X ≤ 2 * Nat.card A * Nat.card {x : X // f x = a}

theorem popular_half {X A : Type} [Finite X] [Finite A] (f : X → A) :
    Nat.card X ≤ 2 * Nat.card {x : X // PopularFiber f (f x)} := by
  classical
  by_cases nonempty : Nonempty X
  swap
  · have empty : IsEmpty X := not_nonempty_iff.mp nonempty
    simp
  let := nonempty
  let : Nonempty A := ⟨f (Classical.choice nonempty)⟩
  let BadA := {a : A // ¬ PopularFiber f a}
  let BadX := {x : X // ¬ PopularFiber f (f x)}
  let GoodX := {x : X // PopularFiber f (f x)}
  let := Fintype.ofFinite BadA
  have split : Nat.card GoodX + Nat.card BadX = Nat.card X := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun x : X => PopularFiber f (f x)))
  have bad : Nat.card BadX = ∑ a : BadA, Nat.card {x : X // f x = a.val} := by
    rw [Nat.card_congr (fiberPartEquiv f (fun a => ¬ PopularFiber f a)), Nat.card_sigma]
  have bound : 2 * Nat.card A * Nat.card BadX ≤ Nat.card A * Nat.card X := by
    rw [bad,Finset.mul_sum]
    calc
      _ ≤ ∑ _ : BadA, Nat.card X := Finset.sum_le_sum fun a _ =>
        Nat.le_of_lt (Nat.lt_of_not_ge a.property)
      _ = Nat.card BadA * Nat.card X := by simp [Nat.card_eq_fintype_card]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
  have badHalf : 2 * Nat.card BadX ≤ Nat.card X := by
    apply Nat.le_of_mul_le_mul_left (c := Nat.card A) _ Nat.card_pos
    calc
      _ = 2 * Nat.card A * Nat.card BadX := by ring
      _ ≤ _ := bound
  change Nat.card {x : X // PopularFiber f (f x)} + Nat.card BadX = Nat.card X at split
  omega

abbrev PopularElements {X A : Type} (f : X → A) := {x : X // PopularFiber f (f x)}

def headExtension {n : ℕ} {X : Type} {A : Fin (n+1) → Type}
    (f : ∀ i, X → A i) :
    (Σ t : ProjectionChain (PopularElements (f 0)) (fun i : Fin n => A i.succ)
      (fun i x => f i.succ x.val), {x : X // f 0 x = f 0 ((t.val 0).val)}) →
      ProjectionChain X A f :=
  fun ⟨t,x⟩ => ⟨Fin.cons x.val (fun j => (t.val j).val), by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using x.property
    · have a : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
      simp only [a,Fin.cons_succ]
      exact t.property j⟩

theorem headExtension_injective {n : ℕ} {X : Type} {A : Fin (n+1) → Type}
    (f : ∀ i, X → A i) : Function.Injective (headExtension f) := by
  rintro ⟨t,x⟩ ⟨u,y⟩ he
  have ht : t = u := by
    apply Subtype.ext
    funext j
    apply Subtype.ext
    have h := congrArg (fun (z : ProjectionChain X A f) => z.val j.succ) he
    simpa [headExtension] using h
  subst u
  have hxy : x = y := by
    apply Subtype.ext
    have h := congrArg (fun (z : ProjectionChain X A f) => z.val 0) he
    simpa [headExtension] using h
  subst y
  rfl

theorem headExtension_card_lower {n : ℕ} {X : Type} {A : Fin (n+1) → Type}
    [Finite X] [∀ i, Finite (A i)] (f : ∀ i, X → A i) :
    chainCount (PopularElements (f 0)) (fun i : Fin n => A i.succ)
      (fun i x => f i.succ x.val) * Nat.card X ≤
        2 * Nat.card (A 0) * chainCount X A f := by
  classical
  let T := ProjectionChain (PopularElements (f 0)) (fun i : Fin n => A i.succ)
    (fun i x => f i.succ x.val)
  let := Fintype.ofFinite T
  let C (t : T) := {x : X // f 0 x = f 0 ((t.val 0).val)}
  have upper := Nat.card_le_card_of_injective (headExtension f) (headExtension_injective f)
  change Nat.card (Σ t : T, C t) ≤ chainCount X A f at upper
  rw [Nat.card_sigma] at upper
  change Nat.card T * Nat.card X ≤ _
  calc
    _ = ∑ _ : T, Nat.card X := by simp [Nat.card_eq_fintype_card]
    _ ≤ ∑ t : T, (2*Nat.card (A 0))*Nat.card (C t) :=
      Finset.sum_le_sum fun t _ => (t.val 0).property
    _ = (2*Nat.card (A 0))*(∑ t : T, Nat.card (C t)) := (Finset.mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ upper

theorem projectionChain_bound (n : ℕ) :
    ∀ (X : Type) (A : Fin n → Type) [Finite X] [∀ i, Finite (A i)]
      (f : ∀ i, X → A i), Nat.card X^(n+1) ≤ chainCount X A f * ∏ i, Nat.card (A i) := by
  induction n with
  | zero =>
    intro X A _ _ f
    have e : ProjectionChain X A f ≃ X :=
      { toFun := fun t => t.val 0
        invFun := fun x => ⟨fun _ => x, fun i => Fin.elim0 i⟩
        left_inv := by
          intro t
          apply Subtype.ext
          funext i
          have h : i = 0 := by
            apply Fin.ext
            have hi : i.val < 1 := i.isLt
            exact Nat.eq_zero_of_le_zero (by omega)
          rw [h]
        right_inv := fun _ => rfl }
    simp [chainCount,Nat.card_congr e]
  | succ n ih =>
    apply exactChainBound_of_uniform_loss (n+1) (2^(n+2))
    intro X A _ _ f
    let Y := PopularElements (f 0)
    let T := chainCount Y (fun i : Fin n => A i.succ) (fun i x => f i.succ x.val)
    let P := ∏ i : Fin n, Nat.card (A i.succ)
    have yy : Nat.card X ≤ 2*Nat.card Y := popular_half (f 0)
    have ih' : Nat.card Y^(n+1) ≤ T*P := ih Y _ _
    have ext : T*Nat.card X ≤ 2*Nat.card (A 0)*chainCount X A f :=
      headExtension_card_lower f
    rw [Fin.prod_univ_succ]
    change Nat.card X^(n+1+1) ≤
      2^(n+2)*(chainCount X A f*(Nat.card (A 0)*P))
    calc
      _ = Nat.card X^(n+1)*Nat.card X := by rw [pow_succ]
      _ ≤ (2*Nat.card Y)^(n+1)*Nat.card X :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left yy _)
      _ = 2^(n+1)*Nat.card Y^(n+1)*Nat.card X := by rw [mul_pow]
      _ ≤ 2^(n+1)*(T*P)*Nat.card X := by gcongr
      _ = 2^(n+1)*P*(T*Nat.card X) := by ring
      _ ≤ 2^(n+1)*P*(2*Nat.card (A 0)*chainCount X A f) := by gcongr
      _ = _ := by rw [show n+2 = n+1+1 by omega, pow_succ]; ring

abbrev ThreeProjectionPaths {Z : Type} [AddCommGroup Z] (G : Finset (Z × Z)) :=
  {v : Fin 4 → ProjectionFork G // KatzTaoPath (v 0) (v 1) (v 2) (v 3)}

def threePathEncode {Z : Type} [AddCommGroup Z] {G : Finset (Z × Z)}
    (v : ThreeProjectionPaths G) : ProjectionFork G × Z × Z :=
  (v.val 0, forkFirst (v.val 2), forkSecond (v.val 3))

theorem threePath_difference {Z : Type} [AddCommGroup Z] {G : Finset (Z × Z)}
    (x : ThreeProjectionPaths G) :
    forkFirst (x.val 3) - forkThird (x.val 3) =
      forkFirst (x.val 2) - forkSecond (x.val 3) +
        (forkSecond (x.val 0) - forkThird (x.val 0)) := by
  let v := x.val
  obtain ⟨h01, h01', h12, h23, h23'⟩ := x.property
  change forkFirst (v 0) + forkSecond (v 0) = forkFirst (v 1) + forkSecond (v 1) at h01
  change forkFirst (v 0) + forkThird (v 0) = forkFirst (v 1) + forkThird (v 1) at h01'
  change forkFirst (v 2) + forkSecond (v 2) = forkFirst (v 3) + forkSecond (v 3) at h23
  change forkThird (v 2) = forkThird (v 3) at h23'
  have hb : forkSecond (v 1) = forkSecond (v 2) := congrArg Prod.fst h12
  have hc : forkThird (v 1) = forkThird (v 2) := congrArg Prod.snd h12
  have diff : forkSecond (v 2) - forkThird (v 2) = forkSecond (v 0) - forkThird (v 0) := by
    calc
      _ = (forkFirst (v 1) + forkSecond (v 1)) -
          (forkFirst (v 1) + forkThird (v 1)) := by rw [hb,hc]; abel
      _ = _ := by rw [← h01,← h01']; abel
  change forkFirst (v 3) - forkThird (v 3) = _
  calc
    _ = (forkFirst (v 3) + forkSecond (v 3)) - forkSecond (v 3) - forkThird (v 3) := by abel
    _ = forkFirst (v 2) - forkSecond (v 3) + (forkSecond (v 2) - forkThird (v 2)) := by
      rw [← h23, ← h23']
      abel
    _ = _ := by rw [diff]

theorem threePathEncode_injective {Z : Type} [AddCommGroup Z] {G : Finset (Z × Z)}
    (hinj : Set.InjOn (fun ab : Z × Z => ab.1-ab.2) (G : Set (Z × Z))) :
    Function.Injective (threePathEncode (G := G)) := by
  intro x y eq
  have v₀ : x.val 0 = y.val 0 := congrArg Prod.fst eq
  have a₂ : forkFirst (x.val 2) = forkFirst (y.val 2) :=
    congrArg (fun z : ProjectionFork G × Z × Z => z.2.1) eq
  have b₃ : forkSecond (x.val 3) = forkSecond (y.val 3) :=
    congrArg (fun z : ProjectionFork G × Z × Z => z.2.2) eq
  have ac₃ : (forkFirst (x.val 3),forkThird (x.val 3)) =
      (forkFirst (y.val 3),forkThird (y.val 3)) := by
    apply hinj (x.val 3).property.2 (y.val 3).property.2
    change forkFirst (x.val 3) - forkThird (x.val 3) =
      forkFirst (y.val 3) - forkThird (y.val 3)
    rw [threePath_difference x, threePath_difference y, a₂, b₃, v₀]
  have aa := congrArg (fun p : Z × Z => p.1) ac₃
  have cc := congrArg (fun p : Z × Z => p.2) ac₃
  have v₃ : x.val 3 = y.val 3 := fork_ext aa b₃ cc
  obtain ⟨x01,_,x12,x23,xc⟩ := x.property
  obtain ⟨y01,_,y12,y23,yc⟩ := y.property
  change forkFirst (x.val 2) + forkSecond (x.val 2) = forkFirst (x.val 3) + forkSecond (x.val 3) at x23
  change forkFirst (y.val 2) + forkSecond (y.val 2) = forkFirst (y.val 3) + forkSecond (y.val 3) at y23
  rw [a₂,v₃,← y23] at x23
  have b₂ : forkSecond (x.val 2) = forkSecond (y.val 2) := add_left_cancel x23
  have c₂ : forkThird (x.val 2) = forkThird (y.val 2) := xc.trans
    ((congrArg forkThird v₃).trans yc.symm)
  have v₂ : x.val 2 = y.val 2 := fork_ext a₂ b₂ c₂
  have pair₁ : (x.val 1).val.2 = (y.val 1).val.2 :=
    x12.trans ((congrArg (fun v : ProjectionFork G => v.val.2) v₂).trans y12.symm)
  have b₁ : forkSecond (x.val 1) = forkSecond (y.val 1) := congrArg Prod.fst pair₁
  have c₁ : forkThird (x.val 1) = forkThird (y.val 1) := congrArg Prod.snd pair₁
  change forkFirst (x.val 0) + forkSecond (x.val 0) = forkFirst (x.val 1) + forkSecond (x.val 1) at x01
  change forkFirst (y.val 0) + forkSecond (y.val 0) = forkFirst (y.val 1) + forkSecond (y.val 1) at y01
  rw [v₀,b₁,y01] at x01
  have v₁ : x.val 1 = y.val 1 := fork_ext (add_right_cancel x01.symm) b₁ c₁
  apply Subtype.ext
  funext i
  fin_cases i <;> assumption

theorem threePaths_card_upper {Z : Type} [AddCommGroup Z] [DecidableEq Z]
    {A B : Finset Z} {G : Finset (Z × Z)} (sub : G ⊆ A.product B)
    (hinj : Set.InjOn (fun ab : Z × Z => ab.1-ab.2) (G : Set (Z × Z))) :
    Nat.card (ThreeProjectionPaths G) ≤ Nat.card (ProjectionFork G) * (A.card*B.card) := by
  let := Finite_projectionFork G
  let encode (v : ThreeProjectionPaths G) : ProjectionFork G × A × B :=
    (v.val 0,⟨forkFirst (v.val 2),(Finset.mem_product.mp (sub (v.val 2).property.1)).1⟩,
      ⟨forkSecond (v.val 3),(Finset.mem_product.mp (sub (v.val 3).property.1)).2⟩)
  have inj : Function.Injective encode := by
    intro x y h
    apply threePathEncode_injective hinj
    exact congrArg (fun p : ProjectionFork G × A × B => (p.1,p.2.1.val,p.2.2.val)) h
  simpa only [Nat.card_prod,finset_nat_card] using Nat.card_le_card_of_injective encode inj

noncomputable def indexIntoFin {Z : Type} (A : Finset Z) {N : ℕ}
    (h : A.card ≤ N) (x : A) : Fin N :=
  ⟨(Fintype.equivFin A x).val, (Fintype.equivFin A x).isLt.trans_le (by simpa using h)⟩

theorem indexIntoFin_iff {Z : Type} (A : Finset Z) {N : ℕ}
    (h : A.card ≤ N) (x y : A) : indexIntoFin A h x = indexIntoFin A h y ↔ x.val = y.val := by
  constructor
  · intro eq
    apply congrArg Subtype.val
    apply (Fintype.equivFin A).injective
    apply Fin.ext
    exact congrArg (fun a : Fin N => a.val) eq
  · intro eq
    exact congrArg (indexIntoFin A h) (Subtype.ext eq)

theorem threePaths_card_lower {Z : Type} [AddCommGroup Z] [DecidableEq Z]
    {A B : Finset Z} {G : Finset (Z × Z)} {N : ℕ} (sub : G ⊆ A.product B)
    (hB : B.card ≤ N) (hC : (G.image fun ab => ab.1+ab.2).card ≤ N) :
    Nat.card (ProjectionFork G)^4 ≤ Nat.card (ThreeProjectionPaths G)*N^6 := by
  classical
  let := Finite_projectionFork G
  let C := G.image fun ab => ab.1+ab.2
  let b (v : ProjectionFork G) : B :=
    ⟨forkSecond v,(Finset.mem_product.mp (sub v.property.1)).2⟩
  let c (v : ProjectionFork G) : B :=
    ⟨forkThird v,(Finset.mem_product.mp (sub v.property.2)).2⟩
  let s (v : ProjectionFork G) : C := ⟨forkFirst v+forkSecond v,
    Finset.mem_image.mpr ⟨(v.val.1,v.val.2.1),v.property.1,rfl⟩⟩
  let t (v : ProjectionFork G) : C := ⟨forkFirst v+forkThird v,
    Finset.mem_image.mpr ⟨(v.val.1,v.val.2.2),v.property.2,rfl⟩⟩
  let f : Fin 3 → ProjectionFork G → Fin N × Fin N := ![
    fun v => (indexIntoFin C hC (s v),indexIntoFin C hC (t v)),
    fun v => (indexIntoFin B hB (b v),indexIntoFin B hB (c v)),
    fun v => (indexIntoFin C hC (s v),indexIntoFin B hB (c v))]
  have equiv : ProjectionChain (ProjectionFork G) (fun _ => Fin N × Fin N) f ≃ ThreeProjectionPaths G := by
    apply Equiv.subtypeEquivRight
    intro v
    rw [Fin.forall_fin_succ]
    have h₀ : f 0 (v 0) = f 0 (v 1) ↔
        (s (v 0)).val = (s (v 1)).val ∧ (t (v 0)).val = (t (v 1)).val := by
      change (indexIntoFin C hC (s (v 0)), indexIntoFin C hC (t (v 0))) =
        (indexIntoFin C hC (s (v 1)),indexIntoFin C hC (t (v 1))) ↔ _
      simp only [Prod.ext_iff,indexIntoFin_iff]
    have h₁ : f 1 (v 1) = f 1 (v 2) ↔ (v 1).val.2 = (v 2).val.2 := by
      change (indexIntoFin B hB (b (v 1)),indexIntoFin B hB (c (v 1))) =
        (indexIntoFin B hB (b (v 2)),indexIntoFin B hB (c (v 2))) ↔ _
      simp only [Prod.ext_iff,indexIntoFin_iff,b,c,forkSecond,forkThird]
    have h₂ : f 2 (v 2) = f 2 (v 3) ↔
        (s (v 2)).val = (s (v 3)).val ∧ (c (v 2)).val = (c (v 3)).val := by
      change (indexIntoFin C hC (s (v 2)),indexIntoFin B hB (c (v 2))) =
        (indexIntoFin C hC (s (v 3)),indexIntoFin B hB (c (v 3))) ↔ _
      simp only [Prod.ext_iff,indexIntoFin_iff]
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ]
    simp only [Fin.forall_fin_zero,and_true]
    change (f 0 (v 0) = f 0 (v 1) ∧ f 1 (v 1) = f 1 (v 2) ∧
      f 2 (v 2) = f 2 (v 3)) ↔ _
    simp only [h₀,h₁,h₂,KatzTaoPath,s,t,c,forkFirst,forkSecond,forkThird,and_assoc]
  have h := projectionChain_bound 3 (ProjectionFork G) (fun _ => Fin N × Fin N) f
  simpa [chainCount,Nat.card_congr equiv,Nat.card_prod,Nat.card_fin,pow_succ,
    Fin.prod_univ_succ, Nat.mul_assoc] using h

def claim_4 : Prop :=
  ∀ (Z : Type) [AddCommGroup Z] [DecidableEq Z] (A B : Finset Z)
    (G : Finset (Z × Z)) (N : ℕ), 0 < N → G ⊆ A.product B → A.card ≤ N → B.card ≤ N →
    (G.image fun ab => ab.1 + ab.2).card ≤ N →
      ((G.image fun ab => ab.1 - ab.2).card : ℝ) ≤ (N : ℝ) ^ (2 - (1 : ℝ)/6)

theorem prove_claim_4 : claim_4 := by
  intro Z _ _ A B G N _ sub hA hB hC
  obtain ⟨H,hHG,hinj,hcard⟩ := difference_representatives G
  have sub' := hHG.trans sub
  have hC' : (H.image fun ab => ab.1+ab.2).card ≤ N :=
    (Finset.card_le_card (Finset.image_subset_image hHG)).trans hC
  let V := Nat.card (ProjectionFork H)
  let S := Nat.card (ThreeProjectionPaths H)
  have low : H.card^2 ≤ N*V := (fork_count_lower sub').trans (by gcongr)
  have pathLow : V^4 ≤ S*N^6 := threePaths_card_lower sub' hB hC'
  have pathHigh : S ≤ V*N^2 := (threePaths_card_upper sub' hinj).trans
    (by rw [pow_two]; gcongr)
  have vbound : V^3 ≤ N^8 := by
    by_cases hv : V = 0
    · simp [hv]
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hv)
    calc
      V^3*V = V^4 := by ring
      _ ≤ S*N^6 := pathLow
      _ ≤ (V*N^2)*N^6 := by gcongr
      _ = N^8*V := by ring
  have bound : H.card^6 ≤ N^11 := by
    calc
      H.card^6 = (H.card^2)^3 := by ring
      _ ≤ (N*V)^3 := by gcongr
      _ = N^3*V^3 := by ring
      _ ≤ N^3*N^8 := by gcongr
      _ = N^11 := by ring
  rw [← hcard]
  apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) (show (0 : ℝ) < 6 by norm_num)).mp
  rw [← Real.rpow_mul (by positivity : 0 ≤ (N : ℝ)), show (2-(1:ℝ)/6)*6 = (11:ℕ) by norm_num]
  rw [show (6:ℝ) = (6:ℕ) by norm_num,Real.rpow_natCast,Real.rpow_natCast]
  exact_mod_cast bound

def claim_5 : Prop :=
  ∀ (n : ℕ) (X : Type) (A : Fin (n+1) → Type) [Finite X] [∀ i, Finite (A i)]
    (f : ∀ i, X → A i), (∀ i, 0 < Nat.card (A i)) →
      ((Nat.card X : ℚ)^(n+1)) /
        (∏ i : Fin n, (Nat.card (A i.succ) : ℚ)) ≤ (printedChainCount X A f : ℚ)

theorem prove_claim_5 : claim_5 := by
  intro n X A _ _ f nonempty
  have h := projectionChain_bound n X (fun i : Fin n => A i.succ) (fun i => f i.succ)
  rw [printedChainCount_eq]
  apply (div_le_iff₀ (Finset.prod_pos fun i _ => by exact_mod_cast nonempty i.succ)).mpr
  exact_mod_cast h

def radixValue (M : ℤ) : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n+1, digits => digits 0 + M * radixValue M n (fun i => digits i.succ)

theorem radixValue_add {M : ℤ} (n : ℕ) (x y : Fin n → ℤ) :
    radixValue M n (fun i => x i + y i) = radixValue M n x + radixValue M n y := by
  induction n with
  | zero => simp [radixValue]
  | succ n ih =>
    simp only [radixValue, ih]
    ring

theorem radixValue_sub {M : ℤ} (n : ℕ) (x y : Fin n → ℤ) :
    radixValue M n (fun i => x i - y i) = radixValue M n x - radixValue M n y := by
  induction n with
  | zero => simp [radixValue]
  | succ n ih =>
    simp only [radixValue, ih]
    ring

theorem radixValue_injective_of_span {M : ℤ} (hM : 0 < M) (n : ℕ)
    (x y : Fin n → ℤ) (span : ∀ i, |x i-y i| < M)
    (eq : radixValue M n x = radixValue M n y) : x = y := by
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    have e := eq
    simp only [radixValue] at e
    have dvd : M ∣ x 0-y 0 := by
      refine ⟨radixValue M n (fun i => y i.succ) - radixValue M n (fun i => x i.succ), ?_⟩
      linear_combination e
    have ab : (x 0-y 0).natAbs < M.natAbs := by
      have h := span 0
      rw [← Int.natCast_natAbs, ← abs_of_pos hM, ← Int.natCast_natAbs] at h
      exact_mod_cast h
    have head : x 0 = y 0 := sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd ab)
    rw [head] at e
    have tail := ih (fun i => x i.succ) (fun i => y i.succ) (fun i => span i.succ)
      (mul_left_cancel₀ hM.ne' (add_left_cancel e))
    funext i
    exact Fin.cases head (fun j => congrFun tail j) i

noncomputable def digitValues (M : ℤ) (n : ℕ) (D : Finset ℤ) : Finset ℤ :=
  Finset.univ.image (fun x : Fin n → D => radixValue M n (fun i => (x i).val))

theorem digitValues_card {M : ℤ} (hM : 0 < M) (n : ℕ) (D : Finset ℤ)
    (hD : ∀ a ∈ D, ∀ b ∈ D, |a-b| < M) :
    (digitValues M n D).card = D.card^n := by
  classical
  unfold digitValues
  rw [Finset.card_image_of_injective]
  · simp
  · intro x y eq
    have h := radixValue_injective_of_span hM n
      (fun i => (x i).val) (fun i => (y i).val)
      (fun i => hD _ (x i).property _ (y i).property) eq
    funext i
    exact Subtype.ext (congrFun h i)

noncomputable def radixPairs (M : ℤ) (n : ℕ) (R : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  Finset.univ.image (fun x : Fin n → R =>
    (radixValue M n (fun i => (x i).val.1),radixValue M n (fun i => (x i).val.2)))

theorem radixPairs_image {M : ℤ} {n : ℕ} {R : Finset (ℤ × ℤ)} (f : ℤ × ℤ → ℤ)
    (map : ∀ x y : Fin n → ℤ,
      f (radixValue M n x,radixValue M n y) = radixValue M n (fun i => f (x i,y i))) :
    (radixPairs M n R).image f = digitValues M n (R.image f) := by
  classical
  ext v
  unfold radixPairs digitValues
  rw [Finset.image_image]
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    let y (i : Fin n) : R.image f := ⟨f (x i).val,Finset.mem_image_of_mem f (x i).property⟩
    refine Finset.mem_image.mpr ⟨y,Finset.mem_univ _,?_⟩
    exact (map _ _).symm
  · intro h
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp h
    have ex (i : Fin n) : ∃ x : R, f x.val = (y i).val := by
      obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp (y i).property
      exact ⟨⟨z,hz⟩,eq⟩
    choose x hx using ex
    refine Finset.mem_image.mpr ⟨x,Finset.mem_univ _,?_⟩
    change f (radixValue M n (fun i => (x i).val.1),
      radixValue M n (fun i => (x i).val.2)) = _
    rw [map]
    congr 1
    funext i
    exact hx i

theorem digitValues_card_interval {M lo hi : ℤ} (hM : 0 < M) (width : hi-lo < M)
    (n : ℕ) (D : Finset ℤ) (inside : ∀ a ∈ D, lo ≤ a ∧ a ≤ hi) :
    (digitValues M n D).card = D.card^n := by
  apply digitValues_card hM
  intro a ha b hb
  obtain ⟨ha₁,ha₂⟩ := inside a ha
  obtain ⟨hb₁,hb₂⟩ := inside b hb
  exact abs_lt.mpr ⟨by omega, by omega⟩

theorem radixPairs_projection_subset {M : ℤ} {n : ℕ} {R : Finset (ℤ × ℤ)} :
    radixPairs M n R ⊆ (digitValues M n (R.image Prod.fst)).product
      (digitValues M n (R.image Prod.snd)) := by
  intro v hv
  apply Finset.mem_product.mpr
  constructor
  · rw [← radixPairs_image Prod.fst (fun _ _ => rfl)]
    exact Finset.mem_image_of_mem _ hv
  · rw [← radixPairs_image Prod.snd (fun _ _ => rfl)]
    exact Finset.mem_image_of_mem _ hv

def firstDigitRelation : Finset (ℤ × ℤ) :=
  {(0,1),(0,3),(1,0),(1,3),(3,0),(3,1)}

def secondDigitRelation : Finset (ℤ × ℤ) :=
  {(4,0),(2,1),(3,1),(4,1),(0,2),(2,2),(0,3),(2,3)}

def claim_6 : Prop :=
  ∀ (n : ℕ) (M : ℤ), 0 < n → 7 ≤ M →
    let A := digitValues M n {0,1,3}
    let G := radixPairs M n firstDigitRelation
    G ⊆ A.product A ∧ A.card = 3^n ∧
      (G.image fun ab => ab.1+ab.2).card = 3^n ∧
      (G.image fun ab => ab.1-ab.2).card = 6^n ∧ G.card = 6^n

theorem prove_claim_6 : claim_6 := by
  intro n M _ hM
  have pos : 0 < M := by omega
  have left : firstDigitRelation.image Prod.fst = {0,1,3} := by decide
  have right : firstDigitRelation.image Prod.snd = {0,1,3} := by decide
  have sum : firstDigitRelation.image (fun ab => ab.1+ab.2) = {1,3,4} := by decide
  have diff : firstDigitRelation.image (fun ab => ab.1-ab.2) = {-3,-2,-1,1,2,3} := by decide
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [left,right] using (radixPairs_projection_subset (M := M) (n := n) (R := firstDigitRelation))
  · rw [digitValues_card_interval pos (lo := 0) (hi := 3) (by omega) n _ (by decide)]
    rfl
  · rw [radixPairs_image _ (fun x y => (radixValue_add n x y).symm),sum,
      digitValues_card_interval pos (lo := 1) (hi := 4) (by omega) n _ (by decide)]
    rfl
  · have hdiff : ((radixPairs M n firstDigitRelation).image
        fun ab => ab.1-ab.2).card = 6^n := by
      rw [radixPairs_image _ (fun x y => (radixValue_sub n x y).symm),diff,
        digitValues_card_interval pos (lo := -3) (hi := 3) (by omega) n _ (by decide)]
      rfl
    refine ⟨hdiff, le_antisymm ?_ (hdiff ▸ Finset.card_image_le)⟩
    unfold radixPairs
    refine Finset.card_image_le.trans_eq ?_
    rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    rfl

theorem radixValue_add_twice {M : ℤ} (n : ℕ) (x y : Fin n → ℤ) :
    radixValue M n x + 2*radixValue M n y = radixValue M n (fun i => x i+2*y i) := by
  rw [show (2 : ℤ) * radixValue M n y = radixValue M n y + radixValue M n y by ring,
    ← radixValue_add, ← radixValue_add]
  congr 1
  funext i
  ring

def claim_7 : Prop :=
  ∀ (n : ℕ) (M : ℤ), 0 < n → 8 < M →
    let A := digitValues M n {0,2,3,4}
    let B := digitValues M n {0,1,2,3}
    let G := radixPairs M n secondDigitRelation
    G ⊆ A.product B ∧ A.card = 4^n ∧ B.card = 4^n ∧
      (G.image fun ab => ab.1+ab.2).card = 4^n ∧
      (G.image fun ab => ab.1+2*ab.2).card = 4^n ∧
      (G.image fun ab => ab.1-ab.2).card = 8^n

theorem prove_claim_7 : claim_7 := by
  intro n M _ hM
  have pos : 0 < M := by omega
  have left : secondDigitRelation.image Prod.fst = {0,2,3,4} := by decide
  have right : secondDigitRelation.image Prod.snd = {0,1,2,3} := by decide
  have sum : secondDigitRelation.image (fun ab => ab.1+ab.2) = {2,3,4,5} := by decide
  have dbl : secondDigitRelation.image (fun ab => ab.1+2*ab.2) = {4,5,6,8} := by decide
  have diff : secondDigitRelation.image (fun ab => ab.1-ab.2) = {-3,-2,-1,0,1,2,3,4} := by decide
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [left,right] using (radixPairs_projection_subset (M := M) (n := n) (R := secondDigitRelation))
  · rw [digitValues_card_interval pos (lo := 0) (hi := 4) (by omega) n _ (by decide)]
    rfl
  · rw [digitValues_card_interval pos (lo := 0) (hi := 3) (by omega) n _ (by decide)]
    rfl
  · rw [radixPairs_image _ (fun x y => (radixValue_add n x y).symm),sum,
      digitValues_card_interval pos (lo := 2) (hi := 5) (by omega) n _ (by decide)]
    rfl
  · rw [radixPairs_image _ (radixValue_add_twice n),dbl,
      digitValues_card_interval pos (lo := 4) (hi := 8) (by omega) n _ (by decide)]
    rfl
  · rw [radixPairs_image _ (fun x y => (radixValue_sub n x y).symm),diff,
      digitValues_card_interval pos (lo := -3) (hi := 4) (by omega) n _ (by decide)]
    rfl

abbrev EuclideanN (n : ℕ) := EuclideanSpace ℝ (Fin n)

def BesicovitchSet {n : ℕ} (E : Set (EuclideanN n)) : Prop :=
  ∀ v : EuclideanN n, ‖v‖ = 1 →
    ∃ x : EuclideanN n, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → x+t • v ∈ E

def BoxCountingUpperBound {n : ℕ} (E : Set (EuclideanN n)) (s : ℝ) : Prop :=
  ∃ C delta₀ : ℝ, 0 < C ∧ 0 < delta₀ ∧ ∀ delta : ℝ, 0 < delta → delta < delta₀ →
    ∃ centers : Finset (EuclideanN n), (centers.card : ℝ) ≤ C*delta^(-s) ∧
      ∀ x ∈ E, ∃ c ∈ centers, dist x c < delta

def claim_8 : Prop :=
  ∀ n : ℕ, 1 < n → ∀ E : Set (EuclideanN n), BesicovitchSet E →
    (∀ s : ℝ, 0 ≤ s → s < (4*(n : ℝ) + 3)/7 → ¬ BoxCountingUpperBound E s) ∧
    (6*(n : ℝ≥0∞) + 5)/11 ≤ dimH E

end Audit.A2876
