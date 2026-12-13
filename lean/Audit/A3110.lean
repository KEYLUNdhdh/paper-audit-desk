import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

set_option autoImplicit false

namespace Audit.A3110

def claim_1 : Prop := ∀ (G : Type) [AddCommGroup G] [Finite G],
  ∃ (ι : Type) (_ : Fintype ι) (p e : ι → ℕ), (∀ i, (p i).Prime ∧ 0 < e i) ∧
    Nonempty (G ≃+ ((i : ι) → ZMod (p i ^ e i)))

theorem prove_claim_1 : claim_1 := by
  classical
  intro G _ _
  obtain ⟨ι, fi, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  let J := {i // e i ≠ 0}
  refine ⟨J, inferInstance, fun i => p i, fun i => e i,
    fun i => ⟨hp i, Nat.pos_of_ne_zero i.property⟩, ⟨(f.trans (DirectSum.addEquivProd _)).trans ?_⟩⟩
  exact AddEquiv.ofBijective
    (show ((i : ι) → ZMod (p i ^ e i)) →+ ((j : J) → ZMod (p j.val ^ e j.val)) from
      { toFun := fun x j => x j.val
        map_zero' := rfl
        map_add' := fun _ _ => rfl })
    ⟨by
      intro x y h
      funext i
      by_cases hi : e i = 0
      · haveI : Subsingleton (ZMod (p i ^ e i)) := by rw [hi, pow_zero]; infer_instance
        exact Subsingleton.elim _ _
      · exact congrFun h ⟨i, hi⟩,
     by
      intro y
      refine ⟨fun i => if h : e i ≠ 0 then y ⟨i,h⟩ else 0, ?_⟩
      funext j
      exact dif_pos j.property⟩

def claim_2 : Prop := ∀ (H K : Type) [Group H] [Group K] [Finite H] [Finite K],
  Nat.Coprime (Nat.card H) (Nat.card K) → Nonempty ((MulAut H × MulAut K) ≃* MulAut (H × K))

theorem copCross {H K : Type} [Group H] [Group K] [Finite H] [Finite K]
    (hc : Nat.Coprime (Nat.card H) (Nat.card K)) (f : H →* K) (x : H) : f x = 1 := by
  apply orderOf_eq_one_iff.mp
  apply Nat.eq_one_of_dvd_coprimes hc _ (orderOf_dvd_natCard _)
  exact dvd_trans (orderOf_map_dvd f x) (orderOf_dvd_natCard _)

theorem prove_claim_2 : claim_2 := by
  intro H K _ _ _ _ hc
  let F : MulAut H × MulAut K →* MulAut (H × K) :=
    { toFun := fun a => MulEquiv.prodCongr a.1 a.2
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨MulEquiv.ofBijective F ⟨?_, ?_⟩⟩
  · intro a b h
    exact Prod.ext (MulEquiv.ext fun x => congrArg Prod.fst (DFunLike.congr_fun h (x,1)))
      (MulEquiv.ext fun y => congrArg Prod.snd (DFunLike.congr_fun h (1,y)))
  · intro f
    let L : H →* H × K := MonoidHom.inl H K
    let R : K →* H × K := MonoidHom.inr H K
    let a := (MonoidHom.fst H K).comp (f.toMonoidHom.comp L)
    let b := (MonoidHom.snd H K).comp (f.toMonoidHom.comp R)
    have hl (x : H) : f (x,1) = (a x,1) :=
      Prod.ext rfl (copCross hc ((MonoidHom.snd H K).comp (f.toMonoidHom.comp L)) x)
    have hr (y : K) : f (1,y) = (1,b y) :=
      Prod.ext (copCross hc.symm ((MonoidHom.fst H K).comp (f.toMonoidHom.comp R)) y) rfl
    have ha : Function.Injective a := by
      intro x y h
      exact congrArg Prod.fst (f.injective ((hl x).trans (by rw [h, ← hl])))
    have hb : Function.Injective b := by
      intro x y h
      exact congrArg Prod.snd (f.injective ((hr x).trans (by rw [h, ← hr])))
    refine ⟨(MulEquiv.ofBijective a (Finite.injective_iff_bijective.mp ha),
      MulEquiv.ofBijective b (Finite.injective_iff_bijective.mp hb)), ?_⟩
    apply MulEquiv.ext
    rintro ⟨x,y⟩
    change (a x,b y) = f (x,y)
    simpa [hl,hr] using (map_mul f (x,1) (1,y)).symm

def rpCond {n : ℕ} (p : ℕ) (e : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :=
  ∀ i j, j ≤ i → (p : ℤ) ^ (e i - e j) ∣ A i j

def rpRing {n : ℕ} (p : ℕ) (e : Fin n → ℕ) (he : Monotone e) :
    Subring (Matrix (Fin n) (Fin n) ℤ) where
  carrier := {A | rpCond p e A}
  zero_mem' := fun _ _ _ => dvd_zero _
  add_mem' := fun ha hb i j h => dvd_add (ha i j h) (hb i j h)
  neg_mem' := fun ha i j h => dvd_neg.mpr (ha i j h)
  one_mem' := by
    intro i j h
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  mul_mem' := by
    intro A B ha hb i j hij
    rw [Matrix.mul_apply]
    apply Finset.dvd_sum
    intro k _
    have aux (C : Matrix (Fin n) (Fin n) ℤ) (h : rpCond p e C) (s t : Fin n) :
        (p : ℤ) ^ (e s - e t) ∣ C s t := by
      rcases le_total t s with h'|h'
      · exact h s t h'
      · simp [Nat.sub_eq_zero_of_le (he h')]
    apply dvd_trans _ (mul_dvd_mul (aux A ha i k) (aux B hb k j))
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)

def claim_3 : Prop := ∀ (p n : ℕ) (e : Fin n → ℕ), p.Prime → (∀ i, 0 < e i) → Monotone e →
  ∃ S : Subring (Matrix (Fin n) (Fin n) ℤ), ∀ A, A ∈ S ↔ rpCond p e A

theorem prove_claim_3 : claim_3 := fun p _ e _ _ he => ⟨rpRing p e he, fun _ => Iff.rfl⟩



abbrev hpGroup {n : ℕ} (p : ℕ) (e : Fin n → ℕ) := (i : Fin n) → ZMod (p ^ e i)

def reduceHP {n : ℕ} (p : ℕ) (e : Fin n → ℕ) : (Fin n → ℤ) →+ hpGroup p e where
  toFun x i := (x i : ZMod (p ^ e i))
  map_zero' := by ext; simp
  map_add' := by intros; funext; simp

theorem ontoHP {n p : ℕ} {e : Fin n → ℕ} : Function.Surjective (reduceHP p e) := by
  intro x
  choose y hy using fun i => ZMod.intCast_surjective (x i)
  exact ⟨y, funext hy⟩

theorem zeroHP {n p : ℕ} {e : Fin n → ℕ} (x : Fin n → ℤ) :
    reduceHP p e x = 0 ↔ ∀ i, (p : ℤ) ^ e i ∣ x i := by
  rw [funext_iff]
  simp [reduceHP, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem respectsHP {n p : ℕ} {e : Fin n → ℕ} {he : Monotone e} (A : rpRing p e he)
    {x y : Fin n → ℤ} (h : reduceHP p e x = reduceHP p e y) :
    reduceHP p e (A.val.mulVec x) = reduceHP p e (A.val.mulVec y) := by
  rw [← sub_eq_zero, ← map_sub, ← Matrix.mulVec_sub, zeroHP]
  rw [← sub_eq_zero, ← map_sub, zeroHP] at h
  intro i
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.dvd_sum
  intro j _
  rcases le_total j i with hji|hij
  · apply dvd_trans _ (mul_dvd_mul (A.property i j hji) (h j))
    rw [← pow_add, Nat.sub_add_cancel (he hji)]
  · exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (he hij)) (h j)) _

noncomputable def liftHP {n p : ℕ} {e : Fin n → ℕ} (x : hpGroup p e) :=
  (ontoHP (p := p) (e := e) x).choose

theorem liftHP_spec {n p : ℕ} {e : Fin n → ℕ} (x : hpGroup p e) :
    reduceHP p e (liftHP x) = x := (ontoHP x).choose_spec

noncomputable def actHP {n p : ℕ} {e : Fin n → ℕ} {he : Monotone e} (A : rpRing p e he) :
    AddMonoid.End (hpGroup p e) where
  toFun x := reduceHP p e (A.val.mulVec (liftHP x))
  map_zero' := by
    have h := respectsHP A ((liftHP_spec 0).trans (map_zero (reduceHP p e)).symm)
    simpa using h
  map_add' x y := by
    have h := respectsHP A ((liftHP_spec (x+y)).trans
      (show reduceHP p e (liftHP x + liftHP y) = x + y by rw [map_add, liftHP_spec, liftHP_spec]).symm)
    rwa [Matrix.mulVec_add, map_add] at h

theorem actHP_spec {n p : ℕ} {e : Fin n → ℕ} {he : Monotone e} (A : rpRing p e he)
    (x : Fin n → ℤ) : actHP A (reduceHP p e x) = reduceHP p e (A.val.mulVec x) :=
  respectsHP A (liftHP_spec _)

noncomputable def psiHP {n p : ℕ} {e : Fin n → ℕ} (he : Monotone e) :
    rpRing p e he →+* AddMonoid.End (hpGroup p e) where
  toFun := actHP
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := ontoHP x
    exact (actHP_spec (0 : rpRing p e he) y).trans (by simp; rfl)
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := ontoHP x
    exact (actHP_spec (1 : rpRing p e he) y).trans (by simp; rfl)
  map_add' A B := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := ontoHP x
    change actHP (A+B) _ = actHP A _ + actHP B _
    rw [actHP_spec,actHP_spec,actHP_spec]
    simp [Matrix.add_mulVec]
  map_mul' A B := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := ontoHP x
    change actHP (A*B) _ = actHP A (actHP B _)
    rw [actHP_spec,actHP_spec,actHP_spec, Matrix.mulVec_mulVec]
    rfl

def claim_4 : Prop := ∀ (p n : ℕ) (e : Fin n → ℕ), p.Prime → (∀ i, 0 < e i) →
  ∀ he : Monotone e, Function.Surjective (psiHP (p := p) he) ∧
    ∀ (A : rpRing p e he) (x : Fin n → ℤ), psiHP he A (reduceHP p e x) = reduceHP p e (A.val.mulVec x)

theorem prove_claim_4 : claim_4 := by
  intro p n e hp _ he
  refine ⟨?_, actHP_spec⟩
  intro f
  let w (j : Fin n) : Fin n → ℤ := Pi.single j 1
  choose c hc using fun j => ontoHP (f (reduceHP p e (w j)))
  let A := Matrix.of fun i j => c j i
  have hw (j : Fin n) : A.mulVec (w j) = c j := Matrix.mulVec_single_one A j
  have ha : A ∈ rpRing p e he := by
    intro i j hji
    have hz : reduceHP p e ((p : ℤ) ^ e j • w j) = 0 := by
      rw [zeroHP]
      intro k
      by_cases hk : k = j <;> simp [w, Pi.single_apply,hk]
    have hd : reduceHP p e ((p : ℤ) ^ e j • c j) = 0 := by
      rw [map_zsmul,hc,← map_zsmul,← map_zsmul,hz,map_zero]
    have hi := (zeroHP _ |>.mp hd) i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    have hn : (p : ℤ) ^ e j ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    apply (mul_dvd_mul_iff_left hn).mp
    rw [← pow_add, Nat.add_sub_of_le (he hji)]
    exact hi
  refine ⟨⟨A,ha⟩, ?_⟩
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := ontoHP x
  have hy : y = ∑ j, y j • w j := by
    funext i
    simp [Finset.sum_apply,w,Pi.single_apply]
  rw [hy]
  erw [map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  erw [map_zsmul, map_zsmul, map_zsmul]
  exact congrArg (fun z => y j • z) ((actHP_spec (⟨A,ha⟩ : rpRing p e he) (w j)).trans
    ((congrArg (reduceHP p e) (hw j)).trans (hc j)))

def claim_5 : Prop := ∀ (p n : ℕ) (e : Fin n → ℕ), p.Prime → (∀ i, 0 < e i) →
  ∀ (he : Monotone e) (A : rpRing p e he), psiHP he A = 0 ↔ ∀ i j, (p : ℤ) ^ e i ∣ A.val i j

theorem prove_claim_5 : claim_5 := by
  intro p n e _ _ he A
  constructor
  · intro h i j
    have h0 : actHP A (reduceHP p e (Pi.single j 1)) = 0 := DFunLike.congr_fun h _
    rw [actHP_spec, Matrix.mulVec_single_one, zeroHP] at h0
    exact h0 i
  · intro h
    apply AddMonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := ontoHP x
    change actHP A _ = 0
    rw [actHP_spec, zeroHP]
    intro i
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (h i j) _

def claim_6 : Prop := ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), A.det ≠ 0 →
  let C := (Int.castRingHom ℚ).mapMatrix A
  ∃ B : Matrix (Fin n) (Fin n) ℚ, (C * B = (A.det : ℚ) • 1 ∧ B * C = (A.det : ℚ) • 1) ∧
    (∀ D, C * D = (A.det : ℚ) • 1 → D * C = (A.det : ℚ) • 1 → D = B) ∧
    ∀ i j, ∃ z : ℤ, B i j = (z : ℚ)

theorem prove_claim_6 : claim_6 := by
  intro n A h C
  have hd : C.det = (A.det : ℚ) := ((Int.castRingHom ℚ).map_det A).symm
  have hu : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).mpr
    (isUnit_iff_ne_zero.mpr (by rw [hd]; exact_mod_cast h))
  refine ⟨C.adjugate, ⟨by rw [Matrix.mul_adjugate,hd], by rw [Matrix.adjugate_mul,hd]⟩,
    fun D hD _ => hu.mul_left_cancel (by rw [hD, Matrix.mul_adjugate,hd]), ?_⟩
  intro i j
  refine ⟨A.adjugate i j, ?_⟩
  unfold C
  rw [← RingHom.map_adjugate]
  rfl

def claim_7 : Prop := ∀ (p n : ℕ) (e : Fin n → ℕ), p.Prime → (∀ i, 0 < e i) →
  ∀ (he : Monotone e) (A : rpRing p e he), Function.Bijective (psiHP he A) ↔
    IsUnit ((Int.castRingHom (ZMod p)).mapMatrix A.val)

def claim_8 : Prop := ∀ (p n : ℕ) (e : Fin n → ℕ), p.Prime → (∀ i, 0 < e i) → Monotone e →
  let d := fun k => (Finset.univ.filter fun i => e i ≤ e k).card
  let c := fun k => (Finset.univ.filter fun i => e i < e k).card + 1
  Nat.card (hpGroup p e ≃+ hpGroup p e) =
    (∏ k : Fin n, (p ^ d k - p ^ k.val)) * (∏ j, (p ^ e j) ^ (n - d j)) *
    (∏ i, (p ^ (e i - 1)) ^ (n + 1 - c i))


theorem prove_claim_7 : claim_7 := by
  intro p n e hp he hmono A
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let f := Int.castRingHom (ZMod p)
  constructor
  · intro hu
    apply Matrix.mulVec_injective_iff_isUnit.mp
    apply (Finite.surjective_iff_bijective.mp ?_).1
    intro y
    choose z hz using fun i => ZMod.intCast_surjective (y i)
    obtain ⟨w,hw⟩ := hu.2 (reduceHP p e z)
    obtain ⟨x,rfl⟩ := ontoHP w
    change actHP A (reduceHP p e x) = _ at hw
    rw [actHP_spec, ← sub_eq_zero, ← map_sub,zeroHP] at hw
    refine ⟨fun j => f (x j), ?_⟩
    funext i
    have hdiv : (p : ℤ) ∣ A.val.mulVec x i - z i :=
      dvd_trans (dvd_pow_self _ (he i).ne') (hw i)
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdiv
    rw [Int.cast_sub, sub_eq_zero,hz] at hh
    simpa [Matrix.mulVec,dotProduct,f] using hh
  · intro hu
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
    rw [← RingHom.map_det] at hd
    have hnd : ¬ (p : ℤ) ∣ A.val.det := fun h =>
      hd.ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h)
    have hprime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
    have hc := (hprime.coprime_iff_not_dvd.mpr hnd).symm
    obtain ⟨u,v,huv⟩ := hc.pow_right (n := Finset.univ.sup e)
    apply Finite.surjective_iff_bijective.mp
    intro y
    obtain ⟨x,rfl⟩ := ontoHP y
    let w := u • A.val.adjugate.mulVec x
    refine ⟨reduceHP p e w, ?_⟩
    change actHP A (reduceHP p e w) = _
    rw [actHP_spec, ← sub_eq_zero, ← map_sub,zeroHP]
    intro i
    unfold w
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,Matrix.smul_mulVec,
      Matrix.one_mulVec,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    rw [show u * (A.val.det * x i) - x i = (p : ℤ) ^ Finset.univ.sup e * (-v * x i) by
      linear_combination x i * huv]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Finset.le_sup (Finset.mem_univ i))) _

end Audit.A3110
