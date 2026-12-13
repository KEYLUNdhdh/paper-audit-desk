import Mathlib

set_option autoImplicit false

namespace Audit.A2811

open scoped BigOperators

/-!
Auxiliary definitions and lemmas for the audit of arXiv:2006.12438.

`fv x` is the integer in `[1,n]` corresponding to `x : Fin n`.
-/
def fv {n : ℕ} (x : Fin n) : ℕ := x.val + 1

lemma fv_pos {n : ℕ} (x : Fin n) : 0 < fv x := by
  unfold fv
  omega

lemma fv_le {n : ℕ} (x : Fin n) : fv x ≤ n := by
  unfold fv
  omega

lemma fv_sub_lt {n : ℕ} (x : Fin n) : fv x - 1 < n := by
  have h1 : 0 < fv x := fv_pos x
  have h2 : fv x ≤ n := fv_le x
  omega

lemma fv_inj {n : ℕ} {x y : Fin n} (h : fv x = fv y) : x = y := by
  apply Fin.ext
  unfold fv at h
  omega

/-! ### The bijection between `Fin n` and `ZMod n` given by `x ↦ fv x` -/

lemma fv_zmod_inj {n : ℕ} {x y : Fin n} (h : (fv x : ZMod n) = (fv y : ZMod n)) : x = y := by
  apply fv_inj
  have hsub : ((fv x - 1 : ℕ) : ZMod n) = ((fv y - 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (fv_pos x), Nat.cast_sub (fv_pos y), Nat.cast_one, h]
  have hx : ((fv x - 1 : ℕ) : ZMod n).val = fv x - 1 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (fv_sub_lt x)]
  have hy : ((fv y - 1 : ℕ) : ZMod n).val = fv y - 1 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (fv_sub_lt y)]
  have hv := congrArg ZMod.val hsub
  rw [hx, hy] at hv
  have hpx : 1 ≤ fv x := fv_pos x
  have hpy : 1 ≤ fv y := fv_pos y
  omega

lemma fv_zmod_surj {n : ℕ} (hn : 1 ≤ n) (z : ZMod n) :
    ∃ x : Fin n, (fv x : ZMod n) = z := by
  have hn0 : 0 < n := by omega
  haveI : NeZero n := ⟨by omega⟩
  refine ⟨⟨(z.val + n - 1) % n, Nat.mod_lt _ hn0⟩, ?_⟩
  have h1 : ((z.val + n - 1 : ℕ) : ZMod n) = ((z.val + n : ℕ) : ZMod n) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ z.val + n by omega), Nat.cast_one]
  show ((((z.val + n - 1) % n) + 1 : ℕ) : ZMod n) = z
  rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_mod, h1, Nat.cast_add,
    ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
  ring

noncomputable def finZModEquiv {n : ℕ} (hn : 1 ≤ n) : Fin n ≃ ZMod n :=
  Equiv.ofBijective (fun x => (fv x : ZMod n))
    ⟨fun _ _ h => fv_zmod_inj h, fv_zmod_surj hn⟩

lemma finZModEquiv_apply {n : ℕ} (hn : 1 ≤ n) (x : Fin n) :
    (finZModEquiv hn) x = (fv x : ZMod n) := rfl

lemma finZModEquiv_symm_apply {n : ℕ} (hn : 1 ≤ n) (z : ZMod n) :
    (fv ((finZModEquiv hn).symm z) : ZMod n) = z := by
  conv_rhs => rw [← (finZModEquiv hn).apply_symm_apply z]
  rw [finZModEquiv_apply]

/-! ### The counting function `phiK` -/

def tProd {k n : ℕ} (a : Fin k → Fin n) : ℕ := Finset.univ.prod (fun i => fv (a i))

def tSum {k n : ℕ} (a : Fin k → Fin n) : ℕ := Finset.univ.sum (fun i => fv (a i))

def goodT {k n : ℕ} (a : Fin k → Fin n) : Prop :=
  Nat.Coprime (tProd a) n ∧ Nat.Coprime (tSum a) n

noncomputable def phiK (k n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun a : Fin k → Fin n => goodT a)).card

def zSum {k n : ℕ} (b : Fin k → ZMod n) : ZMod n := Finset.univ.sum (fun i => b i)

def zGood {k n : ℕ} (b : Fin k → ZMod n) : Prop :=
  (∀ i, Nat.Coprime (b i).val n) ∧ Nat.Coprime (zSum b).val n

noncomputable def zT (k n : ℕ) [NeZero n] : Finset (Fin k → ZMod n) := by
  classical
  exact Finset.univ.filter (fun b => zGood b)

lemma coprime_prod_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ) (n : ℕ) :
    Nat.Coprime (s.prod f) n ↔ ∀ i ∈ s, Nat.Coprime (f i) n := by
  classical
  refine ⟨fun h i hi => h.coprime_dvd_left (Finset.dvd_prod_of_mem f hi), ?_⟩
  intro h
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact Nat.Coprime.mul_left (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma coprime_val_mul {n : ℕ} (x y : ZMod n) :
    Nat.Coprime ((x * y).val) n ↔ Nat.Coprime x.val n ∧ Nat.Coprime y.val n := by
  rw [ZMod.val_mul, ZMod.coprime_mod_iff_coprime]
  constructor
  · intro h
    exact ⟨h.coprime_dvd_left (Nat.dvd_mul_right x.val y.val),
      h.coprime_dvd_left (Nat.dvd_mul_left y.val x.val)⟩
  · intro h
    exact Nat.Coprime.mul_left h.1 h.2

lemma goodT_cast {k n : ℕ} {a : Fin k → Fin n} (ha : goodT a) :
    zGood (fun i => (fv (a i) : ZMod n)) := by
  constructor
  · intro i
    have hfac : Nat.Coprime (fv (a i)) n :=
      (coprime_prod_nat Finset.univ (fun i => fv (a i)) n).mp (by simpa [tProd] using ha.1)
        i (Finset.mem_univ i)
    rw [ZMod.val_natCast, ZMod.coprime_mod_iff_coprime]
    exact hfac
  · have hsum : zSum (fun i => (fv (a i) : ZMod n)) = ((tSum a : ℕ) : ZMod n) := by
      rw [zSum, tSum, Nat.cast_sum]
    rw [show (zSum (fun i => (fv (a i) : ZMod n))).val = tSum a % n from by
      rw [hsum, ZMod.val_natCast]]
    rw [ZMod.coprime_mod_iff_coprime]
    exact ha.2

lemma zGood_symm {k n : ℕ} (hn : 1 ≤ n) {b : Fin k → ZMod n} (hb : zGood b) :
    goodT (fun i => (finZModEquiv hn).symm (b i)) := by
  have hcast : ∀ i, (fv ((finZModEquiv hn).symm (b i)) : ZMod n) = b i :=
    fun i => finZModEquiv_symm_apply hn (b i)
  constructor
  · rw [tProd, coprime_prod_nat]
    intro i _
    have h1 : fv ((finZModEquiv hn).symm (b i)) % n = (b i).val := by
      rw [← ZMod.val_natCast, hcast i]
    rw [← ZMod.coprime_mod_iff_coprime, h1]
    exact hb.1 i
  · have hsum : ((tSum (fun i => (finZModEquiv hn).symm (b i)) : ℕ) : ZMod n) = zSum b := by
      rw [tSum, zSum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => hcast i
    rw [show Nat.Coprime (tSum (fun i => (finZModEquiv hn).symm (b i))) n ↔
        Nat.Coprime ((tSum (fun i => (finZModEquiv hn).symm (b i))) % n) n from
      (ZMod.coprime_mod_iff_coprime _ _).symm]
    rw [show (tSum (fun i => (finZModEquiv hn).symm (b i))) % n = (zSum b).val from by
      rw [← hsum, ZMod.val_natCast]]
    exact hb.2

noncomputable def tupleEquiv {k n : ℕ} (hn : 1 ≤ n) :
    {a : Fin k → Fin n // goodT a} ≃ {b : Fin k → ZMod n // zGood b} where
  toFun a := ⟨fun i => (fv (a.1 i) : ZMod n), goodT_cast a.2⟩
  invFun b := ⟨fun i => (finZModEquiv hn).symm (b.1 i), zGood_symm hn b.2⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    show (finZModEquiv hn).symm ((fv (a.1 i) : ZMod n)) = a.1 i
    rw [← finZModEquiv_apply hn]
    exact (finZModEquiv hn).symm_apply_apply (a.1 i)
  right_inv b := by
    apply Subtype.ext
    funext i
    exact finZModEquiv_symm_apply hn (b.1 i)

lemma phiK_eq_zT (k n : ℕ) [NeZero n] : phiK k n = (zT k n).card := by
  classical
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [show phiK k n = Fintype.card {a : Fin k → Fin n // goodT a} from
    (Fintype.card_subtype (fun a : Fin k → Fin n => goodT a)).symm]
  rw [show (zT k n).card = Fintype.card {b : Fin k → ZMod n // zGood b} from by
    rw [zT, Fintype.card_subtype]]
  exact Fintype.card_congr (tupleEquiv hn)

/-! ### The action of the units of `ZMod n` on tuples -/

lemma coprime_of_coprime_val {n : ℕ} [NeZero n] {x : ZMod n} (h : IsUnit x) :
    Nat.Coprime x.val n := by
  have h' : IsUnit ((x.val : ℕ) : ZMod n) := by rwa [ZMod.natCast_zmod_val]
  exact (ZMod.isUnit_iff_coprime x.val n).mp h'

lemma zGood_smul {k n : ℕ} [NeZero n] (u : (ZMod n)ˣ) {b : Fin k → ZMod n} (hb : zGood b) :
    zGood (fun i => (u : ZMod n) * b i) := by
  constructor
  · intro i
    rw [coprime_val_mul]
    exact ⟨coprime_of_coprime_val u.isUnit, hb.1 i⟩
  · have hsum : zSum (fun i => (u : ZMod n) * b i) = (u : ZMod n) * zSum b := by
      rw [zSum, zSum, Finset.mul_sum]
    rw [hsum, coprime_val_mul]
    exact ⟨coprime_of_coprime_val u.isUnit, hb.2⟩

lemma mem_zT_smul {k n : ℕ} [NeZero n] (u : (ZMod n)ˣ) {b : Fin k → ZMod n}
    (hb : b ∈ zT k n) : (fun i => (u : ZMod n) * b i) ∈ zT k n := by
  classical
  rw [zT, Finset.mem_filter] at hb ⊢
  exact ⟨Finset.mem_univ _, zGood_smul u hb.2⟩

lemma castHom_eq_val {n d : ℕ} [NeZero n] (hd : d ∣ n) (x : ZMod n) :
    ZMod.castHom hd (ZMod d) x = ((x.val : ℕ) : ZMod d) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact map_natCast (ZMod.castHom hd (ZMod d)) x.val

/-! ### Fibres of the class map modulo a divisor `d` -/

noncomputable def zFiber (k n d : ℕ) [NeZero n] (hd : d ∣ n) (c : ZMod d) :
    Finset (Fin k → ZMod n) := by
  classical
  exact (zT k n).filter (fun b => ZMod.castHom hd (ZMod d) (zSum b) = c)

lemma zFiber_card_eq (k n d : ℕ) [NeZero n] [NeZero d] (hd : d ∣ n) (c : (ZMod d)ˣ) :
    (zFiber k n d hd (c : ZMod d)).card = (zFiber k n d hd 1).card := by
  classical
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective (m := n) (n := d) hd c
  have hcastu : ZMod.castHom hd (ZMod d) ((u : ZMod n)) = (c : ZMod d) := by
    have h := congrArg (fun w : (ZMod d)ˣ => (w : ZMod d)) hu
    simpa [ZMod.unitsMap_val, ZMod.castHom_apply] using h
  have hsum_inv : ∀ b : Fin k → ZMod n,
      zSum (fun i => ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * b i)
        = ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * zSum b := by
    intro b
    rw [zSum, zSum, Finset.mul_sum]
  have hsum_u : ∀ b : Fin k → ZMod n,
      zSum (fun i => (u : ZMod n) * b i) = (u : ZMod n) * zSum b := by
    intro b
    rw [zSum, zSum, Finset.mul_sum]
  refine Finset.card_bij (fun b _ => fun i => ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * b i) ?_ ?_ ?_
  · intro b hb
    obtain ⟨hbT, hbc⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_filter.mpr ⟨mem_zT_smul (u⁻¹) hbT, ?_⟩
    rw [hsum_inv, map_mul, hbc]
    have hinv : ZMod.castHom hd (ZMod d) (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) * (c : ZMod d) = 1 := by
      rw [← hcastu, ← map_mul, Units.inv_mul, map_one]
    exact hinv
  · intro b₁ hb₁ b₂ hb₂ hab
    funext i
    have h := congrFun hab i
    calc b₁ i = (u : ZMod n) * ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * b₁ i := by
          rw [Units.mul_inv, one_mul]
      _ = (u : ZMod n) * (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * b₁ i) := by rw [mul_assoc]
      _ = (u : ZMod n) * (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * b₂ i) := by rw [h]
      _ = (u : ZMod n) * ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * b₂ i := by rw [mul_assoc]
      _ = b₂ i := by rw [Units.mul_inv, one_mul]
  · intro b hb
    obtain ⟨hbT, hbc⟩ := Finset.mem_filter.mp hb
    refine ⟨fun i => (u : ZMod n) * b i, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨mem_zT_smul u hbT, ?_⟩
      rw [hsum_u, map_mul, hbc, hcastu, mul_one]
    · funext i
      rw [← mul_assoc, Units.inv_mul, one_mul]

noncomputable def zClass (k n d : ℕ) [NeZero n] (hd : d ∣ n)
    (b : Fin k → ZMod n) : (ZMod d)ˣ := by
  classical
  exact if h : b ∈ zT k n then
    (by
      have hgood : zGood b := (Finset.mem_filter.mp h).2
      have hunit : IsUnit (zSum b) := by
        rw [show zSum b = ((zSum b).val : ZMod n) from (ZMod.natCast_zmod_val (zSum b)).symm]
        exact (ZMod.isUnit_iff_coprime (zSum b).val n).mpr hgood.2
      exact (hunit.map (ZMod.castHom hd (ZMod d))).unit)
  else 1

lemma zClass_spec {k n d : ℕ} [NeZero n] {hd : d ∣ n} {b : Fin k → ZMod n}
    (hb : b ∈ zT k n) :
    (zClass k n d hd b : ZMod d) = ZMod.castHom hd (ZMod d) (zSum b) := by
  classical
  unfold zClass
  rw [dif_pos hb]
  exact IsUnit.unit_spec _

lemma zFiber_eq_class_filter {k n d : ℕ} [NeZero n] (hd : d ∣ n) (c : (ZMod d)ˣ) :
    zFiber k n d hd (c : ZMod d) = (zT k n).filter (fun b => zClass k n d hd b = c) := by
  classical
  ext b
  rw [zFiber, Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨hb, hbc⟩
    refine ⟨hb, ?_⟩
    apply Units.ext
    rw [zClass_spec hb]
    exact hbc
  · rintro ⟨hb, hbc⟩
    refine ⟨hb, ?_⟩
    rw [← zClass_spec hb]
    exact congrArg (fun w : (ZMod d)ˣ => (w : ZMod d)) hbc

lemma zT_card_eq_totient_mul (k n d : ℕ) [NeZero n] [NeZero d] (hd : d ∣ n) :
    (zT k n).card = Nat.totient d * (zFiber k n d hd 1).card := by
  classical
  have hpart : (zT k n).card =
      ∑ c : (ZMod d)ˣ, (zFiber k n d hd (c : ZMod d)).card := by
    rw [show (zT k n).card = (Finset.univ : Finset (ZMod d)ˣ).sum
        (fun c => ((zT k n).filter (fun b => zClass k n d hd b = c)).card) from
      Finset.card_eq_sum_card_fiberwise (fun b _ => Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun c _ => by rw [← zFiber_eq_class_filter]
  rw [hpart]
  calc (∑ c : (ZMod d)ˣ, (zFiber k n d hd (c : ZMod d)).card)
      = ∑ _c : (ZMod d)ˣ, (zFiber k n d hd 1).card := by
        exact Finset.sum_congr rfl fun c _ => zFiber_card_eq k n d hd c
    _ = Fintype.card (ZMod d)ˣ * (zFiber k n d hd 1).card := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = Nat.totient d * (zFiber k n d hd 1).card := by
        rw [ZMod.card_units_eq_totient]

/-! ### The Menon-type identity -/

noncomputable def moebConvs (f : ℕ → ℤ) (d : ℕ) : ℤ :=
  d.divisorsAntidiagonal.sum (fun x => ArithmeticFunction.moebius x.1 • f x.2)

lemma moebConvs_smul (f : ℕ → ℤ) (d : ℕ) :
    d.divisorsAntidiagonal.sum (fun x => ArithmeticFunction.moebius x.1 • f x.2)
      = moebConvs f d := rfl

lemma moebius_inversion (f : ℕ → ℤ) {m : ℕ} (hm : 0 < m) :
    m.divisors.sum (fun d => moebConvs f d) = f m := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq
    (f := moebConvs f) (g := f) (R := ℤ)).mpr (fun n _ => moebConvs_smul f n)
  exact h m hm

lemma moebConvs_id {d : ℕ} (hd : 0 < d) :
    moebConvs (fun m => (m : ℤ)) d = (Nat.totient d : ℤ) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq
    (f := fun n => (Nat.totient n : ℤ)) (g := fun n => (n : ℤ)) (R := ℤ)).mp (by
      intro n hn
      rw [← Nat.cast_sum, Nat.sum_totient])
  rw [← moebConvs_smul]
  exact h d hd

noncomputable def menonLHS (k n : ℕ) (f : ℕ → ℤ) : ℚ := by
  classical
  exact ((Finset.univ : Finset (Fin k → Fin n)).filter (fun a => goodT a)).sum
    (fun a => (f (Nat.gcd (tSum a - 1) n) : ℚ))

noncomputable def menonRHS (k n : ℕ) (f : ℕ → ℤ) : ℚ :=
  (phiK k n : ℚ) * n.divisors.sum (fun d => (moebConvs f d : ℚ) / (Nat.totient d : ℚ))

lemma tSum_ge_one {k n : ℕ} (hk : 1 ≤ k) (a : Fin k → Fin n) : 1 ≤ tSum a := by
  have hk' : 0 < k := hk
  have h1 : 1 ≤ fv (a ⟨0, hk'⟩) := fv_pos _
  have h2 : fv (a ⟨0, hk'⟩) ≤ tSum a := by
    refine Finset.single_le_sum (f := fun i => fv (a i)) (fun i _ => ?_) (Finset.mem_univ _)
    omega
  omega

lemma menon_eq_zsum (k n : ℕ) [NeZero n] (hk : 1 ≤ k) (f : ℕ → ℤ) :
    menonLHS k n f = (zT k n).sum (fun b => (f (Nat.gcd ((zSum b - 1)).val n) : ℚ)) := by
  classical
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have key : ∀ a : Fin k → Fin n, goodT a →
      (f (Nat.gcd (tSum a - 1) n) : ℚ)
        = f (Nat.gcd ((zSum (fun i => (fv (a i) : ZMod n)) - 1)).val n) := by
    intro a _
    have hz : zSum (fun i => (fv (a i) : ZMod n)) = ((tSum a : ℕ) : ZMod n) := by
      rw [zSum, tSum, Nat.cast_sum]
    have hone : 1 ≤ tSum a := tSum_ge_one hk a
    have hsub : (zSum (fun i => (fv (a i) : ZMod n)) - 1) = ((tSum a - 1 : ℕ) : ZMod n) := by
      rw [hz, Nat.cast_sub hone, Nat.cast_one]
    have hgcd : Nat.gcd ((zSum (fun i => (fv (a i) : ZMod n)) - 1)).val n
        = Nat.gcd (tSum a - 1) n := by
      rw [hsub, ZMod.val_natCast]
      exact Nat.ModEq.gcd_eq (Nat.mod_modEq (tSum a - 1) n)
    rw [hgcd]
  rw [menonLHS, zT]
  refine Finset.sum_bij
    (fun (a : Fin k → Fin n) (_ : a ∈ Finset.univ.filter (fun a => goodT a)) =>
      fun i => (fv (a i) : ZMod n)) ?_ ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, goodT_cast (Finset.mem_filter.mp ha).2⟩
  · intro a₁ ha₁ a₂ ha₂ hab
    funext i
    exact fv_zmod_inj (congrFun hab i)
  · intro b hb
    obtain ⟨-, hbgood⟩ := Finset.mem_filter.mp hb
    refine ⟨fun i => (finZModEquiv hn).symm (b i), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, zGood_symm hn hbgood⟩
    · funext i
      exact finZModEquiv_symm_apply hn (b i)
  · intro a ha
    exact key a (Finset.mem_filter.mp ha).2

lemma zT_main (k n : ℕ) [NeZero n] (hk : 1 ≤ k) (f : ℕ → ℤ) :
    (zT k n).sum (fun b => (f (Nat.gcd ((zSum b - 1)).val n) : ℚ))
      = (zT k n).card * n.divisors.sum (fun d => (moebConvs f d : ℚ) / (Nat.totient d : ℚ)) := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hstep : ∀ b ∈ zT k n,
      (f (Nat.gcd ((zSum b - 1)).val n) : ℚ)
        = n.divisors.sum (fun d =>
            (if d ∣ Nat.gcd ((zSum b - 1)).val n then (moebConvs f d : ℚ) else 0)) := by
    intro b _
    have hgpos : 0 < Nat.gcd ((zSum b - 1)).val n := Nat.gcd_pos_of_pos_right _ hn
    have hgdiv : Nat.gcd ((zSum b - 1)).val n ∣ n := Nat.gcd_dvd_right _ _
    have hdivs : (Nat.gcd ((zSum b - 1)).val n).divisors
        = n.divisors.filter (fun d => d ∣ Nat.gcd ((zSum b - 1)).val n) := by
      ext d
      rw [Nat.mem_divisors, Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨hd, -⟩
        exact ⟨⟨hd.trans hgdiv, NeZero.ne n⟩, hd⟩
      · rintro ⟨⟨-, -⟩, hdg⟩
        exact ⟨hdg, fun h => hgpos.ne' h⟩
    rw [← moebius_inversion f hgpos, Int.cast_sum, hdivs, Finset.sum_filter]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  have hinner : ∀ d ∈ n.divisors,
      (zT k n).sum (fun b =>
          (if d ∣ Nat.gcd ((zSum b - 1)).val n then (moebConvs f d : ℚ) else 0))
        = (moebConvs f d : ℚ) * ((((zT k n).filter
            (fun b => d ∣ Nat.gcd ((zSum b - 1)).val n)).card : ℕ) : ℚ) := by
    intro d _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hinner]
  have hcard : ∀ d ∈ n.divisors,
      ((((zT k n).filter (fun b => d ∣ Nat.gcd ((zSum b - 1)).val n)).card : ℕ) : ℚ)
        = (zT k n).card / Nat.totient d := by
    intro d hd
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
    haveI : NeZero d := ⟨hd0.ne'⟩
    have hset : (zT k n).filter (fun b => d ∣ Nat.gcd ((zSum b - 1)).val n)
        = zFiber k n d hdn 1 := by
      ext b
      rw [Finset.mem_filter, zFiber, Finset.mem_filter]
      constructor
      · rintro ⟨hb, hdvd⟩
        refine ⟨hb, ?_⟩
        have h1 : d ∣ (zSum b - 1).val := hdvd.trans (Nat.gcd_dvd_left _ _)
        have h2 : ZMod.castHom hdn (ZMod d) (zSum b - 1) = 0 := by
          rw [castHom_eq_val, ZMod.natCast_eq_zero_iff]
          exact h1
        rw [show zSum b = (zSum b - 1) + 1 by ring, map_add, h2, zero_add, map_one]
      · rintro ⟨hb, hc⟩
        refine ⟨hb, ?_⟩
        have h2 : ZMod.castHom hdn (ZMod d) (zSum b - 1) = 0 := by
          rw [show zSum b - 1 = zSum b + (-1) by ring, map_add, map_neg, hc, map_one]
          simp
        rw [castHom_eq_val, ZMod.natCast_eq_zero_iff] at h2
        exact Nat.dvd_gcd h2 hdn
    rw [hset]
    have hmul : (zT k n).card = Nat.totient d * (zFiber k n d hdn 1).card :=
      zT_card_eq_totient_mul k n d hdn
    have hT : ((zT k n).card : ℚ)
        = (Nat.totient d : ℚ) * ((zFiber k n d hdn 1).card : ℚ) := by
      rw [hmul]
      push_cast
      ring
    have hφ : (Nat.totient d : ℚ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      exact Nat.totient_eq_zero.not.mpr hd0.ne'
    rw [hT]
    field_simp
  rw [Finset.sum_congr rfl fun d hd => by rw [hcard d hd]]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring

/-! ### Statements of the claims -/

noncomputable def prodTerm1 (p k : ℕ) : ℚ :=
  (Finset.range k).sum (fun i => (-1 : ℚ) ^ i / ((p : ℚ) - 1) ^ i)

noncomputable def prodTerm2 (p k : ℕ) : ℚ :=
  (1 - 1 / (p : ℚ)) * ((1 - 1 / (p : ℚ)) ^ k - (-1 : ℚ) ^ k / (p : ℚ) ^ k)

def claim_1 : Prop := ∀ k n : ℕ, 1 ≤ k →
  ((phiK k n : ℚ) = (Nat.totient n : ℚ) ^ k * n.primeFactors.prod (fun p => prodTerm1 p k)) ∧
  ((phiK k n : ℚ) = (n : ℚ) ^ k * n.primeFactors.prod (fun p => prodTerm2 p k))

def claim_4 : Prop := ∀ k n : ℕ, 1 ≤ k → ∀ f : ℕ → ℤ,
  menonLHS k n f = menonRHS k n f

noncomputable def corSum (k n : ℕ) : ℕ := by
  classical
  exact Finset.univ.sum (fun a : Fin k → Fin n => if goodT a then Nat.gcd (tSum a - 1) n else 0)

def claim_5 : Prop := ∀ k n : ℕ, 1 ≤ k → corSum k n = phiK k n * n.divisors.card

/-! ### Proofs -/

theorem prove_claim_4 : claim_4 := by
  intro k n hk f
  by_cases hn : n = 0
  · subst hn
    haveI : IsEmpty (Fin k → Fin 0) := ⟨fun g => Fin.elim0 (g ⟨0, by omega⟩)⟩
    simp [menonLHS, menonRHS, phiK]
  · haveI : NeZero n := ⟨hn⟩
    rw [menonRHS, menon_eq_zsum k n hk f, phiK_eq_zT k n, zT_main k n hk f]

lemma corSum_cast (k n : ℕ) :
    ((corSum k n : ℕ) : ℚ) = menonLHS k n (fun m => (m : ℤ)) := by
  classical
  have h1 : ((corSum k n : ℕ) : ℚ)
      = Finset.univ.sum (fun a : Fin k → Fin n =>
          (if goodT a then ((Nat.gcd (tSum a - 1) n : ℤ) : ℚ) else 0)) := by
    rw [corSum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  have h2 : menonLHS k n (fun m => (m : ℤ))
      = Finset.univ.sum (fun a : Fin k → Fin n =>
          (if goodT a then ((Nat.gcd (tSum a - 1) n : ℤ) : ℚ) else 0)) := by
    rw [menonLHS, Finset.sum_filter]
  rw [h1, h2]

lemma menonRHS_id (k n : ℕ) :
    menonRHS k n (fun m => (m : ℤ)) = (phiK k n : ℚ) * (n.divisors.card : ℚ) := by
  classical
  rw [menonRHS]
  congr 1
  have hterm : ∀ d ∈ n.divisors,
      (moebConvs (fun m => (m : ℤ)) d : ℚ) / (Nat.totient d : ℚ) = 1 := by
    intro d hd
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hd).2
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn0)
    have hφ : (Nat.totient d : ℚ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      exact Nat.totient_eq_zero.not.mpr hd0.ne'
    rw [moebConvs_id hd0]
    push_cast
    field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem prove_claim_5 : claim_5 := by
  intro k n hk
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_mul, corSum_cast k n, prove_claim_4 k n hk (fun m => (m : ℤ)), menonRHS_id k n]

end Audit.A2811
