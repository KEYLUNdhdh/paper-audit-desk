import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485

open Finset
open scoped BigOperators ArithmeticFunction

/- The integers 1 through n represent all residues once, including n = 1. -/
theorem residues (n : ℕ) [NeZero n] (f : ZMod n → ℂ) :
    ∑ a ∈ Ioc 0 n, f a = ∑ x, f x := by
  have hn := NeZero.pos n
  refine sum_bij (fun a _ => (a : ZMod n)) (by simp) ?_ ?_ (by simp)
  · intro a ha b hb h
    rw [mem_Ioc] at ha hb
    have h' : ((a - 1 : ℕ) : ZMod n) = ((b - 1 : ℕ) : ZMod n) := by
      rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_sub (by omega : 1 ≤ b), h]
    have h'' := congrArg ZMod.val h'
    rw [ZMod.val_natCast_of_lt (by omega : a - 1 < n),
      ZMod.val_natCast_of_lt (by omega : b - 1 < n)] at h''
    omega
  · intro b _
    have hb := ZMod.val_lt b
    by_cases h : b.val = 0
    · refine ⟨n, mem_Ioc.mpr ⟨hn, le_rfl⟩, ?_⟩
      have e := ZMod.natCast_zmod_val b
      rw [h, Nat.cast_zero] at e
      simpa using e
    · exact ⟨b.val, mem_Ioc.mpr ⟨by omega, hb.le⟩, ZMod.natCast_zmod_val b⟩

theorem multiples {n d : ℕ} (hd : 0 < d) (_h : d ∣ n) (f : ℕ → ℂ) :
    ∑ a ∈ Ioc 0 n with d ∣ a, f a = ∑ j ∈ Ioc 0 (n / d), f (d * j) := by
  symm
  refine sum_bij (fun j _ => d * j) ?_ ?_ ?_ (by simp)
  · intro j hj
    rw [mem_Ioc] at hj
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hd hj.1,
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hj.2⟩, dvd_mul_right d j⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hd he
  · intro a ha
    obtain ⟨ha, da⟩ := mem_filter.mp ha
    rw [mem_Ioc] at ha
    refine ⟨a / d, mem_Ioc.mpr ⟨?_, Nat.div_le_div_right ha.2⟩, Nat.mul_div_cancel' da⟩
    exact Nat.div_pos (Nat.le_of_dvd ha.1 da) hd

noncomputable def conv (F : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℂ) * F x.2

theorem invert (F : ℕ → ℂ) {n : ℕ} (hn : 0 < n) :
    ∑ e ∈ n.divisors, conv F e = F n :=
  (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := conv F) (g := F)).mpr
    (fun _ _ => rfl) n hn

theorem conv_id {n : ℕ} (hn : 0 < n) :
    conv (fun x => (x : ℂ)) n = n.totient := by
  refine (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun x => (x.totient : ℂ)) (g := fun x => (x : ℂ))).mp ?_ n hn
  intro m _
  exact_mod_cast Nat.sum_totient m

theorem divisors_in {N g : ℕ} (hN : 0 < N) (hg : g ∣ N) :
    g.divisors = N.divisors.filter (fun e => e ∣ g) := by
  have hg0 := Nat.pos_of_dvd_of_pos hg hN
  ext e
  simp only [Nat.mem_divisors, mem_filter, hN.ne', hg0.ne', ne_eq, not_false_eq_true, and_true]
  exact ⟨fun h => ⟨h.trans hg, h⟩, And.right⟩

theorem mob_indicator (a : ℕ) {n : ℕ} (_hn : 0 < n) :
    (∑ δ ∈ (a.gcd n).divisors, (ArithmeticFunction.moebius δ : ℂ)) =
      if a.Coprime n then 1 else 0 := by
  have H := congrArg (fun f : ArithmeticFunction ℤ => f (a.gcd n))
    ArithmeticFunction.moebius_mul_coe_zeta
  change (_ * _ : ArithmeticFunction ℤ) _ = _ at H
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at H
  rw [← Int.cast_sum, H]
  simp [Nat.coprime_iff_gcd_eq_one]

noncomputable def unitSum (n : ℕ) (f : ℕ → ℂ) :=
  ∑ a ∈ Ioc 0 n with a.Coprime n, f a

theorem sieve {n : ℕ} (hn : 0 < n) (f : ℕ → ℂ) :
    unitSum n f =
      ∑ δ ∈ n.divisors, (ArithmeticFunction.moebius δ : ℂ) *
        ∑ j ∈ Ioc 0 (n / δ), f (δ * j) := by
  unfold unitSum
  rw [sum_filter]
  calc
    _ = ∑ a ∈ Ioc 0 n, (∑ δ ∈ (a.gcd n).divisors,
            (ArithmeticFunction.moebius δ : ℂ)) * f a := by
          apply sum_congr rfl
          intro a _
          rw [mob_indicator a hn, ite_mul, one_mul, zero_mul]
    _ = ∑ a ∈ Ioc 0 n, ∑ δ ∈ n.divisors,
            (ArithmeticFunction.moebius δ : ℂ) * (if δ ∣ a then f a else 0) := by
          apply sum_congr rfl
          intro a _
          rw [divisors_in hn (Nat.gcd_dvd_right a n), sum_filter, sum_mul]
          apply sum_congr rfl
          intro δ hδ
          simp [Nat.dvd_gcd_iff, (Nat.mem_divisors.mp hδ).1, mul_ite]
    _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro δ hδ
          rw [← mul_sum, ← sum_filter, multiples (Nat.pos_of_mem_divisors hδ)
            (Nat.mem_divisors.mp hδ).1]

noncomputable def plane (d e : ℕ) (r s : ℤ) (a : ℕ) : ℂ :=
  if (a : ZMod d) = r ∧ (a : ZMod e) = s then 1 else 0

def claim_1 : Prop := ∀ n d e : ℕ, 0 < n → d ∣ n → e ∣ n → ∀ r s : ℤ,
  unitSum n (plane d e r s) =
    (∑ a ∈ (Ioc 0 n : Finset ℕ) with ((a : ℕ) : ZMod d) = r ∧ (a : ZMod e) = s,
      ∑ δ ∈ (a.gcd n).divisors, (ArithmeticFunction.moebius δ : ℂ)) ∧
  unitSum n (plane d e r s) =
    ∑ δ ∈ n.divisors, (ArithmeticFunction.moebius δ : ℂ) *
      ∑ j ∈ Ioc 0 (n / δ), plane d e r s (δ * j)

theorem prove_claim_1 : claim_1 := by
  intro n d e hn hd he r s
  refine ⟨?_, sieve hn _⟩
  unfold unitSum
  rw [sum_filter, sum_filter]
  apply sum_congr rfl
  intro a _
  rw [mob_indicator a hn]
  unfold plane
  split_ifs <;> rfl

theorem uniform {N q : ℕ} (hN : 0 < N) (h : q ∣ N) (t : ZMod q) :
    (∑ j ∈ Ioc 0 N, if (j : ZMod q) = t then (1 : ℂ) else 0) = ((N / q : ℕ) : ℂ) := by
  have hq := Nat.pos_of_dvd_of_pos h hN
  let _ : NeZero N := ⟨hN.ne'⟩
  let _ : NeZero q := ⟨hq.ne'⟩
  let f := ZMod.castHom h (ZMod q)
  let v : ZMod N := t.val
  have hv : f v = t := by simp [v]
  have Z : (∑ j ∈ Ioc 0 N, if (j : ZMod q) = 0 then (1 : ℂ) else 0) =
      ((N / q : ℕ) : ℂ) := by
    simp_rw [ZMod.natCast_eq_zero_iff]
    rw [← sum_filter, multiples hq h]
    simp
  have H (a : ZMod q) :
      (∑ j ∈ Ioc 0 N, if (j : ZMod q) = a then (1 : ℂ) else 0) =
        ∑ x : ZMod N, if f x = a then (1 : ℂ) else 0 := by
    simpa only [map_natCast] using residues N (fun x => if f x = a then 1 else 0)
  rw [← Z, H, H]
  symm
  refine Fintype.sum_equiv (Equiv.addRight v) _ _ ?_
  intro x
  simp [hv]

noncomputable def singleSum (n q : ℕ) (r : ZMod q) :=
  unitSum n (fun a => if (a : ZMod q) = r then 1 else 0)

theorem sieve_inner {n q δ : ℕ} (hn : 0 < n) (hq : q ∣ n) (hδ : δ ∣ n)
    {r : ZMod q} (hr : IsUnit r) :
    (∑ j ∈ Ioc 0 (n / δ), if ((δ * j : ℕ) : ZMod q) = r then (1 : ℂ) else 0) =
      if δ.Coprime q then (((n / δ) / q : ℕ) : ℂ) else 0 := by
  have hd := Nat.pos_of_dvd_of_pos hδ hn
  by_cases hc : δ.Coprime q
  · rw [ite_eq_left hc]
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime δ q).mpr hc
    have H : q ∣ n / δ := hc.symm.dvd_of_dvd_mul_left
      (by rw [Nat.mul_div_cancel' hδ]; exact hq)
    rw [← uniform (Nat.div_pos (Nat.le_of_dvd hn hδ) hd) H (↑u⁻¹ * r)]
    apply sum_congr rfl
    intro j _
    rw [Nat.cast_mul, ← hu]
    have eq : ((u : ZMod q) * j = r) ↔ (j : ZMod q) = ↑u⁻¹ * r := by
      constructor
      · intro h
        rw [← h, Units.inv_mul_cancel_left]
      · intro h
        rw [h, Units.mul_inv_cancel_left]
    simp only [eq]
  · rw [ite_eq_right hc]
    apply sum_eq_zero
    intro j _
    rw [ite_eq_right]
    intro h
    rw [Nat.cast_mul] at h
    rw [← h] at hr
    exact hc ((ZMod.isUnit_iff_coprime _ _).mp (isUnit_of_mul_isUnit_left hr))

theorem single_const {n q : ℕ} (hn : 0 < n) (hq : q ∣ n) {r : ZMod q} (hr : IsUnit r) :
    singleSum n q r = singleSum n q 1 := by
  unfold singleSum
  rw [sieve hn, sieve hn]
  apply sum_congr rfl
  intro δ hδ
  rw [sieve_inner hn hq (Nat.mem_divisors.mp hδ).1 hr,
      sieve_inner hn hq (Nat.mem_divisors.mp hδ).1 isUnit_one]

theorem single_count {n q : ℕ} (hn : 0 < n) (hq : q ∣ n) {r : ZMod q} (hr : IsUnit r) :
    singleSum n q r = (n.totient : ℂ) / q.totient := by
  have hq0 := Nat.pos_of_dvd_of_pos hq hn
  let _ : NeZero q := ⟨hq0.ne'⟩
  have T : ∑ u : (ZMod q)ˣ, singleSum n q u = (n.totient : ℂ) := by
    unfold singleSum unitSum
    rw [sum_comm]
    calc
      _ = ∑ a ∈ Ioc 0 n with a.Coprime n, (1 : ℂ) := by
        apply sum_congr rfl
        intro a ha
        have ha' := (mem_filter.mp ha).2.of_dvd_right hq
        obtain ⟨v, hv⟩ := (ZMod.isUnit_iff_coprime a q).mpr ha'
        rw [← hv]
        simp [Units.val_inj]
      _ = _ := by
        have he : Ioc 0 n = Ico 1 (1+n) := by ext; simp; omega
        rw [he]
        simp_rw [Nat.coprime_comm (m := n)]
        simp [Nat.filter_coprime_Ico_eq_totient]
  have H (u : (ZMod q)ˣ) : singleSum n q u = singleSum n q r :=
    (single_const hn hq u.isUnit).trans (single_const hn hq hr).symm
  simp_rw [H] at T
  rw [sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_comm] at T
  exact (eq_div_iff (by exact_mod_cast (Nat.totient_pos.mpr hq0).ne')).mpr T

theorem prime_residue (d : ℕ) (r : ℤ) :
    IsUnit (r : ZMod d) ↔ r.natAbs.Coprime d := by
  rw [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm, Int.isCoprime_iff_gcd_eq_one]
  simp [Int.gcd, Nat.coprime_iff_gcd_eq_one]

theorem reduce_cast {d g : ℕ} (h : g ∣ d) {a : ℕ} {r : ℤ}
    (ha : (a : ZMod d) = r) : (a : ZMod g) = r := by
  simpa only [map_natCast, map_intCast] using congrArg (ZMod.castHom h (ZMod g)) ha

theorem unit_condition {n d : ℕ} {a : ℕ} {r : ℤ} (h : d ∣ n) (ha : a.Coprime n)
    (hr : (a : ZMod d) = r) : r.natAbs.Coprime d := by
  rw [← prime_residue, ← hr, ZMod.isUnit_iff_coprime]
  exact ha.of_dvd_right h

theorem compat {d e : ℕ} {a : ℕ} {r s : ℤ}
    (hr : (a : ZMod d) = r) (hs : (a : ZMod e) = s) :
    ((d.gcd e : ℕ) : ℤ) ∣ r - s :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub s r (d.gcd e)).mp
    ((reduce_cast (Nat.gcd_dvd_right d e) hs).symm.trans
      (reduce_cast (Nat.gcd_dvd_left d e) hr))

theorem merge {d e : ℕ} [NeZero d] [NeZero e] {r s : ℤ}
    (h : ((d.gcd e : ℕ) : ℤ) ∣ r - s) :
    ∃ a : ℕ, (a : ZMod d) = r ∧ (a : ZMod e) = s := by
  let x := (r : ZMod d).val
  let y := (s : ZMod e).val
  have hx : (x : ZMod d) = r := ZMod.natCast_zmod_val _
  have hy : (y : ZMod e) = s := ZMod.natCast_zmod_val _
  have hu : x ≡ y [MOD d.gcd e] := by
    rw [← ZMod.natCast_eq_natCast_iff, reduce_cast (Nat.gcd_dvd_left d e) hx,
      reduce_cast (Nat.gcd_dvd_right d e) hy, eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact h
  obtain ⟨c, cd, ce⟩ := Nat.chineseRemainder' hu
  exact ⟨c, ((ZMod.natCast_eq_natCast_iff ..).mpr cd).trans hx,
    ((ZMod.natCast_eq_natCast_iff ..).mpr ce).trans hy⟩

theorem factor_phi {d e : ℕ} (hd : 0 < d) (he : 0 < e) (x : ℂ) :
    x / ((d * e).totient : ℂ) * d.gcd e = x / ((d.lcm e).totient : ℂ) := by
  have gg : d.gcd e ∣ d.lcm e := (Nat.gcd_dvd_left d e).trans (Nat.dvd_lcm_left d e)
  have nz : ((d.gcd e : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_left e hd).ne'
  have nz' : ((d.lcm e).totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.lcm_pos hd he)).ne'
  rw [← Nat.gcd_mul_lcm d e, Nat.totient_mul_of_dvd gg, Nat.cast_mul]
  field_simp

def claim_2 : Prop := ∀ n d e : ℕ, 0 < n → d ∣ n → e ∣ n → ∀ r s : ℤ,
  unitSum n (plane d e r s) =
    if r.natAbs.Coprime d ∧ s.natAbs.Coprime e ∧ ((d.gcd e : ℕ) : ℤ) ∣ r - s then
      (n.totient : ℂ) / (d * e).totient * d.gcd e else 0

theorem prove_claim_2 : claim_2 := by
  intro n d e hn hd he r s
  have hd0 := Nat.pos_of_dvd_of_pos hd hn
  have he0 := Nat.pos_of_dvd_of_pos he hn
  let _ : NeZero d := ⟨hd0.ne'⟩
  let _ : NeZero e := ⟨he0.ne'⟩
  split_ifs with h
  · obtain ⟨hr, hs, h⟩ := h
    obtain ⟨c, cd, ce⟩ := merge h
    have hc : IsUnit (c : ZMod (d.lcm e)) := by
      rw [ZMod.isUnit_iff_coprime]
      apply Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul d e)
      rw [Nat.coprime_mul_iff_right, ← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime,
        cd, ce, prime_residue, prime_residue]
      exact ⟨hr, hs⟩
    rw [factor_phi hd0 he0, ← single_count hn (Nat.lcm_dvd hd he) hc]
    unfold singleSum unitSum
    apply sum_congr rfl
    intro a _
    unfold plane
    simp only [← cd, ← ce, ZMod.natCast_eq_natCast_iff, Nat.modEq_and_modEq_iff_modEq_lcm]
  · apply sum_eq_zero
    intro a ha
    have hc := (mem_filter.mp ha).2
    apply ite_eq_right
    rintro ⟨h₁,h₂⟩
    exact h ⟨unit_condition hd hc h₁, unit_condition he hc h₂, compat h₁ h₂⟩

noncomputable def fiber {n : ℕ} (χ : DirichletCharacter ℂ n) (e : ℕ) (s : ℤ) :=
  ∑ a ∈ Ioc 0 n, if (a : ZMod e) = s then χ a else 0

theorem fiber_reindex {n e : ℕ} [NeZero n] (he : e ∣ n)
    (χ : DirichletCharacter ℂ n) (s : ℤ) :
    fiber χ e s = ∑ x : ZMod n, if ZMod.castHom he (ZMod e) x = s then χ x else 0 := by
  simpa only [fiber, map_natCast] using residues n
    (fun x => if ZMod.castHom he (ZMod e) x = s then χ x else 0)

def claim_3 : Prop := ∀ n : ℕ, 0 < n → ∀ χ : DirichletCharacter ℂ n, χ.IsPrimitive →
  ∀ e : ℕ, e ∣ n → e < n → ∀ s : ℤ, fiber χ e s = 0

theorem prove_claim_3 : claim_3 := by
  intro n hn χ hp e he hlt s
  let _ : NeZero n := ⟨hn.ne'⟩
  by_contra hne
  have H : χ.FactorsThrough e := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap he]
    intro u hu
    rw [MonoidHom.mem_ker, ← Units.val_inj, MulChar.coe_toUnitHom, Units.val_one]
    have hv : ZMod.castHom he (ZMod e) (u : ZMod n) = 1 := by
      rw [MonoidHom.mem_ker, ← Units.val_inj, Units.val_one, ZMod.unitsMap_def,
        Units.coe_map] at hu
      exact hu
    apply mul_right_cancel₀ hne
    rw [one_mul, fiber_reindex he, mul_sum]
    refine Fintype.sum_equiv (Units.mulLeft u) _ _ ?_
    intro x
    change _ = if ZMod.castHom he (ZMod e) (↑u * x) = s then χ (↑u * x) else 0
    rw [map_mul, hv, one_mul, map_mul, mul_ite, mul_zero]
  have h := χ.conductor_dvd_of_mem_conductorSet H
  rw [show χ.conductor = n from hp] at h
  exact hlt.not_ge (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos he hn) h)

theorem sel {d : ℕ} [NeZero d] (ψ : DirichletCharacter ℂ d) (x : ZMod d) :
    (∑ r ∈ Ioc 0 d, if (r : ZMod d) = x then ψ r else 0) = ψ x := by
  simpa using residues d (fun r => if r = x then ψ r else 0)

theorem group_fiber {n : ℕ} (hn : 0 < n) (χ : DirichletCharacter ℂ n)
    (e : ℕ) (s : ℤ) :
    fiber χ e s = ∑ r ∈ Ioc 0 χ.conductor, χ.primitiveCharacter r *
      unitSum n (plane χ.conductor e r s) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  unfold fiber unitSum
  simp_rw [sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro a _
  by_cases ha : a.Coprime n
  · have H : χ.primitiveCharacter a = χ a := by
      simpa only [Int.cast_natCast] using
        χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr ha)
    by_cases h : (a : ZMod e) = s
    · rw [ite_eq_left h, ← H]
      symm
      refine Eq.trans ?_ (sel χ.primitiveCharacter a)
      apply sum_congr rfl
      intro r _
      simp [plane, ha, h, eq_comm]
    · simp [plane, h]
  · have H : χ a = 0 := MulChar.map_nonunit χ
      (mt (ZMod.isUnit_iff_coprime a n).mp ha)
    simp [H, ha]

theorem reduce_fiber {n e : ℕ} (hn : 0 < n) (he : e ∣ n)
    (χ : DirichletCharacter ℂ n) (s : ℤ) :
    fiber χ e s = if s.natAbs.Coprime e then
      ((n.totient : ℂ) / (χ.conductor * e).totient * χ.conductor.gcd e) *
        fiber χ.primitiveCharacter (χ.conductor.gcd e) s else 0 := by
  rw [group_fiber hn]
  by_cases h : s.natAbs.Coprime e
  · rw [ite_eq_left h]
    unfold fiber
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    rw [prove_claim_2 n χ.conductor e hn χ.conductor_dvd_level he r s]
    have H : ((χ.conductor.gcd e : ℕ) : ℤ) ∣ (r : ℤ) - s ↔
        (r : ZMod (χ.conductor.gcd e)) = s := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, eq_comm]
    by_cases hr : r.Coprime χ.conductor
    · simp only [Int.natAbs_natCast, H]
      by_cases hg : (r : ZMod (χ.conductor.gcd e)) = s
      · rw [ite_eq_left ⟨hr, h, hg⟩, ite_eq_left hg, mul_comm]
      · rw [ite_eq_right (fun t => hg t.2.2), ite_eq_right hg, mul_zero, mul_zero]
    · have heq : χ.primitiveCharacter r = 0 :=
        MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime r χ.conductor).mp hr)
      simp [heq]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro r _
    rw [prove_claim_2 n χ.conductor e hn χ.conductor_dvd_level he r s]
    simp [h]

def claim_4 : Prop := ∀ n : ℕ, 0 < n → ∀ χ : DirichletCharacter ℂ n,
  ∀ e : ℕ, e ∣ n → ∀ s : ℤ, fiber χ e s =
    if χ.conductor ∣ e ∧ s.natAbs.Coprime e then
      (n.totient : ℂ) / e.totient * χ.primitiveCharacter s else 0

theorem prove_claim_4 : claim_4 := by
  intro n hn χ e he s
  have hd := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hn
  let _ : NeZero χ.conductor := ⟨hd.ne'⟩
  rw [reduce_fiber hn he]
  by_cases hs : s.natAbs.Coprime e
  · rw [ite_eq_left hs]
    by_cases h : χ.conductor ∣ e
    · rw [ite_eq_left ⟨h, hs⟩, factor_phi hd (Nat.pos_of_dvd_of_pos he hn),
        Nat.lcm_eq_right h, Nat.gcd_eq_left h]
      exact congrArg _ (sel χ.primitiveCharacter (s : ZMod χ.conductor))
    · have lt : χ.conductor.gcd e < χ.conductor :=
        lt_of_le_of_ne (Nat.gcd_le_left e hd) (mt Nat.gcd_eq_left_iff_dvd.mp h)
      rw [prove_claim_3 _ hd _ χ.primitiveCharacter_isPrimitive _
        (Nat.gcd_dvd_left _ _) lt, mul_zero, ite_eq_right (fun t => h t.1)]
  · simp [hs]

noncomputable def additive (n : ℕ) (w : ℤ) (b : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * w * b / n)

theorem add_orth {n : ℕ} (hn : 0 < n) (w : ℤ) :
    (∑ b ∈ Ioc 0 n, additive n w b) =
      if (n : ℤ) ∣ w then (n : ℂ) else 0 := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have H (b : ℕ) : additive n w b = ZMod.stdAddChar ((b : ZMod n) * (w : ZMod n)) := by
    have h : (b : ZMod n) * (w : ZMod n) = ((w * b : ℤ) : ZMod n) := by simp [mul_comm]
    rw [h, ZMod.stdAddChar_coe]
    simp only [additive, Int.cast_mul, Int.cast_natCast, mul_assoc]
  simp_rw [H]
  rw [residues n (fun b => ZMod.stdAddChar (b * (w : ZMod n))), AddChar.sum_mulShift _
    (ZMod.isPrimitive_stdAddChar n)]
  simp only [ZMod.card, ZMod.intCast_zmod_eq_zero_iff_dvd, apply_ite Nat.cast, Nat.cast_zero]

def claim_5 : Prop := ∀ n : ℕ, 0 < n → ∀ e : ℕ, e ∣ n → ∀ w : ℤ,
  (∑ b ∈ Ioc 0 n with e ∣ b, additive n w b) =
    (∑ c ∈ Ioc 0 (n / e), additive (n / e) w c) ∧
  (∑ c ∈ Ioc 0 (n / e), additive (n / e) w c) =
    if ((n / e : ℕ) : ℤ) ∣ w then ((n / e : ℕ) : ℂ) else 0

theorem prove_claim_5 : claim_5 := by
  intro n hn e he w
  have he0 := Nat.pos_of_dvd_of_pos he hn
  have hq := Nat.div_pos (Nat.le_of_dvd hn he) he0
  refine ⟨?_, add_orth hq w⟩
  rw [multiples he0 he]
  apply sum_congr rfl
  intro c _
  unfold additive
  apply congrArg Complex.exp
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he0.ne'
  have heq : (n : ℂ) = (e : ℂ) * ((n / e : ℕ) : ℂ) := by exact_mod_cast (Nat.mul_div_cancel' he).symm
  rw [heq, Nat.cast_mul]
  have hq' : ((n / e : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp

def box (n m : ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset (fun _ => Ioc 0 n)

def joint {m k : ℕ} (n : ℕ) (s : Fin m → ℤ) (a : Fin m → ℕ) (b : Fin k → ℕ) :=
  n.gcd ((univ.gcd (fun j => ((a j : ℤ) - s j).natAbs)).gcd (univ.gcd b))

noncomputable def limitGcd {n m k : ℕ} (χ : Fin m → DirichletCharacter ℂ n) (w : Fin k → ℤ) :=
  Nat.gcd (univ.gcd (fun j => n / (χ j).conductor)) (univ.gcd fun l => (w l).natAbs)

noncomputable def total {n m k : ℕ} (F : ℕ → ℂ) (s : Fin m → ℤ)
    (χ : Fin m → DirichletCharacter ℂ n) (w : Fin k → ℤ) : ℂ :=
  ∑ a ∈ box n m, ∑ b ∈ box n k,
    F (joint n s a b) * (∏ j, χ j (a j)) * ∏ l, additive n (w l) (b l)

theorem shift_dvd (a e : ℕ) (s : ℤ) :
    e ∣ ((a : ℤ) - s).natAbs ↔ (a : ZMod e) = s := by
  rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs, ← ZMod.intCast_eq_intCast_iff_dvd_sub,
    Int.cast_natCast, eq_comm]

theorem joint_dvd {n m k e : ℕ} (he : e ∣ n) (s : Fin m → ℤ) (a : Fin m → ℕ)
    (b : Fin k → ℕ) :
    e ∣ joint n s a b ↔ (∀ j, (a j : ZMod e) = s j) ∧ ∀ l, e ∣ b l := by
  simp only [joint, Nat.dvd_gcd_iff, he, true_and, Finset.dvd_gcd_iff, mem_univ,
    forall_const, shift_dvd]

theorem expand {n m k : ℕ} (hn : 0 < n) (F : ℕ → ℂ) (s : Fin m → ℤ)
    (χ : Fin m → DirichletCharacter ℂ n) (w : Fin k → ℤ) (a : Fin m → ℕ) (b : Fin k → ℕ) :
    F (joint n s a b) * (∏ j, χ j (a j)) * (∏ l, additive n (w l) (b l)) =
      ∑ e ∈ n.divisors, conv F e *
        (∏ j, if (a j : ZMod e) = s j then χ j (a j) else 0) *
        ∏ l, if e ∣ b l then additive n (w l) (b l) else 0 := by
  have h : joint n s a b ∣ n := Nat.gcd_dvd_left _ _
  rw [← invert F (Nat.pos_of_dvd_of_pos h hn), divisors_in hn h, sum_filter,
    sum_mul, sum_mul]
  apply sum_congr rfl
  intro e he
  rw [Fintype.prod_ite_zero, Fintype.prod_ite_zero]
  simp only [joint_dvd (Nat.dvd_of_mem_divisors he)]
  split_ifs <;> simp_all

theorem separate {n m k : ℕ} (hn : 0 < n) (F : ℕ → ℂ) (s : Fin m → ℤ)
    (χ : Fin m → DirichletCharacter ℂ n) (w : Fin k → ℤ) :
    total F s χ w =
    ∑ e ∈ n.divisors, conv F e * (∏ j, fiber (χ j) e (s j)) *
      ∏ l, ∑ b ∈ Ioc 0 n with e ∣ b, additive n (w l) b := by
  unfold total
  simp_rw [expand hn F s χ w]
  rw [sum_comm]
  conv_lhs =>
    enter [2, b]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  unfold fiber box
  simp_rw [sum_filter]
  rw [prod_univ_sum, prod_univ_sum, mul_sum]
  apply sum_congr rfl
  intro b _
  rw [mul_sum, sum_mul]

noncomputable def pval {n m : ℕ} (s : Fin m → ℤ)
    (χ : Fin m → DirichletCharacter ℂ n) : ℂ :=
  ∏ j, (χ j).primitiveCharacter (s j)

theorem limit_dvd_n {n m k : ℕ} (hm : 0 < m)
    (χ : Fin m → DirichletCharacter ℂ n) (w : Fin k → ℤ) :
    limitGcd χ w ∣ n := by
  let i : Fin m := ⟨0,hm⟩
  exact dvd_trans (Nat.gcd_dvd_left _ _) (dvd_trans (Finset.gcd_dvd (mem_univ i))
    (Nat.div_dvd_of_dvd (χ i).conductor_dvd_level))

theorem limit_test {n m k e : ℕ} (he : e ∣ n)
    (s : Fin m → ℤ) (χ : Fin m → DirichletCharacter ℂ n) (w : Fin k → ℤ) :
    ((e ∣ limitGcd χ w) ∧ (∏ j, s j).natAbs.Coprime (n / e)) ↔
      (∀ j, (χ j).conductor ∣ n / e ∧ (s j).natAbs.Coprime (n / e)) ∧
        ∀ l, (e : ℤ) ∣ w l := by
  have H (j : Fin m) : e ∣ n / (χ j).conductor ↔ (χ j).conductor ∣ n / e := by
    rw [Nat.dvd_div_iff_mul_dvd (χ j).conductor_dvd_level,
      Nat.dvd_div_iff_mul_dvd he, mul_comm]
  have K (l : Fin k) : e ∣ (w l).natAbs ↔ (e : ℤ) ∣ w l := by
    rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  simp only [limitGcd, Nat.dvd_gcd_iff, Finset.dvd_gcd_iff, mem_univ, forall_const,
    H, K, Int.natAbs_prod, Nat.coprime_prod_left_iff, forall_and]
  tauto

noncomputable def summand {n m k : ℕ} (F : ℕ → ℂ) (s : Fin m → ℤ)
    (χ : Fin m → DirichletCharacter ℂ n) (w : Fin k → ℤ) (d : ℕ) : ℂ :=
  conv F d * (∏ j, fiber (χ j) d (s j)) *
    ∏ l, ∑ b ∈ Ioc 0 n with d ∣ b, additive n (w l) b

theorem eval_summand {n m k e : ℕ} (hn : 0 < n) (he : e ∣ n)
    (F : ℕ → ℂ) (s : Fin m → ℤ)
    (χ : Fin m → DirichletCharacter ℂ n) (w : Fin k → ℤ) :
    summand F s χ w (n / e) =
    (n.totient : ℂ) ^ m * pval s χ *
      (if e ∣ limitGcd χ w ∧ (∏ j, s j).natAbs.Coprime (n / e) then
        (e : ℂ) ^ k * conv F (n / e) / ((n / e).totient : ℂ) ^ m else 0) := by
  have hd := Nat.div_dvd_of_dvd he
  have H (l : Fin k) := (prove_claim_5 n hn (n/e) hd (w l)).1.trans
    (prove_claim_5 n hn (n/e) hd (w l)).2
  unfold summand pval
  simp_rw [H, prove_claim_4 n hn _ (n/e) hd]
  rw [Fintype.prod_ite_zero, Fintype.prod_ite_zero]
  simp only [Nat.div_div_self he hn.ne', limit_test he s χ w, prod_mul_distrib,
    prod_const, card_univ, Fintype.card_fin, div_pow]
  split_ifs <;> first | ring1 | tauto

/- Theorem 1.2. All shifts and frequencies are integers. -/
def claim_6 : Prop := ∀ n m k : ℕ, 0 < n → 0 < m → ∀ (F : ℕ → ℂ) (s : Fin m → ℤ)
    (χ : Fin m → DirichletCharacter ℂ n) (w : Fin k → ℤ),
  total F s χ w = (n.totient : ℂ)^m * pval s χ *
    ∑ e ∈ (limitGcd χ w).divisors with (∏ j, s j).natAbs.Coprime (n / e),
      (e : ℂ)^k * conv F (n/e) / ((n/e).totient : ℂ)^m

theorem prove_claim_6 : claim_6 := by
  intro n m k hn hm F s χ w
  rw [separate hn]
  change (∑ d ∈ n.divisors, summand F s χ w d) = _
  rw [← Nat.sum_div_divisors n (summand F s χ w), divisors_in hn (limit_dvd_n hm χ w),
    filter_filter, sum_filter, mul_sum]
  exact sum_congr rfl fun e he => eval_summand hn (Nat.dvd_of_mem_divisors he) F s χ w

def claim_7 : Prop := ∀ n m k : ℕ, 0 < n → 0 < m → ∀ (F : ℕ → ℂ) (s : Fin m → ℤ)
    (χ : Fin m → DirichletCharacter ℂ n) (w : Fin k → ℤ),
  (∃ j, 1 < (s j).natAbs.gcd (χ j).conductor) → total F s χ w = 0

theorem prove_claim_7 : claim_7 := by
  intro n m k hn hm F s χ w h
  obtain ⟨j,hj⟩ := h
  have hz : (χ j).primitiveCharacter (s j) = 0 := by
    apply MulChar.map_nonunit
    rw [prime_residue, Nat.coprime_iff_gcd_eq_one]
    exact hj.ne'
  have H : pval s χ = 0 := prod_eq_zero (mem_univ j) hz
  rw [prove_claim_6 n m k hn hm, H, mul_zero, zero_mul]

theorem one_coord (n : ℕ) (f : (Fin 1 → ℕ) → ℂ) :
    ∑ x ∈ box n 1, f x = ∑ a ∈ Ioc 0 n, f (fun _ => a) := by
  symm
  refine sum_bij' (fun a _ _ => a) (fun x _ => x 0) ?_ ?_ (by simp) ?_ (by simp)
  · intro a ha
    exact Fintype.mem_piFinset.mpr fun _ => ha
  · intro x hx
    exact Fintype.mem_piFinset.mp hx 0
  · intro x _
    funext j
    rw [Subsingleton.elim j (0 : Fin 1)]

noncomputable def oneTotal {n k : ℕ} (χ : DirichletCharacter ℂ n) (w : Fin k → ℤ) :=
  ∑ a ∈ Ioc 0 n, ∑ b ∈ box n k,
    (↑(n.gcd ((((a : ℕ) : ℤ) - 1).natAbs.gcd (univ.gcd b))) : ℂ) *
      χ a * ∏ l, additive n (w l) (b l)

theorem one_left {n k : ℕ} (χ : DirichletCharacter ℂ n) (w : Fin k → ℤ) :
    total (fun x => x) (fun _ : Fin 1 => 1) (fun _ => χ) w = oneTotal χ w := by
  unfold total oneTotal
  rw [one_coord]
  simp [joint]

noncomputable def powerSum (k N : ℕ) : ℂ := ∑ e ∈ N.divisors, (e : ℂ) ^ k

def claim_8 : Prop := ∀ n k : ℕ, 0 < n →
  ∀ (χ : DirichletCharacter ℂ n) (w : Fin k → ℤ),
  oneTotal χ w = (n.totient : ℂ) * powerSum k
    ((n / χ.conductor).gcd (univ.gcd fun l => (w l).natAbs))

theorem prove_claim_8 : claim_8 := by
  intro n k hn χ w
  let x : Fin 1 → DirichletCharacter ℂ n := fun _ => χ
  let s : Fin 1 → ℤ := fun _ => 1
  have H := prove_claim_6 n 1 k hn (by decide) (fun x => x) s x w
  have L : limitGcd x w = (n / χ.conductor).gcd (univ.gcd fun l => (w l).natAbs) := by
    simp [limitGcd, x]
  have P : pval s x = 1 := by simp [pval, s]
  rw [← one_left, H, P, mul_one, pow_one, ← L]
  unfold powerSum
  congr 1
  have C (e : ℕ) : (∏ j, s j).natAbs.Coprime (n/e) := by simp [s]
  rw [sum_filter]
  apply sum_congr rfl
  intro e he
  rw [ite_eq_left (C e), pow_one]
  have h := (Nat.dvd_of_mem_divisors he).trans (limit_dvd_n (by decide) x w)
  have hp := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd h) hn
  rw [conv_id hp, mul_div_cancel_right₀ _ (by exact_mod_cast (Nat.totient_pos.mpr hp).ne')]

def claim_9 : Prop := ∀ n : ℕ, 0 < n → ∀ χ : DirichletCharacter ℂ n,
  (∑ a ∈ Ioc 0 n, (↑((a - 1 : ℕ).gcd n) : ℂ) * χ a) =
    (n.totient : ℂ) * ((n / χ.conductor).divisors.card : ℂ)

theorem prove_claim_9 : claim_9 := by
  intro n hn χ
  have H := prove_claim_8 n 0 hn χ (fun _ => 0)
  have A (a : ℕ) (ha : a ∈ Ioc 0 n) : ((a : ℤ) - 1).natAbs = a - 1 := by
    have := (mem_Ioc.mp ha).1
    omega
  unfold oneTotal powerSum at H
  simp only [box, Fintype.piFinset_of_isEmpty, univ_eq_empty (α := Fin 0), gcd_empty,
    Nat.gcd_zero_right, prod_empty, mul_one, Fintype.sum_unique, pow_zero] at H
  simp only [sum_const, nsmul_eq_mul, mul_one] at H
  rw [← H]
  apply sum_congr rfl
  intro a ha
  rw [A a ha, Nat.gcd_comm]

def claim_10 : Prop := ∀ n : ℕ, 0 < n →
  (∑ a ∈ Ioc 0 n with a.Coprime n, (a - 1).gcd n) = n.totient * n.divisors.card

theorem prove_claim_10 : claim_10 := by
  intro n hn
  let _ : NeZero n := ⟨hn.ne'⟩
  have H := prove_claim_9 n hn 1
  rw [DirichletCharacter.conductor_one, Nat.div_one] at H
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_mul, Nat.cast_sum, ← H, sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases ha : a.Coprime n
  · rw [ite_eq_left ha, MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr ha), mul_one]
  · rw [ite_eq_right ha, MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp ha), mul_zero]

/- The two zero-frequency specializations mentioned in the introduction. -/
def claim_11 : Prop := ∀ n k : ℕ, 0 < n → ∀ χ : DirichletCharacter ℂ n,
  (∑ a ∈ Ioc 0 n, ∑ b ∈ box n k,
    (↑(n.gcd ((((a : ℕ) : ℤ) - 1).natAbs.gcd (univ.gcd b))) : ℂ) * χ a) =
      (n.totient : ℂ) * powerSum k (n / χ.conductor)

theorem prove_claim_11 : claim_11 := by
  intro n k hn χ
  have H := prove_claim_8 n k hn χ (fun _ => 0)
  have h : (univ : Finset (Fin k)).gcd (fun _ => (0 : ℤ).natAbs) = 0 := by
    simp [Finset.gcd_eq_zero_iff]
  rw [h, Nat.gcd_zero_right] at H
  simpa [oneTotal, additive] using H

def claim_12 : Prop := ∀ n m k : ℕ, 0 < n → 0 < m → 0 < k →
  ∀ χ : Fin m → DirichletCharacter ℂ n,
  (∑ a ∈ box n m, ∑ b ∈ box n k, (joint n (fun _ => 1) a b : ℂ) * ∏ j, χ j (a j)) =
    (n.totient : ℂ)^m * ∑ e ∈ (univ.gcd (fun j => n / (χ j).conductor)).divisors,
      (e : ℂ)^k * (n/e).totient / ((n/e).totient : ℂ)^m

theorem prove_claim_12 : claim_12 := by
  intro n m k hn hm _ χ
  let w : Fin k → ℤ := fun _ => 0
  let s : Fin m → ℤ := fun _ => 1
  have L : limitGcd χ w = univ.gcd (fun j => n / (χ j).conductor) := by
    have h : (univ : Finset (Fin k)).gcd (fun l => (w l).natAbs) = 0 := by
      simp [w, Finset.gcd_eq_zero_iff]
    unfold limitGcd
    rw [h, Nat.gcd_zero_right]
  have H := prove_claim_6 n m k hn hm (fun x => x) s χ w
  have P : pval s χ = 1 := by simp [pval, s]
  have T : total (fun x => x) s χ w =
      ∑ a ∈ box n m, ∑ b ∈ box n k, (joint n s a b : ℂ) * ∏ j, χ j (a j) := by
    simp [total, additive, w]
  rw [← T, H, P, mul_one, ← L, sum_filter]
  congr 1
  apply sum_congr rfl
  intro e he
  have h := (Nat.dvd_of_mem_divisors he).trans (limit_dvd_n hm χ w)
  have hp := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd h) hn
  rw [ite_eq_left (by simp [s]), conv_id hp]

def claim_13 : Prop := ∀ n k : ℕ, 0 < n →
  ∀ (χ : DirichletCharacter ℂ n) (w : Fin k → ℤ),
  oneTotal χ w = ∑ a ∈ Ioc 0 n with a.Coprime n, ∑ b ∈ box n k,
    (↑(n.gcd ((((a : ℕ) : ℤ) - 1).natAbs.gcd (univ.gcd b))) : ℂ) *
      χ a * ∏ l, additive n (w l) (b l)

theorem prove_claim_13 : claim_13 := by
  intro n k _ χ w
  unfold oneTotal
  rw [sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases ha : a.Coprime n
  · rw [ite_eq_left ha]
  · have hz := MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime _ _).mp ha)
    simp [ha, hz]

theorem combined {d e : ℕ} {r s : ℤ} {c : ℕ}
    (cd : (c : ZMod d) = r) (ce : (c : ZMod e) = s) (a : ℕ) :
    plane d e r s a = if (a : ZMod (d.lcm e)) = c then 1 else 0 := by
  simp only [plane, ← cd, ← ce, ZMod.natCast_eq_natCast_iff, Nat.modEq_and_modEq_iff_modEq_lcm]

theorem cop_lcm (δ d e : ℕ) : δ.Coprime (d.lcm e) ↔ δ.Coprime (d*e) := by
  constructor
  · intro h
    exact (h.of_dvd_right (Nat.dvd_lcm_left d e)).mul_right
      (h.of_dvd_right (Nat.dvd_lcm_right d e))
  · exact Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul d e)

theorem common_count {n d e δ : ℕ} (hn : 0 < n) (hd : d ∣ n) (he : e ∣ n) (hδ : δ ∣ n)
    {r s : ℤ} (hr : r.natAbs.Coprime d) (hs : s.natAbs.Coprime e)
    (h : ((d.gcd e : ℕ) : ℤ) ∣ r - s) :
    (∑ j ∈ Ioc 0 (n/δ), plane d e r s (δ*j)) =
      if δ.Coprime (d*e) then ((n / (δ * d.lcm e) : ℕ) : ℂ) else 0 := by
  let _ : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd hn).ne'⟩
  let _ : NeZero e := ⟨(Nat.pos_of_dvd_of_pos he hn).ne'⟩
  obtain ⟨c, cd, ce⟩ := merge h
  have hc : IsUnit (c : ZMod (d.lcm e)) := by
    rw [ZMod.isUnit_iff_coprime, cop_lcm, Nat.coprime_mul_iff_right,
        ← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime, cd, ce, prime_residue, prime_residue]
    exact ⟨hr, hs⟩
  simp_rw [combined cd ce]
  rw [sieve_inner hn (Nat.lcm_dvd hd he) hδ hc, Nat.div_div_eq_div_mul]
  simp only [cop_lcm]

def claim_14 : Prop := ∀ n d e δ : ℕ, 0 < n → d ∣ n → e ∣ n → δ ∣ n →
    ∀ r s : ℤ, r.natAbs.Coprime d → s.natAbs.Coprime e →
      ((d.gcd e : ℕ) : ℤ) ∣ r - s →
    (∑ j ∈ Ioc 0 (n/δ), plane d e r s (δ*j)) =
      if δ.Coprime (d*e) then (n : ℂ) / (δ * (d.lcm e : ℂ)) else 0

theorem prove_claim_14 : claim_14 := by
  intro n d e δ hn hd he hδ r s hr hs h
  rw [common_count hn hd he hδ hr hs h]
  split_ifs with hcop
  · have H : δ * d.lcm e ∣ n :=
      ((cop_lcm δ d e).mpr hcop).mul_dvd_of_dvd_of_dvd hδ (Nat.lcm_dvd hd he)
    rw [Nat.cast_div H (by exact_mod_cast (Nat.pos_of_dvd_of_pos H hn).ne'), Nat.cast_mul]
  · rfl

def claim_15 : Prop := ∀ n d e : ℕ, 0 < n → d ∣ n → e ∣ n → ∀ r s : ℤ,
    r.natAbs.Coprime d → s.natAbs.Coprime e → ((d.gcd e : ℕ) : ℤ) ∣ r - s →
    let S := unitSum n (plane d e r s)
    S = (n : ℂ) / (d.lcm e : ℂ) *
      (∑ δ ∈ n.divisors with δ.Coprime (d*e), (ArithmeticFunction.moebius δ : ℂ) / δ) ∧
    S = (n : ℂ) / (d.lcm e : ℂ) *
      (((n.totient : ℂ) / n) / (((d*e).totient : ℂ) / (d*e : ℂ))) ∧
    S = (n.totient : ℂ) / (d*e).totient * d.gcd e

theorem prove_claim_15 : claim_15 := by
  intro n d e hn hd he r s hr hs h
  have E := prove_claim_2 n d e hn hd he r s
  rw [ite_eq_left ⟨hr,hs,h⟩] at E
  refine ⟨?_, ?_, E⟩
  · rw [sieve hn, sum_filter, mul_sum]
    apply sum_congr rfl
    intro δ hδ
    rw [prove_claim_14 n d e δ hn hd he (Nat.dvd_of_mem_divisors hδ) r s hr hs h]
    split_ifs <;> ring
  · have hD := Nat.pos_of_dvd_of_pos hd hn
    have hE := Nat.pos_of_dvd_of_pos he hn
    have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have l0 : (d.lcm e : ℂ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos hD hE).ne'
    have hM : (d : ℂ) * e = (d.gcd e : ℂ) * d.lcm e := by
      exact_mod_cast (Nat.gcd_mul_lcm d e).symm
    rw [E, div_div_eq_mul_div, hM]
    field_simp

/- The restricted divisor sum prior to exchanging d and n/d. -/
def claim_16 : Prop := ∀ n m k : ℕ, 0 < n → 0 < m → ∀ (F : ℕ → ℂ) (s : Fin m → ℤ)
    (χ : Fin m → DirichletCharacter ℂ n) (w : Fin k → ℤ),
    total F s χ w = pval s χ *
      ∑ d ∈ n.divisors with (∀ j, (χ j).conductor ∣ d ∧ (s j).natAbs.Coprime d) ∧
        (∀ l, ((n / d : ℕ) : ℤ) ∣ w l),
        conv F d * ((n.totient : ℂ) / d.totient)^m * ((n / d : ℕ) : ℂ)^k

theorem prove_claim_16 : claim_16 := by
  intro n m k hn _ F s χ w
  rw [separate hn, sum_filter, mul_sum]
  apply sum_congr rfl
  intro d hd
  have h := Nat.dvd_of_mem_divisors hd
  have H (l : Fin k) := (prove_claim_5 n hn d h (w l)).1.trans
    (prove_claim_5 n hn d h (w l)).2
  simp_rw [H, prove_claim_4 n hn _ d h]
  rw [Fintype.prod_ite_zero, Fintype.prod_ite_zero]
  simp only [pval, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  split_ifs <;> first | ring1 | tauto

def claim_17 : Prop := ∀ n d δ : ℕ, 0 < n → d ∣ n → δ ∣ n → ∀ r : ℤ, r.natAbs.Coprime d →
  ((∃ j : ℤ, (δ : ℤ) * j ≡ r [ZMOD (d : ℤ)]) ↔ ((δ.gcd d : ℕ) : ℤ) ∣ r) ∧
    (((δ.gcd d : ℕ) : ℤ) ∣ r ↔ δ.Coprime d)

theorem prove_claim_17 : claim_17 := by
  intro n d δ hn hd₁ _ r hr
  have hd := Nat.pos_of_dvd_of_pos hd₁ hn
  let _ : NeZero d := ⟨hd.ne'⟩
  have G : ((δ.gcd d : ℕ) : ℤ) ∣ r ↔ δ.Coprime d := by
    rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    constructor
    · intro h
      exact Nat.eq_one_of_dvd_coprimes hr h (Nat.gcd_dvd_right δ d)
    · intro h
      rw [h.gcd_eq_one]
      exact one_dvd _
  refine ⟨?_, G⟩
  constructor
  · rintro ⟨j, hj⟩
    have h1 : ((δ.gcd d : ℕ) : ℤ) ∣ (δ : ℤ) * j :=
      dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) _
    have h2 := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right δ d))
      (Int.modEq_iff_dvd.mp hj)
    simpa using dvd_add h2 h1
  · intro h
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime δ d).mpr (G.mp h)
    refine ⟨((↑u⁻¹ * (r : ZMod d) : ZMod d).val : ℤ), ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, ← hu, Units.mul_inv_cancel_left]

def claim_18 : Prop := ∀ n d e δ : ℕ, 0 < n → d ∣ n → e ∣ n → δ ∣ n →
    ∀ r s : ℤ, r.natAbs.Coprime d → s.natAbs.Coprime e →
      ((d.gcd e : ℕ) : ℤ) ∣ r - s → δ.Coprime d → δ.Coprime e →
      let P := fun j : ℤ => ((δ : ZMod d) * (j : ZMod d) = r ∧ (δ : ZMod e) * (j : ZMod e) = s)
      (∃ j, P j) ∧ ∀ j₁ j₂, P j₁ → P j₂ → j₁ ≡ j₂ [ZMOD ((d.lcm e : ℕ) : ℤ)]

theorem prove_claim_18 : claim_18 := by
  intro n d e δ hn hd he hδ r s hr hs h h₁ h₂
  have hd0 := Nat.pos_of_dvd_of_pos hd hn
  have he0 := Nat.pos_of_dvd_of_pos he hn
  have hδ0 := Nat.pos_of_dvd_of_pos hδ hn
  let _ : NeZero d := ⟨hd0.ne'⟩
  let _ : NeZero e := ⟨he0.ne'⟩
  dsimp only
  constructor
  · have nz : (∑ j ∈ Ioc 0 (n/δ), plane d e r s (δ*j)) ≠ 0 := by
      rw [prove_claim_14 n d e δ hn hd he hδ r s hr hs h, ite_eq_left (h₁.mul_right h₂)]
      exact div_ne_zero (by exact_mod_cast hn.ne') (mul_ne_zero (by exact_mod_cast hδ0.ne')
        (by exact_mod_cast (Nat.lcm_pos hd0 he0).ne'))
    obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero nz
    unfold plane at hj
    split_ifs at hj with hj' <;> try contradiction
    exact ⟨j, by simpa only [Nat.cast_mul, Int.cast_natCast] using hj'⟩
  · intro i j hi hj
    have C (q : ℕ) (hq : δ.Coprime q)
        (hp : (δ : ZMod q) * (i : ZMod q) = (δ : ZMod q) * (j : ZMod q)) : i ≡ j [ZMOD (q : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      exact ((ZMod.isUnit_iff_coprime _ _).mpr hq).mul_right_inj.mp hp
    have D := C d h₁ (hi.1.trans hj.1.symm)
    have E := C e h₂ (hi.2.trans hj.2.symm)
    simpa only [Int.lcm_natCast_natCast] using Int.modEq_and_modEq_iff_modEq_lcm.mp ⟨D,E⟩

def claim_19 : Prop := ∀ n : ℕ, 0 < n → ∀ χ : DirichletCharacter ℂ n,
    ∀ e : ℕ, e ∣ n → ∀ s : ℤ,
    let d := χ.conductor
    let ψ := χ.primitiveCharacter
    let T := fiber χ e s
    (∀ a : ℤ, χ a = if a.natAbs.Coprime n then ψ a else 0) ∧
    T = (∑ a ∈ Ioc 0 n with a.Coprime n ∧ ((a : ℕ) : ZMod e) = s, ψ a) ∧
    T = (∑ r ∈ Ioc 0 d, ψ r * unitSum n (plane d e r s)) ∧
    (s.natAbs.Coprime e → T = (n.totient : ℂ) / (d * e).totient * d.gcd e *
      fiber ψ (d.gcd e) s) ∧
    (s.natAbs.Coprime e → d ∣ e →
      T = (n.totient : ℂ) / (d * e).totient * d * ψ s ∧
      T = (n.totient : ℂ) / e.totient * ψ s) ∧ (¬d ∣ e → T = 0)

theorem prove_claim_19 : claim_19 := by
  intro n hn χ e he s
  have A (a : ℤ) : χ a = if a.natAbs.Coprime n then χ.primitiveCharacter a else 0 := by
    split_ifs with h
    · have H := (prime_residue n a).mpr h
      rw [ZMod.isUnit_intCast_iff_isCoprime] at H
      exact (χ.primitiveCharacter_apply_of_isCoprime H.symm).symm
    · exact MulChar.map_nonunit _ (mt (prime_residue n a).mp h)
  refine ⟨A, ?_, group_fiber hn χ e s, ?_, ?_, ?_⟩
  · unfold fiber
    rw [sum_filter]
    apply sum_congr rfl
    intro a _
    have ha := A (a : ℤ)
    simp only [Int.cast_natCast, Int.natAbs_natCast] at ha
    rw [ha]
    split_ifs <;> tauto
  · intro hs
    rw [reduce_fiber hn he, ite_eq_left hs]
  · intro hs hd
    rw [prove_claim_4 n hn χ e he s, ite_eq_left ⟨hd, hs⟩]
    constructor
    · have E := factor_phi (Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hn)
        (Nat.pos_of_dvd_of_pos he hn) (n.totient : ℂ)
      rw [Nat.gcd_eq_left hd, Nat.lcm_eq_right hd] at E
      rw [E]
    · rfl
  · intro hd
    rw [prove_claim_4 n hn χ e he s, ite_eq_right (fun h => hd h.1)]

def claim_20 : Prop := ∀ n m k : ℕ, 0 < n → 0 < m →
    ∀ (F : ℕ → ℂ) (s : Fin m → ℤ) (χ : Fin m → DirichletCharacter ℂ n) (w : Fin k → ℤ),
    F n = (∑ d ∈ n.divisors, conv F d) ∧
    total F s χ w = (∑ a ∈ box n m, ∑ b ∈ box n k,
      (∏ j, χ j (a j)) * (∏ l, additive n (w l) (b l)) *
        ∑ e ∈ (joint n s a b).divisors, conv F e) ∧
    total F s χ w = ∑ e ∈ n.divisors, conv F e * (∏ j, fiber (χ j) e (s j)) *
      ∏ l, ∑ b ∈ Ioc 0 n with e ∣ b, additive n (w l) b

theorem prove_claim_20 : claim_20 := by
  intro n m k hn _ F s χ w
  refine ⟨(invert F hn).symm, ?_, separate hn F s χ w⟩
  unfold total
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have h : joint n s a b ∣ n := Nat.gcd_dvd_left _ _
  rw [invert F (Nat.pos_of_dvd_of_pos h hn)]
  ring

end Audit.A3485
