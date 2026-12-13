import Mathlib

set_option autoImplicit false

namespace Audit.A2896

open scoped TensorProduct

/-! ### Definitions for Lemma 4.5.1 of 1208.3179v5 -/

def isNonnegIntVec {I : Type} (x : I → ℚ) : Prop :=
  ∀ i : I, ∃ z : ℕ, x i = (z : ℚ)

def inNonnegIntTensorCone (m n : ℕ) (t : ⨂[ℚ] (_ : Fin n), (Fin m → ℚ)) : Prop :=
  ∃ c : (Fin n → Fin m) → ℕ,
    t = ∑ f : Fin n → Fin m, (c f : ℚ) •
      PiTensorProduct.tprod ℚ (fun r : Fin n => Pi.single (f r) (1 : ℚ))

/-- Lemma 4.5.1 (Linear algebra lemma): parts (1), (2), and (3). -/
def claim_1 : Prop :=
  (∀ (k : Type) [Field k] (n : ℕ)
      (V W : Fin n → Type)
      [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
      [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
      (α : ∀ i : Fin n, V i →ₗ[k] W i),
      (∀ i, Function.Injective (α i)) →
      Function.Injective (PiTensorProduct.map α)) ∧
  (∀ (k : Type) [Field k] (n : ℕ)
      (V W : Fin n → Type)
      [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
      [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
      (α : ∀ i : Fin n, V i →ₗ[k] W i)
      (w : ∀ i : Fin n, W i),
      (∀ i, w i ≠ 0) →
      PiTensorProduct.tprod k w ∈ LinearMap.range (PiTensorProduct.map α) →
      ∀ i : Fin n, w i ∈ LinearMap.range (α i)) ∧
  (∀ (I : Type) (m : ℕ) (α : (Fin m → ℚ) →ₗ[ℚ] (I → ℚ)),
      Function.Injective α →
      (∀ u : Fin m → ℚ, isNonnegIntVec u → isNonnegIntVec (α u)) →
      ∀ (v : Fin m → ℚ),
        isNonnegIntVec (α v) →
        (∃ n : ℕ, 1 ≤ n ∧
          inNonnegIntTensorCone m n (PiTensorProduct.tprod ℚ (fun _ : Fin n => v))) →
        isNonnegIntVec v)

/-! ### Proof of claim_1 (Lemma 4.5.1) -/

private lemma exists_dual_eq_one {k : Type} [Field k] {W : Type} [AddCommGroup W] [Module k W]
    {w : W} (hw : w ≠ 0) : ∃ φ : W →ₗ[k] k, φ w = 1 := by
  let f : k →ₗ[k] W := LinearMap.toSpanSingleton k W w
  have hfinj : Function.Injective f := by
    intro a b hab
    have hsub : (a - b) • w = 0 := by
      simp only [sub_smul, sub_eq_zero]
      exact hab
    rcases smul_eq_zero.mp hsub with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 hw
  obtain ⟨φ, hφ⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hfinj)
  refine ⟨φ, ?_⟩
  have h1 := congrArg (fun T => T (1 : k)) hφ
  simpa [f] using h1

private lemma rat_pow_eq_nat_is_int {q : ℚ} {n : ℕ} (hn : 1 ≤ n) {z : ℕ}
    (hq : q ^ n = (z : ℚ)) : ∃ a : ℤ, q = (a : ℚ) := by
  have hden1 : q.den = 1 := by
    have hcop : q.num.natAbs.Coprime q.den := q.reduced
    have hcop_pow : (q.num.natAbs ^ n).Coprime (q.den ^ n) := hcop.pow n n
    have hqn : q ^ n = ((q.num ^ n : ℤ) : ℚ) / ((q.den ^ n : ℕ) : ℚ) := by
      have hq0 : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      conv_lhs => rw [hq0]
      rw [div_pow, Int.cast_pow, Nat.cast_pow]
    rw [hqn] at hq
    have hden_pos : (0 : ℚ) < ((q.den ^ n : ℕ) : ℚ) := by positivity
    have hmul : ((q.num ^ n : ℤ) : ℚ) = (z : ℚ) * ((q.den ^ n : ℕ) : ℚ) :=
      (div_eq_iff hden_pos.ne').mp hq
    have hmul_z : q.num ^ n = (z : ℤ) * ((q.den ^ n : ℕ) : ℤ) := by exact_mod_cast hmul
    have hdvd_nat : q.den ^ n ∣ q.num.natAbs ^ n := by
      have h1 : (q.num ^ n).natAbs = z * q.den ^ n := by
        have := congrArg Int.natAbs hmul_z
        simpa [Int.natAbs_mul] using this
      rw [Int.natAbs_pow] at h1
      exact ⟨z, by linarith⟩
    have hpow_eq1 : q.den ^ n = 1 := Nat.eq_one_of_dvd_coprimes hcop_pow.symm (dvd_refl _) hdvd_nat
    by_contra hne1
    have hge2 : 2 ≤ q.den := by
      have hpos : 0 < q.den := q.pos
      omega
    have hpow_ge2 : 2 ≤ q.den ^ n := by
      calc
        2 ≤ q.den := hge2
        _ = q.den ^ 1 := (pow_one _).symm
        _ ≤ q.den ^ n := Nat.pow_le_pow_right (by omega) hn
    omega
  refine ⟨q.num, ?_⟩
  rw [← Rat.num_div_den q, hden1]
  simp

private noncomputable def tensorCoordFunc (m n : ℕ) (f : Fin n → Fin m) :
    (⨂[ℚ] (_ : Fin n), (Fin m → ℚ)) →ₗ[ℚ] ℚ :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℚ (Fin n) ℚ).compLinearMap
      (fun r : Fin n => LinearMap.proj (R := ℚ) (φ := fun _ : Fin m => ℚ) (f r)))

private lemma tensorCoordFunc_tprod (m n : ℕ) (f : Fin n → Fin m) (u : Fin n → Fin m → ℚ) :
    tensorCoordFunc m n f (PiTensorProduct.tprod ℚ u) = ∏ r : Fin n, u r (f r) := by
  simp [tensorCoordFunc]

theorem prove_claim_1 : claim_1 := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1): tensor product of injective linear maps over a field is injective
    intro k _ n V W _ _ _ _ α hinj
    choose β hβ using fun i : Fin n =>
      (α i).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hinj i))
    have hcomp : (PiTensorProduct.map β).comp (PiTensorProduct.map α) = LinearMap.id := by
      rw [← PiTensorProduct.map_comp]
      have hid : (fun i => (β i).comp (α i)) = (fun i => LinearMap.id) := funext hβ
      rw [hid, PiTensorProduct.map_id]
    exact Function.LeftInverse.injective (fun x => by
      have := congrArg (fun T => T x) hcomp
      simpa using this)
  · -- Part (2): if w_1 ⊗ ... ⊗ w_n is in range(α_1 ⊗ ... ⊗ α_n) with w_j ≠ 0, then w_i ∈ range(α_i)
    intro k _ n V W _ _ _ _ α w hw hmem i
    by_contra hnotmem
    let S : Submodule k (W i) := LinearMap.range (α i)
    have hqne : S.mkQ (w i) ≠ 0 := by
      intro h0
      have hmemK : w i ∈ LinearMap.ker S.mkQ := h0
      rw [Submodule.ker_mkQ] at hmemK
      exact hnotmem hmemK
    obtain ⟨θ, hθ⟩ := exists_dual_eq_one (k := k) hqne
    let η : W i →ₗ[k] k := θ.comp S.mkQ
    have hηw : η (w i) = 1 := hθ
    have hηα : ∀ v : V i, η (α i v) = 0 := by
      intro v
      have hmemK : α i v ∈ LinearMap.ker S.mkQ := by
        rw [Submodule.ker_mkQ]
        exact ⟨v, rfl⟩
      have hq0 : S.mkQ (α i v) = 0 := hmemK
      simp [η, hq0]
    choose φ hφ using fun j : Fin n => exists_dual_eq_one (k := k) (hw j)
    let g : ∀ j : Fin n, W j →ₗ[k] k := fun j =>
      if h : j = i then by subst h; exact η else φ j
    have hgi : g i = η := by simp [g, η, S]
    have hgw : ∀ j : Fin n, g j (w j) = 1 := by
      intro j
      by_cases h : j = i
      · subst h
        rw [hgi]
        exact hηw
      · simp [g, h, hφ j]
    let Φ : (⨂[k] j : Fin n, W j) →ₗ[k] k :=
      PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap g)
    have hΦcomp : Φ.comp (PiTensorProduct.map α) = 0 := by
      apply PiTensorProduct.ext
      ext u
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        LinearMap.zero_apply, PiTensorProduct.map_tprod, Φ, PiTensorProduct.lift.tprod,
        MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hgi]; exact hηα (u i))
    rcases hmem with ⟨x, hx⟩
    have h0 : Φ (PiTensorProduct.tprod k w) = 0 := by
      rw [← hx]
      have h1 := congrArg (fun T => T x) hΦcomp
      simpa using h1
    have h1 : Φ (PiTensorProduct.tprod k w) = 1 := by
      simp [Φ, hgw]
    exact one_ne_zero (h1.symm.trans h0)
  · -- Part (3): rationality/sign/positivity lemma
    intro I m α hαinj hαpos v hαv ⟨n, hn, ⟨c, hc⟩⟩
    have hprod_eq : ∀ f : Fin n → Fin m, ∏ r : Fin n, v (f r) = (c f : ℚ) := by
      intro f
      have h1 := congrArg (tensorCoordFunc m n f) hc
      rw [tensorCoordFunc_tprod, map_sum] at h1
      rw [h1]
      have hterm : ∀ g : Fin n → Fin m,
          tensorCoordFunc m n f
            ((c g : ℚ) • PiTensorProduct.tprod ℚ (fun r : Fin n => Pi.single (g r) (1 : ℚ))) =
          if g = f then (c f : ℚ) else 0 := by
        intro g
        rw [map_smul, tensorCoordFunc_tprod, smul_eq_mul]
        by_cases hgf : g = f
        · subst hgf
          simp
        · simp only [hgf, ↓reduceIte]
          have hex : ∃ r : Fin n, g r ≠ f r := by
            by_contra hall
            push Not at hall
            exact hgf (funext hall)
          rcases hex with ⟨r₀, hr₀⟩
          have h0 : (∏ r : Fin n, (Pi.single (g r) (1 : ℚ) : Fin m → ℚ) (f r)) = (0 : ℚ) := by
            apply Finset.prod_eq_zero (Finset.mem_univ r₀)
            simp [Pi.single_eq_of_ne, hr₀.symm]
          rw [h0, mul_zero]
      simp_rw [hterm]
      simp
    have hint : ∀ i : Fin m, ∃ a : ℤ, v i = (a : ℚ) := by
      intro i
      have hi := hprod_eq (fun _ => i)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hi
      exact rat_pow_eq_nat_is_int hn hi
    have hsign : (∀ i : Fin m, 0 ≤ v i) ∨ (∀ i : Fin m, v i ≤ 0) := by
      by_cases hpos : ∀ i : Fin m, 0 ≤ v i
      · exact Or.inl hpos
      · right
        push Not at hpos
        rcases hpos with ⟨b, hb⟩
        have heven : Even n := by
          by_contra hnot
          have hodd : Odd n := Nat.not_even_iff_odd.mp hnot
          have hneg : (v b) ^ n < 0 := hodd.pow_neg hb
          have hnn : (0 : ℚ) ≤ (v b) ^ n := by
            have h1 := hprod_eq (fun _ => b)
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
            rw [h1]
            exact Nat.cast_nonneg _
          linarith
        intro a
        by_contra hgt
        push Not at hgt
        let r0 : Fin n := ⟨0, by omega⟩
        let f : Fin n → Fin m := fun r => if r = r0 then b else a
        have hf := hprod_eq f
        have hprod_val : ∏ r : Fin n, v (f r) = v b * (v a) ^ (n - 1) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0)]
          have hr0 : v (f r0) = v b := by simp [f]
          rw [hr0]
          congr 1
          have hrest : ∏ r ∈ Finset.univ.erase r0, v (f r) =
              ∏ _r ∈ Finset.univ.erase r0, v a :=
            Finset.prod_congr rfl fun r hr => by
              simp [f, Finset.ne_of_mem_erase hr]
          rw [hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r0),
            Finset.card_univ, Fintype.card_fin]
        have hneg_prod : v b * (v a) ^ (n - 1) < 0 :=
          mul_neg_of_neg_of_pos hb (pow_pos hgt _)
        have hnn_prod : (0 : ℚ) ≤ v b * (v a) ^ (n - 1) := by
          rw [← hprod_val, hf]
          exact Nat.cast_nonneg _
        linarith
    rcases hsign with hpos | hneg
    · intro i
      rcases hint i with ⟨a, ha⟩
      have ha_nn : 0 ≤ a := by
        have : (0 : ℚ) ≤ (a : ℚ) := by rw [← ha]; exact hpos i
        exact_mod_cast this
      refine ⟨a.toNat, ?_⟩
      rw [ha]
      exact_mod_cast (Int.toNat_of_nonneg ha_nn).symm
    · have hneg_vec : isNonnegIntVec (-v) := by
        intro i
        rcases hint i with ⟨a, ha⟩
        have ha_le : a ≤ 0 := by
          have : (a : ℚ) ≤ 0 := by rw [← ha]; exact hneg i
          exact_mod_cast this
        refine ⟨(-a).toNat, ?_⟩
        simp only [Pi.neg_apply, ha]
        have hcast : ((-a).toNat : ℚ) = -(a : ℚ) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg]
        exact hcast.symm
      have hαneg : isNonnegIntVec (α (-v)) := hαpos (-v) hneg_vec
      have hαv0 : α v = 0 := by
        ext x
        rcases hαv x with ⟨z₁, hz₁⟩
        rcases hαneg x with ⟨z₂, hz₂⟩
        rw [map_neg, Pi.neg_apply] at hz₂
        have h1 : (0 : ℚ) ≤ α v x := by rw [hz₁]; exact Nat.cast_nonneg _
        have h2 : (0 : ℚ) ≤ -(α v x) := by rw [hz₂]; exact Nat.cast_nonneg _
        simp only [Pi.zero_apply]
        linarith
      have hv0 : v = 0 := hαinj (by rw [hαv0, map_zero])
      subst hv0
      intro i
      exact ⟨0, by simp⟩

end Audit.A2896
