import Mathlib
import Audit.A3039
import Audit.A3039s2

set_option autoImplicit false

namespace Sub.S3039s2

open Filter Topology

lemma aux_sum_tendsto {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, l i)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

lemma aux_prod_tendsto {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun n => ∏ i ∈ s, f i n) atTop (nhds (∏ i ∈ s, l i)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.prod_cons]
    exact (h a (Finset.mem_cons_self a s)).mul (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

lemma aux_biUnion_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith [hunion, ih]

lemma aux_poly_abs {k : ℕ} {p : ℝ} {f : (Fin k → ℝ) → ℝ}
    (hf : Audit.A3039s2.PolyGrowth f p) : Audit.A3039s2.PolyGrowth (fun z => |f z|) p := by
  rcases hf with ⟨C, hC, hbd⟩
  exact ⟨C, hC, fun z => by simpa [abs_abs] using hbd z⟩

lemma aux_poly_mul {k : ℕ} {p1 p2 : ℝ} {f1 f2 : (Fin k → ℝ) → ℝ}
    (hp1 : 1 ≤ p1) (hp2 : 1 ≤ p2)
    (hf1 : Audit.A3039s2.PolyGrowth f1 p1) (hf2 : Audit.A3039s2.PolyGrowth f2 p2) :
    Audit.A3039s2.PolyGrowth (fun z => f1 z * f2 z) (p1 + p2) := by
  rcases hf1 with ⟨C1, hC1, hbd1⟩
  rcases hf2 with ⟨C2, hC2, hbd2⟩
  refine ⟨4 * C1 * C2, mul_pos (mul_pos (by norm_num) hC1) hC2, fun z => ?_⟩
  have hr : 0 ≤ Audit.A3039s2.euclNorm z := Real.sqrt_nonneg _
  have hmul : |f1 z * f2 z| ≤ C1 * C2 * ((1 + (Audit.A3039s2.euclNorm z) ^ p1) * (1 + (Audit.A3039s2.euclNorm z) ^ p2)) := by
    rw [abs_mul]
    have h1 := hbd1 z
    have h2 := hbd2 z
    have hnn1 : 0 ≤ C1 * (1 + (Audit.A3039s2.euclNorm z) ^ p1) :=
      mul_nonneg hC1.le (add_nonneg zero_le_one (Real.rpow_nonneg hr p1))
    have hprod := mul_le_mul h1 h2 (abs_nonneg _) hnn1
    linarith
  have hineq : (1 + (Audit.A3039s2.euclNorm z) ^ p1) * (1 + (Audit.A3039s2.euclNorm z) ^ p2) ≤ 4 * (1 + (Audit.A3039s2.euclNorm z) ^ (p1 + p2)) := by
    by_cases h1 : Audit.A3039s2.euclNorm z ≤ 1
    · have ha : (Audit.A3039s2.euclNorm z) ^ p1 ≤ 1 := Real.rpow_le_one hr h1 (by linarith)
      have hb : (Audit.A3039s2.euclNorm z) ^ p2 ≤ 1 := Real.rpow_le_one hr h1 (by linarith)
      have hc : 0 ≤ (Audit.A3039s2.euclNorm z) ^ (p1 + p2) := Real.rpow_nonneg hr _
      have ha0 : 0 ≤ (Audit.A3039s2.euclNorm z) ^ p1 := Real.rpow_nonneg hr _
      have hb0 : 0 ≤ (Audit.A3039s2.euclNorm z) ^ p2 := Real.rpow_nonneg hr _
      nlinarith
    · push Not at h1
      have ha : 1 ≤ (Audit.A3039s2.euclNorm z) ^ p1 := Real.one_le_rpow h1.le (by linarith)
      have hb : 1 ≤ (Audit.A3039s2.euclNorm z) ^ p2 := Real.one_le_rpow h1.le (by linarith)
      have hadd : (Audit.A3039s2.euclNorm z) ^ p1 * (Audit.A3039s2.euclNorm z) ^ p2 = (Audit.A3039s2.euclNorm z) ^ (p1 + p2) :=
        (Real.rpow_add (by linarith : 0 < Audit.A3039s2.euclNorm z) p1 p2).symm
      nlinarith
  have hC12 : 0 ≤ C1 * C2 := mul_nonneg hC1.le hC2.le
  nlinarith

theorem solution : Audit.A3039.claim_2 ↔ Audit.A3039s2.claim_1 := by
  constructor
  · intro _
    classical
    intro k Ω _ μ _ S _ _ X x q hW hq_cont hq_pg
    rcases hq_pg with ⟨p0, hp0, hpg0⟩
    have hfull : Tendsto (fun n : ℕ =>
        ((n : ℝ) ^ Fintype.card S)⁻¹ *
          ∑ idx : S → Fin n, ∏ s : S, q s (fun r => x n r (idx s)))
        atTop (nhds (∏ s : S, ∫ ω, q s (X ω) ∂μ)) := by
      have heq : ∀ n : ℕ,
          ((n : ℝ) ^ Fintype.card S)⁻¹ *
            ∑ idx : S → Fin n, ∏ s : S, q s (fun r => x n r (idx s)) =
          ∏ s : S, (((n : ℝ)⁻¹) * ∑ i : Fin n, q s (fun r => x n r i)) := by
        intro n
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, inv_pow,
          Fintype.prod_sum]
      simp_rw [heq]
      refine aux_prod_tendsto Finset.univ fun s _ => ?_
      exact hW p0 hp0 (q s) (hq_cont s) (hpg0 s)
    refine ⟨?_, hfull⟩
    have hdiff_zero : Tendsto (fun n : ℕ =>
        ((n : ℝ) ^ Fintype.card S)⁻¹ *
          ∑ idx ∈ Finset.filter Function.Injective Finset.univ,
            ∏ s : S, q s (fun r => x n r (idx s)) -
        ((n : ℝ) ^ Fintype.card S)⁻¹ *
          ∑ idx : S → Fin n, ∏ s : S, q s (fun r => x n r (idx s)))
        atTop (nhds 0) := by
      let B : ℕ → ℝ := fun n =>
        ((n : ℝ)⁻¹) * ∑ a : S, ∑ b ∈ Finset.univ.erase a,
          (((n : ℝ)⁻¹) * ∑ j : Fin n, |q a (fun r => x n r j) * q b (fun r => x n r j)|) *
          ∏ s ∈ (Finset.univ.erase a).erase b,
            (((n : ℝ)⁻¹) * ∑ j : Fin n, |q s (fun r => x n r j)|)
      have hB_lim : Tendsto B atTop (nhds 0) := by
        have hinner : Tendsto (fun n : ℕ =>
            ∑ a : S, ∑ b ∈ Finset.univ.erase a,
              (((n : ℝ)⁻¹) * ∑ j : Fin n, |q a (fun r => x n r j) * q b (fun r => x n r j)|) *
              ∏ s ∈ (Finset.univ.erase a).erase b,
                (((n : ℝ)⁻¹) * ∑ j : Fin n, |q s (fun r => x n r j)|))
            atTop (nhds (∑ a : S, ∑ b ∈ Finset.univ.erase a,
              (∫ ω, |q a (X ω) * q b (X ω)| ∂μ) *
              ∏ s ∈ (Finset.univ.erase a).erase b, (∫ ω, |q s (X ω)| ∂μ))) := by
          refine aux_sum_tendsto Finset.univ fun a _ =>
            aux_sum_tendsto _ fun b _ => Tendsto.mul ?_ ?_
          · exact hW (p0 + p0) (by linarith) (fun z => |q a z * q b z|)
              ((hq_cont a).mul (hq_cont b)).abs
              (aux_poly_abs (aux_poly_mul hp0 hp0 (hpg0 a) (hpg0 b)))
          · refine aux_prod_tendsto _ fun s _ => ?_
            exact hW p0 hp0 (fun z => |q s z|) (hq_cont s).abs (aux_poly_abs (hpg0 s))
        have hinv : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        simpa [B, zero_mul] using hinv.mul hinner
      refine squeeze_zero_norm' ?_ hB_lim
      filter_upwards [Filter.eventually_gt_atTop 0] with n hn
      rw [Real.norm_eq_abs]
      let sInj : Finset (S → Fin n) := Finset.univ.filter (fun idx : S → Fin n => Function.Injective idx)
      let sNonInj : Finset (S → Fin n) := Finset.univ.filter (fun idx : S → Fin n => ¬ Function.Injective idx)
      let fProd : (S → Fin n) → ℝ := fun idx => ∏ s : S, q s (fun r => x n r (idx s))
      let fAbs : (S → Fin n) → ℝ := fun idx => ∏ s : S, |q s (fun r => x n r (idx s))|
      have hsub : ((n : ℝ) ^ Fintype.card S)⁻¹ * ∑ idx ∈ sInj, fProd idx -
          ((n : ℝ) ^ Fintype.card S)⁻¹ * ∑ idx : S → Fin n, fProd idx =
          -(((n : ℝ) ^ Fintype.card S)⁻¹ * ∑ idx ∈ sNonInj, fProd idx) := by
        have hpart : ∑ idx ∈ sInj, fProd idx + ∑ idx ∈ sNonInj, fProd idx = ∑ idx : S → Fin n, fProd idx :=
          Finset.sum_filter_add_sum_filter_not Finset.univ (fun idx : S → Fin n => Function.Injective idx) fProd
        have hmul := congrArg (fun t => ((n : ℝ) ^ Fintype.card S)⁻¹ * t) hpart
        rw [mul_add] at hmul
        linarith
      change |((n : ℝ) ^ Fintype.card S)⁻¹ * ∑ idx ∈ sInj, fProd idx -
        ((n : ℝ) ^ Fintype.card S)⁻¹ * ∑ idx : S → Fin n, fProd idx| ≤ B n
      rw [hsub, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) ^ Fintype.card S)⁻¹)]
      have h1 : |∑ idx ∈ sNonInj, fProd idx| ≤ ∑ idx ∈ sNonInj, fAbs idx := by
        calc |∑ idx ∈ sNonInj, fProd idx| ≤ ∑ idx ∈ sNonInj, |fProd idx| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ idx ∈ sNonInj, fAbs idx := Finset.sum_congr rfl fun idx _ => Finset.abs_prod _ _
      let sPair (a b : S) : Finset (S → Fin n) := Finset.univ.filter (fun idx : S → Fin n => idx a = idx b)
      have h2 : ∑ idx ∈ sNonInj, fAbs idx ≤
          ∑ a : S, ∑ b ∈ Finset.univ.erase a, ∑ idx ∈ sPair a b, fAbs idx := by
        have hpair : ∀ idx : S → Fin n, ¬ Function.Injective idx →
            ∃ a : S, ∃ b ∈ Finset.univ.erase a, idx a = idx b := by
          intro idx hni
          unfold Function.Injective at hni
          push Not at hni
          rcases hni with ⟨a, b, hab, hne⟩
          exact ⟨a, b, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩, hab⟩
        have hsub_union : sNonInj ⊆ Finset.univ.biUnion (fun a : S => (Finset.univ.erase a).biUnion (sPair a)) := by
          intro idx hidx
          rw [Finset.mem_filter] at hidx
          rcases hpair idx hidx.2 with ⟨a, b, hb, hab⟩
          rw [Finset.mem_biUnion]
          refine ⟨a, Finset.mem_univ a, ?_⟩
          rw [Finset.mem_biUnion]
          exact ⟨b, hb, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hab⟩⟩
        have hfAbs_nn : ∀ idx : S → Fin n, 0 ≤ fAbs idx := fun _ => Finset.prod_nonneg fun _ _ => abs_nonneg _
        calc ∑ idx ∈ sNonInj, fAbs idx
            ≤ ∑ idx ∈ Finset.univ.biUnion (fun a : S => (Finset.univ.erase a).biUnion (sPair a)), fAbs idx :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_union (fun idx _ _ => hfAbs_nn idx)
          _ ≤ ∑ a : S, ∑ idx ∈ (Finset.univ.erase a).biUnion (sPair a), fAbs idx :=
              aux_biUnion_le Finset.univ (fun a : S => (Finset.univ.erase a).biUnion (sPair a)) hfAbs_nn
          _ ≤ ∑ a : S, ∑ b ∈ Finset.univ.erase a, ∑ idx ∈ sPair a b, fAbs idx :=
              Finset.sum_le_sum fun a _ => aux_biUnion_le (Finset.univ.erase a) (sPair a) hfAbs_nn
      have hterm_eq : ∀ (a : S) (b : S), b ∈ Finset.univ.erase a →
          ((n : ℝ) ^ Fintype.card S)⁻¹ * ∑ idx ∈ sPair a b, fAbs idx =
          ((n : ℝ)⁻¹) *
            ((((n : ℝ)⁻¹) * ∑ j : Fin n, |q a (fun r => x n r j) * q b (fun r => x n r j)|) *
            ∏ s ∈ (Finset.univ.erase a).erase b,
              (((n : ℝ)⁻¹) * ∑ j : Fin n, |q s (fun r => x n r j)|)) := by
        intro a b hb
        have hba : b ≠ a := (Finset.mem_erase.mp hb).1
        let T : Finset S := (Finset.univ.erase a).erase b
        have hcardT : T.card + 2 = Fintype.card S := by
          have h1' : (Finset.univ.erase a).card + 1 = Fintype.card S :=
            Finset.card_erase_add_one (Finset.mem_univ a)
          have h2' : T.card + 1 = (Finset.univ.erase a).card :=
            Finset.card_erase_add_one hb
          omega
        have hsum_eq : ∑ idx ∈ sPair a b, fAbs idx =
            (∑ j : Fin n, |q a (fun r => x n r j) * q b (fun r => x n r j)|) *
            ∏ s ∈ T, ∑ j : Fin n, |q s (fun r => x n r j)| := by
          have hbij : ∑ idx ∈ sPair a b, fAbs idx =
              ∑ p : Fin n × (T → Fin n),
                |q a (fun r => x n r p.1) * q b (fun r => x n r p.1)| *
                ∏ s : T, |q s.1 (fun r => x n r (p.2 s))| := by
            refine Finset.sum_bij (fun idx _ => (idx a, fun s : T => idx s.1)) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro idx1 h1' idx2 h2' heq
              rw [Finset.mem_filter] at h1' h2'
              have ha_eq : idx1 a = idx2 a := congrArg Prod.fst heq
              have hT_eq : (fun s : T => idx1 s.1) = (fun s : T => idx2 s.1) := congrArg Prod.snd heq
              funext s
              by_cases hsa : s = a
              · rw [hsa, ha_eq]
              · by_cases hsb : s = b
                · rw [hsb, ← h1'.2, ← h2'.2, ha_eq]
                · have hsT : s ∈ T := Finset.mem_erase.mpr ⟨hsb, Finset.mem_erase.mpr ⟨hsa, Finset.mem_univ s⟩⟩
                  exact congrFun hT_eq ⟨s, hsT⟩
            · intro ⟨j, rest⟩ _
              let idx : S → Fin n := fun s =>
                if hs : s ∈ T then rest ⟨s, hs⟩ else j
              refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, ?_⟩, ?_⟩
              · have haT : a ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
                have hbT : b ∉ T := fun h => (Finset.mem_erase.mp h).1 rfl
                simp [idx, haT, hbT]
              · refine Prod.ext ?_ ?_
                · have haT : a ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
                  simp [idx, haT]
                · ext s; simp [idx, s.2]
            · intro idx hidx
              rw [Finset.mem_filter] at hidx
              dsimp only [fAbs]
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
                ← Finset.mul_prod_erase (Finset.univ.erase a) _ hb,
                ← mul_assoc, hidx.2, ← abs_mul]
              congr 1
              exact (Finset.prod_attach T (fun s => |q s (fun r => x n r (idx s))|)).symm
          rw [hbij, Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (s : T) (j : Fin n) => |q s.1 (fun r => x n r j)|),
            Finset.prod_coe_sort T (fun s => ∑ j : Fin n, |q s (fun r => x n r j)|)]
        rw [hsum_eq, Finset.prod_mul_distrib, Finset.prod_const, inv_pow, ← hcardT, pow_add, pow_two]
        ring
      have hmul := mul_le_mul_of_nonneg_left (le_trans h1 h2) (by positivity : (0 : ℝ) ≤ ((n : ℝ) ^ Fintype.card S)⁻¹)
      rw [Finset.mul_sum] at hmul
      have hB_eq : ∑ a : S, ((n : ℝ) ^ Fintype.card S)⁻¹ *
          ∑ b ∈ Finset.univ.erase a, ∑ idx ∈ sPair a b, fAbs idx = B n := by
        dsimp only [B]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb => hterm_eq a b hb
      linarith
    have htot := hdiff_zero.add hfull
    simpa [sub_add_cancel, zero_add] using htot
  · intro _
    exact Audit.A3039.prove_claim_2

end Sub.S3039s2
