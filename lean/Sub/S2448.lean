import Mathlib
import Audit.A1673

set_option autoImplicit false

namespace Sub.S2448

private lemma prod_X_pow_univ {n : ℕ} (K : Type) [Field K] (u : Fin n →₀ ℕ) :
    ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ (u i) =
      MvPolynomial.monomial u (1 : K) := by
  rw [← MvPolynomial.prod_X_pow_eq_monomial]
  symm
  refine Finset.prod_subset (Finset.subset_univ u.support) ?_
  intro i _ hi
  have h0 : u i = 0 := Finsupp.notMem_support_iff.mp hi
  rw [h0, pow_zero]

private lemma mem_monomPrime_iff {n : ℕ} (K : Type) [Field K] (A : Finset (Fin n))
    (f : MvPolynomial (Fin n) K) :
    f ∈ Audit.A1673.monomPrime K A ↔
      ∀ v ∈ f.support, ∃ i ∈ A, 0 < v i := by
  letI : DecidableEq K := Classical.decEq K
  let J : Ideal (MvPolynomial (Fin n) K) :=
    { carrier := {g | ∀ v ∈ g.support, ∃ i ∈ A, 0 < v i}
      add_mem' := fun {g h} hg hh v hv => by
        rcases Finset.mem_union.mp (MvPolynomial.support_add hv) with hv1 | hv2
        · exact hg v hv1
        · exact hh v hv2
      zero_mem' := fun v hv => by simp at hv
      smul_mem' := fun g h hh w hw => by
        have hm := MvPolynomial.support_mul g h hw
        rcases Finset.mem_add.mp hm with ⟨u, _, v, hv, rfl⟩
        obtain ⟨i, hiA, hiv⟩ := hh v hv
        exact ⟨i, hiA, Nat.add_pos_right (u i) hiv⟩ }
  constructor
  · intro hf
    have hle : Audit.A1673.monomPrime K A ≤ J := by
      unfold Audit.A1673.monomPrime Audit.A1673.monomPrimeOn
      rw [Ideal.span_le]
      rintro _ ⟨i, hiA, rfl⟩ v hv
      change v ∈ (MvPolynomial.X i : MvPolynomial (Fin n) K).support at hv
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hv
      subst hv
      exact ⟨i, hiA, by simp⟩
    exact hle hf
  · intro hf
    rw [← MvPolynomial.support_sum_monomial_coeff f]
    refine Ideal.sum_mem _ fun v hv => ?_
    obtain ⟨i, hiA, hiv⟩ := hf v hv
    have hmul : MvPolynomial.monomial v (f.coeff v) =
        MvPolynomial.C (f.coeff v) *
          MvPolynomial.monomial (v - Finsupp.single i 1) (1 : K) *
          MvPolynomial.X i := by
      rw [MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, mul_one,
        Finsupp.sub_add_single_one_cancel (Nat.pos_iff_ne_zero.mp hiv)]
    rw [hmul]
    refine Ideal.mul_mem_left _ _ ?_
    unfold Audit.A1673.monomPrime Audit.A1673.monomPrimeOn
    exact Ideal.subset_span ⟨i, hiA, rfl⟩

private lemma monomPrime_isPrime {n : ℕ} (K : Type) [Field K] (A : Finset (Fin n)) :
    (Audit.A1673.monomPrime K A).IsPrime := by
  letI : DecidableEq K := Classical.decEq K
  rw [Ideal.isPrime_iff]
  constructor
  · intro htop
    have h1 : (1 : MvPolynomial (Fin n) K) ∈ Audit.A1673.monomPrime K A := htop.symm ▸ Submodule.mem_top
    rw [mem_monomPrime_iff] at h1
    have h0_supp : (0 : Fin n →₀ ℕ) ∈ (1 : MvPolynomial (Fin n) K).support := by
      rw [MvPolynomial.support_one]
      exact Finset.mem_singleton_self _
    obtain ⟨i, _, hi⟩ := h1 0 h0_supp
    simp at hi
  · intro a b hab
    by_contra hneither
    rw [not_or] at hneither
    obtain ⟨ha, hb⟩ := hneither
    rw [mem_monomPrime_iff] at ha hb
    push Not at ha hb
    let S := a.support ∪ b.support
    let B : ℕ := S.sup (fun w => Finset.univ.sup (fun i : Fin n => w i)) + 1
    let wt (w : Fin n →₀ ℕ) : ℕ := ∑ i : Fin n, w i * B ^ i.1
    have hwt_add : ∀ w₁ w₂ : Fin n →₀ ℕ, wt (w₁ + w₂) = wt w₁ + wt w₂ := fun w₁ w₂ => by
      dsimp [wt]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (w₁ i + w₂ i) * B ^ i.1 = w₁ i * B ^ i.1 + w₂ i * B ^ i.1
      rw [add_mul]
    have hB : 0 < B := Nat.succ_pos _
    have hB_lt : ∀ w ∈ S, ∀ i : Fin n, w i < B := fun w hw i => by
      have h1 : w i ≤ Finset.univ.sup (fun j : Fin n => w j) :=
        Finset.le_sup (f := fun j : Fin n => w j) (Finset.mem_univ i)
      have h2 : Finset.univ.sup (fun j : Fin n => w j) ≤
          S.sup (fun w => Finset.univ.sup (fun j : Fin n => w j)) :=
        Finset.le_sup (f := fun w => Finset.univ.sup (fun j : Fin n => w j)) hw
      omega
    have sum_pow_lt : ∀ (m : ℕ) (w : Fin n → ℕ), (∀ i : Fin n, i.1 < m → w i < B) →
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < m), w i * B ^ i.1 < B ^ m := by
      intro m
      induction m with
      | zero =>
        intro w _
        have h0 : Finset.univ.filter (fun i : Fin n => i.1 < 0) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun i _ => by omega
        rw [h0, Finset.sum_empty, pow_zero]
        exact Nat.zero_lt_one
      | succ m ih =>
        intro w hw
        by_cases hm : m < n
        · let im : Fin n := ⟨m, hm⟩
          have hsplit : Finset.univ.filter (fun i : Fin n => i.1 < m + 1) =
              insert im (Finset.univ.filter (fun i : Fin n => i.1 < m)) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            dsimp only [im]
            omega
          have him_not : im ∉ Finset.univ.filter (fun i : Fin n => i.1 < m) := by simp [im]
          have ih' := ih w fun i hi => hw i (Nat.lt_succ_of_lt hi)
          have hwm : w im + 1 ≤ B := hw im (Nat.lt_succ_self m)
          rw [hsplit, Finset.sum_insert him_not]
          have hmul : w im * B ^ m + B ^ m ≤ B * B ^ m := by
            calc w im * B ^ m + B ^ m = (w im + 1) * B ^ m := by ring
              _ ≤ B * B ^ m := Nat.mul_le_mul_right _ hwm
          rw [pow_succ']
          dsimp only [im] at hmul ⊢
          omega
        · have hfilt : Finset.univ.filter (fun i : Fin n => i.1 < m + 1) =
              Finset.univ.filter (fun i : Fin n => i.1 < m) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hi := i.isLt
            omega
          have ih' := ih w fun i hi => hw i (Nat.lt_succ_of_lt hi)
          have hpow : B ^ m ≤ B ^ (m + 1) := by
            rw [pow_succ']
            exact Nat.le_mul_of_pos_left _ hB
          rw [hfilt]
          omega
    have weight_inj : ∀ w₁ w₂ : Fin n →₀ ℕ,
        (∀ i : Fin n, w₁ i < B) → (∀ i : Fin n, w₂ i < B) → wt w₁ = wt w₂ → w₁ = w₂ := by
      intro w₁ w₂ hw₁ hw₂ heq
      by_contra hne
      let diff := Finset.univ.filter (fun i : Fin n => w₁ i ≠ w₂ i)
      have hne_diff : diff.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        apply hne
        ext i
        by_contra hi
        have hmem : i ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [h0] at hmem
        exact Finset.notMem_empty i hmem
      let im := diff.max' hne_diff
      have him_ne : w₁ im ≠ w₂ im := (Finset.mem_filter.mp (Finset.max'_mem diff hne_diff)).2
      have hgt_eq : ∀ i : Fin n, im < i → w₁ i = w₂ i := fun i hi => by
        by_contra hni
        exact absurd hi (not_lt_of_ge (Finset.le_max' diff i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩)))
      have hsplit : ∀ w : Fin n →₀ ℕ,
          ∑ i : Fin n, w i * B ^ i.1 =
            (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < im.1), w i * B ^ i.1) +
            w im * B ^ im.1 +
            (∑ i ∈ Finset.univ.filter (fun i : Fin n => im < i), w i * B ^ i.1) := by
        intro w
        have h1 : (Finset.univ : Finset (Fin n)) =
            Finset.univ.filter (fun i => i.1 < im.1) ∪ ({im} ∪ Finset.univ.filter (fun i => im < i)) := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
            true_and, Fin.lt_def, true_iff]
          omega
        have hdisj1 : Disjoint (Finset.univ.filter (fun i : Fin n => i.1 < im.1))
            ({im} ∪ Finset.univ.filter (fun i : Fin n => im < i)) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          rw [Finset.mem_filter] at hi1
          rcases Finset.mem_union.mp hi2 with hi2' | hi2'
          · rw [Finset.mem_singleton] at hi2'; subst hi2'; omega
          · rw [Finset.mem_filter] at hi2'; exact absurd hi2'.2 (not_lt_of_gt hi1.2)
        have hdisj2 : Disjoint ({im} : Finset (Fin n)) (Finset.univ.filter (fun i : Fin n => im < i)) := by
          rw [Finset.disjoint_singleton_left, Finset.mem_filter]
          exact fun h => absurd h.2 (lt_irrefl _)
        conv_lhs =>
          rw [h1, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton, ← add_assoc]
      dsimp [wt] at heq
      rw [hsplit w₁, hsplit w₂] at heq
      have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin n => im < i), w₁ i * B ^ i.1 =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => im < i), w₂ i * B ^ i.1 :=
        Finset.sum_congr rfl fun i hi => by rw [hgt_eq i (Finset.mem_filter.mp hi).2]
      rw [htail] at heq
      have hlow1 := sum_pow_lt im.1 w₁ fun i _ => hw₁ i
      have hlow2 := sum_pow_lt im.1 w₂ fun i _ => hw₂ i
      rcases lt_or_gt_of_ne him_ne with hlt | hlt
      · have hmul : w₁ im * B ^ im.1 + B ^ im.1 ≤ w₂ im * B ^ im.1 := by
          calc w₁ im * B ^ im.1 + B ^ im.1 = (w₁ im + 1) * B ^ im.1 := by ring
            _ ≤ w₂ im * B ^ im.1 := Nat.mul_le_mul_right _ hlt
        omega
      · have hmul : w₂ im * B ^ im.1 + B ^ im.1 ≤ w₁ im * B ^ im.1 := by
          calc w₂ im * B ^ im.1 + B ^ im.1 = (w₂ im + 1) * B ^ im.1 := by ring
            _ ≤ w₁ im * B ^ im.1 := Nat.mul_le_mul_right _ hlt
        omega
    let Sa := a.support.filter (fun v => ∀ i ∈ A, v i ≤ 0)
    let Sb := b.support.filter (fun w => ∀ i ∈ A, w i ≤ 0)
    have ha_ne : Sa.Nonempty := by
      obtain ⟨v, hv, hva⟩ := ha
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hva⟩⟩
    have hb_ne : Sb.Nonempty := by
      obtain ⟨w, hw, hwb⟩ := hb
      exact ⟨w, Finset.mem_filter.mpr ⟨hw, hwb⟩⟩
    obtain ⟨u_max, hu_max_mem, hu_max_wt⟩ := Finset.exists_mem_eq_sup Sa ha_ne wt
    obtain ⟨v_max, hv_max_mem, hv_max_wt⟩ := Finset.exists_mem_eq_sup Sb hb_ne wt
    have hu_supp := (Finset.mem_filter.mp hu_max_mem).1
    have hv_supp := (Finset.mem_filter.mp hv_max_mem).1
    have hprod_coeff : (a * b).coeff (u_max + v_max) = a.coeff u_max * b.coeff v_max := by
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_single (u_max, v_max) ?_ ?_
      · rintro ⟨w₁, w₂⟩ hw hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hw
        by_cases hw1 : a.coeff w₁ = 0
        · rw [hw1, zero_mul]
        · by_cases hw2 : b.coeff w₂ = 0
          · rw [hw2, mul_zero]
          · have hmem1 : w₁ ∈ a.support := MvPolynomial.mem_support_iff.mpr hw1
            have hmem2 : w₂ ∈ b.support := MvPolynomial.mem_support_iff.mpr hw2
            by_cases h1A : ∀ i ∈ A, w₁ i ≤ 0
            · have h2A : ∀ i ∈ A, w₂ i ≤ 0 := fun i hiA => by
                have hle : (u_max + v_max) i = 0 := by
                  have hu0 := (Finset.mem_filter.mp hu_max_mem).2 i hiA
                  have hv0 := (Finset.mem_filter.mp hv_max_mem).2 i hiA
                  change u_max i + v_max i = 0; omega
                have hw_i : (w₁ + w₂) i = (u_max + v_max) i := by rw [hw]
                change w₁ i + w₂ i = (u_max + v_max) i at hw_i
                omega
              have hw1S : w₁ ∈ Sa := Finset.mem_filter.mpr ⟨hmem1, h1A⟩
              have hw2S : w₂ ∈ Sb := Finset.mem_filter.mpr ⟨hmem2, h2A⟩
              have hle1 : wt w₁ ≤ wt u_max := by rw [← hu_max_wt]; exact Finset.le_sup hw1S
              have hle2 : wt w₂ ≤ wt v_max := by rw [← hv_max_wt]; exact Finset.le_sup hw2S
              have hsum_wt : wt w₁ + wt w₂ = wt u_max + wt v_max := by
                rw [← hwt_add, ← hwt_add, hw]
              have hw1_wt : wt w₁ = wt u_max := by omega
              have hw2_wt : wt w₂ = wt v_max := by omega
              have hw1_eq := weight_inj w₁ u_max
                (hB_lt w₁ (Finset.mem_union_left _ hmem1))
                (hB_lt u_max (Finset.mem_union_left _ hu_supp)) hw1_wt
              have hw2_eq := weight_inj w₂ v_max
                (hB_lt w₂ (Finset.mem_union_right _ hmem2))
                (hB_lt v_max (Finset.mem_union_right _ hv_supp)) hw2_wt
              exact absurd (Prod.ext hw1_eq hw2_eq) hne
            · push Not at h1A
              obtain ⟨i, hiA, hi_pos⟩ := h1A
              have hu0 := (Finset.mem_filter.mp hu_max_mem).2 i hiA
              have hv0 := (Finset.mem_filter.mp hv_max_mem).2 i hiA
              have hw_i : (w₁ + w₂) i = (u_max + v_max) i := by rw [hw]
              change w₁ i + w₂ i = u_max i + v_max i at hw_i
              omega
      · intro hnot
        exfalso
        exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
    have hprod_supp : u_max + v_max ∈ (a * b).support := by
      rw [MvPolynomial.mem_support_iff, hprod_coeff]
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hu_supp)
        (MvPolynomial.mem_support_iff.mp hv_supp)
    obtain ⟨i, hiA, hi_pos⟩ := ((mem_monomPrime_iff K A (a * b)).mp hab) (u_max + v_max) hprod_supp
    have hu0 := (Finset.mem_filter.mp hu_max_mem).2 i hiA
    have hv0 := (Finset.mem_filter.mp hv_max_mem).2 i hiA
    change 0 < u_max i + v_max i at hi_pos
    omega

private lemma monomPrime_eq_iff {n : ℕ} (K : Type) [Field K] {A B : Finset (Fin n)} :
    Audit.A1673.monomPrime K A = Audit.A1673.monomPrime K B ↔ A = B := by
  constructor
  · intro heq
    ext i
    have hX : ∀ C : Finset (Fin n),
        (MvPolynomial.X i : MvPolynomial (Fin n) K) ∈ Audit.A1673.monomPrime K C ↔ i ∈ C := by
      intro C
      rw [mem_monomPrime_iff]
      constructor
      · intro h
        have hsupp : Finsupp.single i 1 ∈ (MvPolynomial.X i : MvPolynomial (Fin n) K).support := by
          rw [MvPolynomial.support_X]
          exact Finset.mem_singleton_self _
        obtain ⟨j, hjC, hj_pos⟩ := h _ hsupp
        by_cases hji : j = i
        · subst hji; exact hjC
        · rw [Finsupp.single_eq_of_ne hji] at hj_pos; omega
      · intro hiC v hv
        rw [MvPolynomial.support_X, Finset.mem_singleton] at hv
        subst hv
        exact ⟨i, hiC, by simp⟩
    rw [← hX A, ← hX B, heq]
  · intro h; subst h; rfl

private lemma prod_X_eq_monomial {ι : Type*} [DecidableEq ι] {n : ℕ} (K : Type) [Field K]
    (S : Finset ι) (c : ι → Fin n) :
    (∏ i ∈ S, (MvPolynomial.X (c i) : MvPolynomial (Fin n) K)) =
      MvPolynomial.monomial (∑ i ∈ S, Finsupp.single (c i) 1) (1 : K) := by
  induction S using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma prod_monomPrime_eq_span {ι : Type*} [DecidableEq ι] {n : ℕ} (hn : 1 ≤ n)
    (K : Type) [Field K] (S : Finset ι) (F : ι → Finset (Fin n)) :
    (∏ i ∈ S, Audit.A1673.monomPrime K (F i)) =
      Ideal.span {f : MvPolynomial (Fin n) K |
        ∃ c : ι → Fin n, (∀ i ∈ S, c i ∈ F i) ∧
          f = MvPolynomial.monomial (∑ i ∈ S, Finsupp.single (c i) 1) (1 : K)} := by
  apply le_antisymm
  · induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Ideal.one_eq_top]
      have h1 : (1 : MvPolynomial (Fin n) K) ∈
          Ideal.span {f : MvPolynomial (Fin n) K |
            ∃ c : ι → Fin n, (∀ i ∈ (∅ : Finset ι), c i ∈ F i) ∧
              f = MvPolynomial.monomial (∑ i ∈ (∅ : Finset ι), Finsupp.single (c i) 1) (1 : K)} := by
        refine Ideal.subset_span ⟨fun _ => ⟨0, hn⟩, fun _ h => False.elim (Finset.notMem_empty _ h), ?_⟩
        rw [Finset.sum_empty]
        simp
      rw [Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hmul : Audit.A1673.monomPrime K (F a) * (∏ i ∈ s, Audit.A1673.monomPrime K (F i)) ≤
          Audit.A1673.monomPrime K (F a) *
            Ideal.span {f : MvPolynomial (Fin n) K |
              ∃ c : ι → Fin n, (∀ i ∈ s, c i ∈ F i) ∧
                f = MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (c i) 1) (1 : K)} :=
        Ideal.mul_mono_right ih
      refine hmul.trans ?_
      rw [Audit.A1673.monomPrime, Audit.A1673.monomPrimeOn, Ideal.span_mul_span, Ideal.span_le]
      rintro _ ⟨_, ⟨j, hj, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
      rw [Finset.mem_coe] at hj
      refine Ideal.subset_span ⟨fun i => if i = a then j else c i, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | his
        · simp [hj]
        · have hne : i ≠ a := fun h => ha (h ▸ his)
          simp [hne, hc i his]
      · change (MvPolynomial.X j : MvPolynomial (Fin n) K) *
            MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (c i) 1) (1 : K) =
          MvPolynomial.monomial (∑ i ∈ insert a s, Finsupp.single (if i = a then j else c i) 1) (1 : K)
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        refine congrArg (fun t => MvPolynomial.monomial t (1 : K)) ?_
        rw [Finset.sum_insert ha]
        simp only [ite_true]
        exact congrArg (Finsupp.single j 1 + ·)
          (Finset.sum_congr rfl fun i his => by
            have hne : i ≠ a := fun h => ha (h ▸ his)
            simp only [hne, ↓reduceIte])
  · rw [Ideal.span_le]
    rintro _ ⟨c, hc, rfl⟩
    rw [SetLike.mem_coe, ← prod_X_eq_monomial K S c]
    exact Ideal.prod_mem_prod fun i hi => by
      rw [Audit.A1673.monomPrime, Audit.A1673.monomPrimeOn]
      exact Ideal.subset_span ⟨c i, hc i hi, rfl⟩

private lemma prod_monomPrime_mem_iff {ι : Type*} [DecidableEq ι] {n : ℕ} (hn : 1 ≤ n)
    (K : Type) [Field K] (S : Finset ι) (F : ι → Finset (Fin n))
    (f : MvPolynomial (Fin n) K) :
    f ∈ (∏ i ∈ S, Audit.A1673.monomPrime K (F i)) ↔
      ∀ v ∈ f.support, ∃ c : ι → Fin n, (∀ i ∈ S, c i ∈ F i) ∧
        ∑ i ∈ S, Finsupp.single (c i) 1 ≤ v := by
  letI : DecidableEq K := Classical.decEq K
  rw [prod_monomPrime_eq_span hn]
  let T : Set (Fin n →₀ ℕ) :=
    {w | ∃ c : ι → Fin n, (∀ i ∈ S, c i ∈ F i) ∧ w = ∑ i ∈ S, Finsupp.single (c i) 1}
  let J : Ideal (MvPolynomial (Fin n) K) :=
    { carrier := {g | ∀ v ∈ g.support, ∃ w ∈ T, w ≤ v}
      add_mem' := fun {g h} hg hh v hv => by
        rcases Finset.mem_union.mp (MvPolynomial.support_add hv) with hv1 | hv2
        · exact hg v hv1
        · exact hh v hv2
      zero_mem' := fun v hv => by simp at hv
      smul_mem' := fun g h hh w hw => by
        rcases Finset.mem_add.mp (MvPolynomial.support_mul g h hw) with ⟨u, _, v, hv, rfl⟩
        obtain ⟨w0, hw0T, hw0v⟩ := hh v hv
        exact ⟨w0, hw0T, hw0v.trans (le_add_self)⟩ }
  constructor
  · intro hf
    have hle : Ideal.span {f : MvPolynomial (Fin n) K |
        ∃ c : ι → Fin n, (∀ i ∈ S, c i ∈ F i) ∧
          f = MvPolynomial.monomial (∑ i ∈ S, Finsupp.single (c i) 1) (1 : K)} ≤ J := by
      rw [Ideal.span_le]
      rintro _ ⟨c, hc, rfl⟩ v hv
      change v ∈ (MvPolynomial.monomial (∑ i ∈ S, Finsupp.single (c i) 1) (1 : K)).support at hv
      simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte,
        Finset.mem_singleton] at hv
      subst hv
      exact ⟨∑ i ∈ S, Finsupp.single (c i) 1, ⟨c, hc, rfl⟩, le_rfl⟩
    intro v hv
    obtain ⟨w, ⟨c, hc, rfl⟩, hle'⟩ := hle hf v hv
    exact ⟨c, hc, hle'⟩
  · intro hf
    rw [← MvPolynomial.support_sum_monomial_coeff f]
    refine Ideal.sum_mem _ fun v hv => ?_
    obtain ⟨c, hc, hle⟩ := hf v hv
    have hmul : MvPolynomial.monomial v (f.coeff v) =
        MvPolynomial.C (f.coeff v) *
          MvPolynomial.monomial (v - ∑ i ∈ S, Finsupp.single (c i) 1) (1 : K) *
          MvPolynomial.monomial (∑ i ∈ S, Finsupp.single (c i) 1) (1 : K) := by
      rw [MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one,
        tsub_add_cancel_of_le hle]
    rw [hmul]
    refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨c, hc, rfl⟩)

private lemma prod_monomPrime_is_monomial {ι : Type*} [DecidableEq ι] {n : ℕ} (hn : 1 ≤ n)
    (K : Type) [Field K] (S : Finset ι) (F : ι → Finset (Fin n)) :
    ∀ f ∈ (∏ i ∈ S, Audit.A1673.monomPrime K (F i)),
      ∀ v ∈ f.support, MvPolynomial.monomial v (1 : K) ∈
        (∏ i ∈ S, Audit.A1673.monomPrime K (F i)) := by
  letI : DecidableEq K := Classical.decEq K
  intro f hf v hv
  rw [prod_monomPrime_mem_iff hn] at hf ⊢
  intro w hw
  simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hw
  rw [hw]
  exact hf v hv

private lemma assSet_monomial_witness {n : ℕ} (K : Type) [Field K]
    (J : Ideal (MvPolynomial (Fin n) K))
    (hJ_mon : ∀ f ∈ J, ∀ v ∈ f.support, MvPolynomial.monomial v (1 : K) ∈ J)
    (P : Ideal (MvPolynomial (Fin n) K))
    (hP : P ∈ Audit.A1673.assSet J) :
    ∃ (A : Finset (Fin n)) (v : Fin n →₀ ℕ),
      P = Audit.A1673.monomPrime K A ∧
      MvPolynomial.monomial v (1 : K) ∉ J ∧
      (∀ i ∈ A, MvPolynomial.X i * MvPolynomial.monomial v (1 : K) ∈ J) ∧
      (∀ u : Fin n →₀ ℕ, (∀ i ∈ A, u i = 0) → MvPolynomial.monomial (v + u) (1 : K) ∉ J) := by
  letI : DecidableEq K := Classical.decEq K
  let R := MvPolynomial (Fin n) K
  letI : DecidablePred (fun v : Fin n →₀ ℕ => MvPolynomial.monomial v (1 : K) ∈ J) :=
    Classical.decPred _
  letI : DecidablePred (fun w : Fin n →₀ ℕ => MvPolynomial.monomial w (1 : K) ∈ P) :=
    Classical.decPred _
  letI : DecidablePred (fun i : Fin n => (MvPolynomial.X i : R) ∈ P) :=
    Classical.decPred _
  rw [Audit.A1673.assSet, associatedPrimes, Set.mem_ofPred_eq, isAssociatedPrime_iff] at hP
  obtain ⟨hPrime, x, hcol⟩ := hP
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hP_mon : ∀ k : ℕ, ∀ f0 : R,
      P = Submodule.colon (⊥ : Submodule R (R ⧸ J)) {Ideal.Quotient.mk J f0} →
      (f0.support.filter (fun v => MvPolynomial.monomial v (1 : K) ∉ J)).card = k →
      ∀ g ∈ P, ∀ u ∈ g.support, MvPolynomial.monomial u (1 : K) ∈ P := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro f0 hf0_col hf0_card g hgP u hu
      let f_out : R := ∑ v ∈ f0.support with MvPolynomial.monomial v (1 : K) ∉ J,
        MvPolynomial.monomial v (f0.coeff v)
      have hf_diff : f0 - f_out ∈ J := by
        have hdecomp : f0 = ∑ v ∈ f0.support, MvPolynomial.monomial v (f0.coeff v) :=
          (MvPolynomial.support_sum_monomial_coeff f0).symm
        have hsub : f0 - f_out = ∑ v ∈ f0.support with MvPolynomial.monomial v (1 : K) ∈ J,
            MvPolynomial.monomial v (f0.coeff v) := by
          apply sub_eq_iff_eq_add.mpr
          conv_lhs => rw [hdecomp]
          rw [← Finset.sum_filter_add_sum_filter_not f0.support
            (fun v => MvPolynomial.monomial v (1 : K) ∈ J)]
        rw [hsub]
        refine Ideal.sum_mem _ fun v hv => ?_
        have hvJ : MvPolynomial.monomial v (1 : K) ∈ J := (Finset.mem_filter.mp hv).2
        rw [show MvPolynomial.monomial v (f0.coeff v) =
            MvPolynomial.C (f0.coeff v) * MvPolynomial.monomial v (1 : K) by
          rw [MvPolynomial.C_mul_monomial, mul_one]]
        exact J.mul_mem_left _ hvJ
      have hmk_eq : Ideal.Quotient.mk J f0 = Ideal.Quotient.mk J f_out :=
        Ideal.Quotient.eq.mpr hf_diff
      rw [hmk_eq] at hf0_col
      have hf_out_not_J : f_out ∉ J := by
        intro hmem
        have hx0 : Ideal.Quotient.mk J f_out = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
        have h1 : (1 : R) ∈ P := by
          rw [hf0_col, Submodule.mem_colon_singleton, one_smul, hx0]
          exact Submodule.zero_mem _
        exact hPrime.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
      have hf_out_ne : f_out.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        apply hf_out_not_J
        rw [MvPolynomial.support_eq_empty.mp h0]
        exact J.zero_mem
      have hf_out_supp : f_out.support ⊆ f0.support.filter (fun v => MvPolynomial.monomial v (1 : K) ∉ J) := by
        intro v hv
        by_contra hnot
        have h0 : f_out.coeff v = 0 := by
          dsimp [f_out]
          rw [MvPolynomial.coeff_sum]
          refine Finset.sum_eq_zero fun w hw => ?_
          have hne : w ≠ v := fun h => hnot (h ▸ hw)
          rw [MvPolynomial.coeff_monomial]; simp [hne]
        exact MvPolynomial.mem_support_iff.mp hv h0
      by_contra hu_not
      let g_bad : R := ∑ w ∈ g.support with MvPolynomial.monomial w (1 : K) ∉ P,
        MvPolynomial.monomial w (g.coeff w)
      have hg_diff : g - g_bad ∈ P := by
        have hdecomp : g = ∑ w ∈ g.support, MvPolynomial.monomial w (g.coeff w) :=
          (MvPolynomial.support_sum_monomial_coeff g).symm
        have hsub : g - g_bad = ∑ w ∈ g.support with MvPolynomial.monomial w (1 : K) ∈ P,
            MvPolynomial.monomial w (g.coeff w) := by
          apply sub_eq_iff_eq_add.mpr
          conv_lhs => rw [hdecomp]
          rw [← Finset.sum_filter_add_sum_filter_not g.support
            (fun w => MvPolynomial.monomial w (1 : K) ∈ P)]
        rw [hsub]
        refine Ideal.sum_mem _ fun w hw => ?_
        have hwP : MvPolynomial.monomial w (1 : K) ∈ P := (Finset.mem_filter.mp hw).2
        rw [show MvPolynomial.monomial w (g.coeff w) =
            MvPolynomial.C (g.coeff w) * MvPolynomial.monomial w (1 : K) by
          rw [MvPolynomial.C_mul_monomial, mul_one]]
        exact P.mul_mem_left _ hwP
      have hg_bad_P : g_bad ∈ P := by
        have h := P.sub_mem hgP hg_diff
        simpa using h
      have hu_in_gbad : u ∈ g_bad.support := by
        rw [MvPolynomial.mem_support_iff]
        dsimp [g_bad]
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single u]
        · rw [MvPolynomial.coeff_monomial]; simp
          exact MvPolynomial.mem_support_iff.mp hu
        · intro w _ hwu
          rw [MvPolynomial.coeff_monomial]; simp [hwu]
        · intro hu'
          exact absurd (Finset.mem_filter.mpr ⟨hu, hu_not⟩) hu'
      have hg_bad_ne : g_bad.support.Nonempty := ⟨u, hu_in_gbad⟩
      have hg_bad_supp : ∀ w ∈ g_bad.support, MvPolynomial.monomial w (1 : K) ∉ P := by
        intro w hw
        by_contra hP_mem
        have h0 : g_bad.coeff w = 0 := by
          dsimp [g_bad]
          rw [MvPolynomial.coeff_sum]
          refine Finset.sum_eq_zero fun y hy => ?_
          have hne : y ≠ w := fun h => (Finset.mem_filter.mp hy).2 (h ▸ hP_mem)
          rw [MvPolynomial.coeff_monomial]; simp [hne]
        exact MvPolynomial.mem_support_iff.mp hw h0
      let S := g_bad.support ∪ f_out.support
      let B : ℕ := S.sup (fun w => Finset.univ.sup (fun i : Fin n => w i)) + 1
      have hB : 0 < B := Nat.succ_pos _
      let wt (w : Fin n →₀ ℕ) : ℕ := ∑ i : Fin n, w i * B ^ i.1
      have hB_lt : ∀ w ∈ S, ∀ i : Fin n, w i < B := fun w hw i => by
        have h1 : w i ≤ Finset.univ.sup (fun j : Fin n => w j) :=
          Finset.le_sup (f := fun j : Fin n => w j) (Finset.mem_univ i)
        have h2 : Finset.univ.sup (fun j : Fin n => w j) ≤
            S.sup (fun w => Finset.univ.sup (fun j : Fin n => w j)) :=
          Finset.le_sup (f := fun w => Finset.univ.sup (fun j : Fin n => w j)) hw
        omega
      have sum_pow_lt : ∀ (m : ℕ) (w : Fin n → ℕ), (∀ i : Fin n, i.1 < m → w i < B) →
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < m), w i * B ^ i.1 < B ^ m := by
        intro m
        induction m with
        | zero =>
          intro w _
          have h0 : Finset.univ.filter (fun i : Fin n => i.1 < 0) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun i _ => by omega
          rw [h0, Finset.sum_empty, pow_zero]
          exact Nat.zero_lt_one
        | succ m ih_m =>
          intro w hw
          by_cases hm : m < n
          · let im : Fin n := ⟨m, hm⟩
            have hsplit : Finset.univ.filter (fun i : Fin n => i.1 < m + 1) =
                insert im (Finset.univ.filter (fun i : Fin n => i.1 < m)) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff]
              dsimp only [im]
              omega
            have him_not : im ∉ Finset.univ.filter (fun i : Fin n => i.1 < m) := by simp [im]
            have ih' := ih_m w fun i hi => hw i (Nat.lt_succ_of_lt hi)
            have hwm : w im + 1 ≤ B := hw im (Nat.lt_succ_self m)
            rw [hsplit, Finset.sum_insert him_not]
            have hmul : w im * B ^ m + B ^ m ≤ B * B ^ m := by
              calc w im * B ^ m + B ^ m = (w im + 1) * B ^ m := by ring
                _ ≤ B * B ^ m := Nat.mul_le_mul_right _ hwm
            rw [pow_succ']
            dsimp only [im] at hmul ⊢
            omega
          · have hfilt : Finset.univ.filter (fun i : Fin n => i.1 < m + 1) =
                Finset.univ.filter (fun i : Fin n => i.1 < m) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hi := i.isLt
              omega
            have ih' := ih_m w fun i hi => hw i (Nat.lt_succ_of_lt hi)
            have hpow : B ^ m ≤ B ^ (m + 1) := by
              rw [pow_succ']
              exact Nat.le_mul_of_pos_left _ hB
            rw [hfilt]
            omega
      have weight_inj : ∀ w₁ w₂ : Fin n →₀ ℕ,
          (∀ i : Fin n, w₁ i < B) → (∀ i : Fin n, w₂ i < B) → wt w₁ = wt w₂ → w₁ = w₂ := by
        intro w₁ w₂ hw₁ hw₂ heq
        by_contra hne
        let diff := Finset.univ.filter (fun i : Fin n => w₁ i ≠ w₂ i)
        have hne_diff : diff.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h0
          apply hne
          ext i
          by_contra hi
          have hmem : i ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          rw [h0] at hmem
          exact Finset.notMem_empty i hmem
        let im := diff.max' hne_diff
        have him_ne : w₁ im ≠ w₂ im := (Finset.mem_filter.mp (Finset.max'_mem diff hne_diff)).2
        have hgt_eq : ∀ i : Fin n, im < i → w₁ i = w₂ i := fun i hi => by
          by_contra hni
          exact absurd hi (not_lt_of_ge (Finset.le_max' diff i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩)))
        have hsplit : ∀ w : Fin n →₀ ℕ,
            ∑ i : Fin n, w i * B ^ i.1 =
              (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < im.1), w i * B ^ i.1) +
              w im * B ^ im.1 +
              (∑ i ∈ Finset.univ.filter (fun i : Fin n => im < i), w i * B ^ i.1) := by
          intro w
          have h1 : (Finset.univ : Finset (Fin n)) =
              Finset.univ.filter (fun i => i.1 < im.1) ∪ ({im} ∪ Finset.univ.filter (fun i => im < i)) := by
            ext i
            simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
              true_and, Fin.lt_def, true_iff]
            omega
          have hdisj1 : Disjoint (Finset.univ.filter (fun i : Fin n => i.1 < im.1))
              ({im} ∪ Finset.univ.filter (fun i : Fin n => im < i)) := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            rw [Finset.mem_filter] at hi1
            rcases Finset.mem_union.mp hi2 with hi2' | hi2'
            · rw [Finset.mem_singleton] at hi2'; subst hi2'; omega
            · rw [Finset.mem_filter] at hi2'; exact absurd hi2'.2 (not_lt_of_gt hi1.2)
          have hdisj2 : Disjoint ({im} : Finset (Fin n)) (Finset.univ.filter (fun i : Fin n => im < i)) := by
            rw [Finset.disjoint_singleton_left, Finset.mem_filter]
            exact fun h => absurd h.2 (lt_irrefl _)
          conv_lhs =>
            rw [h1, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton, ← add_assoc]
        dsimp [wt] at heq
        rw [hsplit w₁, hsplit w₂] at heq
        have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin n => im < i), w₁ i * B ^ i.1 =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => im < i), w₂ i * B ^ i.1 :=
          Finset.sum_congr rfl fun i hi => by rw [hgt_eq i (Finset.mem_filter.mp hi).2]
        rw [htail] at heq
        have hlow1 := sum_pow_lt im.1 w₁ fun i _ => hw₁ i
        have hlow2 := sum_pow_lt im.1 w₂ fun i _ => hw₂ i
        rcases lt_or_gt_of_ne him_ne with hlt | hlt
        · have hmul : w₁ im * B ^ im.1 + B ^ im.1 ≤ w₂ im * B ^ im.1 := by
            calc w₁ im * B ^ im.1 + B ^ im.1 = (w₁ im + 1) * B ^ im.1 := by ring
              _ ≤ w₂ im * B ^ im.1 := Nat.mul_le_mul_right _ hlt
          omega
        · have hmul : w₂ im * B ^ im.1 + B ^ im.1 ≤ w₁ im * B ^ im.1 := by
            calc w₂ im * B ^ im.1 + B ^ im.1 = (w₂ im + 1) * B ^ im.1 := by ring
              _ ≤ w₁ im * B ^ im.1 := Nat.mul_le_mul_right _ hlt
          omega
      have hwt_add : ∀ w₁ w₂ : Fin n →₀ ℕ, wt (w₁ + w₂) = wt w₁ + wt w₂ := fun w₁ w₂ => by
        dsimp [wt]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (w₁ i + w₂ i) * B ^ i.1 = w₁ i * B ^ i.1 + w₂ i * B ^ i.1
        rw [add_mul]
      obtain ⟨u_max, hu_max_mem, hu_max_wt⟩ := Finset.exists_mem_eq_sup g_bad.support hg_bad_ne wt
      obtain ⟨v_max, hv_max_mem, hv_max_wt⟩ := Finset.exists_mem_eq_sup f_out.support hf_out_ne wt
      have hprod_coeff : (g_bad * f_out).coeff (u_max + v_max) = g_bad.coeff u_max * f_out.coeff v_max := by
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_single (u_max, v_max) ?_ ?_
        · rintro ⟨w₁, w₂⟩ hw hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hw
          by_cases hw1 : g_bad.coeff w₁ = 0
          · rw [hw1, zero_mul]
          · by_cases hw2 : f_out.coeff w₂ = 0
            · rw [hw2, mul_zero]
            · exfalso
              have hmem1 : w₁ ∈ g_bad.support := MvPolynomial.mem_support_iff.mpr hw1
              have hmem2 : w₂ ∈ f_out.support := MvPolynomial.mem_support_iff.mpr hw2
              have hle1 : wt w₁ ≤ wt u_max := by rw [← hu_max_wt]; exact Finset.le_sup hmem1
              have hle2 : wt w₂ ≤ wt v_max := by rw [← hv_max_wt]; exact Finset.le_sup hmem2
              have hsum_wt : wt w₁ + wt w₂ = wt u_max + wt v_max := by
                rw [← hwt_add, ← hwt_add, hw]
              have hw1_wt : wt w₁ = wt u_max := by omega
              have hw2_wt : wt w₂ = wt v_max := by omega
              have hw1_eq := weight_inj w₁ u_max
                (hB_lt w₁ (Finset.mem_union_left _ hmem1))
                (hB_lt u_max (Finset.mem_union_left _ hu_max_mem)) hw1_wt
              have hw2_eq := weight_inj w₂ v_max
                (hB_lt w₂ (Finset.mem_union_right _ hmem2))
                (hB_lt v_max (Finset.mem_union_right _ hv_max_mem)) hw2_wt
              exact hne (Prod.ext hw1_eq hw2_eq)
        · intro hnot
          exfalso
          exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
      have hprod_in_supp : u_max + v_max ∈ (g_bad * f_out).support := by
        rw [MvPolynomial.mem_support_iff, hprod_coeff]
        exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hu_max_mem)
          (MvPolynomial.mem_support_iff.mp hv_max_mem)
      have hprod_in_J : g_bad * f_out ∈ J := by
        have hx0 : g_bad • Ideal.Quotient.mk J f_out ∈ (⊥ : Submodule R (R ⧸ J)) := by
          rw [← Submodule.mem_colon_singleton, ← hf0_col]
          exact hg_bad_P
        rw [Submodule.mem_bot] at hx0
        exact Ideal.Quotient.eq_zero_iff_mem.mp hx0
      have huv_in_J : MvPolynomial.monomial (u_max + v_max) (1 : K) ∈ J :=
        hJ_mon (g_bad * f_out) hprod_in_J (u_max + v_max) hprod_in_supp
      let m : R := MvPolynomial.monomial u_max (1 : K)
      have hm_not_P : m ∉ P := hg_bad_supp u_max hu_max_mem
      let f_next : R := m * f_out
      have hfnext_col : P = Submodule.colon (⊥ : Submodule R (R ⧸ J)) {Ideal.Quotient.mk J f_next} := by
        apply le_antisymm
        · intro q hqP
          rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
          change Ideal.Quotient.mk J (q * f_next) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          have hqf : q * f_out ∈ J := by
            have hx0 : q • Ideal.Quotient.mk J f_out ∈ (⊥ : Submodule R (R ⧸ J)) := by
              rw [← Submodule.mem_colon_singleton, ← hf0_col]
              exact hqP
            rw [Submodule.mem_bot] at hx0
            exact Ideal.Quotient.eq_zero_iff_mem.mp hx0
          rw [show q * f_next = m * (q * f_out) by dsimp [f_next]; ring]
          exact J.mul_mem_left m hqf
        · intro q hq
          rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at hq
          change Ideal.Quotient.mk J (q * f_next) = 0 at hq
          rw [Ideal.Quotient.eq_zero_iff_mem] at hq
          have hqm_P : q * m ∈ P := by
            rw [hf0_col, Submodule.mem_colon_singleton, Submodule.mem_bot]
            change Ideal.Quotient.mk J ((q * m) * f_out) = 0
            rw [mul_assoc]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr hq
          rcases hPrime.mem_or_mem hqm_P with hqP | hmP
          · exact hqP
          · exact absurd hmP hm_not_P
      have hcard_lt : (f_next.support.filter (fun w => MvPolynomial.monomial w (1 : K) ∉ J)).card < k := by
        have hsub : f_next.support.filter (fun w => MvPolynomial.monomial w (1 : K) ∉ J) ⊆
            (f_out.support.erase v_max).image (fun v => u_max + v) := by
          intro w hw
          rw [Finset.mem_filter] at hw
          obtain ⟨hw_supp, hw_not_J⟩ := hw
          have hm_add := MvPolynomial.support_mul m f_out hw_supp
          rcases Finset.mem_add.mp hm_add with ⟨u1, hu1, v1, hv1, rfl⟩
          have hu1_eq : u1 = u_max := by
            dsimp [m] at hu1
            simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte,
              Finset.mem_singleton] at hu1
            exact hu1
          subst hu1_eq
          have hv1_ne : v1 ≠ v_max := by
            intro h
            subst h
            exact hw_not_J huv_in_J
          exact Finset.mem_image.mpr ⟨v1, Finset.mem_erase.mpr ⟨hv1_ne, hv1⟩, rfl⟩
        calc (f_next.support.filter (fun w => MvPolynomial.monomial w (1 : K) ∉ J)).card
            ≤ ((f_out.support.erase v_max).image (fun v => u_max + v)).card := Finset.card_le_card hsub
          _ ≤ (f_out.support.erase v_max).card := Finset.card_image_le
          _ < f_out.support.card := Finset.card_erase_lt_of_mem hv_max_mem
          _ ≤ (f0.support.filter (fun v => MvPolynomial.monomial v (1 : K) ∉ J)).card :=
            Finset.card_le_card hf_out_supp
          _ = k := hf0_card
      exact hu_not (ih _ hcard_lt f_next hfnext_col rfl g hgP u hu)
  have hP_is_mon : ∀ g ∈ P, ∀ u ∈ g.support, MvPolynomial.monomial u (1 : K) ∈ P :=
    hP_mon _ f hcol rfl
  let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => MvPolynomial.X i ∈ P)
  have hPA : P = Audit.A1673.monomPrime K A := by
    refine le_antisymm ?_ ?_
    · intro g hgP
      rw [mem_monomPrime_iff]
      intro u hu
      have hmonP : MvPolynomial.monomial u (1 : K) ∈ P := hP_is_mon g hgP u hu
      rw [← prod_X_pow_univ K u] at hmonP
      by_contra hnone
      push Not at hnone
      have hex : ∃ i : Fin n, u i ≠ 0 ∧ (MvPolynomial.X i : R) ∈ P := by
        have hp := hPrime.prod_mem_iff.mp hmonP
        obtain ⟨i, _, hi⟩ := hp
        by_cases hui : u i = 0
        · exfalso
          rw [hui, pow_zero] at hi
          exact hPrime.ne_top (Ideal.eq_top_of_isUnit_mem P hi isUnit_one)
        · exact ⟨i, hui, hPrime.mem_of_pow_mem _ hi⟩
      obtain ⟨i, hui_ne, hiP⟩ := hex
      have hle0 := hnone i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiP⟩)
      omega
    · unfold Audit.A1673.monomPrime Audit.A1673.monomPrimeOn
      rw [Ideal.span_le]
      rintro _ ⟨i, hiA, rfl⟩
      rw [Finset.mem_coe] at hiA
      exact (Finset.mem_filter.mp hiA).2
  have hwit : ∀ k : ℕ, ∀ f0 : R,
      P = Submodule.colon (⊥ : Submodule R (R ⧸ J)) {Ideal.Quotient.mk J f0} →
      (f0.support.filter (fun v => MvPolynomial.monomial v (1 : K) ∉ J)).card = k →
      ∃ v : Fin n →₀ ℕ,
        MvPolynomial.monomial v (1 : K) ∉ J ∧
        (∀ i ∈ A, MvPolynomial.X i * MvPolynomial.monomial v (1 : K) ∈ J) ∧
        (∀ u : Fin n →₀ ℕ, (∀ i ∈ A, u i = 0) → MvPolynomial.monomial (v + u) (1 : K) ∉ J) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro f0 hf0_col hf0_card
      let f_out : R := ∑ v ∈ f0.support with MvPolynomial.monomial v (1 : K) ∉ J,
        MvPolynomial.monomial v (f0.coeff v)
      have hf_diff : f0 - f_out ∈ J := by
        have hdecomp : f0 = ∑ v ∈ f0.support, MvPolynomial.monomial v (f0.coeff v) :=
          (MvPolynomial.support_sum_monomial_coeff f0).symm
        have hsub : f0 - f_out = ∑ v ∈ f0.support with MvPolynomial.monomial v (1 : K) ∈ J,
            MvPolynomial.monomial v (f0.coeff v) := by
          apply sub_eq_iff_eq_add.mpr
          conv_lhs => rw [hdecomp]
          rw [← Finset.sum_filter_add_sum_filter_not f0.support
            (fun v => MvPolynomial.monomial v (1 : K) ∈ J)]
        rw [hsub]
        refine Ideal.sum_mem _ fun v hv => ?_
        have hvJ : MvPolynomial.monomial v (1 : K) ∈ J := (Finset.mem_filter.mp hv).2
        rw [show MvPolynomial.monomial v (f0.coeff v) =
            MvPolynomial.C (f0.coeff v) * MvPolynomial.monomial v (1 : K) by
          rw [MvPolynomial.C_mul_monomial, mul_one]]
        exact J.mul_mem_left _ hvJ
      rw [Ideal.Quotient.eq.mpr hf_diff] at hf0_col
      have hf_out_not_J : f_out ∉ J := by
        intro hmem
        have hx0 : Ideal.Quotient.mk J f_out = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
        have h1 : (1 : R) ∈ P := by
          rw [hf0_col, Submodule.mem_colon_singleton, one_smul, hx0]
          exact Submodule.zero_mem _
        exact hPrime.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
      have hf_out_ne : f_out.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        apply hf_out_not_J
        rw [MvPolynomial.support_eq_empty.mp h0]
        exact J.zero_mem
      have hf_out_supp : f_out.support ⊆ f0.support.filter (fun v => MvPolynomial.monomial v (1 : K) ∉ J) := by
        intro v hv
        by_contra hnot
        have h0 : f_out.coeff v = 0 := by
          dsimp [f_out]
          rw [MvPolynomial.coeff_sum]
          refine Finset.sum_eq_zero fun w hw => ?_
          have hne : w ≠ v := fun h => hnot (h ▸ hw)
          rw [MvPolynomial.coeff_monomial]; simp [hne]
        exact MvPolynomial.mem_support_iff.mp hv h0
      by_cases hex : ∃ v0 ∈ f_out.support, ∃ u_bad : Fin n →₀ ℕ,
          (∀ i ∈ A, u_bad i = 0) ∧ MvPolynomial.monomial (v0 + u_bad) (1 : K) ∈ J
      · obtain ⟨v0, hv0_mem, u_bad, hu_bad_A, huv_J⟩ := hex
        let m : R := MvPolynomial.monomial u_bad (1 : K)
        have hm_not_P : m ∉ P := by
          rw [hPA, mem_monomPrime_iff]
          intro h
          have hsupp : u_bad ∈ m.support := by
            dsimp [m]
            simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte,
              Finset.mem_singleton_self]
          obtain ⟨i, hiA, hi_pos⟩ := h u_bad hsupp
          have := hu_bad_A i hiA
          omega
        let f_next : R := m * f_out
        have hfnext_col : P = Submodule.colon (⊥ : Submodule R (R ⧸ J)) {Ideal.Quotient.mk J f_next} := by
          apply le_antisymm
          · intro q hqP
            rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
            change Ideal.Quotient.mk J (q * f_next) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem]
            have hqf : q * f_out ∈ J := by
              have hx0 : q • Ideal.Quotient.mk J f_out ∈ (⊥ : Submodule R (R ⧸ J)) := by
                rw [← Submodule.mem_colon_singleton, ← hf0_col]
                exact hqP
              rw [Submodule.mem_bot] at hx0
              exact Ideal.Quotient.eq_zero_iff_mem.mp hx0
            rw [show q * f_next = m * (q * f_out) by dsimp [f_next]; ring]
            exact J.mul_mem_left m hqf
          · intro q hq
            rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at hq
            change Ideal.Quotient.mk J (q * f_next) = 0 at hq
            rw [Ideal.Quotient.eq_zero_iff_mem] at hq
            have hqm_P : q * m ∈ P := by
              rw [hf0_col, Submodule.mem_colon_singleton, Submodule.mem_bot]
              change Ideal.Quotient.mk J ((q * m) * f_out) = 0
              rw [mul_assoc]
              exact Ideal.Quotient.eq_zero_iff_mem.mpr hq
            rcases hPrime.mem_or_mem hqm_P with hqP | hmP
            · exact hqP
            · exact absurd hmP hm_not_P
        have hcard_lt : (f_next.support.filter (fun w => MvPolynomial.monomial w (1 : K) ∉ J)).card < k := by
          have hsub : f_next.support.filter (fun w => MvPolynomial.monomial w (1 : K) ∉ J) ⊆
              (f_out.support.erase v0).image (fun v => u_bad + v) := by
            intro w hw
            rw [Finset.mem_filter] at hw
            obtain ⟨hw_supp, hw_not_J⟩ := hw
            have hm_add := MvPolynomial.support_mul m f_out hw_supp
            rcases Finset.mem_add.mp hm_add with ⟨u1, hu1, v1, hv1, rfl⟩
            have hu1_eq : u1 = u_bad := by
              dsimp [m] at hu1
              simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte,
                Finset.mem_singleton] at hu1
              exact hu1
            subst hu1_eq
            have hv1_ne : v1 ≠ v0 := by
              intro h
              subst h
              rw [add_comm] at hw_not_J
              exact hw_not_J huv_J
            exact Finset.mem_image.mpr ⟨v1, Finset.mem_erase.mpr ⟨hv1_ne, hv1⟩, rfl⟩
          calc (f_next.support.filter (fun w => MvPolynomial.monomial w (1 : K) ∉ J)).card
              ≤ ((f_out.support.erase v0).image (fun v => u_bad + v)).card := Finset.card_le_card hsub
            _ ≤ (f_out.support.erase v0).card := Finset.card_image_le
            _ < f_out.support.card := Finset.card_erase_lt_of_mem hv0_mem
            _ ≤ (f0.support.filter (fun v => MvPolynomial.monomial v (1 : K) ∉ J)).card :=
              Finset.card_le_card hf_out_supp
            _ = k := hf0_card
        exact ih _ hcard_lt f_next hfnext_col rfl
      · push Not at hex
        obtain ⟨v, hv⟩ := hf_out_ne
        refine ⟨v, (Finset.mem_filter.mp (hf_out_supp hv)).2, ?_, hex v hv⟩
        intro i hiA
        have hiP : (MvPolynomial.X i : R) ∈ P := by
          rw [hPA]
          unfold Audit.A1673.monomPrime Audit.A1673.monomPrimeOn
          exact Ideal.subset_span ⟨i, hiA, rfl⟩
        have hmulJ : MvPolynomial.X i * f_out ∈ J := by
          have hx0 : (MvPolynomial.X i : R) • Ideal.Quotient.mk J f_out ∈ (⊥ : Submodule R (R ⧸ J)) := by
            rw [← Submodule.mem_colon_singleton, ← hf0_col]
            exact hiP
          rw [Submodule.mem_bot] at hx0
          exact Ideal.Quotient.eq_zero_iff_mem.mp hx0
        have hsupp_in : v + Finsupp.single i 1 ∈ (MvPolynomial.X i * f_out).support := by
          rw [MvPolynomial.mem_support_iff, mul_comm, MvPolynomial.coeff_mul_X]
          exact MvPolynomial.mem_support_iff.mp hv
        have hmon_J := hJ_mon _ hmulJ _ hsupp_in
        rwa [mul_comm, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  obtain ⟨v, hv_not, hv_A, hv_out⟩ := hwit _ f hcol rfl
  exact ⟨A, v, hPA, hv_not, hv_A, hv_out⟩


private lemma monomOf_add {ι : Type} [Fintype ι] [DecidableEq ι] (K : Type) [Field K]
    (u v : ι → ℕ) :
    Audit.A1673.monomOf K (fun i => u i + v i) =
      Audit.A1673.monomOf K u * Audit.A1673.monomOf K v := by
  unfold Audit.A1673.monomOf
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pow_add]

private noncomputable def substHomOn {ι : Type} [DecidableEq ι] (K : Type) [Field K]
    (L : Finset ι) : MvPolynomial ι K →+* MvPolynomial {j : ι // j ∉ L} K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j => if h : j ∈ L then 1 else MvPolynomial.X ⟨j, h⟩)

private noncomputable def substSetOn {ι : Type} [DecidableEq ι] (K : Type) [Field K]
    (L : Finset ι) (I : Ideal (MvPolynomial ι K)) : Ideal (MvPolynomial {j : ι // j ∉ L} K) :=
  Ideal.map (substHomOn K L) I

private lemma isPolymatroidalOn_rename {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (K : Type) [Field K] (e : ι₁ ≃ ι₂)
    (I : Ideal (MvPolynomial ι₁ K)) (hI : Audit.A1673.isPolymatroidalOn I) :
    Audit.A1673.isPolymatroidalOn (Ideal.map (MvPolynomial.rename e) I) := by
  rcases hI with ⟨d, B, hBne, hdeg, hexch, rfl⟩
  let B₂ : Set (ι₂ → ℕ) := (fun (u : ι₁ → ℕ) (y : ι₂) => u (e.symm y)) '' B
  have hren : ∀ u : ι₁ → ℕ,
      MvPolynomial.rename e (Audit.A1673.monomOf K u) =
        Audit.A1673.monomOf K (fun y : ι₂ => u (e.symm y)) := by
    intro u
    unfold Audit.A1673.monomOf
    rw [map_prod]
    refine Fintype.prod_equiv e _ _ fun x => ?_
    simp [MvPolynomial.rename_X]
  refine ⟨d, B₂, ?_, ?_, ?_, ?_⟩
  · obtain ⟨u₀, hu₀⟩ := hBne
    exact ⟨fun y => u₀ (e.symm y), u₀, hu₀, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [← hdeg u hu]
    exact Fintype.sum_equiv e.symm _ _ fun y => rfl
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ i₂ hi₂
    have hlt : v (e.symm i₂) < u (e.symm i₂) := hi₂
    obtain ⟨j₁, hujv, hnext⟩ := hexch u hu v hv (e.symm i₂) hlt
    refine ⟨e j₁, ?_, ?_⟩
    · simpa using hujv
    · refine ⟨fun t => u t + (if t = j₁ then 1 else 0) - (if t = e.symm i₂ then 1 else 0), hnext, ?_⟩
      ext y
      simp [Equiv.symm_apply_eq]
  · rw [Ideal.map_span]
    congr 1
    ext f
    simp only [Set.mem_image, B₂]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨fun y => u (e.symm y), ⟨u, hu, rfl⟩, (hren u).symm⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨Audit.A1673.monomOf K u, ⟨u, hu, rfl⟩, hren u⟩

private lemma substSetOn_single {ι : Type} [Fintype ι] [DecidableEq ι] (K : Type) [Field K]
    (I : Ideal (MvPolynomial ι K)) (i : ι) (hI : Audit.A1673.isPolymatroidalOn I) :
    Audit.A1673.isPolymatroidalOn (substSetOn K ({i} : Finset ι) I) := by
  classical
  rcases hI with ⟨d, B, hBne, hdeg, hexch, rfl⟩
  let ι' := {j : ι // j ∉ ({i} : Finset ι)}
  let e_erase : ι' ≃ ↥(Finset.univ.erase i) :=
    ⟨fun j => ⟨j.1, Finset.mem_erase.mpr ⟨by simpa using j.2, Finset.mem_univ _⟩⟩,
     fun j => ⟨j.1, by simp [Finset.ne_of_mem_erase j.2]⟩,
     fun _ => Subtype.ext rfl, fun _ => Subtype.ext rfl⟩
  have hfin : {m : ℕ | ∃ u ∈ B, u i = m}.Finite :=
    (Set.finite_le_nat d).subset fun m ⟨u, hu, hm⟩ => by
      rw [← hm, ← hdeg u hu]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let S_bi : Finset ℕ := hfin.toFinset
  have hSne : S_bi.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hBne
    exact ⟨u₀ i, hfin.mem_toFinset.mpr ⟨u₀, hu₀, rfl⟩⟩
  let b_i : ℕ := S_bi.max' hSne
  have hb_mem : b_i ∈ S_bi := Finset.max'_mem S_bi hSne
  obtain ⟨w₀, hw₀, hw₀_i⟩ := hfin.mem_toFinset.mp hb_mem
  have hbi_max : ∀ u ∈ B, u i ≤ b_i := fun u hu =>
    Finset.le_max' S_bi (u i) (hfin.mem_toFinset.mpr ⟨u, hu, rfl⟩)
  let B' : Set (ι' → ℕ) :=
    {u' : ι' → ℕ | ∃ u ∈ B, u i = b_i ∧ u' = fun k : ι' => u k.val}
  have hsubst_monom : ∀ u : ι → ℕ,
      substHomOn K ({i} : Finset ι) (Audit.A1673.monomOf K u) =
        Audit.A1673.monomOf K (fun j : ι' => u j.val) := by
    intro u
    unfold substHomOn Audit.A1673.monomOf
    rw [map_prod]
    have hsplit : ∀ f : ι → MvPolynomial ι' K,
        ∏ j : ι, f j = f i * ∏ j : ι', f j.val := by
      intro f
      rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
      congr 1
      symm
      rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
      exact Fintype.prod_equiv e_erase _ _ fun j => rfl
    rw [hsplit]
    have hi_val : (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun j => if h : j ∈ ({i} : Finset ι) then (1 : MvPolynomial ι' K) else MvPolynomial.X ⟨j, h⟩))
        ((MvPolynomial.X i : MvPolynomial ι K) ^ u i) = 1 := by
      simp
    rw [hi_val, one_mul]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj : j.1 ≠ i := by simpa using j.2
    simp [hj]
  refine ⟨d - b_i, B', ?_, ?_, ?_, ?_⟩
  · exact ⟨fun k => w₀ k.val, w₀, hw₀, hw₀_i, rfl⟩
  · rintro _ ⟨u, hu, hui, rfl⟩
    dsimp only
    have htot : u i + ∑ k : ι', u k.val = d := by
      rw [← hdeg u hu, ← Finset.add_sum_erase Finset.univ u (Finset.mem_univ i)]
      congr 1
      rw [← Finset.sum_coe_sort (Finset.univ.erase i)]
      exact Fintype.sum_equiv e_erase _ _ fun j => rfl
    rw [hui] at htot
    dsimp only [ι'] at htot
    exact Nat.eq_sub_of_add_eq' htot
  · rintro _ ⟨u, hu, hui, rfl⟩ _ ⟨v, hv, hvi, rfl⟩ k' hk'
    have hlt : v k'.val < u k'.val := hk'
    obtain ⟨j, hujv, hnext⟩ := hexch u hu v hv k'.val hlt
    have hji : j ≠ i := by
      intro h
      subst h
      omega
    have hk'i : k'.val ≠ i := by simpa using k'.2
    let j' : ι' := ⟨j, by simp [hji]⟩
    refine ⟨j', hujv, ?_⟩
    refine ⟨fun t => u t + (if t = j then 1 else 0) - (if t = k'.val then 1 else 0), hnext, ?_, ?_⟩
    · simp [hji.symm, hk'i.symm, hui]
    · ext t
      simp [j', Subtype.ext_iff]
  · apply le_antisymm
    · unfold substSetOn
      rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
      rintro _ ⟨u, hu, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, hsubst_monom]
      have hdom : ∀ s : ℕ, ∀ w ∈ B, w i = b_i →
          (∑ k : ι', (w k.val - u k.val)) = s →
          ∃ w' ∈ B, w' i = b_i ∧ ∀ k : ι', w' k.val ≤ u k.val := by
        intro s
        induction s with
        | zero =>
          intro w hw hwi hs
          refine ⟨w, hw, hwi, fun k => ?_⟩
          have h0 : w k.val - u k.val = 0 :=
            Finset.sum_eq_zero_iff.mp hs k (Finset.mem_univ k)
          omega
        | succ s ih =>
          intro w hw hwi hs
          by_cases hle : ∀ k : ι', w k.val ≤ u k.val
          · exact ⟨w, hw, hwi, hle⟩
          · push Not at hle
            obtain ⟨r, hr⟩ := hle
            obtain ⟨j, hwju, hw₁⟩ := hexch w hw u hu r.val hr
            have hji : j ≠ i := by
              intro h
              subst h
              have := hbi_max u hu
              omega
            have hri : r.val ≠ i := by simpa using r.2
            have hrj : r.val ≠ j := by
              intro h
              subst h
              omega
            let w₁ : ι → ℕ := fun t => w t + (if t = j then 1 else 0) - (if t = r.val then 1 else 0)
            have hw₁_i : w₁ i = b_i := by simp [w₁, hji.symm, hri.symm, hwi]
            let j' : ι' := ⟨j, by simp [hji]⟩
            have hdiff_sum : ∑ k : ι', (w₁ k.val - u k.val) = s := by
              have hterm : ∀ k : ι',
                  (w₁ k.val - u k.val) + (if k = r then 1 else 0) = w k.val - u k.val := by
                intro k
                by_cases hkr : k = r
                · subst hkr
                  have : k.val ≠ j := hrj
                  simp [w₁, this]
                  omega
                · by_cases hkj : k = j'
                  · subst hkj
                    have : j' ≠ r := fun h => hrj (congrArg Subtype.val h).symm
                    simp [w₁, j', this]
                    omega
                  · have h1 : k.val ≠ j := fun h => hkj (Subtype.ext h)
                    have h2 : k.val ≠ r.val := fun h => hkr (Subtype.ext h)
                    simp [w₁, h1, h2, hkr]
              have hsum_eq := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => hterm k
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum_eq
              simp only [Finset.mem_univ, ↓reduceIte] at hsum_eq
              omega
            exact ih w₁ hw₁ hw₁_i hdiff_sum
      obtain ⟨w', hw', hw'_i, hw'_le⟩ := hdom _ w₀ hw₀ hw₀_i rfl
      let q : ι' → ℕ := fun k => u k.val - w' k.val
      have hu_eq : (fun k : ι' => u k.val) = fun k => w' k.val + q k := by
        ext k
        have := hw'_le k
        dsimp [q]
        omega
      rw [hu_eq, monomOf_add]
      refine Ideal.mul_mem_right _ _ (Ideal.subset_span ?_)
      exact ⟨fun k => w' k.val, ⟨w', hw', hw'_i, rfl⟩, rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨u, hu, _, rfl⟩, rfl⟩
      rw [SetLike.mem_coe]
      dsimp only
      rw [← hsubst_monom]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨u, hu, rfl⟩)

private lemma substSetOn_finset (K : Type) [Field K] :
    ∀ (k : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
      (I : Ideal (MvPolynomial ι K)) (L : Finset ι),
      L.card = k → Audit.A1673.isPolymatroidalOn I →
      Audit.A1673.isPolymatroidalOn (substSetOn K L I)
  | 0, ι, _, _, I, L, hcard, hI => by
    have hL : L = ∅ := Finset.card_eq_zero.mp hcard
    subst hL
    let e_empty : ι ≃ {j : ι // j ∉ (∅ : Finset ι)} :=
      ⟨fun j => ⟨j, Finset.notMem_empty j⟩, Subtype.val, fun _ => rfl, fun _ => Subtype.ext rfl⟩
    have hhom : substHomOn K (∅ : Finset ι) = (MvPolynomial.rename e_empty : MvPolynomial ι K →ₐ[K] _).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [substHomOn]
      · intro j; simp [substHomOn, MvPolynomial.rename_X, e_empty]
    unfold substSetOn
    rw [hhom]
    exact isPolymatroidalOn_rename K e_empty I hI
  | k + 1, ι, _, _, I, L, hcard, hI => by
    have hne : L.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hiL⟩ := hne
    let L' := L.erase i
    have hcard' : L'.card = k := by
      rw [Finset.card_erase_of_mem hiL, hcard]
      omega
    have hI' : Audit.A1673.isPolymatroidalOn (substSetOn K L' I) :=
      substSetOn_finset K k I L' hcard' hI
    have hi_not_L' : i ∉ L' := Finset.notMem_erase i L
    let i' : {j : ι // j ∉ L'} := ⟨i, hi_not_L'⟩
    have hI'' : Audit.A1673.isPolymatroidalOn (substSetOn K ({i'} : Finset _) (substSetOn K L' I)) :=
      substSetOn_single K (substSetOn K L' I) i' hI'
    let e_iso : {x : {j : ι // j ∉ L'} // x ∉ ({i'} : Finset _)} ≃ {j : ι // j ∉ L} :=
      ⟨fun x => ⟨x.1.1, by
        intro hxL
        by_cases hxi : x.1.1 = i
        · exact x.2 (Finset.mem_singleton.mpr (Subtype.ext hxi))
        · exact x.1.2 (Finset.mem_erase.mpr ⟨hxi, hxL⟩)⟩,
       fun x => ⟨⟨x.1, fun hx => x.2 (Finset.erase_subset i L hx)⟩, by
         intro hmem
         rw [Finset.mem_singleton] at hmem
         exact x.2 ((congrArg Subtype.val hmem) ▸ hiL)⟩,
       fun _ => Subtype.ext (Subtype.ext rfl),
       fun _ => Subtype.ext rfl⟩
    have hhom : substHomOn K L =
        (MvPolynomial.rename e_iso : MvPolynomial _ K →ₐ[K] MvPolynomial {j : ι // j ∉ L} K).toRingHom.comp
          ((substHomOn K ({i'} : Finset _)).comp (substHomOn K L')) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [substHomOn]
      · intro j
        simp only [RingHom.coe_comp, Function.comp_apply, substHomOn, MvPolynomial.eval₂Hom_X']
        by_cases hjL' : j ∈ L'
        · have hjL : j ∈ L := Finset.erase_subset i L hjL'
          simp [hjL', hjL]
        · by_cases hji : j = i
          · subst hji
            have hjL : j ∈ L := hiL
            have heq : (⟨j, hjL'⟩ : {x : ι // x ∉ L'}) = i' := Subtype.ext rfl
            simp [hjL', hjL, heq]
          · have hjL : j ∉ L := fun h => hjL' (Finset.mem_erase.mpr ⟨hji, h⟩)
            have hne : (⟨j, hjL'⟩ : {x : ι // x ∉ L'}) ≠ i' :=
              fun hm => hji (congrArg Subtype.val hm)
            simp [hjL', hjL, hne, e_iso]
    have hmap : substSetOn K L I =
        Ideal.map (MvPolynomial.rename e_iso : MvPolynomial _ K →ₐ[K] MvPolynomial {j : ι // j ∉ L} K)
          (substSetOn K ({i'} : Finset _) (substSetOn K L' I)) := by
      unfold substSetOn
      rw [hhom, ← Ideal.map_map, ← Ideal.map_map]
      rfl
    rw [hmap]
    exact isPolymatroidalOn_rename K e_iso _ hI''


private lemma monomOf_eq_monomial {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Type) [Field K] (u : ι → ℕ) :
    Audit.A1673.monomOf K u =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm u) (1 : K) := by
  unfold Audit.A1673.monomOf
  have h1 : (∏ i : ι, (MvPolynomial.X i : MvPolynomial ι K) ^ u i) =
      ∏ i : ι, (MvPolynomial.X i : MvPolynomial ι K) ^ ((Finsupp.equivFunOnFinite.symm u) i) :=
    Finset.prod_congr rfl fun i _ => by simp
  rw [h1, ← MvPolynomial.prod_X_pow_eq_monomial]
  symm
  refine Finset.prod_subset (Finset.subset_univ _) ?_
  intro i _ hi
  have h0 : (Finsupp.equivFunOnFinite.symm u) i = 0 := Finsupp.notMem_support_iff.mp hi
  rw [h0, pow_zero]

private lemma mem_span_monomOf_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Type) [Field K] (S : Set (ι → ℕ)) (f : MvPolynomial ι K) :
    f ∈ Ideal.span ((fun u => Audit.A1673.monomOf K u) '' S) ↔
      ∀ v ∈ f.support, ∃ w ∈ S, ∀ x : ι, w x ≤ v x := by
  let M : Ideal (MvPolynomial ι K) :=
    { carrier := { g | ∀ v ∈ g.support, ∃ w ∈ S, ∀ x : ι, w x ≤ v x }
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb v hv => by
        rcases Finset.mem_union.mp (MvPolynomial.support_add hv) with hva | hvb
        · exact ha v hva
        · exact hb v hvb
      smul_mem' := fun c {a} ha v hv => by
        have hnz : (c * a).coeff v ≠ 0 := MvPolynomial.mem_support_iff.mp hv
        rw [MvPolynomial.coeff_mul] at hnz
        obtain ⟨p, hp_anti, hp_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
        have hp_eq : p.1 + p.2 = v := by simpa using hp_anti
        have hp2_supp : p.2 ∈ a.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hp_nz)
        obtain ⟨w, hwS, hwle⟩ := ha p.2 hp2_supp
        exact ⟨w, hwS, fun x => le_trans (hwle x) (hp_eq ▸ Nat.le_add_left _ _)⟩ }
  constructor
  · intro hf
    have hle : Ideal.span ((fun u => Audit.A1673.monomOf K u) '' S) ≤ M := by
      rw [Ideal.span_le]
      rintro _ ⟨u, huS, rfl⟩ v hv
      dsimp only at hv
      rw [monomOf_eq_monomial] at hv
      have hv_eq : v = Finsupp.equivFunOnFinite.symm u :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hv)
      subst hv_eq
      exact ⟨u, huS, fun x => by simp⟩
    exact hle hf
  · intro hf
    rw [← MvPolynomial.support_sum_monomial_coeff f]
    refine Ideal.sum_mem _ fun v hv => ?_
    obtain ⟨w, hwS, hwle⟩ := hf v hv
    let r : ι →₀ ℕ := v - Finsupp.equivFunOnFinite.symm w
    have hv_eq : Finsupp.equivFunOnFinite.symm w + r = v := by
      ext x
      have hx := hwle x
      have hwx : (Finsupp.equivFunOnFinite.symm w) x = w x := rfl
      change (Finsupp.equivFunOnFinite.symm w) x + (v x - (Finsupp.equivFunOnFinite.symm w) x) = v x
      rw [hwx]
      omega
    have hmul : MvPolynomial.monomial v (f.coeff v) =
        (MvPolynomial.C (f.coeff v) * MvPolynomial.monomial r (1 : K)) * Audit.A1673.monomOf K w := by
      rw [monomOf_eq_monomial, mul_assoc, MvPolynomial.monomial_mul_monomial,
        one_mul, add_comm r _, hv_eq, MvPolynomial.C_mul_monomial, mul_one]
    rw [hmul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨w, hwS, rfl⟩)

private def powSet {ι : Type*} (k : ℕ) (S : Set (ι → ℕ)) : Set (ι → ℕ) :=
  { w | ∃ f : Fin k → ι → ℕ, (∀ r, f r ∈ S) ∧ w = ∑ r, f r }

private lemma powSet_zero {ι : Type*} (S : Set (ι → ℕ)) :
    powSet 0 S = {(0 : ι → ℕ)} := by
  ext w
  simp only [powSet, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨f, _, rfl⟩; simp
  · rintro rfl; exact ⟨Fin.elim0, fun r => Fin.elim0 r, by simp⟩

private lemma powSet_one {ι : Type*} (S : Set (ι → ℕ)) :
    powSet 1 S = S := by
  ext w
  simp only [powSet, Set.mem_setOf_eq]
  constructor
  · rintro ⟨f, hf, rfl⟩; simpa using hf 0
  · intro hw; exact ⟨fun _ => w, fun _ => hw, by simp⟩

private lemma powSet_succ {ι : Type*} (k : ℕ) (S : Set (ι → ℕ)) :
    powSet (k + 1) S = { w | ∃ u ∈ S, ∃ v ∈ powSet k S, w = u + v } := by
  ext w
  simp only [powSet, Set.mem_setOf_eq]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f 0, hf 0, ∑ r : Fin k, f r.succ, ⟨fun r => f r.succ, fun r => hf r.succ, rfl⟩, ?_⟩
    exact Fin.sum_univ_succ f
  · rintro ⟨u, hu, v, ⟨g, hg, rfl⟩, rfl⟩
    refine ⟨Fin.cons u g, Fin.cases hu hg, ?_⟩
    exact (Fin.sum_univ_succ (Fin.cons u g)).symm

private lemma ideal_pow_eq_span_powSet {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Type) [Field K] (S : Set (ι → ℕ))
    (I : Ideal (MvPolynomial ι K))
    (hI : I = Ideal.span ((fun u => Audit.A1673.monomOf K u) '' S)) :
    ∀ k : ℕ, I ^ k = Ideal.span ((fun w => Audit.A1673.monomOf K w) '' powSet k S) := by
  intro k
  induction k with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, powSet_zero]
    symm
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : MvPolynomial ι K) = Audit.A1673.monomOf K (0 : ι → ℕ) := by
      rw [monomOf_eq_monomial]
      have hz : Finsupp.equivFunOnFinite.symm (0 : ι → ℕ) = 0 := by
        ext i; rfl
      rw [hz, MvPolynomial.monomial_zero', MvPolynomial.C_1]
    rw [h1]
    exact Ideal.subset_span ⟨0, rfl, rfl⟩
  | succ k ih =>
    rw [pow_succ, ih, hI, Ideal.span_mul_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      have hadd : u + v ∈ powSet (k + 1) S := by
        rw [powSet_succ]
        exact ⟨v, hv, u, hu, (add_comm v u).symm⟩
      have hm : Audit.A1673.monomOf K u * Audit.A1673.monomOf K v =
          Audit.A1673.monomOf K (u + v) := (monomOf_add K u v).symm
      dsimp only
      rw [hm]
      exact Ideal.subset_span ⟨u + v, hadd, rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨w, hw, rfl⟩
      rw [powSet_succ] at hw
      obtain ⟨v, hv, u, hu, rfl⟩ := hw
      have hm : Audit.A1673.monomOf K (v + u) =
          Audit.A1673.monomOf K u * Audit.A1673.monomOf K v := by
        rw [add_comm v u]
        exact monomOf_add K u v
      dsimp only
      rw [hm]
      exact Ideal.subset_span ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩

private lemma powSet_deg {ι : Type} [Fintype ι] (d : ℕ) (B : Set (ι → ℕ))
    (hdeg : ∀ u ∈ B, ∑ x : ι, u x = d) (k : ℕ) :
    ∀ w ∈ powSet k B, ∑ x : ι, w x = k * d := by
  rintro w ⟨f, hf, rfl⟩
  calc ∑ x : ι, (∑ r : Fin k, f r) x
      = ∑ x : ι, ∑ r : Fin k, f r x := Finset.sum_congr rfl fun x _ => Finset.sum_apply x Finset.univ f
    _ = ∑ r : Fin k, ∑ x : ι, f r x := Finset.sum_comm
    _ = ∑ _r : Fin k, d := Finset.sum_congr rfl fun r _ => hdeg (f r) (hf r)
    _ = k * d := by simp

private lemma substHomOn_monomOf {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Type) [Field K] (L : Finset ι) (u : ι → ℕ) :
    substHomOn K L (Audit.A1673.monomOf K u) =
      Audit.A1673.monomOf K (fun j : {x : ι // x ∉ L} => u j.1) := by
  classical
  let ι' := {x : ι // x ∉ L}
  unfold Audit.A1673.monomOf
  rw [map_prod]
  have h1 : (∏ x : ι, substHomOn K L ((MvPolynomial.X x : MvPolynomial ι K) ^ u x)) =
      ∏ x : ι, (if h : x ∈ L then (1 : MvPolynomial ι' K) else MvPolynomial.X ⟨x, h⟩) ^ u x := by
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_pow]
    simp [substHomOn]
  rw [h1]
  have hL : (Finset.univ : Finset ι) = L ∪ Finset.univ.filter (fun x : ι => x ∉ L) := by
    ext x; simp [em]
  have hdisj : Disjoint L (Finset.univ.filter (fun x : ι => x ∉ L)) := by
    rw [Finset.disjoint_left]; intro x hx hnx; exact (Finset.mem_filter.mp hnx).2 hx
  rw [hL, Finset.prod_union hdisj]
  have hprod1 : (∏ x ∈ L, (if h : x ∈ L then (1 : MvPolynomial ι' K) else MvPolynomial.X ⟨x, h⟩) ^ u x) = 1 := by
    refine Finset.prod_eq_one fun x hx => ?_
    simp [hx]
  rw [hprod1, one_mul]
  let e : ι' ≃ {x : ι // x ∈ Finset.univ.filter (fun x : ι => x ∉ L)} :=
    { toFun := fun j => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
      invFun := fun j => ⟨j.1, (Finset.mem_filter.mp j.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  symm
  rw [← Finset.prod_coe_sort (Finset.univ.filter (fun x : ι => x ∉ L))]
  refine Fintype.prod_equiv e _ _ fun j => ?_
  simp [e, j.2]

private def HasExch {ι : Type} [DecidableEq ι] (B : Set (ι → ℕ)) : Prop :=
  ∀ u ∈ B, ∀ v ∈ B, ∀ i : ι, v i < u i →
    ∃ j : ι, u j < v j ∧ (fun k => u k + (if k = j then 1 else 0) - (if k = i then 1 else 0)) ∈ B

private lemma X_mul_monomial {ι : Type} [DecidableEq ι] (K : Type) [Field K]
    (i : ι) (v : ι →₀ ℕ) (c : K) :
    MvPolynomial.X i * MvPolynomial.monomial v c =
      MvPolynomial.monomial (v + Finsupp.single i 1) c := by
  have hX : (MvPolynomial.X i : MvPolynomial ι K) = MvPolynomial.monomial (Finsupp.single i 1) 1 := by
    rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul]
    rw [Finsupp.prod_single_index (pow_zero (MvPolynomial.X i)), pow_one]
  rw [hX, MvPolynomial.monomial_mul_monomial, one_mul, add_comm]

private lemma discrete_polymatroid_add {ι : Type} [Fintype ι] [DecidableEq ι]
    (B₁ B₂ : Set (ι → ℕ)) (hEx₁ : HasExch B₁) (hEx₂ : HasExch B₂) :
    HasExch { w | ∃ a₁ ∈ B₁, ∃ a₂ ∈ B₂, w = a₁ + a₂ } := by
  classical
  rintro u ⟨a₁, ha₁, a₂, ha₂, rfl⟩ v ⟨b₁, hb₁, b₂, hb₂, rfl⟩ i hvi
  let Φ : (ι → ℕ) × (ι → ℕ) → ℕ := fun p => ∑ t : ι, ((b₁ t - p.1 t) + (b₂ t - p.2 t))
  let P₀ : (ι → ℕ) × (ι → ℕ) → Prop :=
    fun p => p.1 ∈ B₁ ∧ p.2 ∈ B₂ ∧ (∀ t : ι, p.1 t + p.2 t = a₁ t + a₂ t)
  have hP₀_ex : ∃ m : ℕ, ∃ p, P₀ p ∧ Φ p = m := ⟨Φ (a₁, a₂), (a₁, a₂), ⟨ha₁, ha₂, fun _ => rfl⟩, rfl⟩
  let m₀ := Nat.find hP₀_ex
  have hm₀_spec := Nat.find_spec hP₀_ex
  obtain ⟨⟨a₁s, a₂s⟩, ⟨ha₁s, ha₂s, ha_sum⟩, hΦ_m₀⟩ := hm₀_spec
  dsimp only [P₀] at ha₁s ha₂s ha_sum
  have hm₀_min : ∀ p, P₀ p → m₀ ≤ Φ p := fun p hp => Nat.find_min' hP₀_ex ⟨p, hp, rfl⟩
  have hvi' : b₁ i + b₂ i < a₁s i + a₂s i := by
    have hsum_i := ha_sum i
    have hvi0 : b₁ i + b₂ i < a₁ i + a₂ i := hvi
    omega
  let P₁ : ι × (ι → ℕ) × (ι → ℕ) → Prop := fun q =>
    q.1 ≠ i ∧ q.2.1 ∈ B₁ ∧ q.2.2 ∈ B₂ ∧
      ∀ t : ι, q.2.1 t + q.2.2 t + (if t = i then 1 else 0) = a₁ t + a₂ t + (if t = q.1 then 1 else 0)
  have hstep1 : ∀ {x c₁ c₂ c₁'}, c₁ ∈ B₁ → c₁' ∈ B₁ → c₂ ∈ B₂ →
      ∀ y : ι, x ≠ y → c₁ y < b₁ y → b₁ x < c₁ x →
      (∀ t : ι, c₁' t = c₁ t + (if t = y then 1 else 0) - (if t = x then 1 else 0)) →
      Φ (c₁', c₂) + 1 = Φ (c₁, c₂) := by
    intro x c₁ c₂ c₁' _ _ _ y hxy hcy hcx hc₁'
    have hterm : ∀ t : ι,
        ((b₁ t - c₁' t) + (b₂ t - c₂ t)) + (if t = y then 1 else 0) =
          (b₁ t - c₁ t) + (b₂ t - c₂ t) := by
      intro t
      have hct := hc₁' t
      by_cases hty : t = y
      · subst hty
        have htx : t ≠ x := hxy.symm
        simp only [htx, ↓reduceIte] at hct ⊢
        omega
      · by_cases htx : t = x
        · subst htx
          simp only [hty, ↓reduceIte] at hct ⊢
          omega
        · simp only [hty, htx, ↓reduceIte] at hct ⊢
          omega
    have hsum := Finset.sum_congr rfl fun t (_ : t ∈ Finset.univ) => hterm t
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
    simp only [Finset.mem_univ, ↓reduceIte] at hsum
    exact hsum
  have hstep2 : ∀ {x c₁ c₂ c₂'}, c₁ ∈ B₁ → c₂ ∈ B₂ → c₂' ∈ B₂ →
      ∀ y : ι, x ≠ y → c₂ y < b₂ y → b₂ x < c₂ x →
      (∀ t : ι, c₂' t = c₂ t + (if t = y then 1 else 0) - (if t = x then 1 else 0)) →
      Φ (c₁, c₂') + 1 = Φ (c₁, c₂) := by
    intro x c₁ c₂ c₂' _ _ _ y hxy hcy hcx hc₂'
    have hterm : ∀ t : ι,
        ((b₁ t - c₁ t) + (b₂ t - c₂' t)) + (if t = y then 1 else 0) =
          (b₁ t - c₁ t) + (b₂ t - c₂ t) := by
      intro t
      have hct := hc₂' t
      by_cases hty : t = y
      · subst hty
        have htx : t ≠ x := hxy.symm
        simp only [htx, ↓reduceIte] at hct ⊢
        omega
      · by_cases htx : t = x
        · subst htx
          simp only [hty, ↓reduceIte] at hct ⊢
          omega
        · simp only [hty, htx, ↓reduceIte] at hct ⊢
          omega
    have hsum := Finset.sum_congr rfl fun t (_ : t ∈ Finset.univ) => hterm t
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
    simp only [Finset.mem_univ, ↓reduceIte] at hsum
    exact hsum
  have hP₁_ex : ∃ m : ℕ, ∃ q, P₁ q ∧ Φ q.2 = m := by
    by_cases h1 : b₁ i < a₁s i
    · obtain ⟨j₀, hj₀, hc₁₀⟩ := hEx₁ a₁s ha₁s b₁ hb₁ i h1
      have hj₀i : j₀ ≠ i := by intro h; subst h; omega
      let c₁₀ := fun k => a₁s k + (if k = j₀ then 1 else 0) - (if k = i then 1 else 0)
      refine ⟨Φ (c₁₀, a₂s), (j₀, c₁₀, a₂s), ⟨hj₀i, hc₁₀, ha₂s, fun t => ?_⟩, rfl⟩
      have has := ha_sum t
      dsimp only
      by_cases hti : t = i
      · subst hti; simp only [c₁₀, hj₀i.symm, ↓reduceIte]; have := h1; omega
      · by_cases htj : t = j₀
        · subst htj; simp only [c₁₀, hti, ↓reduceIte]; omega
        · simp only [c₁₀, hti, htj, ↓reduceIte]; omega
    · have h2 : b₂ i < a₂s i := by omega
      obtain ⟨j₀, hj₀, hc₂₀⟩ := hEx₂ a₂s ha₂s b₂ hb₂ i h2
      have hj₀i : j₀ ≠ i := by intro h; subst h; omega
      let c₂₀ := fun k => a₂s k + (if k = j₀ then 1 else 0) - (if k = i then 1 else 0)
      refine ⟨Φ (a₁s, c₂₀), (j₀, a₁s, c₂₀), ⟨hj₀i, ha₁s, hc₂₀, fun t => ?_⟩, rfl⟩
      have has := ha_sum t
      dsimp only
      by_cases hti : t = i
      · subst hti; simp only [c₂₀, hj₀i.symm, ↓reduceIte]; have := h2; omega
      · by_cases htj : t = j₀
        · subst htj; simp only [c₂₀, hti, ↓reduceIte]; omega
        · simp only [c₂₀, hti, htj, ↓reduceIte]; omega
  have hm₁_lt_m₀ : Nat.find hP₁_ex < m₀ := by
    by_cases h1 : b₁ i < a₁s i
    · obtain ⟨j₀, hj₀, hc₁₀⟩ := hEx₁ a₁s ha₁s b₁ hb₁ i h1
      have hj₀i : j₀ ≠ i := by intro h; subst h; omega
      let c₁₀ := fun k => a₁s k + (if k = j₀ then 1 else 0) - (if k = i then 1 else 0)
      have hP₁_0 : P₁ (j₀, c₁₀, a₂s) := ⟨hj₀i, hc₁₀, ha₂s, fun t => by
        have has := ha_sum t
        dsimp only
        by_cases hti : t = i
        · subst hti; simp only [c₁₀, hj₀i.symm, ↓reduceIte]; have := h1; omega
        · by_cases htj : t = j₀
          · subst htj; simp only [c₁₀, hti, ↓reduceIte]; omega
          · simp only [c₁₀, hti, htj, ↓reduceIte]; omega⟩
      have hdec := hstep1 ha₁s hc₁₀ ha₂s j₀ hj₀i.symm hj₀ h1 (fun _ => rfl)
      have hle : Nat.find hP₁_ex ≤ Φ (c₁₀, a₂s) := Nat.find_min' hP₁_ex ⟨(j₀, c₁₀, a₂s), hP₁_0, rfl⟩
      have hlt_m0 : Φ (c₁₀, a₂s) < m₀ := by
        dsimp only [m₀]
        rw [← hΦ_m₀]
        exact Nat.lt_of_succ_le hdec.le
      exact lt_of_le_of_lt hle hlt_m0
    · have h2 : b₂ i < a₂s i := by omega
      obtain ⟨j₀, hj₀, hc₂₀⟩ := hEx₂ a₂s ha₂s b₂ hb₂ i h2
      have hj₀i : j₀ ≠ i := by intro h; subst h; omega
      let c₂₀ := fun k => a₂s k + (if k = j₀ then 1 else 0) - (if k = i then 1 else 0)
      have hP₁_0 : P₁ (j₀, a₁s, c₂₀) := ⟨hj₀i, ha₁s, hc₂₀, fun t => by
        have has := ha_sum t
        dsimp only
        by_cases hti : t = i
        · subst hti; simp only [c₂₀, hj₀i.symm, ↓reduceIte]; have := h2; omega
        · by_cases htj : t = j₀
          · subst htj; simp only [c₂₀, hti, ↓reduceIte]; omega
          · simp only [c₂₀, hti, htj, ↓reduceIte]; omega⟩
      have hdec := hstep2 ha₁s ha₂s hc₂₀ j₀ hj₀i.symm hj₀ h2 (fun _ => rfl)
      have hle : Nat.find hP₁_ex ≤ Φ (a₁s, c₂₀) := Nat.find_min' hP₁_ex ⟨(j₀, a₁s, c₂₀), hP₁_0, rfl⟩
      have hlt_m0 : Φ (a₁s, c₂₀) < m₀ := by
        dsimp only [m₀]
        rw [← hΦ_m₀]
        exact Nat.lt_of_succ_le hdec.le
      exact lt_of_le_of_lt hle hlt_m0
  obtain ⟨⟨j, c₁, c₂⟩, ⟨hji, hc₁, hc₂, hcsum⟩, hΦ_m₁⟩ := Nat.find_spec hP₁_ex
  dsimp only [P₁] at hji hc₁ hc₂ hcsum
  have hm₁_min : ∀ q, P₁ q → Nat.find hP₁_ex ≤ Φ q.2 := fun q hq => Nat.find_min' hP₁_ex ⟨q, hq, rfl⟩
  have hlt : a₁ j + a₂ j < b₁ j + b₂ j := by
    by_contra hnot
    have hcsum_j := hcsum j
    simp only [hji, ↓reduceIte] at hcsum_j
    have hbig : b₁ j + b₂ j < c₁ j + c₂ j := by omega
    by_cases hbj : b₁ j < c₁ j
    · obtain ⟨y, hy, hc₁'⟩ := hEx₁ c₁ hc₁ b₁ hb₁ j hbj
      have hyj : y ≠ j := by intro h; subst h; omega
      let c₁' := fun k => c₁ k + (if k = y then 1 else 0) - (if k = j then 1 else 0)
      have hdec := hstep1 hc₁ hc₁' hc₂ y hyj.symm hy hbj (fun _ => rfl)
      by_cases hyi : y = i
      · subst hyi
        have hP₀' : P₀ (c₁', c₂) := ⟨hc₁', hc₂, fun t => by
          have ht := hcsum t
          dsimp only
          by_cases hty : t = y
          · subst hty; simp [c₁', hji, hji.symm] at ht ⊢; have := hbj; omega
          · by_cases htj : t = j
            · subst htj; simp [c₁', hty, hji, hji.symm] at ht ⊢; have := hbj; omega
            · simp [c₁', hty, htj] at ht ⊢; omega⟩
        have hle0 := hm₀_min (c₁', c₂) hP₀'
        have hlt_m1 : Φ (c₁', c₂) < Nat.find hP₁_ex := by
          rw [← hΦ_m₁]
          exact Nat.lt_of_succ_le hdec.le
        omega
      · have hP₁' : P₁ (y, c₁', c₂) := ⟨hyi, hc₁', hc₂, fun t => by
          have ht := hcsum t
          dsimp only
          by_cases hty : t = y
          · subst hty; simp [c₁', hyi, hyj, hyj.symm] at ht ⊢; have := hbj; omega
          · by_cases hti : t = i
            · subst hti; simp [c₁', hty, hyi, hji, hji.symm] at ht ⊢; omega
            · by_cases htj : t = j
              · subst htj; simp [c₁', hty, hti, hji, hji.symm] at ht ⊢; have := hbj; omega
              · simp [c₁', hty, hti, htj] at ht ⊢; omega⟩
        have hle1 : Nat.find hP₁_ex ≤ Φ (c₁', c₂) := hm₁_min (y, c₁', c₂) hP₁'
        rw [hΦ_m₁] at hdec
        exact absurd hle1 (Nat.not_le_of_lt (Nat.lt_of_succ_le hdec.le))
    · have hbj2 : b₂ j < c₂ j := by omega
      obtain ⟨y, hy, hc₂'⟩ := hEx₂ c₂ hc₂ b₂ hb₂ j hbj2
      have hyj : y ≠ j := by intro h; subst h; omega
      let c₂' := fun k => c₂ k + (if k = y then 1 else 0) - (if k = j then 1 else 0)
      have hdec := hstep2 hc₁ hc₂ hc₂' y hyj.symm hy hbj2 (fun _ => rfl)
      by_cases hyi : y = i
      · subst hyi
        have hP₀' : P₀ (c₁, c₂') := ⟨hc₁, hc₂', fun t => by
          have ht := hcsum t
          dsimp only
          by_cases hty : t = y
          · subst hty; simp [c₂', hji, hji.symm] at ht ⊢; have := hbj2; omega
          · by_cases htj : t = j
            · subst htj; simp [c₂', hty, hji, hji.symm] at ht ⊢; have := hbj2; omega
            · simp [c₂', hty, htj] at ht ⊢; omega⟩
        have hle0 := hm₀_min (c₁, c₂') hP₀'
        have hlt_m1 : Φ (c₁, c₂') < Nat.find hP₁_ex := by
          rw [← hΦ_m₁]
          exact Nat.lt_of_succ_le hdec.le
        omega
      · have hP₁' : P₁ (y, c₁, c₂') := ⟨hyi, hc₁, hc₂', fun t => by
          have ht := hcsum t
          dsimp only
          by_cases hty : t = y
          · subst hty; simp [c₂', hyi, hyj, hyj.symm] at ht ⊢; have := hbj2; omega
          · by_cases hti : t = i
            · subst hti; simp [c₂', hty, hyi, hji, hji.symm] at ht ⊢; omega
            · by_cases htj : t = j
              · subst htj; simp [c₂', hty, hti, hji, hji.symm] at ht ⊢; have := hbj2; omega
              · simp [c₂', hty, hti, htj] at ht ⊢; omega⟩
        have hle1 : Nat.find hP₁_ex ≤ Φ (c₁, c₂') := hm₁_min (y, c₁, c₂') hP₁'
        rw [hΦ_m₁] at hdec
        exact absurd hle1 (Nat.not_le_of_lt (Nat.lt_of_succ_le hdec.le))
  refine ⟨j, hlt, c₁, hc₁, c₂, hc₂, ?_⟩
  ext t
  have ht := hcsum t
  simp only [Pi.add_apply]
  by_cases hti : t = i
  · subst hti
    simp only [hji.symm, ↓reduceIte] at ht ⊢
    omega
  · by_cases htj : t = j
    · subst htj
      simp only [hti, ↓reduceIte] at ht ⊢
      omega
    · simp only [hti, htj, ↓reduceIte] at ht ⊢
      omega

private lemma powSet_hasExch {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Set (ι → ℕ)) (hEx : HasExch B) :
    ∀ k : ℕ, 1 ≤ k → HasExch (powSet k B) := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simpa [powSet_one] using hEx
  | succ m ih =>
    have h1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    have ihm := ih h1
    have hset : powSet (m + 1 + 1) B =
        { w | ∃ a₁ ∈ B, ∃ a₂ ∈ powSet (m + 1) B, w = a₁ + a₂ } := by
      ext w
      simp [powSet_succ]
    rw [hset]
    exact discrete_polymatroid_add B (powSet (m + 1) B) hEx ihm

private lemma deg_lt_of_ass_max {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Type) [Field K] (d : ℕ) (B : Set (ι → ℕ))
    (hB_ne : B.Nonempty) (hdeg : ∀ u ∈ B, ∑ x : ι, u x = d) (hEx : HasExch B)
    (I : Ideal (MvPolynomial ι K)) (hI : I = Ideal.span ((fun u => Audit.A1673.monomOf K u) '' B))
    (k : ℕ) (hk : 1 ≤ k) (v : ι →₀ ℕ)
    (hv_out : MvPolynomial.monomial v (1 : K) ∉ I ^ k)
    (hv_adj : ∀ j : ι, MvPolynomial.X j * MvPolynomial.monomial v (1 : K) ∈ I ^ k) :
    ∑ j : ι, v j < k * d := by
  classical
  by_contra hnot
  have hge : k * d ≤ ∑ j : ι, v j := by omega
  have hIk_eq := ideal_pow_eq_span_powSet K B I hI k
  have hpow_ne : (powSet k B).Nonempty := by
    obtain ⟨b₀, hb₀⟩ := hB_ne
    exact ⟨fun x => k * b₀ x, fun _ => b₀, fun _ => hb₀, by
      ext x; rw [Finset.sum_apply]; simp⟩
  let Ψ : (ι → ℕ) → ℕ := fun W => ∑ x : ι, (W x - v x)
  have hΨ_ex : ∃ m : ℕ, ∃ W ∈ powSet k B, Ψ W = m := by
    obtain ⟨W₀, hW₀⟩ := hpow_ne
    exact ⟨Ψ W₀, W₀, hW₀, rfl⟩
  obtain ⟨W, hW_mem, hΨ_W⟩ := Nat.find_spec hΨ_ex
  have hΨ_min : ∀ W' ∈ powSet k B, Ψ W ≤ Ψ W' := by
    intro W' hW'
    rw [hΨ_W]
    exact Nat.find_min' hΨ_ex ⟨W', hW', rfl⟩
  have hnot_le : ¬ (∀ x : ι, W x ≤ v x) := by
    intro hle
    apply hv_out
    rw [hIk_eq, mem_span_monomOf_iff]
    intro w hw
    have hw_eq : w = v := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hw)
    subst hw_eq
    exact ⟨W, hW_mem, hle⟩
  push Not at hnot_le
  obtain ⟨i, hi_lt⟩ := hnot_le
  have hW_deg : ∑ x : ι, W x = k * d := powSet_deg d B hdeg k W hW_mem
  have hex_j : ∃ j : ι, W j < v j := by
    by_contra hno
    push Not at hno
    have hsum1 : ∑ x : ι, v x < ∑ x : ι, W x := by
      refine Finset.sum_lt_sum (fun x _ => hno x) ⟨i, Finset.mem_univ i, hi_lt⟩
    omega
  obtain ⟨j, hj_lt⟩ := hex_j
  have hij : i ≠ j := by intro h; subst h; omega
  have hXj_mem : MvPolynomial.X j * MvPolynomial.monomial v (1 : K) ∈ I ^ k := hv_adj j
  have hXj_mon : MvPolynomial.X j * MvPolynomial.monomial v (1 : K) =
      MvPolynomial.monomial (v + Finsupp.single j 1) (1 : K) :=
    X_mul_monomial K j v 1
  rw [hXj_mon, hIk_eq, mem_span_monomOf_iff] at hXj_mem
  have hmem_supp : v + Finsupp.single j 1 ∈
      (MvPolynomial.monomial (v + Finsupp.single j 1) (1 : K)).support := by
    simp
  obtain ⟨W', hW'_mem, hW'_le⟩ := hXj_mem _ hmem_supp
  have hW'_i : W' i < W i := by
    have hle_i := hW'_le i
    simp [Finsupp.single_eq_of_ne hij] at hle_i
    omega
  have hEx_pow : HasExch (powSet k B) := powSet_hasExch B hEx k hk
  obtain ⟨y, hy_lt, hW₁_mem⟩ := hEx_pow W hW_mem W' hW'_mem i hW'_i
  let W₁ : ι → ℕ := fun t => W t + (if t = y then 1 else 0) - (if t = i then 1 else 0)
  have hyi : y ≠ i := by intro h; subst h; omega
  have hy_bound : W y + 1 ≤ v y := by
    by_cases hyj : y = j
    · subst hyj; omega
    · have hle_y := hW'_le y
      simp [Finsupp.single_eq_of_ne hyj] at hle_y
      omega
  have hΨ_dec : Ψ W₁ + 1 = Ψ W := by
    have hterm : ∀ t : ι, (W₁ t - v t) + (if t = i then 1 else 0) = W t - v t := by
      intro t
      by_cases hti : t = i
      · subst hti
        simp only [W₁, hyi.symm, ↓reduceIte]
        omega
      · by_cases hty : t = y
        · subst hty
          simp only [W₁, hti, ↓reduceIte]
          omega
        · simp only [W₁, hti, hty, ↓reduceIte]
          omega
    have hsum := Finset.sum_congr rfl fun t (_ : t ∈ Finset.univ) => hterm t
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
    simp only [Finset.mem_univ, ↓reduceIte] at hsum
    exact hsum
  have hmin := hΨ_min W₁ hW₁_mem
  omega

theorem solution : Audit.A1673.claim_3 := by
  intro n K _ I hI P k hk hP
  rcases hI with ⟨d, B, hB_ne, hB_deg, hB_ex, rfl⟩
  let I : Ideal (MvPolynomial (Fin n) K) :=
    Ideal.span ((fun u => Audit.A1673.monomOf K u) '' B)
  have hI_eq : I = Ideal.span ((fun u => Audit.A1673.monomOf K u) '' B) := rfl
  change P ∈ Audit.A1673.assSet (I ^ (k + 1))
  change P ∈ Audit.A1673.assSet (I ^ k) at hP
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd_zero : d = 0 := by omega
    obtain ⟨b₀, hb₀⟩ := hB_ne
    have hsum0 : ∑ i : Fin n, b₀ i = 0 := by simpa [hd_zero] using hB_deg b₀ hb₀
    have hb₀_zero : b₀ = 0 := by
      funext i
      exact Finset.sum_eq_zero_iff.mp hsum0 i (Finset.mem_univ i)
    have h1_I : (1 : MvPolynomial (Fin n) K) ∈ I := by
      have hm : (1 : MvPolynomial (Fin n) K) = Audit.A1673.monomOf K b₀ := by
        rw [hb₀_zero, monomOf_eq_monomial]
        have hz : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by
          ext i; rfl
        rw [hz, MvPolynomial.monomial_zero', MvPolynomial.C_1]
      rw [hm]
      exact Ideal.subset_span ⟨b₀, hb₀, rfl⟩
    have hI_top : I = ⊤ := (Ideal.eq_top_iff_one I).mpr h1_I
    have hIk_top : I ^ k = ⊤ := (Ideal.eq_top_iff_one (I ^ k)).mpr (by
      rw [hI_top]
      simpa only [one_pow] using
        Ideal.pow_mem_pow (Submodule.mem_top : (1 : MvPolynomial (Fin n) K) ∈ ⊤) k)
    rw [hIk_top, Audit.A1673.assSet, associatedPrimes, Set.mem_ofPred_eq,
      isAssociatedPrime_iff] at hP
    obtain ⟨hP_prime, x, hcol⟩ := hP
    have hx0 : x = 0 := by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.Quotient.eq_zero_iff_mem.mpr Submodule.mem_top
    have hP_top : P = ⊤ := by
      rw [hcol, hx0]
      exact Submodule.colon_singleton_zero
    exact hP_prime.ne_top hP_top
  have hIk_mon : ∀ f ∈ I ^ k, ∀ v ∈ f.support, MvPolynomial.monomial v (1 : K) ∈ I ^ k := by
    intro f hf v hv
    rw [ideal_pow_eq_span_powSet K B I hI_eq k, mem_span_monomOf_iff] at hf ⊢
    intro w hw
    have hw_eq : w = v := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hw)
    rw [hw_eq]
    exact hf v hv
  obtain ⟨A, v, rfl, hv_out_k, hv_adj_k, hv_ext_k⟩ :=
    assSet_monomial_witness K (I ^ k) hIk_mon P hP
  let L : Finset (Fin n) := Finset.univ \ A
  let ι' := {j : Fin n // j ∉ L}
  let ψ : MvPolynomial (Fin n) K →+* MvPolynomial ι' K := substHomOn K L
  let I' : Ideal (MvPolynomial ι' K) := substSetOn K L I
  have hI'_poly : Audit.A1673.isPolymatroidalOn I' :=
    substSetOn_finset K L.card I L rfl ⟨d, B, hB_ne, hB_deg, hB_ex, hI_eq⟩
  rcases hI'_poly with ⟨d', B', hB'_ne, hB'_deg, hB'_ex, hI'_eq⟩
  let vA : ι' →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j : ι' => v j.1)
  have hψ_mon : ∀ w : Fin n →₀ ℕ,
      ψ (MvPolynomial.monomial w (1 : K)) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun j : ι' => w j.1)) (1 : K) := by
    intro w
    have hw1 : MvPolynomial.monomial w (1 : K) = Audit.A1673.monomOf K w := by
      rw [monomOf_eq_monomial]
      congr 1
      ext i
      simp
    rw [hw1]
    change substHomOn K L (Audit.A1673.monomOf K w) = _
    rw [substHomOn_monomOf, monomOf_eq_monomial]
  have hI'_pow : ∀ m : ℕ, Ideal.map ψ (I ^ m) = I' ^ m := fun m => Ideal.map_pow ψ I m
  have hI'_span_B : I' = Ideal.span ((fun u => Audit.A1673.monomOf K u) '' ((fun w (j : ι') => w j.1) '' B)) := by
    change Ideal.map ψ I = _
    rw [hI_eq, Ideal.map_span]
    congr 1
    ext p
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨w, hwB, rfl⟩, rfl⟩
      exact ⟨fun j : ι' => w j.1, ⟨w, hwB, rfl⟩, (substHomOn_monomOf K L w).symm⟩
    · rintro ⟨_, ⟨w, hwB, rfl⟩, rfl⟩
      exact ⟨Audit.A1673.monomOf K w, ⟨w, hwB, rfl⟩, substHomOn_monomOf K L w⟩
  have hvA_out : MvPolynomial.monomial vA (1 : K) ∉ I' ^ k := by
    intro hmem
    rw [← hI'_pow k, ideal_pow_eq_span_powSet K B I hI_eq k, Ideal.map_span] at hmem
    have himg : ψ '' ((fun w => Audit.A1673.monomOf K w) '' powSet k B) =
        (fun u => Audit.A1673.monomOf K u) '' ((fun w (j : ι') => w j.1) '' powSet k B) := by
      ext p
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨fun j : ι' => w j.1, ⟨w, hw, rfl⟩, (substHomOn_monomOf K L w).symm⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨Audit.A1673.monomOf K w, ⟨w, hw, rfl⟩, substHomOn_monomOf K L w⟩
    rw [himg, mem_span_monomOf_iff] at hmem
    have hvA_supp : vA ∈ (MvPolynomial.monomial vA (1 : K)).support := by simp
    obtain ⟨_, ⟨w, hw_pow, rfl⟩, hle⟩ := hmem vA hvA_supp
    let u_ext : Fin n →₀ ℕ := ∑ i ∈ L, Finsupp.single i (w i)
    have hu_A : ∀ i ∈ A, u_ext i = 0 := by
      intro i hiA
      dsimp [u_ext]
      rw [Finset.sum_apply']
      refine Finset.sum_eq_zero fun x hxL => ?_
      have hne : i ≠ x := fun h => (Finset.mem_sdiff.mp hxL).2 (h ▸ hiA)
      exact Finsupp.single_eq_of_ne hne
    apply hv_ext_k u_ext hu_A
    rw [ideal_pow_eq_span_powSet K B I hI_eq k, mem_span_monomOf_iff]
    intro z hz
    have hz_eq : z = v + u_ext := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hz)
    subst hz_eq
    refine ⟨w, hw_pow, fun x => ?_⟩
    by_cases hxA : x ∈ A
    · have hxL : x ∉ L := fun h => (Finset.mem_sdiff.mp h).2 hxA
      have hle_x : w x ≤ vA ⟨x, hxL⟩ := hle ⟨x, hxL⟩
      have hvAx : vA ⟨x, hxL⟩ = v x := by simp [vA]
      simp only [Finsupp.add_apply]
      omega
    · have hxL : x ∈ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA⟩
      have hu_x : u_ext x = w x := by
        dsimp [u_ext]
        rw [Finset.sum_apply', Finset.sum_eq_single x]
        · exact Finsupp.single_eq_same
        · intro y _ hyx; exact Finsupp.single_eq_of_ne hyx.symm
        · intro hnx; exact absurd hxL hnx
      simp only [Finsupp.add_apply, hu_x]
      omega
  have hvA_adj : ∀ j : ι', MvPolynomial.X j * MvPolynomial.monomial vA (1 : K) ∈ I' ^ k := by
    intro j
    have hjA : j.1 ∈ A := by
      have hjL := j.2
      simp [L] at hjL
      exact hjL
    have hmem := hv_adj_k j.1 hjA
    have hmap : ψ (MvPolynomial.X j.1 * MvPolynomial.monomial v (1 : K)) ∈ Ideal.map ψ (I ^ k) :=
      Ideal.mem_map_of_mem ψ hmem
    rw [hI'_pow k, map_mul, hψ_mon v] at hmap
    have hψX : ψ (MvPolynomial.X j.1) = MvPolynomial.X j := by
      change substHomOn K L (MvPolynomial.X j.1) = MvPolynomial.X j
      simp [substHomOn, j.2]
    rwa [hψX] at hmap
  have hvA_deg : ∑ j : ι', vA j < k * d' :=
    deg_lt_of_ass_max K d' B' hB'_ne hB'_deg (fun u hu v hv i hi => by
      convert hB'_ex u hu v hv i hi) I' hI'_eq k hk vA hvA_out hvA_adj
  have hd'_pos : 1 ≤ d' := by
    have : 0 < k * d' := Nat.lt_of_le_of_lt (Nat.zero_le _) hvA_deg
    exact Nat.pos_of_mul_pos_left this
  obtain ⟨b', hb'⟩ := hB'_ne
  have hb'_mem : Audit.A1673.monomOf K b' ∈ I' := by
    rw [hI'_eq]
    exact Ideal.subset_span ⟨b', hb', rfl⟩
  rw [hI'_span_B, mem_span_monomOf_iff] at hb'_mem
  have hb'_supp : Finsupp.equivFunOnFinite.symm b' ∈ (Audit.A1673.monomOf K b').support := by
    rw [monomOf_eq_monomial]
    simp
  obtain ⟨_, ⟨b, hb_mem, rfl⟩, hb_le⟩ := hb'_mem _ hb'_supp
  have hb_sum : ∑ j : ι', b j.1 ≤ d' := by
    calc ∑ j : ι', b j.1 ≤ ∑ j : ι', b' j := Finset.sum_le_sum fun j _ => by
            simpa using hb_le j
      _ = d' := hB'_deg b' hb'
  let v' : Fin n →₀ ℕ := v + Finsupp.equivFunOnFinite.symm b
  have hv'_adj : ∀ i ∈ A, MvPolynomial.X i * MvPolynomial.monomial v' (1 : K) ∈ I ^ (k + 1) := by
    intro i hiA
    have h1 := hv_adj_k i hiA
    have h2 : Audit.A1673.monomOf K b ∈ I := by
      rw [hI_eq]
      exact Ideal.subset_span ⟨b, hb_mem, rfl⟩
    have hmul : MvPolynomial.X i * MvPolynomial.monomial v' (1 : K) =
        (MvPolynomial.X i * MvPolynomial.monomial v (1 : K)) * Audit.A1673.monomOf K b := by
      rw [monomOf_eq_monomial, mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmul, pow_succ]
    exact Ideal.mul_mem_mul h1 h2
  have hv'_ext : ∀ u : Fin n →₀ ℕ, (∀ i ∈ A, u i = 0) →
      MvPolynomial.monomial (v' + u) (1 : K) ∉ I ^ (k + 1) := by
    intro u huA hmem
    have hmap : ψ (MvPolynomial.monomial (v' + u) (1 : K)) ∈ I' ^ (k + 1) := by
      rw [← hI'_pow (k + 1)]
      exact Ideal.mem_map_of_mem ψ hmem
    rw [hψ_mon (v' + u), ideal_pow_eq_span_powSet K B' I' hI'_eq (k + 1), mem_span_monomOf_iff] at hmap
    let wA : ι' →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j : ι' => (v' + u) j.1)
    have hwA_supp : wA ∈ (MvPolynomial.monomial wA (1 : K)).support := by simp
    obtain ⟨W, hW_pow, hW_le⟩ := hmap wA hwA_supp
    have hW_deg : ∑ j : ι', W j = (k + 1) * d' := powSet_deg d' B' hB'_deg (k + 1) W hW_pow
    have hsum_le : ∑ j : ι', W j ≤ ∑ j : ι', (vA j + b j.1) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 := hW_le j
      have hjA : j.1 ∈ A := by
        have hjL := j.2
        simp [L] at hjL
        exact hjL
      have huj : u j.1 = 0 := huA j.1 hjA
      have hwAj : wA j = vA j + b j.1 := by
        dsimp [wA, vA, v']
        simp [huj]
      omega
    have hsum_lt : ∑ j : ι', (vA j + b j.1) < (k + 1) * d' := by
      rw [Finset.sum_add_distrib, add_mul, one_mul]
      omega
    omega
  have hv'_out : MvPolynomial.monomial v' (1 : K) ∉ I ^ (k + 1) := by
    have := hv'_ext 0 (fun _ _ => rfl)
    simpa using this
  have hIk1_mon : ∀ f ∈ I ^ (k + 1), ∀ w ∈ f.support, MvPolynomial.monomial w (1 : K) ∈ I ^ (k + 1) := by
    intro f hf w hw
    rw [ideal_pow_eq_span_powSet K B I hI_eq (k + 1), mem_span_monomOf_iff] at hf ⊢
    intro z hz
    have hz_eq : z = w := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hz)
    rw [hz_eq]
    exact hf w hw
  rw [Audit.A1673.assSet, associatedPrimes, Set.mem_ofPred_eq, isAssociatedPrime_iff]
  refine ⟨monomPrime_isPrime K A, Ideal.Quotient.mk (I ^ (k + 1)) (MvPolynomial.monomial v' (1 : K)), ?_⟩
  apply le_antisymm
  · intro g hgP
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    have hg_mem : g ∈ Audit.A1673.monomPrime K A := hgP
    rw [mem_monomPrime_iff] at hg_mem
    have hzero : Ideal.Quotient.mk (I ^ (k + 1)) (g * MvPolynomial.monomial v' (1 : K)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      rw [← MvPolynomial.support_sum_monomial_coeff g, Finset.sum_mul]
      refine Ideal.sum_mem _ fun w hw => ?_
      obtain ⟨i, hiA, hwi⟩ := hg_mem w hw
      have hterm : MvPolynomial.monomial w (g.coeff w) * MvPolynomial.monomial v' (1 : K) =
          (MvPolynomial.C (g.coeff w) * MvPolynomial.monomial (w - Finsupp.single i 1) (1 : K)) *
            (MvPolynomial.X i * MvPolynomial.monomial v' (1 : K)) := by
        rw [X_mul_monomial, MvPolynomial.C_mul_monomial, mul_one,
          MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
        refine congrArg (fun e => MvPolynomial.monomial e _) ?_
        ext x
        by_cases hxi : x = i
        · subst hxi; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hxi]; omega
      rw [hterm]
      exact Ideal.mul_mem_left _ _ (hv'_adj i hiA)
    have hsmul : g • Ideal.Quotient.mk (I ^ (k + 1)) (MvPolynomial.monomial v' (1 : K)) =
        Ideal.Quotient.mk (I ^ (k + 1)) (g * MvPolynomial.monomial v' (1 : K)) := rfl
    rw [hsmul]
    exact hzero
  · intro g hg_col
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at hg_col
    have hsmul : g • Ideal.Quotient.mk (I ^ (k + 1)) (MvPolynomial.monomial v' (1 : K)) =
        Ideal.Quotient.mk (I ^ (k + 1)) (g * MvPolynomial.monomial v' (1 : K)) := rfl
    rw [hsmul, Ideal.Quotient.eq_zero_iff_mem] at hg_col
    have hg_mem : g * MvPolynomial.monomial v' (1 : K) ∈ I ^ (k + 1) := hg_col
    rw [mem_monomPrime_iff]
    intro w hw
    by_contra hno
    push Not at hno
    letI : DecidablePred (fun u : Fin n →₀ ℕ => ∀ i ∈ A, u i = 0) := Classical.decPred _
    let g_out : MvPolynomial (Fin n) K :=
      ∑ u ∈ g.support with (∀ i ∈ A, u i = 0), MvPolynomial.monomial u (g.coeff u)
    let g_in : MvPolynomial (Fin n) K :=
      ∑ u ∈ g.support with ¬ (∀ i ∈ A, u i = 0), MvPolynomial.monomial u (g.coeff u)
    have hg_split : g = g_in + g_out := by
      conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff g]
      rw [add_comm, ← Finset.sum_filter_add_sum_filter_not g.support (fun u => ∀ i ∈ A, u i = 0)]
    have hg_in_P : g_in ∈ Audit.A1673.monomPrime K A := by
      rw [mem_monomPrime_iff]
      intro u hu
      have hnz : g_in.coeff u ≠ 0 := MvPolynomial.mem_support_iff.mp hu
      dsimp [g_in] at hnz
      rw [MvPolynomial.coeff_sum] at hnz
      obtain ⟨t, ht_filt, ht_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      have htu : t = u := by
        by_contra hne
        exact ht_nz (by simp [MvPolynomial.coeff_monomial, hne])
      subst htu
      have ht_not : ¬ (∀ i ∈ A, t i = 0) := (Finset.mem_filter.mp ht_filt).2
      push Not at ht_not
      obtain ⟨i, hiA, hti⟩ := ht_not
      exact ⟨i, hiA, Nat.pos_of_ne_zero hti⟩
    have hg_in_mem : g_in * MvPolynomial.monomial v' (1 : K) ∈ I ^ (k + 1) := by
      rw [← MvPolynomial.support_sum_monomial_coeff g_in, Finset.sum_mul]
      refine Ideal.sum_mem _ fun u hu => ?_
      rw [mem_monomPrime_iff] at hg_in_P
      obtain ⟨i, hiA, hui⟩ := hg_in_P u hu
      have hterm : MvPolynomial.monomial u (g_in.coeff u) * MvPolynomial.monomial v' (1 : K) =
          (MvPolynomial.C (g_in.coeff u) * MvPolynomial.monomial (u - Finsupp.single i 1) (1 : K)) *
            (MvPolynomial.X i * MvPolynomial.monomial v' (1 : K)) := by
        rw [X_mul_monomial, MvPolynomial.C_mul_monomial, mul_one,
          MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
        refine congrArg (fun e => MvPolynomial.monomial e _) ?_
        ext x
        by_cases hxi : x = i
        · subst hxi; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hxi]; omega
      rw [hterm]
      exact Ideal.mul_mem_left _ _ (hv'_adj i hiA)
    have hg_out_mem : g_out * MvPolynomial.monomial v' (1 : K) ∈ I ^ (k + 1) := by
      have hdiff : g_out * MvPolynomial.monomial v' (1 : K) =
          g * MvPolynomial.monomial v' (1 : K) - g_in * MvPolynomial.monomial v' (1 : K) := by
        rw [hg_split, add_mul]; ring
      rw [hdiff]
      exact (I ^ (k + 1)).sub_mem hg_mem hg_in_mem
    have hw_filt : w ∈ g.support.filter (fun u => ∀ i ∈ A, u i = 0) :=
      Finset.mem_filter.mpr ⟨hw, fun i hiA => Nat.eq_zero_of_le_zero (hno i hiA)⟩
    have hw_ne0 : g.coeff w ≠ 0 := MvPolynomial.mem_support_iff.mp hw
    have hprod_coeff : (g_out * MvPolynomial.monomial v' (1 : K)).coeff (v' + w) = g.coeff w := by
      dsimp [g_out]
      rw [Finset.sum_mul, MvPolynomial.coeff_sum, Finset.sum_eq_single w]
      · rw [MvPolynomial.monomial_mul_monomial, mul_one, add_comm w v', MvPolynomial.coeff_monomial,
          if_pos rfl]
      · intro b _ hbw
        rw [MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg]
        intro hEq
        rw [add_comm v' w] at hEq
        exact hbw (add_right_cancel hEq)
      · intro hnw; exact absurd hw_filt hnw
    have hsupp_prod : v' + w ∈ (g_out * MvPolynomial.monomial v' (1 : K)).support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hprod_coeff]; exact hw_ne0)
    have hbad := hIk1_mon _ hg_out_mem _ hsupp_prod
    exact hv'_ext w (fun i hiA => Nat.eq_zero_of_le_zero (hno i hiA)) hbad

end Sub.S2448
