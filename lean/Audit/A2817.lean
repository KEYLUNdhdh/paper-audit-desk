import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Weights.IsSimple
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

set_option autoImplicit false

namespace Audit.A2817

noncomputable def isShortRoot {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing ι ℂ M N) [P.IsCrystallographic]
    (i : ι) : Prop :=
  ∃ j : ι, (P.posRootForm ℤ).rootLength i < (P.posRootForm ℤ).rootLength j

noncomputable def isLongRoot {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing ι ℂ M N) [P.IsCrystallographic]
    (i : ι) : Prop :=
  ∀ j : ι, (P.posRootForm ℤ).rootLength j ≤ (P.posRootForm ℤ).rootLength i

def shortSimpleIdx {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing ι ℂ M N) [P.IsCrystallographic]
    (b : P.Base) : Set ι :=
  {i | i ∈ b.support ∧ isShortRoot P i}

def isShortSubPos {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing ι ℂ M N) [P.IsCrystallographic]
    (b : P.Base) (i : ι) : Prop :=
  b.IsPos i ∧ P.root i ∈ Submodule.span ℤ (P.root '' shortSimpleIdx P b)

noncomputable def shortWeylGroup {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing ι ℂ M N) [P.IsCrystallographic]
    (b : P.Base) : Subgroup P.weylGroup :=
  Subgroup.closure {g | ∃ i ∈ shortSimpleIdx P b, g = RootPairing.weylGroup.ofIdx P i}

def hasRootLengthRatioTwo {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing ι ℂ M N) [P.IsCrystallographic] : Prop :=
  ∃ i j : ι, (P.posRootForm ℤ).rootLength j = 2 * (P.posRootForm ℤ).rootLength i

/-- Lemma 2.2: If α ∈ Δ_+ \ Δ_+^{sh} and w ∈ W^{sh}, then w α ∈ Δ_+ \ Δ_+^{sh}. -/
def claim_1 : Prop :=
  ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base)
    (α : H.root) (w : (LieAlgebra.IsKilling.rootSystem H).weylGroup),
    b.IsPos α →
    ¬ isShortSubPos (LieAlgebra.IsKilling.rootSystem H) b α →
    w ∈ shortWeylGroup (LieAlgebra.IsKilling.rootSystem H) b →
    b.IsPos ((LieAlgebra.IsKilling.rootSystem H).weylGroupToPerm w α) ∧
    ¬ isShortSubPos (LieAlgebra.IsKilling.rootSystem H) b
      ((LieAlgebra.IsKilling.rootSystem H).weylGroupToPerm w α)

/-- Lemma 4.6: For g of type B_n, C_n or F_4 (squared root length ratio r = 2),
if γ ∈ Δ_+ \ Δ_+^{sh} is a short root, there exist short α ∈ Δ_+ and long β ∈ Δ_+
with γ = α + β. -/
def claim_2 : Prop :=
  ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base),
    hasRootLengthRatioTwo (LieAlgebra.IsKilling.rootSystem H) →
    ∀ (γ : H.root),
      b.IsPos γ →
      ¬ isShortSubPos (LieAlgebra.IsKilling.rootSystem H) b γ →
      isShortRoot (LieAlgebra.IsKilling.rootSystem H) γ →
      ∃ α β : H.root,
        b.IsPos α ∧ isShortRoot (LieAlgebra.IsKilling.rootSystem H) α ∧
        b.IsPos β ∧ isLongRoot (LieAlgebra.IsKilling.rootSystem H) β ∧
        (LieAlgebra.IsKilling.rootSystem H).root γ =
          (LieAlgebra.IsKilling.rootSystem H).root α +
          (LieAlgebra.IsKilling.rootSystem H).root β

private lemma reflectionPerm_preserves_not_shortSubPos
    {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ M N) [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) {k α : ι}
    (hk : k ∈ shortSimpleIdx P b) (hαpos : b.IsPos α) (hαnot : ¬ isShortSubPos P b α) :
    b.IsPos (P.reflectionPerm k α) ∧ ¬ isShortSubPos P b (P.reflectionPerm k α) := by
  have hα_not_span : P.root α ∉ Submodule.span ℤ (P.root '' shortSimpleIdx P b) :=
    fun h => hαnot ⟨hαpos, h⟩
  have hαk : α ≠ k := by
    intro heq
    subst heq
    exact hα_not_span (Submodule.subset_span ⟨α, hk, rfl⟩)
  have hpos' : b.IsPos (P.reflectionPerm k α) := hαpos.reflectionPerm hk.1 hαk
  refine ⟨hpos', fun hmem => hα_not_span ?_⟩
  have hEq : P.root (P.reflectionPerm k α) = P.root α - P.pairingIn ℤ α k • P.root k := by
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root' ℤ]
  have hk_span : P.root k ∈ Submodule.span ℤ (P.root '' shortSimpleIdx P b) :=
    Submodule.subset_span ⟨k, hk, rfl⟩
  have hadd := Submodule.add_mem _ hmem.2 (Submodule.smul_mem _ (P.pairingIn ℤ α k) hk_span)
  rw [hEq, sub_add_cancel] at hadd
  exact hadd

private lemma claim_1_general
    {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ M N) [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) (α : ι) (w : P.weylGroup)
    (hαpos : b.IsPos α) (hαnot : ¬ isShortSubPos P b α) (hw : w ∈ shortWeylGroup P b) :
    b.IsPos (P.weylGroupToPerm w α) ∧ ¬ isShortSubPos P b (P.weylGroupToPerm w α) := by
  have hboth : (∀ β, b.IsPos β → ¬ isShortSubPos P b β →
      b.IsPos (P.weylGroupToPerm w β) ∧ ¬ isShortSubPos P b (P.weylGroupToPerm w β)) ∧
      (∀ β, b.IsPos β → ¬ isShortSubPos P b β →
      b.IsPos (P.weylGroupToPerm w⁻¹ β) ∧ ¬ isShortSubPos P b (P.weylGroupToPerm w⁻¹ β)) := by
    refine Subgroup.closure_induction
      (p := fun w _ =>
        (∀ β, b.IsPos β → ¬ isShortSubPos P b β →
          b.IsPos (P.weylGroupToPerm w β) ∧ ¬ isShortSubPos P b (P.weylGroupToPerm w β)) ∧
        (∀ β, b.IsPos β → ¬ isShortSubPos P b β →
          b.IsPos (P.weylGroupToPerm w⁻¹ β) ∧ ¬ isShortSubPos P b (P.weylGroupToPerm w⁻¹ β)))
      ?_ ?_ ?_ ?_ hw
    · rintro g ⟨k, hk, rfl⟩
      have hsq : (RootPairing.weylGroup.ofIdx P k)⁻¹ = RootPairing.weylGroup.ofIdx P k := by
        apply Subtype.ext
        change (RootPairing.Equiv.reflection P k)⁻¹ = RootPairing.Equiv.reflection P k
        exact RootPairing.Equiv.reflection_inv P k
      have hgen : ∀ β, b.IsPos β → ¬ isShortSubPos P b β →
          b.IsPos (P.weylGroupToPerm (RootPairing.weylGroup.ofIdx P k) β) ∧
          ¬ isShortSubPos P b (P.weylGroupToPerm (RootPairing.weylGroup.ofIdx P k) β) := by
        intro β hβpos hβnot
        exact reflectionPerm_preserves_not_shortSubPos P b hk hβpos hβnot
      exact ⟨hgen, by simpa [hsq] using hgen⟩
    · exact ⟨fun β h1 h2 => by simpa using And.intro h1 h2,
        fun β h1 h2 => by simpa using And.intro h1 h2⟩
    · intro x y _ _ ihx ihy
      refine ⟨fun β h1 h2 => ?_, fun β h1 h2 => ?_⟩
      · rw [map_mul, Equiv.Perm.mul_apply]
        obtain ⟨ha, hb⟩ := ihy.1 β h1 h2
        exact ihx.1 _ ha hb
      · rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply]
        obtain ⟨ha, hb⟩ := ihx.2 β h1 h2
        exact ihy.2 _ ha hb
    · intro x _ ihx
      exact ⟨ihx.2, by simpa using ihx.1⟩
  exact hboth.1 α hαpos hαnot

theorem prove_claim_1 : claim_1 := by
  intro L _ _ _ _ H _ b α w hαpos hαnot hw
  exact claim_1_general (LieAlgebra.IsKilling.rootSystem H) b α w hαpos hαnot hw

private lemma rootLength_reflectionPerm
    {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ M N) [P.IsCrystallographic] (k i : ι) :
    (P.posRootForm ℤ).rootLength (P.reflectionPerm k i) = (P.posRootForm ℤ).rootLength i := by
  apply FaithfulSMul.algebraMap_injective ℤ ℂ
  rw [RootPairing.RootPositiveForm.algebraMap_rootLength,
    RootPairing.RootPositiveForm.algebraMap_rootLength,
    RootPairing.root_reflectionPerm]
  exact (P.posRootForm ℤ).isOrthogonal_reflection k (P.root i) (P.root i)

private lemma isShortRoot_reflectionPerm
    {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ M N) [P.IsCrystallographic] (k i : ι) :
    isShortRoot P (P.reflectionPerm k i) ↔ isShortRoot P i := by
  simp only [isShortRoot, rootLength_reflectionPerm]

private lemma isLongRoot_reflectionPerm
    {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ M N) [P.IsCrystallographic] (k i : ι) :
    isLongRoot P (P.reflectionPerm k i) ↔ isLongRoot P i := by
  simp only [isLongRoot, rootLength_reflectionPerm]

private lemma rootLength_dichotomy_ratio_two
    {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ M N) [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    (h2 : hasRootLengthRatioTwo P) :
    ∃ L : ℤ, 0 < L ∧
      (∀ k : ι, isShortRoot P k ↔ (P.posRootForm ℤ).rootLength k = L) ∧
      (∀ k : ι, isLongRoot P k ↔ (P.posRootForm ℤ).rootLength k = 2 * L) := by
  obtain ⟨i₀, j₀, hij₀⟩ := h2
  have hLpos : 0 < (P.posRootForm ℤ).rootLength i₀ := (P.posRootForm ℤ).rootLength_pos i₀
  have hne : (P.posRootForm ℤ).toInvariantForm.form (P.root i₀) (P.root i₀) ≠
      (P.posRootForm ℤ).toInvariantForm.form (P.root j₀) (P.root j₀) := by
    intro heq
    have h1 : (P.posRootForm ℤ).rootLength i₀ = (P.posRootForm ℤ).rootLength j₀ := by
      apply FaithfulSMul.algebraMap_injective ℤ ℂ
      rw [RootPairing.RootPositiveForm.algebraMap_rootLength,
        RootPairing.RootPositiveForm.algebraMap_rootLength]
      exact heq
    omega
  have hall : ∀ k : ι, (P.posRootForm ℤ).rootLength k = (P.posRootForm ℤ).rootLength i₀ ∨
      (P.posRootForm ℤ).rootLength k = 2 * (P.posRootForm ℤ).rootLength i₀ := by
    intro k
    have h := (P.posRootForm ℤ).toInvariantForm.apply_eq_or_of_apply_ne hne k
    rcases h with hk | hk
    · left
      apply FaithfulSMul.algebraMap_injective ℤ ℂ
      rw [RootPairing.RootPositiveForm.algebraMap_rootLength,
        RootPairing.RootPositiveForm.algebraMap_rootLength]
      exact hk
    · right
      have hkj : (P.posRootForm ℤ).rootLength k = (P.posRootForm ℤ).rootLength j₀ := by
        apply FaithfulSMul.algebraMap_injective ℤ ℂ
        rw [RootPairing.RootPositiveForm.algebraMap_rootLength,
          RootPairing.RootPositiveForm.algebraMap_rootLength]
        exact hk
      omega
  refine ⟨(P.posRootForm ℤ).rootLength i₀, hLpos, ?_, ?_⟩
  · intro k
    constructor
    · rintro ⟨m, hm⟩
      rcases hall k with hk | hk <;> rcases hall m with hm' | hm' <;> omega
    · intro hk
      exact ⟨j₀, by omega⟩
  · intro k
    constructor
    · intro hk
      have hkj := hk j₀
      rcases hall k with hk' | hk' <;> omega
    · intro hk m
      rcases hall m with hm | hm <;> omega

private lemma claim_2_general
    {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ M N) [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    (b : P.Base) (h2 : hasRootLengthRatioTwo P)
    (γ : ι) (hγpos : b.IsPos γ) (hγnot : ¬ isShortSubPos P b γ) (hγsh : isShortRoot P γ) :
    ∃ α β : ι, b.IsPos α ∧ isShortRoot P α ∧ b.IsPos β ∧ isLongRoot P β ∧
      P.root γ = P.root α + P.root β := by
  obtain ⟨L, hLpos, hsh_iff, hlg_iff⟩ := rootLength_dichotomy_ratio_two P h2
  set B := P.posRootForm ℤ
  have hmain : ∀ n : ℕ, ∀ γ : ι, (b.height γ).toNat = n →
      b.IsPos γ → ¬ isShortSubPos P b γ → isShortRoot P γ →
      ∃ α β : ι, b.IsPos α ∧ isShortRoot P α ∧ b.IsPos β ∧ isLongRoot P β ∧
        P.root γ = P.root α + P.root β := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih γ hn hγpos hγnot hγsh
    obtain ⟨i, hi_supp, hi_pair⟩ := hγpos.exists_mem_support_pos_pairingIn
    have hγi_pos : 0 < P.pairingIn ℤ γ i := (P.zero_lt_pairingIn_iff B i γ).mp hi_pair
    have hγ_ne_i : γ ≠ i := by
      intro heq
      subst heq
      exact hγnot ⟨hγpos, Submodule.subset_span ⟨γ, ⟨hi_supp, hγsh⟩, rfl⟩⟩
    have hroot_ne : P.root γ ≠ P.root i := fun h => hγ_ne_i (P.root.injective h)
    have hroot_ne_neg : P.root γ ≠ -P.root i := by
      intro hneg
      let _ := P.indexNeg
      have hneg' : P.root γ = P.root (-i) := by simpa using hneg
      have hγeq : γ = -i := P.root.injective hneg'
      have hneg_pos : b.IsPos (-i) := hγeq ▸ hγpos
      have hi_pos : b.IsPos i := b.isPos_of_mem_support hi_supp
      exact (RootPairing.Base.IsPos.neg_iff_not b i).mp hneg_pos hi_pos
    have hpair_set := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed' γ i hroot_ne hroot_ne_neg
    have hswap := B.pairingIn_mul_eq_pairingIn_mul_swap i γ
    have hlen_γ : B.rootLength γ = L := (hsh_iff γ).mp hγsh
    have hγi_eq_one : P.pairingIn ℤ γ i = 1 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hpair_set
      by_cases hish : isShortRoot P i
      · have hlen_i : B.rootLength i = L := (hsh_iff i).mp hish
        rw [hlen_γ, hlen_i] at hswap
        have hpeq : P.pairingIn ℤ γ i = P.pairingIn ℤ i γ := by nlinarith
        rcases hpair_set with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ |
          ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ <;> omega
      · have hilg : isLongRoot P i := by
          intro j
          by_contra hlt
          exact hish ⟨j, lt_of_not_ge hlt⟩
        have hlen_i : B.rootLength i = 2 * L := (hlg_iff i).mp hilg
        rw [hlen_γ, hlen_i] at hswap
        have hpeq : P.pairingIn ℤ i γ = 2 * P.pairingIn ℤ γ i := by nlinarith
        rcases hpair_set with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ |
          ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ <;> omega
    set γ' := P.reflectionPerm i γ
    have hγ'_root : P.root γ' = P.root γ - P.root i := by
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root' ℤ, hγi_eq_one,
        one_zsmul]
    have hγ_add : P.root γ = P.root γ' + P.root i := by
      rw [hγ'_root, sub_add_cancel]
    have hγ'_pos : b.IsPos γ' := hγpos.reflectionPerm hi_supp hγ_ne_i
    have hγ'_sh : isShortRoot P γ' := (isShortRoot_reflectionPerm P i γ).mpr hγsh
    by_cases hish : isShortRoot P i
    · have hi_shidx : i ∈ shortSimpleIdx P b := ⟨hi_supp, hish⟩
      have hγ'_not : ¬ isShortSubPos P b γ' :=
        (reflectionPerm_preserves_not_shortSubPos P b hi_shidx hγpos hγnot).2
      have hht_lt : (b.height γ').toNat < n := by
        have h1 : b.height γ' = b.height γ - b.height i := b.height_sub hγ'_root
        have h2' : b.height i = 1 := b.height_one_of_mem_support hi_supp
        have h3 : 0 < b.height γ' := hγ'_pos
        have h4 : 0 < b.height γ := hγpos
        omega
      obtain ⟨α, β, hαpos, hαsh, hβpos, hβlg, hsum⟩ :=
        ih (b.height γ').toNat hht_lt γ' rfl hγ'_pos hγ'_not hγ'_sh
      have hα_ne_i : α ≠ i := by
        intro heq
        subst heq
        have hγ_eq : P.root γ = P.root β + (2 : ℤ) • P.root α := by
          rw [hγ_add, hsum]
          module
        have hpair_eq : P.pairingIn ℤ γ α = P.pairingIn ℤ β α + 2 * 2 := by
          apply FaithfulSMul.algebraMap_injective ℤ ℂ
          have hcor := congrArg (P.coroot' α) hγ_eq
          simp only [map_add, map_zsmul, RootPairing.root_coroot'_eq_pairing,
            RootPairing.pairing_same, zsmul_eq_mul, Int.cast_ofNat] at hcor
          simp only [RootPairing.algebraMap_pairingIn, map_add, map_mul, map_ofNat]
          exact hcor
        have hlen_β : B.rootLength β = 2 * L := (hlg_iff β).mp hβlg
        have hlen_α : B.rootLength α = L := (hsh_iff α).mp hαsh
        have hswap_βα := B.pairingIn_mul_eq_pairingIn_mul_swap α β
        rw [hlen_β, hlen_α] at hswap_βα
        have hβα_even : P.pairingIn ℤ β α = 2 * P.pairingIn ℤ α β := by nlinarith
        omega
      have hβ_ne_i : β ≠ i := by
        intro heq
        subst heq
        have hlen1 := (hlg_iff β).mp hβlg
        have hlen2 := (hsh_iff β).mp hish
        omega
      refine ⟨P.reflectionPerm i α, P.reflectionPerm i β,
        hαpos.reflectionPerm hi_supp hα_ne_i,
        (isShortRoot_reflectionPerm P i α).mpr hαsh,
        hβpos.reflectionPerm hi_supp hβ_ne_i,
        (isLongRoot_reflectionPerm P i β).mpr hβlg, ?_⟩
      rw [RootPairing.root_reflectionPerm, RootPairing.root_reflectionPerm, ← map_add, ← hsum,
        ← RootPairing.root_reflectionPerm, RootPairing.reflectionPerm_self]
    · have hilg : isLongRoot P i := by
        intro j
        by_contra hlt
        exact hish ⟨j, lt_of_not_ge hlt⟩
      exact ⟨γ', i, hγ'_pos, hγ'_sh, b.isPos_of_mem_support hi_supp, hilg, hγ_add⟩
  exact hmain (b.height γ).toNat γ rfl hγpos hγnot hγsh

theorem prove_claim_2 : claim_2 := by
  intro L _ _ _ _ H _ b h2 γ hγpos hγnot hγsh
  exact claim_2_general (LieAlgebra.IsKilling.rootSystem H) b h2 γ hγpos hγnot hγsh

end Audit.A2817
