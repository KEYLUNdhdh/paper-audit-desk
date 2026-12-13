import Mathlib

set_option autoImplicit false

namespace Audit.A2888

/-- One diffusion step: everyone already informed, plus neighbors informed by them. -/
def stepSet {ι : Type*} [DecidableEq ι] (diff : ι → Finset ι) (S : Finset ι) : Finset ι :=
  S ∪ S.biUnion diff

/-- Iterated diffusion sets starting from the seller neighbors init. -/
def iterDiff {ι : Type*} [DecidableEq ι] (init : Finset ι) (diff : ι → Finset ι) : ℕ → Finset ι
  | 0 => init
  | n + 1 => stepSet diff (iterDiff init diff n)

/-- Participants: buyers reached within card steps of the diffusion process. -/
def reachSet {ι : Type*} [Fintype ι] [DecidableEq ι] (init : Finset ι) (diff : ι → Finset ι) : Finset ι :=
  (Finset.range (Fintype.card ι + 1)).biUnion (iterDiff init diff)

/-- Downstream set d_i: i together with buyers for whom i is a diffusion critical node. -/
def dSet {ι : Type*} [Fintype ι] [DecidableEq ι] (init : Finset ι)
    (diff : ι → Finset ι) (i : ι) : Finset ι :=
  Finset.univ.filter (fun j => j = i ∨
    (j ∈ reachSet init diff ∧ j ∉ reachSet init (Function.update diff i ∅)))

/-- Highest reported valuation on a set, with value 0 on the empty set. -/
noncomputable def topVal {ι : Type*} (S : Finset ι) (bid : ι → ℝ) : ℝ :=
  if h : S.Nonempty then S.sup' h bid else 0

theorem stepSet_mono {ι : Type*} [DecidableEq ι] {diff diff' : ι → Finset ι}
    (h : ∀ i, diff i ⊆ diff' i) {S T : Finset ι} (hST : S ⊆ T) :
    stepSet diff S ⊆ stepSet diff' T := by
  intro x hx
  simp only [stepSet, Finset.mem_union, Finset.mem_biUnion] at hx ⊢
  rcases hx with hx | ⟨j, hjS, hxj⟩
  · exact Or.inl (hST hx)
  · exact Or.inr ⟨j, hST hjS, h j hxj⟩

theorem iterDiff_mono {ι : Type*} [DecidableEq ι] {diff diff' : ι → Finset ι}
    (h : ∀ i, diff i ⊆ diff' i) (init : Finset ι) :
    ∀ n, iterDiff init diff n ⊆ iterDiff init diff' n := by
  intro n
  induction n with
  | zero => exact Finset.Subset.refl _
  | succ n ih =>
    simp only [iterDiff]
    exact stepSet_mono h ih

theorem reachSet_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {diff diff' : ι → Finset ι}
    (h : ∀ i, diff i ⊆ diff' i) (init : Finset ι) :
    reachSet init diff ⊆ reachSet init diff' := by
  intro x hx
  simp only [reachSet, Finset.mem_biUnion, Finset.mem_range] at hx ⊢
  obtain ⟨k, hk, hkx⟩ := hx
  exact ⟨k, hk, iterDiff_mono h init k hkx⟩

theorem mem_dSet {ι : Type*} [Fintype ι] [DecidableEq ι] {init : Finset ι}
    {diff : ι → Finset ι} {i j : ι} :
    j ∈ dSet init diff i ↔ j = i ∨
      (j ∈ reachSet init diff ∧ j ∉ reachSet init (Function.update diff i ∅)) := by
  simp [dSet]

theorem self_mem_dSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (init : Finset ι) (diff : ι → Finset ι) (i : ι) :
    i ∈ dSet init diff i := by
  rw [mem_dSet]
  exact Or.inl rfl

theorem update_apply_of_ne {ι : Type*} [DecidableEq ι] {f : ι → Finset ι}
    {i j : ι} (v : Finset ι) (hj : j ≠ i) :
    Function.update f i v j = f j := by
  simp [Function.update, hj]

theorem reachSet_update_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (init : Finset ι) (diff : ι → Finset ι) (i : ι) :
    reachSet init (Function.update diff i ∅) ⊆ reachSet init diff := by
  apply reachSet_mono
  intro j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    exact Finset.empty_subset _
  · rw [update_apply_of_ne _ hj]

theorem topVal_of_not_nonempty {ι : Type*} {S : Finset ι} {bid : ι → ℝ}
    (h : ¬ S.Nonempty) : topVal S bid = 0 := dif_neg h

theorem topVal_of_nonempty {ι : Type*} {S : Finset ι} {bid : ι → ℝ}
    (h : S.Nonempty) : topVal S bid = S.sup' h bid := dif_pos h

theorem le_topVal {ι : Type*} {S : Finset ι} {bid : ι → ℝ} {j : ι}
    (hj : j ∈ S) : bid j ≤ topVal S bid := by
  rw [topVal_of_nonempty ⟨j, hj⟩]
  exact Finset.le_sup' bid hj

theorem topVal_le {ι : Type*} {S : Finset ι} {bid : ι → ℝ} {x : ℝ}
    (hS : S.Nonempty) (h : ∀ j ∈ S, bid j ≤ x) : topVal S bid ≤ x := by
  rw [topVal_of_nonempty hS]
  exact Finset.sup'_le hS bid h

theorem topVal_mono {ι : Type*} {S T : Finset ι} {bid : ι → ℝ}
    (hST : S ⊆ T) (hbid : ∀ j, 0 ≤ bid j) : topVal S bid ≤ topVal T bid := by
  by_cases hT : T.Nonempty
  · by_cases hS : S.Nonempty
    · exact topVal_le hS (fun j hj => le_topVal (hST hj))
    · rw [topVal_of_not_nonempty hS]
      obtain ⟨j, hj⟩ := hT
      exact le_trans (hbid j) (le_topVal hj)
  · have hS : ¬ S.Nonempty := by
      rintro ⟨j, hj⟩
      exact hT ⟨j, hST hj⟩
    rw [topVal_of_not_nonempty hS, topVal_of_not_nonempty hT]

theorem topVal_of_forall_zero {ι : Type*} {S : Finset ι} {bid : ι → ℝ}
    (hS : ∀ j ∈ S, bid j = 0) : topVal S bid = 0 := by
  by_cases h : S.Nonempty
  · apply le_antisymm
    · exact topVal_le h (fun j hj => le_of_eq (hS j hj))
    · obtain ⟨j, hj⟩ := h
      have hj0 := hS j hj
      rw [← hj0]
      exact le_topVal hj
  · exact topVal_of_not_nonempty h

theorem topVal_nonneg_of_nonempty {ι : Type*} {S : Finset ι} {bid : ι → ℝ}
    (hbid : ∀ j, 0 ≤ bid j) (hS : S.Nonempty) : 0 ≤ topVal S bid := by
  obtain ⟨j, hj⟩ := hS
  exact le_trans (hbid j) (le_topVal hj)

theorem topVal_update_of_not_mem {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {bid : ι → ℝ} {i : ι} {x : ℝ} (hi : i ∉ S) :
    topVal S (Function.update bid i x) = topVal S bid := by
  have hupd : ∀ j : ι, j ≠ i → Function.update bid i x j = bid j := by
    intro j hj
    simp [Function.update, hj]
  by_cases h : S.Nonempty
  · apply le_antisymm
    · apply topVal_le h
      intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      rw [hupd j hji]
      exact le_topVal hj
    · apply topVal_le h
      intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      rw [← hupd j hji]
      exact le_topVal hj
  · rw [topVal_of_not_nonempty h, topVal_of_not_nonempty h]

theorem reach_sdiff_dSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (init : Finset ι) (diff : ι → Finset ι) (i : ι) :
    reachSet init diff \ dSet init diff i =
      reachSet init (Function.update diff i ∅) \ {i} := by
  ext j
  simp only [Finset.mem_sdiff, Finset.mem_singleton, mem_dSet]
  constructor
  · rintro ⟨hjreach, hnotin⟩
    push_neg at hnotin
    obtain ⟨hjne, hnotcrit⟩ := hnotin
    refine ⟨?_, hjne⟩
    by_contra hjnot
    exact hjnot (hnotcrit hjreach)
  · rintro ⟨hjwithout, hjne⟩
    refine ⟨reachSet_update_subset init diff i hjwithout, ?_⟩
    rintro (rfl | ⟨-, hjnot⟩)
    · exact hjne rfl
    · exact hjnot hjwithout

theorem update_update_empty {ι : Type*} [DecidableEq ι] {f : ι → Finset ι}
    (a : ι) (b : Finset ι) :
    Function.update (Function.update f a b) a ∅ = Function.update f a ∅ := by
  funext j
  by_cases hj : j = a
  · subst hj
    simp [Function.update_self]
  · have h1 : Function.update (Function.update f a b) a ∅ j =
        Function.update f a b j := by simp [Function.update, hj]
    rw [h1]
    simp [Function.update, hj]

/-- Lemma 1: downstream sets are monotone in the diffusion set of i. -/
def claim_1 : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (init : Finset ι) (diff0 : ι → Finset ι)
    (i : ι) (r' r'' : Finset ι), r' ⊆ r'' →
    dSet init (Function.update diff0 i r') i ⊆
      dSet init (Function.update diff0 i r'') i

theorem prove_claim_1 : claim_1 := by
  intro ι _ _ init diff0 i r' r'' hr' hj hjmem
  rw [mem_dSet] at hjmem ⊢
  rcases hjmem with rfl | ⟨hjreach, hjnot⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨?_, ?_⟩
    · have hmono : ∀ k : ι, Function.update diff0 i r' k ⊆
          Function.update diff0 i r'' k := by
        intro k
        by_cases hk : k = i
        · subst hk
          rw [Function.update_self, Function.update_self]
          exact hr'
        · rw [update_apply_of_ne _ hk, update_apply_of_ne _ hk]
      exact reachSet_mono hmono init hjreach
    · rw [update_update_empty] at hjnot
      rw [update_update_empty]
      exact hjnot

/-- Proof step: deleting d_i from the participants deletes exactly i from the
participants reached without i outgoing diffusion. -/
def claim_8 : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (init : Finset ι)
    (diff : ι → Finset ι) (i : ι),
    reachSet init diff \ dSet init diff i =
      reachSet init (Function.update diff i ∅) \ {i}

theorem prove_claim_8 : claim_8 := by
  intro ι _ _ init diff i
  exact reach_sdiff_dSet init diff i

/-- Proof step: the welfare term without d_i does not depend on i diffusion set. -/
def claim_11 : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (init : Finset ι)
    (diff0 : ι → Finset ι) (i : ι) (r' r'' : Finset ι) (bid : ι → ℝ),
    topVal (reachSet init (Function.update diff0 i r') \
      dSet init (Function.update diff0 i r') i) bid =
    topVal (reachSet init (Function.update diff0 i r'') \
      dSet init (Function.update diff0 i r'') i) bid

theorem prove_claim_11 : claim_11 := by
  intro ι _ _ init diff0 i r' r'' bid
  rw [reach_sdiff_dSet, reach_sdiff_dSet, update_update_empty, update_update_empty]

/-- Proof step: fixing diffusion, truthful reporting maximizes VCG utility. -/
def claim_10 : Prop :=
  ∀ (M T v x : ℝ) (a : ℝ → ℝ),
    (∀ t, a t = 0 ∨ a t = 1) → (∀ t, a t = 1 → M ≤ t) →
    (∀ t, M < t → a t = 1) →
    max x M + a x * (v - x) - T ≤ max v M + a v * (v - v) - T

theorem prove_claim_10 : claim_10 := by
  intro M T v x a ha0 ha1 ha2
  have hRHS : max v M + a v * (v - v) - T = max v M - T := by ring
  rw [hRHS]
  have hkey : max x M + a x * (v - x) ≤ max v M := by
    rcases ha0 x with hx | hx
    · rw [hx]
      simp only [zero_mul, add_zero]
      by_cases hxM : M < x
      · have h1 := ha2 x hxM
        rw [hx] at h1
        norm_num at h1
      · have hxle : x ≤ M := le_of_not_gt hxM
        rw [max_eq_right hxle]
        exact le_max_right v M
    · have hMx : M ≤ x := ha1 x hx
      rw [hx, max_eq_left hMx]
      have h1 : x + 1 * (v - x) = v := by ring
      rw [h1]
      exact le_max_left v M
  linarith [hkey]

/-- Proof step: IDM payment terms exclude the buyer own report. -/
def claim_12 : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (init : Finset ι)
    (diff : ι → Finset ι) (bid : ι → ℝ) (i j : ι) (x : ℝ),
    i ∈ dSet init diff j →
    topVal (reachSet init diff \ dSet init diff j) (Function.update bid i x) =
      topVal (reachSet init diff \ dSet init diff j) bid

theorem prove_claim_12 : claim_12 := by
  intro ι _ _ init diff bid i j x hij
  apply topVal_update_of_not_mem
  intro hmem
  rw [Finset.mem_sdiff] at hmem
  exact hmem.2 hij

/-- Proof step: on-path IDM utility is nonnegative along decreasing d sets. -/
def claim_13 : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (init : Finset ι)
    (diff : ι → Finset ι) (bid : ι → ℝ) (i j : ι),
    dSet init diff j ⊆ dSet init diff i → (∀ k, 0 ≤ bid k) →
    0 ≤ topVal (reachSet init diff \ dSet init diff j) bid -
      topVal (reachSet init diff \ dSet init diff i) bid

theorem prove_claim_13 : claim_13 := by
  intro ι _ _ init diff bid i j hsub hbid
  have hmono : topVal (reachSet init diff \ dSet init diff i) bid ≤
      topVal (reachSet init diff \ dSet init diff j) bid := by
    apply topVal_mono _ hbid
    intro y hy
    rw [Finset.mem_sdiff] at hy ⊢
    refine ⟨hy.1, fun hydj => hy.2 (hsub hydj)⟩
  linarith

/-- Proof step: IDM revenue telescope over a critical sequence. -/
def claim_14 : Prop :=
  ∀ (n : ℕ) (a : ℕ → ℝ),
    (∑ k ∈ Finset.range n, (a k - a (k + 1))) + a n = a 0

theorem prove_claim_14 : claim_14 := by
  intro n a
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [ih]

/-- Chosen efficient winner: a maximizer of the report on a set. -/
noncomputable def vcgWinner {ι : Type*} (S : Finset ι) (bid : ι → ℝ) : Option ι :=
  if h : S.Nonempty then
    some (Classical.choose (Finset.exists_max_image S bid h))
  else none

theorem vcgWinner_spec {ι : Type*} {S : Finset ι} {bid : ι → ℝ} {w : ι}
    (h : vcgWinner S bid = some w) :
    w ∈ S ∧ ∀ j ∈ S, bid j ≤ bid w := by
  unfold vcgWinner at h
  by_cases hS : S.Nonempty
  · rw [dif_pos hS] at h
    have hEq : Classical.choose (Finset.exists_max_image S bid hS) = w := by
      exact Option.some.inj h
    have hs := Classical.choose_spec (Finset.exists_max_image S bid hS)
    rw [hEq] at hs
    exact hs
  · rw [dif_neg hS] at h
    simp at h

theorem vcgWinner_eq_some_of_nonempty {ι : Type*} {S : Finset ι} {bid : ι → ℝ}
    (hS : S.Nonempty) : ∃ w, vcgWinner S bid = some w := by
  unfold vcgWinner
  rw [dif_pos hS]
  exact ⟨_, rfl⟩

/-- Efficient allocation value of buyer i in the VCG mechanism. -/
noncomputable def vcgAlloc {ι : Type*} [Fintype ι] [DecidableEq ι]
    (init : Finset ι) (diff : ι → Finset ι) (bid : ι → ℝ) (i : ι) : ℝ :=
  if vcgWinner (reachSet init diff) bid = some i then 1 else 0

/-- VCG payment: welfare without d_i minus welfare of others under the allocation.
Non-participants pay 0. -/
noncomputable def vcgPay {ι : Type*} [Fintype ι] [DecidableEq ι]
    (init : Finset ι) (diff : ι → Finset ι) (bid : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ reachSet init diff then
    topVal (reachSet init diff \ dSet init diff i) bid -
      (topVal (reachSet init diff) bid -
        vcgAlloc init diff bid i * bid i)
  else 0

/-- Proof step: VCG individual rationality under a truthful valuation report. -/
def claim_9 : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (init : Finset ι)
    (diff0 : ι → Finset ι) (nb : ι → Finset ι) (truev bid0 : ι → ℝ),
    (∀ j, 0 ≤ truev j) → (∀ j, 0 ≤ bid0 j) → ∀ (i : ι) (r' : Finset ι),
    r' ⊆ nb i →
    0 ≤ vcgAlloc init (Function.update diff0 i r')
          (Function.update bid0 i (truev i)) i * truev i -
        vcgPay init (Function.update diff0 i r')
          (Function.update bid0 i (truev i)) i

theorem prove_claim_9 : claim_9 := by
  intro ι _ _ init diff0 nb truev bid0 htrue hbid0 i r' _
  by_cases hi : i ∈ reachSet init (Function.update diff0 i r')
  · have hbidU : ∀ j, 0 ≤ Function.update bid0 i (truev i) j := by
      intro j
      by_cases hj : j = i
      · rw [hj, Function.update_self]
        exact htrue i
      · have : Function.update bid0 i (truev i) j = bid0 j := by
          simp [Function.update, hj]
        rw [this]
        exact hbid0 j
    have hle : topVal (reachSet init (Function.update diff0 i r') \
          dSet init (Function.update diff0 i r') i)
          (Function.update bid0 i (truev i)) ≤
        topVal (reachSet init (Function.update diff0 i r'))
          (Function.update bid0 i (truev i)) :=
      topVal_mono (Finset.sdiff_subset) hbidU
    have hutil : vcgAlloc init (Function.update diff0 i r')
            (Function.update bid0 i (truev i)) i * truev i -
          vcgPay init (Function.update diff0 i r')
            (Function.update bid0 i (truev i)) i =
        topVal (reachSet init (Function.update diff0 i r'))
            (Function.update bid0 i (truev i)) -
          topVal (reachSet init (Function.update diff0 i r') \
            dSet init (Function.update diff0 i r') i)
            (Function.update bid0 i (truev i)) := by
      unfold vcgPay
      rw [if_pos hi, Function.update_self]
      ring
    rw [hutil]
    linarith
  · have hpay : vcgPay init (Function.update diff0 i r')
        (Function.update bid0 i (truev i)) i = 0 := by
      unfold vcgPay
      rw [if_neg hi]
    rw [hpay]
    have halloc : vcgAlloc init (Function.update diff0 i r')
        (Function.update bid0 i (truev i)) i = 0 ∨
        vcgAlloc init (Function.update diff0 i r')
          (Function.update bid0 i (truev i)) i = 1 := by
      unfold vcgAlloc
      by_cases hwin : vcgWinner (reachSet init (Function.update diff0 i r'))
          (Function.update bid0 i (truev i)) = some i
      · right
        rw [if_pos hwin]
      · left
        rw [if_neg hwin]
    rcases halloc with h0 | h1
    · rw [h0]
      simp
    · exfalso
      have hwin : vcgWinner (reachSet init (Function.update diff0 i r'))
          (Function.update bid0 i (truev i)) = some i := by
        have := h1
        unfold vcgAlloc at this
        by_cases hw : vcgWinner (reachSet init (Function.update diff0 i r'))
            (Function.update bid0 i (truev i)) = some i
        · exact hw
        · rw [if_neg hw] at this
          norm_num at this
      exact hi (vcgWinner_spec hwin).1

/-- Proof step: revenue in the sole-positive-bidder example behind Proposition 1. -/
def claim_15 : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (init : Finset ι)
    (diff : ι → Finset ι) (bid : ι → ℝ) (w : ι),
    vcgWinner (reachSet init diff) bid = some w → bid w = 1 →
    (∀ j ∈ reachSet init diff, j ≠ w → bid j = 0) →
    (∀ i ∈ reachSet init diff, i ≠ w → w ∈ dSet init diff i) →
    (∑ i, vcgPay init diff bid i) =
      -(((reachSet init diff).card : ℝ) - 1)

theorem prove_claim_15 : claim_15 := by
  intro ι _ _ init diff bid w hwinner hbidw hbid0 hcrit
  have hwpart : w ∈ reachSet init diff := (vcgWinner_spec hwinner).1
  have htopPart : topVal (reachSet init diff) bid = 1 := by
    apply le_antisymm
    · apply topVal_le ⟨w, hwpart⟩
      intro j hj
      by_cases hjw : j = w
      · subst hjw
        rw [hbidw]
      · rw [hbid0 j hj hjw]
        norm_num
    · have hle := le_topVal (S := reachSet init diff) (bid := bid) hwpart
      rw [hbidw] at hle
      exact hle
  have hpay : ∀ i ∈ reachSet init diff,
      vcgPay init diff bid i = if i = w then 0 else -1 := by
    intro i hi
    have htopd : topVal (reachSet init diff \ dSet init diff i) bid = 0 := by
      apply topVal_of_forall_zero
      intro j hj
      rw [Finset.mem_sdiff] at hj
      have hjw : j ≠ w := by
        intro hjweq
        apply hj.2
        rw [hjweq]
        by_cases hiw : i = w
        · rw [hiw]
          exact self_mem_dSet init diff w
        · exact hcrit i hi hiw
      exact hbid0 j hj.1 hjw
    unfold vcgPay
    rw [if_pos hi, htopd, htopPart]
    by_cases hiw : i = w
    · rw [hiw, if_pos rfl]
      have halloc : vcgAlloc init diff bid w = 1 := by
        unfold vcgAlloc
        rw [if_pos hwinner]
      rw [halloc, hbidw]
      norm_num
    · rw [if_neg hiw]
      have halloc : vcgAlloc init diff bid i = 0 := by
        unfold vcgAlloc
        rw [if_neg]
        intro hEq
        have hwi : w = i := Option.some.inj (hwinner.symm.trans hEq)
        exact hiw hwi.symm
      rw [halloc]
      norm_num
  calc (∑ i, vcgPay init diff bid i)
      = ∑ i ∈ reachSet init diff, vcgPay init diff bid i := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        unfold vcgPay
        rw [if_neg hi]
    _ = ∑ i ∈ reachSet init diff, (if i = w then (0 : ℝ) else -1) :=
        Finset.sum_congr rfl hpay
    _ = -(((reachSet init diff).card : ℝ) - 1) := by
        have h2 := Finset.add_sum_erase (reachSet init diff)
          (fun i => if i = w then (0 : ℝ) else -1) hwpart
        have herase : (∑ i ∈ (reachSet init diff).erase w,
            (if i = w then (0 : ℝ) else -1)) =
            -(((reachSet init diff).erase w).card : ℝ) := by
          have hconst : ∀ i ∈ (reachSet init diff).erase w,
              (if i = w then (0 : ℝ) else -1) = -1 := by
            intro i hi
            rw [Finset.mem_erase] at hi
            rw [if_neg hi.1]
          rw [Finset.sum_congr rfl hconst]
          simp
        rw [if_pos rfl] at h2
        rw [← h2, herase, Finset.card_erase_of_mem hwpart]
        have hcard : 1 ≤ (reachSet init diff).card :=
          Finset.one_le_card.mpr ⟨w, hwpart⟩
        rw [Nat.cast_sub hcard]
        simp


/-- A diffusion critical sequence for m, encoded by a natural indexed sequence: the upstream critical nodes x with m in dSet x, plus m itself. -/
def IdmSeqGood {ι : Type*} [Fintype ι] [DecidableEq ι] (init : Finset ι)
    (diff : ι → Finset ι) (bid : ι → ℝ) (m : ι) (n : ℕ) (seq : ℕ → ι) : Prop :=
  0 < n ∧ seq (n - 1) = m ∧ m ∈ reachSet init diff ∧
    (∀ j ∈ reachSet init diff, bid j ≤ bid m) ∧
    (∀ k, k < n → m ∈ dSet init diff (seq k)) ∧
    (∀ x, m ∈ dSet init diff x → ∃ k, k < n ∧ seq k = x) ∧
    (∀ k1 k2, k1 < n → k2 < n → seq k1 = seq k2 → k1 = k2) ∧
    (∀ k, k + 1 < n → dSet init diff (seq (k + 1)) ⊆ dSet init diff (seq k))

/-- The first index in the critical sequence satisfying the IDM allocation rule. -/
def IdmWinnerIdx {ι : Type*} [Fintype ι] [DecidableEq ι] (init : Finset ι)
    (diff : ι → Finset ι) (bid : ι → ℝ) (n : ℕ) (seq : ℕ → ι) (wp : ℕ) : Prop :=
  wp < n ∧
    ((wp + 1 = n) ∨ bid (seq wp) =
      topVal (reachSet init diff \ dSet init diff (seq (wp + 1))) bid) ∧
    (∀ k, k < wp → bid (seq k) ≠
      topVal (reachSet init diff \ dSet init diff (seq (k + 1))) bid)

/-- IDM sequence and winner data for a profile. -/
def IdmData {ι : Type*} [Fintype ι] [DecidableEq ι] (init : Finset ι)
    (diff : ι → Finset ι) (bid : ι → ℝ) (n : ℕ) (seq : ℕ → ι) (wp : ℕ) : Prop :=
  ∃ m, IdmSeqGood init diff bid m n seq ∧ IdmWinnerIdx init diff bid n seq wp

/-- IDM payment rule relative to a critical sequence and winner position. -/
def IdmPayRel {ι : Type*} [Fintype ι] [DecidableEq ι] (init : Finset ι)
    (diff : ι → Finset ι) (bid : ι → ℝ) (seq : ℕ → ι) (wp : ℕ)
    (pay : ι → ℝ) : Prop :=
  ∀ i : ι,
    (i = seq wp ∧ pay i = topVal (reachSet init diff \ dSet init diff i) bid) ∨
    (∃ k, k < wp ∧ seq k = i ∧ pay i =
      topVal (reachSet init diff \ dSet init diff i) bid -
        topVal (reachSet init diff \ dSet init diff (seq (k + 1))) bid) ∨
    ((∀ k, k ≤ wp → seq k ≠ i) ∧ pay i = 0)

/-- Existence of IDM sequence and winner data giving this payment function. -/
def IdmPayExists {ι : Type*} [Fintype ι] [DecidableEq ι] (init : Finset ι)
    (diff : ι → Finset ι) (bid : ι → ℝ) (pay : ι → ℝ) : Prop :=
  ∃ (n : ℕ) (seq : ℕ → ι) (wp : ℕ),
    IdmData init diff bid n seq wp ∧ IdmPayRel init diff bid seq wp pay

/-- Theorem 1: the VCG mechanism is individually rational and incentive compatible. -/
def claim_2 : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (init : Finset ι)
    (nb diff0 : ι → Finset ι) (truev bid0 : ι → ℝ),
    (∀ j, 0 ≤ truev j) → (∀ j, 0 ≤ bid0 j) → (∀ j, diff0 j ⊆ nb j) →
    ∀ (i : ι) (r' : Finset ι) (x : ℝ), r' ⊆ nb i → 0 ≤ x →
    0 ≤ vcgAlloc init (Function.update diff0 i r')
          (Function.update bid0 i (truev i)) i * truev i -
        vcgPay init (Function.update diff0 i r')
          (Function.update bid0 i (truev i)) i ∧
    vcgAlloc init (Function.update diff0 i r')
          (Function.update bid0 i x) i * truev i -
        vcgPay init (Function.update diff0 i r')
          (Function.update bid0 i x) i ≤
      vcgAlloc init (Function.update diff0 i (nb i))
          (Function.update bid0 i (truev i)) i * truev i -
        vcgPay init (Function.update diff0 i (nb i))
          (Function.update bid0 i (truev i)) i

/-- Lemma 2: IDM payment is independent of the own valuation report. -/
def claim_4 : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (init : Finset ι)
    (diff : ι → Finset ι) (bid : ι → ℝ), (∀ j, 0 ≤ bid j) →
    ∀ (i : ι) (x : ℝ), 0 ≤ x → ∀ (pay pay' : ι → ℝ),
    IdmPayExists init diff bid pay →
    IdmPayExists init diff (Function.update bid i x) pay' →
    pay' i = pay i

/-- Lemma 3: a buyer outside the winner critical sequence stays outside after
reducing diffusion effort from full diffusion. -/
def claim_5 : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (init : Finset ι)
    (nb diff0 : ι → Finset ι) (bid : ι → ℝ),
    (∀ j, 0 ≤ bid j) → (∀ j, diff0 j ⊆ nb j) →
    ∀ (i : ι) (r' : Finset ι), r' ⊆ nb i → diff0 i = nb i →
    ∀ (n : ℕ) (seq : ℕ → ι) (wp : ℕ),
    IdmData init diff0 bid n seq wp → (∀ k, k ≤ wp → seq k ≠ i) →
    ∀ (n' : ℕ) (seq' : ℕ → ι) (wp' : ℕ),
    IdmData init (Function.update diff0 i r') bid n' seq' wp' →
    ∀ k, k ≤ wp' → seq' k ≠ i

/-- Theorem 2: IDM is individually rational and incentive compatible. -/
def claim_6 : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (init : Finset ι)
    (nb diff0 : ι → Finset ι) (truev bid0 : ι → ℝ),
    (∀ j, 0 ≤ truev j) → (∀ j, 0 ≤ bid0 j) → (∀ j, diff0 j ⊆ nb j) →
    ∀ (i : ι) (r' : Finset ι) (x : ℝ), r' ⊆ nb i → 0 ≤ x →
    ∀ (n1 : ℕ) (seq1 : ℕ → ι) (wp1 : ℕ) (pay1 : ι → ℝ),
    IdmData init (Function.update diff0 i r')
      (Function.update bid0 i (truev i)) n1 seq1 wp1 →
    IdmPayRel init (Function.update diff0 i r')
      (Function.update bid0 i (truev i)) seq1 wp1 pay1 →
    ∀ (n2 : ℕ) (seq2 : ℕ → ι) (wp2 : ℕ) (pay2 : ι → ℝ),
    IdmData init (Function.update diff0 i (nb i))
      (Function.update bid0 i (truev i)) n2 seq2 wp2 →
    IdmPayRel init (Function.update diff0 i (nb i))
      (Function.update bid0 i (truev i)) seq2 wp2 pay2 →
    ∀ (n3 : ℕ) (seq3 : ℕ → ι) (wp3 : ℕ) (pay3 : ι → ℝ),
    IdmData init (Function.update diff0 i r')
      (Function.update bid0 i x) n3 seq3 wp3 →
    IdmPayRel init (Function.update diff0 i r')
      (Function.update bid0 i x) seq3 wp3 pay3 →
    0 ≤ (if i = seq1 wp1 then truev i else 0) - pay1 i ∧
    (if i = seq3 wp3 then truev i else 0) - pay3 i ≤
      (if i = seq2 wp2 then truev i else 0) - pay2 i

/-- Theorem 3: IDM is weakly budget balanced and its revenue is at least VCG revenue. -/
def claim_7 : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (init : Finset ι)
    (diff : ι → Finset ι) (bid : ι → ℝ), (∀ j, 0 ≤ bid j) →
    (reachSet init diff).Nonempty →
    ∃ (n : ℕ) (seq : ℕ → ι) (wp : ℕ) (pay : ι → ℝ),
      IdmData init diff bid n seq wp ∧
      IdmPayRel init diff bid seq wp pay ∧
      0 ≤ ∑ i, pay i ∧ (∑ i, vcgPay init diff bid i) ≤ ∑ i, pay i



/-- Proposition 1: VCG is not weakly budget balanced. -/
def claim_3 : Prop :=
  ∃ (l : ℕ) (hl : 2 ≤ l) (init : Finset (Fin l))
    (diff : Fin l → Finset (Fin l)) (bid : Fin l → ℝ),
    (∀ j, 0 ≤ bid j) ∧ bid ⟨l - 1, by omega⟩ = 1 ∧
    (∀ j, j ≠ ⟨l - 1, by omega⟩ → bid j = 0) ∧
    reachSet init diff = Finset.univ ∧
    (∀ i, i ≠ ⟨l - 1, by omega⟩ →
      ⟨l - 1, by omega⟩ ∈ dSet init diff i) ∧
    (∑ j, vcgPay init diff bid j) < 0

theorem prove_claim_3 : claim_3 := by
  refine ⟨2, by norm_num, {0},
    fun j => if j = 0 then {1} else ∅,
    fun j => if j = (1 : Fin 2) then 1 else 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = (1 : Fin 2)
    · simp [hj]
    · simp [hj]
  · have hlast : (⟨2 - 1, by norm_num⟩ : Fin 2) = 1 := Fin.ext (by norm_num)
    rw [hlast]
    simp
  · intro j hj
    have hj1 : j ≠ (1 : Fin 2) := by
      intro hj1
      apply hj
      have hlast : (⟨2 - 1, by norm_num⟩ : Fin 2) = 1 := Fin.ext (by norm_num)
      rw [hlast, hj1]
    simp [hj1]
  · decide
  · decide
  · have hlast : (⟨2 - 1, by norm_num⟩ : Fin 2) = 1 := Fin.ext (by norm_num)
    have hreach : reachSet ({0} : Finset (Fin 2))
        (fun j => if j = 0 then {1} else ∅) = Finset.univ := by decide
    have hwinner : vcgWinner (reachSet ({0} : Finset (Fin 2))
        (fun j => if j = 0 then {1} else ∅))
        (fun j => if j = (1 : Fin 2) then (1 : ℝ) else 0) = some ⟨2 - 1, by norm_num⟩ := by
      obtain ⟨w, hw⟩ := vcgWinner_eq_some_of_nonempty
        (S := reachSet ({0} : Finset (Fin 2)) (fun j => if j = 0 then {1} else ∅))
        (bid := fun j => if j = (1 : Fin 2) then (1 : ℝ) else 0)
        (by rw [hreach]; exact Finset.univ_nonempty)
      have hspec := vcgWinner_spec hw
      have hwlast : w = ⟨2 - 1, by norm_num⟩ := by
        by_contra hne
        have h1 : (fun j => if j = (1 : Fin 2) then (1 : ℝ) else 0)
            ⟨2 - 1, by norm_num⟩ ≤
            (fun j => if j = (1 : Fin 2) then (1 : ℝ) else 0) w :=
          hspec.2 _ (by rw [hreach]; exact Finset.mem_univ _)
        have hw1 : w ≠ (1 : Fin 2) := by
          intro hw1
          apply hne
          rw [hlast, hw1]
        simp only [hlast, hw1, if_true, if_false] at h1
        norm_num at h1
      rw [hwlast] at hw
      exact hw
    have hsum := prove_claim_15 ({0} : Finset (Fin 2))
      (fun j => if j = 0 then {1} else ∅)
      (fun j => if j = (1 : Fin 2) then (1 : ℝ) else 0)
      ⟨2 - 1, by norm_num⟩ hwinner (by rw [hlast]; simp)
      (by
        intro j _ hjne
        have hj1 : j ≠ (1 : Fin 2) := by
          intro hj1
          apply hjne
          rw [hlast, hj1]
        simp [hj1])
      (by decide)
    rw [hsum, hreach]
    simp

end Audit.A2888
