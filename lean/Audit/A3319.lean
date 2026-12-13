import Mathlib

set_option autoImplicit false

namespace Audit.A3319

def GenPos (P : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → b ≠ c → a ≠ c → ¬ Collinear ℝ ({a, b, c} : Set (ℝ × ℝ))
def ConvexPos (X : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ X, p ∉ convexHull ℝ ((X.erase p : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))
def IsCup (X : Finset (ℝ × ℝ)) : Prop :=
  ConvexPos X ∧ ∀ p ∈ X, ∃ m : ℝ, ∀ q ∈ X, p.2 - m * p.1 ≤ q.2 - m * q.1
def IsCap (X : Finset (ℝ × ℝ)) : Prop :=
  ConvexPos X ∧ ∀ p ∈ X, ∃ m : ℝ, ∀ q ∈ X, q.2 - m * q.1 ≤ p.2 - m * p.1
def ESProp (n N : ℕ) : Prop :=
  ∀ P : Finset (ℝ × ℝ), GenPos P → P.card = N → ∃ S ⊆ P, S.card = n ∧ ConvexPos S
noncomputable def esVal (n : ℕ) : ℕ :=
  sInf {N | ESProp n N}
def CupCapProp (k l N : ℕ) : Prop :=
  ∀ P : Finset (ℝ × ℝ), GenPos P → P.card = N →
    (∃ X ⊆ P, X.card = k ∧ IsCup X) ∨ (∃ X ⊆ P, X.card = l ∧ IsCap X)
noncomputable def fVal (k l : ℕ) : ℕ :=
  sInf {N | CupCapProp k l N}
def TransColor (N : ℕ) (c : Finset (Fin N) → Bool) : Prop :=
  ∀ i1 i2 i3 i4 : Fin N, i1 < i2 → i2 < i3 → i3 < i4 →
    (c {i1, i2, i3} = true ∧ c {i2, i3, i4} = true → c {i1, i2, i4} = true ∧ c {i1, i3, i4} = true) ∧
    (c {i1, i2, i3} = false ∧ c {i2, i3, i4} = false → c {i1, i2, i4} = false ∧ c {i1, i3, i4} = false)
def GProp (k l N : ℕ) : Prop :=
  ∀ c : Finset (Fin N) → Bool, TransColor N c →
    (∃ S : Finset (Fin N), S.card = k ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ d ∈ S, a ≠ b → b ≠ d → a ≠ d → c {a, b, d} = true) ∨
    (∃ S : Finset (Fin N), S.card = l ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ d ∈ S, a ≠ b → b ≠ d → a ≠ d → c {a, b, d} = false)
noncomputable def gVal (k l : ℕ) : ℕ :=
  sInf {N | GProp k l N}
def claim_1 : Prop :=
  ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → 3 ≤ n →
    (esVal n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) + 6 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.logb 2 (n : ℝ))
def claim_2 : Prop :=
  ∀ X : Finset (ℝ × ℝ), GenPos X → (∀ S ⊆ X, S.card = 4 → ConvexPos S) → ConvexPos X
def claim_3 : Prop :=
  ∀ k l : ℕ, 2 ≤ k → 2 ≤ l → fVal k l = (k + l - 4).choose (k - 2) + 1
def claim_4 : Prop :=
  ∀ k l : ℕ, 2 ≤ k → 2 ≤ l → gVal k l = fVal k l ∧ fVal k l = (k + l - 4).choose (k - 2) + 1
theorem collinear_of_mem_segment {a b p : ℝ × ℝ} (h : p ∈ segment ℝ a b) :
    Collinear ℝ ({a, b, p} : Set (ℝ × ℝ)) := by
  obtain ⟨x, y, hx, hy, hxy, rfl⟩ := h
  have hw : Wbtw ℝ a (x • a + y • b) b := by
    refine ⟨y, ⟨hy, by linarith⟩, ?_⟩
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    rw [show x = 1 - y by linarith, smul_sub]
    module
  have hc := hw.collinear
  convert hc using 1
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto
theorem card_le_three_of_affineIndependent {t : Finset (ℝ × ℝ)}
    (h : AffineIndependent ℝ ((↑) : t → ℝ × ℝ)) : t.card ≤ 3 := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp
  · obtain ⟨p, hp⟩ := ht
    haveI : Nonempty t := ⟨⟨p, hp⟩⟩
    have h1 := h.finrank_vectorSpan_add_one
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → ℝ × ℝ))) ≤ 2 := by
      have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
      rw [← hfin]
      exact Submodule.finrank_le _
    have h3 : Fintype.card t = t.card := Fintype.card_coe t
    omega
theorem prove_claim_2 : claim_2 := by
  intro X hgen h4 p hp hmem
  rw [convexHull_eq_union] at hmem
  simp only [Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨t, ht_sub, ht_aff, ht_mem⟩ := hmem
  have ht_card : t.card ≤ 3 := card_le_three_of_affineIndependent ht_aff
  have htX : t ⊆ X := Finset.Subset.trans (Finset.coe_subset.mp ht_sub) (Finset.erase_subset p X)
  have hp_notin : p ∉ t := by
    intro hpt
    have hpe : p ∈ X.erase p := Finset.coe_subset.mp ht_sub hpt
    exact (Finset.mem_erase.mp hpe).1 rfl
  have hcases : t.card = 0 ∨ t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · obtain rfl : t = ∅ := Finset.card_eq_zero.mp h0
    simp at ht_mem
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at ht_mem
    subst ht_mem
    exact hp_notin (Finset.mem_singleton_self _)
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    have haX : a ∈ X := htX (by simp)
    have hbX : b ∈ X := htX (by simp)
    have hap : a ≠ p := by
      intro h
      apply hp_notin
      rw [← h]
      simp
    have hbp : b ≠ p := by
      intro h
      apply hp_notin
      rw [← h]
      simp
    rw [Finset.coe_pair, convexHull_pair] at ht_mem
    have hcol := collinear_of_mem_segment ht_mem
    exact hgen a haX b hbX p hp hab hbp hap hcol
  · have hSsub : insert p t ⊆ X := Finset.insert_subset hp htX
    have hScard : (insert p t).card = 4 := by
      rw [Finset.card_insert_of_notMem hp_notin, h3]
    have hconv := h4 (insert p t) hSsub hScard
    have hpmem : p ∈ insert p t := Finset.mem_insert_self p t
    have hnot := hconv p hpmem
    apply hnot
    have herase : (insert p t).erase p = t := Finset.erase_insert hp_notin
    rw [herase]
    exact ht_mem


def ChainOf {α : Type*} [Preorder α] (s : Finset α) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → x ≤ y ∨ y ≤ x
def AntichainOf {α : Type*} [Preorder α] (s : Finset α) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ x ≤ y ∧ ¬ y ≤ x
def chainsEnding {α : Type*} [Preorder α] [DecidableEq α] [DecidableLE α] (P : Finset α) (x : α) : Finset (Finset α) :=
  P.powerset.filter (fun C => (∀ a ∈ C, ∀ b ∈ C, a ≠ b → a ≤ b ∨ b ≤ a) ∧ x ∈ C ∧ ∀ y ∈ C, y ≤ x)
theorem singleton_mem_chainsEnding {α : Type*} [Preorder α] [DecidableEq α] [DecidableLE α] {P : Finset α} {x : α} (hx : x ∈ P) :
    ({x} : Finset α) ∈ chainsEnding P x := by
  rw [chainsEnding, Finset.mem_filter]
  refine ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx), ?_, Finset.mem_singleton_self x, ?_⟩
  · intro a ha b hb hab
    rw [Finset.mem_singleton] at ha hb
    subst ha; subst hb; exact absurd rfl hab
  · intro y hy
    rw [Finset.mem_singleton] at hy
    exact hy.le
theorem chainsEnding_image_nonempty {α : Type*} [Preorder α] [DecidableEq α] [DecidableLE α] {P : Finset α} {x : α} (hx : x ∈ P) :
    ((chainsEnding P x).image Finset.card).Nonempty :=
  ⟨({x} : Finset α).card, Finset.mem_image.mpr ⟨{x}, singleton_mem_chainsEnding hx, rfl⟩⟩
def mirskyLevel {α : Type*} [Preorder α] [DecidableEq α] [DecidableLE α] (P : Finset α) (x : α) : ℕ :=
  if h : x ∈ P then ((chainsEnding P x).image Finset.card).max' (chainsEnding_image_nonempty h) else 0
theorem mirskyLevel_pos {α : Type*} [Preorder α] [DecidableEq α] [DecidableLE α] {P : Finset α} {x : α} (hx : x ∈ P) :
    0 < mirskyLevel P x := by
  rw [mirskyLevel, dif_pos hx]
  have hmem : ({x} : Finset α).card ∈ (chainsEnding P x).image Finset.card :=
    Finset.mem_image.mpr ⟨{x}, singleton_mem_chainsEnding hx, rfl⟩
  have hle := Finset.le_max' _ _ hmem
  simp only [Finset.card_singleton] at hle
  omega
theorem mirskyLevel_spec {α : Type*} [Preorder α] [DecidableEq α] [DecidableLE α] {P : Finset α} {x : α} (hx : x ∈ P) :
    ∃ C ⊆ P, ChainOf C ∧ x ∈ C ∧ (∀ y ∈ C, y ≤ x) ∧ C.card = mirskyLevel P x := by
  rw [mirskyLevel, dif_pos hx]
  have hmem := Finset.max'_mem ((chainsEnding P x).image Finset.card) (chainsEnding_image_nonempty hx)
  rw [Finset.mem_image] at hmem
  obtain ⟨C, hC, hcard⟩ := hmem
  rw [chainsEnding, Finset.mem_filter] at hC
  exact ⟨C, Finset.mem_powerset.mp hC.1, hC.2.1, hC.2.2.1, hC.2.2.2, hcard⟩
theorem card_le_mirskyLevel {α : Type*} [Preorder α] [DecidableEq α] [DecidableLE α] {P : Finset α} {x : α} {C : Finset α}
    (hsub : C ⊆ P) (hch : ChainOf C) (hxC : x ∈ C) (hle : ∀ y ∈ C, y ≤ x) (hx : x ∈ P) :
    C.card ≤ mirskyLevel P x := by
  rw [mirskyLevel, dif_pos hx]
  apply Finset.le_max'
  rw [Finset.mem_image]
  exact ⟨C, by rw [chainsEnding, Finset.mem_filter]; exact ⟨Finset.mem_powerset.mpr hsub, hch, hxC, hle⟩, rfl⟩
theorem mirskyLevel_strict {α : Type*} [Preorder α] [DecidableEq α] [DecidableLE α] {P : Finset α} {x y : α}
    (hanti : ∀ a b : α, a ≤ b → b ≤ a → a = b)
    (hx : x ∈ P) (hy : y ∈ P) (hxy : y ≤ x) (hne : y ≠ x) :
    mirskyLevel P y < mirskyLevel P x := by
  obtain ⟨C, hsub, hch, hyC, hleC, hcard⟩ := mirskyLevel_spec hy
  have hxnot : x ∉ C := by
    intro hxC
    exact hne (hanti y x hxy (hleC x hxC))
  have hsub' : insert x C ⊆ P := Finset.insert_subset hx hsub
  have hch' : ChainOf (insert x C) := by
    intro a ha b hb hab
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | haC
    · rcases hb with rfl | hbC
      · exact absurd rfl hab
      · exact Or.inr (le_trans (hleC b hbC) hxy)
    · rcases hb with rfl | hbC
      · exact Or.inl (le_trans (hleC a haC) hxy)
      · exact hch a haC b hbC hab
  have hxC' : x ∈ insert x C := Finset.mem_insert_self x C
  have hle' : ∀ z ∈ insert x C, z ≤ x := by
    intro z hz
    rw [Finset.mem_insert] at hz
    rcases hz with rfl | hzC
    · exact le_rfl
    · exact le_trans (hleC z hzC) hxy
  have hle := card_le_mirskyLevel hsub' hch' hxC' hle' hx
  rw [Finset.card_insert_of_notMem hxnot, hcard] at hle
  omega
theorem mirsky_aux {α : Type*} [Preorder α] [DecidableEq α] [DecidableLE α]
    (hanti : ∀ a b : α, a ≤ b → b ≤ a → a = b) (P : Finset α) (r : ℕ) (hr : 0 < r) :
    (∃ C ⊆ P, ChainOf C ∧ r ≤ C.card) ∨ (∃ A ⊆ P, AntichainOf A ∧ P.card ≤ A.card * r) := by
  by_cases hchain : ∃ C ⊆ P, ChainOf C ∧ r ≤ C.card
  · exact Or.inl hchain
  · right
    push_neg at hchain
    have hlevel_lt : ∀ x ∈ P, mirskyLevel P x < r := by
      intro x hx
      obtain ⟨C, hsub, hch, hxC, hle, hcard⟩ := mirskyLevel_spec hx
      rw [← hcard]
      exact hchain C hsub hch
    set A : ℕ → Finset α := fun c => P.filter (fun x => mirskyLevel P x = c)
    have hAanti : ∀ c, AntichainOf (A c) := by
      intro c x hx y hy hxy
      simp only [A, Finset.mem_filter] at hx hy
      constructor
      · intro hle
        have hlt := mirskyLevel_strict hanti hy.1 hx.1 hle hxy
        rw [hx.2, hy.2] at hlt
        exact lt_irrefl _ hlt
      · intro hle
        have hlt := mirskyLevel_strict hanti hx.1 hy.1 hle (fun h => hxy h.symm)
        rw [hx.2, hy.2] at hlt
        exact lt_irrefl _ hlt
    have hdisj : (↑(Finset.range r) : Set ℕ).PairwiseDisjoint A := by
      intro c _ c' _ hcc'
      show Disjoint (A c) (A c')
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [A, Finset.mem_filter] at hx hx'
      exact hcc' (hx.2.symm.trans hx'.2)
    have hunion : (Finset.range r).biUnion A = P := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_range, A, Finset.mem_filter]
      constructor
      · rintro ⟨c, -, hxP, -⟩
        exact hxP
      · intro hxP
        exact ⟨mirskyLevel P x, hlevel_lt x hxP, hxP, rfl⟩
    have hcard : P.card = ∑ c ∈ Finset.range r, (A c).card := by
      rw [← hunion, Finset.card_biUnion hdisj]
    by_contra hcon
    push_neg at hcon
    have hlt : ∀ c ∈ Finset.range r, (A c).card * r < P.card := by
      intro c hc
      have := hcon (A c) (Finset.filter_subset _ _) (hAanti c)
      exact this
    have hsumlt : (∑ c ∈ Finset.range r, (A c).card * r) < ∑ _c ∈ Finset.range r, P.card := by
      apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega : r ≠ 0))
      intro c hc
      exact hlt c hc
    rw [← Finset.sum_mul, ← hcard, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsumlt
    have hcomm : P.card * r = r * P.card := Nat.mul_comm _ _
    omega

def claim_5 : Prop :=
  ∀ {α : Type*} [Preorder α] [DecidableEq α] [DecidableLE α],
    (∀ a b : α, a ≤ b → b ≤ a → a = b) → ∀ (P : Finset α) (r : ℕ), 0 < r →
    (∃ C ⊆ P, ChainOf C ∧ r ≤ C.card) ∨ (∃ A ⊆ P, AntichainOf A ∧ P.card ≤ A.card * r)
theorem prove_claim_5 : claim_5 := by
  intro α _ _ _ hanti P r hr
  exact mirsky_aux hanti P r hr
theorem choose_le_two_pow_aux (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · have hsum : (∑ i ∈ Finset.range (n + 1), n.choose i) = 2 ^ n := Nat.sum_range_choose n
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  · have hlt : n < k := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    exact Nat.zero_le _
def claim_6 : Prop :=
  ∀ n k : ℕ, n.choose k ≤ 2 ^ n
theorem prove_claim_6 : claim_6 := choose_le_two_pow_aux
def claim_7 : Prop :=
  ∀ n i K : ℕ, i * K ≤ n + K →
    (i * K + (n + K - i * K) - 4).choose (i * K - 2) + 1 = (n + K - 4).choose (i * K - 2) + 1
theorem prove_claim_7 : claim_7 := by
  intro n i K hle
  have hsum : i * K + (n + K - i * K) - 4 = n + K - 4 := by omega
  rw [hsum]
def claim_8 : Prop :=
  ∀ {α : Type*} [DecidableEq α] (s : Finset (Finset α)) (m : ℕ),
    ((s : Set (Finset α))).PairwiseDisjoint id → (∀ t ∈ s, m ≤ t.card) → s.card * m ≤ (s.biUnion id).card
theorem prove_claim_8 : claim_8 := by
  intro α _ s m hdisj hm
  rw [Finset.card_biUnion hdisj]
  have hsum : (∑ t ∈ s, m) ≤ ∑ t ∈ s, t.card := Finset.sum_le_sum hm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  exact hsum
def claim_9 : Prop :=
  ∀ n : ℕ, n ≤ ⌈(n : ℝ) ^ ((1 : ℝ) / 3) / 2⌉₊ * ⌈2 * (n : ℝ) ^ ((2 : ℝ) / 3)⌉₊
theorem prove_claim_9 : claim_9 := by
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have h1 : (n : ℝ) ^ ((1 : ℝ) / 3) / 2 ≤ (⌈(n : ℝ) ^ ((1 : ℝ) / 3) / 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : 2 * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (⌈2 * (n : ℝ) ^ ((2 : ℝ) / 3)⌉₊ : ℝ) := Nat.le_ceil _
    have h4 : (n : ℝ) ^ ((1 : ℝ) / 3) / 2 * (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) = n := by
      have e1 : (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) := by
        rw [← Real.rpow_add hnR]
        norm_num
      calc (n : ℝ) ^ ((1 : ℝ) / 3) / 2 * (2 * (n : ℝ) ^ ((2 : ℝ) / 3))
          = (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := by ring
        _ = n := e1
    have hreal : (n : ℝ) ≤ ((⌈(n : ℝ) ^ ((1 : ℝ) / 3) / 2⌉₊ * ⌈2 * (n : ℝ) ^ ((2 : ℝ) / 3)⌉₊ : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      calc (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 3) / 2 * (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) := h4.symm
        _ ≤ (⌈(n : ℝ) ^ ((1 : ℝ) / 3) / 2⌉₊ : ℝ) * (⌈2 * (n : ℝ) ^ ((2 : ℝ) / 3)⌉₊ : ℝ) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
    exact_mod_cast hreal
def claim_10 : Prop :=
  ∀ n : ℕ, n ≤ ⌈(n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ * ⌈(n : ℝ) ^ ((2 : ℝ) / 3)⌉₊
theorem prove_claim_10 : claim_10 := by
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have h1 : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (⌈(n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (⌈(n : ℝ) ^ ((2 : ℝ) / 3)⌉₊ : ℝ) := Nat.le_ceil _
    have h4 : (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) = n := by
      rw [← Real.rpow_add hnR]
      norm_num
    have hreal : (n : ℝ) ≤ ((⌈(n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ * ⌈(n : ℝ) ^ ((2 : ℝ) / 3)⌉₊ : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      calc (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := h4.symm
        _ ≤ (⌈(n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ : ℝ) * (⌈(n : ℝ) ^ ((2 : ℝ) / 3)⌉₊ : ℝ) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
    exact_mod_cast hreal
def claim_11 : Prop :=
  ∀ n N M : ℕ, ESProp n N → N ≤ M → ESProp n M
theorem prove_claim_11 : claim_11 := by
  intro n N M hN hNM P hP hcard
  have hgenT : ∀ T ⊆ P, GenPos T := by
    intro T hT a ha b hb c hc hab hbc hac
    exact hP a (hT ha) b (hT hb) c (hT hc) hab hbc hac
  obtain ⟨T, hTsub, hTcard⟩ := (show ∃ T ⊆ P, T.card = N from P.exists_subset_card_eq (by omega))
  obtain ⟨S, hST, hScard, hSconv⟩ := hN T (hgenT T hTsub) hTcard
  exact ⟨S, Finset.Subset.trans hST hTsub, hScard, hSconv⟩
def claim_12 : Prop :=
  ∀ n : ℕ, ⌈(n : ℝ) ^ ((2 : ℝ) / 3)⌉₊ ≤ n
theorem prove_claim_12 : claim_12 := by
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    apply Nat.ceil_le.mpr
    calc (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
theorem card_vertical_pair : ({(0, 0), (0, 1)} : Finset (ℝ × ℝ)).card = 2 := by
  rw [Finset.card_pair]
  norm_num
theorem genPos_vertical_pair : GenPos ({(0, 0), (0, 1)} : Finset (ℝ × ℝ)) := by
  intro a ha b hb c hc hab hbc hac
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp_all
theorem not_isCup_vertical_pair : ¬ IsCup ({(0, 0), (0, 1)} : Finset (ℝ × ℝ)) := by
  intro h
  obtain ⟨m, hm⟩ := h.2 (0, 1) (by simp)
  have h00 := hm (0, 0) (by simp)
  norm_num at h00
theorem not_isCap_vertical_pair : ¬ IsCap ({(0, 0), (0, 1)} : Finset (ℝ × ℝ)) := by
  intro h
  obtain ⟨m, hm⟩ := h.2 (0, 0) (by simp)
  have h01 := hm (0, 1) (by simp)
  norm_num at h01
theorem not_cupCapProp_two_two_two : ¬ CupCapProp 2 2 2 := by
  intro h
  have hP := h _ genPos_vertical_pair card_vertical_pair
  rcases hP with ⟨X, hXsub, hXcard, hXcup⟩ | ⟨X, hXsub, hXcard, hXcap⟩
  · have hXeq : X = ({(0, 0), (0, 1)} : Finset (ℝ × ℝ)) := by
      apply Finset.eq_of_subset_of_card_le hXsub
      rw [card_vertical_pair, hXcard]
    rw [hXeq] at hXcup
    exact not_isCup_vertical_pair hXcup
  · have hXeq : X = ({(0, 0), (0, 1)} : Finset (ℝ × ℝ)) := by
      apply Finset.eq_of_subset_of_card_le hXsub
      rw [card_vertical_pair, hXcard]
    rw [hXeq] at hXcap
    exact not_isCap_vertical_pair hXcap
theorem fVal_two_two_ne_two : fVal 2 2 ≠ 2 := by
  intro hf
  by_cases hne : ({N | CupCapProp 2 2 N} : Set ℕ).Nonempty
  · have hmem := Nat.sInf_mem hne
    have hf2 : sInf {N | CupCapProp 2 2 N} = 2 := hf
    rw [hf2] at hmem
    exact not_cupCapProp_two_two_two hmem
  · have hempty : ({N | CupCapProp 2 2 N} : Set ℕ) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hf2 : sInf {N | CupCapProp 2 2 N} = 2 := hf
    rw [hempty] at hf2
    simp at hf2
theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  have h22 := h 2 2 (by norm_num) (by norm_num)
  apply fVal_two_two_ne_two
  simpa using h22
theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  have h22 := (h 2 2 (by norm_num) (by norm_num)).2
  apply fVal_two_two_ne_two
  simpa using h22

end Audit.A3319
