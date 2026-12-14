import Audit.A3382

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3518

open Audit.A3382

theorem solution : Audit.A3382.claim_17 := by
  intro γ n1 n2 side adj hsymm hhet s s' hs P C X up rank hdPC hdPX hdCX hupP hPbip hmax hgt hs'eq hinj hrankbound
  have hdecomp : AntiSet side adj (P ∪ C) up =
      AntiSet side adj P up ∪ AntiSet side adj C up := by
    ext y
    simp only [AntiSet, Finset.mem_filter, Finset.mem_union, or_and_right]
  have hdisjAC : Disjoint (AntiSet side adj P up) (AntiSet side adj C up) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have hyP : y ∈ P := (Finset.mem_filter.mp hy1).1
    have hyC : y ∈ C := (Finset.mem_filter.mp hy2).1
    have hyPC : y ∈ P ∩ C := Finset.mem_inter.mpr ⟨hyP, hyC⟩
    rw [hdPC] at hyPC
    simp at hyPC
  have hcarddecomp : (AntiSet side adj (P ∪ C) up).card =
      (AntiSet side adj P up).card + (AntiSet side adj C up).card := by
    rw [hdecomp, Finset.card_union_of_disjoint hdisjAC]
  have hAgt : s' < (AntiSet side adj C up).card := by omega
  refine ⟨⟨hAgt, hcarddecomp⟩, ?_⟩
  intro B hPB hBsub hBbip
  have hupB : up ∈ B := hPB hupP
  have hdisjAB : Disjoint (AntiSet side adj P up) (AntiSet side adj C up ∩ B) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have hyP : y ∈ P := (Finset.mem_filter.mp hy1).1
    have hyC : y ∈ C := (Finset.mem_filter.mp (Finset.mem_inter.mp hy2).1).1
    have hyPC : y ∈ P ∩ C := Finset.mem_inter.mpr ⟨hyP, hyC⟩
    rw [hdPC] at hyPC
    simp at hyPC
  have hsubunion : AntiSet side adj P up ∪ (AntiSet side adj C up ∩ B) ⊆
      AntiSet side adj B up := by
    intro y hy
    rw [Finset.mem_union] at hy
    rcases hy with hy | hy
    · have h1 := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hPB h1.1, h1.2⟩
    · have h1 := Finset.mem_filter.mp (Finset.mem_inter.mp hy).1
      exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hy).2, h1.2⟩
  have hcap : ((AntiSet side adj C up) ∩ B).card ≤ s' := by
    have h1 := Finset.card_le_card hsubunion
    rw [Finset.card_union_of_disjoint hdisjAB] at h1
    have h2 := hBbip up hupB
    omega
  refine ⟨hcap, ?_⟩
  classical
  have hsurj : ∀ i : ℕ, i < (AntiSet side adj C up).card →
      ∃ y ∈ AntiSet side adj C up, rank y = i := by
    intro i hi
    have himage : (AntiSet side adj C up).image rank =
        Finset.range (AntiSet side adj C up).card := by
      apply Finset.eq_of_subset_of_card_le
      · intro j hj
        rw [Finset.mem_image] at hj
        obtain ⟨y, hy, rfl⟩ := hj
        exact Finset.mem_range.mpr (hrankbound y hy)
      · have hcardimg : ((AntiSet side adj C up).image rank).card =
            (AntiSet side adj C up).card :=
          Finset.card_image_of_injOn (by
            intro a ha b hb hab
            exact hinj a ha b hb hab)
        rw [Finset.card_range, hcardimg]
    have hi2 : i ∈ Finset.range (AntiSet side adj C up).card :=
      Finset.mem_range.mpr hi
    rw [←himage] at hi2
    rw [Finset.mem_image] at hi2
    exact hi2
  by_cases hmiss : ∃ y ∈ AntiSet side adj C up, y ∉ B ∧ rank y < s'
  · obtain ⟨y1, hy1A, hy1B, hy1rank⟩ := hmiss
    have hex : ∃ i : ℕ, ∃ y ∈ AntiSet side adj C up,
        y ∉ B ∧ rank y = i ∧ i < s' :=
      ⟨rank y1, y1, hy1A, hy1B, rfl, hy1rank⟩
    have hspec := Nat.find_spec hex
    obtain ⟨y0, hy0A, hy0B, hy0rank, hi0lt⟩ := hspec
    have hmin : ∀ y ∈ AntiSet side adj C up, y ∉ B → rank y < s' →
        Nat.find hex ≤ rank y := by
      intro y hyA hyB hyrank
      exact Nat.find_min' hex ⟨y, hyA, hyB, rfl, hyrank⟩
    have halllt : ∀ y ∈ AntiSet side adj C up, rank y < Nat.find hex → y ∈ B := by
      intro y hyA hr
      by_contra hyB
      have hle := hmin y hyA hyB (lt_trans hr hi0lt)
      omega
    have hmissEq : ∀ y ∈ AntiSet side adj C up, rank y = Nat.find hex → y ∉ B := by
      intro y hyA hr
      have hyy0 : y = y0 := hinj y hyA y0 hy0A (by rw [hr, hy0rank])
      rw [hyy0]
      exact hy0B
    refine ⟨Nat.find hex, ⟨le_of_lt hi0lt, halllt,
      fun _ y hyA hr => hmissEq y hyA hr,
      fun hi _ _ _ => False.elim (by omega)⟩, ?_⟩
    intro j hj
    obtain ⟨hjle, hjlt, hjmiss, hjtail⟩ := hj
    rcases lt_trichotomy j (Nat.find hex) with hlt | heq | hgt
    · obtain ⟨y, hyA, hyrank⟩ := hsurj j (by omega)
      have hyB : y ∈ B := halllt y hyA (by rw [hyrank]; exact hlt)
      have hynot : y ∉ B := hjmiss (by omega) y hyA hyrank
      exact absurd hyB hynot
    · exact heq
    · have hy0B' : y0 ∈ B := hjlt y0 hy0A (by rw [hy0rank]; exact hgt)
      exact (hy0B hy0B').elim
  · have halllt : ∀ y ∈ AntiSet side adj C up, rank y < s' → y ∈ B := by
      intro y hyA hr
      by_contra hyB
      exact hmiss ⟨y, hyA, hyB, hr⟩
    have htail : ∀ y ∈ AntiSet side adj C up, s' ≤ rank y → y ∉ B := by
      intro y hyA hrankge hyB
      have hsubrange : Finset.range s' ⊆
          ((AntiSet side adj C up) ∩ B).image rank := by
        intro i hi
        rw [Finset.mem_range] at hi
        obtain ⟨z, hzA, hzrank⟩ := hsurj i (lt_trans hi hAgt)
        rw [Finset.mem_image]
        refine ⟨z, Finset.mem_inter.mpr ⟨hzA, ?_⟩, hzrank⟩
        exact halllt z hzA (by rw [hzrank]; exact hi)
      have hyAB : y ∈ (AntiSet side adj C up) ∩ B :=
        Finset.mem_inter.mpr ⟨hyA, hyB⟩
      have hsub2 : insert (rank y) (Finset.range s') ⊆
          ((AntiSet side adj C up) ∩ B).image rank := by
        intro t ht
        rw [Finset.mem_insert] at ht
        rcases ht with rfl | ht
        · exact Finset.mem_image.mpr ⟨y, hyAB, rfl⟩
        · exact hsubrange ht
      have hnotmem : rank y ∉ Finset.range s' := by
        simp only [Finset.mem_range]
        omega
      have hcard2 := Finset.card_le_card hsub2
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_range] at hcard2
      have hcardimage := Finset.card_image_le (s := (AntiSet side adj C up) ∩ B) (f := rank)
      omega
    refine ⟨s', ⟨le_rfl, halllt, fun hlt => False.elim (by omega), fun _ => htail⟩, ?_⟩
    intro j hj
    obtain ⟨hjle, hjlt, hjmiss, hjtail⟩ := hj
    rcases lt_trichotomy j s' with hlt | heq | hgt
    · obtain ⟨y, hyA, hyrank⟩ := hsurj j (lt_trans hlt hAgt)
      have hyB : y ∈ B := halllt y hyA (by rw [hyrank]; exact hlt)
      have hynot : y ∉ B := hjmiss hlt y hyA hyrank
      exact absurd hyB hynot
    · exact heq
    · omega

end Sub.S3518
