import Mathlib
import Audit.A3319
import Audit.A3319s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3319s11

theorem solution : Audit.A3319.claim_11 ↔ Audit.A3319s11.claim_1 := by
  have hsub : ∀ (s : Finset (ℝ × ℝ)) (k : ℕ), k ≤ s.card → ∃ t ⊆ s, t.card = k := by
    intro s k hk
    have hpos : 0 < (s.powersetCard k).card := by
      rw [Finset.card_powersetCard]
      exact Nat.choose_pos hk
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_powersetCard] at ht
    exact ⟨t, ht.1, ht.2⟩
  constructor
  · intro _h11 n N M _hn _hN hNM hC pts hpts
    have hinj : Function.Injective (fun k : ℕ => ((k : ℝ), (0 : ℝ))) := by
      intro a b h
      have h1 : (a : ℝ) = (b : ℝ) := congrArg Prod.fst h
      exact Nat.cast_inj.mp h1
    have hpts0 : ((Finset.range N).image (fun k : ℕ => ((k : ℝ), (0 : ℝ)))).card = N := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    obtain ⟨C0, hC0sub, hC0card⟩ := hC ((Finset.range N).image (fun k : ℕ => ((k : ℝ), (0 : ℝ)))) hpts0
    have hnN : n ≤ N := by
      have hle : C0.card ≤ ((Finset.range N).image (fun k : ℕ => ((k : ℝ), (0 : ℝ)))).card :=
        Finset.card_le_card hC0sub
      rw [hpts0, hC0card] at hle
      exact hle
    have hnM : n ≤ M := le_trans hnN hNM
    obtain ⟨S, hSsub, hScard⟩ := hsub pts n (by rw [hpts]; exact hnM)
    exact ⟨S, hSsub, hScard⟩
  · intro _h1 n N M hES hNM P hGen hCard
    obtain ⟨P', hP'sub, hP'card⟩ := hsub P N (by rw [hCard]; exact hNM)
    have hGen' : Audit.A3319.GenPos P' := by
      intro a ha b hb c hc hab hbc hac
      exact hGen a (hP'sub ha) b (hP'sub hb) c (hP'sub hc) hab hbc hac
    obtain ⟨S, hSsub, hScard, hConv⟩ := hES P' hGen' hP'card
    exact ⟨S, Finset.Subset.trans hSsub hP'sub, hScard, hConv⟩

end Sub.S3319s11
