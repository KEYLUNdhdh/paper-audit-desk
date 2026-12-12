import Mathlib
import Audit.A2676
import Audit.A2676s6

set_option autoImplicit false

namespace Sub.S2676s6

open Classical

theorem solution : Audit.A2676.claim_6 ↔ Audit.A2676s6.claim_1 := by
  have hdeg_iff : ∀ (n d : ℕ) (G : SimpleGraph (Fin n)),
      Audit.A2676.isDegenerate G d ↔ Audit.A2676s6.IsDegenerate G d := by
    intro n d G
    rw [Audit.A2676.isDegenerate_iff_finset]
    unfold Audit.A2676s6.IsDegenerate
    have hset : ∀ (S : Finset (Fin n)) (v : Fin n),
        (G.neighborSet v ∩ (S : Set (Fin n))) =
          ((S.filter (G.Adj v) : Finset (Fin n)) : Set (Fin n)) := by
      intro S v
      ext w
      simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.coe_filter, Set.mem_setOf_eq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1⟩
    constructor
    · intro h S hS
      obtain ⟨v, hv, hcard⟩ := h S hS
      refine ⟨v, hv, ?_⟩
      rw [hset S v, Set.ncard_coe_finset]
      exact hcard
    · intro h S hS
      obtain ⟨v, hv, hcard⟩ := h S hS
      refine ⟨v, hv, ?_⟩
      rw [hset S v, Set.ncard_coe_finset] at hcard
      exact hcard
  have hhas_iff : ∀ (n d : ℕ) (G : SimpleGraph (Fin n)),
      Audit.A2676.hasDegeneracy G d ↔ Audit.A2676s6.HasDegeneracy G d := by
    intro n d G
    unfold Audit.A2676.hasDegeneracy Audit.A2676s6.HasDegeneracy
    constructor
    · intro h
      refine ⟨(hdeg_iff n d G).mp h.1, ?_⟩
      intro d' hd'
      by_contra hcon
      push_neg at hcon
      exact h.2 d' hcon ((hdeg_iff n d' G).mpr hd')
    · intro h
      refine ⟨(hdeg_iff n d G).mpr h.1, ?_⟩
      intro d' hd' hdeg'
      have hle := h.2 d' ((hdeg_iff n d' G).mp hdeg')
      omega
  have hmax_iff : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (s : Finset (Fin n)),
      Audit.A2676.IsMaxClique G (s : Set (Fin n)) ↔
        Audit.A2676s6.IsMaximalClique G s := by
    intro n G s
    unfold Audit.A2676.IsMaxClique Audit.A2676s6.IsMaximalClique
    constructor
    · intro h
      refine ⟨h.1, ?_⟩
      intro t ht hsub
      have hsubset : (s : Set (Fin n)) ⊆ (t : Set (Fin n)) := by
        intro x hx
        exact Finset.mem_coe.mpr (hsub (Finset.mem_coe.mp hx))
      have hts := h.2 ht hsubset
      intro x hx
      exact Finset.mem_coe.mp (hts (Finset.mem_coe.mpr hx))
    · intro h
      refine ⟨h.1, ?_⟩
      intro T hT hsub
      have hsubfin : s ⊆ T.toFinset := by
        intro x hx
        rw [Set.mem_toFinset]
        exact hsub (Finset.mem_coe.mpr hx)
      have htcl : G.IsClique ((T.toFinset : Finset (Fin n)) : Set (Fin n)) := by
        rw [Set.coe_toFinset]
        exact hT
      have hts := h.2 T.toFinset htcl hsubfin
      intro x hx
      have hxfin : x ∈ T.toFinset := Set.mem_toFinset.mpr hx
      exact Finset.mem_coe.mpr (hts hxfin)
  have hnum_eq : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      Audit.A2676.numMaxCliques G = Audit.A2676s6.numMaximalCliques G := by
    intro n G
    unfold Audit.A2676.numMaxCliques Audit.A2676s6.numMaximalCliques
    exact Nat.card_congr ({
      toFun := fun C => ⟨C.1.toFinset, (hmax_iff n G C.1.toFinset).mp (by
        rw [Set.coe_toFinset]
        exact C.2)⟩
      invFun := fun s => ⟨(s.1 : Set (Fin n)), (hmax_iff n G s.1).mpr s.2⟩
      left_inv := fun C => by
        apply Subtype.ext
        ext w
        simp [Set.mem_toFinset]
      right_inv := fun s => by
        apply Subtype.ext
        ext x
        simp [Set.mem_toFinset] } :
      ↥{C : Set (Fin n) | Audit.A2676.IsMaxClique G C} ≃
        {s : Finset (Fin n) // Audit.A2676s6.IsMaximalClique G s})
  constructor
  · intro h d n hd hn
    obtain ⟨hupper, hex⟩ := h n d hd hn
    refine ⟨?_, ?_⟩
    · intro G hG
      have hA := hupper G ((hhas_iff n d G).mpr hG)
      rwa [hnum_eq n G] at hA
    · obtain ⟨G, hdegG, hnumG⟩ := hex
      refine ⟨G, (hhas_iff n d G).mp hdegG, ?_⟩
      rwa [hnum_eq n G] at hnumG
  · intro h n d hd hn
    obtain ⟨hupper, hex⟩ := h d n hd hn
    refine ⟨?_, ?_⟩
    · intro G hG
      have hB := hupper G ((hhas_iff n d G).mp hG)
      rwa [← hnum_eq n G] at hB
    · obtain ⟨G, hdegG, hnumG⟩ := hex
      refine ⟨G, (hhas_iff n d G).mpr hdegG, ?_⟩
      rwa [← hnum_eq n G] at hnumG

end Sub.S2676s6
