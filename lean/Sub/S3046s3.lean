import Mathlib
import Audit.A3046
import Audit.A3046s3

set_option autoImplicit false

namespace Sub.S3046s3

theorem solution : Audit.A3046.claim_3 ↔ Audit.A3046s3.claim_1 := by
  constructor
  · intro _hclaim3 V _ _ G m hcolor
    classical
    obtain ⟨c, hc⟩ := hcolor
    let M : Fin m → SimpleGraph V := fun i =>
      { Adj := fun u v => G.Adj u v ∧ ∃ h : s(u, v) ∈ G.edgeSet, c ⟨s(u, v), h⟩ = i
        symm := ⟨fun u v h => by
          obtain ⟨hadj, hmem, hcol⟩ := h
          have hmem' : s(v, u) ∈ G.edgeSet := by
            rwa [Sym2.eq_swap]
          refine ⟨(G.adj_comm u v).mp hadj, hmem', ?_⟩
          have hsub : (⟨s(v, u), hmem'⟩ : {e : Sym2 V // e ∈ G.edgeSet}) =
              ⟨s(u, v), hmem⟩ := Subtype.ext Sym2.eq_swap
          rw [hsub]
          exact hcol⟩
        loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
    have hMadj : ∀ (i : Fin m) (u v : V),
        (M i).Adj u v ↔ G.Adj u v ∧ ∃ h : s(u, v) ∈ G.edgeSet, c ⟨s(u, v), h⟩ = i :=
      fun i u v => Iff.rfl
    have hdec : Audit.A3046.IsGraphDecomp G M := by
      refine ⟨fun i u v h => (hMadj i u v).mp h |>.1, fun u v => ?_, fun i j u v hi hj => ?_⟩
      · constructor
        · intro h
          have hmem : s(u, v) ∈ G.edgeSet := by simpa using h
          exact ⟨c ⟨s(u, v), hmem⟩, (hMadj _ u v).mpr ⟨h, hmem, rfl⟩⟩
        · rintro ⟨i, hi⟩
          exact ((hMadj i u v).mp hi).1
      · obtain ⟨-, hmem1, hcol1⟩ := (hMadj i u v).mp hi
        obtain ⟨-, hmem2, hcol2⟩ := (hMadj j u v).mp hj
        have hsub : (⟨s(u, v), hmem1⟩ : {e : Sym2 V // e ∈ G.edgeSet}) =
            ⟨s(u, v), hmem2⟩ := Subtype.ext rfl
        rw [hsub] at hcol1
        rw [← hcol1, hcol2]
    have hmat : ∀ i, Audit.A3046.IsMatching (M i) := by
      intro i u v w h1 h2
      obtain ⟨-, hmem1, hcol1⟩ := (hMadj i u v).mp h1
      obtain ⟨-, hmem2, hcol2⟩ := (hMadj i u w).mp h2
      by_contra hne
      have hedge : s(u, v) ≠ s(u, w) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨-, h4⟩ | ⟨-, h4⟩
        · exact hne h4
        · have huv : G.Adj u v := ((hMadj i u v).mp h1).1
          exact G.ne_of_adj huv h4.symm
      have hshare : Audit.A3046s3.sharesVertex s(u, v) s(u, w) :=
        ⟨u, ⟨u, v, rfl, Or.inl rfl⟩, ⟨u, w, rfl, Or.inl rfl⟩⟩
      have hnecol := hc ⟨s(u, v), hmem1⟩ ⟨s(u, w), hmem2⟩ hshare hedge
      exact hnecol (by rw [hcol1, hcol2])
    haveI : DecidableRel G.Adj := Classical.decRel _
    obtain ⟨M', _hinst, hdec', hmat', hbal'⟩ :=
      Audit.A3046.prove_claim_3 V G m ⟨M, hdec, hmat⟩
    refine ⟨fun i => (M' i).edgeFinset, fun i e he => ?_, fun i => ?_, fun e he => ?_, fun i j e hi hj => ?_, fun i j => hbal' i j⟩
    · induction e using Sym2.ind with
      | _ a b =>
        have hadj : (M' i).Adj a b := by simpa using he
        have hmem : s(a, b) ∈ G.edgeSet := by simpa using hdec'.1 i hadj
        exact hmem
    · intro e he f hf hne hshare
      obtain ⟨v, ⟨a, b, rfl, hva⟩, ⟨c₀, d, rfl, hvc⟩⟩ := hshare
      have hab : (M' i).Adj a b := by simpa using he
      have hcd : (M' i).Adj c₀ d := by simpa using hf
      rcases hva with rfl | rfl <;> rcases hvc with rfl | rfl
      · apply hne
        rw [hmat' i _ _ _ hab hcd]
      · apply hne
        have h := hmat' i _ _ _ hab (((M' i).adj_comm _ _).mp hcd)
        rw [h]
        exact Sym2.eq_swap
      · apply hne
        have h := hmat' i _ _ _ (((M' i).adj_comm _ _).mp hab) hcd
        rw [h]
        exact Sym2.eq_swap
      · apply hne
        have h := hmat' i _ _ _ (((M' i).adj_comm _ _).mp hab) (((M' i).adj_comm _ _).mp hcd)
        rw [h]
    · induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := by simpa using he
        obtain ⟨i, hi⟩ := (hdec'.2.1 a b).mp hadj
        exact ⟨i, by simpa using hi⟩
    · induction e using Sym2.ind with
      | _ a b =>
        have hi' : (M' i).Adj a b := by simpa using hi
        have hj' : (M' j).Adj a b := by simpa using hj
        exact hdec'.2.2 i j a b hi' hj'
  · intro _hclaim1
    exact Audit.A3046.prove_claim_3

end Sub.S3046s3
