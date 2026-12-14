import Mathlib
import Audit.A3526
import Audit.A3526s28

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3526s28

theorem solution : Audit.A3526.claim_28 ↔ Audit.A3526s28.claim_1 := by
  have key : ∀ n k s i : ℕ,
      (Audit.A3526.extremalFam n k s i).card =
        (Audit.A3526s28.familyA n k s i).card := by
    intro n k s i
    have hinjF : Function.Injective (fun x : Fin n => x.val + 1) := by
      intro a b hab
      apply Fin.ext
      show a.val = b.val
      have h : a.val + 1 = b.val + 1 := hab
      omega
    have h_inter : ∀ (B : Finset (Fin n)) (m : ℕ),
        (B.image (fun x : Fin n => x.val + 1)) ∩ Finset.Icc 1 m =
          ((B ∩ Audit.A3526s28.initialSegment n m).image
            (fun x : Fin n => x.val + 1)) := by
      intro B m
      ext y
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_Icc,
        Audit.A3526s28.initialSegment, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, -, hm⟩
        exact ⟨x, ⟨hx, by omega⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxm⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, by omega, by omega⟩
    have h_toB : ∀ B : Finset (Fin n),
        (Finset.univ.filter (fun x : Fin n => x.val + 1 ∈
          B.image (fun x : Fin n => x.val + 1))) = B := by
      intro B
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨y, hy, hyx⟩
        have hxy : y = x := by
          apply Fin.ext
          show y.val = x.val
          have h : y.val + 1 = x.val + 1 := hyx
          omega
        subst hxy
        exact hy
      · intro hx
        exact ⟨x, hx, rfl⟩
    have h_toN : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n →
        ((Finset.univ.filter (fun x : Fin n => x.val + 1 ∈ A)).image
          (fun x : Fin n => x.val + 1)) = A := by
      intro A hsub
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        have hyI := hsub hy
        simp only [Finset.mem_Icc] at hyI
        obtain ⟨hy1, hyn⟩ := hyI
        refine ⟨⟨y - 1, by omega⟩, ?_, ?_⟩
        · have e : y - 1 + 1 = y := by omega
          show y - 1 + 1 ∈ A
          rw [e]
          exact hy
        · show y - 1 + 1 = y
          omega
    refine Eq.symm (Finset.card_bij
      (fun B _ => B.image (fun x : Fin n => x.val + 1)) ?_ ?_ ?_)
    · intro B hB
      simp only [Audit.A3526s28.familyA, Finset.mem_filter, Finset.mem_univ,
        true_and] at hB
      obtain ⟨hcard, hinter⟩ := hB
      simp only [Audit.A3526.extremalFam, Audit.A3526.kSubsets, Finset.mem_filter,
        Finset.mem_powersetCard]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        simp only [Finset.mem_Icc]
        have hxlt := x.isLt
        constructor <;> omega
      · rw [Finset.card_image_of_injective _ hinjF]
        exact hcard
      · rw [h_inter B (i * (s + 1) - 1), Finset.card_image_of_injective _ hinjF]
        exact hinter
    · intro B1 _ B2 _ heq
      have heq2 : (Finset.univ.filter (fun x : Fin n => x.val + 1 ∈
            B1.image (fun x : Fin n => x.val + 1))) =
          (Finset.univ.filter (fun x : Fin n => x.val + 1 ∈
            B2.image (fun x : Fin n => x.val + 1))) :=
        congrArg (fun S : Finset ℕ =>
          Finset.univ.filter (fun x : Fin n => x.val + 1 ∈ S)) heq
      rw [h_toB B1, h_toB B2] at heq2
      exact heq2
    · intro A hA
      simp only [Audit.A3526.extremalFam, Audit.A3526.kSubsets, Finset.mem_filter,
        Finset.mem_powersetCard] at hA
      obtain ⟨⟨hsub, hcard⟩, hinter⟩ := hA
      refine ⟨Finset.univ.filter (fun x : Fin n => x.val + 1 ∈ A), ?_, ?_⟩
      · simp only [Audit.A3526s28.familyA, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · have hc := Finset.card_image_of_injective
            (Finset.univ.filter (fun x : Fin n => x.val + 1 ∈ A)) hinjF
          rw [h_toN A hsub] at hc
          rw [← hc]
          exact hcard
        · have e : ((Finset.univ.filter (fun x : Fin n => x.val + 1 ∈ A) ∩
              Audit.A3526s28.initialSegment n (i * (s + 1) - 1)).image
              (fun x : Fin n => x.val + 1)) =
              A ∩ Finset.Icc 1 (i * (s + 1) - 1) := by
            rw [← h_inter, h_toN A hsub]
          have hc := congrArg Finset.card e
          rw [Finset.card_image_of_injective _ hinjF] at hc
          rw [hc]
          exact hinter
      · exact h_toN A hsub
  constructor
  · intro h n k s _hn hk hs hnk
    have h1 := h n k s hk hs hnk
    rw [h1, key n k s k]
  · intro h n k s hk hs hnk
    have hn : 1 ≤ n := by
      have hpos : 0 < k * (s + 1) := Nat.mul_pos hk (Nat.succ_pos s)
      omega
    have h1 := h n k s hn hk hs hnk
    rw [h1, ← key n k s k]

end Sub.S3526s28
