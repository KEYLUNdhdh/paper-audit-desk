import Mathlib
import Audit.A3749

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3883

open Audit.A3749

theorem prove_claim_2 : Audit.A3749.claim_2 := by
  intro C hCpos
  refine ⟨C + 1, by linarith, ?_⟩
  intro q _ K hK1 A B hAne hbranch
  classical
  -- General greedy-covering step, applied to both branches.
  have key : ∀ (S : ZMod q → Finset (ZMod q)) (T : Finset (ZMod q)),
      (∀ x, (S x).card = A.card) →
      (∀ x ∈ B, S x ⊆ T) →
      (∀ b x : ZMod q, ¬ Disjoint (S b) (S x) →
        ∃ d ∈ auditSub A A, x + d = b) →
      ((T.card : ℝ) ≤ C * K ^ C * (A.card : ℝ)) →
      ∃ X : Finset (ZMod q), (X.card : ℝ) ≤ C * K ^ C ∧
        B ⊆ auditAdd X (auditSub A A) := by
    intro S T hScard hST hcov hTbound
    -- the disjointness predicate on candidate sets
    set P : Finset (ZMod q) → Prop := fun X =>
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (S x) (S y) with hPdef
    have hPempty : P ∅ := by intro x hx; simp at hx
    obtain ⟨X, hXmem, hXmax⟩ := Finset.exists_max_image
      (B.powerset.filter P) Finset.card ⟨∅, by simp [hPempty]⟩
    rw [Finset.mem_filter, Finset.mem_powerset] at hXmem
    obtain ⟨hXB, hPX⟩ := hXmem
    have hA0 : (0 : ZMod q) ∈ auditSub A A := by
      obtain ⟨a₀, ha₀⟩ := hAne
      exact Finset.mem_image.mpr ⟨(a₀, a₀), Finset.mem_product.mpr ⟨ha₀, ha₀⟩, sub_self a₀⟩
    have hcover : B ⊆ auditAdd X (auditSub A A) := by
      intro b hb
      by_contra hbnot
      have hbX : b ∉ X := by
        intro hbX
        apply hbnot
        exact Finset.mem_image.mpr ⟨(b, 0), Finset.mem_product.mpr ⟨hbX, hA0⟩, add_zero b⟩
      have hPins : P (insert b X) := by
        intro x hx y hy hxy
        simp only [Finset.mem_insert] at hx hy
        by_cases hxb : x = b
        · subst hxb
          by_cases hyb : y = x
          · exact absurd hyb.symm hxy
          · have hyX : y ∈ X := hy.resolve_left hyb
            by_contra hnd
            obtain ⟨d, hd, hdx⟩ := hcov x y hnd
            exact hbnot (Finset.mem_image.mpr
              ⟨(y, d), Finset.mem_product.mpr ⟨hyX, hd⟩, hdx⟩)
        · have hxX : x ∈ X := hx.resolve_left hxb
          by_cases hyb : y = b
          · subst hyb
            by_contra hnd
            have hnd' : ¬ Disjoint (S y) (S x) := fun hdj => hnd hdj.symm
            obtain ⟨d, hd, hdx⟩ := hcov y x hnd'
            exact hbnot (Finset.mem_image.mpr
              ⟨(x, d), Finset.mem_product.mpr ⟨hxX, hd⟩, hdx⟩)
          · have hyX : y ∈ X := hy.resolve_left hyb
            exact hPX x hxX y hyX hxy
      have hmem : insert b X ∈ B.powerset.filter P := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.insert_subset hb hXB, hPins⟩
      have hle := hXmax (insert b X) hmem
      rw [Finset.card_insert_of_notMem hbX] at hle
      omega
    refine ⟨X, ?_, hcover⟩
    have hcardUnion : (X.biUnion S).card = X.card * A.card := by
      rw [Finset.card_biUnion (fun x hx y hy hxy => hPX x hx y hy hxy)]
      simp [hScard]
    have hsub : X.biUnion S ⊆ T :=
      Finset.biUnion_subset.mpr (fun x hx => hST x (hXB hx))
    have hle : (X.card : ℝ) * (A.card : ℝ) ≤ C * K ^ C * (A.card : ℝ) := by
      have h1 : (X.biUnion S).card ≤ T.card := Finset.card_le_card hsub
      rw [hcardUnion] at h1
      have h3 : ((X.card * A.card : ℕ) : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast h1
      push_cast at h3
      linarith [h3, hTbound]
    have hApos : (0 : ℝ) < (A.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hAne
    by_contra hcon
    push_neg at hcon
    have hlt := mul_lt_mul_of_pos_right hcon hApos
    linarith
  -- branch data and final conversion D = C + 1
  have hKD : ∀ (m : ℝ), m ≤ C * K ^ C → m ≤ (C + 1) * K ^ (C + 1) := by
    intro m hm
    refine le_trans hm ?_
    apply mul_le_mul (by linarith) _ (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ K) C)
      (by linarith)
    exact Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
  rcases hbranch with hadd | hsub
  · obtain ⟨X, hXle, hXcov⟩ := key (fun x => A.image (· + x)) (auditAdd A B)
      (fun x => Finset.card_image_of_injective _ (fun a b h => by simpa using h))
      (by
        intro x hx z hz
        simp only [Finset.mem_image] at hz
        obtain ⟨a, ha, rfl⟩ := hz
        exact Finset.mem_image.mpr ⟨(a, x), Finset.mem_product.mpr ⟨ha, hx⟩, rfl⟩)
      (by
        intro b x hnd
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨z, hz1, hz2⟩ := hnd
        simp only [Finset.mem_image] at hz1 hz2
        obtain ⟨a₁, ha₁, h1⟩ := hz1
        obtain ⟨a₂, ha₂, h2⟩ := hz2
        refine ⟨a₂ - a₁, ?_, by linear_combination h2 - h1⟩
        exact Finset.mem_image.mpr ⟨(a₂, a₁), Finset.mem_product.mpr ⟨ha₂, ha₁⟩, rfl⟩)
      hadd
    exact ⟨X, hKD _ hXle, hXcov⟩
  · have hcardEq : (auditSub B A).card = (auditSub A B).card := by
      have hset : auditSub B A = (auditSub A B).image (fun y => -y) := by
        ext y
        constructor
        · intro hy
          obtain ⟨⟨b, a⟩, hab, hba⟩ := Finset.mem_image.mp hy
          obtain ⟨hb, ha⟩ := Finset.mem_product.mp hab
          have hy_eq : y = b - a := hba.symm
          refine Finset.mem_image.mpr ⟨a - b, ?_, ?_⟩
          · exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
          · show -(a - b) = y
            rw [hy_eq]
            ring
        · intro hy
          obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hy
          obtain ⟨⟨a, b⟩, hab, habz⟩ := Finset.mem_image.mp hz
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
          have hy_eq : y = -(a - b) := by rw [← hzy, ← habz]
          refine Finset.mem_image.mpr ⟨(b, a), Finset.mem_product.mpr ⟨hb, ha⟩, ?_⟩
          show b - a = y
          rw [hy_eq]
          ring
      rw [hset, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
    obtain ⟨X, hXle, hXcov⟩ := key (fun x => A.image (fun a => x - a)) (auditSub B A)
      (fun x => Finset.card_image_of_injective _ (fun a b h => by
        have := congrArg (fun z => x - z) h
        simpa using this))
      (by
        intro x hx z hz
        simp only [Finset.mem_image] at hz
        obtain ⟨a, ha, rfl⟩ := hz
        exact Finset.mem_image.mpr ⟨(x, a), Finset.mem_product.mpr ⟨hx, ha⟩, rfl⟩)
      (by
        intro b x hnd
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨z, hz1, hz2⟩ := hnd
        simp only [Finset.mem_image] at hz1 hz2
        obtain ⟨a₁, ha₁, h1⟩ := hz1
        obtain ⟨a₂, ha₂, h2⟩ := hz2
        refine ⟨a₁ - a₂, ?_, by linear_combination h2 - h1⟩
        exact Finset.mem_image.mpr ⟨(a₁, a₂), Finset.mem_product.mpr ⟨ha₁, ha₂⟩, rfl⟩)
      (by rw [hcardEq]; exact hsub)
    exact ⟨X, hKD _ hXle, hXcov⟩

end Sub.S3883
