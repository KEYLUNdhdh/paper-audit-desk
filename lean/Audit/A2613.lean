import Mathlib

set_option autoImplicit false

namespace Audit.A2613

variable {q k : ℕ} [Fact q.Prime]
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def ptAdd (A B : Finset G) : Finset G := (A.product B).image (fun p => p.1 + p.2)
def ptSub (A B : Finset G) : Finset G := (A.product B).image (fun p => p.1 - p.2)


lemma ruzsa (A B : Finset G) (hA : A.Nonempty) (k : ℕ)
    (hAB : (ptAdd A B).card ≤ k * A.card) :
    ∃ X : Finset G, X.card ≤ k ∧ B ⊆ ptAdd X (ptSub A A) := by
  classical
  let good : Finset G → Prop := fun X =>
    X ⊆ B ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      Disjoint (A.image (fun z => z + x)) (A.image (fun z => z + y))
  have hgood_empty : good ∅ := by
    constructor
    · simp
    · intro x hx; simp at hx
  let fam : Finset (Finset G) := B.powerset.filter good
  have hfam : fam.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [fam, hgood_empty]
  obtain ⟨X, hXfam, hXmax⟩ := Finset.exists_maximal hfam
  have hXgood : good X := (Finset.mem_filter.mp hXfam).2
  refine ⟨X, ?_, ?_⟩
  · have hcard : A.card * X.card ≤ (ptAdd A B).card := by
      unfold ptAdd
      rw [← Finset.card_product]
      apply Finset.card_le_card_of_injOn (fun p : G × G => p.1 + p.2)
      · intro p hp
        have hp' : p.1 ∈ A ∧ p.2 ∈ X := Finset.mem_product.mp hp
        rcases hp' with ⟨haA, hxX⟩
        apply Finset.mem_image.mpr
        refine ⟨(p.1, p.2), ?_, rfl⟩
        exact Finset.mem_product.mpr ⟨haA, hXgood.1 hxX⟩
      · intro p hp q hq heq
        have hp' : p.1 ∈ A ∧ p.2 ∈ X := Finset.mem_product.mp hp
        have hq' : q.1 ∈ A ∧ q.2 ∈ X := Finset.mem_product.mp hq
        rcases hp' with ⟨haA, hxX⟩
        rcases hq' with ⟨hbA, hyX⟩
        by_cases hxy : p.2 = q.2
        · have heq2 : p.1 + q.2 = q.1 + q.2 := by
            simpa only [hxy] using heq
          have hfst : p.1 = q.1 := add_right_cancel heq2
          exact Prod.ext hfst hxy
        · exfalso
          have hdisj := hXgood.2 p.2 hxX q.2 hyX hxy
          rw [Finset.disjoint_left] at hdisj
          apply hdisj
          · exact Finset.mem_image.mpr ⟨p.1, haA, heq⟩
          · exact Finset.mem_image.mpr ⟨q.1, hbA, rfl⟩
    have hpos : 0 < A.card := Finset.card_pos.mpr hA
    rw [Nat.mul_comm k A.card] at hAB
    exact Nat.le_of_mul_le_mul_left (le_trans hcard hAB) hpos
  · intro b hb
    by_cases hbX : b ∈ X
    · obtain ⟨a, ha⟩ := hA.exists_mem
      apply Finset.mem_image.mpr
      refine ⟨(b, a - a), ?_, by simp⟩
      exact Finset.mem_product.mpr ⟨hbX, Finset.mem_image.mpr ⟨(a,a), Finset.mem_product.mpr ⟨ha,ha⟩, rfl⟩⟩
    · have hex : ∃ x ∈ X, ∃ v, v ∈ A.image (fun z => z + x) ∧ v ∈ A.image (fun z => z + b) := by
        by_contra hnone
        have hgood_insert : good (insert b X) := by
          constructor
          · intro z hz
            simp only [Finset.mem_insert] at hz
            rcases hz with rfl | hzX
            · exact hb
            · exact hXgood.1 hzX
          · intro x hx y hy hxy
            simp only [Finset.mem_insert] at hx hy
            rcases hx with rfl | hxX <;> rcases hy with rfl | hyX
            · contradiction
            · rw [disjoint_comm]
              rw [Finset.disjoint_left]
              intro v hv1 hv2
              apply hnone
              refine ⟨y, hyX, v, hv1, hv2⟩
            · rw [Finset.disjoint_left]
              intro v hv1 hv2
              apply hnone
              refine ⟨x, hxX, v, hv1, hv2⟩
            · exact hXgood.2 x hxX y hyX hxy
        have hmem_insert : insert b X ∈ fam := by
          apply Finset.mem_filter.mpr
          constructor
          · exact Finset.mem_powerset.mpr hgood_insert.1
          · exact hgood_insert
        have hle : insert b X ⊆ X := hXmax hmem_insert (Finset.subset_insert b X)
        have hbmem : b ∈ insert b X := Finset.mem_insert_self b X
        have : b ∈ X := hle hbmem
        exact hbX this
      rcases hex with ⟨x, hxX, v, hv1, hv2⟩
      rcases Finset.mem_image.mp hv1 with ⟨a1, ha1, hv1eq⟩
      rcases Finset.mem_image.mp hv2 with ⟨a2, ha2, hv2eq⟩
      apply Finset.mem_image.mpr
      refine ⟨(x, a1 - a2), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨hxX, Finset.mem_image.mpr ⟨(a1,a2), Finset.mem_product.mpr ⟨ha1,ha2⟩, rfl⟩⟩
      · dsimp
        have hsum : a1 + x = a2 + b := by rw [hv1eq, hv2eq]
        apply add_left_cancel (a := a2)
        calc
          a2 + (x + (a1 - a2)) = (a1 + x) + a2 - a2 := by abel
          _ = (a2 + b) + a2 - a2 := by rw [hsum]
          _ = a2 + b := by abel

lemma card_fun_B (B : Finset (ZMod q)) :
    Fintype.card ((i : Fin k) → {x : ZMod q // x ∈ B}) = B.card ^ k := by
  classical
  rw [Fintype.card_fun]
  simp [Fintype.card_coe]

lemma surj_not_inj (B : Finset (ZMod q)) (hB : B.Nonempty) (hk : 1 < k)
    (xi : Fin k → ZMod q)
    (hsurj : Function.Surjective (fun a : (i : Fin k) → {x : ZMod q // x ∈ B} =>
      ∑ i : Fin k, (a i).1 * xi i)) :
    ∃ a b : (i : Fin k) → {x : ZMod q // x ∈ B}, a ≠ b ∧
      (∑ i : Fin k, (a i).1 * xi i) = (∑ i : Fin k, (b i).1 * xi i) := by
  classical
  by_contra h
  push_neg at h
  have hinj : Function.Injective (fun a : (i : Fin k) → {x : ZMod q // x ∈ B} =>
      ∑ i : Fin k, (a i).1 * xi i) := by
    intro a b heq
    by_contra hab
    exact h a b hab heq
  have hle_inj : Fintype.card ((i : Fin k) → {x : ZMod q // x ∈ B}) ≤ Fintype.card (ZMod q) :=
    Fintype.card_le_of_injective _ hinj
  have hle_surj : Fintype.card (ZMod q) ≤ Fintype.card ((i : Fin k) → {x : ZMod q // x ∈ B}) :=
    Fintype.card_le_of_surjective _ hsurj
  rw [card_fun_B, ZMod.card] at hle_inj hle_surj
  have heqcard : B.card ^ k = q := le_antisymm hle_inj hle_surj
  have hp : Nat.Prime q := Fact.out
  have hBcard_ge2 : 2 ≤ B.card := by
    have hBne0 : B.card ≠ 0 := by
      intro hz
      have : B = ∅ := Finset.card_eq_zero.mp hz
      exact hB.ne_empty this
    by_contra hlt
    have hBcard1 : B.card = 1 := by omega
    have hqeq1 : q = 1 := by
      rw [← heqcard, hBcard1, one_pow]
    exact (Fact.out : Nat.Prime q).ne_one hqeq1

  have hdiv : B.card ∣ q := by
    simpa [heqcard] using (dvd_pow_self B.card (by omega : k ≠ 0))
  rcases hp.eq_one_or_self_of_dvd B.card hdiv with h1 | hqeq
  · omega
  · have heqpow : B.card ^ k = B.card := by simpa [hqeq] using heqcard
    have heqpow1 : B.card ^ k = B.card ^ 1 := by simpa using heqpow
    have : k = 1 := Nat.pow_right_injective (by omega : 1 < B.card) heqpow1
    omega


def ptMul (A B : Finset (ZMod q)) : Finset (ZMod q) := (A.product B).image (fun p => p.1 * p.2)
def BtildeF (B : Finset (ZMod q)) : Finset (ZMod q) := ptAdd (ptMul B (ptSub B B)) (ptMul B (ptSub B B))

def SurjCoeff (B : Finset (ZMod q)) (k : ℕ) : Prop :=
  ∃ xi : Fin k → ZMod q, ∀ y : ZMod q, ∃ a : (i : Fin k) → {x : ZMod q // x ∈ B},
    (∑ i : Fin k, (a i).1 * xi i) = y

lemma mem_ptMul {A B : Finset (ZMod q)} {z : ZMod q} (hz : z ∈ ptMul A B) :
    ∃ a ∈ A, ∃ b ∈ B, a * b = z := by
  rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
  exact ⟨p.1, (Finset.mem_product.mp hp).1, p.2, (Finset.mem_product.mp hp).2, rfl⟩

lemma reduce_at (B : Finset (ZMod q)) (n : ℕ) (j : Fin (n+1))
    (xi : Fin (n+1) → ZMod q)
    (hsurj : ∀ y : ZMod q, ∃ a : (i : Fin (n+1)) → {x : ZMod q // x ∈ B},
      (∑ i : Fin (n+1), (a i).1 * xi i) = y)
    (a b : (i : Fin (n+1)) → {x : ZMod q // x ∈ B})
    (hdiff : (a j).1 - (b j).1 ≠ 0)
    (heq : (∑ i : Fin (n+1), (a i).1 * xi i) = (∑ i : Fin (n+1), (b i).1 * xi i)) :
    SurjCoeff (BtildeF B) n := by
  classical
  let d : ZMod q := (a j).1 - (b j).1
  have hd : d ≠ 0 := by dsimp [d]; exact hdiff

  have hrel : (∑ i : Fin (n+1), ((a i).1 - (b i).1) * xi i) = 0 := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, heq, sub_self]

  rw [Fin.sum_univ_succAbove (fun i => ((a i).1 - (b i).1) * xi i) j] at hrel

  have hd_eq : d * xi j = - (∑ i : Fin n, ((a (j.succAbove i)).1 - (b (j.succAbove i)).1) * xi (j.succAbove i)) := by
    dsimp [d] at hrel ⊢
    exact eq_neg_of_add_eq_zero_left hrel

  refine ⟨fun i : Fin n => xi (j.succAbove i), ?_⟩
  intro y

  obtain ⟨c, hc⟩ := hsurj (d⁻¹ * y)

  let f : Fin n → ZMod q := fun i => (c (j.succAbove i)).1 * d - (c j).1 * ((a (j.succAbove i)).1 - (b (j.succAbove i)).1)
  have hfmem : ∀ i, f i ∈ BtildeF B := by
    intro i


    dsimp [f, d]
    have h1 : (c (j.succAbove i)).1 * ((a j).1 - (b j).1) ∈ ptMul B (ptSub B B) := by
      apply Finset.mem_image.mpr
      refine ⟨((c (j.succAbove i)).1, (a j).1 - (b j).1), ?_, rfl⟩
      apply Finset.mem_product.mpr
      constructor
      · exact (c (j.succAbove i)).2
      · apply Finset.mem_image.mpr
        refine ⟨((a j).1, (b j).1), ?_, rfl⟩
        exact Finset.mem_product.mpr ⟨(a j).2, (b j).2⟩
    have h2 : (c j).1 * ((b (j.succAbove i)).1 - (a (j.succAbove i)).1) ∈ ptMul B (ptSub B B) := by
      apply Finset.mem_image.mpr
      refine ⟨((c j).1, (b (j.succAbove i)).1 - (a (j.succAbove i)).1), ?_, rfl⟩
      apply Finset.mem_product.mpr
      constructor
      · exact (c j).2
      · apply Finset.mem_image.mpr
        refine ⟨((b (j.succAbove i)).1, (a (j.succAbove i)).1), ?_, rfl⟩
        exact Finset.mem_product.mpr ⟨(b (j.succAbove i)).2, (a (j.succAbove i)).2⟩
    apply Finset.mem_image.mpr
    refine ⟨( (c (j.succAbove i)).1 * ((a j).1 - (b j).1), (c j).1 * ((b (j.succAbove i)).1 - (a (j.succAbove i)).1)), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨h1, h2⟩
    · ring

  let g : (i : Fin n) → {x : ZMod q // x ∈ BtildeF B} := fun i => ⟨f i, hfmem i⟩
  refine ⟨g, ?_⟩

  dsimp [g, f]
  have hdinv : d * (d⁻¹ * y) = y := by rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  rw [← hdinv]
  rw [← hc]
  rw [Fin.sum_univ_succAbove (fun i => (c i).1 * xi i) j]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]


  have hpart1 : (∑ i : Fin n, ((c (j.succAbove i)).1 * d) * xi (j.succAbove i)) =
      d * (∑ i : Fin n, (c (j.succAbove i)).1 * xi (j.succAbove i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hpart1]
  have hpart2 : (∑ i : Fin n, ((c j).1 * ((a (j.succAbove i)).1 - (b (j.succAbove i)).1)) * xi (j.succAbove i)) =
      (c j).1 * (∑ i : Fin n, ((a (j.succAbove i)).1 - (b (j.succAbove i)).1) * xi (j.succAbove i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hpart2]

  have hsumrel : (∑ i : Fin n, ((a (j.succAbove i)).1 - (b (j.succAbove i)).1) * xi (j.succAbove i)) = - d * xi j := by
    let S : ZMod q := ∑ i : Fin n, ((a (j.succAbove i)).1 - (b (j.succAbove i)).1) * xi (j.succAbove i)
    have hzero : d * xi j + S = 0 := by
      dsimp [S]
      rw [hd_eq]
      simp
    have hS : S = -(d * xi j) := eq_neg_of_add_eq_zero_right hzero
    dsimp [S] at hS ⊢
    rw [hS]
    ring
  rw [hsumrel]
  dsimp [d]
  ring


lemma lemma4_2 (B : Finset (ZMod q)) (hB : B.Nonempty) (n : ℕ) (hn : 0 < n)
    (hs : SurjCoeff B (n+1)) : SurjCoeff (BtildeF B) n := by
  classical
  rcases hs with ⟨xi, hsurj⟩

  have hcoll : ∃ a b : (i : Fin (n+1)) → {x : ZMod q // x ∈ B}, a ≠ b ∧
      (∑ i : Fin (n+1), (a i).1 * xi i) = (∑ i : Fin (n+1), (b i).1 * xi i) := by
    apply surj_not_inj B hB (by omega) xi hsurj
  rcases hcoll with ⟨a, b, hab, heq⟩

  have hcoord : ∃ j : Fin (n+1), a j ≠ b j := by
    simpa [funext_iff] using hab
  rcases hcoord with ⟨j, hj⟩
  have hsubne : (a j).1 - (b j).1 ≠ 0 := by
    intro hz
    have : (a j).1 = (b j).1 := sub_eq_zero.mp hz
    apply hj
    ext
    exact this
  exact reduce_at B n j xi hsurj a b hsubne heq

def ptAddQ (A B : Finset (ZMod q)) : Finset (ZMod q) := (A.product B).image (fun p => p.1 + p.2)
def ptMulQ (A B : Finset (ZMod q)) : Finset (ZMod q) := (A.product B).image (fun p => p.1 * p.2)

def claim_1 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (A : Finset (ZMod q)) (δ : ℝ), 0 < δ →
    (q : ℝ) ^ δ < (A.card : ℝ) → (A.card : ℝ) < (q : ℝ) ^ (1 - δ) →
    ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, 0 < c ∧
      c * (A.card : ℝ) ^ (1 + ε) ≤ max ((ptAddQ A A).card : ℝ) ((ptMulQ A A).card : ℝ)

def claim_2 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (A B : Finset (ZMod q)), A.Nonempty → ∀ k : ℕ,
    (ptAdd A B).card ≤ k * A.card →
    ∃ X : Finset (ZMod q), X.card ≤ k ∧ B ⊆ ptAdd X (ptSub A A)

def claim_3 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (B : Finset (ZMod q)), B.Nonempty → ∀ n : ℕ, 0 < n →
    SurjCoeff B (n + 1) → SurjCoeff (BtildeF B) n

theorem prove_claim_2 : claim_2 := by
  intro q inst A B hA k hAB
  letI : Fact q.Prime := inst
  exact ruzsa A B hA k hAB

theorem prove_claim_3 : claim_3 := by
  intro q inst B hB n hn hs
  letI : Fact q.Prime := inst
  exact lemma4_2 B hB n hn hs

end Audit.A2613
