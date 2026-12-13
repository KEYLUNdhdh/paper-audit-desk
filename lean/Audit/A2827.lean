import Mathlib

set_option autoImplicit false

namespace Audit.A2827

open scoped BigOperators Matrix

-- ============================================================================
-- Part 1: Hypergraphs, Divisibility, Typicality, Extensions, Boundedness
-- ============================================================================

def IsRGraph {n : ℕ} (r : ℕ) (G : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ G, e.card = r

def commonNbrs {n : ℕ} (G : Finset (Finset (Fin n)))
    (A : Finset (Finset (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter (fun v : Fin n => ∀ S ∈ A, v ∉ S ∧ insert v S ∈ G)

noncomputable def density (r n : ℕ) (G : Finset (Finset (Fin n))) : ℝ :=
  (G.card : ℝ) / (Nat.choose n r : ℝ)

def IsTypical (r n : ℕ) (G : Finset (Finset (Fin n))) (c : ℝ) (h : ℕ) : Prop :=
  ∀ A : Finset (Finset (Fin n)),
    (∀ S ∈ A, S.card = r - 1) → A.card ≤ h →
    let d := density r n G
    (1 - (A.card : ℝ) * c) * d ^ A.card * (n : ℝ) ≤ ((commonNbrs G A).card : ℝ) ∧
    ((commonNbrs G A).card : ℝ) ≤ (1 + (A.card : ℝ) * c) * d ^ A.card * (n : ℝ)

def IsKrqDivisible (q r n : ℕ) (G : Finset (Finset (Fin n))) : Prop :=
  ∀ i : ℕ, i ≤ r → ∀ e : Finset (Fin n), e.card = i →
    Nat.choose (q - i) (r - i) ∣ (G.filter (fun f => e ⊆ f)).card

def cliqueEdges {α : Type*} [DecidableEq α] (r : ℕ) (Q' : Finset α) : Finset (Finset α) :=
  Q'.powersetCard r

def IsKrqDecomp {α : Type*} [DecidableEq α] (q r : ℕ)
    (G : Finset (Finset α)) (M : Finset (Finset α)) : Prop :=
  (∀ Q' ∈ M, Q'.card = q ∧ cliqueEdges r Q' ⊆ G) ∧
  ∀ e ∈ G, ∃! Q' ∈ M, e ∈ cliqueEdges r Q'

def HasKrqDecomp (q r n : ℕ) (G : Finset (Finset (Fin n))) : Prop :=
  ∃ M : Finset (Finset (Fin n)), IsKrqDecomp q r G M

def IsExtension (r n m : ℕ) (H : Finset (Finset (Fin m)))
    (F : Finset (Fin m)) (φ : {x // x ∈ F} → Fin n) : Prop :=
  IsRGraph r H ∧
  (∀ v : Fin m, ∃ e ∈ H, v ∈ e) ∧
  Function.Injective φ

def extInduced {m : ℕ} (H : Finset (Finset (Fin m))) (F : Finset (Fin m)) :
    Finset (Finset (Fin m)) :=
  H.filter (fun e => e ⊆ F)

def extNewEdges {m : ℕ} (H : Finset (Finset (Fin m))) (F : Finset (Fin m)) :
    Finset (Finset (Fin m)) :=
  H \ extInduced H F

noncomputable def extEmbeddings {n m : ℕ} (G : Finset (Finset (Fin n)))
    (H : Finset (Finset (Fin m))) (F : Finset (Fin m))
    (φ : {x // x ∈ F} → Fin n) : Finset (Fin m → Fin n) :=
  letI := Classical.decEq (Fin m → Fin n)
  Finset.univ.filter (fun ψ : Fin m → Fin n =>
    Function.Injective ψ ∧
    (∀ x : {x // x ∈ F}, ψ x.1 = φ x) ∧
    (∀ e ∈ extNewEdges H F, e.image ψ ∈ G))

def IsCBounded (r n : ℕ) (J : Finset (Finset (Fin n))) (c : ℝ) : Prop :=
  0 < c ∧ IsRGraph r J ∧
  ∀ S : Finset (Fin n), S.card = r - 1 →
    ((J.filter (fun e => S ⊆ e)).card : ℝ) < c * (n : ℝ)

/-- Theorem 1.4 (Main Theorem for typical hypergraphs). -/
def claim_1 : Prop :=
  ∀ q r : ℕ, 1 ≤ r → r < q →
    ∃ (c₀ α : ℝ) (h n₀ : ℕ), 0 < c₀ ∧ 0 < α ∧
      ∀ (n : ℕ) (c : ℝ) (G : Finset (Finset (Fin n))),
        n₀ < n → IsRGraph r G →
        IsKrqDivisible q r n G →
        IsTypical r n G c h →
        (n : ℝ) ^ (-α) < density r n G →
        c < c₀ * (density r n G) ^ (h ^ 2) →
        HasKrqDecomp q r n G

/-- Lemma 2.16 (as printed). -/
def claim_2 : Prop :=
  ∀ (r n h m : ℕ) (c : ℝ) (G : Finset (Finset (Fin n)))
    (H : Finset (Finset (Fin m))) (F : Finset (Fin m)) (φ : {x // x ∈ F} → Fin n),
    1 ≤ r → r ≤ n → 1 ≤ h →
    IsRGraph r G → IsTypical r n G c h → c < ((h : ℝ) ^ 2)⁻¹ →
    IsExtension r n m H F φ → H.card ≤ h →
    let eE := (extNewEdges H F).card
    let vE := (Finset.univ \ F).card
    let d := density r n G
    let X := ((extEmbeddings G H F φ).card : ℝ)
    (1 - ((eE : ℝ) + 1) * c) * d ^ eE * (n : ℝ) ^ vE ≤ X ∧
    X ≤ (1 + ((eE : ℝ) + 1) * c) * d ^ eE * (n : ℝ) ^ vE

theorem refute_claim_2 : ¬ claim_2 := by
  intro hclaim
  let G : Finset (Finset (Fin 10)) := Finset.powersetCard 2 Finset.univ
  let H : Finset (Finset (Fin 4)) := {{0, 2}, {2, 3}, {3, 1}}
  let F : Finset (Fin 4) := {0, 1}
  let φ : {x // x ∈ F} → Fin 10 := fun x => ⟨x.1.1, by omega⟩
  have hG : IsRGraph 2 G := fun e he => (Finset.mem_powersetCard.mp he).2
  have hd : density 2 10 G = 1 := by
    unfold density G
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hch : Nat.choose 10 2 = 45 := by decide
    rw [hch]
    norm_num
  have htyp : IsTypical 2 10 G ((1 : ℝ) / 10) 3 := by
    intro A hA hAcard
    dsimp only
    rw [hd, one_pow, mul_one]
    have hcn : commonNbrs G A = Finset.univ \ A.biUnion id := by
      ext v
      simp only [commonNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, Finset.mem_biUnion, id_eq, not_exists, not_and]
      constructor
      · intro hv S hS
        exact (hv S hS).1
      · intro hv S hS
        have hvS : v ∉ S := hv S hS
        refine ⟨hvS, ?_⟩
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_insert_of_notMem hvS, hA S hS]
    have hbiU_card : (A.biUnion id).card = A.card := by
      apply le_antisymm
      · calc (A.biUnion id).card ≤ ∑ S ∈ A, (id S).card := Finset.card_biUnion_le
          _ = ∑ _S ∈ A, 1 := Finset.sum_congr rfl (fun S hS => hA S hS)
          _ = A.card := by simp
      · have hpick : ∀ S : Finset (Fin 10), ∃ x : Fin 10, S ∈ A → S = {x} := fun S =>
          if hS : S ∈ A then
            let ⟨x, hx⟩ := Finset.card_eq_one.mp (hA S hS)
            ⟨x, fun _ => hx⟩
          else ⟨0, fun h => absurd h hS⟩
        choose f hf using hpick
        have hf_mem : ∀ S ∈ A, f S ∈ A.biUnion id := by
          intro S hS
          rw [Finset.mem_biUnion]
          refine ⟨S, hS, ?_⟩
          simp only [id_eq]
          have hmem : f S ∈ ({f S} : Finset (Fin 10)) := Finset.mem_singleton_self _
          rwa [← hf S hS] at hmem
        have hf_inj : Set.InjOn f (A : Set (Finset (Fin 10))) := by
          intro S₁ hS₁ S₂ hS₂ hEq
          have h1 : S₁ = {f S₁} := hf S₁ hS₁
          have h2 : S₂ = {f S₂} := hf S₂ hS₂
          rw [h1, h2, hEq]
        exact Finset.card_le_card_of_injOn f hf_mem hf_inj
    have hcard_cn : (commonNbrs G A).card = 10 - A.card := by
      rw [hcn, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hbiU_card]
    rw [hcard_cn]
    have hAle10 : A.card ≤ 10 := by omega
    rw [Nat.cast_sub hAle10]
    push_cast
    constructor <;> linarith
  have hExt : IsExtension 2 10 4 H F φ := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      fin_cases he <;> decide
    · intro v
      fin_cases v
      · exact ⟨{0, 2}, by decide, by decide⟩
      · exact ⟨{3, 1}, by decide, by decide⟩
      · exact ⟨{0, 2}, by decide, by decide⟩
      · exact ⟨{2, 3}, by decide, by decide⟩
    · intro x y hxy
      apply Subtype.ext
      apply Fin.ext
      simpa [φ] using congrArg Fin.val hxy
  have hspec := hclaim 2 10 3 4 ((1 : ℝ) / 10) G H F φ
    (by omega) (by omega) (by omega) hG htyp (by norm_num) hExt (by decide)
  have heE : (extNewEdges H F).card = 3 := by decide
  have hvE : (Finset.univ \ F).card = 2 := by decide
  have hXle : (extEmbeddings G H F φ).card ≤ 56 := by
    let T : Finset (Fin 10 × Fin 10) :=
      ((Finset.univ \ ({0, 1} : Finset (Fin 10))) ×ˢ
        (Finset.univ \ ({0, 1} : Finset (Fin 10)))).filter (fun p => p.1 ≠ p.2)
    have hT : T.card = 56 := by decide
    rw [← hT]
    refine Finset.card_le_card_of_injOn (fun ψ => (ψ 2, ψ 3)) ?_ ?_
    · intro ψ hψ
      simp only [extEmbeddings, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hψ
      rcases hψ with ⟨hinj, hres, _⟩
      have h0 : ψ 0 = 0 := by simpa [φ] using hres ⟨0, by decide⟩
      have h1 : ψ 1 = 1 := by simpa [φ] using hres ⟨1, by decide⟩
      simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
      · intro h; exact absurd (hinj (h.trans h0.symm)) (by decide)
      · intro h; exact absurd (hinj (h.trans h1.symm)) (by decide)
      · intro h; exact absurd (hinj (h.trans h0.symm)) (by decide)
      · intro h; exact absurd (hinj (h.trans h1.symm)) (by decide)
      · intro h; exact absurd (hinj h) (by decide)
    · intro ψ₁ hψ₁ ψ₂ hψ₂ hEq
      simp only [extEmbeddings, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hψ₁ hψ₂
      have h2 : ψ₁ 2 = ψ₂ 2 := congrArg Prod.fst hEq
      have h3 : ψ₁ 3 = ψ₂ 3 := congrArg Prod.snd hEq
      funext i
      fin_cases i
      · exact (hψ₁.2.1 ⟨0, by decide⟩).trans (hψ₂.2.1 ⟨0, by decide⟩).symm
      · exact (hψ₁.2.1 ⟨1, by decide⟩).trans (hψ₂.2.1 ⟨1, by decide⟩).symm
      · exact h2
      · exact h3
  have hlb := hspec.1
  rw [heE, hvE, hd] at hlb
  have hXleR : ((extEmbeddings G H F φ).card : ℝ) ≤ 56 := by exact_mod_cast hXle
  norm_num at hlb
  linarith

/-- Lemma 2.18 (as printed). -/
def claim_3 : Prop :=
  ∀ (r n m : ℕ) (c : ℝ) (J : Finset (Finset (Fin n)))
    (H : Finset (Finset (Fin m))) (F : Finset (Fin m)) (φ : {x // x ∈ F} → Fin n),
    1 ≤ r →
    IsExtension r n m H F φ →
    IsCBounded r n J c →
    (((extEmbeddings (Finset.powersetCard r Finset.univ) H F φ).filter
      (fun ψ => ∃ e ∈ extNewEdges H F, e.image ψ ∈ J)).card : ℝ) <
      c * ((extNewEdges H F).card : ℝ) * (n : ℝ) ^ (Finset.univ \ F).card

theorem refute_claim_3 : ¬ claim_3 := by
  intro hclaim
  let J : Finset (Finset (Fin 4)) := ∅
  let H : Finset (Finset (Fin 2)) := {{0, 1}}
  let F : Finset (Fin 2) := {0, 1}
  let φ : {x // x ∈ F} → Fin 4 := fun x => ⟨x.1.1, by omega⟩
  have hExt : IsExtension 2 4 2 H F φ := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he; fin_cases he; decide
    · intro v; fin_cases v <;> exact ⟨{0, 1}, by decide, by decide⟩
    · intro x y hxy; apply Subtype.ext; apply Fin.ext; simpa [φ] using congrArg Fin.val hxy
  have hJ : IsCBounded 2 4 J 1 := by
    refine ⟨by norm_num, fun e he => absurd he (Finset.notMem_empty e), ?_⟩
    intro S _
    simp [J]
  have hlt := hclaim 2 4 2 1 J H F φ (by omega) hExt hJ
  have hnew : (extNewEdges H F).card = 0 := by decide
  rw [hnew] at hlt
  simp only [Nat.cast_zero, mul_zero, zero_mul] at hlt
  have hnn : (0 : ℝ) ≤ (((extEmbeddings (Finset.powersetCard 2 Finset.univ) H F φ).filter
      (fun ψ => ∃ e ∈ extNewEdges H F, e.image ψ ∈ J)).card : ℝ) := Nat.cast_nonneg _
  linarith

-- ============================================================================
-- Part 2: Algebraic Template & Linear Boundedness (Claims 5-8)
-- ============================================================================

def IsGenericMatrix {p q r : ℕ} (M : Matrix (Fin q) (Fin r) (ZMod p)) : Prop :=
  ∀ (k : ℕ) (rows : Fin k ↪ Fin q) (cols : Fin k ↪ Fin r),
    IsUnit (M.submatrix rows cols).det

noncomputable def spanDim (p : ℕ) {K : Type*} [Field K] [Algebra (ZMod p) K]
    (S : Finset K) : ℕ :=
  Module.finrank (ZMod p) (Submodule.span (ZMod p) (S : Set K))

noncomputable def vecSpanDim (p : ℕ) {K : Type*} [Field K] [Algebra (ZMod p) K]
    {ι : Type*} (v : ι → K) : ℕ :=
  Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range v))

noncomputable def equivFinOfCard {q r : ℕ} (I : Finset (Fin q)) (hI : I.card = r) :
    {i // i ∈ I} ≃ Fin r :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hI])

noncomputable def submatrixRows {p q r : ℕ} (M : Matrix (Fin q) (Fin r) (ZMod p))
    (I : Finset (Fin q)) (hI : I.card = r) : Matrix (Fin r) (Fin r) (ZMod p) :=
  M.submatrix (fun k => ((equivFinOfCard I hI).symm k).1) id

lemma submatrixRows_isUnit_det {p q r : ℕ} {M : Matrix (Fin q) (Fin r) (ZMod p)}
    (hM : IsGenericMatrix M) (I : Finset (Fin q)) (hI : I.card = r) :
    IsUnit (submatrixRows M I hI).det := by
  let rows : Fin r ↪ Fin q :=
    ⟨fun k => ((equivFinOfCard I hI).symm k).1, by
      intro a b hab
      apply (equivFinOfCard I hI).symm.injective
      exact Subtype.ext hab⟩
  exact hM r rows (Function.Embedding.refl (Fin r))

lemma map_submatrixRows_mulVec_inv {p q r : ℕ} {K : Type*} [Field K] [Algebra (ZMod p) K]
    {M : Matrix (Fin q) (Fin r) (ZMod p)} (hM : IsGenericMatrix M)
    (I : Finset (Fin q)) (hI : I.card = r) (y : Fin r → K) :
    ((submatrixRows M I hI)⁻¹.map (algebraMap (ZMod p) K)).mulVec
      (((submatrixRows M I hI).map (algebraMap (ZMod p) K)).mulVec y) = y := by
  have hu : IsUnit (submatrixRows M I hI).det := submatrixRows_isUnit_det hM I hI
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hu,
    Matrix.map_one (algebraMap (ZMod p) K) (map_zero _) (map_one _), Matrix.one_mulVec]

lemma span_range_submatrixRows_eq {p q r : ℕ} {K : Type*} [Field K] [Algebra (ZMod p) K]
    {M : Matrix (Fin q) (Fin r) (ZMod p)} (hM : IsGenericMatrix M)
    (I : Finset (Fin q)) (hI : I.card = r) (y : Fin r → K) :
    Submodule.span (ZMod p) (Set.range (((submatrixRows M I hI).map (algebraMap (ZMod p) K)).mulVec y)) =
      Submodule.span (ZMod p) (Set.range y) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    refine Submodule.sum_mem _ (fun j _ => ?_)
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hinv := congrFun (map_submatrixRows_mulVec_inv hM I hI y) j
    rw [← hinv]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Lemma 3.2 (as printed). -/
def claim_4 : Prop :=
  ∀ (q r n a p : ℕ), 1 ≤ r → r < q →
    Nat.Prime p → 2 ^ (8 * q) < p → p < 2 ^ (9 * q) →
    2 ≤ a → p ^ (a - 2) < n → n ≤ p ^ (a - 1) →
    ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K],
    letI := Classical.decEq K
    Module.finrank (ZMod p) K = a →
    ∀ (M : Matrix (Fin q) (Fin r) (ZMod p)), IsGenericMatrix M →
    ∀ (fj : Fin n → K), Function.Injective fj →
    ∀ (φ : Fin q ↪ Fin n) (I : Finset (Fin q)), I.card = r →
    ∀ (y : Fin r → K),
    spanDim p ((I.image φ).image fj) = r →
    (∀ i ∈ I, fj (φ i) = ((M.map (algebraMap (ZMod p) K)).mulVec y) i) →
    (∀ I' ∈ Finset.powersetCard r (Finset.univ : Finset (Fin q)),
      spanDim p ((I'.image φ).image fj) = r) ∧
    Function.Injective ((M.map (algebraMap (ZMod p) K)).mulVec y)

theorem refute_claim_4 : ¬ claim_4 := by
  intro hclaim
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ 24) (by norm_num)
  have hp_lt : p < 2 ^ 27 := by omega
  have hp_gt3 : 3 < p := by omega
  haveI : Fact p.Prime := ⟨hp_prime⟩
  let K := GaloisField p 2
  letI : Fintype K := Fintype.ofFinite K
  letI : DecidableEq K := Classical.decEq K
  have hKcard : Fintype.card K = p ^ 2 := by
    have h := GaloisField.card p 2 (by norm_num)
    simpa [K, Nat.card_eq_fintype_card] using h
  have hKrank : Module.finrank (ZMod p) K = 2 := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := K)
    rw [hKcard, ZMod.card] at h1
    exact (Nat.pow_right_injective hp_prime.one_lt h1).symm
  let M : Matrix (Fin 3) (Fin 2) (ZMod p) := !![1, 1; 1, 2; 1, 3]
  have h1ne : (1 : ZMod p) ≠ 0 := one_ne_zero
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact absurd (Nat.le_of_dvd (by norm_num) hdvd) (by omega)
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    exact absurd (Nat.le_of_dvd (by norm_num) hdvd) (by omega)
  have hM : IsGenericMatrix M := by
    intro k rows cols
    have hk : k ≤ 2 := by
      simpa using Fintype.card_le_of_injective cols cols.injective
    interval_cases k
    · simp
    · simp only [Matrix.det_fin_one, Matrix.submatrix_apply, isUnit_iff_ne_zero]
      generalize hr0 : rows 0 = r0
      generalize hc0 : cols 0 = c0
      fin_cases r0 <;> fin_cases c0 <;> simp [M, h1ne, h2ne, h3ne]
    · simp only [Matrix.det_fin_two, Matrix.submatrix_apply, isUnit_iff_ne_zero]
      have hrne : rows 0 ≠ rows 1 := fun h => absurd (rows.injective h) (by decide)
      have hcne : cols 0 ≠ cols 1 := fun h => absurd (cols.injective h) (by decide)
      generalize ha : rows 0 = a at hrne ⊢
      generalize hb : rows 1 = b at hrne ⊢
      generalize hc : cols 0 = c at hcne ⊢
      generalize hd : cols 1 = d at hcne ⊢
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        simp [M] at hrne hcne ⊢
      all_goals
        ring_nf
        first | exact h1ne | exact neg_ne_zero.mpr h1ne | exact h2ne | exact neg_ne_zero.mpr h2ne
  let b := Module.finBasisOfFinrankEq (ZMod p) K hKrank
  let y : Fin 2 → K := b
  let fj : Fin 3 → K := ![y 0 + y 1, y 0 + (2 : ZMod p) • y 1, 0]
  have hfj_inj : Function.Injective fj := by
    intro i j hij
    have hli := b.linearIndependent
    have hcoord : ∀ (c₀ c₁ : ZMod p), c₀ • y 0 + c₁ • y 1 = 0 → c₀ = 0 ∧ c₁ = 0 := fun c₀ c₁ hc => by
      have hsum : ∑ t : Fin 2, (![c₀, c₁] t) • b t = 0 := by
        simpa [Fin.sum_univ_two, y] using hc
      have hzero := Fintype.linearIndependent_iff.mp hli ![c₀, c₁] hsum
      exact ⟨hzero 0, hzero 1⟩
    fin_cases i <;> fin_cases j <;> simp [fj] at hij ⊢
    · have hc : (0 : ZMod p) • y 0 + (1 : ZMod p) • y 1 = 0 := by
        rw [zero_smul, zero_add, one_smul]
        rw [two_smul] at hij
        have hsub : y 1 - (y 1 + y 1) = 0 := sub_eq_zero.mpr hij
        have hneg : -y 1 = 0 := by simpa using hsub
        exact neg_eq_zero.mp hneg
      exact absurd (hcoord 0 1 hc).2 h1ne
    · have hc : (1 : ZMod p) • y 0 + (1 : ZMod p) • y 1 = 0 := by simpa using hij
      exact absurd (hcoord 1 1 hc).1 h1ne
    · have hc : (0 : ZMod p) • y 0 + (1 : ZMod p) • y 1 = 0 := by
        rw [zero_smul, zero_add, one_smul]
        rw [two_smul] at hij
        have hsub : (y 1 + y 1) - y 1 = 0 := sub_eq_zero.mpr hij
        simpa using hsub
      exact absurd (hcoord 0 1 hc).2 h1ne
    · have hc : (1 : ZMod p) • y 0 + (2 : ZMod p) • y 1 = 0 := by simpa using hij
      exact absurd (hcoord 1 2 hc).1 h1ne
    · have hc : (1 : ZMod p) • y 0 + (1 : ZMod p) • y 1 = 0 := by simpa using hij.symm
      exact absurd (hcoord 1 1 hc).1 h1ne
    · have hc : (1 : ZMod p) • y 0 + (2 : ZMod p) • y 1 = 0 := by simpa using hij.symm
      exact absurd (hcoord 1 2 hc).1 h1ne
  let φ : Fin 3 ↪ Fin 3 := Function.Embedding.refl (Fin 3)
  let I : Finset (Fin 3) := {0, 1}
  have hspanI : spanDim p ((I.image φ).image fj) = 2 := by
    have hset : (((I.image φ).image fj : Finset K) : Set K) = {fj 0, fj 1} := by
      ext x; simp [I, φ]
    unfold spanDim
    rw [hset]
    have htop : Submodule.span (ZMod p) ({fj 0, fj 1} : Set K) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv : v ∈ Submodule.span (ZMod p) (Set.range b) := by
        rw [b.span_eq]; trivial
      refine Submodule.span_le.mpr ?_ hv
      rintro _ ⟨i, rfl⟩
      have h0mem : fj 0 ∈ Submodule.span (ZMod p) ({fj 0, fj 1} : Set K) :=
        Submodule.subset_span (by simp)
      have h1mem : fj 1 ∈ Submodule.span (ZMod p) ({fj 0, fj 1} : Set K) :=
        Submodule.subset_span (by simp)
      have hy1 : y 1 = fj 1 - fj 0 := by
        simp only [fj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, two_smul]
        abel
      have hy0 : y 0 = fj 0 - y 1 := by
        simp only [fj, Matrix.cons_val_zero]
        abel
      fin_cases i
      · change y 0 ∈ _
        rw [hy0, hy1]
        exact Submodule.sub_mem _ h0mem (Submodule.sub_mem _ h1mem h0mem)
      · change y 1 ∈ _
        rw [hy1]
        exact Submodule.sub_mem _ h1mem h0mem
    rw [htop, finrank_top, hKrank]
  have hagree : ∀ i ∈ I, fj (φ i) = ((M.map (algebraMap (ZMod p) K)).mulVec y) i := by
    intro i hi
    have : i = 0 ∨ i = 1 := by simpa [I] using hi
    rcases this with rfl | rfl
    · simp [φ, fj, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [φ, fj, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Algebra.smul_def]
  have hres := hclaim 3 2 3 2 p (by omega) (by omega) hp_prime hp_gt hp_lt
    (by omega) (by norm_num) (by simp; omega) K hKrank M hM fj hfj_inj φ I (by decide) y hspanI hagree
  have hI' : ({0, 2} : Finset (Fin 3)) ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) := by
    decide
  have hdim2 := hres.1 {0, 2} hI'
  have hdim_le1 : spanDim p ((({0, 2} : Finset (Fin 3)).image φ).image fj) ≤ 1 := by
    unfold spanDim
    have hset : (((({0, 2} : Finset (Fin 3)).image φ).image fj : Finset K) : Set K) = {fj 0, 0} := by
      ext x; simp [φ, fj]
    rw [hset]
    have hsp : Submodule.span (ZMod p) ({fj 0, 0} : Set K) = Submodule.span (ZMod p) ({fj 0} : Set K) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro x (rfl | rfl)
        · exact Submodule.subset_span (Set.mem_singleton _)
        · exact Submodule.zero_mem _
      · exact Submodule.span_mono (by simp)
    rw [hsp]
    calc Module.finrank (ZMod p) (Submodule.span (ZMod p) ({fj 0} : Set K))
        ≤ Fintype.card ({fj 0} : Set K) := finrank_span_le_card ({fj 0} : Set K)
      _ = 1 := by simp
  omega

def IsTemplateCompatible {p q r n z : ℕ} {K : Type*} [Field K] [Algebra (ZMod p) K]
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (f : Fin z → Fin n → K) (T : Finset (Fin n) → Fin z)
    (piMap : ∀ e : Finset (Fin n), {x // x ∈ e} → Fin q)
    (j : Fin z) (Q' : Finset (Fin n)) : Prop :=
  letI := Classical.decEq K
  ∃ φ : Fin q ↪ Fin n,
    Finset.univ.image φ = Q' ∧
    (∀ e ∈ Q'.powersetCard r,
      T e = j ∧
      spanDim p (e.image (f j)) = r ∧
      ∀ i : Fin q, (hi : φ i ∈ e) → piMap e ⟨φ i, hi⟩ = i) ∧
    ∃ y : Fin r → K, ∀ i : Fin q,
      f j (φ i) = ((M.map (algebraMap (ZMod p) K)).mulVec y) i

/-- Lemma 3.4 (M* is a clique decomposition of G*). -/
def claim_5 : Prop :=
  ∀ (q r n p z : ℕ), 1 ≤ r → r < q →
    Nat.Prime p → 2 ^ (8 * q) < p → p < 2 ^ (9 * q) →
    ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K],
    ∀ (M : Matrix (Fin q) (Fin r) (ZMod p)), IsGenericMatrix M →
    ∀ (f : Fin z → Fin n → K), (∀ j, Function.Injective (f j)) →
    ∀ (T : Finset (Fin n) → Fin z)
      (piMap : ∀ e : Finset (Fin n), {x // x ∈ e} → Fin q),
      (∀ e, Function.Injective (piMap e)) →
    ∀ (activated : Finset (Finset (Fin n))),
      (∀ Q' ∈ activated, Q'.card = q) →
      letI := Classical.decPred (fun Q' : Finset (Fin n) =>
        ∃ j : Fin z, IsTemplateCompatible (r := r) M f T piMap j Q')
      let Mstar := activated.filter (fun Q' =>
        ∃ j : Fin z, IsTemplateCompatible (r := r) M f T piMap j Q')
      let Gstar := Mstar.biUnion (cliqueEdges r)
      IsKrqDecomp q r Gstar Mstar

theorem prove_claim_5 : claim_5 := by
  intro q r n p z _ _ _ _ _ K _ _ _ M hM f hf T piMap hpi activated hact
  letI := Classical.decPred (fun Q' : Finset (Fin n) =>
    ∃ j : Fin z, IsTemplateCompatible (r := r) M f T piMap j Q')
  let Mstar := activated.filter (fun Q' =>
    ∃ j : Fin z, IsTemplateCompatible (r := r) M f T piMap j Q')
  let Gstar := Mstar.biUnion (cliqueEdges r)
  refine ⟨?_, ?_⟩
  · intro Q' hQ'
    exact ⟨hact Q' (Finset.mem_filter.mp hQ').1,
      Finset.subset_biUnion_of_mem (cliqueEdges r) hQ'⟩
  · intro e he
    obtain ⟨Q₁, hQ₁, heQ₁⟩ := Finset.mem_biUnion.mp he
    refine ⟨Q₁, ⟨hQ₁, heQ₁⟩, ?_⟩
    rintro Q₂ ⟨hQ₂, heQ₂⟩
    obtain ⟨j₁, φ₁, hφ₁img, hφ₁e, y₁, hy₁⟩ := (Finset.mem_filter.mp hQ₁).2
    obtain ⟨j₂, φ₂, hφ₂img, hφ₂e, y₂, hy₂⟩ := (Finset.mem_filter.mp hQ₂).2
    have hj : j₁ = j₂ := by
      have h1 := (hφ₁e e heQ₁).1
      have h2 := (hφ₂e e heQ₂).1
      exact h1.symm.trans h2
    subst hj
    let I : Finset (Fin q) := e.attach.image (piMap e)
    have hI : I.card = r := by
      rw [Finset.card_image_of_injective _ (hpi e), Finset.card_attach,
        (Finset.mem_powersetCard.mp heQ₁).2]
    have hagreeI : ∀ i ∈ I, φ₁ i = φ₂ i := by
      intro i hi
      obtain ⟨⟨x, hxe⟩, _, hpi_x⟩ := Finset.mem_image.mp hi
      have hxQ₁ : x ∈ Q₁ := (Finset.mem_powersetCard.mp heQ₁).1 hxe
      have hxQ₂ : x ∈ Q₂ := (Finset.mem_powersetCard.mp heQ₂).1 hxe
      rw [← hφ₁img] at hxQ₁
      rw [← hφ₂img] at hxQ₂
      obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp hxQ₁
      obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp hxQ₂
      have h1 : piMap e ⟨φ₁ i₁, hi₁.symm ▸ hxe⟩ = i₁ := (hφ₁e e heQ₁).2.2 i₁ (hi₁.symm ▸ hxe)
      have h2 : piMap e ⟨φ₂ i₂, hi₂.symm ▸ hxe⟩ = i₂ := (hφ₂e e heQ₂).2.2 i₂ (hi₂.symm ▸ hxe)
      have hi1eq : i₁ = i := by
        rw [← h1, ← hpi_x]
        congr 1
        exact Subtype.ext hi₁
      have hi2eq : i₂ = i := by
        rw [← h2, ← hpi_x]
        congr 1
        exact Subtype.ext hi₂
      calc φ₁ i = φ₁ i₁ := by rw [hi1eq]
        _ = x := hi₁
        _ = φ₂ i₂ := hi₂.symm
        _ = φ₂ i := by rw [hi2eq]
    have hsubEq : ((submatrixRows M I hI).map (algebraMap (ZMod p) K)).mulVec y₁ =
        ((submatrixRows M I hI).map (algebraMap (ZMod p) K)).mulVec y₂ := by
      funext k
      let idx := (equivFinOfCard I hI).symm k
      have hL : (((submatrixRows M I hI).map (algebraMap (ZMod p) K)).mulVec y₁) k =
          f j₁ (φ₁ idx.1) := by
        rw [hy₁ idx.1]
        simp [submatrixRows, Matrix.mulVec, dotProduct, idx]
      have hR : (((submatrixRows M I hI).map (algebraMap (ZMod p) K)).mulVec y₂) k =
          f j₁ (φ₂ idx.1) := by
        rw [hy₂ idx.1]
        simp [submatrixRows, Matrix.mulVec, dotProduct, idx]
      rw [hL, hR, hagreeI idx.1 idx.2]
    have hy : y₁ = y₂ := by
      have := congrArg (((submatrixRows M I hI)⁻¹.map (algebraMap (ZMod p) K)).mulVec) hsubEq
      simpa [map_submatrixRows_mulVec_inv hM I hI] using this
    have hφeq : ∀ i : Fin q, φ₁ i = φ₂ i := by
      intro i
      apply hf j₁
      rw [hy₁ i, hy₂ i, hy]
    rw [← hφ₂img, ← hφ₁img]
    ext x
    simp [hφeq]

def IsILine {q : ℕ} {K : Type*} [Field K]
    (I : Finset (Fin q)) (L : Set ({i // i ∈ I} → K)) : Prop :=
  ∃ u v : {i // i ∈ I} → K, u ≠ 0 ∧ v ≠ 0 ∧ L = {w | ∃ c : K, w = u + c • v}

def edgeInSubset {q n : ℕ} {K : Type*}
    (fj : Fin n → K) (piMap : ∀ e : Finset (Fin n), {x // x ∈ e} → Fin q)
    (I : Finset (Fin q)) (S : Set ({i // i ∈ I} → K)) (e : Finset (Fin n)) : Prop :=
  e.attach.image (piMap e) = I ∧
  ∃ v : {i // i ∈ I} → K, v ∈ S ∧
    ∀ x : {x // x ∈ e}, ∀ hi : piMap e x ∈ I, v ⟨piMap e x, hi⟩ = fj x.1

noncomputable def edgesInSubset {q n : ℕ} {K : Type*}
    (J : Finset (Finset (Fin n))) (Gj : Finset (Finset (Fin n)))
    (fj : Fin n → K) (piMap : ∀ e : Finset (Fin n), {x // x ∈ e} → Fin q)
    (I : Finset (Fin q)) (S : Set ({i // i ∈ I} → K)) : Finset (Finset (Fin n)) :=
  letI := Classical.decPred (edgeInSubset fj piMap I S)
  (J ∩ Gj).filter (edgeInSubset fj piMap I S)

def IsLinearlyBounded {q r n a p z : ℕ} {K : Type*} [Field K]
    (f : Fin z → Fin n → K) (piMap : ∀ e : Finset (Fin n), {x // x ∈ e} → Fin q)
    (Gstar : Fin z → Finset (Finset (Fin n)))
    (J : Finset (Finset (Fin n))) (θ : ℝ) : Prop :=
  ∀ (j : Fin z) (I : Finset (Fin q)) (L : Set ({i // i ∈ I} → K)),
    I.card = r → IsILine I L →
    ((edgesInSubset J (Gstar j) (f j) piMap I L).card : ℝ) ≤ θ * ((p ^ a : ℕ) : ℝ)

/-- Lemma 4.4 (linear boundedness on affine subspaces of dimension >= 1). -/
def claim_6 : Prop :=
  ∀ (q r n a p z : ℕ), 1 ≤ r → r < q →
    Nat.Prime p → 1 ≤ a →
    ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K],
    Module.finrank (ZMod p) K = a →
    ∀ (f : Fin z → Fin n → K)
      (piMap : ∀ e : Finset (Fin n), {x // x ∈ e} → Fin q)
      (Gstar : Fin z → Finset (Finset (Fin n)))
      (J : Finset (Finset (Fin n))) (θ : ℝ),
    IsLinearlyBounded (r := r) (a := a) (p := p) f piMap Gstar J θ →
    ∀ (j : Fin z) (I : Finset (Fin q)), I.card = r →
    ∀ (A : AffineSubspace K ({i // i ∈ I} → K)),
      (A : Set ({i // i ∈ I} → K)).Nonempty →
      1 ≤ Module.finrank K A.direction →
      letI := Fintype.ofFinite A
      ((edgesInSubset J (Gstar j) (f j) piMap I (A : Set _)).card : ℝ) ≤
        θ * (Fintype.card A : ℝ)

theorem prove_claim_6 : claim_6 := by
  intro q r n a p z _ _ hp _ K _ _ _ hKrank f piMap Gstar J θ hlin j I hI A hAne hAdim
  haveI : Fact p.Prime := ⟨hp⟩
  have hKcard : Fintype.card K = p ^ a := by
    have h := Module.card_eq_pow_finrank (K := ZMod p) (V := K)
    rw [ZMod.card, hKrank] at h
    exact h
  obtain ⟨p₀, hp₀⟩ := hAne
  have hv₀_ex : ∃ v₀ : {i // i ∈ I} → K, v₀ ∈ A.direction ∧ v₀ ≠ 0 := by
    by_contra hnone
    push_neg at hnone
    have hbot : A.direction = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      exact hnone v hv
    rw [hbot, finrank_bot] at hAdim
    omega
  obtain ⟨v₀, hv₀dir, hv₀ne⟩ := hv₀_ex
  let L₀ : Submodule K A.direction := Submodule.span K {⟨v₀, hv₀dir⟩}
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl L₀
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite U
  let lineOf : U → Set ({i // i ∈ I} → K) := fun u => {w | ∃ c : K, w = p₀ + u.1.1 + c • v₀}
  have hline_is : ∀ u : U, IsILine I (lineOf u) := by
    intro u
    by_cases hu : p₀ + u.1.1 = 0
    · refine ⟨v₀, v₀, hv₀ne, hv₀ne, ?_⟩
      ext w
      simp only [lineOf, hu, zero_add, Set.mem_setOf_eq]
      constructor
      · rintro ⟨c, rfl⟩
        refine ⟨c - 1, ?_⟩
        rw [sub_smul, one_smul, add_sub_cancel]
      · rintro ⟨c, rfl⟩
        refine ⟨1 + c, ?_⟩
        rw [add_smul, one_smul]
    · exact ⟨p₀ + u.1.1, v₀, hu, hv₀ne, rfl⟩
  have hcov : edgesInSubset J (Gstar j) (f j) piMap I (A : Set _) ⊆
      Finset.univ.biUnion (fun u : U => edgesInSubset J (Gstar j) (f j) piMap I (lineOf u)) := by
    intro e he
    simp only [edgesInSubset, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and] at he ⊢
    rcases he with ⟨heJG, hpiI, v, hvA, hvEq⟩
    have hdiff : v - p₀ ∈ A.direction := AffineSubspace.vsub_mem_direction hvA hp₀
    have hmem : (⟨v - p₀, hdiff⟩ : A.direction) ∈ L₀ ⊔ U := by
      rw [hU.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at hmem
    obtain ⟨l, hl, u, hu, hlu⟩ := hmem
    rw [Submodule.mem_span_singleton] at hl
    obtain ⟨c, hc⟩ := hl
    refine ⟨⟨u, hu⟩, heJG, hpiI, v, ?_, hvEq⟩
    refine ⟨c, ?_⟩
    have hval := congrArg Subtype.val hlu
    simp only [Submodule.coe_add] at hval
    have hcval := congrArg Subtype.val hc
    simp only [SetLike.val_smul] at hcval
    rw [← hcval] at hval
    calc v = p₀ + (v - p₀) := by abel
      _ = p₀ + (c • v₀ + u.1) := by rw [← hval]
      _ = p₀ + u.1 + c • v₀ := by abel
  have hcard_bi : (Fintype.card A : ℕ) = Fintype.card U * p ^ a := by
    rw [← hKcard, ← Fintype.card_prod]
    symm
    let fwd : U × K → A := fun uc =>
      ⟨p₀ + uc.1.1.1 + uc.2 • v₀, by
        have hdir : uc.1.1.1 + uc.2 • v₀ ∈ A.direction :=
          Submodule.add_mem _ uc.1.1.2 (Submodule.smul_mem _ _ hv₀dir)
        have := AffineSubspace.vadd_mem_of_mem_direction hdir hp₀
        simpa [vadd_eq_add, add_comm, add_left_comm, add_assoc] using this⟩
    have hbij : Function.Bijective fwd := by
      constructor
      · rintro ⟨u₁, c₁⟩ ⟨u₂, c₂⟩ hEq
        have hval : p₀ + u₁.1.1 + c₁ • v₀ = p₀ + u₂.1.1 + c₂ • v₀ := congrArg Subtype.val hEq
        have hsub : (c₁ - c₂) • (⟨v₀, hv₀dir⟩ : A.direction) = u₂.1 - u₁.1 := by
          apply Subtype.ext
          simp only [SetLike.val_smul, Submodule.coe_sub, sub_smul]
          have h1 : u₁.1.1 + c₁ • v₀ = u₂.1.1 + c₂ • v₀ := by
            have := add_left_cancel (a := p₀) (by simpa [add_assoc] using hval)
            exact this
          calc c₁ • v₀ - c₂ • v₀ = (u₁.1.1 + c₁ • v₀) - u₁.1.1 - c₂ • v₀ := by abel
            _ = (u₂.1.1 + c₂ • v₀) - u₁.1.1 - c₂ • v₀ := by rw [h1]
            _ = u₂.1.1 - u₁.1.1 := by abel
        have hL : (c₁ - c₂) • (⟨v₀, hv₀dir⟩ : A.direction) ∈ L₀ :=
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
        have hUmem : (c₁ - c₂) • (⟨v₀, hv₀dir⟩ : A.direction) ∈ U := by
          rw [hsub]; exact Submodule.sub_mem _ u₂.2 u₁.2
        have hz : (c₁ - c₂) • (⟨v₀, hv₀dir⟩ : A.direction) = 0 :=
          (Submodule.disjoint_def.mp hU.disjoint) _ hL hUmem
        have hu : u₁ = u₂ := Subtype.ext (sub_eq_zero.mp (hsub.symm.trans hz)).symm
        have hc : c₁ = c₂ := by
          have hz' : (c₁ - c₂) • v₀ = 0 := by simpa using congrArg Subtype.val hz
          exact sub_eq_zero.mp ((smul_eq_zero.mp hz').resolve_right hv₀ne)
        exact Prod.ext hu hc
      · rintro ⟨x, hxA⟩
        have hdiff : x - p₀ ∈ A.direction := AffineSubspace.vsub_mem_direction hxA hp₀
        have hmem : (⟨x - p₀, hdiff⟩ : A.direction) ∈ L₀ ⊔ U := by
          rw [hU.sup_eq_top]; trivial
        obtain ⟨l, hl, u, hu, hlu⟩ := Submodule.mem_sup.mp hmem
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hl
        refine ⟨(⟨u, hu⟩, c), Subtype.ext ?_⟩
        have h1 := congrArg Subtype.val hlu
        have h2 := congrArg Subtype.val hc
        simp only [Submodule.coe_add, SetLike.val_smul] at h1 h2
        calc p₀ + u.1 + c • v₀ = p₀ + (l.1 + u.1) := by rw [← h2]; abel
          _ = p₀ + (x - p₀) := by rw [h1]
          _ = x := by abel
    exact Fintype.card_of_bijective hbij
  have hle_nat : (edgesInSubset J (Gstar j) (f j) piMap I (A : Set _)).card ≤
      ∑ u : U, (edgesInSubset J (Gstar j) (f j) piMap I (lineOf u)).card :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  calc ((edgesInSubset J (Gstar j) (f j) piMap I (A : Set _)).card : ℝ)
      ≤ ∑ u : U, ((edgesInSubset J (Gstar j) (f j) piMap I (lineOf u)).card : ℝ) := by
        exact_mod_cast hle_nat
    _ ≤ ∑ _u : U, (θ * ((p ^ a : ℕ) : ℝ)) := by
        apply Finset.sum_le_sum
        intro u _
        exact hlin j I (lineOf u) hI (hline_is u)
    _ = ((Fintype.card U : ℕ) : ℝ) * (θ * ((p ^ a : ℕ) : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = θ * (Fintype.card A : ℝ) := by
        rw [hcard_bi]
        push_cast
        ring

-- ============================================================================
-- Part 3: Section 5 (Shadows, Octahedra, Graver-Jurkat-Wilson, Thin, Decode)
-- ============================================================================

abbrev KGraphVec (r n : ℕ) := {e : Finset (Fin n) // e.card = r} → ℤ

def shadow (r s n : ℕ) (J : KGraphVec s n) : KGraphVec r n :=
  fun e => ∑ f : {f : Finset (Fin n) // f.card = s}, if e.1 ⊆ f.1 then J f else 0

def IsKrqDivisibleZ (q r n : ℕ) (J : KGraphVec r n) : Prop :=
  ∀ i : ℕ, i ≤ r → ∀ f : Finset (Fin n), f.card = i →
    (Nat.choose (q - i) (r - i) : ℤ) ∣
      ∑ e : {e : Finset (Fin n) // e.card = r}, if f ⊆ e.1 then J e else 0

def IsNull (j n : ℕ) (J : KGraphVec j n) : Prop :=
  ∀ f : Finset (Fin n), f.card = j - 1 →
    (∑ e : {e : Finset (Fin n) // e.card = j}, if f ⊆ e.1 then J e else 0) = 0

def octEdge {j n : ℕ} (φ : Fin j × Bool ↪ Fin n) (x : Fin j → Bool) : Finset (Fin n) :=
  Finset.univ.image (fun i : Fin j => φ (i, x i))

def octSign {j : ℕ} (x : Fin j → Bool) : ℤ :=
  (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin j => x i = true)).card

def octVec (j n : ℕ) (φ : Fin j × Bool ↪ Fin n) : KGraphVec j n :=
  fun e => ∑ x : Fin j → Bool, if octEdge φ x = e.1 then octSign x else 0

def octExtend (q j n : ℕ) (φ : Fin j × Bool ↪ Fin n) (Y : Finset (Fin n)) : KGraphVec q n :=
  fun Q' => ∑ x : Fin j → Bool, if octEdge φ x ∪ Y = Q'.1 then octSign x else 0

def cyclicShift {n : ℕ} (x : Fin n) (k : ℕ) : Fin n :=
  ⟨(x.1 + k) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos x).ne')⟩

def IsThinOct {j n : ℕ} (φ : Fin j × Bool ↪ Fin n) : Prop :=
  ∃ α : Fin j → ℕ, ∀ i : Fin j, 1 ≤ α i ∧ α i ≤ 2 * j ∧
    φ (i, true) = cyclicShift (φ (i, false)) (α i)

lemma shadow_add (r s n : ℕ) (J₁ J₂ : KGraphVec s n) :
    shadow r s n (J₁ + J₂) = shadow r s n J₁ + shadow r s n J₂ := by
  funext e
  simp only [shadow, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  split_ifs <;> ring

lemma shadow_sub (r s n : ℕ) (J₁ J₂ : KGraphVec s n) :
    shadow r s n (J₁ - J₂) = shadow r s n J₁ - shadow r s n J₂ := by
  funext e
  simp only [shadow, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro f _
  split_ifs <;> ring

lemma shadow_smul (r s n : ℕ) (c : ℤ) (J : KGraphVec s n) :
    shadow r s n (c • J) = c • shadow r s n J := by
  funext e
  simp only [shadow, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  split_ifs <;> ring

lemma shadow_zero (r s n : ℕ) : shadow r s n 0 = 0 := by
  funext e
  simp [shadow]

lemma shadow_self (r n : ℕ) (J : KGraphVec r n) : shadow r r n J = J := by
  funext e
  simp only [shadow]
  rw [Finset.sum_eq_single e]
  · simp
  · intro f _ hfe
    rw [if_neg]
    intro hsub
    exact hfe (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [f.2, e.2])).symm)
  · intro he; exact absurd (Finset.mem_univ e) he

lemma card_between_subsets {n j r q : ℕ} (hjr : j ≤ r) (hrq : r ≤ q)
    (e Q' : Finset (Fin n)) (he : e.card = j) (hQ : Q'.card = q) (hsub : e ⊆ Q') :
    (Finset.univ.filter (fun f : {f : Finset (Fin n) // f.card = r} => e ⊆ f.1 ∧ f.1 ⊆ Q')).card =
      Nat.choose (q - j) (r - j) := by
  have hcard_diff : (Q' \ e).card = q - j := by
    rw [Finset.card_sdiff_of_subset hsub, hQ, he]
  rw [← hcard_diff, ← Finset.card_powersetCard (r - j) (Q' \ e)]
  refine Finset.card_bij (fun f _ => f.1 \ e) ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff hf.2 (Finset.Subset.refl e), ?_⟩
    rw [Finset.card_sdiff_of_subset hf.1, f.2, he]
  · intro f₁ hf₁ f₂ hf₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
    apply Subtype.ext
    rw [← Finset.union_sdiff_of_subset hf₁.1, ← Finset.union_sdiff_of_subset hf₂.1, hEq]
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    have hdisj : Disjoint e T := Disjoint.mono_right hT.1 disjoint_sdiff_self_right
    have hcard : (e ∪ T).card = r := by
      rw [Finset.card_union_of_disjoint hdisj, he, hT.2]
      omega
    refine ⟨⟨e ∪ T, hcard⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Finset.subset_union_left, Finset.union_subset hsub (hT.1.trans Finset.sdiff_subset)⟩
    · exact Finset.union_sdiff_cancel_left hdisj

lemma shadow_comp (j r q n : ℕ) (hjr : j ≤ r) (hrq : r ≤ q) (Φ : KGraphVec q n) :
    shadow j r n (shadow r q n Φ) = (Nat.choose (q - j) (r - j) : ℤ) • shadow j q n Φ := by
  funext e
  simp only [shadow, Pi.smul_apply, smul_eq_mul]
  trans ∑ f : {f : Finset (Fin n) // f.card = r},
      ∑ Q' : {Q' : Finset (Fin n) // Q'.card = q},
        if e.1 ⊆ f.1 ∧ f.1 ⊆ Q'.1 then Φ Q' else 0
  · apply Finset.sum_congr rfl
    intro f _
    by_cases hef : e.1 ⊆ f.1
    · simp [hef]
    · simp [hef]
  · rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Q' _
    by_cases heQ : e.1 ⊆ Q'.1
    · rw [if_pos heQ]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        card_between_subsets hjr hrq e.1 Q'.1 e.2 Q'.2 heQ]
    · rw [if_neg heQ, mul_zero]
      apply Finset.sum_eq_zero
      intro f _
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact heQ (h1.trans h2)

lemma shadow_isKrqDivisibleZ (q r n : ℕ) (hrq : r ≤ q) (Φ : KGraphVec q n) :
    IsKrqDivisibleZ q r n (shadow r q n Φ) := by
  intro i hi f hf
  have h := congrFun (shadow_comp i r q n hi hrq Φ) ⟨f, hf⟩
  simpa [shadow, Pi.smul_apply, smul_eq_mul] using ⟨shadow i q n Φ ⟨f, hf⟩, h⟩

lemma octEdge_card {j n : ℕ} (φ : Fin j × Bool ↪ Fin n) (x : Fin j → Bool) :
    (octEdge φ x).card = j := by
  unfold octEdge
  rw [Finset.card_image_of_injective]
  · simp
  · intro i₁ i₂ hEq
    exact congrArg Prod.fst (φ.injective hEq)

lemma octEdge_inj {j n : ℕ} (φ : Fin j × Bool ↪ Fin n) {x y : Fin j → Bool}
    (h : octEdge φ x = octEdge φ y) : x = y := by
  funext i
  have hmem : φ (i, x i) ∈ octEdge φ y := by
    rw [← h]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
  have hpair := φ.injective hk
  have hki : k = i := congrArg Prod.fst hpair
  subst hki
  exact (congrArg Prod.snd hpair).symm

lemma octSign_update_not {j : ℕ} (x : Fin j → Bool) (i₀ : Fin j) :
    octSign (Function.update x i₀ (!x i₀)) = - octSign x := by
  unfold octSign
  let S := Finset.univ.filter (fun i : Fin j => x i = true)
  let S' := Finset.univ.filter (fun i : Fin j => Function.update x i₀ (!x i₀) i = true)
  change (-1 : ℤ) ^ S'.card = -((-1 : ℤ) ^ S.card)
  cases hx : x i₀
  · have hS' : S' = insert i₀ S := by
      ext i
      simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hi : i = i₀
      · subst hi; simp [hx]
      · simp [Function.update_of_ne hi, hi]
    have hnot : i₀ ∉ S := by simp [S, hx]
    rw [hS', Finset.card_insert_of_notMem hnot, pow_succ]
    ring
  · have hS : S = insert i₀ S' := by
      ext i
      simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hi : i = i₀
      · subst hi; simp [hx]
      · simp [Function.update_of_ne hi, hi]
    have hnot : i₀ ∉ S' := by simp [S', hx]
    rw [hS, Finset.card_insert_of_notMem hnot, pow_succ]
    ring

lemma sum_octSign_eq_zero_of_flip {j : ℕ} (P : (Fin j → Bool) → Prop) [DecidablePred P]
    (i₀ : Fin j) (hinv : ∀ x, P (Function.update x i₀ (!x i₀)) ↔ P x) :
    ∑ x : Fin j → Bool, (if P x then octSign x else 0) = 0 := by
  let flip : (Fin j → Bool) ≃ (Fin j → Bool) :=
    { toFun := fun x => Function.update x i₀ (!x i₀)
      invFun := fun x => Function.update x i₀ (!x i₀)
      left_inv := fun x => by
        funext i
        by_cases hi : i = i₀
        · subst hi; simp
        · simp [Function.update_of_ne hi]
      right_inv := fun x => by
        funext i
        by_cases hi : i = i₀
        · subst hi; simp
        · simp [Function.update_of_ne hi] }
  have hsum : ∑ x : Fin j → Bool, (if P x then octSign x else 0) =
      - ∑ x : Fin j → Bool, (if P x then octSign x else 0) := by
    conv_lhs => rw [← Equiv.sum_comp flip]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    change (if P (Function.update x i₀ (!x i₀)) then octSign (Function.update x i₀ (!x i₀)) else 0) =
      -(if P x then octSign x else 0)
    rw [if_congr (hinv x) rfl rfl, octSign_update_not]
    split_ifs <;> ring
  omega

/-- Lemma 5.6 (j-shadow of extended j-octahedron). -/
def claim_9 : Prop :=
  ∀ (q j n : ℕ), 1 ≤ j → j ≤ q →
    ∀ (φ : Fin j × Bool ↪ Fin n) (Y : Finset (Fin n)),
      Y.card = q - j → Disjoint Y (Finset.univ.image φ) →
      shadow j q n (octExtend q j n φ Y) = octVec j n φ

theorem prove_claim_9 : claim_9 := by
  intro q j n _ hjq φ Y hY hdisj
  funext e
  have hstep : shadow j q n (octExtend q j n φ Y) e =
      ∑ x : Fin j → Bool, if e.1 ⊆ octEdge φ x ∪ Y then octSign x else 0 := by
    simp only [shadow, octExtend]
    trans ∑ Q' : {Q' : Finset (Fin n) // Q'.card = q},
        ∑ x : Fin j → Bool, if e.1 ⊆ Q'.1 ∧ octEdge φ x ∪ Y = Q'.1 then octSign x else 0
    · apply Finset.sum_congr rfl
      intro Q' _
      by_cases heQ : e.1 ⊆ Q'.1
      · simp [heQ]
      · simp [heQ]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      have hdisj_x : Disjoint (octEdge φ x) Y := by
        refine Disjoint.mono_left ?_ hdisj.symm
        intro v hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_image_of_mem φ (Finset.mem_univ _)
      have hcard_x : (octEdge φ x ∪ Y).card = q := by
        rw [Finset.card_union_of_disjoint hdisj_x, octEdge_card φ x, hY]
        omega
      let Qx : {Q' : Finset (Fin n) // Q'.card = q} := ⟨octEdge φ x ∪ Y, hcard_x⟩
      rw [Finset.sum_eq_single Qx]
      · simp [Qx]
      · intro Q' _ hne
        rw [if_neg]
        rintro ⟨_, hEq⟩
        exact hne (Subtype.ext hEq.symm)
      · intro h; exact absurd (Finset.mem_univ Qx) h
  rw [hstep]
  by_cases hex : ∃ x₀ : Fin j → Bool, octEdge φ x₀ = e.1
  · obtain ⟨x₀, hx₀⟩ := hex
    have hiff : ∀ x : Fin j → Bool, e.1 ⊆ octEdge φ x ∪ Y ↔ x = x₀ := by
      intro x
      constructor
      · intro hsub
        have hsub' : octEdge φ x₀ ⊆ octEdge φ x := by
          intro v hv
          have hvU : v ∈ octEdge φ x ∪ Y := hsub (hx₀ ▸ hv)
          rcases Finset.mem_union.mp hvU with hvx | hvY
          · exact hvx
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
            exact absurd (Finset.mem_image_of_mem φ (Finset.mem_univ _))
              (Finset.disjoint_left.mp hdisj hvY)
        have hEq : octEdge φ x₀ = octEdge φ x :=
          Finset.eq_of_subset_of_card_le hsub' (by rw [octEdge_card, octEdge_card])
        exact (octEdge_inj φ hEq).symm
      · rintro rfl
        rw [← hx₀]
        exact Finset.subset_union_left
    unfold octVec
    apply Finset.sum_congr rfl
    intro x _
    rw [if_congr (hiff x) rfl rfl]
    by_cases hxx : x = x₀
    · subst hxx; simp [hx₀]
    · rw [if_neg hxx, if_neg]
      intro hEq
      exact hxx (octEdge_inj φ (hEq.trans hx₀.symm))
  · have hR : octVec j n φ e = 0 := by
      unfold octVec
      apply Finset.sum_eq_zero
      intro x _
      rw [if_neg]
      intro hEq
      exact hex ⟨x, hEq⟩
    rw [hR]
    by_cases hsome : ∃ x₁ : Fin j → Bool, e.1 ⊆ octEdge φ x₁ ∪ Y
    · obtain ⟨x₁, hx₁⟩ := hsome
      have hi₀_ex : ∃ i₀ : Fin j, φ (i₀, false) ∉ e.1 ∧ φ (i₀, true) ∉ e.1 := by
        have hnotall : ¬ ∀ i : Fin j, φ (i, x₁ i) ∈ e.1 := by
          intro hall
          have hsub : octEdge φ x₁ ⊆ e.1 := by
            intro v hv
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
            exact hall i
          have hEq : octEdge φ x₁ = e.1 :=
            Finset.eq_of_subset_of_card_le hsub (by rw [e.2, octEdge_card])
          exact hex ⟨x₁, hEq⟩
        push_neg at hnotall
        obtain ⟨i₀, hi₀⟩ := hnotall
        have hnotother : φ (i₀, !x₁ i₀) ∉ e.1 := by
          intro hmem
          rcases Finset.mem_union.mp (hx₁ hmem) with h1 | h2
          · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h1
            have hpair := φ.injective hk
            have hki : k = i₀ := congrArg Prod.fst hpair
            subst hki
            have hb : x₁ k = !x₁ k := congrArg Prod.snd hpair
            cases hxk : x₁ k <;> simp [hxk] at hb
          · exact Finset.disjoint_left.mp hdisj h2 (Finset.mem_image_of_mem φ (Finset.mem_univ _))
        cases hxi : x₁ i₀
        · rw [hxi] at hi₀ hnotother
          exact ⟨i₀, hi₀, by simpa using hnotother⟩
        · rw [hxi] at hi₀ hnotother
          exact ⟨i₀, by simpa using hnotother, hi₀⟩
      obtain ⟨i₀, hnf, hnt⟩ := hi₀_ex
      apply sum_octSign_eq_zero_of_flip (fun x => e.1 ⊆ octEdge φ x ∪ Y) i₀
      intro x
      constructor <;> intro hsub v hv
      · have hv' := hsub hv
        rcases Finset.mem_union.mp hv' with h1 | h2
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
          by_cases hi : i = i₀
          · subst hi
            rw [Function.update_self] at hv
            cases hxb : x i <;> simp [hxb] at hv
            · exact absurd hv hnt
            · exact absurd hv hnf
          · rw [Function.update_of_ne hi]
            exact Finset.mem_union_left Y (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        · exact Finset.mem_union_right _ h2
      · have hv' := hsub hv
        rcases Finset.mem_union.mp hv' with h1 | h2
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
          by_cases hi : i = i₀
          · subst hi
            cases hxb : x i <;> simp [hxb] at hv
            · exact absurd hv hnf
            · exact absurd hv hnt
          · refine Finset.mem_union_left Y ?_
            rw [← Function.update_of_ne hi (!x i₀) x]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        · exact Finset.mem_union_right _ h2
    · push_neg at hsome
      apply Finset.sum_eq_zero
      intro x _
      rw [if_neg (hsome x)]

lemma octVec_isNull (j n : ℕ) (hj : 1 ≤ j) (φ : Fin j × Bool ↪ Fin n) :
    IsNull j n (octVec j n φ) := by
  intro f hf
  have hstep : ∑ e : {e : Finset (Fin n) // e.card = j}, (if f ⊆ e.1 then octVec j n φ e else 0) =
      ∑ x : Fin j → Bool, if f ⊆ octEdge φ x then octSign x else 0 := by
    simp only [octVec]
    trans ∑ e : {e : Finset (Fin n) // e.card = j},
        ∑ x : Fin j → Bool, if f ⊆ e.1 ∧ octEdge φ x = e.1 then octSign x else 0
    · apply Finset.sum_congr rfl
      intro e _
      by_cases hfe : f ⊆ e.1 <;> simp [hfe]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      let ex : {e : Finset (Fin n) // e.card = j} := ⟨octEdge φ x, octEdge_card φ x⟩
      rw [Finset.sum_eq_single ex]
      · simp [ex]
      · intro e _ hne
        rw [if_neg]
        rintro ⟨_, hEq⟩
        exact hne (Subtype.ext hEq.symm)
      · intro h; exact absurd (Finset.mem_univ ex) h
  rw [hstep]
  by_cases hsome : ∃ x₁ : Fin j → Bool, f ⊆ octEdge φ x₁
  · obtain ⟨x₁, hx₁⟩ := hsome
    have hnotall : ¬ ∀ i : Fin j, φ (i, x₁ i) ∈ f := by
      intro hall
      have hsub : octEdge φ x₁ ⊆ f := by
        intro v hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
        exact hall i
      have hle := Finset.card_le_card hsub
      rw [octEdge_card, hf] at hle
      omega
    push_neg at hnotall
    obtain ⟨i₀, hi₀⟩ := hnotall
    have hnotother : φ (i₀, !x₁ i₀) ∉ f := by
      intro hmem
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hx₁ hmem)
      have hpair := φ.injective hk
      have hki : k = i₀ := congrArg Prod.fst hpair
      subst hki
      have hb : x₁ k = !x₁ k := congrArg Prod.snd hpair
      cases hxk : x₁ k <;> simp [hxk] at hb
    have hnf : φ (i₀, false) ∉ f := by
      cases hxi : x₁ i₀
      · simpa [hxi] using hi₀
      · simpa [hxi] using hnotother
    have hnt : φ (i₀, true) ∉ f := by
      cases hxi : x₁ i₀
      · simpa [hxi] using hnotother
      · simpa [hxi] using hi₀
    apply sum_octSign_eq_zero_of_flip (fun x => f ⊆ octEdge φ x) i₀
    intro x
    constructor <;> intro hsub v hv
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hsub hv)
      by_cases hi : i = i₀
      · subst hi
        rw [Function.update_self] at hv
        cases hxb : x i <;> simp [hxb] at hv
        · exact absurd hv hnt
        · exact absurd hv hnf
      · rw [Function.update_of_ne hi]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hsub hv)
      by_cases hi : i = i₀
      · subst hi
        cases hxb : x i <;> simp [hxb] at hv
        · exact absurd hv hnf
        · exact absurd hv hnt
      · rw [← Function.update_of_ne hi (!x i₀) x]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · push_neg at hsome
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg (hsome x)]

lemma isNull_sum_smaller {j n : ℕ} (hj : 1 ≤ j) {J : KGraphVec j n} (hJ : IsNull j n J) :
    ∀ k : ℕ, k ≤ j - 1 → ∀ S : Finset (Fin n), S.card = k →
      ∑ e : {e : Finset (Fin n) // e.card = j}, (if S ⊆ e.1 then J e else 0) = 0 := by
  intro k hk
  have hd : ∀ d : ℕ, d ≤ j - 1 → ∀ S : Finset (Fin n), S.card = (j - 1) - d →
      ∑ e : {e : Finset (Fin n) // e.card = j}, (if S ⊆ e.1 then J e else 0) = 0 := by
    intro d
    induction d with
    | zero =>
      intro _ S hS
      exact hJ S (by simpa using hS)
    | succ d ih =>
      intro hd' S hS
      have hsum0 : ∑ v ∈ Finset.univ \ S,
          ∑ e : {e : Finset (Fin n) // e.card = j}, (if insert v S ⊆ e.1 then J e else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro v hv
        have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
        apply ih (by omega) (insert v S)
        rw [Finset.card_insert_of_notMem hvS, hS]
        omega
      have hswap : ∑ v ∈ Finset.univ \ S,
          ∑ e : {e : Finset (Fin n) // e.card = j}, (if insert v S ⊆ e.1 then J e else 0) =
          ((j - S.card : ℕ) : ℤ) *
            ∑ e : {e : Finset (Fin n) // e.card = j}, (if S ⊆ e.1 then J e else 0) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        by_cases hSe : S ⊆ e.1
        · rw [if_pos hSe]
          have hfilt : (Finset.univ \ S).filter (fun v => insert v S ⊆ e.1) = e.1 \ S := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
              Finset.insert_subset_iff]
            tauto
          rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul,
            Finset.card_sdiff_of_subset hSe, e.2]
        · rw [if_neg hSe, mul_zero]
          apply Finset.sum_eq_zero
          intro v _
          rw [if_neg]
          intro h
          exact hSe ((Finset.subset_insert v S).trans h)
      rw [hswap] at hsum0
      have hpos : ((j - S.card : ℕ) : ℤ) ≠ 0 := by omega
      exact (mul_eq_zero.mp hsum0).resolve_left hpos
  have hspec := hd ((j - 1) - k) (by omega)
  intro S hS
  apply hspec S
  omega

lemma isNull_eq_zero_of_lt_two_mul {j n : ℕ} (hj : 1 ≤ j) (hn : n < 2 * j)
    {J : KGraphVec j n} (hJ : IsNull j n J) : J = 0 := by
  funext A
  have h1 : ∑ S ∈ A.1.powerset, (-1 : ℤ) ^ S.card *
      (∑ e : {e : Finset (Fin n) // e.card = j}, if S ⊆ e.1 then J e else 0) =
      (-1 : ℤ) ^ j * J A := by
    rw [Finset.sum_eq_single A.1]
    · rw [A.2]
      congr 1
      rw [Finset.sum_eq_single A]
      · simp
      · intro e _ heA
        rw [if_neg]
        intro hsub
        exact heA (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [e.2, A.2])).symm)
      · intro h; exact absurd (Finset.mem_univ A) h
    · intro S hS hSA
      have hsub : S ⊆ A.1 := Finset.mem_powerset.mp hS
      have hlt : S.card < j := by
        rw [← A.2]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hSA⟩)
      rw [isNull_sum_smaller hj hJ S.card (by omega) S rfl, mul_zero]
    · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl A.1)) h
  have h2 : ∑ S ∈ A.1.powerset, (-1 : ℤ) ^ S.card *
      (∑ e : {e : Finset (Fin n) // e.card = j}, if S ⊆ e.1 then J e else 0) = 0 := by
    trans ∑ S ∈ A.1.powerset, ∑ e : {e : Finset (Fin n) // e.card = j},
        if S ⊆ e.1 then (-1 : ℤ) ^ S.card * J e else 0
    · apply Finset.sum_congr rfl
      intro S _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> ring
    · rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro e _
      have hfilt : A.1.powerset.filter (fun S => S ⊆ e.1) = (A.1 ∩ e.1).powerset := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
      rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul]
      have hne : (A.1 ∩ e.1).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hdisj : Disjoint A.1 e.1 := Finset.disjoint_iff_inter_eq_empty.mpr hemp
        have hcard : (A.1 ∪ e.1).card ≤ n := by
          simpa using Finset.card_le_univ (A.1 ∪ e.1)
        rw [Finset.card_union_of_disjoint hdisj, A.2, e.2] at hcard
        omega
      have hzero : ∑ S ∈ (A.1 ∩ e.1).powerset, (-1 : ℤ) ^ S.card = 0 := by
        obtain ⟨v, hv⟩ := hne
        rw [← Finset.sum_filter_add_sum_filter_not (A.1 ∩ e.1).powerset (fun S => v ∈ S)]
        have hbij : ∑ S ∈ (A.1 ∩ e.1).powerset.filter (fun S => v ∈ S), (-1 : ℤ) ^ S.card =
            - ∑ S ∈ (A.1 ∩ e.1).powerset.filter (fun S => v ∉ S), (-1 : ℤ) ^ S.card := by
          rw [← Finset.sum_neg_distrib]
          symm
          refine Finset.sum_bij (fun S _ => insert v S) ?_ ?_ ?_ ?_
          · intro S hS
            simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
            exact ⟨Finset.insert_subset hv hS.1, Finset.mem_insert_self v S⟩
          · intro S₁ hS₁ S₂ hS₂ hEq
            have h1 : v ∉ S₁ := (Finset.mem_filter.mp hS₁).2
            have h2 : v ∉ S₂ := (Finset.mem_filter.mp hS₂).2
            rw [← Finset.erase_insert h1, ← Finset.erase_insert h2, hEq]
          · intro T hT
            simp only [Finset.mem_filter, Finset.mem_powerset] at hT
            refine ⟨T.erase v, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset v T).trans hT.1),
              Finset.notMem_erase v T⟩, Finset.insert_erase hT.2⟩
          · intro S hS
            have hnot : v ∉ S := (Finset.mem_filter.mp hS).2
            rw [Finset.card_insert_of_notMem hnot, pow_succ]
            ring
        rw [hbij, neg_add_cancel]
      rw [hzero, zero_mul]
  rw [h2] at h1
  have hpm : (-1 : ℤ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  exact (mul_eq_zero.mp h1.symm).resolve_left hpm

def pairEmb {n : ℕ} (v v₀ : Fin n) (hne : v ≠ v₀) : Fin 1 × Bool ↪ Fin n :=
  ⟨fun p => if p.2 then v₀ else v, by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ hEq
    have hi : i₁ = i₂ := Subsingleton.elim i₁ i₂
    subst hi
    cases b₁ <;> cases b₂
    · rfl
    · exact absurd hEq hne
    · exact absurd hEq.symm hne
    · rfl⟩

lemma card_preimage_castSucc {n : ℕ} (s : Finset (Fin (n + 1))) (h : Fin.last n ∉ s) :
    (s.preimage Fin.castSucc (Fin.castSucc_injective n).injOn).card = s.card := by
  have h1 : (s.preimage Fin.castSucc (Fin.castSucc_injective n).injOn).map Fin.castSuccEmb = s := by
    ext x
    by_cases hxl : x = Fin.last n
    · subst hxl; exact iff_of_false (by simp) h
    · obtain ⟨y, rfl⟩ := Fin.exists_castSucc_eq.mpr hxl
      simp [Finset.mem_map, Finset.mem_preimage]
  have h2 := congrArg Finset.card h1
  rwa [Finset.card_map] at h2

lemma octVec_pairEmb {n : ℕ} (v v₀ : Fin n) (hne : v ≠ v₀) (u : Fin n) :
    octVec 1 n (pairEmb v v₀ hne) ⟨{u}, Finset.card_singleton u⟩ =
      (if u = v then 1 else 0) - (if u = v₀ then 1 else 0) := by
  unfold octVec
  let f₀ : Fin 1 → Bool := fun _ => false
  let f₁ : Fin 1 → Bool := fun _ => true
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {f₀, f₁} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hx : x 0
    · left; funext i; fin_cases i; exact hx
    · right; funext i; fin_cases i; exact hx
  have hfne : f₀ ≠ f₁ := by
    intro h
    have := congrFun h 0
    simp [f₀, f₁] at this
  rw [huniv, Finset.sum_pair hfne]
  have he0 : octEdge (pairEmb v v₀ hne) f₀ = {v} := by
    ext z
    simp only [octEdge, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton,
      f₀, Fin.exists_fin_one]
    exact eq_comm
  have he1 : octEdge (pairEmb v v₀ hne) f₁ = {v₀} := by
    ext z
    simp only [octEdge, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton,
      f₁, Fin.exists_fin_one]
    exact eq_comm
  have hs0 : octSign f₀ = 1 := by
    unfold octSign
    have : (Finset.univ.filter (fun i : Fin 1 => f₀ i = true)) = ∅ := by
      ext i; simp [f₀]
    rw [this, Finset.card_empty]
    norm_num
  have hs1 : octSign f₁ = -1 := by
    unfold octSign
    have : (Finset.univ.filter (fun i : Fin 1 => f₁ i = true)) = Finset.univ := by
      ext i; simp [f₁]
    rw [this, Finset.card_univ, Fintype.card_fin]
    norm_num
  rw [he0, he1, hs0, hs1]
  have h1 : ({v} : Finset (Fin n)) = {u} ↔ u = v := by
    rw [Finset.singleton_inj]; exact eq_comm
  have h2 : ({v₀} : Finset (Fin n)) = {u} ↔ u = v₀ := by
    rw [Finset.singleton_inj]; exact eq_comm
  rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]
  split_ifs <;> ring

def liftOctLast {j n : ℕ} (ψ : Fin j × Bool ↪ Fin n) (w : Fin n)
    (hw : w ∉ Finset.univ.image ψ) : Fin (j + 1) × Bool ↪ Fin (n + 1) :=
  ⟨fun p =>
    match p.1 with
    | ⟨0, _⟩ => if p.2 then w.castSucc else Fin.last n
    | ⟨k + 1, hk⟩ => (ψ (⟨k, Nat.lt_of_succ_lt_succ hk⟩, p.2)).castSucc, by
    rintro ⟨⟨i₁, hi₁⟩, b₁⟩ ⟨⟨i₂, hi₂⟩, b₂⟩ hEq
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero =>
        cases b₁ <;> cases b₂
        · rfl
        · exact absurd hEq.symm (Fin.castSucc_ne_last w)
        · exact absurd hEq (Fin.castSucc_ne_last w)
        · rfl
      | succ k₂ =>
        cases b₁
        · exact absurd hEq.symm (Fin.castSucc_ne_last _)
        · have h' := Fin.castSucc_injective n hEq
          exact absurd (h' ▸ Finset.mem_image_of_mem ψ (Finset.mem_univ _)) hw
    | succ k₁ =>
      cases i₂ with
      | zero =>
        cases b₂
        · exact absurd hEq (Fin.castSucc_ne_last _)
        · have h' := Fin.castSucc_injective n hEq
          exact absurd (h' ▸ Finset.mem_image_of_mem ψ (Finset.mem_univ _)) hw
      | succ k₂ =>
        have h' := Fin.castSucc_injective n hEq
        have hp := ψ.injective h'
        have hk : k₁ = k₂ := congrArg (fun q => q.1.1) hp
        have hb : b₁ = b₂ := congrArg Prod.snd hp
        subst hk hb
        rfl⟩

def linkAtLast {j n : ℕ} (J : KGraphVec (j + 1) (n + 1)) : KGraphVec j n :=
  fun e => J ⟨insert (Fin.last n) (e.1.map Fin.castSuccEmb), by
    rw [Finset.card_insert_of_notMem, Finset.card_map, e.2]
    simp⟩

lemma linkAtLast_add {j n : ℕ} (J₁ J₂ : KGraphVec (j + 1) (n + 1)) :
    linkAtLast (J₁ + J₂) = linkAtLast J₁ + linkAtLast J₂ := rfl

lemma linkAtLast_smul {j n : ℕ} (c : ℤ) (J : KGraphVec (j + 1) (n + 1)) :
    linkAtLast (c • J) = c • linkAtLast J := rfl

lemma linkAtLast_isNull {j n : ℕ} (hj : 1 ≤ j) {J : KGraphVec (j + 1) (n + 1)}
    (hJ : IsNull (j + 1) (n + 1) J) : IsNull j n (linkAtLast J) := by
  intro f hf
  let f' : Finset (Fin (n + 1)) := insert (Fin.last n) (f.map Fin.castSuccEmb)
  have hf' : f'.card = j := by
    rw [Finset.card_insert_of_notMem, Finset.card_map, hf]
    · omega
    · simp
  have h0 := hJ f' (by simpa using hf')
  trans (∑ e : {e : Finset (Fin (n + 1)) // e.card = j + 1}, if f' ⊆ e.1 then J e else 0)
  · symm
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij
      (fun e he => ⟨(e.1.erase (Fin.last n)).preimage Fin.castSucc (Fin.castSucc_injective n).injOn, by
        have hlast : Fin.last n ∈ e.1 := (Finset.mem_filter.mp he).2 (Finset.mem_insert_self _ _)
        rw [card_preimage_castSucc _ (Finset.notMem_erase _ _), Finset.card_erase_of_mem hlast, e.2]
        omega⟩) ?_ ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      intro x hx
      rw [Finset.mem_preimage, Finset.mem_erase]
      exact ⟨Fin.castSucc_ne_last x, he (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hx))⟩
    · intro e₁ he₁ e₂ he₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      have hval := congrArg Subtype.val hEq
      apply Subtype.ext
      ext x
      by_cases hxl : x = Fin.last n
      · subst hxl
        exact iff_of_true (he₁ (Finset.mem_insert_self _ _)) (he₂ (Finset.mem_insert_self _ _))
      · obtain ⟨y, rfl⟩ := Fin.exists_castSucc_eq.mpr hxl
        have hy := Finset.ext_iff.mp hval y
        simpa [Finset.mem_preimage, Finset.mem_erase, Fin.castSucc_ne_last] using hy
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      let e' : {e : Finset (Fin (n + 1)) // e.card = j + 1} :=
        ⟨insert (Fin.last n) (e.1.map Fin.castSuccEmb), by
          rw [Finset.card_insert_of_notMem, Finset.card_map, e.2]; simp⟩
      refine ⟨e', ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, e', f']
        exact Finset.insert_subset_insert _ (Finset.map_subset_map.mpr he)
      · apply Subtype.ext
        ext y
        simp [e', Finset.mem_preimage, Finset.mem_erase, Fin.castSucc_ne_last]
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      unfold linkAtLast
      congr 1
      apply Subtype.ext
      ext x
      by_cases hxl : x = Fin.last n
      · subst hxl
        exact iff_of_true (he (Finset.mem_insert_self _ _)) (Finset.mem_insert_self _ _)
      · obtain ⟨y, rfl⟩ := Fin.exists_castSucc_eq.mpr hxl
        simp [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage, Finset.mem_erase,
          Fin.castSucc_ne_last]
  · exact h0

lemma linkAtLast_octVec_liftOctLast {j n : ℕ} (ψ : Fin j × Bool ↪ Fin n) (w : Fin n)
    (hw : w ∉ Finset.univ.image ψ) :
    linkAtLast (octVec (j + 1) (n + 1) (liftOctLast ψ w hw)) = octVec j n ψ := by
  funext e
  unfold linkAtLast octVec
  let e' : Finset (Fin (n + 1)) := insert (Fin.last n) (e.1.map Fin.castSuccEmb)
  have hsplit : ∑ x : Fin (j + 1) → Bool,
      (if octEdge (liftOctLast ψ w hw) x = e' then octSign x else 0) =
      ∑ x : Fin j → Bool,
        if octEdge (liftOctLast ψ w hw) (Fin.cons false x) = e' then octSign (Fin.cons false x) else 0 := by
    rw [← Finset.sum_filter]
    symm
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun x _ => Fin.cons false x) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx
    · intro x₁ _ x₂ _ hEq
      funext k
      have := congrFun hEq k.succ
      simpa using this
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hy0 : y 0 = false := by
        by_contra hne
        have htrue : y 0 = true := by cases h : y 0 <;> simp [h] at hne ⊢
        have hmem : Fin.last n ∈ octEdge (liftOctLast ψ w hw) y := by
          rw [hy]; exact Finset.mem_insert_self _ _
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
        cases i using Fin.cases with
        | zero =>
          simp [liftOctLast, htrue] at hi
          exact absurd hi (Fin.castSucc_ne_last w)
        | succ k =>
          simp [liftOctLast] at hi
          exact absurd hi (Fin.castSucc_ne_last _)
      refine ⟨fun k => y k.succ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hcons : Fin.cons false (fun k => y k.succ) = y := by
          funext i; cases i using Fin.cases with
          | zero => exact hy0.symm
          | succ k => rfl
        rw [hcons]; exact hy
      · funext i; cases i using Fin.cases with
        | zero => exact hy0.symm
        | succ k => rfl
  rw [hsplit]
  apply Finset.sum_congr rfl
  intro x _
  have hedge : octEdge (liftOctLast ψ w hw) (Fin.cons false x) =
      insert (Fin.last n) ((octEdge ψ x).map Fin.castSuccEmb) := by
    ext z
    simp only [octEdge, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_map, Fin.castSuccEmb_apply]
    constructor
    · rintro ⟨i, rfl⟩
      cases i using Fin.cases with
      | zero => left; rfl
      | succ k => right; exact ⟨ψ (k, x k), ⟨k, rfl⟩, rfl⟩
    · rintro (rfl | ⟨v, ⟨k, rfl⟩, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨k.succ, rfl⟩
  have hiff : octEdge (liftOctLast ψ w hw) (Fin.cons false x) = e' ↔ octEdge ψ x = e.1 := by
    rw [hedge]
    constructor
    · intro hEq
      ext v
      have hv := Finset.ext_iff.mp hEq v.castSucc
      simpa [e', Finset.mem_insert, Finset.mem_map, Fin.castSucc_ne_last] using hv
    · intro hEq; rw [hEq]
  have hsign : octSign (Fin.cons false x) = octSign x := by
    unfold octSign
    congr 1
    refine Finset.card_bij (fun i _ => i.pred (by
      intro h0
      have hi := (Finset.mem_filter.mp ‹_›).2
      subst h0
      simp at hi)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      cases i using Fin.cases with
      | zero => simp at hi
      | succ k => simpa using hi
    · intro i₁ hi₁ i₂ hi₂ hEq
      cases i₁ using Fin.cases with
      | zero => simp at hi₁
      | succ k₁ =>
        cases i₂ using Fin.cases with
        | zero => simp at hi₂
        | succ k₂ =>
          simp only [Fin.pred_succ] at hEq
          rw [hEq]
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨k.succ, by simpa using hk, rfl⟩
  rw [if_congr hiff rfl rfl, hsign]

noncomputable def embedCastSucc {j n : ℕ} (J : KGraphVec j n) : KGraphVec j (n + 1) :=
  fun e =>
    if h : Fin.last n ∉ e.1 then
      J ⟨e.1.preimage Fin.castSucc (Fin.castSucc_injective n).injOn,
        (card_preimage_castSucc e.1 h).trans e.2⟩
    else 0

lemma embedCastSucc_add {j n : ℕ} (J₁ J₂ : KGraphVec j n) :
    embedCastSucc (J₁ + J₂) = embedCastSucc J₁ + embedCastSucc J₂ := by
  funext e
  by_cases h : Fin.last n ∉ e.1 <;> simp [embedCastSucc, h]

lemma embedCastSucc_smul {j n : ℕ} (c : ℤ) (J : KGraphVec j n) :
    embedCastSucc (c • J) = c • embedCastSucc J := by
  funext e
  by_cases h : Fin.last n ∉ e.1 <;> simp [embedCastSucc, h]

lemma embedCastSucc_octVec {j n : ℕ} (φ : Fin j × Bool ↪ Fin n) :
    embedCastSucc (octVec j n φ) = octVec j (n + 1) (φ.trans Fin.castSuccEmb) := by
  funext e
  unfold embedCastSucc octVec
  by_cases hlast : Fin.last n ∉ e.1
  · rw [dif_pos hlast]
    apply Finset.sum_congr rfl
    intro x _
    have hiff : octEdge φ x = e.1.preimage Fin.castSucc (Fin.castSucc_injective n).injOn ↔
        octEdge (φ.trans Fin.castSuccEmb) x = e.1 := by
      constructor
      · intro hEq
        ext z
        by_cases hzl : z = Fin.last n
        · subst hzl
          refine iff_of_false ?_ hlast
          intro hmem
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
          exact absurd hi (Fin.castSucc_ne_last _)
        · obtain ⟨y, rfl⟩ := Fin.exists_castSucc_eq.mpr hzl
          have hy := Finset.ext_iff.mp hEq y
          simp only [octEdge, Function.Embedding.trans_apply, Fin.castSuccEmb_apply,
            Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_preimage] at hy ⊢
          constructor
          · rintro ⟨i, hi⟩
            exact hy.mp ⟨i, Fin.castSucc_injective n hi⟩
          · intro hy'
            obtain ⟨i, hi⟩ := hy.mpr hy'
            exact ⟨i, congrArg Fin.castSucc hi⟩
      · intro hEq
        ext y
        have hy := Finset.ext_iff.mp hEq y.castSucc
        simp only [octEdge, Function.Embedding.trans_apply, Fin.castSuccEmb_apply,
          Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_preimage] at hy ⊢
        constructor
        · rintro ⟨i, hi⟩
          exact hy.mp ⟨i, congrArg Fin.castSucc hi⟩
        · intro hy'
          obtain ⟨i, hi⟩ := hy.mpr hy'
          exact ⟨i, Fin.castSucc_injective n hi⟩
    rw [if_congr hiff rfl rfl]
  · rw [dif_neg hlast]
    symm
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg]
    intro hEq
    have hmem : Fin.last n ∈ octEdge (φ.trans Fin.castSuccEmb) x := by
      rw [hEq]; exact not_not.mp hlast
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    exact absurd hi (Fin.castSucc_ne_last _)

lemma octSpan_eq_isNull_aux :
    ∀ (j : ℕ), 1 ≤ j → ∀ (n : ℕ) (J : KGraphVec j n),
      IsNull j n J → J ∈ Submodule.span ℤ (Set.range (octVec j n)) := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ihj =>
    by_cases hj0 : j = 0
    · subst hj0
      intro _ n J hJ
      by_cases hn : n < 2
      · rw [isNull_eq_zero_of_lt_two_mul (by omega) (by omega) hJ]
        exact Submodule.zero_mem _
      · let v₀ : Fin n := ⟨0, by omega⟩
        have hsum0 : ∑ v : Fin n, J ⟨{v}, Finset.card_singleton v⟩ = 0 := by
          have h0 := hJ ∅ (by simp)
          have heq : ∑ e : {e : Finset (Fin n) // e.card = 1}, J e =
              ∑ v : Fin n, J ⟨{v}, Finset.card_singleton v⟩ := by
            symm
            refine Finset.sum_bij (fun v _ => ⟨{v}, Finset.card_singleton v⟩)
              (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
            · intro a _ b _ hab
              exact Finset.singleton_injective (congrArg Subtype.val hab)
            · intro e _
              obtain ⟨v, hv⟩ := Finset.card_eq_one.mp e.2
              exact ⟨v, Finset.mem_univ v, Subtype.ext hv.symm⟩
          simpa [heq] using h0
        have hdecomp : J = ∑ v : {v : Fin n // v ≠ v₀},
            J ⟨{v.1}, Finset.card_singleton v.1⟩ • octVec 1 n (pairEmb v.1 v₀ v.2) := by
          funext e
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp e.2
          have heq : e = ⟨{u}, Finset.card_singleton u⟩ := Subtype.ext hu
          rw [heq]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, octVec_pairEmb]
          by_cases huv : u = v₀
          · subst huv
            have h1 : ∑ v : {v : Fin n // v ≠ v₀},
                J ⟨{v.1}, Finset.card_singleton v.1⟩ *
                  ((if v₀ = v.1 then (1 : ℤ) else 0) - if v₀ = v₀ then 1 else 0) =
                - ∑ v : {v : Fin n // v ≠ v₀}, J ⟨{v.1}, Finset.card_singleton v.1⟩ := by
              rw [← Finset.sum_neg_distrib]
              apply Finset.sum_congr rfl
              intro v _
              rw [if_neg v.2.symm, if_pos rfl]
              ring
            rw [h1]
            have hsplit : ∑ v : Fin n, J ⟨{v}, Finset.card_singleton v⟩ =
                J ⟨{v₀}, Finset.card_singleton v₀⟩ +
                  ∑ v : {v : Fin n // v ≠ v₀}, J ⟨{v.1}, Finset.card_singleton v.1⟩ := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
              congr 1
              symm
              refine Finset.sum_bij (fun v _ => v.1) ?_ ?_ ?_ (fun _ _ => rfl)
              · intro v _; exact Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩
              · intro a _ b _ hab; exact Subtype.ext hab
              · intro v hv
                exact ⟨⟨v, Finset.ne_of_mem_erase hv⟩, Finset.mem_univ _, rfl⟩
            omega
          · rw [if_neg huv]
            rw [Finset.sum_eq_single ⟨u, huv⟩]
            · simp
            · intro v _ hvne
              have : u ≠ v.1 := fun h => hvne (Subtype.ext h.symm)
              rw [if_neg this]
              ring
            · intro h; exact absurd (Finset.mem_univ _) h
        rw [hdecomp]
        refine Submodule.sum_mem _ (fun v _ => ?_)
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨pairEmb v.1 v₀ v.2, rfl⟩)
    · have hjpos : 1 ≤ j := by omega
      intro _ n
      induction n with
      | zero =>
        intro J hJ
        rw [isNull_eq_zero_of_lt_two_mul (by omega) (by omega) hJ]
        exact Submodule.zero_mem _
      | succ n ihn =>
        intro J hJ
        by_cases hn : n + 1 < 2 * (j + 1)
        · rw [isNull_eq_zero_of_lt_two_mul (by omega) hn hJ]
          exact Submodule.zero_mem _
        · have hLnull : IsNull j n (linkAtLast J) := linkAtLast_isNull hjpos hJ
          have hLmem : linkAtLast J ∈ Submodule.span ℤ (Set.range (octVec j n)) :=
            ihj hjpos n (linkAtLast J) hLnull
          have hlift : ∃ K ∈ Submodule.span ℤ (Set.range (octVec (j + 1) (n + 1))),
              linkAtLast K = linkAtLast J := by
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hLmem
            · rintro _ ⟨ψ, rfl⟩
              have hcard_img : (Finset.univ.image ψ).card = 2 * j := by
                rw [Finset.card_image_of_injective _ ψ.injective]
                simp [mul_comm]
              have hne : (Finset.univ \ Finset.univ.image ψ).Nonempty := by
                rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
                  Finset.card_univ, Fintype.card_fin, hcard_img]
                omega
              obtain ⟨w, hw⟩ := hne
              have hw' : w ∉ Finset.univ.image ψ := (Finset.mem_sdiff.mp hw).2
              exact ⟨octVec (j + 1) (n + 1) (liftOctLast ψ w hw'),
                Submodule.subset_span ⟨liftOctLast ψ w hw', rfl⟩,
                linkAtLast_octVec_liftOctLast ψ w hw'⟩
            · exact ⟨0, Submodule.zero_mem _, rfl⟩
            · rintro x y _ _ ⟨Kx, hKx, hLx⟩ ⟨Ky, hKy, hLy⟩
              exact ⟨Kx + Ky, Submodule.add_mem _ hKx hKy, by rw [linkAtLast_add, hLx, hLy]⟩
            · rintro c x _ ⟨Kx, hKx, hLx⟩
              exact ⟨c • Kx, Submodule.smul_mem _ c hKx, by rw [linkAtLast_smul, hLx]⟩
          obtain ⟨K, hKmem, hKlink⟩ := hlift
          have hKnull : IsNull (j + 1) (n + 1) K := by
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hKmem
            · rintro _ ⟨φ, rfl⟩; exact octVec_isNull (j + 1) (n + 1) (by omega) φ
            · intro f _; simp
            · intro x y _ _ hx hy f hf
              have hsum : ∑ e : {e : Finset (Fin (n + 1)) // e.card = j + 1},
                  (if f ⊆ e.1 then (x + y) e else 0) =
                  (∑ e, if f ⊆ e.1 then x e else 0) + (∑ e, if f ⊆ e.1 then y e else 0) := by
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro e _; split_ifs <;> simp
              rw [hsum, hx f hf, hy f hf, add_zero]
            · intro c x _ hx f hf
              have hsm : ∑ e : {e : Finset (Fin (n + 1)) // e.card = j + 1},
                  (if f ⊆ e.1 then (c • x) e else 0) =
                  c * ∑ e, if f ⊆ e.1 then x e else 0 := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro e _; split_ifs <;> simp
              rw [hsm, hx f hf, mul_zero]
          let J' : KGraphVec (j + 1) (n + 1) := J - K
          have hJ'null : IsNull (j + 1) (n + 1) J' := by
            intro f hf
            have hsub : ∑ e : {e : Finset (Fin (n + 1)) // e.card = j + 1},
                (if f ⊆ e.1 then J' e else 0) =
                (∑ e, if f ⊆ e.1 then J e else 0) - (∑ e, if f ⊆ e.1 then K e else 0) := by
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro e _; split_ifs <;> simp [J']
            rw [hsub, hJ f hf, hKnull f hf, sub_zero]
          have hJ'last : ∀ e : {e : Finset (Fin (n + 1)) // e.card = j + 1},
              Fin.last n ∈ e.1 → J' e = 0 := by
            intro e hlast
            let e₀ : {e : Finset (Fin n) // e.card = j} :=
              ⟨(e.1.erase (Fin.last n)).preimage Fin.castSucc (Fin.castSucc_injective n).injOn, by
                rw [card_preimage_castSucc _ (Finset.notMem_erase _ _), Finset.card_erase_of_mem hlast, e.2]
                omega⟩
            have heEq : ⟨insert (Fin.last n) (e₀.1.map Fin.castSuccEmb), by
                rw [Finset.card_insert_of_notMem, Finset.card_map, e₀.2]; simp⟩ = e := by
              apply Subtype.ext
              ext x
              by_cases hxl : x = Fin.last n
              · subst hxl; exact iff_of_true (Finset.mem_insert_self _ _) hlast
              · obtain ⟨y, rfl⟩ := Fin.exists_castSucc_eq.mpr hxl
                simp [e₀, Finset.mem_insert, Finset.mem_map, Finset.mem_preimage,
                  Finset.mem_erase, Fin.castSucc_ne_last]
            have hlinkEq := congrFun hKlink e₀
            unfold linkAtLast at hlinkEq
            rw [heEq] at hlinkEq
            exact sub_eq_zero.mpr hlinkEq.symm
          let J'' : KGraphVec (j + 1) n := fun e =>
            J' ⟨e.1.map Fin.castSuccEmb, by rw [Finset.card_map, e.2]⟩
          have hJ''null : IsNull (j + 1) n J'' := by
            intro f hf
            have h0 := hJ'null (f.map Fin.castSuccEmb) (by rw [Finset.card_map, hf])
            trans (∑ e : {e : Finset (Fin (n + 1)) // e.card = j + 1},
                if f.map Fin.castSuccEmb ⊆ e.1 then J' e else 0)
            · rw [← Finset.sum_filter, ← Finset.sum_filter]
              have hfilt_eq :
                  ∑ e ∈ Finset.univ.filter (fun e : {e : Finset (Fin (n + 1)) // e.card = j + 1} =>
                      f.map Fin.castSuccEmb ⊆ e.1), J' e =
                  ∑ e ∈ Finset.univ.filter (fun e : {e : Finset (Fin (n + 1)) // e.card = j + 1} =>
                      f.map Fin.castSuccEmb ⊆ e.1 ∧ Fin.last n ∉ e.1), J' e := by
                symm
                apply Finset.sum_subset
                · intro e he
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
                  exact he.1
                · intro e he hnot
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at he hnot
                  exact hJ'last e (hnot he)
              rw [hfilt_eq]
              refine Finset.sum_bij (fun e _ => ⟨e.1.map Fin.castSuccEmb, by rw [Finset.card_map, e.2]⟩)
                ?_ ?_ ?_ (fun _ _ => rfl)
              · intro e he
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
                exact ⟨Finset.map_subset_map.mpr he, by simp⟩
              · intro e₁ _ e₂ _ hEq
                apply Subtype.ext
                exact Finset.map_injective Fin.castSuccEmb (congrArg Subtype.val hEq)
              · intro e he
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
                refine ⟨⟨e.1.preimage Fin.castSucc (Fin.castSucc_injective n).injOn,
                  (card_preimage_castSucc e.1 he.2).trans e.2⟩, ?_, ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  intro x hx
                  rw [Finset.mem_preimage]
                  exact he.1 (Finset.mem_map_of_mem _ hx)
                · apply Subtype.ext
                  ext x
                  by_cases hxl : x = Fin.last n
                  · subst hxl; exact iff_of_false (by simp) he.2
                  · obtain ⟨y, rfl⟩ := Fin.exists_castSucc_eq.mpr hxl
                    simp [Finset.mem_map, Finset.mem_preimage]
            · exact h0
          have hJ''mem : J'' ∈ Submodule.span ℤ (Set.range (octVec (j + 1) n)) :=
            ihn J'' hJ''null
          have hJ'eq : J' = embedCastSucc J'' := by
            funext e
            unfold embedCastSucc
            by_cases hlast : Fin.last n ∉ e.1
            · rw [dif_pos hlast]
              dsimp only [J'']
              congr 1
              apply Subtype.ext
              ext x
              by_cases hxl : x = Fin.last n
              · subst hxl; exact iff_of_false hlast (by simp)
              · obtain ⟨y, rfl⟩ := Fin.exists_castSucc_eq.mpr hxl
                simp [Finset.mem_map, Finset.mem_preimage]
            · rw [dif_neg hlast]
              exact hJ'last e (not_not.mp hlast)
          have hJ'mem : J' ∈ Submodule.span ℤ (Set.range (octVec (j + 1) (n + 1))) := by
            rw [hJ'eq]
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hJ''mem
            · rintro _ ⟨φ, rfl⟩
              rw [embedCastSucc_octVec]
              exact Submodule.subset_span ⟨φ.trans Fin.castSuccEmb, rfl⟩
            · have : embedCastSucc (0 : KGraphVec (j + 1) n) = 0 := by
                funext e; unfold embedCastSucc; split_ifs <;> rfl
              rw [this]; exact Submodule.zero_mem _
            · intro x y _ _ hx hy
              rw [embedCastSucc_add]; exact Submodule.add_mem _ hx hy
            · intro c x _ hx
              rw [embedCastSucc_smul]; exact Submodule.smul_mem _ c hx
          have hJeq : J = K + J' := by simp [J']
          rw [hJeq]
          exact Submodule.add_mem _ hKmem hJ'mem

/-- Lemma 5.5 (integer span of j-octahedra equals null j-vectors). -/
def claim_8 : Prop :=
  ∀ (j n : ℕ), 1 ≤ j →
    ∀ (J : KGraphVec j n),
      J ∈ Submodule.span ℤ (Set.range (octVec j n)) ↔ IsNull j n J

theorem prove_claim_8 : claim_8 := by
  intro j n hj J
  constructor
  · intro hmem
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨φ, rfl⟩; exact octVec_isNull j n hj φ
    · intro f _; simp
    · intro x y _ _ hx hy f hf
      have hsum : ∑ e : {e : Finset (Fin n) // e.card = j},
          (if f ⊆ e.1 then (x + y) e else 0) =
          (∑ e, if f ⊆ e.1 then x e else 0) + (∑ e, if f ⊆ e.1 then y e else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro e _; split_ifs <;> simp
      rw [hsum, hx f hf, hy f hf, add_zero]
    · intro c x _ hx f hf
      have hsm : ∑ e : {e : Finset (Fin n) // e.card = j},
          (if f ⊆ e.1 then (c • x) e else 0) =
          c * ∑ e, if f ⊆ e.1 then x e else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _; split_ifs <;> simp
      rw [hsm, hx f hf, mul_zero]
  · exact octSpan_eq_isNull_aux j hj n J

/-- Lemma 5.2 (Graver-Jurkat-Wilson integral decomposition). -/
def claim_7 : Prop :=
  ∀ (q r n : ℕ), 1 ≤ r → r < q → q + r ≤ n →
    ∀ (J : KGraphVec r n), IsKrqDivisibleZ q r n J →
      ∃ Φ : KGraphVec q n, shadow r q n Φ = J

theorem prove_claim_7 : claim_7 := by
  intro q r n hr hrq hqrn J hJ
  have hstep : ∀ k : ℕ, k ≤ r + 1 →
      ∃ Φ : KGraphVec q n, ∀ i : ℕ, i < k → shadow i r n (J - shadow r q n Φ) = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ k ih =>
      intro hk
      by_cases hk0 : k = 0
      · subst hk0
        have hdiv0 := hJ 0 (Nat.zero_le r) ∅ Finset.card_empty
        obtain ⟨m, hm⟩ := hdiv0
        have hqle : q ≤ n := by omega
        obtain ⟨Q₀, _, hQ₀card⟩ := Finset.exists_subset_card_eq
          (s := (Finset.univ : Finset (Fin n))) (by simpa using hqle)
        let Φ₀ : KGraphVec q n := fun Q' => if Q'.1 = Q₀ then m else 0
        refine ⟨Φ₀, fun i hi => ?_⟩
        have hi0 : i = 0 := by omega
        subst hi0
        funext e
        have he0 : e.1 = ∅ := Finset.card_eq_zero.mp e.2
        have h1 : shadow 0 r n (J - shadow r q n Φ₀) e =
            shadow 0 r n J e - shadow 0 r n (shadow r q n Φ₀) e := by
          rw [shadow_sub]; rfl
        rw [h1, shadow_comp 0 r q n (Nat.zero_le r) hrq.le Φ₀]
        simp only [shadow, Pi.smul_apply, smul_eq_mul, he0, Finset.empty_subset, if_true]
        have hΦ₀ : ∑ Q' : {Q' : Finset (Fin n) // Q'.card = q}, Φ₀ Q' = m := by
          rw [Finset.sum_eq_single ⟨Q₀, hQ₀card⟩]
          · simp [Φ₀]
          · intro Q' _ hne
            simp only [Φ₀, if_neg (fun h => hne (Subtype.ext h))]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hΦ₀]
        have hhm : ∑ e : {e : Finset (Fin n) // e.card = r}, J e = (Nat.choose q r : ℤ) * m := by
          simpa using hm
        rw [hhm]
        simp
      · have hkpos : 1 ≤ k := by omega
        have hkr : k ≤ r := by omega
        obtain ⟨Φ₁, hΦ₁⟩ := ih (by omega)
        let J₁ : KGraphVec r n := J - shadow r q n Φ₁
        have hJ₁div : IsKrqDivisibleZ q r n J₁ := by
          intro i hi f hf
          have hsub : ∑ e : {e : Finset (Fin n) // e.card = r}, (if f ⊆ e.1 then J₁ e else 0) =
              (∑ e, if f ⊆ e.1 then J e else 0) -
                (∑ e, if f ⊆ e.1 then shadow r q n Φ₁ e else 0) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro e _; split_ifs <;> simp [J₁]
          rw [hsub]
          exact dvd_sub (hJ i hi f hf) (shadow_isKrqDivisibleZ q r n hrq.le Φ₁ i hi f hf)
        let c : ℤ := (Nat.choose (q - k) (r - k) : ℤ)
        have hcpos : c ≠ 0 := by
          have : 0 < Nat.choose (q - k) (r - k) := Nat.choose_pos (by omega)
          omega
        let Jstar : KGraphVec k n := fun f => shadow k r n J₁ f / c
        have hcJstar : ∀ f : {f : Finset (Fin n) // f.card = k}, c * Jstar f = shadow k r n J₁ f := by
          intro f
          exact Int.mul_ediv_cancel' (hJ₁div k hkr f.1 f.2)
        have hJstar_null : IsNull k n Jstar := by
          intro f hf
          have hmul : c * ∑ e : {e : Finset (Fin n) // e.card = k}, (if f ⊆ e.1 then Jstar e else 0) =
              ∑ e : {e : Finset (Fin n) // e.card = k}, (if f ⊆ e.1 then shadow k r n J₁ e else 0) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro e _
            split_ifs
            · exact hcJstar e
            · ring
          have hcomp := congrFun (shadow_comp (k - 1) k r n (by omega) hkr J₁) ⟨f, hf⟩
          simp only [Pi.smul_apply, smul_eq_mul] at hcomp
          have hzero : shadow (k - 1) r n J₁ ⟨f, hf⟩ = 0 := by
            rw [hΦ₁ (k - 1) (by omega)]; rfl
          rw [hzero, mul_zero] at hcomp
          change (∑ e : {e : Finset (Fin n) // e.card = k}, if f ⊆ e.1 then shadow k r n J₁ e else 0) = 0 at hcomp
          rw [hcomp] at hmul
          exact (mul_eq_zero.mp hmul).resolve_left hcpos
        have hJstar_mem : Jstar ∈ Submodule.span ℤ (Set.range (octVec k n)) :=
          (prove_claim_8 k n hkpos Jstar).mpr hJstar_null
        have hΦ₂_ex : ∃ Φ₂ : KGraphVec q n, shadow k q n Φ₂ = Jstar := by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hJstar_mem
          · rintro _ ⟨φ, rfl⟩
            have hrem : q - k ≤ (Finset.univ \ Finset.univ.image φ).card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
                Finset.card_image_of_injective _ φ.injective, Finset.card_univ, Fintype.card_prod,
                Fintype.card_fin, Fintype.card_bool]
              omega
            obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq hrem
            have hYdisj : Disjoint Y (Finset.univ.image φ) :=
              Disjoint.mono_left hYsub disjoint_sdiff_self_left
            exact ⟨octExtend q k n φ Y, prove_claim_9 q k n hkpos (by omega) φ Y hYcard hYdisj⟩
          · exact ⟨0, shadow_zero k q n⟩
          · rintro x y _ _ ⟨Φx, hΦx⟩ ⟨Φy, hΦy⟩
            exact ⟨Φx + Φy, by rw [shadow_add, hΦx, hΦy]⟩
          · rintro a x _ ⟨Φx, hΦx⟩
            exact ⟨a • Φx, by rw [shadow_smul, hΦx]⟩
        obtain ⟨Φ₂, hΦ₂⟩ := hΦ₂_ex
        refine ⟨Φ₁ + Φ₂, fun i hi => ?_⟩
        have hdiff : J - shadow r q n (Φ₁ + Φ₂) = J₁ - shadow r q n Φ₂ := by
          dsimp only [J₁]; rw [shadow_add]; abel
        rw [hdiff, shadow_sub]
        by_cases hik : i = k
        · subst hik
          rw [shadow_comp i r q n hkr hrq.le Φ₂, hΦ₂]
          funext f
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          have := hcJstar f
          dsimp only [c] at this
          omega
        · have hilt : i < k := by omega
          have h1 : shadow i r n J₁ = 0 := hΦ₁ i hilt
          have h2 : shadow i r n (shadow r q n Φ₂) = 0 := by
            have hc1 := shadow_comp i k q n hilt.le (by omega) Φ₂
            rw [hΦ₂] at hc1
            have hJstar_i : shadow i k n Jstar = 0 := by
              funext f
              exact isNull_sum_smaller hkpos hJstar_null i (by omega) f.1 f.2
            rw [hJstar_i] at hc1
            have hck : (Nat.choose (q - i) (k - i) : ℤ) ≠ 0 := by
              have : 0 < Nat.choose (q - i) (k - i) := Nat.choose_pos (by omega)
              omega
            have hΦ₂_i : shadow i q n Φ₂ = 0 := by
              funext f
              have hf := congrFun hc1 f
              simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hf
              exact (mul_eq_zero.mp hf.symm).resolve_left hck
            rw [shadow_comp i r q n (by omega) hrq.le Φ₂, hΦ₂_i, smul_zero]
          rw [h1, h2, sub_zero]
  obtain ⟨Φ, hΦ⟩ := hstep (r + 1) (le_refl _)
  have hrr := hΦ r (Nat.lt_succ_self r)
  rw [shadow_self] at hrr
  exact ⟨Φ, (sub_eq_zero.mp hrr).symm⟩

lemma cyclicShift_add {n : ℕ} (x : Fin n) (a b : ℕ) :
    cyclicShift (cyclicShift x a) b = cyclicShift x (a + b) := by
  apply Fin.ext
  change ((x.1 + a) % n + b) % n = (x.1 + (a + b)) % n
  rw [Nat.mod_add_mod, Nat.add_assoc]

lemma cyclicShift_zero {n : ℕ} (x : Fin n) : cyclicShift x 0 = x := by
  apply Fin.ext
  simp [cyclicShift, Nat.mod_eq_of_lt x.2]

lemma cyclicShift_inj_of_lt {n : ℕ} (x : Fin n) {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : cyclicShift x a = cyclicShift x b) : a = b := by
  have hv : (x.1 + a) % n = (x.1 + b) % n := congrArg Fin.val h
  have hmod : (x.1 + a) ≡ (x.1 + b) [MOD n] := hv
  have hcancel : a ≡ b [MOD n] := Nat.ModEq.add_left_cancel' x.1 hmod
  rw [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hcancel
  exact hcancel

def shiftDist {n : ℕ} (x y : Fin n) : ℕ :=
  if x.1 ≤ y.1 then y.1 - x.1 else n + y.1 - x.1

lemma cyclicShift_shiftDist {n : ℕ} (x y : Fin n) :
    cyclicShift x (shiftDist x y) = y := by
  apply Fin.ext
  change (x.1 + (if x.1 ≤ y.1 then y.1 - x.1 else n + y.1 - x.1)) % n = y.1
  split_ifs with h
  · have : x.1 + (y.1 - x.1) = y.1 := by omega
    rw [this, Nat.mod_eq_of_lt y.2]
  · have : x.1 + (n + y.1 - x.1) = y.1 + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt y.2]

lemma shiftDist_pos_of_ne {n : ℕ} {x y : Fin n} (hne : x ≠ y) :
    1 ≤ shiftDist x y ∧ shiftDist x y < n := by
  unfold shiftDist
  have hval : x.1 ≠ y.1 := fun h => hne (Fin.ext h)
  split_ifs with h <;> omega

lemma octVec_split_coord {j n : ℕ} (φ φ₁ φ₂ : Fin j × Bool ↪ Fin n)
    (i₀ : Fin j) (w : Fin n) (hw : w ∉ Finset.univ.image φ)
    (hφ₁_other : ∀ i b, i ≠ i₀ → φ₁ (i, b) = φ (i, b))
    (hφ₁_f : φ₁ (i₀, false) = w) (hφ₁_t : φ₁ (i₀, true) = φ (i₀, true))
    (hφ₂_other : ∀ i b, i ≠ i₀ → φ₂ (i, b) = φ (i, b))
    (hφ₂_f : φ₂ (i₀, false) = φ (i₀, false)) (hφ₂_t : φ₂ (i₀, true) = w) :
    octVec j n φ = octVec j n φ₁ + octVec j n φ₂ := by
  funext e
  simp only [Pi.add_apply, octVec]
  have h1 : ∀ ψ : Fin j × Bool ↪ Fin n,
      (∑ x : Fin j → Bool, if octEdge ψ x = e.1 then octSign x else 0) =
      (∑ x ∈ Finset.univ.filter (fun x : Fin j → Bool => x i₀ = false),
        if octEdge ψ x = e.1 then octSign x else 0) +
      (∑ x ∈ Finset.univ.filter (fun x : Fin j → Bool => x i₀ = true),
        if octEdge ψ x = e.1 then octSign x else 0) := by
    intro ψ
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun x : Fin j → Bool => x i₀ = false)]
    congr 1
    apply Finset.sum_congr
    · ext x; cases hx : x i₀ <;> simp [hx]
    · intro _ _; rfl
  rw [h1 φ, h1 φ₁, h1 φ₂]
  have hF : ∑ x ∈ Finset.univ.filter (fun x : Fin j → Bool => x i₀ = false),
      (if octEdge φ x = e.1 then octSign x else 0) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin j → Bool => x i₀ = false),
        (if octEdge φ₂ x = e.1 then octSign x else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hxi : x i₀ = false := (Finset.mem_filter.mp hx).2
    have hedge : octEdge φ x = octEdge φ₂ x := by
      unfold octEdge
      apply Finset.image_congr
      intro i _
      dsimp only
      by_cases hi : i = i₀
      · subst hi; rw [hxi, hφ₂_f]
      · exact (hφ₂_other i (x i) hi).symm
    rw [hedge]
  have hT : ∑ x ∈ Finset.univ.filter (fun x : Fin j → Bool => x i₀ = true),
      (if octEdge φ x = e.1 then octSign x else 0) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin j → Bool => x i₀ = true),
        (if octEdge φ₁ x = e.1 then octSign x else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hxi : x i₀ = true := (Finset.mem_filter.mp hx).2
    have hedge : octEdge φ x = octEdge φ₁ x := by
      unfold octEdge
      apply Finset.image_congr
      intro i _
      dsimp only
      by_cases hi : i = i₀
      · subst hi; rw [hxi, hφ₁_t]
      · exact (hφ₁_other i (x i) hi).symm
    rw [hedge]
  have hCancel :
      (∑ x ∈ Finset.univ.filter (fun x : Fin j → Bool => x i₀ = false),
        if octEdge φ₁ x = e.1 then octSign x else 0) +
      (∑ x ∈ Finset.univ.filter (fun x : Fin j → Bool => x i₀ = true),
        if octEdge φ₂ x = e.1 then octSign x else 0) = 0 := by
    have hbij :
        ∑ x ∈ Finset.univ.filter (fun x : Fin j → Bool => x i₀ = true),
          (if octEdge φ₂ x = e.1 then octSign x else 0) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin j → Bool => x i₀ = false),
          (if octEdge φ₁ x = e.1 then -octSign x else 0) := by
      symm
      refine Finset.sum_bij (fun x _ => Function.update x i₀ true) ?_ ?_ ?_ ?_
      · intro x _; simp
      · intro x₁ hx₁ x₂ hx₂ hEq
        funext i
        by_cases hi : i = i₀
        · subst hi
          exact (Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm
        · have := congrFun hEq i
          simpa [Function.update_of_ne hi] using this
      · intro y hy
        have hyi : y i₀ = true := (Finset.mem_filter.mp hy).2
        refine ⟨Function.update y i₀ false, by simp, ?_⟩
        funext i
        by_cases hi : i = i₀
        · subst hi; simp [hyi]
        · simp [Function.update_of_ne hi]
      · intro x hx
        have hxi : x i₀ = false := (Finset.mem_filter.mp hx).2
        have hedge : octEdge φ₁ x = octEdge φ₂ (Function.update x i₀ true) := by
          unfold octEdge
          apply Finset.image_congr
          intro i _
          by_cases hi : i = i₀
          · subst hi; simp [hxi, hφ₁_f, hφ₂_t]
          · simp [Function.update_of_ne hi, hφ₁_other i (x i) hi, hφ₂_other i (x i) hi]
        have hupd : Function.update x i₀ true = Function.update x i₀ (!x i₀) := by
          rw [hxi]; rfl
        rw [hedge, hupd, octSign_update_not]
    rw [hbij, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro x _
    split_ifs <;> ring
  rw [hF, hT]
  linarith

/-- Lemma 5.9 (thin octahedra span all octahedra). -/
def claim_10 : Prop :=
  ∀ (j n : ℕ), 1 ≤ j →
    Submodule.span ℤ {v : KGraphVec j n | ∃ φ : Fin j × Bool ↪ Fin n, IsThinOct φ ∧ v = octVec j n φ} =
    Submodule.span ℤ (Set.range (octVec j n))

theorem prove_claim_10 : claim_10 := by
  intro j n hj
  let thinSpan := Submodule.span ℤ
    {v : KGraphVec j n | ∃ φ : Fin j × Bool ↪ Fin n, IsThinOct φ ∧ v = octVec j n φ}
  apply le_antisymm
  · apply Submodule.span_mono
    rintro v ⟨φ, _, rfl⟩
    exact ⟨φ, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨φ₀, rfl⟩
    have hn : 2 * j ≤ n := by
      have hcard := Fintype.card_le_of_injective φ₀ φ₀.injective
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
      omega
    by_cases hn_eq : n = 2 * j
    · apply Submodule.subset_span
      refine ⟨φ₀, ⟨fun i => shiftDist (φ₀ (i, false)) (φ₀ (i, true)), fun i => ?_⟩, rfl⟩
      have hne : φ₀ (i, false) ≠ φ₀ (i, true) := fun h => by
        have := congrArg Prod.snd (φ₀.injective h)
        simp at this
      have hsd := shiftDist_pos_of_ne hne
      have hsd2 := hsd.2
      exact ⟨hsd.1, by dsimp only; omega, (cyclicShift_shiftDist _ _).symm⟩
    · have hngt : 2 * j < n := by omega
      have hind : ∀ (m : ℕ), m ≤ j →
          ∀ (φ : Fin j × Bool ↪ Fin n),
            (∀ i : Fin j, i.1 < j - m → shiftDist (φ (i, false)) (φ (i, true)) ≤ 2 * j) →
            octVec j n φ ∈ thinSpan := by
        intro m
        induction m with
        | zero =>
          intro _ φ hφ
          apply Submodule.subset_span
          refine ⟨φ, ⟨fun i => shiftDist (φ (i, false)) (φ (i, true)), fun i => ?_⟩, rfl⟩
          have hne : φ (i, false) ≠ φ (i, true) := fun h => by
            have := congrArg Prod.snd (φ.injective h); simp at this
          exact ⟨(shiftDist_pos_of_ne hne).1, hφ i (by omega), (cyclicShift_shiftDist _ _).symm⟩
        | succ m ihm =>
          intro hm
          let i₀ : Fin j := ⟨j - (m + 1), by omega⟩
          have hinner : ∀ (d : ℕ) (φ : Fin j × Bool ↪ Fin n),
              shiftDist (φ (i₀, false)) (φ (i₀, true)) = d →
              (∀ i : Fin j, i.1 < j - (m + 1) → shiftDist (φ (i, false)) (φ (i, true)) ≤ 2 * j) →
              octVec j n φ ∈ thinSpan := by
            intro d
            induction d using Nat.strong_induction_on with
            | _ d ihd =>
              intro φ hd hthin
              by_cases hdle : d ≤ 2 * j
              · apply ihm (by omega) φ
                intro i hi
                by_cases hil : i.1 < j - (m + 1)
                · exact hthin i hil
                · have hieq : i = i₀ := Fin.ext (by dsimp [i₀]; omega)
                  rw [hieq, hd]; exact hdle
              · have hdgt : 2 * j < d := by omega
                have hne₀ : φ (i₀, false) ≠ φ (i₀, true) := fun h => by
                  have := congrArg Prod.snd (φ.injective h); simp at this
                have hdlt : d < n := hd ▸ (shiftDist_pos_of_ne hne₀).2
                let cand : Finset (Fin n) := (Finset.Icc 1 (2 * j)).image
                  (fun β => cyclicShift (φ (i₀, false)) (d - β))
                have hcand_card : cand.card = 2 * j := by
                  rw [Finset.card_image_of_injOn]
                  · simp
                  · intro β₁ hβ₁ β₂ hβ₂ hEq
                    simp only [Finset.mem_coe, Finset.mem_Icc] at hβ₁ hβ₂
                    have hsub := cyclicShift_inj_of_lt (φ (i₀, false)) (by omega) (by omega) hEq
                    have hle1 : β₁ ≤ d := by omega
                    have hle2 : β₂ ≤ d := by omega
                    omega
                have hnot_true : φ (i₀, true) ∉ cand := by
                  intro hmem
                  obtain ⟨β, hβ, hEq⟩ := Finset.mem_image.mp hmem
                  rw [Finset.mem_Icc] at hβ
                  have ht : φ (i₀, true) = cyclicShift (φ (i₀, false)) d := by
                    rw [← hd]; exact (cyclicShift_shiftDist _ _).symm
                  rw [ht] at hEq
                  have := cyclicShift_inj_of_lt (φ (i₀, false)) (by omega) hdlt hEq
                  omega
                have hnot_sub : ¬ cand ⊆ Finset.univ.image φ := by
                  intro hsub
                  have hsub' : cand ⊆ (Finset.univ.image φ).erase (φ (i₀, true)) := by
                    intro x hx
                    exact Finset.mem_erase.mpr ⟨fun h => hnot_true (h ▸ hx), hsub hx⟩
                  have hle := Finset.card_le_card hsub'
                  rw [hcand_card, Finset.card_erase_of_mem (Finset.mem_image_of_mem φ (Finset.mem_univ _)),
                    Finset.card_image_of_injective _ φ.injective, Finset.card_univ, Fintype.card_prod,
                    Fintype.card_fin, Fintype.card_bool] at hle
                  omega
                obtain ⟨w, hwcand, hw_notin⟩ := Finset.not_subset.mp hnot_sub
                obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hwcand
                rw [Finset.mem_Icc] at hβ
                set w₀ : Fin n := cyclicShift (φ (i₀, false)) (d - β)
                let φ₁ : Fin j × Bool ↪ Fin n :=
                  ⟨fun p => if p = (i₀, false) then w₀ else φ p, by
                    intro p₁ p₂ hEq
                    dsimp only at hEq
                    by_cases h1 : p₁ = (i₀, false) <;> by_cases h2 : p₂ = (i₀, false)
                    · exact h1.trans h2.symm
                    · rw [if_pos h1, if_neg h2] at hEq
                      exact absurd (hEq ▸ Finset.mem_image_of_mem φ (Finset.mem_univ p₂)) hw_notin
                    · rw [if_neg h1, if_pos h2] at hEq
                      exact absurd (hEq.symm ▸ Finset.mem_image_of_mem φ (Finset.mem_univ p₁)) hw_notin
                    · rw [if_neg h1, if_neg h2] at hEq
                      exact φ.injective hEq⟩
                let φ₂ : Fin j × Bool ↪ Fin n :=
                  ⟨fun p => if p = (i₀, true) then w₀ else φ p, by
                    intro p₁ p₂ hEq
                    dsimp only at hEq
                    by_cases h1 : p₁ = (i₀, true) <;> by_cases h2 : p₂ = (i₀, true)
                    · exact h1.trans h2.symm
                    · rw [if_pos h1, if_neg h2] at hEq
                      exact absurd (hEq ▸ Finset.mem_image_of_mem φ (Finset.mem_univ p₂)) hw_notin
                    · rw [if_neg h1, if_pos h2] at hEq
                      exact absurd (hEq.symm ▸ Finset.mem_image_of_mem φ (Finset.mem_univ p₁)) hw_notin
                    · rw [if_neg h1, if_neg h2] at hEq
                      exact φ.injective hEq⟩
                have hφ₁_other : ∀ i b, i ≠ i₀ → φ₁ (i, b) = φ (i, b) := fun i b hi => by
                  change (if (i, b) = (i₀, false) then w₀ else φ (i, b)) = φ (i, b)
                  rw [if_neg (fun h => hi (congrArg Prod.fst h))]
                have hφ₁_f : φ₁ (i₀, false) = w₀ := by
                  change (if (i₀, false) = (i₀, false) then w₀ else φ (i₀, false)) = w₀
                  exact if_pos rfl
                have hφ₁_t : φ₁ (i₀, true) = φ (i₀, true) := by
                  change (if (i₀, true) = (i₀, false) then w₀ else φ (i₀, true)) = φ (i₀, true)
                  rw [if_neg (by simp)]
                have hφ₂_other : ∀ i b, i ≠ i₀ → φ₂ (i, b) = φ (i, b) := fun i b hi => by
                  change (if (i, b) = (i₀, true) then w₀ else φ (i, b)) = φ (i, b)
                  rw [if_neg (fun h => hi (congrArg Prod.fst h))]
                have hφ₂_f : φ₂ (i₀, false) = φ (i₀, false) := by
                  change (if (i₀, false) = (i₀, true) then w₀ else φ (i₀, false)) = φ (i₀, false)
                  rw [if_neg (by simp)]
                have hφ₂_t : φ₂ (i₀, true) = w₀ := by
                  change (if (i₀, true) = (i₀, true) then w₀ else φ (i₀, true)) = w₀
                  exact if_pos rfl
                have hsplit : octVec j n φ = octVec j n φ₁ + octVec j n φ₂ :=
                  octVec_split_coord φ φ₁ φ₂ i₀ w₀ hw_notin
                    hφ₁_other hφ₁_f hφ₁_t hφ₂_other hφ₂_f hφ₂_t
                have hφ₁_mem : octVec j n φ₁ ∈ thinSpan := by
                  apply ihm (by omega) φ₁
                  intro i hi
                  by_cases hil : i.1 < j - (m + 1)
                  · have hne : i ≠ i₀ := fun h => by subst h; dsimp [i₀] at hil; omega
                    rw [hφ₁_other i false hne, hφ₁_other i true hne]
                    exact hthin i hil
                  · have hieq : i = i₀ := Fin.ext (by dsimp [i₀]; omega)
                    subst hieq
                    have hshift : cyclicShift (φ₁ (i₀, false)) β = φ₁ (i₀, true) := by
                      rw [hφ₁_f, hφ₁_t, show w₀ = cyclicShift (φ (i₀, false)) (d - β) from rfl,
                        cyclicShift_add, Nat.sub_add_cancel (by omega), ← hd, cyclicShift_shiftDist]
                    have hne1 : φ₁ (i₀, false) ≠ φ₁ (i₀, true) := fun h => by
                      have := congrArg Prod.snd (φ₁.injective h); simp at this
                    have hsd1 := shiftDist_pos_of_ne hne1
                    have hsd_eq : shiftDist (φ₁ (i₀, false)) (φ₁ (i₀, true)) = β :=
                      cyclicShift_inj_of_lt (φ₁ (i₀, false)) hsd1.2 (by omega)
                        ((cyclicShift_shiftDist _ _).trans hshift.symm)
                    rw [hsd_eq]
                    exact hβ.2
                have hφ₂_mem : octVec j n φ₂ ∈ thinSpan := by
                  have hne2 : φ₂ (i₀, false) ≠ φ₂ (i₀, true) := fun h => by
                    have := congrArg Prod.snd (φ₂.injective h); simp at this
                  have hsd2 := shiftDist_pos_of_ne hne2
                  have hshift2 : cyclicShift (φ₂ (i₀, false)) (d - β) = φ₂ (i₀, true) := by
                    rw [hφ₂_f, hφ₂_t]
                  have hsd2_eq : shiftDist (φ₂ (i₀, false)) (φ₂ (i₀, true)) = d - β :=
                    cyclicShift_inj_of_lt (φ₂ (i₀, false)) hsd2.2 (by omega)
                      ((cyclicShift_shiftDist _ _).trans hshift2.symm)
                  apply ihd (d - β) (by omega) φ₂ hsd2_eq
                  intro i hi
                  have hne : i ≠ i₀ := fun h => by subst h; dsimp [i₀] at hi; omega
                  rw [hφ₂_other i false hne, hφ₂_other i true hne]
                  exact hthin i hi
                rw [hsplit]
                exact Submodule.add_mem _ hφ₁_mem hφ₂_mem
          intro φ hthin
          exact hinner (shiftDist (φ (i₀, false)) (φ (i₀, true))) φ rfl hthin
      exact hind j (le_refl j) φ₀ (fun i hi => by omega)

lemma card_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ]

/-- Lemma 5.14 (small integral decomposition of N {[r]} in K^r_{r+q}). -/
def claim_11 : Prop :=
  ∀ (q r : ℕ), 1 ≤ r → r < q →
    let N : ℕ := ((2 * q) ^ q).factorial
    ∃ Ψ : KGraphVec q (r + q),
      shadow r q (r + q) Ψ =
        (fun e => if e.1 = Finset.univ.filter (fun x : Fin (r + q) => x.1 < r) then (N : ℤ) else 0) ∧
      (∑ Q' : {Q' : Finset (Fin (r + q)) // Q'.card = q}, |Ψ Q'|) < ((N : ℤ) ^ 2)

theorem prove_claim_11 : claim_11 := by
  intro q r hr hrq
  dsimp only
  set N : ℕ := ((2 * q) ^ q).factorial
  let L : ℕ := (Finset.range (r + 1)).lcm (fun i => Nat.choose (q - i) (r - i))
  have hLpos : 0 < L := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨i, hi, hci⟩ := h0
    rw [Finset.mem_range] at hi
    exact absurd hci (Nat.choose_pos (by omega)).ne'
  have hL_dvd_N : L ∣ N := by
    apply Finset.lcm_dvd
    intro i hi
    rw [Finset.mem_range] at hi
    apply Nat.dvd_factorial (Nat.choose_pos (by omega))
    have h1 : Nat.choose (q - i) (r - i) ≤ 2 ^ (q - i) := Nat.choose_le_two_pow _ _
    have h2 : 2 ^ (q - i) ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 2 ^ q ≤ (2 * q) ^ q := Nat.pow_le_pow_left (by omega) q
    omega
  have hL_div : ∀ (e₀ : {e : Finset (Fin (r + q)) // e.card = r}),
      IsKrqDivisibleZ q r (r + q) (fun e => if e = e₀ then (L : ℤ) else 0) := by
    intro e₀ i hi f hf
    have hsum : ∑ e : {e : Finset (Fin (r + q)) // e.card = r},
        (if f ⊆ e.1 then (if e = e₀ then (L : ℤ) else 0) else 0) =
        if f ⊆ e₀.1 then (L : ℤ) else 0 := by
      rw [Finset.sum_eq_single e₀]
      · simp
      · intro e _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ e₀) h
    rw [hsum]
    have hdvd : Nat.choose (q - i) (r - i) ∣ L :=
      Finset.dvd_lcm (Finset.mem_range.mpr (by omega))
    split_ifs
    · exact Int.ofNat_dvd.mpr hdvd
    · exact dvd_zero _
  let initR : {e : Finset (Fin (r + q)) // e.card = r} :=
    ⟨Finset.univ.filter (fun x : Fin (r + q) => x.1 < r), by
      have hcard : (Finset.univ.filter (fun x : Fin (r + q) => x.1 < r)).card =
          (Finset.univ : Finset (Fin r)).card := by
        refine Finset.card_bij (fun x hx => (⟨x.1, (Finset.mem_filter.mp hx).2⟩ : Fin r))
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro a _ b _ hab
          have hv : a.1 = b.1 := congrArg (Fin.val : Fin r → ℕ) hab
          exact Fin.ext hv
        · intro y _; exact ⟨⟨y.1, by omega⟩, by simp [y.2], rfl⟩
      rw [hcard, Finset.card_univ, Fintype.card_fin]⟩
  obtain ⟨Φ₀, hΦ₀⟩ := prove_claim_7 q r (r + q) hr hrq (by omega)
    (fun e => if e = initR then (L : ℤ) else 0) (hL_div initR)
  let Ψ : KGraphVec q (r + q) := ((N / L : ℕ) : ℤ) • Φ₀
  have hΨ_shadow : shadow r q (r + q) Ψ =
      (fun e => if e.1 = initR.1 then (N : ℤ) else 0) := by
    rw [shadow_smul, hΦ₀]
    funext e
    simp only [Pi.smul_apply, smul_eq_mul]
    have hiff : e = initR ↔ e.1 = initR.1 := ⟨congrArg Subtype.val, Subtype.ext⟩
    rw [if_congr hiff rfl rfl]
    split_ifs
    · have : (N / L) * L = N := Nat.div_mul_cancel hL_dvd_N
      exact_mod_cast this
    · ring
  refine ⟨Ψ, hΨ_shadow, ?_⟩
  let ι := {e : Finset (Fin (r + q)) // e.card = r}
  let complEquiv : ι ≃ {Q' : Finset (Fin (r + q)) // Q'.card = q} :=
    { toFun := fun e => ⟨Finset.univ \ e.1, by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, e.2]
        omega⟩
      invFun := fun Q' => ⟨Finset.univ \ Q'.1, by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, Q'.2]
        omega⟩
      left_inv := fun e => Subtype.ext (by simp)
      right_inv := fun Q' => Subtype.ext (by simp) }
  let A : Matrix ι ι ℤ := Matrix.of (fun e j => if e.1 ⊆ (complEquiv j).1 then (1 : ℤ) else 0)
  have hA_mul : ∀ Φ : KGraphVec q (r + q),
      A.mulVec (fun j => Φ (complEquiv j)) = shadow r q (r + q) Φ := by
    intro Φ
    funext e
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, shadow]
    rw [← Equiv.sum_comp complEquiv]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  have hA_det_ne : A.det ≠ 0 := by
    let AQ : Matrix ι ι ℚ := A.map (Int.castRingHom ℚ)
    have hsurj : Function.Surjective AQ.mulVecLin := by
      intro v
      have hbasis : ∀ e₀ : ι, ∃ w : ι → ℚ, AQ.mulVec w = Pi.single e₀ 1 := by
        intro e₀
        obtain ⟨Φe, hΦe⟩ := prove_claim_7 q r (r + q) hr hrq (by omega)
          (fun e => if e = e₀ then (L : ℤ) else 0) (hL_div e₀)
        refine ⟨fun j => ((Φe (complEquiv j) : ℚ) / (L : ℚ)), ?_⟩
        funext e
        have hInt := congrFun ((hA_mul Φe).trans hΦe) e
        have hQ : ∑ j : ι, (A e j : ℚ) * ((Φe (complEquiv j) : ℚ) / (L : ℚ)) =
            ((∑ j : ι, A e j * Φe (complEquiv j) : ℤ) : ℚ) / (L : ℚ) := by
          push_cast
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro j _
          ring
        simp only [AQ, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom]
        rw [hQ, show ∑ j : ι, A e j * Φe (complEquiv j) = A.mulVec (fun j => Φe (complEquiv j)) e from rfl,
          hInt]
        have hLne : (L : ℚ) ≠ 0 := by exact_mod_cast hLpos.ne'
        by_cases he : e = e₀
        · subst he; simp [hLne]
        · simp [he]
      choose w hw using hbasis
      refine ⟨fun j => ∑ e₀ : ι, v e₀ * w e₀ j, ?_⟩
      change AQ.mulVec (fun j => ∑ e₀ : ι, v e₀ * w e₀ j) = v
      funext e
      simp only [Matrix.mulVec, dotProduct]
      trans ∑ e₀ : ι, v e₀ * (AQ.mulVec (w e₀) e)
      · trans ∑ j : ι, ∑ e₀ : ι, v e₀ * (AQ e j * w e₀ j)
        · apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro e₀ _; ring
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro e₀ _
          rw [← Finset.mul_sum]
          rfl
      · simp only [hw, Pi.single_apply]
        rw [Finset.sum_eq_single e]
        · simp
        · intro e₀ _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ e) h
    have hbij : Function.Bijective AQ.mulVecLin :=
      ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
    let eLin : (ι → ℚ) ≃ₗ[ℚ] (ι → ℚ) := LinearEquiv.ofBijective AQ.mulVecLin hbij
    let B : Matrix ι ι ℚ := LinearMap.toMatrix' eLin.symm.toLinearMap
    have hAB : AQ * B = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one]
      apply LinearMap.ext
      intro v
      simp only [LinearMap.comp_apply, Matrix.toLin'_apply, LinearMap.id_apply, B,
        Matrix.toLin'_toMatrix']
      exact eLin.apply_symm_apply v
    have hAQ_det_ne : AQ.det ≠ 0 := by
      intro h0
      have h1 : (AQ * B).det = 1 := by rw [hAB, Matrix.det_one]
      rw [Matrix.det_mul, h0, zero_mul] at h1
      exact zero_ne_one h1
    intro hdet0
    apply hAQ_det_ne
    have hmap : AQ.det = (Int.castRingHom ℚ) A.det := (RingHom.map_det (Int.castRingHom ℚ) A).symm
    rw [hmap, hdet0, map_zero]
  let Ψ' : ι → ℤ := fun j => Ψ (complEquiv j)
  have hAΨ' : A.mulVec Ψ' = fun e => if e = initR then (N : ℤ) else 0 := by
    rw [hA_mul Ψ, hΨ_shadow]
    funext e
    have hiff : e.1 = initR.1 ↔ e = initR := ⟨Subtype.ext, congrArg Subtype.val⟩
    rw [if_congr hiff rfl rfl]
  have hadj : ∀ j : ι, A.det * Ψ' j = (N : ℤ) * A.adjugate j initR := by
    intro j
    have h := congrFun (congrArg A.adjugate.mulVec hAΨ') j
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h
    change A.det * Ψ' j = ∑ e : ι, A.adjugate j e * (if e = initR then (N : ℤ) else 0) at h
    rw [Finset.sum_eq_single initR] at h
    · rw [if_pos rfl] at h
      linarith
    · intro e _ hne; rw [if_neg hne, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ initR) hmem
  have hdet_ge1 : (1 : ℤ) ≤ |A.det| := by
    have : 0 < |A.det| := abs_pos.mpr hA_det_ne
    omega
  set k : ℕ := Fintype.card ι
  have hk_eq : k = Nat.choose (r + q) r := by
    have : k = (Finset.powersetCard r (Finset.univ : Finset (Fin (r + q)))).card := by
      unfold k ι
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e _; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, e.2⟩
      · intro a _ b _ hab; exact Subtype.ext hab
      · intro s hs; exact ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩, Finset.mem_univ _, rfl⟩
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hk_pos : 1 ≤ k := by
    rw [hk_eq]
    exact Nat.choose_pos (by omega)
  have hadj_bound : ∀ j : ι, |A.adjugate j initR| ≤ ((k - 1).factorial : ℤ) := by
    intro j
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    let B := A.updateRow initR (Pi.single j (1 : ℤ))
    have hterm_le : ∀ σ : Equiv.Perm ι,
        |(Equiv.Perm.sign σ : ℤ) * ∏ i : ι, B (σ i) i| ≤ if σ j = initR then 1 else 0 := by
      intro σ
      by_cases hσ : σ j = initR
      · rw [if_pos hσ, abs_mul]
        have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, Finset.abs_prod]
        have hle1 : ∀ i : ι, |B (σ i) i| ≤ 1 := by
          intro i
          dsimp only [B]
          by_cases hi : σ i = initR
          · rw [hi, Matrix.updateRow_self]
            by_cases hij : i = j <;> simp [Pi.single_apply, hij]
          · rw [Matrix.updateRow_ne hi]
            dsimp only [A, Matrix.of_apply]
            split_ifs <;> norm_num
        have hprod_le : ∀ s : Finset ι, ∏ i ∈ s, |B (σ i) i| ≤ 1 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            nlinarith [hle1 a, abs_nonneg (B (σ a) a),
              Finset.prod_nonneg (fun i (_ : i ∈ s) => abs_nonneg (B (σ i) i)), ih]
        exact hprod_le Finset.univ
      · rw [if_neg hσ]
        have hprod0 : ∏ i : ι, B (σ i) i = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ (σ.symm initR))
          dsimp only [B]
          rw [Equiv.apply_symm_apply, Matrix.updateRow_self]
          have hne : σ.symm initR ≠ j := fun h => hσ (by rw [← h, Equiv.apply_symm_apply])
          simp [Pi.single_apply, hne]
        rw [hprod0, mul_zero, abs_zero]
    calc |∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℤ) * ∏ i : ι, B (σ i) i|
        ≤ ∑ σ : Equiv.Perm ι, |(Equiv.Perm.sign σ : ℤ) * ∏ i : ι, B (σ i) i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ σ : Equiv.Perm ι, if σ j = initR then (1 : ℤ) else 0 :=
          Finset.sum_le_sum (fun σ _ => hterm_le σ)
      _ = ((Finset.univ.filter (fun σ : Equiv.Perm ι => σ j = initR)).card : ℤ) := by
          simp [Finset.sum_boole]
      _ = ((k - 1).factorial : ℤ) := by
          congr 1
          let τ : Equiv.Perm ι := Equiv.swap j initR
          have hcard_eq : (Finset.univ.filter (fun σ : Equiv.Perm ι => σ j = initR)).card =
              Fintype.card (Equiv.Perm {x : ι // x ≠ j}) := by
            rw [← Finset.card_univ]
            refine Finset.card_bij
              (fun σ hσ =>
                let σ' : Equiv.Perm ι := τ * σ
                have hfix : σ' j = j := by
                  simp [σ', τ, (Finset.mem_filter.mp hσ).2]
                Equiv.Perm.subtypePerm σ' (fun x =>
                  not_iff_not.mpr ⟨fun h => σ'.injective (h.trans hfix.symm), fun h => h ▸ hfix⟩)) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro σ₁ hσ₁ σ₂ hσ₂ hEq
              have hτeq : τ * σ₁ = τ * σ₂ := by
                apply Equiv.ext
                intro x
                by_cases hxj : x = j
                · subst hxj
                  simp [τ, (Finset.mem_filter.mp hσ₁).2, (Finset.mem_filter.mp hσ₂).2]
                · have hx := congrArg (fun f : Equiv.Perm {x : ι // x ≠ j} => (f ⟨x, hxj⟩).1) hEq
                  exact hx
              exact mul_left_cancel hτeq
            · intro ρ _
              let σ₀ : Equiv.Perm ι := Equiv.Perm.ofSubtype ρ
              have hσ₀j : σ₀ j = j := Equiv.Perm.ofSubtype_apply_of_not_mem ρ (by simp)
              refine ⟨τ * σ₀, ?_, ?_⟩
              · simp [τ, hσ₀j]
              · apply Equiv.ext
                rintro ⟨x, hxj⟩
                apply Subtype.ext
                simp [τ, σ₀, hxj]
          rw [hcard_eq, Fintype.card_perm, card_ne j]
  have hΨ'_bound : ∀ j : ι, |Ψ' j| ≤ (N : ℤ) * ((k - 1).factorial : ℤ) := by
    intro j
    have habs : |A.det| * |Ψ' j| = (N : ℤ) * |A.adjugate j initR| := by
      rw [← abs_mul, hadj j, abs_mul, Nat.abs_cast]
    calc |Ψ' j| = 1 * |Ψ' j| := (one_mul _).symm
      _ ≤ |A.det| * |Ψ' j| := mul_le_mul_of_nonneg_right hdet_ge1 (abs_nonneg _)
      _ = (N : ℤ) * |A.adjugate j initR| := habs
      _ ≤ (N : ℤ) * ((k - 1).factorial : ℤ) :=
          mul_le_mul_of_nonneg_left (hadj_bound j) (Nat.cast_nonneg N)
  have hsum_eq : ∑ Q' : {Q' : Finset (Fin (r + q)) // Q'.card = q}, |Ψ Q'| =
      ∑ j : ι, |Ψ' j| := (Equiv.sum_comp complEquiv (fun Q' => |Ψ Q'|)).symm
  rw [hsum_eq]
  have hsum_le : ∑ j : ι, |Ψ' j| ≤ (N : ℤ) * (k.factorial : ℤ) := by
    calc ∑ j : ι, |Ψ' j| ≤ ∑ _j : ι, ((N : ℤ) * ((k - 1).factorial : ℤ)) :=
          Finset.sum_le_sum (fun j _ => hΨ'_bound j)
      _ = (k : ℤ) * ((N : ℤ) * ((k - 1).factorial : ℤ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (N : ℤ) * ((k * (k - 1).factorial : ℕ) : ℤ) := by push_cast; ring
      _ = (N : ℤ) * (k.factorial : ℤ) := by
          congr 2
          exact Nat.mul_factorial_pred (by omega)
  have hk_lt : k < (2 * q) ^ q := by
    rw [hk_eq]
    have h1 : Nat.choose (r + q) r < 2 ^ (r + q) := by
      have hsum := Nat.sum_range_choose (r + q)
      have hmem0 : 0 ∈ Finset.range (r + q + 1) := Finset.mem_range.mpr (by omega)
      have hmemr : r ∈ Finset.range (r + q + 1) := Finset.mem_range.mpr (by omega)
      have hne0r : 0 ≠ r := by omega
      have hle : Nat.choose (r + q) 0 + Nat.choose (r + q) r ≤
          ∑ i ∈ Finset.range (r + q + 1), Nat.choose (r + q) i := by
        have hsub : ({0, r} : Finset ℕ) ⊆ Finset.range (r + q + 1) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        calc Nat.choose (r + q) 0 + Nat.choose (r + q) r
            = ∑ i ∈ ({0, r} : Finset ℕ), Nat.choose (r + q) i := (Finset.sum_pair hne0r).symm
          _ ≤ ∑ i ∈ Finset.range (r + q + 1), Nat.choose (r + q) i :=
              Finset.sum_le_sum_of_subset hsub
      rw [hsum, Nat.choose_zero_right] at hle
      omega
    have h2 : 2 ^ (r + q) ≤ 2 ^ (2 * q) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]; norm_num
    have h4 : 4 ^ q ≤ (2 * q) ^ q := Nat.pow_le_pow_left (by omega) q
    omega
  have hfac_lt : k.factorial < N := by
    dsimp only [N]
    have h2 : 1 < (2 * q) ^ q := by
      have : 4 ≤ 2 * q := by omega
      have : 4 ^ 1 ≤ (2 * q) ^ q := by
        calc 4 ^ 1 ≤ 4 ^ q := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ (2 * q) ^ q := Nat.pow_le_pow_left (by omega) q
      omega
    have hstep1 : k.factorial ≤ ((2 * q) ^ q - 1).factorial :=
      Nat.factorial_le (by omega)
    have hstep2 : ((2 * q) ^ q - 1).factorial < ((2 * q) ^ q).factorial := by
      have hmul : ((2 * q) ^ q).factorial = (2 * q) ^ q * ((2 * q) ^ q - 1).factorial :=
        (Nat.mul_factorial_pred (by omega)).symm
      have hpos := Nat.factorial_pos ((2 * q) ^ q - 1)
      nlinarith
    omega
  have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast Nat.factorial_pos _
  have hfac_ltZ : (k.factorial : ℤ) < (N : ℤ) := by exact_mod_cast hfac_lt
  calc ∑ j : ι, |Ψ' j| ≤ (N : ℤ) * (k.factorial : ℤ) := hsum_le
    _ < (N : ℤ) * (N : ℤ) := mul_lt_mul_of_pos_left hfac_ltZ hNpos
    _ = (N : ℤ) ^ 2 := by ring


-- ============================================================================
-- Part 4: Section 6 (Kernel Properties, Absorbers, Exchange, Linear Algebra)
-- ============================================================================

def leftKer {p q r : ℕ} (M : Matrix (Fin q) (Fin r) (ZMod p)) :
    Submodule (ZMod p) (Fin q → ZMod p) :=
  LinearMap.ker (Matrix.vecMulLinear M)

noncomputable def coordProjMat {p q r : ℕ} (I : Finset (Fin q)) (hI : I.card = r) :
    Matrix (Fin r) (Fin q) (ZMod p) :=
  Matrix.of (fun k j =>
    if ((equivFinOfCard I hI).symm k).1 = j then 1 else 0)

lemma coordProjMat_mul_eq_submatrixRows {p q r : ℕ} (M : Matrix (Fin q) (Fin r) (ZMod p))
    (I : Finset (Fin q)) (hI : I.card = r) :
    coordProjMat (p := p) I hI * M = submatrixRows M I hI := by
  ext k j
  simp only [Matrix.mul_apply, coordProjMat, Matrix.of_apply, submatrixRows, Matrix.submatrix_apply, id_eq]
  rw [Finset.sum_eq_single (((equivFinOfCard I hI).symm k).1)]
  · simp
  · intro l _ hne
    rw [if_neg (Ne.symm hne), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma vecMul_coordProjMat {p q r : ℕ} (I : Finset (Fin q)) (hI : I.card = r)
    (v : Fin r → ZMod p) (j : Fin q) :
    (v ᵥ* coordProjMat (p := p) I hI) j =
      if hj : j ∈ I then v (equivFinOfCard I hI ⟨j, hj⟩) else 0 := by
  simp only [Matrix.vecMul, dotProduct, coordProjMat, Matrix.of_apply]
  by_cases hj : j ∈ I
  · rw [dif_pos hj]
    let e := equivFinOfCard I hI
    rw [Finset.sum_eq_single (e ⟨j, hj⟩)]
    · simp [e]
    · intro k _ hne
      rw [if_neg]
      · simp
      · intro hEq
        exact hne (by
          have : e.symm k = ⟨j, hj⟩ := Subtype.ext hEq
          exact e.symm_apply_eq.mp this)
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hj]
    apply Finset.sum_eq_zero
    intro k _
    rw [if_neg]
    · simp
    · intro hEq
      exact hj (hEq ▸ ((equivFinOfCard I hI).symm k).2)

/-- Lemma 6.1 (i)-(ii) (dimension, size, and minimum support of left kernel). -/
def claim_12 : Prop :=
  ∀ (q r p : ℕ), 1 ≤ r → r < q →
    ∀ (hp : Nat.Prime p), 2 ^ (8 * q) < p → p < 2 ^ (9 * q) →
    ∀ (M : Matrix (Fin q) (Fin r) (ZMod p)), IsGenericMatrix M →
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI := Fintype.ofFinite (leftKer M)
    Module.finrank (ZMod p) (leftKer M) = q - r ∧
    Fintype.card (leftKer M) = p ^ (q - r) ∧
    ∀ a ∈ leftKer M, a ≠ 0 → r < (Finset.univ.filter (fun i : Fin q => a i ≠ 0)).card

theorem prove_claim_12 : claim_12 := by
  intro q r p hr hrq hp _ _ M hM
  haveI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI := Fintype.ofFinite (leftKer M)
  have hsurj : Function.Surjective (Matrix.vecMulLinear M) := by
    intro v
    obtain ⟨I, _, hI⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin q))) (by simpa using hrq.le)
    refine ⟨(v ᵥ* (submatrixRows M I hI)⁻¹) ᵥ* coordProjMat (p := p) I hI, ?_⟩
    change ((v ᵥ* (submatrixRows M I hI)⁻¹) ᵥ* coordProjMat (p := p) I hI) ᵥ* M = v
    rw [Matrix.vecMul_vecMul, coordProjMat_mul_eq_submatrixRows, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul _ (submatrixRows_isUnit_det hM I hI), Matrix.vecMul_one]
  have hrange : LinearMap.range (Matrix.vecMulLinear M) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hrank : Module.finrank (ZMod p) (leftKer M) = q - r := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.vecMulLinear M)
    rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
    change Module.finrank (ZMod p) (LinearMap.ker (Matrix.vecMulLinear M)) = q - r
    omega
  have hcard : Fintype.card (leftKer M) = p ^ (q - r) := by
    have h := Module.card_eq_pow_finrank (K := ZMod p) (V := leftKer M)
    rw [ZMod.card, hrank] at h
    exact h
  refine ⟨hrank, hcard, ?_⟩
  intro a ha hane
  by_contra hle
  push_neg at hle
  set S : Finset (Fin q) := Finset.univ.filter (fun i : Fin q => a i ≠ 0)
  have hSsub : S ⊆ Finset.univ := Finset.subset_univ _
  have hrem : r - S.card ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset hSsub, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem
  let I : Finset (Fin q) := S ∪ T
  have hSI : S ⊆ I := Finset.subset_union_left
  have hI : I.card = r := by
    have hdisj : Disjoint S T := Disjoint.mono_right hTsub disjoint_sdiff_self_right
    rw [Finset.card_union_of_disjoint hdisj, hTcard]
    omega
  let e := equivFinOfCard I hI
  let aI : Fin r → ZMod p := fun k => a (e.symm k).1
  have haM : aI ᵥ* submatrixRows M I hI = 0 := by
    funext j
    have ha0 : (a ᵥ* M) j = 0 := congrFun (LinearMap.mem_ker.mp ha) j
    rw [Pi.zero_apply, ← ha0]
    change ∑ k : Fin r, a (e.symm k).1 * M (e.symm k).1 j = ∑ x : Fin q, a x * M x j
    symm
    rw [← Finset.sum_subset (Finset.subset_univ I)]
    · refine Finset.sum_bij (fun x hx => e ⟨x, hx⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro x₁ hx₁ x₂ hx₂ h
        exact congrArg Subtype.val (e.injective h)
      · intro k _
        exact ⟨(e.symm k).1, (e.symm k).2, by simp⟩
      · intro x hx
        simp
    · intro i _ hiI
      have hi0 : a i = 0 := by
        by_contra hne
        exact hiI (hSI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
      simp [hi0]
  have haI0 : aI = 0 := by
    have h := congrArg (· ᵥ* (submatrixRows M I hI)⁻¹) haM
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (submatrixRows_isUnit_det hM I hI),
      Matrix.vecMul_one, Matrix.zero_vecMul] at h
    exact h
  apply hane
  funext i
  by_cases hi : i ∈ I
  · have := congrFun haI0 (e ⟨i, hi⟩)
    simpa [aI, e] using this
  · by_contra hne
    exact hi (hSI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))

def dotK {p q : ℕ} {K : Type*} [Field K] [Algebra (ZMod p) K]
    (a : Fin q → ZMod p) (w : Fin q → K) : K :=
  ∑ k : Fin q, algebraMap (ZMod p) K (a k) * w k

lemma linearIndependent_of_vecSpanDim {p q : ℕ} (hp : Nat.Prime p)
    {K : Type*} [Field K] [Algebra (ZMod p) K] {w : Fin q → K}
    (hw : vecSpanDim p w = q) : LinearIndependent (ZMod p) w := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [linearIndependent_iff_card_eq_finrank_span]
  simp [Set.finrank, vecSpanDim] at hw ⊢
  exact hw.symm

/-- Lemma 6.3 (every edge in an absorber has full F_p-dimension r). -/
def claim_13 : Prop :=
  ∀ (q r n p : ℕ), 1 ≤ r → r < q →
    Nat.Prime p → 2 ^ (8 * q) < p → p < 2 ^ (9 * q) →
    ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K],
    letI := Classical.decEq K
    ∀ (M : Matrix (Fin q) (Fin r) (ZMod p)), IsGenericMatrix M →
    ∀ (fj : Fin n → K) (w : Fin q → K),
      vecSpanDim p w = q →
    ∀ (φw : Fin q × leftKer M → Fin n),
      (∀ (i : Fin q) (x : leftKer M), fj (φw (i, x)) = w i + dotK x.1 w) →
    ∀ (I : Finset (Fin q)), I.card = r →
    ∀ (a : {i // i ∈ I} → leftKer M),
      spanDim p ((I.attach.image (fun i => φw (i.1, a i))).image fj) = r

theorem prove_claim_13 : claim_13 := by
  intro q r n p hr hrq hp hpgt hplt K _ _ _ M hM fj w hw φw hφw I hI a
  haveI : Fact p.Prime := ⟨hp⟩
  letI := Classical.decEq K
  have hwli : LinearIndependent (ZMod p) w := linearIndependent_of_vecSpanDim hp hw
  let v : {i // i ∈ I} → K := fun i => fj (φw (i.1, a i))
  have hvli : LinearIndependent (ZMod p) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let b : Fin q → ZMod p := fun k =>
      (if hk : k ∈ I then c ⟨k, hk⟩ else 0) + ∑ i : {i // i ∈ I}, c i * (a i).1 k
    have hbw : ∑ k : Fin q, b k • w k = 0 := by
      have h1 : ∑ i : {i // i ∈ I}, c i • v i = ∑ k : Fin q, b k • w k := by
        have hstep : ∑ i : {i // i ∈ I}, c i • v i =
            (∑ i : {i // i ∈ I}, c i • w i.1) +
            (∑ i : {i // i ∈ I}, ∑ k : Fin q, (c i * (a i).1 k) • w k) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          simp only [v, hφw i.1 (a i), dotK, smul_add, Finset.smul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro k _
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
        rw [hstep, Finset.sum_comm]
        have hfirst : ∑ i : {i // i ∈ I}, c i • w i.1 =
            ∑ k : Fin q, (if hk : k ∈ I then c ⟨k, hk⟩ else 0) • w k := by
          symm
          rw [← Finset.sum_subset (Finset.subset_univ I)]
          · rw [← Finset.sum_coe_sort I]
            apply Finset.sum_congr rfl
            intro i _
            simp [i.2]
          · intro k _ hk; simp [hk]
        rw [hfirst, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        simp only [b, add_smul, Finset.sum_smul]
      rw [← h1, hc]
    have hb0 : ∀ k : Fin q, b k = 0 := Fintype.linearIndependent_iff.mp hwli b hbw
    let cExt : Fin q → ZMod p := fun k => if hk : k ∈ I then c ⟨k, hk⟩ else 0
    have hcExt_eq : cExt = -(∑ i : {i // i ∈ I}, c i • (a i).1) := by
      funext k
      have hbk := hb0 k
      simp only [b] at hbk
      simp only [cExt, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact eq_neg_of_add_eq_zero_left hbk
    have hcExt_ker : cExt ∈ leftKer M := by
      rw [hcExt_eq]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ (fun i _ => ?_))
      exact Submodule.smul_mem _ (c i) (a i).2
    have hcExt_zero : cExt = 0 := by
      by_contra hne
      have hgt := (prove_claim_12 q r p hr hrq hp hpgt hplt M hM).2.2 cExt hcExt_ker hne
      have hsub : Finset.univ.filter (fun k : Fin q => cExt k ≠ 0) ⊆ I := by
        intro k hk
        have hne' := (Finset.mem_filter.mp hk).2
        by_contra hkI
        simp [cExt, hkI] at hne'
      have hle := Finset.card_le_card hsub
      rw [hI] at hle
      omega
    intro i
    have := congrFun hcExt_zero i.1
    simpa [cExt, i.2] using this
  have hset : (((I.attach.image (fun i => φw (i.1, a i))).image fj : Finset K) : Set K) = Set.range v := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and, Set.mem_range, v]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨φw (i.1, a i), ⟨i, rfl⟩, rfl⟩
  unfold spanDim
  rw [hset, finrank_span_eq_card hvli, Fintype.card_coe, hI]

noncomputable def MinitInv {p q r : ℕ} (hrq : r ≤ q)
    (M : Matrix (Fin q) (Fin r) (ZMod p)) : Matrix (Fin r) (Fin r) (ZMod p) :=
  (M.submatrix (fun k : Fin r => ⟨k.1, lt_of_lt_of_le k.2 hrq⟩) id)⁻¹

def initProjMat (p : ℕ) {q r : ℕ} (hrq : r ≤ q) : Matrix (Fin r) (Fin q) (ZMod p) :=
  Matrix.of (fun k j => if j.1 = k.1 then 1 else 0)

lemma initProjMat_mul {p q r : ℕ} (hrq : r ≤ q) (M : Matrix (Fin q) (Fin r) (ZMod p)) :
    initProjMat p hrq * M = M.submatrix (fun k : Fin r => ⟨k.1, lt_of_lt_of_le k.2 hrq⟩) id := by
  ext k j
  rw [Matrix.mul_apply]
  simp only [initProjMat, Matrix.of_apply, Matrix.submatrix_apply, id_eq]
  rw [Finset.sum_eq_single (⟨k.1, lt_of_lt_of_le k.2 hrq⟩ : Fin q)]
  · simp
  · intro l _ hne
    rw [if_neg (fun h => hne (Fin.ext h)), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Minit_isUnit_det {p q r : ℕ} (hrq : r ≤ q) {M : Matrix (Fin q) (Fin r) (ZMod p)}
    (hM : IsGenericMatrix M) :
    IsUnit (M.submatrix (fun k : Fin r => ⟨k.1, lt_of_lt_of_le k.2 hrq⟩) id).det := by
  let rows : Fin r ↪ Fin q := ⟨fun k => ⟨k.1, lt_of_lt_of_le k.2 hrq⟩,
    fun a b hab => by
      have hv : a.1 = b.1 := congrArg (Fin.val : Fin q → ℕ) hab
      exact Fin.ext hv⟩
  exact hM r rows (Function.Embedding.refl (Fin r))

noncomputable def absorberV {p q r : ℕ} {K : Type*} [Field K] [Algebra (ZMod p) K]
    (hrq : r ≤ q) (M : Matrix (Fin q) (Fin r) (ZMod p))
    (w : Fin q → K) (a : Fin r → leftKer M) : Fin q → K :=
  let mat : Matrix (Fin q) (Fin q) (ZMod p) :=
    M * MinitInv hrq M * (initProjMat p hrq + Matrix.of (fun k j => (a k).1 j))
  (mat.map (algebraMap (ZMod p) K)).mulVec w

noncomputable def absorberPhiA {p q r : ℕ} (hrq : r ≤ q)
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (a : Fin r → leftKer M) : Matrix (Fin q) (Fin q) (ZMod p) :=
  M * MinitInv hrq M * (initProjMat p hrq + Matrix.of (fun k j => (a k).1 j)) - 1

def absorberPhiPrimeA {p q r : ℕ}
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (a : Fin r → leftKer M) : Matrix (Fin q) (Fin q) (ZMod p) :=
  M * Matrix.of (fun k j => (a k).1 j)

lemma matOfKer_mul {p q r : ℕ} {M : Matrix (Fin q) (Fin r) (ZMod p)}
    (a : Fin r → leftKer M) :
    Matrix.of (fun k j => (a k).1 j) * M = 0 := by
  ext k j
  have hk : ((a k).1 ᵥ* M) j = 0 := congrFun (LinearMap.mem_ker.mp (a k).2) j
  simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using hk

lemma absorberPhiA_row_mem_leftKer {p q r : ℕ} (hrq : r ≤ q)
    {M : Matrix (Fin q) (Fin r) (ZMod p)} (hM : IsGenericMatrix M)
    (a : Fin r → leftKer M) (i : Fin q) :
    absorberPhiA hrq M a i ∈ leftKer M := by
  rw [leftKer, LinearMap.mem_ker]
  change (absorberPhiA hrq M a i) ᵥ* M = 0
  have hmat : absorberPhiA hrq M a * M = 0 := by
    unfold absorberPhiA
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.add_mul,
      matOfKer_mul, add_zero, initProjMat_mul,
      MinitInv, Matrix.nonsing_inv_mul _ (Minit_isUnit_det hrq hM), Matrix.mul_one, sub_self]
  funext j
  have := congrFun (congrFun hmat i) j
  simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using this

lemma absorberPhiPrimeA_row_mem_leftKer {p q r : ℕ}
    {M : Matrix (Fin q) (Fin r) (ZMod p)}
    (a : Fin r → leftKer M) (i : Fin q) :
    absorberPhiPrimeA M a i ∈ leftKer M := by
  rw [leftKer, LinearMap.mem_ker]
  change (absorberPhiPrimeA M a i) ᵥ* M = 0
  have hmat : absorberPhiPrimeA M a * M = 0 := by
    unfold absorberPhiPrimeA
    rw [Matrix.mul_assoc, matOfKer_mul, Matrix.mul_zero]
  funext j
  have := congrFun (congrFun hmat i) j
  simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using this

/-- Lemma 6.4 (Psi(phi^w) and Psi'(phi^w) are both K^r_q-decompositions of A^w). -/
def claim_14 : Prop :=
  ∀ (q r n p : ℕ) (hr : 1 ≤ r) (hrq : r < q),
    ∀ (hp : Nat.Prime p), 2 ^ (8 * q) < p → p < 2 ^ (9 * q) →
    ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K],
    ∀ (M : Matrix (Fin q) (Fin r) (ZMod p)) (hM : IsGenericMatrix M),
    ∀ (fj : Fin n → K), Function.Injective fj →
    ∀ (w : Fin q → K), vecSpanDim p w = q →
    ∀ (Mstarj : Finset (Finset (Fin n))),
      (∀ Q' ∈ Mstarj, Q'.card = q) →
    ∀ (φw : Fin q × leftKer M → Fin n),
      (∀ (i : Fin q) (x : leftKer M), fj (φw (i, x)) = w i + dotK x.1 w) →
      (∀ (φ' : Fin q → leftKer M) (a : Fin r → leftKer M),
        (∀ i : Fin q, fj (φw (i, φ' i)) = absorberV hrq.le M w a i) →
        Finset.univ.image (fun i : Fin q => φw (i, φ' i)) ∈ Mstarj) →
      letI : NeZero p := ⟨hp.ne_zero⟩
      letI := Fintype.ofFinite (leftKer M)
      let Aw : Finset (Finset (Fin n)) :=
        (Finset.powersetCard r (Finset.univ : Finset (Fin q))).biUnion (fun I =>
          (Finset.univ : Finset ({i // i ∈ I} → leftKer M)).image (fun a =>
            I.attach.image (fun i => φw (i.1, a i))))
      let Psi : Finset (Finset (Fin n)) :=
        (Finset.univ : Finset (Fin r → leftKer M)).image (fun a =>
          Finset.univ.image (fun i : Fin q =>
            φw (i, ⟨absorberPhiA hrq.le M a i, absorberPhiA_row_mem_leftKer hrq.le hM a i⟩)))
      let Psi' : Finset (Finset (Fin n)) :=
        (Finset.univ : Finset (Fin r → leftKer M)).image (fun a =>
          Finset.univ.image (fun i : Fin q =>
            φw (i, ⟨absorberPhiPrimeA M a i, absorberPhiPrimeA_row_mem_leftKer a i⟩)))
      IsKrqDecomp q r Aw Psi ∧ IsKrqDecomp q r Aw Psi'

theorem prove_claim_14 : claim_14 := by
  intro q r n p hr hrq hp hpgt hplt K _ _ _ M hM fj hfj w hw Mstarj hMstarj φw hφw1 hφw2
  haveI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI := Fintype.ofFinite (leftKer M)
  have hwli : LinearIndependent (ZMod p) w := linearIndependent_of_vecSpanDim hp hw
  -- Step 1: Prove φw is injective (handles both r >= 2 and r = 1 via hφw2)
  have hφw_inj : Function.Injective φw := by
    rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ hEq
    have hfjEq : w i₁ + dotK x₁.1 w = w i₂ + dotK x₂.1 w := by
      rw [← hφw1 i₁ x₁, ← hφw1 i₂ x₂, hEq]
    let e₁ : Fin q → ZMod p := Pi.single i₁ 1
    let e₂ : Fin q → ZMod p := Pi.single i₂ 1
    have hlin : ∑ k : Fin q, ((e₁ k - e₂ k) + (x₁.1 k - x₂.1 k)) • w k = 0 := by
      have h1 : w i₁ + dotK x₁.1 w - (w i₂ + dotK x₂.1 w) = 0 := sub_eq_zero.mpr hfjEq
      rw [← h1]
      have hs1 : ∑ k : Fin q, e₁ k • w k = w i₁ := by
        rw [Finset.sum_eq_single i₁]
        · simp [e₁]
        · intro k _ hne; simp [e₁, Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ i₁) h
      have hs2 : ∑ k : Fin q, e₂ k • w k = w i₂ := by
        rw [Finset.sum_eq_single i₂]
        · simp [e₂]
        · intro k _ hne; simp [e₂, Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ i₂) h
      have hdx1 : dotK x₁.1 w = ∑ k : Fin q, (x₁.1 k) • w k := by
        unfold dotK; apply Finset.sum_congr rfl; intro k _; rw [Algebra.smul_def]
      have hdx2 : dotK x₂.1 w = ∑ k : Fin q, (x₂.1 k) • w k := by
        unfold dotK; apply Finset.sum_congr rfl; intro k _; rw [Algebra.smul_def]
      rw [hdx1, hdx2, ← hs1, ← hs2]
      simp only [add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      abel
    have hcoeff := Fintype.linearIndependent_iff.mp hwli _ hlin
    have hdiff_ker : e₁ - e₂ ∈ leftKer M := by
      have hEqVec : e₁ - e₂ = x₂.1 - x₁.1 := by
        funext k
        have hk := hcoeff k
        simp only [Pi.sub_apply]
        have : e₁ k - e₂ k = -(x₁.1 k - x₂.1 k) := eq_neg_of_add_eq_zero_left hk
        rw [this]; ring
      rw [hEqVec]
      exact Submodule.sub_mem _ x₂.2 x₁.2
    have hi_eq : i₁ = i₂ := by
      by_contra hine
      by_cases hr2 : 2 ≤ r
      · have hne0 : e₁ - e₂ ≠ 0 := by
          intro h0
          have := congrFun h0 i₁
          simp [e₁, e₂, Pi.single_eq_of_ne hine] at this
        have hgt := (prove_claim_12 q r p hr hrq hp hpgt hplt M hM).2.2 _ hdiff_ker hne0
        have hsub : Finset.univ.filter (fun k : Fin q => (e₁ - e₂) k ≠ 0) ⊆ {i₁, i₂} := by
          intro k hk
          have hkne := (Finset.mem_filter.mp hk).2
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra hnot
          push_neg at hnot
          simp [e₁, e₂, Pi.single_eq_of_ne hnot.1, Pi.single_eq_of_ne hnot.2] at hkne
        have hle := (Finset.card_le_card hsub).trans (Finset.card_le_two)
        omega
      · have hr1 : r = 1 := by omega
        subst hr1
        -- Use hφw2 with a = 0 to prove distinct rows of M when r = 1
        let a0 : Fin 1 → leftKer M := fun _ => 0
        let Pmat : Matrix (Fin q) (Fin q) (ZMod p) :=
          M * MinitInv hrq.le M * (initProjMat p hrq.le + Matrix.of (fun k j => (a0 k).1 j))
        let φ0 : Fin q → leftKer M := fun i =>
          ⟨absorberPhiA hrq.le M a0 i, absorberPhiA_row_mem_leftKer hrq.le hM a0 i⟩
        have hφ0V : ∀ i : Fin q, fj (φw (i, φ0 i)) = absorberV hrq.le M w a0 i := by
          intro i
          rw [hφw1 i (φ0 i)]
          dsimp only [φ0]
          unfold dotK absorberV absorberPhiA
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply]
          have hsplit : ∑ k : Fin q,
              algebraMap (ZMod p) K (Pmat i k - if i = k then 1 else 0) * w k =
              (∑ k : Fin q, algebraMap (ZMod p) K (Pmat i k) * w k) - w i := by
            trans ∑ k : Fin q, (algebraMap (ZMod p) K (Pmat i k) * w k -
                (if i = k then w k else 0))
            · apply Finset.sum_congr rfl
              intro k _
              rw [map_sub, sub_mul]
              split_ifs <;> simp
            · rw [Finset.sum_sub_distrib]
              congr 1
              rw [Finset.sum_eq_single i]
              · simp
              · intro k _ hne; simp [hne.symm]
              · intro h; exact absurd (Finset.mem_univ i) h
          change w i + ∑ k : Fin q,
              algebraMap (ZMod p) K (Pmat i k - if i = k then 1 else 0) * w k =
              ∑ k : Fin q, algebraMap (ZMod p) K (Pmat i k) * w k
          rw [hsplit]
          abel
        have hmem := hφw2 φ0 a0 hφ0V
        have hcardq := hMstarj _ hmem
        have hinj0 : Function.Injective (fun i : Fin q => φw (i, φ0 i)) := by
          have hcard_eq : (Finset.univ.image (fun i : Fin q => φw (i, φ0 i))).card =
              (Finset.univ : Finset (Fin q)).card := by
            rw [hcardq, Finset.card_univ, Fintype.card_fin]
          have h := Finset.injOn_of_card_image_eq hcard_eq
          intro a b hab
          exact h (Finset.mem_univ a) (Finset.mem_univ b) hab
        have hVeq : absorberV hrq.le M w a0 i₁ = absorberV hrq.le M w a0 i₂ := by
          have hrowEq : M i₁ 0 = M i₂ 0 := by
            have hker := congrFun (LinearMap.mem_ker.mp hdiff_ker) 0
            change ∑ k : Fin q, (e₁ k - e₂ k) * M k 0 = 0 at hker
            have hs1 : ∑ k : Fin q, e₁ k * M k 0 = M i₁ 0 := by
              rw [Finset.sum_eq_single i₁]
              · simp [e₁]
              · intro k _ hne; simp [e₁, Pi.single_eq_of_ne hne]
              · intro h; exact absurd (Finset.mem_univ i₁) h
            have hs2 : ∑ k : Fin q, e₂ k * M k 0 = M i₂ 0 := by
              rw [Finset.sum_eq_single i₂]
              · simp [e₂]
              · intro k _ hne; simp [e₂, Pi.single_eq_of_ne hne]
              · intro h; exact absurd (Finset.mem_univ i₂) h
            have hsub : ∑ k : Fin q, (e₁ k - e₂ k) * M k 0 = M i₁ 0 - M i₂ 0 := by
              simp only [sub_mul, Finset.sum_sub_distrib, hs1, hs2]
            rw [hsub] at hker
            exact sub_eq_zero.mp hker
          have hmatRow : ∀ k : Fin q, Pmat i₁ k = Pmat i₂ k := by
            intro k
            dsimp only [Pmat]
            rw [Matrix.mul_assoc M]
            rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_one, hrowEq]
          unfold absorberV
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
          apply Finset.sum_congr rfl
          intro k _
          exact congrArg (fun x => algebraMap (ZMod p) K x * w k) (hmatRow k)
        have hphiEq : φw (i₁, φ0 i₁) = φw (i₂, φ0 i₂) :=
          hfj ((hφ0V i₁).trans (hVeq.trans (hφ0V i₂).symm))
        exact hine (hinj0 hphiEq)
    subst hi_eq
    have hx_eq : x₁ = x₂ := by
      apply Subtype.ext
      funext k
      have hk := hcoeff k
      simp only [e₁, e₂, sub_self, zero_add] at hk
      exact sub_eq_zero.mp hk
    rw [hx_eq]
  -- Step 2: Now prove both Psi and Psi' are K^r_q-decompositions of Aw
  let Aw : Finset (Finset (Fin n)) :=
    (Finset.powersetCard r (Finset.univ : Finset (Fin q))).biUnion (fun I =>
      (Finset.univ : Finset ({i // i ∈ I} → leftKer M)).image (fun a =>
        I.attach.image (fun i => φw (i.1, a i))))
  let cliqueOf : (Fin q → leftKer M) → Finset (Fin n) := fun ψ =>
    Finset.univ.image (fun i : Fin q => φw (i, ψ i))
  have hclique_card : ∀ ψ : Fin q → leftKer M, (cliqueOf ψ).card = q := by
    intro ψ
    unfold cliqueOf
    rw [Finset.card_image_of_injective]
    · simp
    · intro i₁ i₂ hEq
      exact congrArg Prod.fst (hφw_inj hEq)
  have hclique_sub : ∀ ψ : Fin q → leftKer M, cliqueEdges r (cliqueOf ψ) ⊆ Aw := by
    intro ψ e he
    rw [cliqueEdges, Finset.mem_powersetCard] at he
    let I : Finset (Fin q) := Finset.univ.filter (fun i : Fin q => φw (i, ψ i) ∈ e)
    have heImg : I.attach.image (fun i => φw (i.1, ψ i.1)) = e := by
      ext v
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, I, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hve
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (he.1 hve)
        exact ⟨i, hi.symm ▸ hve, hi⟩
    have hIcard : I.card = r := by
      have h1 := congrArg Finset.card heImg
      rw [he.2, Finset.card_image_of_injective, Finset.card_attach] at h1
      · exact h1
      · intro a b hab
        exact Subtype.ext (congrArg Prod.fst (hφw_inj hab))
    rw [Finset.mem_biUnion]
    refine ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIcard⟩, ?_⟩
    rw [Finset.mem_image]
    exact ⟨fun i => ψ i.1, Finset.mem_univ _, heImg⟩
  have hedge_in_clique_iff : ∀ (ψ : Fin q → leftKer M) (I : Finset (Fin q)) (hI : I.card = r)
      (a : {i // i ∈ I} → leftKer M),
      I.attach.image (fun i => φw (i.1, a i)) ∈ cliqueEdges r (cliqueOf ψ) ↔
      ∀ i : {i // i ∈ I}, ψ i.1 = a i := by
    intro ψ I hI a
    rw [cliqueEdges, Finset.mem_powersetCard]
    have hcard : (I.attach.image (fun i => φw (i.1, a i))).card = I.card := by
      rw [Finset.card_image_of_injective, Finset.card_attach]
      intro x y hxy
      exact Subtype.ext (congrArg Prod.fst (hφw_inj hxy))
    constructor
    · rintro ⟨hsub, _⟩ i
      have hmem : φw (i.1, a i) ∈ cliqueOf ψ :=
        hsub (Finset.mem_image_of_mem _ (Finset.mem_attach I i))
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      have hpair := hφw_inj hj
      have hji : j = i.1 := congrArg Prod.fst hpair
      subst hji
      exact congrArg Prod.snd hpair
    · intro hmatch
      refine ⟨?_, by rw [hcard, hI]⟩
      intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      rw [← hmatch i]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i.1)
  let Minit : Matrix (Fin r) (Fin r) (ZMod p) :=
    M.submatrix (fun k : Fin r => ⟨k.1, lt_of_lt_of_le k.2 hrq.le⟩) id
  have hMinit_unit : IsUnit Minit.det := Minit_isUnit_det hrq.le hM
  let rowA : (Fin r → leftKer M) → (Fin q → leftKer M) := fun a i =>
    ⟨absorberPhiA hrq.le M a i, absorberPhiA_row_mem_leftKer hrq.le hM a i⟩
  let rowA' : (Fin r → leftKer M) → (Fin q → leftKer M) := fun a i =>
    ⟨absorberPhiPrimeA M a i, absorberPhiPrimeA_row_mem_leftKer a i⟩
  constructor
  · -- Decomposition Psi
    refine ⟨?_, ?_⟩
    · intro Q' hQ'
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hQ'
      exact ⟨hclique_card (rowA a), hclique_sub (rowA a)⟩
    · intro e he
      obtain ⟨I, hIpow, heI⟩ := Finset.mem_biUnion.mp he
      have hI : I.card = r := (Finset.mem_powersetCard.mp hIpow).2
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp heI
      let eI := equivFinOfCard I hI
      let A_edge : Matrix (Fin r) (Fin q) (ZMod p) := Matrix.of (fun k j => (a (eI.symm k)).1 j)
      have hA_edge_mul : A_edge * M = 0 := by
        ext k j
        have hk := congrFun (LinearMap.mem_ker.mp (a (eI.symm k)).2) j
        simpa [A_edge, Matrix.mul_apply, Matrix.vecMul, dotProduct] using hk
      let Bmat : Matrix (Fin r) (Fin q) (ZMod p) :=
        Minit * (submatrixRows M I hI)⁻¹ * (coordProjMat (p := p) I hI + A_edge) - initProjMat p hrq.le
      have hBmat_ker : ∀ k : Fin r, Bmat k ∈ leftKer M := by
        intro k
        rw [leftKer, LinearMap.mem_ker]
        change (Bmat k) ᵥ* M = 0
        have hBM : Bmat * M = 0 := by
          unfold Bmat
          rw [Matrix.sub_mul, initProjMat_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.add_mul,
            hA_edge_mul, add_zero, coordProjMat_mul_eq_submatrixRows,
            Matrix.nonsing_inv_mul _ (submatrixRows_isUnit_det hM I hI),
            Matrix.mul_one, sub_self]
        funext j
        have := congrFun (congrFun hBM k) j
        simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using this
      let a' : Fin r → leftKer M := fun k => ⟨Bmat k, hBmat_ker k⟩
      have hmatch : ∀ i : {i // i ∈ I}, rowA a' i.1 = a i := by
        intro i
        apply Subtype.ext
        have hsub : coordProjMat (p := p) I hI * absorberPhiA hrq.le M a' = A_edge := by
          unfold absorberPhiA
          rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            coordProjMat_mul_eq_submatrixRows]
          have hadd : initProjMat p hrq.le + Matrix.of (fun k j => (a' k).1 j) =
              Minit * (submatrixRows M I hI)⁻¹ * (coordProjMat (p := p) I hI + A_edge) := by
            ext k j; simp [a', Bmat]
          rw [hadd, Matrix.mul_assoc (submatrixRows M I hI),
            ← Matrix.mul_assoc (MinitInv hrq.le M), ← Matrix.mul_assoc (MinitInv hrq.le M),
            MinitInv, Matrix.nonsing_inv_mul _ hMinit_unit, Matrix.one_mul,
            ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (submatrixRows_isUnit_det hM I hI),
            Matrix.one_mul, add_sub_cancel_left]
        funext j
        have hkj := congrFun (congrFun hsub (eI i)) j
        have hLHS : (coordProjMat (p := p) I hI * absorberPhiA hrq.le M a') (eI i) j =
            absorberPhiA hrq.le M a' i.1 j := by
          simp only [Matrix.mul_apply, coordProjMat, Matrix.of_apply]
          rw [Finset.sum_eq_single i.1]
          · simp [eI]
          · intro l _ hne
            rw [if_neg]
            · simp
            · simpa [eI] using hne.symm
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hLHS] at hkj
        simpa [rowA, A_edge, eI] using hkj
      refine ⟨cliqueOf (rowA a'), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ a'),
        (hedge_in_clique_iff (rowA a') I hI a).mpr hmatch⟩, ?_⟩
      rintro Q₂ ⟨hQ₂mem, heQ₂⟩
      obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp hQ₂mem
      have hbmatch := (hedge_in_clique_iff (rowA b') I hI a).mp heQ₂
      have hbEq : b' = a' := by
        have hsub : coordProjMat (p := p) I hI * absorberPhiA hrq.le M b' = A_edge := by
          ext k j
          have hLHS : (coordProjMat (p := p) I hI * absorberPhiA hrq.le M b') k j =
              absorberPhiA hrq.le M b' (eI.symm k).1 j := by
            simp only [Matrix.mul_apply, coordProjMat, Matrix.of_apply]
            rw [Finset.sum_eq_single (eI.symm k).1]
            · simp [eI]
            · intro l _ hne
              rw [if_neg (Ne.symm hne), zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hLHS]
          have := congrFun (congrArg Subtype.val (hbmatch (eI.symm k))) j
          simpa [rowA, A_edge] using this
        have hlin : submatrixRows M I hI * MinitInv hrq.le M *
            (initProjMat p hrq.le + Matrix.of (fun k j => (b' k).1 j)) =
            coordProjMat (p := p) I hI + A_edge := by
          unfold absorberPhiA at hsub
          rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            coordProjMat_mul_eq_submatrixRows] at hsub
          exact eq_add_of_sub_eq' hsub
        have hinv := congrArg (fun X => Minit * (submatrixRows M I hI)⁻¹ * X) hlin
        rw [Matrix.mul_assoc Minit, ← Matrix.mul_assoc (submatrixRows M I hI)⁻¹,
          ← Matrix.mul_assoc (submatrixRows M I hI)⁻¹,
          Matrix.nonsing_inv_mul _ (submatrixRows_isUnit_det hM I hI),
          Matrix.one_mul, ← Matrix.mul_assoc Minit, MinitInv,
          Matrix.mul_nonsing_inv _ hMinit_unit, Matrix.one_mul] at hinv
        funext k
        apply Subtype.ext
        funext j
        have hkj := congrFun (congrFun hinv k) j
        simp only [Matrix.add_apply, Matrix.of_apply] at hkj
        simp only [a', Bmat, Matrix.sub_apply]
        exact eq_sub_of_add_eq' hkj
      rw [hbEq]
  · -- Decomposition Psi'
    refine ⟨?_, ?_⟩
    · intro Q' hQ'
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hQ'
      exact ⟨hclique_card (rowA' a), hclique_sub (rowA' a)⟩
    · intro e he
      obtain ⟨I, hIpow, heI⟩ := Finset.mem_biUnion.mp he
      have hI : I.card = r := (Finset.mem_powersetCard.mp hIpow).2
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp heI
      let eI := equivFinOfCard I hI
      let A_edge : Matrix (Fin r) (Fin q) (ZMod p) := Matrix.of (fun k j => (a (eI.symm k)).1 j)
      have hA_edge_mul : A_edge * M = 0 := by
        ext k j
        have hk := congrFun (LinearMap.mem_ker.mp (a (eI.symm k)).2) j
        simpa [A_edge, Matrix.mul_apply, Matrix.vecMul, dotProduct] using hk
      let Bmat : Matrix (Fin r) (Fin q) (ZMod p) := (submatrixRows M I hI)⁻¹ * A_edge
      have hBmat_ker : ∀ k : Fin r, Bmat k ∈ leftKer M := by
        intro k
        rw [leftKer, LinearMap.mem_ker]
        change (Bmat k) ᵥ* M = 0
        have hBM : Bmat * M = 0 := by
          unfold Bmat
          rw [Matrix.mul_assoc, hA_edge_mul, Matrix.mul_zero]
        funext j
        have := congrFun (congrFun hBM k) j
        simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using this
      let a' : Fin r → leftKer M := fun k => ⟨Bmat k, hBmat_ker k⟩
      have hmatch : ∀ i : {i // i ∈ I}, rowA' a' i.1 = a i := by
        intro i
        apply Subtype.ext
        have hsub : coordProjMat (p := p) I hI * absorberPhiPrimeA M a' = A_edge := by
          unfold absorberPhiPrimeA
          rw [← Matrix.mul_assoc, coordProjMat_mul_eq_submatrixRows]
          have hmatEq : Matrix.of (fun k j => (a' k).1 j) = (submatrixRows M I hI)⁻¹ * A_edge := by
            ext k j; rfl
          rw [hmatEq, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (submatrixRows_isUnit_det hM I hI),
            Matrix.one_mul]
        funext j
        have hkj := congrFun (congrFun hsub (eI i)) j
        have hLHS : (coordProjMat (p := p) I hI * absorberPhiPrimeA M a') (eI i) j =
            absorberPhiPrimeA M a' i.1 j := by
          simp only [Matrix.mul_apply, coordProjMat, Matrix.of_apply]
          rw [Finset.sum_eq_single i.1]
          · simp [eI]
          · intro l _ hne
            rw [if_neg]
            · simp
            · simpa [eI] using hne.symm
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hLHS] at hkj
        simpa [rowA', A_edge, eI] using hkj
      refine ⟨cliqueOf (rowA' a'), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ a'),
        (hedge_in_clique_iff (rowA' a') I hI a).mpr hmatch⟩, ?_⟩
      rintro Q₂ ⟨hQ₂mem, heQ₂⟩
      obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp hQ₂mem
      have hbmatch := (hedge_in_clique_iff (rowA' b') I hI a).mp heQ₂
      have hbEq : b' = a' := by
        have hsub : submatrixRows M I hI * Matrix.of (fun k j => (b' k).1 j) = A_edge := by
          rw [← coordProjMat_mul_eq_submatrixRows, Matrix.mul_assoc]
          ext k j
          have hLHS : (coordProjMat (p := p) I hI * absorberPhiPrimeA M b') k j =
              absorberPhiPrimeA M b' (eI.symm k).1 j := by
            simp only [Matrix.mul_apply, coordProjMat, Matrix.of_apply]
            rw [Finset.sum_eq_single (eI.symm k).1]
            · simp [eI]
            · intro l _ hne
              rw [if_neg (Ne.symm hne), zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          change (coordProjMat (p := p) I hI * absorberPhiPrimeA M b') k j = A_edge k j
          rw [hLHS]
          have := congrFun (congrArg Subtype.val (hbmatch (eI.symm k))) j
          simpa [rowA', A_edge] using this
        have hinv := congrArg ((submatrixRows M I hI)⁻¹ * ·) hsub
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (submatrixRows_isUnit_det hM I hI),
          Matrix.one_mul] at hinv
        funext k
        apply Subtype.ext
        funext j
        exact congrFun (congrFun hinv k) j
      rw [hbEq]

def completeQPartiteRGraph (q r p : ℕ) : Finset (Finset (Fin q × Fin p)) :=
  (Finset.univ.powersetCard r).filter (fun e => (e.image Prod.fst).card = r)

/-- Lemma 6.5 (existence of two K^r_q-decompositions of K^r_q(p) with exchange properties). -/
def claim_15 : Prop :=
  ∀ (q r p : ℕ), 1 ≤ r → r < q →
    Nat.Prime p → 2 ^ (8 * q) < p → p < 2 ^ (9 * q) →
    ∃ (Υ Υ' : Finset (Finset (Fin q × Fin p))),
      IsKrqDecomp q r (completeQPartiteRGraph q r p) Υ ∧
      IsKrqDecomp q r (completeQPartiteRGraph q r p) Υ' ∧
      (∀ f ∈ Υ, ∀ f' ∈ Υ', (f ∩ f').card ≤ r) ∧
      (∀ f ∈ Υ, ∀ f' ∈ Υ', ∀ f'' ∈ Υ',
        f' ≠ f'' → (f ∩ f').card = r → (f ∩ f'').card = r →
        Disjoint (f' \ f) (f'' \ f))

lemma card_singular_submatrix_le {q r p : ℕ} (hp : Nat.Prime p) (hrq : r < q)
    (R : Finset (Fin q)) (C : Finset (Fin r)) (hRC : R.card = C.card) (hpos : 1 ≤ R.card) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    (Finset.univ.filter (fun M : Matrix (Fin q) (Fin r) (ZMod p) =>
      (M.submatrix (fun k : Fin R.card => ((equivFinOfCard R rfl).symm k).1)
        (fun k : Fin R.card => ((equivFinOfCard C hRC.symm).symm k).1)).det = 0)).card ≤
      q * p ^ (q * r - 1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  set k := R.card
  let eR : {i // i ∈ R} ≃ Fin k := equivFinOfCard R rfl
  let eC : {j // j ∈ C} ≃ Fin k := equivFinOfCard C hRC.symm
  let rIdx : Fin k → Fin q := fun t => (eR.symm t).1
  let cIdx : Fin k → Fin r := fun t => (eC.symm t).1
  have hrInj : Function.Injective rIdx := fun a b h => eR.symm.injective (Subtype.ext h)
  have hcInj : Function.Injective cIdx := fun a b h => eC.symm.injective (Subtype.ext h)
  let bad := Finset.univ.filter (fun M : Matrix (Fin q) (Fin r) (ZMod p) =>
    (M.submatrix rIdx cIdx).det = 0)
  let badAt (t : Fin k) (lam : Fin k → ZMod p) : Finset (Matrix (Fin q) (Fin r) (ZMod p)) :=
    Finset.univ.filter (fun M =>
      ∀ s : Fin k, M (rIdx t) (cIdx s) = ∑ u ∈ Finset.univ.erase t, lam u * M (rIdx u) (cIdx s))
  have hcov : bad ⊆ (Finset.univ : Finset (Fin k)).biUnion (fun t =>
      ((Finset.univ : Finset (Fin k → ZMod p)).filter (fun lam => lam t = 0)).biUnion (fun lam =>
        badAt t lam)) := by
    intro M hM
    have hdet0 : (M.submatrix rIdx cIdx).det = 0 := (Finset.mem_filter.mp hM).2
    have hdep : ¬ LinearIndependent (ZMod p) (fun t : Fin k => (M.submatrix rIdx cIdx) t) := by
      intro hli
      let A := M.submatrix rIdx cIdx
      have hinj : Function.Injective A.vecMulLinear := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro g hg
        have hg' : ∑ t : Fin k, g t • A t = 0 := by
          funext s
          have := congrFun (LinearMap.mem_ker.mp hg) s
          simpa [Matrix.vecMul, dotProduct] using this
        funext t
        exact Fintype.linearIndependent_iff.mp hli g hg' t
      have hbij : Function.Bijective A.vecMulLinear :=
        ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      let eLin : (Fin k → ZMod p) ≃ₗ[ZMod p] (Fin k → ZMod p) :=
        LinearEquiv.ofBijective A.vecMulLinear hbij
      let B : Matrix (Fin k) (Fin k) (ZMod p) := LinearMap.toMatrix' eLin.symm.toLinearMap
      have hEq : Bᵀ * A = 1 := by
        ext i' j'
        have h1' := congrFun (eLin.apply_symm_apply (Pi.single i' (1 : ZMod p))) j'
        have h2' : (eLin (eLin.symm (Pi.single i' 1))) j' = (Bᵀ * A) i' j' := by
          change (eLin.symm (Pi.single i' 1) ᵥ* A) j' = _
          simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, B,
            LinearMap.toMatrix'_apply]
          rfl
        rw [← h2', h1', Matrix.one_apply, Pi.single_apply]
        by_cases hij : i' = j' <;> simp [hij, eq_comm]
      have hdet : (Bᵀ * A).det = 1 := by rw [hEq, Matrix.det_one]
      rw [Matrix.det_mul, hdet0, mul_zero] at hdet
      exact zero_ne_one hdet
    rw [Fintype.linearIndependent_iff] at hdep
    push_neg at hdep
    obtain ⟨g, hgsum, t, hgt⟩ := hdep
    let lam : Fin k → ZMod p := fun u => if u = t then 0 else -(g t)⁻¹ * g u
    rw [Finset.mem_biUnion]
    refine ⟨t, Finset.mem_univ t, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨lam, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [lam]⟩, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun s => ?_⟩
    have hs := congrFun hgsum s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.submatrix_apply] at hs
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at hs
    have heq1 : g t * M (rIdx t) (cIdx s) =
        - ∑ u ∈ Finset.univ.erase t, g u * M (rIdx u) (cIdx s) := eq_neg_of_add_eq_zero_left hs
    have heq2 := congrArg ((g t)⁻¹ * ·) heq1
    rw [← mul_assoc, inv_mul_cancel₀ hgt, one_mul, mul_neg, ← neg_mul, Finset.mul_sum] at heq2
    rw [heq2]
    apply Finset.sum_congr rfl
    intro u hu
    have hne : u ≠ t := Finset.ne_of_mem_erase hu
    simp only [lam, if_neg hne]
    ring
  have hcard_badAt : ∀ t lam, (badAt t lam).card ≤ p ^ (q * r - k) := by
    intro t lam
    let fixed : Finset (Fin q × Fin r) := Finset.univ.image (fun s : Fin k => (rIdx t, cIdx s))
    have hfixed_card : fixed.card = k := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro s₁ s₂ hEq; exact hcInj (congrArg Prod.snd hEq)
    let rest : Finset (Fin q × Fin r) := Finset.univ \ fixed
    have hrest_card : rest.card = q * r - k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, hfixed_card]
    have hpow : p ^ (q * r - k) = Fintype.card ({x // x ∈ rest} → ZMod p) := by
      rw [Fintype.card_fun, Fintype.card_coe, ZMod.card, hrest_card]
    rw [hpow, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun M x => M x.1.1 x.1.2)
      (fun _ _ => Finset.mem_univ _) ?_
    intro M₁ hM₁ M₂ hM₂ hEq
    have h1 := (Finset.mem_filter.mp hM₁).2
    have h2 := (Finset.mem_filter.mp hM₂).2
    have hrest_eq : ∀ i j, (i, j) ∉ fixed → M₁ i j = M₂ i j := by
      intro i j hij
      exact congrFun hEq ⟨(i, j), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hij⟩⟩
    ext i j
    by_cases hij : (i, j) ∈ fixed
    · obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hij
      have hi : rIdx t = i := congrArg Prod.fst hs
      have hj : cIdx s = j := congrArg Prod.snd hs
      subst hi hj
      rw [h1 s, h2 s]
      apply Finset.sum_congr rfl
      intro u hu
      have hne : u ≠ t := Finset.ne_of_mem_erase hu
      have hnotin : (rIdx u, cIdx s) ∉ fixed := by
        intro hmem
        obtain ⟨s', _, hs'⟩ := Finset.mem_image.mp hmem
        exact hne (hrInj (congrArg Prod.fst hs').symm)
      rw [hrest_eq _ _ hnotin]
    · exact hrest_eq i j hij
  have hcard_lam : ∀ t : Fin k,
      ((Finset.univ : Finset (Fin k → ZMod p)).filter (fun lam => lam t = 0)).card = p ^ (k - 1) := by
    intro t
    have hpow : p ^ (k - 1) = Fintype.card ({u : Fin k // u ≠ t} → ZMod p) := by
      rw [Fintype.card_fun, ZMod.card, card_ne t, Fintype.card_fin]
    rw [hpow, ← Finset.card_univ]
    refine Finset.card_bij (fun lam _ u => lam u.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro l₁ hl₁ l₂ hl₂ hEq
      funext u
      by_cases hut : u = t
      · subst hut; exact (Finset.mem_filter.mp hl₁).2.trans (Finset.mem_filter.mp hl₂).2.symm
      · exact congrFun hEq ⟨u, hut⟩
    · intro f _
      refine ⟨fun u => if hu : u = t then 0 else f ⟨u, hu⟩, ?_, ?_⟩
      · simp
      · funext ⟨u, hu⟩; simp [hu]
  have hkle_qr : k ≤ q * r := by
    have h1 : k ≤ r := by
      rw [show k = C.card from hRC]
      simpa using Finset.card_le_univ C
    have h2 : 1 ≤ q := by omega
    nlinarith
  have hk_le_q : k ≤ q := by
    simpa [k] using Finset.card_le_univ R
  change bad.card ≤ q * p ^ (q * r - 1)
  calc bad.card
      ≤ ∑ t : Fin k, ∑ lam ∈ (Finset.univ : Finset (Fin k → ZMod p)).filter (fun lam => lam t = 0),
          (badAt t lam).card :=
        (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans
          (Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)))
    _ ≤ ∑ t : Fin k, ∑ _lam ∈ (Finset.univ : Finset (Fin k → ZMod p)).filter (fun lam => lam t = 0),
          p ^ (q * r - k) :=
        Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => hcard_badAt _ _))
    _ = ∑ t : Fin k, p ^ (k - 1) * p ^ (q * r - k) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.sum_const, hcard_lam t, smul_eq_mul]
    _ = k * p ^ (q * r - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← pow_add]
        have : (k - 1) + (q * r - k) = q * r - 1 := by omega
        rw [this]
    _ ≤ q * p ^ (q * r - 1) := Nat.mul_le_mul_right _ hk_le_q

theorem prove_claim_15 : claim_15 := by
  intro q r p hr hrq hp hpgt hplt
  haveI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  -- Step 1: Existence of matrix M' with IsGenericMatrix M' and all entries of M'_i (M'_I)^(-1) nonzero
  have hM'_ex : ∃ M' : Matrix (Fin q) (Fin r) (ZMod p),
      IsGenericMatrix M' ∧
      ∀ (I : Finset (Fin q)) (hI : I.card = r) (i : Fin q), i ∉ I →
        ∀ k : Fin r, (M' i ᵥ* (submatrixRows M' I hI)⁻¹) k ≠ 0 := by
    let bad1 : Finset (Matrix (Fin q) (Fin r) (ZMod p)) :=
      ((Finset.univ : Finset (Finset (Fin q))) ×ˢ (Finset.univ : Finset (Finset (Fin r)))).biUnion
        (fun RC =>
          if h : RC.1.card = RC.2.card ∧ 1 ≤ RC.1.card then
            Finset.univ.filter (fun M =>
              (M.submatrix (fun k : Fin RC.1.card => ((equivFinOfCard RC.1 rfl).symm k).1)
                (fun k : Fin RC.1.card => ((equivFinOfCard RC.2 h.1.symm).symm k).1)).det = 0)
          else ∅)
    let bad2 : Finset (Matrix (Fin q) (Fin r) (ZMod p)) :=
      (Finset.powersetCard r (Finset.univ : Finset (Fin q))).biUnion (fun I =>
        (Finset.univ \ I).biUnion (fun i =>
          (Finset.univ : Finset (Fin r)).biUnion (fun k =>
            ((Finset.univ : Finset (Fin r → ZMod p)).filter (fun w => w k = 0)).biUnion (fun w =>
              Finset.univ.filter (fun M : Matrix (Fin q) (Fin r) (ZMod p) =>
                if hI : I.card = r then M i = w ᵥ* submatrixRows M I hI else False)))))
    have hbad1_card : bad1.card ≤ 2 ^ q * 2 ^ r * q * p ^ (q * r - 1) := by
      calc bad1.card
          ≤ ∑ RC ∈ (Finset.univ : Finset (Finset (Fin q))) ×ˢ (Finset.univ : Finset (Finset (Fin r))),
              (if h : RC.1.card = RC.2.card ∧ 1 ≤ RC.1.card then
                (Finset.univ.filter (fun M : Matrix (Fin q) (Fin r) (ZMod p) =>
                  (M.submatrix (fun k : Fin RC.1.card => ((equivFinOfCard RC.1 rfl).symm k).1)
                    (fun k : Fin RC.1.card => ((equivFinOfCard RC.2 h.1.symm).symm k).1)).det = 0)).card
              else 0) := by
            refine Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun RC _ => ?_))
            split_ifs <;> simp
        _ ≤ ∑ _RC ∈ (Finset.univ : Finset (Finset (Fin q))) ×ˢ (Finset.univ : Finset (Finset (Fin r))),
              (q * p ^ (q * r - 1)) := by
            apply Finset.sum_le_sum
            intro RC _
            split_ifs with h
            · exact card_singular_submatrix_le hp hrq RC.1 RC.2 h.1 h.2
            · exact Nat.zero_le _
        _ = 2 ^ q * 2 ^ r * q * p ^ (q * r - 1) := by
            rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Finset.card_univ,
              Fintype.card_finset, Fintype.card_finset, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
            ring
    have hbad2_card : bad2.card ≤ 2 ^ q * q * r * p ^ (q * r - 1) := by
      have hinner : ∀ (I : Finset (Fin q)) (hI : I.card = r) (i : Fin q) (hiI : i ∉ I)
          (w : Fin r → ZMod p),
          (Finset.univ.filter (fun M : Matrix (Fin q) (Fin r) (ZMod p) =>
            M i = w ᵥ* submatrixRows M I hI)).card ≤ p ^ ((q - 1) * r) := by
        intro I hI i hiI w
        have hpow : p ^ ((q - 1) * r) = Fintype.card ({l : Fin q // l ≠ i} → Fin r → ZMod p) := by
          rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
            card_ne i, Fintype.card_fin, ← pow_mul, mul_comm]
        rw [hpow, ← Finset.card_univ]
        refine Finset.card_le_card_of_injOn (fun M l j => M l.1 j)
          (fun _ _ => Finset.mem_univ _) ?_
        intro M₁ hM₁ M₂ hM₂ hEq
        have h1 := (Finset.mem_filter.mp hM₁).2
        have h2 := (Finset.mem_filter.mp hM₂).2
        have hother : ∀ l : Fin q, l ≠ i → M₁ l = M₂ l := fun l hl =>
          funext (fun j => congrFun (congrFun hEq ⟨l, hl⟩) j)
        ext l j
        by_cases hli : l = i
        · subst hli
          have hsubEq : submatrixRows M₁ I hI = submatrixRows M₂ I hI := by
            ext k c
            have hne : ((equivFinOfCard I hI).symm k).1 ≠ l :=
              fun h => hiI (h ▸ ((equivFinOfCard I hI).symm k).2)
            exact congrFun (hother _ hne) c
          exact congrFun (h1.trans (by rw [hsubEq]; exact h2.symm)) j
        · exact congrFun (hother l hli) j
      have hcard_w : ∀ k : Fin r,
          ((Finset.univ : Finset (Fin r → ZMod p)).filter (fun w => w k = 0)).card = p ^ (r - 1) := by
        intro k
        have hpow : p ^ (r - 1) = Fintype.card ({t : Fin r // t ≠ k} → ZMod p) := by
          rw [Fintype.card_fun, ZMod.card, card_ne k, Fintype.card_fin]
        rw [hpow, ← Finset.card_univ]
        refine Finset.card_bij (fun w _ t => w t.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro w₁ hw₁ w₂ hw₂ hEq
          funext t
          by_cases htk : t = k
          · subst htk; exact (Finset.mem_filter.mp hw₁).2.trans (Finset.mem_filter.mp hw₂).2.symm
          · exact congrFun hEq ⟨t, htk⟩
        · intro f _
          refine ⟨fun t => if ht : t = k then 0 else f ⟨t, ht⟩, by simp, ?_⟩
          funext ⟨t, ht⟩; simp [ht]
      calc bad2.card
          ≤ ∑ I ∈ Finset.powersetCard r (Finset.univ : Finset (Fin q)),
              ∑ i ∈ Finset.univ \ I,
                ∑ k : Fin r,
                  ∑ w ∈ (Finset.univ : Finset (Fin r → ZMod p)).filter (fun w => w k = 0),
                    (Finset.univ.filter (fun M : Matrix (Fin q) (Fin r) (ZMod p) =>
                      if hI : I.card = r then M i = w ᵥ* submatrixRows M I hI else False)).card :=
            Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ =>
              Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ =>
                Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ =>
                  Finset.card_biUnion_le))))))
        _ ≤ ∑ I ∈ Finset.powersetCard r (Finset.univ : Finset (Fin q)),
              ∑ _i ∈ Finset.univ \ I,
                ∑ _k : Fin r,
                  (p ^ (r - 1) * p ^ ((q - 1) * r)) := by
            apply Finset.sum_le_sum
            intro I hIpow
            have hI : I.card = r := (Finset.mem_powersetCard.mp hIpow).2
            apply Finset.sum_le_sum
            intro i hi
            have hiI : i ∉ I := (Finset.mem_sdiff.mp hi).2
            apply Finset.sum_le_sum
            intro k _
            calc ∑ w ∈ (Finset.univ : Finset (Fin r → ZMod p)).filter (fun w => w k = 0),
                    (Finset.univ.filter (fun M : Matrix (Fin q) (Fin r) (ZMod p) =>
                      if hI' : I.card = r then M i = w ᵥ* submatrixRows M I hI' else False)).card
                ≤ ∑ _w ∈ (Finset.univ : Finset (Fin r → ZMod p)).filter (fun w => w k = 0),
                    p ^ ((q - 1) * r) := by
                  apply Finset.sum_le_sum
                  intro w _
                  simp only [dif_pos hI]
                  exact hinner I hI i hiI w
              _ = p ^ (r - 1) * p ^ ((q - 1) * r) := by
                  rw [Finset.sum_const, hcard_w k, smul_eq_mul]
        _ ≤ 2 ^ q * q * r * p ^ (q * r - 1) := by
            have hexp : (r - 1) + (q - 1) * r = q * r - 1 := by
              have : q * r = (q - 1) * r + r := by
                have := Nat.sub_add_cancel (show 1 ≤ q by omega)
                calc q * r = ((q - 1) + 1) * r := by rw [this]
                  _ = (q - 1) * r + r := by ring
              omega
            have hpow : p ^ (r - 1) * p ^ ((q - 1) * r) = p ^ (q * r - 1) := by
              rw [← pow_add, hexp]
            simp only [hpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            have h1 : (Finset.powersetCard r (Finset.univ : Finset (Fin q))).card ≤ 2 ^ q := by
              rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
              exact Nat.choose_le_two_pow q r
            have h2 : ∀ I : Finset (Fin q), (Finset.univ \ I).card ≤ q := fun I =>
              (Finset.card_le_univ _).trans (by simp)
            calc ∑ I ∈ Finset.powersetCard r (Finset.univ : Finset (Fin q)),
                    (Finset.univ \ I).card * (r * p ^ (q * r - 1))
                ≤ ∑ _I ∈ Finset.powersetCard r (Finset.univ : Finset (Fin q)),
                    (q * (r * p ^ (q * r - 1))) :=
                  Finset.sum_le_sum (fun I _ => Nat.mul_le_mul_right _ (h2 I))
              _ = (Finset.powersetCard r (Finset.univ : Finset (Fin q))).card * (q * (r * p ^ (q * r - 1))) := by
                  rw [Finset.sum_const, smul_eq_mul]
              _ ≤ 2 ^ q * (q * (r * p ^ (q * r - 1))) := Nat.mul_le_mul_right _ h1
              _ = 2 ^ q * q * r * p ^ (q * r - 1) := by ring
    have hcoeff_lt : 2 ^ q * 2 ^ r * q + 2 ^ q * q * r < p := by
      have hq2 : q < 2 ^ q := Nat.lt_two_pow_self
      have hr2 : r < 2 ^ q := lt_trans hrq hq2
      have h2r : 2 ^ r ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hrq.le
      have h1 : 2 ^ q * 2 ^ r * q ≤ 2 ^ q * 2 ^ q * 2 ^ q := by
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h2r) hq2.le
      have h2 : 2 ^ q * q * r ≤ 2 ^ q * 2 ^ q * 2 ^ q := by
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hq2.le) hr2.le
      have h3 : 2 ^ q * 2 ^ q * 2 ^ q = 2 ^ (3 * q) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have h4 : 2 * 2 ^ (3 * q) ≤ 2 ^ (8 * q) := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have htot_lt : (bad1 ∪ bad2).card < (Finset.univ : Finset (Matrix (Fin q) (Fin r) (ZMod p))).card := by
      have huniv : (Finset.univ : Finset (Matrix (Fin q) (Fin r) (ZMod p))).card = p ^ (q * r) := by
        rw [Finset.card_univ]
        have h1 : Fintype.card (Matrix (Fin q) (Fin r) (ZMod p)) =
            Fintype.card (Fin q → Fin r → ZMod p) := Fintype.card_congr (Equiv.refl _)
        rw [h1, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card,
          ← pow_mul, mul_comm r q]
      rw [huniv]
      have hqr1 : 1 ≤ q * r := Nat.mul_pos (by omega) hr
      have hpow_eq : p * p ^ (q * r - 1) = p ^ (q * r) := by
        rw [← pow_succ', Nat.sub_add_cancel hqr1]
      calc (bad1 ∪ bad2).card ≤ bad1.card + bad2.card := Finset.card_union_le _ _
        _ ≤ 2 ^ q * 2 ^ r * q * p ^ (q * r - 1) + 2 ^ q * q * r * p ^ (q * r - 1) :=
            Nat.add_le_add hbad1_card hbad2_card
        _ = (2 ^ q * 2 ^ r * q + 2 ^ q * q * r) * p ^ (q * r - 1) := by ring
        _ < p * p ^ (q * r - 1) := Nat.mul_lt_mul_of_pos_right hcoeff_lt (Nat.pow_pos hp.pos)
        _ = p ^ (q * r) := hpow_eq
    obtain ⟨M', _, hM'not⟩ := Finset.exists_mem_notMem_of_card_lt_card htot_lt
    rw [Finset.mem_union, not_or] at hM'not
    have hM'gen : IsGenericMatrix M' := by
      intro k rows cols
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hk1 : 1 ≤ k := by omega
        let R : Finset (Fin q) := Finset.univ.image rows
        let C : Finset (Fin r) := Finset.univ.image cols
        have hRk : R.card = k := by rw [Finset.card_image_of_injective _ rows.injective]; simp
        have hCk : C.card = k := by rw [Finset.card_image_of_injective _ cols.injective]; simp
        have hRC : R.card = C.card := hRk.trans hCk.symm
        have hdet_ne : (M'.submatrix
            (fun t : Fin R.card => ((equivFinOfCard R rfl).symm t).1)
            (fun t : Fin R.card => ((equivFinOfCard C hRC.symm).symm t).1)).det ≠ 0 := by
          intro h0
          apply hM'not.1
          rw [Finset.mem_biUnion]
          refine ⟨(R, C), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
          rw [dif_pos ⟨hRC, by rw [hRk]; exact hk1⟩, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, h0⟩
        let σR : Fin k ≃ Fin R.card :=
          (Equiv.ofBijective (fun t : Fin k => (⟨rows t, Finset.mem_image_of_mem rows (Finset.mem_univ t)⟩ : {x // x ∈ R}))
            ⟨fun a b hab => rows.injective (congrArg Subtype.val hab),
             fun ⟨x, hx⟩ => by
               obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
               exact ⟨t, rfl⟩⟩).trans (equivFinOfCard R rfl)
        let σC : Fin k ≃ Fin R.card :=
          (Equiv.ofBijective (fun t : Fin k => (⟨cols t, Finset.mem_image_of_mem cols (Finset.mem_univ t)⟩ : {x // x ∈ C}))
            ⟨fun a b hab => cols.injective (congrArg Subtype.val hab),
             fun ⟨x, hx⟩ => by
               obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
               exact ⟨t, rfl⟩⟩).trans (equivFinOfCard C hRC.symm)
        let B := M'.submatrix
            (fun t : Fin R.card => ((equivFinOfCard R rfl).symm t).1)
            (fun t : Fin R.card => ((equivFinOfCard C hRC.symm).symm t).1)
        have hsubEq : M'.submatrix rows cols = B.submatrix σR σC := by
          ext a b
          change M' (rows a) (cols b) =
            M' ((equivFinOfCard R rfl).symm (σR a)).1 ((equivFinOfCard C hRC.symm).symm (σC b)).1
          have h1 : ((equivFinOfCard R rfl).symm (σR a)).1 = rows a := by
            simp only [σR, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
          have h2 : ((equivFinOfCard C hRC.symm).symm (σC b)).1 = cols b := by
            simp only [σC, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
          rw [h1, h2]
        rw [isUnit_iff_ne_zero, hsubEq]
        let eFin : Fin k ≃ Fin R.card := finCongr hRk.symm
        let pR : Equiv.Perm (Fin R.card) := eFin.symm.trans σR
        let pC : Equiv.Perm (Fin R.card) := eFin.symm.trans σC
        have hdet_eq : (B.submatrix σR σC).det = (B.submatrix pR pC).det := by
          have h1 : B.submatrix σR σC = (B.submatrix pR pC).submatrix eFin eFin := by
            ext a b; simp [pR, pC]
          rw [h1, Matrix.det_submatrix_equiv_self eFin]
        have hdet_p : (B.submatrix pR pC).det =
            (Equiv.Perm.sign pR : ZMod p) * ((Equiv.Perm.sign pC : ZMod p) * B.det) := by
          have h1 : B.submatrix pR pC = (B.submatrix id pC).submatrix pR id := by
            ext a b; rfl
          rw [h1, Matrix.det_permute, Matrix.det_permute']
        rw [hdet_eq, hdet_p]
        have hsr : (Equiv.Perm.sign pR : ZMod p) ≠ 0 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign pR) with h | h <;> simp [h]
        have hsc : (Equiv.Perm.sign pC : ZMod p) ≠ 0 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign pC) with h | h <;> simp [h]
        exact mul_ne_zero hsr (mul_ne_zero hsc hdet_ne)
    refine ⟨M', hM'gen, ?_⟩
    intro I hI i hiI k hzero
    apply hM'not.2
    let w : Fin r → ZMod p := M' i ᵥ* (submatrixRows M' I hI)⁻¹
    rw [Finset.mem_biUnion]
    refine ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiI⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨k, Finset.mem_univ k, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero⟩, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [dif_pos hI]
    simp only [w, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (submatrixRows_isUnit_det hM'gen I hI),
      Matrix.vecMul_one]
  obtain ⟨M', hM'gen, hM'nz⟩ := hM'_ex
  -- Step 2: Existence of shift vector c : Fin q -> ZMod p avoiding all linear bad equations
  let restrVec (I : Finset (Fin q)) (hI : I.card = r) (c : Fin q → ZMod p) : Fin r → ZMod p :=
    fun k => c ((equivFinOfCard I hI).symm k).1
  let badC1 : Finset (Fin q → ZMod p) :=
    (Finset.powersetCard r (Finset.univ : Finset (Fin q))).biUnion (fun I =>
      (Finset.univ \ I).biUnion (fun i =>
        Finset.univ.filter (fun c : Fin q → ZMod p =>
          if hI : I.card = r then
            c i = dotProduct (M' i ᵥ* (submatrixRows M' I hI)⁻¹) (restrVec I hI c)
          else False)))
  let badC2 : Finset (Fin q → ZMod p) :=
    (Finset.powersetCard r (Finset.univ : Finset (Fin q))).biUnion (fun I =>
      (Finset.powersetCard r (Finset.univ : Finset (Fin q))).biUnion (fun I' =>
        (Finset.univ \ (I ∪ I')).biUnion (fun i =>
          Finset.univ.filter (fun c : Fin q → ZMod p =>
            if h : I.card = r ∧ I'.card = r ∧ I ≠ I' then
              dotProduct (M' i ᵥ* (submatrixRows M' I h.1)⁻¹) (restrVec I h.1 c) =
              dotProduct (M' i ᵥ* (submatrixRows M' I' h.2.1)⁻¹) (restrVec I' h.2.1 c)
            else False))))
  have hhyperplane_card : ∀ (a : Fin q → ZMod p) (i₀ : Fin q), a i₀ ≠ 0 →
      (Finset.univ.filter (fun c : Fin q → ZMod p => dotProduct a c = 0)).card ≤ p ^ (q - 1) := by
    intro a i₀ hai₀
    have hpow : p ^ (q - 1) = Fintype.card ({j : Fin q // j ≠ i₀} → ZMod p) := by
      rw [Fintype.card_fun, ZMod.card, card_ne i₀, Fintype.card_fin]
    rw [hpow, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun c j => c j.1) (fun _ _ => Finset.mem_univ _) ?_
    intro c₁ hc₁ c₂ hc₂ hEq
    have h1 : dotProduct a c₁ = 0 := (Finset.mem_filter.mp hc₁).2
    have h2 : dotProduct a c₂ = 0 := (Finset.mem_filter.mp hc₂).2
    have hother : ∀ j : Fin q, j ≠ i₀ → c₁ j = c₂ j := fun j hj => congrFun hEq ⟨j, hj⟩
    have hdiff : dotProduct a (c₁ - c₂) = 0 := by
      rw [dotProduct_sub, h1, h2, sub_self]
    unfold dotProduct at hdiff
    rw [Finset.sum_eq_single i₀] at hdiff
    · have hc0 : c₁ i₀ - c₂ i₀ = 0 := (mul_eq_zero.mp hdiff).resolve_left hai₀
      funext j
      by_cases hj : j = i₀
      · subst hj; exact sub_eq_zero.mp hc0
      · exact hother j hj
    · intro j _ hne
      simp [hother j hne]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hbadC1_card : badC1.card ≤ 2 ^ q * q * p ^ (q - 1) := by
    calc badC1.card
        ≤ ∑ I ∈ Finset.powersetCard r (Finset.univ : Finset (Fin q)),
            ∑ i ∈ Finset.univ \ I,
              (Finset.univ.filter (fun c : Fin q → ZMod p =>
                if hI : I.card = r then
                  c i = dotProduct (M' i ᵥ* (submatrixRows M' I hI)⁻¹) (restrVec I hI c)
                else False)).card :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le))
      _ ≤ ∑ I ∈ Finset.powersetCard r (Finset.univ : Finset (Fin q)),
            ∑ _i ∈ Finset.univ \ I, p ^ (q - 1) := by
          apply Finset.sum_le_sum
          intro I hIpow
          have hI : I.card = r := (Finset.mem_powersetCard.mp hIpow).2
          apply Finset.sum_le_sum
          intro i hi
          have hiI : i ∉ I := (Finset.mem_sdiff.mp hi).2
          let w := M' i ᵥ* (submatrixRows M' I hI)⁻¹
          let a : Fin q → ZMod p :=
            Pi.single i (1 : ZMod p) - w ᵥ* coordProjMat (p := p) I hI
          have ha_i : a i = 1 := by
            simp [a, Pi.single_eq_same, vecMul_coordProjMat, dif_neg hiI]
          have hfilt_eq : Finset.univ.filter (fun c : Fin q → ZMod p =>
              if hI' : I.card = r then
                c i = dotProduct (M' i ᵥ* (submatrixRows M' I hI')⁻¹) (restrVec I hI' c)
              else False) =
              Finset.univ.filter (fun c : Fin q → ZMod p => dotProduct a c = 0) := by
            ext c
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, dif_pos hI]
            have hdot : dotProduct a c = c i - dotProduct w (restrVec I hI c) := by
              unfold dotProduct
              have hs1 : ∑ j : Fin q, (Pi.single i (1 : ZMod p) : Fin q → ZMod p) j * c j = c i := by
                rw [Finset.sum_eq_single i]
                · simp
                · intro j _ hne; simp [Pi.single_eq_of_ne hne]
                · intro h; exact absurd (Finset.mem_univ i) h
              have hs2 : ∑ j : Fin q, (w ᵥ* coordProjMat (p := p) I hI) j * c j =
                  ∑ k : Fin r, w k * restrVec I hI c k := by
                let e := equivFinOfCard I hI
                rw [← Finset.sum_subset (Finset.subset_univ I)]
                · rw [← Finset.sum_coe_sort I, ← Equiv.sum_comp e.symm]
                  apply Finset.sum_congr rfl
                  intro k _
                  simp [vecMul_coordProjMat, (e.symm k).2, restrVec, e]
                · intro j _ hj; simp [vecMul_coordProjMat, hj]
              simp only [a, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hs1, hs2]
            rw [hdot, sub_eq_zero]
          rw [hfilt_eq]
          exact hhyperplane_card a i (by rw [ha_i]; exact one_ne_zero)
      _ ≤ 2 ^ q * q * p ^ (q - 1) := by
          have h1 : (Finset.powersetCard r (Finset.univ : Finset (Fin q))).card ≤ 2 ^ q := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_le_two_pow q r
          simp only [Finset.sum_const, smul_eq_mul]
          calc ∑ I ∈ Finset.powersetCard r (Finset.univ : Finset (Fin q)),
                  (Finset.univ \ I).card * p ^ (q - 1)
              ≤ ∑ _I ∈ Finset.powersetCard r (Finset.univ : Finset (Fin q)),
                  (q * p ^ (q - 1)) :=
                Finset.sum_le_sum (fun I _ =>
                  Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp)))
            _ = (Finset.powersetCard r (Finset.univ : Finset (Fin q))).card * (q * p ^ (q - 1)) := by
                rw [Finset.sum_const, smul_eq_mul]
            _ ≤ 2 ^ q * (q * p ^ (q - 1)) := Nat.mul_le_mul_right _ h1
            _ = 2 ^ q * q * p ^ (q - 1) := by ring
  have hbadC2_card : badC2.card ≤ 2 ^ q * 2 ^ q * q * p ^ (q - 1) := by
    calc badC2.card
        ≤ ∑ I ∈ Finset.powersetCard r (Finset.univ : Finset (Fin q)),
            ∑ I' ∈ Finset.powersetCard r (Finset.univ : Finset (Fin q)),
              ∑ i ∈ Finset.univ \ (I ∪ I'),
                (Finset.univ.filter (fun c : Fin q → ZMod p =>
                  if h : I.card = r ∧ I'.card = r ∧ I ≠ I' then
                    dotProduct (M' i ᵥ* (submatrixRows M' I h.1)⁻¹) (restrVec I h.1 c) =
                    dotProduct (M' i ᵥ* (submatrixRows M' I' h.2.1)⁻¹) (restrVec I' h.2.1 c)
                  else False)).card :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ =>
            Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le))))
      _ ≤ ∑ I ∈ Finset.powersetCard r (Finset.univ : Finset (Fin q)),
            ∑ I' ∈ Finset.powersetCard r (Finset.univ : Finset (Fin q)),
              ∑ _i ∈ Finset.univ \ (I ∪ I'), p ^ (q - 1) := by
          apply Finset.sum_le_sum
          intro I hIpow
          have hI : I.card = r := (Finset.mem_powersetCard.mp hIpow).2
          apply Finset.sum_le_sum
          intro I' hI'pow
          have hI' : I'.card = r := (Finset.mem_powersetCard.mp hI'pow).2
          apply Finset.sum_le_sum
          intro i hi
          have hi_not : i ∉ I ∧ i ∉ I' := by
            have := (Finset.mem_sdiff.mp hi).2
            rwa [Finset.mem_union, not_or] at this
          by_cases hne : I ≠ I'
          · have hdiff_ne : (I \ I').Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
              exact hne (Finset.eq_of_subset_of_card_le hemp (by rw [hI, hI']))
            obtain ⟨i₀, hi₀⟩ := hdiff_ne
            have hi₀I : i₀ ∈ I := (Finset.mem_sdiff.mp hi₀).1
            have hi₀I' : i₀ ∉ I' := (Finset.mem_sdiff.mp hi₀).2
            let w := M' i ᵥ* (submatrixRows M' I hI)⁻¹
            let w' := M' i ᵥ* (submatrixRows M' I' hI')⁻¹
            let a : Fin q → ZMod p :=
              w ᵥ* coordProjMat (p := p) I hI - w' ᵥ* coordProjMat (p := p) I' hI'
            have ha_i₀ : a i₀ ≠ 0 := by
              simp only [a, Pi.sub_apply, vecMul_coordProjMat, dif_pos hi₀I, dif_neg hi₀I', sub_zero]
              exact hM'nz I hI i hi_not.1 _
            have hfilt_eq : Finset.univ.filter (fun c : Fin q → ZMod p =>
                if h : I.card = r ∧ I'.card = r ∧ I ≠ I' then
                  dotProduct (M' i ᵥ* (submatrixRows M' I h.1)⁻¹) (restrVec I h.1 c) =
                  dotProduct (M' i ᵥ* (submatrixRows M' I' h.2.1)⁻¹) (restrVec I' h.2.1 c)
                else False) =
                Finset.univ.filter (fun c : Fin q → ZMod p => dotProduct a c = 0) := by
              ext c
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [dif_pos ⟨hI, hI', hne⟩]
              have hdot : dotProduct a c =
                  dotProduct w (restrVec I hI c) - dotProduct w' (restrVec I' hI' c) := by
                have hpart : ∀ (J : Finset (Fin q)) (hJ : J.card = r) (u : Fin r → ZMod p),
                    ∑ j : Fin q, (u ᵥ* coordProjMat (p := p) J hJ) j * c j =
                      dotProduct u (restrVec J hJ c) := by
                  intro J hJ u
                  let e := equivFinOfCard J hJ
                  rw [← Finset.sum_subset (Finset.subset_univ J)]
                  · rw [← Finset.sum_coe_sort J, ← Equiv.sum_comp e.symm]
                    apply Finset.sum_congr rfl
                    intro k _
                    simp [vecMul_coordProjMat, (e.symm k).2, restrVec, e]
                  · intro j _ hj; simp [vecMul_coordProjMat, hj]
                unfold dotProduct
                simp only [a, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
                rw [hpart I hI w, hpart I' hI' w']
                rfl
              rw [hdot, sub_eq_zero]
            rw [hfilt_eq]
            exact hhyperplane_card a i₀ ha_i₀
          · have : (Finset.univ.filter (fun c : Fin q → ZMod p =>
                if h : I.card = r ∧ I'.card = r ∧ I ≠ I' then
                  dotProduct (M' i ᵥ* (submatrixRows M' I h.1)⁻¹) (restrVec I h.1 c) =
                  dotProduct (M' i ᵥ* (submatrixRows M' I' h.2.1)⁻¹) (restrVec I' h.2.1 c)
                else False)) = ∅ := by
              ext c; simp [hne]
            rw [this, Finset.card_empty]
            exact Nat.zero_le _
      _ ≤ 2 ^ q * 2 ^ q * q * p ^ (q - 1) := by
          have h1 : (Finset.powersetCard r (Finset.univ : Finset (Fin q))).card ≤ 2 ^ q := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_le_two_pow q r
          simp only [Finset.sum_const, smul_eq_mul]
          calc ∑ I ∈ Finset.powersetCard r (Finset.univ : Finset (Fin q)),
                ∑ I' ∈ Finset.powersetCard r (Finset.univ : Finset (Fin q)),
                  (Finset.univ \ (I ∪ I')).card * p ^ (q - 1)
              ≤ ∑ _I ∈ Finset.powersetCard r (Finset.univ : Finset (Fin q)),
                  ∑ _I' ∈ Finset.powersetCard r (Finset.univ : Finset (Fin q)),
                    (q * p ^ (q - 1)) :=
                Finset.sum_le_sum (fun I _ => Finset.sum_le_sum (fun I' _ =>
                  Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))))
            _ = (Finset.powersetCard r (Finset.univ : Finset (Fin q))).card *
                  ((Finset.powersetCard r (Finset.univ : Finset (Fin q))).card * (q * p ^ (q - 1))) := by
                simp only [Finset.sum_const, smul_eq_mul]
            _ ≤ 2 ^ q * (2 ^ q * (q * p ^ (q - 1))) :=
                Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h1)
            _ = 2 ^ q * 2 ^ q * q * p ^ (q - 1) := by ring
  have hC_lt : (badC1 ∪ badC2).card < (Finset.univ : Finset (Fin q → ZMod p)).card := by
    have huniv : (Finset.univ : Finset (Fin q → ZMod p)).card = p ^ q := by
      rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [huniv]
    have hcoeff : 2 ^ q * q + 2 ^ q * 2 ^ q * q < p := by
      have hq2 : q < 2 ^ q := Nat.lt_two_pow_self
      have h1 : 2 ^ q * q ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul_left _ hq2.le
      have h2 : 2 ^ q * 2 ^ q * q ≤ 2 ^ q * 2 ^ q * 2 ^ q := Nat.mul_le_mul_left _ hq2.le
      have h3 : 2 ^ q * 2 ^ q ≤ 2 ^ q * 2 ^ q * 2 ^ q :=
        Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
      have h4 : 2 ^ q * 2 ^ q * 2 ^ q = 2 ^ (3 * q) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have h5 : 2 * 2 ^ (3 * q) ≤ 2 ^ (8 * q) := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hpow : p * p ^ (q - 1) = p ^ q := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    calc (badC1 ∪ badC2).card ≤ badC1.card + badC2.card := Finset.card_union_le _ _
      _ ≤ 2 ^ q * q * p ^ (q - 1) + 2 ^ q * 2 ^ q * q * p ^ (q - 1) :=
          Nat.add_le_add hbadC1_card hbadC2_card
      _ = (2 ^ q * q + 2 ^ q * 2 ^ q * q) * p ^ (q - 1) := by ring
      _ < p * p ^ (q - 1) := Nat.mul_lt_mul_of_pos_right hcoeff (Nat.pow_pos hp.pos)
      _ = p ^ q := hpow
  obtain ⟨c, _, hcnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hC_lt
  rw [Finset.mem_union, not_or] at hcnot
  -- Step 3: Build Υ and Υ' from M' and c via Fintype.equivFinOfCardEq
  let eP : ZMod p ≃ Fin p := Fintype.equivFinOfCardEq (ZMod.card p)
  let cliqueOfVec (v : Fin q → ZMod p) : Finset (Fin q × Fin p) :=
    Finset.univ.image (fun i : Fin q => (i, eP (v i)))
  let Υ : Finset (Finset (Fin q × Fin p)) :=
    (Finset.univ : Finset (Fin r → ZMod p)).image (fun x => cliqueOfVec (M'.mulVec x))
  let Υ' : Finset (Finset (Fin q × Fin p)) :=
    (Finset.univ : Finset (Fin r → ZMod p)).image (fun x => cliqueOfVec (M'.mulVec x + c))
  have hdecomp_affine : ∀ (s : Fin q → ZMod p),
      IsKrqDecomp q r (completeQPartiteRGraph q r p)
        ((Finset.univ : Finset (Fin r → ZMod p)).image (fun x => cliqueOfVec (M'.mulVec x + s))) := by
    intro s
    refine ⟨?_, ?_⟩
    · intro f hf
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf
      refine ⟨?_, ?_⟩
      · rw [Finset.card_image_of_injective]
        · simp
        · intro i₁ i₂ hEq; exact congrArg Prod.fst hEq
      · intro e he
        rw [cliqueEdges, Finset.mem_powersetCard] at he
        rw [completeQPartiteRGraph, Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, he.2⟩, ?_⟩
        rw [Finset.card_image_of_injOn]
        · exact he.2
        · intro a ha b hb hfst
          obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (he.1 ha)
          obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp (he.1 hb)
          dsimp only at hfst
          subst hfst
          rfl
    · intro e he
      rw [completeQPartiteRGraph, Finset.mem_filter, Finset.mem_powersetCard] at he
      let I : Finset (Fin q) := e.image Prod.fst
      have hI : I.card = r := he.2
      let eI := equivFinOfCard I hI
      have hfst_inj : Set.InjOn Prod.fst (e : Set (Fin q × Fin p)) :=
        Finset.injOn_of_card_image_eq (by rw [he.2, he.1.2])
      have hval_ex : ∀ k : Fin r, ∃ y : Fin p, ((eI.symm k).1, y) ∈ e := by
        intro k
        obtain ⟨⟨i, y⟩, hmem, hi⟩ := Finset.mem_image.mp (eI.symm k).2
        dsimp only at hi
        subst hi
        exact ⟨y, hmem⟩
      choose yVal hyVal using hval_ex
      let z : Fin r → ZMod p := fun k => eP.symm (yVal k) - s (eI.symm k).1
      let x₀ : Fin r → ZMod p := (submatrixRows M' I hI)⁻¹.mulVec z
      have hMx₀ : ∀ k : Fin r, M'.mulVec x₀ (eI.symm k).1 + s (eI.symm k).1 = eP.symm (yVal k) := by
        intro k
        have h1 : (submatrixRows M' I hI).mulVec x₀ k = z k := by
          have hmul : (submatrixRows M' I hI).mulVec x₀ = z := by
            dsimp only [x₀]
            rw [Matrix.mulVec_mulVec,
              Matrix.mul_nonsing_inv _ (submatrixRows_isUnit_det hM'gen I hI),
              Matrix.one_mulVec]
          exact congrFun hmul k
        have h2 : M'.mulVec x₀ (eI.symm k).1 = (submatrixRows M' I hI).mulVec x₀ k := by
          simp [submatrixRows, Matrix.mulVec, dotProduct, eI]
        rw [h2, h1]
        simp [z]
      have he_in : e ∈ cliqueEdges r (cliqueOfVec (M'.mulVec x₀ + s)) := by
        rw [cliqueEdges, Finset.mem_powersetCard]
        refine ⟨?_, he.1.2⟩
        intro ⟨i, y⟩ hiy
        have hiI : i ∈ I := Finset.mem_image_of_mem Prod.fst hiy
        let k := eI ⟨i, hiI⟩
        have hk : (eI.symm k).1 = i := by simp [k]
        have hyEq : y = yVal k := by
          have h1 := hyVal k
          rw [hk] at h1
          exact congrArg Prod.snd (hfst_inj hiy h1 rfl)
        rw [Finset.mem_image]
        refine ⟨i, Finset.mem_univ i, ?_⟩
        ext
        · rfl
        · dsimp only [Pi.add_apply]
          rw [← hk, hMx₀ k, Equiv.apply_symm_apply, hyEq]
      refine ⟨cliqueOfVec (M'.mulVec x₀ + s),
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x₀), he_in⟩, ?_⟩
      rintro f ⟨hfmem, hef⟩
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hfmem
      rw [cliqueEdges, Finset.mem_powersetCard] at hef
      have hxEq : x₁ = x₀ := by
        have hsubEq : (submatrixRows M' I hI).mulVec x₁ = (submatrixRows M' I hI).mulVec x₀ := by
          funext k
          have hmem : ((eI.symm k).1, yVal k) ∈ cliqueOfVec (M'.mulVec x₁ + s) := hef.1 (hyVal k)
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
          have hiEq : i = (eI.symm k).1 := congrArg Prod.fst hi
          have hyEq : eP (M'.mulVec x₁ (eI.symm k).1 + s (eI.symm k).1) = yVal k := by
            rw [← hiEq]; exact congrArg Prod.snd hi
          have hvalEq : M'.mulVec x₁ (eI.symm k).1 + s (eI.symm k).1 = eP.symm (yVal k) := by
            rw [← hyEq, Equiv.symm_apply_apply]
          have h0 := hMx₀ k
          have h1 : M'.mulVec x₁ (eI.symm k).1 = M'.mulVec x₀ (eI.symm k).1 :=
            add_right_cancel (hvalEq.trans h0.symm)
          simpa [submatrixRows, Matrix.mulVec, dotProduct, eI] using h1
        have := congrArg (submatrixRows M' I hI)⁻¹.mulVec hsubEq
        simpa [Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (submatrixRows_isUnit_det hM'gen I hI),
          Matrix.one_mulVec] using this
      rw [hxEq]
  have hΥ_decomp : IsKrqDecomp q r (completeQPartiteRGraph q r p) Υ := by
    have := hdecomp_affine 0
    simpa [Υ] using this
  have hΥ'_decomp : IsKrqDecomp q r (completeQPartiteRGraph q r p) Υ' := hdecomp_affine c
  have hinter_eq : ∀ (x x' : Fin r → ZMod p),
      (cliqueOfVec (M'.mulVec x) ∩ cliqueOfVec (M'.mulVec x' + c)).card =
      (Finset.univ.filter (fun i : Fin q => M'.mulVec (x - x') i = c i)).card := by
    intro x x'
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_inter] at hp
      obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp hp.1
      obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp hp.2
      have h12 : i₁ = i₂ := (congrArg Prod.fst hi₁).trans (congrArg Prod.fst hi₂).symm
      subst h12
      have hval : M'.mulVec x i₁ = M'.mulVec x' i₁ + c i₁ :=
        eP.injective ((congrArg Prod.snd hi₁).trans (congrArg Prod.snd hi₂).symm)
      have hp1 : p.1 = i₁ := (congrArg Prod.fst hi₁).symm
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hp1, Matrix.mulVec_sub, Pi.sub_apply]
      exact sub_eq_iff_eq_add'.mpr hval
    · intro p₁ hp₁ p₂ hp₂ hfst
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hp₁).1
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hp₂).1
      dsimp only at hfst
      subst hfst
      rfl
    · intro i hi
      have hci : M'.mulVec (x - x') i = c i := (Finset.mem_filter.mp hi).2
      have hval : M'.mulVec x i = M'.mulVec x' i + c i := by
        rw [Matrix.mulVec_sub, Pi.sub_apply] at hci
        exact eq_add_of_sub_eq' hci
      refine ⟨(i, eP (M'.mulVec x i)), ?_, rfl⟩
      rw [Finset.mem_inter]
      exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
        by rw [hval]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  refine ⟨Υ, Υ', hΥ_decomp, hΥ'_decomp, ?_, ?_⟩
  · -- Property (i): |f ∩ f'| ≤ r
    intro f hf f' hf'
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp hf'
    rw [hinter_eq]
    by_contra hgt
    push_neg at hgt
    set S := Finset.univ.filter (fun i : Fin q => M'.mulVec (x - x') i = c i)
    obtain ⟨I, hIS, hI⟩ := Finset.exists_subset_card_eq (show r ≤ S.card by omega)
    have hSdiff : (S \ I).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hIS, hI]; omega
    obtain ⟨i, hi⟩ := hSdiff
    have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
    have hiI : i ∉ I := (Finset.mem_sdiff.mp hi).2
    have hd_eq : x - x' = (submatrixRows M' I hI)⁻¹.mulVec (restrVec I hI c) := by
      have hsub : (submatrixRows M' I hI).mulVec (x - x') = restrVec I hI c := by
        funext k
        have hkS : ((equivFinOfCard I hI).symm k).1 ∈ S :=
          hIS ((equivFinOfCard I hI).symm k).2
        simpa [submatrixRows, restrVec, Matrix.mulVec, dotProduct] using (Finset.mem_filter.mp hkS).2
      have := congrArg (submatrixRows M' I hI)⁻¹.mulVec hsub
      simpa [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (submatrixRows_isUnit_det hM'gen I hI),
        Matrix.one_mulVec] using this
    have hci : c i = dotProduct (M' i ᵥ* (submatrixRows M' I hI)⁻¹) (restrVec I hI c) := by
      have h1 : M'.mulVec (x - x') i = c i := (Finset.mem_filter.mp hiS).2
      rw [← h1, hd_eq]
      change dotProduct (M' i) ((submatrixRows M' I hI)⁻¹.mulVec (restrVec I hI c)) =
        dotProduct (M' i ᵥ* (submatrixRows M' I hI)⁻¹) (restrVec I hI c)
      rw [Matrix.dotProduct_mulVec]
    apply hcnot.1
    rw [Finset.mem_biUnion]
    refine ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiI⟩, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [dif_pos hI]; exact hci⟩
  · -- Property (ii): disjointness outside f
    intro f hf f' hf' f'' hf'' hne hcard1 hcard2
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp hf'
    obtain ⟨x'', _, rfl⟩ := Finset.mem_image.mp hf''
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [Finset.mem_sdiff] at hv1 hv2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv1.1
    obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp hv2.1
    have hiEq : i₂ = i := congrArg Prod.fst hi₂
    have hx'x''_i : M'.mulVec x' i = M'.mulVec x'' i := by
      have hsnd : eP (M'.mulVec x'' i₂ + c i₂) = eP (M'.mulVec x' i + c i) := congrArg Prod.snd hi₂
      rw [hiEq] at hsnd
      exact add_right_cancel (eP.injective hsnd).symm
    let I := Finset.univ.filter (fun j : Fin q => M'.mulVec (x - x') j = c j)
    let I' := Finset.univ.filter (fun j : Fin q => M'.mulVec (x - x'') j = c j)
    have hI : I.card = r := by rwa [← hinter_eq x x']
    have hI' : I'.card = r := by rwa [← hinter_eq x x'']
    have hi_not_I : i ∉ I := by
      intro hiI
      have hci : M'.mulVec (x - x') i = c i := (Finset.mem_filter.mp hiI).2
      rw [Matrix.mulVec_sub, Pi.sub_apply] at hci
      have hval : M'.mulVec x i = M'.mulVec x' i + c i := eq_add_of_sub_eq' hci
      apply hv1.2
      change (i, eP (M'.mulVec x' i + c i)) ∈ cliqueOfVec (M'.mulVec x)
      rw [← hval]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hi_not_I' : i ∉ I' := by
      intro hiI'
      have hci : M'.mulVec (x - x'') i = c i := (Finset.mem_filter.mp hiI').2
      rw [Matrix.mulVec_sub, Pi.sub_apply] at hci
      have hval : M'.mulVec x i = M'.mulVec x'' i + c i := eq_add_of_sub_eq' hci
      apply hv2.2
      change (i, eP (M'.mulVec x' i + c i)) ∈ cliqueOfVec (M'.mulVec x)
      rw [hx'x''_i, ← hval]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hd1 : x - x' = (submatrixRows M' I hI)⁻¹.mulVec (restrVec I hI c) := by
      have hsub : (submatrixRows M' I hI).mulVec (x - x') = restrVec I hI c := by
        funext k
        simpa [submatrixRows, restrVec, Matrix.mulVec, dotProduct] using
          (Finset.mem_filter.mp ((equivFinOfCard I hI).symm k).2).2
      have := congrArg (submatrixRows M' I hI)⁻¹.mulVec hsub
      simpa [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (submatrixRows_isUnit_det hM'gen I hI),
        Matrix.one_mulVec] using this
    have hd2 : x - x'' = (submatrixRows M' I' hI')⁻¹.mulVec (restrVec I' hI' c) := by
      have hsub : (submatrixRows M' I' hI').mulVec (x - x'') = restrVec I' hI' c := by
        funext k
        simpa [submatrixRows, restrVec, Matrix.mulVec, dotProduct] using
          (Finset.mem_filter.mp ((equivFinOfCard I' hI').symm k).2).2
      have := congrArg (submatrixRows M' I' hI')⁻¹.mulVec hsub
      simpa [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (submatrixRows_isUnit_det hM'gen I' hI'),
        Matrix.one_mulVec] using this
    have hI_ne : I ≠ I' := by
      intro hEq
      have hsubEq : (submatrixRows M' I hI).mulVec (x - x') = (submatrixRows M' I hI).mulVec (x - x'') := by
        funext k
        have hk1 : ((equivFinOfCard I hI).symm k).1 ∈ I := ((equivFinOfCard I hI).symm k).2
        have hk2 : ((equivFinOfCard I hI).symm k).1 ∈ I' := hEq ▸ hk1
        have h1 : M'.mulVec (x - x') ((equivFinOfCard I hI).symm k).1 = c ((equivFinOfCard I hI).symm k).1 :=
          (Finset.mem_filter.mp hk1).2
        have h2 : M'.mulVec (x - x'') ((equivFinOfCard I hI).symm k).1 = c ((equivFinOfCard I hI).symm k).1 :=
          (Finset.mem_filter.mp hk2).2
        simpa [submatrixRows, Matrix.mulVec, dotProduct] using h1.trans h2.symm
      have hdiff : x - x' = x - x'' := by
        have := congrArg (submatrixRows M' I hI)⁻¹.mulVec hsubEq
        simpa [Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (submatrixRows_isUnit_det hM'gen I hI),
          Matrix.one_mulVec] using this
      have hxEq : x' = x'' := sub_right_inj.mp hdiff
      exact hne (by rw [hxEq])
    have heq_dot : dotProduct (M' i ᵥ* (submatrixRows M' I hI)⁻¹) (restrVec I hI c) =
        dotProduct (M' i ᵥ* (submatrixRows M' I' hI')⁻¹) (restrVec I' hI' c) := by
      rw [← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec, ← hd1, ← hd2]
      change M'.mulVec (x - x') i = M'.mulVec (x - x'') i
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Pi.sub_apply, Pi.sub_apply, hx'x''_i]
    apply hcnot.2
    rw [Finset.mem_biUnion]
    refine ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨I', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI'⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hi_not_I, hi_not_I']⟩, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [dif_pos ⟨hI, hI', hI_ne⟩]; exact heq_dot⟩

/-- Lemma 6.12 (affine subspace dimension of {Aw : Bw = c}). -/
def claim_16 : Prop :=
  ∀ (F : Type) [Field F] (a b q : ℕ)
    (A : Matrix (Fin a) (Fin q) F) (B : Matrix (Fin b) (Fin q) F) (c : Fin b → F),
    (∃ w : Fin q → F, B.mulVec w = c) →
    ∃ S : AffineSubspace F (Fin a → F),
      (S : Set (Fin a → F)) = {x | ∃ w : Fin q → F, B.mulVec w = c ∧ A.mulVec w = x} ∧
      Module.finrank F S.direction = (Matrix.of (Sum.elim A B)).rank - B.rank

theorem prove_claim_16 : claim_16 := by
  intro F _ a b q A B c ⟨w₀, hw₀⟩
  let kerB : Submodule F (Fin q → F) := LinearMap.ker B.mulVecLin
  let f : kerB →ₗ[F] (Fin a → F) := A.mulVecLin.comp kerB.subtype
  let dir : Submodule F (Fin a → F) := LinearMap.range f
  let S : AffineSubspace F (Fin a → F) := AffineSubspace.mk' (A.mulVec w₀) dir
  refine ⟨S, ?_, ?_⟩
  · ext x
    simp only [S, AffineSubspace.mem_mk', vsub_eq_sub, Set.mem_setOf_eq, dir, LinearMap.mem_range,
      f, LinearMap.comp_apply, Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨u, hu⟩, hx⟩
      refine ⟨w₀ + u, ?_, ?_⟩
      · rw [Matrix.mulVec_add, hw₀, show B.mulVec u = 0 from LinearMap.mem_ker.mp hu, add_zero]
      · have hAu : A.mulVec u = x - A.mulVec w₀ := hx
        rw [Matrix.mulVec_add, hAu]
        abel
    · rintro ⟨w, hBw, hAw⟩
      have hu : w - w₀ ∈ kerB := by
        dsimp only [kerB]
        rw [LinearMap.mem_ker]
        change B.mulVec (w - w₀) = 0
        rw [Matrix.mulVec_sub, hBw, hw₀, sub_self]
      refine ⟨⟨w - w₀, hu⟩, ?_⟩
      change A.mulVec (w - w₀) = x - A.mulVec w₀
      rw [Matrix.mulVec_sub, hAw]
  · rw [AffineSubspace.direction_mk']
    let AB : Matrix (Fin a ⊕ Fin b) (Fin q) F := Matrix.of (Sum.elim A B)
    have hkerAB : LinearMap.ker AB.mulVecLin = LinearMap.ker A.mulVecLin ⊓ LinearMap.ker B.mulVecLin := by
      ext u
      simp only [LinearMap.mem_ker, Submodule.mem_inf]
      change AB.mulVec u = 0 ↔ A.mulVec u = 0 ∧ B.mulVec u = 0
      constructor
      · intro h
        constructor
        · funext i
          exact congrFun h (Sum.inl i)
        · funext j
          exact congrFun h (Sum.inr j)
      · rintro ⟨hA, hB⟩
        funext s
        cases s with
        | inl i => exact congrFun hA i
        | inr j => exact congrFun hB j
    have hkerf_rank : Module.finrank F (LinearMap.ker f) = Module.finrank F (LinearMap.ker AB.mulVecLin) := by
      have hequiv : LinearMap.ker f ≃ₗ[F] LinearMap.ker AB.mulVecLin :=
        { toFun := fun ⟨⟨u, huB⟩, huA⟩ =>
            ⟨u, by
              rw [hkerAB, Submodule.mem_inf]
              exact ⟨huA, huB⟩⟩
          invFun := fun ⟨u, hu⟩ =>
            let h := (Submodule.mem_inf.mp (hkerAB ▸ hu))
            ⟨⟨u, h.2⟩, h.1⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact hequiv.finrank_eq
    have hrn_f : Module.finrank F (LinearMap.range f) + Module.finrank F (LinearMap.ker f) =
        Module.finrank F (LinearMap.ker B.mulVecLin) :=
      LinearMap.finrank_range_add_finrank_ker f
    have hrn_B := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    have hrn_AB := LinearMap.finrank_range_add_finrank_ker AB.mulVecLin
    rw [Module.finrank_fin_fun] at hrn_B hrn_AB
    have hrankB : B.rank = Module.finrank F (LinearMap.range B.mulVecLin) := rfl
    have hrankAB : AB.rank = Module.finrank F (LinearMap.range AB.mulVecLin) := rfl
    rw [hkerf_rank] at hrn_f
    change Module.finrank F (LinearMap.range f) = AB.rank - B.rank
    rw [hrankAB, hrankB]
    omega

end Audit.A2827
