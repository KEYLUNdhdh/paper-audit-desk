import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3442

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
      (∀ e, e.card = r → Function.Injective (piMap e)) →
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
      rw [Finset.card_image_of_injective _ (hpi e (Finset.mem_powersetCard.mp heQ₁).2), Finset.card_attach,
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

-- ============================================================================
-- Part 4: Multigraphs, Theorem 1.10, Corollary 2.17, Theorem 2.13, Lemma 2.15
-- ============================================================================

abbrev RMultigraph (r n : ℕ) := {e : Finset (Fin n) // e.card = r} → ℕ

def multigraphSupport (r n : ℕ) (G : RMultigraph r n) : Finset (Finset (Fin n)) :=
  (Finset.powersetCard r (Finset.univ : Finset (Fin n))).filter
    (fun e => ∃ he : e.card = r, 0 < G ⟨e, he⟩)

def KrqCliques (q r n : ℕ) (G : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (Finset.powersetCard q (Finset.univ : Finset (Fin n))).filter
    (fun Q' => cliqueEdges r Q' ⊆ G)

def IsExtendable (r n : ℕ) (G : RMultigraph r n) (ω : ℝ) (h : ℕ) : Prop :=
  ∀ (m : ℕ) (H : Finset (Finset (Fin m))) (F : Finset (Fin m)) (φ : {x // x ∈ F} → Fin n),
    IsExtension r n m H F φ →
    extInduced H F = ∅ →
    (extNewEdges H F).card = h →
    ω * (n : ℝ) ^ (Finset.univ \ F).card ≤
      ((extEmbeddings (multigraphSupport r n G) H F φ).card : ℝ)

def IsKrqRegular (q r n : ℕ) (G : RMultigraph r n) (c ω : ℝ) : Prop :=
  ∃ w : Finset (Fin n) → ℝ,
    (∀ Q' ∈ KrqCliques q r n (multigraphSupport r n G),
      ω * (n : ℝ) ^ ((r : ℤ) - (q : ℤ)) ≤ w Q' ∧
      w Q' ≤ ω⁻¹ * (n : ℝ) ^ ((r : ℤ) - (q : ℤ))) ∧
    ∀ e : {e : Finset (Fin n) // e.card = r},
      let S := ∑ Q' ∈ (KrqCliques q r n (multigraphSupport r n G)).filter (fun Q' => e.1 ⊆ Q'), w Q'
      (1 - c) * (G e : ℝ) ≤ S ∧ S ≤ (1 + c) * (G e : ℝ)

def HasKrqDecompMultigraph (q r n : ℕ) (G : RMultigraph r n) : Prop :=
  ∃ Φ : {Q' : Finset (Fin n) // Q'.card = q} → ℕ,
    (∀ Q', 0 < Φ Q' → cliqueEdges r Q'.1 ⊆ multigraphSupport r n G) ∧
    ∀ e : {e : Finset (Fin n) // e.card = r},
      (∑ Q' : {Q' : Finset (Fin n) // Q'.card = q},
        if e.1 ⊆ Q'.1 then Φ Q' else 0) = G e

/-- Theorem 1.10 (Main Theorem for extendable regular r-multigraphs). -/
def claim_17 : Prop :=
  ∀ q r : ℕ, 1 ≤ r → r < q →
    ∃ (c₀ : ℝ) (n₀ : ℕ), 0 < c₀ ∧
      let h : ℕ := 2 ^ (50 * q ^ 3)
      let b : ℕ := 2 ^ (3 ^ (r + q))
      ∀ (n : ℕ) (ω c : ℝ) (G : RMultigraph r n),
        n₀ < n →
        (n : ℝ) ^ (-(((b : ℝ) * ((h : ℝ) ^ 2))⁻¹)) < ω →
        ω < 1 →
        c < c₀ * ω ^ h →
        IsKrqDivisibleZ q r n (fun e => (G e : ℤ)) →
        IsKrqRegular q r n G c ω →
        IsExtendable r n G ω h →
        HasKrqDecompMultigraph q r n G

/-- Corollary 2.17 (Theorem 1.10 implies Theorem 1.4). -/
def claim_18 : Prop := claim_17 → claim_1

private lemma card_le_r_mul_card_of_no_isolated {r m : ℕ}
    {H : Finset (Finset (Fin m))} (hH : IsRGraph r H)
    (hnoiso : ∀ v : Fin m, ∃ e ∈ H, v ∈ e) :
    m ≤ r * H.card := by
  have hsub : (Finset.univ : Finset (Fin m)) ⊆ H.biUnion id := by
    intro v _
    obtain ⟨e, heH, hve⟩ := hnoiso v
    exact Finset.mem_biUnion.mpr ⟨e, heH, hve⟩
  calc m = (Finset.univ : Finset (Fin m)).card := by simp
    _ ≤ (H.biUnion id).card := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ H, e.card := Finset.card_biUnion_le
    _ = ∑ _e ∈ H, r := Finset.sum_congr rfl (fun e he => hH e he)
    _ = r * H.card := by simp [mul_comm]

private lemma extEmbeddings_typical_bounds {r n h m : ℕ} {c ε : ℝ}
    {G : Finset (Finset (Fin n))} (hG : IsRGraph r G)
    (htyp : IsTypical r n G c h) (hc0 : 0 ≤ c) (hε0 : 0 ≤ ε)
    (hdpos : 0 < density r n G) (hdle1 : density r n G ≤ 1)
    (hnpos : 0 < n) (hmε : (m : ℝ) ≤ ε * (density r n G) ^ h * (n : ℝ))
    (H : Finset (Finset (Fin m))) (hHr : IsRGraph r H)
    (F : Finset (Fin m)) (φ : {x // x ∈ F} → Fin n) (hφ : Function.Injective φ)
    (hcardH : (extNewEdges H F).card ≤ h)
    (hη : ((extNewEdges H F).card + (Finset.univ \ F).card : ℝ) * (c + ε) ≤ 1) :
    (1 - ((extNewEdges H F).card + (Finset.univ \ F).card : ℝ) * (c + ε)) *
      (density r n G) ^ (extNewEdges H F).card * (n : ℝ) ^ (Finset.univ \ F).card ≤
      ((extEmbeddings G H F φ).card : ℝ) ∧
    ((extEmbeddings G H F φ).card : ℝ) ≤
      Real.exp (((extNewEdges H F).card : ℝ) * c) *
      (density r n G) ^ (extNewEdges H F).card * (n : ℝ) ^ (Finset.univ \ F).card := by
  set d := density r n G
  set η := c + ε
  have hη0 : 0 ≤ η := add_nonneg hc0 hε0
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos
  suffices hgen : ∀ (k : ℕ) (F : Finset (Fin m)) (φ : {x // x ∈ F} → Fin n),
      (Finset.univ \ F).card = k →
      Function.Injective φ →
      (extNewEdges H F).card ≤ h →
      ((extNewEdges H F).card + k : ℝ) * η ≤ 1 →
      (1 - ((extNewEdges H F).card + k : ℝ) * η) * d ^ (extNewEdges H F).card * (n : ℝ) ^ k ≤
        ((extEmbeddings G H F φ).card : ℝ) ∧
      ((extEmbeddings G H F φ).card : ℝ) ≤
        Real.exp (((extNewEdges H F).card : ℝ) * c) * d ^ (extNewEdges H F).card * (n : ℝ) ^ k by
    exact hgen (Finset.univ \ F).card F φ rfl hφ hcardH hη
  intro k
  induction k with
  | zero =>
    intro F φ hk hφ _ _
    have hFuniv : F = Finset.univ := by
      have hempty : Finset.univ \ F = ∅ := Finset.card_eq_zero.mp hk
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hx
      have : x ∈ Finset.univ \ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hempty] at this
      exact Finset.notMem_empty x this
    have hnew0 : extNewEdges H F = ∅ := by
      ext e
      simp only [extNewEdges, extInduced, Finset.mem_sdiff, Finset.mem_filter,
        Finset.notMem_empty, iff_false, not_and, not_not]
      intro he
      exact fun h => h he (by rw [hFuniv]; exact Finset.subset_univ e)
    have hcard1 : (extEmbeddings G H F φ).card = 1 := by
      let ψ₀ : Fin m → Fin n := fun x => φ ⟨x, hFuniv ▸ Finset.mem_univ x⟩
      have hEq : extEmbeddings G H F φ = {ψ₀} := by
        ext ψ
        simp only [extEmbeddings, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, hnew0, Finset.notMem_empty, false_implies, implies_true, and_true]
        constructor
        · rintro ⟨_, hres⟩
          funext x
          exact hres ⟨x, hFuniv ▸ Finset.mem_univ x⟩
        · rintro rfl
          refine ⟨?_, ?_⟩
          · intro x y hxy
            have := hφ hxy
            exact congrArg Subtype.val this
          · intro x
            rfl
      rw [hEq, Finset.card_singleton]
    rw [hnew0, Finset.card_empty, hcard1]
    simp
  | succ k ih =>
    intro F φ hk hφ hcardH hηle
    have hne : (Finset.univ \ F).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv⟩ := hne
    have hvF : v ∉ F := (Finset.mem_sdiff.mp hv).2
    let F' : Finset (Fin m) := insert v F
    have hk' : (Finset.univ \ F').card = k := by
      have hsd : Finset.univ \ F' = (Finset.univ \ F).erase v := by
        ext x
        simp only [F', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, not_or]
      rw [hsd, Finset.card_erase_of_mem hv, hk]
      omega
    let Ev : Finset (Finset (Fin m)) := (extNewEdges H F).filter (fun e => e ⊆ F')
    have hdisj : Disjoint Ev (extNewEdges H F') := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      have hsub : e ⊆ F' := (Finset.mem_filter.mp he1).2
      have hnot : ¬(e ⊆ F') := by
        intro hs
        have heH : e ∈ H := (Finset.mem_sdiff.mp he2).1
        exact (Finset.mem_sdiff.mp he2).2 (Finset.mem_filter.mpr ⟨heH, hs⟩)
      exact hnot hsub
    have hunion : extNewEdges H F = Ev ∪ extNewEdges H F' := by
      ext e
      simp only [Ev, extNewEdges, extInduced, Finset.mem_union, Finset.mem_filter,
        Finset.mem_sdiff, not_and]
      constructor
      · rintro ⟨heH, hnF⟩
        by_cases hsub : e ⊆ F'
        · exact Or.inl ⟨⟨heH, hnF⟩, hsub⟩
        · exact Or.inr ⟨heH, fun _ => hsub⟩
      · rintro (⟨⟨heH, hnF⟩, _⟩ | ⟨heH, hnF'⟩)
        · exact ⟨heH, hnF⟩
        · refine ⟨heH, fun _ hsub => hnF' heH (hsub.trans (Finset.subset_insert v F))⟩
    have hcard_split : (extNewEdges H F).card = Ev.card + (extNewEdges H F').card := by
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hv_in_Ev : ∀ e ∈ Ev, v ∈ e := by
      intro e he
      have heNew := (Finset.mem_filter.mp he).1
      have hsubF' := (Finset.mem_filter.mp he).2
      have heH : e ∈ H := (Finset.mem_sdiff.mp heNew).1
      have hnF : ¬(e ⊆ F) := fun hs => (Finset.mem_sdiff.mp heNew).2 (Finset.mem_filter.mpr ⟨heH, hs⟩)
      by_contra hvn
      apply hnF
      intro x hxe
      rcases Finset.mem_insert.mp (hsubF' hxe) with rfl | hxF
      · exact absurd hxe hvn
      · exact hxF
    have herase_sub : ∀ e ∈ Ev, e.erase v ⊆ F := by
      intro e he x hx
      have hne' : x ≠ v := (Finset.mem_erase.mp hx).1
      have hxe : x ∈ e := (Finset.mem_erase.mp hx).2
      have hsubF' := (Finset.mem_filter.mp he).2
      rcases Finset.mem_insert.mp (hsubF' hxe) with rfl | hxF
      · exact absurd rfl hne'
      · exact hxF
    let mapEdge : Finset (Fin m) → Finset (Fin n) := fun e =>
      (e.erase v ∩ F).attach.image (fun x => φ ⟨x.1, (Finset.mem_inter.mp x.2).2⟩)
    let Av : Finset (Finset (Fin n)) := Ev.image mapEdge
    have hmapEdge_card : ∀ e ∈ Ev, (mapEdge e).card = r - 1 := by
      intro e he
      have heH : e ∈ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1
      have hinter : e.erase v ∩ F = e.erase v := Finset.inter_eq_left.mpr (herase_sub e he)
      unfold mapEdge
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_attach, hinter, Finset.card_erase_of_mem (hv_in_Ev e he), hHr e heH]
      · intro x y hxy
        exact Subtype.ext (congrArg (Subtype.val : {x // x ∈ F} → Fin m) (hφ hxy))
    have hAv_card : Av.card = Ev.card := by
      rw [Finset.card_image_of_injOn]
      intro e₁ he₁ e₂ he₂ hEq
      have hsub1 : e₁.erase v ∩ F = e₁.erase v := Finset.inter_eq_left.mpr (herase_sub e₁ he₁)
      have hsub2 : e₂.erase v ∩ F = e₂.erase v := Finset.inter_eq_left.mpr (herase_sub e₂ he₂)
      have heraseEq : e₁.erase v = e₂.erase v := by
        ext x
        constructor
        · intro hx
          have hxI : x ∈ e₁.erase v ∩ F := hsub1.symm ▸ hx
          have hmem : φ ⟨x, (Finset.mem_inter.mp hxI).2⟩ ∈ mapEdge e₁ :=
            Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨x, hxI⟩)
          rw [hEq] at hmem
          obtain ⟨⟨y, hyI⟩, _, hφeq⟩ := Finset.mem_image.mp hmem
          have hxy : y = x := congrArg Subtype.val (hφ hφeq)
          rw [← hxy]
          exact (Finset.mem_inter.mp hyI).1
        · intro hx
          have hxI : x ∈ e₂.erase v ∩ F := hsub2.symm ▸ hx
          have hmem : φ ⟨x, (Finset.mem_inter.mp hxI).2⟩ ∈ mapEdge e₂ :=
            Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨x, hxI⟩)
          rw [← hEq] at hmem
          obtain ⟨⟨y, hyI⟩, _, hφeq⟩ := Finset.mem_image.mp hmem
          have hxy : y = x := congrArg Subtype.val (hφ hφeq)
          rw [← hxy]
          exact (Finset.mem_inter.mp hyI).1
      rw [← Finset.insert_erase (hv_in_Ev e₁ he₁), ← Finset.insert_erase (hv_in_Ev e₂ he₂), heraseEq]
    have hAv_elem : ∀ S ∈ Av, S.card = r - 1 := by
      intro S hS
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hS
      exact hmapEdge_card e he
    have hAv_le : Av.card ≤ h := by omega
    have htypAv := htyp Av hAv_elem hAv_le
    dsimp only at htypAv
    rw [hAv_card] at htypAv
    let used : Finset (Fin n) := F.attach.image φ
    let choices : Finset (Fin n) := commonNbrs G Av \ used
    let extPhi : Fin n → {x // x ∈ F'} → Fin n := fun y x =>
      if hx : x.1 = v then y else φ ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
    have hextPhi_inj : ∀ y ∈ choices, Function.Injective (extPhi y) := by
      intro y hy x₁ x₂ hEq
      have hyu : y ∉ used := (Finset.mem_sdiff.mp hy).2
      apply Subtype.ext
      by_cases h1 : x₁.1 = v <;> by_cases h2 : x₂.1 = v
      · exact h1.trans h2.symm
      · simp only [extPhi, h1, h2, dite_true, dite_false] at hEq
        exact absurd (hEq ▸ Finset.mem_image_of_mem φ (Finset.mem_attach F _)) hyu
      · simp only [extPhi, h1, h2, dite_true, dite_false] at hEq
        exact absurd (hEq.symm ▸ Finset.mem_image_of_mem φ (Finset.mem_attach F _)) hyu
      · simp only [extPhi, h1, h2, dite_false] at hEq
        exact congrArg (Subtype.val : {x // x ∈ F} → Fin m) (hφ hEq)
    have hcard_sum : (extEmbeddings G H F φ).card =
        ∑ y ∈ choices, (extEmbeddings G H F' (extPhi y)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext ψ
        simp only [Finset.mem_biUnion, extEmbeddings, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hinj, hres, hedg⟩
          refine ⟨ψ v, ?_, hinj, ?_, ?_⟩
          · rw [Finset.mem_sdiff]
            refine ⟨?_, ?_⟩
            · rw [commonNbrs, Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              intro S hS
              obtain ⟨e, heEv, rfl⟩ := Finset.mem_image.mp hS
              have hSimg : mapEdge e = (e.erase v).image ψ := by
                have hinter : e.erase v ∩ F = e.erase v := Finset.inter_eq_left.mpr (herase_sub e heEv)
                ext z
                simp only [mapEdge, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
                constructor
                · rintro ⟨x, hxI, rfl⟩
                  refine ⟨x, (Finset.mem_inter.mp hxI).1, hres ⟨x, (Finset.mem_inter.mp hxI).2⟩⟩
                · rintro ⟨x, hxe, rfl⟩
                  have hxF : x ∈ F := herase_sub e heEv hxe
                  exact ⟨x, Finset.mem_inter.mpr ⟨hxe, hxF⟩, (hres ⟨x, hxF⟩).symm⟩
              rw [hSimg]
              refine ⟨?_, ?_⟩
              · intro hmem
                obtain ⟨x, hxe, hxeq⟩ := Finset.mem_image.mp hmem
                exact (Finset.mem_erase.mp hxe).1 (hinj hxeq)
              · rw [← Finset.image_insert, Finset.insert_erase (hv_in_Ev e heEv)]
                exact hedg e (Finset.mem_filter.mp heEv).1
            · intro hmem
              obtain ⟨⟨x, hxF⟩, _, hxeq⟩ := Finset.mem_image.mp hmem
              have hxv : x = v := hinj ((hres ⟨x, hxF⟩).trans hxeq)
              exact hvF (hxv ▸ hxF)
          · intro x
            by_cases hxv : x.1 = v
            · simp [extPhi, hxv]
            · simp only [extPhi, hxv, dite_false]
              exact hres ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hxv⟩
          · intro e he'
            exact hedg e (hunion ▸ Finset.mem_union_right _ he')
        · rintro ⟨y, hyc, hinj, hres', hedg'⟩
          have hψv : ψ v = y := by
            have := hres' ⟨v, Finset.mem_insert_self v F⟩
            simpa [extPhi] using this
          have hres : ∀ x : {x // x ∈ F}, ψ x.1 = φ x := by
            intro x
            have hne' : x.1 ≠ v := fun h => hvF (h ▸ x.2)
            have := hres' ⟨x.1, Finset.mem_insert_of_mem x.2⟩
            simpa [extPhi, hne'] using this
          refine ⟨hinj, hres, ?_⟩
          intro e he
          rw [hunion, Finset.mem_union] at he
          rcases he with heEv | he'
          · have hmemAv : mapEdge e ∈ Av := Finset.mem_image_of_mem mapEdge heEv
            have hycn : y ∈ commonNbrs G Av := (Finset.mem_sdiff.mp hyc).1
            have hins : insert y (mapEdge e) ∈ G :=
              ((Finset.mem_filter.mp hycn).2 (mapEdge e) hmemAv).2
            have hSimg : mapEdge e = (e.erase v).image ψ := by
              ext z
              simp only [mapEdge, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
              constructor
              · rintro ⟨x, hxI, rfl⟩
                exact ⟨x, (Finset.mem_inter.mp hxI).1, hres ⟨x, (Finset.mem_inter.mp hxI).2⟩⟩
              · rintro ⟨x, hxe, rfl⟩
                have hxF : x ∈ F := herase_sub e heEv hxe
                exact ⟨x, Finset.mem_inter.mpr ⟨hxe, hxF⟩, (hres ⟨x, hxF⟩).symm⟩
            have heqImg : e.image ψ = insert y (mapEdge e) := by
              rw [hSimg, ← hψv, ← Finset.image_insert, Finset.insert_erase (hv_in_Ev e heEv)]
            rwa [heqImg]
          · exact hedg' e he'
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ψ h1 h2
        have hp1 : ψ v = y₁ := by
          have := (Finset.mem_filter.mp h1).2.2.1 ⟨v, Finset.mem_insert_self v F⟩
          simpa [extPhi] using this
        have hp2 : ψ v = y₂ := by
          have := (Finset.mem_filter.mp h2).2.2.1 ⟨v, Finset.mem_insert_self v F⟩
          simpa [extPhi] using this
        exact hne (hp1.symm.trans hp2)
    have hused_le : used.card ≤ m := by
      calc used.card ≤ F.attach.card := Finset.card_image_le
        _ = F.card := Finset.card_attach
        _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = m := by simp
    have hch_le : choices.card ≤ (commonNbrs G Av).card := Finset.card_le_card Finset.sdiff_subset
    have hch_ge : ((commonNbrs G Av).card : ℝ) - (m : ℝ) ≤ (choices.card : ℝ) := by
      have h1 : (commonNbrs G Av).card ≤ choices.card + used.card := by
        calc (commonNbrs G Av).card ≤ (choices ∪ used).card :=
              Finset.card_le_card (fun x hx => by
                by_cases hxu : x ∈ used
                · exact Finset.mem_union_right _ hxu
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxu⟩))
          _ ≤ choices.card + used.card := Finset.card_union_le _ _
      have h2 : (used.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hused_le
      have h1R : ((commonNbrs G Av).card : ℝ) ≤ (choices.card : ℝ) + (used.card : ℝ) := by
        exact_mod_cast h1
      linarith
    have hpow_le : d ^ h ≤ d ^ Ev.card :=
      pow_le_pow_of_le_one hdpos.le hdle1 (by omega)
    have hm_bound : (m : ℝ) ≤ ε * d ^ Ev.card * (n : ℝ) := by
      calc (m : ℝ) ≤ ε * d ^ h * (n : ℝ) := hmε
        _ ≤ ε * d ^ Ev.card * (n : ℝ) := by
            have := mul_le_mul_of_nonneg_left hpow_le hε0
            exact mul_le_mul_of_nonneg_right this hnR.le
    have hch_lb : (1 - ((Ev.card : ℝ) + 1) * η) * d ^ Ev.card * (n : ℝ) ≤ (choices.card : ℝ) := by
      have h1 : (1 - (Ev.card : ℝ) * c) * d ^ Ev.card * (n : ℝ) - ε * d ^ Ev.card * (n : ℝ) ≤
          (choices.card : ℝ) := by linarith [htypAv.1, hch_ge, hm_bound]
      have h2 : (1 - ((Ev.card : ℝ) + 1) * η) ≤ (1 - (Ev.card : ℝ) * c - ε) := by
        have : (0 : ℝ) ≤ (Ev.card : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε0
        dsimp only [η]
        linarith
      have hdn : 0 ≤ d ^ Ev.card * (n : ℝ) := mul_nonneg (pow_nonneg hdpos.le _) hnR.le
      calc (1 - ((Ev.card : ℝ) + 1) * η) * d ^ Ev.card * (n : ℝ)
          = (1 - ((Ev.card : ℝ) + 1) * η) * (d ^ Ev.card * (n : ℝ)) := by ring
        _ ≤ (1 - (Ev.card : ℝ) * c - ε) * (d ^ Ev.card * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right h2 hdn
        _ = (1 - (Ev.card : ℝ) * c) * d ^ Ev.card * (n : ℝ) - ε * d ^ Ev.card * (n : ℝ) := by ring
        _ ≤ (choices.card : ℝ) := h1
    have hch_ub : (choices.card : ℝ) ≤ Real.exp ((Ev.card : ℝ) * c) * d ^ Ev.card * (n : ℝ) := by
      have h1 : (choices.card : ℝ) ≤ (1 + (Ev.card : ℝ) * c) * d ^ Ev.card * (n : ℝ) :=
        (by exact_mod_cast hch_le : (choices.card : ℝ) ≤ _).trans htypAv.2
      have hexp : 1 + (Ev.card : ℝ) * c ≤ Real.exp ((Ev.card : ℝ) * c) := by
        linarith [Real.add_one_le_exp ((Ev.card : ℝ) * c)]
      have hdn : 0 ≤ d ^ Ev.card * (n : ℝ) := mul_nonneg (pow_nonneg hdpos.le _) hnR.le
      calc (choices.card : ℝ) ≤ (1 + (Ev.card : ℝ) * c) * (d ^ Ev.card * (n : ℝ)) := by
            simpa [mul_assoc] using h1
        _ ≤ Real.exp ((Ev.card : ℝ) * c) * (d ^ Ev.card * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hexp hdn
        _ = Real.exp ((Ev.card : ℝ) * c) * d ^ Ev.card * (n : ℝ) := by ring
    have hηle' : ((extNewEdges H F).card + (k : ℝ) + 1) * η ≤ 1 := by
      simpa [Nat.cast_succ, add_assoc] using hηle
    have hη' : ((extNewEdges H F').card + (k : ℝ)) * η ≤ 1 := by
      have hle : ((extNewEdges H F').card + (k : ℝ)) ≤ ((extNewEdges H F).card + (k : ℝ) + 1) := by
        rw [hcard_split]; push_cast; linarith
      exact (mul_le_mul_of_nonneg_right hle hη0).trans hηle'
    have hcardH' : (extNewEdges H F').card ≤ h := by omega
    have hsumR : ((extEmbeddings G H F φ).card : ℝ) =
        ∑ y ∈ choices, ((extEmbeddings G H F' (extPhi y)).card : ℝ) := by
      rw [hcard_sum]; push_cast; rfl
    constructor
    · have hterm_lb : ∀ y ∈ choices,
          (1 - ((extNewEdges H F').card + k : ℝ) * η) * d ^ (extNewEdges H F').card * (n : ℝ) ^ k ≤
          ((extEmbeddings G H F' (extPhi y)).card : ℝ) := fun y hy =>
        (ih F' (extPhi y) hk' (hextPhi_inj y hy) hcardH' hη').1
      have hsum_lb : (choices.card : ℝ) *
          ((1 - ((extNewEdges H F').card + k : ℝ) * η) * d ^ (extNewEdges H F').card * (n : ℝ) ^ k) ≤
          ((extEmbeddings G H F φ).card : ℝ) := by
        rw [hsumR]
        calc (choices.card : ℝ) *
              ((1 - ((extNewEdges H F').card + k : ℝ) * η) * d ^ (extNewEdges H F').card * (n : ℝ) ^ k)
            = ∑ _y ∈ choices, ((1 - ((extNewEdges H F').card + k : ℝ) * η) *
                d ^ (extNewEdges H F').card * (n : ℝ) ^ k) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ y ∈ choices, ((extEmbeddings G H F' (extPhi y)).card : ℝ) :=
              Finset.sum_le_sum hterm_lb
      have hfac2_nn : 0 ≤ (1 - ((extNewEdges H F').card + k : ℝ) * η) *
          d ^ (extNewEdges H F').card * (n : ℝ) ^ k :=
        mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hdpos.le _)) (pow_nonneg hnR.le _)
      have hprod_lb : (1 - ((extNewEdges H F).card + ((k + 1 : ℕ) : ℝ)) * η) ≤
          (1 - ((Ev.card : ℝ) + 1) * η) * (1 - ((extNewEdges H F').card + (k : ℝ)) * η) := by
        have hsumE : ((extNewEdges H F).card + ((k + 1 : ℕ) : ℝ)) =
            ((Ev.card : ℝ) + 1) + ((extNewEdges H F').card + (k : ℝ)) := by
          rw [hcard_split]; push_cast; ring
        rw [hsumE]
        have hnn1 : (0 : ℝ) ≤ (Ev.card : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
        have hnn2 : (0 : ℝ) ≤ (extNewEdges H F').card + (k : ℝ) :=
          add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hnn : 0 ≤ (((Ev.card : ℝ) + 1) * η) * (((extNewEdges H F').card + (k : ℝ)) * η) :=
          mul_nonneg (mul_nonneg hnn1 hη0) (mul_nonneg hnn2 hη0)
        linarith
      have hpow_dn : 0 ≤ d ^ (extNewEdges H F).card * (n : ℝ) ^ (k + 1) :=
        mul_nonneg (pow_nonneg hdpos.le _) (pow_nonneg hnR.le _)
      calc (1 - ((extNewEdges H F).card + ((k + 1 : ℕ) : ℝ)) * η) *
            d ^ (extNewEdges H F).card * (n : ℝ) ^ (k + 1)
          = (1 - ((extNewEdges H F).card + ((k + 1 : ℕ) : ℝ)) * η) *
            (d ^ (extNewEdges H F).card * (n : ℝ) ^ (k + 1)) := by ring
        _ ≤ ((1 - ((Ev.card : ℝ) + 1) * η) * (1 - ((extNewEdges H F').card + (k : ℝ)) * η)) *
            (d ^ (extNewEdges H F).card * (n : ℝ) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_right hprod_lb hpow_dn
        _ = ((1 - ((Ev.card : ℝ) + 1) * η) * d ^ Ev.card * (n : ℝ)) *
            ((1 - ((extNewEdges H F').card + k : ℝ) * η) * d ^ (extNewEdges H F').card * (n : ℝ) ^ k) := by
            rw [hcard_split, pow_add, pow_succ]; ring
        _ ≤ (choices.card : ℝ) *
            ((1 - ((extNewEdges H F').card + k : ℝ) * η) * d ^ (extNewEdges H F').card * (n : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_right hch_lb hfac2_nn
        _ ≤ ((extEmbeddings G H F φ).card : ℝ) := hsum_lb
    · have hterm_ub : ∀ y ∈ choices,
          ((extEmbeddings G H F' (extPhi y)).card : ℝ) ≤
          Real.exp (((extNewEdges H F').card : ℝ) * c) *
            d ^ (extNewEdges H F').card * (n : ℝ) ^ k := fun y hy =>
        (ih F' (extPhi y) hk' (hextPhi_inj y hy) hcardH' hη').2
      have hfac2_nn : 0 ≤ Real.exp (((extNewEdges H F').card : ℝ) * c) *
          d ^ (extNewEdges H F').card * (n : ℝ) ^ k :=
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hdpos.le _)) (pow_nonneg hnR.le _)
      calc ((extEmbeddings G H F φ).card : ℝ)
          = ∑ y ∈ choices, ((extEmbeddings G H F' (extPhi y)).card : ℝ) := hsumR
        _ ≤ ∑ _y ∈ choices, (Real.exp (((extNewEdges H F').card : ℝ) * c) *
              d ^ (extNewEdges H F').card * (n : ℝ) ^ k) := Finset.sum_le_sum hterm_ub
        _ = (choices.card : ℝ) * (Real.exp (((extNewEdges H F').card : ℝ) * c) *
              d ^ (extNewEdges H F').card * (n : ℝ) ^ k) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Real.exp ((Ev.card : ℝ) * c) * d ^ Ev.card * (n : ℝ)) *
              (Real.exp (((extNewEdges H F').card : ℝ) * c) *
              d ^ (extNewEdges H F').card * (n : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_right hch_ub hfac2_nn
        _ = Real.exp (((extNewEdges H F).card : ℝ) * c) *
              d ^ (extNewEdges H F).card * (n : ℝ) ^ (k + 1) := by
            rw [hcard_split, pow_add, pow_succ]
            have hexpAdd : Real.exp ((Ev.card : ℝ) * c) * Real.exp (((extNewEdges H F').card : ℝ) * c) =
                Real.exp ((((Ev.card + (extNewEdges H F').card : ℕ) : ℝ)) * c) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring
            calc Real.exp ((Ev.card : ℝ) * c) * d ^ Ev.card * (n : ℝ) *
                  (Real.exp (((extNewEdges H F').card : ℝ) * c) * d ^ (extNewEdges H F').card * (n : ℝ) ^ k)
                = (Real.exp ((Ev.card : ℝ) * c) * Real.exp (((extNewEdges H F').card : ℝ) * c)) *
                  (d ^ Ev.card * d ^ (extNewEdges H F').card) * ((n : ℝ) ^ k * (n : ℝ)) := by ring
              _ = Real.exp ((((Ev.card + (extNewEdges H F').card : ℕ) : ℝ)) * c) *
                  (d ^ Ev.card * d ^ (extNewEdges H F').card) * ((n : ℝ) ^ k * (n : ℝ)) := by
                  rw [hexpAdd]
              _ = _ := by ring

private lemma card_extEmbeddings_clique_eq {q r n : ℕ} (hrq : r ≤ q)
    (G : Finset (Finset (Fin n))) (e : Finset (Fin n)) (heG : e ∈ G) (her : e.card = r) :
    let H : Finset (Finset (Fin q)) := Finset.powersetCard r (Finset.univ : Finset (Fin q))
    let F : Finset (Fin q) := Finset.univ.filter (fun i : Fin q => i.1 < r)
    have hFcard : F.card = r := by
      have hbij : F = (Finset.univ : Finset (Fin r)).image (fun i : Fin r => (⟨i.1, lt_of_lt_of_le i.2 hrq⟩ : Fin q)) := by
        ext x
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hx; exact ⟨⟨x.1, hx⟩, rfl⟩
        · rintro ⟨i, rfl⟩; exact i.2
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Fin.ext (congrArg (Fin.val : Fin q → ℕ) hab)
    let eqF : {i // i ∈ F} ≃ {x // x ∈ e} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hFcard])).trans
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, her])).symm
    let φ : {i // i ∈ F} → Fin n := fun i => (eqF i).1
    (extEmbeddings G H F φ).card =
      Nat.factorial (q - r) * ((KrqCliques q r n G).filter (fun Q' => e ⊆ Q')).card := by
  intro H F hFcard eqF φ
  let C := (KrqCliques q r n G).filter (fun Q' => e ⊆ Q')
  let toClique : (Fin q → Fin n) → Finset (Fin n) := fun ψ => Finset.univ.image ψ
  have hmaps : ∀ ψ ∈ extEmbeddings G H F φ, toClique ψ ∈ C := by
    intro ψ hψ
    simp only [extEmbeddings, Finset.mem_filter, Finset.mem_univ, true_and] at hψ
    rcases hψ with ⟨hinj, hres, hedg⟩
    have hcardQ : (toClique ψ).card = q := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hesub : e ⊆ toClique ψ := by
      intro x hxe
      have hx : ψ (eqF.symm ⟨x, hxe⟩).1 = x := by
        have := hres (eqF.symm ⟨x, hxe⟩)
        simpa [φ] using this
      exact hx ▸ Finset.mem_image_of_mem ψ (Finset.mem_univ _)
    have hclq : cliqueEdges r (toClique ψ) ⊆ G := by
      intro f hf
      rw [cliqueEdges, Finset.mem_powersetCard] at hf
      let f0 : Finset (Fin q) := Finset.univ.filter (fun i : Fin q => ψ i ∈ f)
      have hf0img : f0.image ψ = f := by
        ext x
        simp only [f0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hxf
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hf.1 hxf)
          exact ⟨i, hxf, rfl⟩
      have hf0card : f0.card = r := by
        have := congrArg Finset.card hf0img
        rw [Finset.card_image_of_injective _ hinj, hf.2] at this
        exact this
      have hf0H : f0 ∈ H := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hf0card⟩
      by_cases hf0F : f0 ⊆ F
      · have hf0eqF : f0 = F := Finset.eq_of_subset_of_card_le hf0F (by omega)
        have hfeq : f = e := by
          rw [← hf0img, hf0eqF]
          ext x
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨i, hiF, rfl⟩
            rw [hres ⟨i, hiF⟩]; exact (eqF ⟨i, hiF⟩).2
          · intro hxe
            refine ⟨(eqF.symm ⟨x, hxe⟩).1, (eqF.symm ⟨x, hxe⟩).2, ?_⟩
            simpa [φ] using hres (eqF.symm ⟨x, hxe⟩)
        rwa [hfeq]
      · have hf0new : f0 ∈ extNewEdges H F := by
          rw [extNewEdges, extInduced, Finset.mem_sdiff, Finset.mem_filter]
          exact ⟨hf0H, fun h => hf0F h.2⟩
        rw [← hf0img]
        exact hedg f0 hf0new
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcardQ⟩, hclq⟩, hesub⟩
  have hfiber : ∀ Q' ∈ C,
      ((extEmbeddings G H F φ).filter (fun ψ => toClique ψ = Q')).card = Nat.factorial (q - r) := by
    intro Q' hQ'
    have hQ'clq := (Finset.mem_filter.mp hQ').1
    have hesub : e ⊆ Q' := (Finset.mem_filter.mp hQ').2
    have hQ'card : Q'.card = q := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ'clq).1).2
    have hQ'G : cliqueEdges r Q' ⊆ G := (Finset.mem_filter.mp hQ'clq).2
    have hFc : (Finset.univ \ F).card = q - r := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hFcard]
    have hQc : (Q' \ e).card = q - r := by
      rw [Finset.card_sdiff_of_subset hesub, hQ'card, her]
    let eqRem : {i // i ∈ Finset.univ \ F} ≃ Fin (q - r) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hFc])
    let eqTar : {x // x ∈ Q' \ e} ≃ Fin (q - r) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hQc])
    have hperm_card : Fintype.card (Equiv.Perm (Fin (q - r))) = Nat.factorial (q - r) := by
      rw [Fintype.card_perm, Fintype.card_fin]
    rw [← hperm_card]
    let mkPsi : Equiv.Perm (Fin (q - r)) → (Fin q → Fin n) := fun σ i =>
      if hi : i ∈ F then φ ⟨i, hi⟩
      else (eqTar.symm (σ (eqRem ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩))).1
    have hmk_mem : ∀ σ : Equiv.Perm (Fin (q - r)),
        mkPsi σ ∈ (extEmbeddings G H F φ).filter (fun ψ => toClique ψ = Q') := by
      intro σ
      have hinj : Function.Injective (mkPsi σ) := by
        intro i₁ i₂ hEq
        by_cases h1 : i₁ ∈ F <;> by_cases h2 : i₂ ∈ F
        · simp only [mkPsi, h1, h2, dite_true] at hEq
          exact congrArg Subtype.val (eqF.injective (Subtype.ext hEq))
        · simp only [mkPsi, h1, h2, dite_true, dite_false] at hEq
          have hm1 : φ ⟨i₁, h1⟩ ∈ e := (eqF ⟨i₁, h1⟩).2
          have hm2 : (eqTar.symm (σ (eqRem ⟨i₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₂, h2⟩⟩))).1 ∉ e :=
            (Finset.mem_sdiff.mp (eqTar.symm _).2).2
          exact absurd (hEq ▸ hm1) hm2
        · simp only [mkPsi, h1, h2, dite_true, dite_false] at hEq
          have hm2 : φ ⟨i₂, h2⟩ ∈ e := (eqF ⟨i₂, h2⟩).2
          have hm1 : (eqTar.symm (σ (eqRem ⟨i₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₁, h1⟩⟩))).1 ∉ e :=
            (Finset.mem_sdiff.mp (eqTar.symm _).2).2
          exact absurd (hEq.symm ▸ hm2) hm1
        · simp only [mkPsi, h1, h2, dite_false] at hEq
          have hsub := eqRem.injective (σ.injective (eqTar.symm.injective (Subtype.ext hEq)))
          exact congrArg Subtype.val hsub
      have himg : toClique (mkPsi σ) = Q' := by
        ext x
        simp only [toClique, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          by_cases hi : i ∈ F
          · simp only [mkPsi, hi, dite_true]
            exact hesub (eqF ⟨i, hi⟩).2
          · simp only [mkPsi, hi, dite_false]
            exact (Finset.mem_sdiff.mp (eqTar.symm _).2).1
        · intro hxQ
          by_cases hxe : x ∈ e
          · refine ⟨(eqF.symm ⟨x, hxe⟩).1, ?_⟩
            simp only [mkPsi, (eqF.symm ⟨x, hxe⟩).2, dite_true, φ]
            have heqF : (⟨(eqF.symm ⟨x, hxe⟩).1, (eqF.symm ⟨x, hxe⟩).2⟩ : {i // i ∈ F}) =
                eqF.symm ⟨x, hxe⟩ := Subtype.ext rfl
            rw [heqF, Equiv.apply_symm_apply]
          · have hxd : x ∈ Q' \ e := Finset.mem_sdiff.mpr ⟨hxQ, hxe⟩
            let idx := eqRem.symm (σ.symm (eqTar ⟨x, hxd⟩))
            have hnotF : idx.1 ∉ F := (Finset.mem_sdiff.mp idx.2).2
            refine ⟨idx.1, ?_⟩
            simp only [mkPsi, hnotF, dite_false]
            have heqIdx : (⟨idx.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ idx.1, hnotF⟩⟩ :
                {i // i ∈ Finset.univ \ F}) = idx := Subtype.ext rfl
            rw [heqIdx]
            simp [idx]
      rw [Finset.mem_filter, extEmbeddings, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, hinj, ?_, ?_⟩, himg⟩
      · intro i; simp [mkPsi, i.2]
      · intro f hf
        have hfH : f ∈ H := (Finset.mem_sdiff.mp hf).1
        have hfcard : f.card = r := (Finset.mem_powersetCard.mp hfH).2
        apply hQ'G
        rw [cliqueEdges, Finset.mem_powersetCard]
        refine ⟨?_, by rw [Finset.card_image_of_injective _ hinj, hfcard]⟩
        intro x hx
        rw [← himg]
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    refine (Finset.card_bij (fun σ _ => mkPsi σ) (fun σ _ => hmk_mem σ) ?_ ?_).symm
    · intro σ₁ _ σ₂ _ hEq
      refine Equiv.ext fun t => ?_
      let idx := eqRem.symm t
      have hnotF : idx.1 ∉ F := (Finset.mem_sdiff.mp idx.2).2
      have hval := congrFun hEq idx.1
      simp only [mkPsi, hnotF, dite_false] at hval
      have hsub : eqTar.symm (σ₁ (eqRem ⟨idx.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ idx.1, hnotF⟩⟩)) =
          eqTar.symm (σ₂ (eqRem ⟨idx.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ idx.1, hnotF⟩⟩)) :=
        Subtype.ext hval
      have h1 := eqTar.symm.injective hsub
      have hidx : (⟨idx.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ idx.1, hnotF⟩⟩ :
          {i // i ∈ Finset.univ \ F}) = idx := Subtype.ext rfl
      rw [hidx] at h1
      simpa [idx] using h1
    · intro ψ hψ
      rw [Finset.mem_filter, extEmbeddings, Finset.mem_filter] at hψ
      rcases hψ with ⟨⟨_, hinj, hres, _⟩, himg⟩
      have hmapsRem : ∀ i : {i // i ∈ Finset.univ \ F}, ψ i.1 ∈ Q' \ e := by
        intro i
        rw [Finset.mem_sdiff]
        refine ⟨himg ▸ Finset.mem_image_of_mem ψ (Finset.mem_univ i.1), ?_⟩
        intro hxe
        have h1 : ψ (eqF.symm ⟨ψ i.1, hxe⟩).1 = ψ i.1 := by
          simpa [φ] using hres (eqF.symm ⟨ψ i.1, hxe⟩)
        have h2 := hinj h1
        exact (Finset.mem_sdiff.mp i.2).2 (h2 ▸ (eqF.symm ⟨ψ i.1, hxe⟩).2)
      let fPerm : Fin (q - r) → Fin (q - r) := fun t =>
        eqTar ⟨ψ (eqRem.symm t).1, hmapsRem (eqRem.symm t)⟩
      have hfInj : Function.Injective fPerm := by
        intro t₁ t₂ hEq
        have h1 := eqTar.injective hEq
        have h2 : ψ (eqRem.symm t₁).1 = ψ (eqRem.symm t₂).1 := congrArg Subtype.val h1
        exact eqRem.symm.injective (Subtype.ext (hinj h2))
      let σ : Equiv.Perm (Fin (q - r)) := Equiv.ofBijective fPerm (Finite.injective_iff_bijective.mp hfInj)
      refine ⟨σ, Finset.mem_univ σ, ?_⟩
      funext i
      by_cases hi : i ∈ F
      · simp only [mkPsi, hi, dite_true]
        exact (hres ⟨i, hi⟩).symm
      · simp only [mkPsi, hi, dite_false]
        change (eqTar.symm (fPerm (eqRem ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩))).1 = ψ i
        simp [fPerm]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc ∑ Q' ∈ C, ((extEmbeddings G H F φ).filter (fun ψ => toClique ψ = Q')).card
      = ∑ _Q' ∈ C, Nat.factorial (q - r) := Finset.sum_congr rfl hfiber
    _ = Nat.factorial (q - r) * C.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma simple_to_multigraph_decomp {q r n : ℕ} (hrq : r < q)
    (G₀ : Finset (Finset (Fin n))) (hG₀ : IsRGraph r G₀) :
    let G : RMultigraph r n := fun e => if e.1 ∈ G₀ then 1 else 0
    multigraphSupport r n G = G₀ ∧
    (IsKrqDivisible q r n G₀ → IsKrqDivisibleZ q r n (fun e => (G e : ℤ))) ∧
    (HasKrqDecompMultigraph q r n G → HasKrqDecomp q r n G₀) := by
  intro G
  have hsupp : multigraphSupport r n G = G₀ := by
    ext e
    simp only [multigraphSupport, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, G]
    constructor
    · rintro ⟨_, he, hpos⟩
      by_contra hnot
      simp [hnot] at hpos
    · intro heG
      exact ⟨hG₀ e heG, hG₀ e heG, by simp [heG]⟩
  refine ⟨hsupp, ?_, ?_⟩
  · intro hdiv i hi f hf
    have hsum : (∑ e : {e : Finset (Fin n) // e.card = r},
        if f ⊆ e.1 then (G e : ℤ) else 0) = ((G₀.filter (fun e => f ⊆ e)).card : ℤ) := by
      have hcard : (G₀.filter (fun e => f ⊆ e)).card =
          ∑ e : {e : Finset (Fin n) // e.card = r}, if f ⊆ e.1 then G e else 0 := by
        rw [Finset.card_eq_sum_ones]
        symm
        calc ∑ e : {e : Finset (Fin n) // e.card = r}, (if f ⊆ e.1 then G e else 0)
            = ∑ e ∈ (Finset.univ : Finset {e : Finset (Fin n) // e.card = r}).filter
                (fun e => e.1 ∈ G₀ ∧ f ⊆ e.1), 1 := by
              rw [Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro e _
              dsimp only [G]
              split_ifs <;> simp_all
          _ = ∑ _e ∈ G₀.filter (fun e => f ⊆ e), 1 := by
              refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
              · intro e he
                rw [Finset.mem_filter] at he ⊢
                exact he.2
              · intro e₁ _ e₂ _ hEq; exact Subtype.ext hEq
              · intro e he
                rw [Finset.mem_filter] at he
                exact ⟨⟨e, hG₀ e he.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
              · intro _ _; rfl
      rw [hcard]; push_cast; rfl
    rw [hsum]
    exact Int.ofNat_dvd.mpr (hdiv i hi f hf)
  · rintro ⟨Φ, hΦsupp, hΦsum⟩
    let M : Finset (Finset (Fin n)) :=
      ((Finset.univ : Finset {Q' : Finset (Fin n) // Q'.card = q}).filter (fun Q' => 0 < Φ Q')).image Subtype.val
    refine ⟨M, ?_, ?_⟩
    · intro Q' hQ'
      obtain ⟨Qsub, hQsub, rfl⟩ := Finset.mem_image.mp hQ'
      refine ⟨Qsub.2, ?_⟩
      rw [← hsupp]
      exact hΦsupp Qsub (Finset.mem_filter.mp hQsub).2
    · intro e heG
      have hsum1 : (∑ Q' : {Q' : Finset (Fin n) // Q'.card = q},
          if e ⊆ Q'.1 then Φ Q' else 0) = 1 := by
        have := hΦsum ⟨e, hG₀ e heG⟩
        simpa [G, heG] using this
      have hpos_ex : ∃ Q' : {Q' : Finset (Fin n) // Q'.card = q}, e ⊆ Q'.1 ∧ 0 < Φ Q' := by
        by_contra hnone
        push_neg at hnone
        have hzero : (∑ Q' : {Q' : Finset (Fin n) // Q'.card = q},
            if e ⊆ Q'.1 then Φ Q' else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro Q' _
          split_ifs with hsub
          · exact Nat.eq_zero_of_le_zero (hnone Q' hsub)
          · rfl
        omega
      obtain ⟨Q₀, heQ₀, hΦpos⟩ := hpos_ex
      refine ⟨Q₀.1, ⟨Finset.mem_image_of_mem Subtype.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΦpos⟩),
        Finset.mem_powersetCard.mpr ⟨heQ₀, hG₀ e heG⟩⟩, ?_⟩
      rintro Q₁ ⟨hQ₁M, heQ₁⟩
      obtain ⟨Qsub1, hQsub1, rfl⟩ := Finset.mem_image.mp hQ₁M
      have hΦ1pos : 0 < Φ Qsub1 := (Finset.mem_filter.mp hQsub1).2
      have heQ1sub : e ⊆ Qsub1.1 := (Finset.mem_powersetCard.mp heQ₁).1
      by_contra hne
      have hsubNe : Qsub1 ≠ Q₀ := fun h => hne (congrArg Subtype.val h)
      have hge2 : 2 ≤ ∑ Q' : {Q' : Finset (Fin n) // Q'.card = q},
          if e ⊆ Q'.1 then Φ Q' else 0 := by
        have hpair : ({Qsub1, Q₀} : Finset {Q' : Finset (Fin n) // Q'.card = q}) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset hpair (f := fun Q' : {Q' : Finset (Fin n) // Q'.card = q} =>
          if e ⊆ Q'.1 then Φ Q' else 0)
        rw [Finset.sum_pair hsubNe, if_pos heQ1sub, if_pos heQ₀] at hle
        omega
      omega

private lemma claim_18_regular {q r h n : ℕ} {c ε η ω c_eff : ℝ}
    {G₀ : Finset (Finset (Fin n))} {G : RMultigraph r n}
    (hr : 1 ≤ r) (hrq : r < q) (hqfact2 : 2 ≤ Nat.factorial q) (hQleH : Nat.choose q r ≤ h)
    (hnpos : 0 < n) (hnR : (0 : ℝ) < (n : ℝ))
    (hG₀ : IsRGraph r G₀) (htyp : IsTypical r n G₀ c h)
    (hc0 : 0 ≤ c) (hε0 : 0 ≤ ε)
    (hdpos : 0 < density r n G₀) (hdle1 : density r n G₀ ≤ 1)
    (hωlt1 : ω < 1)
    (hη_bound : (((r : ℝ) + 1) * (h : ℝ) + (q : ℝ)) * η ≤ 1 / 2)
    (hω_def : ω = (Nat.factorial q : ℝ)⁻¹ * (density r n G₀) ^ h)
    (hε_def : ε = ((r : ℝ) * (h : ℝ) + (q : ℝ)) / ((density r n G₀) ^ h * (n : ℝ)))
    (hη_def : η = c + ε)
    (hceff_def : c_eff = (2 * (Nat.choose q r : ℝ) + (q : ℝ)) * η)
    (hG_def : G = fun e => if e.1 ∈ G₀ then 1 else 0)
    (hsupp : multigraphSupport r n G = G₀) :
    IsKrqRegular q r n G c_eff ω := by
  set Q : ℕ := Nat.choose q r
  set d : ℝ := density r n G₀
  have hη0 : 0 ≤ η := by rw [hη_def]; exact add_nonneg hc0 hε0
  let w0 : ℝ := ((Nat.factorial (q - r) : ℝ) / (d ^ (Q - 1))) * (n : ℝ) ^ ((r : ℤ) - (q : ℤ))
  refine ⟨fun _ => w0, ?_, ?_⟩
  · intro Q' _
    have hnp : 0 ≤ (n : ℝ) ^ ((r : ℤ) - (q : ℤ)) := zpow_nonneg hnR.le _
    constructor
    · apply mul_le_mul_of_nonneg_right _ hnp
      have h1 : ω ≤ 1 := hωlt1.le
      have h2 : (1 : ℝ) ≤ (Nat.factorial (q - r) : ℝ) / d ^ (Q - 1) := by
        rw [le_div_iff₀ (pow_pos hdpos _)]
        have hfa : (1 : ℝ) ≤ (Nat.factorial (q - r) : ℝ) := by
          exact_mod_cast Nat.factorial_pos (q - r)
        have hdp : d ^ (Q - 1) ≤ 1 := pow_le_one₀ hdpos.le hdle1
        linarith
      exact h1.trans h2
    · apply mul_le_mul_of_nonneg_right _ hnp
      rw [div_le_iff₀ (pow_pos hdpos _)]
      rw [hω_def, mul_inv, inv_inv]
      have hfa : (Nat.factorial (q - r) : ℝ) ≤ (Nat.factorial q : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.sub_le q r)
      have hge : (1 : ℝ) ≤ (d ^ h)⁻¹ * d ^ (Q - 1) := by
        rw [← div_eq_inv_mul, le_div_iff₀ (pow_pos hdpos _), one_mul]
        exact pow_le_pow_of_le_one hdpos.le hdle1 (show Q - 1 ≤ h by omega)
      calc (Nat.factorial (q - r) : ℝ) ≤ (Nat.factorial q : ℝ) * 1 := by linarith
        _ ≤ (Nat.factorial q : ℝ) * ((d ^ h)⁻¹ * d ^ (Q - 1)) :=
            mul_le_mul_of_nonneg_left hge (Nat.cast_nonneg _)
        _ = (Nat.factorial q : ℝ) * (d ^ h)⁻¹ * d ^ (Q - 1) := by ring
  · intro e
    dsimp only
    rw [hsupp]
    by_cases heG : e.1 ∈ G₀
    · have hGe : (G e : ℝ) = 1 := by rw [hG_def]; simp [heG]
      rw [hGe, mul_one, mul_one, Finset.sum_const, nsmul_eq_mul]
      let Hq : Finset (Finset (Fin q)) := Finset.powersetCard r (Finset.univ : Finset (Fin q))
      let Fq : Finset (Fin q) := Finset.univ.filter (fun i : Fin q => i.1 < r)
      have hFcard : Fq.card = r := by
        have hbij : Fq = (Finset.univ : Finset (Fin r)).image
            (fun i : Fin r => (⟨i.1, lt_of_lt_of_le i.2 hrq.le⟩ : Fin q)) := by
          ext x
          simp only [Fq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hx; exact ⟨⟨x.1, hx⟩, rfl⟩
          · rintro ⟨i, rfl⟩; exact i.2
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Fin.ext (congrArg (Fin.val : Fin q → ℕ) hab)
      let eqF : {i // i ∈ Fq} ≃ {x // x ∈ e.1} :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hFcard])).trans
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, e.2])).symm
      let φe : {i // i ∈ Fq} → Fin n := fun i => (eqF i).1
      have hφe_inj : Function.Injective φe := fun a b hab => eqF.injective (Subtype.ext hab)
      have hrel := card_extEmbeddings_clique_eq hrq.le G₀ e.1 heG e.2
      dsimp only at hrel
      have hHq_r : IsRGraph r Hq := fun f hf => (Finset.mem_powersetCard.mp hf).2
      have hInd_eq : extInduced Hq Fq = {Fq} := by
        ext f
        simp only [extInduced, Hq, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.subset_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hfc, hfsub⟩
          exact Finset.eq_of_subset_of_card_le hfsub (by omega)
        · rintro rfl
          exact ⟨hFcard, Finset.Subset.refl _⟩
      have hnew_card : (extNewEdges Hq Fq).card = Q - 1 := by
        unfold extNewEdges
        rw [hInd_eq, Finset.card_sdiff_of_subset]
        · simp [Hq, Q]
        · intro f hf
          rw [Finset.mem_singleton.mp hf]
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hFcard⟩
      have hv_card : (Finset.univ \ Fq).card = q - r := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hFcard]
      have hqε : (q : ℝ) ≤ ε * d ^ h * (n : ℝ) := by
        rw [hε_def]
        have hdn_ne : d ^ h * (n : ℝ) ≠ 0 := (mul_pos (pow_pos hdpos _) hnR).ne'
        rw [mul_assoc, div_mul_cancel₀ _ hdn_ne]
        have : (0 : ℝ) ≤ (r : ℝ) * (h : ℝ) := mul_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg h)
        linarith
      have hsum_le_q : ((extNewEdges Hq Fq).card + (Finset.univ \ Fq).card : ℝ) ≤
          ((r : ℝ) + 1) * (h : ℝ) + (q : ℝ) := by
        rw [hnew_card, hv_card]
        have h1 : (Q - 1 : ℕ) ≤ h := by omega
        have h2 : (q - r : ℕ) ≤ q := Nat.sub_le q r
        have h1R : ((Q - 1 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast h1
        have h2R : ((q - r : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2
        have hrh : (0 : ℝ) ≤ (r : ℝ) * (h : ℝ) := mul_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg h)
        linarith
      have hη_le_q : ((extNewEdges Hq Fq).card + (Finset.univ \ Fq).card : ℝ) * (c + ε) ≤ 1 / 2 := by
        rw [← hη_def]
        exact (mul_le_mul_of_nonneg_right hsum_le_q hη0).trans hη_bound
      have hbounds := extEmbeddings_typical_bounds hG₀ htyp hc0 hε0 hdpos hdle1 hnpos hqε
        Hq hHq_r Fq φe hφe_inj (by omega) (by linarith)
      rw [hnew_card, hv_card] at hbounds
      have hrelR : ((extEmbeddings G₀ Hq Fq φe).card : ℝ) =
          (Nat.factorial (q - r) : ℝ) *
            (((KrqCliques q r n G₀).filter (fun Q' => e.1 ⊆ Q')).card : ℝ) := by
        exact_mod_cast hrel
      have hsum_eq : (((KrqCliques q r n G₀).filter (fun Q' => e.1 ⊆ Q')).card : ℝ) * w0 =
          ((extEmbeddings G₀ Hq Fq φe).card : ℝ) / (d ^ (Q - 1) * (n : ℝ) ^ (q - r)) := by
        rw [hrelR]
        dsimp only [w0]
        have hzp : (n : ℝ) ^ ((r : ℤ) - (q : ℤ)) = ((n : ℝ) ^ (q - r))⁻¹ := by
          have hsub : (r : ℤ) - (q : ℤ) = -((q - r : ℕ) : ℤ) := by omega
          rw [hsub, zpow_neg, zpow_natCast]
        rw [hzp]
        have hdn_ne : d ^ (Q - 1) ≠ 0 := (pow_pos hdpos _).ne'
        have hnq_ne : (n : ℝ) ^ (q - r) ≠ 0 := (pow_pos hnR _).ne'
        field_simp [hdn_ne, hnq_ne]
      rw [hsum_eq]
      have hden_pos : 0 < d ^ (Q - 1) * (n : ℝ) ^ (q - r) :=
        mul_pos (pow_pos hdpos _) (pow_pos hnR _)
      constructor
      · rw [le_div_iff₀ hden_pos]
        have hcoef : 1 - c_eff ≤ 1 - (((Q - 1 : ℕ) : ℝ) + ((q - r : ℕ) : ℝ)) * (c + ε) := by
          rw [hceff_def, hη_def]
          have h1 : ((Q - 1 : ℕ) : ℝ) + ((q - r : ℕ) : ℝ) ≤ 2 * (Q : ℝ) + (q : ℝ) := by
            have ha : ((Q - 1 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.sub_le Q 1
            have hb : ((q - r : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q r
            have hQnn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
            linarith
          have hmul := mul_le_mul_of_nonneg_right h1 (add_nonneg hc0 hε0)
          linarith
        exact (mul_le_mul_of_nonneg_right hcoef hden_pos.le).trans
          (by simpa [mul_assoc] using hbounds.1)
      · rw [div_le_iff₀ hden_pos]
        have hu_le : ((Q - 1 : ℕ) : ℝ) * c ≤ 1 / 2 := by
          have h1 : ((Q - 1 : ℕ) : ℝ) ≤ ((r : ℝ) + 1) * (h : ℝ) + (q : ℝ) := by
            have hR : ((Q - 1 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show Q - 1 ≤ h by omega)
            have hrhq : (0 : ℝ) ≤ (r : ℝ) * (h : ℝ) + (q : ℝ) :=
              add_nonneg (mul_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg h)) (Nat.cast_nonneg q)
            linarith
          have hcoef_nn : (0 : ℝ) ≤ ((r : ℝ) + 1) * (h : ℝ) + (q : ℝ) :=
            add_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg r) zero_le_one) (Nat.cast_nonneg h))
              (Nat.cast_nonneg q)
          calc ((Q - 1 : ℕ) : ℝ) * c ≤ (((r : ℝ) + 1) * (h : ℝ) + (q : ℝ)) * c :=
                mul_le_mul_of_nonneg_right h1 hc0
            _ ≤ (((r : ℝ) + 1) * (h : ℝ) + (q : ℝ)) * η :=
                mul_le_mul_of_nonneg_left (by rw [hη_def]; linarith) hcoef_nn
            _ ≤ 1 / 2 := hη_bound
        have hexp_le : Real.exp (((Q - 1 : ℕ) : ℝ) * c) ≤ 1 + c_eff := by
          set u := ((Q - 1 : ℕ) : ℝ) * c
          have hu0 : 0 ≤ u := mul_nonneg (Nat.cast_nonneg _) hc0
          have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
          have h1pos : 0 < 1 - u := by linarith
          have hexp_u : Real.exp u ≤ (1 - u)⁻¹ := by
            rw [le_inv_comm₀ (Real.exp_pos u) h1pos]
            simpa [Real.exp_neg] using h1
          have hinv_le : (1 - u)⁻¹ ≤ 1 + 2 * u := by
            rw [inv_le_iff_one_le_mul₀ h1pos]
            have hprod_nn : 0 ≤ u * (1 - 2 * u) := mul_nonneg hu0 (by linarith)
            linarith
          have h2u : 2 * u ≤ c_eff := by
            rw [hceff_def, hη_def]
            have ha : ((Q - 1 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.sub_le Q 1
            have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
            have h2Q_nn : (0 : ℝ) ≤ 2 * (Q : ℝ) + (q : ℝ) :=
              add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg Q)) hqnn
            have hle1 : 2 * ((Q - 1 : ℕ) : ℝ) ≤ 2 * (Q : ℝ) + (q : ℝ) := by linarith
            calc 2 * u = (2 * ((Q - 1 : ℕ) : ℝ)) * c := by dsimp only [u]; ring
              _ ≤ (2 * (Q : ℝ) + (q : ℝ)) * c := mul_le_mul_of_nonneg_right hle1 hc0
              _ ≤ (2 * (Q : ℝ) + (q : ℝ)) * (c + ε) :=
                  mul_le_mul_of_nonneg_left (by linarith) h2Q_nn
          linarith
        exact hbounds.2.trans (by
          simpa [mul_assoc] using mul_le_mul_of_nonneg_right hexp_le hden_pos.le)
    · have hGe : (G e : ℝ) = 0 := by rw [hG_def]; simp [heG]
      have hempty : (KrqCliques q r n G₀).filter (fun Q' => e.1 ⊆ Q') = ∅ := by
        ext Q'
        simp only [Finset.mem_filter, KrqCliques, Finset.mem_powersetCard, Finset.subset_univ,
          true_and, Finset.notMem_empty, iff_false, not_and]
        intro hQ' hesub
        exact heG (hQ'.2 (Finset.mem_powersetCard.mpr ⟨hesub, e.2⟩))
      rw [hGe, hempty, Finset.sum_empty]
      simp

private lemma claim_18_aux (q r h b n₀' : ℕ) (c₀' : ℝ)
    (hr : 1 ≤ r) (hrq : r < q) (hc₀'pos : 0 < c₀')
    (hh2 : 2 ≤ h) (hb2 : 2 ≤ b) (hQleH : Nat.choose q r ≤ h)
    (hmain : ∀ (n : ℕ) (ω c : ℝ) (G : RMultigraph r n),
      n₀' < n →
      (n : ℝ) ^ (-(((b : ℝ) * ((h : ℝ) ^ 2))⁻¹)) < ω →
      ω < 1 →
      c < c₀' * ω ^ h →
      IsKrqDivisibleZ q r n (fun e => (G e : ℤ)) →
      IsKrqRegular q r n G c ω →
      IsExtendable r n G ω h →
      HasKrqDecompMultigraph q r n G) :
    ∃ (c₀ α : ℝ) (n₀ : ℕ), 0 < c₀ ∧ 0 < α ∧
      ∀ (n : ℕ) (c : ℝ) (G : Finset (Finset (Fin n))),
        n₀ < n → IsRGraph r G →
        IsKrqDivisible q r n G →
        IsTypical r n G c h →
        (n : ℝ) ^ (-α) < density r n G →
        c < c₀ * (density r n G) ^ (h ^ 2) →
        HasKrqDecomp q r n G := by
  set Q : ℕ := Nat.choose q r
  have hq2 : 2 ≤ q := by omega
  have hQpos : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos hrq.le).ne'
  have hqfact2 : 2 ≤ Nat.factorial q := by
    calc 2 = Nat.factorial 2 := by decide
      _ ≤ Nat.factorial q := Nat.factorial_le hq2
  let α : ℝ := ((2 : ℝ) * (b : ℝ) * (h : ℝ) ^ 3)⁻¹
  have hαpos : 0 < α := by positivity
  let Kconst : ℝ := (2 * (Q : ℝ) + (q : ℝ)) * ((Nat.factorial q : ℝ) ^ h)
  have hKpos : 0 < Kconst := by positivity
  let c₀ : ℝ := min (c₀' / (4 * Kconst)) (1 / (4 * ((r : ℝ) + 1) * (h : ℝ) + 4 * (Q : ℝ) + 4 * (q : ℝ)))
  have hc₀pos : 0 < c₀ := lt_min (by positivity) (by positivity)
  let Mbound : ℝ := max ((Nat.factorial q : ℝ) ^ (2 * b * h ^ 2))
    (max ((4 * (2 * (Q : ℝ) + (q : ℝ)) * ((r : ℝ) * (h : ℝ) + (q : ℝ)) *
          ((Nat.factorial q : ℝ) ^ h) / c₀') ^ 2)
         ((4 * (((r : ℝ) + 1) * (h : ℝ) + (q : ℝ)) * ((r : ℝ) * (h : ℝ) + (q : ℝ))) ^ 2))
  let n₀ : ℕ := max n₀' (max (Nat.ceil Mbound + 1) (2 * q + 2))
  refine ⟨c₀, α, n₀, hc₀pos, hαpos, ?_⟩
  intro n c G₀ hn hG₀ hdiv htyp hdgt hclt
  have hn' : n₀' < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hnpos : 0 < n := by omega
  have hn2 : 2 ≤ n := by omega
  have hnr : r ≤ n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos
  have hnR1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hnRgtM : Mbound < (n : ℝ) := by
    have h1 : Nat.ceil Mbound + 1 ≤ n₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : (Nat.ceil Mbound : ℝ) < (n : ℝ) := by exact_mod_cast (show Nat.ceil Mbound < n by omega)
    exact lt_of_le_of_lt (Nat.le_ceil Mbound) h2
  set d := density r n G₀
  have hdpos : 0 < d := lt_trans (Real.rpow_pos_of_pos hnR _) hdgt
  have hdle1 : d ≤ 1 := by
    unfold d density
    have hsub : G₀ ⊆ Finset.powersetCard r (Finset.univ : Finset (Fin n)) := fun e he =>
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hG₀ e he⟩
    have hcle : G₀.card ≤ Nat.choose n r := by
      simpa using Finset.card_le_card hsub
    have hchpos : (0 : ℝ) < (Nat.choose n r : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hnr)
    rw [div_le_one hchpos]
    exact_mod_cast hcle
  have hc0 : 0 ≤ c := by
    have hS : ∃ S ⊆ (Finset.univ : Finset (Fin n)), S.card = r - 1 :=
      Finset.exists_subset_card_eq (by simp only [Finset.card_univ, Fintype.card_fin]; omega)
    obtain ⟨S, _, hSc⟩ := hS
    have hA := htyp {S} (fun T hT => by rw [Finset.mem_singleton.mp hT]; exact hSc)
      (by rw [Finset.card_singleton]; omega)
    dsimp only at hA
    simp only [Finset.card_singleton, Nat.cast_one, one_mul, pow_one] at hA
    nlinarith [hA.1, hA.2, mul_pos hdpos hnR]
  let ω : ℝ := (Nat.factorial q : ℝ)⁻¹ * d ^ h
  have hωpos : 0 < ω := by positivity
  have hωlt1 : ω < 1 := by
    have h1 : (Nat.factorial q : ℝ)⁻¹ ≤ (1 : ℝ) / 2 := by
      have hf2 : (2 : ℝ) ≤ (Nat.factorial q : ℝ) := by exact_mod_cast hqfact2
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h2 : d ^ h ≤ 1 := pow_le_one₀ hdpos.le hdle1
    have h3 : (Nat.factorial q : ℝ)⁻¹ * d ^ h ≤ (1 : ℝ) / 2 * 1 :=
      mul_le_mul h1 h2 (pow_nonneg hdpos.le _) (by norm_num)
    linarith
  have hω_gt : (n : ℝ) ^ (-(((b : ℝ) * ((h : ℝ) ^ 2))⁻¹)) < ω := by
    have hdh : (n : ℝ) ^ (-(h : ℝ) * α) < d ^ h := by
      have h1 : ((n : ℝ) ^ (-α)) ^ h < d ^ h :=
        pow_lt_pow_left₀ hdgt (Real.rpow_pos_of_pos hnR _).le (by omega)
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-α)) h, ← Real.rpow_mul hnR.le] at h1
      simpa [mul_comm] using h1
    have hexp1 : -(h : ℝ) * α = -((2 * (b : ℝ) * (h : ℝ) ^ 2)⁻¹) := by
      dsimp only [α]
      have hhne : (h : ℝ) ≠ 0 := by positivity
      have hbne : (b : ℝ) ≠ 0 := by positivity
      field_simp [hhne, hbne]
    have hfact_lt : (Nat.factorial q : ℝ) < (n : ℝ) ^ ((2 * (b : ℝ) * (h : ℝ) ^ 2)⁻¹) := by
      have hM1 : (Nat.factorial q : ℝ) ^ (2 * b * h ^ 2) < (n : ℝ) :=
        lt_of_le_of_lt (le_max_left _ _) hnRgtM
      have hexpPos : (0 : ℝ) < ((2 * (b : ℝ) * (h : ℝ) ^ 2)⁻¹) := by positivity
      have hpow := Real.rpow_lt_rpow (by positivity) hM1 hexpPos
      rw [← Real.rpow_natCast (Nat.factorial q : ℝ) (2 * b * h ^ 2),
        ← Real.rpow_mul (by positivity)] at hpow
      have hmul1 : ((2 * b * h ^ 2 : ℕ) : ℝ) * (2 * (b : ℝ) * (h : ℝ) ^ 2)⁻¹ = 1 := by
        push_cast
        have : (2 : ℝ) * (b : ℝ) * (h : ℝ) ^ 2 ≠ 0 := by positivity
        exact mul_inv_cancel₀ this
      rw [hmul1, Real.rpow_one] at hpow
      exact hpow
    have hinv : (n : ℝ) ^ (-((2 * (b : ℝ) * (h : ℝ) ^ 2)⁻¹)) < (Nat.factorial q : ℝ)⁻¹ := by
      rw [Real.rpow_neg hnR.le]
      exact inv_strictAnti₀ (by positivity) hfact_lt
    have hmul : (n : ℝ) ^ (-((2 * (b : ℝ) * (h : ℝ) ^ 2)⁻¹)) * (n : ℝ) ^ (-((2 * (b : ℝ) * (h : ℝ) ^ 2)⁻¹)) <
        (Nat.factorial q : ℝ)⁻¹ * d ^ h := by
      rw [hexp1] at hdh
      exact mul_lt_mul'' hinv hdh (Real.rpow_pos_of_pos hnR _).le (Real.rpow_pos_of_pos hnR _).le
    rw [← Real.rpow_add hnR] at hmul
    have hexp2 : -((2 * (b : ℝ) * (h : ℝ) ^ 2)⁻¹) + -((2 * (b : ℝ) * (h : ℝ) ^ 2)⁻¹) =
        -(((b : ℝ) * (h : ℝ) ^ 2)⁻¹) := by
      have hhne : (h : ℝ) ≠ 0 := by positivity
      have hbne : (b : ℝ) ≠ 0 := by positivity
      field_simp [hhne, hbne]; ring
    rwa [hexp2] at hmul
  -- Bound ε := (r * h + q) / (d^h * n) and c_eff
  let ε : ℝ := ((r : ℝ) * (h : ℝ) + (q : ℝ)) / (d ^ h * (n : ℝ))
  have hε0 : 0 ≤ ε := by positivity
  let η : ℝ := c + ε
  have hη0 : 0 ≤ η := add_nonneg hc0 hε0
  -- Show d ^ (-h - h^2) < n ^ (1/2)
  have hdh_sq : (n : ℝ) ^ (-(1 : ℝ) / 2) < d ^ (h + h ^ 2) := by
    have h1 : ((n : ℝ) ^ (-α)) ^ (h + h ^ 2) < d ^ (h + h ^ 2) :=
      pow_lt_pow_left₀ hdgt (Real.rpow_pos_of_pos hnR _).le (by positivity)
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-α)) (h + h ^ 2), ← Real.rpow_mul hnR.le] at h1
    have hexp_le : -(1 : ℝ) / 2 ≤ -α * ((h + h ^ 2 : ℕ) : ℝ) := by
      dsimp only [α]
      have hbh_pos : (0 : ℝ) < 2 * (b : ℝ) * (h : ℝ) ^ 3 := by positivity
      rw [neg_mul, neg_div, neg_le_neg_iff]
      rw [inv_mul_le_iff₀ hbh_pos]
      have h1' : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
      have h2' : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh2
      have hsq : (4 : ℝ) ≤ (h : ℝ) ^ 2 := by nlinarith
      have hcub : (h : ℝ) ^ 3 = (h : ℝ) * (h : ℝ) ^ 2 := by ring
      have hlt1 : (h : ℝ) + (h : ℝ) ^ 2 ≤ 2 * (h : ℝ) ^ 2 := by nlinarith
      have hlt2 : 2 * (h : ℝ) ^ 2 ≤ (h : ℝ) * (h : ℝ) ^ 2 := by nlinarith
      have hlt3 : (h : ℝ) * (h : ℝ) ^ 2 ≤ (b : ℝ) * (h : ℝ) ^ 3 := by
        rw [← hcub]
        have h3nn : (0 : ℝ) ≤ (h : ℝ) ^ 3 := pow_nonneg (by linarith) 3
        nlinarith
      push_cast
      linarith
    exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hnR1.le hexp_le) h1
  have hε_small : ε < c₀' / (4 * Kconst) * d ^ (h ^ 2) := by
    have hM2 : (4 * (2 * (Q : ℝ) + (q : ℝ)) * ((r : ℝ) * (h : ℝ) + (q : ℝ)) *
        ((Nat.factorial q : ℝ) ^ h) / c₀') ^ 2 < (n : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hnRgtM
    have hsqrt : 4 * (2 * (Q : ℝ) + (q : ℝ)) * ((r : ℝ) * (h : ℝ) + (q : ℝ)) *
        ((Nat.factorial q : ℝ) ^ h) / c₀' < (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have h := Real.rpow_lt_rpow (by positivity) hM2 (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)] at h
      simpa using h
    have hdn_gt : (n : ℝ) ^ ((1 : ℝ) / 2) < d ^ (h + h ^ 2) * (n : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right hdh_sq hnR
      have hpow1 : (n : ℝ) ^ (-(1 : ℝ) / 2) * (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) := by
        conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hnR]
        norm_num
      rwa [hpow1] at hmul
    have hcomb : 4 * Kconst * ((r : ℝ) * (h : ℝ) + (q : ℝ)) / c₀' < d ^ (h + h ^ 2) * (n : ℝ) := by
      have hKeq : 4 * Kconst * ((r : ℝ) * (h : ℝ) + (q : ℝ)) / c₀' =
          4 * (2 * (Q : ℝ) + (q : ℝ)) * ((r : ℝ) * (h : ℝ) + (q : ℝ)) *
            ((Nat.factorial q : ℝ) ^ h) / c₀' := by dsimp only [Kconst]; ring
      rw [hKeq]
      exact lt_trans hsqrt hdn_gt
    dsimp only [ε]
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 4 * Kconst * ((r : ℝ) * (h : ℝ) + (q : ℝ)) < c₀' * (d ^ (h + h ^ 2) * (n : ℝ)) := by
      rw [div_lt_iff₀ hc₀'pos] at hcomb
      linarith
    rw [pow_add] at h1
    have h4K : (0 : ℝ) < 4 * Kconst := by positivity
    have h2 : (r : ℝ) * (h : ℝ) + (q : ℝ) < c₀' / (4 * Kconst) * d ^ (h ^ 2) * (d ^ h * (n : ℝ)) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, lt_div_iff₀ h4K]
      linarith
    exact h2
  have hε_small2 : ε < (4 * (((r : ℝ) + 1) * (h : ℝ) + (q : ℝ)))⁻¹ := by
    have hM3 : (4 * (((r : ℝ) + 1) * (h : ℝ) + (q : ℝ)) * ((r : ℝ) * (h : ℝ) + (q : ℝ))) ^ 2 < (n : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hnRgtM
    have hsqrt : 4 * (((r : ℝ) + 1) * (h : ℝ) + (q : ℝ)) * ((r : ℝ) * (h : ℝ) + (q : ℝ)) <
        (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have h := Real.rpow_lt_rpow (by positivity) hM3 (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)] at h
      simpa using h
    have hdh_gt : (n : ℝ) ^ (-(1 : ℝ) / 2) < d ^ h := by
      have hle : d ^ (h + h ^ 2) ≤ d ^ h :=
        pow_le_pow_of_le_one hdpos.le hdle1 (Nat.le_add_right _ _)
      exact lt_of_lt_of_le hdh_sq hle
    have hdn_gt : (n : ℝ) ^ ((1 : ℝ) / 2) < d ^ h * (n : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right hdh_gt hnR
      have hpow1 : (n : ℝ) ^ (-(1 : ℝ) / 2) * (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) := by
        conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hnR]
        norm_num
      rwa [hpow1] at hmul
    dsimp only [ε]
    rw [div_lt_iff₀ (by positivity)]
    have hcomb := lt_trans hsqrt hdn_gt
    have hposA : (0 : ℝ) < 4 * (((r : ℝ) + 1) * (h : ℝ) + (q : ℝ)) := by positivity
    rw [inv_mul_eq_div, lt_div_iff₀ hposA]
    linarith
  have hc_small2 : c < (4 * (((r : ℝ) + 1) * (h : ℝ) + (q : ℝ)))⁻¹ := by
    have hle1 : d ^ (h ^ 2) ≤ 1 := pow_le_one₀ hdpos.le hdle1
    have hc₀le : c₀ ≤ (4 * ((r : ℝ) + 1) * (h : ℝ) + 4 * (Q : ℝ) + 4 * (q : ℝ))⁻¹ := by
      have hmr : c₀ ≤ 1 / (4 * ((r : ℝ) + 1) * (h : ℝ) + 4 * (Q : ℝ) + 4 * (q : ℝ)) :=
        min_le_right _ _
      rwa [one_div] at hmr
    have hstep1 : c < c₀ := lt_of_lt_of_le hclt (mul_le_of_le_one_right hc₀pos.le hle1)
    have hstep2 : (4 * ((r : ℝ) + 1) * (h : ℝ) + 4 * (Q : ℝ) + 4 * (q : ℝ))⁻¹ ≤
        (4 * (((r : ℝ) + 1) * (h : ℝ) + (q : ℝ)))⁻¹ := by
      apply inv_anti₀ (by positivity)
      have : (0 : ℝ) ≤ 4 * (Q : ℝ) := by positivity
      linarith
    exact lt_of_lt_of_le hstep1 (hc₀le.trans hstep2)
  have hη_bound : (((r : ℝ) + 1) * (h : ℝ) + (q : ℝ)) * η ≤ 1 / 2 := by
    have hsum : η < (2 * (((r : ℝ) + 1) * (h : ℝ) + (q : ℝ)))⁻¹ := by
      have hposA : (0 : ℝ) < (((r : ℝ) + 1) * (h : ℝ) + (q : ℝ)) := by positivity
      have hadd : c + ε < (4 * (((r : ℝ) + 1) * (h : ℝ) + (q : ℝ)))⁻¹ +
          (4 * (((r : ℝ) + 1) * (h : ℝ) + (q : ℝ)))⁻¹ := add_lt_add hc_small2 hε_small2
      have heq : (4 * (((r : ℝ) + 1) * (h : ℝ) + (q : ℝ)))⁻¹ +
          (4 * (((r : ℝ) + 1) * (h : ℝ) + (q : ℝ)))⁻¹ =
          (2 * (((r : ℝ) + 1) * (h : ℝ) + (q : ℝ)))⁻¹ := by
        field_simp [hposA.ne']; ring
      rwa [heq] at hadd
    have hposA : (0 : ℝ) < (((r : ℝ) + 1) * (h : ℝ) + (q : ℝ)) := by positivity
    have hmul := mul_lt_mul_of_pos_left hsum hposA
    have hsimp : (((r : ℝ) + 1) * (h : ℝ) + (q : ℝ)) * (2 * (((r : ℝ) + 1) * (h : ℝ) + (q : ℝ)))⁻¹ = 1 / 2 := by
      field_simp [hposA.ne']
    linarith
  let c_eff : ℝ := (2 * (Q : ℝ) + (q : ℝ)) * η
  have hceff_lt : c_eff < c₀' * ω ^ h := by
    have hωh : ω ^ h = ((Nat.factorial q : ℝ) ^ h)⁻¹ * d ^ (h ^ 2) := by
      dsimp only [ω]
      rw [mul_pow, inv_pow, ← pow_mul, sq]
    have hc_part : c < c₀' / (4 * Kconst) * d ^ (h ^ 2) := by
      have hc₀le : c₀ ≤ c₀' / (4 * Kconst) := min_le_left _ _
      exact lt_of_lt_of_le hclt (mul_le_mul_of_nonneg_right hc₀le (pow_nonneg hdpos.le _))
    have hη_lt : η < c₀' / (2 * Kconst) * d ^ (h ^ 2) := by
      have hadd := add_lt_add hc_part hε_small
      have heq : c₀' / (4 * Kconst) * d ^ (h ^ 2) + c₀' / (4 * Kconst) * d ^ (h ^ 2) =
          c₀' / (2 * Kconst) * d ^ (h ^ 2) := by ring
      rwa [heq] at hadd
    have hmul := mul_lt_mul_of_pos_left hη_lt (show (0 : ℝ) < 2 * (Q : ℝ) + (q : ℝ) by positivity)
    have hrhs : (2 * (Q : ℝ) + (q : ℝ)) * (c₀' / (2 * Kconst) * d ^ (h ^ 2)) =
        (1 / 2) * (c₀' * ω ^ h) := by
      rw [hωh]
      dsimp only [Kconst]
      have h1 : (2 * (Q : ℝ) + (q : ℝ)) ≠ 0 := by positivity
      have h2 : (Nat.factorial q : ℝ) ^ h ≠ 0 := by positivity
      field_simp [h1, h2]
    have hposR : 0 < c₀' * ω ^ h := by positivity
    linarith
  -- Construct multigraph G from G₀
  let G : RMultigraph r n := fun e => if e.1 ∈ G₀ then 1 else 0
  obtain ⟨hsupp, hdivZ, hfromM⟩ := simple_to_multigraph_decomp hrq G₀ hG₀
  have hdivG : IsKrqDivisibleZ q r n (fun e => (G e : ℤ)) := hdivZ hdiv
  -- Verify IsExtendable r n G ω h
  have hextG : IsExtendable r n G ω h := by
    intro m H F φ hExt hind hcardH
    rw [hsupp]
    have hHeq : H = extNewEdges H F := by
      unfold extNewEdges
      rw [hind, Finset.sdiff_empty]
    have hmle : m ≤ r * h := by
      have := card_le_r_mul_card_of_no_isolated hExt.1 hExt.2.1
      rwa [hHeq, hcardH] at this
    have hmε : (m : ℝ) ≤ ε * d ^ h * (n : ℝ) := by
      dsimp only [ε]
      have hdn_ne : d ^ h * (n : ℝ) ≠ 0 := by positivity
      rw [mul_assoc, div_mul_cancel₀ _ hdn_ne]
      have hmR : (m : ℝ) ≤ (r : ℝ) * (h : ℝ) := by exact_mod_cast hmle
      linarith [Nat.cast_nonneg (α := ℝ) q]
    have hvle : (Finset.univ \ F).card ≤ r * h := by
      calc (Finset.univ \ F).card ≤ (Finset.univ : Finset (Fin m)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = m := by simp
        _ ≤ r * h := hmle
    have hsum_le : ((extNewEdges H F).card + (Finset.univ \ F).card : ℝ) ≤
        ((r : ℝ) + 1) * (h : ℝ) + (q : ℝ) := by
      have hvR : ((Finset.univ \ F).card : ℝ) ≤ (r : ℝ) * (h : ℝ) := by exact_mod_cast hvle
      rw [hcardH]
      have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      linarith
    have hη_le_half : ((extNewEdges H F).card + (Finset.univ \ F).card : ℝ) * η ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right hsum_le hη0).trans hη_bound
    have hlb := (extEmbeddings_typical_bounds hG₀ htyp hc0 hε0 hdpos hdle1 hnpos hmε
      H hExt.1 F φ hExt.2.2 (by omega) (by linarith)).1
    rw [hcardH] at hlb
    have hω_le_half : ω ≤ (1 / 2) * d ^ h := by
      dsimp only [ω]
      have hf2 : (2 : ℝ) ≤ (Nat.factorial q : ℝ) := by exact_mod_cast hqfact2
      have hinv : (Nat.factorial q : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      exact mul_le_mul_of_nonneg_right hinv (pow_nonneg hdpos.le _)
    have hcoef_le : ω ≤ (1 - ((h : ℝ) + (Finset.univ \ F).card) * η) * d ^ h := by
      have h1 : (1 / 2 : ℝ) ≤ 1 - ((h : ℝ) + (Finset.univ \ F).card) * η := by
        rw [hcardH] at hη_le_half
        linarith
      exact hω_le_half.trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg hdpos.le _))
    exact (mul_le_mul_of_nonneg_right hcoef_le (pow_nonneg hnR.le _)).trans
      (by simpa [mul_assoc] using hlb)
  -- Verify IsKrqRegular q r n G c_eff ω
  have hregG : IsKrqRegular q r n G c_eff ω :=
    claim_18_regular hr hrq hqfact2 hQleH hnpos hnR hG₀ htyp hc0 hε0 hdpos hdle1 hωlt1
      hη_bound rfl rfl rfl rfl rfl hsupp
  exact hfromM (hmain n ω c_eff G hn' hω_gt hωlt1 hceff_lt hdivG hregG hextG)

theorem prove_claim_18 : claim_18 := by
  intro h17 q r hr hrq
  obtain ⟨c₀', n₀', hc₀'pos, hmain⟩ := h17 q r hr hrq
  have hq2 : 2 ≤ q := by omega
  have hQleH : Nat.choose q r ≤ 2 ^ (50 * q ^ 3) := by
    have h1 : Nat.choose q r ≤ 2 ^ q := Nat.choose_le_two_pow q r
    have h2 : q ≤ 50 * q ^ 3 := by
      have : 1 ≤ q ^ 2 := by nlinarith
      nlinarith
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) h2)
  have hh2 : 2 ≤ 2 ^ (50 * q ^ 3) := by
    have hq3 : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q (by omega)
    have : 1 ≤ 50 * q ^ 3 := by omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (50 * q ^ 3) := Nat.pow_le_pow_right (by norm_num) this
  have hb2 : 2 ≤ 2 ^ (3 ^ (r + q)) := by
    have : 1 ≤ 3 ^ (r + q) := Nat.one_le_pow _ _ (by norm_num)
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (3 ^ (r + q)) := Nat.pow_le_pow_right (by norm_num) this
  obtain ⟨c₀, α, n₀, hc₀, hα, hres⟩ :=
    claim_18_aux q r (2 ^ (50 * q ^ 3)) (2 ^ (3 ^ (r + q))) n₀' c₀'
      hr hrq hc₀'pos hh2 hb2 hQleH hmain
  exact ⟨c₀, α, 2 ^ (50 * q ^ 3), n₀, hc₀, hα, hres⟩

/-- Theorem 2.13 (Pippenger-Spencer, as printed). -/
def claim_19 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (a : ℝ), 0 < a →
    ∃ b : ℝ, 0 < b ∧
      ∀ (D n : ℕ) (A : Finset (Finset (Fin n))),
        IsRGraph k A →
        (∀ x : Fin n,
          (1 - b) * (D : ℝ) ≤ ((A.filter (fun e => x ∈ e)).card : ℝ) ∧
          ((A.filter (fun e => x ∈ e)).card : ℝ) ≤ (1 + b) * (D : ℝ)) →
        (∀ x y : Fin n, x ≠ y →
          ((A.filter (fun e => x ∈ e ∧ y ∈ e)).card : ℝ) < b * (D : ℝ)) →
        ∃ M : Finset (Finset (Fin n)),
          M ⊆ A ∧
          (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
          ((Finset.univ \ M.biUnion id).card : ℝ) ≤ a * (n : ℝ)

theorem refute_claim_19 : ¬ claim_19 := by
  intro hclaim
  obtain ⟨b, hbpos, hspec⟩ := hclaim 2 (by omega) ((1 : ℝ) / 2) (by norm_num)
  have hres := hspec 0 1 ∅ (fun e he => absurd he (Finset.notMem_empty e))
    (fun x => by simp)
    (fun x y hne => absurd (Subsingleton.elim x y) hne)
  obtain ⟨M, hMsub, _, hcov⟩ := hres
  have hMempty : M = ∅ := Finset.subset_empty.mp hMsub
  rw [hMempty] at hcov
  simp at hcov
  linarith

/-- Lemma 2.15 (quantified Rodl nibble for r-multigraphs). -/
def claim_20 : Prop :=
  ∀ q r : ℕ, 1 ≤ r → r < q →
    let Q := Nat.choose q r
    ∃ (b₀ : ℝ) (n₀ : ℕ), 0 < b₀ ∧
      ∀ (n : ℕ) (b d : ℝ) (G : RMultigraph r n) (Qset : Finset (Finset (Fin n))),
        n₀ < n →
        (n : ℝ) ^ (-((Q : ℝ)⁻¹)) < b → b < b₀ →
        (n : ℝ) ^ (-((Q : ℝ)⁻¹)) < d →
        (∀ Q' ∈ Qset, Q'.card = q) →
        (∀ e : {e : Finset (Fin n) // e.card = r},
          let cnt := ((Qset.filter (fun Q' => e.1 ⊆ Q')).card : ℝ)
          (1 - b) * d * (n : ℝ) ^ (q - r) * (G e : ℝ) ≤ cnt ∧
          cnt ≤ (1 + b) * d * (n : ℝ) ^ (q - r) * (G e : ℝ)) →
        ∃ Mn : Finset (Finset (Fin n)),
          Mn ⊆ Qset ∧
          (∀ e : {e : Finset (Fin n) // e.card = r},
            (Mn.filter (fun Q' => e.1 ⊆ Q')).card ≤ G e) ∧
          (∀ S : Finset (Fin n), S.card = r - 1 →
            (∑ e : {e : Finset (Fin n) // e.card = r},
              if S ⊆ e.1 then ((G e - (Mn.filter (fun Q' => e.1 ⊆ Q')).card : ℕ) : ℝ) else 0) <
              b ^ (((2 * (Q : ℝ))⁻¹)) * (n : ℝ))

-- ============================================================================
-- Part 5: Section 5 (Bounded Generating Sets & Bounded Integral Decompositions)
-- ============================================================================

def IsBoundedZ (r n : ℕ) (J : KGraphVec r n) (θ : ℝ) : Prop :=
  ∀ S : Finset (Fin n), S.card = r - 1 →
    (∑ e : {e : Finset (Fin n) // e.card = r},
      if S ⊆ e.1 then (|J e| : ℝ) else 0) < θ * (n : ℝ)

def shadowPos (r q n : ℕ) (Φ : KGraphVec q n) : KGraphVec r n :=
  shadow r q n (fun Q' => max (Φ Q') 0)

def shadowNeg (r q n : ℕ) (Φ : KGraphVec q n) : KGraphVec r n :=
  shadow r q n (fun Q' => max (-Φ Q') 0)

def cliqueVec (r n : ℕ) (Q' : Finset (Fin n)) : KGraphVec r n :=
  fun e => if e.1 ⊆ Q' then 1 else 0

def cliqueFamilySpan (r n : ℕ) (S : Finset (Finset (Fin n))) : AddSubgroup (KGraphVec r n) :=
  AddSubgroup.closure (cliqueVec r n '' (S : Set (Finset (Fin n))))

def shadowOfSet (r n : ℕ) (S : Finset (Finset (Fin n))) : KGraphVec r n :=
  fun e => ∑ Q' ∈ S, if e.1 ⊆ Q' then (1 : ℤ) else 0

noncomputable def XExtWeighted {n m : ℕ} (L : Finset (Finset (Fin n)))
    (r : ℕ) (J : KGraphVec r n) (H : Finset (Finset (Fin m)))
    (e : Finset (Fin m)) (he : e.card = r)
    (F : Finset (Fin m)) (φ : {x // x ∈ F} → Fin n) : ℝ :=
  ∑ ψ ∈ extEmbeddings L (H.erase e) F φ,
    if hcard : (e.image ψ).card = r then (|J ⟨e.image ψ, hcard⟩| : ℝ) else 0

def IsBoundedWrtL (r n : ℕ) (J : KGraphVec r n) (L : Finset (Finset (Fin n)))
    (θ : ℝ) (s : ℕ) : Prop :=
  ∀ (m : ℕ) (H : Finset (Finset (Fin m))) (e : Finset (Fin m)) (he : e.card = r)
    (F : Finset (Fin m)) (φ : {x // x ∈ F} → Fin n),
    IsRGraph r H → H.card ≤ s →
    e ∈ extNewEdges H F →
    IsExtension r n m (H.erase e) F φ →
    XExtWeighted L r J H e he F φ <
      θ * (density r n L) ^ (extNewEdges (H.erase e) F).card * (n : ℝ) ^ (Finset.univ \ F).card

/-- Lemma 5.10 (bounded generating set of K^r_q(K^r_n)). -/
def claim_21 : Prop :=
  ∀ q r : ℕ, 1 ≤ r → r < q →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n →
      ∃ S : Finset (Finset (Fin n)),
        S ⊆ Finset.powersetCard q (Finset.univ : Finset (Fin n)) ∧
        cliqueFamilySpan r n S =
          cliqueFamilySpan r n (Finset.powersetCard q (Finset.univ : Finset (Fin n))) ∧
        IsBoundedZ r n (shadowOfSet r n S) (((8 * r : ℕ) : ℝ) ^ r * (Nat.factorial q : ℝ)) ∧
        ∀ e : {e : Finset (Fin n) // e.card = r},
          (|shadowOfSet r n S e| : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 100)

/-- Lemma 5.11 (local bounded generating set for sparse nu-bounded L). -/
def claim_22 : Prop :=
  ∀ q r : ℕ, 1 ≤ r → r < q →
    let b := 2 ^ (3 ^ (r + q))
    ∃ (ν₀ : ℝ) (n₀ : ℕ), 0 < ν₀ ∧
      ∀ (n : ℕ) (ν : ℝ) (L : Finset (Finset (Fin n))),
        n₀ ≤ n → (n : ℝ)⁻¹ ≤ ν → ν ≤ ν₀ →
        IsCBounded r n L ν →
        ∃ S : Finset (Finset (Fin n)),
          S ⊆ Finset.powersetCard q (Finset.univ : Finset (Fin n)) ∧
          (∀ J : KGraphVec r n,
            J ∈ cliqueFamilySpan r n (Finset.powersetCard q (Finset.univ : Finset (Fin n))) →
            (∀ e, e.1 ∉ L → J e = 0) →
            J ∈ cliqueFamilySpan r n S) ∧
          IsBoundedZ r n (shadowOfSet r n S)
            (2 * (Nat.factorial q : ℝ) * (((8 * r : ℕ) : ℝ) ^ r) * ν ^ (((b : ℝ)⁻¹)))

/-- Lemma 5.13 (bounded integral decomposition of K^r_q-divisible vectors). -/
def claim_23 : Prop :=
  ∀ q r : ℕ, 1 ≤ r → r < q →
    let Q := Nat.choose q r
    let b := 2 ^ (3 ^ (r + q))
    let N := Nat.factorial ((2 * q) ^ q)
    ∃ n₀ : ℕ, ∀ (n : ℕ) (θ : ℝ) (J : KGraphVec r n),
      n₀ < n →
      (n : ℝ) ^ (-((4 * (Q : ℝ) * (b : ℝ))⁻¹)) < θ →
      IsKrqDivisibleZ q r n J →
      IsBoundedZ r n J θ →
      ∃ Φ : KGraphVec q n,
        shadow r q n Φ = J ∧
        IsBoundedZ r n (shadowPos r q n Φ) (((N : ℝ) ^ 2) * θ) ∧
        IsBoundedZ r n (shadowNeg r q n Φ) (((N : ℝ) ^ 2) * θ)

/-- Lemma 5.15 (bounded integral decomposition in the N-divisible case). -/
def claim_24 : Prop :=
  ∀ q r : ℕ, 1 ≤ r → r < q →
    let N := Nat.factorial ((2 * q) ^ q)
    ∃ n₀ : ℕ, ∀ (n : ℕ) (θ : ℝ) (J : KGraphVec r n),
      n₀ < n →
      (n : ℝ) ^ (-(1 : ℝ) / 2) < θ →
      (∀ e, (N : ℤ) ∣ J e) →
      IsBoundedZ r n J θ →
      ∃ Φ : KGraphVec q n,
        shadow r q n Φ = J ∧
        IsBoundedZ r n (shadowPos r q n Φ) ((((2 * q : ℕ) : ℝ) ^ q) * (N : ℝ) * θ) ∧
        IsBoundedZ r n (shadowNeg r q n Φ) ((((2 * q : ℕ) : ℝ) ^ q) * (N : ℝ) * θ)

/-- Lemma 5.16 (flattening a bounded integer vector modulo shadows). -/
def claim_25 : Prop :=
  ∀ q r : ℕ, 1 ≤ r → r < q →
    ∃ n₀ : ℕ, ∀ (n : ℕ) (θ : ℝ) (J : KGraphVec r n),
      n₀ < n →
      (n : ℝ) ^ (-(1 : ℝ) / 2) < θ →
      IsBoundedZ r n J θ →
      ∃ (J' : KGraphVec r n) (Φ : KGraphVec q n),
        shadow r q n Φ = J - J' ∧
        (∀ e, (|J' e| : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 10)) ∧
        IsBoundedZ r n J' (((q : ℝ) ^ q) * θ) ∧
        IsBoundedZ r n (shadowPos r q n Φ) (((q : ℝ) ^ q) * θ) ∧
        IsBoundedZ r n (shadowNeg r q n Φ) (((q : ℝ) ^ q) * θ)

/-- Lemma 5.17 (compressing a bounded integer vector into a typical subgraph L, as printed). -/
def claim_26 : Prop :=
  ∀ q r : ℕ, 1 ≤ r → r < q →
    let Q := Nat.choose q r
    ∃ n₀ : ℕ, ∀ (n : ℕ) (θ c : ℝ) (J : KGraphVec r n) (L : Finset (Finset (Fin n))),
      n₀ < n → 0 < θ →
      IsBoundedZ r n J θ →
      IsRGraph r L →
      IsTypical r n L c Q →
      IsBoundedWrtL r n J L θ Q →
      ∃ (J' : KGraphVec r n) (Φ : KGraphVec q n),
        (∀ e, e.1 ∉ L → J' e = 0) ∧
        shadow r q n Φ = J - J' ∧
        IsBoundedZ r n J' (((q : ℝ) ^ q) * θ) ∧
        IsBoundedZ r n (shadowPos r q n Φ) (((q : ℝ) ^ q) * θ) ∧
        IsBoundedZ r n (shadowNeg r q n Φ) (((q : ℝ) ^ q) * θ)

theorem refute_claim_26 : ¬ claim_26 := by
  intro hclaim
  obtain ⟨n₀, hspec⟩ := hclaim 3 2 (by omega) (by omega)
  let n : ℕ := max (n₀ + 1) 4
  have hn4 : 4 ≤ n := le_max_right _ _
  have hngt : n₀ < n := lt_of_lt_of_le (Nat.lt_succ_self n₀) (le_max_left _ _)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  let v3 : Fin n := ⟨3, by omega⟩
  have hv01 : v0 ≠ v1 := by intro h; exact absurd (congrArg Fin.val h) (by simp [v0, v1])
  have hv23 : v2 ≠ v3 := by intro h; exact absurd (congrArg Fin.val h) (by simp [v2, v3])
  have hv02 : v0 ≠ v2 := by intro h; exact absurd (congrArg Fin.val h) (by simp [v0, v2])
  have hv03 : v0 ≠ v3 := by intro h; exact absurd (congrArg Fin.val h) (by simp [v0, v3])
  let e0 : Finset (Fin n) := {v0, v1}
  let e1 : Finset (Fin n) := {v2, v3}
  have he0c : e0.card = 2 := Finset.card_pair hv01
  have he1c : e1.card = 2 := Finset.card_pair hv23
  let L : Finset (Finset (Fin n)) := {e1}
  have hLr : IsRGraph 2 L := fun e he => by rw [Finset.mem_singleton.mp he]; exact he1c
  let J : KGraphVec 2 n := fun e => if e.1 = e0 then 1 else 0
  let θ : ℝ := (n : ℝ) ^ 6 + 1
  have hθpos : 0 < θ := by positivity
  have hJbdd : IsBoundedZ 2 n J θ := by
    intro S _
    have hsum_le : (∑ e : {e : Finset (Fin n) // e.card = 2},
        if S ⊆ e.1 then (|J e| : ℝ) else 0) ≤ 1 := by
      have hle : (∑ e : {e : Finset (Fin n) // e.card = 2},
          if S ⊆ e.1 then (|J e| : ℝ) else 0) ≤
          ∑ e : {e : Finset (Fin n) // e.card = 2}, (if e.1 = e0 then (1 : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro e _
        dsimp only [J]
        split_ifs <;> norm_num
      have heq1 : (∑ e : {e : Finset (Fin n) // e.card = 2}, (if e.1 = e0 then (1 : ℝ) else 0)) = 1 := by
        rw [Finset.sum_eq_single (⟨e0, he0c⟩ : {e : Finset (Fin n) // e.card = 2})]
        · simp
        · intro e _ hne
          rw [if_neg (fun h => hne (Subtype.ext h))]
        · intro h; exact absurd (Finset.mem_univ _) h
      linarith
    have hθn : (1 : ℝ) < θ * (n : ℝ) := by
      dsimp only [θ]
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 6 := one_le_pow₀ hn1
      nlinarith
    linarith
  have hdL : density 2 n L = ((Nat.choose n 2 : ℕ) : ℝ)⁻¹ := by
    unfold density L
    simp [one_div]
  have hdL_pos : 0 < density 2 n L := by
    rw [hdL]
    exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have hch_le : (Nat.choose n 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hnat : Nat.choose n 2 ≤ n ^ 2 := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (by nlinarith [Nat.sub_le n 1])
    exact_mod_cast hnat
  have hdL_lb : ((n : ℝ) ^ 2)⁻¹ ≤ density 2 n L := by
    rw [hdL]
    exact inv_anti₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) hch_le
  have hQ3 : Nat.choose 3 2 = 3 := by decide
  have hLtyp : IsTypical 2 n L θ (Nat.choose 3 2) := by
    rw [hQ3]
    intro A _ hAcard
    dsimp only
    by_cases hA0 : A.card = 0
    · have hAe : A = ∅ := Finset.card_eq_zero.mp hA0
      have hcn : commonNbrs L ∅ = Finset.univ := by ext v; simp [commonNbrs]
      rw [hAe, hcn]
      simp
    · have hA1 : 1 ≤ A.card := Nat.one_le_iff_ne_zero.mpr hA0
      constructor
      · have hneg : 1 - (A.card : ℝ) * θ ≤ 0 := by
          have hA1R : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA1
          have hθ1 : (1 : ℝ) ≤ θ := by dsimp only [θ]; nlinarith [one_le_pow₀ hn1 (n := 6)]
          nlinarith
        have hmul : (1 - (A.card : ℝ) * θ) * density 2 n L ^ A.card * (n : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hneg (pow_nonneg hdL_pos.le _)) hnR.le
        exact hmul.trans (Nat.cast_nonneg _)
      · have hcn_le : ((commonNbrs L A).card : ℝ) ≤ (n : ℝ) := by
          have : (commonNbrs L A).card ≤ n := by
            simpa using Finset.card_le_card (Finset.subset_univ (commonNbrs L A))
          exact_mod_cast this
        have hdL_le1 : density 2 n L ≤ 1 := by
          rw [hdL]
          exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n))
        have hpow_lb : ((n : ℝ) ^ 6)⁻¹ ≤ density 2 n L ^ A.card := by
          calc ((n : ℝ) ^ 6)⁻¹ = (((n : ℝ) ^ 2)⁻¹) ^ 3 := by rw [inv_pow]; ring
            _ ≤ (density 2 n L) ^ 3 := pow_le_pow_left₀ (by positivity) hdL_lb 3
            _ ≤ (density 2 n L) ^ A.card := pow_le_pow_of_le_one hdL_pos.le hdL_le1 hAcard
        have hge1 : 1 ≤ (1 + (A.card : ℝ) * θ) * density 2 n L ^ A.card := by
          have hA1R : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA1
          have h1 : (n : ℝ) ^ 6 ≤ 1 + (A.card : ℝ) * θ := by
            dsimp only [θ]; nlinarith [one_le_pow₀ hn1 (n := 6)]
          calc (1 : ℝ) = (n : ℝ) ^ 6 * ((n : ℝ) ^ 6)⁻¹ := by
                field_simp [(pow_pos hnR 6).ne']
            _ ≤ (1 + (A.card : ℝ) * θ) * density 2 n L ^ A.card :=
                mul_le_mul h1 hpow_lb (by positivity) (by positivity)
        calc ((commonNbrs L A).card : ℝ) ≤ 1 * (n : ℝ) := by linarith
          _ ≤ (1 + (A.card : ℝ) * θ) * density 2 n L ^ A.card * (n : ℝ) :=
              mul_le_mul_of_nonneg_right hge1 hnR.le
  have hJbL : IsBoundedWrtL 2 n J L θ (Nat.choose 3 2) := by
    rw [hQ3]
    intro m H e he F φ hHr hHcard heNew hExt
    have hXle : XExtWeighted L 2 J H e he F φ ≤ ((extEmbeddings L (H.erase e) F φ).card : ℝ) := by
      unfold XExtWeighted
      calc ∑ ψ ∈ extEmbeddings L (H.erase e) F φ,
            (if hcard : (e.image ψ).card = 2 then (|J ⟨e.image ψ, hcard⟩| : ℝ) else 0)
          ≤ ∑ _ψ ∈ extEmbeddings L (H.erase e) F φ, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro ψ _
            split_ifs
            · dsimp only [J]; split_ifs <;> norm_num
            · norm_num
        _ = ((extEmbeddings L (H.erase e) F φ).card : ℝ) := by simp
    have hcard_le : (extEmbeddings L (H.erase e) F φ).card ≤ n ^ (Finset.univ \ F).card := by
      let proj : (Fin m → Fin n) → ({x // x ∈ Finset.univ \ F} → Fin n) := fun ψ x => ψ x.1
      have hinjOn : Set.InjOn proj (extEmbeddings L (H.erase e) F φ : Set (Fin m → Fin n)) := by
        intro ψ₁ hψ₁ ψ₂ hψ₂ hEq
        have hr1 := (Finset.mem_filter.mp hψ₁).2.2.1
        have hr2 := (Finset.mem_filter.mp hψ₂).2.2.1
        funext i
        by_cases hi : i ∈ F
        · exact (hr1 ⟨i, hi⟩).trans (hr2 ⟨i, hi⟩).symm
        · exact congrFun hEq ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
      calc (extEmbeddings L (H.erase e) F φ).card
          ≤ (Finset.univ : Finset ({x // x ∈ Finset.univ \ F} → Fin n)).card :=
            Finset.card_le_card_of_injOn proj (fun _ _ => Finset.mem_univ _) hinjOn
        _ = n ^ (Finset.univ \ F).card := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    have hXleN : XExtWeighted L 2 J H e he F φ ≤ (n : ℝ) ^ (Finset.univ \ F).card :=
      hXle.trans (by exact_mod_cast hcard_le)
    have hnew_le2 : (extNewEdges (H.erase e) F).card ≤ 2 := by
      have hsub : extNewEdges (H.erase e) F ⊆ H.erase e := Finset.sdiff_subset
      have heH : e ∈ H := (Finset.mem_sdiff.mp heNew).1
      calc (extNewEdges (H.erase e) F).card ≤ (H.erase e).card := Finset.card_le_card hsub
        _ = H.card - 1 := Finset.card_erase_of_mem heH
        _ ≤ 2 := by omega
    have hdL_le1 : density 2 n L ≤ 1 := by
      rw [hdL]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n))
    have hpow_lb : ((n : ℝ) ^ 4)⁻¹ ≤ density 2 n L ^ (extNewEdges (H.erase e) F).card := by
      calc ((n : ℝ) ^ 4)⁻¹ = (((n : ℝ) ^ 2)⁻¹) ^ 2 := by rw [inv_pow]; ring
        _ ≤ (density 2 n L) ^ 2 := pow_le_pow_left₀ (by positivity) hdL_lb 2
        _ ≤ (density 2 n L) ^ (extNewEdges (H.erase e) F).card :=
            pow_le_pow_of_le_one hdL_pos.le hdL_le1 hnew_le2
    have hθd_gt1 : 1 < θ * density 2 n L ^ (extNewEdges (H.erase e) F).card := by
      have hθgt : (n : ℝ) ^ 4 < θ := by
        dsimp only [θ]
        have h46 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ hn1 (by omega)
        linarith
      calc (1 : ℝ) = (n : ℝ) ^ 4 * ((n : ℝ) ^ 4)⁻¹ := by
            field_simp [(pow_pos hnR 4).ne']
        _ < θ * ((n : ℝ) ^ 4)⁻¹ := mul_lt_mul_of_pos_right hθgt (by positivity)
        _ ≤ θ * density 2 n L ^ (extNewEdges (H.erase e) F).card :=
            mul_le_mul_of_nonneg_left hpow_lb hθpos.le
    calc XExtWeighted L 2 J H e he F φ
        ≤ 1 * (n : ℝ) ^ (Finset.univ \ F).card := by linarith
      _ < (θ * density 2 n L ^ (extNewEdges (H.erase e) F).card) * (n : ℝ) ^ (Finset.univ \ F).card :=
          mul_lt_mul_of_pos_right hθd_gt1 (pow_pos hnR _)
  obtain ⟨J', Φ, hJ'supp, hsh, _, _, _⟩ := hspec n θ θ J L hngt hθpos hJbdd hLr hLtyp hJbL
  -- Count edges containing v0: LHS is even, RHS is 1!
  have hLHS_even : (2 : ℤ) ∣ ∑ e : {e : Finset (Fin n) // e.card = 2},
      if v0 ∈ e.1 then shadow 2 3 n Φ e else 0 := by
    have hswap : (∑ e : {e : Finset (Fin n) // e.card = 2},
        if v0 ∈ e.1 then shadow 2 3 n Φ e else 0) =
        ∑ Q' : {Q' : Finset (Fin n) // Q'.card = 3},
          (∑ e : {e : Finset (Fin n) // e.card = 2},
            if v0 ∈ e.1 ∧ e.1 ⊆ Q'.1 then (1 : ℤ) else 0) * Φ Q' := by
      unfold shadow
      have hite : ∀ e : {e : Finset (Fin n) // e.card = 2},
          (if v0 ∈ e.1 then ∑ f : {f : Finset (Fin n) // f.card = 3}, if e.1 ⊆ f.1 then Φ f else 0 else 0) =
          ∑ f : {f : Finset (Fin n) // f.card = 3}, if v0 ∈ e.1 ∧ e.1 ⊆ f.1 then Φ f else 0 := by
        intro e
        by_cases hv : v0 ∈ e.1
        · rw [if_pos hv]
          apply Finset.sum_congr rfl; intro f _; simp [hv]
        · rw [if_neg hv]
          symm; apply Finset.sum_eq_zero; intro f _; simp [hv]
      simp_rw [hite, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro Q' _
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> simp_all
    rw [hswap]
    refine Finset.dvd_sum fun Q' _ => dvd_mul_of_dvd_left ?_ _
    by_cases hvQ : v0 ∈ Q'.1
    · have hcnt : (∑ e : {e : Finset (Fin n) // e.card = 2},
          if v0 ∈ e.1 ∧ e.1 ⊆ Q'.1 then (1 : ℤ) else 0) = 2 := by
        have hnat : ((Finset.univ : Finset {e : Finset (Fin n) // e.card = 2}).filter
            (fun e => v0 ∈ e.1 ∧ e.1 ⊆ Q'.1)).card = 2 := by
          have hbij : ((Finset.univ : Finset {e : Finset (Fin n) // e.card = 2}).filter
              (fun e => v0 ∈ e.1 ∧ e.1 ⊆ Q'.1)).card = (Q'.1.erase v0).card := by
            calc ((Finset.univ : Finset {e : Finset (Fin n) // e.card = 2}).filter
                  (fun e => v0 ∈ e.1 ∧ e.1 ⊆ Q'.1)).card
                = ((Q'.1.erase v0).powersetCard 1).card := by
                  refine Finset.card_bij (fun e _ => e.1.erase v0) ?_ ?_ ?_
                  · intro e he
                    have h := (Finset.mem_filter.mp he).2
                    have hcard1 : (e.1.erase v0).card = 1 := by
                      rw [Finset.card_erase_of_mem h.1, e.2]
                    exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase v0 h.2, hcard1⟩
                  · intro e₁ he₁ e₂ he₂ hEq
                    have h1 := (Finset.mem_filter.mp he₁).2.1
                    have h2 := (Finset.mem_filter.mp he₂).2.1
                    apply Subtype.ext
                    rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, hEq]
                  · intro s hs
                    rw [Finset.mem_powersetCard] at hs
                    have hvn : v0 ∉ s := fun h => (Finset.mem_erase.mp (hs.1 h)).1 rfl
                    have hcard2 : (insert v0 s).card = 2 := by
                      rw [Finset.card_insert_of_notMem hvn, hs.2]
                    refine ⟨⟨insert v0 s, hcard2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      Finset.mem_insert_self v0 s, Finset.insert_subset hvQ (hs.1.trans (Finset.erase_subset v0 Q'.1))⟩, ?_⟩
                    exact Finset.erase_insert hvn
              _ = (Q'.1.erase v0).card := by
                  rw [Finset.card_powersetCard, Nat.choose_one_right]
          rw [hbij, Finset.card_erase_of_mem hvQ, Q'.2]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hnat]
        norm_num
      rw [hcnt]
    · have hzero : (∑ e : {e : Finset (Fin n) // e.card = 2},
          if v0 ∈ e.1 ∧ e.1 ⊆ Q'.1 then (1 : ℤ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro e _
        rw [if_neg]
        rintro ⟨hv, hsub⟩
        exact hvQ (hsub hv)
      rw [hzero]
      exact dvd_zero 2
  have hRHS_one : (∑ e : {e : Finset (Fin n) // e.card = 2},
      if v0 ∈ e.1 then (J - J') e else 0) = 1 := by
    rw [Finset.sum_eq_single (⟨e0, he0c⟩ : {e : Finset (Fin n) // e.card = 2})]
    · have hv0e0 : v0 ∈ e0 := Finset.mem_insert_self v0 {v1}
      have he0L : e0 ∉ L := by
        simp only [L, Finset.mem_singleton]
        intro hEq
        have hv0e1 : v0 ∈ e1 := hEq ▸ hv0e0
        rcases Finset.mem_insert.mp hv0e1 with h | h
        · exact hv02 h
        · exact hv03 (Finset.mem_singleton.mp h)
      rw [if_pos hv0e0]
      simp [Pi.sub_apply, J, hJ'supp ⟨e0, he0c⟩ he0L]
    · intro e _ hne
      split_ifs with hv0e
      · have hene : e.1 ≠ e0 := fun h => hne (Subtype.ext h)
        have heL : e.1 ∉ L := by
          simp only [L, Finset.mem_singleton]
          intro hEq
          have hv0e1 : v0 ∈ e1 := hEq ▸ hv0e
          rcases Finset.mem_insert.mp hv0e1 with h | h
          · exact hv02 h
          · exact hv03 (Finset.mem_singleton.mp h)
        simp [Pi.sub_apply, J, hene, hJ'supp e heL]
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsh, hRHS_one] at hLHS_even
  omega

-- ============================================================================
-- Part 6: Section 6 (Cascade Compatibility Graphs, Lemma 6.11 & Lemma 6.14)
-- ============================================================================

def IsExchangeDecomp (q r p : ℕ) (hp : Nat.Prime p)
    (Ups Ups' : Finset (Fin q → Fin q × Fin p)) : Prop :=
  letI : NeZero p := ⟨hp.ne_zero⟩
  (∀ ψ ∈ Ups, ∀ i : Fin q, (ψ i).1 = i) ∧
  (∀ ψ ∈ Ups', ∀ i : Fin q, (ψ i).1 = i) ∧
  (fun i : Fin q => (i, (0 : Fin p))) ∈ Ups ∧
  IsKrqDecomp q r (completeQPartiteRGraph q r p) (Ups.image (fun ψ => Finset.univ.image ψ)) ∧
  IsKrqDecomp q r (completeQPartiteRGraph q r p) (Ups'.image (fun ψ => Finset.univ.image ψ)) ∧
  (∀ ψ ∈ Ups, ∀ ψ' ∈ Ups', ((Finset.univ.image ψ) ∩ (Finset.univ.image ψ')).card ≤ r) ∧
  (∀ ψ ∈ Ups, ∀ ψ₁ ∈ Ups', ∀ ψ₂ ∈ Ups',
    ψ₁ ≠ ψ₂ →
    ((Finset.univ.image ψ) ∩ (Finset.univ.image ψ₁)).card = r →
    ((Finset.univ.image ψ) ∩ (Finset.univ.image ψ₂)).card = r →
    Disjoint ((Finset.univ.image ψ₁) \ (Finset.univ.image ψ))
      ((Finset.univ.image ψ₂) \ (Finset.univ.image ψ)))

def IsCascadingClique {p q r n : ℕ} {K : Type*} [Field K] [Algebra (ZMod p) K]
    (fj : Fin n → K)
    (piMap : ∀ e : Finset (Fin n), {x // x ∈ e} → Fin q)
    (Gstarj : Finset (Finset (Fin n)))
    (φ : Fin q ↪ Fin n) : Prop :=
  cliqueEdges r (Finset.univ.image φ) ⊆ Gstarj ∧
  vecSpanDim p (fj ∘ φ) = q ∧
  ∀ e ∈ cliqueEdges r (Finset.univ.image φ), ∀ i : Fin q,
    (hi : φ i ∈ e) → piMap e ⟨φ i, hi⟩ = i

def IsCascadeWitness {p q r n : ℕ} {K : Type*} [Field K] [Algebra (ZMod p) K]
    (hrq : r < q) (hp : Nat.Prime p)
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (fj : Fin n → K)
    (Gstarj Mstarj : Finset (Finset (Fin n)))
    (Ups' : Finset (Fin q → Fin q × Fin p))
    (φ : Fin q ↪ Fin n) (φc : Fin q × Fin p ↪ Fin n)
    (absMap : (Fin q → Fin q × Fin p) → (Fin q × leftKer M → Fin n)) : Prop :=
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI := Classical.decEq K
  cliqueEdges r (Finset.univ.image φ) ⊆ Gstarj ∧
  (∀ e ∈ completeQPartiteRGraph q r p, e.image φc ∈ Gstarj) ∧
  (∀ i : Fin q, φc (i, (0 : Fin p)) = φ i) ∧
  spanDim p ((Finset.univ.image φc).image fj) =
    spanDim p ((Finset.univ.image φ).image fj) + q * (p - 1) ∧
  (∀ φ' ∈ Ups',
    let w : Fin q → K := fun i => fj (φc (φ' i))
    vecSpanDim p w = q ∧
    Function.Injective (absMap φ') ∧
    (∀ (i : Fin q) (x : leftKer M), fj (absMap φ' (i, x)) = w i + dotK x.1 w) ∧
    (∀ (ψ : Fin q → leftKer M) (a : Fin r → leftKer M),
      (∀ i : Fin q, fj (absMap φ' (i, ψ i)) = absorberV hrq.le M w a i) →
      Finset.univ.image (fun i : Fin q => absMap φ' (i, ψ i)) ∈ Mstarj)) ∧
  (∀ φ₁ ∈ Ups', ∀ φ₂ ∈ Ups', φ₁ ≠ φ₂ →
    ∀ (I₁ I₂ : Finset (Fin q)), I₁.card = r → I₂.card = r →
      ∀ (a₁ : {i // i ∈ I₁} → leftKer M) (a₂ : {i // i ∈ I₂} → leftKer M),
        I₁.attach.image (fun i => absMap φ₁ (i.1, a₁ i)) ≠
        I₂.attach.image (fun i => absMap φ₂ (i.1, a₂ i)))

def BGraph {p q r n : ℕ} {K : Type*} [Field K] [Algebra (ZMod p) K]
    (hrq : r < q) (hp : Nat.Prime p)
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (fj : Fin n → K)
    (Gstarj Mstarj : Finset (Finset (Fin n)))
    (Ups' : Finset (Fin q → Fin q × Fin p))
    (φ' : Fin q → Fin q × Fin p)
    (I I' : Finset (Fin q))
    (a_ker : {i // i ∈ I} → leftKer M)
    (e e' : Finset (Fin n)) : Prop :=
  letI : NeZero p := ⟨hp.ne_zero⟩
  e ∈ Gstarj ∧ e' ∈ Gstarj ∧
  ∃ (φ : Fin q ↪ Fin n) (φc : Fin q × Fin p ↪ Fin n)
    (absMap : (Fin q → Fin q × Fin p) → (Fin q × leftKer M → Fin n)),
    IsCascadeWitness hrq hp M fj Gstarj Mstarj Ups' φ φc absMap ∧
    I'.image (fun i => φc (i, (0 : Fin p))) = e' ∧
    I.attach.image (fun i => absMap φ' (i.1, a_ker i)) = e

def ABGraph {p q r : ℕ} {K : Type*} [Field K] [Algebra (ZMod p) K]
    {M : Matrix (Fin q) (Fin r) (ZMod p)}
    (I I' J : Finset (Fin q))
    (a_ker : {i // i ∈ I} → leftKer M)
    (x : {i // i ∈ I} → K) (x' : {i // i ∈ I'} → K) : Prop :=
  ∃ w : Fin q → ZMod p,
    (∀ i : {i // i ∈ I},
      algebraMap (ZMod p) K (w i.1 + dotProduct (a_ker i).1 w) = x i) ∧
    (∀ i : {i // i ∈ I'}, i.1 ∈ J →
      algebraMap (ZMod p) K (w i.1) = x' i)

def cascadeYMatrix {p q r : ℕ} {M : Matrix (Fin q) (Fin r) (ZMod p)}
    (I J : Finset (Fin q))
    (a_ker : {i // i ∈ I} → leftKer M) :
    Matrix {i // i ∈ I} {k : Fin q // k ∉ J} (ZMod p) :=
  Matrix.of (fun i k => (if i.1 = k.1 then 1 else 0) + (a_ker i).1 k.1)

noncomputable def cascadeRank {p q r : ℕ} {M : Matrix (Fin q) (Fin r) (ZMod p)}
    (I J : Finset (Fin q))
    (a_ker : {i // i ∈ I} → leftKer M) : ℕ :=
  (cascadeYMatrix I J a_ker).rank

/-- Lemma 6.11 (parts (1) and (2) as printed, using Definition 6.10 with w in F_p^q). -/
def claim_27 : Prop :=
  ∀ (q r n a p z : ℕ), 1 ≤ r → ∀ (hrq : r < q),
    ∀ (hp : Nat.Prime p), 2 ^ (8 * q) < p → p < 2 ^ (9 * q) →
    2 ≤ a → p ^ (a - 2) < n → n ≤ p ^ (a - 1) →
    ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K],
    Module.finrank (ZMod p) K = a →
    ∀ (M : Matrix (Fin q) (Fin r) (ZMod p)), IsGenericMatrix M →
    ∀ (f : Fin z → Fin n → K), (∀ j, Function.Injective (f j)) →
    ∀ (T : Finset (Fin n) → Fin z)
      (piMap : ∀ e : Finset (Fin n), {x // x ∈ e} → Fin q),
      (∀ e, e.card = r → Function.Injective (piMap e)) →
    ∀ (Mstarj : Fin z → Finset (Finset (Fin n))),
      (∀ j, ∀ Q' ∈ Mstarj j, Q'.card = q ∧ IsTemplateCompatible (r := r) M f T piMap j Q') →
    ∀ (Ups Ups' : Finset (Fin q → Fin q × Fin p)),
      IsExchangeDecomp q r p hp Ups Ups' →
    ∀ (j : Fin z) (φ' : Fin q → Fin q × Fin p), φ' ∈ Ups' →
      letI : NeZero p := ⟨hp.ne_zero⟩
      let J : Finset (Fin q) := Finset.univ.filter (fun i : Fin q => φ' i = (i, (0 : Fin p)))
      let Gstarj : Finset (Finset (Fin n)) := (Mstarj j).biUnion (cliqueEdges r)
      ∀ (I I' : Finset (Fin q)), I.card = r → I'.card = r → J ⊆ I' →
      ∀ (a_ker : {i // i ∈ I} → leftKer M),
        (∀ (e e' : Finset (Fin n)),
          BGraph hrq hp M (f j) Gstarj (Mstarj j) Ups' φ' I I' a_ker e e' →
          ∀ (x : {i // i ∈ I} → K) (x' : {i // i ∈ I'} → K),
            (∀ i : {i // i ∈ I}, ∃ (v : Fin n) (hv : v ∈ e), piMap e ⟨v, hv⟩ = i.1 ∧ f j v = x i) →
            (∀ i : {i // i ∈ I'}, ∃ (v : Fin n) (hv : v ∈ e'), piMap e' ⟨v, hv⟩ = i.1 ∧ f j v = x' i) →
            ABGraph I I' J a_ker x x') ∧
        (∀ x' : {i // i ∈ I'} → K,
          ∃ S : AffineSubspace K ({i // i ∈ I} → K),
            (S : Set ({i // i ∈ I} → K)) = {x | ABGraph I I' J a_ker x x'} ∧
            Module.finrank K S.direction = cascadeRank I J a_ker) ∧
        (∀ x : {i // i ∈ I} → K,
          ∃ S : AffineSubspace K ({i // i ∈ I'} → K),
            (S : Set ({i // i ∈ I'} → K)) = {x' | ABGraph I I' J a_ker x x'} ∧
            Module.finrank K S.direction = cascadeRank I J a_ker)

theorem refute_claim_27 : ¬ claim_27 := by
  intro hclaim
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ 24) (by norm_num)
  have hp_lt : p < 2 ^ 27 := by omega
  have hp_gt3 : 3 < p := by omega
  haveI : Fact p.Prime := ⟨hp_prime⟩
  letI : NeZero p := ⟨hp_prime.ne_zero⟩
  let K := GaloisField p 2
  letI : Fintype K := Fintype.ofFinite K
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
    have hk : k ≤ 2 := by simpa using Fintype.card_le_of_injective cols cols.injective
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
  -- Find α ∈ K not in the image of ZMod p
  have hα_ex : ∃ α : K, ∀ c : ZMod p, algebraMap (ZMod p) K c ≠ α := by
    by_contra hall
    push_neg at hall
    have hle : Fintype.card K ≤ Fintype.card (ZMod p) :=
      Fintype.card_le_of_surjective (algebraMap (ZMod p) K) hall
    rw [hKcard, ZMod.card] at hle
    have hlt : p < p ^ 2 := by nlinarith [hp_prime.two_le]
    omega
  obtain ⟨α, hα⟩ := hα_ex
  -- Build injective f : Fin 1 → Fin 3 → K
  let f : Fin 1 → Fin 3 → K := fun _ i =>
    if i = 0 then 0 else if i = 1 then 1 else α
  have hf_inj : ∀ j, Function.Injective (f j) := by
    intro _ i₁ i₂ h
    fin_cases i₁ <;> fin_cases i₂ <;> simp only [f, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
      ↓reduceIte] at h ⊢
    · exact absurd h zero_ne_one
    · exact absurd (by simpa using h) (hα 0)
    · exact absurd h one_ne_zero
    · exact absurd (by simpa using h) (hα 1)
    · exact absurd (by simpa using h.symm) (hα 0)
    · exact absurd (by simpa using h.symm) (hα 1)
  let T : Finset (Fin 3) → Fin 1 := fun _ => 0
  let piMap : ∀ e : Finset (Fin 3), {x // x ∈ e} → Fin 3 := fun _ x => x.1
  have hpi : ∀ e, e.card = 2 → Function.Injective (piMap e) := fun _ _ _ _ h => Subtype.ext h
  let Mstarj : Fin 1 → Finset (Finset (Fin 3)) := fun _ => ∅
  -- Build Ups, Ups' satisfying IsExchangeDecomp from Lemma 6.5 (prove_claim_15)
  obtain ⟨Υ0, Υ'0, hD0, hD'0, hInt0, hDisj0⟩ :=
    prove_claim_15 3 2 p (by omega) (by omega) hp_prime hp_gt hp_lt
  have hpart_unique : ∀ (C : Finset (Fin 3 × Fin p)),
      C.card = 3 → cliqueEdges 2 C ⊆ completeQPartiteRGraph 3 2 p →
      ∀ i : Fin 3, ∃! t : Fin p, (i, t) ∈ C := by
    intro C hCcard hCsub
    have hfst_inj : Set.InjOn Prod.fst (C : Set (Fin 3 × Fin p)) := by
      intro u hu v hv hfst
      by_contra hne
      have he : ({u, v} : Finset (Fin 3 × Fin p)) ∈ cliqueEdges 2 C := by
        rw [cliqueEdges, Finset.mem_powersetCard]
        refine ⟨?_, Finset.card_pair hne⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hu
        · rw [Finset.mem_singleton.mp hx]; exact hv
      have heG := hCsub he
      rw [completeQPartiteRGraph, Finset.mem_filter] at heG
      have himg : ({u, v} : Finset (Fin 3 × Fin p)).image Prod.fst = {u.1} := by
        ext x; simp [hfst]
      rw [himg, Finset.card_singleton] at heG
      omega
    have hfst_univ : C.image Prod.fst = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn hfst_inj, hCcard, Fintype.card_fin]
    intro i
    have hi : i ∈ C.image Prod.fst := hfst_univ ▸ Finset.mem_univ i
    obtain ⟨⟨j, t⟩, hmem, hj⟩ := Finset.mem_image.mp hi
    dsimp only at hj
    subst hj
    refine ⟨t, hmem, ?_⟩
    intro t' ht'
    have heq := hfst_inj ht' hmem rfl
    exact congrArg Prod.snd heq
  -- Pick C₀ ∈ Υ0 containing edge {(0,0), (1,0)}
  have he01 : ({((0 : Fin 3), (0 : Fin p)), ((1 : Fin 3), (0 : Fin p))} : Finset (Fin 3 × Fin p)) ∈
      completeQPartiteRGraph 3 2 p := by
    rw [completeQPartiteRGraph, Finset.mem_filter, Finset.mem_powersetCard]
    have hne : ((0 : Fin 3), (0 : Fin p)) ≠ ((1 : Fin 3), (0 : Fin p)) := by intro h; cases h
    refine ⟨⟨Finset.subset_univ _, Finset.card_pair hne⟩, ?_⟩
    rw [Finset.image_insert, Finset.image_singleton, Finset.card_pair (by decide : (0 : Fin 3) ≠ 1)]
  obtain ⟨C₀, ⟨hC₀, _⟩, _⟩ := hD0.2 _ he01
  have hC₀_part := hpart_unique C₀ (hD0.1 C₀ hC₀).1 (hD0.1 C₀ hC₀).2
  let c0 : Fin 3 → Fin p := fun i => Classical.choose (hC₀_part i)
  have hc0_mem : ∀ i : Fin 3, (i, c0 i) ∈ C₀ := fun i => (Classical.choose_spec (hC₀_part i)).1
  -- Partite shift equivalence mapping C₀ to {(i, 0) : i ∈ Fin 3}
  let shift : Fin 3 × Fin p ≃ Fin 3 × Fin p :=
    { toFun := fun x => (x.1, x.2 - c0 x.1)
      invFun := fun x => (x.1, x.2 + c0 x.1)
      left_inv := fun ⟨i, t⟩ => Prod.ext rfl (sub_add_cancel t (c0 i))
      right_inv := fun ⟨i, t⟩ => Prod.ext rfl (add_sub_cancel_right t (c0 i)) }
  have hshift_graph : ∀ e : Finset (Fin 3 × Fin p),
      e.image shift ∈ completeQPartiteRGraph 3 2 p ↔ e ∈ completeQPartiteRGraph 3 2 p := by
    intro e
    simp only [completeQPartiteRGraph, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Finset.card_image_of_injective _ shift.injective]
    have himg : (e.image shift).image Prod.fst = e.image Prod.fst := by
      ext i; simp [shift]
    rw [himg]
  have hshift_edges : ∀ (C : Finset (Fin 3 × Fin p)) (e : Finset (Fin 3 × Fin p)),
      e ∈ cliqueEdges 2 (C.image shift) ↔ e.image shift.symm ∈ cliqueEdges 2 C := by
    intro C e
    simp only [cliqueEdges, Finset.mem_powersetCard, Finset.card_image_of_injective _ shift.symm.injective]
    constructor
    · rintro ⟨hsub, hcard⟩
      refine ⟨?_, hcard⟩
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp (hsub hy)
      rwa [← hzy, Equiv.symm_apply_apply]
    · rintro ⟨hsub, hcard⟩
      refine ⟨?_, hcard⟩
      intro y hy
      have hy' : shift.symm y ∈ C := hsub (Finset.mem_image_of_mem _ hy)
      exact Finset.mem_image.mpr ⟨shift.symm y, hy', Equiv.apply_symm_apply shift y⟩
  have hshift_decomp : ∀ (Υ : Finset (Finset (Fin 3 × Fin p))),
      IsKrqDecomp 3 2 (completeQPartiteRGraph 3 2 p) Υ →
      IsKrqDecomp 3 2 (completeQPartiteRGraph 3 2 p) (Υ.image (fun C => C.image shift)) := by
    intro Υ hD
    refine ⟨?_, ?_⟩
    · intro C' hC'
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC'
      refine ⟨by rw [Finset.card_image_of_injective _ shift.injective]; exact (hD.1 C hC).1, ?_⟩
      intro e he
      have he' := (hD.1 C hC).2 ((hshift_edges C e).mp he)
      have heeq : (e.image shift.symm).image shift = e := by
        rw [Finset.image_image]; simp [Function.comp_def]
      rw [← heeq]
      exact (hshift_graph _).mpr he'
    · intro e he
      have he' : e.image shift.symm ∈ completeQPartiteRGraph 3 2 p := by
        have heeq : (e.image shift.symm).image shift = e := by
          rw [Finset.image_image]; simp [Function.comp_def]
        exact (hshift_graph _).mp (heeq.symm ▸ he)
      obtain ⟨C, ⟨hC, heC⟩, huniq⟩ := hD.2 _ he'
      refine ⟨C.image shift, ⟨Finset.mem_image_of_mem _ hC, (hshift_edges C e).mpr heC⟩, ?_⟩
      rintro C' ⟨hC', heC'⟩
      obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hC'
      have hEq := huniq C₁ ⟨hC₁, (hshift_edges C₁ e).mp heC'⟩
      rw [hEq]
  let Υ1 : Finset (Finset (Fin 3 × Fin p)) := Υ0.image (fun C => C.image shift)
  let Υ'1 : Finset (Finset (Fin 3 × Fin p)) := Υ'0.image (fun C => C.image shift)
  have hD1 : IsKrqDecomp 3 2 (completeQPartiteRGraph 3 2 p) Υ1 := hshift_decomp Υ0 hD0
  have hD'1 : IsKrqDecomp 3 2 (completeQPartiteRGraph 3 2 p) Υ'1 := hshift_decomp Υ'0 hD'0
  -- Convert cliques in Υ1, Υ'1 to partite functions Fin 3 → Fin 3 × Fin p
  let toMap : Finset (Fin 3 × Fin p) → (Fin 3 → Fin 3 × Fin p) := fun C i =>
    if h : ∃ t : Fin p, (i, t) ∈ C then (i, Classical.choose h) else (i, 0)
  have htoMap_fst : ∀ C i, (toMap C i).1 = i := by
    intro C i; dsimp only [toMap]; split_ifs <;> rfl
  have htoMap_img : ∀ C, C.card = 3 → cliqueEdges 2 C ⊆ completeQPartiteRGraph 3 2 p →
      Finset.univ.image (toMap C) = C := by
    intro C hCcard hCsub
    have hpu := hpart_unique C hCcard hCsub
    ext ⟨i, t⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      have hij : j = i := by
        have := congrArg Prod.fst hj
        rwa [htoMap_fst] at this
      subst hij
      have hex : ∃ t', (j, t') ∈ C := let ⟨t', ht', _⟩ := hpu j; ⟨t', ht'⟩
      simp only [toMap, dif_pos hex] at hj
      have htEq : Classical.choose hex = t := congrArg Prod.snd hj
      rw [← htEq]
      exact Classical.choose_spec hex
    · intro hmem
      refine ⟨i, ?_⟩
      have hex : ∃ t', (i, t') ∈ C := ⟨t, hmem⟩
      simp only [toMap, dif_pos hex]
      have huniq := (hpu i).unique (Classical.choose_spec hex) hmem
      rw [huniq]
  let Ups : Finset (Fin 3 → Fin 3 × Fin p) := Υ1.image toMap
  let Ups' : Finset (Fin 3 → Fin 3 × Fin p) := Υ'1.image toMap
  have hUps_img : Ups.image (fun ψ => Finset.univ.image ψ) = Υ1 := by
    ext C
    simp only [Ups, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨C₁, hC₁, rfl⟩, rfl⟩
      rwa [htoMap_img C₁ (hD1.1 C₁ hC₁).1 (hD1.1 C₁ hC₁).2]
    · intro hC
      exact ⟨toMap C, ⟨C, hC, rfl⟩, htoMap_img C (hD1.1 C hC).1 (hD1.1 C hC).2⟩
  have hUps'_img : Ups'.image (fun ψ => Finset.univ.image ψ) = Υ'1 := by
    ext C
    simp only [Ups', Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨C₁, hC₁, rfl⟩, rfl⟩
      rwa [htoMap_img C₁ (hD'1.1 C₁ hC₁).1 (hD'1.1 C₁ hC₁).2]
    · intro hC
      exact ⟨toMap C, ⟨C, hC, rfl⟩, htoMap_img C (hD'1.1 C hC).1 (hD'1.1 C hC).2⟩
  have hzero_mem_Υ1 : Finset.univ.image (fun i : Fin 3 => (i, (0 : Fin p))) ∈ Υ1 := by
    have hEq : C₀.image shift = Finset.univ.image (fun i : Fin 3 => (i, (0 : Fin p))) := by
      ext ⟨i, t⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, s⟩, hjs, hEq⟩
        have hji : j = i := congrArg Prod.fst hEq
        subst hji
        have hs : s = c0 j := (hC₀_part j).unique hjs (hc0_mem j)
        subst hs
        refine ⟨j, Prod.ext rfl ?_⟩
        have h2 : c0 j - c0 j = t := congrArg Prod.snd hEq
        rw [sub_self] at h2
        exact h2
      · rintro ⟨j, hEq⟩
        have hji : j = i := congrArg Prod.fst hEq
        have ht0 : (0 : Fin p) = t := congrArg Prod.snd hEq
        subst hji; subst ht0
        exact ⟨(j, c0 j), hc0_mem j, Prod.ext rfl (sub_self _)⟩
    rw [← hEq]
    exact Finset.mem_image_of_mem _ hC₀
  have hzero_mem_Ups : (fun i : Fin 3 => (i, (0 : Fin p))) ∈ Ups := by
    have hmap : toMap (Finset.univ.image (fun i : Fin 3 => (i, (0 : Fin p)))) =
        (fun i : Fin 3 => (i, (0 : Fin p))) := by
      funext i
      have hex : ∃ t, (i, t) ∈ Finset.univ.image (fun k : Fin 3 => (k, (0 : Fin p))) :=
        ⟨0, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      simp only [toMap, dif_pos hex]
      have hspec := Classical.choose_spec hex
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hspec
      exact Prod.ext rfl (congrArg Prod.snd hk).symm
    rw [← hmap]
    exact Finset.mem_image_of_mem _ hzero_mem_Υ1
  have himg_inter : ∀ A B : Finset (Fin 3 × Fin p),
      A.image shift ∩ B.image shift = (A ∩ B).image shift := by
    intro A B; ext x
    simp only [Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
      exact ⟨a, ⟨ha, shift.injective hba ▸ hb⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
  have himg_sdiff : ∀ A B : Finset (Fin 3 × Fin p),
      A.image shift \ B.image shift = (A \ B).image shift := by
    intro A B; ext x
    simp only [Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hnotB⟩
      refine ⟨a, ⟨ha, fun haB => hnotB ⟨a, haB, rfl⟩⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hnotB⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, fun ⟨b, hb, hba⟩ => hnotB (shift.injective hba ▸ hb)⟩
  have hExch : IsExchangeDecomp 3 2 p hp_prime Ups Ups' := by
    refine ⟨?_, ?_, hzero_mem_Ups, ?_, ?_, ?_, ?_⟩
    · intro ψ hψ i
      obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hψ
      exact htoMap_fst C i
    · intro ψ hψ i
      obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hψ
      exact htoMap_fst C i
    · rwa [hUps_img]
    · rwa [hUps'_img]
    · intro ψ hψ ψ' hψ'
      have h1 : Finset.univ.image ψ ∈ Υ1 := hUps_img ▸ Finset.mem_image_of_mem _ hψ
      have h2 : Finset.univ.image ψ' ∈ Υ'1 := hUps'_img ▸ Finset.mem_image_of_mem _ hψ'
      obtain ⟨C, hC, hCeq⟩ := Finset.mem_image.mp h1
      obtain ⟨C', hC', hC'eq⟩ := Finset.mem_image.mp h2
      rw [← hCeq, ← hC'eq, himg_inter, Finset.card_image_of_injective _ shift.injective]
      exact hInt0 C hC C' hC'
    · intro ψ hψ ψ₁ hψ₁ ψ₂ hψ₂ hne hcard1 hcard2
      have h1 : Finset.univ.image ψ ∈ Υ1 := hUps_img ▸ Finset.mem_image_of_mem _ hψ
      have h2 : Finset.univ.image ψ₁ ∈ Υ'1 := hUps'_img ▸ Finset.mem_image_of_mem _ hψ₁
      have h3 : Finset.univ.image ψ₂ ∈ Υ'1 := hUps'_img ▸ Finset.mem_image_of_mem _ hψ₂
      obtain ⟨C, hC, hCeq⟩ := Finset.mem_image.mp h1
      obtain ⟨C₁, hC₁, hC₁eq⟩ := Finset.mem_image.mp h2
      obtain ⟨C₂, hC₂, hC₂eq⟩ := Finset.mem_image.mp h3
      have hCne : C₁ ≠ C₂ := by
        intro hEq
        apply hne
        have himgEq : Finset.univ.image ψ₁ = Finset.univ.image ψ₂ := by rw [← hC₁eq, ← hC₂eq, hEq]
        funext i
        obtain ⟨D₁, _, rfl⟩ := Finset.mem_image.mp hψ₁
        obtain ⟨D₂, _, rfl⟩ := Finset.mem_image.mp hψ₂
        have hmem : toMap D₁ i ∈ Finset.univ.image (toMap D₂) :=
          himgEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        have hji : j = i := by
          have := congrArg Prod.fst hj
          rwa [htoMap_fst, htoMap_fst] at this
        rw [← hj, hji]
      rw [← hCeq, ← hC₁eq, himg_inter, Finset.card_image_of_injective _ shift.injective] at hcard1
      rw [← hCeq, ← hC₂eq, himg_inter, Finset.card_image_of_injective _ shift.injective] at hcard2
      have hdisj := hDisj0 C hC C₁ hC₁ C₂ hC₂ hCne hcard1 hcard2
      rw [← hCeq, ← hC₁eq, ← hC₂eq, himg_sdiff, himg_sdiff, Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hx2
      exact Finset.disjoint_left.mp hdisj ha (shift.injective hba ▸ hb)
  -- Find φ' ∈ Ups' with J = {0}
  have he02 : ({((0 : Fin 3), (0 : Fin p)), ((2 : Fin 3), (0 : Fin p))} : Finset (Fin 3 × Fin p)) ∈
      completeQPartiteRGraph 3 2 p := by
    rw [completeQPartiteRGraph, Finset.mem_filter, Finset.mem_powersetCard]
    have hne : ((0 : Fin 3), (0 : Fin p)) ≠ ((2 : Fin 3), (0 : Fin p)) := by intro h; cases h
    refine ⟨⟨Finset.subset_univ _, Finset.card_pair hne⟩, ?_⟩
    rw [Finset.image_insert, Finset.image_singleton, Finset.card_pair (by decide : (0 : Fin 3) ≠ 2)]
  obtain ⟨D₁, ⟨hD₁, he02D₁⟩, hD₁uniq⟩ := hD'1.2 _ he02
  let φ₁ : Fin 3 → Fin 3 × Fin p := toMap D₁
  have hφ₁_mem : φ₁ ∈ Ups' := Finset.mem_image_of_mem _ hD₁
  have hφ₁_img : Finset.univ.image φ₁ = D₁ := htoMap_img D₁ (hD'1.1 D₁ hD₁).1 (hD'1.1 D₁ hD₁).2
  -- Pick t : Fin p with t ≠ 0 and t ≠ (φ₁ 1).2
  have ht_ex : ∃ t : Fin p, t ≠ 0 ∧ t ≠ (φ₁ 1).2 := by
    have hcard : (Finset.univ \ ({(0 : Fin p), (φ₁ 1).2} : Finset (Fin p))).card > 0 := by
      have h1 : ({(0 : Fin p), (φ₁ 1).2} : Finset (Fin p)).card ≤ 2 := Finset.card_le_two
      have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({(0 : Fin p), (φ₁ 1).2} : Finset (Fin p)))
      rw [Finset.card_univ, Fintype.card_fin] at h2
      omega
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hcard
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ht
    push_neg at ht
    exact ⟨t, ht.2.1, ht.2.2⟩
  obtain ⟨t, ht0, ht1⟩ := ht_ex
  have he01t : ({((0 : Fin 3), (0 : Fin p)), ((1 : Fin 3), t)} : Finset (Fin 3 × Fin p)) ∈
      completeQPartiteRGraph 3 2 p := by
    rw [completeQPartiteRGraph, Finset.mem_filter, Finset.mem_powersetCard]
    have hne : ((0 : Fin 3), (0 : Fin p)) ≠ ((1 : Fin 3), t) := by intro h; cases h
    refine ⟨⟨Finset.subset_univ _, Finset.card_pair hne⟩, ?_⟩
    rw [Finset.image_insert, Finset.image_singleton, Finset.card_pair (by decide : (0 : Fin 3) ≠ 1)]
  obtain ⟨D₂, ⟨hD₂, he01tD₂⟩, _⟩ := hD'1.2 _ he01t
  let φ' : Fin 3 → Fin 3 × Fin p := toMap D₂
  have hφ'_mem : φ' ∈ Ups' := Finset.mem_image_of_mem _ hD₂
  have hφ'_img : Finset.univ.image φ' = D₂ := htoMap_img D₂ (hD'1.1 D₂ hD₂).1 (hD'1.1 D₂ hD₂).2
  have hφ'0 : φ' 0 = (0, 0) := by
    have hmem : ((0 : Fin 3), (0 : Fin p)) ∈ Finset.univ.image φ' := by
      rw [hφ'_img]; exact (Finset.mem_powersetCard.mp he01tD₂).1 (by simp)
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
    have hk0 : k = 0 := by have := congrArg Prod.fst hk; rwa [htoMap_fst] at this
    subst hk0; exact hk
  have hφ'1 : φ' 1 = (1, t) := by
    have hmem : ((1 : Fin 3), t) ∈ Finset.univ.image φ' := by
      rw [hφ'_img]; exact (Finset.mem_powersetCard.mp he01tD₂).1 (by simp)
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
    have hk1 : k = 1 := by have := congrArg Prod.fst hk; rwa [htoMap_fst] at this
    subst hk1; exact hk
  have hφ'2 : φ' 2 ≠ (2, 0) := by
    intro h2
    have he02D₂ : ({((0 : Fin 3), (0 : Fin p)), ((2 : Fin 3), (0 : Fin p))} : Finset (Fin 3 × Fin p)) ∈
        cliqueEdges 2 D₂ := by
      rw [cliqueEdges, Finset.mem_powersetCard]
      have hne : ((0 : Fin 3), (0 : Fin p)) ≠ ((2 : Fin 3), (0 : Fin p)) := by intro h; cases h
      refine ⟨?_, Finset.card_pair hne⟩
      intro x hx
      rw [← hφ'_img]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [← hφ'0]; exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
      · rw [Finset.mem_singleton.mp hx, ← h2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ 2)
    have hDeq : D₂ = D₁ := hD₁uniq D₂ ⟨hD₂, he02D₂⟩
    have h1mem : ((1 : Fin 3), t) ∈ Finset.univ.image φ₁ := by
      rw [hφ₁_img, ← hDeq, ← hφ'_img, ← hφ'1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ 1)
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h1mem
    have hk1 : k = 1 := by have := congrArg Prod.fst hk; rwa [htoMap_fst] at this
    subst hk1
    exact ht1 (congrArg Prod.snd hk).symm
  let J : Finset (Fin 3) := Finset.univ.filter (fun i : Fin 3 => φ' i = (i, (0 : Fin p)))
  have hJeq : J = {0} := by
    ext i
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases i
    · simp [hφ'0]
    · simp only [Fin.mk_one, Fin.reduceEq, iff_false]
      rw [hφ'1]; intro h; exact ht0 (congrArg Prod.snd h)
    · simp only [Fin.reduceFinMk, Fin.reduceEq, iff_false]
      exact hφ'2
  let I : Finset (Fin 3) := {0, 1}
  have hJsub : J ⊆ I := by rw [hJeq]; decide
  let a_ker : {i // i ∈ I} → leftKer M := fun _ => 0
  let x' : {i // i ∈ I} → K := fun _ => α
  have hres := hclaim 3 2 3 2 p 1 (by omega) (by omega) hp_prime hp_gt hp_lt
    (by omega) (by norm_num) (by simp; omega) K hKrank M hM f hf_inj T piMap hpi
    Mstarj (fun _ _ h => absurd h (Finset.notMem_empty _)) Ups Ups' hExch 0 φ' hφ'_mem
    I I (by decide) (by decide) hJsub a_ker
  obtain ⟨S, hSeq, hSdim⟩ := hres.2.1 x'
  have hEmpty : (S : Set ({i // i ∈ I} → K)) = ∅ := by
    rw [hSeq]
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨w, _, hJw⟩
    have h0J : (0 : Fin 3) ∈ J := by rw [hJeq]; simp
    exact hα (w 0) (hJw ⟨0, by decide⟩ h0J)
  have hSbot : S = ⊥ := SetLike.coe_injective (by simpa using hEmpty)
  rw [hSbot, AffineSubspace.direction_bot, finrank_bot] at hSdim
  -- Show cascadeRank I J a_ker ≥ 1
  have hrank_pos : 0 < cascadeRank I J a_ker := by
    unfold cascadeRank Matrix.rank
    have h1notJ : (1 : Fin 3) ∉ J := by rw [hJeq]; decide
    let v : {k : Fin 3 // k ∉ J} → ZMod p := fun k => if k.1 = 1 then 1 else 0
    have hmv_ne : (cascadeYMatrix I J a_ker).mulVecLin v ≠ 0 := by
      intro h0
      have h1 := congrFun h0 ⟨1, by decide⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at h1
      rw [Finset.sum_eq_single (⟨1, h1notJ⟩ : {k : Fin 3 // k ∉ J})] at h1
      · simp [cascadeYMatrix, v, a_ker] at h1
      · intro k _ hne
        have hk1 : k.1 ≠ 1 := fun h => hne (Subtype.ext h)
        simp [v, hk1]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrange_ne : LinearMap.range (cascadeYMatrix I J a_ker).mulVecLin ≠ ⊥ := by
      intro hbot
      have hmem : (cascadeYMatrix I J a_ker).mulVecLin v ∈ LinearMap.range (cascadeYMatrix I J a_ker).mulVecLin :=
        ⟨v, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hmv_ne hmem
    by_contra hle
    have h0 : Module.finrank (ZMod p) (LinearMap.range (cascadeYMatrix I J a_ker).mulVecLin) = 0 := by omega
    exact hrange_ne (Submodule.finrank_eq_zero.mp h0)
  have hSdim' : 0 = cascadeRank I J a_ker := hSdim
  omega

private lemma linearIndependent_map_algebraMap {F K : Type*} [Field F] [Field K] [Algebra F K]
    {ι κ : Type*} [Fintype κ] {v : κ → (ι → F)} (hv : LinearIndependent F v) :
    LinearIndependent K (fun j i => algebraMap F K (v j i)) := by
  let b := Module.Basis.ofVectorSpace F K
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  apply b.repr.injective
  rw [map_zero]
  ext t
  simp only [Finsupp.zero_apply]
  have hFlin : ∑ k : κ, (b.repr (c k) t) • v k = 0 := by
    funext i
    have hci : (∑ k : κ, c k * algebraMap F K (v k i)) = 0 := by
      have := congrFun hc i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    have hrep : (∑ k : κ, b.repr (c k * algebraMap F K (v k i)) t) = 0 := by
      have hlin := congrArg (fun x => ((Finsupp.lapply t).comp b.repr.toLinearMap) x) hci
      simpa [LinearMap.comp_apply, Finsupp.lapply_apply] using hlin
    have hterm : ∀ k : κ, b.repr (c k * algebraMap F K (v k i)) t = b.repr (c k) t * v k i := by
      intro k
      rw [mul_comm, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    simp_rw [hterm] at hrep
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hrep
  exact Fintype.linearIndependent_iff.mp hv (fun k => b.repr (c k) t) hFlin j

private lemma matrix_rank_map_algebraMap {F K : Type*} [Field F] [Field K] [Algebra F K]
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n F) :
    (A.map (algebraMap F K)).rank = A.rank := by
  let AK : Matrix m n K := A.map (algebraMap F K)
  have hmul : ∀ u : n → F, AK.mulVec (fun j => algebraMap F K (u j)) =
      fun i => algebraMap F K (A.mulVec u i) := by
    intro u
    funext i
    simp [AK, Matrix.mulVec, dotProduct, map_sum, map_mul]
  -- 1. Show finrank F (range A) ≤ finrank K (range AK)
  have hle_rank : Module.finrank F (LinearMap.range A.mulVecLin) ≤
      Module.finrank K (LinearMap.range AK.mulVecLin) := by
    let br := Module.finBasis F (LinearMap.range A.mulVecLin)
    let v : Fin (Module.finrank F (LinearMap.range A.mulVecLin)) → (m → F) := fun k => (br k).1
    have hv_li : LinearIndependent F v :=
      br.linearIndependent.map' (LinearMap.range A.mulVecLin).subtype (Submodule.ker_subtype _)
    have hvK_li : LinearIndependent K (fun k i => algebraMap F K (v k i)) :=
      linearIndependent_map_algebraMap hv_li
    have hvK_mem : ∀ k, (fun i => algebraMap F K (v k i)) ∈ LinearMap.range AK.mulVecLin := by
      intro k
      obtain ⟨u, hu⟩ := (br k).2
      refine ⟨fun j => algebraMap F K (u j), ?_⟩
      change AK.mulVec (fun j => algebraMap F K (u j)) = fun i => algebraMap F K (v k i)
      rw [hmul u]
      funext i
      exact congrArg (algebraMap F K) (congrFun hu i)
    let vSub : Fin (Module.finrank F (LinearMap.range A.mulVecLin)) → LinearMap.range AK.mulVecLin :=
      fun k => ⟨fun i => algebraMap F K (v k i), hvK_mem k⟩
    have hvSub_li : LinearIndependent K vSub :=
      LinearIndependent.of_comp (LinearMap.range AK.mulVecLin).subtype hvK_li
    simpa using hvSub_li.fintype_card_le_finrank
  -- 2. Show finrank F (ker A) ≤ finrank K (ker AK)
  have hle_ker : Module.finrank F (LinearMap.ker A.mulVecLin) ≤
      Module.finrank K (LinearMap.ker AK.mulVecLin) := by
    let bk := Module.finBasis F (LinearMap.ker A.mulVecLin)
    let w : Fin (Module.finrank F (LinearMap.ker A.mulVecLin)) → (n → F) := fun k => (bk k).1
    have hw_li : LinearIndependent F w :=
      bk.linearIndependent.map' (LinearMap.ker A.mulVecLin).subtype (Submodule.ker_subtype _)
    have hwK_li : LinearIndependent K (fun k j => algebraMap F K (w k j)) :=
      linearIndependent_map_algebraMap hw_li
    have hwK_mem : ∀ k, (fun j => algebraMap F K (w k j)) ∈ LinearMap.ker AK.mulVecLin := by
      intro k
      rw [LinearMap.mem_ker]
      change AK.mulVec (fun j => algebraMap F K (w k j)) = 0
      rw [hmul (w k)]
      have h0 : A.mulVec (w k) = 0 := LinearMap.mem_ker.mp (bk k).2
      funext i
      simp [congrFun h0 i]
    let wSub : Fin (Module.finrank F (LinearMap.ker A.mulVecLin)) → LinearMap.ker AK.mulVecLin :=
      fun k => ⟨fun j => algebraMap F K (w k j), hwK_mem k⟩
    have hwSub_li : LinearIndependent K wSub :=
      LinearIndependent.of_comp (LinearMap.ker AK.mulVecLin).subtype hwK_li
    simpa using hwSub_li.fintype_card_le_finrank
  have hrnF := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hrnK := LinearMap.finrank_range_add_finrank_ker AK.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrnF hrnK
  change Module.finrank K (LinearMap.range AK.mulVecLin) =
    Module.finrank F (LinearMap.range A.mulVecLin)
  omega

/-- Lemma 6.14 (upper bound on cascades using edge e in role (phi', a)). -/
def claim_28 : Prop :=
  ∀ (q r n a p z : ℕ), 1 ≤ r → ∀ (hrq : r < q),
    ∀ (hp : Nat.Prime p), 2 ^ (8 * q) < p → p < 2 ^ (9 * q) →
    2 ≤ a → p ^ (a - 2) < n → n ≤ p ^ (a - 1) →
    ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K],
    Module.finrank (ZMod p) K = a →
    ∀ (M : Matrix (Fin q) (Fin r) (ZMod p)), IsGenericMatrix M →
    ∀ (f : Fin z → Fin n → K), (∀ j, Function.Injective (f j)) →
    ∀ (T : Finset (Fin n) → Fin z)
      (piMap : ∀ e : Finset (Fin n), {x // x ∈ e} → Fin q),
      (∀ e, e.card = r → Function.Injective (piMap e)) →
    ∀ (Mstarj : Fin z → Finset (Finset (Fin n))),
      (∀ j, ∀ Q' ∈ Mstarj j, Q'.card = q ∧ IsTemplateCompatible (r := r) M f T piMap j Q') →
    ∀ (Ups Ups' : Finset (Fin q → Fin q × Fin p)),
      IsExchangeDecomp q r p hp Ups Ups' →
    ∀ (j : Fin z) (φ : Fin q ↪ Fin n),
      let Mstar : Finset (Finset (Fin n)) := Finset.univ.biUnion Mstarj
      let Gstarj : Finset (Finset (Fin n)) := (Mstarj j).biUnion (cliqueEdges r)
      let Gstar : Finset (Finset (Fin n)) := Mstar.biUnion (cliqueEdges r)
      IsCascadingClique (r := r) (p := p) (f j) piMap Gstarj φ →
      ∀ (e : Finset (Fin n)), e ∈ Gstar →
      ∀ (φ' : Fin q → Fin q × Fin p), φ' ∈ Ups' →
      ∀ (I : Finset (Fin q)), I.card = r →
      ∀ (a_ker : {i // i ∈ I} → leftKer M),
        letI : NeZero p := ⟨hp.ne_zero⟩
        let J : Finset (Fin q) := Finset.univ.filter (fun i : Fin q => φ' i = (i, (0 : Fin p)))
        letI := Classical.decPred (fun φc : Fin q × Fin p ↪ Fin n =>
          ∃ absMap : (Fin q → Fin q × Fin p) → (Fin q × leftKer M → Fin n),
            IsCascadeWitness hrq hp M (f j) Gstarj (Mstarj j) Ups' φ φc absMap ∧
            I.attach.image (fun i => absMap φ' (i.1, a_ker i)) = e)
        let cascades := (Finset.univ : Finset (Fin q × Fin p ↪ Fin n)).filter (fun φc =>
          ∃ absMap : (Fin q → Fin q × Fin p) → (Fin q × leftKer M → Fin n),
            IsCascadeWitness hrq hp M (f j) Gstarj (Mstarj j) Ups' φ φc absMap ∧
            I.attach.image (fun i => absMap φ' (i.1, a_ker i)) = e)
        (cascades.card : ℝ) ≤
          ((p ^ a : ℝ) ^ ((q : ℤ) * ((p : ℤ) - 1) - (cascadeRank I J a_ker : ℤ)))

theorem prove_claim_28 : claim_28 := by
  intro q r n a p z hr hrq hp hpgt hplt ha hngt hnle K _ _ _ hKrank M hM f hf T piMap _hpi
    Mstarj _hMstarj Ups Ups' hExch j φ Mstar Gstarj Gstar _hCasc e heGstar φ' hφ'Ups' I hI a_ker
  haveI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hKcard : Fintype.card K = p ^ a := by
    have h := Module.card_eq_pow_finrank (K := ZMod p) (V := K)
    rw [ZMod.card, hKrank] at h
    exact h
  have hfj : Function.Injective (f j) := hf j
  have hφ'1 : ∀ i : Fin q, (φ' i).1 = i := hExch.2.1 φ' hφ'Ups'
  have he_card : e.card = r := by
    obtain ⟨Q', _, heQ'⟩ := Finset.mem_biUnion.mp heGstar
    exact (Finset.mem_powersetCard.mp heQ').2
  let J : Finset (Fin q) := Finset.univ.filter (fun i : Fin q => φ' i = (i, (0 : Fin p)))
  letI := Classical.decPred (fun φc : Fin q × Fin p ↪ Fin n =>
    ∃ absMap : (Fin q → Fin q × Fin p) → (Fin q × leftKer M → Fin n),
      IsCascadeWitness hrq hp M (f j) Gstarj (Mstarj j) Ups' φ φc absMap ∧
      I.attach.image (fun i => absMap φ' (i.1, a_ker i)) = e)
  let cascades := (Finset.univ : Finset (Fin q × Fin p ↪ Fin n)).filter (fun φc =>
    ∃ absMap : (Fin q → Fin q × Fin p) → (Fin q × leftKer M → Fin n),
      IsCascadeWitness hrq hp M (f j) Gstarj (Mstarj j) Ups' φ φc absMap ∧
      I.attach.image (fun i => absMap φ' (i.1, a_ker i)) = e)
  change (cascades.card : ℝ) ≤
    ((p ^ a : ℝ) ^ ((q : ℤ) * ((p : ℤ) - 1) - (cascadeRank I J a_ker : ℤ)))
  -- Partition Fin q × Fin p into S1, S2, S3
  let S1 : Finset (Fin q × Fin p) := Finset.univ.image (fun i : Fin q => (i, (0 : Fin p)))
  let S2 : Finset (Fin q × Fin p) := (Finset.univ \ J).image φ'
  let S3 : Finset (Fin q × Fin p) := Finset.univ \ (S1 ∪ S2)
  have hS1_card : S1.card = q := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i₁ i₂ h; exact congrArg Prod.fst h
  have hφ'_inj : Function.Injective φ' := fun i₁ i₂ h => by
    have := congrArg Prod.fst h
    rwa [hφ'1 i₁, hφ'1 i₂] at this
  have hS2_card : S2.card = q - J.card := by
    rw [Finset.card_image_of_injective _ hφ'_inj,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hdisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hu1
    obtain ⟨i₂, hi₂, hEq⟩ := Finset.mem_image.mp hu2
    have hi12 : i₂ = i₁ := by
      have := congrArg Prod.fst hEq
      rwa [hφ'1 i₂] at this
    subst hi12
    have hmemJ : i₂ ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩
    exact (Finset.mem_sdiff.mp hi₂).2 hmemJ
  have hS3_card : S3.card = q * (p - 1) - (q - J.card) := by
    have hu : (S1 ∪ S2).card = q + (q - J.card) := by
      rw [Finset.card_union_of_disjoint hdisj12, hS1_card, hS2_card]
    have hle : q + (q - J.card) ≤ q * p := by
      have hp2 : 2 ≤ p := hp.two_le
      have : q - J.card ≤ q := Nat.sub_le q J.card
      nlinarith
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hu]
    have hqp : q * p - q = q * (p - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  have hrank_le : cascadeRank I J a_ker ≤ q - J.card := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (cascadeYMatrix I J a_ker).mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at hrn
    have hcardNotJ : Fintype.card {k : Fin q // k ∉ J} = q - J.card := by
      have hEq : (Finset.univ.filter (fun k : Fin q => k ∉ J)) = Finset.univ \ J := by
        ext k; simp
      rw [Fintype.card_subtype, hEq, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
    change Module.finrank (ZMod p) (LinearMap.range (cascadeYMatrix I J a_ker).mulVecLin) ≤ q - J.card
    omega
  have hsub_le : q - J.card ≤ q * (p - 1) := by
    have hp2 : 2 ≤ p := hp.two_le
    have h1 : 1 ≤ p - 1 := by omega
    have h2 : q - J.card ≤ q := Nat.sub_le q J.card
    nlinarith
  let YK : Matrix {i // i ∈ I} {k : Fin q // k ∉ J} K :=
    (cascadeYMatrix I J a_ker).map (algebraMap (ZMod p) K)
  letI := Classical.decEq K
  letI := Fintype.ofFinite (LinearMap.ker YK.mulVecLin)
  have hker_card : Fintype.card (LinearMap.ker YK.mulVecLin) =
      (p ^ a) ^ ((q - J.card) - cascadeRank I J a_ker) := by
    have hc := Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker YK.mulVecLin)
    rw [hKcard] at hc
    rw [hc]
    congr 1
    have hrn := LinearMap.finrank_range_add_finrank_ker YK.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at hrn
    have hcardNotJ : Fintype.card {k : Fin q // k ∉ J} = q - J.card := by
      have hEq : (Finset.univ.filter (fun k : Fin q => k ∉ J)) = Finset.univ \ J := by
        ext k; simp
      rw [Fintype.card_subtype, hEq, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
    have hrankEq : Module.finrank K (LinearMap.range YK.mulVecLin) = cascadeRank I J a_ker := by
      change YK.rank = (cascadeYMatrix I J a_ker).rank
      exact matrix_rank_map_algebraMap (cascadeYMatrix I J a_ker)
    omega
  -- Decompose cascades by the assignment τ : {i // i ∈ I} → {x // x ∈ e}
  classical
  let fiber (τ : {i // i ∈ I} → {x // x ∈ e}) : Finset (Fin q × Fin p ↪ Fin n) :=
    cascades.filter (fun φc =>
      ∃ absMap : (Fin q → Fin q × Fin p) → (Fin q × leftKer M → Fin n),
        IsCascadeWitness hrq hp M (f j) Gstarj (Mstarj j) Ups' φ φc absMap ∧
        ∀ i : {i // i ∈ I}, absMap φ' (i.1, a_ker i) = (τ i).1)
  have hcover : cascades ⊆ (Finset.univ : Finset ({i // i ∈ I} → {x // x ∈ e})).biUnion fiber := by
    intro φc hφc
    obtain ⟨absMap, hW, himg⟩ := (Finset.mem_filter.mp hφc).2
    let τ : {i // i ∈ I} → {x // x ∈ e} := fun i =>
      ⟨absMap φ' (i.1, a_ker i), himg ▸ Finset.mem_image_of_mem _ (Finset.mem_attach I i)⟩
    refine Finset.mem_biUnion.mpr ⟨τ, Finset.mem_univ τ, ?_⟩
    exact Finset.mem_filter.mpr ⟨hφc, absMap, hW, fun _ => rfl⟩
  have hfiber_bound : ∀ τ : {i // i ∈ I} → {x // x ∈ e},
      (fiber τ).card ≤ (p ^ a) ^ ((q - J.card) - cascadeRank I J a_ker) * n ^ S3.card := by
    intro τ
    by_cases hne : (fiber τ).Nonempty
    · obtain ⟨φc₀, hφc₀⟩ := hne
      obtain ⟨_, absMap₀, hW₀, hτ₀⟩ := Finset.mem_filter.mp hφc₀
      have hbase₀ : ∀ i : Fin q, φc₀ (i, (0 : Fin p)) = φ i := hW₀.2.2.1
      have hmatch_b : ∀ φc ∈ fiber τ, ∀ i : {i // i ∈ I},
          f j (φc (φ' i.1)) + dotK (a_ker i).1 (fun k => f j (φc (φ' k))) = f j (τ i).1 := by
        intro φc hφc i
        obtain ⟨_, absMap, hW, hτ⟩ := Finset.mem_filter.mp hφc
        have hEq := (hW.2.2.2.2.1 φ' hφ'Ups').2.2.1 i.1 (a_ker i)
        rw [← hEq, hτ i]
      let u0 : {k : Fin q // k ∉ J} → K := fun k => f j (φc₀ (φ' k.1))
      let toPair : (Fin q × Fin p ↪ Fin n) →
          ({k : Fin q // k ∉ J} → K) × ({u // u ∈ S3} → Fin n) :=
        fun φc => (fun k => f j (φc (φ' k.1)) - u0 k, fun u => φc u.1)
      have hker : ∀ φc ∈ fiber τ, (toPair φc).1 ∈ LinearMap.ker YK.mulVecLin := by
        intro φc hφc
        obtain ⟨_, _, hW, _⟩ := Finset.mem_filter.mp hφc
        have hbase : ∀ i : Fin q, φc (i, (0 : Fin p)) = φ i := hW.2.2.1
        rw [LinearMap.mem_ker]
        funext i
        change ∑ k : {k : Fin q // k ∉ J},
          YK i k * (f j (φc (φ' k.1)) - f j (φc₀ (φ' k.1))) = 0
        have h1 := hmatch_b φc hφc i
        have h0 := hmatch_b φc₀ hφc₀ i
        have hdiff : (f j (φc (φ' i.1)) - f j (φc₀ (φ' i.1))) +
            ∑ k : Fin q, algebraMap (ZMod p) K ((a_ker i).1 k) *
              (f j (φc (φ' k)) - f j (φc₀ (φ' k))) = 0 := by
          have hsub : (f j (φc (φ' i.1)) + dotK (a_ker i).1 (fun k => f j (φc (φ' k)))) -
              (f j (φc₀ (φ' i.1)) + dotK (a_ker i).1 (fun k => f j (φc₀ (φ' k)))) = 0 := by
            rw [h1, h0, sub_self]
          rw [← hsub]
          unfold dotK
          dsimp only
          have hsubSum : (∑ k : Fin q, algebraMap (ZMod p) K ((a_ker i).1 k) *
                (f j (φc (φ' k)) - f j (φc₀ (φ' k)))) =
              (∑ k : Fin q, algebraMap (ZMod p) K ((a_ker i).1 k) * f j (φc (φ' k))) -
              (∑ k : Fin q, algebraMap (ZMod p) K ((a_ker i).1 k) * f j (φc₀ (φ' k))) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro k _; ring
          rw [hsubSum]
          abel
        have hzeroJ : ∀ k : Fin q, k ∈ J → f j (φc (φ' k)) - f j (φc₀ (φ' k)) = 0 := by
          intro k hkJ
          have hkEq : φ' k = (k, (0 : Fin p)) := (Finset.mem_filter.mp hkJ).2
          rw [hkEq, hbase k, hbase₀ k, sub_self]
        have hsum_eq : ∑ k : {k : Fin q // k ∉ J},
            YK i k * (f j (φc (φ' k.1)) - f j (φc₀ (φ' k.1))) =
            (f j (φc (φ' i.1)) - f j (φc₀ (φ' i.1))) +
            ∑ k : Fin q, algebraMap (ZMod p) K ((a_ker i).1 k) *
              (f j (φc (φ' k)) - f j (φc₀ (φ' k))) := by
          have hsplit : ∑ k : {k : Fin q // k ∉ J},
              YK i k * (f j (φc (φ' k.1)) - f j (φc₀ (φ' k.1))) =
              (∑ k : {k : Fin q // k ∉ J},
                (if i.1 = k.1 then (1 : K) else 0) * (f j (φc (φ' k.1)) - f j (φc₀ (φ' k.1)))) +
              (∑ k : {k : Fin q // k ∉ J},
                algebraMap (ZMod p) K ((a_ker i).1 k.1) *
                  (f j (φc (φ' k.1)) - f j (φc₀ (φ' k.1)))) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro k _
            simp only [YK, cascadeYMatrix, Matrix.map_apply, Matrix.of_apply, map_add, add_mul]
            split_ifs <;> simp
          rw [hsplit]
          congr 1
          · by_cases hiJ : i.1 ∈ J
            · rw [hzeroJ i.1 hiJ]
              apply Finset.sum_eq_zero
              intro k _
              have hne' : i.1 ≠ k.1 := fun h => k.2 (h ▸ hiJ)
              simp [hne']
            · rw [Finset.sum_eq_single (⟨i.1, hiJ⟩ : {k : Fin q // k ∉ J})]
              · simp
              · intro k _ hne'
                have hval : i.1 ≠ k.1 := fun h => hne' (Subtype.ext h.symm)
                simp [hval]
              · intro h; exact absurd (Finset.mem_univ _) h
          · have hzeroSum : ∑ k ∈ J, algebraMap (ZMod p) K ((a_ker i).1 k) *
                (f j (φc (φ' k)) - f j (φc₀ (φ' k))) = 0 := by
              apply Finset.sum_eq_zero
              intro k hkJ
              rw [hzeroJ k hkJ, mul_zero]
            have hsub : ∑ k : {k : Fin q // k ∉ J},
                algebraMap (ZMod p) K ((a_ker i).1 k.1) * (f j (φc (φ' k.1)) - f j (φc₀ (φ' k.1))) =
                ∑ k ∈ Jᶜ, algebraMap (ZMod p) K ((a_ker i).1 k) *
                  (f j (φc (φ' k)) - f j (φc₀ (φ' k))) := by
              refine Finset.sum_bij (fun k _ => k.1) ?_ ?_ ?_ ?_
              · intro k _; exact Finset.mem_compl.mpr k.2
              · intro k₁ _ k₂ _ h; exact Subtype.ext h
              · intro k hk; exact ⟨⟨k, Finset.mem_compl.mp hk⟩, Finset.mem_univ _, rfl⟩
              · intro _ _; rfl
            rw [hsub, ← Finset.sum_add_sum_compl J, hzeroSum, zero_add]
        rw [hsum_eq, hdiff]
      have htoPair_inj : Set.InjOn toPair (fiber τ : Set (Fin q × Fin p ↪ Fin n)) := by
        intro φc₁ h₁ φc₂ h₂ hEq
        obtain ⟨_, _, hW₁, _⟩ := Finset.mem_filter.mp h₁
        obtain ⟨_, _, hW₂, _⟩ := Finset.mem_filter.mp h₂
        have hb₁ := hW₁.2.2.1
        have hb₂ := hW₂.2.2.1
        refine Function.Embedding.ext fun u => ?_
        by_cases hu1 : u ∈ S1
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu1
          rw [hb₁ i, hb₂ i]
        · by_cases hu2 : u ∈ S2
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu2
            have hkJ : k ∉ J := (Finset.mem_sdiff.mp hk).2
            have h1 := congrFun (congrArg Prod.fst hEq) ⟨k, hkJ⟩
            exact hfj (sub_left_inj.mp h1)
          · have hu3 : u ∈ S3 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simp [hu1, hu2]⟩
            exact congrFun (congrArg Prod.snd hEq) ⟨u, hu3⟩
      have hle := Finset.card_le_card_of_injOn toPair
        (fun φc hφc => Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem Subtype.val (Finset.mem_univ ⟨(toPair φc).1, hker φc hφc⟩),
           Finset.mem_univ _⟩)
        htoPair_inj
      rw [Finset.card_product, Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_univ, Finset.card_univ, hker_card, Fintype.card_fun, Fintype.card_coe,
        Fintype.card_fin] at hle
      exact hle
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hnat_bound : cascades.card ≤ (p ^ a) ^ (q * (p - 1) - cascadeRank I J a_ker) := by
    have h1 : cascades.card ≤ ∑ τ : {i // i ∈ I} → {x // x ∈ e}, (fiber τ).card :=
      le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
    have h2 : (∑ τ : {i // i ∈ I} → {x // x ∈ e}, (fiber τ).card) ≤
        r ^ r * ((p ^ a) ^ ((q - J.card) - cascadeRank I J a_ker) * n ^ S3.card) := by
      calc (∑ τ : {i // i ∈ I} → {x // x ∈ e}, (fiber τ).card)
          ≤ ∑ _τ : {i // i ∈ I} → {x // x ∈ e},
              ((p ^ a) ^ ((q - J.card) - cascadeRank I J a_ker) * n ^ S3.card) :=
            Finset.sum_le_sum (fun τ _ => hfiber_bound τ)
        _ = Fintype.card ({i // i ∈ I} → {x // x ∈ e}) *
              ((p ^ a) ^ ((q - J.card) - cascadeRank I J a_ker) * n ^ S3.card) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ = r ^ r * ((p ^ a) ^ ((q - J.card) - cascadeRank I J a_ker) * n ^ S3.card) := by
            rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, hI, he_card]
    have hr_le_S3 : r ≤ S3.card := by
      rw [hS3_card]
      have h28 : 256 ≤ 2 ^ (8 * q) := by
        have h1 : 2 ^ 8 ≤ 2 ^ (8 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at h1
        exact h1
      have hp3 : 3 ≤ p := by omega
      have h2q : q * 2 ≤ q * (p - 1) := Nat.mul_le_mul_left q (by omega)
      have hqJ : q - J.card ≤ q := Nat.sub_le q J.card
      omega
    have hr_le_p : r ≤ p := by
      have hpow : 8 * q < 2 ^ (8 * q) := Nat.lt_two_pow_self
      omega
    have hrr_le_pS3 : r ^ r ≤ p ^ S3.card :=
      le_trans (Nat.pow_le_pow_left hr_le_p r) (Nat.pow_le_pow_right hp.pos hr_le_S3)
    have hnS3_le : n ^ S3.card ≤ (p ^ (a - 1)) ^ S3.card := Nat.pow_le_pow_left hnle S3.card
    have hprod_le : r ^ r * n ^ S3.card ≤ (p ^ a) ^ S3.card := by
      calc r ^ r * n ^ S3.card
          ≤ p ^ S3.card * (p ^ (a - 1)) ^ S3.card := Nat.mul_le_mul hrr_le_pS3 hnS3_le
        _ = (p * p ^ (a - 1)) ^ S3.card := (Nat.mul_pow _ _ _).symm
        _ = (p ^ a) ^ S3.card := by
            congr 1
            rw [← pow_succ', show a - 1 + 1 = a by omega]
    calc cascades.card
        ≤ r ^ r * ((p ^ a) ^ ((q - J.card) - cascadeRank I J a_ker) * n ^ S3.card) :=
          le_trans h1 h2
      _ = (p ^ a) ^ ((q - J.card) - cascadeRank I J a_ker) * (r ^ r * n ^ S3.card) := by ring
      _ ≤ (p ^ a) ^ ((q - J.card) - cascadeRank I J a_ker) * (p ^ a) ^ S3.card :=
          Nat.mul_le_mul_left _ hprod_le
      _ = (p ^ a) ^ (((q - J.card) - cascadeRank I J a_ker) + S3.card) := (pow_add _ _ _).symm
      _ = (p ^ a) ^ (q * (p - 1) - cascadeRank I J a_ker) := by
          congr 1; rw [hS3_card]; omega
  have hexp_eq : ((q : ℤ) * ((p : ℤ) - 1) - (cascadeRank I J a_ker : ℤ)) =
      ((q * (p - 1) - cascadeRank I J a_ker : ℕ) : ℤ) := by
    have hp1 : 1 ≤ p := hp.one_le
    have hrc : cascadeRank I J a_ker ≤ q * (p - 1) := le_trans hrank_le hsub_le
    rw [Nat.cast_sub hrc, Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one]
  rw [hexp_eq, zpow_natCast]
  exact_mod_cast hnat_bound

-- ============================================================================
-- Part 8: Section 2 Concentration Inequalities (Lemmas 2.2, 2.4, 2.7, 2.9, 2.11)
-- ============================================================================

def IsFinProbDist {Ω : Type*} [Fintype Ω] (prob : Ω → ℝ) : Prop :=
  (∀ ω, 0 ≤ prob ω) ∧ (∑ ω : Ω, prob ω = 1)

def finProb {Ω : Type*} [Fintype Ω] (prob : Ω → ℝ) (E : Ω → Prop) [DecidablePred E] : ℝ :=
  ∑ ω : Ω, if E ω then prob ω else 0

def finExp {Ω : Type*} [Fintype Ω] (prob : Ω → ℝ) (X : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, prob ω * X ω

def IsFinAlgebra {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (F : Finset (Finset Ω)) : Prop :=
  Finset.univ ∈ F ∧ (∀ S ∈ F, Sᶜ ∈ F) ∧ (∀ S ∈ F, ∀ T ∈ F, S ∩ T ∈ F)

def IsFinFiltration {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (F : ℕ → Finset (Finset Ω)) : Prop :=
  (∀ i, IsFinAlgebra (F i)) ∧ (∀ i, F i ⊆ F (i + 1))

def IsFinMeasurable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (F : Finset (Finset Ω)) (X : Ω → ℝ) : Prop :=
  letI := Classical.decPred (fun ω : Ω => X ω < 0)
  ∀ t : ℝ, letI := Classical.decPred (fun ω : Ω => X ω < t);
    Finset.univ.filter (fun ω => X ω < t) ∈ F

def finAtom {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (F : Finset (Finset Ω)) (ω : Ω) : Finset Ω :=
  Finset.univ.filter (fun ω' => ∀ S ∈ F, ω ∈ S ↔ ω' ∈ S)

noncomputable def finCondExp {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (prob : Ω → ℝ) (F : Finset (Finset Ω)) (X : Ω → ℝ) (ω : Ω) : ℝ :=
  let W := ∑ ω' ∈ finAtom F ω, prob ω'
  if W = 0 then 0 else (∑ ω' ∈ finAtom F ω, prob ω' * X ω') / W

noncomputable def finCondVar {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (prob : Ω → ℝ) (F : Finset (Finset Ω)) (X : Ω → ℝ) (ω : Ω) : ℝ :=
  finCondExp prob F (fun ω' => (X ω' - finCondExp prob F X ω') ^ 2) ω

def IsFinSupermartingale {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (prob : Ω → ℝ) (F : ℕ → Finset (Finset Ω)) (A : ℕ → Ω → ℝ) : Prop :=
  (∀ i, IsFinMeasurable (F i) (A i)) ∧
  (∀ i ω, 0 < (∑ ω' ∈ finAtom (F i) ω, prob ω') → finCondExp prob (F i) (A (i + 1)) ω ≤ A i ω)

/-- Lemma 2.2 (Freedman supermartingale concentration inequality on finite probability spaces). -/
def claim_29 : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (prob : Ω → ℝ),
    IsFinProbDist prob →
    ∀ (F : ℕ → Finset (Finset Ω)) (A : ℕ → Ω → ℝ),
      IsFinFiltration F →
      IsFinSupermartingale prob F A →
      ∀ (a b v : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ v →
        (∀ i ω, A (i + 1) ω - A i ω ≤ b) →
        let E : Ω → Prop := fun ω =>
          ∃ j : ℕ, A 0 ω + a ≤ A j ω ∧
            (∑ i ∈ Finset.range j, finCondVar prob (F i) (A (i + 1)) ω) ≤ v
        letI := Classical.decPred E
        finProb prob E ≤ Real.exp (-(a ^ 2 / (2 * (v + a * b))))

-- Elementary calculus helpers for Freedman's inequality

private lemma exp_le_quad_of_le {M u : ℝ} (hM : 0 < M) (hu : u ≤ M) :
    Real.exp u ≤ 1 + u + ((Real.exp M - 1 - M) / M ^ 2) * u ^ 2 := by
  let c : ℝ := (Real.exp M - 1 - M) / M ^ 2
  have hc_pos : 0 < c := by
    have h1 : 1 + M + M ^ 2 / 2 ≤ Real.exp M := by
      have hs := Real.sum_le_exp_of_nonneg hM.le 3
      simp [Finset.sum_range_succ, Nat.factorial] at hs
      linarith
    have hnum : 0 < Real.exp M - 1 - M := by nlinarith
    exact div_pos hnum (sq_pos_of_pos hM)
  let g : ℝ → ℝ := fun x => 1 + x + c * x ^ 2 - Real.exp x
  suffices hgz : 0 ≤ g u by dsimp [g] at hgz; linarith
  have hg0 : g 0 = 0 := by simp [g]
  have hgM : g M = 0 := by
    dsimp only [g, c]
    field_simp [hM.ne']
    ring
  have hdg : ∀ x : ℝ, HasDerivAt g (1 + 2 * c * x - Real.exp x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := (hasDerivAt_id' x).const_add 1
    have h2 : HasDerivAt (fun x : ℝ => c * x ^ 2) (c * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul c
    exact ((h1.add h2).sub (Real.hasDerivAt_exp x)).congr_deriv (by ring)
  let g1 : ℝ → ℝ := fun x => 1 + 2 * c * x - Real.exp x
  have hdg1 : ∀ x : ℝ, HasDerivAt g1 (2 * c - Real.exp x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => 1 + 2 * c * x) (2 * c) x := by
      simpa using ((hasDerivAt_id' x).const_mul (2 * c)).const_add 1
    exact h1.sub (Real.hasDerivAt_exp x)
  -- For u ≤ 0: g'(x) = 1 + 2 c x - exp x; notice at x = 0, g1(0) = 0 and g1''(x) = -exp x < 0,
  -- Wait: for x ≤ 0, g''(x) = 2 c - exp x. Actually if 2 c ≤ 1, then g''(x) > 0 for x < log(2c) and < 0 for x > log(2c).
  -- Simpler: check sign of g'(x) directly using Rolle + strict concavity of g1!
  have h2c_gt1 : 1 < 2 * c := by
    have h3 : 1 + M + M ^ 2 / 2 + M ^ 3 / 6 ≤ Real.exp M := by
      have hs := Real.sum_le_exp_of_nonneg hM.le 4
      simp [Finset.sum_range_succ, Nat.factorial] at hs
      linarith
    dsimp only [c]
    rw [← sub_pos]
    have hM3 : 0 < M ^ 3 := pow_pos hM 3
    have hnum : 0 < 2 * (Real.exp M - 1 - M) - M ^ 2 := by nlinarith
    have hEq : 2 * ((Real.exp M - 1 - M) / M ^ 2) - 1 = (2 * (Real.exp M - 1 - M) - M ^ 2) / M ^ 2 := by
      field_simp [hM.ne']
    rw [hEq]
    exact div_pos hnum (sq_pos_of_pos hM)
  -- Wait: for ALL x ≤ 0, 2*c > 1 ≥ exp x, so g1'(x) = 2*c - exp x > 0 on (-∞, 0]!
  -- Since g1(0) = 0 and g1 is strictly increasing on (-∞, 0], g1(x) ≤ 0 for all x ≤ 0,
  -- so g is antitone on (-∞, 0], hence g(x) ≥ g(0) = 0 for ALL x ≤ 0!!
  rcases le_or_gt u 0 with hu0 | hu0
  · have hg1_le0 : ∀ x : ℝ, x ≤ 0 → g1 x ≤ 0 := by
      intro x hx
      have hmono : MonotoneOn g1 (Set.Iic 0) :=
        monotoneOn_of_deriv_nonneg (convex_Iic 0)
          (fun y _ => (hdg1 y).continuousAt.continuousWithinAt)
          (fun y _ => (hdg1 y).differentiableAt.differentiableWithinAt)
          (fun y hy => by
            rw [(hdg1 y).deriv]
            have hy0 : y ≤ 0 := le_of_lt (by simpa [interior_Iic] using hy)
            have hexp1 : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr hy0
            linarith)
      have h0 : g1 0 = 0 := by simp [g1]
      rw [← h0]
      exact hmono hx (by simp) hx
    have hg_anti : AntitoneOn g (Set.Iic 0) :=
      antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (fun y _ => (hdg y).continuousAt.continuousWithinAt)
        (fun y _ => (hdg y).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          rw [(hdg y).deriv]
          have hy0 : y ≤ 0 := le_of_lt (by simpa [interior_Iic] using hy)
          exact hg1_le0 y hy0)
    rw [← hg0]
    exact hg_anti hu0 (by simp) hu0
  · -- For u ∈ (0, M]: g1'(x) = 2*c - exp x is positive on [0, log(2c)) and negative on (log(2c), ∞).
    -- Let x₀ = Real.log (2 * c) > 0.
    -- On [0, x₀], g1 increases from g1(0) = 0, so g1 ≥ 0, hence g increases from g(0) = 0, so g ≥ 0 on [0, x₀]!
    -- On [x₀, ∞), g1 strictly decreases. Wait: g(u) ≥ min(g(0), g(M)) = 0!
    -- Specifically, let x₁ = min u (Real.log (2 * c)). Wait: if g1(u) ≥ 0, then g1 ≥ 0 on [0, u], so g(u) ≥ g(0) = 0;
    -- if g1(u) < 0, then since g1 decreases on [x₀, ∞) and u > x₀, g1 ≤ 0 on [u, M], so g(u) ≥ g(M) = 0!!
    let x₀ : ℝ := Real.log (2 * c)
    have hx₀_pos : 0 < x₀ := Real.log_pos h2c_gt1
    have hg1_mono : MonotoneOn g1 (Set.Icc 0 x₀) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 x₀)
        (fun y _ => (hdg1 y).continuousAt.continuousWithinAt)
        (fun y _ => (hdg1 y).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          rw [(hdg1 y).deriv]
          have hy2 : y ≤ x₀ := (Set.mem_Ioo.mp (by simpa [interior_Icc] using hy)).2.le
          have hexp : Real.exp y ≤ 2 * c := by
            calc Real.exp y ≤ Real.exp x₀ := Real.exp_le_exp.mpr hy2
              _ = 2 * c := Real.exp_log (by linarith)
          linarith)
    have hg1_anti : AntitoneOn g1 (Set.Ici x₀) :=
      antitoneOn_of_deriv_nonpos (convex_Ici x₀)
        (fun y _ => (hdg1 y).continuousAt.continuousWithinAt)
        (fun y _ => (hdg1 y).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          rw [(hdg1 y).deriv]
          have hy1 : x₀ ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
          have hexp : 2 * c ≤ Real.exp y := by
            calc 2 * c = Real.exp x₀ := (Real.exp_log (by linarith)).symm
              _ ≤ Real.exp y := Real.exp_le_exp.mpr hy1
          linarith)
    have hg1_0 : g1 0 = 0 := by simp [g1]
    by_cases hgu : 0 ≤ g1 u
    · -- g1 ≥ 0 on ALL of [0, u]!
      have hg_mono : MonotoneOn g (Set.Icc 0 u) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
          (fun y _ => (hdg y).continuousAt.continuousWithinAt)
          (fun y _ => (hdg y).differentiableAt.differentiableWithinAt)
          (fun y hy => by
            rw [(hdg y).deriv]
            have hy' := Set.mem_Ioo.mp (by simpa [interior_Icc] using hy)
            rcases le_or_gt y x₀ with hyx | hyx
            · rw [← hg1_0]
              exact hg1_mono ⟨le_rfl, hx₀_pos.le⟩ ⟨hy'.1.le, hyx⟩ hy'.1.le
            · have hux : x₀ ≤ u := le_trans hyx.le hy'.2.le
              exact le_trans hgu (hg1_anti hyx.le hux hy'.2.le))
      rw [← hg0]
      exact hg_mono ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0.le
    · -- g1 u < 0, which forces x₀ < u, so g1 ≤ 0 on ALL of [u, M]!
      push_neg at hgu
      have hux : x₀ < u := by
        by_contra hle
        push_neg at hle
        have hge : 0 ≤ g1 u := by
          rw [← hg1_0]
          exact hg1_mono ⟨le_rfl, hx₀_pos.le⟩ ⟨hu0.le, hle⟩ hu0.le
        linarith
      have hg_anti : AntitoneOn g (Set.Icc u M) :=
        antitoneOn_of_deriv_nonpos (convex_Icc u M)
          (fun y _ => (hdg y).continuousAt.continuousWithinAt)
          (fun y _ => (hdg y).differentiableAt.differentiableWithinAt)
          (fun y hy => by
            rw [(hdg y).deriv]
            have hy' := Set.mem_Ioo.mp (by simpa [interior_Icc] using hy)
            have h1 : g1 y ≤ g1 u := hg1_anti hux.le (le_trans hux.le hy'.1.le) hy'.1.le
            linarith)
      rw [← hgM]
      exact hg_anti ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu

private lemma freedman_phi_shift {u w : ℝ} (hu : 0 < u) (hw : 0 ≤ w) :
    Real.exp (-w) * ((Real.exp (u + w) - 1 - (u + w)) / (u + w) ^ 2) ≤
      (Real.exp u - 1 - u) / u ^ 2 := by
  have huw : 0 < u + w := by linarith
  have h1 : Real.exp (-w) * (Real.exp (u + w) - 1 - (u + w)) =
      Real.exp u - (1 + u + w) * Real.exp (-w) := by
    rw [mul_sub, mul_sub, mul_one, ← Real.exp_add]
    have hadd : -w + (u + w) = u := by ring
    rw [hadd]
    ring
  rw [mul_div_assoc', h1, div_le_div_iff₀ (sq_pos_of_pos huw) (sq_pos_of_pos hu)]
  let g : ℝ → ℝ := fun z =>
    u ^ 2 * (Real.exp u - (1 + u + z) * Real.exp (-z)) - (u + z) ^ 2 * (Real.exp u - 1 - u)
  suffices hgz : g w ≤ 0 by dsimp [g] at hgz; linarith
  have hg0 : g 0 = 0 := by simp [g]; ring
  have hdg : ∀ z : ℝ, HasDerivAt g
      ((u + z) * (u ^ 2 * Real.exp (-z) - 2 * (Real.exp u - 1 - u))) z := by
    intro z
    have hneg : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-z)) z :=
      ((hasDerivAt_neg z).exp).congr_deriv (by ring)
    have hlin : HasDerivAt (fun z : ℝ => 1 + u + z) 1 z := by
      simpa using (hasDerivAt_id' z).const_add (1 + u)
    have hprod : HasDerivAt (fun z : ℝ => (1 + u + z) * Real.exp (-z))
        (1 * Real.exp (-z) + (1 + u + z) * (-Real.exp (-z))) z := hlin.mul hneg
    have hpart1 : HasDerivAt (fun z : ℝ => u ^ 2 * (Real.exp u - (1 + u + z) * Real.exp (-z)))
        (u ^ 2 * (-(1 * Real.exp (-z) + (1 + u + z) * (-Real.exp (-z))))) z :=
      (hprod.const_sub (Real.exp u)).const_mul (u ^ 2)
    have hsq : HasDerivAt (fun z : ℝ => (u + z) ^ 2) (2 * (u + z)) z := by
      have ha : HasDerivAt (fun z : ℝ => u + z) 1 z := by
        simpa using (hasDerivAt_id' z).const_add u
      exact ((hasDerivAt_pow 2 (u + z)).comp z ha).congr_deriv (by ring)
    have hpart2 : HasDerivAt (fun z : ℝ => (u + z) ^ 2 * (Real.exp u - 1 - u))
        (2 * (u + z) * (Real.exp u - 1 - u)) z := hsq.mul_const _
    exact (hpart1.sub hpart2).congr_deriv (by ring)
  have hexp_ge : u ^ 2 / 2 ≤ Real.exp u - 1 - u := by
    have hs := Real.sum_le_exp_of_nonneg hu.le 3
    simp [Finset.sum_range_succ, Nat.factorial] at hs
    linarith
  have hanti : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun z _ => (hdg z).continuousAt.continuousWithinAt)
      (fun z _ => (hdg z).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [(hdg z).deriv]
        have hz0 : 0 ≤ z := le_of_lt (by simpa [interior_Ici] using hz)
        have hexp1 : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hfac1 : 0 ≤ u + z := by linarith
        have hfac2 : u ^ 2 * Real.exp (-z) - 2 * (Real.exp u - 1 - u) ≤ 0 := by
          have : u ^ 2 * Real.exp (-z) ≤ u ^ 2 * 1 := mul_le_mul_of_nonneg_left hexp1 (sq_nonneg u)
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos hfac1 hfac2)
  rw [← hg0]
  exact hanti (by simp) hw hw

private lemma freedman_phi_bound {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ((Real.exp x - 1 - x) / x ^ 2) * (1 - x) ≤ 1 / 2 := by
  have hxsq : 0 < x ^ 2 := sq_pos_of_pos hx0
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hxsq (by norm_num)]
  let h : ℝ → ℝ := fun z => z ^ 2 - 2 * (1 - z) * (Real.exp z - 1 - z)
  suffices hh : 0 ≤ h x by dsimp [h] at hh; linarith
  have hh0 : h 0 = 0 := by simp [h]
  have hdh : ∀ z : ℝ, HasDerivAt h (2 * z * (Real.exp z - 1)) z := by
    intro z
    have h1 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
    have h2 : HasDerivAt (fun z : ℝ => 2 * (1 - z)) (-2) z := by
      have ha : HasDerivAt (fun z : ℝ => 1 - z) (-1) z := (hasDerivAt_id' z).const_sub 1
      simpa using ha.const_mul 2
    have h3 : HasDerivAt (fun z : ℝ => Real.exp z - 1 - z) (Real.exp z - 1) z := by
      have ha : HasDerivAt (fun z : ℝ => Real.exp z - 1) (Real.exp z) z := (Real.hasDerivAt_exp z).sub_const 1
      exact ha.sub (hasDerivAt_id' z)
    exact (h1.sub (h2.mul h3)).congr_deriv (by ring)
  have hmono : MonotoneOn h (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun z _ => (hdh z).continuousAt.continuousWithinAt)
      (fun z _ => (hdh z).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [(hdh z).deriv]
        have hz0 : 0 ≤ z := le_of_lt (by simpa [interior_Ici] using hz)
        have hexp : 1 ≤ Real.exp z := Real.one_le_exp hz0
        nlinarith)
  rw [← hh0]
  exact hmono (by simp) hx0.le hx0.le

-- Finite algebra atom helpers

private lemma mem_finAtom_self {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (F : Finset (Finset Ω)) (ω : Ω) : ω ∈ finAtom F ω := by
  simp [finAtom]

private lemma finAtom_eq_of_mem {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {F : Finset (Finset Ω)} {ω ω' : Ω} (h : ω' ∈ finAtom F ω) :
    finAtom F ω' = finAtom F ω := by
  have heq : ∀ S ∈ F, ω ∈ S ↔ ω' ∈ S := (Finset.mem_filter.mp h).2
  ext x
  simp only [finAtom, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hx S hS => (heq S hS).trans (hx S hS), fun hx S hS => (heq S hS).symm.trans (hx S hS)⟩

private lemma finAtom_mono {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {F G : Finset (Finset Ω)} (hFG : F ⊆ G) (ω : Ω) :
    finAtom G ω ⊆ finAtom F ω := by
  intro x hx
  rw [finAtom, Finset.mem_filter] at hx ⊢
  exact ⟨Finset.mem_univ _, fun S hS => hx.2 S (hFG hS)⟩

private lemma finFiltration_mono {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {F : ℕ → Finset (Finset Ω)} (hF : IsFinFiltration F) {i j : ℕ} (hij : i ≤ j) :
    F i ⊆ F j := by
  induction hij with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (hF.2 _)

private lemma finMeasurable_eq_on_atom {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {F : Finset (Finset Ω)} {X : Ω → ℝ} (hX : IsFinMeasurable F X)
    {ω ω' : Ω} (hmem : ω' ∈ finAtom F ω) :
    X ω' = X ω := by
  have heq := (Finset.mem_filter.mp hmem).2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · letI := Classical.decPred (fun x : Ω => X x < X ω)
    have hS : Finset.univ.filter (fun x : Ω => X x < X ω) ∈ F := hX (X ω)
    have h2 : ω' ∈ Finset.univ.filter (fun x : Ω => X x < X ω) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    have h1 := (heq _ hS).mpr h2
    exact (lt_irrefl (X ω)) (Finset.mem_filter.mp h1).2
  · letI := Classical.decPred (fun x : Ω => X x < X ω')
    have hS : Finset.univ.filter (fun x : Ω => X x < X ω') ∈ F := hX (X ω')
    have h1 : ω ∈ Finset.univ.filter (fun x : Ω => X x < X ω') :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
    have h2 := (heq _ hS).mp h1
    exact (lt_irrefl (X ω')) (Finset.mem_filter.mp h2).2

private lemma finCondExp_def_pos {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (prob : Ω → ℝ) (F : Finset (Finset Ω)) (X : Ω → ℝ) (ω : Ω)
    (hW : ∑ ω' ∈ finAtom F ω, prob ω' ≠ 0) :
    finCondExp prob F X ω =
      (∑ ω' ∈ finAtom F ω, prob ω' * X ω') / (∑ ω' ∈ finAtom F ω, prob ω') := by
  unfold finCondExp; dsimp only; rw [if_neg hW]

private lemma finCondExp_eq_on_atom {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (prob : Ω → ℝ) (F : Finset (Finset Ω)) (X : Ω → ℝ)
    {ω ω' : Ω} (hmem : ω' ∈ finAtom F ω) :
    finCondExp prob F X ω' = finCondExp prob F X ω := by
  unfold finCondExp
  rw [finAtom_eq_of_mem hmem]

private lemma finCondVar_eq_on_atom {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (prob : Ω → ℝ) (F : Finset (Finset Ω)) (X : Ω → ℝ)
    {ω ω' : Ω} (hmem : ω' ∈ finAtom F ω) :
    finCondVar prob F X ω' = finCondVar prob F X ω :=
  finCondExp_eq_on_atom prob F _ hmem

private lemma finCondVar_nonneg {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {prob : Ω → ℝ} (hprob : IsFinProbDist prob) (F : Finset (Finset Ω))
    (X : Ω → ℝ) (ω : Ω) :
    0 ≤ finCondVar prob F X ω := by
  unfold finCondVar finCondExp
  dsimp only
  split_ifs with hW
  · exact le_rfl
  · exact div_nonneg
      (Finset.sum_nonneg (fun ω' _ => mul_nonneg (hprob.1 ω') (sq_nonneg _)))
      (Finset.sum_nonneg (fun ω' _ => hprob.1 ω'))

private lemma sum_over_atoms {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (F : Finset (Finset Ω)) (g : Ω → ℝ) :
    ∑ ω : Ω, g ω = ∑ S ∈ (Finset.univ : Finset Ω).image (finAtom F), ∑ ω ∈ S, g ω := by
  rw [← Finset.sum_biUnion]
  · congr 1
    ext ω
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_image, true_and, true_iff]
    exact ⟨finAtom F ω, ⟨ω, rfl⟩, mem_finAtom_self F ω⟩
  · intro S₁ hS₁ S₂ hS₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨ω₁, _, rfl⟩ := Finset.mem_image.mp hS₁
    obtain ⟨ω₂, _, rfl⟩ := Finset.mem_image.mp hS₂
    exact hne ((finAtom_eq_of_mem hx1).symm.trans (finAtom_eq_of_mem hx2))

private lemma freedman_step_mgf {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {prob : Ω → ℝ} (hprob : IsFinProbDist prob)
    {F : Finset (Finset Ω)} {A₀ A₁ : Ω → ℝ}
    (hA₀ : IsFinMeasurable F A₀)
    {b t : ℝ} (hb : 0 < b) (ht : 0 < t)
    (hstep : ∀ ω, A₁ ω - A₀ ω ≤ b)
    (hsuper : ∀ ω, 0 < (∑ ω' ∈ finAtom F ω, prob ω') → finCondExp prob F A₁ ω ≤ A₀ ω)
    (ω₀ : Ω) :
    ∑ ω ∈ finAtom F ω₀, prob ω * Real.exp (t * (A₁ ω - A₀ ω)) ≤
      (∑ ω ∈ finAtom F ω₀, prob ω) *
        Real.exp (((Real.exp (t * b) - 1 - t * b) / (t * b) ^ 2) * t ^ 2 *
          finCondVar prob F A₁ ω₀) := by
  set S := finAtom F ω₀
  set W := ∑ ω ∈ S, prob ω
  have hWnn : 0 ≤ W := Finset.sum_nonneg (fun ω _ => hprob.1 ω)
  by_cases hW0 : W = 0
  · have hzero : ∀ ω ∈ S, prob ω = 0 := by
      intro ω hω
      exact le_antisymm
        (by
          have hle : prob ω ≤ W :=
            Finset.single_le_sum (fun x _ => hprob.1 x) hω
          linarith)
        (hprob.1 ω)
    have hLHS : ∑ ω ∈ S, prob ω * Real.exp (t * (A₁ ω - A₀ ω)) = 0 := by
      apply Finset.sum_eq_zero; intro ω hω; rw [hzero ω hω, zero_mul]
    rw [hLHS, hW0, zero_mul]
  · have hWpos : 0 < W := lt_of_le_of_ne hWnn (Ne.symm hW0)
    set μ1 := finCondExp prob F A₁ ω₀
    have hμ1_eq : μ1 = (∑ ω ∈ S, prob ω * A₁ ω) / W := by
      unfold μ1 finCondExp; rw [if_neg hW0]
    set μ := μ1 - A₀ ω₀
    have hμle0 : μ ≤ 0 := by
      have := hsuper ω₀ hWpos; dsimp only [μ, μ1]; linarith
    have hV_eq : finCondVar prob F A₁ ω₀ =
        (∑ ω ∈ S, prob ω * (A₁ ω - μ1) ^ 2) / W := by
      unfold finCondVar
      rw [finCondExp_def_pos prob F _ ω₀ hW0]
      congr 1
      apply Finset.sum_congr rfl
      intro ω hω
      rw [finCondExp_eq_on_atom prob F A₁ hω]
    let M : ℝ := t * (b - μ)
    have hMpos : 0 < M := mul_pos ht (by linarith)
    let phiM : ℝ := (Real.exp M - 1 - M) / M ^ 2
    let phiTB : ℝ := (Real.exp (t * b) - 1 - t * b) / (t * b) ^ 2
    have hphi_shift : Real.exp (t * μ) * phiM ≤ phiTB := by
      have h := freedman_phi_shift (mul_pos ht hb) (show 0 ≤ -t * μ by nlinarith)
      have h1 : t * b + -t * μ = M := by dsimp only [M]; ring
      have h2 : -(-t * μ) = t * μ := by ring
      rwa [h1, h2] at h
    have hpt : ∀ ω ∈ S,
        Real.exp (t * (A₁ ω - A₀ ω)) ≤
        Real.exp (t * μ) * (1 + t * (A₁ ω - μ1) + phiM * (t * (A₁ ω - μ1)) ^ 2) := by
      intro ω hω
      have hA₀eq : A₀ ω = A₀ ω₀ := finMeasurable_eq_on_atom hA₀ hω
      have hdiff : t * (A₁ ω - A₀ ω) = t * μ + t * (A₁ ω - μ1) := by
        rw [hA₀eq]; dsimp only [μ]; ring
      rw [hdiff, Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply exp_le_quad_of_le hMpos
      have hs := hstep ω
      rw [hA₀eq] at hs
      dsimp only [M, μ]
      nlinarith
    have hsum_lin : ∑ ω ∈ S, prob ω * (A₁ ω - μ1) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have h1 : ∑ ω ∈ S, prob ω * A₁ ω = W * μ1 := by
        rw [hμ1_eq, mul_div_cancel₀ _ hWpos.ne']
      rw [h1]; ring
    have hsum_sq : ∑ ω ∈ S, prob ω * (A₁ ω - μ1) ^ 2 = W * finCondVar prob F A₁ ω₀ := by
      rw [hV_eq, mul_div_cancel₀ _ hWpos.ne']
    have hsum_le : ∑ ω ∈ S, prob ω * Real.exp (t * (A₁ ω - A₀ ω)) ≤
        W * (Real.exp (t * μ) + Real.exp (t * μ) * phiM * t ^ 2 * finCondVar prob F A₁ ω₀) := by
      calc ∑ ω ∈ S, prob ω * Real.exp (t * (A₁ ω - A₀ ω))
          ≤ ∑ ω ∈ S, prob ω * (Real.exp (t * μ) *
              (1 + t * (A₁ ω - μ1) + phiM * (t * (A₁ ω - μ1)) ^ 2)) :=
            Finset.sum_le_sum (fun ω hω => mul_le_mul_of_nonneg_left (hpt ω hω) (hprob.1 ω))
        _ = Real.exp (t * μ) *
            ((∑ ω ∈ S, prob ω) + t * (∑ ω ∈ S, prob ω * (A₁ ω - μ1)) +
              phiM * t ^ 2 * (∑ ω ∈ S, prob ω * (A₁ ω - μ1) ^ 2)) := by
            simp_rw [Finset.mul_sum]
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ω _; ring
        _ = W * (Real.exp (t * μ) + Real.exp (t * μ) * phiM * t ^ 2 * finCondVar prob F A₁ ω₀) := by
            rw [hsum_lin, hsum_sq]; dsimp only [W]; ring
    have hVnn : 0 ≤ finCondVar prob F A₁ ω₀ := finCondVar_nonneg hprob F A₁ ω₀
    have hexp_mu : Real.exp (t * μ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hbound1 : Real.exp (t * μ) + Real.exp (t * μ) * phiM * t ^ 2 * finCondVar prob F A₁ ω₀ ≤
        1 + phiTB * t ^ 2 * finCondVar prob F A₁ ω₀ := by
      have hterm : Real.exp (t * μ) * phiM * (t ^ 2 * finCondVar prob F A₁ ω₀) ≤
          phiTB * (t ^ 2 * finCondVar prob F A₁ ω₀) :=
        mul_le_mul_of_nonneg_right hphi_shift (mul_nonneg (sq_nonneg t) hVnn)
      linarith
    have hbound2 : 1 + phiTB * t ^ 2 * finCondVar prob F A₁ ω₀ ≤
        Real.exp (phiTB * t ^ 2 * finCondVar prob F A₁ ω₀) := by
      linarith [Real.add_one_le_exp (phiTB * t ^ 2 * finCondVar prob F A₁ ω₀)]
    exact hsum_le.trans (mul_le_mul_of_nonneg_left (hbound1.trans hbound2) hWnn)

theorem prove_claim_29 : claim_29 := by
  intro Ω _ _ prob hprob F A hF hsuper a b v ha hb hv hstep
  let E : Ω → Prop := fun ω =>
    ∃ j : ℕ, A 0 ω + a ≤ A j ω ∧
      (∑ i ∈ Finset.range j, finCondVar prob (F i) (A (i + 1)) ω) ≤ v
  letI := Classical.decPred E
  change finProb prob E ≤ Real.exp (-(a ^ 2 / (2 * (v + a * b))))
  have hprob_le1 : finProb prob E ≤ 1 := by
    unfold finProb
    calc ∑ ω : Ω, (if E ω then prob ω else 0)
        ≤ ∑ ω : Ω, prob ω := Finset.sum_le_sum (fun ω _ => by split_ifs <;> linarith [hprob.1 ω])
      _ = 1 := hprob.2
  -- Edge case a = 0
  by_cases ha0 : a = 0
  · subst ha0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      Real.exp_zero]
    exact hprob_le1
  have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  -- Edge case b = 0: A is nonincreasing, so E = empty!
  by_cases hb0 : b = 0
  · subst hb0
    have hzero : finProb prob E = 0 := by
      unfold finProb
      apply Finset.sum_eq_zero
      intro ω _
      rw [if_neg]
      have hAj_le : ∀ k, A k ω ≤ A 0 ω := by
        intro k
        induction k with
        | zero => exact le_rfl
        | succ k ih => linarith [hstep k ω]
      rintro ⟨j, hj, _⟩
      linarith [hAj_le j]
    rw [hzero]
    exact (Real.exp_pos _).le
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  -- Edge case v = 0: every ω ∈ E has prob ω = 0
  by_cases hv0 : v = 0
  · subst hv0
    have hzero : finProb prob E = 0 := by
      unfold finProb
      apply Finset.sum_eq_zero
      intro ω _
      split_ifs with hE
      · by_contra hpne
        have hppos : 0 < prob ω := lt_of_le_of_ne (hprob.1 ω) (Ne.symm hpne)
        obtain ⟨j, hjA, hjV⟩ := hE
        have hV0 : ∀ i < j, finCondVar prob (F i) (A (i + 1)) ω = 0 := by
          intro i hi
          have hle : finCondVar prob (F i) (A (i + 1)) ω ≤
              ∑ k ∈ Finset.range j, finCondVar prob (F k) (A (k + 1)) ω :=
            Finset.single_le_sum (fun k _ => finCondVar_nonneg hprob (F k) (A (k + 1)) ω)
              (Finset.mem_range.mpr hi)
          exact le_antisymm (hle.trans hjV) (finCondVar_nonneg hprob (F i) (A (i + 1)) ω)
        have hdec : ∀ k ≤ j, A k ω ≤ A 0 ω := by
          intro k
          induction k with
          | zero => intro _; exact le_rfl
          | succ k ih =>
            intro hk
            have hklt : k < j := by omega
            have hVk0 : finCondVar prob (F k) (A (k + 1)) ω = 0 := hV0 k hklt
            set S := finAtom (F k) ω
            have hωS : ω ∈ S := mem_finAtom_self (F k) ω
            have hWpos : 0 < ∑ ω' ∈ S, prob ω' :=
              lt_of_lt_of_le hppos (Finset.single_le_sum (fun x _ => hprob.1 x) hωS)
            have hsum0 : ∑ ω' ∈ S, prob ω' * (A (k + 1) ω' - finCondExp prob (F k) (A (k + 1)) ω') ^ 2 = 0 := by
              unfold finCondVar at hVk0
              rw [finCondExp_def_pos prob (F k) _ ω hWpos.ne'] at hVk0
              exact (div_eq_zero_iff.mp hVk0).resolve_right hWpos.ne'
            have hterm0 : prob ω * (A (k + 1) ω - finCondExp prob (F k) (A (k + 1)) ω) ^ 2 = 0 := by
              have hle : prob ω * (A (k + 1) ω - finCondExp prob (F k) (A (k + 1)) ω) ^ 2 ≤
                  ∑ ω' ∈ S, prob ω' * (A (k + 1) ω' - finCondExp prob (F k) (A (k + 1)) ω') ^ 2 :=
                Finset.single_le_sum
                  (f := fun x => prob x * (A (k + 1) x - finCondExp prob (F k) (A (k + 1)) x) ^ 2)
                  (fun x _ => mul_nonneg (hprob.1 x) (sq_nonneg _)) hωS
              exact le_antisymm (hle.trans hsum0.le) (mul_nonneg (hprob.1 ω) (sq_nonneg _))
            have hsq0 : (A (k + 1) ω - finCondExp prob (F k) (A (k + 1)) ω) ^ 2 = 0 :=
              (mul_eq_zero.mp hterm0).resolve_left hppos.ne'
            have hEqExp : A (k + 1) ω = finCondExp prob (F k) (A (k + 1)) ω :=
              sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
            have hleAk : A (k + 1) ω ≤ A k ω := hEqExp ▸ hsuper.2 k ω hWpos
            exact hleAk.trans (ih (by omega))
        linarith [hdec j le_rfl]
      · rfl
    rw [hzero]
    exact (Real.exp_pos _).le
  have hvpos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
  -- Main case: a > 0, b > 0, v > 0
  let N : ℕ := Finset.univ.sup (fun ω : Ω => if h : E ω then Nat.find h else 0)
  let t : ℝ := a / (v + a * b)
  have htpos : 0 < t := div_pos hapos (by positivity)
  let x : ℝ := t * b
  have hx0 : 0 < x := mul_pos htpos hbpos
  have hx1 : x < 1 := by
    dsimp only [x, t]
    rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
    linarith
  let phiTB : ℝ := (Real.exp x - 1 - x) / x ^ 2
  let Vsum : ℕ → Ω → ℝ := fun j ω => ∑ i ∈ Finset.range j, finCondVar prob (F i) (A (i + 1)) ω
  let Z : ℕ → Ω → ℝ := fun j ω => Real.exp (t * (A j ω - A 0 ω) - phiTB * t ^ 2 * Vsum j ω)
  let stop : ℕ → Ω → Prop := fun k ω => ∃ j ≤ k, A 0 ω + a ≤ A j ω ∧ Vsum j ω ≤ v
  letI : ∀ k, DecidablePred (stop k) := fun k => Classical.decPred (stop k)
  let W : ℕ → Ω → ℝ := Nat.rec (fun _ => 1) (fun k Wk ω => if stop k ω then Wk ω else Z (k + 1) ω)
  have hstop_atom : ∀ k ω ω', ω' ∈ finAtom (F k) ω → (stop k ω' ↔ stop k ω) := by
    intro k ω ω' hmem
    constructor <;>
    · rintro ⟨j, hjk, hjA, hjV⟩
      refine ⟨j, hjk, ?_, ?_⟩
      · have h0 := finMeasurable_eq_on_atom (hsuper.1 0) (finAtom_mono (finFiltration_mono hF (Nat.zero_le k)) ω hmem)
        have hj := finMeasurable_eq_on_atom (hsuper.1 j) (finAtom_mono (finFiltration_mono hF hjk) ω hmem)
        linarith
      · have hVeq : Vsum j ω' = Vsum j ω := by
          apply Finset.sum_congr rfl
          intro i hi
          have hik : i ≤ k := le_trans (Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) hjk).le le_rfl
          exact finCondVar_eq_on_atom prob (F i) (A (i + 1))
            (finAtom_mono (finFiltration_mono hF hik) ω hmem)
        linarith
  have hZ_atom : ∀ k ω ω', ω' ∈ finAtom (F k) ω → Z k ω' = Z k ω := by
    intro k ω ω' hmem
    dsimp only [Z]
    have h0 := finMeasurable_eq_on_atom (hsuper.1 0) (finAtom_mono (finFiltration_mono hF (Nat.zero_le k)) ω hmem)
    have hk := finMeasurable_eq_on_atom (hsuper.1 k) hmem
    have hVeq : Vsum k ω' = Vsum k ω := by
      apply Finset.sum_congr rfl
      intro i hi
      have hik : i ≤ k := (Finset.mem_range.mp hi).le
      exact finCondVar_eq_on_atom prob (F i) (A (i + 1))
        (finAtom_mono (finFiltration_mono hF hik) ω hmem)
    rw [h0, hk, hVeq]
  have hW_eq_Z_of_not_stop : ∀ k ω, ¬ stop k ω → W k ω = Z k ω := by
    intro k
    induction k with
    | zero =>
      intro ω _
      simp [W, Z, Vsum]
    | succ k _ =>
      intro ω hns
      have hns' : ¬ stop k ω := fun ⟨j, hjk, h1, h2⟩ => hns ⟨j, Nat.le_succ_of_le hjk, h1, h2⟩
      change (if stop k ω then W k ω else Z (k + 1) ω) = Z (k + 1) ω
      rw [if_neg hns']
  have hW_nonneg : ∀ k ω, 0 ≤ W k ω := by
    intro k
    induction k with
    | zero => intro ω; norm_num [W]
    | succ k ih =>
      intro ω
      change 0 ≤ if stop k ω then W k ω else Z (k + 1) ω
      split_ifs
      · exact ih ω
      · exact (Real.exp_pos _).le
  have hW_super : ∀ k, finExp prob (W (k + 1)) ≤ finExp prob (W k) := by
    intro k
    unfold finExp
    rw [sum_over_atoms (F k), sum_over_atoms (F k)]
    apply Finset.sum_le_sum
    intro S hS
    obtain ⟨ω₀, _, rfl⟩ := Finset.mem_image.mp hS
    by_cases hst : stop k ω₀
    · apply le_of_eq
      apply Finset.sum_congr rfl
      intro ω hω
      have hstω : stop k ω := (hstop_atom k ω₀ ω hω).mpr hst
      change prob ω * (if stop k ω then W k ω else Z (k + 1) ω) = prob ω * W k ω
      rw [if_pos hstω]
    · have hLHS : ∑ ω ∈ finAtom (F k) ω₀, prob ω * W (k + 1) ω =
          Z k ω₀ * Real.exp (-(phiTB * t ^ 2 * finCondVar prob (F k) (A (k + 1)) ω₀)) *
            ∑ ω ∈ finAtom (F k) ω₀, prob ω * Real.exp (t * (A (k + 1) ω - A k ω)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ω hω
        have hnstω : ¬ stop k ω := fun h => hst ((hstop_atom k ω₀ ω hω).mp h)
        change prob ω * (if stop k ω then W k ω else Z (k + 1) ω) = _
        rw [if_neg hnstω]
        have hZk : Z k ω = Z k ω₀ := hZ_atom k ω₀ ω hω
        have hVk : finCondVar prob (F k) (A (k + 1)) ω = finCondVar prob (F k) (A (k + 1)) ω₀ :=
          finCondVar_eq_on_atom prob (F k) (A (k + 1)) hω
        have hZstep : Z (k + 1) ω = Z k ω *
            Real.exp (-(phiTB * t ^ 2 * finCondVar prob (F k) (A (k + 1)) ω)) *
            Real.exp (t * (A (k + 1) ω - A k ω)) := by
          dsimp only [Z, Vsum]
          rw [Finset.sum_range_succ, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
        rw [hZstep, hZk, hVk]
        ring
      have hRHS : ∑ ω ∈ finAtom (F k) ω₀, prob ω * W k ω =
          (∑ ω ∈ finAtom (F k) ω₀, prob ω) * Z k ω₀ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro ω hω
        have hnstω : ¬ stop k ω := fun h => hst ((hstop_atom k ω₀ ω hω).mp h)
        rw [hW_eq_Z_of_not_stop k ω hnstω, hZ_atom k ω₀ ω hω]
      rw [hLHS, hRHS]
      have hmgf := freedman_step_mgf hprob (hsuper.1 k) hbpos htpos (hstep k) (hsuper.2 k) ω₀
      have hfac_nn : 0 ≤ Z k ω₀ * Real.exp (-(phiTB * t ^ 2 * finCondVar prob (F k) (A (k + 1)) ω₀)) :=
        mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      calc Z k ω₀ * Real.exp (-(phiTB * t ^ 2 * finCondVar prob (F k) (A (k + 1)) ω₀)) *
            ∑ ω ∈ finAtom (F k) ω₀, prob ω * Real.exp (t * (A (k + 1) ω - A k ω))
          ≤ Z k ω₀ * Real.exp (-(phiTB * t ^ 2 * finCondVar prob (F k) (A (k + 1)) ω₀)) *
            ((∑ ω ∈ finAtom (F k) ω₀, prob ω) *
              Real.exp (phiTB * t ^ 2 * finCondVar prob (F k) (A (k + 1)) ω₀)) :=
            mul_le_mul_of_nonneg_left hmgf hfac_nn
        _ = (∑ ω ∈ finAtom (F k) ω₀, prob ω) * Z k ω₀ := by
            have hcan : Real.exp (-(phiTB * t ^ 2 * finCondVar prob (F k) (A (k + 1)) ω₀)) *
                Real.exp (phiTB * t ^ 2 * finCondVar prob (F k) (A (k + 1)) ω₀) = 1 := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
            calc Z k ω₀ * Real.exp (-(phiTB * t ^ 2 * finCondVar prob (F k) (A (k + 1)) ω₀)) *
                  ((∑ ω ∈ finAtom (F k) ω₀, prob ω) *
                    Real.exp (phiTB * t ^ 2 * finCondVar prob (F k) (A (k + 1)) ω₀))
                = (∑ ω ∈ finAtom (F k) ω₀, prob ω) * Z k ω₀ *
                  (Real.exp (-(phiTB * t ^ 2 * finCondVar prob (F k) (A (k + 1)) ω₀)) *
                    Real.exp (phiTB * t ^ 2 * finCondVar prob (F k) (A (k + 1)) ω₀)) := by ring
              _ = (∑ ω ∈ finAtom (F k) ω₀, prob ω) * Z k ω₀ := by rw [hcan, mul_one]
  have hWN_le1 : finExp prob (W N) ≤ 1 := by
    have hle : ∀ k, finExp prob (W k) ≤ finExp prob (W 0) := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (hW_super k).trans ih
    have hW0 : finExp prob (W 0) = 1 := by
      unfold finExp; simp [W, hprob.2]
    linarith [hle N]
  -- Lower bound W N ω on E
  have hWN_lb : ∀ ω, E ω → Real.exp (t * a - phiTB * t ^ 2 * v) ≤ W N ω := by
    intro ω hE
    let j₀ := Nat.find hE
    have hj₀_spec : A 0 ω + a ≤ A j₀ ω ∧ Vsum j₀ ω ≤ v := Nat.find_spec hE
    have hj₀_leN : j₀ ≤ N := by
      have h1 : (if h : E ω then Nat.find h else 0) ≤ N :=
        Finset.le_sup (f := fun ω : Ω => if h : E ω then Nat.find h else 0) (Finset.mem_univ ω)
      simpa [hE, j₀] using h1
    have hW_eq_Zj₀ : W N ω = Z j₀ ω := by
      have hconst : ∀ k, j₀ ≤ k → W k ω = W j₀ ω := by
        intro k hk
        induction hk with
        | refl => rfl
        | @step m hjm ih =>
          have hst_m : stop m ω := ⟨j₀, hjm, hj₀_spec.1, hj₀_spec.2⟩
          change (if stop m ω then W m ω else Z (m + 1) ω) = W j₀ ω
          rw [if_pos hst_m, ih]
      rw [hconst N hj₀_leN]
      cases hj0 : j₀ with
      | zero =>
        simp [W, Z, Vsum]
      | succ m =>
        have hnst_m : ¬ stop m ω := by
          rintro ⟨j, hjm, h1, h2⟩
          have hlt : j < j₀ := by omega
          exact Nat.find_min hE hlt ⟨h1, h2⟩
        change (if stop m ω then W m ω else Z (m + 1) ω) = Z (m + 1) ω
        rw [if_neg hnst_m]
    rw [hW_eq_Zj₀]
    dsimp only [Z]
    apply Real.exp_le_exp.mpr
    have hphi_nn : 0 ≤ phiTB := by
      dsimp only [phiTB]
      have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      exact div_nonneg (by linarith) (sq_nonneg x)
    have h1 : t * a ≤ t * (A j₀ ω - A 0 ω) := by nlinarith [hj₀_spec.1]
    have h2 : phiTB * t ^ 2 * Vsum j₀ ω ≤ phiTB * t ^ 2 * v :=
      mul_le_mul_of_nonneg_left hj₀_spec.2 (mul_nonneg hphi_nn (sq_nonneg t))
    linarith
  -- Markov's inequality
  have hmarkov : Real.exp (t * a - phiTB * t ^ 2 * v) * finProb prob E ≤ 1 := by
    calc Real.exp (t * a - phiTB * t ^ 2 * v) * finProb prob E
        = ∑ ω : Ω, if E ω then prob ω * Real.exp (t * a - phiTB * t ^ 2 * v) else 0 := by
          unfold finProb
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ω _
          split_ifs <;> ring
      _ ≤ ∑ ω : Ω, prob ω * W N ω := by
          apply Finset.sum_le_sum
          intro ω _
          split_ifs with hE
          · exact mul_le_mul_of_nonneg_left (hWN_lb ω hE) (hprob.1 ω)
          · exact mul_nonneg (hprob.1 ω) (hW_nonneg N ω)
      _ = finExp prob (W N) := rfl
      _ ≤ 1 := hWN_le1
  have hP_le : finProb prob E ≤ Real.exp (-(t * a - phiTB * t ^ 2 * v)) := by
    have hmul := mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos (-(t * a - phiTB * t ^ 2 * v))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one] at hmul
    exact hmul
  -- Optimize exponent using freedman_phi_bound
  refine hP_le.trans (Real.exp_le_exp.mpr ?_)
  have hfb := freedman_phi_bound hx0 hx1
  have h1mx : 1 - x = v / (v + a * b) := by
    dsimp only [x, t]
    have hden : v + a * b ≠ 0 := by positivity
    field_simp [hden]; ring
  have hphi_v : phiTB * t ^ 2 * v ≤ a ^ 2 / (2 * (v + a * b)) := by
    have hden : v + a * b ≠ 0 := by positivity
    have hEq : phiTB * t ^ 2 * v = (a ^ 2 / (v + a * b)) * (phiTB * (1 - x)) := by
      rw [h1mx]
      dsimp only [t]
      field_simp [hden]
    rw [hEq]
    have hposA : 0 ≤ a ^ 2 / (v + a * b) := by positivity
    calc (a ^ 2 / (v + a * b)) * (phiTB * (1 - x))
        ≤ (a ^ 2 / (v + a * b)) * (1 / 2) := mul_le_mul_of_nonneg_left hfb hposA
      _ = a ^ 2 / (2 * (v + a * b)) := by field_simp [hden]
  have hta : t * a = a ^ 2 / (v + a * b) := by dsimp only [t]; ring
  have hhalf : a ^ 2 / (v + a * b) = 2 * (a ^ 2 / (2 * (v + a * b))) := by
    have hden : v + a * b ≠ 0 := by positivity
    field_simp [hden]
  linarith

def IsDominated {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (prob : Ω → ℝ) (F : ℕ → Finset (Finset Ω)) (n : ℕ)
    (Y : Ω → ℝ) (C μ : ℝ) : Prop :=
  ∃ (Yi : Fin n → Ω → ℝ) (μi : Fin n → ℝ),
    (∀ ω, Y ω = ∑ i : Fin n, Yi i ω) ∧
    (∀ i : Fin n, IsFinMeasurable (F (i.1 + 1)) (Yi i)) ∧
    (∀ i : Fin n, ∀ ω, |Yi i ω| ≤ C) ∧
    (∀ i : Fin n, ∀ ω, finCondExp prob (F i.1) (fun ω' => |Yi i ω'|) ω < μi i) ∧
    (∑ i : Fin n, μi i) < μ

/-- Lemma 2.4 (concentration for (C, mu)-dominated random variables). -/
def claim_30 : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (prob : Ω → ℝ),
    IsFinProbDist prob →
    ∀ (F : ℕ → Finset (Finset Ω)) (n : ℕ) (Y : Ω → ℝ) (C μ c : ℝ),
      IsFinFiltration F →
      0 ≤ C → 0 ≤ c →
      IsDominated prob F n Y C μ →
      let E : Ω → Prop := fun ω => (1 + c) * μ < |Y ω|
      letI := Classical.decPred E
      finProb prob E < 2 * Real.exp (-(μ * c ^ 2 / (2 * (1 + 2 * c) * C)))

theorem prove_claim_30 : claim_30 := by
  intro Ω _ _ prob hprob F n Y C μ c hF hC0 hc0 hdom
  obtain ⟨Yi, μi, hYsum, hYmeas, hYbdd, hYcond, hμsum⟩ := hdom
  let E : Ω → Prop := fun ω => (1 + c) * μ < |Y ω|
  letI := Classical.decPred E
  change finProb prob E < 2 * Real.exp (-(μ * c ^ 2 / (2 * (1 + 2 * c) * C)))
  -- Deduce 0 < μ (using Nonempty Ω from ∑ prob = 1)
  have hΩne : Nonempty Ω := by
    by_contra hne
    have h0 : ∑ ω : Ω, prob ω = 0 := Finset.sum_eq_zero (fun ω _ => (hne ⟨ω⟩).elim)
    linarith [hprob.2]
  obtain ⟨ω_any⟩ := hΩne
  have hμi_pos : ∀ i : Fin n, 0 < μi i := by
    intro i
    have hnn : 0 ≤ finCondExp prob (F i.1) (fun ω' => |Yi i ω'|) ω_any := by
      unfold finCondExp
      dsimp only
      split_ifs
      · exact le_rfl
      · exact div_nonneg
          (Finset.sum_nonneg (fun ω' _ => mul_nonneg (hprob.1 ω') (abs_nonneg _)))
          (Finset.sum_nonneg (fun ω' _ => hprob.1 ω'))
    exact lt_of_le_of_lt hnn (hYcond i ω_any)
  have hμpos : 0 < μ := lt_of_le_of_lt (Finset.sum_nonneg (fun i _ => (hμi_pos i).le)) hμsum
  -- Edge cases: C = 0 or c = 0
  by_cases hCzero : C = 0
  · subst hCzero
    have hY0 : ∀ ω, Y ω = 0 := by
      intro ω
      rw [hYsum ω]
      apply Finset.sum_eq_zero
      intro i _
      exact abs_nonpos_iff.mp (hYbdd i ω)
    have hE0 : finProb prob E = 0 := by
      unfold finProb
      apply Finset.sum_eq_zero
      intro ω _
      rw [if_neg]
      dsimp only [E]
      rw [hY0 ω, abs_zero]
      push_neg; positivity
    rw [hE0]
    exact mul_pos (by norm_num) (Real.exp_pos _)
  have hCpos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hCzero)
  by_cases hczero : c = 0
  · subst hczero
    have hle1 : finProb prob E ≤ 1 := by
      unfold finProb
      calc ∑ ω : Ω, (if E ω then prob ω else 0)
          ≤ ∑ ω : Ω, prob ω := Finset.sum_le_sum (fun ω _ => by split_ifs <;> linarith [hprob.1 ω])
        _ = 1 := hprob.2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      neg_zero, Real.exp_zero, mul_one]
    linarith
  have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hczero)
  -- Helper: apply Lemma 2.2 to signed sum s * Yi - μi
  have hone_side : ∀ (s : ℝ), |s| = 1 →
      let Es : Ω → Prop := fun ω => (1 + c) * μ < s * Y ω
      letI := Classical.decPred Es
      finProb prob Es < Real.exp (-(μ * c ^ 2 / (2 * (1 + 2 * c) * C))) := by
    intro s hs
    let Es : Ω → Prop := fun ω => (1 + c) * μ < s * Y ω
    letI := Classical.decPred Es
    let A : ℕ → Ω → ℝ := fun k ω =>
      ∑ i : Fin n, if i.1 < k then (s * Yi i ω - μi i) else 0
    have hA0 : ∀ ω, A 0 ω = 0 := by intro ω; simp [A]
    have hAn : ∀ ω, A n ω = s * Y ω - ∑ i : Fin n, μi i := by
      intro ω
      dsimp only [A]
      rw [hYsum ω, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _; rw [if_pos i.2]
    have hAstep_eq : ∀ k ω, A (k + 1) ω - A k ω =
        if hk : k < n then s * Yi ⟨k, hk⟩ ω - μi ⟨k, hk⟩ else 0 := by
      intro k ω
      dsimp only [A]
      rw [← Finset.sum_sub_distrib]
      by_cases hk : k < n
      · rw [dif_pos hk]
        rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
        · simp
        · intro i _ hne
          have hval : i.1 ≠ k := fun h => hne (Fin.ext h)
          have hiff : i.1 < k + 1 ↔ i.1 < k := by omega
          simp [hiff]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg hk]
        apply Finset.sum_eq_zero
        intro i _
        have hlt1 : i.1 < k := by omega
        have hlt2 : i.1 < k + 1 := by omega
        simp [hlt1, hlt2]
    have hAmeas : ∀ k, IsFinMeasurable (F k) (A k) := by
      intro k
      -- Any function constant on finAtom (F k) is measurable!
      have hconst : ∀ ω ω', ω' ∈ finAtom (F k) ω → A k ω' = A k ω := by
        intro ω ω' hmem
        apply Finset.sum_congr rfl
        intro i _
        split_ifs with hik
        · have hik1 : i.1 + 1 ≤ k := hik
          have hYeq := finMeasurable_eq_on_atom (hYmeas i)
            (finAtom_mono (finFiltration_mono hF hik1) ω hmem)
          rw [hYeq]
        · rfl
      intro t
      letI := Classical.decPred (fun ω : Ω => A k ω < t)
      let S := Finset.univ.filter (fun ω : Ω => A k ω < t)
      -- Each finAtom (F k) ω is in F k because F k is a finite algebra!
      have hatom_mem : ∀ ω : Ω, finAtom (F k) ω ∈ F k := by
        intro ω
        have halg := hF.1 k
        have hrec : ∀ (G : Finset (Finset Ω)), G ⊆ F k →
            (Finset.univ.filter (fun ω' => ∀ T ∈ G, ω ∈ T ↔ ω' ∈ T)) ∈ F k := by
          intro G
          induction G using Finset.induction_on with
          | empty =>
            intro _; simpa using halg.1
          | @insert T G' hTG' ih =>
            intro hsub
            have hT : T ∈ F k := hsub (Finset.mem_insert_self T G')
            have hG' : G' ⊆ F k := (Finset.subset_insert T G').trans hsub
            have hprev := ih hG'
            have hfilt : Finset.univ.filter (fun ω' => ∀ U ∈ insert T G', ω ∈ U ↔ ω' ∈ U) =
                (if ω ∈ T then T else Tᶜ) ∩
                Finset.univ.filter (fun ω' => ∀ U ∈ G', ω ∈ U ↔ ω' ∈ U) := by
              ext ω'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_inter, Finset.mem_compl]
              by_cases hωT : ω ∈ T
              · simp [hωT]
              · simp [hωT]
            rw [hfilt]
            split_ifs
            · exact halg.2.2 T hT _ hprev
            · exact halg.2.2 Tᶜ (halg.2.1 T hT) _ hprev
        exact hrec (F k) (Finset.Subset.refl _)
      have hunion_mem : ∀ (G : Finset (Finset Ω)), G ⊆ F k → G.biUnion id ∈ F k := by
        intro G
        induction G using Finset.induction_on with
        | empty =>
          intro _
          have halg := hF.1 k
          have : (∅ : Finset Ω) = (Finset.univ : Finset Ω)ᶜ := by simp
          rw [Finset.biUnion_empty, this]
          exact halg.2.1 _ halg.1
        | @insert T G' hTG' ih =>
          intro hsub
          have halg := hF.1 k
          have hT : T ∈ F k := hsub (Finset.mem_insert_self T G')
          have hU : G'.biUnion id ∈ F k := ih ((Finset.subset_insert T G').trans hsub)
          rw [Finset.biUnion_insert, id_eq]
          have hdem : T ∪ G'.biUnion id = (Tᶜ ∩ (G'.biUnion id)ᶜ)ᶜ := by ext x; simp
          rw [hdem]
          exact halg.2.1 _ (halg.2.2 _ (halg.2.1 _ hT) _ (halg.2.1 _ hU))
      have hSeq : S = (S.image (finAtom (F k))).biUnion id := by
        ext ω
        simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
        constructor
        · intro hωS; exact ⟨finAtom (F k) ω, ⟨ω, hωS, rfl⟩, mem_finAtom_self _ _⟩
        · rintro ⟨_, ⟨ω₀, hω₀S, rfl⟩, hmem⟩
          rw [Finset.mem_filter] at hω₀S ⊢
          exact ⟨Finset.mem_univ _, (hconst ω₀ ω hmem).symm ▸ hω₀S.2⟩
      change S ∈ F k
      rw [hSeq]
      exact hunion_mem _ (fun U hU => by obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hU; exact hatom_mem ω)
    have hAsuper : IsFinSupermartingale prob F A := by
      refine ⟨hAmeas, ?_⟩
      intro k ω hWpos
      set S := finAtom (F k) ω
      set W := ∑ ω' ∈ S, prob ω'
      have hW0 : W ≠ 0 := hWpos.ne'
      unfold finCondExp
      rw [if_neg hW0]
      have hAk_const : ∀ ω' ∈ S, A k ω' = A k ω := fun ω' hω' => finMeasurable_eq_on_atom (hAmeas k) hω'
      rw [div_le_iff₀ hWpos]
      have hsplit : ∑ ω' ∈ S, prob ω' * A (k + 1) ω' =
          A k ω * W + ∑ ω' ∈ S, prob ω' * (A (k + 1) ω' - A k ω') := by
        have : ∑ ω' ∈ S, prob ω' * A (k + 1) ω' =
            ∑ ω' ∈ S, (prob ω' * A k ω + prob ω' * (A (k + 1) ω' - A k ω')) := by
          apply Finset.sum_congr rfl; intro ω' hω'; rw [hAk_const ω' hω']; ring
        rw [this, Finset.sum_add_distrib, ← Finset.sum_mul]
        dsimp only [W]; ring
      rw [hsplit]
      have hstep_le : ∑ ω' ∈ S, prob ω' * (A (k + 1) ω' - A k ω') ≤ 0 := by
        by_cases hk : k < n
        · have h1 := hYcond ⟨k, hk⟩ ω
          unfold finCondExp at h1
          rw [if_neg hW0, div_lt_iff₀ hWpos] at h1
          have hle : ∑ ω' ∈ S, prob ω' * (s * Yi ⟨k, hk⟩ ω' - μi ⟨k, hk⟩) ≤
              ∑ ω' ∈ S, prob ω' * |Yi ⟨k, hk⟩ ω'| - μi ⟨k, hk⟩ * W := by
            have hsub : ∑ ω' ∈ S, prob ω' * (s * Yi ⟨k, hk⟩ ω' - μi ⟨k, hk⟩) =
                (∑ ω' ∈ S, prob ω' * (s * Yi ⟨k, hk⟩ ω')) - μi ⟨k, hk⟩ * W := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; dsimp only [W]; ring
            rw [hsub]
            have hle1 : ∑ ω' ∈ S, prob ω' * (s * Yi ⟨k, hk⟩ ω') ≤
                ∑ ω' ∈ S, prob ω' * |Yi ⟨k, hk⟩ ω'| := by
              apply Finset.sum_le_sum
              intro ω' _
              apply mul_le_mul_of_nonneg_left _ (hprob.1 ω')
              calc s * Yi ⟨k, hk⟩ ω' ≤ |s * Yi ⟨k, hk⟩ ω'| := le_abs_self _
                _ = |s| * |Yi ⟨k, hk⟩ ω'| := abs_mul _ _
                _ = |Yi ⟨k, hk⟩ ω'| := by rw [hs, one_mul]
            linarith
          calc ∑ ω' ∈ S, prob ω' * (A (k + 1) ω' - A k ω')
              = ∑ ω' ∈ S, prob ω' * (s * Yi ⟨k, hk⟩ ω' - μi ⟨k, hk⟩) := by
                apply Finset.sum_congr rfl; intro ω' _; rw [hAstep_eq k ω', dif_pos hk]
            _ ≤ 0 := by linarith
        · have h0 : ∑ ω' ∈ S, prob ω' * (A (k + 1) ω' - A k ω') = 0 := by
            apply Finset.sum_eq_zero; intro ω' _; rw [hAstep_eq k ω', dif_neg hk, mul_zero]
          exact h0.le
      linarith
    have hAstep_bdd : ∀ k ω, A (k + 1) ω - A k ω ≤ 2 * C := by
      intro k ω
      rw [hAstep_eq k ω]
      split_ifs with hk
      · have h1 : s * Yi ⟨k, hk⟩ ω ≤ C := by
          calc s * Yi ⟨k, hk⟩ ω ≤ |s * Yi ⟨k, hk⟩ ω| := le_abs_self _
            _ = |s| * |Yi ⟨k, hk⟩ ω| := abs_mul _ _
            _ = |Yi ⟨k, hk⟩ ω| := by rw [hs, one_mul]
            _ ≤ C := hYbdd ⟨k, hk⟩ ω
        have h2 : 0 < μi ⟨k, hk⟩ := hμi_pos ⟨k, hk⟩
        linarith
      · linarith
    have hV_le : ∀ ω, ∑ i ∈ Finset.range n, finCondVar prob (F i) (A (i + 1)) ω ≤ C * ∑ i : Fin n, μi i := by
      intro ω
      have hsum_fin : ∑ i ∈ Finset.range n, finCondVar prob (F i) (A (i + 1)) ω =
          ∑ i : Fin n, finCondVar prob (F i.1) (A (i.1 + 1)) ω :=
        (Fin.sum_univ_eq_sum_range (fun k => finCondVar prob (F k) (A (k + 1)) ω) n).symm
      rw [hsum_fin, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      set S := finAtom (F i.1) ω
      set W := ∑ ω' ∈ S, prob ω'
      unfold finCondVar
      conv_lhs => unfold finCondExp
      dsimp only
      split_ifs with hW0
      · exact mul_nonneg hC0 (hμi_pos i).le
      · have hWpos : 0 < W := lt_of_le_of_ne (Finset.sum_nonneg (fun x _ => hprob.1 x)) (Ne.symm hW0)
        rw [div_le_iff₀ hWpos]
        -- Var(A_{i+1} | F_i) = Var(s*Yi | F_i) ≤ E[(s*Yi)^2 | F_i] = E[Yi^2 | F_i] ≤ C * E[|Yi| | F_i] ≤ C * μi
        have hvar_le : ∑ ω' ∈ S, prob ω' * (A (i.1 + 1) ω' -
            (if W = 0 then 0 else (∑ ω'' ∈ S, prob ω'' * A (i.1 + 1) ω'') / W)) ^ 2 ≤
            ∑ ω' ∈ S, prob ω' * (s * Yi i ω') ^ 2 := by
          set c0 : ℝ := A i.1 ω - μi i
          have hdiff : ∀ ω' ∈ S, A (i.1 + 1) ω' - c0 = s * Yi i ω' := by
            intro ω' hω'
            have hAeq := finMeasurable_eq_on_atom (hAmeas i.1) hω'
            have hs_eq := hAstep_eq i.1 ω'
            rw [dif_pos i.2] at hs_eq
            have hi_eq : (⟨i.1, i.2⟩ : Fin n) = i := Fin.ext rfl
            rw [hi_eq] at hs_eq
            dsimp only [c0]
            linarith
          set m : ℝ := (∑ ω'' ∈ S, prob ω'' * A (i.1 + 1) ω'') / W
          rw [if_neg hW0]
          have hident : ∑ ω' ∈ S, prob ω' * (A (i.1 + 1) ω' - c0) ^ 2 =
              (∑ ω' ∈ S, prob ω' * (A (i.1 + 1) ω' - m) ^ 2) + W * (m - c0) ^ 2 := by
            have hsum_m : ∑ ω' ∈ S, prob ω' * (A (i.1 + 1) ω' - m) = 0 := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
              have : ∑ ω' ∈ S, prob ω' * A (i.1 + 1) ω' = W * m := by
                dsimp only [m]; rw [mul_div_cancel₀ _ hWpos.ne']
              rw [this]; dsimp only [W]; ring
            have hexp : ∑ ω' ∈ S, prob ω' * (A (i.1 + 1) ω' - c0) ^ 2 =
                (∑ ω' ∈ S, prob ω' * (A (i.1 + 1) ω' - m) ^ 2) +
                2 * (m - c0) * (∑ ω' ∈ S, prob ω' * (A (i.1 + 1) ω' - m)) +
                (m - c0) ^ 2 * (∑ ω' ∈ S, prob ω') := by
              simp_rw [Finset.mul_sum]
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro ω' _; ring
            rw [hexp, hsum_m, mul_zero, add_zero]
            dsimp only [W]; ring
          have hgoal : ∑ ω' ∈ S, prob ω' * (A (i.1 + 1) ω' - m) ^ 2 ≤
              ∑ ω' ∈ S, prob ω' * (A (i.1 + 1) ω' - c0) ^ 2 := by
            rw [hident]; nlinarith [sq_nonneg (m - c0)]
          calc ∑ ω' ∈ S, prob ω' * (A (i.1 + 1) ω' - m) ^ 2
              ≤ ∑ ω' ∈ S, prob ω' * (A (i.1 + 1) ω' - c0) ^ 2 := hgoal
            _ = ∑ ω' ∈ S, prob ω' * (s * Yi i ω') ^ 2 :=
                Finset.sum_congr rfl (fun ω' hω' => by rw [hdiff ω' hω'])
        have hYsq : ∑ ω' ∈ S, prob ω' * (s * Yi i ω') ^ 2 ≤
            C * ∑ ω' ∈ S, prob ω' * |Yi i ω'| := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro ω' _
          have h1 : (s * Yi i ω') ^ 2 = |Yi i ω'| ^ 2 := by
            rw [mul_pow, ← sq_abs s, hs, one_pow, one_mul, sq_abs]
          rw [h1]
          have h2 : |Yi i ω'| ^ 2 ≤ C * |Yi i ω'| := by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hYbdd i ω') (abs_nonneg _)
          have := mul_le_mul_of_nonneg_left h2 (hprob.1 ω')
          linarith
        have hcond := hYcond i ω
        unfold finCondExp at hcond
        rw [if_neg hW0, div_lt_iff₀ hWpos] at hcond
        calc ∑ ω' ∈ S, prob ω' * (A (i.1 + 1) ω' -
              finCondExp prob (F i.1) (A (i.1 + 1)) ω') ^ 2
            = ∑ ω' ∈ S, prob ω' * (A (i.1 + 1) ω' -
                (if W = 0 then 0 else (∑ ω'' ∈ S, prob ω'' * A (i.1 + 1) ω'') / W)) ^ 2 := by
              apply Finset.sum_congr rfl
              intro ω' hω'
              rw [finCondExp_eq_on_atom prob (F i.1) (A (i.1 + 1)) hω']
              rfl
          _ ≤ C * ∑ ω' ∈ S, prob ω' * |Yi i ω'| := hvar_le.trans hYsq
          _ ≤ C * (μi i * W) := mul_le_mul_of_nonneg_left hcond.le hC0
          _ = C * μi i * W := by ring
    let μ' : ℝ := ∑ i : Fin n, μi i
    have hμ'nn : 0 ≤ μ' := Finset.sum_nonneg (fun i _ => (hμi_pos i).le)
    let a' : ℝ := (1 + c) * μ - μ'
    have ha'gt : c * μ < a' := by dsimp only [a', μ']; linarith
    have ha'pos : 0 < a' := lt_trans (mul_pos hcpos hμpos) ha'gt
    have ha'nn : 0 ≤ a' := ha'pos.le
    let v' : ℝ := C * μ'
    have hv'nn : 0 ≤ v' := mul_nonneg hC0 hμ'nn
    have hfreed := prove_claim_29 Ω prob hprob F A hF hAsuper a' (2 * C) v'
      ha'nn (by linarith) hv'nn hAstep_bdd
    dsimp only at hfreed
    let E' : Ω → Prop := fun ω =>
      ∃ j : ℕ, A 0 ω + a' ≤ A j ω ∧
        (∑ i ∈ Finset.range j, finCondVar prob (F i) (A (i + 1)) ω) ≤ v'
    letI := Classical.decPred E'
    have hsub : finProb prob Es ≤ finProb prob E' := by
      unfold finProb
      apply Finset.sum_le_sum
      intro ω _
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        apply h2
        refine ⟨n, ?_, hV_le ω⟩
        rw [hA0 ω, hAn ω]
        dsimp only [a', μ', Es] at h1 ⊢
        linarith
      · exact hprob.1 ω
      · exact le_rfl
    have hexp_lt : Real.exp (-(a' ^ 2 / (2 * (v' + a' * (2 * C))))) <
        Real.exp (-(μ * c ^ 2 / (2 * (1 + 2 * c) * C))) := by
      apply Real.exp_lt_exp.mpr
      rw [neg_lt_neg_iff]
      have hden1 : 0 < 2 * (1 + 2 * c) * C := by positivity
      have hden2 : 0 < 2 * (v' + a' * (2 * C)) := by positivity
      rw [div_lt_div_iff₀ hden1 hden2]
      have hv'lt : v' < C * μ := mul_lt_mul_of_pos_left hμsum hCpos
      -- Since f(x) = x^2 / (v' + 2Cx) is strictly increasing for x > 0 and v' < Cμ and a' > cμ:
      -- μ * c^2 * (2 * (v' + 2 C a')) < a'^2 * (2 * (1 + 2 c) * C)
      have h1 : c * μ < a' := ha'gt
      have hcm_pos : 0 < c * μ := mul_pos hcpos hμpos
      have h2 : c ^ 2 * μ ^ 2 < a' ^ 2 := by nlinarith
      have hmc2_pos : 0 < μ * c ^ 2 := mul_pos hμpos (sq_pos_of_pos hcpos)
      have h3 : μ * c ^ 2 * (2 * (v' + a' * (2 * C))) <
          μ * c ^ 2 * (2 * (C * μ + a' * (2 * C))) := by nlinarith
      have h4 : μ * c ^ 2 * (2 * (C * μ + a' * (2 * C))) <
          a' ^ 2 * (2 * (1 + 2 * c) * C) := by
        have ha1 : c ^ 2 * μ ^ 2 < a' ^ 2 := h2
        have hca_pos : 0 < c * a' := mul_pos hcpos ha'pos
        have ha2 : c ^ 2 * μ * a' < c * a' ^ 2 := by nlinarith
        nlinarith
      linarith
    exact lt_of_le_of_lt (hsub.trans hfreed) hexp_lt
  have hpos := hone_side 1 (by norm_num)
  have hneg := hone_side (-1) (by norm_num)
  have hunion : finProb prob E ≤
      finProb prob (fun ω => (1 + c) * μ < 1 * Y ω) +
      finProb prob (fun ω => (1 + c) * μ < (-1) * Y ω) := by
    unfold finProb
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro ω _
    have hp := hprob.1 ω
    by_cases hE : E ω
    · rw [if_pos hE]
      dsimp only [E] at hE
      rcases lt_or_ge (Y ω) 0 with hlt | hge
      · rw [abs_of_neg hlt] at hE
        have h2 : (1 + c) * μ < (-1) * Y ω := by linarith
        rw [if_pos h2]
        split_ifs <;> linarith
      · rw [abs_of_nonneg hge] at hE
        have h1 : (1 + c) * μ < 1 * Y ω := by linarith
        rw [if_pos h1]
        split_ifs <;> linarith
    · rw [if_neg hE]
      split_ifs <;> linarith
  linarith

-- Shared sub-Gaussian MGF helper (for Lemmas 2.7, 2.9, 2.11)

private lemma cosh_le_exp_half_sq_1401 (u : ℝ) :
    (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
    intro x hx
    have hstep : ∀ z : ℝ, 0 ≤ z →
        (Real.exp z - Real.exp (-z)) / 2 ≤ z * (Real.exp z + Real.exp (-z)) / 2 := by
      intro z hz
      let h : ℝ → ℝ := fun w =>
        w * (Real.exp w + Real.exp (-w)) / 2 - (Real.exp w - Real.exp (-w)) / 2
      suffices hh : 0 ≤ h z by dsimp [h] at hh; linarith
      have hh0 : h 0 = 0 := by simp [h]
      have hdh : ∀ w : ℝ, HasDerivAt h (w * (Real.exp w - Real.exp (-w)) / 2) w := by
        intro w
        have hneg : HasDerivAt (fun w : ℝ => Real.exp (-w)) (-Real.exp (-w)) w :=
          ((hasDerivAt_neg w).exp).congr_deriv (by ring)
        have h1 : HasDerivAt (fun w : ℝ => w * (Real.exp w + Real.exp (-w)) / 2)
            (((Real.exp w + Real.exp (-w)) + w * (Real.exp w - Real.exp (-w))) / 2) w := by
          have hsum : HasDerivAt (fun w : ℝ => Real.exp w + Real.exp (-w))
              (Real.exp w + -Real.exp (-w)) w := (Real.hasDerivAt_exp w).add hneg
          exact (((hasDerivAt_id' w).mul hsum).div_const 2).congr_deriv (by ring)
        have h2 : HasDerivAt (fun w : ℝ => (Real.exp w - Real.exp (-w)) / 2)
            ((Real.exp w + Real.exp (-w)) / 2) w :=
          (((Real.hasDerivAt_exp w).sub hneg).div_const 2).congr_deriv (by ring)
        exact (h1.sub h2).congr_deriv (by ring)
      have hmono : MonotoneOn h (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun w _ => (hdh w).continuousAt.continuousWithinAt)
          (fun w _ => (hdh w).differentiableAt.differentiableWithinAt)
          (fun w hw => by
            rw [(hdh w).deriv]
            have hw0 : 0 ≤ w := le_of_lt (by simpa [interior_Ici] using hw)
            have hexp : Real.exp (-w) ≤ Real.exp w := Real.exp_le_exp.mpr (by linarith)
            nlinarith)
      rw [← hh0]
      exact hmono (by simp) hz hz
    have hF : Real.exp (-(x ^ 2 / 2)) * ((Real.exp x + Real.exp (-x)) / 2) ≤ 1 := by
      let F : ℝ → ℝ := fun z => Real.exp (-(z ^ 2 / 2)) * ((Real.exp z + Real.exp (-z)) / 2)
      have hF0 : F 0 = 1 := by simp [F]
      have hdF : ∀ z : ℝ, HasDerivAt F
          (Real.exp (-(z ^ 2 / 2)) *
            ((Real.exp z - Real.exp (-z)) / 2 - z * (Real.exp z + Real.exp (-z)) / 2)) z := by
        intro z
        have hneg : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-z)) z :=
          ((hasDerivAt_neg z).exp).congr_deriv (by ring)
        have h1 : HasDerivAt (fun z : ℝ => Real.exp (-(z ^ 2 / 2)))
            (-z * Real.exp (-(z ^ 2 / 2))) z := by
          have ha : HasDerivAt (fun z : ℝ => -(z ^ 2 / 2)) (-z) z :=
            ((hasDerivAt_pow 2 z).div_const 2).neg.congr_deriv (by ring)
          exact ha.exp.congr_deriv (by ring)
        have h2 : HasDerivAt (fun z : ℝ => (Real.exp z + Real.exp (-z)) / 2)
            ((Real.exp z - Real.exp (-z)) / 2) z :=
          (((Real.hasDerivAt_exp z).add hneg).div_const 2).congr_deriv (by ring)
        exact (h1.mul h2).congr_deriv (by ring)
      have hanti : AntitoneOn F (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun z _ => (hdF z).continuousAt.continuousWithinAt)
          (fun z _ => (hdF z).differentiableAt.differentiableWithinAt)
          (fun z hz => by
            rw [(hdF z).deriv]
            have hz0 : 0 ≤ z := le_of_lt (by simpa [interior_Ici] using hz)
            have hsz := hstep z hz0
            have hexp : 0 ≤ Real.exp (-(z ^ 2 / 2)) := (Real.exp_pos _).le
            nlinarith)
      rw [← hF0]
      exact hanti (by simp) hx hx
    have := mul_le_mul_of_nonneg_left hF (Real.exp_pos (x ^ 2 / 2)).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at this
    exact this
  rcases le_total 0 u with hu | hu
  · exact hnonneg u hu
  · have := hnonneg (-u) (by linarith)
    have hsq : (-u) ^ 2 = u ^ 2 := by ring
    rw [neg_neg, hsq, add_comm] at this
    exact this

private lemma weighted_mgf_le_exp_sq_half {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : IsFinProbDist w) (g : α → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hlip : ∀ x y : α, |g x - g y| ≤ b) (t : ℝ) :
    ∑ x : α, w x * Real.exp (t * (g x - ∑ y : α, w y * g y)) ≤ Real.exp (t ^ 2 * b ^ 2 / 2) := by
  set μ := ∑ y : α, w y * g y
  have hdev : ∀ x : α, |g x - μ| ≤ b := by
    intro x
    have hdiff : g x - μ = ∑ y : α, w y * (g x - g y) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2, one_mul]
      rfl
    rw [hdiff]
    calc |∑ y : α, w y * (g x - g y)|
        ≤ ∑ y : α, |w y * (g x - g y)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : α, w y * |g x - g y| := by
          apply Finset.sum_congr rfl; intro y _; rw [abs_mul, abs_of_nonneg (hw.1 y)]
      _ ≤ ∑ y : α, w y * b := Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hlip x y) (hw.1 y))
      _ = b := by rw [← Finset.sum_mul, hw.2, one_mul]
  by_cases hb0 : b = 0
  · subst hb0
    have h0 : ∀ x : α, g x - μ = 0 := fun x => abs_nonpos_iff.mp (hdev x)
    simp [h0, hw.2]
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have hlin : ∀ x : α, Real.exp (t * (g x - μ)) ≤
        ((b + (g x - μ)) / (2 * b)) * Real.exp (t * b) +
        ((b - (g x - μ)) / (2 * b)) * Real.exp (-(t * b)) := by
      intro x
      set u := g x - μ
      have hu1 : -b ≤ u := (abs_le.mp (hdev x)).1
      have hu2 : u ≤ b := (abs_le.mp (hdev x)).2
      have ha : 0 ≤ (b + u) / (2 * b) := div_nonneg (by linarith) (by linarith)
      have hb' : 0 ≤ (b - u) / (2 * b) := div_nonneg (by linarith) (by linarith)
      have hab : (b + u) / (2 * b) + (b - u) / (2 * b) = 1 := by field_simp [hbpos.ne']; ring
      have hcomb : (b + u) / (2 * b) * (t * b) + (b - u) / (2 * b) * (-(t * b)) = t * u := by
        field_simp [hbpos.ne']; ring
      have hconv := convexOn_exp.2 (Set.mem_univ (t * b)) (Set.mem_univ (-(t * b))) ha hb' hab
      simpa only [smul_eq_mul, hcomb] using hconv
    have hzero : ∑ x : α, w x * (g x - μ) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2, one_mul]
      dsimp only [μ]; ring
    calc ∑ x : α, w x * Real.exp (t * (g x - μ))
        ≤ ∑ x : α, w x * (((b + (g x - μ)) / (2 * b)) * Real.exp (t * b) +
            ((b - (g x - μ)) / (2 * b)) * Real.exp (-(t * b))) :=
          Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hlin x) (hw.1 x))
      _ = (Real.exp (t * b) + Real.exp (-(t * b))) / 2 * (∑ x : α, w x) +
          ((Real.exp (t * b) - Real.exp (-(t * b))) / (2 * b)) * (∑ x : α, w x * (g x - μ)) := by
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro x _
          field_simp [hbpos.ne']; ring
      _ = (Real.exp (t * b) + Real.exp (-(t * b))) / 2 := by rw [hw.2, hzero]; ring
      _ ≤ Real.exp ((t * b) ^ 2 / 2) := cosh_le_exp_half_sq_1401 (t * b)
      _ = Real.exp (t ^ 2 * b ^ 2 / 2) := by congr 1; ring

private lemma subgaussian_tail_bound {Ω : Type*} [Fintype Ω]
    (prob : Ω → ℝ) (hprob : IsFinProbDist prob) (X : Ω → ℝ) {B a : ℝ}
    (hB : 0 ≤ B) (ha : 0 ≤ a)
    (hmgf : ∀ t : ℝ, ∑ ω : Ω, prob ω * Real.exp (t * (X ω - finExp prob X)) ≤ Real.exp (t ^ 2 * B / 2)) :
    let E : Ω → Prop := fun ω => a < |X ω - finExp prob X|
    letI := Classical.decPred E
    finProb prob E ≤ 2 * Real.exp (-(a ^ 2 / (2 * B))) := by
  let E : Ω → Prop := fun ω => a < |X ω - finExp prob X|
  letI := Classical.decPred E
  by_cases hB0 : B = 0
  · subst hB0
    have hle1 : finProb prob E ≤ 1 := by
      unfold finProb
      calc ∑ ω : Ω, (if E ω then prob ω else 0)
          ≤ ∑ ω : Ω, prob ω := Finset.sum_le_sum (fun ω _ => by split_ifs <;> linarith [hprob.1 ω])
        _ = 1 := hprob.2
    simp only [mul_zero, div_zero, neg_zero, Real.exp_zero, mul_one]
    linarith
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    let t : ℝ := a / B
    have ht0 : 0 ≤ t := div_nonneg ha hBpos.le
    have hside : ∀ (s : ℝ), s = 1 ∨ s = -1 →
        let Es : Ω → Prop := fun ω => a < s * (X ω - finExp prob X)
        letI := Classical.decPred Es
        finProb prob Es ≤ Real.exp (-(a ^ 2 / (2 * B))) := by
      intro s hs
      let Es : Ω → Prop := fun ω => a < s * (X ω - finExp prob X)
      letI := Classical.decPred Es
      have hmarkov : Real.exp (t * a) * finProb prob Es ≤ Real.exp ((s * t) ^ 2 * B / 2) := by
        calc Real.exp (t * a) * finProb prob Es
            = ∑ ω : Ω, if Es ω then prob ω * Real.exp (t * a) else 0 := by
              unfold finProb; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω _; split_ifs <;> ring
          _ ≤ ∑ ω : Ω, prob ω * Real.exp ((s * t) * (X ω - finExp prob X)) := by
              apply Finset.sum_le_sum
              intro ω _
              split_ifs with hEs
              · apply mul_le_mul_of_nonneg_left _ (hprob.1 ω)
                apply Real.exp_le_exp.mpr
                dsimp only [Es] at hEs
                have : t * a ≤ t * (s * (X ω - finExp prob X)) := mul_le_mul_of_nonneg_left hEs.le ht0
                linarith
              · exact mul_nonneg (hprob.1 ω) (Real.exp_pos _).le
          _ ≤ Real.exp ((s * t) ^ 2 * B / 2) := hmgf (s * t)
      have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
      have hexp : Real.exp (-(t * a)) * Real.exp ((s * t) ^ 2 * B / 2) = Real.exp (-(a ^ 2 / (2 * B))) := by
        rw [← Real.exp_add]
        congr 1
        rw [mul_pow, hs2, one_mul]
        dsimp only [t]
        field_simp [hBpos.ne']; ring
      have hmul := mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos (-(t * a))).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, hexp] at hmul
      exact hmul
    have h1 := hside 1 (Or.inl rfl)
    have h2 := hside (-1) (Or.inr rfl)
    have hunion : finProb prob E ≤
        finProb prob (fun ω => a < 1 * (X ω - finExp prob X)) +
        finProb prob (fun ω => a < (-1) * (X ω - finExp prob X)) := by
      unfold finProb
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro ω _
      have hp := hprob.1 ω
      by_cases hE : E ω
      · rw [if_pos hE]
        dsimp only [E] at hE
        rcases lt_or_ge (X ω - finExp prob X) 0 with hlt | hge
        · rw [abs_of_neg hlt] at hE
          rw [if_pos (show a < (-1) * (X ω - finExp prob X) by linarith)]
          split_ifs <;> linarith
        · rw [abs_of_nonneg hge] at hE
          rw [if_pos (show a < 1 * (X ω - finExp prob X) by linarith)]
          split_ifs <;> linarith
      · rw [if_neg hE]
        split_ifs <;> linarith
    linarith

-- Lemma 2.7: McDiarmid's inequality on finite product spaces

def IsProdLipschitz {n : ℕ} {S : Fin n → Type*} (f : (∀ i, S i) → ℝ) (b : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ b i) ∧
  ∀ (i : Fin n) (s s' : ∀ j, S j), (∀ j, j ≠ i → s j = s' j) → |f s - f s'| ≤ b i

def prodProb {n : ℕ} {S : Fin n → Type*} (p : ∀ i, S i → ℝ) (s : ∀ i, S i) : ℝ :=
  ∏ i : Fin n, p i (s i)

/-- Lemma 2.7 (McDiarmid/Azuma inequality for B-varying functions of independent variables). -/
def claim_31 : Prop :=
  ∀ (n : ℕ) (S : Fin n → Type) [∀ i, Fintype (S i)]
    (p : ∀ i, S i → ℝ), (∀ i, IsFinProbDist (p i)) →
    ∀ (f : (∀ i, S i) → ℝ) (b : Fin n → ℝ),
      IsProdLipschitz f b →
      ∀ (a : ℝ), 0 ≤ a →
        let prob := prodProb p
        let B := ∑ i : Fin n, (b i) ^ 2
        let E : (∀ i, S i) → Prop := fun s => a < |f s - finExp prob f|
        letI := Classical.decPred E
        finProb prob E ≤ 2 * Real.exp (-(a ^ 2 / (2 * B)))

private lemma prodProb_isDist {n : ℕ} {S : Fin n → Type*} [∀ i, Fintype (S i)]
    (p : ∀ i, S i → ℝ) (hp : ∀ i, IsFinProbDist (p i)) :
    IsFinProbDist (prodProb p) := by
  refine ⟨fun s => Finset.prod_nonneg (fun i _ => (hp i).1 (s i)), ?_⟩
  unfold prodProb
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one (fun i _ => (hp i).2)

private lemma prod_mgf_bound :
    ∀ (n : ℕ) (S : Fin n → Type) [∀ i, Fintype (S i)]
      (p : ∀ i, S i → ℝ), (∀ i, IsFinProbDist (p i)) →
      ∀ (f : (∀ i, S i) → ℝ) (b : Fin n → ℝ),
        IsProdLipschitz f b →
        ∀ t : ℝ,
          ∑ s : ∀ i, S i, prodProb p s * Real.exp (t * (f s - finExp (prodProb p) f)) ≤
            Real.exp (t ^ 2 * (∑ i : Fin n, (b i) ^ 2) / 2) := by
  intro n
  induction n with
  | zero =>
    intro S _ p hp f b _ t
    have huniq : ∀ s₁ s₂ : (∀ i : Fin 0, S i), s₁ = s₂ := fun s₁ s₂ => funext (fun i => i.elim0)
    have hprob := prodProb_isDist p hp
    have hmean : ∀ s : (∀ i : Fin 0, S i), f s = finExp (prodProb p) f := by
      intro s
      unfold finExp
      have : ∑ s' : (∀ i : Fin 0, S i), prodProb p s' * f s' =
          ∑ s' : (∀ i : Fin 0, S i), prodProb p s' * f s :=
        Finset.sum_congr rfl (fun s' _ => by rw [huniq s' s])
      rw [this, ← Finset.sum_mul, hprob.2, one_mul]
    have hsum1 : ∑ s : (∀ i : Fin 0, S i), prodProb p s * Real.exp (t * (f s - finExp (prodProb p) f)) = 1 := by
      simp_rw [hmean, sub_self, mul_zero, Real.exp_zero, mul_one]
      exact hprob.2
    rw [hsum1]
    simp
  | succ n ih =>
    intro S _ p hp f b hlip t
    let eCons : S 0 × (∀ i : Fin n, S i.succ) ≃ (∀ i : Fin (n + 1), S i) :=
      { toFun := fun p i => Fin.cases p.1 p.2 i
        invFun := fun s => (s 0, fun i => s i.succ)
        left_inv := fun ⟨x₀, s'⟩ => by ext <;> rfl
        right_inv := fun s => by funext i; cases i using Fin.cases <;> rfl }
    let pTail : ∀ i : Fin n, S i.succ → ℝ := fun i => p i.succ
    have hpTail : ∀ i, IsFinProbDist (pTail i) := fun i => hp i.succ
    let g : S 0 → ℝ := fun x₀ =>
      finExp (prodProb pTail) (fun s' => f (eCons (x₀, s')))
    have hprobSplit : ∀ (x₀ : S 0) (s' : ∀ i : Fin n, S i.succ),
        prodProb p (eCons (x₀, s')) = p 0 x₀ * prodProb pTail s' := by
      intro x₀ s'
      unfold prodProb pTail
      rw [Fin.prod_univ_succ]
      rfl
    have hExpEq : finExp (prodProb p) f = ∑ x₀ : S 0, p 0 x₀ * g x₀ := by
      unfold finExp
      rw [← Equiv.sum_comp eCons, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x₀ _
      dsimp only [g, finExp]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s' _
      rw [hprobSplit x₀ s', mul_assoc]
    have hglip : ∀ x₀ y₀ : S 0, |g x₀ - g y₀| ≤ b 0 := by
      intro x₀ y₀
      dsimp only [g, finExp]
      rw [← Finset.sum_sub_distrib]
      have hptDist := prodProb_isDist pTail hpTail
      calc |∑ s', (prodProb pTail s' * f (eCons (x₀, s')) - prodProb pTail s' * f (eCons (y₀, s')))|
          ≤ ∑ s', |prodProb pTail s' * (f (eCons (x₀, s')) - f (eCons (y₀, s')))| := by
            have := Finset.abs_sum_le_sum_abs
              (fun s' => prodProb pTail s' * (f (eCons (x₀, s')) - f (eCons (y₀, s')))) Finset.univ
            simpa [mul_sub] using this
        _ = ∑ s', prodProb pTail s' * |f (eCons (x₀, s')) - f (eCons (y₀, s'))| := by
            apply Finset.sum_congr rfl; intro s' _; rw [abs_mul, abs_of_nonneg (hptDist.1 s')]
        _ ≤ ∑ s', prodProb pTail s' * b 0 := by
            apply Finset.sum_le_sum
            intro s' _
            apply mul_le_mul_of_nonneg_left _ (hptDist.1 s')
            apply hlip.2 0 (eCons (x₀, s')) (eCons (y₀, s'))
            intro j hj
            cases j using Fin.cases with
            | zero => exact absurd rfl hj
            | succ k => simp [eCons]
        _ = b 0 := by rw [← Finset.sum_mul, hptDist.2, one_mul]
    have htailLip : ∀ x₀ : S 0, IsProdLipschitz (fun s' => f (eCons (x₀, s'))) (fun i => b i.succ) := by
      intro x₀
      refine ⟨fun i => hlip.1 i.succ, ?_⟩
      intro i s₁ s₂ hEq
      apply hlip.2 i.succ (eCons (x₀, s₁)) (eCons (x₀, s₂))
      intro j hj
      cases j using Fin.cases with
      | zero => simp [eCons]
      | succ k =>
        have hki : k ≠ i := fun h => hj (by rw [h])
        simpa [eCons] using hEq k hki
    rw [← Equiv.sum_comp eCons, Fintype.sum_prod_type]
    have hinner : ∀ x₀ : S 0,
        ∑ s' : (∀ i : Fin n, S i.succ),
          prodProb p (eCons (x₀, s')) * Real.exp (t * (f (eCons (x₀, s')) - finExp (prodProb p) f)) ≤
        p 0 x₀ * Real.exp (t * (g x₀ - finExp (prodProb p) f)) *
          Real.exp (t ^ 2 * (∑ i : Fin n, (b i.succ) ^ 2) / 2) := by
      intro x₀
      have hfactor : ∀ s' : (∀ i : Fin n, S i.succ),
          prodProb p (eCons (x₀, s')) * Real.exp (t * (f (eCons (x₀, s')) - finExp (prodProb p) f)) =
          (p 0 x₀ * Real.exp (t * (g x₀ - finExp (prodProb p) f))) *
          (prodProb pTail s' * Real.exp (t * (f (eCons (x₀, s')) - g x₀))) := by
        intro s'
        rw [hprobSplit x₀ s']
        have hadd : t * (f (eCons (x₀, s')) - finExp (prodProb p) f) =
            t * (g x₀ - finExp (prodProb p) f) + t * (f (eCons (x₀, s')) - g x₀) := by ring
        rw [hadd, Real.exp_add]; ring
      simp_rw [hfactor, ← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg ((hp 0).1 x₀) (Real.exp_pos _).le)
      exact ih (fun i => S i.succ) pTail hpTail (fun s' => f (eCons (x₀, s')))
        (fun i => b i.succ) (htailLip x₀) t
    calc ∑ x₀ : S 0, ∑ s' : (∀ i : Fin n, S i.succ),
          prodProb p (eCons (x₀, s')) * Real.exp (t * (f (eCons (x₀, s')) - finExp (prodProb p) f))
        ≤ ∑ x₀ : S 0, p 0 x₀ * Real.exp (t * (g x₀ - finExp (prodProb p) f)) *
            Real.exp (t ^ 2 * (∑ i : Fin n, (b i.succ) ^ 2) / 2) :=
          Finset.sum_le_sum (fun x₀ _ => hinner x₀)
      _ = (∑ x₀ : S 0, p 0 x₀ * Real.exp (t * (g x₀ - ∑ y₀ : S 0, p 0 y₀ * g y₀))) *
            Real.exp (t ^ 2 * (∑ i : Fin n, (b i.succ) ^ 2) / 2) := by
          rw [← Finset.sum_mul, hExpEq]
      _ ≤ Real.exp (t ^ 2 * (b 0) ^ 2 / 2) *
            Real.exp (t ^ 2 * (∑ i : Fin n, (b i.succ) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right (weighted_mgf_le_exp_sq_half (p 0) (hp 0) g (hlip.1 0) hglip t)
            (Real.exp_pos _).le
      _ = Real.exp (t ^ 2 * (∑ i : Fin (n + 1), (b i) ^ 2) / 2) := by
          rw [← Real.exp_add, Fin.sum_univ_succ]; congr 1; ring

theorem prove_claim_31 : claim_31 := by
  intro n S _ p hp f b hlip a ha
  exact subgaussian_tail_bound (prodProb p) (prodProb_isDist p hp) f
    (Finset.sum_nonneg (fun i _ => sq_nonneg (b i))) ha
    (prod_mgf_bound n S p hp f b hlip)

-- Single-injection MGF bound (for Lemma 2.9 and Lemma 2.11)

noncomputable def unifProb (α : Type*) [Fintype α] : α → ℝ :=
  fun _ => (Fintype.card α : ℝ)⁻¹

private lemma unifProb_isDist {α : Type*} [Fintype α] [Nonempty α] :
    IsFinProbDist (unifProb α) := by
  refine ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
  unfold unifProb
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_inv_cancel₀ hpos

private lemma inj_mgf_bound :
    ∀ (k : ℕ) (V : Type) [Fintype V] [DecidableEq V],
      k ≤ Fintype.card V →
      ∀ (h : (Fin k ↪ V) → ℝ) (β : ℝ), 0 ≤ β →
        (∀ (u v : V) (π : Fin k ↪ V), |h (π.trans (Equiv.swap u v).toEmbedding) - h π| ≤ β) →
        ∀ t : ℝ,
          ∑ π : Fin k ↪ V, unifProb (Fin k ↪ V) π *
            Real.exp (t * (h π - finExp (unifProb (Fin k ↪ V)) h)) ≤
            Real.exp (t ^ 2 * ((k : ℝ) * β ^ 2) / 2) := by
  intro k
  induction k with
  | zero =>
    intro V _ _ _ h β _ _ t
    haveI : Nonempty (Fin 0 ↪ V) := ⟨⟨fun i => i.elim0, fun i => i.elim0⟩⟩
    have huniq : ∀ π₁ π₂ : Fin 0 ↪ V, π₁ = π₂ := fun π₁ π₂ => by ext i; exact i.elim0
    have hdist := unifProb_isDist (α := Fin 0 ↪ V)
    have hmean : ∀ π : Fin 0 ↪ V, h π = finExp (unifProb (Fin 0 ↪ V)) h := by
      intro π
      unfold finExp
      have : ∑ π' : Fin 0 ↪ V, unifProb (Fin 0 ↪ V) π' * h π' =
          ∑ π' : Fin 0 ↪ V, unifProb (Fin 0 ↪ V) π' * h π :=
        Finset.sum_congr rfl (fun π' _ => by rw [huniq π' π])
      rw [this, ← Finset.sum_mul, hdist.2, one_mul]
    have hsum1 : ∑ π : Fin 0 ↪ V, unifProb (Fin 0 ↪ V) π *
        Real.exp (t * (h π - finExp (unifProb (Fin 0 ↪ V)) h)) = 1 := by
      simp_rw [hmean, sub_self, mul_zero, Real.exp_zero, mul_one]
      exact hdist.2
    rw [hsum1]
    simp
  | succ k ih =>
    intro V _ _ hkle h β hβ hlip t
    have hVpos : 0 < Fintype.card V := by omega
    haveI : Nonempty V := Fintype.card_pos_iff.mp hVpos
    -- Equivalence between (Fin (k + 1) ↪ V) and Σ v : V, (Fin k ↪ {x : V // x ≠ v})
    let toSigma : (Fin (k + 1) ↪ V) → Σ v : V, (Fin k ↪ {x : V // x ≠ v}) := fun π =>
      ⟨π 0, ⟨fun i => ⟨π i.succ, fun heq => Fin.succ_ne_zero i (π.injective heq)⟩,
        fun i j hij => Fin.succ_injective _ (π.injective (congrArg Subtype.val hij))⟩⟩
    let ofSigma : (Σ v : V, (Fin k ↪ {x : V // x ≠ v})) → (Fin (k + 1) ↪ V) := fun ⟨v, π'⟩ =>
      ⟨Fin.cons v (fun i => (π' i).1), by
        intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => rfl
          | succ j => exact absurd hij.symm (π' j).2
        | succ i =>
          cases j using Fin.cases with
          | zero => exact absurd hij (π' i).2
          | succ j => exact congrArg Fin.succ (π'.injective (Subtype.ext hij))⟩
    let eqSig : (Σ v : V, (Fin k ↪ {x : V // x ≠ v})) ≃ (Fin (k + 1) ↪ V) :=
      { toFun := ofSigma
        invFun := toSigma
        left_inv := fun ⟨v, π'⟩ => by
          refine Sigma.ext rfl (heq_of_eq ?_)
          ext i; rfl
        right_inv := fun π => by
          ext i
          cases i using Fin.cases <;> rfl }
    have hcardSub : ∀ v : V, Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 := by
      intro v
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hkleSub : ∀ v : V, k ≤ Fintype.card {x : V // x ≠ v} := fun v => by rw [hcardSub v]; omega
    have hneEmb : ∀ v : V, Nonempty (Fin k ↪ {x : V // x ≠ v}) := by
      intro v
      have e : {x : V // x ≠ v} ≃ Fin (Fintype.card {x : V // x ≠ v}) := Fintype.equivFin _
      exact ⟨⟨fun i => e.symm ⟨i.1, lt_of_lt_of_le i.2 (hkleSub v)⟩,
        fun i j hij => Fin.ext (congrArg (Fin.val : Fin (Fintype.card {x : V // x ≠ v}) → ℕ) (e.symm.injective hij))⟩⟩
    have hcardFiber : ∀ v₁ v₂ : V,
        Fintype.card (Fin k ↪ {x : V // x ≠ v₁}) = Fintype.card (Fin k ↪ {x : V // x ≠ v₂}) := by
      intro v₁ v₂
      let eV : {x : V // x ≠ v₁} ≃ {x : V // x ≠ v₂} :=
        { toFun := fun x => ⟨Equiv.swap v₁ v₂ x.1, by
            intro heq
            have h1 : x.1 = v₁ := by
              have := congrArg (Equiv.swap v₁ v₂) heq
              simpa using this
            exact x.2 h1⟩
          invFun := fun y => ⟨Equiv.swap v₁ v₂ y.1, by
            intro heq
            have h1 : y.1 = v₂ := by
              have := congrArg (Equiv.swap v₁ v₂) heq
              simpa using this
            exact y.2 h1⟩
          left_inv := fun x => Subtype.ext (Equiv.swap_apply_self v₁ v₂ x.1)
          right_inv := fun y => Subtype.ext (Equiv.swap_apply_self v₁ v₂ y.1) }
      exact Fintype.card_congr (Equiv.embeddingCongr (Equiv.refl (Fin k)) eV)
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    have hcardTotal : Fintype.card (Fin (k + 1) ↪ V) =
        Fintype.card V * Fintype.card (Fin k ↪ {x : V // x ≠ v₀}) := by
      rw [← Fintype.card_congr eqSig, Fintype.card_sigma]
      calc ∑ v : V, Fintype.card (Fin k ↪ {x : V // x ≠ v})
          = ∑ _v : V, Fintype.card (Fin k ↪ {x : V // x ≠ v₀}) :=
            Finset.sum_congr rfl (fun v _ => hcardFiber v v₀)
        _ = Fintype.card V * Fintype.card (Fin k ↪ {x : V // x ≠ v₀}) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hprobEq : ∀ (v : V) (π' : Fin k ↪ {x : V // x ≠ v}),
        unifProb (Fin (k + 1) ↪ V) (ofSigma ⟨v, π'⟩) =
        unifProb V v * unifProb (Fin k ↪ {x : V // x ≠ v}) π' := by
      intro v π'
      unfold unifProb
      rw [hcardTotal, hcardFiber v v₀, Nat.cast_mul, mul_inv]
    let g : V → ℝ := fun v =>
      finExp (unifProb (Fin k ↪ {x : V // x ≠ v})) (fun π' => h (ofSigma ⟨v, π'⟩))
    have hExpEq : finExp (unifProb (Fin (k + 1) ↪ V)) h = ∑ v : V, unifProb V v * g v := by
      unfold finExp
      rw [← Equiv.sum_comp eqSig, Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro v _
      dsimp only [g, finExp]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro π' _
      change unifProb (Fin (k + 1) ↪ V) (ofSigma ⟨v, π'⟩) * h (ofSigma ⟨v, π'⟩) = _
      rw [hprobEq v π', mul_assoc]
    -- Show g is β-Lipschitz via swap bijection
    have hglip : ∀ v₁ v₂ : V, |g v₁ - g v₂| ≤ β := by
      intro v₁ v₂
      haveI : Nonempty (Fin k ↪ {x : V // x ≠ v₁}) := hneEmb v₁
      have hdist1 := unifProb_isDist (α := Fin k ↪ {x : V // x ≠ v₁})
      let eV : {x : V // x ≠ v₁} ≃ {x : V // x ≠ v₂} :=
        { toFun := fun x => ⟨Equiv.swap v₁ v₂ x.1, fun heq =>
            x.2 (by have := congrArg (Equiv.swap v₁ v₂) heq; simpa using this)⟩
          invFun := fun y => ⟨Equiv.swap v₁ v₂ y.1, fun heq =>
            y.2 (by have := congrArg (Equiv.swap v₁ v₂) heq; simpa using this)⟩
          left_inv := fun x => Subtype.ext (Equiv.swap_apply_self v₁ v₂ x.1)
          right_inv := fun y => Subtype.ext (Equiv.swap_apply_self v₁ v₂ y.1) }
      let eEmb : (Fin k ↪ {x : V // x ≠ v₁}) ≃ (Fin k ↪ {x : V // x ≠ v₂}) :=
        Equiv.embeddingCongr (Equiv.refl (Fin k)) eV
      have hswap_eq : ∀ π' : Fin k ↪ {x : V // x ≠ v₁},
          ofSigma ⟨v₂, eEmb π'⟩ = (ofSigma ⟨v₁, π'⟩).trans (Equiv.swap v₁ v₂).toEmbedding := by
        intro π'
        ext i
        cases i using Fin.cases with
        | zero =>
          change v₂ = Equiv.swap v₁ v₂ v₁
          exact (Equiv.swap_apply_left v₁ v₂).symm
        | succ i =>
          change Equiv.swap v₁ v₂ (π' i).1 = Equiv.swap v₁ v₂ (π' i).1
          rfl
      have hg2_rew : g v₂ =
          ∑ π' : Fin k ↪ {x : V // x ≠ v₁},
            unifProb (Fin k ↪ {x : V // x ≠ v₁}) π' * h (ofSigma ⟨v₂, eEmb π'⟩) := by
        dsimp only [g, finExp]
        rw [← Equiv.sum_comp eEmb]
        apply Finset.sum_congr rfl
        intro π' _
        unfold unifProb
        rw [hcardFiber v₁ v₂]
      rw [hg2_rew]
      dsimp only [g, finExp]
      rw [← Finset.sum_sub_distrib]
      calc |∑ π', (unifProb (Fin k ↪ {x : V // x ≠ v₁}) π' * h (ofSigma ⟨v₁, π'⟩) -
            unifProb (Fin k ↪ {x : V // x ≠ v₁}) π' * h (ofSigma ⟨v₂, eEmb π'⟩))|
          ≤ ∑ π', |unifProb (Fin k ↪ {x : V // x ≠ v₁}) π' *
              (h (ofSigma ⟨v₁, π'⟩) - h (ofSigma ⟨v₂, eEmb π'⟩))| := by
            have := Finset.abs_sum_le_sum_abs
              (fun π' => unifProb (Fin k ↪ {x : V // x ≠ v₁}) π' *
                (h (ofSigma ⟨v₁, π'⟩) - h (ofSigma ⟨v₂, eEmb π'⟩))) Finset.univ
            simpa [mul_sub] using this
        _ = ∑ π', unifProb (Fin k ↪ {x : V // x ≠ v₁}) π' *
              |h (ofSigma ⟨v₁, π'⟩) - h (ofSigma ⟨v₂, eEmb π'⟩)| := by
            apply Finset.sum_congr rfl; intro π' _; rw [abs_mul, abs_of_nonneg (hdist1.1 π')]
        _ ≤ ∑ π', unifProb (Fin k ↪ {x : V // x ≠ v₁}) π' * β := by
            apply Finset.sum_le_sum
            intro π' _
            apply mul_le_mul_of_nonneg_left _ (hdist1.1 π')
            rw [hswap_eq π', abs_sub_comm]
            exact hlip v₁ v₂ (ofSigma ⟨v₁, π'⟩)
        _ = β := by rw [← Finset.sum_mul, hdist1.2, one_mul]
    -- Show each fiber function is β-Lipschitz
    have hfibLip : ∀ (v : V) (u₁ u₂ : {x : V // x ≠ v}) (π' : Fin k ↪ {x : V // x ≠ v}),
        |h (ofSigma ⟨v, π'.trans (Equiv.swap u₁ u₂).toEmbedding⟩) - h (ofSigma ⟨v, π'⟩)| ≤ β := by
      intro v u₁ u₂ π'
      have hcomm : ofSigma ⟨v, π'.trans (Equiv.swap u₁ u₂).toEmbedding⟩ =
          (ofSigma ⟨v, π'⟩).trans (Equiv.swap u₁.1 u₂.1).toEmbedding := by
        ext i
        cases i using Fin.cases with
        | zero =>
          change v = Equiv.swap u₁.1 u₂.1 v
          exact (Equiv.swap_apply_of_ne_of_ne u₁.2.symm u₂.2.symm).symm
        | succ i =>
          change ((Equiv.swap u₁ u₂) (π' i)).1 = Equiv.swap u₁.1 u₂.1 (π' i).1
          by_cases h1 : π' i = u₁
          · rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_left]
          · by_cases h2 : π' i = u₂
            · rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_right]
            · have hv1 : (π' i).1 ≠ u₁.1 := fun eq => h1 (Subtype.ext eq)
              have hv2 : (π' i).1 ≠ u₂.1 := fun eq => h2 (Subtype.ext eq)
              rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hv1 hv2]
      rw [hcomm]
      exact hlip u₁.1 u₂.1 (ofSigma ⟨v, π'⟩)
    rw [← Equiv.sum_comp eqSig, Fintype.sum_sigma]
    have hinner : ∀ v : V,
        ∑ π' : Fin k ↪ {x : V // x ≠ v},
          unifProb (Fin (k + 1) ↪ V) (ofSigma ⟨v, π'⟩) *
            Real.exp (t * (h (ofSigma ⟨v, π'⟩) - finExp (unifProb (Fin (k + 1) ↪ V)) h)) ≤
        unifProb V v * Real.exp (t * (g v - finExp (unifProb (Fin (k + 1) ↪ V)) h)) *
          Real.exp (t ^ 2 * ((k : ℝ) * β ^ 2) / 2) := by
      intro v
      have hfactor : ∀ π' : Fin k ↪ {x : V // x ≠ v},
          unifProb (Fin (k + 1) ↪ V) (ofSigma ⟨v, π'⟩) *
            Real.exp (t * (h (ofSigma ⟨v, π'⟩) - finExp (unifProb (Fin (k + 1) ↪ V)) h)) =
          (unifProb V v * Real.exp (t * (g v - finExp (unifProb (Fin (k + 1) ↪ V)) h))) *
          (unifProb (Fin k ↪ {x : V // x ≠ v}) π' * Real.exp (t * (h (ofSigma ⟨v, π'⟩) - g v))) := by
        intro π'
        rw [hprobEq v π']
        have hadd : t * (h (ofSigma ⟨v, π'⟩) - finExp (unifProb (Fin (k + 1) ↪ V)) h) =
            t * (g v - finExp (unifProb (Fin (k + 1) ↪ V)) h) + t * (h (ofSigma ⟨v, π'⟩) - g v) := by ring
        rw [hadd, Real.exp_add]; ring
      simp_rw [hfactor, ← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg ((unifProb_isDist (α := V)).1 v) (Real.exp_pos _).le)
      exact ih {x : V // x ≠ v} (hkleSub v) (fun π' => h (ofSigma ⟨v, π'⟩)) β hβ (hfibLip v) t
    calc ∑ v : V, ∑ π' : Fin k ↪ {x : V // x ≠ v},
          unifProb (Fin (k + 1) ↪ V) (eqSig ⟨v, π'⟩) *
            Real.exp (t * (h (eqSig ⟨v, π'⟩) - finExp (unifProb (Fin (k + 1) ↪ V)) h))
        ≤ ∑ v : V, unifProb V v * Real.exp (t * (g v - finExp (unifProb (Fin (k + 1) ↪ V)) h)) *
            Real.exp (t ^ 2 * ((k : ℝ) * β ^ 2) / 2) :=
          Finset.sum_le_sum (fun v _ => hinner v)
      _ = (∑ v : V, unifProb V v * Real.exp (t * (g v - ∑ v' : V, unifProb V v' * g v'))) *
            Real.exp (t ^ 2 * ((k : ℝ) * β ^ 2) / 2) := by
          rw [← Finset.sum_mul, hExpEq]
      _ ≤ Real.exp (t ^ 2 * β ^ 2 / 2) * Real.exp (t ^ 2 * ((k : ℝ) * β ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right
            (weighted_mgf_le_exp_sq_half (unifProb V) (unifProb_isDist (α := V)) g hβ hglip t)
            (Real.exp_pos _).le
      _ = Real.exp (t ^ 2 * (((k + 1 : ℕ) : ℝ) * β ^ 2) / 2) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

/-- Lemma 2.9 (Maurey concentration inequality for b-Lipschitz functions on S_n). -/
def claim_32 : Prop :=
  ∀ (n : ℕ) (f : Equiv.Perm (Fin n) → ℝ) (b : ℝ),
    0 ≤ b →
    (∀ (u v : Fin n) (σ : Equiv.Perm (Fin n)), |f ((Equiv.swap u v).trans σ) - f σ| ≤ b) →
    ∀ (a : ℝ), 0 ≤ a →
      let prob := unifProb (Equiv.Perm (Fin n))
      let E : Equiv.Perm (Fin n) → Prop := fun σ => a < |f σ - finExp prob f|
      letI := Classical.decPred E
      finProb prob E ≤ 2 * Real.exp (-(a ^ 2 / (2 * (n : ℝ) * b ^ 2)))

theorem prove_claim_32 : claim_32 := by
  intro n f b hb hlip a ha
  have hB : 0 ≤ (n : ℝ) * b ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg b)
  have hrew : 2 * (n : ℝ) * b ^ 2 = 2 * ((n : ℝ) * b ^ 2) := by ring
  rw [hrew]
  refine subgaussian_tail_bound (unifProb (Equiv.Perm (Fin n))) (unifProb_isDist) f hB ha ?_
  intro t
  let ePerm : Equiv.Perm (Fin n) ≃ (Fin n ↪ Fin n) :=
    { toFun := fun σ => σ.toEmbedding
      invFun := fun π => Equiv.ofBijective π (Finite.injective_iff_bijective.mp π.injective)
      left_inv := fun σ => by ext i; rfl
      right_inv := fun π => by ext i; rfl }
  have hcardEq : Fintype.card (Equiv.Perm (Fin n)) = Fintype.card (Fin n ↪ Fin n) :=
    Fintype.card_congr ePerm
  let h : (Fin n ↪ Fin n) → ℝ := fun π => f (ePerm.symm π)
  have hlip' : ∀ (u v : Fin n) (π : Fin n ↪ Fin n),
      |h (π.trans (Equiv.swap u v).toEmbedding) - h π| ≤ b := by
    intro u v π
    have hcomp : ePerm.symm (π.trans (Equiv.swap u v).toEmbedding) =
        (ePerm.symm π).trans (Equiv.swap u v) := by
      ext i; rfl
    -- Wait: in Equiv.trans, (σ.trans τ) x = τ (σ x), whereas hlip has ((swap u v).trans σ) x = σ (swap u v x)!
    -- Actually swap on the LEFT in composition (τ ∘ σ) IS (σ.trans τ)!
    -- Let's check: wait — in claim_36, (Equiv.swap u v).trans σ is σ ∘ (swap u v), whereas (τ ∘ σ) is σ.trans τ!
    -- Both are transpositions of σ (since σ ∘ (u v) = (σ u, σ v) ∘ σ)!!
    have hconj : (ePerm.symm π).trans (Equiv.swap u v) =
        (Equiv.swap ((ePerm.symm π).symm u) ((ePerm.symm π).symm v)).trans (ePerm.symm π) := by
      ext i
      simp only [Equiv.trans_apply]
      by_cases h1 : ePerm.symm π i = u
      · have hi : i = (ePerm.symm π).symm u := by rw [← h1, Equiv.symm_apply_apply]
        rw [h1, hi, Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.apply_symm_apply]
      · by_cases h2 : ePerm.symm π i = v
        · have hi : i = (ePerm.symm π).symm v := by rw [← h2, Equiv.symm_apply_apply]
          rw [h2, hi, Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.apply_symm_apply]
        · have hi1 : i ≠ (ePerm.symm π).symm u := fun eq => h1 (by rw [eq, Equiv.apply_symm_apply])
          have hi2 : i ≠ (ePerm.symm π).symm v := fun eq => h2 (by rw [eq, Equiv.apply_symm_apply])
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hi1 hi2]
    dsimp only [h]
    rw [hcomp, hconj]
    exact hlip ((ePerm.symm π).symm u) ((ePerm.symm π).symm v) (ePerm.symm π)
  have hExpEq : finExp (unifProb (Equiv.Perm (Fin n))) f =
      finExp (unifProb (Fin n ↪ Fin n)) h := by
    unfold finExp
    rw [← Equiv.sum_comp ePerm.symm]
    apply Finset.sum_congr rfl
    intro π _
    unfold unifProb; rw [hcardEq]
  rw [hExpEq, ← Equiv.sum_comp ePerm.symm]
  have hsumEq : ∑ π : Fin n ↪ Fin n,
      unifProb (Equiv.Perm (Fin n)) (ePerm.symm π) *
        Real.exp (t * (f (ePerm.symm π) - finExp (unifProb (Fin n ↪ Fin n)) h)) =
      ∑ π : Fin n ↪ Fin n,
        unifProb (Fin n ↪ Fin n) π * Real.exp (t * (h π - finExp (unifProb (Fin n ↪ Fin n)) h)) := by
    apply Finset.sum_congr rfl
    intro π _; unfold unifProb; rw [hcardEq]
  rw [hsumEq]
  exact inj_mgf_bound n (Fin n) (by simp) h b hb hlip' t

-- Lemma 2.11: B-varying functions on product of random injections Pi(a, a')

def IsInjProdLipschitz {n : ℕ} (a a' : Fin n → ℕ)
    (f : (∀ i : Fin n, Fin (a' i) ↪ Fin (a i)) → ℝ) (b : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ b i) ∧
  ∀ (i : Fin n) (u v : Fin (a i)) (π π' : ∀ j : Fin n, Fin (a' j) ↪ Fin (a j)),
    (∀ j, j ≠ i → π j = π' j) →
    π i = (π' i).trans (Equiv.swap u v).toEmbedding →
    |f π - f π'| ≤ b i

/-- Lemma 2.11 (concentration for B-varying functions on Pi(a, a')). -/
def claim_33 : Prop :=
  ∀ (n : ℕ) (a a' : Fin n → ℕ), (∀ i, 1 ≤ a' i ∧ a' i ≤ a i) →
    ∀ (f : (∀ i : Fin n, Fin (a' i) ↪ Fin (a i)) → ℝ) (b : Fin n → ℝ),
      IsInjProdLipschitz a a' f b →
      0 < ∑ i : Fin n, (a' i : ℝ) * (b i) ^ 2 →
      ∀ (t : ℝ), 0 ≤ t →
        let prob := prodProb (fun i => unifProb (Fin (a' i) ↪ Fin (a i)))
        let B := ∑ i : Fin n, (a' i : ℝ) * (b i) ^ 2
        let E : (∀ i : Fin n, Fin (a' i) ↪ Fin (a i)) → Prop := fun π => t < |f π - finExp prob f|
        letI := Classical.decPred E
        finProb prob E ≤ 2 * Real.exp (-(t ^ 2 / (2 * B)))

private lemma injProd_mgf_bound :
    ∀ (n : ℕ) (a a' : Fin n → ℕ), (∀ i, a' i ≤ a i) →
      ∀ (f : (∀ i : Fin n, Fin (a' i) ↪ Fin (a i)) → ℝ) (b : Fin n → ℝ),
        IsInjProdLipschitz a a' f b →
        ∀ lam : ℝ,
          ∑ π : (∀ i : Fin n, Fin (a' i) ↪ Fin (a i)),
            prodProb (fun i => unifProb (Fin (a' i) ↪ Fin (a i))) π *
              Real.exp (lam * (f π - finExp (prodProb (fun i => unifProb (Fin (a' i) ↪ Fin (a i)))) f)) ≤
            Real.exp (lam ^ 2 * (∑ i : Fin n, (a' i : ℝ) * (b i) ^ 2) / 2) := by
  intro n
  induction n with
  | zero =>
    intro a a' _ f b _ lam
    have huniq : ∀ π₁ π₂ : (∀ i : Fin 0, Fin (a' i) ↪ Fin (a i)), π₁ = π₂ :=
      fun π₁ π₂ => funext (fun i => i.elim0)
    have hp : ∀ i : Fin 0, IsFinProbDist (unifProb (Fin (a' i) ↪ Fin (a i))) := fun i => i.elim0
    have hprob := prodProb_isDist _ hp
    have hmean : ∀ π, f π = finExp (prodProb (fun i => unifProb (Fin (a' i) ↪ Fin (a i)))) f := by
      intro π
      unfold finExp
      have : ∑ π', prodProb (fun i => unifProb (Fin (a' i) ↪ Fin (a i))) π' * f π' =
          ∑ π', prodProb (fun i => unifProb (Fin (a' i) ↪ Fin (a i))) π' * f π :=
        Finset.sum_congr rfl (fun π' _ => by rw [huniq π' π])
      rw [this, ← Finset.sum_mul, hprob.2, one_mul]
    have hsum1 : ∑ π : (∀ i : Fin 0, Fin (a' i) ↪ Fin (a i)),
        prodProb (fun i => unifProb (Fin (a' i) ↪ Fin (a i))) π *
          Real.exp (lam * (f π - finExp (prodProb (fun i => unifProb (Fin (a' i) ↪ Fin (a i)))) f)) = 1 := by
      simp_rw [hmean, sub_self, mul_zero, Real.exp_zero, mul_one]
      exact hprob.2
    rw [hsum1]
    simp
  | succ n ih =>
    intro a a' ha' f b hlip lam
    let S : Fin (n + 1) → Type := fun i => Fin (a' i) ↪ Fin (a i)
    have hneS : ∀ i : Fin (n + 1), Nonempty (S i) := fun i =>
      ⟨⟨fun k => ⟨k.1, lt_of_lt_of_le k.2 (ha' i)⟩,
        fun j₁ j₂ hj => Fin.ext (congrArg (Fin.val : Fin (a i) → ℕ) hj)⟩⟩
    have hp : ∀ i : Fin (n + 1), IsFinProbDist (unifProb (S i)) := fun i =>
      letI : Nonempty (S i) := hneS i
      unifProb_isDist
    let eCons : S 0 × (∀ i : Fin n, S i.succ) ≃ (∀ i : Fin (n + 1), S i) :=
      { toFun := fun p i => Fin.cases p.1 p.2 i
        invFun := fun s => (s 0, fun i => s i.succ)
        left_inv := fun ⟨x₀, s'⟩ => by ext <;> rfl
        right_inv := fun s => by funext i; cases i using Fin.cases <;> rfl }
    let pTail : ∀ i : Fin n, S i.succ → ℝ := fun i => unifProb (S i.succ)
    have hpTail : ∀ i : Fin n, IsFinProbDist (pTail i) := fun i => hp i.succ
    let g : S 0 → ℝ := fun x₀ =>
      finExp (prodProb pTail) (fun s' => f (eCons (x₀, s')))
    have hprobSplit : ∀ (x₀ : S 0) (s' : ∀ i : Fin n, S i.succ),
        prodProb (fun i => unifProb (S i)) (eCons (x₀, s')) = unifProb (S 0) x₀ * prodProb pTail s' := by
      intro x₀ s'
      unfold prodProb pTail
      rw [Fin.prod_univ_succ]
      rfl
    have hExpEq : finExp (prodProb (fun i => unifProb (S i))) f =
        finExp (unifProb (S 0)) g := by
      unfold finExp
      rw [← Equiv.sum_comp eCons, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x₀ _
      dsimp only [g, finExp]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s' _
      rw [hprobSplit x₀ s', mul_assoc]
    have hglip : ∀ (u v : Fin (a 0)) (x₀ : S 0),
        |g (x₀.trans (Equiv.swap u v).toEmbedding) - g x₀| ≤ b 0 := by
      intro u v x₀
      dsimp only [g, finExp]
      rw [← Finset.sum_sub_distrib]
      have hptDist := prodProb_isDist pTail hpTail
      calc |∑ s', (prodProb pTail s' * f (eCons (x₀.trans (Equiv.swap u v).toEmbedding, s')) -
            prodProb pTail s' * f (eCons (x₀, s')))|
          ≤ ∑ s', |prodProb pTail s' * (f (eCons (x₀.trans (Equiv.swap u v).toEmbedding, s')) -
              f (eCons (x₀, s')))| := by
            have := Finset.abs_sum_le_sum_abs
              (fun s' => prodProb pTail s' * (f (eCons (x₀.trans (Equiv.swap u v).toEmbedding, s')) -
                f (eCons (x₀, s')))) Finset.univ
            simpa [mul_sub] using this
        _ = ∑ s', prodProb pTail s' * |f (eCons (x₀.trans (Equiv.swap u v).toEmbedding, s')) -
              f (eCons (x₀, s'))| := by
            apply Finset.sum_congr rfl; intro s' _; rw [abs_mul, abs_of_nonneg (hptDist.1 s')]
        _ ≤ ∑ s', prodProb pTail s' * b 0 := by
            apply Finset.sum_le_sum
            intro s' _
            apply mul_le_mul_of_nonneg_left _ (hptDist.1 s')
            apply hlip.2 0 u v (eCons (x₀.trans (Equiv.swap u v).toEmbedding, s')) (eCons (x₀, s'))
            · intro j hj
              cases j using Fin.cases with
              | zero => exact absurd rfl hj
              | succ k => simp [eCons]
            · simp [eCons]
        _ = b 0 := by rw [← Finset.sum_mul, hptDist.2, one_mul]
    have htailLip : ∀ x₀ : S 0,
        IsInjProdLipschitz (fun i => a i.succ) (fun i => a' i.succ)
          (fun s' => f (eCons (x₀, s'))) (fun i => b i.succ) := by
      intro x₀
      refine ⟨fun i => hlip.1 i.succ, ?_⟩
      intro i u v s₁ s₂ hEq hswap
      apply hlip.2 i.succ u v (eCons (x₀, s₁)) (eCons (x₀, s₂))
      · intro j hj
        cases j using Fin.cases with
        | zero => simp [eCons]
        | succ k =>
          have hki : k ≠ i := fun h => hj (by rw [h])
          simpa [eCons] using hEq k hki
      · simpa [eCons] using hswap
    rw [← Equiv.sum_comp eCons, Fintype.sum_prod_type]
    have hinner : ∀ x₀ : S 0,
        ∑ s' : (∀ i : Fin n, S i.succ),
          prodProb (fun i => unifProb (S i)) (eCons (x₀, s')) *
            Real.exp (lam * (f (eCons (x₀, s')) - finExp (prodProb (fun i => unifProb (S i))) f)) ≤
        unifProb (S 0) x₀ * Real.exp (lam * (g x₀ - finExp (prodProb (fun i => unifProb (S i))) f)) *
          Real.exp (lam ^ 2 * (∑ i : Fin n, (a' i.succ : ℝ) * (b i.succ) ^ 2) / 2) := by
      intro x₀
      have hfactor : ∀ s' : (∀ i : Fin n, S i.succ),
          prodProb (fun i => unifProb (S i)) (eCons (x₀, s')) *
            Real.exp (lam * (f (eCons (x₀, s')) - finExp (prodProb (fun i => unifProb (S i))) f)) =
          (unifProb (S 0) x₀ * Real.exp (lam * (g x₀ - finExp (prodProb (fun i => unifProb (S i))) f))) *
          (prodProb pTail s' * Real.exp (lam * (f (eCons (x₀, s')) - g x₀))) := by
        intro s'
        rw [hprobSplit x₀ s']
        have hadd : lam * (f (eCons (x₀, s')) - finExp (prodProb (fun i => unifProb (S i))) f) =
            lam * (g x₀ - finExp (prodProb (fun i => unifProb (S i))) f) +
            lam * (f (eCons (x₀, s')) - g x₀) := by ring
        rw [hadd, Real.exp_add]; ring
      simp_rw [hfactor, ← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg ((hp 0).1 x₀) (Real.exp_pos _).le)
      exact ih (fun i => a i.succ) (fun i => a' i.succ) (fun i => ha' i.succ)
        (fun s' => f (eCons (x₀, s'))) (fun i => b i.succ) (htailLip x₀) lam
    calc ∑ x₀ : S 0, ∑ s' : (∀ i : Fin n, S i.succ),
          prodProb (fun i => unifProb (S i)) (eCons (x₀, s')) *
            Real.exp (lam * (f (eCons (x₀, s')) - finExp (prodProb (fun i => unifProb (S i))) f))
        ≤ ∑ x₀ : S 0, unifProb (S 0) x₀ *
            Real.exp (lam * (g x₀ - finExp (prodProb (fun i => unifProb (S i))) f)) *
            Real.exp (lam ^ 2 * (∑ i : Fin n, (a' i.succ : ℝ) * (b i.succ) ^ 2) / 2) :=
          Finset.sum_le_sum (fun x₀ _ => hinner x₀)
      _ = (∑ x₀ : S 0, unifProb (S 0) x₀ * Real.exp (lam * (g x₀ - finExp (unifProb (S 0)) g))) *
            Real.exp (lam ^ 2 * (∑ i : Fin n, (a' i.succ : ℝ) * (b i.succ) ^ 2) / 2) := by
          rw [← Finset.sum_mul, hExpEq]
      _ ≤ Real.exp (lam ^ 2 * ((a' 0 : ℝ) * (b 0) ^ 2) / 2) *
            Real.exp (lam ^ 2 * (∑ i : Fin n, (a' i.succ : ℝ) * (b i.succ) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right
            (inj_mgf_bound (a' 0) (Fin (a 0)) (by simpa using ha' 0) g (b 0) (hlip.1 0) hglip lam)
            (Real.exp_pos _).le
      _ = Real.exp (lam ^ 2 * (∑ i : Fin (n + 1), (a' i : ℝ) * (b i) ^ 2) / 2) := by
          rw [← Real.exp_add, Fin.sum_univ_succ]; congr 1; ring

theorem prove_claim_33 : claim_33 := by
  intro n a a' ha' f b hlip _hBpos t ht
  have ha'_le : ∀ i, a' i ≤ a i := fun i => (ha' i).2
  have hne : ∀ i : Fin n, Nonempty (Fin (a' i) ↪ Fin (a i)) := fun i =>
    ⟨⟨fun k => ⟨k.1, lt_of_lt_of_le k.2 (ha'_le i)⟩,
      fun j₁ j₂ hj => Fin.ext (congrArg (Fin.val : Fin (a i) → ℕ) hj)⟩⟩
  have hp : ∀ i : Fin n, IsFinProbDist (unifProb (Fin (a' i) ↪ Fin (a i))) := fun i =>
    letI : Nonempty (Fin (a' i) ↪ Fin (a i)) := hne i
    unifProb_isDist
  exact subgaussian_tail_bound
    (prodProb (fun i => unifProb (Fin (a' i) ↪ Fin (a i))))
    (prodProb_isDist _ hp) f
    (Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg (b i))))
    ht (injProd_mgf_bound n a a' ha'_le f b hlip)

end Audit.A3442
