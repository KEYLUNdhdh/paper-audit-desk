import Mathlib

set_option autoImplicit false

namespace Audit.A2686

noncomputable def ecount {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) : ℕ :=
  Nat.card {p : Fin n × Fin n // p.1 < p.2 ∧ p.1 ∈ s ∧ p.2 ∈ s ∧ G.Adj p.1 p.2}

def k4free {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ s : Finset (Fin n), s.card = 4 → ¬ G.IsClique (s : Set (Fin n))

def indepLt {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) : Prop :=
  ∀ s : Finset (Fin n), G.IsIndepSet (s : Set (Fin n)) → s.card < t

def hermSigma {K : Type*} [Field K] (e : ℕ) (x y : Fin 3 → K) : K :=
  ∑ i, x i * (y i) ^ e

theorem prod_mono_aux {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa (h1 a (Finset.mem_insert_self a s))
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hfnn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul (h1 a (Finset.mem_insert_self a s)) ih' hfnn hga

def claim_1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ T0 : ℕ, 3 ≤ T0 ∧ ∀ t : ℕ, T0 ≤ t → ∀ n : ℕ,
    (n : ℝ) < c * (t : ℝ) ^ 3 / (Real.log (t : ℝ)) ^ 4 →
    ∃ G : SimpleGraph (Fin n), k4free G ∧ indepLt G t

def claim_2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ c : ℝ, 0 < c ∧ ∃ T0 : ℕ, 3 ≤ T0 ∧ ∀ t : ℕ, T0 ≤ t → ∀ n : ℕ,
    (n : ℝ) < c * (t : ℝ) ^ (2 * k - 1) / (Real.log (t : ℝ)) ^ (6 * (k - 1)) →
    ∃ f : Fin n → Fin n → Fin k,
      (∀ a b, f a b = f b a) ∧
      (∀ s : Finset (Fin n), s.card = 4 → ∀ i : Fin k, i.val < k - 1 →
        ¬ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → f a b = i) ∧
      (∀ s : Finset (Fin n), s.card = t → ∀ i : Fin k, i.val = k - 1 →
        ¬ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → f a b = i)

def claim_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Fintype K] (k : ℕ)
    (a b c : Fin 3 → K), LinearIndependent K ![a, b, c] →
    hermSigma (p ^ k) a a = 0 → hermSigma (p ^ k) b b = 0 → hermSigma (p ^ k) c c = 0 →
    hermSigma (p ^ k) (a + b) (a + b) = 0 → hermSigma (p ^ k) (a + c) (a + c) = 0 →
    hermSigma (p ^ k) (a + b + c) (a + b + c) = 0 → False

def claim_4 : Prop :=
  ∀ q : ℕ, IsPrimePow q → 2 ^ 40 ≤ q →
    ∃ G : SimpleGraph (Fin (q ^ 2 * (q ^ 2 - q + 1))), k4free G ∧
      ∀ s : Finset (Fin (q ^ 2 * (q ^ 2 - q + 1))), 2 ^ 24 * q ^ 2 ≤ s.card →
        (s.card : ℝ) ^ 2 / (256 * (q : ℝ)) ≤ (ecount G s : ℝ)

def claim_5 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (ℱ : MeasureTheory.Filtration ℕ inferInstance)
    (Z : ℕ → Ω → ℝ), MeasureTheory.Martingale Z ℱ μ →
    (∀ i, MeasureTheory.Integrable (Z i) μ) →
    (∀ ω₁ ω₂, Z 0 ω₁ = Z 0 ω₂) →
    ∀ (lam : ℝ) (c : ℕ → ℝ) (k : ℕ), 0 ≤ lam → (∀ i, 0 < c i) →
    (∀ ω i, i < k → |Z (i + 1) ω - Z i ω| ≤ c (i + 1)) →
    μ {ω | Z k ω - Z 0 ω ≤ -lam} ≤
      ENNReal.ofReal (Real.exp (-(2 * lam ^ 2 / ∑ i ∈ Finset.range k, (c (i + 1)) ^ 2)))

def claim_6 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (r R t : ℕ) (α : ℝ),
    0 ≤ α → α ≤ 1 →
    Real.exp (-α * (r : ℝ)) * (n : ℝ) ≤ (R : ℝ) →
    (∀ s : Finset (Fin n), R ≤ s.card → α * (s.card : ℝ) ^ 2 ≤ 2 * (ecount G s : ℝ)) →
    r ≤ t →
    Nat.card {s : Finset (Fin n) // s.card = t ∧ G.IsIndepSet (s : Set (Fin n))}
      ≤ Nat.choose n r * Nat.choose R (t - r)

def claim_7 : Prop :=
  ∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧ ∃ T0 : ℕ, 3 ≤ T0 ∧ ∀ t : ℕ, T0 ≤ t →
    (∀ n : ℕ, (n : ℝ) < c1 * (t : ℝ) ^ 3 / (Real.log (t : ℝ)) ^ 2 →
      ∃ G : SimpleGraph (Fin n), k4free G ∧ indepLt G t) ∧
    (∀ n : ℕ, c2 * (t : ℝ) ^ 3 / (Real.log (t : ℝ)) ^ 2 < (n : ℝ) →
      ∀ G : SimpleGraph (Fin n),
        (∃ s : Finset (Fin n), s.card = 4 ∧ G.IsClique (s : Set (Fin n))) ∨
        (∃ s : Finset (Fin n), s.card = t ∧ G.IsIndepSet (s : Set (Fin n))))

def claim_8 : Prop :=
  ∀ N : ℕ, N ≠ 0 → ∃ q : ℕ, q.Prime ∧ N < q ∧ q ≤ 2 * N

def claim_9 : Prop :=
  ∀ q : ℕ, 2 ≤ q → ((q : ℚ) ^ 4) / 2 + (q : ℚ) ≤ (q : ℚ) ^ 2 * ((q : ℚ) ^ 2 - (q : ℚ) + 1)

def claim_10 : Prop :=
  ∀ x y : ℕ, 1 ≤ y → y ≤ x → ((x.choose y : ℕ) : ℝ) ≤ (4 * (x : ℝ) / (y : ℝ)) ^ y

def claim_11 : Prop :=
  ∀ N t : ℕ, 0 < t → t ≤ N → ((N : ℝ) / (t : ℝ)) ^ t ≤ ((N.choose t : ℕ) : ℝ)

def claim_12 : Prop :=
  ∀ t : ℕ, ((t : ℝ) / Real.exp 1) ^ t ≤ (t.factorial : ℝ)

def claim_13 : Prop :=
  ∀ q : ℕ, 2 ≤ q →
    ((2 ^ 24 * (q : ℚ) ^ 2) ^ 2) / (64 * (q : ℚ)) ≤
    (((q : ℚ) - 1) * (2 ^ 24 * (q : ℚ) ^ 2) - (q : ℚ) ^ 3 - 1) *
    (((q : ℚ) - 1) * (2 ^ 24 * (q : ℚ) ^ 2) - (q : ℚ) ^ 3 - 1 - ((q : ℚ) ^ 3 + 1)) / 8

def claim_14 : Prop :=
  ∀ q mm Mm : ℝ, 2 ≤ q → mm = 2 ^ 24 * q ^ 2 →
    ((q - 1) * mm - (q ^ 3 + 1)) / 2 ≤ Mm * Real.sqrt (2 * mm) →
    q * Real.sqrt mm / 8 ≤ Mm

def claim_15 : Prop :=
  ∀ q n : ℝ, 0 < q → 0 ≤ n →
    Real.exp (-((1 / (256 * q)) * (1024 * q * Real.log q))) * n ≤ (q ^ 4)⁻¹ * n

def claim_16 : Prop :=
  ∀ (ι : Type) (s : Finset ι) (d : ι → ℕ) (L : ℕ), 0 < s.card →
    (∑ x ∈ s, (d x).choose 2) ≤ L.choose 2 →
    (L : ℝ) ^ 2 ≥ (∑ x ∈ s, (d x : ℝ)) * ((∑ x ∈ s, (d x : ℝ)) / (s.card : ℝ) - 1)

def claim_17 : Prop :=
  ∀ q eS : ℝ, 0 < q → (2 ^ 24 * q ^ 2) ^ 2 / (64 * q) ≤ eS → 2 ^ 40 * q ^ 3 ≤ eS / 4

def claim_18 : Prop :=
  ∀ q : ℝ, 1 < q →
    q ^ ((1024 * q * Real.log q) * 4) ≤ Real.exp (2 ^ 29 * q * (Real.log q) ^ 2)
    ∧ Real.exp (2 ^ 29 * q * (Real.log q) ^ 2) ≤ (2 : ℝ) ^ (2 ^ 30 * q * (Real.log q) ^ 2)

theorem prove_claim_3 : claim_3 := by
  intro p hp K _ _ _ k a b c hli h_aa h_bb h_cc h_ab h_ac h_abc
  have hσL : ∀ x y z : Fin 3 → K, hermSigma (p ^ k) (x + y) z
      = hermSigma (p ^ k) x z + hermSigma (p ^ k) y z := by
    intro x y z
    simp [hermSigma, Finset.sum_add_distrib, add_mul]
  have hσR : ∀ x y z : Fin 3 → K, hermSigma (p ^ k) x (y + z)
      = hermSigma (p ^ k) x y + hermSigma (p ^ k) x z := by
    intro x y z
    simp [hermSigma, Finset.sum_add_distrib, mul_add, add_pow_char_pow]
  have hab : hermSigma (p ^ k) a b + hermSigma (p ^ k) b a = 0 := by
    have h := h_ab
    simp only [hσL, hσR, h_aa, h_bb] at h
    linear_combination h
  have hac : hermSigma (p ^ k) a c + hermSigma (p ^ k) c a = 0 := by
    have h := h_ac
    simp only [hσL, hσR, h_aa, h_cc] at h
    linear_combination h
  have hbc : hermSigma (p ^ k) b c + hermSigma (p ^ k) c b = 0 := by
    have h := h_abc
    simp only [hσL, hσR, h_aa, h_bb, h_cc] at h
    linear_combination h - hab - hac
  have hφinj : Function.Injective (⇑(iterateFrobenius K p k)) := RingHom.injective _
  set φe : K ≃+* K := RingEquiv.ofBijective (iterateFrobenius K p k)
    ⟨hφinj, Finite.surjective_of_injective hφinj⟩ with hφe
  have hφe_apply : ∀ x : K, φe x = x ^ (p ^ k) := fun x => iterateFrobenius_def p k x
  have hli_pow : LinearIndependent K (fun i => fun j => (![a, b, c] i j) ^ (p ^ k)) := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg j
    have hg2 : ∑ i, (φe.symm (g i)) • ![a, b, c] i = 0 := by
      funext t
      have ht0 : ∑ i, g i * ((![a, b, c] i t) ^ (p ^ k)) = 0 := by
        have ht := congrFun hg t
        simpa [Finset.sum_apply] using ht
      have hψsum := congrArg (fun z : K => φe.symm z) ht0
      rw [map_sum] at hψsum
      simp only [map_mul, map_zero] at hψsum
      have hrow : ∀ i, φe.symm ((![a, b, c] i t) ^ (p ^ k)) = ![a, b, c] i t := by
        intro i
        rw [← hφe_apply, RingEquiv.symm_apply_apply]
      simp only [hrow] at hψsum
      simpa [Finset.sum_apply] using hψsum
    have hψj := hli (fun i => φe.symm (g i)) hg2 j
    have h := congrArg (fun z : K => φe z) hψj
    simpa using h
  have det_ne_of_li : ∀ M : Matrix (Fin 3) (Fin 3) K,
      LinearIndependent K (fun i => M i) → M.det ≠ 0 := by
    intro M hM hd
    obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := M.transpose)).mpr (by
      rw [Matrix.det_transpose]; exact hd)
    have hsum : ∑ j, v j • (fun i => M j i) = 0 := by
      funext i
      have hi := congrFun hv i
      have h1 : (∑ j, v j • (fun i => M j i)) i = ∑ j, M j i * v j := by
        simp [Finset.sum_apply, mul_comm]
      rw [h1]
      exact hi
    apply hv0
    funext i
    exact (Fintype.linearIndependent_iff.mp hM) v hsum i
  set A : Matrix (Fin 3) (Fin 3) K := Matrix.of ![a, b, c] with hAdef
  set B : Matrix (Fin 3) (Fin 3) K := Matrix.of (fun i j => (![a, b, c] j i) ^ (p ^ k)) with hBdef
  have hdetA : A.det ≠ 0 := det_ne_of_li A hli
  have hdetB : B.det ≠ 0 := by
    have h := det_ne_of_li B.transpose hli_pow
    rwa [Matrix.det_transpose] at h
  have hentry : ∀ i j, (A * B) i j = hermSigma (p ^ k) (![a, b, c] i) (![a, b, c] j) := by
    intro i j
    show (∑ t, (![a, b, c] i t) * ((![a, b, c] j t) ^ (p ^ k)))
      = hermSigma (p ^ k) (![a, b, c] i) (![a, b, c] j)
    rfl
  have e00 : (A * B) 0 0 = 0 := by rw [hentry]; simp [h_aa]
  have e11 : (A * B) 1 1 = 0 := by rw [hentry]; simp [h_bb]
  have e22 : (A * B) 2 2 = 0 := by rw [hentry]; simp [h_cc]
  have e01 : (A * B) 0 1 = hermSigma (p ^ k) a b := by rw [hentry]; simp
  have e02 : (A * B) 0 2 = hermSigma (p ^ k) a c := by rw [hentry]; simp
  have e10 : (A * B) 1 0 = hermSigma (p ^ k) b a := by rw [hentry]; simp
  have e12 : (A * B) 1 2 = hermSigma (p ^ k) b c := by rw [hentry]; simp
  have e20 : (A * B) 2 0 = hermSigma (p ^ k) c a := by rw [hentry]; simp
  have e21 : (A * B) 2 1 = hermSigma (p ^ k) c b := by rw [hentry]; simp
  have hba : hermSigma (p ^ k) b a = -hermSigma (p ^ k) a b := by linear_combination hab
  have hca : hermSigma (p ^ k) c a = -hermSigma (p ^ k) a c := by linear_combination hac
  have hcb : hermSigma (p ^ k) c b = -hermSigma (p ^ k) b c := by linear_combination hbc
  have hdet0 : (A * B).det = 0 := by
    rw [Matrix.det_fin_three, e00, e11, e22, e01, e02, e10, e12, e20, e21, hba, hca, hcb]
    ring
  have hdetne : (A * B).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hdetA hdetB
  exact hdetne hdet0

theorem prove_claim_8 : claim_8 := by
  intro N hN
  exact Nat.bertrand N hN

theorem prove_claim_9 : claim_9 := by
  intro q hq
  have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  nlinarith [sq_nonneg ((q : ℚ) - 1), mul_nonneg (sq_nonneg (q : ℚ))
    (show (0:ℚ) ≤ (q : ℚ) - 2 by linarith),
    mul_nonneg (show (0:ℚ) ≤ (q : ℚ) by linarith) (sq_nonneg ((q : ℚ) - 1))]

theorem prove_claim_10 : claim_10 := by
  intro x y hy1 hyx
  have hypos : (0:ℝ) < (y : ℝ) := by exact_mod_cast hy1
  have hfact : (0:ℝ) < (y.factorial : ℝ) := by positivity
  have h1 : ((x.choose y : ℕ) : ℝ) ≤ (x : ℝ) ^ y / (y.factorial : ℝ) :=
    Nat.choose_le_pow_div y x
  have h2 : (y : ℝ) ^ y / (y.factorial : ℝ) ≤ Real.exp (y : ℝ) :=
    Real.pow_div_factorial_le_exp (y : ℝ) (by positivity) y
  have hexp : Real.exp (y : ℝ) ≤ (4 : ℝ) ^ y := by
    have he : Real.exp (1 : ℝ) ≤ 4 := by
      have h9 := Real.exp_one_lt_d9
      linarith
    calc Real.exp (y : ℝ) = (Real.exp 1) ^ y := by
          rw [← Real.exp_nat_mul]
          congr 1
          simp
      _ ≤ (4 : ℝ) ^ y := pow_le_pow_left₀ (Real.exp_pos 1).le he y
  have h3 : (x : ℝ) ^ y / (y.factorial : ℝ) ≤ (4 * (x : ℝ) / (y : ℝ)) ^ y := by
    have h4 : (4 * (x : ℝ) / (y : ℝ)) ^ y = (4 : ℝ) ^ y * ((x : ℝ) ^ y / (y : ℝ) ^ y) := by
      rw [div_pow, mul_pow, mul_div_assoc]
    rw [h4]
    have h5 : (x : ℝ) ^ y / (y.factorial : ℝ)
        = ((x : ℝ) ^ y / (y : ℝ) ^ y) * ((y : ℝ) ^ y / (y.factorial : ℝ)) := by
      field_simp
    rw [h5]
    have hnonneg : (0:ℝ) ≤ (x : ℝ) ^ y / (y : ℝ) ^ y := by positivity
    calc ((x : ℝ) ^ y / (y : ℝ) ^ y) * ((y : ℝ) ^ y / (y.factorial : ℝ))
        ≤ ((x : ℝ) ^ y / (y : ℝ) ^ y) * Real.exp (y : ℝ) :=
          mul_le_mul_of_nonneg_left h2 hnonneg
      _ ≤ ((x : ℝ) ^ y / (y : ℝ) ^ y) * (4 : ℝ) ^ y :=
          mul_le_mul_of_nonneg_left hexp hnonneg
      _ = (4 : ℝ) ^ y * ((x : ℝ) ^ y / (y : ℝ) ^ y) := by ring
  exact le_trans h1 h3

theorem prove_claim_11 : claim_11 := by
  intro N t ht0 htN
  have htpos : (0:ℝ) < (t : ℝ) := by exact_mod_cast ht0
  have hC1 : ((N.choose t : ℕ) : ℝ) * (t.factorial : ℝ)
      = ∏ i ∈ Finset.range t, ((N : ℝ) - (i : ℝ)) := by
    have hcast : ((N.descFactorial t : ℕ) : ℝ) = ∏ i ∈ Finset.range t, ((N : ℝ) - (i : ℝ)) := by
      rw [Nat.descFactorial_eq_prod_range]
      push_cast
      apply Finset.prod_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hle : i ≤ N := by omega
      rw [Nat.cast_sub hle]
    have h2 : ((t.factorial * N.choose t : ℕ) : ℝ)
        = ∏ i ∈ Finset.range t, ((N : ℝ) - (i : ℝ)) := by
      have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.descFactorial_eq_factorial_mul_choose N t)
      rw [hcast] at h
      exact h.symm
    push_cast at h2
    rw [mul_comm] at h2
    exact h2
  have hfactR : (t.factorial : ℝ) = ∏ i ∈ Finset.range t, ((t : ℝ) - (i : ℝ)) := by
    have h1 : ∏ i ∈ Finset.range t, ((t : ℝ) - (i : ℝ))
        = ∏ i ∈ Finset.range t, ((i : ℝ) + 1) := by
      rw [← Finset.prod_range_reflect (fun i => (t : ℝ) - (i : ℝ)) t]
      apply Finset.prod_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [Nat.cast_sub (by omega : i ≤ t - 1), Nat.cast_sub (by omega : 1 ≤ t)]
      push_cast
      ring
    rw [h1]
    have h2 : (t.factorial : ℝ) = ((∏ i ∈ Finset.range t, (i + 1) : ℕ) : ℝ) := by
      rw [Nat.factorial_eq_prod_range_add_one]
    rw [h2]
    push_cast
    apply Finset.prod_congr rfl
    intro i hi
    ring
  have hprod : ∏ i ∈ Finset.range t, (((N : ℝ) - (i : ℝ)) / ((t : ℝ) - (i : ℝ)))
      = ((N.choose t : ℕ) : ℝ) := by
    rw [Finset.prod_div_distrib, ← hC1, ← hfactR]
    exact mul_div_cancel_right₀ _ (by positivity : ((t.factorial : ℝ)) ≠ 0)
  rw [← hprod]
  have hle : ∏ _i ∈ Finset.range t, ((N : ℝ) / (t : ℝ))
      ≤ ∏ i ∈ Finset.range t, (((N : ℝ) - (i : ℝ)) / ((t : ℝ) - (i : ℝ))) := by
    apply prod_mono_aux
    · intro i hi
      positivity
    · intro i hi
      rw [Finset.mem_range] at hi
      have hlt : (i : ℝ) < (t : ℝ) := by exact_mod_cast hi
      have hden : (0:ℝ) < (t : ℝ) - (i : ℝ) := by linarith
      rw [div_le_iff₀ htpos, div_mul_eq_mul_div, le_div_iff₀ hden]
      have hNi : (0:ℝ) ≤ (N : ℝ) - (t : ℝ) := by
        have htn : (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast htN
        linarith
      have hnn : (0:ℝ) ≤ (i : ℝ) := by positivity
      nlinarith [mul_nonneg hnn hNi]
  rwa [Finset.prod_const, Finset.card_range] at hle

theorem prove_claim_12 : claim_12 := by
  intro t
  have h := Real.pow_div_factorial_le_exp (t : ℝ) (by positivity) t
  have hexp : Real.exp (t : ℝ) = (Real.exp 1) ^ t := by
    rw [← Real.exp_nat_mul]
    congr 1
    simp
  rw [hexp] at h
  have hpos : (0:ℝ) < (Real.exp 1) ^ t := by positivity
  rw [div_pow, div_le_iff₀ hpos]
  have hle := (div_le_iff₀ (show (0:ℝ) < (t.factorial : ℝ) by positivity)).mp h
  calc (t : ℝ) ^ t ≤ (Real.exp 1) ^ t * (t.factorial : ℝ) := hle
    _ = (t.factorial : ℝ) * (Real.exp 1) ^ t := by ring

theorem prove_claim_13 : claim_13 := by
  intro q hq
  have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  set m : ℚ := 2 ^ 24 * (q : ℚ) ^ 2 with hm
  have hmpos : (0:ℚ) < m := by positivity
  have hq1 : (0:ℚ) ≤ (q : ℚ) - 1 := by linarith
  have hA : ((q : ℚ) - 1) * m / 2 ≤ ((q : ℚ) - 1) * m - (q : ℚ) ^ 3 - 1 := by
    rw [hm]
    nlinarith [sq_nonneg ((q : ℚ) - 2),
      mul_nonneg (sq_nonneg (q : ℚ)) (show (0:ℚ) ≤ (q : ℚ) - 2 by linarith)]
  have hB : ((q : ℚ) - 1) * m / 4
      ≤ ((q : ℚ) - 1) * m - (q : ℚ) ^ 3 - 1 - ((q : ℚ) ^ 3 + 1) := by
    rw [hm]
    nlinarith [sq_nonneg ((q : ℚ) - 2),
      mul_nonneg (sq_nonneg (q : ℚ)) (show (0:ℚ) ≤ (q : ℚ) - 2 by linarith)]
  have hA0 : (0:ℚ) ≤ ((q : ℚ) - 1) * m / 2 := div_nonneg (mul_nonneg hq1 hmpos.le) (by norm_num)
  have hB0 : (0:ℚ) ≤ ((q : ℚ) - 1) * m / 4 := div_nonneg (mul_nonneg hq1 hmpos.le) (by norm_num)
  have hprod : (((q : ℚ) - 1) * m / 2) * (((q : ℚ) - 1) * m / 4)
      ≤ (((q : ℚ) - 1) * m - (q : ℚ) ^ 3 - 1)
        * (((q : ℚ) - 1) * m - (q : ℚ) ^ 3 - 1 - ((q : ℚ) ^ 3 + 1)) :=
    mul_le_mul hA hB hB0 (by linarith [hA, hA0])
  have hfinal : (m ^ 2) / (64 * (q : ℚ))
      ≤ (((q : ℚ) - 1) * m / 2) * (((q : ℚ) - 1) * m / 4) / 8 := by
    rw [hm]
    have hqpos : (0:ℚ) < (q : ℚ) := by linarith
    rw [div_le_iff₀ (by positivity : (0:ℚ) < 64 * (q : ℚ))]
    nlinarith [sq_nonneg ((q : ℚ) - 1),
      mul_nonneg (sq_nonneg ((q : ℚ) - 1)) (show (0:ℚ) ≤ (q : ℚ) by linarith), sq_nonneg (q : ℚ)]
  calc (m ^ 2) / (64 * (q : ℚ))
      ≤ (((q : ℚ) - 1) * m / 2) * (((q : ℚ) - 1) * m / 4) / 8 := hfinal
    _ ≤ (((q : ℚ) - 1) * m - (q : ℚ) ^ 3 - 1)
        * (((q : ℚ) - 1) * m - (q : ℚ) ^ 3 - 1 - ((q : ℚ) ^ 3 + 1)) / 8 :=
        div_le_div_of_nonneg_right hprod (by norm_num)

theorem prove_claim_14 : claim_14 := by
  intro q mm Mm hq hmm hle
  have hmmpos : (0:ℝ) < mm := by rw [hmm]; positivity
  have hsqrtpos : (0:ℝ) < Real.sqrt (2 * mm) := by positivity
  suffices h : q * Real.sqrt mm / 8 * Real.sqrt (2 * mm) ≤ Mm * Real.sqrt (2 * mm) from
    le_of_mul_le_mul_right h hsqrtpos
  have hsucc : Real.sqrt mm * Real.sqrt (2 * mm) = Real.sqrt 2 * mm := by
    rw [← Real.sqrt_mul hmmpos.le]
    have e1 : mm * (2 * mm) = 2 * mm ^ 2 := by ring
    rw [e1, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_sq hmmpos.le]
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hstep : q * Real.sqrt mm / 8 * Real.sqrt (2 * mm)
      ≤ ((q - 1) * mm - (q ^ 3 + 1)) / 2 := by
    have e2 : q * Real.sqrt mm / 8 * Real.sqrt (2 * mm) = q * Real.sqrt 2 * mm / 8 := by
      rw [show q * Real.sqrt mm / 8 * Real.sqrt (2 * mm)
          = q / 8 * (Real.sqrt mm * Real.sqrt (2 * mm)) by ring, hsucc]
      ring
    rw [e2]
    have h3 : q * Real.sqrt 2 * mm / 8 ≤ q * (3 / 2) * mm / 8 := by
      apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 8)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt2 (by linarith)) hmmpos.le
    refine le_trans h3 ?_
    rw [hmm]
    nlinarith [sq_nonneg (q - 2),
      mul_nonneg (sq_nonneg q) (show (0:ℝ) ≤ q - 2 by linarith), sq_nonneg q]
  exact le_trans hstep hle

theorem prove_claim_15 : claim_15 := by
  intro q n hq hn
  have h1 : (1 / (256 * q)) * (1024 * q * Real.log q) = 4 * Real.log q := by
    field_simp
    ring
  have e1 : Real.exp (4 * Real.log q) = q ^ 4 := by
    have h4 : (4 : ℝ) * Real.log q = ((4 : ℕ) : ℝ) * Real.log q := by norm_num
    rw [h4, Real.exp_nat_mul, Real.exp_log hq]
  rw [h1, Real.exp_neg, e1]

theorem prove_claim_16 : claim_16 := by
  intro ι s d L hk hle
  have hcast2 : ∀ n : ℕ, ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.choose_succ_succ, Nat.cast_add, ih]
      simp [Nat.choose_one_right]
      ring
  have hkpos : (0:ℝ) < (s.card : ℝ) := by exact_mod_cast hk
  have hsum : ((∑ x ∈ s, (d x).choose 2 : ℕ) : ℝ)
      = (∑ x ∈ s, ((d x : ℝ)) ^ 2 - ∑ x ∈ s, (d x : ℝ)) / 2 := by
    push_cast [Finset.sum_congr rfl (g := fun x => (d x : ℝ) * ((d x : ℝ) - 1) / 2)]
    rw [Finset.sum_congr rfl (fun x _ => hcast2 (d x))]
    rw [← Finset.sum_div]
    congr 1
    have hterm : ∀ x ∈ s, (d x : ℝ) * ((d x : ℝ) - 1) = ((d x : ℝ)) ^ 2 - (d x : ℝ) :=
      fun x _ => by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have hhyp : ((∑ x ∈ s, (d x).choose 2 : ℕ) : ℝ) ≤ (L : ℝ) * ((L : ℝ) - 1) / 2 := by
    have h1 : ((∑ x ∈ s, (d x).choose 2 : ℕ) : ℝ) ≤ ((L.choose 2 : ℕ) : ℝ) := by
      exact_mod_cast hle
    rwa [hcast2 L] at h1
  have hcauchy : (∑ x ∈ s, (d x : ℝ)) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, ((d x : ℝ)) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hv2k : (∑ x ∈ s, (d x : ℝ)) ^ 2 / (s.card : ℝ) ≤ ∑ x ∈ s, ((d x : ℝ)) ^ 2 := by
    rw [div_le_iff₀ hkpos]
    linarith [hcauchy]
  have heq : (∑ x ∈ s, (d x : ℝ)) * ((∑ x ∈ s, (d x : ℝ)) / (s.card : ℝ) - 1)
      = (∑ x ∈ s, (d x : ℝ)) ^ 2 / (s.card : ℝ) - (∑ x ∈ s, (d x : ℝ)) := by
    field_simp
  rw [heq]
  have hL : (L : ℝ) * ((L : ℝ) - 1) / 2 ≤ (L : ℝ) ^ 2 / 2 := by
    have hnn : (0:ℝ) ≤ (L : ℝ) := by positivity
    nlinarith [hnn]
  linarith [hsum ▸ hhyp, hv2k, hL]

theorem prove_claim_17 : claim_17 := by
  intro q eS hq h
  have heq : (2 ^ 24 * q ^ 2) ^ 2 / (64 * q) = 4 * (2 ^ 40 * q ^ 3) := by
    field_simp
    ring
  rw [heq] at h
  linarith

theorem prove_claim_18 : claim_18 := by
  intro q hq
  have hL : 0 < Real.log q := Real.log_pos hq
  constructor
  · rw [Real.rpow_def_of_pos (by linarith : (0:ℝ) < q)]
    apply Real.exp_le_exp.mpr
    have hnn : (0:ℝ) ≤ q * (Real.log q) ^ 2 := by positivity
    nlinarith [hnn]
  · rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have hnn : (0:ℝ) ≤ q * (Real.log q) ^ 2 := by positivity
    have hlog2 : (0.69:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [hnn, hlog2, mul_nonneg hnn (show (0:ℝ) ≤ Real.log 2 by linarith)]

end Audit.A2686
