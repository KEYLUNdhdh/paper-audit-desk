import Mathlib

set_option autoImplicit false

namespace Audit.A2675

noncomputable def wronskianMatrix {d : ℕ} (φ : Fin d → ℝ → ℝ) (t : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j s : Fin d => iteratedDeriv (s.val + 1) (φ j) (t s)

noncomputable def firstDerivMatrix {d : ℕ} (φ : Fin d → ℝ → ℝ) (t : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j : Fin d => deriv (φ i) (t j)

noncomputable def wedgeMatrix {m : ℕ} (φ : Fin (2 * m) → ℝ → ℝ) (t : Fin m → ℝ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  Matrix.of fun i j : Fin (2 * m) =>
    if j.val % 2 = 0 then deriv (φ i) (t ⟨j.val / 2, by omega⟩)
    else iteratedDeriv 2 (φ i) (t ⟨j.val / 2, by omega⟩)

noncomputable def exp2pi (z : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (z : ℂ))

noncomputable def expPhase (N : ℕ) (n : ℕ) (x₁ x₂ x₃ x₄ : ℝ) : ℂ :=
  exp2pi ((n : ℝ) * x₁ + (n : ℝ) ^ (2 : ℕ) * x₂ +
    (N : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) * x₃ +
    (N : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) * x₄)

noncomputable def subInterval (N K : ℕ) (Ns M0 : ℝ) (k : Fin K) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun n =>
    Ns + (k.val : ℝ) * (M0 / (K : ℝ)) ≤ (n : ℝ) ∧
      if k.val + 1 < K then (n : ℝ) < Ns + ((k.val : ℝ) + 1) * (M0 / (K : ℝ))
      else (n : ℝ) ≤ Ns + M0

def claim_1 : Prop :=
  ∀ (d : ℕ), Even d → 0 < d →
    ∀ (φ : Fin d → ℝ → ℝ), (∀ j, ContDiff ℝ ⊤ (φ j)) →
      (∀ t : Fin d → ℝ, (∀ k, t k ∈ Set.Icc (0 : ℝ) 1) → (wronskianMatrix φ t).det ≠ 0) →
      ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
        ∀ t : Fin d → ℝ, (∀ k, t k ∈ Set.Icc (0 : ℝ) 1) →
          c₁ * (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, |t i - t j|) ≤
            |(firstDerivMatrix φ t).det| ∧
          |(firstDerivMatrix φ t).det| ≤
            c₂ * (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, |t i - t j|)

def claim_2 : Prop :=
  ∀ (d : ℕ), Even d → 0 < d →
    ∀ (φ : Fin d → ℝ → ℝ), (∀ j, ContDiff ℝ ⊤ (φ j)) →
      (∀ t : Fin d → ℝ, (∀ k, t k ∈ Set.Icc (0 : ℝ) 1) → (wronskianMatrix φ t).det ≠ 0) →
      ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
        ∀ t : Fin d → ℝ, (∀ k, t k ∈ Set.Icc (0 : ℝ) 1) →
          c₁ * (∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j => i < j), |t i - t j|) ≤
            |(firstDerivMatrix φ t).det| ∧
          |(firstDerivMatrix φ t).det| ≤
            c₂ * (∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j => i < j), |t i - t j|)

def claim_3 : Prop :=
  ∀ (m : ℕ), 0 < m →
    ∀ (φ : Fin (2 * m) → ℝ → ℝ), (∀ j, ContDiff ℝ ⊤ (φ j)) →
      (∀ u : Fin (2 * m) → ℝ, (∀ k, u k ∈ Set.Icc (0 : ℝ) 1) →
        (wronskianMatrix φ u).det ≠ 0) →
      ∀ δ : ℝ, 0 < δ →
        ∃ c : ℝ, 0 < c ∧
          ∀ t : Fin m → ℝ, (∀ k, t k ∈ Set.Icc (0 : ℝ) 1) →
            (∀ i j : Fin m, i < j → δ ≤ t j - t i) →
            c < |(wedgeMatrix φ t).det|

def claim_4 : Prop :=
  ∀ (φ : Fin 4 → ℝ → ℝ), (∀ j, ContDiff ℝ ⊤ (φ j)) →
    (((∀ t : Fin 4 → ℝ, (∀ k, t k ∈ Set.Icc (0 : ℝ) 1) → (wronskianMatrix φ t).det ≠ 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, φ 0 t = t ∧ φ 1 t = t ^ (2 : ℕ)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, c < |iteratedDeriv 3 (φ 2) t|)) ↔
     ((∀ t ∈ Set.Icc (0 : ℝ) 1, φ 0 t = t ∧ φ 1 t = t ^ (2 : ℕ)) ∧
      (∃ c : ℝ, 0 < c ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, c < |iteratedDeriv 2 (φ 2) t|) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          c < |(Matrix.of ![![iteratedDeriv 3 (φ 2) s, iteratedDeriv 3 (φ 3) s],
                            ![iteratedDeriv 4 (φ 2) t, iteratedDeriv 4 (φ 3) t]]).det|))))

def claim_5 : Prop :=
  ∀ (φ : Fin 4 → ℝ → ℝ), (∀ j, ContDiff ℝ ⊤ (φ j)) →
    (((∀ t : Fin 4 → ℝ, (∀ k, t k ∈ Set.Icc (0 : ℝ) 1) → (wronskianMatrix φ t).det ≠ 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, φ 0 t = t ∧ φ 1 t = t ^ (2 : ℕ)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, c < |iteratedDeriv 3 (φ 2) t|)) ↔
     ((∀ t ∈ Set.Icc (0 : ℝ) 1, φ 0 t = t ∧ φ 1 t = t ^ (2 : ℕ)) ∧
      (∃ c : ℝ, 0 < c ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, c < |iteratedDeriv 3 (φ 2) t|) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          c < |(Matrix.of ![![iteratedDeriv 3 (φ 2) s, iteratedDeriv 3 (φ 3) s],
                            ![iteratedDeriv 4 (φ 2) t, iteratedDeriv 4 (φ 3) t]]).det|))))

def claim_6 : Prop :=
  ∀ (N K : ℕ), 1 ≤ N → 1 ≤ K →
    ∀ (Ns M0 : ℝ), 0 < M0 → 100 * M0 < Ns → Ns + M0 ≤ (N : ℝ) →
      (∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1,
        ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => Ns ≤ (n : ℝ) ∧ (n : ℝ) ≤ Ns + M0),
          expPhase N n x₁ x₂ x₃ x₄‖ ^ (12 : ℕ)) ≤
      (4 : ℝ) ^ (12 : ℕ) * ∑ s₁ : Fin K,
        (∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1,
          ‖∑ n ∈ subInterval N K Ns M0 s₁, expPhase N n x₁ x₂ x₃ x₄‖ ^ (12 : ℕ)) +
      (K : ℝ) ^ (18 : ℕ) * ∑ s₁ : Fin K,
        ∑ s₂ ∈ Finset.univ.filter (fun s₂ : Fin K => 2 ≤ |(s₁.val : ℤ) - (s₂.val : ℤ)|),
        (∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1,
          ‖∑ n ∈ subInterval N K Ns M0 s₁, expPhase N n x₁ x₂ x₃ x₄‖ ^ (6 : ℕ) *
          ‖∑ n ∈ subInterval N K Ns M0 s₂, expPhase N n x₁ x₂ x₃ x₄‖ ^ (6 : ℕ))

def claim_7 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 1 ≤ N →
        (∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1,
          ‖∑ n ∈ Finset.Icc 1 N, expPhase N n x₁ x₂ x₃ x₄‖ ^ (12 : ℕ)) ≤
        C * (N : ℝ) ^ ((6 : ℝ) + ε)

def claim_8 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 1 ≤ N →
        ∀ δ Δ : ℝ, (1 : ℝ) / ((N : ℝ) ^ (2 : ℕ)) ≤ δ → δ ≤ 1 →
          (1 : ℝ) / (N : ℝ) ≤ Δ → Δ ≤ 1 →
          (∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1,
            ‖∑ n ∈ Finset.Icc 1 N,
              exp2pi ((n : ℝ) * x₁ + (n : ℝ) ^ (2 : ℕ) * x₂ +
                (1 / δ) * ((n : ℝ) / (N : ℝ)) ^ ((3 : ℝ) / 2) * x₃ +
                (1 / Δ) * ((n : ℝ) / (N : ℝ)) ^ ((1 : ℝ) / 2) * x₄)‖ ^ (12 : ℕ)) ≤
          C * δ * Δ * (N : ℝ) ^ ((9 : ℝ) + ε)

def claim_9 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ t : ℝ, T₀ ≤ |t| →
        ‖riemannZeta ((1 : ℂ) / 2 + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ ((13 : ℝ) / 84 + ε)

private theorem deriv_id_val (x : ℝ) : deriv (fun u : ℝ => u) x = 1 :=
  deriv_id x

private theorem deriv_sq_val (x : ℝ) : deriv (fun u : ℝ => u ^ (2 : ℕ)) x = 2 * x := by
  simp

private theorem deriv_cube_val (x : ℝ) : deriv (fun u : ℝ => u ^ (3 : ℕ)) x = 3 * x ^ (2 : ℕ) := by
  simp

private theorem deriv_fourth_val (x : ℝ) : deriv (fun u : ℝ => u ^ (4 : ℕ)) x = 4 * x ^ (3 : ℕ) := by
  simp

private theorem iterDeriv_id (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun u : ℝ => u) x = if k = 0 then x else if k = 1 then 1 else 0 := by
  match k with
  | 0 => simp
  | 1 => simp [iteratedDeriv_one]
  | k + 2 =>
    rw [iteratedDeriv_succ']
    have h1 : deriv (fun u : ℝ => u) = fun _ => (1 : ℝ) := by
      ext u; exact deriv_id u
    rw [h1, iteratedDeriv_succ']
    have h2 : deriv (fun _ : ℝ => (1 : ℝ)) = (0 : ℝ → ℝ) := by
      ext u; exact deriv_const u 1
    rw [h2, iteratedDeriv_const_zero]
    simp

private theorem iterDeriv_sq (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun u : ℝ => u ^ (2 : ℕ)) x =
      if k = 0 then x ^ (2 : ℕ) else if k = 1 then 2 * x else if k = 2 then 2 else 0 := by
  match k with
  | 0 => simp
  | 1 => simp
  | 2 =>
    rw [iteratedDeriv_succ']
    have h1 : deriv (fun u : ℝ => u ^ (2 : ℕ)) = fun u => 2 * u := by
      ext u; exact deriv_sq_val u
    rw [h1, iteratedDeriv_one]
    have h2 : deriv (fun u : ℝ => 2 * u) x = 2 := by
      simp
    simp [h2]
  | k + 3 =>
    rw [iteratedDeriv_succ']
    have h1 : deriv (fun u : ℝ => u ^ (2 : ℕ)) = fun u => 2 * u := by
      ext u; exact deriv_sq_val u
    rw [h1, iteratedDeriv_succ']
    have h2 : deriv (fun u : ℝ => 2 * u) = fun _ => (2 : ℝ) := by
      ext u; simp
    rw [h2, iteratedDeriv_succ']
    have h3 : deriv (fun _ : ℝ => (2 : ℝ)) = (0 : ℝ → ℝ) := by
      ext u; exact deriv_const u 2
    rw [h3, iteratedDeriv_const_zero]
    simp

private theorem iterDeriv_cube_2 (x : ℝ) :
    iteratedDeriv 2 (fun u : ℝ => u ^ (3 : ℕ)) x = 6 * x := by
  rw [iteratedDeriv_succ']
  have h1 : deriv (fun u : ℝ => u ^ (3 : ℕ)) = fun u => 3 * u ^ (2 : ℕ) := by
    ext u; exact deriv_cube_val u
  rw [h1, iteratedDeriv_one]
  have h2 : HasDerivAt (fun u : ℝ => 3 * u ^ (2 : ℕ)) (3 * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul 3
  rw [h2.deriv]; ring

private theorem iterDeriv_cube_3 (x : ℝ) :
    iteratedDeriv 3 (fun u : ℝ => u ^ (3 : ℕ)) x = 6 := by
  rw [iteratedDeriv_succ]
  have h1 : iteratedDeriv 2 (fun u : ℝ => u ^ (3 : ℕ)) = fun u => 6 * u := by
    ext u; exact iterDeriv_cube_2 u
  rw [h1]
  simp

private theorem iterDeriv_cube_4 (x : ℝ) :
    iteratedDeriv 4 (fun u : ℝ => u ^ (3 : ℕ)) x = 0 := by
  rw [iteratedDeriv_succ]
  have h1 : iteratedDeriv 3 (fun u : ℝ => u ^ (3 : ℕ)) = fun _ => (6 : ℝ) := by
    ext u; exact iterDeriv_cube_3 u
  rw [h1, deriv_const]

private theorem iterDeriv_fourth_2 (x : ℝ) :
    iteratedDeriv 2 (fun u : ℝ => u ^ (4 : ℕ)) x = 12 * x ^ (2 : ℕ) := by
  rw [iteratedDeriv_succ']
  have h1 : deriv (fun u : ℝ => u ^ (4 : ℕ)) = fun u => 4 * u ^ (3 : ℕ) := by
    ext u; exact deriv_fourth_val u
  rw [h1, iteratedDeriv_one]
  have h2 : HasDerivAt (fun u : ℝ => 4 * u ^ (3 : ℕ)) (4 * (3 * x ^ (2 : ℕ))) x := by
    simpa using (hasDerivAt_pow 3 x).const_mul 4
  rw [h2.deriv]; ring

private theorem iterDeriv_fourth_3 (x : ℝ) :
    iteratedDeriv 3 (fun u : ℝ => u ^ (4 : ℕ)) x = 24 * x := by
  rw [iteratedDeriv_succ]
  have h1 : iteratedDeriv 2 (fun u : ℝ => u ^ (4 : ℕ)) = fun u => 12 * u ^ (2 : ℕ) := by
    ext u; exact iterDeriv_fourth_2 u
  rw [h1]
  have h2 : HasDerivAt (fun u : ℝ => 12 * u ^ (2 : ℕ)) (12 * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul 12
  rw [h2.deriv]; ring

private theorem iterDeriv_fourth_4 (x : ℝ) :
    iteratedDeriv 4 (fun u : ℝ => u ^ (4 : ℕ)) x = 24 := by
  rw [iteratedDeriv_succ]
  have h1 : iteratedDeriv 3 (fun u : ℝ => u ^ (4 : ℕ)) = fun u => 24 * u := by
    ext u; exact iterDeriv_fourth_3 u
  rw [h1]
  simp

theorem refute_claim_1 : ¬ claim_1 := by
  intro h1
  let φ : Fin 2 → ℝ → ℝ := ![fun x => x, fun x => x ^ (2 : ℕ)]
  have hsmooth : ∀ j : Fin 2, ContDiff ℝ ⊤ (φ j) := by
    intro j
    fin_cases j
    · exact contDiff_id
    · exact contDiff_id.pow 2
  have hw : ∀ t : Fin 2 → ℝ, (∀ k, t k ∈ Set.Icc (0 : ℝ) 1) → (wronskianMatrix φ t).det ≠ 0 := by
    intro t _
    rw [Matrix.det_fin_two]
    simp [wronskianMatrix, φ, iterDeriv_id]
  rcases h1 2 ⟨1, rfl⟩ (by norm_num) φ hsmooth hw with ⟨c₁, hc₁, c₂, hc₂, hbound⟩
  let t : Fin 2 → ℝ := ![0, 1 / (c₂ + 1)]
  have ht : ∀ k : Fin 2, t k ∈ Set.Icc (0 : ℝ) 1 := by
    intro k
    fin_cases k
    · simp [t]
    · have ht1 : t ⟨1, by omega⟩ = 1 / (c₂ + 1) := rfl
      rw [ht1, Set.mem_Icc]
      constructor
      · positivity
      · rw [div_le_one (by linarith)]
        linarith
  have hb := (hbound t ht).2
  have hdet : |(firstDerivMatrix φ t).det| = 2 / (c₂ + 1) := by
    rw [Matrix.det_fin_two]
    simp only [firstDerivMatrix, Matrix.of_apply, φ, t, Matrix.cons_val_zero, Matrix.cons_val_one,
      deriv_id_val, deriv_sq_val]
    have hpos : 0 < 2 / (c₂ + 1) := by positivity
    have heq : 1 * (2 * (1 / (c₂ + 1))) - 1 * (2 * 0) = 2 / (c₂ + 1) := by ring
    rw [heq, abs_of_pos hpos]
  have hprod : (∏ i : Fin 2, ∏ j ∈ Finset.univ.erase i, |t i - t j|) = (1 / (c₂ + 1)) ^ (2 : ℕ) := by
    rw [Fin.prod_univ_two]
    have h0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have h1' : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [h0, h1', Finset.prod_singleton, Finset.prod_singleton]
    simp only [t, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, sub_zero, abs_neg]
    have hpos : 0 < 1 / (c₂ + 1) := by positivity
    rw [abs_of_pos hpos]
    ring
  rw [hdet, hprod] at hb
  have hpos : 0 < (c₂ + 1) ^ (2 : ℕ) := by positivity
  have hmul : 2 / (c₂ + 1) * (c₂ + 1) ^ (2 : ℕ) ≤ c₂ * (1 / (c₂ + 1)) ^ (2 : ℕ) * (c₂ + 1) ^ (2 : ℕ) :=
    mul_le_mul_of_nonneg_right hb (le_of_lt hpos)
  have hne : c₂ + 1 ≠ 0 := by linarith
  have hlhs : 2 / (c₂ + 1) * (c₂ + 1) ^ (2 : ℕ) = 2 * (c₂ + 1) := by field_simp
  have hrhs : c₂ * (1 / (c₂ + 1)) ^ (2 : ℕ) * (c₂ + 1) ^ (2 : ℕ) = c₂ := by field_simp
  rw [hlhs, hrhs] at hmul
  linarith

private theorem exists_iteratedDeriv_eq_zero_of_strictMono :
    ∀ (k : ℕ) (f : ℝ → ℝ), ContDiff ℝ ⊤ f →
      ∀ (a b : ℝ) (u : Fin (k + 1) → ℝ),
        StrictMono u → (∀ i, u i ∈ Set.Icc a b) → (∀ i, f (u i) = 0) →
        ∃ ξ ∈ Set.Icc a b, iteratedDeriv k f ξ = 0
  | 0, f, _, a, b, u, _, hu_mem, hu_zero =>
      ⟨u 0, hu_mem 0, by simpa using hu_zero 0⟩
  | k + 1, f, hf, a, b, u, hu_mono, hu_mem, hu_zero => by
      have hex : ∀ i : Fin (k + 1), ∃ v ∈ Set.Ioo (u i.castSucc) (u i.succ), deriv f v = 0 := by
        intro i
        have hlt : u i.castSucc < u i.succ := hu_mono i.castSucc_lt_succ
        have hcont : ContinuousOn f (Set.Icc (u i.castSucc) (u i.succ)) :=
          hf.continuous.continuousOn
        have heq : f (u i.castSucc) = f (u i.succ) := by
          rw [hu_zero i.castSucc, hu_zero i.succ]
        exact exists_deriv_eq_zero hlt hcont heq
      choose v hv_mem hv_zero using hex
      have hv_mono : StrictMono v := by
        intro i j hij
        have hle : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hij
        have h1 : v i < u i.succ := (hv_mem i).2
        have h2 : u i.succ ≤ u j.castSucc := hu_mono.monotone hle
        have h3 : u j.castSucc < v j := (hv_mem j).1
        linarith
      have hv_Icc : ∀ i : Fin (k + 1), v i ∈ Set.Icc a b := by
        intro i
        exact ⟨le_trans (hu_mem i.castSucc).1 (le_of_lt (hv_mem i).1),
               le_trans (le_of_lt (hv_mem i).2) (hu_mem i.succ).2⟩
      have hdf : ContDiff ℝ ⊤ (deriv f) := by
        have htop : (⊤ : WithTop ℕ∞) = ⊤ + 1 := rfl
        exact (contDiff_succ_iff_deriv.mp (htop ▸ hf)).2.2
      rcases exists_iteratedDeriv_eq_zero_of_strictMono k (deriv f) hdf a b v hv_mono hv_Icc hv_zero with
        ⟨ξ, hξ_mem, hξ_zero⟩
      exact ⟨ξ, hξ_mem, by rw [iteratedDeriv_succ']; exact hξ_zero⟩

private theorem iteratedDeriv_eval_poly :
    ∀ (k : ℕ) (p : Polynomial ℝ) (x : ℝ),
      iteratedDeriv k (fun y => p.eval y) x = (Polynomial.derivative^[k] p).eval x
  | 0, p, x => by simp
  | k + 1, p, x => by
      rw [iteratedDeriv_succ']
      have hd : deriv (fun y => p.eval y) = fun y => (Polynomial.derivative p).eval y := by
        ext y
        exact Polynomial.deriv p
      rw [hd, iteratedDeriv_eval_poly k (Polynomial.derivative p) x, Function.iterate_succ_apply]

private theorem iterate_derivative_prod_linear {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (t : ι → ℝ) :
    Polynomial.derivative^[s.card] (∏ m ∈ s, (Polynomial.X - Polynomial.C (t m))) =
      Polynomial.C (s.card.factorial : ℝ) := by
  let p : Polynomial ℝ := ∏ m ∈ s, (Polynomial.X - Polynomial.C (t m))
  have hmon : p.Monic := Polynomial.monic_prod_of_monic s _ (fun m _ => Polynomial.monic_X_sub_C (t m))
  have hdeg : p.natDegree = s.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun m _ => Polynomial.monic_X_sub_C (t m))]
    simp [Polynomial.natDegree_X_sub_C]
  ext n
  rw [Polynomial.coeff_iterate_derivative]
  by_cases hn : n = 0
  · subst hn
    simp only [zero_add, Nat.descFactorial_self, Polynomial.coeff_C_zero, Nat.cast_id]
    have hlc : p.coeff s.card = 1 := by
      rw [← hdeg]
      exact hmon.leadingCoeff
    rw [hlc]
    ring
  · rw [Polynomial.coeff_C_ne_zero hn]
    have hgt : p.natDegree < n + s.card := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    ring

private theorem iteratedDeriv_prod_sub {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (t : ι → ℝ) (x : ℝ) :
    iteratedDeriv s.card (fun y : ℝ => ∏ m ∈ s, (y - t m)) x = (s.card.factorial : ℝ) := by
  have heq : (fun y : ℝ => ∏ m ∈ s, (y - t m)) =
      fun y => (∏ m ∈ s, (Polynomial.X - Polynomial.C (t m))).eval y := by
    ext y
    simp [Polynomial.eval_prod]
  rw [heq, iteratedDeriv_eval_poly, iterate_derivative_prod_linear, Polynomial.eval_C]

private theorem iteratedDeriv_finset_sum_smooth {ι : Type*} (s : Finset ι)
    (F : ι → ℝ → ℝ) (hF : ∀ i ∈ s, ContDiff ℝ ⊤ (F i)) :
    ∀ (k : ℕ) (x : ℝ),
      iteratedDeriv k (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, iteratedDeriv k (F i) x
  | 0, x => by simp
  | k + 1, x => by
      rw [iteratedDeriv_succ']
      have hderiv : deriv (fun y => ∑ i ∈ s, F i y) = fun y => ∑ i ∈ s, deriv (F i) y := by
        ext y
        exact deriv_fun_sum (fun i hi => (hF i hi).differentiable (by simp) y)
      rw [hderiv]
      have hF' : ∀ i ∈ s, ContDiff ℝ ⊤ (deriv (F i)) := by
        intro i hi
        have htop : (⊤ : WithTop ℕ∞) = ⊤ + 1 := rfl
        exact (contDiff_succ_iff_deriv.mp (htop ▸ hF i hi)).2.2
      rw [iteratedDeriv_finset_sum_smooth s (fun i => deriv (F i)) hF' k x]
      congr 1
      ext i
      rw [iteratedDeriv_succ']

private theorem cont_finset_sum {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem cont_finset_prod {α β ι : Type*} [TopologicalSpace α] [CommMonoid β]
    [TopologicalSpace β] [ContinuousMul β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      have hfun : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
        ext x; exact Finset.prod_insert ha
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem contDiff_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ ⊤ (f i)) : ContDiff ℝ ⊤ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
      have hfun : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
        ext x; exact Finset.prod_insert ha
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem iteratedDeriv_det_col {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (c : Fin d) (g : Fin d → ℝ → ℝ) (hg : ∀ i, ContDiff ℝ ⊤ (g i)) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y => (Matrix.of fun i j => if j = c then g i y else M i j).det) x =
      (Matrix.of fun i j => if j = c then iteratedDeriv k (g i) x else M i j).det := by
  have hfun : (fun y => (Matrix.of fun i j => if j = c then g i y else M i j).det) =
      fun y => ∑ σ : Equiv.Perm (Fin d),
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j ∈ Finset.univ.erase c, M (σ j) j) * g (σ c) y := by
    ext y
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.of_apply]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => if j = c then g (σ j) y else M (σ j) j)
      (Finset.mem_univ c)]
    simp only [↓reduceIte]
    have hprod : (∏ j ∈ Finset.univ.erase c, if j = c then g (σ j) y else M (σ j) j) =
        ∏ j ∈ Finset.univ.erase c, M (σ j) j := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [ite_eq_right_iff]
      intro h; exact absurd h (Finset.ne_of_mem_erase hj)
    rw [hprod, Units.smul_def, zsmul_eq_mul]
    ring
  rw [hfun, iteratedDeriv_finset_sum_smooth]
  · rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [iteratedDeriv_const_mul_field]
    simp only [Matrix.of_apply]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j => if j = c then iteratedDeriv k (g (σ j)) x else M (σ j) j) (Finset.mem_univ c)]
    simp only [↓reduceIte]
    have hprod : (∏ j ∈ Finset.univ.erase c,
        if j = c then iteratedDeriv k (g (σ j)) x else M (σ j) j) =
        ∏ j ∈ Finset.univ.erase c, M (σ j) j := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [ite_eq_right_iff]
      intro h; exact absurd h (Finset.ne_of_mem_erase hj)
    rw [hprod, Units.smul_def, zsmul_eq_mul]
    ring
  · intro σ _
    exact (contDiff_const).mul (hg (σ c))

private theorem generalized_rolle_step {d : ℕ} (φ : Fin d → ℝ → ℝ)
    (hφ : ∀ j, ContDiff ℝ ⊤ (φ j)) (t : Fin d → ℝ) (ht_inj : Function.Injective t)
    (ht_mem : ∀ k, t k ∈ Set.Icc (0 : ℝ) 1) :
    ∀ (m : ℕ), m ≤ d →
      ∃ ξ : Fin d → ℝ, (∀ k, ξ k ∈ Set.Icc (0 : ℝ) 1) ∧
        (firstDerivMatrix φ t).det =
          (∏ k ∈ Finset.univ.filter (fun k : Fin d => d - m ≤ k.val),
            (∏ l ∈ Finset.univ.filter (fun l : Fin d => l < k), (t k - t l)) /
              (k.val.factorial : ℝ)) *
          (Matrix.of fun i j : Fin d =>
            if d - m ≤ j.val then iteratedDeriv (j.val + 1) (φ i) (ξ j)
            else deriv (φ i) (t j)).det
  | 0, _ => by
      refine ⟨t, ht_mem, ?_⟩
      have hf1 : Finset.univ.filter (fun k : Fin d => d - 0 ≤ k.val) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          Nat.sub_zero, not_le]
        exact k.isLt
      rw [hf1, Finset.prod_empty, one_mul]
      congr 1
      ext i j
      simp only [Nat.sub_zero, firstDerivMatrix, Matrix.of_apply]
      rw [if_neg (not_le.mpr j.isLt)]
  | m + 1, hm => by
      rcases generalized_rolle_step φ hφ t ht_inj ht_mem m (Nat.le_of_succ_le hm) with
        ⟨ξ₀, hξ₀_mem, hdet₀⟩
      let c : Fin d := ⟨d - (m + 1), by omega⟩
      let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j : Fin d =>
        if d - m ≤ j.val then iteratedDeriv (j.val + 1) (φ i) (ξ₀ j)
        else deriv (φ i) (t j)
      let g : Fin d → ℝ → ℝ := fun i y => deriv (φ i) y
      have hg : ∀ i, ContDiff ℝ ⊤ (g i) := by
        intro i
        have htop : (⊤ : WithTop ℕ∞) = ⊤ + 1 := rfl
        exact (contDiff_succ_iff_deriv.mp (htop ▸ hφ i)).2.2
      let h : ℝ → ℝ := fun y => (Matrix.of fun i j => if j = c then g i y else M i j).det
      have hh_smooth : ContDiff ℝ ⊤ h := by
        have heq : h = fun y => ∑ σ : Equiv.Perm (Fin d),
            (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j ∈ Finset.univ.erase c, M (σ j) j) * g (σ c) y := by
          ext y
          dsimp only [h]
          rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp only [Matrix.of_apply]
          rw [← Finset.mul_prod_erase Finset.univ
            (fun j => if j = c then g (σ j) y else M (σ j) j) (Finset.mem_univ c)]
          simp only [↓reduceIte]
          have hprod : (∏ j ∈ Finset.univ.erase c, if j = c then g (σ j) y else M (σ j) j) =
              ∏ j ∈ Finset.univ.erase c, M (σ j) j := by
            refine Finset.prod_congr rfl fun j hj => ?_
            rw [ite_eq_right_iff]
            intro h'; exact absurd h' (Finset.ne_of_mem_erase hj)
          rw [hprod, Units.smul_def, zsmul_eq_mul]; ring
        rw [heq]
        exact ContDiff.sum fun σ _ => contDiff_const.mul (hg (σ c))
      have hh_tc : h (t c) = M.det := by
        dsimp only [h]
        congr 1
        ext i j
        simp only [Matrix.of_apply, M, g]
        split_ifs with h1 h2
        · subst h1
          have hcval : c.val = d - (m + 1) := rfl
          omega
        · subst h1; rfl
        · rfl
        · rfl
      have hh_zero : ∀ l : Fin d, l < c → h (t l) = 0 := by
        intro l hl
        refine Matrix.det_zero_of_column_eq (ne_of_gt hl) fun i => ?_
        simp only [Matrix.of_apply, ↓reduceIte, ne_of_lt hl, M, g]
        have hlt : ¬ d - m ≤ l.val := by
          have hl' : l.val < c.val := hl
          have hcval : c.val = d - (m + 1) := rfl
          omega
        symm
        rw [ite_eq_right_iff]
        intro h'; exact absurd h' hlt
      let Slt : Finset (Fin d) := Finset.univ.filter (fun l : Fin d => l < c)
      let Sle : Finset (Fin d) := Finset.univ.filter (fun l : Fin d => l ≤ c)
      have hSlt_card : Slt.card = c.val := by
        have hbij : Slt = (Finset.univ : Finset (Fin c.val)).map
            ⟨fun x : Fin c.val => ⟨x.val, lt_trans x.isLt c.isLt⟩, by
              intro a b hab; ext; simpa using congrArg Fin.val hab⟩ := by
          ext l
          simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          constructor
          · intro hl
            exact ⟨⟨l.val, hl⟩, by ext; rfl⟩
          · rintro ⟨x, rfl⟩
            exact x.isLt
        rw [hbij, Finset.card_map, Finset.card_fin]
      have hSle_card : Sle.card = c.val + 1 := by
        have hins : Sle = insert c Slt := by
          ext l
          simp only [Sle, Slt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact le_iff_eq_or_lt
        rw [hins, Finset.card_insert_of_notMem (by simp [Slt]), hSlt_card]
      let P : ℝ → ℝ := fun y => ∏ l ∈ Slt, (y - t l)
      have hP_smooth : ContDiff ℝ ⊤ P :=
        contDiff_finset_prod Slt (fun l y => y - t l) fun l _ => contDiff_id.sub contDiff_const
      have hP_tc_ne : P (t c) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro l hl
        rw [sub_ne_zero]
        exact fun heq => ne_of_gt (Finset.mem_filter.mp hl).2 (ht_inj heq)
      let F : ℝ → ℝ := fun y => h y - (h (t c) / P (t c)) * P y
      have hF_smooth : ContDiff ℝ ⊤ F :=
        hh_smooth.sub (contDiff_const.mul hP_smooth)
      have hF_zero : ∀ l ∈ Sle, F (t l) = 0 := by
        intro l hl
        have hle : l ≤ c := (Finset.mem_filter.mp hl).2
        rcases lt_or_eq_of_le hle with hlt | rfl
        · have hPl : P (t l) = 0 :=
            Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩) (sub_self _)
          simp [F, hh_zero l hlt, hPl]
        · simp only [F]
          field_simp [hP_tc_ne]
          ring
      let Tset : Finset ℝ := Sle.image t
      have hTcard : Tset.card = c.val + 1 := by
        rw [Finset.card_image_of_injective _ ht_inj, hSle_card]
      let u : Fin (c.val + 1) → ℝ := Tset.orderEmbOfFin hTcard
      have hu_mono : StrictMono u := (Tset.orderEmbOfFin hTcard).strictMono
      have hu_mem : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1 := by
        intro i
        have hmem : u i ∈ Tset := Finset.orderEmbOfFin_mem Tset hTcard i
        rcases Finset.mem_image.mp hmem with ⟨l, _, hl_eq⟩
        rw [← hl_eq]
        exact ht_mem l
      have hu_zero : ∀ i, F (u i) = 0 := by
        intro i
        have hmem : u i ∈ Tset := Finset.orderEmbOfFin_mem Tset hTcard i
        rcases Finset.mem_image.mp hmem with ⟨l, hl, hl_eq⟩
        rw [← hl_eq]
        exact hF_zero l hl
      rcases exists_iteratedDeriv_eq_zero_of_strictMono c.val F hF_smooth 0 1 u hu_mono hu_mem
        hu_zero with ⟨ξc, hξc_mem, hF_deriv_zero⟩
      have hF_deriv : iteratedDeriv c.val F ξc =
          iteratedDeriv c.val h ξc - (h (t c) / P (t c)) * (c.val.factorial : ℝ) := by
        have hsub : iteratedDeriv c.val (fun y => h y - (h (t c) / P (t c)) * P y) ξc =
            iteratedDeriv c.val h ξc -
              iteratedDeriv c.val (fun y => (h (t c) / P (t c)) * P y) ξc := by
          have h1 := iteratedDeriv_finset_sum_smooth ({0, 1} : Finset (Fin 2))
            (fun b => if b = 0 then h else -(fun y => (h (t c) / P (t c)) * P y))
            (by
              intro b _
              split_ifs
              · exact hh_smooth
              · exact (contDiff_const.mul hP_smooth).neg) c.val ξc
          have hsum_eq : (fun y => ∑ b ∈ ({0, 1} : Finset (Fin 2)),
              (if b = 0 then h else -(fun y => (h (t c) / P (t c)) * P y)) y) =
              fun y => h y - (h (t c) / P (t c)) * P y := by
            ext y
            have h01 : (0 : Fin 2) ≠ 1 := by decide
            rw [Finset.sum_pair h01]
            simp [h01.symm, sub_eq_add_neg]
          rw [hsum_eq] at h1
          rw [h1]
          have h01 : (0 : Fin 2) ≠ 1 := by decide
          rw [Finset.sum_pair h01]
          simp only [↓reduceIte, h01.symm, iteratedDeriv_neg, ← sub_eq_add_neg]
        rw [hsub, iteratedDeriv_const_mul_field]
        have hP_d : iteratedDeriv c.val P ξc = (c.val.factorial : ℝ) := by
          have := iteratedDeriv_prod_sub Slt t ξc
          rwa [hSlt_card] at this
        rw [hP_d]
      rw [hF_deriv] at hF_deriv_zero
      have hfac_ne : (c.val.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero c.val)
      have hhtc_eq : M.det = (P (t c) / (c.val.factorial : ℝ)) * iteratedDeriv c.val h ξc := by
        rw [← hh_tc]
        have h1 : iteratedDeriv c.val h ξc = (h (t c) / P (t c)) * (c.val.factorial : ℝ) :=
          sub_eq_zero.mp hF_deriv_zero
        rw [h1]
        field_simp [hP_tc_ne, hfac_ne]
      have hhd : iteratedDeriv c.val h ξc =
          (Matrix.of fun i j => if j = c then iteratedDeriv (c.val + 1) (φ i) ξc else M i j).det := by
        rw [iteratedDeriv_det_col M c g hg c.val ξc]
        congr 1
        ext i j
        simp only [Matrix.of_apply]
        split_ifs with hj
        · simp only [g]
          rw [← iteratedDeriv_succ']
        · rfl
      let ξ : Fin d → ℝ := Function.update ξ₀ c ξc
      have hξ_mem : ∀ k, ξ k ∈ Set.Icc (0 : ℝ) 1 := by
        intro k
        by_cases hk : k = c
        · subst hk; simp [ξ, hξc_mem]
        · simp [ξ, hk, hξ₀_mem k]
      refine ⟨ξ, hξ_mem, ?_⟩
      have hmat_eq : (Matrix.of fun i j =>
          if j = c then iteratedDeriv (c.val + 1) (φ i) ξc else M i j) =
          Matrix.of fun i j : Fin d =>
            if d - (m + 1) ≤ j.val then iteratedDeriv (j.val + 1) (φ i) (ξ j)
            else deriv (φ i) (t j) := by
        ext i j
        simp only [Matrix.of_apply, M, ξ]
        by_cases hj : j = c
        · subst hj
          simp only [↓reduceIte, Function.update_self, c]
          rw [if_pos (le_refl _)]
        · rw [if_neg hj, Function.update_of_ne hj]
          have hne : j.val ≠ d - (m + 1) := fun heq => hj (Fin.ext heq)
          have hiff : (d - m ≤ j.val) ↔ (d - (m + 1) ≤ j.val) := by omega
          by_cases hcond : d - m ≤ j.val
          · rw [if_pos hcond, if_pos (hiff.mp hcond)]
          · rw [if_neg hcond, if_neg (fun h' => hcond (hiff.mpr h'))]
      have hfilter_eq : Finset.univ.filter (fun k : Fin d => d - (m + 1) ≤ k.val) =
          insert c (Finset.univ.filter (fun k : Fin d => d - m ≤ k.val)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, c]
        omega
      have hc_not_mem : c ∉ Finset.univ.filter (fun k : Fin d => d - m ≤ k.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, c]
        omega
      rw [hfilter_eq, Finset.prod_insert hc_not_mem]
      rw [hdet₀, hhtc_eq, hhd, hmat_eq]
      simp only [P, Slt]
      ring

theorem prove_claim_2 : claim_2 := by
  intro d _ hd φ hφ hw
  let Kset : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
  have hK_compact : IsCompact Kset := isCompact_univ_pi fun _ => isCompact_Icc
  have hK_nonempty : Kset.Nonempty := ⟨fun _ => 0, fun _ _ => ⟨le_refl 0, zero_le_one⟩⟩
  let Wabs : (Fin d → ℝ) → ℝ := fun t => |(wronskianMatrix φ t).det|
  have hW_cont : Continuous Wabs :=
    (Continuous.matrix_det (continuous_pi fun j => continuous_pi fun s =>
      ((hφ j).continuous_iteratedDeriv (s.val + 1) (by simp)).comp (continuous_apply s))).abs
  rcases hK_compact.exists_isMinOn hK_nonempty hW_cont.continuousOn with ⟨tmin, htmin_mem, hmin⟩
  rcases hK_compact.exists_isMaxOn hK_nonempty hW_cont.continuousOn with ⟨tmax, htmax_mem, hmax⟩
  have hWmin_pos : 0 < Wabs tmin :=
    abs_pos.mpr (hw tmin (fun k => htmin_mem k (Set.mem_univ k)))
  have hWmax_pos : 0 < Wabs tmax :=
    lt_of_lt_of_le hWmin_pos (hmax htmin_mem)
  let D : ℝ := ∏ k : Fin d, (k.val.factorial : ℝ)
  have hD_pos : 0 < D :=
    Finset.prod_pos fun k _ => Nat.cast_pos.mpr (Nat.factorial_pos k.val)
  refine ⟨Wabs tmin / D, div_pos hWmin_pos hD_pos, Wabs tmax / D, div_pos hWmax_pos hD_pos, ?_⟩
  intro t ht
  by_cases hinj : Function.Injective t
  · rcases generalized_rolle_step φ hφ t hinj ht d (le_refl d) with ⟨ξ, hξ_mem, hdet⟩
    have hf_all : Finset.univ.filter (fun k : Fin d => d - d ≤ k.val) = Finset.univ := by
      ext k; simp
    rw [hf_all] at hdet
    have hmat_w : (Matrix.of fun i j : Fin d =>
        if d - d ≤ j.val then iteratedDeriv (j.val + 1) (φ i) (ξ j)
        else deriv (φ i) (t j)) = wronskianMatrix φ ξ := by
      ext i j; simp [wronskianMatrix]
    rw [hmat_w] at hdet
    have hdet_abs : |(firstDerivMatrix φ t).det| =
        ((∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j => i < j), |t i - t j|) / D) * Wabs ξ := by
      rw [hdet, abs_mul, Finset.prod_div_distrib, abs_div, abs_of_pos hD_pos]
      congr 2
      rw [Finset.abs_prod]
      have hswap : (∏ k : Fin d, |∏ l ∈ Finset.univ.filter (fun l => l < k), (t k - t l)|) =
          ∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j => i < j), |t i - t j| := by
        simp_rw [Finset.abs_prod]
        rw [← Finset.prod_sigma (Finset.univ : Finset (Fin d))
              (fun k => Finset.univ.filter (fun l : Fin d => l < k))
              (fun p => |t p.1 - t p.2|),
            ← Finset.prod_sigma (Finset.univ : Finset (Fin d))
              (fun i => Finset.univ.filter (fun j : Fin d => i < j))
              (fun p => |t p.1 - t p.2|)]
        refine Finset.prod_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
          exact hp
        · intro p₁ _ p₂ _ heq
          cases p₁; cases p₂
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          rcases heq with ⟨rfl, rfl⟩
          rfl
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
          exact ⟨⟨q.2, q.1⟩, by simp [hq], rfl⟩
        · intro p _
          exact abs_sub_comm (t p.1) (t p.2)
      exact hswap
    have hξK : ξ ∈ Kset := fun k _ => hξ_mem k
    have hP_nonneg : 0 ≤ ∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j => i < j), |t i - t j| :=
      Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => abs_nonneg _
    rw [hdet_abs]
    constructor
    · have h1 : Wabs tmin ≤ Wabs ξ := hmin hξK
      calc Wabs tmin / D * (∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j => i < j), |t i - t j|)
          = ((∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j => i < j), |t i - t j|) / D) * Wabs tmin := by ring
        _ ≤ ((∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j => i < j), |t i - t j|) / D) * Wabs ξ :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hP_nonneg (le_of_lt hD_pos))
    · have h2 : Wabs ξ ≤ Wabs tmax := hmax hξK
      calc ((∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j => i < j), |t i - t j|) / D) * Wabs ξ
          ≤ ((∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j => i < j), |t i - t j|) / D) * Wabs tmax :=
          mul_le_mul_of_nonneg_left h2 (div_nonneg hP_nonneg (le_of_lt hD_pos))
        _ = Wabs tmax / D * (∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j => i < j), |t i - t j|) := by ring
  · rw [Function.not_injective_iff] at hinj
    rcases hinj with ⟨i, j, hij_eq, hij_ne⟩
    have hdet0 : (firstDerivMatrix φ t).det = 0 :=
      Matrix.det_zero_of_column_eq hij_ne fun r => by simp [firstDerivMatrix, hij_eq]
    have hprod0 : (∏ a : Fin d, ∏ b ∈ Finset.univ.filter (fun b => a < b), |t a - t b|) = 0 := by
      rcases lt_or_gt_of_ne hij_ne with hlt | hgt
      · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
          (by simp [hij_eq])
      · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)
          (by simp [hij_eq])
    simp [hdet0, hprod0]

private theorem det_column_diff_scale {m : ℕ} (v w : Fin m → Fin (2 * m) → ℝ)
    (s : Fin m → ℝ) (hs : ∀ k, s k ≠ 0) :
    (Matrix.of fun (i j : Fin (2 * m)) =>
      if j.val % 2 = 0 then v ⟨j.val / 2, by omega⟩ i
      else (w ⟨j.val / 2, by omega⟩ i - v ⟨j.val / 2, by omega⟩ i) / s ⟨j.val / 2, by omega⟩).det =
    (∏ k : Fin m, (s k)⁻¹) *
      (Matrix.of fun (i j : Fin (2 * m)) =>
        if j.val % 2 = 0 then v ⟨j.val / 2, by omega⟩ i
        else w ⟨j.val / 2, by omega⟩ i).det := by
  let P : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
    Matrix.of fun a b =>
      if a = b then
        if b.val % 2 = 0 then 1 else (s ⟨b.val / 2, by omega⟩)⁻¹
      else if b.val % 2 = 1 ∧ a.val + 1 = b.val then -(s ⟨b.val / 2, by omega⟩)⁻¹
      else 0
  let A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
    Matrix.of fun i j =>
      if j.val % 2 = 0 then v ⟨j.val / 2, by omega⟩ i
      else w ⟨j.val / 2, by omega⟩ i
  have hmul : A * P = Matrix.of fun i j =>
      if j.val % 2 = 0 then v ⟨j.val / 2, by omega⟩ i
      else (w ⟨j.val / 2, by omega⟩ i - v ⟨j.val / 2, by omega⟩ i) / s ⟨j.val / 2, by omega⟩ := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, A, P]
    by_cases hev : j.val % 2 = 0
    · rw [if_pos hev]
      rw [Finset.sum_eq_single j]
      · simp [hev]
      · intro a _ ha
        have h1 : ¬ (j.val % 2 = 1 ∧ a.val + 1 = j.val) := by omega
        simp [ha, h1]
      · intro h; exact absurd (Finset.mem_univ j) h
    · have hodd : j.val % 2 = 1 := by omega
      have hj_pos : 0 < j.val := by omega
      let jprev : Fin (2 * m) := ⟨j.val - 1, by omega⟩
      have hjprev_ne : jprev ≠ j := by
        intro h; have := congrArg Fin.val h; simp [jprev] at this; omega
      rw [if_neg hev]
      rw [Finset.sum_eq_add jprev j hjprev_ne]
      · have hp_ev : jprev.val % 2 = 0 := by simp [jprev]; omega
        have hp_div : jprev.val / 2 = j.val / 2 := by simp [jprev]; omega
        have hp_succ : jprev.val + 1 = j.val := by simp [jprev]; omega
        have hidx : (⟨jprev.val / 2, by omega⟩ : Fin m) = ⟨j.val / 2, by omega⟩ :=
          Fin.ext hp_div
        simp only [hp_ev, ↓reduceIte, hjprev_ne, hodd, hp_succ, and_self, hidx, div_eq_mul_inv,
          one_ne_zero]
        ring
      · intro a _ ⟨ha1, ha2⟩
        have h1 : ¬ (j.val % 2 = 1 ∧ a.val + 1 = j.val) := by
          rintro ⟨_, h⟩
          apply ha1
          ext; simp [jprev]; omega
        simp [ha2, h1]
      · intro h; exact absurd (Finset.mem_univ jprev) h
      · intro h; exact absurd (Finset.mem_univ j) h
  have hP_tri : P.BlockTriangular id := by
    intro a b hab
    simp only [id_eq] at hab
    have hne : a ≠ b := ne_of_gt hab
    have hnsucc : ¬ (b.val % 2 = 1 ∧ a.val + 1 = b.val) := by
      rintro ⟨_, h⟩
      have : b.val < a.val := hab
      omega
    simp [P, hne, hnsucc]
  have hP_det : P.det = ∏ k : Fin m, (s k)⁻¹ := by
    rw [Matrix.det_of_upperTriangular hP_tri]
    have hdiag : (∏ j : Fin (2 * m), P j j) =
        ∏ k : Fin m, (P ⟨2 * k.val, by omega⟩ ⟨2 * k.val, by omega⟩ *
          P ⟨2 * k.val + 1, by omega⟩ ⟨2 * k.val + 1, by omega⟩) := by
      have h1 : (Finset.univ : Finset (Fin (2 * m))) =
          (Finset.univ.map ⟨fun k : Fin m => (⟨2 * k.val, by omega⟩ : Fin (2 * m)), by
            intro a b h; ext; have h' := congrArg Fin.val h; dsimp at h'; omega⟩) ∪
          (Finset.univ.map ⟨fun k : Fin m => (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m)), by
            intro a b h; ext; have h' := congrArg Fin.val h; dsimp at h'; omega⟩) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
          true_and, true_iff]
        by_cases h : j.val % 2 = 0
        · left; exact ⟨⟨j.val / 2, by omega⟩, by ext; change 2 * (j.val / 2) = j.val; omega⟩
        · right; exact ⟨⟨j.val / 2, by omega⟩, by ext; change 2 * (j.val / 2) + 1 = j.val; omega⟩
      have hdisj : Disjoint
          ((Finset.univ : Finset (Fin m)).map ⟨fun k : Fin m => (⟨2 * k.val, by omega⟩ : Fin (2 * m)), by
            intro a b h; ext; have h' : 2 * a.val = 2 * b.val := congrArg Fin.val h; omega⟩)
          ((Finset.univ : Finset (Fin m)).map ⟨fun k : Fin m => (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m)), by
            intro a b h; ext; have h' : 2 * a.val + 1 = 2 * b.val + 1 := congrArg Fin.val h; omega⟩) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and] at hj1 hj2
        rcases hj1 with ⟨a, rfl⟩
        rcases hj2 with ⟨b, hb⟩
        have h' : 2 * b.val + 1 = 2 * a.val := congrArg Fin.val hb
        omega
      rw [h1, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map, ← Finset.prod_mul_distrib]
      rfl
    rw [hdiag]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [P, Matrix.of_apply, ↓reduceIte]
    have h0 : (2 * k.val) % 2 = 0 := by omega
    have h1 : ¬ ((2 * k.val + 1) % 2 = 0) := by omega
    have hdiv : (2 * k.val + 1) / 2 = k.val := by omega
    rw [ite_eq_left_iff.mpr (fun h => absurd h0 h), ite_eq_right_iff.mpr (fun h => absurd h h1), one_mul]
    congr 2
    exact Fin.ext hdiv
  rw [← hmul, Matrix.det_mul, hP_det, mul_comm]

theorem prove_claim_3 : claim_3 := by
  intro m hm φ hφ hw δ hδ
  rcases prove_claim_2 (2 * m) ⟨m, by omega⟩ (by omega) φ hφ hw with ⟨c₁, hc₁, _, _, hbound⟩
  let c : ℝ := (c₁ / 2) * (δ / 2) ^ (2 * m * (m - 1))
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, ?_⟩
  intro t ht hsep
  let σ : Fin m → ℝ := fun k => if t k < 1 / 2 then 1 else -1
  have hσ_abs : ∀ k, |σ k| = 1 := by
    intro k; simp only [σ]; split_ifs <;> norm_num
  have hσ_ne : ∀ k, σ k ≠ 0 := by
    intro k; simp only [σ]; split_ifs <;> norm_num
  let u : ℝ → Fin (2 * m) → ℝ := fun s j =>
    if j.val % 2 = 0 then t ⟨j.val / 2, by omega⟩
    else t ⟨j.val / 2, by omega⟩ + σ ⟨j.val / 2, by omega⟩ * s
  let B : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := fun s =>
    Matrix.of fun i j =>
      if j.val % 2 = 0 then deriv (φ i) (t ⟨j.val / 2, by omega⟩)
      else (deriv (φ i) (t ⟨j.val / 2, by omega⟩ + σ ⟨j.val / 2, by omega⟩ * s) -
            deriv (φ i) (t ⟨j.val / 2, by omega⟩)) / (σ ⟨j.val / 2, by omega⟩ * s)
  have htend : Filter.Tendsto (fun s => |(B s).det|) (nhdsWithin 0 (Set.Ioi 0))
      (nhds |(wedgeMatrix φ t).det|) := by
    have hmat_tend : Filter.Tendsto B (nhdsWithin 0 (Set.Ioi 0)) (nhds (wedgeMatrix φ t)) := by
      change Filter.Tendsto (fun s i j => B s i j) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (fun i j => wedgeMatrix φ t i j))
      rw [tendsto_pi_nhds]
      intro i
      rw [tendsto_pi_nhds]
      intro j
      simp only [B, wedgeMatrix, Matrix.of_apply]
      by_cases hev : j.val % 2 = 0
      · simp only [hev, ↓reduceIte]
        exact tendsto_const_nhds
      · simp only [hev, ↓reduceIte]
        let k : Fin m := ⟨j.val / 2, by omega⟩
        have htop : (⊤ : WithTop ℕ∞) = ⊤ + 1 := rfl
        have hdiff : HasDerivAt (deriv (φ i)) (iteratedDeriv 2 (φ i) (t k)) (t k) := by
          have hd : DifferentiableAt ℝ (deriv (φ i)) (t k) :=
            ((contDiff_succ_iff_deriv.mp (htop ▸ hφ i)).2.2).differentiable (by simp) (t k)
          rw [iteratedDeriv_succ']
          simpa [iteratedDeriv_one] using hd.hasDerivAt
        have hslope := hdiff.tendsto_slope_zero
        have hlin : Filter.Tendsto (fun s : ℝ => σ k * s) (nhdsWithin 0 (Set.Ioi 0))
            (nhdsWithin 0 ({0}ᶜ)) := by
          rw [tendsto_nhdsWithin_iff]
          constructor
          · have : Filter.Tendsto (fun s : ℝ => σ k * s) (nhdsWithin 0 (Set.Ioi 0)) (nhds (σ k * 0)) :=
              (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            simpa using this
          · filter_upwards [self_mem_nhdsWithin] with s hs
            exact mul_ne_zero (hσ_ne k) (ne_of_gt hs)
        have hcomp := hslope.comp hlin
        refine hcomp.congr fun s => ?_
        simp only [Function.comp_apply, smul_eq_mul, div_eq_inv_mul, k]
    have hdet_cont : Continuous (fun M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ => |M.det|) :=
      (continuous_id.matrix_det).abs
    exact (hdet_cont.continuousAt.tendsto).comp hmat_tend
  have hge_ev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      c₁ * (δ / 2) ^ (2 * m * (m - 1)) ≤ |(B s).det| := by
    have hpos_r : 0 < min ((1 : ℝ) / 2) (δ / 4) := lt_min (by norm_num) (by linarith)
    filter_upwards [Ioo_mem_nhdsGT hpos_r] with s hs
    have hs_pos : 0 < s := hs.1
    have hs_lt1 : s < 1 / 2 := lt_of_lt_of_le hs.2 (min_le_left _ _)
    have hs_lt2 : s < δ / 4 := lt_of_lt_of_le hs.2 (min_le_right _ _)
    have hu_mem : ∀ j : Fin (2 * m), u s j ∈ Set.Icc (0 : ℝ) 1 := by
      intro j
      simp only [u]
      split_ifs
      · exact ht _
      · let k : Fin m := ⟨j.val / 2, by omega⟩
        have htk := ht k
        simp only [Set.mem_Icc] at htk ⊢
        simp only [σ]
        split_ifs with hlt
        · constructor <;> linarith
        · constructor <;> linarith
    have hB_det : |(B s).det| = |(firstDerivMatrix φ (u s)).det| / s ^ m := by
      have h1 := det_column_diff_scale
        (fun k i => deriv (φ i) (t k))
        (fun k i => deriv (φ i) (t k + σ k * s))
        (fun k => σ k * s)
        (fun k => mul_ne_zero (hσ_ne k) (ne_of_gt hs_pos))
      have hB_eq : B s = Matrix.of fun i j : Fin (2 * m) =>
          if j.val % 2 = 0 then deriv (φ i) (t ⟨j.val / 2, by omega⟩)
          else (deriv (φ i) (t ⟨j.val / 2, by omega⟩ + σ ⟨j.val / 2, by omega⟩ * s) -
                deriv (φ i) (t ⟨j.val / 2, by omega⟩)) / (σ ⟨j.val / 2, by omega⟩ * s) := rfl
      have hA_eq : firstDerivMatrix φ (u s) = Matrix.of fun i j : Fin (2 * m) =>
          if j.val % 2 = 0 then deriv (φ i) (t ⟨j.val / 2, by omega⟩)
          else deriv (φ i) (t ⟨j.val / 2, by omega⟩ + σ ⟨j.val / 2, by omega⟩ * s) := by
        ext i j; simp only [firstDerivMatrix, u, Matrix.of_apply]; split_ifs <;> rfl
      rw [hB_eq, h1, ← hA_eq, abs_mul, Finset.abs_prod]
      have hprod_inv : (∏ k : Fin m, |(σ k * s)⁻¹|) = (s ^ m)⁻¹ := by
        simp_rw [abs_inv, abs_mul, hσ_abs, one_mul, abs_of_pos hs_pos]
        rw [Finset.prod_const, Finset.card_fin, inv_pow]
      rw [hprod_inv, div_eq_inv_mul]
    have hlow := (hbound (u s) hu_mem).1
    rw [hB_det]
    have hsm_pos : 0 < s ^ m := pow_pos hs_pos m
    rw [le_div_iff₀ hsm_pos]
    calc c₁ * (δ / 2) ^ (2 * m * (m - 1)) * s ^ m
        ≤ c₁ * (∏ a : Fin (2 * m), ∏ b ∈ Finset.univ.filter (fun b => a < b), |u s a - u s b|) := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hc₁)
          let pairs : Finset (Fin (2 * m) × Fin (2 * m)) :=
            Finset.univ.filter fun p => p.1 < p.2
          have hpair_prod : (∏ a : Fin (2 * m), ∏ b ∈ Finset.univ.filter (fun b => a < b),
              |u s a - u s b|) = ∏ p ∈ pairs, |u s p.1 - u s p.2| := by
            rw [← Finset.prod_sigma (Finset.univ : Finset (Fin (2 * m)))
              (fun a => Finset.univ.filter (fun b : Fin (2 * m) => a < b))
              (fun p => |u s p.1 - u s p.2|)]
            refine Finset.prod_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_ ?_
            · intro p hp
              simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and, pairs] at hp ⊢
              exact hp
            · intro p₁ _ p₂ _ heq
              cases p₁; cases p₂
              simp only [Prod.mk.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩
              rfl
            · intro q hq
              simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
              exact ⟨⟨q.1, q.2⟩, by simp [hq], rfl⟩
            · intro p _; rfl
          rw [hpair_prod]
          let sameBlock : Finset (Fin (2 * m) × Fin (2 * m)) :=
            pairs.filter fun p => p.1.val / 2 = p.2.val / 2
          let diffBlock : Finset (Fin (2 * m) × Fin (2 * m)) :=
            pairs.filter fun p => p.1.val / 2 ≠ p.2.val / 2
          have hsplit : pairs = sameBlock ∪ diffBlock := by
            ext p
            simp only [sameBlock, diffBlock, Finset.mem_union, Finset.mem_filter]
            tauto
          have hdisj : Disjoint sameBlock diffBlock := by
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            exact (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2
          rw [hsplit, Finset.prod_union hdisj, mul_comm]
          have hsame_eq : (∏ p ∈ sameBlock, |u s p.1 - u s p.2|) = s ^ m := by
            have hbij : sameBlock = (Finset.univ : Finset (Fin m)).map
                ⟨fun k : Fin m => ((⟨2 * k.val, by omega⟩ : Fin (2 * m)),
                  (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m))), by
                  intro a b h
                  have h1 : 2 * a.val = 2 * b.val := congrArg (fun p : Fin (2 * m) × Fin (2 * m) => p.1.val) h
                  exact Fin.ext (by omega)⟩ := by
              ext ⟨a, b⟩
              simp only [sameBlock, pairs, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_map]
              constructor
              · rintro ⟨hlt, hdiv⟩
                have ha : a.val < b.val := hlt
                have halt : a.val < 2 * m := a.isLt
                have hblt : b.val < 2 * m := b.isLt
                refine ⟨⟨a.val / 2, by omega⟩, ?_⟩
                change (⟨2 * (a.val / 2), _⟩, ⟨2 * (a.val / 2) + 1, _⟩) = (a, b)
                simp only [Prod.mk.injEq, Fin.ext_iff]
                omega
              · rintro ⟨k, hk⟩
                have ha : 2 * k.val = a.val := congrArg (fun p : Fin (2 * m) × Fin (2 * m) => p.1.val) hk
                have hb : 2 * k.val + 1 = b.val := congrArg (fun p : Fin (2 * m) × Fin (2 * m) => p.2.val) hk
                constructor
                · change a.val < b.val; omega
                · omega
            rw [hbij, Finset.prod_map]
            have hterm : ∀ k : Fin m,
                |u s ⟨2 * k.val, by omega⟩ - u s ⟨2 * k.val + 1, by omega⟩| = s := by
              intro k
              simp only [u]
              have h0 : (2 * k.val) % 2 = 0 := by omega
              have h1 : ¬ ((2 * k.val + 1) % 2 = 0) := by omega
              have hd0 : (2 * k.val) / 2 = k.val := by omega
              have hd1 : (2 * k.val + 1) / 2 = k.val := by omega
              rw [ite_eq_left_iff.mpr (fun h => absurd h0 h),
                  ite_eq_right_iff.mpr (fun h => absurd h h1)]
              have hk0 : (⟨(2 * k.val) / 2, by omega⟩ : Fin m) = k := Fin.ext hd0
              have hk1 : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin m) = k := Fin.ext hd1
              rw [hk0, hk1]
              have hsub : t k - (t k + σ k * s) = -(σ k * s) := by ring
              rw [hsub, abs_neg, abs_mul, hσ_abs, one_mul, abs_of_pos hs_pos]
            exact (Finset.prod_congr rfl fun k _ => hterm k).trans
              (by rw [Finset.prod_const, Finset.card_fin])
          have hdiff_card : diffBlock.card = 2 * m * (m - 1) := by
            have hpairs_card : pairs.card = m * (2 * m - 1) := by
              have h2 : 2 * pairs.card = (2 * m) * (2 * m - 1) := by
                have hoff : (Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * m) => p.1 ≠ p.2) =
                    pairs ∪ pairs.map ⟨Prod.swap, Prod.swap_injective⟩ := by
                  ext ⟨a, b⟩
                  simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                    Finset.mem_map, Function.Embedding.coeFn_mk, Prod.swap]
                  constructor
                  · intro hne
                    rcases lt_or_gt_of_ne hne with hlt | hgt
                    · left; exact hlt
                    · right; exact ⟨(b, a), hgt, rfl⟩
                  · rintro (hlt | ⟨⟨x, y⟩, hlt, heq⟩)
                    · exact ne_of_lt hlt
                    · simp only [Prod.mk.injEq] at heq
                      rcases heq with ⟨rfl, rfl⟩
                      exact ne_of_gt hlt
                have hdisj2 : Disjoint pairs (pairs.map ⟨Prod.swap, Prod.swap_injective⟩) := by
                  rw [Finset.disjoint_left]
                  intro ⟨a, b⟩ h1 h2
                  simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                    Function.Embedding.coeFn_mk, Prod.swap] at h1 h2
                  rcases h2 with ⟨⟨x, y⟩, hxy, heq⟩
                  simp only [Prod.mk.injEq] at heq
                  rcases heq with ⟨rfl, rfl⟩
                  exact lt_asymm h1 hxy
                have hcard_off : (Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * m) =>
                    p.1 ≠ p.2).card = (2 * m) * (2 * m - 1) := by
                  have hdiag_split : (Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))) =
                      (Finset.univ.filter fun p => p.1 ≠ p.2) ∪
                      (Finset.univ.filter fun p => p.1 = p.2) := by
                    ext p; simp; tauto
                  have hd_disj : Disjoint
                      (Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * m) => p.1 ≠ p.2)
                      (Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * m) => p.1 = p.2) := by
                    rw [Finset.disjoint_left]; intro p h1 h2; exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
                  have hdiag_card : (Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * m) =>
                      p.1 = p.2).card = 2 * m := by
                    have hmap : (Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * m) =>
                        p.1 = p.2) = (Finset.univ : Finset (Fin (2 * m))).map
                        ⟨fun x => (x, x), fun a b h => (Prod.mk.inj h).1⟩ := by
                      ext ⟨a, b⟩
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
                      constructor
                      · intro hab
                        subst hab
                        exact ⟨a, rfl⟩
                      · rintro ⟨x, hx⟩
                        have h1 := (Prod.mk.inj hx).1
                        have h2 := (Prod.mk.inj hx).2
                        exact h1.symm.trans h2
                    rw [hmap, Finset.card_map, Finset.card_fin]
                  have htot := congrArg Finset.card hdiag_split
                  rw [Finset.card_union_of_disjoint hd_disj, hdiag_card, Finset.card_univ,
                    Fintype.card_prod, Fintype.card_fin] at htot
                  have : 2 * m * (2 * m - 1) + 2 * m = 2 * m * (2 * m) := by
                    cases m with
                    | zero => omega
                    | succ n =>
                      have hsub : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
                      rw [hsub]; ring
                  omega
                rw [hoff, Finset.card_union_of_disjoint hdisj2, Finset.card_map] at hcard_off
                omega
              have hmul_eq : 2 * (m * (2 * m - 1)) = 2 * m * (2 * m - 1) := by ring
              omega
            have hsame_card : sameBlock.card = m := by
              have hbij : sameBlock = (Finset.univ : Finset (Fin m)).map
                  ⟨fun k : Fin m => ((⟨2 * k.val, by omega⟩ : Fin (2 * m)),
                    (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m))), by
                    intro a b h
                    have h1 : 2 * a.val = 2 * b.val := congrArg (fun p : Fin (2 * m) × Fin (2 * m) => p.1.val) h
                    exact Fin.ext (by omega)⟩ := by
                ext ⟨a, b⟩
                simp only [sameBlock, pairs, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_map]
                constructor
                · rintro ⟨hlt, hdiv⟩
                  have ha : a.val < b.val := hlt
                  have halt : a.val < 2 * m := a.isLt
                  have hblt : b.val < 2 * m := b.isLt
                  refine ⟨⟨a.val / 2, by omega⟩, ?_⟩
                  change (⟨2 * (a.val / 2), _⟩, ⟨2 * (a.val / 2) + 1, _⟩) = (a, b)
                  simp only [Prod.mk.injEq, Fin.ext_iff]
                  omega
                · rintro ⟨k, hk⟩
                  have ha : 2 * k.val = a.val := congrArg (fun p : Fin (2 * m) × Fin (2 * m) => p.1.val) hk
                  have hb : 2 * k.val + 1 = b.val := congrArg (fun p : Fin (2 * m) × Fin (2 * m) => p.2.val) hk
                  constructor
                  · change a.val < b.val; omega
                  · omega
              rw [hbij, Finset.card_map, Finset.card_fin]
            have htot := congrArg Finset.card hsplit
            rw [Finset.card_union_of_disjoint hdisj, hpairs_card, hsame_card] at htot
            cases m with
            | zero => omega
            | succ n =>
              have h1 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
              have h2 : (n + 1) - 1 = n := by omega
              rw [h1] at htot
              rw [h2]
              linarith
          have hdiff_ge : (δ / 2) ^ (2 * m * (m - 1)) ≤ ∏ p ∈ diffBlock, |u s p.1 - u s p.2| := by
            rw [← hdiff_card, ← Finset.prod_const]
            refine Finset.prod_le_prod₀ (fun _ _ => by linarith) fun p hp => ?_
            rcases Finset.mem_filter.mp hp with ⟨hp_pairs, hne_div⟩
            have hlt_ab : p.1.val < p.2.val := (Finset.mem_filter.mp hp_pairs).2
            let k1 : Fin m := ⟨p.1.val / 2, by omega⟩
            let k2 : Fin m := ⟨p.2.val / 2, by omega⟩
            have hk_lt : k1 < k2 := by
              change p.1.val / 2 < p.2.val / 2
              omega
            have htk : δ ≤ t k2 - t k1 := hsep k1 k2 hk_lt
            have hu1 : |u s p.1 - t k1| ≤ s := by
              simp only [u, k1]
              split_ifs
              · simp [le_of_lt hs_pos]
              · have : t ⟨p.1.val / 2, by omega⟩ + σ ⟨p.1.val / 2, by omega⟩ * s -
                    t ⟨p.1.val / 2, by omega⟩ = σ ⟨p.1.val / 2, by omega⟩ * s := by ring
                rw [this, abs_mul, hσ_abs, one_mul, abs_of_pos hs_pos]
            have hu2 : |u s p.2 - t k2| ≤ s := by
              simp only [u, k2]
              split_ifs
              · simp [le_of_lt hs_pos]
              · have : t ⟨p.2.val / 2, by omega⟩ + σ ⟨p.2.val / 2, by omega⟩ * s -
                    t ⟨p.2.val / 2, by omega⟩ = σ ⟨p.2.val / 2, by omega⟩ * s := by ring
                rw [this, abs_mul, hσ_abs, one_mul, abs_of_pos hs_pos]
            have htri1 : u s p.1 - t k1 ≤ s := (abs_le.mp hu1).2
            have htri2 : -(u s p.2 - t k2) ≤ s := by linarith [(abs_le.mp hu2).1]
            have hdiff_lb : δ / 2 ≤ u s p.2 - u s p.1 := by linarith
            calc δ / 2 ≤ u s p.2 - u s p.1 := hdiff_lb
              _ ≤ |u s p.2 - u s p.1| := le_abs_self _
              _ = |u s p.1 - u s p.2| := abs_sub_comm _ _
          rw [hsame_eq]
          exact mul_le_mul_of_nonneg_left hdiff_ge (le_of_lt hsm_pos)
      _ ≤ |(firstDerivMatrix φ (u s)).det| := hlow
  have hlim_ge : c₁ * (δ / 2) ^ (2 * m * (m - 1)) ≤ |(wedgeMatrix φ t).det| :=
    ge_of_tendsto htend hge_ev
  have hc_lt : c < c₁ * (δ / 2) ^ (2 * m * (m - 1)) := by
    have hpow_pos : 0 < (δ / 2) ^ (2 * m * (m - 1)) := by positivity
    simp only [c]
    nlinarith
  exact lt_of_lt_of_le hc_lt hlim_ge

private theorem det_fin_four_lower_two (a b c d e f g h k : ℝ) :
    (Matrix.of ![![(1 : ℝ), 0, 0, 0],
                 ![a, 2, 0, 0],
                 ![b, c, d, e],
                 ![f, g, h, k]]).det = 2 * (d * k - h * e) := by
  simp [Matrix.det_succ_row_zero, Matrix.det_fin_two, Fin.sum_univ_succ]
  ring

theorem refute_claim_4 : ¬ claim_4 := by
  intro h4
  let φ : Fin 4 → ℝ → ℝ :=
    ![fun x => x, fun x => x ^ (2 : ℕ), fun x => x ^ (3 : ℕ), fun x => x ^ (4 : ℕ)]
  have hsmooth : ∀ j : Fin 4, ContDiff ℝ ⊤ (φ j) := by
    intro j
    fin_cases j
    · exact contDiff_id
    · exact contDiff_id.pow 2
    · exact contDiff_id.pow 3
    · exact contDiff_id.pow 4
  have hlhs : (∀ t : Fin 4 → ℝ, (∀ k, t k ∈ Set.Icc (0 : ℝ) 1) → (wronskianMatrix φ t).det ≠ 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, φ 0 t = t ∧ φ 1 t = t ^ (2 : ℕ)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, c < |iteratedDeriv 3 (φ 2) t|) := by
    refine ⟨?_, ?_, ?_⟩
    · intro t _
      have hmat : wronskianMatrix φ t =
          Matrix.of ![![(1 : ℝ), 0, 0, 0],
                      ![2 * t 0, 2, 0, 0],
                      ![iteratedDeriv 1 (fun x : ℝ => x ^ (3 : ℕ)) (t 0),
                        iteratedDeriv 2 (fun x : ℝ => x ^ (3 : ℕ)) (t 1),
                        6, 0],
                      ![iteratedDeriv 1 (fun x : ℝ => x ^ (4 : ℕ)) (t 0),
                        iteratedDeriv 2 (fun x : ℝ => x ^ (4 : ℕ)) (t 1),
                        24 * t 2, 24]] := by
        ext j s
        fin_cases j <;> fin_cases s <;>
          simp [wronskianMatrix, φ, iterDeriv_id, iterDeriv_cube_3, iterDeriv_cube_4,
            iterDeriv_fourth_3, iterDeriv_fourth_4]
      rw [hmat, det_fin_four_lower_two]
      norm_num
    · intro t _
      exact ⟨rfl, rfl⟩
    · refine ⟨1, zero_lt_one, fun t _ => ?_⟩
      simp only [φ, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, iterDeriv_cube_3]
      norm_num
  have hrhs := (h4 φ hsmooth).mp hlhs
  rcases hrhs.2 with ⟨c, hc_pos, h2, _⟩
  have h0 := h2 0 ⟨le_refl 0, zero_le_one⟩
  simp only [φ, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, iterDeriv_cube_2,
    mul_zero, abs_zero] at h0
  linarith

private theorem iteratedDeriv_eq_on_Icc {f g : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g)
    (heq : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = g t) :
    ∀ (k : ℕ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → iteratedDeriv k f t = iteratedDeriv k g t := by
  intro k t ht
  have hud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have h1 : iteratedDerivWithin k f (Set.Icc (0 : ℝ) 1) t = iteratedDeriv k f t :=
    iteratedDerivWithin_eq_iteratedDeriv hud (hf.contDiffAt.of_le le_top) ht
  have h2 : iteratedDerivWithin k g (Set.Icc (0 : ℝ) 1) t = iteratedDeriv k g t :=
    iteratedDerivWithin_eq_iteratedDeriv hud (hg.contDiffAt.of_le le_top) ht
  rw [← h1, ← h2]
  exact iteratedDerivWithin_congr heq ht

theorem prove_claim_5 : claim_5 := by
  intro φ hφ
  have hdet_eq : (∀ t ∈ Set.Icc (0 : ℝ) 1, φ 0 t = t ∧ φ 1 t = t ^ (2 : ℕ)) →
      ∀ t : Fin 4 → ℝ, (∀ k, t k ∈ Set.Icc (0 : ℝ) 1) →
        (wronskianMatrix φ t).det =
          2 * (Matrix.of ![![iteratedDeriv 3 (φ 2) (t 2), iteratedDeriv 3 (φ 3) (t 2)],
                           ![iteratedDeriv 4 (φ 2) (t 3), iteratedDeriv 4 (φ 3) (t 3)]]).det := by
    intro h01 t ht
    have hf0 : ∀ k, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        iteratedDeriv k (φ 0) u = iteratedDeriv k (fun x : ℝ => x) u :=
      iteratedDeriv_eq_on_Icc (hφ 0) contDiff_id (fun u hu => (h01 u hu).1)
    have hf1 : ∀ k, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        iteratedDeriv k (φ 1) u = iteratedDeriv k (fun x : ℝ => x ^ (2 : ℕ)) u :=
      iteratedDeriv_eq_on_Icc (hφ 1) (contDiff_id.pow 2) (fun u hu => (h01 u hu).2)
    have hmat : wronskianMatrix φ t =
        Matrix.of ![![(1 : ℝ), 0, 0, 0],
                    ![2 * t 0, 2, 0, 0],
                    ![iteratedDeriv 1 (φ 2) (t 0), iteratedDeriv 2 (φ 2) (t 1),
                      iteratedDeriv 3 (φ 2) (t 2), iteratedDeriv 4 (φ 2) (t 3)],
                    ![iteratedDeriv 1 (φ 3) (t 0), iteratedDeriv 2 (φ 3) (t 1),
                      iteratedDeriv 3 (φ 3) (t 2), iteratedDeriv 4 (φ 3) (t 3)]] := by
      ext j s
      fin_cases j <;> fin_cases s <;>
        simp [wronskianMatrix, hf0, hf1, ht 0, ht 1, ht 2, ht 3, iterDeriv_id, iterDeriv_sq]
    rw [hmat, det_fin_four_lower_two, Matrix.det_fin_two]
    simp
  constructor
  · rintro ⟨hw, h01, ⟨c₁, hc₁, h3⟩⟩
    refine ⟨h01, ?_⟩
    let D2 : ℝ × ℝ → ℝ := fun p =>
      |(Matrix.of ![![iteratedDeriv 3 (φ 2) p.1, iteratedDeriv 3 (φ 3) p.1],
                    ![iteratedDeriv 4 (φ 2) p.2, iteratedDeriv 4 (φ 3) p.2]]).det|
    have hD2_cont : Continuous D2 := by
      have heq : D2 = fun p =>
          |iteratedDeriv 3 (φ 2) p.1 * iteratedDeriv 4 (φ 3) p.2 -
           iteratedDeriv 3 (φ 3) p.1 * iteratedDeriv 4 (φ 2) p.2| := by
        ext p; simp [D2, Matrix.det_fin_two]
      rw [heq]
      refine Continuous.abs ?_
      exact (((hφ 2).continuous_iteratedDeriv 3 (by simp)).comp continuous_fst |>.mul
             (((hφ 3).continuous_iteratedDeriv 4 (by simp)).comp continuous_snd)).sub
            (((hφ 3).continuous_iteratedDeriv 3 (by simp)).comp continuous_fst |>.mul
             (((hφ 2).continuous_iteratedDeriv 4 (by simp)).comp continuous_snd))
    let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
    have hS_ne : S.Nonempty := ⟨(0, 0), ⟨⟨le_refl 0, zero_le_one⟩, ⟨le_refl 0, zero_le_one⟩⟩⟩
    rcases hS_comp.exists_isMinOn hS_ne hD2_cont.continuousOn with ⟨pmin, hpmin, hmin⟩
    have hDmin_pos : 0 < D2 pmin := by
      let t : Fin 4 → ℝ := ![0, 0, pmin.1, pmin.2]
      have ht : ∀ k, t k ∈ Set.Icc (0 : ℝ) 1 := by
        intro k
        fin_cases k
        · exact ⟨le_refl 0, zero_le_one⟩
        · exact ⟨le_refl 0, zero_le_one⟩
        · exact hpmin.1
        · exact hpmin.2
      have hne := hw t ht
      rw [hdet_eq h01 t ht] at hne
      have h2ne : (Matrix.of ![![iteratedDeriv 3 (φ 2) pmin.1, iteratedDeriv 3 (φ 3) pmin.1],
                               ![iteratedDeriv 4 (φ 2) pmin.2, iteratedDeriv 4 (φ 3) pmin.2]]).det ≠ 0 := by
        intro hz
        apply hne
        simp only [t, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Matrix.cons_val_three] at *
        rw [hz, mul_zero]
      exact abs_pos.mpr h2ne
    refine ⟨min c₁ (D2 pmin / 2), lt_min hc₁ (half_pos hDmin_pos), ?_, ?_⟩
    · intro t ht
      exact lt_of_le_of_lt (min_le_left _ _) (h3 t ht)
    · intro s hs t ht
      have hle : D2 pmin ≤ D2 (s, t) := hmin ⟨hs, ht⟩
      have hlt : min c₁ (D2 pmin / 2) < D2 pmin :=
        lt_of_le_of_lt (min_le_right _ _) (half_lt_self hDmin_pos)
      exact lt_of_lt_of_le hlt hle
  · rintro ⟨h01, ⟨c, hc, h3, hd2⟩⟩
    refine ⟨?_, h01, ⟨c, hc, h3⟩⟩
    intro t ht
    rw [hdet_eq h01 t ht]
    have hpos : 0 < |(Matrix.of ![![iteratedDeriv 3 (φ 2) (t 2), iteratedDeriv 3 (φ 3) (t 2)],
                                  ![iteratedDeriv 4 (φ 2) (t 3), iteratedDeriv 4 (φ 3) (t 3)]]).det| :=
      lt_trans hc (hd2 (t 2) (ht 2) (t 3) (ht 3))
    have hne : (Matrix.of ![![iteratedDeriv 3 (φ 2) (t 2), iteratedDeriv 3 (φ 3) (t 2)],
                            ![iteratedDeriv 4 (φ 2) (t 3), iteratedDeriv 4 (φ 3) (t 3)]]).det ≠ 0 :=
      abs_pos.mp hpos
    exact mul_ne_zero two_ne_zero hne

private theorem pointwise_bilinear_12 {K : ℕ} (hK : 1 ≤ K) (z : Fin K → ℂ) :
    ‖∑ k : Fin K, z k‖ ^ (12 : ℕ) ≤
      (4 : ℝ) ^ (12 : ℕ) * ∑ k : Fin K, ‖z k‖ ^ (12 : ℕ) +
      (K : ℝ) ^ (18 : ℕ) * ∑ s₁ : Fin K,
        ∑ s₂ ∈ Finset.univ.filter (fun s₂ : Fin K => 2 ≤ |(s₁.val : ℤ) - (s₂.val : ℤ)|),
          ‖z s₁‖ ^ (6 : ℕ) * ‖z s₂‖ ^ (6 : ℕ) := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  rcases Finset.exists_max_image Finset.univ (fun k => ‖z k‖) hne with ⟨j₁, _, hj₁_max⟩
  let M : ℝ := ‖z j₁‖
  have hM_nonneg : 0 ≤ M := norm_nonneg _
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let B : Finset (Fin K) := Finset.univ.filter fun j : Fin K => 2 ≤ |(j₁.val : ℤ) - (j.val : ℤ)|
  let A : Finset (Fin K) := Finset.univ.filter fun j : Fin K => ¬ (2 ≤ |(j₁.val : ℤ) - (j.val : ℤ)|)
  have hsum_nonneg1 : 0 ≤ (4 : ℝ) ^ (12 : ℕ) * ∑ k : Fin K, ‖z k‖ ^ (12 : ℕ) := by
    positivity
  have hsum_nonneg2 : 0 ≤ (K : ℝ) ^ (18 : ℕ) * ∑ s₁ : Fin K,
      ∑ s₂ ∈ Finset.univ.filter (fun s₂ : Fin K => 2 ≤ |(s₁.val : ℤ) - (s₂.val : ℤ)|),
        ‖z s₁‖ ^ (6 : ℕ) * ‖z s₂‖ ^ (6 : ℕ) := by
    positivity
  by_cases hcase : ∀ j ∈ B, ‖z j‖ ≤ M / (K : ℝ)
  · have hA_card : A.card ≤ 3 := by
      let S3 : Finset ℤ := {(j₁.val : ℤ) - 1, (j₁.val : ℤ), (j₁.val : ℤ) + 1}
      have hinj : Set.InjOn (fun j : Fin K => (j.val : ℤ)) (A : Set (Fin K)) := by
        intro a _ b _ hab
        exact Fin.ext (Int.ofNat.inj hab)
      have hsub : A.image (fun j : Fin K => (j.val : ℤ)) ⊆ S3 := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        have hlt : |(j₁.val : ℤ) - (j.val : ℤ)| < 2 := not_le.mp (Finset.mem_filter.mp hj).2
        have habs := abs_lt.mp hlt
        simp only [S3, Finset.mem_insert, Finset.mem_singleton]
        omega
      calc A.card = (A.image (fun j : Fin K => (j.val : ℤ))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ S3.card := Finset.card_le_card hsub
        _ ≤ 3 := by
            refine le_trans (Finset.card_insert_le _ _) ?_
            refine Nat.add_le_add_right ?_ 1
            refine le_trans (Finset.card_insert_le _ _) ?_
            simp
    have hsplit : (Finset.univ : Finset (Fin K)) = A ∪ B := by
      ext j; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro j h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hnorm_le : ‖∑ k : Fin K, z k‖ ≤ 4 * M := by
      calc ‖∑ k : Fin K, z k‖ ≤ ∑ k : Fin K, ‖z k‖ := norm_sum_le _ _
        _ = (∑ j ∈ A, ‖z j‖) + (∑ j ∈ B, ‖z j‖) := by
            rw [hsplit, Finset.sum_union hdisj]
        _ ≤ (∑ _j ∈ A, M) + (∑ _j ∈ B, M / (K : ℝ)) := by
            refine add_le_add ?_ ?_
            · exact Finset.sum_le_sum fun j _ => hj₁_max j (Finset.mem_univ j)
            · exact Finset.sum_le_sum fun j hj => hcase j hj
        _ = (A.card : ℝ) * M + (B.card : ℝ) * (M / (K : ℝ)) := by simp
        _ ≤ 3 * M + (K : ℝ) * (M / (K : ℝ)) := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA_card) hM_nonneg
            · have hB_le : B.card ≤ K := by
                calc B.card ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_le_card (Finset.subset_univ _)
                  _ = K := Finset.card_fin K
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB_le) (div_nonneg hM_nonneg (le_of_lt hK_pos))
        _ = 4 * M := by
            have hKne : (K : ℝ) ≠ 0 := ne_of_gt hK_pos
            field_simp [hKne]
            ring
    have hpow : ‖∑ k : Fin K, z k‖ ^ (12 : ℕ) ≤ (4 : ℝ) ^ (12 : ℕ) * ∑ k : Fin K, ‖z k‖ ^ (12 : ℕ) := by
      calc ‖∑ k : Fin K, z k‖ ^ (12 : ℕ) ≤ (4 * M) ^ (12 : ℕ) :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_le 12
        _ = (4 : ℝ) ^ (12 : ℕ) * ‖z j₁‖ ^ (12 : ℕ) := by rw [mul_pow]
        _ ≤ (4 : ℝ) ^ (12 : ℕ) * ∑ k : Fin K, ‖z k‖ ^ (12 : ℕ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.single_le_sum (f := fun k => ‖z k‖ ^ (12 : ℕ))
              (fun k _ => by positivity) (Finset.mem_univ j₁)
    linarith
  · push Not at hcase
    rcases hcase with ⟨j₂, hj₂_mem, hj₂_gt⟩
    have hnorm_le : ‖∑ k : Fin K, z k‖ ≤ (K : ℝ) * M := by
      calc ‖∑ k : Fin K, z k‖ ≤ ∑ k : Fin K, ‖z k‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin K, M := Finset.sum_le_sum fun k _ => hj₁_max k (Finset.mem_univ k)
        _ = (K : ℝ) * M := by simp
    have hterm_le : ‖z j₁‖ ^ (6 : ℕ) * ‖z j₂‖ ^ (6 : ℕ) ≤
        ∑ s₁ : Fin K,
          ∑ s₂ ∈ Finset.univ.filter (fun s₂ : Fin K => 2 ≤ |(s₁.val : ℤ) - (s₂.val : ℤ)|),
            ‖z s₁‖ ^ (6 : ℕ) * ‖z s₂‖ ^ (6 : ℕ) := by
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun s₁ : Fin K =>
          ∑ s₂ ∈ Finset.univ.filter (fun s₂ : Fin K => 2 ≤ |(s₁.val : ℤ) - (s₂.val : ℤ)|),
            ‖z s₁‖ ^ (6 : ℕ) * ‖z s₂‖ ^ (6 : ℕ))
        (fun s₁ _ => Finset.sum_nonneg fun s₂ _ => by positivity) (Finset.mem_univ j₁))
      exact Finset.single_le_sum (f := fun s₂ : Fin K => ‖z j₁‖ ^ (6 : ℕ) * ‖z s₂‖ ^ (6 : ℕ))
        (fun s₂ _ => by positivity) hj₂_mem
    have hpow2 : ‖∑ k : Fin K, z k‖ ^ (12 : ℕ) ≤
        (K : ℝ) ^ (18 : ℕ) * (‖z j₁‖ ^ (6 : ℕ) * ‖z j₂‖ ^ (6 : ℕ)) := by
      have hKne : (K : ℝ) ≠ 0 := ne_of_gt hK_pos
      have hj2_pow : (M / (K : ℝ)) ^ (6 : ℕ) ≤ ‖z j₂‖ ^ (6 : ℕ) :=
        pow_le_pow_left₀ (div_nonneg hM_nonneg (le_of_lt hK_pos)) (le_of_lt hj₂_gt) 6
      calc ‖∑ k : Fin K, z k‖ ^ (12 : ℕ) ≤ ((K : ℝ) * M) ^ (12 : ℕ) :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_le 12
        _ = (K : ℝ) ^ (18 : ℕ) * (M ^ (6 : ℕ) * (M / (K : ℝ)) ^ (6 : ℕ)) := by
            field_simp [hKne]
        _ ≤ (K : ℝ) ^ (18 : ℕ) * (M ^ (6 : ℕ) * ‖z j₂‖ ^ (6 : ℕ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hj2_pow (by positivity)
    have hpow : ‖∑ k : Fin K, z k‖ ^ (12 : ℕ) ≤
        (K : ℝ) ^ (18 : ℕ) * ∑ s₁ : Fin K,
          ∑ s₂ ∈ Finset.univ.filter (fun s₂ : Fin K => 2 ≤ |(s₁.val : ℤ) - (s₂.val : ℤ)|),
            ‖z s₁‖ ^ (6 : ℕ) * ‖z s₂‖ ^ (6 : ℕ) :=
      le_trans hpow2 (mul_le_mul_of_nonneg_left hterm_le (by positivity))
    linarith

private theorem subInterval_partition {N K : ℕ} (hK : 1 ≤ K) {Ns M0 : ℝ} (hM0 : 0 < M0) :
    (Finset.univ : Finset (Fin K)).biUnion (subInterval N K Ns M0) =
      (Finset.Icc 1 N).filter (fun n : ℕ => Ns ≤ (n : ℝ) ∧ (n : ℝ) ≤ Ns + M0) ∧
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin K)) : Set (Fin K)) (subInterval N K Ns M0) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hh_pos : 0 < M0 / (K : ℝ) := div_pos hM0 hK_pos
  have hK_mul : (K : ℝ) * (M0 / (K : ℝ)) = M0 := by
    have hKne : (K : ℝ) ≠ 0 := ne_of_gt hK_pos
    field_simp [hKne]
  constructor
  · ext n
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, subInterval, Finset.mem_filter]
    constructor
    · rintro ⟨k, hnIcc, hlo, hhi⟩
      refine ⟨hnIcc, ?_, ?_⟩
      · have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
        nlinarith
      · split_ifs at hhi with hlt
        · have hk1 : ((k.val : ℝ) + 1) ≤ (K : ℝ) := by exact_mod_cast k.isLt
          have : ((k.val : ℝ) + 1) * (M0 / (K : ℝ)) ≤ M0 := by
            calc ((k.val : ℝ) + 1) * (M0 / (K : ℝ)) ≤ (K : ℝ) * (M0 / (K : ℝ)) :=
                  mul_le_mul_of_nonneg_right hk1 (le_of_lt hh_pos)
              _ = M0 := hK_mul
          linarith
        · exact hhi
    · rintro ⟨hnIcc, hlo, hhi⟩
      by_cases htop : (n : ℝ) = Ns + M0
      · refine ⟨⟨K - 1, by omega⟩, hnIcc, ?_, ?_⟩
        · have hklt : ((K - 1 : ℕ) : ℝ) < (K : ℝ) := by exact_mod_cast Nat.sub_lt hK zero_lt_one
          have : ((K - 1 : ℕ) : ℝ) * (M0 / (K : ℝ)) < M0 := by
            calc ((K - 1 : ℕ) : ℝ) * (M0 / (K : ℝ)) < (K : ℝ) * (M0 / (K : ℝ)) :=
                  mul_lt_mul_of_pos_right hklt hh_pos
              _ = M0 := hK_mul
          linarith
        · have hnot : ¬ (K - 1 + 1 < K) := by omega
          rw [if_neg hnot]
          exact hhi
      · have hlt_top : (n : ℝ) < Ns + M0 := lt_of_le_of_ne hhi htop
        have hq_nonneg : 0 ≤ ((n : ℝ) - Ns) / (M0 / (K : ℝ)) :=
          div_nonneg (sub_nonneg.mpr hlo) (le_of_lt hh_pos)
        have hq_lt : ((n : ℝ) - Ns) / (M0 / (K : ℝ)) < (K : ℝ) := by
          rw [div_lt_iff₀ hh_pos, hK_mul]
          linarith
        let k_nat : ℕ := Nat.floor (((n : ℝ) - Ns) / (M0 / (K : ℝ)))
        have hk_lt : k_nat < K := by
          exact_mod_cast (lt_of_le_of_lt (Nat.floor_le hq_nonneg) hq_lt)
        refine ⟨⟨k_nat, hk_lt⟩, hnIcc, ?_, ?_⟩
        · have hfl : (k_nat : ℝ) ≤ ((n : ℝ) - Ns) / (M0 / (K : ℝ)) := Nat.floor_le hq_nonneg
          have hmul := mul_le_mul_of_nonneg_right hfl (le_of_lt hh_pos)
          rw [div_mul_cancel₀ _ (ne_of_gt hh_pos)] at hmul
          linarith
        · split_ifs with hlt1
          · have hlt_fl : ((n : ℝ) - Ns) / (M0 / (K : ℝ)) < (k_nat : ℝ) + 1 := Nat.lt_floor_add_one _
            have hmul := mul_lt_mul_of_pos_right hlt_fl hh_pos
            rw [div_mul_cancel₀ _ (ne_of_gt hh_pos)] at hmul
            linarith
          · exact hhi
  · intro i _ j _ hij
    change Disjoint (subInterval N K Ns M0 i) (subInterval N K Ns M0 j)
    rw [Finset.disjoint_left]
    intro n hni hnj
    simp only [subInterval, Finset.mem_filter] at hni hnj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hi_lt : i.val + 1 < K := lt_of_le_of_lt (Nat.succ_le_of_lt hlt) j.isLt
      have hhi_i := hni.2.2
      rw [if_pos hi_lt] at hhi_i
      have hle_ij : ((i.val : ℝ) + 1) ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hmul : ((i.val : ℝ) + 1) * (M0 / (K : ℝ)) ≤ (j.val : ℝ) * (M0 / (K : ℝ)) :=
        mul_le_mul_of_nonneg_right hle_ij (le_of_lt hh_pos)
      linarith [hnj.2.1]
    · have hj_lt : j.val + 1 < K := lt_of_le_of_lt (Nat.succ_le_of_lt hgt) i.isLt
      have hhi_j := hnj.2.2
      rw [if_pos hj_lt] at hhi_j
      have hle_ji : ((j.val : ℝ) + 1) ≤ (i.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have hmul : ((j.val : ℝ) + 1) * (M0 / (K : ℝ)) ≤ (i.val : ℝ) * (M0 / (K : ℝ)) :=
        mul_le_mul_of_nonneg_right hle_ji (le_of_lt hh_pos)
      linarith [hni.2.1]

private theorem continuous_expPhase_sum (N : ℕ) (S : Finset ℕ) :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
      ∑ n ∈ S, expPhase N n p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  refine cont_finset_sum S _ fun n _ => ?_
  unfold expPhase exp2pi
  refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
  exact (((continuous_const.mul continuous_fst).add
    (continuous_const.mul (continuous_fst.comp continuous_snd))).add
    (continuous_const.mul (continuous_fst.comp (continuous_snd.comp continuous_snd)))).add
    (continuous_const.mul (continuous_snd.comp (continuous_snd.comp continuous_snd)))

private theorem continuous_intervalIntegral_box
    {F : ℝ × ℝ × ℝ × ℝ → ℝ} (hF : Continuous F) :
    (∀ x₁ x₂ x₃ : ℝ, IntervalIntegrable (fun x₄ => F (x₁, x₂, x₃, x₄)) MeasureTheory.volume (-1) 1) ∧
    (∀ x₁ x₂ : ℝ, IntervalIntegrable (fun x₃ => ∫ x₄ in (-1 : ℝ)..1, F (x₁, x₂, x₃, x₄)) MeasureTheory.volume (-1) 1) ∧
    (∀ x₁ : ℝ, IntervalIntegrable (fun x₂ => ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1, F (x₁, x₂, x₃, x₄)) MeasureTheory.volume 0 1) ∧
    IntervalIntegrable (fun x₁ => ∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1, F (x₁, x₂, x₃, x₄)) MeasureTheory.volume 0 1 := by
  have h1 : Continuous (fun p : ℝ × ℝ × ℝ => ∫ x₄ in (-1 : ℝ)..1, F (p.1, p.2.1, p.2.2, x₄)) := by
    have hcomp : Continuous (fun q : (ℝ × ℝ × ℝ) × ℝ => F (q.1.1, q.1.2.1, q.1.2.2, q.2)) :=
      hF.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
        ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcomp (-1) 1
  have h2 : Continuous (fun p : ℝ × ℝ => ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1, F (p.1, p.2, x₃, x₄)) := by
    have hcomp : Continuous (fun q : (ℝ × ℝ) × ℝ => ∫ x₄ in (-1 : ℝ)..1, F (q.1.1, q.1.2, q.2, x₄)) :=
      h1.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcomp (-1) 1
  have h3 : Continuous (fun x₁ : ℝ => ∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1, F (x₁, x₂, x₃, x₄)) := by
    have hcomp : Continuous (fun q : ℝ × ℝ => ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1, F (q.1, q.2, x₃, x₄)) :=
      h2.comp (continuous_fst.prodMk continuous_snd)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcomp 0 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x₁ x₂ x₃
    exact (hF.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _
  · intro x₁ x₂
    exact (h1.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
  · intro x₁
    exact (h2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact h3.intervalIntegrable _ _

private theorem intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  have h := IntervalIntegrable.sum s hf
  have hfun : (∑ i ∈ s, f i) = fun x => ∑ i ∈ s, f i x := by
    ext x
    exact Finset.sum_apply x s f
  rwa [hfun] at h

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
      have hfun : (fun x => ∑ i ∈ insert c s, f i x) = fun x => f c x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert hc
      have hsum_int : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) MeasureTheory.volume a b :=
        intervalIntegrable_finset_sum s f a b fun i hi => hf i (Finset.mem_insert_of_mem hi)
      rw [hfun, intervalIntegral.integral_add (hf c (Finset.mem_insert_self c s)) hsum_int,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert hc]

theorem prove_claim_6 : claim_6 := by
  intro N K hN hK Ns M0 hM0 _ _
  rcases subInterval_partition (N := N) hK hM0 with ⟨hunion, hdisj⟩
  let adj : Fin K → Finset (Fin K) := fun s₁ =>
    Finset.univ.filter fun s₂ : Fin K => 2 ≤ |(s₁.val : ℤ) - (s₂.val : ℤ)|
  let F_lhs : ℝ × ℝ × ℝ × ℝ → ℝ := fun p =>
    ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => Ns ≤ (n : ℝ) ∧ (n : ℝ) ≤ Ns + M0),
      expPhase N n p.1 p.2.1 p.2.2.1 p.2.2.2‖ ^ (12 : ℕ)
  let F_term1 : Fin K → ℝ × ℝ × ℝ × ℝ → ℝ := fun s₁ p =>
    ‖∑ n ∈ subInterval N K Ns M0 s₁, expPhase N n p.1 p.2.1 p.2.2.1 p.2.2.2‖ ^ (12 : ℕ)
  let F_term2 : Fin K → Fin K → ℝ × ℝ × ℝ × ℝ → ℝ := fun s₁ s₂ p =>
    ‖∑ n ∈ subInterval N K Ns M0 s₁, expPhase N n p.1 p.2.1 p.2.2.1 p.2.2.2‖ ^ (6 : ℕ) *
    ‖∑ n ∈ subInterval N K Ns M0 s₂, expPhase N n p.1 p.2.1 p.2.2.1 p.2.2.2‖ ^ (6 : ℕ)
  let H2 : Fin K → ℝ × ℝ × ℝ × ℝ → ℝ := fun s₁ p => ∑ s₂ ∈ adj s₁, F_term2 s₁ s₂ p
  let G1 : ℝ × ℝ × ℝ × ℝ → ℝ := fun p => (4 : ℝ) ^ (12 : ℕ) * ∑ s₁ : Fin K, F_term1 s₁ p
  let G2 : ℝ × ℝ × ℝ × ℝ → ℝ := fun p => (K : ℝ) ^ (18 : ℕ) * ∑ s₁ : Fin K, H2 s₁ p
  let F_rhs : ℝ × ℝ × ℝ × ℝ → ℝ := fun p => G1 p + G2 p
  have hpt : ∀ p : ℝ × ℝ × ℝ × ℝ, F_lhs p ≤ F_rhs p := by
    intro p
    simp only [F_lhs, F_rhs, G1, G2, H2, adj, F_term1, F_term2]
    rw [← hunion, Finset.sum_biUnion hdisj]
    exact pointwise_bilinear_12 hK fun k =>
      ∑ n ∈ subInterval N K Ns M0 k, expPhase N n p.1 p.2.1 p.2.2.1 p.2.2.2
  have hc_lhs : Continuous F_lhs :=
    ((continuous_expPhase_sum N _).norm).pow 12
  have hc_t1 : ∀ s₁ : Fin K, Continuous (F_term1 s₁) := fun s₁ =>
    ((continuous_expPhase_sum N _).norm).pow 12
  have hc_t2 : ∀ s₁ s₂ : Fin K, Continuous (F_term2 s₁ s₂) := fun s₁ s₂ =>
    (((continuous_expPhase_sum N _).norm).pow 6).mul (((continuous_expPhase_sum N _).norm).pow 6)
  have hc_H2 : ∀ s₁ : Fin K, Continuous (H2 s₁) := fun s₁ =>
    cont_finset_sum (adj s₁) (F_term2 s₁) fun s₂ _ => hc_t2 s₁ s₂
  have hc_G1 : Continuous G1 :=
    continuous_const.mul (cont_finset_sum Finset.univ F_term1 fun s₁ _ => hc_t1 s₁)
  have hc_G2 : Continuous G2 :=
    continuous_const.mul (cont_finset_sum Finset.univ H2 fun s₁ _ => hc_H2 s₁)
  have hc_rhs : Continuous F_rhs := hc_G1.add hc_G2
  have hi_lhs := continuous_intervalIntegral_box hc_lhs
  have hi_rhs := continuous_intervalIntegral_box hc_rhs
  have hi_G1 := continuous_intervalIntegral_box hc_G1
  have hi_G2 := continuous_intervalIntegral_box hc_G2
  have hi_H2 := fun s₁ => continuous_intervalIntegral_box (hc_H2 s₁)
  have hi_t1 := fun s₁ => continuous_intervalIntegral_box (hc_t1 s₁)
  have hi_t2 := fun s₁ s₂ => continuous_intervalIntegral_box (hc_t2 s₁ s₂)
  have hmono : (∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1,
        F_lhs (x₁, x₂, x₃, x₄)) ≤
      (∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1,
        F_rhs (x₁, x₂, x₃, x₄)) := by
    refine intervalIntegral.integral_mono_on zero_le_one hi_lhs.2.2.2 hi_rhs.2.2.2 fun x₁ _ => ?_
    refine intervalIntegral.integral_mono_on zero_le_one (hi_lhs.2.2.1 x₁) (hi_rhs.2.2.1 x₁) fun x₂ _ => ?_
    refine intervalIntegral.integral_mono_on (by norm_num) (hi_lhs.2.1 x₁ x₂) (hi_rhs.2.1 x₁ x₂) fun x₃ _ => ?_
    refine intervalIntegral.integral_mono_on (by norm_num) (hi_lhs.1 x₁ x₂ x₃) (hi_rhs.1 x₁ x₂ x₃) fun x₄ _ => ?_
    exact hpt (x₁, x₂, x₃, x₄)
  have hrhs_eq : (∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1,
        F_rhs (x₁, x₂, x₃, x₄)) =
      (4 : ℝ) ^ (12 : ℕ) * ∑ s₁ : Fin K,
        (∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1,
          F_term1 s₁ (x₁, x₂, x₃, x₄)) +
      (K : ℝ) ^ (18 : ℕ) * ∑ s₁ : Fin K,
        ∑ s₂ ∈ adj s₁,
          (∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1,
            F_term2 s₁ s₂ (x₁, x₂, x₃, x₄)) := by
    have hsplit4 : ∀ x₁ x₂ x₃ : ℝ,
        (∫ x₄ in (-1 : ℝ)..1, F_rhs (x₁, x₂, x₃, x₄)) =
        (∫ x₄ in (-1 : ℝ)..1, G1 (x₁, x₂, x₃, x₄)) + (∫ x₄ in (-1 : ℝ)..1, G2 (x₁, x₂, x₃, x₄)) := by
      intro x₁ x₂ x₃
      exact intervalIntegral.integral_add (hi_G1.1 x₁ x₂ x₃) (hi_G2.1 x₁ x₂ x₃)
    have hsplit3 : ∀ x₁ x₂ : ℝ,
        (∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1, F_rhs (x₁, x₂, x₃, x₄)) =
        (∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1, G1 (x₁, x₂, x₃, x₄)) +
        (∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1, G2 (x₁, x₂, x₃, x₄)) := by
      intro x₁ x₂
      simp_rw [hsplit4 x₁ x₂]
      exact intervalIntegral.integral_add (hi_G1.2.1 x₁ x₂) (hi_G2.2.1 x₁ x₂)
    have hsplit2 : ∀ x₁ : ℝ,
        (∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1, F_rhs (x₁, x₂, x₃, x₄)) =
        (∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1, G1 (x₁, x₂, x₃, x₄)) +
        (∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1, G2 (x₁, x₂, x₃, x₄)) := by
      intro x₁
      simp_rw [hsplit3 x₁]
      exact intervalIntegral.integral_add (hi_G1.2.2.1 x₁) (hi_G2.2.2.1 x₁)
    have hsplit1 :
        (∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1,
          F_rhs (x₁, x₂, x₃, x₄)) =
        (∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1,
          G1 (x₁, x₂, x₃, x₄)) +
        (∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1,
          G2 (x₁, x₂, x₃, x₄)) := by
      simp_rw [hsplit2]
      exact intervalIntegral.integral_add hi_G1.2.2.2 hi_G2.2.2.2
    have hG1_eq :
        (∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1,
          G1 (x₁, x₂, x₃, x₄)) =
        (4 : ℝ) ^ (12 : ℕ) * ∑ s₁ : Fin K,
          (∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1,
            F_term1 s₁ (x₁, x₂, x₃, x₄)) := by
      have s4 : ∀ x₁ x₂ x₃, (∫ x₄ in (-1 : ℝ)..1, G1 (x₁, x₂, x₃, x₄)) =
          (4 : ℝ) ^ (12 : ℕ) * ∑ s₁ : Fin K, ∫ x₄ in (-1 : ℝ)..1, F_term1 s₁ (x₁, x₂, x₃, x₄) := by
        intro x₁ x₂ x₃
        simp only [G1, intervalIntegral.integral_const_mul]
        congr 1
        exact intervalIntegral_finset_sum Finset.univ _ (-1) 1 fun s₁ _ => (hi_t1 s₁).1 x₁ x₂ x₃
      have s3 : ∀ x₁ x₂, (∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1, G1 (x₁, x₂, x₃, x₄)) =
          (4 : ℝ) ^ (12 : ℕ) * ∑ s₁ : Fin K,
            ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1, F_term1 s₁ (x₁, x₂, x₃, x₄) := by
        intro x₁ x₂
        simp_rw [s4 x₁ x₂, intervalIntegral.integral_const_mul]
        congr 1
        exact intervalIntegral_finset_sum Finset.univ _ (-1) 1 fun s₁ _ => (hi_t1 s₁).2.1 x₁ x₂
      have s2 : ∀ x₁, (∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1, G1 (x₁, x₂, x₃, x₄)) =
          (4 : ℝ) ^ (12 : ℕ) * ∑ s₁ : Fin K,
            ∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1, F_term1 s₁ (x₁, x₂, x₃, x₄) := by
        intro x₁
        simp_rw [s3 x₁, intervalIntegral.integral_const_mul]
        congr 1
        exact intervalIntegral_finset_sum Finset.univ _ 0 1 fun s₁ _ => (hi_t1 s₁).2.2.1 x₁
      simp_rw [s2, intervalIntegral.integral_const_mul]
      congr 1
      exact intervalIntegral_finset_sum Finset.univ _ 0 1 fun s₁ _ => (hi_t1 s₁).2.2.2
    have hG2_eq :
        (∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1,
          G2 (x₁, x₂, x₃, x₄)) =
        (K : ℝ) ^ (18 : ℕ) * ∑ s₁ : Fin K,
          ∑ s₂ ∈ adj s₁,
            (∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1,
              F_term2 s₁ s₂ (x₁, x₂, x₃, x₄)) := by
      have s4 : ∀ x₁ x₂ x₃, (∫ x₄ in (-1 : ℝ)..1, G2 (x₁, x₂, x₃, x₄)) =
          (K : ℝ) ^ (18 : ℕ) * ∑ s₁ : Fin K,
            ∑ s₂ ∈ adj s₁, ∫ x₄ in (-1 : ℝ)..1, F_term2 s₁ s₂ (x₁, x₂, x₃, x₄) := by
        intro x₁ x₂ x₃
        simp only [G2, intervalIntegral.integral_const_mul]
        congr 1
        rw [intervalIntegral_finset_sum Finset.univ _ (-1) 1 fun s₁ _ => (hi_H2 s₁).1 x₁ x₂ x₃]
        refine Finset.sum_congr rfl fun s₁ _ => ?_
        exact intervalIntegral_finset_sum (adj s₁) _ (-1) 1 fun s₂ _ => (hi_t2 s₁ s₂).1 x₁ x₂ x₃
      have s3 : ∀ x₁ x₂, (∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1, G2 (x₁, x₂, x₃, x₄)) =
          (K : ℝ) ^ (18 : ℕ) * ∑ s₁ : Fin K,
            ∑ s₂ ∈ adj s₁, ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1, F_term2 s₁ s₂ (x₁, x₂, x₃, x₄) := by
        intro x₁ x₂
        simp_rw [s4 x₁ x₂, intervalIntegral.integral_const_mul]
        congr 1
        rw [intervalIntegral_finset_sum Finset.univ _ (-1) 1 fun s₁ _ =>
          intervalIntegrable_finset_sum (adj s₁)
            (fun s₂ x₃ => ∫ x₄ in (-1 : ℝ)..1, F_term2 s₁ s₂ (x₁, x₂, x₃, x₄)) (-1) 1
            fun s₂ _ => (hi_t2 s₁ s₂).2.1 x₁ x₂]
        refine Finset.sum_congr rfl fun s₁ _ => ?_
        exact intervalIntegral_finset_sum (adj s₁) _ (-1) 1 fun s₂ _ => (hi_t2 s₁ s₂).2.1 x₁ x₂
      have s2 : ∀ x₁, (∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1, G2 (x₁, x₂, x₃, x₄)) =
          (K : ℝ) ^ (18 : ℕ) * ∑ s₁ : Fin K,
            ∑ s₂ ∈ adj s₁, ∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1,
              F_term2 s₁ s₂ (x₁, x₂, x₃, x₄) := by
        intro x₁
        simp_rw [s3 x₁, intervalIntegral.integral_const_mul]
        congr 1
        rw [intervalIntegral_finset_sum Finset.univ _ 0 1 fun s₁ _ =>
          intervalIntegrable_finset_sum (adj s₁)
            (fun s₂ x₂ => ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1, F_term2 s₁ s₂ (x₁, x₂, x₃, x₄)) 0 1
            fun s₂ _ => (hi_t2 s₁ s₂).2.2.1 x₁]
        refine Finset.sum_congr rfl fun s₁ _ => ?_
        exact intervalIntegral_finset_sum (adj s₁) _ 0 1 fun s₂ _ => (hi_t2 s₁ s₂).2.2.1 x₁
      simp_rw [s2, intervalIntegral.integral_const_mul]
      congr 1
      rw [intervalIntegral_finset_sum Finset.univ _ 0 1 fun s₁ _ =>
        intervalIntegrable_finset_sum (adj s₁)
          (fun s₂ x₁ => ∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (-1 : ℝ)..1, ∫ x₄ in (-1 : ℝ)..1,
            F_term2 s₁ s₂ (x₁, x₂, x₃, x₄)) 0 1
          fun s₂ _ => (hi_t2 s₁ s₂).2.2.2]
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      exact intervalIntegral_finset_sum (adj s₁) _ 0 1 fun s₂ _ => (hi_t2 s₁ s₂).2.2.2
    rw [hsplit1, hG1_eq, hG2_eq]
  exact le_trans hmono (le_of_eq hrhs_eq)

end Audit.A2675
