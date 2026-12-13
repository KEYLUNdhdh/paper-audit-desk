import Mathlib

set_option autoImplicit false

namespace Audit.A3050

open scoped BigOperators Pointwise ENNReal
open Filter Topology Finset Classical MeasureTheory

noncomputable def finAvg {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ :=
  (∑ x ∈ s, f x) / (s.card : ℝ)

def claim_1 : Prop :=
  ∀ (A : Set ℤ),
    0 < Filter.limsup (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n => (n : ℤ) ∈ A)).card : ℝ) / (N : ℝ)) Filter.atTop →
    ∀ (k : ℕ) (P : Fin k → Polynomial ℤ),
      (∀ i : Fin k, (P i).eval 0 = 0) →
      ({p : ℤ × ℕ | 0 < p.2 ∧ ∀ i : Fin k, p.1 + (P i).eval (p.2 : ℤ) ∈ A}).Infinite

def claim_2 : Prop :=
  ∀ (A : Set ℤ),
    (∀ a ∈ A, 0 < a ∧ Nat.Prime a.toNat) →
    0 < Filter.limsup (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n => (n : ℤ) ∈ A)).card : ℝ) /
      (((Finset.Icc 1 N).filter (fun n => Nat.Prime n)).card : ℝ)) Filter.atTop →
    ∀ (k : ℕ) (P : Fin k → Polynomial ℤ),
      (∀ i : Fin k, (P i).eval 0 = 0) →
      ({p : ℤ × ℕ | 0 < p.2 ∧
        ∀ i : Fin k, p.1 + (P i).eval (p.2 : ℤ) ∈ A}).Infinite

def claim_4 : Prop :=
  ∀ (η₀ η₇ : ℝ), 0 < η₇ → η₇ < η₀ → η₀ < 1 →
  ∀ (x : ℕ → ℤ → ℝ),
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ (N : ℕ) in Filter.atTop, ∀ (m : ℤ),
      |x N m| ≤ C * (N : ℝ) ^ ε) →
    let M := fun N : ℕ => Nat.floor ((N : ℝ) ^ η₀)
    let H := fun N : ℕ => Nat.floor ((N : ℝ) ^ η₇)
    Filter.Tendsto (fun N : ℕ =>
      finAvg (Finset.Icc 1 (M N)) (fun m => x N (m : ℤ)) -
      finAvg (Finset.Icc 1 (H N)) (fun h =>
        finAvg (Finset.Icc 1 (M N)) (fun m => x N ((m : ℤ) + (h : ℤ)))))
      Filter.atTop (nhds 0) ∧
    ∃ C : ℝ, 0 < C ∧ ∃ err : ℕ → ℝ, Filter.Tendsto err Filter.atTop (nhds 0) ∧
      ∀ᶠ N in Filter.atTop,
        |finAvg (Finset.Icc 1 (M N)) (fun m => x N (m : ℤ))| ^ 2 ≤
          C * finAvg (Finset.Icc 1 (H N)) (fun h =>
            finAvg (Finset.Icc 1 (H N)) (fun h' =>
              finAvg (Finset.Icc 1 (M N)) (fun m =>
                x N ((m : ℤ) + (h : ℤ)) * x N ((m : ℤ) + (h' : ℤ))))) + err N

noncomputable def boxNormPow {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A] (f : (A → X) → ℝ) : ℝ :=
  (∑ m0 : A → X, ∑ m1 : A → X,
    ∏ ω : A → Bool, f (fun a => if ω a then m1 a else m0 a)) /
  ((Fintype.card X : ℝ) ^ (2 * Fintype.card A))

noncomputable def boxNorm {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A] (f : (A → X) → ℝ) : ℝ :=
  (boxNormPow f) ^ ((1 : ℝ) / ((2 : ℝ) ^ (Fintype.card A)))

noncomputable def weightedBoxNormPow {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]
    (f : (A → X) → ℝ) (ν : (α : A) → ({β : A // β ≠ α} → X) → ℝ) : ℝ :=
  (∑ m0 : A → X, ∑ m1 : A → X,
    (∏ ω : A → Bool, f (fun a => if ω a then m1 a else m0 a)) *
    (∏ α : A, ∏ ωα : {β : A // β ≠ α} → Bool,
      ν α (fun β => if ωα β then m1 β.1 else m0 β.1))) /
  ((Fintype.card X : ℝ) ^ (2 * Fintype.card A))

noncomputable def weightedBoxNorm {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]
    (f : (A → X) → ℝ) (ν : (α : A) → ({β : A // β ≠ α} → X) → ℝ) : ℝ :=
  (weightedBoxNormPow f ν) ^ ((1 : ℝ) / ((2 : ℝ) ^ (Fintype.card A)))

def claim_5 : Prop :=
  ∀ (X A : Type) [Fintype X] [Nonempty X] [Fintype A] [Nonempty A] [DecidableEq A]
    (f : (A → X) → ℝ)
    (f_sub : (α : A) → ({β : A // β ≠ α} → X) → ℝ)
    (ν_sub : (α : A) → ({β : A // β ≠ α} → X) → ℝ),
    (∀ α x, 0 ≤ ν_sub α x) →
    (∀ α x, |f_sub α x| ≤ ν_sub α x) →
    |(∑ m : A → X, f m * ∏ α : A, f_sub α (fun β => m β.1)) /
      ((Fintype.card X : ℝ) ^ (Fintype.card A))| ≤
      |weightedBoxNorm f ν_sub| *
        ∏ α : A, (boxNorm (ν_sub α)) ^ ((1 : ℝ) / 2)

noncomputable def localGowersPow (N : ℕ) [NeZero N] (s : ℕ) {d : ℕ} (a : Fin d → ℤ) (g : ZMod N → ℝ) : ℝ :=
  let S := Finset.Icc 1 s
  (∑ m0 : Fin d → S, ∑ m1 : Fin d → S,
    (∑ x : ZMod N,
      ∏ ω : Fin d → Bool,
        g (x - ((∑ j : Fin d, ((if ω j then (m1 j : ℕ) else (m0 j : ℕ)) : ℤ) * a j : ℤ) : ZMod N))) /
    (N : ℝ)) /
  (((S.card : ℝ) ^ d) ^ 2)

noncomputable def evalPolyHW {t : ℕ} (Q : MvPolynomial (Fin (t + 1)) ℤ)
    (h : Fin t → ℤ) (W : ℤ) : ℤ :=
  MvPolynomial.eval (Fin.lastCases W h) Q

noncomputable def avgLocalGowersPow (N : ℕ) [NeZero N] (H s : ℕ) (W : ℤ) {t d : ℕ}
    (Q : Fin d → MvPolynomial (Fin (t + 1)) ℤ) (g : ZMod N → ℝ) : ℝ :=
  let SH := Finset.Icc 1 H
  (∑ h : Fin t → SH,
    localGowersPow N s (fun j => evalPolyHW (Q j) (fun r => ((h r : ℕ) : ℤ)) W) g) /
  ((SH.card : ℝ) ^ t)

noncomputable def avgLocalGowersNorm (N : ℕ) [NeZero N] (H s : ℕ) (W : ℤ) {t d : ℕ}
    (Q : Fin d → MvPolynomial (Fin (t + 1)) ℤ) (g : ZMod N → ℝ) : ℝ :=
  (avgLocalGowersPow N H s W Q g) ^ ((1 : ℝ) / ((2 : ℝ) ^ d))

noncomputable def concatPolys {k : ℕ} (t d : Fin k → ℕ)
    (Qs : (i : Fin k) → Fin (d i) → MvPolynomial (Fin (t i + 1)) ℤ) :
    Fin (∑ i : Fin k, d i) → MvPolynomial (Fin ((∑ i : Fin k, t i) + 1)) ℤ :=
  fun idx =>
    let pair := finSigmaFinEquiv.symm idx
    let i := pair.1
    let r := pair.2
    MvPolynomial.rename
      (Fin.lastCases (Fin.last (∑ j : Fin k, t j))
        (fun u => Fin.castSucc (finSigmaFinEquiv ⟨i, u⟩)))
      (Qs i r)

def claim_6 : Prop :=
  ∀ (k : ℕ), 1 ≤ k →
  ∀ (N : ℕ) [NeZero N] (H : ℕ) (M : ℝ) (W : ℤ), 1 ≤ H → 1 ≤ M →
  ∀ (t d : Fin k → ℕ)
    (Qs : (i : Fin k) → Fin (d i) → MvPolynomial (Fin (t i + 1)) ℤ)
    (g : ZMod N → ℝ) (i : Fin k),
    let s := Nat.floor (Real.sqrt M)
    avgLocalGowersNorm N H s W (Qs i) g ≤
      avgLocalGowersNorm N H s W (concatPolys t d Qs) g

noncomputable def eexp (x : ENNReal) : ENNReal :=
  if x = ⊤ then ⊤ else ENNReal.ofReal (Real.exp x.toReal)

def claim_18 : Prop :=
  ∀ (K : ℝ), 1 ≤ K →
    ∃ C : ℝ, 0 < C ∧
    ∀ (P : Set ℕ), (∀ p ∈ P, Nat.Prime p) →
      eexp (ENNReal.ofReal K * ∑' p : P, ENNReal.ofReal (1 / (p.1 : ℝ))) ≤
        1 + ENNReal.ofReal C * ∑' p : P, ENNReal.ofReal ((Real.log (p.1 : ℝ)) ^ K / (p.1 : ℝ))

noncomputable def wParam (N' : ℕ) : ℝ :=
  (1 / 10 : ℝ) * Real.log (Real.log (Real.log (N' : ℝ)))

noncomputable def WParam (N' : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (Nat.ceil (wParam N'))).filter Nat.Prime, p

def claim_19 : Prop :=
  ∀ (M : ℝ), 0 < M →
  ∀ (ε : ℝ), 0 < ε →
    ∃ N₀ : ℕ, ∀ (N' : ℕ), N₀ ≤ N' →
    ∀ (P : Set ℕ), (∀ p ∈ P, Nat.Prime p) →
      (∀ F : Finset ℕ, (↑F : Set ℕ) ⊆ P →
        (∏ p ∈ F, (p : ℝ)) ≤ M * ((WParam N' : ℝ) ^ M)) →
      ∀ F : Finset ℕ, (↑F : Set ℕ) ⊆ P →
        ∑ p ∈ F.filter (fun p : ℕ => wParam N' ≤ (p : ℝ)), (1 / (p : ℝ)) ≤ ε

-- Proof of claim_4 (Lemma A.1)
private lemma finAvg_Icc_shift_diff (M H : ℕ) (hM : 1 ≤ M) (h : ℕ) (hh : h ≤ H)
    (y : ℤ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hy : ∀ m : ℤ, |y m| ≤ B) :
    |finAvg (Finset.Icc 1 M) (fun m => y (m : ℤ)) -
     finAvg (Finset.Icc 1 M) (fun m => y ((m : ℤ) + (h : ℤ)))| ≤
      2 * (H : ℝ) * B / (M : ℝ) := by
  unfold finAvg
  have hcard : (Finset.Icc 1 M).card = M := by simp
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [hcard, ← sub_div, abs_div, abs_of_pos hMpos]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsum_eq : ∑ m ∈ Finset.Icc 1 M, y ((m : ℤ) + (h : ℤ)) =
      ∑ k ∈ Finset.Icc (1 + h) (M + h), y (k : ℤ) := by
    apply Finset.sum_bij (fun m _ => m + h)
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro m₁ _ m₂ _ hEq; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk
      exact ⟨k - h, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro m _; push_cast; rfl
  rw [hsum_eq]
  set s1 := Finset.Icc 1 M
  set s2 := Finset.Icc (1 + h) (M + h)
  have hsub : ∑ m ∈ s1, y (m : ℤ) - ∑ k ∈ s2, y (k : ℤ) =
      ∑ m ∈ s1 \ s2, y (m : ℤ) - ∑ k ∈ s2 \ s1, y (k : ℤ) := by
    have h1 := (Finset.sum_sdiff (f := fun m : ℕ => y (m : ℤ)) (Finset.inter_subset_left (s₁ := s1) (s₂ := s2))).symm
    have h2 := (Finset.sum_sdiff (f := fun m : ℕ => y (m : ℤ)) (Finset.inter_subset_right (s₁ := s1) (s₂ := s2))).symm
    have hs1 : s1 \ (s1 ∩ s2) = s1 \ s2 := by ext x; simp
    have hs2 : s2 \ (s1 ∩ s2) = s2 \ s1 := by ext x; simp
    rw [hs1] at h1; rw [hs2] at h2; linarith
  rw [hsub]
  have hcard1 : (s1 \ s2).card ≤ h := by
    have hsub1 : s1 \ s2 ⊆ Finset.Icc 1 h := by
      intro x hx; simp only [Finset.mem_sdiff, s1, s2, Finset.mem_Icc] at hx ⊢; omega
    calc (s1 \ s2).card ≤ (Finset.Icc 1 h).card := Finset.card_le_card hsub1
      _ = h := by simp
  have hcard2 : (s2 \ s1).card ≤ h := by
    have hsub2 : s2 \ s1 ⊆ Finset.Icc (M + 1) (M + h) := by
      intro x hx; simp only [Finset.mem_sdiff, s1, s2, Finset.mem_Icc] at hx ⊢; omega
    calc (s2 \ s1).card ≤ (Finset.Icc (M + 1) (M + h)).card := Finset.card_le_card hsub2
      _ = h := by simp
  have hb1 : |∑ m ∈ s1 \ s2, y (m : ℤ)| ≤ (h : ℝ) * B := by
    calc |∑ m ∈ s1 \ s2, y (m : ℤ)| ≤ ∑ m ∈ s1 \ s2, |y (m : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ s1 \ s2, B := Finset.sum_le_sum (fun m _ => hy (m : ℤ))
      _ = ((s1 \ s2).card : ℝ) * B := by simp
      _ ≤ (h : ℝ) * B := by gcongr
  have hb2 : |∑ k ∈ s2 \ s1, y (k : ℤ)| ≤ (h : ℝ) * B := by
    calc |∑ k ∈ s2 \ s1, y (k : ℤ)| ≤ ∑ k ∈ s2 \ s1, |y (k : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ s2 \ s1, B := Finset.sum_le_sum (fun k _ => hy (k : ℤ))
      _ = ((s2 \ s1).card : ℝ) * B := by simp
      _ ≤ (h : ℝ) * B := by gcongr
  have hhR : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast hh
  calc |∑ m ∈ s1 \ s2, y (m : ℤ) - ∑ k ∈ s2 \ s1, y (k : ℤ)|
      ≤ |∑ m ∈ s1 \ s2, y (m : ℤ)| + |∑ k ∈ s2 \ s1, y (k : ℤ)| := abs_sub _ _
    _ ≤ (h : ℝ) * B + (h : ℝ) * B := add_le_add hb1 hb2
    _ = 2 * (h : ℝ) * B := by ring
    _ ≤ 2 * (H : ℝ) * B := by gcongr

private lemma tendsto_rpow_neg_nat {α : ℝ} (hα : α < 0) :
    Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ α) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ => x ^ α) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by linarith : 0 < -α) |> fun h => by simpa [neg_neg] using h
  exact h1.comp tendsto_natCast_atTop_atTop

theorem prove_claim_4 : claim_4 := by
  intro η₀ η₇ hη₇ hηlt hη₀ x hx
  dsimp only
  set M := fun N : ℕ => Nat.floor ((N : ℝ) ^ η₀)
  set H := fun N : ℕ => Nat.floor ((N : ℝ) ^ η₇)
  set A := fun N : ℕ => finAvg (Finset.Icc 1 (M N)) (fun m => x N (m : ℤ))
  set B := fun N : ℕ => finAvg (Finset.Icc 1 (H N)) (fun h =>
    finAvg (Finset.Icc 1 (M N)) (fun m => x N ((m : ℤ) + (h : ℤ))))
  have hdiff_bound : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in Filter.atTop,
      |A N - B N| ≤ 4 * C * (N : ℝ) ^ (η₇ - η₀ + ε) ∧
      |A N| ≤ C * (N : ℝ) ^ ε ∧ |B N| ≤ C * (N : ℝ) ^ ε := by
    intro ε hε
    obtain ⟨C, hC, hCx⟩ := hx ε hε
    refine ⟨C, hC, ?_⟩
    have hM_tend : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ η₀) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < η₀)).comp tendsto_natCast_atTop_atTop
    have hH_tend : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ η₇) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hη₇).comp tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_ge_atTop 1, hCx,
      hM_tend.eventually_ge_atTop 2, hH_tend.eventually_ge_atTop 1] with N hN1 hCxN hMN hHN
    have hM_ge2 : 2 ≤ M N := Nat.le_floor hMN
    have hM_ge1 : 1 ≤ M N := by omega
    have hH_ge1 : 1 ≤ H N := Nat.le_floor hHN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_pos : (0 : ℝ) < (M N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hH_pos : (0 : ℝ) < (H N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_low : (1 / 2 : ℝ) * (N : ℝ) ^ η₀ ≤ (M N : ℝ) := by
      have hfl : (N : ℝ) ^ η₀ - 1 < (M N : ℝ) := Nat.sub_one_lt_floor _
      linarith
    have hH_up : (H N : ℝ) ≤ (N : ℝ) ^ η₇ := Nat.floor_le (by positivity)
    have hB_pos : 0 ≤ C * (N : ℝ) ^ ε := by positivity
    have hA_le : |A N| ≤ C * (N : ℝ) ^ ε := by
      change |finAvg (Finset.Icc 1 (M N)) (fun m => x N (m : ℤ))| ≤ C * (N : ℝ) ^ ε
      unfold finAvg
      have hc : (Finset.Icc 1 (M N)).card = M N := by simp
      rw [hc, abs_div, abs_of_pos hM_pos, div_le_iff₀ hM_pos]
      calc |∑ m ∈ Finset.Icc 1 (M N), x N (m : ℤ)|
          ≤ ∑ m ∈ Finset.Icc 1 (M N), |x N (m : ℤ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ Finset.Icc 1 (M N), C * (N : ℝ) ^ ε :=
            Finset.sum_le_sum (fun m _ => hCxN (m : ℤ))
        _ = (M N : ℝ) * (C * (N : ℝ) ^ ε) := by simp [hc]
        _ = C * (N : ℝ) ^ ε * (M N : ℝ) := by ring
    have hB_le : |B N| ≤ C * (N : ℝ) ^ ε := by
      change |finAvg (Finset.Icc 1 (H N)) _| ≤ C * (N : ℝ) ^ ε
      unfold finAvg
      have hcH : (Finset.Icc 1 (H N)).card = H N := by simp
      have hcM : (Finset.Icc 1 (M N)).card = M N := by simp
      rw [hcH, abs_div, abs_of_pos hH_pos, div_le_iff₀ hH_pos]
      calc |∑ h ∈ Finset.Icc 1 (H N), (∑ m ∈ Finset.Icc 1 (M N), x N ((m : ℤ) + (h : ℤ))) / ((Finset.Icc 1 (M N)).card : ℝ)|
          ≤ ∑ h ∈ Finset.Icc 1 (H N),
              |(∑ m ∈ Finset.Icc 1 (M N), x N ((m : ℤ) + (h : ℤ))) / ((Finset.Icc 1 (M N)).card : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _h ∈ Finset.Icc 1 (H N), C * (N : ℝ) ^ ε := by
            apply Finset.sum_le_sum
            intro h _
            rw [hcM, abs_div, abs_of_pos hM_pos, div_le_iff₀ hM_pos]
            calc |∑ m ∈ Finset.Icc 1 (M N), x N ((m : ℤ) + (h : ℤ))|
                ≤ ∑ m ∈ Finset.Icc 1 (M N), |x N ((m : ℤ) + (h : ℤ))| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _m ∈ Finset.Icc 1 (M N), C * (N : ℝ) ^ ε :=
                  Finset.sum_le_sum (fun m _ => hCxN _)
              _ = (M N : ℝ) * (C * (N : ℝ) ^ ε) := by simp [hcM]
              _ = C * (N : ℝ) ^ ε * (M N : ℝ) := by ring
        _ = (H N : ℝ) * (C * (N : ℝ) ^ ε) := by simp [hcH]
        _ = C * (N : ℝ) ^ ε * (H N : ℝ) := by ring
    have hAB : |A N - B N| ≤ 4 * C * (N : ℝ) ^ (η₇ - η₀ + ε) := by
      have hcH : (Finset.Icc 1 (H N)).card = H N := by simp
      have hrew : A N - B N =
          (∑ h ∈ Finset.Icc 1 (H N),
            (A N - finAvg (Finset.Icc 1 (M N)) (fun m => x N ((m : ℤ) + (h : ℤ))))) / (H N : ℝ) := by
        change A N - (∑ h ∈ Finset.Icc 1 (H N),
            finAvg (Finset.Icc 1 (M N)) (fun m => x N ((m : ℤ) + (h : ℤ)))) /
            ((Finset.Icc 1 (H N)).card : ℝ) = _
        rw [hcH, Finset.sum_sub_distrib, Finset.sum_const, hcH, nsmul_eq_mul, sub_div,
          mul_div_cancel_left₀ _ (ne_of_gt hH_pos)]
      rw [hrew, abs_div, abs_of_pos hH_pos, div_le_iff₀ hH_pos]
      have hterm : ∀ h ∈ Finset.Icc 1 (H N),
          |A N - finAvg (Finset.Icc 1 (M N)) (fun m => x N ((m : ℤ) + (h : ℤ)))| ≤
            2 * (H N : ℝ) * (C * (N : ℝ) ^ ε) / (M N : ℝ) := by
        intro h hh
        exact finAvg_Icc_shift_diff (M N) (H N) hM_ge1 h (Finset.mem_Icc.mp hh).2
          (x N) (C * (N : ℝ) ^ ε) hB_pos hCxN
      calc |∑ h ∈ Finset.Icc 1 (H N),
              (A N - finAvg (Finset.Icc 1 (M N)) (fun m => x N ((m : ℤ) + (h : ℤ))))|
          ≤ ∑ h ∈ Finset.Icc 1 (H N),
              |A N - finAvg (Finset.Icc 1 (M N)) (fun m => x N ((m : ℤ) + (h : ℤ)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _h ∈ Finset.Icc 1 (H N), (2 * (H N : ℝ) * (C * (N : ℝ) ^ ε) / (M N : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = (H N : ℝ) * (2 * (H N : ℝ) * (C * (N : ℝ) ^ ε) / (M N : ℝ)) := by simp [hcH]
        _ ≤ (H N : ℝ) * (4 * C * (N : ℝ) ^ (η₇ - η₀ + ε)) := by
            gcongr
            have hpow : (N : ℝ) ^ η₇ * (N : ℝ) ^ ε / (N : ℝ) ^ η₀ = (N : ℝ) ^ (η₇ - η₀ + ε) := by
              rw [← Real.rpow_add hN_pos, ← Real.rpow_sub hN_pos]
              congr 1; ring
            calc 2 * (H N : ℝ) * (C * (N : ℝ) ^ ε) / (M N : ℝ)
                ≤ 2 * (N : ℝ) ^ η₇ * (C * (N : ℝ) ^ ε) / ((1 / 2 : ℝ) * (N : ℝ) ^ η₀) := by
                  apply div_le_div₀ (by positivity)
                  · gcongr
                  · positivity
                  · exact hM_low
              _ = 4 * C * ((N : ℝ) ^ η₇ * (N : ℝ) ^ ε / (N : ℝ) ^ η₀) := by ring
              _ = 4 * C * (N : ℝ) ^ (η₇ - η₀ + ε) := by rw [hpow]
        _ = 4 * C * (N : ℝ) ^ (η₇ - η₀ + ε) * (H N : ℝ) := by ring
    exact ⟨hAB, hA_le, hB_le⟩
  constructor
  · have hε : 0 < (η₀ - η₇) / 2 := by linarith
    obtain ⟨C, hC, hEv⟩ := hdiff_bound ((η₀ - η₇) / 2) hε
    have hzero : Filter.Tendsto (fun N : ℕ => 4 * C * (N : ℝ) ^ (η₇ - η₀ + (η₀ - η₇) / 2))
        Filter.atTop (nhds 0) := by
      have ht := tendsto_rpow_neg_nat (α := η₇ - η₀ + (η₀ - η₇) / 2) (by linarith)
      simpa using ht.const_mul (4 * C)
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [hEv] with N hN
    exact hN.1
  · refine ⟨1, one_pos, fun N => |A N ^ 2 - B N ^ 2|, ?_, ?_⟩
    · have hε : 0 < (η₀ - η₇) / 3 := by linarith
      obtain ⟨C, hC, hEv⟩ := hdiff_bound ((η₀ - η₇) / 3) hε
      have hzero : Filter.Tendsto (fun N : ℕ => 8 * C ^ 2 * (N : ℝ) ^ (η₇ - η₀ + 2 * ((η₀ - η₇) / 3)))
          Filter.atTop (nhds 0) := by
        have ht := tendsto_rpow_neg_nat (α := η₇ - η₀ + 2 * ((η₀ - η₇) / 3)) (by linarith)
        simpa using ht.const_mul (8 * C ^ 2)
      refine squeeze_zero' (Filter.Eventually.of_forall fun N => abs_nonneg _) ?_ hzero
      filter_upwards [Filter.eventually_ge_atTop 1, hEv] with N hN1 ⟨h1, h2, h3⟩
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      calc |A N ^ 2 - B N ^ 2| = |A N - B N| * |A N + B N| := by rw [← abs_mul]; congr 1; ring
        _ ≤ (4 * C * (N : ℝ) ^ (η₇ - η₀ + (η₀ - η₇) / 3)) *
              (C * (N : ℝ) ^ ((η₀ - η₇) / 3) + C * (N : ℝ) ^ ((η₀ - η₇) / 3)) := by
            apply mul_le_mul h1 ((abs_add_le _ _).trans (add_le_add h2 h3)) (abs_nonneg _) (by positivity)
        _ = 8 * C ^ 2 * ((N : ℝ) ^ (η₇ - η₀ + (η₀ - η₇) / 3) * (N : ℝ) ^ ((η₀ - η₇) / 3)) := by ring
        _ = 8 * C ^ 2 * (N : ℝ) ^ (η₇ - η₀ + 2 * ((η₀ - η₇) / 3)) := by
            rw [← Real.rpow_add hN_pos]; congr 2; ring
    · have hM_tend : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ η₀) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (by linarith : 0 < η₀)).comp tendsto_natCast_atTop_atTop
      have hH_tend : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ η₇) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop hη₇).comp tendsto_natCast_atTop_atTop
      filter_upwards [hM_tend.eventually_ge_atTop 1, hH_tend.eventually_ge_atTop 1] with N hMN hHN
      have hM_ge1 : 1 ≤ M N := Nat.le_floor hMN
      have hH_ge1 : 1 ≤ H N := Nat.le_floor hHN
      have hM_pos : (0 : ℝ) < (M N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hH_pos : (0 : ℝ) < (H N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcM : (Finset.Icc 1 (M N)).card = M N := by simp
      have hcH : (Finset.Icc 1 (H N)).card = H N := by simp
      have hB_swap : B N = finAvg (Finset.Icc 1 (M N)) (fun m =>
          finAvg (Finset.Icc 1 (H N)) (fun h => x N ((m : ℤ) + (h : ℤ)))) := by
        dsimp only [B]
        unfold finAvg
        simp only [hcM, hcH, ← Finset.sum_div, div_div]
        rw [Finset.sum_comm, mul_comm]
      have hCS : (B N) ^ 2 ≤ finAvg (Finset.Icc 1 (M N)) (fun m =>
          (finAvg (Finset.Icc 1 (H N)) (fun h => x N ((m : ℤ) + (h : ℤ)))) ^ 2) := by
        rw [hB_swap]
        unfold finAvg
        rw [hcM, div_pow, div_le_div_iff₀ (pow_pos hM_pos 2) hM_pos]
        have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 (M N))
          (f := fun m => (∑ h ∈ Finset.Icc 1 (H N), x N ((m : ℤ) + (h : ℤ))) / ((Finset.Icc 1 (H N)).card : ℝ))
        rw [hcM] at hcs
        nlinarith [hcs, hM_pos]
      have hExpand : finAvg (Finset.Icc 1 (M N)) (fun m =>
          (finAvg (Finset.Icc 1 (H N)) (fun h => x N ((m : ℤ) + (h : ℤ)))) ^ 2) =
        finAvg (Finset.Icc 1 (H N)) (fun h =>
          finAvg (Finset.Icc 1 (H N)) (fun h' =>
            finAvg (Finset.Icc 1 (M N)) (fun m =>
              x N ((m : ℤ) + (h : ℤ)) * x N ((m : ℤ) + (h' : ℤ))))) := by
        unfold finAvg
        simp only [hcM, hcH, sq, div_mul_div_comm, ← Finset.sum_div, div_div]
        congr 1
        · calc ∑ m ∈ Finset.Icc 1 (M N),
                (∑ h ∈ Finset.Icc 1 (H N), x N ((m : ℤ) + (h : ℤ))) *
                (∑ h' ∈ Finset.Icc 1 (H N), x N ((m : ℤ) + (h' : ℤ)))
              = ∑ m ∈ Finset.Icc 1 (M N), ∑ h ∈ Finset.Icc 1 (H N), ∑ h' ∈ Finset.Icc 1 (H N),
                  x N ((m : ℤ) + (h : ℤ)) * x N ((m : ℤ) + (h' : ℤ)) := by
                apply Finset.sum_congr rfl; intro m _; rw [Finset.sum_mul_sum]
            _ = ∑ h ∈ Finset.Icc 1 (H N), ∑ m ∈ Finset.Icc 1 (M N), ∑ h' ∈ Finset.Icc 1 (H N),
                  x N ((m : ℤ) + (h : ℤ)) * x N ((m : ℤ) + (h' : ℤ)) := Finset.sum_comm
            _ = ∑ h ∈ Finset.Icc 1 (H N), ∑ h' ∈ Finset.Icc 1 (H N), ∑ m ∈ Finset.Icc 1 (M N),
                  x N ((m : ℤ) + (h : ℤ)) * x N ((m : ℤ) + (h' : ℤ)) := by
                apply Finset.sum_congr rfl; intro h _; exact Finset.sum_comm
        · ring
      rw [sq_abs, one_mul, ← hExpand]
      have htri : A N ^ 2 ≤ B N ^ 2 + |A N ^ 2 - B N ^ 2| := by
        linarith [le_abs_self (A N ^ 2 - B N ^ 2)]
      linarith

-- Proof of claim_5 (Proposition A.2)
private lemma boxNormPow_nonneg_of_nonneg {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]
    (ν : (A → X) → ℝ) (hν : ∀ x, 0 ≤ ν x) : 0 ≤ boxNormPow ν := by
  unfold boxNormPow
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg; intro m0 _
  apply Finset.sum_nonneg; intro m1 _
  apply Finset.prod_nonneg; intro ω _
  exact hν _

private lemma weighted_cs_sum {ι : Type*} (s : Finset ι) (a w b : ι → ℝ)
    (hw : ∀ i ∈ s, |a i| ≤ w i) :
    |∑ i ∈ s, a i * b i| ^ 2 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * (b i) ^ 2) := by
  have h1 : |∑ i ∈ s, a i * b i| ≤ ∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * |b i|) := by
    calc |∑ i ∈ s, a i * b i|
        ≤ ∑ i ∈ s, |a i * b i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s, w i * |b i| := by
          apply Finset.sum_le_sum; intro i hi
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hw i hi) (abs_nonneg _)
      _ = ∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * |b i|) := by
          apply Finset.sum_congr rfl; intro i hi
          have hwi : 0 ≤ w i := (abs_nonneg _).trans (hw i hi)
          rw [← mul_assoc, Real.mul_self_sqrt hwi]
  have hsq : |∑ i ∈ s, a i * b i| ^ 2 ≤ (∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * |b i|)) ^ 2 := by
    nlinarith [abs_nonneg (∑ i ∈ s, a i * b i), h1]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * |b i|)
  calc |∑ i ∈ s, a i * b i| ^ 2
      ≤ (∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * |b i|)) ^ 2 := hsq
    _ ≤ (∑ i ∈ s, (Real.sqrt (w i)) ^ 2) * (∑ i ∈ s, (Real.sqrt (w i) * |b i|) ^ 2) := hcs
    _ = (∑ i ∈ s, w i) * (∑ i ∈ s, w i * (b i) ^ 2) := by
        congr 1
        · apply Finset.sum_congr rfl; intro i hi
          exact Real.sq_sqrt ((abs_nonneg _).trans (hw i hi))
        · apply Finset.sum_congr rfl; intro i hi
          rw [mul_pow, Real.sq_sqrt ((abs_nonneg _).trans (hw i hi)), sq_abs]

private lemma avg_le_boxNormPow_aux {X : Type} [Fintype X] [Nonempty X] :
    ∀ (k : ℕ) (S : Type) [Fintype S] (h : S → (Fin k → X) → ℝ),
      (∀ s x, 0 ≤ h s x) →
      (∑ s : S, ∑ m : Fin k → X, h s m) / ((Fintype.card X : ℝ) ^ k) ≤
      ((Fintype.card S : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k)) *
        ((∑ s : S, ∑ m0 : Fin k → X, ∑ m1 : Fin k → X,
          ∏ ω : Fin k → Bool, h s (fun j => if ω j then m1 j else m0 j)) /
          ((Fintype.card X : ℝ) ^ (2 * k))) ^ (1 / (2 : ℝ) ^ k) := by
  intro k
  induction k with
  | zero =>
    intro S _ h hh
    simp only [pow_zero, div_one, sub_self, Real.rpow_zero, one_mul, Real.rpow_one, mul_zero]
    have huniq : ∀ x y : Fin 0 → X, x = y := fun x y => funext (fun i => Fin.elim0 i)
    have hsum1 : ∀ f : (Fin 0 → X) → ℝ, ∑ x : Fin 0 → X, f x = f (fun i => Fin.elim0 i) := by
      intro f
      rw [Fintype.sum_eq_single (fun i => Fin.elim0 i)]
      intro b hb; exact absurd (huniq b _) hb
    have hprod1 : ∀ f : (Fin 0 → Bool) → ℝ, ∏ ω : Fin 0 → Bool, f ω = f (fun i => Fin.elim0 i) := by
      intro f
      rw [Fintype.prod_eq_single (fun i => Fin.elim0 i)]
      intro b hb; exact absurd (funext fun i => Fin.elim0 i) hb
    simp [hsum1, hprod1]
  | succ k ih =>
    intro S _ h hh
    have hX : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    set g : (S × (Fin k → X)) → ℝ := fun p => ∑ x : X, h p.1 (Fin.snoc p.2 x)
    have hsum_split : ∑ s : S, ∑ m : Fin (k + 1) → X, h s m =
        ∑ p : S × (Fin k → X), g p := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro s _
      let e : (Fin (k + 1) → X) ≃ (Fin k → X) × X :=
        { toFun := fun m => (Fin.init m, m (Fin.last k))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun m => Fin.snoc_init_self m
          right_inv := fun p => Prod.ext (by funext i; simp) (by simp) }
      rw [Fintype.sum_equiv e _ (fun p => h s (Fin.snoc p.1 p.2)) (fun m => by simp [e])]
      rw [Fintype.sum_prod_type]
    have hCS : (∑ p : S × (Fin k → X), g p) ^ 2 ≤
        ((Fintype.card S : ℝ) * (Fintype.card X : ℝ) ^ k) * ∑ p : S × (Fin k → X), (g p) ^ 2 := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (S × (Fin k → X)))) (f := g)
      simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using h1
    set h' : (S × X × X) → (Fin k → X) → ℝ :=
      fun q m => h q.1 (Fin.snoc m q.2.1) * h q.1 (Fin.snoc m q.2.2)
    have hh' : ∀ q m, 0 ≤ h' q m := fun q m => mul_nonneg (hh _ _) (hh _ _)
    have hsq_eq : ∑ p : S × (Fin k → X), (g p) ^ 2 =
        ∑ q : S × X × X, ∑ m : Fin k → X, h' q m := by
      have h1 : ∀ s m, (g (s, m)) ^ 2 = ∑ x0 : X, ∑ x1 : X, h s (Fin.snoc m x0) * h s (Fin.snoc m x1) := by
        intro s m; dsimp [g]; rw [sq, Finset.sum_mul_sum]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro s _
      simp_rw [h1, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x0 _
      rw [Finset.sum_comm]
    have hIH := ih (S × X × X) h' hh'
    have hbox_eq : ∑ q : S × X × X, ∑ m0 : Fin k → X, ∑ m1 : Fin k → X,
          ∏ ω : Fin k → Bool, h' q (fun j => if ω j then m1 j else m0 j) =
        ∑ s : S, ∑ m0 : Fin (k + 1) → X, ∑ m1 : Fin (k + 1) → X,
          ∏ ω : Fin (k + 1) → Bool, h s (fun j => if ω j then m1 j else m0 j) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro s _
      rw [Fintype.sum_prod_type]
      let e : (Fin (k + 1) → X) ≃ (Fin k → X) × X :=
        { toFun := fun m => (Fin.init m, m (Fin.last k))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun m => Fin.snoc_init_self m
          right_inv := fun p => Prod.ext (by funext i; simp) (by simp) }
      have houter_m : (∑ m0 : Fin (k + 1) → X, ∑ m1 : Fin (k + 1) → X,
          ∏ ω : Fin (k + 1) → Bool, h s (fun j => if ω j then m1 j else m0 j)) =
        ∑ p0 : (Fin k → X) × X, ∑ m1 : Fin (k + 1) → X,
          ∏ ω : Fin (k + 1) → Bool, h s (fun j => if ω j then m1 j else Fin.snoc (α := fun _ => X) p0.1 p0.2 j) := by
        symm
        apply Fintype.sum_equiv e.symm
        intro p0; rfl
      rw [houter_m]
      rw [Fintype.sum_prod_type]
      have hinner_m : ∀ (m0 : Fin k → X) (x0 : X),
          (∑ m1 : Fin (k + 1) → X,
            ∏ ω : Fin (k + 1) → Bool, h s (fun j => if ω j then m1 j else Fin.snoc (α := fun _ => X) m0 x0 j)) =
          ∑ m1 : Fin k → X, ∑ x1 : X,
            ∏ ω : Fin (k + 1) → Bool, h s (fun j => if ω j then Fin.snoc (α := fun _ => X) m1 x1 j else Fin.snoc (α := fun _ => X) m0 x0 j) := by
        intro m0 x0
        trans ∑ p1 : (Fin k → X) × X,
            ∏ ω : Fin (k + 1) → Bool, h s (fun j => if ω j then Fin.snoc (α := fun _ => X) p1.1 p1.2 j else Fin.snoc (α := fun _ => X) m0 x0 j)
        · symm
          apply Fintype.sum_equiv e.symm
          intro p1; rfl
        · exact Fintype.sum_prod_type _
      simp_rw [hinner_m]
      have hprod_split : ∀ (m0 m1 : Fin k → X) (x0 x1 : X),
          (∏ ω : Fin (k + 1) → Bool, h s (fun j => if ω j then Fin.snoc (α := fun _ => X) m1 x1 j else Fin.snoc (α := fun _ => X) m0 x0 j)) =
          ∏ ω : Fin k → Bool, h' (s, x0, x1) (fun j => if ω j then m1 j else m0 j) := by
        intro m0 m1 x0 x1
        let eB : (Fin (k + 1) → Bool) ≃ (Fin k → Bool) × Bool :=
          { toFun := fun ω => (Fin.init ω, ω (Fin.last k))
            invFun := fun p => Fin.snoc p.1 p.2
            left_inv := fun ω => Fin.snoc_init_self ω
            right_inv := fun p => Prod.ext (by funext i; simp) (by simp) }
        rw [Fintype.prod_equiv eB _ (fun p => h s (fun j =>
          if Fin.snoc (α := fun _ => Bool) p.1 p.2 j then Fin.snoc (α := fun _ => X) m1 x1 j else Fin.snoc (α := fun _ => X) m0 x0 j)) (fun ω => by simp [eB, Fin.snoc_init_self])]
        rw [Fintype.prod_prod_type]
        apply Finset.prod_congr rfl; intro ω _
        rw [Fintype.prod_bool]
        dsimp [h']
        rw [mul_comm]
        congr 1
        · congr 1; funext j; refine Fin.lastCases ?_ ?_ j <;> simp
        · congr 1; funext j; refine Fin.lastCases ?_ ?_ j <;> simp
      simp_rw [hprod_split]
      trans ∑ x0 : X, ∑ m0 : Fin k → X, ∑ x1 : X, ∑ m1 : Fin k → X,
          ∏ ω : Fin k → Bool, h' (s, x0, x1) (fun j => if ω j then m1 j else m0 j)
      · apply Finset.sum_congr rfl; intro x0 _
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m0 _
        apply Finset.sum_congr rfl; intro x0 _
        rw [Finset.sum_comm]
    set L := (∑ s : S, ∑ m : Fin (k + 1) → X, h s m) / ((Fintype.card X : ℝ) ^ (k + 1))
    set R := (∑ s : S, ∑ m0 : Fin (k + 1) → X, ∑ m1 : Fin (k + 1) → X,
      ∏ ω : Fin (k + 1) → Bool, h s (fun j => if ω j then m1 j else m0 j)) /
      ((Fintype.card X : ℝ) ^ (2 * (k + 1)))
    have hL_nonneg : 0 ≤ L := by
      apply div_nonneg _ (by positivity)
      exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun m _ => hh s m
    have hR_nonneg : 0 ≤ R := by
      apply div_nonneg _ (by positivity)
      exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun m0 _ =>
        Finset.sum_nonneg fun m1 _ => Finset.prod_nonneg fun ω _ => hh s _
    by_cases hSc : Fintype.card S = 0
    · haveI : IsEmpty S := Fintype.card_eq_zero_iff.mp hSc
      simp [L, R, hSc]
    · have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hSc)
      have hL2 : L ^ 2 ≤ ((Fintype.card S : ℝ) ^ (2 - 1 / (2 : ℝ) ^ k)) * R ^ (1 / (2 : ℝ) ^ k) := by
        have hstep1 : L ^ 2 ≤ (Fintype.card S : ℝ) / (Fintype.card X : ℝ) ^ 2 *
            ((∑ q : S × X × X, ∑ m : Fin k → X, h' q m) / (Fintype.card X : ℝ) ^ k) := by
          dsimp [L]
          rw [hsum_split, div_pow, ← hsq_eq, div_mul_div_comm,
            div_le_div_iff₀ (by positivity) (by positivity)]
          have hmul := mul_le_mul_of_nonneg_right hCS (by positivity : (0 : ℝ) ≤ (Fintype.card X : ℝ) ^ 2 * (Fintype.card X : ℝ) ^ k)
          have hpow : (Fintype.card S : ℝ) * (Fintype.card X : ℝ) ^ k * (∑ p, g p ^ 2) *
              ((Fintype.card X : ℝ) ^ 2 * (Fintype.card X : ℝ) ^ k) =
              (Fintype.card S : ℝ) * (∑ p, g p ^ 2) * ((Fintype.card X : ℝ) ^ (k + 1)) ^ 2 := by ring
          linarith
        have hcard_prod : (Fintype.card (S × X × X) : ℝ) = (Fintype.card S : ℝ) * (Fintype.card X : ℝ) ^ 2 := by
          simp [Fintype.card_prod, sq]
        have hR_eq : (∑ q : S × X × X, ∑ m0 : Fin k → X, ∑ m1 : Fin k → X,
            ∏ ω : Fin k → Bool, h' q (fun j => if ω j then m1 j else m0 j)) /
            ((Fintype.card X : ℝ) ^ (2 * k)) = R * (Fintype.card X : ℝ) ^ 2 := by
          rw [hbox_eq]
          dsimp [R]
          have hpow : (Fintype.card X : ℝ) ^ (2 * (k + 1)) = (Fintype.card X : ℝ) ^ (2 * k) * (Fintype.card X : ℝ) ^ 2 := by
            ring
          rw [hpow]
          field_simp [ne_of_gt hX]
        rw [hcard_prod, hR_eq] at hIH
        calc L ^ 2
            ≤ (Fintype.card S : ℝ) / (Fintype.card X : ℝ) ^ 2 *
                (((Fintype.card S : ℝ) * (Fintype.card X : ℝ) ^ 2) ^ (1 - 1 / (2 : ℝ) ^ k) *
                  (R * (Fintype.card X : ℝ) ^ 2) ^ (1 / (2 : ℝ) ^ k)) :=
              hstep1.trans (mul_le_mul_of_nonneg_left hIH (by positivity))
          _ = (Fintype.card S : ℝ) * (Fintype.card S : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k) *
                (((Fintype.card X : ℝ) ^ 2) ^ (1 - 1 / (2 : ℝ) ^ k) *
                  ((Fintype.card X : ℝ) ^ 2) ^ (1 / (2 : ℝ) ^ k) / (Fintype.card X : ℝ) ^ 2) *
                R ^ (1 / (2 : ℝ) ^ k) := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                  Real.mul_rpow hR_nonneg (by positivity)]
              ring
          _ = (Fintype.card S : ℝ) ^ (2 - 1 / (2 : ℝ) ^ k) * R ^ (1 / (2 : ℝ) ^ k) := by
              have hX1 : ((Fintype.card X : ℝ) ^ 2) ^ (1 - 1 / (2 : ℝ) ^ k) *
                  ((Fintype.card X : ℝ) ^ 2) ^ (1 / (2 : ℝ) ^ k) = (Fintype.card X : ℝ) ^ 2 := by
                rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]
              have hS1 : (Fintype.card S : ℝ) * (Fintype.card S : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k) =
                  (Fintype.card S : ℝ) ^ (2 - 1 / (2 : ℝ) ^ k) := by
                calc (Fintype.card S : ℝ) * (Fintype.card S : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k)
                    = (Fintype.card S : ℝ) ^ (1 : ℝ) * (Fintype.card S : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k) := by rw [Real.rpow_one]
                  _ = (Fintype.card S : ℝ) ^ (1 + (1 - 1 / (2 : ℝ) ^ k)) := (Real.rpow_add hS_pos _ _).symm
                  _ = (Fintype.card S : ℝ) ^ (2 - 1 / (2 : ℝ) ^ k) := by congr 1; ring
              rw [hX1, div_self (by positivity), mul_one, hS1]
      have hsqrt := Real.rpow_le_rpow (sq_nonneg L) hL2 (by positivity : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hL_nonneg] at hsqrt
      norm_num at hsqrt
      rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul hR_nonneg] at hsqrt
      convert hsqrt using 2
      · congr 1; rw [pow_succ]; ring
      · congr 1; rw [pow_succ]; ring

private lemma box_step_bound {X A : Type} [Fintype X] [Nonempty X] [Fintype A] [DecidableEq A]
    (α : A) (B : Finset A) (hα : α ∉ B)
    (ν : ({β : A // β ≠ α} → X) → ℝ) (hν : ∀ x, 0 ≤ ν x) :
    (∑ m0 : {β : A // β ∈ B} → X, ∑ m1 : {β : A // β ∈ B} → X,
      ∑ m_rem : {β : A // β ∉ insert α B} → X,
        ∏ ω : {β : A // β ∈ B} → Bool,
          ν (fun β =>
            if h : β.1 ∈ B then (if ω ⟨β.1, h⟩ then m1 ⟨β.1, h⟩ else m0 ⟨β.1, h⟩)
            else m_rem ⟨β.1, by simp [h, β.2]⟩)) /
      ((Fintype.card X : ℝ) ^ (Fintype.card A - 1 + B.card)) ≤
    (boxNorm ν) ^ ((2 : ℝ) ^ B.card) := by
  set k := Fintype.card {β : A // β ∉ insert α B}
  set S := ({β : A // β ∈ B} → X) × ({β : A // β ∈ B} → X)
  let e_rem : Fin k ≃ {β : A // β ∉ insert α B} := (Fintype.equivFin _).symm
  let combine : ({β : A // β ∈ B} → X) → (Fin k → X) → ({β : A // β ≠ α} → X) :=
    fun mb mr β =>
      if h : β.1 ∈ B then mb ⟨β.1, h⟩
      else mr (e_rem.symm ⟨β.1, by simp [h, β.2]⟩)
  set h : S → (Fin k → X) → ℝ := fun q mr =>
    ∏ ω : {β : A // β ∈ B} → Bool,
      ν (combine (fun β => if ω β then q.2 β else q.1 β) mr)
  have hh : ∀ q mr, 0 ≤ h q mr := fun q mr => Finset.prod_nonneg fun _ _ => hν _
  have haux := avg_le_boxNormPow_aux k S h hh
  have hcard_disj : Fintype.card {β : A // β ≠ α} = B.card + k := by
    have h1 : Fintype.card {β : A // β ≠ α} = Fintype.card A - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have h2 : k = Fintype.card A - (insert α B).card := by
      dsimp [k]; rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have h3 : (insert α B).card = B.card + 1 := Finset.card_insert_of_notMem hα
    have h4 : (insert α B).card ≤ Fintype.card A := Finset.card_le_univ _
    omega
  have hcard_A : 1 ≤ Fintype.card A := Fintype.card_pos_iff.mpr ⟨α⟩
  have hcard_S : (Fintype.card S : ℝ) = (Fintype.card X : ℝ) ^ (2 * B.card) := by
    dsimp [S]
    simp [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe]
    rw [← pow_add, two_mul]
  have hLHS_eq : (∑ m0 : {β : A // β ∈ B} → X, ∑ m1 : {β : A // β ∈ B} → X,
      ∑ m_rem : {β : A // β ∉ insert α B} → X,
        ∏ ω : {β : A // β ∈ B} → Bool,
          ν (fun β =>
            if h : β.1 ∈ B then (if ω ⟨β.1, h⟩ then m1 ⟨β.1, h⟩ else m0 ⟨β.1, h⟩)
            else m_rem ⟨β.1, by simp [h, β.2]⟩)) =
      ∑ q : S, ∑ mr : Fin k → X, h q mr := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro m0 _
    apply Finset.sum_congr rfl; intro m1 _
    let efun : ({β : A // β ∉ insert α B} → X) ≃ (Fin k → X) :=
      Equiv.arrowCongr e_rem.symm (Equiv.refl X)
    rw [Fintype.sum_equiv efun _ (fun mr => h (m0, m1) mr)]
    intro m_rem
    apply Finset.prod_congr rfl; intro ω _
    congr 1; funext β
    by_cases hβ : β.1 ∈ B
    · simp [combine, hβ]
    · simp [combine, hβ, efun]
  have hRHS_eq : (∑ q : S, ∑ mr0 : Fin k → X, ∑ mr1 : Fin k → X,
      ∏ ωr : Fin k → Bool, h q (fun j => if ωr j then mr1 j else mr0 j)) /
      ((Fintype.card X : ℝ) ^ (2 * (B.card + k))) = boxNormPow ν := by
    unfold boxNormPow
    rw [hcard_disj]
    congr 1
    let eAll : ({β : A // β ≠ α} → X) ≃ ({β : A // β ∈ B} → X) × (Fin k → X) :=
      { toFun := fun f => (fun β => f ⟨β.1, fun hEq => hα (hEq ▸ β.2)⟩,
                           fun j => f ⟨(e_rem j).1, fun hEq => (e_rem j).2 (by simp [hEq])⟩)
        invFun := fun p => combine p.1 p.2
        left_inv := fun f => by
          funext β; by_cases hβ : β.1 ∈ B <;> simp [combine, hβ]
        right_inv := fun p => by
          apply Prod.ext
          · funext β; simp [combine, β.2]
          · funext j
            have hnot : (e_rem j).1 ∉ B := fun hmem => (e_rem j).2 (Finset.mem_insert_of_mem hmem)
            simp [combine, hnot] }
    let eBool : ({β : A // β ≠ α} → Bool) ≃ ({β : A // β ∈ B} → Bool) × (Fin k → Bool) :=
      { toFun := fun ω => (fun β => ω ⟨β.1, fun hEq => hα (hEq ▸ β.2)⟩,
                           fun j => ω ⟨(e_rem j).1, fun hEq => (e_rem j).2 (by simp [hEq])⟩)
        invFun := fun p β =>
          if h : β.1 ∈ B then p.1 ⟨β.1, h⟩ else p.2 (e_rem.symm ⟨β.1, by simp [h, β.2]⟩)
        left_inv := fun ω => by funext β; by_cases hβ : β.1 ∈ B <;> simp [hβ]
        right_inv := fun p => by
          apply Prod.ext
          · funext β; simp [β.2]
          · funext j
            have hnot : (e_rem j).1 ∉ B := fun hmem => (e_rem j).2 (Finset.mem_insert_of_mem hmem)
            simp [hnot] }
    symm
    rw [← Fintype.sum_equiv eAll.symm
      (fun p0 => ∑ m1 : {β : A // β ≠ α} → X,
        ∏ ω : {β : A // β ≠ α} → Bool, ν (fun β => if ω β then m1 β else combine p0.1 p0.2 β))
      (fun m0 => ∑ m1 : {β : A // β ≠ α} → X,
        ∏ ω : {β : A // β ≠ α} → Bool, ν (fun β => if ω β then m1 β else m0 β))
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ (mb0 : {β : A // β ∈ B} → X) (mr0 : Fin k → X),
        (∑ m1 : {β : A // β ≠ α} → X,
          ∏ ω : {β : A // β ≠ α} → Bool, ν (fun β => if ω β then m1 β else combine mb0 mr0 β)) =
        ∑ mb1 : {β : A // β ∈ B} → X, ∑ mr1 : Fin k → X,
          ∏ ω : {β : A // β ≠ α} → Bool, ν (fun β => if ω β then combine mb1 mr1 β else combine mb0 mr0 β) := by
      intro mb0 mr0
      trans ∑ p1 : ({β : A // β ∈ B} → X) × (Fin k → X),
          ∏ ω : {β : A // β ≠ α} → Bool, ν (fun β => if ω β then combine p1.1 p1.2 β else combine mb0 mr0 β)
      · exact (Fintype.sum_equiv eAll.symm _ _ (fun _ => rfl)).symm
      · exact Fintype.sum_prod_type _
    simp_rw [hinner]
    have hprod_eq : ∀ (mb0 mb1 : {β : A // β ∈ B} → X) (mr0 mr1 : Fin k → X),
        (∏ ω : {β : A // β ≠ α} → Bool,
          ν (fun β => if ω β then combine mb1 mr1 β else combine mb0 mr0 β)) =
        ∏ ωr : Fin k → Bool, h (mb0, mb1) (fun j => if ωr j then mr1 j else mr0 j) := by
      intro mb0 mb1 mr0 mr1
      rw [Fintype.prod_equiv eBool _ (fun p =>
        ν (fun β => if eBool.symm p β then combine mb1 mr1 β else combine mb0 mr0 β))
        (fun ω => by simp)]
      rw [Fintype.prod_prod_type, Finset.prod_comm]
      apply Finset.prod_congr rfl; intro ωr _
      dsimp [h]
      apply Finset.prod_congr rfl; intro ωb _
      congr 1; funext β
      by_cases hβ : β.1 ∈ B
      · simp [eBool, combine, hβ]
      · simp [eBool, combine, hβ]
    simp_rw [hprod_eq]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro mb0 _
    exact Finset.sum_comm
  have hX_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hexp_lhs : Fintype.card A - 1 + B.card = 2 * B.card + k := by
    have h1 : Fintype.card {β : A // β ≠ α} = Fintype.card A - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  rw [hLHS_eq, hexp_lhs, pow_add, ← div_div]
  have hdiv_step := div_le_div_of_nonneg_right haux (by positivity : (0 : ℝ) ≤ (Fintype.card X : ℝ) ^ (2 * B.card))
  rw [div_right_comm] at hdiv_step
  have hbox_nn : 0 ≤ boxNormPow ν := boxNormPow_nonneg_of_nonneg ν hν
  have hbox_eq2 : (∑ q : S, ∑ mr0 : Fin k → X, ∑ mr1 : Fin k → X,
      ∏ ωr : Fin k → Bool, h q (fun j => if ωr j then mr1 j else mr0 j)) /
      (Fintype.card X : ℝ) ^ (2 * k) =
      boxNormPow ν * (Fintype.card X : ℝ) ^ (2 * B.card) := by
    rw [← hRHS_eq, mul_add, pow_add, div_mul_eq_div_div_swap, div_mul_cancel₀ _ (by positivity)]
  rw [hcard_S, hbox_eq2] at hdiv_step
  refine hdiv_step.trans_eq ?_
  rw [Real.mul_rpow hbox_nn (by positivity)]
  have hXcancel : ((Fintype.card X : ℝ) ^ (2 * B.card)) ^ (1 - 1 / (2 : ℝ) ^ k) *
      ((Fintype.card X : ℝ) ^ (2 * B.card)) ^ (1 / (2 : ℝ) ^ k) /
      (Fintype.card X : ℝ) ^ (2 * B.card) = 1 := by
    rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one, div_self (by positivity)]
  calc ((Fintype.card X : ℝ) ^ (2 * B.card)) ^ (1 - 1 / (2 : ℝ) ^ k) *
        ((boxNormPow ν) ^ (1 / (2 : ℝ) ^ k) * ((Fintype.card X : ℝ) ^ (2 * B.card)) ^ (1 / (2 : ℝ) ^ k)) /
        (Fintype.card X : ℝ) ^ (2 * B.card)
      = (((Fintype.card X : ℝ) ^ (2 * B.card)) ^ (1 - 1 / (2 : ℝ) ^ k) *
          ((Fintype.card X : ℝ) ^ (2 * B.card)) ^ (1 / (2 : ℝ) ^ k) /
          (Fintype.card X : ℝ) ^ (2 * B.card)) * (boxNormPow ν) ^ (1 / (2 : ℝ) ^ k) := by ring
    _ = (boxNormPow ν) ^ (1 / (2 : ℝ) ^ k) := by rw [hXcancel, one_mul]
    _ = (boxNorm ν) ^ ((2 : ℝ) ^ B.card) := by
        unfold boxNorm
        rw [← Real.rpow_mul hbox_nn, hcard_disj]
        congr 1; rw [pow_add]; field_simp

noncomputable def wgnTerm {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]
    (f : (A → X) → ℝ)
    (f_sub : (α : A) → ({β : A // β ≠ α} → X) → ℝ)
    (ν_sub : (α : A) → ({β : A // β ≠ α} → X) → ℝ)
    (B : Finset A) : ℝ :=
  (∑ m0 : {β : A // β ∈ B} → X, ∑ m1 : {β : A // β ∈ B} → X,
    ∑ mrem : {β : A // β ∉ B} → X,
      (∏ ω : {β : A // β ∈ B} → Bool,
        f (fun a => if h : a ∈ B then (if ω ⟨a, h⟩ then m1 ⟨a, h⟩ else m0 ⟨a, h⟩) else mrem ⟨a, h⟩)) *
      (∏ α : {a : A // a ∈ B},
        ∏ ωα : {β : A // β ∈ B ∧ β ≠ α.1} → Bool,
          ν_sub α.1 (fun β =>
            if h : β.1 ∈ B then (if ωα ⟨β.1, h, β.2⟩ then m1 ⟨β.1, h⟩ else m0 ⟨β.1, h⟩)
            else mrem ⟨β.1, h⟩)) *
      (∏ α : {a : A // a ∉ B},
        ∏ ω : {β : A // β ∈ B} → Bool,
          f_sub α.1 (fun β =>
            if h : β.1 ∈ B then (if ω ⟨β.1, h⟩ then m1 ⟨β.1, h⟩ else m0 ⟨β.1, h⟩)
            else mrem ⟨β.1, h⟩))) /
    ((Fintype.card X : ℝ) ^ (Fintype.card A + B.card))

private lemma wgn_step {X A : Type} [Fintype X] [Nonempty X] [Fintype A] [DecidableEq A]
    (f : (A → X) → ℝ)
    (f_sub : (α : A) → ({β : A // β ≠ α} → X) → ℝ)
    (ν_sub : (α : A) → ({β : A // β ≠ α} → X) → ℝ)
    (hbound : ∀ α x, |f_sub α x| ≤ ν_sub α x)
    (α : A) (B : Finset A) (hα : α ∉ B) :
    |wgnTerm f f_sub ν_sub B| ^ 2 ≤
      (boxNorm (ν_sub α)) ^ ((2 : ℝ) ^ B.card) * wgnTerm f f_sub ν_sub (insert α B) ∧
      0 ≤ wgnTerm f f_sub ν_sub (insert α B) := by
  have hν_nn : ∀ β x, 0 ≤ ν_sub β x := fun β x => (abs_nonneg _).trans (hbound β x)
  have hX_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcardA : 1 ≤ Fintype.card A := Fintype.card_pos_iff.mpr ⟨α⟩
  set Outer := ({β : A // β ∈ B} → X) × ({β : A // β ∈ B} → X) × ({β : A // β ∉ insert α B} → X)
  let combineO : Outer → X → ({β : A // β ∉ B} → X) :=
    fun q x β =>
      if h : β.1 = α then x else q.2.2 ⟨β.1, by simp [h, β.2]⟩
  let a_fn : Outer → ℝ := fun q =>
    ∏ ω : {β : A // β ∈ B} → Bool,
      f_sub α (fun β =>
        if h : β.1 ∈ B then (if ω ⟨β.1, h⟩ then q.2.1 ⟨β.1, h⟩ else q.1 ⟨β.1, h⟩)
        else q.2.2 ⟨β.1, by simp [h, β.2]⟩)
  let w_fn : Outer → ℝ := fun q =>
    ∏ ω : {β : A // β ∈ B} → Bool,
      ν_sub α (fun β =>
        if h : β.1 ∈ B then (if ω ⟨β.1, h⟩ then q.2.1 ⟨β.1, h⟩ else q.1 ⟨β.1, h⟩)
        else q.2.2 ⟨β.1, by simp [h, β.2]⟩)
  let b_fn : Outer → ℝ := fun q =>
    ∑ x : X,
      (∏ ω : {β : A // β ∈ B} → Bool,
        f (fun a => if h : a ∈ B then (if ω ⟨a, h⟩ then q.2.1 ⟨a, h⟩ else q.1 ⟨a, h⟩)
                    else combineO q x ⟨a, h⟩)) *
      (∏ γ : {a : A // a ∈ B},
        ∏ ωγ : {β : A // β ∈ B ∧ β ≠ γ.1} → Bool,
          ν_sub γ.1 (fun β =>
            if h : β.1 ∈ B then (if ωγ ⟨β.1, h, β.2⟩ then q.2.1 ⟨β.1, h⟩ else q.1 ⟨β.1, h⟩)
            else combineO q x ⟨β.1, h⟩)) *
      (∏ γ : {a : A // a ∉ insert α B},
        ∏ ω : {β : A // β ∈ B} → Bool,
          f_sub γ.1 (fun β =>
            if h : β.1 ∈ B then (if ω ⟨β.1, h⟩ then q.2.1 ⟨β.1, h⟩ else q.1 ⟨β.1, h⟩)
            else combineO q x ⟨β.1, h⟩))
  have haw : ∀ q ∈ (Finset.univ : Finset Outer), |a_fn q| ≤ w_fn q := by
    intro q _
    dsimp [a_fn, w_fn]
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => hbound α _)
  -- Rewrite wgnTerm B as (∑ q : Outer, a_fn q * b_fn q) / X^(|A| + |B|)
  have hB_eq : wgnTerm f f_sub ν_sub B =
      (∑ q : Outer, a_fn q * b_fn q) / ((Fintype.card X : ℝ) ^ (Fintype.card A + B.card)) := by
    unfold wgnTerm
    congr 1
    let eRem : ({β : A // β ∉ B} → X) ≃ ({β : A // β ∉ insert α B} → X) × X :=
      { toFun := fun mr => (fun β => mr ⟨β.1, fun h => β.2 (Finset.mem_insert_of_mem h)⟩, mr ⟨α, hα⟩)
        invFun := fun p β => if h : β.1 = α then p.2 else p.1 ⟨β.1, by simp [h, β.2]⟩
        left_inv := fun mr => by
          funext β; by_cases h : β.1 = α
          · simp [h]; cases β; subst h; rfl
          · simp [h]
        right_inv := fun p => by
          apply Prod.ext
          · funext β
            have hne : β.1 ≠ α := fun h => β.2 (by simp [h])
            simp [hne]
          · simp }
    have hsplit_notB : ∀ (F : {a : A // a ∉ B} → ℝ),
        (∏ γ : {a : A // a ∉ B}, F γ) =
        F ⟨α, hα⟩ * ∏ γ : {a : A // a ∉ insert α B}, F ⟨γ.1, fun h => γ.2 (Finset.mem_insert_of_mem h)⟩ := by
      intro F
      let eSub : {a : A // a ∉ B} ≃ Option {a : A // a ∉ insert α B} :=
        { toFun := fun γ => if h : γ.1 = α then none else some ⟨γ.1, by simp [h, γ.2]⟩
          invFun := fun o => Option.casesOn o ⟨α, hα⟩ (fun γ => ⟨γ.1, fun h => γ.2 (Finset.mem_insert_of_mem h)⟩)
          left_inv := fun γ => by
            by_cases h : γ.1 = α
            · simp [h]; ext; exact h.symm
            · simp [h]
          right_inv := fun o => by
            cases o with
            | none => simp
            | some γ =>
              have hne : γ.1 ≠ α := fun h => γ.2 (by simp [h])
              simp [hne] }
      rw [Fintype.prod_equiv eSub _ (fun o => F (eSub.symm o)) (fun γ => by simp)]
      rw [Fintype.prod_option]
      rfl
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro m0 _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro m1 _
    rw [← Fintype.sum_equiv eRem.symm (fun p =>
      (∏ ω : {β : A // β ∈ B} → Bool,
        f (fun a => if h : a ∈ B then (if ω ⟨a, h⟩ then m1 ⟨a, h⟩ else m0 ⟨a, h⟩) else eRem.symm p ⟨a, h⟩)) *
      (∏ γ : {a : A // a ∈ B},
        ∏ ωγ : {β : A // β ∈ B ∧ β ≠ γ.1} → Bool,
          ν_sub γ.1 (fun β =>
            if h : β.1 ∈ B then (if ωγ ⟨β.1, h, β.2⟩ then m1 ⟨β.1, h⟩ else m0 ⟨β.1, h⟩)
            else eRem.symm p ⟨β.1, h⟩)) *
      (∏ γ : {a : A // a ∉ B},
        ∏ ω : {β : A // β ∈ B} → Bool,
          f_sub γ.1 (fun β =>
            if h : β.1 ∈ B then (if ω ⟨β.1, h⟩ then m1 ⟨β.1, h⟩ else m0 ⟨β.1, h⟩)
            else eRem.symm p ⟨β.1, h⟩))) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro mrem' _
    dsimp [a_fn, b_fn]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [hsplit_notB]
    have hα_ind : (∏ ω : {β : A // β ∈ B} → Bool,
        f_sub α (fun β =>
          if h : β.1 ∈ B then (if ω ⟨β.1, h⟩ then m1 ⟨β.1, h⟩ else m0 ⟨β.1, h⟩)
          else eRem.symm (mrem', x) ⟨β.1, h⟩)) =
        ∏ ω : {β : A // β ∈ B} → Bool,
          f_sub α (fun β =>
            if h : β.1 ∈ B then (if ω ⟨β.1, h⟩ then m1 ⟨β.1, h⟩ else m0 ⟨β.1, h⟩)
            else mrem' ⟨β.1, by simp [h, β.2]⟩) := by
      apply Finset.prod_congr rfl; intro ω _
      congr 1; funext β
      by_cases hβ : β.1 ∈ B
      · simp [hβ]
      · simp [hβ, eRem, β.2]
    rw [hα_ind]
    have hcomb : eRem.symm (mrem', x) = combineO (m0, m1, mrem') x := rfl
    rw [hcomb]
    ring
  -- Rewrite wgnTerm (insert α B) as (∑ q : Outer, w_fn q * (b_fn q)^2) / X^(|A| + |B| + 1)
  have hIns_eq : wgnTerm f f_sub ν_sub (insert α B) =
      (∑ q : Outer, w_fn q * (b_fn q) ^ 2) / ((Fintype.card X : ℝ) ^ (Fintype.card A + (insert α B).card)) := by
    unfold wgnTerm
    congr 1
    let eIn : ({β : A // β ∈ insert α B} → X) ≃ ({β : A // β ∈ B} → X) × X :=
      { toFun := fun m => (fun β => m ⟨β.1, Finset.mem_insert_of_mem β.2⟩, m ⟨α, Finset.mem_insert_self α B⟩)
        invFun := fun p β => if h : β.1 = α then p.2 else p.1 ⟨β.1, Finset.mem_of_mem_insert_of_ne β.2 h⟩
        left_inv := fun m => by
          funext β; by_cases h : β.1 = α
          · simp [h]; congr 1; exact Subtype.ext h.symm
          · simp [h]
        right_inv := fun p => by
          apply Prod.ext
          · funext β
            have hne : β.1 ≠ α := fun h => hα (h ▸ β.2)
            simp [hne]
          · simp }
    let eBool : ({β : A // β ∈ insert α B} → Bool) ≃ ({β : A // β ∈ B} → Bool) × Bool :=
      { toFun := fun ω => (fun β => ω ⟨β.1, Finset.mem_insert_of_mem β.2⟩, ω ⟨α, Finset.mem_insert_self α B⟩)
        invFun := fun p β => if h : β.1 = α then p.2 else p.1 ⟨β.1, Finset.mem_of_mem_insert_of_ne β.2 h⟩
        left_inv := fun ω => by
          funext β; by_cases h : β.1 = α
          · simp [h]; congr 1; exact Subtype.ext h.symm
          · simp [h]
        right_inv := fun p => by
          apply Prod.ext
          · funext β
            have hne : β.1 ≠ α := fun h => hα (h ▸ β.2)
            simp [hne]
          · simp }
    let eInSub : {a : A // a ∈ insert α B} ≃ Option {a : A // a ∈ B} :=
      { toFun := fun γ => if h : γ.1 = α then none else some ⟨γ.1, Finset.mem_of_mem_insert_of_ne γ.2 h⟩
        invFun := fun o => Option.casesOn o ⟨α, Finset.mem_insert_self α B⟩
          (fun γ => ⟨γ.1, Finset.mem_insert_of_mem γ.2⟩)
        left_inv := fun γ => by
          by_cases h : γ.1 = α
          · simp [h]; ext; exact h.symm
          · simp [h]
        right_inv := fun o => by
          cases o with
          | none => simp
          | some γ =>
            have hne : γ.1 ≠ α := fun h => hα (h ▸ γ.2)
            simp [hne] }
    rw [← Fintype.sum_equiv eIn.symm (fun p0 => ∑ m1 : {β : A // β ∈ insert α B} → X,
      ∑ mrem : {β : A // β ∉ insert α B} → X,
        (∏ ω : {β : A // β ∈ insert α B} → Bool,
          f (fun a => if h : a ∈ insert α B then (if ω ⟨a, h⟩ then m1 ⟨a, h⟩ else eIn.symm p0 ⟨a, h⟩) else mrem ⟨a, h⟩)) *
        (∏ γ : {a : A // a ∈ insert α B},
          ∏ ωγ : {β : A // β ∈ insert α B ∧ β ≠ γ.1} → Bool,
            ν_sub γ.1 (fun β =>
              if h : β.1 ∈ insert α B then (if ωγ ⟨β.1, h, β.2⟩ then m1 ⟨β.1, h⟩ else eIn.symm p0 ⟨β.1, h⟩)
              else mrem ⟨β.1, h⟩)) *
        (∏ γ : {a : A // a ∉ insert α B},
          ∏ ω : {β : A // β ∈ insert α B} → Bool,
            f_sub γ.1 (fun β =>
              if h : β.1 ∈ insert α B then (if ω ⟨β.1, h⟩ then m1 ⟨β.1, h⟩ else eIn.symm p0 ⟨β.1, h⟩)
              else mrem ⟨β.1, h⟩))) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hIn1 : ∀ (m0 : {β : A // β ∈ B} → X) (x0 : X),
        (∑ m1 : {β : A // β ∈ insert α B} → X,
          ∑ mrem : {β : A // β ∉ insert α B} → X,
            (∏ ω : {β : A // β ∈ insert α B} → Bool,
              f (fun a => if h : a ∈ insert α B then (if ω ⟨a, h⟩ then m1 ⟨a, h⟩ else eIn.symm (m0, x0) ⟨a, h⟩) else mrem ⟨a, h⟩)) *
            (∏ γ : {a : A // a ∈ insert α B},
              ∏ ωγ : {β : A // β ∈ insert α B ∧ β ≠ γ.1} → Bool,
                ν_sub γ.1 (fun β =>
                  if h : β.1 ∈ insert α B then (if ωγ ⟨β.1, h, β.2⟩ then m1 ⟨β.1, h⟩ else eIn.symm (m0, x0) ⟨β.1, h⟩)
                  else mrem ⟨β.1, h⟩)) *
            (∏ γ : {a : A // a ∉ insert α B},
              ∏ ω : {β : A // β ∈ insert α B} → Bool,
                f_sub γ.1 (fun β =>
                  if h : β.1 ∈ insert α B then (if ω ⟨β.1, h⟩ then m1 ⟨β.1, h⟩ else eIn.symm (m0, x0) ⟨β.1, h⟩)
                  else mrem ⟨β.1, h⟩))) =
        ∑ m1 : {β : A // β ∈ B} → X, ∑ x1 : X,
          ∑ mrem : {β : A // β ∉ insert α B} → X,
            (∏ ω : {β : A // β ∈ insert α B} → Bool,
              f (fun a => if h : a ∈ insert α B then (if ω ⟨a, h⟩ then eIn.symm (m1, x1) ⟨a, h⟩ else eIn.symm (m0, x0) ⟨a, h⟩) else mrem ⟨a, h⟩)) *
            (∏ γ : {a : A // a ∈ insert α B},
              ∏ ωγ : {β : A // β ∈ insert α B ∧ β ≠ γ.1} → Bool,
                ν_sub γ.1 (fun β =>
                  if h : β.1 ∈ insert α B then (if ωγ ⟨β.1, h, β.2⟩ then eIn.symm (m1, x1) ⟨β.1, h⟩ else eIn.symm (m0, x0) ⟨β.1, h⟩)
                  else mrem ⟨β.1, h⟩)) *
            (∏ γ : {a : A // a ∉ insert α B},
              ∏ ω : {β : A // β ∈ insert α B} → Bool,
                f_sub γ.1 (fun β =>
                  if h : β.1 ∈ insert α B then (if ω ⟨β.1, h⟩ then eIn.symm (m1, x1) ⟨β.1, h⟩ else eIn.symm (m0, x0) ⟨β.1, h⟩)
                  else mrem ⟨β.1, h⟩)) := by
      intro m0 x0
      trans ∑ p1 : ({β : A // β ∈ B} → X) × X,
          ∑ mrem : {β : A // β ∉ insert α B} → X,
            (∏ ω : {β : A // β ∈ insert α B} → Bool,
              f (fun a => if h : a ∈ insert α B then (if ω ⟨a, h⟩ then eIn.symm p1 ⟨a, h⟩ else eIn.symm (m0, x0) ⟨a, h⟩) else mrem ⟨a, h⟩)) *
            (∏ γ : {a : A // a ∈ insert α B},
              ∏ ωγ : {β : A // β ∈ insert α B ∧ β ≠ γ.1} → Bool,
                ν_sub γ.1 (fun β =>
                  if h : β.1 ∈ insert α B then (if ωγ ⟨β.1, h, β.2⟩ then eIn.symm p1 ⟨β.1, h⟩ else eIn.symm (m0, x0) ⟨β.1, h⟩)
                  else mrem ⟨β.1, h⟩)) *
            (∏ γ : {a : A // a ∉ insert α B},
              ∏ ω : {β : A // β ∈ insert α B} → Bool,
                f_sub γ.1 (fun β =>
                  if h : β.1 ∈ insert α B then (if ω ⟨β.1, h⟩ then eIn.symm p1 ⟨β.1, h⟩ else eIn.symm (m0, x0) ⟨β.1, h⟩)
                  else mrem ⟨β.1, h⟩))
      · exact (Fintype.sum_equiv eIn.symm _ _ (fun _ => rfl)).symm
      · exact Fintype.sum_prod_type _
    simp_rw [hIn1]
    -- Reorder LHS sums to match ∑ m0, ∑ m1, ∑ mrem, ∑ x0, ∑ x1
    have hreord : ∀ (F : ({β : A // β ∈ B} → X) → ({β : A // β ∈ B} → X) → ({β : A // β ∉ insert α B} → X) → X → X → ℝ),
        (∑ m0, ∑ x0, ∑ m1, ∑ x1, ∑ mrem, F m0 m1 mrem x0 x1) =
        ∑ q : Outer, ∑ x0 : X, ∑ x1 : X, F q.1 q.2.1 q.2.2 x0 x1 := by
      intro F
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro m0 _
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m1 _
      trans ∑ x0 : X, ∑ mrem : {β : A // β ∉ insert α B} → X, ∑ x1 : X, F m0 m1 mrem x0 x1
      · apply Finset.sum_congr rfl; intro x0 _; exact Finset.sum_comm
      · rw [Finset.sum_comm]
    rw [hreord]
    apply Finset.sum_congr rfl; intro q _
    dsimp [w_fn, b_fn]
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x0 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x1 _
    -- Match the integrand for fixed q = (m0, m1, mrem), x0, x1!
    -- Split ∏ ω over insert α B into bool false (x0) and bool true (x1)
    have hF_split : (∏ ω : {β : A // β ∈ insert α B} → Bool,
        f (fun a => if h : a ∈ insert α B then (if ω ⟨a, h⟩ then eIn.symm (q.2.1, x1) ⟨a, h⟩ else eIn.symm (q.1, x0) ⟨a, h⟩)
                    else q.2.2 ⟨a, h⟩)) =
      (∏ ω : {β : A // β ∈ B} → Bool,
        f (fun a => if h : a ∈ B then (if ω ⟨a, h⟩ then q.2.1 ⟨a, h⟩ else q.1 ⟨a, h⟩) else combineO q x0 ⟨a, h⟩)) *
      (∏ ω : {β : A // β ∈ B} → Bool,
        f (fun a => if h : a ∈ B then (if ω ⟨a, h⟩ then q.2.1 ⟨a, h⟩ else q.1 ⟨a, h⟩) else combineO q x1 ⟨a, h⟩)) := by
      rw [Fintype.prod_equiv eBool _ (fun p =>
        f (fun a => if h : a ∈ insert α B then (if eBool.symm p ⟨a, h⟩ then eIn.symm (q.2.1, x1) ⟨a, h⟩ else eIn.symm (q.1, x0) ⟨a, h⟩)
                    else q.2.2 ⟨a, h⟩)) (fun ω => by simp)]
      rw [Fintype.prod_prod_type, Finset.prod_comm, Fintype.prod_bool, mul_comm]
      congr 1
      · apply Finset.prod_congr rfl; intro ω _; congr 1; funext a
        by_cases haB : a ∈ B
        · have hne : a ≠ α := fun h => hα (h ▸ haB)
          simp [haB, hne, eBool, eIn, Finset.mem_insert_of_mem haB]
        · by_cases haα : a = α
          · subst haα; simp [hα, eBool, eIn, combineO]
          · simp [haB, haα, combineO]
      · apply Finset.prod_congr rfl; intro ω _; congr 1; funext a
        by_cases haB : a ∈ B
        · have hne : a ≠ α := fun h => hα (h ▸ haB)
          simp [haB, hne, eBool, eIn, Finset.mem_insert_of_mem haB]
        · by_cases haα : a = α
          · subst haα; simp [hα, eBool, eIn, combineO]
          · simp [haB, haα, combineO]
    have hFsub_split : (∏ γ : {a : A // a ∉ insert α B},
        ∏ ω : {β : A // β ∈ insert α B} → Bool,
          f_sub γ.1 (fun β =>
            if h : β.1 ∈ insert α B then (if ω ⟨β.1, h⟩ then eIn.symm (q.2.1, x1) ⟨β.1, h⟩ else eIn.symm (q.1, x0) ⟨β.1, h⟩)
            else q.2.2 ⟨β.1, h⟩)) =
      (∏ γ : {a : A // a ∉ insert α B},
        ∏ ω : {β : A // β ∈ B} → Bool,
          f_sub γ.1 (fun β =>
            if h : β.1 ∈ B then (if ω ⟨β.1, h⟩ then q.2.1 ⟨β.1, h⟩ else q.1 ⟨β.1, h⟩)
            else combineO q x0 ⟨β.1, h⟩)) *
      (∏ γ : {a : A // a ∉ insert α B},
        ∏ ω : {β : A // β ∈ B} → Bool,
          f_sub γ.1 (fun β =>
            if h : β.1 ∈ B then (if ω ⟨β.1, h⟩ then q.2.1 ⟨β.1, h⟩ else q.1 ⟨β.1, h⟩)
            else combineO q x1 ⟨β.1, h⟩)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro γ _
      rw [Fintype.prod_equiv eBool _ (fun p =>
        f_sub γ.1 (fun β =>
          if h : β.1 ∈ insert α B then (if eBool.symm p ⟨β.1, h⟩ then eIn.symm (q.2.1, x1) ⟨β.1, h⟩ else eIn.symm (q.1, x0) ⟨β.1, h⟩)
          else q.2.2 ⟨β.1, h⟩)) (fun ω => by simp)]
      rw [Fintype.prod_prod_type, Finset.prod_comm, Fintype.prod_bool, mul_comm]
      congr 1
      · apply Finset.prod_congr rfl; intro ω _; congr 1; funext β
        by_cases hβB : β.1 ∈ B
        · have hne : β.1 ≠ α := fun h => hα (h ▸ hβB)
          simp [hβB, hne, eBool, eIn, Finset.mem_insert_of_mem hβB]
        · by_cases hβα : β.1 = α
          · simp [hβB, hβα, hα, eBool, eIn, combineO]
          · simp [hβB, hβα, combineO]
      · apply Finset.prod_congr rfl; intro ω _; congr 1; funext β
        by_cases hβB : β.1 ∈ B
        · have hne : β.1 ≠ α := fun h => hα (h ▸ hβB)
          simp [hβB, hne, eBool, eIn, Finset.mem_insert_of_mem hβB]
        · by_cases hβα : β.1 = α
          · simp [hβB, hβα, hα, eBool, eIn, combineO]
          · simp [hβB, hβα, combineO]
    have hNu_split : (∏ γ : {a : A // a ∈ insert α B},
        ∏ ωγ : {β : A // β ∈ insert α B ∧ β ≠ γ.1} → Bool,
          ν_sub γ.1 (fun β =>
            if h : β.1 ∈ insert α B then (if ωγ ⟨β.1, h, β.2⟩ then eIn.symm (q.2.1, x1) ⟨β.1, h⟩ else eIn.symm (q.1, x0) ⟨β.1, h⟩)
            else q.2.2 ⟨β.1, h⟩)) =
      (∏ ω : {β : A // β ∈ B} → Bool,
        ν_sub α (fun β =>
          if h : β.1 ∈ B then (if ω ⟨β.1, h⟩ then q.2.1 ⟨β.1, h⟩ else q.1 ⟨β.1, h⟩)
          else q.2.2 ⟨β.1, by simp [h, β.2]⟩)) *
      ((∏ γ : {a : A // a ∈ B},
        ∏ ωγ : {β : A // β ∈ B ∧ β ≠ γ.1} → Bool,
          ν_sub γ.1 (fun β =>
            if h : β.1 ∈ B then (if ωγ ⟨β.1, h, β.2⟩ then q.2.1 ⟨β.1, h⟩ else q.1 ⟨β.1, h⟩)
            else combineO q x0 ⟨β.1, h⟩)) *
      (∏ γ : {a : A // a ∈ B},
        ∏ ωγ : {β : A // β ∈ B ∧ β ≠ γ.1} → Bool,
          ν_sub γ.1 (fun β =>
            if h : β.1 ∈ B then (if ωγ ⟨β.1, h, β.2⟩ then q.2.1 ⟨β.1, h⟩ else q.1 ⟨β.1, h⟩)
            else combineO q x1 ⟨β.1, h⟩))) := by
      rw [← Fintype.prod_equiv eInSub.symm (fun o =>
        ∏ ωγ : {β : A // β ∈ insert α B ∧ β ≠ (eInSub.symm o).1} → Bool,
          ν_sub (eInSub.symm o).1 (fun β =>
            if h : β.1 ∈ insert α B then (if ωγ ⟨β.1, h, β.2⟩ then eIn.symm (q.2.1, x1) ⟨β.1, h⟩ else eIn.symm (q.1, x0) ⟨β.1, h⟩)
            else q.2.2 ⟨β.1, h⟩)) _ (fun _ => rfl)]
      rw [Fintype.prod_option]
      congr 1
      · change (∏ ωγ : {β : A // β ∈ insert α B ∧ β ≠ α} → Bool,
          ν_sub α (fun β =>
            if h : β.1 ∈ insert α B then (if ωγ ⟨β.1, h, β.2⟩ then eIn.symm (q.2.1, x1) ⟨β.1, h⟩ else eIn.symm (q.1, x0) ⟨β.1, h⟩)
            else q.2.2 ⟨β.1, h⟩)) = _
        let eα : ({β : A // β ∈ insert α B ∧ β ≠ α} → Bool) ≃ ({β : A // β ∈ B} → Bool) :=
          { toFun := fun ω β => ω ⟨β.1, Finset.mem_insert_of_mem β.2, fun h => hα (h ▸ β.2)⟩
            invFun := fun ω β => ω ⟨β.1, Finset.mem_of_mem_insert_of_ne β.2.1 β.2.2⟩
            left_inv := fun ω => by funext β; rfl
            right_inv := fun ω => by funext β; rfl }
        apply Fintype.prod_equiv eα
        intro ω
        congr 1; funext β
        by_cases hβB : β.1 ∈ B
        · have hne : β.1 ≠ α := fun h => hα (h ▸ hβB)
          simp [hβB, hne, eIn, eα, Finset.mem_insert_of_mem hβB]
        · have hne : β.1 ≠ α := β.2
          simp [hβB, hne]
      · rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro γ _
        change (∏ ωγ : {β : A // β ∈ insert α B ∧ β ≠ γ.1} → Bool,
          ν_sub γ.1 (fun β =>
            if h : β.1 ∈ insert α B then (if ωγ ⟨β.1, h, β.2⟩ then eIn.symm (q.2.1, x1) ⟨β.1, h⟩ else eIn.symm (q.1, x0) ⟨β.1, h⟩)
            else q.2.2 ⟨β.1, h⟩)) = _
        have hγα : γ.1 ≠ α := fun h => hα (h ▸ γ.2)
        let eγ : ({β : A // β ∈ insert α B ∧ β ≠ γ.1} → Bool) ≃ ({β : A // β ∈ B ∧ β ≠ γ.1} → Bool) × Bool :=
          { toFun := fun ω => (fun β => ω ⟨β.1, Finset.mem_insert_of_mem β.2.1, β.2.2⟩,
                               ω ⟨α, Finset.mem_insert_self α B, hγα.symm⟩)
            invFun := fun p β => if h : β.1 = α then p.2 else p.1 ⟨β.1, Finset.mem_of_mem_insert_of_ne β.2.1 h, β.2.2⟩
            left_inv := fun ω => by
              funext β; by_cases h : β.1 = α
              · simp [h]; congr 1; exact Subtype.ext h.symm
              · simp [h]
            right_inv := fun p => by
              apply Prod.ext
              · funext β
                have hne : β.1 ≠ α := fun h => hα (h ▸ β.2.1)
                simp [hne]
              · simp }
        rw [← Fintype.prod_equiv eγ.symm (fun p =>
          ν_sub γ.1 (fun β =>
            if h : β.1 ∈ insert α B then (if eγ.symm p ⟨β.1, h, β.2⟩ then eIn.symm (q.2.1, x1) ⟨β.1, h⟩ else eIn.symm (q.1, x0) ⟨β.1, h⟩)
            else q.2.2 ⟨β.1, h⟩)) _ (fun _ => rfl)]
        rw [Fintype.prod_prod_type, Finset.prod_comm, Fintype.prod_bool, mul_comm]
        congr 1
        · apply Finset.prod_congr rfl; intro ωγ _; congr 1; funext β
          by_cases hβB : β.1 ∈ B
          · have hne : β.1 ≠ α := fun h => hα (h ▸ hβB)
            simp [hβB, hne, eIn, eγ, Finset.mem_insert_of_mem hβB]
          · by_cases hβα : β.1 = α
            · simp [hβB, hβα, hα, eIn, eγ, combineO]
            · simp [hβB, hβα, combineO]
        · apply Finset.prod_congr rfl; intro ωγ _; congr 1; funext β
          by_cases hβB : β.1 ∈ B
          · have hne : β.1 ≠ α := fun h => hα (h ▸ hβB)
            simp [hβB, hne, eIn, eγ, Finset.mem_insert_of_mem hβB]
          · by_cases hβα : β.1 = α
            · simp [hβB, hβα, hα, eIn, eγ, combineO]
            · simp [hβB, hβα, combineO]
    rw [hF_split, hFsub_split]
    have hring : ∀ (a1 a2 b0 b1 b2 c1 c2 : ℝ),
        (a1 * a2) * (b0 * (b1 * b2)) * (c1 * c2) = b0 * ((a1 * b1 * c1) * (a2 * b2 * c2)) := by
      intros; ring
    rw [← hring]
    have hmul : ∀ {x y z w : ℝ}, y = w → x * y * z = x * w * z := fun h => by rw [h]
    exact hmul hNu_split
  have hIns_nn : 0 ≤ wgnTerm f f_sub ν_sub (insert α B) := by
    rw [hIns_eq]
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg fun q _ => mul_nonneg (Finset.prod_nonneg fun _ _ => hν_nn α _) (sq_nonneg _)
  refine ⟨?_, hIns_nn⟩
  have hden_pos : (0 : ℝ) < (Fintype.card X : ℝ) ^ (Fintype.card A + B.card) := by positivity
  rw [hB_eq, hIns_eq, abs_div, abs_of_pos hden_pos, div_pow]
  have hCS := weighted_cs_sum Finset.univ a_fn w_fn b_fn haw
  have hBox := box_step_bound α B hα (ν_sub α) (hν_nn α)
  have hWsum_eq : ∑ q : Outer, w_fn q =
      ∑ m0 : {β : A // β ∈ B} → X, ∑ m1 : {β : A // β ∈ B} → X,
        ∑ m_rem : {β : A // β ∉ insert α B} → X,
          ∏ ω : {β : A // β ∈ B} → Bool,
            ν_sub α (fun β =>
              if h : β.1 ∈ B then (if ω ⟨β.1, h⟩ then m1 ⟨β.1, h⟩ else m0 ⟨β.1, h⟩)
              else m_rem ⟨β.1, by simp [h, β.2]⟩) := by
    dsimp [Outer, w_fn]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro m0 _
    rw [Fintype.sum_prod_type]
  have hexp_eq : ((Fintype.card X : ℝ) ^ (Fintype.card A + B.card)) ^ 2 =
      (Fintype.card X : ℝ) ^ (Fintype.card A - 1 + B.card) *
      (Fintype.card X : ℝ) ^ (Fintype.card A + (insert α B).card) := by
    rw [← pow_mul, ← pow_add, Finset.card_insert_of_notMem hα]
    congr 1; omega
  rw [hexp_eq]
  have hS2_nn : 0 ≤ (∑ q : Outer, w_fn q * (b_fn q) ^ 2) /
      (Fintype.card X : ℝ) ^ (Fintype.card A + (insert α B).card) := by
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg fun q _ => mul_nonneg (Finset.prod_nonneg fun _ _ => hν_nn α _) (sq_nonneg _)
  calc |∑ q : Outer, a_fn q * b_fn q| ^ 2 /
        ((Fintype.card X : ℝ) ^ (Fintype.card A - 1 + B.card) *
          (Fintype.card X : ℝ) ^ (Fintype.card A + (insert α B).card))
      ≤ ((∑ q : Outer, w_fn q) * (∑ q : Outer, w_fn q * (b_fn q) ^ 2)) /
        ((Fintype.card X : ℝ) ^ (Fintype.card A - 1 + B.card) *
          (Fintype.card X : ℝ) ^ (Fintype.card A + (insert α B).card)) :=
        div_le_div_of_nonneg_right hCS (by positivity)
    _ = ((∑ q : Outer, w_fn q) / (Fintype.card X : ℝ) ^ (Fintype.card A - 1 + B.card)) *
        ((∑ q : Outer, w_fn q * (b_fn q) ^ 2) / (Fintype.card X : ℝ) ^ (Fintype.card A + (insert α B).card)) := by
        rw [div_mul_div_comm]
    _ ≤ (boxNorm (ν_sub α)) ^ ((2 : ℝ) ^ B.card) *
        ((∑ q : Outer, w_fn q * (b_fn q) ^ 2) / (Fintype.card X : ℝ) ^ (Fintype.card A + (insert α B).card)) := by
        rw [hWsum_eq]
        exact mul_le_mul_of_nonneg_right hBox hS2_nn

theorem prove_claim_5 : claim_5 := by
  intro X A _ _ _ _ _ f f_sub ν_sub _ hbound
  have hν_nn : ∀ β x, 0 ≤ ν_sub β x := fun β x => (abs_nonneg _).trans (hbound β x)
  have hbox_nn : ∀ β, 0 ≤ boxNorm (ν_sub β) := fun β =>
    Real.rpow_nonneg (boxNormPow_nonneg_of_nonneg (ν_sub β) (hν_nn β)) _
  -- Induct on B : Finset A
  have hind : ∀ B : Finset A,
      |wgnTerm f f_sub ν_sub ∅| ^ (2 ^ B.card) ≤
        |wgnTerm f f_sub ν_sub B| * ∏ α ∈ B, (boxNorm (ν_sub α)) ^ ((2 : ℝ) ^ (B.card - 1)) ∧
      (B.Nonempty → 0 ≤ wgnTerm f f_sub ν_sub B) := by
    intro B
    induction B using Finset.induction_on with
    | empty =>
      simp
    | insert α B hα ih =>
      obtain ⟨hstep, hnn⟩ := wgn_step f f_sub ν_sub hbound α B hα
      refine ⟨?_, fun _ => hnn⟩
      rw [Finset.card_insert_of_notMem hα, pow_succ, pow_mul, Finset.prod_insert hα, abs_of_nonneg hnn]
      have hsq := pow_le_pow_left₀ (by positivity) ih.1 2
      rw [mul_pow] at hsq
      refine hsq.trans ?_
      have hprod_sq : (∏ β ∈ B, (boxNorm (ν_sub β)) ^ ((2 : ℝ) ^ (B.card - 1))) ^ 2 =
          ∏ β ∈ B, (boxNorm (ν_sub β)) ^ ((2 : ℝ) ^ B.card) := by
        rw [← Finset.prod_pow]
        apply Finset.prod_congr rfl; intro β hβ
        have hBpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨β, hβ⟩
        rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (hbox_nn β)]
        congr 1
        have h2 : (2 : ℝ) ^ (B.card - 1) * (2 : ℕ) = (2 : ℝ) ^ B.card := by
          conv_rhs => rw [show B.card = (B.card - 1) + 1 by omega, pow_succ]
          norm_num
        exact h2
      rw [hprod_sq, Nat.add_sub_cancel]
      calc |wgnTerm f f_sub ν_sub B| ^ 2 * ∏ β ∈ B, (boxNorm (ν_sub β)) ^ ((2 : ℝ) ^ B.card)
          ≤ ((boxNorm (ν_sub α)) ^ ((2 : ℝ) ^ B.card) * wgnTerm f f_sub ν_sub (insert α B)) *
              ∏ β ∈ B, (boxNorm (ν_sub β)) ^ ((2 : ℝ) ^ B.card) :=
            mul_le_mul_of_nonneg_right hstep (Finset.prod_nonneg fun β _ => Real.rpow_nonneg (hbox_nn β) _)
        _ = wgnTerm f f_sub ν_sub (insert α B) *
              ((boxNorm (ν_sub α)) ^ ((2 : ℝ) ^ B.card) *
                ∏ β ∈ B, (boxNorm (ν_sub β)) ^ ((2 : ℝ) ^ B.card)) := by ring
  obtain ⟨huniv, huniv_nn⟩ := hind Finset.univ
  have huniv_ne : (Finset.univ : Finset A).Nonempty := Finset.univ_nonempty
  have hW_nn : 0 ≤ wgnTerm f f_sub ν_sub Finset.univ := huniv_nn huniv_ne
  -- Identify wgnTerm ∅ with the LHS average
  have hEmpty : wgnTerm f f_sub ν_sub ∅ =
      (∑ m : A → X, f m * ∏ α : A, f_sub α (fun β => m β.1)) /
      ((Fintype.card X : ℝ) ^ (Fintype.card A)) := by
    unfold wgnTerm
    simp only [Finset.card_empty, add_zero]
    congr 1
    have hsumU : ∀ (F : ({β : A // β ∈ (∅ : Finset A)} → X) → ℝ),
        ∑ m : {β : A // β ∈ (∅ : Finset A)} → X, F m = F (fun β => absurd β.2 (Finset.notMem_empty _)) := by
      intro F
      rw [Fintype.sum_eq_single (fun β => absurd β.2 (Finset.notMem_empty _))]
      intro b hb; exfalso; apply hb; funext β; exact absurd β.2 (Finset.notMem_empty _)
    have hprodU : ∀ (F : ({β : A // β ∈ (∅ : Finset A)} → Bool) → ℝ),
        ∏ ω : {β : A // β ∈ (∅ : Finset A)} → Bool, F ω = F (fun β => absurd β.2 (Finset.notMem_empty _)) := by
      intro F
      rw [Fintype.prod_eq_single (fun β => absurd β.2 (Finset.notMem_empty _))]
      intro b hb; exfalso; apply hb; funext β; exact absurd β.2 (Finset.notMem_empty _)
    have hprodE : ∀ (F : {a : A // a ∈ (∅ : Finset A)} → ℝ),
        ∏ γ : {a : A // a ∈ (∅ : Finset A)}, F γ = 1 := by
      intro F
      apply Finset.prod_eq_one; intro γ _; exact absurd γ.2 (Finset.notMem_empty _)
    simp_rw [hsumU, hprodU, hprodE, mul_one]
    let eA : ({β : A // β ∉ (∅ : Finset A)} → X) ≃ (A → X) :=
      { toFun := fun g a => g ⟨a, Finset.notMem_empty a⟩
        invFun := fun g β => g β.1
        left_inv := fun g => by funext β; rfl
        right_inv := fun g => by funext a; rfl }
    apply Fintype.sum_equiv eA
    intro g
    congr 1
    let eSub : {a : A // a ∉ (∅ : Finset A)} ≃ A := Equiv.subtypeUnivEquiv (fun a => Finset.notMem_empty a)
    apply Fintype.prod_equiv eSub
    intro γ
    congr 1
  -- Identify wgnTerm univ with weightedBoxNormPow
  have hFull : wgnTerm f f_sub ν_sub Finset.univ = weightedBoxNormPow f ν_sub := by
    unfold wgnTerm weightedBoxNormPow
    rw [Finset.card_univ, two_mul]
    congr 1
    have hsumN : ∀ (F : ({β : A // β ∉ (Finset.univ : Finset A)} → X) → ℝ),
        ∑ m : {β : A // β ∉ (Finset.univ : Finset A)} → X, F m =
        F (fun β => absurd (Finset.mem_univ β.1) β.2) := by
      intro F
      rw [Fintype.sum_eq_single (fun β => absurd (Finset.mem_univ β.1) β.2)]
      intro b hb; exfalso; apply hb; funext β; exact absurd (Finset.mem_univ β.1) β.2
    have hprodN : ∀ (F : {a : A // a ∉ (Finset.univ : Finset A)} → ℝ),
        ∏ γ : {a : A // a ∉ (Finset.univ : Finset A)}, F γ = 1 := by
      intro F; apply Finset.prod_eq_one; intro γ _; exact absurd (Finset.mem_univ γ.1) γ.2
    simp_rw [hsumN, hprodN, mul_one]
    let eU : ({β : A // β ∈ (Finset.univ : Finset A)} → X) ≃ (A → X) :=
      { toFun := fun g a => g ⟨a, Finset.mem_univ a⟩
        invFun := fun g β => g β.1
        left_inv := fun g => by funext β; rfl
        right_inv := fun g => by funext a; rfl }
    let eBU : ({β : A // β ∈ (Finset.univ : Finset A)} → Bool) ≃ (A → Bool) :=
      { toFun := fun g a => g ⟨a, Finset.mem_univ a⟩
        invFun := fun g β => g β.1
        left_inv := fun g => by funext β; rfl
        right_inv := fun g => by funext a; rfl }
    rw [Fintype.sum_equiv eU _ (fun m0 => ∑ m1 : A → X,
      (∏ ω : A → Bool, f (fun a => if ω a then m1 a else m0 a)) *
      (∏ α : A, ∏ ωα : {β : A // β ≠ α} → Bool,
        ν_sub α (fun β => if ωα β then m1 β.1 else m0 β.1)))]
    intro m0
    rw [Fintype.sum_equiv eU _ (fun m1 =>
      (∏ ω : A → Bool, f (fun a => if ω a then m1 a else eU m0 a)) *
      (∏ α : A, ∏ ωα : {β : A // β ≠ α} → Bool,
        ν_sub α (fun β => if ωα β then m1 β.1 else eU m0 β.1)))]
    intro m1
    congr 1
    · rw [Fintype.prod_equiv eBU _ (fun ω => f (fun a => if ω a then eU m1 a else eU m0 a))]
      intro ω; congr 1; funext a; simp [eU, eBU]
    · let eSub : {a : A // a ∈ (Finset.univ : Finset A)} ≃ A :=
        Equiv.subtypeUnivEquiv Finset.mem_univ
      rw [Fintype.prod_equiv eSub _ (fun α => ∏ ωα : {β : A // β ≠ α} → Bool,
        ν_sub α (fun β => if ωα β then eU m1 β.1 else eU m0 β.1))]
      intro γ
      let eBα : ({β : A // β ∈ (Finset.univ : Finset A) ∧ β ≠ γ.1} → Bool) ≃ ({β : A // β ≠ γ.1} → Bool) :=
        { toFun := fun ω β => ω ⟨β.1, Finset.mem_univ β.1, β.2⟩
          invFun := fun ω β => ω ⟨β.1, β.2.2⟩
          left_inv := fun ω => by funext β; rfl
          right_inv := fun ω => by funext β; rfl }
      apply Fintype.prod_equiv eBα
      intro ωγ
      congr 1; funext β; simp [eU, eBα]
  rw [hEmpty, hFull, Finset.card_univ] at huniv
  rw [hFull] at hW_nn
  rw [abs_of_nonneg hW_nn] at huniv
  -- Take 2^(card A)-th root of huniv
  have hApos : 1 ≤ Fintype.card A := Fintype.card_pos
  have hroot := Real.rpow_le_rpow (by positivity) huniv (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ Fintype.card A)
  rw [← Real.rpow_natCast |(∑ m : A → X, f m * ∏ α : A, f_sub α (fun β => m β.1)) /
      ((Fintype.card X : ℝ) ^ (Fintype.card A))| (2 ^ Fintype.card A), ← Real.rpow_mul (abs_nonneg _)] at hroot
  have hexp1 : ((2 ^ Fintype.card A : ℕ) : ℝ) * (1 / (2 : ℝ) ^ Fintype.card A) = 1 := by
    push_cast; field_simp
  rw [hexp1, Real.rpow_one] at hroot
  have hprod_rpow : ∀ (s : Finset A) (F : A → ℝ) (p : ℝ),
      (∀ α ∈ s, 0 ≤ F α) → (∏ α ∈ s, F α) ^ p = ∏ α ∈ s, (F α) ^ p := by
    intro s F p hF
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hF a (Finset.mem_insert_self _ _))
          (Finset.prod_nonneg fun x hx => hF x (Finset.mem_insert_of_mem hx)),
        ih (fun x hx => hF x (Finset.mem_insert_of_mem hx))]
  refine hroot.trans_eq ?_
  rw [Real.mul_rpow hW_nn (Finset.prod_nonneg fun α _ => Real.rpow_nonneg (hbox_nn α) _),
    hprod_rpow Finset.univ _ _ (fun α _ => Real.rpow_nonneg (hbox_nn α) _)]
  congr 1
  · unfold weightedBoxNorm
    exact (abs_of_nonneg (Real.rpow_nonneg hW_nn _)).symm
  · apply Finset.prod_congr rfl; intro α _
    rw [← Real.rpow_mul (hbox_nn α)]
    congr 1
    have h2 : (2 : ℝ) ^ Fintype.card A = (2 : ℝ) ^ (Fintype.card A - 1) * 2 := by
      conv_lhs => rw [show Fintype.card A = (Fintype.card A - 1) + 1 by omega, pow_succ]
    rw [h2]; field_simp

-- Proof of claim_6 (Lemma A.3)
private lemma localGowersPow_perm (N : ℕ) [NeZero N] (s : ℕ) {d : ℕ} (e : Fin d ≃ Fin d)
    (a : Fin d → ℤ) (g : ZMod N → ℝ) :
    localGowersPow N s (a ∘ e) g = localGowersPow N s a g := by
  unfold localGowersPow
  dsimp only
  congr 1
  let eM : (Fin d → Finset.Icc 1 s) ≃ (Fin d → Finset.Icc 1 s) := Equiv.arrowCongr e (Equiv.refl _)
  let eB : (Fin d → Bool) ≃ (Fin d → Bool) := Equiv.arrowCongr e (Equiv.refl _)
  rw [Fintype.sum_equiv eM _ (fun m0 => ∑ m1 : Fin d → Finset.Icc 1 s,
    (∑ x : ZMod N, ∏ ω : Fin d → Bool,
      g (x - ((∑ j : Fin d, ((if ω j then (m1 j : ℕ) else (m0 j : ℕ)) : ℤ) * a j : ℤ) : ZMod N))) / (N : ℝ))]
  intro m0
  rw [Fintype.sum_equiv eM _ (fun m1 =>
    (∑ x : ZMod N, ∏ ω : Fin d → Bool,
      g (x - ((∑ j : Fin d, ((if ω j then (m1 j : ℕ) else (eM m0 j : ℕ)) : ℤ) * a j : ℤ) : ZMod N))) / (N : ℝ))]
  intro m1
  congr 1
  apply Finset.sum_congr rfl; intro x _
  rw [Fintype.prod_equiv eB _ (fun ω =>
    g (x - ((∑ j : Fin d, ((if ω j then (eM m1 j : ℕ) else (eM m0 j : ℕ)) : ℤ) * a j : ℤ) : ZMod N)))]
  intro ω
  congr 2; congr 1
  rw [Fintype.sum_equiv e _ (fun j => ((if eB ω j then (eM m1 j : ℕ) else (eM m0 j : ℕ)) : ℤ) * a j)]
  intro j
  simp [eB, eM]

private lemma localGowersPow_sq_le_snoc (N : ℕ) [NeZero N] (s : ℕ) (hs : 1 ≤ s) {d : ℕ}
    (a : Fin d → ℤ) (b : ℤ) (g : ZMod N → ℝ) :
    (localGowersPow N s a g) ^ 2 ≤ localGowersPow N s (Fin.snoc a b) g ∧
    0 ≤ localGowersPow N s (Fin.snoc a b) g := by
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hScard : (Finset.Icc 1 s).card = s := by simp
  have hSpos : (0 : ℝ) < ((Finset.Icc 1 s).card : ℝ) := by rw [hScard]; exact Nat.cast_pos.mpr (by omega)
  set S := Finset.Icc 1 s
  set hfun : (Fin d → S) → (Fin d → S) → ZMod N → ℝ := fun m0 m1 x =>
    ∏ ω : Fin d → Bool,
      g (x - ((∑ j : Fin d, ((if ω j then (m1 j : ℕ) else (m0 j : ℕ)) : ℤ) * a j : ℤ) : ZMod N))
  -- Rewrite localGowersPow (Fin.snoc a b) as average of (average_m hfun(x - m*b))^2
  have hSnoc : localGowersPow N s (Fin.snoc a b) g =
      (∑ m0 : Fin d → S, ∑ m1 : Fin d → S, ∑ x : ZMod N,
        ((∑ ms : S, hfun m0 m1 (x - (((ms : ℕ) : ℤ) * b : ℤ))) / (S.card : ℝ)) ^ 2) /
      ((S.card : ℝ) ^ (2 * d) * (N : ℝ)) := by
    unfold localGowersPow
    let eM : (Fin (d + 1) → S) ≃ (Fin d → S) × S :=
      { toFun := fun m => (Fin.init m, m (Fin.last d))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun m => Fin.snoc_init_self m
        right_inv := fun p => Prod.ext (by funext i; simp) (by simp) }
    let eB : (Fin (d + 1) → Bool) ≃ (Fin d → Bool) × Bool :=
      { toFun := fun ω => (Fin.init ω, ω (Fin.last d))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun ω => Fin.snoc_init_self ω
        right_inv := fun p => Prod.ext (by funext i; simp) (by simp) }
    have hprod_eq : ∀ (m0 m1 : Fin d → S) (s0 s1 : S) (x : ZMod N),
        (∏ ω : Fin (d + 1) → Bool,
          g (x - ((∑ j : Fin (d + 1),
            ((if ω j then ((Fin.snoc (α := fun _ => S) m1 s1 j : S) : ℕ) else ((Fin.snoc (α := fun _ => S) m0 s0 j : S) : ℕ)) : ℤ) * Fin.snoc (α := fun _ => ℤ) a b j : ℤ) : ZMod N))) =
        hfun m0 m1 (x - (((s0 : ℕ) : ℤ) * b : ℤ)) * hfun m0 m1 (x - (((s1 : ℕ) : ℤ) * b : ℤ)) := by
      intro m0 m1 s0 s1 x
      rw [Fintype.prod_equiv eB _ (fun p =>
        g (x - ((∑ j : Fin (d + 1),
          ((if Fin.snoc (α := fun _ => Bool) p.1 p.2 j then ((Fin.snoc (α := fun _ => S) m1 s1 j : S) : ℕ) else ((Fin.snoc (α := fun _ => S) m0 s0 j : S) : ℕ)) : ℤ) * Fin.snoc (α := fun _ => ℤ) a b j : ℤ) : ZMod N)))
        (fun ω => by simp [eB])]
      rw [Fintype.prod_prod_type, Finset.prod_comm, Fintype.prod_bool, mul_comm]
      dsimp [hfun]
      congr 1
      · apply Finset.prod_congr rfl; intro ω _
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte, Int.cast_add, sub_add_eq_sub_sub]
        rw [sub_right_comm]
      · apply Finset.prod_congr rfl; intro ω _
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, ite_true, ↓reduceIte, Int.cast_add, sub_add_eq_sub_sub]
        rw [sub_right_comm]
    have hsum_m0 : (∑ m0 : Fin (d + 1) → S, ∑ m1 : Fin (d + 1) → S,
        (∑ x : ZMod N, ∏ ω : Fin (d + 1) → Bool,
          g (x - ((∑ j : Fin (d + 1),
            ((if ω j then (m1 j : ℕ) else (m0 j : ℕ)) : ℤ) * Fin.snoc (α := fun _ => ℤ) a b j : ℤ) : ZMod N))) / (N : ℝ)) =
      ∑ p0 : (Fin d → S) × S, ∑ p1 : (Fin d → S) × S,
        (∑ x : ZMod N, ∏ ω : Fin (d + 1) → Bool,
          g (x - ((∑ j : Fin (d + 1),
            ((if ω j then ((Fin.snoc (α := fun _ => S) p1.1 p1.2 j : S) : ℕ) else ((Fin.snoc (α := fun _ => S) p0.1 p0.2 j : S) : ℕ)) : ℤ) * Fin.snoc (α := fun _ => ℤ) a b j : ℤ) : ZMod N))) / (N : ℝ) := by
      symm
      apply Fintype.sum_equiv eM.symm
      intro p0
      apply Fintype.sum_equiv eM.symm
      intro p1
      rfl
    change (∑ m0 : Fin (d + 1) → S, ∑ m1 : Fin (d + 1) → S,
        (∑ x : ZMod N, ∏ ω : Fin (d + 1) → Bool,
          g (x - ((∑ j : Fin (d + 1),
            ((if ω j then (m1 j : ℕ) else (m0 j : ℕ)) : ℤ) * Fin.snoc (α := fun _ => ℤ) a b j : ℤ) : ZMod N))) / (N : ℝ)) /
      (((S.card : ℝ) ^ (d + 1)) ^ 2) = _
    rw [hsum_m0]
    simp_rw [Fintype.sum_prod_type, hprod_eq]
    -- Reorder sums cleanly
    have hsum_reord : (∑ m0 : Fin d → S, ∑ s0 : S, ∑ m1 : Fin d → S, ∑ s1 : S,
        (∑ x : ZMod N, hfun m0 m1 (x - (((s0 : ℕ) : ℤ) * b : ℤ)) * hfun m0 m1 (x - (((s1 : ℕ) : ℤ) * b : ℤ))) / (N : ℝ)) =
      (∑ m0 : Fin d → S, ∑ m1 : Fin d → S, ∑ x : ZMod N,
        (∑ s0 : S, hfun m0 m1 (x - (((s0 : ℕ) : ℤ) * b : ℤ))) ^ 2) / (N : ℝ) := by
      simp_rw [← Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl; intro m0 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m1 _
      trans ∑ s0 : S, ∑ x : ZMod N, ∑ s1 : S,
          hfun m0 m1 (x - (((s0 : ℕ) : ℤ) * b : ℤ)) * hfun m0 m1 (x - (((s1 : ℕ) : ℤ) * b : ℤ))
      · apply Finset.sum_congr rfl; intro s0 _; exact Finset.sum_comm
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x _
        rw [sq, Finset.sum_mul_sum]
    rw [hsum_reord]
    simp_rw [div_pow, ← Finset.sum_div]
    rw [div_div, div_div]
    congr 1
    rw [pow_succ, pow_mul]
    ring
  have hnn : 0 ≤ localGowersPow N s (Fin.snoc a b) g := by
    rw [hSnoc]
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨?_, hnn⟩
  -- Rewrite localGowersPow a as average of (average_m hfun(x - m*b)) using translation invariance on ZMod N!
  have hBase : localGowersPow N s a g =
      (∑ m0 : Fin d → S, ∑ m1 : Fin d → S, ∑ x : ZMod N,
        (∑ ms : S, hfun m0 m1 (x - (((ms : ℕ) : ℤ) * b : ℤ))) / (S.card : ℝ)) /
      ((S.card : ℝ) ^ (2 * d) * (N : ℝ)) := by
    unfold localGowersPow
    dsimp only
    have hshift : ∀ (m0 m1 : Fin d → S) (ms : S),
        ∑ x : ZMod N, hfun m0 m1 (x - (((ms : ℕ) : ℤ) * b : ℤ)) = ∑ x : ZMod N, hfun m0 m1 x := by
      intro m0 m1 ms
      exact Fintype.sum_equiv (Equiv.subRight ((((ms : ℕ) : ℤ) * b : ℤ) : ZMod N)) _ _ (fun x => rfl)
    have hsum_ms : ∀ (m0 m1 : Fin d → S),
        ∑ x : ZMod N, (∑ ms : S, hfun m0 m1 (x - (((ms : ℕ) : ℤ) * b : ℤ))) / (S.card : ℝ) =
        ∑ x : ZMod N, hfun m0 m1 x := by
      intro m0 m1
      rw [← Finset.sum_div, Finset.sum_comm]
      simp_rw [hshift m0 m1, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        mul_div_cancel_left₀ _ (ne_of_gt hSpos)]
    simp_rw [hsum_ms]
    simp_rw [← Finset.sum_div, div_div]
    congr 1
    rw [← pow_mul, mul_comm d 2, mul_comm (N : ℝ)]
  rw [hBase, hSnoc]
  set T := (Fin d → S) × (Fin d → S) × ZMod N
  set F : T → ℝ := fun p => (∑ ms : S, hfun p.1 p.2.1 (p.2.2 - (((ms : ℕ) : ℤ) * b : ℤ))) / (S.card : ℝ)
  have hcardT : (Fintype.card T : ℝ) = (S.card : ℝ) ^ (2 * d) * (N : ℝ) := by
    dsimp [T]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ZMod.card, Nat.cast_mul, Nat.cast_pow]
    rw [← mul_assoc, ← pow_add, two_mul]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset T)) (f := F)
  have hsum1 : ∑ p : T, F p = ∑ m0 : Fin d → S, ∑ m1 : Fin d → S, ∑ x : ZMod N, F (m0, m1, x) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro m0 _
    exact Fintype.sum_prod_type _
  have hsum2 : ∑ p : T, (F p) ^ 2 = ∑ m0 : Fin d → S, ∑ m1 : Fin d → S, ∑ x : ZMod N, (F (m0, m1, x)) ^ 2 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro m0 _
    exact Fintype.sum_prod_type _
  rw [Finset.card_univ, hcardT, hsum1, hsum2] at hcs
  set SA := ∑ m0 : Fin d → S, ∑ m1 : Fin d → S, ∑ x : ZMod N, F (m0, m1, x)
  set SB := ∑ m0 : Fin d → S, ∑ m1 : Fin d → S, ∑ x : ZMod N, (F (m0, m1, x)) ^ 2
  set SC := (S.card : ℝ) ^ (2 * d) * (N : ℝ)
  have hSCpos : 0 < SC := by positivity
  change (SA / SC) ^ 2 ≤ SB / SC
  rw [div_pow, div_le_div_iff₀ (pow_pos hSCpos 2) hSCpos]
  nlinarith [hcs, hSCpos]

private lemma localGowersPow_mono_add (N : ℕ) [NeZero N] (s : ℕ) (hs : 1 ≤ s) {d₁ : ℕ} :
    ∀ (r : ℕ) (a : Fin (d₁ + r) → ℤ) (g : ZMod N → ℝ),
      (if r = 0 then localGowersPow N s (fun j => a (Fin.castAdd r j)) g ≤ localGowersPow N s a g
       else |localGowersPow N s (fun j => a (Fin.castAdd r j)) g| ^ (2 ^ r) ≤ localGowersPow N s a g ∧
            0 ≤ localGowersPow N s a g) := by
  intro r
  induction r with
  | zero =>
    intro a g
    simp
  | succ r ih =>
    intro a g
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hsnoc_eq : a = Fin.snoc (Fin.init a) (a (Fin.last (d₁ + r))) := (Fin.snoc_init_self a).symm
    obtain ⟨hstep, hnn⟩ := localGowersPow_sq_le_snoc N s hs (Fin.init a) (a (Fin.last (d₁ + r))) g
    rw [← hsnoc_eq] at hstep hnn
    refine ⟨?_, hnn⟩
    have hih := ih (Fin.init a) g
    have hcast : (fun j : Fin d₁ => Fin.init a (Fin.castAdd r j)) =
        (fun j : Fin d₁ => a (Fin.castAdd (r + 1) j)) := by
      funext j; simp [Fin.init, Fin.castAdd]
    rw [hcast] at hih
    by_cases hr : r = 0
    · subst hr
      simp only [zero_add, pow_one, sq_abs]
      have hsub : (fun j : Fin d₁ => a (Fin.castAdd 1 j)) = Fin.init a := by
        funext j; congr 1
      rw [hsub]
      exact hstep
    · simp only [hr, ↓reduceIte] at hih
      rw [pow_succ, pow_mul]
      calc (|localGowersPow N s (fun j => a (Fin.castAdd (r + 1) j)) g| ^ (2 ^ r)) ^ 2
          ≤ (localGowersPow N s (Fin.init a) g) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hih.1 2
        _ ≤ localGowersPow N s a g := hstep

private lemma finAvg_pow_two_pow_le {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    ∀ (r : ℕ),
      (if r = 0 then finAvg s f ≤ finAvg s (fun x => f x ^ (2 ^ 0))
       else |finAvg s f| ^ (2 ^ r) ≤ finAvg s (fun x => f x ^ (2 ^ r)) ∧
            0 ≤ finAvg s (fun x => f x ^ (2 ^ r))) := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hsc : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    have hnn : 0 ≤ finAvg s (fun x => f x ^ (2 ^ (r + 1))) := by
      unfold finAvg
      apply div_nonneg _ (by positivity)
      apply Finset.sum_nonneg; intro x _
      rw [pow_succ, pow_mul]; exact sq_nonneg _
    refine ⟨?_, hnn⟩
    have hcs_gen : ∀ h : α → ℝ, (finAvg s h) ^ 2 ≤ finAvg s (fun x => (h x) ^ 2) := by
      intro h
      unfold finAvg
      rw [div_pow, div_le_div_iff₀ (pow_pos hsc 2) hsc]
      have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := h)
      nlinarith [hcs, hsc]
    by_cases hr : r = 0
    · subst hr
      simp only [zero_add, pow_one, sq_abs]
      exact hcs_gen f
    · simp only [hr, ↓reduceIte] at ih
      rw [pow_succ, pow_mul]
      calc (|finAvg s f| ^ (2 ^ r)) ^ 2
          ≤ (finAvg s (fun x => f x ^ (2 ^ r))) ^ 2 := pow_le_pow_left₀ (by positivity) ih.1 2
        _ ≤ finAvg s (fun x => (f x ^ (2 ^ r)) ^ 2) := hcs_gen _
        _ = finAvg s (fun x => f x ^ (2 ^ r * 2)) := by
            congr 1; funext x; rw [← pow_mul]

private lemma localGowersPow_nonneg_of_pos (N : ℕ) [NeZero N] (s : ℕ) (hs : 1 ≤ s) {d : ℕ}
    (hd : 1 ≤ d) (a : Fin d → ℤ) (g : ZMod N → ℝ) :
    0 ≤ localGowersPow N s a g := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  have := (localGowersPow_sq_le_snoc N s hs (Fin.init a) (a (Fin.last d')) g).2
  rwa [Fin.snoc_init_self] at this

theorem prove_claim_6 : claim_6 := by
  intro k hk N _ H M W hH hM t d Qs g i
  dsimp only
  set s := Nat.floor (Real.sqrt M)
  have hs : 1 ≤ s := Nat.le_floor (by push_cast; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM)
  set d_tot := ∑ j : Fin k, d j
  set t_tot := ∑ j : Fin k, t j
  have hd_le : d i ≤ d_tot := Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
  set r := d_tot - d i
  have hdtot_eq : d i + r = d_tot := Nat.add_sub_of_le hd_le
  let emb : Fin (d i) ↪ Fin d_tot :=
    ⟨fun u => finSigmaFinEquiv ⟨i, u⟩, fun u₁ u₂ h => by
      have h1 := finSigmaFinEquiv.injective h
      exact eq_of_heq (Sigma.mk.inj h1).2⟩
  let S_img : Finset (Fin d_tot) := Finset.univ.map emb
  have hS_card : S_img.card = d i := by simp [S_img]
  have hSc_card : S_imgᶜ.card = r := by
    rw [Finset.card_compl, Fintype.card_fin, hS_card]
  let e_compl : Fin r ≃ {x : Fin d_tot // x ∉ S_img} :=
    ((Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS_card])).symm)
  let e_fin : Fin (d i + r) ≃ Fin d_tot :=
    { toFun := fun x => Fin.addCases (fun u => emb u) (fun v => (e_compl v).1) x
      invFun := fun y =>
        if hy : y ∈ S_img then
          Fin.castAdd r (Classical.choose (Finset.mem_map.mp hy))
        else
          Fin.natAdd (d i) (e_compl.symm ⟨y, hy⟩)
      left_inv := fun x => by
        refine Fin.addCases ?_ ?_ x
        · intro u
          have hmem : emb u ∈ S_img := Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩
          simp only [Fin.addCases_left, hmem, ↓reduceDIte]
          congr 1
          have hspec := (Classical.choose_spec (Finset.mem_map.mp hmem)).2
          exact emb.injective hspec
        · intro v
          have hnot : (e_compl v).1 ∉ S_img := (e_compl v).2
          simp only [Fin.addCases_right, hnot, ↓reduceDIte]
          simp
      right_inv := fun y => by
        by_cases hy : y ∈ S_img
        · simp only [hy, ↓reduceDIte, Fin.addCases_left]
          exact (Classical.choose_spec (Finset.mem_map.mp hy)).2
        · simp only [hy, ↓reduceDIte, Fin.addCases_right]
          simp }
  -- Now compare avgLocalGowersPow for Qs i vs concatPolys t d Qs!
  set SH := Finset.Icc 1 H
  have hSH_card : SH.card = H := by simp [SH]
  have hSH_pos : (0 : ℝ) < (SH.card : ℝ) := by rw [hSH_card]; exact Nat.cast_pos.mpr (by omega)
  have hSH_ne : (Finset.univ : Finset (Fin (t i) → SH)).Nonempty :=
    ⟨fun _ => ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hH⟩⟩, Finset.mem_univ _⟩
  -- Pointwise inequality for any h : Fin t_tot → SH
  let proj_h : (Fin t_tot → SH) → (Fin (t i) → SH) :=
    fun h u => h (finSigmaFinEquiv ⟨i, u⟩)
  have hEval_eq : ∀ (h : Fin t_tot → SH) (u : Fin (d i)),
      evalPolyHW (concatPolys t d Qs (e_fin (Fin.castAdd r u))) (fun j => ((h j : ℕ) : ℤ)) W =
      evalPolyHW (Qs i u) (fun j => ((proj_h h j : ℕ) : ℤ)) W := by
    intro h u
    have hidx : e_fin (Fin.castAdd r u) = finSigmaFinEquiv ⟨i, u⟩ := by
      simp [e_fin]; rfl
    rw [hidx]
    unfold evalPolyHW concatPolys
    have hpair : finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, u⟩) = ⟨i, u⟩ :=
      finSigmaFinEquiv.symm_apply_apply ⟨i, u⟩
    generalize hq : finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, u⟩) = q
    have hqe : q = ⟨i, u⟩ := hq.symm.trans hpair
    subst hqe
    dsimp only
    rw [MvPolynomial.eval_rename]
    have harg : ((Fin.lastCases W fun j => ((h j : ℕ) : ℤ)) ∘
        Fin.lastCases (Fin.last t_tot) fun u => Fin.castSucc (finSigmaFinEquiv ⟨i, u⟩)) =
        Fin.lastCases W (fun j => ((proj_h h j : ℕ) : ℤ)) := by
      funext v
      refine Fin.lastCases ?_ ?_ v
      · simp
      · intro j; simp [proj_h]
    rw [harg]
  -- Pointwise comparison between localGowersPow of Qs i at (proj_h h) and concatPolys at h
  have hpt : ∀ (h : Fin t_tot → SH),
      let a_sub := fun u : Fin (d i) => evalPolyHW (Qs i u) (fun j => ((proj_h h j : ℕ) : ℤ)) W
      let a_full := fun idx : Fin d_tot => evalPolyHW (concatPolys t d Qs idx) (fun j => ((h j : ℕ) : ℤ)) W
      if r = 0 then localGowersPow N s a_sub g ≤ localGowersPow N s a_full g
      else |localGowersPow N s a_sub g| ^ (2 ^ r) ≤ localGowersPow N s a_full g ∧
           0 ≤ localGowersPow N s a_full g := by
    intro h
    dsimp only
    let e_perm : Fin d_tot ≃ Fin d_tot := (finCongr hdtot_eq).symm.trans e_fin
    have hperm := localGowersPow_perm N s e_perm
      (fun idx => evalPolyHW (concatPolys t d Qs idx) (fun j => ((h j : ℕ) : ℤ)) W) g
    have hmono := localGowersPow_mono_add N s hs r
      (fun idx => evalPolyHW (concatPolys t d Qs (e_fin idx)) (fun j => ((h j : ℕ) : ℤ)) W) g
    have hcast_eq : localGowersPow N s
        (fun idx : Fin (d i + r) => evalPolyHW (concatPolys t d Qs (e_fin idx)) (fun j => ((h j : ℕ) : ℤ)) W) g =
        localGowersPow N s
        (fun idx : Fin d_tot => evalPolyHW (concatPolys t d Qs idx) (fun j => ((h j : ℕ) : ℤ)) W) g := by
      rw [← hperm]
      unfold localGowersPow
      dsimp only
      let eM : (Fin (d i + r) → Finset.Icc 1 s) ≃ (Fin d_tot → Finset.Icc 1 s) :=
        Equiv.arrowCongr (finCongr hdtot_eq) (Equiv.refl _)
      let eB : (Fin (d i + r) → Bool) ≃ (Fin d_tot → Bool) :=
        Equiv.arrowCongr (finCongr hdtot_eq) (Equiv.refl _)
      have hnum : (∑ m0 : Fin (d i + r) → Finset.Icc 1 s, ∑ m1 : Fin (d i + r) → Finset.Icc 1 s,
          (∑ x : ZMod N, ∏ ω : Fin (d i + r) → Bool,
            g (x - ((∑ j : Fin (d i + r), ((if ω j then (m1 j : ℕ) else (m0 j : ℕ)) : ℤ) *
              evalPolyHW (concatPolys t d Qs (e_fin j)) (fun j => ((h j : ℕ) : ℤ)) W : ℤ) : ZMod N))) / (N : ℝ)) =
        (∑ m0 : Fin d_tot → Finset.Icc 1 s, ∑ m1 : Fin d_tot → Finset.Icc 1 s,
          (∑ x : ZMod N, ∏ ω : Fin d_tot → Bool,
            g (x - ((∑ j : Fin d_tot, ((if ω j then (m1 j : ℕ) else (m0 j : ℕ)) : ℤ) *
              evalPolyHW (concatPolys t d Qs (e_perm j)) (fun j => ((h j : ℕ) : ℤ)) W : ℤ) : ZMod N))) / (N : ℝ)) := by
        apply Fintype.sum_equiv eM
        intro m0
        apply Fintype.sum_equiv eM
        intro m1
        congr 1
        apply Finset.sum_congr rfl; intro x _
        apply Fintype.prod_equiv eB
        intro ω
        congr 2; congr 1
        apply Fintype.sum_equiv (finCongr hdtot_eq)
        intro j
        simp [eB, eM, e_perm]
      rw [hnum]; congr 1; rw [hdtot_eq]
    have hsub_eq : (fun u : Fin (d i) => evalPolyHW (concatPolys t d Qs (e_fin (Fin.castAdd r u)))
        (fun j => ((h j : ℕ) : ℤ)) W) =
        (fun u : Fin (d i) => evalPolyHW (Qs i u) (fun j => ((proj_h h j : ℕ) : ℤ)) W) :=
      funext (hEval_eq h)
    rw [hcast_eq, hsub_eq] at hmono
    exact hmono
  -- Relate average over Fin t_tot → SH of a function depending only on proj_h h to average over Fin (t i) → SH
  have havg_proj : ∀ (F : (Fin (t i) → SH) → ℝ),
      (∑ h : Fin t_tot → SH, F (proj_h h)) / ((SH.card : ℝ) ^ t_tot) =
      (∑ h : Fin (t i) → SH, F h) / ((SH.card : ℝ) ^ (t i)) := by
    intro F
    let emb_t : Fin (t i) ↪ Fin t_tot :=
      ⟨fun u => finSigmaFinEquiv ⟨i, u⟩, fun u₁ u₂ h =>
        eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective h)).2⟩
    let S_t : Finset (Fin t_tot) := Finset.univ.map emb_t
    have hSt_card : S_t.card = t i := by simp [S_t]
    have hStc_card : S_tᶜ.card = t_tot - t i := by
      rw [Finset.card_compl, Fintype.card_fin, hSt_card]
    let e_split : (Fin t_tot → SH) ≃ (Fin (t i) → SH) × ({x : Fin t_tot // x ∉ S_t} → SH) :=
      { toFun := fun h => (proj_h h, fun x => h x.1)
        invFun := fun p idx =>
          if hmem : idx ∈ S_t then
            p.1 (Classical.choose (Finset.mem_map.mp hmem))
          else
            p.2 ⟨idx, hmem⟩
        left_inv := fun h => by
          funext idx
          by_cases hmem : idx ∈ S_t
          · simp only [hmem, ↓reduceDIte, proj_h]
            have hsp : finSigmaFinEquiv ⟨i, Classical.choose (Finset.mem_map.mp hmem)⟩ = idx :=
              (Classical.choose_spec (Finset.mem_map.mp hmem)).2
            rw [hsp]
          · simp [hmem]
        right_inv := fun p => by
          apply Prod.ext
          · funext u
            have hmem : emb_t u ∈ S_t := Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩
            simp only [proj_h]
            change (if hmem' : emb_t u ∈ S_t then p.1 (Classical.choose (Finset.mem_map.mp hmem')) else _) = p.1 u
            rw [dite_cond_eq_true (eq_true hmem)]
            exact congrArg p.1 (emb_t.injective (Classical.choose_spec (Finset.mem_map.mp hmem)).2)
          · funext x; simp [x.2] }
    have hsum_split : ∑ h : Fin t_tot → SH, F (proj_h h) =
        ∑ p : (Fin (t i) → SH) × ({x : Fin t_tot // x ∉ S_t} → SH), F p.1 :=
      Fintype.sum_equiv e_split (fun h => F (proj_h h)) (fun p => F p.1) (fun _ => rfl)
    rw [hsum_split, Fintype.sum_prod_type]
    have hconst_sum : ∑ x : Fin (t i) → SH, ∑ _y : {x : Fin t_tot // x ∉ S_t} → SH, F x =
        (∑ x : Fin (t i) → SH, F x) * ((SH.card : ℝ) ^ (t_tot - t i)) := by
      have hcard_c : Fintype.card {x : Fin t_tot // x ∉ S_t} = t_tot - t i := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hSt_card]
      have hcard_fn : (Fintype.card ({x : Fin t_tot // x ∉ S_t} → SH) : ℝ) = (SH.card : ℝ) ^ (t_tot - t i) := by
        rw [Fintype.card_fun, Fintype.card_coe, hcard_c, Nat.cast_pow]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_fn]
      rw [← Finset.mul_sum, mul_comm]
    rw [hconst_sum]
    have ht_le : t i ≤ t_tot := Finset.single_le_sum (fun j _ => Nat.zero_le (t j)) (Finset.mem_univ i)
    have hpow : (SH.card : ℝ) ^ t_tot = (SH.card : ℝ) ^ (t i) * (SH.card : ℝ) ^ (t_tot - t i) := by
      rw [← pow_add, Nat.add_sub_of_le ht_le]
    rw [hpow, mul_div_mul_right _ _ (by positivity)]
  -- Conclude!
  unfold avgLocalGowersNorm avgLocalGowersPow
  dsimp only
  change ((∑ h : Fin (t i) → SH,
      localGowersPow N s (fun j => evalPolyHW (Qs i j) (fun r => ((h r : ℕ) : ℤ)) W) g) / ((SH.card : ℝ) ^ (t i))) ^
      ((1 : ℝ) / (2 : ℝ) ^ d i) ≤
    ((∑ h : Fin t_tot → SH,
      localGowersPow N s (fun j => evalPolyHW (concatPolys t d Qs j) (fun r => ((h r : ℕ) : ℤ)) W) g) / ((SH.card : ℝ) ^ t_tot)) ^
      ((1 : ℝ) / (2 : ℝ) ^ d_tot)
  by_cases hr : r = 0
  · have hdeq : d i = d_tot := by omega
    rw [← hdeq]
    have hpow_le : (∑ h : Fin (t i) → SH,
        localGowersPow N s (fun j => evalPolyHW (Qs i j) (fun r => ((h r : ℕ) : ℤ)) W) g) / ((SH.card : ℝ) ^ (t i)) ≤
        (∑ h : Fin t_tot → SH,
        localGowersPow N s (fun j => evalPolyHW (concatPolys t d Qs j) (fun r => ((h r : ℕ) : ℤ)) W) g) / ((SH.card : ℝ) ^ t_tot) := by
      rw [← havg_proj]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum; intro h _
      have := hpt h
      simp only [hr, ↓reduceIte] at this
      exact this
    by_cases hdi : d i = 0
    · have hexp1 : (1 : ℝ) / (2 : ℝ) ^ d i = 1 := by rw [hdi]; norm_num
      rw [hexp1, Real.rpow_one, Real.rpow_one]
      exact hpow_le
    · have hnn1 : 0 ≤ (∑ h : Fin (t i) → SH,
          localGowersPow N s (fun j => evalPolyHW (Qs i j) (fun r => ((h r : ℕ) : ℤ)) W) g) / ((SH.card : ℝ) ^ (t i)) := by
        apply div_nonneg _ (by positivity)
        exact Finset.sum_nonneg fun h _ => localGowersPow_nonneg_of_pos N s hs (by omega) _ g
      exact Real.rpow_le_rpow hnn1 hpow_le (by positivity)
  · -- r ≥ 1!
    have hJ := finAvg_pow_two_pow_le (Finset.univ : Finset (Fin (t i) → SH)) hSH_ne
      (fun h => localGowersPow N s (fun j => evalPolyHW (Qs i j) (fun r => ((h r : ℕ) : ℤ)) W) g) r
    simp only [hr, ↓reduceIte] at hJ
    have hcard_hi : ((Finset.univ : Finset (Fin (t i) → SH)).card : ℝ) = (SH.card : ℝ) ^ (t i) := by
      simp [Fintype.card_fun, Fintype.card_coe]
    have hL_le : |(∑ h : Fin (t i) → SH,
        localGowersPow N s (fun j => evalPolyHW (Qs i j) (fun r => ((h r : ℕ) : ℤ)) W) g) / ((SH.card : ℝ) ^ (t i))| ^ (2 ^ r) ≤
        (∑ h : Fin t_tot → SH,
        localGowersPow N s (fun j => evalPolyHW (concatPolys t d Qs j) (fun r => ((h r : ℕ) : ℤ)) W) g) / ((SH.card : ℝ) ^ t_tot) := by
      have h1 : |(∑ h : Fin (t i) → SH,
          localGowersPow N s (fun j => evalPolyHW (Qs i j) (fun r => ((h r : ℕ) : ℤ)) W) g) / ((SH.card : ℝ) ^ (t i))| ^ (2 ^ r) ≤
          (∑ h : Fin (t i) → SH,
          (localGowersPow N s (fun j => evalPolyHW (Qs i j) (fun r => ((h r : ℕ) : ℤ)) W) g) ^ (2 ^ r)) / ((SH.card : ℝ) ^ (t i)) := by
        simpa [finAvg, hcard_hi] using hJ.1
      refine h1.trans ?_
      rw [← havg_proj]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum; intro h _
      have hp := hpt h
      simp only [hr, ↓reduceIte] at hp
      have heven : Even (2 ^ r) := Even.pow_of_ne_zero even_two hr
      rw [← Even.pow_abs heven]
      exact hp.1
    have hR_nn : 0 ≤ (∑ h : Fin t_tot → SH,
        localGowersPow N s (fun j => evalPolyHW (concatPolys t d Qs j) (fun r => ((h r : ℕ) : ℤ)) W) g) / ((SH.card : ℝ) ^ t_tot) := by
      apply div_nonneg _ (by positivity)
      exact Finset.sum_nonneg fun h _ => by
        have hp := hpt h; simp only [hr, ↓reduceIte] at hp; exact hp.2
    have hroot := Real.rpow_le_rpow (by positivity) hL_le (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ d_tot)
    rw [← Real.rpow_natCast |(∑ h : Fin (t i) → SH,
        localGowersPow N s (fun j => evalPolyHW (Qs i j) (fun r => ((h r : ℕ) : ℤ)) W) g) / ((SH.card : ℝ) ^ (t i))| (2 ^ r),
      ← Real.rpow_mul (abs_nonneg _)] at hroot
    have hexp : ((2 ^ r : ℕ) : ℝ) * (1 / (2 : ℝ) ^ d_tot) = 1 / (2 : ℝ) ^ (d i) := by
      push_cast; rw [← hdtot_eq, pow_add]; field_simp
    rw [hexp] at hroot
    by_cases hdi : d i = 0
    · have hexp1 : (1 : ℝ) / (2 : ℝ) ^ d i = 1 := by rw [hdi]; norm_num
      rw [hexp1, Real.rpow_one] at hroot ⊢
      exact (le_abs_self _).trans hroot
    · have hL_nn : 0 ≤ (∑ h : Fin (t i) → SH,
          localGowersPow N s (fun j => evalPolyHW (Qs i j) (fun r => ((h r : ℕ) : ℤ)) W) g) / ((SH.card : ℝ) ^ (t i)) := by
        apply div_nonneg _ (by positivity)
        exact Finset.sum_nonneg fun h _ => localGowersPow_nonneg_of_pos N s hs (by omega) _ g
      rwa [abs_of_nonneg hL_nn] at hroot

-- Proof of claim_18 (Lemma E.1)
private lemma sum_log_div_prime_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Nat.primesBelow (n + 1), Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (n : ℝ) + Real.log 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 1: ∑_{p ≤ n} ⌊n/p⌋ log p ≤ log (n!)
  have h1 : ∑ p ∈ Nat.primesBelow (n + 1), ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) ≤ Real.log ((Nat.factorial n : ℕ) : ℝ) := by
    have hfac_eq : Nat.factorial n = ∏ p ∈ (Nat.factorial n).primeFactors, p ^ ((Nat.factorial n).factorization p) := by
      have h := (Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)).symm
      simpa [Finsupp.prod, Nat.support_factorization] using h
    have hlog_fac : Real.log ((Nat.factorial n : ℕ) : ℝ) =
        ∑ p ∈ (Nat.factorial n).primeFactors, ((Nat.factorial n).factorization p : ℝ) * Real.log (p : ℝ) := by
      conv_lhs => rw [hfac_eq]
      push_cast
      rw [Real.log_prod (fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero))]
      apply Finset.sum_congr rfl; intro p _; rw [Real.log_pow]
    rw [hlog_fac]
    have hsub : Nat.primesBelow (n + 1) ⊆ (Nat.factorial n).primeFactors := by
      intro p hp
      rw [Nat.mem_primesBelow] at hp
      rw [Nat.mem_primeFactors]
      exact ⟨hp.2, hp.2.dvd_factorial.mpr (by omega), Nat.factorial_ne_zero n⟩
    calc ∑ p ∈ Nat.primesBelow (n + 1), ((n / p : ℕ) : ℝ) * Real.log (p : ℝ)
        ≤ ∑ p ∈ Nat.primesBelow (n + 1), ((Nat.factorial n).factorization p : ℝ) * Real.log (p : ℝ) := by
          apply Finset.sum_le_sum; intro p hp
          rw [Nat.mem_primesBelow] at hp
          have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_le)
          apply mul_le_mul_of_nonneg_right _ hlogp
          have hleg := Nat.factorization_factorial hp.2 (n := n) (b := Nat.log p n + 1) (Nat.lt_succ_self _)
          have hge : n / p ≤ (Nat.factorial n).factorization p := by
            rw [hleg]
            have h1in : 1 ∈ Finset.Ico 1 (Nat.log p n + 1) := by
              rw [Finset.mem_Ico]
              have hlog_ge : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.2.one_lt (by simpa using Nat.lt_succ_iff.mp hp.1)
              omega
            simpa using Finset.single_le_sum (fun i _ => Nat.zero_le (n / p ^ i)) h1in
          exact_mod_cast hge
      _ ≤ ∑ p ∈ (Nat.factorial n).primeFactors, ((Nat.factorial n).factorization p : ℝ) * Real.log (p : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro p hp _
          exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
  have h2 : Real.log ((Nat.factorial n : ℕ) : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    have hfn : ((Nat.factorial n : ℕ) : ℝ) ≤ ((n ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_le_pow n
    calc Real.log ((Nat.factorial n : ℕ) : ℝ) ≤ Real.log ((n ^ n : ℕ) : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos n)) hfn
      _ = (n : ℝ) * Real.log (n : ℝ) := by push_cast; rw [Real.log_pow]
  -- Step 3: n/p - 1 ≤ ⌊n/p⌋
  have h3 : (n : ℝ) * (∑ p ∈ Nat.primesBelow (n + 1), Real.log (p : ℝ) / (p : ℝ)) -
      ∑ p ∈ Nat.primesBelow (n + 1), Real.log (p : ℝ) ≤
      ∑ p ∈ Nat.primesBelow (n + 1), ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum; intro p hp
    rw [Nat.mem_primesBelow] at hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.2.pos
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_le)
    have hdiv : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hrem : n < (n / p) * p + p := by
        have hdm := Nat.div_add_mod n p
        have hml := Nat.mod_lt n hp.2.pos
        rw [mul_comm] at hdm
        omega
      have hremR : (n : ℝ) < ((n / p : ℕ) : ℝ) * (p : ℝ) + (p : ℝ) := by exact_mod_cast hrem
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]; linarith
    calc (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ)
        = ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
      _ ≤ ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right hdiv hlogp
  -- Step 4: Chebyshev bound ∑_{p ≤ n} log p ≤ log 4 * n
  have h4 : ∑ p ∈ Nat.primesBelow (n + 1), Real.log (p : ℝ) ≤ Real.log 4 * (n : ℝ) := by
    have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
    have hteq : Chebyshev.theta (n : ℝ) = ∑ p ∈ Nat.primesBelow (n + 1), Real.log (p : ℝ) := by
      rw [Chebyshev.theta_eq_sum_primesLE_log]
      rfl
    linarith
  have h5 : (n : ℝ) * (∑ p ∈ Nat.primesBelow (n + 1), Real.log (p : ℝ) / (p : ℝ)) ≤
      (n : ℝ) * (Real.log (n : ℝ) + Real.log 4) := by linarith
  exact le_of_mul_le_mul_left h5 hn_pos

private lemma sum_inv_prime_le (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ Nat.primesBelow (n + 1), (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log (n : ℝ)) + 4 := by
  set A : ℕ → ℝ := fun k => ∑ p ∈ Nat.primesBelow (k + 1), Real.log (p : ℝ) / (p : ℝ)
  have hA_step : ∀ k : ℕ, 2 ≤ k →
      A k - A (k - 1) = if Nat.Prime k then Real.log (k : ℝ) / (k : ℝ) else 0 := by
    intro k hk
    dsimp [A]
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1]
    have hset : Nat.primesBelow (k + 1) =
        if Nat.Prime k then insert k (Nat.primesBelow k) else Nat.primesBelow k := by
      ext p
      split_ifs with hpk
      · simp only [Finset.mem_insert, Nat.mem_primesBelow]
        constructor
        · rintro ⟨hlt, hp⟩; by_cases hpe : p = k
          · left; exact hpe
          · right; exact ⟨by omega, hp⟩
        · rintro (rfl | ⟨hlt, hp⟩)
          · exact ⟨Nat.lt_succ_self p, hpk⟩
          · exact ⟨by omega, hp⟩
      · simp only [Nat.mem_primesBelow]
        constructor
        · rintro ⟨hlt, hp⟩; refine ⟨?_, hp⟩; by_contra hge; exact hpk ((by omega : p = k) ▸ hp)
        · rintro ⟨hlt, hp⟩; exact ⟨by omega, hp⟩
    rw [hset]
    split_ifs with hpk
    · rw [Finset.sum_insert (fun hm => by simp [Nat.mem_primesBelow] at hm)]; ring
    · ring
  -- Rewrite ∑_{p ≤ n} 1/p via summation by parts over k ∈ Icc 2 n
  have hLHS : ∑ p ∈ Nat.primesBelow (n + 1), (1 : ℝ) / (p : ℝ) =
      ∑ k ∈ Finset.Icc 2 n, (A k - A (k - 1)) / Real.log (k : ℝ) := by
    have hsub_eq : ∑ p ∈ Nat.primesBelow (n + 1), (1 : ℝ) / (p : ℝ) =
        ∑ k ∈ Finset.Icc 2 n, if Nat.Prime k then (1 : ℝ) / (k : ℝ) else 0 := by
      rw [← Finset.sum_filter]
      congr 1; ext p; simp only [Nat.mem_primesBelow, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.two_le, by omega⟩, hp⟩
      · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨by omega, hp⟩
    rw [hsub_eq]
    apply Finset.sum_congr rfl; intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [hA_step k hk2]
    split_ifs with hpk
    · have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      field_simp [ne_of_gt hlog_pos]
    · simp
  -- Abel summation identity: ∑_{k=2}^n (A k - A (k-1)) / log k = A n / log n + ∑_{k=2}^{n-1} A k (1/log k - 1/log(k+1))
  have hAbel : ∀ m : ℕ, 2 ≤ m →
      ∑ k ∈ Finset.Icc 2 m, (A k - A (k - 1)) / Real.log (k : ℝ) =
      A m / Real.log (m : ℝ) +
      ∑ k ∈ Finset.Ico 2 m, A k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have hA1 : A 1 = 0 := by
        dsimp [A]
        have : Nat.primesBelow 2 = ∅ := by
          ext p; simp only [Nat.mem_primesBelow, Finset.notMem_empty, iff_false, not_and]
          intro hlt hp; have := hp.two_le; omega
        rw [this, Finset.sum_empty]
      simp [hA1]
    | succ m hm ih =>
      have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIco : Finset.Ico 2 (m + 1) = insert m (Finset.Ico 2 m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, hIco, Finset.sum_insert (by simp)]
      have hm1 : m + 1 - 1 = m := by omega
      rw [hm1]
      ring
  rw [hLHS, hAbel n hn]
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hAn : A n / Real.log (n : ℝ) ≤ (Real.log (n : ℝ) + Real.log 4) / Real.log (n : ℝ) :=
    div_le_div_of_nonneg_right (sum_log_div_prime_le n (by omega)) (le_of_lt hlogn_pos)
  have hsum_le : ∑ k ∈ Finset.Ico 2 n, A k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
      ∑ k ∈ Finset.Ico 2 n, (Real.log (k : ℝ) + Real.log 4) *
        (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    apply Finset.sum_le_sum; intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
    have hlk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hlk1 : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)
    have hdiff_nn : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le hlk hlk1
    exact mul_le_mul_of_nonneg_right (sum_log_div_prime_le k (by omega)) hdiff_nn
  -- Split into log k part and log 4 part, telescope both!
  have htele1 : ∑ k ∈ Finset.Ico 2 n, Real.log (k : ℝ) *
        (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log (n : ℝ)) - Real.log (Real.log (2 : ℝ)) := by
    have hterm : ∀ k ∈ Finset.Ico 2 n,
        Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
        Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      have hlk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      have hlk1 : 0 < Real.log ((k + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
      have hEq : Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
          1 - (Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ))⁻¹ := by
        rw [inv_div]; field_simp [ne_of_gt hlk, ne_of_gt hlk1]
      rw [hEq, ← Real.log_div (ne_of_gt hlk1) (ne_of_gt hlk)]
      exact Real.one_sub_inv_le_log_of_pos (div_pos hlk1 hlk)
    calc ∑ k ∈ Finset.Ico 2 n, Real.log (k : ℝ) *
            (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))
        ≤ ∑ k ∈ Finset.Ico 2 n, (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = Real.log (Real.log (n : ℝ)) - Real.log (Real.log (2 : ℝ)) := by
          exact Finset.sum_Ico_sub (f := fun k : ℕ => Real.log (Real.log (k : ℝ))) hn
  have htele2 : ∑ k ∈ Finset.Ico 2 n, Real.log 4 *
        (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
      Real.log 4 * (1 / Real.log (2 : ℝ) - 1 / Real.log (n : ℝ)) := by
    rw [← Finset.mul_sum]
    congr 1
    have h := Finset.sum_Ico_sub (f := fun k : ℕ => -(1 / Real.log (k : ℝ))) hn
    simp only [sub_neg_eq_add] at h
    calc ∑ k ∈ Finset.Ico 2 n, (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))
        = ∑ k ∈ Finset.Ico 2 n, (-(1 / Real.log ((k + 1 : ℕ) : ℝ)) + 1 / Real.log (k : ℝ)) := by
          apply Finset.sum_congr rfl; intro k _; ring
      _ = -(1 / Real.log (n : ℝ)) + 1 / Real.log (2 : ℝ) := h
      _ = 1 / Real.log (2 : ℝ) - 1 / Real.log (n : ℝ) := by ring
  have hsplit : ∑ k ∈ Finset.Ico 2 n, (Real.log (k : ℝ) + Real.log 4) *
        (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
      (∑ k ∈ Finset.Ico 2 n, Real.log (k : ℝ) *
        (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) +
      (∑ k ∈ Finset.Ico 2 n, Real.log 4 *
        (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  have hlog4_div : Real.log 4 / Real.log 2 = 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
    push_cast; field_simp [hlog2_ne]
  have hloglog2 : -1 ≤ Real.log (Real.log (2 : ℝ)) := by
    -- log 2 ≥ 1/2 > e^(-1), since e^(-1) < 1/2 < 0.693
    have hlog2_gt : Real.exp (-1) ≤ Real.log 2 := by
      have he : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by positivity)]
        have := Real.add_one_le_exp (1 : ℝ)
        linarith [Real.exp_one_gt_d9]
      have hl : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      linarith
    calc (-1 : ℝ) = Real.log (Real.exp (-1)) := (Real.log_exp (-1)).symm
      _ ≤ Real.log (Real.log 2) := Real.log_le_log (Real.exp_pos (-1)) hlog2_gt
  have hsimp : (Real.log (n : ℝ) + Real.log 4) / Real.log (n : ℝ) +
      Real.log 4 * (1 / Real.log (2 : ℝ) - 1 / Real.log (n : ℝ)) = 3 := by
    have h1 : (Real.log (n : ℝ) + Real.log 4) / Real.log (n : ℝ) = 1 + Real.log 4 / Real.log (n : ℝ) := by
      rw [add_div, div_self (ne_of_gt hlogn_pos)]
    rw [h1]
    have h2 : Real.log 4 * (1 / Real.log (2 : ℝ) - 1 / Real.log (n : ℝ)) =
        Real.log 4 / Real.log 2 - Real.log 4 / Real.log (n : ℝ) := by ring
    rw [h2, hlog4_div]; ring
  linarith [hAn, hsum_le, hsplit, htele1, htele2, hsimp, hloglog2]

private lemma exp_sub_one_le_max_sum (K : ℝ) (hK : 0 ≤ K) (s : Finset ℕ) :
    Real.exp (K * ∑ p ∈ s, (1 : ℝ) / (p : ℝ)) - 1 ≤
      ∑ p ∈ s, (K / (p : ℝ)) * Real.exp (K * ∑ q ∈ s.filter (· ≤ p), (1 : ℝ) / (q : ℝ)) := by
  induction hs : s.card generalizing s with
  | zero =>
    rw [Finset.card_eq_zero.mp hs]; simp
  | succ m ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    set p₀ := s.max' hne
    have hp₀_mem : p₀ ∈ s := Finset.max'_mem s hne
    set s' := s.erase p₀
    have hs'_card : s'.card = m := by rw [Finset.card_erase_of_mem hp₀_mem, hs]; omega
    have hih := ih s' hs'_card
    have hsum_split : ∑ p ∈ s, (1 : ℝ) / (p : ℝ) = (∑ p ∈ s', (1 : ℝ) / (p : ℝ)) + 1 / (p₀ : ℝ) := by
      rw [← Finset.sum_erase_add _ _ hp₀_mem]
    set A := K * ∑ p ∈ s', (1 : ℝ) / (p : ℝ)
    set a := K / (p₀ : ℝ)
    have ha_nn : 0 ≤ a := by positivity
    have hstep : Real.exp (A + a) - Real.exp A ≤ a * Real.exp (A + a) := by
      have h1 := Real.add_one_le_exp (-a)
      have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (A + a)))
      have hexp : Real.exp (-a) * Real.exp (A + a) = Real.exp A := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp] at hmul
      linarith
    have hfilt_p₀ : s.filter (· ≤ p₀) = s := by
      ext q; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hq; exact Finset.le_max' s q hq
    have hfilt_lt : ∀ p ∈ s', s'.filter (· ≤ p) = s.filter (· ≤ p) := by
      intro p hp
      have hp_lt : p < p₀ := lt_of_le_of_ne (Finset.le_max' s p (Finset.mem_of_mem_erase hp))
        (Finset.ne_of_mem_erase hp)
      ext q; simp only [Finset.mem_filter, s', Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hqs⟩, hqp⟩; exact ⟨hqs, hqp⟩
      · rintro ⟨hqs, hqp⟩; exact ⟨⟨by omega, hqs⟩, hqp⟩
    have hRHS_split : ∑ p ∈ s, (K / (p : ℝ)) * Real.exp (K * ∑ q ∈ s.filter (· ≤ p), (1 : ℝ) / (q : ℝ)) =
        (∑ p ∈ s', (K / (p : ℝ)) * Real.exp (K * ∑ q ∈ s'.filter (· ≤ p), (1 : ℝ) / (q : ℝ))) +
        a * Real.exp (A + a) := by
      rw [← Finset.sum_erase_add _ _ hp₀_mem]
      congr 1
      · apply Finset.sum_congr rfl; intro p hp
        rw [hfilt_lt p hp]
      · rw [hfilt_p₀, hsum_split]
        dsimp [A, a]; congr 2; ring
    rw [hRHS_split, hsum_split, show K * ((∑ p ∈ s', (1 : ℝ) / (p : ℝ)) + 1 / (p₀ : ℝ)) = A + a by
      dsimp [A, a]; ring]
    linarith [hih, hstep]

theorem prove_claim_18 : claim_18 := by
  intro K hK
  refine ⟨K * Real.exp (4 * K), by positivity, ?_⟩
  intro P hP
  have hfin : ∀ F : Finset P,
      Real.exp (K * ∑ p ∈ F, (1 : ℝ) / (p.1 : ℝ)) ≤
      1 + K * Real.exp (4 * K) * ∑ p ∈ F, (Real.log (p.1 : ℝ)) ^ K / (p.1 : ℝ) := by
    intro F
    set s : Finset ℕ := F.image Subtype.val
    have hs_eq1 : ∑ p ∈ F, (1 : ℝ) / (p.1 : ℝ) = ∑ p ∈ s, (1 : ℝ) / (p : ℝ) :=
      (Finset.sum_image (f := fun p : ℕ => (1 : ℝ) / (p : ℝ)) (fun a _ b _ h => Subtype.ext h)).symm
    have hs_eq2 : ∑ p ∈ F, (Real.log (p.1 : ℝ)) ^ K / (p.1 : ℝ) =
        ∑ p ∈ s, (Real.log (p : ℝ)) ^ K / (p : ℝ) :=
      (Finset.sum_image (f := fun p : ℕ => (Real.log (p : ℝ)) ^ K / (p : ℝ)) (fun a _ b _ h => Subtype.ext h)).symm
    rw [hs_eq1, hs_eq2]
    have hstep := exp_sub_one_le_max_sum K (by linarith) s
    have hbound : ∑ p ∈ s, (K / (p : ℝ)) * Real.exp (K * ∑ q ∈ s.filter (· ≤ p), (1 : ℝ) / (q : ℝ)) ≤
        K * Real.exp (4 * K) * ∑ p ∈ s, (Real.log (p : ℝ)) ^ K / (p : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro p hp
      have hp_prime : Nat.Prime p := by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
        exact hP x.1 x.2
      have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
      have hsub : s.filter (· ≤ p) ⊆ Nat.primesBelow (p + 1) := by
        intro q hq
        rw [Finset.mem_filter] at hq
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hq.1
        rw [Nat.mem_primesBelow]
        exact ⟨Nat.lt_succ_of_le hq.2, hP x.1 x.2⟩
      have hsum_le : ∑ q ∈ s.filter (· ≤ p), (1 : ℝ) / (q : ℝ) ≤ Real.log (Real.log (p : ℝ)) + 4 := by
        calc ∑ q ∈ s.filter (· ≤ p), (1 : ℝ) / (q : ℝ)
            ≤ ∑ q ∈ Nat.primesBelow (p + 1), (1 : ℝ) / (q : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ ≤ Real.log (Real.log (p : ℝ)) + 4 := sum_inv_prime_le p hp_prime.two_le
      have hexp_le : Real.exp (K * ∑ q ∈ s.filter (· ≤ p), (1 : ℝ) / (q : ℝ)) ≤
          Real.exp (4 * K) * (Real.log (p : ℝ)) ^ K := by
        calc Real.exp (K * ∑ q ∈ s.filter (· ≤ p), (1 : ℝ) / (q : ℝ))
            ≤ Real.exp (K * (Real.log (Real.log (p : ℝ)) + 4)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_le (by linarith))
          _ = Real.exp (4 * K) * Real.exp (Real.log (Real.log (p : ℝ)) * K) := by
              rw [← Real.exp_add]; congr 1; ring
          _ = Real.exp (4 * K) * (Real.log (p : ℝ)) ^ K := by
              rw [Real.rpow_def_of_pos hlogp_pos]
      calc (K / (p : ℝ)) * Real.exp (K * ∑ q ∈ s.filter (· ≤ p), (1 : ℝ) / (q : ℝ))
          ≤ (K / (p : ℝ)) * (Real.exp (4 * K) * (Real.log (p : ℝ)) ^ K) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = K * Real.exp (4 * K) * ((Real.log (p : ℝ)) ^ K / (p : ℝ)) := by ring
    linarith
  -- Pass from finite subsets F to ENNReal tsum
  by_cases htop : ∑' p : P, ENNReal.ofReal (1 / (p.1 : ℝ)) = ⊤
  · -- Both sides are ⊤!
    have htop2 : ∑' p : P, ENNReal.ofReal ((Real.log (p.1 : ℝ)) ^ K / (p.1 : ℝ)) = ⊤ := by
      have hc : 0 < (Real.log 2) ^ K := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) K
      have hge : ENNReal.ofReal ((Real.log 2) ^ K) * (∑' p : P, ENNReal.ofReal (1 / (p.1 : ℝ))) ≤
          ∑' p : P, ENNReal.ofReal ((Real.log (p.1 : ℝ)) ^ K / (p.1 : ℝ)) := by
        rw [← ENNReal.tsum_mul_left]
        apply ENNReal.tsum_le_tsum; intro p
        rw [← ENNReal.ofReal_mul (le_of_lt hc)]
        apply ENNReal.ofReal_le_ofReal
        have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (hP p.1 p.2).two_le
        have hlog_le : Real.log 2 ≤ Real.log (p.1 : ℝ) := Real.log_le_log (by norm_num) hp2
        have hpow_le : (Real.log 2) ^ K ≤ (Real.log (p.1 : ℝ)) ^ K :=
          Real.rpow_le_rpow (le_of_lt (Real.log_pos one_lt_two)) hlog_le (by linarith)
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right hpow_le (Nat.cast_nonneg _)
      rw [htop, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hc))] at hge
      exact top_unique hge
    rw [htop2, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))), add_top]
    exact le_top
  · -- Finite sum!
    have hmul_ne : ENNReal.ofReal K * ∑' p : P, ENNReal.ofReal (1 / (p.1 : ℝ)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop
    unfold eexp
    rw [if_neg hmul_ne]
    -- Show every finite sum bounds the RHS, take iSup
    have htsum1 : (ENNReal.ofReal K * ∑' p : P, ENNReal.ofReal (1 / (p.1 : ℝ))).toReal =
        ⨆ F : Finset P, K * ∑ p ∈ F, (1 : ℝ) / (p.1 : ℝ) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
      have hsum_eq : (∑' p : P, ENNReal.ofReal (1 / (p.1 : ℝ))).toReal =
          ⨆ F : Finset P, ∑ p ∈ F, (1 : ℝ) / (p.1 : ℝ) := by
        rw [tsum_eq_iSup_sum]
        have hbdd : ∀ F : Finset P, ∑ p ∈ F, ENNReal.ofReal (1 / (p.1 : ℝ)) ≤
            ∑' p : P, ENNReal.ofReal (1 / (p.1 : ℝ)) := fun F => sum_le_tsum F
        have hsup_eq : (⨆ F : Finset P, ∑ p ∈ F, ENNReal.ofReal (1 / (p.1 : ℝ))).toReal =
            ⨆ F : Finset P, (∑ p ∈ F, ENNReal.ofReal (1 / (p.1 : ℝ))).toReal := by
          have hbdd_r : BddAbove (Set.range fun F : Finset P => (∑ p ∈ F, ENNReal.ofReal (1 / (p.1 : ℝ))).toReal) := by
            refine ⟨(∑' p : P, ENNReal.ofReal (1 / (p.1 : ℝ))).toReal, ?_⟩
            rintro _ ⟨F, rfl⟩
            exact ENNReal.toReal_mono htop (hbdd F)
          apply le_antisymm
          · apply ENNReal.toReal_le_of_le_ofReal (le_ciSup_of_le hbdd_r ∅ (by simp))
            apply iSup_le; intro F
            rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top htop (hbdd F))]
            exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd_r F)
          · apply ciSup_le; intro F
            exact ENNReal.toReal_mono (by rw [← tsum_eq_iSup_sum]; exact htop)
              (le_iSup (fun F : Finset P => ∑ p ∈ F, ENNReal.ofReal (1 / (p.1 : ℝ))) F)
        rw [hsup_eq]
        congr 1; funext F
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
          ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => by positivity)]
      -- Use continuous / monotone Real.exp directly on ENNReal!
      rw [hsum_eq]
      symm
      apply le_antisymm
      · apply ciSup_le; intro F
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply le_ciSup _ F
        refine ⟨(∑' p : P, ENNReal.ofReal (1 / (p.1 : ℝ))).toReal, ?_⟩
        rintro _ ⟨G, rfl⟩
        have hG := ENNReal.toReal_mono htop (sum_le_tsum G (f := fun p : P => ENNReal.ofReal (1 / (p.1 : ℝ))))
        rwa [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
          ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => by positivity)] at hG
      · by_cases hKpos : 0 < K
        · rw [← le_div_iff₀' hKpos]
          apply ciSup_le; intro F
          rw [le_div_iff₀' hKpos]
          apply le_ciSup _ F
          refine ⟨K * (∑' p : P, ENNReal.ofReal (1 / (p.1 : ℝ))).toReal, ?_⟩
          rintro _ ⟨G, rfl⟩
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          have hG := ENNReal.toReal_mono htop (sum_le_tsum G (f := fun p : P => ENNReal.ofReal (1 / (p.1 : ℝ))))
          rwa [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
            ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => by positivity)] at hG
        · linarith
    -- Prove ENNReal bound directly using htsum1 and continuity of exp
    by_cases htop2 : ∑' p : P, ENNReal.ofReal ((Real.log (p.1 : ℝ)) ^ K / (p.1 : ℝ)) = ⊤
    · rw [htop2, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))), add_top]
      exact le_top
    · set R2 := (∑' p : P, ENNReal.ofReal ((Real.log (p.1 : ℝ)) ^ K / (p.1 : ℝ))).toReal
      have hR2_nn : 0 ≤ R2 := ENNReal.toReal_nonneg
      have hRHS_eq : 1 + ENNReal.ofReal (K * Real.exp (4 * K)) *
          ∑' p : P, ENNReal.ofReal ((Real.log (p.1 : ℝ)) ^ K / (p.1 : ℝ)) =
          ENNReal.ofReal (1 + K * Real.exp (4 * K) * R2) := by
        rw [← ENNReal.ofReal_toReal htop2, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
      rw [hRHS_eq]
      apply ENNReal.ofReal_le_ofReal
      rw [htsum1]
      have hbdd1 : BddAbove (Set.range (fun F : Finset P => K * ∑ p ∈ F, (1 : ℝ) / (p.1 : ℝ))) := by
        refine ⟨K * (∑' p : P, ENNReal.ofReal (1 / (p.1 : ℝ))).toReal, ?_⟩
        rintro _ ⟨G, rfl⟩
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        have hG := ENNReal.toReal_mono htop (sum_le_tsum G (f := fun p : P => ENNReal.ofReal (1 / (p.1 : ℝ))))
        rwa [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
          ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => by positivity)] at hG
      have hle_log : (⨆ F : Finset P, K * ∑ p ∈ F, (1 : ℝ) / (p.1 : ℝ)) ≤
          Real.log (1 + K * Real.exp (4 * K) * R2) := by
        apply ciSup_le; intro F
        rw [Real.le_log_iff_exp_le (by positivity)]
        calc Real.exp (K * ∑ p ∈ F, (1 : ℝ) / (p.1 : ℝ))
            ≤ 1 + K * Real.exp (4 * K) * ∑ p ∈ F, (Real.log (p.1 : ℝ)) ^ K / (p.1 : ℝ) := hfin F
          _ ≤ 1 + K * Real.exp (4 * K) * R2 := by
              have hF2 : ∑ p ∈ F, (Real.log (p.1 : ℝ)) ^ K / (p.1 : ℝ) ≤ R2 := by
                have hG := ENNReal.toReal_mono htop2
                  (sum_le_tsum F (f := fun p : P => ENNReal.ofReal ((Real.log (p.1 : ℝ)) ^ K / (p.1 : ℝ))))
                have hnn_term : ∀ p ∈ F, 0 ≤ (Real.log (p.1 : ℝ)) ^ K / (p.1 : ℝ) := by
                  intro p _
                  exact div_nonneg (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (hP p.1 p.2).one_le)) _) (Nat.cast_nonneg _)
                rwa [← ENNReal.ofReal_sum_of_nonneg hnn_term,
                  ENNReal.toReal_ofReal (Finset.sum_nonneg hnn_term)] at hG
              gcongr
      exact (Real.exp_le_exp.mpr hle_log).trans_eq (Real.exp_log (by positivity))

-- Proof of claim_19 (Lemma E.3)
theorem prove_claim_19 : claim_19 := by
  intro M hM ε hε
  have hw_tend : Filter.Tendsto wParam Filter.atTop Filter.atTop := by
    unfold wParam
    have h1 : Filter.Tendsto (fun N' : ℕ => Real.log (Real.log (Real.log (N' : ℝ)))) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 10) h1
  have hlogw_tend : Filter.Tendsto (fun N' => Real.log (wParam N')) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hw_tend
  have hbound_tend : Filter.Tendsto
      (fun N' => (Real.log M / wParam N' + M * Real.log 4) / Real.log (wParam N'))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N' => Real.log M / wParam N' + M * Real.log 4)
        Filter.atTop (nhds (0 + M * Real.log 4)) :=
      (tendsto_const_nhds.div_atTop hw_tend).add tendsto_const_nhds
    exact h1.div_atTop hlogw_tend
  have hEv : ∀ᶠ N' in Filter.atTop,
      2 ≤ wParam N' ∧ (Real.log M / wParam N' + M * Real.log 4) / Real.log (wParam N') ≤ ε := by
    filter_upwards [hw_tend.eventually_ge_atTop 2,
      (tendsto_order.mp hbound_tend).2 ε hε] with N' h1 h2
    exact ⟨h1, le_of_lt h2⟩
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨N₀, hN₀⟩ := hEv
  refine ⟨N₀, fun N' hN' P hP hProd F hF => ?_⟩
  obtain ⟨hw2, hbeps⟩ := hN₀ N' hN'
  set G : Finset ℕ := F.filter (fun p => wParam N' ≤ (p : ℝ))
  have hw_pos : 0 < wParam N' := by linarith
  have hlogw_pos : 0 < Real.log (wParam N') := Real.log_pos (by linarith)
  -- Bound log (WParam N') ≤ log 4 * wParam N'
  have hW_pos : 0 < (WParam N' : ℝ) := by
    unfold WParam
    have : 0 < ∏ p ∈ (Finset.range (Nat.ceil (wParam N'))).filter Nat.Prime, p :=
      Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.pos)
    exact_mod_cast this
  have hlogW : Real.log (WParam N' : ℝ) ≤ Real.log 4 * wParam N' := by
    unfold WParam
    push_cast
    rw [Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero)]
    have hsub : (Finset.range (Nat.ceil (wParam N'))).filter Nat.Prime ⊆ Nat.primesLE ⌊wParam N'⌋₊ := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp
      have hplt : (p : ℝ) < wParam N' := by
        by_contra hge
        push Not at hge
        have : Nat.ceil (wParam N') ≤ p := Nat.ceil_le.mpr hge
        omega
      have hple : p ≤ ⌊wParam N'⌋₊ := Nat.le_floor (le_of_lt hplt)
      change p ∈ Nat.primesBelow (⌊wParam N'⌋₊ + 1)
      rw [Nat.mem_primesBelow]
      exact ⟨Nat.lt_succ_of_le hple, hp.2⟩
    calc ∑ p ∈ (Finset.range (Nat.ceil (wParam N'))).filter Nat.Prime, Real.log (p : ℝ)
        ≤ ∑ p ∈ Nat.primesLE ⌊wParam N'⌋₊, Real.log (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
            Real.log_nonneg (by
              have hpr : Nat.Prime p := (Nat.mem_primesBelow.mp hp).2
              exact_mod_cast hpr.one_le))
      _ = Chebyshev.theta (wParam N') := by
          rw [Chebyshev.theta_eq_theta_coe_floor, Chebyshev.theta_eq_sum_primesLE_log]
      _ ≤ Real.log 4 * wParam N' := Chebyshev.theta_le_log4_mul_x (le_of_lt hw_pos)
  have hG_pow : (wParam N') ^ G.card ≤ M * (WParam N' : ℝ) ^ M := by
    have hprod_nat : ∏ p ∈ G, p ≤ ∏ p ∈ F, p := by
      apply Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ F)
      intro p hp _
      exact (hP p (hF hp)).one_le
    calc (wParam N') ^ G.card
        = ∏ _p ∈ G, wParam N' := by simp
      _ ≤ ∏ p ∈ G, (p : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => le_of_lt hw_pos) (fun p hp => (Finset.mem_filter.mp hp).2)
      _ ≤ ∏ p ∈ F, (p : ℝ) := by
          simpa [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr hprod_nat
      _ ≤ M * (WParam N' : ℝ) ^ M := hProd F hF
  -- Take logs to bound G.card
  have hG_card : (G.card : ℝ) * Real.log (wParam N') ≤ Real.log M + M * Real.log 4 * wParam N' := by
    have hlog := Real.log_le_log (pow_pos hw_pos G.card) hG_pow
    rw [Real.log_pow, Real.log_mul (ne_of_gt hM) (ne_of_gt (Real.rpow_pos_of_pos hW_pos M)),
      Real.log_rpow hW_pos] at hlog
    nlinarith [hlog, hlogW, hM]
  -- Bound ∑_{p ∈ G} 1/p ≤ G.card / wParam N' ≤ ε
  calc ∑ p ∈ G, (1 / (p : ℝ))
      ≤ ∑ _p ∈ G, (1 / wParam N') := by
        apply Finset.sum_le_sum; intro p hp
        exact one_div_le_one_div_of_le hw_pos (Finset.mem_filter.mp hp).2
    _ = (G.card : ℝ) / wParam N' := by simp [div_eq_mul_inv]
    _ ≤ (Real.log M / wParam N' + M * Real.log 4) / Real.log (wParam N') := by
        rw [div_le_div_iff₀ hw_pos hlogw_pos]
        have hmul := mul_le_mul_of_nonneg_left (show (G.card : ℝ) * Real.log (wParam N') ≤
            Real.log M + M * Real.log 4 * wParam N' from hG_card) (le_of_lt (inv_pos.mpr hw_pos))
        have hrhs : (Real.log M / wParam N' + M * Real.log 4) * wParam N' =
            Real.log M + M * Real.log 4 * wParam N' := by
          field_simp [ne_of_gt hw_pos]
        linarith
    _ ≤ ε := hbeps

noncomputable def intPoint {D : ℕ} (z : Fin D → ℤ) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 (fun i => (z i : ℝ))

def IsConvexBody {D : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin D))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Convex ℝ Ω

noncomputable def inradius {D : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin D))) : ENNReal :=
  ⨆ (r : NNReal) (_ : ∃ x, Metric.ball x (r : ℝ) ⊆ Ω), (r : ENNReal)

def latPts {D : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin D))) : Set (Fin D → ℤ) :=
  {z | intPoint z ∈ Ω}

def cubeLatPts {D : ℕ} (y : Fin D → ℝ) (R : ENNReal) : Set (Fin D → ℤ) :=
  {z | ∀ i : Fin D, ENNReal.ofReal |(z i : ℝ) - y i| ≤ R}

-- Lemma C.1 (Gauss bound)
def claim_7 : Prop :=
  ∀ (D : ℕ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Ω : Set (EuclideanSpace ℝ (Fin D))),
      IsConvexBody Ω →
      ∀ (r : ℝ), 0 < r → ENNReal.ofReal r < inradius Ω →
        volume (Metric.thickening r (frontier Ω)) ≤
          ENNReal.ofReal C * (ENNReal.ofReal r / inradius Ω) * volume Ω

-- Corollary C.2 (Equidistribution of residue classes)
def claim_8 : Prop :=
  ∀ (D : ℕ), ∃ C_D : ℝ, 0 < C_D ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ (m : ℕ), 1 ≤ m →
    ∀ (a : Fin D → ZMod m),
    ∀ (Ω : Set (EuclideanSpace ℝ (Fin D))),
      IsConvexBody Ω →
      ENNReal.ofReal (C_D * (m : ℝ)) ≤ inradius Ω →
      |(({z : Fin D → ℤ | intPoint z ∈ Ω ∧ ∀ i, (z i : ZMod m) = a i}).ncard : ℝ) /
          ((latPts Ω).ncard : ℝ) - ((m : ℝ) ^ D)⁻¹| ≤
        K * (ENNReal.ofReal (m : ℝ) / inradius Ω).toReal * ((m : ℝ) ^ D)⁻¹

-- Corollary C.3 (Averaging lemma)
def claim_9 : Prop :=
  ∀ (D : ℕ), ∃ C_D : ℝ, 0 < C_D ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ (m : ℕ) (hm : 1 ≤ m),
    ∀ (f : (Fin D → ℤ) → ℝ),
      (∀ z, 0 ≤ f z) →
      (∀ z k : Fin D → ℤ, f (fun i => z i + (m : ℤ) * k i) = f z) →
    ∀ (Ω : Set (EuclideanSpace ℝ (Fin D))),
      IsConvexBody Ω →
      ENNReal.ofReal (C_D * (m : ℝ)) ≤ inradius Ω →
      haveI : NeZero m := ⟨by omega⟩
      |(∑ᶠ z : Fin D → ℤ, if intPoint z ∈ Ω then f z else 0) / ((latPts Ω).ncard : ℝ) -
        (∑ y : Fin D → ZMod m, f (fun i => ((y i).val : ℤ))) / ((m : ℝ) ^ D)| ≤
        K * (ENNReal.ofReal (m : ℝ) / inradius Ω).toReal *
          ((∑ y : Fin D → ZMod m, f (fun i => ((y i).val : ℤ))) / ((m : ℝ) ^ D))

-- Lemma C.4 (Covering inequality)
def claim_10 : Prop :=
  ∀ (D : ℕ), ∃ C_D : ℝ, 1 < C_D ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ (Ω : Set (EuclideanSpace ℝ (Fin D))),
      IsConvexBody Ω →
      ENNReal.ofReal C_D < inradius Ω →
    ∀ (f : (Fin D → ℤ) → ℝ),
      (∀ z, 0 ≤ f z) →
      (∑' z : latPts Ω, ENNReal.ofReal (f z.1)) / ((latPts Ω).ncard : ENNReal) ≤
        ENNReal.ofReal K *
          ⨆ y : Fin D → ℝ,
            (∑' z : cubeLatPts y (inradius Ω), ENNReal.ofReal (f z.1)) /
              ((cubeLatPts y (inradius Ω)).ncard : ENNReal)

-- Helper lemmas for Appendix C

private lemma inradius_lt_top {D : ℕ} (hD : 0 < D) {Ω : Set (EuclideanSpace ℝ (Fin D))}
    (hΩ : IsConvexBody Ω) : inradius Ω < ⊤ := by
  obtain ⟨R, hR⟩ := hΩ.2.1.subset_ball (0 : EuclideanSpace ℝ (Fin D))
  have hR_le : inradius Ω ≤ ENNReal.ofReal (2 * max R 0 + 1) := by
    unfold inradius
    refine iSup₂_le fun r hr => ?_
    obtain ⟨x, hx⟩ := hr
    have hr_le : (r : ℝ) ≤ 2 * max R 0 + 1 := by
      by_contra hgt
      push_neg at hgt
      let i0 : Fin D := ⟨0, hD⟩
      let e0 : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single i0 (1 : ℝ)
      have he0 : ‖e0‖ = 1 := by simp [e0]
      have hrpos : 0 < (r : ℝ) := by
        have : 0 ≤ max R 0 := le_max_right R 0
        linarith
      let p1 := x + ((r : ℝ) / 2) • e0
      let p2 := x - ((r : ℝ) / 2) • e0
      have hp1 : p1 ∈ Metric.ball x (r : ℝ) := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : p1 - x = ((r : ℝ) / 2) • e0 := by simp [p1]
        rw [hsub, norm_smul, he0, mul_one, Real.norm_of_nonneg (by positivity)]
        linarith
      have hp2 : p2 ∈ Metric.ball x (r : ℝ) := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : p2 - x = -(((r : ℝ) / 2) • e0) := by simp [p2]
        rw [hsub, norm_neg, norm_smul, he0, mul_one, Real.norm_of_nonneg (by positivity)]
        linarith
      have h1 : ‖p1‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR (hx hp1)
      have h2 : ‖p2‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR (hx hp2)
      have hdiff : p1 - p2 = (r : ℝ) • e0 := by
        simp only [p1, p2]
        module
      have hnorm : (r : ℝ) = ‖p1 - p2‖ := by
        rw [hdiff, norm_smul, he0, mul_one, Real.norm_of_nonneg (le_of_lt hrpos)]
      have htri : ‖p1 - p2‖ ≤ ‖p1‖ + ‖p2‖ := norm_sub_le p1 p2
      have hmax : R ≤ max R 0 := le_max_left _ _
      linarith
    calc (r : ENNReal) = ENNReal.ofReal (r : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
      _ ≤ ENNReal.ofReal (2 * max R 0 + 1) := ENNReal.ofReal_le_ofReal hr_le
  exact lt_of_le_of_lt hR_le ENNReal.ofReal_lt_top

private lemma exists_ball_of_lt_inradius {D : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin D))}
    {ρ : ℝ} (hρ : ENNReal.ofReal ρ < inradius Ω) :
    ∃ x₀ : EuclideanSpace ℝ (Fin D), Metric.ball x₀ ρ ⊆ Ω := by
  unfold inradius at hρ
  rw [lt_iSup_iff] at hρ
  obtain ⟨r, hr⟩ := hρ
  rw [lt_iSup_iff] at hr
  obtain ⟨⟨x₀, hx₀⟩, hlt⟩ := hr
  refine ⟨x₀, fun y hy => hx₀ ?_⟩
  rw [Metric.mem_ball] at hy ⊢
  have hρr : ρ < (r : ℝ) := by
    have hrpos_enn : (0 : ENNReal) < (r : ENNReal) := lt_of_le_of_lt bot_le hlt
    have hrpos : (0 : ℝ) < (r : ℝ) := by
      have h1 : (0 : NNReal) < r := by exact_mod_cast hrpos_enn
      exact_mod_cast h1
    by_cases hρ0 : ρ ≤ 0
    · linarith
    · push_neg at hρ0
      rw [← ENNReal.ofReal_coe_nnreal] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff hrpos).mp hlt
  linarith

private lemma volume_smul_euclidean {D : ℕ} (c : ℝ) (hc : 0 ≤ c)
    (s : Set (EuclideanSpace ℝ (Fin D))) :
    volume (c • s) = ENNReal.ofReal (c ^ D) * volume s := by
  rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_pow, abs_of_nonneg hc]

private lemma volume_vadd_euclidean {D : ℕ} (a : EuclideanSpace ℝ (Fin D))
    (s : Set (EuclideanSpace ℝ (Fin D))) :
    volume (a +ᵥ s) = volume s :=
  measure_vadd volume a s

private lemma volume_pos_of_inradius_pos {D : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin D))}
    (hR : 0 < inradius Ω) : 0 < volume Ω := by
  unfold inradius at hR
  rw [lt_iSup_iff] at hR
  obtain ⟨r, hr⟩ := hR
  rw [lt_iSup_iff] at hr
  obtain ⟨⟨x₀, hx₀⟩, hlt⟩ := hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by
    have h1 : (0 : NNReal) < r := by exact_mod_cast hlt
    exact_mod_cast h1
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume x₀ hrpos) (measure_mono hx₀)

private lemma nonempty_of_inradius_pos {D : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin D))}
    (hR : 0 < inradius Ω) : Ω.Nonempty := by
  unfold inradius at hR
  rw [lt_iSup_iff] at hR
  obtain ⟨r, hr⟩ := hR
  rw [lt_iSup_iff] at hr
  obtain ⟨⟨x₀, hx₀⟩, hlt⟩ := hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by
    have h1 : (0 : NNReal) < r := by exact_mod_cast hlt
    exact_mod_cast h1
  exact ⟨x₀, hx₀ (Metric.mem_ball_self hrpos)⟩

private lemma volume_lt_top_of_isConvexBody {D : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin D))}
    (hΩ : IsConvexBody Ω) : volume Ω < ⊤ :=
  hΩ.2.1.measure_lt_top

-- Key convex geometry inclusion: if B(0, ρ) ⊆ S and S is convex and 0 < r < ρ' < ρ,
-- then thickening r (frontier S) ⊆ ((1 + ρ'/ρ) • S) \ ((1 - r/ρ) • S)
private lemma thickening_frontier_subset_annulus {D : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin D))} (hconv : Convex ℝ S)
    {r ρ' ρ : ℝ} (hr : 0 < r) (hrρ' : r < ρ') (hρ'ρ : ρ' < ρ)
    (hball : Metric.ball (0 : EuclideanSpace ℝ (Fin D)) ρ ⊆ S) :
    Metric.thickening r (frontier S) ⊆
      ((1 + ρ' / ρ) • S) \ ((1 - r / ρ) • S) := by
  have hρpos : 0 < ρ := by linarith
  have hρ'pos : 0 < ρ' := by linarith
  have ht1_pos : 0 < 1 - r / ρ := by
    have : r / ρ < 1 := (div_lt_one hρpos).mpr (by linarith)
    linarith
  have ht2_pos : 0 < 1 + ρ' / ρ := by positivity
  intro x hx
  rw [Metric.mem_thickening_iff] at hx
  obtain ⟨z, hz_fr, hxz⟩ := hx
  constructor
  · -- Show x ∈ (1 + ρ' / ρ) • S
    have hz_cl : z ∈ closure S := hz_fr.1
    have hε_pos : 0 < ρ' - r := by linarith
    obtain ⟨w, hwS, hwz⟩ := Metric.mem_closure_iff.mp hz_cl (ρ' - r) hε_pos
    have hxw : ‖x - w‖ < ρ' := by
      calc ‖x - w‖ = dist x w := (dist_eq_norm x w).symm
        _ ≤ dist x z + dist z w := dist_triangle x z w
        _ < r + (ρ' - r) := add_lt_add hxz hwz
        _ = ρ' := by ring
    let t := ρ' / ρ
    have ht_pos : 0 < t := div_pos (by linarith) hρpos
    let v := t⁻¹ • (x - w)
    have hvS : v ∈ S := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt ht_pos))]
      rw [inv_mul_lt_iff₀ ht_pos]
      have : t * ρ = ρ' := div_mul_cancel₀ ρ' (ne_of_gt hρpos)
      linarith
    have huS : ((1 + t)⁻¹ • x) ∈ S := by
      have hcomb : (1 + t)⁻¹ • x = (1 / (1 + t)) • w + (t / (1 + t)) • v := by
        simp only [v, smul_smul, smul_sub]
        have ht0 : t ≠ 0 := ne_of_gt ht_pos
        have h1t : 1 + t ≠ 0 := ne_of_gt ht2_pos
        have hcoef : (t / (1 + t)) * t⁻¹ = (1 + t)⁻¹ := by field_simp
        rw [hcoef]
        rw [one_div]
        abel
      rw [hcomb]
      apply hconv hwS hvS (by positivity) (by positivity)
      have h1t : 1 + t ≠ 0 := ne_of_gt ht2_pos
      field_simp
    refine ⟨(1 + t)⁻¹ • x, huS, ?_⟩
    simp only [t, smul_smul, mul_inv_cancel₀ (ne_of_gt ht2_pos), one_smul]
  · -- Show x ∉ (1 - r / ρ) • S
    intro hx_in
    obtain ⟨w, hwS, rfl⟩ := hx_in
    have hball_x : Metric.ball ((1 - r / ρ) • w) r ⊆ S := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      let t := r / ρ
      have ht_pos : 0 < t := div_pos hr hρpos
      have ht_lt : t < 1 := (div_lt_one hρpos).mpr (by linarith)
      let v := t⁻¹ • (y - (1 - t) • w)
      have hvS : v ∈ S := by
        apply hball
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt ht_pos))]
        rw [inv_mul_lt_iff₀ ht_pos]
        have : t * ρ = r := div_mul_cancel₀ r (ne_of_gt hρpos)
        linarith
      have hy_eq : y = (1 - t) • w + t • v := by
        simp only [v, smul_smul, mul_inv_cancel₀ (ne_of_gt ht_pos), one_smul]
        abel
      rw [hy_eq]
      exact hconv hwS hvS (by linarith) (le_of_lt ht_pos) (by ring)
    have hz_in_ball : z ∈ Metric.ball ((1 - r / ρ) • w) r := by
      rw [Metric.mem_ball, dist_comm]
      exact hxz
    have hball_int : Metric.ball ((1 - r / ρ) • w) r ⊆ interior S :=
      interior_maximal hball_x Metric.isOpen_ball
    exact hz_fr.2 (hball_int hz_in_ball)

private lemma pow_diff_le (D : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 + u) ^ D - (1 - u) ^ D ≤ (D : ℝ) * (2 : ℝ) ^ D * u := by
  induction D with
  | zero => simp
  | succ k ih =>
    have h1 : (1 + u) ^ (k + 1) - (1 - u) ^ (k + 1) =
        ((1 + u) ^ k - (1 - u) ^ k) * (1 + u) + 2 * u * (1 - u) ^ k := by
      rw [pow_succ, pow_succ]; ring
    rw [h1]
    have h1u_le : 1 + u ≤ 2 := by linarith
    have h1u_nn : 0 ≤ 1 + u := by linarith
    have hdiff_nn : 0 ≤ (1 + u) ^ k - (1 - u) ^ k := by
      have : (1 - u) ^ k ≤ (1 + u) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      linarith
    have h1mu_le : (1 - u) ^ k ≤ (2 : ℝ) ^ k :=
      pow_le_pow_left₀ (by linarith) (by linarith) k
    have hstep1 : ((1 + u) ^ k - (1 - u) ^ k) * (1 + u) ≤ (k : ℝ) * (2 : ℝ) ^ k * u * 2 := by
      calc ((1 + u) ^ k - (1 - u) ^ k) * (1 + u)
          ≤ ((k : ℝ) * (2 : ℝ) ^ k * u) * 2 :=
            mul_le_mul ih h1u_le h1u_nn (by positivity)
        _ = (k : ℝ) * (2 : ℝ) ^ k * u * 2 := rfl
    have hstep2 : 2 * u * (1 - u) ^ k ≤ 2 * u * (2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left h1mu_le (by linarith)
    push_cast
    rw [pow_succ]
    linarith

private lemma gauss_bound_explicit (D : ℕ) {Ω : Set (EuclideanSpace ℝ (Fin D))}
    (hΩ : IsConvexBody Ω) {r : ℝ} (hr : 0 < r) (hrR : ENNReal.ofReal r < inradius Ω) :
    volume (Metric.thickening r (frontier Ω)) ≤
      ENNReal.ofReal ((D : ℝ) * (2 : ℝ) ^ D) * (ENNReal.ofReal r / inradius Ω) * volume Ω := by
  have hRpos : 0 < inradius Ω := lt_of_le_of_lt bot_le hrR
  by_cases hD : D = 0
  · subst hD
    have hΩu : Ω = Set.univ := by
      obtain ⟨x, hx⟩ := nonempty_of_inradius_pos hRpos
      ext y
      have hyx : y = x := Subsingleton.elim y x
      simp [hyx, hx]
    rw [hΩu, frontier_univ, Metric.thickening_empty, measure_empty]
    exact bot_le
  have hDpos : 0 < D := Nat.pos_of_ne_zero hD
  have hRtop : inradius Ω < ⊤ := inradius_lt_top hDpos hΩ
  set R : ℝ := (inradius Ω).toReal
  have hR_real_pos : 0 < R := ENNReal.toReal_pos (ne_of_gt hRpos) (ne_of_lt hRtop)
  have hR_of : ENNReal.ofReal R = inradius Ω := ENNReal.ofReal_toReal (ne_of_lt hRtop)
  have hr_lt_R : r < R := by
    rw [← hR_of] at hrR
    exact (ENNReal.ofReal_lt_ofReal_iff hR_real_pos).mp hrR
  have hvol_lt : volume Ω < ⊤ := volume_lt_top_of_isConvexBody hΩ
  -- Prove for every ρ' and ρ with r < ρ' < ρ < R, then pass to limit
  have hbound_eps : ∀ (ρ' ρ : ℝ), r < ρ' → ρ' < ρ → ρ < R →
      volume (Metric.thickening r (frontier Ω)) ≤
        ENNReal.ofReal ((1 + ρ' / ρ) ^ D - (1 - ρ' / ρ) ^ D) * volume Ω := by
    intro ρ' ρ hrρ' hρ'ρ hρR
    have hρlt : ENNReal.ofReal ρ < inradius Ω := by
      rw [← hR_of]; exact (ENNReal.ofReal_lt_ofReal_iff hR_real_pos).mpr hρR
    obtain ⟨x₀, hx₀⟩ := exists_ball_of_lt_inradius hρlt
    let S : Set (EuclideanSpace ℝ (Fin D)) := (-x₀) +ᵥ Ω
    have hconvS : Convex ℝ S := hΩ.2.2.vadd (-x₀)
    have hballS : Metric.ball (0 : EuclideanSpace ℝ (Fin D)) ρ ⊆ S := by
      intro y hy
      refine ⟨x₀ + y, hx₀ ?_, by simp⟩
      simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hthick_eq : Metric.thickening r (frontier Ω) = x₀ +ᵥ Metric.thickening r (frontier S) := by
      ext y
      simp only [Set.mem_vadd_set_iff_neg_vadd_mem, Metric.mem_thickening_iff]
      constructor
      · rintro ⟨z, hz, hyz⟩
        refine ⟨(-x₀) +ᵥ z, ?_, ?_⟩
        · have hfr : frontier S = (-x₀) +ᵥ frontier Ω := by
            have h1 := (Homeomorph.addLeft (-x₀ : EuclideanSpace ℝ (Fin D))).image_frontier Ω
            have h2 : (Homeomorph.addLeft (-x₀ : EuclideanSpace ℝ (Fin D))) '' Ω = S := by
              ext u; constructor <;> rintro ⟨v, hv, rfl⟩ <;> exact ⟨v, hv, rfl⟩
            have h3 : (Homeomorph.addLeft (-x₀ : EuclideanSpace ℝ (Fin D))) '' frontier Ω = (-x₀) +ᵥ frontier Ω := by
              ext u; constructor <;> rintro ⟨v, hv, rfl⟩ <;> exact ⟨v, hv, rfl⟩
            rw [h2, h3] at h1; exact h1.symm
          rw [hfr]; exact Set.vadd_mem_vadd_set hz
        · simpa [vadd_eq_add, dist_eq_norm, add_sub_add_left_eq_sub] using hyz
      · rintro ⟨z, hz, hyz⟩
        refine ⟨x₀ +ᵥ z, ?_, ?_⟩
        · have hfr : frontier Ω = x₀ +ᵥ frontier S := by
            have h1 := (Homeomorph.addLeft (x₀ : EuclideanSpace ℝ (Fin D))).image_frontier S
            have h2 : (Homeomorph.addLeft (x₀ : EuclideanSpace ℝ (Fin D))) '' S = Ω := by
              ext u; simp only [Set.mem_image, S, Set.mem_vadd_set, vadd_eq_add]
              constructor
              · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; simpa using hv
              · intro hu; exact ⟨(-x₀) + u, ⟨u, hu, rfl⟩, by simp [Homeomorph.addLeft]⟩
            have h3 : (Homeomorph.addLeft (x₀ : EuclideanSpace ℝ (Fin D))) '' frontier S = x₀ +ᵥ frontier S := by
              ext u; constructor <;> rintro ⟨v, hv, rfl⟩ <;> exact ⟨v, hv, rfl⟩
            rw [h2, h3] at h1; exact h1.symm
          rw [hfr]; exact Set.vadd_mem_vadd_set hz
        · simp only [dist_eq_norm, vadd_eq_add] at hyz ⊢
          rwa [show -x₀ + y - z = y - (x₀ + z) by abel] at hyz
    have hvolS : volume S = volume Ω := volume_vadd_euclidean (-x₀) Ω
    have hsub := thickening_frontier_subset_annulus hconvS hr hrρ' hρ'ρ hballS
    have hρpos : 0 < ρ := by linarith
    have hρ'pos : 0 < ρ' := by linarith
    have h1mr_pos : 0 < 1 - r / ρ := by
      have : r / ρ < 1 := (div_lt_one hρpos).mpr (by linarith)
      linarith
    have h1m_pos : 0 < 1 - ρ' / ρ := by
      have : ρ' / ρ < 1 := (div_lt_one hρpos).mpr hρ'ρ
      linarith
    have h1p_pos : 0 < 1 + ρ' / ρ := by positivity
    -- Show (1 - ρ'/ρ) • S ⊆ (1 - r/ρ) • interior S ⊆ (1 - r/ρ) • S ⊆ (1 + ρ'/ρ) • S
    have hsub_int : (1 - ρ' / ρ) • S ⊆ (1 - r / ρ) • interior S := by
      rintro y ⟨w, hwS, rfl⟩
      let α := (1 - ρ' / ρ) / (1 - r / ρ)
      have hα_pos : 0 < α := div_pos h1m_pos h1mr_pos
      have hα_lt1 : α < 1 := (div_lt_one h1mr_pos).mpr (by
        have : r / ρ < ρ' / ρ := div_lt_div_of_pos_right hrρ' hρpos
        linarith)
      have hαw_int : α • w ∈ interior S := by
        have hrad_pos : 0 < (1 - α) * ρ := mul_pos (by linarith) hρpos
        have hball_w : Metric.ball (α • w) ((1 - α) * ρ) ⊆ S := by
          intro u hu
          rw [Metric.mem_ball, dist_eq_norm] at hu
          let v := (1 - α)⁻¹ • (u - α • w)
          have hvS : v ∈ S := by
            apply hballS
            rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
            rw [inv_mul_lt_iff₀ (by linarith : 0 < 1 - α)]
            linarith
          have hu_eq : u = α • w + (1 - α) • v := by
            simp only [v, smul_smul, mul_inv_cancel₀ (by linarith : 1 - α ≠ 0), one_smul]
            abel
          rw [hu_eq]
          exact hconvS hwS hvS (le_of_lt hα_pos) (by linarith) (by ring)
        exact interior_maximal hball_w Metric.isOpen_ball (Metric.mem_ball_self hrad_pos)
      refine ⟨α • w, hαw_int, ?_⟩
      simp only [α, smul_smul, mul_div_cancel₀ _ (ne_of_gt h1mr_pos)]
    have hsub_ann : (1 - r / ρ) • interior S ⊆ (1 + ρ' / ρ) • S := by
      rintro y ⟨w, hw, rfl⟩
      have hwS : w ∈ S := interior_subset hw
      have h0S : (0 : EuclideanSpace ℝ (Fin D)) ∈ S := hballS (Metric.mem_ball_self hρpos)
      let c := (1 - r / ρ) / (1 + ρ' / ρ)
      have hc0 : 0 ≤ c := div_nonneg (le_of_lt h1mr_pos) (le_of_lt h1p_pos)
      have hc1 : c ≤ 1 := (div_le_one h1p_pos).mpr (by
        have : 0 ≤ r / ρ := by positivity
        have : 0 ≤ ρ' / ρ := by positivity
        linarith)
      have hcwS : c • w ∈ S := by
        have hEq : c • w = (1 - c) • (0 : EuclideanSpace ℝ (Fin D)) + c • w := by simp
        rw [hEq]
        exact hconvS h0S hwS (by linarith) hc0 (by ring)
      refine ⟨c • w, hcwS, ?_⟩
      simp only [c, smul_smul, mul_div_cancel₀ _ (ne_of_gt h1p_pos)]
    have hsub_open : Metric.thickening r (frontier S) ⊆
        ((1 + ρ' / ρ) • S) \ ((1 - r / ρ) • interior S) := by
      intro x hx
      have h := hsub hx
      refine ⟨h.1, fun hxint => h.2 ?_⟩
      obtain ⟨w, hw, rfl⟩ := hxint
      exact ⟨w, interior_subset hw, rfl⟩
    have hmeas_open : MeasurableSet ((1 - r / ρ) • interior S) :=
      (isOpen_interior.smul₀ (ne_of_gt h1mr_pos)).measurableSet
    have hfin1 : volume ((1 - r / ρ) • interior S) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono hsub_ann)
      rw [volume_smul_euclidean _ (le_of_lt h1p_pos), hvolS]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt hvol_lt)
    calc volume (Metric.thickening r (frontier Ω))
        = volume (Metric.thickening r (frontier S)) := by
            rw [hthick_eq, volume_vadd_euclidean]
      _ ≤ volume (((1 + ρ' / ρ) • S) \ ((1 - r / ρ) • interior S)) := measure_mono hsub_open
      _ = volume ((1 + ρ' / ρ) • S) - volume ((1 - r / ρ) • interior S) :=
            measure_diff hsub_ann hmeas_open.nullMeasurableSet hfin1
      _ ≤ volume ((1 + ρ' / ρ) • S) - volume ((1 - ρ' / ρ) • S) :=
            tsub_le_tsub_left (measure_mono hsub_int) _
      _ = ENNReal.ofReal ((1 + ρ' / ρ) ^ D) * volume Ω -
          ENNReal.ofReal ((1 - ρ' / ρ) ^ D) * volume Ω := by
            rw [volume_smul_euclidean _ (le_of_lt h1p_pos), volume_smul_euclidean _ (le_of_lt h1m_pos), hvolS]
      _ = (ENNReal.ofReal ((1 + ρ' / ρ) ^ D) - ENNReal.ofReal ((1 - ρ' / ρ) ^ D)) * volume Ω := by
            rw [ENNReal.sub_mul (fun _ _ => ne_of_lt hvol_lt)]
      _ = ENNReal.ofReal ((1 + ρ' / ρ) ^ D - (1 - ρ' / ρ) ^ D) * volume Ω := by
            rw [ENNReal.ofReal_sub _ (pow_nonneg (le_of_lt h1m_pos) D)]
  -- Convert to ℝ and take limit as ρ' → r⁺ and ρ → R⁻
  have hvol_fin : volume (Metric.thickening r (frontier Ω)) ≠ ⊤ := by
    have h := hbound_eps ((2 * r + R) / 3) ((r + 2 * R) / 3) (by linarith) (by linarith) (by linarith)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt hvol_lt)) h
  have hRHS_eq : ENNReal.ofReal ((D : ℝ) * (2 : ℝ) ^ D) * (ENNReal.ofReal r / inradius Ω) * volume Ω =
      ENNReal.ofReal ((D : ℝ) * (2 : ℝ) ^ D * (r / R) * (volume Ω).toReal) := by
    have hnn1 : 0 ≤ (D : ℝ) * (2 : ℝ) ^ D := by positivity
    have hnn2 : 0 ≤ (D : ℝ) * (2 : ℝ) ^ D * (r / R) := by positivity
    conv_lhs =>
      rw [← hR_of, ← ENNReal.ofReal_div_of_pos hR_real_pos, ← ENNReal.ofReal_mul hnn1,
        ← ENNReal.ofReal_toReal (ne_of_lt hvol_lt), ← ENNReal.ofReal_mul hnn2]
  rw [hRHS_eq, ← ENNReal.ofReal_toReal hvol_fin]
  apply ENNReal.ofReal_le_ofReal
  -- Show (volume (thickening r (frontier Ω))).toReal ≤ ((1 + r/R)^D - (1 - r/R)^D) * (volume Ω).toReal
  have hle_diff : (volume (Metric.thickening r (frontier Ω))).toReal ≤
      ((1 + r / R) ^ D - (1 - r / R) ^ D) * (volume Ω).toReal := by
    apply le_of_forall_pos_le_add
    intro ε hε
    -- Choose continuous f(u, v) = ((1 + u/v)^D - (1 - u/v)^D) * vol(Ω) near (r, R)
    have hcont : ContinuousAt (fun p : ℝ × ℝ => ((1 + p.1 / p.2) ^ D - (1 - p.1 / p.2) ^ D) * (volume Ω).toReal) (r, R) := by
      have hne : R ≠ 0 := ne_of_gt hR_real_pos
      fun_prop (disch := assumption)
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hclose⟩ := hcont ε hε
    let δ' := min (δ / 4) ((R - r) / 4)
    have hδ'pos : 0 < δ' := lt_min (by positivity) (by linarith)
    let ρ' := r + δ'
    let ρ := R - δ'
    have h1 : r < ρ' := by linarith
    have h2 : ρ' < ρ := by
      have : δ' ≤ (R - r) / 4 := min_le_right _ _
      linarith
    have h3 : ρ < R := by linarith
    have hdist : dist (ρ', ρ) (r, R) < δ := by
      rw [Prod.dist_eq]
      have hd1 : dist ρ' r = δ' := by simp [ρ', Real.dist_eq, abs_of_pos hδ'pos]
      have hd2 : dist ρ R = δ' := by simp [ρ, Real.dist_eq, abs_of_pos hδ'pos]
      rw [hd1, hd2, max_self]
      have : δ' ≤ δ / 4 := min_le_left _ _
      linarith
    have hval := hclose hdist
    rw [Real.dist_eq] at hval
    have hbound := hbound_eps ρ' ρ h1 h2 h3
    have hbound_r : (volume (Metric.thickening r (frontier Ω))).toReal ≤
        ((1 + ρ' / ρ) ^ D - (1 - ρ' / ρ) ^ D) * (volume Ω).toReal := by
      have hnn : 0 ≤ (1 + ρ' / ρ) ^ D - (1 - ρ' / ρ) ^ D := by
        have hρpos : 0 < ρ := by linarith
        have hρ'pos : 0 < ρ' := by linarith
        have hdiv_lt : ρ' / ρ < 1 := (div_lt_one hρpos).mpr h2
        have hdiv_nn : 0 ≤ ρ' / ρ := div_nonneg (le_of_lt hρ'pos) (le_of_lt hρpos)
        have : (1 - ρ' / ρ) ^ D ≤ (1 + ρ' / ρ) ^ D :=
          pow_le_pow_left₀ (by linarith) (by linarith) D
        linarith
      have hRHS_ne : ENNReal.ofReal ((1 + ρ' / ρ) ^ D - (1 - ρ' / ρ) ^ D) * volume Ω ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt hvol_lt)
      have hto := ENNReal.toReal_mono hRHS_ne hbound
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn] at hto
    have habs : ((1 + ρ' / ρ) ^ D - (1 - ρ' / ρ) ^ D) * (volume Ω).toReal -
        ((1 + r / R) ^ D - (1 - r / R) ^ D) * (volume Ω).toReal < ε :=
      (le_abs_self _).trans_lt hval
    linarith
  have hpow := pow_diff_le D (u := r / R) (by positivity) ((div_le_one hR_real_pos).mpr (le_of_lt hr_lt_R))
  calc (volume (Metric.thickening r (frontier Ω))).toReal
      ≤ ((1 + r / R) ^ D - (1 - r / R) ^ D) * (volume Ω).toReal := hle_diff
    _ ≤ ((D : ℝ) * (2 : ℝ) ^ D * (r / R)) * (volume Ω).toReal :=
        mul_le_mul_of_nonneg_right hpow ENNReal.toReal_nonneg

-- Proof of claim_7 (Lemma C.1)
theorem prove_claim_7 : claim_7 := by
  intro D
  refine ⟨(D : ℝ) * (2 : ℝ) ^ D, by positivity, ?_⟩
  intro Ω hΩ r hr hrR
  exact gauss_bound_explicit D hΩ hr hrR

-- Lattice-point counting via shifted cubes
private lemma latPts_finite {D : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin D))}
    (hΩ : Bornology.IsBounded Ω) : (latPts Ω).Finite := by
  obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin D))
  let M : ℤ := Int.ceil (max R 0) + 1
  have hsub : latPts Ω ⊆ Set.pi Set.univ (fun _ : Fin D => (Finset.Icc (-M) M : Set ℤ)) := by
    intro z hz i _
    have hnorm : ‖intPoint z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR hz
    have hi : |(z i : ℝ)| ≤ ‖intPoint z‖ := by
      simpa [intPoint] using PiLp.norm_apply_le (intPoint z) i
    have hlt : |(z i : ℝ)| < max R 0 := lt_of_le_of_lt hi (lt_of_lt_of_le hnorm (le_max_left _ _))
    have hleM : |(z i : ℝ)| ≤ (M : ℝ) := by
      have := Int.le_ceil (max R 0)
      push_cast [M]; linarith
    rw [Finset.mem_coe, Finset.mem_Icc]
    have h1 : -((M : ℝ)) ≤ (z i : ℝ) ∧ (z i : ℝ) ≤ (M : ℝ) := abs_le.mp hleM
    exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  exact (Set.Finite.pi fun _ => (Finset.Icc (-M) M).finite_toSet).subset hsub

private lemma segment_meets_frontier {D : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin D))}
    {p q : EuclideanSpace ℝ (Fin D)} (hp : p ∈ Ω) (hq : q ∉ Ω) :
    ∃ w ∈ frontier Ω, dist p w ≤ dist p q ∧ dist q w ≤ dist q p := by
  let f : ℝ → EuclideanSpace ℝ (Fin D) := fun t => (1 - t) • p + t • q
  have hcont : Continuous f := by fun_prop
  let T : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | f t ∈ Ω}
  have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, by simpa [f] using hp⟩
  have hne : T.Nonempty := ⟨0, h0T⟩
  have hbdd : BddAbove T := ⟨1, fun t ht => ht.1.2⟩
  set t₀ : ℝ := sSup T
  have ht0_ge : 0 ≤ t₀ := le_csSup hbdd h0T
  have ht0_le : t₀ ≤ 1 := csSup_le hne (fun t ht => ht.1.2)
  refine ⟨f t₀, ?_, ?_, ?_⟩
  · constructor
    · -- f t₀ ∈ closure Ω
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hcont0 := Metric.continuousAt_iff.mp (hcont.continuousAt (x := t₀)) ε hε
      obtain ⟨δ, hδ, hδf⟩ := hcont0
      obtain ⟨t, htT, htt0⟩ := exists_lt_of_lt_csSup hne (sub_lt_self t₀ hδ)
      refine ⟨f t, htT.2, ?_⟩
      rw [dist_comm]
      apply hδf
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hbdd htT))]
      linarith
    · -- f t₀ ∉ interior Ω
      intro hint
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
      obtain ⟨ε, hε, hball⟩ := hint
      have ht0_lt1 : t₀ < 1 := by
        by_contra hge
        have ht1 : t₀ = 1 := le_antisymm ht0_le (not_lt.mp hge)
        have hq_in : q ∈ Ω := by
          have : f t₀ ∈ Ω := hball (Metric.mem_ball_self hε)
          simpa [f, ht1] using this
        exact hq hq_in
      have hcont0 := Metric.continuousAt_iff.mp (hcont.continuousAt (x := t₀)) ε hε
      obtain ⟨δ, hδ, hδf⟩ := hcont0
      let t₁ := min 1 (t₀ + δ / 2)
      have ht1_gt : t₀ < t₁ := lt_min ht0_lt1 (by linarith)
      have ht1_Icc : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, min_le_left _ _⟩
      have ht1_dist : dist t₁ t₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have : t₁ ≤ t₀ + δ / 2 := min_le_right _ _
        linarith
      have hft1 : f t₁ ∈ Ω := hball (hδf ht1_dist)
      have ht1_le : t₁ ≤ t₀ := le_csSup hbdd ⟨ht1_Icc, hft1⟩
      linarith
  · -- dist p (f t₀) = t₀ * dist p q ≤ dist p q
    have hdiff : p - f t₀ = t₀ • (p - q) := by
      simp only [f]; module
    rw [dist_eq_norm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht0_ge]
    calc t₀ * ‖p - q‖ ≤ 1 * ‖p - q‖ := mul_le_mul_of_nonneg_right ht0_le (norm_nonneg _)
      _ = ‖p - q‖ := one_mul _
  · -- dist q (f t₀) = (1 - t₀) * dist q p ≤ dist q p
    have hdiff : q - f t₀ = (1 - t₀) • (q - p) := by
      simp only [f]; module
    rw [dist_eq_norm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by linarith)]
    calc (1 - t₀) * ‖q - p‖ ≤ 1 * ‖q - p‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ = ‖q - p‖ := one_mul _

private def unitCube (D : ℕ) : Set (EuclideanSpace ℝ (Fin D)) :=
  {x | ∀ i : Fin D, (0 : ℝ) ≤ x i ∧ x i < 1}

private lemma volume_unitCube_pos (D : ℕ) : 0 < volume (unitCube D) := by
  let c0 : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 (fun _ => (1 / 2 : ℝ))
  have hsub : Metric.ball c0 (1 / 4) ⊆ unitCube D := by
    intro x hx i
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hi : |x i - 1 / 2| < 1 / 4 := by
      have h1 : ‖x i - c0 i‖ ≤ ‖x - c0‖ := by
        simpa using PiLp.norm_apply_le (x - c0) i
      have hc : c0 i = 1 / 2 := rfl
      rw [hc, Real.norm_eq_abs] at h1
      linarith
    have hab := abs_lt.mp hi
    constructor <;> linarith
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume c0 (by positivity)) (measure_mono hsub)

private lemma volume_unitCube_lt_top (D : ℕ) : volume (unitCube D) < ⊤ := by
  have hbdd : Bornology.IsBounded (unitCube D) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin D))]
    refine ⟨Real.sqrt D, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin D, ‖x i‖ ^ 2 ≤ (D : ℝ) := by
      calc ∑ i : Fin D, ‖x i‖ ^ 2
          ≤ ∑ _i : Fin D, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro i _
            have hi := hx i
            rw [Real.norm_eq_abs, abs_of_nonneg hi.1]
            nlinarith
        _ = (D : ℝ) := by simp
    exact Real.sqrt_le_sqrt hsq
  exact hbdd.measure_lt_top

private lemma measurableSet_cube_euclidean {D : ℕ} (c : Fin D → ℝ) (s : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin D) | ∀ i : Fin D, c i - s / 2 ≤ x i ∧ x i < c i + s / 2} := by
  have heq : {x : EuclideanSpace ℝ (Fin D) | ∀ i : Fin D, c i - s / 2 ≤ x i ∧ x i < c i + s / 2} =
      ⋂ i : Fin D, (fun x : EuclideanSpace ℝ (Fin D) => x i) ⁻¹' Set.Ico (c i - s / 2) (c i + s / 2) := by
    ext x; simp [Set.mem_Ico]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin D => ℝ) i).measurable

private lemma volume_cube_euclidean {D : ℕ} (c : Fin D → ℝ) {s : ℝ} (hs : 0 < s) :
    volume {x : EuclideanSpace ℝ (Fin D) | ∀ i : Fin D, c i - s / 2 ≤ x i ∧ x i < c i + s / 2} =
      ENNReal.ofReal (s ^ D) * volume (unitCube D) := by
  let shift : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 (fun i => c i - s / 2)
  have heq : {x : EuclideanSpace ℝ (Fin D) | ∀ i : Fin D, c i - s / 2 ≤ x i ∧ x i < c i + s / 2} =
      shift +ᵥ (s • unitCube D) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_vadd_set_iff_neg_vadd_mem]
    constructor
    · intro hx
      refine ⟨s⁻¹ • ((-shift) +ᵥ x), ?_, ?_⟩
      · intro i
        have hxi := hx i
        have hcoord : (s⁻¹ • ((-shift) +ᵥ x)) i = s⁻¹ * (x i - (c i - s / 2)) := by
          rw [vadd_eq_add]
          simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul, shift]
          change s⁻¹ * (-(c i - s / 2) + x i) = s⁻¹ * (x i - (c i - s / 2))
          ring
        rw [hcoord]
        constructor
        · exact mul_nonneg (inv_nonneg.mpr (le_of_lt hs)) (by linarith)
        · rw [inv_mul_lt_iff₀ hs]; linarith
      · exact smul_inv_smul₀ (ne_of_gt hs) _
    · rintro ⟨u, hu, hequ⟩ i
      have hcoord : x i = (c i - s / 2) + s * u i := by
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin D) => v i) hequ
        have h2 : ((-shift) +ᵥ x) i = x i - (c i - s / 2) := by
          simp [shift, vadd_eq_add, sub_eq_add_neg, add_comm]
        have h3 : (s • u) i = s * u i := rfl
        linarith
      have hui := hu i
      rw [hcoord]
      constructor
      · nlinarith
      · nlinarith
  rw [heq, volume_vadd_euclidean, volume_smul_euclidean s (le_of_lt hs)]

private lemma lattice_count_coset_bound {D : ℕ} (hD : 0 < D)
    {Ω : Set (EuclideanSpace ℝ (Fin D))} (hΩ : IsConvexBody Ω)
    {m : ℕ} (hm : 1 ≤ m) (a : Fin D → ℤ)
    (hRad : ENNReal.ofReal ((m : ℝ) * Real.sqrt D) < inradius Ω) :
    |((({z : Fin D → ℤ | intPoint z ∈ Ω ∧ ∀ i, (z i : ZMod m) = (a i : ZMod m)}).ncard : ℝ) *
        (m : ℝ) ^ D) - (volume Ω).toReal / (volume (unitCube D)).toReal| ≤
      (D : ℝ) * (2 : ℝ) ^ D * Real.sqrt D *
        (ENNReal.ofReal (m : ℝ) / inradius Ω).toReal *
          ((volume Ω).toReal / (volume (unitCube D)).toReal) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  have hr_pos : 0 < (m : ℝ) * Real.sqrt D := mul_pos hm_pos hsqrt_pos
  -- Reparametrize coset as k : Fin D → ℤ via z_i = m * k_i + (a_i % m)
  let a0 : Fin D → ℤ := fun i => a i % (m : ℤ)
  have ha0_mod : ∀ i, (a0 i : ZMod m) = (a i : ZMod m) := by
    intro i; simp [a0, ZMod.intCast_mod]
  let S_coset : Set (Fin D → ℤ) := {z | intPoint z ∈ Ω ∧ ∀ i, (z i : ZMod m) = (a i : ZMod m)}
  let S_k : Set (Fin D → ℤ) := {k | intPoint (fun i => (m : ℤ) * k i + a0 i) ∈ Ω}
  have hbij : S_coset.ncard = S_k.ncard := by
    let f : (Fin D → ℤ) → (Fin D → ℤ) := fun k i => (m : ℤ) * k i + a0 i
    have hinj : Function.Injective f := by
      intro k1 k2 h
      funext i
      have hi := congrFun h i
      have hm_ne : (m : ℤ) ≠ 0 := by omega
      have : (m : ℤ) * k1 i = (m : ℤ) * k2 i := by linarith
      exact mul_left_cancel₀ hm_ne this
    have himg : f '' S_k = S_coset := by
      ext z
      constructor
      · rintro ⟨k, hk, rfl⟩
        refine ⟨hk, fun i => ?_⟩
        simp [f, ha0_mod]
      · rintro ⟨hzΩ, hzmod⟩
        refine ⟨fun i => (z i - a0 i) / (m : ℤ), ?_, ?_⟩
        · change intPoint (fun i => (m : ℤ) * ((z i - a0 i) / (m : ℤ)) + a0 i) ∈ Ω
          have heq : (fun i => (m : ℤ) * ((z i - a0 i) / (m : ℤ)) + a0 i) = z := by
            funext i
            have hdvd : (m : ℤ) ∣ (z i - a0 i) := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              push_cast
              rw [hzmod i, ha0_mod i, sub_self]
            have := Int.mul_ediv_cancel' hdvd
            linarith
          rwa [heq]
        · funext i
          have hdvd : (m : ℤ) ∣ (z i - a0 i) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast
            rw [hzmod i, ha0_mod i, sub_self]
          have := Int.mul_ediv_cancel' hdvd
          linarith
    rw [← himg, Set.ncard_image_of_injective S_k hinj]
  have hSk_fin : S_k.Finite := by
    have hSc_fin : S_coset.Finite := (latPts_finite hΩ.2.1).subset (fun z hz => hz.1)
    let f : (Fin D → ℤ) → (Fin D → ℤ) := fun k i => (m : ℤ) * k i + a0 i
    have hinj : Function.Injective f := by
      intro k1 k2 h; funext i
      have hi := congrFun h i
      have : (m : ℤ) * k1 i = (m : ℤ) * k2 i := by linarith
      exact mul_left_cancel₀ (by omega : (m : ℤ) ≠ 0) this
    exact hSc_fin.preimage hinj.injOn |>.subset fun k hk => ⟨hk, fun i => by simp [f, ha0_mod]⟩
  -- Define shifted cubes Q(k) centered at m * k + a0 of side m
  let center : (Fin D → ℤ) → EuclideanSpace ℝ (Fin D) :=
    fun k => intPoint (fun i => (m : ℤ) * k i + a0 i)
  let Q : (Fin D → ℤ) → Set (EuclideanSpace ℝ (Fin D)) :=
    fun k => {x | ∀ i : Fin D, (center k i) - (m : ℝ) / 2 ≤ x i ∧ x i < (center k i) + (m : ℝ) / 2}
  have hQ_meas : ∀ k, MeasurableSet (Q k) := fun k =>
    measurableSet_cube_euclidean (fun i => center k i) (m : ℝ)
  have hQ_vol : ∀ k, volume (Q k) = ENNReal.ofReal ((m : ℝ) ^ D) * volume (unitCube D) := fun k =>
    volume_cube_euclidean (fun i => center k i) hm_pos
  have hQ_disj : Set.PairwiseDisjoint (↑hSk_fin.toFinset : Set (Fin D → ℤ)) Q := by
    intro k1 _ k2 _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hx1 hx2
    apply hne; funext i
    have h1 := hx1 i; have h2 := hx2 i
    have hc1 : center k1 i = (m : ℝ) * (k1 i : ℝ) + (a0 i : ℝ) := by simp [center, intPoint]
    have hc2 : center k2 i = (m : ℝ) * (k2 i : ℝ) + (a0 i : ℝ) := by simp [center, intPoint]
    rw [hc1] at h1; rw [hc2] at h2
    have hlt1 : (m : ℝ) * ((k1 i : ℝ) - (k2 i : ℝ)) < (m : ℝ) := by linarith
    have hlt2 : (m : ℝ) * ((k2 i : ℝ) - (k1 i : ℝ)) < (m : ℝ) := by linarith
    have hd1 : (k1 i : ℝ) - (k2 i : ℝ) < 1 := by nlinarith
    have hd2 : (k2 i : ℝ) - (k1 i : ℝ) < 1 := by nlinarith
    have hi1 : k1 i - k2 i < 1 := by exact_mod_cast hd1
    have hi2 : k2 i - k1 i < 1 := by exact_mod_cast hd2
    omega
  have hQ_dist : ∀ k x, x ∈ Q k → dist x (center k) ≤ (m : ℝ) * Real.sqrt D / 2 := by
    intro k x hx
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin D, ‖x i - center k i‖ ^ 2 ≤ (D : ℝ) * ((m : ℝ) / 2) ^ 2 := by
      calc ∑ i : Fin D, ‖x i - center k i‖ ^ 2
          ≤ ∑ _i : Fin D, ((m : ℝ) / 2) ^ 2 := by
            apply Finset.sum_le_sum; intro i _
            rw [Real.norm_eq_abs, sq_abs]
            have hi := hx i
            have hab : |x i - center k i| ≤ (m : ℝ) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
            nlinarith [abs_nonneg (x i - center k i), sq_abs (x i - center k i)]
        _ = (D : ℝ) * ((m : ℝ) / 2) ^ 2 := by simp
    calc Real.sqrt (∑ i : Fin D, ‖x i - center k i‖ ^ 2)
        ≤ Real.sqrt ((D : ℝ) * ((m : ℝ) / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt D * ((m : ℝ) / 2) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg D), Real.sqrt_sq (by positivity)]
      _ = (m : ℝ) * Real.sqrt D / 2 := by ring
  let U : Set (EuclideanSpace ℝ (Fin D)) := ⋃ k ∈ hSk_fin.toFinset, Q k
  have hU_vol : volume U = ENNReal.ofReal ((S_k.ncard : ℝ) * (m : ℝ) ^ D) * volume (unitCube D) := by
    rw [measure_biUnion_finset hQ_disj (fun k _ => hQ_meas k)]
    simp_rw [hQ_vol]
    rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card S_k hSk_fin]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
  have hrad_strict : (m : ℝ) * Real.sqrt D / 2 < (m : ℝ) * Real.sqrt D := by linarith
  -- Upper inclusion: U ⊆ Ω ∪ thickening (m√D) (frontier Ω)
  have hU_sub : U ⊆ Ω ∪ Metric.thickening ((m : ℝ) * Real.sqrt D) (frontier Ω) := by
    intro x hx
    simp only [U, Set.mem_iUnion] at hx
    obtain ⟨k, hk, hxQ⟩ := hx
    by_cases hxΩ : x ∈ Ω
    · exact Or.inl hxΩ
    · right
      have hck : center k ∈ Ω := hSk_fin.mem_toFinset.mp hk
      obtain ⟨w, hwfr, _, hdw⟩ := segment_meets_frontier hck hxΩ
      rw [Metric.mem_thickening_iff]
      exact ⟨w, hwfr, lt_of_le_of_lt (hdw.trans (hQ_dist k x hxQ)) hrad_strict⟩
  -- Lower inclusion: Ω ⊆ U ∪ thickening (m√D) (frontier Ω)
  have hΩ_sub : Ω ⊆ U ∪ Metric.thickening ((m : ℝ) * Real.sqrt D) (frontier Ω) := by
    intro x hxΩ
    let k : Fin D → ℤ := fun i => Int.floor ((x i - (a0 i : ℝ)) / (m : ℝ) + 1 / 2)
    have hxQ : x ∈ Q k := by
      intro i
      have hc : center k i = (m : ℝ) * (k i : ℝ) + (a0 i : ℝ) := by simp [center, intPoint]
      rw [hc]
      have hfl1 : (k i : ℝ) ≤ (x i - (a0 i : ℝ)) / (m : ℝ) + 1 / 2 := Int.floor_le _
      have hfl2 : (x i - (a0 i : ℝ)) / (m : ℝ) + 1 / 2 < (k i : ℝ) + 1 := Int.lt_floor_add_one _
      have h1 : (m : ℝ) * (k i : ℝ) ≤ (x i - (a0 i : ℝ)) + (m : ℝ) / 2 := by
        have := mul_le_mul_of_nonneg_left hfl1 (le_of_lt hm_pos)
        rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hm_pos)] at this
        linarith
      have h2 : (x i - (a0 i : ℝ)) + (m : ℝ) / 2 < (m : ℝ) * ((k i : ℝ) + 1) := by
        have := mul_lt_mul_of_pos_left hfl2 hm_pos
        rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hm_pos)] at this
        linarith
      constructor <;> linarith
    by_cases hck : center k ∈ Ω
    · left
      simp only [U, Set.mem_iUnion]
      exact ⟨k, hSk_fin.mem_toFinset.mpr hck, hxQ⟩
    · right
      obtain ⟨w, hwfr, hdw, _⟩ := segment_meets_frontier hxΩ hck
      rw [Metric.mem_thickening_iff]
      exact ⟨w, hwfr, lt_of_le_of_lt (hdw.trans (hQ_dist k x hxQ)) hrad_strict⟩
  -- Take volumes and apply gauss_bound_explicit
  have hgauss := gauss_bound_explicit D hΩ hr_pos hRad
  have hvol_lt : volume Ω < ⊤ := volume_lt_top_of_isConvexBody hΩ
  have hRtop : inradius Ω < ⊤ := inradius_lt_top hD hΩ
  have hRpos : 0 < inradius Ω := lt_of_le_of_lt bot_le hRad
  have hthick_lt : volume (Metric.thickening ((m : ℝ) * Real.sqrt D) (frontier Ω)) < ⊤ := by
    refine lt_of_le_of_lt hgauss ?_
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.div_lt_top ENNReal.ofReal_ne_top (ne_of_gt hRpos))) hvol_lt
  have hU_le : volume U ≤ volume Ω + volume (Metric.thickening ((m : ℝ) * Real.sqrt D) (frontier Ω)) :=
    (measure_mono hU_sub).trans (measure_union_le _ _)
  have hΩ_le : volume Ω ≤ volume U + volume (Metric.thickening ((m : ℝ) * Real.sqrt D) (frontier Ω)) :=
    (measure_mono hΩ_sub).trans (measure_union_le _ _)
  have hU_r : (volume U).toReal ≤ (volume Ω).toReal +
      (volume (Metric.thickening ((m : ℝ) * Real.sqrt D) (frontier Ω))).toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ne_of_lt hvol_lt, ne_of_lt hthick_lt⟩) hU_le
    rwa [ENNReal.toReal_add (ne_of_lt hvol_lt) (ne_of_lt hthick_lt)] at this
  have hΩ_r : (volume Ω).toReal ≤ (volume U).toReal +
      (volume (Metric.thickening ((m : ℝ) * Real.sqrt D) (frontier Ω))).toReal := by
    have hU_ne : volume U ≠ ⊤ := by
      rw [hU_vol]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt (volume_unitCube_lt_top D))
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hU_ne, ne_of_lt hthick_lt⟩) hΩ_le
    rwa [ENNReal.toReal_add hU_ne (ne_of_lt hthick_lt)] at this
  have hQ0_pos : 0 < (volume (unitCube D)).toReal :=
    ENNReal.toReal_pos (ne_of_gt (volume_unitCube_pos D)) (ne_of_lt (volume_unitCube_lt_top D))
  have hU_val : (volume U).toReal = (S_coset.ncard : ℝ) * (m : ℝ) ^ D * (volume (unitCube D)).toReal := by
    rw [hbij, hU_vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hthick_r : (volume (Metric.thickening ((m : ℝ) * Real.sqrt D) (frontier Ω))).toReal ≤
      (D : ℝ) * (2 : ℝ) ^ D * Real.sqrt D *
        (ENNReal.ofReal (m : ℝ) / inradius Ω).toReal * (volume Ω).toReal := by
    have hRHS_ne : ENNReal.ofReal ((D : ℝ) * (2 : ℝ) ^ D) *
        (ENNReal.ofReal ((m : ℝ) * Real.sqrt D) / inradius Ω) * volume Ω ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.div_ne_top ENNReal.ofReal_ne_top (ne_of_gt hRpos))) (ne_of_lt hvol_lt)
    have hto := ENNReal.toReal_mono hRHS_ne hgauss
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.ofReal_mul (le_of_lt hm_pos), ENNReal.mul_div_right_comm,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hsqrt_pos)] at hto
    linarith
  rw [hU_val] at hU_r hΩ_r
  have habs_mul : |(S_coset.ncard : ℝ) * (m : ℝ) ^ D * (volume (unitCube D)).toReal - (volume Ω).toReal| ≤
      (D : ℝ) * (2 : ℝ) ^ D * Real.sqrt D *
        (ENNReal.ofReal (m : ℝ) / inradius Ω).toReal * (volume Ω).toReal :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiv := div_le_div_of_nonneg_right habs_mul (le_of_lt hQ0_pos)
  have hQne : (volume (unitCube D)).toReal ≠ 0 := ne_of_gt hQ0_pos
  have hlhs : |(S_coset.ncard : ℝ) * (m : ℝ) ^ D * (volume (unitCube D)).toReal - (volume Ω).toReal| /
      (volume (unitCube D)).toReal =
      |(S_coset.ncard : ℝ) * (m : ℝ) ^ D - (volume Ω).toReal / (volume (unitCube D)).toReal| := by
    conv_lhs => arg 2; rw [← abs_of_pos hQ0_pos]
    rw [← abs_div, sub_div, mul_div_cancel_right₀ _ hQne]
  rw [hlhs, mul_div_assoc] at hdiv
  exact hdiv

-- Proof of claim_8 (Corollary C.2)
theorem prove_claim_8 : claim_8 := by
  intro D
  let B : ℝ := (D : ℝ) * (2 : ℝ) ^ D * Real.sqrt D
  let C_D : ℝ := max (4 * B + 2) (2 * Real.sqrt D + 2)
  let K : ℝ := 4 * B
  refine ⟨C_D, by positivity, K, by positivity, ?_⟩
  intro m hm a Ω hΩ hRad
  haveI : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRpos : 0 < inradius Ω :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hRad
  by_cases hD : D = 0
  · subst hD
    have hΩu : Ω = Set.univ := by
      obtain ⟨x, hx⟩ := nonempty_of_inradius_pos hRpos
      ext y
      have hyx : y = x := Subsingleton.elim y x
      simp [hyx, hx]
    have hS1 : {z : Fin 0 → ℤ | intPoint z ∈ Ω ∧ ∀ i, (z i : ZMod m) = a i} = Set.univ := by
      ext z; simp [hΩu]
    have hS2 : latPts Ω = Set.univ := by
      ext z; simp [latPts, hΩu]
    rw [hS1, hS2]
    have hcard : (Set.univ : Set (Fin 0 → ℤ)).ncard = 1 := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_unique]
    rw [hcard]
    simp only [Nat.cast_one, div_one, pow_zero, inv_one, sub_self, abs_zero]
    positivity
  have hDpos : 0 < D := Nat.pos_of_ne_zero hD
  have hRtop : inradius Ω < ⊤ := inradius_lt_top hDpos hΩ
  set R : ℝ := (inradius Ω).toReal
  have hR_real_pos : 0 < R := ENNReal.toReal_pos (ne_of_gt hRpos) (ne_of_lt hRtop)
  have hR_of : ENNReal.ofReal R = inradius Ω := ENNReal.ofReal_toReal (ne_of_lt hRtop)
  have hCR_le : C_D * (m : ℝ) ≤ R := by
    rw [← hR_of] at hRad
    exact (ENNReal.ofReal_le_ofReal_iff (le_of_lt hR_real_pos)).mp hRad
  have hCD_ge1 : 4 * B + 2 ≤ C_D := le_max_left _ _
  have hCD_ge2 : 2 * Real.sqrt D + 2 ≤ C_D := le_max_right _ _
  have hmRad : ENNReal.ofReal ((m : ℝ) * Real.sqrt D) < inradius Ω := by
    rw [← hR_of]
    apply (ENNReal.ofReal_lt_ofReal_iff hR_real_pos).mpr
    have : (m : ℝ) * Real.sqrt D < C_D * (m : ℝ) := by
      have : Real.sqrt D < C_D := by
        have : 0 ≤ Real.sqrt D := Real.sqrt_nonneg _
        linarith
      nlinarith
    linarith
  have h1Rad : ENNReal.ofReal (((1 : ℕ) : ℝ) * Real.sqrt D) < inradius Ω := by
    refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hmRad
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have : 0 ≤ Real.sqrt D := Real.sqrt_nonneg _
    simp only [Nat.cast_one]; nlinarith
  let a_int : Fin D → ℤ := fun i => ((a i).val : ℤ)
  have ha_mod : ∀ i, (a_int i : ZMod m) = a i := by
    intro i; simp [a_int, ZMod.natCast_zmod_val]
  have hba := lattice_count_coset_bound hDpos hΩ hm a_int hmRad
  have hb1 := lattice_count_coset_bound hDpos hΩ (le_refl 1) (fun _ => (0 : ℤ)) h1Rad
  have hset_a : {z : Fin D → ℤ | intPoint z ∈ Ω ∧ ∀ i, (z i : ZMod m) = (a_int i : ZMod m)} =
      {z : Fin D → ℤ | intPoint z ∈ Ω ∧ ∀ i, (z i : ZMod m) = a i} := by
    ext z; simp [ha_mod]
  have hset_1 : {z : Fin D → ℤ | intPoint z ∈ Ω ∧ ∀ i, (z i : ZMod 1) = ((0 : ℤ) : ZMod 1)} = latPts Ω := by
    ext z
    simp only [Set.mem_setOf_eq, latPts, and_iff_left_iff_imp]
    intro _ i; exact Subsingleton.elim _ _
  rw [hset_a] at hba
  rw [hset_1] at hb1
  simp only [Nat.cast_one, one_pow, mul_one] at hb1
  set Na : ℝ := (({z : Fin D → ℤ | intPoint z ∈ Ω ∧ ∀ i, (z i : ZMod m) = a i}).ncard : ℝ)
  set Ntot : ℝ := ((latPts Ω).ncard : ℝ)
  set V : ℝ := (volume Ω).toReal / (volume (unitCube D)).toReal
  set err : ℝ := (ENNReal.ofReal (m : ℝ) / inradius Ω).toReal
  have herr_eq : err = (m : ℝ) / R := by
    simp only [err, ← hR_of, ← ENNReal.ofReal_div_of_pos hR_real_pos]
    exact ENNReal.toReal_ofReal (by positivity)
  have herr1_le : (ENNReal.ofReal (1 : ℝ) / inradius Ω).toReal ≤ err := by
    have h1eq : (ENNReal.ofReal (1 : ℝ) / inradius Ω).toReal = 1 / R := by
      rw [← hR_of, ← ENNReal.ofReal_div_of_pos hR_real_pos, ENNReal.toReal_ofReal (by positivity)]
    rw [h1eq, herr_eq]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact div_le_div_of_nonneg_right hm1 (le_of_lt hR_real_pos)
  have hV_pos : 0 < V :=
    div_pos (ENNReal.toReal_pos (ne_of_gt (volume_pos_of_inradius_pos hRpos)) (ne_of_lt (volume_lt_top_of_isConvexBody hΩ)))
      (ENNReal.toReal_pos (ne_of_gt (volume_unitCube_pos D)) (ne_of_lt (volume_unitCube_lt_top D)))
  have hB_nn : 0 ≤ B := by positivity
  have herr_le : err ≤ 1 / C_D := by
    rw [herr_eq, div_le_div_iff₀ hR_real_pos (by positivity)]
    linarith
  have hBerr_le : B * err ≤ 1 / 4 := by
    have h1 : B * err ≤ B * (1 / C_D) := mul_le_mul_of_nonneg_left herr_le hB_nn
    have h2 : B * (1 / C_D) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hb1' : |Ntot - V| ≤ B * err * V := by
    calc |Ntot - V| ≤ B * (ENNReal.ofReal 1 / inradius Ω).toReal * V := hb1
      _ ≤ B * err * V := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hV_pos)
          exact mul_le_mul_of_nonneg_left herr1_le hB_nn
  have hNtot_ge : (3 / 4 : ℝ) * V ≤ Ntot := by
    have := (abs_le.mp hb1').1
    nlinarith
  have hNtot_pos : 0 < Ntot := by linarith
  have hmD_pos : 0 < (m : ℝ) ^ D := pow_pos hm_pos D
  have hdiff_eq : Na / Ntot - ((m : ℝ) ^ D)⁻¹ = (Na * (m : ℝ) ^ D - Ntot) / (Ntot * (m : ℝ) ^ D) := by
    field_simp
  rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hNtot_pos hmD_pos)]
  have hnum : |Na * (m : ℝ) ^ D - Ntot| ≤ 2 * B * err * V := by
    calc |Na * (m : ℝ) ^ D - Ntot|
        = |(Na * (m : ℝ) ^ D - V) + (V - Ntot)| := by ring_nf
      _ ≤ |Na * (m : ℝ) ^ D - V| + |V - Ntot| := abs_add_le _ _
      _ = |Na * (m : ℝ) ^ D - V| + |Ntot - V| := by rw [abs_sub_comm V Ntot]
      _ ≤ B * err * V + B * err * V := add_le_add hba hb1'
      _ = 2 * B * err * V := by ring
  calc |Na * (m : ℝ) ^ D - Ntot| / (Ntot * (m : ℝ) ^ D)
      ≤ (2 * B * err * V) / (Ntot * (m : ℝ) ^ D) :=
        div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hNtot_pos hmD_pos))
    _ ≤ (2 * B * err * V) / (((3 / 4 : ℝ) * V) * (m : ℝ) ^ D) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hNtot_ge (le_of_lt hmD_pos)
    _ ≤ (4 * B) * err * ((m : ℝ) ^ D)⁻¹ := by
        rw [div_eq_mul_inv, mul_inv, mul_inv]
        have hVne : V ≠ 0 := ne_of_gt hV_pos
        have hmne : (m : ℝ) ^ D ≠ 0 := ne_of_gt hmD_pos
        have hval : 2 * B * err * V * ((3 / 4 : ℝ)⁻¹ * V⁻¹ * ((m : ℝ) ^ D)⁻¹) =
            (8 / 3 : ℝ) * B * err * ((m : ℝ) ^ D)⁻¹ := by field_simp; ring
        rw [hval]
        have herr_nn : 0 ≤ err := ENNReal.toReal_nonneg
        have hminv_nn : 0 ≤ ((m : ℝ) ^ D)⁻¹ := inv_nonneg.mpr (le_of_lt hmD_pos)
        have hprod_nn : 0 ≤ B * err * ((m : ℝ) ^ D)⁻¹ := mul_nonneg (mul_nonneg hB_nn herr_nn) hminv_nn
        linarith

-- Proof of claim_9 (Corollary C.3)
theorem prove_claim_9 : claim_9 := by
  intro D
  obtain ⟨C_D, hCD_pos, K, hK_nn, hC2⟩ := prove_claim_8 D
  refine ⟨C_D, hCD_pos, K, hK_nn, ?_⟩
  intro m hm f hf_nn hf_per Ω hΩ hRad
  haveI : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfin : (latPts Ω).Finite := latPts_finite hΩ.2.1
  let S : Finset (Fin D → ℤ) := hfin.toFinset
  have hfinsum : (∑ᶠ z : Fin D → ℤ, if intPoint z ∈ Ω then f z else 0) = ∑ z ∈ S, f z := by
    have hsupp : Function.support (fun z : Fin D → ℤ => if intPoint z ∈ Ω then f z else 0) ⊆ (S : Set (Fin D → ℤ)) := by
      intro z hz
      rw [Function.mem_support] at hz
      by_contra hnot
      have hnotΩ : intPoint z ∉ Ω := by simpa [S, latPts] using hnot
      simp [hnotΩ] at hz
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    apply Finset.sum_congr rfl; intro z hz
    have hzΩ : intPoint z ∈ Ω := hfin.mem_toFinset.mp hz
    simp [hzΩ]
  rw [hfinsum]
  let rep : (Fin D → ZMod m) → (Fin D → ℤ) := fun y i => ((y i).val : ℤ)
  have hf_eq : ∀ (z : Fin D → ℤ) (y : Fin D → ZMod m),
      (∀ i, (z i : ZMod m) = y i) → f z = f (rep y) := by
    intro z y hzy
    let k : Fin D → ℤ := fun i => (z i - rep y i) / (m : ℤ)
    have hz_eq : z = fun i => rep y i + (m : ℤ) * k i := by
      funext i
      have hdvd : (m : ℤ) ∣ (z i - rep y i) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hzy i]
        simp [rep, ZMod.natCast_zmod_val]
      have := Int.mul_ediv_cancel' hdvd
      simp only [k]; linarith
    conv_lhs => rw [hz_eq]
    exact hf_per (rep y) k
  -- Partition S by residue class mod m
  have hpart : ∑ z ∈ S, f z =
      ∑ y : Fin D → ZMod m,
        f (rep y) * (({z : Fin D → ℤ | intPoint z ∈ Ω ∧ ∀ i, (z i : ZMod m) = y i}).ncard : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun z : Fin D → ℤ => fun i : Fin D => (z i : ZMod m))
      (t := (Finset.univ : Finset (Fin D → ZMod m))) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro y _
    have hconst : ∑ z ∈ S.filter (fun z => (fun i => (z i : ZMod m)) = y), f z =
        ∑ _z ∈ S.filter (fun z => (fun i => (z i : ZMod m)) = y), f (rep y) := by
      apply Finset.sum_congr rfl; intro z hz
      rw [Finset.mem_filter] at hz
      exact hf_eq z y (fun i => congrFun hz.2 i)
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hset_eq : ({z : Fin D → ℤ | intPoint z ∈ Ω ∧ ∀ i, (z i : ZMod m) = y i}) =
        ↑(S.filter (fun z => (fun i => (z i : ZMod m)) = y)) := by
      ext z
      simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, S, Set.Finite.mem_toFinset, latPts]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, funext h2⟩, fun ⟨h1, h2⟩ => ⟨h1, fun i => congrFun h2 i⟩⟩
    rw [hset_eq, Set.ncard_coe_finset]
  rw [hpart, Finset.sum_div, Finset.sum_div]
  change |∑ y : Fin D → ZMod m,
        f (rep y) * (({z : Fin D → ℤ | intPoint z ∈ Ω ∧ ∀ i, (z i : ZMod m) = y i}).ncard : ℝ) / ((latPts Ω).ncard : ℝ) -
      ∑ y : Fin D → ZMod m, f (rep y) / ((m : ℝ) ^ D)| ≤
    K * (ENNReal.ofReal (m : ℝ) / inradius Ω).toReal *
      ∑ y : Fin D → ZMod m, f (rep y) / ((m : ℝ) ^ D)
  simp_rw [div_eq_mul_inv (f (rep _)) ((m : ℝ) ^ D)]
  rw [← Finset.sum_sub_distrib]
  calc |∑ y : Fin D → ZMod m,
        (f (rep y) * (({z : Fin D → ℤ | intPoint z ∈ Ω ∧ ∀ i, (z i : ZMod m) = y i}).ncard : ℝ) / ((latPts Ω).ncard : ℝ) -
         f (rep y) * ((m : ℝ) ^ D)⁻¹)|
      ≤ ∑ y : Fin D → ZMod m,
        |f (rep y) * (({z : Fin D → ℤ | intPoint z ∈ Ω ∧ ∀ i, (z i : ZMod m) = y i}).ncard : ℝ) / ((latPts Ω).ncard : ℝ) -
         f (rep y) * ((m : ℝ) ^ D)⁻¹| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y : Fin D → ZMod m,
        f (rep y) * |(({z : Fin D → ℤ | intPoint z ∈ Ω ∧ ∀ i, (z i : ZMod m) = y i}).ncard : ℝ) / ((latPts Ω).ncard : ℝ) -
          ((m : ℝ) ^ D)⁻¹| := by
        apply Finset.sum_congr rfl; intro y _
        rw [mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg (hf_nn (rep y))]
    _ ≤ ∑ y : Fin D → ZMod m,
        f (rep y) * (K * (ENNReal.ofReal (m : ℝ) / inradius Ω).toReal * ((m : ℝ) ^ D)⁻¹) := by
        apply Finset.sum_le_sum; intro y _
        exact mul_le_mul_of_nonneg_left (hC2 m hm y Ω hΩ hRad) (hf_nn (rep y))
    _ = K * (ENNReal.ofReal (m : ℝ) / inradius Ω).toReal *
        ∑ y : Fin D → ZMod m, f (rep y) * ((m : ℝ) ^ D)⁻¹ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _; ring

-- Proof of claim_10 (Lemma C.4)
theorem prove_claim_10 : claim_10 := by
  intro D
  let B : ℝ := (D : ℝ) * (2 : ℝ) ^ D * Real.sqrt D
  let C_D : ℝ := max (4 * B + 2) (4 * Real.sqrt D + 4)
  let K : ℝ := 2 * (4 * (1 + Real.sqrt D)) ^ D
  have hCD_gt1 : 1 < C_D := by
    have : 4 * Real.sqrt D + 4 ≤ C_D := le_max_right _ _
    have : 0 ≤ Real.sqrt D := Real.sqrt_nonneg _
    linarith
  refine ⟨C_D, hCD_gt1, K, by positivity, ?_⟩
  intro Ω hΩ hRad f hf_nn
  have hRpos : 0 < inradius Ω := lt_of_le_of_lt bot_le hRad
  by_cases hD : D = 0
  · subst hD
    have hΩu : Ω = Set.univ := by
      obtain ⟨x, hx⟩ := nonempty_of_inradius_pos hRpos
      ext y
      have hyx : y = x := Subsingleton.elim y x
      simp [hyx, hx]
    have hlat : latPts Ω = Set.univ := by ext z; simp [latPts, hΩu]
    have hcube : ∀ y : Fin 0 → ℝ, cubeLatPts y (inradius Ω) = Set.univ := by
      intro y; ext z; simp [cubeLatPts]
    have hcard : (Set.univ : Set (Fin 0 → ℤ)).ncard = 1 := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_unique]
    have hL_eq : (∑' z : latPts Ω, ENNReal.ofReal (f z.1)) / ((latPts Ω).ncard : ENNReal) =
        ∑' z : (Set.univ : Set (Fin 0 → ℤ)), ENNReal.ofReal (f z.1) := by
      rw [hlat, hcard]; simp
    have hR_eq : (⨆ y : Fin 0 → ℝ, (∑' z : cubeLatPts y (inradius Ω), ENNReal.ofReal (f z.1)) /
          ((cubeLatPts y (inradius Ω)).ncard : ENNReal)) =
        ⨆ _y : Fin 0 → ℝ, ∑' z : (Set.univ : Set (Fin 0 → ℤ)), ENNReal.ofReal (f z.1) := by
      congr 1; funext y; rw [hcube y, hcard]; simp
    rw [hL_eq, hR_eq]
    have hK_ge : (1 : ENNReal) ≤ ENNReal.ofReal K := by
      have : (1 : ℝ) ≤ K := by simp [K]
      exact le_trans (by simp) (ENNReal.ofReal_le_ofReal this)
    have hle_sup : (∑' z : (Set.univ : Set (Fin 0 → ℤ)), ENNReal.ofReal (f z.1)) ≤
        ⨆ y : Fin 0 → ℝ, ∑' z : (Set.univ : Set (Fin 0 → ℤ)), ENNReal.ofReal (f z.1) :=
      le_iSup (fun _ : Fin 0 → ℝ => ∑' z : (Set.univ : Set (Fin 0 → ℤ)), ENNReal.ofReal (f z.1)) (fun i => Fin.elim0 i)
    calc (∑' z : (Set.univ : Set (Fin 0 → ℤ)), ENNReal.ofReal (f z.1))
        = 1 * (∑' z : (Set.univ : Set (Fin 0 → ℤ)), ENNReal.ofReal (f z.1)) := (one_mul _).symm
      _ ≤ ENNReal.ofReal K * ⨆ y : Fin 0 → ℝ, ∑' z : (Set.univ : Set (Fin 0 → ℤ)), ENNReal.ofReal (f z.1) :=
          mul_le_mul' hK_ge hle_sup
  have hDpos : 0 < D := Nat.pos_of_ne_zero hD
  have hRtop : inradius Ω < ⊤ := inradius_lt_top hDpos hΩ
  set R : ℝ := (inradius Ω).toReal
  have hR_real_pos : 0 < R := ENNReal.toReal_pos (ne_of_gt hRpos) (ne_of_lt hRtop)
  have hR_of : ENNReal.ofReal R = inradius Ω := ENNReal.ofReal_toReal (ne_of_lt hRtop)
  have hCD_lt_R : C_D < R := by
    rw [← hR_of] at hRad
    exact (ENNReal.ofReal_lt_ofReal_iff hR_real_pos).mp hRad
  have hCD_ge1 : 4 * B + 2 ≤ C_D := le_max_left _ _
  have hCD_ge2 : 4 * Real.sqrt D + 4 ≤ C_D := le_max_right _ _
  have hR_gt4 : 4 < R := by
    have : 0 ≤ Real.sqrt D := Real.sqrt_nonneg _
    linarith
  -- Step 1: Gauss lower bound on |latPts Ω| relative to volume Ω
  have h1Rad : ENNReal.ofReal (((1 : ℕ) : ℝ) * Real.sqrt D) < inradius Ω := by
    rw [← hR_of]
    apply (ENNReal.ofReal_lt_ofReal_iff hR_real_pos).mpr
    have : 0 ≤ Real.sqrt D := Real.sqrt_nonneg _
    simp only [Nat.cast_one, one_mul]; linarith
  have hb1 := lattice_count_coset_bound hDpos hΩ (le_refl 1) (fun _ => (0 : ℤ)) h1Rad
  have hset_1 : {z : Fin D → ℤ | intPoint z ∈ Ω ∧ ∀ i, (z i : ZMod 1) = ((0 : ℤ) : ZMod 1)} = latPts Ω := by
    ext z
    simp only [Set.mem_setOf_eq, latPts, and_iff_left_iff_imp]
    intro _ i; exact Subsingleton.elim _ _
  rw [hset_1] at hb1
  simp only [Nat.cast_one, one_pow, mul_one] at hb1
  have hQ0_pos : 0 < (volume (unitCube D)).toReal :=
    ENNReal.toReal_pos (ne_of_gt (volume_unitCube_pos D)) (ne_of_lt (volume_unitCube_lt_top D))
  have hV_pos : 0 < (volume Ω).toReal / (volume (unitCube D)).toReal :=
    div_pos (ENNReal.toReal_pos (ne_of_gt (volume_pos_of_inradius_pos hRpos)) (ne_of_lt (volume_lt_top_of_isConvexBody hΩ))) hQ0_pos
  have hvol_lt : volume Ω < ⊤ := volume_lt_top_of_isConvexBody hΩ
  have hBerr : B * (ENNReal.ofReal (1 : ℝ) / inradius Ω).toReal ≤ 1 / 4 := by
    have heq : (ENNReal.ofReal (1 : ℝ) / inradius Ω).toReal = 1 / R := by
      rw [← hR_of, ← ENNReal.ofReal_div_of_pos hR_real_pos, ENNReal.toReal_ofReal (by positivity)]
    rw [heq, mul_one_div, div_le_iff₀ hR_real_pos]
    have hB_nn : 0 ≤ B := by positivity
    linarith
  have hV_le_2N : (volume Ω).toReal / (volume (unitCube D)).toReal ≤ 2 * ((latPts Ω).ncard : ℝ) := by
    have hlow := (abs_le.mp hb1).1
    nlinarith
  have hN_pos : 0 < (latPts Ω).ncard := by
    have : (0 : ℝ) < ((latPts Ω).ncard : ℝ) := by linarith
    exact_mod_cast this
  have hvol_le_2N : volume Ω ≤ ENNReal.ofReal 2 * ((latPts Ω).ncard : ENNReal) * volume (unitCube D) := by
    have hV_mul : (volume Ω).toReal ≤ 2 * ((latPts Ω).ncard : ℝ) * (volume (unitCube D)).toReal := by
      rwa [div_le_iff₀ hQ0_pos] at hV_le_2N
    rw [← ENNReal.ofReal_toReal (ne_of_lt hvol_lt), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_toReal (ne_of_lt (volume_unitCube_lt_top D)),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hV_mul
  -- Step 2: Maximal R-separated subset T of S_lat = (latPts Ω).toFinset
  have hfin : (latPts Ω).Finite := latPts_finite hΩ.2.1
  let S_lat : Finset (Fin D → ℤ) := hfin.toFinset
  let IsSep : Finset (Fin D → ℤ) → Prop := fun T =>
    ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ∃ i : Fin D, R < |(u i : ℝ) - (v i : ℝ)|
  let Cands : Finset (Finset (Fin D → ℤ)) := S_lat.powerset.filter IsSep
  have hCands_ne : Cands.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro u hu; exact absurd hu (Finset.notMem_empty _)
  obtain ⟨T, hT_mem, hT_max⟩ := Finset.exists_max_image Cands Finset.card hCands_ne
  rw [Finset.mem_filter, Finset.mem_powerset] at hT_mem
  obtain ⟨hT_sub, hT_sep⟩ := hT_mem
  -- Covering property: every z ∈ S_lat is within ℓ^∞ distance ≤ R of some u ∈ T
  have hcover : ∀ z ∈ S_lat, ∃ u ∈ T, z ∈ cubeLatPts (fun i => (u i : ℝ)) (inradius Ω) := by
    intro z hz
    by_contra hno
    push_neg at hno
    have hz_not_T : z ∉ T := by
      intro hzT
      apply hno z hzT
      intro i; simp
    have hsep_ins : IsSep (insert z T) := by
      intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | huT <;> rcases Finset.mem_insert.mp hv with rfl | hvT
      · exact absurd rfl huv
      · have := hno v hvT
        simp only [cubeLatPts, Set.mem_setOf_eq, not_forall, not_le] at this
        obtain ⟨i, hi⟩ := this
        rw [← hR_of] at hi
        exact ⟨i, (ENNReal.ofReal_lt_ofReal_iff (by
          have : 0 < ENNReal.ofReal |(u i : ℝ) - (v i : ℝ)| := lt_of_le_of_lt bot_le hi
          exact ENNReal.ofReal_pos.mp this)).mp hi⟩
      · have := hno u huT
        simp only [cubeLatPts, Set.mem_setOf_eq, not_forall, not_le] at this
        obtain ⟨i, hi⟩ := this
        rw [← hR_of] at hi
        have hlt := (ENNReal.ofReal_lt_ofReal_iff (by
          have : 0 < ENNReal.ofReal |(v i : ℝ) - (u i : ℝ)| := lt_of_le_of_lt bot_le hi
          exact ENNReal.ofReal_pos.mp this)).mp hi
        rw [abs_sub_comm] at hlt
        exact ⟨i, hlt⟩
      · exact hT_sep u huT v hvT huv
    have hins_mem : insert z T ∈ Cands :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hz hT_sub), hsep_ins⟩
    have hle := hT_max (insert z T) hins_mem
    rw [Finset.card_insert_of_notMem hz_not_T] at hle
    omega
  -- Step 3: Volume packing bound on T.card
  have h34_lt : ENNReal.ofReal (3 * R / 4) < inradius Ω := by
    rw [← hR_of]
    exact (ENNReal.ofReal_lt_ofReal_iff hR_real_pos).mpr (by linarith)
  obtain ⟨x₀, hx₀⟩ := exists_ball_of_lt_inradius h34_lt
  let Bbox : (Fin D → ℤ) → Set (EuclideanSpace ℝ (Fin D)) :=
    fun u => {w | ∀ i : Fin D, (u i : ℝ) - R / 2 ≤ w i ∧ w i < (u i : ℝ) + R / 2}
  have hB_meas : ∀ u, MeasurableSet (Bbox u) := fun u =>
    measurableSet_cube_euclidean (fun i => (u i : ℝ)) R
  have hB_vol : ∀ u, volume (Bbox u) = ENNReal.ofReal (R ^ D) * volume (unitCube D) := fun u =>
    volume_cube_euclidean (fun i => (u i : ℝ)) hR_real_pos
  have hB_disj : Set.PairwiseDisjoint (↑T : Set (Fin D → ℤ)) Bbox := by
    intro u hu v hv huv
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro w hwu hwv
    obtain ⟨i, hi⟩ := hT_sep u hu v hv huv
    have h1 := hwu i; have h2 := hwv i
    have hlt1 : (u i : ℝ) - (v i : ℝ) < R := by linarith
    have hlt2 : (v i : ℝ) - (u i : ℝ) < R := by linarith
    have hab : |(u i : ℝ) - (v i : ℝ)| < R := abs_lt.mpr ⟨by linarith, hlt1⟩
    linarith
  have hB_sub : (⋃ u ∈ T, Bbox u) ⊆ x₀ +ᵥ ((1 + Real.sqrt D) • ((-x₀) +ᵥ Ω)) := by
    intro w hw
    simp only [Set.mem_iUnion] at hw
    obtain ⟨u, huT, hwB⟩ := hw
    have huΩ : intPoint u ∈ Ω := hfin.mem_toFinset.mp (hT_sub huT)
    let S : Set (EuclideanSpace ℝ (Fin D)) := (-x₀) +ᵥ Ω
    have hconvS : Convex ℝ S := hΩ.2.2.vadd (-x₀)
    have hballS : Metric.ball (0 : EuclideanSpace ℝ (Fin D)) (3 * R / 4) ⊆ S := by
      intro y hy
      refine ⟨x₀ + y, hx₀ ?_, by simp⟩
      simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hdist_wu : ‖w - intPoint u‖ ≤ Real.sqrt D * (R / 2) := by
      rw [EuclideanSpace.norm_eq]
      have hsq : ∑ i : Fin D, ‖w i - (intPoint u) i‖ ^ 2 ≤ (D : ℝ) * (R / 2) ^ 2 := by
        calc ∑ i : Fin D, ‖w i - (intPoint u) i‖ ^ 2
            ≤ ∑ _i : Fin D, (R / 2) ^ 2 := by
              apply Finset.sum_le_sum; intro i _
              rw [Real.norm_eq_abs, sq_abs]
              have hi := hwB i
              have hab : |w i - (u i : ℝ)| ≤ R / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
              have hci : (intPoint u) i = (u i : ℝ) := by simp [intPoint]
              rw [hci]
              nlinarith [abs_nonneg (w i - (u i : ℝ)), sq_abs (w i - (u i : ℝ))]
          _ = (D : ℝ) * (R / 2) ^ 2 := by simp
      calc Real.sqrt (∑ i : Fin D, ‖w i - (intPoint u) i‖ ^ 2)
          ≤ Real.sqrt ((D : ℝ) * (R / 2) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt D * (R / 2) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg D), Real.sqrt_sq (by positivity)]
    let t := Real.sqrt D
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hDpos)
    have h1t_pos : 0 < 1 + t := by positivity
    let v := t⁻¹ • (w - intPoint u)
    have hvS : v ∈ S := by
      apply hballS
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt ht_pos))]
      calc t⁻¹ * ‖w - intPoint u‖
          ≤ t⁻¹ * (t * (R / 2)) := mul_le_mul_of_nonneg_left hdist_wu (inv_nonneg.mpr (le_of_lt ht_pos))
        _ = R / 2 := by rw [inv_mul_cancel_left₀ (ne_of_gt ht_pos)]
        _ < 3 * R / 4 := by linarith
    have huS : intPoint u - x₀ ∈ S := ⟨intPoint u, huΩ, by simp [vadd_eq_add, sub_eq_add_neg, add_comm]⟩
    have hw_scaled : (1 + t)⁻¹ • (w - x₀) ∈ S := by
      have hcomb : (1 + t)⁻¹ • (w - x₀) = (1 / (1 + t)) • (intPoint u - x₀) + (t / (1 + t)) • v := by
        simp only [v, smul_smul, smul_sub]
        have hcoef : (t / (1 + t)) * t⁻¹ = (1 + t)⁻¹ := by
          have := ne_of_gt ht_pos; have := ne_of_gt h1t_pos; field_simp
        rw [hcoef, one_div]
        abel
      rw [hcomb]
      apply hconvS huS hvS (by positivity) (by positivity)
      have := ne_of_gt h1t_pos; field_simp
    refine ⟨(1 + t) • ((1 + t)⁻¹ • (w - x₀)), ⟨(1 + t)⁻¹ • (w - x₀), hw_scaled, rfl⟩, ?_⟩
    dsimp only
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt h1t_pos), one_smul, vadd_eq_add]
    abel
  have hT_vol : (T.card : ENNReal) * ENNReal.ofReal (R ^ D) ≤
      ENNReal.ofReal ((1 + Real.sqrt D) ^ D) * (ENNReal.ofReal 2 * ((latPts Ω).ncard : ENNReal)) := by
    have h1 : (T.card : ENNReal) * ENNReal.ofReal (R ^ D) * volume (unitCube D) ≤
        ENNReal.ofReal ((1 + Real.sqrt D) ^ D) * (ENNReal.ofReal 2 * ((latPts Ω).ncard : ENNReal)) * volume (unitCube D) := by
      calc (T.card : ENNReal) * ENNReal.ofReal (R ^ D) * volume (unitCube D)
          = volume (⋃ u ∈ T, Bbox u) := by
              rw [measure_biUnion_finset hB_disj (fun u _ => hB_meas u)]
              simp_rw [hB_vol]
              rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ volume (x₀ +ᵥ ((1 + Real.sqrt D) • ((-x₀) +ᵥ Ω))) := measure_mono hB_sub
        _ = ENNReal.ofReal ((1 + Real.sqrt D) ^ D) * volume Ω := by
              rw [volume_vadd_euclidean, volume_smul_euclidean _ (by positivity), volume_vadd_euclidean]
        _ ≤ ENNReal.ofReal ((1 + Real.sqrt D) ^ D) *
              (ENNReal.ofReal 2 * ((latPts Ω).ncard : ENNReal) * volume (unitCube D)) := by
              gcongr
        _ = ENNReal.ofReal ((1 + Real.sqrt D) ^ D) * (ENNReal.ofReal 2 * ((latPts Ω).ncard : ENNReal)) * volume (unitCube D) := by
              ring
    have hmul : (T.card : ENNReal) * ENNReal.ofReal (R ^ D) * volume (unitCube D) * (volume (unitCube D))⁻¹ ≤
        ENNReal.ofReal ((1 + Real.sqrt D) ^ D) * (ENNReal.ofReal 2 * ((latPts Ω).ncard : ENNReal)) * volume (unitCube D) * (volume (unitCube D))⁻¹ := by
      gcongr
    rw [mul_assoc, ENNReal.mul_inv_cancel (ne_of_gt (volume_unitCube_pos D)) (ne_of_lt (volume_unitCube_lt_top D)), mul_one,
      mul_assoc, ENNReal.mul_inv_cancel (ne_of_gt (volume_unitCube_pos D)) (ne_of_lt (volume_unitCube_lt_top D)), mul_one] at hmul
    exact hmul
  -- Step 4: Bound cardinality of each cubeLatPts y (inradius Ω)
  have hcube_fin_card : ∀ y : Fin D → ℝ,
      (cubeLatPts y (inradius Ω)).Finite ∧
      ((cubeLatPts y (inradius Ω)).ncard : ENNReal) ≤ ENNReal.ofReal ((4 * R) ^ D) := by
    intro y
    let lo : Fin D → ℤ := fun i => Int.floor (y i - R)
    let hi : Fin D → ℤ := fun i => Int.ceil (y i + R)
    let boxF : Finset (Fin D → ℤ) := Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
    have hsub : cubeLatPts y (inradius Ω) ⊆ (boxF : Set (Fin D → ℤ)) := by
      intro z hz
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hzi := hz i
      rw [← hR_of] at hzi
      have hab : |(z i : ℝ) - y i| ≤ R :=
        (ENNReal.ofReal_le_ofReal_iff (le_of_lt hR_real_pos)).mp hzi
      have h1 := (abs_le.mp hab).1
      have h2 := (abs_le.mp hab).2
      have hlo : (lo i : ℝ) ≤ (z i : ℝ) := (Int.floor_le (y i - R)).trans (by linarith)
      have hhi : (z i : ℝ) ≤ (hi i : ℝ) := (by linarith : (z i : ℝ) ≤ y i + R).trans (Int.le_ceil _)
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    refine ⟨boxF.finite_toSet.subset hsub, ?_⟩
    have hncard_le : (cubeLatPts y (inradius Ω)).ncard ≤ boxF.card := by
      calc (cubeLatPts y (inradius Ω)).ncard
          ≤ (boxF : Set (Fin D → ℤ)).ncard := Set.ncard_le_ncard hsub boxF.finite_toSet
        _ = boxF.card := Set.ncard_coe_finset boxF
    have hbox_card : (boxF.card : ℝ) ≤ (4 * R) ^ D := by
      rw [Fintype.card_piFinset, Nat.cast_prod]
      calc ∏ i : Fin D, ((Finset.Icc (lo i) (hi i)).card : ℝ)
          ≤ ∏ _i : Fin D, (4 * R) := by
            apply Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _)
            intro i _
            rw [Int.card_Icc]
            have hlo_gt : y i - R - 1 < (lo i : ℝ) := Int.sub_one_lt_floor _
            have hhi_lt : (hi i : ℝ) < y i + R + 1 := Int.ceil_lt_add_one _
            have hdiff : ((hi i + 1 - lo i : ℤ) : ℝ) ≤ 4 * R := by
              push_cast; linarith
            have hnn : 0 ≤ hi i + 1 - lo i := by
              have : (0 : ℝ) < ((hi i + 1 - lo i : ℤ) : ℝ) := by
                have : (lo i : ℝ) ≤ y i - R := Int.floor_le _
                have : y i + R ≤ (hi i : ℝ) := Int.le_ceil _
                push_cast; linarith
              exact_mod_cast le_of_lt this
            have hcast : ((hi i + 1 - lo i).toNat : ℝ) = ((hi i + 1 - lo i : ℤ) : ℝ) := by
              rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
            rw [hcast]; exact hdiff
        _ = (4 * R) ^ D := by simp
    calc ((cubeLatPts y (inradius Ω)).ncard : ENNReal)
        ≤ (boxF.card : ENNReal) := Nat.cast_le.mpr hncard_le
      _ = ENNReal.ofReal (boxF.card : ℝ) := (ENNReal.ofReal_natCast _).symm
      _ ≤ ENNReal.ofReal ((4 * R) ^ D) := ENNReal.ofReal_le_ofReal hbox_card
  -- Step 5: Combine the covering bound!
  set M : ENNReal := ⨆ y : Fin D → ℝ,
    (∑' z : cubeLatPts y (inradius Ω), ENNReal.ofReal (f z.1)) /
      ((cubeLatPts y (inradius Ω)).ncard : ENNReal)
  have hsum_cover : (∑' z : latPts Ω, ENNReal.ofReal (f z.1)) ≤
      ∑ u ∈ T, ∑' z : cubeLatPts (fun i => (u i : ℝ)) (inradius Ω), ENNReal.ofReal (f z.1) := by
    have hLHS : (∑' z : latPts Ω, ENNReal.ofReal (f z.1)) = ∑ z ∈ S_lat, ENNReal.ofReal (f z) := by
      rw [tsum_subtype (latPts Ω) (fun z => ENNReal.ofReal (f z))]
      rw [tsum_eq_sum (s := S_lat)]
      · apply Finset.sum_congr rfl; intro z hz
        simp [Set.indicator_of_mem (hfin.mem_toFinset.mp hz)]
      · intro z hz
        have hnot : z ∉ latPts Ω := by simpa [S_lat] using hz
        simp [Set.indicator_of_notMem hnot]
    rw [hLHS]
    have hRHS : ∀ u ∈ T, (∑' z : cubeLatPts (fun i => (u i : ℝ)) (inradius Ω), ENNReal.ofReal (f z.1)) =
        ∑ z ∈ (hcube_fin_card (fun i => (u i : ℝ))).1.toFinset, ENNReal.ofReal (f z) := by
      intro u _
      have hfu := (hcube_fin_card (fun i => (u i : ℝ))).1
      rw [tsum_subtype (cubeLatPts (fun i => (u i : ℝ)) (inradius Ω)) (fun z => ENNReal.ofReal (f z))]
      rw [tsum_eq_sum (s := hfu.toFinset)]
      · apply Finset.sum_congr rfl; intro z hz
        simp [Set.indicator_of_mem (hfu.mem_toFinset.mp hz)]
      · intro z hz
        have hnot : z ∉ cubeLatPts (fun i => (u i : ℝ)) (inradius Ω) := by simpa using hz
        simp [Set.indicator_of_notMem hnot]
    have hsub_biUnion : S_lat ⊆ T.biUnion (fun u => (hcube_fin_card (fun i => (u i : ℝ))).1.toFinset) := by
      intro z hz
      obtain ⟨u, huT, hzu⟩ := hcover z hz
      exact Finset.mem_biUnion.mpr ⟨u, huT, (hcube_fin_card (fun i => (u i : ℝ))).1.mem_toFinset.mpr hzu⟩
    have hsum_biUnion : ∀ (U : Finset (Fin D → ℤ)) (g : (Fin D → ℤ) → Finset (Fin D → ℤ)),
        ∑ z ∈ U.biUnion g, ENNReal.ofReal (f z) ≤ ∑ u ∈ U, ∑ z ∈ g u, ENNReal.ofReal (f z) := by
      intro U g
      induction U using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        calc ∑ z ∈ g a ∪ s.biUnion g, ENNReal.ofReal (f z)
            ≤ ∑ z ∈ g a, ENNReal.ofReal (f z) + ∑ z ∈ s.biUnion g, ENNReal.ofReal (f z) := by
              rw [← Finset.sum_union_inter]
              exact le_self_add
          _ ≤ ∑ z ∈ g a, ENNReal.ofReal (f z) + ∑ u ∈ s, ∑ z ∈ g u, ENNReal.ofReal (f z) := by
              gcongr
    calc ∑ z ∈ S_lat, ENNReal.ofReal (f z)
        ≤ ∑ z ∈ T.biUnion (fun u => (hcube_fin_card (fun i => (u i : ℝ))).1.toFinset), ENNReal.ofReal (f z) :=
          Finset.sum_le_sum_of_subset hsub_biUnion
      _ ≤ ∑ u ∈ T, ∑ z ∈ (hcube_fin_card (fun i => (u i : ℝ))).1.toFinset, ENNReal.ofReal (f z) :=
          hsum_biUnion T (fun u => (hcube_fin_card (fun i => (u i : ℝ))).1.toFinset)
      _ = ∑ u ∈ T, ∑' z : cubeLatPts (fun i => (u i : ℝ)) (inradius Ω), ENNReal.ofReal (f z.1) := by
          apply Finset.sum_congr rfl; intro u hu; exact (hRHS u hu).symm
  have hterm_le : ∀ u ∈ T,
      (∑' z : cubeLatPts (fun i => (u i : ℝ)) (inradius Ω), ENNReal.ofReal (f z.1)) ≤
        ENNReal.ofReal ((4 * R) ^ D) * M := by
    intro u _
    let yu : Fin D → ℝ := fun i => (u i : ℝ)
    have hne : (cubeLatPts yu (inradius Ω)).Nonempty :=
      ⟨u, fun i => by simp [yu]⟩
    have hcard_pos : 0 < (cubeLatPts yu (inradius Ω)).ncard :=
      (Set.ncard_pos (hcube_fin_card yu).1).mpr hne
    have hcard_ne0 : ((cubeLatPts yu (inradius Ω)).ncard : ENNReal) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt hcard_pos)
    have hcard_netop : ((cubeLatPts yu (inradius Ω)).ncard : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hleM : (∑' z : cubeLatPts yu (inradius Ω), ENNReal.ofReal (f z.1)) /
        ((cubeLatPts yu (inradius Ω)).ncard : ENNReal) ≤ M :=
      le_iSup (fun y : Fin D → ℝ =>
        (∑' z : cubeLatPts y (inradius Ω), ENNReal.ofReal (f z.1)) /
          ((cubeLatPts y (inradius Ω)).ncard : ENNReal)) yu
    calc (∑' z : cubeLatPts yu (inradius Ω), ENNReal.ofReal (f z.1))
        = ((cubeLatPts yu (inradius Ω)).ncard : ENNReal) *
          ((∑' z : cubeLatPts yu (inradius Ω), ENNReal.ofReal (f z.1)) /
            ((cubeLatPts yu (inradius Ω)).ncard : ENNReal)) := by
            rw [mul_comm, ENNReal.div_mul_cancel hcard_ne0 hcard_netop]
      _ ≤ ENNReal.ofReal ((4 * R) ^ D) * M := mul_le_mul' (hcube_fin_card yu).2 hleM
  have htotal : (∑' z : latPts Ω, ENNReal.ofReal (f z.1)) ≤
      ENNReal.ofReal K * ((latPts Ω).ncard : ENNReal) * M := by
    have h4R : ENNReal.ofReal ((4 * R) ^ D) = ENNReal.ofReal ((4 : ℝ) ^ D) * ENNReal.ofReal (R ^ D) := by
      rw [mul_pow, ENNReal.ofReal_mul (by positivity)]
    have hK_eq : ENNReal.ofReal K =
        ENNReal.ofReal ((4 : ℝ) ^ D) * ENNReal.ofReal ((1 + Real.sqrt D) ^ D) * ENNReal.ofReal 2 := by
      simp only [K]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [mul_pow]; ring
    calc (∑' z : latPts Ω, ENNReal.ofReal (f z.1))
        ≤ ∑ u ∈ T, ∑' z : cubeLatPts (fun i => (u i : ℝ)) (inradius Ω), ENNReal.ofReal (f z.1) := hsum_cover
      _ ≤ ∑ _u ∈ T, ENNReal.ofReal ((4 * R) ^ D) * M := Finset.sum_le_sum hterm_le
      _ = (T.card : ENNReal) * ENNReal.ofReal ((4 * R) ^ D) * M := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ = ENNReal.ofReal ((4 : ℝ) ^ D) * ((T.card : ENNReal) * ENNReal.ofReal (R ^ D)) * M := by
            rw [h4R]; ring
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ D) *
          (ENNReal.ofReal ((1 + Real.sqrt D) ^ D) * (ENNReal.ofReal 2 * ((latPts Ω).ncard : ENNReal))) * M := by
            gcongr
      _ = ENNReal.ofReal K * ((latPts Ω).ncard : ENNReal) * M := by
            rw [hK_eq]; ring
  rw [ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr (ne_of_gt hN_pos)))
    (Or.inl (ENNReal.natCast_ne_top _))]
  calc (∑' z : latPts Ω, ENNReal.ofReal (f z.1))
      ≤ ENNReal.ofReal K * ((latPts Ω).ncard : ENNReal) * M := htotal
    _ = ENNReal.ofReal K * M * ((latPts Ω).ncard : ENNReal) := by ring

-- Shared definitions for Section 9 and Appendix D

def JointlyCoprime {R : Type*} [CommRing R] {J : ℕ} (P : Fin J → R) : Prop :=
  ∀ q : R, (∀ j : Fin J, q ∣ P j) → IsUnit q

def PairwiseCoprime {R : Type*} [CommRing R] {J : ℕ} (P : Fin J → R) : Prop :=
  ∀ i j : Fin J, i ≠ j → ∀ q : R, q ∣ P i → q ∣ P j → IsUnit q

noncomputable def modP (p : ℕ) {D : ℕ} (P : MvPolynomial (Fin D) ℤ) :
    MvPolynomial (Fin D) (ZMod p) :=
  MvPolynomial.map (Int.castRingHom (ZMod p)) P

noncomputable def localFactorSub (p : ℕ) [NeZero p] {D J : ℕ}
    (P : Fin J → MvPolynomial (Fin D) ℤ) (S : Finset (Fin J)) : ℝ :=
  (((Finset.univ : Finset (Fin D → ZMod p)).filter
      (fun x => ∀ j ∈ S, MvPolynomial.eval x (modP p (P j)) = 0)).card : ℝ) /
    ((p : ℝ) ^ D)

noncomputable def localFactor (p : ℕ) [NeZero p] {D J : ℕ}
    (P : Fin J → MvPolynomial (Fin D) ℤ) : ℝ :=
  localFactorSub p P Finset.univ

noncomputable def compLocalFactor (p : ℕ) [NeZero p] {D J : ℕ}
    (P : Fin J → MvPolynomial (Fin D) ℤ) : ℝ :=
  (((Finset.univ : Finset (Fin D → ZMod p)).filter
      (fun x => ∀ j : Fin J, MvPolynomial.eval x (modP p (P j)) ≠ 0)).card : ℝ) /
    ((p : ℝ) ^ D)

def IsLinearCoprimeIn {D : ℕ} (p : ℕ) (Q : MvPolynomial (Fin D) (ZMod p)) (i : Fin D) : Prop :=
  ∃ (P1 P0 : MvPolynomial {k : Fin D // k ≠ i} (ZMod p)),
    Q = MvPolynomial.rename Subtype.val P1 * MvPolynomial.X i +
        MvPolynomial.rename Subtype.val P0 ∧
    P1 ≠ 0 ∧
    ∀ q : MvPolynomial {k : Fin D // k ≠ i} (ZMod p), q ∣ P1 → q ∣ P0 → IsUnit q

def IsGoodPrime (p : ℕ) {D J : ℕ} (P : Fin J → MvPolynomial (Fin D) ℤ) : Prop :=
  PairwiseCoprime (fun j => modP p (P j)) ∧
  ∀ j : Fin J, ∃ i : Fin D, IsLinearCoprimeIn p (modP p (P j)) i

def IsTerriblePrime (p : ℕ) {D J : ℕ} (P : Fin J → MvPolynomial (Fin D) ℤ) : Prop :=
  ∃ j : Fin J, modP p (P j) = 0

noncomputable def evalLast {R : Type*} [CommRing R] {D : ℕ}
    (P : MvPolynomial (Fin (D + 1)) R) (x : R) : MvPolynomial (Fin D) R :=
  MvPolynomial.eval₂ MvPolynomial.C (Fin.lastCases (MvPolynomial.C x) MvPolynomial.X) P

-- Lemma 9.5 (Local estimates)
def claim_3 : Prop :=
  ∀ (D J d : ℕ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Fin J → MvPolynomial (Fin D) ℤ),
      (∀ j : Fin J, (P j).totalDegree ≤ d) →
    ∀ (p : ℕ) (hp : Nat.Prime p),
      haveI : NeZero p := ⟨hp.ne_zero⟩
    ∀ (S : Finset (Fin J)),
      (S.card = 0 → localFactorSub p P S = 1) ∧
      (1 ≤ S.card → ¬ IsTerriblePrime p P → localFactorSub p P S ≤ C / (p : ℝ)) ∧
      (S.card = 1 → IsGoodPrime p P → |localFactorSub p P S - 1 / (p : ℝ)| ≤ C / ((p : ℝ) ^ 2)) ∧
      (1 < S.card → IsGoodPrime p P → localFactorSub p P S ≤ C / ((p : ℝ) ^ 2)) ∧
      (IsTerriblePrime p P → compLocalFactor p P = 0) ∧
      (¬ IsTerriblePrime p P → |compLocalFactor p P - 1| ≤ C / (p : ℝ))

-- Lemma D.1 (Generic points of a one-dimensional polynomial, as printed over a ring R)
def claim_11 : Prop :=
  ∀ (R : Type) [CommRing R] (d : ℕ) (P : Polynomial R),
    P.natDegree ≤ d → P ≠ 0 →
    ∃ S : Finset R, S.card ≤ d ∧ ∀ x : R, x ∉ S → P.eval x ≠ 0

-- Corollary D.2 (Generic points of a multi-dimensional polynomial, as printed over a ring R)
def claim_12 : Prop :=
  ∀ (R : Type) [CommRing R] (D d : ℕ) (P : MvPolynomial (Fin (D + 1)) R),
    P.totalDegree ≤ d → P ≠ 0 →
    ∃ S : Finset R, S.card ≤ d ∧ ∀ x : R, x ∉ S → evalLast P x ≠ 0

-- Lemma D.3 (Baby Nullstellensatz, as printed over a ring R)
def claim_13 : Prop :=
  ∀ (R : Type) [CommRing R] (D d : ℕ) (P : MvPolynomial (Fin D) R),
    P.totalDegree ≤ d → P ≠ 0 →
  ∀ (A : Fin D → Finset R) (M : ℝ), 0 < M →
    (∀ i : Fin D, M ≤ ((A i).card : ℝ)) →
    (((Fintype.piFinset A).filter (fun x => MvPolynomial.eval x P = 0)).card : ℝ) /
      ((Fintype.piFinset A).card : ℝ) ≤ ((D : ℝ) * (d : ℝ)) / M

-- Lemma D.7 (Generic points of multiple polynomials, as printed over a UFD R)
def claim_14 : Prop :=
  ∀ (J d : ℕ), ∃ C : ℕ,
    ∀ (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
      (D : ℕ) (P : Fin J → MvPolynomial (Fin (D + 1)) R),
      (∀ j : Fin J, (P j).totalDegree ≤ d ∧ P j ≠ 0) →
      JointlyCoprime P →
      ∃ S : Finset R, S.card ≤ C ∧
        ∀ x : R, x ∉ S →
          (∀ j : Fin J, evalLast (P j) x ≠ 0) ∧
          JointlyCoprime (fun j => evalLast (P j) x)

-- Lemma D.8 (Second baby Nullstellensatz, as printed over a UFD R)
def claim_15 : Prop :=
  ∀ (D d J : ℕ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
      (P : Fin J → MvPolynomial (Fin D) R),
      (∀ j : Fin J, (P j).totalDegree ≤ d ∧ P j ≠ 0) →
      JointlyCoprime P →
    ∀ (A : Fin D → Finset R) (M : ℝ), 0 < M →
      (∀ i : Fin D, M ≤ ((A i).card : ℝ)) →
      |(((Fintype.piFinset A).filter (fun x =>
          (∀ j : Fin J, MvPolynomial.eval x (P j) ≠ 0) ∧
          JointlyCoprime (fun j => MvPolynomial.eval x (P j)))).card : ℝ) /
        ((Fintype.piFinset A).card : ℝ) - 1| ≤ C / M ∧
      (((Fintype.piFinset A).filter (fun x =>
          ∀ j : Fin J, MvPolynomial.eval x (P j) = 0)).card : ℝ) /
        ((Fintype.piFinset A).card : ℝ) ≤ C / (M ^ 2)

-- Lemma D.10 (Crude local bound, as printed)
def claim_16 : Prop :=
  ∀ (D d : ℕ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ (J : ℕ) (P : Fin J → MvPolynomial (Fin D) ℤ),
      (∀ j : Fin J, (P j).totalDegree ≤ d) →
    ∀ (p : ℕ) (hp : Nat.Prime p),
      haveI : NeZero p := ⟨hp.ne_zero⟩
      ((∀ j : Fin J, modP p (P j) = 0) → localFactor p P = 1) ∧
      ((∃ j : Fin J, modP p (P j) = 0) → compLocalFactor p P = 0) ∧
      ((∃ j : Fin J, ∃ c : ZMod p, c ≠ 0 ∧ modP p (P j) = MvPolynomial.C c) → localFactor p P = 0) ∧
      ((∃ j : Fin J, ¬ ∃ c : ZMod p, modP p (P j) = MvPolynomial.C c) → localFactor p P ≤ C / (p : ℝ)) ∧
      (JointlyCoprime (fun j => modP p (P j)) → localFactor p P ≤ C / ((p : ℝ) ^ 2))

-- Lemma D.11 (Linear case, as printed with 1 ≤ i ≤ d)
def claim_17 : Prop :=
  ∀ (D d : ℕ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : MvPolynomial (Fin D) ℤ),
      P.totalDegree ≤ d →
    ∀ (p : ℕ) (hp : Nat.Prime p),
      haveI : NeZero p := ⟨hp.ne_zero⟩
      (∃ i : Fin D, i.val + 1 ≤ d ∧ IsLinearCoprimeIn p (modP p P) i) →
      |localFactor p (fun _ : Fin 1 => P) - 1 / (p : ℝ)| ≤ C / ((p : ℝ) ^ 2)

-- =========================================================================
-- Refutations of Lemma D.1, Corollary D.2, Lemma D.3, Lemma D.7, Lemma D.8, Lemma D.10
-- =========================================================================

theorem refute_claim_11 : ¬ claim_11 := by
  intro h
  haveI : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  let P : Polynomial (ZMod 4) := Polynomial.C 2 * Polynomial.X
  have hdeg : P.natDegree ≤ 1 := by
    calc P.natDegree ≤ (Polynomial.C (2 : ZMod 4)).natDegree + Polynomial.X.natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + 1 := by simp [Polynomial.natDegree_X]
      _ = 1 := by omega
  have hne : P ≠ 0 := by
    intro h0
    have hc : P.coeff 1 = 0 := by rw [h0]; simp
    have hc2 : P.coeff 1 = (2 : ZMod 4) := by simp [P]
    rw [hc2] at hc
    exact absurd hc (by decide)
  obtain ⟨S, hScard, hS⟩ := h (ZMod 4) 1 P hdeg hne
  have h0 : (0 : ZMod 4) ∈ S := by
    by_contra hn
    exact hS 0 hn (by simp [P])
  have h2 : (2 : ZMod 4) ∈ S := by
    by_contra hn
    exact hS 2 hn (by simp [P]; decide)
  have hsub : ({(0 : ZMod 4), (2 : ZMod 4)} : Finset (ZMod 4)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard2 : ({(0 : ZMod 4), (2 : ZMod 4)} : Finset (ZMod 4)).card = 2 := by decide
  have hle := Finset.card_le_card hsub
  omega

theorem refute_claim_12 : ¬ claim_12 := by
  intro h
  haveI : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  let P : MvPolynomial (Fin 2) (ZMod 4) := MvPolynomial.C 2 * MvPolynomial.X 1
  have hdeg : P.totalDegree ≤ 1 := by
    calc P.totalDegree ≤ (MvPolynomial.C (2 : ZMod 4)).totalDegree + (MvPolynomial.X (1 : Fin 2)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + 1 := by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
      _ = 1 := by omega
  have hne : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : MvPolynomial (Fin 2) (ZMod 4) => q.coeff (Finsupp.single (1 : Fin 2) 1)) h0
    have hc2 : P.coeff (Finsupp.single (1 : Fin 2) 1) = (2 : ZMod 4) := by
      simp [P, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    rw [hc2] at hc
    simp at hc
    exact absurd hc (by decide)
  obtain ⟨S, hScard, hS⟩ := h (ZMod 4) 1 1 P hdeg hne
  have h0 : (0 : ZMod 4) ∈ S := by
    by_contra hn
    apply hS 0 hn
    simp only [P, evalLast, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
    change MvPolynomial.C (2 : ZMod 4) * Fin.lastCases (MvPolynomial.C (0 : ZMod 4)) MvPolynomial.X (Fin.last 1) = 0
    rw [Fin.lastCases_last, map_zero, mul_zero]
  have h2 : (2 : ZMod 4) ∈ S := by
    by_contra hn
    apply hS 2 hn
    simp only [P, evalLast, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
    change MvPolynomial.C (2 : ZMod 4) * Fin.lastCases (MvPolynomial.C (2 : ZMod 4)) MvPolynomial.X (Fin.last 1) = 0
    rw [Fin.lastCases_last, ← map_mul]
    exact (congrArg MvPolynomial.C (by decide : (2 : ZMod 4) * 2 = 0)).trans (map_zero _)
  have hsub : ({(0 : ZMod 4), (2 : ZMod 4)} : Finset (ZMod 4)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard2 : ({(0 : ZMod 4), (2 : ZMod 4)} : Finset (ZMod 4)).card = 2 := by decide
  have hle := Finset.card_le_card hsub
  omega

theorem refute_claim_13 : ¬ claim_13 := by
  intro h
  haveI : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  let P : MvPolynomial (Fin 1) (ZMod 4) := MvPolynomial.C 2 * MvPolynomial.X 0
  have hdeg : P.totalDegree ≤ 1 := by
    calc P.totalDegree ≤ (MvPolynomial.C (2 : ZMod 4)).totalDegree + (MvPolynomial.X (0 : Fin 1)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + 1 := by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
      _ = 1 := by omega
  have hne : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : MvPolynomial (Fin 1) (ZMod 4) => q.coeff (Finsupp.single (0 : Fin 1) 1)) h0
    have hc2 : P.coeff (Finsupp.single (0 : Fin 1) 1) = (2 : ZMod 4) := by
      simp [P, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X']
    rw [hc2] at hc
    simp at hc
    exact absurd hc (by decide)
  let A : Fin 1 → Finset (ZMod 4) := fun _ => Finset.univ
  have hbound := h (ZMod 4) 1 1 P hdeg hne A 4 (by positivity) (fun i => by simp [A])
  have hcard_pi : (Fintype.piFinset A).card = 4 := by
    rw [Fintype.card_piFinset]; simp [A]
  have hcard_filt : 2 ≤ ((Fintype.piFinset A).filter (fun x => MvPolynomial.eval x P = 0)).card := by
    let f0 : Fin 1 → ZMod 4 := fun _ => 0
    let f2 : Fin 1 → ZMod 4 := fun _ => 2
    have hne02 : f0 ≠ f2 := by
      intro heq
      have := congrFun heq 0
      exact absurd this (by decide)
    have hsub : ({f0, f2} : Finset (Fin 1 → ZMod 4)) ⊆
        (Fintype.piFinset A).filter (fun x => MvPolynomial.eval x P = 0) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      rcases hx with rfl | rfl
      · exact ⟨fun _ => Finset.mem_univ _, by simp [P, f0]⟩
      · exact ⟨fun _ => Finset.mem_univ _, by simp [P, f2]; decide⟩
    calc 2 = ({f0, f2} : Finset (Fin 1 → ZMod 4)).card := (Finset.card_pair hne02).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hle : (((Fintype.piFinset A).filter (fun x => MvPolynomial.eval x P = 0)).card : ℝ) / 4 ≤ 1 / 4 := by
    have hbound' : (((Fintype.piFinset A).filter (fun x => MvPolynomial.eval x P = 0)).card : ℝ) /
        ((Fintype.piFinset A).card : ℝ) ≤ ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / 4 := by
      convert hbound
    rw [hcard_pi] at hbound'
    push_cast at hbound'
    linarith
  have hge : (2 : ℝ) / 4 ≤ (((Fintype.piFinset A).filter (fun x => MvPolynomial.eval x P = 0)).card : ℝ) / 4 := by
    gcongr; exact_mod_cast hcard_filt
  linarith

-- Shared counterexample helper for Lemma D.7 and Lemma D.8 over UFD ℤ
private lemma poly_2x_y_coprime :
    let P : Fin 2 → MvPolynomial (Fin 2) ℤ := fun j =>
      if j = 0 then MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.X 1
      else MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C 2
    (∀ j : Fin 2, (P j).totalDegree ≤ 1 ∧ P j ≠ 0) ∧ JointlyCoprime P := by
  intro P
  have hdeg0 : (P 0).totalDegree ≤ 1 := by
    dsimp [P]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
    · rw [MvPolynomial.totalDegree_X]
  have hdeg1 : (P 1).totalDegree ≤ 1 := by
    change (MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C 2 : MvPolynomial (Fin 2) ℤ).totalDegree ≤ 1
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
      · rw [MvPolynomial.totalDegree_X]
    · rw [MvPolynomial.totalDegree_C]; omega
  have hcoeff1 : ∀ j : Fin 2, (P j).coeff (Finsupp.single (1 : Fin 2) 1) = 1 := by
    intro j
    have hne01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := by
      intro heq
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
      simp at this
    have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (1 : Fin 2) 1 := by
      intro heq
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
      simp at this
    fin_cases j
    · change (MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ).coeff
          (Finsupp.single (1 : Fin 2) 1) = 1
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        MvPolynomial.coeff_X]
      simp only [hne01, hne01.symm, ↓reduceIte]
      ring
    · change (MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C 2 : MvPolynomial (Fin 2) ℤ).coeff
          (Finsupp.single (1 : Fin 2) 1) = 1
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_X, MvPolynomial.coeff_C]
      simp only [hne01, hne01.symm, hne0, hne0.symm, ↓reduceIte]
      ring
  refine ⟨fun j => ⟨by fin_cases j <;> assumption, fun h0 => by
    have := hcoeff1 j; rw [h0] at this; simp at this⟩, ?_⟩
  intro q hq_dvd
  by_contra hq_nu
  have hq0 : q ∣ P 0 := hq_dvd 0
  have hq1 : q ∣ P 1 := hq_dvd 1
  have hsub : P 1 - P 0 = MvPolynomial.C 2 := by
    dsimp [P]; ring
  have hq2 : q ∣ MvPolynomial.C (2 : ℤ) := by
    rw [← hsub]; exact dvd_sub hq1 hq0
  obtain ⟨r, hr⟩ := hq2
  have hq_ne : q ≠ 0 := by
    intro hq0'; rw [hq0', zero_mul] at hr
    have := congrArg (fun p : MvPolynomial (Fin 2) ℤ => p.coeff 0) hr
    simp at this
  have hr_ne : r ≠ 0 := by
    intro hr0; rw [hr0, mul_zero] at hr
    have := congrArg (fun p : MvPolynomial (Fin 2) ℤ => p.coeff 0) hr
    simp at this
  have hdeg_sum : q.totalDegree + r.totalDegree = 0 := by
    have h0 : (MvPolynomial.C (2 : ℤ) : MvPolynomial (Fin 2) ℤ).totalDegree = 0 :=
      MvPolynomial.totalDegree_C 2
    rw [← h0, hr, MvPolynomial.totalDegree_mul_of_isDomain hq_ne hr_ne]
  have hqC : q = MvPolynomial.C (MvPolynomial.constantCoeff q) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega)
  have hrC : r = MvPolynomial.C (MvPolynomial.constantCoeff r) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega)
  set c : ℤ := MvPolynomial.constantCoeff q
  set d : ℤ := MvPolynomial.constantCoeff r
  have hcd : c * d = 2 := by
    have := congrArg MvPolynomial.constantCoeff hr
    simp only [map_mul, MvPolynomial.constantCoeff_C] at this
    exact this.symm
  have hc_not_unit : ¬ IsUnit c := by
    intro hu
    apply hq_nu
    rw [hqC]
    exact hu.map MvPolynomial.C
  have hc_dvd2 : c ∣ 2 := ⟨d, hcd.symm⟩
  have h2_dvd_c : (2 : ℤ) ∣ c := by
    have h1 : c.natAbs ∣ 2 := Int.natCast_dvd_natCast.mp (by simpa using Int.natAbs_dvd.mpr hc_dvd2)
    have h2 : c.natAbs ≠ 1 := fun h1' => hc_not_unit (Int.isUnit_iff_natAbs_eq.mpr h1')
    have h3 : c.natAbs = 2 := by
      have hpos : 0 < c.natAbs := Int.natAbs_pos.mpr (by intro h0; rw [h0, zero_mul] at hcd; omega)
      have hle : c.natAbs ≤ 2 := Nat.le_of_dvd (by omega) h1
      omega
    rcases Int.natAbs_eq c with hc | hc
    · rw [hc, h3]; exact dvd_refl 2
    · exact ⟨-1, by omega⟩
  have hC2_dvd : MvPolynomial.C (2 : ℤ) ∣ P 0 := by
    obtain ⟨k, hk⟩ := h2_dvd_c
    obtain ⟨u, hu⟩ := hq0
    refine ⟨MvPolynomial.C k * u, ?_⟩
    rw [hu, hqC, hk, map_mul]
    ring
  obtain ⟨u, hu⟩ := hC2_dvd
  have hc1 := hcoeff1 0
  rw [hu, MvPolynomial.coeff_C_mul] at hc1
  omega

private lemma irreducible_C_two_mv {D : ℕ} :
    Irreducible (MvPolynomial.C (2 : ℤ) : MvPolynomial (Fin D) ℤ) := by
  have hprime2 : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hprimeC : Prime (MvPolynomial.C (2 : ℤ) : MvPolynomial (Fin D) ℤ) := by
    refine ⟨by intro h0; have := congrArg MvPolynomial.constantCoeff h0; rw [MvPolynomial.constantCoeff_C, map_zero] at this; omega, ?_, ?_⟩
    · rintro ⟨u, hu⟩
      apply hprime2.not_unit
      refine ⟨⟨MvPolynomial.constantCoeff u.1, MvPolynomial.constantCoeff u.2,
        by rw [← map_mul, u.val_inv, map_one], by rw [← map_mul, u.inv_val, map_one]⟩, ?_⟩
      change MvPolynomial.constantCoeff u.1 = 2
      rw [hu, MvPolynomial.constantCoeff_C]
    intro a b hab
    obtain ⟨u, hu⟩ := hab
    by_contra hnot
    push_neg at hnot
    -- Map to ZMod 2!
    let φ : MvPolynomial (Fin D) ℤ →+* MvPolynomial (Fin D) (ZMod 2) :=
      MvPolynomial.map (Int.castRingHom (ZMod 2))
    have hφ_zero : ∀ p : MvPolynomial (Fin D) ℤ, φ p = 0 ↔ MvPolynomial.C (2 : ℤ) ∣ p := by
      intro p
      constructor
      · intro hp0
        have hdvd : ∀ s, (2 : ℤ) ∣ p.coeff s := by
          intro s
          have hs := congrArg (fun q : MvPolynomial (Fin D) (ZMod 2) => q.coeff s) hp0
          simp only [φ, MvPolynomial.coeff_map, eq_intCast] at hs
          change ((p.coeff s : ℤ) : ZMod 2) = 0 at hs
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd (p.coeff s) 2).mp hs
        refine ⟨∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s / 2), ?_⟩
        ext s
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
        simp_rw [MvPolynomial.coeff_monomial]
        by_cases hs : s ∈ p.support
        · rw [Finset.sum_eq_single s (fun t _ hts => by simp [hts]) (fun h => absurd hs h)]
          simp only [↓reduceIte]
          exact (Int.mul_ediv_cancel' (hdvd s)).symm
        · rw [Finset.sum_eq_zero (fun t ht => by simp [show t ≠ s from fun h => hs (h ▸ ht)])]
          simp [MvPolynomial.notMem_support_iff.mp hs]
      · rintro ⟨w, rfl⟩
        simp only [φ, map_mul, MvPolynomial.map_C]
        have : (Int.castRingHom (ZMod 2)) 2 = 0 := by decide
        rw [this, map_zero, zero_mul]
    have hab0 : φ (a * b) = 0 := (hφ_zero (a * b)).mpr ⟨u, hu⟩
    rw [map_mul] at hab0
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    rcases mul_eq_zero.mp hab0 with ha0 | hb0
    · exact hnot.1 ((hφ_zero a).mp ha0)
    · exact hnot.2 ((hφ_zero b).mp hb0)
  exact hprimeC.irreducible

theorem refute_claim_14 : ¬ claim_14 := by
  intro h
  obtain ⟨C, hC⟩ := h 2 1
  let P : Fin 2 → MvPolynomial (Fin 2) ℤ := fun j =>
    if j = 0 then MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.X 1
    else MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C 2
  obtain ⟨hPdeg, hPcop⟩ := poly_2x_y_coprime
  obtain ⟨S, hScard, hS⟩ := hC ℤ 1 P hPdeg hPcop
  let evens : Finset ℤ := (Finset.range (C + 1)).image (fun k : ℕ => 2 * (k : ℤ))
  have hevens_card : evens.card = C + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b hab => by omega), Finset.card_range]
  have hsub : evens ⊆ S := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨k, _, rfl⟩ := hx
    by_contra hxS
    have hcop := (hS (2 * (k : ℤ)) hxS).2
    have h2u : IsUnit (MvPolynomial.C (2 : ℤ) : MvPolynomial (Fin 1) ℤ) := by
      apply hcop
      intro j
      fin_cases j
      · refine ⟨MvPolynomial.X 0 + MvPolynomial.C (k : ℤ), ?_⟩
        change evalLast (MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.X 1) (2 * (k : ℤ)) = _
        simp only [evalLast, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
        rw [show (0 : Fin 2) = Fin.castSucc 0 from rfl, show (1 : Fin 2) = Fin.last 1 from rfl,
          Fin.lastCases_castSucc, Fin.lastCases_last, map_mul, map_ofNat]
        ring
      · refine ⟨MvPolynomial.X 0 + MvPolynomial.C ((k : ℤ) + 1), ?_⟩
        change evalLast (MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C 2) (2 * (k : ℤ)) = _
        simp only [evalLast, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
        rw [show (0 : Fin 2) = Fin.castSucc 0 from rfl, show (1 : Fin 2) = Fin.last 1 from rfl,
          Fin.lastCases_castSucc, Fin.lastCases_last, map_mul, map_ofNat, map_add, map_one]
        ring
    exact irreducible_C_two_mv.not_isUnit h2u
  have hle := Finset.card_le_card hsub
  omega

theorem refute_claim_15 : ¬ claim_15 := by
  intro h
  obtain ⟨C, hC_nn, hC⟩ := h 2 1 2
  let P : Fin 2 → MvPolynomial (Fin 2) ℤ := fun j =>
    if j = 0 then MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.X 1
    else MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C 2
  obtain ⟨hPdeg, hPcop⟩ := poly_2x_y_coprime
  set M : ℝ := C + 2
  have hM_pos : 0 < M := by positivity
  let m : ℕ := Nat.ceil M + 1
  have hm_ge : M ≤ (m : ℝ) := by
    have := Nat.le_ceil M
    push_cast [m]; linarith
  let A : Fin 2 → Finset ℤ := fun i =>
    if i = 0 then (Finset.range m).image (fun k : ℕ => (k : ℤ))
    else (Finset.range m).image (fun k : ℕ => 2 * (k : ℤ))
  have hA_card : ∀ i : Fin 2, M ≤ ((A i).card : ℝ) := by
    intro i
    fin_cases i
    · change M ≤ ((A 0).card : ℝ)
      have : (A 0).card = m := by
        simp only [A, ↓reduceIte]
        rw [Finset.card_image_of_injective _ (fun a b hab => by omega), Finset.card_range]
      rw [this]; exact hm_ge
    · change M ≤ ((A 1).card : ℝ)
      have : (A 1).card = m := by
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [A, h10, ↓reduceIte]
        rw [Finset.card_image_of_injective _ (fun a b hab => by omega), Finset.card_range]
      rw [this]; exact hm_ge
  have hbound := (hC ℤ P hPdeg hPcop A M hM_pos hA_card).1
  have hempty : (Fintype.piFinset A).filter (fun x =>
      (∀ j : Fin 2, MvPolynomial.eval x (P j) ≠ 0) ∧
      JointlyCoprime (fun j => MvPolynomial.eval x (P j))) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x hx hcond
    rw [Fintype.mem_piFinset] at hx
    have hx1 := hx 1
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [A, h10, ↓reduceIte, Finset.mem_image] at hx1
    obtain ⟨k, _, hk⟩ := hx1
    have h2u : IsUnit (2 : ℤ) := by
      apply hcond.2
      intro j
      fin_cases j
      · refine ⟨x 0 + (k : ℤ), ?_⟩
        change MvPolynomial.eval x (MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.X 1) = _
        simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, ← hk]
        ring
      · refine ⟨x 0 + (k : ℤ) + 1, ?_⟩
        change MvPolynomial.eval x (MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C 2) = _
        simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, ← hk]
        ring
    exact (Int.prime_iff_natAbs_prime.mpr (by decide)).irreducible.not_isUnit h2u
  have hbound' : |(((Fintype.piFinset A).filter (fun x =>
      (∀ j : Fin 2, MvPolynomial.eval x (P j) ≠ 0) ∧
      JointlyCoprime (fun j => MvPolynomial.eval x (P j)))).card : ℝ) /
    ((Fintype.piFinset A).card : ℝ) - 1| ≤ C / M := by
    convert hbound
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_one] at hbound'
  have hlt : C / M < 1 := (div_lt_one hM_pos).mpr (by linarith)
  linarith

-- =========================================================================
-- Field-version algebraic geometry helpers for Lemma D.11 and Lemma 9.5
-- =========================================================================

private noncomputable def evalHead {F : Type*} [CommRing F] {D : ℕ}
    (P : MvPolynomial (Fin (D + 1)) F) (a : F) : MvPolynomial (Fin D) F :=
  Polynomial.eval (MvPolynomial.C a) (MvPolynomial.finSuccEquiv F D P)

private lemma eval_evalHead {F : Type*} [CommRing F] {D : ℕ}
    (P : MvPolynomial (Fin (D + 1)) F) (a : F) (y : Fin D → F) :
    MvPolynomial.eval y (evalHead P a) = MvPolynomial.eval (Fin.cons a y) P := by
  let lhs : MvPolynomial (Fin (D + 1)) F →+* F :=
    (MvPolynomial.eval y).comp ((Polynomial.evalRingHom (MvPolynomial.C a)).comp
      (MvPolynomial.finSuccEquiv F D).toRingHom)
  change lhs P = MvPolynomial.eval (Fin.cons a y) P
  revert P
  suffices h : lhs = MvPolynomial.eval (Fin.cons a y) by intro P; exact congrFun (congrArg DFunLike.coe h) P
  apply MvPolynomial.ringHom_ext
  · intro c; simp [lhs, MvPolynomial.finSuccEquiv_apply]
  · intro i
    refine Fin.cases ?_ ?_ i
    · simp [lhs, MvPolynomial.finSuccEquiv_X_zero]
    · intro j; simp [lhs, MvPolynomial.finSuccEquiv_X_succ]

private lemma finSuccEquiv_coeff_totalDegree_le {F : Type*} [CommRing F] {D : ℕ}
    (P : MvPolynomial (Fin (D + 1)) F) (n : ℕ) :
    ((MvPolynomial.finSuccEquiv F D P).coeff n).totalDegree ≤ P.totalDegree := by
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro s hs
  have hne : ((MvPolynomial.finSuccEquiv F D P).coeff n).coeff s ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hs
  rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hne
  have hmem : Finsupp.cons n s ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : (Finsupp.cons n s).sum (fun _ e => e) ≤ P.totalDegree :=
    Finset.le_sup (f := fun m : Fin (D + 1) →₀ ℕ => m.sum (fun _ e => e)) hmem
  have hsum : s.sum (fun _ e => e) ≤ (Finsupp.cons n s).sum (fun _ e => e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
      Fin.sum_univ_succ]
    simp only [Finsupp.cons_zero, Finsupp.cons_succ]
    omega
  exact hsum.trans hle

private lemma finSuccEquiv_natDegree_le {F : Type*} [CommRing F] {D : ℕ}
    (P : MvPolynomial (Fin (D + 1)) F) :
    (MvPolynomial.finSuccEquiv F D P).natDegree ≤ P.totalDegree := by
  by_cases h0 : MvPolynomial.finSuccEquiv F D P = 0
  · simp [h0]
  set n := (MvPolynomial.finSuccEquiv F D P).natDegree
  have hcoeff_ne : (MvPolynomial.finSuccEquiv F D P).coeff n ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr h0
  have hsupp_ne : ((MvPolynomial.finSuccEquiv F D P).coeff n).support.Nonempty :=
    MvPolynomial.support_nonempty.mpr hcoeff_ne
  obtain ⟨s, hs⟩ := hsupp_ne
  have hne : P.coeff (Finsupp.cons n s) ≠ 0 := by
    rw [← MvPolynomial.finSuccEquiv_coeff_coeff]
    exact MvPolynomial.mem_support_iff.mp hs
  have hmem : Finsupp.cons n s ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : (Finsupp.cons n s).sum (fun _ e => e) ≤ P.totalDegree :=
    Finset.le_sup (f := fun m : Fin (D + 1) →₀ ℕ => m.sum (fun _ e => e)) hmem
  have hn_le : n ≤ (Finsupp.cons n s).sum (fun _ e => e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ]
    simp only [Finsupp.cons_zero]
    omega
  exact hn_le.trans hle

private lemma evalHead_totalDegree_le {F : Type*} [CommRing F] {D : ℕ}
    (P : MvPolynomial (Fin (D + 1)) F) (a : F) :
    (evalHead P a).totalDegree ≤ P.totalDegree := by
  unfold evalHead
  rw [Polynomial.eval_eq_sum_range]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le; intro n _
  calc ((MvPolynomial.finSuccEquiv F D P).coeff n * MvPolynomial.C a ^ n).totalDegree
      ≤ ((MvPolynomial.finSuccEquiv F D P).coeff n).totalDegree + (MvPolynomial.C a ^ n).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ P.totalDegree + 0 := by
        have hC : (MvPolynomial.C a ^ n : MvPolynomial (Fin D) F).totalDegree = 0 := by
          rw [← map_pow]; exact MvPolynomial.totalDegree_C _
        rw [hC]
        exact Nat.add_le_add_right (finSuccEquiv_coeff_totalDegree_le P n) 0
    _ = P.totalDegree := by omega

-- Schwartz-Zippel over a finite field F
private lemma schwartz_zippel_univ {F : Type*} [Field F] [Fintype F] :
    ∀ (D d : ℕ) (P : MvPolynomial (Fin D) F),
      P.totalDegree ≤ d → P ≠ 0 →
      (((Finset.univ : Finset (Fin D → F)).filter (fun x => MvPolynomial.eval x P = 0)).card : ℝ) /
        ((Fintype.card F : ℝ) ^ D) ≤ ((D : ℝ) * (d : ℝ)) / (Fintype.card F : ℝ) := by
  intro D
  induction D with
  | zero =>
    intro d P _ hPne
    have hdeg0 : P.totalDegree = 0 := by
      rw [MvPolynomial.totalDegree]
      apply Finset.sup_eq_zero.mpr; intro s _
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; simp
    have hPC : P = MvPolynomial.C (MvPolynomial.constantCoeff P) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hc_ne : MvPolynomial.constantCoeff P ≠ 0 := by
      intro hc0; rw [hc0, map_zero] at hPC; exact hPne hPC
    have hempty : (Finset.univ : Finset (Fin 0 → F)).filter (fun x => MvPolynomial.eval x P = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _; rw [hPC, MvPolynomial.eval_C]; exact hc_ne
    rw [hempty]; simp
  | succ k ih =>
    intro d P hPdeg hPne
    have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    let Q := MvPolynomial.finSuccEquiv F k P
    have hQne : Q ≠ 0 := by
      intro h0; exact hPne ((MvPolynomial.finSuccEquiv F k).map_eq_zero_iff.mp h0)
    have hQdeg : Q.natDegree ≤ d := (finSuccEquiv_natDegree_le P).trans hPdeg
    let bad : Finset F := Finset.univ.filter (fun a : F => evalHead P a = 0)
    have hbad_card : bad.card ≤ d := by
      have hsub : bad.image (MvPolynomial.C : F → MvPolynomial (Fin k) F) ⊆ Q.roots.toFinset := by
        intro r hr
        rw [Finset.mem_image] at hr
        obtain ⟨a, ha, rfl⟩ := hr
        rw [Finset.mem_filter] at ha
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQne]
        exact ha.2
      calc bad.card
          = (bad.image (MvPolynomial.C : F → MvPolynomial (Fin k) F)).card :=
            (Finset.card_image_of_injective _ (MvPolynomial.C_injective (Fin k) F)).symm
        _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Q.roots.card := Multiset.toFinset_card_le _
        _ ≤ Q.natDegree := Polynomial.card_roots' Q
        _ ≤ d := hQdeg
    -- Reindex Fin (k + 1) → F via F × (Fin k → F)
    let e : (Fin (k + 1) → F) ≃ F × (Fin k → F) :=
      { toFun := fun x => (x 0, fun j => x j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun x => by funext i; refine Fin.cases rfl (fun j => rfl) i
        right_inv := fun p => Prod.ext rfl (by funext j; rfl) }
    have hcard_eq : ((Finset.univ : Finset (Fin (k + 1) → F)).filter
        (fun x => MvPolynomial.eval x P = 0)).card =
      ∑ a : F, ((Finset.univ : Finset (Fin k → F)).filter
        (fun y => MvPolynomial.eval y (evalHead P a) = 0)).card := by
      have h1 : ((Finset.univ : Finset (Fin (k + 1) → F)).filter
          (fun x => MvPolynomial.eval x P = 0)).card =
        ((Finset.univ : Finset (F × (Fin k → F))).filter
          (fun p => MvPolynomial.eval p.2 (evalHead P p.1) = 0)).card := by
        apply Finset.card_bij (fun x _ => e x)
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [eval_evalHead]
          have hcons : Fin.cons (e x).1 (e x).2 = x := e.left_inv x
          rw [hcons]; exact hx.2
        · intro x1 _ x2 _ h; exact e.injective h
        · intro p hp
          rw [Finset.mem_filter] at hp
          refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
          change MvPolynomial.eval (Fin.cons p.1 p.2) P = 0
          rw [← eval_evalHead]; exact hp.2
      rw [h1]
      simp_rw [Finset.card_filter, Fintype.sum_prod_type]
    rw [hcard_eq, Nat.cast_sum, pow_succ, ← div_div, Finset.sum_div]
    have hsplit : ∑ a : F,
        (((Finset.univ : Finset (Fin k → F)).filter
          (fun y => MvPolynomial.eval y (evalHead P a) = 0)).card : ℝ) / ((Fintype.card F : ℝ) ^ k) ≤
      (d : ℝ) + ((Fintype.card F : ℝ) * (((k : ℝ) * (d : ℝ)) / (Fintype.card F : ℝ))) := by
      have hterm : ∀ a : F,
          (((Finset.univ : Finset (Fin k → F)).filter
            (fun y => MvPolynomial.eval y (evalHead P a) = 0)).card : ℝ) / ((Fintype.card F : ℝ) ^ k) ≤
          (if a ∈ bad then (1 : ℝ) else ((k : ℝ) * (d : ℝ)) / (Fintype.card F : ℝ)) := by
        intro a
        by_cases ha : a ∈ bad
        · rw [if_pos ha]
          rw [div_le_one (by positivity)]
          have hle : ((Finset.univ : Finset (Fin k → F)).filter (fun y => MvPolynomial.eval y (evalHead P a) = 0)).card ≤
              Fintype.card (Fin k → F) :=
            Finset.card_filter_le (Finset.univ : Finset (Fin k → F)) _
          rw [Fintype.card_fun, Fintype.card_fin] at hle
          exact_mod_cast hle
        · rw [if_neg ha]
          have hne : evalHead P a ≠ 0 := by simpa [bad] using ha
          exact ih d (evalHead P a) ((evalHead_totalDegree_le P a).trans hPdeg) hne
      calc ∑ a : F,
            (((Finset.univ : Finset (Fin k → F)).filter
              (fun y => MvPolynomial.eval y (evalHead P a) = 0)).card : ℝ) / ((Fintype.card F : ℝ) ^ k)
          ≤ ∑ a : F, (if a ∈ bad then (1 : ℝ) else ((k : ℝ) * (d : ℝ)) / (Fintype.card F : ℝ)) :=
            Finset.sum_le_sum fun a _ => hterm a
        _ ≤ ∑ a : F, ((if a ∈ bad then (1 : ℝ) else 0) + ((k : ℝ) * (d : ℝ)) / (Fintype.card F : ℝ)) := by
            apply Finset.sum_le_sum; intro a _
            split_ifs
            · have : (0 : ℝ) ≤ ((k : ℝ) * (d : ℝ)) / (Fintype.card F : ℝ) := by positivity
              linarith
            · linarith
        _ = (bad.card : ℝ) + (Fintype.card F : ℝ) * (((k : ℝ) * (d : ℝ)) / (Fintype.card F : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            congr 1
            have : (Finset.univ.filter (fun a : F => a ∈ bad)) = bad := by ext a; simp
            rw [this]
        _ ≤ (d : ℝ) + (Fintype.card F : ℝ) * (((k : ℝ) * (d : ℝ)) / (Fintype.card F : ℝ)) := by
            have hbad_r : (bad.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hbad_card
            linarith
    calc (∑ a : F,
            (((Finset.univ : Finset (Fin k → F)).filter
              (fun y => MvPolynomial.eval y (evalHead P a) = 0)).card : ℝ) / ((Fintype.card F : ℝ) ^ k)) /
          (Fintype.card F : ℝ)
        ≤ ((d : ℝ) + (Fintype.card F : ℝ) * (((k : ℝ) * (d : ℝ)) / (Fintype.card F : ℝ))) /
          (Fintype.card F : ℝ) := div_le_div_of_nonneg_right hsplit (le_of_lt hq_pos)
      _ = (((k + 1 : ℕ) : ℝ) * (d : ℝ)) / (Fintype.card F : ℝ) := by
          have hqne : (Fintype.card F : ℝ) ≠ 0 := ne_of_gt hq_pos
          push_cast; field_simp; ring

-- Sum of coordinate degrees in MvPolynomial (Fin D) F (additive on nonzero products!)
private noncomputable def sumDeg {F : Type*} [CommRing F] {D : ℕ}
    (p : MvPolynomial (Fin D) F) : ℕ :=
  ∑ i : Fin D, p.degreeOf i

private lemma sumDeg_mul {F : Type*} [CommRing F] [IsDomain F] {D : ℕ}
    {p q : MvPolynomial (Fin D) F} (hp : p ≠ 0) (hq : q ≠ 0) :
    sumDeg (p * q) = sumDeg p + sumDeg q := by
  unfold sumDeg
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  exact MvPolynomial.degreeOf_mul_eq hp hq

private lemma sumDeg_le_mul_totalDegree {F : Type*} [CommRing F] {D : ℕ}
    (p : MvPolynomial (Fin D) F) :
    sumDeg p ≤ D * p.totalDegree := by
  unfold sumDeg
  calc ∑ i : Fin D, p.degreeOf i
      ≤ ∑ _i : Fin D, p.totalDegree := Finset.sum_le_sum fun i _ => MvPolynomial.degreeOf_le_totalDegree p i
    _ = D * p.totalDegree := by simp

private lemma poly_finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply]

private lemma sumDeg_eq_zero_iff_eq_C {F : Type*} [CommRing F] {D : ℕ}
    (p : MvPolynomial (Fin D) F) :
    sumDeg p = 0 ↔ p = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
  rw [MvPolynomial.constantCoeff_eq, ← MvPolynomial.totalDegree_eq_zero_iff_eq_C]
  constructor
  · intro h0
    have hall : ∀ i : Fin D, p.degreeOf i = 0 := by
      intro i
      have := Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_univ i)
      exact this
    rw [MvPolynomial.totalDegree]
    apply Finset.sup_eq_zero.mpr; intro s hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finset.sum_eq_zero_iff]; intro i _
    have hle := MvPolynomial.le_degreeOf_of_mem_support i hs
    have hi := hall i
    omega
  · intro h0
    have hle := sumDeg_le_mul_totalDegree p
    rw [h0, mul_zero] at hle
    omega

private lemma sumDeg_pos_of_irreducible {F : Type*} [Field F] {D : ℕ}
    {q : MvPolynomial (Fin D) F} (hq : Irreducible q) : 0 < sumDeg q := by
  by_contra h0
  have hsum0 : sumDeg q = 0 := by omega
  have hqC := (sumDeg_eq_zero_iff_eq_C q).mp hsum0
  have hc_ne : MvPolynomial.constantCoeff q ≠ 0 := by
    intro hc0; rw [hc0, map_zero] at hqC; exact hq.ne_zero hqC
  exact hq.not_isUnit (by rw [hqC]; exact (isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C)

-- Prime C p in Polynomial R when p is prime in UFD R
private lemma prime_C_of_prime {R : Type*} [CommRing R] [IsDomain R] {p : R} (hp : Prime p) :
    Prime (Polynomial.C p) := by
  have hspan : (Ideal.span ({p} : Set R)).IsPrime :=
    (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  letI : (Ideal.span ({p} : Set R)).IsPrime := hspan
  let π : R →+* R ⧸ Ideal.span ({p} : Set R) := Ideal.Quotient.mk _
  let φ : Polynomial R →+* Polynomial (R ⧸ Ideal.span ({p} : Set R)) := Polynomial.mapRingHom π
  have hker : ∀ f : Polynomial R, φ f = 0 ↔ Polynomial.C p ∣ f := by
    intro f
    constructor
    · intro hf0
      have hdvd : ∀ n, p ∣ f.coeff n := by
        intro n
        have hn := congrArg (fun g : Polynomial (R ⧸ Ideal.span ({p} : Set R)) => g.coeff n) hf0
        simp only [φ, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero] at hn
        rw [← Ideal.mem_span_singleton]
        exact Ideal.Quotient.eq_zero_iff_mem.mp hn
      refine ⟨∑ n ∈ f.support, Polynomial.monomial n (Classical.choose (hdvd n)), ?_⟩
      ext n
      rw [Polynomial.coeff_C_mul, poly_finset_sum_coeff]
      by_cases hn : n ∈ f.support
      · rw [Finset.sum_eq_single n (fun k _ hkn => Polynomial.coeff_monomial_of_ne _ hkn.symm) (fun h => absurd hn h)]
        rw [Polynomial.coeff_monomial_same]
        exact Classical.choose_spec (hdvd n)
      · rw [Finset.sum_eq_zero (fun k hk => Polynomial.coeff_monomial_of_ne _ (fun h => hn (by subst h; exact hk)))]
        rw [Polynomial.notMem_support_iff.mp hn, mul_zero]
    · rintro ⟨g, rfl⟩
      simp only [φ, map_mul, Polynomial.coe_mapRingHom, Polynomial.map_C]
      have hp0 : π p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton p))
      rw [hp0, map_zero, zero_mul]
  refine ⟨by intro h0; exact hp.ne_zero (Polynomial.C_eq_zero.mp h0),
    by intro hu; exact hp.not_unit (Polynomial.isUnit_C.mp hu), ?_⟩
  intro a b hab
  have hab0 : φ (a * b) = 0 := (hker (a * b)).mpr hab
  rw [map_mul] at hab0
  rcases mul_eq_zero.mp hab0 with ha0 | hb0
  · exact Or.inl ((hker a).mp ha0)
  · exact Or.inr ((hker b).mp hb0)

-- Gauss's Lemma for MvPolynomial (Fin D) F: coprime polynomials in Polynomial R remain coprime in Polynomial (FractionRing R)
private lemma isCoprime_map_fractionRing {F : Type*} [Field F] {D : ℕ}
    {P Q : Polynomial (MvPolynomial (Fin D) F)}
    (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hcop : ¬ ∃ q : Polynomial (MvPolynomial (Fin D) F), Irreducible q ∧ q ∣ P ∧ q ∣ Q) :
    IsCoprime (P.map (algebraMap (MvPolynomial (Fin D) F) (FractionRing (MvPolynomial (Fin D) F))))
              (Q.map (algebraMap (MvPolynomial (Fin D) F) (FractionRing (MvPolynomial (Fin D) F)))) := by
  let R := MvPolynomial (Fin D) F
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hι_inj : Function.Injective ι := IsFractionRing.injective R K
  have hP_K : P.map ι ≠ 0 := by
    intro h0; exact hP ((Polynomial.map_injective ι hι_inj) (by simpa using h0))
  have hQ_K : Q.map ι ≠ 0 := by
    intro h0; exact hQ ((Polynomial.map_injective ι hι_inj) (by simpa using h0))
  set gK := EuclideanDomain.gcd (P.map ι) (Q.map ι)
  have hgK_ne : gK ≠ 0 := by
    intro h0
    have hP0 : gK ∣ P.map ι := EuclideanDomain.gcd_dvd_left (P.map ι) (Q.map ι)
    rw [h0, zero_dvd_iff] at hP0
    exact hP_K hP0
  by_cases hgK_u : IsUnit gK
  · obtain ⟨u, hu⟩ := hgK_u
    refine ⟨(u⁻¹ : (Polynomial K)ˣ) * EuclideanDomain.gcdA (P.map ι) (Q.map ι),
            (u⁻¹ : (Polynomial K)ˣ) * EuclideanDomain.gcdB (P.map ι) (Q.map ι), ?_⟩
    have hab := EuclideanDomain.gcd_eq_gcd_ab (P.map ι) (Q.map ι)
    change gK = _ at hab
    rw [← hu] at hab
    calc (u⁻¹ : (Polynomial K)ˣ) * EuclideanDomain.gcdA (P.map ι) (Q.map ι) * P.map ι +
          (u⁻¹ : (Polynomial K)ˣ) * EuclideanDomain.gcdB (P.map ι) (Q.map ι) * Q.map ι
        = (u⁻¹ : (Polynomial K)ˣ) * (P.map ι * EuclideanDomain.gcdA (P.map ι) (Q.map ι) +
            Q.map ι * EuclideanDomain.gcdB (P.map ι) (Q.map ι)) := by ring
      _ = (u⁻¹ : (Polynomial K)ˣ) * (u : Polynomial K) := by rw [← hab]
      _ = 1 := by exact Units.inv_mul u
  · -- gK is a non-unit common divisor of P.map ι and Q.map ι in Polynomial K, hence natDegree ≥ 1
    exfalso
    have hgK_deg : 1 ≤ gK.natDegree := by
      by_contra h0
      have hdeg0 : gK.natDegree = 0 := by omega
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hc_ne : gK.coeff 0 ≠ 0 := by
        intro hc0; rw [hc0, map_zero] at hC; exact hgK_ne hC
      exact hgK_u (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc_ne).map Polynomial.C)
    -- Clear denominators of gK to get g0 ∈ Polynomial R with C (ι d) * gK = g0.map ι
    have hclear : ∀ f : Polynomial K, ∃ (d : R) (f0 : Polynomial R),
        d ≠ 0 ∧ Polynomial.C (ι d) * f = f0.map ι := by
      intro f
      have hcoeff : ∀ n, ∃ (a b : R), b ≠ 0 ∧ ι b * f.coeff n = ι a := by
        intro n
        obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) (f.coeff n)
        refine ⟨a, b.1, nonZeroDivisors.ne_zero b.2, ?_⟩
        rw [← hab]
        exact IsLocalization.mk'_spec' K a b
      let d : R := ∏ n ∈ f.support, Classical.choose (Classical.choose_spec (hcoeff n))
      have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n _ =>
        (Classical.choose_spec (Classical.choose_spec (hcoeff n))).1
      let f0 : Polynomial R := ∑ n ∈ f.support, Polynomial.monomial n
        ((∏ k ∈ f.support.erase n, Classical.choose (Classical.choose_spec (hcoeff k))) *
         Classical.choose (hcoeff n))
      refine ⟨d, f0, hd_ne, ?_⟩
      ext n
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
      simp only [f0, poly_finset_sum_coeff]
      by_cases hn : n ∈ f.support
      · rw [Finset.sum_eq_single n (fun k _ hkn => Polynomial.coeff_monomial_of_ne _ hkn.symm) (fun h => absurd hn h)]
        rw [Polynomial.coeff_monomial_same, map_mul]
        have hspec := (Classical.choose_spec (Classical.choose_spec (hcoeff n))).2
        rw [← hspec]
        have hprod : d = (∏ k ∈ f.support.erase n, Classical.choose (Classical.choose_spec (hcoeff k))) *
            Classical.choose (Classical.choose_spec (hcoeff n)) := by
          dsimp [d]
          exact (Finset.prod_erase_mul _ _ hn).symm
        rw [hprod, map_mul]
        ring
      · rw [Finset.sum_eq_zero (fun k hk => Polynomial.coeff_monomial_of_ne _ (fun h => hn (by subst h; exact hk)))]
        rw [Polynomial.notMem_support_iff.mp hn, mul_zero, map_zero]
    obtain ⟨d_g, g0, hdg_ne, hg0_eq⟩ := hclear gK
    have hg0_ne : g0 ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hg0_eq
      have hCne : Polynomial.C (ι d_g) ≠ 0 := by
        intro hc; exact hdg_ne (hι_inj (by simpa using Polynomial.C_eq_zero.mp hc))
      exact (mul_ne_zero hCne hgK_ne) hg0_eq
    have hg0_deg : 1 ≤ g0.natDegree := by
      have h1 : g0.natDegree = (g0.map ι).natDegree :=
        (Polynomial.natDegree_map_eq_of_injective hι_inj g0).symm
      rw [h1, ← hg0_eq]
      have hCne : Polynomial.C (ι d_g) ≠ 0 := by
        intro hc; exact hdg_ne (hι_inj (by simpa using Polynomial.C_eq_zero.mp hc))
      rw [Polynomial.natDegree_mul hCne hgK_ne, Polynomial.natDegree_C, zero_add]
      exact hgK_deg
    -- Factor out all constant prime factors from g0 by strong induction on ∑ n ∈ g0.support, sumDeg (g0.coeff n)
    have hprim_extract : ∀ (N : ℕ) (g : Polynomial R),
        g ≠ 0 → 1 ≤ g.natDegree → (∑ n ∈ g.support, sumDeg (g.coeff n)) ≤ N →
        ∃ (c : R) (g1 : Polynomial R), c ≠ 0 ∧ g = Polynomial.C c * g1 ∧
          g1 ≠ 0 ∧ 1 ≤ g1.natDegree ∧ ∀ p : R, Prime p → ¬ Polynomial.C p ∣ g1 := by
      intro N
      induction N with
      | zero =>
        intro g hg_ne hg_deg hN
        refine ⟨1, g, one_ne_zero, by simp, hg_ne, hg_deg, ?_⟩
        intro p hp hpdvd
        obtain ⟨u, hu⟩ := hpdvd
        have hu_ne : u ≠ 0 := fun h0 => hg_ne (by rw [hu, h0, mul_zero])
        obtain ⟨n, hn⟩ := Polynomial.support_nonempty.mpr hg_ne
        have hsum0 : sumDeg (g.coeff n) = 0 := by
          have hle := Finset.single_le_sum (fun k _ => Nat.zero_le (sumDeg (g.coeff k))) hn
          omega
        have hcn : g.coeff n = p * u.coeff n := by rw [hu, Polynomial.coeff_C_mul]
        have hcn_ne : g.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
        have hun_ne : u.coeff n ≠ 0 := fun h0 => hcn_ne (by rw [hcn, h0, mul_zero])
        have hadd : sumDeg (g.coeff n) = sumDeg p + sumDeg (u.coeff n) := by
          rw [hcn]; exact sumDeg_mul hp.ne_zero hun_ne
        have hp_pos : 0 < sumDeg p := sumDeg_pos_of_irreducible hp.irreducible
        omega
      | succ M ih =>
        intro g hg_ne hg_deg hN
        by_cases hall : ∀ p : R, Prime p → ¬ Polynomial.C p ∣ g
        · exact ⟨1, g, one_ne_zero, by simp, hg_ne, hg_deg, hall⟩
        · push_neg at hall
          obtain ⟨p, hp, u, hu⟩ := hall
          have hu_ne : u ≠ 0 := fun h0 => hg_ne (by rw [hu, h0, mul_zero])
          have hu_deg : 1 ≤ u.natDegree := by
            have hCne : Polynomial.C p ≠ 0 := fun hc => hp.ne_zero (Polynomial.C_eq_zero.mp hc)
            rw [hu, Polynomial.natDegree_mul hCne hu_ne, Polynomial.natDegree_C, zero_add] at hg_deg
            exact hg_deg
          have hsupp_eq : u.support = g.support := by
            ext n
            simp only [Polynomial.mem_support_iff, hu, Polynomial.coeff_C_mul, mul_ne_zero_iff]
            exact ⟨fun h => ⟨hp.ne_zero, h⟩, fun h => h.2⟩
          have hlt : ∑ n ∈ u.support, sumDeg (u.coeff n) < ∑ n ∈ g.support, sumDeg (g.coeff n) := by
            rw [hsupp_eq]
            apply Finset.sum_lt_sum
            · intro n hn
              have hcn : g.coeff n = p * u.coeff n := by rw [hu, Polynomial.coeff_C_mul]
              have hun_ne : u.coeff n ≠ 0 := Polynomial.mem_support_iff.mp (hsupp_eq.symm ▸ hn)
              rw [hcn, sumDeg_mul hp.ne_zero hun_ne]
              omega
            · obtain ⟨n, hn⟩ := Polynomial.support_nonempty.mpr hg_ne
              refine ⟨n, hn, ?_⟩
              have hcn : g.coeff n = p * u.coeff n := by rw [hu, Polynomial.coeff_C_mul]
              have hun_ne : u.coeff n ≠ 0 := Polynomial.mem_support_iff.mp (hsupp_eq.symm ▸ hn)
              rw [hcn, sumDeg_mul hp.ne_zero hun_ne]
              have hp_pos : 0 < sumDeg p := sumDeg_pos_of_irreducible hp.irreducible
              omega
          obtain ⟨c, g1, hc_ne, hcg1, hg1_ne, hg1_deg, hprim⟩ := ih u hu_ne hu_deg (by omega)
          refine ⟨p * c, g1, mul_ne_zero hp.ne_zero hc_ne, ?_, hg1_ne, hg1_deg, hprim⟩
          rw [hu, hcg1, map_mul, mul_assoc]
    obtain ⟨c_g, g1, hcg_ne, hg0_eq1, hg1_ne, hg1_deg, hg1_prim⟩ :=
      hprim_extract (∑ n ∈ g0.support, sumDeg (g0.coeff n)) g0 hg0_ne hg0_deg le_rfl
    -- Show g1 divides any H ∈ Polynomial R whose map to K is divisible by gK!
    have hdvd_of_map : ∀ H : Polynomial R, gK ∣ H.map ι → g1 ∣ H := by
      intro H ⟨W, hW⟩
      obtain ⟨dW, W0, hdW_ne, hW0_eq⟩ := hclear W
      have hrel_K : (Polynomial.C (dW * d_g) * H).map ι = (Polynomial.C c_g * g1 * W0).map ι := by
        simp only [Polynomial.map_mul, Polynomial.map_C, map_mul]
        calc Polynomial.C (ι dW) * Polynomial.C (ι d_g) * H.map ι
            = Polynomial.C (ι dW) * (Polynomial.C (ι d_g) * gK * W) := by rw [hW]; ring
          _ = Polynomial.C (ι dW) * (g0.map ι * W) := by rw [hg0_eq]
          _ = g0.map ι * (Polynomial.C (ι dW) * W) := by ring
          _ = g0.map ι * W0.map ι := by rw [hW0_eq]
          _ = Polynomial.C (ι c_g) * g1.map ι * W0.map ι := by
              rw [hg0_eq1, Polynomial.map_mul, Polynomial.map_C]
      have hrel : Polynomial.C (dW * d_g) * H = g1 * (Polynomial.C c_g * W0) := by
        have := Polynomial.map_injective ι hι_inj hrel_K
        calc Polynomial.C (dW * d_g) * H = Polynomial.C c_g * g1 * W0 := this
          _ = g1 * (Polynomial.C c_g * W0) := by ring
      -- Induct on sumDeg c to cancel c from C c * H = g1 * U
      have hcancel : ∀ (N : ℕ) (c : R) (U : Polynomial R),
          c ≠ 0 → sumDeg c ≤ N → Polynomial.C c * H = g1 * U → g1 ∣ H := by
        intro N
        induction N with
        | zero =>
          intro c U hc_ne hsum0 heq
          have hcC := (sumDeg_eq_zero_iff_eq_C c).mp (by omega)
          have hcc_ne : MvPolynomial.constantCoeff c ≠ 0 := by
            intro h0; rw [h0, map_zero] at hcC; exact hc_ne hcC
          have hcu : IsUnit c := by rw [hcC]; exact (isUnit_iff_ne_zero.mpr hcc_ne).map MvPolynomial.C
          obtain ⟨u, hu⟩ := hcu
          refine ⟨Polynomial.C ((u⁻¹ : Rˣ) : R) * U, ?_⟩
          calc H = Polynomial.C ((u⁻¹ : Rˣ) : R) * (Polynomial.C ((u : Rˣ) : R) * H) := by
                rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
            _ = Polynomial.C ((u⁻¹ : Rˣ) : R) * (Polynomial.C c * H) := by rw [hu]
            _ = Polynomial.C ((u⁻¹ : Rˣ) : R) * (g1 * U) := by rw [heq]
            _ = g1 * (Polynomial.C ((u⁻¹ : Rˣ) : R) * U) := by ring
        | succ M ih =>
          intro c U hc_ne hsum heq
          by_cases hcu : IsUnit c
          · obtain ⟨u, hu⟩ := hcu
            refine ⟨Polynomial.C ((u⁻¹ : Rˣ) : R) * U, ?_⟩
            calc H = Polynomial.C ((u⁻¹ : Rˣ) : R) * (Polynomial.C ((u : Rˣ) : R) * H) := by
                  rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
              _ = Polynomial.C ((u⁻¹ : Rˣ) : R) * (Polynomial.C c * H) := by rw [hu]
              _ = Polynomial.C ((u⁻¹ : Rˣ) : R) * (g1 * U) := by rw [heq]
              _ = g1 * (Polynomial.C ((u⁻¹ : Rˣ) : R) * U) := by ring
          · obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hcu hc_ne
            have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
            obtain ⟨c', hc'⟩ := hp_dvd
            have hc'_ne : c' ≠ 0 := fun h0 => hc_ne (by rw [hc', h0, mul_zero])
            have hCp_prime : Prime (Polynomial.C p) := prime_C_of_prime hp_prime
            have hCp_dvd : Polynomial.C p ∣ g1 * U := by
              rw [← heq, hc', map_mul, mul_assoc]; exact dvd_mul_right _ _
            have hCp_U : Polynomial.C p ∣ U :=
              (hCp_prime.dvd_or_dvd hCp_dvd).resolve_left (hg1_prim p hp_prime)
            obtain ⟨U', hU'⟩ := hCp_U
            have heq' : Polynomial.C c' * H = g1 * U' := by
              have hCne : Polynomial.C p ≠ 0 := fun h0 => hp_prime.ne_zero (Polynomial.C_eq_zero.mp h0)
              apply mul_left_cancel₀ hCne
              calc Polynomial.C p * (Polynomial.C c' * H)
                  = Polynomial.C c * H := by rw [hc', map_mul, mul_assoc]
                _ = g1 * (Polynomial.C p * U') := by rw [heq, hU']
                _ = Polynomial.C p * (g1 * U') := by ring
            have hlt : sumDeg c' < sumDeg c := by
              rw [hc', sumDeg_mul hp_prime.ne_zero hc'_ne]
              have := sumDeg_pos_of_irreducible hp_prime.irreducible
              omega
            exact ih c' U' hc'_ne (by omega) heq'
      exact hcancel (sumDeg (dW * d_g)) (dW * d_g) (Polynomial.C c_g * W0)
        (mul_ne_zero hdW_ne hdg_ne) le_rfl hrel
    have hg1_P : g1 ∣ P := hdvd_of_map P (EuclideanDomain.gcd_dvd_left _ _)
    have hg1_Q : g1 ∣ Q := hdvd_of_map Q (EuclideanDomain.gcd_dvd_right _ _)
    have hg1_not_unit : ¬ IsUnit g1 := by
      intro hu
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hg1_not_unit hg1_ne
    exact hcop ⟨q, hq_irr, hq_dvd.trans hg1_P, hq_dvd.trans hg1_Q⟩

-- Explicit Sylvester matrix, Cramer/Bezout identity, degree bound, and nonvanishing
private noncomputable def sylvMat {R : Type*} [CommRing R] (P Q : Polynomial R) (m n : ℕ) :
    Matrix (Fin (n + m)) (Fin (n + m)) R :=
  fun r c =>
    if r.val < n then
      (Polynomial.X ^ r.val * P).coeff c.val
    else
      (Polynomial.X ^ (r.val - n) * Q).coeff c.val

private lemma sylvMat_bezout {R : Type*} [CommRing R] (P Q : Polynomial R) {m n : ℕ}
    (hm : P.natDegree ≤ m) (hn : Q.natDegree ≤ n) (hpos : 1 ≤ n + m) :
    ∃ (A B : Polynomial R),
      Polynomial.C (sylvMat P Q m n).det = A * P + B * Q := by
  let M : Matrix (Fin (n + m)) (Fin (n + m)) R := sylvMat P Q m n
  let MC : Matrix (Fin (n + m)) (Fin (n + m)) (Polynomial R) := M.map Polynomial.C
  let v : Fin (n + m) → Polynomial R := fun c => Polynomial.X ^ c.val
  have hmul : ∀ r : Fin (n + m),
      (MC.mulVec v) r =
        if r.val < n then Polynomial.X ^ r.val * P
        else Polynomial.X ^ (r.val - n) * Q := by
    intro r
    simp only [Matrix.mulVec, dotProduct, MC, Matrix.map_apply, v, M, sylvMat]
    split_ifs with hr
    · have hdeg : (Polynomial.X ^ r.val * P).natDegree < n + m := by
        by_cases hP0 : P = 0
        · rw [hP0, mul_zero, Polynomial.natDegree_zero]; omega
        · calc (Polynomial.X ^ r.val * P).natDegree
              ≤ (Polynomial.X ^ r.val : Polynomial R).natDegree + P.natDegree := Polynomial.natDegree_mul_le
            _ ≤ r.val + m := Nat.add_le_add (Polynomial.natDegree_X_pow_le r.val) hm
            _ < n + m := by omega
      trans (∑ k ∈ Finset.range (n + m), Polynomial.C ((Polynomial.X ^ r.val * P).coeff k) * Polynomial.X ^ k)
      · rw [← Fin.sum_univ_eq_sum_range]
      · exact (Polynomial.as_sum_range_C_mul_X_pow' (Polynomial.X ^ r.val * P) hdeg).symm
    · have hdeg : (Polynomial.X ^ (r.val - n) * Q).natDegree < n + m := by
        by_cases hQ0 : Q = 0
        · rw [hQ0, mul_zero, Polynomial.natDegree_zero]; omega
        · calc (Polynomial.X ^ (r.val - n) * Q).natDegree
              ≤ (Polynomial.X ^ (r.val - n) : Polynomial R).natDegree + Q.natDegree := Polynomial.natDegree_mul_le
            _ ≤ (r.val - n) + n := Nat.add_le_add (Polynomial.natDegree_X_pow_le (r.val - n)) hn
            _ < n + m := by omega
      trans (∑ k ∈ Finset.range (n + m), Polynomial.C ((Polynomial.X ^ (r.val - n) * Q).coeff k) * Polynomial.X ^ k)
      · rw [← Fin.sum_univ_eq_sum_range]
      · exact (Polynomial.as_sum_range_C_mul_X_pow' (Polynomial.X ^ (r.val - n) * Q) hdeg).symm
  let i0 : Fin (n + m) := ⟨0, hpos⟩
  have hadj := Matrix.adjugate_mul MC
  have hvec := congrFun (congrArg Matrix.mulVec hadj) v
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hvec
  have h0 := congrFun hvec i0
  have hdet : MC.det = Polynomial.C M.det := (RingHom.map_det Polynomial.C M).symm
  have hv0 : v i0 = 1 := by simp [v, i0]
  rw [hdet, Pi.smul_apply, hv0, smul_eq_mul, mul_one] at h0
  rw [Matrix.mulVec, dotProduct] at h0
  simp_rw [hmul] at h0
  let A : Polynomial R := ∑ r : Fin (n + m),
    if r.val < n then MC.adjugate i0 r * Polynomial.X ^ r.val else 0
  let B : Polynomial R := ∑ r : Fin (n + m),
    if r.val < n then 0 else MC.adjugate i0 r * Polynomial.X ^ (r.val - n)
  refine ⟨A, B, ?_⟩
  rw [← h0, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro r _
  split_ifs <;> ring

private lemma sylvMat_det_totalDegree_le {F : Type*} [CommRing F] {D : ℕ}
    (P Q : Polynomial (MvPolynomial (Fin D) F)) {m n d : ℕ}
    (hP : ∀ k, (P.coeff k).totalDegree ≤ d)
    (hQ : ∀ k, (Q.coeff k).totalDegree ≤ d) :
    ((sylvMat P Q m n).det).totalDegree ≤ (n + m) * d := by
  rw [Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le; intro σ _
  have hsign : ∀ (s : ℤˣ) (x : MvPolynomial (Fin D) F), (s • x).totalDegree ≤ x.totalDegree := by
    intro s x
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp
    · simp [MvPolynomial.totalDegree_neg]
  refine (hsign _ _).trans ?_
  calc (∏ r : Fin (n + m), sylvMat P Q m n (σ r) r).totalDegree
      ≤ ∑ r : Fin (n + m), (sylvMat P Q m n (σ r) r).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _r : Fin (n + m), d := by
        apply Finset.sum_le_sum; intro r _
        dsimp [sylvMat]
        split_ifs
        · rw [Polynomial.coeff_X_pow_mul']
          split_ifs
          · exact hP _
          · simp
        · rw [Polynomial.coeff_X_pow_mul']
          split_ifs
          · exact hQ _
          · simp
    _ = (n + m) * d := by simp

private lemma sylvMat_det_ne_zero {F : Type*} [Field F] {D : ℕ}
    {P Q : Polynomial (MvPolynomial (Fin D) F)}
    (hPm : 1 ≤ P.natDegree) (hQn : 1 ≤ Q.natDegree)
    (hcop : ¬ ∃ q : Polynomial (MvPolynomial (Fin D) F), Irreducible q ∧ q ∣ P ∧ q ∣ Q) :
    (sylvMat P Q P.natDegree Q.natDegree).det ≠ 0 := by
  let R := MvPolynomial (Fin D) F
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hι_inj : Function.Injective ι := IsFractionRing.injective R K
  have hPne : P ≠ 0 := fun h0 => by simp [h0] at hPm
  have hQne : Q ≠ 0 := fun h0 => by simp [h0] at hQn
  have hcopK : IsCoprime (P.map ι) (Q.map ι) := isCoprime_map_fractionRing hPne hQne hcop
  set m := P.natDegree
  set n := Q.natDegree
  intro hdet0
  let M : Matrix (Fin (n + m)) (Fin (n + m)) R := sylvMat P Q m n
  let MK : Matrix (Fin (n + m)) (Fin (n + m)) K := M.map ι
  have hdetK : MK.det = 0 := by
    have hm : MK.det = ι M.det := (RingHom.map_det ι M).symm
    rw [hm, hdet0, map_zero]
  have hex : ∃ w : Fin (n + m) → K, w ≠ 0 ∧ Matrix.vecMul w MK = 0 := by
    have htr : MK.transpose.det = 0 := by rwa [Matrix.det_transpose]
    obtain ⟨w, hw_ne, hw_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr htr
    refine ⟨w, hw_ne, ?_⟩
    rwa [← Matrix.mulVec_transpose]
  obtain ⟨w, hw_ne, hw_mul⟩ := hex
  let A : Polynomial K := ∑ i : Fin n, Polynomial.C (w (Fin.castAdd m i)) * Polynomial.X ^ i.val
  let B : Polynomial K := ∑ j : Fin m, Polynomial.C (w (Fin.natAdd n j)) * Polynomial.X ^ j.val
  have hA_coeff : ∀ k : ℕ, A.coeff k = if h : k < n then w (Fin.castAdd m ⟨k, h⟩) else 0 := by
    intro k
    simp only [A, poly_finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hk : k < n
    · rw [dif_pos hk, Finset.sum_eq_single ⟨k, hk⟩ (fun i _ hi => if_neg (fun h => hi (Fin.ext h.symm)))
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    · rw [dif_neg hk, Finset.sum_eq_zero (fun i _ => if_neg (fun h => hk (by omega)))]
  have hB_coeff : ∀ k : ℕ, B.coeff k = if h : k < m then w (Fin.natAdd n ⟨k, h⟩) else 0 := by
    intro k
    simp only [B, poly_finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hk : k < m
    · rw [dif_pos hk, Finset.sum_eq_single ⟨k, hk⟩ (fun j _ hj => if_neg (fun h => hj (Fin.ext h.symm)))
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    · rw [dif_neg hk, Finset.sum_eq_zero (fun j _ => if_neg (fun h => hk (by omega)))]
  have hA_deg : A.natDegree < n := by
    by_cases hA0 : A = 0
    · rw [hA0, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.natDegree_lt_iff_degree_lt hA0, Polynomial.degree_lt_iff_coeff_zero]
      intro k hk
      rw [hA_coeff, dif_neg (by omega)]
  have hB_deg : B.natDegree < m := by
    by_cases hB0 : B = 0
    · rw [hB0, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.natDegree_lt_iff_degree_lt hB0, Polynomial.degree_lt_iff_coeff_zero]
      intro k hk
      rw [hB_coeff, dif_neg (by omega)]
  have hAB_ne : A ≠ 0 ∨ B ≠ 0 := by
    by_contra hboth
    push_neg at hboth
    apply hw_ne; funext r
    by_cases hr : r.val < n
    · have h1 := hA_coeff r.val
      rw [hboth.1, Polynomial.coeff_zero, dif_pos hr] at h1
      have hre : Fin.castAdd m ⟨r.val, hr⟩ = r := Fin.ext rfl
      rw [hre] at h1; exact h1.symm
    · have hr2 : r.val - n < m := by omega
      have h1 := hB_coeff (r.val - n)
      rw [hboth.2, Polynomial.coeff_zero, dif_pos hr2] at h1
      have hre : Fin.natAdd n ⟨r.val - n, hr2⟩ = r := Fin.ext (by simp; omega)
      rw [hre] at h1; exact h1.symm
  have hPK_deg : (P.map ι).natDegree = m := Polynomial.natDegree_map_eq_of_injective hι_inj P
  have hQK_deg : (Q.map ι).natDegree = n := Polynomial.natDegree_map_eq_of_injective hι_inj Q
  have hsum_zero : A * P.map ι + B * Q.map ι = 0 := by
    ext k
    rw [Polynomial.coeff_zero]
    by_cases hk : k < n + m
    · have hrow := congrFun hw_mul ⟨k, hk⟩
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, MK, Matrix.map_apply, M, sylvMat] at hrow
      rw [Fin.sum_univ_add] at hrow
      rw [Polynomial.coeff_add]
      have hAP : (A * P.map ι).coeff k =
          ∑ i : Fin n, w (Fin.castAdd m i) * ι ((Polynomial.X ^ i.val * P).coeff k) := by
        simp only [A, Finset.sum_mul, poly_finset_sum_coeff]
        apply Finset.sum_congr rfl; intro i _
        rw [mul_assoc, Polynomial.coeff_C_mul]
        congr 1
        rw [← Polynomial.map_X ι, ← Polynomial.map_pow, ← Polynomial.map_mul, Polynomial.coeff_map]
      have hBQ : (B * Q.map ι).coeff k =
          ∑ j : Fin m, w (Fin.natAdd n j) * ι ((Polynomial.X ^ j.val * Q).coeff k) := by
        simp only [B, Finset.sum_mul, poly_finset_sum_coeff]
        apply Finset.sum_congr rfl; intro j _
        rw [mul_assoc, Polynomial.coeff_C_mul]
        congr 1
        rw [← Polynomial.map_X ι, ← Polynomial.map_pow, ← Polynomial.map_mul, Polynomial.coeff_map]
      rw [hAP, hBQ]
      convert hrow using 1
      congr 1
      · apply Finset.sum_congr rfl; intro i _
        simp [i.2]
      · apply Finset.sum_congr rfl; intro j _
        have hnot : ¬ (n + j.val < n) := by omega
        simp [hnot]
    · rw [Polynomial.coeff_add]
      have h1 : (A * P.map ι).coeff k = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        calc (A * P.map ι).natDegree ≤ A.natDegree + (P.map ι).natDegree := Polynomial.natDegree_mul_le
          _ < n + m := by omega
          _ ≤ k := by omega
      have h2 : (B * Q.map ι).coeff k = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        calc (B * Q.map ι).natDegree ≤ B.natDegree + (Q.map ι).natDegree := Polynomial.natDegree_mul_le
          _ < m + n := by omega
          _ ≤ k := by omega
      rw [h1, h2, add_zero]
  have hP_dvd_B : P.map ι ∣ B := by
    have hP_dvd_BQ : P.map ι ∣ B * Q.map ι := ⟨-A, by
      have : B * Q.map ι = -(A * P.map ι) := eq_neg_of_add_eq_zero_right hsum_zero
      rw [this]; ring⟩
    exact hcopK.dvd_of_dvd_mul_right hP_dvd_BQ
  have hB0 : B = 0 := by
    by_contra hBne
    have hle := Polynomial.natDegree_le_of_dvd hP_dvd_B hBne
    omega
  have hA0 : A = 0 := by
    rw [hB0, zero_mul, add_zero] at hsum_zero
    have hPK_ne : P.map ι ≠ 0 := fun h0 => hPne (Polynomial.map_injective ι hι_inj (by simpa using h0))
    exact (mul_eq_zero.mp hsum_zero).resolve_right hPK_ne
  rcases hAB_ne with h | h <;> exact h (by assumption)

-- Non-associate irreducible factors of a nonzero polynomial in MvPolynomial (Fin D) F
private lemma exists_finset_irred_factors {F : Type*} [Field F] {D : ℕ} :
    ∀ (N : ℕ) (r : MvPolynomial (Fin D) F),
      r ≠ 0 → sumDeg r ≤ N →
      ∃ Ps : Finset (MvPolynomial (Fin D) F),
        Ps.card ≤ N ∧ (∀ q ∈ Ps, Irreducible q) ∧
        ∀ p : MvPolynomial (Fin D) F, Irreducible p → p ∣ r → ∃ q ∈ Ps, q ∣ p ∧ p ∣ q := by
  intro N
  induction N with
  | zero =>
    intro r hr_ne hsum0
    refine ⟨∅, by simp, fun q hq => absurd hq (Finset.notMem_empty _), ?_⟩
    intro p hp_irr hp_dvd
    have hrC := (sumDeg_eq_zero_iff_eq_C r).mp (by omega)
    have hrc_ne : MvPolynomial.constantCoeff r ≠ 0 := by
      intro h0; rw [h0, map_zero] at hrC; exact hr_ne hrC
    have hru : IsUnit r := by rw [hrC]; exact (isUnit_iff_ne_zero.mpr hrc_ne).map MvPolynomial.C
    exact absurd (isUnit_of_dvd_unit hp_dvd hru) hp_irr.not_isUnit
  | succ M ih =>
    intro r hr_ne hsum
    by_cases hru : IsUnit r
    · refine ⟨∅, by simp, fun q hq => absurd hq (Finset.notMem_empty _), ?_⟩
      intro p hp_irr hp_dvd
      exact absurd (isUnit_of_dvd_unit hp_dvd hru) hp_irr.not_isUnit
    · obtain ⟨q₀, hq₀_irr, hq₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hru hr_ne
      have hq₀_prime : Prime q₀ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq₀_irr
      obtain ⟨r', hr'⟩ := hq₀_dvd
      have hr'_ne : r' ≠ 0 := fun h0 => hr_ne (by rw [hr', h0, mul_zero])
      have hlt : sumDeg r' < sumDeg r := by
        rw [hr', sumDeg_mul hq₀_prime.ne_zero hr'_ne]
        have := sumDeg_pos_of_irreducible hq₀_prime.irreducible
        omega
      obtain ⟨Ps', hPs'_card, hPs'_irr, hPs'_cov⟩ := ih r' hr'_ne (by omega)
      refine ⟨insert q₀ Ps', (Finset.card_insert_le _ _).trans (by omega), ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact hq₀_prime.irreducible
        · exact hPs'_irr q hq'
      · intro p hp_irr hp_dvd
        have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
        rw [hr'] at hp_dvd
        rcases hp_prime.dvd_or_dvd hp_dvd with hpq₀ | hpr'
        · refine ⟨q₀, Finset.mem_insert_self _ _, ?_, hpq₀⟩
          obtain ⟨u, hu⟩ := hpq₀
          rcases hq₀_prime.irreducible.isUnit_or_isUnit hu with hpu | huu
          · exact absurd hpu hp_irr.not_isUnit
          · obtain ⟨v, hv⟩ := huu
            refine ⟨(v⁻¹ : (MvPolynomial (Fin D) F)ˣ), ?_⟩
            calc p = p * ((v : (MvPolynomial (Fin D) F)ˣ) * (v⁻¹ : (MvPolynomial (Fin D) F)ˣ)) := by
                  rw [Units.mul_inv, mul_one]
              _ = q₀ * (v⁻¹ : (MvPolynomial (Fin D) F)ˣ) := by rw [← mul_assoc, hv, ← hu]
        · obtain ⟨q, hqPs, hqp, hpq⟩ := hPs'_cov p hp_irr hpr'
          exact ⟨q, Finset.mem_insert_of_mem hqPs, hqp, hpq⟩

-- Coprime descent for a pair of nonzero coprime polynomials over a field F
private lemma coprime_descent_pair_field {F : Type*} [Field F] (D d : ℕ)
    {P Q : MvPolynomial (Fin (D + 1)) F}
    (hPdeg : P.totalDegree ≤ d) (hQdeg : Q.totalDegree ≤ d)
    (hPne : P ≠ 0) (hQne : Q ≠ 0)
    (hcop : ¬ ∃ q : MvPolynomial (Fin (D + 1)) F, Irreducible q ∧ q ∣ P ∧ q ∣ Q) :
    ∃ S : Finset F, S.card ≤ 2 * d + (2 * D * d ^ 2 + D * d) * d ∧
      ∀ a : F, a ∉ S →
        evalHead P a ≠ 0 ∧ evalHead Q a ≠ 0 ∧
        ¬ ∃ q : MvPolynomial (Fin D) F, Irreducible q ∧ q ∣ evalHead P a ∧ q ∣ evalHead Q a := by
  let R := MvPolynomial (Fin D) F
  let e := MvPolynomial.finSuccEquiv F D
  let P1 : Polynomial R := e P
  let Q1 : Polynomial R := e Q
  have hP1_ne : P1 ≠ 0 := fun h0 => hPne (e.map_eq_zero_iff.mp h0)
  have hQ1_ne : Q1 ≠ 0 := fun h0 => hQne (e.map_eq_zero_iff.mp h0)
  have hP1_deg : P1.natDegree ≤ d := (finSuccEquiv_natDegree_le P).trans hPdeg
  have hQ1_deg : Q1.natDegree ≤ d := (finSuccEquiv_natDegree_le Q).trans hQdeg
  have hcop1 : ¬ ∃ q : Polynomial R, Irreducible q ∧ q ∣ P1 ∧ q ∣ Q1 := by
    rintro ⟨q, hq_irr, hqP, hqQ⟩
    apply hcop
    refine ⟨e.symm q, ?_, ?_, ?_⟩
    · exact (MulEquiv.irreducible_iff e.symm.toMulEquiv).mpr hq_irr
    · obtain ⟨u, hu⟩ := hqP
      refine ⟨e.symm u, ?_⟩
      have := congrArg e.symm hu
      simpa [P1] using this
    · obtain ⟨u, hu⟩ := hqQ
      refine ⟨e.symm u, ?_⟩
      have := congrArg e.symm hu
      simpa [Q1] using this
  -- Bad a where evalHead P a = 0 or evalHead Q a = 0 (at most 2*d)
  have hroots_fin : ∀ (H : Polynomial R), H ≠ 0 → H.natDegree ≤ d →
      ∃ S : Finset F, S.card ≤ d ∧ ∀ a : F, a ∉ S → Polynomial.eval (MvPolynomial.C a) H ≠ 0 := by
    intro H hHne hHdeg
    let pre : Finset F := H.roots.toFinset.filterMap (fun r : R =>
      if r = MvPolynomial.C (MvPolynomial.constantCoeff r) then some (MvPolynomial.constantCoeff r) else none)
      (by
        intro r1 r2 c h1 h2
        simp only [Option.mem_def] at h1 h2
        split_ifs at h1 with hc1
        split_ifs at h2 with hc2
        have e1 : MvPolynomial.constantCoeff r1 = c := Option.some.inj h1
        have e2 : MvPolynomial.constantCoeff r2 = c := Option.some.inj h2
        rw [hc1, hc2, e1, e2])
    refine ⟨pre, ?_, ?_⟩
    · have hcard : pre.card ≤ H.roots.toFinset.card := by
        refine Finset.card_le_card_of_injOn (MvPolynomial.C : F → R) ?_
          (fun a _ b _ h => MvPolynomial.C_injective (Fin D) F h)
        intro a ha
        rw [Finset.mem_coe, Finset.mem_filterMap] at ha
        obtain ⟨r, hr, hfr⟩ := ha
        split_ifs at hfr with hrc
        have hac : MvPolynomial.constantCoeff r = a := Option.some.inj hfr
        rw [Finset.mem_coe, ← hac, ← hrc]
        exact hr
      calc pre.card ≤ H.roots.toFinset.card := hcard
        _ ≤ H.roots.card := Multiset.toFinset_card_le _
        _ ≤ H.natDegree := Polynomial.card_roots' H
        _ ≤ d := hHdeg
    · intro a ha h0
      apply ha
      rw [Finset.mem_filterMap]
      refine ⟨MvPolynomial.C a, ?_, by simp⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hHne]
      exact h0
  obtain ⟨SP, hSP_card, hSP⟩ := hroots_fin P1 hP1_ne hP1_deg
  obtain ⟨SQ, hSQ_card, hSQ⟩ := hroots_fin Q1 hQ1_ne hQ1_deg
  -- For any irreducible q ∈ R, the set of a ∈ F with q ∣ evalHead P a ∧ q ∣ evalHead Q a has size ≤ d
  have hbad_for_q : ∀ q : R, Irreducible q →
      ∃ Sq : Finset F, Sq.card ≤ d ∧ ∀ a : F, a ∉ Sq → ¬ (q ∣ evalHead P a ∧ q ∣ evalHead Q a) := by
    intro q hq_irr
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hCq_irr : Irreducible (Polynomial.C q) := (prime_C_of_prime hq_prime).irreducible
    have hnot_both : ¬ Polynomial.C q ∣ P1 ∨ ¬ Polynomial.C q ∣ Q1 := by
      by_contra hboth; push_neg at hboth
      exact hcop1 ⟨Polynomial.C q, hCq_irr, hboth.1, hboth.2⟩
    have hfor_one : ∀ (H : Polynomial R), H.natDegree ≤ d → ¬ Polynomial.C q ∣ H →
        ∃ Sq : Finset F, Sq.card ≤ d ∧ ∀ a : F, a ∉ Sq → ¬ q ∣ Polynomial.eval (MvPolynomial.C a) H := by
      intro H hHdeg hndvd
      have hspan : (Ideal.span ({q} : Set R)).IsPrime :=
        (Ideal.span_singleton_prime hq_prime.ne_zero).mpr hq_prime
      letI : (Ideal.span ({q} : Set R)).IsPrime := hspan
      let π : R →+* R ⧸ Ideal.span ({q} : Set R) := Ideal.Quotient.mk _
      have hπC_inj : Function.Injective (π.comp (MvPolynomial.C : F →+* R)) :=
        RingHom.injective (π.comp (MvPolynomial.C : F →+* R))
      let Hq : Polynomial (R ⧸ Ideal.span ({q} : Set R)) := H.map π
      have hHq_ne : Hq ≠ 0 := by
        intro h0
        apply hndvd
        have hdvd_c : ∀ n, q ∣ H.coeff n := by
          intro n
          have hn := congrArg (fun g : Polynomial (R ⧸ Ideal.span ({q} : Set R)) => g.coeff n) h0
          simp only [Hq, Polynomial.coeff_map, Polynomial.coeff_zero] at hn
          rw [← Ideal.mem_span_singleton]
          exact Ideal.Quotient.eq_zero_iff_mem.mp hn
        exact (Polynomial.C_dvd_iff_dvd_coeff q H).mpr hdvd_c
      have hHq_deg : Hq.natDegree ≤ d := Polynomial.natDegree_map_le.trans hHdeg
      let pre : Finset F := Hq.roots.toFinset.filterMap (fun r =>
        if h : ∃ a : F, π (MvPolynomial.C a) = r then some (Classical.choose h) else none)
        (by
          intro r1 r2 c h1 h2
          simp only [Option.mem_def] at h1 h2
          split_ifs at h1 with he1
          split_ifs at h2 with he2
          have e1 : Classical.choose he1 = c := Option.some.inj h1
          have e2 : Classical.choose he2 = c := Option.some.inj h2
          rw [← Classical.choose_spec he1, ← Classical.choose_spec he2, e1, e2])
      refine ⟨pre, ?_, ?_⟩
      · have hcard : pre.card ≤ Hq.roots.toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun a : F => π (MvPolynomial.C a)) ?_
            (fun a _ b _ h => hπC_inj h)
          intro a ha
          rw [Finset.mem_coe, Finset.mem_filterMap] at ha
          obtain ⟨r, hr, hfr⟩ := ha
          split_ifs at hfr with hex
          have hac : Classical.choose hex = a := Option.some.inj hfr
          dsimp only
          rw [Finset.mem_coe, ← hac, Classical.choose_spec hex]
          exact hr
        calc pre.card ≤ Hq.roots.toFinset.card := hcard
          _ ≤ Hq.roots.card := Multiset.toFinset_card_le _
          _ ≤ Hq.natDegree := Polynomial.card_roots' Hq
          _ ≤ d := hHq_deg
      · intro a ha hqdvd
        apply ha
        rw [Finset.mem_filterMap]
        refine ⟨π (MvPolynomial.C a), ?_, ?_⟩
        · rw [Multiset.mem_toFinset, Polynomial.mem_roots hHq_ne]
          rw [Polynomial.IsRoot, Polynomial.eval_map_apply]
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          exact hqdvd
        · have hex : ∃ b : F, π (MvPolynomial.C b) = π (MvPolynomial.C a) := ⟨a, rfl⟩
          rw [dif_pos hex]
          exact congrArg some (hπC_inj (Classical.choose_spec hex))
    rcases hnot_both with hndP | hndQ
    · obtain ⟨Sq, hSq_card, hSq⟩ := hfor_one P1 hP1_deg hndP
      exact ⟨Sq, hSq_card, fun a ha h => hSq a ha h.1⟩
    · obtain ⟨Sq, hSq_card, hSq⟩ := hfor_one Q1 hQ1_deg hndQ
      exact ⟨Sq, hSq_card, fun a ha h => hSq a ha h.2⟩
  -- Produce a nonzero R-element res of sumDeg ≤ 2*D*d^2 + D*d divisible by every common factor of evalHead P a, evalHead Q a
  have hres : ∃ res : R, res ≠ 0 ∧ sumDeg res ≤ 2 * D * d ^ 2 + D * d ∧
      ∀ (a : F) (q : R), q ∣ evalHead P a → q ∣ evalHead Q a → q ∣ res := by
    by_cases hP0 : P1.natDegree = 0
    · refine ⟨P1.coeff 0, fun h0 => hP1_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hP0, h0, map_zero]), ?_, ?_⟩
      · calc sumDeg (P1.coeff 0) ≤ D * (P1.coeff 0).totalDegree := sumDeg_le_mul_totalDegree _
          _ ≤ D * d := Nat.mul_le_mul_left D ((finSuccEquiv_coeff_totalDegree_le P 0).trans hPdeg)
          _ ≤ 2 * D * d ^ 2 + D * d := by omega
      · intro a q hqP _
        have hEq : evalHead P a = P1.coeff 0 := by
          unfold evalHead
          conv_lhs => rw [show MvPolynomial.finSuccEquiv F D P = P1 from rfl,
            Polynomial.eq_C_of_natDegree_eq_zero hP0]
          simp
        rwa [← hEq]
    · by_cases hQ0 : Q1.natDegree = 0
      · refine ⟨Q1.coeff 0, fun h0 => hQ1_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hQ0, h0, map_zero]), ?_, ?_⟩
        · calc sumDeg (Q1.coeff 0) ≤ D * (Q1.coeff 0).totalDegree := sumDeg_le_mul_totalDegree _
            _ ≤ D * d := Nat.mul_le_mul_left D ((finSuccEquiv_coeff_totalDegree_le Q 0).trans hQdeg)
            _ ≤ 2 * D * d ^ 2 + D * d := by omega
        · intro a q _ hqQ
          have hEq : evalHead Q a = Q1.coeff 0 := by
            unfold evalHead
            conv_lhs => rw [show MvPolynomial.finSuccEquiv F D Q = Q1 from rfl,
              Polynomial.eq_C_of_natDegree_eq_zero hQ0]
            simp
          rwa [← hEq]
      · have hPm : 1 ≤ P1.natDegree := by omega
        have hQn : 1 ≤ Q1.natDegree := by omega
        set res : R := (sylvMat P1 Q1 P1.natDegree Q1.natDegree).det
        have hres_ne : res ≠ 0 := sylvMat_det_ne_zero hPm hQn hcop1
        obtain ⟨A, B, hbez⟩ := sylvMat_bezout P1 Q1 le_rfl le_rfl (by omega)
        have hres_deg : res.totalDegree ≤ 2 * d ^ 2 := by
          calc res.totalDegree
              ≤ (Q1.natDegree + P1.natDegree) * d :=
                sylvMat_det_totalDegree_le P1 Q1
                  (fun k => (finSuccEquiv_coeff_totalDegree_le P k).trans hPdeg)
                  (fun k => (finSuccEquiv_coeff_totalDegree_le Q k).trans hQdeg)
            _ ≤ (d + d) * d := Nat.mul_le_mul_right d (by omega)
            _ = 2 * d ^ 2 := by ring
        refine ⟨res, hres_ne, ?_, ?_⟩
        · calc sumDeg res ≤ D * res.totalDegree := sumDeg_le_mul_totalDegree res
            _ ≤ D * (2 * d ^ 2) := Nat.mul_le_mul_left D hres_deg
            _ ≤ 2 * D * d ^ 2 + D * d := by nlinarith
        · intro a q hqP hqQ
          have hev := congrArg (Polynomial.eval (MvPolynomial.C a)) hbez
          simp only [Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_mul] at hev
          change res = Polynomial.eval (MvPolynomial.C a) A * evalHead P a +
              Polynomial.eval (MvPolynomial.C a) B * evalHead Q a at hev
          rw [hev]
          exact dvd_add (dvd_mul_of_dvd_right hqP _) (dvd_mul_of_dvd_right hqQ _)
  obtain ⟨res, hres_ne, hres_deg, hres_dvd⟩ := hres
  obtain ⟨Ps, hPs_card, hPs_irr, hPs_cov⟩ :=
    exists_finset_irred_factors (2 * D * d ^ 2 + D * d) res hres_ne hres_deg
  let B : Finset F := Ps.biUnion (fun q =>
    if hq : Irreducible q then Classical.choose (hbad_for_q q hq) else ∅)
  let S_all : Finset F := SP ∪ SQ ∪ B
  refine ⟨S_all, ?_, ?_⟩
  · have hbi : B.card ≤ (2 * D * d ^ 2 + D * d) * d := by
      calc B.card
          ≤ ∑ q ∈ Ps, (if hq : Irreducible q then Classical.choose (hbad_for_q q hq) else ∅).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _q ∈ Ps, d := by
            apply Finset.sum_le_sum; intro q hq
            have hqi := hPs_irr q hq
            rw [dif_pos hqi]
            exact (Classical.choose_spec (hbad_for_q q hqi)).1
        _ = Ps.card * d := by simp
        _ ≤ (2 * D * d ^ 2 + D * d) * d := Nat.mul_le_mul_right d hPs_card
    calc S_all.card
        ≤ (SP ∪ SQ).card + B.card := Finset.card_union_le _ _
      _ ≤ (SP.card + SQ.card) + B.card := Nat.add_le_add_right (Finset.card_union_le SP SQ) _
      _ ≤ (d + d) + (2 * D * d ^ 2 + D * d) * d := Nat.add_le_add (Nat.add_le_add hSP_card hSQ_card) hbi
      _ = 2 * d + (2 * D * d ^ 2 + D * d) * d := by ring
  · intro a ha
    have haSP : a ∉ SP := fun h => ha (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have haSQ : a ∉ SQ := fun h => ha (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    refine ⟨hSP a haSP, hSQ a haSQ, ?_⟩
    rintro ⟨p, hp_irr, hpP, hpQ⟩
    have hp_res : p ∣ res := hres_dvd a p hpP hpQ
    obtain ⟨q, hqPs, hqp, _⟩ := hPs_cov p hp_irr hp_res
    have hqi := hPs_irr q hqPs
    have haSq : a ∉ Classical.choose (hbad_for_q q hqi) := by
      intro hmem
      apply ha
      apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      exact ⟨q, hqPs, by rwa [dif_pos hqi]⟩
    exact (Classical.choose_spec (hbad_for_q q hqi)).2 a haSq ⟨hqp.trans hpP, hqp.trans hpQ⟩

-- Second baby Nullstellensatz for a coprime pair over a finite field F (uniform constant!)
private noncomputable def pairConst : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k + 1, d => pairConst k d + ((2 * d + (2 * k * d ^ 2 + k * d) * d : ℕ) : ℝ) * ((k : ℝ) * (d : ℝ))

private lemma pairConst_nonneg : ∀ (D d : ℕ), 0 ≤ pairConst D d := by
  intro D
  induction D with
  | zero => intro _; simp [pairConst]
  | succ k ih =>
    intro d
    simp only [pairConst]
    have := ih d
    positivity

private lemma babynull2_pair_field {F : Type*} [Field F] [Fintype F] :
    ∀ (D d : ℕ) (P Q : MvPolynomial (Fin D) F),
      P.totalDegree ≤ d → Q.totalDegree ≤ d →
      P ≠ 0 → Q ≠ 0 →
      (¬ ∃ q : MvPolynomial (Fin D) F, Irreducible q ∧ q ∣ P ∧ q ∣ Q) →
      (((Finset.univ : Finset (Fin D → F)).filter
          (fun x => MvPolynomial.eval x P = 0 ∧ MvPolynomial.eval x Q = 0)).card : ℝ) /
        ((Fintype.card F : ℝ) ^ D) ≤ pairConst D d / ((Fintype.card F : ℝ) ^ 2) := by
  intro D
  induction D with
  | zero =>
    intro d P Q _ _ hPne _ _
    have hdeg0 : P.totalDegree = 0 := by
      rw [MvPolynomial.totalDegree]; apply Finset.sup_eq_zero.mpr; intro s _
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; simp
    have hPC : P = MvPolynomial.C (MvPolynomial.constantCoeff P) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hc_ne : MvPolynomial.constantCoeff P ≠ 0 := fun h0 => hPne (by rw [hPC, h0, map_zero])
    have hempty : (Finset.univ : Finset (Fin 0 → F)).filter
        (fun x => MvPolynomial.eval x P = 0 ∧ MvPolynomial.eval x Q = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ h; rw [hPC, MvPolynomial.eval_C] at h; exact hc_ne h.1
    rw [hempty]; simp [pairConst]
  | succ k ih =>
    intro d P Q hPdeg hQdeg hPne hQne hcop
    set Ck : ℝ := pairConst k d
    have hCk_nn : 0 ≤ Ck := pairConst_nonneg k d
    let K : ℕ := 2 * d + (2 * k * d ^ 2 + k * d) * d
    have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    obtain ⟨S, hScard, hS⟩ := coprime_descent_pair_field k d hPdeg hQdeg hPne hQne hcop
    -- For every a : F, at least one of evalHead P a and evalHead Q a is nonzero!
    have hne_one : ∀ a : F, evalHead P a ≠ 0 ∨ evalHead Q a ≠ 0 := by
      intro a
      by_contra hboth; push_neg at hboth
      let e := MvPolynomial.finSuccEquiv F k
      let Xsub : Polynomial (MvPolynomial (Fin k) F) := Polynomial.X - Polynomial.C (MvPolynomial.C a)
      have hdvdP : Xsub ∣ e P := Polynomial.dvd_iff_isRoot.mpr hboth.1
      have hdvdQ : Xsub ∣ e Q := Polynomial.dvd_iff_isRoot.mpr hboth.2
      have hX_irr : Irreducible Xsub := Polynomial.irreducible_X_sub_C (MvPolynomial.C a)
      apply hcop
      refine ⟨e.symm Xsub, (MulEquiv.irreducible_iff e.symm.toMulEquiv).mpr hX_irr, ?_, ?_⟩
      · obtain ⟨u, hu⟩ := hdvdP
        refine ⟨e.symm u, ?_⟩
        have := congrArg e.symm hu; simpa [e] using this
      · obtain ⟨u, hu⟩ := hdvdQ
        refine ⟨e.symm u, ?_⟩
        have := congrArg e.symm hu; simpa [e] using this
    let eFin : (Fin (k + 1) → F) ≃ F × (Fin k → F) :=
      { toFun := fun x => (x 0, fun j => x j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun x => by funext i; refine Fin.cases rfl (fun j => rfl) i
        right_inv := fun p => Prod.ext rfl (by funext j; rfl) }
    have hcard_eq : ((Finset.univ : Finset (Fin (k + 1) → F)).filter
        (fun x => MvPolynomial.eval x P = 0 ∧ MvPolynomial.eval x Q = 0)).card =
      ∑ a : F, ((Finset.univ : Finset (Fin k → F)).filter
        (fun y => MvPolynomial.eval y (evalHead P a) = 0 ∧ MvPolynomial.eval y (evalHead Q a) = 0)).card := by
      have h1 : ((Finset.univ : Finset (Fin (k + 1) → F)).filter
          (fun x => MvPolynomial.eval x P = 0 ∧ MvPolynomial.eval x Q = 0)).card =
        ((Finset.univ : Finset (F × (Fin k → F))).filter
          (fun p => MvPolynomial.eval p.2 (evalHead P p.1) = 0 ∧ MvPolynomial.eval p.2 (evalHead Q p.1) = 0)).card := by
        apply Finset.card_bij (fun x _ => eFin x)
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [eval_evalHead, eval_evalHead]
          have hcons : Fin.cons (eFin x).1 (eFin x).2 = x := eFin.left_inv x
          rw [hcons]; exact hx.2
        · intro x1 _ x2 _ h; exact eFin.injective h
        · intro p hp
          rw [Finset.mem_filter] at hp
          refine ⟨eFin.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eFin.apply_symm_apply p⟩
          change MvPolynomial.eval (Fin.cons p.1 p.2) P = 0 ∧ MvPolynomial.eval (Fin.cons p.1 p.2) Q = 0
          rw [← eval_evalHead, ← eval_evalHead]; exact hp.2
      rw [h1]
      simp_rw [Finset.card_filter, Fintype.sum_prod_type]
    rw [hcard_eq, Nat.cast_sum, pow_succ, ← div_div, Finset.sum_div]
    have hterm : ∀ a : F,
        (((Finset.univ : Finset (Fin k → F)).filter
          (fun y => MvPolynomial.eval y (evalHead P a) = 0 ∧ MvPolynomial.eval y (evalHead Q a) = 0)).card : ℝ) /
          ((Fintype.card F : ℝ) ^ k) ≤
        (if a ∈ S then ((k : ℝ) * (d : ℝ)) / (Fintype.card F : ℝ) else Ck / ((Fintype.card F : ℝ) ^ 2)) := by
      intro a
      by_cases ha : a ∈ S
      · rw [if_pos ha]
        rcases hne_one a with hPa | hQa
        · have hsub : ((Finset.univ : Finset (Fin k → F)).filter
              (fun y => MvPolynomial.eval y (evalHead P a) = 0 ∧ MvPolynomial.eval y (evalHead Q a) = 0)).card ≤
            ((Finset.univ : Finset (Fin k → F)).filter
              (fun y => MvPolynomial.eval y (evalHead P a) = 0)).card :=
            Finset.card_le_card (fun y hy => by
              rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.1⟩)
          calc _ ≤ (((Finset.univ : Finset (Fin k → F)).filter
                (fun y => MvPolynomial.eval y (evalHead P a) = 0)).card : ℝ) / ((Fintype.card F : ℝ) ^ k) := by
                  gcongr
            _ ≤ ((k : ℝ) * (d : ℝ)) / (Fintype.card F : ℝ) :=
                  schwartz_zippel_univ k d (evalHead P a) ((evalHead_totalDegree_le P a).trans hPdeg) hPa
        · have hsub : ((Finset.univ : Finset (Fin k → F)).filter
              (fun y => MvPolynomial.eval y (evalHead P a) = 0 ∧ MvPolynomial.eval y (evalHead Q a) = 0)).card ≤
            ((Finset.univ : Finset (Fin k → F)).filter
              (fun y => MvPolynomial.eval y (evalHead Q a) = 0)).card :=
            Finset.card_le_card (fun y hy => by
              rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.2⟩)
          calc _ ≤ (((Finset.univ : Finset (Fin k → F)).filter
                (fun y => MvPolynomial.eval y (evalHead Q a) = 0)).card : ℝ) / ((Fintype.card F : ℝ) ^ k) := by
                  gcongr
            _ ≤ ((k : ℝ) * (d : ℝ)) / (Fintype.card F : ℝ) :=
                  schwartz_zippel_univ k d (evalHead Q a) ((evalHead_totalDegree_le Q a).trans hQdeg) hQa
      · rw [if_neg ha]
        obtain ⟨hPa, hQa, hcop_a⟩ := hS a ha
        exact ih d (evalHead P a) (evalHead Q a)
          ((evalHead_totalDegree_le P a).trans hPdeg)
          ((evalHead_totalDegree_le Q a).trans hQdeg) hPa hQa hcop_a
    have hsum_le : ∑ a : F,
        (((Finset.univ : Finset (Fin k → F)).filter
          (fun y => MvPolynomial.eval y (evalHead P a) = 0 ∧ MvPolynomial.eval y (evalHead Q a) = 0)).card : ℝ) /
          ((Fintype.card F : ℝ) ^ k) ≤
      (K : ℝ) * (((k : ℝ) * (d : ℝ)) / (Fintype.card F : ℝ)) +
        (Fintype.card F : ℝ) * (Ck / ((Fintype.card F : ℝ) ^ 2)) := by
      calc _ ≤ ∑ a : F, (if a ∈ S then ((k : ℝ) * (d : ℝ)) / (Fintype.card F : ℝ) else Ck / ((Fintype.card F : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun a _ => hterm a
        _ ≤ ∑ a : F, ((if a ∈ S then ((k : ℝ) * (d : ℝ)) / (Fintype.card F : ℝ) else 0) +
              Ck / ((Fintype.card F : ℝ) ^ 2)) := by
            apply Finset.sum_le_sum; intro a _
            split_ifs
            · have : (0 : ℝ) ≤ Ck / ((Fintype.card F : ℝ) ^ 2) := by positivity
              linarith
            · linarith
        _ = (S.card : ℝ) * (((k : ℝ) * (d : ℝ)) / (Fintype.card F : ℝ)) +
              (Fintype.card F : ℝ) * (Ck / ((Fintype.card F : ℝ) ^ 2)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            congr 1
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have : Finset.univ.filter (fun a : F => a ∈ S) = S := by ext a; simp
            rw [this]
        _ ≤ (K : ℝ) * (((k : ℝ) * (d : ℝ)) / (Fintype.card F : ℝ)) +
              (Fintype.card F : ℝ) * (Ck / ((Fintype.card F : ℝ) ^ 2)) := by
            gcongr
    calc _ ≤ ((K : ℝ) * (((k : ℝ) * (d : ℝ)) / (Fintype.card F : ℝ)) +
              (Fintype.card F : ℝ) * (Ck / ((Fintype.card F : ℝ) ^ 2))) / (Fintype.card F : ℝ) :=
          div_le_div_of_nonneg_right hsum_le (le_of_lt hq_pos)
      _ = pairConst (k + 1) d / ((Fintype.card F : ℝ) ^ 2) := by
          have hqne : (Fintype.card F : ℝ) ≠ 0 := ne_of_gt hq_pos
          simp only [pairConst, Ck, K]
          field_simp; ring

private lemma totalDegree_map_le {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le; intro s hs
  have hne : (MvPolynomial.map f p).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  rw [MvPolynomial.coeff_map] at hne
  have hp : p.coeff s ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
  exact Finset.le_sup (f := fun m : σ →₀ ℕ => m.sum (fun _ e => e))
    (MvPolynomial.mem_support_iff.mpr hp)

-- Linear-case bound over ZMod p (proves both Lemma D.11 and Lemma 9.5(c)!)
private lemma linear_case_bound (D d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Q : MvPolynomial (Fin D) ℤ),
        Q.totalDegree ≤ d →
      ∀ (p : ℕ) (hp : Nat.Prime p),
        haveI : NeZero p := ⟨hp.ne_zero⟩
        (∃ i : Fin D, IsLinearCoprimeIn p (modP p Q) i) →
        |localFactor p (fun _ : Fin 1 => Q) - 1 / (p : ℝ)| ≤ C / ((p : ℝ) ^ 2) := by
  by_cases hD : D = 0
  · subst hD
    refine ⟨0, le_rfl, ?_⟩
    intro Q _ p _ ⟨i, _⟩
    exact Fin.elim0 i
  obtain ⟨Dm, hDm⟩ := Nat.exists_eq_succ_of_ne_zero hD
  subst hDm
  refine ⟨pairConst Dm d + (Dm : ℝ) * (d : ℝ), by have := pairConst_nonneg Dm d; positivity, ?_⟩
  intro Q hQdeg p hp ⟨i, P1, P0, hQeq, hP1_ne, hcop⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  -- Index equivalence between {k : Fin (Dm + 1) // k ≠ i} and Fin Dm via Fin.succAbove i
  let eIdx : Fin Dm ≃ {k : Fin (Dm + 1) // k ≠ i} :=
    { toFun := fun j => ⟨i.succAbove j, Fin.succAbove_ne i j⟩
      invFun := fun k => i.predAbove ⟨k.1.val, by omega⟩ |> fun _ =>
        Classical.choose (Fin.exists_succAbove_eq k.2)
      left_inv := fun j => by
        dsimp only
        have h := Classical.choose_spec (Fin.exists_succAbove_eq (Fin.succAbove_ne i j))
        exact Fin.succAbove_right_injective h
      right_inv := fun k => by
        dsimp only
        exact Subtype.ext (Classical.choose_spec (Fin.exists_succAbove_eq k.2)) }
  let P1' : MvPolynomial (Fin Dm) (ZMod p) := MvPolynomial.rename eIdx.symm P1
  let P0' : MvPolynomial (Fin Dm) (ZMod p) := MvPolynomial.rename eIdx.symm P0
  have hQ_mod_deg : (modP p Q).totalDegree ≤ d :=
    (totalDegree_map_le _ _).trans hQdeg
  -- Show P1'.totalDegree ≤ d and P0'.totalDegree ≤ d
  have hP1'_deg : P1'.totalDegree ≤ d := by
    have h1 : P1'.totalDegree ≤ P1.totalDegree := MvPolynomial.totalDegree_rename_le _ _
    refine h1.trans ((le_trans ?_ hQ_mod_deg))
    rw [MvPolynomial.totalDegree]
    apply Finset.sup_le; intro s hs
    let t : Fin (Dm + 1) →₀ ℕ := Finsupp.mapDomain Subtype.val s + Finsupp.single i 1
    have ht_i : t i = 1 := by
      simp only [t, Finsupp.add_apply, Finsupp.single_eq_same]
      have h0 : Finsupp.mapDomain Subtype.val s i = 0 := by
        rw [Finsupp.mapDomain_notin_range]
        rintro ⟨k, hk⟩; exact k.2 hk
      omega
    have hcoeff_P0 : (MvPolynomial.rename Subtype.val P0).coeff t = 0 := by
      rw [MvPolynomial.coeff_rename_eq_zero]
      intro u hu
      have hi0 : Finsupp.mapDomain Subtype.val u i = 0 := by
        rw [Finsupp.mapDomain_notin_range]; rintro ⟨k, hk⟩; exact k.2 hk
      rw [hu] at hi0; omega
    have hcoeff_P1 : (MvPolynomial.rename Subtype.val P1 * MvPolynomial.X i).coeff t =
        P1.coeff s := by
      rw [MvPolynomial.coeff_mul_X', if_pos (Finsupp.mem_support_iff.mpr (by omega))]
      have htsub : t - Finsupp.single i 1 = Finsupp.mapDomain Subtype.val s := by
        ext k; simp [t]
      rw [htsub, MvPolynomial.coeff_rename_mapDomain _ Subtype.val_injective]
    have hcoeff_ne : (modP p Q).coeff t ≠ 0 := by
      rw [hQeq, MvPolynomial.coeff_add, hcoeff_P1, hcoeff_P0, add_zero]
      exact MvPolynomial.mem_support_iff.mp hs
    have ht_mem : t ∈ (modP p Q).support := MvPolynomial.mem_support_iff.mpr hcoeff_ne
    have ht_le : t.sum (fun _ e => e) ≤ (modP p Q).totalDegree :=
      Finset.le_sup (f := fun m : Fin (Dm + 1) →₀ ℕ => m.sum (fun _ e => e)) ht_mem
    have hs_le : s.sum (fun _ e => e) ≤ t.sum (fun _ e => e) := by
      have hmap : (Finsupp.mapDomain Subtype.val s).sum (fun _ e => e) = s.sum (fun _ e => e) :=
        Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
      rw [← hmap, Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
      apply Finset.sum_le_sum; intro k _
      simp [t]
    exact hs_le.trans ht_le
  have hP0'_deg : P0'.totalDegree ≤ d := by
    have h1 : P0'.totalDegree ≤ P0.totalDegree := MvPolynomial.totalDegree_rename_le _ _
    refine h1.trans (le_trans ?_ hQ_mod_deg)
    rw [MvPolynomial.totalDegree]
    apply Finset.sup_le; intro s hs
    let t : Fin (Dm + 1) →₀ ℕ := Finsupp.mapDomain Subtype.val s
    have ht_i : t i = 0 := by
      rw [Finsupp.mapDomain_notin_range]; rintro ⟨k, hk⟩; exact k.2 hk
    have hcoeff_P1 : (MvPolynomial.rename Subtype.val P1 * MvPolynomial.X i).coeff t = 0 := by
      rw [MvPolynomial.coeff_mul_X', if_neg (fun h => by have := Finsupp.mem_support_iff.mp h; omega)]
    have hcoeff_P0 : (MvPolynomial.rename Subtype.val P0).coeff t = P0.coeff s :=
      MvPolynomial.coeff_rename_mapDomain _ Subtype.val_injective _ _
    have hcoeff_ne : (modP p Q).coeff t ≠ 0 := by
      rw [hQeq, MvPolynomial.coeff_add, hcoeff_P1, hcoeff_P0, zero_add]
      exact MvPolynomial.mem_support_iff.mp hs
    have ht_mem : t ∈ (modP p Q).support := MvPolynomial.mem_support_iff.mpr hcoeff_ne
    have ht_le : t.sum (fun _ e => e) ≤ (modP p Q).totalDegree :=
      Finset.le_sup (f := fun m : Fin (Dm + 1) →₀ ℕ => m.sum (fun _ e => e)) ht_mem
    have hmap : t.sum (fun _ e => e) = s.sum (fun _ e => e) :=
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
    omega
  have hP1'_ne : P1' ≠ 0 := by
    intro h0
    apply hP1_ne
    have := congrArg (MvPolynomial.rename eIdx) h0
    simpa [P1', MvPolynomial.rename_rename] using this
  have hcop' : ¬ ∃ q : MvPolynomial (Fin Dm) (ZMod p), Irreducible q ∧ q ∣ P1' ∧ q ∣ P0' := by
    rintro ⟨q, hq_irr, hq1, hq0⟩
    let rEquiv := MvPolynomial.renameEquiv (ZMod p) eIdx
    have hru : IsUnit (rEquiv q) := hcop (rEquiv q)
      (by
        obtain ⟨u, hu⟩ := hq1
        refine ⟨rEquiv u, ?_⟩
        have := congrArg rEquiv hu
        simpa [rEquiv, P1', MvPolynomial.rename_rename] using this)
      (by
        obtain ⟨u, hu⟩ := hq0
        refine ⟨rEquiv u, ?_⟩
        have := congrArg rEquiv hu
        simpa [rEquiv, P0', MvPolynomial.rename_rename] using this)
    exact ((MulEquiv.irreducible_iff rEquiv.toMulEquiv).mpr hq_irr).not_isUnit hru
  -- Reindex Fin (Dm + 1) → ZMod p via (Fin Dm → ZMod p) × ZMod p using Fin.insertNth i
  let eTuple : (Fin (Dm + 1) → ZMod p) ≃ (Fin Dm → ZMod p) × ZMod p :=
    { toFun := fun x => (fun j => x (i.succAbove j), x i)
      invFun := fun pt => i.insertNth pt.2 pt.1
      left_inv := fun x => by
        funext k
        by_cases hk : k = i
        · subst hk; simp
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
          simp
      right_inv := fun pt => Prod.ext (by funext j; simp) (by simp) }
  have heval_lin : ∀ (y : Fin Dm → ZMod p) (t : ZMod p),
      MvPolynomial.eval (eTuple.symm (y, t)) (modP p Q) =
        MvPolynomial.eval y P1' * t + MvPolynomial.eval y P0' := by
    intro y t
    rw [hQeq, map_add, map_mul, MvPolynomial.eval_X]
    have hxi : eTuple.symm (y, t) i = t := by simp [eTuple]
    rw [hxi]
    have hren : ∀ (H : MvPolynomial {k : Fin (Dm + 1) // k ≠ i} (ZMod p)),
        MvPolynomial.eval (eTuple.symm (y, t)) (MvPolynomial.rename Subtype.val H) =
        MvPolynomial.eval y (MvPolynomial.rename eIdx.symm H) := by
      intro H
      rw [MvPolynomial.eval_rename, MvPolynomial.eval_rename]
      apply congrArg (fun f => MvPolynomial.eval f H)
      funext k
      have hk_eq : eIdx (eIdx.symm k) = k := eIdx.apply_symm_apply k
      have hval : i.succAbove (eIdx.symm k) = k.1 := congrArg Subtype.val hk_eq
      change eTuple.symm (y, t) k.1 = y (eIdx.symm k)
      rw [← hval]
      simp [eTuple]
    rw [hren P1, hren P0]
  -- Count roots by partitioning y : Fin Dm → ZMod p into A (P1' ≠ 0), B (P1' = 0 ∧ P0' ≠ 0), C (P1' = 0 ∧ P0' = 0)
  let Aset : Finset (Fin Dm → ZMod p) := Finset.univ.filter (fun y => MvPolynomial.eval y P1' ≠ 0)
  let Z1set : Finset (Fin Dm → ZMod p) := Finset.univ.filter (fun y => MvPolynomial.eval y P1' = 0)
  let Cset : Finset (Fin Dm → ZMod p) := Finset.univ.filter (fun y => MvPolynomial.eval y P1' = 0 ∧ MvPolynomial.eval y P0' = 0)
  have hcount : ((Finset.univ : Finset (Fin (Dm + 1) → ZMod p)).filter
      (fun x => ∀ j ∈ (Finset.univ : Finset (Fin 1)), MvPolynomial.eval x (modP p Q) = 0)).card =
      Aset.card + p * Cset.card := by
    have h1 : ((Finset.univ : Finset (Fin (Dm + 1) → ZMod p)).filter
        (fun x => ∀ j ∈ (Finset.univ : Finset (Fin 1)), MvPolynomial.eval x (modP p Q) = 0)).card =
      ∑ y : Fin Dm → ZMod p, ((Finset.univ : Finset (ZMod p)).filter
        (fun t => MvPolynomial.eval y P1' * t + MvPolynomial.eval y P0' = 0)).card := by
      have hbij : ((Finset.univ : Finset (Fin (Dm + 1) → ZMod p)).filter
          (fun x => ∀ j ∈ (Finset.univ : Finset (Fin 1)), MvPolynomial.eval x (modP p Q) = 0)).card =
        ((Finset.univ : Finset ((Fin Dm → ZMod p) × ZMod p)).filter
          (fun pt => MvPolynomial.eval pt.1 P1' * pt.2 + MvPolynomial.eval pt.1 P0' = 0)).card := by
        apply Finset.card_bij (fun x _ => eTuple x)
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [← heval_lin, eTuple.symm_apply_apply]
          exact hx.2 0 (Finset.mem_univ 0)
        · intro x1 _ x2 _ h; exact eTuple.injective h
        · intro pt hpt
          rw [Finset.mem_filter] at hpt
          refine ⟨eTuple.symm pt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => ?_⟩, eTuple.apply_symm_apply pt⟩
          rw [heval_lin]; exact hpt.2
      rw [hbij]
      simp_rw [Finset.card_filter, Fintype.sum_prod_type]
    rw [h1]
    have hfiber : ∀ y : Fin Dm → ZMod p,
        ((Finset.univ : Finset (ZMod p)).filter
          (fun t => MvPolynomial.eval y P1' * t + MvPolynomial.eval y P0' = 0)).card =
        (if MvPolynomial.eval y P1' ≠ 0 then 1 else 0) +
        p * (if MvPolynomial.eval y P1' = 0 ∧ MvPolynomial.eval y P0' = 0 then 1 else 0) := by
      intro y
      by_cases h1y : MvPolynomial.eval y P1' = 0
      · by_cases h0y : MvPolynomial.eval y P0' = 0
        · simp [h1y, h0y]
        · simp [h1y, h0y]
      · simp only [h1y, ne_eq, not_false_eq_true, ↓reduceIte, false_and, mul_zero, add_zero]
        have huniq : (Finset.univ : Finset (ZMod p)).filter
            (fun t => MvPolynomial.eval y P1' * t + MvPolynomial.eval y P0' = 0) =
            {-(MvPolynomial.eval y P0') / MvPolynomial.eval y P1'} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro ht
            have : MvPolynomial.eval y P1' * t = -MvPolynomial.eval y P0' := eq_neg_of_add_eq_zero_left ht
            rw [eq_div_iff h1y, mul_comm]; exact this
          · rintro rfl
            rw [mul_div_cancel₀ _ h1y]; ring
        rw [huniq, Finset.card_singleton]
    simp_rw [hfiber, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter]
    rfl
  have hAZ : Aset.card + Z1set.card = p ^ Dm := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin Dm → ZMod p)))
      (p := fun y => MvPolynomial.eval y P1' = 0)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] at htot
    change Z1set.card + Aset.card = p ^ Dm at htot
    omega
  -- Express localFactor - 1/p in terms of Cset and Z1set
  have hlf_diff : localFactor p (fun _ : Fin 1 => Q) - 1 / (p : ℝ) =
      (Cset.card : ℝ) / ((p : ℝ) ^ Dm) - (Z1set.card : ℝ) / ((p : ℝ) ^ (Dm + 1)) := by
    unfold localFactor localFactorSub
    rw [hcount]
    have hA_r : (Aset.card : ℝ) = (p : ℝ) ^ Dm - (Z1set.card : ℝ) := by
      have : (Aset.card : ℝ) + (Z1set.card : ℝ) = (p : ℝ) ^ Dm := by exact_mod_cast hAZ
      linarith
    push_cast
    rw [hA_r, pow_succ]
    have hpne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
    field_simp; ring
  rw [hlf_diff]
  have hZ1_bound : (Z1set.card : ℝ) / ((p : ℝ) ^ (Dm + 1)) ≤ ((Dm : ℝ) * (d : ℝ)) / ((p : ℝ) ^ 2) := by
    have hsz := schwartz_zippel_univ (F := ZMod p) Dm d P1' hP1'_deg hP1'_ne
    simp only [ZMod.card] at hsz
    have hsz' : (Z1set.card : ℝ) / ((p : ℝ) ^ Dm) ≤ ((Dm : ℝ) * (d : ℝ)) / (p : ℝ) := by
      convert hsz
    rw [pow_succ, ← div_div, sq, ← div_div]
    exact div_le_div_of_nonneg_right hsz' (le_of_lt hp_pos)
  have hC_bound : (Cset.card : ℝ) / ((p : ℝ) ^ Dm) ≤ pairConst Dm d / ((p : ℝ) ^ 2) := by
    by_cases hP0'_ne : P0' ≠ 0
    · have hbn := babynull2_pair_field (F := ZMod p) Dm d P1' P0' hP1'_deg hP0'_deg hP1'_ne hP0'_ne hcop'
      simp only [ZMod.card] at hbn
      convert hbn
    · push_neg at hP0'_ne
      -- P0' = 0 and P1', 0 are coprime -> P1' has no irreducible factor -> P1' is a unit (nonzero constant) -> Cset = ∅!
      have hP1'_unit : IsUnit P1' := by
        by_contra hnu
        obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hP1'_ne
        exact hcop' ⟨q, hq_irr, hq_dvd, by rw [hP0'_ne]; exact dvd_zero q⟩
      have hP1'_eval_ne : ∀ y : Fin Dm → ZMod p, MvPolynomial.eval y P1' ≠ 0 := by
        intro y
        have hu : IsUnit (MvPolynomial.eval y P1') := hP1'_unit.map (MvPolynomial.eval y)
        exact hu.ne_zero
      have hempty : Cset = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y _ hy; exact hP1'_eval_ne y hy.1
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      exact div_nonneg (pairConst_nonneg Dm d) (by positivity)
  have htri : |(Cset.card : ℝ) / ((p : ℝ) ^ Dm) - (Z1set.card : ℝ) / ((p : ℝ) ^ (Dm + 1))| ≤
      (Cset.card : ℝ) / ((p : ℝ) ^ Dm) + (Z1set.card : ℝ) / ((p : ℝ) ^ (Dm + 1)) := by
    have h1 : 0 ≤ (Cset.card : ℝ) / ((p : ℝ) ^ Dm) := by positivity
    have h2 : 0 ≤ (Z1set.card : ℝ) / ((p : ℝ) ^ (Dm + 1)) := by positivity
    rw [abs_le]; constructor <;> linarith
  calc |(Cset.card : ℝ) / ((p : ℝ) ^ Dm) - (Z1set.card : ℝ) / ((p : ℝ) ^ (Dm + 1))|
      ≤ (Cset.card : ℝ) / ((p : ℝ) ^ Dm) + (Z1set.card : ℝ) / ((p : ℝ) ^ (Dm + 1)) := htri
    _ ≤ pairConst Dm d / ((p : ℝ) ^ 2) + ((Dm : ℝ) * (d : ℝ)) / ((p : ℝ) ^ 2) := add_le_add hC_bound hZ1_bound
    _ = (pairConst Dm d + (Dm : ℝ) * (d : ℝ)) / ((p : ℝ) ^ 2) := (add_div _ _ _).symm

-- Proof of claim_17 (Lemma D.11)
theorem prove_claim_17 : claim_17 := by
  intro D d
  obtain ⟨C, hC_nn, hC⟩ := linear_case_bound D d
  refine ⟨C, hC_nn, ?_⟩
  intro P hPdeg p hp ⟨i, _, hlin⟩
  exact hC P hPdeg p hp ⟨i, hlin⟩

-- Proof of claim_3 (Lemma 9.5)
theorem prove_claim_3 : claim_3 := by
  intro D J d
  obtain ⟨Clin, hClin_nn, hClin⟩ := linear_case_bound D d
  let C : ℝ := max (max Clin (pairConst D d)) (max ((D : ℝ) * (d : ℝ)) ((J : ℝ) * ((D : ℝ) * (d : ℝ))))
  have hC_nn : 0 ≤ C := le_trans hClin_nn (le_trans (le_max_left _ _) (le_max_left _ _))
  have hClin_le : Clin ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hpair_le : pairConst D d ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hDd_le : (D : ℝ) * (d : ℝ) ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hJDd_le : (J : ℝ) * ((D : ℝ) * (d : ℝ)) ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C, hC_nn, ?_⟩
  intro P hPdeg p hp S
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  -- Part (b) helper: single polynomial bound when modP p (P j) ≠ 0
  have hsingle : ∀ j : Fin J, modP p (P j) ≠ 0 →
      (((Finset.univ : Finset (Fin D → ZMod p)).filter
          (fun x => MvPolynomial.eval x (modP p (P j)) = 0)).card : ℝ) / ((p : ℝ) ^ D) ≤
        ((D : ℝ) * (d : ℝ)) / (p : ℝ) := by
    intro j hj
    have hsz := schwartz_zippel_univ (F := ZMod p) D d (modP p (P j))
      ((totalDegree_map_le _ _).trans (hPdeg j)) hj
    simp only [ZMod.card] at hsz
    convert hsz
  -- Helper: IsGoodPrime implies not IsTerriblePrime
  have hgood_ne : IsGoodPrime p P → ∀ j : Fin J, modP p (P j) ≠ 0 := by
    intro hgood j h0
    obtain ⟨i, P1, P0, hEq, hP1_ne, _⟩ := hgood.2 j
    rw [h0] at hEq
    -- Coefficient of X i^1 gives P1 = 0!
    apply hP1_ne
    ext s
    let t : Fin D →₀ ℕ := Finsupp.mapDomain Subtype.val s + Finsupp.single i 1
    have hcoeff0 : (0 : MvPolynomial (Fin D) (ZMod p)).coeff t = 0 := by simp
    rw [hEq, MvPolynomial.coeff_add] at hcoeff0
    have hP0_0 : (MvPolynomial.rename Subtype.val P0).coeff t = 0 := by
      rw [MvPolynomial.coeff_rename_eq_zero]
      intro u hu
      have hi0 : Finsupp.mapDomain Subtype.val u i = 0 := by
        rw [Finsupp.mapDomain_notin_range]; rintro ⟨k, hk⟩; exact k.2 hk
      have hti : t i = 1 := by
        simp only [t, Finsupp.add_apply, Finsupp.single_eq_same]
        have : Finsupp.mapDomain Subtype.val s i = 0 := by
          rw [Finsupp.mapDomain_notin_range]; rintro ⟨k, hk⟩; exact k.2 hk
        omega
      rw [hu] at hi0; omega
    have hP1_c : (MvPolynomial.rename Subtype.val P1 * MvPolynomial.X i).coeff t =
        P1.coeff s := by
      have hti : t i = 1 := by
        simp only [t, Finsupp.add_apply, Finsupp.single_eq_same]
        have : Finsupp.mapDomain Subtype.val s i = 0 := by
          rw [Finsupp.mapDomain_notin_range]; rintro ⟨k, hk⟩; exact k.2 hk
        omega
      rw [MvPolynomial.coeff_mul_X', if_pos (Finsupp.mem_support_iff.mpr (by omega))]
      have htsub : t - Finsupp.single i 1 = Finsupp.mapDomain Subtype.val s := by
        ext k; simp [t]
      rw [htsub, MvPolynomial.coeff_rename_mapDomain _ Subtype.val_injective]
    rw [hP1_c, hP0_0, add_zero] at hcoeff0
    change P1.coeff s = (0 : MvPolynomial {k : Fin D // k ≠ i} (ZMod p)).coeff s
    simp [hcoeff0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (a) |S| = 0 -> localFactorSub = 1
    intro hS0
    have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
    subst hSe
    unfold localFactorSub
    simp only [Finset.notMem_empty, false_implies, implies_true, Finset.filter_true_of_mem,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
    exact div_self (by positivity)
  · -- (b) |S| ≥ 1 and not terrible -> localFactorSub ≤ C / p
    intro hS1 hnt
    obtain ⟨j, hjS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hj_ne : modP p (P j) ≠ 0 := fun h0 => hnt ⟨j, h0⟩
    unfold localFactorSub
    have hsub : ((Finset.univ : Finset (Fin D → ZMod p)).filter
        (fun x => ∀ k ∈ S, MvPolynomial.eval x (modP p (P k)) = 0)).card ≤
      ((Finset.univ : Finset (Fin D → ZMod p)).filter
        (fun x => MvPolynomial.eval x (modP p (P j)) = 0)).card :=
      Finset.card_le_card (fun x hx => by
        rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2 j hjS⟩)
    calc _ ≤ (((Finset.univ : Finset (Fin D → ZMod p)).filter
          (fun x => MvPolynomial.eval x (modP p (P j)) = 0)).card : ℝ) / ((p : ℝ) ^ D) := by gcongr
      _ ≤ ((D : ℝ) * (d : ℝ)) / (p : ℝ) := hsingle j hj_ne
      _ ≤ C / (p : ℝ) := div_le_div_of_nonneg_right hDd_le (le_of_lt hp_pos)
  · -- (c) |S| = 1 and good -> |localFactorSub - 1/p| ≤ C / p^2
    intro hS1 hgood
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hS1
    have heq : localFactorSub p P {j} = localFactor p (fun _ : Fin 1 => P j) := by
      unfold localFactor localFactorSub
      congr 1; congr 1; congr 1
      ext x; simp
    rw [heq]
    calc |localFactor p (fun _ : Fin 1 => P j) - 1 / (p : ℝ)|
        ≤ Clin / ((p : ℝ) ^ 2) := hClin (P j) (hPdeg j) p hp (hgood.2 j)
      _ ≤ C / ((p : ℝ) ^ 2) := div_le_div_of_nonneg_right hClin_le (by positivity)
  · -- (d) |S| > 1 and good -> localFactorSub ≤ C / p^2
    intro hS1 hgood
    obtain ⟨j1, hj1, j2, hj2, hne⟩ := Finset.one_lt_card.mp hS1
    have hsub : ((Finset.univ : Finset (Fin D → ZMod p)).filter
        (fun x => ∀ k ∈ S, MvPolynomial.eval x (modP p (P k)) = 0)).card ≤
      ((Finset.univ : Finset (Fin D → ZMod p)).filter
        (fun x => MvPolynomial.eval x (modP p (P j1)) = 0 ∧ MvPolynomial.eval x (modP p (P j2)) = 0)).card :=
      Finset.card_le_card (fun x hx => by
        rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2 j1 hj1, hx.2 j2 hj2⟩)
    have hbn := babynull2_pair_field (F := ZMod p) D d (modP p (P j1)) (modP p (P j2))
      ((totalDegree_map_le _ _).trans (hPdeg j1))
      ((totalDegree_map_le _ _).trans (hPdeg j2))
      (hgood_ne hgood j1) (hgood_ne hgood j2)
      (fun ⟨q, hq_irr, h1, h2⟩ => hq_irr.not_isUnit (hgood.1 j1 j2 hne q h1 h2))
    simp only [ZMod.card] at hbn
    unfold localFactorSub
    calc _ ≤ (((Finset.univ : Finset (Fin D → ZMod p)).filter
          (fun x => MvPolynomial.eval x (modP p (P j1)) = 0 ∧ MvPolynomial.eval x (modP p (P j2)) = 0)).card : ℝ) /
          ((p : ℝ) ^ D) := by gcongr
      _ ≤ pairConst D d / ((p : ℝ) ^ 2) := by convert hbn
      _ ≤ C / ((p : ℝ) ^ 2) := div_le_div_of_nonneg_right hpair_le (by positivity)
  · -- (e) terrible -> compLocalFactor = 0
    intro ⟨j, hj0⟩
    unfold compLocalFactor
    have hempty : (Finset.univ : Finset (Fin D → ZMod p)).filter
        (fun x => ∀ k : Fin J, MvPolynomial.eval x (modP p (P k)) ≠ 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hall
      exact hall j (by rw [hj0, map_zero])
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
  · -- (f) not terrible -> |compLocalFactor - 1| ≤ C / p
    intro hnt
    unfold compLocalFactor
    let compSet := (Finset.univ : Finset (Fin D → ZMod p)).filter
      (fun x => ∀ j : Fin J, MvPolynomial.eval x (modP p (P j)) ≠ 0)
    let badSet := (Finset.univ : Finset (Fin D → ZMod p)).filter
      (fun x => ∃ j : Fin J, MvPolynomial.eval x (modP p (P j)) = 0)
    have hsum_card : compSet.card + badSet.card = p ^ D := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin D → ZMod p)))
        (p := fun x => ∀ j : Fin J, MvPolynomial.eval x (modP p (P j)) ≠ 0)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] at htot
      have hbad_eq : (Finset.univ : Finset (Fin D → ZMod p)).filter
          (fun x => ¬ ∀ j : Fin J, MvPolynomial.eval x (modP p (P j)) ≠ 0) = badSet := by
        ext x; simp [badSet]
      rwa [hbad_eq] at htot
    have hbad_sub : badSet ⊆ Finset.univ.biUnion (fun j : Fin J =>
        (Finset.univ : Finset (Fin D → ZMod p)).filter (fun x => MvPolynomial.eval x (modP p (P j)) = 0)) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨j, hj⟩ := hx.2
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hj⟩⟩
    have hbad_le : (badSet.card : ℝ) / ((p : ℝ) ^ D) ≤ ((J : ℝ) * ((D : ℝ) * (d : ℝ))) / (p : ℝ) := by
      have hcard_le : badSet.card ≤ ∑ j : Fin J,
          ((Finset.univ : Finset (Fin D → ZMod p)).filter
            (fun x => MvPolynomial.eval x (modP p (P j)) = 0)).card :=
        (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
      calc (badSet.card : ℝ) / ((p : ℝ) ^ D)
          ≤ (∑ j : Fin J, (((Finset.univ : Finset (Fin D → ZMod p)).filter
              (fun x => MvPolynomial.eval x (modP p (P j)) = 0)).card : ℝ)) / ((p : ℝ) ^ D) := by
                gcongr; exact_mod_cast hcard_le
        _ = ∑ j : Fin J, (((Finset.univ : Finset (Fin D → ZMod p)).filter
              (fun x => MvPolynomial.eval x (modP p (P j)) = 0)).card : ℝ) / ((p : ℝ) ^ D) :=
              Finset.sum_div _ _ _
        _ ≤ ∑ _j : Fin J, ((D : ℝ) * (d : ℝ)) / (p : ℝ) :=
              Finset.sum_le_sum fun j _ => hsingle j (fun h0 => hnt ⟨j, h0⟩)
        _ = ((J : ℝ) * ((D : ℝ) * (d : ℝ))) / (p : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]; ring
    have hdiff : (compSet.card : ℝ) / ((p : ℝ) ^ D) - 1 = -((badSet.card : ℝ) / ((p : ℝ) ^ D)) := by
      have hsum_r : (compSet.card : ℝ) + (badSet.card : ℝ) = (p : ℝ) ^ D := by exact_mod_cast hsum_card
      have hpD : (p : ℝ) ^ D ≠ 0 := by positivity
      field_simp; linarith
    rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
    exact hbad_le.trans (div_le_div_of_nonneg_right hJDd_le (le_of_lt hp_pos))

-- Proof of claim_16 (Lemma D.10: Crude local bound, for all D, J, d)
private lemma mvpoly_factor_roots_list {F : Type*} [Field F] {D : ℕ} :
    ∀ (N : ℕ) (f : MvPolynomial (Fin D) F),
      f ≠ 0 → f.totalDegree ≤ N →
      ∃ L : List (MvPolynomial (Fin D) F),
        L.length ≤ f.totalDegree ∧
        (∀ q ∈ L, Irreducible q ∧ q.totalDegree ≤ f.totalDegree ∧ q ∣ f) ∧
        (∀ x : Fin D → F, MvPolynomial.eval x f = 0 → ∃ q ∈ L, MvPolynomial.eval x q = 0) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro f hf_ne hf_deg
    by_cases hfu : IsUnit f
    · refine ⟨[], by simp, by simp, ?_⟩
      intro x hx
      exact absurd hx (hfu.map (MvPolynomial.eval x)).ne_zero
    · obtain ⟨q, hq_irr, r, hr⟩ := WfDvdMonoid.exists_irreducible_factor hfu hf_ne
      have hq_ne : q ≠ 0 := hq_irr.ne_zero
      have hr_ne : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hr; exact hf_ne hr
      have hdeg_add : f.totalDegree = q.totalDegree + r.totalDegree := by
        rw [hr, MvPolynomial.totalDegree_mul_of_isDomain hq_ne hr_ne]
      have hq_pos : 1 ≤ q.totalDegree := by
        by_contra h0
        have hdeg0 : q.totalDegree = 0 := by omega
        have hqC : q = MvPolynomial.C (MvPolynomial.constantCoeff q) :=
          MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
        have hc_ne : MvPolynomial.constantCoeff q ≠ 0 := fun hc0 =>
          hq_ne (by rw [hqC, hc0, map_zero])
        exact hq_irr.not_isUnit (by rw [hqC]; exact (isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C)
      have hr_lt : r.totalDegree < N := by omega
      obtain ⟨Lr, hLr_len, hLr_mem, hLr_eval⟩ := ih r.totalDegree hr_lt r hr_ne le_rfl
      refine ⟨q :: Lr, ?_, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu'
        · exact ⟨hq_irr, by omega, ⟨r, hr⟩⟩
        · obtain ⟨hu_irr, hu_deg, hu_dvd⟩ := hLr_mem u hu'
          exact ⟨hu_irr, by omega, dvd_trans hu_dvd ⟨q, by rw [hr, mul_comm]⟩⟩
      · intro x hx
        rw [hr, map_mul] at hx
        rcases mul_eq_zero.mp hx with hqx | hrx
        · exact ⟨q, List.mem_cons_self, hqx⟩
        · obtain ⟨u, huL, hux⟩ := hLr_eval x hrx
          exact ⟨u, List.mem_cons_of_mem q huL, hux⟩

theorem prove_claim_16 : claim_16 := by
  intro D d
  let C : ℝ := max ((D : ℝ) * (d : ℝ)) ((d : ℝ) * pairConst D d)
  have hC_nn : 0 ≤ C := le_trans (by positivity : (0 : ℝ) ≤ (D : ℝ) * (d : ℝ)) (le_max_left _ _)
  have hDd_le : (D : ℝ) * (d : ℝ) ≤ C := le_max_left _ _
  have hpair_le : (d : ℝ) * pairConst D d ≤ C := le_max_right _ _
  refine ⟨C, hC_nn, ?_⟩
  intro J P hPdeg p hp
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (i) all vanish mod p -> localFactor = 1
    intro hall
    unfold localFactor localFactorSub
    have hfilt : (Finset.univ : Finset (Fin D → ZMod p)).filter
        (fun x => ∀ j ∈ (Finset.univ : Finset (Fin J)), MvPolynomial.eval x (modP p (P j)) = 0) =
        Finset.univ := by
      ext x; simp [hall]
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
    exact div_self (by positivity)
  · -- (ii) at least one vanishes mod p -> compLocalFactor = 0
    intro ⟨j, hj0⟩
    unfold compLocalFactor
    have hempty : (Finset.univ : Finset (Fin D → ZMod p)).filter
        (fun x => ∀ k : Fin J, MvPolynomial.eval x (modP p (P k)) ≠ 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hall
      exact hall j (by rw [hj0, map_zero])
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
  · -- (iii) at least one is a nonzero constant mod p -> localFactor = 0
    intro ⟨j, c, hc_ne, hjc⟩
    unfold localFactor localFactorSub
    have hempty : (Finset.univ : Finset (Fin D → ZMod p)).filter
        (fun x => ∀ k ∈ (Finset.univ : Finset (Fin J)), MvPolynomial.eval x (modP p (P k)) = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hall
      have hx := hall j (Finset.mem_univ j)
      rw [hjc, MvPolynomial.eval_C] at hx
      exact hc_ne hx
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
  · -- (iv) at least one is non-constant mod p -> localFactor ≤ C / p
    intro ⟨j, hjnc⟩
    have hj_ne : modP p (P j) ≠ 0 := by
      intro h0; exact hjnc ⟨0, by rw [h0, map_zero]⟩
    have hsz := schwartz_zippel_univ (F := ZMod p) D d (modP p (P j))
      ((totalDegree_map_le _ _).trans (hPdeg j)) hj_ne
    simp only [ZMod.card] at hsz
    have hsz' : (((Finset.univ : Finset (Fin D → ZMod p)).filter
        (fun x => MvPolynomial.eval x (modP p (P j)) = 0)).card : ℝ) / ((p : ℝ) ^ D) ≤
        ((D : ℝ) * (d : ℝ)) / (p : ℝ) := by
      convert hsz
    unfold localFactor localFactorSub
    have hsub : ((Finset.univ : Finset (Fin D → ZMod p)).filter
        (fun x => ∀ k ∈ (Finset.univ : Finset (Fin J)), MvPolynomial.eval x (modP p (P k)) = 0)).card ≤
      ((Finset.univ : Finset (Fin D → ZMod p)).filter
        (fun x => MvPolynomial.eval x (modP p (P j)) = 0)).card :=
      Finset.card_le_card (fun x hx => by
        rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2 j (Finset.mem_univ j)⟩)
    calc _ ≤ (((Finset.univ : Finset (Fin D → ZMod p)).filter
          (fun x => MvPolynomial.eval x (modP p (P j)) = 0)).card : ℝ) / ((p : ℝ) ^ D) := by gcongr
      _ ≤ ((D : ℝ) * (d : ℝ)) / (p : ℝ) := hsz'
      _ ≤ C / (p : ℝ) := div_le_div_of_nonneg_right hDd_le (le_of_lt hp_pos)
  · -- (v) jointly coprime mod p -> localFactor ≤ C / p^2
    intro hcop
    have hex_ne : ∃ j0 : Fin J, modP p (P j0) ≠ 0 := by
      by_contra hall
      push_neg at hall
      have h0u : IsUnit (0 : MvPolynomial (Fin D) (ZMod p)) :=
        hcop 0 (fun j => by dsimp only; rw [hall j])
      exact not_isUnit_zero h0u
    obtain ⟨j0, hj0_ne⟩ := hex_ne
    have hf_deg : (modP p (P j0)).totalDegree ≤ d := (totalDegree_map_le _ _).trans (hPdeg j0)
    obtain ⟨L, hL_len, hL_mem, hL_eval⟩ :=
      mvpoly_factor_roots_list (modP p (P j0)).totalDegree (modP p (P j0)) hj0_ne le_rfl
    have hq_partner : ∀ q ∈ L, ∃ jq : Fin J,
        modP p (P jq) ≠ 0 ∧
        (¬ ∃ t : MvPolynomial (Fin D) (ZMod p), Irreducible t ∧ t ∣ q ∧ t ∣ modP p (P jq)) := by
      intro q hqL
      obtain ⟨hq_irr, _, _⟩ := hL_mem q hqL
      have hnot_all : ¬ ∀ j : Fin J, q ∣ modP p (P j) := fun hall =>
        hq_irr.not_isUnit (hcop q hall)
      push_neg at hnot_all
      obtain ⟨jq, hq_ndvd⟩ := hnot_all
      refine ⟨jq, fun h0 => hq_ndvd (by rw [h0]; exact dvd_zero q), ?_⟩
      rintro ⟨t, ht_irr, ⟨u, hu⟩, htjq⟩
      rcases hq_irr.isUnit_or_isUnit hu with htu | huu
      · exact ht_irr.not_isUnit htu
      · obtain ⟨v, hv⟩ := huu.exists_right_inv
        have hqt : q ∣ t := ⟨v, by symm; rw [hu, mul_assoc, hv, mul_one]⟩
        exact hq_ndvd (dvd_trans hqt htjq)
    unfold localFactor localFactorSub
    let S0 : Finset (Fin D → ZMod p) := (Finset.univ : Finset (Fin D → ZMod p)).filter
      (fun x => ∀ k ∈ (Finset.univ : Finset (Fin J)), MvPolynomial.eval x (modP p (P k)) = 0)
    let Lf : Finset (MvPolynomial (Fin D) (ZMod p)) := L.toFinset
    have hsub : S0 ⊆ Lf.biUnion (fun q =>
        if hq : q ∈ L then
          (Finset.univ : Finset (Fin D → ZMod p)).filter (fun x =>
            MvPolynomial.eval x q = 0 ∧ MvPolynomial.eval x (modP p (P (Classical.choose (hq_partner q hq)))) = 0)
        else ∅) := by
      intro x hx
      simp only [S0, Finset.mem_filter] at hx
      have hx0 : MvPolynomial.eval x (modP p (P j0)) = 0 := hx.2 j0 (Finset.mem_univ j0)
      obtain ⟨q, hqL, hqx⟩ := hL_eval x hx0
      rw [Finset.mem_biUnion]
      refine ⟨q, List.mem_toFinset.mpr hqL, ?_⟩
      rw [dif_pos hqL, Finset.mem_filter]
      exact ⟨Finset.mem_univ x, hqx, hx.2 _ (Finset.mem_univ _)⟩
    let g : MvPolynomial (Fin D) (ZMod p) → ℕ := fun q =>
      if hq : q ∈ L then
        ((Finset.univ : Finset (Fin D → ZMod p)).filter (fun x =>
          MvPolynomial.eval x q = 0 ∧ MvPolynomial.eval x (modP p (P (Classical.choose (hq_partner q hq)))) = 0)).card
      else 0
    have hcard_le : S0.card ≤ ∑ q ∈ Lf, g q := by
      let Fq := fun q : MvPolynomial (Fin D) (ZMod p) =>
        if hq : q ∈ L then
          (Finset.univ : Finset (Fin D → ZMod p)).filter (fun x =>
            MvPolynomial.eval x q = 0 ∧ MvPolynomial.eval x (modP p (P (Classical.choose (hq_partner q hq)))) = 0)
        else ∅
      calc S0.card ≤ (Lf.biUnion Fq).card := Finset.card_le_card hsub
        _ ≤ ∑ q ∈ Lf, (Fq q).card := Finset.card_biUnion_le
        _ = ∑ q ∈ Lf, g q := by
            apply Finset.sum_congr rfl; intro q _
            dsimp only [Fq, g]
            split_ifs <;> simp
    have hLf_card : Lf.card ≤ d := by
      calc L.toFinset.card ≤ L.length := List.toFinset_card_le L
        _ ≤ (modP p (P j0)).totalDegree := hL_len
        _ ≤ d := hf_deg
    have hcard_le_r : (S0.card : ℝ) ≤ ∑ q ∈ Lf, (g q : ℝ) := by
      have h1 : (S0.card : ℝ) ≤ ((∑ q ∈ Lf, g q : ℕ) : ℝ) := by exact_mod_cast hcard_le
      simpa only [Nat.cast_sum] using h1
    calc (S0.card : ℝ) / ((p : ℝ) ^ D)
        ≤ (∑ q ∈ Lf, (g q : ℝ)) / ((p : ℝ) ^ D) := by gcongr
      _ = ∑ q ∈ Lf, (g q : ℝ) / ((p : ℝ) ^ D) := Finset.sum_div _ _ _
      _ ≤ ∑ _q ∈ Lf, pairConst D d / ((p : ℝ) ^ 2) := by
            apply Finset.sum_le_sum; intro q hqLf
            have hqL : q ∈ L := List.mem_toFinset.mp hqLf
            dsimp only [g]
            rw [dif_pos hqL]
            obtain ⟨hq_irr, hq_deg, _⟩ := hL_mem q hqL
            obtain ⟨hjq_ne, hcop_pair⟩ := Classical.choose_spec (hq_partner q hqL)
            have hbn := babynull2_pair_field (F := ZMod p) D d q
              (modP p (P (Classical.choose (hq_partner q hqL))))
              (hq_deg.trans hf_deg) ((totalDegree_map_le _ _).trans (hPdeg _))
              hq_irr.ne_zero hjq_ne hcop_pair
            simp only [ZMod.card] at hbn
            convert hbn
      _ = (Lf.card : ℝ) * (pairConst D d / ((p : ℝ) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) * (pairConst D d / ((p : ℝ) ^ 2)) := by
            have hpc : 0 ≤ pairConst D d := pairConst_nonneg D d
            gcongr
      _ = ((d : ℝ) * pairConst D d) / ((p : ℝ) ^ 2) := by ring
      _ ≤ C / ((p : ℝ) ^ 2) := div_le_div_of_nonneg_right hpair_le (by positivity)

end Audit.A3050
