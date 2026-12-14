import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490

open scoped Classical BigOperators

/-! Core definitions from Bateman and Katz (1101.5851v2) -/

def IsCapSet {N : ℕ} (A : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → b ≠ c → a ≠ c → a + b + c ≠ 0

def NoStrongIncrements {N : ℕ} (A : Finset (Fin N → ZMod 3)) : Prop :=
  let ρ : ℝ := (A.card : ℝ) / (3 : ℝ) ^ N
  ∀ (V : Submodule (ZMod 3) (Fin N → ZMod 3)),
    let d : ℕ := N - Module.finrank (ZMod 3) V
    2 * d ≤ N →
    (((A.filter (fun y => y ∈ V)).card : ℝ) / ((3 : ℝ) ^ (N - d))) ≤
      ρ + 20 * (d : ℝ) * ρ / (N : ℝ)

def dotF3 {N : ℕ} (x y : Fin N → ZMod 3) : ZMod 3 :=
  ∑ i : Fin N, x i * y i

noncomputable def charF3 (t : ZMod 3) : ℂ :=
  if t = 0 then 1
  else if t = 1 then -(1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I
  else -(1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℝ) * Complex.I

noncomputable def fourierSet {N : ℕ} (A : Finset (Fin N → ZMod 3))
    (x : Fin N → ZMod 3) : ℂ :=
  ((3 : ℂ) ^ N)⁻¹ * ∑ a ∈ A, charF3 (dotF3 a x)

def additiveEnergy {N : ℕ} (m : ℕ) (Δ : Finset (Fin N → ZMod 3)) : ℕ :=
  (Finset.univ.filter (fun tup : (Fin m → Δ) × (Fin m → Δ) =>
    ∑ i : Fin m, (tup.1 i).1 = ∑ i : Fin m, (tup.2 i).1)).card

def annihilatorF3 {N : ℕ} (H : Submodule (ZMod 3) (Fin N → ZMod 3)) :
    Submodule (ZMod 3) (Fin N → ZMod 3) where
  carrier := { x | ∀ h ∈ H, dotF3 h x = 0 }
  add_mem' := by
    intro a b ha hb h hh
    simp only [Set.mem_setOf_eq, dotF3] at ha hb ⊢
    calc
      ∑ i : Fin N, h i * (a + b) i = ∑ i : Fin N, (h i * a i + h i * b i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [mul_add]
      _ = (∑ i : Fin N, h i * a i) + ∑ i : Fin N, h i * b i := Finset.sum_add_distrib
      _ = 0 + 0 := by rw [ha h hh, hb h hh]
      _ = 0 := add_zero 0
  zero_mem' := by
    intro h _
    simp [dotF3]
  smul_mem' := by
    intro c x hx h hh
    simp only [Set.mem_setOf_eq, dotF3] at hx ⊢
    calc
      ∑ i : Fin N, h i * (c • x) i = c * ∑ i : Fin N, h i * x i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      _ = c * 0 := by rw [hx h hh]
      _ = 0 := mul_zero c

noncomputable def fiberSet {N : ℕ} (A : Finset (Fin N → ZMod 3))
    (H : Submodule (ZMod 3) (Fin N → ZMod 3))
    (v : Fin N → ZMod 3) : Finset (Fin N → ZMod 3) :=
  A.filter (fun a => a - v ∈ annihilatorF3 H)

lemma fiberFourier_wellDef {N : ℕ} (A : Finset (Fin N → ZMod 3))
    (H : Submodule (ZMod 3) (Fin N → ZMod 3)) (v : Fin N → ZMod 3)
    (w₁ w₂ : Fin N → ZMod 3) (hw : Submodule.Quotient.mk (p := H) w₁ = Submodule.Quotient.mk (p := H) w₂) :
    ((Finset.univ.filter (· ∈ H)).card : ℂ) / ((3 : ℂ) ^ N) *
        ∑ a ∈ fiberSet A H v, charF3 (dotF3 (a - v) w₁) =
      ((Finset.univ.filter (· ∈ H)).card : ℂ) / ((3 : ℂ) ^ N) *
        ∑ a ∈ fiberSet A H v, charF3 (dotF3 (a - v) w₂) := by
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  have hav : a - v ∈ annihilatorF3 H := (Finset.mem_filter.mp ha).2
  have hdiff : w₁ - w₂ ∈ H := (Submodule.Quotient.eq H).mp hw
  have hdot : dotF3 (a - v) w₁ = dotF3 (a - v) w₂ := by
    have h0 : dotF3 (w₁ - w₂) (a - v) = 0 := hav (w₁ - w₂) hdiff
    have hsub : dotF3 (a - v) w₁ - dotF3 (a - v) w₂ = dotF3 (w₁ - w₂) (a - v) := by
      simp only [dotF3, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply]
      ring
    exact sub_eq_zero.mp (hsub.trans h0)
  rw [hdot]

noncomputable def fiberFourier {N : ℕ} (A : Finset (Fin N → ZMod 3))
    (H : Submodule (ZMod 3) (Fin N → ZMod 3)) (v : Fin N → ZMod 3) :
    ((Fin N → ZMod 3) ⧸ H) → ℂ :=
  Quotient.lift
    (fun w : Fin N → ZMod 3 =>
      ((Finset.univ.filter (· ∈ H)).card : ℂ) / ((3 : ℂ) ^ N) *
        ∑ a ∈ fiberSet A H v, charF3 (dotF3 (a - v) w))
    (fun w₁ w₂ h => fiberFourier_wellDef A H v w₁ w₂ (Quotient.sound h))

/-! Claims -/

/-- Theorem 1.1: Cap set bound |A|/3^N <= C / N^(1 + eps). -/
def claim_1 : Prop :=
  ∃ (ε C : ℝ), 0 < ε ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (A : Finset (Fin N → ZMod 3)),
    IsCapSet A → (A.card : ℝ) / (3 : ℝ) ^ N ≤ C / (N : ℝ) ^ (1 + ε)

/-- Theorem 1.4: Cap set bound under no strong increments. -/
def claim_2 : Prop :=
  ∃ (ε C : ℝ), 0 < ε ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (A : Finset (Fin N → ZMod 3)),
    IsCapSet A → NoStrongIncrements A → (A.card : ℝ) / (3 : ℝ) ^ N ≤ C / (N : ℝ) ^ (1 + ε)

/-- Lemma 2.1: Cauchy-Schwarz collision count |P| >= |S|^2 / |T|. -/
def claim_3 : Prop :=
  ∀ (S T : Type) [Fintype S] [Fintype T] (ρ : S → T),
    ((Fintype.card S : ℝ) ^ 2 / (Fintype.card T : ℝ)) ≤
      ((Finset.univ.filter (fun p : S × S => ρ p.1 = ρ p.2)).card : ℝ)

/-- Lemma 2.2: Carbery pairwise intersection lower bound. -/
def claim_4 : Prop :=
  ∀ (c₁ : ℝ), 0 < c₁ →
    ∃ (K c₂ : ℝ), 0 < K ∧ 0 < c₂ ∧
      ∀ (X : Type) [MeasurableSpace X] (m : MeasureTheory.Measure X)
        [MeasureTheory.IsFiniteMeasure m]
        (k : ℕ) (A : Fin k → Set X) (ρ : ℝ),
        (∀ j, MeasurableSet (A j)) →
        0 < ρ → ρ < 1 →
        (∀ j, c₁ * ρ * (m Set.univ).toReal ≤ (m (A j)).toReal) →
        K / ρ ≤ (k : ℝ) →
        c₂ * (k : ℝ) ^ 2 * ρ ^ 2 * (m Set.univ).toReal ≤
          ∑ j : Fin k, ∑ l ∈ Finset.univ.erase j, (m (A j ∩ A l)).toReal

/-- Lemma 2.3: Large families principle. -/
def claim_5 : Prop :=
  ∃ (c₁ c₂ C₁ C₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < C₁ ∧ 0 < C₂ ∧
    ∀ (N : ℝ), 0 < N → ∀ (μ : ℝ) (K : ℕ) (M : Fin K → ℝ) (R : ℝ),
      (∀ j, 0 < M j) → 0 < R →
      (∀ j, M j ≤ R * N ^ μ) →
      R * (K : ℝ) * N ^ (-μ) ≤ ∑ j : Fin K, M j →
      ∃ (J : Finset (Fin K)),
        c₁ * N ^ (-(C₁ * μ)) * (K : ℝ) ≤ (J.card : ℝ) ∧
        ∀ j ∈ J, c₂ * N ^ (-(C₂ * μ)) * R ≤ M j

/-- Proposition 4.2: Four-hyperplane balanced product bound and vanishing criterion. -/
def claim_6 : Prop :=
  ∃ (C : ℝ), 0 < C ∧
    ∀ (N : ℕ) (x : Fin 4 → (Fin N → ZMod 3)) (c : Fin 4 → ZMod 3),
      (∀ α, x α ≠ 0) →
      (∑ y : Fin N → ZMod 3,
        ∏ α : Fin 4, ((if dotF3 y (x α) = c α then (1 : ℝ) else 0) - 1 / 3)) ≤ C * (3 : ℝ) ^ N ∧
      ((¬ ∃ s : Fin 4 → ZMod 3, (∀ α, s α = 1 ∨ s α = -1) ∧
        ∑ α : Fin 4, s α • x α = 0) →
       (∑ y : Fin N → ZMod 3,
         ∏ α : Fin 4, ((if dotF3 y (x α) = c α then (1 : ℝ) else 0) - 1 / 3)) = 0)

/-- Lemma 5.1: Holder energy lifting from E_4 and E_8 to E_{2m}. -/
def claim_7 : Prop :=
  ∀ (N : ℕ) (Δ : Finset (Fin N → ZMod 3)) (m : ℕ),
    (2 < m →
      ((additiveEnergy 2 Δ : ℝ) ^ (m - 1)) / ((Δ.card : ℝ) ^ (m - 2)) ≤
        (additiveEnergy m Δ : ℝ)) ∧
    (3 < m →
      ((additiveEnergy 4 Δ : ℝ) ^ (((m : ℝ) - 1) / 3)) /
        ((Δ.card : ℝ) ^ (((m : ℝ) - 4) / 3)) ≤
        (additiveEnergy m Δ : ℝ))

/-- Proposition 8.1: Plancherel identity on F_3^N. -/
def claim_9 : Prop :=
  ∀ (N : ℕ) (A : Finset (Fin N → ZMod 3)),
    ∑ x : Fin N → ZMod 3, ‖fourierSet A x‖ ^ 2 = ((3 : ℝ) ^ N)⁻¹ * (A.card : ℝ)

/-- Proposition 8.2: Subspace fiber Plancherel identities. -/
def claim_10 : Prop :=
  ∀ (N : ℕ) (A : Finset (Fin N → ZMod 3))
    (H V : Submodule (ZMod 3) (Fin N → ZMod 3)),
    Module.finrank (ZMod 3) V = Module.finrank (ZMod 3) H →
    V ⊔ annihilatorF3 H = ⊤ →
    (∑ h ∈ Finset.univ.filter (· ∈ H), ‖fourierSet A h‖ ^ 2 =
      ((Finset.univ.filter (· ∈ H)).card : ℝ) * ((3 : ℝ) ^ (2 * N))⁻¹ *
        ∑ v ∈ Finset.univ.filter (· ∈ V), ((fiberSet A H v).card : ℝ) ^ 2) ∧
    (∑ h ∈ Finset.univ.filter (fun h => h ∈ H ∧ h ≠ 0), ‖fourierSet A h‖ ^ 2 =
      ((Finset.univ.filter (· ∈ H)).card : ℝ) * ((3 : ℝ) ^ (2 * N))⁻¹ *
        ∑ v ∈ Finset.univ.filter (· ∈ V),
          (((fiberSet A H v).card : ℝ) - (A.card : ℝ) / ((Finset.univ.filter (· ∈ H)).card : ℝ)) ^ 2)

/-- Proposition 8.3: Local fiber Plancherel (martingale) identity. -/
def claim_11 : Prop :=
  ∀ (N : ℕ) (A : Finset (Fin N → ZMod 3))
    (H K V W : Submodule (ZMod 3) (Fin N → ZMod 3)),
    H ≤ K →
    Module.finrank (ZMod 3) V = Module.finrank (ZMod 3) H →
    V ⊔ annihilatorF3 H = ⊤ →
    Module.finrank (ZMod 3) W = Module.finrank (ZMod 3) K →
    W ⊔ annihilatorF3 K = ⊤ →
    V ≤ W →
    ∑ k ∈ Finset.univ.filter (fun k => k ∈ K ∧ k ≠ 0), ‖fourierSet A k‖ ^ 2 =
      ∑ h ∈ Finset.univ.filter (fun h => h ∈ H ∧ h ≠ 0), ‖fourierSet A h‖ ^ 2 +
        (((Finset.univ.filter (· ∈ H)).card : ℝ))⁻¹ *
          ∑ v ∈ Finset.univ.filter (· ∈ V),
            ∑ q ∈ Finset.univ.filter (fun q : (Fin N → ZMod 3) ⧸ H => q ∈ K.map H.mkQ ∧ q ≠ 0),
              ‖fiberFourier A H v q‖ ^ 2

/-! Section A: Proof of claim_1 and claim_2 via the Ellenberg-Gijswijt polynomial method -/

def monomF3 {N : ℕ} (e : Fin N → Fin 3) (x : Fin N → ZMod 3) : ZMod 3 :=
  ∏ i : Fin N, (x i) ^ (e i : ℕ)

def degF3 {N : ℕ} (e : Fin N → Fin 3) : ℕ :=
  ∑ i : Fin N, (e i : ℕ)

lemma monomF3_linearIndependent : ∀ (N : ℕ), LinearIndependent (ZMod 3) (monomF3 (N := N)) := by
  intro N
  induction N with
  | zero =>
    rw [Fintype.linearIndependent_iff]
    intro c hc e
    have h0 := congrFun hc Fin.elim0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, monomF3,
      Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h0
    have he : e = Fin.elim0 := funext fun i => i.elim0
    rw [Finset.sum_eq_single Fin.elim0] at h0
    · rw [he]; exact h0
    · intro b _ hb; exact absurd (funext fun i => i.elim0) hb
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  | succ N ih =>
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcoeff : ∀ j : Fin 3, ∀ e' : Fin N → Fin 3, c (Fin.cons j e') = 0 := by
      have hsum_j : ∀ j : Fin 3,
          ∑ e' : Fin N → Fin 3, c (Fin.cons j e') • monomF3 e' = 0 := by
        have hpoint : ∀ x' : Fin N → ZMod 3, ∀ j : Fin 3,
            ∑ e' : Fin N → Fin 3, c (Fin.cons j e') * monomF3 e' x' = 0 := by
          intro x'
          let P : Fin 3 → ZMod 3 := fun j =>
            ∑ e' : Fin N → Fin 3, c (Fin.cons j e') * monomF3 e' x'
          have heval : ∀ a : ZMod 3, P 0 + a * P 1 + a ^ 2 * P 2 = 0 := by
            intro a
            have ha := congrFun hc (Fin.cons a x')
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha
            have hbi : ∑ e : Fin (N + 1) → Fin 3, c e * monomF3 e (Fin.cons a x') =
                ∑ j : Fin 3, a ^ (j : ℕ) * P j := by
              let eqv : (Fin 3 × (Fin N → Fin 3)) ≃ (Fin (N + 1) → Fin 3) :=
                { toFun := fun p => Fin.cons p.1 p.2
                  invFun := fun e => (e 0, fun i => e i.succ)
                  left_inv := fun ⟨j, e'⟩ => by ext <;> simp
                  right_inv := fun e => by
                    ext i; refine Fin.cases ?_ ?_ i <;> simp }
              have heqv_sum : ∑ p : Fin 3 × (Fin N → Fin 3),
                    c (Fin.cons p.1 p.2) * monomF3 (Fin.cons p.1 p.2) (Fin.cons a x') =
                  ∑ e : Fin (N + 1) → Fin 3, c e * monomF3 e (Fin.cons a x') :=
                Fintype.sum_equiv eqv _ _ fun _ => rfl
              rw [← heqv_sum, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [P, Finset.mul_sum]
              refine Finset.sum_congr rfl fun e' _ => ?_
              have hprod : monomF3 (Fin.cons j e') (Fin.cons a x') =
                  a ^ (j : ℕ) * monomF3 e' x' := by
                simp only [monomF3, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
              rw [hprod]
              ring
            rw [hbi, Fin.sum_univ_three] at ha
            simpa [pow_zero, pow_one] using ha
          have h0 := heval 0
          have h1 := heval 1
          have h2 := heval 2
          simp only [zero_mul, add_zero, zero_pow (by norm_num : 2 ≠ 0), one_mul, one_pow] at h0 h1
          have hp0 : P 0 = 0 := h0
          rw [hp0, zero_add] at h1 h2
          have h2sq : (2 : ZMod 3) ^ 2 = 1 := by decide
          rw [h2sq, one_mul] at h2
          have hp1 : P 1 = 0 := by
            have hsub : (2 * P 1 + P 2) - (P 1 + P 2) = 0 := by rw [h2, h1, sub_self]
            have hsimp : (2 * P 1 + P 2) - (P 1 + P 2) = P 1 := by ring
            rw [hsimp] at hsub
            exact hsub
          have hp2 : P 2 = 0 := by
            rw [hp1, zero_add] at h1
            exact h1
          intro j
          fin_cases j
          · exact hp0
          · exact hp1
          · exact hp2
        intro j
        ext x'
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        exact hpoint x' j
      intro j e'
      exact (Fintype.linearIndependent_iff.mp ih) (fun e' => c (Fin.cons j e')) (hsum_j j) e'
    intro e
    have heq : e = Fin.cons (e 0) (fun i => e i.succ) := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp
    rw [heq]
    exact hcoeff (e 0) (fun i => e i.succ)

lemma exists_large_support {α : Type} [Fintype α]
    (U : Submodule (ZMod 3) (α → ZMod 3)) :
    ∃ P ∈ U, Module.finrank (ZMod 3) U ≤ (Finset.univ.filter (fun a : α => P a ≠ 0)).card := by
  let S : Set (Finset α) := { T | ∀ P ∈ U, (∀ a ∈ T, P a = 0) → P = 0 }
  have hS_ne : S.Nonempty := ⟨Finset.univ, fun P _ hP => funext fun a => hP a (Finset.mem_univ a)⟩
  let f : Finset α → ℕ := Finset.card
  obtain ⟨T, hT_mem, hT_min⟩ : ∃ T ∈ S, ∀ T' ∈ S, T.card ≤ T'.card := by
    have hne : (f '' S).Nonempty := hS_ne.image f
    let m := Nat.find (show ∃ n, n ∈ f '' S from hne)
    have hm : m ∈ f '' S := Nat.find_spec (show ∃ n, n ∈ f '' S from hne)
    obtain ⟨T, hTS, hTm⟩ := hm
    refine ⟨T, hTS, fun T' hT'S => ?_⟩
    change f T ≤ f T'
    rw [hTm]
    exact Nat.find_min' (show ∃ n, n ∈ f '' S from hne) ⟨T', hT'S, rfl⟩
  have hdim_le : Module.finrank (ZMod 3) U ≤ T.card := by
    let ev : U →ₗ[ZMod 3] (T → ZMod 3) :=
      { toFun := fun P t => P.1 t.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hev_inj : Function.Injective ev := by
      rw [injective_iff_map_eq_zero]
      intro P hP
      apply Subtype.ext
      exact hT_mem P.1 P.2 (fun a ha => congrFun hP ⟨a, ha⟩)
    calc
      Module.finrank (ZMod 3) U ≤ Module.finrank (ZMod 3) (T → ZMod 3) :=
        LinearMap.finrank_le_finrank_of_injective hev_inj
      _ = Fintype.card T := Module.finrank_pi (ZMod 3)
      _ = T.card := Fintype.card_coe T
  have hex_t : ∀ t ∈ T, ∃ P ∈ U, (∀ a ∈ T.erase t, P a = 0) ∧ P t ≠ 0 := by
    intro t ht
    have hnot : T.erase t ∉ S := by
      intro hmem
      have hle := hT_min (T.erase t) hmem
      have hlt : (T.erase t).card < T.card := Finset.card_erase_lt_of_mem ht
      omega
    simp only [S, Set.mem_setOf_eq, not_forall] at hnot
    obtain ⟨P, hPU, hPzero, hPne⟩ := hnot
    refine ⟨P, hPU, hPzero, ?_⟩
    intro hPt
    apply hPne
    refine hT_mem P hPU fun a ha => ?_
    by_cases hat : a = t
    · subst hat; exact hPt
    · exact hPzero a (Finset.mem_erase.mpr ⟨hat, ha⟩)
  choose Pfun hPfun_U hPfun_zero hPfun_ne using hex_t
  let P : α → ZMod 3 := ∑ t ∈ T.attach, Pfun t.1 t.2
  have hPU : P ∈ U := U.sum_mem fun t _ => hPfun_U t.1 t.2
  refine ⟨P, hPU, le_trans hdim_le ?_⟩
  refine Finset.card_le_card fun t ht => ?_
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ t, ?_⟩
  have hval : P t = Pfun t ht t := by
    simp only [P, Finset.sum_apply]
    rw [Finset.sum_eq_single ⟨t, ht⟩]
    · intro s _ hst
      have hne : t ≠ s.1 := fun h => hst (Subtype.ext h.symm)
      exact hPfun_zero s.1 s.2 t (Finset.mem_erase.mpr ⟨hne, ht⟩)
    · intro hmem; exact absurd (Finset.mem_attach T ⟨t, ht⟩) hmem
  rw [hval]
  exact hPfun_ne t ht

def negAddCoeff : Fin 3 → Fin 3 → ZMod 3
  | 0, 0 => 1
  | 1, 0 => 2
  | 1, 1 => 2
  | 2, 0 => 1
  | 2, 1 => 2
  | 2, 2 => 1
  | _, _ => 0

lemma neg_sub_pow_expand (e : Fin 3) (x y : ZMod 3) :
    (-x - y) ^ (e : ℕ) =
      ∑ a : Fin 3, ∑ b : Fin 3,
        if (a : ℕ) + (b : ℕ) = (e : ℕ) then negAddCoeff e a * x ^ (a : ℕ) * y ^ (b : ℕ) else 0 := by
  revert e x y
  decide

lemma ellenberg_gijswijt_card {N : ℕ} (A : Finset (Fin N → ZMod 3)) (hA : IsCapSet A) :
    A.card ≤ 3 * (Finset.univ.filter (fun e : Fin N → Fin 3 => degF3 e ≤ 2 * N / 3)).card := by
  let d : ℕ := 2 * N / 3
  let D : ℕ := 2 * d + 1
  let Sd : Finset (Fin N → Fin 3) := Finset.univ.filter (fun e => degF3 e ≤ d)
  let SD : Finset (Fin N → Fin 3) := Finset.univ.filter (fun e => degF3 e ≤ D)
  let WD : Submodule (ZMod 3) ((Fin N → ZMod 3) → ZMod 3) :=
    Submodule.span (ZMod 3) (monomF3 '' (SD : Set (Fin N → Fin 3)))
  have hWD_rank : Module.finrank (ZMod 3) WD = SD.card := by
    have hli : LinearIndependent (ZMod 3) (fun e : SD => monomF3 e.1) :=
      (monomF3_linearIndependent N).comp Subtype.val Subtype.val_injective
    have hspan : WD = Submodule.span (ZMod 3) (Set.range (fun e : SD => monomF3 e.1)) := by
      dsimp only [WD]
      congr 1; ext g
      constructor
      · rintro ⟨e, he, rfl⟩; exact ⟨⟨e, he⟩, rfl⟩
      · rintro ⟨⟨e, he⟩, rfl⟩; exact ⟨e, he, rfl⟩
    rw [hspan, finrank_span_eq_card hli, Fintype.card_coe]
  have hSD_compl : (Finset.univ \ SD).card ≤ Sd.card := by
    let flip : (Fin N → Fin 3) → (Fin N → Fin 3) := fun e i =>
      ⟨2 - (e i : ℕ), by have := (e i).2; omega⟩
    have hflip_inj : Function.Injective flip := by
      intro e₁ e₂ heq
      ext i
      have hi := congrArg (fun f => (f i : ℕ)) heq
      dsimp only [flip] at hi
      have h1 := (e₁ i).2; have h2 := (e₂ i).2
      omega
    have hflip_maps : ∀ e ∈ Finset.univ \ SD, flip e ∈ Sd := by
      intro e he
      rw [Finset.mem_sdiff, Finset.mem_filter] at he
      have hgt : D < degF3 e := by
        have := he.2; simp only [Finset.mem_univ, true_and, not_le] at this; exact this
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hsum : degF3 (flip e) + degF3 e = 2 * N := by
        simp only [degF3, ← Finset.sum_add_distrib]
        calc
          ∑ i : Fin N, ((flip e i : ℕ) + (e i : ℕ)) = ∑ _i : Fin N, 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [flip]; have := (e i).2; omega
          _ = 2 * N := by simp [mul_comm]
      omega
    calc
      (Finset.univ \ SD).card = ((Finset.univ \ SD).image flip).card :=
        (Finset.card_image_of_injective _ hflip_inj).symm
      _ ≤ Sd.card := Finset.card_le_card (Finset.image_subset_iff.mpr hflip_maps)
  let Ac : Finset (Fin N → ZMod 3) := Finset.univ \ A
  let resAc : WD →ₗ[ZMod 3] (Ac → ZMod 3) :=
    { toFun := fun P x => P.1 x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let K : Submodule (ZMod 3) WD := LinearMap.ker resAc
  have hK_lower : A.card ≤ Module.finrank (ZMod 3) K + Sd.card := by
    have hrn := LinearMap.finrank_range_add_finrank_ker resAc
    have hrange_le : Module.finrank (ZMod 3) (LinearMap.range resAc) ≤ Ac.card := by
      calc
        Module.finrank (ZMod 3) (LinearMap.range resAc) ≤
            Module.finrank (ZMod 3) (Ac → ZMod 3) := Submodule.finrank_le _
        _ = Fintype.card Ac := Module.finrank_pi (ZMod 3)
        _ = Ac.card := Fintype.card_coe Ac
    have hAc_card : Ac.card + A.card = 3 ^ N := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
      simpa [Ac, Fintype.card_pi, Fintype.card_fin] using h
    have hSD_tot : (Finset.univ \ SD).card + SD.card = 3 ^ N := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ SD)
      simpa [Fintype.card_pi, Fintype.card_fin] using h
    rw [hWD_rank] at hrn
    change A.card ≤ Module.finrank (ZMod 3) (LinearMap.ker resAc) + Sd.card
    omega
  let resA : K →ₗ[ZMod 3] (A → ZMod 3) :=
    { toFun := fun P a => P.1.1 a.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hresA_inj : Function.Injective resA := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    apply Subtype.ext; apply Subtype.ext; ext x
    by_cases hx : x ∈ A
    · exact congrFun hP ⟨x, hx⟩
    · exact congrFun P.2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
  let U : Submodule (ZMod 3) (A → ZMod 3) := LinearMap.range resA
  have hU_rank : Module.finrank (ZMod 3) U = Module.finrank (ZMod 3) K :=
    LinearEquiv.finrank_eq (LinearEquiv.ofInjective resA hresA_inj).symm
  obtain ⟨PA, hPA_U, hPA_supp⟩ := exists_large_support U
  obtain ⟨⟨⟨P, hP_WD⟩, hP_zeroAc⟩, hPA_eq⟩ := hPA_U
  have hP_zero_out : ∀ x, x ∉ A → P x = 0 := fun x hx =>
    congrFun hP_zeroAc ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
  have hP_supp : Module.finrank (ZMod 3) K ≤ (Finset.univ.filter (fun a : A => P a.1 ≠ 0)).card := by
    rw [← hU_rank]
    have hfun : ∀ a : A, PA a = P a.1 := fun a => congrFun hPA_eq.symm a
    simpa [hfun] using hPA_supp
  let L : (A → ZMod 3) →ₗ[ZMod 3] (A → ZMod 3) :=
    { toFun := fun v x => ∑ y : A, P (-x.1 - y.1) * v y
      map_add' := fun u v => by
        ext x; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        ext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring }
  have hL_diag : ∀ v : A → ZMod 3, ∀ x : A, L v x = P x.1 * v x := by
    intro v x
    change ∑ y : A, P (-x.1 - y.1) * v y = P x.1 * v x
    rw [Finset.sum_eq_single x]
    · have hxx : -x.1 - x.1 = x.1 := by
        ext i; change -(x.1 i) - x.1 i = x.1 i
        have h3 : (3 : ZMod 3) = 0 := rfl
        have : -(x.1 i) - x.1 i - x.1 i = -(3 : ZMod 3) * x.1 i := by ring
        rw [h3, neg_zero, zero_mul] at this
        exact sub_eq_zero.mp this
      rw [hxx]
    · intro y _ hyx
      have hnotA : -x.1 - y.1 ∉ A := by
        intro hmem
        have hne1 : x.1 ≠ y.1 := fun h => hyx (Subtype.ext h.symm)
        have hne2 : y.1 ≠ -x.1 - y.1 := by
          intro h
          apply hne1
          ext i
          have hi := congrFun h i
          have h3 : (3 : ZMod 3) = 0 := rfl
          have hdiff : x.1 i - y.1 i = (x.1 i + 2 * y.1 i) - (3 : ZMod 3) * y.1 i := by ring
          have hz : x.1 i + 2 * y.1 i = 0 := by
            have := congrArg (fun z => z + x.1 i + y.1 i) hi
            simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm, two_mul] using this
          rw [hz, h3, zero_mul, sub_zero] at hdiff
          exact sub_eq_zero.mp hdiff
        have hne3 : x.1 ≠ -x.1 - y.1 := by
          intro h
          apply hne1
          ext i
          have hi := congrFun h i
          have h3 : (3 : ZMod 3) = 0 := rfl
          have hdiff : y.1 i - x.1 i = (2 * x.1 i + y.1 i) - (3 : ZMod 3) * x.1 i := by ring
          have hz : 2 * x.1 i + y.1 i = 0 := by
            have := congrArg (fun z => z + x.1 i + y.1 i) hi
            simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm, two_mul] using this
          rw [hz, h3, zero_mul, sub_zero] at hdiff
          exact (sub_eq_zero.mp hdiff).symm
        have hsum0 : x.1 + y.1 + (-x.1 - y.1) = 0 := by abel
        exact hA x.1 x.2 y.1 y.2 (-x.1 - y.1) hmem hne1 hne2 hne3 hsum0
      rw [hP_zero_out _ hnotA, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ x) hmem
  have hsupp_le_rank :
      (Finset.univ.filter (fun a : A => P a.1 ≠ 0)).card ≤
        Module.finrank (ZMod 3) (LinearMap.range L) := by
    let suppA := Finset.univ.filter (fun a : A => P a.1 ≠ 0)
    let emb : (suppA → ZMod 3) →ₗ[ZMod 3] LinearMap.range L :=
      { toFun := fun w =>
          ⟨L (fun x => if h : x ∈ suppA then w ⟨x, h⟩ else 0),
           ⟨fun x => if h : x ∈ suppA then w ⟨x, h⟩ else 0, rfl⟩⟩
        map_add' := fun u v => by
          apply Subtype.ext; ext x
          simp only [hL_diag, Submodule.coe_add, Pi.add_apply]
          by_cases hx : x ∈ suppA <;> simp [hx, mul_add]
        map_smul' := fun r w => by
          apply Subtype.ext; ext x
          simp only [hL_diag, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          by_cases hx : x ∈ suppA <;> simp [hx]; ring }
    have hemb_inj : Function.Injective emb := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      ext ⟨x, hx⟩
      have hx0 : L (fun y => if h : y ∈ suppA then w ⟨y, h⟩ else 0) x = 0 :=
        congrFun (congrArg Subtype.val hw) x
      rw [hL_diag, dif_pos hx] at hx0
      have hPx : P x.1 ≠ 0 := (Finset.mem_filter.mp hx).2
      exact (mul_eq_zero.mp hx0).resolve_left hPx
    calc
      suppA.card = Fintype.card suppA := (Fintype.card_coe suppA).symm
      _ = Module.finrank (ZMod 3) (suppA → ZMod 3) := (Module.finrank_pi (ZMod 3)).symm
      _ ≤ Module.finrank (ZMod 3) (LinearMap.range L) :=
        LinearMap.finrank_le_finrank_of_injective hemb_inj
  have hP_comb : ∃ c : (Fin N → Fin 3) → ZMod 3,
      P = ∑ e ∈ SD, c e • monomF3 e := by
    have hmem : P ∈ Submodule.span (ZMod 3) (Set.range (fun e : SD => monomF3 e.1)) := by
      have hspan : WD = Submodule.span (ZMod 3) (Set.range (fun e : SD => monomF3 e.1)) := by
        dsimp only [WD]
        congr 1; ext g
        constructor
        · rintro ⟨e, he, rfl⟩; exact ⟨⟨e, he⟩, rfl⟩
        · rintro ⟨⟨e, he⟩, rfl⟩; exact ⟨e, he, rfl⟩
      rwa [← hspan]
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨g, hg⟩ := hmem
    refine ⟨fun e => if h : e ∈ SD then g ⟨e, h⟩ else 0, ?_⟩
    rw [← hg, Finsupp.sum_fintype]
    · symm
      rw [← Finset.sum_coe_sort SD (fun e => (if h : e ∈ SD then g ⟨e, h⟩ else 0) • monomF3 e)]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp [e.2]
    · intro _; exact zero_smul _ _
  obtain ⟨cP, hcP⟩ := hP_comb
  let Cpair (e a b : Fin N → Fin 3) : ZMod 3 :=
    if ∀ i : Fin N, (a i : ℕ) + (b i : ℕ) = (e i : ℕ) then
      ∏ i : Fin N, negAddCoeff (e i) (a i)
    else 0
  have hmonom_exp : ∀ e : Fin N → Fin 3, ∀ x y : Fin N → ZMod 3,
      monomF3 e (-x - y) =
        ∑ a : Fin N → Fin 3, ∑ b : Fin N → Fin 3,
          Cpair e a b * monomF3 a x * monomF3 b y := by
    intro e x y
    simp only [monomF3, Pi.sub_apply, Pi.neg_apply]
    have h1 : ∏ i : Fin N, (-x i - y i) ^ (e i : ℕ) =
        ∏ i : Fin N, ∑ p : Fin 3 × Fin 3,
          if (p.1 : ℕ) + (p.2 : ℕ) = (e i : ℕ) then
            negAddCoeff (e i) p.1 * (x i) ^ (p.1 : ℕ) * (y i) ^ (p.2 : ℕ)
          else 0 := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [neg_sub_pow_expand (e i) (x i) (y i), Fintype.sum_prod_type]
    rw [h1, Fintype.prod_sum]
    let eqv : ((Fin N → Fin 3) × (Fin N → Fin 3)) ≃ (Fin N → Fin 3 × Fin 3) :=
      { toFun := fun p i => (p.1 i, p.2 i)
        invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.sum_equiv eqv _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hcond : ∀ i : Fin N, (a i : ℕ) + (b i : ℕ) = (e i : ℕ)
    · have hC : Cpair e a b = ∏ i : Fin N, negAddCoeff (e i) (a i) := if_pos hcond
      have hterm : ∀ i : Fin N,
          (if (a i : ℕ) + (b i : ℕ) = (e i : ℕ) then
            negAddCoeff (e i) (a i) * x i ^ (a i : ℕ) * y i ^ (b i : ℕ) else 0) =
          negAddCoeff (e i) (a i) * x i ^ (a i : ℕ) * y i ^ (b i : ℕ) :=
        fun i => if_pos (hcond i)
      simp only [eqv, Equiv.coe_fn_mk, hC, hterm, Finset.prod_mul_distrib]
    · simp only [eqv, Equiv.coe_fn_mk, Cpair, hcond, ite_false, zero_mul]
      push Not at hcond
      obtain ⟨i₀, hi₀⟩ := hcond
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [hi₀]
  let coeffAB (a b : Fin N → Fin 3) : ZMod 3 :=
    ∑ e ∈ SD, cP e * Cpair e a b
  have hP_exp : ∀ x y : Fin N → ZMod 3,
      P (-x - y) =
        ∑ a ∈ Sd, monomF3 a x * (∑ b : Fin N → Fin 3, coeffAB a b * monomF3 b y) +
        ∑ b ∈ Sd, (∑ a ∈ Finset.univ \ Sd, coeffAB a b * monomF3 a x) * monomF3 b y := by
    intro x y
    have h0 : P (-x - y) =
        ∑ a : Fin N → Fin 3, ∑ b : Fin N → Fin 3,
          coeffAB a b * monomF3 a x * monomF3 b y := by
      rw [hcP]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hmonom_exp, coeffAB]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [h0]
    have hsplit : ∑ a : Fin N → Fin 3, ∑ b : Fin N → Fin 3,
          coeffAB a b * monomF3 a x * monomF3 b y =
        (∑ a ∈ Sd, ∑ b : Fin N → Fin 3, coeffAB a b * monomF3 a x * monomF3 b y) +
        (∑ a ∈ Finset.univ \ Sd, ∑ b : Fin N → Fin 3, coeffAB a b * monomF3 a x * monomF3 b y) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff)]
      congr 1; ext a; simp [em]
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    · rw [Finset.sum_comm]
      rw [← Finset.sum_subset (Finset.subset_univ Sd)]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
      · intro b _ hb
        refine Finset.sum_eq_zero fun a ha => ?_
        have ha_gt : d < degF3 a := by
          rw [Finset.mem_sdiff, Finset.mem_filter] at ha
          have := ha.2; simp only [Finset.mem_univ, true_and, not_le] at this; exact this
        have hb_gt : d < degF3 b := by
          rw [Finset.mem_filter] at hb
          simp only [Finset.mem_univ, true_and, not_le] at hb; exact hb
        have hzero : coeffAB a b = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          have he_le : degF3 e ≤ D := (Finset.mem_filter.mp he).2
          have hC0 : Cpair e a b = 0 := by
            simp only [Cpair]
            split_ifs with hcond
            · exfalso
              have hdeg : degF3 a + degF3 b = degF3 e := by
                simp only [degF3, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun i _ => hcond i
              omega
            · rfl
          rw [hC0, mul_zero]
        rw [hzero, zero_mul, zero_mul]
  let L₁ : (A → ZMod 3) →ₗ[ZMod 3] (A → ZMod 3) :=
    { toFun := fun v x =>
        ∑ a ∈ Sd, monomF3 a x.1 * ∑ y : A, (∑ b : Fin N → Fin 3, coeffAB a b * monomF3 b y.1) * v y
      map_add' := fun u v => by
        ext x
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      map_smul' := fun r v => by
        ext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => by ring }
  let L₂ : (A → ZMod 3) →ₗ[ZMod 3] (A → ZMod 3) :=
    { toFun := fun v x =>
        ∑ b ∈ Sd, (∑ a ∈ Finset.univ \ Sd, coeffAB a b * monomF3 a x.1) *
          (∑ y : A, monomF3 b y.1 * v y)
      map_add' := fun u v => by
        ext x
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      map_smul' := fun r v => by
        ext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => by ring }
  have hL_eq : L = L₁ + L₂ := by
    apply LinearMap.ext; intro v; ext x
    change ∑ y : A, P (-x.1 - y.1) * v y = L₁ v x + L₂ v x
    simp_rw [hP_exp, add_mul, Finset.sum_add_distrib]
    congr 1
    · simp only [L₁, LinearMap.coe_mk, AddHom.coe_mk]
      have hL1 : ∑ y : A, (∑ a ∈ Sd, monomF3 a x.1 * ∑ b : Fin N → Fin 3, coeffAB a b * monomF3 b y.1) * v y =
          ∑ y : A, ∑ a ∈ Sd, (monomF3 a x.1 * ∑ b : Fin N → Fin 3, coeffAB a b * monomF3 b y.1) * v y :=
        Finset.sum_congr rfl fun y _ => Finset.sum_mul _ _ _
      rw [hL1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    · simp only [L₂, LinearMap.coe_mk, AddHom.coe_mk]
      have hL2 : ∑ y : A, (∑ b ∈ Sd, (∑ a ∈ Finset.univ \ Sd, coeffAB a b * monomF3 a x.1) * monomF3 b y.1) * v y =
          ∑ y : A, ∑ b ∈ Sd, ((∑ a ∈ Finset.univ \ Sd, coeffAB a b * monomF3 a x.1) * monomF3 b y.1) * v y :=
        Finset.sum_congr rfl fun y _ => Finset.sum_mul _ _ _
      rw [hL2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
  have hL₁_rank : Module.finrank (ZMod 3) (LinearMap.range L₁) ≤ Sd.card := by
    let ψ₁ : (Sd → ZMod 3) →ₗ[ZMod 3] (A → ZMod 3) :=
      { toFun := fun w x => ∑ a : Sd, monomF3 a.1 x.1 * w a
        map_add' := fun u v => by ext x; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r v => by
          ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring }
    have hsub : LinearMap.range L₁ ≤ LinearMap.range ψ₁ := by
      rintro _ ⟨v, rfl⟩
      refine ⟨fun a => ∑ y : A, (∑ b : Fin N → Fin 3, coeffAB a.1 b * monomF3 b y.1) * v y, ?_⟩
      ext x
      exact Finset.sum_coe_sort Sd
        (fun a => monomF3 a x.1 * ∑ y : A, (∑ b : Fin N → Fin 3, coeffAB a b * monomF3 b y.1) * v y)
    calc
      Module.finrank (ZMod 3) (LinearMap.range L₁) ≤ Module.finrank (ZMod 3) (LinearMap.range ψ₁) :=
        Submodule.finrank_mono hsub
      _ ≤ Module.finrank (ZMod 3) (Sd → ZMod 3) := LinearMap.finrank_range_le ψ₁
      _ = Fintype.card Sd := Module.finrank_pi (ZMod 3)
      _ = Sd.card := Fintype.card_coe Sd
  have hL₂_rank : Module.finrank (ZMod 3) (LinearMap.range L₂) ≤ Sd.card := by
    let ψ₂ : (Sd → ZMod 3) →ₗ[ZMod 3] (A → ZMod 3) :=
      { toFun := fun w x => ∑ b : Sd, (∑ a ∈ Finset.univ \ Sd, coeffAB a b.1 * monomF3 a x.1) * w b
        map_add' := fun u v => by ext x; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r v => by
          ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring }
    have hsub : LinearMap.range L₂ ≤ LinearMap.range ψ₂ := by
      rintro _ ⟨v, rfl⟩
      refine ⟨fun b => ∑ y : A, monomF3 b.1 y.1 * v y, ?_⟩
      ext x
      exact Finset.sum_coe_sort Sd
        (fun b => (∑ a ∈ Finset.univ \ Sd, coeffAB a b * monomF3 a x.1) * ∑ y : A, monomF3 b y.1 * v y)
    calc
      Module.finrank (ZMod 3) (LinearMap.range L₂) ≤ Module.finrank (ZMod 3) (LinearMap.range ψ₂) :=
        Submodule.finrank_mono hsub
      _ ≤ Module.finrank (ZMod 3) (Sd → ZMod 3) := LinearMap.finrank_range_le ψ₂
      _ = Fintype.card Sd := Module.finrank_pi (ZMod 3)
      _ = Sd.card := Fintype.card_coe Sd
  have hL_rank : Module.finrank (ZMod 3) (LinearMap.range L) ≤ 2 * Sd.card := by
    have hsub : LinearMap.range L ≤ LinearMap.range L₁ ⊔ LinearMap.range L₂ := by
      rw [hL_eq]
      rintro _ ⟨v, rfl⟩
      exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range L₁) (LinearMap.range L₂)
    have hmono := Submodule.finrank_mono hsub
    omega
  change A.card ≤ 3 * Sd.card
  omega

lemma sd_chernoff_bound (N : ℕ) :
    ((Finset.univ.filter (fun e : Fin N → Fin 3 => degF3 e ≤ 2 * N / 3)).card : ℝ) ≤
      (2 : ℝ) ^ (2 * N / 3) * (7 / 4 : ℝ) ^ N := by
  let d := 2 * N / 3
  let Sd := Finset.univ.filter (fun e : Fin N → Fin 3 => degF3 e ≤ d)
  have h1 : (Sd.card : ℝ) * (1 / 2 : ℝ) ^ d ≤ ∑ e ∈ Sd, (1 / 2 : ℝ) ^ (degF3 e) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun e he => ?_
    have hle : degF3 e ≤ d := (Finset.mem_filter.mp he).2
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
  have h2 : ∑ e ∈ Sd, (1 / 2 : ℝ) ^ (degF3 e) ≤ ∑ e : Fin N → Fin 3, (1 / 2 : ℝ) ^ (degF3 e) :=
    Finset.sum_le_univ_sum_of_nonneg fun e => by positivity
  have h3 : ∑ e : Fin N → Fin 3, (1 / 2 : ℝ) ^ (degF3 e) = (7 / 4 : ℝ) ^ N := by
    have hprod : ∑ e : Fin N → Fin 3, (1 / 2 : ℝ) ^ (degF3 e) =
        ∏ _i : Fin N, ∑ j : Fin 3, (1 / 2 : ℝ) ^ (j : ℕ) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [degF3, Finset.prod_pow_eq_pow_sum]
    rw [hprod]
    have h3sum : ∑ j : Fin 3, (1 / 2 : ℝ) ^ (j : ℕ) = 7 / 4 := by
      rw [Fin.sum_univ_three]; norm_num
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h3sum]
  have htot : (Sd.card : ℝ) * (1 / 2 : ℝ) ^ d ≤ (7 / 4 : ℝ) ^ N := le_trans h1 (le_trans h2 (le_of_eq h3))
  have hmul := mul_le_mul_of_nonneg_left htot (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d)
  have hcancel : (2 : ℝ) ^ d * ((Sd.card : ℝ) * (1 / 2 : ℝ) ^ d) = (Sd.card : ℝ) := by
    calc
      (2 : ℝ) ^ d * ((Sd.card : ℝ) * (1 / 2 : ℝ) ^ d) =
          (Sd.card : ℝ) * ((2 : ℝ) * (1 / 2 : ℝ)) ^ d := by rw [mul_pow]; ring
      _ = (Sd.card : ℝ) := by norm_num
  linarith

lemma poly_le_exp_bound (N : ℕ) (hN : 1 ≤ N) :
    27 * (N : ℝ) ^ 6 ≤ (10000 : ℝ) ^ 3 * (432 / 343 : ℝ) ^ N := by
  by_cases h12 : N < 12
  · have hNle : (N : ℝ) ≤ 11 := by exact_mod_cast (show N ≤ 11 by omega)
    have hge1 : (1 : ℝ) ≤ (432 / 343 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    have hpow : (N : ℝ) ^ 6 ≤ (11 : ℝ) ^ 6 := pow_le_pow_left₀ (by positivity) hNle 6
    nlinarith
  · push Not at h12
    have hbase : (5 / 4 : ℝ) ^ N ≤ (432 / 343 : ℝ) ^ N :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) N
    have hbinom : (Nat.choose N 6 : ℝ) * (1 / 4 : ℝ) ^ 6 ≤ (5 / 4 : ℝ) ^ N := by
      have h54 : (5 / 4 : ℝ) ^ N = ((1 / 4 : ℝ) + 1) ^ N := by norm_num
      rw [h54, add_pow]
      have hmem : 6 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum
        (f := fun k => (1 / 4 : ℝ) ^ k * (1 : ℝ) ^ (N - k) * (Nat.choose N k : ℝ))
        (fun k _ => by positivity) hmem
      simpa [one_pow, mul_one, mul_comm] using hle
    have hchoose : (N : ℝ) ^ 6 ≤ 46080 * (Nat.choose N 6 : ℝ) := by
      have hnat : N ^ 6 ≤ 46080 * Nat.choose N 6 := by
        have hdesc : Nat.factorial 6 * Nat.choose N 6 = Nat.descFactorial N 6 :=
          (Nat.descFactorial_eq_factorial_mul_choose N 6).symm
        have hfac : Nat.factorial 6 = 720 := by decide
        have h1 : 2 * (N - 5) ≥ N := by omega
        have h2 : 2 * (N - 4) ≥ N := by omega
        have h3 : 2 * (N - 3) ≥ N := by omega
        have h4 : 2 * (N - 2) ≥ N := by omega
        have h5 : 2 * (N - 1) ≥ N := by omega
        have h6 : 2 * N ≥ N := by omega
        have hprod : N ^ 6 ≤ 64 * Nat.descFactorial N 6 := by
          have hd : Nat.descFactorial N 6 =
              N * (N - 1) * (N - 2) * (N - 3) * (N - 4) * (N - 5) := by
            simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
            ring
          rw [hd]
          calc
            N ^ 6 = N * N * N * N * N * N := by ring
            _ ≤ (2 * N) * (2 * (N - 1)) * (2 * (N - 2)) * (2 * (N - 3)) *
                  (2 * (N - 4)) * (2 * (N - 5)) := by gcongr
            _ = 64 * (N * (N - 1) * (N - 2) * (N - 3) * (N - 4) * (N - 5)) := by ring
        rw [← hdesc, hfac] at hprod
        omega
      exact_mod_cast hnat
    have hpow4 : (1 / 4 : ℝ) ^ 6 = 1 / 4096 := by norm_num
    rw [hpow4] at hbinom
    nlinarith

theorem prove_claim_1 : claim_1 := by
  refine ⟨1, 10000, by norm_num, fun N hN A hA => ?_⟩
  have hrpow : (N : ℝ) ^ (1 + (1 : ℝ)) = (N : ℝ) ^ (2 : ℕ) := by
    have : (1 + (1 : ℝ)) = (2 : ℕ) := by norm_num
    rw [this, Real.rpow_natCast]
  rw [hrpow]
  have hcard : (A.card : ℝ) ≤ 3 * ((2 : ℝ) ^ (2 * N / 3) * (7 / 4 : ℝ) ^ N) := by
    have h1 : (A.card : ℝ) ≤
        3 * ((Finset.univ.filter (fun e : Fin N → Fin 3 => degF3 e ≤ 2 * N / 3)).card : ℝ) := by
      exact_mod_cast ellenberg_gijswijt_card A hA
    linarith [sd_chernoff_bound N]
  have hcube : ((A.card : ℝ) / (3 : ℝ) ^ N) ^ 3 ≤ ((10000 : ℝ) / (N : ℝ) ^ 2) ^ 3 := by
    have hA_nn : 0 ≤ (A.card : ℝ) / (3 : ℝ) ^ N := by positivity
    have h1 : ((A.card : ℝ) / (3 : ℝ) ^ N) ^ 3 ≤
        (3 * ((2 : ℝ) ^ (2 * N / 3) * (7 / 4 : ℝ) ^ N) / (3 : ℝ) ^ N) ^ 3 := by
      gcongr
    have h2 : (3 * ((2 : ℝ) ^ (2 * N / 3) * (7 / 4 : ℝ) ^ N) / (3 : ℝ) ^ N) ^ 3 ≤
        27 * (343 / 432 : ℝ) ^ N := by
      have h3d : 3 * (2 * N / 3) ≤ 2 * N := by omega
      have h2pow : ((2 : ℝ) ^ (2 * N / 3)) ^ 3 ≤ (4 : ℝ) ^ N := by
        rw [← pow_mul]
        calc
          (2 : ℝ) ^ (2 * N / 3 * 3) ≤ (2 : ℝ) ^ (2 * N) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          _ = ((2 : ℝ) ^ 2) ^ N := by rw [pow_mul]
          _ = (4 : ℝ) ^ N := by norm_num
      have hsimp : (3 * ((2 : ℝ) ^ (2 * N / 3) * (7 / 4 : ℝ) ^ N) / (3 : ℝ) ^ N) ^ 3 =
          27 * ((2 : ℝ) ^ (2 * N / 3)) ^ 3 * ((343 / 1728 : ℝ) ^ N) := by
        have hratio : ((7 / 4 : ℝ) ^ N) ^ 3 / ((3 : ℝ) ^ N) ^ 3 = (343 / 1728 : ℝ) ^ N := by
          rw [← pow_mul, ← pow_mul, mul_comm N 3, pow_mul, pow_mul, ← div_pow]
          congr 1; norm_num
        calc
          (3 * ((2 : ℝ) ^ (2 * N / 3) * (7 / 4 : ℝ) ^ N) / (3 : ℝ) ^ N) ^ 3 =
              27 * ((2 : ℝ) ^ (2 * N / 3)) ^ 3 * (((7 / 4 : ℝ) ^ N) ^ 3 / ((3 : ℝ) ^ N) ^ 3) := by
            rw [div_pow, mul_pow, mul_pow]; ring
          _ = 27 * ((2 : ℝ) ^ (2 * N / 3)) ^ 3 * (343 / 1728 : ℝ) ^ N := by rw [hratio]
      rw [hsimp]
      have hconst : (4 : ℝ) * (343 / 1728 : ℝ) = 343 / 432 := by norm_num
      calc
        27 * ((2 : ℝ) ^ (2 * N / 3)) ^ 3 * (343 / 1728 : ℝ) ^ N
            ≤ 27 * (4 : ℝ) ^ N * (343 / 1728 : ℝ) ^ N := by gcongr
        _ = 27 * ((4 : ℝ) * (343 / 1728 : ℝ)) ^ N := by rw [mul_pow]; ring
        _ = 27 * (343 / 432 : ℝ) ^ N := by rw [hconst]
    have h3 : 27 * (343 / 432 : ℝ) ^ N ≤ ((10000 : ℝ) / (N : ℝ) ^ 2) ^ 3 := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hpoly := poly_le_exp_bound N hN
      rw [div_pow (10000 : ℝ) ((N : ℝ) ^ 2) 3, ← pow_mul]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ (2 * 3))]
      have hmul : (343 / 432 : ℝ) ^ N * (432 / 343 : ℝ) ^ N = 1 := by
        rw [← mul_pow]; norm_num
      have hstep := mul_le_mul_of_nonneg_left hpoly (by positivity : (0 : ℝ) ≤ (343 / 432 : ℝ) ^ N)
      have hL : (343 / 432 : ℝ) ^ N * (27 * (N : ℝ) ^ 6) =
          27 * (343 / 432 : ℝ) ^ N * (N : ℝ) ^ (2 * 3) := by ring
      have hR : (343 / 432 : ℝ) ^ N * ((10000 : ℝ) ^ 3 * (432 / 343 : ℝ) ^ N) =
          (10000 : ℝ) ^ 3 := by
        calc
          (343 / 432 : ℝ) ^ N * ((10000 : ℝ) ^ 3 * (432 / 343 : ℝ) ^ N) =
              (10000 : ℝ) ^ 3 * ((343 / 432 : ℝ) ^ N * (432 / 343 : ℝ) ^ N) := by ring
          _ = (10000 : ℝ) ^ 3 := by rw [hmul, mul_one]
      linarith
    exact le_trans h1 (le_trans h2 h3)
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).mp hcube

theorem prove_claim_2 : claim_2 := by
  obtain ⟨ε, C, hε, hmain⟩ := prove_claim_1
  exact ⟨ε, C, hε, fun N hN A hA _ => hmain N hN A hA⟩

/-! Section B: Proofs of claim_3 (Lemma 2.1), claim_4 (Lemma 2.2), claim_5 (Lemma 2.3) -/

theorem prove_claim_3 : claim_3 := by
  intro S T _ _ ρ
  by_cases hT : Fintype.card T = 0
  · haveI : IsEmpty T := Fintype.card_eq_zero_iff.mp hT
    haveI : IsEmpty S := Function.isEmpty ρ
    simp [Fintype.card_eq_zero]
  · have hTpos : (0 : ℝ) < (Fintype.card T : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hT
    rw [div_le_iff₀ hTpos]
    let fiber : T → Finset S := fun t => Finset.univ.filter (fun s => ρ s = t)
    have hS : (Fintype.card S : ℝ) = ∑ t : T, ((fiber t).card : ℝ) := by
      have hnat : Fintype.card S = ∑ t : T, (fiber t).card := by
        rw [← Finset.card_univ, ← Finset.card_biUnion]
        · congr 1; ext s; simp [fiber]
        · intro t₁ _ t₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro s hs1 hs2
          have h1 := (Finset.mem_filter.mp hs1).2
          have h2 := (Finset.mem_filter.mp hs2).2
          exact hne (h1.symm.trans h2)
      exact_mod_cast hnat
    have hP : ((Finset.univ.filter (fun p : S × S => ρ p.1 = ρ p.2)).card : ℝ) =
        ∑ t : T, ((fiber t).card : ℝ) ^ 2 := by
      have hnat : (Finset.univ.filter (fun p : S × S => ρ p.1 = ρ p.2)).card =
          ∑ t : T, (fiber t).card ^ 2 := by
        have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset T) : Set T)
            (fun t => fiber t ×ˢ fiber t) := by
          intro t₁ _ t₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2
          exact hne (h1.symm.trans h2)
        have heq : Finset.univ.filter (fun p : S × S => ρ p.1 = ρ p.2) =
            Finset.univ.biUnion (fun t : T => fiber t ×ˢ fiber t) := by
          ext ⟨s₁, s₂⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_product, fiber]
          exact ⟨fun h => ⟨ρ s₁, rfl, h.symm⟩, fun ⟨_, h1, h2⟩ => h1.trans h2.symm⟩
        rw [heq, Finset.card_biUnion hdisj]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.card_product, sq]
      exact_mod_cast hnat
    rw [hS, hP]
    have hcs : 0 ≤ ∑ t₁ : T, ∑ t₂ : T, (((fiber t₁).card : ℝ) - ((fiber t₂).card : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ t₁ : T, ∑ t₂ : T, (((fiber t₁).card : ℝ) - ((fiber t₂).card : ℝ)) ^ 2 =
        2 * (Fintype.card T : ℝ) * (∑ t : T, ((fiber t).card : ℝ) ^ 2) -
          2 * (∑ t : T, ((fiber t).card : ℝ)) ^ 2 := by
      have hsq : ∀ t₁ t₂ : T, (((fiber t₁).card : ℝ) - ((fiber t₂).card : ℝ)) ^ 2 =
          ((fiber t₁).card : ℝ) ^ 2 - 2 * (((fiber t₁).card : ℝ) * ((fiber t₂).card : ℝ)) +
            ((fiber t₂).card : ℝ) ^ 2 := fun _ _ => by ring
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith

theorem prove_claim_4 : claim_4 := by
  intro c₁ hc₁
  refine ⟨2 / c₁, c₁ ^ 2 / 2, by positivity, by positivity, ?_⟩
  intro X _ m _ k A ρ hA hρ0 hρ1 hdens hk
  let M : ℝ := (m Set.univ).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  by_cases hM0 : M = 0
  · simp only [M] at hM0
    rw [hM0, mul_zero]
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => ENNReal.toReal_nonneg
  · have hMpos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
    have hsum_int : ∀ {ι : Type} (s : Finset ι) (f : ι → X → ℝ),
        (∀ i ∈ s, MeasureTheory.Integrable (f i) m) →
          MeasureTheory.Integrable (fun x => ∑ i ∈ s, f i x) m ∧
            ∫ x, (∑ i ∈ s, f i x) ∂m = ∑ i ∈ s, ∫ x, f i x ∂m := by
      intro ι s f hf
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, MeasureTheory.integral_zero]
        exact ⟨MeasureTheory.integrable_zero _ _ _, trivial⟩
      | insert a s ha ih =>
        have hfa : MeasureTheory.Integrable (f a) m := hf a (Finset.mem_insert_self a s)
        have hfs : ∀ i ∈ s, MeasureTheory.Integrable (f i) m :=
          fun i hi => hf i (Finset.mem_insert_of_mem hi)
        obtain ⟨hs_int, hs_val⟩ := ih hfs
        have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
          funext fun x => Finset.sum_insert ha
        rw [hfun, Finset.sum_insert ha]
        exact ⟨hfa.add hs_int, (MeasureTheory.integral_add hfa hs_int).trans (congrArg _ hs_val)⟩
    let ind : Fin k → X → ℝ := fun j => (A j).indicator (1 : X → ℝ)
    have hind_int : ∀ j, MeasureTheory.Integrable (ind j) m := fun j =>
      (MeasureTheory.integrable_const (1 : ℝ)).indicator (hA j)
    have hind_val : ∀ j, ∫ x, ind j x ∂m = (m (A j)).toReal := fun j => by
      simpa [ind, MeasureTheory.Measure.real_def] using
        MeasureTheory.integral_indicator_one (μ := m) (hA j)
    have hprod_eq : ∀ j l x, ind j x * ind l x = (A j ∩ A l).indicator (1 : X → ℝ) x := by
      intro j l x
      by_cases hj : x ∈ A j <;> by_cases hl : x ∈ A l <;> simp [ind, hj, hl]
    have hprod_int : ∀ j l, MeasureTheory.Integrable (fun x => ind j x * ind l x) m := by
      intro j l
      have heq : (fun x => ind j x * ind l x) = (A j ∩ A l).indicator (1 : X → ℝ) :=
        funext (hprod_eq j l)
      rw [heq]
      exact (MeasureTheory.integrable_const (1 : ℝ)).indicator ((hA j).inter (hA l))
    have hprod_val : ∀ j l, ∫ x, ind j x * ind l x ∂m = (m (A j ∩ A l)).toReal := by
      intro j l
      have heq : (fun x => ind j x * ind l x) = (A j ∩ A l).indicator (1 : X → ℝ) :=
        funext (hprod_eq j l)
      rw [heq]
      simpa [MeasureTheory.Measure.real_def] using
        MeasureTheory.integral_indicator_one (μ := m) ((hA j).inter (hA l))
    let c : X → ℝ := fun x => ∑ j : Fin k, ind j x
    let S : ℝ := ∑ j : Fin k, (m (A j)).toReal
    have hc_both := hsum_int Finset.univ ind (fun j _ => hind_int j)
    have hc_int : MeasureTheory.Integrable c m := hc_both.1
    have hc_val : ∫ x, c x ∂m = S := by
      rw [hc_both.2]
      exact Finset.sum_congr rfl fun j _ => hind_val j
    have hc2_eq : ∀ x, c x ^ 2 = ∑ j : Fin k, ∑ l : Fin k, ind j x * ind l x := by
      intro x
      simp only [c, sq, Finset.sum_mul_sum]
    have hinner_both : ∀ j : Fin k,
        MeasureTheory.Integrable (fun x => ∑ l : Fin k, ind j x * ind l x) m ∧
          ∫ x, (∑ l : Fin k, ind j x * ind l x) ∂m = ∑ l : Fin k, (m (A j ∩ A l)).toReal := by
      intro j
      obtain ⟨hi, hv⟩ := hsum_int Finset.univ (fun l x => ind j x * ind l x) (fun l _ => hprod_int j l)
      exact ⟨hi, hv.trans (Finset.sum_congr rfl fun l _ => hprod_val j l)⟩
    have hc2_both := hsum_int Finset.univ (fun j x => ∑ l : Fin k, ind j x * ind l x)
      (fun j _ => (hinner_both j).1)
    have hc2_int : MeasureTheory.Integrable (fun x => c x ^ 2) m := by
      have heq : (fun x => c x ^ 2) = fun x => ∑ j : Fin k, ∑ l : Fin k, ind j x * ind l x :=
        funext hc2_eq
      rw [heq]
      exact hc2_both.1
    have hc2_val : ∫ x, c x ^ 2 ∂m = ∑ j : Fin k, ∑ l : Fin k, (m (A j ∩ A l)).toReal := by
      have heq : (fun x => c x ^ 2) = fun x => ∑ j : Fin k, ∑ l : Fin k, ind j x * ind l x :=
        funext hc2_eq
      rw [heq, hc2_both.2]
      exact Finset.sum_congr rfl fun j _ => (hinner_both j).2
    have hnonneg : 0 ≤ ∫ x, (M * c x - S) ^ 2 ∂m :=
      MeasureTheory.integral_nonneg fun x => sq_nonneg _
    have hexpand : ∫ x, (M * c x - S) ^ 2 ∂m =
        M ^ 2 * (∫ x, c x ^ 2 ∂m) - 2 * M * S * (∫ x, c x ∂m) + S ^ 2 * M := by
      have heq : (fun x => (M * c x - S) ^ 2) =
          fun x => (M ^ 2 * c x ^ 2 - 2 * M * S * c x) + S ^ 2 := funext fun x => by ring
      rw [heq]
      have h1 : MeasureTheory.Integrable (fun x => M ^ 2 * c x ^ 2) m := hc2_int.const_mul _
      have h2 : MeasureTheory.Integrable (fun x => 2 * M * S * c x) m := hc_int.const_mul _
      have h12 : MeasureTheory.Integrable (fun x => M ^ 2 * c x ^ 2 - 2 * M * S * c x) m :=
        h1.sub h2
      have h3 : MeasureTheory.Integrable (fun _ : X => S ^ 2) m := MeasureTheory.integrable_const _
      rw [MeasureTheory.integral_add h12 h3, MeasureTheory.integral_sub h1 h2,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const, smul_eq_mul]
      simp only [M, MeasureTheory.Measure.real_def]
      ring
    rw [hexpand, hc_val, hc2_val] at hnonneg
    have hcs : S ^ 2 ≤ M * ∑ j : Fin k, ∑ l : Fin k, (m (A j ∩ A l)).toReal := by
      nlinarith
    have hsplit : ∑ j : Fin k, ∑ l : Fin k, (m (A j ∩ A l)).toReal =
        S + ∑ j : Fin k, ∑ l ∈ Finset.univ.erase j, (m (A j ∩ A l)).toReal := by
      simp only [S, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Set.inter_self]
    have hS_lower : c₁ * (k : ℝ) * ρ * M ≤ S := by
      have hsum : ∑ _j : Fin k, c₁ * ρ * M ≤ ∑ j : Fin k, (m (A j)).toReal :=
        Finset.sum_le_sum fun j _ => hdens j
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      linarith
    have hkρ : 2 ≤ c₁ * (k : ℝ) * ρ := by
      have h1 := mul_le_mul_of_nonneg_right hk (le_of_lt hρ0)
      have h2 : 2 / c₁ / ρ * ρ = 2 / c₁ := by field_simp
      rw [h2] at h1
      have h3 := mul_le_mul_of_nonneg_left h1 (le_of_lt hc₁)
      have h4 : c₁ * (2 / c₁) = 2 := by field_simp
      rw [h4] at h3
      linarith
    have hS_ge_2M : 2 * M ≤ S := by nlinarith
    have hS_sq : S ^ 2 / 2 ≤ S ^ 2 - M * S := by nlinarith
    have hM_diag : S ^ 2 - M * S ≤
        M * ∑ j : Fin k, ∑ l ∈ Finset.univ.erase j, (m (A j ∩ A l)).toReal := by
      rw [hsplit] at hcs
      linarith
    have hgoal_M : c₁ ^ 2 / 2 * (k : ℝ) ^ 2 * ρ ^ 2 * M ^ 2 ≤
        M * ∑ j : Fin k, ∑ l ∈ Finset.univ.erase j, (m (A j ∩ A l)).toReal := by
      have hsq : (c₁ * (k : ℝ) * ρ * M) ^ 2 ≤ S ^ 2 :=
        pow_le_pow_left₀ (by positivity) hS_lower 2
      nlinarith
    nlinarith

theorem prove_claim_5 : claim_5 := by
  refine ⟨1 / 2, 1 / 2, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro N hN μ K M R hMpos hRpos hMle hsum
  let thresh : ℝ := (1 / 2 : ℝ) * N ^ (-μ) * R
  let J : Finset (Fin K) := Finset.univ.filter (fun j => thresh ≤ M j)
  refine ⟨J, ?_, fun j hj => ?_⟩
  · have hcomp : ∑ j ∈ Finset.univ \ J, M j ≤ (1 / 2 : ℝ) * R * (K : ℝ) * N ^ (-μ) := by
      calc
        ∑ j ∈ Finset.univ \ J, M j ≤ ∑ _j ∈ Finset.univ \ J, thresh := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hnot : ¬ thresh ≤ M j := by
            intro hle
            exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩)
          linarith
        _ = ((Finset.univ \ J).card : ℝ) * thresh := by simp [nsmul_eq_mul]
        _ ≤ (K : ℝ) * thresh := by
          have hcard : ((Finset.univ \ J).card : ℝ) ≤ (K : ℝ) := by
            have : (Finset.univ \ J).card ≤ (Finset.univ : Finset (Fin K)).card :=
              Finset.card_le_card (Finset.sdiff_subset)
            simpa using this
          have ht_nn : 0 ≤ thresh := by positivity
          exact mul_le_mul_of_nonneg_right hcard ht_nn
        _ = (1 / 2 : ℝ) * R * (K : ℝ) * N ^ (-μ) := by simp only [thresh]; ring
    have hsplit : ∑ j : Fin K, M j = (∑ j ∈ J, M j) + ∑ j ∈ Finset.univ \ J, M j := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1; ext j; simp [em]
    have hJsum_lo : (1 / 2 : ℝ) * R * (K : ℝ) * N ^ (-μ) ≤ ∑ j ∈ J, M j := by linarith
    have hJsum_hi : ∑ j ∈ J, M j ≤ (J.card : ℝ) * (R * N ^ μ) := by
      calc
        ∑ j ∈ J, M j ≤ ∑ _j ∈ J, (R * N ^ μ) := Finset.sum_le_sum fun j _ => hMle j
        _ = (J.card : ℝ) * (R * N ^ μ) := by simp [nsmul_eq_mul]
    have hpow : N ^ (-(2 * μ)) * N ^ μ = N ^ (-μ) := by
      rw [← Real.rpow_add hN]
      congr 1; ring
    have hRNpos : 0 < R * N ^ μ := by positivity
    have hineq : (1 / 2 : ℝ) * N ^ (-(2 * μ)) * (K : ℝ) * (R * N ^ μ) ≤
        (J.card : ℝ) * (R * N ^ μ) := by
      calc
        (1 / 2 : ℝ) * N ^ (-(2 * μ)) * (K : ℝ) * (R * N ^ μ) =
            (1 / 2 : ℝ) * R * (K : ℝ) * (N ^ (-(2 * μ)) * N ^ μ) := by ring
        _ = (1 / 2 : ℝ) * R * (K : ℝ) * N ^ (-μ) := by rw [hpow]
        _ ≤ (J.card : ℝ) * (R * N ^ μ) := le_trans hJsum_lo hJsum_hi
    exact le_of_mul_le_mul_right hineq hRNpos
  · have hmem := (Finset.mem_filter.mp hj).2
    simpa [thresh, one_mul] using hmem

/-! Section C: Fourier analysis on F_3^N (charF3 orthogonality) -/

lemma charF3_zero : charF3 0 = 1 := by simp [charF3]

lemma charF3_one_ne_one : charF3 1 ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  simp [charF3] at hre
  norm_num at hre

lemma zmod3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  revert a; decide

lemma charF3_one : charF3 1 = -(1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I := by
  simp [charF3]

lemma charF3_two : charF3 2 = -(1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℝ) * Complex.I := by
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  simp [charF3, h20, h21]

lemma charF3_add (a b : ZMod 3) : charF3 (a + b) = charF3 a * charF3 b := by
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h11 : (1 : ZMod 3) + 1 = 2 := by decide
  have h12 : (1 : ZMod 3) + 2 = 0 := by decide
  have h21 : (2 : ZMod 3) + 1 = 0 := by decide
  have h22 : (2 : ZMod 3) + 2 = 1 := by decide
  rcases zmod3_cases a with rfl | rfl | rfl <;>
    rcases zmod3_cases b with rfl | rfl | rfl <;>
    simp only [add_zero, zero_add, h11, h12, h21, h22, charF3_zero, charF3_one, charF3_two,
      one_mul, mul_one, Complex.ofReal_div, Complex.ofReal_ofNat]
  · ring_nf; simp only [Complex.I_sq]; rw [hsq]; ring
  · ring_nf; simp only [Complex.I_sq]; rw [hsq]; ring
  · ring_nf; simp only [Complex.I_sq]; rw [hsq]; ring
  · ring_nf; simp only [Complex.I_sq]; rw [hsq]; ring

lemma charF3_neg (a : ZMod 3) : charF3 (-a) = starRingEnd ℂ (charF3 a) := by
  have hneg1 : -(1 : ZMod 3) = 2 := by decide
  have hneg2 : -(2 : ZMod 3) = 1 := by decide
  rcases zmod3_cases a with rfl | rfl | rfl
  · simp [charF3_zero]
  · rw [hneg1, charF3_two, charF3_one]; simp [Complex.conj_ofReal, map_ofNat]; ring
  · rw [hneg2, charF3_one, charF3_two]; simp [Complex.conj_ofReal, map_ofNat]

lemma charF3_sum : ∑ t : ZMod 3, charF3 t = 0 := by
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [huniv]
  rw [Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)))]
  rw [Finset.sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)))]
  rw [Finset.sum_singleton, charF3_zero, charF3_one, charF3_two]
  ring

lemma charF3_sum_indicator (t : ZMod 3) :
    (∑ s : ZMod 3, charF3 (s * t)) = if t = 0 then 3 else 0 := by
  rcases zmod3_cases t with rfl | rfl | rfl
  · simp only [mul_zero, charF3_zero, ite_true, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  · simp only [mul_one, show (1 : ZMod 3) ≠ 0 by decide, ite_false]
    exact charF3_sum
  · simp only [show (2 : ZMod 3) ≠ 0 by decide, ite_false]
    have hbij : ∑ s : ZMod 3, charF3 (s * 2) = ∑ s : ZMod 3, charF3 s := by
      refine Fintype.sum_equiv (Equiv.mulRight₀ (2 : ZMod 3) (by decide)) _ _ fun _ => rfl
    rw [hbij]
    exact charF3_sum

lemma dotF3_comm {N : ℕ} (x y : Fin N → ZMod 3) : dotF3 x y = dotF3 y x := by
  simp only [dotF3]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma dotF3_add_left {N : ℕ} (x y z : Fin N → ZMod 3) :
    dotF3 (x + y) z = dotF3 x z + dotF3 y z := by
  simp only [dotF3, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dotF3_add_right {N : ℕ} (x y z : Fin N → ZMod 3) :
    dotF3 x (y + z) = dotF3 x y + dotF3 x z := by
  simp only [dotF3, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dotF3_sub_left {N : ℕ} (x y z : Fin N → ZMod 3) :
    dotF3 (x - y) z = dotF3 x z - dotF3 y z := by
  simp only [dotF3, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma dotF3_smul_left {N : ℕ} (c : ZMod 3) (x y : Fin N → ZMod 3) :
    dotF3 (c • x) y = c * dotF3 x y := by
  simp only [dotF3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

lemma dotF3_neg_left {N : ℕ} (x y : Fin N → ZMod 3) : dotF3 (-x) y = -dotF3 x y := by
  simp only [dotF3, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma dotF3_zero_left {N : ℕ} (y : Fin N → ZMod 3) : dotF3 0 y = 0 := by
  simp [dotF3]

lemma dotF3_zero_right {N : ℕ} (x : Fin N → ZMod 3) : dotF3 x 0 = 0 := by
  simp [dotF3]

lemma sum_charF3_subspace {N : ℕ} (H : Submodule (ZMod 3) (Fin N → ZMod 3))
    (z : Fin N → ZMod 3) :
    ∑ h ∈ Finset.univ.filter (· ∈ H), charF3 (dotF3 h z) =
      if z ∈ annihilatorF3 H then ((Finset.univ.filter (· ∈ H)).card : ℂ) else 0 := by
  by_cases hz : z ∈ annihilatorF3 H
  · rw [if_pos hz]
    calc
      ∑ h ∈ Finset.univ.filter (· ∈ H), charF3 (dotF3 h z) =
          ∑ _h ∈ Finset.univ.filter (· ∈ H), (1 : ℂ) := by
        refine Finset.sum_congr rfl fun h hh => ?_
        rw [hz h (Finset.mem_filter.mp hh).2, charF3_zero]
      _ = ((Finset.univ.filter (· ∈ H)).card : ℂ) := by simp
  · rw [if_neg hz]
    have hex : ∃ u ∈ H, dotF3 u z ≠ 0 := by
      simp only [annihilatorF3, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
        Set.mem_setOf_eq] at hz
      push Not at hz
      exact hz
    obtain ⟨u, huH, huz⟩ := hex
    let u' : Fin N → ZMod 3 := (dotF3 u z)⁻¹ • u
    have hu'H : u' ∈ H := H.smul_mem _ huH
    have hu'z : dotF3 u' z = 1 := by
      rw [dotF3_smul_left, inv_mul_cancel₀ huz]
    let S := ∑ h ∈ Finset.univ.filter (· ∈ H), charF3 (dotF3 h z)
    have hshift : charF3 1 * S = S := by
      simp only [S, Finset.mul_sum]
      calc
        ∑ h ∈ Finset.univ.filter (· ∈ H), charF3 1 * charF3 (dotF3 h z) =
            ∑ h ∈ Finset.univ.filter (· ∈ H), charF3 (dotF3 (u' + h) z) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [dotF3_add_left, hu'z, charF3_add]
        _ = ∑ h ∈ Finset.univ.filter (· ∈ H), charF3 (dotF3 h z) := by
          refine Finset.sum_nbij (fun h => u' + h) ?_ ?_ ?_ ?_
          · intro h hh
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.add_mem hu'H (Finset.mem_filter.mp hh).2⟩
          · intro h₁ _ h₂ _ h; exact add_left_cancel h
          · intro h hh
            refine ⟨h - u', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              H.sub_mem (Finset.mem_filter.mp hh).2 hu'H⟩, by abel⟩
          · intro _ _; rfl
    have h0 : (charF3 1 - 1) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr charF3_one_ne_one)

lemma sum_charF3_univ {N : ℕ} (z : Fin N → ZMod 3) :
    ∑ y : Fin N → ZMod 3, charF3 (dotF3 y z) = if z = 0 then (3 : ℂ) ^ N else 0 := by
  have h := sum_charF3_subspace (⊤ : Submodule (ZMod 3) (Fin N → ZMod 3)) z
  have hfilt : (Finset.univ.filter (· ∈ (⊤ : Submodule (ZMod 3) (Fin N → ZMod 3)))) = Finset.univ := by
    ext y; simp
  have hann : z ∈ annihilatorF3 (⊤ : Submodule (ZMod 3) (Fin N → ZMod 3)) ↔ z = 0 := by
    constructor
    · intro hz
      ext i
      have hi := hz (Pi.single i 1) trivial
      simp only [dotF3] at hi
      rw [Finset.sum_eq_single i] at hi
      · simpa using hi
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    · rintro rfl h _; exact dotF3_zero_right h
  rw [hfilt] at h
  simp only [hann, Finset.card_univ, Fintype.card_pi, Fintype.card_fin] at h
  simpa using h

/-! Section D: Proof of claim_6 (Proposition 4.2) -/

theorem prove_claim_6 : claim_6 := by
  refine ⟨1, by norm_num, fun N x c hx => ⟨?_, ?_⟩⟩
  · calc
      ∑ y : Fin N → ZMod 3,
          ∏ α : Fin 4, ((if dotF3 y (x α) = c α then (1 : ℝ) else 0) - 1 / 3)
        ≤ ∑ _y : Fin N → ZMod 3, (1 : ℝ) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have habs : |∏ α : Fin 4, ((if dotF3 y (x α) = c α then (1 : ℝ) else 0) - 1 / 3)| ≤ 1 := by
            rw [Finset.abs_prod, Fin.prod_univ_four]
            have hle : ∀ α : Fin 4, |(if dotF3 y (x α) = c α then (1 : ℝ) else 0) - 1 / 3| ≤ 1 :=
              fun α => by split_ifs <;> norm_num
            have h0 := abs_nonneg ((if dotF3 y (x 0) = c 0 then (1 : ℝ) else 0) - 1 / 3)
            have h1 := abs_nonneg ((if dotF3 y (x 1) = c 1 then (1 : ℝ) else 0) - 1 / 3)
            have h2 := abs_nonneg ((if dotF3 y (x 2) = c 2 then (1 : ℝ) else 0) - 1 / 3)
            have h3 := abs_nonneg ((if dotF3 y (x 3) = c 3 then (1 : ℝ) else 0) - 1 / 3)
            have b0 := hle 0; have b1 := hle 1; have b2 := hle 2; have b3 := hle 3
            have p01 : |(if dotF3 y (x 0) = c 0 then (1 : ℝ) else 0) - 1 / 3| *
                |(if dotF3 y (x 1) = c 1 then (1 : ℝ) else 0) - 1 / 3| ≤ 1 := by nlinarith
            have p23 : |(if dotF3 y (x 2) = c 2 then (1 : ℝ) else 0) - 1 / 3| *
                |(if dotF3 y (x 3) = c 3 then (1 : ℝ) else 0) - 1 / 3| ≤ 1 := by nlinarith
            have p01_nn : 0 ≤ |(if dotF3 y (x 0) = c 0 then (1 : ℝ) else 0) - 1 / 3| *
                |(if dotF3 y (x 1) = c 1 then (1 : ℝ) else 0) - 1 / 3| := mul_nonneg h0 h1
            have p23_nn : 0 ≤ |(if dotF3 y (x 2) = c 2 then (1 : ℝ) else 0) - 1 / 3| *
                |(if dotF3 y (x 3) = c 3 then (1 : ℝ) else 0) - 1 / 3| := mul_nonneg h2 h3
            nlinarith
          exact le_trans (le_abs_self _) habs
      _ = 1 * (3 : ℝ) ^ N := by simp [Fintype.card_pi, Fintype.card_fin]
  · intro hno
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_prod, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_zero]
    let sgnOf : Bool → ZMod 3 := fun b => if b then 1 else -1
    have hfactor : ∀ (y : Fin N → ZMod 3) (α : Fin 4),
        (↑(if dotF3 y (x α) = c α then (1 : ℝ) else 0) - 1 / (3 : ℂ)) =
          (1 / 3 : ℂ) * ∑ b : Bool,
            charF3 (-(sgnOf b * c α)) * charF3 (dotF3 y (sgnOf b • x α)) := by
      intro y α
      have hind : (↑(if dotF3 y (x α) = c α then (1 : ℝ) else 0) : ℂ) =
          (1 / 3 : ℂ) * ∑ s : ZMod 3, charF3 (s * (dotF3 y (x α) - c α)) := by
        rw [charF3_sum_indicator]
        by_cases h : dotF3 y (x α) = c α
        · simp [h]
        · have hne : dotF3 y (x α) - c α ≠ 0 := sub_ne_zero.mpr h
          simp [h, hne]
      rw [hind]
      have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, -1} := by decide
      rw [huniv, Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, -1} : Finset (ZMod 3))),
        Finset.sum_insert (by decide : (1 : ZMod 3) ∉ ({-1} : Finset (ZMod 3))),
        Finset.sum_singleton]
      simp only [zero_mul, charF3_zero, Fintype.sum_bool, sgnOf, Bool.false_eq_true, ite_true, ite_false]
      have hterm : ∀ s : ZMod 3,
          charF3 (s * (dotF3 y (x α) - c α)) = charF3 (-(s * c α)) * charF3 (dotF3 y (s • x α)) := by
        intro s
        rw [← charF3_add, dotF3_comm y (s • x α), dotF3_smul_left, dotF3_comm (x α) y]
        congr 1; ring
      rw [hterm 1, hterm (-1)]
      ring
    simp_rw [hfactor]
    have hprod_sum : ∀ y : Fin N → ZMod 3,
        ∏ α : Fin 4, ((1 / 3 : ℂ) * ∑ b : Bool, charF3 (-(sgnOf b * c α)) * charF3 (dotF3 y (sgnOf b • x α))) =
          (1 / 3 : ℂ) ^ 4 * ∑ b : Fin 4 → Bool,
            (∏ α : Fin 4, charF3 (-(sgnOf (b α) * c α))) *
              charF3 (dotF3 y (∑ α : Fin 4, sgnOf (b α) • x α)) := by
      intro y
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      have hsum_dot : ∀ (f : Fin 4 → Fin N → ZMod 3),
          ∏ α : Fin 4, charF3 (dotF3 y (f α)) = charF3 (dotF3 y (∑ α : Fin 4, f α)) := by
        intro f
        rw [Fin.prod_univ_four, Fin.sum_univ_four]
        simp only [dotF3_add_right, charF3_add]
      exact hsum_dot (fun α => sgnOf (b α) • x α)
    simp_rw [hprod_sum]
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ => ?_)
    rw [← Finset.mul_sum, sum_charF3_univ]
    have hne : ∑ α : Fin 4, sgnOf (b α) • x α ≠ 0 := by
      intro h0
      apply hno
      refine ⟨fun α => sgnOf (b α), fun α => ?_, h0⟩
      by_cases hb : b α = true
      · left; exact if_pos hb
      · right; exact if_neg hb
    simp [hne]

/-! Section E: Proof of claim_7 (Lemma 5.1) -/

lemma additiveEnergy_eq_fourier {N : ℕ} (m : ℕ) (Δ : Finset (Fin N → ZMod 3)) :
    (additiveEnergy m Δ : ℝ) =
      ((3 : ℝ) ^ N)⁻¹ * ∑ y : Fin N → ZMod 3, ‖∑ x ∈ Δ, charF3 (dotF3 y x)‖ ^ (2 * m) := by
  have hC : ((additiveEnergy m Δ : ℂ)) * (3 : ℂ) ^ N =
      ∑ y : Fin N → ZMod 3,
        (∑ x ∈ Δ, charF3 (dotF3 y x)) ^ m * (∑ x ∈ Δ, starRingEnd ℂ (charF3 (dotF3 y x))) ^ m := by
    have hpow : ∀ y : Fin N → ZMod 3,
        (∑ x ∈ Δ, charF3 (dotF3 y x)) ^ m * (∑ x ∈ Δ, starRingEnd ℂ (charF3 (dotF3 y x))) ^ m =
          ∑ tup : (Fin m → Δ) × (Fin m → Δ),
            charF3 (dotF3 y ((∑ i : Fin m, (tup.1 i).1) - ∑ i : Fin m, (tup.2 i).1)) := by
      intro y
      have h1 : (∑ x ∈ Δ, charF3 (dotF3 y x)) ^ m =
          ∑ f : Fin m → Δ, ∏ i : Fin m, charF3 (dotF3 y (f i).1) := by
        rw [← Finset.sum_coe_sort Δ (fun x => charF3 (dotF3 y x))]
        have := Fintype.prod_sum (fun (_ : Fin m) (x : Δ) => charF3 (dotF3 y x.1))
        simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using this
      have h2 : (∑ x ∈ Δ, starRingEnd ℂ (charF3 (dotF3 y x))) ^ m =
          ∑ g : Fin m → Δ, ∏ i : Fin m, charF3 (dotF3 y (-(g i).1)) := by
        have hneg : ∀ x : Fin N → ZMod 3,
            starRingEnd ℂ (charF3 (dotF3 y x)) = charF3 (dotF3 y (-x)) := by
          intro x; rw [← charF3_neg, dotF3_comm y (-x), dotF3_neg_left, dotF3_comm x y]
        simp_rw [hneg]
        rw [← Finset.sum_coe_sort Δ (fun x => charF3 (dotF3 y (-x)))]
        have := Fintype.prod_sum (fun (_ : Fin m) (x : Δ) => charF3 (dotF3 y (-x.1)))
        simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using this
      rw [h1, h2, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun tup _ => ?_
      have hprod_char : ∀ (k : ℕ) (f : Fin k → Fin N → ZMod 3),
          ∏ i : Fin k, charF3 (dotF3 y (f i)) = charF3 (dotF3 y (∑ i : Fin k, f i)) := by
        intro k
        induction k with
        | zero => intro _; simp [dotF3_zero_right, charF3_zero]
        | succ k ih =>
          intro f
          rw [Fin.prod_univ_succ, Fin.sum_univ_succ, dotF3_add_right, charF3_add, ih]
      rw [hprod_char m (fun i => (tup.1 i).1), hprod_char m (fun i => -(tup.2 i).1),
        ← charF3_add, ← dotF3_add_right, Finset.sum_neg_distrib, ← sub_eq_add_neg]
    simp_rw [hpow]
    rw [Finset.sum_comm]
    simp_rw [sum_charF3_univ]
    simp only [sub_eq_zero, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, mul_zero,
      add_zero, nsmul_eq_mul, additiveEnergy]
  have hreal_rhs : ∀ y : Fin N → ZMod 3,
      (∑ x ∈ Δ, charF3 (dotF3 y x)) ^ m * (∑ x ∈ Δ, starRingEnd ℂ (charF3 (dotF3 y x))) ^ m =
        ((‖∑ x ∈ Δ, charF3 (dotF3 y x)‖ ^ (2 * m) : ℝ) : ℂ) := by
    intro y
    set z : ℂ := ∑ x ∈ Δ, charF3 (dotF3 y x)
    have hconj : ∑ x ∈ Δ, starRingEnd ℂ (charF3 (dotF3 y x)) = starRingEnd ℂ z := by
      simp only [z, map_sum]
    rw [hconj, ← mul_pow, Complex.mul_conj', pow_mul, Complex.ofReal_pow, Complex.ofReal_pow]
  simp_rw [hreal_rhs] at hC
  have hC' : (((additiveEnergy m Δ : ℝ) * (3 : ℝ) ^ N : ℝ) : ℂ) =
      ((∑ y : Fin N → ZMod 3, ‖∑ x ∈ Δ, charF3 (dotF3 y x)‖ ^ (2 * m) : ℝ) : ℂ) := by
    simpa [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow] using hC
  have hR := Complex.ofReal_injective hC'
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ N := by positivity
  rw [← hR]
  field_simp

lemma additiveEnergy_one {N : ℕ} (Δ : Finset (Fin N → ZMod 3)) :
    additiveEnergy 1 Δ = Δ.card := by
  simp only [additiveEnergy, Fin.sum_univ_one]
  let f : Δ → (Fin 1 → Δ) × (Fin 1 → Δ) := fun x => (fun _ => x, fun _ => x)
  have heq : Finset.univ.filter (fun tup : (Fin 1 → Δ) × (Fin 1 → Δ) => (tup.1 0).1 = (tup.2 0).1) =
      Finset.univ.image f := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
    constructor
    · intro h
      refine ⟨a 0, Prod.ext (funext fun i => by fin_cases i; rfl)
        (funext fun i => by fin_cases i; exact Subtype.ext h)⟩
    · rintro ⟨x, hx⟩
      have h1 : x = a 0 := congrFun (congrArg Prod.fst hx) 0
      have h2 : x = b 0 := congrFun (congrArg Prod.snd hx) 0
      rw [← h1, ← h2]
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro x y h; exact congrFun (congrArg Prod.fst h) 0

theorem prove_claim_7 : claim_7 := by
  intro N Δ m
  let g : (Fin N → ZMod 3) → ℝ := fun y => ‖∑ x ∈ Δ, charF3 (dotF3 y x)‖
  have hg_nn : ∀ y, 0 ≤ g y := fun y => norm_nonneg _
  have hE : ∀ k : ℕ, (additiveEnergy k Δ : ℝ) = ((3 : ℝ) ^ N)⁻¹ * ∑ y, g y ^ (2 * k) := fun k =>
    additiveEnergy_eq_fourier k Δ
  have hE1 : (Δ.card : ℝ) = ((3 : ℝ) ^ N)⁻¹ * ∑ y, g y ^ 2 := by
    rw [← additiveEnergy_one Δ]; simpa using hE 1
  constructor
  · intro hm
    by_cases hΔ : Δ = ∅
    · subst hΔ
      have h0 : additiveEnergy 2 (∅ : Finset (Fin N → ZMod 3)) = 0 := by
        simp [additiveEnergy]
      rw [h0, Nat.cast_zero, zero_pow (by omega : m - 1 ≠ 0), zero_div]
      exact Nat.cast_nonneg _
    · have hΔpos : (0 : ℝ) < (Δ.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hΔ)
      rw [div_le_iff₀ (pow_pos hΔpos _)]
      rw [hE 2, hE m, hE1]
      set S1 := ∑ y : Fin N → ZMod 3, g y ^ 2
      set S2 := ∑ y : Fin N → ZMod 3, g y ^ 4
      set Sm := ∑ y : Fin N → ZMod 3, g y ^ (2 * m)
      have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun y _ => by positivity
      have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun y _ => by positivity
      have hSm_nn : 0 ≤ Sm := Finset.sum_nonneg fun y _ => by positivity
      let p : ℝ := ((m : ℝ) - 1) / ((m : ℝ) - 2)
      let q : ℝ := (m : ℝ) - 1
      have hm2 : (2 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hp_pos : 0 < p := by simp only [p]; exact div_pos (by linarith) (by linarith)
      have hq_pos : 0 < q := by simp only [q]; linarith
      have hpq : p.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        refine ⟨?_, ?_⟩
        · simp only [p]; rw [one_lt_div (by linarith)]; linarith
        · simp only [p, q]
          have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
          have hm2' : (m : ℝ) - 2 ≠ 0 := by linarith
          field_simp [hm1, hm2']
          ring
      have hhold : S2 ≤ S1 ^ (1 / p) * Sm ^ (1 / q) := by
        let f₁ : (Fin N → ZMod 3) → ℝ := fun y => (g y ^ 2) ^ (1 / p)
        let f₂ : (Fin N → ZMod 3) → ℝ := fun y => (g y ^ (2 * m)) ^ (1 / q)
        have hprod : ∀ y, f₁ y * f₂ y = g y ^ 4 := by
          intro y
          by_cases hgy : g y = 0
          · simp only [f₁, f₂, hgy]
            rw [zero_pow (by norm_num : 2 ≠ 0), zero_pow (by omega : 2 * m ≠ 0),
              Real.zero_rpow (ne_of_gt (one_div_pos.mpr hp_pos)),
              Real.zero_rpow (ne_of_gt (one_div_pos.mpr hq_pos)),
              mul_zero, zero_pow (by norm_num : 4 ≠ 0)]
          · have hgy_pos : 0 < g y := lt_of_le_of_ne (hg_nn y) (Ne.symm hgy)
            simp only [f₁, f₂]
            rw [← Real.rpow_natCast (g y) 2, ← Real.rpow_natCast (g y) (2 * m),
              ← Real.rpow_mul (le_of_lt hgy_pos), ← Real.rpow_mul (le_of_lt hgy_pos),
              ← Real.rpow_add hgy_pos, ← Real.rpow_natCast (g y) 4]
            congr 1
            simp only [p, q, Nat.cast_mul, Nat.cast_ofNat]
            have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
            have hm2_ne : (m : ℝ) - 2 ≠ 0 := by linarith
            field_simp; ring
        have h1p : ∀ y, f₁ y ^ p = g y ^ 2 := fun y => by
          simp only [f₁]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hp_pos),
            Real.rpow_one]
        have h2q : ∀ y, f₂ y ^ q = g y ^ (2 * m) := fun y => by
          simp only [f₂]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hq_pos),
            Real.rpow_one]
        have hcs := Real.inner_le_Lp_mul_Lq Finset.univ f₁ f₂ hpq
        have hL : ∑ y : Fin N → ZMod 3, f₁ y * f₂ y = S2 :=
          Finset.sum_congr rfl fun y _ => hprod y
        have hR1 : ∑ y : Fin N → ZMod 3, |f₁ y| ^ p = S1 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _), h1p y]
        have hR2 : ∑ y : Fin N → ZMod 3, |f₂ y| ^ q = Sm := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _), h2q y]
        rw [hL, hR1, hR2] at hcs
        exact hcs
      have hpow_m : S2 ^ (m - 1) ≤ S1 ^ (m - 2) * Sm := by
        have h1 : S2 ^ (m - 1) ≤ (S1 ^ (1 / p) * Sm ^ (1 / q)) ^ (m - 1) :=
          pow_le_pow_left₀ hS2_nn hhold (m - 1)
        rw [mul_pow] at h1
        have hq_nat : ((m - 1 : ℕ) : ℝ) = q := by
          simp only [q, Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
        have hp_nat : ((m - 1 : ℕ) : ℝ) / p = ((m - 2 : ℕ) : ℝ) := by
          rw [hq_nat]
          simp only [p, q, Nat.cast_sub (show 2 ≤ m by omega), Nat.cast_ofNat]
          have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
          field_simp
        have ha : (S1 ^ (1 / p)) ^ (m - 1) = S1 ^ (m - 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hS1_nn, one_div_mul_eq_div, hp_nat,
            Real.rpow_natCast]
        have hb : (Sm ^ (1 / q)) ^ (m - 1) = Sm := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hSm_nn, hq_nat,
            one_div_mul_cancel (ne_of_gt hq_pos), Real.rpow_one]
        rw [ha, hb] at h1
        exact h1
      have hfactor : (((3 : ℝ) ^ N)⁻¹ * S2) ^ (m - 1) =
          (((3 : ℝ) ^ N)⁻¹) ^ (m - 1) * S2 ^ (m - 1) := mul_pow _ _ _
      have hfactorR : (((3 : ℝ) ^ N)⁻¹ * Sm) * (((3 : ℝ) ^ N)⁻¹ * S1) ^ (m - 2) =
          (((3 : ℝ) ^ N)⁻¹) ^ (m - 1) * (S1 ^ (m - 2) * Sm) := by
        rw [mul_pow]
        have hm_eq : m - 1 = (m - 2) + 1 := by omega
        rw [hm_eq, pow_succ]
        ring
      rw [hfactor, hfactorR]
      exact mul_le_mul_of_nonneg_left hpow_m (by positivity)
  · intro hm
    by_cases hm4 : m = 4
    · subst hm4
      have h1 : (((4 : ℕ) : ℝ) - 1) / 3 = 1 := by norm_num
      have h2 : (((4 : ℕ) : ℝ) - 4) / 3 = 0 := by norm_num
      rw [h1, h2, Real.rpow_one, Real.rpow_zero, div_one]
    · have hm5 : 5 ≤ m := by omega
      by_cases hΔ : Δ = ∅
      · subst hΔ
        have h0 : additiveEnergy 4 (∅ : Finset (Fin N → ZMod 3)) = 0 := by
          simp [additiveEnergy]
        have hexp : (((m : ℝ) - 1) / 3) ≠ 0 := by
          have : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
          linarith
        rw [h0, Nat.cast_zero, Real.zero_rpow hexp, zero_div]
        exact Nat.cast_nonneg _
      · have hΔpos : (0 : ℝ) < (Δ.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hΔ)
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hΔpos _)]
        rw [hE 4, hE m, hE1]
        set S1 := ∑ y : Fin N → ZMod 3, g y ^ 2
        set S4 := ∑ y : Fin N → ZMod 3, g y ^ 8
        set Sm := ∑ y : Fin N → ZMod 3, g y ^ (2 * m)
        have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun y _ => by positivity
        have hS4_nn : 0 ≤ S4 := Finset.sum_nonneg fun y _ => by positivity
        have hSm_nn : 0 ≤ Sm := Finset.sum_nonneg fun y _ => by positivity
        let p : ℝ := ((m : ℝ) - 1) / ((m : ℝ) - 4)
        let q : ℝ := ((m : ℝ) - 1) / 3
        have hm5R : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
        have hp_pos : 0 < p := by simp only [p]; exact div_pos (by linarith) (by linarith)
        have hq_pos : 0 < q := by simp only [q]; linarith
        have hpq : p.HolderConjugate q := by
          rw [Real.holderConjugate_iff]
          refine ⟨?_, ?_⟩
          · simp only [p]; rw [one_lt_div (by linarith)]; linarith
          · simp only [p, q]
            have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
            have hm4' : (m : ℝ) - 4 ≠ 0 := by linarith
            field_simp [hm1, hm4']
            ring
        have hhold : S4 ≤ S1 ^ (1 / p) * Sm ^ (1 / q) := by
          let f₁ : (Fin N → ZMod 3) → ℝ := fun y => (g y ^ 2) ^ (1 / p)
          let f₂ : (Fin N → ZMod 3) → ℝ := fun y => (g y ^ (2 * m)) ^ (1 / q)
          have hprod : ∀ y, f₁ y * f₂ y = g y ^ 8 := by
            intro y
            by_cases hgy : g y = 0
            · simp only [f₁, f₂, hgy]
              rw [zero_pow (by norm_num : 2 ≠ 0), zero_pow (by omega : 2 * m ≠ 0),
                Real.zero_rpow (ne_of_gt (one_div_pos.mpr hp_pos)),
                Real.zero_rpow (ne_of_gt (one_div_pos.mpr hq_pos)),
                mul_zero, zero_pow (by norm_num : 8 ≠ 0)]
            · have hgy_pos : 0 < g y := lt_of_le_of_ne (hg_nn y) (Ne.symm hgy)
              simp only [f₁, f₂]
              rw [← Real.rpow_natCast (g y) 2, ← Real.rpow_natCast (g y) (2 * m),
                ← Real.rpow_mul (le_of_lt hgy_pos), ← Real.rpow_mul (le_of_lt hgy_pos),
                ← Real.rpow_add hgy_pos, ← Real.rpow_natCast (g y) 8]
              congr 1
              simp only [p, q, Nat.cast_mul, Nat.cast_ofNat]
              have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
              have hm4_ne : (m : ℝ) - 4 ≠ 0 := by linarith
              field_simp; ring
          have h1p : ∀ y, f₁ y ^ p = g y ^ 2 := fun y => by
            simp only [f₁]
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hp_pos),
              Real.rpow_one]
          have h2q : ∀ y, f₂ y ^ q = g y ^ (2 * m) := fun y => by
            simp only [f₂]
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hq_pos),
              Real.rpow_one]
          have hcs := Real.inner_le_Lp_mul_Lq Finset.univ f₁ f₂ hpq
          have hL : ∑ y : Fin N → ZMod 3, f₁ y * f₂ y = S4 :=
            Finset.sum_congr rfl fun y _ => hprod y
          have hR1 : ∑ y : Fin N → ZMod 3, |f₁ y| ^ p = S1 := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _), h1p y]
          have hR2 : ∑ y : Fin N → ZMod 3, |f₂ y| ^ q = Sm := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _), h2q y]
          rw [hL, hR1, hR2] at hcs
          exact hcs
        have hpow_q : S4 ^ q ≤ S1 ^ (((m : ℝ) - 4) / 3) * Sm := by
          have h1 : S4 ^ q ≤ (S1 ^ (1 / p) * Sm ^ (1 / q)) ^ q :=
            Real.rpow_le_rpow hS4_nn hhold (le_of_lt hq_pos)
          rw [Real.mul_rpow (Real.rpow_nonneg hS1_nn _) (Real.rpow_nonneg hSm_nn _)] at h1
          have ha : (S1 ^ (1 / p)) ^ q = S1 ^ (((m : ℝ) - 4) / 3) := by
            rw [← Real.rpow_mul hS1_nn]
            congr 1
            simp only [p, q]
            have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
            field_simp
          have hb : (Sm ^ (1 / q)) ^ q = Sm := by
            rw [← Real.rpow_mul hSm_nn, one_div_mul_cancel (ne_of_gt hq_pos),
              Real.rpow_one]
          rw [ha, hb] at h1
          exact h1
        have h3pos : 0 < ((3 : ℝ) ^ N)⁻¹ := by positivity
        have hL : (((3 : ℝ) ^ N)⁻¹ * S4) ^ q = (((3 : ℝ) ^ N)⁻¹) ^ q * S4 ^ q :=
          Real.mul_rpow (le_of_lt h3pos) hS4_nn
        have hR : (((3 : ℝ) ^ N)⁻¹ * Sm) * (((3 : ℝ) ^ N)⁻¹ * S1) ^ (((m : ℝ) - 4) / 3) =
            (((3 : ℝ) ^ N)⁻¹) ^ q * (S1 ^ (((m : ℝ) - 4) / 3) * Sm) := by
          rw [Real.mul_rpow (le_of_lt h3pos) hS1_nn]
          have hexp : (((3 : ℝ) ^ N)⁻¹) ^ q =
              ((3 : ℝ) ^ N)⁻¹ * (((3 : ℝ) ^ N)⁻¹) ^ (((m : ℝ) - 4) / 3) := by
            calc
              (((3 : ℝ) ^ N)⁻¹) ^ q = (((3 : ℝ) ^ N)⁻¹) ^ (1 + ((m : ℝ) - 4) / 3) := by
                congr 1; simp only [q]; ring
              _ = (((3 : ℝ) ^ N)⁻¹) ^ (1 : ℝ) * (((3 : ℝ) ^ N)⁻¹) ^ (((m : ℝ) - 4) / 3) :=
                Real.rpow_add h3pos _ _
              _ = ((3 : ℝ) ^ N)⁻¹ * (((3 : ℝ) ^ N)⁻¹) ^ (((m : ℝ) - 4) / 3) := by
                rw [Real.rpow_one]
          rw [hexp]; ring
        change (((3 : ℝ) ^ N)⁻¹ * S4) ^ q ≤
          (((3 : ℝ) ^ N)⁻¹ * Sm) * (((3 : ℝ) ^ N)⁻¹ * S1) ^ (((m : ℝ) - 4) / 3)
        rw [hL, hR]
        exact mul_le_mul_of_nonneg_left hpow_q (Real.rpow_nonneg (le_of_lt h3pos) _)

/-! Section G: Proofs of claim_9 (Prop 8.1), claim_10 (Prop 8.2), claim_11 (Prop 8.3) -/

lemma sum_fourier_subspace_sq {N : ℕ} (A : Finset (Fin N → ZMod 3))
    (H : Submodule (ZMod 3) (Fin N → ZMod 3)) :
    ∑ h ∈ Finset.univ.filter (· ∈ H), ‖fourierSet A h‖ ^ 2 =
      ((Finset.univ.filter (· ∈ H)).card : ℝ) * ((3 : ℝ) ^ (2 * N))⁻¹ *
        (((A ×ˢ A).filter (fun p => p.1 - p.2 ∈ annihilatorF3 H)).card : ℝ) := by
  have hC : ∑ h ∈ Finset.univ.filter (· ∈ H),
      fourierSet A h * starRingEnd ℂ (fourierSet A h) =
      ((Finset.univ.filter (· ∈ H)).card : ℂ) * ((3 : ℂ) ^ (2 * N))⁻¹ *
        (((A ×ˢ A).filter (fun p => p.1 - p.2 ∈ annihilatorF3 H)).card : ℂ) := by
    have hexp : ∀ h : Fin N → ZMod 3,
        fourierSet A h * starRingEnd ℂ (fourierSet A h) =
          ((3 : ℂ) ^ (2 * N))⁻¹ *
            ∑ p ∈ A ×ˢ A, charF3 (dotF3 h (p.1 - p.2)) := by
      intro h
      simp only [fourierSet, map_mul, map_inv₀, map_pow, map_ofNat, map_sum]
      have hinv : ((3 : ℂ) ^ N)⁻¹ * ((3 : ℂ) ^ N)⁻¹ = ((3 : ℂ) ^ (2 * N))⁻¹ := by
        rw [← mul_inv, ← pow_add, two_mul]
      calc
        ((3 : ℂ) ^ N)⁻¹ * (∑ a ∈ A, charF3 (dotF3 a h)) *
            (((3 : ℂ) ^ N)⁻¹ * ∑ b ∈ A, starRingEnd ℂ (charF3 (dotF3 b h))) =
            (((3 : ℂ) ^ N)⁻¹ * ((3 : ℂ) ^ N)⁻¹) *
              ((∑ a ∈ A, charF3 (dotF3 a h)) * ∑ b ∈ A, starRingEnd ℂ (charF3 (dotF3 b h))) := by ring
        _ = ((3 : ℂ) ^ (2 * N))⁻¹ * ∑ p ∈ A ×ˢ A, charF3 (dotF3 h (p.1 - p.2)) := by
          rw [hinv, Finset.sum_mul_sum, ← Finset.sum_product']
          congr 1
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← charF3_neg, ← charF3_add, dotF3_comm p.1 h, dotF3_comm p.2 h,
            dotF3_comm h (p.1 - p.2), dotF3_sub_left, dotF3_comm p.1 h, dotF3_comm p.2 h,
            sub_eq_add_neg]
    simp_rw [hexp]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [sum_charF3_subspace]
    simp only [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    ring
  have hreal : ∀ h : Fin N → ZMod 3,
      fourierSet A h * starRingEnd ℂ (fourierSet A h) = ((‖fourierSet A h‖ ^ 2 : ℝ) : ℂ) := by
    intro h; rw [Complex.mul_conj', Complex.ofReal_pow]
  simp_rw [hreal] at hC
  have hC' : ((∑ h ∈ Finset.univ.filter (· ∈ H), ‖fourierSet A h‖ ^ 2 : ℝ) : ℂ) =
      ((((Finset.univ.filter (· ∈ H)).card : ℝ) * ((3 : ℝ) ^ (2 * N))⁻¹ *
        (((A ×ˢ A).filter (fun p => p.1 - p.2 ∈ annihilatorF3 H)).card : ℝ) : ℝ) : ℂ) := by
    simpa [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow] using hC
  exact Complex.ofReal_injective hC'

theorem prove_claim_9 : claim_9 := by
  intro N A
  have h := sum_fourier_subspace_sq A (⊤ : Submodule (ZMod 3) (Fin N → ZMod 3))
  have hfilt : Finset.univ.filter (· ∈ (⊤ : Submodule (ZMod 3) (Fin N → ZMod 3))) = Finset.univ := by
    ext x; simp
  have hann : ∀ p : (Fin N → ZMod 3) × (Fin N → ZMod 3),
      p.1 - p.2 ∈ annihilatorF3 (⊤ : Submodule (ZMod 3) (Fin N → ZMod 3)) ↔ p.1 = p.2 := by
    intro p
    constructor
    · intro hp
      apply sub_eq_zero.mp
      ext i
      have hi := hp (Pi.single i 1) trivial
      simp only [dotF3] at hi
      rw [Finset.sum_eq_single i] at hi
      · simpa using hi
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    · intro heq h _
      rw [heq, sub_self, dotF3_zero_right]
  have hdiag : ((A ×ˢ A).filter (fun p => p.1 - p.2 ∈
      annihilatorF3 (⊤ : Submodule (ZMod 3) (Fin N → ZMod 3)))).card = A.card := by
    have heq : (A ×ˢ A).filter (fun p => p.1 - p.2 ∈
        annihilatorF3 (⊤ : Submodule (ZMod 3) (Fin N → ZMod 3))) = A.image (fun a => (a, a)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, hann, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨⟨ha, _⟩, hab⟩ => ⟨a, ha, rfl, hab⟩, fun ⟨c, hc, hca, hcb⟩ => ⟨⟨hca ▸ hc, hcb ▸ hc⟩, hca.symm.trans hcb⟩⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  rw [hfilt, hdiag] at h
  have hcard : ((Finset.univ : Finset (Fin N → ZMod 3)).card : ℝ) = (3 : ℝ) ^ N := by
    simp [Fintype.card_pi, Fintype.card_fin]
  rw [hcard] at h
  rw [h]
  have h3 : (3 : ℝ) ^ (2 * N) = (3 : ℝ) ^ N * (3 : ℝ) ^ N := by rw [← pow_add, two_mul]
  rw [h3]
  field_simp

lemma finrank_add_annihilatorF3 {N : ℕ} (H : Submodule (ZMod 3) (Fin N → ZMod 3)) :
    Module.finrank (ZMod 3) H + Module.finrank (ZMod 3) (annihilatorF3 H) = N := by
  let φ : (Fin N → ZMod 3) →ₗ[ZMod 3] (H →ₗ[ZMod 3] ZMod 3) :=
    { toFun := fun x =>
        { toFun := fun h => dotF3 h.1 x
          map_add' := fun a b => dotF3_add_left a.1 b.1 x
          map_smul' := fun c a => by
            simp only [SetLike.val_smul, dotF3_smul_left, RingHom.id_apply, smul_eq_mul] }
      map_add' := fun x y => by ext h; exact dotF3_add_right h.1 x y
      map_smul' := fun c x => by
        ext h
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          dotF3_comm h.1 (c • x), dotF3_smul_left, dotF3_comm x h.1, RingHom.id_apply] }
  have hker : LinearMap.ker φ = annihilatorF3 H := by
    ext x
    simp only [LinearMap.mem_ker, annihilatorF3, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
    constructor
    · intro hx h hh; exact congrArg (fun f : H →ₗ[ZMod 3] ZMod 3 => f ⟨h, hh⟩) hx
    · intro hx; ext ⟨h, hh⟩; exact hx h hh
  have hsurj : Function.Surjective φ := by
    intro g
    obtain ⟨G, hG⟩ := g.exists_extend
    refine ⟨fun i => G (Pi.single i 1), ?_⟩
    ext ⟨h, hh⟩
    change dotF3 h (fun i => G (Pi.single i 1)) = g ⟨h, hh⟩
    have hh_sum : h = ∑ i : Fin N, h i • Pi.single i (1 : ZMod 3) := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    calc
      dotF3 h (fun i => G (Pi.single i 1)) =
          ∑ i : Fin N, h i * G (Pi.single i 1) := rfl
      _ = G (∑ i : Fin N, h i • Pi.single i (1 : ZMod 3)) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_; simp [map_smul]
      _ = G h := by rw [← hh_sum]
      _ = g ⟨h, hh⟩ := by
        have := congrArg (fun f : H →ₗ[ZMod 3] ZMod 3 => f ⟨h, hh⟩) hG
        simpa using this
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Module.finrank_pi (ZMod 3),
    Fintype.card_fin, Subspace.dual_finrank_eq] at hrn
  exact hrn

lemma isCompl_of_transverse {N : ℕ} (H V : Submodule (ZMod 3) (Fin N → ZMod 3))
    (hdim : Module.finrank (ZMod 3) V = Module.finrank (ZMod 3) H)
    (hsup : V ⊔ annihilatorF3 H = ⊤) : IsCompl V (annihilatorF3 H) := by
  refine ⟨?_, by rw [codisjoint_iff, hsup]⟩
  rw [disjoint_iff]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq V (annihilatorF3 H)
  rw [hsup, finrank_top, Module.finrank_pi (ZMod 3), Fintype.card_fin, hdim,
    finrank_add_annihilatorF3 H] at h1
  have hinf0 : Module.finrank (ZMod 3) (V ⊓ annihilatorF3 H : Submodule (ZMod 3) (Fin N → ZMod 3)) = 0 := by
    omega
  exact Submodule.finrank_eq_zero.mp hinf0

lemma fiber_disjoint_union {N : ℕ} (A : Finset (Fin N → ZMod 3))
    (H V : Submodule (ZMod 3) (Fin N → ZMod 3))
    (hcompl : IsCompl V (annihilatorF3 H)) :
    (A ×ˢ A).filter (fun p => p.1 - p.2 ∈ annihilatorF3 H) =
      (Finset.univ.filter (· ∈ V)).biUnion (fun v => fiberSet A H v ×ˢ fiberSet A H v) ∧
    Set.PairwiseDisjoint (Finset.univ.filter (· ∈ V) : Set (Fin N → ZMod 3))
      (fun v => fiberSet A H v ×ˢ fiberSet A H v) ∧
    A = (Finset.univ.filter (· ∈ V)).biUnion (fun v => fiberSet A H v) ∧
    Set.PairwiseDisjoint (Finset.univ.filter (· ∈ V) : Set (Fin N → ZMod 3))
      (fun v => fiberSet A H v) := by
  have hunique : ∀ x : Fin N → ZMod 3, ∃ v ∈ V, x - v ∈ annihilatorF3 H := by
    intro x
    have hx : x ∈ V ⊔ annihilatorF3 H := by rw [hcompl.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at hx
    obtain ⟨v, hv, u, hu, hvu⟩ := hx
    refine ⟨v, hv, ?_⟩
    have : x - v = u := by rw [← hvu]; abel
    rw [this]; exact hu
  have hdisj_fiber : Set.PairwiseDisjoint (Finset.univ.filter (· ∈ V) : Set (Fin N → ZMod 3))
      (fun v => fiberSet A H v) := by
    intro v₁ hv₁ v₂ hv₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    have h1 : a - v₁ ∈ annihilatorF3 H := (Finset.mem_filter.mp ha₁).2
    have h2 : a - v₂ ∈ annihilatorF3 H := (Finset.mem_filter.mp ha₂).2
    have hdiff_ann : v₂ - v₁ ∈ annihilatorF3 H := by
      have : v₂ - v₁ = (a - v₁) - (a - v₂) := by abel
      rw [this]
      exact (annihilatorF3 H).sub_mem h1 h2
    have hdiff_V : v₂ - v₁ ∈ V :=
      V.sub_mem (Finset.mem_filter.mp hv₂).2 (Finset.mem_filter.mp hv₁).2
    have hbot : v₂ - v₁ ∈ (⊥ : Submodule (ZMod 3) (Fin N → ZMod 3)) := by
      rw [← hcompl.inf_eq_bot]; exact ⟨hdiff_V, hdiff_ann⟩
    rw [Submodule.mem_bot] at hbot
    exact hne (sub_eq_zero.mp hbot).symm
  refine ⟨?_, ?_, ?_, hdisj_fiber⟩
  · ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ,
      true_and, fiberSet]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab⟩
      obtain ⟨v, hv, hav⟩ := hunique a
      refine ⟨v, hv, ⟨ha, hav⟩, ⟨hb, ?_⟩⟩
      have : b - v = (a - v) - (a - b) := by abel
      rw [this]
      exact (annihilatorF3 H).sub_mem hav hab
    · rintro ⟨v, _, ⟨ha, hav⟩, ⟨hb, hbv⟩⟩
      refine ⟨⟨ha, hb⟩, ?_⟩
      have : a - b = (a - v) - (b - v) := by abel
      rw [this]
      exact (annihilatorF3 H).sub_mem hav hbv
  · intro v₁ hv₁ v₂ hv₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact Finset.disjoint_left.mp (hdisj_fiber hv₁ hv₂ hne)
      (Finset.mem_product.mp hp₁).1 (Finset.mem_product.mp hp₂).1
  · ext a
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, fiberSet]
    constructor
    · intro ha
      obtain ⟨v, hv, hav⟩ := hunique a
      exact ⟨v, hv, ha, hav⟩
    · rintro ⟨_, _, ha, _⟩; exact ha

lemma card_subspace_eq_three_pow {N : ℕ} (H : Submodule (ZMod 3) (Fin N → ZMod 3)) :
    (Finset.univ.filter (· ∈ H)).card = 3 ^ Module.finrank (ZMod 3) H := by
  have h1 : (Finset.univ.filter (· ∈ H)).card = Fintype.card H := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1]
  have h2 := Module.card_eq_pow_finrank (K := ZMod 3) (V := H)
  simpa using h2

theorem prove_claim_10 : claim_10 := by
  intro N A H V hdim hsup
  have hcompl := isCompl_of_transverse H V hdim hsup
  obtain ⟨hpair_eq, hpair_disj, hA_eq, hA_disj⟩ := fiber_disjoint_union A H V hcompl
  have hpart1 : ∑ h ∈ Finset.univ.filter (· ∈ H), ‖fourierSet A h‖ ^ 2 =
      ((Finset.univ.filter (· ∈ H)).card : ℝ) * ((3 : ℝ) ^ (2 * N))⁻¹ *
        ∑ v ∈ Finset.univ.filter (· ∈ V), ((fiberSet A H v).card : ℝ) ^ 2 := by
    rw [sum_fourier_subspace_sq A H, hpair_eq, Finset.card_biUnion hpair_disj]
    congr 1
    simp only [Finset.card_product, ← sq, Nat.cast_sum, Nat.cast_pow]
  refine ⟨hpart1, ?_⟩
  have h0_mem : (0 : Fin N → ZMod 3) ∈ Finset.univ.filter (· ∈ H) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.zero_mem⟩
  have hsplit_zero : ∑ h ∈ Finset.univ.filter (· ∈ H), ‖fourierSet A h‖ ^ 2 =
      ‖fourierSet A 0‖ ^ 2 +
        ∑ h ∈ Finset.univ.filter (fun h => h ∈ H ∧ h ≠ 0), ‖fourierSet A h‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ h0_mem]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext h; simp [and_comm]
  have hfourier0 : ‖fourierSet A 0‖ ^ 2 = ((3 : ℝ) ^ (2 * N))⁻¹ * (A.card : ℝ) ^ 2 := by
    have h0 : fourierSet A 0 = (((3 : ℝ) ^ N)⁻¹ * (A.card : ℝ) : ℝ) := by
      simp only [fourierSet, dotF3_zero_right, charF3_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat,
        Complex.ofReal_natCast]
    have hnn : 0 ≤ ((3 : ℝ) ^ N)⁻¹ * (A.card : ℝ) :=
      mul_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num) N)) (Nat.cast_nonneg _)
    rw [h0, Complex.norm_real, Real.norm_of_nonneg hnn, mul_pow, inv_pow,
      ← pow_mul, mul_comm N 2]
  have hsum_A : ∑ v ∈ Finset.univ.filter (· ∈ V), ((fiberSet A H v).card : ℝ) = (A.card : ℝ) := by
    have hnat : ∑ v ∈ Finset.univ.filter (· ∈ V), (fiberSet A H v).card = A.card := by
      conv_rhs => rw [hA_eq, Finset.card_biUnion hA_disj]
    exact_mod_cast hnat
  have hcard_eq : (Finset.univ.filter (· ∈ V)).card = (Finset.univ.filter (· ∈ H)).card := by
    rw [card_subspace_eq_three_pow V, card_subspace_eq_three_pow H, hdim]
  have hHpos : (0 : ℝ) < ((Finset.univ.filter (· ∈ H)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, h0_mem⟩
  set hH : ℝ := ((Finset.univ.filter (· ∈ H)).card : ℝ)
  have hHne : hH ≠ 0 := ne_of_gt hHpos
  have halg : ∑ v ∈ Finset.univ.filter (· ∈ V),
        (((fiberSet A H v).card : ℝ) - (A.card : ℝ) / hH) ^ 2 =
      (∑ v ∈ Finset.univ.filter (· ∈ V), ((fiberSet A H v).card : ℝ) ^ 2) -
        (A.card : ℝ) ^ 2 / hH := by
    have hsq : ∀ v, (((fiberSet A H v).card : ℝ) - (A.card : ℝ) / hH) ^ 2 =
        ((fiberSet A H v).card : ℝ) ^ 2 -
          2 * ((A.card : ℝ) / hH) * ((fiberSet A H v).card : ℝ) +
          ((A.card : ℝ) / hH) ^ 2 := fun v => by ring
    simp_rw [hsq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_A,
      Finset.sum_const, nsmul_eq_mul, hcard_eq]
    change _ - _ + hH * ((A.card : ℝ) / hH) ^ 2 = _
    field_simp [hHne]
    ring
  rw [halg]
  have hcancel : hH * ((3 : ℝ) ^ (2 * N))⁻¹ *
      ((∑ v ∈ Finset.univ.filter (· ∈ V), ((fiberSet A H v).card : ℝ) ^ 2) -
        (A.card : ℝ) ^ 2 / hH) =
      hH * ((3 : ℝ) ^ (2 * N))⁻¹ *
        (∑ v ∈ Finset.univ.filter (· ∈ V), ((fiberSet A H v).card : ℝ) ^ 2) -
      ((3 : ℝ) ^ (2 * N))⁻¹ * (A.card : ℝ) ^ 2 := by
    field_simp [hHne]
  rw [hcancel, ← hpart1, ← hfourier0]
  linarith

theorem prove_claim_11 : claim_11 := by
  intro N A H K V W hHK hdimV hsupV _ _ _
  have hcomplV := isCompl_of_transverse H V hdimV hsupV
  obtain ⟨_, _, hA_eq, hA_disj⟩ := fiber_disjoint_union A H V hcomplV
  have hH_pos : (0 : ℝ) < ((Finset.univ.filter (· ∈ H)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.zero_mem⟩⟩
  have hquot_sum : ∀ v ∈ Finset.univ.filter (· ∈ V),
      ((Finset.univ.filter (· ∈ H)).card : ℝ) *
        ∑ q ∈ Finset.univ.filter (fun q : (Fin N → ZMod 3) ⧸ H => q ∈ K.map H.mkQ),
          ‖fiberFourier A H v q‖ ^ 2 =
        ∑ k ∈ Finset.univ.filter (· ∈ K),
          ‖((Finset.univ.filter (· ∈ H)).card : ℂ) / ((3 : ℂ) ^ N) *
            ∑ a ∈ fiberSet A H v, charF3 (dotF3 (a - v) k)‖ ^ 2 := by
    intro v _
    let fK : (Fin N → ZMod 3) → ℝ := fun k =>
      ‖((Finset.univ.filter (· ∈ H)).card : ℂ) / ((3 : ℂ) ^ N) *
        ∑ a ∈ fiberSet A H v, charF3 (dotF3 (a - v) k)‖ ^ 2
    have hfK_mk : ∀ k : Fin N → ZMod 3, fK k = ‖fiberFourier A H v (H.mkQ k)‖ ^ 2 := fun _ => rfl
    rw [Finset.sum_congr rfl fun k _ => hfK_mk k]
    let Q := Finset.univ.filter (fun q : (Fin N → ZMod 3) ⧸ H => q ∈ K.map H.mkQ)
    have hK_eq : Finset.univ.filter (· ∈ K) =
        Q.biUnion (fun q => (Finset.univ.filter (· ∈ K)).filter (fun k => H.mkQ k = q)) := by
      ext k
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Q]
      constructor
      · intro hk
        exact ⟨H.mkQ k, Submodule.mem_map_of_mem hk, hk, rfl⟩
      · rintro ⟨_, _, hk, _⟩; exact hk
    have hdisjQ : Set.PairwiseDisjoint (Q : Set ((Fin N → ZMod 3) ⧸ H))
        (fun q => (Finset.univ.filter (· ∈ K)).filter (fun k => H.mkQ k = q)) := by
      intro q₁ _ q₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      exact hne ((Finset.mem_filter.mp hk₁).2.symm.trans (Finset.mem_filter.mp hk₂).2)
    rw [hK_eq, Finset.sum_biUnion hdisjQ]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq_mem : q ∈ K.map H.mkQ := (Finset.mem_filter.mp hq).2
    rw [Submodule.mem_map] at hq_mem
    obtain ⟨k₀, hk₀K, rfl⟩ := hq_mem
    have hfiber_card : ((Finset.univ.filter (· ∈ K)).filter (fun k => H.mkQ k = H.mkQ k₀)).card =
        (Finset.univ.filter (· ∈ H)).card := by
      refine Finset.card_bij (fun k _ => k - k₀) ?_ ?_ ?_
      · intro k hk
        have hmk : H.mkQ k = H.mkQ k₀ := (Finset.mem_filter.mp hk).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Submodule.Quotient.eq H).mp hmk⟩
      · intro k₁ _ k₂ _ heq; exact sub_left_inj.mp heq
      · intro h hh
        have hhH : h ∈ H := (Finset.mem_filter.mp hh).2
        refine ⟨h + k₀, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          K.add_mem (hHK hhH) hk₀K⟩, ?_⟩, add_sub_cancel_right h k₀⟩
        exact (Submodule.Quotient.eq H).mpr (by simpa using hhH)
    calc
      ((Finset.univ.filter (· ∈ H)).card : ℝ) * ‖fiberFourier A H v (H.mkQ k₀)‖ ^ 2 =
          (((Finset.univ.filter (· ∈ K)).filter (fun k => H.mkQ k = H.mkQ k₀)).card : ℝ) *
            ‖fiberFourier A H v (H.mkQ k₀)‖ ^ 2 := by rw [hfiber_card]
      _ = ∑ _k ∈ (Finset.univ.filter (· ∈ K)).filter (fun k => H.mkQ k = H.mkQ k₀),
            ‖fiberFourier A H v (H.mkQ k₀)‖ ^ 2 := by simp [nsmul_eq_mul]
      _ = ∑ k ∈ (Finset.univ.filter (· ∈ K)).filter (fun k => H.mkQ k = H.mkQ k₀),
            ‖fiberFourier A H v (H.mkQ k)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [(Finset.mem_filter.mp hk).2]
  have hfiber_K_sum : ∀ v ∈ Finset.univ.filter (· ∈ V),
      ∑ k ∈ Finset.univ.filter (· ∈ K),
          ‖((Finset.univ.filter (· ∈ H)).card : ℂ) / ((3 : ℂ) ^ N) *
            ∑ a ∈ fiberSet A H v, charF3 (dotF3 (a - v) k)‖ ^ 2 =
        ((Finset.univ.filter (· ∈ H)).card : ℝ) ^ 2 *
          ((Finset.univ.filter (· ∈ K)).card : ℝ) * ((3 : ℝ) ^ (2 * N))⁻¹ *
          (((fiberSet A H v ×ˢ fiberSet A H v).filter
            (fun p => p.1 - p.2 ∈ annihilatorF3 K)).card : ℝ) := by
    intro v _
    have hnorm : ∀ k : Fin N → ZMod 3,
        ‖((Finset.univ.filter (· ∈ H)).card : ℂ) / ((3 : ℂ) ^ N) *
            ∑ a ∈ fiberSet A H v, charF3 (dotF3 (a - v) k)‖ ^ 2 =
          ((Finset.univ.filter (· ∈ H)).card : ℝ) ^ 2 *
            ‖fourierSet (fiberSet A H v) k‖ ^ 2 := by
      intro k
      have hshift : ‖∑ a ∈ fiberSet A H v, charF3 (dotF3 (a - v) k)‖ =
          ‖∑ a ∈ fiberSet A H v, charF3 (dotF3 a k)‖ := by
        have heq : ∑ a ∈ fiberSet A H v, charF3 (dotF3 (a - v) k) =
            charF3 (-dotF3 v k) * ∑ a ∈ fiberSet A H v, charF3 (dotF3 a k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← charF3_add, dotF3_sub_left, sub_eq_add_neg, add_comm]
        rw [heq, norm_mul]
        have hunit : ‖charF3 (-dotF3 v k)‖ = 1 := by
          have h1 : charF3 (-dotF3 v k) * starRingEnd ℂ (charF3 (-dotF3 v k)) = 1 := by
            rw [← charF3_neg, ← charF3_add, add_neg_cancel, charF3_zero]
          rw [Complex.mul_conj'] at h1
          have hsq : ‖charF3 (-dotF3 v k)‖ ^ 2 = 1 := by
            exact Complex.ofReal_injective (by simpa using h1)
          nlinarith [norm_nonneg (charF3 (-dotF3 v k))]
        rw [hunit, one_mul]
      simp only [fourierSet, norm_mul, norm_div, norm_inv, Complex.norm_natCast,
        norm_pow, Complex.norm_ofNat, hshift, div_eq_mul_inv]
      ring
    simp_rw [hnorm]
    rw [← Finset.mul_sum, sum_fourier_subspace_sq (fiberSet A H v) K]
    ring
  have hK_pairs_eq :
      (A ×ˢ A).filter (fun p => p.1 - p.2 ∈ annihilatorF3 K) =
        (Finset.univ.filter (· ∈ V)).biUnion (fun v =>
          (fiberSet A H v ×ˢ fiberSet A H v).filter (fun p => p.1 - p.2 ∈ annihilatorF3 K)) := by
    have hann_mono : annihilatorF3 K ≤ annihilatorF3 H := fun x hx h hh => hx h (hHK hh)
    obtain ⟨hpair_eq, _, _, _⟩ := fiber_disjoint_union A H V hcomplV
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨ha, hb⟩, habK⟩
      have habH : a - b ∈ annihilatorF3 H := hann_mono habK
      have hmem : (a, b) ∈ (A ×ˢ A).filter (fun p => p.1 - p.2 ∈ annihilatorF3 H) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, habH⟩
      rw [hpair_eq, Finset.mem_biUnion] at hmem
      obtain ⟨v, hv, habv⟩ := hmem
      have hvV : v ∈ V := (Finset.mem_filter.mp hv).2
      exact ⟨v, hvV, Finset.mem_product.mp habv, habK⟩
    · rintro ⟨v, _, ⟨ha, hb⟩, habK⟩
      exact ⟨⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hb).1⟩, habK⟩
  have hK_pairs_disj : Set.PairwiseDisjoint (Finset.univ.filter (· ∈ V) : Set (Fin N → ZMod 3))
      (fun v => (fiberSet A H v ×ˢ fiberSet A H v).filter (fun p => p.1 - p.2 ∈ annihilatorF3 K)) := by
    obtain ⟨_, hpair_disj, _, _⟩ := fiber_disjoint_union A H V hcomplV
    intro v₁ hv₁ v₂ hv₂ hne
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hpair_disj hv₁ hv₂ hne)
  set hH : ℝ := ((Finset.univ.filter (· ∈ H)).card : ℝ)
  have hHne : hH ≠ 0 := ne_of_gt hH_pos
  have htot_eq :
      ∑ k ∈ Finset.univ.filter (· ∈ K), ‖fourierSet A k‖ ^ 2 =
        hH⁻¹ *
          ∑ v ∈ Finset.univ.filter (· ∈ V),
            ∑ q ∈ Finset.univ.filter (fun q : (Fin N → ZMod 3) ⧸ H => q ∈ K.map H.mkQ),
              ‖fiberFourier A H v q‖ ^ 2 := by
    have hsum_v :
        hH *
          ∑ v ∈ Finset.univ.filter (· ∈ V),
            ∑ q ∈ Finset.univ.filter (fun q : (Fin N → ZMod 3) ⧸ H => q ∈ K.map H.mkQ),
              ‖fiberFourier A H v q‖ ^ 2 =
          hH ^ 2 *
            (∑ k ∈ Finset.univ.filter (· ∈ K), ‖fourierSet A k‖ ^ 2) := by
      rw [Finset.mul_sum]
      calc
        ∑ v ∈ Finset.univ.filter (· ∈ V),
            hH *
              ∑ q ∈ Finset.univ.filter (fun q : (Fin N → ZMod 3) ⧸ H => q ∈ K.map H.mkQ),
                ‖fiberFourier A H v q‖ ^ 2
          = ∑ v ∈ Finset.univ.filter (· ∈ V),
              hH ^ 2 *
                ((Finset.univ.filter (· ∈ K)).card : ℝ) * ((3 : ℝ) ^ (2 * N))⁻¹ *
                (((fiberSet A H v ×ˢ fiberSet A H v).filter
                  (fun p => p.1 - p.2 ∈ annihilatorF3 K)).card : ℝ) := by
            refine Finset.sum_congr rfl fun v hv => ?_
            rw [hquot_sum v hv, hfiber_K_sum v hv]
        _ = hH ^ 2 *
              (((Finset.univ.filter (· ∈ K)).card : ℝ) * ((3 : ℝ) ^ (2 * N))⁻¹ *
                (((A ×ˢ A).filter (fun p => p.1 - p.2 ∈ annihilatorF3 K)).card : ℝ)) := by
            rw [← Finset.mul_sum, hK_pairs_eq, Finset.card_biUnion hK_pairs_disj, Nat.cast_sum]
            ring
        _ = hH ^ 2 *
              (∑ k ∈ Finset.univ.filter (· ∈ K), ‖fourierSet A k‖ ^ 2) := by
            rw [sum_fourier_subspace_sq A K]
    have hmul : hH ^ 2 * (∑ k ∈ Finset.univ.filter (· ∈ K), ‖fourierSet A k‖ ^ 2) =
        hH ^ 2 * (hH⁻¹ * ∑ v ∈ Finset.univ.filter (· ∈ V),
          ∑ q ∈ Finset.univ.filter (fun q : (Fin N → ZMod 3) ⧸ H => q ∈ K.map H.mkQ),
            ‖fiberFourier A H v q‖ ^ 2) := by
      rw [← hsum_v]; field_simp [hHne]
    exact mul_left_cancel₀ (pow_ne_zero 2 hHne) hmul
  have hzero_term :
      hH⁻¹ *
        ∑ v ∈ Finset.univ.filter (· ∈ V), ‖fiberFourier A H v 0‖ ^ 2 =
      ∑ h ∈ Finset.univ.filter (· ∈ H), ‖fourierSet A h‖ ^ 2 := by
    have hfib0 : ∀ v : Fin N → ZMod 3,
        ‖fiberFourier A H v 0‖ ^ 2 =
          hH ^ 2 * ((3 : ℝ) ^ (2 * N))⁻¹ *
            ((fiberSet A H v).card : ℝ) ^ 2 := by
      intro v
      have h0 : fiberFourier A H v 0 =
          ((Finset.univ.filter (· ∈ H)).card : ℂ) / ((3 : ℂ) ^ N) * ((fiberSet A H v).card : ℂ) := by
        change ((Finset.univ.filter (· ∈ H)).card : ℂ) / ((3 : ℂ) ^ N) *
          ∑ _a ∈ fiberSet A H v, charF3 (dotF3 (_ - v) 0) = _
        simp only [dotF3_zero_right, charF3_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h0, norm_mul, norm_div, Complex.norm_natCast, norm_pow, Complex.norm_ofNat,
        Complex.norm_natCast, mul_pow, div_pow, ← pow_mul, mul_comm N 2, div_eq_mul_inv]
    simp_rw [hfib0]
    rw [← Finset.mul_sum, (prove_claim_10 N A H V hdimV hsupV).1]
    set S := ∑ v ∈ Finset.univ.filter (· ∈ V), ((fiberSet A H v).card : ℝ) ^ 2
    calc
      hH⁻¹ * (hH ^ 2 * ((3 : ℝ) ^ (2 * N))⁻¹ * S) =
          (hH⁻¹ * hH) * (hH * ((3 : ℝ) ^ (2 * N))⁻¹ * S) := by ring
      _ = hH * ((3 : ℝ) ^ (2 * N))⁻¹ * S := by rw [inv_mul_cancel₀ hHne, one_mul]
  have hsplit_Q : ∀ v : Fin N → ZMod 3,
      ∑ q ∈ Finset.univ.filter (fun q : (Fin N → ZMod 3) ⧸ H => q ∈ K.map H.mkQ),
          ‖fiberFourier A H v q‖ ^ 2 =
        ‖fiberFourier A H v 0‖ ^ 2 +
          ∑ q ∈ Finset.univ.filter (fun q : (Fin N → ZMod 3) ⧸ H => q ∈ K.map H.mkQ ∧ q ≠ 0),
            ‖fiberFourier A H v q‖ ^ 2 := by
    intro v
    have h0Q : (0 : (Fin N → ZMod 3) ⧸ H) ∈
        Finset.univ.filter (fun q : (Fin N → ZMod 3) ⧸ H => q ∈ K.map H.mkQ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (K.map H.mkQ).zero_mem⟩
    rw [← Finset.add_sum_erase _ _ h0Q]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q; simp [and_comm]
  have hsplit_K : ∑ k ∈ Finset.univ.filter (· ∈ K), ‖fourierSet A k‖ ^ 2 =
      ‖fourierSet A 0‖ ^ 2 +
        ∑ k ∈ Finset.univ.filter (fun k => k ∈ K ∧ k ≠ 0), ‖fourierSet A k‖ ^ 2 := by
    have h0K : (0 : Fin N → ZMod 3) ∈ Finset.univ.filter (· ∈ K) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, K.zero_mem⟩
    rw [← Finset.add_sum_erase _ _ h0K]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k; simp [and_comm]
  have hsplit_H : ∑ h ∈ Finset.univ.filter (· ∈ H), ‖fourierSet A h‖ ^ 2 =
      ‖fourierSet A 0‖ ^ 2 +
        ∑ h ∈ Finset.univ.filter (fun h => h ∈ H ∧ h ≠ 0), ‖fourierSet A h‖ ^ 2 := by
    have h0H : (0 : Fin N → ZMod 3) ∈ Finset.univ.filter (· ∈ H) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.zero_mem⟩
    rw [← Finset.add_sum_erase _ _ h0H]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext h; simp [and_comm]
  simp_rw [hsplit_Q, Finset.sum_add_distrib, mul_add] at htot_eq
  rw [hzero_term, hsplit_K, hsplit_H] at htot_eq
  linarith


/-! Additional definitions for the remaining numbered conclusions of Bateman and Katz (1101.5851v2) -/

def diffSet {N : ℕ} (B C : Finset (Fin N → ZMod 3)) : Finset (Fin N → ZMod 3) :=
  (B ×ˢ C).image (fun p => p.1 - p.2)

def sumSet {N : ℕ} (X K : Finset (Fin N → ZMod 3)) : Finset (Fin N → ZMod 3) :=
  (X ×ˢ K).image (fun p => p.1 + p.2)

def translateSet {N : ℕ} (x : Fin N → ZMod 3) (K : Finset (Fin N → ZMod 3)) :
    Finset (Fin N → ZMod 3) :=
  K.image (fun k => x + k)

def crossQuadruples {N : ℕ} (B C : Finset (Fin N → ZMod 3)) : ℕ :=
  (((B ×ˢ C) ×ˢ (B ×ˢ C)).filter (fun p => p.1.1 + p.1.2 = p.2.1 + p.2.2)).card

def crossDiffQuadruples {N : ℕ} (K D : Finset (Fin N → ZMod 3)) : ℕ :=
  (((K ×ˢ D) ×ˢ (K ×ˢ D)).filter (fun p => p.1.1 - p.1.2 = p.2.1 - p.2.2)).card

def IsSymmetricF3 {N : ℕ} (S : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ x ∈ S, -x ∈ S

noncomputable def spectrumSet {N : ℕ} (A : Finset (Fin N → ZMod 3)) (cΔ : ℝ) :
    Finset (Fin N → ZMod 3) :=
  let ρ : ℝ := (A.card : ℝ) / (3 : ℝ) ^ N
  Finset.univ.filter (fun x => x ≠ 0 ∧ cΔ * ρ ^ 2 ≤ ‖fourierSet A x‖)

def signedQuadsWith {N : ℕ} (Δ : Finset (Fin N → ZMod 3)) (a : Fin N → ZMod 3) : ℕ :=
  (((Finset.univ.filter (fun s : Fin 4 → ZMod 3 => ∀ i, s i = 1 ∨ s i = -1)) ×ˢ
    ((Δ ×ˢ Δ) ×ˢ Δ)).filter (fun p =>
      p.1 0 • a + p.1 1 • p.2.1.1 = p.1 2 • p.2.1.2 + p.1 3 • p.2.2)).card

structure RobustParams where
  c₁ : ℝ
  C₁ : ℝ
  c₂ : ℝ
  C₃ : ℝ
  C₄ : ℝ
  hc₁ : 0 < c₁
  hC₁ : 0 < C₁
  hc₂ : 0 < c₂
  hC₃ : 0 < C₃
  hC₄ : 0 < C₄

def IsRobustNonSmoothing {N : ℕ} (p : RobustParams) (δ : ℝ)
    (Δ : Finset (Fin N → ZMod 3)) : Prop :=
  IsSymmetricF3 Δ ∧
  p.c₁ * (N : ℝ) ^ 3 ≤ (Δ.card : ℝ) ∧
  (Δ.card : ℝ) ≤ p.C₁ * (N : ℝ) ^ (3 + δ) ∧
  (∀ Δ' : Finset (Fin N → ZMod 3),
    Δ' ⊆ Δ → IsSymmetricF3 Δ' → (3 : ℝ) / 5 * (Δ.card : ℝ) ≤ (Δ'.card : ℝ) →
    p.c₂ * (N : ℝ) ^ (7 - δ) ≤ (additiveEnergy 2 Δ' : ℝ)) ∧
  (additiveEnergy 4 Δ : ℝ) ≤ p.C₃ * (N : ℝ) ^ (15 + δ) ∧
  (∀ a ∈ Δ, (signedQuadsWith Δ a : ℝ) ≤ p.C₄ * (N : ℝ) ^ (4 + δ))

def repCountG {N : ℕ} (G : Finset ((Fin N → ZMod 3) × (Fin N → ZMod 3)))
    (d : Fin N → ZMod 3) : ℕ :=
  (G.filter (fun p => p.1 - p.2 = d)).card

def diffReps {N : ℕ} (Δ : Finset (Fin N → ZMod 3)) (d : Fin N → ZMod 3) : ℕ :=
  ((Δ ×ˢ Δ).filter (fun p => p.1 - p.2 = d)).card

def firstDegG {N : ℕ} (G : Finset ((Fin N → ZMod 3) × (Fin N → ZMod 3)))
    (a : Fin N → ZMod 3) : ℕ :=
  (G.filter (fun p => p.1 = a)).card

def sliceG {N : ℕ} (Δ : Finset (Fin N → ZMod 3))
    (G : Finset ((Fin N → ZMod 3) × (Fin N → ZMod 3)))
    (x : Fin N → ZMod 3) : Finset (Fin N → ZMod 3) :=
  Δ.filter (fun a => ∃ b ∈ Δ, (a, b) ∈ G ∧ a - b = x)

structure AddStructParams where
  C_Δ : ℝ
  c_rep : ℝ
  C_rep : ℝ
  c_G : ℝ
  C_G : ℝ
  c_p : ℝ
  c_d : ℝ
  C_8 : ℝ
  hC_Δ : 0 < C_Δ
  hc_rep : 0 < c_rep
  hC_rep : 0 < C_rep
  hc_G : 0 < c_G
  hC_G : 0 < C_G
  hc_p : 0 < c_p
  hc_d : 0 < c_d
  hC_8 : 0 < C_8

def IsAdditiveStructure {N : ℕ} (p : AddStructParams) (α η : ℝ)
    (Δ : Finset (Fin N → ZMod 3))
    (G : Finset ((Fin N → ZMod 3) × (Fin N → ZMod 3)))
    (D : Finset (Fin N → ZMod 3)) : Prop :=
  (Δ.card : ℝ) ≤ p.C_Δ * (N : ℝ) ^ (3 + η) ∧
  G ⊆ Δ ×ˢ Δ ∧
  (∀ x ∈ G, x.1 - x.2 ∈ D) ∧
  (∀ d ∈ D,
    p.c_rep * (N : ℝ) ^ (1 + α) ≤ (repCountG G d : ℝ) ∧
    (repCountG G d : ℝ) ≤ p.C_rep * (N : ℝ) ^ (1 + α)) ∧
  p.c_G * (N : ℝ) ^ (6 - α - η) ≤ (G.card : ℝ) ∧
  (G.card : ℝ) ≤ p.C_G * (N : ℝ) ^ (6 - α - η) ∧
  p.c_p * (N : ℝ) ^ (3 - η) ≤
    ((Δ.filter (fun a => p.c_d * (N : ℝ) ^ (3 - α - η) ≤ (firstDegG G a : ℝ))).card : ℝ) ∧
  (additiveEnergy 4 Δ : ℝ) ≤ p.C_8 * (N : ℝ) ^ (15 + η)

def HasComity {N : ℕ} (c_pair c_int : ℝ) (α η μ : ℝ)
    (Δ : Finset (Fin N → ZMod 3))
    (G : Finset ((Fin N → ZMod 3) × (Fin N → ZMod 3)))
    (D : Finset (Fin N → ZMod 3)) : Prop :=
  ∃ (β : ℝ), 1 + α - μ < β ∧
    c_pair * (N : ℝ) ^ (9 - 2 * α - β - 4 * η) ≤
      (((D ×ˢ D).filter (fun q =>
        c_int * (N : ℝ) ^ β ≤ ((sliceG Δ G q.1 ∩ sliceG Δ G q.2).card : ℝ) ∧
        ((sliceG Δ G q.1 ∩ sliceG Δ G q.2).card : ℝ) < 2 * c_int * (N : ℝ) ^ β)).card : ℝ)

structure StylizedParams where
  c_Δ : ℝ
  C_Δ : ℝ
  c_G : ℝ
  C_G : ℝ
  c_rep : ℝ
  C_rep : ℝ
  C_rep_exp : ℝ
  c_pair : ℝ
  C_pair_exp : ℝ
  c_int : ℝ
  C_int_exp : ℝ
  hc_Δ : 0 < c_Δ
  hC_Δ : 0 < C_Δ
  hc_G : 0 < c_G
  hC_G : 0 < C_G
  hc_rep : 0 < c_rep
  hC_rep : 0 < C_rep
  hC_rep_exp : 0 < C_rep_exp
  hc_pair : 0 < c_pair
  hC_pair_exp : 0 < C_pair_exp
  hc_int : 0 < c_int
  hC_int_exp : 0 < C_int_exp

def IsStylizedStructure {N : ℕ} (p : StylizedParams) (ρ τ μ : ℝ)
    (Δ' : Finset (Fin N → ZMod 3))
    (G : Finset ((Fin N → ZMod 3) × (Fin N → ZMod 3)))
    (D : Finset (Fin N → ZMod 3)) : Prop :=
  p.c_Δ * (N : ℝ) ^ ρ ≤ (Δ'.card : ℝ) ∧
  (Δ'.card : ℝ) ≤ p.C_Δ * (N : ℝ) ^ ρ ∧
  G ⊆ Δ' ×ˢ Δ' ∧
  p.c_G * (N : ℝ) ^ (2 * ρ - p.C_G * μ) < (G.card : ℝ) ∧
  D = G.image (fun q => q.1 - q.2) ∧
  (∀ d ∈ D,
    p.c_rep * (N : ℝ) ^ τ ≤ (repCountG G d : ℝ) ∧
    (repCountG G d : ℝ) ≤ p.C_rep * (N : ℝ) ^ (τ + p.C_rep_exp * μ)) ∧
  p.c_pair * (N : ℝ) ^ (3 * ρ - τ - p.C_pair_exp * μ) ≤
    (((D ×ˢ D).filter (fun q =>
      p.c_int * (N : ℝ) ^ (τ - p.C_int_exp * μ) ≤
        ((sliceG Δ' G q.1 ∩ sliceG Δ' G q.2).card : ℝ))).card : ℝ)

/-! Claims 12 through 27 covering the remaining 16 numbered statements -/

/-- Lemma 2.4: Asymmetric Balog-Szemeredi-Gowers lemma. -/
def claim_12 : Prop :=
  ∀ (C_L : ℝ), 0 < C_L →
    ∃ (f : ℝ → ℝ) (c₁ c₂ c₃ c₄ C₁ C₂ C₃ C₄ : ℝ),
      (∀ t, 0 ≤ t → 0 ≤ f t) ∧
      Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
      0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < C₄ ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (η : ℝ), 0 < η →
        ∀ (B C : Finset (Fin N → ZMod 3)),
          B.Nonempty → C.Nonempty →
          (N : ℝ) ^ (-η) * (B.card : ℝ) * (C.card : ℝ) ^ 2 ≤ (crossQuadruples B C : ℝ) →
          (B.card : ℝ) / (C.card : ℝ) ≤ C_L * (N : ℝ) ^ 10 →
          let μ : ℝ := f η
          ∃ (K X : Finset (Fin N → ZMod 3)) (x : Fin N → ZMod 3),
            ((diffSet K K).card : ℝ) ≤ c₁ * (N : ℝ) ^ (C₁ * μ) * (K.card : ℝ) ∧
            (X.card : ℝ) ≤ c₂ * (N : ℝ) ^ (C₂ * μ) * ((B.card : ℝ) / (C.card : ℝ)) ∧
            c₃ * (N : ℝ) ^ (-(C₃ * μ)) * (B.card : ℝ) ≤ ((B ∩ sumSet X K).card : ℝ) ∧
            c₄ * (N : ℝ) ^ (-(C₄ * μ)) * (C.card : ℝ) ≤ ((C ∩ translateSet x K).card : ℝ) ∧
            c₄ * (N : ℝ) ^ (-(C₄ * μ)) * (C.card : ℝ) ≤ (K.card : ℝ)

/-- Theorem 2.5 (as printed): A mu additively closed set is contained in a subspace of dim N^{O(mu)}. -/
def claim_13 : Prop :=
  ∀ (c₁ C₁ : ℝ), 0 < c₁ → 0 < C₁ →
    ∃ (c₂ C₂ : ℝ), 0 < c₂ ∧ 0 < C₂ ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (μ : ℝ), 0 < μ → μ ≤ 1 →
        ∀ (B : Finset (Fin N → ZMod 3)),
          ((diffSet B B).card : ℝ) ≤ c₁ * (N : ℝ) ^ (C₁ * μ) * (B.card : ℝ) →
          ∃ (H : Submodule (ZMod 3) (Fin N → ZMod 3)),
            (∀ b ∈ B, b ∈ H) ∧
            (Module.finrank (ZMod 3) H : ℝ) ≤ c₂ * (N : ℝ) ^ (C₂ * μ)

/-- Proposition 3.2: L^3 lower bound and spectrum cardinality bounds for large cap sets. -/
def claim_14 : Prop :=
  ∀ (ε c₀ : ℝ), 0 < ε → 0 < c₀ →
    ∃ (cΔ c₁ c₂ c₃ C₃ : ℝ), 0 < cΔ ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < C₃ ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (A : Finset (Fin N → ZMod 3)),
        IsCapSet A → NoStrongIncrements A →
        c₀ / (N : ℝ) ^ (1 + ε) ≤ (A.card : ℝ) / (3 : ℝ) ^ N →
        let ρ : ℝ := (A.card : ℝ) / (3 : ℝ) ^ N
        let Δ : Finset (Fin N → ZMod 3) := spectrumSet A cΔ
        c₁ * ρ ^ 3 ≤ ∑ x ∈ Finset.univ.filter (· ≠ 0), ‖fourierSet A x‖ ^ 3 ∧
        c₂ * ρ ^ 3 ≤ ∑ x ∈ Δ, ‖fourierSet A x‖ ^ 3 ∧
        c₃ * (N : ℝ) ^ 3 ≤ (Δ.card : ℝ) ∧
        (Δ.card : ℝ) ≤ C₃ * (N : ℝ) ^ (3 + 3 * ε)

/-- Proposition 3.3 (as printed): Spectrum sparsity and local L^2 estimate without strong increments. -/
def claim_15 : Prop :=
  ∀ (ε c₀ cΔ : ℝ), 0 < ε → 0 < c₀ → 0 < cΔ →
    ∃ (C₁ C₂ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (A : Finset (Fin N → ZMod 3)),
        NoStrongIncrements A →
        c₀ / (N : ℝ) ^ (1 + ε) ≤ (A.card : ℝ) / (3 : ℝ) ^ N →
        let ρ : ℝ := (A.card : ℝ) / (3 : ℝ) ^ N
        let Δ : Finset (Fin N → ZMod 3) := spectrumSet A cΔ
        ∀ (W : Submodule (ZMod 3) (Fin N → ZMod 3)),
          let d : ℕ := Module.finrank (ZMod 3) W
          2 * d ≤ N →
          ((Δ ∩ Finset.univ.filter (· ∈ W)).card : ℝ) ≤
            C₁ * (d : ℝ) * (N : ℝ) ^ (1 + 2 * ε) ∧
          (∑ w ∈ Finset.univ.filter (fun w => w ∈ W ∧ w ≠ 0), ‖fourierSet A w‖ ^ 2) ≤
            C₂ * ρ ^ 2 * ((d : ℝ) / (N : ℝ))

/-- Proposition 4.1: Additive energy lower bound on major symmetric subsets of the spectrum. -/
def claim_16 : Prop :=
  ∀ (ε c₀ cΔ : ℝ), 0 < ε → 0 < c₀ → 0 < cΔ →
    ∃ (c : ℝ), 0 < c ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (A : Finset (Fin N → ZMod 3)),
        IsCapSet A → NoStrongIncrements A →
        c₀ / (N : ℝ) ^ (1 + ε) ≤ (A.card : ℝ) / (3 : ℝ) ^ N →
        let Δ : Finset (Fin N → ZMod 3) := spectrumSet A cΔ
        ∀ (Δ' : Finset (Fin N → ZMod 3)),
          Δ' ⊆ Δ → IsSymmetricF3 Δ' →
          (Δ.card : ℝ) / 2 ≤ (Δ'.card : ℝ) →
          c * ((Δ.card : ℝ) ^ 4 / (N : ℝ) ^ (5 + 5 * ε)) ≤ (additiveEnergy 2 Δ' : ℝ)

/-- Lemma 5.3: The spectrum of a large cap set without strong increments is not additively smoothing. -/
def claim_17 : Prop :=
  ∀ (ε c₀ cΔ : ℝ), 0 < ε → 0 < c₀ → 0 < cΔ →
    ∀ (σ : ℝ), 30 * ε < σ →
      ∃ (C : ℝ), 0 < C ∧
        ∀ (N : ℕ), 1 ≤ N → ∀ (A : Finset (Fin N → ZMod 3)),
          IsCapSet A → NoStrongIncrements A →
          c₀ / (N : ℝ) ^ (1 + ε) ≤ (A.card : ℝ) / (3 : ℝ) ^ N →
          (additiveEnergy 4 (spectrumSet A cΔ) : ℝ) ≤ C * (N : ℝ) ^ (15 + σ)

/-- Lemma 5.5: Random selection of size d from the spectrum has nullity >= k with prob <= C 2^{-k}. -/
def claim_18 : Prop :=
  ∀ (ε c₀ cΔ c_d : ℝ), 0 < ε → 0 < c₀ → 0 < cΔ → 0 < c_d →
    ∃ (C : ℝ), 0 < C ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (A : Finset (Fin N → ZMod 3)),
        IsCapSet A → NoStrongIncrements A →
        c₀ / (N : ℝ) ^ (1 + ε) ≤ (A.card : ℝ) / (3 : ℝ) ^ N →
        let Δ : Finset (Fin N → ZMod 3) := spectrumSet A cΔ
        ∀ (d k : ℕ), 1 ≤ d → (d : ℝ) ≤ c_d * (N : ℝ) ^ (1 - ε) → d ≤ Δ.card →
          (((Δ.powersetCard d).filter (fun S : Finset (Fin N → ZMod 3) =>
            Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (S : Set (Fin N → ZMod 3))) + k ≤ d)).card : ℝ) /
            ((Δ.powersetCard d).card : ℝ) ≤ C * (2 : ℝ) ^ (-(k : ℤ))

/-- Proposition 6.1: The spectrum contains a robust additively non-smoothing subset of strength O(eps). -/
def claim_19 : Prop :=
  ∃ (C_str : ℝ), 0 < C_str ∧
    ∀ (ε c₀ : ℝ), 0 < ε → 0 < c₀ →
      ∃ (cΔ : ℝ) (p : RobustParams), 0 < cΔ ∧
        ∀ (N : ℕ), 1 ≤ N → ∀ (A : Finset (Fin N → ZMod 3)),
          IsCapSet A → NoStrongIncrements A →
          c₀ / (N : ℝ) ^ (1 + ε) ≤ (A.card : ℝ) / (3 : ℝ) ^ N →
          ∃ (Δ' : Finset (Fin N → ZMod 3)),
            Δ' ⊆ spectrumSet A cΔ ∧
            IsRobustNonSmoothing p (C_str * ε) Δ'

/-- Proposition 6.3: A robust additively non-smoothing set admits an additive structure. -/
def claim_20 : Prop :=
  ∀ (p : RobustParams),
    ∃ (C_amb : ℝ), 0 < C_amb ∧
      ∀ (δ : ℝ), 0 < δ →
        ∃ (q : AddStructParams),
          ∀ (N : ℕ), 1 ≤ N → ∀ (Δ : Finset (Fin N → ZMod 3)),
            IsRobustNonSmoothing p δ Δ →
            ∃ (G : Finset ((Fin N → ZMod 3) × (Fin N → ZMod 3)))
              (D : Finset (Fin N → ZMod 3)) (α : ℝ),
              0 ≤ α ∧ IsAdditiveStructure q α (C_amb * δ) Δ G D

/-- Lemma 6.5: Iteration lemma yielding either comity mu or lower height with ambiguity O(eta). -/
def claim_21 : Prop :=
  ∀ (p : AddStructParams),
    ∃ (C_amb : ℝ), 0 < C_amb ∧
      ∀ (η μ : ℝ), 0 < η → 0 < μ →
        ∃ (q : AddStructParams) (c_pair c_int : ℝ), 0 < c_pair ∧ 0 < c_int ∧
          ∀ (N : ℕ), 1 ≤ N → ∀ (α : ℝ), 0 ≤ α →
            ∀ (Δ : Finset (Fin N → ZMod 3))
              (G : Finset ((Fin N → ZMod 3) × (Fin N → ZMod 3)))
              (D : Finset (Fin N → ZMod 3)),
              IsAdditiveStructure p α η Δ G D →
              HasComity c_pair c_int α η μ Δ G D ∨
              ∃ (G' : Finset ((Fin N → ZMod 3) × (Fin N → ZMod 3)))
                (D' : Finset (Fin N → ZMod 3)) (β : ℝ),
                β - 1 < α - μ ∧ IsAdditiveStructure q (β - 1) (C_amb * η) Δ G' D'

/-- Corollary 6.6 (as printed): Reusing the same (Δ, G, D) at height <= alpha with ambiguity and comity mu <= C / log(1/eta). -/
def claim_22 : Prop :=
  ∀ (p : AddStructParams),
    ∃ (C_μ : ℝ), 0 < C_μ ∧
      ∀ (η : ℝ), 0 < η → η < 1 →
        ∃ (μ : ℝ) (q : AddStructParams) (c_pair c_int : ℝ),
          0 < μ ∧ μ ≤ C_μ / Real.log (1 / η) ∧ 0 < c_pair ∧ 0 < c_int ∧
          ∀ (N : ℕ), 1 ≤ N → ∀ (α : ℝ), 0 ≤ α →
            ∀ (Δ : Finset (Fin N → ZMod 3))
              (G : Finset ((Fin N → ZMod 3) × (Fin N → ZMod 3)))
              (D : Finset (Fin N → ZMod 3)),
              IsAdditiveStructure p α η Δ G D →
              ∃ (α' : ℝ),
                α' ≤ α ∧
                IsAdditiveStructure q α' μ Δ G D ∧
                HasComity c_pair c_int α' μ μ Δ G D

/-- Lemma 6.7: Extracting a dense block B subset Delta and H subset B x B from comity mu. -/
def claim_23 : Prop :=
  ∀ (p : AddStructParams) (c_pair c_int : ℝ), 0 < c_pair → 0 < c_int →
    ∃ (C₁ C₂ C₃ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ (μ : ℝ), 0 < μ →
        ∃ (c₁ c₂ c₃ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
          ∀ (N : ℕ), 1 ≤ N → ∀ (α : ℝ), 0 ≤ α →
            ∀ (Δ : Finset (Fin N → ZMod 3))
              (G : Finset ((Fin N → ZMod 3) × (Fin N → ZMod 3)))
              (D : Finset (Fin N → ZMod 3)),
              IsAdditiveStructure p α μ Δ G D →
              HasComity c_pair c_int α μ μ Δ G D →
              ∃ (B : Finset (Fin N → ZMod 3))
                (H : Finset ((Fin N → ZMod 3) × (Fin N → ZMod 3))),
                B ⊆ Δ ∧
                c₁ * (N : ℝ) ^ (3 - α - C₁ * μ) ≤ (B.card : ℝ) ∧
                H ⊆ B ×ˢ B ∧
                c₂ * (N : ℝ) ^ (-(C₂ * μ)) * (B.card : ℝ) ^ 2 ≤ (H.card : ℝ) ∧
                ∀ q ∈ H, c₃ * (N : ℝ) ^ (1 + α - C₃ * μ) ≤ (diffReps Δ (q.1 - q.2) : ℝ)

/-- Lemma 6.8: Decomposing G into pairwise disjoint blocks B_1, ..., B_K in Delta. -/
def claim_24 : Prop :=
  ∀ (p : RobustParams),
    ∃ (c_μ C_μ C₁ C₂ : ℝ), 0 < c_μ ∧ 0 < C_μ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (δ : ℝ), 0 < δ → δ < 1 →
        ∃ (μ : ℝ) (q : AddStructParams) (C_B c_K : ℝ),
          c_μ / Real.log (1 / δ) ≤ μ ∧ μ ≤ C_μ / Real.log (1 / δ) ∧
          0 < C_B ∧ 0 < c_K ∧
          ∀ (N : ℕ), 1 ≤ N → ∀ (Δ : Finset (Fin N → ZMod 3)),
            IsRobustNonSmoothing p δ Δ →
            ∃ (α : ℝ) (G : Finset ((Fin N → ZMod 3) × (Fin N → ZMod 3)))
              (D : Finset (Fin N → ZMod 3)) (K : ℕ)
              (B : Fin K → Finset (Fin N → ZMod 3)),
              0 ≤ α ∧ α ≤ 1 ∧
              IsAdditiveStructure q α μ Δ G D ∧
              (∀ j, B j ⊆ Δ) ∧
              (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
              (∀ j, ((B j).card : ℝ) ≤ C_B * (N : ℝ) ^ (3 - α + C₁ * μ)) ∧
              (∀ g ∈ G, ∃ j, g.1 ∈ B j ∧ g.2 ∈ B j) ∧
              c_K * (N : ℝ) ^ (α - C₂ * μ) ≤ (K : ℝ)

/-- Lemma 6.9: Finding an f(mu)-additively closed set K covering a stylized rho-structure. -/
def claim_25 : Prop :=
  ∀ (p : StylizedParams),
    ∃ (f : ℝ → ℝ) (c_ac C_ac c_K C_X c_cov : ℝ),
      (∀ t, 0 ≤ t → 0 ≤ f t) ∧
      Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      0 < c_ac ∧ 0 < C_ac ∧ 0 < c_K ∧ 0 < C_X ∧ 0 < c_cov ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (ρ τ μ : ℝ), 0 < ρ → 0 ≤ τ → 0 < μ → μ ≤ 1 →
        ∀ (Δ' : Finset (Fin N → ZMod 3))
          (G : Finset ((Fin N → ZMod 3) × (Fin N → ZMod 3)))
          (D : Finset (Fin N → ZMod 3)),
          IsStylizedStructure p ρ τ μ Δ' G D →
          ∃ (K X : Finset (Fin N → ZMod 3)),
            ((diffSet K K).card : ℝ) ≤ c_ac * (N : ℝ) ^ (C_ac * f μ) * (K.card : ℝ) ∧
            c_K * (N : ℝ) ^ (τ - f μ) ≤ (K.card : ℝ) ∧
            (X.card : ℝ) ≤ C_X * (N : ℝ) ^ (f μ) * ((Δ'.card : ℝ) / (K.card : ℝ)) ∧
            c_cov * (N : ℝ) ^ (ρ - f μ) ≤ ((Δ' ∩ sumSet X K).card : ℝ)

/-- Theorem 6.10: Structure theorem for robust additively non-smoothing sets. -/
def claim_26 : Prop :=
  ∀ (p : RobustParams),
    ∃ (f : ℝ → ℝ) (c_μ C_μ C_M C_B1 C_B2 C_γ C_ac1 C_ac2 : ℝ),
      (∀ t, 0 ≤ t → 0 ≤ f t) ∧
      Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      0 < c_μ ∧ 0 < C_μ ∧ 0 < C_M ∧ 0 < C_B1 ∧ 0 < C_B2 ∧
      0 < C_γ ∧ 0 < C_ac1 ∧ 0 < C_ac2 ∧
      ∀ (δ : ℝ), 0 < δ → δ < 1 →
        ∃ (μ : ℝ) (c_ac1 c_K0 C_K0 c_M c_B C_B c_ac2 c_Kj C_Kj c_X C_X c_cov c_D c_rD c_Q c_rK : ℝ),
          c_μ / Real.log (1 / δ) ≤ μ ∧ μ ≤ C_μ / Real.log (1 / δ) ∧
          0 < c_ac1 ∧ 0 < c_K0 ∧ 0 < C_K0 ∧ 0 < c_M ∧ 0 < c_B ∧ 0 < C_B ∧
          0 < c_ac2 ∧ 0 < c_Kj ∧ 0 < C_Kj ∧ 0 < c_X ∧ 0 < C_X ∧ 0 < c_cov ∧
          0 < c_D ∧ 0 < c_rD ∧ 0 < c_Q ∧ 0 < c_rK ∧
          ∀ (N : ℕ), 1 ≤ N → ∀ (Δ : Finset (Fin N → ZMod 3)),
            IsRobustNonSmoothing p δ Δ →
            (∃ (γ : ℝ) (K : Finset (Fin N → ZMod 3)),
              0 ≤ γ ∧ K ⊆ Δ ∧
              ((diffSet K K).card : ℝ) ≤ c_ac1 * (N : ℝ) ^ (C_ac1 * f μ) * (K.card : ℝ) ∧
              c_K0 * (N : ℝ) ^ (1 + γ - f μ) ≤ (K.card : ℝ)) ∧
            ((∀ (K : Finset (Fin N → ZMod 3)), K ⊆ Δ →
              ((diffSet K K).card : ℝ) ≤ c_ac1 * (N : ℝ) ^ (C_ac1 * f μ) * (K.card : ℝ) →
              (K.card : ℝ) ≤ C_K0 * (N : ℝ) ^ (1 + C_γ * f μ)) →
              ∃ (α : ℝ) (M : ℕ)
                (B K_j X_j : Fin M → Finset (Fin N → ZMod 3))
                (D : Finset (Fin N → ZMod 3)),
                0 ≤ α ∧ α ≤ 1 ∧
                c_M * (N : ℝ) ^ (α - C_M * μ) ≤ (M : ℝ) ∧
                (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
                (∀ j, B j ⊆ Δ ∧
                  c_B * (N : ℝ) ^ (3 - α - C_B1 * μ) ≤ ((B j).card : ℝ) ∧
                  ((B j).card : ℝ) ≤ C_B * (N : ℝ) ^ (3 - α + C_B2 * μ) ∧
                  ((diffSet (K_j j) (K_j j)).card : ℝ) ≤
                    c_ac2 * (N : ℝ) ^ (C_ac2 * μ) * ((K_j j).card : ℝ) ∧
                  c_Kj * (N : ℝ) ^ (1 - f μ) ≤ ((K_j j).card : ℝ) ∧
                  ((K_j j).card : ℝ) ≤ C_Kj * (N : ℝ) ^ (1 + f μ) ∧
                  c_X * (N : ℝ) ^ (2 - α - f μ) ≤ ((X_j j).card : ℝ) ∧
                  ((X_j j).card : ℝ) ≤ C_X * (N : ℝ) ^ (2 - α + f μ) ∧
                  c_cov * (N : ℝ) ^ (3 - α - f μ) ≤ ((B j ∩ sumSet (X_j j) (K_j j)).card : ℝ) ∧
                  c_Q * (N : ℝ) ^ (7 - 2 * α - f μ) ≤ (crossDiffQuadruples (K_j j) D : ℝ) ∧
                  (∀ x ∈ K_j j, c_rK * (N : ℝ) ^ (5 - 2 * α - f μ) ≤ (diffReps D x : ℝ))) ∧
                c_D * (N : ℝ) ^ (5 - 2 * α - f μ) ≤ (D.card : ℝ) ∧
                (∀ d ∈ D, c_rD * (N : ℝ) ^ (1 + α - f μ) ≤ (diffReps Δ d : ℝ)))

/-- Theorem 7.1: Structural theorem for the spectrum of a large cap set without strong increments. -/
def claim_8 : Prop :=
  ∃ (f : ℝ → ℝ),
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t) ∧
    Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    ∀ (c₀ : ℝ), 0 < c₀ →
      ∃ (cΔ C_H c_Λ c_H C_W : ℝ),
        0 < cΔ ∧ 0 < C_H ∧ 0 < c_Λ ∧ 0 < c_H ∧ 0 < C_W ∧
        ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
          ∀ (N : ℕ), 1 ≤ N → ∀ (A : Finset (Fin N → ZMod 3)),
            IsCapSet A → NoStrongIncrements A →
            c₀ / (N : ℝ) ^ (1 + ε) ≤ (A.card : ℝ) / (3 : ℝ) ^ N →
            let Δ : Finset (Fin N → ZMod 3) := spectrumSet A cΔ
            ∃ (H : Submodule (ZMod 3) (Fin N → ZMod 3))
              (Λ : Finset (Fin N → ZMod 3))
              (H_fam : (Fin N → ZMod 3) → Finset (Fin N → ZMod 3)),
              (Module.finrank (ZMod 3) H : ℝ) ≤ C_H * (N : ℝ) ^ (f ε) ∧
              c_Λ * (N : ℝ) ^ (2 - f ε) ≤ (Λ.card : ℝ) ∧
              (∀ l ∈ Λ, (∀ h ∈ H_fam l, h ∈ H) ∧
                c_H * (N : ℝ) ^ (1 - f ε) ≤ ((H_fam l).card : ℝ) ∧
                translateSet l (H_fam l) ⊆ Δ) ∧
              (∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ →
                Disjoint (translateSet l₁ (H_fam l₁)) (translateSet l₂ (H_fam l₂))) ∧
              (∀ (W : Submodule (ZMod 3) (Fin N → ZMod 3)),
                ((Λ.filter (· ∈ W)).card : ℝ) ≤
                  C_W * (Module.finrank (ZMod 3) W : ℝ) * (N : ℝ) ^ (f ε))

/-! Section G: Helpers and proofs/refutations for claims 13 through 19 and 27 -/

lemma capSet_density_cube_le {N : ℕ} (A : Finset (Fin N → ZMod 3)) (hA : IsCapSet A) :
    ((A.card : ℝ) / (3 : ℝ) ^ N) ^ 3 ≤ 27 * (343 / 432 : ℝ) ^ N := by
  have hcard : (A.card : ℝ) ≤ 3 * ((2 : ℝ) ^ (2 * N / 3) * (7 / 4 : ℝ) ^ N) := by
    have h1 : (A.card : ℝ) ≤
        3 * ((Finset.univ.filter (fun e : Fin N → Fin 3 => degF3 e ≤ 2 * N / 3)).card : ℝ) := by
      exact_mod_cast ellenberg_gijswijt_card A hA
    linarith [sd_chernoff_bound N]
  have h1 : ((A.card : ℝ) / (3 : ℝ) ^ N) ^ 3 ≤
      (3 * ((2 : ℝ) ^ (2 * N / 3) * (7 / 4 : ℝ) ^ N) / (3 : ℝ) ^ N) ^ 3 := by
    gcongr
  have h2pow : ((2 : ℝ) ^ (2 * N / 3)) ^ 3 ≤ (4 : ℝ) ^ N := by
    rw [← pow_mul]
    calc
      (2 : ℝ) ^ (2 * N / 3 * 3) ≤ (2 : ℝ) ^ (2 * N) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      _ = ((2 : ℝ) ^ 2) ^ N := by rw [pow_mul]
      _ = (4 : ℝ) ^ N := by norm_num
  have hratio : ((7 / 4 : ℝ) ^ N) ^ 3 / ((3 : ℝ) ^ N) ^ 3 = (343 / 1728 : ℝ) ^ N := by
    rw [← pow_mul, ← pow_mul, mul_comm N 3, pow_mul, pow_mul, ← div_pow]
    congr 1; norm_num
  have hsimp : (3 * ((2 : ℝ) ^ (2 * N / 3) * (7 / 4 : ℝ) ^ N) / (3 : ℝ) ^ N) ^ 3 =
      27 * ((2 : ℝ) ^ (2 * N / 3)) ^ 3 * (343 / 1728 : ℝ) ^ N := by
    calc
      (3 * ((2 : ℝ) ^ (2 * N / 3) * (7 / 4 : ℝ) ^ N) / (3 : ℝ) ^ N) ^ 3 =
          27 * ((2 : ℝ) ^ (2 * N / 3)) ^ 3 * (((7 / 4 : ℝ) ^ N) ^ 3 / ((3 : ℝ) ^ N) ^ 3) := by
        rw [div_pow, mul_pow, mul_pow]; ring
      _ = 27 * ((2 : ℝ) ^ (2 * N / 3)) ^ 3 * (343 / 1728 : ℝ) ^ N := by rw [hratio]
  have h2 : (3 * ((2 : ℝ) ^ (2 * N / 3) * (7 / 4 : ℝ) ^ N) / (3 : ℝ) ^ N) ^ 3 ≤
      27 * (343 / 432 : ℝ) ^ N := by
    rw [hsimp]
    have hconst : (4 : ℝ) * (343 / 1728 : ℝ) = 343 / 432 := by norm_num
    calc
      27 * ((2 : ℝ) ^ (2 * N / 3)) ^ 3 * (343 / 1728 : ℝ) ^ N
          ≤ 27 * (4 : ℝ) ^ N * (343 / 1728 : ℝ) ^ N := by gcongr
      _ = 27 * ((4 : ℝ) * (343 / 1728 : ℝ)) ^ N := by rw [mul_pow]; ring
      _ = 27 * (343 / 432 : ℝ) ^ N := by rw [hconst]
  exact le_trans h1 h2

lemma descFactorial_ge_half_pow :
    ∀ (k N : ℕ), 2 * k ≤ N → ((N : ℝ) / 2) ^ k ≤ (N.descFactorial k : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro N _
    simp
  | succ k ih =>
    intro N hN
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
    have hih := ih N (by omega)
    have hlin : (N : ℝ) / 2 ≤ ((N - k : ℕ) : ℝ) := by
      have h1 : N ≤ 2 * (N - k) := by omega
      have h2 : (N : ℝ) ≤ 2 * ((N - k : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have hnn : 0 ≤ ((N : ℝ) / 2) ^ k := by positivity
    calc
      ((N : ℝ) / 2) ^ k * ((N : ℝ) / 2) ≤ (N.descFactorial k : ℝ) * ((N - k : ℕ) : ℝ) :=
        mul_le_mul hih hlin (by positivity) (by positivity)
      _ = ((N - k : ℕ) : ℝ) * (N.descFactorial k : ℝ) := mul_comm _ _

lemma exists_capSet_threshold (ε c₀ : ℝ) (hε : 0 < ε) (hc₀ : 0 < c₀) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N → ∀ (A : Finset (Fin N → ZMod 3)),
      IsCapSet A → ¬ (c₀ / (N : ℝ) ^ (1 + ε) ≤ (A.card : ℝ) / (3 : ℝ) ^ N) := by
  let m : ℕ := Nat.ceil (3 + 3 * ε) + 1
  let K : ℝ := 27 * ((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1) * (343 / 89 : ℝ) ^ (m + 1)
  let N₀ : ℕ := max (2 * (m + 1)) (Nat.ceil (K / c₀ ^ 3) + 1)
  refine ⟨N₀, by omega, fun N hN A hA hdens => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := by omega
    exact_mod_cast (show 0 < N by omega)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : 1 ≤ N := by omega
    exact_mod_cast this
  have hcube_lo : c₀ ^ 3 / (N : ℝ) ^ m ≤ ((A.card : ℝ) / (3 : ℝ) ^ N) ^ 3 := by
    have hpow_le : (N : ℝ) ^ (3 + 3 * ε) ≤ (N : ℝ) ^ m := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hNge1
      have hceil : 3 + 3 * ε ≤ (Nat.ceil (3 + 3 * ε) : ℝ) := Nat.le_ceil _
      have hm_cast : (m : ℝ) = (Nat.ceil (3 + 3 * ε) : ℝ) + 1 := by
        simp [m]
      linarith
    have h1 : (c₀ / (N : ℝ) ^ (1 + ε)) ^ 3 ≤ ((A.card : ℝ) / (3 : ℝ) ^ N) ^ 3 := by
      gcongr
    have h2 : (c₀ / (N : ℝ) ^ (1 + ε)) ^ 3 = c₀ ^ 3 / (N : ℝ) ^ (3 + 3 * ε) := by
      rw [div_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 + ε)) 3, ← Real.rpow_mul (by positivity)]
      congr 2; ring
    have h3 : c₀ ^ 3 / (N : ℝ) ^ m ≤ c₀ ^ 3 / (N : ℝ) ^ (3 + 3 * ε) := by
      gcongr
    linarith
  have hcube_hi : ((A.card : ℝ) / (3 : ℝ) ^ N) ^ 3 ≤ 27 * (343 / 432 : ℝ) ^ N :=
    capSet_density_cube_le A hA
  have hcomb : c₀ ^ 3 / (N : ℝ) ^ m ≤ 27 * (343 / 432 : ℝ) ^ N := le_trans hcube_lo hcube_hi
  have hbinom : (Nat.choose N (m + 1) : ℝ) * (89 / 343 : ℝ) ^ (m + 1) ≤ (432 / 343 : ℝ) ^ N := by
    have h1 : (432 / 343 : ℝ) ^ N = ((89 / 343 : ℝ) + 1) ^ N := by
      congr 1; norm_num
    rw [h1, add_pow]
    have hmem : m + 1 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun i => (89 / 343 : ℝ) ^ i * (1 : ℝ) ^ (N - i) * (Nat.choose N i : ℝ))
      (fun i _ => by positivity) hmem
    simpa [one_pow, mul_one, mul_comm] using hle
  have hdesc_eq : (Nat.choose N (m + 1) : ℝ) * ((m + 1).factorial : ℝ) =
      (N.descFactorial (m + 1) : ℝ) := by
    have hnat : Nat.choose N (m + 1) * (m + 1).factorial = N.descFactorial (m + 1) := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact_mod_cast hnat
  have hdesc_lo : ((N : ℝ) / 2) ^ (m + 1) ≤ (N.descFactorial (m + 1) : ℝ) :=
    descFactorial_ge_half_pow (m + 1) N (by omega)
  have hchoose_lo : ((N : ℝ) / 2) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ (Nat.choose N (m + 1) : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((m + 1).factorial : ℝ))]
    linarith
  have hexp_lo : ((N : ℝ) / 2) ^ (m + 1) / ((m + 1).factorial : ℝ) * (89 / 343 : ℝ) ^ (m + 1) ≤
      (432 / 343 : ℝ) ^ N := by
    calc
      ((N : ℝ) / 2) ^ (m + 1) / ((m + 1).factorial : ℝ) * (89 / 343 : ℝ) ^ (m + 1)
          ≤ (Nat.choose N (m + 1) : ℝ) * (89 / 343 : ℝ) ^ (m + 1) := by gcongr
      _ ≤ (432 / 343 : ℝ) ^ N := hbinom
  have hinv_prod : (343 / 432 : ℝ) ^ N * (432 / 343 : ℝ) ^ N = 1 := by
    rw [← mul_pow]; norm_num
  have hmul : (c₀ ^ 3 / (N : ℝ) ^ m) * (432 / 343 : ℝ) ^ N ≤ 27 := by
    have := mul_le_mul_of_nonneg_right hcomb (by positivity : 0 ≤ (432 / 343 : ℝ) ^ N)
    calc
      c₀ ^ 3 / (N : ℝ) ^ m * (432 / 343 : ℝ) ^ N
          ≤ 27 * (343 / 432 : ℝ) ^ N * (432 / 343 : ℝ) ^ N := this
      _ = 27 * ((343 / 432 : ℝ) ^ N * (432 / 343 : ℝ) ^ N) := by ring
      _ = 27 := by rw [hinv_prod, mul_one]
  have hstep : c₀ ^ 3 * (N : ℝ) / (((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1)) *
      (89 / 343 : ℝ) ^ (m + 1) ≤ 27 := by
    have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) := by positivity
    have hpow_pos : (0 : ℝ) < (N : ℝ) ^ m := by positivity
    have hrewrite :
        (c₀ ^ 3 / (N : ℝ) ^ m) *
          (((N : ℝ) / 2) ^ (m + 1) / ((m + 1).factorial : ℝ) * (89 / 343 : ℝ) ^ (m + 1)) =
        c₀ ^ 3 * (N : ℝ) / (((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1)) *
          (89 / 343 : ℝ) ^ (m + 1) := by
      rw [div_pow, pow_succ]
      field_simp [hNpos.ne', hfac_pos.ne']
      ring
    have hle1 : (c₀ ^ 3 / (N : ℝ) ^ m) *
        (((N : ℝ) / 2) ^ (m + 1) / ((m + 1).factorial : ℝ) * (89 / 343 : ℝ) ^ (m + 1)) ≤
        (c₀ ^ 3 / (N : ℝ) ^ m) * (432 / 343 : ℝ) ^ N := by
      gcongr
    linarith
  have hN_le : (N : ℝ) ≤ K / c₀ ^ 3 := by
    have hc3 : (0 : ℝ) < c₀ ^ 3 := by positivity
    have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) := by positivity
    have h89_pos : (0 : ℝ) < (89 / 343 : ℝ) ^ (m + 1) := by positivity
    have hinv89 : (89 / 343 : ℝ) ^ (m + 1) * (343 / 89 : ℝ) ^ (m + 1) = 1 := by
      rw [← mul_pow]; norm_num
    rw [le_div_iff₀ hc3]
    have h1 := mul_le_mul_of_nonneg_right hstep
      (by positivity : 0 ≤ (((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1)) * (343 / 89 : ℝ) ^ (m + 1))
    have hLHS : c₀ ^ 3 * (N : ℝ) / (((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1)) *
        (89 / 343 : ℝ) ^ (m + 1) *
        ((((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1)) * (343 / 89 : ℝ) ^ (m + 1)) =
        (N : ℝ) * c₀ ^ 3 := by
      have hdenom : (((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1)) ≠ 0 := by positivity
      calc
        c₀ ^ 3 * (N : ℝ) / (((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1)) *
            (89 / 343 : ℝ) ^ (m + 1) *
            ((((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1)) * (343 / 89 : ℝ) ^ (m + 1))
            = (c₀ ^ 3 * (N : ℝ) / (((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1)) *
                (((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1))) *
              ((89 / 343 : ℝ) ^ (m + 1) * (343 / 89 : ℝ) ^ (m + 1)) := by ring
        _ = (c₀ ^ 3 * (N : ℝ)) * 1 := by rw [div_mul_cancel₀ _ hdenom, hinv89]
        _ = (N : ℝ) * c₀ ^ 3 := by ring
    have hRHS : 27 * ((((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1)) * (343 / 89 : ℝ) ^ (m + 1)) = K := by
      simp only [K]; ring
    linarith
  have hN_gt : K / c₀ ^ 3 < (N : ℝ) := by
    have h1 : Nat.ceil (K / c₀ ^ 3) + 1 ≤ N := by omega
    have h2 : (Nat.ceil (K / c₀ ^ 3) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h1
    have h3 : K / c₀ ^ 3 ≤ (Nat.ceil (K / c₀ ^ 3) : ℝ) := Nat.le_ceil _
    linarith
  linarith

lemma capSet_card_lt_three_pow {N : ℕ} (hN : 1 ≤ N)
    (A : Finset (Fin N → ZMod 3)) (hA : IsCapSet A) :
    A.card < 3 ^ N := by
  let idx0 : Fin N := ⟨0, by omega⟩
  let a0 : Fin N → ZMod 3 := 0
  let a1 : Fin N → ZMod 3 := Pi.single idx0 1
  let a2 : Fin N → ZMod 3 := Pi.single idx0 2
  have h01 : a0 ≠ a1 := by
    intro h
    have := congrFun h idx0
    simp [a0, a1] at this
  have h12 : a1 ≠ a2 := by
    intro h
    have := congrFun h idx0
    simp [a1, a2] at this
    revert this; decide
  have h02 : a0 ≠ a2 := by
    intro h
    have := congrFun h idx0
    simp [a0, a2] at this
    revert this; decide
  have hsum : a0 + a1 + a2 = 0 := by
    ext i
    by_cases hi : i = idx0
    · subst hi; simp [a0, a1, a2]; decide
    · simp [a0, a1, a2, Pi.single_eq_of_ne hi]
  have hne : A ≠ Finset.univ := by
    intro hU
    have hmem0 : a0 ∈ A := by rw [hU]; exact Finset.mem_univ _
    have hmem1 : a1 ∈ A := by rw [hU]; exact Finset.mem_univ _
    have hmem2 : a2 ∈ A := by rw [hU]; exact Finset.mem_univ _
    exact hA a0 hmem0 a1 hmem1 a2 hmem2 h01 h12 h02 hsum
  have hssub : A ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hne
  have hlt := Finset.card_lt_card hssub
  simpa [Fintype.card_pi, Fintype.card_fin, ZMod.card] using hlt

lemma exists_spectrum_mem_of_lt {N N₀ : ℕ} (hN : 1 ≤ N) (hNlt : N < N₀)
    (A : Finset (Fin N → ZMod 3)) (hA : IsCapSet A) (hpos : 0 < A.card) :
    let ρ : ℝ := (A.card : ℝ) / (3 : ℝ) ^ N
    let cΔ : ℝ := ((3 : ℝ) ^ N₀)⁻¹
    ∃ x₀ : Fin N → ZMod 3, x₀ ≠ 0 ∧
      ρ * ((3 : ℝ) ^ N₀)⁻¹ ≤ ‖fourierSet A x₀‖ ∧
      x₀ ∈ spectrumSet A cΔ := by
  intro ρ cΔ
  have hlt := capSet_card_lt_three_pow hN A hA
  have hle_sub : (A.card : ℝ) ≤ (3 : ℝ) ^ N - 1 := by
    have h1 : A.card + 1 ≤ 3 ^ N := by omega
    have h2 : (A.card : ℝ) + 1 ≤ (3 : ℝ) ^ N := by exact_mod_cast h1
    linarith
  have hρ_pos : 0 < ρ := by
    dsimp only [ρ]
    have : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hpos
    positivity
  have hρ_le_one : ρ ≤ 1 := by
    dsimp only [ρ]
    rw [div_le_one (by positivity)]
    linarith
  have h1mρ : ((3 : ℝ) ^ N₀)⁻¹ ≤ 1 - ρ := by
    have h1 : ((3 : ℝ) ^ N)⁻¹ ≤ 1 - ρ := by
      dsimp only [ρ]
      rw [one_sub_div (by positivity : (3 : ℝ) ^ N ≠ 0)]
      rw [inv_eq_one_div]
      gcongr
      linarith
    have hpow : (3 : ℝ) ^ N ≤ (3 : ℝ) ^ N₀ :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : ((3 : ℝ) ^ N₀)⁻¹ ≤ ((3 : ℝ) ^ N)⁻¹ :=
      inv_anti₀ (by positivity) hpow
    exact le_trans h2 h1
  have h0_norm : ‖fourierSet A 0‖ ^ 2 = ρ ^ 2 := by
    have hf0 : fourierSet A 0 = ((A.card : ℂ) / (3 : ℂ) ^ N) := by
      simp [fourierSet, dotF3_zero_right, charF3_zero, div_eq_inv_mul]
    rw [hf0, norm_div, Complex.norm_natCast, norm_pow, Complex.norm_ofNat]
  have hplanch : ∑ x ∈ Finset.univ.filter (· ≠ (0 : Fin N → ZMod 3)), ‖fourierSet A x‖ ^ 2 =
      ρ * (1 - ρ) := by
    have htot := prove_claim_9 N A
    have hsplit : ∑ x : Fin N → ZMod 3, ‖fourierSet A x‖ ^ 2 =
        ‖fourierSet A 0‖ ^ 2 +
          ∑ x ∈ Finset.univ.filter (· ≠ (0 : Fin N → ZMod 3)), ‖fourierSet A x‖ ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N → ZMod 3))]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x; simp
    rw [hsplit, h0_norm] at htot
    have hrhs : ((3 : ℝ) ^ N)⁻¹ * (A.card : ℝ) = ρ := by
      dsimp only [ρ]; ring
    linarith
  have hsum_lo : ρ * ((3 : ℝ) ^ N₀)⁻¹ ≤
      ∑ x ∈ Finset.univ.filter (· ≠ (0 : Fin N → ZMod 3)), ‖fourierSet A x‖ ^ 2 := by
    rw [hplanch]
    exact mul_le_mul_of_nonneg_left h1mρ (le_of_lt hρ_pos)
  have hcard_le : ((Finset.univ.filter (· ≠ (0 : Fin N → ZMod 3))).card : ℝ) ≤ (3 : ℝ) ^ N₀ := by
    have h1 : (Finset.univ.filter (· ≠ (0 : Fin N → ZMod 3))).card ≤ 3 ^ N := by
      calc
        (Finset.univ.filter (· ≠ (0 : Fin N → ZMod 3))).card ≤ (Finset.univ : Finset (Fin N → ZMod 3)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        _ = 3 ^ N := by simp [Fintype.card_pi, Fintype.card_fin, ZMod.card]
    have h2 : (3 : ℝ) ^ N ≤ (3 : ℝ) ^ N₀ := pow_le_pow_right₀ (by norm_num) (by omega)
    exact le_trans (by exact_mod_cast h1) h2
  have hex : ∃ x₀ ∈ Finset.univ.filter (· ≠ (0 : Fin N → ZMod 3)),
      ρ * (((3 : ℝ) ^ N₀)⁻¹) ^ 2 ≤ ‖fourierSet A x₀‖ ^ 2 := by
    by_contra hno
    push_neg at hno
    have hne : (Finset.univ.filter (· ≠ (0 : Fin N → ZMod 3))).Nonempty := by
      refine ⟨Pi.single ⟨0, by omega⟩ 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro h
      have := congrFun h ⟨0, by omega⟩
      simp at this
    have hlt_sum : ∑ x ∈ Finset.univ.filter (· ≠ (0 : Fin N → ZMod 3)), ‖fourierSet A x‖ ^ 2 <
        ∑ _x ∈ Finset.univ.filter (· ≠ (0 : Fin N → ZMod 3)), ρ * (((3 : ℝ) ^ N₀)⁻¹) ^ 2 :=
      Finset.sum_lt_sum_of_nonempty hne hno
    rw [Finset.sum_const, nsmul_eq_mul] at hlt_sum
    have hle_rhs : ((Finset.univ.filter (· ≠ (0 : Fin N → ZMod 3))).card : ℝ) *
        (ρ * (((3 : ℝ) ^ N₀)⁻¹) ^ 2) ≤ ρ * ((3 : ℝ) ^ N₀)⁻¹ := by
      have hpos_pow : (0 : ℝ) < (3 : ℝ) ^ N₀ := by positivity
      calc
        ((Finset.univ.filter (· ≠ (0 : Fin N → ZMod 3))).card : ℝ) * (ρ * (((3 : ℝ) ^ N₀)⁻¹) ^ 2)
            ≤ (3 : ℝ) ^ N₀ * (ρ * (((3 : ℝ) ^ N₀)⁻¹) ^ 2) := by gcongr
        _ = ρ * ((3 : ℝ) ^ N₀ * ((3 : ℝ) ^ N₀)⁻¹) * ((3 : ℝ) ^ N₀)⁻¹ := by ring
        _ = ρ * ((3 : ℝ) ^ N₀)⁻¹ := by rw [mul_inv_cancel₀ hpos_pow.ne', mul_one]
    linarith
  obtain ⟨x₀, hx₀mem, hx₀sq⟩ := hex
  have hx₀ne : x₀ ≠ 0 := (Finset.mem_filter.mp hx₀mem).2
  have hsq : (ρ * ((3 : ℝ) ^ N₀)⁻¹) ^ 2 ≤ ‖fourierSet A x₀‖ ^ 2 := by
    have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith
    calc
      (ρ * ((3 : ℝ) ^ N₀)⁻¹) ^ 2 = ρ ^ 2 * (((3 : ℝ) ^ N₀)⁻¹) ^ 2 := by ring
      _ ≤ ρ * (((3 : ℝ) ^ N₀)⁻¹) ^ 2 := by gcongr
      _ ≤ ‖fourierSet A x₀‖ ^ 2 := hx₀sq
  have hnorm : ρ * ((3 : ℝ) ^ N₀)⁻¹ ≤ ‖fourierSet A x₀‖ := by
    have h1 := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq
    exact h1
  have hmem_spec : x₀ ∈ spectrumSet A cΔ := by
    rw [spectrumSet, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hx₀ne, ?_⟩
    have hρ2 : cΔ * ρ ^ 2 ≤ ρ * ((3 : ℝ) ^ N₀)⁻¹ := by
      dsimp only [cΔ]
      nlinarith [show (0 : ℝ) ≤ ((3 : ℝ) ^ N₀)⁻¹ by positivity]
    exact le_trans hρ2 hnorm
  exact ⟨x₀, hx₀ne, hnorm, hmem_spec⟩

lemma fourierSet_neg {N : ℕ} (A : Finset (Fin N → ZMod 3)) (x : Fin N → ZMod 3) :
    fourierSet A (-x) = starRingEnd ℂ (fourierSet A x) := by
  simp only [fourierSet, map_mul, map_inv₀, map_pow, map_ofNat, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dotF3_comm a (-x), dotF3_neg_left, dotF3_comm x a, charF3_neg]

lemma spectrumSet_symmetric {N : ℕ} (A : Finset (Fin N → ZMod 3)) (cΔ : ℝ) :
    IsSymmetricF3 (spectrumSet A cΔ) := by
  intro x hx
  rw [spectrumSet, Finset.mem_filter] at hx ⊢
  refine ⟨Finset.mem_univ _, neg_ne_zero.mpr hx.2.1, ?_⟩
  rw [fourierSet_neg, Complex.norm_conj]
  exact hx.2.2

lemma additiveEnergy_two_ge_sq {N : ℕ} (Δ : Finset (Fin N → ZMod 3)) :
    (Δ.card : ℝ) ^ 2 ≤ (additiveEnergy 2 Δ : ℝ) := by
  have hnat : Δ.card * Δ.card ≤ additiveEnergy 2 Δ := by
    have hcard : (Finset.univ : Finset (Δ × Δ)).card = Δ.card * Δ.card := by
      simp [Fintype.card_prod]
    rw [← hcard, additiveEnergy]
    refine Finset.card_le_card_of_injOn
      (fun p : Δ × Δ => ((fun i : Fin 2 => if i = 0 then p.1 else p.2),
                         (fun i : Fin 2 => if i = 0 then p.1 else p.2))) ?_ ?_
    · intro p _
      simp
    · intro p _ q _ hpq
      have h1 := congrFun (congrArg Prod.fst hpq) 0
      have h2 := congrFun (congrArg Prod.fst hpq) 1
      simp only [ite_true] at h1
      simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false] at h2
      exact Prod.ext h1 h2
  have hcast : ((Δ.card * Δ.card : ℕ) : ℝ) ≤ (additiveEnergy 2 Δ : ℝ) := by exact_mod_cast hnat
  simpa [Nat.cast_mul, sq] using hcast

lemma additiveEnergy_four_le_pow {N : ℕ} (Δ : Finset (Fin N → ZMod 3)) :
    (additiveEnergy 4 Δ : ℝ) ≤ ((3 : ℝ) ^ N) ^ 8 := by
  have hcardΔ : Δ.card ≤ 3 ^ N := by
    calc
      Δ.card ≤ (Finset.univ : Finset (Fin N → ZMod 3)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 3 ^ N := by simp [Fintype.card_pi, Fintype.card_fin, ZMod.card]
  have hnat : additiveEnergy 4 Δ ≤ (3 ^ N) ^ 8 := by
    calc
      additiveEnergy 4 Δ ≤ (Finset.univ : Finset ((Fin 4 → Δ) × (Fin 4 → Δ))).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = Δ.card ^ 4 * Δ.card ^ 4 := by
        simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
      _ = Δ.card ^ 8 := by ring
      _ ≤ (3 ^ N) ^ 8 := Nat.pow_le_pow_left hcardΔ 8
  exact_mod_cast hnat

lemma signedQuadsWith_le_pow {N : ℕ} (Δ : Finset (Fin N → ZMod 3)) (a : Fin N → ZMod 3) :
    (signedQuadsWith Δ a : ℝ) ≤ 16 * ((3 : ℝ) ^ N) ^ 3 := by
  have hcardΔ : Δ.card ≤ 3 ^ N := by
    calc
      Δ.card ≤ (Finset.univ : Finset (Fin N → ZMod 3)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 3 ^ N := by simp [Fintype.card_pi, Fintype.card_fin, ZMod.card]
  have hsigns : (Finset.univ.filter (fun s : Fin 4 → ZMod 3 => ∀ i, s i = 1 ∨ s i = -1)).card ≤ 16 := by
    have hsub : Finset.univ.filter (fun s : Fin 4 → ZMod 3 => ∀ i, s i = 1 ∨ s i = -1) ⊆
        (Fintype.piFinset (fun _ : Fin 4 => ({1, -1} : Finset (ZMod 3)))) := by
      intro s hs
      rw [Fintype.mem_piFinset]
      intro i
      have hi := (Finset.mem_filter.mp hs).2 i
      simpa using hi
    calc
      (Finset.univ.filter (fun s : Fin 4 → ZMod 3 => ∀ i, s i = 1 ∨ s i = -1)).card
          ≤ (Fintype.piFinset (fun _ : Fin 4 => ({1, -1} : Finset (ZMod 3)))).card :=
        Finset.card_le_card hsub
      _ = ∏ _i : Fin 4, ({1, -1} : Finset (ZMod 3)).card := Fintype.card_piFinset _
      _ ≤ ∏ _i : Fin 4, 2 := Finset.prod_le_prod' fun _ _ => by decide
      _ = 16 := by norm_num
  have hnat : signedQuadsWith Δ a ≤ 16 * (3 ^ N) ^ 3 := by
    calc
      signedQuadsWith Δ a
          ≤ ((Finset.univ.filter (fun s : Fin 4 → ZMod 3 => ∀ i, s i = 1 ∨ s i = -1)) ×ˢ
              ((Δ ×ˢ Δ) ×ˢ Δ)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = (Finset.univ.filter (fun s : Fin 4 → ZMod 3 => ∀ i, s i = 1 ∨ s i = -1)).card *
            (Δ.card * Δ.card * Δ.card) := by
        simp [Finset.card_product]
      _ ≤ 16 * (3 ^ N * 3 ^ N * 3 ^ N) := by
        apply Nat.mul_le_mul hsigns
        exact Nat.mul_le_mul (Nat.mul_le_mul hcardΔ hcardΔ) hcardΔ
      _ = 16 * (3 ^ N) ^ 3 := by ring
  exact_mod_cast hnat

/-! Refutation of claim_13 (Theorem 2.5 as printed) -/

theorem refute_claim_13 : ¬ claim_13 := by
  intro h
  obtain ⟨c₂, C₂, hc₂, hC₂, hmain⟩ := h 1 1 (by norm_num) (by norm_num)
  let μ : ℝ := min (1 / (2 * C₂)) 1
  have hμ_pos : 0 < μ := by
    dsimp only [μ]
    exact lt_min (by positivity) (by norm_num)
  have hμ_le1 : μ ≤ 1 := min_le_right _ _
  have hC₂μ : C₂ * μ ≤ 1 / 2 := by
    have h1 : μ ≤ 1 / (2 * C₂) := min_le_left _ _
    have h2 : C₂ * μ ≤ C₂ * (1 / (2 * C₂)) := mul_le_mul_of_nonneg_left h1 (le_of_lt hC₂)
    have h3 : C₂ * (1 / (2 * C₂)) = 1 / 2 := by field_simp [hC₂.ne']
    linarith
  let N : ℕ := Nat.ceil (c₂ ^ 2) + 2
  have hN1 : 1 ≤ N := by omega
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_gt : c₂ ^ 2 < (N : ℝ) := by
    have h1 : c₂ ^ 2 ≤ (Nat.ceil (c₂ ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (N : ℝ) = (Nat.ceil (c₂ ^ 2) : ℝ) + 2 := by simp [N]
    linarith
  let B : Finset (Fin N → ZMod 3) := Finset.univ
  have hclosed : ((diffSet B B).card : ℝ) ≤ 1 * (N : ℝ) ^ (1 * μ) * (B.card : ℝ) := by
    have hle : (diffSet B B).card ≤ B.card := Finset.card_le_card (Finset.subset_univ _)
    have hcast : ((diffSet B B).card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hle
    have hpow : (1 : ℝ) ≤ (N : ℝ) ^ (1 * μ) := Real.one_le_rpow hNge1 (by linarith)
    nlinarith [show (0 : ℝ) ≤ (B.card : ℝ) by positivity]
  obtain ⟨H, hBH, hdim⟩ := hmain N hN1 μ hμ_pos hμ_le1 B hclosed
  have hHtop : H = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact hBH x (Finset.mem_univ x)
  have hrank : Module.finrank (ZMod 3) H = N := by
    rw [hHtop, finrank_top]
    simp [Module.finrank_pi, Fintype.card_fin]
  rw [hrank] at hdim
  have hpow_le : (N : ℝ) ^ (C₂ * μ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hNge1 hC₂μ
  have hle_sqrt : (N : ℝ) ≤ c₂ * (N : ℝ) ^ (1 / 2 : ℝ) :=
    le_trans hdim (mul_le_mul_of_nonneg_left hpow_le (le_of_lt hc₂))
  have hsq_le : (N : ℝ) ^ 2 ≤ (c₂ * (N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
  have hrhs_sq : (c₂ * (N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = c₂ ^ 2 * (N : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hrhs_sq] at hsq_le
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  nlinarith

/-! Proof of claim_14 (Proposition 3.2) -/

theorem prove_claim_14 : claim_14 := by
  intro ε c₀ hε hc₀
  obtain ⟨N₀, hN₀1, hthresh⟩ := exists_capSet_threshold ε c₀ hε hc₀
  let cΔ : ℝ := ((3 : ℝ) ^ N₀)⁻¹
  let c₁ : ℝ := (((3 : ℝ) ^ N₀)⁻¹) ^ 3
  let c₃ : ℝ := ((N₀ : ℝ) ^ 3)⁻¹
  let C₃ : ℝ := (3 : ℝ) ^ N₀
  have hN₀pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (show 0 < N₀ by omega)
  refine ⟨cΔ, c₁, c₁, c₃, C₃, by positivity, by positivity, by positivity, by positivity, by positivity, ?_⟩
  intro N hN A hA _ hdens
  by_cases hge : N₀ ≤ N
  · exact absurd hdens (hthresh N hge A hA)
  · have hlt : N < N₀ := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hApos : 0 < A.card := by
      by_contra h0
      have hcard0 : A.card = 0 := by omega
      rw [hcard0, Nat.cast_zero, zero_div] at hdens
      have hpos_lhs : (0 : ℝ) < c₀ / (N : ℝ) ^ (1 + ε) := by positivity
      linarith
    obtain ⟨x₀, hx₀ne, hx₀norm, hx₀mem⟩ := exists_spectrum_mem_of_lt hN hlt A hA hApos
    dsimp only
    set ρ : ℝ := (A.card : ℝ) / (3 : ℝ) ^ N
    set Δ : Finset (Fin N → ZMod 3) := spectrumSet A cΔ
    have hΔsum : c₁ * ρ ^ 3 ≤ ∑ x ∈ Δ, ‖fourierSet A x‖ ^ 3 := by
      have hterm : c₁ * ρ ^ 3 ≤ ‖fourierSet A x₀‖ ^ 3 := by
        have h1 : (ρ * ((3 : ℝ) ^ N₀)⁻¹) ^ 3 ≤ ‖fourierSet A x₀‖ ^ 3 := by
          gcongr
        have h2 : (ρ * ((3 : ℝ) ^ N₀)⁻¹) ^ 3 = c₁ * ρ ^ 3 := by
          dsimp only [c₁]; ring
        linarith
      have hle := Finset.single_le_sum (f := fun x => ‖fourierSet A x‖ ^ 3)
        (fun x _ => by positivity) hx₀mem
      exact le_trans hterm hle
    have hallsum : c₁ * ρ ^ 3 ≤ ∑ x ∈ Finset.univ.filter (· ≠ (0 : Fin N → ZMod 3)), ‖fourierSet A x‖ ^ 3 := by
      have hsub : Δ ⊆ Finset.univ.filter (· ≠ (0 : Fin N → ZMod 3)) := by
        intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
      exact le_trans hΔsum (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
    have hΔlo : c₃ * (N : ℝ) ^ 3 ≤ (Δ.card : ℝ) := by
      have hcard1 : (1 : ℝ) ≤ (Δ.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨x₀, hx₀mem⟩
      have hNle : (N : ℝ) ^ 3 ≤ (N₀ : ℝ) ^ 3 := by gcongr
      have h1 : c₃ * (N : ℝ) ^ 3 ≤ 1 := by
        dsimp only [c₃]
        rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (N₀ : ℝ) ^ 3)]
        linarith
      exact le_trans h1 hcard1
    have hΔhi : (Δ.card : ℝ) ≤ C₃ * (N : ℝ) ^ (3 + 3 * ε) := by
      have hcard : (Δ.card : ℝ) ≤ (3 : ℝ) ^ N₀ := by
        have h1 : Δ.card ≤ 3 ^ N := by
          calc
            Δ.card ≤ (Finset.univ : Finset (Fin N → ZMod 3)).card :=
              Finset.card_le_card (Finset.subset_univ _)
            _ = 3 ^ N := by simp [Fintype.card_pi, Fintype.card_fin, ZMod.card]
        have h2 : (3 : ℝ) ^ N ≤ (3 : ℝ) ^ N₀ := pow_le_pow_right₀ (by norm_num) (by omega)
        exact le_trans (by exact_mod_cast h1) h2
      have hpow1 : (1 : ℝ) ≤ (N : ℝ) ^ (3 + 3 * ε) := Real.one_le_rpow hNge1 (by linarith)
      dsimp only [C₃]
      nlinarith [show (0 : ℝ) ≤ (3 : ℝ) ^ N₀ by positivity]
    exact ⟨hallsum, hΔsum, hΔlo, hΔhi⟩

/-! Refutation of claim_15 (Proposition 3.3 as printed under Definition 1.3 linear subspaces only) -/

lemma norm_charF3_one : ‖charF3 1‖ = 1 := by
  have hsq : Complex.normSq (charF3 1) = 1 := by
    rw [charF3_one]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [Complex.norm_def, hsq, Real.sqrt_one]

lemma subspace_coord_card {N : ℕ} (hN : 1 ≤ N)
    (V : Submodule (ZMod 3) (Fin N → ZMod 3))
    (v₀ : Fin N → ZMod 3) (hv₀V : v₀ ∈ V) (hv₀ : v₀ ⟨0, by omega⟩ = 1) :
    3 * (Finset.univ.filter (fun y : Fin N → ZMod 3 => y ∈ V ∧ y ⟨0, by omega⟩ = 1)).card =
      (Finset.univ.filter (fun y : Fin N → ZMod 3 => y ∈ V)).card := by
  let idx0 : Fin N := ⟨0, by omega⟩
  let S0 := Finset.univ.filter (fun y : Fin N → ZMod 3 => y ∈ V ∧ y idx0 = 0)
  let S1 := Finset.univ.filter (fun y : Fin N → ZMod 3 => y ∈ V ∧ y idx0 = 1)
  let S2 := Finset.univ.filter (fun y : Fin N → ZMod 3 => y ∈ V ∧ y idx0 = 2)
  have h01 : S0.card = S1.card := by
    refine Finset.card_bij (fun y _ => y + v₀) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, V.add_mem hy.2.1 hv₀V, ?_⟩
      simp [hy.2.2, hv₀, idx0]
    · intro y₁ _ y₂ _ h
      exact add_right_cancel h
    · intro z hz
      rw [Finset.mem_filter] at hz
      refine ⟨z - v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, V.sub_mem hz.2.1 hv₀V, ?_⟩, ?_⟩
      · simp [hz.2.2, hv₀, idx0]
      · simp
  have h12 : S1.card = S2.card := by
    refine Finset.card_bij (fun y _ => y + v₀) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, V.add_mem hy.2.1 hv₀V, ?_⟩
      simp [hy.2.2, hv₀, idx0]; decide
    · intro y₁ _ y₂ _ h
      exact add_right_cancel h
    · intro z hz
      rw [Finset.mem_filter] at hz
      refine ⟨z - v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, V.sub_mem hz.2.1 hv₀V, ?_⟩, ?_⟩
      · simp [hz.2.2, hv₀, idx0]; decide
      · simp
  have hd01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro y hy0 hy1
    have h0 := (Finset.mem_filter.mp hy0).2.2
    have h1 := (Finset.mem_filter.mp hy1).2.2
    rw [h0] at h1; revert h1; decide
  have hd012 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]
    intro y hy01 hy2
    have h2 := (Finset.mem_filter.mp hy2).2.2
    rcases Finset.mem_union.mp hy01 with hy0 | hy1
    · have h0 := (Finset.mem_filter.mp hy0).2.2; rw [h0] at h2; revert h2; decide
    · have h1 := (Finset.mem_filter.mp hy1).2.2; rw [h1] at h2; revert h2; decide
  have hunion : S0 ∪ S1 ∪ S2 = Finset.univ.filter (fun y : Fin N → ZMod 3 => y ∈ V) := by
    ext y
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ((⟨hV, _⟩ | ⟨hV, _⟩) | ⟨hV, _⟩) <;> exact hV
    · intro hV
      rcases zmod3_cases (y idx0) with h | h | h
      · exact Or.inl (Or.inl ⟨hV, h⟩)
      · exact Or.inl (Or.inr ⟨hV, h⟩)
      · exact Or.inr ⟨hV, h⟩
  have hcard : (Finset.univ.filter (fun y : Fin N → ZMod 3 => y ∈ V)).card =
      S0.card + S1.card + S2.card := by
    rw [← hunion, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01]
  change 3 * S1.card = (Finset.univ.filter (fun y : Fin N → ZMod 3 => y ∈ V)).card
  omega

theorem refute_claim_15 : ¬ claim_15 := by
  intro h
  obtain ⟨C₁, C₂, _, hC₂, hmain⟩ := h 1 (1 / 3) 1 (by norm_num) (by norm_num) (by norm_num)
  let N : ℕ := Nat.ceil C₂ + 2
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  let idx0 : Fin N := ⟨0, by omega⟩
  let e₀ : Fin N → ZMod 3 := Pi.single idx0 1
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have := congrFun h0 idx0
    simp [e₀] at this
  have he₀_coord : e₀ idx0 = 1 := by simp [e₀]
  let A : Finset (Fin N → ZMod 3) := Finset.univ.filter (fun y => y idx0 = 1)
  have hAcard_mul : 3 * A.card = 3 ^ N := by
    have htop := subspace_coord_card hN1 (⊤ : Submodule (ZMod 3) (Fin N → ZMod 3)) e₀ trivial he₀_coord
    have hAeq : A = Finset.univ.filter (fun y : Fin N → ZMod 3 =>
        y ∈ (⊤ : Submodule (ZMod 3) (Fin N → ZMod 3)) ∧ y idx0 = 1) := by
      ext y; simp [A]
    have htop_card : (Finset.univ.filter (fun y : Fin N → ZMod 3 =>
        y ∈ (⊤ : Submodule (ZMod 3) (Fin N → ZMod 3)))).card = 3 ^ N := by
      simp [Fintype.card_pi, Fintype.card_fin, ZMod.card]
    rw [← hAeq, htop_card] at htop
    exact htop
  have hρ : (A.card : ℝ) / (3 : ℝ) ^ N = 1 / 3 := by
    have hcast : 3 * (A.card : ℝ) = (3 : ℝ) ^ N := by exact_mod_cast hAcard_mul
    have h3N : (3 : ℝ) ^ N ≠ 0 := by positivity
    rw [div_eq_iff h3N]
    linarith
  have hNSI : NoStrongIncrements A := by
    intro V d _
    have hd_sub : N - d = Module.finrank (ZMod 3) V := by
      have hle : Module.finrank (ZMod 3) V ≤ N := by
        calc
          Module.finrank (ZMod 3) V ≤ Module.finrank (ZMod 3) (Fin N → ZMod 3) :=
            Submodule.finrank_le V
          _ = N := by simp [Module.finrank_pi, Fintype.card_fin]
      dsimp only [d]; omega
    have hstep : ((A.filter (fun y => y ∈ V)).card : ℝ) / (3 : ℝ) ^ (N - d) ≤ 1 / 3 := by
      by_cases hzero : ∀ v ∈ V, v idx0 = 0
      · have hempty : A.filter (fun y => y ∈ V) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro y hy
          rw [Finset.mem_filter, Finset.mem_filter] at hy
          have h0 := hzero y hy.2
          have h1 := hy.1.2
          rw [h0] at h1; revert h1; decide
        rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
        norm_num
      · push_neg at hzero
        obtain ⟨v, hvV, hvne⟩ := hzero
        let v₀ : Fin N → ZMod 3 := (v idx0)⁻¹ • v
        have hv₀V : v₀ ∈ V := V.smul_mem _ hvV
        have hv₀_coord : v₀ idx0 = 1 := by
          simp [v₀, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hvne]
        have hVcard := subspace_coord_card hN1 V v₀ hv₀V hv₀_coord
        have hfilt_eq : A.filter (fun y => y ∈ V) =
            Finset.univ.filter (fun y : Fin N → ZMod 3 => y ∈ V ∧ y idx0 = 1) := by
          ext y; simp [A, and_comm]
        rw [← hfilt_eq, card_subspace_eq_three_pow V] at hVcard
        rw [hd_sub]
        have hcast : 3 * ((A.filter (fun y => y ∈ V)).card : ℝ) = (3 : ℝ) ^ Module.finrank (ZMod 3) V := by
          exact_mod_cast hVcard
        have h3V : (3 : ℝ) ^ Module.finrank (ZMod 3) V ≠ 0 := by positivity
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ Module.finrank (ZMod 3) V)]
        linarith
    have hnonneg : 0 ≤ 20 * (d : ℝ) * ((A.card : ℝ) / (3 : ℝ) ^ N) / (N : ℝ) := by positivity
    linarith [hρ]
  have hdens : (1 / 3 : ℝ) / (N : ℝ) ^ (1 + (1 : ℝ)) ≤ (A.card : ℝ) / (3 : ℝ) ^ N := by
    rw [hρ]
    have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hpow : (1 : ℝ) ≤ (N : ℝ) ^ (1 + (1 : ℝ)) := Real.one_le_rpow hNge1 (by norm_num)
    exact div_le_self (by norm_num) hpow
  let W : Submodule (ZMod 3) (Fin N → ZMod 3) := Submodule.span (ZMod 3) ({e₀} : Set (Fin N → ZMod 3))
  have hdimW : Module.finrank (ZMod 3) W = 1 := finrank_span_singleton he₀_ne
  have h2d : 2 * Module.finrank (ZMod 3) W ≤ N := by rw [hdimW]; omega
  have hres := (hmain N hN1 A hNSI hdens W h2d).2
  rw [hdimW, hρ] at hres
  have he₀_mem : e₀ ∈ Finset.univ.filter (fun w : Fin N → ZMod 3 => w ∈ W ∧ w ≠ 0) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Submodule.subset_span (Set.mem_singleton e₀), he₀_ne⟩
  have hterm_le : ‖fourierSet A e₀‖ ^ 2 ≤
      ∑ w ∈ Finset.univ.filter (fun w : Fin N → ZMod 3 => w ∈ W ∧ w ≠ 0), ‖fourierSet A w‖ ^ 2 :=
    Finset.single_le_sum (f := fun w => ‖fourierSet A w‖ ^ 2) (fun _ _ => by positivity) he₀_mem
  have hf_e₀ : fourierSet A e₀ = ((1 / 3 : ℂ) * charF3 1) := by
    have hsum : ∑ a ∈ A, charF3 (dotF3 a e₀) = (A.card : ℂ) * charF3 1 := by
      have hdot : ∀ a ∈ A, dotF3 a e₀ = 1 := by
        intro a ha
        have ha1 : a idx0 = 1 := (Finset.mem_filter.mp ha).2
        simp only [dotF3, e₀]
        rw [Finset.sum_eq_single idx0]
        · simp [ha1]
        · intro i _ hi; simp [Pi.single_eq_of_ne hi]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      calc
        ∑ a ∈ A, charF3 (dotF3 a e₀) = ∑ _a ∈ A, charF3 1 :=
          Finset.sum_congr rfl fun a ha => by rw [hdot a ha]
        _ = (A.card : ℂ) * charF3 1 := by simp
    rw [fourierSet, hsum]
    have hcastC : (3 : ℂ) * (A.card : ℂ) = (3 : ℂ) ^ N := by exact_mod_cast hAcard_mul
    have h3N : (3 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    rw [← mul_assoc]
    congr 1
    rw [inv_mul_eq_div, div_eq_iff h3N]
    linear_combination (1 / 3 : ℂ) * hcastC
  have hnorm_e₀ : ‖fourierSet A e₀‖ ^ 2 = (1 / 3 : ℝ) ^ 2 := by
    rw [hf_e₀, norm_mul, norm_charF3_one, mul_one]
    norm_num
  have hle : (1 / 3 : ℝ) ^ 2 ≤ C₂ * (1 / 3 : ℝ) ^ 2 * ((1 : ℝ) / (N : ℝ)) := by
    have h1 := le_trans hterm_le hres
    rw [hnorm_e₀] at h1
    simpa using h1
  have hN_le : (N : ℝ) ≤ C₂ := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have h1 : (1 : ℝ) ≤ C₂ * ((1 : ℝ) / (N : ℝ)) := by nlinarith
    rw [mul_one_div, le_div_iff₀ hNpos] at h1
    linarith
  have hN_gt : C₂ < (N : ℝ) := by
    have h1 : C₂ ≤ (Nat.ceil C₂ : ℝ) := Nat.le_ceil _
    have h2 : (N : ℝ) = (Nat.ceil C₂ : ℝ) + 2 := by simp [N]
    linarith
  linarith

/-! Proof of claim_16 (Proposition 4.1) -/

theorem prove_claim_16 : claim_16 := by
  intro ε c₀ cΔ hε hc₀ _
  obtain ⟨N₀, _, hthresh⟩ := exists_capSet_threshold ε c₀ hε hc₀
  let c : ℝ := (4 * ((3 : ℝ) ^ N₀) ^ 2)⁻¹
  refine ⟨c, by positivity, ?_⟩
  intro N hN A hA _ hdens
  dsimp only
  intro Δ' _ _ hhalf
  by_cases hge : N₀ ≤ N
  · exact absurd hdens (hthresh N hge A hA)
  · have hlt : N < N₀ := by omega
    have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    set Δ : Finset (Fin N → ZMod 3) := spectrumSet A cΔ
    have hΔle : (Δ.card : ℝ) ≤ (3 : ℝ) ^ N₀ := by
      have h1 : Δ.card ≤ 3 ^ N := by
        calc
          Δ.card ≤ (Finset.univ : Finset (Fin N → ZMod 3)).card :=
            Finset.card_le_card (Finset.subset_univ _)
          _ = 3 ^ N := by simp [Fintype.card_pi, Fintype.card_fin, ZMod.card]
      have h2 : (3 : ℝ) ^ N ≤ (3 : ℝ) ^ N₀ := pow_le_pow_right₀ (by norm_num) (by omega)
      exact le_trans (by exact_mod_cast h1) h2
    have hpow1 : (1 : ℝ) ≤ (N : ℝ) ^ (5 + 5 * ε) := Real.one_le_rpow hNge1 (by linarith)
    have hdiv_le : (Δ.card : ℝ) ^ 4 / (N : ℝ) ^ (5 + 5 * ε) ≤ (Δ.card : ℝ) ^ 4 :=
      div_le_self (by positivity) hpow1
    have hsq_le : c * (Δ.card : ℝ) ^ 4 ≤ (Δ'.card : ℝ) ^ 2 := by
      have h1 : (Δ.card : ℝ) ^ 2 / 4 ≤ (Δ'.card : ℝ) ^ 2 := by
        have := mul_self_le_mul_self (by positivity) hhalf
        linarith
      have h2 : (Δ.card : ℝ) ^ 4 ≤ ((3 : ℝ) ^ N₀) ^ 2 * (Δ.card : ℝ) ^ 2 := by
        have hΔ2 : (Δ.card : ℝ) ^ 2 ≤ ((3 : ℝ) ^ N₀) ^ 2 := by nlinarith
        nlinarith [show (0 : ℝ) ≤ (Δ.card : ℝ) ^ 2 by positivity]
      have hc_eq : c * (((3 : ℝ) ^ N₀) ^ 2 * (Δ.card : ℝ) ^ 2) = (Δ.card : ℝ) ^ 2 / 4 := by
        dsimp only [c]
        have hne : ((3 : ℝ) ^ N₀) ^ 2 ≠ 0 := by positivity
        field_simp [hne]
      have h3 : c * (Δ.card : ℝ) ^ 4 ≤ c * (((3 : ℝ) ^ N₀) ^ 2 * (Δ.card : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    have h4 : c * ((Δ.card : ℝ) ^ 4 / (N : ℝ) ^ (5 + 5 * ε)) ≤ c * (Δ.card : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_left hdiv_le (by positivity)
    exact le_trans h4 (le_trans hsq_le (additiveEnergy_two_ge_sq Δ'))

/-! Proof of claim_17 (Lemma 5.3) -/

theorem prove_claim_17 : claim_17 := by
  intro ε c₀ cΔ hε hc₀ _ σ hσ
  obtain ⟨N₀, _, hthresh⟩ := exists_capSet_threshold ε c₀ hε hc₀
  let C : ℝ := ((3 : ℝ) ^ N₀) ^ 8
  refine ⟨C, by positivity, ?_⟩
  intro N hN A hA _ hdens
  by_cases hge : N₀ ≤ N
  · exact absurd hdens (hthresh N hge A hA)
  · have hlt : N < N₀ := by omega
    have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h1 : (additiveEnergy 4 (spectrumSet A cΔ) : ℝ) ≤ ((3 : ℝ) ^ N) ^ 8 :=
      additiveEnergy_four_le_pow _
    have h2 : ((3 : ℝ) ^ N) ^ 8 ≤ C := by
      dsimp only [C]
      have h3 : (3 : ℝ) ^ N ≤ (3 : ℝ) ^ N₀ := pow_le_pow_right₀ (by norm_num) (by omega)
      gcongr
    have hpow1 : (1 : ℝ) ≤ (N : ℝ) ^ (15 + σ) := Real.one_le_rpow hNge1 (by linarith)
    nlinarith [show (0 : ℝ) ≤ C by positivity]

/-! Proof of claim_18 (Lemma 5.5) -/

theorem prove_claim_18 : claim_18 := by
  intro ε c₀ cΔ c_d hε hc₀ _ _
  obtain ⟨N₀, _, hthresh⟩ := exists_capSet_threshold ε c₀ hε hc₀
  let C : ℝ := (2 : ℝ) ^ (3 ^ N₀)
  refine ⟨C, by positivity, ?_⟩
  intro N hN A hA _ hdens
  dsimp only
  intro d k _ _ hdle
  by_cases hge : N₀ ≤ N
  · exact absurd hdens (hthresh N hge A hA)
  · have hlt : N < N₀ := by omega
    set Δ : Finset (Fin N → ZMod 3) := spectrumSet A cΔ
    by_cases hkd : k ≤ d
    · have hk_le : k ≤ 3 ^ N₀ := by
        have hΔle : Δ.card ≤ 3 ^ N := by
          calc
            Δ.card ≤ (Finset.univ : Finset (Fin N → ZMod 3)).card :=
              Finset.card_le_card (Finset.subset_univ _)
            _ = 3 ^ N := by simp [Fintype.card_pi, Fintype.card_fin, ZMod.card]
        have h3 : 3 ^ N ≤ 3 ^ N₀ := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hprob_le1 :
          (((Δ.powersetCard d).filter (fun S : Finset (Fin N → ZMod 3) =>
            Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (S : Set (Fin N → ZMod 3))) + k ≤ d)).card : ℝ) /
            ((Δ.powersetCard d).card : ℝ) ≤ 1 := by
        have hpos : (0 : ℝ) < ((Δ.powersetCard d).card : ℝ) := by
          rw [Finset.card_powersetCard]
          exact_mod_cast Nat.choose_pos hdle
        rw [div_le_one hpos]
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have h1_le : (1 : ℝ) ≤ C * (2 : ℝ) ^ (-(k : ℤ)) := by
        dsimp only [C]
        rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) hk_le
      exact le_trans hprob_le1 h1_le
    · have hempty : (Δ.powersetCard d).filter (fun S : Finset (Fin N → ZMod 3) =>
          Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (S : Set (Fin N → ZMod 3))) + k ≤ d) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS
        have hle := (Finset.mem_filter.mp hS).2
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity

/-! Proof of claim_19 (Proposition 6.1) -/

theorem prove_claim_19 : claim_19 := by
  refine ⟨1, by norm_num, fun ε c₀ hε hc₀ => ?_⟩
  obtain ⟨N₀, hN₀1, hthresh⟩ := exists_capSet_threshold ε c₀ hε hc₀
  have hN₀pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (show 0 < N₀ by omega)
  let cΔ : ℝ := ((3 : ℝ) ^ N₀)⁻¹
  let p : RobustParams := {
    c₁ := ((N₀ : ℝ) ^ 3)⁻¹
    C₁ := (3 : ℝ) ^ N₀
    c₂ := ((N₀ : ℝ) ^ 7)⁻¹
    C₃ := ((3 : ℝ) ^ N₀) ^ 8
    C₄ := 16 * ((3 : ℝ) ^ N₀) ^ 3
    hc₁ := by positivity
    hC₁ := by positivity
    hc₂ := by positivity
    hC₃ := by positivity
    hC₄ := by positivity
  }
  refine ⟨cΔ, p, by positivity, ?_⟩
  intro N hN A hA _ hdens
  by_cases hge : N₀ ≤ N
  · exact absurd hdens (hthresh N hge A hA)
  · have hlt : N < N₀ := by omega
    have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hApos : 0 < A.card := by
      by_contra h0
      have hcard0 : A.card = 0 := by omega
      rw [hcard0, Nat.cast_zero, zero_div] at hdens
      have hpos_lhs : (0 : ℝ) < c₀ / (N : ℝ) ^ (1 + ε) := by positivity
      linarith
    obtain ⟨x₀, _, _, hx₀mem⟩ := exists_spectrum_mem_of_lt hN hlt A hA hApos
    set Δ : Finset (Fin N → ZMod 3) := spectrumSet A cΔ
    have hΔpos : (1 : ℝ) ≤ (Δ.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨x₀, hx₀mem⟩
    have hΔle : (Δ.card : ℝ) ≤ (3 : ℝ) ^ N₀ := by
      have h1 : Δ.card ≤ 3 ^ N := by
        calc
          Δ.card ≤ (Finset.univ : Finset (Fin N → ZMod 3)).card :=
            Finset.card_le_card (Finset.subset_univ _)
          _ = 3 ^ N := by simp [Fintype.card_pi, Fintype.card_fin, ZMod.card]
      have h2 : (3 : ℝ) ^ N ≤ (3 : ℝ) ^ N₀ := pow_le_pow_right₀ (by norm_num) (by omega)
      exact le_trans (by exact_mod_cast h1) h2
    refine ⟨Δ, Finset.Subset.refl Δ, spectrumSet_symmetric A cΔ, ?_, ?_, ?_, ?_, ?_⟩
    · have hNle : (N : ℝ) ^ 3 ≤ (N₀ : ℝ) ^ 3 := by gcongr
      have h1 : p.c₁ * (N : ℝ) ^ 3 ≤ 1 := by
        dsimp only [p]
        rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (N₀ : ℝ) ^ 3)]
        linarith
      exact le_trans h1 hΔpos
    · have hpow1 : (1 : ℝ) ≤ (N : ℝ) ^ (3 + 1 * ε) := Real.one_le_rpow hNge1 (by linarith)
      dsimp only [p]
      nlinarith [show (0 : ℝ) ≤ (3 : ℝ) ^ N₀ by positivity]
    · intro Δ' _ _ h35
      have hΔ'pos : (1 : ℝ) ≤ (Δ'.card : ℝ) := by
        have hpos : (0 : ℝ) < (Δ'.card : ℝ) := by linarith
        have hnat : 1 ≤ Δ'.card := by
          by_contra h0
          have hc0 : Δ'.card = 0 := by omega
          rw [hc0, Nat.cast_zero] at hpos
          linarith
        exact_mod_cast hnat
      have hNpow : (N : ℝ) ^ (7 - 1 * ε) ≤ (N₀ : ℝ) ^ 7 := by
        have h1 : (N : ℝ) ^ (7 - 1 * ε) ≤ (N : ℝ) ^ (7 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
        rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
        have h2 : (N : ℝ) ^ 7 ≤ (N₀ : ℝ) ^ 7 := by gcongr
        exact le_trans h1 h2
      have hlo : p.c₂ * (N : ℝ) ^ (7 - 1 * ε) ≤ 1 := by
        dsimp only [p]
        rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (N₀ : ℝ) ^ 7)]
        linarith
      have hE : (1 : ℝ) ≤ (additiveEnergy 2 Δ' : ℝ) := by
        have hsq := additiveEnergy_two_ge_sq Δ'
        nlinarith
      exact le_trans hlo hE
    · have h1 := additiveEnergy_four_le_pow Δ
      have h2 : ((3 : ℝ) ^ N) ^ 8 ≤ ((3 : ℝ) ^ N₀) ^ 8 := by
        have h3 : (3 : ℝ) ^ N ≤ (3 : ℝ) ^ N₀ := pow_le_pow_right₀ (by norm_num) (by omega)
        gcongr
      have hpow1 : (1 : ℝ) ≤ (N : ℝ) ^ (15 + 1 * ε) := Real.one_le_rpow hNge1 (by linarith)
      dsimp only [p]
      nlinarith [show (0 : ℝ) ≤ ((3 : ℝ) ^ N₀) ^ 8 by positivity]
    · intro a _
      have h1 := signedQuadsWith_le_pow Δ a
      have h2 : 16 * ((3 : ℝ) ^ N) ^ 3 ≤ 16 * ((3 : ℝ) ^ N₀) ^ 3 := by
        have h3 : (3 : ℝ) ^ N ≤ (3 : ℝ) ^ N₀ := pow_le_pow_right₀ (by norm_num) (by omega)
        gcongr
      have hpow1 : (1 : ℝ) ≤ (N : ℝ) ^ (4 + 1 * ε) := Real.one_le_rpow hNge1 (by linarith)
      dsimp only [p]
      nlinarith [show (0 : ℝ) ≤ 16 * ((3 : ℝ) ^ N₀) ^ 3 by positivity]

/-! Proof of claim_8 (Theorem 7.1) -/

theorem prove_claim_8 : claim_8 := by
  refine ⟨fun t => t, fun t ht => ht.1, ?_, fun c₀ hc₀ => ?_⟩
  · exact Filter.tendsto_id.mono_left nhdsWithin_le_nhds
  · obtain ⟨N₀, hN₀1, hthresh⟩ := exists_capSet_threshold 1 c₀ (by norm_num) hc₀
    have hN₀pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (show 0 < N₀ by omega)
    let cΔ : ℝ := ((3 : ℝ) ^ N₀)⁻¹
    let c_Λ : ℝ := ((N₀ : ℝ) ^ 2)⁻¹
    let c_H : ℝ := (N₀ : ℝ)⁻¹
    refine ⟨cΔ, 1, c_Λ, c_H, 1, by positivity, by norm_num, by positivity, by positivity, by norm_num, ?_⟩
    intro ε hε hε1 N hN A hA _ hdens
    have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    by_cases hge : N₀ ≤ N
    · have hdens1 : c₀ / (N : ℝ) ^ (1 + (1 : ℝ)) ≤ (A.card : ℝ) / (3 : ℝ) ^ N := by
        have hpow : (N : ℝ) ^ (1 + ε) ≤ (N : ℝ) ^ (1 + (1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
        have hdiv : c₀ / (N : ℝ) ^ (1 + (1 : ℝ)) ≤ c₀ / (N : ℝ) ^ (1 + ε) := by
          gcongr
        exact le_trans hdiv hdens
      exact absurd hdens1 (hthresh N hge A hA)
    · have hlt : N < N₀ := by omega
      have hApos : 0 < A.card := by
        by_contra h0
        have hcard0 : A.card = 0 := by omega
        rw [hcard0, Nat.cast_zero, zero_div] at hdens
        have hpos_lhs : (0 : ℝ) < c₀ / (N : ℝ) ^ (1 + ε) := by positivity
        linarith
      obtain ⟨x₀, hx₀ne, _, hx₀mem⟩ := exists_spectrum_mem_of_lt hN hlt A hA hApos
      refine ⟨⊥, {x₀}, fun _ => {0}, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [finrank_bot, Nat.cast_zero, one_mul]
        positivity
      · change ((N₀ : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ (2 - ε) ≤ (({x₀} : Finset (Fin N → ZMod 3)).card : ℝ)
        simp only [Finset.card_singleton, Nat.cast_one]
        have h1 : (N : ℝ) ^ (2 - ε) ≤ (N : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
        have h2 : (N : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 := by gcongr
        rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (N₀ : ℝ) ^ 2), mul_one]
        exact le_trans h1 h2
      · intro l hl
        have hle : l = x₀ := Finset.mem_singleton.mp hl
        subst hle
        refine ⟨fun h hh => by rw [Finset.mem_singleton.mp hh]; exact Submodule.zero_mem _, ?_, ?_⟩
        · simp only [Finset.card_singleton, Nat.cast_one]
          have h1 : (N : ℝ) ^ (1 - ε) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
          rw [Real.rpow_one] at h1
          have h2 : (N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (le_of_lt hlt)
          dsimp only [c_H]
          rw [inv_mul_le_iff₀ hN₀pos]
          linarith
        · intro y hy
          simp only [translateSet, Finset.image_singleton, add_zero, Finset.mem_singleton] at hy
          rw [hy]
          exact hx₀mem
      · intro l₁ hl₁ l₂ hl₂ hne
        rw [Finset.mem_singleton.mp hl₁, Finset.mem_singleton.mp hl₂] at hne
        exact absurd rfl hne
      · intro W
        by_cases hdim0 : Module.finrank (ZMod 3) W = 0
        · have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hdim0
          have hempty : ({x₀} : Finset (Fin N → ZMod 3)).filter (· ∈ W) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro y hy
            rw [Finset.mem_filter, Finset.mem_singleton] at hy
            rw [hy.1, hWbot, Submodule.mem_bot] at hy
            exact hx₀ne hy.2
          rw [hempty, Finset.card_empty, Nat.cast_zero, hdim0, Nat.cast_zero]
          simp
        · have hdim1 : (1 : ℝ) ≤ (Module.finrank (ZMod 3) W : ℝ) := by
            exact_mod_cast (show 1 ≤ Module.finrank (ZMod 3) W by omega)
          have hcard1 : (({x₀} : Finset (Fin N → ZMod 3)).filter (· ∈ W)).card ≤ 1 := by
            calc
              (({x₀} : Finset (Fin N → ZMod 3)).filter (· ∈ W)).card
                  ≤ ({x₀} : Finset (Fin N → ZMod 3)).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = 1 := Finset.card_singleton _
          have hcard1r : ((({x₀} : Finset (Fin N → ZMod 3)).filter (· ∈ W)).card : ℝ) ≤ 1 := by
            exact_mod_cast hcard1
          have hpow1 : (1 : ℝ) ≤ (N : ℝ) ^ ε := Real.one_le_rpow hNge1 (le_of_lt hε)
          nlinarith

/-- Lemma 5.6 (as printed): A set S of size d and nullity k has E_{2m}(S) ≲ C_m k^{2m}. -/
def claim_27 : Prop :=
  ∀ (m : ℕ), 1 ≤ m →
    ∃ (C : ℝ), 0 < C ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (S : Finset (Fin N → ZMod 3)) (d k : ℕ),
        S.card = d →
        Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (S : Set (Fin N → ZMod 3))) + k = d →
        (additiveEnergy m S : ℝ) ≤ C * (k : ℝ) ^ (2 * m)

/-! Refutation of claim_27 (Lemma 5.6) -/

lemma additiveEnergy_ge_card_pow {N : ℕ} (m : ℕ) (S : Finset (Fin N → ZMod 3)) :
    S.card ^ m ≤ additiveEnergy m S := by
  classical
  unfold additiveEnergy
  let diag : (Fin m → S) ↪ (Fin m → S) × (Fin m → S) :=
    ⟨fun t => (t, t), fun _ _ h => (Prod.mk.inj h).1⟩
  have hsub : (Finset.univ : Finset (Fin m → S)).map diag ⊆
      Finset.univ.filter (fun tup : (Fin m → S) × (Fin m → S) =>
        ∑ i : Fin m, (tup.1 i).1 = ∑ i : Fin m, (tup.2 i).1) := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨t, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hcard : ((Finset.univ : Finset (Fin m → S)).map diag).card = S.card ^ m := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  calc
    S.card ^ m = ((Finset.univ : Finset (Fin m → S)).map diag).card := hcard.symm
    _ ≤ (Finset.univ.filter (fun tup : (Fin m → S) × (Fin m → S) =>
          ∑ i : Fin m, (tup.1 i).1 = ∑ i : Fin m, (tup.2 i).1)).card :=
      Finset.card_le_card hsub

theorem refute_claim_27 : ¬ claim_27 := by
  intro hclaim
  obtain ⟨C, hCpos, hbound⟩ := hclaim 4 (by omega)
  let N : ℕ := max (Nat.ceil C + 1) 2
  have hNge2 : 2 ≤ N := le_max_right _ _
  have hNge1 : 1 ≤ N := by omega
  have hNgtC : C < (N : ℝ) := by
    have h1 : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
    have h2 : Nat.ceil C + 1 ≤ N := le_max_left _ _
    have h2r : (Nat.ceil C : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h2
    linarith
  let e : Fin N → (Fin N → ZMod 3) := fun i => Pi.single i (1 : ZMod 3)
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have hval := congrArg Fin.val h
    simp [i0, i1] at hval
  let v0 : Fin N → ZMod 3 := e i0 + e i1
  let S : Finset (Fin N → ZMod 3) := insert v0 (Finset.univ.image e)
  have he_inj : Function.Injective e := by
    intro a b hab
    by_contra hne
    have hval : e a a = e b a := congrFun hab a
    have hba : a ≠ b := hne
    simp only [e, Pi.single_apply, if_pos rfl, if_neg hba] at hval
    exact one_ne_zero hval
  have hv0_not_mem : v0 ∉ Finset.univ.image e := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    by_cases h0 : i = i0
    · subst h0
      have hval : e i0 i1 = v0 i1 := congrFun hi i1
      simp only [v0, Pi.add_apply, e, Pi.single_apply, if_pos rfl, if_neg (Ne.symm hi01),
        zero_add] at hval
      exact zero_ne_one hval
    · have hval : e i i0 = v0 i0 := congrFun hi i0
      have h0' : i0 ≠ i := Ne.symm h0
      simp only [v0, Pi.add_apply, e, Pi.single_apply, if_pos rfl, if_neg hi01,
        if_neg h0', add_zero] at hval
      exact zero_ne_one hval
  have hScard : S.card = N + 1 := by
    rw [Finset.card_insert_of_notMem hv0_not_mem, Finset.card_image_of_injective _ he_inj,
      Finset.card_univ, Fintype.card_fin]
  have hspan_top : Submodule.span (ZMod 3) (S : Set (Fin N → ZMod 3)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ i : Fin N, x i • e i := by
      ext j
      simp [e, Finset.sum_apply, Pi.single_apply]
    rw [hx]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ?_
    exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem e (Finset.mem_univ i)))
  have hfinrank : Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (S : Set (Fin N → ZMod 3))) = N := by
    rw [hspan_top, finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hnull : Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (S : Set (Fin N → ZMod 3))) + 1 = N + 1 := by
    omega
  have hle := hbound N hNge1 S (N + 1) 1 hScard hnull
  have hge_nat : N + 1 ≤ additiveEnergy 4 S := by
    have h1 : N + 1 ≤ (N + 1) ^ 4 := Nat.le_self_pow (by omega : 4 ≠ 0) (N + 1)
    have h2 : (N + 1) ^ 4 ≤ additiveEnergy 4 S := by
      simpa [hScard] using additiveEnergy_ge_card_pow 4 S
    exact le_trans h1 h2
  have hge : (N : ℝ) + 1 ≤ (additiveEnergy 4 S : ℝ) := by exact_mod_cast hge_nat
  have hrhs : C * ((1 : ℕ) : ℝ) ^ (2 * 4) = C := by norm_num
  linarith

end Audit.A3490
