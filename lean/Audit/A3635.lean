import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.GCongr
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Nat.ModEq

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3635

open Finset
open scoped Classical
abbrev EFV := Finset ℕ
abbrev EFH := Finset EFV
def onV (V : EFV) (H : EFH) := ∀ e ∈ H, e ⊆ V
def linearH (H : EFH) := ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card ≤ 1
def graphH (V : EFV) (H : EFH) := onV V H ∧ ∀ e ∈ H, e.card = 2
def matchH (H : EFH) := ∀ e ∈ H, ∀ f ∈ H, e ≠ f → Disjoint e f
def degE (H : EFH) (v : ℕ) := (H.filter (v ∈ ·)).card
def validH (H : EFH) (c : EFV → ℕ) :=
  ∀ e ∈ H, ∀ f ∈ H, e ≠ f → ¬ Disjoint e f → c e ≠ c f
def palH (H : EFH) (c : EFV → ℕ) (k : ℕ) := validH H c ∧ ∀ e ∈ H, c e < k
def colorH (H : EFH) (k : ℕ) := ∃ c, palH H c k
def boundH (H : EFH) (x : ℝ) := ∃ k : ℕ, (k : ℝ) ≤ x ∧ colorH H k
def sharpH (H : EFH) (k : ℕ) := colorH H k ∧ ∀ j, colorH H j → k ≤ j
def doubleH (H : EFH) (k : ℕ) :=
  ∃ c, palH H c k ∧ ∀ i, (H.filter fun e => c e = i).card ≤ 2
def boundD (V : EFV) (H : EFH) (d : ℕ) := ∀ v ∈ V, degE H v ≤ d
def winH (n : ℕ) (δ : ℝ) (e : EFV) :=
  (1-δ)*Real.sqrt n ≤ e.card ∧ (e.card : ℝ) ≤ (1+δ)*Real.sqrt n
def nbrE (H : EFH) (e : EFV) := H.filter fun f => f ≠ e ∧ ¬ Disjoint e f
def useEF (V : EFV) (H : EFH) (e f : EFV) :=
  e ≠ f ∧ ¬ Disjoint e f ∧ (nbrE H e ∩ nbrE H f).card + 2 ≤ V.card
def posUnit (a : ℝ) := 0 < a ∧ a ≤ 1
def tierE (F : ℝ → ℝ) :=
  (∀ x, posUnit x → posUnit (F x)) ∧ ∀ a b, posUnit a → posUnit b → a ≤ b → F a ≤ F b
def lessE (F : ℝ → ℝ) (a b : ℝ) := posUnit a ∧ posUnit b ∧ a ≤ F b
def claim_1 : Prop := ∃ N : ℕ, ∀ V : EFV, N ≤ V.card → ∀ H, onV V H → linearH H → colorH H V.card
def claim_2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (N : ℕ) (σ : ℝ), 0 < N ∧ 0 < σ ∧
  ∀ V : EFV, N ≤ V.card → ∀ H, onV V H → linearH H →
    (∀ v ∈ V, (degE H v : ℝ) ≤ (1-δ)*V.card) →
    ((H.filter (winH V.card δ)).card : ℝ) ≤ (1-3*δ)*V.card →
    boundH H ((1-σ)*V.card)
def claim_3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : ℝ), 0 < N ∧ 0 < η ∧
  ∀ V : EFV, N ≤ V.card → ∀ H, onV V H → linearH H →
    (∀ v ∈ V, (degE H v : ℝ) ≤ η*V.card) →
    (¬ ∃ e ∈ H, η*Real.sqrt V.card < e.card ∧ (e.card : ℝ) < Real.sqrt V.card/η) →
    boundH H (ε*V.card)
def claim_8 : Prop :=
  ∀ V G D, graphH V G → boundD V G D →
    colorH G (D+1) ∧ ((V.filter fun v => degE G v = D).card ≤ 2 → colorH G D)
def claim_9 : Prop :=
  ∃ F, tierE F ∧ ∀ (D₀ : ℕ) (D : ℝ) (r : ℕ) (α : ℝ), lessE F (1/D₀) α → lessE F (1/D₀) (1/r) →
    α < 1 → 1/(r:ℝ) < 1 → D₀ ≤ D → ∀ V H, onV V H → linearH H → (∀ v ∈ V, (degE H v:ℝ) ≤ D) →
    (∀ e ∈ H, e.card ≤ r) → ∀ (C : EFV) (ban : EFV → EFV), (1+α)*D ≤ C.card →
    (∀ e ∈ H, ban e ⊆ C ∧ ((ban e).card : ℝ) ≤ α*D/2) →
    ∃ c, validH H c ∧ ∀ e ∈ H, c e ∈ C ∧ c e ∉ ban e
def claim_11 : Prop :=
  ∃ F, tierE F ∧ ∀ (N : ℕ) (δ : ℝ), lessE F (1/N) δ → lessE F δ 1 →
    ∀ V : EFV, N ≤ V.card → ∀ H, onV V H → linearH H →
    (∀ e ∈ H, (1-δ)*Real.sqrt V.card ≤ e.card) → doubleH H V.card
def claim_12 : Prop :=
  ∀ V H, onV V H → linearH H →
    (∃ t : ℕ, t + V.card = H.card ∧ ∃ a b : Fin t → EFV,
       Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧
       ∀ i, a i ∈ H ∧ b i ∈ H ∧ Disjoint (a i) (b i)) → doubleH H V.card
def claim_13 : Prop :=
  ∀ V H, onV V H → linearH H → ∀ t : ℕ, t = H.card - V.card →
    ∀ f : Fin t → Bool → EFV, (∀ i b, f i b ∈ H) →
    Function.Injective (Function.uncurry f) →
    (∀ i j b d, (i,b) ≠ (j,d) → ¬ Disjoint (f i b) (f j d)) →
    (∀ i, useEF V H (f i false) (f i true)) → doubleH H V.card
def claim_14 : Prop :=
  ∀ V H, onV V H → linearH H → ∀ A B : EFH, Disjoint A B → A ∪ B = H →
    4*(A.card+B.card) ≤ A.card+4*V.card →
    (∀ e ∈ A, ∀ f ∈ A, e ≠ f → ¬ Disjoint e f → useEF V H e f) →
    doubleH H V.card
def rgE (n k : ℕ) := k^2+2 ≤ n+k ∧ n ≤ k^2+k+1
def claim_18 : Prop :=
  ∀ (a b τ : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ τ → ∀ V H, onV V H → linearH H →
    (∀ g ∈ H, 1+b ≤ g.card) → ∀ e ∈ H, let r : ℝ := e.card
    ∀ X Y : EFH, X ⊆ nbrE H e → Y ⊆ nbrE H e →
    (∀ f ∈ X, (1+a)*r ≤ f.card) →
    (∀ f ∈ Y, (f.card : ℝ) < (1+a)*r ∧ r/(1+b) ≤ f.card) →
    1+b < r →
    ((1+a)*X.card + Y.card/(1+b) ≤ V.card + (1+b)*V.card/(r-1-b)) ∧
    ((1-τ)*V.card ≤ (X.card:ℝ)+Y.card → 0 < a →
     (X.card : ℝ) ≤ (τ+(1+b)*(1+b*r)/(r-1-b))*V.card/a)
def nEdges (G : EFH) (v : ℕ) : ℕ :=
  (G.filter fun e => ∀ u ∈ e, u ≠ v ∧ ({v,u} : EFV) ∈ G).card
def chromUpper (V : EFV) (G : EFH) (x : ℝ) : Prop :=
  ∃ (k : ℕ) (c : ℕ → ℕ), (k : ℝ) ≤ x ∧ (∀ v ∈ V, c v < k) ∧
    ∀ u ∈ V, ∀ v ∈ V, ({u,v} : EFV) ∈ G → c u ≠ c v
def claim_19 : Prop :=
  ∃ F, tierE F ∧ ∀ (Δ : ℝ) (ζ : ℝ), lessE F (1/Δ) ζ →
    ∀ V G, graphH V G → (∀ v ∈ V, (degE G v : ℝ) ≤ Δ) →
    (∀ v ∈ V, (nEdges G v : ℝ) ≤ (1-ζ)*(Δ*(Δ-1)/2)) →
    chromUpper V G ((1-ζ/(Real.exp 1)^6)*Δ)
def claim_20 : Prop :=
  ∃ F, tierE F ∧ ∀ (N r : ℕ) (a ζ : ℝ), lessE F (1/N) a → lessE F (1/r) a →
    lessE F a ζ → ζ < 1 → ∀ V : EFV, N ≤ V.card → (r : ℝ) ≤ (1-ζ)*Real.sqrt V.card →
    ∀ H, onV V H → linearH H → (∀ e ∈ H, r ≤ e.card ∧ (e.card : ℝ) ≤ (1+a)*r) →
    boundH H ((1-ζ/500)*V.card)
def literalBefore21 : Prop :=
  ∃ F, tierE F ∧ ∀ ζ K : ℝ, lessE F ζ 1 → lessE F (1/K) 1 →
    ∀ (Δ : ℝ), 0 ≤ Δ → ∀ V G, graphH V G → (∀ v ∈ V, (degE G v : ℝ) ≤ Δ) →
    (∀ v ∈ V, (nEdges G v : ℝ) ≤ ζ*Δ^2) →
    chromUpper V G (K*Δ/Real.log (1/ζ))
def claim_22 : Prop :=
  ∃ F, tierE F ∧ ∀ (N : ℕ) (η a ε : ℝ), lessE F (1/N) η → lessE F η a →
    lessE F η ε → a < 1 → ε < 1 → ∀ V : EFV, N ≤ V.card →
    ∀ H, onV V H → linearH H →
    (∀ e ∈ H, 1/η ≤ e.card ∧ (e.card : ℝ) ≤ η*Real.sqrt V.card) →
    (∀ e ∈ H, ∀ f ∈ H, a*f.card ≤ e.card) → boundH H (ε*V.card)
def claim_56 : Prop :=
  ∀ V : EFV, 0 < V.card → (∀ H, onV V H → linearH H → colorH H V.card) →
    ∀ H, onV V H → linearH H → ∃ M ⊆ H, matchH M ∧ H.card ≤ M.card * V.card
def lineH (H : EFH) (e f : EFV) := e ∈ H ∧ f ∈ H ∧ e ≠ f ∧ ¬ Disjoint e f
def claim_67 : Prop :=
  ∀ H k, colorH H k ↔ ∃ c : EFV → ℕ, (∀ e ∈ H, c e < k) ∧ ∀ e f, lineH H e f → c e ≠ c f
def claim_70 : Prop :=
  ∀ V H, onV V H → linearH H → ∀ r₁ r₀ : ℕ, r₁ ≤ r₀ →
    let S := H.filter fun e => e.card ≤ r₁
    let M := H.filter fun e => r₁ < e.card ∧ e.card ≤ r₀
    let L := H.filter fun e => r₀ < e.card
    (S ∪ M ∪ L = H) ∧ Disjoint S M ∧ Disjoint M L ∧ Disjoint S L
def claim_72 : Prop :=
  ∀ (I : Finset ℕ) (g : ℕ → EFV) (k : ℕ) (c : ℕ → ℕ), (∀ i ∈ I, c i < k) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ Disjoint (g i) (g j) → c i ≠ c j) →
    ∀ b : ℤ, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (c i : ℤ) = b → (c j : ℤ) = b → Disjoint (g i) (g j)
def linearM (I : Finset ℕ) (g : ℕ → EFV) :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (g i ∩ g j).card ≤ 1
def claim_73 : Prop :=
  ∀ I g, linearM I g → ∀ i ∈ I, ∀ j ∈ I, 2 ≤ (g i).card → g i = g j → i = j
def claim_74 : Prop :=
  ∀ V : EFV, 2 ≤ V.card → ∀ I g, linearM I g → (∀ i ∈ I, g i ⊆ V) →
    ∀ W ⊆ I, (∑ i ∈ W, ((g i).card.choose 2 : ℝ)) / (V.card.choose 2 : ℝ) ≤ 1
/- §5, p.10, (5.1). Quantify over the whole of ℕ, including the
   competitor 0. The separate n≥2 statement below covers the large n use. -/
def claim_76 : Prop :=
  ∃ F, tierE F ∧ ∀ (N n k : ℕ) (δ : ℝ), lessE F (1/N) δ → lessE F δ 1 →
    N ≤ n → n ≤ k^2+k+1 →
    (∀ i : ℕ, i < k → i^2+i+1 < n) → rgE n k

def unboundedRange76 : Prop :=
  ∀ n k : ℕ, n ≤ k^2+k+1 →
    (∀ i : ℕ, i < k → i^2+i+1 < n) → rgE n k
def claim_77 : Prop :=
  ∀ n k : ℕ, rgE n k → Real.sqrt n - 1 ≤ k ∧ (k : ℝ) ≤ Real.sqrt n + 1

theorem prove_claim_67 : claim_67 := by
  intro H k
  constructor
  · rintro ⟨c,h,p⟩
    exact ⟨c,p,fun e f h' => h e h'.1 f h'.2.1 h'.2.2.1 h'.2.2.2⟩
  · rintro ⟨c,p,h⟩
    exact ⟨c,fun e he f hf ne hi => h e f ⟨he,hf,ne,hi⟩,p⟩

theorem prove_claim_70 : claim_70 := by
  intro V H _ _ a b h
  dsimp only
  refine ⟨?_,disjoint_left.mpr ?_,disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
  · ext x
    simp only [mem_union,mem_filter]
    by_cases hx : x ∈ H
    · simp only [hx,true_and,iff_true]
      omega
    · simp [hx]
  all_goals
    intro e he hf
    simp only [mem_filter] at he hf
    omega

theorem prove_claim_72 : claim_72 := by
  intro I g k c _ ok b i hi j hj ne a h
  by_contra bad
  exact ok i hi j hj ne bad (by omega)

theorem prove_claim_73 : claim_73 := by
  intro I g h i hi j hj big eq
  by_contra ne
  have a := h i hi j hj ne
  rw [← eq, inter_self] at a
  omega

theorem prove_claim_74 : claim_74 := by
  intro V hn I g hl sub W hw
  have disj : ∀ i ∈ W, ∀ j ∈ W, i ≠ j →
      Disjoint ((g i).powersetCard 2) ((g j).powersetCard 2) := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨si,hs⟩ := mem_powersetCard.mp hp
    obtain ⟨sj,_⟩ := mem_powersetCard.mp hq
    have := card_le_card (subset_inter si sj)
    have := hl i (hw hi) j (hw hj) ne
    omega
  have ss : W.biUnion (fun i => (g i).powersetCard 2) ⊆ V.powersetCard 2 := by
    intro p hp
    obtain ⟨i,hi,hh⟩ := mem_biUnion.mp hp
    obtain ⟨s,t⟩ := mem_powersetCard.mp hh
    exact mem_powersetCard.mpr ⟨s.trans (sub i (hw hi)),t⟩
  have cc := card_le_card ss
  rw [card_biUnion (by exact fun i hi j hj ne => disj i hi j hj ne)] at cc
  simp only [card_powersetCard] at cc
  rw [div_le_iff₀ (by exact_mod_cast Nat.choose_pos hn : (0:ℝ) < V.card.choose 2),one_mul]
  exact_mod_cast cc

lemma smallRangeException76 : ¬ unboundedRange76 := by
  intro h
  have hb := h 1 0 (by decide) (fun i hi => (Nat.not_lt_zero _ hi).elim)
  norm_num [rgE] at hb

theorem range76_large (n k : ℕ) (hn : 2 ≤ n) (hk : n ≤ k^2+k+1)
    (h : ∀ i : ℕ, i < k → i^2+i+1 < n) : rgE n k := by
  refine ⟨?_,hk⟩
  cases k with
  | zero => norm_num at hk; omega
  | succ j => nlinarith [h j (Nat.lt_succ_self j)]

theorem prove_claim_76 : claim_76 := by
  refine ⟨fun _ => 1 / 2, ⟨?_,?_⟩,?_⟩
  · intro x _
    norm_num [posUnit]
  · intro a b _ _ _
    exact le_rfl
  · intro N n k δ hN _ hn hk hmin
    have hpos := hN.1.1
    have hsize : (1 : ℝ) / N ≤ 1 / 2 := hN.2.2
    have hlarge : 2 ≤ N := by
      by_contra! h
      rcases (show N = 0 ∨ N = 1 by omega) with hz | hu
      · norm_num [hz] at hpos
      · norm_num [hu] at hsize
    exact range76_large n k (le_trans hlarge hn) hk hmin

theorem range76_positive_convention :
    ¬ ∀ n k : ℕ, 0 < n → 0 < k → n ≤ k^2+k+1 →
       (∀ i : ℕ, 0 < i → i < k → i^2+i+1 < n) → rgE n k := by
  intro h
  have hb := h 1 1 (by decide) (by decide) (by decide) (by intro i h1 h2; omega)
  norm_num [rgE] at hb

theorem prove_claim_77 : claim_77 := by
  rintro n k ⟨a,b⟩
  have h : (k:ℝ)^2+2 ≤ n+(k:ℝ) := by exact_mod_cast a
  have h' : (n:ℝ) ≤ (k:ℝ)^2+k+1 := by exact_mod_cast b
  have sn := Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
  have sk := Real.sqrt_nonneg (n:ℝ)
  have nk : (0:ℝ) ≤ k := by positivity
  constructor
  · by_contra! bad
    nlinarith [mul_pos (show 0 < Real.sqrt n - 1 - k by linarith) (show 0 < Real.sqrt n + 1 + k by positivity)]
  · by_contra! bad
    nlinarith [mul_pos (show 0 < (k:ℝ) - 1 - Real.sqrt n by linarith) (show 0 < (k:ℝ) - 1 + Real.sqrt n by linarith)]

theorem oldRefutation21 : ¬ literalBefore21 := by
  rintro ⟨F,hF,h⟩
  have u : posUnit 1 := ⟨zero_lt_one,le_rfl⟩
  obtain ⟨p,q⟩ := hF.1 1 u
  let K : ℝ := 1 / F 1
  have hk : 0 < K := by unfold K; positivity
  let ζ := min (F 1) (Real.exp (-(K+1)))
  have l : 0 < ζ := lt_min p (Real.exp_pos _)
  have b : ζ ≤ F 1 := min_le_left _ _
  have z : lessE F ζ 1 := ⟨⟨l,b.trans q⟩,u,b⟩
  have g : lessE F (1/K) 1 := by
    rw [show 1/K = F 1 by simp [K]]
    exact ⟨⟨p,q⟩,u,le_rfl⟩
  let V : EFV := {0,1}
  let G : EFH := {V}
  have hg : graphH V G := by
    simp [graphH,onV,G,V]
  have hd : ∀ v ∈ V, (degE G v : ℝ) ≤ 1 := by
    intro v hv
    have a := card_filter_le G (fun e : EFV => v ∈ e)
    rw [show G.card = 1 by simp [G]] at a
    exact_mod_cast a
  have hs : ∀ v ∈ V, (nEdges G v : ℝ) ≤ ζ*(1:ℝ)^2 := by
    intro v hv
    have hx : nEdges G v = 0 := by
      simp only [nEdges,G,card_eq_zero,filter_eq_empty_iff,mem_singleton]
      intro e he he'
      subst e
      exact (he' v hv).1 rfl
    rw [hx]
    simpa using l.le
  obtain ⟨k,c,kl,hc,_⟩ := h ζ K z g 1 zero_le_one V G hg hd hs
  have km : (1:ℝ) ≤ k := by
    have : 1 ≤ k := Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt (hc 0 (by simp [V])))
    exact_mod_cast this
  have lt : K < Real.log (1/ζ) := by
    have a := Real.log_le_log l (show ζ ≤ Real.exp (-(K+1)) from min_le_right _ _)
    rw [Real.log_exp] at a
    rw [one_div,Real.log_inv]
    linarith
  have := (le_div_iff₀ (hk.trans lt)).mp (km.trans kl)
  linarith

theorem prove_claim_56 : claim_56 := by
  intro V pos efl H hv hl
  obtain ⟨c,hc,hk⟩ := efl H hv hl
  let C := fun i => H.filter fun e => c e = i
  have ex : ∃ i ∈ range V.card, ∀ j ∈ range V.card, (C j).card ≤ (C i).card :=
    exists_max_image (range V.card) (fun i => (C i).card) (nonempty_range_iff.mpr pos.ne')
  obtain ⟨i,_,mx⟩ := ex
  refine ⟨C i,filter_subset _ _,?_,?_⟩
  · intro e he f hf ne
    obtain ⟨u,s⟩ := mem_filter.mp he
    obtain ⟨v,t⟩ := mem_filter.mp hf
    by_contra bad
    exact hc e u f v ne bad (s.trans t.symm)
  · have sub : H ⊆ (range V.card).biUnion C :=
      fun e he => mem_biUnion.mpr ⟨c e,mem_range.mpr (hk e he),mem_filter.mpr ⟨he,rfl⟩⟩
    calc
      _ ≤ _ := card_le_card sub
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _ ∈ range V.card, (C i).card := sum_le_sum mx
      _ = _ := by simp [Nat.mul_comm]


def segH (G : EFH) (S T : EFV) := ((S ×ˢ T).filter fun e => ({e.1,e.2} : EFV) ∈ G).card
def cutsE (V : EFV) (ξ : ℝ) (S T : EFV) :=
  S ⊆ V ∧ T ⊆ V ∧ Disjoint S T ∧ ξ*V.card ≤ S.card ∧ ξ*V.card ≤ T.card
def upRegH (V : EFV) (G R : EFH) (ρ ξ : ℝ) :=
  ∀ S T, cutsE V ξ S T → (segH R S T : ℝ) ≤ ρ*segH G S T + ξ*S.card*T.card
def lowRegH (V : EFV) (G R : EFH) (ρ ξ : ℝ) :=
  ∀ S T, cutsE V ξ S T → ρ*segH G S T - ξ*S.card*T.card ≤ (segH R S T : ℝ)
def upGraphH (V : EFV) (G : EFH) (ρ ξ : ℝ) :=
  ∀ S T, cutsE V ξ S T → (segH G S T : ℝ) ≤ (ρ+ξ)*S.card*T.card
def lowGraphH (V : EFV) (G : EFH) (ρ ξ : ℝ) :=
  ∀ S T, cutsE V ξ S T → (ρ-ξ)*S.card*T.card ≤ (segH G S T : ℝ)
def interiorE (x : ℝ) := 0 < x ∧ x < 1
def claim_26 : Prop :=
  ∀ (ρ ξ : ℝ), interiorE ρ → interiorE ξ → ∀ V G W H,
    graphH V G → graphH W H → W ⊆ V → H ⊆ G → ξ*V.card < W.card → upRegH V G H ρ ξ →
    upGraphH W H ρ (ξ*V.card/W.card)
def claim_79 : Prop :=
  ∀ (ρ ξ : ℝ), interiorE ρ → interiorE ξ → ∀ V G R, graphH V G → R ⊆ G → lowRegH V G R ρ ξ →
    ∀ (ρ' ξ' : ℝ), 0 < ρ' → ρ' < ρ → ξ < ξ' → ξ' < 1 → lowRegH V G R ρ' ξ'
def claim_39 : Prop :=
  ∀ (a ξ ρ : ℝ), interiorE a → interiorE ξ → interiorE ρ → ∀ V G, graphH V G →
    (∀ R ⊆ G, lowRegH V G R ρ ξ → ∀ R' ⊆ R, (∀ w ∈ V, (degE (R \ R') w : ℝ) ≤ a*V.card) →
      lowRegH V G R' ρ (ξ+Real.sqrt a)) ∧
    (lowGraphH V G ρ ξ → ∀ W H, graphH W H → V ⊆ W → G ⊆ H → (W.card : ℝ) ≤ (1+a*ξ)*V.card →
      lowGraphH W H (ρ*(1-a)^2) (ξ/(1-a)))
def degDiffE (V : EFV) (G : EFH) (m M : ℕ) :=
  (∀ v ∈ V, m ≤ degE G v ∧ degE G v ≤ M) ∧ (∃ v ∈ V, degE G v = m) ∧ (∃ v ∈ V, degE G v = M)
def regE (F : ℝ → ℝ) (N : ℕ) (η ε p : ℝ) :=
  lessE F (1/N) η ∧ lessE F (1/N) ε ∧ lessE F η p ∧ lessE F ε p ∧ p < 1
def claim_40 : Prop :=
  ∃ F, tierE F ∧ ∀ N η ε p, regE F N η ε p → ∀ V G m M, graphH V G → N ≤ V.card →
    lowGraphH V G p ε → degDiffE V G m M → (M:ℝ) - m ≤ η*V.card → Even V.card →
    (∃ w ∈ V, degE G w = m ∧ M - degE G w ≤ ∑ v ∈ V.erase w, (M - degE G v)) →
    sharpH G M
def claim_41 : Prop :=
  ∃ F, tierE F ∧ ∀ N η ε p, regE F N η ε p → ∀ V G m M, graphH V G → N ≤ V.card →
    lowGraphH V G p ε → degDiffE V G m M → (M:ℝ) - m ≤ η*V.card →
    M ≤ (V.filter fun v => degE G v < M).card → sharpH G M

theorem prove_claim_26 : claim_26 := by
  rintro ρ ξ ⟨hρ,_⟩ ⟨hξ,_⟩ V G W H _ _ sub _ h hw S T ⟨hs,ht,d,a,b⟩
  have pw : 0 < (W.card:ℝ) := lt_of_le_of_lt (by positivity) h
  rw [div_mul_cancel₀ _ pw.ne'] at a b
  have c := hw S T ⟨hs.trans sub,ht.trans sub,d,a,b⟩
  have g : (segH G S T : ℝ) ≤ (S.card : ℝ)*T.card := by
    have h0 := card_filter_le (S ×ˢ T) (fun e => ({e.1,e.2} : EFV) ∈ G)
    rw [card_product] at h0
    exact_mod_cast h0
  have h' : ξ ≤ ξ*V.card/W.card :=
    (le_div_iff₀ pw).2 (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card sub) hξ.le)
  nlinarith [mul_le_mul_of_nonneg_left g hρ.le,
    mul_le_mul_of_nonneg_right h' (show 0 ≤ (S.card : ℝ)*T.card by positivity)]

theorem prove_claim_79 : claim_79 := by
  rintro ρ ξ _ _ V G R _ _ h r x _ hr hx _ S T ⟨a,b,c,s,t⟩
  have m := mul_le_mul_of_nonneg_right hx.le (show (0 : ℝ) ≤ V.card by positivity)
  have g := h S T ⟨a,b,c,m.trans s,m.trans t⟩
  nlinarith [mul_le_mul_of_nonneg_right hr.le (show 0 ≤ (segH G S T:ℝ) by positivity),
    mul_le_mul_of_nonneg_right hx.le (show 0 ≤ (S.card : ℝ)*T.card by positivity)]


def pairsEF (e f : EFV) := (e ∩ f) ×ˢ (f \ e)
lemma pairsEF_count {V H} (hv : onV V H) (hl : linearH H) {e} (he : e ∈ H)
    {F : EFH} (sub : F ⊆ nbrE H e) :
    (∑ f ∈ F, ((f.card : ℝ)-1)) ≤ (e.card:ℝ)*V.card := by
  have ds : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → Disjoint (pairsEF e f) (pairsEF e g) := by
    intro f hf g hg ne
    have le := hl f (mem_filter.mp (sub hf)).1 g (mem_filter.mp (sub hg)).1 ne
    apply disjoint_left.mpr
    intro p a b
    simp only [pairsEF,mem_product,mem_inter,mem_sdiff] at a b
    have eq := card_le_one.mp le p.1 (mem_inter.mpr ⟨a.1.2,b.1.2⟩) p.2 (mem_inter.mpr ⟨a.2.1,b.2.1⟩)
    exact a.2.2 (eq ▸ a.1.1)
  have s : F.biUnion (pairsEF e) ⊆ e ×ˢ V := by
    intro p hp
    obtain ⟨f,hf,hh⟩ := mem_biUnion.mp hp
    obtain ⟨a,b⟩ := mem_product.mp hh
    exact mem_product.mpr ⟨(mem_inter.mp a).1,hv f (mem_filter.mp (sub hf)).1 (mem_sdiff.mp b).1⟩
  have k := card_le_card s
  rw [card_product,card_biUnion (show Set.PairwiseDisjoint (↑F : Set EFV) (pairsEF e) from ds)] at k
  refine le_trans (b := ∑ f ∈ F, ((pairsEF e f).card : ℝ)) (sum_le_sum ?_) (by exact_mod_cast k)
  intro f hf
  obtain ⟨hf',ne,nd⟩ := mem_filter.mp (sub hf)
  have p := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp nd)
  rw [inter_comm] at p
  have l := hl f hf' e he ne
  have one : (f ∩ e).card = 1 := by omega
  have con := card_sdiff_add_card_inter f e
  rw [pairsEF,card_product,inter_comm,one,one_mul]
  have heq : f.card = (f \ e).card + 1 := by omega
  rw [heq]
  push_cast
  linarith

lemma twoSizesEF {a b r n x y τ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1+b < r)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (bound : x*((1+a)*r-1)+y*(r/(1+b)-1) ≤ r*n) :
    ((1+a)*x + y/(1+b) ≤ n + (1+b)*n/(r-1-b)) ∧
    ((1-τ)*n ≤ x+y → 0 < a → x ≤ (τ+(1+b)*(1+b*r)/(r-1-b))*n/a) := by
  have hp : 0 < 1+b := by linarith
  have rp : 0 < r := by linarith
  have sp : 0 < r-1-b := by linarith
  have lo : r/(1+b) ≤ (1+a)*r := (div_le_iff₀ hp).2 (by
    nlinarith [mul_nonneg (show 0 ≤ (1+a)*r by positivity) hb])
  have k : (x+y)*(r/(1+b)-1) ≤ r*n := by
    nlinarith only [bound,mul_le_mul_of_nonneg_left lo hx]
  have c : x+y ≤ ((1+b)*n/(r-1-b))*r := by
    field_simp at k ⊢
    linarith only [k]
  have b₁ : (1+a)*x + y/(1+b) ≤ n + (1+b)*n/(r-1-b) := by
    apply le_of_mul_le_mul_right _ rp
    rw [add_mul,add_mul]
    rw [div_mul_eq_mul_div, mul_comm y r, ← div_mul_eq_mul_div, mul_comm (r/(1+b)) y]
    linarith only [bound,c]
  refine ⟨b₁,?_⟩
  intro many pa
  have t : (1-b)*y ≤ y/(1+b) := (le_div_iff₀ hp).2 (by nlinarith [mul_nonneg (sq_nonneg b) hy])
  apply (le_div_iff₀ pa).2
  rw [show (τ+(1+b)*(1+b*r)/(r-1-b))*n =
    τ*n+(1+b)*n/(r-1-b)+b*((1+b)*n/(r-1-b)*r) by ring]
  linarith only [t,b₁,many,mul_le_mul_of_nonneg_left (le_trans (show y ≤ x+y by linarith) c) hb]

theorem prove_claim_18 : claim_18 := by
  intro a b τ ha hb _ V H hv hl _ e he
  dsimp only
  intro X Y sx sy bx by' hr
  have d : Disjoint X Y := disjoint_left.mpr (fun f fx fy => not_lt.mpr (bx f fx) (by' f fy).1)
  have z := pairsEF_count hv hl he (union_subset sx sy)
  rw [sum_union d] at z
  apply twoSizesEF ha hb hr (by positivity) (by positivity)
  apply le_trans _ z
  have y : ∀ (A : EFH) (u : ℝ), (∀ f ∈ A, u ≤ f.card) →
      (A.card:ℝ)*(u-1) ≤ ∑ f ∈ A, ((f.card:ℝ)-1) := by
    intro A u h
    simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum (s := A) (f := fun _ => u-1) (g := fun f => (f.card:ℝ)-1)
      (fun f hf => by linarith [h f hf]))
  exact add_le_add (y X _ bx) (y Y _ (fun f hf => (by' f hf).2))


def priorH (H : EFH) (f : EFV → ℕ) (e : EFV) :=
  (nbrE H e).filter fun g => f g < f e
def szord (H : EFH) (f : EFV → ℕ) :=
  Set.InjOn f (↑H : Set EFV) ∧ ∀ e ∈ H, ∀ g ∈ H, g.card < e.card → f e < f g

lemma greedyEF {H : EFH} {f : EFV → ℕ} {m : ℕ}
    (inj : Set.InjOn f (↑H : Set EFV))
    (le : ∀ e ∈ H, (priorH H f e).card ≤ m) : colorH H (m+1) := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases t : H.Nonempty
    · obtain ⟨e,he,top⟩ := exists_max_image H f t
      have ee := erase_subset e H
      have lc : ∀ g ∈ H.erase e, (priorH (H.erase e) f g).card ≤ m := by
        intro g hg
        apply le_trans _ (le g (ee hg))
        apply card_le_card
        intro a ha
        simp only [priorH,nbrE,mem_filter] at ha ⊢
        exact ⟨⟨ee ha.1.1, ha.1.2⟩, ha.2⟩
      obtain ⟨c,ok,pal⟩ := ih (H.erase e) (erase_ssubset he) (inj.mono ee) lc
      have ex : ∃ i ∈ range (m+1), i ∉ (priorH H f e).image c := by
        by_contra! h
        have a := card_le_card (show range (m+1) ⊆ (priorH H f e).image c from fun i x => h i x)
        rw [card_range] at a
        exact Nat.not_succ_le_self m (a.trans (card_image_le.trans (le e he)))
      obtain ⟨i,hi,miss⟩ := ex
      have diff : ∀ g ∈ H, g ≠ e → ¬ Disjoint g e → i ≠ c g := by
        intro g hg ne d eq
        have lt := lt_of_le_of_ne (top g hg) (fun h => ne (inj hg he h))
        exact miss (mem_image.mpr ⟨g,mem_filter.mpr ⟨mem_filter.mpr ⟨hg,ne,fun w => d w.symm⟩,lt⟩,eq.symm⟩)
      refine ⟨fun x => if x = e then i else c x,?_,?_⟩
      · intro a ha b hb ne meet
        by_cases ae : a = e
        · subst a
          simpa [Ne.symm ne] using diff b hb (Ne.symm ne) (fun v => meet v.symm)
        by_cases be : b = e
        · subst b
          simpa [ae] using (diff a ha ae meet).symm
        simpa [ae,be] using ok a (mem_erase.mpr ⟨ae,ha⟩) b (mem_erase.mpr ⟨be,hb⟩) ne meet
      · intro a ha
        dsimp only
        split
        · exact mem_range.mp hi
        · rename_i h
          exact pal a (mem_erase.mpr ⟨h,ha⟩)
    · rw [not_nonempty_iff_eq_empty.mp t]
      exact ⟨fun _ => 0, by simp [palH,validH]⟩


lemma eflGreedy68 {H : EFH} {f : EFV → ℕ} {m : ℕ}
    (inj : Set.InjOn f (↑H : Set EFV))
    (le : ∀ e ∈ H, (priorH H f e).card ≤ m) :
    ∃ c, palH H c (m+1) ∧ ∀ e ∈ H, ∀ i < c e, i ∈ (priorH H f e).image c := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases t : H.Nonempty
    · obtain ⟨e,he,top⟩ := exists_max_image H f t
      have ee := erase_subset e H
      have sub (a : EFV) : priorH (H.erase e) f a ⊆ priorH H f a := by
        intro g hg
        simp only [priorH,nbrE,mem_filter] at hg ⊢
        exact ⟨⟨ee hg.1.1,hg.1.2⟩,hg.2⟩
      have lc : ∀ g ∈ H.erase e, (priorH (H.erase e) f g).card ≤ m :=
        fun g hg => (card_le_card (sub g)).trans (le g (ee hg))
      obtain ⟨c,⟨ok,pal⟩,low⟩ := ih (H.erase e) (erase_ssubset he) (inj.mono ee) lc
      have ex : ∃ i, i ∈ range (m+1) ∧ i ∉ (priorH H f e).image c := by
        by_contra! h
        have a := card_le_card (show range (m+1) ⊆ (priorH H f e).image c from fun i x => h i x)
        rw [card_range] at a
        exact Nat.not_succ_le_self m (a.trans (card_image_le.trans (le e he)))
      let i := Nat.find ex
      obtain ⟨hi,miss⟩ := Nat.find_spec ex
      have diff : ∀ g ∈ H, g ≠ e → ¬ Disjoint g e → i ≠ c g := by
        intro g hg ne d eq
        have lt := lt_of_le_of_ne (top g hg) (fun h => ne (inj hg he h))
        exact miss (mem_image.mpr ⟨g,mem_filter.mpr ⟨mem_filter.mpr ⟨hg,ne,fun w => d w.symm⟩,lt⟩,eq.symm⟩)
      refine ⟨fun x => if x = e then i else c x,⟨?_,?_⟩,?_⟩
      · intro a ha b hb ne meet
        by_cases ae : a = e
        · subst a
          simpa [Ne.symm ne] using diff b hb (Ne.symm ne) (fun v => meet v.symm)
        by_cases be : b = e
        · subst b
          simpa [ae] using (diff a ha ae meet).symm
        simpa [ae,be] using ok a (mem_erase.mpr ⟨ae,ha⟩) b (mem_erase.mpr ⟨be,hb⟩) ne meet
      · intro a ha
        dsimp only
        split
        · exact mem_range.mp hi
        · rename_i h
          exact pal a (mem_erase.mpr ⟨h,ha⟩)
      · intro a ha j hj
        by_cases ae : a = e
        · subst a
          simp only [ite_true] at hj
          have mem : j ∈ (priorH H f e).image c := by
            by_contra no
            exact Nat.find_min ex hj ⟨mem_range.mpr (hj.trans (mem_range.mp hi)),no⟩
          obtain ⟨g,hg,hc⟩ := mem_image.mp mem
          exact mem_image.mpr ⟨g,hg,by simpa [(mem_filter.mp (mem_filter.mp hg).1).2.1] using hc⟩
        · simp only [if_neg ae] at hj
          obtain ⟨g,hg,hc⟩ := mem_image.mp (low a (mem_erase.mpr ⟨ae,ha⟩) j hj)
          have ne := (mem_erase.mp (mem_filter.mp (mem_filter.mp hg).1).1).1
          exact mem_image.mpr ⟨g,sub _ hg,by simpa [ne] using hc⟩
    · rw [not_nonempty_iff_eq_empty.mp t]
      exact ⟨fun _ => 0,by simp [palH,validH]⟩



lemma eflArithmetic68 {n m a b σ α η : ℝ}
    (hn : 0 ≤ n) (hm : 0 < m) (ha : 0 ≤ a) (hp : 0 < α) (hq : 0 < η)
    (s : σ ≤ 1/4) (s' : σ ≤ α*η/4) (z : 1/m ≤ α*η/4)
    (count : (1-σ)*n ≤ a) (mass : a*(m-1)+b*(α*m) ≤ m*n) :
    b ≤ η*a := by
  have na : n ≤ 2*a := by linarith [mul_le_mul_of_nonneg_right s hn]
  have g : n-a ≤ α*η/2*a := by
    linarith [mul_le_mul_of_nonneg_right s' hn,
      mul_le_mul_of_nonneg_left na (mul_pos hp hq).le]
  have h := (div_le_iff₀ hm).mp z
  apply le_of_mul_le_mul_right _ (mul_pos hp hm)
  linarith [mul_le_mul_of_nonneg_right g hm.le,mul_le_mul_of_nonneg_right h ha]

/- pp.4–5 §2.2 explicitly assumes 1/n₀ ≪ 1/r ≪ σ ≪ δ ≪ 1
   and every edge has size >r. In the second part the arbitrarily small
   hierarchy parameter δ controls both relative error and exceptional fraction.
   This records the qualitative limiting assertion without fixed tolerances. -/
def claim_68 : Prop :=
  (∀ V H, onV V H → linearH H → ∀ f, szord H f →
      ∃ c, palH H c (H.sup (fun e => (priorH H f e).card)+1) ∧
        ∀ e ∈ H, ∀ i < c e, i ∈ (priorH H f e).image c) ∧
  (∃ F, tierE F ∧
    ∀ (N r : ℕ) (σ δ : ℝ), lessE F (1/N) (1/r) → lessE F (1/r) σ →
      lessE F σ δ → lessE F δ 1 → ∀ V H, N ≤ V.card → onV V H → linearH H →
      (∀ e ∈ H, r < e.card) → ∀ f, szord H f → ∀ e ∈ H,
        let A := priorH H f e
        (1-σ)*V.card ≤ A.card →
        ((A.filter (fun g => (1+δ)*e.card ≤ g.card)).card : ℝ) ≤ δ*A.card)

theorem prove_claim_68 : claim_68 := by
  constructor
  · intro V H _ _ f hf
    exact eflGreedy68 hf.1 (fun e he => le_sup (f:=fun u => (priorH H f u).card) he)
  refine ⟨fun x => x*x/4,⟨?_,?_⟩,?_⟩
  · rintro x ⟨h₁,h₂⟩
    exact ⟨by positivity,by nlinarith⟩
  · intro x y hx hy hxy
    exact div_le_div_of_nonneg_right (mul_self_le_mul_self hx.1.le hxy) (by norm_num)
  intro N r σ δ _ l s _ V H _ hv hl lb f hf e he A more
  have m : 0 < (e.card:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le r).trans_lt (lb e he))
  have rp : 0 < (r:ℝ) := by simpa using l.1.1
  have hσ : σ ≤ δ*δ/4 := s.2.2
  have hs : σ ≤ 1/4 := by nlinarith [s.2.1.1,s.2.1.2]
  have z : 1/(e.card:ℝ) ≤ δ*δ/4 :=
    (one_div_le_one_div_of_le rp (Nat.cast_le.mpr (lb e he).le)).trans
      (l.2.2.trans ((show σ*σ/4 ≤ σ by nlinarith [s.1.1,s.1.2]).trans hσ))
  have upper := pairsEF_count hv hl he (F:=A) (filter_subset _ _)
  apply eflArithmetic68 (Nat.cast_nonneg _) m (Nat.cast_nonneg _) s.2.1.1 s.2.1.1 hs hσ z more
  apply le_trans _ upper
  rw [←nsmul_eq_mul,←sum_const,←nsmul_eq_mul,←sum_const,sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro g hg
  obtain ⟨hn,lt⟩ := mem_filter.mp hg
  have big : e.card ≤ g.card := le_of_not_gt (fun t => (hf.2 e he g (mem_filter.mp hn).1 t).not_ge lt.le)
  have ge : (e.card:ℝ) ≤ g.card := Nat.cast_le.mpr big
  split <;> linarith



lemma fwEF {V H} (hv : onV V H) (hl : linearH H) {f} (hf : szord H f) {e} (he : e ∈ H)
    (size : 2 ≤ e.card) :
    ((priorH H f e).card : ℝ) ≤ (1+1/((e.card:ℝ)-1))*V.card := by
  have hi := pairsEF_count hv hl he (filter_subset (fun g => f g < f e) _)
  change (∑ g ∈ priorH H f e, ((g.card:ℝ)-1)) ≤ _ at hi
  have le : ((priorH H f e).card : ℝ) * (e.card - (1:ℝ)) ≤ (e.card:ℝ)*V.card := by
    refine le_trans ?_ hi
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro x hx
    obtain ⟨t,u⟩ := mem_filter.mp hx
    have z : e.card ≤ x.card := le_of_not_gt (fun a => (hf.2 e he x (mem_filter.mp t).1 a).not_ge u.le)
    have : (e.card:ℝ) ≤ x.card := by exact_mod_cast z
    linarith
  have g : (1:ℝ) < e.card := by exact_mod_cast size
  field_simp
  linarith

lemma smallEF {V H} (hv : onV V H) (hl : linearH H) (f : EFV → ℕ) {e} (he : e ∈ H)
    (size : e.card ≤ 1) : (priorH H f e).card ≤ V.card := by
  have hi := pairsEF_count hv hl he (filter_subset (fun g => f g < f e) _)
  change (∑ g ∈ priorH H f e, ((g.card:ℝ)-1)) ≤ _ at hi
  have cnt : (∑ _g ∈ priorH H f e, (1:ℝ)) ≤ (e.card:ℝ)*V.card := by
    apply le_trans _ hi
    apply sum_le_sum
    intro g hg
    obtain ⟨⟨_,ne,nd⟩,_⟩ := (show (g ∈ H ∧ g ≠ e ∧ ¬ Disjoint e g) ∧ f g < f e by
      simpa only [priorH,nbrE,mem_filter] using hg)
    obtain ⟨v,b,a⟩ := not_disjoint_iff.mp nd
    have z : 2 ≤ g.card := by
      by_contra! h
      have w : g.card ≤ 1 := by omega
      apply ne
      ext x
      exact ⟨fun t => (card_le_one.mp w x t v a).symm ▸ b,fun t => (card_le_one.mp size x t v b).symm ▸ a⟩
    have : (2:ℝ) ≤ g.card := by exact_mod_cast z
    linarith
  simp only [sum_const,nsmul_eq_mul,mul_one] at cnt
  have z : (e.card:ℝ) ≤ 1 := by exact_mod_cast size
  have a := cnt.trans (mul_le_mul_of_nonneg_right z (Nat.cast_nonneg V.card))
  rw [one_mul] at a
  exact_mod_cast a

def claim_78 : Prop :=
  ∀ V H, onV V H → linearH H → ∀ f, szord H f →
    (∀ e ∈ H, 2 ≤ e.card →
       ((priorH H f e).card : ℝ) ≤ (1+1/((e.card:ℝ)-1))*V.card) ∧
    colorH H (2*V.card+1) ∧
    (∀ r : ℕ, 2 ≤ r → (∀ e ∈ H, r ≤ e.card) → boundH H ((1+1/((r:ℝ)-1))*V.card+1))
theorem prove_claim_78 : claim_78 := by
  intro V H hv hl f hf
  have h : ∀ (e : EFV), e ∈ H → ∀ r : ℕ, 2 ≤ r → r ≤ e.card →
      ((priorH H f e).card : ℝ) ≤ (1+1/((r:ℝ)-1))*V.card := by
    intro e he r h2 hr
    have a : (2:ℝ) ≤ r := by exact_mod_cast h2
    have b : (r:ℝ) ≤ e.card := by exact_mod_cast hr
    apply le_trans (fwEF hv hl hf he (h2.trans hr))
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    have := one_div_le_one_div_of_le (by linarith : 0 < (r:ℝ)-1) (by linarith : (r:ℝ)-1 ≤ (e.card:ℝ)-1)
    linarith
  refine ⟨fun e he he' => fwEF hv hl hf he he',greedyEF hf.1 ?_,?_⟩
  · intro e he
    by_cases sz : 2 ≤ e.card
    · have z := h e he 2 le_rfl sz
      norm_num at z
      exact_mod_cast z
    · have := smallEF hv hl f he (by omega)
      omega
  · intro r h2 ok
    refine ⟨_,?_,greedyEF hf.1 (fun e he => le_sup (f := fun u => (priorH H f u).card) he)⟩
    push_cast
    suffices ((H.sup (fun e => (priorH H f e).card) : ℕ) : ℝ) ≤ (1+1/((r:ℝ)-1))*V.card by linarith
    by_cases t : H.Nonempty
    · obtain ⟨e,he,eq⟩ := exists_mem_eq_sup H t (fun e => (priorH H f e).card)
      rw [eq]
      exact h e he r h2 (ok e he)
    · rw [not_nonempty_iff_eq_empty.mp t,sup_empty]
      change ((0:ℕ):ℝ) ≤ _
      have p : (1:ℝ) < r := by exact_mod_cast h2
      have : 0 < (r:ℝ)-1 := by linarith
      simp only [Nat.cast_zero]
      positivity


lemma collapseEF (H : EFH) (A : EFH) (n : ℕ) (size : A.card ≤ n)
    (r : EFV → EFV) (hr : ∀ e ∈ H, r e ∈ A)
    (pr : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → r e = r f → Disjoint e f)
    (sm : ∀ a, (H.filter fun e => r e = a).card ≤ 2) : doubleH H n := by
  let code := fun e : EFV => if he : e ∈ A then ((A.equivFin ⟨e,he⟩).val) else 0
  have inj : ∀ x ∈ A, ∀ y ∈ A, code x = code y → x = y := by
    intro x hx y hy eq
    simp only [code,dite_eq_left hx,dite_eq_left hy] at eq
    exact congrArg Subtype.val (A.equivFin.injective (Fin.ext eq))
  refine ⟨fun e => code (r e),⟨?_,?_⟩,?_⟩
  · intro e he f hf ne meet eq
    exact meet (pr e he f hf ne (inj _ (hr e he) _ (hr f hf) eq))
  · intro e he
    simpa only [code,dite_eq_left (hr e he)] using (A.equivFin ⟨r e,hr e he⟩).isLt.trans_le size
  · intro i
    by_cases ex : ∃ a ∈ A, code a = i
    · obtain ⟨a,ha,hi⟩ := ex
      refine le_trans (card_le_card ?_) (sm a)
      intro x hx
      obtain ⟨h,h'⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨h,inj _ (hr x h) _ ha (h'.trans hi.symm)⟩
    · rw [filter_eq_empty_iff.mpr (by
        intro e he z
        exact ex ⟨r e,hr e he,z⟩)]
      simp
lemma matchingEF {H : EFH} {n t : ℕ} (size : H.card ≤ n+t)
    (a b : Fin t → EFV) (ia : Function.Injective a) (ib : Function.Injective b)
    (dj : ∀ i j, a i ≠ b j) (mem : ∀ i, a i ∈ H ∧ b i ∈ H ∧ Disjoint (a i) (b i)) :
    doubleH H n := by
  let B := univ.image b
  have sub : B ⊆ H := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact (mem i).2.1
  have cb : B.card = t := by simp [B,card_image_of_injective _ ib]
  have ax : ∀ i, a i ∉ B := by
    intro i hi
    obtain ⟨j,_,eq⟩ := mem_image.mp hi
    exact dj i j eq.symm
  let r (e : EFV) := if h : ∃ i, b i = e then a h.choose else e
  have re : ∀ e, e ∉ B → r e = e := by
    intro e he
    exact dite_eq_right (fun h => he (by simpa [B] using h))
  have rb : ∀ i, r (b i) = a i := by
    intro i
    have u : ∃ j, b j = b i := ⟨i,rfl⟩
    simp only [r,dite_eq_left u]
    rw [ib u.choose_spec]
  have ri : ∀ e ∈ B, ∀ f ∈ B, r e = r f → e = f := by
    intro e he f hf eq
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨j,_,rfl⟩ := mem_image.mp hf
    rw [rb,rb] at eq
    rw [ia eq]
  have d : ∀ e ∈ B, ∀ f ∉ B, r e = r f → Disjoint e f := by
    intro e he f hf eq
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    rw [rb,re f hf] at eq
    rw [←eq]
    exact (mem i).2.2.symm
  refine collapseEF H (H \ B) n (by rw [card_sdiff_of_subset sub,cb]; omega) r ?_ ?_ ?_
  · intro e he
    by_cases h : e ∈ B
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      rw [rb]
      exact mem_sdiff.mpr ⟨(mem i).1,ax i⟩
    · rw [re e h]
      exact mem_sdiff.mpr ⟨he,h⟩
  · intro e _ f _ ne eq
    by_cases p : e ∈ B
    · by_cases q : f ∈ B
      · exact (ne (ri _ p _ q eq)).elim
      · exact d _ p _ q eq
    · by_cases q : f ∈ B
      · exact (d _ q _ p eq.symm).symm
      · rw [re e p,re f q] at eq
        contradiction
  · intro x
    let A := H.filter fun e => r e = x
    have u : (A ∩ B).card ≤ 1 := by
      apply card_le_one.mpr
      intro e he f hf
      obtain ⟨a1,b1⟩ := mem_inter.mp he
      obtain ⟨a2,b2⟩ := mem_inter.mp hf
      exact ri e b1 f b2 ((mem_filter.mp a1).2.trans (mem_filter.mp a2).2.symm)
    have v : (A \ B).card ≤ 1 := by
      apply card_le_one.mpr
      intro e he f hf
      obtain ⟨a1,b1⟩ := mem_sdiff.mp he
      obtain ⟨a2,b2⟩ := mem_sdiff.mp hf
      have h1 : r e = x := (mem_filter.mp a1).2
      have h2 : r f = x := (mem_filter.mp a2).2
      rw [re e b1] at h1
      rw [re f b2] at h2
      exact h1.trans h2.symm
    change A.card ≤ 2
    have := card_sdiff_add_card_inter A B
    omega
theorem prove_claim_12 : claim_12 := by
  rintro V H _ _ ⟨t,eq,a,b,ia,ib,d,m⟩
  exact matchingEF (by omega : H.card ≤ V.card + t) a b ia ib d m

theorem prove_claim_13 : claim_13 := by
  intro V H _ _ t ht f hf inj meet use
  let U := fun i => nbrE H (f i false) ∩ nbrE H (f i true)
  let B := fun i => insert (f i false) (insert (f i true) (U i))
  let T := fun i => H \ B i
  have big : ∀ i, t ≤ (T i).card := by
    intro i
    have s : (U i).card + 2 ≤ V.card := (use i).2.2
    have u := card_insert_le (f i false) (insert (f i true) (U i))
    have v := card_insert_le (f i true) (U i)
    have w := le_card_sdiff (B i) H
    unfold T B
    unfold B at w
    omega
  have hall : ∀ s : Finset (Fin t), s.card ≤ (s.biUnion T).card := by
    intro s
    by_cases p : s.Nonempty
    · obtain ⟨i,hi⟩ := p
      have st : s.card ≤ t := by simpa using card_le_univ s
      exact st.trans ((big i).trans (card_le_card (subset_biUnion_of_mem T hi)))
    · simp [not_nonempty_iff_eq_empty.mp p]
  obtain ⟨z,distinct,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  have zh : ∀ i, z i ∈ H := fun i => (mem_sdiff.mp (mem i)).1
  have zn : ∀ i, z i ∉ B i := fun i => (mem_sdiff.mp (mem i)).2
  have ne : ∀ i (b : Bool), z i ≠ f i b := by
    intro i b eq
    apply zn i
    cases b <;> simp [B,eq]
  have hit : ∀ i j b, f i b ≠ z j := by
    intro i j b eq
    have sub : ∀ c, z j ∈ nbrE H (f j c) := by
      intro c
      refine mem_filter.mpr ⟨zh j,ne j c,?_⟩
      rw [←eq]
      exact meet j i c b (by intro h; cases h; exact ne i b eq.symm)
    exact zn j (mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨sub false,sub true⟩)))
  have ex : ∀ i, ∃ b, Disjoint (f i b) (z i) := by
    intro i
    by_contra! bad
    apply zn i
    exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr
      ⟨mem_filter.mpr ⟨zh i,ne i false,bad false⟩,mem_filter.mpr ⟨zh i,ne i true,bad true⟩⟩))
  choose b hb using ex
  apply matchingEF (by omega : H.card ≤ V.card + t) (fun i => f i (b i)) z _ distinct
    (fun i j => hit i j _) (fun i => ⟨hf _ _,zh i,hb i⟩)
  intro i j hij
  exact congrArg Prod.fst (inj (show Function.uncurry f (i,b i) = Function.uncurry f (j,b j) from hij))

def manyEF (A : EFH) (t : ℕ) :=
  ∃ a b : Fin t → EFV, Function.Injective a ∧ Function.Injective b ∧
   (∀ i j, a i ≠ b j) ∧ (∀ i, a i ∈ A ∧ b i ∈ A ∧ Disjoint (a i) (b i))
lemma addHeadEF {t : ℕ} (a : Fin t → EFV) (e : EFV) (ia : Function.Injective a)
    (h : ∀ i, a i ≠ e) :
    Function.Injective (Fin.cons e a : Fin (t+1) → EFV) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [ia.eq_iff]
  · rename_i j; exact fun q => (h j q.symm).elim
  · rename_i j; exact h j
lemma many_or_cliqueEF (A : EFH) (t : ℕ) :
    manyEF A t ∨ ∃ C ⊆ A, A.card ≤ C.card + 2*t ∧
     ∀ e ∈ C, ∀ g ∈ C, e ≠ g → ¬ Disjoint e g := by
  induction t generalizing A with
  | zero =>
    exact Or.inl ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ t ih =>
    by_cases ex : ∃ e ∈ A, ∃ g ∈ A, e ≠ g ∧ Disjoint e g
    · obtain ⟨e,he,g,hg,ne,dis⟩ := ex
      let D := (A.erase e).erase g
      have ss : D ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
      rcases ih D with ⟨a,b,ia,ib,dj,m⟩|⟨C,hc,sz,mc⟩
      · have x : ∀ i, a i ≠ g ∧ a i ≠ e ∧ a i ∈ A := by
          intro i
          simpa only [D,mem_erase] using (m i).1
        have y : ∀ i, b i ≠ g ∧ b i ≠ e ∧ b i ∈ A := by
          intro i
          simpa only [D,mem_erase] using (m i).2.1
        left
        refine ⟨Fin.cons e a,Fin.cons g b,addHeadEF a e ia (fun i => (x i).2.1),
          addHeadEF b g ib (fun i => (y i).1),?_,?_⟩
        · intro i j
          cases i using Fin.cases <;> cases j using Fin.cases
          · exact ne
          · rename_i j; exact (y j).2.1.symm
          · rename_i i; exact (x i).1
          · apply dj
        · intro i
          cases i using Fin.cases
          · exact ⟨he,hg,dis⟩
          · rename_i i; exact ⟨(x i).2.2,(y i).2.2,(m i).2.2⟩
      · right
        refine ⟨C,hc.trans ss,?_,mc⟩
        unfold D at sz
        rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne,hg⟩),card_erase_of_mem he] at sz
        omega
    · exact Or.inr ⟨A,Subset.rfl,by omega,fun e he g hg ne h => ex ⟨e,he,g,hg,ne,h⟩⟩

theorem prove_claim_14 : claim_14 := by
  intro V H v l A B d eq u h
  let t := H.card - V.card
  have n : H.card = A.card+B.card := by rw [←eq,card_union_of_disjoint d]
  have ss : A ⊆ H := by rw [←eq]; exact subset_union_left
  have big : 4*t ≤ A.card := by unfold t; omega
  rcases many_or_cliqueEF A t with ⟨a,b,ia,ib,dj,m⟩|⟨C,sub,sz,mc⟩
  · exact matchingEF (by unfold t; omega : H.card ≤ V.card+t) a b ia ib dj
      (fun i => ⟨ss (m i).1,ss (m i).2.1,(m i).2.2⟩)
  · have le : Fintype.card (Fin t × Bool) ≤ Fintype.card C := by
      simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe]
      omega
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le le
    let f := fun i b => (g (i,b)).val
    have inc : ∀ i b, f i b ∈ C := fun i b => (g (i,b)).property
    have inj : Function.Injective (Function.uncurry f) :=
      fun _ _ e => g.injective (Subtype.ext e)
    apply prove_claim_13 V H v l t rfl f (fun i b => ss (sub (inc i b))) inj
    · exact fun i j b c ne => mc _ (inc i b) _ (inc j c) (fun e => ne (inj e))
    · intro i
      have ne : f i false ≠ f i true := fun e => (by decide : false ≠ true)
        (congrArg Prod.snd (inj (show Function.uncurry f (i,false) = Function.uncurry f (i,true) from e)))
      exact h _ (sub (inc i false)) _ (sub (inc i true)) ne (mc _ (inc i false) _ (inc i true) ne)


lemma sepEF (A : EFH) (x : ℝ) (hl : linearH A) (h : ∀ e ∈ A, x ≤ e.card) :
    A.card*x ≤ ((A.biUnion id).card:ℝ)+(A.card:ℝ)^2 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert e A ha ih =>
    have sub := subset_insert e A
    have b := ih (fun f hf g hg ne => hl f (sub hf) g (sub hg) ne) (fun f hf => h f (sub hf))
    have ms : e ∩ (A.biUnion id) ⊆ A.biUnion (fun f => e ∩ f) := by
      intro v hv
      obtain ⟨p,q⟩ := mem_inter.mp hv
      obtain ⟨f,hf,hv⟩ := mem_biUnion.mp q
      exact mem_biUnion.mpr ⟨f,hf,mem_inter.mpr ⟨p,hv⟩⟩
    have le : (e ∩ A.biUnion id).card ≤ A.card := by
      calc
        _ ≤ _ := card_le_card ms
        _ ≤ _ := card_biUnion_le
        _ ≤ ∑ _ ∈ A, 1 := sum_le_sum (fun f hf =>
          hl e (mem_insert_self ..) f (sub hf) (fun eq => ha (eq.symm ▸ hf)))
        _ = _ := by simp
    have eq := card_union_add_card_inter e (A.biUnion id)
    have u : (e.card:ℝ)+(A.biUnion id).card ≤ ((e ∪ A.biUnion id).card:ℝ)+A.card :=
      by exact_mod_cast (show e.card+(A.biUnion id).card ≤ (e ∪ A.biUnion id).card+A.card by omega)
    rw [card_insert_of_notMem ha,biUnion_insert]
    simp only [id_eq,Nat.cast_add,Nat.cast_one]
    linarith [h e (mem_insert_self ..),Nat.cast_nonneg (α := ℝ) A.card]

def claim_71 : Prop :=
  ∃ F, tierE F ∧ ∀ (V : EFV) (H : EFH) (α : ℝ), onV V H → linearH H →
    lessE F (1/V.card) α → α < 1 →
    ((H.filter fun e => α*V.card ≤ e.card).card:ℝ) ≤ 2/α
theorem prove_claim_71 : claim_71 := by
  refine ⟨fun a => a^2/16,⟨?_,?_⟩,?_⟩
  · rintro x ⟨p,q⟩
    exact ⟨by positivity,by nlinarith⟩
  · rintro x y ⟨p,q⟩ ⟨u,v⟩ h
    dsimp
    nlinarith
  rintro V H a hv hl ⟨⟨v,_⟩,⟨p,q⟩,le⟩ _
  let X := H.filter fun e => a*V.card ≤ e.card
  change (X.card:ℝ) ≤ _
  have hp : 0 < (V.card:ℝ) := by simpa using v
  have bound : 16 ≤ a^2*V.card := by
    change 1/(V.card:ℝ) ≤ a^2/16 at le
    field_simp at le
    linarith
  by_contra! bad
  let t := ⌊2/a⌋₊+1
  have h₀ : 0 ≤ 2/a := by positivity
  have lo : 2/a < (t:ℝ) := by simpa [t] using Nat.lt_floor_add_one (2/a)
  have high : (t:ℝ) ≤ 2/a+1 := by simpa [t] using Nat.floor_le h₀
  have ht : t ≤ X.card := by
    have h' : (⌊2/a⌋₊ : ℝ) < X.card := (Nat.floor_le h₀).trans_lt bad
    exact Nat.succ_le_of_lt (by exact_mod_cast h')
  obtain ⟨A,hA,eA⟩ := exists_subset_card_eq ht
  have ah : A ⊆ H := hA.trans (filter_subset _ _)
  have w := sepEF A (a*V.card) (fun e he f hf ne => hl e (ah he) f (ah hf) ne)
    (fun e he => (mem_filter.mp (hA he)).2)
  rw [eA] at w
  have sub : A.biUnion id ⊆ V := by
    intro i hi
    obtain ⟨e,he,h⟩ := mem_biUnion.mp hi
    exact hv e (ah he) h
  have small : ((A.biUnion id).card:ℝ) ≤ V.card := by exact_mod_cast card_le_card sub
  have z := (div_lt_iff₀ p).mp lo
  have up : (t:ℝ)*a ≤ 3 := by
    have z' := (le_div_iff₀ p).mp (show (t:ℝ)-1 ≤ 2/a by linarith)
    linarith
  have lt : (V.card:ℝ) < (t:ℝ)^2 := by nlinarith only [small,w,mul_lt_mul_of_pos_right z hp]
  nlinarith only [mul_lt_mul_of_pos_left lt (sq_pos_of_pos p),bound,
    (show ((t:ℝ)*a)^2 ≤ 9 by nlinarith only [up,z])]

noncomputable def realPairsEF (t : ℝ) := t*(t-1)/2
lemma volBoundEF {V H} (hv : onV V H) (hl : linearH H) :
    (∑ f ∈ H, realPairsEF f.card) ≤ realPairsEF V.card := by
  have ss : H.biUnion (fun f => f.powersetCard 2) ⊆ V.powersetCard 2 := by
    intro p hp
    obtain ⟨i,hi,hh⟩ := mem_biUnion.mp hp
    obtain ⟨s,t⟩ := mem_powersetCard.mp hh
    exact mem_powersetCard.mpr ⟨s.trans (hv i hi),t⟩
  have cc := card_le_card ss
  rw [card_biUnion] at cc
  · simp only [card_powersetCard] at cc
    have hh : (∑ f ∈ H, (f.card.choose 2:ℝ)) ≤ V.card.choose 2 := by exact_mod_cast cc
    simpa only [Nat.cast_choose_two,realPairsEF] using hh
  · intro e he g hg ne
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨si,hs⟩ := mem_powersetCard.mp hp
    obtain ⟨sj,_⟩ := mem_powersetCard.mp hq
    have := card_le_card (subset_inter si sj)
    have := hl e he g hg ne
    omega
def claim_69 : Prop :=
  ∃ F, tierE F ∧ ∀ V H δ, onV V H → linearH H → lessE F (1/V.card) δ → lessE F δ 1 →
    let n : ℝ := V.card
    let t := (1-δ)*Real.sqrt n
    let L := H.filter (fun e => t ≤ e.card)
    (∀ e ∈ L, realPairsEF t ≤ realPairsEF e.card) ∧
    (L.card:ℝ) ≤ realPairsEF n / realPairsEF t ∧
    realPairsEF n / realPairsEF t = Real.sqrt n*(n-1)/((1-δ)*(t-1)) ∧
    Real.sqrt n*(n-1)/((1-δ)*(t-1)) ≤ n/((1-δ)*(1-1.5*δ)) ∧
    n/((1-δ)*(1-1.5*δ)) ≤ (1+3*δ)*n
theorem prove_claim_69 : claim_69 := by
  refine ⟨fun a => a^2/100,⟨?_,?_⟩,?_⟩
  · rintro x ⟨p,q⟩
    exact ⟨by positivity,by nlinarith⟩
  · rintro x y ⟨p,q⟩ ⟨u,v⟩ h
    dsimp
    nlinarith
  rintro V H δ hv hl ⟨⟨v,_⟩,⟨p,q⟩,le⟩ ⟨_,_,b⟩
  let n := (V.card:ℝ)
  let s := Real.sqrt n
  let t := (1-δ)*s
  let L := H.filter fun e => t ≤ e.card
  have pn : 0 < n := by simpa [n] using v
  have ps : 0 < s := Real.sqrt_pos.mpr pn
  have sn : s^2 = n := Real.sq_sqrt pn.le
  change δ ≤ 1^2/100 at b
  norm_num at b
  change 1/n ≤ δ^2/100 at le
  have h : 100 ≤ δ^2*n := by field_simp at le; linarith
  have i : 10 ≤ δ*s := by
    rw [← sn] at h
    nlinarith [mul_pos p ps]
  have p1 : 0 < 1-δ := by linarith
  have p2 : 0 < 1-1.5*δ := by linarith
  have pa : 1 < t := by unfold t; nlinarith [mul_pos p2 ps]
  have pd : 0 < t-1 := by linarith
  have pt : 0 < t := by linarith
  change (∀ e ∈ L, realPairsEF t ≤ realPairsEF e.card) ∧
    (L.card:ℝ) ≤ realPairsEF n / realPairsEF t ∧
    realPairsEF n / realPairsEF t = s*(n-1)/((1-δ)*(t-1)) ∧
    s*(n-1)/((1-δ)*(t-1)) ≤ n/((1-δ)*(1-1.5*δ)) ∧
    n/((1-δ)*(1-1.5*δ)) ≤ (1+3*δ)*n
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e he
    have k : t ≤ e.card := (mem_filter.mp he).2
    unfold realPairsEF
    nlinarith
  · have ls : L ⊆ H := filter_subset _ _
    apply (le_div_iff₀ (show 0 < realPairsEF t by unfold realPairsEF; positivity)).mpr
    apply le_trans _ (volBoundEF (H := L) (V := V) (fun e he => hv e (ls he))
      (fun e he f hf ne => hl e (ls he) f (ls hf) ne))
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro e he
    have k : t ≤ e.card := (mem_filter.mp he).2
    unfold realPairsEF
    nlinarith
  · unfold realPairsEF
    field_simp
    unfold t
    rw [←sn]
    ring
  · have m : s*(1-1.5*δ) ≤ t-1 := by unfold t; linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have w : (n-1)*(s*(1-1.5*δ)) ≤ n*(t-1) :=
      (mul_le_mul_of_nonneg_right (show n-1 ≤ n by linarith) (mul_pos ps p2).le).trans
        (mul_le_mul_of_nonneg_left m pn.le)
    linarith only [mul_le_mul_of_nonneg_left w p1.le]
  · have g : 1 ≤ (1+3*δ)*((1-δ)*(1-1.5*δ)) := by
      nlinarith [mul_nonneg p.le (show 0 ≤ 1-12*δ by linarith),show 0 ≤ δ^3 by positivity]
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right g pn.le]


open scoped Classical
abbrev RV := Finset ℕ
abbrev RE := RV × ℕ
abbrev RH := Finset RE
abbrev RF := Finset RV
abbrev RC := RE → ℕ
abbrev RM := ℕ → RH
def rvalid (f : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 < x → x ≤ 1 → 0 < f x ∧ f x ≤ 1) ∧
  (∀ x y : ℝ, 0 < x → x ≤ y → y ≤ 1 → f x ≤ f y)
def rtiers (f : ℝ → ℝ) (L : List (List ℝ)) : Prop :=
  (∀ A ∈ L, ∀ x ∈ A, 0 < x ∧ x ≤ 1) ∧
  L.IsChain (fun A B => ∀ x ∈ A, ∀ y ∈ B, x ≤ f y)
def rnear (x y t : ℝ) : Prop := y - t ≤ x ∧ x ≤ y + t
def rmult (V : RV) (H : RH) : Prop :=
  (∀ e ∈ H, e.1 ⊆ V) ∧ ∀ e ∈ H, ∀ g ∈ H, e ≠ g → (e.1 ∩ g.1).card ≤ 1
def rlin (V : RV) (H : RH) : Prop := rmult V H ∧ Set.InjOn Prod.fst (H : Set RE)
def runif (H : RH) (k : ℕ) : Prop := ∀ e ∈ H, e.1.card = k
def rgraph (V : RV) (G : RH) : Prop := rlin V G ∧ runif G 2
def rbase (n : ℕ) (V : RV) (H : RH) : Prop := V.card = n ∧ rlin V H
def rtwo (H : RH) : RH := H.filter (fun e => e.1.card = 2)
def rdeg (H : RH) (v : ℕ) := (H.filter (fun e => v ∈ e.1)).card
def rlim (V : RV) (H : RH) (b : ℝ) : Prop := ∀ v ∈ V, (rdeg H v : ℝ) ≤ b
def rmax (V : RV) (H : RH) := V.sup (rdeg H)
def rcover (H : RH) : RV := H.biUnion Prod.fst
def rmatch (M : RH) : Prop := ∀ e ∈ M, ∀ g ∈ M, e ≠ g → Disjoint e.1 g.1
def rpack (H : RH) (k : ℕ) (M : RM) : Prop :=
  (∀ i < k, M i ⊆ H ∧ rmatch (M i)) ∧ ∀ i < k, ∀ j < k, i ≠ j → Disjoint (M i) (M j)
def rclass (H : RH) (c : RC) (a : ℕ) := H.filter (fun e => c e = a)
def rgood (H : RH) (c : RC) : Prop := ∀ a, rmatch (rclass H c a)
def rusing (H : RH) (c : RC) (b : ℝ) : Prop := rgood H c ∧ ((H.image c).card : ℝ) ≤ b
def rcol (H : RH) (b : ℝ) : Prop := ∃ c : RC, rusing H c b
def rchi (H : RH) (D : ℕ) : Prop := rcol H D ∧ ∀ c : RC, rgood H c → D ≤ (H.image c).card
def rbound (H : RH) (c : RC) (s : ℝ) : Prop :=
  ∀ i, (rclass H c i).card ≤ 1 ∨ ((rcover (rclass H c i)).card : ℝ) ≤ s
def radj (G : RH) (v w : ℕ) : Prop := v ≠ w ∧ ∃ e ∈ G, v ∈ e.1 ∧ w ∈ e.1
def rvc (V : RV) (G : RH) (b : ℝ) : Prop :=
  ∃ c : ℕ → ℕ, ((V.image c).card : ℝ) ≤ b ∧ ∀ v ∈ V, ∀ w ∈ V, radj G v w → c v ≠ c w
def rcut (G : RH) (S T : RV) := G.filter (fun e => (e.1 ∩ S).Nonempty ∧ (e.1 ∩ T).Nonempty)
def rnbr (G : RH) (v : ℕ) := rcover (G.filter (fun e => v ∈ e.1)) \ {v}
def rind (G : RH) (S : RV) := G.filter (fun e => e.1 ⊆ S)
def redges (H : RH) (e : RE) := H.filter (fun h => h ≠ e ∧ (h.1 ∩ e.1).Nonempty)
noncomputable def rvol (H : RH) (n : ℕ) : ℝ := (↑(∑ e ∈ H, Nat.choose e.1.card 2) : ℝ) / Nat.choose n 2
noncomputable def rfpp (H : RH) (n : ℕ) (δ : ℝ) :=
  H.filter (fun e => rnear e.1.card (Real.sqrt n) (δ * Real.sqrt n))
def claim_4 : Prop :=
  ∀ (m : ℕ) (c p : Fin m → ℝ) (C t : ℝ), (∀ i, 0 < c i ∧ c i ≤ C ∧ 0 ≤ p i ∧ p i ≤ 1) →
    (∃ i, c i = C) → 0 < t →
    let μ := ∑ i, c i * p i
    let Ω := (Finset.univ : Finset (Fin m)).powerset
    (∑ S ∈ Ω.filter (fun S => t ≤ |(∑ i ∈ S, c i) - μ|),
      ∏ i, if i ∈ S then p i else (1-p i)) ≤ 2 * Real.exp (-t^2/(2*C*(μ+t/3)))
def claim_5 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
    let ε : ℝ := 1 / (1500 * (r:ℝ)^2)
    let B := Real.exp (D ^ (ε^2))
    ∀ V H, rlin V H → runif H r → rlim V H D → H.card ≤ B →
    ∀ F : RF, F ⊆ V.powerset → F.card ≤ B →
    (∀ S ∈ F, D ^ (26/25:ℝ) ≤ ∑ v ∈ S, (rdeg H v : ℝ)) →
    ∃ M ⊆ H, rmatch M ∧ ∀ S ∈ F,
      let d := (∑ v ∈ S, (rdeg H v : ℝ)) / D
      rnear (S ∩ rcover M).card d (D ^ (-(ε^2)) * d)
def claim_6 : Prop :=
  ∃ f, rvalid f ∧ ∀ (N r n : ℕ) (κ γ D : ℝ),
    rtiers f [[1/(N:ℝ)], [1/(r:ℝ),κ,γ]] → 1 < r → κ < 1 → γ < 1 → N ≤ n →
    (n:ℝ) ^ (1/100:ℝ) ≤ D → ∀ V H, rbase n V H → runif H r →
    (∀ v ∈ V, rnear (rdeg H v) D (κ*D)) → ∀ F : RF, F ⊆ V.powerset →
    (F.card : ℝ) ≤ (n:ℝ) ^ (2 * Real.log n) → ∃ M ⊆ H, rmatch M ∧
    ∀ S ∈ F, D ^ (1/20:ℝ) ≤ S.card → rnear (S \ rcover M).card (γ*S.card) (4*κ*S.card)
noncomputable def ri (n : ℕ) : ℝ := 1 / (n:ℝ)
def rtrace (K : RH) (V : RV) (s : RV) := (K.filter (fun e => e.1 ∩ V = s ∧ s.Nonempty)).card
def rcopies (H : RH) (s : RV) := (H.filter fun e => e.1 = s).card
def claim_7 : Prop :=
  ∃ f, rvalid f ∧ ∀ (N₀ D₀ C₀ r N D C : ℕ),
    rtiers f [[ri N₀, ri D₀, ri C₀], [ri r]] → 3 ≤ r → N₀ ≤ N → D₀ ≤ D → C₀ ≤ C →
    ∀ V H, V.card = N → rmult V H → rlim V H D → (∀ e ∈ H, e.1.card ≤ r) →
    ∃ W K, V ⊆ W ∧ rlin W K ∧ runif K r ∧
      (∀ s : RV, rcopies H s ≤ rtrace K V s ∧ (rcopies H s < rtrace K V s → s.card = 1)) ∧
      (∀ v ∈ W, D ≤ rdeg K v + C ∧ rdeg K v ≤ D) ∧
      (∀ v ∈ V, D ≤ rdeg H v + C → rdeg K v = rdeg H v) ∧
      W.card ≤ r*(r-1)^2*D^3*N
def claim_10 : Prop :=
  ∀ V G, rgraph V G → ∀ f g : ℕ → ℤ,
    (∀ x ∈ V, 0 ≤ g x ∧ g x < f x ∧ f x ≤ rdeg G x) →
    ((∃ F ⊆ G, ∀ w ∈ V, g w ≤ rdeg F w ∧ (rdeg F w : ℤ) ≤ f w) ↔
      ∀ S ⊆ V, ∀ T ⊆ V, Disjoint S T →
      ((rcut G S T).card : ℤ) ≤ (∑ s ∈ S, f s) + (∑ t ∈ T, ((rdeg G t : ℤ) - g t)))
def rpaircol (H : RH) (n : ℕ) : Prop :=
  ∃ c, rusing H c n ∧ ∀ a, (rclass H c a).card ≤ 2
def rbig (H : RH) (n : ℕ) (δ : ℝ) : Prop := ∀ e ∈ H, (1-δ)*Real.sqrt n ≤ e.1.card
def ruse (n : ℕ) (H : RH) (e g : RE) : Prop :=
  e ≠ g ∧ (e.1 ∩ g.1).Nonempty ∧ (redges H e ∩ redges H g).card + 2 ≤ n
def rpairs (n : ℕ) (H A : RH) (t : ℕ) : Prop :=
  ∃ x : ℕ → RE, (∀ i < 2*t, x i ∈ A) ∧
    (∀ i < 2*t, ∀ j < 2*t, i ≠ j → x i ≠ x j ∧ ((x i).1 ∩ (x j).1).Nonempty) ∧
    (∀ i < t, ruse n H (x (2*i)) (x (2*i+1)))
def rk (n k : ℕ) : Prop := k^2+2 ≤ n+k ∧ n ≤ k^2+k+1
def rless (H : RH) (k : ℕ) := H.filter (fun e => e.1.card < k)
def claim_15 : Prop :=
  ∃ f, rvalid f ∧ ∀ (N n k : ℕ) (δ : ℝ), rtiers f [[ri N],[δ],[1]] → N ≤ n →
    0 < k → rk n k → ∀ V H, rbase n V H → rbig H n δ →
    ∀ e ∈ H, ∀ g ∈ H, e ≠ g → e.1.card ≤ k → g.1.card ≤ k → ∀ w ∈ e.1 ∩ g.1,
    e.1.card < k ∨ g.1.card < k ∨ (rdeg (rless H k) w : ℝ) ≤ 1/(3*δ) → ruse n H e g
def rsmall (H : RH) (r : ℕ) := H.filter (fun e => e.1.card ≤ r)
def rmed (H : RH) (r₀ r₁ : ℕ) := H.filter (fun e => r₁ < e.1.card ∧ e.1.card ≤ r₀)
def rlarge (H : RH) (r : ℕ) := H.filter (fun e => r < e.1.card)
noncomputable def rhuge (H : RH) (n : ℕ) (β : ℝ) := H.filter (fun e => β*n/4 ≤ e.1.card)
def rcc (H : RH) (c : RC) (i : ℕ) := (rcover (rclass H c i)).card
def rmedcond (H : RH) (c : RC) (C : RV) (n r₀ r₁ : ℕ) (β γ g : ℝ) : Prop :=
  (C.card : ℝ) ≤ g*n ∧ (rmed H r₀ r₁).image c ⊆ C ∧
  (∀ i ∈ C, (rcc H c i : ℝ) ≤ γ*n) ∧
  (∀ i ∉ C, i ∉ (rhuge H n β).image c → (rcc H c i : ℝ) ≤ β*n)
def rA (H : RH) (c : RC) (C : RV) (n r₀ r₁ : ℕ) (β γ σ : ℝ) : Prop :=
  rusing H c ((1-σ)*n) ∧ (∀ e ∈ rhuge H n β, rclass H c (c e) = {e}) ∧
    rmedcond H c C n r₀ r₁ β γ γ
def rB (H : RH) (c : RC) (C : RV) (n r₀ r₁ : ℕ) (β γ₁ γ₂ δ : ℝ) : Prop :=
  (∃ F ⊆ rfpp H n δ, 1-δ ≤ rvol F n) ∧ rusing H c n ∧
  (∀ e ∈ rhuge H n β, (rcc H c (c e) : ℝ) ≤ δ*n) ∧ rmedcond H c C n r₀ r₁ β γ₁ γ₂
def r16hyp (f : ℝ → ℝ) (N n r₀ r₁ : ℕ) (β γ₁ σ δ γ₂ : ℝ) (V : RV) (H : RH) : Prop :=
  rtiers f [[ri N],[ri r₀],[ri r₁,β],[γ₁],[σ],[δ],[γ₂],[1]] ∧ N ≤ n ∧ rbase n V H ∧
  ∀ e ∈ H, r₁ < e.1.card
def claim_16 : Prop :=
  ∃ f, rvalid f ∧ ∀ N n r₀ r₁ β γ₁ σ δ γ₂ V H, r16hyp f N n r₀ r₁ β γ₁ σ δ γ₂ V H →
   (∃ c C, rA H c C n r₀ r₁ β γ₁ σ) ∨ (∃ c C, rB H c C n r₀ r₁ β γ₁ γ₂ δ)
def rforward (H : RH) (o : RC) (e : RE) := ((redges H e).filter fun g => o g ≤ o e).card
def rorder (H : RH) (o : RC) : Prop := Set.InjOn o (H : Set RE)
def rpre (H : RH) (o : RC) (e : RE) := H.filter fun g => o g ≤ o e
def rordered (H W : RH) (n : ℕ) (o : RC) (e : RE) (τ K : ℝ) : Prop :=
  W ⊆ H ∧ e ∈ W ∧ (∀ g ∈ W, o g ≤ o e ∧ e.1.card ≤ g.1.card ∧
    (g.1.card : ℝ) ≤ (1+3*τ^(1/4:ℝ)*K^4)*e.1.card) ∧
  (1-τ-7*τ^(1/4:ℝ)/K)^2/(1+3*τ^(1/4:ℝ)*K^4) ≤ rvol W n ∧
  (∀ g ∈ H, o e < o g → (rforward H o g : ℝ) ≤ (1-τ)*n) ∧
  (∀ a ∈ H, ∀ b ∈ H, o b ≤ o a → o a ≤ o e → a.1.card ≤ b.1.card)
def claim_17 : Prop :=
  ∃ f, rvalid f ∧ ∀ (r : ℕ) (τ K : ℝ),
   rtiers f [[ri r],[τ,1/K]] → τ < 1 → 1 ≤ K → 0 < 1-τ-7*τ^(1/4:ℝ)/K →
   ∀ n V H, rbase n V H → (∀ e ∈ H, r ≤ e.1.card) →
   ∃ o, rorder H o ∧ ((∀ e ∈ H, (rforward H o e : ℝ) ≤ (1-τ)*n) ∨
     (∃ W e, rordered H W n o e τ K))
def rsparse (V : RV) (G : RH) (b : ℝ) : Prop :=
   ∀ v ∈ V, ((rind G (rnbr G v)).card : ℝ) ≤ b
def eflInclZero23 : Prop :=
  ∀ (α : ℝ) (r : ℕ), 0 < α → 0 < r → ∀ n V H, rbase n V H → (∀ e ∈ H, r+1 ≤ e.1.card) →
   (∀ t M, rpack H t M → (∀ i < t, α*n ≤ (rcover (M i)).card) → (t:ℝ) ≤ n/(α*r)) ∧
   (∀ d, rchi H d → ∃ c, rusing H c (d+2*n/(α^2*r)) ∧ rbound H c (α*n))
def claim_24 : Prop :=
  ∃ f, rvalid f ∧ ∀ (N n r : ℕ) (a b : ℝ), rtiers f [[ri N],[ri r],[a,b]] →
   a < 1 → b < 1 → N ≤ n → ∀ V H, rbase n V H → (∀ e ∈ H, r ≤ e.1.card) →
   ∀ o, rorder H o → ∀ C : RE → RV, (∀ e ∈ H, (rforward H o e : ℝ) + a*n ≤ (C e).card) →
   ∃ c, rgood H c ∧ rbound H c (b*n) ∧ ∀ e ∈ H, c e ∈ C e
def claim_25 : Prop :=
  ∃ f, rvalid f ∧ ∀ (N n r₀ r₁ : ℕ) (γ : ℝ), rtiers f [[ri N],[ri r₀],[ri r₁],[γ]] →
   γ < 1 → N ≤ n → ∀ V H, rbase n V H → (∀ e ∈ H, r₁ ≤ e.1.card ∧ e.1.card ≤ r₀) →
   ∃ c, rusing H c (γ*n) ∧ rbound H c (γ*n)
def ropen (a : ℝ) : Prop := 0 < a ∧ a < 1
def rcuttest (V S T : RV) (ξ : ℝ) : Prop :=
  S ⊆ V ∧ T ⊆ V ∧ Disjoint S T ∧ ξ*V.card ≤ S.card ∧ ξ*V.card ≤ T.card
def rup (V : RV) (G R : RH) (ρ ξ : ℝ) : Prop :=
  ∀ S T, rcuttest V S T ξ → ((rcut G S T ∩ R).card : ℝ) ≤ ρ*(rcut G S T).card + ξ*S.card*T.card
def rupper (V : RV) (G : RH) (ρ ξ : ℝ) : Prop :=
  ∀ S T, rcuttest V S T ξ → ((rcut G S T).card : ℝ) ≤ (ρ+ξ)*S.card*T.card
def rlow (V : RV) (G R : RH) (ρ ξ : ℝ) : Prop :=
  ∀ S T, rcuttest V S T ξ → ρ*(rcut G S T).card - ξ*S.card*T.card ≤ (rcut G S T ∩ R).card
def rlower (V : RV) (G : RH) (ρ ξ : ℝ) : Prop :=
  ∀ S T, rcuttest V S T ξ → (ρ-ξ)*S.card*T.card ≤ (rcut G S T).card
noncomputable def rU (V : RV) (G : RH) (ε : ℝ) := V.filter (fun v => (1-ε)*V.card ≤ rdeg G v)
noncomputable def rstar (V : RV) (G : RH) (ε : ℝ) :=
  G.filter (fun e => (e.1 ∩ rU V G ε).Nonempty)
def rtyp (V : RV) (G R : RH) (F : RF) (ρ γ : ℝ) : Prop :=
  ∀ X ∈ F, ∀ v ∈ V,
    rnear (rnbr R v ∩ X).card (ρ*(rnbr G v ∩ X).card) (γ*V.card) ∧
    rnear (rnbr R v \ X).card (ρ*(rnbr G v \ X).card) (γ*V.card)
def rabs (V : RV) (G R : RH) (F : RF) (ρ γ ξ ε : ℝ) : Prop :=
  let G' := rstar V G ε
  R ⊆ G' ∧ rtyp V G' R F ρ γ ∧ rup V G' R ρ ξ
def claim_27 : Prop :=
  ∀ ξ γ ρ ε, ropen ξ → ropen γ → ropen ρ → ropen ε →
  ∀ V H, rmult V H → ∀ F : RF, F ⊆ V.powerset → ∀ R, rabs V (rtwo H) R F ρ γ ξ ε →
   (∀ g, γ < g → g < 1 → rabs V (rtwo H) R F ρ g ξ ε) ∧
   (∀ (R' : RH) (α : ℝ), R' ⊆ R → rlim V (R \ R') (α*V.card) → rabs V (rtwo H) R' F ρ (γ+α) ξ ε)
def rpseudo (M : RH) (F : RF) (n : ℕ) (γ κ : ℝ) : Prop :=
  ∀ X ∈ F, rnear (X \ rcover M).card (γ*X.card) (κ*n)
def rFR (R : RH) (U : RV) :=
  (U.image (fun u => rnbr R u ∩ U)) ∪ U.image (fun u => rnbr R u \ U)
def rdiff (V U : RV) (M : RH) : Prop :=
  2 ≤ (V \ U).card ∧ 3*(V \ U).card ≤ 4*(rcover M ∩ (V \ U)).card
def rabsorb (V : RV) (H M R : RH) (S : RV) (ρ ε γ κ ξ : ℝ) (mode : ℕ) : Prop :=
  let U := rU V (rtwo H) ε
  M ⊆ H \ R ∧ ∃ F : RF, F ⊆ V.powerset ∧ U ∈ F ∧ V ∈ F ∧
   rabs V (rtwo H) R F ρ (10*γ) ξ ε ∧
   ((mode = 1 ∧ rpseudo M (rFR R U ∪ {U,S}) V.card γ κ) ∨
    (mode = 2 ∧ ((rcover M).card : ℝ) ≤ γ*V.card) ∨
    (mode = 3 ∧ ((rcover M ∩ U).card : ℝ) ≤ ε*V.card ∧ U ∪ rcover M ∈ F ∧ U \ rcover M ∈ F))
def rperfect (M : RM) (k : ℕ) (U : RV) : Prop := ∀ i < k, U ⊆ rcover (M i)
def rnearly (M : RM) (k : ℕ) (U S : RV) : Prop :=
  (∀ u ∈ U, ((Finset.range k).filter (fun i => u ∉ rcover (M i))).card ≤ 1) ∧
  (∀ i < k, (U \ rcover (M i)).card ≤ 1 ∧ U \ rcover (M i) ⊆ S)
def rfinish (M : RM) (k : ℕ) (U S : RV) (b : ℝ) : Prop :=
  ((U.card : ℝ) ≤ b → rperfect M k U) ∧ (b < U.card → rnearly M k U S)
def rext (H R : RH) (k : ℕ) (M L : RM) : Prop :=
  rpack H k L ∧ ∀ i < k, M i ⊆ L i ∧ L i \ M i ⊆ R
def r7hyp (f : ℝ → ℝ) (N n : ℕ) (ξ κ γ ρ ε : ℝ) : Prop :=
  rtiers f [[ri N],[ξ],[κ],[γ],[ρ,ε],[1]] ∧ N ≤ n
def claim_28 : Prop :=
  ∃ f, rvalid f ∧ ∀ N n ξ κ γ ρ ε, r7hyp f N n ξ κ γ ρ ε →
    ∀ k : ℕ, (k:ℝ) ≤ κ*n → ∀ (V : RV) H, V.card = n → rmult V H →
    ∀ R ⊆ rtwo H, ∀ M, rpack H k M →
    (∀ i < k, rabsorb V H (M i) R ∅ ρ ε γ κ ξ 1) →
    let U := rU V (rtwo H) ε
    100*U.card ≤ n → ∃ L, rext H R k M L ∧ rperfect L k U
def r29hyp (n k : ℕ) (ξ κ γ ρ ε : ℝ) (V : RV) (H R : RH) (S : RV) (M : RM) : Prop :=
  let U := rU V (rtwo H) ε
  (k:ℝ) ≤ κ*n ∧ V.card = n ∧ rmult V H ∧ R ⊆ rtwo H ∧ S ⊆ U ∧
   ((1-2*ε)*n < U.card → γ*n ≤ S.card) ∧ rpack H k M ∧
   (∀ i < k, rabsorb V H (M i) R S ρ ε γ κ ξ 1) ∧ n ≤ 100*U.card
def claim_29 : Prop :=
  ∃ f, rvalid f ∧ ∀ N n ξ κ γ ρ ε, r7hyp f N n ξ κ γ ρ ε →
    ∀ k V H R S M, r29hyp n k ξ κ γ ρ ε V H R S M →
    ∃ L, rext H R k M L ∧ rfinish L k (rU V (rtwo H) ε) S ((1-2*ε)*n)
def rbip (A B : RV) (G : RH) : Prop :=
  rgraph (A ∪ B) G ∧ Disjoint A B ∧ rcut G A B = G
def rsaturate (A : RV) (G : RH) : Prop := ∃ M ⊆ G, rmatch M ∧ A ⊆ rcover M
def claim_30 : Prop :=
  ∃ f, rvalid f ∧ ∀ ξ ρ, rtiers f [[ξ],[ρ]] → ∀ A B H, rbip A B H →
   rupper (A ∪ B) H ρ ξ → ((A ∪ B).card : ℝ) ≤ ρ*A.card/ξ →
   (∀ v ∈ A, 2*ρ*A.card ≤ rdeg H v) → rsaturate A H
def claim_31 : Prop :=
  ∃ f, rvalid f ∧ ∀ m ξ ρ, rtiers f [[ri m],[ξ],[ρ]] →
   ∀ V G, rgraph V G → V.card = m → rupper V G ρ ξ →
   (∀ v ∈ V, 3*ρ*m/4 ≤ rdeg G v) → Even m → rsaturate V G
def r32hyp (n k : ℕ) (ξ κ γ ρ ε : ℝ) (V : RV) (H R : RH) (S : RV) (M : RM) : Prop :=
  let U := rU V (rtwo H) ε
  (k:ℝ) ≤ γ*n ∧ rbase n V H ∧ R ⊆ rtwo H ∧ S ⊆ U ∧
   ((1-10*ε)*n < U.card → (γ+ε)*n < S.card) ∧ rpack H k M ∧
   ∀ i < k, rabsorb V H (M i) R S ρ ε γ κ ξ 2 ∨
     (rabsorb V H (M i) R S ρ ε γ κ ξ 3 ∧ ¬ rdiff V U (M i))
def claim_32 : Prop :=
  ∃ f, rvalid f ∧ ∀ N n ξ κ γ ρ ε, r7hyp f N n ξ κ γ ρ ε →
    ∀ k V H R S M, r32hyp n k ξ κ γ ρ ε V H R S M →
    ∃ L, rext H R k M L ∧ rfinish L k (rU V (rtwo H) ε) S ((1-10*ε)*n)
def rdegset (V : RV) (H : RH) (d : ℕ) := V.filter fun v => rdeg H v = d
def claim_33 : Prop :=
  ∃ f, rvalid f ∧ ∀ N (n : ℕ) β, rtiers f [[ri N],[β],[1]] → N ≤ n →
    ∀ V H, rbase n V H → (∀ e ∈ H, e.1.card ≠ 1) →
    ∀ ε, ropen ε → ∀ e ∈ rhuge H n β, rdiff V (rU V (rtwo H) ε) {e} →
    (∃ L ⊆ H, rmatch L ∧ e ∈ L ∧ L \ {e} ⊆ rtwo H ∧
      rdegset V H (n-1) ⊆ rcover L ∧ (rdegset V H (n-2) \ rcover L).card ≤ 5) ∨ rcol H n
def runion (k : ℕ) (M : RM) := (Finset.range k).biUnion M
def rmeet (M : RM) (k : ℕ) (e : RE) :=
  ((Finset.range k).filter fun i => (e.1 ∩ rcover (M i)).Nonempty).card
def rnibhyp (V : RV) (H P : RH) (M : RM) (r D : ℕ) (β : ℝ) : Prop :=
  P ⊆ H ∧ (∀ e ∈ P, e.1.card ≤ r) ∧ (∀ v ∈ V, rnear (rdeg P v) D (β*D)) ∧
  rpack (H \ P) D M ∧ (∀ i < D, ((rcover (M i)).card : ℝ) ≤ β*D) ∧
  (∀ e ∈ P, (rmeet M D e : ℝ) ≤ β*D)
def claim_34 : Prop :=
  ∃ f, rvalid f ∧ ∀ (N n r D : ℕ) (β κ γ : ℝ),
    rtiers f [[ri N],[ri r,β],[κ,γ],[1]] → N ≤ n → Real.sqrt n ≤ D → D ≤ n →
    ∀ (V : RV) H, V.card = n → rmult V H →
    ∀ P M, rnibhyp V H P M r D β →
    ∀ (F : RF) (E : Finset RH), F ⊆ V.powerset → E ⊆ P.powerset →
    (F.card : ℝ) ≤ (n:ℝ) ^ Real.log n → (E.card : ℝ) ≤ (n:ℝ) ^ Real.log n →
    ∃ L, rext H P D M L ∧ (∀ i < D, rpseudo (L i) F n γ κ) ∧
      ∀ A ∈ E, ((A \ runion D L).card : ℝ) ≤ γ*A.card + κ*max A.card D
def claim_35 : Prop :=
  ∃ f, rvalid f ∧ ∀ (N n r D : ℕ) (ξ β γ ε ρ : ℝ),
    rtiers f [[ri N],[ri r,ξ,β],[γ],[ε,ρ],[1]] → N ≤ n → (n:ℝ)^(2/3:ℝ) ≤ D → D ≤ n →
    ∀ (V : RV) H, V.card = n → rmult V H →
    let U := rU V (rtwo H) ε
    ∀ S ⊆ U, ((1-2*ε)*n < U.card → (D:ℝ) + γ*n ≤ S.card) →
    ∀ F : RF, F ⊆ V.powerset → U ∈ F → V ∈ F →
    ∀ R, rabs V (rtwo H) R F ρ γ ξ ε →
    ∀ P M, rnibhyp V (H \ R) P M r D β →
    ∃ L, rext H (P ∪ R) D M L ∧
      (∀ w ∈ V, (rdeg (R ∩ runion D L) w : ℝ) ≤ γ*D ∧ (rdeg (P \ runion D L) w : ℝ) ≤ γ*D) ∧
      rfinish L D U S ((1-2*ε)*n)
def claim_36 : Prop :=
  ∃ f, rvalid f ∧ ∀ (N n r : ℕ) (D ξ γ ρ ε : ℝ),
    rtiers f [[ri N],[ri r,ξ],[γ],[ρ,ε],[1]] → N ≤ n → (n:ℝ)^(2/3:ℝ) ≤ D → D ≤ n →
    ∀ V H, rbase n V H →
    let U := rU V (rtwo H) ε
    ∀ k : ℕ, γ*D/2 ≤ k → (k:ℝ) ≤ γ*D →
    ∀ M, rpack H k M → (∀ i < k, ((rcover (M i)).card : ℝ) ≤ γ*n/2) →
    ∀ R ⊆ rtwo H \ runion k M, rabs V (rtwo H) R {V,U} ρ (10*γ) ξ ε →
    ∀ P ⊆ H \ (R ∪ runion k M), rlim V P (γ^2*D/20) →
    (∀ e ∈ P, e.1.card ≤ r ∧ (rmeet M k e : ℝ) ≤ γ^2*D/100) →
    ∀ S ⊆ U, ((1-10*ε)*n < U.card → (γ+ε)*n < S.card) →
    ∃ L, rext H (P ∪ R) k M L ∧ P ⊆ runion k (fun i => L i \ M i) ∧
      rfinish L k U S ((1-10*ε)*n)
def claim_37 : Prop :=
  ∀ A B G, rbip A B G → A.card ≤ B.card →
   (∀ a ∈ A, ∀ b ∈ B, A.card ≤ rdeg G a + rdeg G b) → rsaturate A G
def claim_38 : Prop :=
  ∀ δ, ropen δ → ∀ V H, rgraph V H → ∀ (C : RV) (F : ℕ → RV),
   7*δ*V.card ≤ C.card → (∀ v ∈ V, F v ⊆ C ∧ rdeg H v + (F v).card ≤ C.card) →
   (∃ U ⊆ V, (U.card : ℝ) ≤ δ*V.card ∧ ∀ e ∈ H, (e.1 ∩ U).Nonempty) →
   (∀ v ∈ V, ((F v).card : ℝ) ≤ δ*V.card) →
   (∀ c ∈ C, ((V.filter fun w => c ∈ F w).card : ℝ) ≤ δ*V.card) →
   ∃ c, rgood H c ∧ ∀ e ∈ H, c e ∈ C ∧ ∀ v ∈ e.1, c e ∉ F v
def r9hyp (V : RV) (G : RH) (ν ε p : ℝ) : Prop :=
  rgraph V G ∧ rlower V G p ε ∧ ∀ w ∈ V, (rmax V G : ℝ) - rdeg G w ≤ ν*V.card
def rfull (V : RV) (G : RH) (ρ ε : ℝ) : Prop :=
  (1-10*ε)*V.card ≤ (rU V G ε).card ∧
  (ρ-15*ε)*V.card ≤ (rdegset V G (V.card-1)).card
def rA1 (V : RV) (G R : RH) (F : RF) (ρ ξ ε : ℝ) : Prop :=
  R ⊆ G ∧ (∀ v ∈ V, rnear (rdeg R v) (ρ*rdeg G v) (ξ*V.card)) ∧
  rabs V G (R ∩ rstar V G ε) F ρ ξ ξ ε
def rreg (V : RV) (G A B : RH) (ρ ξ ε : ℝ) : Prop :=
  let U := rU V G ε
  let R := A ∪ B
  B ⊆ G \ A ∧ (∀ v ∈ U, rnear (rdeg R v) (ρ*rdeg G v) (ξ*V.card)) ∧
  (∀ w ∈ V \ U, max (ρ*rdeg G w) ((ρ-20*ε)*V.card) ≤ rdeg R w ∧
    (rdeg R w : ℝ) ≤ ρ*(1-ε)*V.card + ξ*V.card)
def rA2 (V : RV) (G R : RH) (F : RF) (ρ ξ ε : ℝ) : Prop :=
  ∃ A B, R = A ∪ B ∧ rabs V G A F (ρ/2) ξ ξ ε ∧
   rlow V (rstar V G ε) A (ρ/2) ξ ∧ rreg V G A B ρ ξ ε
def claim_42 : Prop :=
  ∃ f, rvalid f ∧ ∀ N ξ ε ρ, rtiers f [[ri N],[ξ,ε,ρ]] → ξ < 1 → ε < 1 → ρ < 1 →
   ∀ V H, rlin V H → N ≤ V.card → ∀ F : RF, F ⊆ V.powerset →
   (F.card : ℝ) ≤ (V.card:ℝ) ^ Real.log V.card →
   let G := rtwo H
   ∃ R ⊆ G, rabs V G (R ∩ rstar V G ε) F ρ ξ ξ ε ∧
     rlow V (rstar V G ε) (R ∩ rstar V G ε) ρ ξ ∧ rA1 V G R F ρ ξ ε
def r43hyp (V : RV) (H A : RH) (F : RF) (ρ ξ ε : ℝ) : Prop :=
  rlin V H ∧ F ⊆ V.powerset ∧ (F.card : ℝ) ≤ (V.card:ℝ)^Real.log V.card ∧
  V ∈ F ∧ rfull V (rtwo H) ρ ε ∧ rabs V (rtwo H) A F (ρ/2) ξ ξ ε
def claim_43 : Prop :=
  ∃ f, rvalid f ∧ ∀ N ξ ε ρ, rtiers f [[ri N],[ξ],[ε],[ρ],[1]] →
   ∀ V H A F, r43hyp V H A F ρ ξ ε → N ≤ V.card → ∃ B, rreg V (rtwo H) A B ρ ξ ε
def claim_44 : Prop :=
  ∃ f, rvalid f ∧ ∀ N r ξ β ε ρ, rtiers f [[ri N],[ξ,ri r],[β,ε,ρ],[1]] →
   ∀ V H, rlin V H → N ≤ V.card → ∀ F : RF, F ⊆ V.powerset → V ∈ F →
   let G := rtwo H
   ∀ R, rA1 V G R F ρ ξ ε ∨ rA2 V G R F ρ ξ ε ∨ (rabs V G R F ρ ξ ξ ε ∧ 3*ρ ≤ ε) →
    let L := rsmall H r \ R
    ∃ P, rmult V P ∧ L ⊆ P ∧ runif (P \ L) 1 ∧
     (∀ w ∈ V, rdeg (P \ L) w ≤ V.card - 3 - rdeg H w) ∧
     (∀ w ∈ V, rnear (rdeg P w) ((1-ρ)*((V.card:ℝ)-1)) ((1-ρ)*β*V.card))
def rmaximal (H : RH) (M : Finset RH) : Prop :=
  (∀ B ∈ M, B ⊆ H ∧ B.card = 2 ∧ rmatch B) ∧
  (∀ B ∈ M, ∀ A ∈ M, B ≠ A → Disjoint B A) ∧
  (∀ B ⊆ H, B.card = 2 → rmatch B → ∃ A ∈ M, ¬Disjoint A B)
def rminK (n k : ℕ) : Prop :=
  0 < k ∧ n ≤ k^2+k+1 ∧ (∀ i : ℕ, 0 < i → i < k → i^2+i+1 < n)
def claim_45 : Prop :=
  ∃ f, rvalid f ∧ ∀ (N n k : ℕ) (δ : ℝ), rtiers f [[ri N],[δ],[1]] → N ≤ n →
    ∀ V H, rbase n V H → rbig H n δ → n < H.card → rminK n k →
    let A := rless H k
    let P := H.filter (fun e => e.1.card = k)
    300 < A.card → Real.sqrt n*A.card/15 < P.card →
    ∀ M, rmaximal H M → M.card < H.card-n → rpairs n H P (H.card-n)
def rfail (H : RH) (n : ℕ) (o : RC) (τ : ℝ) : Prop :=
  ∃ e ∈ H, (1-τ)*n < rforward H o e
def rlevels (n : ℕ) (H X Y L W Z : RH) (m : ℕ) (β γ₂ σ : ℝ) : Prop :=
  let I := rhuge H n β
  let P := H \ I
  ∃ o₁ o₂ W₁ a b z, rorder P o₁ ∧ rfail P n o₁ (1-γ₂/3) ∧
    rordered P W₁ n o₁ a (1-γ₂/3) (1/γ₂^2) ∧
    let A := rpre P o₁ a
    X = P \ A ∧ rorder A o₂ ∧ rfail A n o₂ (3*σ) ∧ rordered A W n o₂ b (3*σ) 1 ∧
    (∀ T g, W ⊆ T → rordered A T n o₂ g (3*σ) 1 → T = W) ∧
    Y = A \ rpre A o₂ b ∧ L = (A ∪ I) \ Y ∧ m = b.1.card ∧
    z ∈ W ∧ (∀ e ∈ W, o₂ z ≤ o₂ e) ∧ Z = L \ (A.filter fun e => o₂ z ≤ o₂ e) ∧
    (m : ℝ) ≤ Real.sqrt ((n:ℝ)/(1-4*σ))
def rproper (H : RH) (c : RC) (C : RV) (b : ℝ) : Prop :=
  rgood H c ∧ H.image c ⊆ C ∧ rbound H c b
def ravoid (A B : RH) (p q : RC) : Prop :=
  ∀ e ∈ A, ∀ g ∈ redges B e, p e ≠ q g
def rcase (f : ℝ → ℝ)
    (P : ℕ → RH → RH → RH → RH → RH → RH → RH → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → Prop) : Prop :=
  ∀ N n r₀ r₁ β γ₁ σ δ γ₂ V H, r16hyp f N n r₀ r₁ β γ₁ σ δ γ₂ V H →
   ∀ X Y L W Z m, rlevels n H X Y L W Z m β γ₂ σ →
   P n H (rmed H r₀ r₁) X Y L W Z β γ₁ σ δ γ₂ m
def claim_46 : Prop :=
  ∃ f, rvalid f ∧ rcase f (fun n _ M _ _ _ W _ β _ _ δ _ m =>
    (m:ℝ) < (1-δ)*Real.sqrt n →
    let ζ := 1 - (m:ℝ)/Real.sqrt n
    ∃ c, rusing (W \ M) c ((1-ζ/1000)*n) ∧ rbound (W \ M) c (β*n/5))
def claim_47 : Prop :=
  ∃ f, rvalid f ∧ rcase f (fun n _ M _ _ _ _ Z β _ σ δ _ m =>
    (m:ℝ) < (1-δ)*Real.sqrt n →
    let ζ := 1 - (m:ℝ)/Real.sqrt n
    ∃ c, rusing (Z \ M) c ((ζ/1000-2*σ)*n) ∧ rbound (Z \ M) c (β*n/5))
def claim_48 : Prop :=
  ∃ f, rvalid f ∧ rcase f (fun n H M X Y L W Z β γ₁ σ δ _ m =>
    (m:ℝ) < (1-δ)*Real.sqrt n →
    let ζ := 1 - (m:ℝ)/Real.sqrt n
    ∀ (c : RC) (C₁ C₂ Cₘ : RV),
    (∃ p, rproper M p Cₘ (γ₁*n)) → (Cₘ.card : ℝ) ≤ γ₁*n →
    rproper (L \ M) c C₁ (β*n/5) → (C₁.card : ℝ) ≤ (1-2*σ)*n →
    rusing (W \ M) c ((1-ζ/1000)*n) → rusing (Z \ M) c ((ζ/1000-2*σ)*n) →
    Disjoint ((W \ M).image c) ((Z \ M).image c) →
    Disjoint C₁ Cₘ → Disjoint C₂ (C₁ ∪ Cₘ) → C₂.card + C₁.card = ⌊(1-3*σ/2)*n⌋₊ →
    let I := (rhuge H n β).image c
    let A := (Y ∪ X) \ M
    ∃ q, rproper A q ((C₁ ∪ C₂) \ I) (β*n/5) ∧ ravoid A (L \ M) q c)
def r49hyp (n : ℕ) (L : RH) (γ₂ : ℝ) (c : RC) (C I M : RV) : Prop :=
   C.card ≤ n ∧ rgood L c ∧ L.image c ⊆ C ∧ (∀ i, (rclass L c i).card ≤ 2) ∧
   I ⊆ C ∧ M ⊆ C \ I ∧ M.card = ⌊γ₂*n⌋₊
def r49read (n : ℕ) (H : RH) (β : ℝ) (c : RC) (C I : RV) (mode : ℕ) : Prop :=
  let J := rhuge H n β
  (mode = 0 ∧ ∃ lab : ℕ → RV, Set.InjOn lab (C : Set ℕ) ∧
     ∀ i ∈ C, ((∃ e ∈ J, lab (c e) ∈ H.image Prod.fst) → i ∈ I)) ∨
  (mode = 1 ∧ I = J.image c) ∨
  (mode = 2 ∧ ∃ lab : ℕ → RV, Set.InjOn lab (C : Set ℕ) ∧
     ∀ i ∈ C, (i ∈ I ↔ ∃ e ∈ J, lab (c e) ∈ H.image Prod.fst))
def r49con (Y L : RH) (p c : RC) (C I : RV) (b : ℝ) : Prop :=
  rproper Y p (C \ I) b ∧ ravoid Y L p c
def r49version (mode : ℕ) : Prop :=
  ∃ f, rvalid f ∧ rcase f (fun n H _ _ Y L _ _ β _ _ δ γ₂ m =>
    (1-δ)*Real.sqrt n ≤ m →
    ∀ c C I M, r49hyp n L γ₂ c C I M → r49read n H β c C I mode →
    ∃ p, r49con Y L p c C I (β*n/5))
def r50version (mode : ℕ) : Prop :=
  ∃ f, rvalid f ∧ rcase f (fun n H _ X Y L _ _ β γ₁ _ δ γ₂ m =>
    (1-δ)*Real.sqrt n ≤ m →
    ∀ c C I M, r49hyp n L γ₂ c C I M → r49read n H β c C I mode →
    ∀ p, r49con Y L p c C I (β*n/5) →
    ∃ q, rproper X q M (γ₁*n/2) ∧ ravoid X L q c ∧ ravoid X Y q p)
def eflPaletteIf : Prop := r50version 0
def eflPaletteIff : Prop := r50version 2
def eflPaletteEq : Prop := r50version 1
def rabscon (V U S : RV) (R : RH) (s k : ℕ) (M P : RM) (b : ℝ) : Prop :=
  ∃ (L : RM) (u : ℕ → ℕ), rpack R k L ∧ (∀ i < s, L i = P i) ∧
    (∀ i < k, s ≤ i → ∀ j < k, s ≤ j → i ≠ j → u i ≠ u j) ∧
    (∀ i < k, s ≤ i →
      let W := U \ rcover (M i)
      u i ∈ W ∧ L i ⊆ rind R (V \ rcover (M i)) ∧ W \ {u i} ⊆ rcover (L i) ∧
      ((U.card : ℝ) ≤ b → W ⊆ rcover (L i)) ∧ (b < U.card → u i ∈ S))
def claim_51 : Prop :=
  ∃ f, rvalid f ∧ ∀ N n ξ κ γ ρ ε, r7hyp f N n ξ κ γ ρ ε →
    ∀ k V H R S M, r29hyp n k ξ κ γ ρ ε V H R S M →
    rabscon V (rU V (rtwo H) ε) S R 0 k M (fun _ => ∅) ((1-2*ε)*n)
def claim_52 : Prop :=
  ∃ f, rvalid f ∧ ∀ N n ξ κ γ ρ ε, r7hyp f N n ξ κ γ ρ ε →
    ∀ k V H R S M, r32hyp n k ξ κ γ ρ ε V H R S M →
    let U := rU V (rtwo H) ε
    ∀ s ≤ k, (∀ i < k, i < s ↔ 100*(U \ rcover (M i)).card ≤ n) →
    ∀ P, rpack R s P → (∀ i < s, U \ rcover (M i) ⊆ rcover (P i) ∧
      P i ⊆ rcut R (U \ rcover (M i)) ((V \ U) \ rcover (M i))) →
    rabscon V U S R s k M P ((1-10*ε)*n)
def claim_53 : Prop :=
  ∃ f, rvalid f ∧ ∀ N ξ ε ρ, rtiers f [[ri N],[ξ],[ε],[ρ],[1]] →
    ∀ V H A F, r43hyp V H A F ρ ξ ε → N ≤ V.card →
    let n := V.card
    let G := rtwo H
    let J := rstar V G ε
    let U := rU V G ε
    let U' := (V \ U).filter fun w => (1-20*ε/ρ)*n ≤ rdeg G w
    let W := U ∪ U'
    ∀ S ⊆ rdegset V G (n-1), (S.card : ℤ) = ⌈(ρ-20*ε)*n⌉ →
    ∀ T : ℕ → RH, (∀ w ∈ V \ W, T w ⊆ rcut J S {w} \ A ∧
      ((T w).card : ℤ) = ⌈(ρ-20*ε)*n - rdeg A w⌉ ∧ 0 < (T w).card) →
    let R := (V \ W).biUnion T
    let h := fun w => ⌊ρ*rdeg G w + ξ*n - rdeg A w - rdeg R w⌋
    let K := rind G W \ A
    K = K \ R ∧ ∃ B ⊆ K, ∀ w ∈ W, h w - 1 ≤ (rdeg B w : ℤ) ∧ (rdeg B w : ℤ) ≤ h w
def rmain (f : ℝ → ℝ)
    (P : ℕ → RV → RH → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ (N n r₀ r₁ : ℕ) (ξ β κ γ₁ ε₁ ρ₁ σ δ γ₂ ρ₂ ε₂ : ℝ),
   rtiers f [[ri N],[ri r₀],[ξ],[ri r₁],[β],[κ],[γ₁],[ε₁],[ρ₁],[σ],[δ],[γ₂],[ρ₂],[ε₂],[1]] →
   N ≤ n → ∀ V H, rbase n V H → (∀ e ∈ H, e.1.card ≠ 1) →
   P n V H r₀ r₁ β γ₁ ε₁ ρ₁ σ δ γ₂ ρ₂ ε₂
def rmainHyp (n : ℕ) (H : RH) (r₀ r₁ : ℕ) (β γ₁ σ δ γ₂ : ℝ) (a : Bool) (c : RC) (C : RV) : Prop :=
  let T := rmed H r₀ r₁ ∪ rlarge H r₀
  T.image c ⊆ Finset.range n ∧ C ⊆ Finset.range n ∧
  ((a = true ∧ rA T c C n r₀ r₁ β γ₁ σ) ∨ (a = false ∧ rB T c C n r₀ r₁ β γ₁ γ₂ δ))
noncomputable def rDifficult (n : ℕ) (V U : RV) (H T : RH) (β : ℝ) (c : RC) :=
  ((rhuge H n β).image c).filter (fun i => rdiff V U (rclass T c i))
def claim_54 : Prop :=
  ∃ f, rvalid f ∧ rmain f (fun n V H r₀ r₁ β γ₁ ε₁ _ σ δ γ₂ _ ε₂ =>
    ∀ a c C, rmainHyp n H r₀ r₁ β γ₁ σ δ γ₂ a c C →
    let ε := if a then ε₁ else ε₂
    let U := rU V (rtwo H) ε
    let T := rmed H r₀ r₁ ∪ rlarge H r₀
    let D := rDifficult n V U H T β c
    (∀ e ∈ H, (e.1 ∩ U).Nonempty → (e.1.card : ℝ) ≤ ε*n) ∧
    (∀ e ∈ rsmall H r₁, ((redges (rlarge H r₀) e).card : ℝ) ≤ 2*(r₁:ℝ)*n/r₀) ∧
    (a = false → (U.card : ℝ) ≤ 2*δ*n ∧ ∀ i < n, ¬ rdiff V U (rclass T c i)) ∧
    (a = true → D.card ≤ 1 ∧ ∀ i ∈ D, ∃ e ∈ rhuge H n β, rclass T c i = {e}))
def rinter (n : ℕ) (A : ℕ → RV) : Prop :=
  ∀ i < n, ∀ j < n, i ≠ j → (A i ∩ A j).card ≤ 1
def rEFLi (n : ℕ) : Prop :=
  ∀ A, rinter n A → (∀ i < n, (A i).card = n) →
   ∃ c : ℕ → ℕ, ∀ i < n, (A i).image c = Finset.range n
def rEFLii (n : ℕ) : Prop :=
  ∀ A, rinter n A → (∀ i < n, (A i).card ≤ n) →
   ∃ c : ℕ → ℕ, ∀ i < n, (A i).image c ⊆ Finset.range n ∧ Set.InjOn c ((A i) : Set ℕ)
def rEFLiii (n : ℕ) : Prop := ∀ V H, rbase n V H → rcol H n
def claim_55 : Prop :=
  ∀ n : ℕ, 0 < n → (rEFLi n ↔ rEFLii n) ∧ (rEFLii n ↔ rEFLiii n)
def rclique (V : RV) (G : RH) : Prop :=
  rgraph V G ∧ ∀ v ∈ V, ∀ w ∈ V, v ≠ w → radj G v w
def literalBefore57 : Prop := ∀ V G, rclique V G → Odd V.card → rchi G V.card
def rplane (V : RV) (H : RH) (k : ℕ) : Prop :=
  2 ≤ k ∧ rbase (k^2+k+1) V H ∧ runif H (k+1) ∧
   ∀ v ∈ V, ∀ w ∈ V, v ≠ w → radj H v w
def claim_58 : Prop :=
  ∀ V H k, rplane V H k →
   H.card = V.card ∧ (∀ e ∈ H, ∀ g ∈ H, e ≠ g → (e.1 ∩ g.1).Nonempty) ∧ rchi H V.card
/- p.2: the enumerated vertex 1 is the distinguished point. -/
def claim_59 : Prop :=
  ∀ (V : RV) (H : RH), V.Nonempty → rlin V H →
    (∃ v ∈ V, H.image Prod.fst = insert (V.erase v) ((V.erase v).image fun w => {v,w})) →
    rchi H V.card
def rpairsCov (V : RV) (H : RH) :=
  (V.powerset.filter fun S => S.card = 2 ∧ ∃ e ∈ H, S ⊆ e.1).card
def claim_60 : Prop :=
  ∀ (V : ℕ → RV) (H : ℕ → RH), (∀ n, 0 < n → rbase n (V n) (H n)) →
    ((∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ N, ∀ n ≥ N, (1-ε)*n ≤ (rfpp (H n) n δ).card) ↔
     (∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ N, ∀ n ≥ N,
       (1-ε)*Nat.choose n 2 ≤ rpairsCov (V n) (rfpp (H n) n δ)))
abbrev rMachine (q : ℕ) := Fin q → Bool → Bool → Fin q × Bool × Bool
abbrev rConfig (q : ℕ) := Fin q × ℤ × (ℤ → Bool)
def rstep {q : ℕ} (t : rMachine q) (halt : Fin q) (coin : Bool) (x : rConfig q) : rConfig q :=
  if x.1 = halt then x else
   let j := x.2.1
   let w := t x.1 (x.2.2 j) coin
   (w.1, if w.2.2 then j+1 else j-1, fun i => if i = j then w.2.1 else x.2.2 i)
def rtape (n m : ℕ) (A : ℕ → RV) (z : ℤ) : Bool :=
  decide (0 ≤ z ∧ z < n) || decide ((n:ℤ) < z ∧ z ≤ (n:ℤ)+m) ||
  ((List.range m).any fun i => (List.range n).any fun v =>
    decide (v ∈ A i ∧ z = (n:ℤ)+m+2+(i:ℤ)*n+v))
def rpath {q : ℕ} (t : rMachine q) (start halt : Fin q) (n m : ℕ) (A : ℕ → RV) (seed : RV) :
    ℕ → rConfig q
  | 0 => (start, 0, rtape n m A)
  | i+1 => rstep t halt (decide (i ∈ seed)) (rpath t start halt n m A seed i)
def rcorrect (n m : ℕ) (A : ℕ → RV) (out : ℤ → Bool) : Prop :=
  ∃ c : ℕ → ℕ, ∀ i < m, c i < n ∧
   (∀ j < n, out ((i:ℤ)*n+j) = true ↔ c i = j) ∧
   ∀ l < m, i ≠ l → (A i ∩ A l).Nonempty → c i ≠ c l
/- [34] Theorem I.1, p.1081. Binary coding convention: n ones, delimiter,
   m ones, delimiter, then m incidence rows of length n. Each finite set
   of step indices encodes a sequence of fair independent coin outcomes.
   The output has one row of n bits per edge. -/
def rLength61 (n m : ℕ) := n + m + 2 + n*m
def claim_61 : Prop :=
  ∃ (q : ℕ) (t : rMachine q) (start halt : Fin q) (a k : ℕ),
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ (m : ℕ) (A : ℕ → RV),
    rinter m A → (∀ i < m, A i ⊆ Finset.range n) →
    Set.InjOn A (↑(Finset.range m) : Set ℕ) →
    let b := a*(rLength61 n m + 1)^k
    let seeds := (Finset.range b).powerset
    let x := fun s => rpath t start halt n m A s b
    (1-ε)*seeds.card ≤ (seeds.filter (fun s =>
      (x s).1 = halt ∧ rcorrect n m A (x s).2.2)).card

/- Evidence comparing input lengths, independent of the algorithm claim.
   Empty and singleton edges are allowed. Distinct larger edges cannot
   be represented by the same two-element subset in a linear hypergraph. -/
theorem edgeCount61 {m n : ℕ} {A : ℕ → RV} (h : rinter m A)
    (hu : ∀ i < m, A i ⊆ Finset.range n) (hi : Set.InjOn A (↑(Finset.range m) : Set ℕ)) :
    m ≤ 1 + n + n.choose 2 := by
  have sel (i : ℕ) : ∃ E : RV, E ⊆ A i ∧ E.card = min 2 (A i).card :=
    Finset.exists_subset_card_eq (min_le_right _ _)
  choose E hs he using sel
  have inj : Set.InjOn E (↑(Finset.range m) : Set ℕ) := by
    intro i h₁ j h₂ eq
    by_contra ne
    have sub : E i ⊆ A i ∩ A j := Finset.subset_inter (hs i) (eq ▸ hs j)
    have small := (Finset.card_le_card sub).trans (h i (Finset.mem_range.mp h₁) j
      (Finset.mem_range.mp h₂) ne)
    have same (u : ℕ) (h' : (E u).card ≤ 1) : E u = A u :=
      Finset.eq_of_subset_of_card_le (hs u) (by have := he u;omega)
    exact ne (hi h₁ h₂ ((same i small).symm.trans (eq.trans (same j (eq ▸ small)))))
  let W := Finset.range n
  have sub : (Finset.range m).image E ⊆
      W.powersetCard 0 ∪ W.powersetCard 1 ∪ W.powersetCard 2 := by
    intro S hS
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hS
    have hw : E i ⊆ W := (hs i).trans (hu i (Finset.mem_range.mp hi'))
    simp only [Finset.mem_union,Finset.mem_powersetCard,hw,true_and]
    have := he i
    omega
  have calc1 := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have calc2 := calc1.trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  simpa [Finset.card_image_iff.mpr inj, Finset.card_powersetCard,W] using calc2

theorem inputLength61 {m n : ℕ} {A : ℕ → RV} (h : rinter m A)
    (hu : ∀ i < m, A i ⊆ Finset.range n) (hi : Set.InjOn A (↑(Finset.range m) : Set ℕ)) :
    n*m ≤ rLength61 n m ∧ rLength61 n m ≤ (n+2)^3 := by
  have hm := edgeCount61 h hu hi
  rw [Nat.choose_two_right] at hm
  have h' : m ≤ 1+n+n*n := hm.trans (Nat.add_le_add_left
    ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))) _)
  unfold rLength61
  exact ⟨by omega,by nlinarith [Nat.mul_le_mul_left n h']⟩
def rsmallHyp (f : ℝ → ℝ) (N n r : ℕ) (ξ γ ε ρ : ℝ) (V : RV) (H : RH) : Prop :=
  rtiers f [[ri N],[ξ],[ri r],[γ],[ε],[ρ],[1]] ∧ N ≤ n ∧
    rbase n V H ∧ (∀ e ∈ H, 2 ≤ e.1.card ∧ e.1.card ≤ r)
def rhalf (V : RV) (G R : RH) (ξ : ℝ) : Prop :=
  R ⊆ G ∧ ∀ v ∈ V, rnear (rdeg R v) ((rdeg G v : ℝ)/2) (ξ*V.card)
def claim_62 : Prop :=
  ∃ f, rvalid f ∧ ∀ (N r : ℕ) (ξ γ ε ρ : ℝ),
   (∀ η : ℝ, 0 < η → ∃ n₁, ∀ n ≥ n₁, ∀ V H, rsmallHyp f N n r ξ γ ε ρ V H →
     let G := rtwo H
     (1-η)*G.powerset.card ≤ (G.powerset.filter (fun R => rhalf V G R ξ)).card) ∧
   (∀ n V H, rsmallHyp f N n r ξ γ ε ρ V H →
     ∀ R, rhalf V (rtwo H) R ξ → rlim V (H \ R) ((1/2+ξ)*n) ∧ rcol (H \ R) ((1/2+γ)*n))
def rpartCol (H R P : RH) (k : ℕ) (c : RC) (γ : ℝ) (n : ℕ) : Prop :=
  H \ R ⊆ P ∧ P ⊆ H ∧ rgood P c ∧ P.image c ⊆ Finset.range k ∧ (k:ℝ) = (1/2+γ)*n
def literalBefore63 : Prop :=
  ∃ f, rvalid f ∧ ∀ N n r ξ γ ε ρ V H, rsmallHyp f N n r ξ γ ε ρ V H →
    let G := rtwo H
    let U := rU V G ε
    ∃ R P k c, rhalf V G R ξ ∧ rpartCol H R P k c γ n ∧ rnearly (rclass P c) k U U
def literalBefore64 : Prop :=
  ∃ f, rvalid f ∧ ∀ N n r ξ γ ε ρ V H, rsmallHyp f N n r ξ γ ε ρ V H →
    let G := rtwo H
    let U := rU V G ε
    ∀ R P k c, rhalf V G R ξ → rpartCol H R P k c γ n → rnearly (rclass P c) k U U →
    let B := H \ P
    rgraph V B ∧ rmax V B + k ≤ n ∧
    (∀ u ∈ U, rdeg H u + 1 ≤ n ∧ k ≤ rdeg P u + 1) ∧
    (∀ v ∈ V \ U, rdeg B v ≤ rdeg R v ∧ (rdeg R v : ℝ) ≤ ((1-ε)/2+ξ)*n ∧
      ((1-ε)/2+ξ)*n < (n:ℝ)-k) ∧
    rcol B (rmax V B + 1) ∧ rcol H (n+1) ∧
    (∀ a b, rchi P a → rchi B b → rcol H (a+b) ∧ a+b ≤ n+1)
def literalBefore65 : Prop :=
  ∃ f, rvalid f ∧ ∀ N n r ξ γ ε ρ V H, rsmallHyp f N n r ξ γ ε ρ V H →
    let G := rtwo H
    let U := rU V G ε
    let S := U.filter fun u => rdeg G u + 1 < n
    ∀ R P k c, rhalf V G R ξ → rpartCol H R P k c γ n →
    rperfect (rclass P c) k U ∨ rnearly (rclass P c) k U S →
    rmax V (H \ P) + 1 + k ≤ n ∧ rcol H n
def claim_66 : Prop :=
  ∃ f, rvalid f ∧ ∀ N n r ξ γ ε ρ V H, rsmallHyp f N n r ξ γ ε ρ V H →
    rclique V H → Odd n →
    let U := rU V H ε
    let S := U.filter fun u => rdeg H u + 1 < n
    U = V ∧ S = ∅ ∧ ∀ M ⊆ H, rmatch M → ¬ rnearly (fun _ => M) 1 U S
def rlineCol (H : RH) (c : RC) : Prop :=
  ∀ e ∈ H, ∀ g ∈ redges H e, c e ≠ c g
def rsizeOrder (H : RH) (o : RC) : Prop :=
  rorder H o ∧ (∀ e ∈ H, ∀ g ∈ H, g.1.card < e.1.card → o e ≤ o g)
def rgreedy (H : RH) (o c : RC) : Prop :=
  ∀ e ∈ H, let L := ((redges H e).filter fun g => o g ≤ o e).image c
           c e ∉ L ∧ ∀ i < c e, i ∈ L
def rbigHyp (f : ℝ → ℝ) (N n r : ℕ) (σ δ : ℝ) (V : RV) (H : RH) : Prop :=
  rtiers f [[ri N],[ri r],[σ],[δ],[1]] ∧ N ≤ n ∧ rbase n V H ∧ (∀ e ∈ H, r < e.1.card)
def claim_75 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ c d₀ : ℕ, ∀ D d : ℕ, d₀ ≤ d → d ≤ D →
    ∃ V H, rbase ((r-1)^2 * D^2) V H ∧ runif H r ∧ ∀ v ∈ V, d ≤ rdeg H v + c ∧ rdeg H v ≤ d
def rpalette (n r₀ r₁ : ℕ) (V : RV) (H : RH) (β γ ε ρ : ℝ)
    (c : RC) (M A B F : RV) : Prop :=
  let T := rmed H r₀ r₁ ∪ rlarge H r₀
  let U := rU V (rtwo H) ε
  let D := ⌊(1-ρ)*((n:ℝ)-1)⌋₊
  let D' := ⌊10*Real.sqrt γ*D⌋₊
  let I := rDifficult n V U H T β c \ M
  let J := (rhuge H n β).image c \ (M ∪ I)
  let L := (rlarge H r₀).image c \ (M ∪ I ∪ J)
  let P := Finset.range n \ (M ∪ I ∪ J)
  A ⊆ P ∧ A.card = D ∧ (∀ A' ⊆ P, A'.card = D → (L ∩ A').card ≤ (L ∩ A).card) ∧
  B ⊆ P \ A ∧ B.card = D' ∧ F = P \ (A ∪ B)
def claim_80 : Prop :=
  ∃ f, rvalid f ∧ rmain f (fun n V H r₀ r₁ β γ₁ ε₁ ρ₁ σ δ γ₂ _ _ =>
    ∀ c M, rmainHyp n H r₀ r₁ β γ₁ σ δ γ₂ true c M →
    ∀ A B F, rpalette n r₀ r₁ V H β γ₁ ε₁ ρ₁ c M A B F →
    ∀ i ∈ B ∪ F, rclass (rmed H r₀ r₁ ∪ rlarge H r₀) c i = ∅)
def claim_81 : Prop :=
  ∃ f, rvalid f ∧ rmain f (fun n V H r₀ r₁ β γ₁ _ _ σ δ γ₂ ρ₂ ε₂ =>
    ∀ c M, rmainHyp n H r₀ r₁ β γ₁ σ δ γ₂ false c M →
    ∀ A B F, rpalette n r₀ r₁ V H β γ₂ ε₂ ρ₂ c M A B F →
    ∀ i ∈ B ∪ F, rclass (rmed H r₀ r₁ ∪ rlarge H r₀) c i ⊆ rlarge H r₀ \ rhuge H n β ∧
      (rcc (rmed H r₀ r₁ ∪ rlarge H r₀) c i : ℝ) ≤ β*n)

theorem rmonid : rvalid id := by
  exact ⟨fun x hx h => ⟨hx,h⟩, fun _ _ _ h _ => h⟩

theorem rinterval {x : ℝ} {L : List (List ℝ)}
    (h : rtiers id L) (m : [x] ∈ L) : 0 < x ∧ x ≤ 1 :=
  h.1 [x] m x (by simp)

theorem rfinCover {M : RH} (hm : rmatch M) : (rcover M).card = ∑ e ∈ M, e.1.card := by
  apply Finset.card_biUnion
  exact fun e he g hg h => hm e he g hg h

theorem rAllInter {H : RH} (hint : ∀ e ∈ H, ∀ g ∈ H, e ≠ g → (e.1 ∩ g.1).Nonempty) :
    rchi H H.card := by
  let F := Fintype.equivFin (↥H)
  let c : RC := fun e => if he : e ∈ H then (F ⟨e,he⟩).val else 0
  have hin : Set.InjOn c (H : Set RE) := by
    intro x hx y hy h
    have he : (F ⟨x,hx⟩).val = (F ⟨y,hy⟩).val := by
      change x ∈ H at hx
      change y ∈ H at hy
      simpa [c,hx,hy] using h
    exact congrArg Subtype.val (F.injective (Fin.ext he))
  constructor
  · refine ⟨c, ?_, ?_⟩
    · intro a e he g hg ne
      exact (ne (hin (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hg).1 ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hg).2.symm))).elim
    · exact_mod_cast (Finset.card_image_le (s := H) (f := c))
  · intro q hq
    apply le_of_eq
    symm
    apply Finset.card_image_iff.mpr
    intro e he g hg heq
    by_contra ne
    obtain ⟨v,hv⟩ := hint e he g hg ne
    exact (Finset.disjoint_left.mp
      (hq (q g) e (Finset.mem_filter.mpr ⟨he,heq⟩) g (Finset.mem_filter.mpr ⟨hg,rfl⟩) ne))
        (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2
theorem rFinBound (M : ℕ) (hm : 0 < M) :
    0 < ri M ∧ ri M ≤ 1 := by
  have h : (1:ℝ) ≤ M := by exact_mod_cast hm
  unfold ri
  exact ⟨by positivity, (div_le_iff₀ (by positivity : (0:ℝ)<M)).mpr (by simpa using h)⟩

theorem rnbr_mem {G : RH} {v w : ℕ} :
    w ∈ rnbr G v ↔ w ≠ v ∧ ∃ e ∈ G, v ∈ e.1 ∧ w ∈ e.1 := by
  simp only [rnbr,rcover,Finset.mem_sdiff,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_singleton]
  constructor
  · rintro ⟨⟨e,⟨he,hv⟩,hw⟩,hne⟩
    exact ⟨hne,e,he,hv,hw⟩
  · rintro ⟨hne,e,he,hv,hw⟩
    exact ⟨⟨e,⟨he,hv⟩,hw⟩,hne⟩
theorem rnbr_mono {A B : RH} (h : A ⊆ B) (v : ℕ) : rnbr A v ⊆ rnbr B v := by
  intro w hw
  obtain ⟨hne,e,he,hv,h⟩ := rnbr_mem.mp hw
  exact rnbr_mem.mpr ⟨hne,e,‹A ⊆ B› he,hv,h⟩
theorem rnbr_sub {V : RV} {G : RH} (h : rmult V G) (v : ℕ) : rnbr G v ⊆ V.erase v := by
  intro w hw
  obtain ⟨hne,e,he,_,hm⟩ := rnbr_mem.mp hw
  exact Finset.mem_erase.mpr ⟨hne,h.1 e he hm⟩

def rstarAt (G : RH) (v : ℕ) := G.filter fun e => v ∈ e.1
theorem rnbr_card {V : RV} {G : RH} (h : rmult V G) (v : ℕ) :
    (rnbr G v).card = ∑ e ∈ rstarAt G v, (e.1.card - 1) := by
  have ha : rnbr G v = (rstarAt G v).biUnion (fun e => e.1.erase v) := by
    ext w
    rw [rnbr_mem,Finset.mem_biUnion]
    constructor
    · rintro ⟨ne,e,he,hv,hw⟩
      exact ⟨e,Finset.mem_filter.mpr ⟨he,hv⟩,Finset.mem_erase.mpr ⟨ne,hw⟩⟩
    · rintro ⟨e,he,hw⟩
      exact ⟨(Finset.mem_erase.mp hw).1,e,(Finset.mem_filter.mp he).1,
        (Finset.mem_filter.mp he).2,(Finset.mem_erase.mp hw).2⟩
  rw [ha,Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun _ he =>
      Finset.card_erase_of_mem (Finset.mem_filter.mp he).2
  · intro e he g hg hne
    obtain ⟨he₁,he₂⟩ := Finset.mem_filter.mp he
    obtain ⟨hg₁,hg₂⟩ := Finset.mem_filter.mp hg
    refine Finset.disjoint_left.mpr ?_
    intro w hw hw'
    obtain ⟨ne,he'⟩ := Finset.mem_erase.mp hw
    exact ne (Finset.card_le_one.mp (h.2 e he₁ g hg₁ hne) w
      (Finset.mem_inter.mpr ⟨he',(Finset.mem_erase.mp hw').2⟩) v
      (Finset.mem_inter.mpr ⟨he₂,hg₂⟩))
theorem rnbr_deg {V : RV} {G : RH} {k : ℕ} (h : rmult V G) (hu : runif G (k+1)) (v : ℕ) :
    (rnbr G v).card = rdeg G v * k := by
  rw [rnbr_card h]
  calc
    _ = ∑ _e ∈ rstarAt G v, k :=
      Finset.sum_congr rfl fun e he => by rw [hu e (Finset.mem_filter.mp he).1];omega
    _ = rdeg G v * k := by rw [Finset.sum_const,smul_eq_mul];rfl
theorem rnbr_graph {V : RV} {G : RH} (h : rgraph V G) (v : ℕ) :
    (rnbr G v).card = rdeg G v := by
  simpa using rnbr_deg (k := 1) h.1.1 h.2 v
theorem rgraph_sub {V : RV} {G R : RH} (h : rgraph V G) (s : R ⊆ G) : rgraph V R :=
  ⟨⟨⟨fun e he => h.1.1.1 e (s he),fun e he g hg => h.1.1.2 e (s he) g (s hg)⟩,
    fun _ he _ hg => h.1.2 (s he) (s hg)⟩,fun e he => h.2 e (s he)⟩
theorem rtwo_graph {V : RV} {H : RH} (h : rmult V H) : rgraph V (rtwo H) := by
  refine ⟨⟨⟨fun e he => h.1 e (Finset.mem_filter.mp he).1,
     fun e he g hg => h.2 e (Finset.mem_filter.mp he).1 g (Finset.mem_filter.mp hg).1⟩,?_⟩,
     fun _ he => (Finset.mem_filter.mp he).2⟩
  intro e he g hg eq
  by_contra hne
  have hm := h.2 e (Finset.mem_filter.mp he).1 g (Finset.mem_filter.mp hg).1 hne
  change e.1 = g.1 at eq
  rw [←eq,Finset.inter_self,(Finset.mem_filter.mp he).2] at hm
  omega

theorem refute_claim_7 : ¬ claim_7 := by
  rintro ⟨f,hf,h⟩
  have h₃ := rFinBound 3 (by decide)
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (hf.1 _ h₃.1 h₃.2).1
  let N := m+1
  have hN : 0 < N := Nat.succ_pos m
  have hN' : ri N ≤ f (ri 3) := by simpa [N,ri] using hm.le
  have t : rtiers f [[ri N,ri N,ri N],[ri 3]] := by
    simp [rtiers,rFinBound N hN,rFinBound 3 (by decide),hN']
  let V := Finset.range N
  let H : RH := {(∅,0)}
  have hl : rmult V H := by simp [rmult,H]
  have hd : rlim V H N := by simp [rlim,rdeg,H,Finset.filter_singleton]
  have hs : ∀ e ∈ H, e.1.card ≤ 3 := by simp [H]
  obtain ⟨W,K,_,_,_,e1,_⟩ := h N N N 3 N N N t le_rfl le_rfl le_rfl le_rfl V H
    (Finset.card_range N) hl hd hs
  have bad := (e1 ∅).1
  simp [rcopies,rtrace,H] at bad
theorem prove_claim_59 : claim_59 := by
  rintro V H _ hl ⟨v,hv,hs⟩
  let W := V.erase v
  let f := fun w : ℕ => ({v,w} : RV)
  have injective : Set.InjOn f (↑W : Set ℕ) := by
    intro x hx y hy e
    have hc : x ∈ f y := e ▸ (show x ∈ f x from by simp [f])
    exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hc).resolve_left (Finset.mem_erase.mp hx).1)
  have hw : W ∉ W.image f := by
    intro h
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp h
    have hw : v ∈ W := hx ▸ (show v ∈ f x from by simp [f])
    exact (Finset.notMem_erase v V) hw
  have hc : H.card = V.card := by
    calc
     H.card = (H.image Prod.fst).card := (Finset.card_image_iff.mpr hl.2).symm
     _ = (insert W (W.image f)).card := by rw [hs]
     _ = W.card+1 := by rw [Finset.card_insert_of_notMem hw, Finset.card_image_iff.mpr injective]
     _ = V.card := Finset.card_erase_add_one hv
  have hcase (e : RE) (he : e ∈ H) : e.1 = W ∨ ∃ x ∈ W, f x = e.1 := by
    have h := Finset.mem_image_of_mem (f := Prod.fst) he
    rw [hs, Finset.mem_insert, Finset.mem_image] at h
    exact h
  rw [← hc]
  apply rAllInter
  intro e he g hg hne
  rcases hcase e he with he'|⟨x,hx,hx'⟩ <;> rcases hcase g hg with hg'|⟨y,hy,hy'⟩
  · exact (hne (hl.2 he hg (he'.trans hg'.symm))).elim
  · exact ⟨y, by simp [he',←hy',f,hy]⟩
  · exact ⟨x, by simp [hg',←hx',f,hx]⟩
  · exact ⟨v, by simp [←hx',←hy',f]⟩
theorem rtyp_mono {V : RV} {G R : RH} {F : RF} {ρ γ g : ℝ}
    (ht : rtyp V G R F ρ γ) (hle : γ ≤ g) : rtyp V G R F ρ g := by
  intro S hS v hv
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := ht S hS v hv
  have h := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (α := ℝ) V.card)
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem rnbr_loss {V : RV} {G R P : RH} {v : ℕ} (h : rgraph V G)
    (hr : R ⊆ G) (s : RV → RV)
    (hs : ∀ A B : RV, A ⊆ B → s A ⊆ s B)
    (hd : ∀ A B : RV, s A \ s B ⊆ A \ B) (hp : P ⊆ R) :
    (s (rnbr R v)).card ≤ rdeg (R \ P) v + (s (rnbr P v)).card ∧
    (s (rnbr P v)).card ≤ (s (rnbr R v)).card := by
  have hg : rgraph V (R \ P) := rgraph_sub h (fun _ he => hr (Finset.mem_sdiff.mp he).1)
  have hsub : s (rnbr R v) \ s (rnbr P v) ⊆ rnbr (R \ P) v := by
    intro w hw
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp (hd _ _ hw)
    obtain ⟨ne,e,he,hv,hm⟩ := rnbr_mem.mp ha
    exact rnbr_mem.mpr ⟨ne,e,Finset.mem_sdiff.mpr ⟨he,fun hh =>
      hb (rnbr_mem.mpr ⟨ne,e,hh,hv,hm⟩)⟩,hv,hm⟩
  rw [← rnbr_graph hg]
  exact ⟨Finset.card_le_card_sdiff_add_card.trans
    (Nat.add_le_add_right (Finset.card_le_card hsub) _),
    Finset.card_le_card (hs _ _ (rnbr_mono hp v))⟩

theorem rnear_loss {n x y z : ℕ} {ρ γ α : ℝ}
    (h : rnear x ρ (γ*n)) (hc : x ≤ z+y ∧ y ≤ x) (hz : (z:ℝ) ≤ α*n) (ha : 0 ≤ α) :
    rnear y ρ ((γ+α)*n) := by
  have h1 : (x:ℝ) ≤ z+(y:ℝ) := by exact_mod_cast hc.1
  have h2 : (y:ℝ) ≤ x := by exact_mod_cast hc.2
  have h3 := mul_nonneg ha (Nat.cast_nonneg (α := ℝ) n)
  rcases h with ⟨h4,h5⟩
  constructor <;> linarith

theorem prove_claim_27 : claim_27 := by
  intro ξ γ ρ ε _ _ _ _ V H h F _ R hr
  rcases hr with ⟨hr,ht,hu⟩
  constructor
  · intro g hg _
    exact ⟨hr,rtyp_mono ht hg.le,hu⟩
  intro P α hp hd
  refine ⟨hp.trans hr,?_,?_⟩
  · intro X hX v hv
    have hα : 0 ≤ α := by
      have hc : (0:ℝ) < V.card := by exact_mod_cast Finset.card_pos.mpr ⟨v,hv⟩
      exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (hd v hv)) hc
    have hg := rtwo_graph h
    have hg' : R ⊆ rtwo H := fun _ he => (Finset.mem_filter.mp (hr he)).1
    obtain ⟨h1,h2⟩ := ht X hX v hv
    constructor
    · exact rnear_loss h1
        (rnbr_loss hg hg' (fun A => A ∩ X) (by intro A B hh; exact Finset.inter_subset_inter hh (by rfl))
          (by intro A B v hv; simp only [Finset.mem_sdiff,Finset.mem_inter] at hv ⊢; tauto) hp)
        (hd v hv) hα
    · exact rnear_loss h2
        (rnbr_loss hg hg' (fun A => A \ X)
          (by intro A B hh a ha; exact Finset.mem_sdiff.mpr ⟨hh (Finset.mem_sdiff.mp ha).1,(Finset.mem_sdiff.mp ha).2⟩)
          (by intro A B v hv; simp only [Finset.mem_sdiff] at hv ⊢; tauto) hp)
        (hd v hv) hα
  · intro S T hh
    apply le_trans _ (hu S T hh)
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl _) hp)
theorem rinc_sum (X : RV) (H : RH) :
    ∑ v ∈ X, rdeg H v = ∑ e ∈ H, (X ∩ e.1).card := by
  calc
   _ = ∑ v ∈ X, ∑ e ∈ H, if v ∈ e.1 then (1:ℕ) else 0 := by
     simp [rdeg]
   _ = ∑ e ∈ H, ∑ v ∈ X, if v ∈ e.1 then (1:ℕ) else 0 := Finset.sum_comm
   _ = _ := by
     apply Finset.sum_congr rfl
     intro e he
     rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
     congr 1

theorem rfullNbr {V : RV} {H : RH} (h : rmult V H)
    (ha : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → radj H v w) (v : ℕ) (hv : v ∈ V) :
    rnbr H v = V.erase v := by
  apply Finset.Subset.antisymm (rnbr_sub h v)
  intro w hw
  obtain ⟨ne,hw⟩ := Finset.mem_erase.mp hw
  exact rnbr_mem.mpr ⟨ne,(ha v hv w hw ne.symm).2⟩

theorem prove_claim_58 : claim_58 := by
  rintro V H k ⟨hk,⟨hn,hl⟩,hu,ha⟩
  have hd (v : ℕ) (hv : v ∈ V) : rdeg H v = k+1 := by
    have h1 := Finset.card_erase_add_one hv
    rw [←rfullNbr hl.1 ha v hv, rnbr_deg hl.1 hu,hn] at h1
    apply Nat.eq_of_mul_eq_mul_right (by omega : k > 0)
    nlinarith
  have hcard : H.card = V.card := by
    have a := rinc_sum V H
    have b : (∑ v ∈ V, rdeg H v) = ∑ _v ∈ V, (k+1) := Finset.sum_congr rfl hd
    have c : (∑ e ∈ H, (V ∩ e.1).card) = ∑ _e ∈ H, (k+1) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.inter_eq_right.mpr (hl.1.1 e he),hu e he]
    rw [b,c,Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul] at a
    exact Nat.eq_of_mul_eq_mul_right (by omega : k+1>0) a.symm
  have hmeet : ∀ e ∈ H, ∀ g ∈ H, e ≠ g → (e.1 ∩ g.1).Nonempty := by
    intro e he g hg hne
    by_contra hb
    have hi := rinc_sum e.1 H
    have hm : (∑ v ∈ e.1, rdeg H v) = ∑ _v ∈ e.1, (k+1) :=
      Finset.sum_congr rfl (fun v hv => hd v (hl.1.1 e he hv))
    rw [hm,Finset.sum_const,smul_eq_mul,hu e he] at hi
    have lt : (∑ j ∈ H.erase e, (e.1 ∩ j.1).card) < ∑ _j ∈ H.erase e, 1 := by
      apply Finset.sum_lt_sum
      · intro j hj
        exact hl.1.2 e he j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm
      · exact ⟨g,Finset.mem_erase.mpr ⟨hne.symm,hg⟩, by
          rw [Finset.not_nonempty_iff_eq_empty.mp hb];simp⟩
    rw [Finset.sum_const,smul_eq_mul,mul_one] at lt
    rw [← Finset.add_sum_erase H (fun j => (e.1 ∩ j.1).card) he, Finset.inter_self,hu e he] at hi
    have hc := Finset.card_erase_add_one he
    rw [hcard,hn] at hc
    nlinarith
  refine ⟨hcard,hmeet,?_⟩
  rw [← hcard]
  exact rAllInter hmeet
theorem prove_claim_66 : claim_66 := by
  refine ⟨id,rmonid,?_⟩
  rintro N n r ξ γ ε ρ V H ⟨hlev,hN,⟨hn,hl⟩,_⟩ ⟨hg,ha⟩ hodd
  have hchain := hlev.2
  simp at hchain
  have hε : ri N ≤ ε := by linarith
  have hpos : 0 < ri N := (hlev.1 [ri N] (by simp) _ (by simp)).1
  have hN' : 0 < N := Nat.pos_of_ne_zero (by intro h; simp [h,ri] at hpos)
  have hnc : (N:ℝ) ≤ n := by exact_mod_cast hN
  have hu : rU V H ε = V := by
    apply Finset.filter_true_of_mem
    intro v hv
    have h1 := Finset.card_erase_add_one hv
    rw [←rfullNbr hl.1 ha v hv,rnbr_graph hg,hn] at h1
    have h2 : (rdeg H v:ℝ) + 1 = n := by exact_mod_cast h1
    have he : 1 ≤ ε*n := by
      have a := (div_le_iff₀ (by positivity : (0:ℝ)<N)).mp hε
      exact a.trans (mul_le_mul_of_nonneg_left hnc (hpos.le.trans hε))
    change (1-ε)*V.card ≤ (rdeg H v:ℝ)
    rw [hn]
    linarith
  have hs : (V.filter fun u => rdeg H u + 1 < n) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro v hv
    have h1 := Finset.card_erase_add_one hv
    rw [←rfullNbr hl.1 ha v hv,rnbr_graph hg,hn] at h1
    exact not_lt.mpr h1.ge
  dsimp only
  rw [hu,hs]
  refine ⟨rfl,rfl,?_⟩
  intro M hM hm h
  have hcov : rcover M = V := by
    apply Finset.Subset.antisymm
    · intro v hv
      obtain ⟨e,he,hv⟩ := Finset.mem_biUnion.mp hv
      exact hl.1.1 e (hM he) hv
    · intro v hv
      by_contra hh
      exact Finset.notMem_empty v ((h.2 0 (by decide)).2 (Finset.mem_sdiff.mpr ⟨hv,hh⟩))
  have hs2 : (∑ e ∈ M, e.1.card) = ∑ _e ∈ M, 2 :=
    Finset.sum_congr rfl (fun e he => hg.2 e (hM he))
  have he := rfinCover hm
  rw [hcov,hn,hs2,Finset.sum_const,smul_eq_mul] at he
  obtain ⟨m,hm'⟩ := hodd
  omega
theorem rtwo_mem {e : RE} (he : e.1.card = 2) {x y : ℕ} (hx : x ∈ e.1) (hy : y ∈ e.1) (hne : x ≠ y) :
    e.1 = {x,y} := by
  symm
  refine Finset.eq_of_subset_of_card_le (show ({x,y} : RV) ⊆ e.1 from by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact hx
    · exact hy) ?_
  simp [he,hne]

theorem rbip_symm {A B : RV} {G : RH} (h : rbip A B G) : rbip B A G := by
  rcases h with ⟨hg,hd,hc⟩
  refine ⟨by rwa [Finset.union_comm],hd.symm,?_⟩
  exact (show rcut G B A = rcut G A B from by ext; simp [rcut,and_comm]).trans hc

theorem rbip_nbr {A B : RV} {G : RH} (h : rbip A B G) {x : ℕ} (hx : x ∈ A) :
    rnbr G x ⊆ B := by
  intro y hy
  obtain ⟨hne,e,he,hx',hy'⟩ := rnbr_mem.mp hy
  have hh : e ∈ rcut G A B := by rw [h.2.2];exact he
  obtain ⟨w,hw⟩ := (Finset.mem_filter.mp hh).2.2
  obtain ⟨hw,hw'⟩ := Finset.mem_inter.mp hw
  rw [rtwo_mem (h.1.2 e he) hx' hy' hne.symm,Finset.mem_insert,Finset.mem_singleton] at hw
  rcases hw with rfl|rfl
  · exact (Finset.disjoint_left.mp h.2.1 hx hw').elim
  · exact hw'
def rnbd (G : RH) (S : RV) := S.biUnion (rnbr G)
theorem rnbd_sub {A B S : RV} {G : RH} (h : rbip A B G) (s : S ⊆ A) : rnbd G S ⊆ B := by
  intro w hw
  obtain ⟨x,hx,hx'⟩ := Finset.mem_biUnion.mp hw
  exact rbip_nbr h (s hx) hx'

theorem rhall {A B : RV} {G : RH} (h : rbip A B G)
    (bound : ∀ S ⊆ A, S.card ≤ (rnbd G S).card) : rsaturate A G := by
  have top : ∀ I : Finset (↥A), I.card ≤ (I.biUnion (fun i => rnbr G i.val)).card := by
    intro I
    have hs : I.image Subtype.val ⊆ A := by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      exact x.property
    have hh := bound _ hs
    rw [Finset.card_image_of_injective _ Subtype.val_injective, rnbd,Finset.image_biUnion] at hh
    exact hh
  obtain ⟨f,hf,hh⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun i : ↥A => rnbr G i.val)).mp top
  have mem (i : ↥A) : f i ∈ B := rbip_nbr h i.property (hh i)
  have get (i : ↥A) : ∃ e ∈ G, e.1 = {i.val, f i} := by
    obtain ⟨hne,e,he,hx,hy⟩ := rnbr_mem.mp (hh i)
    exact ⟨e,he,rtwo_mem (h.1.2 e he) hx hy hne.symm⟩
  choose e he hem using get
  refine ⟨Finset.univ.image e,?_,?_,?_⟩
  · intro g hg
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
    exact he i
  · intro p hp q hq hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    rw [hem,hem]
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with hy|hy
    · exact hne (congrArg e (Subtype.ext hy))
    · exact Finset.disjoint_left.mp h.2.1 i.property (by rw [hy];exact mem j)
    · exact Finset.disjoint_left.mp h.2.1 j.property (by rw [←hy];exact mem i)
    · exact hne (congrArg e (hf hy))
  · intro x hx
    let i : ↥A := ⟨x,hx⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨e i, Finset.mem_image_of_mem e (Finset.mem_univ i), by rw [hem];exact Finset.mem_insert_self _ _⟩

theorem prove_claim_37 : claim_37 := by
  intro A B G h hsize hd
  apply rhall h
  intro S hs
  by_contra! hh
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt hh)
  have hdeg : rdeg G v ≤ (rnbd G S).card := by
    rw [←rnbr_graph h.1]
    exact Finset.card_le_card (fun _ hv' => Finset.mem_biUnion.mpr ⟨v,hv,hv'⟩)
  have hnot : ¬ B ⊆ rnbd G S := fun he =>
    hh.not_ge ((Finset.card_le_card hs).trans (hsize.trans (Finset.card_le_card he)))
  obtain ⟨w,hw,hwn⟩ := Finset.not_subset.mp hnot
  have hs' : rnbr G w ⊆ A \ S := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨rbip_nbr (rbip_symm h) hw hu,?_⟩
    intro huh
    obtain ⟨ne,e,he,hw',hu'⟩ := rnbr_mem.mp hu
    exact hwn (Finset.mem_biUnion.mpr ⟨u,huh,rnbr_mem.mpr ⟨ne.symm,e,he,hu',hw'⟩⟩)
  have hw' := Finset.card_le_card hs'
  rw [rnbr_graph h.1] at hw'
  have hsum := hd v (hs hv) w hw
  have := Finset.card_sdiff_add_card_eq_card hs
  omega
theorem rcut_sum {A B S : RV} {G : RH} (h : rbip A B G) (hs : S ⊆ A) :
    (∑ v ∈ S, rdeg G v) ≤ (rcut G S (rnbd G S)).card := by
  have dis : Set.PairwiseDisjoint (↑S : Set ℕ) (rstarAt G) := by
    intro u hu v hv hne
    refine Finset.disjoint_left.mpr ?_
    intro e he he'
    obtain ⟨hg,h1⟩ := Finset.mem_filter.mp he
    have h2 := (Finset.mem_filter.mp he').2
    exact Finset.disjoint_left.mp h.2.1 (hs hv)
      (rbip_nbr h (hs hu) (rnbr_mem.mpr ⟨hne.symm,e,hg,h1,h2⟩))
  have sub : S.biUnion (rstarAt G) ⊆ rcut G S (rnbd G S) := by
    intro e he
    obtain ⟨v,hv,hv'⟩ := Finset.mem_biUnion.mp he
    obtain ⟨hg,hx⟩ := Finset.mem_filter.mp hv'
    have hi : e ∈ rcut G A B := by rw [h.2.2];exact hg
    obtain ⟨w,hw⟩ := (Finset.mem_filter.mp hi).2.2
    obtain ⟨hy,hw⟩ := Finset.mem_inter.mp hw
    have ne : w ≠ v := by
      rintro rfl
      exact Finset.disjoint_left.mp h.2.1 (hs hv) hw
    exact Finset.mem_filter.mpr ⟨hg, ⟨v, Finset.mem_inter.mpr ⟨hx,hv⟩⟩,
      ⟨w,Finset.mem_inter.mpr ⟨hy,Finset.mem_biUnion.mpr ⟨v,hv,rnbr_mem.mpr ⟨ne,e,hg,hx,hy⟩⟩⟩⟩⟩
  have c := Finset.card_le_card sub
  rw [Finset.card_biUnion dis] at c
  exact c
theorem prove_claim_30 : claim_30 := by
  refine ⟨id,rmonid,?_⟩
  intro ξ ρ h A B G hg hu hv hd
  have hρ := (h.1 [ρ] (by simp) ρ (by simp)).1
  have hξ := (h.1 [ξ] (by simp) ξ (by simp)).1
  have hle : ξ ≤ ρ := by simpa using h.2
  apply rhall hg
  intro S hs
  by_contra! hn
  let T := rnbd G S
  have hT := rnbd_sub hg hs
  obtain ⟨v,hv'⟩ := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt hn)
  have hm : rdeg G v ≤ T.card := by
    rw [←rnbr_graph hg.1]
    exact Finset.card_le_card (fun _ hw => Finset.mem_biUnion.mpr ⟨v,hv',hw⟩)
  have hm' : (rdeg G v : ℝ) ≤ T.card := by exact_mod_cast hm
  have ht : 2*ρ*A.card ≤ T.card := (hd v (hs hv')).trans hm'
  have hn' : (T.card : ℝ) < S.card := by exact_mod_cast hn
  have hdv := (le_div_iff₀ hξ).mp hv
  have ht' : ξ*(A ∪ B).card ≤ T.card := by
    have := mul_nonneg hρ.le (Nat.cast_nonneg (α := ℝ) A.card)
    linarith
  have hc : rcuttest (A ∪ B) S T ξ :=
    ⟨hs.trans Finset.subset_union_left,hT.trans Finset.subset_union_right,
     Finset.disjoint_left.mpr (fun _ hx hy => Finset.disjoint_left.mp hg.2.1 (hs hx) (hT hy)),
     ht'.trans hn'.le,ht'⟩
  have hb : (2*ρ*A.card)*S.card ≤ ((rcut G S T).card : ℝ) := by
    calc
      _ = ∑ _v ∈ S, 2*ρ*(A.card:ℝ) := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ w ∈ S, (rdeg G w : ℝ) := Finset.sum_le_sum (fun w hw => hd w (hs hw))
      _ ≤ _ := by exact_mod_cast rcut_sum hg hs
  have hs' : (S.card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_le_card hs
  have hps : (0:ℝ) < S.card := lt_of_le_of_lt (Nat.cast_nonneg _) hn'
  have hk : (ρ+ξ)*(S.card:ℝ)*T.card < (2*ρ*A.card)*S.card := by
    calc
      _ ≤ (2*ρ)*S.card*T.card := by gcongr;linarith
      _ < (2*ρ)*S.card*A.card := mul_lt_mul_of_pos_left (hn'.trans_le hs') (by positivity)
      _ = _ := by ring
  exact hk.not_ge (hb.trans (hu S T hc))
theorem rmaxoverlap {P A L : RV} {k : ℕ} (hl : L ⊆ P) (ha : A ⊆ P)
    (hk : A.card = k) (h : L.card ≤ k)
    (hm : ∀ X ⊆ P, X.card = k → (L ∩ X).card ≤ (L ∩ A).card) : L ⊆ A := by
  obtain ⟨X,hx,hp,hc⟩ := Finset.exists_subsuperset_card_eq hl h
    (hk ▸ Finset.card_le_card ha)
  have hh := hm X hp hc
  rw [Finset.inter_eq_left.mpr hx] at hh
  have he : L ∩ A = L := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hh
  exact Finset.inter_eq_left.mp he

theorem rhalfvalid : rvalid (fun x => x/2) := by
  constructor
  · intro x hx hi
    constructor <;> linarith
  · intro x y _ h _
    linarith

theorem rDlarge {N n r₀ r₁ : ℕ} {ξ β κ γ₁ ε₁ ρ σ δ γ₂ ρ₂ ε₂ : ℝ}
    (h : rtiers (fun x => x/2)
      [[ri N],[ri r₀],[ξ],[ri r₁],[β],[κ],[γ₁],[ε₁],[ρ],[σ],[δ],[γ₂],[ρ₂],[ε₂],[1]])
    (hn : N ≤ n) {k : ℕ} (hk : (k:ℝ) ≤ (1-σ)*n) :
    k ≤ ⌊(1-ρ)*((n:ℝ)-1)⌋₊ := by
  have hp := (h.1 [ri N] (by simp) (ri N) (by simp)).1
  have hN : 0 < N := Nat.pos_of_ne_zero (by intro he; simp [he,ri] at hp)
  have hseq := h.2
  simp at hseq
  have hρ : ri N ≤ ρ := by linarith
  have hs : ρ ≤ σ/2 := by linarith
  have hnc : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hm : 1 ≤ ρ*n := ((div_le_iff₀ (by positivity : (0:ℝ)<N)).mp hρ).trans
    (mul_le_mul_of_nonneg_left hnc (hp.le.trans hρ))
  apply Nat.le_floor
  have hx := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) n)
  linarith

theorem rrest {P A B F : RV} (hb : B ⊆ P \ A) (hf : F = P \ (A ∪ B)) {i : ℕ}
    (hi : i ∈ B ∪ F) : i ∈ P \ A := by
  rcases Finset.mem_union.mp hi with h|h
  · exact hb h
  · rw [hf] at h
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_sdiff.mpr ⟨h₁,fun hi => h₂ (Finset.mem_union_left B hi)⟩
theorem prove_claim_80 : claim_80 := by
  refine ⟨fun x => x/2,rhalfvalid,?_⟩
  intro N n r₀ r₁ ξ β κ γ₁ ε₁ ρ₁ σ δ γ₂ ρ₂ ε₂ ht hn V H _ _ c M hc A B F h i hi
  obtain ⟨hcol,_,hbr⟩ := hc
  have ha := (hbr.resolve_right (by simp)).2
  let I := rDifficult n V (rU V (rtwo H) ε₁) H (rmed H r₀ r₁ ∪ rlarge H r₀) β c \ M
  let J := (rhuge H n β).image c \ (M ∪ I)
  let L := (rlarge H r₀).image c \ (M ∪ I ∪ J)
  let P := Finset.range n \ (M ∪ I ∪ J)
  obtain ⟨haP,hk,hmax,hb,_,hf⟩ := h
  have hsub : (rlarge H r₀).image c ⊆ (rmed H r₀ r₁ ∪ rlarge H r₀).image c :=
    Finset.image_mono c Finset.subset_union_right
  have hl : L ⊆ P := by
    intro x hx
    obtain ⟨hx,hy⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hcol (hsub hx),hy⟩
  have hk' : (L.card:ℝ) ≤ (1-σ)*n := by
    apply le_trans _ ha.1.2
    exact_mod_cast Finset.card_le_card (show L ⊆ _ from
      (show L ⊆ (rlarge H r₀).image c from fun _ hx => (Finset.mem_sdiff.mp hx).1).trans hsub)
  have hlA := rmaxoverlap hl haP hk (rDlarge ht hn hk') hmax
  obtain ⟨hp,hana⟩ := Finset.mem_sdiff.mp (rrest hb hf hi)
  have he : i ∉ M ∪ I ∪ J := (Finset.mem_sdiff.mp hp).2
  apply Finset.filter_eq_empty_iff.mpr
  intro e he' heq
  rcases Finset.mem_union.mp he' with hm|hlg
  · have hm' := ha.2.2.2.1 (Finset.mem_image_of_mem c (show e ∈ rmed (rmed H r₀ r₁ ∪ rlarge H r₀) r₀ r₁ from
          Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hm,(Finset.mem_filter.mp hm).2⟩))
    rw [heq] at hm'
    exact he (Finset.mem_union_left J (Finset.mem_union_left I hm'))
  · exact hana (hlA (Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨e,hlg,heq⟩,he⟩))
theorem prove_claim_81 : claim_81 := by
  refine ⟨id,rmonid,?_⟩
  intro N n r₀ r₁ ξ β κ γ₁ ε₁ ρ₁ σ δ γ₂ ρ₂ ε₂ _ _ V H _ _ c M hc A B F h i hi
  have ha := (hc.2.2.resolve_left (by simp)).2
  obtain ⟨_,_,_,hb,_,hf⟩ := h
  obtain ⟨hp,_⟩ := Finset.mem_sdiff.mp (rrest hb hf hi)
  have he := (Finset.mem_sdiff.mp hp).2
  constructor
  · intro e hg
    obtain ⟨hg,heq⟩ := Finset.mem_filter.mp hg
    refine Finset.mem_sdiff.mpr ⟨?_,?_⟩
    · rcases Finset.mem_union.mp hg with hm|hl
      · have hm' := ha.2.2.2.2.1 (Finset.mem_image_of_mem c (show e ∈ rmed (rmed H r₀ r₁ ∪ rlarge H r₀) r₀ r₁ from
            Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hm,(Finset.mem_filter.mp hm).2⟩))
        rw [heq] at hm'
        exact (he (Finset.mem_union_left _ (Finset.mem_union_left _ hm'))).elim
      · exact hl
    · intro hhuge
      exact he (Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨e,hhuge,heq⟩,fun hh => he (Finset.mem_union_left _ hh)⟩))
  · apply ha.2.2.2.2.2.2 i
    · exact fun hM => he (Finset.mem_union_left _ (Finset.mem_union_left _ hM))
    · intro heq
      obtain ⟨e,hehuge,hci⟩ := Finset.mem_image.mp heq
      obtain ⟨heT,hsize⟩ := Finset.mem_filter.mp hehuge
      have heH : e ∈ H := by
        rcases Finset.mem_union.mp heT with hm|hl
        · exact (Finset.mem_filter.mp hm).1
        · exact (Finset.mem_filter.mp hl).1
      have heHuge : e ∈ rhuge H n β := Finset.mem_filter.mpr ⟨heH,hsize⟩
      exact he (Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨e,heHuge,hci⟩,
          fun hh => he (Finset.mem_union_left _ hh)⟩))
theorem rdeg_sdiff {H R : RH} (h : R ⊆ H) (v : ℕ) : rdeg (H \ R) v + rdeg R v = rdeg H v := by
  have hh : rstarAt (H \ R) v = rstarAt H v \ rstarAt R v := by
    ext e
    simp only [rstarAt,Finset.mem_filter,Finset.mem_sdiff]
    tauto
  change (rstarAt (H \ R) v).card + (rstarAt R v).card = (rstarAt H v).card
  rw [hh]
  exact Finset.card_sdiff_add_card_eq_card (show rstarAt R v ⊆ rstarAt H v from Finset.filter_subset_filter _ h)
theorem rdeg_mono {H R : RH} (h : R ⊆ H) (v : ℕ) : rdeg R v ≤ rdeg H v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)
theorem rgraph_deg {V : RV} {G : RH} (h : rgraph V G) {v : ℕ} (hv : v ∈ V) :
    rdeg G v + 1 ≤ V.card := by
  rw [←rnbr_graph h]
  exact (Nat.add_le_add_right (Finset.card_le_card (rnbr_sub h.1.1 v)) 1).trans
    (Finset.card_erase_add_one hv).le

theorem rtwo_deg {V : RV} {H : RH} (h : rlin V H) {v : ℕ} (hv : v ∈ V) :
    2*rdeg H v ≤ V.card+1+rdeg (rtwo H) v := by
  let A := rstarAt H v
  let S := A.filter (fun e => e.1.card = 1)
  have one {e : RE} (he : e ∈ S) : e.1 = {v} := by
    obtain ⟨he,hc⟩ := Finset.mem_filter.mp he
    have hm := (Finset.mem_filter.mp he).2
    symm
    exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hm) (by simpa using hc.le)
  have hs : S.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e he g hg
    exact h.2 (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1 ((one he).trans (one hg).symm)
  have hi : (A.filter fun e => e.1.card = 2) = rstarAt (rtwo H) v := by
    ext e
    simp [A,rstarAt,rtwo,and_assoc,and_comm]
  have hsum : (∑ _e ∈ A, 2) ≤ ∑ e ∈ A, ((e.1.card-1) +
      (if e.1.card = 2 then 1 else 0) + (if e.1.card = 1 then 2 else 0)) := by
    apply Finset.sum_le_sum
    intro e he
    have hx : 0 < e.1.card := Finset.card_pos.mpr ⟨v,(Finset.mem_filter.mp he).2⟩
    split_ifs <;> omega
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.sum_filter,← Finset.sum_filter,hi,Finset.sum_const,Finset.sum_const,
    smul_eq_mul,smul_eq_mul,mul_one] at hsum
  have hcnt := Finset.card_le_card (rnbr_sub h.1 v)
  rw [rnbr_card h.1] at hcnt
  have := Finset.card_erase_add_one hv
  change A.card*2 ≤ (∑ e ∈ rstarAt H v, (e.1.card-1)) + rdeg (rtwo H) v + S.card*2 at hsum
  change 2*A.card ≤ _
  omega
theorem rlarge_deg {V : RV} {H : RH} (h : rmult V H) (v r : ℕ) :
    r * (rdeg H v - rdeg (rsmall H r) v) ≤ V.card := by
  have he := rdeg_sdiff (show rsmall H r ⊆ H from Finset.filter_subset _ _) v
  have hu : rdeg H v - rdeg (rsmall H r) v = rdeg (H \ rsmall H r) v := by omega
  let L := H \ rsmall H r
  have hl : rmult V L :=
    ⟨fun e he => h.1 e (Finset.mem_sdiff.mp he).1,
     fun e he g hg => h.2 e (Finset.mem_sdiff.mp he).1 g (Finset.mem_sdiff.mp hg).1⟩
  rw [hu,mul_comm]
  calc
    _ = ∑ _e ∈ rstarAt L v, r := by rw [Finset.sum_const,smul_eq_mul];rfl
    _ ≤ ∑ e ∈ rstarAt L v, (e.1.card-1) := by
      apply Finset.sum_le_sum
      intro e he
      obtain ⟨hem,hne⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1
      have : ¬ e.1.card ≤ r := fun hh => hne (Finset.mem_filter.mpr ⟨hem,hh⟩)
      omega
    _ = (rnbr L v).card := (rnbr_card hl v).symm
    _ ≤ V.card := Finset.card_le_card ((rnbr_sub hl v).trans (Finset.erase_subset _ _))
theorem rsingleMore (V : RV) (L : RH) (h : rmult V L) (m : ℕ → ℕ) :
    ∃ P, rmult V P ∧ L ⊆ P ∧ runif (P \ L) 1 ∧ ∀ v ∈ V, rdeg (P \ L) v = m v := by
  let b := L.sup Prod.snd + 1
  let c : ℕ → ℕ → RE := fun v i => ({v},b+i)
  let M : RH := V.biUnion (fun v => (Finset.range (m v)).image (c v))
  have hM (e : RE) (he : e ∈ M) : ∃ v ∈ V, ∃ i < m v, c v i = e := by
    obtain ⟨v,hv,hi⟩ := Finset.mem_biUnion.mp he
    obtain ⟨i,hmi,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨v,hv,i,Finset.mem_range.mp hmi,rfl⟩
  have hj : (L ∪ M) \ L = M := by
    ext e
    constructor
    · intro he
      obtain ⟨hg,hn⟩ := Finset.mem_sdiff.mp he
      exact (Finset.mem_union.mp hg).resolve_left hn
    · intro he
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ he,?_⟩
      intro hn
      obtain ⟨v,_,i,_,rfl⟩ := hM e he
      have hc := Finset.le_sup (f := Prod.snd) hn
      change L.sup Prod.snd + 1 + i ≤ L.sup Prod.snd at hc
      omega
  have hu : runif M 1 := by
    intro e he
    obtain ⟨v,_,i,_,rfl⟩ := hM e he
    simp [c]
  refine ⟨L ∪ M,?_,Finset.subset_union_left,by rw [hj]; exact hu,?_⟩
  · constructor
    · intro e he
      rcases Finset.mem_union.mp he with hl|hm
      · exact h.1 e hl
      · obtain ⟨v,hv,i,_,rfl⟩ := hM e hm
        exact Finset.singleton_subset_iff.mpr hv
    · intro e he g hg hn
      rcases Finset.mem_union.mp he with hl|hm
      · rcases Finset.mem_union.mp hg with hg|hm
        · exact h.2 e hl g hg hn
        · exact (Finset.card_le_card Finset.inter_subset_right).trans (hu g hm).le
      · exact (Finset.card_le_card Finset.inter_subset_left).trans (hu e hm).le
  · intro v hv
    rw [hj]
    have hq : rstarAt M v = (Finset.range (m v)).image (c v) := by
      ext e
      constructor
      · intro he
        obtain ⟨hm,hv'⟩ := Finset.mem_filter.mp he
        obtain ⟨w,hw,i,hi,rfl⟩ := hM e hm
        have eq : v = w := Finset.mem_singleton.mp hv'
        subst w
        exact Finset.mem_image_of_mem (c v) (Finset.mem_range.mpr hi)
      · intro he
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨v,hv,
          Finset.mem_image_of_mem (c v) hi⟩,Finset.mem_singleton_self v⟩
    change (rstarAt M v).card = _
    rw [hq,Finset.card_image_of_injective,Finset.card_range]
    intro i j h
    simpa [c] using h
def r44type (V : RV) (G R : RH) (F : RF) (ρ ξ ε : ℝ) : Prop :=
  rA1 V G R F ρ ξ ε ∨ rA2 V G R F ρ ξ ε ∨ (rabs V G R F ρ ξ ξ ε ∧ 3*ρ ≤ ε)
theorem r44est {V : RV} {G R : RH} {F : RF} {ρ ξ ε : ℝ} (hρ : 0 < ρ)
    (hξ : 0 < ξ) (hε : 0 < ε) (hg : rgraph V G) (hv : V ∈ F) (hr : r44type V G R F ρ ξ ε) :
    R ⊆ G ∧ ∀ v ∈ V,
    (rdeg R v:ℝ) ≤ (ρ+ξ)*V.card ∧
    (ρ*rdeg G v - ξ*V.card ≤ rdeg R v ∨ (rdeg G v:ℝ) ≤ (1-3*ρ)*V.card) := by
  have hsmall (v : ℕ) (hv : v ∈ V) : ρ*rdeg G v ≤ ρ*V.card :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.le_succ _).trans (rgraph_deg hg hv)) hρ.le
  have hJ : rstar V G ε ⊆ G := Finset.filter_subset _ _
  rcases hr with ⟨hs,hd,_⟩ | ⟨A,B,eq,ha,_,hb⟩ | ⟨ha,he⟩
  · refine ⟨hs,?_⟩
    intro v h
    obtain ⟨h1,h2⟩ := hd v h
    exact ⟨by linarith [hsmall v h],Or.inl h1⟩
  · subst R
    obtain ⟨hb,hi,ho⟩ := hb
    refine ⟨Finset.union_subset (ha.1.trans hJ) (fun _ hh => (Finset.mem_sdiff.mp (hb hh)).1),?_⟩
    intro v h
    by_cases ht : v ∈ rU V G ε
    · obtain ⟨h1,h2⟩ := hi v ht
      exact ⟨by linarith [hsmall v h],Or.inl h1⟩
    · obtain ⟨h1,h2⟩ := ho v (Finset.mem_sdiff.mpr ⟨h,ht⟩)
      exact ⟨by linarith [mul_nonneg (mul_nonneg hρ.le hε.le) (Nat.cast_nonneg (α := ℝ) V.card)],
        Or.inl (by linarith [le_trans (le_max_left _ _) h1,
          mul_nonneg hξ.le (Nat.cast_nonneg (α := ℝ) V.card)])⟩
  · let J := rstar V G ε
    have hg' : rgraph V J := rgraph_sub hg hJ
    have hs : R ⊆ G := ha.1.trans hJ
    have hr' := rgraph_sub hg hs
    refine ⟨hs,?_⟩
    intro v h
    have hdeg : rnear (rdeg R v) (ρ*rdeg J v) (ξ*V.card) := by
      have h1 := (ha.2.1 V hv v h).1
      change rnear (rnbr R v ∩ V).card (ρ*(rnbr J v ∩ V).card) (ξ*V.card) at h1
      rw [Finset.inter_eq_left.mpr ((rnbr_sub hr'.1.1 v).trans (Finset.erase_subset _ _)),
          Finset.inter_eq_left.mpr ((rnbr_sub hg'.1.1 v).trans (Finset.erase_subset _ _)),
          rnbr_graph hr',rnbr_graph hg'] at h1
      exact h1
    have hmul : ρ*rdeg J v ≤ ρ*rdeg G v :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast rdeg_mono hJ v) hρ.le
    obtain ⟨h1,h2⟩ := hdeg
    refine ⟨by linarith [hsmall v h],?_⟩
    by_cases ht : v ∈ rU V G ε
    · left
      have hj : rdeg G v ≤ rdeg J v := by
        apply Finset.card_le_card
        intro e he
        obtain ⟨he,hv⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨he,⟨v,Finset.mem_inter.mpr ⟨hv,ht⟩⟩⟩,hv⟩
      rw [Nat.le_antisymm hj (rdeg_mono hJ v)]
      exact h1
    · right
      have hlo : (rdeg G v:ℝ) < (1-ε)*V.card :=
        lt_of_not_ge (fun hv => ht (Finset.mem_filter.mpr ⟨h,hv⟩))
      linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) V.card)]
theorem r44num (n d g a l : ℕ) (β ξ ρ : ℝ)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/16) (hξ : 0 < ξ) (hb : 0 < β) (hb' : β ≤ 1/16)
    (hsize : 1 ≤ β*n/16) (hsmall : ξ ≤ β/16) (hdeg : 2*d ≤ n+1+g)
    (hg : g ≤ n) (hl : l+a ≤ d) (hleft : (d:ℝ) ≤ (l:ℝ) + β*n/16 + a)
    (ha : (a:ℝ) ≤ (ρ+ξ)*n)
    (hr : ρ*g - ξ*n ≤ a ∨ (g:ℝ) ≤ (1-3*ρ)*n) :
    let k := ⌊(1-ρ)*((n:ℝ)-1)-β*n/2⌋₊
    k-l ≤ n-3-d ∧ rnear ((k-l+l:ℕ):ℝ) ((1-ρ)*((n:ℝ)-1)) ((1-ρ)*β*n) := by
  let K := (1-ρ)*((n:ℝ)-1)-β*n/2
  let k := ⌊K⌋₊
  change k-l ≤ n-3-d ∧ rnear ↑(k-l+l) _ _
  have hb1 := mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg (α:=ℝ) n)
  have hp1 := mul_le_mul_of_nonneg_right hρ' (Nat.cast_nonneg (α:=ℝ) n)
  have hx1 := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α:=ℝ) n)
  have hβρ := mul_le_mul_of_nonneg_right hρ' (mul_nonneg hb.le (Nat.cast_nonneg (α:=ℝ) n))
  have hk : (k:ℝ) ≤ K := Nat.floor_le (by unfold K;linarith)
  have hkp : K < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hnr : (0:ℝ) ≤ n := Nat.cast_nonneg n
  constructor
  · by_cases h : k ≤ l
    · omega
    have hkl : (k:ℝ)+3+d ≤ n+(l:ℝ) := by
      unfold K at hk
      linarith
    have hkn : k+3+d ≤ n+l := by exact_mod_cast hkl
    omega
  · have hmax : k-l+l = max k l := by omega
    rw [hmax]
    unfold rnear
    rw [Nat.cast_max]
    constructor
    · apply le_trans _ (le_max_left _ _)
      unfold K at hkp
      linarith
    · apply max_le
      · unfold K at hk
        linarith
      · have hd : 2*(d:ℝ) ≤ (n:ℝ)+1+g := by exact_mod_cast hdeg
        have hu : (g:ℝ) ≤ n := by exact_mod_cast hg
        have hv : (l:ℝ)+a ≤ d := by exact_mod_cast hl
        rcases hr with hi|hi
        · have hh := mul_le_mul_of_nonneg_left hu (by linarith : (0:ℝ) ≤ 1/2-ρ)
          linarith
        · linarith [Nat.cast_nonneg (α:=ℝ) a,mul_nonneg hρ.le hnr]
theorem prove_claim_44 : claim_44 := by
  refine ⟨fun x => x/16,?_,?_⟩
  · constructor
    · intro x hx hi
      constructor <;> linarith
    · intro x y _ h _
      linarith
  intro N r ξ β ε ρ ht V H h hn F _ hF G R hr
  let n := V.card
  let L := rsmall H r \ R
  have h1 := (ht.1 [ri N] (by simp) (ri N) (by simp)).1
  have h2 := (ht.1 [ξ,ri r] (by simp) (ri r) (by simp)).1
  have hξ := (ht.1 [ξ,ri r] (by simp) ξ (by simp)).1
  have hβ := (ht.1 [β,ε,ρ] (by simp) β (by simp)).1
  have hε := (ht.1 [β,ε,ρ] (by simp) ε (by simp)).1
  have hρ := (ht.1 [β,ε,ρ] (by simp) ρ (by simp)).1
  have hN : 0 < N := Nat.pos_of_ne_zero (by intro h; simp [h,ri] at h1)
  have hR : 0 < r := Nat.pos_of_ne_zero (by intro h; simp [h,ri] at h2)
  have hb := ht.2
  simp at hb
  have hρ' : ρ ≤ 1/16 := by linarith
  have hβ' : β ≤ 1/16 := by linarith
  have hsmall : ξ ≤ β/16 := by linarith
  have hscale : ri r ≤ β/16 := by linarith
  have hsize : 1 ≤ β*n/16 := by
    have h0 : ri N ≤ β/16 := by linarith
    have h3 := (div_le_iff₀ (by positivity : (0:ℝ)<N)).mp h0
    have h4 := mul_le_mul_of_nonneg_left (show (N:ℝ) ≤ n by exact_mod_cast hn) hβ.le
    linarith
  have hg : rgraph V G := rtwo_graph h.1
  obtain ⟨hsub,hest⟩ := r44est hρ hξ hε hg hF hr
  have hRH : R ⊆ H := fun _ he => (Finset.mem_filter.mp (hsub he)).1
  have hLH : L ⊆ H := fun _ he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1
  have hl : rmult V L := ⟨fun e he => h.1.1 e (hLH he),
     fun e he g hg => h.1.2 e (hLH he) g (hLH hg)⟩
  let k := ⌊(1-ρ)*((n:ℝ)-1)-β*n/2⌋₊
  let m := fun v => k - rdeg L v
  obtain ⟨P,hp,hls,hu,hm⟩ := rsingleMore V L hl m
  have facts (v : ℕ) (hv : v ∈ V) : rdeg (P \ L) v ≤ n-3-rdeg H v ∧
      rnear (rdeg P v) ((1-ρ)*((n:ℝ)-1)) ((1-ρ)*β*n) := by
    have hupper : rdeg L v + rdeg R v ≤ rdeg H v := by
      have hss : L ⊆ H \ R := fun _ he => Finset.mem_sdiff.mpr ⟨hLH he,(Finset.mem_sdiff.mp he).2⟩
      exact (Nat.add_le_add_right (rdeg_mono hss v) _).trans (rdeg_sdiff hRH v).le
    have hline : (rdeg H v:ℝ) ≤ rdeg L v + β*n/16 + rdeg R v := by
      have hrem : rdeg (rsmall H r) v ≤ rdeg L v + rdeg R v := by
        have hi : rstarAt (rsmall H r) v \ rstarAt R v ⊆ rstarAt L v := by
          intro e he
          obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp he
          obtain ⟨hc,hd⟩ := Finset.mem_filter.mp ha
          exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hc,fun hh =>
            hb (Finset.mem_filter.mpr ⟨hh,hd⟩)⟩,hd⟩
        exact Finset.card_le_card_sdiff_add_card.trans
          (Nat.add_le_add_right (Finset.card_le_card hi) _)
      have hh := rlarge_deg h.1 v r
      let t := rdeg H v - rdeg (rsmall H r) v
      have ht : (r:ℝ)*t ≤ n := by exact_mod_cast hh
      have ha : (t:ℝ) ≤ ri r * n := by
        rw [ri,div_mul_eq_mul_div,one_mul]
        exact (le_div_iff₀ (by positivity : (0:ℝ)<r)).mpr (by linarith)
      have hb := mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg (α:=ℝ) n)
      have hc : rdeg H v ≤ rdeg L v + rdeg R v + t := by unfold t;omega
      have hd : (rdeg H v:ℝ) ≤ (rdeg L v:ℝ) + rdeg R v + t := by exact_mod_cast hc
      linarith
    have hs := r44num n (rdeg H v) (rdeg G v) (rdeg R v) (rdeg L v) β ξ ρ
      hρ hρ' hξ hβ hβ' hsize hsmall (rtwo_deg h hv)
      ((Nat.le_succ _).trans (rgraph_deg hg hv)) hupper hline (hest v hv).1 (hest v hv).2
    rw [← rdeg_sdiff hls v, hm v hv]
    exact hs
  exact ⟨P,hp,hls,hu,fun v hv => (facts v hv).1,fun v hv => (facts v hv).2⟩
theorem rEP1 {V : RV} {H : RH} {n : ℕ} {ε : ℝ} (hb : rbase n V H) (hε : 2 ≤ ε*n)
    {e : RE} (he : e ∈ H) (hu : (e.1 ∩ rU V (rtwo H) ε).Nonempty) :
    (e.1.card : ℝ) ≤ ε*n := by
  by_cases h : e.1.card = 2
  · simpa [h] using hε
  obtain ⟨v,hv⟩ := hu
  obtain ⟨hv,hu⟩ := Finset.mem_inter.mp hv
  have hd : Disjoint e.1 (rnbr (rtwo H) v) := by
    apply Finset.disjoint_left.mpr
    intro w hew hw
    obtain ⟨hne,g,hg,hvg,hwg⟩ := rnbr_mem.mp hw
    obtain ⟨hg,h2⟩ := Finset.mem_filter.mp hg
    have hne' : e ≠ g := by rintro rfl;exact h h2
    exact hne (Finset.card_le_one.mp (hb.2.1.2 e he g hg hne') w
      (Finset.mem_inter.mpr ⟨hew,hwg⟩) v (Finset.mem_inter.mpr ⟨hv,hvg⟩))
  have hg := rtwo_graph hb.2.1
  have hx := Finset.card_le_card (Finset.union_subset (hb.2.1.1 e he)
    ((rnbr_sub hg.1.1 v).trans (Finset.erase_subset _ _)))
  rw [Finset.card_union_of_disjoint hd,rnbr_graph hg,hb.1] at hx
  have hi : (1-ε)*V.card ≤ (rdeg (rtwo H) v:ℝ) := (Finset.mem_filter.mp hu).2
  rw [hb.1] at hi
  have hc : (e.1.card : ℝ) + rdeg (rtwo H) v ≤ n := by exact_mod_cast hx
  linarith

theorem rEP2 {V : RV} {H : RH} {n r₀ r₁ : ℕ} (hb : rbase n V H) (hr : 0 < r₀)
    {e : RE} (he : e ∈ rsmall H r₁) :
    ((redges (rlarge H r₀) e).card : ℝ) ≤ 2*(r₁:ℝ)*n/r₀ := by
  let P := rlarge H r₀
  have he' : e.1.card ≤ r₁ := (Finset.mem_filter.mp he).2
  have hsub : redges P e ⊆ e.1.biUnion (rstarAt P) := by
    intro g hg
    obtain ⟨hg,_,v,hv⟩ := Finset.mem_filter.mp hg
    obtain ⟨hv,hv'⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_biUnion.mpr ⟨v,hv',Finset.mem_filter.mpr ⟨hg,hv⟩⟩
  have hdeg (v : ℕ) : r₀*(rstarAt P v).card ≤ n := by
    have hdiff : P = H \ rsmall H r₀ := by
      ext g
      simp [P,rlarge,rsmall]
      tauto
    have h1 := rdeg_sdiff (show rsmall H r₀ ⊆ H from Finset.filter_subset _ _) v
    have h2 := rlarge_deg hb.2.1 v r₀
    rw [hb.1] at h2
    have h3 : rdeg H v - rdeg (rsmall H r₀) v = rdeg P v := by rw [hdiff];omega
    rw [h3] at h2
    exact h2
  have hC : r₀*(redges P e).card ≤ 2*r₁*n := by
    calc
      _ ≤ r₀*(∑ v ∈ e.1, (rstarAt P v).card) :=
        Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ v ∈ e.1, r₀*(rstarAt P v).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _v ∈ e.1, n := Finset.sum_le_sum (fun v _ => hdeg v)
      _ ≤ 2*r₁*n := by
        rw [Finset.sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (by omega)
  apply (le_div_iff₀ (by positivity : (0:ℝ)<r₀)).mpr
  rw [mul_comm]
  exact_mod_cast hC
theorem rdiff_unique {V U : RV} {H : RH} (h : rmult V H) {e g : RE} (he : e ∈ H) (hg : g ∈ H)
    (hd : rdiff V U {e}) (hf : rdiff V U {g}) : e = g := by
  by_contra ne
  simp [rdiff,rcover] at hd hf
  have hi : ((e.1 ∩ (V \ U)) ∩ (g.1 ∩ (V \ U))).card ≤ 1 := by
    apply le_trans _ (h.2 e he g hg ne)
    apply Finset.card_le_card
    intro w hw
    simp only [Finset.mem_inter] at hw ⊢
    exact ⟨hw.1.1,hw.2.1⟩
  have hu : ((e.1 ∩ (V \ U)) ∪ (g.1 ∩ (V \ U))).card ≤ (V \ U).card :=
    Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  have := Finset.card_union_add_card_inter (e.1 ∩ (V \ U)) (g.1 ∩ (V \ U))
  omega
theorem rEP4 {V U : RV} {H T : RH} {n r₀ r₁ : ℕ} {β γ σ : ℝ} {c : RC} {C : RV}
    (h : rmult V H) (ha : rA T c C n r₀ r₁ β γ σ) (hs : rhuge H n β ⊆ rhuge T n β) :
    (rDifficult n V U H T β c).card ≤ 1 ∧
      ∀ i ∈ rDifficult n V U H T β c, ∃ e ∈ rhuge H n β, rclass T c i = {e} := by
  have hu (i : ℕ) (hi : i ∈ rDifficult n V U H T β c) :
      ∃ e ∈ rhuge H n β, rclass T c i = {e} ∧ c e = i := by
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).1
    exact ⟨e,he,ha.2.1 e (hs he),rfl⟩
  constructor
  · apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨e,he,h1,rfl⟩ := hu i hi
    obtain ⟨g,hg,h2,rfl⟩ := hu j hj
    have h3 : rdiff V U (rclass T c (c e)) := (Finset.mem_filter.mp hi).2
    have h4 : rdiff V U (rclass T c (c g)) := (Finset.mem_filter.mp hj).2
    rw [h1] at h3
    rw [h2] at h4
    exact congrArg c (rdiff_unique h (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hg).1 h3 h4)
  · intro i hi
    obtain ⟨e,he,h1,_⟩ := hu i hi
    exact ⟨e,he,h1⟩
theorem rVolumeBound {V : RV} {H : RH} (h : rmult V H) :
    (∑ e ∈ H, e.1.card.choose 2) ≤ V.card.choose 2 := by
  let p := fun e : RE => e.1.powersetCard 2
  have hd : Set.PairwiseDisjoint (↑H : Set RE) p := by
    intro e he g hg ne
    apply Finset.disjoint_left.mpr
    intro X hx hx'
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hx
    have hsub : X ⊆ e.1 ∩ g.1 := Finset.subset_inter hs (Finset.mem_powersetCard.mp hx').1
    have := (Finset.card_le_card hsub).trans (h.2 e he g hg ne)
    omega
  have hs : H.biUnion p ⊆ V.powersetCard 2 := by
    intro X hx
    obtain ⟨e,he,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hx
    exact Finset.mem_powersetCard.mpr ⟨hs.trans (h.1 e he),hc⟩
  have hh := Finset.card_le_card hs
  rw [Finset.card_biUnion hd] at hh
  simpa only [p,Finset.card_powersetCard] using hh

theorem rEP3count {V : RV} {H F : RH} {n : ℕ} {δ ε : ℝ}
    (h : rbase n V H) (hn : 2 ≤ n) (hδ : 0 < δ) (hε : ε ≤ 1/2)
    (hf : F ⊆ H) (hdis : Disjoint F (rtwo H)) (hv : 1-δ ≤ rvol F n) :
    ((rU V (rtwo H) ε).card : ℝ) ≤ 2*δ*n := by
  let G := rtwo H
  let U := rU V G ε
  have hg : rgraph V G := rtwo_graph h.2.1
  have hh : F ∪ G ⊆ H := Finset.union_subset hf (Finset.filter_subset _ _)
  have hm : rmult V (F ∪ G) :=
    ⟨fun e he => h.2.1.1 e (hh he),fun e he g hg => h.2.1.2 e (hh he) g (hh hg)⟩
  have hvol := rVolumeBound hm
  have hsum : (∑ e ∈ G, e.1.card.choose 2) = G.card := by
    calc
      _ = ∑ _e ∈ G, 1 := Finset.sum_congr rfl (fun e he => by rw [hg.2 e he]; decide)
      _ = _ := by simp
  rw [Finset.sum_union hdis, hsum,h.1] at hvol
  have hc : (↑(∑ e ∈ F, e.1.card.choose 2) : ℝ) + G.card ≤ n.choose 2 := by exact_mod_cast hvol
  have hpos : (0:ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  have hl := (le_div_iff₀ hpos).mp hv
  have hg' : (G.card:ℝ) ≤ δ*(n.choose 2) := by linarith
  have htot : (∑ v ∈ V, rdeg G v) = G.card*2 := by
    rw [rinc_sum]
    calc
      _ = ∑ _e ∈ G, 2 :=
        Finset.sum_congr rfl (fun e he => by rw [Finset.inter_eq_right.mpr (hg.1.1.1 e he),hg.2 e he])
      _ = _ := by simp
  have hcount : (U.card:ℝ)*((1-ε)*n) ≤ G.card*(2:ℝ) := by
    calc
      _ = ∑ _v ∈ U, (1-ε)*(n:ℝ) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ v ∈ U, (rdeg G v:ℝ) := by
        apply Finset.sum_le_sum
        intro w hw
        rw [←h.1]
        exact (Finset.mem_filter.mp hw).2
      _ ≤ ∑ v ∈ V, (rdeg G v:ℝ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Nat.cast_nonneg _)
      _ = _ := by exact_mod_cast htot
  have hcomb : (n.choose 2:ℝ)*2 ≤ (n:ℝ)*n := by
    have hcn : n.choose 2 * 2 ≤ n*n := by
      rw [Nat.choose_two_right]
      exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    exact_mod_cast hcn
  have hlim := mul_le_mul_of_nonneg_left hcomb hδ.le
  have hpn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hu := mul_le_mul_of_nonneg_right hε
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) U.card) hpn.le)
  change (U.card:ℝ) ≤ 2*δ*n
  apply le_of_mul_le_mul_right _ hpn
  linarith
theorem rEP3nodiff {V : RV} {T : RH} {c : RC} {C : RV} {n r₀ r₁ : ℕ} {β γ₁ γ₂ δ : ℝ}
    (h : rB T c C n r₀ r₁ β γ₁ γ₂ δ) (hn : V.card = n) (hpos : 0 < n)
    (hb : β ≤ 1/8) (hg : γ₁ ≤ 1/8) (hd : δ ≤ 1/8)
    (U : RV) (hu : (U.card:ℝ) ≤ 2*δ*n) (i : ℕ) : ¬ rdiff V U (rclass T c i) := by
  have hsmall : ((rcover (rclass T c i)).card : ℝ) ≤ (1/8:ℝ)*n := by
    by_cases hi : i ∈ C
    · exact (h.2.2.2.2.2.1 i hi).trans (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg _))
    by_cases hc : i ∈ (rhuge T n β).image c
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hc
      exact (h.2.2.1 e he).trans (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))
    · exact (h.2.2.2.2.2.2 i hi hc).trans (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  intro hh
  have hcount := hh.2.trans
    (Nat.mul_le_mul_left 4 (Finset.card_le_card Finset.inter_subset_left))
  have hv : V.card ≤ (V \ U).card + U.card := Finset.card_le_card_sdiff_add_card
  rw [hn] at hv
  have hm : (n:ℝ) ≤ ((V \ U).card:ℝ) + U.card := by exact_mod_cast hv
  have hcount' : 3*((V \ U).card:ℝ) ≤ 4*((rcover (rclass T c i)).card:ℝ) := by exact_mod_cast hcount
  have hp : (0:ℝ) < n := by exact_mod_cast hpos
  linarith [mul_le_mul_of_nonneg_right hd hp.le]
noncomputable def rthresh (x : ℝ) := min (x/16) (x^2/16)
theorem rthresh_good : rvalid rthresh := by
  constructor
  · intro x h h'
    exact ⟨by unfold rthresh; positivity,(min_le_left _ _).trans (by linarith)⟩
  · intro x y hx hy _
    unfold rthresh
    gcongr
theorem rEP54param {N n r₀ r₁ : ℕ} {ξ β κ γ₁ ε₁ ρ₁ σ δ γ₂ ρ₂ ε₂ : ℝ}
    (h : rtiers rthresh
      [[ri N],[ri r₀],[ξ],[ri r₁],[β],[κ],[γ₁],[ε₁],[ρ₁],[σ],[δ],[γ₂],[ρ₂],[ε₂],[1]])
    (hn : N ≤ n) :
    2 ≤ n ∧ 0 < r₀ ∧ 2 ≤ r₁ ∧ (r₁:ℝ) < β*n/4 ∧
    2 ≤ ε₁*n ∧ 2 ≤ ε₂*n ∧ ε₂ ≤ 1/2 ∧ β ≤ 1/8 ∧ γ₁ ≤ 1/8 ∧ 0 < δ ∧ δ ≤ 1/8 := by
  have hp := (h.1 [ri N] (by simp) (ri N) (by simp)).1
  have hr := (h.1 [ri r₀] (by simp) (ri r₀) (by simp)).1
  have hs := (h.1 [ri r₁] (by simp) (ri r₁) (by simp)).1
  have hd := (h.1 [δ] (by simp) δ (by simp)).1
  have hN : 0 < N := Nat.pos_of_ne_zero (by intro h; simp [h,ri] at hp)
  have hR : 0 < r₀ := Nat.pos_of_ne_zero (by intro h; simp [h,ri] at hr)
  have hS : 0 < r₁ := Nat.pos_of_ne_zero (by intro h; simp [h,ri] at hs)
  have ht := h.2
  simp [rthresh,le_min_iff] at ht
  have hnc : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : ri N ≤ ri r₀ ^ 2 / 16 := by linarith
  have hsq := (div_le_iff₀ (by positivity : (0:ℝ) < N)).mp hn₁
  have hmono : ri r₀ ≤ ri r₁ := by linarith
  have hmul : (r₁:ℝ) ≤ r₀ := by
    have hh := (div_le_div_iff₀ (by positivity : (0:ℝ)<r₀)
      (by positivity : (0:ℝ)<r₁)).mp hmono
    simpa using hh
  have hlarge : 16*(r₀:ℝ)^2 ≤ n := by
    unfold ri at hsq
    field_simp at hsq
    linarith
  have hrn : 16*(r₁:ℝ)^2 ≤ n :=
    le_trans (by gcongr) hlarge
  have hβ : ri r₁ ≤ β := by linarith
  have hβ' := (div_le_iff₀ (by positivity : (0:ℝ)<r₁)).mp hβ
  have hbig : (r₁:ℝ) < β*n/4 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ r₁)
    have h1 := mul_le_mul_of_nonneg_left hβ' (Nat.cast_nonneg (α:=ℝ) n)
    nlinarith [sq_pos_of_pos (by positivity : (0:ℝ) < r₁)]
  have hls : 2 ≤ r₁ := by
    by_contra! hlow
    have h1 : r₁ = 1 := by omega
    have hu : ri r₁ ≤ 1/2 := by linarith
    rw [h1] at hu
    norm_num [ri] at hu
  have hL : 2 ≤ n := by
    have hnn : (2:ℝ) ≤ r₁ := by exact_mod_cast hls
    have : (2:ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hs1 : β ≤ ε₁ := by linarith
  have hs2 : β ≤ ε₂ := by linarith
  have rr : (2:ℝ) ≤ r₁ := by exact_mod_cast hls
  refine ⟨hL,hR,hls,hbig,?_,?_,?_,?_,?_,hd,?_⟩
  · linarith [mul_le_mul_of_nonneg_right hs1 (Nat.cast_nonneg (α:=ℝ) n)]
  · linarith [mul_le_mul_of_nonneg_right hs2 (Nat.cast_nonneg (α:=ℝ) n)]
  all_goals linarith
theorem prove_claim_54 : claim_54 := by
  refine ⟨rthresh,rthresh_good,?_⟩
  intro N n r₀ r₁ ξ β κ γ₁ ε₁ ρ₁ σ δ γ₂ ρ₂ ε₂ ht hn V H h _ a c M hc ε U T D
  obtain ⟨hL,hR,hls,hbig,h1,h2,he,hb,hg,hd,hd'⟩ := rEP54param ht hn
  have hs : rhuge H n β ⊆ rhuge T n β := by
    intro e hx
    obtain ⟨hx,hy⟩ := Finset.mem_filter.mp hx
    have h3 : r₁ < e.1.card := by exact_mod_cast hbig.trans_le hy
    refine Finset.mem_filter.mpr ⟨?_,hy⟩
    rcases le_or_gt e.1.card r₀ with he|he
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,h3,he⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,he⟩)
  have hε : 2 ≤ ε*n := by unfold ε;split <;> assumption
  refine ⟨fun _ hx hu => rEP1 h hε hx hu,fun _ hx => rEP2 h hR hx,?_,?_⟩
  · intro hf
    have hB := (hc.2.2.resolve_left (by simp [hf])).2
    obtain ⟨F,hfpp,hvol⟩ := hB.1
    have hsub : F ⊆ H := by
      intro e hx
      have hm := (Finset.mem_filter.mp (hfpp hx)).1
      rcases Finset.mem_union.mp hm with hi|hi <;> exact (Finset.mem_filter.mp hi).1
    have hdis : Disjoint F (rtwo H) := by
      apply Finset.disjoint_left.mpr
      intro e hx hy
      have hg2 : e.1.card = 2 := (Finset.mem_filter.mp hy).2
      have hm := (Finset.mem_filter.mp (hfpp hx)).1
      have h₀ : 2 ≤ r₀ := by
        have hi := ht.2
        simp [rthresh,le_min_iff] at hi
        have hw : ri r₀ ≤ 1/2 := by linarith
        by_contra! hl
        have hr : r₀ = 1 := by omega
        rw [hr] at hw
        norm_num [ri] at hw
      rcases Finset.mem_union.mp hm with hi|hi
      · have := (Finset.mem_filter.mp hi).2.1
        omega
      · have := (Finset.mem_filter.mp hi).2
        omega
    have hε₂ : ε = ε₂ := by simp [ε,hf]
    have hU : (U.card:ℝ) ≤ 2*δ*n :=
      rEP3count h hL hd (show ε ≤ 1/2 by rwa [hε₂]) hsub hdis hvol
    exact ⟨hU,fun i _ => rEP3nodiff hB h.1 (by omega) hb hg hd' U hU i⟩
  · intro ha
    have hA := (hc.2.2.resolve_right (by simp [ha])).2
    exact rEP4 h.2.1 hA hs
theorem rcommon {V : RV} {H : RH} {e g : RE} {w : ℕ}
    (h : rmult V H) (he : e ∈ H) (hg : g ∈ H) (ne : e ≠ g)
    (hw : w ∈ e.1 ∩ g.1) :
    (redges H e ∩ redges H g).card + 2 ≤
      (e.1.card - 1)*(g.1.card - 1) + rdeg H w := by
  let X := redges H e ∩ redges H g
  let Y := X.filter (fun j => w ∉ j.1)
  let P := (e.1.erase w) ×ˢ (g.1.erase w)
  have hget (j : ↥Y) : ∃ p ∈ P, p.1 ∈ j.val.1 ∧ p.2 ∈ j.val.1 ∧ p.1 ≠ p.2 := by
    obtain ⟨hx,hn⟩ := Finset.mem_filter.mp j.property
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hx
    obtain ⟨_,_,x,hx⟩ := Finset.mem_filter.mp h1
    obtain ⟨_,_,y,hy⟩ := Finset.mem_filter.mp h2
    obtain ⟨hxe,hx'⟩ := Finset.mem_inter.mp hx
    obtain ⟨hye,hy'⟩ := Finset.mem_inter.mp hy
    have hxw : x ≠ w := fun eq => hn (eq ▸ hxe)
    have hyw : y ≠ w := fun eq => hn (eq ▸ hye)
    refine ⟨(x,y),Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hxw,hx'⟩,
      Finset.mem_erase.mpr ⟨hyw,hy'⟩⟩,hxe,hye,?_⟩
    change x ≠ y
    rintro rfl
    exact hxw (Finset.card_le_one.mp (h.2 e he g hg ne) x (Finset.mem_inter.mpr ⟨hx',hy'⟩) w hw)
  choose f hf hm using hget
  have hmem (i : ↥Y) : i.val ∈ H :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp i.property).1).1).1
  have hin : Function.Injective f := by
    intro i j eq
    by_contra hne
    obtain ⟨h1,h2,h3⟩ := hm i
    have hj := hm j
    rw [←eq] at hj
    have hd := h.2 _ (hmem i) _ (hmem j) (fun he => hne (Subtype.ext he))
    exact h3 (Finset.card_le_one.mp hd _ (Finset.mem_inter.mpr ⟨h1,hj.1⟩) _
      (Finset.mem_inter.mpr ⟨h2,hj.2.1⟩))
  have hbound : Y.card ≤ (e.1.card - 1)*(g.1.card - 1) := by
    have hi : Y.attach.image f ⊆ P := by
      intro p hp
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
      exact hf i
    have hc := Finset.card_le_card hi
    unfold P at hc
    rw [Finset.card_image_of_injective _ hin,Finset.card_attach,Finset.card_product,
        Finset.card_erase_of_mem (Finset.mem_inter.mp hw).1,
        Finset.card_erase_of_mem (Finset.mem_inter.mp hw).2] at hc
    exact hc
  have hs : insert e (insert g (X \ Y)) ⊆ rstarAt H w := by
    intro j hj
    simp only [Finset.mem_insert] at hj
    rcases hj with rfl|rfl|hh
    · exact Finset.mem_filter.mpr ⟨he,(Finset.mem_inter.mp hw).1⟩
    · exact Finset.mem_filter.mpr ⟨hg,(Finset.mem_inter.mp hw).2⟩
    · obtain ⟨hx,hy⟩ := Finset.mem_sdiff.mp hh
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).1,?_⟩
      by_contra hn
      exact hy (Finset.mem_filter.mpr ⟨hx,hn⟩)
  have ha : e ∉ X \ Y := by
    intro hi
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hi).1).1).2.1 rfl
  have hb : g ∉ X \ Y := by
    intro hi
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hi).1).2).2.1 rfl
  have hc := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem (by simp [ne,ha]),Finset.card_insert_of_notMem hb] at hc
  have hy : Y ⊆ X := Finset.filter_subset _ _
  have hz := Finset.card_sdiff_add_card_eq_card hy
  change X.card+2 ≤ _ + (rstarAt H w).card
  omega
noncomputable def rTiny (x : ℝ) := x^2/100000000
theorem rTinyValid : rvalid rTiny := by
  unfold rTiny
  constructor
  · intro x hx hi
    constructor
    · positivity
    · nlinarith
  · intro x y hx hy _
    dsimp
    gcongr
theorem rkp {N n k : ℕ} {δ : ℝ} (ht : rtiers rTiny [[ri N],[δ],[1]]) (hn : N ≤ n)
    (hk : 0 < k) (hr : rk n k) :
    1000 ≤ k ∧ 0 < δ ∧ δ ≤ 1/100000000 ∧ 1 ≤ δ*k ∧
      (k:ℝ)-1 ≤ Real.sqrt n ∧ Real.sqrt n ≤ k+1 := by
  have hp := (ht.1 [ri N] (by simp) (ri N) (by simp)).1
  have hd := (ht.1 [δ] (by simp) δ (by simp)).1
  have hN : 0 < N := Nat.pos_of_ne_zero (by intro h; simp [h,ri] at hp)
  have hh := ht.2
  simp [rTiny,ri] at hh
  obtain ⟨hu,hx⟩ := hh
  rw [←one_div] at hu hx
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (k:ℝ)^2 + 2 ≤ (n:ℝ) + k := by exact_mod_cast hr.1
  have h2 : (n:ℝ) ≤ (k:ℝ)^2+k+1 := by exact_mod_cast hr.2
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  have hv := Real.sqrt_nonneg (n:ℝ)
  have h3 : (k:ℝ)-1 ≤ Real.sqrt n := by nlinarith
  have h4 : Real.sqrt n ≤ k+1 := by nlinarith
  have hm : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hbig : 100000000 ≤ δ^2*n := by
    have hh := (div_le_iff₀ (by positivity : (0:ℝ)<N)).mp hu
    linarith [mul_le_mul_of_nonneg_left hm (sq_nonneg δ)]
  have hz : 10000 ≤ δ*Real.sqrt n := by
    have hsq : 100000000 ≤ (δ*Real.sqrt n)^2 := by rw [mul_pow,hs];exact hbig
    nlinarith [mul_nonneg hd.le hv]
  have hh' : 1 ≤ δ*k := by linarith [mul_le_mul_of_nonneg_left h4 hd.le]
  have h1000 : (1000:ℝ) ≤ k := by
    linarith [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) k)]
  exact ⟨by exact_mod_cast h1000,hd,hx,hh',h3,h4⟩
theorem rminSize {n k : ℕ} {δ : ℝ} {H : RH}
    (hk : 1000 ≤ k) (hd : 0 < δ) (hx : δ ≤ 1/100000000) (hh : 1 ≤ δ*k)
    (h3 : (k:ℝ)-1 ≤ Real.sqrt n) (h : rbig H n δ) {e : RE} (he : e ∈ H) :
    (k:ℝ) - 2*δ*k ≤ e.1.card ∧ 998*k ≤ 1000 * (e.1.card - 1) := by
  have hl : (k:ℝ) - 2*δ*k ≤ e.1.card := by
    linarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1-δ by linarith),h e he]
  have hk' : (1000:ℝ) ≤ k := by exact_mod_cast hk
  have hh' : 999*(k:ℝ)+998 ≤ 1000*e.1.card := by
    linarith [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) k)]
  have : 999*k+998 ≤ 1000*e.1.card := by exact_mod_cast hh'
  exact ⟨hl,by omega⟩
theorem rTwoK {V : RV} {H : RH} {n k : ℕ} (h : rbase n V H)
    (hk : 1000 ≤ k) (hr : rk n k) (hmin : ∀ e ∈ H, 998*k ≤ 1000*(e.1.card-1)) (v : ℕ) :
    rdeg H v ≤ 2*k := by
  have hl : (rdeg H v)*(998*k) ≤ 1000*n := by
    calc
      _ = ∑ _e ∈ rstarAt H v, 998*k := by rw [Finset.sum_const,smul_eq_mul];rfl
      _ ≤ ∑ e ∈ rstarAt H v, 1000*(e.1.card-1) :=
        Finset.sum_le_sum (fun e he => hmin e (Finset.mem_filter.mp he).1)
      _ = 1000*(rnbr H v).card := by rw [←Finset.mul_sum, rnbr_card h.2.1]
      _ ≤ 1000*n := Nat.mul_le_mul_left _ ((Finset.card_le_card
        ((rnbr_sub h.2.1 v).trans (Finset.erase_subset _ _))).trans h.1.le)
  apply le_of_mul_le_mul_right _ (by omega : 0 < 998*k)
  nlinarith [hr.2]

theorem rSharpK {V : RV} {H : RH} {n k : ℕ} {δ : ℝ}
    (h : rbase n V H) (hk : 1000 ≤ k) (hr : rk n k) (hd : 0 < δ)
    (hmin : ∀ e ∈ H, (k:ℝ)-2*δ*k ≤ e.1.card) {v : ℕ} (hv : v ∈ V)
    (hc : (rdeg (rless H k) v:ℝ) ≤ 1/(3*δ)) :
    (k-1)*(k-1) + rdeg H v ≤ n := by
  let A := rstarAt H v
  have hA : A.filter (fun e => e.1.card < k) = rstarAt (rless H k) v := by
    ext e
    simp only [A,rstarAt,rless,Finset.mem_filter]
    tauto
  have hc' := (le_div_iff₀ (by positivity : (0:ℝ)<3*δ)).mp hc
  have hs : (rdeg H v:ℝ)*((k:ℝ)-1) ≤ (rnbr H v).card +
      (rdeg (rless H k) v : ℝ)*(2*δ*k) := by
    have hb : (∑ _e ∈ A, ((k:ℝ)-1)) ≤
        ∑ e ∈ A, (↑(e.1.card-1:ℕ) + (if e.1.card < k then 2*δ*k else 0)) := by
      apply Finset.sum_le_sum
      intro e he
      have hpos : 1 ≤ e.1.card := Finset.card_pos.mpr ⟨v,(Finset.mem_filter.mp he).2⟩
      rw [Nat.cast_sub hpos,Nat.cast_one]
      split_ifs with hlt
      · linarith [hmin e (Finset.mem_filter.mp he).1]
      · linarith [show (k:ℝ) ≤ e.1.card by exact_mod_cast le_of_not_gt hlt]
    rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,← Finset.sum_filter,hA,
        Finset.sum_const,nsmul_eq_mul] at hb
    rw [rnbr_card h.2.1,Nat.cast_sum]
    exact hb
  have hx := Finset.card_le_card (rnbr_sub h.2.1 v)
  have hi := Finset.card_erase_add_one hv
  have hv1 : ((rnbr H v).card : ℝ)+1 ≤ n := by
    exact_mod_cast ((Nat.add_le_add_right hx 1).trans (hi.trans h.1).le)
  have hk' : (1000:ℝ) ≤ k := by exact_mod_cast hk
  have hx' : (k:ℝ)^2 + 2 ≤ (n:ℝ)+k := by exact_mod_cast hr.1
  have hx2 := mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (α:=ℝ) k)
  have hx3 := mul_le_mul_of_nonneg_right hx' (by linarith : (0:ℝ) ≤ (k:ℝ)-2)
  have hh : ((k:ℝ)-1)*((k:ℝ)-1) + rdeg H v ≤ n := by
    apply le_of_mul_le_mul_right _ (by linarith : (0:ℝ)<(k:ℝ)-1)
    linarith
  have hh' : (↑(k-1:ℕ):ℝ)*(↑(k-1:ℕ):ℝ) + rdeg H v ≤ n := by
    rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one];exact hh
  exact_mod_cast hh'
theorem rproof15 {V : RV} {H : RH} {N n k : ℕ} {δ : ℝ}
    (ht : rtiers rTiny [[ri N],[δ],[1]]) (hn : N ≤ n)
    (hk : 0 < k) (hr : rk n k) (hb : rbase n V H) (hl : rbig H n δ) :
    ∀ e ∈ H, ∀ g ∈ H, e ≠ g → e.1.card ≤ k → g.1.card ≤ k → ∀ w ∈ e.1 ∩ g.1,
    e.1.card < k ∨ g.1.card < k ∨ (rdeg (rless H k) w : ℝ) ≤ 1/(3*δ) → ruse n H e g := by
  intro e he g hg ne h1 h2 w hw hc
  refine ⟨ne,⟨w,hw⟩,(rcommon hb.2.1 he hg ne hw).trans ?_⟩
  obtain ⟨hk',hd,hx,hh,h3,_⟩ := rkp ht hn hk hr
  have hsize := fun (e : RE) (he : e ∈ H) => rminSize hk' hd hx hh h3 hl he
  have hdeg := rTwoK hb hk' hr (fun e he => (hsize e he).2) w
  have hs : (k-2)*(k-1)+2*k ≤ n := by
    have h4 : (k-2)*(k-1)+2*k+k = k^2+2 := by
      obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ k)
      rw [hm, show 2+m-2=m by omega,show 2+m-1=m+1 by omega];ring
    have := hr.1
    omega
  rcases hc with ha|ha|ha
  · exact le_trans (Nat.add_le_add (Nat.mul_le_mul (by omega : e.1.card-1 ≤ k-2)
      (by omega : g.1.card-1 ≤ k-1)) hdeg) hs
  · rw [mul_comm]
    exact le_trans (Nat.add_le_add (Nat.mul_le_mul (by omega : g.1.card-1 ≤ k-2)
      (by omega : e.1.card-1 ≤ k-1)) hdeg) hs
  · exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul (by omega : e.1.card-1 ≤ k-1)
      (by omega : g.1.card-1 ≤ k-1)) _)
      (rSharpK hb hk' hr hd (fun e he => (hsize e he).1) (hb.2.1.1 e he (Finset.mem_inter.mp hw).1) ha)
theorem prove_claim_15 : claim_15 :=
  ⟨rTiny,rTinyValid,fun _ _ _ _ ht hn hk hr _ _ hb hl => rproof15 ht hn hk hr hb hl⟩
theorem r45binom (m : ℕ) : 2*m.choose 2 = m*(m-1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose m 2
  simpa [Nat.descFactorial,mul_comm] using h.symm

theorem r45vol {V : RV} {H : RH} {n k : ℕ}
    (h : rbase n V H) (hk : 1000 ≤ k) (hr : rk n k)
    (hmin : ∀ e ∈ H, 998*k ≤ 1000*(e.1.card-1))
    (hex : n < H.card) :
    100*(H.card-n) ≤ (rless H k).card+(H.filter (fun e => e.1.card=k)).card := by
  have hn : 1 < n := by nlinarith [hr.1]
  have hn' : n-1 ≤ k^2+k := by have := hr.2; omega
  have hsum : H.card*(100*(n-1)) ≤ 200*(n.choose 2) +
      (H.filter (fun e => e.1.card ≤ k)).card*(n-1) := by
    calc
      _ = ∑ _e ∈ H, 100*(n-1) := by rw [Finset.sum_const,smul_eq_mul]
      _ ≤ ∑ e ∈ H, (200*e.1.card.choose 2 + (if e.1.card ≤ k then n-1 else 0)) := by
        apply Finset.sum_le_sum
        intro e he
        have ht := r45binom e.1.card
        split_ifs with hc
        · have h₁ := hmin e he
          have h₂ : 998*k ≤ 1000*e.1.card := by omega
          have hh := Nat.mul_le_mul h₁ h₂
          have hx : 99*(n-1) ≤ 100*e.1.card*(e.1.card-1) := by nlinarith
          linarith
        · have h₁ : k ≤ e.1.card-1 := by omega
          have h₂ : k+1 ≤ e.1.card := by omega
          linarith [Nat.mul_le_mul h₂ h₁]
      _ = 200*(∑ e ∈ H, e.1.card.choose 2)+(H.filter (fun e => e.1.card ≤ k)).card*(n-1) := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left 200 (by
        simpa only [h.1] using rVolumeBound h.2.1)) _
  have hc : H.filter (fun e => e.1.card ≤ k) =
      rless H k ∪ H.filter (fun e => e.1.card = k) := by
    ext e
    simp only [rless, Finset.mem_union, Finset.mem_filter,le_iff_lt_or_eq,and_or_left]
  rw [hc] at hsum
  have he : 100*H.card ≤ 100*n + (rless H k ∪ H.filter (fun e => e.1.card=k)).card := by
    apply le_of_mul_le_mul_right _ (show 0 < n-1 by omega)
    rw [add_mul,mul_assoc 100 n,← r45binom n]
    linarith
  have := he.trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
  omega

theorem r45clique {H P : RH} {M : Finset RH} (h : P ⊆ H) (hm : rmaximal H M) :
    ∃ C ⊆ P, P.card ≤ C.card + 2*M.card ∧
      ∀ e ∈ C, ∀ g ∈ C, e ≠ g → (e.1 ∩ g.1).Nonempty := by
  let X := M.biUnion id
  have hb : X.card ≤ 2*M.card := by
    calc
      _ ≤ ∑ A ∈ M, A.card := Finset.card_biUnion_le
      _ = ∑ _A ∈ M, 2 := Finset.sum_congr rfl (fun A ha => (hm.1 A ha).2.1)
      _ = _ := by rw [Finset.sum_const,smul_eq_mul,mul_comm]
  have hc : P ⊆ (P \ X) ∪ X := by
    intro a ha
    by_cases hh : a ∈ X
    · exact Finset.mem_union_right _ hh
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,hh⟩)
  refine ⟨P \ X, Finset.sdiff_subset, (Finset.card_le_card hc).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hb _)), ?_⟩
  intro e he g hg ne
  obtain ⟨he₁,he₂⟩ := Finset.mem_sdiff.mp he
  obtain ⟨hg₁,hg₂⟩ := Finset.mem_sdiff.mp hg
  by_contra hc'
  have hd : Disjoint e.1 g.1 :=
    Finset.disjoint_left.mpr (fun v hv hv' => hc' ⟨v,Finset.mem_inter.mpr ⟨hv,hv'⟩⟩)
  have hr : rmatch {e,g} := by
    intro a ha b hb hne
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | exact hd | exact hd.symm | contradiction
  have hs : ({e,g}:RH) ⊆ H := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact h he₁
    · exact h hg₁
  obtain ⟨B,hB,hbad⟩ := hm.2.2 {e,g} hs (by simp [ne]) hr
  apply hbad
  apply Finset.disjoint_left.mpr
  intro a ha hmem
  have hx : a ∈ X := Finset.mem_biUnion.mpr ⟨B,hB,ha⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl|rfl <;> contradiction

theorem r45greedy {n t : ℕ} {H P C : RH} (hs : C ⊆ P)
    (hc : P.card + 4*t ≤ 2*C.card)
    (hcl : ∀ e ∈ C, ∀ g ∈ C, e ≠ g → (e.1 ∩ g.1).Nonempty)
    (ha : ∀ S ⊆ P, P.card ≤ 2*S.card → ∃ e ∈ S, ∃ g ∈ S, ruse n H e g) :
    rpairs n H P t := by
  have raw : ∀ i ≤ t, ∃ x : ℕ → RE, (∀ j < 2*i, x j ∈ C) ∧
      (∀ j < 2*i, ∀ l < 2*i, j ≠ l → x j ≠ x l) ∧
      (∀ j < i, ruse n H (x (2*j)) (x (2*j+1))) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨fun _ => (∅,0),?_⟩
      simp
    | succ i ih =>
      intro hi
      obtain ⟨x,hx,hd,hp⟩ := ih (by omega)
      let X := (Finset.range (2*i)).image x
      have hxc : X.card ≤ 2*i := Finset.card_image_le.trans (Finset.card_range _).le
      let S := C \ X
      have hxs : X ⊆ C := by
        intro e he
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
        exact hx j (Finset.mem_range.mp hj)
      have hm : S.card + X.card = C.card := Finset.card_sdiff_add_card_eq_card hxs
      obtain ⟨e,he,g,hg,hu⟩ := ha S (Finset.sdiff_subset.trans hs) (by omega)
      obtain ⟨he',heX⟩ := Finset.mem_sdiff.mp he
      obtain ⟨hg',hgX⟩ := Finset.mem_sdiff.mp hg
      have hjX (j : ℕ) (hj : j < 2*i) : x j ∈ X :=
        Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
      have hx1 (j : ℕ) (hj : j < 2*i) : x j ≠ e := by
        intro hh
        exact heX (hh ▸ hjX j hj)
      have hx2 (j : ℕ) (hj : j < 2*i) : x j ≠ g := by
        intro hh
        exact hgX (hh ▸ hjX j hj)
      let y := fun j : ℕ => if j < 2*i then x j else if j = 2*i then e else g
      refine ⟨y,?_,?_,?_⟩
      · intro j hj
        dsimp [y]
        split_ifs with h _
        · exact hx j h
        · exact he'
        · exact hg'
      · intro j hj l hl ne
        dsimp [y]
        split_ifs <;> first
          | exact hd j (by omega) l (by omega) ne
          | exact hx1 j (by omega)
          | exact hx2 j (by omega)
          | exact (hx1 l (by omega)).symm
          | exact (hx2 l (by omega)).symm
          | exact hu.1
          | exact hu.1.symm
          | omega
      · intro j hj
        by_cases hji : j = i
        · simpa [hji,y] using hu
        · have hj₁ : 2*j < 2*i := by omega
          have hj₂ : 2*j+1 < 2*i := by omega
          simpa [y,hj₁,hj₂] using hp j (by omega)
  obtain ⟨x,hx,hd,hp⟩ := raw t le_rfl
  exact ⟨x,fun j hj => hs (hx j hj),fun j hj l hl ne =>
    ⟨hd j hj l hl ne,hcl _ (hx j hj) _ (hx l hl) (hd j hj l hl ne)⟩,hp⟩

theorem r45inc {V : RV} {H P S : RH} {n k : ℕ}
    (h : rbase n V H) (hk : 1000 ≤ k) (hr : rk n k)
    (hd : ∀ v, rdeg H v ≤ 2*k)
    (hp : P = H.filter (fun e => e.1.card=k)) (hs : S ⊆ P)
    (hc : P.card ≤ 2*S.card) (hb : k*(rless H k).card ≤ 16*P.card)
    (hl : 18*k ≤ P.card) :
    ∃ v ∈ V, rdeg (rless H k) v < 100 ∧ 1 < rdeg S v := by
  let A := rless H k
  let B := V.filter (fun v => 100 ≤ rdeg A v)
  have hB : 100*B.card ≤ 16*P.card := by
    calc
      _ = ∑ _v ∈ B, 100 := by rw [Finset.sum_const,smul_eq_mul,mul_comm]
      _ ≤ ∑ v ∈ B, rdeg A v := Finset.sum_le_sum (fun _ hv => (Finset.mem_filter.mp hv).2)
      _ = ∑ e ∈ A, (B ∩ e.1).card := rinc_sum B A
      _ ≤ ∑ _e ∈ A, k := Finset.sum_le_sum (fun e he =>
        (Finset.card_le_card Finset.inter_subset_right).trans (Finset.mem_filter.mp he).2.le)
      _ = k*A.card := by rw [Finset.sum_const,smul_eq_mul,mul_comm]
      _ ≤ _ := hb
  have hs' : S ⊆ H.filter (fun e => e.1.card=k) := hp ▸ hs
  have hsH : S ⊆ H := hs'.trans (Finset.filter_subset _ _)
  have hsum : ∑ v ∈ V, rdeg S v = k*S.card := by
    rw [rinc_sum]
    calc
      _ = ∑ _e ∈ S, k := Finset.sum_congr rfl (fun e he => by
        rw [Finset.inter_eq_right.mpr (h.2.1.1 e (hsH he)),(Finset.mem_filter.mp (hs' he)).2])
      _ = _ := by rw [Finset.sum_const,smul_eq_mul,mul_comm]
  by_contra hc'
  have hsd : (∑ v ∈ V, rdeg S v) ≤ n + 2*k*B.card := by
    calc
      _ ≤ ∑ v ∈ V, (1 + (if 100 ≤ rdeg A v then 2*k else 0)) := by
        apply Finset.sum_le_sum
        intro v hv
        split_ifs with ha
        · exact (rdeg_mono hsH v).trans ((hd v).trans (Nat.le_add_left _ _))
        · exact le_of_not_gt (fun hx => hc' ⟨v,hv,lt_of_not_ge ha,hx⟩)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const,smul_eq_mul,mul_one,h.1,
          ← Finset.sum_filter, Finset.sum_const,smul_eq_mul,mul_comm _ (2*k)]
  rw [hsum] at hsd
  nlinarith only [hk,hr.2,hsd,Nat.mul_le_mul_left k hB,Nat.mul_le_mul_left k hc,
    Nat.mul_le_mul_left k hl,Nat.mul_le_mul_left k hk]

theorem r45rk {N n k : ℕ} {δ : ℝ} (ht : rtiers rTiny [[ri N],[δ],[1]]) (hn : N ≤ n)
    (hr : rminK n k) : rk n k := by
  refine ⟨?_,hr.2.1⟩
  by_cases h : k = 1
  · have hc : 2 ≤ N := by
      have hp := (ht.1 [ri N] (by simp) (ri N) (by simp)).1
      have hd := ht.1 [δ] (by simp) δ (by simp)
      have hN : 0 < N := Nat.pos_of_ne_zero (by intro hh; simp [hh,ri] at hp)
      by_contra hN'
      have hh := ht.2
      have : N=1 := by omega
      norm_num [this,rTiny,ri] at hh
      nlinarith [hd.1,hd.2,hh.1]
    rw [h]
    norm_num
    omega
  · have hp := hr.1
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ k)
    have hv := hr.2.2 (m+1) (by omega) (by omega)
    rw [hm]
    nlinarith

theorem r45pop {n k a b : ℕ}
    (hk : 1000 ≤ k) (h₀ : (k:ℝ)-1 ≤ Real.sqrt n)
    (ha : 300 < a) (hb : Real.sqrt n*a/15 < b) :
    k*a ≤ 16*b ∧ a ≤ b ∧ 18*k ≤ b := by
  have hx := mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg (α:=ℝ) a)
  have hx' : (k:ℝ)*a ≤ 15*b+a := by linarith
  have hc : k*a ≤ 15*b+a := by exact_mod_cast hx'
  have hd := Nat.mul_le_mul_right a hk
  have he := Nat.mul_le_mul_left k ha.le
  omega

theorem prove_claim_45 : claim_45 := by
  refine ⟨rTiny,rTinyValid,?_⟩
  intro N n k δ ht hn V H hb hl hx hr A P ha hp M hm hm'
  have hrk := r45rk ht hn hr
  obtain ⟨hk,hd,hδ,hh,h₃,_⟩ := rkp ht hn hr.1 hrk
  have hmin : ∀ e ∈ H, 998*k ≤ 1000*(e.1.card-1) :=
    fun _ he => (rminSize hk hd hδ hh h₃ hl he).2
  have hdeg := rTwoK hb hk hrk hmin
  have hvol : 100*(H.card-n) ≤ A.card+P.card := r45vol hb hk hrk hmin hx
  obtain ⟨hBA,hAB,hBP⟩ := r45pop hk h₃ ha hp
  have hP : P ⊆ H := Finset.filter_subset _ _
  obtain ⟨C,hs,hc,hcl⟩ := r45clique hP hm
  apply r45greedy hs (by omega) hcl
  intro S hS hs'
  obtain ⟨v,_,hmv,hsd⟩ := r45inc hb hk hrk hdeg (show P = _ from rfl) hS hs' hBA hBP
  obtain ⟨e,he,g,hg,ne⟩ := Finset.one_lt_card.mp (show 1 < (rstarAt S v).card from hsd)
  obtain ⟨he,hev⟩ := Finset.mem_filter.mp he
  obtain ⟨hg,hgv⟩ := Finset.mem_filter.mp hg
  refine ⟨e,he,g,hg,rproof15 ht hn hr.1 hrk hb hl e (hP (hS he)) g (hP (hS hg)) ne
    (Finset.mem_filter.mp (hS he)).2.le (Finset.mem_filter.mp (hS hg)).2.le v
    (Finset.mem_inter.mpr ⟨hev,hgv⟩) (Or.inr (Or.inr ?_))⟩
  have hm' : (rdeg (rless H k) v : ℝ) < 100 := by exact_mod_cast hmv
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 3*δ)).mpr
  nlinarith


noncomputable def rMass (H : RH) : ℝ := ∑ e ∈ H, (e.1.card : ℝ)
theorem rMassMono {H S : RH} (h : S ⊆ H) : rMass S ≤ rMass H :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.cast_nonneg _)
theorem rMassBound {H : RH} :
    ((rcover H).card : ℝ) ≤ rMass H := by
  have h : (rcover H).card ≤ ∑ e ∈ H, e.1.card := Finset.card_biUnion_le
  unfold rMass
  exact_mod_cast h
theorem rMassElt {H : RH} {e : RE} (he : e ∈ H) : (e.1.card : ℝ) ≤ rMass H := by
  have h : ({e} : RH) ⊆ H := Finset.singleton_subset_iff.mpr he
  simpa [rMass] using rMassMono h

theorem r24color {A : RH} {D : RV} {e : RE} {c : RC} {a t : ℝ}
    (ht : 0 < t) (hm : rMass A < a*(t/2))
    (hc : ((redges (A.filter (fun g => (g.1.card:ℝ) < t/2)) e).card:ℝ) + a ≤ D.card) :
    ∃ i ∈ D, (∀ g ∈ redges A e, c g ≠ i) ∧ rMass (rclass A c i) < t/2 := by
  let B := A.image c
  let Y := B.filter (fun i => t/2 ≤ rMass (rclass A c i))
  let X := redges (A.filter (fun g => (g.1.card:ℝ) < t/2)) e
  have h₁ : (Y.card : ℝ) < a := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ t/2)
    calc
      _ = ∑ _i ∈ Y, t/2 := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ Y, rMass (rclass A c i) :=
        Finset.sum_le_sum (fun _ hi => (Finset.mem_filter.mp hi).2)
      _ ≤ ∑ i ∈ B, rMass (rclass A c i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => (Nat.cast_nonneg _).trans rMassBound)
      _ = rMass A := Finset.sum_fiberwise_of_maps_to
        (fun _ h => Finset.mem_image_of_mem c h) (fun j => (j.1.card:ℝ))
      _ < _ := hm
  have h₂ : (X.image c ∪ Y).card < D.card := by
    have h₃ := (Finset.card_union_le (X.image c) Y).trans
      (Nat.add_le_add_right Finset.card_image_le _)
    have h₄ : ((X.image c ∪ Y).card : ℝ) ≤ X.card + (Y.card:ℝ) := by exact_mod_cast h₃
    have hc' : (X.card : ℝ) + a ≤ D.card := hc
    exact_mod_cast (show ((X.image c ∪ Y).card : ℝ) < D.card by linarith)
  obtain ⟨i,hi,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card h₂
  have hlo : rMass (rclass A c i) < t/2 := by
    by_contra! h
    apply hn
    apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    refine ⟨?_,h⟩
    by_contra hni
    have hem : rclass A c i = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro g hg
      exact hni (Finset.mem_image.mpr (Finset.mem_filter.mp hg |> fun p => ⟨g,p.1,p.2⟩))
    rw [hem] at h
    simp [rMass] at h
    linarith
  refine ⟨i,hi,?_,hlo⟩
  intro g hg heq
  obtain ⟨hg,hh⟩ := Finset.mem_filter.mp hg
  have h₅ : (g.1.card : ℝ) < t/2 :=
    (rMassElt (show g ∈ rclass A c i from Finset.mem_filter.mpr ⟨hg,heq⟩)).trans_lt hlo
  exact hn (Finset.mem_union_left _ (Finset.mem_image.mpr
    ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hg,h₅⟩,hh⟩,heq⟩))

theorem r24extend {A : RH} {e : RE} {c : RC} {i : ℕ} {t : ℝ} {C : RE → RV}
    (he : e ∉ A) (h : rgood A c) (hb : rbound A c t) (hc : ∀ g ∈ A, c g ∈ C g)
    (hi : i ∈ C e) (hs : ∀ g ∈ redges A e, c g ≠ i) (hm : rMass (rclass A c i) < t/2)
    (ho : (∀ g ∈ A, t/2 ≤ (g.1.card:ℝ)) ∨ (e.1.card:ℝ) < t/2) :
    ∃ q, rgood (insert e A) q ∧ rbound (insert e A) q t ∧ ∀ g ∈ insert e A, q g ∈ C g := by
  let q := fun g : RE => if g = e then i else c g
  have hx (g : RE) (hg : g ∈ A) : q g = c g := by simp [q,show g ≠ e by intro h';exact he (h' ▸ hg)]
  have heq (j : ℕ) : rclass (insert e A) q j =
      if i = j then insert e (rclass A c j) else rclass A c j := by
    ext g
    by_cases hge : g = e
    · subst g
      by_cases hij : i = j <;> simp [hij,rclass,q,he]
    · by_cases hij : i = j <;> simp [hij,rclass,q,hge]
  have hd (g : RE) (hg : g ∈ rclass A c i) : Disjoint g.1 e.1 := by
    obtain ⟨hg,hcg⟩ := Finset.mem_filter.mp hg
    have hne : g ≠ e := by intro h';exact he (h' ▸ hg)
    exact Finset.disjoint_left.mpr (fun v hv hve => hs g
      (Finset.mem_filter.mpr ⟨hg,hne,⟨v,Finset.mem_inter.mpr ⟨hv,hve⟩⟩⟩) hcg)
  refine ⟨q,?_,?_,?_⟩
  · intro j
    rw [heq]
    split_ifs with hij
    · subst j
      intro g hg l hl hne
      rcases Finset.mem_insert.mp hg with rfl|hg
      · rcases Finset.mem_insert.mp hl with rfl|hl
        · contradiction
        · exact (hd l hl).symm
      · rcases Finset.mem_insert.mp hl with hle|hl
        · subst l
          exact hd g hg
        · exact h i g hg l hl hne
    · exact h j
  · intro j
    rw [heq]
    split_ifs with hij
    · subst j
      rcases ho with ho|ho
      · have hem : rclass A c i = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro g hg
          exact (ho g (Finset.mem_filter.mp hg).1).not_gt ((rMassElt hg).trans_lt hm)
        left
        simp [hem]
      · right
        apply rMassBound.trans
        have hne : e ∉ rclass A c i := fun he' => he (Finset.mem_filter.mp he').1
        unfold rMass at *
        rw [Finset.sum_insert hne]
        linarith
    · exact hb j
  · intro g hg
    rcases Finset.mem_insert.mp hg with rfl|hg
    · simpa [q] using hi
    · rw [hx g hg]
      exact hc g hg

theorem r24greedy {H : RH} {a t : ℝ} {C : RE → RV}
    (ht : 0 < t) (hm : rMass H < a*(t/2))
    (hc : ∀ S ⊆ H, S.Nonempty → ∃ e ∈ S, ((redges S e).card:ℝ) + a ≤ (C e).card) :
    ∃ c, rgood H c ∧ rbound H c t ∧ ∀ e ∈ H, c e ∈ C e := by
  suffices hgen : ∀ A ⊆ H, ∃ c, rgood A c ∧ rbound A c t ∧ ∀ e ∈ A, c e ∈ C e from
    hgen H (Finset.Subset.refl H)
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro hA
    by_cases hem : A.Nonempty
    · let sm := fun e : RE => (e.1.card:ℝ) < t/2
      let X := A.filter sm
      have hs : ∃ e ∈ A, ((redges X e).card:ℝ) + a ≤ (C e).card ∧
          ((∀ g ∈ A, t/2 ≤ (g.1.card:ℝ)) ∨ sm e) := by
        by_cases hx : X.Nonempty
        · obtain ⟨e,he,hc'⟩ := hc X ((Finset.filter_subset _ _).trans hA) hx
          exact ⟨e,(Finset.mem_filter.mp he).1,hc',Or.inr (Finset.mem_filter.mp he).2⟩
        · obtain ⟨e,he,hc'⟩ := hc A hA hem
          refine ⟨e,he,?_,Or.inl ?_⟩
          · apply le_trans _ hc'
            have hxe : redges X e ⊆ redges A e := Finset.filter_subset_filter _ (Finset.filter_subset _ _)
            exact add_le_add_left (Nat.cast_le.mpr (Finset.card_le_card hxe)) _
          · intro g hg
            exact le_of_not_gt (fun h => hx ⟨g,Finset.mem_filter.mpr ⟨hg,h⟩⟩)
      obtain ⟨e,he,hh,ho⟩ := hs
      let B := A.erase e
      have hb : B ⊆ A := Finset.erase_subset _ _
      obtain ⟨c,h,hb',hc'⟩ := ih B (Finset.erase_ssubset he) (hb.trans hA)
      have hh' : ((redges (B.filter sm) e).card:ℝ) + a ≤ (C e).card := by
        have hxe : redges (B.filter sm) e ⊆ redges X e :=
          Finset.filter_subset_filter _ (Finset.filter_subset_filter _ hb)
        exact (add_le_add_left (Nat.cast_le.mpr (Finset.card_le_card hxe)) _).trans hh
      obtain ⟨i,hi,hs',hm'⟩ := r24color (c:=c) ht ((rMassMono (hb.trans hA)).trans_lt hm) hh'
      have aux := r24extend (Finset.notMem_erase _ _) h hb' hc' hi hs' hm'
        (ho.imp_left fun ho' g hg => ho' g (hb hg))
      simpa only [B,Finset.insert_erase he] using aux
    · rw [Finset.not_nonempty_iff_eq_empty.mp hem]
      refine ⟨fun _ => 0,?_⟩
      simp [rgood,rmatch,rclass,rbound]

theorem r24mass {H : RH} {V : RV} {n r : ℕ} {a b : ℝ} (h : rbase n V H)
    (hn : 0 < n) (hr : 2 ≤ r) (hx : ri r ≤ a*b/8) (hs : ∀ e ∈ H, r ≤ e.1.card) :
    rMass H < a*n*(b*n/2) := by
  have hm : r*(∑ e ∈ H, e.1.card) ≤ 2*n*n := by
    calc
      _ = ∑ e ∈ H, r*e.1.card := by rw [Finset.mul_sum]
      _ ≤ ∑ e ∈ H, 4*e.1.card.choose 2 := by
        apply Finset.sum_le_sum
        intro e he
        have hh := Nat.mul_le_mul_right e.1.card (by have := hs e he;omega : r ≤ 2*(e.1.card-1))
        linarith [r45binom e.1.card]
      _ = 4*(∑ e ∈ H, e.1.card.choose 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ 4*n.choose 2 := Nat.mul_le_mul_left _ (by simpa [h.1] using rVolumeBound h.2.1)
      _ ≤ _ := by linarith [r45binom n,Nat.mul_le_mul_left n (Nat.sub_le n 1)]
  have hm' : (r:ℝ)*rMass H ≤ 2*n*n := by
    unfold rMass
    exact_mod_cast hm
  have hp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have ht := (div_le_iff₀ hp).mp hx
  apply lt_of_mul_lt_mul_left _ hp.le
  have hh := mul_le_mul_of_nonneg_right ht (sq_nonneg (n:ℝ))
  linarith [show 0 < (n:ℝ)^2 by positivity]

theorem prove_claim_24 : claim_24 := by
  refine ⟨rTiny,rTinyValid,?_⟩
  intro N n r a b ht _ _ hn V H h hb o _ C hc
  have hp := (ht.1 [ri N] (by simp) (ri N) (by simp)).1
  have hr := (ht.1 [ri r] (by simp) (ri r) (by simp)).1
  have ha := ht.1 [a,b] (by simp) a (by simp)
  have hb' := ht.1 [a,b] (by simp) b (by simp)
  have hN : 0 < N := Nat.pos_of_ne_zero (by intro hh; simp [hh,ri] at hp)
  have hr' : 0 < r := Nat.pos_of_ne_zero (by intro hh; simp [hh,ri] at hr)
  have hn' : 0 < n := hN.trans_le hn
  have hh := ht.2
  simp [rTiny] at hh
  have hr2 : 2 ≤ r := by
    by_contra hh'
    have : r = 1 := by omega
    norm_num [this,ri] at hh
    nlinarith [ha.1,ha.2]
  have hab : ri r ≤ a*b/8 := by
    rcases le_total a b with h|h
    · nlinarith [ha.1,mul_le_mul_of_nonneg_left h ha.1.le]
    · nlinarith [hb'.1,mul_le_mul_of_nonneg_right h hb'.1.le]
  apply r24greedy (mul_pos hb'.1 (Nat.cast_pos.mpr hn')) (r24mass h hn' hr2 hab hb)
  intro S hs hs'
  obtain ⟨e,he,hmax⟩ := Finset.exists_max_image S o hs'
  refine ⟨e,he,le_trans ?_ (hc e (hs he))⟩
  have hsub : redges S e ⊆ (redges H e).filter (fun g => o g ≤ o e) := by
    intro g hg
    obtain ⟨hg,hh⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hs hg,hh⟩,hmax g hg⟩
  exact add_le_add_left (Nat.cast_le.mpr (Finset.card_le_card hsub)) _

theorem r48pre {N n r q : ℕ} {β γ σ δ η : ℝ}
    (ht : rtiers rTiny [[ri N],[ri r],[ri q,β],[γ],[σ],[δ],[η],[1]]) (hn : N ≤ n) :
    0 < n ∧ 2 ≤ r ∧ 0 < β ∧ 0 < σ ∧ η ≤ 1 ∧ σ ≤ 1/10 ∧
    100 ≤ σ*n ∧ (r:ℝ) ≤ β*n/4 ∧ ri r ≤ (σ/4)*(β/5)/8 := by
  have hi := (ht.1 [ri N] (by simp) (ri N) (by simp)).1
  have hj := (ht.1 [ri r] (by simp) (ri r) (by simp)).1
  have hb := ht.1 [ri q,β] (by simp) β (by simp)
  have hc := ht.1 [γ] (by simp) γ (by simp)
  have hs := ht.1 [σ] (by simp) σ (by simp)
  have hd := ht.1 [δ] (by simp) δ (by simp)
  have he := ht.1 [η] (by simp) η (by simp)
  have hN : 0 < N := Nat.pos_of_ne_zero (by intro h; simp [h,ri] at hi)
  have hr : 0 < r := Nat.pos_of_ne_zero (by intro h; simp [h,ri] at hj)
  have hx := ht.2
  simp [rTiny] at hx
  obtain ⟨ht₁,⟨_,ht₂⟩,⟨_,ht₃⟩,ht₄,ht₅,_⟩ := hx
  have hσ : σ ≤ 1/10 := by nlinarith [hd.1,hd.2]
  have hβ : β ≤ σ := by nlinarith [hs.1,hs.2,hc.1,hc.2]
  have hri : ri r ≤ β/100 := by nlinarith [hb.1,hb.2]
  have hrc : 2 ≤ r := by
    by_contra h
    have : r = 1 := by omega
    norm_num [this,ri] at hri
    linarith [hb.2]
  have hN' : ri N ≤ ri r * β/100 := by
    nlinarith [mul_le_mul_of_nonneg_left hri hj.le]
  have hh := (div_le_iff₀ (Nat.cast_pos.mpr hN : (0:ℝ)<N)).mp hN'
  have hr' : (0:ℝ)<r := Nat.cast_pos.mpr hr
  have hm : (r:ℝ) ≤ β*N/100 := by
    have heq : ri r * β /100 * N = (β*N/100)/(r:ℝ) := by
      unfold ri
      ring
    rw [heq] at hh
    simpa using (le_div_iff₀ hr').mp hh
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hr₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hm' : (r:ℝ) ≤ β*n/100 := by linarith [mul_le_mul_of_nonneg_left hn' hb.1.le]
  exact ⟨hN.trans_le hn,hrc,hb.1,hs.1,he.2,hσ,
    by linarith [mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (α:=ℝ) n)],
    by linarith,by nlinarith [mul_le_mul_of_nonneg_right hβ hb.1.le]⟩

theorem r48fwd {S R H : RH} {o : RC} {e : RE}
    (hd : Disjoint S R)
    (hs : ∀ g ∈ S, g ∈ H ∧ o g ≤ o e)
    (hr : ∀ g ∈ R, g ∈ H ∧ o g ≤ o e) :
    (redges S e).card + (redges R e).card ≤ rforward H o e := by
  have hx : Disjoint (redges S e) (redges R e) :=
    Finset.disjoint_left.mpr (fun _ hg hg' =>
      Finset.disjoint_left.mp hd (Finset.mem_filter.mp hg).1 (Finset.mem_filter.mp hg').1)
  rw [← Finset.card_union_of_disjoint hx]
  apply Finset.card_le_card
  intro g hg
  rcases Finset.mem_union.mp hg with hg|hg
  · obtain ⟨hg,hh⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(hs _ hg).1,hh⟩,(hs _ hg).2⟩
  · obtain ⟨hg,hh⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(hr _ hg).1,hh⟩,(hr _ hg).2⟩

theorem r48deg {H X Y L W Z S M : RH} {n m : ℕ} {β η σ : ℝ}
    (hl : rlevels n H X Y L W Z m β η σ) (he : η ≤ 1) (hσ : σ ≤ 1/10) (hs : 0 < σ)
    (hS : S ⊆ (Y ∪ X) \ M) (hne : S.Nonempty) :
    ∃ e ∈ S, ((redges S e).card : ℝ) +
      (redges ((L \ M) \ rhuge H n β) e).card ≤ (1-2*σ)*n := by
  let I := rhuge H n β
  let P := H \ I
  let R := (L \ M) \ I
  obtain ⟨o₁,o₂,W₁,a,b,z,_,_,ha,hX,_,_,hb,_,hY,hL,_⟩ := hl
  let A := rpre P o₁ a
  have hR (g : RE) (hg : g ∈ R) : g ∈ A ∧ g ∉ Y := by
    obtain ⟨hg,hg'⟩ := Finset.mem_sdiff.mp hg
    have hgl := (Finset.mem_sdiff.mp hg).1
    rw [hL] at hgl
    obtain ⟨hga,hgy⟩ := Finset.mem_sdiff.mp hgl
    exact ⟨(Finset.mem_union.mp hga).resolve_right hg',hgy⟩
  have hSX (g : RE) (hg : g ∈ S) : g ∈ Y ∨ g ∈ X :=
    Finset.mem_union.mp (Finset.mem_sdiff.mp (hS hg)).1
  have hd : Disjoint S R := by
    apply Finset.disjoint_left.mpr
    intro g hg hg'
    have hh := (hSX g hg).resolve_left (hR g hg').2
    rw [hX] at hh
    exact (Finset.mem_sdiff.mp hh).2 (hR g hg').1
  by_cases hx : (S ∩ X).Nonempty
  · obtain ⟨e,he',ho⟩ := Finset.exists_max_image (S ∩ X) o₁ hx
    obtain ⟨hes,hex⟩ := Finset.mem_inter.mp he'
    rw [hX] at hex
    obtain ⟨hep,hea⟩ := Finset.mem_sdiff.mp hex
    have hoe : o₁ a < o₁ e := lt_of_not_ge (fun hh => hea (Finset.mem_filter.mpr ⟨hep,hh⟩))
    have hm (g : RE) (hg : g ∈ A) : g ∈ P ∧ o₁ g ≤ o₁ e :=
      ⟨(Finset.mem_filter.mp hg).1,le_trans (Finset.mem_filter.mp hg).2 hoe.le⟩
    have hp (g : RE) (hg : g ∈ S) : g ∈ P ∧ o₁ g ≤ o₁ e := by
      rcases hSX g hg with h|h
      · rw [hY] at h
        exact hm g (Finset.mem_sdiff.mp h).1
      · have hh := ho g (Finset.mem_inter.mpr ⟨hg,h⟩)
        rw [hX] at h
        exact ⟨(Finset.mem_sdiff.mp h).1,hh⟩
    have hhh := r48fwd hd hp (fun g hg => hm g (hR g hg).1)
    have hhh' : ((redges S e).card:ℝ) + (redges R e).card ≤ rforward P o₁ e := by exact_mod_cast hhh
    exact ⟨e,hes,hhh'.trans ((ha.2.2.2.2.1 e hep hoe).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)))⟩
  · have hSY (g : RE) (hg : g ∈ S) : g ∈ A \ rpre A o₂ b := by
      have hh := (hSX g hg).resolve_right (fun h => hx ⟨g,Finset.mem_inter.mpr ⟨hg,h⟩⟩)
      rw [hY] at hh
      exact hh
    obtain ⟨e,hes,ho⟩ := Finset.exists_max_image S o₂ hne
    obtain ⟨hea,heb⟩ := Finset.mem_sdiff.mp (hSY e hes)
    have hoe : o₂ b < o₂ e := lt_of_not_ge (fun hh => heb (Finset.mem_filter.mpr ⟨hea,hh⟩))
    have hm (g : RE) (hg : g ∈ R) : g ∈ A ∧ o₂ g ≤ o₂ e := by
      obtain ⟨hga,hgy⟩ := hR g hg
      rw [hY] at hgy
      have hh : g ∈ rpre A o₂ b := by
        by_contra hh
        exact hgy (Finset.mem_sdiff.mpr ⟨hga,hh⟩)
      exact ⟨hga,le_trans (Finset.mem_filter.mp hh).2 hoe.le⟩
    have hhh := r48fwd hd (fun g hg => ⟨(Finset.mem_sdiff.mp (hSY g hg)).1,ho g hg⟩) hm
    have hhh' : ((redges S e).card:ℝ) + (redges R e).card ≤ rforward A o₂ e := by exact_mod_cast hhh
    exact ⟨e,hes,hhh'.trans ((hb.2.2.2.2.1 e hea hoe).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)))⟩

theorem r48sub {H S : RH} {n : ℕ} {V : RV} (h : rbase n V H) (hs : S ⊆ H) :
    rbase n V S :=
  ⟨h.1,⟨fun e he => h.2.1.1 e (hs he),fun e he g hg => h.2.1.2 e (hs he) g (hs hg)⟩,
    fun _ he _ hg => h.2.2 (hs he) (hs hg)⟩

theorem r48huge {V : RV} {H : RH} {n r : ℕ} {β σ : ℝ}
    (h : rbase n V H) (hn : 0 < n) (hr : 2 ≤ r) (hb : 0 < β)
    (h₁ : (r:ℝ) ≤ β*n/4) (h₂ : ri r ≤ (σ/4)*(β/5)/8) :
    ((rhuge H n β).card : ℝ) < σ*n/10 := by
  let I := rhuge H n β
  have hi : I ⊆ H := Finset.filter_subset _ _
  have hri (e : RE) (he : e ∈ I) : r ≤ e.1.card :=
    Nat.cast_le.mp (h₁.trans (Finset.mem_filter.mp he).2)
  have hh := r24mass (r48sub h hi) hn hr h₂ hri
  have hmass : (I.card : ℝ)*(β*n/4) ≤ rMass I := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun e he => (Finset.mem_filter.mp he).2)
  change (I.card:ℝ) < σ*n/10
  apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ β*n/4)
  linarith

theorem r48list {C D : RV} {S R I : RH} {e : RE} {n : ℕ} {σ : ℝ} {c : RC}
    (hs : 100 ≤ σ*n) (hi : (I.card : ℝ) < σ*n/10)
    (hcd : Disjoint C D) (ht : D.card + C.card = ⌊(1-3*σ/2)*n⌋₊)
    (he : ((redges S e).card : ℝ) + (redges R e).card ≤ (1-2*σ)*n) :
    ((redges S e).card : ℝ) + σ/4*n ≤
      (((C ∪ D) \ I.image c) \ (redges R e).image c).card := by
  let F := C ∪ D
  let G := F \ I.image c
  let X := G \ (redges R e).image c
  have hf : F.card = ⌊(1-3*σ/2)*n⌋₊ := by
    rw [Finset.card_union_of_disjoint hcd,add_comm,ht]
  have hg : F.card ≤ G.card + I.card :=
    Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_left Finset.card_image_le _)
  have hx : G.card ≤ X.card + (redges R e).card :=
    Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_left Finset.card_image_le _)
  have hf' : (1-3*σ/2)*n < (F.card:ℝ)+1 := by rw [hf];exact Nat.lt_floor_add_one _
  have hg' : (F.card:ℝ) ≤ (G.card:ℝ) + I.card := by exact_mod_cast hg
  have hx' : (G.card:ℝ) ≤ (X.card:ℝ) + (redges R e).card := by exact_mod_cast hx
  change _ ≤ (X.card : ℝ)
  linarith

theorem prove_claim_48 : claim_48 := by
  refine ⟨rTiny,rTinyValid,?_⟩
  intro N n r u β γ σ δ η V H hh X Y L W Z m hl _ ζ c C D E _ _ _ _ _ _ _ _ hD ht I A
  obtain ⟨ht',hn,h,hmin⟩ := hh
  obtain ⟨hn',hr,hb,hs,he,hσ,h₀,h₁,h₂⟩ := r48pre ht' hn
  have hi := r48huge h hn' hr hb h₁ h₂
  let B := L \ rmed H r u
  let R := B \ rhuge H n β
  let Q := fun e => ((C ∪ D) \ I) \ (redges R e).image c
  have ha : A ⊆ H := by
    obtain ⟨o₁,o₂,W₁,a,b,z,_,_,_,hX,_,_,_,_,hY,_⟩ := hl
    intro g hg
    rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hg).1 with hg|hg
    · rw [hY] at hg
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hg).1).1).1
    · rw [hX] at hg
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hg).1).1
  have hAr (e : RE) (hₑ : e ∈ A) : r ≤ e.1.card := by
    have hne := (Finset.mem_sdiff.mp hₑ).2
    exact le_of_lt (lt_of_not_ge (fun hx => hne (Finset.mem_filter.mpr ⟨ha hₑ,hmin e (ha hₑ),hx⟩)))
  have hm := r24mass (r48sub h ha) hn' hr h₂ hAr
  have hcd : Disjoint C D := Finset.disjoint_left.mpr
    (fun _ hc hd => Finset.disjoint_left.mp hD hd (Finset.mem_union_left _ hc))
  have hsel : ∀ S ⊆ A, S.Nonempty → ∃ e ∈ S,
      ((redges S e).card:ℝ) + σ/4*n ≤ (Q e).card := by
    intro S hS hne
    obtain ⟨e,he',hx⟩ := r48deg hl he hσ hs hS hne
    exact ⟨e,he',r48list (c:=c) h₀ hi hcd ht hx⟩
  obtain ⟨q,hg,hb',hq⟩ := r24greedy (by positivity : (0:ℝ)<β/5*n) hm hsel
  rw [show β/5*n = β*n/5 by ring] at hb'
  refine ⟨q,⟨hg,?_,hb'⟩,?_⟩
  · intro k hk
    obtain ⟨e,he',rfl⟩ := Finset.mem_image.mp hk
    exact (Finset.mem_sdiff.mp (hq e he')).1
  · intro e he' g hg' heq
    obtain ⟨hgB,ht'⟩ := Finset.mem_filter.mp hg'
    obtain ⟨hh',hn'⟩ := Finset.mem_sdiff.mp (hq e he')
    by_cases hgi : g ∈ rhuge H n β
    · exact (Finset.mem_sdiff.mp hh').2 (Finset.mem_image.mpr ⟨g,hgi,heq.symm⟩)
    · exact hn' (Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hgB,hgi⟩,ht'⟩,heq.symm⟩)


noncomputable def r47F (H : RH) (e : RE) : ℝ := ∑ v ∈ e.1, (rdeg H v : ℝ)
noncomputable def r47T (V : RV) (H : RH) : ℝ := ∑ v ∈ V, (rdeg H v : ℝ)^2
noncomputable def r47D (V : RV) (H : RH) : ℝ := ∑ v ∈ V, (rdeg H v : ℝ)
noncomputable def r47R (H : RH) : ℝ := ∑ e ∈ H, (e.1.card:ℝ)^2
theorem r47CS (H : RH) (f : RE → ℝ) :
    (∑ e ∈ H, f e)^2 ≤ H.card*∑ e ∈ H, (f e)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq H (fun _ => (1:ℝ)) f

theorem r47ex {V : RV} {H : RH} (h : rmult V H) (f : RE → ℕ → ℝ) :
    ∑ e ∈ H, ∑ v ∈ e.1, f e v = ∑ v ∈ V, ∑ e ∈ rstarAt H v, f e v := by
  calc
    _ = ∑ e ∈ H, ∑ v ∈ V, (if v ∈ e.1 then f e v else 0) := by
      apply Finset.sum_congr rfl
      intro e he
      have hs : V.filter (fun v => v ∈ e.1) = e.1 := by
        ext v
        simp only [Finset.mem_filter,and_iff_right_iff_imp]
        exact fun hv => h.1 e he hv
      rw [← Finset.sum_filter,hs]
    _ = _ := by rw [Finset.sum_comm];simp only [rstarAt,Finset.sum_filter]

theorem r47DS {V : RV} {H : RH} (h : rmult V H) :
    (r47D V H)^2 ≤ H.card*r47R H := by
  have hd : (∑ e ∈ H, (e.1.card:ℝ)) = r47D V H := by
    simpa [r47D,rstarAt,rdeg] using r47ex h (fun _ _ => 1)
  rw [← hd]
  exact r47CS H (fun e => (e.1.card:ℝ))

theorem r47TS {V : RV} {H : RH} (h : rmult V H) :
    (∑ e ∈ H, r47F H e) = r47T V H := by
  simpa [r47T,r47F,rstarAt,rdeg,sq] using r47ex h (fun _ v => (rdeg H v:ℝ))

theorem r47star {V : RV} {H : RH} (h : rmult V H) (v : ℕ) :
    ∑ e ∈ rstarAt H v, r47F H e ≤ r47D V H + (rdeg H v:ℝ)^2 := by
  let F := fun e : RE => e.1.erase v
  let X := rstarAt H v
  have hdis : Set.PairwiseDisjoint (↑X : Set RE) F := by
    intro e he g hg hne
    obtain ⟨he₁,he₂⟩ := Finset.mem_filter.mp he
    obtain ⟨hg₁,hg₂⟩ := Finset.mem_filter.mp hg
    refine Finset.disjoint_left.mpr ?_
    intro w hw hw'
    obtain ⟨ne,he'⟩ := Finset.mem_erase.mp hw
    exact ne (Finset.card_le_one.mp (h.2 e he₁ g hg₁ hne) w
      (Finset.mem_inter.mpr ⟨he',(Finset.mem_erase.mp hw').2⟩) v
      (Finset.mem_inter.mpr ⟨he₂,hg₂⟩))
  have hsub : X.biUnion F ⊆ V := by
    intro w hw
    obtain ⟨e,he,hw⟩ := Finset.mem_biUnion.mp hw
    exact h.1 e (Finset.mem_filter.mp he).1 (Finset.mem_erase.mp hw).2
  calc
    _ = ∑ e ∈ X, ((∑ w ∈ F e, (rdeg H w:ℝ)) + rdeg H v) := by
      apply Finset.sum_congr rfl
      intro e he
      exact (Finset.sum_erase_add _ _ (Finset.mem_filter.mp he).2).symm
    _ = (∑ w ∈ X.biUnion F, (rdeg H w:ℝ)) + (rdeg H v:ℝ)^2 := by
      rw [Finset.sum_add_distrib, Finset.sum_biUnion hdis, Finset.sum_const,nsmul_eq_mul,sq]
      rfl
    _ ≤ _ := add_le_add_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)) _

theorem r47TT {V : RV} {H : RH} {x : ℝ} (h : rmult V H) (hd : rlim V H x) :
    (r47T V H)^2 ≤ H.card*((r47D V H)^2 + x*r47T V H) := by
  have hu : ∑ e ∈ H, (r47F H e)^2 = ∑ v ∈ V, (rdeg H v:ℝ)*∑ e ∈ rstarAt H v, r47F H e := by
    calc
      _ = ∑ e ∈ H, ∑ v ∈ e.1, (rdeg H v:ℝ)*r47F H e := by
        simp only [← Finset.sum_mul,r47F,sq]
      _ = _ := by
        rw [r47ex h (fun e v => (rdeg H v:ℝ)*r47F H e)]
        simp only [Finset.mul_sum]
  have hv : ∑ e ∈ H, (r47F H e)^2 ≤ (r47D V H)^2+x*r47T V H := by
    rw [hu]
    calc
      _ ≤ ∑ v ∈ V, ((rdeg H v:ℝ)*r47D V H + x*(rdeg H v:ℝ)^2) := by
        apply Finset.sum_le_sum
        intro v hv
        have hh := mul_le_mul_of_nonneg_left (r47star h v) (Nat.cast_nonneg (α:=ℝ) (rdeg H v))
        rw [mul_add] at hh
        exact hh.trans (add_le_add_right (mul_le_mul_of_nonneg_right (hd _ hv) (sq_nonneg _)) _)
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,sq (r47D V H)];rfl
  have hx := r47CS H (r47F H)
  rw [r47TS h] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))

theorem r47deg {V : RV} {H : RH} {x : ℝ}
    (h : rmult V H) (hs : H.Nonempty) (hx : 0 < x) (hd : rlim V H x) (hr : r47R H ≤ x^2) :
    ∃ e ∈ H, ((redges H e).card:ℝ) ≤ 2*x := by
  let y : ℝ := H.card*x
  have hy : 0 < y := mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hs)) hx
  have ht : r47T V H ≤ 2*y := by
    have hh := r47TT h hd
    have dd := (r47DS h).trans (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))
    have hb : (r47T V H)^2 ≤ y^2 + y*r47T V H := by
      unfold y
      linarith [mul_le_mul_of_nonneg_left dd (Nat.cast_nonneg (α:=ℝ) H.card)]
    by_contra! h'
    nlinarith [mul_pos (show 0 < r47T V H-2*y by linarith) (show 0 < r47T V H+y by linarith)]
  have hg (e : RE) : ((redges H e).card : ℝ) ≤ r47F H e := by
    have hsub : redges H e ⊆ e.1.biUnion (rstarAt H) := by
      intro g hg
      obtain ⟨hg,_,v,hv⟩ := Finset.mem_filter.mp hg
      obtain ⟨hv,hv'⟩ := Finset.mem_inter.mp hv
      exact Finset.mem_biUnion.mpr ⟨v,hv', Finset.mem_filter.mpr ⟨hg,hv⟩⟩
    have hh : (redges H e).card ≤ ∑ v ∈ e.1, rdeg H v :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    unfold r47F
    exact_mod_cast hh
  by_contra! hu
  have hlt : (∑ _e ∈ H, 2*x) < ∑ e ∈ H, r47F H e :=
    Finset.sum_lt_sum_of_nonempty hs (fun e he => (hu _ he).trans_le (hg e))
  rw [Finset.sum_const,nsmul_eq_mul,r47TS h] at hlt
  unfold y at ht
  linarith

noncomputable def r47tiny (x : ℝ) :=
  min (rTiny x) (min (x^2/10^20) ((x^2/10^20)^4/3))
theorem r47valid : rvalid r47tiny := by
  constructor
  · intro x hx hi
    have hh := rTinyValid.1 x hx hi
    unfold r47tiny
    exact ⟨lt_min hh.1 (lt_min (by positivity) (by positivity)),(min_le_left _ _).trans hh.2⟩
  · intro x y hx hy hi
    apply min_le_min (rTinyValid.2 _ _ hx hy hi)
    apply min_le_min <;> gcongr

theorem r47pre {N n r q : ℕ} {β γ σ δ η : ℝ}
    (ht : rtiers r47tiny [[ri N],[ri r],[ri q,β],[γ],[σ],[δ],[η],[1]]) (_hn : N ≤ n) :
    rtiers rTiny [[ri N],[ri r],[ri q,β],[γ],[σ],[δ],[η],[1]] ∧
    0 < δ ∧ σ ≤ δ/100000000 ∧ ri r ≤ σ ∧
    1-δ^2/10^12 ≤ (1-3*σ-7*(3*σ)^(1/4:ℝ)/1)^2/(1+3*(3*σ)^(1/4:ℝ)*(1:ℝ)^4) := by
  have ht' : rtiers rTiny [[ri N],[ri r],[ri q,β],[γ],[σ],[δ],[η],[1]] :=
    ⟨ht.1,ht.2.imp (fun _ _ h _ hx _ hy => (h _ hx _ hy).trans (min_le_left _ _))⟩
  have hx := ht.2
  simp at hx
  have hσ := hx.2.2.2.2.1
  have hδ := ht.1 [δ] (by simp) δ (by simp)
  have hs := ht.1 [σ] (by simp) σ (by simp)
  have hb := ht.1 [ri q,β] (by simp) β (by simp)
  have hg := ht.1 [γ] (by simp) γ (by simp)
  have ht₁ := hσ.trans (show r47tiny δ ≤ δ^2/10^20 from
    (min_le_right _ _).trans (min_le_left _ _))
  have ht₂ := hσ.trans (show r47tiny δ ≤ (δ^2/10^20)^4/3 from
    (min_le_right _ _).trans (min_le_right _ _))
  have hy := ht'.2
  simp [rTiny] at hy
  have hσ' : σ ≤ δ/100000000 := by nlinarith [hδ.1,hδ.2]
  have hr : ri r ≤ σ := by nlinarith [hb.1,hb.2,hg.1,hg.2,hs.1,hs.2]
  refine ⟨ht',hδ.1,hσ',hr,?_⟩
  let u := (3*σ)^(1/4:ℝ)
  have hu : 0 ≤ u := Real.rpow_nonneg (by linarith [hs.1]) _
  have hu' : u ≤ δ^2/10^20 := by
    have hh := Real.rpow_le_rpow (show 0 ≤ 3*σ by linarith [hs.1])
      (show 3*σ ≤ (δ^2/10^20)^4 by linarith) (by positivity : (0:ℝ) ≤ 1/4)
    have op : ((δ^2/10^20)^4)^(1/4:ℝ) = δ^2/10^20 := by
      simpa [one_div] using (Real.pow_rpow_inv_natCast (show 0 ≤ δ^2/10^20 by positivity)
        (show (4:ℕ) ≠ 0 by decide))
    exact hh.trans op.le
  rw [div_one,one_pow,mul_one]
  apply (le_div_iff₀ (show 0 < 1+3*u by positivity)).mpr
  change (1-δ^2/10^12)*(1+3*u) ≤ (1-3*σ-7*u)^2
  linarith only [sq_nonneg (3*σ+7*u), mul_nonneg (sq_nonneg δ) hu, hu',ht₁,sq_nonneg δ]

theorem r47lim {V : RV} {S : RH} {n r : ℕ} {δ : ℝ}
    (h : rbase n V S) (hr : 2 ≤ r) (hs : ∀ e ∈ S, r ≤ e.1.card)
    (ht : ri r ≤ δ/100000000) : rlim V S (δ*n/100000) := by
  intro v _
  have hsum : rdeg S v*r ≤ 2*n := by
    calc
      _ = ∑ _e ∈ rstarAt S v, r := by rw [Finset.sum_const,smul_eq_mul];rfl
      _ ≤ ∑ e ∈ rstarAt S v, 2*(e.1.card-1) := by
        apply Finset.sum_le_sum
        intro e he
        have := hs e (Finset.mem_filter.mp he).1
        omega
      _ = 2*(rnbr S v).card := by rw [← Finset.mul_sum,rnbr_card h.2.1]
      _ ≤ _ := Nat.mul_le_mul_left _
        ((Finset.card_le_card ((rnbr_sub h.2.1 v).trans (Finset.erase_subset _ _))).trans h.1.le)
  have hsum' : (rdeg S v:ℝ)*r ≤ 2*n := by exact_mod_cast hsum
  have hp : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hb := (div_le_iff₀ hp).mp ht
  apply le_of_mul_le_mul_right _ hp
  linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) n)]

theorem r47res {V : RV} {S W : RH} {n : ℕ} {δ : ℝ}
    (h : rbase n V (S ∪ W)) (hn : 2 ≤ n) (hs : ∀ e ∈ S, 2 ≤ e.1.card)
    (hd : Disjoint S W) (hv : 1-δ^2/10^12 ≤ rvol W n) :
    r47R S ≤ (δ*n/100000)^2 := by
  have hvol := rVolumeBound h.2.1
  rw [Finset.sum_union hd,h.1] at hvol
  have hv' : (↑(∑ e ∈ S, e.1.card.choose 2) : ℝ) +
      (↑(∑ e ∈ W, e.1.card.choose 2) : ℝ) ≤ n.choose 2 := by exact_mod_cast hvol
  have hl := (le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hn) : (0:ℝ)<n.choose 2)).mp hv
  have hcs : 2*(n.choose 2:ℝ) ≤ (n:ℝ)*n := by
    exact_mod_cast ((r45binom n).le.trans (Nat.mul_le_mul_left n (Nat.sub_le n 1)))
  have hm : r47R S ≤ 4*(↑(∑ e ∈ S, e.1.card.choose 2) : ℝ) := by
    unfold r47R
    rw [Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    have hh := Nat.mul_le_mul_left e.1.card (show e.1.card ≤ 2*(e.1.card-1) by have := hs e he;omega)
    have hx : e.1.card^2 ≤ 4*e.1.card.choose 2 := by linarith [r45binom e.1.card]
    exact_mod_cast hx
  linarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg δ),sq_nonneg (δ*n)]

theorem r47geom {H X Y L W Z : RH} {n m : ℕ} {β η σ δ : ℝ}
    (hl : rlevels n H X Y L W Z m β η σ)
    (hv : 1-δ^2/10^12 ≤ (1-3*σ-7*(3*σ)^(1/4:ℝ)/1)^2/(1+3*(3*σ)^(1/4:ℝ)*(1:ℝ)^4)) :
    Z ⊆ H ∧ W ⊆ H ∧ Disjoint Z W ∧ 1-δ^2/10^12 ≤ rvol W n := by
  let P := H \ rhuge H n β
  obtain ⟨o₁,o₂,W₁,a,b,z,_,_,_,_,_,_,hb,_,_,hL,_,_,hz,hZ,_⟩ := hl
  let A := rpre P o₁ a
  have hA : A ⊆ H := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hi : rhuge H n β ⊆ H := Finset.filter_subset _ _
  have hl' : L ⊆ H := by
    rw [hL]
    exact Finset.sdiff_subset.trans (Finset.union_subset hA hi)
  rw [hZ]
  refine ⟨Finset.sdiff_subset.trans hl',hb.1.trans hA,?_,hv.trans hb.2.2.2.1⟩
  apply Finset.disjoint_left.mpr
  intro e he he'
  exact (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨hb.1 he',hz e he'⟩)

theorem prove_claim_47 : claim_47 := by
  refine ⟨r47tiny,r47valid,?_⟩
  intro N n r u β γ σ δ η V H hh X Y L W Z m hl hm ζ
  obtain ⟨ht,hn,h,hmin⟩ := hh
  obtain ⟨ht',hd,hsig,hri,hvol⟩ := r47pre ht hn
  obtain ⟨hn',hr,hb,hs,_,hσ,h₀,_,h₂⟩ := r48pre ht' hn
  obtain ⟨hZ,hW,hdis,hv⟩ := r47geom hl hvol
  let A := Z \ rmed H r u
  have hA : A ⊆ H := Finset.sdiff_subset.trans hZ
  have hAr (e : RE) (he : e ∈ A) : r ≤ e.1.card := by
    have hne := (Finset.mem_sdiff.mp he).2
    exact le_of_lt (lt_of_not_ge (fun hx => hne (Finset.mem_filter.mpr ⟨hA he,hmin e (hA he),hx⟩)))
  have hmass := r24mass (r48sub h hA) hn' hr h₂ hAr
  have hn₂ : 2 ≤ n := by
    by_contra h'
    have : n = 1 := by omega
    rw [this,Nat.cast_one] at h₀
    linarith
  have hζ : δ < ζ := by
    have hsqrt : 0 < Real.sqrt n := by positivity
    have hx := (div_lt_iff₀ hsqrt).mpr hm
    unfold ζ
    linarith
  let b := (ζ/1000-2*σ)*n
  let C := Finset.range ⌊b⌋₊
  let x := δ*n/100000
  have hx : 0 < x := by unfold x;positivity
  have hscale : 2*x + σ/4*n + 1 ≤ b := by
    unfold x b
    linarith only [h₀,mul_le_mul_of_nonneg_right hsig (Nat.cast_nonneg (α:=ℝ) n),
      mul_le_mul_of_nonneg_right hζ.le (Nat.cast_nonneg (α:=ℝ) n)]
  have hc : 2*x + σ/4*n ≤ C.card := by
    unfold C
    rw [Finset.card_range]
    linarith only [hscale,Nat.lt_floor_add_one b]
  have hsel : ∀ S ⊆ A, S.Nonempty → ∃ e ∈ S,
      ((redges S e).card:ℝ) + σ/4*n ≤ C.card := by
    intro S hS hne
    have ha := r48sub h (hS.trans hA)
    have hd' : rlim V S x := r47lim ha hr (fun e he => hAr e (hS he)) (hri.trans hsig)
    have hs₁ : S ⊆ Z := hS.trans Finset.sdiff_subset
    have hs₂ : Disjoint S W := Finset.disjoint_left.mpr
      (fun _ he he' => Finset.disjoint_left.mp hdis (hs₁ he) he')
    have hvol' : r47R S ≤ x^2 := r47res
      (r48sub h (Finset.union_subset (hS.trans hA) hW)) hn₂
      (fun e he => hr.trans (hAr e (hS he))) hs₂ hv
    obtain ⟨e,he,he'⟩ := r47deg ha.2.1 hne hx hd' hvol'
    exact ⟨e,he,(add_le_add_left he' _).trans hc⟩
  obtain ⟨c,hg,hb',hc'⟩ :=
    r24greedy (C:=fun _ => C) (by positivity : (0:ℝ)<β/5*n) hmass hsel
  rw [show β/5*n = β*n/5 by ring] at hb'
  have hcol : A.image c ⊆ C := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
    exact hc' e he
  have hpos : 0 ≤ b := (by positivity : 0 ≤ 2*x + σ/4*n + 1).trans hscale
  refine ⟨c,⟨hg,(Nat.cast_le.mpr (Finset.card_le_card hcol)).trans ?_⟩,hb'⟩
  unfold C
  rw [Finset.card_range]
  exact Nat.floor_le hpos

theorem r50geom {H X Y L W Z : RH} {n m : ℕ} {β η σ : ℝ}
    (hl : rlevels n H X Y L W Z m β η σ) :
    X ⊆ H ∧ ∃ A : RH, Y ⊆ A ∧
      (∀ g ∈ L, g ∈ rhuge H n β ∨ (g ∈ A ∧ g ∉ Y)) ∧
      (∀ S ⊆ X, S.Nonempty → ∃ e ∈ S,
        ((redges S e).card:ℝ)+(redges A e).card ≤ η/3*n) := by
  let P := H \ rhuge H n β
  obtain ⟨o₁,o₂,W₁,a,b,z,_,_,ha,hX,_,_,_,_,hY,hL,_⟩ := hl
  let A := rpre P o₁ a
  rw [hX]
  refine ⟨Finset.sdiff_subset.trans Finset.sdiff_subset,A,by rw [hY]; exact Finset.sdiff_subset,?_,?_⟩
  · intro g hg
    rw [hL] at hg
    obtain ⟨hg,hy⟩ := Finset.mem_sdiff.mp hg
    exact (Finset.mem_union.mp hg).elim (fun h => Or.inr ⟨h,hy⟩) Or.inl
  · intro S hs he
    obtain ⟨e,he,hm⟩ := Finset.exists_max_image S o₁ he
    obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp (hs he)
    have hd : Disjoint S A :=
      Finset.disjoint_left.mpr (fun _ hg => (Finset.mem_sdiff.mp (hs hg)).2)
    have he' : o₁ a < o₁ e := lt_of_not_ge (fun h => hn (Finset.mem_filter.mpr ⟨hp,h⟩))
    have hu (g : RE) (hg : g ∈ S) : g ∈ P ∧ o₁ g ≤ o₁ e :=
      ⟨(Finset.mem_sdiff.mp (hs hg)).1,hm g hg⟩
    have hv (g : RE) (hg : g ∈ A) : g ∈ P ∧ o₁ g ≤ o₁ e :=
      ⟨(Finset.mem_filter.mp hg).1,le_trans (Finset.mem_filter.mp hg).2 he'.le⟩
    have hh : ((redges S e).card:ℝ)+(redges A e).card ≤ rforward P o₁ e := by
      exact_mod_cast r48fwd hd hu hv
    refine ⟨e,he,hh.trans ?_⟩
    simpa only [sub_sub_cancel] using ha.2.2.2.2.1 e hp he'

theorem r50pre {N r q : ℕ} {β γ σ δ η : ℝ}
    (ht : rtiers rTiny [[ri N],[ri r],[ri q,β],[γ],[σ],[δ],[η],[1]]) :
    0 < γ ∧ 0 < η ∧ σ ≤ η ∧ 2 ≤ q ∧ ri q ≤ (η/4)*(γ/2)/8 := by
  have hq := (ht.1 [ri q,β] (by simp) (ri q) (by simp)).1
  have hg := ht.1 [γ] (by simp) γ (by simp)
  have hs := ht.1 [σ] (by simp) σ (by simp)
  have hd := ht.1 [δ] (by simp) δ (by simp)
  have he := ht.1 [η] (by simp) η (by simp)
  have h₁ : 0 < q := Nat.pos_of_ne_zero (by intro h; simp [h,ri] at hq)
  have hx := ht.2
  simp [rTiny] at hx
  obtain ⟨_,_,⟨h₂,_⟩,h₃,h₄,h₅,_⟩ := hx
  have hv : σ ≤ η := by nlinarith [hd.1,hd.2,he.1,he.2]
  have hw : γ ≤ η := by nlinarith [hs.1,hs.2]
  refine ⟨hg.1,he.1,hv,?_,?_⟩
  · by_contra h
    have : q = 1 := by omega
    norm_num [this,ri] at h₂
    nlinarith [hg.1,hg.2]
  · nlinarith [mul_le_mul_of_nonneg_right hw hg.1.le]

theorem r50list {M : RV} {S R I : RH} {e : RE} {n : ℕ} {σ η : ℝ} {c p : RC}
    (hs : 100 ≤ σ*n) (hi : (I.card : ℝ) < σ*n/10) (hσ : σ ≤ η)
    (ht : M.card = ⌊η*n⌋₊)
    (he : ((redges S e).card : ℝ) + (redges R e).card ≤ η/3*n) :
    ((redges S e).card : ℝ) + η/4*n ≤
      ((M \ I.image c) \ (redges R e).image p).card := by
  let G := M \ I.image c
  let X := G \ (redges R e).image p
  have hg : M.card ≤ G.card + I.card :=
    Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_left Finset.card_image_le _)
  have hx : G.card ≤ X.card + (redges R e).card :=
    Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_left Finset.card_image_le _)
  have hf' : η*n < (M.card:ℝ)+1 := by rw [ht];exact Nat.lt_floor_add_one _
  have hg' : (M.card:ℝ) ≤ (G.card:ℝ) + I.card := by exact_mod_cast hg
  have hx' : (G.card:ℝ) ≤ (X.card:ℝ) + (redges R e).card := by exact_mod_cast hx
  change _ ≤ (X.card : ℝ)
  linarith [mul_le_mul_of_nonneg_right hσ (Nat.cast_nonneg (α:=ℝ) n)]

def allPalettesP : Prop :=
  ∃ f, rvalid f ∧ rcase f (fun n _ _ X Y L _ _ β γ _ δ η m =>
    (1-δ)*Real.sqrt n ≤ m →
    ∀ c C I M, r49hyp n L η c C I M →
    ∀ p, r49con Y L p c C I (β*n/5) →
    ∃ q, rproper X q M (γ*n/2) ∧ ravoid X L q c ∧ ravoid X Y q p)
theorem paletteExtensionP : allPalettesP := by
  refine ⟨rTiny,rTinyValid,?_⟩
  intro N n r u β γ σ δ η V H hh X Y L W Z m hl _ c C I M hp p _
  have ht := hp.2.2.2.2.2.2
  obtain ⟨ht',hn,h,hmin⟩ := hh
  obtain ⟨hn',hr,hb,hs,_,_,h₀,h₁,h₂⟩ := r48pre ht' hn
  obtain ⟨hg,he,hσ,hu,hv⟩ := r50pre ht'
  have hi := r48huge h hn' hr hb h₁ h₂
  obtain ⟨hX,A,hY,hL,hf⟩ := r50geom hl
  have hm := r24mass (r48sub h hX) hn' hu hv (fun e he => (hmin e (hX he)).le)
  let k := fun g : RE => if g ∈ Y then p g else c g
  let Q := fun e => (M \ (rhuge H n β).image c) \ (redges A e).image k
  have hsel : ∀ S ⊆ X, S.Nonempty → ∃ e ∈ S,
      ((redges S e).card:ℝ) + η/4*n ≤ (Q e).card := by
    intro S hS hne
    obtain ⟨e,he',hx⟩ := hf S hS hne
    exact ⟨e,he',r50list (c:=c) (p:=k) h₀ hi hσ ht hx⟩
  obtain ⟨q,hg,hb',hq⟩ := r24greedy (by positivity : (0:ℝ)<γ/2*n) hm hsel
  rw [show γ/2*n = γ*n/2 by ring] at hb'
  refine ⟨q,⟨hg,?_,hb'⟩,?_,?_⟩
  · intro i hi'
    obtain ⟨e,he',rfl⟩ := Finset.mem_image.mp hi'
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hq e he')).1).1
  · intro e he' g hg' heq
    obtain ⟨hgL,ht'⟩ := Finset.mem_filter.mp hg'
    obtain ⟨hh',hn'⟩ := Finset.mem_sdiff.mp (hq e he')
    rcases hL g hgL with hgi|⟨hga,hgy⟩
    · exact (Finset.mem_sdiff.mp hh').2 (Finset.mem_image.mpr ⟨g,hgi,heq.symm⟩)
    · exact hn' (Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr ⟨hga,ht'⟩,
        by simpa [k,hgy] using heq.symm⟩)
  · intro e he' g hg' heq
    obtain ⟨hgY,ht'⟩ := Finset.mem_filter.mp hg'
    exact (Finset.mem_sdiff.mp (hq e he')).2 (Finset.mem_image.mpr ⟨g,
      Finset.mem_filter.mpr ⟨hY hgY,ht'⟩,by simpa [k,hgY] using heq.symm⟩)

theorem r50version_all (mode : ℕ) : r50version mode := by
  obtain ⟨f,hf,h⟩ := paletteExtensionP
  refine ⟨f,hf,?_⟩
  intro N n r u β γ σ δ η V H hh X Y L W Z m hl hm c C I M hp _ p hp'
  exact h N n r u β γ σ δ η V H hh X Y L W Z m hl hm c C I M hp p hp'


def literalBefore50 : Prop := r50version 0
theorem oldProof50 : literalBefore50 := r50version_all 0

abbrev V8C := EFV → ℕ
def v8Star (H : EFH) (x : ℕ) := H.filter (x ∈ ·)
def v8Seen (H : EFH) (c : V8C) (x : ℕ) := (v8Star H x).image c
def v8Gap (H : EFH) (c : V8C) (k x : ℕ) := range k \ v8Seen H c x
def v8Inside (F : EFH) (W : EFV) := F.filter fun e => e ⊆ W
def v8Two (G : EFH) (c : V8C) (a b : ℕ) := G.filter fun e => c e = a ∨ c e = b

lemma v8Inj {G : EFH} {c : V8C} (vc : validH G c) (v : ℕ) :
    Set.InjOn c (↑(v8Star G v) : Set EFV) := by
  intro e he f hf eq
  obtain ⟨he,ve⟩ := mem_filter.mp he
  obtain ⟨hf,vf⟩ := mem_filter.mp hf
  by_contra h
  exact vc e he f hf h (fun sep => disjoint_left.mp sep ve vf) eq

lemma v8GapMem {G : EFH} {c : V8C} {k x a : ℕ} :
    a ∈ v8Gap G c k x ↔ a < k ∧ ∀ e ∈ G, x ∈ e → c e ≠ a := by
  simp only [v8Gap,v8Seen,v8Star,mem_sdiff,mem_range,mem_image,mem_filter]
  constructor
  · exact fun h => ⟨h.1,fun e he hx eq => h.2 ⟨e,⟨he,hx⟩,eq⟩⟩
  · rintro ⟨h,g⟩
    refine ⟨h,?_⟩
    rintro ⟨e,⟨he,hv⟩,eq⟩
    exact g e he hv eq

lemma v8GapCard {G : EFH} {c : V8C} {k : ℕ} (hc : palH G c k) (x : ℕ) :
    (v8Gap G c k x).card + degE G x = k := by
  have sub : v8Seen G c x ⊆ range k := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (hc.2 _ (mem_filter.mp he).1)
  have h := card_sdiff_add_card_eq_card sub
  rw [card_range] at h
  change (v8Gap G c k x).card + (v8Seen G c x).card = k at h
  unfold v8Seen at h
  rw [card_image_of_injOn (v8Inj hc.1 x)] at h
  exact h

lemma v8Cluster {V : EFV} {F : EFH} (hg : graphH V F) {x : ℕ} (hx : x ∈ V) :
    ∃ W ⊆ V, x ∈ W ∧ W.card ≤ (v8Inside F W).card + 1 ∧
      ∀ e ∈ F, ∀ v ∈ e, v ∈ W → e ⊆ W := by
  let P := V.powerset.filter fun W => x ∈ W ∧ W.card ≤ (v8Inside F W).card + 1
  have nonempty : P.Nonempty :=
    ⟨{x},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),by simp⟩⟩
  obtain ⟨W,hw,maximal⟩ := exists_max_image P Finset.card nonempty
  obtain ⟨hw,hx,le⟩ := mem_filter.mp hw
  have sub := mem_powerset.mp hw
  refine ⟨W,sub,hx,le,?_⟩
  intro e he v hv vw w ew
  by_contra out
  have eq : e = {v,w} := by
    have ss : ({v,w} : EFV) ⊆ e := insert_subset hv (singleton_subset_iff.mpr ew)
    exact (eq_of_subset_of_card_le ss (by
      rw [hg.2 e he]
      simp [show v ≠ w from fun h => out (h ▸ vw)])).symm
  have hnew : insert e (v8Inside F W) ⊆ v8Inside F (insert w W) := by
    apply insert_subset
    · apply mem_filter.mpr
      refine ⟨he,?_⟩
      rw [eq]
      exact insert_subset (mem_insert_of_mem vw) (singleton_subset_iff.mpr (mem_insert_self _ _))
    · intro d hd
      exact mem_filter.mpr ⟨(mem_filter.mp hd).1,(mem_filter.mp hd).2.trans (subset_insert _ _)⟩
  have hn : e ∉ v8Inside F W := fun h => out ((mem_filter.mp h).2 ew)
  have card := card_le_card hnew
  rw [card_insert_of_notMem hn] at card
  have good : insert w W ∈ P := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (hg.1 _ he ew) sub),
    mem_insert_of_mem hx,by rw [card_insert_of_notMem out];omega⟩
  have := maximal _ good
  rw [card_insert_of_notMem out] at this
  omega

lemma v8Double {F : EFH} {V : EFV} (hg : graphH V F) (W : EFV) :
    (v8Inside F W).card*2 ≤ ∑ v ∈ W, degE F v := by
  let D := v8Inside F W
  have hsum : ∑ v ∈ W, degE D v = D.card*2 := calc
    _ = ∑ v ∈ W, ∑ e ∈ D, if v ∈ e then 1 else 0 := by simp [degE]
    _ = ∑ e ∈ D, ∑ v ∈ W, if v ∈ e then 1 else 0 := sum_comm
    _ = ∑ _e ∈ D, 2 := by
      apply sum_congr rfl
      intro e he
      obtain ⟨he,hs⟩ := mem_filter.mp he
      have eq : W.filter (· ∈ e) = e := by ext v;exact mem_filter.trans (and_iff_right_of_imp fun h => hs h)
      rw [← card_filter,eq,hg.2 e he]
    _ = _ := by rw [sum_const,smul_eq_mul]
  change D.card*2 ≤ _
  rw [← hsum]
  apply sum_le_sum
  intro v _
  exact card_le_card (filter_subset_filter _ (filter_subset _ _))


lemma v8Thin {D : EFH} {c : V8C} {k a b : ℕ} (hc : palH D c k) (v : ℕ) :
    degE (v8Two D c a b) v ≤ 2 ∧
    (a ∈ v8Gap D c k v ∨ b ∈ v8Gap D c k v → degE (v8Two D c a b) v ≤ 1) := by
  let S := v8Star (v8Two D c a b) v
  have each (e : EFV) (he : e ∈ S) : (e ∈ D ∧ v ∈ e) ∧ (c e = a ∨ c e = b) := by
    obtain ⟨h,u⟩ := mem_filter.mp he
    exact ⟨⟨(mem_filter.mp h).1,u⟩,(mem_filter.mp h).2⟩
  have inj : Set.InjOn c (↑S : Set EFV) := by
    intro e he g hg eq
    exact v8Inj hc.1 v (mem_filter.mpr (each _ he).1) (mem_filter.mpr (each _ hg).1) eq
  have sub : S.image c ⊆ ({a,b} : EFV) := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    simpa using (each _ he).2
  change S.card ≤ 2 ∧ (_ → S.card ≤ 1)
  rw [←card_image_of_injOn inj]
  constructor
  · exact (card_le_card sub).trans (by by_cases e : a = b <;> simp [e])
  · intro h
    have miss (i) (hi : i ∈ v8Gap D c k v) : i ∉ S.image c := by
      intro u
      obtain ⟨e,he,rfl⟩ := mem_image.mp u
      exact (v8GapMem.mp hi).2 _ (each _ he).1.1 (each _ he).1.2 rfl
    apply card_le_one.mpr
    intro i hi j hj
    have p := sub hi
    have q := sub hj
    simp only [mem_insert,mem_singleton] at p q
    rcases h with h|h <;> have := miss _ h <;> grind

lemma v8BoundEnds {V W : EFV} {F : EFH} (hg : graphH V F)
    (hs : W.card ≤ (v8Inside F W).card + 1) (hh : ∀ v, degE F v ≤ 2) :
    (W.filter fun v => degE F v ≤ 1).card ≤ 2 := by
  let L := W.filter fun v => degE F v ≤ 1
  have hu : (∑ v ∈ W, degE F v) + L.card ≤ W.card*2 := calc
    _ = ∑ v ∈ W, (degE F v + (if degE F v ≤ 1 then 1 else 0)) := by
      rw [sum_add_distrib,←card_filter]
    _ ≤ ∑ _v ∈ W, 2 := by
      apply sum_le_sum
      intro v _
      have := hh v
      split <;> omega
    _ = _ := by rw [sum_const,smul_eq_mul]
  have := v8Double hg W
  change L.card ≤ 2
  omega

lemma v8Other {V W : EFV} {D : EFH} {c : V8C} {x y z a b k : ℕ}
    (hg : graphH V D) (hc : palH D c k)
    (hs : W.card ≤ (v8Inside (v8Two D c a b) W).card + 1)
    (hx : x ∈ W) (xa : a ∈ v8Gap D c k x)
    (yb : b ∈ v8Gap D c k y) (zb : b ∈ v8Gap D c k z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : y ∉ W ∨ z ∉ W := by
  let F := v8Two D c a b
  have sub : F ⊆ D := filter_subset _ _
  have full : graphH V F := ⟨fun e he => hg.1 _ (sub he), fun e he => hg.2 _ (sub he)⟩
  have h := v8BoundEnds full hs (fun v => (v8Thin hc v).1)
  by_contra! both
  have ss : ({x,y,z} : EFV) ⊆ W.filter fun v => degE F v ≤ 1 := by
    apply insert_subset
    · exact mem_filter.mpr ⟨hx,(v8Thin hc x).2 (Or.inl xa)⟩
    apply insert_subset
    · exact mem_filter.mpr ⟨both.1,(v8Thin hc y).2 (Or.inr yb)⟩
    · exact singleton_subset_iff.mpr (mem_filter.mpr ⟨both.2,(v8Thin hc z).2 (Or.inr zb)⟩)
  have w := (card_le_card ss).trans h
  simp [xy,xz,yz] at w


def v8Perm (W : EFV) (a b v : ℕ) : Equiv.Perm ℕ :=
  if v ∈ W then Equiv.refl ℕ else Equiv.swap a b
def v8Turn (W : EFV) (a b : ℕ) (c : V8C) (e : EFV) :=
  if (e ∩ W).Nonempty then c e else Equiv.swap a b (c e)
def v8Closed (F : EFH) (W : EFV) :=
  ∀ e ∈ F, ∀ v ∈ e, v ∈ W → e ⊆ W

lemma v8Turns {D : EFH} {W : EFV} {c : V8C} {a b v : ℕ} {e : EFV}
    (cl : v8Closed (v8Two D c a b) W) (he : e ∈ D) (hv : v ∈ e) :
    v8Turn W a b c e = v8Perm W a b v (c e) := by
  by_cases h : v ∈ W
  · have hn : (e ∩ W).Nonempty := ⟨v,mem_inter.mpr ⟨hv,h⟩⟩
    simp [v8Turn,v8Perm,h,hn]
  simp only [v8Turn,v8Perm,if_neg h]
  split
  · rename_i hh
    obtain ⟨z,hz⟩ := hh
    have ne : ¬(c e = a ∨ c e = b) :=
      fun p => h (cl e (mem_filter.mpr ⟨he,p⟩) z (mem_inter.mp hz).1 (mem_inter.mp hz).2 hv)
    exact (Equiv.swap_apply_of_ne_of_ne (not_or.mp ne).1 (not_or.mp ne).2).symm
  · rfl

lemma v8PermBound {k a b i : ℕ} (ha : a < k) (hb : b < k) (hi : i < k) :
    Equiv.swap a b i < k := by
  by_cases h : i = a
  · simpa [h]
  by_cases g : i = b
  · simpa [g]
  rwa [Equiv.swap_apply_of_ne_of_ne h g]

lemma v8TurnPal {D : EFH} {W : EFV} {c : V8C} {k a b : ℕ}
    (hc : palH D c k) (cl : v8Closed (v8Two D c a b) W)
    (ha : a < k) (hb : b < k) : palH D (v8Turn W a b c) k := by
  constructor
  · intro e he g hg ne int eq
    obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp int
    rw [v8Turns cl he hv,v8Turns cl hg hv'] at eq
    exact hc.1 e he g hg ne int ((v8Perm W a b v).injective eq)
  · intro e he
    unfold v8Turn
    split
    · exact hc.2 e he
    · exact v8PermBound ha hb (hc.2 e he)

lemma v8TurnGap {D J : EFH} {W : EFV} {c : V8C} {k a b i v : ℕ}
    (cl : v8Closed (v8Two D c a b) W) (sub : J ⊆ D) (ha : a < k) (hb : b < k)
    (hi : i ∈ v8Gap J c k v) :
    v8Perm W a b v i ∈ v8Gap J (v8Turn W a b c) k v := by
  obtain ⟨l,hm⟩ := v8GapMem.mp hi
  apply v8GapMem.mpr
  constructor
  · by_cases h : v ∈ W
    · simpa [v8Perm,h] using l
    · simpa [v8Perm,h] using v8PermBound ha hb l
  · intro e he hv eq
    rw [v8Turns cl (sub he) hv] at eq
    exact hm e he hv ((v8Perm W a b v).injective eq)

lemma v8TurnKeep {D J : EFH} {W : EFV} {c : V8C} {k a b v : ℕ}
    (cl : v8Closed (v8Two D c a b) W) (sub : J ⊆ D) (ha : a < k) (hb : b < k)
    (oa : a ∉ v8Gap J c k v) (na : a ∉ v8Gap J (v8Turn W a b c) k v) :
    v8Gap J c k v ⊆ v8Gap J (v8Turn W a b c) k v := by
  intro i hi
  have h := v8TurnGap cl sub ha hb hi
  by_cases hv : v ∈ W
  · simpa [v8Perm,hv] using h
  have n1 : i ≠ a := fun e => oa (e ▸ hi)
  have n2 : i ≠ b := by
    intro e
    subst i
    exact na (by simpa [v8Perm,hv] using h)
  simpa [v8Perm,hv,Equiv.swap_apply_of_ne_of_ne n1 n2] using h

abbrev V8End := EFV → ℕ
def v8List (J : EFH) (c : V8C) (k : ℕ) (w : V8End) (e : EFV) := v8Gap J c k (w e)
def v8Bad (J : EFH) (c : V8C) (k : ℕ) (w : V8End) (S : EFH) :=
  (S.biUnion (v8List J c k w)).card < S.card
def v8Spokes (E : EFH) (x : ℕ) (w : V8End) :=
  ∀ e ∈ E, e = {x,w e} ∧ x ≠ w e

lemma v8Hall {G E J : EFH} {c : V8C} {k x : ℕ} {w : V8End}
    (hs : v8Spokes E x w) (hn : ∀ e ∈ J, x ∉ e) (eq : G = J ∪ E)
    (hc : palH J c k) (bad : ¬colorH G k) : ∃ S ⊆ E, v8Bad J c k w S := by
  by_contra! pos
  let P := v8List J c k w
  have hall : ∀ I : Finset (↥E), I.card ≤ (I.biUnion (fun e => P e.val)).card := by
    intro I
    have si : I.image Subtype.val ⊆ E := by
      intro e he;obtain ⟨u,_,rfl⟩ := mem_image.mp he;exact u.property
    have le := le_of_not_gt (pos _ si)
    rw [card_image_of_injective _ Subtype.val_injective, image_biUnion] at le
    exact le
  obtain ⟨f,fi,fm⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (fun e : ↥E => P e.val)).mp hall
  let p : V8C := fun e => if he : e ∈ E then f ⟨e,he⟩ else c e
  have ret (e : EFV) (he : e ∈ J) : p e = c e := by
    apply dif_neg
    intro he'
    exact hn e he (by rw [(hs _ he').1]; simp)
  have ext (e : EFV) (he : e ∈ E) : p e = f ⟨e,he⟩ := dif_pos he
  have sep (e : EFV) (he : e ∈ J) (g : EFV) (hg : g ∈ E) (hit : ¬Disjoint e g) :
      p e ≠ p g := by
    rw [ret e he,ext g hg]
    obtain ⟨u,hu,h'⟩ := not_disjoint_iff.mp hit
    rw [(hs _ hg).1,mem_insert,mem_singleton] at h'
    have uw := h'.resolve_left (fun eq => hn e he (eq ▸ hu))
    exact (v8GapMem.mp (fm ⟨g,hg⟩)).2 e he (uw ▸ hu)
  apply bad
  rw [eq]
  refine ⟨p,?_,?_⟩
  · intro e he g hg ne hit
    rcases mem_union.mp he with a|a <;> rcases mem_union.mp hg with b|b
    · rw [ret e a, ret g b]
      exact hc.1 e a g b ne hit
    · exact sep e a g b hit
    · exact (sep g b e a (fun h => hit h.symm)).symm
    · rw [ext e a,ext g b]
      exact fun h => ne (congrArg Subtype.val (fi h))
  · intro e he
    rcases mem_union.mp he with a|a
    · rw [ret e a]; exact hc.2 e a
    · rw [ext e a];exact (v8GapMem.mp (fm ⟨e,a⟩)).1

lemma v8BadInfo {E D J S : EFH} {c : V8C} {k x : ℕ} {w : V8End} {o : EFV}
    (hc : palH D c k) (hs : v8Spokes E x w) (sub : J ⊆ D)
    (hide : ∀ e ∈ J, x ∉ e) (hd : E.erase o ⊆ D)
    (ss : S ⊆ E) (bad : v8Bad J c k w S) :
    o ∈ S ∧ S.biUnion (v8List J c k w) = (S.erase o).image c := by
  have iss (e : EFV) (h : e ∈ S.erase o) : e ∈ D ∧ e ∈ S ∧ x ∈ e := by
    obtain ⟨ne,he⟩ := mem_erase.mp h
    refine ⟨hd (mem_erase.mpr ⟨ne,ss he⟩),he,?_⟩
    rw [(hs e (ss he)).1];simp
  have i : Set.InjOn c (↑(S.erase o) : Set EFV) := by
    intro e he f hf eq
    exact v8Inj hc.1 x (mem_filter.mpr ⟨(iss _ he).1,(iss _ he).2.2⟩)
      (mem_filter.mpr ⟨(iss _ hf).1,(iss _ hf).2.2⟩) eq
  have inc : (S.erase o).image c ⊆ S.biUnion (v8List J c k w) := by
    intro a h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    obtain ⟨ed,es,xe⟩ := iss e he
    have m : w e ∈ e := by
      have t := (hs _ (ss es)).1
      exact Eq.mpr (congrArg (fun d : EFV => w e ∈ d) t) (by simp)
    apply mem_biUnion.mpr
    refine ⟨e,es,v8GapMem.mpr ⟨hc.2 _ ed,?_⟩⟩
    intro f hf b eq
    have fe := v8Inj hc.1 (w e) (mem_filter.mpr ⟨sub hf,b⟩) (mem_filter.mpr ⟨ed,m⟩) eq
    exact hide f hf (fe.symm ▸ xe)
  unfold v8Bad at bad
  have u := card_le_card inc
  rw [card_image_of_injOn i] at u
  have mem : o ∈ S := by
    by_contra hn
    rw [erase_eq_of_notMem hn] at u
    omega
  refine ⟨mem,(eq_of_subset_of_card_le inc ?_).symm⟩
  rw [card_image_of_injOn i,card_erase_of_mem mem]
  omega

lemma v8SubPal {E D : EFH} {k : ℕ} {c : V8C} (hc : palH D c k) (sub : E ⊆ D) : palH E c k :=
  ⟨fun e he g hg => hc.1 e (sub he) g (sub hg),fun e he => hc.2 e (sub he)⟩

lemma v8No {E S : EFH} {k x a : ℕ} {o : EFV} {w : V8End} {c : V8C}
    (hs : v8Spokes E x w) (ss : S ⊆ E)
    (hidden : ∀ e ∈ E.erase o, c e ≠ a)
    {J : EFH} (eq : S.biUnion (v8List J c k w) = (S.erase o).image c) :
    ∀ e ∈ S, a ∉ v8List J c k w e := by
  intro e he hi
  have v := mem_biUnion.mpr ⟨e,he,hi⟩
  rw [eq] at v
  obtain ⟨g,hg,rfl⟩ := mem_image.mp v
  obtain ⟨gn,gs⟩ := mem_erase.mp hg
  exact hidden g (mem_erase.mpr ⟨gn,ss gs⟩) rfl

lemma v8Stable {E D J S T : EFH} {k x a b : ℕ} {o : EFV} {w : V8End} {c : V8C}
    {W : EFV}
    (hc : palH D c k) (hs : v8Spokes E x w) (sub : J ⊆ D)
    (hide : ∀ e ∈ J, x ∉ e) (hd : E.erase o ⊆ D)
    (ss : S ⊆ E) (bad : v8Bad J c k w S)
    (minimal : ∀ Q ⊆ E, v8Bad J c k w Q → S.card ≤ Q.card)
    (xa : a ∈ v8Gap D c k x) (hb : b < k)
    (cl : v8Closed (v8Two D c a b) W) (hx : x ∈ W)
    (st : T ⊆ E) (bt : v8Bad J (v8Turn W a b c) k w T) :
    ∀ e ∈ S, a ∉ v8List J (v8Turn W a b c) k w e := by
  let p := v8Turn W a b c
  have ha := v8GapMem.mp xa
  have hp : palH D p k := v8TurnPal hc cl ha.1 hb
  have xt (e : EFV) (he : e ∈ E.erase o) : x ∈ e := by
    rw [(hs _ (mem_erase.mp he).2).1];simp
  have same (e : EFV) (he : e ∈ E.erase o) : p e = c e := by
    unfold p
    rw [v8Turns cl (hd he) (xt e he)]
    simp [v8Perm,hx]
  have hid (e : EFV) (he : e ∈ E.erase o) := ha.2 e (hd he) (xt _ he)
  have hid' (e : EFV) (he : e ∈ E.erase o) : p e ≠ a := by rw [same e he];exact hid e he
  obtain ⟨os,es⟩ := v8BadInfo hc hs sub hide hd ss bad
  obtain ⟨ot,et⟩ := v8BadInfo hp hs sub hide hd st bt
  have ns := v8No hs ss hid es
  have nt := v8No hs st hid' et
  have sur : (S ∩ T).biUnion (v8List J c k w) ⊆ ((S ∩ T).erase o).image c := by
    intro i hi
    obtain ⟨e,he,hi⟩ := mem_biUnion.mp hi
    obtain ⟨u,v⟩ := mem_inter.mp he
    have hi' : i ∈ v8List J p k w e := v8TurnKeep cl sub ha.1 hb (ns e u) (nt e v) hi
    have onS := mem_biUnion.mpr ⟨e,u,hi⟩
    have onT := mem_biUnion.mpr ⟨e,v,hi'⟩
    rw [es] at onS
    rw [et] at onT
    obtain ⟨d,h1,rfl⟩ := mem_image.mp onS
    obtain ⟨g,h2,eq⟩ := mem_image.mp onT
    obtain ⟨nd,sd⟩ := mem_erase.mp h1
    obtain ⟨ng,tg⟩ := mem_erase.mp h2
    have dE := mem_erase.mpr ⟨nd,ss sd⟩
    have gE := mem_erase.mpr ⟨ng,st tg⟩
    rw [same g gE] at eq
    have gd := v8Inj hc.1 x (mem_filter.mpr ⟨hd gE,xt g gE⟩)
      (mem_filter.mpr ⟨hd dE,xt d dE⟩) eq
    exact mem_image.mpr ⟨d,mem_erase.mpr ⟨nd,mem_inter.mpr ⟨sd,gd ▸ tg⟩⟩,rfl⟩
  have less : v8Bad J c k w (S ∩ T) :=
    ((card_le_card sur).trans card_image_le).trans_lt (card_erase_lt_of_mem (mem_inter.mpr ⟨os,ot⟩))
  have eq : S ∩ T = S :=
    eq_of_subset_of_card_le inter_subset_left (minimal _ (inter_subset_left.trans ss) less)
  intro e he
  exact nt e (mem_inter.mp (show e ∈ S ∩ T by rwa [eq])).2

lemma v8Wmem {E : EFH} {x : ℕ} {w : V8End} (hs : v8Spokes E x w) {e : EFV} (he : e ∈ E) :
    w e ∈ e :=
  Eq.mpr (congrArg (fun d : EFV => w e ∈ d) (hs _ he).1) (by simp)

lemma v8Winj {E : EFH} {x : ℕ} {w : V8End} (hs : v8Spokes E x w) :
    Set.InjOn w (↑E : Set EFV) := by
  intro e he g hg eq
  exact (hs e he).1.trans (by rw [eq]; exact (hs g hg).1.symm)

lemma v8DegreeDown {H : EFH} {o : EFV} {v : ℕ} (ho : o ∈ H) (hv : v ∈ o) :
    degE (H.erase o) v + 1 = degE H v := by
  have eq : v8Star (H.erase o) v = (v8Star H v).erase o := by
    ext g
    simp only [v8Star,mem_filter,mem_erase]
    tauto
  change (v8Star (H.erase o) v).card + 1 = (v8Star H v).card
  rw [eq]
  exact card_erase_add_one (show o ∈ v8Star H v from mem_filter.mpr ⟨ho,hv⟩)

lemma v8Spare {H : EFH} {k x : ℕ} {o : EFV} {c : V8C}
    (ho : o ∈ H) (hx : x ∈ o) (deg : degE H x ≤ k) (hc : palH (H.erase o) c k) :
    (v8Gap (H.erase o) c k x).Nonempty := by
  apply card_pos.mp
  have a := v8GapCard hc x
  have b := v8DegreeDown ho hx
  omega

lemma v8Supplies {H E S : EFH} {k x : ℕ} {o : EFV} {c : V8C} {w : V8End}
    (he : E ⊆ H) (ss : S ⊆ E) (ho : o ∈ S)
    (hs : v8Spokes E x w) (hc : palH (H.erase o) c k)
    (deg : ∀ e ∈ E, degE H (w e) ≤ k)
    (few : (E.filter fun e => degE H (w e) = k).card ≤ 1) :
    S.card ≤ ∑ e ∈ S, (v8Gap (H.erase o) c k (w e)).card := by
  have point (e : EFV) (a : e ∈ S) :
      1 + (if e = o then 1 else 0) ≤ (v8Gap (H.erase o) c k (w e)).card +
        (if degE H (w e) = k then 1 else 0) := by
    have l := deg e (ss a)
    have j := v8GapCard hc (w e)
    by_cases eo : e = o
    · subst e
      have := v8DegreeDown (he (ss a)) (v8Wmem hs (ss a))
      split_ifs <;> omega
    · have b : degE (H.erase o) (w e) ≤ degE H (w e) :=
        card_le_card (filter_subset_filter _ (erase_subset _ _))
      split_ifs <;> omega
  have total := sum_le_sum point
  have red : (S.filter fun e => e = o) = {o} := by ext e; simp only [mem_filter,mem_singleton];exact and_iff_right_of_imp (fun h => h.symm ▸ ho)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,
      ← card_filter,← card_filter,red,card_singleton] at total
  have small : (S.filter fun e => degE H (w e) = k).card ≤ 1 :=
    (card_le_card (filter_subset_filter _ ss)).trans few
  omega

lemma v8Overlap {D J S : EFH} {c : V8C} {w : V8End} {k : ℕ}
    (hj : J ⊆ D) (bad : v8Bad J c k w S)
    (sup : S.card ≤ ∑ e ∈ S, (v8Gap D c k (w e)).card) :
    ∃ e ∈ S, ∃ g ∈ S, e ≠ g ∧ ∃ b, b ∈ v8Gap D c k (w e) ∧ b ∈ v8Gap D c k (w g) := by
  let F := v8List D c k w
  have sub : S.biUnion F ⊆ S.biUnion (v8List J c k w) := by
    intro i hi
    obtain ⟨e,he,h⟩ := mem_biUnion.mp hi
    obtain ⟨l,m⟩ := v8GapMem.mp h
    exact mem_biUnion.mpr ⟨e,he,v8GapMem.mpr ⟨l,fun g hg => m g (hj hg)⟩⟩
  by_contra no
  have sep : Set.PairwiseDisjoint (↑S : Set EFV) F := by
    intro e he g hg ne
    exact disjoint_left.mpr fun b u v => no ⟨e,he,g,hg,ne,b,u,v⟩
  have h := (card_le_card sub).trans_lt bad
  rw [card_biUnion sep] at h
  exact (not_lt_of_ge sup) h


lemma v8ChooseEnd {V : EFV} {G : EFH} (h : graphH V G) (x : ℕ) :
    ∃ w : V8End, v8Spokes (v8Star G x) x w := by
  have other (e : EFV) (he : e ∈ v8Star G x) : ∃ y, e = {x,y} ∧ x ≠ y := by
    obtain ⟨he,hx⟩ := mem_filter.mp he
    obtain ⟨u,v,ne,eq⟩ := card_eq_two.mp (h.2 _ he)
    rw [eq,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact ⟨v,eq,ne⟩
    · exact ⟨u,eq.trans (pair_comm _ _),ne.symm⟩
  choose! w hw using other
  exact ⟨w,hw⟩

lemma v8Few {V : EFV} {G : EFH} {x k : ℕ} {w : V8End}
    (h : graphH V G) (hx : x ∈ V)
    (deg : boundD V G k) (top : ∀ y ∈ V, degE G y ≤ degE G x)
    (two : (V.filter fun v => degE G v = k).card ≤ 2)
    (hs : v8Spokes (v8Star G x) x w) :
    ((v8Star G x).filter fun e => degE G (w e) = k).card ≤ 1 := by
  let E := v8Star G x
  have mem (e : EFV) (he : e ∈ E) : w e ∈ V := h.1 _ (mem_filter.mp he).1 (v8Wmem hs he)
  apply Finset.card_le_one.mpr
  intro e he g hg
  obtain ⟨he,ke⟩ := mem_filter.mp he
  obtain ⟨hg,kg⟩ := mem_filter.mp hg
  have kx : degE G x = k := le_antisymm (deg x hx) (ke ▸ top _ (mem e he))
  by_contra ne
  have ww : w e ≠ w g := fun t => ne (v8Winj hs he hg t)
  have sub : ({x,w e,w g} : EFV) ⊆ V.filter fun v => degE G v = k :=
    insert_subset (mem_filter.mpr ⟨hx,kx⟩) (insert_subset (mem_filter.mpr ⟨mem e he,ke⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem g hg,kg⟩)))
  have hh := (card_le_card sub).trans two
  simp [(hs _ he).2,(hs _ hg).2,ww] at hh

lemma v8Extend {V : EFV} {G : EFH} {x k : ℕ} {o : EFV}
    (h : graphH V G) (hx : x ∈ V) (ho : o ∈ v8Star G x)
    (deg : boundD V G k) (top : ∀ y ∈ V, degE G y ≤ degE G x)
    (two : (V.filter fun v => degE G v = k).card ≤ 2)
    (prev : colorH (G.erase o) k) : colorH G k := by
  let E := v8Star G x
  let J := G \ E
  let D := G.erase o
  obtain ⟨w,hs⟩ := v8ChooseEnd h x
  obtain ⟨c,hc⟩ := prev
  have eg : E ⊆ G := filter_subset _ _
  have en (e : EFV) (he : e ∈ E) : x ∈ e := (mem_filter.mp he).2
  have sub : J ⊆ D := by
    intro e he
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    exact mem_erase.mpr ⟨fun eq => hn (eq.symm ▸ ho),he⟩
  have hd : E.erase o ⊆ D := erase_subset_erase _ eg
  have hide (e : EFV) (he : e ∈ J) : x ∉ e := fun v =>
    (mem_sdiff.mp he).2 (mem_filter.mpr ⟨(mem_sdiff.mp he).1,v⟩)
  have eq : G = J ∪ E := (sdiff_union_of_subset eg).symm
  by_contra bad
  obtain ⟨a,xa⟩ := v8Spare (eg ho) (en o ho) (deg x hx) hc
  have ha := (v8GapMem.mp xa).1
  let Z := E.powerset.filter fun S => v8Bad J c k w S
  have zne : Z.Nonempty := by
    obtain ⟨Q,sq,bq⟩ := v8Hall hs hide eq (v8SubPal hc sub) bad
    exact ⟨Q,mem_filter.mpr ⟨mem_powerset.mpr sq,bq⟩⟩
  obtain ⟨S,sz,minimal⟩ := exists_min_image Z Finset.card zne
  obtain ⟨m,bs⟩ := mem_filter.mp sz
  have ss := mem_powerset.mp m
  have os := (v8BadInfo hc hs sub hide hd ss bs).1
  have dc (e : EFV) (he : e ∈ E) := deg (w e) (h.1 _ (eg he) (v8Wmem hs he))
  have sp := v8Supplies eg ss os hs hc dc (v8Few h hx deg top two hs)
  obtain ⟨e,he,g,hg,ne,b,be,bg⟩ := v8Overlap sub bs sp
  have hb := (v8GapMem.mp be).1
  have ds : D ⊆ G := erase_subset _ _
  have dh : graphH V D := ⟨fun e he => h.1 e (ds he),fun e he => h.2 e (ds he)⟩
  have fs : v8Two D c a b ⊆ D := filter_subset _ _
  have fh : graphH V (v8Two D c a b) :=
    ⟨fun u hu => dh.1 _ (fs hu),fun u hu => dh.2 _ (fs hu)⟩
  obtain ⟨W,_,xw,wsmall,cl⟩ := v8Cluster fh hx
  have alt := v8Other dh hc wsmall xw xa be bg (hs _ (ss he)).2 (hs _ (ss hg)).2
    (fun t => ne (v8Winj hs (ss he) (ss hg) t))
  have hp := v8TurnPal hc cl ha hb
  obtain ⟨T,st,bt⟩ := v8Hall hs hide eq (v8SubPal hp sub) bad
  have no := v8Stable hc hs sub hide hd ss bs (fun Q hq bq =>
    minimal Q (mem_filter.mpr ⟨mem_powerset.mpr hq,bq⟩)) xa hb cl xw st bt
  have impossible (u : EFV) (hu : u ∈ S) (miss : b ∈ v8Gap D c k (w u)) (out : w u ∉ W) : False := by
    have bJ : b ∈ v8Gap J c k (w u) :=
      v8GapMem.mpr ⟨hb,fun t ht => (v8GapMem.mp miss).2 t (sub ht)⟩
    have t := v8TurnGap cl sub ha hb bJ
    exact no u hu (by simpa [v8List,v8Perm,out] using t)
  exact alt.elim (impossible e he be) (impossible g hg bg)


theorem v8EdgeBound (V : EFV) (G : EFH) (k : ℕ)
    (h : graphH V G) (deg : boundD V G k)
    (few : (V.filter fun v => degE G v = k).card ≤ 2) : colorH G k := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases ne : G.Nonempty
    · obtain ⟨j,hj⟩ := ne
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < j.card by rw [h.2 j hj];decide)
      have vv := h.1 j hj hv
      obtain ⟨x,hx,top⟩ := exists_max_image V (degE G) ⟨v,vv⟩
      have dp : 0 < degE G v := card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,hv⟩⟩
      obtain ⟨o,ho⟩ := card_pos.mp (show 0 < (v8Star G x).card from dp.trans_le (top v vv))
      have sub : G.erase o ⊆ G := erase_subset _ _
      have hg : graphH V (G.erase o) :=
        ⟨fun e he => h.1 _ (sub he),fun e he => h.2 _ (sub he)⟩
      have less (u : ℕ) : degE (G.erase o) u ≤ degE G u :=
        card_le_card (filter_subset_filter _ sub)
      have d : boundD V (G.erase o) k := fun u hu => (less u).trans (deg u hu)
      have inc : (V.filter fun u => degE (G.erase o) u = k) ⊆ V.filter fun u => degE G u = k := by
        intro u hu
        obtain ⟨hu,eq⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨hu,le_antisymm (deg u hu) (eq ▸ less u)⟩
      have prev := ih _ (erase_ssubset (mem_filter.mp ho).1) hg d ((card_le_card inc).trans few)
      exact v8Extend h hx ho deg top few prev
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨fun _ => 0,by simp [palH,validH]⟩

theorem prove_claim_8 : claim_8 := by
  intro V G k h d
  refine ⟨v8EdgeBound V G (k+1) h (fun v hv => (d v hv).trans (by omega)) ?_,
    v8EdgeBound V G k h d⟩
  have emp : (V.filter fun v => degE G v = k+1) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨hv,eq⟩ := mem_filter.mp hv
    have := d v hv
    omega
  simp [emp]


lemma eflIncreasing4 {f g : ℝ → ℝ} (hd : ∀ u, HasDerivAt f (g u) u)
    (hn : ∀ u, 0 ≤ u → 0 ≤ g u) {x : ℝ} (hx : 0 ≤ x) : f 0 ≤ f x := by
  have h : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).hasDerivWithinAt) (fun u hu => hn u (interior_subset hu))
  exact h Set.self_mem_Ici hx hx

lemma eflUpper4 {x : ℝ} (hx : 0 ≤ x) :
    (1-x/3)*Real.exp x ≤ 1+2*x/3+x^2/6 := by
  let f := fun u : ℝ => (1+2*u/3+u^2/6)*Real.exp (-u) - (1-u/3)
  let g := fun u : ℝ => 1/3 - (1+u+u^2/2)*Real.exp (-u)/3
  have hd : ∀ u, HasDerivAt f (g u) u := by
    intro u
    have idu := hasDerivAt_id' u
    have h1 := ((hasDerivAt_const u (1:ℝ)).add ((idu.const_mul 2).div_const 3)).add
      ((idu.pow 2).div_const 6)
    have h2 := (hasDerivAt_const u (1:ℝ)).sub (idu.div_const 3)
    convert (h1.mul (idu.neg.exp)).sub h2 using 1
    dsimp [g]
    ring
  have hn : ∀ u, 0 ≤ u → 0 ≤ g u := by
    intro u hu
    have h := Real.sum_le_exp_of_nonneg hu 3
    norm_num [sum_range_succ,Nat.factorial] at h
    have a : 1+u+u^2/2 ≤ Real.exp u := by linarith
    have k := mul_le_mul_of_nonneg_right a (Real.exp_pos (-u)).le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at k
    unfold g
    linarith
  have h := eflIncreasing4 hd hn hx
  simp only [f,neg_zero,Real.exp_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_div,mul_zero,add_zero,mul_one,sub_zero,sub_self] at h
  have j := mul_le_mul_of_nonneg_right (sub_nonneg.mp h) (Real.exp_pos x).le
  rwa [mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one] at j

lemma eflLower4 {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1-x+x^2/2 := by
  let f := fun u : ℝ => 1-u+u^2/2-Real.exp (-u)
  let g := fun u : ℝ => u-1+Real.exp (-u)
  have hd : ∀ u, HasDerivAt f (g u) u := by
    intro u
    have idu := hasDerivAt_id' u
    convert (((hasDerivAt_const u (1:ℝ)).sub idu).add ((idu.pow 2).div_const 2)).sub
      (idu.neg.exp) using 1
    dsimp [g]
    ring
  have hn : ∀ u, 0 ≤ u → 0 ≤ g u := by
    intro u _
    unfold g
    linarith [Real.add_one_le_exp (-u)]
  have h := eflIncreasing4 hd hn hx
  unfold f at h
  norm_num at h
  linarith

lemma eflAtom4 {b x p : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) (hb : x ≤ b) (hb' : b < 3)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    p * Real.exp (s*x) + (1-p) ≤ Real.exp (s*x*p + b*x*p/(2*(1-b/3))) := by
  have pos : 0 < 2*(1-b/3) := by linarith
  have e : Real.exp (s*x) ≤ 1 + s*x + b*x/(2*(1-b/3)) := by
    rw [← sub_le_iff_le_add',le_div_iff₀ pos]
    rcases hs with rfl|rfl
    · rw [one_mul]
      have k := mul_le_mul_of_nonneg_left hb (Real.exp_pos x).le
      linarith [eflUpper4 hx,mul_le_mul_of_nonneg_right hb hx,
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (sub_nonneg.mpr hb)]
    · rw [neg_one_mul]
      have aux : Real.exp (-x)-(1 + -x) ≤ x^2/2 := by linarith [eflLower4 hx]
      apply le_trans (mul_le_mul_of_nonneg_right aux pos.le)
      have b0 : 0 ≤ b := hx.trans hb
      linarith [mul_le_mul_of_nonneg_right hb hx,mul_nonneg (sq_nonneg x) b0]
  apply le_trans _ (Real.add_one_le_exp _)
  exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left e hp) (1-p)) (le_of_eq (by ring))


noncomputable def eflWt4 {m : ℕ} (p : Fin m → ℝ) (S : Finset (Fin m)) :=
  ∏ i, if i ∈ S then p i else 1-p i

lemma eflSum4 {m : ℕ} (p c : Fin m → ℝ) (s : ℝ) :
    (∑ S ∈ (univ : Finset (Fin m)).powerset, eflWt4 p S * Real.exp (s * ∑ i ∈ S, c i)) =
      ∏ i, (p i * Real.exp (s * c i) + (1-p i)) := by
  rw [Finset.prod_add (fun i => p i * Real.exp (s * c i)) (fun i => 1-p i)]
  apply sum_congr rfl
  intro S _
  let g := fun i => if i ∈ S then p i else 1-p i
  have a : ∏ i ∈ S, g i = ∏ i ∈ S, p i :=
    prod_congr rfl fun i hi => by simp [g,hi]
  have b : ∏ i ∈ univ \ S, g i = ∏ i ∈ univ \ S, (1-p i) :=
    prod_congr rfl fun i hi => by simp [g,(mem_sdiff.mp hi).2]
  have e : eflWt4 p S = (∏ i ∈ univ \ S, g i) * ∏ i ∈ S, g i :=
    (Finset.prod_sdiff (subset_univ S) (f:=g)).symm
  rw [e,a,b,Finset.mul_sum,Real.exp_sum,Finset.prod_mul_distrib]
  ring

lemma eflTail4 {m : ℕ} (c p : Fin m → ℝ) {C t : ℝ}
    (h : ∀ i, 0 < c i ∧ c i ≤ C ∧ 0 ≤ p i ∧ p i ≤ 1)
    (hC : 0 < C) (ht : 0 < t)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let μ := ∑ i, c i * p i
    let Ω := (univ : Finset (Fin m)).powerset
    (∑ S ∈ Ω.filter (fun S => t ≤ s*((∑ i ∈ S, c i)-μ)), eflWt4 p S) ≤
      Real.exp (-t^2/(2*C*(μ+t/3))) := by
  intro μ Ω
  have mu : 0 ≤ μ := sum_nonneg fun i _ => mul_nonneg (h i).1.le (h i).2.2.1
  by_cases mz : μ = 0
  · have zp (i : Fin m) : p i = 0 := by
      have ub : c i*p i ≤ μ := single_le_sum (f:=fun j => c j * p j)
        (fun j _ => mul_nonneg (h j).1.le (h j).2.2.1) (mem_univ i)
      exact (mul_eq_zero.mp (le_antisymm (ub.trans mz.le)
        (mul_nonneg (h i).1.le (h i).2.2.1))).resolve_left (h i).1.ne'
    apply le_trans _ (Real.exp_pos _).le
    apply sum_nonpos
    intro S hS
    have hn : S.Nonempty := by
      by_contra he
      have hy := (mem_filter.mp hS).2
      rw [not_nonempty_iff_eq_empty.mp he,sum_empty,mz,sub_zero,mul_zero] at hy
      exact (not_le_of_gt ht) hy
    obtain ⟨i,hi⟩ := hn
    have zero : eflWt4 p S = 0 :=
      prod_eq_zero (mem_univ i) (by simp [hi,zp i])
    exact zero.le
  have hp := lt_of_le_of_ne mu (Ne.symm mz)
  let tau4 := t/(C*(μ+t/3))
  let b := tau4*C
  have lp : 0 < tau4 := by unfold tau4; positivity
  have bp : b < 3 := by
    unfold b tau4
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hC hp]
  let y := fun i => s*(tau4*c i)*p i + b*(tau4*c i)*p i/(2*(1-b/3))
  have inequality : (∑ S ∈ Ω, eflWt4 p S * Real.exp ((s*tau4) * ∑ i ∈ S, c i)) ≤
      Real.exp (∑ i, y i) := by
    unfold Ω
    rw [eflSum4,Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro i _
      exact add_nonneg (mul_nonneg (h i).2.2.1 (Real.exp_pos _).le) (sub_nonneg.mpr (h i).2.2.2)
    · intro i _
      rw [mul_assoc s tau4]
      exact eflAtom4 (h i).2.2.1 (mul_nonneg lp.le (h i).1.le)
        (mul_le_mul_of_nonneg_left (h i).2.1 lp.le) bp s hs
  have evalY : (∑ i, y i) = s*tau4*μ + b*tau4*μ/(2*(1-b/3)) := by
    unfold y μ
    simp only [div_eq_mul_inv,sum_add_distrib,← sum_mul,Finset.mul_sum]
    congr 1
    · exact sum_congr rfl (fun i _ => by ring)
    · congr 1;exact sum_congr rfl (fun i _ => by ring)
  have algebra : b*tau4*μ/(2*(1-b/3)) = tau4*t/2 := by
    have nn : 0 < 2*(1-b/3) := by linarith
    rw [div_eq_iff nn.ne']
    have eq : tau4*(C*(μ+t/3)) = t := div_mul_cancel₀ t (by positivity)
    unfold b
    linear_combination tau4 * eq
  have exactY : ∑ i, y i = -t^2/(2*C*(μ+t/3)) + (s*tau4*μ+tau4*t) := by
    rw [evalY,algebra]
    unfold tau4
    field_simp
    ring
  rw [exactY,Real.exp_add] at inequality
  apply le_of_mul_le_mul_right _ (Real.exp_pos (s*tau4*μ+tau4*t))
  rw [Finset.sum_mul,Finset.sum_filter]
  apply le_trans _ inequality
  apply sum_le_sum
  intro S _
  have pos : 0 ≤ eflWt4 p S := Finset.prod_nonneg (fun i _ => by
    split
    · exact (h i).2.2.1
    · exact sub_nonneg.mpr (h i).2.2.2)
  split
  · rename_i hq
    apply mul_le_mul_of_nonneg_left _ pos
    rw [Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hq lp.le]
  · exact mul_nonneg pos (Real.exp_pos _).le


theorem prove_claim_4 : claim_4 := by
  intro m c p C t h hm ht μ Ω
  obtain ⟨i,hi⟩ := hm
  have hC : 0 < C := hi ▸ (h i).1
  have up := eflTail4 c p h hC ht 1 (Or.inl rfl)
  have dn := eflTail4 c p h hC ht (-1) (Or.inr rfl)
  let L := fun S : Finset (Fin m) => (∑ i ∈ S, c i) - μ
  let W := Real.exp (-t^2/(2*C*(μ+t/3)))
  change (∑ S ∈ Ω.filter (fun S => t ≤ |L S|), eflWt4 p S) ≤ 2*W
  rw [two_mul]
  apply le_trans _ (add_le_add up dn)
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro S _
  have hp : 0 ≤ eflWt4 p S := Finset.prod_nonneg (fun j _ => by
    split
    · exact (h j).2.2.1
    · exact sub_nonneg.mpr (h j).2.2.2)
  change (if t ≤ |L S| then eflWt4 p S else 0) ≤
    (if t ≤ 1 * L S then eflWt4 p S else 0) + (if t ≤ -1 * L S then eflWt4 p S else 0)
  rw [one_mul,neg_one_mul]
  by_cases neg : L S < 0
  · simp only [abs_of_neg neg]
    split_ifs <;> linarith
  · simp only [abs_of_nonneg (le_of_not_gt neg)]
    split_ifs <;> linarith





lemma eflCosh31 {t : ℝ} (ht : |t| ≤ 1) :
    Real.exp t + Real.exp (-t) ≤ 2*Real.exp (t^2) := by
  have h (x : ℝ) (ha : 0 ≤ x) (hb : x ≤ 1) :
      Real.exp x + Real.exp (-x) ≤ 2 * Real.exp (x^2) := by
    have hu : Real.exp x ≤ 1+x+x^2 := by
      apply le_of_mul_le_mul_left _ (show 0 < 1-x/3 by linarith)
      apply (eflUpper4 ha).trans
      nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hb)]
    linarith [eflLower4 ha,Real.add_one_le_exp (x^2),sq_nonneg x]
  rcases le_total 0 t with hn|hn
  · exact h t hn (abs_le.mp ht).2
  · simpa only [neg_neg,neg_sq,add_comm] using h (-t) (neg_nonneg.mpr hn) (by linarith [(abs_le.mp ht).1])

def eflDev31 (X S : RV) : ℝ := 2*((S ∩ X).card : ℝ) - X.card

lemma eflMoment31 {V X : RV} (h : X ⊆ V) {t : ℝ} (ht : |t| ≤ 1) :
    (∑ S ∈ V.powerset, Real.exp (t * eflDev31 X S)) ≤
    (V.powerset.card : ℝ) * Real.exp (t^2*V.card) := by
  let f := fun i : ℕ => if i ∈ X then t else 0
  have total : ∀ S : RV, (∑ i ∈ S, f i) = t * (S ∩ X).card := by
    intro S
    unfold f
    rw [←sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_comm]
  have K : (∑ S ∈ V.powerset, Real.exp (t * eflDev31 X S)) =
      ∏ i ∈ V, (Real.exp (f i) + Real.exp (-f i)) := by
    rw [Finset.prod_add (fun i => Real.exp (f i)) (fun i => Real.exp (-f i))]
    apply sum_congr rfl
    intro S hs
    rw [←Real.exp_sum,←Real.exp_sum,←Real.exp_add,sum_neg_distrib]
    have a := Finset.sum_sdiff (mem_powerset.mp hs) (f:=f)
    rw [total V,inter_eq_right.mpr h,total S] at a
    rw [total S]
    unfold eflDev31
    congr 1
    linarith
  rw [K]
  have y : (V.powerset.card : ℝ)*Real.exp (t^2 * V.card) =
      ∏ _i ∈ V, (2*Real.exp (t^2)) := by
    rw [card_powerset,prod_const,mul_pow,← Real.exp_nat_mul,mul_comm (t^2)]
    norm_cast
  rw [y]
  apply Finset.prod_le_prod₀
  · exact fun i _ => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  · intro i _
    by_cases hi : i ∈ X
    · simpa [f,hi] using eflCosh31 ht
    · simp only [f,if_neg hi,neg_zero,Real.exp_zero]
      linarith [Real.add_one_le_exp (t^2),sq_nonneg t]



lemma eflBalance31 {V : RV} (F : RF) {t : ℝ}
    (hs : ∀ X ∈ F, X ⊆ V) (ht : 0 < t) (hl : t ≤ 1)
    (hh : 2 * (F.card : ℝ) < Real.exp (t^2*V.card)) :
    ∃ S ⊆ V, ∀ X ∈ F, |eflDev31 X S| ≤ 2*t*V.card := by
  let a := Real.exp (t^2*V.card)
  let w := fun X S => Real.exp (t * eflDev31 X S) + Real.exp (-t * eflDev31 X S)
  have wp : ∀ X S, 0 ≤ w X S := fun _ _ => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have h : |t| ≤ 1 := by rw [abs_of_pos ht];exact hl
  by_contra! hn
  have lo : ∀ S ∈ V.powerset, a*a ≤ ∑ X ∈ F, w X S := by
    intro S hS
    obtain ⟨X,hX,hb⟩ := hn S (mem_powerset.mp hS)
    apply le_trans _ (single_le_sum (f:=fun Y => w Y S) (fun Y _ => wp Y S) hX)
    have q := mul_lt_mul_of_pos_left hb ht
    unfold a w
    rw [←Real.exp_add]
    rcases le_total 0 (eflDev31 X S) with hx|hx
    · rw [abs_of_nonneg hx] at q
      exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
    · rw [abs_of_nonpos hx] at q
      exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith))
  have up : ∀ X ∈ F, (∑ S ∈ V.powerset, w X S) ≤ 2*((V.powerset.card : ℝ)*a) := by
    intro X hx
    unfold w
    rw [sum_add_distrib,two_mul]
    have k := eflMoment31 (hs X hx) (t:=-t) (by rwa [abs_neg])
    rw [neg_sq] at k
    exact add_le_add (eflMoment31 (hs X hx) h) k
  have z := sum_le_sum lo
  rw [sum_comm (s:=V.powerset) (t:=F)] at z
  have b := z.trans (sum_le_sum up)
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at b
  have v : 0 < (V.powerset.card : ℝ) := by rw [card_powerset]; positivity
  have a0 : 0 < a := Real.exp_pos _
  exact (not_lt_of_ge b) (by
    change 2*(F.card:ℝ) < a at hh
    linarith [mul_lt_mul_of_pos_right hh (mul_pos v a0)])

lemma eflParam31 {V : RV} {ξ ρ : ℝ}
    (h : rtiers rTiny [[ri V.card],[ξ],[ρ]]) :
    0 < ρ ∧ ρ ≤ 1 ∧ 0 < ξ ∧ ξ ≤ ρ/100 ∧
    2*((V.card:ℝ)+1) < Real.exp ((ρ/64)^2*V.card) := by
  have n := h.1 [ri V.card] (by simp) (ri V.card) (by simp)
  have x := h.1 [ξ] (by simp) ξ (by simp)
  have p := h.1 [ρ] (by simp) ρ (by simp)
  have u := h.2
  simp [rTiny,ri] at u
  have nn : 0 < V.card := Nat.pos_of_ne_zero (by intro h;simp [h,ri] at n)
  have np : 0 < (V.card:ℝ) := by exact_mod_cast nn
  have n1 : (1:ℝ) ≤ V.card := by exact_mod_cast nn
  have x1 : 100000000 ≤ ξ^2*V.card := by
    have a := u.1
    field_simp at a
    linarith
  have x2 : ξ ≤ ρ^2/100000000 := u.2
  refine ⟨p.1,p.2,x.1,by nlinarith [p.1,p.2],?_⟩
  let y := (ρ/64)^2*V.card/2
  have lo : 100*ξ*V.card ≤ y := by
    unfold y
    nlinarith [mul_le_mul_of_nonneg_right x2 np.le,mul_nonneg x.1.le np.le]
  have k : 2*((V.card:ℝ)+1) < (100*ξ*V.card)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right x1 np.le]
  have pos : 0 ≤ 100*ξ*V.card := mul_nonneg (by linarith [x.1]) np.le
  rw [show (ρ/64)^2*V.card = y+y by unfold y;ring,Real.exp_add,←sq]
  exact k.trans_le (pow_le_pow_left₀ pos (by linarith [Real.add_one_le_exp y]) _)



lemma eflInter31 {S A : RV} (h : S ⊆ A) (X : RV) :
    (S ∩ X).card ≤ (A ∩ X).card ∧ (A ∩ X).card + S.card ≤ (S ∩ X).card + A.card := by
  have k : S ∩ X ⊆ A ∩ X := inter_subset_inter h (Subset.refl X)
  have d : (A ∩ X) \ (S ∩ X) ⊆ A \ S := by
    intro v hv
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hv
    obtain ⟨ha,hx⟩ := mem_inter.mp ha
    exact mem_sdiff.mpr ⟨ha,fun hs => hn (mem_inter.mpr ⟨hs,hx⟩)⟩
  have := card_le_card d
  have h1 := card_sdiff_add_card_eq_card k
  have h2 := card_sdiff_add_card_eq_card h
  exact ⟨card_le_card k,by omega⟩

lemma eflParts31 {V : RV} {G : RH} {ρ ξ : ℝ}
    (h : rtiers rTiny [[ri V.card],[ξ],[ρ]]) (g : rgraph V G)
    (deg : ∀ v ∈ V, 3*ρ*V.card/4 ≤ rdeg G v) (ev : Even V.card) :
    ∃ A B, A ∪ B = V ∧ Disjoint A B ∧ A.card = B.card ∧ ∀ v ∈ V,
      ρ*V.card/3 ≤ (A ∩ rnbr G v).card ∧ ρ*V.card/3 ≤ (B ∩ rnbr G v).card := by
  obtain ⟨p,pl,_,_,q⟩ := eflParam31 h
  let F := insert V (V.image (rnbr G))
  have sub : ∀ X ∈ F, X ⊆ V := by
    intro X hx
    rcases mem_insert.mp hx with rfl|m
    · exact Subset.refl _
    · obtain ⟨v,_,rfl⟩ := mem_image.mp m
      exact (rnbr_sub g.1.1 v).trans (erase_subset v V)
  have k : F.card ≤ V.card + 1 := (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
  have kl : (F.card : ℝ) ≤ V.card + 1 := by exact_mod_cast k
  obtain ⟨S,hs,b⟩ := eflBalance31 F (t:=ρ/64) sub (by positivity) (by linarith) (by linarith)
  have s0 := b V (mem_insert_self _ _)
  unfold eflDev31 at s0
  rw [inter_eq_left.mpr hs,abs_le] at s0
  obtain ⟨j,hj⟩ := ev
  obtain ⟨A,ha,ac,cmp⟩ : ∃ A ⊆ V, A.card = j ∧ (A ⊆ S ∨ S ⊆ A) := by
    rcases le_total j S.card with h'|h'
    · obtain ⟨A,as,ca⟩ := exists_subset_card_eq h'
      exact ⟨A,as.trans hs,ca,Or.inl as⟩
    · obtain ⟨A,sa,av,ca⟩ := exists_subsuperset_card_eq hs h' (by omega)
      exact ⟨A,av,ca,Or.inr sa⟩
  have cn := card_sdiff_add_card_eq_card ha
  have am : 2*A.card = V.card := by omega
  have am' : 2*(A.card:ℝ) = V.card := by exact_mod_cast am
  refine ⟨A,V \ A,union_sdiff_of_subset ha,disjoint_sdiff_self_right,by omega,?_⟩
  intro v hv
  let X := rnbr G v
  have m : X ∈ F := mem_insert_of_mem (mem_image_of_mem _ hv)
  have d : 3*ρ*V.card/4 ≤ X.card := by rw [show X.card = _ from rnbr_graph g v];exact deg v hv
  have bx := abs_le.mp (b X m)
  unfold eflDev31 at bx
  have eq : (V \ A) ∩ X = X \ A := by
    ext i
    simp only [mem_sdiff,mem_inter]
    exact ⟨fun u => ⟨u.2,u.1.2⟩,fun u => ⟨⟨sub _ m u.1,u.2⟩,u.1⟩⟩
  have c0 : (((V \ A) ∩ X).card:ℝ) + (A ∩ X).card = X.card := by
    rw [eq,inter_comm A]
    exact_mod_cast card_sdiff_add_card_inter X A
  change ρ*V.card/3 ≤ (A ∩ X).card ∧ ρ*V.card/3 ≤ ((V \ A) ∩ X).card
  rcases cmp with e|e
  · obtain ⟨w,t⟩ := eflInter31 e X
    have w' : ((A ∩ X).card:ℝ) ≤ (S ∩ X).card := by exact_mod_cast w
    have t' : ((S ∩ X).card:ℝ)+A.card ≤ (A ∩ X).card+(S.card:ℝ) := by exact_mod_cast t
    constructor <;> linarith
  · obtain ⟨w,t⟩ := eflInter31 e X
    have w' : ((S ∩ X).card:ℝ) ≤ (A ∩ X).card := by exact_mod_cast w
    have t' : ((A ∩ X).card:ℝ)+S.card ≤ (S ∩ X).card+(A.card:ℝ) := by exact_mod_cast t
    constructor <;> linarith



lemma eflCut31 {V A B : RV} {G : RH} (h : rgraph V G)
    (ha : A ⊆ V) (hb : B ⊆ V) (d : Disjoint A B) :
    rbip A B (rcut G A B) := by
  have sub := rgraph_sub h (show rcut G A B ⊆ G from filter_subset _ _)
  refine ⟨⟨⟨⟨?_,sub.1.1.2⟩,sub.1.2⟩,sub.2⟩,d,?_⟩
  · intro e he
    obtain ⟨_,⟨x,hx⟩,⟨y,hy⟩⟩ := mem_filter.mp he
    obtain ⟨xe,xa⟩ := mem_inter.mp hx
    obtain ⟨ye,yb⟩ := mem_inter.mp hy
    have ne : x ≠ y := by rintro rfl;exact disjoint_left.mp d xa yb
    rw [rtwo_mem (sub.2 e he) xe ye ne]
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact mem_union_left _ xa
    · exact mem_union_right _ yb
  · ext e
    simp only [rcut,mem_filter]
    tauto

lemma eflCross31 {V A B : RV} {G : RH} (h : rgraph V G) (d : Disjoint A B)
    {v : ℕ} (hv : v ∈ A) :
    (B ∩ rnbr G v).card ≤ rdeg (rcut G A B) v := by
  rw [←rnbr_graph (rgraph_sub h (show rcut G A B ⊆ G from filter_subset _ _))]
  apply card_le_card
  intro u hu
  obtain ⟨hb,hn⟩ := mem_inter.mp hu
  obtain ⟨ne,e,he,ev,eu⟩ := rnbr_mem.mp hn
  exact rnbr_mem.mpr ⟨ne,e,mem_filter.mpr ⟨he,⟨v,mem_inter.mpr ⟨ev,hv⟩⟩,⟨u,mem_inter.mpr ⟨eu,hb⟩⟩⟩,ev,eu⟩

lemma eflUpper31 {V : RV} {G H : RH} {ρ ξ : ℝ} (h : rupper V G ρ ξ)
    (sub : H ⊆ G) : rupper V H ρ ξ := by
  intro S T hs
  exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))) (h S T hs)

lemma eflDeficit31 {V A B : RV} {G : RH} {ρ ξ a : ℝ} (h : rbip A B G)
    (sub : A ∪ B ⊆ V) (up : rupper V G ρ ξ) (deg : ∀ v ∈ A, a ≤ rdeg G v)
    (le : ξ*V.card ≤ a) {S : RV} (hs : S ⊆ A) (bad : (rnbd G S).card < S.card) :
    a ≤ (ρ+ξ)*(rnbd G S).card := by
  let T := rnbd G S
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt bad)
  have hm : rdeg G v ≤ T.card := by
    rw [←rnbr_graph h.1]
    exact card_le_card (fun _ hw => mem_biUnion.mpr ⟨v,hv,hw⟩)
  have lt : ξ*V.card ≤ T.card := le.trans ((deg v (hs hv)).trans (by exact_mod_cast hm))
  have sb := rnbd_sub h hs
  have cut : rcuttest V S T ξ := ⟨hs.trans (subset_union_left.trans sub),
    sb.trans (subset_union_right.trans sub),Disjoint.mono hs sb h.2.1,
    lt.trans (by exact_mod_cast bad.le),lt⟩
  have l : a*S.card ≤ (∑ x ∈ S, rdeg G x : ℕ) := by
    rw [Nat.cast_sum,mul_comm,←nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun x hx => deg x (hs hx)
  have l' : ((∑ x ∈ S, rdeg G x : ℕ):ℝ) ≤ (rcut G S T).card := Nat.cast_le.mpr (rcut_sum h hs)
  have pos : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨v,hv⟩)
  apply le_of_mul_le_mul_right _ pos
  exact (l.trans l').trans ((up S T cut).trans (by unfold T; right; ring))

lemma eflBig31 {V A B : RV} {G : RH} {ρ ξ : ℝ} (h : rbip A B G)
    (sub : A ∪ B = V) (up : rupper V G ρ ξ) (deg : ∀ v ∈ A, ρ*V.card/3 ≤ rdeg G v)
    (p : 0 < ρ) (x : 0 < ξ) (le : ξ ≤ ρ/100)
    {S : RV} (hs : S ⊆ A) (bad : (rnbd G S).card < S.card) :
    V.card < 4*(rnbd G S).card := by
  have a : ξ*V.card ≤ ρ*V.card/3 := by
    linarith [mul_le_mul_of_nonneg_right (show ξ ≤ ρ/3 by linarith) (Nat.cast_nonneg (α:=ℝ) V.card)]
  have b := eflDeficit31 h sub.subset up deg a hs bad
  have c : (0:ℝ) < S.card := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt bad)
  have e : (S.card:ℝ) ≤ V.card := Nat.cast_le.mpr (card_le_card (hs.trans (subset_union_left.trans sub.subset)))
  have f : (0:ℝ) < V.card := c.trans_le e
  have q : (V.card:ℝ) < 4*(rnbd G S).card := by
    by_contra! he
    linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ ρ+ξ by linarith),
      mul_le_mul_of_nonneg_right le f.le,mul_pos p f]
  exact_mod_cast q



lemma eflBoth31 {A B : RV} {H : RH} (h : rbip A B H)
    (hab : A.card = B.card) (sat : rsaturate A H) : rsaturate (A ∪ B) H := by
  obtain ⟨M,sm,mm,co⟩ := sat
  have vc : rcover M ⊆ A ∪ B := by
    intro v hv
    obtain ⟨e,he,hm⟩ := mem_biUnion.mp hv
    exact h.1.1.1.1 e (sm he) hm
  have q : ∀ e ∈ M, (e.1 ∩ A).card ≤ 1 := by
    intro e he
    have he' : e ∈ rcut H A B := h.2.2.symm ▸ sm he
    obtain ⟨_,⟨x,hx⟩,⟨y,hy⟩⟩ := mem_filter.mp he'
    obtain ⟨xe,xa⟩ := mem_inter.mp hx
    obtain ⟨ye,yb⟩ := mem_inter.mp hy
    have ne : x ≠ y := by rintro rfl;exact disjoint_left.mp h.2.1 xa yb
    rw [rtwo_mem (h.1.2 e (sm he)) xe ye ne]
    suffices ({x,y} : RV) ∩ A ⊆ {x} from (card_le_card this).trans (by simp)
    intro v hv
    obtain ⟨hv,va⟩ := mem_inter.mp hv
    rcases mem_insert.mp hv with rfl|h'
    · simp
    · have vy := mem_singleton.mp h'
      exact (disjoint_left.mp h.2.1 (vy ▸ va) yb).elim
  have u : A ⊆ M.biUnion (fun e => e.1 ∩ A) := by
    intro v hv
    obtain ⟨e,he,hv'⟩ := mem_biUnion.mp (co hv)
    exact mem_biUnion.mpr ⟨e,he,mem_inter.mpr ⟨hv',hv⟩⟩
  have c : A.card ≤ M.card := by
    have k := ((card_le_card u).trans card_biUnion_le).trans (sum_le_sum q)
    simpa using k
  have e : (rcover M).card = M.card * 2 := by
    rw [rfinCover mm, sum_congr rfl (g:=fun _ => 2) (fun e he => h.1.2 e (sm he)),sum_const,smul_eq_mul]
  have vc' : rcover M = A ∪ B := eq_of_subset_of_card_le vc (by rw [card_union_of_disjoint h.2.1];omega)
  exact ⟨M,sm,mm,vc'.symm.subset⟩

lemma eflPerfect31 : ∀ m ξ ρ, rtiers rTiny [[ri m],[ξ],[ρ]] →
   ∀ V G, rgraph V G → V.card = m → rupper V G ρ ξ →
   (∀ v ∈ V, 3*ρ*m/4 ≤ rdeg G v) → Even m → rsaturate V G := by
  intro m ξ ρ h V G g mv up deg ev
  subst m
  obtain ⟨p,_,x,le,_⟩ := eflParam31 h
  obtain ⟨A,B,ab,d,hc,b⟩ := eflParts31 h g deg ev
  let H := rcut G A B
  have a : A ⊆ V := subset_union_left.trans ab.subset
  have a' : B ⊆ V := subset_union_right.trans ab.subset
  have bip : rbip A B H := eflCut31 g a a' d
  have sub : H ⊆ G := filter_subset _ _
  have upper := eflUpper31 up sub
  have hd : ∀ v ∈ A, ρ*V.card/3 ≤ rdeg H v := fun v hv =>
    (b v (a hv)).2.trans (Nat.cast_le.mpr (eflCross31 g d hv))
  have he : ∀ v ∈ B, ρ*V.card/3 ≤ rdeg H v := by
    intro v hv
    have eq : H = rcut G B A := by ext; simp [H,rcut,and_comm]
    rw [eq]
    exact (b v (a' hv)).1.trans (Nat.cast_le.mpr (eflCross31 g d.symm hv))
  have sat : rsaturate A H := by
    apply rhall bip
    intro S hs
    by_contra! hn
    let T := B \ rnbd H S
    have q := eflBig31 bip ab upper hd p x le hs hn
    have st : T ⊆ B := sdiff_subset
    have st' : rnbd H T ⊆ A \ S := by
      intro v hv
      refine mem_sdiff.mpr ⟨rnbd_sub (rbip_symm bip) st hv,?_⟩
      intro vs
      obtain ⟨u,hu,hvu⟩ := mem_biUnion.mp hv
      obtain ⟨ne,e,ee,eu,ev⟩ := rnbr_mem.mp hvu
      exact (mem_sdiff.mp hu).2 (mem_biUnion.mpr ⟨v,vs,rnbr_mem.mpr ⟨ne.symm,e,ee,ev,eu⟩⟩)
    have z := card_le_card st'
    have z1 := card_sdiff_add_card_eq_card hs
    have z2 : T.card + (rnbd H S).card = B.card := card_sdiff_add_card_eq_card (rnbd_sub bip hs)
    have q' := eflBig31 (rbip_symm bip) ((union_comm B A).trans ab) upper he p x le st (by omega)
    have e : V.card = A.card+B.card := ab ▸ card_union_of_disjoint d
    omega
  obtain ⟨M,sM,mm,c⟩ := eflBoth31 bip hc sat
  exact ⟨M,sM.trans sub,mm,ab.symm.subset.trans c⟩

theorem prove_claim_31 : claim_31 := ⟨rTiny,rTinyValid,eflPerfect31⟩



lemma eflCap28 {V S T : RV} {G : RH} (h : rgraph V G) (d : Disjoint S T) :
    (rcut G S T).card ≤ S.card*T.card := by
  have hh : (rcut G S T).image Prod.fst ⊆ (S ×ˢ T).image (fun xy => {xy.1,xy.2}) := by
    intro A ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    obtain ⟨he,⟨x,hx⟩,⟨y,hy⟩⟩ := mem_filter.mp he
    obtain ⟨xe,xs⟩ := mem_inter.mp hx
    obtain ⟨ye,yt⟩ := mem_inter.mp hy
    have ne : x ≠ y := by rintro rfl;exact disjoint_left.mp d xs yt
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨xs,yt⟩,(rtwo_mem (h.2 e he) xe ye ne).symm⟩
  have h1 := (card_le_card hh).trans card_image_le
  rw [card_product,card_image_iff.mpr (show Set.InjOn Prod.fst (↑(rcut G S T) : Set RE) from
    fun _ he _ hg eq => h.1.2 (mem_filter.mp he).1 (mem_filter.mp hg).1 eq)] at h1
  exact h1

lemma eflRegular28 {V : RV} {G R : RH} {F : RF} {ρ γ ξ ε : ℝ}
    (g : rgraph V G) (h : rabs V G R F ρ γ ξ ε) (p : 0 < ρ) :
    rupper V R ρ ξ := by
  let J := rstar V G ε
  intro S T ht
  have eq : rcut R S T = rcut J S T ∩ R := by
    ext e
    simp only [rcut,mem_filter,mem_inter]
    exact ⟨fun a => ⟨⟨h.1 a.1,a.2⟩,a.1⟩,fun a => ⟨a.2,a.1.2⟩⟩
  have gj : rgraph V J := rgraph_sub g (filter_subset _ _)
  have l : ((rcut J S T).card:ℝ) ≤ S.card * (T.card:ℝ) := by exact_mod_cast eflCap28 gj ht.2.2.1
  rw [eq]
  exact (h.2.2 S T ht).trans (by linarith [mul_le_mul_of_nonneg_left l p.le])

lemma eflDense28 {V : RV} {G : RH} {ε : ℝ} (g : rgraph V G)
    {x : ℕ} (hx : x ∈ rU V G ε) :
    let J := rstar V G ε
    (∀ B ⊆ V, (B.card:ℝ)-ε*V.card ≤ (rnbr J x ∩ B).card) ∧
    (∀ B : RV, (V.card:ℝ)-B.card-ε*V.card ≤ (rnbr J x \ B).card) := by
  intro J
  have gg : rgraph V J := rgraph_sub g (filter_subset _ _)
  have d : (1-ε)*V.card ≤ (rnbr J x).card := by
    rw [rnbr_graph gg]
    apply (mem_filter.mp hx).2.trans
    apply Nat.cast_le.mpr
    apply card_le_card
    intro e he
    obtain ⟨he,he'⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨he,⟨x,mem_inter.mpr ⟨he',hx⟩⟩⟩,he'⟩
  have sv := (rnbr_sub gg.1.1 x).trans (erase_subset x V)
  constructor
  · intro B sb
    have a := card_inter_add_card_union (rnbr J x) B
    have b := card_le_card (union_subset sv sb)
    have l : ((rnbr J x).card:ℝ)+B.card ≤ (rnbr J x ∩ B).card + (V.card:ℝ) := by
      exact_mod_cast (show (rnbr J x).card + B.card ≤ (rnbr J x ∩ B).card + V.card by omega)
    linarith
  · intro B
    have a : ((rnbr J x).card:ℝ) ≤ (rnbr J x \ B).card + (B.card:ℝ) := by
      exact_mod_cast card_le_card_sdiff_add_card (s:=rnbr J x) (t:=B)
    linarith

lemma eflPackDeg28 {R : RH} {s : ℕ} {L : RM} (h : rpack R s L) (v : ℕ) :
    rdeg (runion s L) v ≤ s := by
  have sub : rstarAt (runion s L) v ⊆ (range s).biUnion (fun i => rstarAt (L i) v) := by
    intro e he
    obtain ⟨a,b⟩ := mem_filter.mp he
    obtain ⟨i,hi,h'⟩ := mem_biUnion.mp a
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨h',b⟩⟩
  have sm : ∀ i ∈ range s, (rstarAt (L i) v).card ≤ 1 := by
    intro i hi
    apply card_le_one.mpr
    intro e he u hu
    obtain ⟨he,ev⟩ := mem_filter.mp he
    obtain ⟨hu,uv⟩ := mem_filter.mp hu
    by_contra ne
    exact disjoint_left.mp ((h.1 i (mem_range.mp hi)).2 e he u hu ne) ev uv
  have c := ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum sm)
  simpa [rdeg,rstarAt] using c



lemma eflLoss28 {V : RV} {R : RH} (g : rgraph V R)
    {s : ℕ} {L : RM} (pack : rpack R s L) (v : ℕ) (B : RV) :
    ((rnbr R v ∩ B).card:ℝ)-s ≤ (rnbr (R \ runion s L) v ∩ B).card := by
  let A := R \ runion s L
  have h : R \ A ⊆ runion s L := by
    intro e he
    obtain ⟨he,no⟩ := mem_sdiff.mp he
    by_contra hn
    exact no (mem_sdiff.mpr ⟨he,hn⟩)
  have l := (rnbr_loss (v:=v) g (Subset.refl R) (fun S => S ∩ B)
    (fun _ _ h => inter_subset_inter h (Subset.refl _)) (by
      intro X Y i hi
      obtain ⟨hx,hy⟩ := mem_sdiff.mp hi
      obtain ⟨hx,hb⟩ := mem_inter.mp hx
      exact mem_sdiff.mpr ⟨hx,fun t => hy (mem_inter.mpr ⟨t,hb⟩)⟩)
    (show A ⊆ R from sdiff_subset)).1
  have q := (rdeg_mono h v).trans (eflPackDeg28 pack v)
  rw [sub_le_iff_le_add']
  exact_mod_cast l.trans (Nat.add_le_add_right q _)

lemma eflExtend28 {R : RH} {s : ℕ} {L : RM} (p : rpack R s L)
    {J : RH} (sj : J ⊆ R \ runion s L) (mj : rmatch J) :
    ∃ L' : RM, rpack R (s+1) L' ∧ (∀ i < s, L' i = L i) ∧ L' s = J := by
  let L' := fun i => if i = s then J else L i
  have eq : ∀ i < s, L' i = L i := fun i hi => if_neg hi.ne
  have dis : ∀ i < s, Disjoint J (L i) := by
    intro i hi
    exact disjoint_left.mpr fun e he hj =>
      (mem_sdiff.mp (sj he)).2 (mem_biUnion.mpr ⟨i,mem_range.mpr hi,hj⟩)
  have e : L' s = J := if_pos rfl
  refine ⟨L',⟨?_,?_⟩,eq,e⟩
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with a|rfl
    · rw [eq _ a]; exact p.1 _ a
    · rw [e];exact ⟨sj.trans sdiff_subset,mj⟩
  · intro i hi j hj ne
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with a|rfl
    · rw [eq _ a]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with b|rfl
      · rw [eq _ b]; exact p.2 i a j b ne
      · rw [e];exact (dis _ a).symm
    · rw [e,eq _ (by omega)]
      exact dis _ (by omega)

lemma eflSeq28 {R : RH} {k : ℕ} {Q : ℕ → RH → Prop}
    (step : ∀ i < k, ∀ L, rpack R i L → ∃ J ⊆ R \ runion i L, rmatch J ∧ Q i J) :
    ∃ L, rpack R k L ∧ ∀ i < k, Q i (L i) := by
  induction k with
  | zero => exact ⟨fun _ => ∅,⟨by simp,by simp⟩,by simp⟩
  | succ k ih =>
    obtain ⟨L,pk,hq⟩ := ih (fun i hi => step i (by omega))
    obtain ⟨J,sj,mj,hj⟩ := step k (by omega) L pk
    obtain ⟨M,pm,eq,mk⟩ := eflExtend28 pk sj mj
    refine ⟨M,pm,?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with a|rfl
    · rw [eq _ a];exact hq _ a
    · rwa [mk]

lemma eflJoin28 {V : RV} {R H : RH} {k : ℕ} {L M : RM}
    (m : rpack H k M) (sub : R ⊆ H) (p : rpack R k L)
    (off : ∀ i < k, M i ⊆ H \ R) (l : ∀ i < k, L i ⊆ rind R (V \ rcover (M i))) :
    rext H R k M (fun i => M i ∪ L i) := by
  have sep : ∀ i < k, ∀ j < k, Disjoint (M i) (L j) := by
    intro i hi j hj
    exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp (off i hi a)).2 ((p.1 j hj).1 b)
  have dis : ∀ i < k, ∀ e ∈ M i, ∀ f ∈ L i, Disjoint e.1 f.1 := by
    intro i hi e he f hf
    exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp ((mem_filter.mp (l i hi hf)).2 b)).2
      (mem_biUnion.mpr ⟨e,he,a⟩)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    refine ⟨union_subset (m.1 i hi).1 ((p.1 i hi).1.trans sub),?_⟩
    intro e he f hf ne
    rcases mem_union.mp he with he|he <;> rcases mem_union.mp hf with hf|hf
    · exact (m.1 i hi).2 e he f hf ne
    · exact dis _ hi e he f hf
    · exact (dis _ hi f hf e he).symm
    · exact (p.1 i hi).2 e he f hf ne
  · intro i hi j hj ne
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨m.2 _ hi _ hj ne,sep _ hi _ hj⟩,
      disjoint_union_right.mpr ⟨(sep _ hj _ hi).symm,p.2 _ hi _ hj ne⟩⟩
  · intro i hi
    refine ⟨subset_union_left,?_⟩
    intro e he
    obtain ⟨h,a⟩ := mem_sdiff.mp he
    exact (p.1 i hi).1 ((mem_union.mp h).resolve_left a)



structure EflScales28 (n : ℕ) (ξ κ γ ρ ε : ℝ) : Prop where
  np : 0 < (n:ℝ)
  xp : 0 < ξ
  kp : 0 < κ
  gp : 0 < γ
  pp : 0 < ρ
  ep : 0 < ε
  ex : ε ≤ 1/100000000
  px : ρ ≤ 1/100000000
  gx : γ ≤ ρ^2/100000000
  gs : γ ≤ ε^2/100000000
  kx : κ ≤ γ^2/100000000
  xx : ξ ≤ κ^2/100000000
  nx : 100000000 ≤ ξ^2*n
  xk : ξ ≤ κ
  kg : κ ≤ γ/100000000
  gr : γ ≤ ρ/100000000
  ge : γ ≤ ε/100000000
  gpE : γ ≤ ρ*ε/100000000
  kpG : κ ≤ γ*ρ/100000000

lemma eflScales28 {N n : ℕ} {ξ κ γ ρ ε : ℝ} (h : r7hyp rTiny N n ξ κ γ ρ ε) :
    EflScales28 n ξ κ γ ρ ε := by
  obtain ⟨⟨h,t⟩,hn⟩ := h
  have a := h [ri N] (by simp) (ri N) (by simp)
  have x := h [ξ] (by simp) ξ (by simp)
  have k := h [κ] (by simp) κ (by simp)
  have g := h [γ] (by simp) γ (by simp)
  have p := h [ρ,ε] (by simp) ρ (by simp)
  have e := h [ρ,ε] (by simp) ε (by simp)
  have np : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by intro h;simp [h,ri] at a))
  have np' : (N:ℝ) ≤ n := by exact_mod_cast hn
  simp [rTiny,ri] at t
  have a0 := t.1
  field_simp at a0
  have x0 := t.2.1
  have k0 := t.2.2.1
  have g0 : γ ≤ ρ^2/100000000 := t.2.2.2.1.1
  have g1 : γ ≤ ε^2/100000000 := t.2.2.2.1.2
  have g2 : γ ≤ ρ/100000000 := by nlinarith [p.1,p.2]
  refine ⟨np.trans_le np',x.1,k.1,g.1,p.1,e.1,?_,?_,g0,g1,k0,x0,?_,?_,?_,g2,?_,?_,?_⟩
  · norm_num at t;linarith [t.2.2.2.2.2]
  · norm_num at t;linarith [t.2.2.2.2.1]
  · linarith [mul_le_mul_of_nonneg_left np' (sq_nonneg ξ)]
  · nlinarith [k.1,k.2]
  · nlinarith [g.1,g.2]
  · nlinarith [e.1,e.2]
  · rcases le_total ρ ε with l|l
    · nlinarith [mul_le_mul_of_nonneg_left l p.1.le]
    · nlinarith [mul_le_mul_of_nonneg_right l e.1.le]
  · nlinarith [mul_le_mul_of_nonneg_left (show γ ≤ ρ by linarith [p.1]) g.1.le]

lemma eflSaturate28 {V U : RV} {M R : RH} {s : ℕ} {L : RM} {ρ ξ a : ℝ}
    (g : rgraph V R) (u : U ⊆ V) (pk : rpack R s L)
    (up : rupper V R ρ ξ) (p : 0 < ρ+ξ)
    (small : (ρ+ξ)*(U \ rcover M).card ≤ a) (xa : ξ*V.card ≤ a)
    (deg : ∀ x ∈ U \ rcover M, a+s ≤ (rnbr R x ∩ ((V \ U) \ rcover M)).card) :
    ∃ J ⊆ R \ runion s L, rmatch J ∧ J ⊆ rind R (V \ rcover M) ∧ U \ rcover M ⊆ rcover J := by
  let A := U \ rcover M
  let B := (V \ U) \ rcover M
  let Y := R \ runion s L
  let H := rcut Y A B
  have av : A ⊆ V := sdiff_subset.trans u
  have bv : B ⊆ V := sdiff_subset.trans sdiff_subset
  have dis : Disjoint A B := disjoint_left.mpr fun _ x y =>
    (mem_sdiff.mp (mem_sdiff.mp y).1).2 (mem_sdiff.mp x).1
  have gg : rgraph V Y := rgraph_sub g sdiff_subset
  have bip : rbip A B H := eflCut31 gg av bv dis
  have dh : ∀ x ∈ A, a ≤ rdeg H x := by
    intro x hx
    have l := eflLoss28 g pk x B
    have c : ((B ∩ rnbr Y x).card:ℝ) ≤ rdeg H x := Nat.cast_le.mpr (eflCross31 gg dis hx)
    rw [inter_comm] at c
    have k : a+s ≤ (rnbr R x ∩ B).card := deg x hx
    exact le_trans (by linarith : a ≤ ((rnbr R x ∩ B).card:ℝ)-s) (l.trans c)
  have hy : H ⊆ Y := filter_subset _ _
  have sat : rsaturate A H := by
    apply rhall bip
    intro S hs
    by_contra! bad
    have z := eflDeficit31 bip (union_subset av bv) (eflUpper31 up (hy.trans sdiff_subset)) dh xa hs bad
    have l : ((rnbd H S).card:ℝ) < A.card := Nat.cast_lt.mpr (bad.trans_le (card_le_card hs))
    exact (not_lt_of_ge z) ((mul_lt_mul_of_pos_left l p).trans_le small)
  obtain ⟨J,j,m,c⟩ := sat
  refine ⟨J,j.trans hy,m,?_,c⟩
  intro e he
  refine mem_filter.mpr ⟨(mem_sdiff.mp (hy (j he))).1,?_⟩
  intro x hx
  rcases mem_union.mp (bip.1.1.1.1 e (j he) hx) with aa|bb
  · exact mem_sdiff.mpr ⟨av aa,(mem_sdiff.mp aa).2⟩
  · exact mem_sdiff.mpr ⟨bv bb,(mem_sdiff.mp bb).2⟩



lemma eflPseudo28 {V S : RV} {H R M : RH} {ξ κ γ ρ ε : ℝ}
    (c : EflScales28 V.card ξ κ γ ρ ε) (g : rmult V H)
    (ab : rabsorb V H M R S ρ ε γ κ ξ 1) :
    let U := rU V (rtwo H) ε
    rupper V R ρ ξ ∧
    rnear (U \ rcover M).card (γ*U.card) (κ*V.card) ∧
    rnear (S \ rcover M).card (γ*S.card) (κ*V.card) ∧
    ∀ x ∈ U,
      γ*(ρ*(U.card-ε*V.card)-10*γ*V.card)-κ*V.card ≤ (rnbr R x ∩ (U \ rcover M)).card ∧
      γ*(ρ*((V.card:ℝ)-U.card-ε*V.card)-10*γ*V.card)-κ*V.card ≤
        (rnbr R x ∩ ((V \ U) \ rcover M)).card := by
  intro U
  obtain ⟨_,F,sF,fu,_,h,o⟩ := ab
  have ps : rpseudo M (rFR R U ∪ {U,S}) V.card γ κ :=
    (o.resolve_right (by simp)).2
  have g' := rtwo_graph g
  refine ⟨eflRegular28 g' h c.pp, ps U (by simp),ps S (by simp),?_⟩
  intro x hx
  have su : U ⊆ V := filter_subset _ _
  have p := h.2.1 U fu x (su hx)
  have den := eflDense28 g' hx
  have low := (mul_le_mul_of_nonneg_left (den.1 U su) c.pp.le)
  have hi := (mul_le_mul_of_nonneg_left (den.2 U) c.pp.le)
  have a := ps (rnbr R x ∩ U) (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hx)))
  have b := ps (rnbr R x \ U) (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hx)))
  have eq1 : (rnbr R x ∩ U) \ rcover M = rnbr R x ∩ (U \ rcover M) := by
    ext; simp only [mem_sdiff,mem_inter];tauto
  have sv : rnbr R x ⊆ V :=
    (rnbr_sub (rgraph_sub g' (h.1.trans (filter_subset _ _))).1.1 x).trans (erase_subset x V)
  have eq2 : (rnbr R x \ U) \ rcover M = rnbr R x ∩ ((V \ U) \ rcover M) := by
    ext v; simp only [mem_sdiff,mem_inter];have := @sv v;tauto
  rw [←eq1,←eq2]
  constructor
  · apply le_trans _ a.1
    exact sub_le_sub (mul_le_mul_of_nonneg_left (by linarith [p.1.1]) c.gp.le) le_rfl
  · apply le_trans _ b.1
    exact sub_le_sub (mul_le_mul_of_nonneg_left (by linarith [p.2.1]) c.gp.le) le_rfl

lemma eflSmall28 {V : RV} {ξ κ γ ρ ε : ℝ} {u w s : ℕ}
    (c : EflScales28 V.card ξ κ γ ρ ε)
    (l : (s:ℝ) ≤ κ*V.card) (sm : 100*u ≤ V.card) (wt : (w:ℝ) ≤ γ*u+κ*V.card) :
    (ρ+ξ)*w ≤ γ*ρ*V.card/10 ∧ ξ*V.card ≤ γ*ρ*V.card/10 ∧
    γ*ρ*V.card/10+s ≤ γ*(ρ*((V.card:ℝ)-u-ε*V.card)-10*γ*V.card)-κ*V.card := by
  have h : (100:ℝ)*u ≤ V.card := by exact_mod_cast sm
  have k := mul_le_mul_of_nonneg_right c.kg c.np.le
  have k' := mul_le_mul_of_nonneg_right c.kpG c.np.le
  have x := mul_le_mul_of_nonneg_right c.xk c.np.le
  have t := mul_le_mul_of_nonneg_left h c.gp.le
  have w' : (w:ℝ) ≤ γ*V.card/50 := by linarith [mul_pos c.gp c.np]
  have a : ρ+ξ ≤ 2*ρ := by linarith [c.xk,c.kg,c.gr,c.pp]
  refine ⟨?_,by linarith [mul_pos (mul_pos c.gp c.pp) c.np],?_⟩
  · linarith [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) w),
      mul_le_mul_of_nonneg_left w' c.pp.le,mul_pos (mul_pos c.gp c.pp) c.np]
  · have r : (V.card:ℝ)-u-ε*V.card ≥ V.card/2 := by
      linarith [mul_le_mul_of_nonneg_right c.ex c.np.le,c.np]
    have b : ρ*V.card/3 ≤ ρ*((V.card:ℝ)-u-ε*V.card)-10*γ*V.card := by
      linarith [mul_le_mul_of_nonneg_left r c.pp.le,mul_le_mul_of_nonneg_right c.gr c.np.le,mul_pos c.pp c.np]
    linarith [mul_le_mul_of_nonneg_left b c.gp.le,mul_pos (mul_pos c.gp c.pp) c.np]

theorem prove_claim_28 : claim_28 := by
  refine ⟨rTiny,rTinyValid,?_⟩
  intro N n ξ κ γ ρ ε h k lk V H vn g R r M m ab U small
  subst n
  have c := eflScales28 h
  have su : U ⊆ V := filter_subset _ _
  have rg := rgraph_sub (rtwo_graph g) r
  let Q := fun i J => J ⊆ rind R (V \ rcover (M i)) ∧ U \ rcover (M i) ⊆ rcover J
  have step : ∀ i < k, ∀ L, rpack R i L → ∃ J ⊆ R \ runion i L, rmatch J ∧ Q i J := by
    intro i hi L pk
    obtain ⟨up,w,_,deg⟩ := eflPseudo28 c g (ab i hi)
    have l : (i:ℝ) ≤ κ*V.card := (Nat.cast_le.mpr hi.le).trans lk
    obtain ⟨a,b,d⟩ := eflSmall28 c l small w.2
    exact eflSaturate28 rg su pk up (add_pos c.pp c.xp) a b (fun x hx =>
      d.trans (deg x (mem_sdiff.mp hx).1).2)
  obtain ⟨L,p,q⟩ := eflSeq28 step
  refine ⟨fun i => M i ∪ L i,eflJoin28 m (r.trans (filter_subset _ _)) p
    (fun i hi => (ab i hi).1) (fun i hi => (q i hi).1),?_⟩
  intro i hi v hv
  by_cases vm : v ∈ rcover (M i)
  · obtain ⟨e,he,ve⟩ := mem_biUnion.mp vm
    exact mem_biUnion.mpr ⟨e,mem_union_left _ he,ve⟩
  · obtain ⟨e,he,ve⟩ := mem_biUnion.mp ((q i hi).2 (mem_sdiff.mpr ⟨hv,vm⟩))
    exact mem_biUnion.mpr ⟨e,mem_union_right _ he,ve⟩



lemma eflNorm51 {n : ℕ} {ξ κ γ ρ ε : ℝ} (c : EflScales28 n ξ κ γ ρ ε) :
    1 ≤ κ*n ∧ γ ≤ 1 ∧ γ ≤ ρ ∧ γ ≤ ε ∧ ξ ≤ γ^2/100000000 := by
  have g : γ ≤ 1 := by linarith [c.gr,c.px]
  have x : ξ ≤ 1 := by linarith [c.xk,c.kg]
  have x' : ξ^2 ≤ κ := by nlinarith [c.xp,c.xk]
  exact ⟨by linarith [c.nx,mul_le_mul_of_nonneg_right x' c.np.le],g,
    by linarith [c.gr,c.pp],by linarith [c.ge,c.ep],c.xk.trans c.kx⟩

lemma eflWindow51 {n m : ℕ} {ξ κ γ ρ ε : ℝ} (c : EflScales28 n ξ κ γ ρ ε)
    (h : γ*n/400 ≤ m) : rtiers rTiny [[ri m],[γ],[ρ]] ∧ ξ*n ≤ γ*m := by
  obtain ⟨k,g,_,_,x⟩ := eflNorm51 c
  have m0 : 0 < (m:ℝ) := lt_of_lt_of_le (div_pos (mul_pos c.gp c.np) (by norm_num)) h
  have m1 : (1:ℝ) ≤ m := by
    have t : 0 < m := by exact_mod_cast m0
    exact_mod_cast t
  have l : ξ*n ≤ γ*m := by
    linarith [mul_le_mul_of_nonneg_right x c.np.le,mul_le_mul_of_nonneg_left h c.gp.le,
      mul_pos (sq_pos_of_pos c.gp) c.np]
  have z : 100000000 ≤ γ^2*m := by
    have xg : ξ ≤ γ := by linarith [c.kg,c.xk,c.gp]
    linarith [c.nx,mul_le_mul_of_nonneg_left l c.xp.le,
      mul_le_mul_of_nonneg_right xg (mul_pos c.gp m0).le]
  refine ⟨⟨?_,?_⟩,l⟩
  · have im : 0 < ri m ∧ ri m ≤ 1 := by
      unfold ri
      exact ⟨by positivity,by rw [div_le_iff₀ m0];linarith⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro A (rfl|rfl|rfl) x hx <;> simp only [List.mem_singleton] at hx <;> subst x
    · exact im
    · exact ⟨c.gp,g⟩
    · exact ⟨c.pp,by linarith [c.px]⟩
  · simp [rTiny,ri]
    exact ⟨by field_simp;linarith,c.gx⟩

def eflLarge51 (V U S : RV) (R M : RH) (k : ℕ) (b γ ρ : ℝ) : Prop :=
  let W := U \ rcover M
  let B := (V \ U) \ rcover M
  γ*V.card/200 ≤ W.card ∧ k < W.card ∧
  (∀ x ∈ W, 3*ρ*W.card/4+k+1 ≤ (rnbr R x ∩ W).card) ∧
  ((U.card : ℝ) ≤ b → ∀ x ∈ W, k < (rnbr R x ∩ B).card) ∧
  (b < (U.card:ℝ) → k < (S ∩ W).card)

lemma eflInd51 {V W : RV} {G : RH} (g : rgraph V G) :
    rgraph W (rind G W) ∧ ∀ v ∈ W, (rnbr G v ∩ W).card ≤ rdeg (rind G W) v := by
  have h := rgraph_sub g (show rind G W ⊆ G from filter_subset _ _)
  refine ⟨⟨⟨⟨fun _ he => (mem_filter.mp he).2,h.1.1.2⟩,h.1.2⟩,h.2⟩,?_⟩
  intro v hv
  rw [←rnbr_graph h]
  apply card_le_card
  intro w hw
  obtain ⟨a,b⟩ := mem_inter.mp hw
  obtain ⟨ne,e,he,ev,ew⟩ := rnbr_mem.mp a
  have sub : e.1 ⊆ W := by
    rw [rtwo_mem (g.2 _ he) ev ew ne.symm]
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact hv
    · exact (mem_singleton.mp ha).symm ▸ b
  exact rnbr_mem.mpr ⟨ne,e,mem_filter.mpr ⟨he,sub⟩,ev,ew⟩

lemma eflInner51 {V W X : RV} {R : RH} {k s : ℕ} {L : RM} {ξ κ γ ρ ε : ℝ}
    (c : EflScales28 V.card ξ κ γ ρ ε) (g : rgraph V R) (up : rupper V R ρ ξ)
    (pk : rpack R s L) (sk : s ≤ k) (wv : W ⊆ V)
    (big : γ*V.card/200 ≤ W.card)
    (deg : ∀ x ∈ W, 3*ρ*W.card/4+k+1 ≤ (rnbr R x ∩ W).card)
    (sub : X ⊆ W) (sz : W.card ≤ X.card + 1) (ev : Even X.card) :
    rsaturate X (rind (R \ runion s L) X) := by
  have sz' : (W.card:ℝ) ≤ X.card + 1 := by exact_mod_cast sz
  have wx : γ*V.card/400 ≤ X.card := by
    linarith [(eflNorm51 c).1,mul_le_mul_of_nonneg_right c.kg c.np.le]
  obtain ⟨tr,le⟩ := eflWindow51 c wx
  have rg : rgraph V (R \ runion s L) := rgraph_sub g sdiff_subset
  obtain ⟨gi,di⟩ := eflInd51 (W:=X) rg
  have up' := eflUpper31 up (show rind (R \ runion s L) X ⊆ R from (filter_subset _ _).trans sdiff_subset)
  apply eflPerfect31 X.card γ ρ tr X _ gi rfl _ _ ev
  · intro A B ht
    have sv := sub.trans wv
    have ct : rcuttest V A B ξ := ⟨ht.1.trans sv,ht.2.1.trans sv,
      ht.2.2.1,le.trans ht.2.2.2.1,le.trans ht.2.2.2.2⟩
    apply (up' A B ct).trans
    have a : ξ ≤ γ := by linarith [c.xk,c.kg,c.gp]
    gcongr
  · intro v hv
    have a := eflLoss28 g pk v W
    have b := (eflInter31 sub (rnbr (R \ runion s L) v)).2
    rw [inter_comm W,inter_comm X] at b
    have t : ((rnbr (R \ runion s L) v ∩ W).card:ℝ) + X.card ≤
        (rnbr (R \ runion s L) v ∩ X).card + (W.card:ℝ) := by exact_mod_cast b
    have z : (X.card:ℝ) ≤ W.card := by exact_mod_cast card_le_card sub
    have f : (s:ℝ) ≤ k := by exact_mod_cast sk
    exact le_trans (by linarith [deg v (sub hv),mul_le_mul_of_nonneg_left z c.pp.le])
      (Nat.cast_le.mpr (di v hv))



lemma eflChoice51 {V U S D : RV} {R M : RH} {k s : ℕ} {L : RM} {b γ ρ : ℝ}
    (g : rgraph V R) (pk : rpack R s L) (sk : s ≤ k) (dc : D.card ≤ k)
    (h : eflLarge51 V U S R M k b γ ρ) :
    let W := U \ rcover M
    ∃ u ∈ W, u ∉ D ∧ (b < U.card → u ∈ S) ∧
      ((U.card:ℝ) ≤ b → ∃ y ∈ (V \ U) \ rcover M, ∃ e ∈ R \ runion s L, e.1 = {u,y}) := by
  intro W
  have non : ∀ T : RV, k < T.card → ∃ x ∈ T, x ∉ D := by
    intro T ht
    by_contra! hn
    exact (not_le_of_gt ht) ((card_le_card (show T ⊆ D from fun _ hv => hn _ hv)).trans dc)
  rcases le_or_gt (U.card:ℝ) b with le|gt
  · obtain ⟨u,hu,d⟩ := non W h.2.1
    refine ⟨u,hu,d,fun t => (not_lt_of_ge le t).elim,?_⟩
    intro _
    let B := (V \ U) \ rcover M
    have low : s < (rnbr R u ∩ B).card := sk.trans_lt (h.2.2.2.1 le u hu)
    have q := eflLoss28 g pk u B
    have nn : (0:ℝ) < (rnbr (R \ runion s L) u ∩ B).card := lt_of_lt_of_le
      (sub_pos.mpr (Nat.cast_lt.mpr low)) q
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.cast_pos.mp nn)
    obtain ⟨nb,hy⟩ := mem_inter.mp hy
    obtain ⟨ne,e,he,eu,ey⟩ := rnbr_mem.mp nb
    exact ⟨y,hy,e,he,rtwo_mem (g.2 _ (mem_sdiff.mp he).1) eu ey ne.symm⟩
  · obtain ⟨u,hu,d⟩ := non (S ∩ W) (h.2.2.2.2 gt)
    exact ⟨u,(mem_inter.mp hu).2,d,fun _ => (mem_inter.mp hu).1,fun l => (not_lt_of_ge l gt).elim⟩

lemma eflOne51 {V U S D : RV} {R M : RH} {k s : ℕ} {L : RM} {ξ κ γ ρ ε b : ℝ}
    (c : EflScales28 V.card ξ κ γ ρ ε) (g : rgraph V R) (up : rupper V R ρ ξ)
    (pk : rpack R s L) (sk : s ≤ k) (dc : D.card ≤ k) (su : U ⊆ V)
    (h : eflLarge51 V U S R M k b γ ρ) :
    let W := U \ rcover M
    ∃ u ∉ D, ∃ J ⊆ R \ runion s L, rmatch J ∧
      u ∈ W ∧ J ⊆ rind R (V \ rcover M) ∧ W \ {u} ⊆ rcover J ∧
      ((U.card:ℝ) ≤ b → W ⊆ rcover J) ∧ (b < U.card → u ∈ S) := by
  intro W
  obtain ⟨u,hu,d,us,aux⟩ := eflChoice51 g pk sk dc h
  have wv : W ⊆ V := sdiff_subset.trans su
  have sw : W ⊆ V \ rcover M := sdiff_subset_sdiff su (Subset.refl _)
  let X := if Even W.card then W else W.erase u
  have sub : X ⊆ W := by unfold X; split;exact Subset.refl _; exact erase_subset _ _
  have s0 : (W.erase u).card + 1 = W.card := card_erase_add_one hu
  have sz : W.card ≤ X.card + 1 := by unfold X; split <;> omega
  have ev : Even X.card := by
    unfold X;split
    · assumption
    · rename_i hn
      rw [Nat.even_iff] at hn ⊢
      omega
  have xu : W \ {u} ⊆ X := by
    unfold X; split
    · exact sdiff_subset
    · intro v hv;simpa [and_comm] using hv
  obtain ⟨J,sj,mj,cj⟩ := eflInner51 c g up pk sk wv h.1 h.2.2.1 sub sz ev
  have j : J ⊆ R \ runion s L := sj.trans (filter_subset _ _)
  have ji : J ⊆ rind R (V \ rcover M) := fun _ he => mem_filter.mpr
    ⟨(mem_sdiff.mp (j he)).1,((mem_filter.mp (sj he)).2.trans sub).trans sw⟩
  refine ⟨u,d,?_⟩
  by_cases a : Even W.card
  · exact ⟨J,j,mj,hu,ji,xu.trans cj,fun _ => (show W ⊆ X by simp [X,a]).trans cj,us⟩
  rcases le_or_gt (U.card:ℝ) b with le|gt
  · obtain ⟨y,hy,e,he,ee⟩ := aux le
    have yn := (mem_sdiff.mp (mem_sdiff.mp hy).1).2
    have yv : y ∈ V \ rcover M := mem_sdiff.mpr
      ⟨(mem_sdiff.mp (mem_sdiff.mp hy).1).1,(mem_sdiff.mp hy).2⟩
    have es : e.1 ⊆ V \ rcover M := by
      rw [ee]
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact sw hu
      · exact yv
    have dis : ∀ f ∈ J, Disjoint e.1 f.1 := by
      intro f hf
      apply disjoint_left.mpr
      intro x hx hx'
      have tx := (mem_filter.mp (sj hf)).2 hx'
      rw [show X = W.erase u from if_neg a] at tx
      rw [ee,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact (mem_erase.mp tx).1 rfl
      · exact yn (mem_sdiff.mp (mem_erase.mp tx).2).1
    have m : rmatch (insert e J) := by
      intro f hf t ht ne
      rcases mem_insert.mp hf with rfl|fJ
      · exact dis t ((mem_insert.mp ht).resolve_left (Ne.symm ne))
      rcases mem_insert.mp ht with rfl|ht
      · exact (dis f fJ).symm
      · exact mj _ fJ _ ht ne
    have co : W ⊆ rcover (insert e J) := by
      intro v hv
      by_cases eq : v = u
      · exact mem_biUnion.mpr ⟨e,mem_insert_self _ _,by simp [ee,eq]⟩
      obtain ⟨f,hf,vf⟩ := mem_biUnion.mp (cj (xu (mem_sdiff.mpr ⟨hv,by simpa using eq⟩)))
      exact mem_biUnion.mpr ⟨f,mem_insert_of_mem hf,vf⟩
    exact ⟨insert e J,insert_subset he j,m,hu,
      insert_subset (mem_filter.mpr ⟨(mem_sdiff.mp he).1,es⟩) ji,sdiff_subset.trans co,fun _ => co,us⟩
  · exact ⟨J,j,mj,hu,ji,xu.trans cj,fun l => (not_lt_of_ge l gt).elim,us⟩



lemma eflMany51 {V U S : RV} {R : RH} {s k : ℕ} {P M : RM} {ξ κ γ ρ ε b : ℝ}
    (c : EflScales28 V.card ξ κ γ ρ ε) (g : rgraph V R)
    (pk : rpack R s P) (sk : s ≤ k) (su : U ⊆ V)
    (h : ∀ i < k, s ≤ i → rupper V R ρ ξ ∧ eflLarge51 V U S R (M i) k b γ ρ) :
    rabscon V U S R s k M P b := by
  suffices ∀ m, s ≤ m → m ≤ k → rabscon V U S R s m M P b from this k sk le_rfl
  intro m sm
  induction m, sm using Nat.le_induction with
  | base =>
    intro _
    exact ⟨P,fun _ => 0,pk,fun _ _ => rfl,fun _ hi h => (not_lt_of_ge h hi).elim,
      fun _ hi h => (not_lt_of_ge h hi).elim⟩
  | succ m sm ih =>
    intro mk
    obtain ⟨L,u,pl,eq,inj,co⟩ := ih (by omega)
    obtain ⟨up,lg⟩ := h m mk sm
    have dc : ((range m).image u).card ≤ k := card_image_le.trans (by rw [card_range];omega)
    obtain ⟨v,fresh,J,sj,mj,cv⟩ := eflOne51 c g up pl (by omega) dc su lg
    obtain ⟨L',p',eq',new⟩ := eflExtend28 pl sj mj
    let w := fun i => if i=m then v else u i
    have b1 : ∀ i < m, w i = u i := fun i hi => if_neg hi.ne
    have b2 : w m = v := if_pos rfl
    have ne : ∀ i < m, v ≠ u i := fun i hi e => fresh (mem_image.mpr ⟨i,mem_range.mpr hi,e.symm⟩)
    refine ⟨L',w,p',fun i is => (eq' _ (is.trans_le sm)).trans (eq _ is),?_,?_⟩
    · intro i hi lo j hj lo' d
      by_cases e : i = m
      · subst i
        rw [b2,b1 j (by omega)]
        exact ne j (by omega)
      rw [b1 i (by omega)]
      by_cases e' : j = m
      · subst j
        rw [b2];exact (ne i (by omega)).symm
      rw [b1 j (by omega)]
      exact inj i (by omega) lo j (by omega) lo' d
    · intro i hi lo W
      by_cases e : i = m
      · subst i
        rw [new,b2]
        exact cv
      rw [eq' _ (by omega),b1 _ (by omega)]
      exact co i (by omega) lo

lemma eflLargePseudo51 {V S : RV} {H R M : RH} {k : ℕ} {ξ κ γ ρ ε : ℝ}
    (c : EflScales28 V.card ξ κ γ ρ ε) (g : rmult V H)
    (ab : rabsorb V H M R S ρ ε γ κ ξ 1) (lk : (k:ℝ) ≤ κ*V.card)
    (u : V.card ≤ 100*(rU V (rtwo H) ε).card)
    (su : S ⊆ rU V (rtwo H) ε)
    (ls : (1-2*ε)*V.card < (rU V (rtwo H) ε).card → γ*V.card ≤ S.card) :
    rupper V R ρ ξ ∧ eflLarge51 V (rU V (rtwo H) ε) S R M k ((1-2*ε)*V.card) γ ρ := by
  let U := rU V (rtwo H) ε
  let W := U \ rcover M
  obtain ⟨up,⟨wl,wh⟩,⟨sl,_⟩,deg⟩ := eflPseudo28 c g ab
  change γ*U.card-κ*V.card ≤ W.card at wl
  change (W.card:ℝ) ≤ γ*U.card+κ*V.card at wh
  have u' : (V.card:ℝ) ≤ 100*U.card := by exact_mod_cast u
  have a := mul_le_mul_of_nonneg_left u' c.gp.le
  have b := mul_le_mul_of_nonneg_right c.kg c.np.le
  have d := mul_le_mul_of_nonneg_right c.kpG c.np.le
  have e := mul_le_mul_of_nonneg_right c.ex c.np.le
  have j := mul_le_mul_of_nonneg_right c.gr c.np.le
  have l := mul_pos c.gp c.np
  have kn := (eflNorm51 c).1
  have w : γ*V.card/200 ≤ W.card := by linarith
  refine ⟨up,w,Nat.cast_lt.mp (show (k:ℝ) < W.card by linarith),?_,?_,?_⟩
  · intro x hx
    have f := (deg x (mem_sdiff.mp hx).1).1
    have low : ρ*(U.card-ε*V.card)-10*γ*V.card ≥ 9*ρ*U.card/10 := by
      linarith [mul_le_mul_of_nonneg_left u' c.pp.le,mul_le_mul_of_nonneg_left e c.pp.le,
        mul_pos c.pp c.np]
    have m := mul_le_mul_of_nonneg_left low c.gp.le
    have wh' := mul_le_mul_of_nonneg_left wh c.pp.le
    have l' := mul_le_mul_of_nonneg_left a c.pp.le
    have t := mul_le_mul_of_nonneg_right (show ρ ≤ 1 by linarith [c.px]) (mul_pos c.kp c.np).le
    apply le_trans _ f
    change 3*ρ*W.card/4+k+1 ≤ γ*(ρ*(U.card-ε*V.card)-10*γ*V.card)-κ*V.card
    linarith
  · intro small x hx
    change (U.card:ℝ) ≤ (1-2*ε)*V.card at small
    have f := (deg x (mem_sdiff.mp hx).1).2
    have low : ρ*((V.card:ℝ)-U.card-ε*V.card)-10*γ*V.card ≥ ρ*ε*V.card/2 := by
      linarith [mul_le_mul_of_nonneg_left (show ε*V.card ≤ (V.card:ℝ)-U.card-ε*V.card by linarith) c.pp.le,
        mul_le_mul_of_nonneg_right c.gpE c.np.le,mul_pos (mul_pos c.pp c.ep) c.np]
    have h1 := mul_le_mul_of_nonneg_left low c.gp.le
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c.gpE c.np.le) c.gp.le
    have h3 := mul_le_mul_of_nonneg_right c.kx c.np.le
    apply Nat.cast_lt (α:=ℝ) |>.mp
    exact lt_of_lt_of_le (by change (k:ℝ) < γ*(ρ*((V.card:ℝ)-U.card-ε*V.card)-10*γ*V.card)-κ*V.card;linarith) f
  · intro large
    have bl := mul_le_mul_of_nonneg_left (ls large) c.gp.le
    have sm := mul_le_mul_of_nonneg_right c.kx c.np.le
    have eq : S ∩ W = S \ rcover M := by
      ext x
      simp only [W,mem_inter,mem_sdiff]
      exact ⟨fun v => ⟨v.1,v.2.2⟩,fun v => ⟨v.1,su v.1,v.2⟩⟩
    rw [eq]
    exact Nat.cast_lt.mp (show (k:ℝ) < (S \ rcover M).card by linarith)



lemma eflPseudoCon51 {N n k : ℕ} {ξ κ γ ρ ε : ℝ} {V S : RV} {H R : RH} {M : RM}
    (p : r7hyp rTiny N n ξ κ γ ρ ε) (h : r29hyp n k ξ κ γ ρ ε V H R S M) :
    rabscon V (rU V (rtwo H) ε) S R 0 k M (fun _ => ∅) ((1-2*ε)*n) := by
  obtain ⟨lk,vn,g,r,su,sl,m,ab,u⟩ := h
  subst n
  have c := eflScales28 p
  apply eflMany51 c (rgraph_sub (rtwo_graph g) r) ⟨by simp,by simp⟩ (Nat.zero_le _) (filter_subset _ _)
  intro i hi _
  exact eflLargePseudo51 c g (ab i hi) lk u su sl

theorem prove_claim_51 : claim_51 := by
  refine ⟨rTiny,rTinyValid,?_⟩
  intro N n ξ κ γ ρ ε p k V H R S M h
  exact eflPseudoCon51 p h

lemma eflDone51 {V U S : RV} {H R : RH} {M L : RM} {k : ℕ} {b : ℝ} {u : ℕ → ℕ}
    (m : rpack H k M) (r : R ⊆ H) (off : ∀ i < k, M i ⊆ H \ R)
    (pk : rpack R k L) (sb : ∀ i < k, L i ⊆ rind R (V \ rcover (M i)))
    (inj : ∀ i < k, ∀ j < k, i ≠ j →
      (¬ (U \ rcover (M i)) ⊆ rcover (L i)) → (¬ (U \ rcover (M j)) ⊆ rcover (L j)) → u i ≠ u j)
    (co : ∀ i < k, let W := U \ rcover (M i)
      W ⊆ rcover (L i) ∨ (W \ {u i} ⊆ rcover (L i) ∧ b < U.card ∧ u i ∈ S)) :
    ∃ N, rext H R k M N ∧ rfinish N k U S b := by
  let N : RM := fun i => M i ∪ L i
  have miss : ∀ i < k, ∀ x ∈ U, x ∉ rcover (N i) →
      (¬ (U \ rcover (M i)) ⊆ rcover (L i)) ∧ x = u i ∧ b < U.card ∧ x ∈ S := by
    intro i hi x hx hn
    have w : x ∈ U \ rcover (M i) := by
      refine mem_sdiff.mpr ⟨hx,?_⟩
      intro xm
      obtain ⟨e,he,v⟩ := mem_biUnion.mp xm
      exact hn (mem_biUnion.mpr ⟨e,mem_union_left _ he,v⟩)
    have a : x ∉ rcover (L i) := by
      intro xl
      obtain ⟨e,he,v⟩ := mem_biUnion.mp xl
      exact hn (mem_biUnion.mpr ⟨e,mem_union_right _ he,v⟩)
    have no : (¬ (U \ rcover (M i)) ⊆ rcover (L i)) := fun t => a (t w)
    obtain ⟨t,g,s⟩ := (co i hi).resolve_left no
    have eq : x = u i := by
      by_contra ne
      exact a (t (mem_sdiff.mpr ⟨w,by simpa using ne⟩))
    exact ⟨no,eq,g,eq.symm ▸ s⟩
  refine ⟨N,eflJoin28 m r pk off sb,?_,?_⟩
  · intro small i hi x hx
    by_contra hn
    exact (not_lt_of_ge small) (miss i hi x hx hn).2.2.1
  · intro _
    constructor
    · intro x hx
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨hi,ni⟩ := mem_filter.mp hi
      obtain ⟨hj,nj⟩ := mem_filter.mp hj
      have a := miss i (mem_range.mp hi) x hx ni
      have b := miss j (mem_range.mp hj) x hx nj
      by_contra ne
      exact inj _ (mem_range.mp hi) _ (mem_range.mp hj) ne a.1 b.1 (a.2.1.symm.trans b.2.1)
    · intro i hi
      constructor
      · apply card_le_one.mpr
        intro x hx y hy
        obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
        obtain ⟨hy,hm⟩ := mem_sdiff.mp hy
        exact (miss _ hi _ hx hn).2.1.trans (miss _ hi _ hy hm).2.1.symm
      · intro x hx
        obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
        exact (miss _ hi _ hx hn).2.2.2

theorem prove_claim_29 : claim_29 := by
  refine ⟨rTiny,rTinyValid,?_⟩
  intro N n ξ κ γ ρ ε p k V H R S M h
  obtain ⟨L,u,pk,_,inj,co⟩ := eflPseudoCon51 p h
  obtain ⟨_,_,_,r,_,_,m,ab,_⟩ := h
  apply eflDone51 (u:=u) m (r.trans (filter_subset _ _)) (fun i hi => (ab i hi).1) pk
    (fun i hi => (co i hi (Nat.zero_le i)).2.1)
  · exact fun i hi j hj ne _ _ => inj _ hi (Nat.zero_le _) _ hj (Nat.zero_le _) ne
  · intro i hi W
    obtain ⟨_,_,z,a,b⟩ := co i hi (Nat.zero_le i)
    rcases le_or_gt ((rU V (rtwo H) ε).card:ℝ) ((1-2*ε)*n) with l|l
    · exact Or.inl (a l)
    · exact Or.inr ⟨z,l,b l⟩


lemma eflDelBound (R : EFH) (S T : EFV) (h : Disjoint S T) :
    segH R S T ≤ ∑ v ∈ S, degE R v := by
  unfold segH
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_le_sum
  intro v hv
  change (∑ u ∈ T, if ({v,u} : EFV) ∈ R then 1 else 0) ≤ _
  rw [← Finset.card_filter]
  unfold degE
  apply Finset.card_le_card_of_injOn (fun u => ({v,u} : EFV))
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,by simp⟩
  · intro x hx y _ hy
    have ne : x ≠ v := fun e => disjoint_left.mp h hv (e ▸ (mem_filter.mp hx).1)
    have hi : x ∈ ({v,y} : EFV) := by
      change ({v,x} : EFV) = {v,y} at hy
      rw [← hy]; simp
    simpa [ne] using hi

lemma eflShrink {V W S : EFV} {a ξ : ℝ} (ha : interiorE a) (hξ : interiorE ξ)
    (hV : V ⊆ W) (hw : (W.card : ℝ) ≤ (1+a*ξ)*V.card)
    (hs : S ⊆ W) (h : ξ/(1-a)*W.card ≤ S.card) :
    ξ*V.card ≤ ((S ∩ V).card : ℝ) ∧ (1-a)*S.card ≤ ((S ∩ V).card : ℝ) := by
  have hp := sub_pos.mpr ha.2
  have hc : (V.card : ℝ) ≤ W.card := by exact_mod_cast card_le_card hV
  rw [div_mul_eq_mul_div,div_le_iff₀ hp] at h
  have H := (mul_le_mul_of_nonneg_left hc hξ.1.le).trans h
  have j := card_union_add_card_inter S V
  have k := card_le_card (union_subset hs hV)
  have m : (S.card : ℝ) + V.card ≤ W.card + (S ∩ V).card := by exact_mod_cast (show S.card+V.card ≤ W.card+(S ∩ V).card by omega)
  have l : ξ*V.card ≤ S.card := H.trans (by nlinarith [mul_nonneg ha.1.le (Nat.cast_nonneg (α := ℝ) S.card)])
  have t : (1-a)*S.card ≤ ((S ∩ V).card : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left l ha.1.le]
  exact ⟨by linarith,t⟩

theorem prove_claim_39 : claim_39 := by
  intro a ξ ρ ha hξ hρ V G _
  have ha0 := ha.1.le
  have hp := sub_pos.mpr ha.2
  have hξ0 := hξ.1.le
  constructor
  · intro R _ hR R' _ hd S T h
    obtain ⟨hs, ht, hst, i, j⟩ := h
    have b := Real.sqrt_nonneg a
    have small : ξ ≤ ξ + Real.sqrt a := le_add_of_nonneg_right b
    have g := hR S T ⟨hs,ht,hst,(mul_le_mul_of_nonneg_right small (by positivity)).trans i,
      (mul_le_mul_of_nonneg_right small (by positivity)).trans j⟩
    have diff : segH R S T ≤ segH R' S T + segH (R \ R') S T := by
      unfold segH
      refine le_trans (card_le_card ?_) (Finset.card_union_le _ _)
      intro x hx
      obtain ⟨h1,h2⟩ := mem_filter.mp hx
      by_cases u : ({x.1,x.2} : EFV) ∈ R'
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨h1,u⟩))
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨h1,mem_sdiff.mpr ⟨h2,u⟩⟩))
    have aux : (segH R S T : ℝ) ≤ segH R' S T + ∑ v ∈ S, (degE (R \ R') v : ℝ) := by
      exact_mod_cast diff.trans (Nat.add_le_add_left (eflDelBound _ S T hst) _)
    have jl : Real.sqrt a * V.card ≤ T.card :=
      le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hξ0) (by positivity)) j
    have loss : (∑ v ∈ S, (degE (R \ R') v : ℝ)) ≤ Real.sqrt a * S.card * T.card := calc
      _ ≤ ∑ _v ∈ S, a * (V.card : ℝ) := sum_le_sum fun v hv => hd v (hs hv)
      _ = Real.sqrt a * S.card * (Real.sqrt a * V.card) := by
        rw [sum_const,nsmul_eq_mul]
        linear_combination - (S.card : ℝ) * V.card * Real.sq_sqrt ha0
      _ ≤ _ := mul_le_mul_of_nonneg_left jl (by positivity)
    linarith
  · intro hG W H _ hv hg hw S T h
    obtain ⟨hs,ht,hst,i,j⟩ := h
    obtain ⟨bs,cs⟩ := eflShrink ha hξ hv hw hs i
    obtain ⟨bt,ct⟩ := eflShrink ha hξ hv hw ht j
    have g := hG (S ∩ V) (T ∩ V) ⟨inter_subset_right,inter_subset_right,
      hst.mono inter_subset_left inter_subset_left,bs,bt⟩
    have m : segH G (S ∩ V) (T ∩ V) ≤ segH H S T := by
      apply card_le_card
      intro x hx
      obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
      obtain ⟨hx3,hx4⟩ := mem_product.mp hx1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp hx3).1,(mem_inter.mp hx4).1⟩,hg hx2⟩
    have e : ξ ≤ ξ/(1-a) := (le_div_iff₀ hp).mpr (by nlinarith)
    by_cases y : ρ < ξ
    · have r : ρ*(1-a)^2 ≤ ξ/(1-a) := calc
        _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left (by nlinarith) hρ.1.le
        _ ≤ _ := by linarith
      exact le_trans (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr r) (by positivity)) (by positivity)) (by positivity)
    have t : (ρ - ξ)*((1-a)*S.card)*((1-a)*T.card) ≤ (segH H S T : ℝ) := by
      apply le_trans _ (g.trans (by exact_mod_cast m))
      have : 0 ≤ ρ - ξ := sub_nonneg.mpr (le_of_not_gt y)
      gcongr
    apply le_trans _ t
    rw [mul_assoc (ρ-ξ)]
    have r : ρ*(1-a)^2 - ξ/(1-a) ≤ (ρ-ξ)*(1-a)^2 := by
      have q : ξ*(1-a)^2 ≤ ξ*1 := mul_le_mul_of_nonneg_left (by nlinarith) hξ0
      linarith
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α := ℝ) S.card)) (Nat.cast_nonneg T.card)]



lemma eflMass23 {V : RV} {H : RH} {n r : ℕ} (h : rbase n V H)
    (hs : ∀ e ∈ H, r+1 ≤ e.1.card) : (r:ℝ)*rMass H ≤ (n:ℝ)*n := by
  have hh : r*(∑ e ∈ H, e.1.card) ≤ n*n := calc
    _ = ∑ e ∈ H, r*e.1.card := by rw [Finset.mul_sum]
    _ ≤ ∑ e ∈ H, 2*e.1.card.choose 2 := by
      apply Finset.sum_le_sum
      intro e he
      rw [r45binom,mul_comm]
      exact Nat.mul_le_mul_left _ (by have := hs e he; omega)
    _ = 2*(∑ e ∈ H, e.1.card.choose 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2*n.choose 2 := Nat.mul_le_mul_left _ (by simpa [h.1] using rVolumeBound h.2.1)
    _ ≤ _ := by rw [r45binom]; exact Nat.mul_le_mul_left _ (Nat.sub_le n 1)
  unfold rMass
  exact_mod_cast hh

lemma eflPack23 {H : RH} {t : ℕ} {M : RM} {x : ℝ} (h : rpack H t M)
    (hx : ∀ i < t, x ≤ (rcover (M i)).card) : (t:ℝ)*x ≤ rMass H := by
  have hd : Set.PairwiseDisjoint ((range t : RV) : Set ℕ) M :=
    fun i hi j hj => h.2 i (mem_range.mp hi) j (mem_range.mp hj)
  have hs : (range t).biUnion M ⊆ H := by
    intro e he
    obtain ⟨i,hi,hj⟩ := mem_biUnion.mp he
    exact (h.1 i (mem_range.mp hi)).1 hj
  calc
    _ = ∑ _i ∈ range t, x := by simp
    _ ≤ ∑ i ∈ range t, rMass (M i) :=
      sum_le_sum fun i hi => (hx i (mem_range.mp hi)).trans rMassBound
    _ = rMass ((range t).biUnion M) := by unfold rMass; rw [sum_biUnion hd]
    _ ≤ _ := rMassMono hs

lemma eflPart23 {S : RH} {t : ℝ} (ht : 0 < t) (hs : rmatch S) :
    ∃ c, rbound S c t ∧ ((S.image c).card:ℝ) ≤ 1 + 2*rMass S/t := by
  let m := ⌊2*rMass S/t⌋₊ + 1
  have hm : rMass S < (m:ℝ)*(t/2) := by
    have k := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (2*rMass S/t))
    unfold m
    push_cast
    linarith
  have hc : ∀ A ⊆ S, A.Nonempty → ∃ e ∈ A, ((redges A e).card:ℝ)+(m:ℝ) ≤ (range m).card := by
    rintro A hA ⟨e,he⟩
    have hem : redges A e = ∅ := by
      apply eq_empty_of_forall_notMem
      intro g hg
      obtain ⟨hg,hn,v,hv⟩ := mem_filter.mp hg
      exact disjoint_left.mp (hs g (hA hg) e (hA he) hn) (mem_inter.mp hv).1 (mem_inter.mp hv).2
    exact ⟨e,he,by simp [hem]⟩
  obtain ⟨c,_,hb,hc'⟩ := r24greedy (C:=fun _ => range m) ht hm hc
  refine ⟨c,hb,?_⟩
  have hl : S.image c ⊆ range m := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact hc' e he
  have hp : 0 ≤ rMass S := (Nat.cast_nonneg _).trans rMassBound
  have hm' : (m:ℝ) ≤ 1 + 2*rMass S/t := by
    unfold m
    push_cast
    linarith [Nat.floor_le (show 0 ≤ 2*rMass S/t by positivity)]
  exact le_trans (by exact_mod_cast (show (S.image c).card ≤ m by simpa using card_le_card hl)) hm'

lemma eflRefine23 {H : RH} {t : ℝ} {c : RC} (ht : 0 < t) (hc : rgood H c) :
    ∃ q, rgood H q ∧ rbound H q t ∧ ((H.image q).card:ℝ) ≤ (H.image c).card + 2*rMass H/t := by
  let X := rclass H c
  choose f hf hw using fun i => eflPart23 ht (hc i)
  let q : RC := fun e => Nat.pair (c e) (f (c e) e)
  have qq (e : RE) : Nat.unpair (q e) = (c e, f (c e) e) := by simp [q]
  have eqq (i : ℕ) : rclass H q i = rclass (X (Nat.unpair i).1) (f (Nat.unpair i).1) (Nat.unpair i).2 := by
    ext e
    simp only [X,rclass,mem_filter]
    constructor
    · rintro ⟨he,rfl⟩
      simp [qq,he]
    · rintro ⟨⟨he,h1⟩,h2⟩
      refine ⟨he,?_⟩
      simp [q,h1,h2]
  refine ⟨q,?_,?_,?_⟩
  · intro i
    rw [eqq]
    exact fun e he g hg => hc _ e (mem_filter.mp he).1 g (mem_filter.mp hg).1
  · intro i
    rw [eqq]
    exact hf _ _
  · let P := fun i => ((X i).image (f i)).image (Nat.pair i)
    let B := H.image c
    have hs : H.image q ⊆ B.biUnion P := by
      intro i hi
      obtain ⟨e,he,rfl⟩ := mem_image.mp hi
      exact mem_biUnion.mpr ⟨c e,mem_image_of_mem c he,mem_image_of_mem (Nat.pair (c e))
        (mem_image_of_mem (f (c e)) (show e ∈ X (c e) from mem_filter.mpr ⟨he,rfl⟩))⟩
    have vol : ∑ i ∈ B, rMass (X i) = rMass H :=
      Finset.sum_fiberwise_of_maps_to (fun _ h => Finset.mem_image_of_mem c h) (fun j => (j.1.card:ℝ))
    have u : (H.image q).card ≤ ∑ i ∈ B, (P i).card := (card_le_card hs).trans card_biUnion_le
    calc
      _ ≤ ∑ i ∈ B, ((P i).card:ℝ) := by exact_mod_cast u
      _ ≤ ∑ i ∈ B, (1 + 2*rMass (X i)/t) := by
        apply Finset.sum_le_sum
        intro i _
        have hi : (P i).card ≤ ((X i).image (f i)).card := card_image_le
        exact le_trans (by exact_mod_cast hi) (hw i)
      _ = _ := by
        simp only [div_eq_mul_inv,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
        rw [← sum_mul,← mul_sum,vol]

def claim_23 : Prop :=
  ∀ (α : ℝ) (r : ℕ), 0 < α → 0 < r → ∀ n V H, 0 < n → rbase n V H → (∀ e ∈ H, r+1 ≤ e.1.card) →
   (∀ t M, rpack H t M → (∀ i < t, α*n ≤ (rcover (M i)).card) → (t:ℝ) ≤ n/(α*r)) ∧
   (∀ d, rchi H d → ∃ c, rusing H c (d+2*n/(α^2*r)) ∧ rbound H c (α*n))

theorem prove_claim_23 : claim_23 := by
  intro α r ha hr n V H hn h hsize
  have m := eflMass23 h hsize
  have hp : 0 < (n:ℝ) := by positivity
  have rp : 0 < (r:ℝ) := by positivity
  constructor
  · intro t M hM hc
    have u := eflPack23 hM hc
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_right _ hp
    linarith [mul_le_mul_of_nonneg_left u rp.le]
  · rintro d ⟨⟨c,hc,hd⟩,_⟩
    by_cases hsmall : 1 ≤ α
    · refine ⟨c,⟨hc,hd.trans (le_add_of_nonneg_right (by positivity))⟩,?_⟩
      intro i
      right
      have hs : rcover (rclass H c i) ⊆ V := by
        intro v hv
        obtain ⟨e,he,hv⟩ := mem_biUnion.mp hv
        exact h.2.1.1 e (mem_filter.mp he).1 hv
      have hh := card_le_card hs
      rw [h.1] at hh
      exact (show ((rcover (rclass H c i)).card:ℝ) ≤ n by exact_mod_cast hh).trans
        (le_mul_of_one_le_left hp.le hsmall)
    obtain ⟨q,hq,hs,hw⟩ := eflRefine23 (show 0 < α*n by positivity) hc
    refine ⟨q,⟨hq,hw.trans (add_le_add hd ?_)⟩,hs⟩
    by_cases le : α ≤ 1
    · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hh : 0 ≤ rMass H := (Nat.cast_nonneg _).trans rMassBound
      have hsq : α^2 ≤ α := by nlinarith
      have h1 := mul_le_mul_of_nonneg_right hsq (show 0 ≤ (r:ℝ)*rMass H by positivity)
      linarith [mul_le_mul_of_nonneg_left m ha.le]
    · exact False.elim (le (le_of_not_ge hsmall))

theorem eflEmpty23 : ¬ eflInclZero23 := by
  intro h
  have hh : rbase 0 ∅ ∅ := by simp [rbase,rlin,rmult]
  have hp : rpack ∅ 1 (fun _ => ∅) := by simp [rpack,rmatch]
  have hc := (h 1 1 (by norm_num) (by decide) 0 ∅ ∅ hh (by simp)).1 1 _ hp (by simp)
  norm_num at hc


lemma eflHall38 {E : RH} {P : RV} {B : RE → RV} {t : ℝ}
    (hp : 5*t ≤ P.card) (he : E.card ≤ P.card)
    (row : ∀ e ∈ E, ((B e).card:ℝ) ≤ 2*t)
    (col : ∀ i ∈ P, ((E.filter fun e => i ∈ B e).card:ℝ) ≤ 3*t) :
    ∃ p : RC, Set.InjOn p (↑E : Set RE) ∧ ∀ e ∈ E, p e ∈ P \ B e := by
  let L := fun e : ↥E => P \ B e.val
  have h : ∀ S : Finset (↥E), S.card ≤ (S.biUnion L).card := by
    intro S
    by_cases hn : S.Nonempty
    · by_cases hsmall : (S.card:ℝ) ≤ 3*t
      · obtain ⟨e,he'⟩ := hn
        have sub : L e ⊆ S.biUnion L := by
          intro x hx
          exact mem_biUnion.mpr ⟨e,he',hx⟩
        have u := row e e.property
        have y : (S.card:ℝ) + (B e).card ≤ P.card := by linarith
        have y' : S.card + (B e).card ≤ P.card := by exact_mod_cast y
        have k := card_le_card (show P ⊆ L e ∪ B e by
          intro i hi
          by_cases b : i ∈ B e
          · exact mem_union.mpr (.inr b)
          · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hi,b⟩)))
        exact le_trans (Nat.le_of_add_le_add_right
          (y'.trans (k.trans (card_union_le _ _)))) (card_le_card sub)
      · have sub : P ⊆ S.biUnion L := by
          intro i hi
          by_contra hno
          have ss : S.image Subtype.val ⊆ E.filter fun e => i ∈ B e := by
            intro x hx
            obtain ⟨e,he',rfl⟩ := mem_image.mp hx
            refine mem_filter.mpr ⟨e.property,?_⟩
            by_contra hn'
            exact hno (mem_biUnion.mpr ⟨e,he',mem_sdiff.mpr ⟨hi,hn'⟩⟩)
          have cc := card_le_card ss
          rw [card_image_of_injective _ Subtype.val_injective] at cc
          exact hsmall (le_trans (by exact_mod_cast cc) (col i hi))
        have hh : S.card ≤ E.card := by simpa using card_le_univ S
        exact hh.trans (he.trans (card_le_card sub))
    · simp [not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨g,hg,hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp h
  let p : RC := fun e => if h : e ∈ E then g ⟨e,h⟩ else 0
  refine ⟨p,?_,?_⟩
  · intro e he d hd eq
    change e ∈ E at he
    change d ∈ E at hd
    simp only [p,dif_pos he,dif_pos hd] at eq
    exact congrArg Subtype.val (hg eq)
  · intro e he
    simp only [p,dif_pos he]
    exact hm ⟨e,he⟩

def eflTouch38 (H : RH) (U : RV) := H.filter fun e => (e.1 ∩ U).Nonempty
def eflBan38 (H : RH) (F : ℕ → RV) (p : RC) (v : ℕ) := F v ∪ (rstarAt H v).image p
def eflLegal38 (H : RH) (C : RV) (F : ℕ → RV) (p : RC) :=
   rgood H p ∧ ∀ e ∈ H, p e ∈ C ∧ ∀ v ∈ e.1, p e ∉ F v

lemma eflNarrow38 {V U : RV} {H : RH} (h : rgraph V H) {v : ℕ} (hv : v ∉ U) :
    (rstarAt (eflTouch38 H U) v).card ≤ U.card := by
  let T := rstarAt (eflTouch38 H U) v
  have sel (e : RE) (he : e ∈ T) : ∃ w ∈ U, e.1 = {v,w} := by
    obtain ⟨he,hv'⟩ := mem_filter.mp he
    obtain ⟨hg,w,hw⟩ := mem_filter.mp he
    obtain ⟨hw,hu⟩ := mem_inter.mp hw
    exact ⟨w,hu,rtwo_mem (h.2 e hg) hv' hw (fun eq => hv (eq.symm ▸ hu))⟩
  choose! w hw he using sel
  apply Finset.card_le_card_of_injOn w
  · exact fun e a => hw e a
  · intro e a g b eq
    exact h.1.2 (mem_filter.mp (mem_filter.mp a).1).1 (mem_filter.mp (mem_filter.mp b).1).1
      (by rw [he e a,he g b,eq])

lemma eflFreq38 {V U : RV} {H : RH} (h : rgraph V H) {p : RC}
    (hp : rgood (eflTouch38 H U) p) (i : ℕ) :
    (rcover (rclass (eflTouch38 H U) p i)).card ≤ U.card*2 := by
  let E := rclass (eflTouch38 H U) p i
  have sel (e : RE) (he : e ∈ E) : ∃ w ∈ U, w ∈ e.1 := by
    obtain ⟨w,hw⟩ := (mem_filter.mp (mem_filter.mp he).1).2
    exact ⟨w,(mem_inter.mp hw).2,(mem_inter.mp hw).1⟩
  choose! w hw hmem using sel
  have le : E.card ≤ U.card := by
    apply Finset.card_le_card_of_injOn w
    · exact fun e a => hw e a
    · intro e a g b eq
      by_contra ne
      exact disjoint_left.mp (hp i e a g b ne) (hmem e a) (eq.symm ▸ hmem g b)
  rw [rfinCover (hp i)]
  calc
    _ = ∑ _e ∈ E, 2 := sum_congr rfl (fun e he => h.2 e (mem_filter.mp (mem_filter.mp he).1).1)
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ le


lemma eflMerge38 {D E : RH} {C : RV} {F : ℕ → RV} {p q : RC}
    (hp : eflLegal38 D C F p) (sep : Disjoint D E)
    (inj : Set.InjOn q (↑E : Set RE))
    (leg : ∀ e ∈ E, q e ∈ C ∧ ∀ w ∈ e.1, q e ∉ eflBan38 D F p w) :
    ∃ z, eflLegal38 (D ∪ E) C F z := by
  let z := fun e => if e ∈ D then p e else q e
  have ok (e : RE) (he : e ∈ D) : z e = p e := if_pos he
  have nw (e : RE) (he : e ∈ E) : z e = q e :=
    if_neg (fun a => disjoint_left.mp sep a he)
  have mix (e : RE) (he : e ∈ D) (g : RE) (hg : g ∈ E) (eq : z e = z g) : Disjoint e.1 g.1 := by
    rw [ok e he,nw g hg] at eq
    apply disjoint_left.mpr
    intro w we wg
    exact (leg g hg).2 w wg (mem_union.mpr (.inr
      (mem_image.mpr ⟨e,mem_filter.mpr ⟨he,we⟩,eq⟩)))
  refine ⟨z,?_,?_⟩
  · intro i e he g hg ne
    obtain ⟨he,ei⟩ := mem_filter.mp he
    obtain ⟨hg,gi⟩ := mem_filter.mp hg
    rcases mem_union.mp he with a|a <;> rcases mem_union.mp hg with b|b
    · rw [ok e a] at ei
      rw [ok g b] at gi
      exact hp.1 i e (mem_filter.mpr ⟨a,ei⟩) g (mem_filter.mpr ⟨b,gi⟩) ne
    · exact mix e a g b (ei.trans gi.symm)
    · exact (mix g b e a (gi.trans ei.symm)).symm
    · rw [nw e a] at ei
      rw [nw g b] at gi
      exact False.elim (ne (inj a b (ei.trans gi.symm)))
  · intro e he
    rcases mem_union.mp he with a|a
    · rw [ok e a]
      exact hp.2 e a
    · rw [nw e a]
      exact ⟨(leg e a).1,fun w hw h => (leg e a).2 w hw (mem_union.mpr (.inl h))⟩

lemma eflStep38 {V C U : RV} {H : RH} {F : ℕ → RV} {p : RC} {t : ℝ} {u : ℕ}
    (h : rgraph V H) (hu : u ∈ V) (hnot : u ∉ U) (size : 7*t ≤ C.card)
    (deg : rdeg H u + (F u).card ≤ C.card)
    (rows : ∀ v ∈ V, ((F v).card:ℝ) ≤ t)
    (cols : ∀ c ∈ C, ((V.filter fun w => c ∈ F w).card:ℝ) ≤ t)
    (bound : (U.card:ℝ) ≤ t) (hp : eflLegal38 (eflTouch38 H U) C F p) :
    ∃ z, eflLegal38 (eflTouch38 H (insert u U)) C F z := by
  let D := eflTouch38 H U
  let E := rstarAt H u \ D
  let P := C \ eflBan38 D F p u
  have eqn : eflTouch38 H (insert u U) = D ∪ E := by
    ext e
    simp only [D,E,eflTouch38,rstarAt,mem_filter,mem_union,mem_sdiff,Finset.Nonempty,mem_inter,mem_insert]
    constructor
    · rintro ⟨hE,x,hx,hxU⟩
      by_cases k : ∃ y, y ∈ e.1 ∧ y ∈ U
      · exact .inl ⟨hE,k⟩
      rcases hxU with rfl|z
      · exact .inr ⟨⟨hE,hx⟩,fun l => k l.2⟩
      · exact False.elim (k ⟨x,hx,z⟩)
    · rintro (⟨he,x,hx,hxU⟩|⟨⟨he,hu⟩,_⟩)
      · exact ⟨he,x,hx,.inr hxU⟩
      · exact ⟨he,u,hu,.inl rfl⟩
  have star (e : RE) (he : e ∈ E) : e ∈ H ∧ u ∈ e.1 :=
    mem_filter.mp (mem_sdiff.mp he).1
  have other (e : RE) (he : e ∈ E) : ∃ w ∈ V, w ∉ U ∧ e.1 = {u,w} := by
    obtain ⟨hh,hw⟩ := star e he
    have ec := h.2 e hh
    obtain ⟨w,he',ne⟩ := exists_mem_ne (show 1 < e.1.card by omega) u
    exact ⟨w,h.1.1.1 e hh he',fun a => (mem_sdiff.mp he).2
      (mem_filter.mpr ⟨hh,w,mem_inter.mpr ⟨he',a⟩⟩),rtwo_mem ec hw he' ne.symm⟩
  choose! w hw hn hpair using other
  have winj : Set.InjOn w (↑E : Set RE) := by
    intro e he g hg eq
    exact h.1.2 (star e he).1 (star g hg).1 (by rw [hpair _ he,hpair _ hg,eq])
  have leB (v : ℕ) : (eflBan38 D F p v).card ≤ (F v).card + (rstarAt D v).card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have ban (v : ℕ) (hv : v ∈ V) (hne : v ∉ U) : ((eflBan38 D F p v).card:ℝ) ≤ 2*t := by
    have s := (leB v).trans (Nat.add_le_add_left (eflNarrow38 h hne) _)
    have sc : ((eflBan38 D F p v).card:ℝ) ≤ (F v).card + (U.card:ℝ) := by exact_mod_cast s
    linarith [rows v hv]
  have cap : C.card ≤ P.card + (eflBan38 D F p u).card := by
    apply le_trans _ (card_union_le P _)
    apply card_le_card
    intro i hi
    by_cases k : i ∈ eflBan38 D F p u
    · exact mem_union.mpr (.inr k)
    · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hi,k⟩))
  have cp : 5*t ≤ P.card := by
    have v : (C.card:ℝ) ≤ (P.card:ℝ) + (eflBan38 D F p u).card := by exact_mod_cast cap
    linarith [ban u hu hnot]
  have ce : E.card ≤ P.card := by
    have inter : rstarAt H u ∩ D = rstarAt D u := by
      ext e
      simp only [D,eflTouch38,rstarAt,mem_inter,mem_filter]
      tauto
    have cnt := card_sdiff_add_card_inter (rstarAt H u) D
    rw [inter] at cnt
    change E.card + (rstarAt D u).card = rdeg H u at cnt
    have s := leB u
    omega
  let B := fun e => eflBan38 D F p (w e)
  have row (e : RE) (he : e ∈ E) : ((B e).card:ℝ) ≤ 2*t := ban _ (hw e he) (hn e he)
  have col (i : ℕ) (hi : i ∈ P) : ((E.filter fun e => i ∈ B e).card:ℝ) ≤ 3*t := by
    let A := V.filter fun v => i ∈ F v
    let L := rcover (rclass D p i)
    let R := E.filter fun e => i ∈ B e
    have sub : R.image w ⊆ A ∪ L := by
      intro v hv
      obtain ⟨e,he,rfl⟩ := mem_image.mp hv
      obtain ⟨a,b⟩ := mem_filter.mp he
      rcases mem_union.mp b with g|g
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hw e a,g⟩))
      obtain ⟨d,hd,eq⟩ := mem_image.mp g
      obtain ⟨hd,hw'⟩ := mem_filter.mp hd
      exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨hd,eq⟩,hw'⟩))
    have wi : Set.InjOn w (↑R : Set RE) :=
      fun _ a _ b => winj (mem_filter.mp a).1 (mem_filter.mp b).1
    have q := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (eflFreq38 h hp.1 i) _))
    rw [card_image_of_injOn wi] at q
    have q' : (R.card:ℝ) ≤ A.card + (U.card:ℝ)*2 := by exact_mod_cast q
    have aa : (A.card:ℝ) ≤ t := cols i (mem_sdiff.mp hi).1
    change (R.card:ℝ) ≤ _
    linarith
  obtain ⟨z,iz,hz⟩ := eflHall38 cp ce row col
  rw [eqn]
  refine eflMerge38 hp (disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a)
    iz ?_
  intro e he
  obtain ⟨hP,nB⟩ := mem_sdiff.mp (hz e he)
  obtain ⟨hC,nu⟩ := mem_sdiff.mp hP
  refine ⟨hC,?_⟩
  intro v hv
  rw [hpair e he,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  · exact nu
  · exact nB


theorem prove_claim_38 : claim_38 := by
  intro δ hδ V H h C F hc hd hu hr hf
  obtain ⟨U,sub,bound,inc⟩ := hu
  let t := δ*(V.card:ℝ)
  have cp : 7*t ≤ C.card := by unfold t;linarith
  have gen : ∀ A ⊆ U, ∃ z, eflLegal38 (eflTouch38 H A) C F z := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨fun _ => 0,?_⟩
      simp [eflLegal38,eflTouch38,rgood,rclass,rmatch]
    | @insert u A hno ih =>
      intro hA
      have hu := sub (hA (mem_insert_self _ _))
      have ha : A ⊆ U := (subset_insert _ _).trans hA
      obtain ⟨p,hp⟩ := ih ha
      have cc : (A.card:ℝ) ≤ t := le_trans (by exact_mod_cast card_le_card ha) bound
      exact eflStep38 h hu hno cp (hd u hu).2 hr hf cc hp
  have eq : eflTouch38 H U = H := by
    exact Finset.filter_true_of_mem inc
  obtain ⟨p,hp⟩ := gen U (Finset.Subset.refl _)
  rw [eq] at hp
  exact ⟨p,hp⟩





lemma eflMirror52 {V : RV} {R : RH} (g : rgraph V R) (x : ℕ) (Y : RV) :
    rnbr R x ∩ (V \ Y) = rnbr R x \ Y := by
  have sub := (rnbr_sub g.1.1 x).trans (erase_subset x V)
  ext a
  simp only [mem_inter,mem_sdiff]
  exact ⟨fun v => ⟨v.1,v.2.2⟩,fun v => ⟨v.1,sub v.1,v.2⟩⟩

lemma eflClause52 {V A X : RV} {R G : RH} {F : RF} {γ ρ ε ξ : ℝ}
    (g : rgraph V G) (h : rabs V G R F ρ (10*γ) ξ ε)
    (p : 0 < ρ) (a : A ⊆ X) (z : X ⊆ V)
    (gap : ((X \ A).card:ℝ) ≤ γ*V.card)
    (mem : X ∈ F ∨ ∃ Y ∈ F, X = V \ Y)
    {x : ℕ} (hx : x ∈ rU V G ε) :
    ρ*(A.card-ε*V.card)-11*γ*V.card ≤ (rnbr R x ∩ A).card := by
  let J := rstar V G ε
  have vx := (mem_filter.mp hx).1
  have jj : rgraph V J := rgraph_sub g (filter_subset _ _)
  have rr := rgraph_sub jj h.1
  have typ : ρ*(rnbr J x ∩ X).card-10*γ*V.card ≤ (rnbr R x ∩ X).card := by
    rcases mem with m|⟨Y,y,rfl⟩
    · exact (h.2.1 X m x vx).1.1
    · rw [eflMirror52 jj,eflMirror52 rr]
      exact (h.2.1 Y y x vx).2.1
  have t : (A.card:ℝ)-ε*V.card ≤ (rnbr J x ∩ X).card :=
    (sub_le_sub (Nat.cast_le.mpr (card_le_card a)) le_rfl).trans ((eflDense28 g hx).1 X z)
  have q := (eflInter31 a (rnbr R x)).2
  rw [inter_comm X,inter_comm A] at q
  have u : ((rnbr R x ∩ X).card:ℝ) ≤ (rnbr R x ∩ A).card + ((X \ A).card:ℝ) := by
    have := card_sdiff_add_card_eq_card a
    exact_mod_cast (show (rnbr R x ∩ X).card ≤ (rnbr R x ∩ A).card+(X \ A).card by omega)
  linarith [mul_le_mul_of_nonneg_left t p.le]

def eflMass52 (V U : RV) (R M : RH) (γ ρ ε : ℝ) : Prop :=
  let W := U \ rcover M
  let B := (V \ U) \ rcover M
  ((rcover M ∩ U).card:ℝ) ≤ ε*V.card ∧
  ((U.card:ℝ) ≤ (1-10*ε)*V.card → ((V.card:ℝ)-U.card)/4 ≤ B.card) ∧
  ∀ x ∈ W,
    ρ*(W.card-ε*V.card)-11*γ*V.card ≤ (rnbr R x ∩ W).card ∧
    ρ*(B.card-ε*V.card)-11*γ*V.card ≤ (rnbr R x ∩ B).card

lemma eflSplit52 (Z Y : RV) : (Z \ Y).card + (Y ∩ Z).card = Z.card := by
  rw [inter_comm,card_sdiff_add_card_inter]

lemma eflRaw52 {V S : RV} {H R M : RH} {ξ κ γ ρ ε : ℝ}
    (c : EflScales28 V.card ξ κ γ ρ ε) (g : rmult V H)
    (ab : rabsorb V H M R S ρ ε γ κ ξ 2 ∨
      (rabsorb V H M R S ρ ε γ κ ξ 3 ∧ ¬ rdiff V (rU V (rtwo H) ε) M)) :
    M ⊆ H \ R ∧ rupper V R ρ ξ ∧ eflMass52 V (rU V (rtwo H) ε) R M γ ρ ε := by
  let U := rU V (rtwo H) ε
  let W := U \ rcover M
  let B := (V \ U) \ rcover M
  have sv : U ⊆ V := filter_subset _ _
  have n0 := eflNorm51 c
  have l := mul_le_mul_of_nonneg_right n0.2.2.2.1 c.np.le
  have b0 : (B.card:ℝ)+ (rcover M ∩ (V \ U)).card = (V.card:ℝ)-U.card := by
    rw [eq_sub_iff_add_eq]
    unfold B
    exact_mod_cast (show ((V \ U) \ rcover M).card + (rcover M ∩ (V \ U)).card + U.card = V.card by rw [eflSplit52,card_sdiff_add_card_eq_card sv])
  have no (X : RV) : (((X \ (X \ rcover M)).card):ℝ) ≤ (rcover M).card := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨hx,a⟩ := mem_sdiff.mp hx
    by_contra hn
    exact a (mem_sdiff.mpr ⟨hx,hn⟩)
  have gg := rtwo_graph g
  rcases ab with ⟨m,F,sf,uf,_,h,o⟩|⟨⟨m,F,sf,uf,_,h,o⟩,nd⟩
  · have k : ((rcover M).card:ℝ) ≤ γ*V.card := by simpa using o
    refine ⟨m,eflRegular28 gg h c.pp,?_,?_,?_⟩
    · exact (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (k.trans l)
    · intro sl
      change (U.card:ℝ) ≤ (1-10*ε)*V.card at sl
      have t : ((rcover M ∩ (V \ U)).card:ℝ) ≤ (rcover M).card := Nat.cast_le.mpr (card_le_card inter_subset_left)
      change ((V.card:ℝ)-U.card)/4 ≤ B.card
      linarith [mul_pos c.ep c.np]
    · intro x hx
      have xu : x ∈ U := (mem_sdiff.mp hx).1
      exact ⟨eflClause52 gg h c.pp sdiff_subset sv ((no U).trans k) (Or.inl uf) xu,
        eflClause52 gg h c.pp sdiff_subset sdiff_subset ((no (V \ U)).trans k) (Or.inr ⟨U,uf,rfl⟩) xu⟩
  · have k : ((rcover M ∩ U).card:ℝ) ≤ ε*V.card ∧ U ∪ rcover M ∈ F ∧ W ∈ F := by
      simpa [U,W] using o
    refine ⟨m,eflRegular28 gg h c.pp,k.1,?_,?_⟩
    · intro sl
      change (U.card:ℝ) ≤ (1-10*ε)*V.card at sl
      have a : 2 ≤ (V \ U).card := by
        have z : ((V \ U).card:ℝ) + U.card = V.card := by exact_mod_cast card_sdiff_add_card_eq_card sv
        have b := mul_le_mul_of_nonneg_right c.kg c.np.le
        exact_mod_cast (show (2:ℝ) ≤ (V \ U).card by linarith [n0.1])
      have t : 4*(rcover M ∩ (V \ U)).card < 3*(V \ U).card := lt_of_not_ge (fun j => nd ⟨a,j⟩)
      have d : ((V.card:ℝ)-U.card) ≤ 4*B.card := by
        rw [sub_le_iff_le_add]
        have a1 := eflSplit52 (V \ U) (rcover M)
        have a2 := card_sdiff_add_card_eq_card sv
        exact_mod_cast (show V.card ≤ 4*((V \ U) \ rcover M).card + U.card by omega)
      change ((V.card:ℝ)-U.card)/4 ≤ B.card
      linarith
    · intro x hx
      have xu : x ∈ U := (mem_sdiff.mp hx).1
      have gap (X : RV) : ((X \ X).card:ℝ) ≤ γ*V.card := by simpa using (mul_pos c.gp c.np).le
      have eq : B = V \ (U ∪ rcover M) := by ext; simp [B];tauto
      exact ⟨eflClause52 gg h c.pp (Subset.refl W) (sdiff_subset.trans sv) (gap W) (Or.inl k.2.2) xu,
        eflClause52 gg h c.pp (Subset.refl B) (sdiff_subset.trans sdiff_subset) (gap B)
          (Or.inr ⟨_,k.2.1,eq⟩) xu⟩



lemma eflAmple52 {V U S : RV} {R M : RH} {ξ κ γ ρ ε : ℝ} {k : ℕ}
    (c : EflScales28 V.card ξ κ γ ρ ε) (h : eflMass52 V U R M γ ρ ε)
    (lk : (k:ℝ) ≤ γ*V.card) (su : S ⊆ U)
    (sl : (1-10*ε)*V.card < U.card → (γ+ε)*V.card < S.card)
    (l : V.card < 100*(U \ rcover M).card) :
    eflLarge51 V U S R M k ((1-10*ε)*V.card) γ ρ := by
  let W := U \ rcover M
  let B := (V \ U) \ rcover M
  have u : (V.card:ℝ) < 100*W.card := by exact_mod_cast l
  have n0 := eflNorm51 c
  have e := mul_le_mul_of_nonneg_right c.ex c.np.le
  have a := mul_le_mul_of_nonneg_right c.ge c.np.le
  have t := mul_le_mul_of_nonneg_right c.gr c.np.le
  have s := mul_le_mul_of_nonneg_right c.kg c.np.le
  have w : γ*V.card/200 ≤ W.card := by linarith [c.np]
  have w' : k < W.card := by exact_mod_cast (show (k:ℝ) < W.card by linarith [c.np])
  refine ⟨w,w',?_,?_,?_⟩
  · intro x hx
    apply le_trans _ (h.2.2 x hx).1
    change 3*ρ*W.card/4+k+1 ≤ ρ*(W.card-ε*V.card)-11*γ*V.card
    linarith [n0.1,mul_le_mul_of_nonneg_left e c.pp.le,mul_lt_mul_of_pos_left u c.pp,mul_pos c.pp c.np]
  · intro r x hx
    have lo : ε*V.card ≤ (B.card:ℝ)-ε*V.card := by
      have m : ((V.card:ℝ)-U.card)/4 ≤ B.card := h.2.1 r
      linarith [mul_pos c.ep c.np]
    apply Nat.cast_lt (α:=ℝ) |>.mp
    apply lt_of_lt_of_le _ (h.2.2 x hx).2
    change (k:ℝ) < ρ*(B.card-ε*V.card)-11*γ*V.card
    linarith [mul_le_mul_of_nonneg_left lo c.pp.le,mul_le_mul_of_nonneg_right c.gpE c.np.le,
      mul_pos (mul_pos c.pp c.ep) c.np]
  · intro r
    have eq : S ∩ W = S \ rcover M := by
      ext x
      simp only [W,mem_inter,mem_sdiff]
      exact ⟨fun v => ⟨v.1,v.2.2⟩,fun v => ⟨v.1,su v.1,v.2⟩⟩
    rw [eq]
    have z : ((S \ rcover M).card:ℝ)+(rcover M ∩ S).card = S.card := by exact_mod_cast eflSplit52 S (rcover M)
    have z' : ((rcover M ∩ S).card:ℝ) ≤ ε*V.card :=
      (Nat.cast_le.mpr (card_le_card (inter_subset_inter (Subset.refl _) su))).trans h.1
    exact Nat.cast_lt.mp (show (k:ℝ) < (S \ rcover M).card by linarith [sl r])

theorem prove_claim_52 : claim_52 := by
  refine ⟨rTiny,rTinyValid,?_⟩
  intro N n ξ κ γ ρ ε p k V H R S M h U s sk sort P pk _
  obtain ⟨lk,⟨vn,g⟩,r,su,sl,_,ab⟩ := h
  subst n
  have c := eflScales28 p
  apply eflMany51 c (rgraph_sub (rtwo_graph g.1) r) pk sk (filter_subset _ _)
  intro i hi le
  obtain ⟨_,up,cl⟩ := eflRaw52 c g.1 (ab i hi)
  exact ⟨up,eflAmple52 c cl lk su sl (lt_of_not_ge fun l => (not_lt_of_ge le) ((sort i hi).mpr l))⟩

lemma eflLittle52 {V U : RV} {R M : RH} {ξ κ γ ρ ε : ℝ} {k s : ℕ} {L : RM}
    (c : EflScales28 V.card ξ κ γ ρ ε) (h : eflMass52 V U R M γ ρ ε)
    (lk : (k:ℝ) ≤ γ*V.card) (su : U ⊆ V) (g : rgraph V R) (up : rupper V R ρ ξ)
    (pk : rpack R s L) (sk : s ≤ k) (l : 100*(U \ rcover M).card ≤ V.card) :
    ∃ J ⊆ R \ runion s L, rmatch J ∧ J ⊆ rind R (V \ rcover M) ∧ U \ rcover M ⊆ rcover J := by
  let W := U \ rcover M
  let B := (V \ U) \ rcover M
  have u : 100*(W.card:ℝ) ≤ V.card := by exact_mod_cast l
  have w : (W.card:ℝ)+(rcover M ∩ U).card = U.card := by exact_mod_cast eflSplit52 U (rcover M)
  have e := mul_le_mul_of_nonneg_right c.ex c.np.le
  have z : (U.card:ℝ) ≤ (1-10*ε)*V.card := by linarith [h.1,c.np]
  have low : (V.card:ℝ)/5 ≤ (B.card:ℝ)-ε*V.card := by
    have b : ((V.card:ℝ)-U.card)/4 ≤ B.card := h.2.1 z
    linarith [h.1,c.np]
  have lp : ξ ≤ ρ/100 := by linarith [c.xk,c.kg,c.gr,c.pp]
  have cap : (ρ+ξ)*W.card ≤ ρ*V.card/10 := by
    linarith [mul_le_mul_of_nonneg_left u c.pp.le,mul_le_mul_of_nonneg_right lp (Nat.cast_nonneg (α:=ℝ) W.card),
      mul_pos c.pp c.np]
  have cap' : ξ*V.card ≤ ρ*V.card/10 := by linarith [mul_le_mul_of_nonneg_right lp c.np.le,mul_pos c.pp c.np]
  apply eflSaturate28 g su pk up (add_pos c.pp c.xp) cap cap'
  intro x hx
  apply le_trans _ (h.2.2 x hx).2
  change ρ*V.card/10+s ≤ ρ*(B.card-ε*V.card)-11*γ*V.card
  have sk' : (s:ℝ) ≤ k := by exact_mod_cast sk
  linarith [mul_le_mul_of_nonneg_left low c.pp.le,mul_le_mul_of_nonneg_right c.gr c.np.le,mul_pos c.pp c.np]



lemma eflBuild52 {R : RH} {k : ℕ} {Q : ℕ → ℕ → RH → Prop}
    (step : ∀ i < k, ∀ L, rpack R i L → ∀ D : RV, D.card ≤ k →
      ∃ v ∉ D, ∃ J ⊆ R \ runion i L, rmatch J ∧ Q i v J) :
    ∃ (L : RM) (u : ℕ → ℕ), rpack R k L ∧
      (∀ i < k, ∀ j < k, i ≠ j → u i ≠ u j) ∧ (∀ i < k, Q i (u i) (L i)) := by
  induction k with
  | zero => exact ⟨fun _ => ∅,fun _ => 0,⟨by simp,by simp⟩,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨L,u,pk,inj,hq⟩ := ih (fun i hi P p D l => step i (by omega) P p D (by omega))
    have dc : ((range k).image u).card ≤ k+1 := card_image_le.trans (by rw [card_range];omega)
    obtain ⟨v,fresh,J,sj,mj,hj⟩ := step k (by omega) L pk _ dc
    obtain ⟨M,pm,eq,mk⟩ := eflExtend28 pk sj mj
    let w := fun i => if i=k then v else u i
    have ew : ∀ i < k, w i = u i := fun i hi => if_neg hi.ne
    have ek : w k = v := if_pos rfl
    have ne : ∀ i < k, v ≠ u i := fun i hi e => fresh (mem_image.mpr ⟨i,mem_range.mpr hi,e.symm⟩)
    refine ⟨M,w,pm,?_,?_⟩
    · intro i hi j hj d
      by_cases e : i = k
      · subst i
        rw [ek,ew j (by omega)]
        exact ne j (by omega)
      rw [ew i (by omega)]
      by_cases e' : j = k
      · subst j
        rw [ek];exact (ne i (by omega)).symm
      rw [ew j (by omega)]
      exact inj i (by omega) j (by omega) d
    · intro i hi
      by_cases e : i = k
      · subst i;rw [mk,ek];exact hj
      rw [eq i (by omega),ew i (by omega)]
      exact hq _ (by omega)

theorem prove_claim_32 : claim_32 := by
  refine ⟨rTiny,rTinyValid,?_⟩
  intro N n ξ κ γ ρ ε p k V H R S M h
  obtain ⟨lk,⟨vn,g⟩,r,su,sl,m,ab⟩ := h
  subst n
  let U := rU V (rtwo H) ε
  let b := (1-10*ε)*V.card
  have sv : U ⊆ V := filter_subset _ _
  have c := eflScales28 p
  have rg := rgraph_sub (rtwo_graph g.1) r
  let Q := fun i v J =>
    let W := U \ rcover (M i)
    J ⊆ rind R (V \ rcover (M i)) ∧
    (W ⊆ rcover J ∨ (W \ {v} ⊆ rcover J ∧ b < U.card ∧ v ∈ S))
  have step : ∀ i < k, ∀ L, rpack R i L → ∀ D : RV, D.card ≤ k →
      ∃ v ∉ D, ∃ J ⊆ R \ runion i L, rmatch J ∧ Q i v J := by
    intro i hi L pk D dc
    obtain ⟨_,up,cl⟩ := eflRaw52 c g.1 (ab i hi)
    rcases le_or_gt (100*(U \ rcover (M i)).card) V.card with l|l
    · obtain ⟨J,sj,mj,z⟩ := eflLittle52 c cl lk sv rg up pk hi.le l
      have fresh : D.sup id + 1 ∉ D := by
        intro hd
        have z : D.sup id + 1 ≤ D.sup id := Finset.le_sup (f:=id) hd
        omega
      exact ⟨_,fresh,J,sj,mj,z.1,Or.inl z.2⟩
    · have a := eflAmple52 c cl lk su sl l
      obtain ⟨v,vf,J,sj,mj,_,j,t,y,q⟩ := eflOne51 c rg up pk hi.le dc sv a
      refine ⟨v,vf,J,sj,mj,j,?_⟩
      rcases le_or_gt (U.card:ℝ) b with e|e
      · exact Or.inl (y e)
      · exact Or.inr ⟨t,e,q e⟩
  obtain ⟨L,u,pk,inj,co⟩ := eflBuild52 step
  exact eflDone51 (u:=u) m (r.trans (filter_subset _ _)) (fun i hi => (eflRaw52 c g.1 (ab i hi)).1)
    pk (fun i hi => (co i hi).1) (fun i hi j hj ne _ _ => inj i hi j hj ne) (fun i hi => (co i hi).2)


lemma eflPad55 {n : ℕ} (h : rEFLi n) : rEFLii n := by
  intro A ha hc
  let f := Nat.pair 0
  let g := fun i => Nat.pair (i+1)
  let B := fun i => (A i).image f ∪ (range (n-(A i).card)).image (g i)
  have fi : Function.Injective f := by intro x y e;simpa [f] using congrArg Nat.unpair e
  have gi (i : ℕ) : Function.Injective (g i) := by
    intro x y e;simpa [g] using congrArg Nat.unpair e
  have dj (i j : ℕ) : Disjoint ((A i).image f) ((range (n-(A j).card)).image (g j)) := by
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    obtain ⟨y,_,e⟩ := mem_image.mp hw
    simpa [f,g] using congrArg Nat.unpair e
  have cc (i : ℕ) (hi : i < n) : (B i).card = n := by
    unfold B
    rw [card_union_of_disjoint (dj i i),card_image_of_injective _ fi,card_image_of_injective _ (gi i),
      card_range,Nat.add_sub_of_le (hc i hi)]
  have hb : rinter n B := by
    intro i hi j hj ne
    have hs : B i ∩ B j ⊆ (A i ∩ A j).image f := by
      intro v hv
      obtain ⟨hi',hj'⟩ := mem_inter.mp hv
      rcases mem_union.mp hi' with hv|hv <;> rcases mem_union.mp hj' with hw|hw
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
        obtain ⟨y,hy,e⟩ := mem_image.mp hw
        exact mem_image_of_mem f (mem_inter.mpr ⟨hx,fi e ▸ hy⟩)
      · exact False.elim (disjoint_left.mp (dj _ _) hv hw)
      · exact False.elim (disjoint_left.mp (dj _ _) hw hv)
      · obtain ⟨x,_,rfl⟩ := mem_image.mp hv
        obtain ⟨y,_,e⟩ := mem_image.mp hw
        have k := congrArg Nat.unpair e
        simp [g] at k
        exact False.elim (ne k.1.symm)
    exact (card_le_card hs).trans (card_image_le.trans (ha i hi j hj ne))
  obtain ⟨c,he⟩ := h B hb cc
  refine ⟨c ∘ f,fun i hi => ?_⟩
  have sub : (A i).image f ⊆ B i := subset_union_left
  have inj : Set.InjOn c (↑(B i) : Set ℕ) := by
    apply injOn_of_card_image_eq
    rw [he i hi,card_range,cc i hi]
  constructor
  · rw [← image_image,← he i hi]
    exact image_subset_image sub
  · exact fun x hx y hy e => fi (inj (sub (mem_image_of_mem f hx)) (sub (mem_image_of_mem f hy)) e)

lemma eflBack55 {n : ℕ} (h : rEFLii n) : rEFLi n := by
  intro A ha hb
  obtain ⟨c,hc⟩ := h A ha (fun i hi => (hb i hi).le)
  refine ⟨c,fun i hi => eq_of_subset_of_card_le (hc i hi).1 ?_⟩
  rw [card_range,card_image_of_injOn (hc i hi).2,hb i hi]

lemma eflSmall55 {α : Type} [DecidableEq α] (X : Finset α) :
    ∃ f : α → ℕ, Set.InjOn f (↑X : Set α) ∧ ∀ a ∈ X, f a < X.card := by
  let F := Fintype.equivFin (↥X)
  let f := fun a => if ha : a ∈ X then (F ⟨a,ha⟩).val else 0
  refine ⟨f,?_,?_⟩
  · intro a ha b hb e
    change a ∈ X at ha
    change b ∈ X at hb
    simp only [f,dif_pos ha,dif_pos hb] at e
    exact congrArg Subtype.val (F.injective (Fin.ext e))
  · intro a ha
    simp only [f,dif_pos ha]
    simpa using (F ⟨a,ha⟩).isLt

lemma eflStars55 {V : RV} {H : RH} (h : rlin V H) {v : ℕ} (hv : v ∈ V) :
    (H.filter fun e => v ∈ e.1).card ≤ V.card := by
  let T := H.filter fun e => v ∈ e.1
  have sel (e : RE) (he : e ∈ T) : ∃ x ∈ e.1, x = v → e.1 = {v} := by
    by_cases h1 : e.1 = {v}
    · exact ⟨v,(mem_filter.mp he).2,fun _ => h1⟩
    · have h2 : 1 < e.1.card := by
        by_contra! h2
        have ss := singleton_subset_iff.mpr (mem_filter.mp he).2
        exact h1 (eq_of_subset_of_card_le ss (by simpa using h2)).symm
      obtain ⟨x,hx,ne⟩ := exists_mem_ne h2 v
      exact ⟨x,hx,fun e => (ne e).elim⟩
  choose! s hs he using sel
  have hi : Set.InjOn s (↑T : Set RE) := by
    intro e a g b eq
    obtain ⟨ae,av⟩ := mem_filter.mp a
    obtain ⟨bg,bv⟩ := mem_filter.mp b
    by_cases hn : s e = v
    · exact h.2 ae bg ((he e a hn).trans (he g b (eq.symm.trans hn)).symm)
    by_contra hne
    have le := h.1.2 _ ae _ bg hne
    have hh : 1 < (e.1 ∩ g.1).card := Finset.one_lt_card.mpr
      ⟨s e,mem_inter.mpr ⟨hs e a,eq.symm ▸ hs g b⟩,v,mem_inter.mpr ⟨av,bv⟩,hn⟩
    omega
  have sub : T.image s ⊆ V := by
    intro x hx
    obtain ⟨e,a,rfl⟩ := mem_image.mp hx
    exact h.1.1 _ (mem_filter.mp a).1 (hs e a)
  simpa only [card_image_of_injOn hi] using card_le_card sub


lemma eflIndexV55 (V : RV) :
    ∃ p : ℕ → ℕ, Set.InjOn p (↑(range V.card) : Set ℕ) ∧ (range V.card).image p = V := by
  let F : (↥V) ≃ Fin V.card := Fintype.equivFinOfCardEq (by simp)
  let p := fun i => if h : i < V.card then (F.symm ⟨i,h⟩).val else 0
  have inj : Set.InjOn p (↑(range V.card) : Set ℕ) := by
    intro i hi j hj e
    simp only [p,dif_pos (mem_range.mp hi),dif_pos (mem_range.mp hj)] at e
    exact congrArg Fin.val (F.symm.injective (Subtype.ext e))
  refine ⟨p,inj,eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    simp only [p,dif_pos (mem_range.mp hi)]
    exact (F.symm _).property
  · rw [card_image_of_injOn inj,card_range]

lemma eflStarInter55 {V : RV} {H : RH} (h : rlin V H) {x y : ℕ} (hxy : x ≠ y) :
    ((H.filter fun e => x ∈ e.1) ∩ (H.filter fun e => y ∈ e.1)).card ≤ 1 := by
  apply card_le_one.mpr
  intro e he g hg
  obtain ⟨a,b⟩ := mem_inter.mp he
  obtain ⟨p,q⟩ := mem_inter.mp hg
  by_contra ne
  have hu := h.1.2 _ (mem_filter.mp a).1 _ (mem_filter.mp p).1 ne
  exact (not_lt_of_ge hu) (Finset.one_lt_card.mpr
    ⟨x,mem_inter.mpr ⟨(mem_filter.mp a).2,(mem_filter.mp p).2⟩,y,
     mem_inter.mpr ⟨(mem_filter.mp b).2,(mem_filter.mp q).2⟩,hxy⟩)

lemma eflToHyper55 {n : ℕ} (hn0 : 0 < n) (h : rEFLii n) : rEFLiii n := by
  rintro V G ⟨rfl,hg⟩
  obtain ⟨p,hp,hv⟩ := eflIndexV55 V
  obtain ⟨f,hf,_⟩ := eflSmall55 G
  let T := fun v => G.filter fun e => v ∈ e.1
  let A := fun i => (T (p i)).image f
  have ha : rinter V.card A := by
    intro i hi j hj ne
    have nxy : p i ≠ p j := fun e => ne (hp (mem_range.mpr hi) (mem_range.mpr hj) e)
    have sub : A i ∩ A j ⊆ (T (p i) ∩ T (p j)).image f := by
      intro v h0
      obtain ⟨hu,hw⟩ := mem_inter.mp h0
      obtain ⟨e,he,rfl⟩ := mem_image.mp hu
      obtain ⟨g,hg,e1⟩ := mem_image.mp hw
      have eq : g = e := hf (mem_filter.mp hg).1 (mem_filter.mp he).1 e1
      exact mem_image_of_mem f (mem_inter.mpr ⟨he,eq ▸ hg⟩)
    exact (card_le_card sub).trans (card_image_le.trans (eflStarInter55 hg nxy))
  have hsize (i : ℕ) (hi : i < V.card) : (A i).card ≤ V.card := by
    have mem : p i ∈ V := by
      have u := mem_image_of_mem p (mem_range.mpr hi)
      rwa [hv] at u
    exact card_image_le.trans (eflStars55 hg mem)
  obtain ⟨c,hc⟩ := h A ha hsize
  let q : RC := fun e => if c (f e) < V.card then c (f e) else 0
  have useC (i : ℕ) (hi : i < V.card) (e : RE) (he : e ∈ G) (hx : p i ∈ e.1) :
      f e ∈ A i ∧ q e = c (f e) := by
    have hu : f e ∈ A i := mem_image_of_mem _ (mem_filter.mpr ⟨he,hx⟩)
    exact ⟨hu,if_pos (mem_range.mp ((hc i hi).1 (mem_image_of_mem c hu)))⟩
  refine ⟨q,?_,?_⟩
  · intro k e he g hg' ne
    obtain ⟨he,hke⟩ := mem_filter.mp he
    obtain ⟨hg',hkg⟩ := mem_filter.mp hg'
    apply disjoint_left.mpr
    intro x hx hy
    have mx := hg.1.1 _ he hx
    rw [← hv] at mx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp mx
    obtain ⟨a,ea⟩ := useC i (mem_range.mp hi) e he hx
    obtain ⟨b,eb⟩ := useC i (mem_range.mp hi) g hg' hy
    exact ne (hf he hg' ((hc i (mem_range.mp hi)).2 a b (by rw [← ea,← eb,hke,hkg])))
  · have hn : 0 < V.card := by assumption
    have sub : G.image q ⊆ range V.card := by
      intro i hi
      obtain ⟨e,_,rfl⟩ := mem_image.mp hi
      apply mem_range.mpr
      unfold q
      split <;> assumption
    exact_mod_cast (show (G.image q).card ≤ V.card by simpa using card_le_card sub)


lemma eflExtend55 {S A : RV} {n : ℕ} {c : ℕ → ℕ} (hc : A.card ≤ n)
    (hs : (A ∩ S).image c ⊆ range n) (hi : Set.InjOn c (↑(A ∩ S) : Set ℕ)) :
    ∃ f : ℕ → ℕ, (A.image f ⊆ range n) ∧ Set.InjOn f (↑A : Set ℕ) ∧
    ∀ x ∈ A ∩ S, f x = c x := by
  let U := A \ S
  let B := range n \ (A ∩ S).image c
  have k : U.card ≤ B.card := by
    have eq := card_sdiff_add_card_inter A S
    simp only [U,B,card_sdiff_of_subset hs,card_range,card_image_of_injOn hi]
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (↥U) ≤ Fintype.card (↥B) by simpa using k)
  let f := fun x => if hx : x ∈ U then (g ⟨x,hx⟩).val else c x
  have priv (x : ℕ) (hx : x ∈ U) : f x ∈ B := by
    simp only [f,dif_pos hx]
    exact (g ⟨x,hx⟩).property
  have agree (x : ℕ) (hx : x ∈ A ∩ S) : f x = c x :=
    dif_neg (fun u => (mem_sdiff.mp u).2 (mem_inter.mp hx).2)
  have shared (x : ℕ) (hx : x ∈ A) (hu : x ∉ U) : x ∈ A ∩ S :=
    mem_inter.mpr ⟨hx,Classical.byContradiction fun w => hu (mem_sdiff.mpr ⟨hx,w⟩)⟩
  refine ⟨f,?_,?_,agree⟩
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    by_cases u : x ∈ U
    · exact (mem_sdiff.mp (priv x u)).1
    · rw [agree x (shared x hx u)]
      exact hs (mem_image_of_mem c (shared x hx u))
  · intro x hx y hy eq
    by_cases u : x ∈ U <;> by_cases v : y ∈ U
    · simp only [f,dif_pos u,dif_pos v] at eq
      exact congrArg Subtype.val (g.injective (Subtype.ext eq))
    · rw [agree y (shared y hy v)] at eq
      exact False.elim ((mem_sdiff.mp (priv x u)).2 (eq.symm ▸ mem_image_of_mem c (shared y hy v)))
    · rw [agree x (shared x hx u)] at eq
      exact False.elim ((mem_sdiff.mp (priv y v)).2 (eq ▸ mem_image_of_mem c (shared x hx u)))
    · rw [agree x (shared x hx u),agree y (shared y hy v)] at eq
      exact hi (shared x hx u) (shared y hy v) eq

def eflDual55 (n : ℕ) (A : ℕ → RV) (x : ℕ) : RE :=
  ((range n).filter fun i => x ∈ A i,0)
def eflShared55 (n : ℕ) (A : ℕ → RV) : RV :=
  ((range n).biUnion A).filter fun x => 1 < (eflDual55 n A x).1.card

lemma eflInter55 {n : ℕ} {A : ℕ → RV} (ha : rinter n A) {x y : ℕ} (hne : x ≠ y) :
    ((eflDual55 n A x).1 ∩ (eflDual55 n A y).1).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨i1,i2⟩ := mem_inter.mp hi
  obtain ⟨j1,j2⟩ := mem_inter.mp hj
  by_contra h
  apply not_lt_of_ge (ha i (mem_range.mp (mem_filter.mp i1).1) j (mem_range.mp (mem_filter.mp j1).1) h)
  exact one_lt_card.mpr ⟨x,mem_inter.mpr ⟨(mem_filter.mp i1).2,(mem_filter.mp j1).2⟩,
    y,mem_inter.mpr ⟨(mem_filter.mp i2).2,(mem_filter.mp j2).2⟩,hne⟩

lemma eflDualColor55 {n : ℕ} (h : rEFLiii n) (A : ℕ → RV) (ha : rinter n A) :
    ∃ c : ℕ → ℕ, ∀ i < n,
    ((A i ∩ eflShared55 n A).image c ⊆ range n) ∧
    Set.InjOn c (↑(A i ∩ eflShared55 n A) : Set ℕ) := by
  let S := eflShared55 n A
  let e := eflDual55 n A
  let H := S.image e
  have baseH : rbase n (range n) H := by
    refine ⟨card_range _,⟨⟨?_,?_⟩,?_⟩⟩
    · intro u hu
      obtain ⟨x,_,rfl⟩ := mem_image.mp hu
      exact filter_subset _ _
    · intro u hu v hv ne
      obtain ⟨x,_,rfl⟩ := mem_image.mp hu
      obtain ⟨y,_,rfl⟩ := mem_image.mp hv
      exact eflInter55 ha (fun ex => ne (congrArg e ex))
    · intro u hu v hv eq
      obtain ⟨x,_,rfl⟩ := mem_image.mp hu
      obtain ⟨y,_,rfl⟩ := mem_image.mp hv
      exact Prod.ext eq rfl
  obtain ⟨p,gp,cp⟩ := h _ _ baseH
  have count : (H.image p).card ≤ n := by exact_mod_cast cp
  obtain ⟨f,hf,hk⟩ := eflSmall55 (H.image p)
  refine ⟨fun x => f (p (e x)),fun i hi => ?_⟩
  constructor
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr ((hk _ (mem_image_of_mem p
      (mem_image_of_mem e (mem_inter.mp hx).2))).trans_le count)
  · intro x hx y hy eq
    obtain ⟨hX,hx⟩ := mem_inter.mp hx
    obtain ⟨hY,hy⟩ := mem_inter.mp hy
    have u : e x ∈ H := mem_image_of_mem e hx
    have v : e y ∈ H := mem_image_of_mem e hy
    have same : p (e x) = p (e y) := hf (mem_image_of_mem p u) (mem_image_of_mem p v) eq
    by_contra ne
    have diff : e x ≠ e y := by
      intro ht
      have big : 1 < (e x).1.card := (mem_filter.mp hx).2
      have small : ((e x).1 ∩ (e y).1).card ≤ 1 := eflInter55 ha ne
      rw [← ht,inter_self] at small
      omega
    have sep := gp _ (e x) (mem_filter.mpr ⟨u,same⟩) (e y) (mem_filter.mpr ⟨v,rfl⟩) diff
    exact disjoint_left.mp sep (mem_filter.mpr ⟨mem_range.mpr hi,hX⟩) (mem_filter.mpr ⟨mem_range.mpr hi,hY⟩)


lemma eflFromHyper55 {n : ℕ} (h : rEFLiii n) : rEFLii n := by
  intro A ha hb
  let S := eflShared55 n A
  obtain ⟨c,hc⟩ := eflDualColor55 h A ha
  have extension (i : ℕ) (hi : i < n) : ∃ f : ℕ → ℕ,
      ((A i).image f ⊆ range n) ∧ Set.InjOn f (↑(A i) : Set ℕ) ∧
      ∀ x ∈ A i ∩ S, f x = c x :=
    eflExtend55 (hb i hi) (hc i hi).1 (hc i hi).2
  choose! f hf using extension
  let I := fun x => (eflDual55 n A x).1
  let q := fun x => if h : (I x).Nonempty then f ((I x).min' h) x else 0
  have eq (i : ℕ) (hi : i < n) (x : ℕ) (hx : x ∈ A i) : q x = f i x := by
    have u : i ∈ I x := mem_filter.mpr ⟨mem_range.mpr hi,hx⟩
    have ne : (I x).Nonempty := ⟨i,u⟩
    simp only [q,dif_pos ne]
    let j := (I x).min' ne
    have v : j ∈ I x := min'_mem _ _
    by_cases e : j = i
    · exact congrArg (fun t => f t x) e
    have sx : x ∈ S := mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_range.mpr hi,hx⟩,
      Finset.one_lt_card.mpr ⟨j,v,i,u,e⟩⟩
    obtain ⟨vj,xj⟩ := mem_filter.mp v
    exact ((hf j (mem_range.mp vj)).2.2 x (mem_inter.mpr ⟨xj,sx⟩)).trans
      ((hf i hi).2.2 x (mem_inter.mpr ⟨hx,sx⟩)).symm
  refine ⟨q,fun i hi => ?_⟩
  constructor
  · intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    rw [eq i hi x hx]
    exact (hf i hi).1 (mem_image_of_mem _ hx)
  · intro x hx y hy e
    rw [eq i hi x hx,eq i hi y hy] at e
    exact (hf i hi).2.1 hx hy e

theorem prove_claim_55 : claim_55 := by
  intro n hn
  exact ⟨⟨eflPad55,eflBack55⟩,⟨eflToHyper55 hn,eflFromHyper55⟩⟩



lemma eflUpper57 {V : RV} {G : RH} (h : rgraph V G) (hn : 0 < V.card) : rcol G V.card := by
  let f := Fintype.equivFin (↥V)
  let j := fun v : ℕ => if hv : v ∈ V then (f ⟨v,hv⟩).val else 0
  let c : RC := fun e => (∑ v ∈ e.1, j v) % V.card
  refine ⟨c,?_,?_⟩
  · intro k e he g hg hne
    obtain ⟨he,ce⟩ := mem_filter.mp he
    obtain ⟨hg,cg⟩ := mem_filter.mp hg
    apply disjoint_left.mpr
    intro v hv hv'
    have ec := h.2 e he
    have gc := h.2 g hg
    obtain ⟨x,hx,hxv⟩ := Finset.exists_mem_ne (show 1 < e.1.card by omega) v
    obtain ⟨y,hy,hyv⟩ := Finset.exists_mem_ne (show 1 < g.1.card by omega) v
    have hi := rtwo_mem ec hv hx hxv.symm
    have hj := rtwo_mem gc hv' hy hyv.symm
    have eq : c e = c g := ce.trans cg.symm
    change (∑ a ∈ e.1, j a) % V.card = (∑ a ∈ g.1, j a) % V.card at eq
    rw [hi,hj,sum_pair hxv.symm,sum_pair hyv.symm] at eq
    have mx : x ∈ V := h.1.1.1 e he hx
    have my : y ∈ V := h.1.1.1 g hg hy
    have kx : j x < V.card := by simp only [j,dif_pos mx];simpa using (f ⟨x,mx⟩).isLt
    have ky : j y < V.card := by simp only [j,dif_pos my];simpa using (f ⟨y,my⟩).isLt
    have exy : j x = j y :=
      (Nat.ModEq.add_left_cancel' (j v) (show j v + j x ≡ j v + j y [MOD V.card] from eq)).eq_of_lt_of_lt kx ky
    simp only [j,dif_pos mx,dif_pos my] at exy
    have xy : x = y := congrArg Subtype.val (f.injective (Fin.ext exy))
    exact hne (h.1.2 he hg (by simpa [hi,hj,xy]))
  · have hsub : G.image c ⊆ range V.card := by
      intro i hi
      obtain ⟨e,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (Nat.mod_lt _ hn)
    exact_mod_cast (show (G.image c).card ≤ V.card by simpa using card_le_card hsub)

lemma eflCount57 {V : RV} {G : RH} (h : rclique V G) :
    G.card = V.card.choose 2 := by
  have heq : G.image Prod.fst = V.powersetCard 2 := by
    ext S
    constructor
    · intro hS
      obtain ⟨e,he,rfl⟩ := mem_image.mp hS
      exact mem_powersetCard.mpr ⟨h.1.1.1.1 e he,h.1.2 e he⟩
    · intro hs
      obtain ⟨hv,hc⟩ := mem_powersetCard.mp hs
      obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
      obtain ⟨_,e,he,hx,hy⟩ := h.2 x (hv (by simp)) y (hv (by simp)) hxy
      exact mem_image.mpr ⟨e,he,rtwo_mem (h.1.2 e he) hx hy hxy⟩
  rw [← card_powersetCard,← heq,card_image_of_injOn h.1.1.2]

lemma eflLower57 {V : RV} {G : RH} (h : rclique V G) (hn : 1 < V.card) (ho : Odd V.card)
    (c : RC) (hc : rgood G c) : V.card ≤ (G.image c).card := by
  have hlim (i : ℕ) : (rclass G c i).card*2 ≤ V.card-1 := by
    have hs : rcover (rclass G c i) ⊆ V := by
      intro v hv
      obtain ⟨e,he,hv⟩ := mem_biUnion.mp hv
      exact h.1.1.1.1 e (mem_filter.mp he).1 hv
    have sc := card_le_card hs
    rw [rfinCover (hc i)] at sc
    have eq : (∑ e ∈ rclass G c i, e.1.card) = ∑ _e ∈ rclass G c i, 2 :=
      sum_congr rfl (fun e he => h.1.2 e (mem_filter.mp he).1)
    rw [eq,sum_const,smul_eq_mul] at sc
    obtain ⟨m,hm⟩ := ho
    omega
  have htot : ∑ i ∈ G.image c, (rclass G c i).card = G.card := by
    simpa only [sum_const,smul_eq_mul,mul_one,rclass] using
      (Finset.sum_fiberwise_of_maps_to (s:=G) (t:=G.image c) (g:=c)
        (fun _ he => mem_image_of_mem c he) (fun _ => (1:ℕ)))
  have eq : V.card*(V.card-1) ≤ (G.image c).card*(V.card-1) := calc
    _ = G.card*2 := by rw [eflCount57 h,mul_comm (V.card.choose 2),r45binom]
    _ = ∑ i ∈ G.image c, (rclass G c i).card*2 := by rw [← sum_mul,htot]
    _ ≤ ∑ _i ∈ G.image c, (V.card-1) := by
      exact sum_le_sum (fun i _ => hlim i)
    _ = _ := by rw [sum_const,smul_eq_mul]
  exact Nat.le_of_mul_le_mul_right eq (by omega)

theorem eflOdd57 {V : RV} {G : RH} (h : rclique V G) (hn : 1 < V.card) (ho : Odd V.card) :
    rchi G V.card := ⟨eflUpper57 h.1 (by omega),eflLower57 h hn ho⟩

lemma eflOddBoundary57 {V : RV} {G : RH} (h : rclique V G) (hn : V.card = 1) :
    rchi G 0 := by
  have hG := eflCount57 h
  rw [hn] at hG
  have hz : G = ∅ := card_eq_zero.mp (by simpa using hG)
  subst G
  exact ⟨⟨fun _ => 0,by simp [rusing,rgood,rclass,rmatch]⟩,fun _ _ => Nat.zero_le _⟩

theorem eflTight57 {V : RV} {G : RH} (h : rclique V G) (ho : Odd V.card) :
    (V.card = 1 ∧ rchi G 0) ∨ (3 ≤ V.card ∧ rchi G V.card) := by
  by_cases hn : V.card = 1
  · exact .inl ⟨hn,eflOddBoundary57 h hn⟩
  · have b : 3 ≤ V.card := by obtain ⟨k,hk⟩ := ho;omega
    exact .inr ⟨b,eflOdd57 h (by omega) ho⟩

theorem oldRefutation57 : ¬ literalBefore57 := by
  intro h
  have gc : rclique {0} ∅ := by simp [rclique,rgraph,rlin,rmult,runif]
  have j := h {0} ∅ gc (by simp)
  have kg : rgood ∅ (fun _ => 0) := by simp [rgood,rclass,rmatch]
  have l := j.2 _ kg
  simp at l


lemma eflPairVol {V : RV} {H : RH} (h : rmult V H) :
    rpairsCov V H = ∑ e ∈ H, e.1.card.choose 2 := by
  let p := fun e : RE => e.1.powersetCard 2
  have hd : Set.PairwiseDisjoint (↑H : Set RE) p := by
    intro e he g hg ne
    apply Finset.disjoint_left.mpr
    intro X hx hx'
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hx
    have hsub : X ⊆ e.1 ∩ g.1 := Finset.subset_inter hs (Finset.mem_powersetCard.mp hx').1
    have := (Finset.card_le_card hsub).trans (h.2 e he g hg ne)
    omega
  have eq : (V.powerset.filter fun S => S.card = 2 ∧ ∃ e ∈ H, S ⊆ e.1) = H.biUnion p := by
    ext S
    simp only [mem_filter,mem_powerset,mem_biUnion,p,mem_powersetCard]
    constructor
    · rintro ⟨_,hc,e,he,hs⟩
      exact ⟨e,he,hs,hc⟩
    · rintro ⟨e,he,hs,hc⟩
      exact ⟨hs.trans (h.1 e he),hc,e,he,hs⟩
  simp only [rpairsCov,eq,Finset.card_biUnion hd,p,Finset.card_powersetCard]

lemma eflChooseReal (x : ℕ) : 2 * (x.choose 2 : ℝ) = (x : ℝ) * (x - 1 : ℝ) := by
  by_cases h : x = 0
  · simp [h]
  have k : 1 ≤ x := by omega
  have he : 2 * (x.choose 2 : ℝ) = (x:ℝ) * ↑(x-1 : ℕ) := by exact_mod_cast r45binom x
  rwa [Nat.cast_sub k,Nat.cast_one] at he

lemma eflLarge {t : ℝ} (ht : 0 < t) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n ∧ 1 ≤ t * Real.sqrt n ∧ 1 ≤ t*n := by
  obtain ⟨N,h⟩ := exists_nat_gt ((1/t)^2)
  refine ⟨N,fun n hn => ?_⟩
  have h1 := h.trans_le (Nat.cast_le.mpr hn)
  have h2 : 0 < (n:ℝ) := lt_of_le_of_lt (sq_nonneg _) h1
  have h3 : 0 < n := by exact_mod_cast h2
  have h4 := Real.sqrt_nonneg (n:ℝ)
  have h5 := Real.sq_sqrt h2.le
  have h6 : 1/t ≤ Real.sqrt n := by nlinarith
  have h7 : 1 ≤ (n:ℝ) := by exact_mod_cast h3
  have h8 : Real.sqrt n ≤ n := by nlinarith
  have h9 : 1 ≤ t * Real.sqrt n := by rw [mul_comm]; exact (div_le_iff₀ ht).mp h6
  exact ⟨h3,h9,h9.trans (mul_le_mul_of_nonneg_left h8 ht.le)⟩

lemma eflNearChoose {t : ℝ} (ht : 0 < t) (hb : t ≤ 1/10)
    {n x : ℕ} (hn : 1 ≤ t*Real.sqrt n)
    (hx : rnear x (Real.sqrt n) (t*Real.sqrt n)) :
    (1-3*t)*n ≤ 2 * (x.choose 2 : ℝ) ∧ 2 * (x.choose 2 : ℝ) ≤ (1+3*t)*n := by
  obtain ⟨hi,hj⟩ := hx
  have h0 := Real.sqrt_nonneg (n:ℝ)
  have h1 : 0 ≤ 1-2*t := by linarith
  have h2 : (1-t)*Real.sqrt n ≤ x := by linarith
  have h3 : (1-2*t)*Real.sqrt n ≤ x-1 := by linarith
  have h4 : (x:ℝ) ≤ (1+t)*Real.sqrt n := by linarith
  rw [eflChooseReal]
  constructor
  · calc
      _ ≤ ((1-t)*(1-2*t))*n := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = ((1-t)*Real.sqrt n)*((1-2*t)*Real.sqrt n) := by
        rw [mul_mul_mul_comm (1-t) (Real.sqrt n),Real.mul_self_sqrt (by positivity)]
      _ ≤ _ := mul_le_mul h2 h3 (by positivity) (by positivity)
  · calc
      _ ≤ (x:ℝ)*x := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ ((1+t)*Real.sqrt n)*((1+t)*Real.sqrt n) := by gcongr
      _ = (1+t)*(1+t)*n := by rw [mul_mul_mul_comm,Real.mul_self_sqrt (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

lemma eflPairBounds {V : RV} {H : RH} {n : ℕ} (h : rbase n V H)
    {t δ : ℝ} (ht : 0 < t) (hb : t ≤ 1/10) (hd : t ≤ δ)
    (hn : 1 ≤ t*Real.sqrt n) :
    let F := rfpp H n t
    (F ⊆ rfpp H n δ) ∧ rpairsCov V F ≤ rpairsCov V (rfpp H n δ) ∧
    (F.card:ℝ) * ((1-3*t)*n) ≤ 2*(rpairsCov V F:ℝ) ∧
    2*(rpairsCov V F:ℝ) ≤ F.card * ((1+3*t)*n) := by
  let F := rfpp H n t
  have sub : F ⊆ H := filter_subset _ _
  have hm : rmult V F := ⟨fun e he => h.2.1.1 e (sub he),fun e he g hg => h.2.1.2 e (sub he) g (sub hg)⟩
  have idx : F ⊆ rfpp H n δ := by
    intro e he
    obtain ⟨k,i,j⟩ := mem_filter.mp he
    have hh := mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg (n:ℝ))
    exact mem_filter.mpr ⟨k, by unfold rnear; constructor <;> linarith⟩
  refine ⟨idx,?_,?_⟩
  · apply card_le_card
    intro S hs
    obtain ⟨hi,hj,e,he,le⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hi,hj,e,idx he,le⟩
  · have j := eflPairVol hm
    rw [j,Nat.cast_sum,Finset.mul_sum]
    have k (e : RE) (he : e ∈ F) := eflNearChoose ht hb hn (x:=e.1.card) (mem_filter.mp he).2
    constructor
    · simpa only [sum_const,nsmul_eq_mul] using Finset.sum_le_sum (s:=F) (fun e he => (k e he).1)
    · simpa only [sum_const,nsmul_eq_mul] using Finset.sum_le_sum (s:=F) (fun e he => (k e he).2)

theorem prove_claim_60 : claim_60 := by
  intro V H hyp
  constructor
  · intro h δ ε hd he
    let t : ℝ := min δ (min (ε/10) (1/10))
    have ht : 0 < t := by unfold t; positivity
    have tb : t ≤ 1/10 := (min_le_right _ _).trans (min_le_right _ _)
    have te : t ≤ ε/10 := (min_le_right _ _).trans (min_le_left _ _)
    obtain ⟨N,hN⟩ := h t t ht ht
    obtain ⟨K,hK⟩ := eflLarge ht
    refine ⟨max N K,fun n hn => ?_⟩
    obtain ⟨np,hn',_⟩ := hK n (le_trans (le_max_right _ _) hn)
    obtain ⟨_,hc,hl,_⟩ := eflPairBounds (hyp n np) ht tb (min_le_left δ _) hn'
    have ml := hN n (le_trans (le_max_left _ _) hn)
    have u : 0 ≤ 1 - 3*t := by linarith
    have r : 2 * (1-ε) * (n.choose 2 : ℝ) ≤ 2 * (rpairsCov (V n) (rfpp (H n) n δ):ℝ) := calc
      _ ≤ 2 * (1-4*t) * (n.choose 2 : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (1-4*t) * ((n:ℝ)*(n-1:ℝ)) := by rw [← eflChooseReal]; ring
      _ ≤ (1-4*t)*((n:ℝ)*n) := by
        have : 0 ≤ 1-4*t := by linarith
        gcongr; linarith
      _ ≤ (1-t)*(1-3*t)*((n:ℝ)*n) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = (1-t)*n*((1-3*t)*n) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right ml (by positivity)).trans
        (hl.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by norm_num)))
    linarith
  · intro h δ ε hd he
    let t : ℝ := min δ (min (ε/10) (1/10))
    have ht : 0 < t := by unfold t; positivity
    have tb : t ≤ 1/10 := (min_le_right _ _).trans (min_le_right _ _)
    have te : t ≤ ε/10 := (min_le_right _ _).trans (min_le_left _ _)
    obtain ⟨N,hN⟩ := h t t ht ht
    obtain ⟨K,hK⟩ := eflLarge ht
    refine ⟨max N K,fun n hn => ?_⟩
    obtain ⟨np,hn',hn''⟩ := hK n (le_trans (le_max_right _ _) hn)
    obtain ⟨hi,_,_,hu⟩ := eflPairBounds (hyp n np) ht tb (min_le_left δ _) hn'
    have ml := hN n (le_trans (le_max_left _ _) hn)
    have u : 0 ≤ 1 - t := by linarith
    apply le_trans _ (show ((rfpp (H n) n t).card:ℝ) ≤ (rfpp (H n) n δ).card by exact_mod_cast card_le_card hi)
    apply le_of_mul_le_mul_right _ (show 0 < (1+3*t)*(n:ℝ) by positivity)
    calc
      _ = (1-ε)*(1+3*t)*((n:ℝ)*n) := by ring
      _ ≤ (1-t)*(1-t)*((n:ℝ)*n) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = (1-t)*((n:ℝ)*((1-t)*n)) := by ring
      _ ≤ (1-t)*((n:ℝ)*(n-1:ℝ)) := by gcongr; linarith
      _ = 2*((1-t)*(n.choose 2:ℝ)) := by rw [← eflChooseReal]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left ml (by norm_num)).trans hu


lemma eflSmall63 (a : ℝ) (ha : 0 < a) :
    ∃ n : ℕ, 2 ≤ n ∧ 0 < ri n ∧ ri n ≤ 1 ∧ ri n ≤ a := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/a)
  have np : 0 < (n:ℝ) := (by positivity : 0 < 1/a).trans hn
  refine ⟨n+2,by omega,?_,?_,?_⟩
  · unfold ri; positivity
  · unfold ri
    apply (div_le_iff₀ (by positivity)).mpr
    push_cast
    linarith
  · unfold ri
    apply (div_le_iff₀ (by positivity)).mpr
    push_cast
    linarith [(div_lt_iff₀ ha).mp hn]

lemma eflIntegral63 (n : ℕ) (a b : ℕ) (γ : ℝ) (ha : 0 < γ) (hb : γ ≤ 1/4)
    (eq : (a:ℝ) = (1/2+γ)*n) (eq' : (b:ℝ) = (1/2+γ)*↑(n+1)) : False := by
  push_cast at eq'
  have lt : a < b := by exact_mod_cast (show (a:ℝ) < b by linarith)
  have hi : a+1 ≤ b := lt
  have hi' : (a:ℝ)+1 ≤ b := by exact_mod_cast hi
  linarith

theorem oldRefutation63 : ¬ literalBefore63 := by
  rintro ⟨f,hf,h⟩
  let ρ := f 1
  have hr : 0 < ρ ∧ ρ ≤ 1 := hf.1 1 zero_lt_one le_rfl
  let ε := f ρ
  have he : 0 < ε ∧ ε ≤ 1 := hf.1 _ hr.1 hr.2
  let γ := f ε / 4
  have hg := hf.1 _ he.1 he.2
  have hg0 : 0 < γ := by unfold γ;linarith [hg.1]
  have hg1 : γ ≤ 1/4 := by unfold γ;linarith [hg.2]
  have hgb : γ ≤ 1 := by linarith
  have hgf : γ ≤ f ε := by unfold γ;linarith [hg.1]
  obtain ⟨r,_,r0,r1,rf⟩ := eflSmall63 (f γ) (hf.1 _ hg0 hgb).1
  let ξ := f (ri r)
  have hx : 0 < ξ ∧ ξ ≤ 1 := hf.1 _ r0 r1
  obtain ⟨N,_,N0,N1,Nf⟩ := eflSmall63 (f ξ) (hf.1 _ hx.1 hx.2).1
  have tiers : rtiers f [[ri N],[ξ],[ri r],[γ],[ε],[ρ],[1]] := by
    constructor
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      intro A hA x hX
      rcases hA with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [List.mem_singleton] at hX <;> subst x
      · exact ⟨N0,N1⟩
      · exact hx
      · exact ⟨r0,r1⟩
      · exact ⟨hg0,hgb⟩
      · exact he
      · exact hr
      · exact ⟨zero_lt_one,le_rfl⟩
    · simp [Nf,rf,hgf,show ξ ≤ f (ri r) from le_rfl,
        show ε ≤ f ρ from le_rfl,show ρ ≤ f 1 from le_rfl]
  have ints (n : ℕ) (hn : N ≤ n) : ∃ k : ℕ, (k:ℝ) = (1/2+γ)*n := by
    have prep : rsmallHyp f N n r ξ γ ε ρ (range n) ∅ :=
      ⟨tiers,hn,by simp [rbase,rlin,rmult],by simp⟩
    obtain ⟨_,_,k,_,_,hp,_⟩ := h N n r ξ γ ε ρ (range n) ∅ prep
    exact ⟨k,hp.2.2.2.2⟩
  obtain ⟨a,ha⟩ := ints N le_rfl
  obtain ⟨b,hb⟩ := ints (N+1) (by omega)
  exact eflIntegral63 N a b γ hg0 hg1 ha hb


lemma eflVizing64 {V : RV} {G : RH} (h : rgraph V G) :
    rcol G (rmax V G + 1) := by
  let E := G.image Prod.fst
  have g : graphH V E := by
    constructor
    · intro u hu
      obtain ⟨e,he,rfl⟩ := mem_image.mp hu
      exact h.1.1.1 e he
    · intro u hu
      obtain ⟨e,he,rfl⟩ := mem_image.mp hu
      exact h.2 e he
  have d : boundD V E (rmax V G) := by
    intro v hv
    have sub : E.filter (v ∈ ·) ⊆ (rstarAt G v).image Prod.fst := by
      intro u hu
      obtain ⟨hu,w⟩ := mem_filter.mp hu
      obtain ⟨e,he,rfl⟩ := mem_image.mp hu
      exact mem_image_of_mem _ (mem_filter.mpr ⟨he,w⟩)
    exact (card_le_card sub).trans (card_image_le.trans (Finset.le_sup (f:=rdeg G) hv))
  obtain ⟨c,hc,hk⟩ := (prove_claim_8 V E (rmax V G) g d).1
  let p : RC := fun e => c e.1
  refine ⟨p,?_,?_⟩
  · intro i e he f hf ne
    obtain ⟨he,hi⟩ := mem_filter.mp he
    obtain ⟨hf,hj⟩ := mem_filter.mp hf
    by_contra nd
    exact hc _ (mem_image_of_mem _ he) _ (mem_image_of_mem _ hf)
      (fun eq => ne (h.1.2 he hf eq)) nd (hi.trans hj.symm)
  · have sub : G.image p ⊆ range (rmax V G + 1) := by
      intro k hm
      obtain ⟨e,he,rfl⟩ := mem_image.mp hm
      exact mem_range.mpr (hk _ (mem_image_of_mem _ he))
    have := card_le_card sub
    rw [card_range] at this
    exact_mod_cast this

lemma eflCombine64 {H P : RH} {a b : ℕ} (sub : P ⊆ H) (ha : rcol P a)
    (hb : rcol (H \ P) b) : rcol H (a+b) := by
  obtain ⟨c,hc,ca⟩ := ha
  obtain ⟨d,hd,db⟩ := hb
  let f := Nat.pair 0
  let g := Nat.pair 1
  let q := fun e => if e ∈ P then f (c e) else g (d e)
  refine ⟨q,?_,?_⟩
  · intro i e he u hu ne
    obtain ⟨he,ei⟩ := mem_filter.mp he
    obtain ⟨hu,ui⟩ := mem_filter.mp hu
    have eq := congrArg Nat.unpair (ei.trans ui.symm)
    by_cases a : e ∈ P <;> by_cases b : u ∈ P <;> simp [q,f,g,a,b] at eq
    · exact hc _ e (mem_filter.mpr ⟨a,eq⟩) u (mem_filter.mpr ⟨b,rfl⟩) ne
    · exact hd _ e (mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,a⟩,eq⟩) u
        (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,b⟩,rfl⟩) ne
  · have inc : H.image q ⊆ (P.image c).image f ∪ ((H \ P).image d).image g := by
      intro i hi
      obtain ⟨e,he,rfl⟩ := mem_image.mp hi
      by_cases h : e ∈ P
      · rw [show q e = f (c e) from if_pos h]
        exact mem_union.mpr (.inl (mem_image_of_mem _ (mem_image_of_mem _ h)))
      · rw [show q e = g (d e) from if_neg h]
        exact mem_union.mpr (.inr (mem_image_of_mem _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨he,h⟩))))
    have k : (H.image q).card ≤ (P.image c).card + ((H \ P).image d).card :=
      (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
    have g1 : (P.image c).card ≤ a := by exact_mod_cast ca
    have g2 : ((H \ P).image d).card ≤ b := by exact_mod_cast db
    exact_mod_cast k.trans (Nat.add_le_add g1 g2)

lemma eflMon64 {H : RH} {a b : ℕ} (h : rcol H a) (le : a ≤ b) : rcol H b := by
  obtain ⟨p,hp,hd⟩ := h
  exact ⟨p,hp,hd.trans (by exact_mod_cast le)⟩

lemma eflMask64 {V : RV} {H : RH} {n : ℕ} (h : rbase n V H)
    (hs : ∀ e ∈ H, 2 ≤ e.1.card) {v : ℕ} (hv : v ∈ V) :
    rdeg H v + 1 ≤ n ∧ (rdeg (rtwo H) v + 1 < n → rdeg H v + 2 ≤ n) := by
  let A := rstarAt H v
  have c : (rnbr H v).card+1 ≤ n := by
    have t := Nat.add_le_add_right (card_le_card (rnbr_sub h.2.1 v)) 1
    rwa [card_erase_add_one hv,h.1] at t
  have eq : A.filter (fun e => e.1.card = 2) = rstarAt (rtwo H) v := by
    ext e; simp [rstarAt,A,rtwo,and_assoc,and_comm,and_left_comm]
  have m : 2*rdeg H v ≤ (rnbr H v).card + rdeg (rtwo H) v := by
    have hm : (∑ _e ∈ A, 2) ≤ ∑ e ∈ A, ((e.1.card - 1) + (if e.1.card = 2 then 1 else 0)) := by
      apply sum_le_sum
      intro e he
      have := hs e (mem_filter.mp he).1
      split <;> omega
    rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib,← card_filter,eq] at hm
    rw [rnbr_card h.2.1]
    exact hm
  have l := rdeg_mono (show rtwo H ⊆ H from filter_subset _ _) v
  omega


lemma eflHigh64 {P : RH} {c : RC} {k u : ℕ} :
    k ≤ rdeg P u + ((range k).filter fun i => u ∉ rcover (rclass P c i)).card := by
  let A := (range k).filter fun i => u ∈ rcover (rclass P c i)
  have h : A ⊆ (rstarAt P u).image c := by
    intro i hi
    obtain ⟨e,he,hv⟩ := mem_biUnion.mp (mem_filter.mp hi).2
    obtain ⟨he,eq⟩ := mem_filter.mp he
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hv⟩,eq⟩
  have l : A.card ≤ rdeg P u := (card_le_card h).trans card_image_le
  have z := card_filter_add_card_filter_not (s:=range k) (fun i => u ∈ rcover (rclass P c i))
  rw [card_range] at z
  exact z.ge.trans (Nat.add_le_add_right l _)

lemma eflAll64 {P : RH} {c : RC} {k u : ℕ}
    (h : ∀ i < k, u ∈ rcover (rclass P c i)) : k ≤ rdeg P u := by
  have eq : ((range k).filter fun i => u ∉ rcover (rclass P c i)) = ∅ :=
    eq_empty_of_forall_notMem fun i hi => (mem_filter.mp hi).2 (h i (mem_range.mp (mem_filter.mp hi).1))
  simpa only [eq,card_empty,add_zero] using eflHigh64 (c:=c) (P:=P) (u:=u) (k:=k)

lemma eflTier64 {V : RV} {H : RH} {n N r k : ℕ} {ξ γ ε ρ : ℝ}
    (h : rsmallHyp rTiny N n r ξ γ ε ρ V H)
    (eq : (k:ℝ) = (1/2+γ)*n) :
    0 < n ∧ ((1-ε)/2+ξ)*n < (n:ℝ)-k ∧ k < n := by
  obtain ⟨ht,hn,_⟩ := h
  have a := ht.1 [ri N] (by simp) (ri N) (by simp)
  have b := ht.1 [ri r] (by simp) (ri r) (by simp)
  have e := ht.1 [ε] (by simp) ε (by simp)
  have g := ht.1 [γ] (by simp) γ (by simp)
  have np : 0 < N := Nat.pos_of_ne_zero (by intro h; simp [h,ri] at a)
  have hp := np.trans_le hn
  have hp' : 0 < (n:ℝ) := by exact_mod_cast hp
  have th := ht.2
  simp [rTiny] at th
  have t₁ : ξ ≤ (ri r)^2/100000000 := th.2.1
  have t₂ : ri r ≤ γ^2/100000000 := th.2.2.1
  have t₃ : γ ≤ ε^2/100000000 := th.2.2.2.1
  have a1 : ξ ≤ ri r := by nlinarith [b.1,b.2]
  have a2 : ri r ≤ γ := by nlinarith [g.1,g.2]
  have a3 : γ ≤ ε/10 := by nlinarith [e.1,e.2]
  have l : (1-ε)/2+ξ < 1-(1/2+γ) := by linarith [e.1]
  refine ⟨hp,?_,?_⟩
  · linarith [mul_lt_mul_of_pos_right l hp']
  · have : (k:ℝ) < n := by
      rw [eq]
      exact mul_lt_of_lt_one_left hp' (by linarith [e.2])
    exact_mod_cast this

lemma eflResidual64 {V : RV} {H P R : RH} {c : RC} {n N r k : ℕ} {ξ γ ε ρ : ℝ}
    (hyp : rsmallHyp rTiny N n r ξ γ ε ρ V H)
    (res : rhalf V (rtwo H) R ξ) (col : rpartCol H R P k c γ n) :
    rgraph V (H \ P) ∧ rcol P k ∧
    (∀ v ∈ V \ rU V (rtwo H) ε, rdeg (H \ P) v ≤ rdeg R v ∧
      (rdeg R v : ℝ) ≤ ((1-ε)/2+ξ)*n ∧ ((1-ε)/2+ξ)*n < (n:ℝ)-k) := by
  have baseH := hyp.2.2.1
  obtain ⟨cx,cp,hp,ic,eq⟩ := col
  have hb : H \ P ⊆ R := by
    intro e he
    obtain ⟨he,ho⟩ := mem_sdiff.mp he
    by_contra hn
    exact ho (cx (mem_sdiff.mpr ⟨he,hn⟩))
  have graph : rgraph V (H \ P) := by
    have sub : H \ P ⊆ H := sdiff_subset
    have g : rlin V (H \ P) := ⟨⟨fun e he => baseH.2.1.1 e (sub he),
      fun e he u hu => baseH.2.1.2 e (sub he) u (sub hu)⟩,
      fun _ a _ b => baseH.2.2 (sub a) (sub b)⟩
    exact ⟨g,fun e he => (mem_filter.mp (res.1 (hb he))).2⟩
  have cnt := card_le_card ic
  rw [card_range] at cnt
  refine ⟨graph,⟨c,hp,by exact_mod_cast cnt⟩,?_⟩
  intro v hv
  obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
  have u : (rdeg (rtwo H) v:ℝ) < (1-ε)*V.card := lt_of_not_ge
    (fun h => hn (mem_filter.mpr ⟨hv,h⟩))
  have a := (res.2 v hv).2
  rw [baseH.1] at u a
  exact ⟨rdeg_mono hb _,by linarith,(eflTier64 hyp eq).2.1⟩



lemma eflMin64 {G : RH} {k a : ℕ} (h : rchi G a) (hc : rcol G k) : a ≤ k := by
  obtain ⟨c,hp,le⟩ := hc
  exact (h.2 c hp).trans (by exact_mod_cast le)

lemma eflStrict64 {x y n k : ℕ} {a : ℝ}
    (h : x ≤ y ∧ (y:ℝ) ≤ a ∧ a < (n:ℝ) - k) : x + k < n := by
  have t := lt_sub_iff_add_lt.mp (h.2.1.trans_lt h.2.2)
  exact (Nat.add_le_add_right h.1 k).trans_lt (by exact_mod_cast t)

theorem oldProof64 : literalBefore64 := by
  refine ⟨rTiny,rTinyValid,?_⟩
  intro N n r ξ γ ε ρ V H h G U R P k c res col near B
  obtain ⟨graph,pc,out⟩ := eflResidual64 h res col
  have kn := (eflTier64 h col.2.2.2.2).2.2
  have hi : ∀ u ∈ U, rdeg H u + 1 ≤ n ∧ k ≤ rdeg P u + 1 := by
    intro u hu
    have hh := eflMask64 h.2.2.1 (fun e he => (h.2.2.2 e he).1) (mem_filter.mp hu).1
    exact ⟨hh.1,(eflHigh64 (P:=P) (c:=c)).trans (Nat.add_le_add_left (near.1 u hu) _)⟩
  have l : rmax V B + k ≤ n := by
    have l : rmax V B ≤ n-k := by
      apply Finset.sup_le
      intro v hv
      change rdeg (H \ P) v ≤ n-k
      by_cases hu : v ∈ U
      · obtain ⟨x,y⟩ := hi v hu
        have eq := rdeg_sdiff col.2.1 v
        omega
      · have := eflStrict64 (out v (mem_sdiff.mpr ⟨hv,hu⟩))
        omega
    omega
  have bc : rcol B ((rmax V B:ℝ)+1) := eflVizing64 graph
  have bc' : rcol B ↑(rmax V B+1) := by simpa using bc
  refine ⟨graph,l,hi,out,bc,?_,?_⟩
  · have hc : rcol H ↑(k+(rmax V B+1)) := by
      simpa using eflCombine64 col.2.1 pc bc'
    simpa using eflMon64 hc (show k+(rmax V B+1) ≤ n+1 by omega)
  · intro a b ha hb
    have la := eflMin64 ha pc
    have lb := eflMin64 hb bc'
    exact ⟨eflCombine64 col.2.1 ha.1 hb.1,by omega⟩

theorem oldProof65 : literalBefore65 := by
  refine ⟨rTiny,rTinyValid,?_⟩
  intro N n r ξ γ ε ρ V H h G U S R P k c res col near
  obtain ⟨graph,pc,out⟩ := eflResidual64 h res col
  have kn := (eflTier64 h col.2.2.2.2).2.2
  have l : rmax V (H \ P) ≤ n-(k+1) := by
    apply Finset.sup_le
    intro v hv
    by_cases hu : v ∈ U
    · have hi := eflMask64 h.2.2.1 (fun e he => (h.2.2.2 e he).1) hv
      have eq := rdeg_sdiff col.2.1 v
      by_cases cov : ∀ i < k, v ∈ rcover (rclass P c i)
      · have := eflAll64 cov
        omega
      push Not at cov
      obtain ⟨i,hi',miss⟩ := cov
      rcases near with perf|part
      · exact (miss (perf i hi' hu)).elim
      have hs : v ∈ S := (part.2 i hi').2 (mem_sdiff.mpr ⟨hu,miss⟩)
      have deg := hi.2 (mem_filter.mp hs).2
      have hk : k ≤ rdeg P v + 1 := (eflHigh64 (P:=P) (c:=c)).trans (Nat.add_le_add_left (part.1 v hu) _)
      omega
    · have := eflStrict64 (out v (mem_sdiff.mpr ⟨hv,hu⟩))
      omega
  have bc : rcol (H \ P) ↑(rmax V (H \ P)+1) := by simpa using eflVizing64 graph
  have hc : rcol H ↑(k+(rmax V (H \ P)+1)) := by
    simpa using eflCombine64 col.2.1 pc bc
  exact ⟨by omega,eflMon64 hc (by omega)⟩


def eflK75 (r : ℕ) := r*(2*r+1)
def eflL75 (r : ℕ) := r*(eflK75 r+r+1)
def eflA75 (r d k i : ℕ) := i*((eflK75 r+i)*d+k)
lemma eflMono75 {r d k i j : ℕ} (hr : 3 ≤ r) (hd : 0 < d) (h : i < j) :
    eflA75 r d k i < eflA75 r d k j := by
  have : 0 < r := by omega
  unfold eflA75 eflK75
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (by positivity))
    (Nat.mul_le_mul_left _ (by gcongr))

lemma eflSpan75 {r d k i : ℕ} (hi : i < r) (hk : k < d) :
    eflA75 r d k i ≤ eflL75 r*d := by
  unfold eflA75 eflL75
  rw [mul_assoc r,add_mul _ 1,one_mul]
  exact Nat.mul_le_mul hi.le (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) hk.le)

lemma eflDiff75 {r d k i j : ℕ} (h : i < j) :
    eflA75 r d k j = eflA75 r d k i +
      ((j-i)*(eflK75 r*d)+(j-i)*((i+j)*d+k)) := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h.le
  rw [ht,Nat.add_sub_cancel_left]
  unfold eflA75
  ring

lemma eflLow75 {r d k i j : ℕ} (hi : i < r) (hj : j < r) (hk : k < d) :
    (j-i)*((i+j)*d+k) < eflK75 r*d := by
  unfold eflK75
  rw [mul_assoc r,add_mul _ 1,one_mul]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (show j-i ≤ r by omega))
    (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_of_le_of_lt
      (Nat.mul_le_mul_right _ (by omega)) hk) (by omega))

lemma eflRadix75 {p q x y b : ℕ} (hx : x < b) (hy : y < b)
    (h : p*b+x = q*b+y) : p = q ∧ x = y := by
  have a : p = q := by
    rcases lt_trichotomy p q with l|l|l
    · have u := Nat.mul_le_mul_right b l
      rw [Nat.succ_mul] at u
      omega
    · exact l
    · have u := Nat.mul_le_mul_right b l
      rw [Nat.succ_mul] at u
      omega
  exact ⟨a,by subst q;omega⟩

lemma eflRigid75 {r d k l i j a b : ℕ} (hr : 3 ≤ r)
    (hk : k < d) (hl : l < d) (hi : i < r) (hj : j < r) (ha : a < r) (hb : b < r)
    (h : i < j) (eq : eflA75 r d k j + eflA75 r d l a = eflA75 r d k i + eflA75 r d l b) :
    k = l ∧ i = a ∧ j = b := by
  have ab : a < b := by
    have w := eflMono75 (k:=k) hr (show 0 < d by omega) h
    rcases lt_trichotomy a b with t|t|t
    · exact t
    · subst b;omega
    · have := eflMono75 (k:=l) hr (show 0 < d by omega) t
      omega
  have p : (j-i)*(eflK75 r*d)+(j-i)*((i+j)*d+k) =
      (b-a)*(eflK75 r*d)+(b-a)*((a+b)*d+l) := by
    rw [eflDiff75 h,eflDiff75 ab] at eq
    omega
  obtain ⟨hx,hy⟩ := eflRadix75 (eflLow75 hi hj hk) (eflLow75 ha hb hl) p
  rw [← hx] at hy
  have e := Nat.eq_of_mul_eq_mul_left (show 0 < j-i by omega) hy
  obtain ⟨e1,e2⟩ := eflRadix75 hk hl e
  exact ⟨e2,by omega,by omega⟩


def eflAt75 (r d N k x i : ℕ) := (x + eflA75 r d k i) % N

lemma eflTwo75 {r d N k l x y i j a b : ℕ} (hr : 3 ≤ r)
    (hN : 2*(eflL75 r*d) < N) (hk : k < d) (hl : l < d) (hx : x < N) (hy : y < N)
    (hi : i < r) (hj : j < r) (ha : a < r) (hb : b < r) (h : i < j)
    (u : eflAt75 r d N k x i = eflAt75 r d N l y a)
    (v : eflAt75 r d N k x j = eflAt75 r d N l y b) :
    k = l ∧ x = y := by
  have ue : x + eflA75 r d k i ≡ y + eflA75 r d l a [MOD N] := u
  have ve : x + eflA75 r d k j ≡ y + eflA75 r d l b [MOD N] := v
  have eq : (x+y)+(eflA75 r d k j + eflA75 r d l a) ≡
      (x+y)+(eflA75 r d k i + eflA75 r d l b) [MOD N] := by
    convert ve.add ue.symm using 1 <;> ring
  have h0 := Nat.ModEq.add_left_cancel' (x+y) eq
  have sa := eflSpan75 ha hl
  have sb := eflSpan75 hb hl
  have si := eflSpan75 hi hk
  have sj := eflSpan75 hj hk
  obtain ⟨rfl,rfl,rfl⟩ := eflRigid75 hr hk hl hi hj ha hb h (h0.eq_of_lt_of_lt (by omega) (by omega))
  rw [add_comm x,add_comm y] at ue
  exact ⟨rfl,(Nat.ModEq.add_left_cancel' _ ue).eq_of_lt_of_lt hx hy⟩

lemma eflUnique75 {r d N k x i j : ℕ} (hr : 3 ≤ r)
    (hN : 2*(eflL75 r*d) < N) (hk : k < d) (hi : i < r) (hj : j < r)
    (u : eflAt75 r d N k x i = eflAt75 r d N k x j) : i = j := by
  have eq : x + eflA75 r d k i ≡ x + eflA75 r d k j [MOD N] := u
  have si := eflSpan75 hi hk
  have sj := eflSpan75 hj hk
  have e := (Nat.ModEq.add_left_cancel' _ eq).eq_of_lt_of_lt (by omega) (by omega)
  have hd : 0 < d := by omega
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((eflMono75 hr hd h).ne e)
  · exact h
  · exact False.elim ((eflMono75 hr hd h).ne e.symm)

def eflBlock75 (r d N : ℕ) (z : ℕ × ℕ) : RE :=
  ((range r).image (eflAt75 r d N z.1 z.2),0)

lemma eflCommon75 {r d N k l x y : ℕ} (hr : 3 ≤ r)
    (hN : 2*(eflL75 r*d) < N) (hk : k < d) (hl : l < d) (hx : x < N) (hy : y < N)
    (hp : 1 < ((eflBlock75 r d N (k,x)).1 ∩ (eflBlock75 r d N (l,y)).1).card) :
    k = l ∧ x = y := by
  obtain ⟨s,hs,t,ht,ne⟩ := Finset.one_lt_card.mp hp
  obtain ⟨i,hi,ui⟩ := mem_image.mp (mem_inter.mp hs).1
  obtain ⟨j,hj,uj⟩ := mem_image.mp (mem_inter.mp ht).1
  obtain ⟨a,ha,ua⟩ := mem_image.mp (mem_inter.mp hs).2
  obtain ⟨b,hb,ub⟩ := mem_image.mp (mem_inter.mp ht).2
  simp only [mem_range] at hi hj ha hb
  rcases lt_trichotomy i j with h|h|h
  · exact eflTwo75 hr hN hk hl hx hy hi hj ha hb h (ui.trans ua.symm) (uj.trans ub.symm)
  · subst j; exact False.elim (ne (ui.symm.trans uj))
  · exact eflTwo75 hr hN hk hl hx hy hj hi hb ha h (uj.trans ub.symm) (ui.trans ua.symm)


lemma eflCard75 {r d N k x : ℕ} (hr : 3 ≤ r) (hN : 2*(eflL75 r*d) < N) (hk : k < d) :
    (eflBlock75 r d N (k,x)).1.card = r := by
  unfold eflBlock75
  dsimp only
  rw [card_image_of_injOn,card_range]
  intro i hi j hj h
  exact eflUnique75 hr hN hk (mem_range.mp hi) (mem_range.mp hj) h

lemma eflIndex75 {r d N k l x y : ℕ} (hr : 3 ≤ r) (hN : 2*(eflL75 r*d) < N)
    (hk : k < d) (hl : l < d) (hx : x < N) (hy : y < N)
    (eq : (eflBlock75 r d N (k,x)).1 = (eflBlock75 r d N (l,y)).1) :
    k = l ∧ x = y := by
  apply eflCommon75 hr hN hk hl hx hy
  rw [← eq,inter_self,eflCard75 hr hN hk]
  omega

def eflFamily75 (r d N m : ℕ) : RH := (range m ×ˢ range N).image (eflBlock75 r d N)

lemma eflBase75 {r d N m : ℕ} (hr : 3 ≤ r) (hN : 2*(eflL75 r*d) < N) (hm : m ≤ d) :
    rbase N (range N) (eflFamily75 r d N m) ∧ runif (eflFamily75 r d N m) r := by
  have hp : 0 < N := by omega
  refine ⟨⟨card_range _,⟨⟨?_,?_⟩,?_⟩⟩,?_⟩
  · intro e he
    obtain ⟨⟨k,x⟩,_,rfl⟩ := mem_image.mp he
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (Nat.mod_lt _ hp)
  · intro e he g hg hne
    obtain ⟨⟨k,x⟩,hx,rfl⟩ := mem_image.mp he
    obtain ⟨⟨l,y⟩,hy,rfl⟩ := mem_image.mp hg
    simp only [mem_product,mem_range] at hx hy
    by_contra! big
    obtain ⟨rfl,rfl⟩ := eflCommon75 hr hN (hx.1.trans_le hm) (hy.1.trans_le hm) hx.2 hy.2 big
    exact hne rfl
  · intro e he g hg eq
    obtain ⟨⟨k,x⟩,_,rfl⟩ := mem_image.mp he
    obtain ⟨⟨l,y⟩,_,rfl⟩ := mem_image.mp hg
    exact Prod.ext eq rfl
  · intro e he
    obtain ⟨⟨k,x⟩,hx,rfl⟩ := mem_image.mp he
    simp only [mem_product,mem_range] at hx
    exact eflCard75 hr hN (hx.1.trans_le hm)

def eflBack75 (r d N v k i : ℕ) := (v+N-eflA75 r d k i)%N

lemma eflThrough75 {r d N k i v : ℕ} (hN : 2*(eflL75 r*d) < N)
    (hi : i < r) (hk : k < d) (hv : v < N) :
    eflAt75 r d N k (eflBack75 r d N v k i) i = v := by
  have small := eflSpan75 hi hk
  unfold eflAt75 eflBack75
  rw [Nat.mod_add_mod,Nat.sub_add_cancel (by omega),Nat.add_mod_right,Nat.mod_eq_of_lt hv]

lemma eflDegree75 {r d N m v : ℕ} (hr : 3 ≤ r) (hN : 2*(eflL75 r*d) < N)
    (hm : m ≤ d) (hv : v < N) : rdeg (eflFamily75 r d N m) v = m*r := by
  have hn : 0 < N := by omega
  let x := eflBack75 r d N v
  let g := fun p : ℕ × ℕ => eflBlock75 r d N (p.1,x p.1 p.2)
  have xb (k i) : x k i < N := Nat.mod_lt _ hn
  have sub : (range m ×ˢ range r).image g =
      (eflFamily75 r d N m).filter (fun e => v ∈ e.1) := by
    ext e
    constructor
    · intro he
      obtain ⟨⟨k,i⟩,h,rfl⟩ := mem_image.mp he
      simp only [mem_product,mem_range] at h
      exact mem_filter.mpr ⟨mem_image.mpr ⟨(k,x k i),mem_product.mpr
        ⟨mem_range.mpr h.1,mem_range.mpr (xb k i)⟩,rfl⟩,
        mem_image.mpr ⟨i,mem_range.mpr h.2,eflThrough75 hN h.2 (h.1.trans_le hm) hv⟩⟩
    · intro he
      obtain ⟨he,hv'⟩ := mem_filter.mp he
      obtain ⟨⟨k,y⟩,h,rfl⟩ := mem_image.mp he
      simp only [mem_product,mem_range] at h
      obtain ⟨i,hi,eq⟩ := mem_image.mp hv'
      have t : x k i + eflA75 r d k i ≡ y + eflA75 r d k i [MOD N] :=
        (eflThrough75 hN (mem_range.mp hi) (h.1.trans_le hm) hv).trans eq.symm
      have ex := (Nat.ModEq.add_right_cancel' _ t).eq_of_lt_of_lt (xb k i) h.2
      exact mem_image.mpr ⟨(k,i),mem_product.mpr ⟨mem_range.mpr h.1,hi⟩,by simp [g,ex]⟩
  have inj : Set.InjOn g (↑(range m ×ˢ range r) : Set (ℕ × ℕ)) := by
    rintro ⟨k,i⟩ hi ⟨l,j⟩ hj eq
    simp only [coe_product,Set.mem_prod,mem_coe,mem_range] at hi hj
    obtain ⟨rfl,e⟩ := eflIndex75 hr hN (hi.1.trans_le hm) (hj.1.trans_le hm)
      (xb k i) (xb l j) (congrArg Prod.fst eq)
    have u : eflAt75 r d N k (x k i) i = v := eflThrough75 hN hi.2 (hi.1.trans_le hm) hv
    have w : eflAt75 r d N k (x k j) j = v := eflThrough75 hN hj.2 (hj.1.trans_le hm) hv
    rw [←e] at w
    exact Prod.ext rfl (eflUnique75 hr hN (hi.1.trans_le hm) hi.2 hj.2 (u.trans w.symm))
  unfold rdeg
  rw [← sub,card_image_of_injOn inj,card_product,card_range,card_range]


theorem prove_claim_75 : claim_75 := by
  intro r hr
  refine ⟨r, 2*eflL75 r+1, ?_⟩
  intro D d hd hD
  let N := (r-1)^2 * D^2
  have rp : 0 < r := by omega
  have dp : 0 < d := by omega
  have nbound : 2*(eflL75 r*d) < N := by
    calc
      _ = 2*eflL75 r*d := by ring
      _ < d*d := Nat.mul_lt_mul_of_pos_right (by omega) dp
      _ ≤ D*D := Nat.mul_le_mul hD hD
      _ = 1*D^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (show 1 ≤ (r-1)^2 by nlinarith [show 1 ≤ r-1 by omega])
  have hm := Nat.div_le_self d r
  obtain ⟨hbase,hun⟩ := eflBase75 hr nbound hm
  refine ⟨range N,eflFamily75 r d N (d/r),hbase,hun,?_⟩
  intro v hv
  rw [eflDegree75 hr nbound hm (mem_range.mp hv)]
  have hi := Nat.mod_add_div d r
  have hi' := Nat.mod_lt d rp
  rw [Nat.mul_comm r] at hi
  omega



def claim_21 : Prop :=
  ∃ F, tierE F ∧ ∀ ζ K : ℝ, lessE F ζ 1 → ζ < 1 → 0 < K → lessE F (1/K) 1 →
    ∀ Δ : ℕ, 1 ≤ Δ → ∀ V G, graphH V G → (∀ v ∈ V, degE G v ≤ Δ) →
    (∀ v ∈ V, (nEdges G v : ℝ) ≤ ζ*(Δ:ℝ)^2) →
    chromUpper V G (K*(Δ:ℝ)/Real.log (1/ζ))
theorem refute_claim_21 : ¬ claim_21 := by
  rintro ⟨F,hF,h⟩
  have hu : posUnit 1 := ⟨one_pos,le_rfl⟩
  obtain ⟨hp,hl⟩ := hF.1 1 hu
  let K := 1 / F 1
  have hk : 0 < K := one_div_pos.mpr hp
  let ζ := min (F 1) (Real.exp (-(K+2)))
  have hz : 0 < ζ := lt_min hp (Real.exp_pos _)
  have hlow : ζ ≤ F 1 := min_le_left _ _
  have htail : ζ ≤ Real.exp (-(K+2)) := min_le_right _ _
  have hz' : ζ < 1 := htail.trans_lt (Real.exp_lt_one_iff.mpr (by linarith))
  have hk' : lessE F (1/K) 1 := by
    rw [show 1/K = F 1 by simp [K]]
    exact ⟨⟨hp,hl⟩,hu,le_rfl⟩
  let V : EFV := {0,1}
  let G : EFH := {V}
  have hg : graphH V G := by simp [graphH,G,V,onV]
  have hd (v : ℕ) (_ : v ∈ V) : degE G v ≤ 1 :=
    (card_filter_le G _).trans (by simp [G])
  have he (v : ℕ) (hv : v ∈ V) : (nEdges G v : ℝ) ≤ ζ*(↑(1:ℕ):ℝ)^2 := by
    have hh : nEdges G v = 0 := by
      simp only [nEdges,G,card_eq_zero,filter_eq_empty_iff,mem_singleton]
      rintro _ rfl ht
      exact (ht v hv).1 rfl
    rw [hh]
    simpa using hz.le
  obtain ⟨k,c,hk₁,hc,hproper⟩ := h ζ K ⟨⟨hz,hz'.le⟩,hu,hlow⟩ hz' hk hk' 1
    le_rfl V G hg hd he
  have h0 : 0 ∈ V := by decide
  have h1 : 1 ∈ V := by decide
  have hneq := hproper 0 h0 1 h1 (mem_singleton_self V)
  have hc0 := hc 0 h0
  have hc1 := hc 1 h1
  have hkk : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have hlog : K+2 ≤ Real.log (1/ζ) := by
    have ht := Real.log_le_log hz htail
    rw [Real.log_exp] at ht
    rw [one_div,Real.log_inv]
    linarith
  have he' := (le_div_iff₀ (show 0 < Real.log (1/ζ) by linarith)).mp (hkk.trans hk₁)
  rw [Nat.cast_one,mul_one] at he'
  linarith

/- §6, Case 2, p.20 before Claim 4 and Claim 5 on p.21.
   The implication in the source has φ₁(f) ∈ H, independent of the tested
   colour. Represent colour names by arbitrary distinct sets of vertices.
   The other case's φ₁(f)=c formula is kept separately in eflPaletteEq. -/
def eflClaim5UnderPaletteBounds : Prop :=
  ∃ f, rvalid f ∧
    ∀ N n r₀ r₁ β γ₁ σ δ γ₂ V H, r16hyp f N n r₀ r₁ β γ₁ σ δ γ₂ V H →
    ∀ X Y L W Z m, rlevels n H X Y L W Z m β γ₂ σ →
    (1-δ)*Real.sqrt n ≤ m →
    ∀ (φ₁ : RC) (C Chuge Cmed : RV),
    C.card ≤ n → rgood L φ₁ → L.image φ₁ ⊆ C →
    (∀ i, (rclass L φ₁ i).card ≤ 2) → Chuge ⊆ C →
    (1-σ)*n ≤ ((C \ Chuge).card : ℝ) →
    Cmed ⊆ C \ Chuge → Cmed.card = ⌊γ₂*n⌋₊ →
    ∀ φ₂, rproper Y φ₂ (C \ Chuge) (β*n/5) → ravoid Y L φ₂ φ₁ →
    ∃ φ₃, rproper X φ₃ Cmed (γ₁*n/2) ∧ ravoid X L φ₃ φ₁ ∧ ravoid X Y φ₃ φ₂
theorem eflClaim5UnderPaletteBounds_proof : eflClaim5UnderPaletteBounds := by
  obtain ⟨f,hf,h⟩ := paletteExtensionP
  refine ⟨f,hf,?_⟩
  intro N n r₀ r₁ β γ₁ σ δ γ₂ V H hh X Y L W Z m hlev hδ
    φ₁ C Chuge Cmed hc hgood huse htwo hhuge _ hmed hsize φ₂ hp he
  exact h N n r₀ r₁ β γ₁ σ δ γ₂ V H hh X Y L W Z m hlev hδ
    φ₁ C Chuge Cmed ⟨hc,hgood,huse,htwo,hhuge,hmed,hsize⟩ φ₂ ⟨hp,he⟩

def claim_57 : Prop :=
  ∀ V G, rclique V G → Odd V.card → rchi G V.card
theorem refute_claim_57 : ¬ claim_57 := by
  intro h
  have complete : rclique ({0} : RV) (∅ : RH) := by
    simp [rclique, rgraph, rlin, rmult, runif]
  have color := h {0} ∅ complete (by simp)
  have emptyGood : rgood ∅ (fun _ => 0) := by simp [rgood, rclass, rmatch]
  have lower := color.2 _ emptyGood
  simp at lower

noncomputable def eflK3224 (n : ℕ) (γ : ℝ) :=
  ⌈(n:ℝ)/2⌉₊ + ⌈γ*(n:ℝ)⌉₊
def eflPart3224 (H R P : RH) (k : ℕ) (c : RC) (γ : ℝ) (n : ℕ) : Prop :=
  H \ R ⊆ P ∧ P ⊆ H ∧ rgood P c ∧ P.image c ⊆ range k ∧
    k = eflK3224 n γ
lemma eflCeil3224 {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) :
    (1/2+γ)*n ≤ (eflK3224 n γ:ℝ) ∧
    (eflK3224 n γ:ℝ) < (1/2+γ)*n + 2 := by
  unfold eflK3224
  rw [Nat.cast_add]
  constructor
  · linarith [Nat.le_ceil ((n:ℝ)/2),Nat.le_ceil (γ*n)]
  · linarith [Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)/2 by positivity),
      Nat.ceil_lt_add_one (show 0 ≤ γ*n by positivity)]
def claim_63 : Prop :=
  ∃ f, rvalid f ∧ ∀ N n r ξ γ ε ρ V H, rsmallHyp f N n r ξ γ ε ρ V H →
    let G := rtwo H
    let U := rU V G ε
    ∃ R P k c, rhalf V G R ξ ∧ eflPart3224 H R P k c γ n ∧ rnearly (rclass P c) k U U
def claim_64 : Prop :=
  ∃ f, rvalid f ∧ ∀ N n r ξ γ ε ρ V H, rsmallHyp f N n r ξ γ ε ρ V H →
    let G := rtwo H
    let U := rU V G ε
    ∀ R P k c, rhalf V G R ξ → eflPart3224 H R P k c γ n → rnearly (rclass P c) k U U →
    let B := H \ P
    rgraph V B ∧ rmax V B + k ≤ n ∧
    (∀ u ∈ U, rdeg H u + 1 ≤ n ∧ k ≤ rdeg P u + 1) ∧
    (∀ v ∈ V \ U, rdeg B v ≤ rdeg R v ∧ (rdeg R v : ℝ) ≤ ((1-ε)/2+ξ)*n ∧
      ((1-ε)/2+ξ)*n < (n:ℝ)-k) ∧
    rcol B (rmax V B + 1) ∧ rcol H (n+1) ∧
    (∀ a b, rchi P a → rchi B b → rcol H (a+b) ∧ a+b ≤ n+1)
lemma eflTier3224 {V : RV} {H : RH} {n N r k : ℕ} {ξ γ ε ρ : ℝ}
    (h : rsmallHyp rTiny N n r ξ γ ε ρ V H)
    (eq : k = eflK3224 n γ) :
    0 < n ∧ ((1-ε)/2+ξ)*n < (n:ℝ)-k ∧ k < n := by
  obtain ⟨ht,hn,_⟩ := h
  have hN := ht.1 [ri N] (by simp) (ri N) (by simp)
  have hx := ht.1 [ξ] (by simp) ξ (by simp)
  have hr := ht.1 [ri r] (by simp) (ri r) (by simp)
  have he := ht.1 [ε] (by simp) ε (by simp)
  have hg := ht.1 [γ] (by simp) γ (by simp)
  have hnp : 0 < N := Nat.pos_of_ne_zero (by intro h; simp [h,ri] at hN)
  have hp := hnp.trans_le hn
  have hp' : 0 < (n:ℝ) := by exact_mod_cast hp
  have th := ht.2
  simp [rTiny] at th
  have t₀ : ri N ≤ ξ^2/100000000 := th.1
  have t₁ : ξ ≤ (ri r)^2/100000000 := th.2.1
  have t₂ : ri r ≤ γ^2/100000000 := th.2.2.1
  have t₃ : γ ≤ ε^2/100000000 := th.2.2.2.1
  have a1 : ξ ≤ ri r := by nlinarith [hr.1,hr.2]
  have a2 : ri r ≤ γ := by nlinarith [hg.1,hg.2]
  have a3 : γ ≤ ε/10 := by nlinarith [he.1,he.2]
  have htop : ri N ≤ ξ/100 := by nlinarith [hx.1,hx.2]
  have htn : 1 ≤ ξ/100*(N:ℝ) := (div_le_iff₀ (by exact_mod_cast hnp : (0:ℝ)<N)).mp htop
  have htn' := htn.trans (mul_le_mul_of_nonneg_left (show (N:ℝ) ≤ n by exact_mod_cast hn)
    (by linarith [hx.1]))
  have hs : (1-ε)/2+ξ + (1/2+γ) + ξ/10 < 1 := by linarith [he.1]
  have hceil := (eflCeil3224 (n:=n) hg.1.le).2
  rw [eq]
  have hstrict : ((1-ε)/2+ξ)*n < (n:ℝ)-eflK3224 n γ := by
    linarith [mul_lt_mul_of_pos_right hs hp']
  refine ⟨hp,hstrict,?_⟩
  have ha : 0 ≤ ((1-ε)/2+ξ)*n := mul_nonneg (by linarith [he.2,hx.1]) hp'.le
  exact_mod_cast (by linarith : (eflK3224 n γ:ℝ) < n)

lemma eflResidual3224 {V : RV} {H P R : RH} {c : RC} {n N r k : ℕ} {ξ γ ε ρ : ℝ}
    (hyp : rsmallHyp rTiny N n r ξ γ ε ρ V H)
    (res : rhalf V (rtwo H) R ξ) (col : eflPart3224 H R P k c γ n) :
    rgraph V (H \ P) ∧ rcol P k ∧
    (∀ v ∈ V \ rU V (rtwo H) ε, rdeg (H \ P) v ≤ rdeg R v ∧
      (rdeg R v : ℝ) ≤ ((1-ε)/2+ξ)*n ∧ ((1-ε)/2+ξ)*n < (n:ℝ)-k) := by
  have baseH := hyp.2.2.1
  obtain ⟨cx,cp,hp,ic,eq⟩ := col
  have hb : H \ P ⊆ R := by
    intro e he
    obtain ⟨he,ho⟩ := mem_sdiff.mp he
    by_contra hn
    exact ho (cx (mem_sdiff.mpr ⟨he,hn⟩))
  have graph : rgraph V (H \ P) := by
    have sub : H \ P ⊆ H := sdiff_subset
    have g : rlin V (H \ P) := ⟨⟨fun e he => baseH.2.1.1 e (sub he),
      fun e he u hu => baseH.2.1.2 e (sub he) u (sub hu)⟩,
      fun _ a _ b => baseH.2.2 (sub a) (sub b)⟩
    exact ⟨g,fun e he => (mem_filter.mp (res.1 (hb he))).2⟩
  have cnt := card_le_card ic
  rw [card_range] at cnt
  refine ⟨graph,⟨c,hp,by exact_mod_cast cnt⟩,?_⟩
  intro v hv
  obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
  have u : (rdeg (rtwo H) v:ℝ) < (1-ε)*V.card := lt_of_not_ge
    (fun h => hn (mem_filter.mpr ⟨hv,h⟩))
  have a := (res.2 v hv).2
  rw [baseH.1] at u a
  exact ⟨rdeg_mono hb _,by linarith,(eflTier3224 hyp eq).2.1⟩

theorem prove_claim_64 : claim_64 := by
  refine ⟨rTiny,rTinyValid,?_⟩
  intro N n r ξ γ ε ρ V H h G U R P k c res col near B
  obtain ⟨graph,pc,out⟩ := eflResidual3224 h res col
  have kn := (eflTier3224 h col.2.2.2.2).2.2
  have hi : ∀ u ∈ U, rdeg H u + 1 ≤ n ∧ k ≤ rdeg P u + 1 := by
    intro u hu
    have hh := eflMask64 h.2.2.1 (fun e he => (h.2.2.2 e he).1) (mem_filter.mp hu).1
    exact ⟨hh.1,(eflHigh64 (P:=P) (c:=c)).trans (Nat.add_le_add_left (near.1 u hu) _)⟩
  have l : rmax V B + k ≤ n := by
    have l : rmax V B ≤ n-k := by
      apply Finset.sup_le
      intro v hv
      change rdeg (H \ P) v ≤ n-k
      by_cases hu : v ∈ U
      · obtain ⟨x,y⟩ := hi v hu
        have eq := rdeg_sdiff col.2.1 v
        omega
      · have := eflStrict64 (out v (mem_sdiff.mpr ⟨hv,hu⟩))
        omega
    omega
  have bc : rcol B ((rmax V B:ℝ)+1) := eflVizing64 graph
  have bc' : rcol B ↑(rmax V B+1) := by simpa using bc
  refine ⟨graph,l,hi,out,bc,?_,?_⟩
  · have hc : rcol H ↑(k+(rmax V B+1)) := by
      simpa using eflCombine64 col.2.1 pc bc'
    simpa using eflMon64 hc (show k+(rmax V B+1) ≤ n+1 by omega)
  · intro a b ha hb
    have la := eflMin64 ha pc
    have lb := eflMin64 hb bc'
    exact ⟨eflCombine64 col.2.1 ha.1 hb.1,by omega⟩

/- §2.1 pp.3–4, (a)–(c) and the improved degree bound.
   C is the whole k-element palette, including any unused colour.
   Equality (b) is over the reals, with no ceiling or floor. -/
def claim_65 : Prop :=
  ∃ f, rvalid f ∧ ∀ N n r ξ γ ε ρ V H, rsmallHyp f N n r ξ γ ε ρ V H →
    let G := rtwo H
    let U := rU V G ε
    let S := U.filter fun u => rdeg G u + 1 < n
    ∀ R P k c, rhalf V G R ξ →
    let C := Finset.range k
    H \ R ⊆ P → P ⊆ H → rgood P c → (∀ e ∈ P, c e ∈ C) →
    (C.card : ℝ) = (1/2+γ)*n →
    rperfect (rclass P c) C.card U ∨ rnearly (rclass P c) C.card U S →
    rmax V (H \ P) + 1 + C.card ≤ n ∧ rcol H n
theorem prove_claim_65 : claim_65 := by
  obtain ⟨f,hf,h⟩ := oldProof65
  refine ⟨f,hf,?_⟩
  intro N n r ξ γ ε ρ V H h₀ G U S R P k c hv C hR hP hg hC he hcov
  have col : rpartCol H R P C.card c γ n := by
    refine ⟨hR,hP,hg,?_,he⟩
    change P.image c ⊆ Finset.range (Finset.range k).card
    rw [Finset.card_range]
    exact Finset.image_subset_iff.mpr hC
  exact h N n r ξ γ ε ρ V H h₀ R P C.card c hv col hcov

abbrev FSign := Fin 3
abbrev FLab := ℕ → FSign
abbrev FInt := ℕ → ℤ
def fval (a : FSign) : ℤ := (a.val:ℤ) - 1
def fvert (f g : ℤ) (a : FSign) : ℤ := if a=0 then -g else if a=2 then f else 0
def fneg (a : ℤ) : ℤ := max 0 (-a)
def fedge (e : RE) (p : FLab) : ℤ := ∑ v ∈ e.1, fval (p v)
def fcost (V : RV) (G : RH) (f g : FInt) (p : FLab) : ℤ :=
  (∑ v ∈ V, fvert (f v) (g v) (p v)) + ∑ e ∈ G, fneg (fedge e p)
def ftest (V : RV) (G : RH) (f g : FInt) : Prop := ∀ p, 0 ≤ fcost V G f g p
def flo (a b : FSign) : FSign :=
  if a.val + b.val < 2 then 0 else if a.val + b.val = 2 then 1 else 2
def fhi (a b : FSign) : FSign :=
  if a.val + b.val = 0 then 0 else if a.val + b.val = 4 then 2 else 1
def fbonus (a b : FSign) : ℤ := if a.val + b.val = 2 ∧ a ≠ b then 1 else 0

theorem fvertMix (a b : FSign) (f g : ℤ) (h : g < f) :
    fvert f g (flo a b) + fvert f g (fhi a b) + fbonus a b ≤ fvert f g a + fvert f g b := by
  fin_cases a <;> fin_cases b <;> norm_num [flo,fhi,fbonus,fvert] <;> omega

set_option maxHeartbeats 1800000 in
theorem fedgeMix : ∀ a b c d : FSign,
    fneg (fval (flo a b) + fval (flo c d)) + fneg (fval (fhi a b) + fval (fhi c d)) ≤
    fneg (fval a + fval c) + fneg (fval b + fval d) := by decide +kernel

set_option maxHeartbeats 1800000 in
theorem fedgeGain : ∀ a b c d : FSign, fval a + fval c < 0 → 0 < fval b + fval d →
    fneg (fval (flo a b) + fval (flo c d)) + fneg (fval (fhi a b) + fval (fhi c d)) ≤
    fbonus a b + fbonus c d - (fval b + fval d) + 1 := by decide +kernel

theorem fpair {e : RE} (h : e.1.card = 2) :
    ∃ u v : ℕ, u ≠ v ∧ e.1 = {u,v} := Finset.card_eq_two.mp h

theorem fcostMix {V : RV} {G : RH} {e : RE} {f g : FInt}
    (hf : ∀ i ∈ V, g i < f i) (hu : ∀ a ∈ G, a.1.card = 2) (he : e.1 ⊆ V)
    (p q : FLab) :
    fcost V G f g (fun i => flo (p i) (q i)) +
    fcost V G f g (fun i => fhi (p i) (q i)) +
    (∑ v ∈ e.1, fbonus (p v) (q v)) ≤ fcost V G f g p + fcost V G f g q := by
  let l : FLab := fun i => flo (p i) (q i)
  let h : FLab := fun i => fhi (p i) (q i)
  have hv := Finset.sum_le_sum (s:=V) (fun i hi => fvertMix (p i) (q i) _ _ (hf i hi))
  simp only [Finset.sum_add_distrib] at hv
  have hb : (∑ v ∈ e.1, fbonus (p v) (q v)) ≤ ∑ v ∈ V, fbonus (p v) (q v) :=
    Finset.sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => by unfold fbonus; split <;> decide)
  have hm : ∀ a ∈ G, fneg (fedge a l) + fneg (fedge a h) ≤
      fneg (fedge a p) + fneg (fedge a q) := by
    intro a ha
    obtain ⟨u,v,huv,heq⟩ := fpair (hu a ha)
    simpa [fedge,heq,huv,l,h] using fedgeMix (p u) (q u) (p v) (q v)
  have hs := Finset.sum_le_sum hm
  simp only [Finset.sum_add_distrib] at hs
  unfold fcost
  dsimp [l,h] at hs
  linarith only [hv,hb,hs]

theorem fsplit {V : RV} {G : RH} {e : RE} {f g : FInt}
    (hf : ∀ i ∈ V, g i < f i) (hu : ∀ a ∈ G, a.1.card = 2) (he : e.1 ⊆ V)
    (huv : e.1.card = 2) (hnot : e ∉ G) (hc : ftest V (insert e G) f g) :
    ftest V G f g ∨ ∀ q, 0 ≤ fcost V G f g q - fedge e q := by
  by_contra! hfails
  obtain ⟨hp,q,hq⟩ := hfails
  unfold ftest at hp
  push Not at hp
  obtain ⟨p,hp⟩ := hp
  have heach (r : FLab) : 0 ≤ fcost V G f g r + fneg (fedge e r) := by
    have ht := hc r
    unfold fcost at ht ⊢
    rw [Finset.sum_insert hnot] at ht
    omega
  have u0 : fedge e p < 0 := by
    have hh := heach p
    unfold fneg at hh
    omega
  have v : 0 < fedge e q := by
    have hh := heach q
    unfold fneg at hh
    omega
  have hb := fcostMix hf hu he p q
  have hl := heach (fun i => flo (p i) (q i))
  have hh := heach (fun i => fhi (p i) (q i))
  obtain ⟨u,w,hn,hw⟩ := fpair huv
  have hs : fneg (fedge e fun i => flo (p i) (q i)) + fneg (fedge e fun i => fhi (p i) (q i)) ≤
      (∑ v ∈ e.1, fbonus (p v) (q v)) - fedge e q + 1 := by
    simp [fedge,hw,hn] at u0 v ⊢
    exact fedgeGain (p u) (q u) (p w) (q w) u0 v
  have p' : fcost V G f g p + 1 ≤ 0 := by omega
  have q' : fcost V G f g q + 1 ≤ fedge e q := by omega
  linarith only [p',q',hb,hl,hh,hs]


def fshift (e : RE) (f : FInt) : FInt := fun i => f i - if i ∈ e.1 then 1 else 0

theorem fcostShift {V : RV} {e : RE} (he : e.1 ⊆ V) (G : RH) (f g : FInt) (p : FLab) :
    fcost V G (fshift e f) (fshift e g) p = fcost V G f g p - fedge e p := by
  have hd (v : ℕ) : fvert (fshift e f v) (fshift e g v) (p v) =
      fvert (f v) (g v) (p v) - if v ∈ e.1 then fval (p v) else 0 := by
    unfold fshift
    generalize p v = a
    by_cases h : v ∈ e.1 <;> fin_cases a <;> norm_num [fvert, fval, h] <;> omega
  unfold fcost fedge
  simp_rw [hd]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr he]
  omega

theorem fbuild {V : RV} (G : RH) (f g : FInt)
    (ht : ∀ i ∈ V, g i < f i) (he : ∀ e ∈ G, e.1 ⊆ V)
    (hu : ∀ e ∈ G, e.1.card = 2) (h : ftest V G f g) :
    ∃ F ⊆ G, ∀ i ∈ V, g i ≤ rdeg F i ∧ (rdeg F i : ℤ) ≤ f i := by
  induction G using Finset.induction_on generalizing f g with
  | empty =>
    refine ⟨∅,Finset.Subset.refl _,?_⟩
    intro i hi
    have htst (a : FSign) : 0 ≤ fvert (f i) (g i) a := by
      have hh := h (fun j => if j=i then a else 1)
      unfold fcost at hh
      rw [Finset.sum_empty, add_zero, Finset.sum_eq_single_of_mem i hi] at hh
      · simpa using hh
      · intro j _ hji
        norm_num [hji,fvert]
    have l := htst 0
    have u := htst 2
    norm_num [fvert,rdeg] at l u ⊢
    omega
  | @insert e G hn ih =>
    have hve := he e (Finset.mem_insert_self e G)
    have hev (z) (h : z ∈ G) := he z (Finset.mem_insert_of_mem h)
    have huv (z) (h : z ∈ G) := hu z (Finset.mem_insert_of_mem h)
    rcases fsplit ht huv hve (hu e (Finset.mem_insert_self e G)) hn h with h0 | h1
    · obtain ⟨F,hF,hv⟩ := ih f g ht hev huv h0
      exact ⟨F, hF.trans (Finset.subset_insert _ _), hv⟩
    have ht' : ∀ i ∈ V, fshift e g i < fshift e f i :=
      fun i hi => sub_lt_sub_right (ht i hi) _
    have hc : ftest V G (fshift e f) (fshift e g) := by
      intro p
      rw [fcostShift hve]
      exact h1 p
    obtain ⟨F,hF,hv⟩ := ih _ _ ht' hev huv hc
    refine ⟨insert e F, Finset.insert_subset_insert e hF,?_⟩
    intro i hi
    have hne : e ∉ F := fun h => hn (hF h)
    have ht := hv i hi
    by_cases hy : i ∈ e.1
    · simp [rdeg,Finset.filter_insert,hne,hy,fshift] at ht ⊢
      omega
    · simpa [rdeg,Finset.filter_insert,hy,fshift] using ht



theorem fswap {V : RV} {G : RH} (he : ∀ e ∈ G, e.1 ⊆ V) (z : ℕ → ℤ) :
    (∑ e ∈ G, ∑ i ∈ e.1, z i) = ∑ i ∈ V, z i * rdeg G i := by
  calc
    _ = ∑ e ∈ G, ∑ i ∈ V, if i ∈ e.1 then z i else 0 := by
      apply Finset.sum_congr rfl
      intro e h
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (he _ h)]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rfl

theorem fnecessary {V : RV} {G F : RH} {f g : FInt} (he : ∀ e ∈ G, e.1 ⊆ V)
    (hh : F ⊆ G) (h : ∀ i ∈ V, g i ≤ rdeg F i ∧ (rdeg F i : ℤ) ≤ f i) : ftest V G f g := by
  intro p
  have ha : ∑ e ∈ F, fedge e p ≤ ∑ i ∈ V, fvert (f i) (g i) (p i) := by
    unfold fedge
    rw [fswap (V:=V) (fun e h => he e (hh h)) (fun i => fval (p i))]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hg,hf⟩ := h i hi
    generalize p i = a
    fin_cases a <;> norm_num [fvert,fval] <;> omega
  have hb : ∑ e ∈ F, -fedge e p ≤ ∑ e ∈ G, fneg (fedge e p) := by
    apply le_trans (Finset.sum_le_sum (s:=F) (fun e _ => le_max_right (0:ℤ) (-fedge e p)))
    exact Finset.sum_le_sum_of_subset_of_nonneg hh (fun i _ _ => le_max_left _ _)
  rw [Finset.sum_neg_distrib] at hb
  unfold fcost
  linarith

def fposSet (V : RV) (p : FLab) := V.filter (fun i => p i = 2)
def fnegSet (V : RV) (p : FLab) := V.filter (fun i => p i = 0)
def fcutTerm (e : RE) (A B : RV) : ℤ :=
  if (e.1 ∩ A).Nonempty ∧ (e.1 ∩ B).Nonempty then 1 else 0

theorem finterTwo {u v : ℕ} {V : RV} {e : RE} (hu : u ∈ V) (hv : v ∈ V)
    (he : e.1 = {u,v}) (p : FLab) (i : FSign) :
    (e.1 ∩ V.filter (fun j => p j = i)).Nonempty ↔ p u=i ∨ p v=i := by
  constructor
  · rintro ⟨x,hx⟩
    rw [he, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hx
    rcases hx.1 with rfl|rfl
    · exact Or.inl hx.2.2
    · exact Or.inr hx.2.2
  · rintro (h|h)
    · exact ⟨u,by simp [he,hu,h]⟩
    · exact ⟨v,by simp [he,hv,h]⟩

theorem fcutOne {e : RE} {V : RV} (p : FLab) (he : e.1 ⊆ V) (hh : e.1.card = 2) :
    fneg (fedge e p) =
      (∑ i ∈ e.1, if p i = 0 then (1:ℤ) else 0) - fcutTerm e (fposSet V p) (fnegSet V p) := by
  obtain ⟨u,v,h,huv⟩ := fpair hh
  have hu : u ∈ V := he (by simp [huv])
  have hv : v ∈ V := he (by simp [huv])
  unfold fedge fcutTerm fposSet fnegSet
  simp only [finterTwo hu hv huv p]
  simp only [huv,Finset.sum_pair h]
  generalize p u = a
  generalize p v = b
  fin_cases a <;> fin_cases b <;> decide

theorem fcutCost {G : RH} {V : RV} (f g : FInt) (p : FLab)
    (he : ∀ e ∈ G, e.1 ⊆ V) (hu : ∀ e ∈ G, e.1.card = 2) :
    fcost V G f g p =
      (∑ s ∈ fposSet V p, f s) + (∑ t ∈ fnegSet V p, ((rdeg G t : ℤ) - g t)) -
      (rcut G (fposSet V p) (fnegSet V p)).card := by
  have hr := Finset.sum_congr (s₁:=G) rfl (fun e h => fcutOne p (he e h) (hu e h))
  rw [Finset.sum_sub_distrib,fswap he (fun i => if p i=0 then (1:ℤ) else 0)] at hr
  have hcut : (∑ e ∈ G, fcutTerm e (fposSet V p) (fnegSet V p)) =
      ((rcut G (fposSet V p) (fnegSet V p)).card:ℤ) := by
    unfold fcutTerm rcut
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [hcut] at hr
  unfold fcost
  rw [hr,← add_sub_assoc]
  congr 1
  unfold fposSet fnegSet
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  generalize p i = a
  fin_cases a <;> norm_num [fvert] <;> omega

theorem prove_claim_10 : claim_10 := by
  intro V G hG f g hfg
  have he := hG.1.1.1
  have hu : ∀ e ∈ G, e.1.card = 2 := hG.2
  constructor
  · rintro ⟨F,hF,h⟩ S hS T hT hst
    let p : FLab := fun i => if i ∈ S then 2 else if i ∈ T then 0 else 1
    have hp : fposSet V p = S := by
      ext i
      simp only [fposSet,Finset.mem_filter,p]
      by_cases h : i ∈ S
      · simp [h,hS h]
      · by_cases h' : i ∈ T <;> simp [h,h']
    have hn : fnegSet V p = T := by
      ext i
      simp only [fnegSet,Finset.mem_filter,p]
      by_cases h : i ∈ T
      · have t : i ∉ S := Finset.disjoint_right.mp hst h
        simp [h,t,hT h]
      · by_cases h' : i ∈ S <;> simp [h,h']
    have hs := fnecessary he hF h p
    rw [fcutCost f g p he hu,hp,hn] at hs
    exact sub_nonneg.mp hs
  · intro hh
    apply fbuild _ _ _ (fun i hi => (hfg i hi).2.1) he hu
    intro p
    rw [fcutCost f g p he hu]
    apply sub_nonneg.mpr
    apply hh _ (Finset.filter_subset _ _) _ (Finset.filter_subset _ _)
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have e : (2:FSign) = 0 := (Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2
    exact (by decide : (2:FSign) ≠ 0) e

end Audit.A3635
