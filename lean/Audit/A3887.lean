import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Order
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3887

open Nat

/-- Lemma 3 (first statement): for a ≥ b ≥ 1,
    choose a 3 + choose b 3 ≤ choose (a+1) 3 + choose (b-1) 3. -/
def claim_1 : Prop :=
  ∀ a b : ℕ, 1 ≤ b → b ≤ a →
    a.choose 3 + b.choose 3 ≤ (a + 1).choose 3 + (b - 1).choose 3

theorem prove_claim_1 : claim_1 := by
  intro a b hb1 hba
  have ha1 : (a + 1).choose 3 = a.choose 2 + a.choose 3 := by
    simpa using (Nat.choose_succ_succ' a 2)
  have hb1c : b.choose 3 = (b - 1).choose 2 + (b - 1).choose 3 := by
    have h : (b - 1) + 1 = b := by omega
    simpa [h] using (Nat.choose_succ_succ' (b - 1) 2)
  have hmono : (b - 1).choose 2 ≤ a.choose 2 := by
    exact Nat.choose_le_choose 2 (by omega)
  rw [ha1, hb1c]
  omega

-- Move k units from y to x never decreases choose x 3 + choose y 3 (while y ≥ 1).
theorem l3_iter : ∀ (x y k : ℕ), 1 ≤ y → y ≤ x → k ≤ y →
    x.choose 3 + y.choose 3 ≤ (x + k).choose 3 + (y - k).choose 3 := by
  intro x y k hy1 hyx hky
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
      have hstep : x.choose 3 + y.choose 3 ≤ (x + 1).choose 3 + (y - 1).choose 3 :=
        prove_claim_1 x y hy1 hyx
      have hyx' : y - 1 ≤ x + 1 := by omega
      have hky' : k ≤ y - 1 := by omega
      have htail : (x + 1).choose 3 + (y - 1).choose 3 ≤
          (x + 1 + k).choose 3 + (y - 1 - k).choose 3 := by
        by_cases hzy : y - 1 = 0
        · have hkz : k = 0 := by omega
          simp [hkz]
        · exact ih (x + 1) (y - 1) (by omega) hyx' hky'
      calc
        x.choose 3 + y.choose 3 ≤ (x + 1).choose 3 + (y - 1).choose 3 := hstep
        _ ≤ (x + 1 + k).choose 3 + (y - 1 - k).choose 3 := htail
        _ = (x + (k + 1)).choose 3 + (y - (k + 1)).choose 3 := by
          have h1 : x + 1 + k = x + (k + 1) := by omega
          have h2 : y - 1 - k = y - (k + 1) := by omega
          rw [h1, h2]

/-- Lemma 3 (consequence): for positive a,b,c with max(a,b) ≤ c ≤ a+b,
    choose a 3 + choose b 3 ≤ choose c 3 + choose (a+b-c) 3. -/
def claim_2 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → max a b ≤ c → c ≤ a + b →
    a.choose 3 + b.choose 3 ≤ c.choose 3 + (a + b - c).choose 3

theorem prove_claim_2 : claim_2 := by
  intro a b c ha hb hmax hcab
  by_cases hab : b ≤ a
  · have hac : a ≤ c := le_trans (le_max_left a b) hmax
    let k := c - a
    have hk_le_b : k ≤ b := by omega
    have hmove := l3_iter a b k (by omega) hab hk_le_b
    have hca : a + k = c := by omega
    have hbc : b - k = a + b - c := by omega
    rw [hca, hbc] at hmove
    exact hmove
  · have hba : a ≤ b := by omega
    have hbc' : b ≤ c := le_trans (le_max_right a b) hmax
    let k := c - b
    have hk_le_a : k ≤ a := by omega
    have hmove := l3_iter b a k (by omega) hba hk_le_a
    have hcb : b + k = c := by omega
    have hac : a - k = a + b - c := by omega
    rw [hcb, hac] at hmove
    simpa [add_comm] using hmove

/-- Theorem 1 / Gan-Loh-Sudakov Conjecture: a graph on n vertices with maximum degree d
    has at most q*C(d+1,3)+C(r,3) triangles, where n = q(d+1)+r, 0 <= r <= d.
    Triangles are counted as 3-cliques (G.cliqueFinset 3). -/
def claim_3 : Prop :=
  ∀ (n d : ℕ), 0 < n → 0 < d →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v : Fin n, G.degree v ≤ d) →
      (G.cliqueFinset 3).card ≤ (n / (d + 1)) * (d + 1).choose 3 + (n % (d + 1)).choose 3

end Audit.A3887
