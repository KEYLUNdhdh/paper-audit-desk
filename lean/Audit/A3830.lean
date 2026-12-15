import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3830

/-- ⟨N, K, Z_x, Z_y⟩-LPNF（第 II-C 节）：对所有整数 -Z_y < b < Z_y、-Z_x < a < Z_x、a ≠ 0，
方程 f(x+a) - f(x) = b 在 ℤ_N 里最多一个解（写成：两个解必相等）。 -/
def IsLPNF (N K Zx Zy : ℕ) (f : ZMod N → ZMod K) : Prop :=
  ∀ a b : ℤ, -(Zx : ℤ) < a → a < (Zx : ℤ) → a ≠ 0 → -(Zy : ℤ) < b → b < (Zy : ℤ) →
    ∀ x y : ZMod N, f (x + (a : ZMod N)) - f x = (b : ZMod K) →
      f (y + (a : ZMod N)) - f y = (b : ZMod K) → x = y

/-- 论文 Lemma 3 / Theorem 1 / Construction 2 的共同前提：
K = ∏ p_i^{e_i}（s ≥ 1，p_i 两两不同的奇素数，e_i ≥ 1），
E = lcm{φ(p_i^{e_i})} = N·R，N ≥ 2。 -/
def StdHyp (s : ℕ) (p e : Fin s → ℕ) (K N R : ℕ) : Prop :=
  1 ≤ s ∧ Function.Injective p ∧ (∀ i, Nat.Prime (p i) ∧ p i ≠ 2) ∧ (∀ i, 1 ≤ e i) ∧
    K = ∏ i, p i ^ e i ∧
    Finset.univ.lcm (fun i => Nat.totient (p i ^ e i)) = N * R ∧ 2 ≤ N

/-- Z_x 是 min{(p_i - 1)/gcd(p_i - 1, R)}：写成「取到某个 i 的值，且不大于所有 i 的值」。 -/
def IsZx (s : ℕ) (p : Fin s → ℕ) (R Zx : ℕ) : Prop :=
  (∃ i, Zx = (p i - 1) / Nat.gcd (p i - 1) R) ∧ ∀ i, Zx ≤ (p i - 1) / Nat.gcd (p i - 1) R

/-- Lemma 3：ℤ_K^* 里存在 N 阶元。 -/
def claim_1 : Prop :=
  ∀ (s : ℕ) (p e : Fin s → ℕ) (K N R : ℕ), StdHyp s p e K N R →
    ∃ α : (ZMod K)ˣ, orderOf α = N

/-- Theorem 1 (i)：α 是 ℤ_K^* 中任一 N 阶元，f(x) = α^x 是 ⟨N, K, Z_x, K⟩-LPNF。 -/
def claim_2 : Prop :=
  ∀ (s : ℕ) (p e : Fin s → ℕ) (K N R : ℕ), StdHyp s p e K N R →
    ∀ α : (ZMod K)ˣ, orderOf α = N →
    ∀ Zx : ℕ, IsZx s p R Zx →
      IsLPNF N K Zx K (fun x : ZMod N => (α : ZMod K) ^ x.val)

/-- Theorem 1 (ii)：同样的 f 是 ⟨N, K, N, p⟩-LPNF，p 是 K 的最小素因子。 -/
def claim_3 : Prop :=
  ∀ (s : ℕ) (p e : Fin s → ℕ) (K N R : ℕ), StdHyp s p e K N R →
    ∀ α : (ZMod K)ˣ, orderOf α = N →
      IsLPNF N K N (Nat.minFac K) (fun x : ZMod N => (α : ZMod K) ^ x.val)

/-- Theorem 2（Construction 2）：K_1 ≥ K，f : ℤ_N → ℤ_{K_1}，f(x) = ⟨α^x⟩_K
（α^x 模 K 的最小正代表元，再看作 ℤ_{K_1} 的元素），
则 f 是 ⟨N, K_1, Z_x, K_1 - K + 2⟩-LPNF。 -/
def claim_4 : Prop :=
  ∀ (s : ℕ) (p e : Fin s → ℕ) (K N R : ℕ), StdHyp s p e K N R →
    ∀ α : (ZMod K)ˣ, orderOf α = N →
    ∀ K₁ : ℕ, K ≤ K₁ →
    ∀ Zx : ℕ, IsZx s p R Zx →
      IsLPNF N K₁ Zx (K₁ - K + 2)
        (fun x : ZMod N => ((((α : ZMod K) ^ x.val).val : ℕ) : ZMod K₁))

/-- K = 35 = 5·7，α = 2：模 5 阶 4，模 7 阶 3，在 ℤ_35^* 里阶 12。 -/
def α35 : (ZMod 35)ˣ := ZMod.unitOfCoprime 2 (by norm_num)

theorem α35_val : ((α35 : (ZMod 35)ˣ) : ZMod 35) = 2 := rfl

theorem α35_order : orderOf α35 = 12 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by ext; rw [Units.val_pow_eq_pow_val, α35_val]; decide, ?_⟩
  intro m hm hm0 h
  have h' := congrArg (fun u : (ZMod 35)ˣ => (u : ZMod 35)) h
  simp only [Units.val_pow_eq_pow_val, α35_val, Units.val_one] at h'
  interval_cases m <;> revert h' <;> decide

theorem std35 : StdHyp 2 ![5, 7] ![1, 1] 35 12 1 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> simp
  · simp [Fin.prod_univ_two]
  · rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} from rfl]
    simp [Finset.lcm_insert, Finset.lcm_singleton]
    decide

theorem zx35 : IsZx 2 ![5, 7] 1 4 := by
  refine ⟨⟨0, by simp⟩, ?_⟩
  intro i; fin_cases i <;> simp

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  have := h 2 ![5, 7] ![1, 1] 35 12 1 std35 α35 α35_order 4 zx35 3 7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 4
    (by rw [α35_val]; decide) (by rw [α35_val]; decide)
  exact absurd this (by decide)

theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  have := h 2 ![5, 7] ![1, 1] 35 12 1 std35 α35 α35_order 41 (by norm_num) 4 zx35 3 7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 4
    (by rw [α35_val]; decide) (by rw [α35_val]; decide)
  exact absurd this (by decide)

end Audit.A3830
