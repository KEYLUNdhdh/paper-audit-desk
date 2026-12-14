import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3470

/-- 四元符号的 2-进位展开低位：α(c)。 -/
def gyAlpha (c : ZMod 4) : ZMod 2 := ((c.val % 2 : Nat) : ZMod 2)

/-- 四元符号的 2-进位展开高位：β(c)。 -/
def gyBeta (c : ZMod 4) : ZMod 2 := ((c.val / 2 : Nat) : ZMod 2)

/-- 第三位的 Gray 映射分量：γ(c) = α(c) + β(c)。 -/
def gyGamma (c : ZMod 4) : ZMod 2 := gyAlpha c + gyBeta c

/-- ZMod 4 上的 Lee 权重：0,1,2,3 分别为 0,1,2,1。 -/
def leeWt (c : ZMod 4) : Nat :=
  match c.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 1

/-- ZMod 2 上两个符号的汉明距离贡献。 -/
def hc (x y : ZMod 2) : Nat := if x = y then 0 else 1

/-- Gray 映射：把 n 位四元向量映成两段 n 位二元向量 (β 段, γ 段)，合起来即 2n 位二元向量。 -/
def grayPair {n : Nat} (v : Fin n → ZMod 4) : (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  (fun i => gyBeta (v i), fun i => gyGamma (v i))

/-- 二元字的汉明距离，写成两段之和。 -/
def hamPair {n : Nat} (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Nat :=
  (∑ i, hc (x.1 i) (y.1 i)) + (∑ i, hc (x.2 i) (y.2 i))

/-- 四元向量的 Lee 距离。 -/
def leeDist {n : Nat} (a b : Fin n → ZMod 4) : Nat := ∑ i, leeWt (a i - b i)

/-- 单坐标的等距性：由 Gray 表逐一核验 (16 种情形)。 -/
lemma gray_one : ∀ a b : ZMod 4,
    hc (gyBeta a) (gyBeta b) + hc (gyGamma a) (gyGamma b) = leeWt (a - b) := by
  decide

/-- 定理 Iso：Gray 映射是从 (Z4^n, Lee 距离) 到 (Z2^{2n}, 汉明距离) 的等距映射。 -/
def claim_1 : Prop := ∀ (n : Nat) (a b : Fin n → ZMod 4),
  hamPair (grayPair a) (grayPair b) = leeDist a b

theorem prove_claim_1 : claim_1 := by
  intro n a b
  change (∑ i : Fin n, hc (gyBeta (a i)) (gyBeta (b i))) +
         (∑ i : Fin n, hc (gyGamma (a i)) (gyGamma (b i))) =
         ∑ i : Fin n, leeWt (a i - b i)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact gray_one (a i) (b i)

end Audit.A3470
