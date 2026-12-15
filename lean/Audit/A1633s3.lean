import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1633s3

open scoped BigOperators


-- 有限域上函数 F 在 a 处的导数 D_a F(x)=F(x+a)-F(x)
noncomputable def dF {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : K → K) (a x : K) : K := F (x + a) - F x

-- delta_F(a,b) = |{x | D_a F(x) = b}|
noncomputable def dfCount {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : K → K) (a b : K) : ℕ :=
  (Finset.univ.filter (fun x : K => dF F a x = b)).card

-- 微分均匀度 delta(F) = max {delta_F(a,b) | a ≠ 0, b}
noncomputable def diffUniformity {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : K → K) : ℕ :=
  (Finset.univ.filter (fun a : K => a ≠ 0)).sup (fun a =>
    Finset.univ.sup (fun b : K => dfCount F a b))

-- 简化的微分谱项：omega_i_bar = |{b | delta_F(1,b)=i}|
noncomputable def omegaBar {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : K → K) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun b : K => dfCount F (1:K) b = i)).card

-- Theorem 3 (arXiv 2408.17272)
def claim_1 : Prop := by
  classical
  exact (∀ (p n : ℕ) [Fact (Nat.Prime p)], p % 2 = 1 → n ≠ 0 →
    let K := GaloisField p n
    letI : Fintype K := Fintype.ofFinite K
    letI : DecidableEq K := Classical.decEq K
    let F : K → K := fun x => x ^ (p ^ n - 2)
    (p = 3 → diffUniformity F = 3) ∧
    (p ^ n % 3 = 2 → diffUniformity F = 2) ∧
    (p ^ n % 3 = 1 → diffUniformity F = 4))

end Audit.A1633s3
