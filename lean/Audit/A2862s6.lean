import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2862s6

structure ChowData where
  Cls : Type
  cup : Cls → Cls → Cls
  deg : Cls → ℕ
  one : Cls
  pow : Cls → ℕ → Cls

structure MatroidData (n : ℕ) where
  rk : Finset (Fin (n + 1)) → ℕ
  r : ℕ
  rank_univ : rk Finset.univ = r + 1
  simple_loop : ∀ x, rk {x} = 1
  simple_parallel : ∀ x y, x ≠ y → rk {x, y} = 2

structure FanClasses (n : ℕ) extends ChowData where
  α : Cls
  CremStarα : Cls
  Δfan : (Finset (Fin (n + 1)) → ℕ) → Cls
  μ : (Finset (Fin (n + 1)) → ℕ) → ℕ → ℕ

def claim_1 : Prop :=
  ∀ (n : ℕ) (F : FanClasses n) (M : MatroidData n) (k : ℕ),
    F.μ M.rk k =
      F.deg (F.cup (F.cup (F.pow F.α (M.r - k)) (F.pow F.CremStarα k))
        (F.Δfan M.rk))

end Audit.A2862s6
