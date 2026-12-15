import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3048s3

def IsToepN (n : ℕ) (T : ℕ → ℕ → ℂ) : Prop :=
  ∃ t : ℤ → ℂ, ∀ i j : ℕ, i < n → j < n → T i j = t ((i : ℤ) - (j : ℤ))
def IsCircN (m : ℕ) (C : ℕ → ℕ → ℂ) : Prop :=
  ∃ c : ZMod m → ℂ, ∀ i j : ℕ, i < m → j < m → C i j = c ((i : ZMod m) - (j : ZMod m))
def QuadN (n : ℕ) (T : ℕ → ℕ → ℂ) (v : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, (starRingEnd ℂ) (v i) * T i.val j.val * v j
def PosSemidefN (n : ℕ) (T : ℕ → ℕ → ℂ) : Prop :=
  ∀ v : Fin n → ℂ, (QuadN n T v).im = 0 ∧ 0 ≤ (QuadN n T v).re
def CPCompression (n m : ℕ) : Prop :=
  ∀ (k : ℕ) (Z : ℕ → ℕ → ℂ),
    (∀ bi bj : ℕ, IsCircN m (fun i j : ℕ => Z (bi * m + i) (bj * m + j))) →
    PosSemidefN (k * m) Z →
    PosSemidefN (k * n) (fun a b : ℕ => Z ((a / n) * m + a % n) ((b / n) * m + b % n))
def claim_1 : Prop :=
  ∀ (n m : ℕ), (m : ℤ) ≥ 2 * (n : ℤ) - 1 →
    ∀ T : ℕ → ℕ → ℂ, IsToepN n T →
      ∃ C : ℕ → ℕ → ℂ, IsCircN m C ∧
        (∀ i j : ℕ, i < n → j < n → T i j = C i j) ∧ CPCompression n m

end Audit.A3048s3
