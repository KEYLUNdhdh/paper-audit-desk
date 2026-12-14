import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s20

def listGcd (l : List ℕ) : ℕ := l.foldl Nat.gcd 0

def bigGcd (m k n : ℕ) (a : Fin m → ℕ) (b : Fin k → ℕ) : ℕ :=
  (((List.finRange m).map (fun j => a j - 1)) ++ ((List.finRange k).map (fun l => b l))).foldl Nat.gcd n

def divisorGcd (m k n : ℕ) (d : Fin m → ℕ) (w : Fin k → ℤ) : ℕ :=
  listGcd (((List.finRange m).map (fun j => n / d j)) ++ ((List.finRange k).map (fun l => Int.natAbs (w l))))

def IsDirichletMod (chi : ℕ → ℂ) (n : ℕ) : Prop :=
  (∀ a : ℕ, chi (a + n) = chi a) ∧
  (∀ a b : ℕ, Nat.Coprime a n → Nat.Coprime b n → chi (a * b) = chi a * chi b) ∧
  (∀ a : ℕ, ¬ Nat.Coprime a n → chi a = 0)

def MobConvId (t : ℕ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 t, if d ∣ t then ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (((t / d : ℕ)) : ℂ) else 0

def claim_1 : Prop :=
  ∀ (n m k : ℕ), 0 < n → 1 ≤ m → 1 ≤ k →
  ∀ (d : Fin m → ℕ) (chi chiStar : Fin m → ℕ → ℂ) (s : Fin m → ℤ) (w : Fin k → ℤ),
    (∀ j : Fin m, d j ∣ n) →
    (∀ j : Fin m, IsDirichletMod (chi j) n) →
    (∀ j : Fin m, IsDirichletMod (chiStar j) (d j)) →
    (∀ j : Fin m, ∀ a : ℕ, Nat.Coprime a n → chi j a = chiStar j a) →
    (∀ j : Fin m, s j = 1) →
    (∀ l : Fin k, w l = 0) →
    (∑ a : Fin m → Fin n, ∑ b : Fin k → Fin n,
        ((bigGcd m k n (fun j => (a j).val + 1) (fun l => (b l).val + 1) : ℕ) : ℂ) *
        (∏ j : Fin m, chi j ((a j).val + 1)) *
        (∏ l : Fin k, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w l : ℂ) * (((b l).val + 1 : ℕ) : ℂ) / (n : ℂ))))
    =
    (((Nat.totient n : ℕ) : ℂ) ^ m) *
    (∏ j : Fin m, chiStar j (Int.natAbs (s j))) *
    (∑ e ∈ Finset.Icc 1 n,
      if e ∣ divisorGcd m k n d w ∧ Nat.Coprime (n / e) (Int.natAbs (∏ j : Fin m, s j)) then
        ((e : ℕ) : ℂ) ^ k * MobConvId (n / e) / (((Nat.totient (n / e) : ℕ) : ℂ) ^ m)
      else 0)

end Audit.A3485s20
