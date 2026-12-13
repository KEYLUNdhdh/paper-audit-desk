import Mathlib

set_option autoImplicit false

namespace Audit.A2823s28

def qbinom (q : ℚ) (s t : ℤ) : ℚ :=
  if s < 0 ∨ t < 0 ∨ t > s then 0
  else if t = 0 then 1
  else ∏ i ∈ Finset.range t.toNat, ((q ^ (s - (i : ℤ)) - 1) / (q ^ ((i : ℤ) + 1) - 1))

def binomTwo (t : ℤ) : ℤ :=
  t * (t - 1) / 2

def hTrace {k m : ℕ} {F : Type} [Field F] (M : Matrix (Fin k) (Fin m) F) (h : ℕ)
    (hk : h ≤ k) (hm : k ≤ m) : F :=
  ∑ i : Fin h, M ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
    ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_le i.isLt hk) hm⟩

def claim_1 : Prop :=
  ∀ (q k m h r : ℕ) (F : Type) [Field F] [Fintype F],
    (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ q = p ^ e) →
    Fintype.card F = q →
    1 ≤ k →
    ∀ (hkm : k ≤ m) (hh1 : 1 ≤ h) (hhk : h ≤ k) (hrk : r ≤ k),
      ((Nat.card {M : Matrix (Fin k) (Fin m) F //
        M.rank = r ∧ hTrace M h hhk hkm = 0} : ℕ) : ℚ) =
        (1 / (q : ℚ)) *
          ∑ s ∈ Finset.range (k + 1),
            (((-1 : ℚ) ^ ((r : ℤ) - (s : ℤ))) *
              ((q : ℚ) ^ (((m : ℤ) * (s : ℤ)) + binomTwo ((r : ℤ) - (s : ℤ)))) *
              qbinom (q : ℚ) ((k : ℤ) - (s : ℤ)) ((k : ℤ) - (r : ℤ)) *
              (qbinom (q : ℚ) (k : ℤ) (s : ℤ) +
                ((q : ℚ) - 1) * qbinom (q : ℚ) ((k : ℤ) - (h : ℤ)) (s : ℤ)))

end Audit.A2823s28
