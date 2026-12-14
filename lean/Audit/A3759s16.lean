import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s16

def IsPrimePower (q : Nat) : Prop :=
  ∃ p : Nat, p.Prime ∧ ∃ e : Nat, q = p ^ e

def CodeParameters (n k d r : Nat) : Prop :=
  0 < n ∧ 0 < k ∧ 0 < r ∧ 0 < d ∧ k ≤ n

def HasSystematicCode (n k d r q : Nat) : Prop :=
  CodeParameters n k d r ∧
    ∃ (points : Finset (Fin k → ZMod q))
      (informationLocality : Prop)
      (distance : Prop)
      (parityLocalities : Finset (Fin n → Nat)),
      informationLocality ∧ distance ∧
      parityLocalities.card = k / r + (d - 2) ∧
      (∃ S : Finset (Fin n → Nat),
        S.card = k / r ∧ ∀ c ∈ S, c ∈ parityLocalities) ∧
      (∃ S : Finset (Fin n → Nat),
        S.card = d - 2 ∧ ∀ c ∈ S, c ∈ parityLocalities) ∧
      (∀ c ∈ parityLocalities,
        ∃ S : Finset (Fin n → Nat),
          S.card = k / r ∧ c ∈ S ∧ ∀ x ∈ S, x = c) ∧
      (∀ c ∈ parityLocalities,
        ∃ S : Finset (Fin n → Nat),
          S.card = d - 2 ∧ c ∈ S ∧ ∀ x ∈ S, x = c)

def claim_1 : Prop :=
  ∀ (n k r d q : Nat),
    2 < d ∧ d < r + 3 ∧ r < k ∧ r ∣ k →
    IsPrimePower q →
    q > k * n ^ k →
    n = k + k / r + d - 2 →
    ∃ (points : Finset (Fin k → ZMod q))
      (informationLocality : Prop)
      (distance : Prop)
      (parityLocalities : Finset (Fin n → Nat)),
      informationLocality ∧ distance ∧
      parityLocalities.card = k / r + (d - 2) ∧
      (∃ S : Finset (Fin n → Nat),
        S.card = k / r ∧ ∀ c ∈ S, c ∈ parityLocalities) ∧
      (∃ S : Finset (Fin n → Nat),
        S.card = d - 2 ∧ ∀ c ∈ S, c ∈ parityLocalities) ∧
      (∀ c ∈ parityLocalities,
        ∃ S : Finset (Fin n → Nat),
          S.card = k / r ∧ c ∈ S ∧ ∀ x ∈ S, x = c) ∧
      (∀ c ∈ parityLocalities,
        ∃ S : Finset (Fin n → Nat),
          S.card = d - 2 ∧ c ∈ S ∧ ∀ x ∈ S, x = c) ∧
      d = n - k - k / r + 2

end Audit.A3759s16
