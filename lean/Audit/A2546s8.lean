import Mathlib

set_option autoImplicit false

namespace Audit.A2546s8

def Vset (m : ℕ) : Finset ℕ := Finset.Icc 1 m

def Wset (m : ℕ) : Finset (Finset ℕ) := (Vset m).powersetCard 2

def Cut (A B : Finset ℕ) : Finset (Finset ℕ) :=
  (A ×ˢ B).image (fun p => {p.1, p.2})

def Kfamily (m k : ℕ) : Finset (Finset (Finset ℕ)) :=
  ((Vset m).powersetCard (2 * k)).image (fun A => Cut A ((Vset m) \ A))

def claim_1 : Prop :=
  ∀ m k : ℕ, m = 4 * k →
    (∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ p ^ e = k) →
    Vset m = Finset.Icc 1 m ∧
    Wset m = (Vset m).powersetCard 2 ∧
    (∀ A B : Finset ℕ, A ∪ B = Vset m → Disjoint A B →
      ∀ w : Finset ℕ, w ∈ Cut A B ↔
        w ∈ Wset m ∧ (∃ a ∈ A, ∃ b ∈ B, w = {a, b})) ∧
    (∀ S : Finset (Finset ℕ), S ∈ Kfamily m k ↔
      ∃ A : Finset ℕ, A ⊆ Vset m ∧ A.card = 2 * k ∧
        (Vset m \ A).card = 2 * k ∧ S = Cut A (Vset m \ A)) ∧
    (∀ S : Finset (Finset ℕ), S ∈ Kfamily m k →
      S ⊆ Wset m ∧ S.card = m ^ 2 / 4) ∧
    (Wset m).card = m * (m - 1) / 2

end Audit.A2546s8
