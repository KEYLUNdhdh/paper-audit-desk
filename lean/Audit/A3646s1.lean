import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3646s1

def T (s : ℕ) : ℕ :=
  (Finset.univ.filter (fun t : Fin s → Fin s → Bool =>
    (∀ a b : Fin s, t a a = false) ∧ (∀ a b : Fin s, a ≠ b → (t a b = true) ≠ (t b a = true))
  )).sup (fun t =>
    (Finset.univ.filter (fun abc : Fin s × Fin s × Fin s =>
      abc.1 ≠ abc.2.1 ∧ abc.2.1 ≠ abc.2.2 ∧ abc.1 ≠ abc.2.2 ∧
      t abc.1 abc.2.1 = true ∧ t abc.2.1 abc.2.2 = true ∧ t abc.2.2 abc.1 = true
    )).card)

def F_2 (s : ℕ) : ℕ :=
  (Finset.univ.filter (fun c : Fin s → Fin s → Bool =>
    (∀ a b : Fin s, c a b = c b a) ∧ (∀ a : Fin s, c a a = true)
  )).sup (fun c =>
    (Finset.univ.filter (fun abc : Fin s × Fin s × Fin s =>
      abc.1 < abc.2.1 ∧ abc.2.1 < abc.2.2 ∧
      c abc.1 abc.2.1 = true ∧ c abc.2.1 abc.2.2 = true ∧ c abc.1 abc.2.2 = false
    )).card)

def claim_1 : Prop := ∀ s : ℕ, 0 < s → F_2 s = T s

end Audit.A3646s1
