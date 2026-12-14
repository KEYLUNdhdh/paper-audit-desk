import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3263s4

def IsLeftBrace (α : Type*) [AddCommGroup α] (m : α → α → α) : Prop :=
  (∀ a b c : α, m a (b + c) + a = m a b + m a c) ∧
  (∀ a b c : α, m (m a b) c = m a (m b c)) ∧
  (∀ a : α, m a 0 = a ∧ m 0 a = a) ∧
  (∀ a : α, ∃ b : α, m a b = 0 ∧ m b a = 0)

def Soc (α : Type*) [AddCommGroup α] (m : α → α → α) : Set α :=
  {a | ∀ b : α, m a b = a + b}

def BraceIso (α β : Type*) [AddCommGroup α] [AddCommGroup β]
    (m : α → α → α) (m' : β → β → β) : Prop :=
  ∃ e : α ≃ β, (∀ x y : α, e (x + y) = e x + e y) ∧
    ∀ x y : α, e (m x y) = m' (e x) (e y)

def MulIsoTo (α β : Type*) [AddCommGroup α] [Mul β] (m : α → α → α) : Prop :=
  ∃ e : α ≃ β, ∀ x y : α, e (m x y) = e x * e y

def MpC (p : ℕ) : Type :=
  ZMod p × ZMod p × ZMod p

instance (p : ℕ) : Mul (MpC p) :=
  ⟨fun a b => (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2 + a.1 * b.2.1)⟩

def M3C (p : ℕ) : Type :=
  ZMod (p ^ 2) × ZMod p

instance (p : ℕ) : Mul (M3C p) :=
  ⟨fun a b => (a.1 + (1 + (p : ZMod (p ^ 2))) ^ b.2.val * b.1, a.2 + b.2)⟩

def lift2 (p : ℕ) (x : ZMod p) : ZMod (p ^ 2) :=
  (x.val : ZMod (p ^ 2))

def down2 (p : ℕ) (x : ZMod (p ^ 2)) : ZMod p :=
  ZMod.castHom (⟨p, by ring⟩ : p ∣ p ^ 2) (ZMod p) x

def C2 {n : ℕ} (y : ZMod n) : ZMod n :=
  y * (y - 1) * (2 : ZMod n)⁻¹

def opA1_1 (p : ℕ) : ZMod (p ^ 3) → ZMod (p ^ 3) → ZMod (p ^ 3) :=
  fun x y => x + y

def opA1_2 (p : ℕ) : ZMod (p ^ 3) → ZMod (p ^ 3) → ZMod (p ^ 3) :=
  fun x y => x + y + (p : ZMod (p ^ 3)) * x * y

def opA1_3 (p : ℕ) : ZMod (p ^ 3) → ZMod (p ^ 3) → ZMod (p ^ 3) :=
  fun x y => x + y + ((p ^ 2 : ℕ) : ZMod (p ^ 3)) * x * y

def opA2_1 (p : ℕ) (ε : ZMod p) (lam : ℕ) :
    (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) :=
  fun a b => (a.1 + b.1,
    a.2 + b.2 + (p : ZMod (p ^ 2)) * (lift2 p ε * lift2 p a.1 + (lam : ZMod (p ^ 2)) * a.2) * lift2 p b.1
      + (p : ZMod (p ^ 2)) * a.2 * b.2)

def opA2_2 (p : ℕ) (lam : ℕ) :
    (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) :=
  fun a b => (a.1 + b.1,
    a.2 + b.2 + (p : ZMod (p ^ 2)) * (lift2 p a.1 + (lam : ZMod (p ^ 2)) * a.2) * lift2 p b.1
      + (p : ZMod (p ^ 2)) * a.2 * b.2)

def opA2_3 (p : ℕ) (lam : ℕ) :
    (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) :=
  fun a b => (a.1 + b.1,
    a.2 + b.2 + (p : ZMod (p ^ 2)) * (lam : ZMod (p ^ 2)) * a.2 * lift2 p b.1
      + (p : ZMod (p ^ 2)) * lift2 p a.1 * b.2)

def opA2_4 (p : ℕ) :
    (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) :=
  fun a b => (a.1 + b.1,
    a.2 + b.2 - (p : ZMod (p ^ 2)) * a.2 * lift2 p b.1
      + (p : ZMod (p ^ 2)) * (lift2 p a.1 + a.2) * b.2)

def opA2_5 (p : ℕ) (a0 : ℕ) :
    (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) :=
  fun a b => (a.1 + b.1 + down2 p (a.2 * b.2),
    a.2 + b.2 + (p : ZMod (p ^ 2)) * (a0 : ZMod (p ^ 2)) * a.2 * lift2 p b.1
      + (p : ZMod (p ^ 2)) * lift2 p a.1 * b.2
      + (p : ZMod (p ^ 2)) * ((a0 : ZMod (p ^ 2)) - 1) * C2 a.2 * b.2)

def opA2_6 (p : ℕ) (ε : ZMod p) (a0 : ℕ) :
    (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) :=
  fun a b => (a.1 + b.1 + down2 p (a.2 * b.2),
    a.2 + b.2 + (p : ZMod (p ^ 2)) * (a0 : ZMod (p ^ 2)) * a.2 * lift2 p b.1
      + (p : ZMod (p ^ 2)) * lift2 p ε * lift2 p a.1 * b.2
      + (p : ZMod (p ^ 2)) * ((a0 : ZMod (p ^ 2)) - lift2 p ε) * C2 a.2 * b.2)

def opA2_s2_1 (p : ℕ) :
    (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) :=
  fun a b => (a.1 + b.1, a.2 + b.2 + (p : ZMod (p ^ 2)) * lift2 p a.1 * b.2)

def opA2_s2_2 (p : ℕ) :
    (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) :=
  fun a b => (a.1 + b.1, a.2 + b.2 + (p : ZMod (p ^ 2)) * a.2 * b.2)

def opA2_s2_3 (p : ℕ) :
    (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) :=
  fun a b => (a.1 + b.1, a.2 + b.2 + (p : ZMod (p ^ 2)) * a.2 * lift2 p b.1)

def opA2_s2_4 (p : ℕ) :
    (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) :=
  fun a b => (a.1 + b.1, a.2 + b.2 + (p : ZMod (p ^ 2)) * lift2 p a.1 * lift2 p b.1)

def opA2_s2_5 (p : ℕ) :
    (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) :=
  fun a b => (a.1 + b.1,
    a.2 + b.2 + (p : ZMod (p ^ 2)) * (lift2 p a.1 + a.2) * lift2 p b.1)

def opA2_s2_6 (p : ℕ) :
    (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) :=
  fun a b => (a.1 + b.1 + down2 p (a.2 * b.2), a.2 + b.2)

def opA2_s2_7 (p : ℕ) :
    (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) :=
  fun a b => (a.1 + b.1 + down2 p (a.2 * b.2),
    a.2 + b.2 + (p : ZMod (p ^ 2)) * a.2 * lift2 p b.1 + (p : ZMod (p ^ 2)) * C2 a.2 * b.2)

def opA2_s2_8 (p : ℕ) (ε : ZMod p) :
    (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) :=
  fun a b => (a.1 + b.1 + down2 p (a.2 * b.2),
    a.2 + b.2 + (p : ZMod (p ^ 2)) * lift2 p ε * a.2 * lift2 p b.1
      + (p : ZMod (p ^ 2)) * lift2 p ε * C2 a.2 * b.2)

def opA2_triv (p : ℕ) :
    (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) :=
  fun a b => (a.1 + b.1, a.2 + b.2)

def opA3_1 (p : ℕ) :
    (ZMod p × ZMod p × ZMod p) → (ZMod p × ZMod p × ZMod p) → (ZMod p × ZMod p × ZMod p) :=
  fun a b => (a.1 + b.1 - a.2.2 * b.2.1 + a.2.1 * b.2.2, a.2.1 + b.2.1, a.2.2 + b.2.2)

def opA3_2 (p : ℕ) (lam : ℕ) :
    (ZMod p × ZMod p × ZMod p) → (ZMod p × ZMod p × ZMod p) → (ZMod p × ZMod p × ZMod p) :=
  fun a b => (a.1 + b.1 + (a.2.1 + (lam : ZMod p) * a.2.2) * b.2.1 + a.2.2 * b.2.2,
    a.2.1 + b.2.1, a.2.2 + b.2.2)

def opA3_3 (p : ℕ) (ε : ZMod p) (lam : ℕ) :
    (ZMod p × ZMod p × ZMod p) → (ZMod p × ZMod p × ZMod p) → (ZMod p × ZMod p × ZMod p) :=
  fun a b => (a.1 + b.1 + (ε * a.2.1 + (lam : ZMod p) * a.2.2) * b.2.1 + a.2.2 * b.2.2,
    a.2.1 + b.2.1, a.2.2 + b.2.2)

def opA3_4 (p : ℕ) (c : ZMod p) :
    (ZMod p × ZMod p × ZMod p) → (ZMod p × ZMod p × ZMod p) → (ZMod p × ZMod p × ZMod p) :=
  fun a b => (a.1 + b.1 + c * a.2.2 * b.2.1 + a.2.1 * b.2.2 + (c - 1) * C2 a.2.2 * b.2.2,
    a.2.1 + b.2.1 + a.2.2 * b.2.2, a.2.2 + b.2.2)

def opA3_s2_1 (p : ℕ) :
    (ZMod p × ZMod p × ZMod p) → (ZMod p × ZMod p × ZMod p) → (ZMod p × ZMod p × ZMod p) :=
  fun a b => (a.1 + b.1 + a.2.1 * b.2.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def opA3_s2_2 (p : ℕ) :
    (ZMod p × ZMod p × ZMod p) → (ZMod p × ZMod p × ZMod p) → (ZMod p × ZMod p × ZMod p) :=
  fun a b => (a.1 + b.1 + a.2.2 * b.2.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def opA3_s2_3 (p : ℕ) :
    (ZMod p × ZMod p × ZMod p) → (ZMod p × ZMod p × ZMod p) → (ZMod p × ZMod p × ZMod p) :=
  fun a b => (a.1 + b.1 + a.2.2 * b.2.1 + C2 a.2.2 * b.2.2,
    a.2.1 + b.2.1 + a.2.2 * b.2.2, a.2.2 + b.2.2)

def opA3_triv (p : ℕ) :
    (ZMod p × ZMod p × ZMod p) → (ZMod p × ZMod p × ZMod p) → (ZMod p × ZMod p × ZMod p) :=
  fun a b => (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def ListedA1 (p : ℕ) (m : ZMod (p ^ 3) → ZMod (p ^ 3) → ZMod (p ^ 3)) : Prop :=
  m = opA1_2 p ∨ m = opA1_3 p ∨ m = opA1_1 p

def ListedA2 (p : ℕ) (ε : ZMod p)
    (m : (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2))) : Prop :=
  (∃ lam : ℕ, lam ≤ (p - 1) / 2 ∧ m = opA2_1 p ε lam) ∨
  (∃ lam : ℕ, lam ≤ (p - 1) / 2 ∧ m = opA2_2 p lam) ∨
  (∃ lam : ℕ, 1 ≤ lam ∧ lam ≤ p - 1 ∧ m = opA2_3 p lam) ∨
  m = opA2_4 p ∨
  (∃ a0 : ℕ, a0 ≤ p - 1 ∧ m = opA2_5 p a0) ∨
  (∃ a0 : ℕ, a0 ≤ p - 1 ∧ m = opA2_6 p ε a0) ∨
  m = opA2_s2_1 p ∨ m = opA2_s2_2 p ∨ m = opA2_s2_3 p ∨ m = opA2_s2_4 p ∨
  m = opA2_s2_5 p ∨ m = opA2_s2_6 p ∨ m = opA2_s2_7 p ∨ m = opA2_s2_8 p ε ∨
  m = opA2_triv p

def ListedA3 (p : ℕ) (ε : ZMod p)
    (m : (ZMod p × ZMod p × ZMod p) → (ZMod p × ZMod p × ZMod p) → (ZMod p × ZMod p × ZMod p)) : Prop :=
  m = opA3_1 p ∨
  (∃ lam : ℕ, lam ≤ (p - 1) / 2 ∧ m = opA3_2 p lam) ∨
  (∃ lam : ℕ, lam ≤ (p - 1) / 2 ∧ m = opA3_3 p ε lam) ∨
  (∃ c : ZMod p, m = opA3_4 p c) ∨
  m = opA3_s2_1 p ∨ m = opA3_s2_2 p ∨ m = opA3_s2_3 p ∨ m = opA3_triv p

def claim_1 : Prop :=
  ∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ ε : ZMod p, (¬ ∃ x : ZMod p, x * x = ε) →
    (∀ (α : Type*) [AddCommGroup α] (m : α → α → α), IsLeftBrace α m → Nat.card α = p ^ 3 →
      ((∃ e : α ≃ ZMod (p ^ 3), ∀ x y : α, e (x + y) = e x + e y) ∧
        ∃ m' : ZMod (p ^ 3) → ZMod (p ^ 3) → ZMod (p ^ 3), ListedA1 p m' ∧ BraceIso α (ZMod (p ^ 3)) m m') ∨
      ((∃ e : α ≃ (ZMod p × ZMod (p ^ 2)), ∀ x y : α, e (x + y) = e x + e y) ∧
        ∃ m' : (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)) → (ZMod p × ZMod (p ^ 2)),
          ListedA2 p ε m' ∧ BraceIso α (ZMod p × ZMod (p ^ 2)) m m') ∨
      ((∃ e : α ≃ (ZMod p × ZMod p × ZMod p), ∀ x y : α, e (x + y) = e x + e y) ∧
        ∃ m' : (ZMod p × ZMod p × ZMod p) → (ZMod p × ZMod p × ZMod p) → (ZMod p × ZMod p × ZMod p),
          ListedA3 p ε m' ∧ BraceIso α (ZMod p × ZMod p × ZMod p) m m')) ∧
    (IsLeftBrace (ZMod (p ^ 3)) (opA1_2 p) ∧ Nat.card ↥(Soc (ZMod (p ^ 3)) (opA1_2 p)) = p ∧
      MulIsoTo (ZMod (p ^ 3)) (Multiplicative (ZMod (p ^ 3))) (opA1_2 p)) ∧
    (IsLeftBrace (ZMod (p ^ 3)) (opA1_3 p) ∧ Nat.card ↥(Soc (ZMod (p ^ 3)) (opA1_3 p)) = p ^ 2 ∧
      MulIsoTo (ZMod (p ^ 3)) (Multiplicative (ZMod (p ^ 3))) (opA1_3 p)) ∧
    (IsLeftBrace (ZMod (p ^ 3)) (opA1_1 p) ∧ Nat.card ↥(Soc (ZMod (p ^ 3)) (opA1_1 p)) = p ^ 3 ∧
      MulIsoTo (ZMod (p ^ 3)) (Multiplicative (ZMod (p ^ 3))) (opA1_1 p)) ∧
    (∀ lam : ℕ, lam ≤ (p - 1) / 2 → IsLeftBrace (ZMod p × ZMod (p ^ 2)) (opA2_1 p ε lam) ∧
      Nat.card ↥(Soc (ZMod p × ZMod (p ^ 2)) (opA2_1 p ε lam)) = p ∧
      (lam = 0 → MulIsoTo (ZMod p × ZMod (p ^ 2)) (Multiplicative (ZMod p × ZMod (p ^ 2))) (opA2_1 p ε lam)) ∧
      (lam ≠ 0 → MulIsoTo (ZMod p × ZMod (p ^ 2)) (M3C p) (opA2_1 p ε lam))) ∧
    (∀ lam : ℕ, lam ≤ (p - 1) / 2 → IsLeftBrace (ZMod p × ZMod (p ^ 2)) (opA2_2 p lam) ∧
      Nat.card ↥(Soc (ZMod p × ZMod (p ^ 2)) (opA2_2 p lam)) = p ∧
      (lam = 0 → MulIsoTo (ZMod p × ZMod (p ^ 2)) (Multiplicative (ZMod p × ZMod (p ^ 2))) (opA2_2 p lam)) ∧
      (lam ≠ 0 → MulIsoTo (ZMod p × ZMod (p ^ 2)) (M3C p) (opA2_2 p lam))) ∧
    (∀ lam : ℕ, 1 ≤ lam ∧ lam ≤ p - 1 → IsLeftBrace (ZMod p × ZMod (p ^ 2)) (opA2_3 p lam) ∧
      Nat.card ↥(Soc (ZMod p × ZMod (p ^ 2)) (opA2_3 p lam)) = p ∧
      (lam = 1 → MulIsoTo (ZMod p × ZMod (p ^ 2)) (Multiplicative (ZMod p × ZMod (p ^ 2))) (opA2_3 p lam)) ∧
      (lam ≠ 1 → MulIsoTo (ZMod p × ZMod (p ^ 2)) (M3C p) (opA2_3 p lam))) ∧
    (IsLeftBrace (ZMod p × ZMod (p ^ 2)) (opA2_4 p) ∧
      Nat.card ↥(Soc (ZMod p × ZMod (p ^ 2)) (opA2_4 p)) = p ∧
      MulIsoTo (ZMod p × ZMod (p ^ 2)) (M3C p) (opA2_4 p)) ∧
    (∀ a0 : ℕ, a0 ≤ p - 1 → IsLeftBrace (ZMod p × ZMod (p ^ 2)) (opA2_5 p a0) ∧
      Nat.card ↥(Soc (ZMod p × ZMod (p ^ 2)) (opA2_5 p a0)) = p ∧
      (p ≠ 3 → ((a0 : ZMod p) = 1 → MulIsoTo (ZMod p × ZMod (p ^ 2)) (Multiplicative (ZMod p × ZMod (p ^ 2))) (opA2_5 p a0)) ∧
        ((a0 : ZMod p) ≠ 1 → MulIsoTo (ZMod p × ZMod (p ^ 2)) (M3C p) (opA2_5 p a0))) ∧
      (p = 3 → ((a0 : ZMod p) = 1 → MulIsoTo (ZMod p × ZMod (p ^ 2)) (Multiplicative (ZMod 3 × ZMod 9)) (opA2_5 p a0)) ∧
        ((a0 : ZMod p) = -1 → MulIsoTo (ZMod p × ZMod (p ^ 2)) (MpC p) (opA2_5 p a0)) ∧
        ((a0 : ZMod p) = 0 → MulIsoTo (ZMod p × ZMod (p ^ 2)) (M3C p) (opA2_5 p a0)))) ∧
    (∀ a0 : ℕ, a0 ≤ p - 1 → IsLeftBrace (ZMod p × ZMod (p ^ 2)) (opA2_6 p ε a0) ∧
      Nat.card ↥(Soc (ZMod p × ZMod (p ^ 2)) (opA2_6 p ε a0)) = p ∧
      (p ≠ 3 → ((a0 : ZMod p) = ε → MulIsoTo (ZMod p × ZMod (p ^ 2)) (Multiplicative (ZMod p × ZMod (p ^ 2))) (opA2_6 p ε a0)) ∧
        ((a0 : ZMod p) ≠ ε → MulIsoTo (ZMod p × ZMod (p ^ 2)) (M3C p) (opA2_6 p ε a0))) ∧
      (p = 3 → ((a0 : ZMod p) = 1 → MulIsoTo (ZMod p × ZMod (p ^ 2)) (M3C p) (opA2_6 p ε a0)) ∧
        ((a0 : ZMod p) = -1 → MulIsoTo (ZMod p × ZMod (p ^ 2)) (Multiplicative (ZMod p × ZMod p × ZMod p)) (opA2_6 p ε a0)) ∧
        ((a0 : ZMod p) = 0 → MulIsoTo (ZMod p × ZMod (p ^ 2)) (M3C p) (opA2_6 p ε a0)))) ∧
    (IsLeftBrace (ZMod p × ZMod (p ^ 2)) (opA2_s2_1 p) ∧
      Nat.card ↥(Soc (ZMod p × ZMod (p ^ 2)) (opA2_s2_1 p)) = p ^ 2 ∧
      MulIsoTo (ZMod p × ZMod (p ^ 2)) (M3C p) (opA2_s2_1 p)) ∧
    (IsLeftBrace (ZMod p × ZMod (p ^ 2)) (opA2_s2_2 p) ∧
      Nat.card ↥(Soc (ZMod p × ZMod (p ^ 2)) (opA2_s2_2 p)) = p ^ 2 ∧
      MulIsoTo (ZMod p × ZMod (p ^ 2)) (Multiplicative (ZMod p × ZMod (p ^ 2))) (opA2_s2_2 p)) ∧
    (IsLeftBrace (ZMod p × ZMod (p ^ 2)) (opA2_s2_3 p) ∧
      Nat.card ↥(Soc (ZMod p × ZMod (p ^ 2)) (opA2_s2_3 p)) = p ^ 2 ∧
      MulIsoTo (ZMod p × ZMod (p ^ 2)) (M3C p) (opA2_s2_3 p)) ∧
    (IsLeftBrace (ZMod p × ZMod (p ^ 2)) (opA2_s2_4 p) ∧
      Nat.card ↥(Soc (ZMod p × ZMod (p ^ 2)) (opA2_s2_4 p)) = p ^ 2 ∧
      MulIsoTo (ZMod p × ZMod (p ^ 2)) (Multiplicative (ZMod p × ZMod (p ^ 2))) (opA2_s2_4 p)) ∧
    (IsLeftBrace (ZMod p × ZMod (p ^ 2)) (opA2_s2_5 p) ∧
      Nat.card ↥(Soc (ZMod p × ZMod (p ^ 2)) (opA2_s2_5 p)) = p ^ 2 ∧
      MulIsoTo (ZMod p × ZMod (p ^ 2)) (M3C p) (opA2_s2_5 p)) ∧
    (IsLeftBrace (ZMod p × ZMod (p ^ 2)) (opA2_s2_6 p) ∧
      Nat.card ↥(Soc (ZMod p × ZMod (p ^ 2)) (opA2_s2_6 p)) = p ^ 2 ∧
      MulIsoTo (ZMod p × ZMod (p ^ 2)) (Multiplicative (ZMod p × ZMod (p ^ 2))) (opA2_s2_6 p)) ∧
    (IsLeftBrace (ZMod p × ZMod (p ^ 2)) (opA2_s2_7 p) ∧
      Nat.card ↥(Soc (ZMod p × ZMod (p ^ 2)) (opA2_s2_7 p)) = p ^ 2 ∧
      MulIsoTo (ZMod p × ZMod (p ^ 2)) (M3C p) (opA2_s2_7 p)) ∧
    (IsLeftBrace (ZMod p × ZMod (p ^ 2)) (opA2_s2_8 p ε) ∧
      Nat.card ↥(Soc (ZMod p × ZMod (p ^ 2)) (opA2_s2_8 p ε)) = p ^ 2 ∧
      MulIsoTo (ZMod p × ZMod (p ^ 2)) (M3C p) (opA2_s2_8 p ε)) ∧
    (IsLeftBrace (ZMod p × ZMod (p ^ 2)) (opA2_triv p) ∧
      Nat.card ↥(Soc (ZMod p × ZMod (p ^ 2)) (opA2_triv p)) = p ^ 3 ∧
      MulIsoTo (ZMod p × ZMod (p ^ 2)) (M3C p) (opA2_triv p)) ∧
    (IsLeftBrace (ZMod p × ZMod p × ZMod p) (opA3_1 p) ∧
      Nat.card ↥(Soc (ZMod p × ZMod p × ZMod p) (opA3_1 p)) = p ∧
      MulIsoTo (ZMod p × ZMod p × ZMod p) (MpC p) (opA3_1 p)) ∧
    (∀ lam : ℕ, lam ≤ (p - 1) / 2 → IsLeftBrace (ZMod p × ZMod p × ZMod p) (opA3_2 p lam) ∧
      Nat.card ↥(Soc (ZMod p × ZMod p × ZMod p) (opA3_2 p lam)) = p ∧
      (lam = 0 → MulIsoTo (ZMod p × ZMod p × ZMod p) (Multiplicative (ZMod p × ZMod p × ZMod p)) (opA3_2 p lam)) ∧
      (lam ≠ 0 → MulIsoTo (ZMod p × ZMod p × ZMod p) (MpC p) (opA3_2 p lam))) ∧
    (∀ lam : ℕ, lam ≤ (p - 1) / 2 → IsLeftBrace (ZMod p × ZMod p × ZMod p) (opA3_3 p ε lam) ∧
      Nat.card ↥(Soc (ZMod p × ZMod p × ZMod p) (opA3_3 p ε lam)) = p ∧
      (lam = 0 → MulIsoTo (ZMod p × ZMod p × ZMod p) (Multiplicative (ZMod p × ZMod p × ZMod p)) (opA3_3 p ε lam)) ∧
      (lam ≠ 0 → MulIsoTo (ZMod p × ZMod p × ZMod p) (MpC p) (opA3_3 p ε lam))) ∧
    (∀ c : ZMod p, IsLeftBrace (ZMod p × ZMod p × ZMod p) (opA3_4 p c) ∧
      Nat.card ↥(Soc (ZMod p × ZMod p × ZMod p) (opA3_4 p c)) = p ∧
      (p = 3 → (c = 0 → MulIsoTo (ZMod p × ZMod p × ZMod p) (MpC p) (opA3_4 p c)) ∧
        (c = 1 → MulIsoTo (ZMod p × ZMod p × ZMod p) (Multiplicative (ZMod 3 × ZMod 9)) (opA3_4 p c)) ∧
        (c ≠ 0 ∧ c ≠ 1 → MulIsoTo (ZMod p × ZMod p × ZMod p) (M3C p) (opA3_4 p c))) ∧
      (p ≠ 3 → (c = 1 → MulIsoTo (ZMod p × ZMod p × ZMod p) (Multiplicative (ZMod p × ZMod p × ZMod p)) (opA3_4 p c)) ∧
        (c ≠ 1 → MulIsoTo (ZMod p × ZMod p × ZMod p) (MpC p) (opA3_4 p c)))) ∧
    (IsLeftBrace (ZMod p × ZMod p × ZMod p) (opA3_s2_1 p) ∧
      Nat.card ↥(Soc (ZMod p × ZMod p × ZMod p) (opA3_s2_1 p)) = p ^ 2 ∧
      MulIsoTo (ZMod p × ZMod p × ZMod p) (Multiplicative (ZMod p × ZMod p × ZMod p)) (opA3_s2_1 p)) ∧
    (IsLeftBrace (ZMod p × ZMod p × ZMod p) (opA3_s2_2 p) ∧
      Nat.card ↥(Soc (ZMod p × ZMod p × ZMod p) (opA3_s2_2 p)) = p ^ 2 ∧
      MulIsoTo (ZMod p × ZMod p × ZMod p) (MpC p) (opA3_s2_2 p)) ∧
    (IsLeftBrace (ZMod p × ZMod p × ZMod p) (opA3_s2_3 p) ∧
      Nat.card ↥(Soc (ZMod p × ZMod p × ZMod p) (opA3_s2_3 p)) = p ^ 2 ∧
      (p = 3 → MulIsoTo (ZMod p × ZMod p × ZMod p) (M3C p) (opA3_s2_3 p)) ∧
      (p ≠ 3 → MulIsoTo (ZMod p × ZMod p × ZMod p) (MpC p) (opA3_s2_3 p))) ∧
    (IsLeftBrace (ZMod p × ZMod p × ZMod p) (opA3_triv p) ∧
      Nat.card ↥(Soc (ZMod p × ZMod p × ZMod p) (opA3_triv p)) = p ^ 3 ∧
      MulIsoTo (ZMod p × ZMod p × ZMod p) (Multiplicative (ZMod p × ZMod p × ZMod p)) (opA3_triv p))

end Audit.A3263s4
