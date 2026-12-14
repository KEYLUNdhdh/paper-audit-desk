import Mathlib

set_option autoImplicit false

namespace Audit.A3263s2

def IsLeftBrace {A : Type} [AddCommGroup A] (op : A → A → A) : Prop :=
  (∀ a b c : A, op (op a b) c = op a (op b c)) ∧ (∀ a : A, op a 0 = a) ∧
  (∀ a : A, op 0 a = a) ∧ (∀ a : A, ∃ b : A, op a b = 0 ∧ op b a = 0) ∧
  (∀ a b c : A, op a (b + c) + a = op a b + op a c)
def SocCardEq {A : Type} [AddCommGroup A] (op : A → A → A) (n : Nat) : Prop :=
  Nat.card {a : A // ∀ b : A, op a b = a + b} = n
def BraceIso {A : Type} [AddCommGroup A] (opA : A → A → A) {B : Type} [AddCommGroup B] (opB : B → B → B) : Prop :=
  ∃ e : A ≃ B, (∀ x y : A, e (x + y) = e x + e y) ∧ ∀ x y : A, e (opA x y) = opB (e x) (e y)
def MultIso {A : Type} [AddCommGroup A] (op : A → A → A) {T : Type} [Group T] : Prop :=
  ∃ e : A ≃ T, ∀ x y : A, e (op x y) = e x * e y
def MultIsoCyc (n : Nat) {A : Type} [AddCommGroup A] (op : A → A → A) : Prop :=
  MultIso (T := Multiplicative (ZMod n)) op
def MultIsoProdGen (a b : Nat) {A : Type} [AddCommGroup A] (op : A → A → A) : Prop :=
  MultIso (T := Multiplicative (ZMod a × ZMod b)) op
def IsD4 (T : Type) [Group T] [Fintype T] : Prop :=
  Nat.card T = 8 ∧ ∃ x y : T, x ^ 2 = 1 ∧ y ^ 4 = 1 ∧ y * x = x * y ^ 3 ∧
  ∀ g : T, ∃ i j : Nat, i < 2 ∧ j < 4 ∧ g = x ^ i * y ^ j
def MultIsoD4 {A : Type} [AddCommGroup A] (op : A → A → A) : Prop :=
  ∃ (T : Type) (instG : Group T) (instF : Fintype T), @IsD4 T instG instF ∧ @MultIso A _ op T instG
def IsQ (T : Type) [Group T] [Fintype T] : Prop :=
  Nat.card T = 8 ∧ ∃ x y : T, x ^ 2 = y ^ 2 ∧ x ^ 4 = 1 ∧ y ^ 4 = 1 ∧ y⁻¹ * x * y = x⁻¹ ∧
  ∀ g : T, ∃ i j : Nat, i < 4 ∧ j < 2 ∧ g = x ^ i * y ^ j
def MultIsoQ {A : Type} [AddCommGroup A] (op : A → A → A) : Prop :=
  ∃ (T : Type) (instG : Group T) (instF : Fintype T), @IsQ T instG instF ∧ @MultIso A _ op T instG
def ListedCycP (p : Nat) (op : ZMod p → ZMod p → ZMod p) : Prop :=
  IsLeftBrace op ∧ SocCardEq op p ∧ op = (fun x1 x2 : ZMod p => x1 + x2) ∧ MultIsoCyc p op
def ListedCycP2 (p : Nat) (op : ZMod (p ^ 2) → ZMod (p ^ 2) → ZMod (p ^ 2)) : Prop :=
  IsLeftBrace op ∧ ((SocCardEq op (p ^ 2) ∧ op = (fun x1 x2 : ZMod (p ^ 2) => x1 + x2) ∧ MultIsoCyc (p ^ 2) op) ∨
  (SocCardEq op p ∧ op = (fun x1 x2 : ZMod (p ^ 2) => x1 + x2 + (p : ZMod (p ^ 2)) * x1 * x2) ∧
   (p = 2 → MultIsoProdGen 2 2 op) ∧ (p ≠ 2 → MultIsoCyc (p ^ 2) op)))
def ListedSq (p : Nat) (op : (ZMod p × ZMod p) → (ZMod p × ZMod p) → (ZMod p × ZMod p)) : Prop :=
  IsLeftBrace op ∧ ((SocCardEq op (p ^ 2) ∧ op = (fun ⟨x1, y1⟩ ⟨x2, y2⟩ => (x1 + x2, y1 + y2)) ∧ MultIsoProdGen p p op) ∨
  (SocCardEq op p ∧ op = (fun ⟨x1, y1⟩ ⟨x2, y2⟩ => (x1 + x2 + y1 * y2, y1 + y2)) ∧
   (p = 2 → MultIsoCyc 4 op) ∧ (p ≠ 2 → MultIsoProdGen p p op)))
def claim_1 : Prop :=
  ∀ p : Nat, Nat.Prime p →
  ((ListedCycP p (fun x1 x2 : ZMod p => x1 + x2)) ∧
   (ListedCycP2 p (fun x1 x2 : ZMod (p ^ 2) => x1 + x2)) ∧
   (ListedCycP2 p (fun x1 x2 : ZMod (p ^ 2) => x1 + x2 + (p : ZMod (p ^ 2)) * x1 * x2)) ∧
   (ListedSq p (fun ⟨x1, y1⟩ ⟨x2, y2⟩ => (x1 + x2, y1 + y2))) ∧
   (ListedSq p (fun ⟨x1, y1⟩ ⟨x2, y2⟩ => (x1 + x2 + y1 * y2, y1 + y2)))) ∧
  (∀ (G : Type) [AddCommGroup G] (op : G → G → G), IsLeftBrace op → Nat.card G = p ∨ Nat.card G = p ^ 2 →
   ((Nonempty (G ≃+ ZMod p) → ∃ opM : ZMod p → ZMod p → ZMod p, ListedCycP p opM ∧ BraceIso op opM) ∧
    (Nonempty (G ≃+ ZMod (p ^ 2)) → ∃ opM : ZMod (p ^ 2) → ZMod (p ^ 2) → ZMod (p ^ 2), ListedCycP2 p opM ∧ BraceIso op opM) ∧
    (Nonempty (G ≃+ (ZMod p × ZMod p)) → ∃ opM : (ZMod p × ZMod p) → (ZMod p × ZMod p) → (ZMod p × ZMod p), ListedSq p opM ∧ BraceIso op opM)))

end Audit.A3263s2
