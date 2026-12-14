import Mathlib

set_option autoImplicit false

namespace Audit.A3263s1

def IsLeftBrace {A : Type} [AddCommGroup A] (op : A → A → A) : Prop :=
  (∀ a b c : A, op (op a b) c = op a (op b c)) ∧ (∀ a : A, op a 0 = a) ∧
  (∀ a : A, op 0 a = a) ∧ (∀ a : A, ∃ b : A, op a b = 0 ∧ op b a = 0) ∧
  (∀ a b c : A, op a (b + c) + a = op a b + op a c)
def lamOp {A : Type} [AddCommGroup A] (op : A → A → A) (a b : A) : A := op a b - a
def claim_1 : Prop :=
  ∀ (H B : Type) [AddCommGroup H] [AddCommGroup B] (opB : B → B → B), IsLeftBrace opB →
  ∀ (σ : B → (H ≃+ H)) (h : H →+ B), Function.Injective σ → Function.Surjective h →
  (∀ g1 g2 : B, ∀ m : H, σ (opB g1 g2) m = σ g1 (σ g2 m)) →
  (∀ g : B, ∀ m : H, h (σ g m) = lamOp opB g (h m)) →
  (IsLeftBrace (fun x y : H => x + σ (h x) y) ∧
   (∀ x y : H, h (x + σ (h x) y) = opB (h x) (h y)) ∧
   (∀ a : H, (∀ b : H, a + σ (h a) b = a + b) ↔ h a = 0) ∧
   (∃ S : AddSubgroup H, (∀ a : H, a ∈ S ↔ h a = 0) ∧ ∃ e : (H ⧸ S) ≃ B,
     (∀ x : H, e (QuotientAddGroup.mk x) = h x) ∧
     (∀ x y : H, e (QuotientAddGroup.mk (x + y)) = e (QuotientAddGroup.mk x) + e (QuotientAddGroup.mk y)) ∧
     (∀ x y : H, e (QuotientAddGroup.mk (x + σ (h x) y)) = opB (e (QuotientAddGroup.mk x)) (e (QuotientAddGroup.mk y)))) ∧
   (∀ (σ' : B → (H ≃+ H)) (h' : H →+ B), Function.Injective σ' → Function.Surjective h' →
     (∀ g1 g2 : B, ∀ m : H, σ' (opB g1 g2) m = σ' g1 (σ' g2 m)) →
     (∀ g : B, ∀ m : H, h' (σ' g m) = lamOp opB g (h' m)) →
     ((∃ e : H ≃ H, (∀ x y : H, e (x + y) = e x + e y) ∧
       ∀ x y : H, e (x + σ (h x) y) = e x + σ' (h' (e x)) (e y)) ↔
      ∃ F : H ≃+ H, ∀ m t : H, σ' (h' m) t = F.symm (σ (h (F m)) (F t))))) ∧
  (∀ (G : Type) [AddCommGroup G] (opG : G → G → G), IsLeftBrace opG →
   ∃ S : AddSubgroup G, (∀ a : G, a ∈ S ↔ ∀ b : G, opG a b = a + b) ∧
   ∃ σ : (G ⧸ S) → (G ≃+ G), Function.Injective σ ∧
   (∀ a : G, ∀ m : G, σ (QuotientAddGroup.mk a) m = lamOp opG a m) ∧
   (∀ a b : G, ∀ m : G, σ (QuotientAddGroup.mk (opG a b)) m = lamOp opG a (lamOp opG b m)) ∧
   ∃ h : G →+ (G ⧸ S), Function.Surjective h ∧ (∀ x : G, h x = QuotientAddGroup.mk x) ∧
   ∀ a : G, ∀ m : G, h (σ (QuotientAddGroup.mk a) m) = QuotientAddGroup.mk (lamOp opG a m))

end Audit.A3263s1
