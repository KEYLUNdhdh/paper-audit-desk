import Mathlib

set_option autoImplicit false

namespace Audit.A3137s5

def stackMinor {K : Type*} [Field K] {m n r b : ℕ} (rows : Fin m → Fin n → K) (C : Matrix (Fin r) (Fin n) K) (J : Finset (Fin n)) (hJ : J.card = r + b) (js : Fin b → Fin m) : K := (Matrix.of fun a c => Fin.addCases (fun t => rows (js t) (J.orderEmbOfFin (by rw [hJ]; omega : J.card = b + r) c)) (fun s => C s (J.orderEmbOfFin (by rw [hJ]; omega : J.card = b + r) c)) a).det
def claim_1 : Prop := ∀ {K : Type*} [Field K] {m n r b : ℕ} (hb : 2 ≤ b) (S : (Fin b → Fin m) → K) (hsym : ∀ (js : Fin b → Fin m) (σ : Equiv.Perm (Fin b)), S (fun t => js (σ t)) = S js) (rows : Fin m → Fin n → K) (C : Matrix (Fin r) (Fin n) K) (J : Finset (Fin n)) (hJ : J.card = r + b), ∑ js : Fin b → Fin m, S js * stackMinor rows C J hJ js = 0

end Audit.A3137s5
