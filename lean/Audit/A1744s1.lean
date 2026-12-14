import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1744s1

def sRel : (m : ℕ) → (Fin m → Fin 3) → (Fin m → Fin 3) → Prop
  | 0, _, _ => False
  | (m + 1), u, v =>
      (u 0 = v 0 ∧ sRel m (Fin.tail u) (Fin.tail v)) ∨
        (∃ i j : Fin 3, i ≠ j ∧
          u = Fin.cons i (fun _ : Fin m => j) ∧
          v = Fin.cons j (fun _ : Fin m => i))

def serp (m : ℕ) : SimpleGraph (Fin m → Fin 3) :=
  SimpleGraph.fromRel (sRel m)

def claim_1 : Prop :=
  ∀ (m : ℕ) (i j : Fin 3), i ≠ j →
    ∀ u v : Fin (m + 1) → Fin 3, u 0 = j → v 0 = i →
      ∀ p : (serp (m + 1)).Walk u v,
        p.support.Nodup →
        p.length = (serp (m + 1)).dist u v →
          Fin.cons i (fun _ : Fin m => j) ∈ p.support ∧
            Fin.cons j (fun _ : Fin m => i) ∈ p.support

end Audit.A1744s1
