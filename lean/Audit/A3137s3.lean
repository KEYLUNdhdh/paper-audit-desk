import Mathlib

set_option autoImplicit false

namespace Audit.A3137s3

def blockC {Fq : Type} [Field Fq] {r n : Nat} (Cstar : Matrix (Fin r) (Fin (n - r)) Fq) : Matrix (Fin r) (Fin n) Fq :=
  Matrix.of fun i j => if h : j.val < r then (if i.val = j.val then 1 else 0) else if h2 : j.val - r < n - r then Cstar i ⟨j.val - r, h2⟩ else 0

def blockS {Fq : Type} [Field Fq] {m r : Nat} (Sstar : Matrix (Fin m) (Fin (r - 1)) Fq) : Matrix (Fin m) (Fin r) Fq :=
  Matrix.of fun i j => if h : j.val = 0 then (if i.val = 0 then 1 else 0) else Sstar i ⟨j.val - 1, by have hj := j.isLt; omega⟩

def inFC {Fq E : Type} [Field Fq] [Field E] [Algebra Fq E] {m n k r : Nat} (alpha : E) (H : Matrix (Fin (n - k - 1)) (Fin n) E) (Sstar : Matrix (Fin m) (Fin (r - 1)) Fq) (Cstar : Matrix (Fin r) (Fin (n - r)) Fq) : Prop :=
  ((Matrix.of fun _ i => alpha ^ i.val : Matrix (Fin 1) (Fin m) E) * (blockS Sstar).map (algebraMap Fq E) * (blockC Cstar).map (algebraMap Fq E) * H.transpose) = 0

def inFM {Fq E : Type} [Field Fq] [Field E] [Algebra Fq E] {n k r : Nat} (H : Matrix (Fin (n - k - 1)) (Fin n) E) (Cstar : Matrix (Fin r) (Fin (n - r)) Fq) : Prop :=
  Matrix.rank ((blockC Cstar).map (algebraMap Fq E) * H.transpose) < r

def uniqueDecodable {Fq E : Type} [Field Fq] [Field E] {m n : Nat} (r : Nat) (MatE : (Fin n → E) → Matrix (Fin m) (Fin n) Fq) (code : Submodule E (Fin n → E)) (y e : Fin n → E) : Prop :=
  ∀ e2 : Fin n → E, y - e2 ∈ code → Matrix.rank (MatE e2) ≤ r → e2 = e

def claim_1 : Prop :=
  ∀ (m n k r : Nat) (Fq E : Type) [Field Fq] [Field E] [Fintype Fq] [Fintype E] [DecidableEq Fq] [DecidableEq E] [Algebra Fq E],
    ∀ (alpha : E) (H : Matrix (Fin (n - k - 1)) (Fin n) E) (MatE : (Fin n → E) → Matrix (Fin m) (Fin n) Fq) (code : Submodule E (Fin n → E)) (y e : Fin n → E),
      LinearIndependent Fq (fun i : Fin m => alpha ^ i.val) →
      Module.finrank E code = k →
      r ≤ n →
      Matrix.rank (MatE e) = r →
      y - e ∈ code →
      uniqueDecodable r MatE code y e →
      ({Cstar : Matrix (Fin r) (Fin (n - r)) Fq | inFM H Cstar} =
        {Cstar : Matrix (Fin r) (Fin (n - r)) Fq | ∃ Sstar : Matrix (Fin m) (Fin (r - 1)) Fq, inFC alpha H Sstar Cstar}) ∧
      ({Cstar : Matrix (Fin r) (Fin (n - r)) Fq | inFM H Cstar} =
        Prod.snd '' {p : Matrix (Fin m) (Fin (r - 1)) Fq × Matrix (Fin r) (Fin (n - r)) Fq | inFC alpha H p.1 p.2})

end Audit.A3137s3
