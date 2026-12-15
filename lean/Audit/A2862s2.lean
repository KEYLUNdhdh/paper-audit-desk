import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2862s2

-- Abstract ambient intersection-theoretic data on X(Δ_{U_n}).
-- Chow cohomology classes are represented by an abstract type with cup product.
structure ChowData (n : ℕ) where
  Cls : Type
  cup : Cls → Cls → Cls
  -- the nef T-Cartier divisor α = min{0, x_1, ..., x_n}
  α : Cls
  -- matroid fan of a matroid on E = {0,...,n}, as a Minkowski weight/class
  Δmatroid : (Fin (n + 1) → ℕ → Prop) → Cls
  -- truncation of a rank function at level k+1
  trunc : (Fin (n + 1) → ℕ) → ℕ → (Fin (n + 1) → ℕ)

-- A matroid on E = {0,...,n} presented by its rank function on subsets,
-- encoded via a rank on indicator-style data. We use a rank function on Finset.
structure MatroidData (n : ℕ) where
  rk : Finset (Fin (n + 1)) → ℕ
  r : ℕ
  rank_eq : rk (Finset.univ) = r + 1

def claim_1 : Prop :=
  ∀ (n : ℕ) (CD : ChowData n) (M : MatroidData n),
    CD.cup CD.α (CD.Δmatroid (fun _ _ => True)) =
      CD.Δmatroid (fun _ _ => True)

end Audit.A2862s2
