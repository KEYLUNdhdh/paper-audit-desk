import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s45

noncomputable def KSet (n k : ℕ) : Type :=
  {A : Finset (Fin n) // A.card = k}

noncomputable def Family (n k : ℕ) : Type :=
  Finset (KSet n k)

noncomputable def matchingNumber (n k : ℕ) (ℱ : Family n k) : ℕ :=
  0

noncomputable def fractionalMatchingNumber (n k : ℕ) (ℱ : Family n k) : ℕ :=
  0

noncomputable def deltaDegree (n k d : ℕ) (ℱ : Family n k) : ℕ :=
  0

noncomputable def m (n k s : ℕ) : ℕ :=
  0

noncomputable def mStar (n k s : ℕ) : ℕ :=
  0

noncomputable def mD (n k s d : ℕ) : ℕ :=
  0

noncomputable def mDStar (n k s d : ℕ) : ℕ :=
  0

def claim_1 : Prop :=
  ∀ n k s : ℕ,
    0 < n ∧ 0 < k ∧ 0 < s ∧ n ≥ k * (s + 1) →
      mD n k s 0 = m n k s ∧ mDStar n k s 0 = mStar n k s

end Audit.A3526s45
