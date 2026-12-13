import Mathlib

set_option autoImplicit false

namespace Audit.A3067

open scoped BigOperators Classical

-- ============================================================================
-- Base field Q(q, t)
-- ============================================================================

abbrev QT := FractionRing (MvPolynomial (Fin 2) ℚ)

noncomputable def qVal : QT := algebraMap (MvPolynomial (Fin 2) ℚ) QT (MvPolynomial.X 0)

noncomputable def tVal : QT := algebraMap (MvPolynomial (Fin 2) ℚ) QT (MvPolynomial.X 1)

-- ============================================================================
-- Ring of symmetric functions Lambda = K[p_1, p_2, ...]
-- ============================================================================

abbrev SymFunc (K : Type*) [CommSemiring K] := MvPolynomial ℕ+ K

noncomputable def pSym (K : Type*) [CommSemiring K] (r : ℕ+) : SymFunc K := MvPolynomial.X r

def monomDeg (m : ℕ+ →₀ ℕ) : ℕ := m.sum (fun r e => (r : ℕ) * e)

noncomputable def weightedDeg {K : Type*} [Field K] (f : SymFunc K) : ℕ :=
  f.support.sup monomDeg

def homDeg (K : Type*) [Field K] (n : ℕ) : Submodule K (SymFunc K) where
  carrier := { f | ∀ m ∈ f.support, monomDeg m = n }
  add_mem' := by
    intro a b ha hb m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add] at hm
    by_cases h1 : a.coeff m = 0
    · rw [h1, zero_add] at hm
      exact hb m (MvPolynomial.mem_support_iff.mpr hm)
    · exact ha m (MvPolynomial.mem_support_iff.mpr h1)
  zero_mem' := by
    intro m hm
    simp at hm
  smul_mem' := by
    intro c x hx m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul] at hm
    exact hx m (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm))

noncomputable def hSym (K : Type*) [Field K] : ℕ → SymFunc K
  | 0 => 1
  | n + 1 =>
    ((n + 1 : K)⁻¹) • ∑ k : Fin (n + 1),
      pSym K ⟨k.1 + 1, Nat.succ_pos _⟩ * hSym K (n - k.1)

noncomputable def eSym (K : Type*) [Field K] : ℕ → SymFunc K
  | 0 => 1
  | n + 1 =>
    ((n + 1 : K)⁻¹) • ∑ k : Fin (n + 1),
      ((-1 : K) ^ k.1) • (pSym K ⟨k.1 + 1, Nat.succ_pos _⟩ * eSym K (n - k.1))

noncomputable def hSymZ (K : Type*) [Field K] (m : ℤ) : SymFunc K :=
  if 0 ≤ m then hSym K m.toNat else 0

noncomputable def eSymZ (K : Type*) [Field K] (m : ℤ) : SymFunc K :=
  if 0 ≤ m then eSym K m.toNat else 0

-- ============================================================================
-- Plethysm, involution omega, Hall inner product, and f^perp
-- ============================================================================

noncomputable def plethMap {K : Type*} [CommRing K] (c : ℕ+ → K) :
    SymFunc K →ₐ[K] SymFunc K :=
  MvPolynomial.aeval (fun r => c r • MvPolynomial.X r)

noncomputable def omega (K : Type*) [CommRing K] : SymFunc K →ₐ[K] SymFunc K :=
  plethMap (fun r => (-1 : K) ^ ((r : ℕ) - 1))

noncomputable def pleth1m {K : Type*} [CommRing K] (a : K) :
    SymFunc K →ₐ[K] SymFunc K :=
  plethMap (fun r => 1 - a ^ (r : ℕ))

noncomputable def plethScalar {K : Type*} [CommRing K] (c : ℕ+ → K) :
    SymFunc K →ₐ[K] K :=
  MvPolynomial.aeval c

noncomputable def zFactor (K : Type*) [CommSemiring K] (m : ℕ+ →₀ ℕ) : K :=
  m.prod (fun r e => ((Nat.factorial e : ℕ) : K) * (r : K) ^ e)

noncomputable def hallInner {K : Type*} [CommSemiring K] (f g : SymFunc K) : K :=
  ∑ m ∈ f.support, f.coeff m * g.coeff m * zFactor K m

noncomputable def pDerivOp (K : Type*) [Field K] (r : ℕ+) :
    SymFunc K →ₗ[K] SymFunc K :=
  (r : K) • (MvPolynomial.pderiv (R := K) r).toLinearMap

private lemma pDerivOp_comm {K : Type*} [Field K] (r s : ℕ+) :
    Commute (pDerivOp K r) (pDerivOp K s) := by
  apply LinearMap.ext
  intro P
  change (r : K) • MvPolynomial.pderiv r ((s : K) • MvPolynomial.pderiv s P) =
         (s : K) • MvPolynomial.pderiv s ((r : K) • MvPolynomial.pderiv r P)
  rw [(MvPolynomial.pderiv r).map_smul, (MvPolynomial.pderiv s).map_smul, smul_comm]
  congr 1
  congr 1
  exact MvPolynomial.pderiv_comm r s P

noncomputable def monomPerp {K : Type*} [Field K] (m : ℕ+ →₀ ℕ) :
    SymFunc K →ₗ[K] SymFunc K :=
  m.support.noncommProd (fun r => (pDerivOp K r) ^ (m r)) (by
    intro r _ s _ _
    exact (pDerivOp_comm r s).pow_pow (m r) (m s))

noncomputable def perpOp {K : Type*} [Field K] (f : SymFunc K) :
    SymFunc K →ₗ[K] SymFunc K :=
  ∑ m ∈ f.support, f.coeff m • monomPerp m

-- ============================================================================
-- Operators B_m, C_m, S_m and generalized Hall-Littlewood functions
-- ============================================================================

noncomputable def Bop {K : Type*} [Field K] (q : K) (m : ℤ) (P : SymFunc K) : SymFunc K :=
  ∑ᶠ r : ℕ, ((-1 : K) ^ r) • (eSymZ K (m + (r : ℤ)) * perpOp (pleth1m q (hSym K r)) P)

noncomputable def Cop {K : Type*} [Field K] (q : K) (m : ℤ) (P : SymFunc K) : SymFunc K :=
  ((-q⁻¹) ^ (m - 1)) • ∑ᶠ r : ℕ,
    (q⁻¹ ^ r) • (hSymZ K (m + (r : ℤ)) * perpOp (pleth1m q (hSym K r)) P)

noncomputable def Sop {K : Type*} [Field K] (m : ℤ) (P : SymFunc K) : SymFunc K :=
  ∑ᶠ r : ℕ, ((-1 : K) ^ r) • (hSymZ K (m + (r : ℤ)) * perpOp (eSym K r) P)

noncomputable def BComp {K : Type*} [Field K] (q : K) (α : List ℕ) : SymFunc K :=
  α.foldl (fun acc a => Bop q (a : ℤ) acc) 1

noncomputable def CComp {K : Type*} [Field K] (q : K) (α : List ℕ) : SymFunc K :=
  α.foldr (fun a acc => Cop q (a : ℤ) acc) 1

-- ============================================================================
-- Combinatorics: compositions, partitions, Schur functions, E_{n,k}, Dyck paths
-- ============================================================================

def IsComp (n : ℕ) (α : List ℕ) : Prop :=
  (∀ x ∈ α, 1 ≤ x) ∧ α.sum = n

def compositionsList : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 =>
    (List.range (n + 1)).flatMap (fun j =>
      (compositionsList (n - j)).map (fun rest => (j + 1) :: rest))

def compositions (n : ℕ) : Finset (List ℕ) :=
  (compositionsList n).toFinset

def partitions (n : ℕ) : Finset (List ℕ) :=
  (compositions n).filter (fun μ => μ.Pairwise (· ≥ ·))

def des (α : List ℕ) : Finset ℕ :=
  (Finset.Ico 1 α.length).image (fun k => (α.take k).sum)

def compLe (β α : List ℕ) : Prop :=
  β.sum = α.sum ∧ des α ⊆ des β

def compLt (β α : List ℕ) : Prop :=
  compLe β α ∧ β ≠ α

def nPart (α : List ℕ) : ℕ :=
  ∑ i : Fin α.length, i.1 * α[i]

def multPart (μ : List ℕ) (i : ℕ) : ℕ :=
  μ.count i

def MPart (n : ℕ) (μ : List ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 n, (multPart μ i + 1).choose 2

def conjPart (μ : List ℕ) : List ℕ :=
  (List.range (μ.headD 0)).map (fun i => μ.countP (fun x => i + 1 ≤ x))

def domLe (μ lam : List ℕ) : Prop :=
  ∀ k : ℕ, (μ.take k).sum ≤ (lam.take k).sum

def qPoch {K : Type*} [CommRing K] (z q : K) (k : ℕ) : K :=
  ∏ j ∈ Finset.range k, (1 - z * q ^ j)

def qMultinom {K : Type*} [Field K] (q : K) (n k : ℕ) (μ : List ℕ) : K :=
  qPoch q q k / ∏ i ∈ Finset.Icc 1 n, qPoch q q (multPart μ i)

noncomputable def schur (K : Type*) [Field K] (μ : List ℕ) : SymFunc K :=
  Matrix.det (fun i j : Fin μ.length => hSymZ K ((μ[i] : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)))

def hookPart (n k : ℕ) : List ℕ :=
  (n - k) :: List.replicate k 1

noncomputable def plethDivZ {K : Type*} [Field K] (q : K) :
    SymFunc K →ₐ[K] Polynomial (SymFunc K) :=
  MvPolynomial.aeval (fun r =>
    Polynomial.C (((1 - q ^ (r : ℕ))⁻¹) • pSym K r) * (1 - Polynomial.X ^ (r : ℕ)))

noncomputable def qPochPoly {K : Type*} [CommRing K] (q : K) (k : ℕ) : Polynomial K :=
  ∏ j ∈ Finset.range k, (1 - Polynomial.C (q ^ j) * Polynomial.X)

def IsEnkSeq {K : Type*} [Field K] (q : K) (n : ℕ) (E : ℕ → SymFunc K) : Prop :=
  (∀ k > n, E k = 0) ∧
  plethDivZ q (eSym K n) =
    ∑ k ∈ Finset.range (n + 1),
      Polynomial.map (algebraMap K (SymFunc K)) ((qPoch q q k)⁻¹ • qPochPoly q k) *
        Polynomial.C (E k)

noncomputable def Enk {K : Type*} [Field K] (q : K) (n k : ℕ) : SymFunc K :=
  if h : ∃ E, IsEnkSeq q n E then Classical.choose h k else 0

-- ============================================================================
-- Dyck paths, touch composition, doff, parking words, Macdonald nabla
-- ============================================================================

def IsDyckPath (n : ℕ) (a : Fin n → ℕ) : Prop :=
  (∀ h : 0 < n, a ⟨0, h⟩ = 0) ∧
  (∀ (i : Fin n) (h : i.1 + 1 < n), a ⟨i.1 + 1, h⟩ ≤ a i + 1)

noncomputable def dyckPaths (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun i : Fin n => Finset.range (i.1 + 1))).filter (IsDyckPath n)

def area {n : ℕ} (a : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, a i

def dinv {n : ℕ} (a : Fin n → ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => p.1 < p.2 ∧ (a p.1 = a p.2 ∨ a p.1 = a p.2 + 1))).card

def dyckLe {n : ℕ} (a b : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, a i ≤ b i

def DPList (α : List ℕ) : List ℕ :=
  α.flatMap List.range

def DPN (n : ℕ) (α : List ℕ) : Fin n → ℕ :=
  fun i => (DPList α).getD i.1 0

def HasTouch {n : ℕ} (a : Fin n → ℕ) (α : List ℕ) : Prop :=
  IsComp n α ∧ ∀ i : Fin n, a i = 0 ↔ (i.1 = 0 ∨ i.1 ∈ des α)

def doff {n : ℕ} (α : List ℕ) (a : Fin n → ℕ) : ℕ :=
  ∑ k ∈ Finset.range α.length,
    (α.length - 1 - k) *
      ((Finset.univ : Finset (Fin n)).filter (fun i =>
        a i = 0 ∧ (α.take k).sum ≤ i.1 ∧ i.1 < (α.take (k + 1)).sum)).card

def IsParkingWord {n : ℕ} (a : Fin n → ℕ) (w : Fin n → Fin n) : Prop :=
  ∀ (i : Fin n) (h : i.1 + 1 < n), a i < a ⟨i.1 + 1, h⟩ → w i < w ⟨i.1 + 1, h⟩

noncomputable def parkingWords {n : ℕ} (a : Fin n → ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter (IsParkingWord a)

noncomputable def dinvWord {n : ℕ} (a : Fin n → ℕ) (w : Fin n → Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => p.1 < p.2 ∧
      ((a p.1 = a p.2 ∧ w p.1 < w p.2) ∨
       (a p.1 = a p.2 + 1 ∧ w p.1 > w p.2)))).card

noncomputable def wordMonom (K : Type*) [CommSemiring K] {n : ℕ} (w : Fin n → Fin n) :
    MvPolynomial (Fin n) K :=
  ∏ i : Fin n, MvPolynomial.X (w i)

noncomputable def evalVars (K : Type*) [CommSemiring K] (n : ℕ) :
    SymFunc K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval (fun r => ∑ i : Fin n, (MvPolynomial.X i) ^ (r : ℕ))

def IsModifiedMacdonaldBasis (H : List ℕ → SymFunc QT) : Prop :=
  ∀ n : ℕ,
    LinearIndependent QT (fun μ : { μ // μ ∈ partitions n } => H μ.1) ∧
    Submodule.span QT (Set.range (fun μ : { μ // μ ∈ partitions n } => H μ.1)) = homDeg QT n ∧
    ∀ μ ∈ partitions n,
      H μ ∈ homDeg QT n ∧
      pleth1m qVal (H μ) ∈ Submodule.span QT { s | ∃ lam ∈ partitions n, domLe μ lam ∧ s = schur QT lam } ∧
      pleth1m tVal (H μ) ∈ Submodule.span QT { s | ∃ lam ∈ partitions n, domLe (conjPart μ) lam ∧ s = schur QT lam } ∧
      (∀ lam ∈ partitions n, lam ≠ μ → hallInner (pleth1m tVal⁻¹ (H μ)) (pleth1m qVal (H lam)) = 0) ∧
      hallInner (H μ) (hSym QT n) = 1

def IsNablaOp (H : List ℕ → SymFunc QT) (nabla : SymFunc QT →ₗ[QT] SymFunc QT) : Prop :=
  ∀ n : ℕ, ∀ μ ∈ partitions n,
    nabla (H μ) = (tVal ^ nPart μ * qVal ^ nPart (conjPart μ)) • H μ

def ConjBelowCI (nabla : SymFunc QT →ₗ[QT] SymFunc QT) : Prop :=
  ∀ n : ℕ, ∀ α ∈ compositions n,
    hallInner (nabla (BComp qVal α)) (eSym QT n) =
      ∑ D ∈ (dyckPaths n).filter (fun D => dyckLe D (DPN n α)),
        tVal ^ area D * qVal ^ (dinv D + doff α D)

def ConjTouchCI (nabla : SymFunc QT →ₗ[QT] SymFunc QT) : Prop :=
  ∀ n : ℕ, ∀ α ∈ compositions n,
    hallInner (nabla (CComp qVal α)) (eSym QT n) =
      ∑ D ∈ (dyckPaths n).filter (fun D => HasTouch D α),
        tVal ^ area D * qVal ^ dinv D

def ConjCombBa (nabla : SymFunc QT →ₗ[QT] SymFunc QT) : Prop :=
  ∀ n : ℕ, ∀ α ∈ compositions n,
    evalVars QT n (nabla (BComp qVal α)) =
      ∑ D ∈ (dyckPaths n).filter (fun D => dyckLe D (DPN n α)),
        ∑ w ∈ parkingWords D,
          (tVal ^ area D * qVal ^ (dinvWord D w + doff α D)) • wordMonom QT w

def ConjCombCa (nabla : SymFunc QT →ₗ[QT] SymFunc QT) : Prop :=
  ∀ n : ℕ, ∀ α ∈ compositions n,
    evalVars QT n (nabla (CComp qVal α)) =
      ∑ D ∈ (dyckPaths n).filter (fun D => HasTouch D α),
        ∑ w ∈ parkingWords D,
          (tVal ^ area D * qVal ^ dinvWord D w) • wordMonom QT w

-- ============================================================================
-- Statements of all 13 claims
-- ============================================================================

/-- Proposition 3.2 -/
def claim_1 : Prop :=
  (∀ m n : ℤ, ∀ P : SymFunc QT,
    qVal • Cop qVal m (Cop qVal n P) - Cop qVal (m + 1) (Cop qVal (n - 1) P) =
    Cop qVal n (Cop qVal m P) - qVal • Cop qVal (n - 1) (Cop qVal (m + 1) P)) ∧
  (∀ m : ℤ, ∀ P : SymFunc QT,
    Cop qVal m (Cop qVal (m + 1) P) = qVal⁻¹ • Cop qVal (m + 1) (Cop qVal m P))

/-- Corollary 3.4 -/
def claim_2 : Prop :=
  (∀ m n : ℤ, ∀ P : SymFunc QT,
    Bop qVal m (Bop qVal n P) - qVal • Bop qVal (m + 1) (Bop qVal (n - 1) P) =
    qVal • Bop qVal n (Bop qVal m P) - Bop qVal (n - 1) (Bop qVal (m + 1) P)) ∧
  (∀ m : ℤ, ∀ P : SymFunc QT,
    Bop qVal m (Bop qVal (m + 1) P) = qVal • Bop qVal (m + 1) (Bop qVal m P))

/-- Proposition 3.5 -/
def claim_3 : Prop :=
  ∀ m n : ℤ, m + n > 0 → ∀ P : SymFunc QT,
    Bop qVal n (Cop qVal m P) = qVal • Cop qVal m (Bop qVal n P)

/-- Proposition 3.6 -/
def claim_4 : Prop :=
  ∀ m : ℤ, ∀ P : SymFunc QT,
    Sop m P = ((-qVal) ^ (m - 1)) • ∑ᶠ i : ℕ, Cop qVal (m + (i : ℤ)) (perpOp (eSym QT i) P)

/-- Proposition 5.2 -/
def claim_5 : Prop :=
  ∀ n : ℕ, eSym QT n = ∑ α ∈ compositions n, CComp qVal α

/-- Proposition 5.3 -/
def claim_6 : Prop :=
  ∀ n k : ℕ, k < n →
    schur QT (hookPart n k) =
      ((-qVal) ^ (n - k - 1)) •
        ∑ α ∈ (compositions n).filter (fun α => n - k ≤ α.headD 0), CComp qVal α

/-- Proposition 5.4 -/
def claim_7 : Prop :=
  ∀ n k : ℕ, k < n →
    Enk qVal n k =
      ∑ μ ∈ (partitions n).filter (fun μ => μ.length = k),
        (qVal ^ (-(nPart μ : ℤ) - (k : ℤ) + (MPart n μ : ℤ)) * qMultinom qVal n k μ) •
          CComp qVal μ

/-- Corollary 5.5 -/
def claim_8 : Prop :=
  ∀ n k : ℕ, k < n →
    Enk qVal n k =
      ∑ α ∈ (compositions n).filter (fun α => α.length = k), CComp qVal α

/-- Theorem 5.6 -/
def claim_9 : Prop :=
  ∀ n : ℕ, ∀ α ∈ compositions n,
    BComp qVal α =
      ∑ β ∈ (compositions n).filter (fun β => compLe β α),
        (qVal ^ doff α (DPN n β)) • CComp qVal β

/-- Lemma 5.7 -/
def claim_10 : Prop :=
  ∀ n : ℕ, ∀ α ∈ compositions n, ∀ γ ∈ compositions n, compLe γ α →
    (∑ β ∈ (compositions n).filter (fun β => compLe γ β ∧ compLe β α),
      ((-1 : QT) ^ ((α.length : ℤ) - (β.length : ℤ))) *
        qVal ^ (((α.length : ℤ) - (β.length : ℤ)) +
          (doff β (DPN n γ) : ℤ) - (doff α.reverse (DPN n β.reverse) : ℤ))) =
    if γ = α then 1 else 0

/-- Theorem 5.8 -/
def claim_11 : Prop :=
  ∀ n : ℕ, ∀ α ∈ compositions n,
    CComp qVal α =
      ∑ β ∈ (compositions n).filter (fun β => compLe β α),
        (((-qVal) ^ ((α.length : ℤ) - (β.length : ℤ))) *
          qVal ^ (-(doff α.reverse (DPN n β.reverse) : ℤ))) • BComp qVal β

/-- Theorem 5.9 -/
def claim_12 : Prop :=
  ∀ (H : List ℕ → SymFunc QT) (nabla : SymFunc QT →ₗ[QT] SymFunc QT),
    IsModifiedMacdonaldBasis H → IsNablaOp H nabla →
      (ConjCombCa nabla ↔ ConjCombBa nabla)

/-- Corollary 5.10 -/
def claim_13 : Prop :=
  ∀ (H : List ℕ → SymFunc QT) (nabla : SymFunc QT →ₗ[QT] SymFunc QT),
    IsModifiedMacdonaldBasis H → IsNablaOp H nabla →
      (ConjBelowCI nabla ↔ ConjTouchCI nabla)

-- ============================================================================
-- Block A: Base field QT, symmetric function algebra, and Claims 1-4
-- ============================================================================

private lemma qVal_ne_zero : qVal ≠ 0 := by
  unfold qVal
  intro h
  have h0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QT)).mp h
  exact MvPolynomial.X_ne_zero 0 h0

private lemma one_sub_qVal_pow_ne_zero (k : ℕ) (hk : 1 ≤ k) : (1 : QT) - qVal ^ k ≠ 0 := by
  unfold qVal
  rw [← map_pow, ← map_one (algebraMap (MvPolynomial (Fin 2) ℚ) QT), ← map_sub]
  intro h
  have h0 : (1 - MvPolynomial.X (0 : Fin 2) ^ k : MvPolynomial (Fin 2) ℚ) = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QT)).mp h
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (2 : ℚ))) h0
  simp only [map_sub, map_one, map_pow, MvPolynomial.eval_X, map_zero] at hev
  have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ k := by
    calc (2 : ℚ) = (2 : ℚ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℚ) ^ k := by exact pow_le_pow_right₀ (by norm_num) hk
  linarith

private lemma qPoch_qVal_ne_zero (k : ℕ) : qPoch qVal qVal k ≠ 0 := by
  unfold qPoch
  rw [Finset.prod_ne_zero_iff]
  intro j _
  rw [← pow_succ']
  exact one_sub_qVal_pow_ne_zero (j + 1) (Nat.succ_pos j)

private lemma hSym_succ_smul {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ((n + 1 : ℕ) : K) • hSym K (n + 1) =
      ∑ k ∈ Finset.range (n + 1), pSym K ⟨k + 1, Nat.succ_pos _⟩ * hSym K (n - k) := by
  rw [hSym, smul_smul, Nat.cast_add, Nat.cast_one]
  have hne : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [mul_inv_cancel₀ hne, one_smul]
  exact Fin.sum_univ_eq_sum_range (fun k => pSym K ⟨k + 1, Nat.succ_pos _⟩ * hSym K (n - k)) (n + 1)

private lemma eSym_succ_smul {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ((n + 1 : ℕ) : K) • eSym K (n + 1) =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : K) ^ k) • (pSym K ⟨k + 1, Nat.succ_pos _⟩ * eSym K (n - k)) := by
  rw [eSym, smul_smul, Nat.cast_add, Nat.cast_one]
  have hne : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [mul_inv_cancel₀ hne, one_smul]
  exact Fin.sum_univ_eq_sum_range
    (fun k => ((-1 : K) ^ k) • (pSym K ⟨k + 1, Nat.succ_pos _⟩ * eSym K (n - k))) (n + 1)

private lemma seq_ode_unique {K R : Type*} [Field K] [CharZero K] [CommRing R] [Algebra K R]
    (g a b : ℕ → R) (h0 : a 0 = b 0)
    (ha : ∀ n, ((n + 1 : ℕ) : K) • a (n + 1) = ∑ k ∈ Finset.range (n + 1), g k * a (n - k))
    (hb : ∀ n, ((n + 1 : ℕ) : K) • b (n + 1) = ∑ k ∈ Finset.range (n + 1), g k * b (n - k)) :
    ∀ n, a n = b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact h0
    | succ m =>
      have hne : (((m + 1 : ℕ) : K)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      apply smul_right_injective R hne
      dsimp only
      rw [ha m, hb m]
      apply Finset.sum_congr rfl
      intro k hk
      have hlt : m - k < m + 1 := by
        have := Finset.mem_range.mp hk
        omega
      rw [ih (m - k) hlt]

private lemma sum_double_swap {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → ℕ → R) :
    ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (i + 1), f k (i - k) =
      ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - k + 1), f k r := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h1 : ∑ i ∈ Finset.range (m + 2), ∑ k ∈ Finset.range (i + 1), f k (i - k) =
        (∑ k ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m - k + 1), f k r) +
        (∑ k ∈ Finset.range (m + 1), f k (m + 1 - k)) + f (m + 1) 0 := by
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun k => f k (m + 1 - k)) (m + 1)]
      simp [add_assoc]
    have h2 : ∑ k ∈ Finset.range (m + 2), ∑ r ∈ Finset.range (m + 1 - k + 1), f k r =
        (∑ k ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m - k + 1), f k r) +
        (∑ k ∈ Finset.range (m + 1), f k (m + 1 - k)) + f (m + 1) 0 := by
      rw [Finset.sum_range_succ (fun k => ∑ r ∈ Finset.range (m + 1 - k + 1), f k r) (m + 1)]
      simp only [Nat.sub_self, zero_add, Finset.range_one, Finset.sum_singleton]
      congr 1
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have heq : m + 1 - k = (m - k) + 1 := by omega
      rw [heq, Finset.sum_range_succ]
    exact h1.trans h2.symm

private lemma seqMul_ode {K R : Type*} [Field K] [CharZero K] [CommRing R] [Algebra K R]
    (g₁ g₂ a b : ℕ → R)
    (ha : ∀ n, ((n + 1 : ℕ) : K) • a (n + 1) = ∑ k ∈ Finset.range (n + 1), g₁ k * a (n - k))
    (hb : ∀ n, ((n + 1 : ℕ) : K) • b (n + 1) = ∑ k ∈ Finset.range (n + 1), g₂ k * b (n - k)) :
    ∀ n, ((n + 1 : ℕ) : K) • (∑ i ∈ Finset.range (n + 2), a i * b (n + 1 - i)) =
      ∑ k ∈ Finset.range (n + 1),
        (g₁ k + g₂ k) * (∑ r ∈ Finset.range (n - k + 1), a r * b (n - k - r)) := by
  intro n
  have h1 : ((n + 1 : ℕ) : K) • (∑ i ∈ Finset.range (n + 2), a i * b (n + 1 - i)) =
      (∑ i ∈ Finset.range (n + 2), (i : K) • (a i * b (n + 1 - i))) +
      (∑ i ∈ Finset.range (n + 2), ((n + 1 - i : ℕ) : K) • (a i * b (n + 1 - i))) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hle : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← add_smul]
    congr 1
    exact_mod_cast (Nat.add_sub_of_le hle).symm
  rw [h1]
  have hA : ∑ i ∈ Finset.range (n + 2), (i : K) • (a i * b (n + 1 - i)) =
      ∑ k ∈ Finset.range (n + 1), g₁ k * (∑ r ∈ Finset.range (n - k + 1), a r * b (n - k - r)) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_smul, add_zero]
    have hstep : ∑ i ∈ Finset.range (n + 1), ((i + 1 : ℕ) : K) • (a (i + 1) * b (n + 1 - (i + 1))) =
        ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (i + 1), g₁ k * (a (i - k) * b (n - (k + (i - k)))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.add_sub_add_right, ← smul_mul_assoc, ha i, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Nat.add_sub_of_le hki]
      ring
    rw [hstep, sum_double_swap n (fun k r => g₁ k * (a r * b (n - (k + r))))]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    have : n - (k + r) = n - k - r := by omega
    rw [this]
  have hB : ∑ i ∈ Finset.range (n + 2), ((n + 1 - i : ℕ) : K) • (a i * b (n + 1 - i)) =
      ∑ k ∈ Finset.range (n + 1), g₂ k * (∑ r ∈ Finset.range (n - k + 1), a r * b (n - k - r)) := by
    have href : ∑ i ∈ Finset.range (n + 2), ((n + 1 - i : ℕ) : K) • (a i * b (n + 1 - i)) =
        ∑ j ∈ Finset.range (n + 2), (j : K) • (a (n + 1 - j) * b j) := by
      rw [← Finset.sum_range_reflect (fun j => (j : K) • (a (n + 1 - j) * b j)) (n + 2)]
      apply Finset.sum_congr rfl
      intro i hi
      have hle : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : n + 2 - 1 - i = n + 1 - i := by omega
      have hsub2 : n + 1 - (n + 1 - i) = i := by omega
      rw [hsub, hsub2]
    rw [href, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_smul, add_zero]
    have hstep : ∑ j ∈ Finset.range (n + 1), ((j + 1 : ℕ) : K) • (a (n + 1 - (j + 1)) * b (j + 1)) =
        ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (j + 1),
          g₂ k * (a (n - (k + (j - k))) * b (j - k)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.add_sub_add_right, ← mul_smul_comm, hb j, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have heq : k + (j - k) = j := Nat.add_sub_of_le hkj
      rw [heq]
      ring
    rw [hstep, sum_double_swap n (fun k r => g₂ k * (a (n - (k + r)) * b r))]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Finset.mul_sum]
    have href2 : ∑ r ∈ Finset.range (n - k + 1), g₂ k * (a (n - (k + r)) * b r) =
        ∑ r ∈ Finset.range (n - k + 1), g₂ k * (a r * b (n - k - r)) := by
      rw [← Finset.sum_range_reflect (fun r => g₂ k * (a r * b (n - k - r))) (n - k + 1)]
      apply Finset.sum_congr rfl
      intro r hr
      have hrle : r ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have h1' : n - k + 1 - 1 - r = n - (k + r) := by omega
      have h2' : n - k - (n - (k + r)) = r := by omega
      rw [h1', h2']
    rw [href2, ← Finset.mul_sum]
  rw [hA, hB, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

private lemma plethMap_hSym_ode {K : Type*} [Field K] [CharZero K] (c : ℕ+ → K) (n : ℕ) :
    ((n + 1 : ℕ) : K) • plethMap c (hSym K (n + 1)) =
      ∑ k ∈ Finset.range (n + 1),
        (c ⟨k + 1, Nat.succ_pos _⟩ • pSym K ⟨k + 1, Nat.succ_pos _⟩) *
          plethMap c (hSym K (n - k)) := by
  rw [← map_smul, hSym_succ_smul, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  let r : ℕ+ := ⟨k + 1, Nat.succ_pos _⟩
  rw [map_mul]
  have hX : plethMap c (pSym K r) = c r • pSym K r := by
    unfold plethMap pSym
    exact MvPolynomial.aeval_X (fun s : ℕ+ => c s • (MvPolynomial.X s : SymFunc K)) r
  exact congrArg (· * plethMap c (hSym K (n - k))) hX

private lemma plethMap_eSym_ode {K : Type*} [Field K] [CharZero K] (c : ℕ+ → K) (n : ℕ) :
    ((n + 1 : ℕ) : K) • plethMap c (eSym K (n + 1)) =
      ∑ k ∈ Finset.range (n + 1),
        (((-1 : K) ^ k * c ⟨k + 1, Nat.succ_pos _⟩) • pSym K ⟨k + 1, Nat.succ_pos _⟩) *
          plethMap c (eSym K (n - k)) := by
  rw [← map_smul, eSym_succ_smul, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  let r : ℕ+ := ⟨k + 1, Nat.succ_pos _⟩
  rw [map_smul, map_mul]
  have hX : plethMap c (pSym K r) = c r • pSym K r := by
    unfold plethMap pSym
    exact MvPolynomial.aeval_X (fun s : ℕ+ => c s • (MvPolynomial.X s : SymFunc K)) r
  change ((-1 : K) ^ k) • (plethMap c (pSym K r) * plethMap c (eSym K (n - k))) =
    (((-1 : K) ^ k * c r) • pSym K r) * plethMap c (eSym K (n - k))
  rw [hX, smul_mul_assoc, smul_smul, smul_mul_assoc]

private lemma plethMap_hSym_add {K : Type*} [Field K] [CharZero K] (a b : ℕ+ → K) (n : ℕ) :
    plethMap (fun r => a r + b r) (hSym K n) =
      ∑ i ∈ Finset.range (n + 1), plethMap a (hSym K i) * plethMap b (hSym K (n - i)) := by
  have h := seq_ode_unique
    (fun k => ((a ⟨k + 1, Nat.succ_pos _⟩ + b ⟨k + 1, Nat.succ_pos _⟩) •
      pSym K ⟨k + 1, Nat.succ_pos _⟩))
    (fun m => plethMap (fun r => a r + b r) (hSym K m))
    (fun m => ∑ i ∈ Finset.range (m + 1), plethMap a (hSym K i) * plethMap b (hSym K (m - i)))
    (by simp [hSym])
    (fun m => plethMap_hSym_ode (fun r => a r + b r) m)
    (fun m => by
      have hm := seqMul_ode
        (fun k => a ⟨k + 1, Nat.succ_pos _⟩ • pSym K ⟨k + 1, Nat.succ_pos _⟩)
        (fun k => b ⟨k + 1, Nat.succ_pos _⟩ • pSym K ⟨k + 1, Nat.succ_pos _⟩)
        (fun i => plethMap a (hSym K i))
        (fun i => plethMap b (hSym K i))
        (plethMap_hSym_ode a) (plethMap_hSym_ode b) m
      rw [hm]
      apply Finset.sum_congr rfl
      intro k _
      rw [add_smul])
  exact h n

private lemma plethMap_eSym_add {K : Type*} [Field K] [CharZero K] (a b : ℕ+ → K) (n : ℕ) :
    plethMap (fun r => a r + b r) (eSym K n) =
      ∑ i ∈ Finset.range (n + 1), plethMap a (eSym K i) * plethMap b (eSym K (n - i)) := by
  have h := seq_ode_unique
    (fun k => (((-1 : K) ^ k * (a ⟨k + 1, Nat.succ_pos _⟩ + b ⟨k + 1, Nat.succ_pos _⟩)) •
      pSym K ⟨k + 1, Nat.succ_pos _⟩))
    (fun m => plethMap (fun r => a r + b r) (eSym K m))
    (fun m => ∑ i ∈ Finset.range (m + 1), plethMap a (eSym K i) * plethMap b (eSym K (m - i)))
    (by simp [eSym])
    (fun m => plethMap_eSym_ode (fun r => a r + b r) m)
    (fun m => by
      have hm := seqMul_ode
        (fun k => ((-1 : K) ^ k * a ⟨k + 1, Nat.succ_pos _⟩) • pSym K ⟨k + 1, Nat.succ_pos _⟩)
        (fun k => ((-1 : K) ^ k * b ⟨k + 1, Nat.succ_pos _⟩) • pSym K ⟨k + 1, Nat.succ_pos _⟩)
        (fun i => plethMap a (eSym K i))
        (fun i => plethMap b (eSym K i))
        (plethMap_eSym_ode a) (plethMap_eSym_ode b) m
      rw [hm]
      apply Finset.sum_congr rfl
      intro k _
      rw [← add_smul, ← mul_add])
  exact h n

private lemma plethMap_one {K : Type*} [CommRing K] (f : SymFunc K) :
    plethMap (fun _ => (1 : K)) f = f := by
  have h : plethMap (fun _ => (1 : K)) = AlgHom.id K (SymFunc K) := by
    apply MvPolynomial.algHom_ext
    intro r
    simp [plethMap]
  exact AlgHom.congr_fun h f

private lemma plethMap_zero_hSym {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    plethMap (fun _ => (0 : K)) (hSym K n) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [hSym]
  | succ m =>
    have hne : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    apply smul_right_injective (SymFunc K) hne
    dsimp only
    rw [plethMap_hSym_ode]
    simp

private lemma plethMap_scale_pow_hSym {K : Type*} [Field K] [CharZero K]
    (a : K) (c : ℕ+ → K) (n : ℕ) :
    plethMap (fun r => a ^ (r : ℕ) * c r) (hSym K n) = a ^ n • plethMap c (hSym K n) := by
  have h := seq_ode_unique
    (fun k => (a ^ (k + 1) * c ⟨k + 1, Nat.succ_pos _⟩) • pSym K ⟨k + 1, Nat.succ_pos _⟩)
    (fun m => plethMap (fun r => a ^ (r : ℕ) * c r) (hSym K m))
    (fun m => a ^ m • plethMap c (hSym K m))
    (by simp [hSym])
    (fun m => plethMap_hSym_ode (fun r => a ^ (r : ℕ) * c r) m)
    (fun m => by
      rw [smul_comm, plethMap_hSym_ode, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hexp : m + 1 = (k + 1) + (m - k) := by omega
      rw [hexp, pow_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
      congr 1; ring)
  exact h n

private lemma plethMap_scale_pow_eSym {K : Type*} [Field K] [CharZero K]
    (a : K) (c : ℕ+ → K) (n : ℕ) :
    plethMap (fun r => a ^ (r : ℕ) * c r) (eSym K n) = a ^ n • plethMap c (eSym K n) := by
  have h := seq_ode_unique
    (fun k => ((-1 : K) ^ k * (a ^ (k + 1) * c ⟨k + 1, Nat.succ_pos _⟩)) •
      pSym K ⟨k + 1, Nat.succ_pos _⟩)
    (fun m => plethMap (fun r => a ^ (r : ℕ) * c r) (eSym K m))
    (fun m => a ^ m • plethMap c (eSym K m))
    (by simp [eSym])
    (fun m => plethMap_eSym_ode (fun r => a ^ (r : ℕ) * c r) m)
    (fun m => by
      rw [smul_comm, plethMap_eSym_ode, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hexp : m + 1 = (k + 1) + (m - k) := by omega
      rw [hexp, pow_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
      congr 1; ring)
  exact h n

private lemma omega_hSym {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    omega K (hSym K n) = eSym K n := by
  have h := seq_ode_unique
    (fun k => ((-1 : K) ^ k) • pSym K ⟨k + 1, Nat.succ_pos _⟩)
    (fun m => omega K (hSym K m))
    (fun m => eSym K m)
    (by simp [hSym, eSym])
    (fun m => by
      have := plethMap_hSym_ode (fun r : ℕ+ => (-1 : K) ^ ((r : ℕ) - 1)) m
      simpa [omega] using this)
    (fun m => by
      rw [eSym_succ_smul]
      apply Finset.sum_congr rfl
      intro k _
      rw [smul_mul_assoc])
  exact h n

private lemma omega_invol {K : Type*} [CommRing K] (f : SymFunc K) :
    omega K (omega K f) = f := by
  have h : (omega K).comp (omega K) = AlgHom.id K (SymFunc K) := by
    apply MvPolynomial.algHom_ext
    intro r
    simp only [AlgHom.comp_apply, AlgHom.id_apply, omega, plethMap, MvPolynomial.aeval_X,
      map_smul, smul_smul, ← mul_pow]
    norm_num
  exact AlgHom.congr_fun h f

private lemma omega_eSym {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    omega K (eSym K n) = hSym K n := by
  rw [← omega_hSym, omega_invol]

private lemma plethMap_neg_one_hSym {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    plethMap (fun _ => (-1 : K)) (hSym K n) = ((-1 : K) ^ n) • eSym K n := by
  have heq : (fun _ : ℕ+ => (-1 : K)) = fun r : ℕ+ => (-1 : K) ^ (r : ℕ) * (-1 : K) ^ ((r : ℕ) - 1) := by
    funext r
    rw [← pow_add]
    have hpos : 1 ≤ (r : ℕ) := r.2
    have hodd : (r : ℕ) + ((r : ℕ) - 1) = 2 * ((r : ℕ) - 1) + 1 := by omega
    rw [hodd, pow_succ, pow_mul]
    norm_num
  rw [heq, plethMap_scale_pow_hSym, ← omega, omega_hSym]

private lemma plethMap_neg_pow_hSym {K : Type*} [Field K] [CharZero K] (a : K) (n : ℕ) :
    plethMap (fun r => -(a ^ (r : ℕ))) (hSym K n) = ((-a) ^ n) • eSym K n := by
  have heq : (fun r : ℕ+ => -(a ^ (r : ℕ))) = fun r : ℕ+ => a ^ (r : ℕ) * (-1 : K) := by
    funext r; ring
  rw [heq, plethMap_scale_pow_hSym, plethMap_neg_one_hSym, smul_smul, ← mul_pow]
  congr 1; ring

private lemma plethMap_neg_pow_eSym {K : Type*} [Field K] [CharZero K] (a : K) (n : ℕ) :
    plethMap (fun r => -(a ^ (r : ℕ))) (eSym K n) = ((-a) ^ n) • hSym K n := by
  have heq : (fun r : ℕ+ => -(a ^ (r : ℕ))) =
      fun r : ℕ+ => (-a) ^ (r : ℕ) * (-1 : K) ^ ((r : ℕ) - 1) := by
    funext r
    rw [neg_pow, mul_comm ((-1 : K) ^ (r : ℕ)), mul_assoc, ← pow_add]
    have hpos : 1 ≤ (r : ℕ) := r.2
    have hodd : (r : ℕ) + ((r : ℕ) - 1) = 2 * ((r : ℕ) - 1) + 1 := by omega
    rw [hodd, pow_succ, pow_mul]
    norm_num
  rw [heq, plethMap_scale_pow_eSym, ← omega, omega_eSym]

private lemma sum_eSym_hSym_alt {K : Type*} [Field K] [CharZero K] (d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), ((-1 : K) ^ i) • (eSym K i * hSym K (d - i)) =
      if d = 0 then 1 else 0 := by
  have h0 := plethMap_hSym_add (fun _ : ℕ+ => (-1 : K)) (fun _ : ℕ+ => (1 : K)) d
  have hzero : (fun _ : ℕ+ => (-1 : K) + (1 : K)) = fun _ => (0 : K) := by funext _; ring
  rw [hzero, plethMap_zero_hSym] at h0
  rw [h0]
  apply Finset.sum_congr rfl
  intro i _
  rw [plethMap_neg_one_hSym, plethMap_one, smul_mul_assoc]

private lemma sum_hSym_eSym_alt {K : Type*} [Field K] [CharZero K] (d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), ((-1 : K) ^ i) • (hSym K i * eSym K (d - i)) =
      if d = 0 then 1 else 0 := by
  have h := congrArg (omega K) (sum_eSym_hSym_alt (K := K) d)
  rw [map_sum] at h
  have hrhs : omega K (if d = 0 then (1 : SymFunc K) else 0) = if d = 0 then 1 else 0 := by
    split_ifs <;> simp
  rw [hrhs] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_mul, omega_eSym, omega_hSym]

private lemma pleth1m_hSym_expand {K : Type*} [Field K] [CharZero K] (q : K) (r : ℕ) :
    pleth1m q (hSym K r) =
      ∑ j ∈ Finset.range (r + 1), ((-q) ^ (r - j)) • (hSym K j * eSym K (r - j)) := by
  have h := plethMap_hSym_add (fun _ : ℕ+ => (1 : K)) (fun s : ℕ+ => -(q ^ (s : ℕ))) r
  have heq : (fun s : ℕ+ => (1 : K) + -(q ^ (s : ℕ))) = fun s : ℕ+ => 1 - q ^ (s : ℕ) := by
    funext s; ring
  rw [heq] at h
  change plethMap (fun s : ℕ+ => 1 - q ^ (s : ℕ)) (hSym K r) = _
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  rw [plethMap_one, plethMap_neg_pow_hSym, mul_smul_comm]

private lemma plethScalar_hSym_ode {K : Type*} [Field K] [CharZero K] (c : ℕ+ → K) (n : ℕ) :
    ((n + 1 : ℕ) : K) * plethScalar c (hSym K (n + 1)) =
      ∑ k ∈ Finset.range (n + 1), c ⟨k + 1, Nat.succ_pos _⟩ * plethScalar c (hSym K (n - k)) := by
  have h := congrArg (plethScalar c) (hSym_succ_smul (K := K) n)
  rw [map_smul, smul_eq_mul, map_sum] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro k _
  let r : ℕ+ := ⟨k + 1, Nat.succ_pos _⟩
  rw [map_mul]
  have hX : plethScalar c (pSym K r) = c r := by
    unfold plethScalar pSym
    exact MvPolynomial.aeval_X c r
  exact congrArg (· * plethScalar c (hSym K (n - k))) hX

private lemma plethScalar_eSym_ode {K : Type*} [Field K] [CharZero K] (c : ℕ+ → K) (n : ℕ) :
    ((n + 1 : ℕ) : K) * plethScalar c (eSym K (n + 1)) =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : K) ^ k * c ⟨k + 1, Nat.succ_pos _⟩) * plethScalar c (eSym K (n - k)) := by
  have h := congrArg (plethScalar c) (eSym_succ_smul (K := K) n)
  rw [map_smul, smul_eq_mul, map_sum] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro k _
  let r : ℕ+ := ⟨k + 1, Nat.succ_pos _⟩
  rw [map_smul, map_mul, smul_eq_mul]
  have hX : plethScalar c (pSym K r) = c r := by
    unfold plethScalar pSym
    exact MvPolynomial.aeval_X c r
  change (-1 : K) ^ k * (plethScalar c (pSym K r) * plethScalar c (eSym K (n - k))) =
    ((-1 : K) ^ k * c r) * plethScalar c (eSym K (n - k))
  rw [hX, mul_assoc]

private lemma plethScalar_one_sub_hSym {K : Type*} [Field K] [CharZero K] (a : K) (n : ℕ) :
    plethScalar (fun r => 1 - a ^ (r : ℕ)) (hSym K n) = if n = 0 then 1 else 1 - a := by
  have h := seq_ode_unique (K := K) (R := K)
    (fun k => 1 - a ^ (k + 1))
    (fun m => plethScalar (fun r => 1 - a ^ (r : ℕ)) (hSym K m))
    (fun m => if m = 0 then 1 else 1 - a)
    (by simp [hSym])
    (fun m => by simpa [smul_eq_mul] using plethScalar_hSym_ode (fun r => 1 - a ^ (r : ℕ)) m)
    (fun m => by
      simp only [Nat.succ_ne_zero, ↓reduceIte, smul_eq_mul]
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, ↓reduceIte, mul_one]
      have hsum : ∑ k ∈ Finset.range m, (1 - a ^ (k + 1)) * (if m - k = 0 then 1 else 1 - a) =
          (m : K) * (1 - a) - a * (1 - a ^ m) := by
        induction m with
        | zero => simp
        | succ d ih =>
          rw [Finset.sum_range_succ]
          have hsub0 : d + 1 - d ≠ 0 := by omega
          simp only [hsub0, ↓reduceIte]
          have hcongr : ∑ k ∈ Finset.range d, (1 - a ^ (k + 1)) * (if d + 1 - k = 0 then 1 else 1 - a) =
              ∑ k ∈ Finset.range d, (1 - a ^ (k + 1)) * (if d - k = 0 then 1 else 1 - a) := by
            apply Finset.sum_congr rfl
            intro k hk
            have hklt := Finset.mem_range.mp hk
            have h1 : d + 1 - k ≠ 0 := by omega
            have h2 : d - k ≠ 0 := by omega
            simp [h1, h2]
          rw [hcongr, ih, Nat.cast_succ]
          ring
      rw [hsum, Nat.cast_succ]
      ring)
  exact h n

private lemma plethScalar_one_sub_eSym {K : Type*} [Field K] [CharZero K] (a : K) (n : ℕ) :
    plethScalar (fun r => 1 - a ^ (r : ℕ)) (eSym K n) =
      if n = 0 then 1 else (-a) ^ (n - 1) * (1 - a) := by
  have h := seq_ode_unique (K := K) (R := K)
    (fun k => (-1 : K) ^ k * (1 - a ^ (k + 1)))
    (fun m => plethScalar (fun r => 1 - a ^ (r : ℕ)) (eSym K m))
    (fun m => if m = 0 then 1 else (-a) ^ (m - 1) * (1 - a))
    (by simp [eSym])
    (fun m => by simpa [smul_eq_mul] using plethScalar_eSym_ode (fun r => 1 - a ^ (r : ℕ)) m)
    (fun m => by
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, smul_eq_mul]
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, ↓reduceIte, mul_one]
      have hsum : ∑ k ∈ Finset.range m,
          ((-1 : K) ^ k * (1 - a ^ (k + 1))) *
            (if m - k = 0 then 1 else (-a) ^ (m - k - 1) * (1 - a)) =
          if m = 0 then 0 else
            (-1 : K) ^ (m - 1) * (1 - a ^ m) -
              (m : K) * ((-1 : K) ^ (m - 1) * a ^ m * (1 - a)) := by
        cases m with
        | zero => simp
        | succ d =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hstep : ∑ k ∈ Finset.range (d + 1),
              ((-1 : K) ^ k * (1 - a ^ (k + 1))) *
                (if d + 1 - k = 0 then 1 else (-a) ^ (d + 1 - k - 1) * (1 - a)) =
              ∑ k ∈ Finset.range (d + 1),
                ((-1 : K) ^ d * a ^ (d - k) * (1 - a) -
                 (-1 : K) ^ d * a ^ (d + 1) * (1 - a)) := by
            apply Finset.sum_congr rfl
            intro k hk
            have hklt : k < d + 1 := Finset.mem_range.mp hk
            have hne0 : d + 1 - k ≠ 0 := by omega
            simp only [hne0, ↓reduceIte]
            have hdk : d + 1 - k - 1 = d - k := by omega
            rw [hdk, neg_pow a (d - k)]
            have hsign : (-1 : K) ^ k * (-1 : K) ^ (d - k) = (-1 : K) ^ d := by
              rw [← pow_add]; congr 1; omega
            have hexp : a ^ (k + 1) * a ^ (d - k) = a ^ (d + 1) := by
              rw [← pow_add]; congr 1; omega
            calc ((-1 : K) ^ k * (1 - a ^ (k + 1))) * (((-1 : K) ^ (d - k) * a ^ (d - k)) * (1 - a))
                = ((-1 : K) ^ k * (-1 : K) ^ (d - k)) * a ^ (d - k) * (1 - a) -
                  ((-1 : K) ^ k * (-1 : K) ^ (d - k)) * (a ^ (k + 1) * a ^ (d - k)) * (1 - a) := by ring
              _ = (-1 : K) ^ d * a ^ (d - k) * (1 - a) -
                  (-1 : K) ^ d * a ^ (d + 1) * (1 - a) := by rw [hsign, hexp]
          rw [hstep, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          congr 1
          have hmul : ∑ k ∈ Finset.range (d + 1), (-1 : K) ^ d * a ^ (d - k) * (1 - a) =
              (-1 : K) ^ d * ∑ k ∈ Finset.range (d + 1), (a ^ (d - k) - a ^ (d - k + 1)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            rw [pow_succ]; ring
          rw [hmul]
          congr 1
          have href : ∑ k ∈ Finset.range (d + 1), (a ^ (d - k) - a ^ (d - k + 1)) =
              ∑ k ∈ Finset.range (d + 1), (a ^ k - a ^ (k + 1)) := by
            rw [← Finset.sum_range_reflect (fun k => a ^ k - a ^ (k + 1)) (d + 1)]
            simp
          rw [href]
          simpa using Finset.sum_range_sub' (fun k => a ^ k) (d + 1)
      rw [hsum]
      cases m with
      | zero => simp
      | succ d =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [Nat.cast_succ, neg_pow a (d + 1), pow_succ (-1 : K) d, pow_succ a (d + 1)]
        ring)
  exact h n

-- ============================================================================
-- Properties of monomPerp, perpOp, weightedDeg, and the shift/commutation rules
-- ============================================================================

private lemma pDerivOp_mul {K : Type*} [Field K] (r : ℕ+) (P Q : SymFunc K) :
    pDerivOp K r (P * Q) = pDerivOp K r P * Q + P * pDerivOp K r Q := by
  change (r : K) • MvPolynomial.pderiv r (P * Q) =
    ((r : K) • MvPolynomial.pderiv r P) * Q + P * ((r : K) • MvPolynomial.pderiv r Q)
  rw [MvPolynomial.pderiv_mul, smul_add, smul_mul_assoc, mul_smul_comm]

private lemma pDerivOp_pSym {K : Type*} [Field K] (r s : ℕ+) :
    pDerivOp K r (pSym K s) = if r = s then (r : K) • (1 : SymFunc K) else 0 := by
  change (r : K) • MvPolynomial.pderiv r (MvPolynomial.X s) = _
  rw [MvPolynomial.pderiv_X]
  split_ifs with h
  · subst h; simp [Pi.single_eq_same]
  · simp [Pi.single_eq_of_ne (Ne.symm h)]

private lemma pDerivOp_one {K : Type*} [Field K] (r : ℕ+) :
    pDerivOp K r (1 : SymFunc K) = 0 := by
  simp [pDerivOp]

private lemma noncommProd_subset_eq_one {M ι : Type*} [Monoid M]
    {s t : Finset ι} (hst : s ⊆ t) (f : ι → M)
    (ht : (t : Set ι).Pairwise (Function.onFun Commute f))
    (hs : (s : Set ι).Pairwise (Function.onFun Commute f))
    (h1 : ∀ x ∈ t, x ∉ s → f x = 1) :
    t.noncommProd f ht = s.noncommProd f hs := by
  have hunion : t = s ∪ (t \ s) := (Finset.union_sdiff_of_subset hst).symm
  have hdisj : Disjoint s (t \ s) := Finset.disjoint_sdiff
  have hts : ((t \ s : Finset ι) : Set ι).Pairwise (Function.onFun Commute f) :=
    ht.mono (by intro x hx; exact (Finset.mem_sdiff.mp hx).1)
  have hprod1 : (t \ s).noncommProd f hts = 1 := by
    rw [Finset.noncommProd_eq_pow_card (t \ s) f hts 1
      (fun x hx => h1 x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2), one_pow]
  have hcongr : t.noncommProd f ht = (s ∪ (t \ s)).noncommProd f (hunion ▸ ht) :=
    Finset.noncommProd_congr hunion (fun _ _ => rfl) _
  rw [hcongr, Finset.noncommProd_union_of_disjoint hdisj, hprod1, mul_one]

private lemma monomPerp_eq_prod_of_subset {K : Type*} [Field K]
    (m : ℕ+ →₀ ℕ) (S : Finset ℕ+) (hS : m.support ⊆ S) :
    monomPerp (K := K) m =
      S.noncommProd (fun r => (pDerivOp K r) ^ (m r)) (by
        intro r _ s _ _
        exact (pDerivOp_comm r s).pow_pow (m r) (m s)) := by
  unfold monomPerp
  symm
  apply noncommProd_subset_eq_one hS
  intro r _ hr
  have h0 : m r = 0 := Finsupp.notMem_support_iff.mp hr
  rw [h0, pow_zero]

private lemma monomPerp_zero {K : Type*} [Field K] :
    monomPerp (K := K) 0 = LinearMap.id := by
  simp [monomPerp]
  rfl

private lemma monomPerp_add {K : Type*} [Field K] (m₁ m₂ : ℕ+ →₀ ℕ) :
    monomPerp (K := K) (m₁ + m₂) = monomPerp m₁ ∘ₗ monomPerp m₂ := by
  let S := m₁.support ∪ m₂.support
  have h1 : m₁.support ⊆ S := Finset.subset_union_left
  have h2 : m₂.support ⊆ S := Finset.subset_union_right
  have h12 : (m₁ + m₂).support ⊆ S := Finsupp.support_add
  rw [monomPerp_eq_prod_of_subset (m₁ + m₂) S h12,
      monomPerp_eq_prod_of_subset m₁ S h1,
      monomPerp_eq_prod_of_subset m₂ S h2]
  have hgen : ∀ (T : Finset ℕ+)
      (h12 : (T : Set ℕ+).Pairwise (Function.onFun Commute (fun r => (pDerivOp K r) ^ ((m₁ + m₂) r))))
      (h1 : (T : Set ℕ+).Pairwise (Function.onFun Commute (fun r => (pDerivOp K r) ^ (m₁ r))))
      (h2 : (T : Set ℕ+).Pairwise (Function.onFun Commute (fun r => (pDerivOp K r) ^ (m₂ r)))),
      T.noncommProd (fun r => (pDerivOp K r) ^ ((m₁ + m₂) r)) h12 =
      T.noncommProd (fun r => (pDerivOp K r) ^ (m₁ r)) h1 *
      T.noncommProd (fun r => (pDerivOp K r) ^ (m₂ r)) h2 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro h12 h1 h2
      rw [Finset.noncommProd_empty, Finset.noncommProd_empty, Finset.noncommProd_empty, mul_one]
    | insert a t ha ih =>
      intro h12 h1 h2
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
          Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
          Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
          ih (h12.mono (Finset.subset_insert a t))
             (h1.mono (Finset.subset_insert a t))
             (h2.mono (Finset.subset_insert a t)),
          Finsupp.add_apply, pow_add]
      have hcomm_t : Commute ((pDerivOp K a) ^ (m₂ a))
          (t.noncommProd (fun r => (pDerivOp K r) ^ (m₁ r))
            (h1.mono (Finset.subset_insert a t))) := by
        apply Finset.noncommProd_commute
        intro r _
        exact (pDerivOp_comm a r).pow_pow (m₂ a) (m₁ r)
      rw [mul_assoc, ← mul_assoc ((pDerivOp K a) ^ (m₂ a)), hcomm_t.eq, mul_assoc, mul_assoc]
  exact hgen S
    (by intro r _ s _ _; exact (pDerivOp_comm r s).pow_pow ((m₁ + m₂) r) ((m₁ + m₂) s))
    (by intro r _ s _ _; exact (pDerivOp_comm r s).pow_pow (m₁ r) (m₁ s))
    (by intro r _ s _ _; exact (pDerivOp_comm r s).pow_pow (m₂ r) (m₂ s))

private lemma monomPerp_single_pow {K : Type*} [Field K] (r : ℕ+) (e : ℕ) :
    monomPerp (K := K) (Finsupp.single r e) = (pDerivOp K r) ^ e := by
  have hsub : (Finsupp.single r e).support ⊆ {r} := Finsupp.support_single_subset
  rw [monomPerp_eq_prod_of_subset (Finsupp.single r e) {r} hsub,
      Finset.noncommProd_singleton, Finsupp.single_eq_same]

private lemma monomPerp_single {K : Type*} [Field K] (r : ℕ+) :
    monomPerp (K := K) (Finsupp.single r 1) = pDerivOp K r := by
  rw [monomPerp_single_pow, pow_one]

private lemma perpOp_eq_sum_of_subset {K : Type*} [Field K] (f : SymFunc K)
    (S : Finset (ℕ+ →₀ ℕ)) (hS : f.support ⊆ S) :
    perpOp f = ∑ m ∈ S, f.coeff m • monomPerp m := by
  unfold perpOp
  apply Finset.sum_subset hS
  intro m _ hm
  rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul]

private lemma perpOp_add {K : Type*} [Field K] (f g : SymFunc K) :
    perpOp (f + g) = perpOp f + perpOp g := by
  let S := f.support ∪ g.support
  have hfg : (f + g).support ⊆ S := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add] at hm
    rw [Finset.mem_union]
    by_cases h1 : f.coeff m = 0
    · rw [h1, zero_add] at hm; exact Or.inr (MvPolynomial.mem_support_iff.mpr hm)
    · exact Or.inl (MvPolynomial.mem_support_iff.mpr h1)
  rw [perpOp_eq_sum_of_subset (f + g) S hfg,
      perpOp_eq_sum_of_subset f S Finset.subset_union_left,
      perpOp_eq_sum_of_subset g S Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_add, add_smul]

private lemma perpOp_smul {K : Type*} [Field K] (c : K) (f : SymFunc K) :
    perpOp (c • f) = c • perpOp f := by
  have hsub : (c • f).support ⊆ f.support := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul] at hm
    exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm)
  rw [perpOp_eq_sum_of_subset (c • f) f.support hsub, perpOp, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

private lemma perpOp_zero {K : Type*} [Field K] : perpOp (0 : SymFunc K) = 0 := by
  simp [perpOp]

private lemma perpOp_monomial {K : Type*} [Field K] (m : ℕ+ →₀ ℕ) (c : K) :
    perpOp (MvPolynomial.monomial m c) = c • monomPerp m := by
  have hsub : (MvPolynomial.monomial m c).support ⊆ {m} := by
    intro x hx
    rw [Finset.mem_singleton]
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hx
    by_contra hne
    exact hx (if_neg (Ne.symm hne))
  rw [perpOp_eq_sum_of_subset _ {m} hsub, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

private lemma perpOp_one {K : Type*} [Field K] : perpOp (1 : SymFunc K) = LinearMap.id := by
  have h1 : (1 : SymFunc K) = MvPolynomial.monomial 0 1 := by
    rw [MvPolynomial.monomial_zero', map_one]
  rw [h1, perpOp_monomial, one_smul, monomPerp_zero]

private lemma perpOp_pSym {K : Type*} [Field K] (r : ℕ+) :
    perpOp (pSym K r) = pDerivOp K r := by
  unfold pSym
  rw [MvPolynomial.X, perpOp_monomial, one_smul, monomPerp_single]

private lemma perpOp_mul {K : Type*} [Field K] (f g : SymFunc K) :
    perpOp (f * g) = perpOp f ∘ₗ perpOp g := by
  induction f using MvPolynomial.induction_on' with
  | monomial m₁ c₁ =>
    induction g using MvPolynomial.induction_on' with
    | monomial m₂ c₂ =>
      rw [MvPolynomial.monomial_mul, perpOp_monomial, perpOp_monomial, perpOp_monomial,
          monomPerp_add, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
    | add g₁ g₂ ih₁ ih₂ =>
      rw [mul_add, perpOp_add, perpOp_add, ih₁, ih₂, LinearMap.comp_add]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_mul, perpOp_add, perpOp_add, ih₁, ih₂, LinearMap.add_comp]

private lemma perpOp_comm {K : Type*} [Field K] (f g P : SymFunc K) :
    perpOp f (perpOp g P) = perpOp g (perpOp f P) := by
  have h := congrArg (fun L => L P) (perpOp_mul f g)
  have h2 := congrArg (fun L => L P) (perpOp_mul g f)
  rw [mul_comm] at h
  exact h.symm.trans h2

private lemma perpOp_sum {K ι : Type*} [Field K] (s : Finset ι) (f : ι → SymFunc K) :
    perpOp (∑ i ∈ s, f i) = ∑ i ∈ s, perpOp (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [perpOp_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, perpOp_add, ih]

private lemma perpOp_one_apply {K : Type*} [Field K] (P : SymFunc K) :
    perpOp (1 : SymFunc K) P = P := by
  rw [perpOp_one]; rfl

private lemma monomDeg_add (m₁ m₂ : ℕ+ →₀ ℕ) :
    monomDeg (m₁ + m₂) = monomDeg m₁ + monomDeg m₂ := by
  unfold monomDeg
  exact Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)

private lemma monomDeg_single (r : ℕ+) (e : ℕ) :
    monomDeg (Finsupp.single r e) = (r : ℕ) * e := by
  unfold monomDeg
  exact Finsupp.sum_single_index (mul_zero _)

private lemma monomDeg_zero : monomDeg 0 = 0 := by
  simp [monomDeg]

private lemma weightedDeg_pDerivOp_le {K : Type*} [Field K] (r : ℕ+) (P : SymFunc K)
    (m : ℕ+ →₀ ℕ) (hm : m ∈ (pDerivOp K r P).support) :
    ∃ m' ∈ P.support, monomDeg m + (r : ℕ) = monomDeg m' := by
  have hsmul : m ∈ (MvPolynomial.pderiv r P).support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    change ((r : K) • MvPolynomial.pderiv r P).coeff m ≠ 0 at hm
    rw [MvPolynomial.coeff_smul, smul_eq_mul] at hm
    exact right_ne_zero_of_mul hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hsmul
  have hne : P.coeff (m + Finsupp.single r 1) ≠ 0 := by
    intro hc; apply hsmul; rw [hc, zero_mul]
  refine ⟨m + Finsupp.single r 1, MvPolynomial.mem_support_iff.mpr hne, ?_⟩
  rw [monomDeg_add, monomDeg_single, mul_one]

private lemma monomPerp_support_deg {K : Type*} [Field K] (m₀ : ℕ+ →₀ ℕ) (P : SymFunc K) :
    ∀ m ∈ (monomPerp (K := K) m₀ P).support,
      ∃ m' ∈ P.support, monomDeg m + monomDeg m₀ = monomDeg m' := by
  induction m₀ using Finsupp.induction with
  | zero =>
    intro m hm
    rw [monomPerp_zero] at hm
    exact ⟨m, hm, by simp [monomDeg_zero]⟩
  | single_add r e m₀ hrm he ih =>
    have hsplit : Finsupp.single r e + m₀ =
        Finsupp.single r 1 + (Finsupp.single r (e - 1) + m₀) := by
      ext s
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> omega
    -- Easier: induct on e directly for single r e
    have hpow : ∀ k : ℕ, ∀ Q : SymFunc K,
        ∀ m ∈ ((pDerivOp K r) ^ k) Q |>.support,
          ∃ m' ∈ Q.support, monomDeg m + (r : ℕ) * k = monomDeg m' := by
      intro k
      induction k with
      | zero =>
        intro Q m hm
        exact ⟨m, hm, by simp⟩
      | succ k ihk =>
        intro Q m hm
        rw [pow_succ'] at hm
        obtain ⟨m₁, hm₁, hdeg1⟩ := weightedDeg_pDerivOp_le r (((pDerivOp K r) ^ k) Q) m hm
        obtain ⟨m₂, hm₂, hdeg2⟩ := ihk Q m₁ hm₁
        refine ⟨m₂, hm₂, ?_⟩
        rw [Nat.mul_succ]; omega
    intro m hm
    rw [monomPerp_add, LinearMap.comp_apply, monomPerp_single_pow] at hm
    obtain ⟨m₁, hm₁, hdeg1⟩ := hpow e (monomPerp m₀ P) m hm
    obtain ⟨m₂, hm₂, hdeg2⟩ := ih m₁ hm₁
    refine ⟨m₂, hm₂, ?_⟩
    rw [monomDeg_add, monomDeg_single]; omega

private lemma perpOp_eq_zero_of_homDeg_gt {K : Type*} [Field K] {d : ℕ} {f P : SymFunc K}
    (hf : f ∈ homDeg K d) (hd : weightedDeg P < d) :
    perpOp f P = 0 := by
  by_contra hne
  have hsup : (perpOp f P).support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hne (MvPolynomial.support_eq_empty.mp hemp)
  obtain ⟨m, hm⟩ := hsup
  unfold perpOp at hm
  rw [LinearMap.sum_apply] at hm
  have hmem : ∃ m₀ ∈ f.support, m ∈ (f.coeff m₀ • monomPerp m₀ P).support := by
    by_contra hall
    push_neg at hall
    have : (∑ m₀ ∈ f.support, (f.coeff m₀ • monomPerp m₀) P).coeff m = 0 := by
      rw [MvPolynomial.coeff_sum]
      apply Finset.sum_eq_zero
      intro m₀ hm₀
      have := hall m₀ hm₀
      rw [MvPolynomial.mem_support_iff, not_not] at this
      exact this
    exact (MvPolynomial.mem_support_iff.mp hm) this
  obtain ⟨m₀, hm₀, hm'⟩ := hmem
  have hm'' : m ∈ (monomPerp m₀ P).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul] at hm'
    exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm')
  obtain ⟨m', hm'P, hdeg⟩ := monomPerp_support_deg m₀ P m hm''
  have hdm₀ : monomDeg m₀ = d := hf m₀ hm₀
  have hle : monomDeg m' ≤ weightedDeg P := Finset.le_sup (f := monomDeg) hm'P
  omega

private lemma homDeg_one {K : Type*} [Field K] : (1 : SymFunc K) ∈ homDeg K 0 := by
  intro m hm
  have : m = 0 := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
    by_contra h
    exact hm (if_neg (Ne.symm h))
  rw [this, monomDeg_zero]

private lemma homDeg_pSym {K : Type*} [Field K] (r : ℕ+) : pSym K r ∈ homDeg K (r : ℕ) := by
  intro m hm
  rw [pSym, MvPolynomial.mem_support_iff, MvPolynomial.coeff_X'] at hm
  have : m = Finsupp.single r 1 := by
    by_contra h
    exact hm (if_neg (Ne.symm h))
  rw [this, monomDeg_single, mul_one]

private lemma homDeg_mul {K : Type*} [Field K] {a b : ℕ} {f g : SymFunc K}
    (hf : f ∈ homDeg K a) (hg : g ∈ homDeg K b) : f * g ∈ homDeg K (a + b) := by
  intro m hm
  have hsub := MvPolynomial.support_mul f g hm
  rcases Finset.mem_add.mp hsub with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  rw [monomDeg_add, hf m₁ hm₁, hg m₂ hm₂]

private lemma homDeg_hSym {K : Type*} [Field K] (n : ℕ) : hSym K n ∈ homDeg K n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [hSym]; exact homDeg_one
    | succ m =>
      rw [hSym]
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro k _
      let r : ℕ+ := ⟨k.1 + 1, Nat.succ_pos _⟩
      have hmem : pSym K r * hSym K (m - k.1) ∈ homDeg K ((r : ℕ) + (m - k.1)) :=
        homDeg_mul (homDeg_pSym r) (ih (m - k.1) (by omega))
      have heq : (r : ℕ) + (m - k.1) = m + 1 := by change k.1 + 1 + (m - k.1) = m + 1; omega
      simpa [heq] using hmem

private lemma homDeg_eSym {K : Type*} [Field K] (n : ℕ) : eSym K n ∈ homDeg K n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [eSym]; exact homDeg_one
    | succ m =>
      rw [eSym]
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro k _
      apply Submodule.smul_mem
      let r : ℕ+ := ⟨k.1 + 1, Nat.succ_pos _⟩
      have hmem : pSym K r * eSym K (m - k.1) ∈ homDeg K ((r : ℕ) + (m - k.1)) :=
        homDeg_mul (homDeg_pSym r) (ih (m - k.1) (by omega))
      have heq : (r : ℕ) + (m - k.1) = m + 1 := by change k.1 + 1 + (m - k.1) = m + 1; omega
      simpa [heq] using hmem

private lemma plethMap_monomial {K : Type*} [CommRing K] (c : ℕ+ → K) (m : ℕ+ →₀ ℕ) (a : K) :
    plethMap c (MvPolynomial.monomial m a) =
      MvPolynomial.monomial m (a * m.prod (fun r e => (c r) ^ e)) := by
  unfold plethMap
  rw [MvPolynomial.aeval_monomial, Finsupp.prod]
  have hprod : ∏ r ∈ m.support, (c r • (MvPolynomial.X r : SymFunc K)) ^ m r =
      (∏ r ∈ m.support, (c r) ^ m r) • ∏ r ∈ m.support, (MvPolynomial.X r : SymFunc K) ^ m r := by
    induction m.support using Finset.induction_on with
    | empty => simp
    | insert s t hs ih =>
      rw [Finset.prod_insert hs, Finset.prod_insert hs, Finset.prod_insert hs, ih,
          smul_pow, smul_mul_smul_comm]
  rw [hprod, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul]
  have hX : ∏ r ∈ m.support, (MvPolynomial.X r : SymFunc K) ^ m r = MvPolynomial.monomial m 1 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
  rw [hX, MvPolynomial.smul_monomial, smul_eq_mul, mul_one, Finsupp.prod]

private lemma homDeg_plethMap {K : Type*} [Field K] (c : ℕ+ → K) {d : ℕ} {f : SymFunc K}
    (hf : f ∈ homDeg K d) : plethMap c f ∈ homDeg K d := by
  intro m hm
  have hcoeff : (plethMap c f).coeff m =
      f.coeff m * m.prod (fun r e => (c r) ^ e) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum, MvPolynomial.coeff_sum]
    have hcongr : ∑ x ∈ f.support, (plethMap c (MvPolynomial.monomial x (f.coeff x))).coeff m =
        ∑ x ∈ f.support, if x = m then f.coeff x * x.prod (fun r e => (c r) ^ e) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [plethMap_monomial, MvPolynomial.coeff_monomial]
    rw [hcongr, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · have : f.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hmem
      simp [this]
  rw [MvPolynomial.mem_support_iff, hcoeff] at hm
  exact hf m (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm))

private lemma perpOp_pleth_hSym_zero_of_gt {K : Type*} [Field K] (c : ℕ+ → K)
    {r : ℕ} {P : SymFunc K} (hr : weightedDeg P < r) :
    perpOp (plethMap c (hSym K r)) P = 0 :=
  perpOp_eq_zero_of_homDeg_gt (homDeg_plethMap c (homDeg_hSym r)) hr

private lemma perpOp_eSym_zero_of_gt {K : Type*} [Field K]
    {r : ℕ} {P : SymFunc K} (hr : weightedDeg P < r) :
    perpOp (eSym K r) P = 0 :=
  perpOp_eq_zero_of_homDeg_gt (homDeg_eSym r) hr

private lemma Bop_eq_sum {K : Type*} [Field K] (q : K) (m : ℤ) (P : SymFunc K)
    (N : ℕ) (hN : weightedDeg P ≤ N) :
    Bop q m P = ∑ r ∈ Finset.range (N + 1),
      ((-1 : K) ^ r) • (eSymZ K (m + (r : ℤ)) * perpOp (pleth1m q (hSym K r)) P) := by
  unfold Bop
  apply finsum_eq_sum_of_support_subset
  intro r hr
  simp only [Function.mem_support, ne_eq] at hr
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  push_neg at hge
  apply hr
  have hgt : weightedDeg P < r := by omega
  rw [pleth1m, perpOp_pleth_hSym_zero_of_gt _ hgt, mul_zero, smul_zero]

private lemma Cop_eq_sum {K : Type*} [Field K] (q : K) (m : ℤ) (P : SymFunc K)
    (N : ℕ) (hN : weightedDeg P ≤ N) :
    Cop q m P = ((-q⁻¹) ^ (m - 1)) • ∑ r ∈ Finset.range (N + 1),
      (q⁻¹ ^ r) • (hSymZ K (m + (r : ℤ)) * perpOp (pleth1m q (hSym K r)) P) := by
  unfold Cop
  congr 1
  apply finsum_eq_sum_of_support_subset
  intro r hr
  simp only [Function.mem_support, ne_eq] at hr
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  push_neg at hge
  apply hr
  have hgt : weightedDeg P < r := by omega
  rw [pleth1m, perpOp_pleth_hSym_zero_of_gt _ hgt, mul_zero, smul_zero]

private lemma Sop_eq_sum {K : Type*} [Field K] (m : ℤ) (P : SymFunc K)
    (N : ℕ) (hN : weightedDeg P ≤ N) :
    Sop m P = ∑ r ∈ Finset.range (N + 1),
      ((-1 : K) ^ r) • (hSymZ K (m + (r : ℤ)) * perpOp (eSym K r) P) := by
  unfold Sop
  apply finsum_eq_sum_of_support_subset
  intro r hr
  simp only [Function.mem_support, ne_eq] at hr
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  push_neg at hge
  apply hr
  have hgt : weightedDeg P < r := by omega
  rw [perpOp_eSym_zero_of_gt hgt, mul_zero, smul_zero]

private lemma perpOp_pleth_hSym_succ {K : Type*} [Field K] [CharZero K]
    (c : ℕ+ → K) (n : ℕ) (P : SymFunc K) :
    ((n + 1 : ℕ) : K) • perpOp (plethMap c (hSym K (n + 1))) P =
      ∑ k ∈ Finset.range (n + 1),
        c ⟨k + 1, Nat.succ_pos _⟩ •
          pDerivOp K ⟨k + 1, Nat.succ_pos _⟩ (perpOp (plethMap c (hSym K (n - k))) P) := by
  have h := congrArg (fun f => perpOp f P) (plethMap_hSym_ode c n)
  rw [perpOp_smul, perpOp_sum, LinearMap.smul_apply, LinearMap.sum_apply] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro k _
  let r : ℕ+ := ⟨k + 1, Nat.succ_pos _⟩
  change perpOp ((c r • pSym K r) * plethMap c (hSym K (n - k))) P =
    c r • pDerivOp K r (perpOp (plethMap c (hSym K (n - k))) P)
  rw [smul_mul_assoc, perpOp_smul, perpOp_mul, perpOp_pSym, LinearMap.smul_apply, LinearMap.comp_apply]

private lemma perpOp_pleth_hSym_mul {K : Type*} [Field K] [CharZero K]
    (c : ℕ+ → K) (n : ℕ) (P Q : SymFunc K) :
    perpOp (plethMap c (hSym K n)) (P * Q) =
      ∑ i ∈ Finset.range (n + 1),
        perpOp (plethMap c (hSym K i)) P * perpOp (plethMap c (hSym K (n - i))) Q := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [hSym, perpOp_one_apply]
    | succ m =>
      have hne : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      apply smul_right_injective (SymFunc K) hne
      dsimp only
      rw [perpOp_pleth_hSym_succ]
      have h1 : ((m + 1 : ℕ) : K) • ∑ i ∈ Finset.range (m + 2),
          perpOp (plethMap c (hSym K i)) P * perpOp (plethMap c (hSym K (m + 1 - i))) Q =
        (∑ i ∈ Finset.range (m + 2), (i : K) •
          (perpOp (plethMap c (hSym K i)) P * perpOp (plethMap c (hSym K (m + 1 - i))) Q)) +
        (∑ i ∈ Finset.range (m + 2), ((m + 1 - i : ℕ) : K) •
          (perpOp (plethMap c (hSym K i)) P * perpOp (plethMap c (hSym K (m + 1 - i))) Q)) := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        have hle : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [← add_smul]
        congr 1
        exact_mod_cast (Nat.add_sub_of_le hle).symm
      rw [h1]
      have hA : ∑ i ∈ Finset.range (m + 2), (i : K) •
          (perpOp (plethMap c (hSym K i)) P * perpOp (plethMap c (hSym K (m + 1 - i))) Q) =
        ∑ k ∈ Finset.range (m + 1), c ⟨k + 1, Nat.succ_pos _⟩ •
          ∑ r ∈ Finset.range (m - k + 1),
            pDerivOp K ⟨k + 1, Nat.succ_pos _⟩ (perpOp (plethMap c (hSym K r)) P) *
              perpOp (plethMap c (hSym K (m - k - r))) Q := by
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_smul, add_zero]
        have hs : ∑ i ∈ Finset.range (m + 1), ((i + 1 : ℕ) : K) •
            (perpOp (plethMap c (hSym K (i + 1))) P * perpOp (plethMap c (hSym K (m + 1 - (i + 1)))) Q) =
          ∑ i ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (i + 1),
            c ⟨k + 1, Nat.succ_pos _⟩ •
              (pDerivOp K ⟨k + 1, Nat.succ_pos _⟩ (perpOp (plethMap c (hSym K (i - k))) P) *
                perpOp (plethMap c (hSym K (m - (k + (i - k))))) Q) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Nat.add_sub_add_right, ← smul_mul_assoc, perpOp_pleth_hSym_succ, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k hk
          have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [Nat.add_sub_of_le hki, smul_mul_assoc]
        rw [hs, sum_double_swap m (fun k r =>
          c ⟨k + 1, Nat.succ_pos _⟩ •
            (pDerivOp K ⟨k + 1, Nat.succ_pos _⟩ (perpOp (plethMap c (hSym K r)) P) *
              perpOp (plethMap c (hSym K (m - (k + r)))) Q))]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro r _
        have : m - (k + r) = m - k - r := by omega
        rw [this]
      have hB : ∑ i ∈ Finset.range (m + 2), ((m + 1 - i : ℕ) : K) •
          (perpOp (plethMap c (hSym K i)) P * perpOp (plethMap c (hSym K (m + 1 - i))) Q) =
        ∑ k ∈ Finset.range (m + 1), c ⟨k + 1, Nat.succ_pos _⟩ •
          ∑ r ∈ Finset.range (m - k + 1),
            perpOp (plethMap c (hSym K r)) P *
              pDerivOp K ⟨k + 1, Nat.succ_pos _⟩ (perpOp (plethMap c (hSym K (m - k - r))) Q) := by
        have href : ∑ i ∈ Finset.range (m + 2), ((m + 1 - i : ℕ) : K) •
            (perpOp (plethMap c (hSym K i)) P * perpOp (plethMap c (hSym K (m + 1 - i))) Q) =
          ∑ j ∈ Finset.range (m + 2), (j : K) •
            (perpOp (plethMap c (hSym K (m + 1 - j))) P * perpOp (plethMap c (hSym K j)) Q) := by
          rw [← Finset.sum_range_reflect (fun j => (j : K) •
            (perpOp (plethMap c (hSym K (m + 1 - j))) P * perpOp (plethMap c (hSym K j)) Q)) (m + 2)]
          apply Finset.sum_congr rfl
          intro i hi
          have hle : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have h1' : m + 2 - 1 - i = m + 1 - i := by omega
          have h2' : m + 1 - (m + 1 - i) = i := by omega
          rw [h1', h2']
        rw [href, Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_smul, add_zero]
        have hs : ∑ j ∈ Finset.range (m + 1), ((j + 1 : ℕ) : K) •
            (perpOp (plethMap c (hSym K (m + 1 - (j + 1)))) P * perpOp (plethMap c (hSym K (j + 1))) Q) =
          ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (j + 1),
            c ⟨k + 1, Nat.succ_pos _⟩ •
              (perpOp (plethMap c (hSym K (m - (k + (j - k))))) P *
                pDerivOp K ⟨k + 1, Nat.succ_pos _⟩ (perpOp (plethMap c (hSym K (j - k))) Q)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Nat.add_sub_add_right, ← mul_smul_comm, perpOp_pleth_hSym_succ, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [Nat.add_sub_of_le hkj, mul_smul_comm]
        rw [hs, sum_double_swap m (fun k r =>
          c ⟨k + 1, Nat.succ_pos _⟩ •
            (perpOp (plethMap c (hSym K (m - (k + r)))) P *
              pDerivOp K ⟨k + 1, Nat.succ_pos _⟩ (perpOp (plethMap c (hSym K r)) Q)))]
        apply Finset.sum_congr rfl
        intro k hk
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Finset.smul_sum]
        rw [← Finset.sum_range_reflect (fun r => c ⟨k + 1, Nat.succ_pos _⟩ •
          (perpOp (plethMap c (hSym K r)) P *
            pDerivOp K ⟨k + 1, Nat.succ_pos _⟩ (perpOp (plethMap c (hSym K (m - k - r))) Q))) (m - k + 1)]
        apply Finset.sum_congr rfl
        intro r hr
        have hrle : r ≤ m - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have h1' : m - k + 1 - 1 - r = m - (k + r) := by omega
        have h2' : m - k - (m - (k + r)) = r := by omega
        rw [h1', h2']
      rw [hA, hB, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [ih (m - k) (by omega), map_sum, ← smul_add, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      exact pDerivOp_mul ⟨k + 1, Nat.succ_pos _⟩ _ _

private lemma perpOp_pleth_hSym_one {K : Type*} [Field K] [CharZero K] (c : ℕ+ → K) (r : ℕ) :
    perpOp (plethMap c (hSym K r)) (1 : SymFunc K) = if r = 0 then 1 else 0 := by
  cases r with
  | zero => simp [hSym, perpOp_one_apply]
  | succ m =>
    have hgt : weightedDeg (1 : SymFunc K) < m + 1 := by
      have : weightedDeg (1 : SymFunc K) = 0 := by
        unfold weightedDeg
        have hsub : (1 : SymFunc K).support ⊆ {0} := by
          intro x hx
          rw [Finset.mem_singleton]
          exact by
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hx
            by_contra hne; exact hx (if_neg (Ne.symm hne))
        have hle : (1 : SymFunc K).support.sup monomDeg ≤ 0 :=
          le_trans (Finset.sup_mono (f := monomDeg) hsub) (by simp [monomDeg_zero])
        exact Nat.le_zero.mp hle
      omega
    simp [perpOp_pleth_hSym_zero_of_gt c hgt]

private lemma perpOp_pleth_hSym_pSym {K : Type*} [Field K] [CharZero K]
    (c : ℕ+ → K) (r : ℕ) (s : ℕ+) :
    perpOp (plethMap c (hSym K r)) (pSym K s) =
      if r = 0 then pSym K s else if r = (s : ℕ) then (c s) • (1 : SymFunc K) else 0 := by
  cases r with
  | zero => simp [hSym, perpOp_one_apply]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hne : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    apply smul_right_injective (SymFunc K) hne
    dsimp only
    rw [perpOp_pleth_hSym_succ]
    have hcomm : ∀ k ∈ Finset.range (m + 1),
        pDerivOp K ⟨k + 1, Nat.succ_pos _⟩ (perpOp (plethMap c (hSym K (m - k))) (pSym K s)) =
        perpOp (plethMap c (hSym K (m - k))) (pDerivOp K ⟨k + 1, Nat.succ_pos _⟩ (pSym K s)) := by
      intro k _
      let u : ℕ+ := ⟨k + 1, Nat.succ_pos _⟩
      change pDerivOp K u (perpOp (plethMap c (hSym K (m - k))) (pSym K s)) =
        perpOp (plethMap c (hSym K (m - k))) (pDerivOp K u (pSym K s))
      rw [← perpOp_pSym, perpOp_comm]
    have hsum : ∑ k ∈ Finset.range (m + 1),
        c ⟨k + 1, Nat.succ_pos _⟩ •
          pDerivOp K ⟨k + 1, Nat.succ_pos _⟩ (perpOp (plethMap c (hSym K (m - k))) (pSym K s)) =
      ∑ k ∈ Finset.range (m + 1),
        if k = m ∧ (⟨k + 1, Nat.succ_pos _⟩ : ℕ+) = s then ((m + 1 : ℕ) : K) • (c s • (1 : SymFunc K)) else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hcomm k hk, pDerivOp_pSym (K := K) ⟨k + 1, Nat.succ_pos _⟩ s]
      split_ifs with h1 h2 h2
      · rcases h2 with ⟨rfl, rfl⟩
        rw [Nat.sub_self, map_smul, perpOp_pleth_hSym_one, if_pos rfl, smul_comm]
        rfl
      · have hkm : k ≠ m := fun h => h2 ⟨h, h1⟩
        have hsub : m - k ≠ 0 := by
          have := Finset.mem_range.mp hk; omega
        rw [map_smul, perpOp_pleth_hSym_one, ite_eq_right_iff.mpr (fun h => absurd h hsub),
            smul_zero, smul_zero]
      · exfalso; exact h1 h2.2
      · simp
    rw [hsum]
    by_cases hms : m + 1 = (s : ℕ)
    · rw [if_pos hms]
      have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
      rw [Finset.sum_eq_single m]
      · have hs' : (⟨m + 1, Nat.succ_pos _⟩ : ℕ+) = s := Subtype.ext hms
        rw [if_pos ⟨rfl, hs'⟩]
      · intro k _ hkm
        rw [if_neg (fun h => hkm h.1)]
      · intro h; exact absurd hmem h
    · rw [if_neg hms, smul_zero]
      apply Finset.sum_eq_zero
      intro k _
      split_ifs with h
      · exfalso
        rcases h with ⟨rfl, hs'⟩
        exact hms (congrArg Subtype.val hs')
      · rfl

private lemma perpOp_pleth_hSym_pleth_hSym {K : Type*} [Field K] [CharZero K]
    (c d : ℕ+ → K) (m r : ℕ) :
    perpOp (plethMap c (hSym K r)) (plethMap d (hSym K m)) =
      if r ≤ m then
        plethScalar (fun s => d s * c s) (hSym K r) • plethMap d (hSym K (m - r))
      else 0 := by
  induction m using Nat.strong_induction_on generalizing r with
  | ind m ih =>
    cases m with
    | zero =>
      simp only [hSym, map_one, perpOp_pleth_hSym_one, Nat.le_zero]
      split_ifs with hr
      · subst hr; simp [hSym]
      · rfl
    | succ m =>
      have hne : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      apply smul_right_injective (SymFunc K) hne
      dsimp only
      rw [← map_smul, plethMap_hSym_ode, map_sum]
      have hterm : ∀ k ∈ Finset.range (m + 1),
          perpOp (plethMap c (hSym K r))
            ((d ⟨k + 1, Nat.succ_pos _⟩ • pSym K ⟨k + 1, Nat.succ_pos _⟩) *
              plethMap d (hSym K (m - k))) =
          (d ⟨k + 1, Nat.succ_pos _⟩ • pSym K ⟨k + 1, Nat.succ_pos _⟩) *
            perpOp (plethMap c (hSym K r)) (plethMap d (hSym K (m - k))) +
          (if k + 1 ≤ r then
            (d ⟨k + 1, Nat.succ_pos _⟩ * c ⟨k + 1, Nat.succ_pos _⟩) •
              perpOp (plethMap c (hSym K (r - (k + 1)))) (plethMap d (hSym K (m - k)))
          else 0) := by
        intro k _
        let u : ℕ+ := ⟨k + 1, Nat.succ_pos _⟩
        change perpOp (plethMap c (hSym K r)) ((d u • pSym K u) * plethMap d (hSym K (m - k))) =
          (d u • pSym K u) * perpOp (plethMap c (hSym K r)) (plethMap d (hSym K (m - k))) +
          (if k + 1 ≤ r then
            (d u * c u) • perpOp (plethMap c (hSym K (r - (k + 1)))) (plethMap d (hSym K (m - k)))
          else 0)
        rw [smul_mul_assoc, map_smul, perpOp_pleth_hSym_mul, Finset.sum_range_succ']
        have h0 : perpOp (plethMap c (hSym K 0)) (pSym K u) = pSym K u := by
          simp [hSym, perpOp_one_apply]
        rw [h0, Nat.sub_zero]
        have htail : ∑ i ∈ Finset.range r,
            perpOp (plethMap c (hSym K (i + 1))) (pSym K u) *
              perpOp (plethMap c (hSym K (r - (i + 1)))) (plethMap d (hSym K (m - k))) =
          if k + 1 ≤ r then
            c u • perpOp (plethMap c (hSym K (r - (k + 1)))) (plethMap d (hSym K (m - k)))
          else 0 := by
          have hstep : ∑ i ∈ Finset.range r,
              perpOp (plethMap c (hSym K (i + 1))) (pSym K u) *
                perpOp (plethMap c (hSym K (r - (i + 1)))) (plethMap d (hSym K (m - k))) =
            ∑ i ∈ Finset.range r,
              (if i + 1 = k + 1 then c u • (1 : SymFunc K) else 0) *
                perpOp (plethMap c (hSym K (r - (i + 1)))) (plethMap d (hSym K (m - k))) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [perpOp_pleth_hSym_pSym c (i + 1) u]
            simp only [Nat.succ_ne_zero, ↓reduceIte]
            rfl
          rw [hstep]
          by_cases hkr : k + 1 ≤ r
          · rw [if_pos hkr]
            rw [Finset.sum_eq_single k]
            · simp
            · intro i _ hik
              have hne' : i + 1 ≠ k + 1 := by omega
              rw [if_neg hne', zero_mul]
            · intro hk; exfalso; exact hk (Finset.mem_range.mpr (by omega))
          · rw [if_neg hkr]
            apply Finset.sum_eq_zero
            intro i hi
            have hilt := Finset.mem_range.mp hi
            have hne' : i + 1 ≠ k + 1 := by omega
            rw [if_neg hne', zero_mul]
        rw [htail, smul_add, add_comm]
        congr 1
        · rw [smul_mul_assoc]
        · split_ifs
          · rw [smul_smul]
          · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      by_cases hrm : r ≤ m + 1
      · rw [if_pos hrm]
        have hS1 : ∑ k ∈ Finset.range (m + 1),
            (d ⟨k + 1, Nat.succ_pos _⟩ • pSym K ⟨k + 1, Nat.succ_pos _⟩) *
              perpOp (plethMap c (hSym K r)) (plethMap d (hSym K (m - k))) =
          plethScalar (fun s => d s * c s) (hSym K r) •
            (((m + 1 - r : ℕ) : K) • plethMap d (hSym K (m + 1 - r))) := by
          cases hmr : m + 1 - r with
          | zero =>
            simp only [Nat.cast_zero, zero_smul, smul_zero]
            apply Finset.sum_eq_zero
            intro k hk
            have hkm : m - k < r := by omega
            rw [ih (m - k) (by omega) r, if_neg (not_le.mpr hkm), mul_zero]
          | succ u =>
            have hle : u + 1 ≤ m + 1 := by omega
            rw [plethMap_hSym_ode, Finset.smul_sum]
            rw [← Finset.sum_subset (Finset.range_mono hle)]
            · apply Finset.sum_congr rfl
              intro k hk
              have hku : k ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              have hrk : r ≤ m - k := by omega
              rw [ih (m - k) (by omega) r, if_pos hrk, mul_smul_comm]
              have hsub : m - k - r = u - k := by omega
              rw [hsub]
            · intro k hk hnu
              have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              have hgt : u < k := by
                simp only [Finset.mem_range, not_lt] at hnu; omega
              have hlt : m - k < r := by omega
              rw [ih (m - k) (by omega) r, if_neg (not_le.mpr hlt), mul_zero]
        have hS2 : ∑ k ∈ Finset.range (m + 1),
            (if k + 1 ≤ r then
              (d ⟨k + 1, Nat.succ_pos _⟩ * c ⟨k + 1, Nat.succ_pos _⟩) •
                perpOp (plethMap c (hSym K (r - (k + 1)))) (plethMap d (hSym K (m - k)))
            else 0) =
          ((r : K) * plethScalar (fun s => d s * c s) (hSym K r)) •
            plethMap d (hSym K (m + 1 - r)) := by
          cases r with
          | zero => simp
          | succ r' =>
            rw [plethScalar_hSym_ode, Finset.sum_smul]
            have hle : r' + 1 ≤ m + 1 := hrm
            rw [← Finset.sum_subset (Finset.range_mono hle)]
            · apply Finset.sum_congr rfl
              intro k hk
              have hkr : k + 1 ≤ r' + 1 := by
                have := Finset.mem_range.mp hk; omega
              have hrk : r' + 1 - (k + 1) ≤ m - k := by omega
              rw [if_pos hkr, ih (m - k) (by omega) (r' + 1 - (k + 1)), if_pos hrk, smul_smul]
              have h1' : r' + 1 - (k + 1) = r' - k := by omega
              have h2' : m - k - (r' - k) = m + 1 - (r' + 1) := by omega
              rw [h1', h2']
            · intro k hk hnr
              simp only [Finset.mem_range, not_lt] at hnr
              rw [if_neg (by omega)]
        rw [hS1, hS2, smul_smul, smul_smul, ← add_smul]
        congr 1
        have : ((m + 1 - r : ℕ) : K) + (r : K) = ((m + 1 : ℕ) : K) := by
          exact_mod_cast Nat.sub_add_cancel hrm
        calc plethScalar (fun s => d s * c s) (hSym K r) * ((m + 1 - r : ℕ) : K) +
              (r : K) * plethScalar (fun s => d s * c s) (hSym K r)
            = (((m + 1 - r : ℕ) : K) + (r : K)) * plethScalar (fun s => d s * c s) (hSym K r) := by ring
          _ = ((m + 1 : ℕ) : K) * plethScalar (fun s => d s * c s) (hSym K r) := by rw [this]
      · rw [if_neg hrm, smul_zero]
        have hS1 : ∑ k ∈ Finset.range (m + 1),
            (d ⟨k + 1, Nat.succ_pos _⟩ • pSym K ⟨k + 1, Nat.succ_pos _⟩) *
              perpOp (plethMap c (hSym K r)) (plethMap d (hSym K (m - k))) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          rw [ih (m - k) (by omega) r, if_neg (by omega), mul_zero]
        have hS2 : ∑ k ∈ Finset.range (m + 1),
            (if k + 1 ≤ r then
              (d ⟨k + 1, Nat.succ_pos _⟩ * c ⟨k + 1, Nat.succ_pos _⟩) •
                perpOp (plethMap c (hSym K (r - (k + 1)))) (plethMap d (hSym K (m - k)))
            else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          split_ifs with hkr
          · rw [ih (m - k) (by omega) (r - (k + 1)), if_neg (by omega), smul_zero]
          · rfl
        rw [hS1, hS2, add_zero]

private lemma perpOp_pleth_hSym_pleth_eSym {K : Type*} [Field K] [CharZero K]
    (c d : ℕ+ → K) (m r : ℕ) :
    perpOp (plethMap c (hSym K r)) (plethMap d (eSym K m)) =
      if r ≤ m then
        plethScalar (fun s => d s * c s) (eSym K r) • plethMap d (eSym K (m - r))
      else 0 := by
  -- Use omega_hSym: plethMap d (eSym m) = plethMap (d * (-1)^(s-1)) (hSym m)
  have heq : ∀ n, plethMap d (eSym K n) =
      plethMap (fun s : ℕ+ => d s * (-1 : K) ^ ((s : ℕ) - 1)) (hSym K n) := by
    intro n
    rw [← omega_hSym]
    have hcomp : (plethMap d).comp (omega K) =
        plethMap (fun s : ℕ+ => d s * (-1 : K) ^ ((s : ℕ) - 1)) := by
      apply MvPolynomial.algHom_ext
      intro s
      simp only [AlgHom.comp_apply, omega, plethMap, MvPolynomial.aeval_X, map_smul, smul_smul,
        mul_comm]
    exact AlgHom.congr_fun hcomp (hSym K n)
  have hsc : ∀ n, plethScalar (fun s : ℕ+ => d s * (-1 : K) ^ ((s : ℕ) - 1) * c s) (hSym K n) =
      plethScalar (fun s : ℕ+ => d s * c s) (eSym K n) := by
    intro n
    rw [← omega_hSym]
    have hcomp : (plethScalar (fun s : ℕ+ => d s * c s)).comp (omega K) =
        plethScalar (fun s : ℕ+ => d s * (-1 : K) ^ ((s : ℕ) - 1) * c s) := by
      apply MvPolynomial.algHom_ext
      intro s
      simp only [AlgHom.comp_apply, omega, plethMap, plethScalar, MvPolynomial.aeval_X,
        map_smul, smul_eq_mul]
      ring
    exact (AlgHom.congr_fun hcomp (hSym K n)).symm
  rw [heq m, perpOp_pleth_hSym_pleth_hSym]
  split_ifs with hrm
  · rw [hsc r, heq (m - r)]
  · rfl

private lemma perpOp_pleth1m_hSymZ_mul {K : Type*} [Field K] [CharZero K]
    (q : K) (r : ℕ) (m : ℤ) (P : SymFunc K) :
    perpOp (pleth1m q (hSym K r)) (hSymZ K m * P) =
      ∑ i ∈ Finset.range (r + 1),
        (if i = 0 then (1 : K) else 1 - q) •
          (hSymZ K (m - (i : ℤ)) * perpOp (pleth1m q (hSym K (r - i))) P) := by
  rw [pleth1m, perpOp_pleth_hSym_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hm : 0 ≤ m
  · have h1 : hSymZ K m = plethMap (fun _ => (1 : K)) (hSym K m.toNat) := by
      rw [hSymZ, if_pos hm, plethMap_one]
    rw [h1, perpOp_pleth_hSym_pleth_hSym]
    simp only [one_mul, plethScalar_one_sub_hSym, plethMap_one]
    by_cases him : i ≤ m.toNat
    · rw [if_pos him]
      have hmi : 0 ≤ m - (i : ℤ) := by omega
      have htoNat : (m - (i : ℤ)).toNat = m.toNat - i := by omega
      rw [hSymZ, if_pos hmi, htoNat, smul_mul_assoc]
    · rw [if_neg him, zero_mul]
      have hneg : ¬ (0 ≤ m - (i : ℤ)) := by omega
      rw [hSymZ, if_neg hneg, zero_mul, smul_zero]
  · have hneg : ¬ (0 ≤ m - (i : ℤ)) := by omega
    rw [hSymZ, if_neg hm, hSymZ, if_neg hneg]; simp

private lemma perpOp_pleth1m_eSymZ_mul {K : Type*} [Field K] [CharZero K]
    (q : K) (r : ℕ) (m : ℤ) (P : SymFunc K) :
    perpOp (pleth1m q (hSym K r)) (eSymZ K m * P) =
      ∑ i ∈ Finset.range (r + 1),
        (if i = 0 then (1 : K) else (-q) ^ (i - 1) * (1 - q)) •
          (eSymZ K (m - (i : ℤ)) * perpOp (pleth1m q (hSym K (r - i))) P) := by
  rw [pleth1m, perpOp_pleth_hSym_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hm : 0 ≤ m
  · have h1 : eSymZ K m = plethMap (fun _ => (1 : K)) (eSym K m.toNat) := by
      rw [eSymZ, if_pos hm, plethMap_one]
    rw [h1, perpOp_pleth_hSym_pleth_eSym]
    simp only [one_mul, plethScalar_one_sub_eSym, plethMap_one]
    by_cases him : i ≤ m.toNat
    · rw [if_pos him]
      have hmi : 0 ≤ m - (i : ℤ) := by omega
      have htoNat : (m - (i : ℤ)).toNat = m.toNat - i := by omega
      rw [eSymZ, if_pos hmi, htoNat, smul_mul_assoc]
    · rw [if_neg him, zero_mul]
      have hneg : ¬ (0 ≤ m - (i : ℤ)) := by omega
      rw [eSymZ, if_neg hneg, zero_mul, smul_zero]
  · have hneg : ¬ (0 ≤ m - (i : ℤ)) := by omega
    rw [eSymZ, if_neg hm, eSymZ, if_neg hneg]; simp

private lemma weightedDeg_hSymZ_mul_le {K : Type*} [Field K] (m : ℤ) (P : SymFunc K) :
    weightedDeg (hSymZ K m * P) ≤ m.toNat + weightedDeg P := by
  unfold weightedDeg
  apply Finset.sup_le
  intro x hx
  by_cases hm : 0 ≤ m
  · rw [hSymZ, if_pos hm] at hx
    have hsub := MvPolynomial.support_mul (hSym K m.toNat) P hx
    rcases Finset.mem_add.mp hsub with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    rw [monomDeg_add, homDeg_hSym m.toNat m₁ hm₁]
    exact Nat.add_le_add_left (Finset.le_sup (f := monomDeg) hm₂) _
  · rw [hSymZ, if_neg hm, zero_mul] at hx; simp at hx

private lemma weightedDeg_Cop_le {K : Type*} [Field K] (q : K) (m : ℤ) (P : SymFunc K) :
    ∃ N : ℕ, weightedDeg (Cop q m P) ≤ N := ⟨weightedDeg (Cop q m P), le_rfl⟩

-- ============================================================================
-- Proof of Claim 1 (Proposition 3.2) and Claim 2 (Corollary 3.4)
-- ============================================================================

private lemma sum_double_reindex_box {R : Type*} [AddCommMonoid R]
    (f : ℕ → ℕ → R) (Rmax Imax M : ℕ) (hM : Rmax + Imax ≤ M)
    (hR : ∀ r' i, Rmax < r' → f r' i = 0)
    (hI : ∀ r' i, Imax < i → f r' i = 0) :
    ∑ r ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (r + 1), f (r - i) i =
      ∑ i ∈ Finset.range (Imax + 1), ∑ r' ∈ Finset.range (Rmax + 1), f r' i := by
  rw [sum_double_swap M (fun i r' => f r' i)]
  have hIM : Imax + 1 ≤ M + 1 := by omega
  rw [← Finset.sum_subset (Finset.range_mono hIM)]
  · apply Finset.sum_congr rfl
    intro i hi
    have hiI : i ≤ Imax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hRMi : Rmax + 1 ≤ M - i + 1 := by omega
    rw [← Finset.sum_subset (Finset.range_mono hRMi)]
    intro r' _ hr'
    simp only [Finset.mem_range, not_lt] at hr'
    exact hR r' i (by omega)
  · intro i _ hi
    simp only [Finset.mem_range, not_lt] at hi
    apply Finset.sum_eq_zero
    intro r' _
    exact hI r' i (by omega)

private lemma perpOp_pleth1m_comm_zero {K : Type*} [Field K] (q : K)
    {r s : ℕ} {P : SymFunc K} (hr : weightedDeg P < r) :
    perpOp (pleth1m q (hSym K r)) (perpOp (pleth1m q (hSym K s)) P) = 0 := by
  rw [perpOp_comm, pleth1m, perpOp_pleth_hSym_zero_of_gt _ hr, map_zero]

private lemma Cop_Cop_pull_term {K : Type*} [Field K] [CharZero K]
    (q : K) (a b : ℤ) (P : SymFunc K) (R r : ℕ) :
    (q⁻¹ ^ r) • (hSymZ K (a + (r : ℤ)) *
      perpOp (pleth1m q (hSym K r))
        (((-q⁻¹) ^ (b - 1)) • ∑ s ∈ Finset.range (R + 1),
          (q⁻¹ ^ s) • (hSymZ K (b + (s : ℤ)) * perpOp (pleth1m q (hSym K s)) P))) =
    ((-q⁻¹) ^ (b - 1)) • ∑ i ∈ Finset.range (r + 1), ∑ s ∈ Finset.range (R + 1),
      (q⁻¹ ^ ((r - i) + s + i)) •
        (((if i = 0 then (1 : K) else 1 - q) •
          (hSymZ K (a + ((r - i : ℕ) : ℤ) + (i : ℤ)) * hSymZ K (b + (s : ℤ) - (i : ℤ)))) *
          perpOp (pleth1m q (hSym K (r - i))) (perpOp (pleth1m q (hSym K s)) P)) := by
  rw [map_smul, mul_smul_comm, smul_comm (q⁻¹ ^ r)]
  congr 1
  rw [map_sum, Finset.mul_sum, Finset.smul_sum]
  have hinner : ∑ s ∈ Finset.range (R + 1),
      (q⁻¹ ^ r) • (hSymZ K (a + (r : ℤ)) *
        perpOp (pleth1m q (hSym K r))
          ((q⁻¹ ^ s) • (hSymZ K (b + (s : ℤ)) * perpOp (pleth1m q (hSym K s)) P))) =
    ∑ s ∈ Finset.range (R + 1), ∑ i ∈ Finset.range (r + 1),
      (q⁻¹ ^ ((r - i) + s + i)) •
        (((if i = 0 then (1 : K) else 1 - q) •
          (hSymZ K (a + ((r - i : ℕ) : ℤ) + (i : ℤ)) * hSymZ K (b + (s : ℤ) - (i : ℤ)))) *
          perpOp (pleth1m q (hSym K (r - i))) (perpOp (pleth1m q (hSym K s)) P)) := by
    apply Finset.sum_congr rfl
    intro s _
    rw [map_smul, perpOp_pleth1m_hSymZ_mul, mul_smul_comm, smul_smul, ← pow_add,
        Finset.mul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have he1 : r - i + s + i = r + s := by omega
    have he2 : a + ((r - i : ℕ) : ℤ) + (i : ℤ) = a + (r : ℤ) := by omega
    rw [he1, he2, mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [hinner, Finset.sum_comm]

private lemma Cop_Cop_expand {K : Type*} [Field K] [CharZero K]
    (q : K) (hq : q ≠ 0) (a b : ℤ) (P : SymFunc K) (I M : ℕ)
    (hMb : weightedDeg (Cop q b P) ≤ M) (hbI : b.toNat + weightedDeg P + 1 ≤ I)
    (hRIM : weightedDeg P + I ≤ M) :
    Cop q a (Cop q b P) =
      ((-q⁻¹) ^ (a + b - 2)) •
        ∑ i ∈ Finset.range (I + 1), ∑ r ∈ Finset.range (weightedDeg P + 1),
          ∑ s ∈ Finset.range (weightedDeg P + 1),
            (q⁻¹ ^ (r + s + i)) •
              (((if i = 0 then (1 : K) else 1 - q) •
                (hSymZ K (a + (r : ℤ) + (i : ℤ)) * hSymZ K (b + (s : ℤ) - (i : ℤ)))) *
                perpOp (pleth1m q (hSym K r)) (perpOp (pleth1m q (hSym K s)) P)) := by
  let R := weightedDeg P
  let T : ℕ → ℕ → SymFunc K := fun r' i =>
    ∑ s ∈ Finset.range (R + 1),
      (q⁻¹ ^ (r' + s + i)) •
        (((if i = 0 then (1 : K) else 1 - q) •
          (hSymZ K (a + (r' : ℤ) + (i : ℤ)) * hSymZ K (b + (s : ℤ) - (i : ℤ)))) *
          perpOp (pleth1m q (hSym K r')) (perpOp (pleth1m q (hSym K s)) P))
  rw [Cop_eq_sum q a _ M hMb, Cop_eq_sum q b P R le_rfl]
  have hpow : (-q⁻¹) ^ (a - 1) * (-q⁻¹) ^ (b - 1) = (-q⁻¹) ^ (a + b - 2) := by
    rw [← zpow_add₀ (neg_ne_zero.mpr (inv_ne_zero hq))]
    congr 1; ring
  rw [← hpow, mul_smul]
  apply congrArg (((-q⁻¹) ^ (a - 1)) • ·)
  have hsum : ∑ r ∈ Finset.range (M + 1),
      (q⁻¹ ^ r) • (hSymZ K (a + (r : ℤ)) *
        perpOp (pleth1m q (hSym K r))
          (((-q⁻¹) ^ (b - 1)) • ∑ s ∈ Finset.range (R + 1),
            (q⁻¹ ^ s) • (hSymZ K (b + (s : ℤ)) * perpOp (pleth1m q (hSym K s)) P))) =
    ((-q⁻¹) ^ (b - 1)) • ∑ r ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (r + 1), T (r - i) i := by
    calc ∑ r ∈ Finset.range (M + 1),
        (q⁻¹ ^ r) • (hSymZ K (a + (r : ℤ)) *
          perpOp (pleth1m q (hSym K r))
            (((-q⁻¹) ^ (b - 1)) • ∑ s ∈ Finset.range (R + 1),
              (q⁻¹ ^ s) • (hSymZ K (b + (s : ℤ)) * perpOp (pleth1m q (hSym K s)) P)))
        = ∑ r ∈ Finset.range (M + 1), ((-q⁻¹) ^ (b - 1)) • ∑ i ∈ Finset.range (r + 1), T (r - i) i :=
          Finset.sum_congr rfl fun r _ => Cop_Cop_pull_term q a b P R r
      _ = ((-q⁻¹) ^ (b - 1)) • ∑ r ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (r + 1), T (r - i) i := by
          rw [← Finset.smul_sum]
  rw [hsum]
  apply congrArg (((-q⁻¹) ^ (b - 1)) • ·)
  exact sum_double_reindex_box T R I M hRIM
    (fun r' i hr' => Finset.sum_eq_zero fun s _ => by
      rw [perpOp_pleth1m_comm_zero q hr', mul_zero, smul_zero])
    (fun r' i hi => Finset.sum_eq_zero fun s hs => by
      have hsR : s ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hneg : ¬ (0 ≤ b + (s : ℤ) - (i : ℤ)) := by omega
      have hz : hSymZ K (b + (s : ℤ) - (i : ℤ)) = 0 := by
        rw [hSymZ, ite_eq_right_iff]; intro h; exact absurd h hneg
      rw [hz, mul_zero, smul_zero, zero_mul, smul_zero])

private lemma Cop_Cop_schur {K : Type*} [Field K] [CharZero K]
    (q : K) (hq : q ≠ 0) (a b : ℤ) (P : SymFunc K) (I M : ℕ)
    (hMb : weightedDeg (Cop q b P) ≤ M) (hbI : b.toNat + weightedDeg P + 1 ≤ I)
    (hRIM : weightedDeg P + I ≤ M) :
    Cop q a (Cop q b P) =
      ((-q⁻¹) ^ (a + b - 2)) •
        ∑ i ∈ Finset.range (I + 1), ∑ r ∈ Finset.range (weightedDeg P + 1),
          ∑ s ∈ Finset.range (weightedDeg P + 1),
            (q⁻¹ ^ (r + s + i)) •
              ((hSymZ K (a + (r : ℤ) + (i : ℤ)) * hSymZ K (b + (s : ℤ) - (i : ℤ)) -
                hSymZ K (a + (r : ℤ) + (i : ℤ) + 1) * hSymZ K (b + (s : ℤ) - (i : ℤ) - 1)) *
                perpOp (pleth1m q (hSym K r)) (perpOp (pleth1m q (hSym K s)) P)) := by
  set R := weightedDeg P
  rw [Cop_Cop_expand q hq a b P I M hMb hbI hRIM]
  congr 1
  let A : ℕ → SymFunc K := fun i =>
    ∑ r ∈ Finset.range (R + 1), ∑ s ∈ Finset.range (R + 1),
      (q⁻¹ ^ (r + s + i)) •
        ((hSymZ K (a + (r : ℤ) + (i : ℤ)) * hSymZ K (b + (s : ℤ) - (i : ℤ))) *
          perpOp (pleth1m q (hSym K r)) (perpOp (pleth1m q (hSym K s)) P))
  have hsplit : ∑ i ∈ Finset.range (I + 1), ∑ r ∈ Finset.range (R + 1), ∑ s ∈ Finset.range (R + 1),
      (q⁻¹ ^ (r + s + i)) •
        (((if i = 0 then (1 : K) else 1 - q) •
          (hSymZ K (a + (r : ℤ) + (i : ℤ)) * hSymZ K (b + (s : ℤ) - (i : ℤ)))) *
          perpOp (pleth1m q (hSym K r)) (perpOp (pleth1m q (hSym K s)) P)) =
    (∑ i ∈ Finset.range (I + 1), A i) -
    (∑ i ∈ Finset.range (I + 1), if i = 0 then 0 else q • A i) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = 0
    · simp [hi, A]
    · simp only [hi, ↓reduceIte, A, Finset.smul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro s _
      rw [sub_smul, one_smul, sub_mul, smul_sub, smul_mul_assoc, smul_comm q]
  have hshift : (∑ i ∈ Finset.range (I + 1), if i = 0 then 0 else q • A i) =
      ∑ i ∈ Finset.range (I + 1),
        ∑ r ∈ Finset.range (R + 1), ∑ s ∈ Finset.range (R + 1),
          (q⁻¹ ^ (r + s + i)) •
            ((hSymZ K (a + (r : ℤ) + (i : ℤ) + 1) * hSymZ K (b + (s : ℤ) - (i : ℤ) - 1)) *
              perpOp (pleth1m q (hSym K r)) (perpOp (pleth1m q (hSym K s)) P)) := by
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero, Nat.succ_ne_zero]
    have hlast : ∑ r ∈ Finset.range (R + 1), ∑ s ∈ Finset.range (R + 1),
        (q⁻¹ ^ (r + s + I)) •
          ((hSymZ K (a + (r : ℤ) + (I : ℤ) + 1) * hSymZ K (b + (s : ℤ) - (I : ℤ) - 1)) *
            perpOp (pleth1m q (hSym K r)) (perpOp (pleth1m q (hSym K s)) P)) = 0 := by
      apply Finset.sum_eq_zero; intro r _
      apply Finset.sum_eq_zero; intro s hs
      have hsR : s ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hneg : ¬ (0 ≤ b + (s : ℤ) - (I : ℤ) - 1) := by omega
      have hz : hSymZ K (b + (s : ℤ) - (I : ℤ) - 1) = 0 := by
        rw [hSymZ, ite_eq_right_iff]; intro h; exact absurd h hneg
      rw [hz, mul_zero, zero_mul, smul_zero]
    rw [Finset.sum_range_succ, hlast, add_zero]
    apply Finset.sum_congr rfl; intro i _
    simp only [A, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro s _
    rw [smul_smul]
    have hqpow : q * q⁻¹ ^ (r + s + (i + 1)) = q⁻¹ ^ (r + s + i) := by
      rw [← add_assoc, pow_succ, ← mul_assoc, mul_comm q, mul_assoc, mul_inv_cancel₀ hq, mul_one]
    have h1' : a + (r : ℤ) + ((i + 1 : ℕ) : ℤ) = a + (r : ℤ) + (i : ℤ) + 1 := by push_cast; ring
    have h2' : b + (s : ℤ) - ((i + 1 : ℕ) : ℤ) = b + (s : ℤ) - (i : ℤ) - 1 := by push_cast; ring
    rw [hqpow, h1', h2']
  rw [hsplit, hshift, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  simp only [A, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro s _
  rw [← smul_sub, ← sub_mul]

private lemma Cop_Cop_diff {K : Type*} [Field K] [CharZero K]
    (q : K) (hq : q ≠ 0) (m n : ℤ) (P : SymFunc K) :
    q • Cop q m (Cop q n P) - Cop q (m + 1) (Cop q (n - 1) P) =
      ((-q⁻¹) ^ (m + n - 2)) •
        ∑ r ∈ Finset.range (weightedDeg P + 1), ∑ s ∈ Finset.range (weightedDeg P + 1),
          (q⁻¹ ^ (r + s) * q) •
            ((hSymZ K (m + (r : ℤ)) * hSymZ K (n + (s : ℤ)) -
              hSymZ K (m + (r : ℤ) + 1) * hSymZ K (n + (s : ℤ) - 1)) *
              perpOp (pleth1m q (hSym K r)) (perpOp (pleth1m q (hSym K s)) P)) := by
  set R := weightedDeg P
  let I := max n.toNat (n - 1).toNat + R + 2
  let M := max (max (weightedDeg (Cop q n P)) (weightedDeg (Cop q (n - 1) P))) (R + I + 2)
  have hMCn : weightedDeg (Cop q n P) ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMCn1 : weightedDeg (Cop q (n - 1) P) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hRIM : R + I ≤ M := by omega
  have hmn : n.toNat + R + 1 ≤ I := by omega
  have hmn1 : (n - 1).toNat + R + 1 ≤ I := by omega
  rw [Cop_Cop_schur q hq m n P I M hMCn hmn hRIM,
      Cop_Cop_schur q hq (m + 1) (n - 1) P I M hMCn1 hmn1 hRIM]
  have hexp_eq : (m + 1) + (n - 1) - 2 = m + n - 2 := by ring
  rw [hexp_eq, smul_comm q, ← smul_sub]
  congr 1
  rw [Finset.smul_sum, Finset.sum_range_succ']
  have hS_last : ∑ r ∈ Finset.range (R + 1), ∑ s ∈ Finset.range (R + 1),
      (q⁻¹ ^ (r + s + I)) •
        ((hSymZ K ((m + 1) + (r : ℤ) + (I : ℤ)) * hSymZ K ((n - 1) + (s : ℤ) - (I : ℤ)) -
          hSymZ K ((m + 1) + (r : ℤ) + (I : ℤ) + 1) * hSymZ K ((n - 1) + (s : ℤ) - (I : ℤ) - 1)) *
          perpOp (pleth1m q (hSym K r)) (perpOp (pleth1m q (hSym K s)) P)) = 0 := by
    apply Finset.sum_eq_zero; intro r _
    apply Finset.sum_eq_zero; intro s hs
    have hsR : s ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have h1' : ¬ (0 ≤ (n - 1) + (s : ℤ) - (I : ℤ)) := by omega
    have h2' : ¬ (0 ≤ (n - 1) + (s : ℤ) - (I : ℤ) - 1) := by omega
    simp only [hSymZ, if_neg h1', if_neg h2', mul_zero, sub_self, zero_mul, smul_zero]
  rw [Finset.sum_range_succ _ I, hS_last, add_zero]
  have hcancel : (∑ i ∈ Finset.range I, q • ∑ r ∈ Finset.range (R + 1), ∑ s ∈ Finset.range (R + 1),
      (q⁻¹ ^ (r + s + (i + 1))) •
        ((hSymZ K (m + (r : ℤ) + ((i + 1 : ℕ) : ℤ)) * hSymZ K (n + (s : ℤ) - ((i + 1 : ℕ) : ℤ)) -
          hSymZ K (m + (r : ℤ) + ((i + 1 : ℕ) : ℤ) + 1) * hSymZ K (n + (s : ℤ) - ((i + 1 : ℕ) : ℤ) - 1)) *
          perpOp (pleth1m q (hSym K r)) (perpOp (pleth1m q (hSym K s)) P))) =
    ∑ i ∈ Finset.range I, ∑ r ∈ Finset.range (R + 1), ∑ s ∈ Finset.range (R + 1),
      (q⁻¹ ^ (r + s + i)) •
        ((hSymZ K ((m + 1) + (r : ℤ) + (i : ℤ)) * hSymZ K ((n - 1) + (s : ℤ) - (i : ℤ)) -
          hSymZ K ((m + 1) + (r : ℤ) + (i : ℤ) + 1) * hSymZ K ((n - 1) + (s : ℤ) - (i : ℤ) - 1)) *
          perpOp (pleth1m q (hSym K r)) (perpOp (pleth1m q (hSym K s)) P)) := by
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl; intro s _
    rw [smul_smul]
    have hqpow : q * q⁻¹ ^ (r + s + (i + 1)) = q⁻¹ ^ (r + s + i) := by
      rw [← add_assoc, pow_succ, ← mul_assoc, mul_comm q, mul_assoc, mul_inv_cancel₀ hq, mul_one]
    have h1' : m + (r : ℤ) + ((i + 1 : ℕ) : ℤ) = (m + 1) + (r : ℤ) + (i : ℤ) := by push_cast; ring
    have h2' : n + (s : ℤ) - ((i + 1 : ℕ) : ℤ) = (n - 1) + (s : ℤ) - (i : ℤ) := by push_cast; ring
    rw [hqpow, h1', h2']
  rw [hcancel, add_sub_cancel_left]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro r _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro s _
  simp only [smul_smul, Nat.cast_zero, add_zero, sub_zero, mul_comm q]

private lemma Cop_comm_rel {K : Type*} [Field K] [CharZero K]
    (q : K) (hq : q ≠ 0) (m n : ℤ) (P : SymFunc K) :
    q • Cop q m (Cop q n P) - Cop q (m + 1) (Cop q (n - 1) P) =
    Cop q n (Cop q m P) - q • Cop q (n - 1) (Cop q (m + 1) P) := by
  have h1 := Cop_Cop_diff q hq m n P
  have h2 := Cop_Cop_diff q hq (n - 1) (m + 1) P
  have hneg : Cop q n (Cop q m P) - q • Cop q (n - 1) (Cop q (m + 1) P) =
      -(q • Cop q (n - 1) (Cop q (m + 1) P) - Cop q ((n - 1) + 1) (Cop q ((m + 1) - 1) P)) := by
    have ha : (n - 1) + 1 = n := by ring
    have hb : (m + 1) - 1 = m := by ring
    rw [ha, hb, neg_sub]
  rw [h1, hneg, h2]
  have hexp : (n - 1) + (m + 1) - 2 = m + n - 2 := by ring
  rw [hexp, ← smul_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [add_comm s r, ← smul_neg, ← neg_mul, neg_sub]
  have ha : (n - 1) + (r : ℤ) + 1 = n + (r : ℤ) := by ring
  have hb : (m + 1) + (s : ℤ) - 1 = m + (s : ℤ) := by ring
  have hc : (n - 1) + (r : ℤ) = n + (r : ℤ) - 1 := by ring
  have hd : (m + 1) + (s : ℤ) = m + (s : ℤ) + 1 := by ring
  rw [ha, hb, hc, hd, mul_comm (hSymZ K (n + (r : ℤ))), mul_comm (hSymZ K (n + (r : ℤ) - 1)),
      perpOp_comm]

private lemma Cop_succ_comm {K : Type*} [Field K] [CharZero K]
    (q : K) (hq : q ≠ 0) (m : ℤ) (P : SymFunc K) :
    Cop q m (Cop q (m + 1) P) = q⁻¹ • Cop q (m + 1) (Cop q m P) := by
  have h := Cop_comm_rel q hq m (m + 1) P
  have ha : (m + 1) - 1 = m := by ring
  rw [ha] at h
  have h2 : (2 : K) • (q • Cop q m (Cop q (m + 1) P)) = (2 : K) • Cop q (m + 1) (Cop q m P) := by
    have hsub : q • Cop q m (Cop q (m + 1) P) + q • Cop q m (Cop q (m + 1) P) =
        Cop q (m + 1) (Cop q m P) + Cop q (m + 1) (Cop q m P) := by
      have := congrArg (fun x => x + Cop q (m + 1) (Cop q m P) + q • Cop q m (Cop q (m + 1) P)) h
      abel_nf at this ⊢
      exact this
    rw [two_smul, two_smul]
    exact hsub
  have hqeq : q • Cop q m (Cop q (m + 1) P) = Cop q (m + 1) (Cop q m P) :=
    smul_right_injective (SymFunc K) (by norm_num : (2 : K) ≠ 0) h2
  rw [← hqeq, smul_smul, inv_mul_cancel₀ hq, one_smul]

theorem prove_claim_1 : claim_1 :=
  ⟨fun m n P => Cop_comm_rel qVal qVal_ne_zero m n P,
   fun m P => Cop_succ_comm qVal qVal_ne_zero m P⟩

-- Relation between Bop and Cop via omega and q ↦ q⁻¹ (eq. 3.7)

private lemma omega_pDerivOp_omega {K : Type*} [Field K] (r : ℕ+) (P : SymFunc K) :
    omega K (pDerivOp K r (omega K P)) = ((-1 : K) ^ ((r : ℕ) - 1)) • pDerivOp K r P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [omega, plethMap, pDerivOp]
  | add P Q ihP ihQ =>
    simp only [map_add, ihP, ihQ, smul_add]
  | mul_X P s ihP =>
    have hX : omega K (MvPolynomial.X s) = ((-1 : K) ^ ((s : ℕ) - 1)) • MvPolynomial.X s := by
      simp [omega, plethMap]
    rw [map_mul, hX, mul_smul_comm, map_smul, pDerivOp_mul, map_smul, map_add, map_mul, map_mul,
        omega_invol, ihP]
    have hpX : pDerivOp K r (MvPolynomial.X s) =
        if r = s then (r : K) • (1 : SymFunc K) else 0 := pDerivOp_pSym r s
    rw [hpX, pDerivOp_mul, hpX, smul_add]
    have hfirst : ((-1 : K) ^ ((s : ℕ) - 1)) •
        ((((-1 : K) ^ ((r : ℕ) - 1)) • pDerivOp K r P) * omega K (MvPolynomial.X s)) =
      ((-1 : K) ^ ((r : ℕ) - 1)) • (pDerivOp K r P * MvPolynomial.X s) := by
      rw [hX, mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul]
      have hs : (-1 : K) ^ ((s : ℕ) - 1) * (-1 : K) ^ ((s : ℕ) - 1) * (-1 : K) ^ ((r : ℕ) - 1) =
          (-1 : K) ^ ((r : ℕ) - 1) := by
        rw [← mul_pow]; norm_num
      rw [hs]
    rw [hfirst]
    split_ifs with hrs
    · subst hrs
      simp only [map_smul, map_one, mul_smul_comm, smul_smul, smul_add]
    · simp

private lemma omega_monomPerp_omega {K : Type*} [Field K] (m : ℕ+ →₀ ℕ) (P : SymFunc K) :
    omega K (monomPerp m (omega K P)) = perpOp (omega K (MvPolynomial.monomial m 1)) P := by
  suffices h : ∀ (m : ℕ+ →₀ ℕ) (P : SymFunc K),
      omega K (monomPerp m (omega K P)) =
        (m.prod (fun r e => ((-1 : K) ^ ((r : ℕ) - 1)) ^ e)) • monomPerp m P by
    rw [h m P, omega, plethMap_monomial, one_mul, perpOp_monomial, LinearMap.smul_apply]
  intro m
  induction m using Finsupp.induction with
  | zero =>
    intro P
    simp [monomPerp_zero, omega_invol]
  | single_add r e m hrm he ih =>
    intro P
    have hprod : (Finsupp.single r e + m).prod (fun s k => ((-1 : K) ^ ((s : ℕ) - 1)) ^ k) =
        (((-1 : K) ^ ((r : ℕ) - 1)) ^ e) * m.prod (fun s k => ((-1 : K) ^ ((s : ℕ) - 1)) ^ k) := by
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      congr 1
      exact Finsupp.prod_single_index (pow_zero _)
    rw [monomPerp_add, LinearMap.comp_apply, LinearMap.comp_apply, hprod, mul_smul, monomPerp_single_pow]
    have hpow : ∀ k : ℕ, ∀ Q : SymFunc K,
        omega K (((pDerivOp K r) ^ k) (omega K Q)) =
          (((-1 : K) ^ ((r : ℕ) - 1)) ^ k) • (((pDerivOp K r) ^ k) Q) := by
      intro k
      induction k with
      | zero => intro Q; simp [omega_invol]
      | succ k ihk =>
        intro Q
        rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
            ← omega_invol (((pDerivOp K r) ^ k) (omega K Q)),
            omega_pDerivOp_omega, ihk Q, map_smul, smul_smul, pow_succ']
    have hQ := hpow e (omega K (monomPerp m (omega K P)))
    rw [omega_invol] at hQ
    rw [hQ, ih P, map_smul, smul_comm]

private lemma omega_perpOp_omega {K : Type*} [Field K] (f P : SymFunc K) :
    omega K (perpOp f (omega K P)) = perpOp (omega K f) P := by
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [perpOp_monomial, LinearMap.smul_apply, map_smul]
    have h1 : MvPolynomial.monomial m c = c • MvPolynomial.monomial m 1 := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [h1, map_smul, perpOp_smul, LinearMap.smul_apply, omega_monomPerp_omega]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [perpOp_add, LinearMap.add_apply, map_add, map_add, perpOp_add, LinearMap.add_apply, ih₁, ih₂]

private lemma omega_pleth1m_inv_hSym {K : Type*} [Field K] [CharZero K]
    (q : K) (hq : q ≠ 0) (r : ℕ) :
    omega K (pleth1m q⁻¹ (hSym K r)) = ((-q⁻¹) ^ r) • pleth1m q (hSym K r) := by
  have hcomp : (omega K).comp (pleth1m q⁻¹) =
      plethMap (fun s : ℕ+ => (-q⁻¹) ^ (s : ℕ) * (1 - q ^ (s : ℕ))) := by
    apply MvPolynomial.algHom_ext
    intro s
    simp only [AlgHom.comp_apply, omega, pleth1m, plethMap, MvPolynomial.aeval_X, map_smul, smul_smul]
    congr 1
    have hpos : 1 ≤ (s : ℕ) := s.2
    have hsign : (-1 : K) ^ ((s : ℕ) - 1) * (-1 : K) = (-1 : K) ^ (s : ℕ) := by
      rw [← pow_succ]; congr 1; omega
    calc (1 - q⁻¹ ^ (s : ℕ)) * (-1 : K) ^ ((s : ℕ) - 1)
        = (-1 : K) ^ ((s : ℕ) - 1) * (-1 : K) * q⁻¹ ^ (s : ℕ) * (1 - q ^ (s : ℕ)) := by
          rw [inv_pow]
          have hqne : q ^ (s : ℕ) ≠ 0 := pow_ne_zero _ hq
          field_simp [hqne]
          ring
      _ = (-1 : K) ^ (s : ℕ) * q⁻¹ ^ (s : ℕ) * (1 - q ^ (s : ℕ)) := by rw [hsign]
      _ = (-q⁻¹) ^ (s : ℕ) * (1 - q ^ (s : ℕ)) := by rw [neg_pow q⁻¹ (s : ℕ)]
  have h := AlgHom.congr_fun hcomp (hSym K r)
  rw [AlgHom.comp_apply] at h
  rw [h, plethMap_scale_pow_hSym, pleth1m]

private lemma Cop_eq_omega_Bop_omega {K : Type*} [Field K] [CharZero K]
    (q : K) (hq : q ≠ 0) (m : ℤ) (P : SymFunc K) :
    Cop q m P = ((-q⁻¹) ^ (m - 1)) • omega K (Bop q⁻¹ m (omega K P)) := by
  have hdeg : weightedDeg (omega K P) = weightedDeg P := by
    have hle : ∀ Q : SymFunc K, weightedDeg (omega K Q) ≤ weightedDeg Q := by
      intro Q
      unfold weightedDeg
      apply Finset.sup_le
      intro x hx
      have hcoeff : x ∈ Q.support := by
        have h : (omega K Q).coeff x =
            Q.coeff x * x.prod (fun r e => ((-1 : K) ^ ((r : ℕ) - 1)) ^ e) := by
          conv_lhs => rw [Q.as_sum]
          rw [map_sum, MvPolynomial.coeff_sum]
          have hc : ∑ y ∈ Q.support,
              (omega K (MvPolynomial.monomial y (Q.coeff y))).coeff x =
            ∑ y ∈ Q.support,
              if y = x then Q.coeff y * y.prod (fun r e => ((-1 : K) ^ ((r : ℕ) - 1)) ^ e) else 0 := by
            apply Finset.sum_congr rfl
            intro y _
            rw [omega, plethMap_monomial, MvPolynomial.coeff_monomial]
          rw [hc, Finset.sum_ite_eq']
          split_ifs with hmem
          · rfl
          · simp [MvPolynomial.notMem_support_iff.mp hmem]
        rw [MvPolynomial.mem_support_iff, h] at hx
        exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hx)
      exact Finset.le_sup (f := monomDeg) hcoeff
    exact le_antisymm (hle P) (by simpa [omega_invol] using hle (omega K P))
  rw [Cop_eq_sum q m P (weightedDeg P) le_rfl,
      Bop_eq_sum q⁻¹ m (omega K P) (weightedDeg P) (hdeg ▸ le_rfl),
      map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul, map_mul, omega_perpOp_omega, omega_pleth1m_inv_hSym q hq r,
      perpOp_smul, LinearMap.smul_apply, mul_smul_comm, smul_smul]
  have he : omega K (eSymZ K (m + (r : ℤ))) = hSymZ K (m + (r : ℤ)) := by
    unfold eSymZ hSymZ
    split_ifs
    · exact omega_eSym _
    · exact map_zero _
  rw [he, ← mul_pow]
  congr 2; ring

theorem prove_claim_2 : claim_2 := by
  -- Use Cop_comm_rel at qVal⁻¹ and Cop_eq_omega_Bop_omega directly!
  have hinv : qVal⁻¹ ≠ 0 := inv_ne_zero qVal_ne_zero
  have hrel : ∀ (m : ℤ) (P : SymFunc QT),
      Cop qVal⁻¹ m (omega QT P) = ((-qVal) ^ (m - 1)) • omega QT (Bop qVal m P) := by
    intro m P
    have h := Cop_eq_omega_Bop_omega qVal⁻¹ hinv m (omega QT P)
    simpa [inv_inv, omega_invol] using h
  have hcomp : ∀ (a b : ℤ) (P : SymFunc QT),
      Cop qVal⁻¹ a (Cop qVal⁻¹ b (omega QT P)) =
        ((-qVal) ^ (a + b - 2)) • omega QT (Bop qVal a (Bop qVal b P)) := by
    intro a b P
    rw [hrel b P]
    have hlin : ∀ (c : QT) (Q : SymFunc QT), Cop qVal⁻¹ a (c • Q) = c • Cop qVal⁻¹ a Q := by
      intro c Q
      rw [Cop_eq_sum qVal⁻¹ a (c • Q) (max (weightedDeg (c • Q)) (weightedDeg Q)) (le_max_left _ _),
          Cop_eq_sum qVal⁻¹ a Q (max (weightedDeg (c • Q)) (weightedDeg Q)) (le_max_right _ _)]
      rw [smul_comm c]
      congr 1
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [map_smul, mul_smul_comm, smul_comm c]
    rw [hlin, hrel a (Bop qVal b P), smul_smul, ← zpow_add₀ (neg_ne_zero.mpr qVal_ne_zero)]
    congr 2; ring
  constructor
  · intro m n P
    have hc := Cop_comm_rel qVal⁻¹ hinv m n (omega QT P)
    rw [hcomp m n P, hcomp (m + 1) (n - 1) P, hcomp n m P, hcomp (n - 1) (m + 1) P] at hc
    have h1 : (m + 1) + (n - 1) - 2 = m + n - 2 := by ring
    have h2 : n + m - 2 = m + n - 2 := by ring
    have h3 : (n - 1) + (m + 1) - 2 = m + n - 2 := by ring
    rw [h1, h2, h3] at hc
    have hscale : ((-qVal) ^ (m + n - 2)) •
        omega QT (qVal⁻¹ • Bop qVal m (Bop qVal n P) - Bop qVal (m + 1) (Bop qVal (n - 1) P)) =
      ((-qVal) ^ (m + n - 2)) •
        omega QT (Bop qVal n (Bop qVal m P) - qVal⁻¹ • Bop qVal (n - 1) (Bop qVal (m + 1) P)) := by
      simp only [map_sub, map_smul, smul_sub]
      rw [smul_comm ((-qVal) ^ (m + n - 2)) qVal⁻¹, smul_comm ((-qVal) ^ (m + n - 2)) qVal⁻¹]
      exact hc
    have hne : ((-qVal) ^ (m + n - 2) : QT) ≠ 0 := zpow_ne_zero _ (neg_ne_zero.mpr qVal_ne_zero)
    have hom := smul_right_injective (SymFunc QT) hne hscale
    have heq := congrArg (omega QT) hom
    simp only [omega_invol] at heq
    have hmul := congrArg (fun x => qVal • x) heq
    simp only [smul_sub, smul_smul, mul_inv_cancel₀ qVal_ne_zero, one_smul] at hmul
    exact hmul
  · intro m P
    have hc := Cop_succ_comm qVal⁻¹ hinv m (omega QT P)
    rw [inv_inv, hcomp m (m + 1) P, hcomp (m + 1) m P] at hc
    have he : (m + 1) + m - 2 = m + (m + 1) - 2 := by ring
    rw [he, smul_comm qVal] at hc
    have hne : ((-qVal) ^ (m + (m + 1) - 2) : QT) ≠ 0 :=
      zpow_ne_zero _ (neg_ne_zero.mpr qVal_ne_zero)
    have hom := smul_right_injective (SymFunc QT) hne hc
    have heq := congrArg (omega QT) hom
    simpa [map_smul, omega_invol] using heq

-- ============================================================================
-- Proof of Claim 3 (Proposition 3.5) and Claim 4 (Proposition 3.6)
-- ============================================================================

private lemma Cop_smul {K : Type*} [Field K] (q : K) (m : ℤ) (c : K) (P : SymFunc K) :
    Cop q m (c • P) = c • Cop q m P := by
  let N := max (weightedDeg (c • P)) (weightedDeg P)
  rw [Cop_eq_sum q m (c • P) N (le_max_left _ _), Cop_eq_sum q m P N (le_max_right _ _)]
  rw [smul_comm c]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul, mul_smul_comm, smul_comm c]

private lemma Cop_add {K : Type*} [Field K] (q : K) (m : ℤ) (P Q : SymFunc K) :
    Cop q m (P + Q) = Cop q m P + Cop q m Q := by
  let N := max (max (weightedDeg (P + Q)) (weightedDeg P)) (weightedDeg Q)
  rw [Cop_eq_sum q m (P + Q) N (le_trans (le_max_left _ _) (le_max_left _ _)),
      Cop_eq_sum q m P N (le_trans (le_max_right _ _) (le_max_left _ _)),
      Cop_eq_sum q m Q N (le_max_right _ _)]
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [map_add, mul_add, smul_add]

private lemma Bop_smul {K : Type*} [Field K] (q : K) (m : ℤ) (c : K) (P : SymFunc K) :
    Bop q m (c • P) = c • Bop q m P := by
  let N := max (weightedDeg (c • P)) (weightedDeg P)
  rw [Bop_eq_sum q m (c • P) N (le_max_left _ _), Bop_eq_sum q m P N (le_max_right _ _)]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul, mul_smul_comm, smul_comm c]

private lemma Bop_add {K : Type*} [Field K] (q : K) (m : ℤ) (P Q : SymFunc K) :
    Bop q m (P + Q) = Bop q m P + Bop q m Q := by
  let N := max (max (weightedDeg (P + Q)) (weightedDeg P)) (weightedDeg Q)
  rw [Bop_eq_sum q m (P + Q) N (le_trans (le_max_left _ _) (le_max_left _ _)),
      Bop_eq_sum q m P N (le_trans (le_max_right _ _) (le_max_left _ _)),
      Bop_eq_sum q m Q N (le_max_right _ _)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_add, mul_add, smul_add]

private lemma Bop_Cop_LHS {K : Type*} [Field K] [CharZero K]
    (q : K) (m n : ℤ) (P : SymFunc K) (I M : ℕ)
    (hMC : weightedDeg (Cop q m P) ≤ M) (hmI : m.toNat + weightedDeg P + 1 ≤ I)
    (hRIM : weightedDeg P + I ≤ M) :
    Bop q n (Cop q m P) =
      ((-q⁻¹) ^ (m - 1)) • ∑ r ∈ Finset.range (weightedDeg P + 1), ∑ s ∈ Finset.range (weightedDeg P + 1),
        (q⁻¹ ^ s) •
          ((((-1 : K) ^ r) • (eSymZ K (n + (r : ℤ)) * hSymZ K (m + (s : ℤ))) +
            (1 - q) • ∑ i ∈ Finset.Icc 1 I,
              ((-1 : K) ^ (r + i)) • (eSymZ K (n + (r : ℤ) + (i : ℤ)) * hSymZ K (m + (s : ℤ) - (i : ℤ)))) *
            perpOp (pleth1m q (hSym K r)) (perpOp (pleth1m q (hSym K s)) P)) := by
  set R := weightedDeg P
  rw [Bop_eq_sum q n _ M hMC, Cop_eq_sum q m P R le_rfl]
  have hpull_r : ∀ r ∈ Finset.range (M + 1),
      ((-1 : K) ^ r) • (eSymZ K (n + (r : ℤ)) * perpOp (pleth1m q (hSym K r))
        (((-q⁻¹) ^ (m - 1)) • ∑ s ∈ Finset.range (R + 1),
          (q⁻¹ ^ s) • (hSymZ K (m + (s : ℤ)) * perpOp (pleth1m q (hSym K s)) P))) =
      ((-q⁻¹) ^ (m - 1)) • ∑ i ∈ Finset.range (r + 1), ∑ s ∈ Finset.range (R + 1),
        (q⁻¹ ^ s) •
          (((((-1 : K) ^ r) * (if i = 0 then (1 : K) else 1 - q)) •
            (eSymZ K (n + (r : ℤ)) * hSymZ K (m + (s : ℤ) - (i : ℤ)))) *
            perpOp (pleth1m q (hSym K (r - i))) (perpOp (pleth1m q (hSym K s)) P)) := by
    intro r _
    rw [map_smul, mul_smul_comm, smul_comm ((-1 : K) ^ r)]
    congr 1
    rw [map_sum, Finset.mul_sum, Finset.smul_sum]
    have hin : ∑ s ∈ Finset.range (R + 1), ((-1 : K) ^ r) •
        (eSymZ K (n + (r : ℤ)) * perpOp (pleth1m q (hSym K r))
          ((q⁻¹ ^ s) • (hSymZ K (m + (s : ℤ)) * perpOp (pleth1m q (hSym K s)) P))) =
      ∑ s ∈ Finset.range (R + 1), ∑ i ∈ Finset.range (r + 1),
        (q⁻¹ ^ s) •
          (((((-1 : K) ^ r) * (if i = 0 then (1 : K) else 1 - q)) •
            (eSymZ K (n + (r : ℤ)) * hSymZ K (m + (s : ℤ) - (i : ℤ)))) *
            perpOp (pleth1m q (hSym K (r - i))) (perpOp (pleth1m q (hSym K s)) P)) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [map_smul, perpOp_pleth1m_hSymZ_mul, mul_smul_comm, smul_comm ((-1 : K) ^ r),
          Finset.mul_sum, Finset.smul_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_smul_comm, smul_mul_assoc, mul_assoc, smul_smul, smul_smul, smul_smul]
      congr 1; ring
    rw [hin, Finset.sum_comm]
  rw [Finset.sum_congr rfl hpull_r, ← Finset.smul_sum]
  congr 1
  have hm' : ∑ r ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (r + 1),
      ∑ s ∈ Finset.range (R + 1),
        (q⁻¹ ^ s) •
          (((((-1 : K) ^ r) * (if i = 0 then (1 : K) else 1 - q)) •
            (eSymZ K (n + (r : ℤ)) * hSymZ K (m + (s : ℤ) - (i : ℤ)))) *
            perpOp (pleth1m q (hSym K (r - i))) (perpOp (pleth1m q (hSym K s)) P)) =
    ∑ r ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (r + 1),
      ∑ s ∈ Finset.range (R + 1),
        (q⁻¹ ^ s) •
          (((((-1 : K) ^ ((r - i) + i)) * (if i = 0 then (1 : K) else 1 - q)) •
            (eSymZ K (n + ((r - i : ℕ) : ℤ) + (i : ℤ)) * hSymZ K (m + (s : ℤ) - (i : ℤ)))) *
            perpOp (pleth1m q (hSym K (r - i))) (perpOp (pleth1m q (hSym K s)) P)) := by
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro i hi
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    apply Finset.sum_congr rfl; intro s _
    have he1 : r - i + i = r := Nat.sub_add_cancel hir
    have he2 : n + ((r - i : ℕ) : ℤ) + (i : ℤ) = n + (r : ℤ) := by omega
    rw [he1, he2]
  rw [hm', sum_double_reindex_box
    (fun r' i => ∑ s ∈ Finset.range (R + 1),
      (q⁻¹ ^ s) •
        (((((-1 : K) ^ (r' + i)) * (if i = 0 then (1 : K) else 1 - q)) •
          (eSymZ K (n + (r' : ℤ) + (i : ℤ)) * hSymZ K (m + (s : ℤ) - (i : ℤ)))) *
          perpOp (pleth1m q (hSym K r')) (perpOp (pleth1m q (hSym K s)) P)))
    R I M hRIM
    (fun r' i hr' => Finset.sum_eq_zero fun s _ => by rw [perpOp_pleth1m_comm_zero q hr', mul_zero, smul_zero])
    (fun r' i hi => Finset.sum_eq_zero fun s hs => by
      have hsR : s ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hneg : ¬ (0 ≤ m + (s : ℤ) - (i : ℤ)) := by omega
      rw [hSymZ, if_neg hneg, mul_zero, smul_zero, zero_mul, smul_zero])]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s _
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, add_zero, sub_zero, ↓reduceIte, mul_one, Nat.succ_ne_zero]
  rw [add_comm, add_mul, smul_add]
  congr 1
  have hIcc : ∑ x ∈ Finset.Icc 1 I,
      (q⁻¹ ^ s) • ((((-1 : K) ^ (r + x) * (1 - q)) •
        (eSymZ K (n + (r : ℤ) + (x : ℤ)) * hSymZ K (m + (s : ℤ) - (x : ℤ)))) *
        perpOp (pleth1m q (hSym K r)) (perpOp (pleth1m q (hSym K s)) P)) =
    ∑ i ∈ Finset.range I,
      (q⁻¹ ^ s) • ((((-1 : K) ^ (r + (i + 1)) * (1 - q)) •
        (eSymZ K (n + (r : ℤ) + ((i + 1 : ℕ) : ℤ)) * hSymZ K (m + (s : ℤ) - ((i + 1 : ℕ) : ℤ)))) *
        perpOp (pleth1m q (hSym K r)) (perpOp (pleth1m q (hSym K s)) P)) := by
    symm
    apply Finset.sum_bij (fun i _ => i + 1)
    · intro i hi; rw [Finset.mem_Icc]; have := Finset.mem_range.mp hi; omega
    · intro i₁ _ i₂ _ h; omega
    · intro b hb; rw [Finset.mem_Icc] at hb; exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _; rfl
  rw [← hIcc, Finset.smul_sum, Finset.sum_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [mul_comm ((-1 : K) ^ (r + i)), mul_smul, smul_mul_assoc]

private lemma Bop_Cop_RHS {K : Type*} [Field K] [CharZero K]
    (q : K) (hq : q ≠ 0) (m n : ℤ) (P : SymFunc K) (I M : ℕ)
    (hMB : weightedDeg (Bop q n P) ≤ M) (hnI : n.toNat + weightedDeg P + 1 ≤ I)
    (hRIM : weightedDeg P + I ≤ M) :
    q • Cop q m (Bop q n P) =
      ((-q⁻¹) ^ (m - 1)) • ∑ r ∈ Finset.range (weightedDeg P + 1), ∑ s ∈ Finset.range (weightedDeg P + 1),
        (q⁻¹ ^ s) •
          (((q * (-1 : K) ^ r) • (eSymZ K (n + (r : ℤ)) * hSymZ K (m + (s : ℤ))) +
            (1 - q) • ∑ i ∈ Finset.Icc 1 I,
              ((-1 : K) ^ (r + i + 1)) • (eSymZ K (n + (r : ℤ) - (i : ℤ)) * hSymZ K (m + (s : ℤ) + (i : ℤ)))) *
            perpOp (pleth1m q (hSym K r)) (perpOp (pleth1m q (hSym K s)) P)) := by
  set R := weightedDeg P
  rw [Cop_eq_sum q m _ M hMB, Bop_eq_sum q n P R le_rfl, smul_comm q]
  congr 1
  have h1 : q • ∑ s ∈ Finset.range (M + 1), (q⁻¹ ^ s) •
      (hSymZ K (m + (s : ℤ)) * perpOp (pleth1m q (hSym K s))
        (∑ r ∈ Finset.range (R + 1), ((-1 : K) ^ r) •
          (eSymZ K (n + (r : ℤ)) * perpOp (pleth1m q (hSym K r)) P))) =
    ∑ s ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (s + 1), ∑ r ∈ Finset.range (R + 1),
      (q * q⁻¹ ^ s * (-1 : K) ^ r * (if i = 0 then (1 : K) else (-q) ^ (i - 1) * (1 - q))) •
        ((eSymZ K (n + (r : ℤ) - (i : ℤ)) * hSymZ K (m + (s : ℤ))) *
          perpOp (pleth1m q (hSym K r)) (perpOp (pleth1m q (hSym K (s - i))) P)) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl; intro s _
    rw [map_sum, Finset.mul_sum, Finset.smul_sum, Finset.smul_sum]
    have hin : ∑ r ∈ Finset.range (R + 1),
        q • (q⁻¹ ^ s) • (hSymZ K (m + (s : ℤ)) *
          perpOp (pleth1m q (hSym K s))
            (((-1 : K) ^ r) • (eSymZ K (n + (r : ℤ)) * perpOp (pleth1m q (hSym K r)) P))) =
      ∑ r ∈ Finset.range (R + 1), ∑ i ∈ Finset.range (s + 1),
        (q * q⁻¹ ^ s * (-1 : K) ^ r * (if i = 0 then (1 : K) else (-q) ^ (i - 1) * (1 - q))) •
          ((eSymZ K (n + (r : ℤ) - (i : ℤ)) * hSymZ K (m + (s : ℤ))) *
            perpOp (pleth1m q (hSym K r)) (perpOp (pleth1m q (hSym K (s - i))) P)) := by
      apply Finset.sum_congr rfl; intro r _
      rw [map_smul, perpOp_pleth1m_eSymZ_mul, mul_smul_comm, Finset.mul_sum,
          Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [mul_smul_comm, smul_smul, smul_smul, smul_smul, perpOp_comm,
          ← mul_assoc, mul_comm (hSymZ K (m + (s : ℤ)))]
    rw [hin, Finset.sum_comm]
  rw [h1]
  have hm' : ∑ s ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (s + 1), ∑ r ∈ Finset.range (R + 1),
      (q * q⁻¹ ^ s * (-1 : K) ^ r * (if i = 0 then (1 : K) else (-q) ^ (i - 1) * (1 - q))) •
        ((eSymZ K (n + (r : ℤ) - (i : ℤ)) * hSymZ K (m + (s : ℤ))) *
          perpOp (pleth1m q (hSym K r)) (perpOp (pleth1m q (hSym K (s - i))) P)) =
    ∑ s ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (s + 1), ∑ r ∈ Finset.range (R + 1),
      (q * q⁻¹ ^ ((s - i) + i) * (-1 : K) ^ r * (if i = 0 then (1 : K) else (-q) ^ (i - 1) * (1 - q))) •
        ((eSymZ K (n + (r : ℤ) - (i : ℤ)) * hSymZ K (m + ((s - i : ℕ) : ℤ) + (i : ℤ))) *
          perpOp (pleth1m q (hSym K r)) (perpOp (pleth1m q (hSym K (s - i))) P)) := by
    apply Finset.sum_congr rfl; intro s _
    apply Finset.sum_congr rfl; intro i hi
    have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    apply Finset.sum_congr rfl; intro r _
    have he1 : s - i + i = s := Nat.sub_add_cancel his
    have he2 : m + ((s - i : ℕ) : ℤ) + (i : ℤ) = m + (s : ℤ) := by omega
    rw [he1, he2]
  rw [hm', sum_double_reindex_box
    (fun s' i => ∑ r ∈ Finset.range (R + 1),
      (q * q⁻¹ ^ (s' + i) * (-1 : K) ^ r * (if i = 0 then (1 : K) else (-q) ^ (i - 1) * (1 - q))) •
        ((eSymZ K (n + (r : ℤ) - (i : ℤ)) * hSymZ K (m + (s' : ℤ) + (i : ℤ))) *
          perpOp (pleth1m q (hSym K r)) (perpOp (pleth1m q (hSym K s')) P)))
    R I M hRIM
    (fun s' i hs' => Finset.sum_eq_zero fun r _ => by
      rw [pleth1m, perpOp_pleth_hSym_zero_of_gt _ hs', map_zero, mul_zero, smul_zero])
    (fun s' i hi => Finset.sum_eq_zero fun r hr => by
      have hrR : r ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hneg : ¬ (0 ≤ n + (r : ℤ) - (i : ℤ)) := by omega
      rw [eSymZ, if_neg hneg, zero_mul, zero_mul, smul_zero])]
  rw [Finset.sum_comm]
  have hstep : ∑ s' ∈ Finset.range (R + 1), ∑ i ∈ Finset.range (I + 1), ∑ r ∈ Finset.range (R + 1),
      (q * q⁻¹ ^ (s' + i) * (-1 : K) ^ r * (if i = 0 then (1 : K) else (-q) ^ (i - 1) * (1 - q))) •
        ((eSymZ K (n + (r : ℤ) - (i : ℤ)) * hSymZ K (m + (s' : ℤ) + (i : ℤ))) *
          perpOp (pleth1m q (hSym K r)) (perpOp (pleth1m q (hSym K s')) P)) =
    ∑ s' ∈ Finset.range (R + 1), ∑ r ∈ Finset.range (R + 1), ∑ i ∈ Finset.range (I + 1),
      (q * q⁻¹ ^ (s' + i) * (-1 : K) ^ r * (if i = 0 then (1 : K) else (-q) ^ (i - 1) * (1 - q))) •
        ((eSymZ K (n + (r : ℤ) - (i : ℤ)) * hSymZ K (m + (s' : ℤ) + (i : ℤ))) *
          perpOp (pleth1m q (hSym K r)) (perpOp (pleth1m q (hSym K s')) P)) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hstep, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro s _
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, add_zero, sub_zero, ↓reduceIte, mul_one, Nat.succ_ne_zero, Nat.add_sub_cancel]
  rw [add_comm, add_mul, smul_add]
  congr 1
  · rw [smul_mul_assoc, smul_smul]; congr 1; ring
  · have hIcc : ∑ x ∈ Finset.Icc 1 I,
        (q⁻¹ ^ s) • (((1 - q) • ((-1 : K) ^ (r + x + 1)) •
          (eSymZ K (n + (r : ℤ) - (x : ℤ)) * hSymZ K (m + (s : ℤ) + (x : ℤ)))) *
          perpOp (pleth1m q (hSym K r)) (perpOp (pleth1m q (hSym K s)) P)) =
      ∑ i ∈ Finset.range I,
        (q * q⁻¹ ^ (s + (i + 1)) * (-1 : K) ^ r * ((-q) ^ i * (1 - q))) •
          ((eSymZ K (n + (r : ℤ) - ((i + 1 : ℕ) : ℤ)) * hSymZ K (m + (s : ℤ) + ((i + 1 : ℕ) : ℤ))) *
            perpOp (pleth1m q (hSym K r)) (perpOp (pleth1m q (hSym K s)) P)) := by
      symm
      apply Finset.sum_bij (fun i _ => i + 1)
      · intro i hi; rw [Finset.mem_Icc]; have := Finset.mem_range.mp hi; omega
      · intro i₁ _ i₂ _ h; omega
      · intro b hb; rw [Finset.mem_Icc] at hb; exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _
        rw [smul_mul_assoc, smul_mul_assoc, smul_smul, smul_smul]
        congr 1
        have hqinv : q * q⁻¹ ^ (s + (i + 1)) * q ^ i = q⁻¹ ^ s := by
          rw [pow_add, pow_succ]
          have hqi : q⁻¹ ^ i * q ^ i = 1 := by rw [← mul_pow, inv_mul_cancel₀ hq, one_pow]
          calc q * (q⁻¹ ^ s * (q⁻¹ ^ i * q⁻¹)) * q ^ i
              = q⁻¹ ^ s * (q * q⁻¹) * (q⁻¹ ^ i * q ^ i) := by ring
            _ = q⁻¹ ^ s := by rw [mul_inv_cancel₀ hq, hqi, mul_one, mul_one]
        rw [neg_pow q i]
        have hsign : (-1 : K) ^ r * (-1 : K) ^ i = (-1 : K) ^ (r + (i + 1) + 1) := by
          have hev : r + (i + 1) + 1 = (r + i) + 2 := by ring
          rw [hev, pow_add (-1 : K) (r + i) 2, pow_add (-1 : K) r i]; norm_num
        calc q * q⁻¹ ^ (s + (i + 1)) * (-1 : K) ^ r * ((-1 : K) ^ i * q ^ i * (1 - q))
            = (q * q⁻¹ ^ (s + (i + 1)) * q ^ i) * ((-1 : K) ^ r * (-1 : K) ^ i) * (1 - q) := by ring
          _ = q⁻¹ ^ s * (1 - q) * (-1 : K) ^ (r + (i + 1) + 1) := by
            rw [hqinv, hsign]; ring
    rw [← hIcc, Finset.smul_sum, Finset.sum_mul, Finset.smul_sum]

private lemma sum_eSymZ_hSymZ_alt_Icc {K : Type*} [Field K] [CharZero K]
    (a b : ℤ) (r I : ℕ) (hab : 0 < a + b) (haI : a ≤ (I : ℤ)) (hbI : b ≤ (I : ℤ)) :
    ((-1 : K) ^ r) • (eSymZ K a * hSymZ K b) +
      (∑ i ∈ Finset.Icc 1 I, ((-1 : K) ^ (r + i)) • (eSymZ K (a + (i : ℤ)) * hSymZ K (b - (i : ℤ)))) +
      (∑ i ∈ Finset.Icc 1 I, ((-1 : K) ^ (r + i)) • (eSymZ K (a - (i : ℤ)) * hSymZ K (b + (i : ℤ)))) = 0 := by
  let d : ℕ := (a + b).toNat
  have hd_pos : 0 < d := by omega
  have hd_eq : (d : ℤ) = a + b := by omega
  have halt : ∑ k ∈ Finset.range (d + 1), ((-1 : K) ^ k) • (eSym K k * hSym K (d - k)) = 0 := by
    rw [sum_eSym_hSym_alt, ite_eq_right_iff]; intro h; exact absurd h (Nat.ne_of_gt hd_pos)
  have hInt : ∀ (t : ℤ), eSymZ K (a + t) * hSymZ K (b - t) =
      if 0 ≤ a + t ∧ a + t ≤ (d : ℤ) then
        eSym K (a + t).toNat * hSym K (d - (a + t).toNat)
      else 0 := by
    intro t
    by_cases h1 : 0 ≤ a + t
    · by_cases h2 : a + t ≤ (d : ℤ)
      · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨h1, h2⟩ h)]
        have hbt : 0 ≤ b - t := by omega
        have hbt_nat : (b - t).toNat = d - (a + t).toNat := by omega
        rw [eSymZ, ite_eq_left_iff.mpr (fun h => absurd h1 h),
            hSymZ, ite_eq_left_iff.mpr (fun h => absurd hbt h), hbt_nat]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h.2 h2)]
        have hbt : ¬ (0 ≤ b - t) := by omega
        rw [hSymZ, ite_eq_right_iff.mpr (fun h => absurd h hbt), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h.1 h1),
          eSymZ, ite_eq_right_iff.mpr (fun h => absurd h h1), zero_mul]
  have hIccZ :
      ((-1 : K) ^ r) • (eSymZ K a * hSymZ K b) +
      (∑ i ∈ Finset.Icc 1 I, ((-1 : K) ^ (r + i)) • (eSymZ K (a + (i : ℤ)) * hSymZ K (b - (i : ℤ)))) +
      (∑ i ∈ Finset.Icc 1 I, ((-1 : K) ^ (r + i)) • (eSymZ K (a - (i : ℤ)) * hSymZ K (b + (i : ℤ)))) =
      ∑ t ∈ Finset.Icc (-(I : ℤ)) (I : ℤ),
        ((-1 : K) ^ ((r : ℤ) + t)) • (eSymZ K (a + t) * hSymZ K (b - t)) := by
    have hdisj1 : Disjoint (Finset.Icc (-(I : ℤ)) (-1)) ({0} : Finset ℤ) := by
      rw [Finset.disjoint_singleton_right, Finset.mem_Icc]; omega
    have hdisj2 : Disjoint (Finset.Icc (-(I : ℤ)) (-1) ∪ {0}) (Finset.Icc (1 : ℤ) (I : ℤ)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hx1 hx2
      omega
    have hunion : Finset.Icc (-(I : ℤ)) (I : ℤ) =
        (Finset.Icc (-(I : ℤ)) (-1) ∪ {0}) ∪ Finset.Icc (1 : ℤ) (I : ℤ) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]
      omega
    rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
    have h0 : ((-1 : K) ^ ((r : ℤ) + 0)) • (eSymZ K (a + 0) * hSymZ K (b - 0)) =
        ((-1 : K) ^ r) • (eSymZ K a * hSymZ K b) := by
      simp [zpow_natCast]
    have hpos_sum : ∑ t ∈ Finset.Icc (1 : ℤ) (I : ℤ),
        ((-1 : K) ^ ((r : ℤ) + t)) • (eSymZ K (a + t) * hSymZ K (b - t)) =
      ∑ i ∈ Finset.Icc 1 I, ((-1 : K) ^ (r + i)) • (eSymZ K (a + (i : ℤ)) * hSymZ K (b - (i : ℤ))) := by
      symm
      apply Finset.sum_bij (fun (i : ℕ) _ => (i : ℤ))
      · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
      · intro i₁ _ i₂ _ h; exact_mod_cast h
      · intro t ht; rw [Finset.mem_Icc] at ht
        exact ⟨t.toNat, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro i _
        rw [← Nat.cast_add, zpow_natCast]
    have hneg_sum : ∑ t ∈ Finset.Icc (-(I : ℤ)) (-1),
        ((-1 : K) ^ ((r : ℤ) + t)) • (eSymZ K (a + t) * hSymZ K (b - t)) =
      ∑ i ∈ Finset.Icc 1 I, ((-1 : K) ^ (r + i)) • (eSymZ K (a - (i : ℤ)) * hSymZ K (b + (i : ℤ))) := by
      symm
      apply Finset.sum_bij (fun (i : ℕ) _ => -(i : ℤ))
      · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
      · intro i₁ _ i₂ _ h; omega
      · intro t ht; rw [Finset.mem_Icc] at ht
        exact ⟨(-t).toNat, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro i _
        have hsign : (-1 : K) ^ ((r : ℤ) + -(i : ℤ)) = (-1 : K) ^ (r + i) := by
          rw [zpow_add₀ (by norm_num : (-1 : K) ≠ 0), zpow_neg, zpow_natCast, zpow_natCast,
              ← inv_pow, inv_neg, inv_one, pow_add]
        rw [hsign]
        have ha' : a + -(i : ℤ) = a - (i : ℤ) := by ring
        have hb' : b - -(i : ℤ) = b + (i : ℤ) := by ring
        rw [ha', hb']
    rw [h0, hpos_sum, hneg_sum]
    abel
  rw [hIccZ]
  have hbij : ∑ t ∈ Finset.Icc (-(I : ℤ)) (I : ℤ),
      ((-1 : K) ^ ((r : ℤ) + t)) • (eSymZ K (a + t) * hSymZ K (b - t)) =
    ((-1 : K) ^ ((r : ℤ) - a)) • ∑ k ∈ Finset.range (d + 1), ((-1 : K) ^ k) • (eSym K k * hSym K (d - k)) := by
    rw [Finset.smul_sum]
    symm
    apply Finset.sum_bij_ne_zero (fun (k : ℕ) _ _ => (k : ℤ) - a)
    · intro k hk _
      have hklt := Finset.mem_range.mp hk
      rw [Finset.mem_Icc]
      omega
    · intro k₁ _ _ k₂ _ _ h; omega
    · intro t ht hne
      rw [hInt t] at hne
      have hcond : 0 ≤ a + t ∧ a + t ≤ (d : ℤ) := by
        by_contra hnot
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), smul_zero] at hne
        exact hne rfl
      refine ⟨(a + t).toNat, Finset.mem_range.mpr (by omega), ?_, by omega⟩
      intro h0
      apply hne
      rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
      have hpow : (-1 : K) ^ ((r : ℤ) + t) = (-1 : K) ^ ((r : ℤ) - a) * (-1 : K) ^ (a + t).toNat := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (-1 : K) ≠ 0)]
        congr 1; omega
      rw [hpow, mul_smul]
      exact h0
    · intro k hk _
      have hklt := Finset.mem_range.mp hk
      rw [hInt ((k : ℤ) - a)]
      have hcond : 0 ≤ a + ((k : ℤ) - a) ∧ a + ((k : ℤ) - a) ≤ (d : ℤ) := by omega
      rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
      have htoNat : (a + ((k : ℤ) - a)).toNat = k := by omega
      rw [htoNat, smul_smul, ← zpow_natCast (-1 : K) k, ← zpow_add₀ (by norm_num : (-1 : K) ≠ 0)]
      congr 2; ring
  rw [hbij, halt, smul_zero]

private lemma Bop_Cop_comm {K : Type*} [Field K] [CharZero K]
    (q : K) (hq : q ≠ 0) (m n : ℤ) (hpos : m + n > 0) (P : SymFunc K) :
    Bop q n (Cop q m P) = q • Cop q m (Bop q n P) := by
  set R := weightedDeg P
  let I := max m.toNat n.toNat + R + 2
  let M := max (max (weightedDeg (Cop q m P)) (weightedDeg (Bop q n P))) (R + I + 2)
  have hMC : weightedDeg (Cop q m P) ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMB : weightedDeg (Bop q n P) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hRIM : R + I ≤ M := by omega
  have hmI : m.toNat + R + 1 ≤ I := by omega
  have hnI : n.toNat + R + 1 ≤ I := by omega
  rw [Bop_Cop_LHS q m n P I M hMC hmI hRIM, Bop_Cop_RHS q hq m n P I M hMB hnI hRIM]
  apply congrArg (((-q⁻¹) ^ (m - 1)) • ·)
  apply Finset.sum_congr rfl; intro r hr
  apply Finset.sum_congr rfl; intro s hs
  have hrR : r ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hsR : s ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  apply congrArg (q⁻¹ ^ s • ·)
  apply congrArg (· * perpOp (pleth1m q (hSym K r)) (perpOp (pleth1m q (hSym K s)) P))
  let a : ℤ := n + (r : ℤ)
  let b : ℤ := m + (s : ℤ)
  suffices hdiff :
      (((-1 : K) ^ r) • (eSymZ K a * hSymZ K b) +
        (1 - q) • ∑ i ∈ Finset.Icc 1 I, ((-1 : K) ^ (r + i)) • (eSymZ K (a + (i : ℤ)) * hSymZ K (b - (i : ℤ)))) -
      ((q * (-1 : K) ^ r) • (eSymZ K a * hSymZ K b) +
        (1 - q) • ∑ i ∈ Finset.Icc 1 I, ((-1 : K) ^ (r + i + 1)) • (eSymZ K (a - (i : ℤ)) * hSymZ K (b + (i : ℤ)))) = 0 by
    exact sub_eq_zero.mp hdiff
  have hneg_sum : - ∑ i ∈ Finset.Icc 1 I, ((-1 : K) ^ (r + i + 1)) • (eSymZ K (a - (i : ℤ)) * hSymZ K (b + (i : ℤ))) =
      ∑ i ∈ Finset.Icc 1 I, ((-1 : K) ^ (r + i)) • (eSymZ K (a - (i : ℤ)) * hSymZ K (b + (i : ℤ))) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ, ← neg_smul]
    congr 1; ring
  have hfac :
      (((-1 : K) ^ r) • (eSymZ K a * hSymZ K b) +
        (1 - q) • ∑ i ∈ Finset.Icc 1 I, ((-1 : K) ^ (r + i)) • (eSymZ K (a + (i : ℤ)) * hSymZ K (b - (i : ℤ)))) -
      ((q * (-1 : K) ^ r) • (eSymZ K a * hSymZ K b) +
        (1 - q) • ∑ i ∈ Finset.Icc 1 I, ((-1 : K) ^ (r + i + 1)) • (eSymZ K (a - (i : ℤ)) * hSymZ K (b + (i : ℤ)))) =
      (1 - q) •
        (((-1 : K) ^ r) • (eSymZ K a * hSymZ K b) +
          (∑ i ∈ Finset.Icc 1 I, ((-1 : K) ^ (r + i)) • (eSymZ K (a + (i : ℤ)) * hSymZ K (b - (i : ℤ)))) +
          (∑ i ∈ Finset.Icc 1 I, ((-1 : K) ^ (r + i)) • (eSymZ K (a - (i : ℤ)) * hSymZ K (b + (i : ℤ))))) := by
    have hmod : ∀ (x y z w : SymFunc K), -w = z →
        (((-1 : K) ^ r) • x + (1 - q) • y) - ((q * (-1 : K) ^ r) • x + (1 - q) • w) =
          (1 - q) • (((-1 : K) ^ r) • x + y + z) := by
      intro x y z w hw
      rw [← hw, smul_add, smul_add, smul_smul, sub_mul (1 : K) q ((-1 : K) ^ r), one_mul,
          sub_smul ((-1 : K) ^ r), smul_neg]
      abel
    exact hmod _ _ _ _ hneg_sum
  rw [hfac, sum_eSymZ_hSymZ_alt_Icc a b r I (by omega) (by omega) (by omega), smul_zero]

theorem prove_claim_3 : claim_3 :=
  fun m n hpos P => Bop_Cop_comm qVal qVal_ne_zero m n hpos P

private lemma Cop_zero_P {K : Type*} [Field K] (q : K) (m : ℤ) :
    Cop q m (0 : SymFunc K) = 0 := by
  rw [Cop_eq_sum q m 0 (weightedDeg (0 : SymFunc K)) le_rfl]
  simp

private lemma weightedDeg_perpOp_le {K : Type*} [Field K] (f P : SymFunc K) :
    weightedDeg (perpOp f P) ≤ weightedDeg P := by
  unfold weightedDeg
  apply Finset.sup_le
  intro m hm
  unfold perpOp at hm
  rw [LinearMap.sum_apply] at hm
  have hmem : ∃ m₀ ∈ f.support, m ∈ (f.coeff m₀ • monomPerp m₀ P).support := by
    by_contra hall
    push_neg at hall
    have h0 : (∑ m₀ ∈ f.support, (f.coeff m₀ • monomPerp m₀) P).coeff m = 0 := by
      rw [MvPolynomial.coeff_sum]
      apply Finset.sum_eq_zero
      intro m₀ hm₀
      have := hall m₀ hm₀
      rw [MvPolynomial.mem_support_iff, not_not] at this
      exact this
    exact (MvPolynomial.mem_support_iff.mp hm) h0
  obtain ⟨m₀, _, hm'⟩ := hmem
  have hm'' : m ∈ (monomPerp m₀ P).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul] at hm'
    exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm')
  obtain ⟨m', hm'P, hdeg⟩ := monomPerp_support_deg m₀ P m hm''
  have hle : monomDeg m' ≤ P.support.sup monomDeg := Finset.le_sup (f := monomDeg) hm'P
  omega

private lemma Sop_eq_sum_Cop {K : Type*} [Field K] [CharZero K]
    (q : K) (hq : q ≠ 0) (m : ℤ) (P : SymFunc K) :
    Sop m P = ((-q) ^ (m - 1)) • ∑ᶠ i : ℕ, Cop q (m + (i : ℤ)) (perpOp (eSym K i) P) := by
  let R := weightedDeg P
  have hfin : ∑ᶠ i : ℕ, Cop q (m + (i : ℤ)) (perpOp (eSym K i) P) =
      ∑ i ∈ Finset.range (R + 1), Cop q (m + (i : ℤ)) (perpOp (eSym K i) P) := by
    apply finsum_eq_sum_of_support_subset
    intro i hi
    simp only [Function.mem_support, ne_eq] at hi
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    push_neg at hge
    apply hi
    rw [perpOp_eSym_zero_of_gt (by omega), Cop_zero_P]
  rw [hfin, Sop_eq_sum m P R le_rfl]
  have hexp : ((-q) ^ (m - 1)) • ∑ i ∈ Finset.range (R + 1), Cop q (m + (i : ℤ)) (perpOp (eSym K i) P) =
      ∑ i ∈ Finset.range (R + 1), ∑ r ∈ Finset.range (R + 1), ∑ j ∈ Finset.range (r + 1),
        (((-1 : K) ^ (i + (r - j)) * q⁻¹ ^ (i + j))) •
          (hSymZ K (m + (i : ℤ) + (r : ℤ)) *
            perpOp (hSym K j) (perpOp (eSym K (r - j)) (perpOp (eSym K i) P))) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Cop_eq_sum q (m + (i : ℤ)) (perpOp (eSym K i) P) R (weightedDeg_perpOp_le _ P)]
    rw [smul_smul]
    have hqfac : (-q) ^ (m - 1) * (-q⁻¹) ^ (m + (i : ℤ) - 1) = (-q⁻¹) ^ i := by
      have h1 : m + (i : ℤ) - 1 = (m - 1) + (i : ℤ) := by ring
      rw [h1, zpow_add₀ (neg_ne_zero.mpr (inv_ne_zero hq)), ← mul_assoc,
          ← mul_zpow, zpow_natCast]
      have hmul : (-q) * (-q⁻¹) = 1 := by
        rw [neg_mul_neg, mul_inv_cancel₀ hq]
      rw [hmul, one_zpow, one_mul]
    rw [hqfac, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [pleth1m_hSym_expand, perpOp_sum, LinearMap.sum_apply, Finset.mul_sum,
        Finset.smul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [perpOp_smul, perpOp_mul, LinearMap.smul_apply, LinearMap.comp_apply,
        mul_smul_comm, smul_smul, smul_smul]
    congr 1
    rw [neg_pow q⁻¹ i, neg_pow q (r - j)]
    have hqpow : q⁻¹ ^ i * q⁻¹ ^ r * q ^ (r - j) = q⁻¹ ^ (i + j) := by
      have hr : q⁻¹ ^ r = q⁻¹ ^ j * q⁻¹ ^ (r - j) := by
        rw [← pow_add, Nat.add_sub_of_le hjr]
      rw [hr, pow_add q⁻¹ i j]
      have hcancel : q⁻¹ ^ (r - j) * q ^ (r - j) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hq, one_pow]
      calc q⁻¹ ^ i * (q⁻¹ ^ j * q⁻¹ ^ (r - j)) * q ^ (r - j)
          = (q⁻¹ ^ i * q⁻¹ ^ j) * (q⁻¹ ^ (r - j) * q ^ (r - j)) := by ring
        _ = q⁻¹ ^ i * q⁻¹ ^ j := by rw [hcancel, mul_one]
    calc (-1 : K) ^ i * q⁻¹ ^ i * q⁻¹ ^ r * ((-1 : K) ^ (r - j) * q ^ (r - j))
        = ((-1 : K) ^ i * (-1 : K) ^ (r - j)) * (q⁻¹ ^ i * q⁻¹ ^ r * q ^ (r - j)) := by ring
      _ = (-1 : K) ^ (i + (r - j)) * q⁻¹ ^ (i + j) := by rw [← pow_add, hqpow]
  rw [hexp]
  have hexp2 : ∑ i ∈ Finset.range (R + 1), ∑ r ∈ Finset.range (R + 1), ∑ j ∈ Finset.range (r + 1),
      (((-1 : K) ^ (i + (r - j)) * q⁻¹ ^ (i + j))) •
        (hSymZ K (m + (i : ℤ) + (r : ℤ)) *
          perpOp (hSym K j) (perpOp (eSym K (r - j)) (perpOp (eSym K i) P))) =
    ∑ u ∈ Finset.range (R + 1), ∑ i ∈ Finset.range (R + 1), ∑ j ∈ Finset.range (R + 1),
      (((-1 : K) ^ (i + u) * q⁻¹ ^ (i + j))) •
        (hSymZ K (m + (i : ℤ) + (j : ℤ) + (u : ℤ)) *
          perpOp (hSym K j) (perpOp (eSym K i) (perpOp (eSym K u) P))) := by
    have h1 : ∀ i ∈ Finset.range (R + 1),
        ∑ r ∈ Finset.range (R + 1), ∑ j ∈ Finset.range (r + 1),
          (((-1 : K) ^ (i + (r - j)) * q⁻¹ ^ (i + j))) •
            (hSymZ K (m + (i : ℤ) + (r : ℤ)) *
              perpOp (hSym K j) (perpOp (eSym K (r - j)) (perpOp (eSym K i) P))) =
        ∑ r ∈ Finset.range (R + 1), ∑ j ∈ Finset.range (r + 1),
          (((-1 : K) ^ (i + (r - j)) * q⁻¹ ^ (i + j))) •
            (hSymZ K (m + (i : ℤ) + (j : ℤ) + ((r - j : ℕ) : ℤ)) *
              perpOp (hSym K j) (perpOp (eSym K (r - j)) (perpOp (eSym K i) P))) := by
      intro i _
      apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro j hj
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have heq : m + (i : ℤ) + (j : ℤ) + ((r - j : ℕ) : ℤ) = m + (i : ℤ) + (r : ℤ) := by omega
      rw [heq]
    rw [Finset.sum_congr rfl h1]
    have h2 : ∑ i ∈ Finset.range (R + 1), ∑ r ∈ Finset.range (R + 1), ∑ j ∈ Finset.range (r + 1),
        (((-1 : K) ^ (i + (r - j)) * q⁻¹ ^ (i + j))) •
          (hSymZ K (m + (i : ℤ) + (j : ℤ) + ((r - j : ℕ) : ℤ)) *
            perpOp (hSym K j) (perpOp (eSym K (r - j)) (perpOp (eSym K i) P))) =
      ∑ i ∈ Finset.range (R + 1), ∑ j ∈ Finset.range (R + 1), ∑ u ∈ Finset.range (R + 1),
        (((-1 : K) ^ (i + u) * q⁻¹ ^ (i + j))) •
          (hSymZ K (m + (i : ℤ) + (j : ℤ) + (u : ℤ)) *
            perpOp (hSym K j) (perpOp (eSym K i) (perpOp (eSym K u) P))) := by
      apply Finset.sum_congr rfl; intro i _
      rw [sum_double_swap R (fun j u =>
        (((-1 : K) ^ (i + u) * q⁻¹ ^ (i + j))) •
          (hSymZ K (m + (i : ℤ) + (j : ℤ) + (u : ℤ)) *
            perpOp (hSym K j) (perpOp (eSym K u) (perpOp (eSym K i) P))))]
      apply Finset.sum_congr rfl; intro j hj
      have hjR : j ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Finset.sum_subset (Finset.range_mono (by omega : R - j + 1 ≤ R + 1))]
      · apply Finset.sum_congr rfl; intro u _
        rw [perpOp_comm (eSym K u) (eSym K i)]
      · intro u _ hnot
        simp only [Finset.mem_range, not_lt] at hnot
        have hgt : weightedDeg P < j + u := by omega
        have h0 : perpOp (hSym K j) (perpOp (eSym K u) (perpOp (eSym K i) P)) = 0 := by
          rw [← LinearMap.comp_apply, ← perpOp_mul, perpOp_comm]
          rw [perpOp_eq_zero_of_homDeg_gt (homDeg_mul (homDeg_hSym j) (homDeg_eSym u)) hgt, map_zero]
        rw [h0, mul_zero, smul_zero]
    rw [h2]
    have hswap : ∀ i ∈ Finset.range (R + 1),
        ∑ j ∈ Finset.range (R + 1), ∑ u ∈ Finset.range (R + 1),
          (((-1 : K) ^ (i + u) * q⁻¹ ^ (i + j))) •
            (hSymZ K (m + (i : ℤ) + (j : ℤ) + (u : ℤ)) *
              perpOp (hSym K j) (perpOp (eSym K i) (perpOp (eSym K u) P))) =
        ∑ u ∈ Finset.range (R + 1), ∑ j ∈ Finset.range (R + 1),
          (((-1 : K) ^ (i + u) * q⁻¹ ^ (i + j))) •
            (hSymZ K (m + (i : ℤ) + (j : ℤ) + (u : ℤ)) *
              perpOp (hSym K j) (perpOp (eSym K i) (perpOp (eSym K u) P))) :=
      fun _ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
  rw [hexp2]
  apply Finset.sum_congr rfl
  intro u _
  have hdiag : ∑ i ∈ Finset.range (R + 1), ∑ j ∈ Finset.range (R + 1),
      (((-1 : K) ^ (i + u) * q⁻¹ ^ (i + j))) •
        (hSymZ K (m + (i : ℤ) + (j : ℤ) + (u : ℤ)) *
          perpOp (hSym K j) (perpOp (eSym K i) (perpOp (eSym K u) P))) =
    ∑ d ∈ Finset.range (R + 1),
      ((-1 : K) ^ (d + u) * q⁻¹ ^ d) •
        (hSymZ K (m + (d : ℤ) + (u : ℤ)) *
          perpOp (∑ j ∈ Finset.range (d + 1), ((-1 : K) ^ j) • (hSym K j * eSym K (d - j)))
            (perpOp (eSym K u) P)) := by
    symm
    have hstep1 : ∑ d ∈ Finset.range (R + 1),
        ((-1 : K) ^ (d + u) * q⁻¹ ^ d) •
          (hSymZ K (m + (d : ℤ) + (u : ℤ)) *
            perpOp (∑ j ∈ Finset.range (d + 1), ((-1 : K) ^ j) • (hSym K j * eSym K (d - j)))
              (perpOp (eSym K u) P)) =
      ∑ d ∈ Finset.range (R + 1), ∑ j ∈ Finset.range (d + 1),
        (((-1 : K) ^ ((d - j) + u) * q⁻¹ ^ ((d - j) + j))) •
          (hSymZ K (m + ((d - j : ℕ) : ℤ) + (j : ℤ) + (u : ℤ)) *
            perpOp (hSym K j) (perpOp (eSym K (d - j)) (perpOp (eSym K u) P))) := by
      apply Finset.sum_congr rfl; intro d _
      rw [perpOp_sum, LinearMap.sum_apply, Finset.mul_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl; intro j hj
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [perpOp_smul, perpOp_mul, LinearMap.smul_apply, LinearMap.comp_apply,
          mul_smul_comm, smul_smul]
      have hsum_nat : (d - j) + j = d := Nat.sub_add_cancel hjd
      have hsum_dj : m + ((d - j : ℕ) : ℤ) + (j : ℤ) + (u : ℤ) = m + (d : ℤ) + (u : ℤ) := by omega
      have hsign : (-1 : K) ^ (d + u) * (-1 : K) ^ j = (-1 : K) ^ ((d - j) + u) := by
        rw [← pow_add]
        have hev : d + u + j = (d - j + u) + 2 * j := by omega
        rw [hev, pow_add, pow_mul]; norm_num
      rw [hsum_nat, hsum_dj]
      congr 1
      calc (-1 : K) ^ (d + u) * q⁻¹ ^ d * (-1 : K) ^ j
          = ((-1 : K) ^ (d + u) * (-1 : K) ^ j) * q⁻¹ ^ d := by ring
        _ = (-1 : K) ^ (d - j + u) * q⁻¹ ^ d := by rw [hsign]
    rw [hstep1, sum_double_swap R (fun j i =>
      (((-1 : K) ^ (i + u) * q⁻¹ ^ (i + j))) •
        (hSymZ K (m + (i : ℤ) + (j : ℤ) + (u : ℤ)) *
          perpOp (hSym K j) (perpOp (eSym K i) (perpOp (eSym K u) P))))]
    rw [Finset.sum_comm (s := Finset.range (R + 1)) (t := Finset.range (R + 1))]
    apply Finset.sum_congr rfl; intro j hj
    have hjR : j ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    apply Finset.sum_subset (Finset.range_mono (by omega : R - j + 1 ≤ R + 1))
    intro i _ hnot
    simp only [Finset.mem_range, not_lt] at hnot
    have hgt : weightedDeg P < j + i := by omega
    have h0 : perpOp (hSym K j) (perpOp (eSym K i) (perpOp (eSym K u) P)) = 0 := by
      rw [← LinearMap.comp_apply, ← perpOp_mul, perpOp_comm]
      rw [perpOp_eq_zero_of_homDeg_gt (homDeg_mul (homDeg_hSym j) (homDeg_eSym i)) hgt, map_zero]
    rw [h0, mul_zero, smul_zero]
  rw [hdiag]
  rw [Finset.sum_eq_single 0]
  · rw [sum_hSym_eSym_alt]
    simp [perpOp_one_apply]
  · intro d _ hd0
    rw [sum_hSym_eSym_alt, if_neg hd0, perpOp_zero, LinearMap.zero_apply, mul_zero, smul_zero]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos R))

theorem prove_claim_4 : claim_4 :=
  fun m P => Sop_eq_sum_Cop qVal qVal_ne_zero m P


-- ============================================================================
-- Block B: Compositions, Hook Schur, E_{n,k}, and Claims 5, 6, 8
-- ============================================================================

private lemma mem_compositions_iff (n : ℕ) (α : List ℕ) :
    α ∈ compositions n ↔ IsComp n α := by
  induction n using Nat.strong_induction_on generalizing α with
  | ind n ih =>
    cases n with
    | zero =>
      simp only [compositions, compositionsList, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.notMem_empty, or_false, IsComp]
      constructor
      · rintro rfl; simp
      · rintro ⟨hpos, hsum⟩
        cases α with
        | nil => rfl
        | cons a t =>
          have ha : 1 ≤ a := hpos a (by simp)
          simp only [List.sum_cons] at hsum
          omega
    | succ m =>
      simp only [compositions, compositionsList, List.mem_toFinset, List.mem_flatMap,
        List.mem_range, List.mem_map]
      constructor
      · rintro ⟨j, hj, rest, hrest, rfl⟩
        have hrest' : rest ∈ compositions (m - j) := by
          simp only [compositions, List.mem_toFinset]; exact hrest
        have hcomp := (ih (m - j) (by omega) rest).mp hrest'
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact hcomp.1 x hx'
        · simp only [List.sum_cons, hcomp.2]
          omega
      · rintro ⟨hpos, hsum⟩
        cases α with
        | nil => simp at hsum
        | cons a rest =>
          have ha : 1 ≤ a := hpos a (by simp)
          simp only [List.sum_cons] at hsum
          refine ⟨a - 1, by omega, rest, ?_, by congr 1; omega⟩
          have hcomp : IsComp (m - (a - 1)) rest :=
            ⟨fun x hx => hpos x (List.mem_cons_of_mem a hx), by omega⟩
          have hmem := (ih (m - (a - 1)) (by omega) rest).mpr hcomp
          simp only [compositions, List.mem_toFinset] at hmem
          exact hmem

private lemma compositions_zero : compositions 0 = {[]} := by
  ext α
  rw [mem_compositions_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hpos, hsum⟩
    cases α with
    | nil => rfl
    | cons a t =>
      have := hpos a (by simp)
      simp only [List.sum_cons] at hsum
      omega
  · rintro rfl; exact ⟨by simp, by simp⟩

private lemma compositions_succ_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : List ℕ → M) :
    ∑ α ∈ compositions (n + 1), f α =
      ∑ j ∈ Finset.range (n + 1), ∑ rest ∈ compositions (n - j), f ((j + 1) :: rest) := by
  rw [Finset.sum_sigma']
  symm
  apply Finset.sum_bij (fun p _ => (p.1 + 1) :: p.2)
  · intro p hp
    rw [Finset.mem_sigma] at hp
    rw [mem_compositions_iff] at hp ⊢
    have hj : p.1 < n + 1 := Finset.mem_range.mp hp.1
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact hp.2.1 x hx'
    · simp only [List.sum_cons, hp.2.2]; omega
  · intro p₁ _ p₂ _ h
    rcases p₁ with ⟨j₁, r₁⟩
    rcases p₂ with ⟨j₂, r₂⟩
    simp only [List.cons.injEq] at h
    have hj : j₁ = j₂ := by omega
    subst hj
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
    exact h.2
  · intro α hα
    rw [mem_compositions_iff] at hα
    cases α with
    | nil => simp [IsComp] at hα
    | cons a rest =>
      have ha : 1 ≤ a := hα.1 a (by simp)
      have hsum : a + rest.sum = n + 1 := by simpa [List.sum_cons] using hα.2
      refine ⟨⟨a - 1, rest⟩, ?_, by dsimp only; congr 1; omega⟩
      rw [Finset.mem_sigma, Finset.mem_range, mem_compositions_iff]
      dsimp only
      exact ⟨by omega, fun x hx => hα.1 x (List.mem_cons_of_mem a hx), by omega⟩
  · intro _ _; rfl

private lemma CComp_nil {K : Type*} [Field K] (q : K) : CComp q [] = (1 : SymFunc K) := rfl

private lemma CComp_cons {K : Type*} [Field K] (q : K) (a : ℕ) (α : List ℕ) :
    CComp q (a :: α) = Cop q (a : ℤ) (CComp q α) := rfl

private lemma Cop_sum {K ι : Type*} [Field K] (q : K) (m : ℤ)
    (s : Finset ι) (f : ι → SymFunc K) :
    Cop q m (∑ i ∈ s, f i) = ∑ i ∈ s, Cop q m (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [Cop_zero_P]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Cop_add, ih]

private lemma weightedDeg_le_of_homDeg {K : Type*} [Field K] {d : ℕ} {f : SymFunc K}
    (hf : f ∈ homDeg K d) : weightedDeg f ≤ d := by
  unfold weightedDeg
  apply Finset.sup_le
  intro m hm
  exact le_of_eq (hf m hm)

private lemma plethScalar_one_hSym {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    plethScalar (fun _ : ℕ+ => (1 : K)) (hSym K n) = 1 := by
  have hfn : (fun _ : ℕ+ => (1 : K)) = (fun r : ℕ+ => (1 : K) - (0 : K) ^ (r : ℕ)) := by
    funext r
    rw [zero_pow (PNat.ne_zero r), sub_zero]
  rw [hfn, plethScalar_one_sub_hSym]
  split_ifs <;> ring

private lemma perpOp_hSym_hSym {K : Type*} [Field K] [CharZero K] (i k : ℕ) :
    perpOp (hSym K i) (hSym K k) = if i ≤ k then hSym K (k - i) else 0 := by
  have h := perpOp_pleth_hSym_pleth_hSym (K := K) (fun _ => 1) (fun _ => 1) k i
  simp only [plethMap_one, mul_one, plethScalar_one_hSym, one_smul] at h
  exact h

private lemma perpOp_eSym_eSym {K : Type*} [Field K] [CharZero K] (i k : ℕ) :
    perpOp (eSym K i) (eSym K k) = if i ≤ k then eSym K (k - i) else 0 := by
  rw [← omega_hSym (K := K) i, ← omega_hSym (K := K) k, ← omega_perpOp_omega, omega_invol,
      perpOp_hSym_hSym]
  split_ifs
  · exact omega_hSym (k - i)
  · exact map_zero (omega K)

private lemma Sop_eSym {K : Type*} [Field K] [CharZero K] (m : ℤ) (k : ℕ) :
    Sop m (eSym K k) =
      ∑ r ∈ Finset.range (k + 1), ((-1 : K) ^ r) • (hSymZ K (m + (r : ℤ)) * eSym K (k - r)) := by
  rw [Sop_eq_sum m (eSym K k) k (weightedDeg_le_of_homDeg (homDeg_eSym k))]
  apply Finset.sum_congr rfl
  intro r hr
  have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [perpOp_eSym_eSym, ite_eq_left_iff.mpr (fun h => absurd hrk h)]

private lemma Sop_one_eSym {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    Sop 1 (eSym K k) = eSym K (k + 1) := by
  rw [Sop_eSym]
  have halt := sum_hSym_eSym_alt (K := K) (k + 1)
  rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero k)), Finset.sum_range_succ'] at halt
  have hh0 : hSym K 0 = 1 := by simp [hSym]
  simp only [pow_zero, one_smul, hh0, one_mul, Nat.sub_zero] at halt
  have hneg : ∑ r ∈ Finset.range (k + 1),
      ((-1 : K) ^ (r + 1)) • (hSym K (r + 1) * eSym K (k + 1 - (r + 1))) =
    - ∑ r ∈ Finset.range (k + 1), ((-1 : K) ^ r) • (hSymZ K (1 + (r : ℤ)) * eSym K (k - r)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro r _
    have hpos : (0 : ℤ) ≤ 1 + (r : ℤ) := by omega
    have hto : (1 + (r : ℤ)).toNat = r + 1 := by omega
    rw [hSymZ, ite_eq_left_iff.mpr (fun h => absurd hpos h), hto, Nat.add_sub_add_right,
        pow_succ, ← neg_smul]
    congr 1; ring
  rw [hneg] at halt
  exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact halt)).symm

private lemma eSym_eq_sum_CComp_strong {K : Type*} [Field K] [CharZero K]
    (q : K) (hq : q ≠ 0) (n : ℕ) :
    eSym K n = ∑ α ∈ compositions n, CComp q α := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [compositions_zero, Finset.sum_singleton, CComp_nil, eSym]
    | succ m =>
      rw [← Sop_one_eSym, Sop_eq_sum_Cop q hq 1 (eSym K m)]
      have hfin : ∑ᶠ i : ℕ, Cop q (1 + (i : ℤ)) (perpOp (eSym K i) (eSym K m)) =
          ∑ i ∈ Finset.range (m + 1), Cop q (((i + 1 : ℕ) : ℤ)) (eSym K (m - i)) := by
        rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (m + 1))]
        · apply Finset.sum_congr rfl
          intro i hi
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have h1 : (1 : ℤ) + (i : ℤ) = ((i + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [h1, perpOp_eSym_eSym, ite_eq_left_iff.mpr (fun h => absurd him h)]
        · intro i hi
          simp only [Function.mem_support, ne_eq] at hi
          simp only [Finset.mem_coe, Finset.mem_range]
          by_contra hge
          have hnot : ¬ i ≤ m := by omega
          apply hi
          rw [perpOp_eSym_eSym, ite_eq_right_iff.mpr (fun h => absurd h hnot), Cop_zero_P]
      rw [hfin, sub_self, zpow_zero, one_smul, compositions_succ_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [ih (m - i) (by omega), Cop_sum]
      apply Finset.sum_congr rfl
      intro rest _
      rfl

theorem prove_claim_5 : claim_5 :=
  fun n => eSym_eq_sum_CComp_strong qVal qVal_ne_zero n

-- Hook Schur functions and Proposition 5.3 (Claim 6)

private noncomputable def jtColMat (K : Type*) [Field K] (r : ℕ) :
    Matrix (Fin r) (Fin r) (SymFunc K) :=
  fun i j => hSymZ K (1 - (i.1 : ℤ) + (j.1 : ℤ))

private noncomputable def jtShiftMat (K : Type*) [Field K] (j r : ℕ) :
    Matrix (Fin (j + r)) (Fin (j + r)) (SymFunc K) :=
  fun a b => hSymZ K ((if b.1 < j then (b.1 : ℤ) else (b.1 : ℤ) + 1) - (a.1 : ℤ))

private noncomputable def jtHookMat (K : Type*) [Field K] (d : ℤ) (k : ℕ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) (SymFunc K) :=
  fun i j =>
    if i.1 = 0 then hSymZ K (d + (j.1 : ℤ))
    else hSymZ K (1 - (i.1 : ℤ) + (j.1 : ℤ))

private lemma det_jtShiftMat {K : Type*} [Field K] (j r : ℕ) :
    (jtShiftMat K j r).det = (jtColMat K r).det := by
  induction j with
  | zero =>
    have heq : Matrix.reindex (finCongr (Nat.zero_add r)) (finCongr (Nat.zero_add r))
        (jtShiftMat K 0 r) = jtColMat K r := by
      ext a b
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, jtShiftMat, jtColMat,
        finCongr_symm, finCongr_apply, Fin.val_cast, Nat.not_lt_zero, ↓reduceIte]
      congr 1; ring
    rw [← heq, Matrix.det_reindex_self]
  | succ j' ih =>
    have hcast : j' + 1 + r = (j' + r) + 1 := by omega
    let M : Matrix (Fin ((j' + r) + 1)) (Fin ((j' + r) + 1)) (SymFunc K) :=
      Matrix.reindex (finCongr hcast) (finCongr hcast) (jtShiftMat K (j' + 1) r)
    have hdet : (jtShiftMat K (j' + 1) r).det = M.det := by
      symm
      exact Matrix.det_reindex_self (finCongr hcast) (jtShiftMat K (j' + 1) r)
    rw [hdet, Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single (0 : Fin ((j' + r) + 1))]
    · simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
      have h00 : M 0 0 = 1 := by
        simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, jtShiftMat,
          finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_zero,
          Nat.succ_pos, ↓reduceIte, sub_self, hSymZ, le_refl, Int.toNat_zero, hSym]
      have hsub : M.submatrix Fin.succ Fin.succ = jtShiftMat K j' r := by
        ext a b
        simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, jtShiftMat,
          finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_succ]
        by_cases hb : b.1 < j'
        · have hb' : b.1 + 1 < j' + 1 := by omega
          rw [ite_eq_left_iff.mpr (fun h => absurd hb' h),
              ite_eq_left_iff.mpr (fun h => absurd hb h)]
          congr 1; push_cast; ring
        · have hb' : ¬ b.1 + 1 < j' + 1 := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hb'),
              ite_eq_right_iff.mpr (fun h => absurd h hb)]
          congr 1; push_cast; ring
      rw [h00, one_mul, hsub, ih]
    · intro i _ hi0
      have hpos : 0 < i.1 := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))
      have hi_zero : M i 0 = 0 := by
        simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, jtShiftMat,
          finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_zero,
          Nat.succ_pos, ↓reduceIte, Nat.cast_zero, zero_sub]
        have hneg : ¬ (0 : ℤ) ≤ -(i.1 : ℤ) := by omega
        rw [hSymZ, ite_eq_right_iff.mpr (fun h => absurd h hneg)]
      rw [hi_zero, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma det_jtHookMat_eq {K : Type*} [Field K] (d : ℤ) (k : ℕ) :
    (jtHookMat K d k).det =
      ∑ j ∈ Finset.range (k + 1), ((-1 : K) ^ j) • (hSymZ K (d + (j : ℤ)) * (jtColMat K (k - j)).det) := by
  rw [Matrix.det_succ_row_zero]
  symm
  apply Finset.sum_bij (fun (j : ℕ) hj => (⟨j, Finset.mem_range.mp hj⟩ : Fin (k + 1)))
  · intro _ _; exact Finset.mem_univ _
  · intro j₁ _ j₂ _ h; exact congrArg Fin.val h
  · intro b _; exact ⟨b.1, Finset.mem_range.mpr b.2, Fin.ext rfl⟩
  · intro j hj
    have hjk : j < k + 1 := Finset.mem_range.mp hj
    have h0j : jtHookMat K d k 0 ⟨j, hjk⟩ = hSymZ K (d + (j : ℤ)) := by
      simp [jtHookMat]
    have hcast : j + (k - j) = k := by omega
    have hminor : ((jtHookMat K d k).submatrix Fin.succ (Fin.succAbove ⟨j, hjk⟩)).det =
        (jtColMat K (k - j)).det := by
      rw [← det_jtShiftMat (K := K) j (k - j)]
      have heq : Matrix.reindex (finCongr hcast.symm) (finCongr hcast.symm)
          ((jtHookMat K d k).submatrix Fin.succ (Fin.succAbove ⟨j, hjk⟩)) = jtShiftMat K j (k - j) := by
        ext a b
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, jtHookMat, jtShiftMat,
          finCongr_symm, finCongr_apply, Fin.val_succ, Fin.val_cast, Nat.succ_ne_zero, ↓reduceIte]
        have hsucc : (Fin.succAbove ⟨j, hjk⟩ (Fin.cast hcast b)).1 =
            if b.1 < j then b.1 else b.1 + 1 := by
          by_cases hb : b.1 < j
          · simp [Fin.succAbove, Fin.lt_def, hb]
          · simp [Fin.succAbove, Fin.lt_def, hb]
        rw [hsucc]
        split_ifs <;> (congr 1; push_cast; ring)
      rw [← heq, Matrix.det_reindex_self]
    rw [h0j, hminor, mul_assoc]
    symm
    rw [Algebra.smul_def, map_pow, map_neg, map_one]

private lemma det_jtColMat {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    (jtColMat K k).det = eSym K k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      simp [eSym]
    | succ m =>
      have heq : jtColMat K (m + 1) = jtHookMat K 1 m := by
        ext i j
        simp only [jtColMat, jtHookMat]
        split_ifs with hi
        · simp [hi]
        · rfl
      rw [heq, det_jtHookMat_eq, ← Sop_one_eSym, Sop_eSym]
      apply Finset.sum_congr rfl
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [ih (m - j) (by omega)]

private lemma schur_hookPart_eq_Sop {K : Type*} [Field K] [CharZero K] (n k : ℕ) :
    schur K (hookPart n k) = Sop ((n - k : ℕ) : ℤ) (eSym K k) := by
  unfold schur hookPart
  have hlen : ((n - k) :: List.replicate k 1).length = k + 1 := by simp
  let A : Matrix (Fin ((n - k) :: List.replicate k 1).length)
      (Fin ((n - k) :: List.replicate k 1).length) (SymFunc K) :=
    fun i j => hSymZ K ((((n - k) :: List.replicate k 1)[i] : ℤ) - (i.1 : ℤ) + (j.1 : ℤ))
  have hmat : Matrix.reindex (finCongr hlen) (finCongr hlen) A =
      jtHookMat K ((n - k : ℕ) : ℤ) k := by
    apply Matrix.ext
    intro i j
    change hSymZ K ((((n - k) :: List.replicate k 1)[(finCongr hlen).symm i] : ℤ) -
        (((finCongr hlen).symm i).1 : ℤ) + (((finCongr hlen).symm j).1 : ℤ)) =
      if i.1 = 0 then hSymZ K (((n - k : ℕ) : ℤ) + (j.1 : ℤ))
      else hSymZ K (1 - (i.1 : ℤ) + (j.1 : ℤ))
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast]
    cases h : i.1 with
    | zero =>
      simp only [↓reduceIte, Nat.cast_zero, sub_zero]
      congr 1
      have hget : ((n - k) :: List.replicate k 1)[Fin.cast hlen.symm i] = n - k := by
        simp [Fin.getElem_fin, h]
      rw [hget]
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hr : r < k := by have := i.2; omega
      have hget : ((n - k) :: List.replicate k 1)[Fin.cast hlen.symm i] = 1 := by
        simp [Fin.getElem_fin, h, hr]
      rw [hget]
      simp
  change A.det = Sop ((n - k : ℕ) : ℤ) (eSym K k)
  rw [← Matrix.det_reindex_self (finCongr hlen) A, hmat, det_jtHookMat_eq, Sop_eSym]
  apply Finset.sum_congr rfl
  intro j _
  rw [det_jtColMat]

theorem prove_claim_6 : claim_6 := by
  intro n k hkn
  rw [schur_hookPart_eq_Sop, Sop_eq_sum_Cop qVal qVal_ne_zero ((n - k : ℕ) : ℤ) (eSym QT k)]
  have hexp : (((n - k : ℕ) : ℤ) - 1) = ((n - k - 1 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_natCast]
  apply congrArg (((-qVal) ^ (n - k - 1)) • ·)
  have hfin : ∑ᶠ i : ℕ, Cop qVal (((n - k : ℕ) : ℤ) + (i : ℤ)) (perpOp (eSym QT i) (eSym QT k)) =
      ∑ i ∈ Finset.range (k + 1), Cop qVal (((n - k + i : ℕ) : ℤ)) (eSym QT (k - i)) := by
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (k + 1))]
    · apply Finset.sum_congr rfl
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hcast : ((n - k : ℕ) : ℤ) + (i : ℤ) = ((n - k + i : ℕ) : ℤ) := by push_cast; ring
      rw [hcast, perpOp_eSym_eSym, ite_eq_left_iff.mpr (fun h => absurd hik h)]
    · intro i hi
      simp only [Function.mem_support, ne_eq] at hi
      simp only [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      have hnot : ¬ i ≤ k := by omega
      apply hi
      rw [perpOp_eSym_eSym, ite_eq_right_iff.mpr (fun h => absurd h hnot), Cop_zero_P]
  rw [hfin]
  have hsum : ∑ i ∈ Finset.range (k + 1), Cop qVal (((n - k + i : ℕ) : ℤ)) (eSym QT (k - i)) =
      ∑ i ∈ Finset.range (k + 1), ∑ rest ∈ compositions (k - i), CComp qVal ((n - k + i) :: rest) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [eSym_eq_sum_CComp_strong qVal qVal_ne_zero (k - i), Cop_sum]
    rfl
  rw [hsum, Finset.sum_sigma']
  apply Finset.sum_bij (fun p _ => (n - k + p.1) :: p.2)
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_range, mem_compositions_iff] at hp
    rw [Finset.mem_filter, mem_compositions_iff]
    refine ⟨⟨?_, ?_⟩, by simp⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact hp.2.1 x hx'
    · simp only [List.sum_cons, hp.2.2]; omega
  · intro p₁ _ p₂ _ h
    rcases p₁ with ⟨i₁, r₁⟩
    rcases p₂ with ⟨i₂, r₂⟩
    simp only [List.cons.injEq] at h
    have hi : i₁ = i₂ := by omega
    subst hi
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
    exact h.2
  · intro α hα
    rw [Finset.mem_filter, mem_compositions_iff] at hα
    cases α with
    | nil =>
      simp [IsComp] at hα
      omega
    | cons a rest =>
      have ha : n - k ≤ a := by simpa using hα.2
      have hsum' : a + rest.sum = n := by simpa [List.sum_cons] using hα.1.2
      refine ⟨⟨a - (n - k), rest⟩, ?_, by dsimp only; congr 1; omega⟩
      rw [Finset.mem_sigma, Finset.mem_range, mem_compositions_iff]
      dsimp only
      exact ⟨by omega, fun x hx => hα.1.1 x (List.mem_cons_of_mem a hx), by omega⟩
  · intro _ _; rfl

-- Elementary q-difference proof of Corollary 5.5 (Claim 8)

private lemma qPochPoly_coeff_eq_zero_of_gt {K : Type*} [CommRing K] (q : K) (k d : ℕ)
    (h : k < d) : (qPochPoly q k).coeff d = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have hdeg : (qPochPoly q k).natDegree ≤ k := by
    unfold qPochPoly
    calc (∏ j ∈ Finset.range k, (1 - Polynomial.C (q ^ j) * Polynomial.X)).natDegree
        ≤ ∑ j ∈ Finset.range k, (1 - Polynomial.C (q ^ j) * Polynomial.X).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _j ∈ Finset.range k, 1 := by
          apply Finset.sum_le_sum
          intro j _
          exact le_trans (Polynomial.natDegree_sub_le _ _)
            (max_le (by simp) (le_trans (Polynomial.natDegree_mul_le)
              (by rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le)))
      _ = k := by simp
  omega

private lemma qPochPoly_coeff_self {K : Type*} [CommRing K] (q : K) (k : ℕ) :
    (qPochPoly q k).coeff k = (-1 : K) ^ k * ∏ j ∈ Finset.range k, q ^ j := by
  induction k with
  | zero => simp [qPochPoly]
  | succ m ih =>
    have hprod : qPochPoly q (m + 1) =
        qPochPoly q m * (1 - Polynomial.C (q ^ m) * Polynomial.X) := by
      unfold qPochPoly
      exact Finset.prod_range_succ _ m
    rw [hprod, mul_sub, mul_one, Polynomial.coeff_sub,
        qPochPoly_coeff_eq_zero_of_gt q m (m + 1) (Nat.lt_succ_self m), zero_sub,
        ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, ih,
        Finset.prod_range_succ, pow_succ]
    ring

private lemma IsEnkSeq_unique (n : ℕ) (E₁ E₂ : ℕ → SymFunc QT)
    (h1 : IsEnkSeq qVal n E₁) (h2 : IsEnkSeq qVal n E₂) : E₁ = E₂ := by
  funext k
  have hdiff : ∑ j ∈ Finset.range (n + 1),
      Polynomial.map (algebraMap QT (SymFunc QT)) ((qPoch qVal qVal j)⁻¹ • qPochPoly qVal j) *
        Polynomial.C (E₁ j - E₂ j) = 0 := by
    have heq := h1.2.symm.trans h2.2
    have hsub := sub_eq_zero.mpr heq
    rw [← Finset.sum_sub_distrib] at hsub
    rw [← hsub]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_sub]
    ring
  suffices hall : ∀ d : ℕ, ∀ j : ℕ, n + 1 - d ≤ j → E₁ j = E₂ j by
    exact hall (n + 1) k (by omega)
  intro d
  induction d with
  | zero =>
    intro j hj
    have hgt : j > n := by omega
    rw [h1.1 j hgt, h2.1 j hgt]
  | succ d' ih =>
    intro j hj
    by_cases hgt : n + 1 - d' ≤ j
    · exact ih j hgt
    · have hj_eq : j = n - d' := by omega
      subst hj_eq
      have hlt : n - d' < n + 1 := by omega
      have hcoeff := congrArg (Polynomial.lcoeff (SymFunc QT) (n - d')) hdiff
      rw [map_zero, map_sum] at hcoeff
      change ∑ i ∈ Finset.range (n + 1),
          (Polynomial.map (algebraMap QT (SymFunc QT)) ((qPoch qVal qVal i)⁻¹ • qPochPoly qVal i) *
            Polynomial.C (E₁ i - E₂ i)).coeff (n - d') = 0 at hcoeff
      have hsingle : ∑ i ∈ Finset.range (n + 1),
          (Polynomial.map (algebraMap QT (SymFunc QT)) ((qPoch qVal qVal i)⁻¹ • qPochPoly qVal i) *
            Polynomial.C (E₁ i - E₂ i)).coeff (n - d') =
        (Polynomial.map (algebraMap QT (SymFunc QT))
            ((qPoch qVal qVal (n - d'))⁻¹ • qPochPoly qVal (n - d')) *
          Polynomial.C (E₁ (n - d') - E₂ (n - d'))).coeff (n - d') := by
        apply Finset.sum_eq_single (n - d')
        · intro i _ hine
          rw [Polynomial.coeff_mul_C]
          by_cases hilt : i < n - d'
          · rw [Polynomial.coeff_map, Polynomial.coeff_smul,
                qPochPoly_coeff_eq_zero_of_gt qVal i (n - d') hilt, smul_zero, map_zero, zero_mul]
          · have hge : n + 1 - d' ≤ i := by omega
            rw [ih i hge, sub_self, mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
      rw [hsingle, Polynomial.coeff_mul_C, Polynomial.coeff_map, Polynomial.coeff_smul,
          qPochPoly_coeff_self] at hcoeff
      have hne : (qPoch qVal qVal (n - d'))⁻¹ •
          ((-1 : QT) ^ (n - d') * ∏ i ∈ Finset.range (n - d'), qVal ^ i) ≠ 0 := by
        rw [smul_eq_mul]
        apply mul_ne_zero (inv_ne_zero (qPoch_qVal_ne_zero (n - d')))
        apply mul_ne_zero (pow_ne_zero _ (by norm_num))
        rw [Finset.prod_ne_zero_iff]
        intro i _
        exact pow_ne_zero i qVal_ne_zero
      rw [← Algebra.smul_def] at hcoeff
      exact sub_eq_zero.mp ((smul_eq_zero.mp hcoeff).resolve_left hne)

private lemma eval_plethDivZ (z : QT) (f : SymFunc QT) :
    (plethDivZ qVal f).eval (MvPolynomial.C z) =
      plethMap (fun r : ℕ+ => (1 - z ^ (r : ℕ)) * (1 - qVal ^ (r : ℕ))⁻¹) f := by
  let ev : Polynomial (SymFunc QT) →ₐ[QT] SymFunc QT :=
    (Polynomial.aeval (R := SymFunc QT) (MvPolynomial.C z)).restrictScalars QT
  have hcomp : ev.comp (plethDivZ qVal) =
      plethMap (fun r : ℕ+ => (1 - z ^ (r : ℕ)) * (1 - qVal ^ (r : ℕ))⁻¹) := by
    apply MvPolynomial.algHom_ext
    intro r
    simp only [AlgHom.comp_apply, plethDivZ, plethMap, MvPolynomial.aeval_X, ev,
      AlgHom.restrictScalars_apply, Polynomial.aeval_mul, Polynomial.aeval_C,
      Polynomial.aeval_sub, Polynomial.aeval_one, Polynomial.aeval_X_pow]
    rw [← map_pow, ← map_one (MvPolynomial.C (σ := ℕ+)), ← map_sub]
    change (((1 - qVal ^ (r : ℕ))⁻¹) • pSym QT r) * MvPolynomial.C (1 - z ^ (r : ℕ)) =
      ((1 - z ^ (r : ℕ)) * (1 - qVal ^ (r : ℕ))⁻¹) • pSym QT r
    rw [mul_comm, MvPolynomial.C_mul', smul_smul]
  exact AlgHom.congr_fun hcomp f

private lemma eval_qPochPoly (z : QT) (k : ℕ) :
    (Polynomial.map (algebraMap QT (SymFunc QT)) ((qPoch qVal qVal k)⁻¹ • qPochPoly qVal k)).eval
      (MvPolynomial.C z) =
    MvPolynomial.C (qPoch z qVal k / qPoch qVal qVal k) := by
  have hmap : Polynomial.map (algebraMap QT (SymFunc QT)) ((qPoch qVal qVal k)⁻¹ • qPochPoly qVal k) =
      Polynomial.C (MvPolynomial.C (σ := ℕ+) (qPoch qVal qVal k)⁻¹) *
        ∏ j ∈ Finset.range k, (1 - Polynomial.C (MvPolynomial.C (σ := ℕ+) (qVal ^ j)) * Polynomial.X) := by
    rw [Polynomial.smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C]
    congr 1
    unfold qPochPoly
    rw [Polynomial.map_prod]
    apply Finset.prod_congr rfl
    intro j _
    simp
  rw [hmap, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hprod : ∏ j ∈ Finset.range k,
      (1 - Polynomial.C (MvPolynomial.C (σ := ℕ+) (qVal ^ j)) * Polynomial.X).eval (MvPolynomial.C (σ := ℕ+) z) =
    MvPolynomial.C (σ := ℕ+) (qPoch z qVal k) := by
    unfold qPoch
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro j _
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, ← map_mul, ← map_one (MvPolynomial.C (σ := ℕ+)),
      ← map_sub, mul_comm z]
  rw [hprod, ← map_mul, div_eq_inv_mul]

private noncomputable def EnkCand (n k : ℕ) : SymFunc QT :=
  ∑ α ∈ (compositions n).filter (fun α => α.length = k), CComp qVal α

private noncomputable def EnkPoly (n : ℕ) : Polynomial (SymFunc QT) :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.map (algebraMap QT (SymFunc QT)) ((qPoch qVal qVal k)⁻¹ • qPochPoly qVal k) *
      Polynomial.C (EnkCand n k)

private lemma length_le_sum_of_pos (α : List ℕ) (h : ∀ x ∈ α, 1 ≤ x) : α.length ≤ α.sum := by
  induction α with
  | nil => simp
  | cons a t ih =>
    have ha : 1 ≤ a := h a (by simp)
    have ht : t.length ≤ t.sum := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.length_cons, List.sum_cons]
    omega

private lemma EnkCand_zero_of_gt {n k : ℕ} (h : n < k) : EnkCand n k = 0 := by
  unfold EnkCand
  apply Finset.sum_eq_zero
  intro α hα
  rw [Finset.mem_filter, mem_compositions_iff] at hα
  have hlen : α.length ≤ α.sum := length_le_sum_of_pos α hα.1.1
  have hsum : α.sum = n := hα.1.2
  have hlenk : α.length = k := hα.2
  omega

private lemma EnkCand_succ_zero (n : ℕ) : EnkCand (n + 1) 0 = 0 := by
  unfold EnkCand
  apply Finset.sum_eq_zero
  intro α hα
  rw [Finset.mem_filter, mem_compositions_iff] at hα
  have hnil : α = [] := List.eq_nil_of_length_eq_zero hα.2
  subst hnil
  simp [IsComp] at hα

private lemma EnkCand_succ_succ (n j : ℕ) :
    EnkCand (n + 1) (j + 1) =
      ∑ m ∈ Finset.range (n + 1), Cop qVal (((m + 1 : ℕ) : ℤ)) (EnkCand (n - m) j) := by
  have hsum : ∑ m ∈ Finset.range (n + 1), Cop qVal (((m + 1 : ℕ) : ℤ)) (EnkCand (n - m) j) =
      ∑ m ∈ Finset.range (n + 1),
        ∑ rest ∈ (compositions (n - m)).filter (fun α => α.length = j),
          CComp qVal ((m + 1) :: rest) := by
    apply Finset.sum_congr rfl
    intro m _
    unfold EnkCand
    rw [Cop_sum]
    rfl
  rw [hsum, Finset.sum_sigma']
  unfold EnkCand
  symm
  apply Finset.sum_bij (fun p _ => (p.1 + 1) :: p.2)
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, mem_compositions_iff] at hp
    rw [Finset.mem_filter, mem_compositions_iff]
    refine ⟨⟨?_, ?_⟩, by simp [hp.2.2]⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact hp.2.1.1 x hx'
    · simp only [List.sum_cons, hp.2.1.2]; omega
  · intro p₁ _ p₂ _ h
    rcases p₁ with ⟨m₁, r₁⟩
    rcases p₂ with ⟨m₂, r₂⟩
    simp only [List.cons.injEq] at h
    have hm : m₁ = m₂ := by omega
    subst hm
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
    exact h.2
  · intro α hα
    rw [Finset.mem_filter, mem_compositions_iff] at hα
    cases α with
    | nil => simp at hα
    | cons a rest =>
      have ha : 1 ≤ a := hα.1.1 a (by simp)
      have hsum' : a + rest.sum = n + 1 := by simpa [List.sum_cons] using hα.1.2
      have hlen' : rest.length = j := by simpa [List.length_cons] using hα.2
      refine ⟨⟨a - 1, rest⟩, ?_, by dsimp only; congr 1; omega⟩
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, mem_compositions_iff]
      dsimp only
      exact ⟨by omega, ⟨fun x hx => hα.1.1 x (List.mem_cons_of_mem a hx), by omega⟩, hlen'⟩
  · intro _ _; rfl

private lemma qPoch_diff_step (z : QT) (j : ℕ) :
    qPoch z qVal (j + 1) / qPoch qVal qVal (j + 1) -
      qPoch (qVal * z) qVal (j + 1) / qPoch qVal qVal (j + 1) =
    (-z) * (qPoch (qVal * z) qVal j / qPoch qVal qVal j) := by
  have h1 : qPoch z qVal (j + 1) = (1 - z) * qPoch (qVal * z) qVal j := by
    unfold qPoch
    rw [Finset.prod_range_succ']
    simp only [pow_zero, mul_one, mul_comm (1 - z)]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [pow_succ']; ring
  have h2 : qPoch (qVal * z) qVal (j + 1) =
      qPoch (qVal * z) qVal j * (1 - z * qVal ^ (j + 1)) := by
    unfold qPoch
    rw [Finset.prod_range_succ, pow_succ']
    ring
  have h3 : qPoch qVal qVal (j + 1) = qPoch qVal qVal j * (1 - qVal ^ (j + 1)) := by
    unfold qPoch
    rw [Finset.prod_range_succ, pow_succ']
  have hne1 : (1 : QT) - qVal ^ (j + 1) ≠ 0 := one_sub_qVal_pow_ne_zero (j + 1) (Nat.succ_pos j)
  have hne2 : qPoch qVal qVal j ≠ 0 := qPoch_qVal_ne_zero j
  rw [h1, h2, h3]
  field_simp [hne1, hne2]
  ring

private lemma eval_EnkPoly (n : ℕ) (z : QT) :
    (EnkPoly n).eval (MvPolynomial.C z) =
      ∑ k ∈ Finset.range (n + 1), (qPoch z qVal k / qPoch qVal qVal k) • EnkCand n k := by
  unfold EnkPoly
  change Polynomial.evalRingHom (MvPolynomial.C z) _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  change (Polynomial.map (algebraMap QT (SymFunc QT)) ((qPoch qVal qVal k)⁻¹ • qPochPoly qVal k) *
      Polynomial.C (EnkCand n k)).eval (MvPolynomial.C z) = _
  rw [Polynomial.eval_mul, eval_qPochPoly, Polynomial.eval_C, MvPolynomial.C_mul']

private lemma EnkPoly_qdiff (n : ℕ) (z : QT) :
    (EnkPoly (n + 1)).eval (MvPolynomial.C z) -
      (EnkPoly (n + 1)).eval (MvPolynomial.C (qVal * z)) =
    (-z) • ∑ m ∈ Finset.range (n + 1),
      Cop qVal (((m + 1 : ℕ) : ℤ)) ((EnkPoly (n - m)).eval (MvPolynomial.C (qVal * z))) := by
  rw [eval_EnkPoly, eval_EnkPoly, ← Finset.sum_sub_distrib, Finset.sum_range_succ']
  simp only [EnkCand_succ_zero, smul_zero, sub_self, add_zero]
  have hstep : ∑ j ∈ Finset.range (n + 1),
      ((qPoch z qVal (j + 1) / qPoch qVal qVal (j + 1)) • EnkCand (n + 1) (j + 1) -
       (qPoch (qVal * z) qVal (j + 1) / qPoch qVal qVal (j + 1)) • EnkCand (n + 1) (j + 1)) =
    (-z) • ∑ j ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
      Cop qVal (((m + 1 : ℕ) : ℤ))
        ((qPoch (qVal * z) qVal j / qPoch qVal qVal j) • EnkCand (n - m) j) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← sub_smul, qPoch_diff_step, mul_smul, EnkCand_succ_succ]
    apply congrArg ((-z) • ·)
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [Cop_smul]
  rw [hstep, Finset.sum_comm]
  apply congrArg ((-z) • ·)
  apply Finset.sum_congr rfl
  intro m hm
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [eval_EnkPoly, Cop_sum]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega : n - m + 1 ≤ n + 1))
  intro j _ hnot
  simp only [Finset.mem_range, not_lt] at hnot
  rw [EnkCand_zero_of_gt (by omega), smul_zero, Cop_zero_P]

private lemma plethDivZ_qdiff (n : ℕ) (z : QT) :
    (plethDivZ qVal (eSym QT (n + 1))).eval (MvPolynomial.C z) -
      (plethDivZ qVal (eSym QT (n + 1))).eval (MvPolynomial.C (qVal * z)) =
    (-z) • ∑ m ∈ Finset.range (n + 1),
      Cop qVal (((m + 1 : ℕ) : ℤ))
        ((plethDivZ qVal (eSym QT (n - m))).eval (MvPolynomial.C (qVal * z))) := by
  let dz : ℕ+ → QT := fun r => (1 - (qVal * z) ^ (r : ℕ)) * (1 - qVal ^ (r : ℕ))⁻¹
  have hdz_add : (fun r : ℕ+ => (1 - z ^ (r : ℕ)) * (1 - qVal ^ (r : ℕ))⁻¹) =
      fun r : ℕ+ => (-z ^ (r : ℕ)) + dz r := by
    funext r
    have hne : (1 : QT) - qVal ^ (r : ℕ) ≠ 0 := one_sub_qVal_pow_ne_zero (r : ℕ) r.2
    simp only [dz, mul_pow]
    field_simp [hne]
    ring
  have hLHS : (plethDivZ qVal (eSym QT (n + 1))).eval (MvPolynomial.C z) -
      (plethDivZ qVal (eSym QT (n + 1))).eval (MvPolynomial.C (qVal * z)) =
    ∑ s ∈ Finset.range (n + 1),
      ((-z) ^ (s + 1)) • (hSym QT (s + 1) * plethMap dz (eSym QT (n - s))) := by
    rw [eval_plethDivZ, eval_plethDivZ, hdz_add, plethMap_eSym_add, Finset.sum_range_succ']
    have he0 : eSym QT 0 = 1 := by simp [eSym]
    rw [he0, map_one, one_mul, Nat.sub_zero, add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro s _
    rw [plethMap_neg_pow_eSym, smul_mul_assoc, Nat.add_sub_add_right]
  rw [hLHS]
  have hCop_eval : ∀ m ∈ Finset.range (n + 1),
      Cop qVal (((m + 1 : ℕ) : ℤ))
        ((plethDivZ qVal (eSym QT (n - m))).eval (MvPolynomial.C (qVal * z))) =
      ∑ r ∈ Finset.range (n - m + 1),
        ((-qVal⁻¹) ^ m * qVal⁻¹ ^ r *
          (if r = 0 then (1 : QT) else (-(qVal * z)) ^ (r - 1) * (1 - qVal * z))) •
          (hSym QT (m + 1 + r) * plethMap dz (eSym QT (n - m - r))) := by
    intro m _
    rw [eval_plethDivZ]
    have hdeg : weightedDeg (plethMap dz (eSym QT (n - m))) ≤ n - m :=
      weightedDeg_le_of_homDeg (homDeg_plethMap dz (homDeg_eSym (n - m)))
    rw [Cop_eq_sum qVal (((m + 1 : ℕ) : ℤ)) _ (n - m) hdeg]
    have hsub1 : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by push_cast; ring
    rw [hsub1, zpow_natCast, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have hrm : r ≤ n - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hpos : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) + (r : ℤ) := by omega
    have hto : (((m + 1 : ℕ) : ℤ) + (r : ℤ)).toNat = m + 1 + r := by omega
    rw [hSymZ, ite_eq_left_iff.mpr (fun h => absurd hpos h), hto]
    rw [pleth1m, perpOp_pleth_hSym_pleth_eSym, ite_eq_left_iff.mpr (fun h => absurd hrm h)]
    have hprod : (fun s : ℕ+ => dz s * (1 - qVal ^ (s : ℕ))) =
        fun s : ℕ+ => 1 - (qVal * z) ^ (s : ℕ) := by
      funext s
      simp only [dz]
      exact inv_mul_cancel_right₀ (one_sub_qVal_pow_ne_zero (s : ℕ) s.2) _
    rw [hprod, plethScalar_one_sub_eSym, mul_smul_comm, smul_smul, smul_smul]
  rw [Finset.sum_congr rfl hCop_eval, Finset.smul_sum]
  have hreidx : ∑ m ∈ Finset.range (n + 1),
      (-z) • ∑ r ∈ Finset.range (n - m + 1),
        ((-qVal⁻¹) ^ m * qVal⁻¹ ^ r *
          (if r = 0 then (1 : QT) else (-(qVal * z)) ^ (r - 1) * (1 - qVal * z))) •
          (hSym QT (m + 1 + r) * plethMap dz (eSym QT (n - m - r))) =
    ∑ s ∈ Finset.range (n + 1),
      (∑ r ∈ Finset.range (s + 1),
        (-z) * (-qVal⁻¹) ^ (s - r) * qVal⁻¹ ^ r *
          (if r = 0 then (1 : QT) else (-(qVal * z)) ^ (r - 1) * (1 - qVal * z))) •
        (hSym QT (s + 1) * plethMap dz (eSym QT (n - s))) := by
    have hL : ∑ m ∈ Finset.range (n + 1),
        (-z) • ∑ r ∈ Finset.range (n - m + 1),
          ((-qVal⁻¹) ^ m * qVal⁻¹ ^ r *
            (if r = 0 then (1 : QT) else (-(qVal * z)) ^ (r - 1) * (1 - qVal * z))) •
            (hSym QT (m + 1 + r) * plethMap dz (eSym QT (n - m - r))) =
      ∑ m ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - m + 1),
        ((-z) * (-qVal⁻¹) ^ m * qVal⁻¹ ^ r *
          (if r = 0 then (1 : QT) else (-(qVal * z)) ^ (r - 1) * (1 - qVal * z))) •
          (hSym QT ((m + r) + 1) * plethMap dz (eSym QT (n - (m + r)))) := by
      apply Finset.sum_congr rfl; intro m _
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl; intro r _
      rw [smul_smul]
      have h1 : m + 1 + r = m + r + 1 := by omega
      have h2 : n - m - r = n - (m + r) := by omega
      rw [h1, h2]
      congr 1; ring
    have hR : ∑ s ∈ Finset.range (n + 1),
        (∑ r ∈ Finset.range (s + 1),
          (-z) * (-qVal⁻¹) ^ (s - r) * qVal⁻¹ ^ r *
            (if r = 0 then (1 : QT) else (-(qVal * z)) ^ (r - 1) * (1 - qVal * z))) •
          (hSym QT (s + 1) * plethMap dz (eSym QT (n - s))) =
      ∑ s ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (s + 1),
        ((-z) * (-qVal⁻¹) ^ (s - r) * qVal⁻¹ ^ r *
          (if r = 0 then (1 : QT) else (-(qVal * z)) ^ (r - 1) * (1 - qVal * z))) •
          (hSym QT (s + 1) * plethMap dz (eSym QT (n - s))) := by
      apply Finset.sum_congr rfl; intro s _
      rw [Finset.sum_smul]
    rw [hL, hR, Finset.sum_sigma', Finset.sum_sigma']
    apply Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.2⟩)
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp ⊢
      dsimp only
      omega
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨m₁, r₁⟩
      rcases p₂ with ⟨m₂, r₂⟩
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      have hr : r₁ = r₂ := h.2
      have hm : m₁ = m₂ := by omega
      subst hm; subst hr; rfl
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
      refine ⟨⟨p.1 - p.2, p.2⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]; dsimp only; omega
      · ext
        · dsimp; omega
        · simp
    · intro p _
      simp only [Nat.add_sub_cancel]
  rw [hreidx]
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  symm
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, pow_zero, mul_one, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
  let u : ℕ → QT := fun r => (-1 : QT) ^ (s + 1) * z ^ (r + 1) * qVal⁻¹ ^ (s - r)
  have hu0 : (-z) * (-qVal⁻¹) ^ s = u 0 := by
    simp only [u, Nat.sub_zero, pow_one, neg_pow qVal⁻¹ s, pow_succ (-1 : QT) s]
    ring
  have hstep_u : ∀ r ∈ Finset.range s,
      (-z) * (-qVal⁻¹) ^ (s - (r + 1)) * qVal⁻¹ ^ (r + 1) *
        ((-(qVal * z)) ^ r * (1 - qVal * z)) = u (r + 1) - u r := by
    intro r hr
    have hrs : r < s := Finset.mem_range.mp hr
    simp only [u]
    rw [neg_pow qVal⁻¹ (s - (r + 1)), neg_pow (qVal * z) r, mul_pow]
    have hsign : (-1 : QT) ^ (s - (r + 1)) * (-1 : QT) ^ r = -((-1 : QT) ^ s) := by
      rw [← pow_add]
      have h1 : s - (r + 1) + r = s - 1 := by omega
      have h2 : s = (s - 1) + 1 := by omega
      rw [h1]
      conv_rhs => rw [h2, pow_succ]
      ring
    have hq1 : qVal⁻¹ ^ (s - (r + 1)) * qVal⁻¹ ^ (r + 1) * qVal ^ r = qVal⁻¹ ^ (s - r) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : r + 1 ≤ s)]
      have hsplit : qVal⁻¹ ^ s = qVal⁻¹ ^ (s - r) * qVal⁻¹ ^ r := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : r ≤ s)]
      have hcancel : qVal⁻¹ ^ r * qVal ^ r = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ qVal_ne_zero, one_pow]
      rw [hsplit, mul_assoc, hcancel, mul_one]
    have hq2 : qVal⁻¹ ^ (s - r) * qVal = qVal⁻¹ ^ (s - (r + 1)) := by
      have hsplit : s - r = (s - (r + 1)) + 1 := by omega
      rw [hsplit, pow_succ, mul_assoc, inv_mul_cancel₀ qVal_ne_zero, mul_one]
    calc (-z) * ((-1 : QT) ^ (s - (r + 1)) * qVal⁻¹ ^ (s - (r + 1))) * qVal⁻¹ ^ (r + 1) *
          ((-1 : QT) ^ r * (qVal ^ r * z ^ r) * (1 - qVal * z))
        = (-z) * ((-1 : QT) ^ (s - (r + 1)) * (-1 : QT) ^ r) *
          (qVal⁻¹ ^ (s - (r + 1)) * qVal⁻¹ ^ (r + 1) * qVal ^ r) * (z ^ r * (1 - qVal * z)) := by ring
      _ = (-z) * (-((-1 : QT) ^ s)) * qVal⁻¹ ^ (s - r) * (z ^ r * (1 - qVal * z)) := by
          rw [hsign, hq1]
      _ = (-1 : QT) ^ (s + 1) * z ^ (r + 1 + 1) * (qVal⁻¹ ^ (s - r) * qVal) -
          (-1 : QT) ^ (s + 1) * z ^ (r + 1) * qVal⁻¹ ^ (s - r) := by
          rw [pow_succ (-1 : QT) s, pow_succ z (r + 1), pow_succ z r]; ring
      _ = (-1 : QT) ^ (s + 1) * z ^ (r + 1 + 1) * qVal⁻¹ ^ (s - (r + 1)) -
          (-1 : QT) ^ (s + 1) * z ^ (r + 1) * qVal⁻¹ ^ (s - r) := by rw [hq2]
  rw [Finset.sum_congr rfl hstep_u, Finset.sum_range_sub u s, hu0, sub_add_cancel]
  simp only [u, Nat.sub_self, pow_zero, mul_one, neg_pow z (s + 1)]

private lemma qVal_pow_injective : Function.Injective (fun m : ℕ => qVal ^ m) := by
  intro a b hab
  dsimp only at hab
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : qVal ^ a * (1 - qVal ^ (b - a)) = 0 := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt), hab, sub_self]
    rcases mul_eq_zero.mp h1 with h0 | h0
    · exact pow_ne_zero a qVal_ne_zero h0
    · exact one_sub_qVal_pow_ne_zero (b - a) (by omega) h0
  · have h1 : qVal ^ b * (1 - qVal ^ (a - b)) = 0 := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt), hab, sub_self]
    rcases mul_eq_zero.mp h1 with h0 | h0
    · exact pow_ne_zero b qVal_ne_zero h0
    · exact one_sub_qVal_pow_ne_zero (a - b) (by omega) h0

private lemma poly_eq_zero_of_eval_qVal_pow (P : Polynomial (SymFunc QT))
    (h : ∀ m : ℕ, P.eval (MvPolynomial.C (qVal ^ m)) = 0) : P = 0 := by
  by_contra hP
  have hfin : (P.roots.toFinset : Set (SymFunc QT)).Finite := Set.toFinite _
  have hinf : Set.Infinite (Set.range (fun m : ℕ => (MvPolynomial.C (qVal ^ m) : SymFunc QT))) :=
    Set.infinite_range_of_injective ((MvPolynomial.C_injective ℕ+ QT).comp qVal_pow_injective)
  have hsub : Set.range (fun m : ℕ => (MvPolynomial.C (qVal ^ m) : SymFunc QT)) ⊆
      (P.roots.toFinset : Set (SymFunc QT)) := by
    rintro _ ⟨m, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot]
    exact h m
  exact hinf (hfin.subset hsub)

private lemma IsEnkSeq_EnkCand (n : ℕ) : IsEnkSeq qVal n (EnkCand n) := by
  refine ⟨fun k hk => EnkCand_zero_of_gt hk, ?_⟩
  change plethDivZ qVal (eSym QT n) = EnkPoly n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      simp [eSym, EnkPoly, qPoch, qPochPoly, EnkCand, compositions_zero, CComp,
        Finset.filter_singleton]
    | succ m =>
      apply sub_eq_zero.mp
      apply poly_eq_zero_of_eval_qVal_pow
      have hinv : ∀ z : QT,
          (plethDivZ qVal (eSym QT (m + 1)) - EnkPoly (m + 1)).eval (MvPolynomial.C z) =
          (plethDivZ qVal (eSym QT (m + 1)) - EnkPoly (m + 1)).eval (MvPolynomial.C (qVal * z)) := by
        intro z
        rw [Polynomial.eval_sub, Polynomial.eval_sub]
        have heq_diff : (plethDivZ qVal (eSym QT (m + 1))).eval (MvPolynomial.C z) -
            (plethDivZ qVal (eSym QT (m + 1))).eval (MvPolynomial.C (qVal * z)) =
          (EnkPoly (m + 1)).eval (MvPolynomial.C z) -
            (EnkPoly (m + 1)).eval (MvPolynomial.C (qVal * z)) := by
          rw [plethDivZ_qdiff, EnkPoly_qdiff]
          apply congrArg ((-z) • ·)
          apply Finset.sum_congr rfl
          intro r hr
          have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [ih (m - r) (by omega)]
        exact eq_of_sub_eq_zero (by
          have := sub_eq_zero.mpr heq_diff
          abel_nf at this ⊢
          exact this)
      have h1 : (plethDivZ qVal (eSym QT (m + 1)) - EnkPoly (m + 1)).eval (MvPolynomial.C 1) = 0 := by
        rw [Polynomial.eval_sub, eval_plethDivZ, eval_EnkPoly]
        have hG1 : plethMap (fun r : ℕ+ => (1 - (1 : QT) ^ (r : ℕ)) * (1 - qVal ^ (r : ℕ))⁻¹)
            (eSym QT (m + 1)) = 0 := by
          have h0 : (fun r : ℕ+ => (1 - (1 : QT) ^ (r : ℕ)) * (1 - qVal ^ (r : ℕ))⁻¹) =
              fun _ => (0 : QT) := by
            funext r; simp
          rw [h0, ← omega_hSym]
          have hcomp : (plethMap (fun _ : ℕ+ => (0 : QT))).comp (omega QT) =
              plethMap (fun _ : ℕ+ => (0 : QT)) := by
            apply MvPolynomial.algHom_ext; intro r
            simp [plethMap, omega]
          have hval := AlgHom.congr_fun hcomp (hSym QT (m + 1))
          simp only [AlgHom.comp_apply] at hval
          rw [hval, plethMap_zero_hSym, ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero m))]
        have hF1 : ∑ k ∈ Finset.range (m + 1 + 1),
            (qPoch 1 qVal k / qPoch qVal qVal k) • EnkCand (m + 1) k = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          cases k with
          | zero => rw [EnkCand_succ_zero, smul_zero]
          | succ j =>
            have hq0 : qPoch (1 : QT) qVal (j + 1) = 0 := by
              unfold qPoch
              rw [Finset.prod_range_succ']
              simp
            rw [hq0, zero_div, zero_smul]
        rw [hG1, hF1, sub_self]
      intro d
      induction d with
      | zero => simpa using h1
      | succ d' ihd =>
        rw [pow_succ', ← hinv (qVal ^ d'), ihd]

private lemma Enk_eq_EnkCand (n k : ℕ) : Enk qVal n k = EnkCand n k := by
  have hex : ∃ E, IsEnkSeq qVal n E := ⟨EnkCand n, IsEnkSeq_EnkCand n⟩
  rw [Enk, dif_pos hex]
  have heq := IsEnkSeq_unique n (Classical.choose hex) (EnkCand n)
    (Classical.choose_spec hex) (IsEnkSeq_EnkCand n)
  exact congrFun heq k

theorem prove_claim_8 : claim_8 :=
  fun n k _ => Enk_eq_EnkCand n k

-- ============================================================================
-- Block C: Descents, DPN, doff, B/C transition, and Claims 9, 10, 11, 12, 13
-- ============================================================================

private lemma take_sum_strictMono (α : List ℕ) (hpos : ∀ x ∈ α, 1 ≤ x)
    {a b : ℕ} (hab : a < b) (hb : b ≤ α.length) :
    (α.take a).sum < (α.take b).sum := by
  induction α generalizing a b with
  | nil => simp at hb; omega
  | cons x xs ih =>
    have hx : 1 ≤ x := hpos x (by simp)
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [List.take_zero, List.sum_nil, List.take_succ_cons, List.sum_cons]
        omega
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [List.take_succ_cons, List.sum_cons]
        have := ih (fun y hy => hpos y (List.mem_cons_of_mem x hy))
          (a := a') (b := b') (by omega) (by simp at hb; omega)
        omega

private lemma take_sum_mono (α : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    (α.take a).sum ≤ (α.take b).sum := by
  induction α generalizing a b with
  | nil => simp
  | cons x xs ih =>
    cases a with
    | zero => simp
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [List.take_succ_cons, List.sum_cons]
        have := ih (a := a') (b := b') (by omega)
        omega

private lemma des_subset_Ico {n : ℕ} {α : List ℕ} (hα : α ∈ compositions n) :
    des α ⊆ Finset.Ico 1 n := by
  rw [mem_compositions_iff] at hα
  intro d hd
  unfold des at hd
  rcases Finset.mem_image.mp hd with ⟨k, hk, rfl⟩
  rw [Finset.mem_Ico] at hk ⊢
  have h1 : 0 < (α.take k).sum := by
    simpa using take_sum_strictMono α hα.1 (a := 0) (b := k) (by omega) (by omega)
  have h2 : (α.take k).sum < n := calc
    (α.take k).sum < (α.take α.length).sum := take_sum_strictMono α hα.1 hk.2 le_rfl
    _ = n := by rw [List.take_length, hα.2]
  omega

private lemma card_des_of_pos {n : ℕ} {α : List ℕ} (hα : α ∈ compositions n) (hn : 0 < n) :
    (des α).card = α.length - 1 := by
  rw [mem_compositions_iff] at hα
  unfold des
  rw [Finset.card_image_of_injOn]
  · simp
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (take_sum_strictMono α hα.1 hlt (by omega)) heq
    · exact ne_of_gt (take_sum_strictMono α hα.1 hgt (by omega)) heq

private lemma length_pos_of_mem_compositions {n : ℕ} {α : List ℕ} (hα : α ∈ compositions n) (hn : 0 < n) :
    1 ≤ α.length := by
  rw [mem_compositions_iff] at hα
  cases α with
  | nil => simp [IsComp] at hα; omega
  | cons _ _ => simp

private lemma list_eq_of_pairwise_lt_mem_iff :
    ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ hmem
    cases l₂ with
    | nil => rfl
    | cons b t =>
      have : b ∈ ([] : List ℕ) := (hmem b).mpr (by simp)
      simp at this
  | cons a t₁ ih =>
    intro l₂ hp1 hp2 hmem
    cases l₂ with
    | nil =>
      have : a ∈ ([] : List ℕ) := (hmem a).mp (by simp)
      simp at this
    | cons b t₂ =>
      rw [List.pairwise_cons] at hp1 hp2
      have ha_in : a ∈ b :: t₂ := (hmem a).mp (by simp)
      have hb_in : b ∈ a :: t₁ := (hmem b).mpr (by simp)
      have hba : b ≤ a := by
        rcases List.mem_cons.mp ha_in with rfl | h
        · exact le_rfl
        · exact le_of_lt (hp2.1 a h)
      have hab : a ≤ b := by
        rcases List.mem_cons.mp hb_in with rfl | h
        · exact le_rfl
        · exact le_of_lt (hp1.1 b h)
      have heq : a = b := le_antisymm hab hba
      subst heq
      congr 1
      apply ih hp1.2 hp2.2
      intro x
      constructor
      · intro hx
        have hx2 : x ∈ a :: t₂ := (hmem x).mp (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.mp hx2 with rfl | h
        · exact absurd (hp1.1 x hx) (lt_irrefl x)
        · exact h
      · intro hx
        have hx1 : x ∈ a :: t₁ := (hmem x).mpr (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.mp hx1 with rfl | h
        · exact absurd (hp2.1 x hx) (lt_irrefl x)
        · exact h

private lemma des_inj_on_compositions {n : ℕ} {α β : List ℕ}
    (hα : α ∈ compositions n) (hβ : β ∈ compositions n) (hdes : des α = des β) : α = β := by
  cases n with
  | zero =>
    rw [compositions_zero, Finset.mem_singleton] at hα hβ
    rw [hα, hβ]
  | succ m =>
    have hn : 0 < m + 1 := Nat.succ_pos m
    have hlenα : 1 ≤ α.length := length_pos_of_mem_compositions hα hn
    have hlenβ : 1 ≤ β.length := length_pos_of_mem_compositions hβ hn
    have hlen : α.length = β.length := by
      have h1 := card_des_of_pos hα hn
      have h2 := card_des_of_pos hβ hn
      rw [hdes] at h1
      omega
    rw [mem_compositions_iff] at hα hβ
    let lα : List ℕ := (List.range (α.length - 1)).map (fun k => (α.take (k + 1)).sum)
    let lβ : List ℕ := (List.range (β.length - 1)).map (fun k => (β.take (k + 1)).sum)
    have hpα : lα.Pairwise (· < ·) := by
      rw [List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
      intro a b ha hb hab
      rw [List.mem_range] at ha hb
      exact take_sum_strictMono α hα.1 (by omega) (by omega)
    have hpβ : lβ.Pairwise (· < ·) := by
      rw [List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
      intro a b ha hb hab
      rw [List.mem_range] at ha hb
      exact take_sum_strictMono β hβ.1 (by omega) (by omega)
    have hmem : ∀ x, x ∈ lα ↔ x ∈ lβ := by
      intro x
      have h1 : x ∈ lα ↔ x ∈ des α := by
        simp only [lα, des, List.mem_map, List.mem_range, Finset.mem_image, Finset.mem_Ico]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact ⟨k + 1, ⟨by omega, by omega⟩, rfl⟩
        · rintro ⟨k, hk, rfl⟩; exact ⟨k - 1, by omega, by congr 2; omega⟩
      have h2 : x ∈ lβ ↔ x ∈ des β := by
        simp only [lβ, des, List.mem_map, List.mem_range, Finset.mem_image, Finset.mem_Ico]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact ⟨k + 1, ⟨by omega, by omega⟩, rfl⟩
        · rintro ⟨k, hk, rfl⟩; exact ⟨k - 1, by omega, by congr 2; omega⟩
      rw [h1, h2, hdes]
    have hleq : lα = lβ := list_eq_of_pairwise_lt_mem_iff hpα hpβ hmem
    have htake : ∀ k ≤ α.length, (α.take k).sum = (β.take k).sum := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0; simp
      · by_cases hkl : k = α.length
        · subst hkl
          rw [List.take_length, hlen, List.take_length, hα.2, hβ.2]
        · have hklt : k - 1 < lα.length := by simp [lα]; omega
          have hget := congrArg (fun l => l.getD (k - 1) 0) hleq
          simp only [lα, lβ] at hget
          have h1 : ((List.range (α.length - 1)).map (fun j => (α.take (j + 1)).sum)).getD (k - 1) 0 =
              (α.take k).sum := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
            simp only [Option.map_some, Option.getD_some]
            congr 2; omega
          have h2 : ((List.range (β.length - 1)).map (fun j => (β.take (j + 1)).sum)).getD (k - 1) 0 =
              (β.take k).sum := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
            simp only [Option.map_some, Option.getD_some]
            congr 2; omega
          rw [h1, h2] at hget
          exact hget
    apply List.ext_getElem hlen
    intro i h1 h2
    have ha_step : (α.take (i + 1)).sum = (α.take i).sum + α[i] := by
      rw [List.take_succ_eq_append_getElem h1, List.sum_append, List.sum_singleton]
    have hb_step : (β.take (i + 1)).sum = (β.take i).sum + β[i] := by
      rw [List.take_succ_eq_append_getElem h2, List.sum_append, List.sum_singleton]
    have hs1 := htake i (by omega)
    have hs2 := htake (i + 1) (by omega)
    omega

private def compOfDesAux (prev : ℕ) : List ℕ → ℕ → List ℕ
  | [], n => [n - prev]
  | d :: ds, n => (d - prev) :: compOfDesAux d ds n

private noncomputable def compOfDes (n : ℕ) (S : Finset ℕ) : List ℕ :=
  if n = 0 then [] else compOfDesAux 0 (S.sort (· ≤ ·)) n

private lemma compOfDesAux_length (prev : ℕ) (L : List ℕ) (n : ℕ) :
    (compOfDesAux prev L n).length = L.length + 1 := by
  induction L generalizing prev with
  | nil => simp [compOfDesAux]
  | cons d ds ih => simp [compOfDesAux, ih d]

private lemma compOfDesAux_pos (prev : ℕ) (L : List ℕ) (n : ℕ)
    (hprev : prev < n) (hp : L.Pairwise (· < ·)) (hbound : ∀ d ∈ L, prev < d ∧ d < n) :
    ∀ x ∈ compOfDesAux prev L n, 1 ≤ x := by
  induction L generalizing prev with
  | nil =>
    intro x hx
    simp only [compOfDesAux, List.mem_singleton] at hx
    omega
  | cons d ds ih =>
    rw [List.pairwise_cons] at hp
    have hd := hbound d (by simp)
    intro x hx
    simp only [compOfDesAux, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · omega
    · exact ih d hd.2 hp.2 (fun y hy => ⟨hp.1 y hy, (hbound y (List.mem_cons_of_mem d hy)).2⟩) x hx'

private lemma compOfDesAux_sum (prev : ℕ) (L : List ℕ) (n : ℕ)
    (hprev : prev < n) (hp : L.Pairwise (· < ·)) (hbound : ∀ d ∈ L, prev < d ∧ d < n) :
    (compOfDesAux prev L n).sum = n - prev := by
  induction L generalizing prev with
  | nil => simp [compOfDesAux]
  | cons d ds ih =>
    rw [List.pairwise_cons] at hp
    have hd := hbound d (by simp)
    simp only [compOfDesAux, List.sum_cons]
    rw [ih d hd.2 hp.2 (fun y hy => ⟨hp.1 y hy, (hbound y (List.mem_cons_of_mem d hy)).2⟩)]
    omega

private lemma compOfDesAux_take_sum (prev : ℕ) (L : List ℕ) (n : ℕ)
    (hp : L.Pairwise (· < ·)) (hbound : ∀ d ∈ L, prev < d ∧ d < n)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ L.length) :
    ((compOfDesAux prev L n).take k).sum = L[k - 1]'(by omega) - prev := by
  induction L generalizing prev k with
  | nil => simp at hk2; omega
  | cons d ds ih =>
    rw [List.pairwise_cons] at hp
    have hd := hbound d (by simp)
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero =>
        simp [compOfDesAux]
      | succ k'' =>
        simp only [compOfDesAux, List.take_succ_cons, List.sum_cons]
        have hsub := ih d hp.2
          (fun y hy => ⟨hp.1 y hy, (hbound y (List.mem_cons_of_mem d hy)).2⟩)
          (k := k'' + 1) (by omega) (by simp at hk2; omega)
        rw [hsub]
        have hlt : d < ds[k'']'(by simp at hk2; omega) :=
          hp.1 _ (List.getElem_mem (by simp at hk2; omega))
        simp only [Nat.add_sub_cancel, List.getElem_cons_succ]
        omega

private lemma compOfDes_mem_and_des {n : ℕ} (hn : 0 < n) {S : Finset ℕ} (hS : S ⊆ Finset.Ico 1 n) :
    compOfDes n S ∈ compositions n ∧ des (compOfDes n S) = S := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  unfold compOfDes
  rw [ite_eq_right_iff.mpr (fun h => absurd h hn0)]
  set L := S.sort (· ≤ ·)
  have hp : L.Pairwise (· < ·) :=
    ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have hbound : ∀ d ∈ L, 0 < d ∧ d < n := by
    intro d hd
    have hmem : d ∈ S := (Finset.mem_sort (· ≤ ·)).mp hd
    have hico := Finset.mem_Ico.mp (hS hmem)
    omega
  refine ⟨?_, ?_⟩
  · rw [mem_compositions_iff]
    refine ⟨compOfDesAux_pos 0 L n hn hp hbound, ?_⟩
    simpa using compOfDesAux_sum 0 L n hn hp hbound
  · ext x
    unfold des
    rw [Finset.mem_image]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [Finset.mem_Ico, compOfDesAux_length] at hk
      rw [compOfDesAux_take_sum 0 L n hp hbound hk.1 (by omega), Nat.sub_zero]
      have hlt : k - 1 < L.length := by omega
      exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlt)
    · intro hx
      have hxL : x ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hx
      rcases List.getElem_of_mem hxL with ⟨j, hj, rfl⟩
      refine ⟨j + 1, ?_, ?_⟩
      · rw [Finset.mem_Ico, compOfDesAux_length]; omega
      · rw [compOfDesAux_take_sum 0 L n hp hbound (by omega) (by omega), Nat.sub_zero]
        simp

private lemma reverse_mem_compositions {n : ℕ} {α : List ℕ} (hα : α ∈ compositions n) :
    α.reverse ∈ compositions n := by
  rw [mem_compositions_iff] at hα ⊢
  exact ⟨fun x hx => hα.1 x (List.mem_reverse.mp hx), by rw [List.sum_reverse, hα.2]⟩

private lemma des_reverse {n : ℕ} {α : List ℕ} (hα : α ∈ compositions n) :
    des α.reverse = (des α).image (fun d => n - d) := by
  rw [mem_compositions_iff] at hα
  ext x
  simp only [des, Finset.mem_image, Finset.mem_Ico, List.length_reverse]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨(α.take (α.length - k)).sum, ⟨α.length - k, ⟨by omega, by omega⟩, rfl⟩, ?_⟩
    have hrev : α.reverse.take k = (α.drop (α.length - k)).reverse := by
      rw [List.take_reverse]
    have hsum : (α.take (α.length - k)).sum + (α.drop (α.length - k)).sum = n := by
      rw [← List.sum_append, List.take_append_drop, hα.2]
    rw [hrev, List.sum_reverse]
    omega
  · rintro ⟨d, ⟨k, hk, rfl⟩, rfl⟩
    refine ⟨α.length - k, ⟨by omega, by omega⟩, ?_⟩
    have hrev : α.reverse.take (α.length - k) = (α.drop k).reverse := by
      rw [List.take_reverse]
      congr 2; omega
    have hsum : (α.take k).sum + (α.drop k).sum = n := by
      rw [← List.sum_append, List.take_append_drop, hα.2]
    rw [hrev, List.sum_reverse]
    omega

private lemma des_append_of_pos {n m : ℕ} {α β : List ℕ}
    (hα : α ∈ compositions n) (hβ : β ∈ compositions m) (hn : 0 < n) (hm : 0 < m) :
    des (α ++ β) = des α ∪ {n} ∪ (des β).image (· + n) := by
  have hlenα : 1 ≤ α.length := length_pos_of_mem_compositions hα hn
  have hlenβ : 1 ≤ β.length := length_pos_of_mem_compositions hβ hm
  rw [mem_compositions_iff] at hα hβ
  ext x
  simp only [des, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Ico,
    List.length_append]
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases h1 : k < α.length
    · left; left
      refine ⟨k, ⟨hk.1, h1⟩, ?_⟩
      rw [List.take_append_of_le_length (le_of_lt h1)]
    · by_cases h2 : k = α.length
      · subst h2
        left; right
        rw [List.take_left, hα.2]
      · right
        refine ⟨(β.take (k - α.length)).sum, ⟨k - α.length, ⟨by omega, by omega⟩, rfl⟩, ?_⟩
        rw [List.take_append, List.take_of_length_le (l := α) (by omega), List.sum_append, hα.2, add_comm]
  · rintro ((⟨k, hk, rfl⟩ | rfl) | ⟨y, ⟨k, hk, rfl⟩, rfl⟩)
    · refine ⟨k, ⟨hk.1, by omega⟩, ?_⟩
      rw [List.take_append_of_le_length (le_of_lt hk.2)]
    · refine ⟨α.length, ⟨hlenα, by omega⟩, ?_⟩
      rw [List.take_left, hα.2]
    · refine ⟨α.length + k, ⟨by omega, by omega⟩, ?_⟩
      rw [List.take_append, List.take_of_length_le (l := α) (by omega), Nat.add_sub_cancel_left,
          List.sum_append, hα.2, add_comm]

private lemma des_singleton (m : ℕ) : des [m] = ∅ := by
  simp [des]

private lemma DPList_length (α : List ℕ) : (DPList α).length = α.sum := by
  induction α with
  | nil => simp [DPList]
  | cons a t ih => simp [DPList, ih]

private lemma DPList_getD_eq_zero_iff (α : List ℕ) (hpos : ∀ x ∈ α, 1 ≤ x)
    {j : ℕ} (hj : j < α.sum) :
    (DPList α).getD j 0 = 0 ↔ j = 0 ∨ j ∈ des α := by
  have hiff : ∀ (α : List ℕ) (hpos : ∀ x ∈ α, 1 ≤ x) (j : ℕ) (hj : j < α.sum),
      (DPList α).getD j 0 = 0 ↔ ∃ k < α.length, j = (α.take k).sum := by
    intro α
    induction α with
    | nil => intro _ j hj; simp at hj
    | cons a t ih =>
      intro hpos j hj
      have ha : 1 ≤ a := hpos a (by simp)
      simp only [DPList, List.flatMap_cons]
      by_cases hja : j < a
      · have hget : (List.range a ++ t.flatMap List.range).getD j 0 = j := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hja]),
              List.getElem?_range hja]
          simp
        rw [hget]
        constructor
        · intro h0; exact ⟨0, by simp, h0⟩
        · rintro ⟨k, _, hk⟩
          cases k with
          | zero => simpa using hk
          | succ k' =>
            simp only [List.take_succ_cons, List.sum_cons] at hk
            omega
      · have hget : (List.range a ++ t.flatMap List.range).getD j 0 = (DPList t).getD (j - a) 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by simp; omega)]
          simp [DPList]
        rw [hget, ih (fun x hx => hpos x (List.mem_cons_of_mem a hx)) (j - a)
          (by simp only [List.sum_cons] at hj; omega)]
        constructor
        · rintro ⟨k, hk, hjk⟩
          refine ⟨k + 1, by simp [hk], ?_⟩
          simp only [List.take_succ_cons, List.sum_cons]
          omega
        · rintro ⟨k, hk, hjk⟩
          cases k with
          | zero => simp at hjk; omega
          | succ k' =>
            simp only [List.length_cons, List.take_succ_cons, List.sum_cons] at hk hjk
            exact ⟨k', by omega, by omega⟩
  rw [hiff α hpos j hj]
  constructor
  · rintro ⟨k, hk, rfl⟩
    cases k with
    | zero => left; simp
    | succ k' =>
      right
      unfold des
      exact Finset.mem_image.mpr ⟨k' + 1, Finset.mem_Ico.mpr ⟨by omega, hk⟩, rfl⟩
  · rintro (rfl | hmem)
    · cases α with
      | nil => simp at hj
      | cons _ _ => exact ⟨0, by simp, by simp⟩
    · unfold des at hmem
      rcases Finset.mem_image.mp hmem with ⟨k, hk, rfl⟩
      rw [Finset.mem_Ico] at hk
      exact ⟨k, hk.2, rfl⟩

private lemma HasTouch_DPN {n : ℕ} {α : List ℕ} (hα : α ∈ compositions n) :
    HasTouch (DPN n α) α := by
  rw [mem_compositions_iff] at hα
  refine ⟨hα, fun i => ?_⟩
  unfold DPN
  exact DPList_getD_eq_zero_iff α hα.1 (by rw [hα.2]; exact i.2)

private lemma DPList_getD_succ (α : List ℕ) (hpos : ∀ x ∈ α, 1 ≤ x)
    {j : ℕ} (hj : j + 1 < α.sum) (hnot : j + 1 ∉ des α) :
    (DPList α).getD (j + 1) 0 = (DPList α).getD j 0 + 1 := by
  induction α generalizing j with
  | nil => simp at hj
  | cons a t ih =>
    have ha : 1 ≤ a := hpos a (by simp)
    simp only [DPList, List.flatMap_cons]
    by_cases hja : j + 1 < a
    · have h1 : (List.range a ++ t.flatMap List.range).getD (j + 1) 0 = j + 1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hja]),
            List.getElem?_range hja]; simp
      have h2 : (List.range a ++ t.flatMap List.range).getD j 0 = j := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
            List.getElem?_range (by omega)]; simp
      rw [h1, h2]
    · by_cases heq : j + 1 = a
      · exfalso
        apply hnot
        have ht : 0 < t.length := by
          cases t with
          | nil => simp at hj; omega
          | cons _ _ => simp
        unfold des
        exact Finset.mem_image.mpr ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by simp [ht]⟩, by simp [heq]⟩
      · have hgt : a ≤ j := by omega
        have h1 : (List.range a ++ t.flatMap List.range).getD (j + 1) 0 =
            (DPList t).getD (j - a + 1) 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by simp; omega)]
          simp only [List.length_range, DPList]
          congr 2; omega
        have h2 : (List.range a ++ t.flatMap List.range).getD j 0 = (DPList t).getD (j - a) 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by simp; omega)]
          simp [DPList]
        have hnot' : j - a + 1 ∉ des t := by
          intro hmem
          apply hnot
          unfold des at hmem ⊢
          rcases Finset.mem_image.mp hmem with ⟨k, hk, hsum⟩
          rw [Finset.mem_Ico] at hk
          refine Finset.mem_image.mpr ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by simp [hk.2]⟩, ?_⟩
          simp only [List.take_succ_cons, List.sum_cons]
          omega
        rw [h1, h2]
        exact ih (fun x hx => hpos x (List.mem_cons_of_mem a hx))
          (by simp only [List.sum_cons] at hj; omega) hnot'

private lemma doff_eq_sum_card_gt {n : ℕ} {α : List ℕ} (hα : α ∈ compositions n) (a : Fin n → ℕ) :
    doff α a = ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => a i = 0),
      ((des α).filter (fun d => i.1 < d)).card := by
  rw [mem_compositions_iff] at hα
  have hblock : ∀ k ∈ Finset.range α.length, ∀ i : Fin n,
      (α.take k).sum ≤ i.1 → i.1 < (α.take (k + 1)).sum →
      ((des α).filter (fun d => i.1 < d)).card = α.length - 1 - k := by
    intro k hk i hlo hhi
    have hkl : k < α.length := Finset.mem_range.mp hk
    have hfilt : (des α).filter (fun d => i.1 < d) =
        (Finset.Ico (k + 1) α.length).image (fun m => (α.take m).sum) := by
      ext d
      simp only [des, Finset.mem_filter, Finset.mem_image, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨m, hm, rfl⟩, hlt⟩
        refine ⟨m, ⟨?_, hm.2⟩, rfl⟩
        by_contra hle
        have hmle : m ≤ k := by omega
        have hsumle : (α.take m).sum ≤ (α.take k).sum := take_sum_mono α hmle
        omega
      · rintro ⟨m, hm, rfl⟩
        refine ⟨⟨m, ⟨by omega, hm.2⟩, rfl⟩, ?_⟩
        have hsumle : (α.take (k + 1)).sum ≤ (α.take m).sum := take_sum_mono α hm.1
        omega
    rw [hfilt, Finset.card_image_of_injOn]
    · simp; omega
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_coe, Finset.mem_Ico] at hm₁ hm₂
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_lt (take_sum_strictMono α hα.1 hlt (by omega)) heq
      · exact ne_of_gt (take_sum_strictMono α hα.1 hgt (by omega)) heq
  unfold doff
  have hL : ∑ k ∈ Finset.range α.length,
      (α.length - 1 - k) *
        ((Finset.univ : Finset (Fin n)).filter (fun i =>
          a i = 0 ∧ (α.take k).sum ≤ i.1 ∧ i.1 < (α.take (k + 1)).sum)).card =
    ∑ k ∈ Finset.range α.length,
      ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i =>
        a i = 0 ∧ (α.take k).sum ≤ i.1 ∧ i.1 < (α.take (k + 1)).sum),
        ((des α).filter (fun d => i.1 < d)).card := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_filter] at hi
    exact (hblock k hk i hi.2.2.1 hi.2.2.2).symm
  rw [hL, ← Finset.sum_biUnion]
  · congr 1
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, _, ha0, _, _⟩; exact ha0
    · intro ha0
      have hi_lt : i.1 < (α.take α.length).sum := by rw [List.take_length, hα.2]; exact i.2
      have hex : ∃ k < α.length, (α.take k).sum ≤ i.1 ∧ i.1 < (α.take (k + 1)).sum := by
        have hS : ((Finset.range α.length).filter (fun k => i.1 < (α.take (k + 1)).sum)).Nonempty := by
          cases hlen : α.length with
          | zero => rw [List.length_eq_zero_iff.mp hlen] at hi_lt; simp at hi_lt
          | succ m =>
            refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self m), ?_⟩⟩
            simpa [hlen] using hi_lt
        let k0 := ((Finset.range α.length).filter (fun k => i.1 < (α.take (k + 1)).sum)).min' hS
        have hk0_mem := Finset.min'_mem _ hS
        rw [Finset.mem_filter, Finset.mem_range] at hk0_mem
        refine ⟨k0, hk0_mem.1, ?_, hk0_mem.2⟩
        cases hk0 : k0 with
        | zero => simp
        | succ m =>
          by_contra hlt
          have hmem' : m ∈ (Finset.range α.length).filter (fun k => i.1 < (α.take (k + 1)).sum) := by
            rw [Finset.mem_filter, Finset.mem_range]; omega
          have hle := Finset.min'_le _ m hmem'
          change k0 ≤ m at hle
          omega
      rcases hex with ⟨k, hkl, hlo, hhi⟩
      exact ⟨k, hkl, ha0, hlo, hhi⟩
  · intro k₁ hk₁ k₂ hk₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (α.take (k₁ + 1)).sum ≤ (α.take k₂).sum := take_sum_mono α (by omega)
      omega
    · have hle : (α.take (k₂ + 1)).sum ≤ (α.take k₁).sum := take_sum_mono α (by omega)
      omega

private lemma doff_eq_of_HasTouch {n : ℕ} {α γ : List ℕ} {a : Fin n → ℕ}
    (hα : α ∈ compositions n) (hγ : γ ∈ compositions n) (ht : HasTouch a γ) :
    doff α a = doff α (DPN n γ) := by
  rw [doff_eq_sum_card_gt hα, doff_eq_sum_card_gt hα]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [ht.2 i, (HasTouch_DPN hγ).2 i]

private lemma doff_DPN_formula {n : ℕ} (hn : 0 < n) {α γ : List ℕ}
    (hα : α ∈ compositions n) (hγ : γ ∈ compositions n) :
    doff α (DPN n γ) = (des α).card + ∑ x ∈ des γ, ((des α).filter (fun d => x < d)).card := by
  rw [doff_eq_sum_card_gt hα]
  have hsplit : (Finset.univ : Finset (Fin n)).filter (fun i => DPN n γ i = 0) =
      insert ⟨0, hn⟩ ((Finset.univ : Finset (Fin n)).filter (fun i => i.1 ∈ des γ)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      (HasTouch_DPN hγ).2 i, Fin.ext_iff]
  have hnotmem : (⟨0, hn⟩ : Fin n) ∉ (Finset.univ : Finset (Fin n)).filter (fun i => i.1 ∈ des γ) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h0
    have := Finset.mem_Ico.mp (des_subset_Ico hγ h0)
    omega
  rw [hsplit, Finset.sum_insert hnotmem]
  congr 1
  · congr 1
    ext d
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hd
    exact (Finset.mem_Ico.mp (des_subset_Ico hα hd)).1
  · apply Finset.sum_bij (fun (i : Fin n) _ => i.1)
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro x hx
      have hico := Finset.mem_Ico.mp (des_subset_Ico hγ hx)
      exact ⟨⟨x, hico.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    · intro _ _; rfl

private lemma doff_DPN_reverse_formula {n : ℕ} (hn : 0 < n) {α β : List ℕ}
    (hα : α ∈ compositions n) (hβ : β ∈ compositions n) :
    doff α.reverse (DPN n β.reverse) =
      (des α).card + ∑ x ∈ des β, ((des α).filter (fun d => d < x)).card := by
  rw [doff_DPN_formula hn (reverse_mem_compositions hα) (reverse_mem_compositions hβ),
      des_reverse hα, des_reverse hβ]
  have hinj : Set.InjOn (fun d => n - d) (des α : Set ℕ) := by
    intro a ha b hb hab
    have h1 := Finset.mem_Ico.mp (des_subset_Ico hα ha)
    have h2 := Finset.mem_Ico.mp (des_subset_Ico hα hb)
    dsimp only at hab; omega
  have hinjβ : Set.InjOn (fun d => n - d) (des β : Set ℕ) := by
    intro a ha b hb hab
    have h1 := Finset.mem_Ico.mp (des_subset_Ico hβ ha)
    have h2 := Finset.mem_Ico.mp (des_subset_Ico hβ hb)
    dsimp only at hab; omega
  rw [Finset.card_image_of_injOn hinj, Finset.sum_image hinjβ]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  have hx_ico := Finset.mem_Ico.mp (des_subset_Ico hβ hx)
  have hfilt : ((des α).image (fun d => n - d)).filter (fun d => n - x < d) =
      ((des α).filter (fun d => d < x)).image (fun d => n - d) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨d, hd, rfl⟩, hlt⟩
      have hd_ico := Finset.mem_Ico.mp (des_subset_Ico hα hd)
      exact ⟨d, ⟨hd, by omega⟩, rfl⟩
    · rintro ⟨d, ⟨hd, hlt⟩, rfl⟩
      have hd_ico := Finset.mem_Ico.mp (des_subset_Ico hα hd)
      exact ⟨⟨d, hd, rfl⟩, by omega⟩
  rw [hfilt, Finset.card_image_of_injOn (hinj.mono (by intro d hd; exact (Finset.mem_filter.mp hd).1))]

private lemma sum_card_lt_self (S : Finset ℕ) :
    ∑ x ∈ S, (S.filter (fun d => x < d)).card = S.card.choose 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 : ∀ x ∈ t, ((insert a t).filter (fun d => x < d)).card =
        (t.filter (fun d => x < d)).card + if x < a then 1 else 0 := by
      intro x _
      rw [Finset.filter_insert]
      split_ifs with hlt
      · rw [Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]
      · simp
    have h0 : ((insert a t).filter (fun d => a < d)).card = (t.filter (fun d => a < d)).card := by
      rw [Finset.filter_insert, ite_eq_right_iff.mpr (fun h => absurd h (lt_irrefl a))]
    rw [h0, Finset.sum_congr rfl h1, Finset.sum_add_distrib, ih, Finset.sum_boole]
    have hpart : (t.filter (fun d => a < d)).card + (t.filter (fun x => x < a)).card = t.card := by
      have hdisj : Disjoint (t.filter (fun d => a < d)) (t.filter (fun x => x < a)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        rw [Finset.mem_filter] at h1 h2; omega
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have hne : x ≠ a := fun h => ha (h ▸ hx)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · right; exact ⟨hx, hlt⟩
        · left; exact ⟨hx, hgt⟩
    have hch : (t.card + 1).choose 2 = t.card.choose 2 + t.card := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    simp only [Nat.cast_id]
    omega

private lemma doff_DPN_self {n : ℕ} {α : List ℕ} (hα : α ∈ compositions n) :
    doff α (DPN n α) = α.length.choose 2 := by
  cases n with
  | zero =>
    rw [compositions_zero, Finset.mem_singleton] at hα
    subst hα; simp [doff]
  | succ m =>
    have hn : 0 < m + 1 := Nat.succ_pos m
    rw [doff_DPN_formula hn hα hα, sum_card_lt_self, card_des_of_pos hα hn]
    have hlen : 1 ≤ α.length := length_pos_of_mem_compositions hα hn
    cases h : α.length with
    | zero => omega
    | succ l =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.choose_succ_succ, Nat.choose_one_right]

private lemma doff_append_singleton {n m : ℕ} {α β γ : List ℕ}
    (hα : α ∈ compositions n) (hβ : β ∈ compositions n) (hγ : γ ∈ compositions m) (hm : 0 < m) :
    doff (α ++ [m]) (DPN (n + m) (β ++ γ)) = doff α (DPN n β) + β.length := by
  have hm_mem : [m] ∈ compositions m := by
    rw [mem_compositions_iff]; exact ⟨by simp; omega, by simp⟩
  have hαm : α ++ [m] ∈ compositions (n + m) := by
    rw [mem_compositions_iff] at hα hm_mem ⊢
    exact ⟨fun x hx => by rcases List.mem_append.mp hx with h | h; exact hα.1 x h; exact hm_mem.1 x h,
      by rw [List.sum_append, hα.2, hm_mem.2]⟩
  have hβγ : β ++ γ ∈ compositions (n + m) := by
    rw [mem_compositions_iff] at hβ hγ ⊢
    exact ⟨fun x hx => by rcases List.mem_append.mp hx with h | h; exact hβ.1 x h; exact hγ.1 x h,
      by rw [List.sum_append, hβ.2, hγ.2]⟩
  cases n with
  | zero =>
    rw [compositions_zero, Finset.mem_singleton] at hα hβ
    subst hα; subst hβ
    simp [doff]
  | succ n' =>
    have hn : 0 < n' + 1 := Nat.succ_pos n'
    rw [doff_DPN_formula (by omega) hαm hβγ, doff_DPN_formula hn hα hβ]
    rw [des_append_of_pos hα hm_mem hn hm, des_singleton, Finset.image_empty, Finset.union_empty,
        des_append_of_pos hβ hγ hn hm]
    have hn_not_α : n' + 1 ∉ des α := fun h => by
      have := Finset.mem_Ico.mp (des_subset_Ico hα h); omega
    have hcard_α : (des α ∪ {n' + 1}).card = (des α).card + 1 := by
      rw [Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hn_not_α]
    have hdisj1 : Disjoint (des β) {n' + 1} := by
      rw [Finset.disjoint_singleton_right]
      intro h; have := Finset.mem_Ico.mp (des_subset_Ico hβ h); omega
    have hdisj2 : Disjoint (des β ∪ {n' + 1}) ((des γ).image (· + (n' + 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hx1 hx2
      rcases hx2 with ⟨y, hy, rfl⟩
      have hy_ico := Finset.mem_Ico.mp (des_subset_Ico hγ hy)
      rcases hx1 with hxβ | hxn
      · have hx_ico := Finset.mem_Ico.mp (des_subset_Ico hβ hxβ); omega
      · omega
    rw [hcard_α, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
    have hzero_n : ((des α ∪ {n' + 1}).filter (fun d => n' + 1 < d)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro d hd
      simp only [Finset.mem_union, Finset.mem_singleton] at hd
      rcases hd with hdα | rfl
      · have := Finset.mem_Ico.mp (des_subset_Ico hα hdα); omega
      · omega
    have hzero_γ : ∑ x ∈ (des γ).image (· + (n' + 1)),
        ((des α ∪ {n' + 1}).filter (fun d => x < d)).card = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      have hy_ico := Finset.mem_Ico.mp (des_subset_Ico hγ hy)
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro d hd
      simp only [Finset.mem_union, Finset.mem_singleton] at hd
      rcases hd with hdα | rfl
      · have := Finset.mem_Ico.mp (des_subset_Ico hα hdα); omega
      · omega
    have hβ_step : ∑ x ∈ des β, ((des α ∪ {n' + 1}).filter (fun d => x < d)).card =
        (∑ x ∈ des β, ((des α).filter (fun d => x < d)).card) + (des β).card := by
      have hterm : ∀ x ∈ des β, ((des α ∪ {n' + 1}).filter (fun d => x < d)).card =
          ((des α).filter (fun d => x < d)).card + 1 := by
        intro x hx
        have hx_ico := Finset.mem_Ico.mp (des_subset_Ico hβ hx)
        rw [Finset.union_comm, Finset.singleton_union, Finset.filter_insert,
            ite_eq_left_iff.mpr (fun h => absurd hx_ico.2 h),
            Finset.card_insert_of_notMem (fun h => hn_not_α (Finset.mem_filter.mp h).1)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hzero_n, hzero_γ, hβ_step, add_zero, add_zero]
    have hcardβ := card_des_of_pos hβ hn
    have hlenβ := length_pos_of_mem_compositions hβ hn
    omega

-- Theorem 5.6 (Claim 9)

private lemma BComp_nil {K : Type*} [Field K] (q : K) : BComp q [] = (1 : SymFunc K) := rfl

private lemma BComp_append_singleton {K : Type*} [Field K] (q : K) (α : List ℕ) (m : ℕ) :
    BComp q (α ++ [m]) = Bop q (m : ℤ) (BComp q α) := by
  simp [BComp]

private lemma Bop_zero_P {K : Type*} [Field K] (q : K) (m : ℤ) :
    Bop q m (0 : SymFunc K) = 0 := by
  rw [Bop_eq_sum q m 0 (weightedDeg (0 : SymFunc K)) le_rfl]
  simp

private lemma Bop_sum {K ι : Type*} [Field K] (q : K) (m : ℤ)
    (s : Finset ι) (f : ι → SymFunc K) :
    Bop q m (∑ i ∈ s, f i) = ∑ i ∈ s, Bop q m (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [Bop_zero_P]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Bop_add, ih]

private lemma Bop_one {K : Type*} [Field K] [CharZero K] (q : K) (m : ℕ) :
    Bop q (m : ℤ) (1 : SymFunc K) = eSym K m := by
  rw [Bop_eq_sum q (m : ℤ) 1 0 (weightedDeg_le_of_homDeg homDeg_one)]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_smul,
    Nat.cast_zero, add_zero]
  have h1 : pleth1m q (hSym K 0) = 1 := by
    have hh0 : hSym K 0 = 1 := by simp [hSym]
    rw [hh0]; exact map_one (pleth1m q)
  rw [h1, perpOp_one, LinearMap.id_apply, mul_one, eSymZ,
      ite_eq_left_iff.mpr (fun h => absurd (Int.natCast_nonneg m) h), Int.toNat_natCast]

private lemma Bop_CComp {m : ℕ} (hm : 0 < m) (β : List ℕ) (hpos : ∀ x ∈ β, 1 ≤ x) :
    Bop qVal (m : ℤ) (CComp qVal β) =
      (qVal ^ β.length) • ∑ γ ∈ compositions m, CComp qVal (β ++ γ) := by
  induction β with
  | nil =>
    simp only [CComp_nil, List.length_nil, pow_zero, one_smul, List.nil_append, Bop_one]
    exact prove_claim_5 m
  | cons b t ih =>
    have hb : 1 ≤ b := hpos b (by simp)
    have hgt : (b : ℤ) + (m : ℤ) > 0 := by omega
    rw [CComp_cons, prove_claim_3 (b : ℤ) (m : ℤ) hgt,
        ih (fun x hx => hpos x (List.mem_cons_of_mem b hx)),
        Cop_smul, smul_smul, List.length_cons, pow_succ', Cop_sum]
    rfl

theorem prove_claim_9 : claim_9 := by
  intro n α
  induction α using List.reverseRecOn generalizing n with
  | nil =>
    intro hα
    have hn : n = 0 := by rw [mem_compositions_iff] at hα; simpa using hα.2.symm
    subst hn
    rw [BComp_nil, compositions_zero]
    have hfilt : ({[]} : Finset (List ℕ)).filter (fun β => compLe β []) = {[]} := by
      ext β
      simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl
      exact ⟨rfl, Finset.Subset.rfl⟩
    rw [hfilt]
    simp [doff, CComp]
  | append_singleton α' m ih =>
    intro hα
    rw [mem_compositions_iff] at hα
    have hm : 1 ≤ m := hα.1 m (by simp)
    have hsum : α'.sum + m = n := by simpa [List.sum_append] using hα.2
    let n' := α'.sum
    have hα'_mem : α' ∈ compositions n' := by
      rw [mem_compositions_iff]
      exact ⟨fun x hx => hα.1 x (List.mem_append_left [m] hx), rfl⟩
    rw [BComp_append_singleton, ih n' hα'_mem, Bop_sum]
    have hstep : ∑ β ∈ (compositions n').filter (fun β => compLe β α'),
        Bop qVal (m : ℤ) ((qVal ^ doff α' (DPN n' β)) • CComp qVal β) =
      ∑ β ∈ (compositions n').filter (fun β => compLe β α'),
        ∑ γ ∈ compositions m,
          (qVal ^ doff (α' ++ [m]) (DPN n (β ++ γ))) • CComp qVal (β ++ γ) := by
      apply Finset.sum_congr rfl
      intro β hβ
      rw [Finset.mem_filter] at hβ
      have hβpos : ∀ x ∈ β, 1 ≤ x := (mem_compositions_iff n' β).mp hβ.1 |>.1
      rw [Bop_smul, Bop_CComp hm β hβpos, smul_smul, ← pow_add, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro γ hγ
      have hdoff := doff_append_singleton hα'_mem hβ.1 hγ hm
      have hn_eq : n' + m = n := hsum
      subst hn_eq
      rw [hdoff]
    rw [hstep, Finset.sum_sigma']
    have hα_mem : α' ++ [m] ∈ compositions n := (mem_compositions_iff n _).mpr hα
    apply Finset.sum_bij (fun p _ => p.1 ++ p.2)
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_filter] at hp
      have hβ := (mem_compositions_iff n' p.1).mp hp.1.1
      have hγ := (mem_compositions_iff m p.2).mp hp.2
      rw [Finset.mem_filter, mem_compositions_iff]
      refine ⟨⟨fun x hx => by rcases List.mem_append.mp hx with h | h; exact hβ.1 x h; exact hγ.1 x h,
        by rw [List.sum_append, hβ.2, hγ.2, hsum]⟩, ?_⟩
      refine ⟨by rw [List.sum_append, hβ.2, hγ.2, hsum, ← hα.2], ?_⟩
      cases hα' : α' with
      | nil =>
        rw [List.nil_append, des_singleton]; exact Finset.empty_subset _
      | cons a t =>
        have hn'_pos : 0 < n' := by
          have ha : 1 ≤ a := hα.1 a (by rw [hα']; simp)
          simp only [n', hα', List.sum_cons]; omega
        have hm_mem : [m] ∈ compositions m := (mem_compositions_iff m [m]).mpr ⟨by simp [hm], by simp⟩
        rw [← hα', des_append_of_pos hα'_mem hm_mem hn'_pos hm, des_singleton, Finset.image_empty,
            Finset.union_empty, des_append_of_pos hp.1.1 hp.2 hn'_pos hm]
        intro d hd
        simp only [Finset.mem_union, Finset.mem_singleton] at hd ⊢
        rcases hd with hdα' | rfl
        · left; left; exact hp.1.2.2 hdα'
        · left; right; rfl
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_sigma, Finset.mem_filter] at hp₁ hp₂
      have h1 := (mem_compositions_iff n' p₁.1).mp hp₁.1.1
      have h2 := (mem_compositions_iff n' p₂.1).mp hp₂.1.1
      have hfst : p₁.1 = p₂.1 := by
        have htake : ∀ {l₁ l₂ r₁ r₂ : List ℕ},
            (∀ x ∈ l₁, 1 ≤ x) → (∀ x ∈ l₂, 1 ≤ x) → l₁.sum = l₂.sum → l₁ ++ r₁ = l₂ ++ r₂ → l₁ = l₂ := by
          intro l₁
          induction l₁ with
          | nil =>
            intro l₂ r₁ r₂ _ hpos2 hsum12 _
            cases l₂ with
            | nil => rfl
            | cons b t =>
              have := hpos2 b (by simp); simp only [List.sum_nil, List.sum_cons] at hsum12; omega
          | cons a t₁ iht =>
            intro l₂ r₁ r₂ hpos1 hpos2 hsum12 happ
            cases l₂ with
            | nil =>
              have := hpos1 a (by simp); simp only [List.sum_nil, List.sum_cons] at hsum12; omega
            | cons b t₂ =>
              simp only [List.cons_append, List.cons.injEq] at happ
              rcases happ with ⟨rfl, htapp⟩
              congr 1
              exact iht (fun x hx => hpos1 x (List.mem_cons_of_mem a hx))
                (fun x hx => hpos2 x (List.mem_cons_of_mem a hx))
                (by simp only [List.sum_cons] at hsum12; omega) htapp
        exact htake h1.1 h2.1 (h1.2.trans h2.2.symm) heq
      have hsnd : p₁.2 = p₂.2 := by
        rw [hfst] at heq
        exact List.append_cancel_left heq
      rcases p₁ with ⟨b₁, g₁⟩
      rcases p₂ with ⟨b₂, g₂⟩
      simp only at hfst hsnd
      subst hfst; subst hsnd; rfl
    · intro δ hδ
      rw [Finset.mem_filter] at hδ
      have hδ_comp := (mem_compositions_iff n δ).mp hδ.1
      by_cases hα' : α' = []
      · have hnm : n = m := by simpa [hα'] using hsum.symm
        have hn'0 : n' = 0 := by simp [n', hα']
        refine ⟨⟨[], δ⟩, ?_, by simp⟩
        rw [Finset.mem_sigma, Finset.mem_filter]
        dsimp only
        refine ⟨⟨by rw [hn'0, compositions_zero]; exact Finset.mem_singleton_self [],
          ⟨by simp [hα'], by simp [hα', des]⟩⟩, hnm ▸ hδ.1⟩
      · have hn'_pos : 0 < n' := by
          cases hα'c : α' with
          | nil => exact absurd hα'c hα'
          | cons a t =>
            have ha : 1 ≤ a := hα.1 a (by rw [hα'c]; simp)
            simp only [n', hα'c, List.sum_cons]; omega
        have hm_mem : [m] ∈ compositions m := (mem_compositions_iff m [m]).mpr ⟨by simp [hm], by simp⟩
        have hn'_in_α : n' ∈ des (α' ++ [m]) := by
          rw [des_append_of_pos hα'_mem hm_mem hn'_pos hm]
          simp
        have hn'_in_δ : n' ∈ des δ := hδ.2.2 hn'_in_α
        unfold des at hn'_in_δ
        rcases Finset.mem_image.mp hn'_in_δ with ⟨k, hk, hksum⟩
        rw [Finset.mem_Ico] at hk
        let β := δ.take k
        let γ := δ.drop k
        have hβsum : β.sum = n' := hksum
        have hn'sum : n' + m = n := hsum
        have hβ_mem : β ∈ compositions n' := by
          rw [mem_compositions_iff]
          exact ⟨fun x hx => hδ_comp.1 x (List.mem_of_mem_take hx), hβsum⟩
        have hγ_mem : γ ∈ compositions m := by
          rw [mem_compositions_iff]
          have htot : β.sum + γ.sum = n := by rw [← List.sum_append, List.take_append_drop, hδ_comp.2]
          exact ⟨fun x hx => hδ_comp.1 x (List.mem_of_mem_drop hx), by omega⟩
        have hcompLe : compLe β α' := by
          refine ⟨by rw [hβsum], ?_⟩
          intro d hd
          have hd_ico := Finset.mem_Ico.mp (des_subset_Ico hα'_mem hd)
          have hd_in_α : d ∈ des (α' ++ [m]) := by
            rw [des_append_of_pos hα'_mem hm_mem hn'_pos hm]
            simp [hd]
          have hd_in_δ : d ∈ des (β ++ γ) := by
            rw [List.take_append_drop]; exact hδ.2.2 hd_in_α
          rw [des_append_of_pos hβ_mem hγ_mem hn'_pos hm] at hd_in_δ
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hd_in_δ
          rcases hd_in_δ with (hdβ | hdn) | ⟨y, hy, hyn⟩
          · exact hdβ
          · omega
          · have := Finset.mem_Ico.mp (des_subset_Ico hγ_mem hy); omega
        refine ⟨⟨β, γ⟩, ?_, by dsimp only; exact List.take_append_drop k δ⟩
        rw [Finset.mem_sigma, Finset.mem_filter]
        dsimp only
        exact ⟨⟨hβ_mem, hcompLe⟩, hγ_mem⟩
    · intro _ _; rfl

-- Lemma 5.7 (Claim 10)

theorem prove_claim_10 : claim_10 := by
  intro n α hα γ hγ hγα
  by_cases heq : γ = α
  · subst heq
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    have hsing : (compositions n).filter (fun β => compLe γ β ∧ compLe β γ) = {γ} := by
      ext β
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hβ, h1, h2⟩
        exact des_inj_on_compositions hβ hγ (Finset.Subset.antisymm h1.2 h2.2)
      · rintro rfl
        exact ⟨hγ, ⟨rfl, Finset.Subset.rfl⟩, ⟨rfl, Finset.Subset.rfl⟩⟩
    rw [hsing, Finset.sum_singleton, sub_self, zpow_zero, one_mul,
        doff_DPN_self hγ, doff_DPN_self (reverse_mem_compositions hγ), List.length_reverse]
    simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h heq)]
    have hn : 0 < n := by
      cases n with
      | zero =>
        rw [compositions_zero, Finset.mem_singleton] at hα hγ
        exact absurd (hγ.trans hα.symm) heq
      | succ m => exact Nat.succ_pos m
    have hdiff_ne : (des γ \ des α).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact heq (des_inj_on_compositions hγ hα (Finset.Subset.antisymm hempty hγα.2))
    let i₁ := (des γ \ des α).min' hdiff_ne
    have hi₁_mem : i₁ ∈ des γ \ des α := Finset.min'_mem _ hdiff_ne
    have hi₁_γ : i₁ ∈ des γ := (Finset.mem_sdiff.mp hi₁_mem).1
    have hi₁_not_α : i₁ ∉ des α := (Finset.mem_sdiff.mp hi₁_mem).2
    let T := (compositions n).filter (fun β => compLe γ β ∧ compLe β α)
    let T_in := T.filter (fun β => i₁ ∈ des β)
    let T_out := T.filter (fun β => i₁ ∉ des β)
    let f : List ℕ → QT := fun β =>
      ((-1 : QT) ^ ((α.length : ℤ) - (β.length : ℤ))) *
        qVal ^ (((α.length : ℤ) - (β.length : ℤ)) +
          (doff β (DPN n γ) : ℤ) - (doff α.reverse (DPN n β.reverse) : ℤ))
    have hpart : T = T_in ∪ T_out := by
      ext β; simp only [T_in, T_out, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint T_in T_out := by
      rw [Finset.disjoint_left]; intro β h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    change ∑ β ∈ T, f β = 0
    rw [hpart, Finset.sum_union hdisj]
    suffices hcancel : ∑ β ∈ T_in, f β = - ∑ β ∈ T_out, f β by
      rw [hcancel, neg_add_cancel]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_bij (fun β _ => compOfDes n (des β \ {i₁}))
    · intro β hβ
      rw [Finset.mem_filter] at hβ
      have hβT := Finset.mem_filter.mp hβ.1
      have hsubIco : des β \ {i₁} ⊆ Finset.Ico 1 n :=
        Finset.Subset.trans Finset.sdiff_subset (des_subset_Ico hβT.1)
      have hcd := compOfDes_mem_and_des hn hsubIco
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨hcd.1, ⟨?_, ?_⟩⟩, ?_⟩
      · refine ⟨by rw [((mem_compositions_iff n _).mp hγ).2, ((mem_compositions_iff n _).mp hcd.1).2], ?_⟩
        rw [hcd.2]
        exact Finset.Subset.trans Finset.sdiff_subset hβT.2.1.2
      · refine ⟨by rw [((mem_compositions_iff n _).mp hcd.1).2, ((mem_compositions_iff n _).mp hα).2], ?_⟩
        rw [hcd.2]
        intro d hd
        exact Finset.mem_sdiff.mpr ⟨hβT.2.2.2 hd, by simp; intro heqd; exact hi₁_not_α (heqd ▸ hd)⟩
      · rw [hcd.2]; simp
    · intro β₁ hβ₁ β₂ hβ₂ heq'
      rw [Finset.mem_filter] at hβ₁ hβ₂
      have h1T := Finset.mem_filter.mp hβ₁.1
      have h2T := Finset.mem_filter.mp hβ₂.1
      have hcd1 := compOfDes_mem_and_des hn (S := des β₁ \ {i₁})
        (Finset.Subset.trans Finset.sdiff_subset (des_subset_Ico h1T.1))
      have hcd2 := compOfDes_mem_and_des hn (S := des β₂ \ {i₁})
        (Finset.Subset.trans Finset.sdiff_subset (des_subset_Ico h2T.1))
      have hdes_eq : des β₁ \ {i₁} = des β₂ \ {i₁} := by
        rw [← hcd1.2, ← hcd2.2, heq']
      apply des_inj_on_compositions h1T.1 h2T.1
      ext x
      by_cases hx : x = i₁
      · subst hx; exact ⟨fun _ => hβ₂.2, fun _ => hβ₁.2⟩
      · have h1x : x ∈ des β₁ ↔ x ∈ des β₁ \ {i₁} := by simp [hx]
        have h2x : x ∈ des β₂ ↔ x ∈ des β₂ \ {i₁} := by simp [hx]
        rw [h1x, h2x, hdes_eq]
    · intro β' hβ'
      rw [Finset.mem_filter] at hβ'
      have hβ'T := Finset.mem_filter.mp hβ'.1
      have hsubIco : insert i₁ (des β') ⊆ Finset.Ico 1 n := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact des_subset_Ico hγ hi₁_γ
        · exact des_subset_Ico hβ'T.1 hx'
      have hcd := compOfDes_mem_and_des hn hsubIco
      refine ⟨compOfDes n (insert i₁ (des β')), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨hcd.1, ⟨?_, ?_⟩⟩, by rw [hcd.2]; exact Finset.mem_insert_self _ _⟩
        · refine ⟨by rw [((mem_compositions_iff n _).mp hγ).2, ((mem_compositions_iff n _).mp hcd.1).2], ?_⟩
          rw [hcd.2]
          intro d hd
          rcases Finset.mem_insert.mp hd with rfl | hd'
          · exact hi₁_γ
          · exact hβ'T.2.1.2 hd'
        · refine ⟨by rw [((mem_compositions_iff n _).mp hcd.1).2, ((mem_compositions_iff n _).mp hα).2], ?_⟩
          rw [hcd.2]
          exact Finset.Subset.trans hβ'T.2.2.2 (Finset.subset_insert _ _)
      · have hsdiff : des (compOfDes n (insert i₁ (des β'))) \ {i₁} = des β' := by
          rw [hcd.2]
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | h, hne⟩
            · exact absurd rfl hne
            · exact h
          · intro h; exact ⟨Or.inr h, fun heq' => hβ'.2 (heq' ▸ h)⟩
        rw [hsdiff]
        have hcd' := compOfDes_mem_and_des hn (des_subset_Ico hβ'T.1)
        exact des_inj_on_compositions hcd'.1 hβ'T.1 hcd'.2
    · intro β hβ
      rw [Finset.mem_filter] at hβ
      have hβT := Finset.mem_filter.mp hβ.1
      let β' := compOfDes n (des β \ {i₁})
      have hcd := compOfDes_mem_and_des hn (S := des β \ {i₁})
        (Finset.Subset.trans Finset.sdiff_subset (des_subset_Ico hβT.1))
      have hβ'_mem : β' ∈ compositions n := hcd.1
      have hβ'_des : des β' = des β \ {i₁} := hcd.2
      have hi₁_not_β' : i₁ ∉ des β' := by rw [hβ'_des]; simp
      have hdes_ins : des β = insert i₁ (des β') := by
        rw [hβ'_des]
        ext x
        by_cases hx : x = i₁
        · subst hx; simp [hβ.2]
        · simp [hx]
      have hlen_rel : β.length = β'.length + 1 := by
        have h1 := card_des_of_pos hβT.1 hn
        have h2 := card_des_of_pos hβ'_mem hn
        have hl1 := length_pos_of_mem_compositions hβT.1 hn
        have hl2 := length_pos_of_mem_compositions hβ'_mem hn
        rw [hdes_ins, Finset.card_insert_of_notMem hi₁_not_β'] at h1
        omega
      have hlt_eq : (des γ).filter (fun x => x < i₁) = (des α).filter (fun x => x < i₁) := by
        ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hxγ, hxlt⟩
          refine ⟨?_, hxlt⟩
          by_contra hxα
          have hmem : x ∈ des γ \ des α := Finset.mem_sdiff.mpr ⟨hxγ, hxα⟩
          have hle := Finset.min'_le _ x hmem
          change i₁ ≤ x at hle
          omega
        · rintro ⟨hxα, hxlt⟩
          exact ⟨hγα.2 hxα, hxlt⟩
      have hdoff1 : doff β (DPN n γ) =
          doff β' (DPN n γ) + 1 + ((des α).filter (fun d => d < i₁)).card := by
        rw [doff_DPN_formula hn hβT.1 hγ, doff_DPN_formula hn hβ'_mem hγ, hdes_ins,
            Finset.card_insert_of_notMem hi₁_not_β']
        have hterm : ∀ x ∈ des γ,
            ((insert i₁ (des β')).filter (fun d => x < d)).card =
            ((des β').filter (fun d => x < d)).card + if x < i₁ then 1 else 0 := by
          intro x _
          rw [Finset.filter_insert]
          split_ifs with hlt
          · rw [Finset.card_insert_of_notMem (fun h => hi₁_not_β' (Finset.mem_filter.mp h).1)]
          · simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, hlt_eq]
        omega
      have hdoff2 : doff α.reverse (DPN n β.reverse) =
          doff α.reverse (DPN n β'.reverse) + ((des α).filter (fun d => d < i₁)).card := by
        rw [doff_DPN_reverse_formula hn hα hβT.1, doff_DPN_reverse_formula hn hα hβ'_mem,
            hdes_ins, Finset.sum_insert hi₁_not_β']
        omega
      have hexp : ((α.length : ℤ) - (β.length : ℤ)) +
          (doff β (DPN n γ) : ℤ) - (doff α.reverse (DPN n β.reverse) : ℤ) =
        ((α.length : ℤ) - (β'.length : ℤ)) +
          (doff β' (DPN n γ) : ℤ) - (doff α.reverse (DPN n β'.reverse) : ℤ) := by
        omega
      have hsign : (-1 : QT) ^ ((α.length : ℤ) - (β.length : ℤ)) =
          -((-1 : QT) ^ ((α.length : ℤ) - (β'.length : ℤ))) := by
        have hsub : (α.length : ℤ) - (β.length : ℤ) = ((α.length : ℤ) - (β'.length : ℤ)) + (-1) := by
          omega
        rw [hsub, zpow_add₀ (by norm_num : (-1 : QT) ≠ 0)]
        norm_num
      change f β = -(f β')
      simp only [f, hexp, hsign, neg_mul]

-- Theorem 5.8 (Claim 11)

theorem prove_claim_11 : claim_11 := by
  intro n α hα
  symm
  have hsub : ∑ β ∈ (compositions n).filter (fun β => compLe β α),
      (((-qVal) ^ ((α.length : ℤ) - (β.length : ℤ))) *
        qVal ^ (-(doff α.reverse (DPN n β.reverse) : ℤ))) • BComp qVal β =
    ∑ β ∈ (compositions n).filter (fun β => compLe β α),
      ∑ γ ∈ (compositions n).filter (fun γ => compLe γ β),
        (((-1 : QT) ^ ((α.length : ℤ) - (β.length : ℤ))) *
          qVal ^ (((α.length : ℤ) - (β.length : ℤ)) +
            (doff β (DPN n γ) : ℤ) - (doff α.reverse (DPN n β.reverse) : ℤ))) • CComp qVal γ := by
    apply Finset.sum_congr rfl
    intro β hβ
    rw [prove_claim_9 n β (Finset.mem_filter.mp hβ).1, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro γ _
    rw [smul_smul]
    congr 1
    have hneg : (-qVal) ^ ((α.length : ℤ) - (β.length : ℤ)) =
        (-1 : QT) ^ ((α.length : ℤ) - (β.length : ℤ)) *
          qVal ^ ((α.length : ℤ) - (β.length : ℤ)) := by
      rw [← mul_zpow]; simp
    rw [hneg, mul_assoc, mul_assoc, ← zpow_natCast qVal (doff β (DPN n γ)),
        ← zpow_add₀ qVal_ne_zero, ← zpow_add₀ qVal_ne_zero]
    congr 2; ring
  rw [hsub]
  have hswap : ∑ β ∈ (compositions n).filter (fun β => compLe β α),
      ∑ γ ∈ (compositions n).filter (fun γ => compLe γ β),
        (((-1 : QT) ^ ((α.length : ℤ) - (β.length : ℤ))) *
          qVal ^ (((α.length : ℤ) - (β.length : ℤ)) +
            (doff β (DPN n γ) : ℤ) - (doff α.reverse (DPN n β.reverse) : ℤ))) • CComp qVal γ =
    ∑ γ ∈ (compositions n).filter (fun γ => compLe γ α),
      (∑ β ∈ (compositions n).filter (fun β => compLe γ β ∧ compLe β α),
        ((-1 : QT) ^ ((α.length : ℤ) - (β.length : ℤ))) *
          qVal ^ (((α.length : ℤ) - (β.length : ℤ)) +
            (doff β (DPN n γ) : ℤ) - (doff α.reverse (DPN n β.reverse) : ℤ))) • CComp qVal γ := by
    have hL : ∑ β ∈ (compositions n).filter (fun β => compLe β α),
        ∑ γ ∈ (compositions n).filter (fun γ => compLe γ β),
          (((-1 : QT) ^ ((α.length : ℤ) - (β.length : ℤ))) *
            qVal ^ (((α.length : ℤ) - (β.length : ℤ)) +
              (doff β (DPN n γ) : ℤ) - (doff α.reverse (DPN n β.reverse) : ℤ))) • CComp qVal γ =
      ∑ β ∈ (compositions n).filter (fun β => compLe β α),
        ∑ γ ∈ (compositions n).filter (fun γ => compLe γ α),
          if compLe γ β then
            (((-1 : QT) ^ ((α.length : ℤ) - (β.length : ℤ))) *
              qVal ^ (((α.length : ℤ) - (β.length : ℤ)) +
                (doff β (DPN n γ) : ℤ) - (doff α.reverse (DPN n β.reverse) : ℤ))) • CComp qVal γ
          else 0 := by
      apply Finset.sum_congr rfl
      intro β hβ
      rw [← Finset.sum_filter]
      congr 1
      ext γ
      simp only [Finset.mem_filter]
      constructor
      · intro h; exact ⟨⟨h.1, ⟨h.2.1.trans (Finset.mem_filter.mp hβ).2.1,
          Finset.Subset.trans (Finset.mem_filter.mp hβ).2.2 h.2.2⟩⟩, h.2⟩
      · intro h; exact ⟨h.1.1, h.2⟩
    rw [hL, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro γ _
    rw [Finset.sum_smul, ← Finset.sum_filter]
    congr 1
    ext β
    simp only [Finset.mem_filter]
    tauto
  rw [hswap]
  rw [Finset.sum_eq_single α]
  · rw [prove_claim_10 n α hα α hα ⟨rfl, Finset.Subset.rfl⟩, if_pos rfl, one_smul]
  · intro γ hγ hne
    rw [Finset.mem_filter] at hγ
    rw [prove_claim_10 n α hα γ hγ.1 hγ.2, ite_eq_right_iff.mpr (fun h => absurd h hne), zero_smul]
  · intro hnot
    exfalso
    exact hnot (Finset.mem_filter.mpr ⟨hα, ⟨rfl, Finset.Subset.rfl⟩⟩)

-- Dyck path touch-point decomposition and Claims 12 & 13

private lemma exists_unique_HasTouch {n : ℕ} {D : Fin n → ℕ} (hD : D ∈ dyckPaths n) :
    ∃! β, β ∈ compositions n ∧ HasTouch D β := by
  have hisD : IsDyckPath n D := (Finset.mem_filter.mp hD).2
  cases n with
  | zero =>
    refine ⟨[], ⟨by rw [compositions_zero]; exact Finset.mem_singleton_self [],
      ⟨⟨by simp, by simp⟩, fun i => Fin.elim0 i⟩⟩, ?_⟩
    rintro β ⟨hβ, _⟩
    rw [compositions_zero, Finset.mem_singleton] at hβ
    exact hβ
  | succ m =>
    have hn : 0 < m + 1 := Nat.succ_pos m
    let S : Finset ℕ :=
      ((Finset.univ : Finset (Fin (m + 1))).filter (fun i => D i = 0 ∧ 0 < i.1)).image Fin.val
    have hS : S ⊆ Finset.Ico 1 (m + 1) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_Ico]; exact ⟨hi.2.2, i.2⟩
    have hcd := compOfDes_mem_and_des hn hS
    refine ⟨compOfDes (m + 1) S, ⟨hcd.1, ⟨(mem_compositions_iff _ _).mp hcd.1, ?_⟩⟩, ?_⟩
    · intro i
      rw [hcd.2]
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h0
        by_cases hi0 : i.1 = 0
        · left; exact hi0
        · right; exact ⟨i, ⟨h0, Nat.pos_of_ne_zero hi0⟩, rfl⟩
      · rintro (hi0 | ⟨j, ⟨hj0, _⟩, hji⟩)
        · have heq : i = ⟨0, hn⟩ := Fin.ext hi0
          rw [heq]; exact hisD.1 hn
        · have heq : i = j := Fin.ext hji.symm
          rw [heq]; exact hj0
    · rintro β ⟨hβ, ht⟩
      apply des_inj_on_compositions hβ hcd.1
      rw [hcd.2]
      ext x
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        have hico := Finset.mem_Ico.mp (des_subset_Ico hβ hx)
        refine ⟨⟨x, hico.2⟩, ⟨(ht.2 ⟨x, hico.2⟩).mpr (Or.inr hx), hico.1⟩, rfl⟩
      · rintro ⟨i, ⟨hi0, hipos⟩, rfl⟩
        rcases (ht.2 i).mp hi0 with h0 | hdes
        · omega
        · exact hdes

private lemma dyckLe_DPN_iff {n : ℕ} {D : Fin n → ℕ} (hD : D ∈ dyckPaths n)
    {α β : List ℕ} (hα : α ∈ compositions n) (hβ : β ∈ compositions n) (ht : HasTouch D β) :
    dyckLe D (DPN n α) ↔ compLe β α := by
  have hisD : IsDyckPath n D := (Finset.mem_filter.mp hD).2
  have hαc := (mem_compositions_iff n α).mp hα
  have hβc := (mem_compositions_iff n β).mp hβ
  constructor
  · intro hle
    refine ⟨hβc.2.trans hαc.2.symm, ?_⟩
    intro d hd
    have hico := Finset.mem_Ico.mp (des_subset_Ico hα hd)
    have hdp0 : DPN n α ⟨d, hico.2⟩ = 0 := ((HasTouch_DPN hα).2 ⟨d, hico.2⟩).mpr (Or.inr hd)
    have hd0 : D ⟨d, hico.2⟩ = 0 := Nat.eq_zero_of_le_zero (hdp0 ▸ hle ⟨d, hico.2⟩)
    rcases (ht.2 ⟨d, hico.2⟩).mp hd0 with h0 | hdβ
    · dsimp only at h0; omega
    · exact hdβ
  · intro hle
    intro i
    rcases i with ⟨k, hk⟩
    induction k with
    | zero =>
      have h0 : D ⟨0, hk⟩ = 0 := hisD.1 hk
      rw [h0]; exact Nat.zero_le _
    | succ k' ih =>
      by_cases hmem : k' + 1 ∈ des α
      · have hmemβ : k' + 1 ∈ des β := hle.2 hmem
        have h0 : D ⟨k' + 1, hk⟩ = 0 := (ht.2 ⟨k' + 1, hk⟩).mpr (Or.inr hmemβ)
        rw [h0]; exact Nat.zero_le _
      · have hstepD : D ⟨k' + 1, hk⟩ ≤ D ⟨k', by omega⟩ + 1 := hisD.2 ⟨k', by omega⟩ hk
        have hstepDP : DPN n α ⟨k' + 1, hk⟩ = DPN n α ⟨k', by omega⟩ + 1 := by
          unfold DPN
          exact DPList_getD_succ α hαc.1 (by rw [hαc.2]; exact hk) hmem
        have hih := ih (by omega)
        omega

private lemma conj_equiv_abstract {M : ℕ → Type*}
    [∀ n, AddCommGroup (M n)] [∀ n, Module QT (M n)]
    (Φ : ∀ n, SymFunc QT →ₗ[QT] M n) (W : ∀ n, (Fin n → ℕ) → M n) :
    (∀ n, ∀ α ∈ compositions n,
      Φ n (CComp qVal α) = ∑ D ∈ (dyckPaths n).filter (fun D => HasTouch D α), W n D) ↔
    (∀ n, ∀ α ∈ compositions n,
      Φ n (BComp qVal α) =
        ∑ D ∈ (dyckPaths n).filter (fun D => dyckLe D (DPN n α)), (qVal ^ doff α D) • W n D) := by
  constructor
  · intro hC n α hα
    rw [prove_claim_9 n α hα, map_sum]
    have hstep : ∑ β ∈ (compositions n).filter (fun β => compLe β α),
        Φ n ((qVal ^ doff α (DPN n β)) • CComp qVal β) =
      ∑ β ∈ (compositions n).filter (fun β => compLe β α),
        ∑ D ∈ (dyckPaths n).filter (fun D => HasTouch D β), (qVal ^ doff α D) • W n D := by
      apply Finset.sum_congr rfl
      intro β hβ
      rw [Finset.mem_filter] at hβ
      rw [map_smul, hC n β hβ.1, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro D hD
      rw [doff_eq_of_HasTouch hα hβ.1 (Finset.mem_filter.mp hD).2]
    rw [hstep, ← Finset.sum_biUnion]
    · congr 1
      ext D
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨β, ⟨hβ, hβα⟩, hD, ht⟩
        exact ⟨hD, (dyckLe_DPN_iff hD hα hβ ht).mpr hβα⟩
      · rintro ⟨hD, hle⟩
        obtain ⟨β, ⟨hβ, ht⟩, _⟩ := exists_unique_HasTouch hD
        exact ⟨β, ⟨hβ, (dyckLe_DPN_iff hD hα hβ ht).mp hle⟩, hD, ht⟩
    · intro β₁ hβ₁ β₂ hβ₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro D hD1 hD2
      rw [Finset.mem_coe, Finset.mem_filter] at hβ₁ hβ₂
      rw [Finset.mem_filter] at hD1 hD2
      obtain ⟨β0, _, huniq⟩ := exists_unique_HasTouch hD1.1
      have e1 := huniq β₁ ⟨hβ₁.1, hD1.2⟩
      have e2 := huniq β₂ ⟨hβ₂.1, hD2.2⟩
      exact hne (e1.trans e2.symm)
  · intro hB n α hα
    rw [prove_claim_11 n α hα, map_sum]
    have hstep : ∑ β ∈ (compositions n).filter (fun β => compLe β α),
        Φ n ((((-qVal) ^ ((α.length : ℤ) - (β.length : ℤ))) *
          qVal ^ (-(doff α.reverse (DPN n β.reverse) : ℤ))) • BComp qVal β) =
      ∑ β ∈ (compositions n).filter (fun β => compLe β α),
        ∑ D ∈ (dyckPaths n).filter (fun D => dyckLe D (DPN n β)),
          (((-1 : QT) ^ ((α.length : ℤ) - (β.length : ℤ))) *
            qVal ^ (((α.length : ℤ) - (β.length : ℤ)) +
              (doff β D : ℤ) - (doff α.reverse (DPN n β.reverse) : ℤ))) • W n D := by
      apply Finset.sum_congr rfl
      intro β hβ
      rw [map_smul, hB n β (Finset.mem_filter.mp hβ).1, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro D _
      rw [smul_smul]
      congr 1
      have hneg : (-qVal) ^ ((α.length : ℤ) - (β.length : ℤ)) =
          (-1 : QT) ^ ((α.length : ℤ) - (β.length : ℤ)) *
            qVal ^ ((α.length : ℤ) - (β.length : ℤ)) := by
        rw [← mul_zpow]; simp
      rw [hneg, mul_assoc, mul_assoc, ← zpow_natCast qVal (doff β D),
          ← zpow_add₀ qVal_ne_zero, ← zpow_add₀ qVal_ne_zero]
      congr 2; ring
    rw [hstep]
    have hswap : ∑ β ∈ (compositions n).filter (fun β => compLe β α),
        ∑ D ∈ (dyckPaths n).filter (fun D => dyckLe D (DPN n β)),
          (((-1 : QT) ^ ((α.length : ℤ) - (β.length : ℤ))) *
            qVal ^ (((α.length : ℤ) - (β.length : ℤ)) +
              (doff β D : ℤ) - (doff α.reverse (DPN n β.reverse) : ℤ))) • W n D =
      ∑ D ∈ (dyckPaths n).filter (fun D => dyckLe D (DPN n α)),
        (∑ β ∈ (compositions n).filter (fun β => compLe β α ∧ dyckLe D (DPN n β)),
          ((-1 : QT) ^ ((α.length : ℤ) - (β.length : ℤ))) *
            qVal ^ (((α.length : ℤ) - (β.length : ℤ)) +
              (doff β D : ℤ) - (doff α.reverse (DPN n β.reverse) : ℤ))) • W n D := by
      have hL : ∑ β ∈ (compositions n).filter (fun β => compLe β α),
          ∑ D ∈ (dyckPaths n).filter (fun D => dyckLe D (DPN n β)),
            (((-1 : QT) ^ ((α.length : ℤ) - (β.length : ℤ))) *
              qVal ^ (((α.length : ℤ) - (β.length : ℤ)) +
                (doff β D : ℤ) - (doff α.reverse (DPN n β.reverse) : ℤ))) • W n D =
        ∑ β ∈ (compositions n).filter (fun β => compLe β α),
          ∑ D ∈ (dyckPaths n).filter (fun D => dyckLe D (DPN n α)),
            if dyckLe D (DPN n β) then
              (((-1 : QT) ^ ((α.length : ℤ) - (β.length : ℤ))) *
                qVal ^ (((α.length : ℤ) - (β.length : ℤ)) +
                  (doff β D : ℤ) - (doff α.reverse (DPN n β.reverse) : ℤ))) • W n D
            else 0 := by
        apply Finset.sum_congr rfl
        intro β hβ
        rw [Finset.mem_filter] at hβ
        rw [← Finset.sum_filter]
        congr 1
        ext D
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hD, hle⟩
          obtain ⟨γ, ⟨hγ, ht⟩, _⟩ := exists_unique_HasTouch hD
          have hγβ := (dyckLe_DPN_iff hD hβ.1 hγ ht).mp hle
          have hγα : compLe γ α := ⟨hγβ.1.trans hβ.2.1, Finset.Subset.trans hβ.2.2 hγβ.2⟩
          exact ⟨⟨hD, (dyckLe_DPN_iff hD hα hγ ht).mpr hγα⟩, hle⟩
        · rintro ⟨⟨hD, _⟩, hle⟩; exact ⟨hD, hle⟩
      rw [hL, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro D _
      rw [Finset.sum_smul, ← Finset.sum_filter]
      congr 1
      ext β
      simp only [Finset.mem_filter]
      tauto
    rw [hswap]
    have hcoeff : ∑ D ∈ (dyckPaths n).filter (fun D => dyckLe D (DPN n α)),
        (∑ β ∈ (compositions n).filter (fun β => compLe β α ∧ dyckLe D (DPN n β)),
          ((-1 : QT) ^ ((α.length : ℤ) - (β.length : ℤ))) *
            qVal ^ (((α.length : ℤ) - (β.length : ℤ)) +
              (doff β D : ℤ) - (doff α.reverse (DPN n β.reverse) : ℤ))) • W n D =
      ∑ D ∈ (dyckPaths n).filter (fun D => dyckLe D (DPN n α)),
        if HasTouch D α then W n D else 0 := by
      apply Finset.sum_congr rfl
      intro D hD
      rw [Finset.mem_filter] at hD
      obtain ⟨γ, ⟨hγ, ht⟩, huniq⟩ := exists_unique_HasTouch hD.1
      have hγα : compLe γ α := (dyckLe_DPN_iff hD.1 hα hγ ht).mp hD.2
      have hfilt_eq : (compositions n).filter (fun β => compLe β α ∧ dyckLe D (DPN n β)) =
          (compositions n).filter (fun β => compLe γ β ∧ compLe β α) := by
        ext β
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hβ, hβα, hle⟩; exact ⟨hβ, (dyckLe_DPN_iff hD.1 hβ hγ ht).mp hle, hβα⟩
        · rintro ⟨hβ, hγβ, hβα⟩; exact ⟨hβ, hβα, (dyckLe_DPN_iff hD.1 hβ hγ ht).mpr hγβ⟩
      have hdoff_eq : ∑ β ∈ (compositions n).filter (fun β => compLe γ β ∧ compLe β α),
          ((-1 : QT) ^ ((α.length : ℤ) - (β.length : ℤ))) *
            qVal ^ (((α.length : ℤ) - (β.length : ℤ)) +
              (doff β D : ℤ) - (doff α.reverse (DPN n β.reverse) : ℤ)) =
        ∑ β ∈ (compositions n).filter (fun β => compLe γ β ∧ compLe β α),
          ((-1 : QT) ^ ((α.length : ℤ) - (β.length : ℤ))) *
            qVal ^ (((α.length : ℤ) - (β.length : ℤ)) +
              (doff β (DPN n γ) : ℤ) - (doff α.reverse (DPN n β.reverse) : ℤ)) := by
        apply Finset.sum_congr rfl
        intro β hβ
        rw [doff_eq_of_HasTouch (Finset.mem_filter.mp hβ).1 hγ ht]
      rw [hfilt_eq, hdoff_eq, prove_claim_10 n α hα γ hγ hγα]
      by_cases hγα_eq : γ = α
      · subst hγα_eq
        rw [if_pos rfl, one_smul, ite_eq_left_iff.mpr (fun h => absurd ht h)]
      · have hnot : ¬ HasTouch D α := fun htα => hγα_eq (huniq α ⟨hα, htα⟩).symm
        rw [ite_eq_right_iff.mpr (fun h => absurd h hγα_eq), zero_smul,
            ite_eq_right_iff.mpr (fun h => absurd h hnot)]
    rw [hcoeff, ← Finset.sum_filter]
    congr 1
    ext D
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hD, _⟩, ht⟩; exact ⟨hD, ht⟩
    · rintro ⟨hD, ht⟩; exact ⟨⟨hD, (dyckLe_DPN_iff hD hα hα ht).mpr ⟨rfl, Finset.Subset.rfl⟩⟩, ht⟩

private noncomputable def hallInnerLeftLin (g : SymFunc QT) : SymFunc QT →ₗ[QT] QT where
  toFun f := hallInner f g
  map_add' f₁ f₂ := by
    let S := f₁.support ∪ f₂.support
    have heq : ∀ f : SymFunc QT, f.support ⊆ S →
        hallInner f g = ∑ m ∈ S, f.coeff m * g.coeff m * zFactor QT m := by
      intro f hf
      unfold hallInner
      apply Finset.sum_subset hf
      intro m _ hnot
      rw [MvPolynomial.mem_support_iff, not_not] at hnot
      rw [hnot, zero_mul, zero_mul]
    rw [heq (f₁ + f₂) (Finset.Subset.trans MvPolynomial.support_add Finset.Subset.rfl),
        heq f₁ Finset.subset_union_left, heq f₂ Finset.subset_union_right,
        ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [MvPolynomial.coeff_add]
    ring
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_mul]
    have hsub : (c • f).support ⊆ f.support := MvPolynomial.support_smul
    unfold hallInner
    rw [Finset.mul_sum]
    rw [Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro m _
      rw [MvPolynomial.coeff_smul, smul_eq_mul]; ring
    · intro m _ hnot
      rw [MvPolynomial.mem_support_iff, not_not] at hnot
      rw [hnot, zero_mul, zero_mul]

theorem prove_claim_12 : claim_12 := by
  intro _ nabla _ _
  have h := conj_equiv_abstract
    (M := fun n => MvPolynomial (Fin n) QT)
    (fun n => (evalVars QT n).toLinearMap.comp nabla)
    (fun n D => ∑ w ∈ parkingWords D,
      (tVal ^ area D * qVal ^ dinvWord D w) • wordMonom QT w)
  have hB_eq : (∀ n, ∀ α ∈ compositions n,
      ((evalVars QT n).toLinearMap.comp nabla) (BComp qVal α) =
        ∑ D ∈ (dyckPaths n).filter (fun D => dyckLe D (DPN n α)),
          (qVal ^ doff α D) • ∑ w ∈ parkingWords D,
            (tVal ^ area D * qVal ^ dinvWord D w) • wordMonom QT w) ↔ ConjCombBa nabla := by
    unfold ConjCombBa
    apply forall_congr'; intro n
    apply forall_congr'; intro α
    apply imp_congr_right; intro _
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    constructor <;> intro heq <;> rw [heq] <;>
    · apply Finset.sum_congr rfl; intro D _
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl; intro w _
      rw [smul_smul, pow_add]
      congr 1; ring
  exact h.trans hB_eq

theorem prove_claim_13 : claim_13 := by
  intro _ nabla _ _
  have h := conj_equiv_abstract
    (M := fun _ => QT)
    (fun n => (hallInnerLeftLin (eSym QT n)).comp nabla)
    (fun n D => tVal ^ area D * qVal ^ dinv D)
  have hB_eq : (∀ n, ∀ α ∈ compositions n,
      ((hallInnerLeftLin (eSym QT n)).comp nabla) (BComp qVal α) =
        ∑ D ∈ (dyckPaths n).filter (fun D => dyckLe D (DPN n α)),
          (qVal ^ doff α D) • (tVal ^ area D * qVal ^ dinv D)) ↔ ConjBelowCI nabla := by
    unfold ConjBelowCI
    apply forall_congr'; intro n
    apply forall_congr'; intro α
    apply imp_congr_right; intro _
    simp only [LinearMap.comp_apply, hallInnerLeftLin, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    constructor <;> intro heq <;> rw [heq] <;>
    · apply Finset.sum_congr rfl; intro D _
      rw [pow_add]; ring
  exact (h.trans hB_eq).symm

end Audit.A3067
