import Mathlib

set_option autoImplicit false

namespace Audit.A3004

open scoped BigOperators Classical

abbrev GogCell (n : ℕ) :=
  {p : ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ n + 1}

def IsGogTriangle (n : ℕ) (a : GogCell n → ℕ) : Prop :=
  (∀ p : GogCell n, 1 ≤ a p) ∧
  (∀ j : ℕ, (hj : 1 ≤ j) → (hjn : 1 + j ≤ n + 1) →
    a ⟨(1, j), ⟨le_rfl, hj, hjn⟩⟩ = j) ∧
  (∀ i j : ℕ, (hi : 1 ≤ i) → (hj : 1 ≤ j) → (h : i + (j + 1) ≤ n + 1) →
    a ⟨(i, j), ⟨hi, hj, by omega⟩⟩ < a ⟨(i, j + 1), ⟨hi, by omega, h⟩⟩) ∧
  (∀ i j : ℕ, (hi : 1 ≤ i) → (hj : 1 ≤ j) → (h : i + (j + 1) ≤ n + 1) →
    a ⟨(i, j), ⟨hi, hj, by omega⟩⟩ ≤ a ⟨(i + 1, j), ⟨by omega, hj, by omega⟩⟩ ∧
    a ⟨(i + 1, j), ⟨by omega, hj, by omega⟩⟩ ≤ a ⟨(i, j + 1), ⟨hi, by omega, h⟩⟩)

abbrev GogTrapCell (n k : ℕ) :=
  {p : ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ k ∧ p.1 + p.2 ≤ n + 1}

def IsGogTrapezoid (n k : ℕ) (t : GogTrapCell n k → ℕ) : Prop :=
  ∃ a : GogCell n → ℕ, IsGogTriangle n a ∧
    ∀ p : GogTrapCell n k, t p = a ⟨p.1, ⟨p.2.1, p.2.2.1, p.2.2.2.2⟩⟩

abbrev MagogTrapCell (n k : ℕ) :=
  {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ k ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ n + 1}

def IsMagogTrapezoid (n k : ℕ) (c : MagogTrapCell n k → ℕ) : Prop :=
  (∀ p : MagogTrapCell n k, 1 ≤ c p ∧ c p ≤ p.1.2) ∧
  (∀ i j : ℕ, (hi : 1 ≤ i) → (hik : i + 1 ≤ k) → (hj : 1 ≤ j) → (h : (i + 1) + j ≤ n + 1) →
    c ⟨(i + 1, j), ⟨by omega, hik, hj, h⟩⟩ ≤ c ⟨(i, j), ⟨hi, by omega, hj, by omega⟩⟩) ∧
  (∀ i j : ℕ, (hi : 1 ≤ i) → (hik : i ≤ k) → (hj : 1 ≤ j) → (h : i + (j + 1) ≤ n + 1) →
    c ⟨(i, j), ⟨hi, hik, hj, by omega⟩⟩ ≤ c ⟨(i, j + 1), ⟨hi, hik, by omega, h⟩⟩)

def IsASM (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j : Fin n, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) ∧
  (∀ i : Fin n, ∑ j : Fin n, M i j = 1) ∧
  (∀ j : Fin n, ∑ i : Fin n, M i j = 1) ∧
  (∀ i j₁ j₂ : Fin n, j₁ < j₂ → M i j₁ ≠ 0 → M i j₂ ≠ 0 →
    (∀ j : Fin n, j₁ < j → j < j₂ → M i j = 0) → M i j₁ = - M i j₂) ∧
  (∀ j i₁ i₂ : Fin n, i₁ < i₂ → M i₁ j ≠ 0 → M i₂ j ≠ 0 →
    (∀ i : Fin n, i₁ < i → i < i₂ → M i j = 0) → M i₁ j = - M i₂ j)

def claim_1 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ n →
    Set.ncard {t : GogTrapCell n k → ℕ | IsGogTrapezoid n k t} =
    Set.ncard {c : MagogTrapCell n k → ℕ | IsMagogTrapezoid n k c}

def claim_2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Set.ncard {a : GogCell n → ℕ | IsGogTriangle n a} =
    Set.ncard {c : MagogTrapCell n n → ℕ | IsMagogTrapezoid n n c}

def claim_3 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (Set.ncard {M : Matrix (Fin n) (Fin n) ℤ | IsASM n M} : ℚ) =
    ∏ i ∈ Finset.range n, ((3 * i + 1).factorial : ℚ) / ((n + i).factorial : ℚ)

noncomputable def ctUni (f : RatFunc ℚ) : ℚ :=
  ((f : LaurentSeries ℚ)).coeff 0

noncomputable def resUni (f : RatFunc ℚ) : ℚ :=
  ((f : LaurentSeries ℚ)).coeff (-1)

noncomputable def laurentEvalRatFunc (P : LaurentPolynomial ℚ) (u : RatFunc ℚ) : RatFunc ℚ :=
  P.coeff.sum fun b c => RatFunc.C c * u ^ b

def claim_4 : Prop :=
  ∀ (A : ℕ) (P : Polynomial ℚ),
    P.degree ≤ (2 * A : ℕ) →
    P.comp (1 - Polynomial.X) = -P →
    ctUni ((algebraMap (Polynomial ℚ) (RatFunc ℚ) P) /
      ((1 - RatFunc.X) ^ (A + 1) * RatFunc.X ^ A)) = 0

def claim_5 : Prop :=
  ∀ (A : ℕ) (P : LaurentPolynomial ℚ),
    (∀ b ∈ P.coeff.support, b ≤ (2 * A : ℤ)) →
    ctUni (laurentEvalRatFunc P RatFunc.X /
      ((1 - RatFunc.X) ^ (A + 1) * RatFunc.X ^ A)) =
    ctUni (laurentEvalRatFunc P (1 - RatFunc.X) /
      ((1 - RatFunc.X) ^ (A + 1) * RatFunc.X ^ A))

def claim_7 : Prop :=
  ∀ (A : ℕ) (P : LaurentPolynomial ℚ),
    (∀ b ∈ P.coeff.support, b ≤ (2 * A : ℤ)) →
    resUni (laurentEvalRatFunc P RatFunc.X /
      ((1 - RatFunc.X) ^ (A + 1) * RatFunc.X ^ (A + 1))) =
    resUni (laurentEvalRatFunc P (1 - RatFunc.X) /
      ((1 - RatFunc.X) ^ (A + 1) * RatFunc.X ^ (A + 1)))

abbrev SignedPerm (k : ℕ) := Equiv.Perm (Fin k) × (Fin k → ℤˣ)

def signedSign {k : ℕ} (g : SignedPerm k) : ℤˣ :=
  Equiv.Perm.sign g.1 * ∏ i : Fin k, g.2 i

noncomputable def permActPoly {k : ℕ} (π : Equiv.Perm (Fin k)) :
    MvPolynomial (Fin k) ℚ ≃ₐ[ℚ] MvPolynomial (Fin k) ℚ :=
  MvPolynomial.renameEquiv ℚ π

noncomputable def signVar {k : ℕ} (s : ℤˣ) (j : Fin k) : MvPolynomial (Fin k) ℚ :=
  if s = 1 then MvPolynomial.X j else 1 - MvPolynomial.X j

noncomputable def signActHom {k : ℕ} (ε : Fin k → ℤˣ) :
    MvPolynomial (Fin k) ℚ →ₐ[ℚ] MvPolynomial (Fin k) ℚ :=
  MvPolynomial.aeval fun j => signVar (ε j) j

lemma signActHom_comp_self {k : ℕ} (ε : Fin k → ℤˣ) :
    (signActHom ε).comp (signActHom ε) = AlgHom.id ℚ (MvPolynomial (Fin k) ℚ) := by
  ext j
  simp only [AlgHom.comp_apply, AlgHom.id_apply, signActHom, MvPolynomial.aeval_X, signVar]
  rcases Int.units_eq_one_or (ε j) with h | h <;> simp [h]

noncomputable def signActPoly {k : ℕ} (ε : Fin k → ℤˣ) :
    MvPolynomial (Fin k) ℚ ≃ₐ[ℚ] MvPolynomial (Fin k) ℚ :=
  AlgEquiv.ofAlgHom (signActHom ε) (signActHom ε)
    (signActHom_comp_self ε) (signActHom_comp_self ε)

noncomputable def signedActPoly {k : ℕ} (g : SignedPerm k) :
    MvPolynomial (Fin k) ℚ ≃ₐ[ℚ] MvPolynomial (Fin k) ℚ :=
  (permActPoly g.1).trans (signActPoly g.2)

noncomputable def permActRat {k : ℕ} (π : Equiv.Perm (Fin k)) :
    FractionRing (MvPolynomial (Fin k) ℚ) ≃+* FractionRing (MvPolynomial (Fin k) ℚ) :=
  IsFractionRing.ringEquivOfRingEquiv (permActPoly π).toRingEquiv

noncomputable def signedActRat {k : ℕ} (g : SignedPerm k) :
    FractionRing (MvPolynomial (Fin k) ℚ) ≃+* FractionRing (MvPolynomial (Fin k) ℚ) :=
  IsFractionRing.ringEquivOfRingEquiv (signedActPoly g).toRingEquiv

noncomputable def vandermondePoly (k : ℕ) : MvPolynomial (Fin k) ℚ :=
  ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i)

noncomputable def deltaPoly (k : ℕ) : MvPolynomial (Fin k) ℚ :=
  (∏ i : Fin k, (1 - 2 * MvPolynomial.X i)) *
  (∏ i : Fin k, ∏ j ∈ Finset.Ioi i,
    (MvPolynomial.X j - MvPolynomial.X i) * (MvPolynomial.X j + MvPolynomial.X i - 1))

noncomputable def phiPoly (k : ℕ) : MvPolynomial (Fin k) ℚ :=
  (-1 : MvPolynomial (Fin k) ℚ) ^ k *
  ∑ g : SignedPerm k,
    ((signedSign g : ℤ) : MvPolynomial (Fin k) ℚ) *
    signedActPoly g
      ((∏ i : Fin k, (1 - MvPolynomial.X i) ^ (k - 1 - i.val) * MvPolynomial.X i ^ k) *
       (∏ i : Fin k, ∏ j ∈ Finset.Ioi i,
         (1 - MvPolynomial.X i * (1 - MvPolynomial.X j)) *
         (1 - (1 - MvPolynomial.X i) * (1 - MvPolynomial.X j))))

def claim_6 : Prop :=
  ∀ k : ℕ,
    ∑ π : Equiv.Perm (Fin k),
      ((Equiv.Perm.sign π : ℤ) : MvPolynomial (Fin k) ℚ) *
      permActPoly π (∏ i : Fin k, MvPolynomial.X i ^ i.val) =
    vandermondePoly k

def claim_8 : Prop :=
  ∀ (k : ℕ) (f : FractionRing (MvPolynomial (Fin k) ℚ)) (σ : Equiv.Perm (Fin k)),
    permActRat σ (∑ π : Equiv.Perm (Fin k),
      ((Equiv.Perm.sign π : ℤ) : FractionRing (MvPolynomial (Fin k) ℚ)) * permActRat π f) =
    ((Equiv.Perm.sign σ : ℤ) : FractionRing (MvPolynomial (Fin k) ℚ)) *
      (∑ π : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign π : ℤ) : FractionRing (MvPolynomial (Fin k) ℚ)) * permActRat π f)

def claim_9 : Prop :=
  ∀ (k : ℕ) (f : FractionRing (MvPolynomial (Fin k) ℚ)) (h : SignedPerm k),
    signedActRat h (∑ g : SignedPerm k,
      ((signedSign g : ℤ) : FractionRing (MvPolynomial (Fin k) ℚ)) * signedActRat g f) =
    ((signedSign h : ℤ) : FractionRing (MvPolynomial (Fin k) ℚ)) *
      (∑ g : SignedPerm k,
        ((signedSign g : ℤ) : FractionRing (MvPolynomial (Fin k) ℚ)) * signedActRat g f)

def claim_10 : Prop :=
  ∀ (k : ℕ) (P : MvPolynomial (Fin k) ℚ),
    (∀ π : Equiv.Perm (Fin k),
      permActPoly π P = ((Equiv.Perm.sign π : ℤ) : MvPolynomial (Fin k) ℚ) * P) →
    vandermondePoly k ∣ P

def claim_11 : Prop :=
  ∀ (k : ℕ) (P : MvPolynomial (Fin k) ℚ),
    (∀ g : SignedPerm k,
      signedActPoly g P = ((signedSign g : ℤ) : MvPolynomial (Fin k) ℚ) * P) →
    deltaPoly k ∣ P

def claim_12 : Prop :=
  ∀ (k : ℕ) (_hk : 1 ≤ k) (a : Fin k → ℕ),
    (∀ i : Fin k, a i ≤ k) →
    (∀ i : Fin k, 2 ≤ a i) →
    (∀ i j : Fin k, i ≤ j → a j ≤ a i) →
    let F : FractionRing (MvPolynomial (Fin k) ℚ) :=
      (algebraMap (MvPolynomial (Fin k) ℚ) (FractionRing (MvPolynomial (Fin k) ℚ))
        ((∏ i : Fin k, MvPolynomial.X i ^ (k - a i + (i.val + 1))) * deltaPoly k)) /
      (algebraMap (MvPolynomial (Fin k) ℚ) (FractionRing (MvPolynomial (Fin k) ℚ))
        (∏ i : Fin k, MvPolynomial.X i ^ (2 * k) * (1 - MvPolynomial.X i) ^ (2 * k)))
    ∑ g : SignedPerm k, signedActRat g F = 0

def InMagogBar (k n : ℕ) (a : Fin k → ℕ) : Prop :=
  1 ≤ k ∧ k ≤ n ∧ (∀ h0 : 0 < k, a ⟨0, h0⟩ ≤ n + 1) ∧
  (∀ i : Fin k, (hi : i.val + 1 < k) → a ⟨i.val + 1, hi⟩ ≤ a i + 1)

def shiftSub {k : ℕ} (a : Fin k → ℕ) (S : Finset (Fin k)) : Fin k → ℕ :=
  fun i => if i ∈ S then a i - 1 else a i

def MagogRecSystem (X : ∀ k : ℕ, 1 ≤ k → ℕ → (Fin k → ℕ) → ℤ) : Prop :=
  (∀ (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (a : Fin k → ℕ),
    k < n → a ⟨0, by omega⟩ ≤ n →
    (∀ i : Fin k, 1 ≤ a i) →
    (∀ i : Fin k, (hi : i.val + 1 < k) → a ⟨i.val + 1, hi⟩ ≤ a i) →
    (∑ S : Finset (Fin k), (-1 : ℤ) ^ S.card * X k hk n (shiftSub a S)) =
      X k hk (n - 1) a) ∧
  (∀ (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (a : Fin k → ℕ),
    InMagogBar k n a →
    (∃ (i : Fin k) (hi : i.val + 1 < k), a ⟨i.val + 1, hi⟩ = a i + 1) →
    X k hk n a = 0) ∧
  (∀ (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (a : Fin k → ℕ),
    InMagogBar k n a → a ⟨k - 1, by omega⟩ = 0 → X k hk n a = 0) ∧
  (∀ (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (a : Fin k → ℕ),
    InMagogBar k n a → a ⟨0, by omega⟩ = n + 1 → X k hk n a = 0) ∧
  (∀ (k : ℕ) (hk : 2 ≤ k) (a : Fin k → ℕ),
    InMagogBar k k a →
    X k (by omega) k a =
      X (k - 1) (by omega) k (fun i : Fin (k - 1) => a ⟨i.val, by omega⟩) *
      (if a ⟨k - 1, by omega⟩ = 1 then 1 else 0)) ∧
  (∀ (a : Fin 1 → ℕ), InMagogBar 1 1 a →
    X 1 le_rfl 1 a = if a 0 = 1 then 1 else 0)

def claim_13 : Prop :=
  ∃ X : ∀ k : ℕ, 1 ≤ k → ℕ → (Fin k → ℕ) → ℤ,
    MagogRecSystem X ∧
    ∀ Y : ∀ k : ℕ, 1 ≤ k → ℕ → (Fin k → ℕ) → ℤ,
      MagogRecSystem Y →
      ∀ (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (a : Fin k → ℕ),
        InMagogBar k n a → Y k hk n a = X k hk n a

def claim_14 : Prop :=
  ∀ k : ℕ,
    let toF : MvPolynomial (Fin k) ℚ →+* FractionRing (MvPolynomial (Fin k) ℚ) :=
      algebraMap (MvPolynomial (Fin k) ℚ) (FractionRing (MvPolynomial (Fin k) ℚ))
    let baseTerm : FractionRing (MvPolynomial (Fin k) ℚ) :=
      (toF (∏ i : Fin k, MvPolynomial.X i ^ (i.val + 1))) /
      (toF (∏ i : Fin k, (1 - ∏ j ∈ Finset.Ici i, MvPolynomial.X j)))
    ∑ π : Equiv.Perm (Fin k),
      ((Equiv.Perm.sign π : ℤ) : FractionRing (MvPolynomial (Fin k) ℚ)) *
      permActRat π baseTerm =
    (toF ((∏ i : Fin k, MvPolynomial.X i) * vandermondePoly k)) /
    (toF ((∏ i : Fin k, (1 - MvPolynomial.X i)) *
      (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (1 - MvPolynomial.X i * MvPolynomial.X j))))

def claim_15 : Prop :=
  ∀ (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) (r : Fin (l + 1) → ℕ),
    r 0 = 0 →
    r ⟨l, Nat.lt_succ_self l⟩ = k →
    StrictMono r →
    let xbar : ℕ → MvPolynomial (Fin k) ℚ := fun m =>
      if h : 1 ≤ m ∧ m ≤ k then 1 - MvPolynomial.X ⟨m - 1, by omega⟩ else 1
    let xvar : ℕ → MvPolynomial (Fin k) ℚ := fun m =>
      if h : 1 ≤ m ∧ m ≤ k then MvPolynomial.X ⟨m - 1, by omega⟩ else 1
    let jamie : MvPolynomial (Fin k) ℚ :=
      (∏ j : Fin l, xbar (r j.succ)) -
      (∏ i : Fin k, (1 - MvPolynomial.X i)) *
      (∏ j : Fin l, ∏ i ∈ Finset.Icc (r j.castSucc + 2) (r j.succ), xvar i)
    let activeP : Finset ℕ :=
      (Finset.Icc 2 k).filter fun p => ∀ j : Fin l, p ≠ r j.castSucc + 1
    ∃ pol : ℕ → MvPolynomial (Fin k) ℚ,
      (∀ p ∈ activeP,
        (∀ h1 : p - 2 < k, ⟨p - 2, h1⟩ ∉ (pol p).vars) ∧
        (∀ h2 : p - 1 < k, ⟨p - 1, h2⟩ ∉ (pol p).vars)) ∧
      jamie = ∑ p ∈ activeP, pol p * xbar p * (1 - xbar (p - 1) * xvar p)

def ordProd {R : Type*} [Ring R] (f : ℕ → R) (a b : ℕ) : R :=
  ((List.range' a (b + 1 - a)).map f).prod

def claim_16 : Prop :=
  ∀ (R : Type) [Ring R] (l : ℕ) (U : ℕ → R),
    1 - ordProd U 1 l =
      ∑ j ∈ Finset.Icc 1 l, ordProd U 1 (j - 1) * (1 - U j)

def claim_17 : Prop :=
  ∀ (R : Type) [Ring R] (K L : ℕ) (U : ℕ → R),
    1 - ordProd U K L =
      ∑ p ∈ Finset.Icc K L, (1 - U p) * ordProd U (p + 1) L

def InGog (k n : ℕ) (a : Fin k → ℕ) : Prop :=
  1 ≤ k ∧ k ≤ n ∧ (∀ h0 : 0 < k, a ⟨0, h0⟩ ≤ n) ∧
  (∀ i : Fin k, (hi : i.val + 1 < k) → a ⟨i.val + 1, hi⟩ ≤ a i) ∧
  (∀ i : Fin k, k - i.val ≤ a i)

def InGogBar (k n : ℕ) (a : Fin k → ℕ) : Prop :=
  1 ≤ k ∧ k ≤ n ∧ (∀ h0 : 0 < k, a ⟨0, h0⟩ ≤ n + 1) ∧
  (∀ i : Fin k, (hi : i.val + 1 < k) → a ⟨i.val + 1, hi⟩ ≤ a i) ∧
  (∀ i : Fin k, k - 1 - i.val ≤ a i) ∧
  (∀ h2 : 1 < k, a ⟨0, by omega⟩ = n + 1 → a ⟨1, h2⟩ ≤ n) ∧
  (∀ h2 : 1 < k, n = k → a ⟨0, by omega⟩ = k → a ⟨1, h2⟩ < k)

def gogStrictDrops {k : ℕ} (a : Fin k → ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun i =>
    if hi : i.val + 1 < k then a ⟨i.val + 1, hi⟩ < a i else 0 < a i

def gogRhsVec {k : ℕ} (a : Fin k → ℕ) : Fin k → ℕ :=
  fun i => if h : i.val = 0 then a i else min (a ⟨i.val - 1, by omega⟩ - 1) (a i)

def GogRecSystem (Y : ∀ k : ℕ, 1 ≤ k → ℕ → (Fin k → ℕ) → ℤ) : Prop :=
  (∀ (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (a : Fin k → ℕ),
    k < n → InGog k n a →
    (∑ S ∈ (gogStrictDrops a).powerset, (-1 : ℤ) ^ S.card * Y k hk n (shiftSub a S)) =
      Y k hk (n - 1) (gogRhsVec a)) ∧
  (∀ (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (a : Fin k → ℕ),
    InGogBar k n a → (∃ i : Fin k, a i = k - 1 - i.val) → Y k hk n a = 0) ∧
  (∀ (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (a : Fin k → ℕ),
    InGogBar k n a → a ⟨0, by omega⟩ = n + 1 → Y k hk n a = 0) ∧
  (∀ (k : ℕ) (hk : 2 ≤ k) (a : Fin k → ℕ),
    InGogBar k k a → a ⟨0, by omega⟩ = k →
    Y k (by omega) k a =
      Y (k - 1) (by omega) k (fun i : Fin (k - 1) => a ⟨i.val + 1, by omega⟩)) ∧
  (∀ (a : Fin 1 → ℕ), a 0 = 1 → Y 1 le_rfl 1 a = 1)

def claim_18 : Prop :=
  ∃ Y : ∀ k : ℕ, 1 ≤ k → ℕ → (Fin k → ℕ) → ℤ,
    GogRecSystem Y ∧
    ∀ Z : ∀ k : ℕ, 1 ≤ k → ℕ → (Fin k → ℕ) → ℤ,
      GogRecSystem Z →
      ∀ (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (a : Fin k → ℕ),
        InGogBar k n a → Z k hk n a = Y k hk n a

def deltaEval {K : Type*} [CommRing K] {k : ℕ} (x : Fin k → K) : K :=
  (∏ i : Fin k, (1 - 2 * x i)) *
  (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (x j - x i) * (x j + x i - 1))

def claim_19 : Prop :=
  ∀ (K : Type) [Field K] (k : ℕ) (R i : Fin k) (hRi : R ≠ i)
    (ε : Fin k → ℤˣ) (x : Fin k → K),
    let z : Fin k → K := fun j => if ε j = 1 then x j else 1 - x j
    z i ≠ 0 →
    let x' : Fin k → K := Function.update x R (z i)⁻¹
    let rem : Finset (Fin k) := Finset.univ.filter fun j => j ≠ i ∧ j ≠ R
    let deltaRem : K :=
      (∏ j ∈ rem, (1 - 2 * x j)) *
      (∏ r ∈ rem, ∏ s ∈ rem.filter (fun s => r < s), (x s - x r) * (x s + x r - 1))
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      deltaEval x' =
        (s : K) * ((z i - 2) * (1 - 2 * z i) * (1 - z i ^ 2) * (1 - z i * (1 - z i)) * deltaRem /
          (z i ^ (2 * k - 1))) *
        ∏ j ∈ rem,
          ((1 - z i * z j) * (1 - z i * (1 - z j)) * (z j - z i) * (z j + z i - 1))

def claim_20 : Prop :=
  ∀ k : ℕ,
    deltaPoly k *
      (∑ g : SignedPerm k,
        ((signedSign g : ℤ) : MvPolynomial (Fin k) ℚ) *
        signedActPoly g
          ((∏ i : Fin k, MvPolynomial.X i ^ (i.val + 2)) *
           (∏ i : Fin k, ∏ j ∈ Finset.Ioi i,
             (1 - (1 - MvPolynomial.X i) * MvPolynomial.X j) *
             (1 - MvPolynomial.X i * (1 - MvPolynomial.X j)) *
             (1 - (1 - MvPolynomial.X i) * (1 - MvPolynomial.X j))))) =
    (-1 : MvPolynomial (Fin k) ℚ) ^ k * phiPoly k ^ 2

def claim_21 : Prop :=
  ∀ (K : Type) [Field K] (x₂ t : K),
    x₂ ≠ 0 →
    t + x₂⁻¹ - 1 ≠ 0 →
    t + x₂ - 1 ≠ 0 →
    (((1 - (1 - x₂⁻¹) * t) * (1 - x₂⁻¹ * (1 - t)) * (1 - (1 - x₂⁻¹) * (1 - t))) /
      (t + x₂⁻¹ - 1)) *
    (((1 - (1 - x₂) * t) * (1 - x₂ * (1 - t)) * (1 - (1 - x₂) * (1 - t))) /
      (t + x₂ - 1)) =
    (((1 - (1 - x₂) * (1 - t)) * (1 - (1 - x₂) * t)) / x₂) ^ 2

def claim_22 : Prop :=
  ∀ (K : Type) [Field K] (x₂ : K),
    x₂ ≠ 0 →
    1 - 2 * x₂⁻¹ ≠ 0 →
    1 - 2 * x₂ ≠ 0 →
    x₂ + x₂⁻¹ - 1 ≠ 0 →
    ((x₂⁻¹) ^ 2 / (1 - 2 * x₂⁻¹)) *
    (x₂ ^ 2 / (1 - 2 * x₂)) *
    (((1 - (1 - x₂⁻¹) * x₂) * (1 - x₂⁻¹ * (1 - x₂)) * (1 - (1 - x₂⁻¹) * (1 - x₂))) /
      (x₂ + x₂⁻¹ - 1)) = 1

def claim_23 : Prop :=
  ∀ (K : Type) [Field K] (x₂ : K) (g : SignedPerm 3),
    x₂ ≠ 0 →
    1 - x₂ ≠ 0 →
    let x : Fin 3 → K := ![x₂⁻¹, x₂, (1 - x₂)⁻¹]
    let y : Fin 3 → K := fun i =>
      if g.2 (g.1 i) = 1 then x (g.1 i) else 1 - x (g.1 i)
    (1 - y 0 * (1 - y 1)) * (1 - (1 - y 0) * (1 - y 1)) *
    (1 - y 0 * (1 - y 2)) * (1 - (1 - y 0) * (1 - y 2)) *
    (1 - y 1 * (1 - y 2)) * (1 - (1 - y 1) * (1 - y 2)) = 0

noncomputable def magogB (k : ℕ) (_hk : 1 ≤ k) (n : ℕ) (a : Fin k → ℕ) : ℤ :=
  if hkn : k ≤ n then
    (Set.ncard {c : MagogTrapCell n k → ℕ |
      IsMagogTrapezoid n k c ∧
      ∀ i : Fin k, c ⟨(i.val + 1, n - i.val), ⟨by omega, by omega, by omega, by omega⟩⟩ = a i} : ℤ)
  else 0

def claim_24 : Prop :=
  MagogRecSystem magogB

noncomputable def gogM (k : ℕ) (_hk : 1 ≤ k) (n : ℕ) (a : Fin k → ℕ) : ℤ :=
  if hkn : k ≤ n then
    (Set.ncard {t : GogTrapCell n k → ℕ |
      IsGogTrapezoid n k t ∧
      ∀ i : Fin k, t ⟨(n - k + i.val + 1, k - i.val),
        ⟨by omega, by omega, by omega, by omega⟩⟩ = a i} : ℤ)
  else 0

noncomputable def gogTildeT (k n : ℕ) (a : Fin k → ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k => Finset.Icc 1 n).filter fun b =>
    (∀ h0 : 0 < k, b ⟨0, h0⟩ ≤ n - 1) ∧
    (∀ i : Fin k, (hi : i.val + 1 < k) → b ⟨i.val + 1, hi⟩ ≤ b i) ∧
    (∀ i : Fin k, k - i.val ≤ b i ∧ b i ≤ a i)

noncomputable def gogMtilde : (k : ℕ) → 1 ≤ k → ℕ → (Fin k → ℕ) → ℤ
  | 0, hk, _, _ => absurd hk (by omega)
  | 1, _, n, a =>
      if InGog 1 n a then
        if 1 < n then ∑ b ∈ gogTildeT 1 n a, gogM 1 le_rfl (n - 1) b
        else 1
      else 0
  | k + 2, _, n, a =>
      if InGog (k + 2) n a then
        if k + 2 < n then ∑ b ∈ gogTildeT (k + 2) n a, gogM (k + 2) (by omega) (n - 1) b
        else gogMtilde (k + 1) (by omega) (k + 2) (fun i : Fin (k + 1) => a ⟨i.val + 1, by omega⟩)
      else 0

def claim_25 : Prop :=
  GogRecSystem gogMtilde

/- ==================== PROOFS ==================== -/

noncomputable def invOneSubPowPS (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => ((k + m).choose m : ℚ)

lemma invOneSubPowPS_mul_one_sub_X (m : ℕ) :
    invOneSubPowPS (m + 1) * (1 - PowerSeries.X) = invOneSubPowPS m := by
  ext k
  rw [mul_sub, mul_one, map_sub, ← pow_one PowerSeries.X, PowerSeries.coeff_mul_X_pow']
  cases k with
  | zero =>
    simp [invOneSubPowPS]
  | succ k =>
    simp only [invOneSubPowPS, PowerSeries.coeff_mk, show 1 ≤ k + 1 by omega, ↓reduceIte,
      Nat.add_sub_cancel]
    have h : (k + 1 + (m + 1)).choose (m + 1) =
        (k + (m + 1)).choose m + (k + (m + 1)).choose (m + 1) := by
      rw [show k + 1 + (m + 1) = (k + (m + 1)) + 1 by omega]
      exact Nat.choose_succ_succ (k + (m + 1)) m
    have hq : ((k + 1 + (m + 1)).choose (m + 1) : ℚ) =
        ((k + (m + 1)).choose m : ℚ) + ((k + (m + 1)).choose (m + 1) : ℚ) := by
      exact_mod_cast h
    have h2 : k + 1 + m = k + (m + 1) := by omega
    rw [h2]
    linarith

lemma invOneSubPowPS_mul_pow (m : ℕ) :
    invOneSubPowPS m * (1 - PowerSeries.X) ^ (m + 1) = 1 := by
  induction m with
  | zero =>
    ext k
    rw [pow_one, mul_sub, mul_one, map_sub, ← pow_one PowerSeries.X, PowerSeries.coeff_mul_X_pow']
    cases k with
    | zero => simp [invOneSubPowPS]
    | succ k => simp [invOneSubPowPS]
  | succ m ih =>
    have h : (1 - PowerSeries.X : PowerSeries ℚ) ^ (m + 2) =
        (1 - PowerSeries.X) * (1 - PowerSeries.X) ^ (m + 1) := by ring
    rw [h, ← mul_assoc, invOneSubPowPS_mul_one_sub_X, ih]

lemma one_sub_X_ls_ne_zero :
    (((1 - (RatFunc.X : RatFunc ℚ) : RatFunc ℚ) : LaurentSeries ℚ)) ≠ 0 := by
  intro h
  have hc := congr_arg (fun s : LaurentSeries ℚ => s.coeff 0) h
  have h1 : (((1 - (RatFunc.X : RatFunc ℚ) : RatFunc ℚ) : LaurentSeries ℚ)) =
      ((1 - PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) := by
    simp [RatFunc.coe_X, PowerSeries.coe_X]
  rw [h1] at hc
  have h0 : ((1 - PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ).coeff ((0 : ℕ) : ℤ) =
      PowerSeries.coeff 0 (1 - PowerSeries.X : PowerSeries ℚ) :=
    LaurentSeries.coeff_coe_powerSeries _ 0
  simp at h0 hc

lemma inv_one_sub_X_pow_ls (m : ℕ) :
    (((1 - (RatFunc.X : RatFunc ℚ)) ^ (m + 1) : RatFunc ℚ) : LaurentSeries ℚ)⁻¹ =
      (invOneSubPowPS m : LaurentSeries ℚ) := by
  have h1 : (((1 - (RatFunc.X : RatFunc ℚ)) ^ (m + 1) : RatFunc ℚ) : LaurentSeries ℚ) =
      (((1 - PowerSeries.X) ^ (m + 1) : PowerSeries ℚ) : LaurentSeries ℚ) := by
    simp [RatFunc.coe_X, PowerSeries.coe_X]
  rw [h1]
  have hmul : (invOneSubPowPS m : LaurentSeries ℚ) *
      (((1 - PowerSeries.X) ^ (m + 1) : PowerSeries ℚ) : LaurentSeries ℚ) = 1 := by
    rw [← PowerSeries.coe_mul, invOneSubPowPS_mul_pow, PowerSeries.coe_one]
  exact inv_eq_of_mul_eq_one_left hmul

lemma ratFunc_X_zpow_ls (b : ℤ) :
    (((RatFunc.X : RatFunc ℚ) ^ b : RatFunc ℚ) : LaurentSeries ℚ) =
      HahnSeries.single b (1 : ℚ) := by
  rw [map_zpow₀, RatFunc.coe_X]
  cases b with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    induction n with
    | zero => simp [HahnSeries.single_zero_one]
    | succ n ih =>
      rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul, Nat.cast_add, Nat.cast_one]
  | negSucc n =>
    simp only [zpow_negSucc]
    have hp : (HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ (n + 1) =
        HahnSeries.single ((n + 1 : ℕ) : ℤ) (1 : ℚ) := by
      induction (n + 1) with
      | zero => simp [HahnSeries.single_zero_one]
      | succ m ih =>
        rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul, Nat.cast_add, Nat.cast_one]
    rw [hp, HahnSeries.inv_single, inv_one]
    rfl

lemma one_sub_X_pow_coeff_zero_lt (m A : ℕ) (hm : m < A) :
    (HahnSeries.single (-(A : ℤ)) (1 : ℚ) *
      (((1 - PowerSeries.X) ^ m : PowerSeries ℚ) : LaurentSeries ℚ)).coeff 0 = 0 := by
  have h1 : (A : ℤ) + (-(A : ℤ)) = 0 := by ring
  have hc := HahnSeries.coeff_single_mul_add (b := -(A : ℤ)) (r := (1 : ℚ))
    (x := (((1 - PowerSeries.X) ^ m : PowerSeries ℚ) : LaurentSeries ℚ)) (a := (A : ℤ))
  rw [h1, one_mul, LaurentSeries.coeff_coe_powerSeries] at hc
  rw [hc]
  have hp : ((1 - PowerSeries.X : PowerSeries ℚ) ^ m) =
      (((1 - Polynomial.X : Polynomial ℚ) ^ m : Polynomial ℚ) : PowerSeries ℚ) := by
    simp
  rw [hp, Polynomial.coeff_coe]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have hd : ((1 - Polynomial.X : Polynomial ℚ) ^ m).natDegree ≤ m := by
    calc ((1 - Polynomial.X : Polynomial ℚ) ^ m).natDegree
        ≤ m * (1 - Polynomial.X : Polynomial ℚ).natDegree := Polynomial.natDegree_pow_le
      _ ≤ m * 1 := by
        apply Nat.mul_le_mul_left
        exact Polynomial.natDegree_sub_le 1 Polynomial.X |>.trans (by simp)
      _ = m := mul_one m
  omega

lemma aleph5_monomial (A : ℕ) (b : ℤ) (hb : b ≤ 2 * (A : ℤ)) :
    ctUni ((RatFunc.X : RatFunc ℚ) ^ b / ((1 - RatFunc.X) ^ (A + 1) * RatFunc.X ^ A)) =
    ctUni ((1 - RatFunc.X) ^ b / ((1 - RatFunc.X) ^ (A + 1) * RatFunc.X ^ A)) := by
  unfold ctUni
  have hXne : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h1Xne : (1 - RatFunc.X : RatFunc ℚ) ≠ 0 := by
    intro h
    have := congr_arg (fun r : RatFunc ℚ => (r : LaurentSeries ℚ)) h
    rw [map_zero] at this
    exact one_sub_X_ls_ne_zero this
  by_cases hle : b ≤ (A : ℤ)
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, (A : ℤ) - b = d := ⟨((A : ℤ) - b).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have hlhs : ((RatFunc.X : RatFunc ℚ) ^ b / ((1 - RatFunc.X) ^ (A + 1) * RatFunc.X ^ A)) =
        (RatFunc.X : RatFunc ℚ) ^ (-(d : ℤ)) * ((1 - RatFunc.X) ^ (A + 1))⁻¹ := by
      have hsub : (RatFunc.X : RatFunc ℚ) ^ b / (RatFunc.X : RatFunc ℚ) ^ A = (RatFunc.X : RatFunc ℚ) ^ (-(d : ℤ)) := by
        rw [← zpow_natCast (RatFunc.X : RatFunc ℚ) A, ← zpow_sub₀ hXne]
        congr 1; omega
      rw [mul_comm ((1 - RatFunc.X : RatFunc ℚ) ^ (A + 1)), ← div_div, hsub, div_eq_mul_inv]
    have hrhs : ((1 - RatFunc.X : RatFunc ℚ) ^ b / ((1 - RatFunc.X) ^ (A + 1) * RatFunc.X ^ A)) =
        (RatFunc.X : RatFunc ℚ) ^ (-(A : ℤ)) * ((1 - RatFunc.X) ^ (d + 1))⁻¹ := by
      have h1 : (1 - RatFunc.X : RatFunc ℚ) ^ b / (1 - RatFunc.X) ^ (A + 1) =
          ((1 - RatFunc.X) ^ (d + 1))⁻¹ := by
        rw [← zpow_natCast (1 - RatFunc.X) (A + 1), ← zpow_sub₀ h1Xne,
          ← zpow_natCast (1 - RatFunc.X) (d + 1), ← zpow_neg]
        congr 1; omega
      have h2 : ((RatFunc.X : RatFunc ℚ) ^ A)⁻¹ = (RatFunc.X : RatFunc ℚ) ^ (-(A : ℤ)) := by
        rw [zpow_neg, zpow_natCast]
      rw [← div_div, h1, div_eq_mul_inv, h2, mul_comm]
    rw [hlhs, hrhs, map_mul, map_mul, map_inv₀, map_inv₀,
      ratFunc_X_zpow_ls, ratFunc_X_zpow_ls, inv_one_sub_X_pow_ls, inv_one_sub_X_pow_ls]
    have hc1 := HahnSeries.coeff_single_mul_add (b := -(d : ℤ)) (r := (1 : ℚ))
      (x := (invOneSubPowPS A : LaurentSeries ℚ)) (a := (d : ℤ))
    rw [add_neg_cancel, one_mul, LaurentSeries.coeff_coe_powerSeries] at hc1
    have hc2 := HahnSeries.coeff_single_mul_add (b := -(A : ℤ)) (r := (1 : ℚ))
      (x := (invOneSubPowPS d : LaurentSeries ℚ)) (a := (A : ℤ))
    rw [add_neg_cancel, one_mul, LaurentSeries.coeff_coe_powerSeries] at hc2
    rw [hc1, hc2]
    simp only [invOneSubPowPS, PowerSeries.coeff_mk]
    congr 1
    rw [add_comm A d, Nat.choose_symm_add]
  · push_neg at hle
    obtain ⟨m, hm⟩ : ∃ m : ℕ, b - (A : ℤ) - 1 = m :=
      ⟨(b - (A : ℤ) - 1).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have hmA : m < A := by omega
    have hlhs : ((RatFunc.X : RatFunc ℚ) ^ b / ((1 - RatFunc.X) ^ (A + 1) * RatFunc.X ^ A)) =
        (RatFunc.X : RatFunc ℚ) ^ ((m + 1 : ℕ) : ℤ) * ((1 - RatFunc.X) ^ (A + 1))⁻¹ := by
      have hsub : (RatFunc.X : RatFunc ℚ) ^ b / (RatFunc.X : RatFunc ℚ) ^ A =
          (RatFunc.X : RatFunc ℚ) ^ ((m + 1 : ℕ) : ℤ) := by
        rw [← zpow_natCast (RatFunc.X : RatFunc ℚ) A, ← zpow_sub₀ hXne]
        congr 1; omega
      rw [mul_comm ((1 - RatFunc.X : RatFunc ℚ) ^ (A + 1)), ← div_div, hsub, div_eq_mul_inv]
    have hrhs : ((1 - RatFunc.X : RatFunc ℚ) ^ b / ((1 - RatFunc.X) ^ (A + 1) * RatFunc.X ^ A)) =
        (RatFunc.X : RatFunc ℚ) ^ (-(A : ℤ)) * (1 - RatFunc.X) ^ m := by
      have h1 : (1 - RatFunc.X : RatFunc ℚ) ^ b / (1 - RatFunc.X) ^ (A + 1) =
          (1 - RatFunc.X) ^ m := by
        rw [← zpow_natCast (1 - RatFunc.X) (A + 1), ← zpow_sub₀ h1Xne,
          ← zpow_natCast (1 - RatFunc.X) m]
        congr 1; omega
      have h2 : ((RatFunc.X : RatFunc ℚ) ^ A)⁻¹ = (RatFunc.X : RatFunc ℚ) ^ (-(A : ℤ)) := by
        rw [zpow_neg, zpow_natCast]
      rw [← div_div, h1, div_eq_mul_inv, h2, mul_comm]
    rw [hlhs, hrhs, map_mul, map_mul, map_inv₀,
      ratFunc_X_zpow_ls, ratFunc_X_zpow_ls, inv_one_sub_X_pow_ls]
    have h1 : ((((1 - (RatFunc.X : RatFunc ℚ)) ^ m : RatFunc ℚ)) : LaurentSeries ℚ) =
        (((1 - PowerSeries.X) ^ m : PowerSeries ℚ) : LaurentSeries ℚ) := by
      simp [RatFunc.coe_X, PowerSeries.coe_X]
    rw [h1, one_sub_X_pow_coeff_zero_lt m A hmA]
    have hc := HahnSeries.coeff_single_mul_add (b := ((m + 1 : ℕ) : ℤ)) (r := (1 : ℚ))
      (x := (invOneSubPowPS A : LaurentSeries ℚ)) (a := -((m + 1 : ℕ) : ℤ))
    rw [neg_add_cancel, one_mul] at hc
    rw [hc]
    change (HahnSeries.ofPowerSeries ℤ ℚ (invOneSubPowPS A)).coeff (-((m + 1 : ℕ) : ℤ)) = 0
    rw [HahnSeries.ofPowerSeries_apply]
    exact HahnSeries.embDomain_of_notMem_range (fun ⟨k, hk⟩ => by
      simp only [Nat.castOrderEmbedding_apply] at hk
      omega)

theorem prove_claim_5 : claim_5 := by
  intro A P hdeg
  have hL : laurentEvalRatFunc P RatFunc.X / ((1 - RatFunc.X) ^ (A + 1) * RatFunc.X ^ A) =
      ∑ b ∈ P.coeff.support, RatFunc.C (P.coeff b) *
        (RatFunc.X ^ b / ((1 - RatFunc.X) ^ (A + 1) * RatFunc.X ^ A)) := by
    unfold laurentEvalRatFunc
    rw [Finsupp.sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_div_assoc]
  have hR : laurentEvalRatFunc P (1 - RatFunc.X) / ((1 - RatFunc.X) ^ (A + 1) * RatFunc.X ^ A) =
      ∑ b ∈ P.coeff.support, RatFunc.C (P.coeff b) *
        ((1 - RatFunc.X) ^ b / ((1 - RatFunc.X) ^ (A + 1) * RatFunc.X ^ A)) := by
    unfold laurentEvalRatFunc
    rw [Finsupp.sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_div_assoc]
  rw [hL, hR]
  unfold ctUni
  rw [map_sum, map_sum, HahnSeries.coeff_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hcoeC : ∀ c : ℚ, ((RatFunc.C c : RatFunc ℚ) : LaurentSeries ℚ) = HahnSeries.C c := by
    intro c
    rw [← RatFunc.algebraMap_C]
    change (((Polynomial.C c : Polynomial ℚ) : RatFunc ℚ) : LaurentSeries ℚ) = HahnSeries.C c
    rw [← RatFunc.coe_coe, Polynomial.coe_C, PowerSeries.coe_C]
  rw [map_mul, map_mul, hcoeC, HahnSeries.C_mul_eq_smul, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, HahnSeries.coeff_smul, smul_eq_mul, smul_eq_mul]
  congr 1
  exact aleph5_monomial A b (hdeg b hb)

theorem prove_claim_4 : claim_4 := by
  intro A P hdeg hanti
  let Q : LaurentPolynomial ℚ := Polynomial.toLaurent P
  have hQdeg : ∀ b ∈ Q.coeff.support, b ≤ (2 * A : ℤ) := by
    intro b hb
    rw [LaurentPolynomial.support_coeff_toLaurent] at hb
    rcases Finset.mem_map.mp hb with ⟨n, hn, rfl⟩
    have hnle : (n : WithBot ℕ) ≤ P.degree := Polynomial.le_degree_of_ne_zero (Polynomial.mem_support_iff.mp hn)
    have h2 : (n : WithBot ℕ) ≤ ((2 * A : ℕ) : WithBot ℕ) := le_trans hnle hdeg
    have h3 : n ≤ 2 * A := WithBot.coe_le_coe.mp h2
    simp only [Nat.castEmbedding_apply]
    omega
  have hQcoeff_gen : ∀ (f : Polynomial ℚ) (n : ℕ), (Polynomial.toLaurent f).coeff (n : ℤ) = f.coeff n := by
    intro f n
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, Polynomial.coeff_add]
      exact congr_arg₂ (· + ·) hp hq
    | monomial m r =>
      rw [Polynomial.toLaurent_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
        Polynomial.coeff_monomial]
      change (Finsupp.single (m : ℤ) r) (n : ℤ) = _
      rw [Finsupp.single_apply]
      by_cases h : m = n
      · subst h; simp
      · have hne : (m : ℤ) ≠ (n : ℤ) := by omega
        simp [h, Ne.symm h, hne, Ne.symm hne]
  have hQcoeff : ∀ n : ℕ, Q.coeff (n : ℤ) = P.coeff n := fun n => hQcoeff_gen P n
  have hQX : laurentEvalRatFunc Q RatFunc.X = algebraMap (Polynomial ℚ) (RatFunc ℚ) P := by
    unfold laurentEvalRatFunc
    rw [Finsupp.sum, LaurentPolynomial.support_coeff_toLaurent, Finset.sum_map]
    conv_rhs => rw [P.as_sum_support_C_mul_X_pow]
    simp only [map_sum, map_mul, map_pow, zpow_natCast, Nat.castEmbedding_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hQcoeff n, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  have hQ1X : laurentEvalRatFunc Q (1 - RatFunc.X) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (P.comp (1 - Polynomial.X)) := by
    unfold laurentEvalRatFunc
    rw [Finsupp.sum, LaurentPolynomial.support_coeff_toLaurent, Finset.sum_map]
    conv_rhs => rw [P.as_sum_support_C_mul_X_pow]
    simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp, map_sum, map_mul, map_pow, map_sub, map_one, zpow_natCast, Nat.castEmbedding_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hQcoeff n, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  have h5 := prove_claim_5 A Q hQdeg
  rw [hQX, hQ1X, hanti, map_neg, neg_div] at h5
  unfold ctUni at h5 ⊢
  rw [map_neg, HahnSeries.coeff_neg] at h5
  linarith

theorem prove_claim_7 : claim_7 := by
  intro A P hdeg
  have h5 := prove_claim_5 A P hdeg
  have hshift : ∀ f : RatFunc ℚ,
      resUni (f / RatFunc.X) = ctUni f := by
    intro f
    unfold resUni ctUni
    rw [div_eq_mul_inv, map_mul, map_inv₀, RatFunc.coe_X, mul_comm, HahnSeries.inv_single, inv_one]
    have hc := HahnSeries.coeff_single_mul_add (b := (-1 : ℤ)) (r := (1 : ℚ))
      (x := (f : LaurentSeries ℚ)) (a := 0)
    simpa using hc
  have hL : laurentEvalRatFunc P RatFunc.X / ((1 - RatFunc.X) ^ (A + 1) * RatFunc.X ^ (A + 1)) =
      (laurentEvalRatFunc P RatFunc.X / ((1 - RatFunc.X) ^ (A + 1) * RatFunc.X ^ A)) / RatFunc.X := by
    rw [div_div, mul_assoc, ← pow_succ]
  have hR : laurentEvalRatFunc P (1 - RatFunc.X) / ((1 - RatFunc.X) ^ (A + 1) * RatFunc.X ^ (A + 1)) =
      (laurentEvalRatFunc P (1 - RatFunc.X) / ((1 - RatFunc.X) ^ (A + 1) * RatFunc.X ^ A)) / RatFunc.X := by
    rw [div_div, mul_assoc, ← pow_succ]
  rw [hL, hR, hshift, hshift]
  exact h5

theorem prove_claim_6 : claim_6 := by
  intro k
  have hv := Matrix.det_vandermonde (fun i : Fin k => (MvPolynomial.X i : MvPolynomial (Fin k) ℚ))
  rw [Matrix.det_apply] at hv
  change ∑ π : Equiv.Perm (Fin k),
      ((Equiv.Perm.sign π : ℤ) : MvPolynomial (Fin k) ℚ) *
      permActPoly π (∏ i : Fin k, MvPolynomial.X i ^ i.val) =
    ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i)
  rw [← hv]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  congr 1
  simp only [permActPoly, map_prod, map_pow, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
    Matrix.vandermonde_apply]

lemma permActPoly_mul {k : ℕ} (σ π : Equiv.Perm (Fin k)) (p : MvPolynomial (Fin k) ℚ) :
    permActPoly σ (permActPoly π p) = permActPoly (σ * π) p := by
  simp only [permActPoly, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename]
  rfl

lemma permActRat_mul {k : ℕ} (σ π : Equiv.Perm (Fin k)) (f : FractionRing (MvPolynomial (Fin k) ℚ)) :
    permActRat σ (permActRat π f) = permActRat (σ * π) f := by
  induction f using Localization.induction_on with
  | H x =>
    rcases x with ⟨p, q⟩
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
    simp only [map_div₀, permActRat, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
      AlgEquiv.coe_ringEquiv, permActPoly_mul]

theorem prove_claim_8 : claim_8 := by
  intro k f σ
  rw [map_sum, Finset.mul_sum]
  have hbij : ∑ π : Equiv.Perm (Fin k),
      permActRat σ (((Equiv.Perm.sign π : ℤ) : FractionRing (MvPolynomial (Fin k) ℚ)) * permActRat π f) =
      ∑ π : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : FractionRing (MvPolynomial (Fin k) ℚ)) *
        (((Equiv.Perm.sign (σ * π) : ℤ) : FractionRing (MvPolynomial (Fin k) ℚ)) *
          permActRat (σ * π) f) := by
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [map_mul, map_intCast, permActRat_mul, ← mul_assoc]
    congr 1
    rw [← Int.cast_mul, map_mul, Units.val_mul, ← mul_assoc]
    have hsq : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsq, one_mul]
  rw [hbij]
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ =>
    ((Equiv.Perm.sign σ : ℤ) : FractionRing (MvPolynomial (Fin k) ℚ)) *
    (((Equiv.Perm.sign τ : ℤ) : FractionRing (MvPolynomial (Fin k) ℚ)) * permActRat τ f))

def signedMul {k : ℕ} (h g : SignedPerm k) : SignedPerm k :=
  (h.1 * g.1, fun j => h.2 j * g.2 (h.1⁻¹ j))

lemma signedSign_mul {k : ℕ} (h g : SignedPerm k) :
    signedSign (signedMul h g) = signedSign h * signedSign g := by
  unfold signedSign signedMul
  simp only [map_mul, Finset.prod_mul_distrib]
  have hp : ∏ j : Fin k, g.2 (h.1⁻¹ j) = ∏ j : Fin k, g.2 j :=
    Equiv.prod_comp h.1⁻¹ (fun j => g.2 j)
  rw [hp]
  ac_rfl

lemma signVar_neg {k : ℕ} (s : ℤˣ) (j : Fin k) :
    1 - signVar s j = signVar (-s) j := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [signVar]

lemma signedActPoly_mul {k : ℕ} (h g : SignedPerm k) (p : MvPolynomial (Fin k) ℚ) :
    signedActPoly h (signedActPoly g p) = signedActPoly (signedMul h g) p := by
  have heq : (signedActPoly h).toAlgHom.comp (signedActPoly g).toAlgHom =
      (signedActPoly (signedMul h g)).toAlgHom := by
    ext i
    simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom,
      signedActPoly, AlgEquiv.trans_apply, permActPoly, MvPolynomial.renameEquiv_apply,
      MvPolynomial.rename_X, signActPoly, AlgEquiv.ofAlgHom_apply, signActHom, MvPolynomial.aeval_X]
    have hinv : h.1⁻¹ (h.1 (g.1 i)) = g.1 i := h.1.symm_apply_apply (g.1 i)
    rcases Int.units_eq_one_or (g.2 (g.1 i)) with hg | hg <;>
    rcases Int.units_eq_one_or (h.2 (h.1 (g.1 i))) with hh | hh <;>
    simp [signVar, hg, hh, signedMul, hinv] <;>
    try ring
  exact AlgHom.congr_fun heq p

lemma signedActRat_mul {k : ℕ} (h g : SignedPerm k) (f : FractionRing (MvPolynomial (Fin k) ℚ)) :
    signedActRat h (signedActRat g f) = signedActRat (signedMul h g) f := by
  induction f using Localization.induction_on with
  | H x =>
    rcases x with ⟨p, q⟩
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
    simp only [map_div₀, signedActRat, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
      AlgEquiv.coe_ringEquiv, signedActPoly_mul]

def signedMulEquiv {k : ℕ} (h : SignedPerm k) : SignedPerm k ≃ SignedPerm k where
  toFun := signedMul h
  invFun := fun g => (h.1⁻¹ * g.1, fun j => h.2 (h.1 j) * g.2 (h.1 j))
  left_inv := fun g => by
    ext i
    · simp [signedMul]
    · simp only [signedMul]
      have hinv : h.1⁻¹ (h.1 i) = i := h.1.symm_apply_apply i
      rw [hinv]
      have hsq : h.2 (h.1 i) * h.2 (h.1 i) = 1 := by
        rcases Int.units_eq_one_or (h.2 (h.1 i)) with hh | hh <;> simp [hh]
      rw [← mul_assoc, hsq, one_mul]
  right_inv := fun g => by
    ext i
    · simp [signedMul]
    · simp only [signedMul]
      have happ : h.1 (h.1⁻¹ i) = i := h.1.apply_symm_apply i
      rw [happ]
      have hsq : h.2 i * h.2 i = 1 := by
        rcases Int.units_eq_one_or (h.2 i) with hh | hh <;> simp [hh]
      rw [← mul_assoc, hsq, one_mul]

theorem prove_claim_9 : claim_9 := by
  intro k f h
  rw [map_sum, Finset.mul_sum]
  have hbij : ∑ g : SignedPerm k,
      signedActRat h (((signedSign g : ℤ) : FractionRing (MvPolynomial (Fin k) ℚ)) * signedActRat g f) =
      ∑ g : SignedPerm k,
        ((signedSign h : ℤ) : FractionRing (MvPolynomial (Fin k) ℚ)) *
        (((signedSign (signedMul h g) : ℤ) : FractionRing (MvPolynomial (Fin k) ℚ)) *
          signedActRat (signedMul h g) f) := by
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_mul, map_intCast, signedActRat_mul, ← mul_assoc]
    congr 1
    rw [← Int.cast_mul, signedSign_mul, Units.val_mul, ← mul_assoc]
    have hsq : (signedSign h : ℤ) * (signedSign h : ℤ) = 1 := by
      rcases Int.units_eq_one_or (signedSign h) with hh | hh <;> simp [hh]
    rw [hsq, one_mul]
  rw [hbij]
  exact Equiv.sum_comp (signedMulEquiv h) (fun τ =>
    ((signedSign h : ℤ) : FractionRing (MvPolynomial (Fin k) ℚ)) *
    (((signedSign τ : ℤ) : FractionRing (MvPolynomial (Fin k) ℚ)) * signedActRat τ f))

lemma prime_of_totalDegree_one {k : ℕ} (p : MvPolynomial (Fin k) ℚ) (hp : p.totalDegree = 1) :
    Prime p := by
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp
  have hirr : Irreducible p := by
    refine ⟨?_, ?_⟩
    · intro hu
      rcases hu.exists_right_inv with ⟨q, hq⟩
      have hq0 : q ≠ 0 := by intro h; simp [h] at hq
      have hdeg := MvPolynomial.totalDegree_mul_of_isDomain hp0 hq0
      rw [hq, MvPolynomial.totalDegree_one, hp] at hdeg
      omega
    · intro a b hab
      have ha0 : a ≠ 0 := by intro h; simp [h] at hab; exact hp0 hab
      have hb0 : b ≠ 0 := by intro h; simp [h] at hab; exact hp0 hab
      have hdeg := MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0
      rw [← hab, hp] at hdeg
      have hor : a.totalDegree = 0 ∨ b.totalDegree = 0 := by omega
      rcases hor with ha | hb
      · left
        rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ha]
        have hc : a.coeff 0 ≠ 0 := by
          intro h; apply ha0
          rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ha, h, map_zero]
        exact (IsUnit.mk0 _ hc).map MvPolynomial.C
      · right
        rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hb]
        have hc : b.coeff 0 ≠ 0 := by
          intro h; apply hb0
          rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hb, h, map_zero]
        exact (IsUnit.mk0 _ hc).map MvPolynomial.C
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr

lemma totalDegree_X_sub_X {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin k) ℚ).totalDegree = 1 := by
  apply le_antisymm
  · exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
  · have hmem : Finsupp.single j 1 ∈ (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin k) ℚ).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_X,
        MvPolynomial.coeff_X]
      have hne : Finsupp.single i 1 ≠ Finsupp.single j 1 := by
        intro h
        have := congr_arg (fun f : Fin k →₀ ℕ => f i) h
        simp [hij] at this
      simp [hne]
    calc 1 = (Finsupp.single j 1).sum (fun _ e => e) := by simp
      _ ≤ (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin k) ℚ).totalDegree :=
          Finset.le_sup (f := fun m : Fin k →₀ ℕ => m.sum fun _ e => e) hmem

lemma totalDegree_X_add_X_sub_one {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    (MvPolynomial.X j + MvPolynomial.X i - 1 : MvPolynomial (Fin k) ℚ).totalDegree = 1 := by
  apply le_antisymm
  · exact (MvPolynomial.totalDegree_sub _ _).trans
      (max_le ((MvPolynomial.totalDegree_add _ _).trans (by simp)) (by simp))
  · have hmem : Finsupp.single j 1 ∈ (MvPolynomial.X j + MvPolynomial.X i - 1 : MvPolynomial (Fin k) ℚ).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add,
        Finsupp.coe_add, Pi.add_apply, MvPolynomial.coeff_X, MvPolynomial.coeff_X,
        MvPolynomial.coeff_one]
      have hne : Finsupp.single i 1 ≠ Finsupp.single j 1 := by
        intro h
        have := congr_arg (fun f : Fin k →₀ ℕ => f i) h
        simp [hij] at this
      have hne0 : (0 : Fin k →₀ ℕ) ≠ Finsupp.single j 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      simp [hne, hne0, hne0.symm]
    calc 1 = (Finsupp.single j 1).sum (fun _ e => e) := by simp
      _ ≤ (MvPolynomial.X j + MvPolynomial.X i - 1 : MvPolynomial (Fin k) ℚ).totalDegree :=
          Finset.le_sup (f := fun m : Fin k →₀ ℕ => m.sum fun _ e => e) hmem

lemma totalDegree_one_sub_two_X {k : ℕ} (i : Fin k) :
    (1 - 2 * MvPolynomial.X i : MvPolynomial (Fin k) ℚ).totalDegree = 1 := by
  apply le_antisymm
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
    have h2 : (2 : MvPolynomial (Fin k) ℚ) = MvPolynomial.C 2 := (map_ofNat MvPolynomial.C 2).symm
    rw [h2]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  · have hmem : Finsupp.single i 1 ∈ (1 - 2 * MvPolynomial.X i : MvPolynomial (Fin k) ℚ).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_one]
      have h2 : (2 : MvPolynomial (Fin k) ℚ) * MvPolynomial.X i = MvPolynomial.C 2 * MvPolynomial.X i := by
        rw [map_ofNat]
      rw [h2, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      have hne0 : (0 : Fin k →₀ ℕ) ≠ Finsupp.single i 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      simp [hne0, hne0.symm]
    calc 1 = (Finsupp.single i 1).sum (fun _ e => e) := by simp
      _ ≤ (1 - 2 * MvPolynomial.X i : MvPolynomial (Fin k) ℚ).totalDegree :=
          Finset.le_sup (f := fun m : Fin k →₀ ℕ => m.sum fun _ e => e) hmem

lemma prod_dvd_of_primes_not_dvd {R : Type*} [CommRing R] [IsDomain R] {ι : Type*}
    (s : Finset ι) (f : ι → R) (P : R)
    (hprime : ∀ a ∈ s, Prime (f a))
    (hdvd : ∀ a ∈ s, f a ∣ P)
    (hndvd : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ f a ∣ f b) :
    (∏ a ∈ s, f a) ∣ P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hP_s : (∏ b ∈ s, f b) ∣ P := ih
      (fun b hb => hprime b (Finset.mem_insert_of_mem hb))
      (fun b hb => hdvd b (Finset.mem_insert_of_mem hb))
      (fun b hb c hc hbc => hndvd b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc) hbc)
    rcases hP_s with ⟨Q, hQ⟩
    have hfaP : f a ∣ (∏ b ∈ s, f b) * Q := hQ ▸ hdvd a (Finset.mem_insert_self a s)
    have hp : Prime (f a) := hprime a (Finset.mem_insert_self a s)
    have hnot : ∀ t : Finset ι, (∀ b ∈ t, ¬ f a ∣ f b) → ¬ f a ∣ ∏ b ∈ t, f b := by
      intro t ht
      induction t using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty]
        intro h
        exact hp.not_unit (isUnit_of_dvd_one h)
      | insert b t hb iht =>
        rw [Finset.prod_insert hb]
        intro hd
        rcases hp.dvd_or_dvd hd with h1 | h2
        · exact ht b (Finset.mem_insert_self b t) h1
        · exact iht (fun c hc => ht c (Finset.mem_insert_of_mem hc)) h2
    have hnot_s : ¬ f a ∣ ∏ b ∈ s, f b :=
      hnot s fun b hb => hndvd a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb))
    rcases hp.dvd_or_dvd hfaP with h1 | ⟨R', hR'⟩
    · exact absurd h1 hnot_s
    · exact ⟨R', by rw [hQ, hR']; ring⟩

lemma linear_dvd_of_root {k : ℕ} (j : Fin k) (r : MvPolynomial (Fin k) ℚ)
    (hr : j ∉ r.vars) (P : MvPolynomial (Fin k) ℚ)
    (hroot : MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin k → MvPolynomial (Fin k) ℚ) j r) P = 0) :
    (MvPolynomial.X j - r) ∣ P := by
  let e : Option {m : Fin k // m ≠ j} ≃ Fin k :=
    { toFun := fun o => o.elim j Subtype.val
      invFun := fun m => if hm : m = j then none else some ⟨m, hm⟩
      left_inv := fun o => by cases o with | none => simp | some s => simp [s.2]
      right_inv := fun m => by by_cases hm : m = j <;> simp [hm] }
  let φ : MvPolynomial (Fin k) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial {m : Fin k // m ≠ j} ℚ) :=
    (MvPolynomial.renameEquiv ℚ e.symm).trans (MvPolynomial.optionEquivLeft ℚ _)
  let r₀ : MvPolynomial {m : Fin k // m ≠ j} ℚ :=
    MvPolynomial.aeval (fun s : Fin k => if hs : s = j then 0 else MvPolynomial.X ⟨s, hs⟩) r
  have hrφ : φ r = Polynomial.C r₀ := by
    have hvars : ∀ s ∈ r.vars,
        φ (MvPolynomial.X s) = Polynomial.C (if hs : s = j then 0 else MvPolynomial.X ⟨s, hs⟩) := by
      intro s hs
      have hsj : s ≠ j := fun h => hr (h ▸ hs)
      simp [φ, e, hsj, MvPolynomial.optionEquivLeft]
    have heq : (MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) (fun s => φ (MvPolynomial.X s))) r =
        (MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
          (fun s => Polynomial.C (if hs : s = j then 0 else MvPolynomial.X ⟨s, hs⟩))) r :=
      MvPolynomial.eval₂Hom_congr' rfl (fun s hs _ => hvars s hs) rfl
    have hL : φ r = MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) (fun s => φ (MvPolynomial.X s)) r := by
      have : φ.toRingHom = MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) (fun s => φ (MvPolynomial.X s)) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [φ, MvPolynomial.optionEquivLeft]
        · intro s; simp
      exact RingHom.congr_fun this r
    have hR : Polynomial.C r₀ = MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
        (fun s => Polynomial.C (if hs : s = j then 0 else MvPolynomial.X ⟨s, hs⟩)) r := by
      have : Polynomial.C.comp (MvPolynomial.aeval (fun s : Fin k =>
          if hs : s = j then (0 : MvPolynomial {m : Fin k // m ≠ j} ℚ) else MvPolynomial.X ⟨s, hs⟩)).toRingHom =
          MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
            (fun s => Polynomial.C (if hs : s = j then 0 else MvPolynomial.X ⟨s, hs⟩)) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro s; simp
      exact RingHom.congr_fun this r
    rw [hL, hR, heq]
  have hXj : φ (MvPolynomial.X j) = Polynomial.X := by
    simp [φ, e, MvPolynomial.optionEquivLeft]
  have heval : Polynomial.eval r₀ (φ P) = 0 := by
    have hren : (MvPolynomial.rename (Subtype.val : {m : Fin k // m ≠ j} → Fin k)) (Polynomial.eval r₀ (φ P)) =
        MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin k → MvPolynomial (Fin k) ℚ) j r) P := by
      have hrr : MvPolynomial.rename (Subtype.val : {m : Fin k // m ≠ j} → Fin k) r₀ = r := by
        let g₁ : Fin k → MvPolynomial (Fin k) ℚ := fun s =>
          MvPolynomial.rename (Subtype.val : {m : Fin k // m ≠ j} → Fin k)
            (if hs : s = j then (0 : MvPolynomial {m : Fin k // m ≠ j} ℚ) else MvPolynomial.X ⟨s, hs⟩)
        have hvars : ∀ s ∈ r.vars, g₁ s = MvPolynomial.X s := by
          intro s hs
          have hsj : s ≠ j := fun h => hr (h ▸ hs)
          simp [g₁, hsj]
        have hL : MvPolynomial.rename (Subtype.val : {m : Fin k // m ≠ j} → Fin k) r₀ =
            MvPolynomial.eval₂Hom MvPolynomial.C g₁ r := by
          have : (MvPolynomial.rename (Subtype.val : {m : Fin k // m ≠ j} → Fin k)).toRingHom.comp
              (MvPolynomial.aeval (fun s : Fin k => if hs : s = j then (0 : MvPolynomial {m : Fin k // m ≠ j} ℚ) else MvPolynomial.X ⟨s, hs⟩)).toRingHom =
              MvPolynomial.eval₂Hom MvPolynomial.C g₁ := by
            apply MvPolynomial.ringHom_ext <;> simp [g₁]
          exact RingHom.congr_fun this r
        have hR : r = MvPolynomial.eval₂Hom MvPolynomial.C MvPolynomial.X r := by
          have : RingHom.id (MvPolynomial (Fin k) ℚ) = MvPolynomial.eval₂Hom MvPolynomial.C MvPolynomial.X := by
            apply MvPolynomial.ringHom_ext <;> simp
          exact RingHom.congr_fun this r
        rw [hL]
        conv_rhs => rw [hR]
        exact MvPolynomial.eval₂Hom_congr' rfl (fun s hs _ => hvars s hs) rfl
      have hrh : ((MvPolynomial.rename (Subtype.val : {m : Fin k // m ≠ j} → Fin k)).toRingHom.comp
          ((Polynomial.evalRingHom r₀).comp φ.toRingHom)) =
          (MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin k → MvPolynomial (Fin k) ℚ) j r)).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [φ, MvPolynomial.optionEquivLeft]
        · intro s
          by_cases hs : s = j
          · subst hs; simp [hXj, hrr]
          · simp [φ, e, hs, MvPolynomial.optionEquivLeft]
      exact RingHom.congr_fun hrh P
    rw [hroot] at hren
    exact MvPolynomial.rename_injective Subtype.val Subtype.val_injective (by simpa using hren)
  have hdvd : (Polynomial.X - Polynomial.C r₀) ∣ φ P :=
    Polynomial.dvd_iff_isRoot.mpr heval
  rcases hdvd with ⟨q, hq⟩
  refine ⟨φ.symm q, ?_⟩
  apply φ.injective
  rw [map_mul, map_sub, hXj, hrφ, AlgEquiv.apply_symm_apply, hq]

lemma X_sub_X_dvd_of_anti {k : ℕ} (P : MvPolynomial (Fin k) ℚ)
    (hanti : ∀ π : Equiv.Perm (Fin k),
      permActPoly π P = ((Equiv.Perm.sign π : ℤ) : MvPolynomial (Fin k) ℚ) * P)
    {i j : Fin k} (hij : i ≠ j) :
    (MvPolynomial.X j - MvPolynomial.X i) ∣ P := by
  apply linear_dvd_of_root j (MvPolynomial.X i)
  · simp [MvPolynomial.vars_X, hij.symm]
  · let σ : Equiv.Perm (Fin k) := Equiv.swap i j
    have hσ := hanti σ
    have hsign : (Equiv.Perm.sign σ : ℤ) = -1 := by
      simp [σ, Equiv.Perm.sign_swap hij]
    rw [hsign, Int.cast_neg, Int.cast_one, neg_one_mul] at hσ
    let ev : MvPolynomial (Fin k) ℚ →ₐ[ℚ] MvPolynomial (Fin k) ℚ :=
      MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin k → MvPolynomial (Fin k) ℚ) j (MvPolynomial.X i))
    have hev : ev.comp (permActPoly σ).toAlgHom = ev := by
      ext m
      simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom,
        permActPoly, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, ev, MvPolynomial.aeval_X]
      by_cases hmj : m = j
      · rw [hmj]; simp [σ, hij]
      · by_cases hmi : m = i
        · rw [hmi]; simp [σ, hij]
        · simp [σ, Equiv.swap_apply_of_ne_of_ne hmi hmj, hmj]
    have h0 : ev (permActPoly σ P) = ev P := AlgHom.congr_fun hev P
    rw [hσ, map_neg] at h0
    have h2 : MvPolynomial.C (2 : ℚ) * ev P = 0 := by
      have : (2 : MvPolynomial (Fin k) ℚ) * ev P = ev P + ev P := by ring
      rw [map_ofNat, this]
      exact eq_neg_iff_add_eq_zero.mp h0.symm
    exact (mul_eq_zero.mp h2).resolve_left (by simp)

lemma X_add_X_sub_one_dvd_of_signed_anti {k : ℕ} (P : MvPolynomial (Fin k) ℚ)
    (hanti : ∀ g : SignedPerm k,
      signedActPoly g P = ((signedSign g : ℤ) : MvPolynomial (Fin k) ℚ) * P)
    {i j : Fin k} (hij : i ≠ j) :
    (MvPolynomial.X j + MvPolynomial.X i - 1) ∣ P := by
  have hrew : (MvPolynomial.X j + MvPolynomial.X i - 1 : MvPolynomial (Fin k) ℚ) =
      MvPolynomial.X j - (1 - MvPolynomial.X i) := by ring
  rw [hrew]
  apply linear_dvd_of_root j (1 - MvPolynomial.X i)
  · intro hj
    rw [sub_eq_add_neg] at hj
    have := MvPolynomial.vars_add_subset _ _ hj
    simp [MvPolynomial.vars_neg, hij.symm] at this
  · let σ : Equiv.Perm (Fin k) := Equiv.swap i j
    let ε : Fin k → ℤˣ := fun m => if m = i ∨ m = j then -1 else 1
    let g : SignedPerm k := (σ, ε)
    have hsign : (signedSign g : ℤ) = -1 := by
      unfold signedSign
      have h1 : Equiv.Perm.sign σ = -1 := Equiv.Perm.sign_swap hij
      have h2 : ∏ m : Fin k, ε m = 1 := by
        have hpair : (Finset.univ.filter fun m : Fin k => m = i ∨ m = j) = {i, j} := by
          ext m; simp
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun m : Fin k => m = i ∨ m = j)]
        have hp2 : ∏ m ∈ Finset.univ.filter (fun m : Fin k => ¬ (m = i ∨ m = j)), ε m = 1 := by
          apply Finset.prod_eq_one
          intro m hm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          simp [ε, hm]
        rw [hp2, mul_one, hpair, Finset.prod_pair hij]
        simp [ε]
      simp [g, h1, h2]
    have hg := hanti g
    rw [hsign, Int.cast_neg, Int.cast_one, neg_one_mul] at hg
    let ev : MvPolynomial (Fin k) ℚ →ₐ[ℚ] MvPolynomial (Fin k) ℚ :=
      MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin k → MvPolynomial (Fin k) ℚ) j (1 - MvPolynomial.X i))
    have hev : ev.comp (signedActPoly g).toAlgHom = ev := by
      ext m
      simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom,
        signedActPoly, AlgEquiv.trans_apply, permActPoly, MvPolynomial.renameEquiv_apply,
        MvPolynomial.rename_X, signActPoly, AlgEquiv.ofAlgHom_apply, signActHom, MvPolynomial.aeval_X,
        ev, g]
      by_cases hmj : m = j
      · rw [hmj]
        have hsi : σ j = i := Equiv.swap_apply_right i j
        simp [hsi, ε, signVar, hij]
      · by_cases hmi : m = i
        · rw [hmi]
          have hsj : σ i = j := Equiv.swap_apply_left i j
          simp [hsj, ε, signVar, hij]
        · have hsm : σ m = m := Equiv.swap_apply_of_ne_of_ne hmi hmj
          simp [hsm, ε, hmi, hmj, signVar]
    have h0 : ev (signedActPoly g P) = ev P := AlgHom.congr_fun hev P
    rw [hg, map_neg] at h0
    have h2 : MvPolynomial.C (2 : ℚ) * ev P = 0 := by
      have : (2 : MvPolynomial (Fin k) ℚ) * ev P = ev P + ev P := by ring
      rw [map_ofNat, this]
      exact eq_neg_iff_add_eq_zero.mp h0.symm
    exact (mul_eq_zero.mp h2).resolve_left (by simp)

lemma one_sub_two_X_dvd_of_signed_anti {k : ℕ} (P : MvPolynomial (Fin k) ℚ)
    (hanti : ∀ g : SignedPerm k,
      signedActPoly g P = ((signedSign g : ℤ) : MvPolynomial (Fin k) ℚ) * P)
    (i : Fin k) :
    (1 - 2 * MvPolynomial.X i) ∣ P := by
  have hd : (MvPolynomial.X i - MvPolynomial.C (1 / 2 : ℚ)) ∣ P := by
    apply linear_dvd_of_root i (MvPolynomial.C (1 / 2 : ℚ))
    · simp
    · let ε : Fin k → ℤˣ := fun m => if m = i then -1 else 1
      let g : SignedPerm k := (1, ε)
      have hsign : (signedSign g : ℤ) = -1 := by
        unfold signedSign
        have h2 : ∏ m : Fin k, ε m = -1 := by
          rw [Finset.prod_eq_single i]
          · simp [ε]
          · intro b _ hbi; simp [ε, hbi]
          · intro h; exact absurd (Finset.mem_univ i) h
        simp [g, h2]
      have hg := hanti g
      rw [hsign, Int.cast_neg, Int.cast_one, neg_one_mul] at hg
      let ev : MvPolynomial (Fin k) ℚ →ₐ[ℚ] MvPolynomial (Fin k) ℚ :=
        MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin k → MvPolynomial (Fin k) ℚ) i (MvPolynomial.C (1 / 2 : ℚ)))
      have hev : ev.comp (signedActPoly g).toAlgHom = ev := by
        ext m
        simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom,
          signedActPoly, AlgEquiv.trans_apply, permActPoly, MvPolynomial.renameEquiv_apply,
          MvPolynomial.rename_X, signActPoly, AlgEquiv.ofAlgHom_apply, signActHom, MvPolynomial.aeval_X,
          ev, g, Equiv.Perm.coe_one, id_eq]
        by_cases hmi : m = i
        · rw [hmi]
          have hneg1 : (-1 : ℤˣ) ≠ 1 := by decide
          simp only [ε, ↓reduceIte, signVar, hneg1, map_sub, map_one, MvPolynomial.aeval_X,
            Function.update_self]
          rw [show (1 : MvPolynomial (Fin k) ℚ) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm,
            ← map_sub]
          norm_num
        · simp [ε, hmi, signVar]
      have h0 : ev (signedActPoly g P) = ev P := AlgHom.congr_fun hev P
      rw [hg, map_neg] at h0
      have h2 : MvPolynomial.C (2 : ℚ) * ev P = 0 := by
        have : (2 : MvPolynomial (Fin k) ℚ) * ev P = ev P + ev P := by ring
        rw [map_ofNat, this]
        exact eq_neg_iff_add_eq_zero.mp h0.symm
      exact (mul_eq_zero.mp h2).resolve_left (by simp)
  rcases hd with ⟨Q, hQ⟩
  refine ⟨MvPolynomial.C (-1 / 2 : ℚ) * Q, ?_⟩
  rw [hQ]
  have hlin : (1 - 2 * MvPolynomial.X i : MvPolynomial (Fin k) ℚ) * MvPolynomial.C (-1 / 2 : ℚ) =
      MvPolynomial.X i - MvPolynomial.C (1 / 2 : ℚ) := by
    rw [sub_mul, one_mul, mul_assoc, mul_comm (MvPolynomial.X i), ← mul_assoc]
    have h2 : (2 : MvPolynomial (Fin k) ℚ) * MvPolynomial.C (-1 / 2 : ℚ) = -1 := by
      rw [show (2 : MvPolynomial (Fin k) ℚ) = MvPolynomial.C 2 from (map_ofNat MvPolynomial.C 2).symm,
        ← map_mul]
      norm_num
    rw [h2]
    have hneg : (MvPolynomial.C (-1 / 2 : ℚ) : MvPolynomial (Fin k) ℚ) = -(MvPolynomial.C (1 / 2 : ℚ)) := by
      rw [← map_neg]; norm_num
    rw [hneg]
    ring
  rw [← mul_assoc, hlin]

lemma linear_not_dvd_of_eval_ne {k : ℕ} (p q : MvPolynomial (Fin k) ℚ)
    (hp : p.totalDegree = 1) (hq : q.totalDegree = 1)
    (hdiff : ∀ c : ℚ, MvPolynomial.C c * p ≠ q) :
    ¬ p ∣ q := by
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := by intro h; simp [h] at hr; rw [hr] at hq; simp at hq
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp
  have hdeg := MvPolynomial.totalDegree_mul_of_isDomain hp0 hr0
  rw [← hr, hp, hq] at hdeg
  have hrdeg : r.totalDegree = 0 := by omega
  have hrC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hrdeg
  rw [hrC, mul_comm] at hr
  exact hdiff (r.coeff 0) hr.symm

theorem prove_claim_10 : claim_10 := by
  intro k P hanti
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 < p.2
  have hprod : vandermondePoly k = ∏ p ∈ pairs, (MvPolynomial.X p.2 - MvPolynomial.X p.1) := by
    unfold vandermondePoly
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun s _ => (s.1, s.2)) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hs
      simp [pairs, hs]
    · intro s₁ _ s₂ _ h
      cases s₁; cases s₂; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    · intro p hp
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p.1, p.2⟩, by simp [hp], rfl⟩
    · intro s _; rfl
  rw [hprod]
  apply prod_dvd_of_primes_not_dvd
  · intro p hp
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact prime_of_totalDegree_one _ (totalDegree_X_sub_X (ne_of_lt hp))
  · intro p hp
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact X_sub_X_dvd_of_anti P hanti (ne_of_lt hp)
  · intro p hp q hq hpq
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    apply linear_not_dvd_of_eval_ne _ _ (totalDegree_X_sub_X (ne_of_lt hp)) (totalDegree_X_sub_X (ne_of_lt hq))
    intro c hc
    have hev : ∀ m : Fin k, c * ((if p.2 = m then (1 : ℚ) else 0) - (if p.1 = m then 1 else 0)) =
        (if q.2 = m then (1 : ℚ) else 0) - (if q.1 = m then 1 else 0) := by
      intro m
      simpa [Pi.single_apply, eq_comm] using congr_arg (MvPolynomial.eval (Pi.single m (1 : ℚ))) hc
    have hq2 := hev q.2
    have hq1 := hev q.1
    have hne_q : q.1 ≠ q.2 := ne_of_lt hq
    simp only [↓reduceIte, hne_q, hne_q.symm, sub_zero, zero_sub] at hq2 hq1
    by_cases h1 : p.2 = q.2
    · by_cases h2 : p.1 = q.1
      · exact hpq (Prod.ext h2 h1)
      · have hne2 : p.2 ≠ q.1 := by rw [h1]; exact hne_q.symm
        simp [h2, hne2] at hq1
    · by_cases h2 : p.1 = q.2
      · have hne1 : p.2 ≠ q.1 := by omega
        have hne2 : p.1 ≠ q.1 := by omega
        simp [hne1, hne2] at hq1
      · simp [h1, h2] at hq2

theorem prove_claim_11 : claim_11 := by
  intro k P hanti
  let idxType := Fin k ⊕ ((Fin k × Fin k) ⊕ (Fin k × Fin k))
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 < p.2
  let s : Finset idxType :=
    (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) ∪
    ((pairs.map ⟨Sum.inl, Sum.inl_injective⟩).map ⟨Sum.inr, Sum.inr_injective⟩) ∪
    ((pairs.map ⟨Sum.inr, Sum.inr_injective⟩).map ⟨Sum.inr, Sum.inr_injective⟩)
  let fac : idxType → MvPolynomial (Fin k) ℚ := fun x =>
    match x with
    | Sum.inl i => 1 - 2 * MvPolynomial.X i
    | Sum.inr (Sum.inl p) => MvPolynomial.X p.2 - MvPolynomial.X p.1
    | Sum.inr (Sum.inr p) => MvPolynomial.X p.2 + MvPolynomial.X p.1 - 1
  have hprod : deltaPoly k = ∏ x ∈ s, fac x := by
    unfold deltaPoly
    have hd1 : Disjoint (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset idxType)
        ((pairs.map ⟨Sum.inl, Sum.inl_injective⟩).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and] at hx1 hx2
      rcases hx1 with ⟨i, rfl⟩
      rcases hx2 with ⟨_, _, h⟩
      cases h
    have hd2 : Disjoint ((Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset idxType) ∪
        ((pairs.map ⟨Sum.inl, Sum.inl_injective⟩).map ⟨Sum.inr, Sum.inr_injective⟩))
        ((pairs.map ⟨Sum.inr, Sum.inr_injective⟩).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
        true_and] at hx1 hx2
      rcases hx2 with ⟨_, ⟨p, -, rfl⟩, rfl⟩
      rcases hx1 with ⟨i, hi⟩ | ⟨_, ⟨q, -, rfl⟩, hq⟩
      · cases hi
      · cases hq
    rw [Finset.prod_union hd2, Finset.prod_union hd1, Finset.prod_map, Finset.prod_map,
      Finset.prod_map, Finset.prod_map, Finset.prod_map]
    simp only [Function.Embedding.coeFn_mk, fac, mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib, Finset.prod_sigma']
    refine Finset.prod_bij (fun s _ => (s.1, s.2)) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at ht
      simp [pairs, ht]
    · intro t₁ _ t₂ _ h
      cases t₁; cases t₂; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    · intro p hp
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p.1, p.2⟩, by simp [hp], rfl⟩
    · intro t _; rfl
  rw [hprod]
  have hantiS : ∀ π : Equiv.Perm (Fin k),
      permActPoly π P = ((Equiv.Perm.sign π : ℤ) : MvPolynomial (Fin k) ℚ) * P := by
    intro π
    have h := hanti (π, fun _ => 1)
    have hs : signedSign (π, fun _ => 1) = Equiv.Perm.sign π := by simp [signedSign]
    have ha : signedActPoly (π, fun _ => 1) P = permActPoly π P := by
      have hid : signActPoly (fun _ : Fin k => (1 : ℤˣ)) = AlgEquiv.refl := by
        ext i; simp [signActPoly, signActHom, signVar]
      simp [signedActPoly, hid]
    rw [hs, ha] at h
    exact h
  have hdeg : ∀ x ∈ s, (fac x).totalDegree = 1 := by
    intro x hx
    simp only [s, Finset.mem_union, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and, pairs, Finset.mem_filter] at hx
    rcases hx with (⟨i, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩) | ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    · exact totalDegree_one_sub_two_X i
    · exact totalDegree_X_sub_X (ne_of_lt hp)
    · exact totalDegree_X_add_X_sub_one (ne_of_lt hp)
  apply prod_dvd_of_primes_not_dvd
  · intro x hx; exact prime_of_totalDegree_one _ (hdeg x hx)
  · intro x hx
    simp only [s, Finset.mem_union, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and, pairs, Finset.mem_filter] at hx
    rcases hx with (⟨i, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩) | ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    · exact one_sub_two_X_dvd_of_signed_anti P hanti i
    · exact X_sub_X_dvd_of_anti P hantiS (ne_of_lt hp)
    · exact X_add_X_sub_one_dvd_of_signed_anti P hanti (ne_of_lt hp)
  · intro x hx y hy hxy
    apply linear_not_dvd_of_eval_ne _ _ (hdeg x hx) (hdeg y hy)
    intro c hc
    have hev0 := congr_arg (MvPolynomial.eval (0 : Fin k → ℚ)) hc
    have hev1 : ∀ m : Fin k,
        c * (MvPolynomial.eval (Pi.single m (1 : ℚ)) (fac x) - MvPolynomial.eval 0 (fac x)) =
        (MvPolynomial.eval (Pi.single m (1 : ℚ)) (fac y) - MvPolynomial.eval 0 (fac y)) := by
      intro m
      have h1 := congr_arg (MvPolynomial.eval (Pi.single m (1 : ℚ))) hc
      simp only [map_mul, MvPolynomial.eval_C] at h1 hev0
      linarith
    simp only [map_mul, MvPolynomial.eval_C] at hev0
    simp only [s, Finset.mem_union, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and, pairs, Finset.mem_filter] at hx hy
    rcases hx with (⟨i, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩) | ⟨_, ⟨p, hp, rfl⟩, rfl⟩ <;>
    rcases hy with (⟨j, rfl⟩ | ⟨_, ⟨q, hq, rfl⟩, rfl⟩) | ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    · have hij : i ≠ j := fun h => hxy (by rw [h])
      have h1 := hev1 j
      simp [fac, Pi.single_apply, hij] at h1
    · simp [fac] at hev0
      subst hev0
      have hq2 := hev1 q.2
      simp [fac, Pi.single_apply, ne_of_lt hq] at hq2
    · simp [fac] at hev0
      have hc1 : c = -1 := by linarith
      subst hc1
      by_cases h1 : i = q.1
      · subst h1
        have hq2 := hev1 q.2
        simp [fac, Pi.single_apply, ne_of_lt hq] at hq2
      · have hq1 := hev1 q.1
        simp [fac, Pi.single_apply, h1, ne_of_gt hq] at hq1
    · simp [fac] at hev0
    · have hpq : p ≠ q := fun h => hxy (by rw [h])
      have hq2 := hev1 q.2
      have hq1 := hev1 q.1
      simp only [fac, map_sub, MvPolynomial.eval_X, Pi.zero_apply, sub_zero,
        Pi.single_apply, ↓reduceIte, ne_of_lt hq, ne_of_gt hq, zero_sub] at hq2 hq1
      by_cases h1 : p.2 = q.2
      · by_cases h2 : p.1 = q.1
        · exact hpq (Prod.ext h2 h1)
        · have hne : p.2 ≠ q.1 := by rw [h1]; exact ne_of_gt hq
          simp [h2, hne] at hq1
      · by_cases h2 : p.1 = q.2
        · have hne1 : p.2 ≠ q.1 := by omega
          have hne2 : p.1 ≠ q.1 := by omega
          simp [hne1, hne2] at hq1
        · simp [h1, h2] at hq2
    · simp [fac] at hev0
    · simp [fac] at hev0
      have hc1 : c = -1 := by linarith
      subst hc1
      by_cases h1 : j = p.1
      · subst h1
        have hp2 := hev1 p.2
        simp [fac, Pi.single_apply, ne_of_lt hp] at hp2
      · have hp1 := hev1 p.1
        simp [fac, Pi.single_apply, h1, ne_of_gt hp] at hp1
    · simp [fac] at hev0
      have hc0 : c = 0 := by linarith
      subst hc0
      have hq2 := hev1 q.2
      simp [fac, Pi.single_apply, ne_of_lt hq] at hq2
    · have hpq : p ≠ q := fun h => hxy (by rw [h])
      simp [fac] at hev0
      have hc1 : c = 1 := by linarith
      subst hc1
      have hq2 := hev1 q.2
      have hq1 := hev1 q.1
      simp only [fac, map_sub, map_add, map_one, MvPolynomial.eval_X, Pi.zero_apply,
        Pi.single_apply, ↓reduceIte, ne_of_lt hq, ne_of_gt hq, add_zero, zero_add,
        sub_neg_eq_add, one_mul] at hq2 hq1
      by_cases h1 : p.2 = q.2
      · by_cases h2 : p.1 = q.1
        · exact hpq (Prod.ext h2 h1)
        · have hne : p.2 ≠ q.1 := by rw [h1]; exact ne_of_gt hq
          simp [h2, hne] at hq1
      · by_cases h2 : p.1 = q.2
        · have hne1 : p.2 ≠ q.1 := by omega
          have hne2 : p.1 ≠ q.1 := by omega
          simp [hne1, hne2] at hq1
        · simp [h1, h2] at hq2

lemma deltaPoly_signAct {k : ℕ} (ε : Fin k → ℤˣ) :
    signActPoly ε (deltaPoly k) =
      (((∏ i : Fin k, ε i : ℤˣ) : ℤ) : MvPolynomial (Fin k) ℚ) * deltaPoly k := by
  unfold deltaPoly
  rw [map_mul, map_prod, map_prod]
  have h1 : ∏ i : Fin k, signActPoly ε (1 - 2 * MvPolynomial.X i) =
      (((∏ i : Fin k, ε i : ℤˣ) : ℤ) : MvPolynomial (Fin k) ℚ) *
      ∏ i : Fin k, (1 - 2 * MvPolynomial.X i) := by
    rw [show ((∏ i : Fin k, ε i : ℤˣ) : ℤ) = ∏ i : Fin k, (ε i : ℤ) from map_prod (Units.coeHom ℤ) ε Finset.univ,
      Int.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [signActPoly, AlgEquiv.ofAlgHom_apply, signActHom, map_sub, map_one, map_mul,
      map_ofNat, MvPolynomial.aeval_X]
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [signVar, h] <;> ring
  have h2 : ∏ i : Fin k, signActPoly ε (∏ j ∈ Finset.Ioi i,
      (MvPolynomial.X j - MvPolynomial.X i) * (MvPolynomial.X j + MvPolynomial.X i - 1)) =
      ∏ i : Fin k, ∏ j ∈ Finset.Ioi i,
        (MvPolynomial.X j - MvPolynomial.X i) * (MvPolynomial.X j + MvPolynomial.X i - 1) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [signActPoly, AlgEquiv.ofAlgHom_apply, signActHom, map_mul, map_sub, map_add,
      map_one, MvPolynomial.aeval_X]
    rcases Int.units_eq_one_or (ε i) with hi | hi <;>
    rcases Int.units_eq_one_or (ε j) with hj | hj <;>
    simp [signVar, hi, hj] <;> ring
  rw [h1, h2, mul_assoc]

lemma deltaPoly_permAct {k : ℕ} (π : Equiv.Perm (Fin k)) :
    permActPoly π (deltaPoly k) =
      ((Equiv.Perm.sign π : ℤ) : MvPolynomial (Fin k) ℚ) * deltaPoly k := by
  unfold deltaPoly
  rw [map_mul, map_prod]
  have h1 : ∏ i : Fin k, permActPoly π (1 - 2 * MvPolynomial.X i) =
      ∏ i : Fin k, (1 - 2 * MvPolynomial.X i) := by
    simp only [permActPoly, map_sub, map_one, map_mul, map_ofNat, MvPolynomial.renameEquiv_apply,
      MvPolynomial.rename_X]
    exact Equiv.prod_comp π (fun i => 1 - 2 * MvPolynomial.X i)
  have h2 : permActPoly π (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i)) =
      ((Equiv.Perm.sign π : ℤ) : MvPolynomial (Fin k) ℚ) *
      ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i) := by
    change permActPoly π (vandermondePoly k) =
      ((Equiv.Perm.sign π : ℤ) : MvPolynomial (Fin k) ℚ) * vandermondePoly k
    rw [← prove_claim_6 k, map_sum, Finset.mul_sum]
    have hbij : ∑ σ : Equiv.Perm (Fin k),
        permActPoly π (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin k) ℚ) *
          permActPoly σ (∏ i : Fin k, MvPolynomial.X i ^ i.val)) =
        ∑ σ : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign π : ℤ) : MvPolynomial (Fin k) ℚ) *
          (((Equiv.Perm.sign (π * σ) : ℤ) : MvPolynomial (Fin k) ℚ) *
            permActPoly (π * σ) (∏ i : Fin k, MvPolynomial.X i ^ i.val)) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_mul, map_intCast, permActPoly_mul, ← mul_assoc]
      congr 1
      rw [← Int.cast_mul, map_mul, Units.val_mul, ← mul_assoc]
      have hsq : (Equiv.Perm.sign π : ℤ) * (Equiv.Perm.sign π : ℤ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
      rw [hsq, one_mul]
    rw [hbij]
    exact Equiv.sum_comp (Equiv.mulLeft π) (fun τ =>
      ((Equiv.Perm.sign π : ℤ) : MvPolynomial (Fin k) ℚ) *
      (((Equiv.Perm.sign τ : ℤ) : MvPolynomial (Fin k) ℚ) *
        permActPoly τ (∏ i : Fin k, MvPolynomial.X i ^ i.val)))
  have h3 : permActPoly π (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j + MvPolynomial.X i - 1)) =
      ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j + MvPolynomial.X i - 1) := by
    have hsym : ∀ (f : Fin k → Fin k → MvPolynomial (Fin k) ℚ),
        (∀ i j, f i j = f j i) →
        ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, f (π i) (π j) =
        ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, f i j := by
      intro f hf
      let pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 < p.2
      have hconv : ∀ g : Fin k → Fin k → MvPolynomial (Fin k) ℚ,
          ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, g i j = ∏ p ∈ pairs, g p.1 p.2 := by
        intro g
        rw [Finset.prod_sigma']
        refine Finset.prod_bij (fun s _ => (s.1, s.2))
          (fun s hs => by simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hs; simp [pairs, hs])
          (fun s₁ _ s₂ _ h => by cases s₁; cases s₂; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl)
          (fun p hp => by simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact ⟨⟨p.1, p.2⟩, by simp [hp], rfl⟩)
          (fun _ _ => rfl)
      rw [hconv, hconv]
      let φ : Fin k × Fin k → Fin k × Fin k := fun p =>
        if π p.1 < π p.2 then (π p.1, π p.2) else (π p.2, π p.1)
      refine Finset.prod_bij (fun p _ => φ p) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have hne : π p.1 ≠ π p.2 := fun h => ne_of_lt hp (π.injective h)
        dsimp only [φ]
        split_ifs with h
        · exact h
        · exact lt_of_le_of_ne (not_lt.mp h) hne.symm
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        dsimp only [φ] at heq
        split_ifs at heq with h1 h2 h2
        · simp only [Prod.mk.injEq] at heq
          exact Prod.ext (π.injective heq.1) (π.injective heq.2)
        · simp only [Prod.mk.injEq] at heq
          have e1 := π.injective heq.1
          have e2 := π.injective heq.2
          omega
        · simp only [Prod.mk.injEq] at heq
          have e1 := π.injective heq.1
          have e2 := π.injective heq.2
          omega
        · simp only [Prod.mk.injEq] at heq
          exact Prod.ext (π.injective heq.2) (π.injective heq.1)
      · intro q hq
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hne : π⁻¹ q.1 ≠ π⁻¹ q.2 := fun h => ne_of_lt hq (π⁻¹.injective h)
        have h1 : π (π⁻¹ q.1) = q.1 := π.apply_symm_apply q.1
        have h2 : π (π⁻¹ q.2) = q.2 := π.apply_symm_apply q.2
        by_cases hlt : π⁻¹ q.1 < π⁻¹ q.2
        · refine ⟨(π⁻¹ q.1, π⁻¹ q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
          simp [φ, h1, h2, hq]
        · have hgt : π⁻¹ q.2 < π⁻¹ q.1 := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
          refine ⟨(π⁻¹ q.2, π⁻¹ q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
          simp [φ, h1, h2, not_lt.mpr (le_of_lt hq)]
      · intro p _
        dsimp only [φ]
        split_ifs
        · rfl
        · exact hf (π p.1) (π p.2)
    have hmp : permActPoly π (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j + MvPolynomial.X i - 1)) =
        ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X (π j) + MvPolynomial.X (π i) - 1) := by
      simp [permActPoly, MvPolynomial.renameEquiv_apply]
    rw [hmp]
    exact hsym (fun i j => MvPolynomial.X j + MvPolynomial.X i - 1) (fun i j => by ring)
  have hsplit : (∏ i : Fin k, ∏ j ∈ Finset.Ioi i,
      ((MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin k) ℚ) *
        (MvPolynomial.X j + MvPolynomial.X i - 1 : MvPolynomial (Fin k) ℚ))) =
      (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) *
      (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j + MvPolynomial.X i - 1 : MvPolynomial (Fin k) ℚ)) := by
    simp only [Finset.prod_mul_distrib]
  rw [h1, hsplit, map_mul, h2, h3]
  ring

lemma deltaPoly_signedAct {k : ℕ} (g : SignedPerm k) :
    signedActPoly g (deltaPoly k) =
      ((signedSign g : ℤ) : MvPolynomial (Fin k) ℚ) * deltaPoly k := by
  simp only [signedActPoly, AlgEquiv.trans_apply, deltaPoly_permAct, map_mul, map_intCast,
    deltaPoly_signAct, signedSign, Units.val_mul, Int.cast_mul]
  ring

lemma mv_degreeOf_mul {k : ℕ} (v0 : Fin k) (p q : MvPolynomial (Fin k) ℚ) (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).degreeOf v0 = p.degreeOf v0 + q.degreeOf v0 := by
  let e : Option {m : Fin k // m ≠ v0} ≃ Fin k :=
    { toFun := fun o => o.elim v0 Subtype.val
      invFun := fun m => if hm : m = v0 then none else some ⟨m, hm⟩
      left_inv := fun o => by cases o with | none => simp | some s => simp [s.2]
      right_inv := fun m => by by_cases hm : m = v0 <;> simp [hm] }
  let φ : MvPolynomial (Fin k) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial {m : Fin k // m ≠ v0} ℚ) :=
    (MvPolynomial.renameEquiv ℚ e.symm).trans (MvPolynomial.optionEquivLeft ℚ _)
  have hφdeg : ∀ f : MvPolynomial (Fin k) ℚ, f.degreeOf v0 = (φ f).natDegree := by
    intro f
    have hinv : e.symm v0 = none := by simp [e]
    have h1 : f.degreeOf v0 = (MvPolynomial.rename e.symm f).degreeOf none := by
      rw [← hinv]
      exact (MvPolynomial.degreeOf_rename_of_injective e.symm.injective v0).symm
    rw [h1]
    simp only [φ, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
      MvPolynomial.natDegree_optionEquivLeft]
  rw [hφdeg (p * q), hφdeg p, hφdeg q, map_mul,
    Polynomial.natDegree_mul ((map_ne_zero_iff φ φ.injective).mpr hp)
      ((map_ne_zero_iff φ φ.injective).mpr hq)]

lemma mv_degreeOf_prod {k : ℕ} {ι : Type*} (v0 : Fin k) (s : Finset ι)
    (f : ι → MvPolynomial (Fin k) ℚ) (hf : ∀ a ∈ s, f a ≠ 0) :
    (∏ a ∈ s, f a).degreeOf v0 = ∑ a ∈ s, (f a).degreeOf v0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      mv_degreeOf_mul v0 _ _ (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun b hb => hf b (Finset.mem_insert_of_mem hb)),
      ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))]

lemma mv_degreeOf_eq_zero_of_notMem_vars {k : ℕ} (v : Fin k) (p : MvPolynomial (Fin k) ℚ)
    (hv : v ∉ p.vars) : p.degreeOf v = 0 := by
  by_contra h
  exact hv (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr h)

lemma mv_vars_sub_subset {k : ℕ} (p q : MvPolynomial (Fin k) ℚ) :
    (p - q).vars ⊆ p.vars ∪ q.vars := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.vars_add_subset p (-q)).trans (by rw [MvPolynomial.vars_neg])

lemma deltaPoly_degreeOf_zero {k : ℕ} (hk : 1 ≤ k) :
    (deltaPoly k).degreeOf ⟨0, by omega⟩ = 2 * k - 1 ∧ deltaPoly k ≠ 0 := by
  let v0 : Fin k := ⟨0, by omega⟩
  have hdeg_lin : ∀ i : Fin k,
      (1 - 2 * MvPolynomial.X i : MvPolynomial (Fin k) ℚ).degreeOf v0 = if i = v0 then 1 else 0 := by
    intro i
    by_cases hi : i = v0
    · subst hi
      simp only [↓reduceIte]
      apply le_antisymm
      · exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans (by rw [totalDegree_one_sub_two_X])
      · rw [MvPolynomial.degreeOf_eq_sup]
        have hmem : Finsupp.single v0 1 ∈ (1 - 2 * MvPolynomial.X v0 : MvPolynomial (Fin k) ℚ).support := by
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_one]
          have h2 : (2 : MvPolynomial (Fin k) ℚ) * MvPolynomial.X v0 = MvPolynomial.C 2 * MvPolynomial.X v0 := by
            rw [map_ofNat]
          rw [h2, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          have hne0 : (0 : Fin k →₀ ℕ) ≠ Finsupp.single v0 1 :=
            (Finsupp.single_ne_zero.mpr one_ne_zero).symm
          simp [hne0]
        calc 1 = (Finsupp.single v0 1) v0 := by simp
          _ ≤ (1 - 2 * MvPolynomial.X v0 : MvPolynomial (Fin k) ℚ).support.sup (fun m => m v0) :=
              Finset.le_sup (f := fun m : Fin k →₀ ℕ => m v0) hmem
    · simp only [hi, ↓reduceIte]
      apply mv_degreeOf_eq_zero_of_notMem_vars
      intro hv
      rw [sub_eq_add_neg] at hv
      have hsub := MvPolynomial.vars_add_subset _ _ hv
      simp only [MvPolynomial.vars_one, Finset.empty_union, MvPolynomial.vars_neg] at hsub
      have h2 : (2 : MvPolynomial (Fin k) ℚ) = MvPolynomial.C 2 := (map_ofNat MvPolynomial.C 2).symm
      rw [h2] at hsub
      have hmul := MvPolynomial.vars_mul (MvPolynomial.C (2 : ℚ)) (MvPolynomial.X i) hsub
      simp [Ne.symm hi] at hmul
  have hne_lin : ∀ i : Fin k, (1 - 2 * MvPolynomial.X i : MvPolynomial (Fin k) ℚ) ≠ 0 := by
    intro i h; have := totalDegree_one_sub_two_X i; rw [h] at this; simp at this
  have hdeg_sub : ∀ i j : Fin k, i < j →
      (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin k) ℚ).degreeOf v0 =
        if i = v0 then 1 else 0 := by
    intro i j hij
    by_cases hi : i = v0
    · subst hi
      simp only [↓reduceIte]
      apply le_antisymm
      · exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans (by rw [totalDegree_X_sub_X (ne_of_lt hij)])
      · rw [MvPolynomial.degreeOf_eq_sup]
        have hmem : Finsupp.single v0 1 ∈ (MvPolynomial.X j - MvPolynomial.X v0 : MvPolynomial (Fin k) ℚ).support := by
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
          have hne : Finsupp.single j 1 ≠ Finsupp.single v0 1 := by
            intro h; have := congr_arg (fun f : Fin k →₀ ℕ => f j) h; simp [ne_of_gt hij] at this
          simp [hne]
        calc 1 = (Finsupp.single v0 1) v0 := by simp
          _ ≤ (MvPolynomial.X j - MvPolynomial.X v0 : MvPolynomial (Fin k) ℚ).support.sup (fun m => m v0) :=
              Finset.le_sup (f := fun m : Fin k →₀ ℕ => m v0) hmem
    · simp only [hi, ↓reduceIte]
      have hjv : j ≠ v0 := by
        intro h; rw [h] at hij; exact absurd hij (not_lt.mpr (Nat.zero_le i.val))
      apply mv_degreeOf_eq_zero_of_notMem_vars
      intro hv
      rw [sub_eq_add_neg] at hv
      have := MvPolynomial.vars_add_subset _ _ hv
      simp [MvPolynomial.vars_neg, Ne.symm hi, Ne.symm hjv] at this
  have hdeg_add : ∀ i j : Fin k, i < j →
      (MvPolynomial.X j + MvPolynomial.X i - 1 : MvPolynomial (Fin k) ℚ).degreeOf v0 =
        if i = v0 then 1 else 0 := by
    intro i j hij
    by_cases hi : i = v0
    · subst hi
      simp only [↓reduceIte]
      apply le_antisymm
      · exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans (by rw [totalDegree_X_add_X_sub_one (ne_of_lt hij)])
      · rw [MvPolynomial.degreeOf_eq_sup]
        have hmem : Finsupp.single v0 1 ∈ (MvPolynomial.X j + MvPolynomial.X v0 - 1 : MvPolynomial (Fin k) ℚ).support := by
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add,
            Finsupp.coe_add, Pi.add_apply, MvPolynomial.coeff_X, MvPolynomial.coeff_X, MvPolynomial.coeff_one]
          have hne : Finsupp.single j 1 ≠ Finsupp.single v0 1 := by
            intro h; have := congr_arg (fun f : Fin k →₀ ℕ => f j) h; simp [ne_of_gt hij] at this
          have hne0 : (0 : Fin k →₀ ℕ) ≠ Finsupp.single v0 1 :=
            (Finsupp.single_ne_zero.mpr one_ne_zero).symm
          simp [hne, hne0]
        calc 1 = (Finsupp.single v0 1) v0 := by simp
          _ ≤ (MvPolynomial.X j + MvPolynomial.X v0 - 1 : MvPolynomial (Fin k) ℚ).support.sup (fun m => m v0) :=
              Finset.le_sup (f := fun m : Fin k →₀ ℕ => m v0) hmem
    · simp only [hi, ↓reduceIte]
      have hjv : j ≠ v0 := by
        intro h; rw [h] at hij; exact absurd hij (not_lt.mpr (Nat.zero_le i.val))
      apply mv_degreeOf_eq_zero_of_notMem_vars
      intro hv
      rw [sub_eq_add_neg] at hv
      have h1 := MvPolynomial.vars_add_subset _ _ hv
      simp only [MvPolynomial.vars_neg, MvPolynomial.vars_one, Finset.union_empty] at h1
      have h2 := MvPolynomial.vars_add_subset _ _ h1
      simp [Ne.symm hi, Ne.symm hjv] at h2
  have hne_sub : ∀ i j : Fin k, i < j → (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin k) ℚ) ≠ 0 := by
    intro i j hij h; have := totalDegree_X_sub_X (ne_of_lt hij); rw [h] at this; simp at this
  have hne_add : ∀ i j : Fin k, i < j → (MvPolynomial.X j + MvPolynomial.X i - 1 : MvPolynomial (Fin k) ℚ) ≠ 0 := by
    intro i j hij h; have := totalDegree_X_add_X_sub_one (ne_of_lt hij); rw [h] at this; simp at this
  have hprod_ne1 : (∏ i : Fin k, (1 - 2 * MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hne_lin i
  have hprod_ne2 : (∏ i : Fin k, ∏ j ∈ Finset.Ioi i,
      (MvPolynomial.X j - MvPolynomial.X i) * (MvPolynomial.X j + MvPolynomial.X i - 1) :
      MvPolynomial (Fin k) ℚ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun j hj =>
        mul_ne_zero (hne_sub i j (Finset.mem_Ioi.mp hj)) (hne_add i j (Finset.mem_Ioi.mp hj))
  have hne : deltaPoly k ≠ 0 := mul_ne_zero hprod_ne1 hprod_ne2
  refine ⟨?_, hne⟩
  have hs1 : ∑ i : Fin k, (1 - 2 * MvPolynomial.X i : MvPolynomial (Fin k) ℚ).degreeOf v0 = 1 := by
    simp [hdeg_lin]
  have hs2 : ∑ i : Fin k, (∏ j ∈ Finset.Ioi i,
      (MvPolynomial.X j - MvPolynomial.X i) * (MvPolynomial.X j + MvPolynomial.X i - 1) :
      MvPolynomial (Fin k) ℚ).degreeOf v0 = 2 * (k - 1) := by
    have hinner : ∀ i : Fin k,
        (∏ j ∈ Finset.Ioi i,
          (MvPolynomial.X j - MvPolynomial.X i) * (MvPolynomial.X j + MvPolynomial.X i - 1) :
          MvPolynomial (Fin k) ℚ).degreeOf v0 =
        if i = v0 then 2 * (Finset.Ioi v0).card else 0 := by
      intro i
      have hp := mv_degreeOf_prod v0 (Finset.Ioi i)
        (fun j => ((MvPolynomial.X j - MvPolynomial.X i) * (MvPolynomial.X j + MvPolynomial.X i - 1) :
          MvPolynomial (Fin k) ℚ))
        (fun j hj => mul_ne_zero (hne_sub i j (Finset.mem_Ioi.mp hj)) (hne_add i j (Finset.mem_Ioi.mp hj)))
      rw [hp]
      have hterm : ∀ j ∈ Finset.Ioi i,
          ((MvPolynomial.X j - MvPolynomial.X i) * (MvPolynomial.X j + MvPolynomial.X i - 1) :
            MvPolynomial (Fin k) ℚ).degreeOf v0 = if i = v0 then 2 else 0 := by
        intro j hj
        have hij := Finset.mem_Ioi.mp hj
        rw [mv_degreeOf_mul v0 _ _ (hne_sub i j hij) (hne_add i j hij), hdeg_sub i j hij, hdeg_add i j hij]
        split_ifs <;> omega
      rw [Finset.sum_congr rfl hterm]
      by_cases hi : i = v0
      · subst hi; simp [mul_comm]
      · simp [hi]
    rw [Finset.sum_congr rfl (fun i _ => hinner i)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hcard : (Finset.Ioi v0).card = k - 1 := by
      have hunion : Finset.Ioi v0 = Finset.univ.erase v0 := by
        ext j
        simp only [Finset.mem_Ioi, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · exact ne_of_gt
        · intro hj
          exact lt_of_le_of_ne (Nat.zero_le j.val) hj.symm
      rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_fin]
    rw [hcard]
  have hstep1 : (∏ i : Fin k, (1 - 2 * MvPolynomial.X i : MvPolynomial (Fin k) ℚ)).degreeOf v0 =
      ∑ i : Fin k, (1 - 2 * MvPolynomial.X i : MvPolynomial (Fin k) ℚ).degreeOf v0 :=
    mv_degreeOf_prod v0 Finset.univ _ (fun i _ => hne_lin i)
  have hstep2 : (∏ i : Fin k, (∏ j ∈ Finset.Ioi i,
      (MvPolynomial.X j - MvPolynomial.X i) * (MvPolynomial.X j + MvPolynomial.X i - 1) :
      MvPolynomial (Fin k) ℚ)).degreeOf v0 =
      ∑ i : Fin k, (∏ j ∈ Finset.Ioi i,
        (MvPolynomial.X j - MvPolynomial.X i) * (MvPolynomial.X j + MvPolynomial.X i - 1) :
        MvPolynomial (Fin k) ℚ).degreeOf v0 :=
    mv_degreeOf_prod v0 Finset.univ _ (fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
      mul_ne_zero (hne_sub i j (Finset.mem_Ioi.mp hj)) (hne_add i j (Finset.mem_Ioi.mp hj)))
  unfold deltaPoly
  change ((∏ i : Fin k, (1 - 2 * MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) *
    (∏ i : Fin k, (∏ j ∈ Finset.Ioi i,
      (MvPolynomial.X j - MvPolynomial.X i) * (MvPolynomial.X j + MvPolynomial.X i - 1) :
      MvPolynomial (Fin k) ℚ))).degreeOf v0 = 2 * k - 1
  rw [mv_degreeOf_mul v0 _ _ hprod_ne1 hprod_ne2, hstep1, hstep2, hs1, hs2]
  omega

theorem prove_claim_12 : claim_12 := by
  intro k hk a hak ha2 hadec F
  let toF : MvPolynomial (Fin k) ℚ →+* FractionRing (MvPolynomial (Fin k) ℚ) :=
    algebraMap (MvPolynomial (Fin k) ℚ) (FractionRing (MvPolynomial (Fin k) ℚ))
  let mon : MvPolynomial (Fin k) ℚ :=
    ∏ i : Fin k, MvPolynomial.X i ^ (k - a i + (i.val + 1))
  let den : MvPolynomial (Fin k) ℚ :=
    ∏ i : Fin k, MvPolynomial.X i ^ (2 * k) * (1 - MvPolynomial.X i) ^ (2 * k)
  have hden_inv : ∀ g : SignedPerm k, signedActPoly g den = den := by
    intro g
    simp only [den, signedActPoly, AlgEquiv.trans_apply, permActPoly, MvPolynomial.renameEquiv_apply,
      map_prod, map_mul, map_pow, map_sub, map_one, MvPolynomial.rename_X,
      signActPoly, AlgEquiv.ofAlgHom_apply, signActHom, MvPolynomial.aeval_X]
    have h1 : ∀ i : Fin k,
        signVar (g.2 (g.1 i)) (g.1 i) ^ (2 * k) * (1 - signVar (g.2 (g.1 i)) (g.1 i)) ^ (2 * k) =
        MvPolynomial.X (g.1 i) ^ (2 * k) * (1 - MvPolynomial.X (g.1 i)) ^ (2 * k) := by
      intro i
      rcases Int.units_eq_one_or (g.2 (g.1 i)) with h | h
      · simp [signVar, h]
      · simp [signVar, h]; ring
    rw [Finset.prod_congr rfl (fun i _ => h1 i)]
    exact Equiv.prod_comp g.1 (fun j => MvPolynomial.X j ^ (2 * k) * (1 - MvPolynomial.X j) ^ (2 * k))
  have hF : ∀ g : SignedPerm k,
      signedActRat g F =
        toF (((signedSign g : ℤ) : MvPolynomial (Fin k) ℚ) * signedActPoly g mon * deltaPoly k) /
          toF den := by
    intro g
    change signedActRat g (toF (mon * deltaPoly k) / toF den) = _
    rw [map_div₀]
    have hcomm : ∀ p : MvPolynomial (Fin k) ℚ,
        signedActRat g (toF p) = toF (signedActPoly g p) := by
      intro p
      simp only [signedActRat, toF, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
        AlgEquiv.coe_ringEquiv]
    rw [hcomm, hcomm, hden_inv g, map_mul, deltaPoly_signedAct g]
    congr 2
    ring
  rw [Finset.sum_congr rfl (fun g _ => hF g), ← Finset.sum_div, ← map_sum]
  let Q : MvPolynomial (Fin k) ℚ :=
    ∑ g : SignedPerm k, ((signedSign g : ℤ) : MvPolynomial (Fin k) ℚ) * signedActPoly g mon
  have hsumQ : (∑ g : SignedPerm k,
      ((signedSign g : ℤ) : MvPolynomial (Fin k) ℚ) * signedActPoly g mon * deltaPoly k) =
      Q * deltaPoly k := by
    rw [Finset.sum_mul]
  rw [hsumQ]
  have hQ0 : Q = 0 := by
    have hQanti : ∀ h : SignedPerm k,
        signedActPoly h Q = ((signedSign h : ℤ) : MvPolynomial (Fin k) ℚ) * Q := by
      intro h
      simp only [Q, map_sum, Finset.mul_sum]
      have hbij : ∑ g : SignedPerm k,
          signedActPoly h (((signedSign g : ℤ) : MvPolynomial (Fin k) ℚ) * signedActPoly g mon) =
          ∑ g : SignedPerm k,
            ((signedSign h : ℤ) : MvPolynomial (Fin k) ℚ) *
            (((signedSign (signedMul h g) : ℤ) : MvPolynomial (Fin k) ℚ) *
              signedActPoly (signedMul h g) mon) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [map_mul, map_intCast, signedActPoly_mul, ← mul_assoc]
        congr 1
        rw [← Int.cast_mul, signedSign_mul, Units.val_mul, ← mul_assoc]
        have hsq : (signedSign h : ℤ) * (signedSign h : ℤ) = 1 := by
          rcases Int.units_eq_one_or (signedSign h) with hh | hh <;> simp [hh]
        rw [hsq, one_mul]
      rw [hbij]
      exact Equiv.sum_comp (signedMulEquiv h) (fun τ =>
        ((signedSign h : ℤ) : MvPolynomial (Fin k) ℚ) *
        (((signedSign τ : ℤ) : MvPolynomial (Fin k) ℚ) * signedActPoly τ mon))
    rcases prove_claim_11 k Q hQanti with ⟨R, hR⟩
    by_contra hQne
    have hRne : R ≠ 0 := by intro h; simp [h] at hR; exact hQne hR
    let v0 : Fin k := ⟨0, by omega⟩
    have hk2 : 2 ≤ k := le_trans (ha2 v0) (hak v0)
    have hQdeg : Q.degreeOf v0 ≤ 2 * k - 2 := by
      refine (MvPolynomial.degreeOf_sum_le v0 _ _).trans ?_
      refine Finset.sup_le fun g _ => ?_
      have hmul_le : (((signedSign g : ℤ) : MvPolynomial (Fin k) ℚ) * signedActPoly g mon).degreeOf v0 ≤
          (signedActPoly g mon).degreeOf v0 := by
        rcases Int.units_eq_one_or (signedSign g) with hs | hs
        · simp [hs]
        · simp [hs]
      refine hmul_le.trans ?_
      simp only [mon, signedActPoly, AlgEquiv.trans_apply, permActPoly, MvPolynomial.renameEquiv_apply,
        map_prod, map_pow, MvPolynomial.rename_X, signActPoly, AlgEquiv.ofAlgHom_apply,
        signActHom, MvPolynomial.aeval_X]
      refine (MvPolynomial.degreeOf_prod_le v0 _ _).trans ?_
      have hterm : ∀ i : Fin k,
          (signVar (g.2 (g.1 i)) (g.1 i) ^ (k - a i + (i.val + 1))).degreeOf v0 ≤
            if g.1 i = v0 then k - a i + (i.val + 1) else 0 := by
        intro i
        refine (MvPolynomial.degreeOf_pow_le v0 _ _).trans ?_
        by_cases hi : g.1 i = v0
        · simp only [hi, ↓reduceIte]
          have h1 : (signVar (g.2 v0) v0).degreeOf v0 ≤ 1 := by
            have hneg1 : (-1 : ℤˣ) ≠ 1 := by decide
            rcases Int.units_eq_one_or (g.2 v0) with hs | hs
            · simp [signVar, hs, MvPolynomial.degreeOf_X]
            · simp only [signVar, hs, hneg1, ↓reduceIte]
              exact (MvPolynomial.degreeOf_sub_le v0 _ _).trans (by simp [MvPolynomial.degreeOf_X])
          nlinarith
        · simp only [hi, ↓reduceIte]
          have h0 : (signVar (g.2 (g.1 i)) (g.1 i)).degreeOf v0 = 0 := by
            have hneg1 : (-1 : ℤˣ) ≠ 1 := by decide
            apply mv_degreeOf_eq_zero_of_notMem_vars
            intro hv
            rcases Int.units_eq_one_or (g.2 (g.1 i)) with hs | hs
            · simp [signVar, hs, hi, Ne.symm hi] at hv
            · simp only [signVar, hs, hneg1, ↓reduceIte] at hv
              have := mv_vars_sub_subset (1 : MvPolynomial (Fin k) ℚ) (MvPolynomial.X (g.1 i)) hv
              simp [hi, Ne.symm hi] at this
          rw [h0, mul_zero]
      refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
      have ha_ge := ha2 (g.1⁻¹ v0)
      have hi_lt := (g.1⁻¹ v0).isLt
      have hsum_eq : ∑ i : Fin k, (if g.1 i = v0 then k - a i + (i.val + 1) else 0) =
          k - a (g.1⁻¹ v0) + ((g.1⁻¹ v0).val + 1) := by
        rw [Finset.sum_eq_single (g.1⁻¹ v0)]
        · simp [g.1.apply_symm_apply v0]
        · intro b _ hb
          have : g.1 b ≠ v0 := fun h => hb (by rw [← h]; exact (g.1.symm_apply_apply b).symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum_eq]
      omega
    have hdelta := deltaPoly_degreeOf_zero hk
    have hRdeg : (deltaPoly k * R).degreeOf v0 ≥ 2 * k - 1 := by
      rw [mv_degreeOf_mul v0 (deltaPoly k) R hdelta.2 hRne, hdelta.1]
      omega
    rw [← hR] at hRdeg
    have hk2 : 2 ≤ k := le_trans (ha2 v0) (hak v0)
    omega
  rw [hQ0, zero_mul, map_zero, zero_div]

def magogSolLayer {k : ℕ} (prev : (Fin k → ℕ) → ℤ) (n : ℕ) (hk : 1 ≤ k) :
    ∀ s : ℕ, (Fin k → ℕ) → ℤ
  | 0, _ => 0
  | s + 1, a =>
    if a ⟨0, by omega⟩ ≥ n + 1 ∨ a ⟨k - 1, by omega⟩ = 0 ∨
       (∃ (i : Fin k) (hi : i.val + 1 < k), a ⟨i.val + 1, hi⟩ ≥ a i + 1) then 0
    else if ∑ i : Fin k, a i ≤ s + 1 then
      prev a - ∑ S ∈ (Finset.univ.erase (∅ : Finset (Fin k))),
        (-1 : ℤ) ^ S.card * magogSolLayer prev n hk s (shiftSub a S)
    else 0

lemma magogSolLayer_indep {k : ℕ} (prev : (Fin k → ℕ) → ℤ) (n : ℕ) (hk : 1 ≤ k)
    (s₁ s₂ : ℕ) (a : Fin k → ℕ) (h1 : ∑ i : Fin k, a i ≤ s₁) (h2 : ∑ i : Fin k, a i ≤ s₂) :
    magogSolLayer prev n hk s₁ a = magogSolLayer prev n hk s₂ a := by
  induction hs : ∑ i : Fin k, a i using Nat.strong_induction_on generalizing a s₁ s₂ with
  | ind m ih =>
    cases s₁ with
    | zero =>
      have h0 : a ⟨k - 1, by omega⟩ = 0 := by
        have hle := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨k - 1, by omega⟩ : Fin k))
        omega
      cases s₂ with
      | zero => rfl
      | succ s₂ =>
        unfold magogSolLayer
        simp [h0]
    | succ s₁ =>
      cases s₂ with
      | zero =>
        have h0 : a ⟨k - 1, by omega⟩ = 0 := by
          have hle := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨k - 1, by omega⟩ : Fin k))
          omega
        unfold magogSolLayer
        simp [h0]
      | succ s₂ =>
        unfold magogSolLayer
        by_cases hb : a ⟨0, by omega⟩ ≥ n + 1 ∨ a ⟨k - 1, by omega⟩ = 0 ∨
            (∃ (i : Fin k) (hi : i.val + 1 < k), a ⟨i.val + 1, hi⟩ ≥ a i + 1)
        · simp only [hb, ↓reduceIte]
        · simp only [hb, h1, h2, ↓reduceIte]
          push_neg at hb
          congr 1
          refine Finset.sum_congr rfl fun S hS => ?_
          congr 1
          have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)
          have hlt : ∑ i : Fin k, shiftSub a S i < ∑ i : Fin k, a i := by
            rcases hSne with ⟨j, hj⟩
            have haj : 1 ≤ a j := by
              have hdec : ∀ r s : Fin k, r ≤ s → a s ≤ a r := by
                intro r s hrs
                obtain ⟨d, hd⟩ : ∃ d, s.val = r.val + d := ⟨s.val - r.val, by omega⟩
                induction d generalizing s with
                | zero =>
                  have : s = r := Fin.ext (by omega)
                  rw [this]
                | succ d ihd =>
                  have hlt' : r.val + d < k := by omega
                  have hstep := hb.2.2 ⟨r.val + d, hlt'⟩ (show r.val + d + 1 < k by omega)
                  have hprev := ihd ⟨r.val + d, hlt'⟩ (by show r.val ≤ r.val + d; omega) rfl
                  have heq : (⟨r.val + d + 1, by omega⟩ : Fin k) = s := Fin.ext (show r.val + d + 1 = s.val by omega)
                  rw [heq] at hstep
                  omega
              have := hdec j ⟨k - 1, by omega⟩ (by show j.val ≤ k - 1; omega)
              omega
            apply Finset.sum_lt_sum
            · intro i _
              unfold shiftSub; split_ifs <;> omega
            · exact ⟨j, Finset.mem_univ j, by simp [shiftSub, hj]; omega⟩
          exact ih (∑ i, shiftSub a S i) (by omega) s₁ s₂ (shiftSub a S) (by omega) (by omega) rfl

def magogStep {k : ℕ} (prev : (Fin k → ℕ) → ℤ) (n : ℕ) (hk : 1 ≤ k) (a : Fin k → ℕ) : ℤ :=
  magogSolLayer prev n hk (∑ i : Fin k, a i) a

lemma magogStep_boundary {k : ℕ} (prev : (Fin k → ℕ) → ℤ) (n : ℕ) (hk : 1 ≤ k) (a : Fin k → ℕ)
    (hb : a ⟨0, by omega⟩ ≥ n + 1 ∨ a ⟨k - 1, by omega⟩ = 0 ∨
      (∃ (i : Fin k) (hi : i.val + 1 < k), a ⟨i.val + 1, hi⟩ ≥ a i + 1)) :
    magogStep prev n hk a = 0 := by
  unfold magogStep
  cases hs : ∑ i : Fin k, a i with
  | zero => rfl
  | succ s =>
    unfold magogSolLayer
    simp only [hb, ↓reduceIte]

lemma magogStep_pde {k : ℕ} (prev : (Fin k → ℕ) → ℤ) (n : ℕ) (hk : 1 ≤ k) (a : Fin k → ℕ)
    (ha0 : a ⟨0, by omega⟩ ≤ n)
    (hapos : ∀ i : Fin k, 1 ≤ a i)
    (hadec : ∀ i : Fin k, (hi : i.val + 1 < k) → a ⟨i.val + 1, hi⟩ ≤ a i) :
    (∑ S : Finset (Fin k), (-1 : ℤ) ^ S.card * magogStep prev n hk (shiftSub a S)) = prev a := by
  have hsum_pos : 1 ≤ ∑ i : Fin k, a i := by
    have hle := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k))
    have := hapos ⟨0, by omega⟩
    omega
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ∑ i : Fin k, a i ≠ 0)
  have hnb : ¬ (a ⟨0, by omega⟩ ≥ n + 1 ∨ a ⟨k - 1, by omega⟩ = 0 ∨
      (∃ (i : Fin k) (hi : i.val + 1 < k), a ⟨i.val + 1, hi⟩ ≥ a i + 1)) := by
    push_neg
    refine ⟨by omega, by have := hapos ⟨k - 1, by omega⟩; omega, fun i hi => by have := hadec i hi; omega⟩
  have h0 : magogStep prev n hk a =
      prev a - ∑ S ∈ (Finset.univ.erase (∅ : Finset (Fin k))),
        (-1 : ℤ) ^ S.card * magogStep prev n hk (shiftSub a S) := by
    unfold magogStep
    conv_lhs => rw [hs]; unfold magogSolLayer
    simp only [hnb, ↓reduceIte, hs, le_refl]
    congr 1
    refine Finset.sum_congr rfl fun S hS => ?_
    congr 1
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)
    have hlt : ∑ i : Fin k, shiftSub a S i < ∑ i : Fin k, a i := by
      rcases hSne with ⟨j, hj⟩
      apply Finset.sum_lt_sum
      · intro i _; unfold shiftSub; split_ifs <;> omega
      · exact ⟨j, Finset.mem_univ j, by simp [shiftSub, hj]; have := hapos j; omega⟩
    exact magogSolLayer_indep prev n hk s (∑ i, shiftSub a S i) (shiftSub a S) (by omega) le_rfl
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin k)))]
  have hempty : shiftSub a ∅ = a := by ext i; simp [shiftSub]
  simp only [Finset.card_empty, pow_zero, one_mul, hempty]
  linarith

def magogSolN {k : ℕ} (base : (Fin k → ℕ) → ℤ) (hk : 1 ≤ k) : ℕ → (Fin k → ℕ) → ℤ
  | 0 => base
  | d + 1 => magogStep (magogSolN base hk d) (k + d + 1) hk

def magogSolK : ∀ (k : ℕ), 1 ≤ k → ℕ → (Fin k → ℕ) → ℤ
  | 0, hk, _, _ => absurd hk (by omega)
  | 1, _, n, a =>
    if n < 1 then 0
    else magogSolN (fun a => if a 0 = 1 then 1 else 0) le_rfl (n - 1) a
  | k + 2, _, n, a =>
    if n < k + 2 then 0
    else magogSolN
      (fun b => magogSolK (k + 1) (by omega) (k + 2) (fun i => b ⟨i.val, by omega⟩) *
        (if b ⟨k + 1, by omega⟩ = 1 then 1 else 0))
      (by omega) (n - (k + 2)) a

theorem prove_claim_13 : claim_13 := by
  have hsat : MagogRecSystem magogSolK := by
    have hB1 : ∀ (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (a : Fin k → ℕ),
        InMagogBar k n a →
        (a ⟨0, by omega⟩ = n + 1 ∨ a ⟨k - 1, by omega⟩ = 0 ∨
          ∃ (i : Fin k) (hi : i.val + 1 < k), a ⟨i.val + 1, hi⟩ = a i + 1) →
        magogSolK k hk n a = 0 := by
      intro k
      induction k with
      | zero => intro hk; omega
      | succ k ih =>
        intro hk n a hbar hcond
        have hkn : k + 1 ≤ n := hbar.2.1
        cases k with
        | zero =>
          unfold magogSolK
          simp only [show ¬ n < 1 by omega, ↓reduceIte]
          by_cases hn1 : n = 1
          · subst hn1
            simp only [Nat.sub_self, magogSolN]
            rcases hcond with h | h | ⟨i, hi, _⟩
            · have h' : a 0 = 2 := h; simp [h']
            · have h' : a 0 = 0 := h; simp [h']
            · omega
          · obtain ⟨d, hd⟩ : ∃ d, n - 1 = d + 1 := ⟨n - 2, by omega⟩
            rw [hd]
            unfold magogSolN
            apply magogStep_boundary
            rcases hcond with h | h | ⟨i, hi, heq⟩
            · left; omega
            · right; left; exact h
            · right; right; exact ⟨i, hi, by omega⟩
        | succ k =>
          unfold magogSolK
          simp only [show ¬ n < k + 2 by omega, ↓reduceIte]
          by_cases hnk : n = k + 2
          · subst hnk
            simp only [Nat.sub_self, magogSolN]
            rcases hcond with h | h | ⟨i, hi, heq⟩
            · have ha' : InMagogBar (k + 1) (k + 2) (fun j : Fin (k + 1) => a ⟨j.val, by omega⟩) := by
                refine ⟨by omega, by omega, fun _ => hbar.2.2.1 (by omega),
                  fun j hj => hbar.2.2.2 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ (Nat.lt_succ_of_lt hj)⟩
              have hz := ih (by omega) (k + 2) (fun j : Fin (k + 1) => a ⟨j.val, by omega⟩) ha' (Or.inl h)
              simp [hz]
            · have h' : a ⟨k + 1, by omega⟩ = 0 := h
              simp [h']
            · by_cases hik : i.val + 1 = k + 1
              · by_cases ha1 : a ⟨k + 1, by omega⟩ = 1
                · have ha0 : a ⟨k, by omega⟩ = 0 := by
                    have h1 : a ⟨k + 1, by omega⟩ = a ⟨i.val + 1, hi⟩ := congr_arg a (Fin.ext hik.symm)
                    have h2 : a i = a ⟨k, by omega⟩ := congr_arg a (Fin.ext (show i.val = k by omega))
                    omega
                  have ha' : InMagogBar (k + 1) (k + 2) (fun j : Fin (k + 1) => a ⟨j.val, by omega⟩) :=
                    ⟨by omega, by omega, fun _ => hbar.2.2.1 (by omega),
                      fun j hj => hbar.2.2.2 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ (Nat.lt_succ_of_lt hj)⟩
                  have hz := ih (by omega) (k + 2) (fun j : Fin (k + 1) => a ⟨j.val, by omega⟩) ha'
                    (Or.inr (Or.inl ha0))
                  simp [hz]
                · simp [ha1]
              · have ha' : InMagogBar (k + 1) (k + 2) (fun j : Fin (k + 1) => a ⟨j.val, by omega⟩) :=
                  ⟨by omega, by omega, fun _ => hbar.2.2.1 (by omega),
                    fun j hj => hbar.2.2.2 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ (Nat.lt_succ_of_lt hj)⟩
                have hi1 : i.val < k + 1 := by omega
                have hi2 : i.val + 1 < k + 1 := by omega
                have hz := ih (by omega) (k + 2) (fun j : Fin (k + 1) => a ⟨j.val, by omega⟩) ha'
                  (Or.inr (Or.inr ⟨⟨i.val, hi1⟩, hi2, heq⟩))
                simp [hz]
          · obtain ⟨d, hd⟩ : ∃ d, n - (k + 2) = d + 1 := ⟨n - (k + 3), by omega⟩
            rw [hd]
            unfold magogSolN
            apply magogStep_boundary
            rcases hcond with h | h | ⟨i, hi, heq⟩
            · left; omega
            · right; left; exact h
            · right; right; exact ⟨i, hi, by omega⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk n a hkn ha0 hapos hadec
      cases k with
      | zero => omega
      | succ k =>
        cases k with
        | zero =>
          obtain ⟨d, hd⟩ : ∃ d, n - 1 = d + 1 := ⟨n - 2, by omega⟩
          have h1 : ∀ b : Fin 1 → ℕ, magogSolK 1 le_rfl n b =
              magogStep (magogSolN (fun c => if c 0 = 1 then 1 else 0) le_rfl d) (1 + d + 1) le_rfl b := by
            intro b; unfold magogSolK; simp [show ¬ n < 1 by omega, hd, magogSolN]
          have h2 : magogSolK 1 le_rfl (n - 1) a =
              magogSolN (fun c => if c 0 = 1 then 1 else 0) le_rfl d a := by
            unfold magogSolK
            have : n - 1 - 1 = d := by omega
            simp [show ¬ n - 1 < 1 by omega, this]
          simp_rw [h1]
          rw [h2]
          exact magogStep_pde _ (1 + d + 1) le_rfl a (by omega) hapos hadec
        | succ k =>
          obtain ⟨d, hd⟩ : ∃ d, n - (k + 2) = d + 1 := ⟨n - (k + 3), by omega⟩
          let base : (Fin (k + 2) → ℕ) → ℤ := fun b =>
            magogSolK (k + 1) (by omega) (k + 2) (fun i => b ⟨i.val, by omega⟩) *
              (if b ⟨k + 1, by omega⟩ = 1 then 1 else 0)
          have h1 : ∀ b : Fin (k + 2) → ℕ, magogSolK (k + 2) (by omega) n b =
              magogStep (magogSolN base (by omega) d) (k + 2 + d + 1) (by omega) b := by
            intro b; unfold magogSolK; simp [show ¬ n < k + 2 by omega, hd, magogSolN, base]
          have h2 : magogSolK (k + 2) (by omega) (n - 1) a =
              magogSolN base (by omega) d a := by
            unfold magogSolK
            have : n - 1 - (k + 2) = d := by omega
            simp [show ¬ n - 1 < k + 2 by omega, this, base]
          simp_rw [h1]
          rw [h2]
          exact magogStep_pde _ (k + 2 + d + 1) (by omega) a (by omega) hapos hadec
    · intro k hk n a hbar h; exact hB1 k hk n a hbar (Or.inr (Or.inr h))
    · intro k hk n a hbar h; exact hB1 k hk n a hbar (Or.inr (Or.inl h))
    · intro k hk n a hbar h; exact hB1 k hk n a hbar (Or.inl h)
    · intro k hk a hbar
      cases k with
      | zero => omega
      | succ k =>
        cases k with
        | zero => omega
        | succ k =>
          conv_lhs => unfold magogSolK
          simp [magogSolN]
    · intro a hbar
      unfold magogSolK
      simp [magogSolN]
  refine ⟨magogSolK, hsat, ?_⟩
  intro Y hY k
  induction k with
  | zero => intro hk; omega
  | succ k ihk =>
    intro hk n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      intro a hbar
      by_cases h1 : a ⟨0, by omega⟩ = n + 1
      · rw [hY.2.2.2.1 (k + 1) hk n a hbar h1, hsat.2.2.2.1 (k + 1) hk n a hbar h1]
      · by_cases h2 : a ⟨k, by omega⟩ = 0
        · rw [hY.2.2.1 (k + 1) hk n a hbar h2, hsat.2.2.1 (k + 1) hk n a hbar h2]
        · by_cases h3 : ∃ (i : Fin (k + 1)) (hi : i.val + 1 < k + 1), a ⟨i.val + 1, hi⟩ = a i + 1
          · rw [hY.2.1 (k + 1) hk n a hbar h3, hsat.2.1 (k + 1) hk n a hbar h3]
          · by_cases hnk : n = k + 1
            · subst hnk
              cases k with
              | zero =>
                rw [hY.2.2.2.2.2 a hbar, hsat.2.2.2.2.2 a hbar]
              | succ k =>
                rw [hY.2.2.2.2.1 (k + 2) (by omega) a hbar, hsat.2.2.2.2.1 (k + 2) (by omega) a hbar]
                have hbar' : InMagogBar (k + 1) (k + 2) (fun i : Fin (k + 1) => a ⟨i.val, by omega⟩) :=
                  ⟨by omega, by omega, fun _ => hbar.2.2.1 (by omega),
                    fun i hi => hbar.2.2.2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (Nat.lt_succ_of_lt hi)⟩
                exact congr_arg (· * (if a ⟨k + 1, by omega⟩ = 1 then 1 else 0))
                  (ihk (by omega) (k + 2) _ hbar')
            · have hkn : k + 1 < n := by have := hbar.2.1; omega
              clear h1 h2 h3
              induction hs : ∑ i : Fin (k + 1), a i using Nat.strong_induction_on generalizing a with
              | ind s ihs =>
                by_cases h1' : a ⟨0, by omega⟩ = n + 1
                · rw [hY.2.2.2.1 (k + 1) hk n a hbar h1', hsat.2.2.2.1 (k + 1) hk n a hbar h1']
                · by_cases h2' : a ⟨k, by omega⟩ = 0
                  · rw [hY.2.2.1 (k + 1) hk n a hbar h2', hsat.2.2.1 (k + 1) hk n a hbar h2']
                  · by_cases h3' : ∃ (i : Fin (k + 1)) (hi : i.val + 1 < k + 1), a ⟨i.val + 1, hi⟩ = a i + 1
                    · rw [hY.2.1 (k + 1) hk n a hbar h3', hsat.2.1 (k + 1) hk n a hbar h3']
                    · push_neg at h3'
                      have ha0 : a ⟨0, by omega⟩ ≤ n := by have := hbar.2.2.1 (by omega); omega
                      have hadec : ∀ i : Fin (k + 1), (hi : i.val + 1 < k + 1) → a ⟨i.val + 1, hi⟩ ≤ a i := by
                        intro i hi
                        have := hbar.2.2.2 i hi
                        have := h3' i hi
                        omega
                      have hapos : ∀ i : Fin (k + 1), 1 ≤ a i := by
                        intro i
                        have hle : a ⟨k, by omega⟩ ≤ a i := by
                          obtain ⟨d, hd⟩ : ∃ d, k = i.val + d := ⟨k - i.val, by omega⟩
                          induction d generalizing i with
                          | zero =>
                            have : i = ⟨k, by omega⟩ := Fin.ext (show i.val = k by omega)
                            rw [this]
                          | succ d ihd =>
                            have hstep := hadec i (by omega)
                            have hprev := ihd ⟨i.val + 1, by omega⟩ (show k = (i.val + 1) + d by omega)
                            omega
                        omega
                      have hpdeY := hY.1 (k + 1) hk n a hkn ha0 hapos hadec
                      have hpdeX := hsat.1 (k + 1) hk n a hkn ha0 hapos hadec
                      have hprev_bar : InMagogBar (k + 1) (n - 1) a :=
                        ⟨hk, by omega, fun _ => by omega, hbar.2.2.2⟩
                      have hprev_eq : Y (k + 1) hk (n - 1) a = magogSolK (k + 1) hk (n - 1) a :=
                        ihn (n - 1) (by omega) a hprev_bar
                      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin (k + 1))))] at hpdeY hpdeX
                      have hempty : shiftSub a ∅ = a := by ext i; simp [shiftSub]
                      simp only [Finset.card_empty, pow_zero, one_mul, hempty] at hpdeY hpdeX
                      have htail : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin (k + 1))),
                          (-1 : ℤ) ^ S.card * Y (k + 1) hk n (shiftSub a S) =
                          ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin (k + 1))),
                          (-1 : ℤ) ^ S.card * magogSolK (k + 1) hk n (shiftSub a S) := by
                        refine Finset.sum_congr rfl fun S hS => ?_
                        congr 1
                        have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)
                        have hlt : ∑ i : Fin (k + 1), shiftSub a S i < s := by
                          rw [← hs]
                          rcases hSne with ⟨j, hj⟩
                          apply Finset.sum_lt_sum
                          · intro i _; unfold shiftSub; split_ifs <;> omega
                          · exact ⟨j, Finset.mem_univ j, by simp [shiftSub, hj]; have := hapos j; omega⟩
                        have hSbar : InMagogBar (k + 1) n (shiftSub a S) := by
                          refine ⟨hk, by omega, fun _ => ?_, ?_⟩
                          · unfold shiftSub; split_ifs <;> omega
                          · intro i hi
                            have := hadec i hi
                            unfold shiftSub; split_ifs <;> omega
                        exact ihs (∑ i, shiftSub a S i) hlt (shiftSub a S) hSbar rfl
                      linarith

/- Proofs of claim_16 and claim_17 (telescoping in associative algebra) -/
lemma ordProd_empty {R : Type*} [Ring R] (f : ℕ → R) (a b : ℕ) (h : b < a) :
    ordProd f a b = 1 := by
  unfold ordProd
  have : b + 1 - a = 0 := by omega
  simp [this]

lemma ordProd_succ_right {R : Type*} [Ring R] (f : ℕ → R) (a b : ℕ) (h : a ≤ b + 1) :
    ordProd f a (b + 1) = ordProd f a b * f (b + 1) := by
  unfold ordProd
  have h1 : b + 1 + 1 - a = (b + 1 - a) + 1 := by omega
  rw [h1, List.range'_concat, List.map_append, List.prod_append]
  have h2 : a + (b + 1 - a) = b + 1 := by omega
  simp [h2]

lemma ordProd_succ_left {R : Type*} [Ring R] (f : ℕ → R) (a b : ℕ) (h : a ≤ b) :
    ordProd f a b = f a * ordProd f (a + 1) b := by
  unfold ordProd
  have h1 : b + 1 - a = (b + 1 - (a + 1)) + 1 := by omega
  rw [h1, List.range'_succ, List.map_cons, List.prod_cons]

theorem prove_claim_16 : claim_16 := by
  intro R _ l U
  induction l with
  | zero =>
    simp [ordProd_empty]
  | succ l ih =>
    have hIcc : Finset.Icc 1 (l + 1) = insert (l + 1) (Finset.Icc 1 l) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ← ih, ordProd_succ_right U 1 l (by omega)]
    simp only [Nat.add_sub_cancel]
    noncomm_ring

theorem prove_claim_17 : claim_17 := by
  intro R _ K L U
  by_cases hKL : K ≤ L + 1
  · obtain ⟨d, hd⟩ : ∃ d, L + 1 - K = d := ⟨L + 1 - K, rfl⟩
    induction d generalizing K with
    | zero =>
      have hK : K = L + 1 := by omega
      subst hK
      simp [ordProd_empty]
    | succ d ih =>
      have hlt : K ≤ L := by omega
      have hIcc : Finset.Icc K L = insert K (Finset.Icc (K + 1) L) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ← ih (K + 1) (by omega) (by omega),
        ordProd_succ_left U K L hlt]
      noncomm_ring
  · have hlt : L < K := by omega
    rw [ordProd_empty U K L hlt, Finset.Icc_eq_empty (not_le.mpr hlt), Finset.sum_empty, sub_self]

/- Proof of claim_15 (Subsubsubsubsublemma 1.2.1.2.1.1 - Jamie) -/
lemma jamie_ordProd_eq_prod {k : ℕ} (f : ℕ → MvPolynomial (Fin k) ℚ) (a b : ℕ) :
    ordProd f a b = ∏ i ∈ Finset.Icc a b, f i := by
  obtain ⟨d, hd⟩ : ∃ d, b + 1 - a = d := ⟨b + 1 - a, rfl⟩
  induction d generalizing b with
  | zero =>
    have hba : b < a := by omega
    rw [ordProd_empty _ _ _ hba, Finset.Icc_eq_empty (not_le.mpr hba), Finset.prod_empty]
  | succ d ih =>
    have hab : a ≤ b := by omega
    cases b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; simp [ordProd]
    | succ b =>
      rw [ordProd_succ_right f a b (by omega), ih b (by omega)]
      have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), mul_comm]

lemma jamie_notMem_vars_prod {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin k) ℚ) (v : Fin k)
    (h : ∀ a ∈ s, v ∉ (f a).vars) : v ∉ (∏ a ∈ s, f a).vars := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro hv
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hv) with h1 | h2
    · exact h a (Finset.mem_insert_self a s) h1
    · exact ih (fun b hb => h b (Finset.mem_insert_of_mem hb)) h2

lemma jamie_hbar_split {k l : ℕ} (r : Fin (l + 1) → ℕ)
    (hr0 : r 0 = 0) (hrl : r ⟨l, by omega⟩ = k) (hmono : StrictMono r)
    (xbar : ℕ → MvPolynomial (Fin k) ℚ)
    (hxbar : ∀ i : Fin k, xbar (i.val + 1) = 1 - MvPolynomial.X i) :
    (∏ i : Fin k, (1 - MvPolynomial.X i)) =
      (∏ j : Fin l, ∏ i ∈ Finset.Icc (r j.castSucc + 2) (r j.succ), xbar (i - 1)) *
      (∏ j : Fin l, xbar (r j.succ)) := by
  have hL : (∏ i : Fin k, (1 - MvPolynomial.X i)) = ∏ i ∈ Finset.Icc 1 k, xbar i := by
    refine Finset.prod_bij (fun i _ => i.val + 1)
      (fun i _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun i₁ _ i₂ _ h => Fin.ext (by omega))
      (fun m hm => by
        rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
        exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, show m - 1 + 1 = m by omega⟩)
      (fun i _ => (hxbar i).symm)
  rw [hL]
  have hshift : ∀ j : Fin l,
      (∏ i ∈ Finset.Icc (r j.castSucc + 2) (r j.succ), xbar (i - 1)) * xbar (r j.succ) =
      ∏ i ∈ Finset.Icc (r j.castSucc + 1) (r j.succ), xbar i := by
    intro j
    have hlt : r j.castSucc < r j.succ := hmono (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
    have h1 : (∏ i ∈ Finset.Icc (r j.castSucc + 2) (r j.succ), xbar (i - 1)) =
        ∏ m ∈ Finset.Icc (r j.castSucc + 1) (r j.succ - 1), xbar m := by
      refine Finset.prod_bij (fun i _ => i - 1)
        (fun i hi => by rcases Finset.mem_Icc.mp hi with ⟨ha, hb⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun i₁ hi₁ i₂ hi₂ h => by
          rcases Finset.mem_Icc.mp hi₁ with ⟨ha1, _⟩
          rcases Finset.mem_Icc.mp hi₂ with ⟨ha2, _⟩; omega)
        (fun m hm => by
          rcases Finset.mem_Icc.mp hm with ⟨ha, hb⟩
          exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ => rfl)
    rw [h1]
    have hIcc : Finset.Icc (r j.castSucc + 1) (r j.succ) =
        insert (r j.succ) (Finset.Icc (r j.castSucc + 1) (r j.succ - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp; omega), mul_comm]
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun j _ => hshift j)]
  have hpart : ∀ m : ℕ, (hm : m ≤ l) →
      ∏ j ∈ Finset.univ.filter (fun j : Fin l => j.val < m),
        ∏ i ∈ Finset.Icc (r j.castSucc + 1) (r j.succ), xbar i =
      ∏ i ∈ Finset.Icc 1 (r ⟨m, by omega⟩), xbar i := by
    intro m hm
    induction m with
    | zero =>
      have h0 : r ⟨0, by omega⟩ = 0 := hr0
      have h1 : Finset.univ.filter (fun j : Fin l => j.val < 0) = ∅ := by ext j; simp
      have h2 : Finset.Icc 1 0 = ∅ := by decide
      rw [h0, h1, h2]
      simp
    | succ m ihm =>
      have hlt : r ⟨m, by omega⟩ < r ⟨m + 1, by omega⟩ := hmono (by show m < m + 1; omega)
      have hfilt : Finset.univ.filter (fun j : Fin l => j.val < m + 1) =
          insert ⟨m, by omega⟩ (Finset.univ.filter (fun j : Fin l => j.val < m)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      rw [hfilt, Finset.prod_insert (by simp), ihm (by omega), mul_comm]
      have heq1 : (⟨m, by omega⟩ : Fin l).castSucc = ⟨m, by omega⟩ := rfl
      have heq2 : (⟨m, by omega⟩ : Fin l).succ = ⟨m + 1, by omega⟩ := rfl
      rw [heq1, heq2]
      have hdisj : Disjoint (Finset.Icc 1 (r ⟨m, by omega⟩))
          (Finset.Icc (r ⟨m, by omega⟩ + 1) (r ⟨m + 1, by omega⟩)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases Finset.mem_Icc.mp hx1 with ⟨_, h1⟩
        rcases Finset.mem_Icc.mp hx2 with ⟨h2, _⟩; omega
      have hun : Finset.Icc 1 (r ⟨m, by omega⟩) ∪ Finset.Icc (r ⟨m, by omega⟩ + 1) (r ⟨m + 1, by omega⟩) =
          Finset.Icc 1 (r ⟨m + 1, by omega⟩) := by
        ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      rw [← Finset.prod_union hdisj, hun]
  have hfull := hpart l le_rfl
  have htop : Finset.univ.filter (fun j : Fin l => j.val < l) = Finset.univ := by
    ext j; simp [j.isLt]
  rw [htop, hrl] at hfull
  exact hfull.symm

theorem prove_claim_15 : claim_15 := by
  intro k l hk hl r hr0 hrl hmono xbar xvar jamie activeP
  have hr_le : ∀ j : Fin (l + 1), r j ≤ k := by
    intro j
    have h1 := hmono.monotone (Fin.le_last j)
    have hrl' : r (Fin.last l) = k := hrl
    omega
  let U : ℕ → MvPolynomial (Fin k) ℚ := fun j =>
    if hj : 1 ≤ j ∧ j ≤ l then
      ∏ i ∈ Finset.Icc (r ⟨j - 1, by omega⟩ + 2) (r ⟨j, by omega⟩), xbar (i - 1) * xvar i
    else 1
  have hbar_split : (∏ i : Fin k, (1 - MvPolynomial.X i)) =
      (∏ j : Fin l, ∏ i ∈ Finset.Icc (r j.castSucc + 2) (r j.succ), xbar (i - 1)) *
      (∏ j : Fin l, xbar (r j.succ)) :=
    jamie_hbar_split r hr0 hrl hmono xbar (fun i => by simp [xbar, show 1 ≤ i.val + 1 ∧ i.val + 1 ≤ k by omega])
  have hmarvin : (∏ j : Fin l, xbar (r j.succ)) -
      (∏ i : Fin k, (1 - MvPolynomial.X i)) *
        (∏ j : Fin l, ∏ i ∈ Finset.Icc (r j.castSucc + 2) (r j.succ), xvar i) =
      (∏ j : Fin l, xbar (r j.succ)) * (1 - ∏ j ∈ Finset.Icc 1 l, U j) := by
    rw [hbar_split]
    have hprodU : (∏ j ∈ Finset.Icc 1 l, U j) =
        (∏ j : Fin l, ∏ i ∈ Finset.Icc (r j.castSucc + 2) (r j.succ), xbar (i - 1)) *
        (∏ j : Fin l, ∏ i ∈ Finset.Icc (r j.castSucc + 2) (r j.succ), xvar i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_bij (fun j hj => ⟨j - 1, by rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ h => by
          rcases Finset.mem_Icc.mp hj₁ with ⟨h1, _⟩
          rcases Finset.mem_Icc.mp hj₂ with ⟨h2, _⟩
          simp only [Fin.mk.injEq] at h; omega)
        (fun j _ => ⟨j.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (show j.val + 1 - 1 = j.val by omega)⟩)
        (fun j hj => by
          rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
          simp only [U, h1, h2, and_self, ↓reduceDIte, Finset.prod_mul_distrib]
          have heq1 : (⟨j - 1, by omega⟩ : Fin (l + 1)) = (⟨j - 1, by omega⟩ : Fin l).castSucc := rfl
          have heq2 : (⟨j, by omega⟩ : Fin (l + 1)) = (⟨j - 1, by omega⟩ : Fin l).succ := Fin.ext (by simp; omega)
          rw [heq1, heq2])
    rw [hprodU]; ring
  have hstep1 : 1 - ∏ j ∈ Finset.Icc 1 l, U j =
      ∑ j ∈ Finset.Icc 1 l, (∏ h ∈ Finset.Icc 1 (j - 1), U h) * (1 - U j) := by
    have h16 := prove_claim_16 (MvPolynomial (Fin k) ℚ) l U
    simp_rw [jamie_ordProd_eq_prod] at h16
    exact h16
  have hstep2 : ∀ (j : ℕ) (hj : j ∈ Finset.Icc 1 l),
      1 - U j = ∑ p ∈ Finset.Icc (r ⟨j - 1, by rcases Finset.mem_Icc.mp hj with ⟨_, h2⟩; omega⟩ + 2)
          (r ⟨j, by rcases Finset.mem_Icc.mp hj with ⟨_, h2⟩; omega⟩),
        (1 - xbar (p - 1) * xvar p) *
        ∏ i ∈ Finset.Icc (p + 1) (r ⟨j, by rcases Finset.mem_Icc.mp hj with ⟨_, h2⟩; omega⟩),
          xbar (i - 1) * xvar i := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
    have hlt : r ⟨j - 1, by omega⟩ < r ⟨j, by omega⟩ := hmono (by show j - 1 < j; omega)
    have h17 := prove_claim_17 (MvPolynomial (Fin k) ℚ)
      (r ⟨j - 1, by omega⟩ + 2) (r ⟨j, by omega⟩) (fun i => xbar (i - 1) * xvar i)
    simp_rw [jamie_ordProd_eq_prod] at h17
    simpa [U, h1, h2] using h17
  let blk (p : ℕ) : Fin l :=
    if h : ∃ j : Fin l, r j.castSucc + 2 ≤ p ∧ p ≤ r j.succ then Classical.choose h else ⟨0, hl⟩
  have hblk_spec : ∀ p ∈ activeP,
      r (blk p).castSucc + 2 ≤ p ∧ p ≤ r (blk p).succ := by
    intro p hp
    simp only [activeP, Finset.mem_filter, Finset.mem_Icc] at hp
    have hex : ∃ j : Fin l, r j.castSucc + 2 ≤ p ∧ p ≤ r j.succ := by
      have hex1 : ∃ j : Fin l, r j.castSucc < p ∧ p ≤ r j.succ := by
        have hstep : ∀ m : ℕ, (hm : m ≤ l) → p ≤ r ⟨m, by omega⟩ →
            ∃ j : Fin l, r j.castSucc < p ∧ p ≤ r j.succ := by
          intro m hm
          induction m with
          | zero =>
            intro h
            have h0 : r ⟨0, by omega⟩ = 0 := hr0
            rw [h0] at h; omega
          | succ m ihm =>
            intro hpm
            by_cases hprev : p ≤ r ⟨m, by omega⟩
            · exact ihm (by omega) hprev
            · exact ⟨⟨m, by omega⟩, lt_of_not_ge hprev, hpm⟩
        exact hstep l le_rfl (by rw [hrl]; exact hp.1.2)
      rcases hex1 with ⟨j, hj1, hj2⟩
      have hne := hp.2 j
      exact ⟨j, by omega, hj2⟩
    simpa [blk, hex] using Classical.choose_spec hex
  have hblk_uniq : ∀ (p : ℕ) (j₁ j₂ : Fin l),
      r j₁.castSucc + 2 ≤ p ∧ p ≤ r j₁.succ →
      r j₂.castSucc + 2 ≤ p ∧ p ≤ r j₂.succ → j₁ = j₂ := by
    intro p j₁ j₂ h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : r j₁.succ ≤ r j₂.castSucc := hmono.monotone (by show j₁.val + 1 ≤ j₂.val; omega)
      omega
    · have : r j₂.succ ≤ r j₁.castSucc := hmono.monotone (by show j₂.val + 1 ≤ j₁.val; omega)
      omega
  let pol : ℕ → MvPolynomial (Fin k) ℚ := fun p =>
    let j := blk p
    let rj := r j.succ
    if p = rj then
      (∏ m ∈ Finset.univ.erase j, xbar (r m.succ)) *
      (∏ h ∈ Finset.Icc 1 j.val, U h)
    else
      (∏ m : Fin l, xbar (r m.succ)) *
      (∏ h ∈ Finset.Icc 1 j.val, U h) *
      xvar (p + 1) *
      (∏ i ∈ Finset.Icc (p + 2) rj, xbar (i - 1) * xvar i)
  refine ⟨pol, ?_, ?_⟩
  · intro p hp
    have hbp := hblk_spec p hp
    simp only [activeP, Finset.mem_filter, Finset.mem_Icc] at hp
    have hnotvar_xbar : ∀ m : ℕ, ∀ v : Fin k, m ≠ v.val + 1 → v ∉ (xbar m).vars := by
      intro m v hmv hv
      unfold xbar at hv
      split_ifs at hv with hm
      · have := mv_vars_sub_subset (1 : MvPolynomial (Fin k) ℚ) (MvPolynomial.X ⟨m - 1, by omega⟩) hv
        simp only [MvPolynomial.vars_one, Finset.empty_union, MvPolynomial.vars_X, Finset.mem_singleton] at this
        have : v.val = m - 1 := congr_arg Fin.val this
        omega
      · simp at hv
    have hnotvar_xvar : ∀ m : ℕ, ∀ v : Fin k, m ≠ v.val + 1 → v ∉ (xvar m).vars := by
      intro m v hmv hv
      unfold xvar at hv
      split_ifs at hv with hm
      · simp only [MvPolynomial.vars_X, Finset.mem_singleton] at hv
        have : v.val = m - 1 := congr_arg Fin.val hv
        omega
      · simp at hv
    have hnotvar_U : ∀ (h : ℕ) (hh : h ∈ Finset.Icc 1 (blk p).val) (v : Fin k),
        v.val + 1 = p - 1 ∨ v.val + 1 = p → v ∉ (U h).vars := by
      intro h hh v hv
      rcases Finset.mem_Icc.mp hh with ⟨h1, h2⟩
      have hl1 : h ≤ l := le_trans h2 (le_of_lt (blk p).isLt)
      simp only [U, h1, hl1, and_self, ↓reduceDIte]
      apply jamie_notMem_vars_prod
      intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨_, hi2⟩
      have hrh : r ⟨h, by omega⟩ ≤ r (blk p).castSucc := hmono.monotone (by show h ≤ (blk p).val; omega)
      intro hvi
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hvi) with h1' | h2'
      · exact hnotvar_xbar (i - 1) v (by omega) h1'
      · exact hnotvar_xvar i v (by omega) h2'
    have hboth : ∀ v : Fin k, (v.val + 1 = p - 1 ∨ v.val + 1 = p) → v ∉ (pol p).vars := by
      intro v hv
      simp only [pol]
      split_ifs with heq
      · intro hv'
        rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hv') with h1 | h2
        · apply jamie_notMem_vars_prod _ _ v ?_ h1
          intro m hm
          have hne : m ≠ blk p := Finset.ne_of_mem_erase hm
          apply hnotvar_xbar
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : r m.succ ≤ r (blk p).castSucc := hmono.monotone (by show m.val + 1 ≤ (blk p).val; omega)
            omega
          · have : r (blk p).succ < r m.succ := hmono (Fin.succ_lt_succ_iff.mpr hgt)
            omega
        · exact jamie_notMem_vars_prod _ _ v (fun h hh => hnotvar_U h hh v hv) h2
      · have hlt_p : p < r (blk p).succ := lt_of_le_of_ne hbp.2 heq
        intro hv'
        rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hv') with h123 | h4
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h123) with h12 | h3
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h12) with h1 | h2
            · apply jamie_notMem_vars_prod _ _ v ?_ h1
              intro m _
              apply hnotvar_xbar
              by_cases hm : m = blk p
              · subst hm; omega
              · rcases lt_or_gt_of_ne hm with hlt | hgt
                · have : r m.succ ≤ r (blk p).castSucc := hmono.monotone (by show m.val + 1 ≤ (blk p).val; omega)
                  omega
                · have : r (blk p).succ < r m.succ := hmono (Fin.succ_lt_succ_iff.mpr hgt)
                  omega
            · exact jamie_notMem_vars_prod _ _ v (fun h hh => hnotvar_U h hh v hv) h2
          · exact hnotvar_xvar (p + 1) v (by omega) h3
        · apply jamie_notMem_vars_prod _ _ v ?_ h4
          intro i hi
          rcases Finset.mem_Icc.mp hi with ⟨hi1, _⟩
          intro hvi
          rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hvi) with h1' | h2'
          · exact hnotvar_xbar (i - 1) v (by omega) h1'
          · exact hnotvar_xvar i v (by omega) h2'
    exact ⟨fun h1 => hboth ⟨p - 2, h1⟩ (Or.inl (by simp; omega)),
           fun h2 => hboth ⟨p - 1, h2⟩ (Or.inr (by simp; omega))⟩
  · dsimp only [jamie]
    rw [hmarvin, hstep1, Finset.mul_sum]
    have hrew : ∑ j ∈ Finset.Icc 1 l,
        (∏ m : Fin l, xbar (r m.succ)) * ((∏ h ∈ Finset.Icc 1 (j - 1), U h) * (1 - U j)) =
        ∑ j : Fin l, ∑ p ∈ Finset.Icc (r j.castSucc + 2) (r j.succ),
          (∏ m : Fin l, xbar (r m.succ)) * (∏ h ∈ Finset.Icc 1 j.val, U h) *
            (1 - xbar (p - 1) * xvar p) *
            ∏ i ∈ Finset.Icc (p + 1) (r j.succ), xbar (i - 1) * xvar i := by
      refine Finset.sum_bij (fun j hj => ⟨j - 1, by rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ h => by
          rcases Finset.mem_Icc.mp hj₁ with ⟨h1, _⟩
          rcases Finset.mem_Icc.mp hj₂ with ⟨h2, _⟩
          simp only [Fin.mk.injEq] at h; omega)
        (fun j _ => ⟨j.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (show j.val + 1 - 1 = j.val by omega)⟩)
        (fun j hj => by
          rw [hstep2 j hj, Finset.mul_sum, Finset.mul_sum]
          rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
          have heq1 : (⟨j - 1, by omega⟩ : Fin (l + 1)) = (⟨j - 1, by omega⟩ : Fin l).castSucc := rfl
          have heq2 : (⟨j, by omega⟩ : Fin (l + 1)) = (⟨j - 1, by omega⟩ : Fin l).succ := Fin.ext (by simp; omega)
          rw [heq1, heq2]
          refine Finset.sum_congr rfl fun p _ => by ring)
    rw [hrew, Finset.sum_sigma']
    refine Finset.sum_bij (fun s _ => s.2) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Icc, true_and] at hs
      simp only [activeP, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, le_trans hs.2 (hr_le s.1.succ)⟩, fun j heq => ?_⟩
      by_cases hj : j ≤ s.1
      · have : r j.castSucc ≤ r s.1.castSucc := hmono.monotone (by show j.val ≤ s.1.val; omega)
        omega
      · have : r s.1.succ ≤ r j.castSucc := hmono.monotone (by show s.1.val + 1 ≤ j.val; omega)
        omega
    · intro s₁ hs₁ s₂ hs₂ h
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Icc, true_and] at hs₁ hs₂
      have h1 : s₁.1 = s₂.1 := hblk_uniq s₁.2 s₁.1 s₂.1 hs₁ (h ▸ hs₂)
      cases s₁; cases s₂; simp only at h h1; subst h; subst h1; rfl
    · intro p hp
      have hbp := hblk_spec p hp
      exact ⟨⟨blk p, p⟩, by simp [hbp], rfl⟩
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Icc, true_and] at hs
      have hp_mem : s.2 ∈ activeP := by
        simp only [activeP, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, le_trans hs.2 (hr_le s.1.succ)⟩, fun j heq => ?_⟩
        by_cases hj : j ≤ s.1
        · have : r j.castSucc ≤ r s.1.castSucc := hmono.monotone (by show j.val ≤ s.1.val; omega)
          omega
        · have : r s.1.succ ≤ r j.castSucc := hmono.monotone (by show s.1.val + 1 ≤ j.val; omega)
          omega
      have hjb : blk s.2 = s.1 := hblk_uniq s.2 (blk s.2) s.1 (hblk_spec s.2 hp_mem) hs
      by_cases heq : s.2 = r s.1.succ
      · simp only [pol, hjb]
        simp only [heq, ↓reduceIte]
        have hempty : Finset.Icc (r s.1.succ + 1) (r s.1.succ) = ∅ :=
          Finset.Icc_eq_empty (not_le.mpr (by omega))
        rw [hempty, Finset.prod_empty, mul_one,
          ← Finset.mul_prod_erase Finset.univ (fun m : Fin l => xbar (r m.succ)) (Finset.mem_univ s.1)]
        ring
      · simp only [pol, hjb, heq, ↓reduceIte]
        have hlt : s.2 < r s.1.succ := lt_of_le_of_ne hs.2 heq
        have hIcc : Finset.Icc (s.2 + 1) (r s.1.succ) =
            insert (s.2 + 1) (Finset.Icc (s.2 + 2) (r s.1.succ)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp), Nat.add_sub_cancel]
        ring

/- Proof of claim_18 (Subsubsublemma 1.2.1.3) -/
noncomputable def gogSolLayer {k : ℕ} (prev : (Fin k → ℕ) → ℤ) (n : ℕ) (hk : 1 ≤ k) :
    ∀ s : ℕ, (Fin k → ℕ) → ℤ
  | 0, _ => 0
  | s + 1, a =>
    if ¬ InGogBar k n a ∨ a ⟨0, by omega⟩ = n + 1 ∨ (∃ i : Fin k, a i = k - 1 - i.val) then 0
    else if ∑ i : Fin k, a i ≤ s + 1 then
      prev (gogRhsVec a) - ∑ S ∈ ((gogStrictDrops a).powerset.erase ∅),
        (-1 : ℤ) ^ S.card * gogSolLayer prev n hk s (shiftSub a S)
    else 0

lemma gogSolLayer_indep {k : ℕ} (prev : (Fin k → ℕ) → ℤ) (n : ℕ) (hk : 1 ≤ k)
    (s₁ s₂ : ℕ) (a : Fin k → ℕ) (h1 : ∑ i : Fin k, a i ≤ s₁) (h2 : ∑ i : Fin k, a i ≤ s₂) :
    gogSolLayer prev n hk s₁ a = gogSolLayer prev n hk s₂ a := by
  induction hs : ∑ i : Fin k, a i using Nat.strong_induction_on generalizing a s₁ s₂ with
  | ind m ih =>
    have hzero_case : ∀ s : ℕ, ∑ i : Fin k, a i = 0 → gogSolLayer prev n hk s a = 0 := by
      intro s h0
      cases s with
      | zero => rfl
      | succ s =>
        unfold gogSolLayer
        have hak : a ⟨k - 1, by omega⟩ = k - 1 - (k - 1) := by
          have hle := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨k - 1, by omega⟩ : Fin k))
          omega
        simp [show ∃ i : Fin k, a i = k - 1 - i.val from ⟨⟨k - 1, by omega⟩, hak⟩]
    cases s₁ with
    | zero =>
      have hm0 : ∑ i : Fin k, a i = 0 := by omega
      rw [hzero_case 0 hm0, hzero_case s₂ hm0]
    | succ s₁ =>
      cases s₂ with
      | zero =>
        have hm0 : ∑ i : Fin k, a i = 0 := by omega
        rw [hzero_case (s₁ + 1) hm0, hzero_case 0 hm0]
      | succ s₂ =>
        unfold gogSolLayer
        by_cases hb : ¬ InGogBar k n a ∨ a ⟨0, by omega⟩ = n + 1 ∨ (∃ i : Fin k, a i = k - 1 - i.val)
        · simp only [hb, ↓reduceIte]
        · simp only [hb, h1, h2, ↓reduceIte]
          push_neg at hb
          congr 1
          refine Finset.sum_congr rfl fun S hS => ?_
          congr 1
          have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)
          have hSub : S ⊆ gogStrictDrops a := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
          have hlt : ∑ i : Fin k, shiftSub a S i < ∑ i : Fin k, a i := by
            rcases hSne with ⟨j, hj⟩
            have hjd := hSub hj
            simp only [gogStrictDrops, Finset.mem_filter, Finset.mem_univ, true_and] at hjd
            have haj : 1 ≤ a j := by split_ifs at hjd <;> omega
            apply Finset.sum_lt_sum
            · intro i _; unfold shiftSub; split_ifs <;> omega
            · exact ⟨j, Finset.mem_univ j, by simp [shiftSub, hj]; omega⟩
          exact ih (∑ i, shiftSub a S i) (by omega) s₁ s₂ (shiftSub a S) (by omega) (by omega) rfl

noncomputable def gogStep {k : ℕ} (prev : (Fin k → ℕ) → ℤ) (n : ℕ) (hk : 1 ≤ k) (a : Fin k → ℕ) : ℤ :=
  gogSolLayer prev n hk (∑ i : Fin k, a i) a

lemma gogStep_boundary {k : ℕ} (prev : (Fin k → ℕ) → ℤ) (n : ℕ) (hk : 1 ≤ k) (a : Fin k → ℕ)
    (hb : ¬ InGogBar k n a ∨ a ⟨0, by omega⟩ = n + 1 ∨ (∃ i : Fin k, a i = k - 1 - i.val)) :
    gogStep prev n hk a = 0 := by
  unfold gogStep
  cases hs : ∑ i : Fin k, a i with
  | zero => rfl
  | succ s =>
    unfold gogSolLayer
    simp only [hb, ↓reduceIte]

lemma gogStep_pde {k : ℕ} (prev : (Fin k → ℕ) → ℤ) (n : ℕ) (hk : 1 ≤ k) (a : Fin k → ℕ)
    (hkn : k < n) (hgog : InGog k n a) :
    (∑ S ∈ (gogStrictDrops a).powerset, (-1 : ℤ) ^ S.card * gogStep prev n hk (shiftSub a S)) =
      prev (gogRhsVec a) := by
  have hbar : InGogBar k n a :=
    ⟨hk, by omega, fun h0 => by have := hgog.2.2.1 h0; omega, hgog.2.2.2.1,
      fun i => by have := hgog.2.2.2.2 i; omega,
      fun _ h => by have := hgog.2.2.1 (by omega); omega,
      fun _ h _ => by omega⟩
  have hnb : ¬ (¬ InGogBar k n a ∨ a ⟨0, by omega⟩ = n + 1 ∨ (∃ i : Fin k, a i = k - 1 - i.val)) := by
    push_neg
    refine ⟨hbar, by have := hgog.2.2.1 (by omega); omega, fun i => by have := hgog.2.2.2.2 i; omega⟩
  have hsum_pos : 1 ≤ ∑ i : Fin k, a i := by
    have hle := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k))
    have := hgog.2.2.2.2 ⟨0, by omega⟩
    omega
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ∑ i : Fin k, a i ≠ 0)
  have h0 : gogStep prev n hk a =
      prev (gogRhsVec a) - ∑ S ∈ ((gogStrictDrops a).powerset.erase ∅),
        (-1 : ℤ) ^ S.card * gogStep prev n hk (shiftSub a S) := by
    unfold gogStep
    conv_lhs => rw [hs]; unfold gogSolLayer
    simp only [hnb, ↓reduceIte, hs, le_refl]
    congr 1
    refine Finset.sum_congr rfl fun S hS => ?_
    congr 1
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)
    have hSub : S ⊆ gogStrictDrops a := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
    have hlt : ∑ i : Fin k, shiftSub a S i < ∑ i : Fin k, a i := by
      rcases hSne with ⟨j, hj⟩
      have hjd := hSub hj
      simp only [gogStrictDrops, Finset.mem_filter, Finset.mem_univ, true_and] at hjd
      have haj : 1 ≤ a j := by split_ifs at hjd <;> omega
      apply Finset.sum_lt_sum
      · intro i _; unfold shiftSub; split_ifs <;> omega
      · exact ⟨j, Finset.mem_univ j, by simp [shiftSub, hj]; omega⟩
    exact gogSolLayer_indep prev n hk s (∑ i, shiftSub a S i) (shiftSub a S) (by omega) le_rfl
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
  have hempty : shiftSub a ∅ = a := by ext i; simp [shiftSub]
  simp only [Finset.card_empty, pow_zero, one_mul, hempty]
  linarith

noncomputable def gogSolN {k : ℕ} (base : (Fin k → ℕ) → ℤ) (hk : 1 ≤ k) : ℕ → (Fin k → ℕ) → ℤ
  | 0 => base
  | d + 1 => gogStep (gogSolN base hk d) (k + d + 1) hk

noncomputable def gogSolK : ∀ (k : ℕ), 1 ≤ k → ℕ → (Fin k → ℕ) → ℤ
  | 0, hk, _, _ => absurd hk (by omega)
  | 1, _, n, a =>
    if n < 1 then 0
    else gogSolN (fun a => if a 0 = 1 then 1 else 0) le_rfl (n - 1) a
  | k + 2, _, n, a =>
    if n < k + 2 then 0
    else gogSolN
      (fun b => if b ⟨0, by omega⟩ = k + 2 then
          gogSolK (k + 1) (by omega) (k + 2) (fun i => b ⟨i.val + 1, by omega⟩)
        else 0)
      (by omega) (n - (k + 2)) a

theorem prove_claim_18 : claim_18 := by
  have hsat : GogRecSystem gogSolK := by
    have hB : ∀ (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (a : Fin k → ℕ),
        InGogBar k n a →
        (a ⟨0, by omega⟩ = n + 1 ∨ ∃ i : Fin k, a i = k - 1 - i.val) →
        gogSolK k hk n a = 0 := by
      intro k
      induction k with
      | zero => intro hk; omega
      | succ k ih =>
        intro hk n a hbar hcond
        have hkn : k + 1 ≤ n := hbar.2.1
        cases k with
        | zero =>
          unfold gogSolK
          simp only [show ¬ n < 1 by omega, ↓reduceIte]
          by_cases hn1 : n = 1
          · subst hn1
            simp only [Nat.sub_self, gogSolN]
            rcases hcond with h | ⟨i, hi⟩
            · have h' : a 0 = 2 := h; simp [h']
            · have : i = 0 := Fin.ext (show i.val = 0 by omega)
              subst this; simp [hi]
          · obtain ⟨d, hd⟩ : ∃ d, n - 1 = d + 1 := ⟨n - 2, by omega⟩
            rw [hd]; unfold gogSolN
            apply gogStep_boundary
            rcases hcond with h | h
            · right; left; omega
            · right; right; exact h
        | succ k =>
          unfold gogSolK
          simp only [show ¬ n < k + 2 by omega, ↓reduceIte]
          by_cases hnk : n = k + 2
          · subst hnk
            simp only [Nat.sub_self, gogSolN]
            split_ifs with ha0
            · rcases hcond with h | ⟨i, hi⟩
              · omega
              · cases i using Fin.cases with
                | zero =>
                  have h0 : a 0 = k + 2 := ha0
                  simp at hi; omega
                | succ i' =>
                  have ha' : InGogBar (k + 1) (k + 2) (fun j : Fin (k + 1) => a ⟨j.val + 1, by omega⟩) := by
                    refine ⟨by omega, by omega, fun _ => ?_, ?_, ?_, ?_, ?_⟩
                    · have := hbar.2.2.2.2.2.2 (by omega) rfl ha0
                      dsimp only; simp only [Nat.zero_add]; omega
                    · intro j hj
                      exact hbar.2.2.2.1 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Nat.succ_lt_succ hj)
                    · intro j
                      have := hbar.2.2.2.2.1 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
                      dsimp only at this ⊢; omega
                    · intro _ h
                      have := hbar.2.2.2.2.2.2 (by omega) rfl ha0
                      dsimp only at h ⊢; simp only [Nat.zero_add] at h; omega
                    · intro _ h _; omega
                  exact ih (by omega) (k + 2) _ ha' (Or.inr ⟨i', by
                    have heq : a i'.succ = a ⟨i'.val + 1, by omega⟩ := congr_arg a (Fin.ext rfl)
                    simp only [Fin.val_succ] at hi; omega⟩)
            · rfl
          · obtain ⟨d, hd⟩ : ∃ d, n - (k + 2) = d + 1 := ⟨n - (k + 3), by omega⟩
            rw [hd]; unfold gogSolN
            apply gogStep_boundary
            rcases hcond with h | h
            · right; left; omega
            · right; right; exact h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k hk n a hkn hgog
      cases k with
      | zero => omega
      | succ k =>
        cases k with
        | zero =>
          obtain ⟨d, hd⟩ : ∃ d, n - 1 = d + 1 := ⟨n - 2, by omega⟩
          have h1 : ∀ b : Fin 1 → ℕ, gogSolK 1 le_rfl n b =
              gogStep (gogSolN (fun c => if c 0 = 1 then 1 else 0) le_rfl d) (1 + d + 1) le_rfl b := by
            intro b; unfold gogSolK; simp [show ¬ n < 1 by omega, hd, gogSolN]
          have h2 : gogSolK 1 le_rfl (n - 1) (gogRhsVec a) =
              gogSolN (fun c => if c 0 = 1 then 1 else 0) le_rfl d (gogRhsVec a) := by
            unfold gogSolK
            have : n - 1 - 1 = d := by omega
            simp [show ¬ n - 1 < 1 by omega, this]
          simp_rw [h1]; rw [h2]
          exact gogStep_pde _ (1 + d + 1) le_rfl a (by omega) (by
            refine ⟨le_rfl, by omega, fun h0 => by have := hgog.2.2.1 h0; omega, hgog.2.2.2.1, hgog.2.2.2.2⟩)
        | succ k =>
          obtain ⟨d, hd⟩ : ∃ d, n - (k + 2) = d + 1 := ⟨n - (k + 3), by omega⟩
          let base : (Fin (k + 2) → ℕ) → ℤ := fun b =>
            if b ⟨0, by omega⟩ = k + 2 then
              gogSolK (k + 1) (by omega) (k + 2) (fun i => b ⟨i.val + 1, by omega⟩)
            else 0
          have h1 : ∀ b : Fin (k + 2) → ℕ, gogSolK (k + 2) (by omega) n b =
              gogStep (gogSolN base (by omega) d) (k + 2 + d + 1) (by omega) b := by
            intro b; unfold gogSolK; simp [show ¬ n < k + 2 by omega, hd, gogSolN, base]
          have h2 : gogSolK (k + 2) (by omega) (n - 1) (gogRhsVec a) =
              gogSolN base (by omega) d (gogRhsVec a) := by
            unfold gogSolK
            have : n - 1 - (k + 2) = d := by omega
            simp [show ¬ n - 1 < k + 2 by omega, this, base]
          simp_rw [h1]; rw [h2]
          exact gogStep_pde _ (k + 2 + d + 1) (by omega) a (by omega) (by
            refine ⟨by omega, by omega, fun h0 => by have := hgog.2.2.1 h0; omega, hgog.2.2.2.1, hgog.2.2.2.2⟩)
    · intro k hk n a hbar h; exact hB k hk n a hbar (Or.inr h)
    · intro k hk n a hbar h; exact hB k hk n a hbar (Or.inl h)
    · intro k hk a hbar ha0
      cases k with
      | zero => omega
      | succ k =>
        cases k with
        | zero => omega
        | succ k =>
          conv_lhs => unfold gogSolK; simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, gogSolN, ha0]
          rfl
    · intro a ha0
      unfold gogSolK
      simp [gogSolN, ha0]
  refine ⟨gogSolK, hsat, ?_⟩
  intro Z hZ k
  induction k with
  | zero => intro hk; omega
  | succ k ihk =>
    intro hk n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      intro a hbar
      by_cases h1 : a ⟨0, by omega⟩ = n + 1
      · rw [hZ.2.2.1 (k + 1) hk n a hbar h1, hsat.2.2.1 (k + 1) hk n a hbar h1]
      · by_cases h2 : ∃ i : Fin (k + 1), a i = k - i.val
        · rw [hZ.2.1 (k + 1) hk n a hbar h2, hsat.2.1 (k + 1) hk n a hbar h2]
        · by_cases hnk : n = k + 1
          · subst hnk
            have ha0 : a ⟨0, by omega⟩ = k + 1 := by
              have hle := hbar.2.2.1 (by omega)
              have hge := hbar.2.2.2.2.1 ⟨0, by omega⟩
              dsimp only at hge
              have hne : a ⟨0, by omega⟩ ≠ k := fun h => h2 ⟨⟨0, by omega⟩, by simpa using h⟩
              omega
            cases k with
            | zero =>
              rw [hZ.2.2.2.2 a ha0, hsat.2.2.2.2 a ha0]
            | succ k =>
              rw [hZ.2.2.2.1 (k + 2) (by omega) a hbar ha0, hsat.2.2.2.1 (k + 2) (by omega) a hbar ha0]
              have hbar' : InGogBar (k + 1) (k + 2) (fun i : Fin (k + 1) => a ⟨i.val + 1, by omega⟩) := by
                refine ⟨by omega, by omega, fun _ => ?_, ?_, ?_, ?_, ?_⟩
                · have := hbar.2.2.2.2.2.2 (by omega) rfl ha0
                  dsimp only; simp only [Nat.zero_add]; omega
                · intro i hi
                  exact hbar.2.2.2.1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (Nat.succ_lt_succ hi)
                · intro i
                  have := hbar.2.2.2.2.1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
                  dsimp only at this ⊢; omega
                · intro _ h
                  have := hbar.2.2.2.2.2.2 (by omega) rfl ha0
                  dsimp only at h ⊢; simp only [Nat.zero_add] at h; omega
                · intro _ h _; omega
              exact ihk (by omega) (k + 2) _ hbar'
          · have hkn : k + 1 < n := by have := hbar.2.1; omega
            clear h1 h2
            induction hs : ∑ i : Fin (k + 1), a i using Nat.strong_induction_on generalizing a with
            | ind s ihs =>
              by_cases h1' : a ⟨0, by omega⟩ = n + 1
              · rw [hZ.2.2.1 (k + 1) hk n a hbar h1', hsat.2.2.1 (k + 1) hk n a hbar h1']
              · by_cases h2' : ∃ i : Fin (k + 1), a i = k - i.val
                · rw [hZ.2.1 (k + 1) hk n a hbar h2', hsat.2.1 (k + 1) hk n a hbar h2']
                · push_neg at h2'
                  have hgog : InGog (k + 1) n a :=
                    ⟨hk, by omega, fun _ => by have := hbar.2.2.1 (by omega); omega, hbar.2.2.2.1,
                      fun i => by have := hbar.2.2.2.2.1 i; have := h2' i; omega⟩
                  have hpdeZ := hZ.1 (k + 1) hk n a hkn hgog
                  have hpdeX := hsat.1 (k + 1) hk n a hkn hgog
                  have hrhs_bar : InGogBar (k + 1) (n - 1) (gogRhsVec a) := by
                    refine ⟨hk, by omega, fun _ => ?_, ?_, ?_, ?_, ?_⟩
                    · simp only [gogRhsVec, ↓reduceDIte]; have := hgog.2.2.1 (by omega); omega
                    · intro i hi
                      simp only [gogRhsVec, show i.val + 1 ≠ 0 by omega, ↓reduceDIte]
                      split_ifs with hi0
                      · exact le_trans (min_le_left _ _) (by
                          have : (⟨i.val + 1 - 1, by omega⟩ : Fin (k + 1)) = i :=
                            Fin.ext (show i.val + 1 - 1 = i.val by omega)
                          rw [this]; omega)
                      · have h1'' : a ⟨i.val, by omega⟩ - 1 ≤ a ⟨i.val - 1, by omega⟩ - 1 := by
                          have hi1 : i.val - 1 < k + 1 := by omega
                          have := hgog.2.2.2.1 ⟨i.val - 1, hi1⟩ (show i.val - 1 + 1 < k + 1 by omega)
                          have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin (k + 1)) = i :=
                            Fin.ext (show i.val - 1 + 1 = i.val by omega)
                          have hi_eq : (⟨i.val, by omega⟩ : Fin (k + 1)) = i := Fin.ext rfl
                          rw [heq] at this; rw [hi_eq]; omega
                        have h2'' : a ⟨i.val + 1, hi⟩ ≤ a i := hgog.2.2.2.1 i hi
                        exact min_le_min h1'' h2''
                    · intro i
                      simp only [gogRhsVec]
                      split_ifs with hi0
                      · have := hgog.2.2.2.2 i; omega
                      · refine le_min ?_ ?_
                        · have := hgog.2.2.2.2 ⟨i.val - 1, by omega⟩; dsimp only at this; omega
                        · have := hgog.2.2.2.2 i; omega
                    · intro h2k h0
                      simp only [gogRhsVec, ↓reduceDIte] at h0
                      simp only [gogRhsVec, show (1 : ℕ) ≠ 0 by omega, ↓reduceDIte]
                      have h10 : (⟨1 - 1, by omega⟩ : Fin (k + 1)) = ⟨0, by omega⟩ := rfl
                      rw [h10]
                      exact le_trans (min_le_left _ _) (by omega)
                    · intro h2k hnk' h0
                      simp only [gogRhsVec, ↓reduceDIte] at h0
                      simp only [gogRhsVec, show (1 : ℕ) ≠ 0 by omega, ↓reduceDIte]
                      have h10 : (⟨1 - 1, by omega⟩ : Fin (k + 1)) = ⟨0, by omega⟩ := rfl
                      rw [h10]
                      exact lt_of_le_of_lt (min_le_left _ _) (by omega)
                  have hprev_eq := ihn (n - 1) (by omega) (gogRhsVec a) hrhs_bar
                  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)] at hpdeZ hpdeX
                  have hempty : shiftSub a ∅ = a := by ext i; simp [shiftSub]
                  simp only [Finset.card_empty, pow_zero, one_mul, hempty] at hpdeZ hpdeX
                  have htail : ∑ S ∈ (gogStrictDrops a).powerset.erase ∅,
                      (-1 : ℤ) ^ S.card * Z (k + 1) hk n (shiftSub a S) =
                      ∑ S ∈ (gogStrictDrops a).powerset.erase ∅,
                      (-1 : ℤ) ^ S.card * gogSolK (k + 1) hk n (shiftSub a S) := by
                    refine Finset.sum_congr rfl fun S hS => ?_
                    congr 1
                    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)
                    have hSub : S ⊆ gogStrictDrops a := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
                    have hlt : ∑ i : Fin (k + 1), shiftSub a S i < s := by
                      rw [← hs]
                      rcases hSne with ⟨j, hj⟩
                      have hjd := hSub hj
                      simp only [gogStrictDrops, Finset.mem_filter, Finset.mem_univ, true_and] at hjd
                      have haj : 1 ≤ a j := by split_ifs at hjd <;> omega
                      apply Finset.sum_lt_sum
                      · intro i _; unfold shiftSub; split_ifs <;> omega
                      · exact ⟨j, Finset.mem_univ j, by simp [shiftSub, hj]; omega⟩
                    have hSbar : InGogBar (k + 1) n (shiftSub a S) := by
                      refine ⟨hk, by omega, fun _ => ?_, ?_, ?_, ?_, ?_⟩
                      · unfold shiftSub; have := hgog.2.2.1 (by omega); split_ifs <;> omega
                      · intro i hi
                        unfold shiftSub
                        have hdec := hgog.2.2.2.1 i hi
                        by_cases hiS : i ∈ S
                        · have hid := hSub hiS
                          simp only [gogStrictDrops, Finset.mem_filter, Finset.mem_univ, true_and, hi, ↓reduceDIte] at hid
                          split_ifs <;> omega
                        · split_ifs <;> omega
                      · intro i
                        unfold shiftSub
                        have := hgog.2.2.2.2 i
                        split_ifs <;> omega
                      · intro _ h0
                        unfold shiftSub at h0
                        have := hgog.2.2.1 (by omega)
                        split_ifs at h0 <;> omega
                      · intro _ hnk' _; omega
                    exact ihs (∑ i, shiftSub a S i) hlt (shiftSub a S) hSbar rfl
                  linarith

/- Proof of claim_19 (Subsubsubsublemma 1.3.1.1.1) -/
theorem prove_claim_19 : claim_19 := by
  intro K _ k R i hRi ε x z hzi x' rem deltaRem
  have hk2 : 2 ≤ k := by
    have h1 := R.isLt
    have h2 := i.isLt
    have hne : R.val ≠ i.val := fun h => hRi (Fin.ext h)
    omega
  have hrem_card : rem.card = k - 2 := by
    have h1 : rem = (Finset.univ.erase i).erase R := by
      ext j; simp [rem, and_comm]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hRi, Finset.mem_univ R⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    omega
  have hprod_single : ∃ s₁ : ℤ, (s₁ = 1 ∨ s₁ = -1) ∧
      ∏ j : Fin k, (1 - 2 * x' j) =
        (s₁ : K) * ((z i - 2) * (1 - 2 * z i) / z i) * ∏ j ∈ rem, (1 - 2 * x j) := by
    have huniv : (Finset.univ : Finset (Fin k)) = insert R (insert i rem) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, rem, Finset.mem_filter, true_and, true_iff]
      tauto
    have hRnot : R ∉ insert i rem := by simp [rem, hRi]
    have hinot : i ∉ rem := by simp [rem]
    rw [huniv, Finset.prod_insert hRnot, Finset.prod_insert hinot]
    have hrem_eq : ∏ j ∈ rem, (1 - 2 * x' j) = ∏ j ∈ rem, (1 - 2 * x j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      simp only [rem, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp [x', Function.update_of_ne hj.2]
    rw [hrem_eq]
    have hxR : x' R = (z i)⁻¹ := Function.update_self R (z i)⁻¹ x
    have hxi : x' i = x i := Function.update_of_ne hRi.symm (z i)⁻¹ x
    rw [hxR, hxi]
    by_cases hε : ε i = 1
    · refine ⟨1, Or.inl rfl, ?_⟩
      have hzi_eq : z i = x i := by simp [z, hε]
      rw [← hzi_eq]
      field_simp [hzi]
      ring
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have hzi_eq : z i = 1 - x i := by simp [z, hε]
      have hxi_eq : x i = 1 - z i := by rw [hzi_eq]; ring
      rw [hxi_eq]
      field_simp [hzi]
      ring
  let pairVal (r s : Fin k) : K := (x' s - x' r) * (x' s + x' r - 1)
  have hpair_symm : ∀ r s : Fin k, pairVal s r = - pairVal r s := by
    intro r s; simp only [pairVal]; ring
  let allPairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 < p.2
  have hdp : ∏ r : Fin k, ∏ s ∈ Finset.Ioi r, (x' s - x' r) * (x' s + x' r - 1) =
      ∏ p ∈ allPairs, pairVal p.1 p.2 := by
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun s _ => (s.1, s.2))
      (fun s hs => by simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hs; simp [allPairs, hs])
      (fun s₁ _ s₂ _ h => by cases s₁; cases s₂; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl)
      (fun p hp => by simp only [allPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact ⟨⟨p.1, p.2⟩, by simp [hp], rfl⟩)
      (fun _ _ => rfl)
  let remPairs : Finset (Fin k × Fin k) := allPairs.filter fun p => p.1 ∈ rem ∧ p.2 ∈ rem
  let pRi : Fin k × Fin k := if R < i then (R, i) else (i, R)
  have hpRi_mem : pRi ∈ allPairs := by
    simp only [allPairs, Finset.mem_filter, Finset.mem_univ, true_and, pRi]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) hRi.symm
  let pR (j : Fin k) : Fin k × Fin k := if R < j then (R, j) else (j, R)
  let pI (j : Fin k) : Fin k × Fin k := if i < j then (i, j) else (j, i)
  have hall_split : allPairs =
      insert pRi ((rem.image pR) ∪ (rem.image pI) ∪ remPairs) := by
    ext ⟨a, b⟩
    simp only [allPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_union, Finset.mem_image, remPairs, rem]
    constructor
    · intro hab
      by_cases haR : a = R
      · by_cases hbi : b = i
        · left; subst haR; subst hbi; simp [pRi, hab]
        · right; left; left
          refine ⟨b, ⟨hbi, ne_of_gt (haR ▸ hab)⟩, ?_⟩
          subst haR; simp [pR, hab]
      · by_cases hbR : b = R
        · by_cases hai : a = i
          · left; subst hai; subst hbR; simp [pRi, not_lt.mpr (le_of_lt hab)]
          · right; left; left
            refine ⟨a, ⟨hai, ne_of_lt (hbR ▸ hab)⟩, ?_⟩
            subst hbR; simp [pR, not_lt.mpr (le_of_lt hab)]
        · by_cases hai : a = i
          · right; left; right
            refine ⟨b, ⟨ne_of_gt (hai ▸ hab), hbR⟩, ?_⟩
            subst hai; simp [pI, hab]
          · by_cases hbi : b = i
            · right; left; right
              refine ⟨a, ⟨ne_of_lt (hbi ▸ hab), haR⟩, ?_⟩
              subst hbi; simp [pI, not_lt.mpr (le_of_lt hab)]
            · right; right
              exact ⟨hab, ⟨hai, haR⟩, ⟨hbi, hbR⟩⟩
    · rintro (h | (⟨j, ⟨hji, hjR⟩, h⟩ | ⟨j, ⟨hji, hjR⟩, h⟩) | ⟨hab, -, -⟩)
      · have ha : a = pRi.1 := congr_arg Prod.fst h
        have hb : b = pRi.2 := congr_arg Prod.snd h
        rw [ha, hb]; simp only [pRi]
        split_ifs with hlt
        · exact hlt
        · exact lt_of_le_of_ne (not_lt.mp hlt) hRi.symm
      · have ha : a = (pR j).1 := (congr_arg Prod.fst h).symm
        have hb : b = (pR j).2 := (congr_arg Prod.snd h).symm
        rw [ha, hb]; simp only [pR]
        split_ifs with hlt
        · exact hlt
        · exact lt_of_le_of_ne (not_lt.mp hlt) hjR
      · have ha : a = (pI j).1 := (congr_arg Prod.fst h).symm
        have hb : b = (pI j).2 := (congr_arg Prod.snd h).symm
        rw [ha, hb]; simp only [pI]
        split_ifs with hlt
        · exact hlt
        · exact lt_of_le_of_ne (not_lt.mp hlt) hji
      · exact hab
  have hdisj_RI : Disjoint (rem.image pR) (rem.image pI) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rcases Finset.mem_image.mp h1 with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j₂, hj₂, heq⟩
    simp only [rem, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    simp only [pR, pI] at heq
    split_ifs at heq <;> simp only [Prod.mk.injEq] at heq
    · exact hRi heq.1.symm
    · exact hj₂.2 heq.2
    · exact hj₂.2 heq.1
    · exact hRi heq.2.symm
  have hdisj_rem : Disjoint ((rem.image pR) ∪ (rem.image pI)) remPairs := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [remPairs, Finset.mem_filter, rem, Finset.mem_univ, true_and] at h2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
      simp only [pR] at h2
      split_ifs at h2
      · exact h2.2.1.2 rfl
      · exact h2.2.2.2 rfl
    · rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
      simp only [pI] at h2
      split_ifs at h2
      · exact h2.2.1.1 rfl
      · exact h2.2.2.1 rfl
  have hpRi_not : pRi ∉ (rem.image pR) ∪ (rem.image pI) ∪ remPairs := by
    intro h
    simp only [Finset.mem_union, Finset.mem_image, remPairs, Finset.mem_filter, rem,
      Finset.mem_univ, true_and] at h
    rcases h with (⟨j, ⟨hji, hjR⟩, heq⟩ | ⟨j, ⟨hji, hjR⟩, heq⟩) | ⟨-, h1, h2⟩
    · simp only [pR, pRi] at heq
      split_ifs at heq <;> simp only [Prod.mk.injEq] at heq
      · exact hji heq.2
      · exact hRi heq.1
      · exact hRi heq.2
      · exact hji heq.1
    · simp only [pI, pRi] at heq
      split_ifs at heq <;> simp only [Prod.mk.injEq] at heq
      · exact hRi heq.1.symm
      · exact hjR heq.2
      · exact hjR heq.1
      · exact hRi heq.2.symm
    · simp only [pRi] at h1 h2
      split_ifs at h1 h2
      · exact h1.2 rfl
      · exact h1.1 rfl
  have hpR_inj : Set.InjOn pR rem := by
    intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.mem_coe, rem, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    simp only [pR] at heq
    split_ifs at heq <;> simp only [Prod.mk.injEq] at heq
    · exact heq.2
    · exact absurd heq.1.symm hj₂.2
    · exact absurd heq.1 hj₁.2
    · exact heq.1
  have hpI_inj : Set.InjOn pI rem := by
    intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.mem_coe, rem, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    simp only [pI] at heq
    split_ifs at heq <;> simp only [Prod.mk.injEq] at heq
    · exact heq.2
    · exact absurd heq.1.symm hj₂.1
    · exact absurd heq.1 hj₁.1
    · exact heq.1
  have hprod_Ri : ∃ s₂ : ℤ, (s₂ = 1 ∨ s₂ = -1) ∧
      pairVal pRi.1 pRi.2 = (s₂ : K) * ((1 - z i ^ 2) * (1 - z i * (1 - z i)) / z i ^ 2) := by
    have hxR : x' R = (z i)⁻¹ := Function.update_self R (z i)⁻¹ x
    have hxi : x' i = x i := Function.update_of_ne hRi.symm (z i)⁻¹ x
    have hRi_val : pairVal i R = (1 - z i ^ 2) * (1 - z i * (1 - z i)) / z i ^ 2 := by
      simp only [pairVal, hxR, hxi]
      by_cases hε : ε i = 1
      · have hzi_eq : z i = x i := by simp [z, hε]
        rw [← hzi_eq]; field_simp [hzi]; ring
      · have hzi_eq : z i = 1 - x i := by simp [z, hε]
        have hxi_eq : x i = 1 - z i := by rw [hzi_eq]; ring
        rw [hxi_eq]; field_simp [hzi]; ring
    by_cases hlt : R < i
    · refine ⟨-1, Or.inr rfl, ?_⟩
      simp only [pRi, hlt, ↓reduceIte]
      rw [hpair_symm i R, hRi_val]
      ring
    · refine ⟨1, Or.inl rfl, ?_⟩
      simp only [pRi, hlt, ↓reduceIte]
      rw [hRi_val]; ring
  have hprod_j : ∀ j ∈ rem, ∃ sj : ℤ, (sj = 1 ∨ sj = -1) ∧
      pairVal (pR j).1 (pR j).2 * pairVal (pI j).1 (pI j).2 =
        (sj : K) * ((1 - z i * z j) * (1 - z i * (1 - z j)) * (z j - z i) * (z j + z i - 1) / z i ^ 2) := by
    intro j hj
    simp only [rem, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hxR : x' R = (z i)⁻¹ := Function.update_self R (z i)⁻¹ x
    have hxi : x' i = x i := Function.update_of_ne hRi.symm (z i)⁻¹ x
    have hxj : x' j = x j := Function.update_of_ne hj.2 (z i)⁻¹ x
    have h1 : pairVal R j = -((1 - z i * z j) * (1 - z i * (1 - z j)) / z i ^ 2) := by
      simp only [pairVal, hxR, hxj]
      by_cases hεj : ε j = 1
      · have hzj_eq : z j = x j := by simp [z, hεj]
        rw [← hzj_eq]; field_simp [hzi]; ring
      · have hzj_eq : z j = 1 - x j := by simp [z, hεj]
        have hxj_eq : x j = 1 - z j := by rw [hzj_eq]; ring
        rw [hxj_eq]; field_simp [hzi]; ring
    have h2 : pairVal i j = (z j - z i) * (z j + z i - 1) := by
      simp only [pairVal, hxi, hxj]
      by_cases hεi : ε i = 1 <;> by_cases hεj : ε j = 1
      · simp [z, hεi, hεj]
      · have hzi_eq : z i = x i := by simp [z, hεi]
        have hzj_eq : z j = 1 - x j := by simp [z, hεj]
        have hxj_eq : x j = 1 - z j := by rw [hzj_eq]; ring
        rw [← hzi_eq, hxj_eq]; ring
      · have hzi_eq : z i = 1 - x i := by simp [z, hεi]
        have hzj_eq : z j = x j := by simp [z, hεj]
        have hxi_eq : x i = 1 - z i := by rw [hzi_eq]; ring
        rw [← hzj_eq, hxi_eq]; ring
      · have hzi_eq : z i = 1 - x i := by simp [z, hεi]
        have hzj_eq : z j = 1 - x j := by simp [z, hεj]
        have hxi_eq : x i = 1 - z i := by rw [hzi_eq]; ring
        have hxj_eq : x j = 1 - z j := by rw [hzj_eq]; ring
        rw [hxi_eq, hxj_eq]; ring
    have hRsign : ∃ sa : ℤ, (sa = 1 ∨ sa = -1) ∧ pairVal (pR j).1 (pR j).2 = (sa : K) * pairVal R j := by
      by_cases hlt : R < j
      · exact ⟨1, Or.inl rfl, by simp [pR, hlt]⟩
      · exact ⟨-1, Or.inr rfl, by simp [pR, hlt, hpair_symm j R]⟩
    have hIsign : ∃ sc : ℤ, (sc = 1 ∨ sc = -1) ∧ pairVal (pI j).1 (pI j).2 = (sc : K) * pairVal i j := by
      by_cases hlt : i < j
      · exact ⟨1, Or.inl rfl, by simp [pI, hlt]⟩
      · exact ⟨-1, Or.inr rfl, by simp [pI, hlt, hpair_symm j i]⟩
    rcases hRsign with ⟨sa, hsa, hRsign⟩
    rcases hIsign with ⟨sc, hsc, hIsign⟩
    refine ⟨-(sa * sc), ?_, ?_⟩
    · rcases hsa with rfl | rfl <;> rcases hsc with rfl | rfl <;> simp
    · rw [hRsign, hIsign, h1, h2]
      push_cast
      ring
  have hprod_rem_all : ∃ s₃ : ℤ, (s₃ = 1 ∨ s₃ = -1) ∧
      (∏ j ∈ rem, pairVal (pR j).1 (pR j).2 * pairVal (pI j).1 (pI j).2) =
        (s₃ : K) * (∏ j ∈ rem,
          ((1 - z i * z j) * (1 - z i * (1 - z j)) * (z j - z i) * (z j + z i - 1))) /
          (z i ^ (2 * rem.card)) := by
    have hchoose : ∀ j ∈ rem, ∃ sj : ℤ, (sj = 1 ∨ sj = -1) ∧
        pairVal (pR j).1 (pR j).2 * pairVal (pI j).1 (pI j).2 =
          (sj : K) * ((1 - z i * z j) * (1 - z i * (1 - z j)) * (z j - z i) * (z j + z i - 1) / z i ^ 2) := hprod_j
    let sfn : Fin k → ℤ := fun j => if hj : j ∈ rem then Classical.choose (hchoose j hj) else 1
    have hsfn_pm : ∀ j ∈ rem, sfn j = 1 ∨ sfn j = -1 := fun j hj => by
      simp only [sfn, hj, ↓reduceDIte]; exact (Classical.choose_spec (hchoose j hj)).1
    have hsfn_eq : ∀ j ∈ rem, pairVal (pR j).1 (pR j).2 * pairVal (pI j).1 (pI j).2 =
        (sfn j : K) * ((1 - z i * z j) * (1 - z i * (1 - z j)) * (z j - z i) * (z j + z i - 1) / z i ^ 2) := fun j hj => by
      simp only [sfn, hj, ↓reduceDIte]; exact (Classical.choose_spec (hchoose j hj)).2
    have hprod_pm : ∀ (t : Finset (Fin k)), (∀ j ∈ t, sfn j = 1 ∨ sfn j = -1) →
        (∏ j ∈ t, sfn j) = 1 ∨ (∏ j ∈ t, sfn j) = -1 := by
      intro t ht
      induction t using Finset.induction_on with
      | empty => left; simp
      | insert a t ha ih =>
        rw [Finset.prod_insert ha]
        rcases ht a (Finset.mem_insert_self a t) with h1 | h1 <;>
        rcases ih (fun b hb => ht b (Finset.mem_insert_of_mem hb)) with h2 | h2 <;>
        simp [h1, h2]
    refine ⟨∏ j ∈ rem, sfn j, hprod_pm rem hsfn_pm, ?_⟩
    rw [Finset.prod_congr rfl hsfn_eq, Finset.prod_mul_distrib, Int.cast_prod,
      Finset.prod_div_distrib, Finset.prod_const, ← pow_mul, ← mul_div_assoc]
  have hremPairs_eq : ∏ p ∈ remPairs, pairVal p.1 p.2 =
      ∏ r ∈ rem, ∏ s ∈ rem.filter (fun s => r < s), (x s - x r) * (x s + x r - 1) := by
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [remPairs, allPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [hp.1, hp.2.1, hp.2.2]
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    · intro t ht
      simp only [Finset.mem_sigma, Finset.mem_filter] at ht
      exact ⟨(t.1, t.2), by simp [remPairs, allPairs, ht.1, ht.2.1, ht.2.2], rfl⟩
    · intro p hp
      simp only [remPairs, allPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have h1 := (Finset.mem_filter.mp hp.2.1).2.2
      have h2 := (Finset.mem_filter.mp hp.2.2).2.2
      simp [pairVal, x', Function.update_of_ne h1, Function.update_of_ne h2]
  rcases hprod_single with ⟨s₁, hs₁, hprod_single⟩
  rcases hprod_Ri with ⟨s₂, hs₂, hprod_Ri⟩
  rcases hprod_rem_all with ⟨s₃, hs₃, hprod_rem_all⟩
  refine ⟨s₁ * s₂ * s₃, ?_, ?_⟩
  · rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> rcases hs₃ with rfl | rfl <;> simp
  · unfold deltaEval
    rw [hprod_single, hdp, hall_split, Finset.prod_insert hpRi_not,
      Finset.prod_union hdisj_rem, Finset.prod_union hdisj_RI,
      Finset.prod_image hpR_inj, Finset.prod_image hpI_inj,
      ← Finset.prod_mul_distrib, hprod_Ri, hprod_rem_all, hremPairs_eq]
    have hpow : z i * z i ^ 2 * z i ^ (2 * rem.card) = z i ^ (2 * k - 1) := by
      rw [hrem_card]
      have h1 : z i * z i ^ 2 = z i ^ 3 := by ring
      rw [h1, ← pow_add]
      congr 1; omega
    dsimp only [deltaRem]
    rw [← hpow]
    push_cast
    simp only [div_eq_mul_inv, mul_inv]
    ring

/- Proofs of claim_21, claim_22, claim_23 (Act V explicit identities) -/
theorem prove_claim_21 : claim_21 := by
  intro K _ x₂ t hx₂ h1 h2
  have h1' : x₂ * (t + x₂⁻¹ - 1) = 1 - x₂ * (1 - t) := by
    field_simp [hx₂]; try ring
  have hden1 : 1 - x₂ * (1 - t) ≠ 0 := h1' ▸ mul_ne_zero hx₂ h1
  have hf1 : 1 - (1 - x₂⁻¹) * t = (1 - (1 - x₂) * (1 - t)) / x₂ := by
    field_simp [hx₂]; try ring
  have hf2 : 1 - x₂⁻¹ * (1 - t) = (t + x₂ - 1) / x₂ := by
    field_simp [hx₂]; try ring
  have hf3 : 1 - (1 - x₂⁻¹) * (1 - t) = (1 - (1 - x₂) * t) / x₂ := by
    field_simp [hx₂]; try ring
  have hd1 : t + x₂⁻¹ - 1 = (1 - x₂ * (1 - t)) / x₂ := by
    field_simp [hx₂]; try ring
  rw [hf1, hf2, hf3, hd1]
  field_simp [hx₂, hden1, h2]
  try ring

theorem prove_claim_22 : claim_22 := by
  intro K _ x₂ hx₂ h1 h2 h3
  have ha1 : 1 - 2 * x₂⁻¹ = (x₂ - 2) / x₂ := by
    field_simp [hx₂]; try ring
  have ha2 : x₂ + x₂⁻¹ - 1 = (x₂ ^ 2 - x₂ + 1) / x₂ := by
    field_simp [hx₂]; try ring
  have ha3 : 1 - (1 - x₂⁻¹) * x₂ = -(x₂ - 2) := by
    field_simp [hx₂]; try ring
  have ha4 : 1 - x₂⁻¹ * (1 - x₂) = -(1 - 2 * x₂) / x₂ := by
    field_simp [hx₂]; try ring
  have ha5 : 1 - (1 - x₂⁻¹) * (1 - x₂) = (x₂ ^ 2 - x₂ + 1) / x₂ := by
    field_simp [hx₂]; try ring
  have h1' : x₂ - 2 ≠ 0 := by
    intro h; apply h1; rw [ha1, h, zero_div]
  have h3' : x₂ ^ 2 - x₂ + 1 ≠ 0 := by
    intro h; apply h3; rw [ha2, h, zero_div]
  have h1d : (x₂ - 2) / x₂ ≠ 0 := div_ne_zero h1' hx₂
  have h3d : (x₂ ^ 2 - x₂ + 1) / x₂ ≠ 0 := div_ne_zero h3' hx₂
  have hinv : (x₂⁻¹) ^ 2 * x₂ ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hx₂, one_pow]
  rw [ha1, ha2, ha3, ha4, ha5, mul_div_cancel_right₀ _ h3d]
  have hstep : ((x₂⁻¹) ^ 2 / ((x₂ - 2) / x₂)) * (x₂ ^ 2 / (1 - 2 * x₂)) *
      (-(x₂ - 2) * (-(1 - 2 * x₂) / x₂)) =
      ((x₂⁻¹) ^ 2 * x₂ ^ 2) * (((x₂ - 2) / x₂) / ((x₂ - 2) / x₂)) *
      ((1 - 2 * x₂) / (1 - 2 * x₂)) := by ring
  rw [hstep, hinv, div_self h1d, div_self h2, mul_one, mul_one]

theorem prove_claim_23 : claim_23 := by
  intro K _ x₂ g hx₂ h1x₂
  rcases g with ⟨σ, ε⟩
  dsimp only
  let x : Fin 3 → K := ![x₂⁻¹, x₂, (1 - x₂)⁻¹]
  let y : Fin 3 → K := fun i =>
    if ε (σ i) = 1 then x (σ i) else 1 - x (σ i)
  have hpair : ∀ a b : Fin 3, a < b →
      ((1 - y a * (1 - y b)) * (1 - (1 - y a) * (1 - y b)) = 0) →
      (1 - y 0 * (1 - y 1)) * (1 - (1 - y 0) * (1 - y 1)) *
      (1 - y 0 * (1 - y 2)) * (1 - (1 - y 0) * (1 - y 2)) *
      (1 - y 1 * (1 - y 2)) * (1 - (1 - y 1) * (1 - y 2)) = 0 := by
    intro a b hab hz
    fin_cases a <;> fin_cases b
    all_goals try exact absurd hab (by decide)
    · have hz' : (1 - y 0 * (1 - y 1)) * (1 - (1 - y 0) * (1 - y 1)) = 0 := hz
      rw [show (1 - y 0 * (1 - y 1)) * (1 - (1 - y 0) * (1 - y 1)) *
        (1 - y 0 * (1 - y 2)) * (1 - (1 - y 0) * (1 - y 2)) *
        (1 - y 1 * (1 - y 2)) * (1 - (1 - y 1) * (1 - y 2)) =
        ((1 - y 0 * (1 - y 1)) * (1 - (1 - y 0) * (1 - y 1))) *
        ((1 - y 0 * (1 - y 2)) * (1 - (1 - y 0) * (1 - y 2)) *
        (1 - y 1 * (1 - y 2)) * (1 - (1 - y 1) * (1 - y 2))) by ring, hz', zero_mul]
    · have hz' : (1 - y 0 * (1 - y 2)) * (1 - (1 - y 0) * (1 - y 2)) = 0 := hz
      rw [show (1 - y 0 * (1 - y 1)) * (1 - (1 - y 0) * (1 - y 1)) *
        (1 - y 0 * (1 - y 2)) * (1 - (1 - y 0) * (1 - y 2)) *
        (1 - y 1 * (1 - y 2)) * (1 - (1 - y 1) * (1 - y 2)) =
        ((1 - y 0 * (1 - y 2)) * (1 - (1 - y 0) * (1 - y 2))) *
        ((1 - y 0 * (1 - y 1)) * (1 - (1 - y 0) * (1 - y 1)) *
        (1 - y 1 * (1 - y 2)) * (1 - (1 - y 1) * (1 - y 2))) by ring, hz', zero_mul]
    · have hz' : (1 - y 1 * (1 - y 2)) * (1 - (1 - y 1) * (1 - y 2)) = 0 := hz
      rw [show (1 - y 0 * (1 - y 1)) * (1 - (1 - y 0) * (1 - y 1)) *
        (1 - y 0 * (1 - y 2)) * (1 - (1 - y 0) * (1 - y 2)) *
        (1 - y 1 * (1 - y 2)) * (1 - (1 - y 1) * (1 - y 2)) =
        ((1 - y 1 * (1 - y 2)) * (1 - (1 - y 1) * (1 - y 2))) *
        ((1 - y 0 * (1 - y 1)) * (1 - (1 - y 0) * (1 - y 1)) *
        (1 - y 0 * (1 - y 2)) * (1 - (1 - y 0) * (1 - y 2))) by ring, hz', zero_mul]
  let i0 : Fin 3 := σ⁻¹ 0
  let i1 : Fin 3 := σ⁻¹ 1
  let i2 : Fin 3 := σ⁻¹ 2
  have hσ0 : σ i0 = 0 := σ.apply_symm_apply 0
  have hσ1 : σ i1 = 1 := σ.apply_symm_apply 1
  have hσ2 : σ i2 = 2 := σ.apply_symm_apply 2
  have h01 : i0 ≠ i1 := fun h => by have := congr_arg σ h; rw [hσ0, hσ1] at this; exact absurd this (by decide)
  have h12 : i1 ≠ i2 := fun h => by have := congr_arg σ h; rw [hσ1, hσ2] at this; exact absurd this (by decide)
  have h02 : i0 ≠ i2 := fun h => by have := congr_arg σ h; rw [hσ0, hσ2] at this; exact absurd this (by decide)
  have hkill : ∀ u v : K,
      ((u = x₂⁻¹ ∨ u = 1 - x₂⁻¹) ∧ v = 1 - x₂) ∨
      ((u = (1 - x₂)⁻¹ ∨ u = 1 - (1 - x₂)⁻¹) ∧ v = x₂) ∨
      ((u = x₂ ∨ u = 1 - x₂) ∧ v = 1 - x₂⁻¹) ∨
      ((u = x₂ ∨ u = 1 - x₂) ∧ v = 1 - (1 - x₂)⁻¹) →
      (1 - u * (1 - v)) * (1 - (1 - u) * (1 - v)) = 0 := by
    intro u v h
    rcases h with ⟨hu | hu, hv⟩ | ⟨hu | hu, hv⟩ | ⟨hu | hu, hv⟩ | ⟨hu | hu, hv⟩ <;> rw [hu, hv]
    · have : 1 - x₂⁻¹ * (1 - (1 - x₂)) = 0 := by field_simp [hx₂]; ring
      rw [this, zero_mul]
    · have : 1 - (1 - (1 - x₂⁻¹)) * (1 - (1 - x₂)) = 0 := by field_simp [hx₂]; ring
      rw [this, mul_zero]
    · have : 1 - (1 - x₂)⁻¹ * (1 - x₂) = 0 := by field_simp [h1x₂]; ring
      rw [this, zero_mul]
    · have : 1 - (1 - (1 - (1 - x₂)⁻¹)) * (1 - x₂) = 0 := by field_simp [h1x₂]; ring
      rw [this, mul_zero]
    · have : 1 - x₂ * (1 - (1 - x₂⁻¹)) = 0 := by field_simp [hx₂]; ring
      rw [this, zero_mul]
    · have : 1 - (1 - (1 - x₂)) * (1 - (1 - x₂⁻¹)) = 0 := by field_simp [hx₂]; ring
      rw [this, mul_zero]
    · have : 1 - (1 - x₂) * (1 - (1 - (1 - x₂)⁻¹)) = 0 := by field_simp [h1x₂]; ring
      rw [this, mul_zero]
    · have : 1 - (1 - x₂) * (1 - (1 - (1 - x₂)⁻¹)) = 0 := by field_simp [h1x₂]; ring
      rw [this, zero_mul]
  have hy0 : y i0 = x₂⁻¹ ∨ y i0 = 1 - x₂⁻¹ := by
    dsimp only [y]; rw [hσ0]; split_ifs <;> simp [x]
  have hy1 : y i1 = x₂ ∨ y i1 = 1 - x₂ := by
    dsimp only [y]; rw [hσ1]; split_ifs <;> simp [x]
  have hy2 : y i2 = (1 - x₂)⁻¹ ∨ y i2 = 1 - (1 - x₂)⁻¹ := by
    dsimp only [y]; rw [hσ2]; split_ifs <;> simp [x]
  by_cases hε1 : ε 1 = 1
  · have hy1v : y i1 = x₂ := by dsimp only [y]; rw [hσ1, hε1]; simp [x]
    by_cases hlt : i2 < i1
    · exact hpair i2 i1 hlt (hkill (y i2) (y i1) (Or.inr (Or.inl ⟨hy2, hy1v⟩)))
    · have hgt : i1 < i2 := lt_of_le_of_ne (not_lt.mp hlt) h12
      by_cases hε2 : ε 2 = 1
      · have hy2v : y i2 = (1 - x₂)⁻¹ := by dsimp only [y]; rw [hσ2, hε2]; simp [x]
        by_cases h0lt1 : i0 < i1
        · by_cases hε0 : ε 0 = 1
          · have : y i0 = x₂⁻¹ := by dsimp only [y]; rw [hσ0, hε0]; simp [x]
            have hz : (1 - y i0 * (1 - y i2)) * (1 - (1 - y i0) * (1 - y i2)) = 0 := by
              rw [this, hy2v]
              have : 1 - (1 - x₂⁻¹) * (1 - (1 - x₂)⁻¹) = 0 := by field_simp [hx₂, h1x₂]; ring
              rw [this, mul_zero]
            exact hpair i0 i2 (lt_trans h0lt1 hgt) hz
          · have : y i0 = 1 - x₂⁻¹ := by dsimp only [y]; rw [hσ0]; simp [hε0, x]
            have hz : (1 - y i0 * (1 - y i2)) * (1 - (1 - y i0) * (1 - y i2)) = 0 := by
              rw [this, hy2v]
              have : 1 - (1 - x₂⁻¹) * (1 - (1 - x₂)⁻¹) = 0 := by field_simp [hx₂, h1x₂]; ring
              rw [this, zero_mul]
            exact hpair i0 i2 (lt_trans h0lt1 hgt) hz
        · have h1lt0 : i1 < i0 := lt_of_le_of_ne (not_lt.mp h0lt1) h01.symm
          by_cases hε0 : ε 0 = 1
          · by_cases h0lt2 : i0 < i2
            · have : y i0 = x₂⁻¹ := by dsimp only [y]; rw [hσ0, hε0]; simp [x]
              have hz : (1 - y i0 * (1 - y i2)) * (1 - (1 - y i0) * (1 - y i2)) = 0 := by
                rw [this, hy2v]
                have : 1 - (1 - x₂⁻¹) * (1 - (1 - x₂)⁻¹) = 0 := by field_simp [hx₂, h1x₂]; ring
                rw [this, mul_zero]
              exact hpair i0 i2 h0lt2 hz
            · have h2lt0 : i2 < i0 := lt_of_le_of_ne (not_lt.mp h0lt2) h02.symm
              have : y i0 = x₂⁻¹ := by dsimp only [y]; rw [hσ0, hε0]; simp [x]
              have hz : (1 - y i2 * (1 - y i0)) * (1 - (1 - y i2) * (1 - y i0)) = 0 := by
                rw [this, hy2v]
                have : 1 - (1 - (1 - x₂)⁻¹) * (1 - x₂⁻¹) = 0 := by field_simp [hx₂, h1x₂]; ring
                rw [this, mul_zero]
              exact hpair i2 i0 h2lt0 hz
          · have hy0v : y i0 = 1 - x₂⁻¹ := by dsimp only [y]; rw [hσ0]; simp [hε0, x]
            exact hpair i1 i0 h1lt0 (hkill (y i1) (y i0) (Or.inr (Or.inr (Or.inl ⟨hy1, hy0v⟩))))
      · have hy2v : y i2 = 1 - (1 - x₂)⁻¹ := by dsimp only [y]; rw [hσ2]; simp [hε2, x]
        exact hpair i1 i2 hgt (hkill (y i1) (y i2) (Or.inr (Or.inr (Or.inr ⟨hy1, hy2v⟩))))
  · have hy1v : y i1 = 1 - x₂ := by dsimp only [y]; rw [hσ1]; simp [hε1, x]
    by_cases hlt : i0 < i1
    · exact hpair i0 i1 hlt (hkill (y i0) (y i1) (Or.inl ⟨hy0, hy1v⟩))
    · have hgt : i1 < i0 := lt_of_le_of_ne (not_lt.mp hlt) h01.symm
      by_cases hε0 : ε 0 = 1
      · have hy0v : y i0 = x₂⁻¹ := by dsimp only [y]; rw [hσ0, hε0]; simp [x]
        by_cases h2lt1 : i2 < i1
        · by_cases hε2 : ε 2 = 1
          · have hy2v : y i2 = (1 - x₂)⁻¹ := by dsimp only [y]; rw [hσ2, hε2]; simp [x]
            have hz : (1 - y i2 * (1 - y i0)) * (1 - (1 - y i2) * (1 - y i0)) = 0 := by
              rw [hy0v, hy2v]
              have : 1 - (1 - (1 - x₂)⁻¹) * (1 - x₂⁻¹) = 0 := by field_simp [hx₂, h1x₂]; ring
              rw [this, mul_zero]
            exact hpair i2 i0 (lt_trans h2lt1 hgt) hz
          · have hy2v : y i2 = 1 - (1 - x₂)⁻¹ := by dsimp only [y]; rw [hσ2]; simp [hε2, x]
            have hz : (1 - y i2 * (1 - y i0)) * (1 - (1 - y i2) * (1 - y i0)) = 0 := by
              rw [hy0v, hy2v]
              have : 1 - (1 - (1 - x₂)⁻¹) * (1 - x₂⁻¹) = 0 := by field_simp [hx₂, h1x₂]; ring
              rw [this, zero_mul]
            exact hpair i2 i0 (lt_trans h2lt1 hgt) hz
        · have h1lt2 : i1 < i2 := lt_of_le_of_ne (not_lt.mp h2lt1) h12
          by_cases hε2 : ε 2 = 1
          · have hy2v : y i2 = (1 - x₂)⁻¹ := by dsimp only [y]; rw [hσ2, hε2]; simp [x]
            by_cases h2lt0 : i2 < i0
            · have hz : (1 - y i2 * (1 - y i0)) * (1 - (1 - y i2) * (1 - y i0)) = 0 := by
                rw [hy0v, hy2v]
                have : 1 - (1 - (1 - x₂)⁻¹) * (1 - x₂⁻¹) = 0 := by field_simp [hx₂, h1x₂]; ring
                rw [this, mul_zero]
              exact hpair i2 i0 h2lt0 hz
            · have h0lt2 : i0 < i2 := lt_of_le_of_ne (not_lt.mp h2lt0) h02
              have hz : (1 - y i0 * (1 - y i2)) * (1 - (1 - y i0) * (1 - y i2)) = 0 := by
                rw [hy0v, hy2v]
                have : 1 - (1 - x₂⁻¹) * (1 - (1 - x₂)⁻¹) = 0 := by field_simp [hx₂, h1x₂]; ring
                rw [this, mul_zero]
              exact hpair i0 i2 h0lt2 hz
          · have hy2v : y i2 = 1 - (1 - x₂)⁻¹ := by dsimp only [y]; rw [hσ2]; simp [hε2, x]
            exact hpair i1 i2 h1lt2 (hkill (y i1) (y i2) (Or.inr (Or.inr (Or.inr ⟨hy1, hy2v⟩))))
      · have hy0v : y i0 = 1 - x₂⁻¹ := by dsimp only [y]; rw [hσ0]; simp [hε0, x]
        exact hpair i1 i0 hgt (hkill (y i1) (y i0) (Or.inr (Or.inr (Or.inl ⟨hy1, hy0v⟩))))


def magogSet (n k : ℕ) (hkn : k ≤ n) (a : Fin k → ℕ) : Set (MagogTrapCell n k → ℕ) :=
  {c : MagogTrapCell n k → ℕ |
    IsMagogTrapezoid n k c ∧
    ∀ i : Fin k, c ⟨(i.val + 1, n - i.val), ⟨by omega, by omega, by omega, by omega⟩⟩ = a i}

lemma magogB_eq_ncard (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (hkn : k ≤ n) (a : Fin k → ℕ) :
    magogB k hk n a = (Set.ncard (magogSet n k hkn a) : ℤ) := by
  simp [magogB, magogSet, hkn]

lemma finite_magogTrapCell (n k : ℕ) : Finite (MagogTrapCell n k) := by
  refine Finite.of_injective
    (fun p : MagogTrapCell n k =>
      ((⟨p.1.1, by have := p.2.2.2.2; omega⟩ : Fin (n + 2)),
       (⟨p.1.2, by have := p.2.2.2.2; omega⟩ : Fin (n + 2)))) ?_
  intro p q h
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun x => x.1.val) h
  · exact congrArg (fun x => x.2.val) h

lemma finite_magogSet (n k : ℕ) (hkn : k ≤ n) (a : Fin k → ℕ) :
    (magogSet n k hkn a).Finite := by
  have : Finite (MagogTrapCell n k) := finite_magogTrapCell n k
  letI : Fintype (MagogTrapCell n k) := Fintype.ofFinite _
  refine (Fintype.piFinset fun _ : MagogTrapCell n k => Finset.Icc 1 (n + 1)).finite_toSet.subset ?_
  intro c hc
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
  intro p
  have hb := hc.1.1 p
  have hp := p.2.2.2.2
  exact ⟨hb.1, by omega⟩

lemma magogSet_empty_of_not_antitone {n k : ℕ} (hkn : k ≤ n) {a : Fin k → ℕ}
    (i : Fin k) (hi : i.val + 1 < k) (hgt : a i < a ⟨i.val + 1, hi⟩) :
    magogSet n k hkn a = ∅ := by
  ext c
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hc
  have h1 := hc.2 ⟨i.val + 1, hi⟩
  have h2 := hc.2 i
  have hv := hc.1.2.1 (i.val + 1) (n - (i.val + 1)) (by omega) (by omega) (by omega) (by omega)
  have hh := hc.1.2.2 (i.val + 1) (n - (i.val + 1)) (by omega) (by omega) (by omega) (by omega)
  have heq1 : (⟨(i.val + 1 + 1, n - (i.val + 1)), by omega⟩ : MagogTrapCell n k) =
      ⟨((⟨i.val + 1, hi⟩ : Fin k).val + 1, n - (⟨i.val + 1, hi⟩ : Fin k).val), by omega⟩ := rfl
  have heq2 : (⟨(i.val + 1, n - (i.val + 1) + 1), by omega⟩ : MagogTrapCell n k) =
      ⟨(i.val + 1, n - i.val), by omega⟩ := by
    apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
  rw [heq1, h1] at hv
  rw [heq2, h2] at hh
  omega

lemma magogSet_empty_of_zero {n k : ℕ} (hkn : k ≤ n) {a : Fin k → ℕ}
    (i : Fin k) (hz : a i = 0) :
    magogSet n k hkn a = ∅ := by
  ext c
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hc
  have h1 := hc.1.1 ⟨(i.val + 1, n - i.val), ⟨by omega, by omega, by omega, by omega⟩⟩
  have h2 := hc.2 i
  omega

lemma magogSet_empty_of_gt {n k : ℕ} (hkn : k ≤ n) {a : Fin k → ℕ}
    (i : Fin k) (hgt : n - i.val < a i) :
    magogSet n k hkn a = ∅ := by
  ext c
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hc
  have h1 := hc.1.1 ⟨(i.val + 1, n - i.val), ⟨by omega, by omega, by omega, by omega⟩⟩
  have h2 := hc.2 i
  dsimp at h1
  omega

lemma magogB_eq_zero_of_empty {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hkn : k ≤ n) {a : Fin k → ℕ}
    (he : magogSet n k hkn a = ∅) : magogB k hk n a = 0 := by
  rw [magogB_eq_ncard k hk n hkn a, he, Set.ncard_empty]
  rfl

noncomputable def magogBox (k : ℕ) (a : Fin k → ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun i : Fin k =>
    Finset.Icc (if hi : i.val + 1 < k then a ⟨i.val + 1, hi⟩ else 0) (a i)

lemma mem_magogBox_iff {k : ℕ} {a b : Fin k → ℕ} :
    b ∈ magogBox k a ↔
    ∀ i : Fin k, (if hi : i.val + 1 < k then a ⟨i.val + 1, hi⟩ else 0) ≤ b i ∧ b i ≤ a i := by
  simp [magogBox]

lemma ncard_eq_sum_fiber {α β : Type*} {s : Set α} (hs : s.Finite)
    (f : α → β) (T : Finset β) (hf : ∀ x ∈ s, f x ∈ T) :
    Set.ncard s = ∑ b ∈ T, Set.ncard {x ∈ s | f x = b} := by
  classical
  have hsub : ∀ b, ({x ∈ s | f x = b} : Set α).Finite := fun b =>
    hs.subset (fun x hx => hx.1)
  rw [Set.ncard_eq_toFinset_card s hs]
  have hdisj : (T : Set β).PairwiseDisjoint (fun b => (hsub b).toFinset) := by
    intro b₁ _ b₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Set.Finite.mem_toFinset] at hx₁ hx₂
    exact hne (hx₁.2.symm.trans hx₂.2)
  have hunion : hs.toFinset = T.biUnion (fun b => (hsub b).toFinset) := by
    ext x
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Set.mem_setOf_eq]
    constructor
    · intro hx; exact ⟨f x, hf x hx, hx, rfl⟩
    · rintro ⟨_, _, hx, _⟩; exact hx
  rw [hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Set.ncard_eq_toFinset_card _ (hsub b)]

lemma magogB_ekhad {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hkn : k < n) (a : Fin k → ℕ)
    (ha0 : a ⟨0, by omega⟩ ≤ n)
    (ha_step : ∀ i : Fin k, (hi : i.val + 1 < k) → a ⟨i.val + 1, hi⟩ ≤ a i + 1) :
    magogB k hk n a = ∑ b ∈ magogBox k a, magogB k hk (n - 1) b := by
  by_cases hanti : ∃ (i : Fin k) (hi : i.val + 1 < k), a i < a ⟨i.val + 1, hi⟩
  · rcases hanti with ⟨i, hi, hgt⟩
    rw [magogB_eq_zero_of_empty hk (by omega) (magogSet_empty_of_not_antitone (by omega) i hi hgt)]
    have hempty : magogBox k a = ∅ := by
      ext b
      simp only [mem_magogBox_iff, Finset.notMem_empty, iff_false]
      intro hb
      have := hb i
      rw [dif_pos hi] at this
      omega
    rw [hempty, Finset.sum_empty]
  · push_neg at hanti
    by_cases hzero : ∃ i : Fin k, a i = 0
    · rcases hzero with ⟨i0, hz0⟩
      rw [magogB_eq_zero_of_empty hk (by omega) (magogSet_empty_of_zero (by omega) i0 hz0)]
      have hlast : a ⟨k - 1, by omega⟩ = 0 := by
        have hmono : ∀ d : ℕ, (hd : i0.val + d < k) → a ⟨i0.val + d, hd⟩ ≤ a i0 := by
          intro d
          induction d with
          | zero => intro _; exact le_rfl
          | succ d ih =>
            intro hd
            have h1 := ih (by omega)
            have h2 := hanti ⟨i0.val + d, by omega⟩ hd
            exact le_trans h2 h1
        have hle := hmono (k - 1 - i0.val) (by omega)
        have heq : (⟨i0.val + (k - 1 - i0.val), by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := by
          ext; dsimp; omega
        rw [heq] at hle
        omega
      symm
      apply Finset.sum_eq_zero
      intro b hb
      rw [mem_magogBox_iff] at hb
      have hbl := (hb ⟨k - 1, by omega⟩).2
      rw [hlast] at hbl
      exact magogB_eq_zero_of_empty hk (by omega)
        (magogSet_empty_of_zero (by omega) ⟨k - 1, by omega⟩ (by omega))
    · push_neg at hzero
      by_cases hbound : ∃ i : Fin k, n - i.val < a i
      · rcases hbound with ⟨i, hgt⟩
        rw [magogB_eq_zero_of_empty hk (by omega) (magogSet_empty_of_gt (by omega) i hgt)]
        have hi0 : 0 < i.val := by
          by_contra h0
          have h0eq : i = ⟨0, by omega⟩ := Fin.ext (show i.val = 0 by omega)
          rw [h0eq] at hgt
          dsimp at hgt
          omega
        symm
        apply Finset.sum_eq_zero
        intro b hb
        rw [mem_magogBox_iff] at hb
        let i' : Fin k := ⟨i.val - 1, by omega⟩
        have hi' : i'.val + 1 < k := by dsimp [i']; omega
        have hbi := (hb i').1
        rw [dif_pos hi'] at hbi
        have heq : (⟨i'.val + 1, hi'⟩ : Fin k) = i := by ext; dsimp [i']; omega
        rw [heq] at hbi
        exact magogB_eq_zero_of_empty hk (by omega)
          (magogSet_empty_of_gt (by omega) i' (by have : i'.val = i.val - 1 := rfl; omega))
      · push_neg at hbound
        rw [magogB_eq_ncard k hk n (by omega) a]
        have hsum_cast : (∑ b ∈ magogBox k a, magogB k hk (n - 1) b) =
            ((∑ b ∈ magogBox k a, Set.ncard (magogSet (n - 1) k (by omega) b) : ℕ) : ℤ) := by
          push_cast
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [magogB_eq_ncard k hk (n - 1) (by omega) b]
        rw [hsum_cast]
        congr 1
        let proj : (MagogTrapCell n k → ℕ) → (Fin k → ℕ) :=
          fun c i => c ⟨(i.val + 1, n - 1 - i.val), ⟨by omega, by omega, by omega, by omega⟩⟩
        have hproj : ∀ c ∈ magogSet n k (by omega) a, proj c ∈ magogBox k a := by
          intro c hc
          rw [mem_magogBox_iff]
          intro i
          constructor
          · split_ifs with hi
            · have hv := hc.1.2.1 (i.val + 1) (n - 1 - i.val) (by omega) (by omega) (by omega) (by omega)
              have h1 := hc.2 ⟨i.val + 1, hi⟩
              have heq : (⟨(i.val + 1 + 1, n - 1 - i.val), by omega⟩ : MagogTrapCell n k) =
                  ⟨((⟨i.val + 1, hi⟩ : Fin k).val + 1, n - (⟨i.val + 1, hi⟩ : Fin k).val), by omega⟩ := by
                apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
              rw [heq, h1] at hv
              exact hv
            · exact Nat.zero_le _
          · have hh := hc.1.2.2 (i.val + 1) (n - 1 - i.val) (by omega) (by omega) (by omega) (by omega)
            have h2 := hc.2 i
            have heq : (⟨(i.val + 1, n - 1 - i.val + 1), by omega⟩ : MagogTrapCell n k) =
                ⟨(i.val + 1, n - i.val), by omega⟩ := by
              apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
            rw [heq, h2] at hh
            exact hh
        rw [ncard_eq_sum_fiber (finite_magogSet n k (by omega) a) proj (magogBox k a) hproj]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [mem_magogBox_iff] at hb
        refine Set.ncard_congr
          (fun c _ => fun p : MagogTrapCell (n - 1) k =>
            c ⟨p.1, ⟨p.2.1, p.2.2.1, p.2.2.2.1, by have := p.2.2.2.2; omega⟩⟩) ?_ ?_ ?_
        · intro c ⟨hc, hcb⟩
          refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
          · intro p
            exact hc.1.1 ⟨p.1, ⟨p.2.1, p.2.2.1, p.2.2.2.1, by have := p.2.2.2.2; omega⟩⟩
          · intro i j hi hik hj h
            exact hc.1.2.1 i j hi hik hj (by omega)
          · intro i j hi hik hj h
            exact hc.1.2.2 i j hi hik hj (by omega)
          · intro i
            exact congrFun hcb i
        · intro c₁ c₂ ⟨hc₁, _⟩ ⟨hc₂, _⟩ heq
          funext p
          by_cases hle : p.1.1 + p.1.2 ≤ n
          · exact congrFun heq ⟨p.1, ⟨p.2.1, p.2.2.1, p.2.2.2.1, by omega⟩⟩
          · have hsum : p.1.1 + p.1.2 = n + 1 := by have := p.2.2.2.2; omega
            let i : Fin k := ⟨p.1.1 - 1, by have := p.2.1; have := p.2.2.1; omega⟩
            have hp : p = ⟨(i.val + 1, n - i.val), ⟨by omega, by omega, by omega, by omega⟩⟩ := by
              apply Subtype.ext; apply Prod.ext <;> dsimp [i] <;> have := p.2.1 <;> omega
            rw [hp, hc₁.2 i, hc₂.2 i]
        · intro c' hc'
          let c : MagogTrapCell n k → ℕ := fun p =>
            if h : p.1.1 + p.1.2 ≤ n then
              c' ⟨p.1, ⟨p.2.1, p.2.2.1, p.2.2.2.1, by omega⟩⟩
            else
              a ⟨p.1.1 - 1, by have := p.2.1; have := p.2.2.1; omega⟩
          refine ⟨c, ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
          · intro p
            dsimp [c]
            split_ifs with h
            · exact hc'.1.1 ⟨p.1, ⟨p.2.1, p.2.2.1, p.2.2.2.1, by omega⟩⟩
            · have hp1 := p.2.1; have hp2 := p.2.2.1; have hps := p.2.2.2.2
              have h1 := hzero ⟨p.1.1 - 1, by omega⟩
              have h2 := hbound ⟨p.1.1 - 1, by omega⟩
              dsimp at h2
              omega
          · intro i j hi hik hj h
            dsimp [c]
            split_ifs with h1 h2
            · exact hc'.1.2.1 i j hi hik hj (by omega)
            · omega
            · have hsum : i + 1 + j = n + 1 := by omega
              have hj_eq : j = n - 1 - (i - 1) := by omega
              have hbi := (hb ⟨i - 1, by omega⟩).1
              have hi' : (⟨i - 1, by omega⟩ : Fin k).val + 1 < k := by dsimp; omega
              rw [dif_pos hi'] at hbi
              have hcb := hc'.2 ⟨i - 1, by omega⟩
              have hcell : (⟨(i, j), ⟨hi, by omega, hj, by omega⟩⟩ : MagogTrapCell (n - 1) k) =
                  ⟨((⟨i - 1, by omega⟩ : Fin k).val + 1, n - 1 - (⟨i - 1, by omega⟩ : Fin k).val), by omega⟩ := by
                apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
              rw [hcell, hcb]
              have hidx : (⟨i, by omega⟩ : Fin k) = ⟨(⟨i - 1, by omega⟩ : Fin k).val + 1, hi'⟩ := by
                ext; dsimp; omega
              rw [hidx]
              exact hbi
            · omega
          · intro i j hi hik hj h
            dsimp [c]
            split_ifs with h1 h2
            · exact hc'.1.2.2 i j hi hik hj (by omega)
            · have hsum : i + (j + 1) = n + 1 := by omega
              have hbi := (hb ⟨i - 1, by omega⟩).2
              have hcb := hc'.2 ⟨i - 1, by omega⟩
              have hcell : (⟨(i, j), ⟨hi, hik, hj, by omega⟩⟩ : MagogTrapCell (n - 1) k) =
                  ⟨((⟨i - 1, by omega⟩ : Fin k).val + 1, n - 1 - (⟨i - 1, by omega⟩ : Fin k).val), by omega⟩ := by
                apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
              rw [hcell, hcb]
              exact hbi
            · omega
            · omega
          · intro i
            dsimp [c]
            rw [dif_neg (by omega)]
          · funext i
            dsimp [proj, c]
            rw [dif_pos (by omega)]
            exact hc'.2 i
          · funext p
            dsimp [c]
            rw [dif_pos (by have := p.2.2.2.2; omega)]

def prefSet (k l : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun i : Fin k => i.val < l

noncomputable def magogBoxFrom (k l : ℕ) (a : Fin k → ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun i : Fin k =>
    if i.val < l then {a i}
    else Finset.Icc (if hi : i.val + 1 < k then a ⟨i.val + 1, hi⟩ else 0) (a i)

lemma magogB_partial_diff {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hkn : k < n) (l : ℕ) (hl : l ≤ k) :
    ∀ a : Fin k → ℕ,
      a ⟨0, by omega⟩ ≤ n →
      (∀ i : Fin k, i.val < l → 1 ≤ a i) →
      (∀ i : Fin k, (hi : i.val + 1 < k) → i.val < l → a ⟨i.val + 1, hi⟩ ≤ a i) →
      (∀ i : Fin k, (hi : i.val + 1 < k) → a ⟨i.val + 1, hi⟩ ≤ a i + 1) →
      (∑ S ∈ (prefSet k l).powerset, (-1 : ℤ) ^ S.card * magogB k hk n (shiftSub a S)) =
        ∑ b ∈ magogBoxFrom k l a, magogB k hk (n - 1) b := by
  induction l with
  | zero =>
    intro a ha0 _ _ ha_step
    have hp : prefSet k 0 = ∅ := by ext i; simp [prefSet]
    rw [hp, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul]
    have hs : shiftSub a ∅ = a := by funext i; simp [shiftSub]
    have hb : magogBoxFrom k 0 a = magogBox k a := by
      ext b; simp [magogBoxFrom, magogBox]
    rw [hs, hb]
    exact magogB_ekhad hk hkn a ha0 ha_step
  | succ l ih =>
    intro a ha0 ha1 ha_dec ha_step
    let j : Fin k := ⟨l, by omega⟩
    have hj_not : j ∉ prefSet k l := by simp [prefSet, j]
    have hp_eq : prefSet k (l + 1) = insert j (prefSet k l) := by
      ext i
      simp only [prefSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, j]
      omega
    rw [hp_eq, Finset.powerset_insert, Finset.sum_union]
    · have himg :
          ∑ S ∈ (prefSet k l).powerset.image (insert j),
            (-1 : ℤ) ^ S.card * magogB k hk n (shiftSub a S) =
          -(∑ S ∈ (prefSet k l).powerset,
            (-1 : ℤ) ^ S.card * magogB k hk n (shiftSub (Function.update a j (a j - 1)) S)) := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hjS : j ∉ S := fun h => hj_not (Finset.mem_powerset.mp hS h)
          have hcard : (insert j S).card = S.card + 1 := Finset.card_insert_of_notMem hjS
          have hshift : shiftSub a (insert j S) = shiftSub (Function.update a j (a j - 1)) S := by
            funext i
            by_cases hij : i = j
            · subst hij
              simp [shiftSub, hjS]
            · simp [shiftSub, hij]
          rw [hcard, hshift, pow_succ]
          ring
        · intro S₁ hS₁ S₂ hS₂ heq
          have hj₁ : j ∉ S₁ := fun h => hj_not (Finset.mem_powerset.mp hS₁ h)
          have hj₂ : j ∉ S₂ := fun h => hj_not (Finset.mem_powerset.mp hS₂ h)
          have := congrArg (fun T => T.erase j) heq
          simpa [Finset.erase_insert hj₁, Finset.erase_insert hj₂] using this
      rw [himg]
      let a' : Fin k → ℕ := Function.update a j (a j - 1)
      have ha_ih := ih (by omega) a ha0
        (fun i hi => ha1 i (by omega))
        (fun i hi hlt => ha_dec i hi (by omega))
        ha_step
      have ha'_0 : a' ⟨0, by omega⟩ ≤ n := by
        dsimp [a']
        by_cases h0 : (⟨0, by omega⟩ : Fin k) = j
        · rw [h0, Function.update_self]; rw [← h0]; omega
        · rw [Function.update_of_ne h0]; exact ha0
      have ha'_1 : ∀ i : Fin k, i.val < l → 1 ≤ a' i := by
        intro i hi
        have hne : i ≠ j := by intro h; subst h; dsimp [j] at hi; omega
        dsimp [a']; rw [Function.update_of_ne hne]; exact ha1 i (by omega)
      have ha'_dec : ∀ i : Fin k, (hi : i.val + 1 < k) → i.val < l → a' ⟨i.val + 1, hi⟩ ≤ a' i := by
        intro i hi hlt
        have hne : i ≠ j := by intro h; subst h; dsimp [j] at hlt; omega
        dsimp [a']; rw [Function.update_of_ne hne]
        by_cases hne2 : (⟨i.val + 1, hi⟩ : Fin k) = j
        · rw [hne2, Function.update_self]
          have := ha_dec i hi (by omega)
          rw [hne2] at this
          omega
        · rw [Function.update_of_ne hne2]
          exact ha_dec i hi (by omega)
      have ha'_step : ∀ i : Fin k, (hi : i.val + 1 < k) → a' ⟨i.val + 1, hi⟩ ≤ a' i + 1 := by
        intro i hi
        dsimp [a']
        by_cases h1 : i = j
        · subst h1
          have hne : (⟨j.val + 1, hi⟩ : Fin k) ≠ j := by intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [Function.update_self, Function.update_of_ne hne]
          have hdec := ha_dec j hi (by dsimp [j]; omega)
          have hpos := ha1 j (by dsimp [j]; omega)
          omega
        · rw [Function.update_of_ne h1]
          by_cases h2 : (⟨i.val + 1, hi⟩ : Fin k) = j
          · rw [h2, Function.update_self]
            have := ha_step i hi
            rw [h2] at this
            omega
          · rw [Function.update_of_ne h2]
            exact ha_step i hi
      have ha'_ih := ih (by omega) a' ha'_0 ha'_1 ha'_dec ha'_step
      rw [ha_ih, ha'_ih]
      have hsplit : magogBoxFrom k l a = magogBoxFrom k (l + 1) a ∪ magogBoxFrom k l a' := by
        ext b
        simp only [magogBoxFrom, Finset.mem_union, Fintype.mem_piFinset]
        have hpos : 1 ≤ a j := ha1 j (by dsimp [j]; omega)
        have hlo_le : (if hi : j.val + 1 < k then a ⟨j.val + 1, hi⟩ else 0) ≤ a j := by
          split_ifs with hi
          · exact ha_dec j hi (by dsimp [j]; omega)
          · exact Nat.zero_le _
        have ha'_ne : ∀ i : Fin k, i ≠ j → a' i = a i := fun i h => Function.update_of_ne h _ _
        have ha'_lo : ∀ i : Fin k, (hi : i.val + 1 < k) → ¬ i.val < l → i ≠ j →
            a' ⟨i.val + 1, hi⟩ = a ⟨i.val + 1, hi⟩ := by
          intro i hi hge hne
          apply ha'_ne
          intro h
          have := congrArg Fin.val h
          dsimp [j] at this
          omega
        constructor
        · intro hb
          have hbj := hb j
          have hjl : ¬ j.val < l := by dsimp [j]; omega
          rw [if_neg hjl, Finset.mem_Icc] at hbj
          by_cases heq : b j = a j
          · left
            intro i
            by_cases hil : i.val < l
            · have := hb i
              rw [if_pos hil] at this
              rw [if_pos (by omega)]
              exact this
            · by_cases hij : i = j
              · subst hij
                rw [if_pos (by dsimp [j]; omega), Finset.mem_singleton]
                exact heq
              · have hnot : ¬ i.val < l + 1 := by
                  intro h; apply hij; ext; dsimp [j]; omega
                have := hb i
                rw [if_neg hil] at this
                rw [if_neg hnot]
                exact this
          · right
            intro i
            by_cases hil : i.val < l
            · have hne : i ≠ j := by intro h; subst h; dsimp [j] at hil; omega
              have := hb i
              rw [if_pos hil] at this ⊢
              rw [ha'_ne i hne]
              exact this
            · by_cases hij : i = j
              · subst hij
                rw [if_neg hil, Finset.mem_Icc]
                have hlo_eq : (if hi : j.val + 1 < k then a' ⟨j.val + 1, hi⟩ else 0) =
                    (if hi : j.val + 1 < k then a ⟨j.val + 1, hi⟩ else 0) := by
                  split_ifs with hi
                  · apply ha'_ne; intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
                  · rfl
                rw [hlo_eq]
                dsimp [a']; rw [Function.update_self]
                omega
              · have := hb i
                rw [if_neg hil] at this ⊢
                rw [ha'_ne i hij]
                have hlo_eq : (if hi : i.val + 1 < k then a' ⟨i.val + 1, hi⟩ else 0) =
                    (if hi : i.val + 1 < k then a ⟨i.val + 1, hi⟩ else 0) := by
                  split_ifs with hi
                  · exact ha'_lo i hi hil hij
                  · rfl
                rw [hlo_eq]
                exact this
        · rintro (hb | hb)
          · intro i
            by_cases hil : i.val < l
            · have := hb i; rw [if_pos (by omega)] at this; rw [if_pos hil]; exact this
            · by_cases hij : i = j
              · subst hij
                have := hb j
                rw [if_pos (by dsimp [j]; omega), Finset.mem_singleton] at this
                rw [if_neg hil, Finset.mem_Icc, this]
                exact ⟨hlo_le, le_rfl⟩
              · have hnot : ¬ i.val < l + 1 := by
                  intro h; apply hij; ext; dsimp [j]; omega
                have := hb i
                rw [if_neg hnot] at this
                rw [if_neg hil]
                exact this
          · intro i
            by_cases hil : i.val < l
            · have hne : i ≠ j := by intro h; subst h; dsimp [j] at hil; omega
              have := hb i
              rw [if_pos hil, ha'_ne i hne] at this
              rw [if_pos hil]
              exact this
            · by_cases hij : i = j
              · subst hij
                have := hb j
                rw [if_neg hil, Finset.mem_Icc] at this ⊢
                have hlo_eq : (if hi : j.val + 1 < k then a' ⟨j.val + 1, hi⟩ else 0) =
                    (if hi : j.val + 1 < k then a ⟨j.val + 1, hi⟩ else 0) := by
                  split_ifs with hi
                  · apply ha'_ne; intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
                  · rfl
                rw [hlo_eq] at this
                dsimp [a'] at this; rw [Function.update_self] at this
                omega
              · have := hb i
                rw [if_neg hil, ha'_ne i hij] at this
                have hlo_eq : (if hi : i.val + 1 < k then a' ⟨i.val + 1, hi⟩ else 0) =
                    (if hi : i.val + 1 < k then a ⟨i.val + 1, hi⟩ else 0) := by
                  split_ifs with hi
                  · exact ha'_lo i hi hil hij
                  · rfl
                rw [hlo_eq] at this
                rw [if_neg hil]
                exact this
      have hdisj : Disjoint (magogBoxFrom k (l + 1) a) (magogBoxFrom k l a') := by
        rw [Finset.disjoint_left]
        intro b hb1 hb2
        simp only [magogBoxFrom, Fintype.mem_piFinset] at hb1 hb2
        have h1 := hb1 j
        have h2 := hb2 j
        rw [if_pos (by dsimp [j]; omega), Finset.mem_singleton] at h1
        rw [if_neg (by dsimp [j]; omega), Finset.mem_Icc] at h2
        dsimp [a'] at h2; rw [Function.update_self] at h2
        have hpos := ha1 j (by dsimp [j]; omega)
        omega
      rw [hsplit, Finset.sum_union hdisj]
      ring
    · rw [Finset.disjoint_left]
      intro S hS1 hS2
      rw [Finset.mem_image] at hS2
      rcases hS2 with ⟨T, _, rfl⟩
      exact hj_not (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self j T))

theorem prove_claim_24 : claim_24 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk n a hkn ha0 ha1 hadec
    have h := magogB_partial_diff hk hkn k le_rfl a ha0
      (fun i _ => ha1 i)
      (fun i hi _ => hadec i hi)
      (fun i hi => le_trans (hadec i hi) (Nat.le_succ _))
    have hp : prefSet k k = Finset.univ := by
      ext i; simp [prefSet, i.isLt]
    have hbox : magogBoxFrom k k a = {a} := by
      ext b
      simp only [magogBoxFrom, Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro hb; funext i; have := hb i; rw [if_pos i.isLt, Finset.mem_singleton] at this; exact this
      · rintro rfl i; rw [if_pos i.isLt, Finset.mem_singleton]
    rw [hp, Finset.powerset_univ, hbox, Finset.sum_singleton] at h
    exact h
  · intro k hk n a hbar ⟨i, hi, heq⟩
    exact magogB_eq_zero_of_empty hk hbar.2.1
      (magogSet_empty_of_not_antitone hbar.2.1 i hi (by omega))
  · intro k hk n a hbar hz
    exact magogB_eq_zero_of_empty hk hbar.2.1
      (magogSet_empty_of_zero hbar.2.1 ⟨k - 1, by omega⟩ hz)
  · intro k hk n a hbar htop
    exact magogB_eq_zero_of_empty hk hbar.2.1
      (magogSet_empty_of_gt hbar.2.1 ⟨0, by omega⟩ (by dsimp; omega))
  · intro k hk a hbar
    by_cases h1 : a ⟨k - 1, by omega⟩ = 1
    · rw [if_pos h1, mul_one]
      rw [magogB_eq_ncard k (by omega) k le_rfl a,
          magogB_eq_ncard (k - 1) (by omega) k (by omega) _]
      congr 1
      refine Set.ncard_congr
        (fun c _ => fun p : MagogTrapCell k (k - 1) =>
          c ⟨p.1, ⟨p.2.1, by have := p.2.2.1; omega, p.2.2.2.1, p.2.2.2.2⟩⟩) ?_ ?_ ?_
      · intro c hc
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · intro p; exact hc.1.1 ⟨p.1, ⟨p.2.1, by have := p.2.2.1; omega, p.2.2.2.1, p.2.2.2.2⟩⟩
        · intro i j hi hik hj h; exact hc.1.2.1 i j hi (by omega) hj h
        · intro i j hi hik hj h; exact hc.1.2.2 i j hi (by omega) hj h
        · intro i; exact hc.2 ⟨i.val, by omega⟩
      · intro c₁ c₂ hc₁ hc₂ heq
        funext p
        by_cases hle : p.1.1 ≤ k - 1
        · exact congrFun heq ⟨p.1, ⟨p.2.1, hle, p.2.2.2.1, p.2.2.2.2⟩⟩
        · have hp1 : p.1.1 = k := by have := p.2.2.1; omega
          have hp2 : p.1.2 = 1 := by have := p.2.2.2.1; have := p.2.2.2.2; omega
          have hp : p = ⟨((⟨k - 1, by omega⟩ : Fin k).val + 1, k - (⟨k - 1, by omega⟩ : Fin k).val),
              ⟨by omega, by omega, by omega, by omega⟩⟩ := by
            apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
          rw [hp, hc₁.2 ⟨k - 1, by omega⟩, hc₂.2 ⟨k - 1, by omega⟩]
      · intro c' hc'
        let c : MagogTrapCell k k → ℕ := fun p =>
          if h : p.1.1 ≤ k - 1 then c' ⟨p.1, ⟨p.2.1, h, p.2.2.2.1, p.2.2.2.2⟩⟩ else 1
        refine ⟨c, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
        · intro p
          dsimp [c]
          split_ifs with h
          · exact hc'.1.1 ⟨p.1, ⟨p.2.1, h, p.2.2.2.1, p.2.2.2.2⟩⟩
          · exact ⟨le_rfl, p.2.2.2.1⟩
        · intro i j hi hik hj h
          dsimp [c]
          by_cases h1' : i + 1 ≤ k - 1
          · rw [dif_pos h1', dif_pos (by omega)]
            exact hc'.1.2.1 i j hi h1' hj h
          · rw [dif_neg h1', dif_pos (by omega)]
            exact (hc'.1.1 ⟨(i, j), ⟨hi, by omega, hj, by omega⟩⟩).1
        · intro i j hi hik hj h
          dsimp [c]
          have hi' : i ≤ k - 1 := by omega
          rw [dif_pos hi', dif_pos hi']
          exact hc'.1.2.2 i j hi hi' hj h
        · intro i
          dsimp [c]
          by_cases hilt : i.val < k - 1
          · rw [dif_pos (by omega)]
            exact hc'.2 ⟨i.val, by omega⟩
          · rw [dif_neg (by omega)]
            have hi_eq : i = ⟨k - 1, by omega⟩ := by ext; dsimp; omega
            rw [hi_eq, h1]
        · funext p
          dsimp [c]
          rw [dif_pos p.2.2.1]
    · rw [if_neg h1, mul_zero]
      apply magogB_eq_zero_of_empty (by omega) le_rfl
      ext c
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hc
      have hb := hc.1.1 ⟨(k, 1), ⟨by omega, le_rfl, le_rfl, by omega⟩⟩
      have he := hc.2 ⟨k - 1, by omega⟩
      have hcell : (⟨((⟨k - 1, by omega⟩ : Fin k).val + 1, k - (⟨k - 1, by omega⟩ : Fin k).val),
          ⟨by omega, by omega, by omega, by omega⟩⟩ : MagogTrapCell k k) =
          ⟨(k, 1), ⟨by omega, le_rfl, le_rfl, by omega⟩⟩ := by
        apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
      rw [hcell] at he
      dsimp at hb
      omega
  · intro a _
    by_cases h1 : a 0 = 1
    · rw [if_pos h1, magogB_eq_ncard 1 le_rfl 1 le_rfl a]
      have hsing : magogSet 1 1 le_rfl a = {fun _ => 1} := by
        ext c
        simp only [Set.mem_singleton_iff]
        constructor
        · intro hc
          funext p
          have hp2 : p.1.2 = 1 := by have := p.2.1; have := p.2.2.2.1; have := p.2.2.2.2; omega
          have hb := hc.1.1 p
          omega
        · rintro rfl
          refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
          · intro p; exact ⟨le_rfl, p.2.2.2.1⟩
          · intro i j hi hik hj h; omega
          · intro i j hi hik hj h; omega
          · intro i; fin_cases i; exact h1.symm
      rw [hsing, Set.ncard_singleton]; rfl
    · rw [if_neg h1]
      apply magogB_eq_zero_of_empty le_rfl le_rfl
      ext c
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hc
      have hb := hc.1.1 ⟨(1, 1), ⟨le_rfl, le_rfl, le_rfl, by omega⟩⟩
      have he := hc.2 0
      dsimp at hb he
      omega

def IsGogTrapDirect (n k : ℕ) (t : GogTrapCell n k → ℕ) : Prop :=
  (∀ p : GogTrapCell n k, 1 ≤ t p) ∧
  (∀ j : ℕ, (hj : 1 ≤ j) → (hjk : j ≤ k) → (hjn : 1 + j ≤ n + 1) →
    t ⟨(1, j), ⟨le_rfl, hj, hjk, hjn⟩⟩ = j) ∧
  (∀ i j : ℕ, (hi : 1 ≤ i) → (hj : 1 ≤ j) → (hjk : j + 1 ≤ k) → (h : i + (j + 1) ≤ n + 1) →
    t ⟨(i, j), ⟨hi, hj, by omega, by omega⟩⟩ < t ⟨(i, j + 1), ⟨hi, by omega, hjk, h⟩⟩) ∧
  (∀ i j : ℕ, (hi : 1 ≤ i) → (hj : 1 ≤ j) → (hjk : j + 1 ≤ k) → (h : i + (j + 1) ≤ n + 1) →
    t ⟨(i, j), ⟨hi, hj, by omega, by omega⟩⟩ ≤ t ⟨(i + 1, j), ⟨by omega, hj, by omega, by omega⟩⟩ ∧
    t ⟨(i + 1, j), ⟨by omega, hj, by omega, by omega⟩⟩ ≤ t ⟨(i, j + 1), ⟨hi, by omega, hjk, h⟩⟩) ∧
  (∀ i : ℕ, (hi : 1 ≤ i) → (hk : 1 ≤ k) → (h : (i + 1) + k ≤ n + 1) →
    t ⟨(i, k), ⟨hi, hk, le_rfl, by omega⟩⟩ ≤ t ⟨(i + 1, k), ⟨by omega, hk, le_rfl, h⟩⟩) ∧
  (∀ i : ℕ, (hi : 1 ≤ i) → (hk : 1 ≤ k) → (h : i + k ≤ n + 1) →
    t ⟨(i, k), ⟨hi, hk, le_rfl, h⟩⟩ ≤ i + k - 1)

lemma gogTriangle_le_diag {n : ℕ} {a : GogCell n → ℕ} (ha : IsGogTriangle n a) :
    ∀ (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (h : i + j ≤ n + 1),
      a ⟨(i, j), ⟨hi, hj, h⟩⟩ ≤ i + j - 1 := by
  intro i
  induction i with
  | zero => intro _ hi; omega
  | succ i ih =>
    intro j hi hj h
    by_cases hi0 : i = 0
    · subst hi0
      rw [ha.2.1 j hj h]
      omega
    · have h1 := (ha.2.2.2 i j (by omega) hj (by omega)).2
      have h2 := ih (j + 1) (by omega) (by omega) (by omega)
      omega

lemma isGogTrapezoid_iff_direct {n k : ℕ} (t : GogTrapCell n k → ℕ) :
    IsGogTrapezoid n k t ↔ IsGogTrapDirect n k t := by
  constructor
  · rintro ⟨a, ha, hta⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p; rw [hta p]; exact ha.1 _
    · intro j hj hjk hjn; rw [hta]; exact ha.2.1 j hj hjn
    · intro i j hi hj hjk h; rw [hta, hta]; exact ha.2.2.1 i j hi hj h
    · intro i j hi hj hjk h; rw [hta, hta, hta]; exact ha.2.2.2 i j hi hj h
    · intro i hi hk h; rw [hta, hta]; exact (ha.2.2.2 i k hi hk (by omega)).1
    · intro i hi hk h; rw [hta]; exact gogTriangle_le_diag ha i k hi hk h
  · intro ht
    let a : GogCell n → ℕ := fun p =>
      if h : p.1.2 ≤ k then t ⟨p.1, ⟨p.2.1, p.2.2.1, h, p.2.2.2⟩⟩ else p.1.1 + p.1.2 - 1
    refine ⟨a, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro p
      dsimp [a]
      split_ifs with h
      · exact ht.1 _
      · have := p.2.1; have := p.2.2.1; omega
    · intro j hj hjn
      dsimp [a]
      split_ifs with h
      · exact ht.2.1 j hj h hjn
      · omega
    · intro i j hi hj h
      dsimp [a]
      split_ifs with h1 h2
      · exact ht.2.2.1 i j hi hj h2 h
      · have hjk : j = k := by omega
        subst hjk
        have hle := ht.2.2.2.2.2 i hi hj (by omega)
        omega
      · omega
      · omega
    · intro i j hi hj h
      dsimp [a]
      split_ifs with h1 h2
      · exact ht.2.2.2.1 i j hi hj h2 h
      · have hjk : j = k := by omega
        subst hjk
        constructor
        · exact ht.2.2.2.2.1 i hi hj (by omega)
        · have hle := ht.2.2.2.2.2 (i + 1) (by omega) hj (by omega)
          omega
      · omega
      · omega
    · intro p
      dsimp [a]
      rw [dif_pos p.2.2.2.1]

lemma gogTrapDirect_ge_col {n k : ℕ} {t : GogTrapCell n k → ℕ} (ht : IsGogTrapDirect n k t) :
    ∀ (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hjk : j ≤ k) (h : i + j ≤ n + 1),
      j ≤ t ⟨(i, j), ⟨hi, hj, hjk, h⟩⟩ := by
  intro i
  induction i with
  | zero => intro _ hi; omega
  | succ i ih =>
    intro j hi hj hjk h
    by_cases hi0 : i = 0
    · subst hi0
      rw [ht.2.1 j hj hjk h]
    · have hprev := ih j (by omega) hj hjk (by omega)
      by_cases hlt : j < k
      · exact le_trans hprev (ht.2.2.2.1 i j (by omega) hj (by omega) (by omega)).1
      · have hjeq : j = k := by omega
        subst hjeq
        exact le_trans hprev (ht.2.2.2.2.1 i (by omega) hj (by omega))

lemma gogTrapDirect_le_diag {n k : ℕ} {t : GogTrapCell n k → ℕ} (ht : IsGogTrapDirect n k t) :
    ∀ p : GogTrapCell n k, t p ≤ n := by
  intro p
  obtain ⟨a, ha, hta⟩ := (isGogTrapezoid_iff_direct t).mpr ht
  rw [hta p]
  have hle := gogTriangle_le_diag ha p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.2
  exact le_trans hle (by have := p.2.2.2.2; omega)

def gogSet (n k : ℕ) (hkn : k ≤ n) (a : Fin k → ℕ) : Set (GogTrapCell n k → ℕ) :=
  {t : GogTrapCell n k → ℕ |
    IsGogTrapezoid n k t ∧
    ∀ i : Fin k, t ⟨(n - k + i.val + 1, k - i.val),
      ⟨by omega, by omega, by omega, by omega⟩⟩ = a i}

lemma gogM_eq_ncard (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (hkn : k ≤ n) (a : Fin k → ℕ) :
    gogM k hk n a = (Set.ncard (gogSet n k hkn a) : ℤ) := by
  simp [gogM, gogSet, hkn]

lemma finite_gogTrapCell (n k : ℕ) : Finite (GogTrapCell n k) := by
  refine Finite.of_injective
    (fun p : GogTrapCell n k =>
      ((⟨p.1.1, by have := p.2.2.2.2; omega⟩ : Fin (n + 2)),
       (⟨p.1.2, by have := p.2.2.2.2; omega⟩ : Fin (n + 2)))) ?_
  intro p q h
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun x => x.1.val) h
  · exact congrArg (fun x => x.2.val) h

lemma finite_gogSet (n k : ℕ) (hkn : k ≤ n) (a : Fin k → ℕ) :
    (gogSet n k hkn a).Finite := by
  have : Finite (GogTrapCell n k) := finite_gogTrapCell n k
  letI : Fintype (GogTrapCell n k) := Fintype.ofFinite _
  refine (Fintype.piFinset fun _ : GogTrapCell n k => Finset.Icc 1 n).finite_toSet.subset ?_
  intro t ht
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
  intro p
  have hd := (isGogTrapezoid_iff_direct t).mp ht.1
  exact ⟨hd.1 p, gogTrapDirect_le_diag hd p⟩

lemma mem_gogTildeT_iff {k n : ℕ} {a b : Fin k → ℕ} :
    b ∈ gogTildeT k n a ↔
    (∀ h0 : 0 < k, b ⟨0, h0⟩ ≤ n - 1) ∧
    (∀ i : Fin k, (hi : i.val + 1 < k) → b ⟨i.val + 1, hi⟩ ≤ b i) ∧
    (∀ i : Fin k, k - i.val ≤ b i ∧ b i ≤ a i) := by
  simp only [gogTildeT, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro ⟨h0, hdec, hbound⟩
    refine ⟨?_, h0, hdec, hbound⟩
    intro i
    have h0lt : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have h1 : 1 ≤ b i := by have := (hbound i).1; omega
    have hle : b i ≤ b ⟨0, h0lt⟩ := by
      have hwalk : ∀ d : ℕ, (hd : d < k) → b ⟨d, hd⟩ ≤ b ⟨0, h0lt⟩ := by
        intro d
        induction d with
        | zero => intro _; exact le_rfl
        | succ d ih =>
          intro hd
          exact le_trans (hdec ⟨d, by omega⟩ hd) (ih (by omega))
      exact hwalk i.val i.isLt
    have htop := h0 h0lt
    omega

lemma gogM_howard {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hkn : k < n) {a : Fin k → ℕ}
    (ha : InGog k n a) :
    gogM k hk n a = ∑ b ∈ gogTildeT k n (gogRhsVec a), gogM k hk (n - 1) b := by
  rw [gogM_eq_ncard k hk n (by omega) a]
  have hsum_cast : (∑ b ∈ gogTildeT k n (gogRhsVec a), gogM k hk (n - 1) b) =
      ((∑ b ∈ gogTildeT k n (gogRhsVec a), Set.ncard (gogSet (n - 1) k (by omega) b) : ℕ) : ℤ) := by
    push_cast
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [gogM_eq_ncard k hk (n - 1) (by omega) b]
  rw [hsum_cast]
  congr 1
  let proj : (GogTrapCell n k → ℕ) → (Fin k → ℕ) :=
    fun t i => t ⟨(n - k + i.val, k - i.val), ⟨by omega, by omega, by omega, by omega⟩⟩
  have hproj : ∀ t ∈ gogSet n k (by omega) a, proj t ∈ gogTildeT k n (gogRhsVec a) := by
    intro t ht
    have hd := (isGogTrapezoid_iff_direct t).mp ht.1
    rw [mem_gogTildeT_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      dsimp [proj]
      have h1 := hd.2.2.2.2.2 (n - k) (by omega) hk (by omega)
      omega
    · intro i hi
      dsimp [proj]
      have h1 := (hd.2.2.2.1 (n - k + i.val) (k - i.val - 1) (by omega) (by omega) (by omega) (by omega)).2
      have hc1 : (⟨(n - k + i.val + 1, k - i.val - 1), by omega⟩ : GogTrapCell n k) =
          ⟨(n - k + (i.val + 1), k - (i.val + 1)), by omega⟩ := by
        apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
      have hc2 : (⟨(n - k + i.val, k - i.val - 1 + 1), by omega⟩ : GogTrapCell n k) =
          ⟨(n - k + i.val, k - i.val), by omega⟩ := by
        apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
      rw [hc1, hc2] at h1
      exact h1
    · intro i
      constructor
      · exact gogTrapDirect_ge_col hd (n - k + i.val) (k - i.val) (by omega) (by omega) (by omega) (by omega)
      · dsimp [proj, gogRhsVec]
        split_ifs with hi0
        · have hv := hd.2.2.2.2.1 (n - k) (by omega) hk (by omega)
          have ha0 := ht.2 i
          have hc1 : (⟨(n - k + i.val, k - i.val), by omega⟩ : GogTrapCell n k) =
              ⟨(n - k, k), by omega⟩ := by
            apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
          have hc2 : (⟨(n - k + 1, k), by omega⟩ : GogTrapCell n k) =
              ⟨(n - k + i.val + 1, k - i.val), by omega⟩ := by
            apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
          rw [hc1]; rw [hc2, ha0] at hv; exact hv
        · rw [le_min_iff]
          constructor
          · have hh := hd.2.2.1 (n - k + i.val) (k - i.val) (by omega) (by omega) (by omega) (by omega)
            have hap := ht.2 ⟨i.val - 1, by omega⟩
            have hc2 : (⟨(n - k + i.val, k - i.val + 1), by omega⟩ : GogTrapCell n k) =
                ⟨(n - k + (⟨i.val - 1, by omega⟩ : Fin k).val + 1,
                  k - (⟨i.val - 1, by omega⟩ : Fin k).val), by omega⟩ := by
              apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
            rw [hc2, hap] at hh
            omega
          · have hv := (hd.2.2.2.1 (n - k + i.val) (k - i.val) (by omega) (by omega) (by omega) (by omega)).1
            rw [ht.2 i] at hv
            exact hv
  rw [ncard_eq_sum_fiber (finite_gogSet n k (by omega) a) proj (gogTildeT k n (gogRhsVec a)) hproj]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [mem_gogTildeT_iff] at hb
  refine Set.ncard_congr
    (fun t _ => fun p : GogTrapCell (n - 1) k =>
      t ⟨p.1, ⟨p.2.1, p.2.2.1, p.2.2.2.1, by have := p.2.2.2.2; omega⟩⟩) ?_ ?_ ?_
  · intro t ⟨ht, htb⟩
    have hd := (isGogTrapezoid_iff_direct t).mp ht.1
    refine ⟨(isGogTrapezoid_iff_direct _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro p; exact hd.1 _
    · intro j hj hjk hjn; exact hd.2.1 j hj hjk (by omega)
    · intro i j hi hj hjk h; exact hd.2.2.1 i j hi hj hjk (by omega)
    · intro i j hi hj hjk h; exact hd.2.2.2.1 i j hi hj hjk (by omega)
    · intro i hi hk' h; exact hd.2.2.2.2.1 i hi hk' (by omega)
    · intro i hi hk' h; exact hd.2.2.2.2.2 i hi hk' (by omega)
    · intro i
      dsimp only
      have hbi := congrFun htb i
      dsimp [proj] at hbi
      have hcell : (⟨(n - 1 - k + i.val + 1, k - i.val), by omega⟩ : GogTrapCell n k) =
          ⟨(n - k + i.val, k - i.val), by omega⟩ := by
        apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
      rw [hcell]
      exact hbi
  · intro t₁ t₂ ⟨ht₁, _⟩ ⟨ht₂, _⟩ heq
    funext p
    by_cases hle : p.1.1 + p.1.2 ≤ n
    · exact congrFun heq ⟨p.1, ⟨p.2.1, p.2.2.1, p.2.2.2.1, by omega⟩⟩
    · let i : Fin k := ⟨k - p.1.2, by have := p.2.2.1; have := p.2.2.2.1; omega⟩
      have hp : p = ⟨(n - k + i.val + 1, k - i.val), ⟨by omega, by omega, by omega, by omega⟩⟩ := by
        apply Subtype.ext; apply Prod.ext <;> dsimp [i] <;>
          have := p.2.2.1 <;> have := p.2.2.2.1 <;> have := p.2.2.2.2 <;> omega
      rw [hp, ht₁.2 i, ht₂.2 i]
  · intro t' ht'
    have hd' := (isGogTrapezoid_iff_direct t').mp ht'.1
    let t : GogTrapCell n k → ℕ := fun p =>
      if h : p.1.1 + p.1.2 ≤ n then
        t' ⟨p.1, ⟨p.2.1, p.2.2.1, p.2.2.2.1, by omega⟩⟩
      else
        a ⟨k - p.1.2, by have := p.2.2.1; have := p.2.2.2.1; omega⟩
    refine ⟨t, ⟨⟨(isGogTrapezoid_iff_direct t).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro p
      dsimp [t]
      split_ifs with h
      · exact hd'.1 _
      · have hlb := ha.2.2.2.2 ⟨k - p.1.2, by have := p.2.2.1; have := p.2.2.2.1; omega⟩
        dsimp at hlb
        have := p.2.2.1; have := p.2.2.2.1
        omega
    · intro j hj hjk hjn
      dsimp [t]
      rw [dif_pos (by omega)]
      exact hd'.2.1 j hj hjk (by omega)
    · intro i j hi hj hjk h
      dsimp [t]
      split_ifs with h1 h2
      · exact hd'.2.2.1 i j hi hj hjk (by omega)
      · have hsum : i + (j + 1) = n + 1 := by omega
        let idx : Fin k := ⟨k - j, by omega⟩
        have htb := ht'.2 idx
        have hcell : (⟨(i, j), ⟨hi, hj, by omega, by omega⟩⟩ : GogTrapCell (n - 1) k) =
            ⟨(n - 1 - k + idx.val + 1, k - idx.val), by omega⟩ := by
          apply Subtype.ext; apply Prod.ext <;> dsimp [idx] <;> omega
        rw [hcell, htb]
        have hbi := (hb.2.2 idx).2
        dsimp [gogRhsVec, idx] at hbi
        rw [if_neg (by omega), le_min_iff] at hbi
        have hprev_eq : (⟨k - j - 1, by omega⟩ : Fin k) = ⟨k - (j + 1), by omega⟩ := by
          ext; dsimp; omega
        rw [hprev_eq] at hbi
        have hpos := ha.2.2.2.2 ⟨k - (j + 1), by omega⟩
        dsimp at hpos
        have hbi1 := hbi.1
        change b ⟨k - j, by omega⟩ < a ⟨k - (j + 1), by omega⟩
        omega
      · omega
      · omega
    · intro i j hi hj hjk h
      dsimp [t]
      by_cases hle : i + (j + 1) ≤ n
      · rw [dif_pos (by omega), dif_pos (by omega), dif_pos hle]
        exact hd'.2.2.2.1 i j hi hj hjk (by omega)
      · have hsum : i + (j + 1) = n + 1 := by omega
        rw [dif_pos (by omega), dif_neg (by omega), dif_neg (by omega)]
        let idx : Fin k := ⟨k - j, by omega⟩
        have htb := ht'.2 idx
        have hcell : (⟨(i, j), ⟨hi, hj, by omega, by omega⟩⟩ : GogTrapCell (n - 1) k) =
            ⟨(n - 1 - k + idx.val + 1, k - idx.val), by omega⟩ := by
          apply Subtype.ext; apply Prod.ext <;> dsimp [idx] <;> omega
        rw [hcell, htb]
        constructor
        · have hbi := (hb.2.2 idx).2
          dsimp [gogRhsVec, idx] at hbi
          rw [if_neg (by omega), le_min_iff] at hbi
          exact hbi.2
        · have hdec := ha.2.2.2.1 ⟨k - (j + 1), by omega⟩ (by dsimp; omega)
          have hidx : (⟨(⟨k - (j + 1), by omega⟩ : Fin k).val + 1, by dsimp; omega⟩ : Fin k) =
              ⟨k - j, by omega⟩ := by ext; dsimp; omega
          rw [hidx] at hdec
          exact hdec
    · intro i hi hk' h
      dsimp [t]
      split_ifs with h1 h2
      · exact hd'.2.2.2.2.1 i hi hk' (by omega)
      · have hsum : (i + 1) + k = n + 1 := by omega
        have htb := ht'.2 ⟨0, by omega⟩
        dsimp at htb
        have hcell : (⟨(i, k), ⟨hi, hk', le_rfl, by omega⟩⟩ : GogTrapCell (n - 1) k) =
            ⟨(n - 1 - k + 1, k), by omega⟩ := by
          apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
        rw [hcell, htb]
        have hbi := (hb.2.2 ⟨0, by omega⟩).2
        dsimp [gogRhsVec] at hbi
        have h0 : (⟨k - k, by omega⟩ : Fin k) = ⟨0, by omega⟩ := by ext; dsimp; omega
        rw [h0]
        exact hbi
      · omega
      · omega
    · intro i hi hk' h
      dsimp [t]
      split_ifs with h1
      · exact hd'.2.2.2.2.2 i hi hk' (by omega)
      · have hsum : i + k = n + 1 := by omega
        have h0 : (⟨k - k, by omega⟩ : Fin k) = ⟨0, by omega⟩ := by ext; dsimp; omega
        rw [h0]
        have htop := ha.2.2.1 (by omega)
        omega
    · intro i
      dsimp [t]
      rw [dif_neg (by omega)]
      congr 1; ext; dsimp; omega
    · funext i
      dsimp [proj, t]
      rw [dif_pos (by omega)]
      have hcell : (⟨(n - k + i.val, k - i.val), by omega⟩ : GogTrapCell (n - 1) k) =
          ⟨(n - 1 - k + i.val + 1, k - i.val), by omega⟩ := by
        apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
      rw [hcell]
      exact ht'.2 i
    · funext p
      dsimp [t]
      rw [dif_pos (by have := p.2.2.2.2; omega)]

lemma gogM_howard_diag {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : InGog k k a) :
    gogM k (by omega) k a =
      gogM (k - 1) (by omega) k (fun i : Fin (k - 1) => a ⟨i.val + 1, by omega⟩) := by
  have ha0 : a ⟨0, by omega⟩ = k := by
    have h1 := ha.2.2.1 (by omega)
    have h2 := ha.2.2.2.2 ⟨0, by omega⟩
    dsimp at h2
    omega
  rw [gogM_eq_ncard k (by omega) k le_rfl a,
      gogM_eq_ncard (k - 1) (by omega) k (by omega) _]
  congr 1
  refine Set.ncard_congr
    (fun t _ => fun p : GogTrapCell k (k - 1) =>
      t ⟨p.1, ⟨p.2.1, p.2.2.1, by have := p.2.2.2.1; omega, p.2.2.2.2⟩⟩) ?_ ?_ ?_
  · intro t ht
    have hd := (isGogTrapezoid_iff_direct t).mp ht.1
    refine ⟨(isGogTrapezoid_iff_direct _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro p; exact hd.1 _
    · intro j hj hjk hjn; exact hd.2.1 j hj (by omega) hjn
    · intro i j hi hj hjk h; exact hd.2.2.1 i j hi hj (by omega) h
    · intro i j hi hj hjk h; exact hd.2.2.2.1 i j hi hj (by omega) h
    · intro i hi hk' h; exact (hd.2.2.2.1 i (k - 1) hi hk' (by omega) (by omega)).1
    · intro i hi hk' h
      dsimp only
      obtain ⟨g, hg, htg⟩ := ht.1
      rw [htg]
      exact gogTriangle_le_diag hg i (k - 1) hi hk' h
    · intro i
      dsimp only
      have hi_eq := ht.2 ⟨i.val + 1, by omega⟩
      have hcell : (⟨(k - (k - 1) + i.val + 1, k - 1 - i.val), by omega⟩ : GogTrapCell k k) =
          ⟨(k - k + (⟨i.val + 1, by omega⟩ : Fin k).val + 1,
            k - (⟨i.val + 1, by omega⟩ : Fin k).val), by omega⟩ := by
        apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
      rw [hcell]
      exact hi_eq
  · intro t₁ t₂ ht₁ ht₂ heq
    funext p
    by_cases hle : p.1.2 ≤ k - 1
    · exact congrFun heq ⟨p.1, ⟨p.2.1, p.2.2.1, hle, p.2.2.2.2⟩⟩
    · have hp2 : p.1.2 = k := by have := p.2.2.2.1; omega
      have hp1 : p.1.1 = 1 := by have := p.2.1; have := p.2.2.2.2; omega
      have hd₁ := (isGogTrapezoid_iff_direct t₁).mp ht₁.1
      have hd₂ := (isGogTrapezoid_iff_direct t₂).mp ht₂.1
      have hp : p = ⟨(1, k), ⟨le_rfl, by omega, le_rfl, by omega⟩⟩ := by
        apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
      rw [hp, hd₁.2.1 k (by omega) le_rfl (by omega), hd₂.2.1 k (by omega) le_rfl (by omega)]
  · intro t' ht'
    have hd' := (isGogTrapezoid_iff_direct t').mp ht'.1
    let t : GogTrapCell k k → ℕ := fun p =>
      if h : p.1.2 ≤ k - 1 then t' ⟨p.1, ⟨p.2.1, p.2.2.1, h, p.2.2.2.2⟩⟩ else k
    refine ⟨t, ⟨(isGogTrapezoid_iff_direct t).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro p
      dsimp [t]
      split_ifs with h
      · exact hd'.1 _
      · omega
    · intro j hj hjk hjn
      dsimp [t]
      split_ifs with h
      · exact hd'.2.1 j hj h hjn
      · omega
    · intro i j hi hj hjk h
      dsimp [t]
      split_ifs with h1 h2
      · exact hd'.2.2.1 i j hi hj h2 h
      · have hi1 : i = 1 := by omega
        have hjk' : j = k - 1 := by omega
        subst hi1; subst hjk'
        rw [hd'.2.1 (k - 1) (by omega) le_rfl (by omega)]
        omega
      · omega
      · omega
    · intro i j hi hj hjk h
      dsimp [t]
      split_ifs with h1 h2
      · exact hd'.2.2.2.1 i j hi hj h2 h
      · have hi1 : i = 1 := by omega
        have hjk' : j = k - 1 := by omega
        subst hi1; subst hjk'
        constructor
        · exact hd'.2.2.2.2.1 1 le_rfl (by omega) (by omega)
        · exact le_trans (hd'.2.2.2.2.2 2 (by omega) (by omega) (by omega)) (by omega)
      · omega
      · omega
    · intro i hi hk' h; omega
    · intro i hi hk' h
      dsimp [t]
      rw [dif_neg (by omega)]
      omega
    · intro i
      dsimp [t]
      by_cases hi0 : i.val = 0
      · rw [dif_neg (by omega)]
        have hi_eq : i = ⟨0, by omega⟩ := by ext; exact hi0
        rw [hi_eq, ha0]
      · rw [dif_pos (by omega)]
        have ht'i := ht'.2 ⟨i.val - 1, by omega⟩
        have hcell : (⟨(k - k + i.val + 1, k - i.val), by omega⟩ : GogTrapCell k (k - 1)) =
            ⟨(k - (k - 1) + (⟨i.val - 1, by omega⟩ : Fin (k - 1)).val + 1,
              k - 1 - (⟨i.val - 1, by omega⟩ : Fin (k - 1)).val), by omega⟩ := by
          apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
        rw [hcell, ht'i]
        dsimp only
        congr 1; ext; dsimp; omega
    · funext p
      dsimp [t]
      rw [dif_pos p.2.2.2.1]

lemma gogMtilde_eq_sum {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hkn : k < n) (a : Fin k → ℕ)
    (ha : InGog k n a) :
    gogMtilde k hk n a = ∑ b ∈ gogTildeT k n a, gogM k hk (n - 1) b := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      simp only [gogMtilde, if_pos ha, if_pos hkn]
    | succ k'' =>
      simp only [gogMtilde, if_pos ha, if_pos hkn]

lemma gogMtilde_eq_zero_of_not_inGog {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (a : Fin k → ℕ)
    (hna : ¬ InGog k n a) :
    gogMtilde k hk n a = 0 := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero => simp [gogMtilde, hna]
    | succ k'' => simp [gogMtilde, hna]

lemma gogMtilde_diag_eq {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℕ) (ha : InGog k k a) :
    gogMtilde k (by omega) k a =
      gogMtilde (k - 1) (by omega) k (fun i : Fin (k - 1) => a ⟨i.val + 1, by omega⟩) := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero => omega
    | succ k'' =>
      simp [gogMtilde, ha]

lemma inGog_gogRhsVec {k n : ℕ} {a : Fin k → ℕ} (ha : InGog k n a) :
    InGog k n (gogRhsVec a) := by
  refine ⟨ha.1, ha.2.1, ?_, ?_, ?_⟩
  · intro h0; dsimp [gogRhsVec]; exact ha.2.2.1 h0
  · intro i hi
    dsimp [gogRhsVec]
    split_ifs with h0
    · rw [min_le_iff]; right; exact ha.2.2.2.1 i hi
    · rw [le_min_iff]
      constructor
      · rw [min_le_iff]
        left
        have h1 := ha.2.2.2.1 ⟨i.val - 1, by omega⟩ (by dsimp; omega)
        have heq : (⟨(⟨i.val - 1, by omega⟩ : Fin k).val + 1, by dsimp; omega⟩ : Fin k) = i := by
          ext; dsimp; omega
        rw [heq] at h1
        have hpos := ha.2.2.2.2 i
        have hprev := ha.2.2.2.2 ⟨i.val - 1, by omega⟩
        dsimp at hprev
        omega
      · rw [min_le_iff]; right; exact ha.2.2.2.1 i hi
  · intro i
    dsimp [gogRhsVec]
    split_ifs with h0
    · exact ha.2.2.2.2 i
    · rw [le_min_iff]
      constructor
      · have hprev := ha.2.2.2.2 ⟨i.val - 1, by omega⟩
        dsimp at hprev
        omega
      · exact ha.2.2.2.2 i

lemma gogMtilde_shiftSub_eq_sum {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hkn : k < n)
    {a : Fin k → ℕ} (ha : InGog k n a) {S : Finset (Fin k)} (hS : S ⊆ gogStrictDrops a) :
    gogMtilde k hk n (shiftSub a S) = ∑ b ∈ gogTildeT k n (shiftSub a S), gogM k hk (n - 1) b := by
  by_cases hin : InGog k n (shiftSub a S)
  · exact gogMtilde_eq_sum hk hkn (shiftSub a S) hin
  · rw [gogMtilde_eq_zero_of_not_inGog hk (shiftSub a S) hin]
    have hdec : ∀ i : Fin k, (hi : i.val + 1 < k) →
        shiftSub a S ⟨i.val + 1, hi⟩ ≤ shiftSub a S i := by
      intro i hi
      dsimp [shiftSub]
      split_ifs with h1 h2 h2
      · have := ha.2.2.2.1 i hi; omega
      · have := ha.2.2.2.1 i hi; omega
      · have hdrop := hS h2
        simp only [gogStrictDrops, Finset.mem_filter, Finset.mem_univ, true_and, dif_pos hi] at hdrop
        omega
      · exact ha.2.2.2.1 i hi
    have htop : ∀ h0 : 0 < k, shiftSub a S ⟨0, h0⟩ ≤ n := by
      intro h0
      have := ha.2.2.1 h0
      dsimp [shiftSub]
      split_ifs <;> omega
    have hviol : ∃ i : Fin k, shiftSub a S i < k - i.val := by
      by_contra hall
      push_neg at hall
      exact hin ⟨ha.1, ha.2.1, htop, hdec, hall⟩
    rcases hviol with ⟨i, hlt⟩
    have hempty : gogTildeT k n (shiftSub a S) = ∅ := by
      ext b
      simp only [mem_gogTildeT_iff, Finset.notMem_empty, iff_false]
      intro hb
      have := hb.2.2 i
      omega
    rw [hempty, Finset.sum_empty]

lemma eq_of_eq_on_strictDrops {k : ℕ} {a b : Fin k → ℕ}
    (ha_pos : ∀ i : Fin k, 1 ≤ a i)
    (hb_dec : ∀ i : Fin k, (hi : i.val + 1 < k) → b ⟨i.val + 1, hi⟩ ≤ b i)
    (hb_le : ∀ i : Fin k, b i ≤ a i)
    (hdrop : ∀ i ∈ gogStrictDrops a, b i = a i) :
    b = a := by
  funext i
  suffices ∀ d : ℕ, (hd : d < k) → b ⟨k - 1 - d, by omega⟩ = a ⟨k - 1 - d, by omega⟩ by
    have h := this (k - 1 - i.val) (by omega)
    have heq : (⟨k - 1 - (k - 1 - i.val), by omega⟩ : Fin k) = i := by ext; dsimp; omega
    rw [heq] at h
    exact h
  intro d
  induction d with
  | zero =>
    intro hd
    apply hdrop
    simp only [gogStrictDrops, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [dif_neg (by dsimp; omega)]
    have := ha_pos ⟨k - 1 - 0, by omega⟩
    omega
  | succ d ih =>
    intro hd
    let idx : Fin k := ⟨k - 1 - (d + 1), by omega⟩
    have hi_lt : idx.val + 1 < k := by dsimp [idx]; omega
    by_cases hlt : a ⟨idx.val + 1, hi_lt⟩ < a idx
    · apply hdrop
      simp only [gogStrictDrops, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [dif_pos (by omega)]
      exact hlt
    · have hnext : (⟨idx.val + 1, hi_lt⟩ : Fin k) = ⟨k - 1 - d, by omega⟩ := by
        ext; dsimp [idx]; omega
      have hih := ih (by omega)
      have hbd := hb_dec idx hi_lt
      have hble := hb_le idx
      rw [hnext, hih] at hbd
      rw [hnext] at hlt
      change b idx = a idx
      omega

theorem prove_claim_25 : claim_25 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk n a hkn ha
    have hstep1 :
        (∑ S ∈ (gogStrictDrops a).powerset, (-1 : ℤ) ^ S.card * gogMtilde k hk n (shiftSub a S)) =
        ∑ S ∈ (gogStrictDrops a).powerset,
          ∑ b ∈ gogTildeT k n (shiftSub a S), (-1 : ℤ) ^ S.card * gogM k hk (n - 1) b := by
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [gogMtilde_shiftSub_eq_sum hk hkn ha (Finset.mem_powerset.mp hS), Finset.mul_sum]
    rw [hstep1]
    have hsub : ∀ S ∈ (gogStrictDrops a).powerset, gogTildeT k n (shiftSub a S) ⊆ gogTildeT k n a := by
      intro S _ b hb
      rw [mem_gogTildeT_iff] at hb ⊢
      refine ⟨hb.1, hb.2.1, fun i => ⟨(hb.2.2 i).1, le_trans (hb.2.2 i).2 ?_⟩⟩
      dsimp [shiftSub]; split_ifs <;> omega
    have hrewrite :
        (∑ S ∈ (gogStrictDrops a).powerset,
          ∑ b ∈ gogTildeT k n (shiftSub a S), (-1 : ℤ) ^ S.card * gogM k hk (n - 1) b) =
        ∑ S ∈ (gogStrictDrops a).powerset,
          ∑ b ∈ gogTildeT k n a,
            if b ∈ gogTildeT k n (shiftSub a S) then (-1 : ℤ) ^ S.card * gogM k hk (n - 1) b else 0 := by
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext b
      simp only [Finset.mem_filter]
      exact ⟨fun hb => ⟨hsub S hS hb, hb⟩, fun h => h.2⟩
    rw [hrewrite, Finset.sum_comm]
    have hinner : ∀ b ∈ gogTildeT k n a,
        (∑ S ∈ (gogStrictDrops a).powerset,
          if b ∈ gogTildeT k n (shiftSub a S) then (-1 : ℤ) ^ S.card * gogM k hk (n - 1) b else 0) =
        if b = a then gogM k hk (n - 1) b else 0 := by
      intro b hb
      have hb' := mem_gogTildeT_iff.mp hb
      let diff : Finset (Fin k) := (gogStrictDrops a).filter fun i => b i ≠ a i
      have hcond : ∀ S ∈ (gogStrictDrops a).powerset,
          (b ∈ gogTildeT k n (shiftSub a S)) ↔ S ∈ diff.powerset := by
        intro S hS
        have hSD := Finset.mem_powerset.mp hS
        rw [mem_gogTildeT_iff, Finset.mem_powerset]
        constructor
        · intro h1 i hiS
          simp only [diff, Finset.mem_filter]
          refine ⟨hSD hiS, ?_⟩
          have h2 := (h1.2.2 i).2
          dsimp [shiftSub] at h2
          rw [if_pos hiS] at h2
          have hpos := ha.2.2.2.2 i
          omega
        · intro h1
          refine ⟨hb'.1, hb'.2.1, fun i => ⟨(hb'.2.2 i).1, ?_⟩⟩
          dsimp [shiftSub]
          split_ifs with hiS
          · have hne : b i ≠ a i := (Finset.mem_filter.mp (h1 hiS)).2
            have hle := (hb'.2.2 i).2
            omega
          · exact (hb'.2.2 i).2
      have hsum_eq :
          (∑ S ∈ (gogStrictDrops a).powerset,
            if b ∈ gogTildeT k n (shiftSub a S) then (-1 : ℤ) ^ S.card * gogM k hk (n - 1) b else 0) =
          (∑ S ∈ diff.powerset, (-1 : ℤ) ^ S.card) * gogM k hk (n - 1) b := by
        rw [Finset.sum_mul]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨hS, hmem⟩
          exact Finset.mem_powerset.mp ((hcond S (Finset.mem_powerset.mpr hS)).mp hmem)
        · intro hS
          have hSD : S ⊆ gogStrictDrops a := subset_trans hS (Finset.filter_subset _ _)
          exact ⟨hSD, (hcond S (Finset.mem_powerset.mpr hSD)).mpr (Finset.mem_powerset.mpr hS)⟩
      rw [hsum_eq]
      by_cases hdiff : diff = ∅
      · have hba : b = a := eq_of_eq_on_strictDrops
          (fun i => by have := ha.2.2.2.2 i; omega)
          hb'.2.1
          (fun i => (hb'.2.2 i).2)
          (fun i hi => by
            by_contra hne
            have : i ∈ diff := Finset.mem_filter.mpr ⟨hi, hne⟩
            rw [hdiff] at this
            exact Finset.notMem_empty i this)
        rw [hdiff, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero,
            one_mul, if_pos hba]
      · have hba : b ≠ a := by
          intro heq
          apply hdiff
          ext i
          simp [diff, heq]
        rw [if_neg hba]
        have hzero : (∑ S ∈ diff.powerset, (-1 : ℤ) ^ S.card) = 0 := by
          have hpow : (∑ S ∈ diff.powerset, (-1 : ℤ) ^ S.card) = if diff = ∅ then 1 else 0 :=
            Finset.sum_powerset_neg_one_pow_card
          rw [if_neg hdiff] at hpow
          exact hpow
        rw [hzero, zero_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    by_cases ha_top : a ⟨0, by omega⟩ = n
    · have hnot : a ∉ gogTildeT k n a := by
        rw [mem_gogTildeT_iff]
        intro h
        have := h.1 (by omega)
        omega
      rw [if_neg hnot]
      symm
      apply gogMtilde_eq_zero_of_not_inGog hk
      intro hin
      have h0 := hin.2.2.1 (by omega)
      dsimp [gogRhsVec] at h0
      omega
    · have ha_lt : a ⟨0, by omega⟩ ≤ n - 1 := by
        have := ha.2.2.1 (by omega)
        omega
      have ha_in_tilde : a ∈ gogTildeT k n a := by
        rw [mem_gogTildeT_iff]
        exact ⟨fun _ => ha_lt, ha.2.2.2.1, fun i => ⟨ha.2.2.2.2 i, le_rfl⟩⟩
      rw [if_pos ha_in_tilde]
      have ha_prev : InGog k (n - 1) a :=
        ⟨ha.1, by omega, fun _ => ha_lt, ha.2.2.2.1, ha.2.2.2.2⟩
      by_cases hkn1 : k < n - 1
      · rw [gogM_howard hk hkn1 ha_prev]
        rw [gogMtilde_eq_sum hk hkn1 (gogRhsVec a) (inGog_gogRhsVec ha_prev)]
      · have hneq : n - 1 = k := by omega
        rw [hneq] at ha_prev ⊢
        by_cases hk1 : k = 1
        · subst hk1
          have ha0 : a 0 = 1 := by
            have h1 := ha_prev.2.2.1 (by omega)
            have h2 := ha_prev.2.2.2.2 0
            have h0eq : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
            rw [h0eq] at h1
            dsimp at h2; omega
          have hsing : gogSet 1 1 le_rfl a = {fun _ => 1} := by
            ext t
            simp only [Set.mem_singleton_iff]
            constructor
            · intro ht
              have hd := (isGogTrapezoid_iff_direct t).mp ht.1
              funext p
              have hp1 : p.1.1 = 1 := by have := p.2.1; have := p.2.2.1; have := p.2.2.2.2; omega
              have hp2 : p.1.2 = 1 := by have := p.2.1; have := p.2.2.1; have := p.2.2.2.2; omega
              have hp : p = ⟨(1, 1), ⟨le_rfl, le_rfl, le_rfl, by omega⟩⟩ := by
                apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
              rw [hp, hd.2.1 1 le_rfl le_rfl (by omega)]
            · rintro rfl
              refine ⟨(isGogTrapezoid_iff_direct _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
              · intro _; exact le_rfl
              · intro j hj hjk _; dsimp; omega
              · intro i j hi hj hjk _; omega
              · intro i j hi hj hjk _; omega
              · intro i hi hk' h; omega
              · intro i hi hk' h; dsimp; omega
              · intro i; fin_cases i; exact ha0.symm
          rw [gogM_eq_ncard 1 le_rfl 1 le_rfl a, hsing, Set.ncard_singleton]
          have hrg : InGog 1 1 (gogRhsVec a) := inGog_gogRhsVec ha_prev
          simp [gogMtilde, hrg]
        · have hk2 : 2 ≤ k := by omega
          rw [gogM_howard_diag hk2 ha_prev]
          have ha_tail : InGog (k - 1) k (fun i : Fin (k - 1) => a ⟨i.val + 1, by omega⟩) := by
            refine ⟨by omega, by omega, ?_, ?_, ?_⟩
            · intro h0
              have hdec := ha_prev.2.2.2.1 ⟨0, by omega⟩ (by dsimp; omega)
              have htop := ha_prev.2.2.1 (by omega)
              exact le_trans hdec htop
            · intro i hi
              exact ha_prev.2.2.2.1 ⟨i.val + 1, by omega⟩ (by dsimp; omega)
            · intro i
              have := ha_prev.2.2.2.2 ⟨i.val + 1, by omega⟩
              dsimp at this ⊢
              omega
          rw [gogM_howard (by omega) (by omega) ha_tail]
          rw [gogMtilde_diag_eq hk2 (gogRhsVec a) (inGog_gogRhsVec ha_prev)]
          have hrg_tail : InGog (k - 1) k (fun i : Fin (k - 1) => gogRhsVec a ⟨i.val + 1, by omega⟩) := by
            have hrg := inGog_gogRhsVec ha_prev
            refine ⟨by omega, by omega, ?_, ?_, ?_⟩
            · intro h0
              have hdec := hrg.2.2.2.1 ⟨0, by omega⟩ (by dsimp; omega)
              have htop := hrg.2.2.1 (by omega)
              exact le_trans hdec htop
            · intro i hi
              exact hrg.2.2.2.1 ⟨i.val + 1, by omega⟩ (by dsimp; omega)
            · intro i
              have := hrg.2.2.2.2 ⟨i.val + 1, by omega⟩
              dsimp at this ⊢
              omega
          rw [gogMtilde_eq_sum (by omega) (by omega) _ hrg_tail]
          have hset_eq :
              gogTildeT (k - 1) k (gogRhsVec (fun i : Fin (k - 1) => a ⟨i.val + 1, by omega⟩)) =
              gogTildeT (k - 1) k (fun i : Fin (k - 1) => gogRhsVec a ⟨i.val + 1, by omega⟩) := by
            have ha0 : a ⟨0, by omega⟩ = k := by
              have h1 := ha_prev.2.2.1 (by omega)
              have h2 := ha_prev.2.2.2.2 ⟨0, by omega⟩
              dsimp at h2; omega
            ext b
            simp only [mem_gogTildeT_iff]
            constructor
            · rintro ⟨h0, hdec, hbd⟩
              refine ⟨h0, hdec, fun i => ⟨(hbd i).1, ?_⟩⟩
              have hi := (hbd i).2
              dsimp [gogRhsVec] at hi ⊢
              by_cases hi0 : i.val = 0
              · rw [if_pos hi0] at hi
                have hzero : (⟨i.val, by omega⟩ : Fin k) = ⟨0, by omega⟩ := by
                  ext; dsimp; omega
                rw [hzero, ha0, le_min_iff]
                have hb0 := h0 (by omega)
                have hbi0 : b i = b ⟨0, by omega⟩ := by congr 1; ext; exact hi0
                exact ⟨by omega, hi⟩
              · rw [if_neg hi0] at hi
                have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin k) = ⟨i.val, by omega⟩ := by
                  ext; dsimp; omega
                rw [heq] at hi
                exact hi
            · rintro ⟨h0, hdec, hbd⟩
              refine ⟨h0, hdec, fun i => ⟨(hbd i).1, ?_⟩⟩
              have hi := (hbd i).2
              dsimp [gogRhsVec] at hi ⊢
              by_cases hi0 : i.val = 0
              · rw [if_pos hi0]
                exact le_trans hi (min_le_right _ _)
              · rw [if_neg hi0]
                have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin k) = ⟨i.val, by omega⟩ := by
                  ext; dsimp; omega
                rw [heq]
                exact hi
          rw [hset_eq]
  · intro k hk n a _ ⟨i, heq⟩
    apply gogMtilde_eq_zero_of_not_inGog hk
    intro hin
    have := hin.2.2.2.2 i
    omega
  · intro k hk n a _ htop
    apply gogMtilde_eq_zero_of_not_inGog hk
    intro hin
    have := hin.2.2.1 (by omega)
    omega
  · intro k hk a hbar ha0
    by_cases hin : InGog k k a
    · exact gogMtilde_diag_eq hk a hin
    · rw [gogMtilde_eq_zero_of_not_inGog (by omega) a hin]
      symm
      apply gogMtilde_eq_zero_of_not_inGog (by omega)
      intro htail
      apply hin
      refine ⟨by omega, le_rfl, fun _ => by omega, hbar.2.2.2.1, ?_⟩
      intro i
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, by omega⟩ := by ext; exact hi0
        rw [hi_eq, ha0]; dsimp; omega
      · have := htail.2.2.2.2 ⟨i.val - 1, by omega⟩
        dsimp only at this
        have heq : (⟨(⟨i.val - 1, by omega⟩ : Fin (k - 1)).val + 1, by omega⟩ : Fin k) = i := by
          ext; dsimp; omega
        rw [heq] at this
        omega
  · intro a ha0
    have hin : InGog 1 1 a := by
      refine ⟨le_rfl, le_rfl, ?_, fun i hi => by omega, fun i => ?_⟩
      · intro _; have h0eq : (⟨0, by omega⟩ : Fin 1) = 0 := rfl; rw [h0eq, ha0]
      · fin_cases i; dsimp; omega
    simp [gogMtilde, hin]

end Audit.A3004
