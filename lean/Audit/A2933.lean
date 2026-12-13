import Mathlib

set_option autoImplicit false

namespace Audit.A2933

open scoped NumberField Pointwise

-- ============================================================
-- Shared definitions for arXiv:1306.5809v2
-- ============================================================

noncomputable def canonicalAddChar (p : ℕ) (Fr : Type*) [Field Fr] [Fintype Fr]
    [Fact p.Prime] [Algebra (ZMod p) Fr] (x : Fr) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace (ZMod p) Fr x).val : ℂ) / (p : ℂ))

noncomputable def cycloClass {Fr : Type*} [Field Fr] [Fintype Fr] [DecidableEq Fr]
    (α : Frˣ) (N i : ℕ) : Finset Fr :=
  (Finset.univ.filter fun u : Frˣ => u ∈ Subgroup.zpowers (α ^ N)).image fun u =>
    ((α ^ i * u : Frˣ) : Fr)

noncomputable def gaussPeriod (p : ℕ) {Fr : Type*} [Field Fr] [Fintype Fr] [DecidableEq Fr]
    [Fact p.Prime] [Algebra (ZMod p) Fr] (α : Frˣ) (N i : ℕ) : ℂ :=
  ∑ x ∈ cycloClass α N i, canonicalAddChar p Fr x

noncomputable def codeword {Fq Fr : Type*} [Field Fq] [Field Fr] [Algebra Fq Fr]
    {u : ℕ} (n : ℕ) (g : Fin u → Frˣ) (a : Fin u → Fr) : Fin n → Fq :=
  fun i => Algebra.trace Fq Fr (∑ j : Fin u, a j * ((g j ^ (i : ℕ) : Frˣ) : Fr))

def hammingWeight {Fq : Type*} [Zero Fq] [DecidableEq Fq] {n : ℕ} (v : Fin n → Fq) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

noncomputable def cyclicCode {Fq Fr : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field Fr] [Fintype Fr] [Algebra Fq Fr]
    {u : ℕ} (n : ℕ) (g : Fin u → Frˣ) : Finset (Fin n → Fq) :=
  Finset.univ.image (codeword (Fq := Fq) n g)

def groupDelta {G : Type*} [CommGroup G] (H K : Subgroup G) : Subgroup (H × K) where
  carrier := {x : H × K | (x.1 : G) ∈ K ∧ (x.2 : G) = (x.1 : G)⁻¹}
  one_mem' := ⟨K.one_mem, by simp⟩
  mul_mem' := by
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨ha1, hb1⟩ ⟨ha2, hb2⟩
    refine ⟨K.mul_mem ha1 ha2, ?_⟩
    show (b1 : G) * (b2 : G) = ((a1 : G) * (a2 : G))⁻¹
    rw [hb1, hb2, mul_inv, mul_comm]
  inv_mem' := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    refine ⟨K.inv_mem ha, ?_⟩
    show (b : G)⁻¹ = ((a : G)⁻¹)⁻¹
    rw [hb]

noncomputable def freqSumOfList (entries : List (ℂ × ℕ)) (z : ℂ) : ℕ :=
  (entries.map fun e => if e.1 = z then e.2 else 0).sum

noncomputable def table1Entries (p q r n1 n2 N0 N1 N2 d1 d2 d : ℕ)
    {Fr : Type*} [Field Fr] [Fintype Fr] [DecidableEq Fr]
    [Fact p.Prime] [Algebra (ZMod p) Fr] (α : Frˣ) : List (ℂ × ℕ) :=
  let base : ℂ := ((q : ℂ) - 1) * (n1 : ℂ) * (n2 : ℂ) / (q : ℂ)
  let row1 : List (ℂ × ℕ) := [(0, 1)]
  let row2 : List (ℂ × ℕ) := (List.finRange d1).map fun j =>
    (base - ((q : ℂ) - 1) * (d1 : ℂ) * (n2 : ℂ) / ((q : ℂ) * (N1 : ℂ)) *
      gaussPeriod p α d1 j.1, (r - 1) / d1)
  let row3 : List (ℂ × ℕ) := (List.finRange d2).map fun j =>
    (base - ((q : ℂ) - 1) * (d2 : ℂ) * (n1 : ℂ) / ((q : ℂ) * (N2 : ℂ)) *
      gaussPeriod p α d2 j.1, (r - 1) / d2)
  let row4 : List (ℂ × ℕ) := (List.finRange N2).flatMap fun j =>
    (List.finRange d).map fun k =>
      (base - ((q : ℂ) - 1) * (d : ℂ) * (d2 : ℂ) / ((q : ℂ) * (N1 : ℂ) * (N2 : ℂ)) *
        ∑ i : Fin (N2 / d2),
          gaussPeriod p α N2 (N0 * i.1 + j.1) * gaussPeriod p α d (N0 * i.1 + k.1),
        (r - 1) ^ 2 / (d * N2))
  row1 ++ row2 ++ row3 ++ row4

noncomputable def table2Entries (p q r n2 N0 N2 d2 : ℕ)
    {Fq Fr : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field Fr] [Fintype Fr] [DecidableEq Fr]
    [Fact p.Prime] [Algebra (ZMod p) Fq] [Algebra (ZMod p) Fr]
    (α : Frˣ) (αq : Fqˣ) : List (ℂ × ℕ) :=
  let base : ℂ := ((q : ℂ) - 1) * (n2 : ℂ) / (q : ℂ)
  let row1 : List (ℂ × ℕ) := [(0, 1)]
  let row2 : List (ℂ × ℕ) := [((n2 : ℂ), q - 1)]
  let row3 : List (ℂ × ℕ) := (List.finRange d2).map fun j =>
    (base - ((q : ℂ) - 1) * (d2 : ℂ) / ((q : ℂ) * (N2 : ℂ)) *
      gaussPeriod p α d2 j.1, (r - 1) / d2)
  let row4 : List (ℂ × ℕ) := (List.finRange N2).flatMap fun j =>
    (List.finRange (N2 / d2)).map fun l =>
      (base - (1 / (q : ℂ)) *
        ∑ i : Fin (N2 / d2),
          gaussPeriod p α N2 (N0 * i.1 + j.1) * gaussPeriod p αq (N2 / d2) (i.1 + l.1),
        d2 * (q - 1) * (r - 1) / (N2 ^ 2))
  row1 ++ row2 ++ row3 ++ row4

noncomputable def table3Entries (p q r n1 n2 N0 N1 N2 d1 d2 d : ℕ)
    {Fq Fr : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field Fr] [Fintype Fr] [DecidableEq Fr]
    [Fact p.Prime] [Algebra (ZMod p) Fq] [Algebra (ZMod p) Fr]
    (α : Frˣ) (αq : Fqˣ) : List (ℂ × ℕ) :=
  let base : ℂ := ((q : ℂ) - 1) * (n1 : ℂ) * (n2 : ℂ) / (q : ℂ)
  let row1 : List (ℂ × ℕ) := [(0, 1)]
  let row2 : List (ℂ × ℕ) := [(((n1 * n2 : ℕ) : ℂ), q - 1)]
  let row3 : List (ℂ × ℕ) := (List.finRange d2).map fun j =>
    (base - ((q : ℂ) - 1) * (d2 : ℂ) * (n1 : ℂ) / ((q : ℂ) * (N2 : ℂ)) *
      gaussPeriod p α d2 j.1, (r - 1) / d2)
  let row4 : List (ℂ × ℕ) := (List.finRange N2).flatMap fun j =>
    (List.finRange (N2 / d2)).map fun k =>
      (base - (n1 : ℂ) / (q : ℂ) *
        ∑ i : Fin (N2 / d2),
          gaussPeriod p α N2 (N0 * i.1 + j.1) * gaussPeriod p αq (N2 / d2) (i.1 + k.1),
        d2 * (q - 1) * (r - 1) / (N2 ^ 2))
  let row5 : List (ℂ × ℕ) := (List.finRange d1).map fun j =>
    (base - ((q : ℂ) - 1) * (d1 : ℂ) * (n2 : ℂ) / ((q : ℂ) * (N1 : ℂ)) *
      gaussPeriod p α d1 j.1, (r - 1) / d1)
  let row6 : List (ℂ × ℕ) := (List.finRange N1).flatMap fun j =>
    (List.finRange (N1 / d1)).map fun k =>
      (base - (n2 : ℂ) / (q : ℂ) *
        ∑ i : Fin (N1 / d1),
          gaussPeriod p α N1 (N0 * i.1 + j.1) * gaussPeriod p αq (N1 / d1) (i.1 + k.1),
        d1 * (q - 1) * (r - 1) / (N1 ^ 2))
  let row7 : List (ℂ × ℕ) := (List.finRange N2).flatMap fun j =>
    (List.finRange d).map fun k =>
      (base - ((q : ℂ) - 1) * (d : ℂ) * (d2 : ℂ) / ((q : ℂ) * (N1 : ℂ) * (N2 : ℂ)) *
        ∑ i : Fin (N2 / d2),
          gaussPeriod p α N2 (N0 * i.1 + j.1) * gaussPeriod p α d (N0 * i.1 + k.1),
        (r - 1) ^ 2 / (d * N2))
  let row8 : List (ℂ × ℕ) := (List.finRange N1).flatMap fun j =>
    (List.finRange N2).flatMap fun k =>
      (List.finRange (N1 * N2 / (d * d2))).map fun l =>
        (base - (1 / (q : ℂ)) *
          ∑ i : Fin (N2 / d2),
            gaussPeriod p α N2 (N0 * i.1 + k.1) *
              ∑ i' : Fin (N1 / d),
                gaussPeriod p α N1 (N0 * (i.1 + (N2 / d2) * i'.1) + j.1) *
                  gaussPeriod p αq (N1 * N2 / (d * d2)) (i.1 + (N2 / d2) * i'.1 + l.1),
          d * d2 * (q - 1) * (r - 1) ^ 2 / (N1 ^ 2 * N2 ^ 2))
  row1 ++ row2 ++ row3 ++ row4 ++ row5 ++ row6 ++ row7 ++ row8

noncomputable def table4Entries (p r n1 n2 N1 N2 : ℕ)
    {Fr : Type*} [Field Fr] [Fintype Fr] [DecidableEq Fr]
    [Fact p.Prime] [Algebra (ZMod p) Fr] (α : Frˣ) : List (ℂ × ℕ) :=
  let half : ℂ := ((n1 * n2 : ℕ) : ℂ) / 2
  let row1 : List (ℂ × ℕ) := [(0, 1)]
  let row2 : List (ℂ × ℕ) := [(((n1 * n2 : ℕ) : ℂ), 1)]
  let row3 : List (ℂ × ℕ) := (List.finRange N2).map fun k =>
    (half - (n1 : ℂ) / 2 * gaussPeriod p α N2 k.1, (r - 1) / N2)
  let row4 : List (ℂ × ℕ) := (List.finRange N2).map fun k =>
    (half + (n1 : ℂ) / 2 * gaussPeriod p α N2 k.1, (r - 1) / N2)
  let row5 : List (ℂ × ℕ) := (List.finRange N1).map fun j =>
    (half - (n2 : ℂ) / 2 * gaussPeriod p α N1 j.1, (r - 1) / N1)
  let row6 : List (ℂ × ℕ) := (List.finRange N1).map fun j =>
    (half + (n2 : ℂ) / 2 * gaussPeriod p α N1 j.1, (r - 1) / N1)
  let row7 : List (ℂ × ℕ) := (List.finRange N1).flatMap fun j =>
    (List.finRange N2).map fun k =>
      (half - (1 / 2 : ℂ) * gaussPeriod p α N1 j.1 * gaussPeriod p α N2 k.1, (r - 1) / N2)
  let row8 : List (ℂ × ℕ) := (List.finRange N1).flatMap fun j =>
    (List.finRange N2).map fun k =>
      (half + (1 / 2 : ℂ) * gaussPeriod p α N1 j.1 * gaussPeriod p α N2 k.1, (r - 1) / N2)
  row1 ++ row2 ++ row3 ++ row4 ++ row5 ++ row6 ++ row7 ++ row8

-- ============================================================
-- Claims 1 to 10 (exhaustive inventory of arXiv:1306.5809v2)
-- ============================================================

-- Claim 1: Lemma 2.1 (Gauss periods for N = 2)
def claim_1 : Prop :=
  ∀ (p s m : ℕ) [Fact p.Prime], 1 ≤ s → 1 ≤ m →
    let r := p ^ (s * m)
    2 ∣ (r - 1) →
    ∀ (Fr : Type) [Field Fr] [Fintype Fr] [DecidableEq Fr] [Algebra (ZMod p) Fr],
      Fintype.card Fr = r →
      ∀ (α : Frˣ), orderOf α = r - 1 →
        (p % 4 = 1 →
          gaussPeriod p α 2 0 =
            (-1 + (-1 : ℂ) ^ (s * m - 1) * (Real.sqrt (r : ℝ) : ℂ)) / 2) ∧
        (p % 4 = 3 →
          gaussPeriod p α 2 0 =
            (-1 + (-1 : ℂ) ^ (s * m - 1) * Complex.I ^ (s * m) * (Real.sqrt (r : ℝ) : ℂ)) / 2) ∧
        gaussPeriod p α 2 1 = -1 - gaussPeriod p α 2 0

-- Claim 2: Lemma 2.2 (Semi-primitive Gauss periods)
def claim_2 : Prop :=
  ∀ (p N e f : ℕ) [Fact p.Prime], 1 ≤ N → 1 ≤ e → 1 ≤ f →
    N ∣ (p ^ e + 1) →
    (∀ e', 1 ≤ e' → e' < e → ¬ (N ∣ (p ^ e' + 1))) →
    let r := p ^ (2 * e * f)
    ∀ (Fr : Type) [Field Fr] [Fintype Fr] [DecidableEq Fr] [Algebra (ZMod p) Fr],
      Fintype.card Fr = r →
      ∀ (α : Frˣ), orderOf α = r - 1 →
        if Odd f ∧ Odd p ∧ Odd ((p ^ e + 1) / N) then
          gaussPeriod p α N (N / 2) =
            (((N : ℂ) - 1) * (Real.sqrt (r : ℝ) : ℂ) - 1) / (N : ℂ) ∧
          ∀ i < N, i ≠ N / 2 →
            gaussPeriod p α N i = -((Real.sqrt (r : ℝ) : ℂ) + 1) / (N : ℂ)
        else
          gaussPeriod p α N 0 =
            ((-1 : ℂ) ^ (f + 1) * ((N : ℂ) - 1) * (Real.sqrt (r : ℝ) : ℂ) - 1) / (N : ℂ) ∧
          ∀ i < N, i ≠ 0 →
            gaussPeriod p α N i =
              ((-1 : ℂ) ^ f * (Real.sqrt (r : ℝ) : ℂ) - 1) / (N : ℂ)

-- Claim 3: Lemma 2.3 (Index-2 Gauss periods, as printed with arbitrary fixed α and b > 0)
def claim_3 : Prop :=
  ∀ (p N k : ℕ) [Fact p.Prime] [Fact N.Prime],
    3 < N → N % 4 = 3 → 1 ≤ k →
    ∀ (hpN : Nat.Coprime p N),
      (Subgroup.zpowers (ZMod.unitOfCoprime p hpN)).index = 2 →
      let r := p ^ ((N - 1) / 2 * k)
      ∀ (Fr : Type) [Field Fr] [Fintype Fr] [DecidableEq Fr] [Algebra (ZMod p) Fr],
        Fintype.card Fr = r →
        ∀ (α : Frˣ), orderOf α = r - 1 →
        ∀ (K : Type) [Field K] [NumberField K],
          Module.finrank ℚ K = 2 →
          (∃ s : K, s ^ 2 = -(N : K)) →
          let h := NumberField.classNumber K
          ∀ (a b : ℤ),
            4 * (p : ℤ) ^ h = a ^ 2 + (N : ℤ) * b ^ 2 →
            (a : ZMod N) = -2 * (p : ZMod N) ^ ((N - 1 + 2 * h) / 4) →
            0 < b → ¬ ((p : ℤ) ∣ b) →
            let P : ℂ := (-1 : ℂ) ^ (k - 1) *
              (((p : ℝ) ^ (((k : ℝ) / 4) * ((N : ℝ) - 1 - 2 * (h : ℝ))) : ℝ) : ℂ)
            let z : ℂ := ((a : ℂ) + (b : ℂ) * Complex.I * (Real.sqrt (N : ℝ) : ℂ)) / 2
            let A : ℂ := ((z ^ k).re : ℂ)
            let B : ℂ := (((z ^ k).im / Real.sqrt (N : ℝ)) : ℂ)
            gaussPeriod p α N 0 = (1 / (N : ℂ)) * (P * A * ((N : ℂ) - 1) - 1) ∧
            (∀ u : ℕ, legendreSym N (u : ℤ) = 1 →
              gaussPeriod p α N u = (-1 / (N : ℂ)) * (P * A + P * B * (N : ℂ) + 1)) ∧
            (∀ u : ℕ, legendreSym N (u : ℤ) = -1 →
              gaussPeriod p α N u = (-1 / (N : ℂ)) * (P * A - P * B * (N : ℂ) + 1))

-- Claim 4: Theorem 3.1 (Weight formula for C_{(q, m, n_1, ..., n_u)})
def claim_4 : Prop :=
  ∀ (p s m : ℕ) [Fact p.Prime], 1 ≤ s → 1 ≤ m →
    let q := p ^ s
    let r := q ^ m
    ∀ (Fq Fr : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq]
      [Field Fr] [Fintype Fr] [DecidableEq Fr]
      [Algebra (ZMod p) Fq] [Algebra (ZMod p) Fr] [Algebra Fq Fr]
      [IsScalarTower (ZMod p) Fq Fr],
      Fintype.card Fq = q → Fintype.card Fr = r →
      ∀ (α : Frˣ), orderOf α = r - 1 →
      ∀ (u : ℕ) (n N : Fin u → ℕ) (g : Fin u → Frˣ),
        (∀ i, orderOf (g i) = n i) →
        (∀ i, r - 1 = n i * N i) →
        Pairwise (fun i j => Nat.Coprime (n i) (n j)) →
        ∀ (a : Fin u → Fr),
          (hammingWeight (codeword (Fq := Fq) (∏ i, n i) g a) : ℂ) =
            ((q : ℂ) - 1) * ((∏ i, n i : ℕ) : ℂ) / (q : ℂ) -
            (1 / (q : ℂ)) * ∑ y : Fqˣ, ∏ j : Fin u,
              ∑ x ∈ cycloClass α (N j) 0,
                canonicalAddChar p Fr (algebraMap Fq Fr (y : Fq) * a j * x)

-- Claim 5: Corollary 3.2 (Binary case q = 2 of Theorem 3.1)
def claim_5 : Prop :=
  ∀ (m : ℕ), 1 ≤ m →
    let r := 2 ^ m
    ∀ (Fr : Type) [Field Fr] [Fintype Fr] [DecidableEq Fr] [Algebra (ZMod 2) Fr],
      Fintype.card Fr = r →
      ∀ (α : Frˣ), orderOf α = r - 1 →
      ∀ (u : ℕ) (n N : Fin u → ℕ) (g : Fin u → Frˣ),
        (∀ i, orderOf (g i) = n i) →
        (∀ i, r - 1 = n i * N i) →
        Pairwise (fun i j => Nat.Coprime (n i) (n j)) →
        ∀ (a : Fin u → Fr) (j : Fin u → ℕ),
          (∀ i, a i ≠ 0 → a i ∈ cycloClass α (N i) (j i)) →
          (hammingWeight (codeword (Fq := ZMod 2) (∏ i, n i) g a) : ℂ) =
            ((∏ i, n i : ℕ) : ℂ) / 2 -
            (1 / 2 : ℂ) * ∏ i : Fin u,
              if a i = 0 then (n i : ℂ) else gaussPeriod 2 α (N i) (j i)

-- Claim 6: Lemma 4.1 (Subgroups of a finite Abelian group)
def claim_6 : Prop :=
  ∀ (G : Type) [CommGroup G] [Fintype G] (H K : Subgroup G),
    ((∀ h1 h2 : H,
      (h1 : G) • (K : Set G) = (h2 : G) • (K : Set G) ↔
      (h1 : G) • ((H ⊓ K : Subgroup G) : Set G) = (h2 : G) • ((H ⊓ K : Subgroup G) : Set G)) ∧
     Nonempty (((H ⊔ K : Subgroup G) ⧸ K.subgroupOf (H ⊔ K)) ≃* (H ⧸ (H ⊓ K).subgroupOf H)) ∧
     (K.subgroupOf (H ⊔ K)).index = ((H ⊓ K).subgroupOf H).index) ∧
    (Nonempty (((H × K) ⧸ groupDelta H K) ≃* (H ⊔ K : Subgroup G)) ∧
     Nat.card H * Nat.card K =
       Nat.card (H ⊔ K : Subgroup G) * Nat.card (H ⊓ K : Subgroup G))

-- Claim 7: Theorem 4.2 (Table 1: Weight distribution of C_{(q, m, n_1, n_2)})
def claim_7 : Prop :=
  ∀ (p s m : ℕ) [Fact p.Prime], 1 ≤ s → 1 ≤ m →
    let q := p ^ s
    let r := q ^ m
    ∀ (Fq Fr : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq]
      [Field Fr] [Fintype Fr] [DecidableEq Fr]
      [Algebra (ZMod p) Fq] [Algebra (ZMod p) Fr] [Algebra Fq Fr]
      [IsScalarTower (ZMod p) Fq Fr],
      Fintype.card Fq = q → Fintype.card Fr = r →
      ∀ (α : Frˣ), orderOf α = r - 1 →
      ∀ (n1 n2 N1 N2 : ℕ),
        r - 1 = n1 * N1 → r - 1 = n2 * N2 →
        Nat.Coprime n1 n2 → (1 < n1 ∨ 1 < n2) →
        let N0 := (r - 1) / (q - 1)
        let d1 := Nat.gcd N0 N1
        let d2 := Nat.gcd N0 N2
        let d := Nat.gcd (N0 * N2 / d2) N1
        let g : Fin 2 → Frˣ := ![α ^ N1, α ^ N2]
        let C := cyclicCode (Fq := Fq) (n1 * n2) g
        ∀ z : ℂ,
          (C.filter fun c => (hammingWeight c : ℂ) = z).card =
            freqSumOfList (table1Entries p q r n1 n2 N0 N1 N2 d1 d2 d α) z

-- Claim 8: Corollary 4.7 (Table 2: Weight distribution of C_{(q, m, 1, n_2)})
def claim_8 : Prop :=
  ∀ (p s m : ℕ) [Fact p.Prime], 1 ≤ s → 1 ≤ m →
    let q := p ^ s
    let r := q ^ m
    ∀ (Fq Fr : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq]
      [Field Fr] [Fintype Fr] [DecidableEq Fr]
      [Algebra (ZMod p) Fq] [Algebra (ZMod p) Fr] [Algebra Fq Fr]
      [IsScalarTower (ZMod p) Fq Fr],
      Fintype.card Fq = q → Fintype.card Fr = r →
      ∀ (α : Frˣ), orderOf α = r - 1 →
      let N0 := (r - 1) / (q - 1)
      ∀ (αq : Fqˣ), algebraMap Fq Fr (αq : Fq) = ((α ^ N0 : Frˣ) : Fr) →
      ∀ (n2 N2 : ℕ),
        r - 1 = n2 * N2 → 1 < n2 →
        let d2 := Nat.gcd N0 N2
        let g : Fin 2 → Frˣ := ![1, α ^ N2]
        let C := cyclicCode (Fq := Fq) n2 g
        ∀ z : ℂ,
          (C.filter fun c => (hammingWeight c : ℂ) = z).card =
            freqSumOfList (table2Entries p q r n2 N0 N2 d2 α αq) z

-- Claim 9: Theorem 5.1 (Table 3: Weight distribution of C_{(q, m, n_1, n_2, 1)})
def claim_9 : Prop :=
  ∀ (p s m : ℕ) [Fact p.Prime], 1 ≤ s → 1 ≤ m →
    let q := p ^ s
    let r := q ^ m
    ∀ (Fq Fr : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq]
      [Field Fr] [Fintype Fr] [DecidableEq Fr]
      [Algebra (ZMod p) Fq] [Algebra (ZMod p) Fr] [Algebra Fq Fr]
      [IsScalarTower (ZMod p) Fq Fr],
      Fintype.card Fq = q → Fintype.card Fr = r →
      ∀ (α : Frˣ), orderOf α = r - 1 →
      let N0 := (r - 1) / (q - 1)
      ∀ (αq : Fqˣ), algebraMap Fq Fr (αq : Fq) = ((α ^ N0 : Frˣ) : Fr) →
      ∀ (n1 n2 N1 N2 : ℕ),
        r - 1 = n1 * N1 → r - 1 = n2 * N2 →
        Nat.Coprime n1 n2 → 1 < n1 → 1 < n2 →
        let d1 := Nat.gcd N0 N1
        let d2 := Nat.gcd N0 N2
        let d := Nat.gcd (N0 * N2 / d2) N1
        let g : Fin 3 → Frˣ := ![α ^ N1, α ^ N2, 1]
        let C := cyclicCode (Fq := Fq) (n1 * n2) g
        ∀ z : ℂ,
          (C.filter fun c => (hammingWeight c : ℂ) = z).card =
            freqSumOfList (table3Entries p q r n1 n2 N0 N1 N2 d1 d2 d α αq) z

-- Claim 10: Theorem 5.4 (Table 4: Weight distribution of C_{(2, m, n_1, n_2, 1)})
def claim_10 : Prop :=
  ∀ (m : ℕ), 1 ≤ m →
    let r := 2 ^ m
    ∀ (Fr : Type) [Field Fr] [Fintype Fr] [DecidableEq Fr] [Algebra (ZMod 2) Fr],
      Fintype.card Fr = r →
      ∀ (α : Frˣ), orderOf α = r - 1 →
      ∀ (n1 n2 N1 N2 : ℕ),
        r - 1 = n1 * N1 → r - 1 = n2 * N2 →
        Nat.Coprime n1 n2 → 1 < n1 → 1 < n2 →
        let g : Fin 3 → Frˣ := ![α ^ N1, α ^ N2, 1]
        let C := cyclicCode (Fq := ZMod 2) (n1 * n2) g
        ∀ z : ℂ,
          (C.filter fun c => (hammingWeight c : ℂ) = z).card =
            freqSumOfList (table4Entries 2 r n1 n2 N1 N2 α) z


-- ============================================================
-- Proof of Claim 6 (Lemma 4.1)
-- ============================================================

theorem prove_claim_6 : claim_6 := by
  intro G _ _ H K
  have hmem_sup : ∀ x : G, x ∈ H ⊔ K ↔ ∃ h ∈ H, ∃ k ∈ K, h * k = x := by
    intro x
    rw [Subgroup.mem_sup]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h1 h2
    constructor
    · intro hEq
      have hmem : (h1 : G)⁻¹ * (h2 : G) ∈ K := by
        have h2mem : (h2 : G) ∈ (h1 : G) • (K : Set G) := by
          rw [hEq]
          exact ⟨1, K.one_mem, by simp⟩
        rcases h2mem with ⟨k, hkK, h1k⟩
        have h1k' : (h1 : G) * k = (h2 : G) := h1k
        have : k = (h1 : G)⁻¹ * (h2 : G) := by
          rw [← h1k']; group
        rwa [← this]
      have hmemHK : (h1 : G)⁻¹ * (h2 : G) ∈ (H ⊓ K : Subgroup G) :=
        ⟨H.mul_mem (H.inv_mem h1.2) h2.2, hmem⟩
      have hmemHK' : (h2 : G)⁻¹ * (h1 : G) ∈ (H ⊓ K : Subgroup G) := by
        have := (H ⊓ K).inv_mem hmemHK
        simpa [mul_inv_rev] using this
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨(h2 : G)⁻¹ * (h1 : G) * t, (H ⊓ K).mul_mem hmemHK' ht, ?_⟩
        show (h2 : G) * ((h2 : G)⁻¹ * (h1 : G) * t) = (h1 : G) * t
        group
      · rintro ⟨t, ht, rfl⟩
        refine ⟨(h1 : G)⁻¹ * (h2 : G) * t, (H ⊓ K).mul_mem hmemHK ht, ?_⟩
        show (h1 : G) * ((h1 : G)⁻¹ * (h2 : G) * t) = (h2 : G) * t
        group
    · intro hEq
      have hmem : (h1 : G)⁻¹ * (h2 : G) ∈ (H ⊓ K : Subgroup G) := by
        have h2mem : (h2 : G) ∈ (h1 : G) • ((H ⊓ K : Subgroup G) : Set G) := by
          rw [hEq]
          exact ⟨1, (H ⊓ K).one_mem, by simp⟩
        rcases h2mem with ⟨t, ht, h1t⟩
        have h1t' : (h1 : G) * t = (h2 : G) := h1t
        have : t = (h1 : G)⁻¹ * (h2 : G) := by rw [← h1t']; group
        rwa [← this]
      have hmemK : (h1 : G)⁻¹ * (h2 : G) ∈ K := hmem.2
      have hmemK' : (h2 : G)⁻¹ * (h1 : G) ∈ K := by
        have := K.inv_mem hmemK
        simpa [mul_inv_rev] using this
      ext x
      constructor
      · rintro ⟨k, hk, rfl⟩
        refine ⟨(h2 : G)⁻¹ * (h1 : G) * k, K.mul_mem hmemK' hk, ?_⟩
        show (h2 : G) * ((h2 : G)⁻¹ * (h1 : G) * k) = (h1 : G) * k
        group
      · rintro ⟨k, hk, rfl⟩
        refine ⟨(h1 : G)⁻¹ * (h2 : G) * k, K.mul_mem hmemK hk, ?_⟩
        show (h1 : G) * ((h1 : G)⁻¹ * (h2 : G) * k) = (h2 : G) * k
        group
  · have hsubeq : K.subgroupOf H = (H ⊓ K).subgroupOf H := by
      ext ⟨h, hh⟩
      simp [Subgroup.mem_subgroupOf]
    let e := (QuotientGroup.quotientInfEquivProdNormalQuotient H K).symm.trans
      (QuotientGroup.quotientMulEquivOfEq hsubeq)
    exact ⟨e⟩
  · have hsubeq : K.subgroupOf H = (H ⊓ K).subgroupOf H := by
      ext ⟨h, hh⟩
      simp [Subgroup.mem_subgroupOf]
    have e := (QuotientGroup.quotientInfEquivProdNormalQuotient H K).symm.trans
      (QuotientGroup.quotientMulEquivOfEq hsubeq)
    rw [Subgroup.index_eq_card, Subgroup.index_eq_card]
    exact Nat.card_congr e.toEquiv
  · let φ : H × K →* (H ⊔ K : Subgroup G) :=
      { toFun := fun p => ⟨(p.1 : G) * (p.2 : G), Subgroup.mul_mem_sup p.1.2 p.2.2⟩
        map_one' := by ext; simp
        map_mul' := fun p q => by
          ext
          show ((p.1 : G) * (q.1 : G)) * ((p.2 : G) * (q.2 : G)) =
            ((p.1 : G) * (p.2 : G)) * ((q.1 : G) * (q.2 : G))
          ac_rfl }
    have hsurj : Function.Surjective φ := by
      rintro ⟨x, hx⟩
      rcases (hmem_sup x).mp hx with ⟨h, hh, k, hk, rfl⟩
      exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), rfl⟩
    have hker : φ.ker = groupDelta H K := by
      ext ⟨h, k⟩
      simp only [MonoidHom.mem_ker, groupDelta, Subgroup.mem_mk]
      constructor
      · intro h1
        have hmul : (h : G) * (k : G) = 1 := congrArg Subtype.val h1
        have hk : (k : G) = (h : G)⁻¹ := eq_inv_of_mul_eq_one_right hmul
        refine ⟨?_, hk⟩
        have : (h : G) = (k : G)⁻¹ := by rw [hk, inv_inv]
        rw [this]
        exact K.inv_mem k.2
      · rintro ⟨_, hk⟩
        ext
        show (h : G) * (k : G) = 1
        rw [hk, mul_inv_cancel]
    have e1 := QuotientGroup.quotientKerEquivOfSurjective φ hsurj
    have e2 := QuotientGroup.quotientMulEquivOfEq hker
    exact ⟨e2.symm.trans e1⟩
  · let φ : H × K →* (H ⊔ K : Subgroup G) :=
      { toFun := fun p => ⟨(p.1 : G) * (p.2 : G), Subgroup.mul_mem_sup p.1.2 p.2.2⟩
        map_one' := by ext; simp
        map_mul' := fun p q => by
          ext
          show ((p.1 : G) * (q.1 : G)) * ((p.2 : G) * (q.2 : G)) =
            ((p.1 : G) * (p.2 : G)) * ((q.1 : G) * (q.2 : G))
          ac_rfl }
    have hsurj : Function.Surjective φ := by
      rintro ⟨x, hx⟩
      rcases (hmem_sup x).mp hx with ⟨h, hh, k, hk, rfl⟩
      exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), rfl⟩
    have hker : φ.ker = groupDelta H K := by
      ext ⟨h, k⟩
      simp only [MonoidHom.mem_ker, groupDelta, Subgroup.mem_mk]
      constructor
      · intro h1
        have hmul : (h : G) * (k : G) = 1 := congrArg Subtype.val h1
        have hk : (k : G) = (h : G)⁻¹ := eq_inv_of_mul_eq_one_right hmul
        refine ⟨?_, hk⟩
        have : (h : G) = (k : G)⁻¹ := by rw [hk, inv_inv]
        rw [this]
        exact K.inv_mem k.2
      · rintro ⟨_, hk⟩
        ext
        show (h : G) * (k : G) = 1
        rw [hk, mul_inv_cancel]
    have hcard_delta : Nat.card (groupDelta H K) = Nat.card (H ⊓ K : Subgroup G) := by
      refine Nat.card_congr
        { toFun := fun x => ⟨(x.1.1 : G), x.1.1.2, x.2.1⟩
          invFun := fun y => ⟨(⟨y.1, y.2.1⟩, ⟨y.1⁻¹, K.inv_mem y.2.2⟩), y.2.2, rfl⟩
          left_inv := by
            rintro ⟨⟨h, k⟩, ⟨hK, hk⟩⟩
            ext
            · rfl
            · exact hk.symm
          right_inv := by rintro ⟨y, hy⟩; rfl }
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (groupDelta H K)
    have hqcard : Nat.card ((H × K) ⧸ groupDelta H K) = Nat.card (H ⊔ K : Subgroup G) := by
      have e1 := QuotientGroup.quotientKerEquivOfSurjective φ hsurj
      have e2 := QuotientGroup.quotientMulEquivOfEq hker
      exact Nat.card_congr (e2.symm.trans e1).toEquiv
    rw [Nat.card_prod] at hlag
    rw [hqcard, hcard_delta] at hlag
    exact hlag

-- ============================================================
-- Helpers and Proofs for Claim 4 (Theorem 3.1) and Claim 5 (Corollary 3.2)
-- ============================================================

lemma canonicalAddChar_zero (p : ℕ) (Fr : Type*) [Field Fr] [Fintype Fr]
    [Fact p.Prime] [Algebra (ZMod p) Fr] :
    canonicalAddChar p Fr 0 = 1 := by
  simp [canonicalAddChar]

lemma canonicalAddChar_add (p : ℕ) (Fr : Type*) [Field Fr] [Fintype Fr]
    [Fact p.Prime] [Algebra (ZMod p) Fr] (x y : Fr) :
    canonicalAddChar p Fr (x + y) = canonicalAddChar p Fr x * canonicalAddChar p Fr y := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [canonicalAddChar, map_add, ← Complex.exp_add]
  rw [Complex.exp_eq_exp_iff_exists_int]
  let a := Algebra.trace (ZMod p) Fr x
  let b := Algebra.trace (ZMod p) Fr y
  have hdiv : ((a + b).val : ℤ) ≡ ((a.val + b.val : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
    rw [ZMod.val_add]
    exact_mod_cast (Nat.mod_modEq (a.val + b.val) p)
  rcases Int.modEq_iff_dvd.mp hdiv.symm with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hk' : ((a + b).val : ℤ) = (a.val : ℤ) + (b.val : ℤ) + (p : ℤ) * k := by
    push_cast at hk
    linarith
  have hkC : ((a + b).val : ℂ) = (a.val : ℂ) + (b.val : ℂ) + (p : ℂ) * (k : ℂ) := by
    exact_mod_cast hk'
  rw [hkC]
  field_simp [hp]
  ring

lemma canonicalAddChar_sum {ι : Type*} (s : Finset ι) (p : ℕ) (Fr : Type*) [Field Fr] [Fintype Fr]
    [Fact p.Prime] [Algebra (ZMod p) Fr] (f : ι → Fr) :
    canonicalAddChar p Fr (∑ i ∈ s, f i) = ∏ i ∈ s, canonicalAddChar p Fr (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [canonicalAddChar_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, canonicalAddChar_add, ih]

lemma trace_algebraMap_mul_eq {Fq Fr : Type*} [Field Fq] [Field Fr] [Algebra Fq Fr]
    (y : Fq) (x : Fr) :
    Algebra.trace Fq Fr (algebraMap Fq Fr y * x) = y * Algebra.trace Fq Fr x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

lemma canonicalAddChar_tower (p : ℕ) (Fq Fr : Type*) [Field Fq] [Fintype Fq]
    [Field Fr] [Fintype Fr] [Fact p.Prime]
    [Algebra (ZMod p) Fq] [Algebra (ZMod p) Fr] [Algebra Fq Fr]
    [IsScalarTower (ZMod p) Fq Fr] (y : Fq) (x : Fr) :
    canonicalAddChar p Fr (algebraMap Fq Fr y * x) =
      canonicalAddChar p Fq (y * Algebra.trace Fq Fr x) := by
  simp only [canonicalAddChar]
  have htr : Algebra.trace (ZMod p) Fr (algebraMap Fq Fr y * x) =
      Algebra.trace (ZMod p) Fq (y * Algebra.trace Fq Fr x) := by
    rw [← Algebra.trace_trace (R := ZMod p) (S := Fq) (T := Fr), trace_algebraMap_mul_eq]
  rw [htr]

lemma canonicalAddChar_ortho (p : ℕ) (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Fact p.Prime] [Algebra (ZMod p) Fq] (t : Fq) :
    ∑ y : Fq, canonicalAddChar p Fq (y * t) = if t = 0 then (Fintype.card Fq : ℂ) else 0 := by
  split_ifs with ht
  · subst ht
    simp [canonicalAddChar_zero]
  · -- Trace over ZMod p is nonzero on finite field Fq (separable extension)
    have htr_ne : Algebra.trace (ZMod p) Fq ≠ 0 := by
      have : Algebra.IsSeparable (ZMod p) Fq := inferInstance
      exact Algebra.trace_ne_zero (ZMod p) Fq
    have hex : ∃ u : Fq, Algebra.trace (ZMod p) Fq u ≠ 0 := by
      by_contra h
      push Not at h
      apply htr_ne
      ext u
      exact h u
    rcases hex with ⟨u, hu⟩
    let y0 : Fq := u * t⁻¹
    have hne1 : canonicalAddChar p Fq (y0 * t) ≠ 1 := by
      have hy0t : y0 * t = u := by simp [y0, ht]
      rw [hy0t]
      simp only [canonicalAddChar]
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk' : ((Algebra.trace (ZMod p) Fq u).val : ℂ) / (p : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ hpi
        have : 2 * Real.pi * Complex.I * (((Algebra.trace (ZMod p) Fq u).val : ℂ) / (p : ℂ)) =
            (k : ℂ) * (2 * Real.pi * Complex.I) := by
          calc 2 * Real.pi * Complex.I * (((Algebra.trace (ZMod p) Fq u).val : ℂ) / (p : ℂ))
              = 2 * Real.pi * Complex.I * ((Algebra.trace (ZMod p) Fq u).val : ℂ) / (p : ℂ) := by ring
            _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        linear_combination this
      have hkR : ((Algebra.trace (ZMod p) Fq u).val : ℝ) = (k : ℝ) * (p : ℝ) := by
        have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
        have hC : ((Algebra.trace (ZMod p) Fq u).val : ℂ) = (k : ℂ) * (p : ℂ) := by
          rw [div_eq_iff hpC] at hk'; exact hk'
        exact_mod_cast hC
      have hkZ : ((Algebra.trace (ZMod p) Fq u).val : ℤ) = k * (p : ℤ) := by exact_mod_cast hkR
      have hlt : (Algebra.trace (ZMod p) Fq u).val < p := ZMod.val_lt _
      have hpos : 0 < (Algebra.trace (ZMod p) Fq u).val :=
        Nat.pos_of_ne_zero (fun h0 => hu ((ZMod.val_eq_zero _).mp h0))
      have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
      have hk_pos : 0 < k := by nlinarith
      have hk_lt : k < 1 := by nlinarith
      omega
    have hshift : canonicalAddChar p Fq (y0 * t) * ∑ y : Fq, canonicalAddChar p Fq (y * t) =
        ∑ y : Fq, canonicalAddChar p Fq (y * t) := by
      rw [Finset.mul_sum]
      calc ∑ y : Fq, canonicalAddChar p Fq (y0 * t) * canonicalAddChar p Fq (y * t)
          = ∑ y : Fq, canonicalAddChar p Fq ((y0 + y) * t) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [add_mul, canonicalAddChar_add]
        _ = ∑ y : Fq, canonicalAddChar p Fq (y * t) :=
            Fintype.sum_equiv (Equiv.addLeft y0) _ _ (fun _ => rfl)
    have h0 : (canonicalAddChar p Fq (y0 * t) - 1) * ∑ y : Fq, canonicalAddChar p Fq (y * t) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne1)

lemma fin_prod_mod_bijective :
    ∀ (u : ℕ) (n : Fin u → ℕ) (hn : ∀ i, 0 < n i),
      Pairwise (fun i j => Nat.Coprime (n i) (n j)) →
      Function.Bijective (fun (k : Fin (∏ i, n i)) (j : Fin u) =>
        (⟨k.1 % n j, Nat.mod_lt _ (hn j)⟩ : Fin (n j))) := by
  intro u
  induction u with
  | zero =>
    intro n _ _
    constructor
    · intro a b _
      have ha : a.1 < 1 := by simpa using a.2
      have hb : b.1 < 1 := by simpa using b.2
      exact Fin.ext (by omega)
    · intro f
      refine ⟨⟨0, by simp⟩, ?_⟩
      ext j
      exact Fin.elim0 j
  | succ u ih =>
    intro n hn hcop
    have hprod_pos : 0 < ∏ i : Fin u, n i.succ := Finset.prod_pos fun i _ => hn i.succ
    have hcop_tail : Pairwise (fun i j : Fin u => Nat.Coprime (n i.succ) (n j.succ)) := by
      intro i j hij
      exact hcop (Fin.succ_injective _ |>.ne hij)
    have hcop0 : Nat.Coprime (n 0) (∏ i : Fin u, n i.succ) := by
      refine Nat.Coprime.prod_right fun i _ => ?_
      exact hcop (Fin.succ_ne_zero i).symm
    have hbij_tail := ih (fun i => n i.succ) (fun i => hn i.succ) hcop_tail
    -- Compare cardinality and injectivity!
    have hcard : Fintype.card (Fin (∏ i : Fin (u + 1), n i)) =
        Fintype.card ((j : Fin (u + 1)) → Fin (n j)) := by
      simp [Fintype.card_pi]
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, hcard⟩
    intro a b hab
    have h0 : a.1 % n 0 = b.1 % n 0 := congrArg (fun f => (f 0).1) hab
    have htail_mod : a.1 % (∏ i : Fin u, n i.succ) = b.1 % (∏ i : Fin u, n i.succ) := by
      let a' : Fin (∏ i : Fin u, n i.succ) := ⟨a.1 % (∏ i : Fin u, n i.succ), Nat.mod_lt _ hprod_pos⟩
      let b' : Fin (∏ i : Fin u, n i.succ) := ⟨b.1 % (∏ i : Fin u, n i.succ), Nat.mod_lt _ hprod_pos⟩
      have hEq' : (fun j : Fin u => (⟨a'.1 % n j.succ, Nat.mod_lt _ (hn j.succ)⟩ : Fin (n j.succ))) =
          (fun j : Fin u => (⟨b'.1 % n j.succ, Nat.mod_lt _ (hn j.succ)⟩ : Fin (n j.succ))) := by
        ext j
        have hdvd : n j.succ ∣ ∏ i : Fin u, n i.succ :=
          Finset.dvd_prod_of_mem (fun i : Fin u => n i.succ) (Finset.mem_univ j)
        change (a.1 % (∏ i : Fin u, n i.succ)) % n j.succ = (b.1 % (∏ i : Fin u, n i.succ)) % n j.succ
        rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd]
        exact congrArg (fun f => (f j.succ).1) hab
      exact congrArg Fin.val (hbij_tail.1 hEq')
    have hmodeq : a.1 ≡ b.1 [MOD (n 0 * ∏ i : Fin u, n i.succ)] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop0).mp ⟨h0, htail_mod⟩
    have ha_lt : a.1 < n 0 * ∏ i : Fin u, n i.succ := by
      simpa [Fin.prod_univ_succ] using a.2
    have hb_lt : b.1 < n 0 * ∏ i : Fin u, n i.succ := by
      simpa [Fin.prod_univ_succ] using b.2
    ext
    rw [Nat.ModEq, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmodeq
    exact hmodeq

lemma zpowers_eq_of_order_eq {G : Type*} [CommGroup G] [Fintype G]
    (α g : G) (hα : orderOf α = Fintype.card G) {n N : ℕ}
    (hg : orderOf g = n) (hN : Fintype.card G = n * N) :
    Subgroup.zpowers g = Subgroup.zpowers (α ^ N) := by
  have hn_pos : 0 < n := by
    have : 0 < Fintype.card G := Fintype.card_pos
    rw [hN] at this
    exact Nat.pos_of_mul_pos_right this
  have hN_pos : 0 < N := by
    have : 0 < Fintype.card G := Fintype.card_pos
    rw [hN] at this
    exact Nat.pos_of_mul_pos_left this
  have hord_αN : orderOf (α ^ N) = n := by
    rw [orderOf_pow, hα, hN, mul_comm n N, Nat.gcd_eq_right (dvd_mul_right N n),
      Nat.mul_div_cancel_left n hN_pos]
  -- Every element of G is a power of α
  have htop : Subgroup.zpowers α = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hα, Nat.card_eq_fintype_card]
  have hg_mem : g ∈ Subgroup.zpowers α := by rw [htop]; trivial
  rcases Subgroup.mem_zpowers_iff.mp hg_mem with ⟨k, hk⟩
  have hα_n : α ^ (k * (n : ℤ)) = 1 := by
    rw [zpow_mul, hk, zpow_natCast, ← hg, pow_orderOf_eq_one]
  have hdvd : (Fintype.card G : ℤ) ∣ k * (n : ℤ) := by
    rw [← hα]
    exact orderOf_dvd_iff_zpow_eq_one.mpr hα_n
  have hNdvd : (N : ℤ) ∣ k := by
    rw [hN, Nat.cast_mul, mul_comm (n : ℤ) (N : ℤ)] at hdvd
    rcases hdvd with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hnZ : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    apply mul_right_cancel₀ hnZ
    linarith
  rcases hNdvd with ⟨t, rfl⟩
  have hle : Subgroup.zpowers g ≤ Subgroup.zpowers (α ^ N) := by
    rw [Subgroup.zpowers_le]
    refine Subgroup.mem_zpowers_iff.mpr ⟨t, ?_⟩
    rw [← zpow_natCast, ← zpow_mul, hk]
  apply Subgroup.eq_of_le_of_card_ge hle
  rw [Nat.card_zpowers, Nat.card_zpowers, hg, hord_αN]

theorem prove_claim_4 : claim_4 := by
  intro p s m _ hs hm q r Fq Fr _ _ _ _ _ _ _ _ _ _ hcardFq hcardFr α hα u n N g hg hN hcop a
  have hq_pos : 0 < q := pow_pos (Fact.out : p.Prime).pos s
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hr_gt1 : 1 < r := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hq2 : 2 ≤ q := le_trans hp2 (Nat.le_self_pow (by omega) p)
    exact lt_of_lt_of_le (by norm_num) (le_trans hq2 (Nat.le_self_pow (by omega) q))
  have hn_pos : ∀ i, 0 < n i := fun i => by
    have h1 : 0 < r - 1 := by omega
    rw [hN i] at h1
    exact Nat.pos_of_mul_pos_right h1
  let nTot := ∏ i : Fin u, n i
  let Z : ℕ := (Finset.univ.filter fun i : Fin nTot => codeword (Fq := Fq) nTot g a i = 0).card
  have hwt_add_Z : hammingWeight (codeword (Fq := Fq) nTot g a) + Z = nTot := by
    simp only [hammingWeight, Z]
    rw [add_comm, Finset.card_filter_add_card_filter_not]
    simp
  -- Compute q * Z using orthogonality of additive characters on Fq
  have hqZ : (q : ℂ) * (Z : ℂ) =
      (nTot : ℂ) + ∑ y : Fqˣ, ∑ i : Fin nTot,
        ∏ j : Fin u, canonicalAddChar p Fr (algebraMap Fq Fr (y : Fq) * a j * ((g j ^ (i : ℕ) : Frˣ) : Fr)) := by
    have h1 : (q : ℂ) * (Z : ℂ) =
        ∑ i : Fin nTot, ∑ y : Fq, canonicalAddChar p Fq (y * codeword (Fq := Fq) nTot g a i) := by
      simp_rw [canonicalAddChar_ortho p Fq, hcardFq]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [h1, Finset.sum_comm]
    have hsplit : ∀ f : Fq → ℂ, ∑ y : Fq, f y = f 0 + ∑ y : Fqˣ, f (y : Fq) := by
      intro f
      have h0 : ∑ y : Fq, f y = f 0 + ∑ y ∈ Finset.univ.erase (0 : Fq), f y :=
        (Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0)).symm
      rw [h0]
      congr 1
      refine (Finset.sum_bij (fun (y : Fqˣ) _ => (y : Fq)) ?_ ?_ ?_ ?_).symm
      · intro y _; exact Finset.mem_erase.mpr ⟨y.ne_zero, Finset.mem_univ _⟩
      · intro y1 _ y2 _ h; exact Units.ext h
      · intro y hy
        have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
        exact ⟨Units.mk0 y hy0, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hsplit]
    congr 1
    · simp [canonicalAddChar_zero, nTot]
    · refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => ?_
      rw [codeword, ← canonicalAddChar_tower p Fq Fr (y : Fq), Finset.mul_sum, canonicalAddChar_sum]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [mul_assoc]
  -- Factor the sum over i : Fin nTot using CRT (fin_prod_mod_bijective)
  have hfactor : ∀ y : Fqˣ,
      ∑ i : Fin nTot, ∏ j : Fin u,
        canonicalAddChar p Fr (algebraMap Fq Fr (y : Fq) * a j * ((g j ^ (i : ℕ) : Frˣ) : Fr)) =
      ∏ j : Fin u, ∑ x ∈ cycloClass α (N j) 0,
        canonicalAddChar p Fr (algebraMap Fq Fr (y : Fq) * a j * x) := by
    intro y
    have hbij := fin_prod_mod_bijective u n hn_pos hcop
    have hpow_mod : ∀ (j : Fin u) (i : ℕ), g j ^ i = g j ^ (i % n j) := fun j i => by
      rw [← hg j, pow_mod_orderOf]
    have hsum1 :
        ∑ i : Fin nTot, ∏ j : Fin u,
          canonicalAddChar p Fr (algebraMap Fq Fr (y : Fq) * a j * ((g j ^ (i : ℕ) : Frˣ) : Fr)) =
        ∑ v : (j : Fin u) → Fin (n j), ∏ j : Fin u,
          canonicalAddChar p Fr (algebraMap Fq Fr (y : Fq) * a j * ((g j ^ (v j : ℕ) : Frˣ) : Fr)) := by
      refine Fintype.sum_bijective _ hbij _ _ fun i => ?_
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hpow_mod j i.1]
    rw [hsum1]
    rw [← Fintype.prod_sum (fun (j : Fin u) (k : Fin (n j)) =>
      canonicalAddChar p Fr (algebraMap Fq Fr (y : Fq) * a j * ((g j ^ (k : ℕ) : Frˣ) : Fr)))]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hcard_units : Fintype.card Frˣ = r - 1 := by
      rw [Fintype.card_units, hcardFr]
    have hzpow_eq : Subgroup.zpowers (g j) = Subgroup.zpowers (α ^ N j) :=
      zpowers_eq_of_order_eq α (g j) (by rw [hcard_units, hα]) (hg j) (by rw [hcard_units]; exact hN j)
    refine Finset.sum_bij (fun (k : Fin (n j)) _ => ((g j ^ (k : ℕ) : Frˣ) : Fr)) ?_ ?_ ?_ ?_
    · intro k _
      simp only [cycloClass, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, pow_zero, one_mul]
      refine ⟨g j ^ (k : ℕ), ?_, rfl⟩
      rw [← hzpow_eq]
      exact Subgroup.npow_mem_zpowers (g j) k.1
    · intro k1 _ k2 _ hEq
      have hU : g j ^ (k1 : ℕ) = g j ^ (k2 : ℕ) := Units.ext hEq
      have hlt1 : k1.1 < orderOf (g j) := by rw [hg j]; exact k1.2
      have hlt2 : k2.1 < orderOf (g j) := by rw [hg j]; exact k2.2
      apply Fin.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpow1 : g j ^ (k2.1 - k1.1) = 1 := by
          apply mul_left_cancel (a := g j ^ k1.1)
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one, hU]
        have hdvd := orderOf_dvd_of_pow_eq_one hpow1
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      · have hpow1 : g j ^ (k1.1 - k2.1) = 1 := by
          apply mul_left_cancel (a := g j ^ k2.1)
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt), mul_one, hU]
        have hdvd := orderOf_dvd_of_pow_eq_one hpow1
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
    · intro x hx
      simp only [cycloClass, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, pow_zero, one_mul] at hx
      rcases hx with ⟨v, hv, rfl⟩
      rw [← hzpow_eq] at hv
      rcases Subgroup.mem_zpowers_iff.mp hv with ⟨t, rfl⟩
      let k : ℕ := (t % (n j : ℤ)).toNat
      have hk_lt : k < n j := by
        have hpos : (0 : ℤ) < (n j : ℤ) := Nat.cast_pos.mpr (hn_pos j)
        have h1 : 0 ≤ t % (n j : ℤ) := Int.emod_nonneg t hpos.ne'
        have h2 : t % (n j : ℤ) < (n j : ℤ) := Int.emod_lt_of_pos t hpos
        omega
      refine ⟨⟨k, hk_lt⟩, Finset.mem_univ _, ?_⟩
      congr 1
      have hkZ : (k : ℤ) = t % (n j : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg t (Nat.cast_ne_zero.mpr (hn_pos j).ne'))
      rw [← zpow_natCast, hkZ, ← hg j, zpow_mod_orderOf]
    · intro _ _; rfl
  simp_rw [hfactor] at hqZ
  have hwtC : (hammingWeight (codeword (Fq := Fq) nTot g a) : ℂ) = (nTot : ℂ) - (Z : ℂ) := by
    have : (hammingWeight (codeword (Fq := Fq) nTot g a) : ℂ) + (Z : ℂ) = (nTot : ℂ) := by
      exact_mod_cast hwt_add_Z
    linear_combination this
  rw [hwtC]
  apply mul_left_cancel₀ hqC
  field_simp [hqC]
  linear_combination -hqZ

theorem prove_claim_5 : claim_5 := by
  intro m hm r Fr _ _ _ _ hcardFr α hα u n N g hg hN hcop a j hj
  have h4 := prove_claim_4 2 1 m (le_refl 1) hm (ZMod 2) Fr
    (by simp) (by simpa using hcardFr) α (by simpa using hα) u n N g hg (by simpa using hN) hcop a
  have hsum_y : ∀ f : (ZMod 2)ˣ → ℂ, ∑ y : (ZMod 2)ˣ, f y = f 1 := fun f => by
    have huniq : ∀ y : (ZMod 2)ˣ, y = 1 := fun y => by
      apply Units.ext
      have hy0 : (y : ZMod 2) ≠ 0 := y.ne_zero
      have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      exact (hcases (y : ZMod 2)).resolve_left hy0
    rw [Fintype.sum_eq_single (1 : (ZMod 2)ˣ) (fun y hy => absurd (huniq y) hy)]
  rw [hsum_y] at h4
  have hcard_c0 : ∀ i : Fin u, (cycloClass α (N i) 0).card = n i := fun i => by
    have hcard_units : Fintype.card Frˣ = r - 1 := by rw [Fintype.card_units, hcardFr]
    have hNi_pos : 0 < N i := by
      have h1 : 0 < r - 1 := by
        have : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
        dsimp [r]; omega
      rw [hN i] at h1
      exact Nat.pos_of_mul_pos_left h1
    have hord : orderOf (α ^ N i) = n i := by
      rw [orderOf_pow, hα, hN i, mul_comm (n i) (N i), Nat.gcd_eq_right (dvd_mul_right (N i) (n i)),
        Nat.mul_div_cancel_left (n i) hNi_pos]
    simp only [cycloClass, pow_zero, one_mul]
    rw [Finset.card_image_of_injective _ (fun x y h => Units.ext h)]
    have hfilt : (Finset.univ.filter fun u : Frˣ => u ∈ Subgroup.zpowers (α ^ N i)).card =
        Nat.card (Subgroup.zpowers (α ^ N i)) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hfilt, Nat.card_zpowers, hord]
  have hprod_eq :
      ∏ i : Fin u, ∑ x ∈ cycloClass α (N i) 0,
        canonicalAddChar 2 Fr (algebraMap (ZMod 2) Fr ((1 : (ZMod 2)ˣ) : ZMod 2) * a i * x) =
      ∏ i : Fin u, if a i = 0 then (n i : ℂ) else gaussPeriod 2 α (N i) (j i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Units.val_one, map_one, one_mul]
    split_ifs with hai
    · rw [hai]
      simp [canonicalAddChar_zero, hcard_c0 i]
    · have hmem := hj i hai
      simp only [cycloClass, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨v, hv, hva⟩
      simp only [gaussPeriod]
      refine Finset.sum_bij (fun x _ => a i * x) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [cycloClass, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, pow_zero, one_mul] at hx ⊢
        rcases hx with ⟨w, hw, rfl⟩
        refine ⟨v * w, Subgroup.mul_mem _ hv hw, ?_⟩
        rw [← hva]
        simp [mul_assoc]
      · intro x1 _ x2 _ hEq
        exact mul_left_cancel₀ hai hEq
      · intro y hy
        simp only [cycloClass, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, pow_zero, one_mul] at hy ⊢
        rcases hy with ⟨w, hw, rfl⟩
        refine ⟨((v⁻¹ * w : Frˣ) : Fr), ⟨v⁻¹ * w, Subgroup.mul_mem _ (Subgroup.inv_mem _ hv) hw, rfl⟩, ?_⟩
        rw [← hva]
        simp [mul_assoc]
      · intro _ _; rfl
  rw [hprod_eq] at h4
  have h21 : ((2 ^ 1 : ℕ) : ℂ) = 2 := by norm_num
  rw [h21] at h4
  have hsub : ((2 : ℂ) - 1) = 1 := by norm_num
  rw [hsub, one_mul] at h4
  exact h4

-- ============================================================
-- Shared Helpers for Refutations of Claims 7, 8, 9, 10
-- ============================================================

lemma sum_freqSumOfList (entries : List (ℂ × ℕ)) (S : Finset ℂ)
    (hS : ∀ e ∈ entries, e.1 ∈ S) :
    ∑ z ∈ S, freqSumOfList entries z = (entries.map Prod.snd).sum := by
  induction entries with
  | nil => simp [freqSumOfList]
  | cons e es ih =>
    have he : e.1 ∈ S := hS e (List.mem_cons_self ..)
    have hes : ∀ e' ∈ es, e'.1 ∈ S := fun e' h => hS e' (List.mem_cons_of_mem e h)
    have hcons : ∀ z, freqSumOfList (e :: es) z = (if e.1 = z then e.2 else 0) + freqSumOfList es z := by
      intro z; rfl
    simp_rw [hcons, Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left_iff.mpr (fun h => absurd he h), ih hes, List.map_cons, List.sum_cons]

lemma card_eq_sum_of_weightDist {Fq : Type*} [Zero Fq] [DecidableEq Fq] {n : ℕ}
    (C : Finset (Fin n → Fq)) (entries : List (ℂ × ℕ))
    (h : ∀ z : ℂ, (C.filter fun c => (hammingWeight c : ℂ) = z).card = freqSumOfList entries z) :
    C.card = (entries.map Prod.snd).sum := by
  classical
  let S : Finset ℂ := (C.image fun c => (hammingWeight c : ℂ)) ∪ (entries.map Prod.fst).toFinset
  have hL : ∑ z ∈ S, (C.filter fun c => (hammingWeight c : ℂ) = z).card = C.card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun c => (hammingWeight c : ℂ)) (t := S)]
    intro c hc
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc)
  have hR : ∑ z ∈ S, freqSumOfList entries z = (entries.map Prod.snd).sum := by
    refine sum_freqSumOfList entries S fun e he => ?_
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem he))
  rw [← hL, ← hR]
  exact Finset.sum_congr rfl fun z _ => h z

-- Construction of F_4 ⊆ F_16 = GaloisField 2 4 as the fixed subfield {x | x^4 = x}
abbrev F16 := GaloisField 2 4

noncomputable instance instFintypeF16 : Fintype F16 := Fintype.ofFinite F16
noncomputable instance instDecEqF16 : DecidableEq F16 := Classical.decEq F16

noncomputable def subfieldF4 : Subfield F16 where
  carrier := {x : F16 | x ^ 4 = x}
  mul_mem' := fun {a b} ha hb => by change (a * b) ^ 4 = a * b; rw [mul_pow, ha, hb]
  one_mem' := by change (1 : F16) ^ 4 = 1; simp
  add_mem' := fun {a b} ha hb => by
    change (a + b) ^ 4 = a + b
    have h2 : (a + b) ^ 2 = a ^ 2 + b ^ 2 := add_pow_char a b 2
    have h4 : (a + b) ^ 4 = a ^ 4 + b ^ 4 := by
      calc (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
        _ = (a ^ 2 + b ^ 2) ^ 2 := by rw [h2]
        _ = (a ^ 2) ^ 2 + (b ^ 2) ^ 2 := add_pow_char (a ^ 2) (b ^ 2) 2
        _ = a ^ 4 + b ^ 4 := by ring
    rw [h4, ha, hb]
  zero_mem' := by change (0 : F16) ^ 4 = 0; simp
  neg_mem' := fun {a} ha => by
    change (-a) ^ 4 = -a
    have hchar2 : (-a : F16) = a := CharTwo.neg_eq a
    rw [hchar2, ha]
  inv_mem' := fun {a} ha => by
    change a⁻¹ ^ 4 = a⁻¹
    rw [inv_pow, ha]

noncomputable instance instFintypeF4 : Fintype subfieldF4 := Fintype.ofFinite subfieldF4
noncomputable instance instDecEqF4 : DecidableEq subfieldF4 := Classical.decEq subfieldF4

lemma card_F16 : Fintype.card F16 = 16 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by decide)]
  norm_num

lemma exists_prim_F16 : ∃ α : F16ˣ, orderOf α = 15 := by
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := F16ˣ)
  refine ⟨α, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hα, Nat.card_eq_fintype_card, Fintype.card_units, card_F16]

lemma card_subfieldF4 : Fintype.card subfieldF4 = 4 := by
  obtain ⟨α, hα⟩ := exists_prim_F16
  have htop : Subgroup.zpowers α = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hα, Nat.card_eq_fintype_card, Fintype.card_units, card_F16]
  have hord5 : orderOf (α ^ 5) = 3 := by
    rw [orderOf_pow, hα]
    norm_num
  have hmem_iff : ∀ u : F16ˣ, ((u : F16) ^ 4 = (u : F16)) ↔ u ∈ Subgroup.zpowers (α ^ 5) := by
    intro u
    have hpow3 : ((u : F16) ^ 4 = (u : F16)) ↔ u ^ 3 = 1 := by
      constructor
      · intro h
        apply Units.ext
        have hu0 : (u : F16) ≠ 0 := u.ne_zero
        apply mul_right_cancel₀ hu0
        simpa [pow_succ] using h
      · intro h
        have h' : (u : F16) ^ 3 = 1 := congrArg Units.val h
        calc (u : F16) ^ 4 = (u : F16) ^ 3 * (u : F16) := by ring
          _ = 1 * (u : F16) := by rw [h']
          _ = (u : F16) := one_mul _
    rw [hpow3]
    constructor
    · intro hu3
      have hu_mem : u ∈ Subgroup.zpowers α := by rw [htop]; trivial
      rcases Subgroup.mem_zpowers_iff.mp hu_mem with ⟨k, hk⟩
      have h15 : (15 : ℤ) ∣ k * 3 := by
        rw [show (15 : ℤ) = (orderOf α : ℤ) by rw [hα]; norm_num]
        apply orderOf_dvd_iff_zpow_eq_one.mpr
        rw [zpow_mul, hk, zpow_ofNat, hu3]
      rcases h15 with ⟨t, ht⟩
      have h5 : k = 5 * t := by omega
      refine Subgroup.mem_zpowers_iff.mpr ⟨t, ?_⟩
      rw [← zpow_natCast, ← zpow_mul, show ((5 : ℕ) : ℤ) * t = k by omega, hk]
    · intro hu
      rcases Subgroup.mem_zpowers_iff.mp hu with ⟨t, rfl⟩
      rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
      have hmul15 : ((5 : ℕ) : ℤ) * t * ((3 : ℕ) : ℤ) = ((15 : ℕ) : ℤ) * t := by ring
      rw [← mul_assoc, hmul15, zpow_mul, zpow_natCast, ← hα, pow_orderOf_eq_one, one_zpow]
  have hset : (Finset.univ : Finset subfieldF4).card =
      1 + (Finset.univ.filter fun u : F16ˣ => u ∈ Subgroup.zpowers (α ^ 5)).card := by
    have hsplit : (Finset.univ : Finset subfieldF4).card =
        1 + ((Finset.univ : Finset subfieldF4).erase 0).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0)]
      have hpos : 0 < (Finset.univ : Finset subfieldF4).card := Finset.card_pos.mpr ⟨0, Finset.mem_univ 0⟩
      omega
    rw [hsplit]
    congr 1
    refine Finset.card_bij (fun (x : subfieldF4) hx =>
      Units.mk0 (x : F16) (fun h0 => (Finset.mem_erase.mp hx).1 (Subtype.ext h0))) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hmem_iff]
      exact x.2
    · intro x1 hx1 x2 hx2 hEq
      exact Subtype.ext (congrArg Units.val hEq)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hu4 : (u : F16) ^ 4 = (u : F16) := (hmem_iff u).mpr hu
      refine ⟨⟨(u : F16), hu4⟩, Finset.mem_erase.mpr ⟨fun h0 => u.ne_zero (congrArg Subtype.val h0), Finset.mem_univ _⟩, ?_⟩
      ext; rfl
  rw [← Finset.card_univ, hset]
  have hcard5 : (Finset.univ.filter fun u : F16ˣ => u ∈ Subgroup.zpowers (α ^ 5)).card = 3 := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_zpowers, hord5]
  rw [hcard5]

lemma exists_αq_F4 (α : F16ˣ) (hα : orderOf α = 15) :
    ∃ αq : subfieldF4ˣ, algebraMap subfieldF4 F16 (αq : subfieldF4) = ((α ^ 5 : F16ˣ) : F16) := by
  have h4 : ((α ^ 5 : F16ˣ) : F16) ^ 4 = ((α ^ 5 : F16ˣ) : F16) := by
    have h15 : (α ^ 5) ^ 3 = 1 := by
      rw [← pow_mul, show 5 * 3 = orderOf α by rw [hα], pow_orderOf_eq_one]
    have h15' : ((α ^ 5 : F16ˣ) : F16) ^ 3 = 1 := congrArg Units.val h15
    calc ((α ^ 5 : F16ˣ) : F16) ^ 4 = ((α ^ 5 : F16ˣ) : F16) ^ 3 * ((α ^ 5 : F16ˣ) : F16) := by ring
      _ = 1 * ((α ^ 5 : F16ˣ) : F16) := by rw [h15']
      _ = ((α ^ 5 : F16ˣ) : F16) := one_mul _
  let x : subfieldF4 := ⟨((α ^ 5 : F16ˣ) : F16), h4⟩
  have hx0 : x ≠ 0 := fun h => (α ^ 5).ne_zero (congrArg Subtype.val h)
  exact ⟨Units.mk0 x hx0, rfl⟩

lemma list_sum_map_const {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    ring

lemma list_sum_flatMap_const {α β : Type*} (l : List α) (g : α → List β) (k c : ℕ)
    (hk : ∀ a ∈ l, (g a).length = k) :
    ((l.flatMap g).map fun _ => c).sum = l.length * k * c := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append]
    rw [list_sum_map_const, hk a (List.mem_cons_self ..),
      ih (fun b hb => hk b (List.mem_cons_of_mem a hb))]
    simp only [List.length_cons]
    ring

lemma list_sum_finRange_flatMap_const (a b c : ℕ) :
    ((List.finRange a).flatMap fun _ => (List.finRange b).map fun _ => c).sum = a * b * c := by
  have h1 : ((List.finRange a).flatMap fun _ => (List.finRange b).map fun _ => c) =
      ((List.finRange a).flatMap fun _ => List.finRange b).map fun _ => c := by
    simp [List.map_flatMap]
  rw [h1, list_sum_flatMap_const (k := b) (hk := fun _ _ => by simp)]
  simp

lemma list_sum_finRange_flatMap3_const (a b d c : ℕ) :
    ((List.finRange a).flatMap fun _ => (List.finRange b).flatMap fun _ =>
      (List.finRange d).map fun _ => c).sum = a * b * d * c := by
  have haux : ∀ (l : List (Fin a)),
      (l.flatMap fun _ => (List.finRange b).flatMap fun _ =>
        (List.finRange d).map fun _ => c).sum = l.length * (b * d * c) := by
    intro l
    induction l with
    | nil => simp
    | cons _ tl ih =>
      simp only [List.flatMap_cons, List.sum_append, list_sum_finRange_flatMap_const, ih, List.length_cons]
      ring
  rw [haux, List.length_finRange]
  ring

-- ============================================================
-- Refutations of Claims 7, 8, 9, 10
-- ============================================================

noncomputable instance instAlgebraZMod2F4 : Algebra (ZMod 2) subfieldF4 :=
  ZMod.algebra subfieldF4 2

lemma isScalarTower_ZMod2_F4_F16 :
    @IsScalarTower (ZMod 2) subfieldF4 F16
      instAlgebraZMod2F4.toSMul Algebra.toSMul Algebra.toSMul := by
  let _ : Algebra (ZMod 2) subfieldF4 := instAlgebraZMod2F4
  refine IsScalarTower.of_algebraMap_eq fun x => ?_
  have hx : x = 0 ∨ x = 1 := by
    have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    exact this x
  rcases hx with rfl | rfl <;> simp

theorem refute_claim_7 : ¬ claim_7 := by
  intro h7
  obtain ⟨α, hα⟩ := exists_prim_F16
  have hinst := @h7 2 2 2 _ (by omega) (by omega) subfieldF4 F16 _ _ _ _ _ _
    instAlgebraZMod2F4 _ _ isScalarTower_ZMod2_F4_F16
    card_subfieldF4 card_F16 α hα 5 3 3 5 (by decide) (by decide) (by decide) (Or.inl (by decide))
  have hcard_eq := card_eq_sum_of_weightDist _ _ hinst
  have hsum_t1 :
      ((table1Entries 2 (2 ^ 2) ((2 ^ 2) ^ 2) 5 3
        (((2 ^ 2) ^ 2 - 1) / (2 ^ 2 - 1)) 3 5
        (Nat.gcd (((2 ^ 2) ^ 2 - 1) / (2 ^ 2 - 1)) 3)
        (Nat.gcd (((2 ^ 2) ^ 2 - 1) / (2 ^ 2 - 1)) 5)
        (Nat.gcd ((((2 ^ 2) ^ 2 - 1) / (2 ^ 2 - 1)) * 5 /
          Nat.gcd (((2 ^ 2) ^ 2 - 1) / (2 ^ 2 - 1)) 5) 3) α).map Prod.snd).sum = 256 := by
    have h1 : ((2 ^ 2) ^ 2 - 1) / (2 ^ 2 - 1) = 5 := by decide
    have h2 : Nat.gcd 5 3 = 1 := by decide
    have h3 : Nat.gcd 5 5 = 5 := by decide
    have h4 : Nat.gcd (5 * 5 / 5) 3 = 1 := by decide
    rw [h1, h2, h3, h4]
    simp only [table1Entries, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      List.map_flatMap, list_sum_map_const, list_sum_finRange_flatMap_const, List.length_finRange]
    norm_num
  rw [hsum_t1] at hcard_eq
  obtain ⟨αq, hαq⟩ := exists_αq_F4 α hα
  let Φ : F16 × subfieldF4 → (Fin 15 → subfieldF4) := fun p i =>
    Algebra.trace subfieldF4 F16 (p.1 * (((α ^ 3 : F16ˣ) ^ (i : ℕ) : F16ˣ) : F16)) +
      p.2 * (αq : subfieldF4) ^ (i : ℕ)
  have hsub : cyclicCode (Fq := subfieldF4) (5 * 3) ![α ^ 3, α ^ 5] ⊆ Finset.univ.image Φ := by
    intro c hc
    simp only [cyclicCode, Finset.mem_image, Finset.mem_univ, true_and] at hc ⊢
    rcases hc with ⟨a, rfl⟩
    refine ⟨(a 0, Algebra.trace subfieldF4 F16 (a 1)), ?_⟩
    ext i
    simp only [Φ, codeword, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add]
    congr 1
    have hg2 : (((α ^ 5 : F16ˣ) ^ (i : ℕ) : F16ˣ) : F16) =
        algebraMap subfieldF4 F16 ((αq : subfieldF4) ^ (i : ℕ)) := by
      rw [map_pow, hαq]
      simp
    rw [hg2, mul_comm (a 1), trace_algebraMap_mul_eq]
    ring
  have hle : (cyclicCode (Fq := subfieldF4) (5 * 3) ![α ^ 3, α ^ 5]).card ≤ 64 := by
    calc (cyclicCode (Fq := subfieldF4) (5 * 3) ![α ^ 3, α ^ 5]).card
        ≤ (Finset.univ.image Φ).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (F16 × subfieldF4)).card := Finset.card_image_le
      _ = Fintype.card F16 * Fintype.card subfieldF4 := by simp
      _ = 64 := by rw [card_F16, card_subfieldF4]
  omega

theorem refute_claim_8 : ¬ claim_8 := by
  intro h8
  obtain ⟨α, hα⟩ := exists_prim_F16
  obtain ⟨αq, hαq⟩ := exists_αq_F4 α hα
  have hinst := @h8 2 2 2 _ (by omega) (by omega) subfieldF4 F16 _ _ _ _ _ _
    instAlgebraZMod2F4 _ _ isScalarTower_ZMod2_F4_F16
    card_subfieldF4 card_F16 α hα αq (by simpa using hαq) 3 5 (by decide) (by decide)
  have hcard_eq := card_eq_sum_of_weightDist _ _ hinst
  have hsum_t2 :
      ((table2Entries 2 (2 ^ 2) ((2 ^ 2) ^ 2) 3 (((2 ^ 2) ^ 2 - 1) / (2 ^ 2 - 1)) 5
        (Nat.gcd (((2 ^ 2) ^ 2 - 1) / (2 ^ 2 - 1)) 5) α αq).map Prod.snd).sum = 64 := by
    have h1 : ((2 ^ 2) ^ 2 - 1) / (2 ^ 2 - 1) = 5 := by decide
    have h2 : Nat.gcd 5 5 = 5 := by decide
    rw [h1, h2]
    simp only [table2Entries, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      List.map_flatMap, list_sum_map_const, list_sum_finRange_flatMap_const, List.length_finRange]
    norm_num
  rw [hsum_t2] at hcard_eq
  let Φ : subfieldF4 × subfieldF4 → (Fin 3 → subfieldF4) := fun p i =>
    p.1 + p.2 * (αq : subfieldF4) ^ (i : ℕ)
  have hsub : cyclicCode (Fq := subfieldF4) 3 ![1, α ^ 5] ⊆ Finset.univ.image Φ := by
    intro c hc
    simp only [cyclicCode, Finset.mem_image, Finset.mem_univ, true_and] at hc ⊢
    rcases hc with ⟨a, rfl⟩
    refine ⟨(Algebra.trace subfieldF4 F16 (a 0), Algebra.trace subfieldF4 F16 (a 1)), ?_⟩
    ext i
    simp only [Φ, codeword, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_pow, Units.val_one, mul_one, map_add]
    congr 1
    have hg2 : (((α ^ 5 : F16ˣ) ^ (i : ℕ) : F16ˣ) : F16) =
        algebraMap subfieldF4 F16 ((αq : subfieldF4) ^ (i : ℕ)) := by
      rw [map_pow, hαq]; simp
    rw [hg2, mul_comm (a 1), trace_algebraMap_mul_eq]
    ring
  have hle : (cyclicCode (Fq := subfieldF4) 3 ![1, α ^ 5]).card ≤ 16 := by
    calc (cyclicCode (Fq := subfieldF4) 3 ![1, α ^ 5]).card
        ≤ (Finset.univ.image Φ).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (subfieldF4 × subfieldF4)).card := Finset.card_image_le
      _ = Fintype.card subfieldF4 * Fintype.card subfieldF4 := by simp
      _ = 16 := by rw [card_subfieldF4]
  omega

theorem refute_claim_9 : ¬ claim_9 := by
  intro h9
  obtain ⟨α, hα⟩ := exists_prim_F16
  obtain ⟨αq, hαq⟩ := exists_αq_F4 α hα
  have hinst := @h9 2 2 2 _ (by omega) (by omega) subfieldF4 F16 _ _ _ _ _ _
    instAlgebraZMod2F4 _ _ isScalarTower_ZMod2_F4_F16
    card_subfieldF4 card_F16 α hα αq (by simpa using hαq) 5 3 3 5
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hcard_eq := card_eq_sum_of_weightDist _ _ hinst
  have hsum_t3 :
      ((table3Entries 2 (2 ^ 2) ((2 ^ 2) ^ 2) 5 3
        (((2 ^ 2) ^ 2 - 1) / (2 ^ 2 - 1)) 3 5
        (Nat.gcd (((2 ^ 2) ^ 2 - 1) / (2 ^ 2 - 1)) 3)
        (Nat.gcd (((2 ^ 2) ^ 2 - 1) / (2 ^ 2 - 1)) 5)
        (Nat.gcd ((((2 ^ 2) ^ 2 - 1) / (2 ^ 2 - 1)) * 5 /
          Nat.gcd (((2 ^ 2) ^ 2 - 1) / (2 ^ 2 - 1)) 5) 3) α αq).map Prod.snd).sum = 1024 := by
    have h1 : ((2 ^ 2) ^ 2 - 1) / (2 ^ 2 - 1) = 5 := by decide
    have h2 : Nat.gcd 5 3 = 1 := by decide
    have h3 : Nat.gcd 5 5 = 5 := by decide
    have h4 : Nat.gcd (5 * 5 / 5) 3 = 1 := by decide
    rw [h1, h2, h3, h4]
    simp only [table3Entries, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      List.map_flatMap, list_sum_map_const, list_sum_finRange_flatMap_const,
      list_sum_finRange_flatMap3_const, List.length_finRange]
    norm_num
  rw [hsum_t3] at hcard_eq
  let Φ : F16 × subfieldF4 × subfieldF4 → (Fin 15 → subfieldF4) := fun p i =>
    Algebra.trace subfieldF4 F16 (p.1 * (((α ^ 3 : F16ˣ) ^ (i : ℕ) : F16ˣ) : F16)) +
      p.2.1 * (αq : subfieldF4) ^ (i : ℕ) + p.2.2
  have hsub : cyclicCode (Fq := subfieldF4) (5 * 3) ![α ^ 3, α ^ 5, 1] ⊆ Finset.univ.image Φ := by
    intro c hc
    simp only [cyclicCode, Finset.mem_image, Finset.mem_univ, true_and] at hc ⊢
    rcases hc with ⟨a, rfl⟩
    refine ⟨(a 0, Algebra.trace subfieldF4 F16 (a 1), Algebra.trace subfieldF4 F16 (a 2)), ?_⟩
    ext i
    simp only [Φ, codeword, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_pow, Units.val_one, mul_one, map_add]
    have hg2 : (((α ^ 5 : F16ˣ) ^ (i : ℕ) : F16ˣ) : F16) =
        algebraMap subfieldF4 F16 ((αq : subfieldF4) ^ (i : ℕ)) := by
      rw [map_pow, hαq]; simp
    rw [hg2, mul_comm (a 1), trace_algebraMap_mul_eq]
    ring
  have hle : (cyclicCode (Fq := subfieldF4) (5 * 3) ![α ^ 3, α ^ 5, 1]).card ≤ 256 := by
    calc (cyclicCode (Fq := subfieldF4) (5 * 3) ![α ^ 3, α ^ 5, 1]).card
        ≤ (Finset.univ.image Φ).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (F16 × subfieldF4 × subfieldF4)).card := Finset.card_image_le
      _ = Fintype.card F16 * (Fintype.card subfieldF4 * Fintype.card subfieldF4) := by simp
      _ = 256 := by rw [card_F16, card_subfieldF4]
  omega

theorem refute_claim_10 : ¬ claim_10 := by
  intro h10
  obtain ⟨α, hα⟩ := exists_prim_F16
  have hinst := h10 4 (by decide) F16 card_F16 α hα 5 3 3 5
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hcard_eq := card_eq_sum_of_weightDist _ _ hinst
  have hsum_t4 :
      ((table4Entries 2 (2 ^ 4) 5 3 3 5 α).map Prod.snd).sum = 152 := by
    simp only [table4Entries, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      List.map_flatMap, list_sum_map_const, list_sum_finRange_flatMap_const, List.length_finRange]
    norm_num
  rw [hsum_t4] at hcard_eq
  -- Show C is the image of a ZMod 2-linear map, hence its cardinality is a power of 2!
  let L : (Fin 3 → F16) →ₗ[ZMod 2] (Fin 15 → ZMod 2) :=
    { toFun := codeword (Fq := ZMod 2) 15 ![α ^ 3, α ^ 5, 1]
      map_add' := fun a b => by
        ext i
        simp only [codeword, Pi.add_apply, add_mul, Finset.sum_add_distrib, map_add]
      map_smul' := fun c a => by
        ext i
        simp only [codeword, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
          Algebra.smul_def, mul_assoc, ← Finset.mul_sum, trace_algebraMap_mul_eq] }
  have hC_eq_range : (cyclicCode (Fq := ZMod 2) (5 * 3) ![α ^ 3, α ^ 5, 1] : Set (Fin 15 → ZMod 2)) =
      (LinearMap.range L : Set (Fin 15 → ZMod 2)) := by
    ext v
    simp only [cyclicCode, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
      SetLike.mem_coe, LinearMap.mem_range, L, LinearMap.coe_mk, AddHom.coe_mk]
  have hcard_pow2 : ∃ k : ℕ, (cyclicCode (Fq := ZMod 2) (5 * 3) ![α ^ 3, α ^ 5, 1]).card = 2 ^ k := by
    classical
    refine ⟨Module.finrank (ZMod 2) (LinearMap.range L), ?_⟩
    have h1 : (cyclicCode (Fq := ZMod 2) (5 * 3) ![α ^ 3, α ^ 5, 1]).card =
        Nat.card (LinearMap.range L) := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun v => by
        change v ∈ (cyclicCode (Fq := ZMod 2) (5 * 3) ![α ^ 3, α ^ 5, 1] : Set _) ↔
          v ∈ (LinearMap.range L : Set _)
        rw [hC_eq_range])
    rw [h1, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  rcases hcard_pow2 with ⟨k, hk⟩
  rw [hcard_eq] at hk
  -- 152 is not a power of 2: 2^7 = 128 < 152 < 256 = 2^8
  have hk_lt : k < 8 := by
    by_contra hge
    push Not at hge
    have : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
    omega
  interval_cases k <;> norm_num at hk

-- ============================================================
-- Refutation of Claim 3 (Lemma 2.3)
-- ============================================================

abbrev R7 := QuadraticAlgebra ℤ (-2) 1

def normR7 (x : R7) : ℤ := x.re ^ 2 + x.re * x.im + 2 * x.im ^ 2

lemma normR7_mul (x y : R7) : normR7 (x * y) = normR7 x * normR7 y := by
  simp only [normR7, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  ring

lemma normR7_nonneg (x : R7) : 0 ≤ normR7 x := by
  have h : 4 * normR7 x = (2 * x.re + x.im) ^ 2 + 7 * x.im ^ 2 := by
    simp only [normR7]; ring
  nlinarith [sq_nonneg (2 * x.re + x.im), sq_nonneg x.im]

lemma normR7_eq_zero_iff (x : R7) : normR7 x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have h : 4 * normR7 x = (2 * x.re + x.im) ^ 2 + 7 * x.im ^ 2 := by
      simp only [normR7]; ring
    have him : x.im = 0 := by nlinarith [sq_nonneg (2 * x.re + x.im), sq_nonneg x.im]
    have hre : x.re = 0 := by nlinarith [sq_nonneg (2 * x.re + x.im)]
    ext <;> simp [hre, him]
  · rintro rfl; simp [normR7]

lemma isDomain_R7 : IsDomain R7 := by
  have hnz : NoZeroDivisors R7 := ⟨fun {x y} hxy => by
    have h : normR7 x * normR7 y = 0 := by
      rw [← normR7_mul, hxy]
      simp [normR7]
    rcases mul_eq_zero.mp h with hx | hy
    · left; exact (normR7_eq_zero_iff x).mp hx
    · right; exact (normR7_eq_zero_iff y).mp hy⟩
  exact @NoZeroDivisors.to_isDomain R7 _ ⟨⟨0, 1, by decide⟩⟩ hnz

lemma exists_quot_rem_R7 (a b : R7) (hb : b ≠ 0) :
    ∃ q : R7, normR7 (a - q * b) < normR7 b := by
  let b' : R7 := ⟨b.re + b.im, -b.im⟩
  have hbb' : b * b' = ⟨normR7 b, 0⟩ := by
    ext <;> simp [b', normR7] <;> ring
  have hnb' : normR7 b' = normR7 b := by simp [b', normR7]; ring
  let d : ℤ := normR7 b
  have hd : 0 < d := lt_of_le_of_ne (normR7_nonneg b) (Ne.symm (mt (normR7_eq_zero_iff b).mp hb))
  let c : R7 := a * b'
  let q2 : ℤ := (2 * c.im + d) / (2 * d)
  let r2 : ℤ := c.im - q2 * d
  have hr2 : |2 * r2| ≤ d := by
    have hdiv := Int.mul_ediv_add_emod (2 * c.im + d) (2 * d)
    have hm1 := Int.emod_nonneg (2 * c.im + d) (show (2 * d : ℤ) ≠ 0 by omega)
    have hm2 := Int.emod_lt_of_pos (2 * c.im + d) (show (0 : ℤ) < 2 * d by omega)
    rw [abs_le]; constructor <;> dsimp [r2, q2] <;> linarith
  let q1 : ℤ := (2 * c.re + r2 + d) / (2 * d)
  let r1 : ℤ := c.re - q1 * d
  have hr1 : |2 * r1 + r2| ≤ d := by
    have hdiv := Int.mul_ediv_add_emod (2 * c.re + r2 + d) (2 * d)
    have hm1 := Int.emod_nonneg (2 * c.re + r2 + d) (show (2 * d : ℤ) ≠ 0 by omega)
    have hm2 := Int.emod_lt_of_pos (2 * c.re + r2 + d) (show (0 : ℤ) < 2 * d by omega)
    rw [abs_le]; constructor <;> dsimp [r1, q1] <;> linarith
  refine ⟨⟨q1, q2⟩, ?_⟩
  have hmul : normR7 (a - ⟨q1, q2⟩ * b) * d = normR7 (c - ⟨q1, q2⟩ * ⟨d, 0⟩) := by
    have : normR7 (a - ⟨q1, q2⟩ * b) * normR7 b' = normR7 ((a - ⟨q1, q2⟩ * b) * b') :=
      (normR7_mul _ _).symm
    rw [hnb'] at this
    rw [this, sub_mul, mul_assoc, hbb']
  have hcr : c - ⟨q1, q2⟩ * ⟨d, 0⟩ = ⟨r1, r2⟩ := by
    ext <;> simp [r1, r2]
  rw [hcr] at hmul
  have h4 : 4 * normR7 ⟨r1, r2⟩ = (2 * r1 + r2) ^ 2 + 7 * r2 ^ 2 := by
    simp only [normR7]; ring
  have hsq1 : (2 * r1 + r2) ^ 2 ≤ d ^ 2 := by nlinarith [abs_le.mp hr1]
  have hsq2 : (2 * r2) ^ 2 ≤ d ^ 2 := by nlinarith [abs_le.mp hr2]
  have hlt : 16 * normR7 ⟨r1, r2⟩ < 16 * d ^ 2 := by nlinarith
  nlinarith

lemma isPrincipalIdealRing_R7 : IsPrincipalIdealRing R7 := by
  classical
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · rw [hI]; exact bot_isPrincipal
  · have hex : ∃ n : ℕ, ∃ b ∈ I, b ≠ 0 ∧ (normR7 b).natAbs = n := by
      have : ∃ b ∈ I, b ≠ 0 := by
        by_contra h
        push Not at h
        apply hI
        ext x
        simp only [Submodule.mem_bot]
        exact ⟨h x, fun hx => hx ▸ I.zero_mem⟩
      rcases this with ⟨b, hbI, hb0⟩
      exact ⟨(normR7 b).natAbs, b, hbI, hb0, rfl⟩
    let n0 := Nat.find hex
    rcases Nat.find_spec hex with ⟨b, hbI, hb0, hbn⟩
    refine ⟨b, ?_⟩
    ext a
    rw [Ideal.mem_span_singleton]
    constructor
    · intro haI
      rcases exists_quot_rem_R7 a b hb0 with ⟨q, hq⟩
      have hrI : a - q * b ∈ I := I.sub_mem haI (I.mul_mem_left q hbI)
      by_cases hr0 : a - q * b = 0
      · exact ⟨q, by rw [mul_comm]; exact sub_eq_zero.mp hr0⟩
      · exfalso
        have hlt : (normR7 (a - q * b)).natAbs < n0 := by
          have hnn1 := normR7_nonneg (a - q * b)
          have hnn2 := normR7_nonneg b
          omega
        exact Nat.find_min hex hlt ⟨a - q * b, hrI, hr0, rfl⟩
    · rintro ⟨q, rfl⟩
      exact I.mul_mem_right q hbI

lemma isIntegral_R7 (x : R7) : IsIntegral ℤ x := by
  refine ⟨Polynomial.X ^ 2 + Polynomial.C (-(2 * x.re + x.im)) * Polynomial.X + Polynomial.C (normR7 x), ?_, ?_⟩
  · have hdeg1 : (Polynomial.C (-(2 * x.re + x.im)) * Polynomial.X + Polynomial.C (normR7 x)).degree <
        (Polynomial.X ^ 2 : Polynomial ℤ).degree := by
      rw [Polynomial.degree_X_pow]
      calc (Polynomial.C (-(2 * x.re + x.im)) * Polynomial.X + Polynomial.C (normR7 x)).degree
          ≤ max (Polynomial.C (-(2 * x.re + x.im)) * Polynomial.X).degree (Polynomial.C (normR7 x)).degree :=
            Polynomial.degree_add_le _ _
        _ < (2 : WithBot ℕ) := by
            rw [max_lt_iff]
            constructor
            · calc (Polynomial.C (-(2 * x.re + x.im)) * Polynomial.X).degree
                  ≤ (Polynomial.C (-(2 * x.re + x.im))).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
                _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
                _ < 2 := by decide
            · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    rw [add_assoc]
    exact (Polynomial.monic_X_pow 2).add_of_left hdeg1
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      Polynomial.eval₂_C, pow_two]
    have hcast : ∀ z : ℤ, algebraMap ℤ R7 z = ⟨z, 0⟩ := fun z => by
      change (z : R7) = ⟨z, 0⟩
      ext <;> simp
    rw [hcast, hcast]
    ext
    · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_zero, normR7]
      ring
    · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_zero, normR7]
      ring

lemma exists_K_sqrt_neg7 :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 2 ∧ (∃ s : K, s ^ 2 = -(7 : K)) ∧ NumberField.classNumber K = 1 := by
  have : IsDomain R7 := isDomain_R7
  have : IsPrincipalIdealRing R7 := isPrincipalIdealRing_R7
  let K := FractionRing R7
  have hchar : CharZero K := by
    have : CharZero R7 := ⟨fun a b h => by
      have := congrArg QuadraticAlgebra.re h
      simpa using this⟩
    infer_instance
  let _ : Algebra ℚ K := DivisionRing.toRatAlgebra
  have hspan : ⊤ ≤ Submodule.span ℚ ({(1 : K), algebraMap R7 K ⟨0, 1⟩} : Set K) := by
    intro z _
    rcases IsFractionRing.div_surjective (A := R7) z with ⟨a, b, hb, rfl⟩
    let b' : R7 := ⟨b.re + b.im, -b.im⟩
    have hbb' : b * b' = ⟨normR7 b, 0⟩ := by ext <;> simp [b', normR7] <;> ring
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hnb : normR7 b ≠ 0 := mt (normR7_eq_zero_iff b).mp hb0
    let c : R7 := a * b'
    have hceq : (algebraMap R7 K a) / (algebraMap R7 K b) =
        ((c.re : ℚ) / (normR7 b : ℚ)) • (1 : K) + ((c.im : ℚ) / (normR7 b : ℚ)) • algebraMap R7 K ⟨0, 1⟩ := by
      have hbK : algebraMap R7 K b ≠ 0 := by
        intro h; exact hb0 (IsFractionRing.injective R7 K (by simpa using h))
      have hdK : (normR7 b : K) ≠ 0 := by exact_mod_cast hnb
      rw [div_eq_iff hbK]
      have h1 : algebraMap R7 K c = (c.re : K) + (c.im : K) * algebraMap R7 K ⟨0, 1⟩ := by
        have hc : c = (c.re : R7) + (c.im : R7) * ⟨0, 1⟩ := by ext <;> simp
        conv_lhs => rw [hc]
        rw [map_add, map_mul, map_intCast, map_intCast]
      have h2 : algebraMap R7 K b * algebraMap R7 K b' = (normR7 b : K) := by
        rw [← map_mul, hbb']
        have : (⟨normR7 b, 0⟩ : R7) = (normR7 b : R7) := by ext <;> simp
        rw [this, map_intCast]
      have h3 : (algebraMap R7 K a) * (normR7 b : K) =
          (algebraMap R7 K c) * (algebraMap R7 K b) := by
        calc algebraMap R7 K a * (normR7 b : K)
            = algebraMap R7 K a * (algebraMap R7 K b * algebraMap R7 K b') := by rw [h2]
          _ = (algebraMap R7 K a * algebraMap R7 K b') * algebraMap R7 K b := by ring
          _ = algebraMap R7 K c * algebraMap R7 K b := by rw [← map_mul]
      apply mul_right_cancel₀ hdK
      rw [h3, h1]
      simp only [Algebra.smul_def, map_div₀, map_intCast]
      field_simp [hdK]
    rw [hceq]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have htop_eq : Submodule.span ℚ ({(1 : K), algebraMap R7 K ⟨0, 1⟩} : Set K) = ⊤ :=
    top_unique hspan
  have hfd : FiniteDimensional ℚ K := by
    change Module.Finite ℚ K
    rw [Module.finite_def]
    exact ⟨{(1 : K), algebraMap R7 K ⟨0, 1⟩}, by simpa using htop_eq⟩
  let _ : NumberField K := ⟨⟩
  have hs : (algebraMap R7 K ⟨-1, 2⟩) ^ 2 = -(7 : K) := by
    have h7 : (⟨-1, 2⟩ : R7) ^ 2 = (-7 : R7) := by ext <;> decide
    rw [← map_pow, h7, map_neg, map_ofNat]
  have hli : LinearIndependent ℚ ![(1 : K), algebraMap R7 K ⟨0, 1⟩] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : (g 0 : K) + (g 1 : K) * algebraMap R7 K ⟨0, 1⟩ = 0 := by
      simpa [Fin.sum_univ_two, Algebra.smul_def] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have h1K : (g 1 : K) ≠ 0 := by exact_mod_cast h1
      have hw : algebraMap R7 K ⟨0, 1⟩ = -((g 0 : K) / (g 1 : K)) := by
        apply mul_left_cancel₀ h1K
        have : (g 1 : K) * -((g 0 : K) / (g 1 : K)) = -(g 0 : K) := by field_simp [h1K]
        linear_combination h0 - this
      have h2w : algebraMap R7 K ⟨-1, 2⟩ = (-1 : K) + 2 * algebraMap R7 K ⟨0, 1⟩ := by
        have h : (⟨-1, 2⟩ : R7) = (-1 : R7) + 2 * ⟨0, 1⟩ := by ext <;> decide
        rw [h, map_add, map_neg, map_one, map_mul, map_ofNat]
      have hsq : (-7 : K) = ((-1 - 2 * (g 0 / g 1) : ℚ) : K) ^ 2 := by
        rw [← hs, h2w, hw]
        push_cast; ring
      have hrat : (-7 : ℚ) = (-1 - 2 * (g 0 / g 1)) ^ 2 := by
        apply Rat.cast_injective (α := K)
        rw [Rat.cast_neg, Rat.cast_ofNat, Rat.cast_pow]
        exact hsq
      nlinarith [sq_nonneg (-1 - 2 * (g 0 / g 1))]
    fin_cases i
    · simp only [hg1, Rat.cast_zero, zero_mul, add_zero] at h0
      exact Rat.cast_injective (α := K) (by simpa using h0)
    · exact hg1
  have hfin : Module.finrank ℚ K = 2 := by
    have hle : Module.finrank ℚ K ≤ 2 := by
      calc Module.finrank ℚ K = Module.finrank ℚ (⊤ : Submodule ℚ K) := (finrank_top ℚ K).symm
        _ ≤ Module.finrank ℚ (Submodule.span ℚ ({(1 : K), algebraMap R7 K ⟨0, 1⟩} : Set K)) :=
          Submodule.finrank_mono hspan
        _ ≤ ({(1 : K), algebraMap R7 K ⟨0, 1⟩} : Finset K).card := by
          simpa using finrank_span_le_card ({(1 : K), algebraMap R7 K ⟨0, 1⟩} : Set K)
        _ ≤ 2 := Finset.card_le_two
    have hge : 2 ≤ Module.finrank ℚ K := by
      simpa using hli.fintype_card_le_finrank
    omega
  have hring : IsPrincipalIdealRing (𝓞 K) := by
    have halg_eq : (Ring.toIntAlgebra K : Algebra ℤ K) = OreLocalization.instAlgebra :=
      Subsingleton.elim _ _
    have hInt : ∀ x : R7, algebraMap R7 K x ∈ integralClosure ℤ K := fun x => by
      rcases isIntegral_R7 x with ⟨P, hPmon, hPeval⟩
      refine ⟨P, hPmon, ?_⟩
      have hcomp : Polynomial.eval₂ (algebraMap ℤ K) (algebraMap R7 K x) P =
          algebraMap R7 K (Polynomial.eval₂ (algebraMap ℤ R7) x P) := by
        rw [Polynomial.hom_eval₂]
        congr 1
      rw [hcomp, hPeval, map_zero]
    have hmem : ∀ z : 𝓞 K, ∃ x : R7, algebraMap R7 K x = z.1 := by
      intro ⟨z, hz⟩
      rcases hz with ⟨P, hPmon, hPeval⟩
      have hzR : IsIntegral R7 z := by
        refine ⟨P.map (algebraMap ℤ R7), hPmon.map _, ?_⟩
        rw [Polynomial.eval₂_map]
        have hcomp : (algebraMap R7 K).comp (algebraMap ℤ R7) =
            @algebraMap ℤ K _ _ (Ring.toIntAlgebra K) := by
          ext n; simp
        rw [hcomp]
        exact hPeval
      exact IsIntegrallyClosed.isIntegral_iff.mp hzR
    let f : R7 →+* 𝓞 K :=
      { toFun := fun x => ⟨algebraMap R7 K x, by rw [← halg_eq] at hInt; exact hInt x⟩
        map_one' := Subtype.ext (map_one (algebraMap R7 K))
        map_mul' := fun x y => Subtype.ext (map_mul (algebraMap R7 K) x y)
        map_zero' := Subtype.ext (map_zero (algebraMap R7 K))
        map_add' := fun x y => Subtype.ext (map_add (algebraMap R7 K) x y) }
    have hf : Function.Surjective f := fun z => by
      rcases hmem z with ⟨x, hx⟩
      exact ⟨x, Subtype.ext hx⟩
    exact IsPrincipalIdealRing.of_surjective f hf
  refine ⟨K, inferInstance, inferInstance, hfin, ⟨algebraMap R7 K ⟨-1, 2⟩, hs⟩, ?_⟩
  exact NumberField.classNumber_eq_one_iff.mpr hring

-- Explicit model of F_8 = F_2[X]/(X^3 + X + 1) with primitive element α = X having Tr(α) = 0
noncomputable def polyF8 : Polynomial (ZMod 2) := Polynomial.X ^ 3 + Polynomial.X + 1

lemma natDegree_polyF8 : polyF8.natDegree = 3 := by
  have h1 : polyF8 = Polynomial.X ^ 3 + (Polynomial.X + 1) := by simp [polyF8, add_assoc]
  rw [h1, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · rw [Polynomial.natDegree_X_pow]
    calc (Polynomial.X + (1 : Polynomial (ZMod 2))).natDegree
        ≤ max (Polynomial.X : Polynomial (ZMod 2)).natDegree (1 : Polynomial (ZMod 2)).natDegree :=
          Polynomial.natDegree_add_le _ _
      _ = 1 := by simp
      _ < 3 := by decide

lemma irred_polyF8 : Irreducible polyF8 := by
  have hdeg := natDegree_polyF8
  have hne : polyF8 ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (show 0 < polyF8.natDegree by omega)
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def] at hr
  simp only [polyF8, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hr
  fin_cases r <;> revert hr <;> decide

lemma hmod7_eq : ((-1 : ℤ) : ZMod 7) = -2 * (2 : ZMod 7) ^ ((7 - 1 + 2 * 1) / 4) := by
  decide

theorem refute_claim_3 : ¬ claim_3 := by
  intro h3
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Irreducible polyF8) := ⟨irred_polyF8⟩
  let F8 := AdjoinRoot polyF8
  have hdeg3 := natDegree_polyF8
  have hne : polyF8 ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (show 0 < polyF8.natDegree by omega)
  let pb := AdjoinRoot.powerBasis hne
  have hpb_dim : pb.dim = 3 := by
    simpa [pb, AdjoinRoot.powerBasis_dim] using hdeg3
  have : FiniteDimensional (ZMod 2) F8 := pb.finite
  let _ : Fintype F8 := Module.fintypeOfFintype pb.basis
  have hcardF8 : Fintype.card F8 = 8 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, pb.finrank, hpb_dim]
    norm_num
  have : CharP F8 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F8).injective 2
  let α0 : F8 := AdjoinRoot.root polyF8
  have hα0_eq : α0 ^ 3 + α0 + 1 = 0 := by
    have h := AdjoinRoot.eval₂_root polyF8
    conv_lhs at h => arg 3; unfold polyF8
    rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one] at h
    exact h
  have hα0_ne0 : α0 ≠ 0 := by
    intro h0
    rw [h0] at hα0_eq
    norm_num at hα0_eq
  have hα0_ne1 : α0 ≠ 1 := by
    intro h1
    rw [h1] at hα0_eq
    have hc : (1 : F8) + 1 = 0 := CharTwo.add_self_eq_zero 1
    have h0 : (1 : F8) = 0 := by linear_combination hα0_eq - hc
    exact one_ne_zero h0
  let α : F8ˣ := Units.mk0 α0 hα0_ne0
  have hordα : orderOf α = 7 := by
    have hdvd : orderOf α ∣ 7 := by
      have : Fintype.card F8ˣ = 7 := by rw [Fintype.card_units, hcardF8]
      rw [← this]
      exact orderOf_dvd_card
    have hne1 : orderOf α ≠ 1 := by
      intro h1
      have : α = 1 := orderOf_eq_one_iff.mp h1
      exact hα0_ne1 (congrArg Units.val this)
    have hp7 : Nat.Prime 7 := by decide
    rcases (Nat.dvd_prime hp7).mp hdvd with h1 | h7
    · exact absurd h1 hne1
    · exact h7
  have htr_α0 : Algebra.trace (ZMod 2) F8 α0 = 0 := by
    rw [Algebra.trace_eq_matrix_trace pb.basis, Matrix.trace]
    have hdiag : ∀ i : Fin pb.dim, Algebra.leftMulMatrix pb.basis α0 i i = 0 := by
      intro i
      rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
      change pb.basis.repr (α0 * pb.basis i) i = 0
      have hbi : pb.basis i = α0 ^ (i : ℕ) := by simp [pb, α0]
      rw [hbi]
      have hi3 : i.1 < 3 := by omega
      have h0 : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
      rcases h0 with h0 | h1 | h2
      · have heq : α0 * α0 ^ i.1 = pb.basis ⟨1, by omega⟩ := by
          rw [h0]; simp [pb, α0]
        rw [heq, pb.basis.repr_self, Finsupp.single_eq_of_ne]
        intro h
        have hv : i.1 = 1 := congrArg Fin.val h
        omega
      · have heq : α0 * α0 ^ i.1 = pb.basis ⟨2, by omega⟩ := by
          rw [h1]; simp [pb, α0, pow_two]
        rw [heq, pb.basis.repr_self, Finsupp.single_eq_of_ne]
        intro h
        have hv : i.1 = 2 := congrArg Fin.val h
        omega
      · have hα3 : α0 ^ 3 = 1 + α0 := by
          have hc : (α0 + 1) + (α0 + 1) = 0 := CharTwo.add_self_eq_zero _
          linear_combination hα0_eq - hc
        have heq : α0 * α0 ^ i.1 = pb.basis ⟨0, by omega⟩ + pb.basis ⟨1, by omega⟩ := by
          rw [h2]
          calc α0 * α0 ^ 2 = α0 ^ 3 := by ring
            _ = 1 + α0 := hα3
            _ = pb.basis ⟨0, by omega⟩ + pb.basis ⟨1, by omega⟩ := by simp [pb, α0]
        rw [heq, map_add, pb.basis.repr_self, pb.basis.repr_self, Finsupp.add_apply,
          Finsupp.single_eq_of_ne (fun h => by have hv : i.1 = 0 := congrArg Fin.val h; omega),
          Finsupp.single_eq_of_ne (fun h => by have hv : i.1 = 1 := congrArg Fin.val h; omega), add_zero]
    simp only [Matrix.diag_apply, hdiag, Finset.sum_const_zero]
  have hgp1 : gaussPeriod 2 α 7 1 = 1 := by
    have hα7 : α ^ 7 = 1 := by rw [← hordα, pow_orderOf_eq_one]
    have hc1 : cycloClass α 7 1 = {α0} := by
      ext x
      simp only [cycloClass, hα7, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨u, rfl, rfl⟩; simp [α]
      · rintro rfl; exact ⟨1, rfl, by simp [α]⟩
    simp [gaussPeriod, hc1, canonicalAddChar, htr_α0]
  obtain ⟨K, _, _, hfinK, hsK, hcnK⟩ := exists_K_sqrt_neg7
  have hcop27 : Nat.Coprime 2 7 := by decide
  have hind27 : (Subgroup.zpowers (ZMod.unitOfCoprime 2 hcop27)).index = 2 := by
    have hcard_u : Nat.card (ZMod 7)ˣ = 6 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
      decide
    have hord2 : orderOf (ZMod.unitOfCoprime 2 hcop27) = 3 := by
      rw [orderOf_eq_iff (by decide)]
      refine ⟨by decide +revert, fun m hm hm3 => ?_⟩
      interval_cases m <;> decide +revert
    have hlag := Subgroup.index_mul_card (Subgroup.zpowers (ZMod.unitOfCoprime 2 hcop27))
    rw [Nat.card_zpowers, hord2, hcard_u] at hlag
    omega
  have hinst := h3 2 7 1 (by decide) (by decide) (by decide) hcop27 hind27
    F8 (by simpa using hcardF8) α (by simpa using hordα)
    K hfinK hsK (-1) 1
    (by rw [hcnK]; norm_num)
    (by rw [hcnK]; exact hmod7_eq)
    (by decide)
    (by decide)
  have hleg1 : legendreSym 7 (1 : ℤ) = 1 := by
    simp [legendreSym.at_one]
  have hu1 := hinst.2.1 1 hleg1
  rw [hgp1, hcnK] at hu1
  simp only [Nat.cast_ofNat, Nat.cast_one, Int.cast_neg, Int.cast_one] at hu1
  have hsqrt7_ne : Real.sqrt (7 : ℝ) ≠ 0 := by positivity
  have hP : ((-1 : ℂ) ^ (1 - 1) *
      (((2 : ℝ) ^ (((1 : ℝ) / 4) * ((7 : ℝ) - 1 - 2 * (1 : ℝ))) : ℝ) : ℂ)) = 2 := by
    norm_num
  have hz : (((-1 : ℂ) + 1 * Complex.I * (Real.sqrt (7 : ℝ) : ℂ)) / 2) ^ 1 =
      (-1 / 2 : ℂ) + (Real.sqrt 7 / 2 : ℂ) * Complex.I := by
    ring
  have hre : ((((-1 : ℂ) + 1 * Complex.I * (Real.sqrt (7 : ℝ) : ℂ)) / 2) ^ 1).re = -1 / 2 := by
    rw [hz]
    simp [Complex.add_re, Complex.mul_re]
  have him : ((((-1 : ℂ) + 1 * Complex.I * (Real.sqrt (7 : ℝ) : ℂ)) / 2) ^ 1).im =
      Real.sqrt 7 / 2 := by
    rw [hz]
    simp [Complex.add_im, Complex.mul_im]
  rw [hP, hre, him] at hu1
  have hB : ((Real.sqrt 7 / 2 : ℝ) : ℂ) / ((Real.sqrt 7 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_div]
    have : Real.sqrt 7 / 2 / Real.sqrt 7 = 1 / 2 := by field_simp [hsqrt7_ne]
    rw [this]
    norm_num
  rw [hB] at hu1
  norm_num at hu1

end Audit.A2933
