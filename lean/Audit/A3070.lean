import Mathlib

set_option autoImplicit false

namespace Audit.A3070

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

-- Claim 3: Theorem 3.1 (Weight formula for C_{(q, m, n_1, ..., n_u)})
def claim_3 : Prop :=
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

-- Claim 4: Corollary 3.2 (Binary case q = 2 of Theorem 3.1)
def claim_4 : Prop :=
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

-- Claim 5: Lemma 4.1 (Subgroups of a finite Abelian group)
def claim_5 : Prop :=
  ∀ (G : Type) [CommGroup G] [Fintype G] (H K : Subgroup G),
    ((∀ h1 h2 : H,
      (h1 : G) • (K : Set G) = (h2 : G) • (K : Set G) ↔
      (h1 : G) • ((H ⊓ K : Subgroup G) : Set G) = (h2 : G) • ((H ⊓ K : Subgroup G) : Set G)) ∧
     Nonempty (((H ⊔ K : Subgroup G) ⧸ K.subgroupOf (H ⊔ K)) ≃* (H ⧸ (H ⊓ K).subgroupOf H)) ∧
     (K.subgroupOf (H ⊔ K)).index = ((H ⊓ K).subgroupOf H).index) ∧
    (Nonempty (((H × K) ⧸ groupDelta H K) ≃* (H ⊔ K : Subgroup G)) ∧
     Nat.card H * Nat.card K =
       Nat.card (H ⊔ K : Subgroup G) * Nat.card (H ⊓ K : Subgroup G))

-- Claim 6: Theorem 4.2 (Table 1: parameter-tuple weight distribution of C_{(q, m, n_1, n_2)})
def claim_6 : Prop :=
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
        Nat.Coprime n1 n2 →
        let N0 := (r - 1) / (q - 1)
        let d1 := Nat.gcd N0 N1
        let d2 := Nat.gcd N0 N2
        let d := Nat.gcd (N0 * N2 / d2) N1
        let g : Fin 2 → Frˣ := ![α ^ N1, α ^ N2]
        ∀ z : ℂ,
          ((Finset.univ : Finset (Fr × Fr)).filter fun ab =>
            (hammingWeight (codeword (Fq := Fq) (n1 * n2) g ![ab.1, ab.2]) : ℂ) = z).card =
            freqSumOfList (table1Entries p q r n1 n2 N0 N1 N2 d1 d2 d α) z

-- Claim 7: Corollary 4.7 (Table 2: trace-parameter weight distribution of C_{(q, m, 1, n_2)})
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
      let N0 := (r - 1) / (q - 1)
      ∀ (αq : Fqˣ), algebraMap Fq Fr (αq : Fq) = ((α ^ N0 : Frˣ) : Fr) →
      ∀ (n2 N2 : ℕ),
        r - 1 = n2 * N2 →
        let d2 := Nat.gcd N0 N2
        let g2 : Frˣ := α ^ N2
        ∀ z : ℂ,
          ((Finset.univ : Finset (Fq × Fr)).filter fun tb =>
            (hammingWeight (fun i : Fin n2 =>
              tb.1 + Algebra.trace Fq Fr (tb.2 * ((g2 ^ (i : ℕ) : Frˣ) : Fr))) : ℂ) = z).card =
            freqSumOfList (table2Entries p q r n2 N0 N2 d2 α αq) z

-- Claim 8: Theorem 5.1 (Table 3: trace-parameter weight distribution of C_{(q, m, n_1, n_2, 1)})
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
      ∀ (n1 n2 N1 N2 : ℕ),
        r - 1 = n1 * N1 → r - 1 = n2 * N2 →
        Nat.Coprime n1 n2 →
        let d1 := Nat.gcd N0 N1
        let d2 := Nat.gcd N0 N2
        let d := Nat.gcd (N0 * N2 / d2) N1
        let g1 : Frˣ := α ^ N1
        let g2 : Frˣ := α ^ N2
        ∀ z : ℂ,
          ((Finset.univ : Finset (Fr × Fr × Fq)).filter fun abt =>
            (hammingWeight (fun i : Fin (n1 * n2) =>
              Algebra.trace Fq Fr (abt.1 * ((g1 ^ (i : ℕ) : Frˣ) : Fr) +
                abt.2.1 * ((g2 ^ (i : ℕ) : Frˣ) : Fr)) + abt.2.2) : ℂ) = z).card =
            freqSumOfList (table3Entries p q r n1 n2 N0 N1 N2 d1 d2 d α αq) z

-- Claim 9: Theorem 5.4 (Table 4: binary trace-parameter weight distribution of C_{(2, m, n_1, n_2, 1)}, FALSE as printed)
def claim_9 : Prop :=
  ∀ (m : ℕ), 1 ≤ m →
    let r := 2 ^ m
    ∀ (Fr : Type) [Field Fr] [Fintype Fr] [DecidableEq Fr] [Algebra (ZMod 2) Fr],
      Fintype.card Fr = r →
      ∀ (α : Frˣ), orderOf α = r - 1 →
      ∀ (n1 n2 N1 N2 : ℕ),
        r - 1 = n1 * N1 → r - 1 = n2 * N2 →
        Nat.Coprime n1 n2 →
        let g1 : Frˣ := α ^ N1
        let g2 : Frˣ := α ^ N2
        ∀ z : ℂ,
          ((Finset.univ : Finset (Fr × Fr × ZMod 2)).filter fun abt =>
            (hammingWeight (fun i : Fin (n1 * n2) =>
              Algebra.trace (ZMod 2) Fr (abt.1 * ((g1 ^ (i : ℕ) : Frˣ) : Fr) +
                abt.2.1 * ((g2 ^ (i : ℕ) : Frˣ) : Fr)) + abt.2.2) : ℂ) = z).card =
            freqSumOfList (table4Entries 2 r n1 n2 N1 N2 α) z


-- ============================================================
-- Proof of Claim 5 (Lemma 4.1)
-- ============================================================

theorem prove_claim_5 : claim_5 := by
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
-- Helpers and Proofs for Claim 3 (Theorem 3.1) and Claim 4 (Corollary 3.2)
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

theorem prove_claim_3 : claim_3 := by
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

theorem prove_claim_4 : claim_4 := by
  intro m hm r Fr _ _ _ _ hcardFr α hα u n N g hg hN hcop a j hj
  have h4 := prove_claim_3 2 1 m (le_refl 1) hm (ZMod 2) Fr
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
-- Refutation of Claim 9 (Theorem 5.4, Table 4)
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
    simp_rw [hcons, Finset.sum_add_distrib, Finset.sum_ite_eq,
      ite_eq_left_iff.mpr (fun h => absurd he h), ih hes, List.map_cons, List.sum_cons]

lemma card_eq_sum_of_paramDist {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℂ) (entries : List (ℂ × ℕ))
    (h : ∀ z : ℂ, (Finset.univ.filter fun x : α => f x = z).card = freqSumOfList entries z) :
    Fintype.card α = (entries.map Prod.snd).sum := by
  classical
  let S : Finset ℂ := (Finset.univ.image f) ∪ (entries.map Prod.fst).toFinset
  have hL : ∑ z ∈ S, (Finset.univ.filter fun x : α => f x = z).card = Fintype.card α := by
    rw [← Finset.card_univ, ← Finset.card_eq_sum_card_fiberwise (f := f) (t := S)]
    intro x _
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have hR : ∑ z ∈ S, freqSumOfList entries z = (entries.map Prod.snd).sum := by
    refine sum_freqSumOfList entries S fun e he => ?_
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem he))
  rw [← hL, ← hR]
  exact Finset.sum_congr rfl fun z _ => h z

abbrev F16 := GaloisField 2 4

noncomputable instance instFintypeF16 : Fintype F16 := Fintype.ofFinite F16
noncomputable instance instDecEqF16 : DecidableEq F16 := Classical.decEq F16

lemma card_F16 : Fintype.card F16 = 16 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by decide)]
  norm_num

lemma exists_prim_F16 : ∃ α : F16ˣ, orderOf α = 15 := by
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := F16ˣ)
  refine ⟨α, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hα, Nat.card_eq_fintype_card, Fintype.card_units, card_F16]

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

theorem refute_claim_9 : ¬ claim_9 := by
  intro h9
  obtain ⟨α, hα⟩ := exists_prim_F16
  have hinst := h9 4 (by decide) F16 card_F16 α hα 5 3 3 5
    (by decide) (by decide) (by decide)
  have hcard_eq := card_eq_sum_of_paramDist _ _ hinst
  have hcard_lhs : Fintype.card (F16 × F16 × ZMod 2) = 512 := by
    simp [Fintype.card_prod, card_F16, ZMod.card]
  have hsum_t4 : ((table4Entries 2 (2 ^ 4) 5 3 3 5 α).map Prod.snd).sum = 152 := by
    simp only [table4Entries, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      List.map_flatMap, list_sum_map_const, list_sum_finRange_flatMap_const, List.length_finRange]
    norm_num
  omega


-- ============================================================
-- Cyclotomic Coset & Partition Infrastructure for Claims 6, 7, 8
-- ============================================================

private lemma orderOf_pow_of_dvd_order {G : Type*} [Group G] [Finite G] (α : G) {M k : ℕ}
    (hα : orderOf α = M) (hk : k ∣ M) : orderOf (α ^ k) = M / k := by
  have hM0 : 0 < M := hα ▸ orderOf_pos α
  have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hk hM0
  have hq0 : 0 < M / k := Nat.div_pos (Nat.le_of_dvd hM0 hk) hk0
  rw [orderOf_eq_iff hq0]
  refine ⟨?_, fun m hm hm0 hpow => ?_⟩
  · rw [← pow_mul, Nat.mul_div_cancel' hk, ← hα, pow_orderOf_eq_one]
  · rw [← pow_mul] at hpow
    have hdvd : M ∣ k * m := by rw [← hα]; exact orderOf_dvd_of_pow_eq_one hpow
    have hle : M ≤ k * m := Nat.le_of_dvd (Nat.mul_pos hk0 hm0) hdvd
    have hlt : k * m < M := by
      calc k * m < k * (M / k) := Nat.mul_lt_mul_of_pos_left hm hk0
        _ = M := Nat.mul_div_cancel' hk
    omega

private lemma cycloClass_card {Fr : Type*} [Field Fr] [Fintype Fr] [DecidableEq Fr]
    (α : Frˣ) {r M : ℕ} (hα : orderOf α = r - 1)
    (hM : M ∣ r - 1) (i : ℕ) : (cycloClass α M i).card = (r - 1) / M := by
  classical
  unfold cycloClass
  rw [Finset.card_image_of_injective _ (fun x y h => mul_left_cancel (Units.ext h))]
  have hfilt : (Finset.univ.filter fun u : Frˣ => u ∈ Subgroup.zpowers (α ^ M)).card =
      Nat.card (Subgroup.zpowers (α ^ M)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hfilt, Nat.card_zpowers, orderOf_pow_of_dvd_order α hα hM]

private lemma zpowers_top_of_prim {Fr : Type*} [Field Fr] [Fintype Fr] [DecidableEq Fr]
    (α : Frˣ) {r : ℕ} (hcard : Fintype.card Fr = r) (hα : orderOf α = r - 1) :
    Subgroup.zpowers α = ⊤ := by
  apply Subgroup.eq_top_of_card_eq
  rw [Nat.card_zpowers, hα, Nat.card_eq_fintype_card, Fintype.card_units, hcard]

private lemma mem_cycloClass_of_dvd {Fr : Type*} [Field Fr] [Fintype Fr] [DecidableEq Fr]
    (α : Frˣ) {A B i : ℕ} (hAB : A ∣ B) {x : Fr} (hx : x ∈ cycloClass α B i) :
    x ∈ cycloClass α A i := by
  simp only [cycloClass, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  rcases hx with ⟨u, hu, rfl⟩
  rcases Subgroup.mem_zpowers_iff.mp hu with ⟨k, rfl⟩
  rcases hAB with ⟨t, rfl⟩
  refine ⟨(α ^ A) ^ ((t : ℤ) * k), Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _, ?_⟩
  have hmul : α ^ i * (α ^ A) ^ ((t : ℤ) * k) = α ^ i * (α ^ (A * t)) ^ k := by
    rw [pow_mul, ← zpow_natCast (α ^ A) t, ← zpow_mul]
  exact congrArg Units.val hmul

private lemma mem_cycloClass_mul {Fr : Type*} [Field Fr] [Fintype Fr] [DecidableEq Fr]
    (α : Frˣ) {M i j : ℕ} {x y : Fr}
    (hx : x ∈ cycloClass α M i) (hy : y ∈ cycloClass α M j) :
    x * y ∈ cycloClass α M (i + j) := by
  simp only [cycloClass, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
  rcases hx with ⟨u, hu, rfl⟩
  rcases hy with ⟨v, hv, rfl⟩
  refine ⟨u * v, Subgroup.mul_mem _ hu hv, ?_⟩
  simp only [pow_add, Units.val_mul]
  ring

private lemma sum_mul_cycloClass (p : ℕ) {Fr : Type*} [Field Fr] [Fintype Fr] [DecidableEq Fr]
    [Fact p.Prime] [Algebra (ZMod p) Fr]
    (α : Frˣ) {M i j : ℕ} {a : Fr} (ha : a ∈ cycloClass α M j) :
    ∑ x ∈ cycloClass α M i, canonicalAddChar p Fr (a * x) = gaussPeriod p α M (i + j) := by
  simp only [cycloClass, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  rcases ha with ⟨v, hv, rfl⟩
  have ha0 : (((α ^ j * v : Frˣ) : Fr)) ≠ 0 := Units.ne_zero _
  unfold gaussPeriod
  refine Finset.sum_bij (fun x _ => ((α ^ j * v : Frˣ) : Fr) * x) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [cycloClass, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with ⟨w, hw, rfl⟩
    refine ⟨v * w, Subgroup.mul_mem _ hv hw, ?_⟩
    simp only [pow_add, Units.val_mul]
    ring
  · intro x1 _ x2 _ hEq
    exact mul_left_cancel₀ ha0 hEq
  · intro y hy
    simp only [cycloClass, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rcases hy with ⟨w, hw, rfl⟩
    refine ⟨((α ^ i * (v⁻¹ * w) : Frˣ) : Fr),
      ⟨v⁻¹ * w, Subgroup.mul_mem _ (Subgroup.inv_mem _ hv) hw, rfl⟩, ?_⟩
    have hmul : (α ^ j * v) * (α ^ i * (v⁻¹ * w)) = α ^ (i + j) * w := by
      calc (α ^ j * v) * (α ^ i * (v⁻¹ * w))
          = (α ^ i * α ^ j) * (v * v⁻¹ * w) := by ac_rfl
        _ = α ^ (i + j) * w := by rw [← pow_add, mul_inv_cancel, one_mul]
    exact congrArg Units.val hmul
  · intro _ _; rfl

private lemma cycloClass_disjoint_of_lt {Fr : Type*} [Field Fr] [Fintype Fr] [DecidableEq Fr]
    (α : Frˣ) {r M i j : ℕ} (hα : orderOf α = r - 1) (hM : M ∣ r - 1)
    (hi : i < M) (hj : j < M) (hne : i ≠ j) :
    Disjoint (cycloClass α M i) (cycloClass α M j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  simp only [cycloClass, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
  rcases hxi with ⟨u, hu, rfl⟩
  rcases hxj with ⟨v, hv, hEq⟩
  have hU : α ^ i * u = α ^ j * v := Units.ext hEq.symm
  rcases Subgroup.mem_zpowers_iff.mp hu with ⟨k1, rfl⟩
  rcases Subgroup.mem_zpowers_iff.mp hv with ⟨k2, rfl⟩
  have hpow1 : α ^ ((i : ℤ) - (j : ℤ) + (M : ℤ) * (k1 - k2)) = 1 := by
    have h1 : α ^ ((i : ℤ) + (M : ℤ) * k1) = α ^ ((j : ℤ) + (M : ℤ) * k2) := by
      simp only [zpow_add, zpow_mul, zpow_natCast]
      exact hU
    rw [show (i : ℤ) - (j : ℤ) + (M : ℤ) * (k1 - k2) =
      ((i : ℤ) + (M : ℤ) * k1) - ((j : ℤ) + (M : ℤ) * k2) by ring, zpow_sub, h1, mul_inv_cancel]
  have hdvd : ((r - 1 : ℕ) : ℤ) ∣ (i : ℤ) - (j : ℤ) + (M : ℤ) * (k1 - k2) := by
    rw [← hα]; exact orderOf_dvd_iff_zpow_eq_one.mpr hpow1
  have hMdvd : (M : ℤ) ∣ (i : ℤ) - (j : ℤ) := by
    have h1 := dvd_trans (Int.ofNat_dvd.mpr hM) hdvd
    have h2 : (M : ℤ) ∣ (M : ℤ) * (k1 - k2) := dvd_mul_right _ _
    simpa using dvd_sub h1 h2
  rcases hMdvd with ⟨t, ht⟩
  have ht0 : t = 0 := by nlinarith
  subst ht0; simp at ht
  exact hne (by omega)

private lemma cycloClass_biUnion_erase_zero {Fr : Type*} [Field Fr] [Fintype Fr] [DecidableEq Fr]
    (α : Frˣ) {r M : ℕ} (hcard : Fintype.card Fr = r) (hα : orderOf α = r - 1)
    (hM : M ∣ r - 1) (hM0 : 0 < M) :
    (Finset.univ : Finset (Fin M)).biUnion (fun j => cycloClass α M j.1) =
      Finset.univ.erase (0 : Fr) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  constructor
  · rintro ⟨j, hj⟩
    simp only [cycloClass, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases hj with ⟨u, _, rfl⟩
    exact Units.ne_zero _
  · intro hx0
    let ux : Frˣ := Units.mk0 x hx0
    have htop := zpowers_top_of_prim α hcard hα
    have hmem : ux ∈ Subgroup.zpowers α := by rw [htop]; trivial
    rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨k, hk⟩
    let j : ℕ := (k % (M : ℤ)).toNat
    have hj_lt : j < M := by
      have hpos : (0 : ℤ) < (M : ℤ) := Nat.cast_pos.mpr hM0
      have h1 := Int.emod_nonneg k hpos.ne'
      have h2 := Int.emod_lt_of_pos k hpos
      omega
    refine ⟨⟨j, hj_lt⟩, ?_⟩
    simp only [cycloClass, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(α ^ M) ^ (k / (M : ℤ)), Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _, ?_⟩
    have hjZ : (j : ℤ) = k % (M : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg k (Nat.cast_ne_zero.mpr hM0.ne'))
    have hdiv : (M : ℤ) * (k / (M : ℤ)) + k % (M : ℤ) = k := Int.mul_ediv_add_emod k (M : ℤ)
    have hmul : α ^ j * (α ^ M) ^ (k / (M : ℤ)) = ux := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add, hjZ, add_comm, hdiv, hk]
    exact congrArg Units.val hmul

private lemma cycloClass_split {Fr : Type*} [Field Fr] [Fintype Fr] [DecidableEq Fr]
    (α : Frˣ) {r M K : ℕ} (hα : orderOf α = r - 1) (hMK : M * K ∣ r - 1)
    (hK0 : 0 < K) (s : ℕ) :
    cycloClass α M s =
      (Finset.univ : Finset (Fin K)).biUnion (fun i => cycloClass α (M * K) (s + M * i.1)) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · intro hx
    simp only [cycloClass, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨u, hu, rfl⟩
    rcases Subgroup.mem_zpowers_iff.mp hu with ⟨k, rfl⟩
    let i : ℕ := (k % (K : ℤ)).toNat
    have hi_lt : i < K := by
      have hpos : (0 : ℤ) < (K : ℤ) := Nat.cast_pos.mpr hK0
      have h1 := Int.emod_nonneg k hpos.ne'
      have h2 := Int.emod_lt_of_pos k hpos
      omega
    refine ⟨⟨i, hi_lt⟩, ?_⟩
    simp only [cycloClass, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(α ^ (M * K)) ^ (k / (K : ℤ)), Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _, ?_⟩
    have hiZ : (i : ℤ) = k % (K : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg k (Nat.cast_ne_zero.mpr hK0.ne'))
    have hdiv : (K : ℤ) * (k / (K : ℤ)) + k % (K : ℤ) = k := Int.mul_ediv_add_emod k (K : ℤ)
    have hmul : α ^ (s + M * i) * (α ^ (M * K)) ^ (k / (K : ℤ)) = α ^ s * (α ^ M) ^ k := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
        ← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add]
      congr 1
      push_cast
      rw [hiZ]
      linear_combination (M : ℤ) * hdiv
    exact congrArg Units.val hmul
  · rintro ⟨i, hi⟩
    simp only [cycloClass, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with ⟨u, hu, rfl⟩
    rcases Subgroup.mem_zpowers_iff.mp hu with ⟨k, rfl⟩
    refine ⟨(α ^ M) ^ ((i.1 : ℤ) + (K : ℤ) * k), Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _, ?_⟩
    have hmul : α ^ s * (α ^ M) ^ ((i.1 : ℤ) + (K : ℤ) * k) =
        α ^ (s + M * i.1) * (α ^ (M * K)) ^ k := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
        ← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add]
      congr 1
      push_cast
      ring
    exact congrArg Units.val hmul

private lemma cycloClass_split_disjoint {Fr : Type*} [Field Fr] [Fintype Fr] [DecidableEq Fr]
    (α : Frˣ) {r M K : ℕ} (hα : orderOf α = r - 1) (hMK : M * K ∣ r - 1) (hM0 : 0 < M) (s : ℕ) :
    Pairwise (fun i j : Fin K =>
      Disjoint (cycloClass α (M * K) (s + M * i.1)) (cycloClass α (M * K) (s + M * j.1))) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro x hxi hxj
  simp only [cycloClass, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
  rcases hxi with ⟨u, hu, rfl⟩
  rcases hxj with ⟨v, hv, hEq⟩
  have hU : α ^ (s + M * i.1) * u = α ^ (s + M * j.1) * v := Units.ext hEq.symm
  rcases Subgroup.mem_zpowers_iff.mp hu with ⟨k1, rfl⟩
  rcases Subgroup.mem_zpowers_iff.mp hv with ⟨k2, rfl⟩
  have hpow1 : α ^ ((M : ℤ) * ((i.1 : ℤ) - (j.1 : ℤ)) + ((M * K : ℕ) : ℤ) * (k1 - k2)) = 1 := by
    have h1 : α ^ (((s + M * i.1 : ℕ) : ℤ) + ((M * K : ℕ) : ℤ) * k1) =
        α ^ (((s + M * j.1 : ℕ) : ℤ) + ((M * K : ℕ) : ℤ) * k2) := by
      simp only [zpow_add, zpow_mul, zpow_natCast]
      exact hU
    have hexp : (M : ℤ) * ((i.1 : ℤ) - (j.1 : ℤ)) + ((M * K : ℕ) : ℤ) * (k1 - k2) =
        (((s + M * i.1 : ℕ) : ℤ) + ((M * K : ℕ) : ℤ) * k1) -
          (((s + M * j.1 : ℕ) : ℤ) + ((M * K : ℕ) : ℤ) * k2) := by push_cast; ring
    rw [hexp, zpow_sub, h1, mul_inv_cancel]
  have hdvd : ((r - 1 : ℕ) : ℤ) ∣ (M : ℤ) * ((i.1 : ℤ) - (j.1 : ℤ)) + ((M * K : ℕ) : ℤ) * (k1 - k2) := by
    rw [← hα]; exact orderOf_dvd_iff_zpow_eq_one.mpr hpow1
  have hMKdvd : ((M * K : ℕ) : ℤ) ∣ (M : ℤ) * ((i.1 : ℤ) - (j.1 : ℤ)) := by
    have h1 := dvd_trans (Int.ofNat_dvd.mpr hMK) hdvd
    have h2 : ((M * K : ℕ) : ℤ) ∣ ((M * K : ℕ) : ℤ) * (k1 - k2) := dvd_mul_right _ _
    simpa using dvd_sub h1 h2
  rcases hMKdvd with ⟨t, ht⟩
  have hKeq : (K : ℤ) * t = (i.1 : ℤ) - (j.1 : ℤ) := by
    have hMZ : (M : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hM0.ne'
    apply mul_left_cancel₀ hMZ
    push_cast at ht
    linarith
  have ht0 : t = 0 := by
    have hi := i.2; have hj := j.2
    nlinarith
  subst ht0; simp at hKeq
  exact hij (Fin.ext (by omega))

private lemma zpowers_sup_eq_gcd {G : Type*} [CommGroup G] (α : G) (A B : ℕ) :
    Subgroup.zpowers (α ^ A) ⊔ Subgroup.zpowers (α ^ B) = Subgroup.zpowers (α ^ Nat.gcd A B) := by
  apply le_antisymm
  · rw [sup_le_iff]
    constructor
    · rw [Subgroup.zpowers_le]
      rcases Nat.gcd_dvd_left A B with ⟨t, ht⟩
      refine Subgroup.mem_zpowers_iff.mpr ⟨(t : ℤ), ?_⟩
      rw [zpow_natCast, ← pow_mul, ← ht]
    · rw [Subgroup.zpowers_le]
      rcases Nat.gcd_dvd_right A B with ⟨t, ht⟩
      refine Subgroup.mem_zpowers_iff.mpr ⟨(t : ℤ), ?_⟩
      rw [zpow_natCast, ← pow_mul, ← ht]
  · rw [Subgroup.zpowers_le]
    have hbez : (Nat.gcd A B : ℤ) = (A : ℤ) * Nat.gcdA A B + (B : ℤ) * Nat.gcdB A B :=
      Nat.gcd_eq_gcd_ab A B
    have hdecomp : α ^ Nat.gcd A B = (α ^ A) ^ (Nat.gcdA A B) * (α ^ B) ^ (Nat.gcdB A B) := by
      rw [← zpow_natCast, hbez, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    rw [hdecomp]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _))
      (Subgroup.mem_sup_right (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _))

private lemma sum_mul_subgroups_cycloClass {Fr : Type} [Field Fr] [Fintype Fr] [DecidableEq Fr]
    (α : Frˣ) {r A B : ℕ} (hα : orderOf α = r - 1)
    (hA : A ∣ r - 1) (hB : B ∣ r - 1) (hA0 : 0 < A) (hB0 : 0 < B) (hr1 : 0 < r - 1)
    (i1 i2 : ℕ) (f : Fr → ℂ) :
    ∑ u ∈ cycloClass α A i1, ∑ v ∈ cycloClass α B i2, f (u * v) =
      (((r - 1) * Nat.gcd A B / (A * B) : ℕ) : ℂ) *
        ∑ w ∈ cycloClass α (Nat.gcd A B) (i1 + i2), f w := by
  classical
  let H : Subgroup Frˣ := Subgroup.zpowers (α ^ A)
  let K : Subgroup Frˣ := Subgroup.zpowers (α ^ B)
  let D : ℕ := Nat.gcd A B
  have hD : D ∣ r - 1 := dvd_trans (Nat.gcd_dvd_left A B) hA
  have hsup : H ⊔ K = Subgroup.zpowers (α ^ D) := zpowers_sup_eq_gcd α A B
  have hcardH : Nat.card H = (r - 1) / A := by rw [Nat.card_zpowers, orderOf_pow_of_dvd_order α hα hA]
  have hcardK : Nat.card K = (r - 1) / B := by rw [Nat.card_zpowers, orderOf_pow_of_dvd_order α hα hB]
  have hcardSup : Nat.card (H ⊔ K : Subgroup Frˣ) = (r - 1) / D := by
    rw [hsup, Nat.card_zpowers, orderOf_pow_of_dvd_order α hα hD]
  have hlem := (prove_claim_5 Frˣ H K).2.2
  have hcardInf : Nat.card (H ⊓ K : Subgroup Frˣ) = (r - 1) * D / (A * B) := by
    have h1 : Nat.card (H ⊔ K : Subgroup Frˣ) * Nat.card (H ⊓ K : Subgroup Frˣ) =
        ((r - 1) / A) * ((r - 1) / B) := by rw [← hlem, hcardH, hcardK]
    rw [hcardSup] at h1
    have hAB_pos : 0 < A * B := Nat.mul_pos hA0 hB0
    have hmul : (r - 1) * D = A * B * Nat.card (H ⊓ K : Subgroup Frˣ) := by
      have hA_eq : A * ((r - 1) / A) = r - 1 := Nat.mul_div_cancel' hA
      have hB_eq : B * ((r - 1) / B) = r - 1 := Nat.mul_div_cancel' hB
      have hD_eq : D * ((r - 1) / D) = r - 1 := Nat.mul_div_cancel' hD
      have h2 : (r - 1) * ((r - 1) * D) = (r - 1) * (A * B * Nat.card (H ⊓ K : Subgroup Frˣ)) := by
        calc (r - 1) * ((r - 1) * D)
            = (A * ((r - 1) / A)) * (B * ((r - 1) / B)) * D := by rw [hA_eq, hB_eq]; ring
          _ = A * B * D * (((r - 1) / A) * ((r - 1) / B)) := by ring
          _ = A * B * D * (((r - 1) / D) * Nat.card (H ⊓ K : Subgroup Frˣ)) := by rw [← h1]
          _ = A * B * (D * ((r - 1) / D)) * Nat.card (H ⊓ K : Subgroup Frˣ) := by ring
          _ = (r - 1) * (A * B * Nat.card (H ⊓ K : Subgroup Frˣ)) := by rw [hD_eq]; ring
      exact Nat.eq_of_mul_eq_mul_left hr1 h2
    rw [hmul, Nat.mul_div_cancel_left _ hAB_pos]
  have hsum_sub : ∀ (M s : ℕ) (g : Fr → ℂ),
      ∑ x ∈ cycloClass α M s, g x =
        ∑ u : Subgroup.zpowers (α ^ M), g (((α ^ s * u.1 : Frˣ) : Fr)) := by
    intro M s g
    unfold cycloClass
    rw [Finset.sum_image (fun x _ y _ h => mul_left_cancel (Units.ext h))]
    refine (Finset.sum_bij (fun (u : Subgroup.zpowers (α ^ M)) _ => u.1) ?_ ?_ ?_ ?_).symm
    · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩
    · intro u1 _ u2 _ h; exact Subtype.ext h
    · intro u hu; exact ⟨⟨u, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hsum_sub A i1, hsum_sub D (i1 + i2)]
  have hinner : ∀ u : H, ∑ v ∈ cycloClass α B i2, f (((α ^ i1 * u.1 : Frˣ) : Fr) * v) =
      ∑ v : K, f (((α ^ (i1 + i2) * (u.1 * v.1) : Frˣ) : Fr)) := by
    intro u
    rw [hsum_sub B i2]
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1; simp only [pow_add, Units.val_mul]; ring
  simp_rw [hinner]
  rw [← Fintype.sum_prod_type']
  let φ : H × K →* (H ⊔ K : Subgroup Frˣ) :=
    { toFun := fun p => ⟨p.1.1 * p.2.1, Subgroup.mul_mem_sup p.1.2 p.2.2⟩
      map_one' := Subtype.ext (mul_one (1 : Frˣ))
      map_mul' := fun p q =>
        Subtype.ext (show (p.1.1 * q.1.1) * (p.2.1 * q.2.1) = (p.1.1 * p.2.1) * (q.1.1 * q.2.1) by ac_rfl) }
  have hsurj : Function.Surjective φ := by
    rintro ⟨w, hw⟩
    rcases Subgroup.mem_sup.mp hw with ⟨u, hu, v, hv, rfl⟩
    exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
  have hker_card : Fintype.card φ.ker = Nat.card (H ⊓ K : Subgroup Frˣ) := by
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1.1, x.1.1.2, by
          have hmul : x.1.1.1 * x.1.2.1 = 1 := congrArg Subtype.val x.2
          have h1 : x.1.1.1 = x.1.2.1⁻¹ := eq_inv_of_mul_eq_one_left hmul
          rw [h1]; exact K.inv_mem x.1.2.2⟩
        invFun := fun y => ⟨(⟨y.1, y.2.1⟩, ⟨y.1⁻¹, K.inv_mem y.2.2⟩),
          Subtype.ext (show y.1 * y.1⁻¹ = 1 by exact mul_inv_cancel y.1)⟩
        left_inv := by
          rintro ⟨⟨u, v⟩, huv⟩
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · apply Subtype.ext
            have hmul : u.1 * v.1 = 1 := congrArg Subtype.val huv
            exact (eq_inv_of_mul_eq_one_right hmul).symm
        right_inv := by rintro ⟨y, hy⟩; rfl }
  have hfib : ∑ p : H × K, f (((α ^ (i1 + i2) * (φ p).1 : Frˣ) : Fr)) =
      ∑ w : (H ⊔ K : Subgroup Frˣ),
        ∑ p ∈ Finset.univ.filter (fun p : H × K => φ p = w),
          f (((α ^ (i1 + i2) * w.1 : Frˣ) : Fr)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]
  have hfib_card : ∀ w : (H ⊔ K : Subgroup Frˣ),
      (Finset.univ.filter fun p : H × K => φ p = w).card = Nat.card (H ⊓ K : Subgroup Frˣ) := by
    intro w
    obtain ⟨p0, hp0⟩ := hsurj w
    rw [← hker_card, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun (k : φ.ker) _ => p0 * k.1) ?_ ?_ ?_
    · intro k _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [map_mul, hp0, k.2, mul_one]
    · intro k1 _ k2 _ hEq
      exact Subtype.ext (mul_left_cancel hEq)
    · intro p hp
      have hφp : φ p = w := (Finset.mem_filter.mp hp).2
      have hmem : p0⁻¹ * p ∈ φ.ker := by
        show φ (p0⁻¹ * p) = 1
        rw [map_mul, map_inv, hp0, hφp, inv_mul_cancel]
      exact ⟨⟨p0⁻¹ * p, hmem⟩, Finset.mem_univ _, mul_inv_cancel_left p0 p⟩
  have hsum_eq : ∑ p : H × K, f (((α ^ (i1 + i2) * (p.1.1 * p.2.1) : Frˣ) : Fr)) =
      ((Nat.card (H ⊓ K : Subgroup Frˣ) : ℕ) : ℂ) *
        ∑ w : (H ⊔ K : Subgroup Frˣ), f (((α ^ (i1 + i2) * w.1 : Frˣ) : Fr)) := by
    change ∑ p : H × K, f (((α ^ (i1 + i2) * (φ p).1 : Frˣ) : Fr)) = _
    rw [hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_const, hfib_card w, nsmul_eq_mul]
  rw [hsum_eq, hcardInf]
  congr 1
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun u => by
    change u ∈ (H ⊔ K : Subgroup Frˣ) ↔ u ∈ Subgroup.zpowers (α ^ D)
    rw [hsup]) _ _ (fun _ => rfl)

private lemma orderOf_αq_eq {Fq Fr : Type*} [Field Fq] [Fintype Fq] [Field Fr] [Fintype Fr] [Algebra Fq Fr]
    {q r : ℕ} (hq1 : 1 < q) (hr1 : 0 < r - 1) (hdvd_q : (q - 1) ∣ (r - 1))
    (α : Frˣ) (hα : orderOf α = r - 1) (αq : Fqˣ)
    (hαq : algebraMap Fq Fr (αq : Fq) = ((α ^ ((r - 1) / (q - 1)) : Frˣ) : Fr)) :
    orderOf αq = q - 1 := by
  have hN0_dvd : ((r - 1) / (q - 1)) ∣ (r - 1) := Nat.div_dvd_of_dvd hdvd_q
  have hord_map : orderOf (α ^ ((r - 1) / (q - 1))) = q - 1 := by
    rw [orderOf_pow_of_dvd_order α hα hN0_dvd, Nat.div_div_self hdvd_q (by omega)]
  have hinj : Function.Injective (Units.map (algebraMap Fq Fr).toMonoidHom) := fun u v h => by
    apply Units.ext
    exact (algebraMap Fq Fr).injective (congrArg Units.val h)
  have hmap_eq : Units.map (algebraMap Fq Fr).toMonoidHom αq = α ^ ((r - 1) / (q - 1)) :=
    Units.ext hαq
  rw [← orderOf_injective _ hinj αq, hmap_eq, hord_map]

private lemma image_cycloClass_Fq {Fq Fr : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field Fr] [Fintype Fr] [DecidableEq Fr] [Algebra Fq Fr]
    {N0 M l : ℕ} (α : Frˣ) (αq : Fqˣ)
    (hαq : algebraMap Fq Fr (αq : Fq) = ((α ^ N0 : Frˣ) : Fr)) :
    (cycloClass αq M l).image (algebraMap Fq Fr) = cycloClass α (N0 * M) (N0 * l) := by
  have hmap_eq : Units.map (algebraMap Fq Fr).toMonoidHom αq = α ^ N0 := Units.ext hαq
  ext y
  simp only [Finset.mem_image, cycloClass, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, ⟨u, hu, rfl⟩, rfl⟩
    rcases Subgroup.mem_zpowers_iff.mp hu with ⟨k, rfl⟩
    refine ⟨(α ^ (N0 * M)) ^ k, Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _, ?_⟩
    have h1 : Units.map (algebraMap Fq Fr).toMonoidHom (αq ^ l * (αq ^ M) ^ k) =
        α ^ (N0 * l) * (α ^ (N0 * M)) ^ k := by
      rw [map_mul, map_pow, map_zpow, map_pow, hmap_eq, ← pow_mul, ← pow_mul]
    exact (congrArg Units.val h1).symm
  · rintro ⟨v, hv, rfl⟩
    rcases Subgroup.mem_zpowers_iff.mp hv with ⟨k, rfl⟩
    refine ⟨((αq ^ l * (αq ^ M) ^ k : Fqˣ) : Fq),
      ⟨(αq ^ M) ^ k, Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _, rfl⟩, ?_⟩
    have h1 : Units.map (algebraMap Fq Fr).toMonoidHom (αq ^ l * (αq ^ M) ^ k) =
        α ^ (N0 * l) * (α ^ (N0 * M)) ^ k := by
      rw [map_mul, map_pow, map_zpow, map_pow, hmap_eq, ← pow_mul, ← pow_mul]
    exact congrArg Units.val h1

private lemma sum_units_Fq_eq_cycloClass {Fq Fr : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field Fr] [Fintype Fr] [DecidableEq Fr] [Algebra Fq Fr]
    {q r : ℕ} (hcardFq : Fintype.card Fq = q) (hcardFr : Fintype.card Fr = r)
    (hq1 : 1 < q) (hr1 : 0 < r - 1) (hdvd_q : (q - 1) ∣ (r - 1))
    (α : Frˣ) (hα : orderOf α = r - 1) (f : Fr → ℂ) :
    ∑ y : Fqˣ, f (algebraMap Fq Fr (y : Fq)) =
      ∑ x ∈ cycloClass α ((r - 1) / (q - 1)) 0, f x := by
  let N0 := (r - 1) / (q - 1)
  have hN0_dvd : N0 ∣ (r - 1) := Nat.div_dvd_of_dvd hdvd_q
  have hmem_zpow : ∀ y : Fqˣ, Units.map (algebraMap Fq Fr).toMonoidHom y ∈ Subgroup.zpowers (α ^ N0) := by
    intro y
    have htop := zpowers_top_of_prim α hcardFr hα
    have hy_mem : Units.map (algebraMap Fq Fr).toMonoidHom y ∈ Subgroup.zpowers α := by rw [htop]; trivial
    rcases Subgroup.mem_zpowers_iff.mp hy_mem with ⟨k, hk⟩
    have hyq : (Units.map (algebraMap Fq Fr).toMonoidHom y) ^ (q - 1) = 1 := by
      rw [← map_pow]
      have hcard_u : Fintype.card Fqˣ = q - 1 := by rw [Fintype.card_units, hcardFq]
      rw [← hcard_u, pow_card_eq_one, map_one]
    have hdvd : ((r - 1 : ℕ) : ℤ) ∣ k * ((q - 1 : ℕ) : ℤ) := by
      rw [← hα]
      apply orderOf_dvd_iff_zpow_eq_one.mpr
      rw [zpow_mul, hk, zpow_natCast, hyq]
    have hN0_mul : (q - 1) * N0 = r - 1 := Nat.mul_div_cancel' hdvd_q
    rw [← hN0_mul, Nat.cast_mul, mul_comm ((q - 1 : ℕ) : ℤ)] at hdvd
    rcases hdvd with ⟨t, ht⟩
    have hqZ : ((q - 1 : ℕ) : ℤ) ≠ 0 := by omega
    have hk_eq : k = (N0 : ℤ) * t := by apply mul_right_cancel₀ hqZ; linarith
    refine Subgroup.mem_zpowers_iff.mpr ⟨t, ?_⟩
    rw [← zpow_natCast, ← zpow_mul, ← hk_eq, hk]
  have hcard_eq : (Finset.univ.image fun y : Fqˣ => algebraMap Fq Fr (y : Fq)).card =
      (cycloClass α N0 0).card := by
    rw [Finset.card_image_of_injective _ (fun u v h => Units.ext ((algebraMap Fq Fr).injective h)),
      Finset.card_univ, Fintype.card_units, hcardFq, cycloClass_card α hα hN0_dvd,
      Nat.div_div_self hdvd_q (by omega)]
  have hsub : Finset.univ.image (fun y : Fqˣ => algebraMap Fq Fr (y : Fq)) ⊆ cycloClass α N0 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
    simp only [cycloClass, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, pow_zero, one_mul]
    exact ⟨Units.map (algebraMap Fq Fr).toMonoidHom y, hmem_zpow y, rfl⟩
  have heq : Finset.univ.image (fun y : Fqˣ => algebraMap Fq Fr (y : Fq)) = cycloClass α N0 0 :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
  rw [← heq, Finset.sum_image (fun u _ v _ h => Units.ext ((algebraMap Fq Fr).injective h))]

private lemma trace_surjective_fin {Fq Fr : Type*} [Field Fq] [Fintype Fq] [Field Fr] [Fintype Fr] [Algebra Fq Fr] :
    Function.Surjective (Algebra.trace Fq Fr) := by
  have hne : Algebra.trace Fq Fr ≠ 0 := by
    have : Algebra.IsSeparable Fq Fr := inferInstance
    exact Algebra.trace_ne_zero Fq Fr
  have hex : ∃ u : Fr, Algebra.trace Fq Fr u ≠ 0 := by
    by_contra h; push Not at h; apply hne; ext u; exact h u
  rcases hex with ⟨u, hu⟩
  intro t
  refine ⟨algebraMap Fq Fr (t * (Algebra.trace Fq Fr u)⁻¹) * u, ?_⟩
  rw [trace_algebraMap_mul_eq, mul_assoc, inv_mul_cancel₀ hu, mul_one]

private lemma freqSumOfList_append (l1 l2 : List (ℂ × ℕ)) (z : ℂ) :
    freqSumOfList (l1 ++ l2) z = freqSumOfList l1 z + freqSumOfList l2 z := by
  simp [freqSumOfList]

private lemma list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma card_filter_partition_1 {α : Type*} [DecidableEq α]
    (S : Finset α) (M sz : ℕ) (P : Fin M → Finset α)
    (hdisj : Pairwise fun i j => Disjoint (P i) (P j))
    (hcov : Finset.univ.biUnion P = S)
    (hcard : ∀ i, (P i).card = sz)
    (f : α → ℂ) (v : Fin M → ℂ) (hval : ∀ i, ∀ x ∈ P i, f x = v i) (z : ℂ) :
    (S.filter fun x => f x = z).card =
      freqSumOfList ((List.finRange M).map fun i => (v i, sz)) z := by
  classical
  rw [← hcov, Finset.filter_biUnion, Finset.card_biUnion]
  · have hterm : ∀ i : Fin M, ((P i).filter fun x => f x = z).card = if v i = z then sz else 0 := by
      intro i
      split_ifs with hv
      · rw [Finset.filter_true_of_mem (fun x hx => by rw [hval i x hx, hv]), hcard i]
      · rw [Finset.filter_false_of_mem (fun x hx => by rw [hval i x hx]; exact hv), Finset.card_empty]
    simp_rw [hterm]
    unfold freqSumOfList
    rw [List.map_map]
    exact (Fin.sum_univ_def _).symm
  · intro i _ j _ hij
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hdisj hij)

private lemma card_filter_partition_2 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S1 : Finset α) (S2 : Finset β) (M1 M2 sz1 sz2 : ℕ)
    (P1 : Fin M1 → Finset α) (P2 : Fin M2 → Finset β)
    (hdisj1 : Pairwise fun i j => Disjoint (P1 i) (P1 j))
    (hdisj2 : Pairwise fun i j => Disjoint (P2 i) (P2 j))
    (hcov1 : Finset.univ.biUnion P1 = S1)
    (hcov2 : Finset.univ.biUnion P2 = S2)
    (hcard1 : ∀ i, (P1 i).card = sz1) (hcard2 : ∀ j, (P2 j).card = sz2)
    (f : α → β → ℂ) (v : Fin M1 → Fin M2 → ℂ)
    (hval : ∀ i j, ∀ x ∈ P1 i, ∀ y ∈ P2 j, f x y = v i j) (z : ℂ) :
    ((S1 ×ˢ S2).filter fun p => f p.1 p.2 = z).card =
      freqSumOfList ((List.finRange M1).flatMap fun i =>
        (List.finRange M2).map fun j => (v i j, sz1 * sz2)) z := by
  classical
  have hcov : (Finset.univ : Finset (Fin M1 × Fin M2)).biUnion (fun ij => P1 ij.1 ×ˢ P2 ij.2) =
      S1 ×ˢ S2 := by
    ext ⟨x, y⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product, Prod.exists]
    rw [← hcov1, ← hcov2]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, j, hx, hy⟩ => ⟨⟨i, hx⟩, ⟨j, hy⟩⟩, fun ⟨⟨i, hx⟩, ⟨j, hy⟩⟩ => ⟨i, j, hx, hy⟩⟩
  rw [← hcov, Finset.filter_biUnion, Finset.card_biUnion]
  · have hterm : ∀ ij : Fin M1 × Fin M2,
        ((P1 ij.1 ×ˢ P2 ij.2).filter fun p => f p.1 p.2 = z).card =
          if v ij.1 ij.2 = z then sz1 * sz2 else 0 := by
      intro ⟨i, j⟩
      split_ifs with hv
      · rw [Finset.filter_true_of_mem (fun p hp => by
          rcases Finset.mem_product.mp hp with ⟨hx, hy⟩; rw [hval i j p.1 hx p.2 hy, hv]),
          Finset.card_product, hcard1 i, hcard2 j]
      · rw [Finset.filter_false_of_mem (fun p hp => by
          rcases Finset.mem_product.mp hp with ⟨hx, hy⟩; rw [hval i j p.1 hx p.2 hy]; exact hv),
          Finset.card_empty]
    simp_rw [hterm, Fintype.sum_prod_type]
    unfold freqSumOfList
    rw [List.map_flatMap, list_sum_flatMap, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.map_map]
    exact (Fin.sum_univ_def _).symm
  · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ hne
    refine Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) ?_
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    rcases Finset.mem_product.mp h1 with ⟨hx1, hy1⟩
    rcases Finset.mem_product.mp h2 with ⟨hx2, hy2⟩
    by_cases hi : i1 = i2
    · subst hi
      have hj : j1 ≠ j2 := fun h => hne (by subst h; rfl)
      exact Finset.disjoint_left.mp (hdisj2 hj) hy1 hy2
    · exact Finset.disjoint_left.mp (hdisj1 hi) hx1 hx2

private lemma card_filter_partition_3 {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (S1 : Finset α) (S2 : Finset β) (S3 : Finset γ) (M1 M2 M3 sz1 sz2 sz3 : ℕ)
    (P1 : Fin M1 → Finset α) (P2 : Fin M2 → Finset β) (P3 : Fin M3 → Finset γ)
    (hdisj1 : Pairwise fun i j => Disjoint (P1 i) (P1 j))
    (hdisj2 : Pairwise fun i j => Disjoint (P2 i) (P2 j))
    (hdisj3 : Pairwise fun i j => Disjoint (P3 i) (P3 j))
    (hcov1 : Finset.univ.biUnion P1 = S1)
    (hcov2 : Finset.univ.biUnion P2 = S2)
    (hcov3 : Finset.univ.biUnion P3 = S3)
    (hcard1 : ∀ i, (P1 i).card = sz1) (hcard2 : ∀ j, (P2 j).card = sz2)
    (hcard3 : ∀ k, (P3 k).card = sz3)
    (f : α → β → γ → ℂ) (v : Fin M1 → Fin M2 → Fin M3 → ℂ)
    (hval : ∀ i j k, ∀ x ∈ P1 i, ∀ y ∈ P2 j, ∀ t ∈ P3 k, f x y t = v i j k) (z : ℂ) :
    ((S1 ×ˢ (S2 ×ˢ S3)).filter fun p => f p.1 p.2.1 p.2.2 = z).card =
      freqSumOfList ((List.finRange M1).flatMap fun i =>
        (List.finRange M2).flatMap fun j =>
          (List.finRange M3).map fun k => (v i j k, sz1 * sz2 * sz3)) z := by
  classical
  have hcov : (Finset.univ : Finset (Fin M1 × Fin M2 × Fin M3)).biUnion
      (fun ijk => P1 ijk.1 ×ˢ (P2 ijk.2.1 ×ˢ P3 ijk.2.2)) = S1 ×ˢ (S2 ×ˢ S3) := by
    ext ⟨x, y, t⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product, Prod.exists]
    rw [← hcov1, ← hcov2, ← hcov3]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, j, k, hx, hy, ht⟩ => ⟨⟨i, hx⟩, ⟨j, hy⟩, ⟨k, ht⟩⟩,
      fun ⟨⟨i, hx⟩, ⟨j, hy⟩, ⟨k, ht⟩⟩ => ⟨i, j, k, hx, hy, ht⟩⟩
  rw [← hcov, Finset.filter_biUnion, Finset.card_biUnion]
  · have hterm : ∀ ijk : Fin M1 × Fin M2 × Fin M3,
        ((P1 ijk.1 ×ˢ (P2 ijk.2.1 ×ˢ P3 ijk.2.2)).filter fun p => f p.1 p.2.1 p.2.2 = z).card =
          if v ijk.1 ijk.2.1 ijk.2.2 = z then sz1 * sz2 * sz3 else 0 := by
      intro ⟨i, j, k⟩
      split_ifs with hv
      · rw [Finset.filter_true_of_mem (fun p hp => by
          rcases Finset.mem_product.mp hp with ⟨hx, hyt⟩
          rcases Finset.mem_product.mp hyt with ⟨hy, ht⟩
          rw [hval i j k p.1 hx p.2.1 hy p.2.2 ht, hv]),
          Finset.card_product, Finset.card_product, hcard1 i, hcard2 j, hcard3 k, mul_assoc]
      · rw [Finset.filter_false_of_mem (fun p hp => by
          rcases Finset.mem_product.mp hp with ⟨hx, hyt⟩
          rcases Finset.mem_product.mp hyt with ⟨hy, ht⟩
          rw [hval i j k p.1 hx p.2.1 hy p.2.2 ht]; exact hv),
          Finset.card_empty]
    simp_rw [hterm, Fintype.sum_prod_type]
    unfold freqSumOfList
    rw [List.map_flatMap, list_sum_flatMap, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.map_flatMap, list_sum_flatMap, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.map_map]
    exact (Fin.sum_univ_def _).symm
  · intro ⟨i1, j1, k1⟩ _ ⟨i2, j2, k2⟩ _ hne
    refine Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) ?_
    rw [Finset.disjoint_left]
    intro ⟨x, y, t⟩ h1 h2
    rcases Finset.mem_product.mp h1 with ⟨hx1, hyt1⟩
    rcases Finset.mem_product.mp hyt1 with ⟨hy1, ht1⟩
    rcases Finset.mem_product.mp h2 with ⟨hx2, hyt2⟩
    rcases Finset.mem_product.mp hyt2 with ⟨hy2, ht2⟩
    by_cases hi : i1 = i2
    · subst hi
      by_cases hj : j1 = j2
      · subst hj
        have hk : k1 ≠ k2 := fun h => hne (by subst h; rfl)
        exact Finset.disjoint_left.mp (hdisj3 hk) ht1 ht2
      · exact Finset.disjoint_left.mp (hdisj2 hj) hy1 hy2
    · exact Finset.disjoint_left.mp (hdisj1 hi) hx1 hx2

private lemma dvd_pow_sub_one_of_pos (q m : ℕ) : (q - 1) ∣ (q ^ m - 1) := by
  have h1 : q - 1 ∣ q ^ m - 1 ^ m := Nat.sub_dvd_pow_sub_pow q 1 m
  simpa using h1

private lemma nat_div_dvd_of_gcd_dvd {a b c : ℕ} (ha0 : 0 < a) (ha : a ∣ c * b) :
    (a / Nat.gcd b a) ∣ c := by
  have hg_pos : 0 < Nat.gcd b a := Nat.gcd_pos_of_pos_right b ha0
  have hcop : Nat.Coprime (a / Nat.gcd b a) (b / Nat.gcd b a) :=
    (Nat.coprime_div_gcd_div_gcd hg_pos).symm
  have hdvd : (a / Nat.gcd b a) ∣ c * (b / Nat.gcd b a) := by
    rcases ha with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have h1 : Nat.gcd b a * (c * (b / Nat.gcd b a)) = Nat.gcd b a * ((a / Nat.gcd b a) * t) := by
      calc Nat.gcd b a * (c * (b / Nat.gcd b a))
          = c * (Nat.gcd b a * (b / Nat.gcd b a)) := by ring
        _ = c * b := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left b a)]
        _ = a * t := ht
        _ = (Nat.gcd b a * (a / Nat.gcd b a)) * t := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right b a)]
        _ = Nat.gcd b a * ((a / Nat.gcd b a) * t) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos h1
  exact hcop.dvd_of_dvd_mul_right hdvd

private lemma hammingWeight_cast {Fq : Type*} [Zero Fq] [DecidableEq Fq] {n m : ℕ}
    (h : n = m) (v : Fin n → Fq) (w : Fin m → Fq)
    (hvw : ∀ (i : ℕ) (hi : i < n), v ⟨i, hi⟩ = w ⟨i, h ▸ hi⟩) :
    hammingWeight v = hammingWeight w := by
  subst h
  have heq : v = w := funext fun ⟨i, hi⟩ => hvw i hi
  rw [heq]

private lemma rat_N0_M_eq {q r N0 M dM : ℕ} (hq1 : 1 < q) (hN0_pos : 0 < N0) (hM_pos : 0 < M)
    (hN0_mul : (q - 1) * N0 = r - 1) (hdM_dvd_M : dM ∣ M) (hMdM_dvd_q : (M / dM) ∣ (q - 1)) :
    ((((r - 1) * dM / (N0 * M) : ℕ) : ℂ)) = ((q : ℂ) - 1) * (dM : ℂ) / (M : ℂ) := by
  have hdiv_nat : (N0 * M) ∣ (r - 1) * dM := by
    rw [← hN0_mul]
    rcases hMdM_dvd_q with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have h1 : (q - 1) * dM = M * t := by
      calc (q - 1) * dM = (M / dM * t) * dM := by rw [ht]
        _ = (dM * (M / dM)) * t := by ring
        _ = M * t := by rw [Nat.mul_div_cancel' hdM_dvd_M]
    linear_combination N0 * h1
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hN0C : (N0 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0_pos.ne'
  have hcast_eq : (((r - 1) * dM / (N0 * M) : ℕ) : ℂ) * ((N0 : ℂ) * (M : ℂ)) =
      ((r - 1 : ℕ) : ℂ) * (dM : ℂ) := by exact_mod_cast Nat.div_mul_cancel hdiv_nat
  have hr1C : ((r - 1 : ℕ) : ℂ) = ((q : ℂ) - 1) * (N0 : ℂ) := by
    have h1 : ((r - 1 : ℕ) : ℂ) = ((q - 1 : ℕ) : ℂ) * (N0 : ℂ) := by exact_mod_cast hN0_mul.symm
    rw [h1, Nat.cast_sub (by omega), Nat.cast_one]
  rw [hr1C] at hcast_eq
  apply mul_right_cancel₀ hMC
  rw [div_mul_cancel₀ _ hMC]
  apply mul_right_cancel₀ hN0C
  linear_combination hcast_eq

private lemma rat_N0N2d2_N1_eq {q r N0 N1 N2 d2 d : ℕ}
    (hq1 : 1 < q) (hN0_pos : 0 < N0) (hN1_pos : 0 < N1) (hN2_pos : 0 < N2)
    (hN0_mul : (q - 1) * N0 = r - 1) (hd2_dvd_N2 : d2 ∣ N2)
    (hN0N2d2_dvd : (N0 * N2 / d2) ∣ (r - 1)) (hN1_dvd : N1 ∣ r - 1)
    (hd_eq : d = Nat.gcd (N0 * N2 / d2) N1) :
    ((((r - 1) * d / ((N0 * N2 / d2) * N1) : ℕ) : ℂ)) =
      ((q : ℂ) - 1) * (d : ℂ) * (d2 : ℂ) / ((N1 : ℂ) * (N2 : ℂ)) := by
  have hdiv_nat : ((N0 * N2 / d2) * N1) ∣ (r - 1) * d := by
    rcases Nat.lcm_dvd hN0N2d2_dvd hN1_dvd with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    calc (r - 1) * d = (Nat.lcm (N0 * N2 / d2) N1 * t) * d := by rw [ht]
      _ = (d * Nat.lcm (N0 * N2 / d2) N1) * t := by ring
      _ = ((N0 * N2 / d2) * N1) * t := by rw [hd_eq, Nat.gcd_mul_lcm]
  have hcast_eq : (((r - 1) * d / ((N0 * N2 / d2) * N1) : ℕ) : ℂ) *
      (((N0 * N2 / d2 : ℕ) : ℂ) * (N1 : ℂ)) = ((r - 1 : ℕ) : ℂ) * (d : ℂ) := by
    exact_mod_cast Nat.div_mul_cancel hdiv_nat
  have hM_mul : ((N0 * N2 / d2 : ℕ) : ℂ) * (d2 : ℂ) = (N0 : ℂ) * (N2 : ℂ) := by
    exact_mod_cast Nat.div_mul_cancel (dvd_mul_of_dvd_right hd2_dvd_N2 N0)
  have hr1C : ((r - 1 : ℕ) : ℂ) = ((q : ℂ) - 1) * (N0 : ℂ) := by
    have h1 : ((r - 1 : ℕ) : ℂ) = ((q - 1 : ℕ) : ℂ) * (N0 : ℂ) := by exact_mod_cast hN0_mul.symm
    rw [h1, Nat.cast_sub (by omega), Nat.cast_one]
  have hN0C : (N0 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0_pos.ne'
  have hN1C : (N1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN1_pos.ne'
  have hN2C : (N2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN2_pos.ne'
  apply mul_right_cancel₀ (mul_ne_zero hN1C hN2C)
  rw [div_mul_cancel₀ _ (mul_ne_zero hN1C hN2C)]
  apply mul_right_cancel₀ hN0C
  have hstep : (((r - 1) * d / ((N0 * N2 / d2) * N1) : ℕ) : ℂ) * ((N1 : ℂ) * (N2 : ℂ)) * (N0 : ℂ) =
      (((r - 1) * d / ((N0 * N2 / d2) * N1) : ℕ) : ℂ) * (((N0 * N2 / d2 : ℕ) : ℂ) * (N1 : ℂ)) * (d2 : ℂ) := by
    linear_combination -(((r - 1) * d / ((N0 * N2 / d2) * N1) : ℕ) : ℂ) * (N1 : ℂ) * hM_mul
  rw [hstep, hcast_eq, hr1C]; ring

-- Reusable sum evaluators for the 4 non-trivial coset cases
private lemma eval_single0_sum (p : ℕ) {Fr : Type} [Field Fr] [Fintype Fr] [DecidableEq Fr]
    [Fact p.Prime] [Algebra (ZMod p) Fr] (α : Frˣ)
    {q r N0 M dM j : ℕ} (hq1 : 1 < q) (hr1 : 0 < r - 1)
    (hα : orderOf α = r - 1) (hN0_mul : (q - 1) * N0 = r - 1)
    (hN0_dvd : N0 ∣ r - 1) (hN0_pos : 0 < N0) (hM_dvd : M ∣ r - 1) (hM_pos : 0 < M)
    (hdM_eq : dM = Nat.gcd N0 M) (hMdM_dvd_q : (M / dM) ∣ (q - 1))
    {x : Fr} (hx : x ∈ cycloClass α dM j) :
    ∑ y ∈ cycloClass α N0 0, ∑ w ∈ cycloClass α M 0, canonicalAddChar p Fr (y * x * w) =
      ((q : ℂ) - 1) * (dM : ℂ) / (M : ℂ) * gaussPeriod p α dM j := by
  have hcomm : ∑ y ∈ cycloClass α N0 0, ∑ w ∈ cycloClass α M 0, canonicalAddChar p Fr (y * x * w) =
      ∑ y ∈ cycloClass α N0 0, ∑ w ∈ cycloClass α M 0, canonicalAddChar p Fr (x * (y * w)) :=
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ =>
      congrArg (canonicalAddChar p Fr) (by ring)
  rw [hcomm, sum_mul_subgroups_cycloClass α hα hN0_dvd hM_dvd hN0_pos hM_pos hr1 0 0
    (fun w => canonicalAddChar p Fr (x * w)), zero_add, ← hdM_eq, sum_mul_cycloClass p α hx, zero_add,
    rat_N0_M_eq hq1 hN0_pos hM_pos hN0_mul (hdM_eq ▸ Nat.gcd_dvd_right N0 M) hMdM_dvd_q]

private lemma eval_single_nz_sum (p : ℕ) {Fq Fr : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field Fr] [Fintype Fr] [DecidableEq Fr]
    [Fact p.Prime] [Algebra (ZMod p) Fq] [Algebra (ZMod p) Fr] [Algebra Fq Fr]
    (α : Frˣ) (αq : Fqˣ) {q N0 M dM j k : ℕ}
    (hcardFq : Fintype.card Fq = q) (hord_αq : orderOf αq = q - 1)
    (hαq : algebraMap Fq Fr (αq : Fq) = ((α ^ N0 : Frˣ) : Fr))
    (hdM_eq : dM = Nat.gcd N0 M) (hMdM_dvd_q : (M / dM) ∣ (q - 1)) (hMdM_pos : 0 < M / dM)
    {x : Fr} (hx : x ∈ cycloClass α M j) {t : Fq} (ht : t ∈ cycloClass αq (M / dM) k) :
    ∑ y : Fqˣ, canonicalAddChar p Fq ((y : Fq) * t) *
        ∑ w ∈ cycloClass α M 0, canonicalAddChar p Fr (algebraMap Fq Fr (y : Fq) * x * w) =
      ∑ i : Fin (M / dM),
        gaussPeriod p α M (N0 * i.1 + j) * gaussPeriod p αq (M / dM) (i.1 + k) := by
  have hsum_er : ∑ y : Fqˣ, canonicalAddChar p Fq ((y : Fq) * t) *
      ∑ w ∈ cycloClass α M 0, canonicalAddChar p Fr (algebraMap Fq Fr (y : Fq) * x * w) =
      ∑ y ∈ Finset.univ.erase (0 : Fq), canonicalAddChar p Fq (y * t) *
        ∑ w ∈ cycloClass α M 0, canonicalAddChar p Fr (algebraMap Fq Fr y * x * w) := by
    refine Finset.sum_bij (fun (y : Fqˣ) _ => (y : Fq)) ?_ ?_ ?_ ?_
    · intro y _; exact Finset.mem_erase.mpr ⟨y.ne_zero, Finset.mem_univ _⟩
    · intro y1 _ y2 _ h; exact Units.ext h
    · intro y hy; exact ⟨Units.mk0 y (Finset.mem_erase.mp hy).1, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hsum_er, ← cycloClass_biUnion_erase_zero αq hcardFq hord_αq hMdM_dvd_q hMdM_pos,
    Finset.sum_biUnion (fun i1 _ i2 _ hij =>
      cycloClass_disjoint_of_lt αq hord_αq hMdM_dvd_q i1.2 i2.2 (fun h => hij (Fin.ext h)))]
  have hM_dvd_N0M : M ∣ (N0 * (M / dM)) := by
    rw [← Nat.mul_div_assoc N0 (hdM_eq ▸ Nat.gcd_dvd_right N0 M)]
    refine ⟨N0 / dM, ?_⟩
    rw [mul_comm, ← Nat.mul_div_assoc M (hdM_eq ▸ Nat.gcd_dvd_left N0 M), mul_comm M N0]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx_const : ∀ y ∈ cycloClass αq (M / dM) i.1,
      ∑ w ∈ cycloClass α M 0, canonicalAddChar p Fr (algebraMap Fq Fr y * x * w) =
        gaussPeriod p α M (N0 * i.1 + j) := by
    intro y hy
    have hymap : algebraMap Fq Fr y ∈ cycloClass α (N0 * (M / dM)) (N0 * i.1) := by
      rw [← image_cycloClass_Fq α αq hαq]; exact Finset.mem_image_of_mem _ hy
    simpa [zero_add] using sum_mul_cycloClass p α (i := 0) (mem_cycloClass_mul α (mem_cycloClass_of_dvd α hM_dvd_N0M hymap) hx)
  calc ∑ y ∈ cycloClass αq (M / dM) i.1, canonicalAddChar p Fq (y * t) *
        ∑ w ∈ cycloClass α M 0, canonicalAddChar p Fr (algebraMap Fq Fr y * x * w)
      = ∑ y ∈ cycloClass αq (M / dM) i.1,
          gaussPeriod p α M (N0 * i.1 + j) * canonicalAddChar p Fq (t * y) :=
        Finset.sum_congr rfl fun y hy => by rw [hx_const y hy, mul_comm, mul_comm y t]
    _ = gaussPeriod p α M (N0 * i.1 + j) *
          ∑ y ∈ cycloClass αq (M / dM) i.1, canonicalAddChar p Fq (t * y) := (Finset.mul_sum ..).symm
    _ = gaussPeriod p α M (N0 * i.1 + j) * gaussPeriod p αq (M / dM) (i.1 + k) := by
        rw [sum_mul_cycloClass p αq ht]

private lemma eval_both0_sum (p : ℕ) {Fr : Type} [Field Fr] [Fintype Fr] [DecidableEq Fr]
    [Fact p.Prime] [Algebra (ZMod p) Fr] (α : Frˣ)
    {q r N0 N1 N2 d2 d j k : ℕ} (hq1 : 1 < q) (hr1 : 0 < r - 1)
    (hα : orderOf α = r - 1) (hN0_mul : (q - 1) * N0 = r - 1)
    (hN0_pos : 0 < N0) (hN1_dvd : N1 ∣ r - 1) (hN1_pos : 0 < N1) (hN2_pos : 0 < N2)
    (hd2_eq : d2 = Nat.gcd N0 N2) (hN2d2_pos : 0 < N2 / d2)
    (hN0N2d2_eq : N0 * (N2 / d2) = N0 * N2 / d2)
    (hN0N2d2_dvd : (N0 * N2 / d2) ∣ r - 1) (hN0N2d2_pos : 0 < N0 * N2 / d2)
    (hd_eq : d = Nat.gcd (N0 * N2 / d2) N1)
    {a b : Fr} (ha : a ∈ cycloClass α d k) (hb : b ∈ cycloClass α N2 j) :
    ∑ y ∈ cycloClass α N0 0,
        (∑ x ∈ cycloClass α N1 0, canonicalAddChar p Fr (y * a * x)) *
        (∑ x ∈ cycloClass α N2 0, canonicalAddChar p Fr (y * b * x)) =
      (((q : ℂ) - 1) * (d : ℂ) * (d2 : ℂ) / ((N1 : ℂ) * (N2 : ℂ))) *
        ∑ i : Fin (N2 / d2),
          gaussPeriod p α N2 (N0 * i.1 + j) * gaussPeriod p α d (N0 * i.1 + k) := by
  have hsplit_N0 : cycloClass α N0 0 =
      (Finset.univ : Finset (Fin (N2 / d2))).biUnion
        (fun i => cycloClass α (N0 * N2 / d2) (N0 * i.1)) := by
    have h := cycloClass_split α hα (hN0N2d2_eq.symm ▸ hN0N2d2_dvd) hN2d2_pos 0
    simp only [zero_add, hN0N2d2_eq] at h
    exact h
  have hsplit_disj : Pairwise fun i1 i2 : Fin (N2 / d2) =>
      Disjoint (cycloClass α (N0 * N2 / d2) (N0 * i1.1)) (cycloClass α (N0 * N2 / d2) (N0 * i2.1)) := by
    have h := cycloClass_split_disjoint α hα (hN0N2d2_eq.symm ▸ hN0N2d2_dvd) hN0_pos 0
    simp only [zero_add, hN0N2d2_eq] at h
    exact h
  rw [hsplit_N0, Finset.sum_biUnion (fun i1 _ i2 _ hij => hsplit_disj hij), Finset.mul_sum]
  have hN2_dvd_M : N2 ∣ (N0 * N2 / d2) := by
    refine ⟨N0 / d2, ?_⟩
    rw [mul_comm, ← Nat.mul_div_assoc N2 (hd2_eq ▸ Nat.gcd_dvd_left N0 N2), mul_comm N2 N0]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb_const : ∀ y ∈ cycloClass α (N0 * N2 / d2) (N0 * i.1),
      ∑ x ∈ cycloClass α N2 0, canonicalAddChar p Fr (y * b * x) =
        gaussPeriod p α N2 (N0 * i.1 + j) := by
    intro y hy
    simpa [zero_add] using sum_mul_cycloClass p α (i := 0) (mem_cycloClass_mul α (mem_cycloClass_of_dvd α hN2_dvd_M hy) hb)
  have hpull : ∑ y ∈ cycloClass α (N0 * N2 / d2) (N0 * i.1),
      (∑ x ∈ cycloClass α N1 0, canonicalAddChar p Fr (y * a * x)) *
      (∑ x ∈ cycloClass α N2 0, canonicalAddChar p Fr (y * b * x)) =
      gaussPeriod p α N2 (N0 * i.1 + j) *
        ∑ y ∈ cycloClass α (N0 * N2 / d2) (N0 * i.1),
          ∑ x ∈ cycloClass α N1 0, canonicalAddChar p Fr (a * (y * x)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [hb_const y hy, mul_comm]
    exact congrArg (gaussPeriod p α N2 (N0 * i.1 + j) * ·)
      (Finset.sum_congr rfl fun x _ => congrArg (canonicalAddChar p Fr) (by ring))
  rw [hpull, sum_mul_subgroups_cycloClass α hα hN0N2d2_dvd hN1_dvd hN0N2d2_pos hN1_pos hr1
    (N0 * i.1) 0 (fun w => canonicalAddChar p Fr (a * w)), add_zero, ← hd_eq,
    sum_mul_cycloClass p α ha,
    rat_N0N2d2_N1_eq hq1 hN0_pos hN1_pos hN2_pos hN0_mul (hd2_eq ▸ Nat.gcd_dvd_right N0 N2)
      hN0N2d2_dvd hN1_dvd hd_eq,
    mul_left_comm]

private lemma eval_all_nz_sum (p : ℕ) {Fq Fr : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field Fr] [Fintype Fr] [DecidableEq Fr]
    [Fact p.Prime] [Algebra (ZMod p) Fq] [Algebra (ZMod p) Fr] [Algebra Fq Fr]
    (α : Frˣ) (αq : Fqˣ) {q N0 N1 N2 d2 d j k l : ℕ}
    (hcardFq : Fintype.card Fq = q) (hord_αq : orderOf αq = q - 1)
    (hαq : algebraMap Fq Fr (αq : Fq) = ((α ^ N0 : Frˣ) : Fr))
    (hd2_eq : d2 = Nat.gcd N0 N2) (hN2d2_dvd_q : (N2 / d2) ∣ (q - 1)) (hN2d2_pos : 0 < N2 / d2)
    (hN0N2d2_eq : N0 * (N2 / d2) = N0 * N2 / d2) (hd_eq : d = Nat.gcd (N0 * N2 / d2) N1)
    (hN1d_pos : 0 < N1 / d) (hM_eq : (N2 / d2) * (N1 / d) = N1 * N2 / (d * d2))
    (hM_dvd_q : (N1 * N2 / (d * d2)) ∣ (q - 1))
    {a b : Fr} (ha : a ∈ cycloClass α N1 j) (hb : b ∈ cycloClass α N2 k)
    {t : Fq} (ht : t ∈ cycloClass αq (N1 * N2 / (d * d2)) l) :
    ∑ y : Fqˣ, canonicalAddChar p Fq ((y : Fq) * t) *
        (∑ x ∈ cycloClass α N1 0, canonicalAddChar p Fr (algebraMap Fq Fr (y : Fq) * a * x)) *
        (∑ x ∈ cycloClass α N2 0, canonicalAddChar p Fr (algebraMap Fq Fr (y : Fq) * b * x)) =
      ∑ i : Fin (N2 / d2),
        gaussPeriod p α N2 (N0 * i.1 + k) *
          ∑ i' : Fin (N1 / d),
            gaussPeriod p α N1 (N0 * (i.1 + (N2 / d2) * i'.1) + j) *
              gaussPeriod p αq (N1 * N2 / (d * d2)) (i.1 + (N2 / d2) * i'.1 + l) := by
  have hsum_er : ∑ y : Fqˣ, canonicalAddChar p Fq ((y : Fq) * t) *
      (∑ x ∈ cycloClass α N1 0, canonicalAddChar p Fr (algebraMap Fq Fr (y : Fq) * a * x)) *
      (∑ x ∈ cycloClass α N2 0, canonicalAddChar p Fr (algebraMap Fq Fr (y : Fq) * b * x)) =
      ∑ y ∈ Finset.univ.erase (0 : Fq), canonicalAddChar p Fq (y * t) *
        (∑ x ∈ cycloClass α N1 0, canonicalAddChar p Fr (algebraMap Fq Fr y * a * x)) *
        (∑ x ∈ cycloClass α N2 0, canonicalAddChar p Fr (algebraMap Fq Fr y * b * x)) := by
    refine Finset.sum_bij (fun (y : Fqˣ) _ => (y : Fq)) ?_ ?_ ?_ ?_
    · intro y _; exact Finset.mem_erase.mpr ⟨y.ne_zero, Finset.mem_univ _⟩
    · intro y1 _ y2 _ h; exact Units.ext h
    · intro y hy; exact ⟨Units.mk0 y (Finset.mem_erase.mp hy).1, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hsum_er, ← cycloClass_biUnion_erase_zero αq hcardFq hord_αq hN2d2_dvd_q hN2d2_pos,
    Finset.sum_biUnion (fun i1 _ i2 _ hij =>
      cycloClass_disjoint_of_lt αq hord_αq hN2d2_dvd_q i1.2 i2.2 (fun h => hij (Fin.ext h)))]
  have hN2_dvd_M : N2 ∣ (N0 * (N2 / d2)) := by
    rw [hN0N2d2_eq]
    refine ⟨N0 / d2, ?_⟩
    rw [mul_comm, ← Nat.mul_div_assoc N2 (hd2_eq ▸ Nat.gcd_dvd_left N0 N2), mul_comm N2 N0]
  have hN1_dvd_N0M : N1 ∣ (N0 * (N1 * N2 / (d * d2))) := by
    refine ⟨(N0 * N2 / d2) / d, ?_⟩
    rw [← hM_eq, ← mul_assoc, hN0N2d2_eq]
    calc (N0 * N2 / d2) * (N1 / d)
        = (d * ((N0 * N2 / d2) / d)) * (N1 / d) := by
          rw [Nat.mul_div_cancel' (hd_eq ▸ Nat.gcd_dvd_left (N0 * N2 / d2) N1)]
      _ = (d * (N1 / d)) * ((N0 * N2 / d2) / d) := by ring
      _ = N1 * ((N0 * N2 / d2) / d) := by
          rw [Nat.mul_div_cancel' (hd_eq ▸ Nat.gcd_dvd_right (N0 * N2 / d2) N1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb_const : ∀ y ∈ cycloClass αq (N2 / d2) i.1,
      ∑ x ∈ cycloClass α N2 0, canonicalAddChar p Fr (algebraMap Fq Fr y * b * x) =
        gaussPeriod p α N2 (N0 * i.1 + k) := by
    intro y hy
    have hymap : algebraMap Fq Fr y ∈ cycloClass α (N0 * (N2 / d2)) (N0 * i.1) := by
      rw [← image_cycloClass_Fq α αq hαq]; exact Finset.mem_image_of_mem _ hy
    simpa [zero_add] using sum_mul_cycloClass p α (i := 0) (mem_cycloClass_mul α (mem_cycloClass_of_dvd α hN2_dvd_M hymap) hb)
  have hpull_b : ∑ y ∈ cycloClass αq (N2 / d2) i.1,
      canonicalAddChar p Fq (y * t) *
        (∑ x ∈ cycloClass α N1 0, canonicalAddChar p Fr (algebraMap Fq Fr y * a * x)) *
        (∑ x ∈ cycloClass α N2 0, canonicalAddChar p Fr (algebraMap Fq Fr y * b * x)) =
      gaussPeriod p α N2 (N0 * i.1 + k) *
        ∑ y ∈ cycloClass αq (N2 / d2) i.1, canonicalAddChar p Fq (y * t) *
          ∑ x ∈ cycloClass α N1 0, canonicalAddChar p Fr (algebraMap Fq Fr y * a * x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => by rw [hb_const y hy, mul_comm]
  rw [hpull_b]
  refine congrArg (gaussPeriod p α N2 (N0 * i.1 + k) * ·) ?_
  have hsplit_q : cycloClass αq (N2 / d2) i.1 =
      (Finset.univ : Finset (Fin (N1 / d))).biUnion
        (fun i' => cycloClass αq (N1 * N2 / (d * d2)) (i.1 + (N2 / d2) * i'.1)) := by
    have h := cycloClass_split αq hord_αq (hM_eq.symm ▸ hM_dvd_q) hN1d_pos i.1
    simp only [hM_eq] at h
    exact h
  have hsplit_q_disj : Pairwise fun a1 a2 : Fin (N1 / d) =>
      Disjoint (cycloClass αq (N1 * N2 / (d * d2)) (i.1 + (N2 / d2) * a1.1))
        (cycloClass αq (N1 * N2 / (d * d2)) (i.1 + (N2 / d2) * a2.1)) := by
    have h := cycloClass_split_disjoint αq hord_αq (hM_eq.symm ▸ hM_dvd_q) hN2d2_pos i.1
    simp only [hM_eq] at h
    exact h
  rw [hsplit_q, Finset.sum_biUnion (fun a1 _ a2 _ hne => hsplit_q_disj hne)]
  refine Finset.sum_congr rfl fun i' _ => ?_
  have ha_const : ∀ y ∈ cycloClass αq (N1 * N2 / (d * d2)) (i.1 + (N2 / d2) * i'.1),
      ∑ x ∈ cycloClass α N1 0, canonicalAddChar p Fr (algebraMap Fq Fr y * a * x) =
        gaussPeriod p α N1 (N0 * (i.1 + (N2 / d2) * i'.1) + j) := by
    intro y hy
    have hymap : algebraMap Fq Fr y ∈
        cycloClass α (N0 * (N1 * N2 / (d * d2))) (N0 * (i.1 + (N2 / d2) * i'.1)) := by
      rw [← image_cycloClass_Fq α αq hαq]; exact Finset.mem_image_of_mem _ hy
    simpa [zero_add] using sum_mul_cycloClass p α (i := 0) (mem_cycloClass_mul α (mem_cycloClass_of_dvd α hN1_dvd_N0M hymap) ha)
  calc ∑ y ∈ cycloClass αq (N1 * N2 / (d * d2)) (i.1 + (N2 / d2) * i'.1),
        canonicalAddChar p Fq (y * t) *
          ∑ x ∈ cycloClass α N1 0, canonicalAddChar p Fr (algebraMap Fq Fr y * a * x)
      = ∑ y ∈ cycloClass αq (N1 * N2 / (d * d2)) (i.1 + (N2 / d2) * i'.1),
          gaussPeriod p α N1 (N0 * (i.1 + (N2 / d2) * i'.1) + j) * canonicalAddChar p Fq (t * y) :=
        Finset.sum_congr rfl fun y hy => by rw [ha_const y hy, mul_comm, mul_comm y t]
    _ = gaussPeriod p α N1 (N0 * (i.1 + (N2 / d2) * i'.1) + j) *
          ∑ y ∈ cycloClass αq (N1 * N2 / (d * d2)) (i.1 + (N2 / d2) * i'.1),
            canonicalAddChar p Fq (t * y) := (Finset.mul_sum ..).symm
    _ = gaussPeriod p α N1 (N0 * (i.1 + (N2 / d2) * i'.1) + j) *
          gaussPeriod p αq (N1 * N2 / (d * d2)) (i.1 + (N2 / d2) * i'.1 + l) := by
        rw [sum_mul_cycloClass p αq ht]

-- ============================================================
-- Proof of Claim 6 (Theorem 4.2, Table 1)
-- ============================================================

theorem prove_claim_6 : claim_6 := by
  classical
  intro p s m _ hs hm q r Fq Fr _ _ _ _ _ _ _ _ _ _ hcardFq hcardFr α hα n1 n2 N1 N2 hn1 hn2 hcop
  intro N0 d1 d2 d g z
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ q := le_trans hp2 (Nat.le_self_pow (by omega) p)
  have hq1 : 1 < q := by omega
  have hr2 : 2 ≤ r := le_trans hq2 (Nat.le_self_pow (by omega) q)
  have hr1 : 0 < r - 1 := by omega
  have hN1_pos : 0 < N1 := Nat.pos_of_mul_pos_left (hn1 ▸ hr1)
  have hN2_pos : 0 < N2 := Nat.pos_of_mul_pos_left (hn2 ▸ hr1)
  have hdvd_q : (q - 1) ∣ (r - 1) := dvd_pow_sub_one_of_pos q m
  have hN0_mul : (q - 1) * N0 = r - 1 := Nat.mul_div_cancel' hdvd_q
  have hN0_dvd : N0 ∣ r - 1 := ⟨q - 1, by linarith⟩
  have hN0_pos : 0 < N0 := Nat.pos_of_mul_pos_left (hN0_mul ▸ hr1)
  have hN1_dvd : N1 ∣ r - 1 := ⟨n1, by linarith⟩
  have hN2_dvd : N2 ∣ r - 1 := ⟨n2, by linarith⟩
  have hd1_pos : 0 < d1 := Nat.gcd_pos_of_pos_left N1 hN0_pos
  have hd2_pos : 0 < d2 := Nat.gcd_pos_of_pos_left N2 hN0_pos
  have hd1_dvd : d1 ∣ r - 1 := dvd_trans (Nat.gcd_dvd_left N0 N1) hN0_dvd
  have hd2_dvd : d2 ∣ r - 1 := dvd_trans (Nat.gcd_dvd_left N0 N2) hN0_dvd
  have hN1d1_dvd_q : (N1 / d1) ∣ (q - 1) := nat_div_dvd_of_gcd_dvd hN1_pos (by rw [hN0_mul]; exact hN1_dvd)
  have hN2d2_dvd_q : (N2 / d2) ∣ (q - 1) := nat_div_dvd_of_gcd_dvd hN2_pos (by rw [hN0_mul]; exact hN2_dvd)
  have hN2d2_pos : 0 < N2 / d2 := Nat.div_pos (Nat.le_of_dvd hN2_pos (Nat.gcd_dvd_right N0 N2)) hd2_pos
  have hN0N2d2_eq : N0 * (N2 / d2) = N0 * N2 / d2 := (Nat.mul_div_assoc N0 (Nat.gcd_dvd_right N0 N2)).symm
  have hN0N2d2_dvd : (N0 * N2 / d2) ∣ (r - 1) := by
    rw [← hN0N2d2_eq]
    rcases hN2d2_dvd_q with ⟨t, ht⟩
    exact ⟨t, by calc r - 1 = (q - 1) * N0 := hN0_mul.symm
      _ = (N2 / d2 * t) * N0 := by rw [ht]
      _ = N0 * (N2 / d2) * t := by ring⟩
  have hN0N2d2_pos : 0 < N0 * N2 / d2 := by rw [← hN0N2d2_eq]; exact Nat.mul_pos hN0_pos hN2d2_pos
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left N1 hN0N2d2_pos
  have hd_dvd : d ∣ r - 1 := dvd_trans (Nat.gcd_dvd_right _ N1) hN1_dvd
  have hord_g : ∀ i : Fin 2, orderOf (g i) = ![n1, n2] i := by
    intro i; fin_cases i
    · change orderOf (α ^ N1) = n1
      rw [orderOf_pow_of_dvd_order α hα hN1_dvd, hn1, Nat.mul_div_cancel n1 hN1_pos]
    · change orderOf (α ^ N2) = n2
      rw [orderOf_pow_of_dvd_order α hα hN2_dvd, hn2, Nat.mul_div_cancel n2 hN2_pos]
  have hN_eq : ∀ i : Fin 2, r - 1 = ![n1, n2] i * ![N1, N2] i := by
    intro i; fin_cases i <;> assumption
  have hcop2 : Pairwise (fun i j : Fin 2 => Nat.Coprime (![n1, n2] i) (![n1, n2] j)) := by
    intro i j hij; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hcop
    · exact hcop.symm
    · exact absurd rfl hij
  let wt : Fr × Fr → ℂ := fun ab =>
    (hammingWeight (codeword (Fq := Fq) (n1 * n2) g ![ab.1, ab.2]) : ℂ)
  have hwt_formula : ∀ a b : Fr,
      wt (a, b) = ((q : ℂ) - 1) * (n1 : ℂ) * (n2 : ℂ) / (q : ℂ) -
        (1 / (q : ℂ)) * ∑ y ∈ cycloClass α N0 0,
          (∑ x ∈ cycloClass α N1 0, canonicalAddChar p Fr (y * a * x)) *
          (∑ x ∈ cycloClass α N2 0, canonicalAddChar p Fr (y * b * x)) := by
    intro a b
    have h3 := prove_claim_3 p s m hs hm Fq Fr hcardFq hcardFr α hα 2 ![n1, n2] ![N1, N2] g
      hord_g hN_eq hcop2 ![a, b]
    have hprod : (∏ i : Fin 2, ![n1, n2] i) = n1 * n2 := by simp [Fin.prod_univ_two]
    have hcw_eq : hammingWeight (codeword (Fq := Fq) (n1 * n2) g ![a, b]) =
        hammingWeight (codeword (Fq := Fq) (∏ i : Fin 2, ![n1, n2] i) g ![a, b]) :=
      hammingWeight_cast hprod.symm _ _ (fun _ _ => rfl)
    change (hammingWeight (codeword (Fq := Fq) (n1 * n2) g ![a, b]) : ℂ) = _
    rw [hcw_eq, h3]
    simp only [hprod, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hbase : ((q : ℂ) - 1) * ((n1 * n2 : ℕ) : ℂ) / (q : ℂ) =
        ((q : ℂ) - 1) * (n1 : ℂ) * (n2 : ℂ) / (q : ℂ) := by rw [Nat.cast_mul, ← mul_assoc]
    rw [hbase, sum_units_Fq_eq_cycloClass hcardFq hcardFr hq1 hr1 hdvd_q α hα
      (fun y => (∑ x ∈ cycloClass α N1 0, canonicalAddChar p Fr (y * a * x)) *
        (∑ x ∈ cycloClass α N2 0, canonicalAddChar p Fr (y * b * x)))]
  have hcard_c1 : (cycloClass α N1 0).card = n1 := by
    rw [cycloClass_card α hα hN1_dvd, hn1, Nat.mul_div_cancel n1 hN1_pos]
  have hcard_c2 : (cycloClass α N2 0).card = n2 := by
    rw [cycloClass_card α hα hN2_dvd, hn2, Nat.mul_div_cancel n2 hN2_pos]
  let S0 : Finset (Fr × Fr) := {(0, 0)}
  let S1 : Finset (Fr × Fr) := (Finset.univ.erase (0 : Fr)) ×ˢ ({0} : Finset Fr)
  let S2 : Finset (Fr × Fr) := ({0} : Finset Fr) ×ˢ (Finset.univ.erase (0 : Fr))
  let S3 : Finset (Fr × Fr) := (Finset.univ.erase (0 : Fr)) ×ˢ (Finset.univ.erase (0 : Fr))
  have hunion : (Finset.univ : Finset (Fr × Fr)) = S0 ∪ S1 ∪ S2 ∪ S3 := by
    ext ⟨a, b⟩
    simp only [Finset.mem_univ, Finset.mem_union, S0, S1, S2, S3, Finset.mem_singleton,
      Finset.mem_product, Finset.mem_erase, Prod.mk.injEq, true_iff]
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
  have hdisj01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro ⟨a, b⟩ h0 h1
    simp only [S0, S1, Finset.mem_singleton, Finset.mem_product, Finset.mem_erase, Prod.mk.injEq] at h0 h1
    tauto
  have hdisj01_2 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]; intro ⟨a, b⟩ h01 h2
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_singleton, Finset.mem_product, Finset.mem_erase, Prod.mk.injEq] at h01 h2
    tauto
  have hdisj012_3 : Disjoint (S0 ∪ S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro ⟨a, b⟩ h012 h3
    simp only [S0, S1, S2, S3, Finset.mem_union, Finset.mem_singleton, Finset.mem_product, Finset.mem_erase, Prod.mk.injEq] at h012 h3
    tauto
  have hsplit : ((Finset.univ : Finset (Fr × Fr)).filter fun ab => wt ab = z).card =
      (S0.filter fun ab => wt ab = z).card + (S1.filter fun ab => wt ab = z).card +
      (S2.filter fun ab => wt ab = z).card + (S3.filter fun ab => wt ab = z).card := by
    rw [hunion,
      Finset.filter_union, Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj012_3),
      Finset.filter_union, Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj01_2),
      Finset.filter_union, Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj01)]
  change ((Finset.univ : Finset (Fr × Fr)).filter fun ab => wt ab = z).card = _
  rw [hsplit]
  unfold table1Entries
  simp only [freqSumOfList_append]
  have hp0 : (S0.filter fun ab => wt ab = z).card = freqSumOfList [(0, 1)] z := by
    have hwt0 : wt (0, 0) = 0 := by
      have hcw0 : codeword (Fq := Fq) (n1 * n2) g ![(0 : Fr), 0] = 0 := by
        ext i; simp [codeword, Fin.sum_univ_two]
      simp [wt, hcw0, hammingWeight]
    simp only [S0, Finset.filter_singleton, hwt0, freqSumOfList, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    split_ifs <;> simp
  have hp1 : (S1.filter fun ab => wt ab = z).card =
      freqSumOfList ((List.finRange d1).map fun j =>
        (((q : ℂ) - 1) * (n1 : ℂ) * (n2 : ℂ) / (q : ℂ) -
          ((q : ℂ) - 1) * (d1 : ℂ) * (n2 : ℂ) / ((q : ℂ) * (N1 : ℂ)) *
            gaussPeriod p α d1 j.1, (r - 1) / d1)) z := by
    have hbij : (S1.filter fun ab => wt ab = z).card =
        ((Finset.univ.erase (0 : Fr)).filter fun a => wt (a, 0) = z).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hmem, hfz⟩
        rcases Finset.mem_product.mp hmem with ⟨ha, hb⟩
        have hb0 : b = 0 := Finset.mem_singleton.mp hb
        subst hb0; exact Finset.mem_filter.mpr ⟨ha, hfz⟩
      · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 hEq
        have hb1 : b1 = 0 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
        have hb2 : b2 = 0 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
        exact Prod.ext hEq (hb1.trans hb2.symm)
      · intro a ha
        rcases Finset.mem_filter.mp ha with ⟨ha', hfz⟩
        exact ⟨(a, 0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha', Finset.mem_singleton_self 0⟩, hfz⟩, rfl⟩
    rw [hbij]
    refine card_filter_partition_1 (Finset.univ.erase 0) d1 ((r - 1) / d1)
      (fun j => cycloClass α d1 j.1)
      (fun i j hij => cycloClass_disjoint_of_lt α hα hd1_dvd i.2 j.2 (fun h => hij (Fin.ext h)))
      (cycloClass_biUnion_erase_zero α hcardFr hα hd1_dvd hd1_pos)
      (fun j => cycloClass_card α hα hd1_dvd j.1)
      (fun a => wt (a, 0)) _ ?_ z
    intro j a ha
    rw [hwt_formula a 0]
    simp only [mul_zero, zero_mul, canonicalAddChar_zero, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_c2]
    rw [← Finset.sum_mul, eval_single0_sum p α hq1 hr1 hα hN0_mul hN0_dvd hN0_pos hN1_dvd hN1_pos rfl hN1d1_dvd_q ha]
    ring
  have hp2 : (S2.filter fun ab => wt ab = z).card =
      freqSumOfList ((List.finRange d2).map fun j =>
        (((q : ℂ) - 1) * (n1 : ℂ) * (n2 : ℂ) / (q : ℂ) -
          ((q : ℂ) - 1) * (d2 : ℂ) * (n1 : ℂ) / ((q : ℂ) * (N2 : ℂ)) *
            gaussPeriod p α d2 j.1, (r - 1) / d2)) z := by
    have hbij : (S2.filter fun ab => wt ab = z).card =
        ((Finset.univ.erase (0 : Fr)).filter fun b => wt (0, b) = z).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hmem, hfz⟩
        rcases Finset.mem_product.mp hmem with ⟨ha, hb⟩
        have ha0 : a = 0 := Finset.mem_singleton.mp ha
        subst ha0; exact Finset.mem_filter.mpr ⟨hb, hfz⟩
      · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 hEq
        have ha1 : a1 = 0 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
        have ha2 : a2 = 0 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
        exact Prod.ext (ha1.trans ha2.symm) hEq
      · intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hb', hfz⟩
        exact ⟨(0, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self 0, hb'⟩, hfz⟩, rfl⟩
    rw [hbij]
    refine card_filter_partition_1 (Finset.univ.erase 0) d2 ((r - 1) / d2)
      (fun j => cycloClass α d2 j.1)
      (fun i j hij => cycloClass_disjoint_of_lt α hα hd2_dvd i.2 j.2 (fun h => hij (Fin.ext h)))
      (cycloClass_biUnion_erase_zero α hcardFr hα hd2_dvd hd2_pos)
      (fun j => cycloClass_card α hα hd2_dvd j.1)
      (fun b => wt (0, b)) _ ?_ z
    intro j b hb
    rw [hwt_formula 0 b]
    simp only [mul_zero, zero_mul, canonicalAddChar_zero, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_c1]
    rw [← Finset.mul_sum, eval_single0_sum p α hq1 hr1 hα hN0_mul hN0_dvd hN0_pos hN2_dvd hN2_pos rfl hN2d2_dvd_q hb]
    ring
  have hp3 : (S3.filter fun ab => wt ab = z).card =
      freqSumOfList ((List.finRange N2).flatMap fun j =>
        (List.finRange d).map fun k =>
          (((q : ℂ) - 1) * (n1 : ℂ) * (n2 : ℂ) / (q : ℂ) -
            ((q : ℂ) - 1) * (d : ℂ) * (d2 : ℂ) / ((q : ℂ) * (N1 : ℂ) * (N2 : ℂ)) *
              ∑ i : Fin (N2 / d2),
                gaussPeriod p α N2 (N0 * i.1 + j.1) * gaussPeriod p α d (N0 * i.1 + k.1),
            (r - 1) ^ 2 / (d * N2))) z := by
    have hswap : (S3.filter fun ab => wt ab = z).card =
        (((Finset.univ.erase (0 : Fr)) ×ˢ (Finset.univ.erase (0 : Fr))).filter fun ba =>
          wt (ba.2, ba.1) = z).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) ?_
      · intro ⟨a, b⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hmem, hfz⟩
        rcases Finset.mem_product.mp hmem with ⟨ha, hb⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hfz⟩
      · intro ⟨b, a⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hmem, hfz⟩
        rcases Finset.mem_product.mp hmem with ⟨hb, ha⟩
        exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hfz⟩, rfl⟩
    rw [hswap]
    have hsz : ((r - 1) / N2) * ((r - 1) / d) = (r - 1) ^ 2 / (d * N2) := by
      have h1 : (d * N2) * (((r - 1) / N2) * ((r - 1) / d)) = (r - 1) ^ 2 := by
        calc (d * N2) * (((r - 1) / N2) * ((r - 1) / d))
            = (N2 * ((r - 1) / N2)) * (d * ((r - 1) / d)) := by ring
          _ = (r - 1) * (r - 1) := by rw [Nat.mul_div_cancel' hN2_dvd, Nat.mul_div_cancel' hd_dvd]
          _ = (r - 1) ^ 2 := by ring
      rw [← h1, Nat.mul_div_cancel_left _ (Nat.mul_pos hd_pos hN2_pos)]
    rw [← hsz]
    refine card_filter_partition_2 (Finset.univ.erase 0) (Finset.univ.erase 0) N2 d
      ((r - 1) / N2) ((r - 1) / d)
      (fun j => cycloClass α N2 j.1) (fun k => cycloClass α d k.1)
      (fun i j hij => cycloClass_disjoint_of_lt α hα hN2_dvd i.2 j.2 (fun h => hij (Fin.ext h)))
      (fun i j hij => cycloClass_disjoint_of_lt α hα hd_dvd i.2 j.2 (fun h => hij (Fin.ext h)))
      (cycloClass_biUnion_erase_zero α hcardFr hα hN2_dvd hN2_pos)
      (cycloClass_biUnion_erase_zero α hcardFr hα hd_dvd hd_pos)
      (fun j => cycloClass_card α hα hN2_dvd j.1)
      (fun k => cycloClass_card α hα hd_dvd k.1)
      (fun b a => wt (a, b)) _ ?_ z
    intro j k b hb a ha
    rw [hwt_formula a b,
      eval_both0_sum p α hq1 hr1 hα hN0_mul hN0_pos hN1_dvd hN1_pos hN2_pos rfl hN2d2_pos
        hN0N2d2_eq hN0N2d2_dvd hN0N2d2_pos rfl ha hb]
    ring
  rw [hp0, hp1, hp2, hp3]

-- ============================================================
-- Proof of Claim 7 (Corollary 4.7, Table 2)
-- ============================================================

theorem prove_claim_7 : claim_7 := by
  classical
  intro p s m _ hs hm q r Fq Fr _ _ _ _ _ _ _ _ _ _ hcardFq hcardFr α hα N0 αq hαq n2 N2 hn2 d2 g2 z
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ q := le_trans hp2 (Nat.le_self_pow (by omega) p)
  have hq1 : 1 < q := by omega
  have hr2 : 2 ≤ r := le_trans hq2 (Nat.le_self_pow (by omega) q)
  have hr1 : 0 < r - 1 := by omega
  have hN2_pos : 0 < N2 := Nat.pos_of_mul_pos_left (hn2 ▸ hr1)
  have hdvd_q : (q - 1) ∣ (r - 1) := dvd_pow_sub_one_of_pos q m
  have hN0_mul : (q - 1) * N0 = r - 1 := Nat.mul_div_cancel' hdvd_q
  have hN0_dvd : N0 ∣ r - 1 := ⟨q - 1, by linarith⟩
  have hN0_pos : 0 < N0 := Nat.pos_of_mul_pos_left (hN0_mul ▸ hr1)
  have hN2_dvd : N2 ∣ r - 1 := ⟨n2, by linarith⟩
  have hd2_pos : 0 < d2 := Nat.gcd_pos_of_pos_left N2 hN0_pos
  have hd2_dvd : d2 ∣ r - 1 := dvd_trans (Nat.gcd_dvd_left N0 N2) hN0_dvd
  have hN2d2_dvd_q : (N2 / d2) ∣ (q - 1) := nat_div_dvd_of_gcd_dvd hN2_pos (by rw [hN0_mul]; exact hN2_dvd)
  have hN2d2_pos : 0 < N2 / d2 := Nat.div_pos (Nat.le_of_dvd hN2_pos (Nat.gcd_dvd_right N0 N2)) hd2_pos
  have hord_αq : orderOf αq = q - 1 := orderOf_αq_eq hq1 hr1 hdvd_q α hα αq hαq
  let cw : Fq × Fr → Fin n2 → Fq := fun tb i =>
    tb.1 + Algebra.trace Fq Fr (tb.2 * ((g2 ^ (i : ℕ) : Frˣ) : Fr))
  let wt : Fq × Fr → ℂ := fun tb => (hammingWeight (cw tb) : ℂ)
  have hwt_formula : ∀ (t : Fq) (b : Fr),
      wt (t, b) = ((q : ℂ) - 1) * (n2 : ℂ) / (q : ℂ) -
        (1 / (q : ℂ)) * ∑ y : Fqˣ,
          canonicalAddChar p Fq ((y : Fq) * t) *
            ∑ x ∈ cycloClass α N2 0, canonicalAddChar p Fr (algebraMap Fq Fr (y : Fq) * b * x) := by
    intro t b
    obtain ⟨a, ha⟩ := trace_surjective_fin (Fq := Fq) (Fr := Fr) t
    have hord_g : ∀ i : Fin 2, orderOf (![(1 : Frˣ), g2] i) = ![1, n2] i := by
      intro i; fin_cases i
      · simp
      · change orderOf (α ^ N2) = n2
        rw [orderOf_pow_of_dvd_order α hα hN2_dvd, hn2, Nat.mul_div_cancel n2 hN2_pos]
    have hN_eq : ∀ i : Fin 2, r - 1 = ![1, n2] i * ![r - 1, N2] i := by
      intro i; fin_cases i
      · simp
      · exact hn2
    have hcop2 : Pairwise (fun i j : Fin 2 => Nat.Coprime (![1, n2] i) (![1, n2] j)) := by
      intro i j hij; fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact Nat.coprime_one_left n2
      · exact Nat.coprime_one_right n2
      · exact absurd rfl hij
    have h3 := prove_claim_3 p s m hs hm Fq Fr hcardFq hcardFr α hα 2 ![1, n2] ![r - 1, N2]
      ![(1 : Frˣ), g2] hord_g hN_eq hcop2 ![a, b]
    have hprod : (∏ i : Fin 2, ![1, n2] i) = n2 := by simp [Fin.prod_univ_two]
    have hcw_eq : hammingWeight (cw (t, b)) =
        hammingWeight (codeword (Fq := Fq) (∏ i : Fin 2, ![1, n2] i) ![(1 : Frˣ), g2] ![a, b]) :=
      hammingWeight_cast hprod.symm _ _ fun i hi => by
        simp [cw, codeword, Fin.sum_univ_two, map_add, ha]
    have hc_r1 : cycloClass α (r - 1) 0 = {1} := by
      have hα1 : α ^ (r - 1) = 1 := by rw [← hα, pow_orderOf_eq_one]
      ext x
      simp only [cycloClass, hα1, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, pow_zero, one_mul, Finset.mem_singleton]
      exact ⟨fun ⟨u, hu, hx⟩ => by rw [← hx, hu]; rfl, fun hx => ⟨1, rfl, by simp [hx]⟩⟩
    change (hammingWeight (cw (t, b)) : ℂ) = _
    rw [hcw_eq, h3]
    simp only [hprod, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      hc_r1, Finset.sum_singleton, mul_one]
    have hsum_eq : ∑ y : Fqˣ, canonicalAddChar p Fr (algebraMap Fq Fr (y : Fq) * a) *
          ∑ x ∈ cycloClass α N2 0, canonicalAddChar p Fr (algebraMap Fq Fr (y : Fq) * b * x) =
        ∑ y : Fqˣ, canonicalAddChar p Fq ((y : Fq) * t) *
          ∑ x ∈ cycloClass α N2 0, canonicalAddChar p Fr (algebraMap Fq Fr (y : Fq) * b * x) :=
      Finset.sum_congr rfl fun y _ => by rw [canonicalAddChar_tower p Fq Fr (y : Fq) a, ha]
    rw [hsum_eq]
  let S0 : Finset (Fq × Fr) := {(0, 0)}
  let S1 : Finset (Fq × Fr) := (Finset.univ.erase (0 : Fq)) ×ˢ ({0} : Finset Fr)
  let S2 : Finset (Fq × Fr) := ({0} : Finset Fq) ×ˢ (Finset.univ.erase (0 : Fr))
  let S3 : Finset (Fq × Fr) := (Finset.univ.erase (0 : Fq)) ×ˢ (Finset.univ.erase (0 : Fr))
  have hunion : (Finset.univ : Finset (Fq × Fr)) = S0 ∪ S1 ∪ S2 ∪ S3 := by
    ext ⟨t, b⟩
    simp only [Finset.mem_univ, Finset.mem_union, S0, S1, S2, S3, Finset.mem_singleton,
      Finset.mem_product, Finset.mem_erase, Prod.mk.injEq, true_iff]
    by_cases ht : t = 0 <;> by_cases hb : b = 0 <;> simp [ht, hb]
  have hdisj01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro ⟨t, b⟩ h0 h1
    simp only [S0, S1, Finset.mem_singleton, Finset.mem_product, Finset.mem_erase, Prod.mk.injEq] at h0 h1
    tauto
  have hdisj01_2 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]; intro ⟨t, b⟩ h01 h2
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_singleton, Finset.mem_product, Finset.mem_erase, Prod.mk.injEq] at h01 h2
    tauto
  have hdisj012_3 : Disjoint (S0 ∪ S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro ⟨t, b⟩ h012 h3
    simp only [S0, S1, S2, S3, Finset.mem_union, Finset.mem_singleton, Finset.mem_product, Finset.mem_erase, Prod.mk.injEq] at h012 h3
    tauto
  have hsplit : ((Finset.univ : Finset (Fq × Fr)).filter fun tb => wt tb = z).card =
      (S0.filter fun tb => wt tb = z).card + (S1.filter fun tb => wt tb = z).card +
      (S2.filter fun tb => wt tb = z).card + (S3.filter fun tb => wt tb = z).card := by
    rw [hunion,
      Finset.filter_union, Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj012_3),
      Finset.filter_union, Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj01_2),
      Finset.filter_union, Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj01)]
  change ((Finset.univ : Finset (Fq × Fr)).filter fun tb => wt tb = z).card = _
  rw [hsplit]
  unfold table2Entries
  simp only [freqSumOfList_append]
  have hp0 : (S0.filter fun tb => wt tb = z).card = freqSumOfList [(0, 1)] z := by
    have h0 : wt (0, 0) = 0 := by simp [wt, cw, hammingWeight]
    simp only [S0, Finset.filter_singleton, h0, freqSumOfList, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    split_ifs <;> simp
  have hp1 : (S1.filter fun tb => wt tb = z).card = freqSumOfList [((n2 : ℂ), q - 1)] z := by
    have hval : ∀ p ∈ S1, wt p = (n2 : ℂ) := by
      intro ⟨t, b⟩ hp
      simp only [S1, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton] at hp
      rcases hp with ⟨ht0, rfl⟩
      simp [wt, cw, hammingWeight, ht0]
    have hcardS1 : S1.card = q - 1 := by
      rw [Finset.card_product, Finset.card_singleton, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardFq]
    simp only [freqSumOfList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    split_ifs with hz
    · rw [Finset.filter_true_of_mem (fun p hp => by rw [hval p hp, hz]), hcardS1]
    · rw [Finset.filter_false_of_mem (fun p hp => by rw [hval p hp]; exact hz), Finset.card_empty]
  have hp2 : (S2.filter fun tb => wt tb = z).card =
      freqSumOfList ((List.finRange d2).map fun j =>
        (((q : ℂ) - 1) * (n2 : ℂ) / (q : ℂ) -
          ((q : ℂ) - 1) * (d2 : ℂ) / ((q : ℂ) * (N2 : ℂ)) *
            gaussPeriod p α d2 j.1, (r - 1) / d2)) z := by
    have hbij : (S2.filter fun tb => wt tb = z).card =
        ((Finset.univ.erase (0 : Fr)).filter fun b => wt (0, b) = z).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro ⟨t, b⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hmem, hfz⟩
        rcases Finset.mem_product.mp hmem with ⟨ht, hb⟩
        have ht0 : t = 0 := Finset.mem_singleton.mp ht
        subst ht0; exact Finset.mem_filter.mpr ⟨hb, hfz⟩
      · intro ⟨t1, b1⟩ h1 ⟨t2, b2⟩ h2 hEq
        have ht1 : t1 = 0 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
        have ht2 : t2 = 0 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
        exact Prod.ext (ht1.trans ht2.symm) hEq
      · intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hb', hfz⟩
        exact ⟨(0, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self 0, hb'⟩, hfz⟩, rfl⟩
    rw [hbij]
    refine card_filter_partition_1 (Finset.univ.erase 0) d2 ((r - 1) / d2)
      (fun j => cycloClass α d2 j.1)
      (fun i j hij => cycloClass_disjoint_of_lt α hα hd2_dvd i.2 j.2 (fun h => hij (Fin.ext h)))
      (cycloClass_biUnion_erase_zero α hcardFr hα hd2_dvd hd2_pos)
      (fun j => cycloClass_card α hα hd2_dvd j.1)
      (fun b => wt (0, b)) _ ?_ z
    intro j b hb
    rw [hwt_formula 0 b]
    simp only [mul_zero, canonicalAddChar_zero, one_mul]
    rw [sum_units_Fq_eq_cycloClass hcardFq hcardFr hq1 hr1 hdvd_q α hα
      (fun y => ∑ x ∈ cycloClass α N2 0, canonicalAddChar p Fr (y * b * x)),
      eval_single0_sum p α hq1 hr1 hα hN0_mul hN0_dvd hN0_pos hN2_dvd hN2_pos rfl hN2d2_dvd_q hb]
    ring
  have hp3 : (S3.filter fun tb => wt tb = z).card =
      freqSumOfList ((List.finRange N2).flatMap fun j =>
        (List.finRange (N2 / d2)).map fun l =>
          (((q : ℂ) - 1) * (n2 : ℂ) / (q : ℂ) - (1 / (q : ℂ)) *
            ∑ i : Fin (N2 / d2),
              gaussPeriod p α N2 (N0 * i.1 + j.1) * gaussPeriod p αq (N2 / d2) (i.1 + l.1),
            d2 * (q - 1) * (r - 1) / (N2 ^ 2))) z := by
    have hswap : (S3.filter fun tb => wt tb = z).card =
        (((Finset.univ.erase (0 : Fr)) ×ˢ (Finset.univ.erase (0 : Fq))).filter fun bt =>
          wt (bt.2, bt.1) = z).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) ?_
      · intro ⟨t, b⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hmem, hfz⟩
        rcases Finset.mem_product.mp hmem with ⟨ht, hb⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ht⟩, hfz⟩
      · intro ⟨b, t⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hmem, hfz⟩
        rcases Finset.mem_product.mp hmem with ⟨hb, ht⟩
        exact ⟨(t, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht, hb⟩, hfz⟩, rfl⟩
    rw [hswap]
    have hsz : ((r - 1) / N2) * ((q - 1) / (N2 / d2)) = d2 * (q - 1) * (r - 1) / (N2 ^ 2) := by
      have h1 : N2 ^ 2 * (((r - 1) / N2) * ((q - 1) / (N2 / d2))) = d2 * (q - 1) * (r - 1) := by
        have hA : N2 * ((r - 1) / N2) = r - 1 := Nat.mul_div_cancel' hN2_dvd
        have hB : d2 * (N2 / d2) = N2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right N0 N2)
        have hC : (N2 / d2) * ((q - 1) / (N2 / d2)) = q - 1 := Nat.mul_div_cancel' hN2d2_dvd_q
        have hD : N2 * ((q - 1) / (N2 / d2)) = d2 * (q - 1) := by
          calc N2 * ((q - 1) / (N2 / d2)) = (d2 * (N2 / d2)) * ((q - 1) / (N2 / d2)) := congrArg (· * _) hB.symm
            _ = d2 * ((N2 / d2) * ((q - 1) / (N2 / d2))) := by ring
            _ = d2 * (q - 1) := congrArg (d2 * ·) hC
        calc N2 ^ 2 * (((r - 1) / N2) * ((q - 1) / (N2 / d2)))
            = (N2 * ((r - 1) / N2)) * (N2 * ((q - 1) / (N2 / d2))) := by ring
          _ = (r - 1) * (d2 * (q - 1)) := by rw [hA, hD]
          _ = d2 * (q - 1) * (r - 1) := by ring
      rw [← h1, Nat.mul_div_cancel_left _ (pow_pos hN2_pos 2)]
    rw [← hsz]
    refine card_filter_partition_2 (Finset.univ.erase 0) (Finset.univ.erase 0) N2 (N2 / d2)
      ((r - 1) / N2) ((q - 1) / (N2 / d2))
      (fun j => cycloClass α N2 j.1) (fun l => cycloClass αq (N2 / d2) l.1)
      (fun i j hij => cycloClass_disjoint_of_lt α hα hN2_dvd i.2 j.2 (fun h => hij (Fin.ext h)))
      (fun i j hij => cycloClass_disjoint_of_lt αq hord_αq hN2d2_dvd_q i.2 j.2 (fun h => hij (Fin.ext h)))
      (cycloClass_biUnion_erase_zero α hcardFr hα hN2_dvd hN2_pos)
      (cycloClass_biUnion_erase_zero αq hcardFq hord_αq hN2d2_dvd_q hN2d2_pos)
      (fun j => cycloClass_card α hα hN2_dvd j.1)
      (fun l => cycloClass_card αq hord_αq hN2d2_dvd_q l.1)
      (fun b t => wt (t, b)) _ ?_ z
    intro j l b hb t ht
    rw [hwt_formula t b, eval_single_nz_sum p α αq hcardFq hord_αq hαq rfl hN2d2_dvd_q hN2d2_pos hb ht]
  rw [hp0, hp1, hp2, hp3]

-- ============================================================
-- Proof of Claim 8 (Theorem 5.1, Table 3)
-- ============================================================

theorem prove_claim_8 : claim_8 := by
  classical
  intro p s m _ hs hm q r Fq Fr _ _ _ _ _ _ _ _ _ _ hcardFq hcardFr α hα N0 αq hαq
  intro n1 n2 N1 N2 hn1 hn2 hcop d1 d2 d g1 g2 z
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ q := le_trans hp2 (Nat.le_self_pow (by omega) p)
  have hq1 : 1 < q := by omega
  have hr2 : 2 ≤ r := le_trans hq2 (Nat.le_self_pow (by omega) q)
  have hr1 : 0 < r - 1 := by omega
  have hN1_pos : 0 < N1 := Nat.pos_of_mul_pos_left (hn1 ▸ hr1)
  have hN2_pos : 0 < N2 := Nat.pos_of_mul_pos_left (hn2 ▸ hr1)
  have hdvd_q : (q - 1) ∣ (r - 1) := dvd_pow_sub_one_of_pos q m
  have hN0_mul : (q - 1) * N0 = r - 1 := Nat.mul_div_cancel' hdvd_q
  have hN0_dvd : N0 ∣ r - 1 := ⟨q - 1, by linarith⟩
  have hN0_pos : 0 < N0 := Nat.pos_of_mul_pos_left (hN0_mul ▸ hr1)
  have hN1_dvd : N1 ∣ r - 1 := ⟨n1, by linarith⟩
  have hN2_dvd : N2 ∣ r - 1 := ⟨n2, by linarith⟩
  have hd1_pos : 0 < d1 := Nat.gcd_pos_of_pos_left N1 hN0_pos
  have hd2_pos : 0 < d2 := Nat.gcd_pos_of_pos_left N2 hN0_pos
  have hd1_dvd : d1 ∣ r - 1 := dvd_trans (Nat.gcd_dvd_left N0 N1) hN0_dvd
  have hd2_dvd : d2 ∣ r - 1 := dvd_trans (Nat.gcd_dvd_left N0 N2) hN0_dvd
  have hN1d1_dvd_q : (N1 / d1) ∣ (q - 1) := nat_div_dvd_of_gcd_dvd hN1_pos (by rw [hN0_mul]; exact hN1_dvd)
  have hN2d2_dvd_q : (N2 / d2) ∣ (q - 1) := nat_div_dvd_of_gcd_dvd hN2_pos (by rw [hN0_mul]; exact hN2_dvd)
  have hN1d1_pos : 0 < N1 / d1 := Nat.div_pos (Nat.le_of_dvd hN1_pos (Nat.gcd_dvd_right N0 N1)) hd1_pos
  have hN2d2_pos : 0 < N2 / d2 := Nat.div_pos (Nat.le_of_dvd hN2_pos (Nat.gcd_dvd_right N0 N2)) hd2_pos
  have hN0N2d2_eq : N0 * (N2 / d2) = N0 * N2 / d2 := (Nat.mul_div_assoc N0 (Nat.gcd_dvd_right N0 N2)).symm
  have hN0N2d2_dvd : (N0 * N2 / d2) ∣ (r - 1) := by
    rw [← hN0N2d2_eq]
    rcases hN2d2_dvd_q with ⟨t, ht⟩
    exact ⟨t, by calc r - 1 = (q - 1) * N0 := hN0_mul.symm
      _ = (N2 / d2 * t) * N0 := by rw [ht]
      _ = N0 * (N2 / d2) * t := by ring⟩
  have hN0N2d2_pos : 0 < N0 * N2 / d2 := by rw [← hN0N2d2_eq]; exact Nat.mul_pos hN0_pos hN2d2_pos
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left N1 hN0N2d2_pos
  have hd_dvd : d ∣ r - 1 := dvd_trans (Nat.gcd_dvd_right _ N1) hN1_dvd
  have hN1d_pos : 0 < N1 / d := Nat.div_pos (Nat.le_of_dvd hN1_pos (Nat.gcd_dvd_right _ N1)) hd_pos
  have hM_eq : (N2 / d2) * (N1 / d) = N1 * N2 / (d * d2) := by
    have h1 : (d * d2) * ((N2 / d2) * (N1 / d)) = N1 * N2 := by
      calc (d * d2) * ((N2 / d2) * (N1 / d))
          = (d * (N1 / d)) * (d2 * (N2 / d2)) := by ring
        _ = N1 * N2 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ N1), Nat.mul_div_cancel' (Nat.gcd_dvd_right N0 N2)]
    rw [← h1, Nat.mul_div_cancel_left _ (Nat.mul_pos hd_pos hd2_pos)]
  have hM_pos : 0 < N1 * N2 / (d * d2) := by rw [← hM_eq]; exact Nat.mul_pos hN2d2_pos hN1d_pos
  have hM_dvd_q : (N1 * N2 / (d * d2)) ∣ (q - 1) := by
    have hlcm : Nat.lcm (N0 * N2 / d2) N1 ∣ (r - 1) := Nat.lcm_dvd hN0N2d2_dvd hN1_dvd
    have hlcm_eq : Nat.lcm (N0 * N2 / d2) N1 = N0 * (N1 * N2 / (d * d2)) := by
      apply Nat.eq_of_mul_eq_mul_left hd_pos
      rw [Nat.gcd_mul_lcm, ← hM_eq, ← hN0N2d2_eq]
      calc N0 * (N2 / d2) * N1 = N0 * (N2 / d2) * (d * (N1 / d)) := by
            rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ N1)]
        _ = d * (N0 * ((N2 / d2) * (N1 / d))) := by ring
    rw [hlcm_eq, ← hN0_mul] at hlcm
    rcases hlcm with ⟨t, ht⟩
    exact ⟨t, Nat.eq_of_mul_eq_mul_left hN0_pos (by linarith)⟩
  have hord_αq : orderOf αq = q - 1 := orderOf_αq_eq hq1 hr1 hdvd_q α hα αq hαq
  have hcard_c1 : (cycloClass α N1 0).card = n1 := by
    rw [cycloClass_card α hα hN1_dvd, hn1, Nat.mul_div_cancel n1 hN1_pos]
  have hcard_c2 : (cycloClass α N2 0).card = n2 := by
    rw [cycloClass_card α hα hN2_dvd, hn2, Nat.mul_div_cancel n2 hN2_pos]
  let cw : Fr × Fr × Fq → Fin (n1 * n2) → Fq := fun abt i =>
    Algebra.trace Fq Fr (abt.1 * ((g1 ^ (i : ℕ) : Frˣ) : Fr) +
      abt.2.1 * ((g2 ^ (i : ℕ) : Frˣ) : Fr)) + abt.2.2
  let wt : Fr × Fr × Fq → ℂ := fun abt => (hammingWeight (cw abt) : ℂ)
  have hwt_formula : ∀ (a b : Fr) (t : Fq),
      wt (a, b, t) = ((q : ℂ) - 1) * (n1 : ℂ) * (n2 : ℂ) / (q : ℂ) -
        (1 / (q : ℂ)) * ∑ y : Fqˣ,
          canonicalAddChar p Fq ((y : Fq) * t) *
            (∑ x ∈ cycloClass α N1 0, canonicalAddChar p Fr (algebraMap Fq Fr (y : Fq) * a * x)) *
            (∑ x ∈ cycloClass α N2 0, canonicalAddChar p Fr (algebraMap Fq Fr (y : Fq) * b * x)) := by
    intro a b t
    obtain ⟨c, hc⟩ := trace_surjective_fin (Fq := Fq) (Fr := Fr) t
    have hord_g : ∀ i : Fin 3, orderOf (![g1, g2, (1 : Frˣ)] i) = ![n1, n2, 1] i := by
      intro i; fin_cases i
      · change orderOf (α ^ N1) = n1
        rw [orderOf_pow_of_dvd_order α hα hN1_dvd, hn1, Nat.mul_div_cancel n1 hN1_pos]
      · change orderOf (α ^ N2) = n2
        rw [orderOf_pow_of_dvd_order α hα hN2_dvd, hn2, Nat.mul_div_cancel n2 hN2_pos]
      · simp
    have hN_eq : ∀ i : Fin 3, r - 1 = ![n1, n2, 1] i * ![N1, N2, r - 1] i := by
      intro i; fin_cases i
      · exact hn1
      · exact hn2
      · simp
    have hcop3 : Pairwise (fun i j : Fin 3 => Nat.Coprime (![n1, n2, 1] i) (![n1, n2, 1] j)) := by
      intro i j hij; fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hcop
      · exact Nat.coprime_one_right n1
      · exact hcop.symm
      · exact absurd rfl hij
      · exact Nat.coprime_one_right n2
      · exact Nat.coprime_one_left n1
      · exact Nat.coprime_one_left n2
      · exact absurd rfl hij
    have h3 := prove_claim_3 p s m hs hm Fq Fr hcardFq hcardFr α hα 3 ![n1, n2, 1] ![N1, N2, r - 1]
      ![g1, g2, (1 : Frˣ)] hord_g hN_eq hcop3 ![a, b, c]
    have hprod : (∏ i : Fin 3, ![n1, n2, 1] i) = n1 * n2 := by simp [Fin.prod_univ_three]
    have hcw_eq : hammingWeight (cw (a, b, t)) =
        hammingWeight (codeword (Fq := Fq) (∏ i : Fin 3, ![n1, n2, 1] i) ![g1, g2, (1 : Frˣ)] ![a, b, c]) :=
      hammingWeight_cast hprod.symm _ _ fun i hi => by
        simp [cw, codeword, Fin.sum_univ_three, map_add, hc]
    have hc_r1 : cycloClass α (r - 1) 0 = {1} := by
      have hα1 : α ^ (r - 1) = 1 := by rw [← hα, pow_orderOf_eq_one]
      ext x
      simp only [cycloClass, hα1, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, pow_zero, one_mul, Finset.mem_singleton]
      exact ⟨fun ⟨u, hu, hx⟩ => by rw [← hx, hu]; rfl, fun hx => ⟨1, rfl, by simp [hx]⟩⟩
    change (hammingWeight (cw (a, b, t)) : ℂ) = _
    rw [hcw_eq, h3]
    simp only [hprod, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hc_r1, Finset.sum_singleton, mul_one]
    have hbase : ((q : ℂ) - 1) * ((n1 * n2 : ℕ) : ℂ) / (q : ℂ) =
        ((q : ℂ) - 1) * (n1 : ℂ) * (n2 : ℂ) / (q : ℂ) := by rw [Nat.cast_mul, ← mul_assoc]
    have hsum_eq : ∑ y : Fqˣ,
        (∑ x ∈ cycloClass α N1 0, canonicalAddChar p Fr (algebraMap Fq Fr (y : Fq) * a * x)) *
        (∑ x ∈ cycloClass α N2 0, canonicalAddChar p Fr (algebraMap Fq Fr (y : Fq) * b * x)) *
        canonicalAddChar p Fr (algebraMap Fq Fr (y : Fq) * c) =
      ∑ y : Fqˣ, canonicalAddChar p Fq ((y : Fq) * t) *
        (∑ x ∈ cycloClass α N1 0, canonicalAddChar p Fr (algebraMap Fq Fr (y : Fq) * a * x)) *
        (∑ x ∈ cycloClass α N2 0, canonicalAddChar p Fr (algebraMap Fq Fr (y : Fq) * b * x)) :=
      Finset.sum_congr rfl fun y _ => by
        rw [canonicalAddChar_tower p Fq Fr (y : Fq) c, hc, mul_comm, ← mul_assoc]
    rw [hbase, hsum_eq]
  let Z0 : Finset Fr := {0}
  let NZ : Finset Fr := Finset.univ.erase (0 : Fr)
  let Q0 : Finset Fq := {0}
  let QNZ : Finset Fq := Finset.univ.erase (0 : Fq)
  let P1 := Z0 ×ˢ (Z0 ×ˢ Q0)
  let P2 := Z0 ×ˢ (Z0 ×ˢ QNZ)
  let P3 := Z0 ×ˢ (NZ ×ˢ Q0)
  let P4 := Z0 ×ˢ (NZ ×ˢ QNZ)
  let P5 := NZ ×ˢ (Z0 ×ˢ Q0)
  let P6 := NZ ×ˢ (Z0 ×ˢ QNZ)
  let P7 := NZ ×ˢ (NZ ×ˢ Q0)
  let P8 := NZ ×ˢ (NZ ×ˢ QNZ)
  have hsplit8 : ((Finset.univ : Finset (Fr × Fr × Fq)).filter fun abt => wt abt = z).card =
      (P1.filter fun abt => wt abt = z).card + (P2.filter fun abt => wt abt = z).card +
      (P3.filter fun abt => wt abt = z).card + (P4.filter fun abt => wt abt = z).card +
      (P5.filter fun abt => wt abt = z).card + (P6.filter fun abt => wt abt = z).card +
      (P7.filter fun abt => wt abt = z).card + (P8.filter fun abt => wt abt = z).card := by
    have hFr : (Finset.univ : Finset Fr) = Z0 ∪ NZ := by
      ext x
      simp only [Z0, NZ, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase, and_true, true_iff]
      exact eq_or_ne x 0
    have hFq : (Finset.univ : Finset Fq) = Q0 ∪ QNZ := by
      ext x
      simp only [Q0, QNZ, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase, and_true, true_iff]
      exact eq_or_ne x 0
    have hdFr : Disjoint Z0 NZ := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_erase.mp h2).1 (Finset.mem_singleton.mp h1)
    have hdFq : Disjoint Q0 QNZ := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_erase.mp h2).1 (Finset.mem_singleton.mp h1)
    have hcu : ∀ (X Y : Finset (Fr × Fr × Fq)), Disjoint X Y →
        ((X ∪ Y).filter fun abt => wt abt = z).card =
          (X.filter fun abt => wt abt = z).card + (Y.filter fun abt => wt abt = z).card := fun X Y h => by
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) h)]
    have hdl : ∀ {X1 X2 : Finset Fr} {Y : Finset (Fr × Fq)}, Disjoint X1 X2 → Disjoint (X1 ×ˢ Y) (X2 ×ˢ Y) := fun h => by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact Finset.disjoint_left.mp h (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1
    have hdr : ∀ {X : Finset Fr} {Y1 Y2 : Finset (Fr × Fq)}, Disjoint Y1 Y2 → Disjoint (X ×ˢ Y1) (X ×ˢ Y2) := fun h => by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact Finset.disjoint_left.mp h (Finset.mem_product.mp h1).2 (Finset.mem_product.mp h2).2
    have hdl2 : ∀ {X1 X2 : Finset Fr} {Y : Finset Fq}, Disjoint X1 X2 → Disjoint (X1 ×ˢ Y) (X2 ×ˢ Y) := fun h => by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact Finset.disjoint_left.mp h (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1
    have hdr2 : ∀ {X : Finset Fr} {Y1 Y2 : Finset Fq}, Disjoint Y1 Y2 → Disjoint (X ×ˢ Y1) (X ×ˢ Y2) := fun h => by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact Finset.disjoint_left.mp h (Finset.mem_product.mp h1).2 (Finset.mem_product.mp h2).2
    have huniv : (Finset.univ : Finset (Fr × Fr × Fq)) =
        (Z0 ∪ NZ) ×ˢ ((Z0 ∪ NZ) ×ˢ (Q0 ∪ QNZ)) := by
      rw [← hFr, ← hFq, Finset.univ_product_univ, Finset.univ_product_univ]
    have h4 : ∀ A : Finset Fr, ((A ×ˢ ((Z0 ∪ NZ) ×ˢ (Q0 ∪ QNZ))).filter fun abt => wt abt = z).card =
        ((A ×ˢ (Z0 ×ˢ Q0)).filter fun abt => wt abt = z).card +
        ((A ×ˢ (Z0 ×ˢ QNZ)).filter fun abt => wt abt = z).card +
        ((A ×ˢ (NZ ×ˢ Q0)).filter fun abt => wt abt = z).card +
        ((A ×ˢ (NZ ×ˢ QNZ)).filter fun abt => wt abt = z).card := fun A => by
      rw [Finset.union_product, Finset.product_union, hcu _ _ (hdr (hdl2 hdFr)),
        Finset.product_union, Finset.product_union, hcu _ _ (hdr (hdr2 hdFq)),
        Finset.product_union, Finset.product_union, hcu _ _ (hdr (hdr2 hdFq))]
      ring
    rw [huniv, Finset.union_product, hcu _ _ (hdl hdFr), h4 Z0, h4 NZ]
    ring
  change ((Finset.univ : Finset (Fr × Fr × Fq)).filter fun abt => wt abt = z).card = _
  rw [hsplit8]
  unfold table3Entries
  simp only [freqSumOfList_append]
  have hp1 : (P1.filter fun abt => wt abt = z).card = freqSumOfList [(0, 1)] z := by
    have hP1 : P1 = {(0, 0, 0)} := by ext ⟨a, b, t⟩; simp [P1, Z0, Q0]
    have h0 : wt (0, 0, 0) = 0 := by simp [wt, cw, hammingWeight]
    rw [hP1]
    simp only [Finset.filter_singleton, h0, freqSumOfList, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    split_ifs <;> simp
  have hp2 : (P2.filter fun abt => wt abt = z).card = freqSumOfList [(((n1 * n2 : ℕ) : ℂ), q - 1)] z := by
    have hval : ∀ p ∈ P2, wt p = ((n1 * n2 : ℕ) : ℂ) := by
      intro ⟨a, b, t⟩ hp
      simp only [P2, Z0, QNZ, Finset.mem_product, Finset.mem_singleton, Finset.mem_erase] at hp
      rcases hp with ⟨rfl, rfl, ht0, _⟩
      simp [wt, cw, hammingWeight, ht0]
    have hcardP2 : P2.card = q - 1 := by
      dsimp only [P2, Z0, QNZ]
      rw [Finset.card_product, Finset.card_product, Finset.card_singleton,
        one_mul, one_mul, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardFq]
    simp only [freqSumOfList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    split_ifs with hz
    · rw [Finset.filter_true_of_mem (fun p hp => by rw [hval p hp, hz]), hcardP2]
    · rw [Finset.filter_false_of_mem (fun p hp => by rw [hval p hp]; exact hz), Finset.card_empty]
  have hp3 : (P3.filter fun abt => wt abt = z).card =
      freqSumOfList ((List.finRange d2).map fun j =>
        (((q : ℂ) - 1) * (n1 : ℂ) * (n2 : ℂ) / (q : ℂ) -
          ((q : ℂ) - 1) * (d2 : ℂ) * (n1 : ℂ) / ((q : ℂ) * (N2 : ℂ)) *
            gaussPeriod p α d2 j.1, (r - 1) / d2)) z := by
    have hbij : (P3.filter fun abt => wt abt = z).card = (NZ.filter fun b => wt (0, b, 0) = z).card := by
      refine Finset.card_bij (fun p _ => p.2.1) ?_ ?_ ?_
      · intro ⟨a, b, t⟩ hp; rcases Finset.mem_filter.mp hp with ⟨hmem, hfz⟩
        simp only [P3, Z0, Q0, Finset.mem_product, Finset.mem_singleton] at hmem
        rcases hmem with ⟨rfl, hb, rfl⟩; exact Finset.mem_filter.mpr ⟨hb, hfz⟩
      · intro ⟨a1, b1, t1⟩ h1 ⟨a2, b2, t2⟩ h2 hEq
        have hm1 := (Finset.mem_filter.mp h1).1; have hm2 := (Finset.mem_filter.mp h2).1
        simp only [P3, Z0, Q0, Finset.mem_product, Finset.mem_singleton] at hm1 hm2
        exact Prod.ext (hm1.1.trans hm2.1.symm) (Prod.ext hEq (hm1.2.2.trans hm2.2.2.symm))
      · intro b hb; rcases Finset.mem_filter.mp hb with ⟨hb', hfz⟩
        exact ⟨(0, b, 0), Finset.mem_filter.mpr ⟨by simp [P3, Z0, Q0, hb'], hfz⟩, rfl⟩
    rw [hbij]
    refine card_filter_partition_1 NZ d2 ((r - 1) / d2) (fun j => cycloClass α d2 j.1)
      (fun i j hij => cycloClass_disjoint_of_lt α hα hd2_dvd i.2 j.2 (fun h => hij (Fin.ext h)))
      (cycloClass_biUnion_erase_zero α hcardFr hα hd2_dvd hd2_pos)
      (fun j => cycloClass_card α hα hd2_dvd j.1) (fun b => wt (0, b, 0)) _ ?_ z
    intro j b hb
    rw [hwt_formula 0 b 0]
    simp only [mul_zero, zero_mul, canonicalAddChar_zero, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_c1]
    rw [← Finset.mul_sum, sum_units_Fq_eq_cycloClass hcardFq hcardFr hq1 hr1 hdvd_q α hα
      (fun y => ∑ x ∈ cycloClass α N2 0, canonicalAddChar p Fr (y * b * x)),
      eval_single0_sum p α hq1 hr1 hα hN0_mul hN0_dvd hN0_pos hN2_dvd hN2_pos rfl hN2d2_dvd_q hb]
    ring
  have hp4 : (P4.filter fun abt => wt abt = z).card =
      freqSumOfList ((List.finRange N2).flatMap fun j =>
        (List.finRange (N2 / d2)).map fun k =>
          (((q : ℂ) - 1) * (n1 : ℂ) * (n2 : ℂ) / (q : ℂ) -
            (n1 : ℂ) / (q : ℂ) * ∑ i : Fin (N2 / d2),
              gaussPeriod p α N2 (N0 * i.1 + j.1) * gaussPeriod p αq (N2 / d2) (i.1 + k.1),
            d2 * (q - 1) * (r - 1) / (N2 ^ 2))) z := by
    have hbij : (P4.filter fun abt => wt abt = z).card =
        ((NZ ×ˢ QNZ).filter fun bt => wt (0, bt.1, bt.2) = z).card := by
      refine Finset.card_bij (fun p _ => (p.2.1, p.2.2)) ?_ ?_ ?_
      · intro ⟨a, b, t⟩ hp; rcases Finset.mem_filter.mp hp with ⟨hmem, hfz⟩
        simp only [P4, Z0, Finset.mem_product, Finset.mem_singleton] at hmem
        rcases hmem with ⟨rfl, hb, ht⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ht⟩, hfz⟩
      · intro ⟨a1, b1, t1⟩ h1 ⟨a2, b2, t2⟩ h2 hEq
        have hm1 := (Finset.mem_filter.mp h1).1; have hm2 := (Finset.mem_filter.mp h2).1
        simp only [P4, Z0, Finset.mem_product, Finset.mem_singleton] at hm1 hm2
        exact Prod.ext (hm1.1.trans hm2.1.symm) hEq
      · intro ⟨b, t⟩ hp; rcases Finset.mem_filter.mp hp with ⟨hmem, hfz⟩
        rcases Finset.mem_product.mp hmem with ⟨hb, ht⟩
        exact ⟨(0, b, t), Finset.mem_filter.mpr ⟨by simp [P4, Z0, hb, ht], hfz⟩, rfl⟩
    rw [hbij]
    have hsz : ((r - 1) / N2) * ((q - 1) / (N2 / d2)) = d2 * (q - 1) * (r - 1) / (N2 ^ 2) := by
      have h1 : N2 ^ 2 * (((r - 1) / N2) * ((q - 1) / (N2 / d2))) = d2 * (q - 1) * (r - 1) := by
        have hA : N2 * ((r - 1) / N2) = r - 1 := Nat.mul_div_cancel' hN2_dvd
        have hB : d2 * (N2 / d2) = N2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right N0 N2)
        have hC : (N2 / d2) * ((q - 1) / (N2 / d2)) = q - 1 := Nat.mul_div_cancel' hN2d2_dvd_q
        have hD : N2 * ((q - 1) / (N2 / d2)) = d2 * (q - 1) := by
          calc N2 * ((q - 1) / (N2 / d2)) = (d2 * (N2 / d2)) * ((q - 1) / (N2 / d2)) := congrArg (· * _) hB.symm
            _ = d2 * ((N2 / d2) * ((q - 1) / (N2 / d2))) := by ring
            _ = d2 * (q - 1) := congrArg (d2 * ·) hC
        calc N2 ^ 2 * (((r - 1) / N2) * ((q - 1) / (N2 / d2)))
            = (N2 * ((r - 1) / N2)) * (N2 * ((q - 1) / (N2 / d2))) := by ring
          _ = (r - 1) * (d2 * (q - 1)) := by rw [hA, hD]
          _ = d2 * (q - 1) * (r - 1) := by ring
      rw [← h1, Nat.mul_div_cancel_left _ (pow_pos hN2_pos 2)]
    rw [← hsz]
    refine card_filter_partition_2 NZ QNZ N2 (N2 / d2) ((r - 1) / N2) ((q - 1) / (N2 / d2))
      (fun j => cycloClass α N2 j.1) (fun k => cycloClass αq (N2 / d2) k.1)
      (fun i j hij => cycloClass_disjoint_of_lt α hα hN2_dvd i.2 j.2 (fun h => hij (Fin.ext h)))
      (fun i j hij => cycloClass_disjoint_of_lt αq hord_αq hN2d2_dvd_q i.2 j.2 (fun h => hij (Fin.ext h)))
      (cycloClass_biUnion_erase_zero α hcardFr hα hN2_dvd hN2_pos)
      (cycloClass_biUnion_erase_zero αq hcardFq hord_αq hN2d2_dvd_q hN2d2_pos)
      (fun j => cycloClass_card α hα hN2_dvd j.1)
      (fun k => cycloClass_card αq hord_αq hN2d2_dvd_q k.1) (fun b t => wt (0, b, t)) _ ?_ z
    intro j k b hb t ht
    rw [hwt_formula 0 b t]
    simp only [mul_zero, zero_mul, canonicalAddChar_zero, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_c1]
    have hfac : ∑ y : Fqˣ, canonicalAddChar p Fq ((y : Fq) * t) * (n1 : ℂ) *
        ∑ x ∈ cycloClass α N2 0, canonicalAddChar p Fr (algebraMap Fq Fr (y : Fq) * b * x) =
        (n1 : ℂ) * ∑ y : Fqˣ, canonicalAddChar p Fq ((y : Fq) * t) *
          ∑ x ∈ cycloClass α N2 0, canonicalAddChar p Fr (algebraMap Fq Fr (y : Fq) * b * x) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hfac, eval_single_nz_sum p α αq hcardFq hord_αq hαq rfl hN2d2_dvd_q hN2d2_pos hb ht]; ring
  have hp5 : (P5.filter fun abt => wt abt = z).card =
      freqSumOfList ((List.finRange d1).map fun j =>
        (((q : ℂ) - 1) * (n1 : ℂ) * (n2 : ℂ) / (q : ℂ) -
          ((q : ℂ) - 1) * (d1 : ℂ) * (n2 : ℂ) / ((q : ℂ) * (N1 : ℂ)) *
            gaussPeriod p α d1 j.1, (r - 1) / d1)) z := by
    have hbij : (P5.filter fun abt => wt abt = z).card = (NZ.filter fun a => wt (a, 0, 0) = z).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro ⟨a, b, t⟩ hp; rcases Finset.mem_filter.mp hp with ⟨hmem, hfz⟩
        simp only [P5, Z0, Q0, Finset.mem_product, Finset.mem_singleton] at hmem
        rcases hmem with ⟨ha, rfl, rfl⟩; exact Finset.mem_filter.mpr ⟨ha, hfz⟩
      · intro ⟨a1, b1, t1⟩ h1 ⟨a2, b2, t2⟩ h2 hEq
        have hm1 := (Finset.mem_filter.mp h1).1; have hm2 := (Finset.mem_filter.mp h2).1
        simp only [P5, Z0, Q0, Finset.mem_product, Finset.mem_singleton] at hm1 hm2
        exact Prod.ext hEq (Prod.ext (hm1.2.1.trans hm2.2.1.symm) (hm1.2.2.trans hm2.2.2.symm))
      · intro a ha; rcases Finset.mem_filter.mp ha with ⟨ha', hfz⟩
        exact ⟨(a, 0, 0), Finset.mem_filter.mpr ⟨by simp [P5, Z0, Q0, ha'], hfz⟩, rfl⟩
    rw [hbij]
    refine card_filter_partition_1 NZ d1 ((r - 1) / d1) (fun j => cycloClass α d1 j.1)
      (fun i j hij => cycloClass_disjoint_of_lt α hα hd1_dvd i.2 j.2 (fun h => hij (Fin.ext h)))
      (cycloClass_biUnion_erase_zero α hcardFr hα hd1_dvd hd1_pos)
      (fun j => cycloClass_card α hα hd1_dvd j.1) (fun a => wt (a, 0, 0)) _ ?_ z
    intro j a ha
    rw [hwt_formula a 0 0]
    simp only [mul_zero, zero_mul, canonicalAddChar_zero, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_c2]
    rw [← Finset.sum_mul, sum_units_Fq_eq_cycloClass hcardFq hcardFr hq1 hr1 hdvd_q α hα
      (fun y => ∑ x ∈ cycloClass α N1 0, canonicalAddChar p Fr (y * a * x)),
      eval_single0_sum p α hq1 hr1 hα hN0_mul hN0_dvd hN0_pos hN1_dvd hN1_pos rfl hN1d1_dvd_q ha]
    ring
  have hp6 : (P6.filter fun abt => wt abt = z).card =
      freqSumOfList ((List.finRange N1).flatMap fun j =>
        (List.finRange (N1 / d1)).map fun k =>
          (((q : ℂ) - 1) * (n1 : ℂ) * (n2 : ℂ) / (q : ℂ) -
            (n2 : ℂ) / (q : ℂ) * ∑ i : Fin (N1 / d1),
              gaussPeriod p α N1 (N0 * i.1 + j.1) * gaussPeriod p αq (N1 / d1) (i.1 + k.1),
            d1 * (q - 1) * (r - 1) / (N1 ^ 2))) z := by
    have hbij : (P6.filter fun abt => wt abt = z).card =
        ((NZ ×ˢ QNZ).filter fun at' => wt (at'.1, 0, at'.2) = z).card := by
      refine Finset.card_bij (fun p _ => (p.1, p.2.2)) ?_ ?_ ?_
      · intro ⟨a, b, t⟩ hp; rcases Finset.mem_filter.mp hp with ⟨hmem, hfz⟩
        simp only [P6, Z0, Finset.mem_product, Finset.mem_singleton] at hmem
        rcases hmem with ⟨ha, rfl, ht⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ht⟩, hfz⟩
      · intro ⟨a1, b1, t1⟩ h1 ⟨a2, b2, t2⟩ h2 hEq
        have hm1 := (Finset.mem_filter.mp h1).1; have hm2 := (Finset.mem_filter.mp h2).1
        simp only [P6, Z0, Finset.mem_product, Finset.mem_singleton] at hm1 hm2
        rcases Prod.mk.inj hEq with ⟨haEq, htEq⟩
        exact Prod.ext haEq (Prod.ext (hm1.2.1.trans hm2.2.1.symm) htEq)
      · intro ⟨a, t⟩ hp; rcases Finset.mem_filter.mp hp with ⟨hmem, hfz⟩
        rcases Finset.mem_product.mp hmem with ⟨ha, ht⟩
        exact ⟨(a, 0, t), Finset.mem_filter.mpr ⟨by simp [P6, Z0, ha, ht], hfz⟩, rfl⟩
    rw [hbij]
    have hsz : ((r - 1) / N1) * ((q - 1) / (N1 / d1)) = d1 * (q - 1) * (r - 1) / (N1 ^ 2) := by
      have h1 : N1 ^ 2 * (((r - 1) / N1) * ((q - 1) / (N1 / d1))) = d1 * (q - 1) * (r - 1) := by
        have hA : N1 * ((r - 1) / N1) = r - 1 := Nat.mul_div_cancel' hN1_dvd
        have hB : d1 * (N1 / d1) = N1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right N0 N1)
        have hC : (N1 / d1) * ((q - 1) / (N1 / d1)) = q - 1 := Nat.mul_div_cancel' hN1d1_dvd_q
        have hD : N1 * ((q - 1) / (N1 / d1)) = d1 * (q - 1) := by
          calc N1 * ((q - 1) / (N1 / d1)) = (d1 * (N1 / d1)) * ((q - 1) / (N1 / d1)) := congrArg (· * _) hB.symm
            _ = d1 * ((N1 / d1) * ((q - 1) / (N1 / d1))) := by ring
            _ = d1 * (q - 1) := congrArg (d1 * ·) hC
        calc N1 ^ 2 * (((r - 1) / N1) * ((q - 1) / (N1 / d1)))
            = (N1 * ((r - 1) / N1)) * (N1 * ((q - 1) / (N1 / d1))) := by ring
          _ = (r - 1) * (d1 * (q - 1)) := by rw [hA, hD]
          _ = d1 * (q - 1) * (r - 1) := by ring
      rw [← h1, Nat.mul_div_cancel_left _ (pow_pos hN1_pos 2)]
    rw [← hsz]
    refine card_filter_partition_2 NZ QNZ N1 (N1 / d1) ((r - 1) / N1) ((q - 1) / (N1 / d1))
      (fun j => cycloClass α N1 j.1) (fun k => cycloClass αq (N1 / d1) k.1)
      (fun i j hij => cycloClass_disjoint_of_lt α hα hN1_dvd i.2 j.2 (fun h => hij (Fin.ext h)))
      (fun i j hij => cycloClass_disjoint_of_lt αq hord_αq hN1d1_dvd_q i.2 j.2 (fun h => hij (Fin.ext h)))
      (cycloClass_biUnion_erase_zero α hcardFr hα hN1_dvd hN1_pos)
      (cycloClass_biUnion_erase_zero αq hcardFq hord_αq hN1d1_dvd_q hN1d1_pos)
      (fun j => cycloClass_card α hα hN1_dvd j.1)
      (fun k => cycloClass_card αq hord_αq hN1d1_dvd_q k.1) (fun a t => wt (a, 0, t)) _ ?_ z
    intro j k a ha t ht
    rw [hwt_formula a 0 t]
    simp only [mul_zero, zero_mul, canonicalAddChar_zero, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_c2]
    have hfac : ∑ y : Fqˣ, canonicalAddChar p Fq ((y : Fq) * t) *
        (∑ x ∈ cycloClass α N1 0, canonicalAddChar p Fr (algebraMap Fq Fr (y : Fq) * a * x)) * (n2 : ℂ) =
        (n2 : ℂ) * ∑ y : Fqˣ, canonicalAddChar p Fq ((y : Fq) * t) *
          ∑ x ∈ cycloClass α N1 0, canonicalAddChar p Fr (algebraMap Fq Fr (y : Fq) * a * x) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hfac, eval_single_nz_sum p α αq hcardFq hord_αq hαq rfl hN1d1_dvd_q hN1d1_pos ha ht]; ring
  have hp7 : (P7.filter fun abt => wt abt = z).card =
      freqSumOfList ((List.finRange N2).flatMap fun j =>
        (List.finRange d).map fun k =>
          (((q : ℂ) - 1) * (n1 : ℂ) * (n2 : ℂ) / (q : ℂ) -
            ((q : ℂ) - 1) * (d : ℂ) * (d2 : ℂ) / ((q : ℂ) * (N1 : ℂ) * (N2 : ℂ)) *
              ∑ i : Fin (N2 / d2),
                gaussPeriod p α N2 (N0 * i.1 + j.1) * gaussPeriod p α d (N0 * i.1 + k.1),
            (r - 1) ^ 2 / (d * N2))) z := by
    have hbij : (P7.filter fun abt => wt abt = z).card =
        ((NZ ×ˢ NZ).filter fun ba => wt (ba.2, ba.1, 0) = z).card := by
      refine Finset.card_bij (fun p _ => (p.2.1, p.1)) ?_ ?_ ?_
      · intro ⟨a, b, t⟩ hp; rcases Finset.mem_filter.mp hp with ⟨hmem, hfz⟩
        simp only [P7, Q0, Finset.mem_product, Finset.mem_singleton] at hmem
        rcases hmem with ⟨ha, hb, rfl⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hfz⟩
      · intro ⟨a1, b1, t1⟩ h1 ⟨a2, b2, t2⟩ h2 hEq
        have hm1 := (Finset.mem_filter.mp h1).1; have hm2 := (Finset.mem_filter.mp h2).1
        simp only [P7, Q0, Finset.mem_product, Finset.mem_singleton] at hm1 hm2
        rcases Prod.mk.inj hEq with ⟨hbEq, haEq⟩
        exact Prod.ext haEq (Prod.ext hbEq (hm1.2.2.trans hm2.2.2.symm))
      · intro ⟨b, a⟩ hp; rcases Finset.mem_filter.mp hp with ⟨hmem, hfz⟩
        rcases Finset.mem_product.mp hmem with ⟨hb, ha⟩
        exact ⟨(a, b, 0), Finset.mem_filter.mpr ⟨by simp [P7, Q0, ha, hb], hfz⟩, rfl⟩
    rw [hbij]
    have hsz : ((r - 1) / N2) * ((r - 1) / d) = (r - 1) ^ 2 / (d * N2) := by
      have h1 : (d * N2) * (((r - 1) / N2) * ((r - 1) / d)) = (r - 1) ^ 2 := by
        calc (d * N2) * (((r - 1) / N2) * ((r - 1) / d))
            = (N2 * ((r - 1) / N2)) * (d * ((r - 1) / d)) := by ring
          _ = (r - 1) ^ 2 := by rw [Nat.mul_div_cancel' hN2_dvd, Nat.mul_div_cancel' hd_dvd]; ring
      rw [← h1, Nat.mul_div_cancel_left _ (Nat.mul_pos hd_pos hN2_pos)]
    rw [← hsz]
    refine card_filter_partition_2 NZ NZ N2 d ((r - 1) / N2) ((r - 1) / d)
      (fun j => cycloClass α N2 j.1) (fun k => cycloClass α d k.1)
      (fun i j hij => cycloClass_disjoint_of_lt α hα hN2_dvd i.2 j.2 (fun h => hij (Fin.ext h)))
      (fun i j hij => cycloClass_disjoint_of_lt α hα hd_dvd i.2 j.2 (fun h => hij (Fin.ext h)))
      (cycloClass_biUnion_erase_zero α hcardFr hα hN2_dvd hN2_pos)
      (cycloClass_biUnion_erase_zero α hcardFr hα hd_dvd hd_pos)
      (fun j => cycloClass_card α hα hN2_dvd j.1)
      (fun k => cycloClass_card α hα hd_dvd k.1) (fun b a => wt (a, b, 0)) _ ?_ z
    intro j k b hb a ha
    rw [hwt_formula a b 0]
    simp only [mul_zero, canonicalAddChar_zero, one_mul]
    rw [sum_units_Fq_eq_cycloClass hcardFq hcardFr hq1 hr1 hdvd_q α hα
      (fun y => (∑ x ∈ cycloClass α N1 0, canonicalAddChar p Fr (y * a * x)) *
        (∑ x ∈ cycloClass α N2 0, canonicalAddChar p Fr (y * b * x))),
      eval_both0_sum p α hq1 hr1 hα hN0_mul hN0_pos hN1_dvd hN1_pos hN2_pos rfl hN2d2_pos
        hN0N2d2_eq hN0N2d2_dvd hN0N2d2_pos rfl ha hb]
    ring
  have hp8 : (P8.filter fun abt => wt abt = z).card =
      freqSumOfList ((List.finRange N1).flatMap fun j =>
        (List.finRange N2).flatMap fun k =>
          (List.finRange (N1 * N2 / (d * d2))).map fun l =>
            (((q : ℂ) - 1) * (n1 : ℂ) * (n2 : ℂ) / (q : ℂ) - (1 / (q : ℂ)) *
              ∑ i : Fin (N2 / d2),
                gaussPeriod p α N2 (N0 * i.1 + k.1) *
                  ∑ i' : Fin (N1 / d),
                    gaussPeriod p α N1 (N0 * (i.1 + (N2 / d2) * i'.1) + j.1) *
                      gaussPeriod p αq (N1 * N2 / (d * d2)) (i.1 + (N2 / d2) * i'.1 + l.1),
              d * d2 * (q - 1) * (r - 1) ^ 2 / (N1 ^ 2 * N2 ^ 2))) z := by
    have hsz : ((r - 1) / N1) * ((r - 1) / N2) * ((q - 1) / (N1 * N2 / (d * d2))) =
        d * d2 * (q - 1) * (r - 1) ^ 2 / (N1 ^ 2 * N2 ^ 2) := by
      have h1 : (N1 ^ 2 * N2 ^ 2) * (((r - 1) / N1) * ((r - 1) / N2) * ((q - 1) / (N1 * N2 / (d * d2)))) =
          d * d2 * (q - 1) * (r - 1) ^ 2 := by
        have hA1 : N1 * ((r - 1) / N1) = r - 1 := Nat.mul_div_cancel' hN1_dvd
        have hA2 : N2 * ((r - 1) / N2) = r - 1 := Nat.mul_div_cancel' hN2_dvd
        have hdd2 : (d * d2) * (N1 * N2 / (d * d2)) = N1 * N2 := by
          rw [← hM_eq]
          calc (d * d2) * ((N2 / d2) * (N1 / d)) = (d * (N1 / d)) * (d2 * (N2 / d2)) := by ring
            _ = N1 * N2 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ N1), Nat.mul_div_cancel' (Nat.gcd_dvd_right N0 N2)]
        have hC : (N1 * N2 / (d * d2)) * ((q - 1) / (N1 * N2 / (d * d2))) = q - 1 := Nat.mul_div_cancel' hM_dvd_q
        have hD : (N1 * N2) * ((q - 1) / (N1 * N2 / (d * d2))) = (d * d2) * (q - 1) := by
          calc (N1 * N2) * ((q - 1) / (N1 * N2 / (d * d2)))
              = ((d * d2) * (N1 * N2 / (d * d2))) * ((q - 1) / (N1 * N2 / (d * d2))) := congrArg (· * _) hdd2.symm
            _ = (d * d2) * ((N1 * N2 / (d * d2)) * ((q - 1) / (N1 * N2 / (d * d2)))) := by ring
            _ = (d * d2) * (q - 1) := congrArg ((d * d2) * ·) hC
        calc (N1 ^ 2 * N2 ^ 2) * (((r - 1) / N1) * ((r - 1) / N2) * ((q - 1) / (N1 * N2 / (d * d2))))
            = (N1 * ((r - 1) / N1)) * (N2 * ((r - 1) / N2)) * ((N1 * N2) * ((q - 1) / (N1 * N2 / (d * d2)))) := by ring
          _ = (r - 1) * (r - 1) * ((d * d2) * (q - 1)) := by rw [hA1, hA2, hD]
          _ = d * d2 * (q - 1) * (r - 1) ^ 2 := by ring
      rw [← h1, Nat.mul_div_cancel_left _ (Nat.mul_pos (pow_pos hN1_pos 2) (pow_pos hN2_pos 2))]
    rw [← hsz]
    refine card_filter_partition_3 NZ NZ QNZ N1 N2 (N1 * N2 / (d * d2))
      ((r - 1) / N1) ((r - 1) / N2) ((q - 1) / (N1 * N2 / (d * d2)))
      (fun j => cycloClass α N1 j.1) (fun k => cycloClass α N2 k.1)
      (fun l => cycloClass αq (N1 * N2 / (d * d2)) l.1)
      (fun i j hij => cycloClass_disjoint_of_lt α hα hN1_dvd i.2 j.2 (fun h => hij (Fin.ext h)))
      (fun i j hij => cycloClass_disjoint_of_lt α hα hN2_dvd i.2 j.2 (fun h => hij (Fin.ext h)))
      (fun i j hij => cycloClass_disjoint_of_lt αq hord_αq hM_dvd_q i.2 j.2 (fun h => hij (Fin.ext h)))
      (cycloClass_biUnion_erase_zero α hcardFr hα hN1_dvd hN1_pos)
      (cycloClass_biUnion_erase_zero α hcardFr hα hN2_dvd hN2_pos)
      (cycloClass_biUnion_erase_zero αq hcardFq hord_αq hM_dvd_q hM_pos)
      (fun j => cycloClass_card α hα hN1_dvd j.1)
      (fun k => cycloClass_card α hα hN2_dvd k.1)
      (fun l => cycloClass_card αq hord_αq hM_dvd_q l.1)
      (fun a b t => wt (a, b, t)) _ ?_ z
    intro j k l a ha b hb t ht
    rw [hwt_formula a b t,
      eval_all_nz_sum p α αq hcardFq hord_αq hαq rfl hN2d2_dvd_q hN2d2_pos
        hN0N2d2_eq rfl hN1d_pos hM_eq hM_dvd_q ha hb ht]
  rw [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8]

end Audit.A3070
