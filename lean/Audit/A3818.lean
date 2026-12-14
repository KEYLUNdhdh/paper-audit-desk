import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Pi
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3818

abbrev HaahF := ZMod 2
abbrev HaahSite := Fin 3 → ℤ

-- Figure 1 fixes x toward the front, y to the right, and z up.
def haahCorner : Fin 8 → HaahSite :=
  ![![1, 0, 1], ![1, 1, 1], ![1, 0, 0], ![1, 1, 0],
    ![0, 1, 0], ![0, 0, 0], ![0, 1, 1], ![0, 0, 1]]

def haahOpposite (i : Fin 8) : Fin 8 := if i < 4 then i + 4 else i - 4

theorem haahCornerInCube (i : Fin 8) (a : Fin 3) : 0 ≤ haahCorner i a ∧ haahCorner i a ≤ 1 := by
  fin_cases i <;> fin_cases a <;> decide

theorem haahOppositeAt (i : Fin 8) (a : Fin 3) : haahCorner (haahOpposite i) a = 1 - haahCorner i a := by
  fin_cases i <;> fin_cases a <;> decide

theorem haahCornerInjective : Function.Injective haahCorner := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl |
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [haahCorner] at h0 h1 h2

-- Bit order x1,z1,x2,z2.  The two bits of I,X,Z,Y are 0,1,2,3.
def haahCommBit (p q : ℕ) : Bool :=
  (p.testBit 0 && q.testBit 1) ^^ (p.testBit 1 && q.testBit 0) ^^
  (p.testBit 2 && q.testBit 3) ^^ (p.testBit 3 && q.testBit 2)

def haahSwapQubits (p : ℕ) : ℕ := (p % 4) * 4 + p / 4

def haahXfromZ (p : ℕ) : ℕ := haahSwapQubits (p / 2)

def haahPrintedZ : Fin 18 → Fin 8 → ℕ := ![
  ![5, 2, 14, 13, 10, 0, 9, 6],
  ![2, 10, 8, 2, 8, 0, 2, 8],
  ![8, 10, 2, 2, 2, 10, 8, 2],
  ![8, 10, 10, 2, 10, 0, 8, 8],
  ![8, 10, 2, 2, 8, 0, 8, 2],
  ![2, 10, 0, 10, 2, 0, 8, 8],
  ![2, 0, 2, 10, 8, 10, 0, 8],
  ![2, 10, 2, 8, 8, 0, 0, 10],
  ![2, 2, 8, 10, 8, 0, 8, 2],
  ![2, 8, 10, 10, 8, 10, 0, 8],
  ![2, 8, 2, 10, 8, 10, 2, 2],
  ![2, 10, 0, 8, 2, 0, 8, 10],
  ![2, 8, 10, 10, 2, 0, 0, 8],
  ![2, 10, 8, 2, 8, 0, 0, 10],
  ![2, 8, 10, 10, 8, 0, 10, 8],
  ![2, 8, 0, 10, 8, 10, 0, 2],
  ![2, 2, 0, 8, 8, 10, 0, 10],
  ![2, 10, 8, 2, 8, 2, 2, 10]]

def haahGenerator (c : Fin 18) (second : Bool) (i : Fin 8) : ℕ :=
  if second then
    let p := haahPrintedZ c (haahOpposite i)
    if c = 0 then p else haahXfromZ p
  else haahPrintedZ c i

def haahBitField (v : Bool) : HaahF := if v then 1 else 0

def haahPairing (p q : ℕ) : HaahF := haahBitField (haahCommBit p q)

def haahRelativeShift (r : Fin 3 → Fin 3) : HaahSite := fun i => (r i : ℤ) - 1

def haahTwoCubeCommutation (c : Fin 18) (s t : Bool) (d : HaahSite) : HaahF :=
  ∑ i : Fin 8, ∑ j : Fin 8,
    if haahCorner i = d + haahCorner j then haahPairing (haahGenerator c s i) (haahGenerator c t j)
    else 0

def haahCubicCommutes : Prop :=
  ∀ c : Fin 18, ∀ s t : Bool, ∀ d : HaahSite, haahTwoCubeCommutation c s t d = 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 2048 in
theorem haahCubeRowsCommuteAtNearShift :
    ∀ c : Fin 18, ∀ s t : Bool, ∀ a b d : Fin 3,
      haahTwoCubeCommutation c s t (haahRelativeShift ![a,b,d]) = 0 := by
  decide

theorem haahProveCubicCommutes : haahCubicCommutes := by
  intro c s t d
  by_cases hnear : ∀ i : Fin 3, -1 ≤ d i ∧ d i ≤ 1
  · let e (i : Fin 3) : Fin 3 := ⟨(d i + 1).toNat, by have h := hnear i; omega⟩
    have hD : d = haahRelativeShift ![e 0,e 1,e 2] := by
      funext i
      have hE (j : Fin 3) : d j = ((e j : ℕ) : ℤ) - 1 := by
        change d j = ((d j + 1).toNat : ℤ) - 1
        have h := hnear j
        omega
      rw [hE i]
      fin_cases i <;> rfl
    rw [hD]
    exact haahCubeRowsCommuteAtNearShift c s t _ _ _
  · unfold haahTwoCubeCommutation
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    apply ite_eq_right
    intro heq
    apply hnear
    intro k
    have hK := congrFun heq k
    have hI := haahCornerInCube i k
    have hJ := haahCornerInCube j k
    change haahCorner i k = d k + haahCorner j k at hK
    omega

def haahCornerTotal (c : Fin 18) (s : Bool) (b : Fin 4) : HaahF :=
  ∑ i : Fin 8, haahBitField ((haahGenerator c s i).testBit b)

def haahGeneratorParity : Prop :=
  (∀ c : Fin 18, c ≠ 0 → ∀ s : Bool, ∀ b : Fin 4, haahCornerTotal c s b = 0) ∧
  (∀ b : Fin 4, haahCornerTotal 0 false b + haahCornerTotal 0 true b = 0)

set_option maxHeartbeats 0 in
theorem haahProveGeneratorParity : haahGeneratorParity := by unfold haahGeneratorParity; decide

def haahSingleSiteSyndrome (c : Fin 18) (i : Fin 8) (s : Bool) (p : Fin 16) : HaahF :=
  haahPairing p (haahGenerator c s i)

def haahNoSingleSiteLogical : Prop := ∀ c : Fin 18, ∀ p : Fin 16, p ≠ 0 →
  ∃ (i : Fin 8) (s : Bool), haahSingleSiteSyndrome c i s p = 1

set_option maxHeartbeats 0 in
theorem haahProveNoSingleSiteLogical : haahNoSingleSiteLogical := by unfold haahNoSingleSiteLogical; decide

def haahOnCubeLine (i j : Fin 8) (d : HaahSite) : Prop :=
  haahCorner j = haahCorner i - d ∨ haahCorner j = haahCorner i ∨ haahCorner j = haahCorner i + d

instance (i j : Fin 8) (d : HaahSite) : Decidable (haahOnCubeLine i j d) := by
  unfold haahOnCubeLine
  infer_instance

lemma haahOnCubeLineIff (i j : Fin 8) (d : HaahSite) (hd : ∃ a, d a = 1 ∨ d a = -1) :
    haahOnCubeLine i j d ↔ ∃ k : ℤ, haahCorner j = haahCorner i + k • d := by
  constructor
  · rintro (h | h | h)
    · exact ⟨-1, by simpa [sub_eq_add_neg] using h⟩
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  · rintro ⟨k, hk⟩
    obtain ⟨a, ha⟩ := hd
    have ht := congrFun hk a
    have hI := haahCornerInCube i a
    have hJ := haahCornerInCube j a
    change haahCorner j a = haahCorner i a + k * d a at ht
    have hK : k = -1 ∨ k = 0 ∨ k = 1 := by
      rcases ha with ha | ha <;> rw [ha] at ht <;> omega
    rcases hK with h | h | h
    · left
      simpa [h, sub_eq_add_neg] using hk
    · right
      left
      simpa [h] using hk
    · right
      right
      simpa [h] using hk

def haahCubeLineSyndrome (c : Fin 18) (s : Bool) (p : Fin 16) (i : Fin 8) (d : HaahSite) : HaahF :=
  ∑ j : Fin 8, if haahOnCubeLine i j d then haahPairing p (haahGenerator c s j) else 0

def haahNoPeriodOneLines : Prop :=
  ∀ (c : Fin 18) (p : Fin 16), p ≠ 0 → ∀ d : HaahSite, (∀ i, -1 ≤ d i ∧ d i ≤ 1) → d ≠ 0 →
    ∃ (i : Fin 8) (s : Bool), haahCubeLineSyndrome c s p i d = 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem haahPeriodOneNearShift :
    ∀ (c : Fin 18) (p : Fin 16), p ≠ 0 → ∀ a b j : Fin 3, (a,b,j) ≠ (1,1,1) →
    ∃ (i : Fin 8) (s : Bool), haahCubeLineSyndrome c s p i (haahRelativeShift ![a,b,j]) = 1 := by
  decide

theorem haahProveNoPeriodOneLines : haahNoPeriodOneLines := by
  intro c p hp d hnear hn
  let e (i : Fin 3) : Fin 3 := ⟨(d i + 1).toNat, by have h := hnear i; omega⟩
  have hD : d = haahRelativeShift ![e 0,e 1,e 2] := by
    funext i
    have hE (j : Fin 3) : d j = ((e j : ℕ) : ℤ) - 1 := by
      change d j = ((d j + 1).toNat : ℤ) - 1
      have h := hnear j
      omega
    rw [hE i]
    fin_cases i <;> rfl
  rw [hD]
  refine haahPeriodOneNearShift c p hp _ _ _ ?_
  intro hz
  apply hn
  rw [hD]
  have h0 := congrArg Prod.fst hz
  have h1 := congrArg (fun v : Fin 3 × Fin 3 × Fin 3 => v.2.1) hz
  have h2 := congrArg (fun v : Fin 3 × Fin 3 × Fin 3 => v.2.2) hz
  simp only at h0 h1 h2
  rw [h0,h1,h2]
  funext i
  fin_cases i <;> rfl

/- Pauli vectors, local translates, and the finite-periodic realization. -/

abbrev HaahBitArray (m : ℕ) := Fin 2 → Fin m → HaahF
abbrev HaahConfiguration (D m : ℕ) (R : Type) := (Fin D → R) → HaahBitArray m

def haahVectorPairing {m : ℕ} (p q : HaahBitArray m) : HaahF :=
  ∑ i : Fin m, (p 0 i * q 1 i + p 1 i * q 0 i)

abbrev HaahSeed (D m r : ℕ) := (Fin D → Fin r) → HaahBitArray m

def haahTranslatedSeed {D m r : ℕ} {R : Type} [Add R] [NatCast R] [DecidableEq (Fin D → R)]
    (g : HaahSeed D m r) (u v : Fin D → R) (b : Fin 2) (q : Fin m) : HaahF :=
  ∑ i : Fin D → Fin r, if v = u + (fun a => ((i a : ℕ) : R)) then g i b q else 0

def haahSyndromeAt {D m r : ℕ} {R : Type} [Add R] [NatCast R] [DecidableEq (Fin D → R)]
    (g : HaahSeed D m r) (u : Fin D → R) (O : HaahConfiguration D m R) : HaahF :=
  ∑ i : Fin D → Fin r, haahVectorPairing (g i) (O (u + (fun a => ((i a : ℕ) : R))))

def haahIsLogical {D m r t : ℕ} {R : Type} [Add R] [NatCast R] [DecidableEq (Fin D → R)]
    (G : Fin t → HaahSeed D m r) (O : HaahConfiguration D m R) : Prop :=
  ∀ (g : Fin t) (u : Fin D → R), haahSyndromeAt (G g) u O = 0

def haahStabilizer {D m r t : ℕ} {R : Type} [Add R] [NatCast R] [DecidableEq (Fin D → R)]
    (G : Fin t → HaahSeed D m r) : Submodule HaahF (HaahConfiguration D m R) :=
  Submodule.span HaahF {O | ∃ (g : Fin t) (u : Fin D → R), O = haahTranslatedSeed (G g) u}

def haahFiniteSupport {D m : ℕ} (O : HaahConfiguration D m ℤ) : Prop :=
  {v | O v ≠ 0}.Finite

def haahCubicSeed (c : Fin 18) (g : Fin 2) (i : Fin 3 → Fin 2) (b : Fin 2) (q : Fin 2) : HaahF :=
  ∑ j : Fin 8, if haahCorner j = (fun a => ((i a : ℕ) : ℤ))
    then haahBitField ((haahGenerator c (g = 1) j).testBit (2 * (q : ℕ) + (b : ℕ))) else 0

def haahWeight {D m L : ℕ} [NeZero L] (O : HaahConfiguration D m (ZMod L)) : ℕ :=
  Finset.univ.filter (fun u => O u ≠ 0) |>.card

def haahMacroscopicDistancePrinted : Prop :=
  ∀ (L : ℕ) [NeZero L] (c : Fin 18), (c : ℕ) ≤ 4 →
    ∀ O : HaahConfiguration 3 2 (ZMod L), haahIsLogical (haahCubicSeed c) O →
      O ∉ haahStabilizer (haahCubicSeed c) → L ≤ haahWeight O

def haahInteractionRangePrinted : Prop :=
  ∀ (D m t r : ℕ), 1 < r → ∀ G : Fin t → HaahSeed D m r,
    (∀ (g : Fin t) (u : Fin D → ℤ), haahIsLogical G (haahTranslatedSeed (G g) u)) →
    (∃ (L : ℕ) (_ : NeZero L) (O : HaahConfiguration D m (ZMod L)),
      haahIsLogical G O ∧ O ∉ haahStabilizer G ∧ haahWeight O * (r - 1) < L) →
    ∃ O : HaahConfiguration D m ℤ, haahFiniteSupport O ∧ haahIsLogical G O ∧ O ∉ haahStabilizer G

noncomputable def haahGenLogicalDimension (c : Fin 18) (L : ℕ) [NeZero L] : ℕ :=
  2 * L ^ 3 - Module.finrank HaahF (haahStabilizer (R := ZMod L) (haahCubicSeed c))

def haahDiv (d L : ℕ) : ℤ := if d ∣ L then 1 else 0

def haahEmpiricalCount (c : Fin 5) (L : ℕ) : ℤ :=
  let q (d : ℕ) := haahDiv d L
  let r := padicValNat 2 L
  ![(L : ℤ) + 3*2^r*(q 2 + 2*q 7 + 8*q 9 + 48*q 63 + 64*q 65 + 18*q 171),
    2*(1 - 2*q 2 + 2^(r+1)*(q 2 + 12*q 15 + 60*q 63)),
    2^(r+1)*(1 + 6*q 7 + 6*q 21 + 30*q 31 + 60*q 63 + 126*q 127),
    2^(r+1)*(1 + 8*q 15 + 6*q 21 + 40*q 31 + 42*q 63 + 16*q 85 + 112*q 127),
    2^(r+1)*(1 + 2*q 3 + 8*q 15 + 40*q 31 + 48*q 63 + 112*q 127)] c

def haahEmpiricalCountPrinted : Prop :=
  ∀ (L : ℕ) [NeZero L], 2 ≤ L → L ≤ 200 → ∀ c : Fin 5,
    (haahGenLogicalDimension ⟨c, by have h := c.isLt; omega⟩ L : ℤ) = haahEmpiricalCount c L

def haahLogicalCountBoundsPrinted : Prop :=
  ∀ (L : ℕ) [NeZero L],
    (L + 6 * (haahDiv 2 L).toNat ≤ haahGenLogicalDimension 0 L ∧
     haahGenLogicalDimension 0 L ≤ (if 7 ∣ L then 12 * L - 12 else 4 * L)) ∧
    (∀ c : Fin 18, 1 ≤ (c : ℕ) → (c : ℕ) ≤ 4 →
      2 ≤ haahGenLogicalDimension c L ∧ haahGenLogicalDimension c L ≤ 4 * L)

def haahAnchor (u : HaahSite) (w : ℕ) : Set HaahSite :=
  {v | ∀ i, u i ≤ v i ∧ v i < u i + (w : ℤ)}

def haahConfigurationSupport {m : ℕ} (O : HaahConfiguration 3 m ℤ) : Set HaahSite := {v | O v ≠ 0}

def haahIsSegmentFor {m r t : ℕ} (G : Fin t → HaahSeed 3 m r)
    (O : HaahConfiguration 3 m ℤ) (u v : HaahSite) (w : ℕ) : Prop :=
  haahFiniteSupport O ∧ ∀ (g : Fin t) (p : HaahSite),
    (∀ x ∈ haahAnchor u w ∪ haahAnchor v w, haahTranslatedSeed (G g) p x = 0) →
    haahSyndromeAt (G g) p O = 0

def haahSiteAdjacentFor {m r t : ℕ} (G : Fin t → HaahSeed 3 m r) (u v : HaahSite) : Prop :=
  ∃ (g : Fin t) (p : HaahSite), haahTranslatedSeed (G g) p u ≠ 0 ∧ haahTranslatedSeed (G g) p v ≠ 0

def haahSiteAdjacent (c : Fin 18) := haahSiteAdjacentFor (haahCubicSeed c)

def haahConnectedSegmentFor {m r t : ℕ} (G : Fin t → HaahSeed 3 m r)
    (O : HaahConfiguration 3 m ℤ) (u v : HaahSite) (w : ℕ) : Prop :=
  ∃ a ∈ haahAnchor u w, ∃ b ∈ haahAnchor v w,
    Relation.ReflTransGen
      (fun x y => x ∈ haahConfigurationSupport O ∪ {a,b} ∧ y ∈ haahConfigurationSupport O ∪ {a,b} ∧
        haahSiteAdjacentFor G x y) a b

def haahNontrivialSegmentFor {m r t : ℕ} (G : Fin t → HaahSeed 3 m r)
    (O : HaahConfiguration 3 m ℤ) (u v : HaahSite) (w : ℕ) : Prop :=
  haahIsSegmentFor G O u v w ∧ ∀ O', haahIsSegmentFor G O' u v w →
    O' - O ∈ haahStabilizer G → haahConnectedSegmentFor G O' u v w

def haahNontrivialSegment (c : Fin 18) := haahNontrivialSegmentFor (haahCubicSeed c)

def haahSegmentLength (u v : HaahSite) : ℕ := ∑ i, (u i - v i).natAbs

def haahNoArbitraryStringPrinted : Prop :=
  ∀ c : Fin 18, 1 ≤ (c : ℕ) → (c : ℕ) ≤ 4 → ∀ w : ℕ, 0 < w → ∃ M : ℕ,
    ∀ (O : HaahConfiguration 3 2 ℤ) (u v : HaahSite),
      haahNontrivialSegment c O u v w → haahSegmentLength u v ≤ M

def haahCodeOnePhiPrinted : Prop :=
  ∀ (w : ℕ), 0 < w → ∀ (O : HaahConfiguration 3 2 ℤ) (u v : HaahSite),
    haahNontrivialSegment 1 O u v w → haahSegmentLength u v ≤ 15*w - 6

def haahCodeTwoPhiPrinted : Prop :=
  ∀ (w : ℕ), 0 < w → ∀ (O : HaahConfiguration 3 2 ℤ) (u v : HaahSite),
    haahNontrivialSegment 2 O u v w → haahSegmentLength u v ≤ 5*w + 2^(3*w+1)

def haahCodeThreeAxialBoundPrinted : Prop :=
  ∀ (w : ℕ), 0 < w → ∀ (O : HaahConfiguration 3 2 ℤ) (u v : HaahSite),
    u 0 = v 0 → u 1 = v 1 → haahNontrivialSegment 3 O u v w → haahSegmentLength u v ≤ w + (2*w - 1)

def haahPhiLowerBoundPrinted : Prop := ∀ (m r t : ℕ) (G : Fin t → HaahSeed 3 m r) (w : ℕ), 0 < w →
  ∃ (O : HaahConfiguration 3 m ℤ) (u v : HaahSite),
    haahNontrivialSegmentFor G O u v w ∧ 3*(w-1) ≤ haahSegmentLength u v

theorem haahProvePhiLowerBound : haahPhiLowerBoundPrinted := by
  intro m r t G w hw
  let u : HaahSite := 0
  let v : HaahSite := fun _ => (w : ℤ) - 1
  refine ⟨0, u, v, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · unfold haahFiniteSupport
    simp
  · intro g p _
    simp [haahSyndromeAt, haahVectorPairing]
  · intro O _ _
    have hU : v ∈ haahAnchor u w := by
      intro i
      change 0 ≤ (w : ℤ) - 1 ∧ (w : ℤ) - 1 < 0 + (w : ℤ)
      omega
    have hV : v ∈ haahAnchor v w := by
      intro i
      exact ⟨le_rfl, lt_add_of_pos_right _ (by exact_mod_cast hw)⟩
    exact ⟨v, hU, v, hV, Relation.ReflTransGen.refl⟩
  · have hA : (1 - (w : ℤ)).natAbs = w - 1 := by omega
    simp [haahSegmentLength, u, v, hA, Finset.sum_const, Fintype.card_fin, Nat.mul_comm]

def haahCodeZeroDiagonalConnectivityPrinted : Prop :=
  ∀ c : Fin 18, (c : ℕ) ≤ 4 →
    (haahSiteAdjacent c 0 (fun _ => 1) ↔ c = 2)

theorem haahPairOnlyOpposite (i j : Fin 8) (h : haahCorner j = haahCorner i + (fun _ => 1)) :
    i = 5 ∧ j = 1 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  fin_cases i <;> fin_cases j <;> simp [haahCorner] at h0 h1 h2 ⊢

lemma haahCubicSeedReadback (c : Fin 18) (g : Fin 2) (j : Fin 8) (i : Fin 3 → Fin 2)
    (h : haahCorner j = (fun a => ((i a : ℕ) : ℤ))) (b : Fin 2) (q : Fin 2) :
    haahCubicSeed c g i b q = haahBitField ((haahGenerator c (g = 1) j).testBit (2*(q : ℕ)+(b : ℕ))) := by
  unfold haahCubicSeed
  rw [Finset.sum_eq_single j]
  · rw [if_pos h]
  · intro j' _ hne
    rw [if_neg]
    intro h'
    exact hne (haahCornerInjective (h'.trans h.symm))
  · simp

/- Table I and §§II–III. Cube symmetries act on all three coordinate axes;
the on-site change of basis acts uniformly at each vertex. -/

abbrev HaahCubePattern (m : ℕ) := Fin 2 → Fin 8 → HaahBitArray m

def haahPureX {m : ℕ} (p : HaahBitArray m) : Prop := ∀ i, p 1 i = 0
def haahPureZ {m : ℕ} (p : HaahBitArray m) : Prop := ∀ i, p 0 i = 0

def haahRawSeed {m : ℕ} (P : HaahCubePattern m) (a : Fin 2) (i : Fin 3 → Fin 2) : HaahBitArray m :=
  ∑ j : Fin 8, if haahCorner j = (fun k => ((i k : ℕ) : ℤ)) then P a j else 0

def haahRawIsCSS {m : ℕ} (P : HaahCubePattern m) : Prop :=
  let S := haahStabilizer (R := ℤ) (haahRawSeed P)
  S = Submodule.span HaahF {O | O ∈ S ∧ ((∀ v, haahPureX (O v)) ∨ (∀ v, haahPureZ (O v)))}

def haahRawCubeCommutation {m : ℕ} (P : HaahCubePattern m) (a b : Fin 2) (s : HaahSite) : HaahF :=
  ∑ i : Fin 8, ∑ j : Fin 8,
    if haahCorner i = s + haahCorner j then haahVectorPairing (P a i) (P b j) else 0

def haahRawCodeRequirements {m : ℕ} (P : HaahCubePattern m) (css : Bool) : Prop :=
  (if css then (∀ i, haahPureZ (P 0 i) ∧ haahPureX (P 1 i)) ∧ (∀ a, ∑ i, P a i = 0)
   else (∀ i, P 1 i = P 0 (haahOpposite i)) ∧ ¬haahRawIsCSS P) ∧
  (∀ (a b : Fin 2) (s : HaahSite), haahRawCubeCommutation P a b s = 0) ∧
  (∀ p : HaahBitArray m, p ≠ 0 → ∃ (a : Fin 2) (i : Fin 8), haahVectorPairing p (P a i) = 1) ∧
  ∀ p : HaahBitArray m, p ≠ 0 → ∀ d : HaahSite, (∀ i, -1 ≤ d i ∧ d i ≤ 1) → d ≠ 0 →
    ∃ (a : Fin 2) (i : Fin 8),
      (∑ j, if haahOnCubeLine i j d then haahVectorPairing p (P a j) else 0) = 1

def haahCubeIsometry (e : Equiv.Perm (Fin 8)) : Prop :=
  ∃ (axis : Equiv.Perm (Fin 3)) (flip : Fin 3 → Bool), ∀ (v : Fin 8) (j : Fin 3),
    haahCorner (e v) j = if flip j then 1 - haahCorner v (axis j) else haahCorner v (axis j)

def haahCubeEquivalent {m : ℕ} (P Q : HaahCubePattern m) : Prop :=
  ∃ (e : Equiv.Perm (Fin 8)) (g : Equiv.Perm (Fin 2)) (s : HaahBitArray m ≃ₗ[HaahF] HaahBitArray m),
    haahCubeIsometry e ∧ (∀ p q, haahVectorPairing (s p) (s q) = haahVectorPairing p q) ∧
    ∀ a v, s (P a v) = Q (g a) (e v)

def haahBits (p : ℕ) : HaahBitArray 2 := fun b q => haahBitField (p.testBit (2*(q : ℕ)+(b : ℕ)))

def haahTablePattern (c : Fin 18) : HaahCubePattern 2 :=
  fun a i => haahBits (haahGenerator c (a = 1) i)

def haahCubicClassificationPrinted : Prop :=
  (∀ (P : HaahCubePattern 1) (css : Bool), ¬haahRawCodeRequirements P css) ∧
  (∀ c : Fin 18, haahRawCodeRequirements (haahTablePattern c) (c ≠ 0)) ∧
  (∀ (P : HaahCubePattern 2) (css : Bool), haahRawCodeRequirements P css →
    ∃! c : Fin 18, (decide (c ≠ 0) = css) ∧ haahCubeEquivalent P (haahTablePattern c))

def haahXSwap (p : HaahBitArray 2) : HaahBitArray 2 := fun i j => p (1-i) (1-j)

def haahCodePairsHaveInversion : Prop :=
  ∀ c : Fin 18, c ≠ 0 → ∀ i : Fin 8, haahTablePattern c 1 i = haahXSwap (haahTablePattern c 0 (haahOpposite i))

set_option maxHeartbeats 0 in
theorem haahProveCodePairsInversion : haahCodePairsHaveInversion := by unfold haahCodePairsHaveInversion; decide

def haahCodeOneSingleSiteSyndromePrinted : Prop :=
  ∀ q : Fin 2, (Finset.univ.filter (fun i : Fin 8 => haahBits (haahGenerator 1 false i) 1 q ≠ 0)).card = 4

theorem haahProveCodeOneSingleSiteSyndrome : haahCodeOneSingleSiteSyndromePrinted := by
  unfold haahCodeOneSingleSiteSyndromePrinted
  decide

def haahLocalPauli (p : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, !![0, 1; 1, 0], !![1, 0; 0, -1], !![0, -Complex.I; Complex.I, 0]] p

def haahTensorPauli (n : ℕ) (p : Fin n → Fin 4) (phase : Fin 4) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  fun x y => Complex.I^(phase : ℕ) * ∏ j, haahLocalPauli (p j) (x j) (y j)

def haahPrintedAllPauliSquaresIdentity : Prop :=
  ∀ (n : ℕ) (p : Fin n → Fin 4) (phase : Fin 4),
    haahTensorPauli n p phase * haahTensorPauli n p phase = 1

theorem haahRefuteAllPauliSquaresIdentity : ¬haahPrintedAllPauliSquaresIdentity := by
  intro h
  have hm : haahTensorPauli 1 (fun _ => 0) 1 = Complex.I • 1 := by
    ext x y
    have hxy : x 0 = y 0 ↔ x = y := by
      constructor
      · intro hx
        funext z
        have hz : z = 0 := Subsingleton.elim _ _
        simpa [hz] using hx
      · exact fun he => congrFun he 0
    simp [haahTensorPauli, haahLocalPauli, Matrix.one_apply, hxy, Matrix.smul_apply, mul_ite]
  have hSquare := h 1 (fun _ => 0) 1
  rw [hm, smul_mul_smul_comm, Complex.I_mul_I, show (1 : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ) * 1 = 1 by simp]
    at hSquare
  have hEntry := congrArg (fun A : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ => A 0 0) hSquare
  norm_num [Matrix.smul_apply, Matrix.one_apply] at hEntry

/-- Sequences are read at positive indices; the value at 0 is unused. -/
def haahQuasiPeriod {A : Type} (f : ℕ → A) (t n₀ : ℕ) : Prop :=
  0<t ∧ ∀ j, n₀<j → f (j+t)=f j

def haahPeriodAt {A : Type} (f : ℕ → A) (t n₀ : ℕ) : Prop :=
  haahQuasiPeriod f t n₀ ∧ ∀ s, (∃ n₁, haahQuasiPeriod f s n₁) → t≤s

theorem haahQuasiMultiples {A : Type} {f : ℕ → A} {t n₀ : ℕ}
    (h : haahQuasiPeriod f t n₀) {j : ℕ} (hj : n₀<j) (k : ℕ) :
    f (j+k*t)=f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,h.2 (j+k*t) (by omega),ih]

theorem haahPeriodDivides {A : Type} {f : ℕ → A} {t n₀ s n₁ : ℕ}
    (h : haahPeriodAt f t n₀) (hs : haahQuasiPeriod f s n₁) : t∣s := by
  apply Nat.dvd_of_mod_eq_zero
  by_contra hn
  have hp : haahQuasiPeriod f (s%t) (max n₀ n₁) := by
    refine ⟨Nat.pos_of_ne_zero hn,?_⟩
    intro j hj
    have hj₀ := (le_max_left n₀ n₁).trans_lt hj
    have hj₁ := (le_max_right n₀ n₁).trans_lt hj
    have he : j+s%t+(s/t)*t=j+s := by
      rw [Nat.add_assoc,Nat.mul_comm (s/t),Nat.mod_add_div]
    exact (haahQuasiMultiples h.1 (j:=j+s%t) (by omega) (s/t)).symm.trans
      (by rw [he,hs.2 j hj₁])
  have hc := h.2 _ ⟨_,hp⟩
  exact (not_lt_of_ge hc) (Nat.mod_lt _ h.1.1)

theorem haahTailAgreement {A : Type} {f g : ℕ → A}
    {t₁ t₂ n₁ n₂ : ℕ} (h₁ : haahQuasiPeriod f t₁ n₁) (h₂ : haahQuasiPeriod g t₂ n₂)
    (hEq : ∀ j, 0<j → j≤max n₁ n₂+Nat.lcm t₁ t₂ → f j=g j) :
    ∀ j, max n₁ n₂<j → f j=g j := by
  let u := max n₁ n₂+1
  let l := Nat.lcm t₁ t₂
  have hl : 0<l := Nat.lcm_pos h₁.1 h₂.1
  obtain ⟨k₁,hk₁⟩ := Nat.dvd_lcm_left t₁ t₂
  obtain ⟨k₂,hk₂⟩ := Nat.dvd_lcm_right t₁ t₂
  have hf : haahQuasiPeriod f l n₁ := ⟨hl,fun j hj => by
    rw [show l=t₁*k₁ from hk₁,Nat.mul_comm]
    exact haahQuasiMultiples h₁ hj k₁⟩
  have hg : haahQuasiPeriod g l n₂ := ⟨hl,fun j hj => by
    rw [show l=t₂*k₂ from hk₂,Nat.mul_comm]
    exact haahQuasiMultiples h₂ hj k₂⟩
  intro j hj
  let r := (j-u)%l
  let k := (j-u)/l
  have hr : r<l := Nat.mod_lt _ hl
  have huh : u≤j := by dsimp [u]; omega
  have he : u+r+k*l=j := by
    have hsplit : r+l*k=j-u := Nat.mod_add_div _ _
    rw [Nat.add_assoc,Nat.mul_comm k l,hsplit,Nat.add_sub_of_le huh]
  have hu₁ : n₁<u+r := (le_max_left n₁ n₂).trans_lt (by dsimp only [u]; omega)
  have hu₂ : n₂<u+r := (le_max_right n₁ n₂).trans_lt (by dsimp only [u]; omega)
  have hbase : f (u+r)=g (u+r) := hEq _ (by omega) (by dsimp only [u,l] at *; omega)
  exact (by rw [← he,haahQuasiMultiples hf hu₁,haahQuasiMultiples hg hu₂,hbase])

theorem haahPeriodDistinguish {A : Type} {f g : ℕ → A} {t₁ t₂ n₁ n₂ : ℕ}
    (h₁ : haahPeriodAt f t₁ n₁) (h₂ : haahPeriodAt g t₂ n₂) (hne : t₁≠t₂) :
    ∃ j, 0<j ∧ j≤max n₁ n₂+Nat.lcm t₁ t₂ ∧ f j≠g j := by
  classical
  by_contra h
  have hEq (j : ℕ) (hpos : 0<j) (hj : j≤max n₁ n₂+Nat.lcm t₁ t₂) : f j=g j :=
    by_contradiction fun hne => h ⟨j,hpos,hj,hne⟩
  have htail := haahTailAgreement h₁.1 h₂.1 hEq
  have hf : haahQuasiPeriod f t₂ (max n₁ n₂) := ⟨h₂.1.1,fun j hj => by
    rw [htail (j+t₂) (by omega),h₂.1.2 j ((le_max_right _ _).trans_lt hj),htail j hj]⟩
  have hg : haahQuasiPeriod g t₁ (max n₁ n₂) := ⟨h₁.1.1,fun j hj => by
    rw [← htail (j+t₁) (by omega),h₁.1.2 j ((le_max_left _ _).trans_lt hj),← htail j hj]⟩
  exact hne (le_antisymm (h₁.2 _ ⟨_,hf⟩) (h₂.2 _ ⟨_,hg⟩))

def haahRemarkOne : Prop :=
  (∀ (A : Type) (f : ℕ → A) t n₀ s n₁, haahPeriodAt f t n₀ →
    haahQuasiPeriod f s n₁ → t∣s) ∧
  (∀ (A : Type) (f g : ℕ → A) t₁ t₂ n₁ n₂, haahPeriodAt f t₁ n₁ →
    haahPeriodAt g t₂ n₂ → t₁≠t₂ →
    ∃ j, 0<j ∧ j≤max n₁ n₂+Nat.lcm t₁ t₂ ∧ f j≠g j)

theorem haahProveRemarkOne : haahRemarkOne :=
  ⟨fun _ _ _ _ _ _ => haahPeriodDivides,
    fun _ _ _ _ _ _ _ => haahPeriodDistinguish⟩

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

theorem haahBinaryDouble (u : V) : u+u=0 := by
  rw [← two_smul (ZMod 2)]
  have e : (2 : ZMod 2)=0 := by decide
  rw [e,zero_smul]

def haahRowRecurrence (M : Module.End (ZMod 2) V) (b : V → V → V)
    (lower current : ℕ → V) : Prop :=
  ∀ j, 0<j → current (j+1)=M (current j)+b (lower (j+1)) (lower j)

theorem haahShiftDifference (M : Module.End (ZMod 2) V) (b : V → V → V)
    (lower current : ℕ → V) (hrec : haahRowRecurrence M b lower current)
    {s n₀ : ℕ} (hs : haahQuasiPeriod lower s n₀) (j q : ℕ) (hj : n₀<j) :
    current (j+q+s)+current (j+q) = (M^q) (current (j+s)+current j) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show j+(q+1)+s=j+q+s+1 by omega, hrec (j+q+s) (by omega),show j+(q+1)=j+q+1 by omega,
      hrec (j+q) (by omega),show j+q+s+1=j+q+1+s by omega,
      hs.2 (j+q+1) (by omega),hs.2 (j+q) (by omega)]
    calc
      _ = M (current (j+q+s)+current (j+q)) +
          (b (lower (j+q+1)) (lower (j+q))+b (lower (j+q+1)) (lower (j+q))) := by
        rw [map_add]
        abel
      _ = _ := by
        rw [haahBinaryDouble,add_zero,ih,pow_succ',mul_apply_eq_comp]

theorem haahPositiveIdempotentPower (M : Module.End (ZMod 2) V)
    (hM : M^2=M) (t : ℕ) (ht : 0<t) : M^t=M := by
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero => simp
    | succ t =>
      rw [pow_succ,ih (Nat.zero_lt_succ _),← pow_two,hM]

theorem haahRowPeriodIdempotent (M : Module.End (ZMod 2) V) (b : V → V → V)
    (lower current : ℕ → V) (hrec : haahRowRecurrence M b lower current)
    (hM : M^2=M) {t n₀ : ℕ} (ht : haahQuasiPeriod lower t n₀) :
    haahQuasiPeriod current (2*t) (n₀+t) := by
  refine ⟨by have hp:=ht.1; omega,fun j hj => ?_⟩
  let d := fun j => current (j+t)+current j
  have hj₀ : n₀<j-t := by omega
  have ej : j-t+t=j := Nat.sub_add_cancel (by omega)
  have h₁ : d j=M (d (j-t)) := by
    have h := haahShiftDifference M b lower current hrec ht (j-t) t hj₀
    rw [haahPositiveIdempotentPower M hM t ht.1,ej] at h
    simpa only [d, ej] using h
  have h₂ : d (j+t)=M (d j) := by
    have h := haahShiftDifference M b lower current hrec ht j t (by omega)
    rwa [haahPositiveIdempotentPower M hM t ht.1] at h
  have hperiod : d (j+t)=d j := by
    calc
      d (j+t) = M (d j) := h₂
      _ = M (M (d (j-t))) := congrArg (fun u => M u) h₁
      _ = d j := by
        have hh := congrArg (fun L : Module.End (ZMod 2) V => L (d (j-t))) hM
        rw [pow_two,mul_apply_eq_comp] at hh
        exact hh.trans h₁.symm
  have e := add_right_cancel (show
      current (j+t+t)+current (j+t)=current j+current (j+t) by
        exact hperiod.trans (add_comm _ _))
  simpa [Nat.add_assoc, two_mul] using e

theorem haahRowPeriodInvolutive (N : Module.End (ZMod 2) V) (b : V → V → V)
    (lower current : ℕ → V) (hrec : haahRowRecurrence N b lower current)
    (hN : N^2=1) {t n₀ : ℕ} (ht : haahQuasiPeriod lower t n₀) :
    haahQuasiPeriod current (4*t) n₀ := by
  have hp := ht.1
  let s := 2*t
  have hs : haahQuasiPeriod lower s n₀ := ⟨by dsimp [s]; omega,
    fun j hj => haahQuasiMultiples ht hj 2⟩
  have hNs : N^s = 1 := by
    rw [show s=2*t from rfl,pow_mul,hN,one_pow]
  refine ⟨by omega,fun j hj => ?_⟩
  have h := haahShiftDifference N b lower current hrec hs j s hj
  rw [hNs,one_apply_eq_self,add_comm (current (j+s))] at h
  have e := add_right_cancel h
  have hindex : j+(4*t)=j+s+s := by dsimp only [s]; omega
  exact hindex.symm ▸ e

def haahLemmaThree : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V]
    (M : Module.End (ZMod 2) V) (b : V → V → V) (a : ℕ → ℕ → V) (i t n₀ : ℕ),
    (0 < i) → (M^2=M) → haahRowRecurrence M b (a (i-1)) (a i) →
    haahQuasiPeriod (a (i-1)) t n₀ → haahQuasiPeriod (a i) (2*t) (n₀+t)

def haahLemmaFour : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V]
    (N : Module.End (ZMod 2) V) (b : V → V → V) (a : ℕ → ℕ → V) (i t n₀ : ℕ),
    (0 < i) → (N^2=1) → haahRowRecurrence N b (a (i-1)) (a i) →
    haahQuasiPeriod (a (i-1)) t n₀ → haahQuasiPeriod (a i) (4*t) n₀

theorem haahProveLemmaThree : haahLemmaThree := by
  intro V _ _ M b a i t n₀ _ hM hrec hq
  exact haahRowPeriodIdempotent M b _ _ hrec hM hq

theorem haahProveLemmaFour : haahLemmaFour := by
  intro V _ _ N b a i t n₀ _ hN hrec hq
  exact haahRowPeriodInvolutive N b _ _ hrec hN hq

open scoped BigOperators

abbrev HaahBit := ZMod 2
abbrev HaahPauli (m : ℕ) := (Fin m → HaahBit) × (Fin m → HaahBit)

def haahPauliPair {m : ℕ} : LinearMap.BilinForm HaahBit (HaahPauli m) :=
  LinearMap.mk₂ HaahBit (fun u v => dotProduct u.1 v.2+dotProduct u.2 v.1)
    (by intro u v w; simp only [Prod.fst_add,Prod.snd_add,add_dotProduct]; abel)
    (by intro c u v; simp only [Prod.smul_fst,Prod.smul_snd,smul_dotProduct,smul_add])
    (by intro u v w; simp only [Prod.fst_add,Prod.snd_add,dotProduct_add]; abel)
    (by intro c u v; simp only [Prod.smul_fst,Prod.smul_snd,dotProduct_smul,smul_add])

theorem haahPauliPairFormula {m : ℕ} (u v : HaahPauli m) :
    haahPauliPair u v=∑ j, (u.1 j*v.2 j+u.2 j*v.1 j) := by
  simp [haahPauliPair,dotProduct,Finset.sum_add_distrib]

theorem haahPauliPairSymm {m : ℕ} (u v : HaahPauli m) :
    haahPauliPair u v=haahPauliPair v u := by
  change dotProduct u.1 v.2+dotProduct u.2 v.1=dotProduct v.1 u.2+dotProduct v.2 u.1
  rw [dotProduct_comm u.1,dotProduct_comm u.2,add_comm]

theorem haahPauliPairAlt {m : ℕ} (u : HaahPauli m) : haahPauliPair u u=0 := by
  change dotProduct u.1 u.2+dotProduct u.2 u.1=0
  rw [dotProduct_comm u.2]
  exact haahBinaryDouble _

def haahPauliPivot {m : ℕ} (z : Bool) (i : Fin m) : HaahPauli m :=
  if z then (0, Pi.single i 1) else (Pi.single i 1,0)

theorem haahPauliPivotPair {m : ℕ} (z : Bool) (i : Fin m) (u : HaahPauli m) :
    haahPauliPair (haahPauliPivot z i) u=(if z then u.1 i else u.2 i) := by
  cases z <;> simp [haahPauliPivot,haahPauliPair,single_dotProduct]

theorem haahPauliPairLeftZero {m : ℕ} (u : HaahPauli m)
    (h : ∀ v, haahPauliPair u v=0) : u=0 := by
  apply Prod.ext
  · funext i
    have hi := (haahPauliPairSymm _ _).trans (h (haahPauliPivot true i))
    simpa [haahPauliPivotPair] using hi
  · funext i
    have hi := (haahPauliPairSymm _ _).trans (h (haahPauliPivot false i))
    simpa [haahPauliPivotPair] using hi

theorem haahPauliNondegenerate (m : ℕ) :
    (haahPauliPair (m:=m)).Nondegenerate := by
  exact ⟨haahPauliPairLeftZero,fun u h =>
    haahPauliPairLeftZero u (fun v => (haahPauliPairSymm u v).trans (h v))⟩

theorem haahHasPauliPivot {m : ℕ} (u : HaahPauli m) (hu : u≠0) :
    ∃ (z : Bool) (i : Fin m), haahPauliPair (haahPauliPivot z i) u=1 := by
  by_contra h
  apply hu
  have hbit : ∀ a : HaahBit, a=0 ∨ a=1 := by decide
  apply haahPauliPairLeftZero
  have hp (z : Bool) (i : Fin m) : haahPauliPair (haahPauliPivot z i) u=0 :=
    (hbit _).resolve_right (fun hz => h ⟨z,i,hz⟩)
  have hx : u.1=0 := by
    funext i
    simpa [haahPauliPivotPair] using hp true i
  have hz : u.2=0 := by
    funext i
    simpa [haahPauliPivotPair] using hp false i
  intro v
  change dotProduct u.1 v.2+dotProduct u.2 v.1=0
  simp [hx,hz]

noncomputable def haahPauliTransvection {m : ℕ} (w : HaahPauli m) :
    HaahPauli m →ₗ[HaahBit] HaahPauli m :=
  LinearMap.id + (haahPauliPair w).smulRight w

theorem haahPauliTransvectionApply {m : ℕ} (w x : HaahPauli m) :
    haahPauliTransvection w x=x+(haahPauliPair w x) • w := rfl

theorem haahPauliTransvectionPair {m : ℕ} (w x y : HaahPauli m) :
    haahPauliPair (haahPauliTransvection w x) (haahPauliTransvection w y)=haahPauliPair x y := by
  simp only [haahPauliTransvectionApply,map_add,LinearMap.add_apply,map_smul,
    LinearMap.smul_apply,smul_eq_mul,haahPauliPairAlt,mul_zero,add_zero]
  rw [haahPauliPairSymm x w,mul_comm (haahPauliPair w y)]
  exact (add_assoc _ _ _).trans (by rw [haahBinaryDouble,add_zero])

theorem haahPauliTransvectionHit {m : ℕ} {u v : HaahPauli m}
    (h : haahPauliPair v u=1) : haahPauliTransvection (u+v) u=v := by
  rw [haahPauliTransvectionApply,map_add,LinearMap.add_apply,haahPauliPairAlt,h,zero_add,
    one_smul,← add_assoc,haahBinaryDouble,zero_add]

def haahRemoveQubit {m : ℕ} (i : Fin (m+1)) :
    HaahPauli (m+1) →ₗ[HaahBit] HaahPauli m where
  toFun u := (fun j => u.1 (i.succAbove j),fun j => u.2 (i.succAbove j))
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem haahRemoveQubitPair {m : ℕ} (i : Fin (m+1)) (z : Bool)
    (u v : HaahPauli (m+1))
    (hu : haahPauliPair (haahPauliPivot z i) u=0)
    (hv : haahPauliPair (haahPauliPivot z i) v=0) :
    haahPauliPair (haahRemoveQubit i u) (haahRemoveQubit i v)=haahPauliPair u v := by
  rw [haahPauliPairFormula,haahPauliPairFormula,Fin.sum_univ_succAbove _ i]
  have hc : u.1 i*v.2 i+u.2 i*v.1 i=0 := by
    rw [haahPauliPivotPair] at hu hv
    cases z <;> simp_all
  rw [hc,zero_add]
  rfl

theorem haahPauliOrthogonalWitness {m : ℕ} (S : Submodule HaahBit (HaahPauli m))
    (hS : S≠⊤) : ∃ u : HaahPauli m, u≠0 ∧ ∀ v∈S, haahPauliPair v u=0 := by
  let B := haahPauliPair (m:=m)
  have hr : B.IsRefl := fun x y h => (haahPauliPairSymm y x).trans h
  have hn : B.Nondegenerate := haahPauliNondegenerate m
  have hx : B.orthogonal S ≠ ⊥ := by
    intro e
    have hh := LinearMap.BilinForm.orthogonal_orthogonal hn hr S
    rw [e,LinearMap.BilinForm.orthogonal_bot] at hh
    exact hS hh.symm
  obtain ⟨u,hu,hu₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
  exact ⟨u,hu₀,LinearMap.BilinForm.mem_orthogonal_iff.mp hu⟩

set_option maxHeartbeats 600000 in
theorem haahCompressNonSurjective {n m : ℕ}
    (P : (Fin n → HaahBit) →ₗ[HaahBit] HaahPauli (m+1))
    (hP : ¬ Function.Surjective P) :
    ∃ Q : (Fin n → HaahBit) →ₗ[HaahBit] HaahPauli m,
      ∀ x y, haahPauliPair (Q x) (Q y)=haahPauliPair (P x) (P y) := by
  let S := LinearMap.range P
  have hfull : S ≠ ⊤ := fun he => hP (LinearMap.range_eq_top.mp he)
  obtain ⟨u,hu₀,hu⟩ := haahPauliOrthogonalWitness S hfull
  obtain ⟨z,i,hi⟩ := haahHasPauliPivot u hu₀
  let v := haahPauliPivot z i
  let T := haahPauliTransvection (u+v)
  have huv : T u=v := haahPauliTransvectionHit hi
  have hper (x : Fin n → HaahBit) : haahPauliPair v (T (P x))=0 := by
    have hz : haahPauliPair (P x) u=0 := by
      exact hu _ (LinearMap.mem_range_self P x)
    rw [← huv]
    exact (haahPauliTransvectionPair _ _ _).trans ((haahPauliPairSymm _ _).trans hz)
  refine ⟨(haahRemoveQubit i).comp (T.comp P),fun x y => ?_⟩
  exact (haahRemoveQubitPair i z _ _ (hper x) (hper y)).trans (haahPauliTransvectionPair _ _ _)

def haahPullbackPair {n m : ℕ} (P : (Fin n → HaahBit) →ₗ[HaahBit] HaahPauli m) :
    LinearMap.BilinForm HaahBit (Fin n → HaahBit) :=
  LinearMap.mk₂ HaahBit (fun x y => haahPauliPair (P x) (P y))
    (by intro x y z; simp)
    (by intro r x y; simp)
    (by intro x y z; simp)
    (by intro r x y; simp)

def haahCommutationPair {n : ℕ} (ω : Matrix (Fin n) (Fin n) HaahBit) :
    LinearMap.BilinForm HaahBit (Fin n → HaahBit) :=
  LinearMap.mk₂ HaahBit (fun x y => dotProduct x (ω.mulVec y))
    (by intro x y z; rw [add_dotProduct])
    (by intro r x y; rw [smul_dotProduct])
    (by intro x y z; rw [Matrix.mulVec_add,dotProduct_add])
    (by intro r x y; rw [Matrix.mulVec_smul,dotProduct_smul])

def haahRealizes {n m : ℕ} (ω : Matrix (Fin n) (Fin n) HaahBit)
    (P : (Fin n → HaahBit) →ₗ[HaahBit] HaahPauli m) : Prop :=
  haahPullbackPair P = haahCommutationPair ω

theorem haahCommutationColumnEntry {n : ℕ} (ω : Matrix (Fin n) (Fin n) HaahBit) (i j : Fin n) :
    haahCommutationPair ω (Pi.single i 1) (Pi.single j 1)=ω i j := by
  change dotProduct (Pi.single i 1) (ω.mulVec (Pi.single j 1))=ω i j
  simp [single_dotProduct,Matrix.mulVec_single_one,Matrix.col]

theorem haahRealizesIffColumns {n m : ℕ} (ω : Matrix (Fin n) (Fin n) HaahBit)
    (P : (Fin n → HaahBit) →ₗ[HaahBit] HaahPauli m) :
    haahRealizes ω P ↔ ∀ i j,
      haahPauliPair (P (Pi.single i 1)) (P (Pi.single j 1)) = ω i j := by
  constructor
  · intro h i j
    change haahPullbackPair P (Pi.single i 1) (Pi.single j 1)=ω i j
    rw [h,haahCommutationColumnEntry]
  · intro h
    unfold haahRealizes
    apply (Pi.basisFun HaahBit (Fin n)).ext
    intro i
    apply (Pi.basisFun HaahBit (Fin n)).ext
    intro j
    simp only [Pi.basisFun_apply]
    change haahPauliPair (P (Pi.single i 1)) (P (Pi.single j 1)) =
      haahCommutationPair ω (Pi.single i 1) (Pi.single j 1)
    rw [h,haahCommutationColumnEntry]

def haahMinimumRealization {n m : ℕ} (ω : Matrix (Fin n) (Fin n) HaahBit)
    (P : (Fin n → HaahBit) →ₗ[HaahBit] HaahPauli m) : Prop :=
  haahRealizes ω P ∧ ∀ (k : ℕ) (Q : (Fin n → HaahBit) →ₗ[HaahBit] HaahPauli k),
    haahRealizes ω Q → m≤k

theorem haahMinimalSurjective {n m : ℕ} (ω : Matrix (Fin n) (Fin n) HaahBit)
    (P : (Fin n → HaahBit) →ₗ[HaahBit] HaahPauli m)
    (hP : haahMinimumRealization ω P) : Function.Surjective P := by
  cases m with
  | zero => exact fun v => ⟨0,Subsingleton.elim _ _⟩
  | succ m =>
    by_contra h
    obtain ⟨Q,hQ⟩ := haahCompressNonSurjective P h
    have hr : haahRealizes ω Q := by
      unfold haahRealizes
      rw [← hP.1]
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      exact hQ x y
    have hl := hP.2 m Q hr
    omega

theorem haahMinimalRealizationsSymplectic {n m₁ m₂ : ℕ}
    (ω : Matrix (Fin n) (Fin n) HaahBit)
    (P₁ : (Fin n → HaahBit) →ₗ[HaahBit] HaahPauli m₁)
    (P₂ : (Fin n → HaahBit) →ₗ[HaahBit] HaahPauli m₂)
    (h₁ : haahMinimumRealization ω P₁) (h₂ : haahMinimumRealization ω P₂) :
    ∃ S : HaahPauli m₂ ≃ₗ[HaahBit] HaahPauli m₁,
      (∀ x y, haahPauliPair (S x) (S y)=haahPauliPair x y) ∧ ∀ g, P₁ g=S (P₂ g) := by
  let hP₁ := haahMinimalSurjective ω P₁ h₁
  let hP₂ := haahMinimalSurjective ω P₂ h₂
  have hpair (x y : Fin n → HaahBit) :
      haahPauliPair (P₁ x) (P₁ y)=haahPauliPair (P₂ x) (P₂ y) :=
    congrArg (fun L : LinearMap.BilinForm HaahBit (Fin n → HaahBit) => L x y) (h₁.1.trans h₂.1.symm)
  have hker : P₂.ker=P₁.ker := by
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hx
      apply haahPauliPairLeftZero
      intro v
      obtain ⟨y,rfl⟩ := hP₁ v
      rw [hpair,hx,map_zero,LinearMap.zero_apply]
    · intro hx
      apply haahPauliPairLeftZero
      intro v
      obtain ⟨y,rfl⟩ := hP₂ v
      rw [← hpair,hx,map_zero,LinearMap.zero_apply]
  let S := (P₂.quotKerEquivOfSurjective hP₂).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (P₁.quotKerEquivOfSurjective hP₁))
  have hS (x : Fin n → HaahBit) : S (P₂ x)=P₁ x := by
    simp only [S,LinearEquiv.trans_apply,LinearMap.quotKerEquivOfSurjective_symm_apply,
      Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivOfSurjective_apply_mk]
  refine ⟨S,?_,fun x => (hS x).symm⟩
  intro u v
  obtain ⟨x,rfl⟩ := hP₂ u
  obtain ⟨y,rfl⟩ := hP₂ v
  rw [hS,hS,hpair]

def haahLemmaOne : Prop :=
  ∀ (n m₁ m₂ : ℕ) (ω : Matrix (Fin n) (Fin n) HaahBit)
    (P₁ : (Fin n → HaahBit) →ₗ[HaahBit] HaahPauli m₁)
    (P₂ : (Fin n → HaahBit) →ₗ[HaahBit] HaahPauli m₂),
    haahMinimumRealization ω P₁ → haahMinimumRealization ω P₂ →
    ∃ S : HaahPauli m₂ ≃ₗ[HaahBit] HaahPauli m₁,
      (∀ x y, haahPauliPair (S x) (S y)=haahPauliPair x y) ∧ ∀ g, P₁ g=S (P₂ g)

theorem haahProveLemmaOne : haahLemmaOne :=
  fun _ _ _ ω P₁ P₂ => haahMinimalRealizationsSymplectic ω P₁ P₂

theorem haahRealizationKernel {n m : ℕ} {ω : Matrix (Fin n) (Fin n) HaahBit}
    {P : (Fin n → HaahBit) →ₗ[HaahBit] HaahPauli m} (hP : haahRealizes ω P)
    (hs : Function.Surjective P) : ω.mulVecLin.ker=P.ker := by
  have hpair (x y : Fin n → HaahBit) : haahPauliPair (P x) (P y)=dotProduct x (ω.mulVec y) :=
    congrArg (fun B : LinearMap.BilinForm HaahBit (Fin n → HaahBit) => B x y) hP
  ext x
  simp only [LinearMap.mem_ker]
  constructor
  · intro hx
    apply haahPauliPairLeftZero
    intro v
    obtain ⟨y,rfl⟩ := hs v
    have hd := have h := hpair y x
               show haahPauliPair (P y) (P x)=0 from by
                 change ω.mulVec x=0 at hx
                 simpa [hx] using h
    exact (haahPauliPairSymm _ _).trans hd
  · intro hx
    funext j
    change ω.mulVec x j=0
    have h := hpair (Pi.single j 1) x
    simpa [hx,single_dotProduct] using h.symm

theorem haahMinimumRank {n m : ℕ} {ω : Matrix (Fin n) (Fin n) HaahBit}
    {P : (Fin n → HaahBit) →ₗ[HaahBit] HaahPauli m}
    (hP : haahMinimumRealization ω P) : ω.rank=2*m := by
  have hs := haahMinimalSurjective ω P hP
  have hk := haahRealizationKernel hP.1 hs
  have hω := LinearMap.finrank_range_add_finrank_ker ω.mulVecLin
  have hQ := LinearMap.finrank_range_add_finrank_ker P
  have hdim : Module.finrank HaahBit (HaahPauli m)=2*m := by
    simp [HaahPauli,Module.finrank_prod,two_mul]
  rw [← Matrix.rank,hk] at hω
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,hdim] at hQ
  omega

def haahStrictUpper {n : ℕ} (ω : Matrix (Fin n) (Fin n) HaahBit) :
    Matrix (Fin n) (Fin n) HaahBit :=
  fun i j => if i<j then ω i j else 0

theorem haahAlternatingGramIsRealizable {n : ℕ} (ω : Matrix (Fin n) (Fin n) HaahBit)
    (hs : ∀ i j, ω i j=ω j i) (hd : ∀ i, ω i i=0) :
    ∃ P : (Fin n → HaahBit) →ₗ[HaahBit] HaahPauli n, haahRealizes ω P := by
  let P : (Fin n → HaahBit) →ₗ[HaahBit] HaahPauli n :=
    LinearMap.id.prod (haahStrictUpper ω).mulVecLin
  refine ⟨P,(haahRealizesIffColumns ω P).mpr (fun i j => ?_)⟩
  have hp (i : Fin n) : P (Pi.single i 1) =
      (Pi.single i 1, (haahStrictUpper ω).col i) := by
    change (Pi.single i 1, (haahStrictUpper ω).mulVec (Pi.single i 1))=_
    rw [Matrix.mulVec_single_one]
  rw [hp,hp]
  change dotProduct (Pi.single i 1) ((haahStrictUpper ω).col j) +
    dotProduct ((haahStrictUpper ω).col i) (Pi.single j 1)=ω i j
  simp only [single_dotProduct,dotProduct_single,one_mul,mul_one,Matrix.col,haahStrictUpper]
  rcases lt_trichotomy i j with hij|rfl|hji
  · simp [haahStrictUpper,hij,not_lt_of_ge hij.le]
  · simp [haahStrictUpper,hd]
  · simp [haahStrictUpper,hji,not_lt_of_ge hji.le,hs j i]

theorem haahHasMinimumRealization {n : ℕ} (ω : Matrix (Fin n) (Fin n) HaahBit)
    (h : ∃ m, ∃ P : (Fin n → HaahBit) →ₗ[HaahBit] HaahPauli m, haahRealizes ω P) :
    ∃ m, ∃ P : (Fin n → HaahBit) →ₗ[HaahBit] HaahPauli m, haahMinimumRealization ω P := by
  classical
  obtain ⟨P,hP⟩ := Nat.find_spec h
  exact ⟨Nat.find h,P,hP,fun k Q hQ => Nat.find_min' h ⟨Q,hQ⟩⟩

def haahCommutationMinimumRank : Prop :=
  ∀ n (ω : Matrix (Fin n) (Fin n) HaahBit),
    (∀ i j, ω i j=ω j i) → (∀ i, ω i i=0) →
    Even ω.rank ∧
    (∃ P : (Fin n → HaahBit) →ₗ[HaahBit] HaahPauli (ω.rank/2), haahMinimumRealization ω P)

theorem haahProveCommutationMinimumRank : haahCommutationMinimumRank := by
  intro n ω hs hd
  obtain ⟨m,P,hP⟩ := haahHasMinimumRealization ω
    ⟨n,haahAlternatingGramIsRealizable ω hs hd⟩
  have h := haahMinimumRank hP
  refine ⟨⟨m,by omega⟩,?_⟩
  have hm : ω.rank/2=m := by omega
  rw [hm]
  exact ⟨P,hP⟩

def haahPauliCoordinates {m : ℕ} (u : HaahPauli m) : Fin m ⊕ Fin m → HaahBit :=
  Sum.elim u.1 u.2

def haahPauliLambda (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) HaahBit
  | .inl i,.inr j | .inr i,.inl j => if i=j then 1 else 0
  | _,_ => 0

def haahRealizationMatrix {n m : ℕ} (P : (Fin n → HaahBit) →ₗ[HaahBit] HaahPauli m) :
    Matrix (Fin m ⊕ Fin m) (Fin n) HaahBit :=
  fun i j => haahPauliCoordinates (P (Pi.single j 1)) i

theorem haahPauliLambdaActs {m : ℕ} (u : HaahPauli m) :
    (haahPauliLambda m).mulVec (haahPauliCoordinates u)=haahPauliCoordinates (u.2,u.1) := by
  funext i
  rcases i with i|i <;>
    simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,haahPauliLambda,haahPauliCoordinates,ite_mul]

theorem haahPauliGramMatrixEntry {n m : ℕ} (P : (Fin n → HaahBit) →ₗ[HaahBit] HaahPauli m)
    (i j : Fin n) :
    ((haahRealizationMatrix P).transpose * haahPauliLambda m * haahRealizationMatrix P) i j =
      haahPauliPair (P (Pi.single i 1)) (P (Pi.single j 1)) := by
  rw [Matrix.mul_assoc]
  change dotProduct (haahPauliCoordinates (P (Pi.single i 1)))
    ((haahPauliLambda m).mulVec (haahPauliCoordinates (P (Pi.single j 1)))) = _
  rw [haahPauliLambdaActs]
  simp [dotProduct,Fintype.sum_sum_type,haahPauliCoordinates,haahPauliPairFormula,Finset.sum_add_distrib]

theorem haahRealizesIffPrintedMatrix {n m : ℕ} (ω : Matrix (Fin n) (Fin n) HaahBit)
    (P : (Fin n → HaahBit) →ₗ[HaahBit] HaahPauli m) :
    haahRealizes ω P ↔
      (haahRealizationMatrix P).transpose * haahPauliLambda m * haahRealizationMatrix P = ω := by
  rw [haahRealizesIffColumns]
  constructor
  · intro h
    ext i j
    rw [haahPauliGramMatrixEntry,h]
  · intro h i j
    rw [← haahPauliGramMatrixEntry,h]


theorem haahPauliLambdaRank (m : ℕ) : (haahPauliLambda m).rank=2*m := by
  have hs : Function.Surjective (haahPauliLambda m).mulVecLin := by
    intro f
    let u : HaahPauli m := (fun i => f (.inr i),fun i => f (.inl i))
    refine ⟨haahPauliCoordinates u,?_⟩
    change (haahPauliLambda m).mulVec (haahPauliCoordinates u)=f
    rw [haahPauliLambdaActs]
    funext j
    cases j <;> rfl
  rw [Matrix.rank,LinearMap.range_eq_top.mpr hs,finrank_top]
  simp [Module.finrank_pi_fintype,two_mul]

theorem haahPauliGramRankBound {n m : ℕ} (ω : Matrix (Fin n) (Fin n) HaahBit)
    (P : (Fin n → HaahBit) →ₗ[HaahBit] HaahPauli m) (h : haahRealizes ω P) :
    ω.rank ≤ min (haahRealizationMatrix P).rank (haahPauliLambda m).rank := by
  rw [← (haahRealizesIffPrintedMatrix ω P).mp h]
  exact le_min (Matrix.rank_mul_le_right _ _)
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))

open scoped BigOperators

def haahCornerIndex (i : Fin 8) (a : Fin 3) : Fin 2 :=
  ⟨(haahCorner i a).toNat,by have h := haahCornerInCube i a; omega⟩

theorem haahCornerIndexCast (R : Type) [Ring R] (i : Fin 8) (a : Fin 3) :
    (((haahCornerIndex i a : Fin 2) : ℕ) : R) = (haahCorner i a : R) := by
  change ((haahCorner i a).toNat : R) = (haahCorner i a : R)
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (haahCornerInCube i a).1]

noncomputable def haahCornerEquivalence : Fin 8 ≃ (Fin 3 → Fin 2) := by
  apply Equiv.ofBijective haahCornerIndex
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by decide⟩
  intro i j h
  apply haahCornerInjective
  funext a
  calc
    _ = ((haahCornerIndex i a : ℕ) : ℤ) := (haahCornerIndexCast ℤ i a).symm
    _ = ((haahCornerIndex j a : ℕ) : ℤ) :=
      congrArg (fun f : Fin 3 → Fin 2 => ((f a : ℕ) : ℤ)) h
    _ = _ := haahCornerIndexCast ℤ j a

def haahWordBits (p : ℕ) : HaahBitArray 2 :=
  fun b q => haahBitField (p.testBit (2*(q:ℕ)+(b:ℕ)))

theorem haahSeedAtCorner (c : Fin 18) (g : Fin 2) (i : Fin 8) :
    haahCubicSeed c g (haahCornerIndex i)=haahWordBits (haahGenerator c (g=1) i) := by
  funext b q
  unfold haahCubicSeed
  have h (j : Fin 8) :
      haahCorner j = (fun a => ((haahCornerIndex i a : ℕ) : ℤ)) ↔ j=i := by
    have e : (fun a => ((haahCornerIndex i a : ℕ) : ℤ)) = haahCorner i :=
      funext (haahCornerIndexCast ℤ i)
    rw [e]
    exact haahCornerInjective.eq_iff
  simp_rw [h]
  rw [Finset.sum_eq_single i]
  · simp [haahWordBits]
  · intro j hj hne; simp [hne]
  · simp

def haahCastSite (R : Type) [IntCast R] (x : HaahSite) : Fin 3 → R :=
  fun a => (x a : R)

def haahCornerSyndrome {R : Type} [Ring R] (c : Fin 18) (g : Fin 2) (u : Fin 3 → R)
    (O : HaahConfiguration 3 2 R) : HaahF :=
  ∑ i : Fin 8, haahVectorPairing (haahWordBits (haahGenerator c (g=1) i))
    (O (u+haahCastSite R (haahCorner i)))

theorem haahSyndromeAsCorners {R : Type} [Ring R] [DecidableEq (Fin 3 → R)]
    (c : Fin 18) (g : Fin 2) (u : Fin 3 → R) (O : HaahConfiguration 3 2 R) :
    haahSyndromeAt (haahCubicSeed c g) u O=haahCornerSyndrome c g u O := by
  unfold haahSyndromeAt haahCornerSyndrome
  symm
  apply Fintype.sum_equiv haahCornerEquivalence
  intro i
  change _ = haahVectorPairing (haahCubicSeed c g (haahCornerIndex i))
    (O (u+(fun a => ((haahCornerIndex i a : ℕ) : R))))
  rw [haahSeedAtCorner]
  have he : (fun a => ((haahCornerIndex i a : ℕ) : R)) = haahCastSite R (haahCorner i) :=
    funext (haahCornerIndexCast R i)
  rw [he]

structure HaahParallelPattern (k : ℕ) where
  plane : Bool
  orientation : HaahSite
  pivot : Fin 3
  base : Fin k → HaahSite
  word : Fin k → ℕ

def haahPatternProjection {k : ℕ} {R : Type} [CommRing R]
    (P : HaahParallelPattern k) (x : Fin 3 → R) : Fin 3 → R :=
  if P.plane then fun _ => ∑ i, (P.orientation i : R)*x i
  else fun i => x i - (P.orientation i : R)*x P.pivot

theorem haahPatternProjectionAdd {k : ℕ} {R : Type} [CommRing R]
    (P : HaahParallelPattern k) (x y : Fin 3 → R) :
    haahPatternProjection P (x+y)=haahPatternProjection P x+haahPatternProjection P y := by
  funext i
  unfold haahPatternProjection
  split
  · simp [mul_add,Finset.sum_add_distrib]
  · simp only [Pi.add_apply]
    ring

theorem haahPatternProjectionSub {k : ℕ} {R : Type} [CommRing R]
    (P : HaahParallelPattern k) (x y : Fin 3 → R) :
    haahPatternProjection P (x-y)=haahPatternProjection P x-haahPatternProjection P y := by
  funext i
  unfold haahPatternProjection
  split
  · simp [mul_sub,Finset.sum_sub_distrib]
  · simp only [Pi.sub_apply]
    ring

def haahPatternConfig {k : ℕ} {R : Type} [CommRing R] [DecidableEq R]
    (P : HaahParallelPattern k) : HaahConfiguration 3 2 R :=
  fun x => ∑ j : Fin k,
    if haahPatternProjection P x = haahPatternProjection P (haahCastSite R (P.base j))
      then haahWordBits (P.word j) else 0

theorem haahPatternAtSameProjection {k : ℕ} {R : Type} [CommRing R] [DecidableEq R]
    (P : HaahParallelPattern k) {x y : Fin 3 → R}
    (h : haahPatternProjection P x=haahPatternProjection P y) :
    haahPatternConfig P x=haahPatternConfig P y := by
  simp only [haahPatternConfig,h]

theorem haahPatternLineGeometry {k : ℕ} (P : HaahParallelPattern k)
    (h : P.plane=false) (hp : P.orientation P.pivot=1) (x p : HaahSite) :
    haahPatternProjection P x=haahPatternProjection P p ↔
      ∃ t : ℤ, x=p+(fun a => t*P.orientation a) := by
  simp only [haahPatternProjection,h,Bool.false_eq_true,ite_false,Int.cast_id]
  constructor
  · intro e
    refine ⟨x P.pivot-p P.pivot,?_⟩
    funext a
    have ha := congrFun e a
    change x a-P.orientation a*x P.pivot=p a-P.orientation a*p P.pivot at ha
    change x a=p a+(x P.pivot-p P.pivot)*P.orientation a
    calc
      x a = (x a-P.orientation a*x P.pivot)+P.orientation a*x P.pivot := by ring
      _ = (p a-P.orientation a*p P.pivot)+P.orientation a*x P.pivot := by rw [ha]
      _ = p a+(x P.pivot-p P.pivot)*P.orientation a := by ring
  · rintro ⟨t,rfl⟩
    funext a
    simp only [Pi.add_apply,hp,mul_one]
    ring

theorem haahPatternPlaneGeometry {k : ℕ} {R : Type} [CommRing R] (P : HaahParallelPattern k)
    (h : P.plane=true) (x p : Fin 3 → R) :
    haahPatternProjection P x=haahPatternProjection P p ↔
      ∑ i, (P.orientation i : R)*(x i-p i)=0 := by
  simp only [haahPatternProjection,h,ite_true,mul_sub,Finset.sum_sub_distrib,sub_eq_zero]
  constructor
  · intro e; exact congrFun e 0
  · intro e; rw [e]

theorem haahPatternLocalCertificate {k : ℕ} {R : Type} [CommRing R] [DecidableEq R]
    (c : Fin 18) (P : HaahParallelPattern k)
    (h : ∀ (g : Fin 2) (j : Fin k) (i : Fin 8),
      haahCornerSyndrome c g (haahCastSite R (P.base j)-haahCastSite R (haahCorner i))
        (haahPatternConfig P)=0) :
    haahIsLogical (haahCubicSeed c) (haahPatternConfig (R:=R) P) := by
  intro g u
  rw [haahSyndromeAsCorners]
  by_cases hz : ∃ (i : Fin 8) (j : Fin k),
      haahPatternProjection P (u+haahCastSite R (haahCorner i)) =
        haahPatternProjection P (haahCastSite R (P.base j))
  · obtain ⟨i,j,hij⟩ := hz
    rw [haahPatternProjectionAdd] at hij
    have e : haahPatternProjection P u =
        haahPatternProjection P (haahCastSite R (P.base j)-haahCastSite R (haahCorner i)) := by
      rw [haahPatternProjectionSub]
      exact eq_sub_of_add_eq hij
    have hSame : haahCornerSyndrome c g u (haahPatternConfig P) =
        haahCornerSyndrome c g (haahCastSite R (P.base j)-haahCastSite R (haahCorner i))
          (haahPatternConfig P) := by
      unfold haahCornerSyndrome
      apply Finset.sum_congr rfl
      intro l hl
      apply congrArg (haahVectorPairing (haahWordBits (haahGenerator c (g=1) l)))
      apply haahPatternAtSameProjection P
      rw [haahPatternProjectionAdd,haahPatternProjectionAdd,e]
    exact hSame.trans (h g j i)
  · unfold haahCornerSyndrome
    apply Finset.sum_eq_zero
    intro i hi
    have hzero : haahPatternConfig P (u+haahCastSite R (haahCorner i))=0 := by
      unfold haahPatternConfig
      apply Finset.sum_eq_zero
      intro j hj
      exact if_neg (fun he => hz ⟨i,j,he⟩)
    simp [hzero,haahVectorPairing]

def haahIVX : HaahSite := ![1,0,0]
def haahIVY : HaahSite := ![0,1,0]
def haahIVZ : HaahSite := ![0,0,1]

def haahIVTwoLines (d : HaahSite) (pivot : Fin 3) (p q : HaahSite)
    (first second : ℕ) : HaahParallelPattern 2 :=
  ⟨false,d,pivot,![p,q],![first,second]⟩

def haahIVOnePlane (d p : HaahSite) (word : ℕ) : Σ k, HaahParallelPattern k :=
  ⟨1,⟨true,d,0,![p],![word]⟩⟩

/-- In order: printed codes 11, 12, 13, 14, 15, 16, 17. -/
def haahIVPrimary : Fin 7 → HaahParallelPattern 2 := ![
  haahIVTwoLines haahIVZ 2 0 haahIVX 10 2,
  haahIVTwoLines haahIVZ 2 0 haahIVY 8 2,
  haahIVTwoLines haahIVZ 2 0 haahIVY 10 8,
  haahIVTwoLines haahIVZ 2 0 haahIVY 4 1,
  haahIVTwoLines haahIVY 1 0 haahIVX 2 10,
  haahIVTwoLines ![1,0,1] 0 0 haahIVX 10 8,
  haahIVTwoLines haahIVX 0 0 haahIVZ 10 8]

def haahIVComplement : Fin 7 → (Σ k, HaahParallelPattern k) := ![
  ⟨2,haahIVTwoLines haahIVY 1 0 haahIVX 1 4⟩,
  ⟨2,haahIVTwoLines haahIVX 0 0 haahIVY 1 5⟩,
  haahIVOnePlane haahIVY 0 4,
  haahIVOnePlane haahIVZ 0 8,
  ⟨2,haahIVTwoLines haahIVZ 2 0 haahIVX 4 1⟩,
  ⟨2,haahIVTwoLines ![1,1,0] 0 0 haahIVX 4 1⟩,
  haahIVOnePlane haahIVZ 0 4]

def haahIVCode (row : Fin 7) : Fin 18 :=
  ⟨row.val+11,by have h := row.isLt; omega⟩

theorem haahIVLineData (r : Fin 7) :
    (haahIVPrimary r).plane=false ∧ (haahIVPrimary r).orientation (haahIVPrimary r).pivot=1 := by
  fin_cases r <;> decide

set_option maxRecDepth 9000 in
set_option maxHeartbeats 30000000 in
theorem haahIVInfiniteCertificate :
    ∀ (r : Fin 7) (g : Fin 2) (j : Fin 2) (i : Fin 8),
      let P := haahIVPrimary r
      haahCornerSyndrome (haahIVCode r) g (haahCastSite ℤ (P.base j)-haahCastSite ℤ (haahCorner i))
        (haahPatternConfig P)=0 := by
  decide

set_option maxRecDepth 9000 in
set_option maxHeartbeats 30000000 in
theorem haahIVL5PrimaryCertificate :
    ∀ (r : Fin 7) (g : Fin 2) (j : Fin 2) (i : Fin 8),
      let P := haahIVPrimary r
      haahCornerSyndrome (haahIVCode r) g
        (haahCastSite (ZMod 5) (P.base j)-haahCastSite (ZMod 5) (haahCorner i))
        (haahPatternConfig P)=0 := by
  decide

set_option maxRecDepth 9000 in
set_option maxHeartbeats 30000000 in
theorem haahIVL5ComplementCertificate (r : Fin 7) :
    ∀ (g : Fin 2) (j : Fin ((haahIVComplement r).1)) (i : Fin 8),
      let P := (haahIVComplement r).2
      haahCornerSyndrome (haahIVCode r) g
        (haahCastSite (ZMod 5) (P.base j)-haahCastSite (ZMod 5) (haahCorner i))
        (haahPatternConfig P)=0 := by
  fin_cases r <;> decide

def haahTorusPair {D m L : ℕ} [NeZero L]
    (O Q : HaahConfiguration D m (ZMod L)) : HaahF :=
  ∑ u, haahVectorPairing (O u) (Q u)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 30000000 in
theorem haahIVAnticommutesL5 :
    ∀ r : Fin 7, haahTorusPair (D:=3) (m:=2) (L:=5)
      (haahPatternConfig (haahIVPrimary r)) (haahPatternConfig (haahIVComplement r).2)=1 := by
  decide

theorem haahIVInfiniteLogical (r : Fin 7) :
    haahIsLogical (haahCubicSeed (haahIVCode r)) (haahPatternConfig (R:=ℤ) (haahIVPrimary r)) :=
  haahPatternLocalCertificate (haahIVCode r) _ (haahIVInfiniteCertificate r)

theorem haahIVL5PrimaryLogical (r : Fin 7) :
    haahIsLogical (haahCubicSeed (haahIVCode r)) (haahPatternConfig (R:=ZMod 5) (haahIVPrimary r)) :=
  haahPatternLocalCertificate (haahIVCode r) _ (haahIVL5PrimaryCertificate r)

theorem haahIVL5ComplementLogical (r : Fin 7) :
    haahIsLogical (haahCubicSeed (haahIVCode r))
      (haahPatternConfig (R:=ZMod 5) (haahIVComplement r).2) :=
  haahPatternLocalCertificate (haahIVCode r) _ (haahIVL5ComplementCertificate r)

theorem haahSupportTranslatedSeed {D m r : ℕ}
    (g : HaahSeed D m r) (u : Fin D → ℤ) :
    haahFiniteSupport (haahTranslatedSeed g u) := by
  apply (Set.finite_range (fun i : Fin D → Fin r => u+(fun a => ((i a : ℕ) : ℤ)))).subset
  intro v hv
  by_contra hn
  change haahTranslatedSeed g u v≠0 at hv
  apply hv
  funext b q
  unfold haahTranslatedSeed
  apply Finset.sum_eq_zero
  intro j hj
  exact if_neg (fun e => hn ⟨j,e.symm⟩)

theorem haahSupportStabilizer {D m r t : ℕ}
    (G : Fin t → HaahSeed D m r) (O : HaahConfiguration D m ℤ)
    (hO : O∈haahStabilizer G) : haahFiniteSupport O := by
  refine Submodule.span_induction (p:=fun x _ => haahFiniteSupport x) ?_ ?_ ?_ ?_ hO
  · rintro _ ⟨g,u,rfl⟩
    exact haahSupportTranslatedSeed (G g) u
  · simp [haahFiniteSupport]
  · intro x y hx hy hfx hfy
    apply (hfx.union hfy).subset
    intro v hv
    change x v+y v≠0 at hv
    by_cases h : x v=0
    · right; exact fun h' => hv (by simp [h,h'])
    · exact Or.inl h
  · intro r x hx hf
    apply hf.subset
    intro v hv
    change r • x v≠0 at hv
    exact fun h => hv (by simp [h])

theorem haahInfiniteLineSupport {k : ℕ} (P : HaahParallelPattern k)
    (hp : P.plane=false) (hd : P.orientation P.pivot=1)
    (base : HaahSite) (hb : haahPatternConfig (R:=ℤ) P base≠0) :
    ¬ haahFiniteSupport (haahPatternConfig (R:=ℤ) P) := by
  let v (t : ℤ) : HaahSite := base+(fun a => t*P.orientation a)
  have hinj : Function.Injective v := by
    intro s t h
    have hp := congrFun h P.pivot
    change base P.pivot+s*P.orientation P.pivot=base P.pivot+t*P.orientation P.pivot at hp
    simpa [hd] using hp
  have hs : Set.range v ⊆ {x | haahPatternConfig (R:=ℤ) P x≠0} := by
    rintro x ⟨t,rfl⟩
    have e := (haahPatternLineGeometry P hp hd (v t) base).mpr ⟨t,rfl⟩
    change haahPatternConfig (R:=ℤ) P (v t)≠0
    rwa [haahPatternAtSameProjection _ e]
  exact ((Set.infinite_range_of_injective hinj).mono hs).not_finite

theorem haahIVInfiniteNontrivial (r : Fin 7) :
    haahPatternConfig (R:=ℤ) (haahIVPrimary r) ∉ haahStabilizer (haahCubicSeed (haahIVCode r)) := by
  have hpoint : haahPatternConfig (R:=ℤ) (haahIVPrimary r) 0≠0 := by
    fin_cases r <;> decide
  exact fun hO => (haahInfiniteLineSupport (haahIVPrimary r)
    (haahIVLineData r).1 (haahIVLineData r).2 0 hpoint)
    (haahSupportStabilizer (haahCubicSeed (haahIVCode r)) _ hO)

theorem haahVectorPairSymm {m : ℕ} (x y : HaahBitArray m) :
    haahVectorPairing x y=haahVectorPairing y x := by
  unfold haahVectorPairing
  exact Finset.sum_congr rfl (fun i _ => by ring)

def haahLocalLeftFunctional {m : ℕ} (y : HaahBitArray m) :
    HaahBitArray m →ₗ[HaahF] HaahF where
  toFun x := haahVectorPairing x y
  map_add' := by
    intro x z
    simp only [haahVectorPairing,Pi.add_apply,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  map_smul' := by
    intro r x
    simp only [haahVectorPairing,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)

noncomputable def haahTorusLeftFunctional {D m L : ℕ} [NeZero L]
    (Q : HaahConfiguration D m (ZMod L)) :
    HaahConfiguration D m (ZMod L) →ₗ[HaahF] HaahF :=
  ∑ u, (haahLocalLeftFunctional (Q u)).comp (LinearMap.proj u)

theorem haahTorusLeftFunctionalApply {D m L : ℕ} [NeZero L]
    (O Q : HaahConfiguration D m (ZMod L)) :
    haahTorusLeftFunctional Q O=haahTorusPair O Q := by
  simp [haahTorusLeftFunctional,haahTorusPair,LinearMap.sum_apply,haahLocalLeftFunctional]

theorem haahTorusPairSymm {D m L : ℕ} [NeZero L]
    (O Q : HaahConfiguration D m (ZMod L)) :
    haahTorusPair O Q=haahTorusPair Q O := by
  unfold haahTorusPair
  exact Finset.sum_congr rfl (fun v _ => haahVectorPairSymm _ _)

theorem haahTranslatedAsVectorSum {D m r : ℕ} {R : Type} [Add R] [NatCast R] [DecidableEq (Fin D → R)]
    (g : HaahSeed D m r) (u v : Fin D → R) :
    haahTranslatedSeed g u v =
      ∑ i : Fin D → Fin r, if v=u+(fun a => ((i a : ℕ) : R)) then g i else 0 := by
  funext b q
  simp only [haahTranslatedSeed,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => by split <;> rfl)

theorem haahTorusSyndromePair {D m r L : ℕ} [NeZero L] (g : HaahSeed D m r)
    (u : Fin D → ZMod L) (Q : HaahConfiguration D m (ZMod L)) :
    haahTorusPair (haahTranslatedSeed g u) Q=haahSyndromeAt g u Q := by
  classical
  unfold haahTorusPair haahSyndromeAt
  calc
    _ = ∑ v, ∑ i : Fin D → Fin r,
      if v=u+(fun a => ((i a : ℕ) : ZMod L)) then haahVectorPairing (g i) (Q v) else 0 := by
        apply Finset.sum_congr rfl
        intro v hv
        change haahLocalLeftFunctional (Q v) (haahTranslatedSeed g u v)=_
        rw [haahTranslatedAsVectorSum,map_sum]
        exact Finset.sum_congr rfl (fun i _ => by split <;> simp [haahLocalLeftFunctional,haahVectorPairing])
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      simp

theorem haahTorusStabOrthogonal {D m r t L : ℕ} [NeZero L] (G : Fin t → HaahSeed D m r)
    (O Q : HaahConfiguration D m (ZMod L)) (hO : O∈haahStabilizer G)
    (hQ : haahIsLogical G Q) : haahTorusPair O Q=0 := by
  have hh : haahStabilizer G ≤ (haahTorusLeftFunctional Q).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,u,rfl⟩
    change haahTorusLeftFunctional Q (haahTranslatedSeed (G g) u)=0
    rw [haahTorusLeftFunctionalApply,haahTorusSyndromePair]
    exact hQ g u
  have hz := LinearMap.mem_ker.mp (hh hO)
  rwa [haahTorusLeftFunctionalApply] at hz

def haahTableIVPrinted : Prop := ∀ r : Fin 7,
  let G := haahCubicSeed (haahIVCode r)
  let P := haahIVPrimary r
  let Q := (haahIVComplement r).2
  let OInfinite := haahPatternConfig (R:=ℤ) P
  let P₅ := haahPatternConfig (R:=ZMod 5) P
  let Q₅ := haahPatternConfig (R:=ZMod 5) Q
  haahIsLogical G OInfinite ∧ OInfinite∉haahStabilizer G ∧
    haahIsLogical G P₅ ∧ haahIsLogical G Q₅ ∧
    haahTorusPair P₅ Q₅=1 ∧ P₅∉haahStabilizer G ∧ Q₅∉haahStabilizer G

theorem haahProveTableIV : haahTableIVPrinted := by
  intro r
  have h₁ := haahIVL5PrimaryLogical r
  have h₂ := haahIVL5ComplementLogical r
  have h₃ := haahIVAnticommutesL5 r
  refine ⟨haahIVInfiniteLogical r,haahIVInfiniteNontrivial r,h₁,h₂,h₃,?_,?_⟩
  · intro hp
    have hz := haahTorusStabOrthogonal (haahCubicSeed (haahIVCode r)) _ _ hp h₂
    rw [h₃] at hz
    exact one_ne_zero hz
  · intro hq
    have hz := haahTorusStabOrthogonal (haahCubicSeed (haahIVCode r)) _ _ hq h₁
    rw [haahTorusPairSymm,h₃] at hz
    exact one_ne_zero hz

def haahCodeZeroOrientation : Fin 3 → HaahSite :=
  ![![1,0,-1],![-1,1,0],![0,-1,1]]

def haahCodeZeroAxis : Fin 3 → HaahSite := ![haahIVZ,haahIVX,haahIVY]
def haahCodeZeroPivot : Fin 3 → Fin 3 := ![0,1,2]
def haahCodeZeroOuterWord : Fin 3 → ℕ := ![10,6,14]

/-- The order is theta^Z, theta^X, theta^Y in Appendix C. -/
def haahCodeZeroPattern (d : Fin 3) (p : HaahSite) : HaahParallelPattern 3 :=
  ⟨false,haahCodeZeroOrientation d,haahCodeZeroPivot d,
    ![p+haahCodeZeroAxis d,p,p-haahCodeZeroAxis d],
    ![haahCodeZeroOuterWord d,1,haahCodeZeroOuterWord d]⟩

set_option maxRecDepth 9000 in
set_option maxHeartbeats 30000000 in
theorem haahCodeZeroOriginCertificate :
    ∀ (d : Fin 3) (g : Fin 2) (j : Fin 3) (i : Fin 8),
      let P := haahCodeZeroPattern d 0
      haahCornerSyndrome 0 g (haahCastSite ℤ (P.base j)-haahCastSite ℤ (haahCorner i))
        (haahPatternConfig P)=0 := by
  decide

theorem haahIntCodeZeroShift {d : Fin 3} (p x : HaahSite) :
    haahPatternConfig (R:=ℤ) (haahCodeZeroPattern d p) x =
      haahPatternConfig (R:=ℤ) (haahCodeZeroPattern d 0) (x-p) := by
  let P := haahCodeZeroPattern d 0
  have hbase (i : Fin 3) : (haahCodeZeroPattern d p).base i = P.base i+p := by
    fin_cases i <;> funext a <;>
      simp [P,haahCodeZeroPattern,Matrix.cons_val_zero,Matrix.cons_val_one] <;> ring
  have hv (v : HaahSite) : haahCastSite ℤ v=v := rfl
  change (∑ i : Fin 3, if haahPatternProjection P x =
      haahPatternProjection P (haahCastSite ℤ ((haahCodeZeroPattern d p).base i))
    then haahWordBits (P.word i) else 0) =
    ∑ i : Fin 3, if haahPatternProjection P (x-p) =
      haahPatternProjection P (haahCastSite ℤ (P.base i))
    then haahWordBits (P.word i) else 0
  apply Finset.sum_congr rfl
  intro i hi
  rw [hbase,hv,hv,haahPatternProjectionAdd,haahPatternProjectionSub]
  have he : haahPatternProjection P x=haahPatternProjection P (P.base i)+haahPatternProjection P p ↔
      haahPatternProjection P x-haahPatternProjection P p=haahPatternProjection P (P.base i) :=
    sub_eq_iff_eq_add.symm
  exact if_congr he rfl rfl

theorem haahCodeZeroStringLogical (d : Fin 3) (p : HaahSite) :
    haahIsLogical (haahCubicSeed 0) (haahPatternConfig (R:=ℤ) (haahCodeZeroPattern d p)) := by
  have hO := haahPatternLocalCertificate (R:=ℤ) 0 (haahCodeZeroPattern d 0)
    (haahCodeZeroOriginCertificate d)
  intro g u
  rw [haahSyndromeAsCorners]
  have e : haahCornerSyndrome 0 g u (haahPatternConfig (R:=ℤ) (haahCodeZeroPattern d p)) =
      haahCornerSyndrome 0 g (u-p) (haahPatternConfig (R:=ℤ) (haahCodeZeroPattern d 0)) := by
    unfold haahCornerSyndrome
    apply Finset.sum_congr rfl
    intro i hi
    rw [haahIntCodeZeroShift p]
    have hh : u+haahCastSite ℤ (haahCorner i)-p=(u-p)+haahCastSite ℤ (haahCorner i) := by
      funext j
      simp only [Pi.add_apply,Pi.sub_apply]
      ring
    rw [hh]
  rw [e,← haahSyndromeAsCorners]
  exact hO g (u-p)

theorem haahCodeZeroStringNontrivial (d : Fin 3) (p : HaahSite) :
    haahPatternConfig (R:=ℤ) (haahCodeZeroPattern d p) ∉ haahStabilizer (haahCubicSeed 0) := by
  have hp : (haahCodeZeroPattern d p).plane=false := rfl
  have hd : (haahCodeZeroPattern d p).orientation (haahCodeZeroPattern d p).pivot=1 := by
    change haahCodeZeroOrientation d (haahCodeZeroPivot d)=1
    fin_cases d <;> decide
  have ht : haahPatternConfig (R:=ℤ) (haahCodeZeroPattern d p) p≠0 := by
    rw [haahIntCodeZeroShift p,sub_self]
    fin_cases d <;> decide
  exact fun h => haahInfiniteLineSupport _ hp hd p ht (haahSupportStabilizer _ _ h)

def haahCodeZeroBasicStrings : Prop :=
  ∀ (d : Fin 3) (p : HaahSite),
    let O := haahPatternConfig (R:=ℤ) (haahCodeZeroPattern d p)
    haahIsLogical (haahCubicSeed 0) O ∧ O∉haahStabilizer (haahCubicSeed 0)

theorem haahProveCodeZeroStrings : haahCodeZeroBasicStrings :=
  fun d p => ⟨haahCodeZeroStringLogical d p,haahCodeZeroStringNontrivial d p⟩

def haahAppendixBPrintedExample : Prop :=
  let P := haahIVTwoLines haahIVZ 2 ![3,0,0] ![2,0,0] 2 10
  ∀ z : ZMod 5, ∀ j : Fin 5,
    haahPatternConfig (R:=ZMod 5) P ![((5-j.val : ℕ) : ZMod 5),0,z] =
      haahWordBits (![0,0,2,10,0] j)

set_option maxHeartbeats 5000000 in
theorem haahProveAppendixBPrintedExample : haahAppendixBPrintedExample := by
  unfold haahAppendixBPrintedExample
  decide

def haahLatticeHeight (x : HaahSite) : ℤ := x 0+x 1+x 2

def haahFigTwelveBasis1 : HaahSite := ![-1,0,1]
def haahFigTwelveBasis2 : HaahSite := ![0,-1,1]

theorem haahFigTwelvePlane (x : HaahSite) :
    haahLatticeHeight x=0 ↔ ∃ a b : ℤ, x=fun i =>
      a*haahFigTwelveBasis1 i+b*haahFigTwelveBasis2 i := by
  constructor
  · intro h
    refine ⟨-x 0,-x 1,?_⟩
    funext i
    fin_cases i <;> simp [haahFigTwelveBasis1,haahFigTwelveBasis2] <;> unfold haahLatticeHeight at h <;> omega
  · rintro ⟨a,b,rfl⟩
    simp [haahLatticeHeight,haahFigTwelveBasis1,haahFigTwelveBasis2]
    ring

theorem haahHeightSub (x y : HaahSite) :
    haahLatticeHeight (x-y)=haahLatticeHeight x-haahLatticeHeight y := by
  unfold haahLatticeHeight
  simp only [Pi.sub_apply]
  ring

def haahFigTwelveValues (h : ℤ) : HaahBitArray 2 :=
  ∑ g : Fin 2, ∑ i : Fin 8,
    if h=haahLatticeHeight (haahCorner i)+(g.val:ℤ)
    then haahWordBits (haahGenerator 0 (g=1) i) else 0

theorem haahFigTwelveBoundedHeights (g : Fin 2) (i : Fin 8) :
    0 ≤ haahLatticeHeight (haahCorner i)+(g.val:ℤ) ∧
    haahLatticeHeight (haahCorner i)+(g.val:ℤ) ≤ 4 := by
  fin_cases g <;> fin_cases i <;> decide

set_option maxRecDepth 9000 in
set_option maxHeartbeats 9000000 in
theorem haahFigTwelveFiniteCertificate :
    ∀ h : Fin 5, haahFigTwelveValues (h.val:ℤ)=0 := by decide

theorem haahFigTwelveAllHeights (h : ℤ) : haahFigTwelveValues h=0 := by
  by_cases h₀ : 0≤h ∧ h≤4
  · have e : (h.toNat:ℤ)=h := Int.toNat_of_nonneg h₀.1
    have hl : h.toNat<5 := by omega
    simpa [e] using haahFigTwelveFiniteCertificate ⟨h.toNat,hl⟩
  · unfold haahFigTwelveValues
    apply Finset.sum_eq_zero
    intro g hg
    apply Finset.sum_eq_zero
    intro i hi
    apply if_neg
    intro e
    exact h₀ (e.symm ▸ haahFigTwelveBoundedHeights g i)

def haahFigTwelveLatticeRelation : Prop :=
  ∀ site : HaahSite, (∑ g : Fin 2, ∑ i : Fin 8,
    if haahLatticeHeight (site-haahCorner i)=(g.val:ℤ)
    then haahWordBits (haahGenerator 0 (g=1) i)
    else 0) = (0 : HaahBitArray 2)

theorem haahProveFigTwelveRelation : haahFigTwelveLatticeRelation := by
  intro x
  simp_rw [haahHeightSub,sub_eq_iff_eq_add]
  have e := haahFigTwelveAllHeights (haahLatticeHeight x)
  unfold haahFigTwelveValues at e
  simpa only [add_comm] using e

def haahCodeZeroCycleSecond (p : ℕ) : ℕ :=
  p%4+4*(if p/4=1 then 3 else if p/4=3 then 2 else if p/4=2 then 1 else 0)

def haahCodeZeroRotate (p : HaahSite) : HaahSite :=
  ![p 2,p 0,p 1]

def haahCodeZeroPrintedS : Matrix (Fin 4) (Fin 4) HaahF :=
  ![![1,0,0,0],![0,1,0,0],![0,0,1,1],![0,0,1,0]]

def haahCodeZeroPrintedLambda : Matrix (Fin 4) (Fin 4) HaahF :=
  ![![0,1,0,0],![1,0,0,0],![0,0,0,1],![0,0,1,0]]

def haahCodeZeroPrintedOrbitSymmetry : Prop :=
  ∀ (g : Bool) (i : Fin 8), ∃ j : Fin 8,
    haahCorner j=haahCodeZeroRotate (haahCorner i) ∧
    haahGenerator 0 g j=haahCodeZeroCycleSecond (haahGenerator 0 g i)

theorem haahProveCodeZeroPrintedSymmetry : haahCodeZeroPrintedOrbitSymmetry := by
  unfold haahCodeZeroPrintedOrbitSymmetry
  decide

def haahCodeZeroPrintedSymplecticEquation : Prop :=
  haahCodeZeroPrintedS.transpose*haahCodeZeroPrintedLambda*haahCodeZeroPrintedS=haahCodeZeroPrintedLambda

theorem haahProveCodeZeroPrintedSymplectic : haahCodeZeroPrintedSymplecticEquation := by
  unfold haahCodeZeroPrintedSymplecticEquation
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def haahCodeZeroPrintedBasis : Prop :=
  let printed := fun i : Fin 4 => haahWordBits (![5,9,6,10] i)
  LinearIndependent HaahF printed ∧ Submodule.span HaahF (Set.range printed)=⊤

theorem haahRefuteCodeZeroPrintedBasis : ¬ haahCodeZeroPrintedBasis := by
  unfold haahCodeZeroPrintedBasis
  intro h
  have hzero : (∑ i : Fin 4, (1 : HaahF) • haahWordBits (![5,9,6,10] i))=0 := by decide
  have hcoeff := (Fintype.linearIndependent_iff.mp h.1) (fun _ => (1 : HaahF)) hzero (0 : Fin 4)
  exact one_ne_zero hcoeff

def haahCodeZeroStandardCoordinates (p : ℕ) : Fin 4 → HaahF :=
  fun i => haahBitField (p.testBit i.val)

theorem haahCodeZeroCycleInSinglePauliBasis :
    ∀ (p : Fin 16), haahCodeZeroPrintedS.mulVec (haahCodeZeroStandardCoordinates p.val) =
      haahCodeZeroStandardCoordinates (haahCodeZeroCycleSecond p.val) := by decide

open scoped BigOperators

abbrev HaahVIPosition (L : ℕ) := Fin 3 → ZMod L
abbrev HaahVICoefficients (L : ℕ) := Fin 2 → HaahVIPosition L → HaahF

noncomputable def haahVIOneSpecies {L : ℕ} [NeZero L] (G : HaahSeed 3 2 2) :
    (HaahVIPosition L → HaahF) →ₗ[HaahF] HaahConfiguration 3 2 (ZMod L) :=
  ∑ u : HaahVIPosition L, (LinearMap.proj u).smulRight (haahTranslatedSeed G u)

theorem haahVIOneSpeciesSum {L : ℕ} [NeZero L] (G : HaahSeed 3 2 2)
    (a : HaahVIPosition L → HaahF) :
    haahVIOneSpecies G a=∑ u, a u • haahTranslatedSeed G u := by
  simp [haahVIOneSpecies,LinearMap.sum_apply]

theorem haahVIOneSpeciesAt {L : ℕ} [NeZero L] (G : HaahSeed 3 2 2)
    (a : HaahVIPosition L → HaahF) (v : HaahVIPosition L) (b q : Fin 2) :
    haahVIOneSpecies G a v b q =
      ∑ i : Fin 3 → Fin 2, a (v-(fun a => ((i a : ℕ) : ZMod L))) * G i b q := by
  rw [haahVIOneSpeciesSum]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,haahTranslatedSeed,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  let w := v-(fun a => ((i a : ℕ) : ZMod L))
  have heq (u : HaahVIPosition L) :
      v = u+(fun a => ((i a : ℕ) : ZMod L)) ↔ u=w := by
    constructor
    · intro hz
      exact eq_sub_of_add_eq hz.symm
    · intro hu
      rw [hu]
      exact (sub_add_cancel _ _).symm
  simp [heq,mul_ite,w]

noncomputable def haahVIRelationMap {L : ℕ} [NeZero L] (c : Fin 18) :
    HaahVICoefficients L →ₗ[HaahF] HaahConfiguration 3 2 (ZMod L) :=
  ∑ g : Fin 2, (haahVIOneSpecies (haahCubicSeed c g)).comp (LinearMap.proj g)

theorem haahVIRelationSum {L : ℕ} [NeZero L] (c : Fin 18) (a : HaahVICoefficients L) :
    haahVIRelationMap c a=∑ g : Fin 2, haahVIOneSpecies (haahCubicSeed c g) (a g) := by
  simp [haahVIRelationMap]

theorem haahVIRelationMapRange {L : ℕ} [NeZero L] (c : Fin 18) :
    (haahVIRelationMap (L:=L) c).range=haahStabilizer (haahCubicSeed c) := by
  apply le_antisymm
  · intro v hv
    obtain ⟨a,rfl⟩ := hv
    rw [haahVIRelationSum]
    apply Submodule.sum_mem
    intro g hg
    rw [haahVIOneSpeciesSum]
    apply Submodule.sum_mem
    intro u hu
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g,u,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro v ⟨g,u,rfl⟩
    let a : HaahVICoefficients L := Pi.single g (Pi.single u 1)
    refine ⟨a,?_⟩
    rw [haahVIRelationSum]
    rw [Finset.sum_eq_single g]
    · have ha : a g=Pi.single u (1:HaahF) := Pi.single_eq_same _ _
      rw [ha,haahVIOneSpeciesSum]
      rw [Finset.sum_eq_single u]
      · simp
      · intro v hv hne
        simp [Pi.single_eq_of_ne hne]
      · simp
    · intro j hj hne
      have ha : a j=0 := Pi.single_eq_of_ne hne _
      rw [ha,map_zero]
    · simp

def haahVIRelationCount : Prop :=
  ∀ (L : ℕ) [NeZero L] (c : Fin 18),
    haahGenLogicalDimension c L=Module.finrank HaahF (haahVIRelationMap (L:=L) c).ker

theorem haahProveVIRelationCount : haahVIRelationCount := by
  intro L _ c
  have h := LinearMap.finrank_range_add_finrank_ker (haahVIRelationMap (L:=L) c)
  rw [haahVIRelationMapRange] at h
  have hd : Module.finrank HaahF (HaahVICoefficients L)=2*L^3 := by
    change Module.finrank HaahF (Fin 2 → HaahVIPosition L → HaahF)=2*L^3
    rw [Module.finrank_pi_fintype]
    simp [HaahVIPosition,ZMod.card]
  rw [hd] at h
  unfold haahGenLogicalDimension
  omega

set_option maxRecDepth 7000 in
set_option maxHeartbeats 18000000 in
theorem haahVICssCornerSeedSum :
    ∀ (c : Fin 18) (g b q : Fin 2), c≠0 → ∑ i : Fin 3 → Fin 2, haahCubicSeed c g i b q = 0 := by
  decide

def haahVIZeroCollapsedXI : HaahBitArray 2 :=
  fun b q => if b=0 ∧ q=0 then 1 else 0

theorem haahVIZeroCornerSeedSum :
    ∀ (g b q : Fin 2), ∑ i : Fin 3 → Fin 2, haahCubicSeed 0 g i b q =
      haahVIZeroCollapsedXI b q := by
  decide

theorem haahVICollapsedSeed (c : Fin 18) (g : Fin 2) (u : HaahVIPosition 1) :
    haahTranslatedSeed (haahCubicSeed c g) u =
      if c=0 then (fun _ : HaahVIPosition 1 => haahVIZeroCollapsedXI)
      else (0 : HaahConfiguration 3 2 (ZMod 1)) := by
  funext p b q
  change (∑ i : Fin 3 → Fin 2, if p=u+(fun a => ((i a : ℕ) : ZMod 1))
    then haahCubicSeed c g i b q else 0)=
      (if c=0 then (fun _ : HaahVIPosition 1 => haahVIZeroCollapsedXI)
        else (0 : HaahConfiguration 3 2 (ZMod 1))) p b q
  have h (i : Fin 3 → Fin 2) : p=u+(fun a => ((i a : ℕ) : ZMod 1)) :=
    Subsingleton.elim _ _
  have hs : (∑ i : Fin 3 → Fin 2, if p=u+(fun a => ((i a : ℕ) : ZMod 1))
      then haahCubicSeed c g i b q else 0)=∑ i, haahCubicSeed c g i b q := by
    apply Finset.sum_congr rfl
    intro i _
    exact if_pos (h i)
  rw [hs]
  by_cases hc : c=0
  · subst c
    simpa using haahVIZeroCornerSeedSum g b q
  · simpa [hc] using haahVICssCornerSeedSum c g b q hc

theorem haahVICssCollapsedOne (c : Fin 18) (hc : c≠0) : haahGenLogicalDimension c 1=2 := by
  have hS : haahStabilizer (R:=ZMod 1) (haahCubicSeed c)=⊥ := by
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro v ⟨g,u,rfl⟩
    simp [haahVICollapsedSeed c g u,hc]
  unfold haahGenLogicalDimension
  rw [hS,finrank_bot]
  decide

theorem haahVIZeroCollapsedOne : haahGenLogicalDimension 0 1=1 := by
  let W : HaahConfiguration 3 2 (ZMod 1) := fun _ => haahVIZeroCollapsedXI
  have hW : W≠0 := by
    intro z
    have h := congrFun (congrFun (congrFun z 0) 0) 0
    exact (one_ne_zero : (1:HaahF)≠0) h
  have hspan : haahStabilizer (R:=ZMod 1) (haahCubicSeed 0)=Submodule.span HaahF {W} := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro v ⟨g,u,rfl⟩
      apply Submodule.subset_span
      rw [haahVICollapsedSeed 0 g u]
      rfl
    · apply Submodule.span_le.mpr
      intro v hv
      have he : v=W := hv
      subst v
      exact Submodule.subset_span ⟨0,0,(by simpa [W] using (haahVICollapsedSeed 0 0 0).symm)⟩
  unfold haahGenLogicalDimension
  rw [hspan,finrank_span_singleton hW]
  decide

def haahVIPeriodicLowerBoundPrinted : Prop :=
  ∀ (L : ℕ) [NeZero L] (c : Fin 18), 2≤haahGenLogicalDimension c L

theorem haahRefuteVIPeriodicLowerBound : ¬ haahVIPeriodicLowerBoundPrinted := by
  intro h
  have hf := h 1 0
  rw [haahVIZeroCollapsedOne] at hf
  omega

/-- The separate L=1 case of Theorem 1, without a new small-size exclusion. -/
theorem haahVIDistanceAtOne (c : Fin 18) (O : HaahConfiguration 3 2 (ZMod 1))
    (hO : O∉haahStabilizer (haahCubicSeed c)) : 1 ≤ haahWeight O := by
  have hne : O≠0 := fun h => hO (h.symm ▸ Submodule.zero_mem _)
  have hsite : ∃ p, O p≠0 := by
    by_contra! hh
    exact hne (funext hh)
  obtain ⟨p,hp⟩ := hsite
  exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩

def haahVITableIIILiteralUniversal : Prop :=
  ∀ (L : ℕ) [NeZero L],
    (L+6*(haahDiv 2 L).toNat ≤ haahGenLogicalDimension 0 L ∧
      haahGenLogicalDimension 0 L≤12*L-12 ∧
      (¬ 7∣L → haahGenLogicalDimension 0 L≤4*L)) ∧
    ∀ c : Fin 18, 1≤(c:ℕ) → (c:ℕ)≤4 →
      2≤haahGenLogicalDimension c L ∧ haahGenLogicalDimension c L≤4*L

theorem haahRefuteVITableIIILiteralUniversal : ¬ haahVITableIIILiteralUniversal := by
  intro h
  have hbad := (h 1).1.2.1
  rw [haahVIZeroCollapsedOne] at hbad
  omega

def haahVIToggle (i : Fin 2) : Fin 2 := if i=0 then 1 else 0

@[simp] theorem haahVIToggleTwice : ∀ i, haahVIToggle (haahVIToggle i)=i := by decide

def haahVICornerReflection : (Fin 3 → Fin 2) ≃ (Fin 3 → Fin 2) where
  toFun i := fun j => haahVIToggle (i j)
  invFun i := fun j => haahVIToggle (i j)
  left_inv i := funext fun j => haahVIToggleTwice (i j)
  right_inv i := funext fun j => haahVIToggleTwice (i j)

theorem haahVIToggleCast {L : ℕ} (i : Fin 2) :
    ((haahVIToggle i).val : ZMod L)=1-(i.val:ZMod L) := by
  fin_cases i <;> simp [haahVIToggle]

set_option maxRecDepth 7000 in
set_option maxHeartbeats 18000000 in
theorem haahVICssCornersExchange :
    ∀ (c : Fin 18) (i : Fin 3 → Fin 2) (b q : Fin 2), c≠0 →
      haahCubicSeed c 1 i b q =
        haahCubicSeed c 0 (haahVICornerReflection i) (haahVIToggle b) (haahVIToggle q) := by
  decide

set_option maxRecDepth 7000 in
set_option maxHeartbeats 18000000 in
theorem haahVICssCornerSpecies :
    ∀ (c : Fin 18) (i : Fin 3 → Fin 2) (q : Fin 2), c≠0 →
      haahCubicSeed c 0 i 0 q=0 ∧ haahCubicSeed c 1 i 1 q=0 := by
  decide

noncomputable def haahVICoeffInversion {L : ℕ} :
    (HaahVIPosition L → HaahF) ≃ₗ[HaahF] (HaahVIPosition L → HaahF) where
  toFun a := fun u => a (-u-(fun _ => 1))
  invFun a := fun u => a (-u-(fun _ => 1))
  left_inv a := by
    funext u
    congr 1
    abel
  right_inv a := by
    funext u
    congr 1
    abel
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem haahVICoeffInversionTwice {L : ℕ} (a : HaahVIPosition L → HaahF) :
    haahVICoeffInversion (haahVICoeffInversion a)=a :=
  haahVICoeffInversion.symm_apply_apply a

def haahVIInvertPauli {L : ℕ} (O : HaahConfiguration 3 2 (ZMod L)) :
    HaahConfiguration 3 2 (ZMod L) :=
  fun v b q => O (-v) (haahVIToggle b) (haahVIToggle q)

@[simp] theorem haahVIInvertPauliTwice {L : ℕ} (O : HaahConfiguration 3 2 (ZMod L)) :
    haahVIInvertPauli (haahVIInvertPauli O)=O := by
  funext v b q
  simp [haahVIInvertPauli]

@[simp] theorem haahVIInvertPauliZero {L : ℕ} :
    haahVIInvertPauli (L:=L) 0=0 := rfl

theorem haahVICssSynthesisReflection {L : ℕ} [NeZero L] (c : Fin 18) (hc : c≠0)
    (a : HaahVIPosition L → HaahF) :
    haahVIOneSpecies (haahCubicSeed c 1) (haahVICoeffInversion a) =
      haahVIInvertPauli (haahVIOneSpecies (haahCubicSeed c 0) a) := by
  funext v b q
  rw [haahVIOneSpeciesAt]
  unfold haahVIInvertPauli
  rw [haahVIOneSpeciesAt]
  apply Fintype.sum_equiv haahVICornerReflection
  intro i
  rw [haahVICssCornersExchange c i b q hc]
  congr 1
  change a (-(v-(fun j => ((i j).val : ZMod L)))-(fun _ => 1)) =
    a (-v-(fun j => (((haahVICornerReflection i) j).val : ZMod L)))
  congr 1
  funext j
  change -(v j-((i j).val:ZMod L))-1 =
    -v j-((haahVIToggle (i j)).val:ZMod L)
  rw [haahVIToggleCast]
  ring

theorem haahVICssReflectionKernel {L : ℕ} [NeZero L] (c : Fin 18) (hc : c≠0)
    (a : HaahVIPosition L → HaahF) :
    haahVICoeffInversion a ∈ (haahVIOneSpecies (haahCubicSeed c 1)).ker ↔
      a ∈ (haahVIOneSpecies (haahCubicSeed c 0)).ker := by
  simp only [LinearMap.mem_ker,haahVICssSynthesisReflection c hc]
  constructor
  · intro h
    have hz := congrArg haahVIInvertPauli h
    simpa using hz
  · intro h
    rw [h,haahVIInvertPauliZero]

noncomputable def haahVICssKernelEquiv {L : ℕ} [NeZero L] (c : Fin 18) (hc : c≠0) :
    (haahVIOneSpecies (L:=L) (haahCubicSeed c 0)).ker ≃ₗ[HaahF]
      (haahVIOneSpecies (L:=L) (haahCubicSeed c 1)).ker where
  toFun a := ⟨haahVICoeffInversion a.val,(haahVICssReflectionKernel c hc a.val).mpr a.property⟩
  invFun a := ⟨haahVICoeffInversion a.val,
    (haahVICssReflectionKernel c hc (haahVICoeffInversion a.val)).mp
      (by rw [haahVICoeffInversionTwice]; exact a.property)⟩
  left_inv a := Subtype.ext (haahVICoeffInversionTwice a.val)
  right_inv a := Subtype.ext (haahVICoeffInversionTwice a.val)
  map_add' a b := Subtype.ext (haahVICoeffInversion.map_add a.val b.val)
  map_smul' r a := Subtype.ext (haahVICoeffInversion.map_smul r a.val)

theorem haahVICssZAtX {L : ℕ} [NeZero L] (c : Fin 18) (hc : c≠0)
    (a : HaahVIPosition L → HaahF) (v : HaahVIPosition L) (q : Fin 2) :
    haahVIOneSpecies (haahCubicSeed c 0) a v 0 q=0 := by
  rw [haahVIOneSpeciesAt]
  apply Finset.sum_eq_zero
  intro i _
  rw [(haahVICssCornerSpecies c i q hc).1,mul_zero]

theorem haahVICssXAtZ {L : ℕ} [NeZero L] (c : Fin 18) (hc : c≠0)
    (a : HaahVIPosition L → HaahF) (v : HaahVIPosition L) (q : Fin 2) :
    haahVIOneSpecies (haahCubicSeed c 1) a v 1 q=0 := by
  rw [haahVIOneSpeciesAt]
  apply Finset.sum_eq_zero
  intro i _
  rw [(haahVICssCornerSpecies c i q hc).2,mul_zero]

theorem haahVICssFullKernelIff {L : ℕ} [NeZero L] (c : Fin 18) (hc : c≠0)
    (a : HaahVICoefficients L) :
    a∈(haahVIRelationMap c).ker ↔
      a 0∈(haahVIOneSpecies (haahCubicSeed c 0)).ker ∧
      a 1∈(haahVIOneSpecies (haahCubicSeed c 1)).ker := by
  simp only [LinearMap.mem_ker,haahVIRelationSum,Fin.sum_univ_two]
  constructor
  · intro h
    constructor
    · funext v b q
      fin_cases b
      · exact haahVICssZAtX c hc _ _ _
      · have hz := congrFun (congrFun (congrFun h v) 1) q
        simpa [Pi.add_apply,Pi.zero_apply,haahVICssXAtZ c hc] using hz
    · funext v b q
      fin_cases b
      · have hz := congrFun (congrFun (congrFun h v) 0) q
        simpa [Pi.add_apply,Pi.zero_apply,haahVICssZAtX c hc] using hz
      · exact haahVICssXAtZ c hc _ _ _
  · rintro ⟨h₁,h₂⟩
    rw [h₁,h₂,add_zero]

noncomputable def haahVICssFullKernelEquiv {L : ℕ} [NeZero L] (c : Fin 18) (hc : c≠0) :
    (haahVIRelationMap (L:=L) c).ker ≃ₗ[HaahF]
      (haahVIOneSpecies (L:=L) (haahCubicSeed c 0)).ker ×
      (haahVIOneSpecies (L:=L) (haahCubicSeed c 1)).ker where
  toFun a :=
    let h := (haahVICssFullKernelIff c hc a.val).mp a.property
    (⟨a.val 0,h.1⟩,⟨a.val 1,h.2⟩)
  invFun p :=
    ⟨![p.1.val,p.2.val],(haahVICssFullKernelIff c hc _).mpr ⟨p.1.property,p.2.property⟩⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv p := rfl
  map_add' a q := rfl
  map_smul' r a := rfl

def haahVICssEncodedEven : Prop :=
  ∀ (L : ℕ) [NeZero L] (c : Fin 18), c≠0 → Even (haahGenLogicalDimension c L)

theorem haahProveVICssEncodedEven : haahVICssEncodedEven := by
  intro L _ c hc
  rw [haahProveVIRelationCount L c,(haahVICssFullKernelEquiv (L:=L) c hc).finrank_eq,
    Module.finrank_prod,(haahVICssKernelEquiv (L:=L) c hc).finrank_eq]
  exact ⟨_,rfl⟩

theorem haahVIUniformSpecies {L : ℕ} [NeZero L] (c : Fin 18) (g : Fin 2) (r : HaahF)
    (v : HaahVIPosition L) (b q : Fin 2) :
    haahVIOneSpecies (haahCubicSeed c g) (fun _ => r) v b q =
      r * ∑ i : Fin 3 → Fin 2, haahCubicSeed c g i b q := by
  rw [haahVIOneSpeciesAt,Finset.mul_sum]

theorem haahProveVIAllGeneratorsRelation (L : ℕ) [NeZero L] (c : Fin 18) :
    (fun _ _ => (1:HaahF)) ∈ (haahVIRelationMap (L:=L) c).ker := by
  rw [LinearMap.mem_ker,haahVIRelationSum,Fin.sum_univ_two]
  funext v b q
  simp only [Pi.add_apply,Pi.zero_apply,haahVIUniformSpecies,one_mul]
  by_cases hc : c=0
  · subst c
    rw [haahVIZeroCornerSeedSum 0 b q,haahVIZeroCornerSeedSum 1 b q]
    have h (x : HaahF) : x+x=0 := by revert x; decide
    exact h _
  · rw [haahVICssCornerSeedSum c 0 b q hc,haahVICssCornerSeedSum c 1 b q hc,add_zero]

theorem haahProveVICssTwoLowerBound (L : ℕ) [NeZero L] (c : Fin 18) (hc : c≠0) :
    2 ≤ haahGenLogicalDimension c L := by
  let f : (Fin 2 → HaahF) →ₗ[HaahF] (haahVIRelationMap (L:=L) c).ker :=
    { toFun := fun a => ⟨fun g _ => a g, by
        rw [LinearMap.mem_ker,haahVIRelationSum,Fin.sum_univ_two]
        funext v b q
        simp only [Pi.add_apply,Pi.zero_apply,haahVIUniformSpecies,
          haahVICssCornerSeedSum c _ b q hc,mul_zero,add_zero]⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hf : Function.Injective f := by
    intro a a' h
    funext g
    exact congrArg (fun z => z.val g (0 : HaahVIPosition L)) h
  have h := LinearMap.finrank_le_finrank_of_injective hf
  rw [haahProveVIRelationCount L c]
  simpa using h

theorem haahProveVITableIIIAtOne :
    (1 + 6 * (haahDiv 2 1).toNat ≤ haahGenLogicalDimension 0 1 ∧
     haahGenLogicalDimension 0 1 ≤ (if 7 ∣ (1 : ℕ) then 12 * 1 - 12 else 4 * 1)) ∧
    (∀ c : Fin 18, 1 ≤ (c : ℕ) → (c : ℕ) ≤ 4 →
      2 ≤ haahGenLogicalDimension c 1 ∧ haahGenLogicalDimension c 1 ≤ 4 * 1) := by
  constructor
  · rw [haahVIZeroCollapsedOne]
    decide
  · intro c hc _
    have hn : c≠0 := fun he => by simp [he] at hc
    rw [haahVICssCollapsedOne c hn]
    decide

def haahVIHeight {L : ℕ} (u : HaahVIPosition L) : ZMod L := u 0+u 1+u 2

def haahVIAxis {L : ℕ} (t : ZMod L) : HaahVIPosition L := ![t,0,0]

@[simp] theorem haahVIHeightAxis {L : ℕ} (t : ZMod L) : haahVIHeight (haahVIAxis t)=t := by
  simp [haahVIHeight,haahVIAxis]

def haahVICornerOffset {L : ℕ} (i : Fin 3 → Fin 2) : HaahVIPosition L :=
  fun j => ((i j).val : ZMod L)

def haahVIR1Degree (g : Fin 2) (i : Fin 3 → Fin 2) : Fin 5 :=
  ⟨(i 0).val+(i 1).val+(i 2).val+g.val,by
    have h₀ := (i 0).isLt
    have h₁ := (i 1).isLt
    have h₂ := (i 2).isLt
    have hg := g.isLt
    omega⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 18000000 in
theorem haahVIR1LayersCancel :
    ∀ (h : Fin 5) (b q : Fin 2),
      (∑ g : Fin 2, ∑ i : Fin 3 → Fin 2,
        if haahVIR1Degree g i=h then haahCubicSeed 0 g i b q else 0)=0 := by
  decide

def haahVIR1Coefficients {L : ℕ} (a : ZMod L → HaahF) : HaahVICoefficients L :=
  fun g u => a (haahVIHeight u-(g.val:ZMod L))

theorem haahVIR1InKernel {L : ℕ} [NeZero L] (a : ZMod L → HaahF) :
    haahVIR1Coefficients a ∈ (haahVIRelationMap (L:=L) 0).ker := by
  rw [LinearMap.mem_ker,haahVIRelationSum]
  funext v b q
  simp only [Finset.sum_apply,Pi.zero_apply,haahVIOneSpeciesAt]
  have hp (g : Fin 2) (i : Fin 3 → Fin 2) :
      haahVIR1Coefficients a g (v-haahVICornerOffset i)=
        a (haahVIHeight v-((haahVIR1Degree g i).val:ZMod L)) := by
    unfold haahVIR1Coefficients haahVIHeight haahVICornerOffset haahVIR1Degree
    simp only [Pi.sub_apply,Nat.cast_add]
    congr 1
    ring
  change (∑ g : Fin 2, ∑ i : Fin 3 → Fin 2,
    haahVIR1Coefficients a g (v-haahVICornerOffset i) * haahCubicSeed 0 g i b q)=0
  simp_rw [hp]
  have ht (g : Fin 2) (i : Fin 3 → Fin 2) :
      a (haahVIHeight v-((haahVIR1Degree g i).val:ZMod L)) * haahCubicSeed 0 g i b q =
        ∑ h : Fin 5, a (haahVIHeight v-(h.val:ZMod L)) *
          (if haahVIR1Degree g i=h then haahCubicSeed 0 g i b q else 0) := by
    simp [mul_ite]
  simp_rw [ht]
  let term (g : Fin 2) (i : Fin 3 → Fin 2) (h : Fin 5) :=
    a (haahVIHeight v-(h.val:ZMod L)) *
      (if haahVIR1Degree g i=h then haahCubicSeed 0 g i b q else 0)
  change (∑ g : Fin 2, ∑ i : Fin 3 → Fin 2, ∑ h : Fin 5, term g i h)=0
  calc
    _ = ∑ g : Fin 2, ∑ h : Fin 5, ∑ i : Fin 3 → Fin 2, term g i h :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ h : Fin 5, ∑ g : Fin 2, ∑ i : Fin 3 → Fin 2, term g i h := Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro h _
      simp only [term,← Finset.mul_sum,haahVIR1LayersCancel,mul_zero]

noncomputable def haahVIR1Map {L : ℕ} [NeZero L] :
    (ZMod L → HaahF) →ₗ[HaahF] (haahVIRelationMap (L:=L) 0).ker where
  toFun a := ⟨haahVIR1Coefficients a,haahVIR1InKernel a⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem haahVIR1MapInjective {L : ℕ} [NeZero L] :
    Function.Injective (haahVIR1Map (L:=L)) := by
  intro a a' h
  funext t
  have e := congrArg (fun z => z.val 0 (haahVIAxis t)) h
  change haahVIR1Coefficients a 0 (haahVIAxis t)=haahVIR1Coefficients a' 0 (haahVIAxis t) at e
  simpa [haahVIR1Coefficients] using e

theorem haahProveVICodeZeroR1Lower (L : ℕ) [NeZero L] :
    L ≤ haahGenLogicalDimension 0 L := by
  rw [haahProveVIRelationCount L 0]
  simpa [ZMod.card] using LinearMap.finrank_le_finrank_of_injective (haahVIR1MapInjective (L:=L))

def haahVIParity {L : ℕ} (h : 2 ∣ L) (u : HaahVIPosition L) : HaahVIPosition 2 :=
  fun j => ZMod.castHom h (ZMod 2) (u j)

theorem haahVIParitySurjective {L : ℕ} (h : 2 ∣ L) : Function.Surjective (haahVIParity h) := by
  intro p
  refine ⟨fun j => ((p j).val : ZMod L),?_⟩
  funext j
  simp [haahVIParity]

def haahVIR2Coefficients {L : ℕ} (h : 2 ∣ L) (a : HaahVIPosition 2 → HaahF) :
    HaahVICoefficients L := fun g u => a (haahVIParity h u-(fun _ => (g.val:ZMod 2)))

@[simp] theorem haahVIR2CoefficientsZero {L : ℕ} (h : 2 ∣ L)
    (a : HaahVIPosition 2 → HaahF) (u : HaahVIPosition L) :
    haahVIR2Coefficients h a 0 u=a (haahVIParity h u) := by
  change a (haahVIParity h u-(0:HaahVIPosition 2))=a (haahVIParity h u)
  rw [sub_zero]

set_option maxRecDepth 7000 in
set_option maxHeartbeats 18000000 in
theorem haahVIZeroCornersExchange : ∀ (i : Fin 3 → Fin 2) (b q : Fin 2),
    haahCubicSeed 0 1 i b q=haahCubicSeed 0 0 (haahVICornerReflection i) b q := by decide

theorem haahVIR2OffsetIdentity : ∀ (u : ZMod 2) (i : Fin 2),
    u-(i.val:ZMod 2)-1=u-((haahVIToggle i).val:ZMod 2) := by decide

theorem haahVIR2InKernel {L : ℕ} [NeZero L] (h : 2 ∣ L) (a : HaahVIPosition 2 → HaahF) :
    haahVIR2Coefficients h a∈(haahVIRelationMap (L:=L) 0).ker := by
  rw [LinearMap.mem_ker,haahVIRelationSum,Fin.sum_univ_two]
  funext v b q
  simp only [Pi.add_apply,Pi.zero_apply]
  have he : haahVIOneSpecies (haahCubicSeed 0 1) (haahVIR2Coefficients h a 1) v b q =
      haahVIOneSpecies (haahCubicSeed 0 0) (haahVIR2Coefficients h a 0) v b q := by
    simp only [haahVIOneSpeciesAt]
    apply Fintype.sum_equiv haahVICornerReflection
    intro i
    rw [haahVIZeroCornersExchange i b q]
    congr 1
    unfold haahVIR2Coefficients
    congr 1
    funext j
    change ZMod.castHom h (ZMod 2) (v j-((i j).val:ZMod L))-1 =
      ZMod.castHom h (ZMod 2) (v j-((haahVIToggle (i j)).val:ZMod L))-0
    rw [map_sub,map_sub,map_natCast,map_natCast,sub_zero]
    exact haahVIR2OffsetIdentity _ _
  rw [he]
  have h₂ : ∀ x : HaahF, x+x=0 := by decide
  exact h₂ _

abbrev HaahVIR2Index := {p : HaahVIPosition 2 // ¬ (p 1=0 ∧ p 2=0)}

theorem haahVIR2ComplementCard : Fintype.card HaahVIR2Index=6 := by decide

def haahVIR2Extend (q : HaahVIR2Index → HaahF) (p : HaahVIPosition 2) : HaahF :=
  if h : ¬ (p 1=0 ∧ p 2=0) then q ⟨p,h⟩ else 0

noncomputable def haahVIR12Map {L : ℕ} [NeZero L] (h : 2 ∣ L) :
    ((ZMod L → HaahF) × (HaahVIR2Index → HaahF)) →ₗ[HaahF] (haahVIRelationMap (L:=L) 0).ker where
  toFun a := ⟨haahVIR1Coefficients a.1 + haahVIR2Coefficients h (haahVIR2Extend a.2),
    Submodule.add_mem _ (haahVIR1InKernel _) (haahVIR2InKernel h _)⟩
  map_add' a b := by
    apply Subtype.ext
    funext g u
    change haahVIR1Coefficients (a.1+b.1) g u +
      haahVIR2Coefficients h (haahVIR2Extend (a.2+b.2)) g u =
      (haahVIR1Coefficients a.1 g u + haahVIR2Coefficients h (haahVIR2Extend a.2) g u) +
      (haahVIR1Coefficients b.1 g u + haahVIR2Coefficients h (haahVIR2Extend b.2) g u)
    simp only [Pi.add_apply,haahVIR1Coefficients,
      haahVIR2Coefficients,haahVIR2Extend]
    split <;> (try simp_all) <;> abel
  map_smul' r a := by
    apply Subtype.ext
    funext g u
    change haahVIR1Coefficients (r • a.1) g u +
      haahVIR2Coefficients h (haahVIR2Extend (r • a.2)) g u =
      r * (haahVIR1Coefficients a.1 g u + haahVIR2Coefficients h (haahVIR2Extend a.2) g u)
    simp only [Pi.smul_apply,smul_eq_mul,haahVIR1Coefficients,
      haahVIR2Coefficients,haahVIR2Extend,mul_add]
    split <;> simp_all

theorem haahVIR12MapAxis {L : ℕ} [NeZero L] (h : 2 ∣ L)
    (a : (ZMod L → HaahF) × (HaahVIR2Index → HaahF)) (t : ZMod L) :
    (haahVIR12Map h a).val 0 (haahVIAxis t)=a.1 t := by
  change haahVIR1Coefficients a.1 0 (haahVIAxis t) +
    haahVIR2Coefficients h (haahVIR2Extend a.2) 0 (haahVIAxis t)=a.1 t
  rw [haahVIR2CoefficientsZero]
  have hz : (haahVIParity h (haahVIAxis t)) 1=0 ∧ (haahVIParity h (haahVIAxis t)) 2=0 := by
    simp [haahVIParity,haahVIAxis]
  simp [haahVIR1Coefficients,haahVIR2Extend,hz]

theorem haahVIR12MapInjective {L : ℕ} [NeZero L] (h : 2 ∣ L) :
    Function.Injective (haahVIR12Map h) := by
  intro a a' e
  apply Prod.ext
  · funext t
    simpa [haahVIR12MapAxis] using congrArg (fun z => z.val 0 (haahVIAxis t)) e
  · funext p
    have ha : a.1=a'.1 := by
      funext t
      simpa [haahVIR12MapAxis] using congrArg (fun z => z.val 0 (haahVIAxis t)) e
    obtain ⟨u,hu⟩ := haahVIParitySurjective h p.val
    have he := congrArg (fun z => z.val 0 u) e
    change haahVIR1Coefficients a.1 0 u + haahVIR2Coefficients h (haahVIR2Extend a.2) 0 u =
      haahVIR1Coefficients a'.1 0 u + haahVIR2Coefficients h (haahVIR2Extend a'.2) 0 u at he
    rw [ha] at he
    simpa [hu,haahVIR2Extend,p.property] using add_left_cancel he

def haahVICodeZeroLower : Prop :=
  ∀ (L : ℕ) [NeZero L], L+6*(haahDiv 2 L).toNat ≤ haahGenLogicalDimension 0 L

theorem haahProveVICodeZeroLower : haahVICodeZeroLower := by
  intro L _
  by_cases h : 2 ∣ L
  · rw [haahProveVIRelationCount L 0]
    have hb := LinearMap.finrank_le_finrank_of_injective (haahVIR12MapInjective h)
    rw [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card,
      ZMod.card,haahVIR2ComplementCard] at hb
    simpa [haahDiv,h] using hb
  · simpa [haahDiv,h] using haahProveVICodeZeroR1Lower L

def haahPlaneCodeOneX : HaahParallelPattern 1 := ⟨true,haahIVX,0,![0],![4]⟩
def haahPlaneCodeOneDiagonal : HaahParallelPattern 1 := ⟨true,![1,-1,0],0,![0],![10]⟩

def haahPlaneWithWord {R : Type} [CommRing R] [DecidableEq R] (d : HaahSite) (word : ℕ) :
    HaahConfiguration 3 2 R :=
  fun x => if ∑ i, (d i : R) * x i = 0 then haahWordBits word else 0

theorem haahOnePlaneReadback {R : Type} [CommRing R] [DecidableEq R] (d : HaahSite) (w : ℕ)
    (x : Fin 3 → R) : haahPatternConfig (⟨true,d,0,![0],![w]⟩ : HaahParallelPattern 1) x = haahPlaneWithWord d w x := by
  unfold haahPatternConfig haahPlaneWithWord
  rw [Fin.sum_univ_one]
  have h : (fun _ : Fin 3 => ∑ i, (d i : R) * x i) = (fun _ : Fin 3 => (0 : R)) ↔
      ∑ i, (d i : R) * x i = 0 := ⟨fun e => congrFun e 0, fun e => by simp [e]⟩
  simp [haahPatternProjection, haahCastSite, Matrix.cons_val_zero, h]

def haahPlaneHeight (d : HaahSite) (i : Fin 8) : ℤ := ∑ j, d j * haahCorner i j

def haahFirstPlaneData (s : Bool) : HaahSite × ℕ :=
  if s then (![1,-1,0],10) else (haahIVX,4)

def haahFirstPlaneClassSum (s : Bool) (g : Fin 2) (z : ℤ) : HaahF :=
  ∑ i : Fin 8, if haahPlaneHeight (haahFirstPlaneData s).1 i = z then
    haahVectorPairing (haahWordBits (haahGenerator 1 (g=1) i)) (haahWordBits (haahFirstPlaneData s).2) else 0

theorem haahFirstPlaneHeightBound (s : Bool) (i : Fin 8) :
    haahPlaneHeight (haahFirstPlaneData s).1 i ∈ ({-1,0,1} : Finset ℤ) := by
  revert s i
  decide

theorem haahFirstPlaneClassSums (s : Bool) (g : Fin 2) (j : Fin 3) :
    haahFirstPlaneClassSum s g (![(-1 : ℤ),0,1] j) = 0 := by
  revert s g j
  decide

theorem haahFirstPlaneClassZero (s : Bool) (g : Fin 2) (z : ℤ) : haahFirstPlaneClassSum s g z = 0 := by
  by_cases hm : z ∈ ({-1,0,1} : Finset ℤ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hz | hz | hz
    · simpa [hz] using haahFirstPlaneClassSums s g 0
    · simpa [hz] using haahFirstPlaneClassSums s g 1
    · simpa [hz] using haahFirstPlaneClassSums s g 2
  · unfold haahFirstPlaneClassSum
    apply Finset.sum_eq_zero
    intro i _
    rw [ite_eq_right]
    intro he
    exact hm (he ▸ haahFirstPlaneHeightBound s i)

theorem haahFirstPlaneLogical (overRing : Type) [CommRing overRing] [DecidableEq overRing] (s : Bool) :
    haahIsLogical (haahCubicSeed 1) (haahPlaneWithWord (R:=overRing)
      (haahFirstPlaneData s).1 (haahFirstPlaneData s).2) := by
  intro g u
  rw [haahSyndromeAsCorners]
  let d := (haahFirstPlaneData s).1
  let p := (haahFirstPlaneData s).2
  let A := fun i : Fin 8 => haahVectorPairing (haahWordBits (haahGenerator 1 (g=1) i)) (haahWordBits p)
  let baseHeight := ∑ a, (d a : overRing) * u a
  let H := ({-1,0,1} : Finset ℤ)
  have hPairZero (x : HaahBitArray 2) : haahVectorPairing x 0 = 0 := by simp [haahVectorPairing]
  have he (i : Fin 8) :
      (∑ a, (d a : overRing) * (u + haahCastSite overRing (haahCorner i)) a) =
        baseHeight + (haahPlaneHeight d i : overRing) := by
    simp [baseHeight, haahPlaneHeight, haahCastSite, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  unfold haahCornerSyndrome
  change (∑ i : Fin 8, haahVectorPairing _ (haahPlaneWithWord d p (u+haahCastSite _ (haahCorner i)))) = 0
  calc
    _ = ∑ i : Fin 8, if baseHeight + (haahPlaneHeight d i : overRing) = 0 then A i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [haahPlaneWithWord, he]
      split_ifs <;> simp [A, hPairZero]
    _ = ∑ i : Fin 8, ∑ z ∈ H, if baseHeight + (z : overRing) = 0 then
        (if haahPlaneHeight d i = z then A i else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single (haahPlaneHeight d i)]
      · simp
      · intro z _ hne
        simp [Ne.symm hne]
      · intro hne
        exact (hne (haahFirstPlaneHeightBound s i)).elim
    _ = ∑ z ∈ H, if baseHeight + (z : overRing) = 0 then haahFirstPlaneClassSum s g z else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : baseHeight + (z : overRing) = 0 <;> simp [h, haahFirstPlaneClassSum, A, d, p]
    _ = 0 := by simp [haahFirstPlaneClassZero]

def haahCoordTriple (R : Type) : (Fin 3 → R) ≃ R × R × R where
  toFun x := (x 0, x 1, x 2)
  invFun t := ![t.1,t.2.1,t.2.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv t := by rcases t with ⟨a,b,c⟩; rfl

theorem haahFirstPlanePairValue (L : ℕ) [NeZero L] :
    haahTorusPair (L:=L) (haahPlaneWithWord (R:=ZMod L) haahIVX 4)
      (haahPlaneWithWord (R:=ZMod L) ![1,-1,0] 10) = (L : HaahF) := by
  unfold haahTorusPair
  have hPair : haahVectorPairing (haahWordBits 4) (haahWordBits 10) = 1 := by decide
  have hp (x : Fin 3 → ZMod L) :
      haahVectorPairing (haahPlaneWithWord haahIVX 4 x) (haahPlaneWithWord ![1,-1,0] 10 x) =
        if x 0 = 0 then (if x 1 = 0 then 1 else 0) else 0 := by
    have hX : (∑ i : Fin 3, (haahIVX i : ZMod L) * x i) = x 0 := by
      simp [Fin.sum_univ_succ, haahIVX]
    have hY : (∑ i : Fin 3, ((![1,-1,0] : HaahSite) i : ZMod L) * x i) = x 0 - x 1 := by
      simp [Fin.sum_univ_succ, sub_eq_add_neg]
    simp only [haahPlaneWithWord, hX, hY]
    by_cases hx : x 0 = 0
    · simp only [hx, ite_true, zero_sub, neg_eq_zero]
      split
      · exact hPair
      · simp [haahVectorPairing]
    · simp [hx, haahVectorPairing]
  simp_rw [hp]
  calc
    _ = ∑ t : ZMod L × ZMod L × ZMod L, if t.1 = 0 then (if t.2.1 = 0 then 1 else 0) else (0 : HaahF) := by
      apply Fintype.sum_equiv (haahCoordTriple (ZMod L))
      intro x
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single 0]
      · simp only [ite_true, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single 0]
        · simp [ZMod.card]
        · intro x _ hx; simp [hx]
        · simp
      · intro x _ hx; simp [hx]
      · simp

def haahPlaneCodeOnePrinted : Prop :=
  ∀ (L : ℕ) [NeZero L],
    let X := haahPlaneWithWord (R:=ZMod L) haahIVX 4
    let Z := haahPlaneWithWord (R:=ZMod L) ![1,-1,0] 10
    haahIsLogical (haahCubicSeed 1) X ∧ haahIsLogical (haahCubicSeed 1) Z ∧
    (Odd L → haahTorusPair X Z = 1 ∧ X ∉ haahStabilizer (haahCubicSeed 1) ∧ Z ∉ haahStabilizer (haahCubicSeed 1))

theorem haahProvePlaneCodeOne : haahPlaneCodeOnePrinted := by
  intro L _
  have hX : haahIsLogical (haahCubicSeed 1) (haahPlaneWithWord (R:=ZMod L) haahIVX 4) :=
    haahFirstPlaneLogical (ZMod L) false
  have hZ : haahIsLogical (haahCubicSeed 1) (haahPlaneWithWord (R:=ZMod L) ![1,-1,0] 10) :=
    haahFirstPlaneLogical (ZMod L) true
  change haahIsLogical (haahCubicSeed 1) (haahPlaneWithWord haahIVX 4) ∧
    haahIsLogical (haahCubicSeed 1) (haahPlaneWithWord ![1,-1,0] 10) ∧ _
  refine ⟨hX,hZ,?_⟩
  rintro ⟨k,hk⟩
  have hp := haahFirstPlanePairValue L
  have hOne : (L : HaahF) = 1 := by
    rw [hk, Nat.cast_add, Nat.cast_mul]
    change (2 : HaahF) * (k : HaahF) + 1 = 1
    rw [show (2 : HaahF) = 0 by decide, zero_mul, zero_add]
  rw [hOne] at hp
  refine ⟨hp, ?_, ?_⟩
  · intro hm
    have hZero := haahTorusStabOrthogonal _ _ _ hm hZ
    rw [hp] at hZero
    exact one_ne_zero hZero
  · intro hm
    have hZero := haahTorusStabOrthogonal _ _ _ hm hX
    rw [haahTorusPairSymm, hp] at hZero
    exact one_ne_zero hZero

def haahRepeatedPlanesDoNotAlwaysSpanPrinted : Prop :=
  ∀ L : ℕ, L ∈ ({8,15,63} : Finset ℕ) → ∀ h : NeZero L,
    letI := h
    let G := haahCubicSeed 1
    let planeSpan := Submodule.span HaahF
      {O : HaahConfiguration 3 2 (ZMod L) | haahIsLogical G O ∧
        ∃ d p : HaahSite, d ≠ 0 ∧ ∃ word : Fin 16,
          O = haahPatternConfig (R:=ZMod L) (haahIVOnePlane d p word).2}
    ∃ O : HaahConfiguration 3 2 (ZMod L), haahIsLogical G O ∧ O ∉ haahStabilizer G ⊔ planeSpan

def claim_1 : Prop := haahLemmaOne

theorem prove_claim_1 : claim_1 := haahProveLemmaOne

def claim_2 : Prop := haahMacroscopicDistancePrinted

def claim_3 : Prop := haahInteractionRangePrinted

def claim_4 : Prop := haahNoArbitraryStringPrinted

def claim_5 : Prop := haahLemmaThree

theorem prove_claim_5 : claim_5 := haahProveLemmaThree

def claim_6 : Prop := haahLemmaFour

theorem prove_claim_6 : claim_6 := haahProveLemmaFour

def claim_7 : Prop := haahRemarkOne

theorem prove_claim_7 : claim_7 := haahProveRemarkOne

def claim_8 : Prop := haahCubicClassificationPrinted

def claim_9 : Prop := haahEmpiricalCountPrinted

def claim_10 : Prop := haahLogicalCountBoundsPrinted

def claim_11 : Prop := haahTableIVPrinted

theorem prove_claim_11 : claim_11 := haahProveTableIV

def claim_12 : Prop := haahAppendixBPrintedExample

theorem prove_claim_12 : claim_12 := haahProveAppendixBPrintedExample

def claim_13 : Prop := haahCodeZeroBasicStrings

theorem prove_claim_13 : claim_13 := haahProveCodeZeroStrings

def claim_14 : Prop := haahFigTwelveLatticeRelation

theorem prove_claim_14 : claim_14 := haahProveFigTwelveRelation

def claim_15 : Prop := haahCodeZeroPrintedBasis

theorem refute_claim_15 : ¬ claim_15 := haahRefuteCodeZeroPrintedBasis

def claim_16 : Prop := haahCodeZeroPrintedSymplecticEquation

theorem prove_claim_16 : claim_16 := haahProveCodeZeroPrintedSymplectic

def claim_17 : Prop := haahCodeZeroPrintedOrbitSymmetry

theorem prove_claim_17 : claim_17 := haahProveCodeZeroPrintedSymmetry

def claim_18 : Prop := haahPrintedAllPauliSquaresIdentity

theorem refute_claim_18 : ¬ claim_18 := haahRefuteAllPauliSquaresIdentity

def claim_19 : Prop := haahCommutationMinimumRank

theorem prove_claim_19 : claim_19 := haahProveCommutationMinimumRank

def claim_20 : Prop := haahCodePairsHaveInversion

theorem prove_claim_20 : claim_20 := haahProveCodePairsInversion

def claim_21 : Prop := haahPhiLowerBoundPrinted

theorem prove_claim_21 : claim_21 := haahProvePhiLowerBound

def claim_22 : Prop := haahCodeOnePhiPrinted

def claim_23 : Prop := haahCodeTwoPhiPrinted

def claim_24 : Prop := haahPlaneCodeOnePrinted

theorem prove_claim_24 : claim_24 := haahProvePlaneCodeOne

def claim_25 : Prop := haahCodeOneSingleSiteSyndromePrinted

theorem prove_claim_25 : claim_25 := haahProveCodeOneSingleSiteSyndrome

def claim_28 : Prop := haahRepeatedPlanesDoNotAlwaysSpanPrinted

def claim_29 : Prop := haahCodeThreeAxialBoundPrinted

def claim_32 : Prop := haahVIRelationCount

theorem prove_claim_32 : claim_32 := haahProveVIRelationCount

def claim_33 : Prop := haahVIPeriodicLowerBoundPrinted

theorem refute_claim_33 : ¬ claim_33 := haahRefuteVIPeriodicLowerBound

def claim_34 : Prop := haahVICssEncodedEven

theorem prove_claim_34 : claim_34 := haahProveVICssEncodedEven

end Audit.A3818
