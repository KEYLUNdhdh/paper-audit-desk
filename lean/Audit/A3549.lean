import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.SimpleRing.Principal

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549

/-!
Formalization of D'Anna and Fontana, arXiv:math/0605602v2:
An amalgamated duplication of a ring along an ideal: the basic properties.
-/

/-- The colon subring (E : E) = {z in T(R) | z * E <= E} inside the total ring of fractions T(R). -/
def colonSubring (R : Type) [CommRing R] (E : Submodule R (FractionRing R)) :
    Subring (FractionRing R) where
  carrier := {z : FractionRing R | ∀ e ∈ E, z * e ∈ E}
  mul_mem' := by
    intro a b ha hb e he
    rw [mul_assoc]
    exact ha _ (hb e he)
  one_mem' := by
    intro e he
    simpa using he
  add_mem' := by
    intro a b ha hb e he
    rw [add_mul]
    exact E.add_mem (ha e he) (hb e he)
  zero_mem' := by
    intro e _
    simp
  neg_mem' := by
    intro a ha e he
    rw [neg_mul]
    exact E.neg_mem (ha e he)

/-- The subring R + E = {r + e in T(R) | r in R, e in E} when E * E <= E. -/
def RPlusE (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E) : Subring (FractionRing R) where
  carrier := {z : FractionRing R | ∃ r : R, ∃ e ∈ E, z = algebraMap R (FractionRing R) r + e}
  mul_mem' := by
    rintro _ _ ⟨r, e, he, rfl⟩ ⟨s, f, hf, rfl⟩
    refine ⟨r * s, r • f + s • e + e * f, ?_, ?_⟩
    · exact E.add_mem (E.add_mem (E.smul_mem r hf) (E.smul_mem s he)) (hE e he f hf)
    · simp only [map_mul, Algebra.smul_def]
      ring
  one_mem' := ⟨1, 0, E.zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨r, e, he, rfl⟩ ⟨s, f, hf, rfl⟩
    refine ⟨r + s, e + f, E.add_mem he hf, ?_⟩
    simp only [map_add]
    ring
  zero_mem' := ⟨0, 0, E.zero_mem, by simp⟩
  neg_mem' := by
    rintro _ ⟨r, e, he, rfl⟩
    refine ⟨-r, -e, E.neg_mem he, ?_⟩
    simp only [map_neg]
    ring

/-- The submodule E viewed as an ideal of R + E. -/
def EIdealInRPlusE (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E) : Ideal (RPlusE R E hE) where
  carrier := {z : RPlusE R E hE | (z : FractionRing R) ∈ E}
  add_mem' := by
    intro a b ha hb
    exact E.add_mem ha hb
  zero_mem' := E.zero_mem
  smul_mem' := by
    rintro ⟨_, r, e, he, rfl⟩ ⟨x, _⟩ hx
    change (algebraMap R (FractionRing R) r + e) * x ∈ E
    rw [add_mul, ← Algebra.smul_def]
    exact E.add_mem (E.smul_mem r hx) (hE e he x hx)
/-- The canonical inclusion R -> R + E. -/
def ringToRPlusE (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E) : R →+* RPlusE R E hE where
  toFun r := ⟨algebraMap R (FractionRing R) r, ⟨r, 0, E.zero_mem, by simp⟩⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

/-- The ideal E cap R of R, i.e. the contraction of E along R -> T(R). -/
def ECapR (R : Type) [CommRing R] (E : Submodule R (FractionRing R)) : Ideal R where
  carrier := {r : R | algebraMap R (FractionRing R) r ∈ E}
  add_mem' := by
    intro a b ha hb
    simpa [map_add] using E.add_mem ha hb
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simpa [smul_eq_mul, map_mul, Algebra.smul_def] using E.smul_mem c hx

/-- The set J + E viewed as an ideal of R + E for an ideal J of R. -/
def JPlusE (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E) (J : Ideal R) : Ideal (RPlusE R E hE) where
  carrier := {z : RPlusE R E hE | ∃ j ∈ J, ∃ e ∈ E, (z : FractionRing R) = algebraMap R (FractionRing R) j + e}
  add_mem' := by
    rintro ⟨_, _⟩ ⟨_, _⟩ ⟨j₁, hj₁, e₁, he₁, h₁⟩ ⟨j₂, hj₂, e₂, he₂, h₂⟩
    refine ⟨j₁ + j₂, J.add_mem hj₁ hj₂, e₁ + e₂, E.add_mem he₁ he₂, ?_⟩
    change _ + _ = _
    rw [h₁, h₂, map_add]
    ring
  zero_mem' := ⟨0, J.zero_mem, 0, E.zero_mem, by simp⟩
  smul_mem' := by
    rintro ⟨_, r, e₁, he₁, rfl⟩ ⟨_, _⟩ ⟨j, hj, e₂, he₂, h₂⟩
    refine ⟨r * j, J.mul_mem_left r hj, r • e₂ + j • e₁ + e₁ * e₂, ?_, ?_⟩
    · exact E.add_mem (E.add_mem (E.smul_mem r he₂) (E.smul_mem j he₁)) (hE e₁ he₁ e₂ he₂)
    · change (algebraMap R (FractionRing R) r + e₁) * _ = _
      rw [h₂, map_mul, Algebra.smul_def, Algebra.smul_def]
      ring

/-- The direct sum R dot-oplus E as a type with underlying pair (r, e). -/
structure RDotPlusE (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E) where
  fst : R
  snd : E

/-- Commutative ring structure on R dot-oplus E when E * E <= E (Lemma 2.2(a)). -/
instance RDotPlusE.instCommRing (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E) : CommRing (RDotPlusE R E hE) :=
  letI : Add (RDotPlusE R E hE) := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
  letI : Zero (RDotPlusE R E hE) := ⟨⟨0, 0⟩⟩
  letI : Neg (RDotPlusE R E hE) := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
  letI : Mul (RDotPlusE R E hE) := ⟨fun x y => ⟨x.fst * y.fst,
    ⟨x.fst • y.snd.1 + y.fst • x.snd.1 + x.snd.1 * y.snd.1,
      E.add_mem (E.add_mem (E.smul_mem x.fst y.snd.2) (E.smul_mem y.fst x.snd.2))
        (hE x.snd.1 x.snd.2 y.snd.1 y.snd.2)⟩⟩⟩
  letI : One (RDotPlusE R E hE) := ⟨⟨1, 0⟩⟩
  @CommRing.ofMinimalAxioms (RDotPlusE R E hE) _ _ _ _ _
    (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a₃, b₃⟩ => by
      change RDotPlusE.mk (a₁ + a₂ + a₃) (b₁ + b₂ + b₃) = RDotPlusE.mk (a₁ + (a₂ + a₃)) (b₁ + (b₂ + b₃))
      congr 1 <;> exact add_assoc _ _ _)
    (fun ⟨a, b⟩ => by
      change RDotPlusE.mk (0 + a) (0 + b) = RDotPlusE.mk a b
      congr 1 <;> exact zero_add _)
    (fun ⟨a, b⟩ => by
      change RDotPlusE.mk (-a + a) (-b + b) = RDotPlusE.mk 0 0
      congr 1 <;> exact neg_add_cancel _)
    (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a₃, b₃⟩ => by
      change RDotPlusE.mk (a₁ * a₂ * a₃) _ = RDotPlusE.mk (a₁ * (a₂ * a₃)) _
      congr 1
      · ring
      · apply Subtype.ext
        change (a₁ * a₂) • b₃.1 + a₃ • (a₁ • b₂.1 + a₂ • b₁.1 + b₁.1 * b₂.1) +
            (a₁ • b₂.1 + a₂ • b₁.1 + b₁.1 * b₂.1) * b₃.1 =
          a₁ • (a₂ • b₃.1 + a₃ • b₂.1 + b₂.1 * b₃.1) + (a₂ * a₃) • b₁.1 +
            b₁.1 * (a₂ • b₃.1 + a₃ • b₂.1 + b₂.1 * b₃.1)
        simp only [Algebra.smul_def, map_mul]
        ring)
    (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
      change RDotPlusE.mk (a₁ * a₂) _ = RDotPlusE.mk (a₂ * a₁) _
      congr 1
      · ring
      · apply Subtype.ext
        change a₁ • b₂.1 + a₂ • b₁.1 + b₁.1 * b₂.1 = a₂ • b₁.1 + a₁ • b₂.1 + b₂.1 * b₁.1
        ring)
    (fun ⟨a, b⟩ => by
      change RDotPlusE.mk (1 * a) _ = RDotPlusE.mk a b
      congr 1
      · simp
      · apply Subtype.ext
        change (1 : R) • b.1 + a • (0 : FractionRing R) + (0 : FractionRing R) * b.1 = b.1
        simp)
    (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a₃, b₃⟩ => by
      change RDotPlusE.mk (a₁ * (a₂ + a₃)) _ = RDotPlusE.mk (a₁ * a₂ + a₁ * a₃) _
      congr 1
      · ring
      · apply Subtype.ext
        change a₁ • (b₂.1 + b₃.1) + (a₂ + a₃) • b₁.1 + b₁.1 * (b₂.1 + b₃.1) =
          (a₁ • b₂.1 + a₂ • b₁.1 + b₁.1 * b₂.1) + (a₁ • b₃.1 + a₃ • b₁.1 + b₁.1 * b₃.1)
        simp only [Algebra.smul_def, map_add]
        ring)
/-- The map j : R dot-oplus E -> R x (R + E), (r, e) |-> (r, r + e). -/
def jMap (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E) :
    RDotPlusE R E hE →+* R × RPlusE R E hE where
  toFun x := (x.fst, ⟨algebraMap R (FractionRing R) x.fst + x.snd.1, ⟨x.fst, x.snd.1, x.snd.2, rfl⟩⟩)
  map_one' := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext; change algebraMap R (FractionRing R) 1 + 0 = 1; simp
  map_mul' x y := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change algebraMap R (FractionRing R) (x.fst * y.fst) +
        (x.fst • y.snd.1 + y.fst • x.snd.1 + x.snd.1 * y.snd.1) =
        (algebraMap R (FractionRing R) x.fst + x.snd.1) *
        (algebraMap R (FractionRing R) y.fst + y.snd.1)
      simp only [map_mul, Algebra.smul_def]
      ring
  map_zero' := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext; change algebraMap R (FractionRing R) 0 + 0 = 0; simp
  map_add' x y := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change algebraMap R (FractionRing R) (x.fst + y.fst) + (x.snd.1 + y.snd.1) =
        (algebraMap R (FractionRing R) x.fst + x.snd.1) +
        (algebraMap R (FractionRing R) y.fst + y.snd.1)
      simp only [map_add]
      ring

/-- The map i : R -> R dot-oplus E, r |-> (r, 0). -/
def iMap (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E) :
    R →+* RDotPlusE R E hE where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' x y := by
    change RDotPlusE.mk (x * y) 0 = RDotPlusE.mk (x * y) _
    congr 1
    apply Subtype.ext; simp
  map_zero' := rfl
  map_add' x y := by
    change RDotPlusE.mk (x + y) 0 = RDotPlusE.mk (x + y) _
    congr 1
    apply Subtype.ext; simp
/-- The amalgamated duplication R Join E as a subring of R x (R + E). -/
def RJoinE (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E) : Subring (R × RPlusE R E hE) where
  carrier := {p : R × RPlusE R E hE |
    ∃ r : R, ∃ e ∈ E, p.1 = r ∧ (p.2 : FractionRing R) = algebraMap R (FractionRing R) r + e}
  mul_mem' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨_, e, he, rfl, hb⟩ ⟨_, f, hf, rfl, hd⟩
    refine ⟨a * c, a • f + c • e + e * f, ?_, rfl, ?_⟩
    · exact E.add_mem (E.add_mem (E.smul_mem a hf) (E.smul_mem c he)) (hE e he f hf)
    · change (b : FractionRing R) * (d : FractionRing R) = _
      rw [hb, hd, map_mul, Algebra.smul_def, Algebra.smul_def]
      ring
  one_mem' := ⟨1, 0, E.zero_mem, rfl, by simp⟩
  add_mem' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨_, e, he, rfl, hb⟩ ⟨_, f, hf, rfl, hd⟩
    refine ⟨a + c, e + f, E.add_mem he hf, rfl, ?_⟩
    change (b : FractionRing R) + (d : FractionRing R) = _
    rw [hb, hd, map_add]
    ring
  zero_mem' := ⟨0, 0, E.zero_mem, rfl, by simp⟩
  neg_mem' := by
    rintro ⟨a, b⟩ ⟨_, e, he, rfl, hb⟩
    refine ⟨-a, -e, E.neg_mem he, rfl, ?_⟩
    change -(b : FractionRing R) = _
    rw [hb, map_neg]
    ring
/-- The diagonal subring R^Delta inside R x (R + E). -/
def RDiagE (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E) : Subring (R × RPlusE R E hE) where
  carrier := {p : R × RPlusE R E hE |
    ∃ r : R, p.1 = r ∧ (p.2 : FractionRing R) = algebraMap R (FractionRing R) r}
  mul_mem' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨_, rfl, hb⟩ ⟨_, rfl, hd⟩
    refine ⟨a * c, rfl, ?_⟩
    change (b : FractionRing R) * (d : FractionRing R) = _
    rw [hb, hd, map_mul]
  one_mem' := ⟨1, rfl, by simp⟩
  add_mem' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨_, rfl, hb⟩ ⟨_, rfl, hd⟩
    refine ⟨a + c, rfl, ?_⟩
    change (b : FractionRing R) + (d : FractionRing R) = _
    rw [hb, hd, map_add]
  zero_mem' := ⟨0, rfl, by simp⟩
  neg_mem' := by
    rintro ⟨a, b⟩ ⟨_, rfl, hb⟩
    refine ⟨-a, rfl, ?_⟩
    change -(b : FractionRing R) = _
    rw [hb, map_neg]
/-- The projection v' : R Join E -> R. -/
def vPrimeE (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E) : RJoinE R E hE →+* R :=
  (RingHom.fst R (RPlusE R E hE)).comp (RJoinE R E hE).subtype

/-- The projection pi2 : R Join E -> R + E. -/
def pi2JoinE (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E) : RJoinE R E hE →+* RPlusE R E hE :=
  (RingHom.snd R (RPlusE R E hE)).comp (RJoinE R E hE).subtype

/-- The natural embedding u' : R Join E -> R x (R + E). -/
def uPrimeE (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E) : RJoinE R E hE →+* R × RPlusE R E hE :=
  (RJoinE R E hE).subtype

/-- The diagonal embedding delta : R -> R Join E. -/
def deltaE (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E) : R →+* RJoinE R E hE where
  toFun r := ⟨(r, ringToRPlusE R E hE r), ⟨r, 0, E.zero_mem, rfl, by simp [ringToRPlusE]⟩⟩
  map_one' := by ext <;> simp [ringToRPlusE]
  map_mul' x y := by ext <;> simp [ringToRPlusE]
  map_zero' := by ext <;> simp [ringToRPlusE]
  map_add' x y := by ext <;> simp [ringToRPlusE]

/-- The ideal O1 = Ker(pi1|_{R Join E}) of R Join E. -/
def O1E (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E) : Ideal (RJoinE R E hE) :=
  RingHom.ker (vPrimeE R E hE)

/-- The ideal O2 = Ker(pi2|_{R Join E}) of R Join E. -/
def O2E (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E) : Ideal (RJoinE R E hE) :=
  RingHom.ker (pi2JoinE R E hE)

/-- The map v : R x (R + E) -> R x ((R + E)/E), (x, r+e) |-> (x, r + E). -/
def vMapE (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E) :
    R × RPlusE R E hE →+* R × (RPlusE R E hE ⧸ EIdealInRPlusE R E hE) :=
  RingHom.prodMap (RingHom.id R) (Ideal.Quotient.mk (EIdealInRPlusE R E hE))

/-- The map u : R -> R x ((R + E)/E), r |-> (r, r + E). -/
def uMapE (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E) :
    R →+* R × (RPlusE R E hE ⧸ EIdealInRPlusE R E hE) :=
  RingHom.prod (RingHom.id R)
    ((Ideal.Quotient.mk (EIdealInRPlusE R E hE)).comp (ringToRPlusE R E hE))

/-- Lemma 2.1 of arXiv:math/0605602v2. -/
def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] (E : Submodule R (FractionRing R)) (J : Ideal R),
    -- (a)
    ((∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E) ↔
      ∃ S : Subring (FractionRing R),
        (∀ r : R, algebraMap R (FractionRing R) r ∈ S) ∧
        (∀ e ∈ E, e ∈ S) ∧
        (∀ s ∈ S, ∀ e ∈ E, s * e ∈ E)) ∧
    -- (b), (c), (d)
    (∀ (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E),
      -- (b)
      (RPlusE R E hE ≤ colonSubring R E ∧
        (∀ r : R, algebraMap R (FractionRing R) r ∈ RPlusE R E hE) ∧
        (∀ e ∈ E, e ∈ RPlusE R E hE) ∧
        (∀ z ∈ RPlusE R E hE, ∀ e ∈ E, z * e ∈ E)) ∧
      -- (c)
      (let phi : R →+* (RPlusE R E hE ⧸ EIdealInRPlusE R E hE) :=
         (Ideal.Quotient.mk (EIdealInRPlusE R E hE)).comp (ringToRPlusE R E hE)
       Function.Surjective phi ∧ RingHom.ker phi = ECapR R E) ∧
      -- (d)
      (let psi : R →+* (RPlusE R E hE ⧸ JPlusE R E hE J) :=
         (Ideal.Quotient.mk (JPlusE R E hE J)).comp (ringToRPlusE R E hE)
       EIdealInRPlusE R E hE ≤ JPlusE R E hE J ∧
       Ideal.comap (ringToRPlusE R E hE) (JPlusE R E hE J) = RingHom.ker psi ∧
       RingHom.ker psi = J ⊔ ECapR R E))

/-- Lemma 2.2 of arXiv:math/0605602v2. -/
def claim_2 : Prop :=
  ∀ (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E),
    -- (a) R dot-oplus E is a ring with (r, e)(s, f) = (rs, rf + se + ef)
    (∀ x y : RDotPlusE R E hE,
      (x + y).fst = x.fst + y.fst ∧ (x + y).snd = x.snd + y.snd ∧
      (x * y).fst = x.fst * y.fst ∧
      ((x * y).snd : FractionRing R) =
        x.fst • (y.snd : FractionRing R) + y.fst • (x.snd : FractionRing R) +
        (x.snd : FractionRing R) * (y.snd : FractionRing R)) ∧
    -- (b) j is an injective ring homomorphism
    Function.Injective (jMap R E hE) ∧
    -- (c) i is an injective ring homomorphism
    Function.Injective (iMap R E hE)
/-- Lemma 2.4 of arXiv:math/0605602v2. -/
def claim_3 : Prop :=
  ∀ (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E),
    -- (a) R ~= R^Delta <= R Join E <= R x T(R)
    (Nonempty (R ≃+* RDiagE R E hE) ∧
     RDiagE R E hE ≤ RJoinE R E hE ∧
     Set.range (jMap R E hE) = (RJoinE R E hE : Set (R × RPlusE R E hE))) ∧
    -- (b) subdirect product: (R Join E)/O1 ~= R, (R Join E)/O2 ~= R+E, O1 cap O2 = 0
    (Function.Surjective (vPrimeE R E hE) ∧
     Function.Surjective (pi2JoinE R E hE) ∧
     Nonempty ((RJoinE R E hE ⧸ O1E R E hE) ≃+* R) ∧
     Nonempty ((RJoinE R E hE ⧸ O2E R E hE) ≃+* RPlusE R E hE) ∧
     O1E R E hE ⊓ O2E R E hE = ⊥)

/-- Corollary 2.5 of arXiv:math/0605602v2. -/
def claim_4 : Prop :=
  ∀ (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E),
    List.TFAE [
      IsDomain R,
      IsDomain (RPlusE R E hE),
      (O1E R E hE).IsPrime,
      (O2E R E hE).IsPrime,
      IsReduced (RJoinE R E hE) ∧ (O1E R E hE).IsPrime ∧ (O2E R E hE).IsPrime
    ]

/-- Proposition 2.6 of arXiv:math/0605602v2. -/
def claim_5 : Prop :=
  ∀ (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E),
    -- v^{-1}(u(R)) = R Join E
    ((vMapE R E hE) ⁻¹' Set.range (uMapE R E hE) = (RJoinE R E hE : Set (R × RPlusE R E hE))) ∧
    -- pullback commutativity
    ((uMapE R E hE).comp (vPrimeE R E hE) = (vMapE R E hE).comp (uPrimeE R E hE)) ∧
    -- universal property of pullback in commutative rings
    (∀ (A : Type) [CommRing A] (f : A →+* R) (g : A →+* R × RPlusE R E hE),
      (uMapE R E hE).comp f = (vMapE R E hE).comp g →
      ∃! h : A →+* RJoinE R E hE,
        (vPrimeE R E hE).comp h = f ∧ (uPrimeE R E hE).comp h = g)

theorem prove_claim_1 : claim_1 := by
  intro R _ E J
  constructor
  · constructor
    · intro hE
      refine ⟨colonSubring R E, ?_, ?_, ?_⟩
      · intro r e he; simpa [Algebra.smul_def] using E.smul_mem r he
      · intro e he f hf; exact hE e he f hf
      · intro s hs e he; exact hs e he
    · rintro ⟨S, _, hES, hSid⟩ e₁ he₁ e₂ he₂
      exact hSid e₁ (hES e₁ he₁) e₂ he₂
  · intro hE
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rintro _ ⟨r, e, he, rfl⟩ f hf
        rw [add_mul, ← Algebra.smul_def]
        exact E.add_mem (E.smul_mem r hf) (hE e he f hf)
      · intro r; exact ⟨r, 0, E.zero_mem, by simp⟩
      · intro e he; exact ⟨0, e, he, by simp⟩
      · rintro _ ⟨r, e, he, rfl⟩ f hf
        rw [add_mul, ← Algebra.smul_def]
        exact E.add_mem (E.smul_mem r hf) (hE e he f hf)
    · dsimp only
      have hsurj : Function.Surjective ((Ideal.Quotient.mk (EIdealInRPlusE R E hE)).comp (ringToRPlusE R E hE)) := by
        intro q
        obtain ⟨⟨z, r, e, he, rfl⟩, rfl⟩ := Ideal.Quotient.mk_surjective q
        refine ⟨r, ?_⟩
        change Ideal.Quotient.mk (EIdealInRPlusE R E hE) (ringToRPlusE R E hE r) =
          Ideal.Quotient.mk (EIdealInRPlusE R E hE) ⟨algebraMap R (FractionRing R) r + e, _⟩
        rw [Ideal.Quotient.eq]
        change (algebraMap R (FractionRing R) r) - (algebraMap R (FractionRing R) r + e) ∈ E
        simpa using E.neg_mem he
      have hker : RingHom.ker ((Ideal.Quotient.mk (EIdealInRPlusE R E hE)).comp (ringToRPlusE R E hE)) = ECapR R E := by
        ext r
        simp only [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        rfl
      exact ⟨hsurj, hker⟩
    · dsimp only
      have hle : EIdealInRPlusE R E hE ≤ JPlusE R E hE J := by
        rintro ⟨z, hz⟩ he
        exact ⟨0, J.zero_mem, z, he, by simp⟩
      have hcomap : Ideal.comap (ringToRPlusE R E hE) (JPlusE R E hE J) =
          RingHom.ker ((Ideal.Quotient.mk (JPlusE R E hE J)).comp (ringToRPlusE R E hE)) := by
        ext r
        simp only [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      have hker2 : RingHom.ker ((Ideal.Quotient.mk (JPlusE R E hE J)).comp (ringToRPlusE R E hE)) =
          J ⊔ ECapR R E := by
        ext r
        simp only [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_sup]
        constructor
        · rintro ⟨j, hj, e, he, hr⟩
          refine ⟨j, hj, r - j, ?_, by ring⟩
          change algebraMap R (FractionRing R) (r - j) ∈ E
          rw [map_sub]
          have hsub : algebraMap R (FractionRing R) r - algebraMap R (FractionRing R) j = e := by
            change algebraMap R (FractionRing R) r = algebraMap R (FractionRing R) j + e at hr
            rw [hr]; ring
          rw [hsub]
          exact he
        · rintro ⟨j, hj, k, hk, rfl⟩
          refine ⟨j, hj, algebraMap R (FractionRing R) k, hk, ?_⟩
          change algebraMap R (FractionRing R) (j + k) = _
          rw [map_add]
      exact ⟨hle, hcomap, hker2⟩
theorem prove_claim_2 : claim_2 := by
  intro R _ E hE
  refine ⟨?_, ?_, ?_⟩
  · intro x y; exact ⟨rfl, rfl, rfl, rfl⟩
  · intro ⟨r₁, e₁⟩ ⟨r₂, e₂⟩ h
    have h1 : r₁ = r₂ := congrArg Prod.fst h
    subst h1
    have h2 : algebraMap R (FractionRing R) r₁ + e₁.1 = algebraMap R (FractionRing R) r₁ + e₂.1 :=
      congrArg (fun p => (p.2 : FractionRing R)) h
    have h3 : e₁.1 = e₂.1 := add_left_cancel h2
    congr 1
    exact Subtype.ext h3
  · intro r₁ r₂ h
    exact congrArg RDotPlusE.fst h
theorem prove_claim_3 : claim_3 := by
  intro R _ E hE
  have hsurj1 : Function.Surjective (vPrimeE R E hE) := by
    intro r
    exact ⟨deltaE R E hE r, rfl⟩
  have hsurj2 : Function.Surjective (pi2JoinE R E hE) := by
    rintro ⟨z, r, e, he, rfl⟩
    refine ⟨⟨(r, ⟨algebraMap R (FractionRing R) r + e, ⟨r, e, he, rfl⟩⟩), ⟨r, e, he, rfl, rfl⟩⟩, rfl⟩
  refine ⟨⟨?_, ?_, ?_⟩, ⟨hsurj1, hsurj2, ?_, ?_, ?_⟩⟩
  · refine ⟨{
      toFun := fun r => ⟨(r, ringToRPlusE R E hE r), ⟨r, rfl, rfl⟩⟩
      invFun := fun p => p.1.1
      left_inv := fun r => rfl
      right_inv := by
        rintro ⟨⟨a, b⟩, r, h1, h2⟩
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          change algebraMap R (FractionRing R) a = (b : FractionRing R)
          dsimp only at h1 h2
          rw [h1, h2]
      map_mul' := fun x y => by ext <;> simp [ringToRPlusE]
      map_add' := fun x y => by ext <;> simp [ringToRPlusE]
    }⟩
  · rintro ⟨a, b⟩ ⟨r, h1, h2⟩
    exact ⟨r, 0, E.zero_mem, h1, by simpa using h2⟩
  · ext ⟨a, b⟩
    constructor
    · rintro ⟨⟨r, e⟩, h⟩
      have h1 : r = a := congrArg Prod.fst h
      have h2 : algebraMap R (FractionRing R) r + e.1 = (b : FractionRing R) :=
        congrArg (fun p => (p.2 : FractionRing R)) h
      exact ⟨r, e.1, e.2, h1.symm, h2.symm⟩
    · rintro ⟨r, e, he, h1, h2⟩
      refine ⟨⟨r, ⟨e, he⟩⟩, ?_⟩
      apply Prod.ext
      · exact h1.symm
      · apply Subtype.ext; exact h2.symm
  · exact ⟨RingHom.quotientKerEquivOfSurjective hsurj1⟩
  · exact ⟨RingHom.quotientKerEquivOfSurjective hsurj2⟩
  · rw [eq_bot_iff]
    rintro ⟨⟨a, b⟩, hab⟩ ⟨h1, h2⟩
    change a = 0 at h1
    change b = 0 at h2
    simp only [Ideal.mem_bot]
    apply Subtype.ext
    exact Prod.ext h1 h2
private lemma prove_claim_4_h12 (R : Type) [CommRing R] (E : Submodule R (FractionRing R)) (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E) : IsDomain R ↔ IsDomain (RPlusE R E hE) := by
  constructor
  · intro hdom
    have : IsDomain R := hdom
    exact Subring.instIsDomainSubtypeMem (RPlusE R E hE)
  · intro hdom
    have : IsDomain (RPlusE R E hE) := hdom
    have hinj : Function.Injective (ringToRPlusE R E hE) := by
      intro r₁ r₂ hr
      have h' : algebraMap R (FractionRing R) r₁ = algebraMap R (FractionRing R) r₂ :=
        congrArg Subtype.val hr
      exact IsFractionRing.injective R (FractionRing R) h'
    exact Function.Injective.isDomain (ringToRPlusE R E hE) hinj

theorem prove_claim_4 : claim_4 := by
  intro R _ E hE
  have hq1 : (RJoinE R E hE ⧸ O1E R E hE) ≃+* R :=
    RingHom.quotientKerEquivOfSurjective (fun r => ⟨deltaE R E hE r, rfl⟩)
  have hq2 : (RJoinE R E hE ⧸ O2E R E hE) ≃+* RPlusE R E hE :=
    RingHom.quotientKerEquivOfSurjective (by
      rintro ⟨z, r, e, he, rfl⟩
      exact ⟨⟨(r, ⟨algebraMap R (FractionRing R) r + e, ⟨r, e, he, rfl⟩⟩), ⟨r, e, he, rfl, rfl⟩⟩, rfl⟩)
  have h12 : IsDomain R ↔ IsDomain (RPlusE R E hE) := prove_claim_4_h12 R E hE
  have h13 : IsDomain R ↔ (O1E R E hE).IsPrime := by
    rw [← Ideal.Quotient.isDomain_iff_prime]
    exact hq1.symm.isDomain_iff
  have h24 : IsDomain (RPlusE R E hE) ↔ (O2E R E hE).IsPrime := by
    rw [← Ideal.Quotient.isDomain_iff_prime]
    exact hq2.symm.isDomain_iff
  have h15 : IsDomain R ↔ (IsReduced (RJoinE R E hE) ∧ (O1E R E hE).IsPrime ∧ (O2E R E hE).IsPrime) := by
    constructor
    · intro hdom
      have hdom2 : IsDomain (RPlusE R E hE) := h12.mp hdom
      have : IsDomain R := hdom
      have : IsDomain (RPlusE R E hE) := hdom2
      refine ⟨?_, h13.mp hdom, h24.mp hdom2⟩
      refine ⟨fun ⟨⟨a, b⟩, hab⟩ ⟨n, hn⟩ => ?_⟩
      have hn1 : a ^ n = 0 := congrArg (fun x => x.1.1) hn
      have hn2 : b ^ n = 0 := congrArg (fun x => x.1.2) hn
      apply Subtype.ext
      exact Prod.ext (IsReduced.eq_zero a ⟨n, hn1⟩) (IsReduced.eq_zero b ⟨n, hn2⟩)
    · rintro ⟨_, hp1, _⟩
      exact h13.mpr hp1
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_have 2 ↔ 4 := h24
  tfae_have 1 ↔ 5 := h15
  tfae_finish
theorem prove_claim_5 : claim_5 := by
  intro R _ E hE
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨x, ⟨y, r, e, he, hy⟩⟩
    simp only [Set.mem_preimage, Set.mem_range, SetLike.mem_coe]
    constructor
    · rintro ⟨a, ha⟩
      have h1 : a = x := congrArg Prod.fst ha
      subst h1
      have h2 : Ideal.Quotient.mk (EIdealInRPlusE R E hE) (ringToRPlusE R E hE a) =
          Ideal.Quotient.mk (EIdealInRPlusE R E hE) ⟨y, ⟨r, e, he, hy⟩⟩ :=
        congrArg Prod.snd ha
      rw [Ideal.Quotient.eq] at h2
      have hsub : algebraMap R (FractionRing R) a - y ∈ E := h2
      refine ⟨a, y - algebraMap R (FractionRing R) a, ?_, rfl, by ring⟩
      simpa using E.neg_mem hsub
    · rintro ⟨a, e', he', h1, h2⟩
      subst h1
      refine ⟨x, ?_⟩
      apply Prod.ext
      · rfl
      · change Ideal.Quotient.mk (EIdealInRPlusE R E hE) (ringToRPlusE R E hE x) =
          Ideal.Quotient.mk (EIdealInRPlusE R E hE) ⟨y, ⟨r, e, he, hy⟩⟩
        rw [Ideal.Quotient.eq]
        change algebraMap R (FractionRing R) x - y ∈ E
        dsimp only at h2
        rw [h2]
        simpa using E.neg_mem he'
  · ext ⟨⟨x, ⟨y, r, e, he, hy⟩⟩, ⟨a, e', he', h1, h2⟩⟩
    · rfl
    · change Ideal.Quotient.mk (EIdealInRPlusE R E hE) (ringToRPlusE R E hE x) =
        Ideal.Quotient.mk (EIdealInRPlusE R E hE) ⟨y, ⟨r, e, he, hy⟩⟩
      rw [Ideal.Quotient.eq]
      change algebraMap R (FractionRing R) x - y ∈ E
      dsimp only at h1 h2
      rw [h1, h2]
      simpa using E.neg_mem he'
  · intro A _ f g hfg
    have hmem : ∀ a : A, g a ∈ RJoinE R E hE := by
      intro a
      have ha : uMapE R E hE (f a) = vMapE R E hE (g a) := RingHom.congr_fun hfg a
      have h1 : f a = (g a).1 := congrArg Prod.fst ha
      have h2 : Ideal.Quotient.mk (EIdealInRPlusE R E hE) (ringToRPlusE R E hE (f a)) =
          Ideal.Quotient.mk (EIdealInRPlusE R E hE) (g a).2 :=
        congrArg Prod.snd ha
      rw [Ideal.Quotient.eq] at h2
      have hsub : algebraMap R (FractionRing R) (f a) - ((g a).2 : FractionRing R) ∈ E := h2
      refine ⟨f a, ((g a).2 : FractionRing R) - algebraMap R (FractionRing R) (f a), ?_, h1.symm, by ring⟩
      simpa using E.neg_mem hsub
    refine ⟨{
      toFun := fun a => ⟨g a, hmem a⟩
      map_one' := by apply Subtype.ext; exact g.map_one
      map_mul' := fun x y => by apply Subtype.ext; exact g.map_mul x y
      map_zero' := by apply Subtype.ext; exact g.map_zero
      map_add' := fun x y => by apply Subtype.ext; exact g.map_add x y
    }, ⟨?_, ?_⟩, ?_⟩
    · ext a
      have ha : uMapE R E hE (f a) = vMapE R E hE (g a) := RingHom.congr_fun hfg a
      exact (congrArg Prod.fst ha).symm
    · ext a <;> rfl
    · intro h' ⟨_, hu'⟩
      ext a
      exact congrArg Prod.fst (RingHom.congr_fun hu' a)
      exact congrArg (fun p => (p.2 : FractionRing R)) (RingHom.congr_fun hu' a)

/-- R + E viewed as an R-subalgebra of T(R) when E * E <= E. -/
def RPlusESubalgebra (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E) : Subalgebra R (FractionRing R) where
  carrier := (RPlusE R E hE).carrier
  mul_mem' := (RPlusE R E hE).mul_mem'
  add_mem' := (RPlusE R E hE).add_mem'
  algebraMap_mem' r := ⟨r, 0, E.zero_mem, by simp⟩

/-- The image of R x (R + E) inside T(R) x T(R). -/
def RProdRPlusEInTR (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E) : Subring (FractionRing R × FractionRing R) :=
  (algebraMap R (FractionRing R)).range.prod (RPlusE R E hE)

/-- The image of R Join E inside T(R) x T(R). -/
def RJoinEInTR (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E) : Subring (FractionRing R × FractionRing R) where
  carrier := {p : FractionRing R × FractionRing R |
    ∃ r : R, ∃ e ∈ E, p.1 = algebraMap R (FractionRing R) r ∧
      p.2 = algebraMap R (FractionRing R) r + e}
  mul_mem' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨r, e, he, rfl, rfl⟩ ⟨s, f, hf, rfl, rfl⟩
    refine ⟨r * s, r • f + s • e + e * f, ?_, ?_, ?_⟩
    · exact E.add_mem (E.add_mem (E.smul_mem r hf) (E.smul_mem s he)) (hE e he f hf)
    · simp only [Prod.fst_mul, map_mul]
    · simp only [Prod.snd_mul, map_mul, Algebra.smul_def]; ring
  one_mem' := ⟨1, 0, E.zero_mem, by simp, by simp⟩
  add_mem' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨r, e, he, rfl, rfl⟩ ⟨s, f, hf, rfl, rfl⟩
    refine ⟨r + s, e + f, E.add_mem he hf, by simp, by simp; ring⟩
  zero_mem' := ⟨0, 0, E.zero_mem, by simp, by simp⟩
  neg_mem' := by
    rintro ⟨a, b⟩ ⟨r, e, he, rfl, rfl⟩
    refine ⟨-r, -e, E.neg_mem he, by simp, by simp; ring⟩

/-- The image of R^Delta inside T(R) x T(R). -/
def RDiagEInTR (R : Type) [CommRing R] : Subring (FractionRing R × FractionRing R) where
  carrier := {p : FractionRing R × FractionRing R |
    ∃ r : R, p.1 = algebraMap R (FractionRing R) r ∧ p.2 = algebraMap R (FractionRing R) r}
  mul_mem' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨r, rfl, rfl⟩ ⟨s, rfl, rfl⟩
    exact ⟨r * s, by simp, by simp⟩
  one_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨r, rfl, rfl⟩ ⟨s, rfl, rfl⟩
    exact ⟨r + s, by simp, by simp⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  neg_mem' := by
    rintro ⟨a, b⟩ ⟨r, rfl, rfl⟩
    exact ⟨-r, by simp, by simp⟩



/-- Corollary 2.7 of arXiv:math/0605602v2. -/
def claim_6 : Prop :=
  ∀ (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E),
    Module.Finite (RJoinE R E hE) (R × RPlusE R E hE) ∧
    Algebra.IsIntegral (RJoinE R E hE) (R × RPlusE R E hE) ∧
    ringKrullDim (RJoinE R E hE) = ringKrullDim (R × RPlusE R E hE) ∧
    ringKrullDim (R × RPlusE R E hE) = max (ringKrullDim R) (ringKrullDim (RPlusE R E hE))

/-- Corollary 2.9 of arXiv:math/0605602v2. -/
def claim_7 : Prop :=
  ∀ (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E),
    List.TFAE [
      IsNoetherianRing R ∧ IsNoetherianRing (RPlusE R E hE),
      IsNoetherianRing (R × RPlusE R E hE),
      IsNoetherianRing (RJoinE R E hE)
    ]

/-- Corollary 2.11 of arXiv:math/0605602v2. -/
def claim_8 : Prop :=
  ∀ (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E),
    (∃ d ∈ nonZeroDivisors R, ∀ e ∈ E, ∃ r : R, d • e = algebraMap R (FractionRing R) r) →
    List.TFAE [
      IsNoetherianRing R,
      IsNoetherian R (RPlusESubalgebra R E hE),
      IsNoetherianRing (R × RPlusE R E hE),
      IsNoetherianRing (RJoinE R E hE)
    ]

/-- Corollary 2.12 of arXiv:math/0605602v2. -/
def claim_9 : Prop :=
  ∀ (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E),
    ((integralClosure (RJoinEInTR R E hE) (FractionRing R × FractionRing R)).toSubring =
      (integralClosure (RProdRPlusEInTR R E hE) (FractionRing R × FractionRing R)).toSubring ∧
     (integralClosure (RProdRPlusEInTR R E hE) (FractionRing R × FractionRing R)).toSubring =
      (integralClosure R (FractionRing R)).toSubring.prod
        (integralClosure (RPlusE R E hE) (FractionRing R)).toSubring ∧
     (Module.Finite R (RPlusESubalgebra R E hE) →
      (integralClosure (RDiagEInTR R) (FractionRing R × FractionRing R)).toSubring =
        (integralClosure R (FractionRing R)).toSubring.prod
          (integralClosure (RPlusE R E hE) (FractionRing R)).toSubring)) ∧
    ((∃ e ∈ ECapR R E, e ∈ nonZeroDivisors R) →
      IsFractionRing (RJoinEInTR R E hE) (FractionRing R × FractionRing R) ∧
      IsFractionRing (RProdRPlusEInTR R E hE) (FractionRing R × FractionRing R) ∧
      (completeIntegralClosure (RJoinEInTR R E hE) (FractionRing R × FractionRing R)).toSubring =
        (completeIntegralClosure (RProdRPlusEInTR R E hE) (FractionRing R × FractionRing R)).toSubring)

/-- Proposition 2.14 of arXiv:math/0605602v2. -/
def claim_10 : Prop :=
  ∀ (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E) (J : Ideal R),
    let J1 : Ideal (RJoinE R E hE) := Ideal.comap (vPrimeE R E hE) J
    let J2 : Ideal (RJoinE R E hE) :=
      Ideal.comap (uPrimeE R E hE) (Ideal.prod ⊤ (Ideal.map (ringToRPlusE R E hE) J))
    let J0 : Ideal (RJoinE R E hE) := Ideal.map (deltaE R E hE) J
    (J1 = Ideal.comap (uPrimeE R E hE) (Ideal.prod J ⊤) ∧
     J1 = Ideal.comap (uPrimeE R E hE) (Ideal.prod J (JPlusE R E hE J)) ∧
     (J1 : Set (RJoinE R E hE)) =
       {x : RJoinE R E hE | ∃ j ∈ J, ∃ e ∈ E,
         x.1.1 = j ∧ (x.1.2 : FractionRing R) = algebraMap R (FractionRing R) j + e}) ∧
    ((J0 : Set (RJoinE R E hE)) =
      {x : RJoinE R E hE | ∃ j ∈ J, ∃ α ∈ J • E,
        x.1.1 = j ∧ (x.1.2 : FractionRing R) = algebraMap R (FractionRing R) j + α}) ∧
    (J1 ⊓ J2 =
      Ideal.comap (uPrimeE R E hE) (Ideal.prod J (Ideal.map (ringToRPlusE R E hE) J))) ∧
    (J0 ≤ J1 ⊓ J2)

private lemma ringKrullDim_prod (R S : Type) [CommRing R] [CommRing S] :
    ringKrullDim (R × S) = max (ringKrullDim R) (ringKrullDim S) := by
  apply le_antisymm
  · rw [ringKrullDim, Order.krullDim]
    refine iSup_le fun l => ?_
    have hp0 : (l 0).asIdeal.IsPrime := (l 0).isPrime
    rcases (Ideal.ideal_prod_prime (l 0).asIdeal).mp hp0 with ⟨p, _, hp⟩ | ⟨q, _, hq⟩
    · have hmem : ∀ i : Fin (l.length + 1), ((0 : R), (1 : S)) ∈ (l i).asIdeal := by
        intro i
        have hle : (l 0).asIdeal ≤ (l i).asIdeal := l.monotone (Fin.zero_le i)
        apply hle
        rw [hp, Ideal.mem_prod]
        exact ⟨p.zero_mem, Submodule.mem_top⟩
      have hcomap : ∀ i : Fin (l.length + 1),
          ∃ pi : Ideal R, pi.IsPrime ∧ (l i).asIdeal = pi.prod ⊤ := by
        intro i
        rcases (Ideal.ideal_prod_prime (l i).asIdeal).mp (l i).isPrime with h | ⟨qi, hqi, hqi_eq⟩
        · exact h
        · exfalso
          have h1 : ((0 : R), (1 : S)) ∈ (⊤ : Ideal R).prod qi := by
            rw [← hqi_eq]; exact hmem i
          rw [Ideal.mem_prod] at h1
          exact hqi.ne_top (Ideal.eq_top_of_isUnit_mem qi h1.2 isUnit_one)
      have hstr : StrictMono (fun i : Fin (l.length + 1) =>
          (⟨(hcomap i).choose, (hcomap i).choose_spec.1⟩ : PrimeSpectrum R)) := by
        intro i j hij
        show (hcomap i).choose < (hcomap j).choose
        have hlt : (l i).asIdeal < (l j).asIdeal := l.strictMono hij
        rw [(hcomap i).choose_spec.2, (hcomap j).choose_spec.2] at hlt
        refine lt_of_le_of_ne ?_ ?_
        · intro r hr
          have := hlt.le (show (r, (0 : S)) ∈ (hcomap i).choose.prod ⊤ by simp [Ideal.mem_prod, hr])
          simpa [Ideal.mem_prod] using this
        · intro heq; rw [heq] at hlt; exact lt_irrefl _ hlt
      let l' : LTSeries (PrimeSpectrum R) :=
        { length := l.length
          toFun := fun i => ⟨(hcomap i).choose, (hcomap i).choose_spec.1⟩
          step := fun _ => hstr Fin.castSucc_lt_succ }
      calc (l.length : WithBot ℕ∞) = (l'.length : WithBot ℕ∞) := rfl
        _ ≤ ringKrullDim R := by
            rw [ringKrullDim, Order.krullDim]
            exact le_iSup (fun p : LTSeries (PrimeSpectrum R) => (p.length : WithBot ℕ∞)) l'
        _ ≤ max (ringKrullDim R) (ringKrullDim S) := le_max_left _ _
    · have hmem : ∀ i : Fin (l.length + 1), ((1 : R), (0 : S)) ∈ (l i).asIdeal := by
        intro i
        have hle : (l 0).asIdeal ≤ (l i).asIdeal := l.monotone (Fin.zero_le i)
        apply hle
        rw [hq, Ideal.mem_prod]
        exact ⟨Submodule.mem_top, q.zero_mem⟩
      have hcomap : ∀ i : Fin (l.length + 1),
          ∃ qi : Ideal S, qi.IsPrime ∧ (l i).asIdeal = (⊤ : Ideal R).prod qi := by
        intro i
        rcases (Ideal.ideal_prod_prime (l i).asIdeal).mp (l i).isPrime with ⟨pi, hpi, hpi_eq⟩ | h
        · exfalso
          have h1 : ((1 : R), (0 : S)) ∈ pi.prod ⊤ := by
            rw [← hpi_eq]; exact hmem i
          rw [Ideal.mem_prod] at h1
          exact hpi.ne_top (Ideal.eq_top_of_isUnit_mem pi h1.1 isUnit_one)
        · exact h
      have hstr : StrictMono (fun i : Fin (l.length + 1) =>
          (⟨(hcomap i).choose, (hcomap i).choose_spec.1⟩ : PrimeSpectrum S)) := by
        intro i j hij
        show (hcomap i).choose < (hcomap j).choose
        have hlt : (l i).asIdeal < (l j).asIdeal := l.strictMono hij
        rw [(hcomap i).choose_spec.2, (hcomap j).choose_spec.2] at hlt
        refine lt_of_le_of_ne ?_ ?_
        · intro s hs
          have := hlt.le (show ((0 : R), s) ∈ (⊤ : Ideal R).prod (hcomap i).choose by simp [Ideal.mem_prod, hs])
          simpa [Ideal.mem_prod] using this
        · intro heq; rw [heq] at hlt; exact lt_irrefl _ hlt
      let l' : LTSeries (PrimeSpectrum S) :=
        { length := l.length
          toFun := fun i => ⟨(hcomap i).choose, (hcomap i).choose_spec.1⟩
          step := fun _ => hstr Fin.castSucc_lt_succ }
      calc (l.length : WithBot ℕ∞) = (l'.length : WithBot ℕ∞) := rfl
        _ ≤ ringKrullDim S := by
            rw [ringKrullDim, Order.krullDim]
            exact le_iSup (fun p : LTSeries (PrimeSpectrum S) => (p.length : WithBot ℕ∞)) l'
        _ ≤ max (ringKrullDim R) (ringKrullDim S) := le_max_right _ _
  · refine max_le ?_ ?_
    · exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (RingHom.fst R S))
        (fun p q hpq => RingHom.strictMono_comap_of_surjective
          (fun r => ⟨(r, 0), rfl⟩) hpq)
    · exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (RingHom.snd R S))
        (fun p q hpq => RingHom.strictMono_comap_of_surjective
          (fun s => ⟨(0, s), rfl⟩) hpq)

private lemma RJoinE_finite_prod (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E) :
    Module.Finite (RJoinE R E hE) (R × RPlusE R E hE) := by
  classical
  rw [Module.finite_def]
  refine ⟨{((1 : R), (0 : RPlusE R E hE)), ((0 : R), (1 : RPlusE R E hE))}, ?_⟩
  rw [eq_top_iff]
  rintro ⟨x, ⟨y, r, e, he, hy⟩⟩ _
  have h1 : ((1 : R), (0 : RPlusE R E hE)) ∈
      Submodule.span (RJoinE R E hE) ({((1 : R), (0 : RPlusE R E hE)), ((0 : R), (1 : RPlusE R E hE))} : Finset _) :=
    Submodule.subset_span (by simp)
  have h2 : ((0 : R), (1 : RPlusE R E hE)) ∈
      Submodule.span (RJoinE R E hE) ({((1 : R), (0 : RPlusE R E hE)), ((0 : R), (1 : RPlusE R E hE))} : Finset _) :=
    Submodule.subset_span (by simp)
  let a₁ : RJoinE R E hE := deltaE R E hE x
  let a₂ : RJoinE R E hE := ⟨(r, ⟨y, ⟨r, e, he, hy⟩⟩), ⟨r, e, he, rfl, hy⟩⟩
  have hsum : a₁ • ((1 : R), (0 : RPlusE R E hE)) + a₂ • ((0 : R), (1 : RPlusE R E hE)) =
      (x, ⟨y, ⟨r, e, he, hy⟩⟩) := by
    apply Prod.ext
    · change x * 1 + r * 0 = x; ring
    · apply Subtype.ext
      change (algebraMap R (FractionRing R) x) * 0 + y * 1 = y; ring
  rw [← hsum]
  exact Submodule.add_mem _ (Submodule.smul_mem _ a₁ h1) (Submodule.smul_mem _ a₂ h2)

theorem prove_claim_6 : claim_6 := by
  intro R _ E hE
  have hfin : Module.Finite (RJoinE R E hE) (R × RPlusE R E hE) := RJoinE_finite_prod R E hE
  have hint : Algebra.IsIntegral (RJoinE R E hE) (R × RPlusE R E hE) :=
    Algebra.IsIntegral.of_finite (RJoinE R E hE) (R × RPlusE R E hE)
  refine ⟨hfin, hint, ?_, ringKrullDim_prod R (RPlusE R E hE)⟩
  apply le_antisymm
  · rw [ringKrullDim, Order.krullDim]
    refine iSup_le fun l => ?_
    have hgu : Algebra.HasGoingUp (RJoinE R E hE) (R × RPlusE R E hE) :=
      Algebra.HasGoingUp.of_isIntegral
    have hprime0 : (l.head).asIdeal.IsPrime := (l.head).isPrime
    have hbot : Ideal.under (RJoinE R E hE) (⊥ : Ideal (R × RPlusE R E hE)) ≤ (l.head).asIdeal := by
      intro x hx
      have hx0 : (x : R × RPlusE R E hE) = 0 := hx
      have : x = 0 := Subtype.ext hx0
      rw [this]; exact (l.head).asIdeal.zero_mem
    obtain ⟨P, -, hPprime, hPlies⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral (l.head).asIdeal (⊥ : Ideal (R × RPlusE R E hE)) hbot
    have hlo : P.LiesOver (l.head).asIdeal := ⟨hPlies.symm⟩
    obtain ⟨L, hLlen, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    calc (l.length : WithBot ℕ∞) = (L.length : WithBot ℕ∞) := by rw [hLlen]
      _ ≤ ringKrullDim (R × RPlusE R E hE) := by
          rw [ringKrullDim, Order.krullDim]
          exact le_iSup (fun p : LTSeries (PrimeSpectrum (R × RPlusE R E hE)) => (p.length : WithBot ℕ∞)) L
  · exact Order.krullDim_le_of_strictMono
      (PrimeSpectrum.comap (algebraMap (RJoinE R E hE) (R × RPlusE R E hE)))
      (fun p q hpq => by
        have : p.asIdeal.IsPrime := p.isPrime
        exact Ideal.IsIntegral.under_lt_under hpq)

theorem prove_claim_7 : claim_7 := by
  intro R _ E hE
  have h12 : (IsNoetherianRing R ∧ IsNoetherianRing (RPlusE R E hE)) ↔
      IsNoetherianRing (R × RPlusE R E hE) := by
    constructor
    · rintro ⟨hR, hRE⟩
      exact instIsNoetherianRingProd
    · intro hP
      exact ⟨isNoetherianRing_of_surjective (R × RPlusE R E hE) R (RingHom.fst _ _) (fun r => ⟨(r, 0), rfl⟩),
        isNoetherianRing_of_surjective (R × RPlusE R E hE) (RPlusE R E hE) (RingHom.snd _ _) (fun s => ⟨(0, s), rfl⟩)⟩
  have h31 : IsNoetherianRing (RJoinE R E hE) → (IsNoetherianRing R ∧ IsNoetherianRing (RPlusE R E hE)) := by
    intro hJ
    refine ⟨isNoetherianRing_of_surjective (RJoinE R E hE) R (vPrimeE R E hE)
        (fun r => ⟨deltaE R E hE r, rfl⟩),
      isNoetherianRing_of_surjective (RJoinE R E hE) (RPlusE R E hE) (pi2JoinE R E hE) ?_⟩
    rintro ⟨z, r, e, he, rfl⟩
    exact ⟨⟨(r, ⟨algebraMap R (FractionRing R) r + e, ⟨r, e, he, rfl⟩⟩), ⟨r, e, he, rfl, rfl⟩⟩, rfl⟩
  have h13 : (IsNoetherianRing R ∧ IsNoetherianRing (RPlusE R E hE)) → IsNoetherianRing (RJoinE R E hE) := by
    rintro ⟨hR, hRE⟩
    rw [isNoetherianRing_iff, isNoetherian_iff_submodule_quotient (O1E R E hE)]
    constructor
    · rw [isNoetherian_iff]
      have hwf : WellFounded (fun a b : Ideal (RPlusE R E hE) => b < a) :=
        isNoetherian_iff.mp (isNoetherianRing_iff.mp hRE)
      let emb : Submodule (RJoinE R E hE) (O1E R E hE) → Ideal (RPlusE R E hE) := fun N =>
        { carrier := {y : RPlusE R E hE |
            ∃ x : O1E R E hE, x ∈ N ∧ x.1.1.2 = y}
          add_mem' := by
            rintro y₁ y₂ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
            exact ⟨x₁ + x₂, N.add_mem hx₁ hx₂, rfl⟩
          zero_mem' := ⟨0, N.zero_mem, rfl⟩
          smul_mem' := by
            rintro ⟨z, r, e, he, rfl⟩ y ⟨x, hx, rfl⟩
            let w : RJoinE R E hE :=
              ⟨(r, ⟨algebraMap R (FractionRing R) r + e, ⟨r, e, he, rfl⟩⟩), ⟨r, e, he, rfl, rfl⟩⟩
            exact ⟨w • x, N.smul_mem w hx, rfl⟩ }
      have hemb_strict : ∀ ⦃N₁ N₂ : Submodule (RJoinE R E hE) (O1E R E hE)⦄,
          N₁ < N₂ → emb N₁ < emb N₂ := by
        intro N₁ N₂ hlt
        refine lt_of_le_of_ne ?_ ?_
        · rintro y ⟨x, hx, rfl⟩; exact ⟨x, hlt.le hx, rfl⟩
        · intro heq
          apply hlt.ne
          apply le_antisymm hlt.le
          intro x hx
          have hy : x.1.1.2 ∈ emb N₂ := ⟨x, hx, rfl⟩
          rw [← heq] at hy
          rcases hy with ⟨x', hx', hx'eq⟩
          have hxx' : x' = x := by
            apply Subtype.ext
            apply Subtype.ext
            apply Prod.ext
            · exact x'.2.trans x.2.symm
            · exact hx'eq
          rw [← hxx']; exact hx'
      exact Subrelation.wf (fun {a b} h => hemb_strict h) (InvImage.wf emb hwf)
    · let hq : (RJoinE R E hE ⧸ O1E R E hE) ≃+* R :=
        RingHom.quotientKerEquivOfSurjective (fun r => ⟨deltaE R E hE r, rfl⟩)
      rw [isNoetherian_iff]
      have hwfR : WellFounded (fun a b : Ideal R => b < a) :=
        isNoetherian_iff.mp (isNoetherianRing_iff.mp hR)
      let emb : Submodule (RJoinE R E hE) (RJoinE R E hE ⧸ O1E R E hE) → Ideal R := fun N =>
        { carrier := {r : R | hq.symm r ∈ N}
          add_mem' := by
            intro a b ha hb
            show hq.symm (a + b) ∈ N
            rw [map_add]; exact N.add_mem ha hb
          zero_mem' := by show hq.symm 0 ∈ N; rw [map_zero]; exact N.zero_mem
          smul_mem' := by
            intro r a ha
            show hq.symm (r * a) ∈ N
            rw [map_mul]
            have : hq.symm r = Ideal.Quotient.mk (O1E R E hE) (deltaE R E hE r) := by
              apply hq.injective
              rw [hq.apply_symm_apply]
              exact (RingHom.quotientKerEquivOfSurjective_apply_mk (f := vPrimeE R E hE)
                (fun r => ⟨deltaE R E hE r, rfl⟩) (deltaE R E hE r)).symm
            rw [this]
            exact N.smul_mem (deltaE R E hE r) ha }
      have hemb_strict : ∀ ⦃N₁ N₂ : Submodule (RJoinE R E hE) (RJoinE R E hE ⧸ O1E R E hE)⦄,
          N₁ < N₂ → emb N₁ < emb N₂ := by
        intro N₁ N₂ hlt
        refine lt_of_le_of_ne ?_ ?_
        · intro r hr; exact hlt.le hr
        · intro heq
          apply hlt.ne
          apply le_antisymm hlt.le
          intro x hx
          have hmem : hq x ∈ emb N₂ := by
            show hq.symm (hq x) ∈ N₂; simpa using hx
          rw [← heq] at hmem
          simpa [emb] using hmem
      exact Subrelation.wf (fun {a b} h => hemb_strict h) (InvImage.wf emb hwfR)
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := ⟨h13, h31⟩
  tfae_finish

theorem prove_claim_8 : claim_8 := by
  intro R _ E hE ⟨d, hd, hdE⟩
  have h12 : IsNoetherianRing R → IsNoetherian R (RPlusESubalgebra R E hE) := by
    intro hR
    have hEnoeth : IsNoetherian R E := by
      let f : E →ₗ[R] R :=
        { toFun := fun e => (hdE e.1 e.2).choose
          map_add' := fun e₁ e₂ => by
            apply IsFractionRing.injective R (FractionRing R)
            rw [map_add, ← (hdE e₁.1 e₁.2).choose_spec, ← (hdE e₂.1 e₂.2).choose_spec,
              ← (hdE (e₁ + e₂).1 (e₁ + e₂).2).choose_spec]
            exact smul_add d e₁.1 e₂.1
          map_smul' := fun r e => by
            apply IsFractionRing.injective R (FractionRing R)
            rw [RingHom.id_apply, smul_eq_mul, map_mul, ← (hdE e.1 e.2).choose_spec,
              ← (hdE (r • e).1 (r • e).2).choose_spec]
            change d • (r • e.1) = algebraMap R (FractionRing R) r * (d • e.1)
            rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]; ring }
      have hfinj : Function.Injective f := by
        intro e₁ e₂ hfeq
        apply Subtype.ext
        have h1 : d • e₁.1 = d • e₂.1 := by
          have hfeq' : (hdE e₁.1 e₁.2).choose = (hdE e₂.1 e₂.2).choose := hfeq
          rw [(hdE e₁.1 e₁.2).choose_spec, (hdE e₂.1 e₂.2).choose_spec, hfeq']
        have h2 : algebraMap R (FractionRing R) d * e₁.1 = algebraMap R (FractionRing R) d * e₂.1 := by
          simpa [Algebra.smul_def] using h1
        have hu : IsUnit (algebraMap R (FractionRing R) d) :=
          IsLocalization.map_units (FractionRing R) ⟨d, hd⟩
        exact hu.mul_left_cancel h2
      exact isNoetherian_of_injective f hfinj
    let g : R × E →ₗ[R] RPlusESubalgebra R E hE :=
      { toFun := fun p => ⟨algebraMap R (FractionRing R) p.1 + p.2.1, ⟨p.1, p.2.1, p.2.2, rfl⟩⟩
        map_add' := fun p₁ p₂ => by
          apply Subtype.ext
          change algebraMap R (FractionRing R) (p₁.1 + p₂.1) + (p₁.2.1 + p₂.2.1) =
            (algebraMap R (FractionRing R) p₁.1 + p₁.2.1) + (algebraMap R (FractionRing R) p₂.1 + p₂.2.1)
          rw [map_add]; ring
        map_smul' := fun r p => by
          apply Subtype.ext
          change algebraMap R (FractionRing R) (r * p.1) + r • p.2.1 =
            r • (algebraMap R (FractionRing R) p.1 + p.2.1)
          simp only [map_mul, Algebra.smul_def]; ring }
    have hgsurj : Function.Surjective g := by
      rintro ⟨z, r, e, he, rfl⟩
      exact ⟨(r, ⟨e, he⟩), rfl⟩
    have : IsNoetherian R (R × E) := inferInstance
    exact isNoetherian_of_surjective (M := R × E) g (LinearMap.range_eq_top.mpr hgsurj)
  have h21 : IsNoetherian R (RPlusESubalgebra R E hE) → IsNoetherianRing R := by
    intro hRE
    rw [isNoetherianRing_iff]
    let f : R →ₗ[R] RPlusESubalgebra R E hE := Algebra.linearMap R (RPlusESubalgebra R E hE)
    have hfinj : Function.Injective f := by
      intro r₁ r₂ h
      exact IsFractionRing.injective R (FractionRing R) (congrArg Subtype.val h)
    exact isNoetherian_of_injective f hfinj
  have h23 : IsNoetherian R (RPlusESubalgebra R E hE) → IsNoetherianRing (R × RPlusE R E hE) := by
    intro hRE
    have hR : IsNoetherianRing R := h21 hRE
    have hREring : IsNoetherianRing (RPlusE R E hE) := by
      rw [isNoetherianRing_iff, isNoetherian_iff]
      have hwf : WellFounded (fun a b : Submodule R (RPlusESubalgebra R E hE) => b < a) :=
        isNoetherian_iff.mp hRE
      let emb : Ideal (RPlusE R E hE) → Submodule R (RPlusESubalgebra R E hE) := fun I =>
        { carrier := {x : RPlusESubalgebra R E hE | (⟨x.1, x.2⟩ : RPlusE R E hE) ∈ I}
          add_mem' := fun ha hb => I.add_mem ha hb
          zero_mem' := I.zero_mem
          smul_mem' := fun r x hx => by
            show (⟨r • x.1, _⟩ : RPlusE R E hE) ∈ I
            have heq : (⟨r • x.1, (RPlusESubalgebra R E hE).smul_mem x.2 r⟩ : RPlusE R E hE) =
                ringToRPlusE R E hE r * ⟨x.1, x.2⟩ := by
              apply Subtype.ext; simp [ringToRPlusE, Algebra.smul_def]
            rw [heq]
            exact I.mul_mem_left _ hx }
      have hstrict : ∀ ⦃I J : Ideal (RPlusE R E hE)⦄, I < J → emb I < emb J := by
        intro I J hlt
        refine lt_of_le_of_ne (fun x hx => hlt.le hx) fun heq => hlt.ne (le_antisymm hlt.le ?_)
        intro x hx
        have : (⟨x.1, x.2⟩ : RPlusESubalgebra R E hE) ∈ emb J := hx
        rw [← heq] at this
        exact this
      exact Subrelation.wf (fun {a b} h => hstrict h) (InvImage.wf emb hwf)
    exact instIsNoetherianRingProd
  have h31 : IsNoetherianRing (R × RPlusE R E hE) → IsNoetherianRing R := by
    intro hP
    exact isNoetherianRing_of_surjective (R × RPlusE R E hE) R (RingHom.fst _ _) (fun r => ⟨(r, 0), rfl⟩)
  have h34 : IsNoetherianRing (R × RPlusE R E hE) ↔ IsNoetherianRing (RJoinE R E hE) :=
    (prove_claim_7 R E hE).out 2 3
  tfae_have 1 ↔ 2 := ⟨h12, h21⟩
  tfae_have 2 → 3 := h23
  tfae_have 3 → 1 := h31
  tfae_have 3 ↔ 4 := h34
  tfae_finish

private lemma isIntegral_subring_prod_iff {A B : Type} [CommRing A] [CommRing B]
    (S : Subring A) (T : Subring B) (x : A) (y : B) :
    IsIntegral (S.prod T) (x, y) ↔ IsIntegral S x ∧ IsIntegral T y := by
  let fstS : S.prod T →+* S :=
    { toFun := fun p => ⟨p.1.1, p.2.1⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let sndT : S.prod T →+* T :=
    { toFun := fun p => ⟨p.1.2, p.2.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  constructor
  · rintro ⟨p, hpMon, hpEval⟩
    constructor
    · refine ⟨p.map fstS, hpMon.map fstS, ?_⟩
      have h : (Polynomial.eval₂ (algebraMap (S.prod T) (A × B)) (x, y) p).1 = 0 :=
        congrArg Prod.fst hpEval
      rw [Polynomial.eval₂_map]
      have hcomp : (RingHom.fst A B).comp (algebraMap (S.prod T) (A × B)) =
          (algebraMap S A).comp fstS := by ext; rfl
      rw [show x = RingHom.fst A B (x, y) from rfl, ← hcomp, ← Polynomial.hom_eval₂]
      exact h
    · refine ⟨p.map sndT, hpMon.map sndT, ?_⟩
      have h : (Polynomial.eval₂ (algebraMap (S.prod T) (A × B)) (x, y) p).2 = 0 :=
        congrArg Prod.snd hpEval
      rw [Polynomial.eval₂_map]
      have hcomp : (RingHom.snd A B).comp (algebraMap (S.prod T) (A × B)) =
          (algebraMap T B).comp sndT := by ext; rfl
      rw [show y = RingHom.snd A B (x, y) from rfl, ← hcomp, ← Polynomial.hom_eval₂]
      exact h
  · rintro ⟨⟨p, hpMon, hpEval⟩, ⟨q, hqMon, hqEval⟩⟩
    let P : Polynomial S := p * Polynomial.X ^ q.natDegree
    let Q : Polynomial T := q * Polynomial.X ^ p.natDegree
    have hPMon : P.Monic := hpMon.mul (Polynomial.monic_X_pow _)
    have hQMon : Q.Monic := hqMon.mul (Polynomial.monic_X_pow _)
    let d := p.natDegree + q.natDegree
    have hP0_gt : ∀ k > d, P.coeff k = 0 := by
      intro k hk
      have hle : P.natDegree ≤ d := by
        calc P.natDegree ≤ p.natDegree + (Polynomial.X ^ q.natDegree : Polynomial S).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ p.natDegree + q.natDegree := Nat.add_le_add_left (Polynomial.natDegree_X_pow_le _) _
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hle hk)
    have hQ0_gt : ∀ k > d, Q.coeff k = 0 := by
      intro k hk
      have hle : Q.natDegree ≤ d := by
        calc Q.natDegree ≤ q.natDegree + (Polynomial.X ^ p.natDegree : Polynomial T).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ q.natDegree + p.natDegree := Nat.add_le_add_left (Polynomial.natDegree_X_pow_le _) _
          _ = d := Nat.add_comm _ _
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hle hk)
    have hP1 : P.coeff d = 1 := by
      simpa [P, d, Polynomial.coeff_mul_X_pow] using hpMon.coeff_natDegree
    have hQ1 : Q.coeff d = 1 := by
      have hc : Q.coeff (q.natDegree + p.natDegree) = q.coeff q.natDegree :=
        Polynomial.coeff_mul_X_pow q p.natDegree q.natDegree
      rw [show d = q.natDegree + p.natDegree from add_comm _ _, hc]
      exact hqMon.coeff_natDegree
    let r : Polynomial (S.prod T) :=
      ∑ i ∈ Finset.range (d + 1),
        Polynomial.C (⟨((P.coeff i : A), (Q.coeff i : B)), ⟨(P.coeff i).2, (Q.coeff i).2⟩⟩ : S.prod T) *
          Polynomial.X ^ i
    have hr_coeff : ∀ k : ℕ, r.coeff k =
        ⟨((P.coeff k : A), (Q.coeff k : B)), ⟨(P.coeff k).2, (Q.coeff k).2⟩⟩ := by
      intro k
      by_cases hk : k ≤ d
      · simp [r, Finset.mem_range.mpr (Nat.lt_succ_of_le hk)]
      · push Not at hk
        have hP0 : P.coeff k = 0 := hP0_gt k hk
        have hQ0 : Q.coeff k = 0 := hQ0_gt k hk
        have hnot : k ∉ Finset.range (d + 1) := by simp; omega
        simp [r, hnot, hP0, hQ0]; rfl
    have hr_fst : r.map fstS = P := by
      ext k; simp [Polynomial.coeff_map, hr_coeff, fstS]
    have hr_snd : r.map sndT = Q := by
      ext k; simp [Polynomial.coeff_map, hr_coeff, sndT]
    have hr_mon : r.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff]
      have hdeg_le : r.natDegree ≤ d := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
        rw [hr_coeff]
        have hP0 : P.coeff k = 0 := hP0_gt k hk
        have hQ0 : Q.coeff k = 0 := hQ0_gt k hk
        apply Subtype.ext; exact Prod.ext (congrArg Subtype.val hP0) (congrArg Subtype.val hQ0)
      have hcoeff_d : r.coeff d = 1 := by
        rw [hr_coeff]
        apply Subtype.ext; exact Prod.ext (congrArg Subtype.val hP1) (congrArg Subtype.val hQ1)
      by_cases htriv : (1 : S.prod T) = 0
      · have : Subsingleton (S.prod T) := subsingleton_of_zero_eq_one htriv.symm
        exact Subsingleton.elim _ _
      · have hdeg : r.natDegree = d :=
          le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_d]; exact htriv))
        rw [hdeg, hcoeff_d]
    refine ⟨r, hr_mon, ?_⟩
    apply Prod.ext
    · have hcomp : (RingHom.fst A B).comp (algebraMap (S.prod T) (A × B)) =
          (algebraMap S A).comp fstS := by ext; rfl
      change (Polynomial.eval₂ (algebraMap (S.prod T) (A × B)) (x, y) r).1 = 0
      rw [show (Polynomial.eval₂ (algebraMap (S.prod T) (A × B)) (x, y) r).1 =
          RingHom.fst A B (Polynomial.eval₂ (algebraMap (S.prod T) (A × B)) (x, y) r) from rfl,
        Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map, hr_fst]
      change Polynomial.aeval x P = 0
      simp [P, Polynomial.aeval_def, hpEval]
    · have hcomp : (RingHom.snd A B).comp (algebraMap (S.prod T) (A × B)) =
          (algebraMap T B).comp sndT := by ext; rfl
      change (Polynomial.eval₂ (algebraMap (S.prod T) (A × B)) (x, y) r).2 = 0
      rw [show (Polynomial.eval₂ (algebraMap (S.prod T) (A × B)) (x, y) r).2 =
          RingHom.snd A B (Polynomial.eval₂ (algebraMap (S.prod T) (A × B)) (x, y) r) from rfl,
        Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map, hr_snd]
      change Polynomial.aeval y Q = 0
      simp [Q, Polynomial.aeval_def, hqEval]

private lemma isIntegral_subring_mono {A : Type} [CommRing A] {S T : Subring A} (hST : S ≤ T)
    (hInt : ∀ t : T, IsIntegral S (t : A)) (x : A) :
    IsIntegral S x ↔ IsIntegral T x := by
  constructor
  · intro hx
    let f : S →+* T := Subring.inclusion hST
    rcases hx with ⟨p, hpMon, hpEval⟩
    refine ⟨p.map f, hpMon.map f, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpEval
  · intro hx
    let : Algebra S T := (Subring.inclusion hST).toAlgebra
    have : IsScalarTower S T A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hAlg : Algebra.IsIntegral S T := by
      rw [Algebra.isIntegral_def]
      intro t
      rcases hInt t with ⟨p, hpMon, hpEval⟩
      refine ⟨p, hpMon, ?_⟩
      apply Subtype.ext
      change (algebraMap T A) (Polynomial.aeval t p) = 0
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
      exact hpEval
    exact isIntegral_trans (A := T) x hx

theorem prove_claim_9 : claim_9 := by
  intro R _ E hE
  have hle_JP : RJoinEInTR R E hE ≤ RProdRPlusEInTR R E hE := by
    rintro ⟨a, b⟩ ⟨r, e, he, rfl, rfl⟩
    exact ⟨⟨r, rfl⟩, ⟨r, e, he, rfl⟩⟩
  have hInt_JP : ∀ t : RProdRPlusEInTR R E hE, IsIntegral (RJoinEInTR R E hE) (t : FractionRing R × FractionRing R) := by
    rintro ⟨⟨a, b⟩, ⟨r₁, hr₁⟩, ⟨r₂, e, he, hr₂⟩⟩
    dsimp only at hr₁ hr₂
    let u₁ : RJoinEInTR R E hE := ⟨(algebraMap R (FractionRing R) r₁, algebraMap R (FractionRing R) r₁), ⟨r₁, 0, E.zero_mem, rfl, by simp⟩⟩
    let u₂ : RJoinEInTR R E hE := ⟨(algebraMap R (FractionRing R) r₂, algebraMap R (FractionRing R) r₂ + e), ⟨r₂, e, he, rfl, rfl⟩⟩
    refine ⟨(Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂),
      (Polynomial.monic_X_sub_C u₁).mul (Polynomial.monic_X_sub_C u₂), ?_⟩
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
    apply Prod.ext
    · change (a - algebraMap R (FractionRing R) r₁) * _ = 0
      rw [hr₁]; ring
    · change _ * (b - (algebraMap R (FractionRing R) r₂ + e)) = 0
      rw [hr₂]; ring
  have h_ic_JP : (integralClosure (RJoinEInTR R E hE) (FractionRing R × FractionRing R)).toSubring =
      (integralClosure (RProdRPlusEInTR R E hE) (FractionRing R × FractionRing R)).toSubring := by
    ext x
    exact isIntegral_subring_mono hle_JP hInt_JP x
  have h_ic_P : (integralClosure (RProdRPlusEInTR R E hE) (FractionRing R × FractionRing R)).toSubring =
      (integralClosure R (FractionRing R)).toSubring.prod
        (integralClosure (RPlusE R E hE) (FractionRing R)).toSubring := by
    ext ⟨x, y⟩
    change IsIntegral (RProdRPlusEInTR R E hE) (x, y) ↔
      IsIntegral R x ∧ IsIntegral (RPlusE R E hE) y
    rw [RProdRPlusEInTR, isIntegral_subring_prod_iff]
    constructor
    · rintro ⟨hx, hy⟩
      refine ⟨?_, hy⟩
      rcases hx with ⟨p, hpMon, hpEval⟩
      let eR : R ≃+* (algebraMap R (FractionRing R)).range :=
        RingEquiv.ofBijective (algebraMap R (FractionRing R)).rangeRestrict
          ⟨fun a b h => IsFractionRing.injective R (FractionRing R) (congrArg Subtype.val h),
           fun ⟨_, r, hr⟩ => ⟨r, Subtype.ext hr⟩⟩
      refine ⟨p.map eR.symm.toRingHom, hpMon.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap R (FractionRing R)).comp eR.symm.toRingHom =
          algebraMap ((algebraMap R (FractionRing R)).range) (FractionRing R) := by
        ext ⟨_, r, rfl⟩
        have : eR.symm ⟨algebraMap R (FractionRing R) r, ⟨r, rfl⟩⟩ = r := eR.symm_apply_apply r
        change algebraMap R (FractionRing R) (eR.symm _) = _
        rw [this]; rfl
      rw [hcomp]
      exact hpEval
    · rintro ⟨⟨p, hpMon, hpEval⟩, hy⟩
      refine ⟨?_, hy⟩
      refine ⟨p.map (algebraMap R (FractionRing R)).rangeRestrict, hpMon.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hpEval
  constructor
  · refine ⟨h_ic_JP, h_ic_P, ?_⟩
    intro hfin
    have hle_DP : RDiagEInTR R ≤ RProdRPlusEInTR R E hE := by
      rintro ⟨a, b⟩ ⟨r, rfl, rfl⟩
      exact ⟨⟨r, rfl⟩, ⟨r, 0, E.zero_mem, by simp⟩⟩
    have hInt_DP : ∀ t : RProdRPlusEInTR R E hE,
        IsIntegral (RDiagEInTR R) (t : FractionRing R × FractionRing R) := by
      rintro ⟨⟨a, b⟩, ⟨r₁, hr₁⟩, hb⟩
      dsimp only at hr₁
      have hint_b : IsIntegral R b := by
        have hAlg : Algebra.IsIntegral R (RPlusESubalgebra R E hE) :=
          Algebra.IsIntegral.of_finite R (RPlusESubalgebra R E hE)
        have hbi : IsIntegral R (⟨b, hb⟩ : RPlusESubalgebra R E hE) := hAlg.isIntegral _
        rcases hbi with ⟨q, hqMon, hqEval⟩
        refine ⟨q, hqMon, ?_⟩
        have := congrArg Subtype.val hqEval
        change (RPlusESubalgebra R E hE).val.toRingHom (Polynomial.eval₂ (algebraMap R (RPlusESubalgebra R E hE)) ⟨b, hb⟩ q) = 0 at this
        rw [Polynomial.hom_eval₂] at this
        exact this
      rcases hint_b with ⟨q, hqMon, hqEval⟩
      let diagHom : R →+* RDiagEInTR R :=
        { toFun := fun r => ⟨(algebraMap R (FractionRing R) r, algebraMap R (FractionRing R) r), ⟨r, rfl, rfl⟩⟩
          map_one' := by apply Subtype.ext; simp
          map_mul' := fun x y => by apply Subtype.ext; simp
          map_zero' := by apply Subtype.ext; simp
          map_add' := fun x y => by apply Subtype.ext; simp }
      refine ⟨(Polynomial.X - Polynomial.C (diagHom r₁)) * q.map diagHom,
        (Polynomial.monic_X_sub_C _).mul (hqMon.map diagHom), ?_⟩
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
      apply Prod.ext
      · change (a - algebraMap R (FractionRing R) r₁) * _ = 0
        rw [hr₁]; ring
      · change _ * (Polynomial.eval₂ (algebraMap (RDiagEInTR R) (FractionRing R × FractionRing R)) (a, b) (q.map diagHom)).2 = 0
        have hq0 : (Polynomial.eval₂ (algebraMap (RDiagEInTR R) (FractionRing R × FractionRing R)) (a, b) (q.map diagHom)).2 = 0 := by
          rw [Polynomial.eval₂_map]
          have hcomp : (RingHom.snd (FractionRing R) (FractionRing R)).comp
              ((algebraMap (RDiagEInTR R) (FractionRing R × FractionRing R)).comp diagHom) =
              algebraMap R (FractionRing R) := by ext r; rfl
          change RingHom.snd _ _ (Polynomial.eval₂ _ _ q) = 0
          rw [Polynomial.hom_eval₂, hcomp]
          exact hqEval
        rw [hq0]; ring
    rw [← h_ic_P]
    ext x
    exact isIntegral_subring_mono hle_DP hInt_DP x
  · rintro ⟨e, heE, heReg⟩
    have heUnit : IsUnit (algebraMap R (FractionRing R) e) :=
      IsLocalization.map_units (FractionRing R) ⟨e, heReg⟩
    have hcond : ∀ p ∈ RProdRPlusEInTR R E hE,
        (algebraMap R (FractionRing R) e, algebraMap R (FractionRing R) e) * p ∈ RJoinEInTR R E hE := by
      rintro ⟨a, b⟩ ⟨⟨r₁, rfl⟩, ⟨r₂, f, hf, rfl⟩⟩
      refine ⟨e * r₁, (r₂ - r₁) • algebraMap R (FractionRing R) e + e • f, ?_, ?_, ?_⟩
      · exact E.add_mem (E.smul_mem (r₂ - r₁) heE) (E.smul_mem e hf)
      · simp [map_mul]
      · simp only [Prod.snd_mul, map_mul, Algebra.smul_def, map_sub]; ring
    have heMem : (algebraMap R (FractionRing R) e, algebraMap R (FractionRing R) e) ∈ RJoinEInTR R E hE :=
      ⟨e, 0, E.zero_mem, rfl, by simp⟩
    have hreg_to_unit_P : ∀ y : nonZeroDivisors (RProdRPlusEInTR R E hE),
        IsUnit ((y : FractionRing R × FractionRing R)) := by
      rintro ⟨⟨⟨a, b⟩, ⟨r₁, hr₁_eq⟩, ⟨r₂, f, hf, hr₂_eq⟩⟩, hy⟩
      dsimp only at hr₁_eq hr₂_eq
      have hr₁ : r₁ ∈ nonZeroDivisors R := by
        rw [mem_nonZeroDivisors_iff_right]
        intro c hc
        have hc' : (⟨(algebraMap R (FractionRing R) c, 0), ⟨⟨c, rfl⟩, ⟨0, 0, E.zero_mem, by simp⟩⟩⟩ :
            RProdRPlusEInTR R E hE) *
            ⟨(a, b), ⟨⟨r₁, hr₁_eq⟩, ⟨r₂, f, hf, hr₂_eq⟩⟩⟩ = 0 := by
          apply Subtype.ext; apply Prod.ext
          · change algebraMap R (FractionRing R) c * a = 0
            rw [← hr₁_eq, ← map_mul, hc, map_zero]
          · change 0 * b = 0; ring
        have h0 := (mem_nonZeroDivisors_iff_right.mp hy) _ hc'
        exact IsFractionRing.injective R (FractionRing R) (by simpa using congrArg (fun p => p.1.1) h0)
      have hb_unit : IsUnit b := by
        obtain ⟨⟨num, den⟩, hsec⟩ := IsLocalization.surj (nonZeroDivisors R) b
        have hnum_reg : num ∈ nonZeroDivisors R := by
          rw [mem_nonZeroDivisors_iff_right]
          intro c hc
          have hmul0 : algebraMap R (FractionRing R) c * b = 0 := by
            have hdu : IsUnit (algebraMap R (FractionRing R) den.1) :=
              IsLocalization.map_units (FractionRing R) den
            apply hdu.mul_right_cancel
            calc algebraMap R (FractionRing R) c * b * algebraMap R (FractionRing R) den.1
                = algebraMap R (FractionRing R) c * (b * algebraMap R (FractionRing R) den.1) := by ring
              _ = algebraMap R (FractionRing R) c * algebraMap R (FractionRing R) num := by rw [hsec]
              _ = algebraMap R (FractionRing R) (c * num) := (map_mul _ _ _).symm
              _ = 0 := by rw [hc, map_zero]
              _ = 0 * algebraMap R (FractionRing R) den.1 := by ring
          have hc' : (⟨(0, algebraMap R (FractionRing R) c),
              ⟨⟨0, by simp⟩, ⟨c, 0, E.zero_mem, by simp⟩⟩⟩ : RProdRPlusEInTR R E hE) *
              ⟨(a, b), ⟨⟨r₁, hr₁_eq⟩, ⟨r₂, f, hf, hr₂_eq⟩⟩⟩ = 0 := by
            apply Subtype.ext; apply Prod.ext
            · change 0 * a = 0; ring
            · exact hmul0
          have h0 := (mem_nonZeroDivisors_iff_right.mp hy) _ hc'
          exact IsFractionRing.injective R (FractionRing R) (by simpa using congrArg (fun p => p.1.2) h0)
        have hnum_u : IsUnit (algebraMap R (FractionRing R) num) :=
          IsLocalization.map_units (FractionRing R) ⟨num, hnum_reg⟩
        have hden_u : IsUnit (algebraMap R (FractionRing R) den.1) :=
          IsLocalization.map_units (FractionRing R) den
        rcases hden_u with ⟨u, hu⟩
        have heq : b = algebraMap R (FractionRing R) num * ↑u⁻¹ := by
          apply u.isUnit.mul_right_cancel
          rw [hu, hsec, mul_assoc, ← hu, u.inv_mul, mul_one]
        rw [heq]
        exact hnum_u.mul u⁻¹.isUnit
      exact Prod.isUnit_iff.mpr ⟨hr₁_eq ▸ IsLocalization.map_units (FractionRing R) ⟨r₁, hr₁⟩, hb_unit⟩
    have hreg_J_to_P : ∀ y : RJoinEInTR R E hE, y ∈ nonZeroDivisors (RJoinEInTR R E hE) →
        (⟨y.1, hle_JP y.2⟩ : RProdRPlusEInTR R E hE) ∈ nonZeroDivisors (RProdRPlusEInTR R E hE) := by
      intro y hy
      rw [mem_nonZeroDivisors_iff_right]
      intro x hx
      have hx' : (⟨(algebraMap R (FractionRing R) e, algebraMap R (FractionRing R) e) * x.1,
          hcond x.1 x.2⟩ : RJoinEInTR R E hE) * y = 0 := by
        apply Subtype.ext
        change (algebraMap R (FractionRing R) e, algebraMap R (FractionRing R) e) * x.1 * y.1 = 0
        have hxy : x.1 * y.1 = 0 := congrArg Subtype.val hx
        rw [mul_assoc, hxy, mul_zero]
      have h0 : (algebraMap R (FractionRing R) e, algebraMap R (FractionRing R) e) * x.1 = 0 :=
        congrArg Subtype.val ((mem_nonZeroDivisors_iff_right.mp hy) _ hx')
      have heu2 : IsUnit (algebraMap R (FractionRing R) e, algebraMap R (FractionRing R) e) :=
        Prod.isUnit_iff.mpr ⟨heUnit, heUnit⟩
      apply Subtype.ext
      exact heu2.mul_left_cancel (by simpa using h0)
    have hFracP : IsFractionRing (RProdRPlusEInTR R E hE) (FractionRing R × FractionRing R) := by
      rw [IsFractionRing, isLocalization_iff]
      refine ⟨hreg_to_unit_P, ?_, fun h => ⟨1, by simp [Subtype.ext h]⟩⟩
      rintro ⟨z₁, z₂⟩
      obtain ⟨⟨a₁, s₁⟩, hs₁⟩ := IsLocalization.surj (nonZeroDivisors R) z₁
      obtain ⟨⟨a₂, s₂⟩, hs₂⟩ := IsLocalization.surj (nonZeroDivisors R) z₂
      have hs_reg : (⟨(algebraMap R (FractionRing R) s₁.1, algebraMap R (FractionRing R) s₂.1),
          ⟨⟨s₁.1, rfl⟩, ⟨s₂.1, 0, E.zero_mem, by simp⟩⟩⟩ : RProdRPlusEInTR R E hE) ∈
          nonZeroDivisors (RProdRPlusEInTR R E hE) := by
        rw [mem_nonZeroDivisors_iff_right]
        intro x hx
        have hxu : IsUnit (algebraMap R (FractionRing R) s₁.1, algebraMap R (FractionRing R) s₂.1) :=
          Prod.isUnit_iff.mpr ⟨IsLocalization.map_units (FractionRing R) s₁,
            IsLocalization.map_units (FractionRing R) s₂⟩
        apply Subtype.ext
        exact hxu.mul_right_cancel (by simpa using congrArg Subtype.val hx)
      refine ⟨(⟨(algebraMap R (FractionRing R) a₁, algebraMap R (FractionRing R) a₂),
          ⟨⟨a₁, rfl⟩, ⟨a₂, 0, E.zero_mem, by simp⟩⟩⟩, ⟨_, hs_reg⟩), ?_⟩
      exact Prod.ext hs₁ hs₂
    have hFracJ : IsFractionRing (RJoinEInTR R E hE) (FractionRing R × FractionRing R) := by
      rw [IsFractionRing, isLocalization_iff]
      refine ⟨fun y => hreg_to_unit_P ⟨⟨y.1.1, hle_JP y.1.2⟩, hreg_J_to_P y.1 y.2⟩, ?_,
        fun h => ⟨1, by simp [Subtype.ext h]⟩⟩
      rintro ⟨z₁, z₂⟩
      obtain ⟨⟨a₁, s₁⟩, hs₁⟩ := IsLocalization.surj (nonZeroDivisors R) z₁
      obtain ⟨⟨a₂, s₂⟩, hs₂⟩ := IsLocalization.surj (nonZeroDivisors R) z₂
      have hnum_mem : (algebraMap R (FractionRing R) e, algebraMap R (FractionRing R) e) *
          (algebraMap R (FractionRing R) a₁, algebraMap R (FractionRing R) a₂) ∈ RJoinEInTR R E hE :=
        hcond _ ⟨⟨a₁, rfl⟩, ⟨a₂, 0, E.zero_mem, by simp⟩⟩
      have hden_mem : (algebraMap R (FractionRing R) e, algebraMap R (FractionRing R) e) *
          (algebraMap R (FractionRing R) s₁.1, algebraMap R (FractionRing R) s₂.1) ∈ RJoinEInTR R E hE :=
        hcond _ ⟨⟨s₁.1, rfl⟩, ⟨s₂.1, 0, E.zero_mem, by simp⟩⟩
      have hden_reg : (⟨_, hden_mem⟩ : RJoinEInTR R E hE) ∈ nonZeroDivisors (RJoinEInTR R E hE) := by
        rw [mem_nonZeroDivisors_iff_right]
        intro x hx
        have hdu : IsUnit ((algebraMap R (FractionRing R) e, algebraMap R (FractionRing R) e) *
            (algebraMap R (FractionRing R) s₁.1, algebraMap R (FractionRing R) s₂.1)) :=
          (Prod.isUnit_iff.mpr ⟨heUnit, heUnit⟩).mul
            (Prod.isUnit_iff.mpr ⟨IsLocalization.map_units (FractionRing R) s₁,
              IsLocalization.map_units (FractionRing R) s₂⟩)
        apply Subtype.ext
        exact hdu.mul_right_cancel (by simpa using congrArg Subtype.val hx)
      refine ⟨(⟨_, hnum_mem⟩, ⟨_, hden_reg⟩), ?_⟩
      apply Prod.ext
      · change z₁ * (algebraMap R (FractionRing R) e * algebraMap R (FractionRing R) s₁.1) =
          algebraMap R (FractionRing R) e * algebraMap R (FractionRing R) a₁
        calc z₁ * (algebraMap R (FractionRing R) e * algebraMap R (FractionRing R) s₁.1)
            = algebraMap R (FractionRing R) e * (z₁ * algebraMap R (FractionRing R) s₁.1) := by ring
          _ = algebraMap R (FractionRing R) e * algebraMap R (FractionRing R) a₁ := by rw [hs₁]
      · change z₂ * (algebraMap R (FractionRing R) e * algebraMap R (FractionRing R) s₂.1) =
          algebraMap R (FractionRing R) e * algebraMap R (FractionRing R) a₂
        calc z₂ * (algebraMap R (FractionRing R) e * algebraMap R (FractionRing R) s₂.1)
            = algebraMap R (FractionRing R) e * (z₂ * algebraMap R (FractionRing R) s₂.1) := by ring
          _ = algebraMap R (FractionRing R) e * algebraMap R (FractionRing R) a₂ := by rw [hs₂]
    refine ⟨hFracJ, hFracP, ?_⟩
    ext x
    change IsAlmostIntegral (RJoinEInTR R E hE) x ↔ IsAlmostIntegral (RProdRPlusEInTR R E hE) x
    constructor
    · rintro ⟨d, hd, hdx⟩
      refine ⟨⟨d.1, hle_JP d.2⟩, hreg_J_to_P d hd, fun n => ?_⟩
      rcases hdx n with ⟨a, ha⟩
      exact ⟨⟨a.1, hle_JP a.2⟩, ha⟩
    · rintro ⟨d, hd, hdx⟩
      have hd'_mem : (algebraMap R (FractionRing R) e, algebraMap R (FractionRing R) e) * d.1 ∈ RJoinEInTR R E hE :=
        hcond d.1 d.2
      have hd'_reg : (⟨_, hd'_mem⟩ : RJoinEInTR R E hE) ∈ nonZeroDivisors (RJoinEInTR R E hE) := by
        rw [mem_nonZeroDivisors_iff_right]
        intro y hy
        have hu : IsUnit ((algebraMap R (FractionRing R) e, algebraMap R (FractionRing R) e) * d.1) :=
          (Prod.isUnit_iff.mpr ⟨heUnit, heUnit⟩).mul (hreg_to_unit_P ⟨d, hd⟩)
        apply Subtype.ext
        exact hu.mul_right_cancel (by simpa using congrArg Subtype.val hy)
      refine ⟨⟨_, hd'_mem⟩, hd'_reg, fun n => ?_⟩
      rcases hdx n with ⟨a, ha⟩
      refine ⟨⟨(algebraMap R (FractionRing R) e, algebraMap R (FractionRing R) e) * a.1, hcond a.1 a.2⟩, ?_⟩
      change (algebraMap R (FractionRing R) e, algebraMap R (FractionRing R) e) * a.1 =
        (algebraMap R (FractionRing R) e, algebraMap R (FractionRing R) e) * d.1 * x ^ n
      have ha' : a.1 = d.1 * x ^ n := ha
      rw [ha', mul_assoc]

theorem prove_claim_10 : claim_10 := by
  intro R _ E hE J
  dsimp only
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · ext ⟨⟨a, b⟩, hab⟩
    simp [Ideal.mem_comap, Ideal.mem_prod, vPrimeE, uPrimeE]
  · ext ⟨⟨a, b⟩, hab⟩
    simp only [Ideal.mem_comap, Ideal.mem_prod, uPrimeE, vPrimeE]
    constructor
    · intro ha
      refine ⟨ha, ?_⟩
      rcases hab with ⟨r, e, he, h1, h2⟩
      dsimp only at h1 h2
      subst h1
      exact ⟨a, ha, e, he, h2⟩
    · rintro ⟨ha, _⟩
      exact ha
  · ext ⟨⟨a, b⟩, hab⟩
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq, Ideal.mem_comap, vPrimeE]
    constructor
    · intro ha
      rcases hab with ⟨r, e, he, h1, h2⟩
      dsimp only at h1 h2
      subst h1
      exact ⟨a, ha, e, he, rfl, h2⟩
    · rintro ⟨j, hj, e, he, h1, _⟩
      subst h1
      exact hj
  · ext x
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
    constructor
    · intro hmem
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨j, hj, rfl⟩
        exact ⟨j, hj, 0, Submodule.zero_mem _, rfl, by simp [deltaE, ringToRPlusE]⟩
      · exact ⟨0, J.zero_mem, 0, Submodule.zero_mem _, rfl, by simp⟩
      · rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ _ _ ⟨j₁, hj₁, α₁, hα₁, ha₁, hb₁⟩ ⟨j₂, hj₂, α₂, hα₂, ha₂, hb₂⟩
        dsimp only at ha₁ hb₁ ha₂ hb₂
        refine ⟨j₁ + j₂, J.add_mem hj₁ hj₂, α₁ + α₂, Submodule.add_mem _ hα₁ hα₂, by change a₁ + a₂ = _; rw [ha₁, ha₂], ?_⟩
        change (b₁ : FractionRing R) + (b₂ : FractionRing R) = _
        rw [hb₁, hb₂, map_add]; ring
      · rintro ⟨⟨r, s⟩, ⟨r', e, he, hr', hs⟩⟩ ⟨⟨a₁, b₁⟩, h₁⟩ _ ⟨j₁, hj₁, α₁, hα₁, ha₁, hb₁⟩
        dsimp only at hr' hs ha₁ hb₁
        subst hr'
        refine ⟨r * j₁, J.mul_mem_left r hj₁, r • α₁ + j₁ • e + e * α₁, ?_, by change r * a₁ = _; rw [ha₁], ?_⟩
        · have h1 : r • α₁ ∈ J • E := Submodule.smul_mem _ r hα₁
          have h2 : j₁ • e ∈ J • E := Submodule.smul_mem_smul hj₁ he
          have h3 : e * α₁ ∈ J • E := by
            refine Submodule.smul_induction_on hα₁ ?_ ?_
            · intro j' hj' e' he'
              have heq : e * (j' • e') = j' • (e * e') := by
                rw [Algebra.smul_def, Algebra.smul_def]; ring
              rw [heq]
              exact Submodule.smul_mem_smul hj' (hE e he e' he')
            · intro x y hx hy
              rw [mul_add]; exact Submodule.add_mem _ hx hy
          exact Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3
        · change (s : FractionRing R) * (b₁ : FractionRing R) = _
          rw [hs, hb₁, map_mul, Algebra.smul_def, Algebra.smul_def]; ring
    · rcases x with ⟨⟨a, b⟩, hab⟩
      rintro ⟨j, hj, α, hα, h1, h2⟩
      dsimp only at h1 h2
      have hαE : α ∈ E := by
        refine Submodule.smul_induction_on hα (fun j' _ e' he' => E.smul_mem j' he')
          (fun _ _ hx hy => E.add_mem hx hy)
      have hdecomp : (⟨(a, b), hab⟩ : RJoinE R E hE) =
          deltaE R E hE j + ⟨(0, ⟨α, ⟨0, α, hαE, by simp⟩⟩), ⟨0, α, hαE, rfl, by simp⟩⟩ := by
        apply Subtype.ext; apply Prod.ext
        · change a = j + 0; rw [h1]; ring
        · apply Subtype.ext
          change (b : FractionRing R) = algebraMap R (FractionRing R) j + α
          exact h2
      rw [hdecomp]
      apply Ideal.add_mem
      · exact Ideal.mem_map_of_mem (deltaE R E hE) hj
      · have hzero : ∀ β, β ∈ J • E → ∃ hβE : β ∈ E,
            (⟨(0, ⟨β, ⟨0, β, hβE, by simp⟩⟩), ⟨0, β, hβE, rfl, by simp⟩⟩ : RJoinE R E hE) ∈
              Ideal.map (deltaE R E hE) J := by
          intro β hβ
          refine Submodule.smul_induction_on hβ ?_ ?_
          · intro j' hj' e' he'
            refine ⟨E.smul_mem j' he', ?_⟩
            have hmul : (⟨(0, ⟨j' • e', ⟨0, j' • e', E.smul_mem j' he', by simp⟩⟩),
                ⟨0, j' • e', E.smul_mem j' he', rfl, by simp⟩⟩ : RJoinE R E hE) =
                ⟨(0, ⟨e', ⟨0, e', he', by simp⟩⟩), ⟨0, e', he', rfl, by simp⟩⟩ * deltaE R E hE j' := by
              apply Subtype.ext; apply Prod.ext
              · change (0 : R) = 0 * j'; ring
              · apply Subtype.ext
                change j' • e' = e' * algebraMap R (FractionRing R) j'
                rw [Algebra.smul_def]; ring
            rw [hmul]
            exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem (deltaE R E hE) hj')
          · rintro x y ⟨hxE, hxmem⟩ ⟨hyE, hymem⟩
            refine ⟨E.add_mem hxE hyE, ?_⟩
            have hadd : (⟨(0, ⟨x + y, ⟨0, x + y, E.add_mem hxE hyE, by simp⟩⟩),
                ⟨0, x + y, E.add_mem hxE hyE, rfl, by simp⟩⟩ : RJoinE R E hE) =
                ⟨(0, ⟨x, ⟨0, x, hxE, by simp⟩⟩), ⟨0, x, hxE, rfl, by simp⟩⟩ +
                ⟨(0, ⟨y, ⟨0, y, hyE, by simp⟩⟩), ⟨0, y, hyE, rfl, by simp⟩⟩ := by
              apply Subtype.ext; apply Prod.ext
              · simp
              · apply Subtype.ext; rfl
            rw [hadd]
            exact Ideal.add_mem _ hxmem hymem
        rcases hzero α hα with ⟨_, hmem⟩
        exact hmem
  · ext ⟨⟨a, b⟩, hab⟩
    simp [Ideal.mem_comap, Ideal.mem_prod, vPrimeE, uPrimeE]
  · rw [Ideal.map_le_iff_le_comap]
    intro j hj
    exact ⟨hj, ⟨Submodule.mem_top, Ideal.mem_map_of_mem (ringToRPlusE R E hE) hj⟩⟩

/-- Section 3: The amalgamated duplication R Join I as a subring of R x R for an ideal I of R. -/
def RJoinI (R : Type) [CommRing R] (I : Ideal R) : Subring (R × R) where
  carrier := {p : R × R | ∃ r : R, ∃ i ∈ I, p.1 = r ∧ p.2 = r + i}
  mul_mem' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨r, i, hi, ha, hb⟩ ⟨s, j, hj, hc, hd⟩
    dsimp only at ha hb hc hd
    refine ⟨r * s, r * j + s * i + i * j, ?_, ?_, ?_⟩
    · exact I.add_mem (I.add_mem (I.mul_mem_left r hj) (I.mul_mem_left s hi)) (I.mul_mem_left i hj)
    · change a * c = r * s; rw [ha, hc]
    · change b * d = _; rw [hb, hd]; ring
  one_mem' := ⟨1, 0, I.zero_mem, rfl, by change (1 : R) = 1 + 0; ring⟩
  add_mem' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨r, i, hi, ha, hb⟩ ⟨s, j, hj, hc, hd⟩
    dsimp only at ha hb hc hd
    refine ⟨r + s, i + j, I.add_mem hi hj, ?_, ?_⟩
    · change a + c = r + s; rw [ha, hc]
    · change b + d = _; rw [hb, hd]; ring
  zero_mem' := ⟨0, 0, I.zero_mem, rfl, by change (0 : R) = 0 + 0; ring⟩
  neg_mem' := by
    rintro ⟨a, b⟩ ⟨r, i, hi, ha, hb⟩
    dsimp only at ha hb
    refine ⟨-r, -i, I.neg_mem hi, ?_, ?_⟩
    · change -a = -r; rw [ha]
    · change -b = _; rw [hb]; ring

/-- The projection v' : R Join I -> R, (r, r+i) |-> r. -/
def vPrimeI (R : Type) [CommRing R] (I : Ideal R) : RJoinI R I →+* R :=
  (RingHom.fst R R).comp (RJoinI R I).subtype

/-- The projection pi2 : R Join I -> R, (r, r+i) |-> r+i. -/
def pi2JoinI (R : Type) [CommRing R] (I : Ideal R) : RJoinI R I →+* R :=
  (RingHom.snd R R).comp (RJoinI R I).subtype

/-- The natural embedding u' : R Join I -> R x R. -/
def uPrimeI (R : Type) [CommRing R] (I : Ideal R) : RJoinI R I →+* R × R :=
  (RJoinI R I).subtype

/-- The diagonal embedding delta : R -> R Join I, r |-> (r, r). -/
def deltaI (R : Type) [CommRing R] (I : Ideal R) : R →+* RJoinI R I where
  toFun r := ⟨(r, r), ⟨r, 0, I.zero_mem, rfl, by ring⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The map v : R x R -> R x (R/I), (x, y) |-> (x, y + I). -/
def vMapI (R : Type) [CommRing R] (I : Ideal R) : R × R →+* R × (R ⧸ I) :=
  RingHom.prodMap (RingHom.id R) (Ideal.Quotient.mk I)

/-- The map u : R -> R x (R/I), r |-> (r, r + I). -/
def uMapI (R : Type) [CommRing R] (I : Ideal R) : R →+* R × (R ⧸ I) :=
  RingHom.prod (RingHom.id R) (Ideal.Quotient.mk I)

/-- The ideal O1 = Ker(v') of R Join I. -/
def O1I (R : Type) [CommRing R] (I : Ideal R) : Ideal (RJoinI R I) :=
  RingHom.ker (vPrimeI R I)

/-- The ideal O2 = Ker(pi2|_{R Join I}) of R Join I. -/
def O2I (R : Type) [CommRing R] (I : Ideal R) : Ideal (RJoinI R I) :=
  RingHom.ker (pi2JoinI R I)

/-- The ideal J1 = v'^{-1}(J) of R Join I. -/
def J1I (R : Type) [CommRing R] (I J : Ideal R) : Ideal (RJoinI R I) :=
  Ideal.comap (vPrimeI R I) J

/-- The ideal J2 = u'^{-1}(R x J) of R Join I. -/
def J2I (R : Type) [CommRing R] (I J : Ideal R) : Ideal (RJoinI R I) :=
  Ideal.comap (uPrimeI R I) (Ideal.prod ⊤ J)

instance J1I.instIsPrime (R : Type) [CommRing R] (I P : Ideal R) [P.IsPrime] :
    (J1I R I P).IsPrime :=
  Ideal.IsPrime.comap (vPrimeI R I)

instance J2I.instIsPrime (R : Type) [CommRing R] (I P : Ideal R) [P.IsPrime] :
    (J2I R I P).IsPrime := by
  have h : J2I R I P = Ideal.comap (pi2JoinI R I) P := by
    ext ⟨⟨a, b⟩, hab⟩; simp [J2I, pi2JoinI, uPrimeI, Ideal.mem_comap, Ideal.mem_prod]
  rw [h]
  exact Ideal.IsPrime.comap (pi2JoinI R I)

instance Ideal.instIsPrimeProdTopRight (R S : Type) [CommRing R] [CommRing S] (P : Ideal S) [P.IsPrime] :
    (Ideal.prod (⊤ : Ideal R) P).IsPrime :=
  Ideal.isPrime_ideal_prod_top'

instance Ideal.instIsPrimeProdTopLeft (R S : Type) [CommRing R] [CommRing S] (P : Ideal R) [P.IsPrime] :
    (Ideal.prod P (⊤ : Ideal S)).IsPrime :=
  Ideal.isPrime_ideal_prod_top

/-- The ideal J0 = J(R Join I) of R Join I. -/
def J0I (R : Type) [CommRing R] (I J : Ideal R) : Ideal (RJoinI R I) :=
  Ideal.map (deltaI R I) J

/-- The ideal J_cal = J1 cap J2 of R Join I. -/
def JI (R : Type) [CommRing R] (I J : Ideal R) : Ideal (RJoinI R I) :=
  J1I R I J ⊓ J2I R I J

/-- The image of R Join I inside T(R) x T(R). -/
def RJoinIInTR (R : Type) [CommRing R] (I : Ideal R) : Subring (FractionRing R × FractionRing R) where
  carrier := {p : FractionRing R × FractionRing R |
    ∃ r : R, ∃ i ∈ I, p.1 = algebraMap R (FractionRing R) r ∧
      p.2 = algebraMap R (FractionRing R) (r + i)}
  mul_mem' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨r, i, hi, rfl, rfl⟩ ⟨s, j, hj, rfl, rfl⟩
    refine ⟨r * s, r * j + s * i + i * j, ?_, ?_, ?_⟩
    · exact I.add_mem (I.add_mem (I.mul_mem_left r hj) (I.mul_mem_left s hi)) (I.mul_mem_left i hj)
    · simp only [Prod.fst_mul, map_mul]
    · simp only [Prod.snd_mul, map_mul, map_add]; ring
  one_mem' := ⟨1, 0, I.zero_mem, by simp, by simp⟩
  add_mem' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨r, i, hi, rfl, rfl⟩ ⟨s, j, hj, rfl, rfl⟩
    refine ⟨r + s, i + j, I.add_mem hi hj, by simp, by simp; ring⟩
  zero_mem' := ⟨0, 0, I.zero_mem, by simp, by simp⟩
  neg_mem' := by
    rintro ⟨a, b⟩ ⟨r, i, hi, rfl, rfl⟩
    refine ⟨-r, -i, I.neg_mem hi, by simp, by simp; ring⟩

/-- The image of R x R inside T(R) x T(R). -/
def RProdRInTR (R : Type) [CommRing R] : Subring (FractionRing R × FractionRing R) :=
  (algebraMap R (FractionRing R)).range.prod (algebraMap R (FractionRing R)).range

/-- Proposition 3.1 of arXiv:math/0605602v2. -/
def claim_11 : Prop :=
  ∀ (R : Type) [CommRing R] (I : Ideal R), I ≠ ⊥ → I ≠ ⊤ →
    ((uMapI R I).comp (vPrimeI R I) = (vMapI R I).comp (uPrimeI R I) ∧
     (∀ (A : Type) [CommRing A] (f : A →+* R) (g : A →+* R × R),
       (uMapI R I).comp f = (vMapI R I).comp g →
       ∃! h : A →+* RJoinI R I, (vPrimeI R I).comp h = f ∧ (uPrimeI R I).comp h = g)) ∧
    (Subtype.val '' (O1I R I : Set (RJoinI R I)) = ((Ideal.prod (⊥ : Ideal R) I : Ideal (R × R)) : Set (R × R)) ∧
     RingHom.ker (vMapI R I) = Ideal.prod (⊥ : Ideal R) I ∧
     Subtype.val '' (O2I R I : Set (RJoinI R I)) = ((Ideal.prod I (⊥ : Ideal R) : Ideal (R × R)) : Set (R × R)) ∧
     O2I R I = Ideal.comap (uPrimeI R I) (Ideal.prod I ⊥) ∧
     Nonempty ((RJoinI R I ⧸ O1I R I) ≃+* R) ∧
     Nonempty ((RJoinI R I ⧸ O2I R I) ≃+* R)) ∧
    (IsDomain R → IsReduced (RJoinI R I) ∧ minimalPrimes (RJoinI R I) = {O1I R I, O2I R I})

/-- Corollary 3.3 of arXiv:math/0605602v2. -/
def claim_12 : Prop :=
  ∀ (R : Type) [CommRing R] (I : Ideal R), I ≠ ⊥ → I ≠ ⊤ →
    ringKrullDim (RJoinI R I) = ringKrullDim R ∧
    (IsNoetherianRing R ↔ IsNoetherianRing (RJoinI R I)) ∧
    ((integralClosure (RDiagEInTR R) (FractionRing R × FractionRing R)).toSubring =
      (integralClosure R (FractionRing R)).toSubring.prod
        (integralClosure R (FractionRing R)).toSubring ∧
     (integralClosure (RJoinIInTR R I) (FractionRing R × FractionRing R)).toSubring =
      (integralClosure R (FractionRing R)).toSubring.prod
        (integralClosure R (FractionRing R)).toSubring) ∧
    ((∃ e ∈ I, e ∈ nonZeroDivisors R) →
      IsFractionRing (RJoinIInTR R I) (FractionRing R × FractionRing R) ∧
      (completeIntegralClosure (RJoinIInTR R I) (FractionRing R × FractionRing R)).toSubring =
        (completeIntegralClosure R (FractionRing R)).toSubring.prod
          (completeIntegralClosure R (FractionRing R)).toSubring ∧
      (completeIntegralClosure (RProdRInTR R) (FractionRing R × FractionRing R)).toSubring =
        (completeIntegralClosure R (FractionRing R)).toSubring.prod
          (completeIntegralClosure R (FractionRing R)).toSubring)

/-- Lemma 3.4 of arXiv:math/0605602v2. -/
def claim_13 : Prop :=
  ∀ (R : Type) [CommRing R] (I : Ideal R), I ≠ ⊥ → I ≠ ⊤ → ∀ (J : Ideal R),
    -- (a)
    (J1I R I J = Ideal.comap (uPrimeI R I) (Ideal.prod J ⊤) ∧
     J1I R I J = Ideal.comap (uPrimeI R I) (Ideal.prod J (J ⊔ I)) ∧
     (J1I R I J : Set (RJoinI R I)) =
       {x : RJoinI R I | ∃ j ∈ J, ∃ i ∈ I, x.1.1 = j ∧ x.1.2 = j + i} ∧
     Subtype.val '' (J1I R I I : Set (RJoinI R I)) = (Ideal.prod I I : Set (R × R))) ∧
    -- (b)
    ((J2I R I J : Set (RJoinI R I)) =
      {x : RJoinI R I | ∃ j ∈ J, ∃ i ∈ I, x.1.1 = j + i ∧ x.1.2 = j}) ∧
    -- (c)
    (JI R I J = Ideal.comap (uPrimeI R I) (Ideal.prod J J) ∧
     (JI R I J : Set (RJoinI R I)) =
       {x : RJoinI R I | ∃ j ∈ J, ∃ i' ∈ I ⊓ J, x.1.1 = j ∧ x.1.2 = j + i'} ∧
     (JI R I J : Set (RJoinI R I)) =
       {x : RJoinI R I | x.1.1 ∈ J ∧ x.1.2 ∈ J ∧ x.1.1 - x.1.2 ∈ I}) ∧
    -- (d)
    ((J0I R I J : Set (RJoinI R I)) =
      {x : RJoinI R I | ∃ j ∈ J, ∃ i'' ∈ J * I, x.1.1 = j ∧ x.1.2 = j + i''}) ∧
    -- (e)
    (J0I R I J ≤ JI R I J) ∧
    -- (f)
    (J1I R I J = J2I R I J ↔ I ≤ J) ∧
    -- (g)
    (I ⊔ J = ⊤ → J0I R I J = JI R I J) ∧
    -- (h)
    (Ideal.comap (deltaI R I) (J1I R I J) = J ∧
     Ideal.comap (deltaI R I) (J2I R I J) = J ∧
     Ideal.comap (deltaI R I) (J0I R I J) = J ∧
     Ideal.comap (deltaI R I) (JI R I J) = J)

/-- Theorem 3.5 of arXiv:math/0605602v2. -/
def claim_14 : Prop :=
  ∀ (R : Type) [CommRing R] (I : Ideal R), I ≠ ⊥ → I ≠ ⊤ →
    -- (1)
    (∀ (P : Ideal R) [P.IsPrime],
      -- (1, a)
      (∀ Q : Ideal (RJoinI R I),
        (Q.IsPrime ∧ Ideal.comap (deltaI R I) Q = P) ↔ (Q = J1I R I P ∨ Q = J2I R I P)) ∧
      -- (1, b)
      (I ≤ P →
        J1I R I P = J2I R I P ∧
        J1I R I P = JI R I P ∧
        JI R I P = (J0I R I P).radical ∧
        Nonempty (P.ResidueField ≃+* (J1I R I P).ResidueField)) ∧
      -- (1, c)
      (¬ I ≤ P →
        J1I R I P ≠ J2I R I P ∧
        JI R I P = (J0I R I P).radical ∧
        Nonempty (P.ResidueField ≃+* (J1I R I P).ResidueField) ∧
        Nonempty (P.ResidueField ≃+* (J2I R I P).ResidueField)) ∧
      -- (1, d)
      (P.IsMaximal → (J1I R I P).IsMaximal ∧ (J2I R I P).IsMaximal)) ∧
    -- (1, e)
    (∀ [IsLocalRing R],
      ∃ hloc : IsLocalRing (RJoinI R I),
        @IsLocalRing.maximalIdeal (RJoinI R I) _ hloc = JI R I (IsLocalRing.maximalIdeal R) ∧
        JI R I (IsLocalRing.maximalIdeal R) = (J0I R I (IsLocalRing.maximalIdeal R)).radical ∧
        JI R I (IsLocalRing.maximalIdeal R) = J1I R I (IsLocalRing.maximalIdeal R)) ∧
    -- (1, f)
    (IsReduced R ↔ IsReduced (RJoinI R I)) ∧
    -- (2)
    (∀ (Q : Ideal (RJoinI R I)) [Q.IsPrime],
      -- (2, a)
      (¬ O1I R I ≤ Q →
        let P : Ideal R := Ideal.comap (deltaI R I) Q
        have : P.IsPrime := Ideal.IsPrime.comap (deltaI R I)
        have : (Ideal.prod (⊤ : Ideal R) P).IsPrime := Ideal.isPrime_ideal_prod_top'
        (∃! Qbar : Ideal (R × R), Qbar.IsPrime ∧ Ideal.comap (uPrimeI R I) Qbar = Q) ∧
        Ideal.comap (uPrimeI R I) (Ideal.prod ⊤ P) = Q ∧
        ¬ I ≤ P ∧
        J1I R I P ≠ J2I R I P ∧
        Q = J2I R I P ∧
        (Q : Set (RJoinI R I)) =
          {x : RJoinI R I | ∃ p ∈ P, ∃ i ∈ I, x.1.1 = p + i ∧ x.1.2 = p} ∧
        Nonempty (Localization.AtPrime Q ≃+* Localization.AtPrime (Ideal.prod (⊤ : Ideal R) P)) ∧
        Nonempty (Localization.AtPrime (Ideal.prod (⊤ : Ideal R) P) ≃+* Localization.AtPrime P) ∧
        Nonempty (Q.ResidueField ≃+* P.ResidueField)) ∧
      -- (2, b)
      (O1I R I ≤ Q →
        (∃! P : Ideal R, P.IsPrime ∧ Q = Ideal.comap (vPrimeI R I) P) ∧
        ∀ (P : Ideal R) [P.IsPrime], Q = Ideal.comap (vPrimeI R I) P →
          P = Ideal.map (vPrimeI R I) Q ∧
          (I ≤ P → Q = J1I R I P ∧ J1I R I P = J2I R I P) ∧
          (¬ I ≤ P → Q = J1I R I P ∧ J1I R I P ≠ J2I R I P) ∧
          (Q : Set (RJoinI R I)) =
            {x : RJoinI R I | ∃ p ∈ P, ∃ i ∈ I, x.1.1 = p ∧ x.1.2 = p + i} ∧
          Nonempty ((RJoinI R I ⧸ Q) ≃+* (R ⧸ P)) ∧
          Nonempty (Q.ResidueField ≃+* P.ResidueField)))

private def ESubmoduleOfIdeal (R : Type) [CommRing R] (I : Ideal R) :
    Submodule R (FractionRing R) :=
  Submodule.map (Algebra.linearMap R (FractionRing R)) I

private lemma ESubmoduleOfIdeal_mul (R : Type) [CommRing R] (I : Ideal R) :
    ∀ e₁ ∈ ESubmoduleOfIdeal R I, ∀ e₂ ∈ ESubmoduleOfIdeal R I, e₁ * e₂ ∈ ESubmoduleOfIdeal R I := by
  rintro _ ⟨i₁, hi₁, rfl⟩ _ ⟨i₂, hi₂, rfl⟩
  exact ⟨i₁ * i₂, I.mul_mem_left i₁ hi₂, by simp [Algebra.linearMap_apply]⟩

private noncomputable def RPlusEOfIdealEquiv (R : Type) [CommRing R] (I : Ideal R) :
    R ≃+* RPlusE R (ESubmoduleOfIdeal R I) (ESubmoduleOfIdeal_mul R I) :=
  RingEquiv.ofBijective (ringToRPlusE R (ESubmoduleOfIdeal R I) (ESubmoduleOfIdeal_mul R I))
    ⟨fun a b h => IsFractionRing.injective R (FractionRing R) (congrArg Subtype.val h),
     by
       rintro ⟨_, r, _, ⟨i, hi, rfl⟩, rfl⟩
       refine ⟨r + i, Subtype.ext ?_⟩
       change algebraMap R (FractionRing R) (r + i) = algebraMap R (FractionRing R) r + algebraMap R (FractionRing R) i
       rw [map_add]⟩

private noncomputable def RJoinIEquivRJoinE (R : Type) [CommRing R] (I : Ideal R) :
    RJoinI R I ≃+* RJoinE R (ESubmoduleOfIdeal R I) (ESubmoduleOfIdeal_mul R I) :=
  { toFun := fun x =>
      ⟨(x.1.1, ringToRPlusE R _ _ x.1.2), by
        rcases x.2 with ⟨r, i, hi, h1, h2⟩
        refine ⟨r, algebraMap R (FractionRing R) i, ⟨i, hi, rfl⟩, h1, ?_⟩
        change algebraMap R (FractionRing R) x.1.2 = algebraMap R (FractionRing R) r + algebraMap R (FractionRing R) i
        rw [h2, map_add]⟩
    invFun := fun y =>
      ⟨(y.1.1, (RPlusEOfIdealEquiv R I).symm y.1.2), by
        rcases y.2 with ⟨r, _, ⟨i, hi, rfl⟩, h1, h2⟩
        refine ⟨r, i, hi, h1, ?_⟩
        apply IsFractionRing.injective R (FractionRing R)
        have hspec : algebraMap R (FractionRing R) ((RPlusEOfIdealEquiv R I).symm y.1.2) =
            (y.1.2 : FractionRing R) := by
          have := congrArg Subtype.val ((RPlusEOfIdealEquiv R I).apply_symm_apply y.1.2)
          exact this
        rw [hspec, h2, map_add]; rfl⟩
    left_inv := fun ⟨⟨a, b⟩, hab⟩ => by
      apply Subtype.ext; apply Prod.ext
      · rfl
      · exact (RPlusEOfIdealEquiv R I).symm_apply_apply b
    right_inv := fun ⟨⟨a, b⟩, hab⟩ => by
      apply Subtype.ext; apply Prod.ext
      · rfl
      · exact (RPlusEOfIdealEquiv R I).apply_symm_apply b
    map_mul' := fun x y => by
      apply Subtype.ext; apply Prod.ext
      · rfl
      · apply Subtype.ext; simp [ringToRPlusE]
    map_add' := fun x y => by
      apply Subtype.ext; apply Prod.ext
      · rfl
      · apply Subtype.ext; simp [ringToRPlusE] }

theorem prove_claim_11 : claim_11 := by
  intro R _ I hI0 hI1
  have hsurj1 : Function.Surjective (vPrimeI R I) := fun r => ⟨deltaI R I r, rfl⟩
  have hsurj2 : Function.Surjective (pi2JoinI R I) := fun r => ⟨deltaI R I r, rfl⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ⟨RingHom.quotientKerEquivOfSurjective hsurj1⟩,
      ⟨RingHom.quotientKerEquivOfSurjective hsurj2⟩⟩, ?_⟩
  · ext ⟨⟨a, b⟩, ⟨r, i, hi, h1, h2⟩⟩
    · rfl
    · dsimp only at h1 h2
      change Ideal.Quotient.mk I a = Ideal.Quotient.mk I b
      rw [Ideal.Quotient.eq, h1, h2]
      simpa using I.neg_mem hi
  · intro A _ f g hfg
    have hmem : ∀ a : A, g a ∈ RJoinI R I := by
      intro a
      have ha : uMapI R I (f a) = vMapI R I (g a) := RingHom.congr_fun hfg a
      have h1 : f a = (g a).1 := congrArg Prod.fst ha
      have h2 : Ideal.Quotient.mk I (f a) = Ideal.Quotient.mk I (g a).2 := congrArg Prod.snd ha
      rw [Ideal.Quotient.eq] at h2
      refine ⟨f a, (g a).2 - f a, ?_, h1.symm, by ring⟩
      simpa using I.neg_mem h2
    refine ⟨{
      toFun := fun a => ⟨g a, hmem a⟩
      map_one' := by apply Subtype.ext; exact g.map_one
      map_mul' := fun x y => by apply Subtype.ext; exact g.map_mul x y
      map_zero' := by apply Subtype.ext; exact g.map_zero
      map_add' := fun x y => by apply Subtype.ext; exact g.map_add x y
    }, ⟨?_, ?_⟩, ?_⟩
    · ext a
      exact (congrArg Prod.fst (RingHom.congr_fun hfg a)).symm
    · ext a <;> rfl
    · intro h' ⟨_, hu'⟩
      ext a
      · exact congrArg Prod.fst (RingHom.congr_fun hu' a)
      · exact congrArg Prod.snd (RingHom.congr_fun hu' a)
  · ext ⟨a, b⟩
    simp only [Set.mem_image, SetLike.mem_coe, Ideal.mem_prod, Ideal.mem_bot]
    constructor
    · rintro ⟨⟨⟨a', b'⟩, ⟨r, i, hi, h1, h2⟩⟩, hker, heq⟩
      dsimp only at h1 h2
      have ha : a' = a := congrArg Prod.fst heq
      have hb : b' = b := congrArg Prod.snd heq
      have h0 : a' = 0 := hker
      subst ha; subst hb; subst h0; subst h1
      refine ⟨rfl, ?_⟩
      simpa [h2] using hi
    · rintro ⟨rfl, hb⟩
      exact ⟨⟨(0, b), ⟨0, b, hb, rfl, by ring⟩⟩, rfl, rfl⟩
  · ext ⟨a, b⟩
    simp [RingHom.mem_ker, Ideal.mem_prod, vMapI, RingHom.prodMap,
      Ideal.Quotient.eq_zero_iff_mem]
  · ext ⟨a, b⟩
    simp only [Set.mem_image, SetLike.mem_coe, Ideal.mem_prod, Ideal.mem_bot]
    constructor
    · rintro ⟨⟨⟨a', b'⟩, ⟨r, i, hi, h1, h2⟩⟩, hker, heq⟩
      dsimp only at h1 h2
      have ha : a' = a := congrArg Prod.fst heq
      have hb : b' = b := congrArg Prod.snd heq
      have h0 : b' = 0 := hker
      subst ha; subst hb; subst h0
      have : a' = -i := by linear_combination h1 - h2
      exact ⟨this ▸ I.neg_mem hi, rfl⟩
    · rintro ⟨ha, rfl⟩
      exact ⟨⟨(a, 0), ⟨a, -a, I.neg_mem ha, rfl, by ring⟩⟩, rfl, rfl⟩
  · ext ⟨⟨a, b⟩, ⟨r, i, hi, h1, h2⟩⟩
    dsimp only at h1 h2
    simp only [O2I, RingHom.mem_ker, pi2JoinI, RingHom.comp_apply, Subring.coe_subtype,
      RingHom.coe_snd, Ideal.mem_comap, uPrimeI, Ideal.mem_prod, Ideal.mem_bot]
    constructor
    · intro hb
      have : a = -i := by linear_combination h1 - h2 + hb
      exact ⟨this ▸ I.neg_mem hi, hb⟩
    · exact And.right
  · intro hdom
    have hred : IsReduced (RJoinI R I) := by
      refine ⟨fun ⟨⟨a, b⟩, hab⟩ ⟨n, hn⟩ => ?_⟩
      have hn1 : a ^ n = 0 := congrArg (fun x => x.1.1) hn
      have hn2 : b ^ n = 0 := congrArg (fun x => x.1.2) hn
      apply Subtype.ext
      exact Prod.ext (IsReduced.eq_zero a ⟨n, hn1⟩) (IsReduced.eq_zero b ⟨n, hn2⟩)
    refine ⟨hred, ?_⟩
    have hp1 : (O1I R I).IsPrime := by
      rw [← Ideal.Quotient.isDomain_iff_prime]
      exact (RingHom.quotientKerEquivOfSurjective hsurj1).symm.isDomain_iff.mp hdom
    have hp2 : (O2I R I).IsPrime := by
      rw [← Ideal.Quotient.isDomain_iff_prime]
      exact (RingHom.quotientKerEquivOfSurjective hsurj2).symm.isDomain_iff.mp hdom
    have hinf : O1I R I ⊓ O2I R I = ⊥ := by
      rw [eq_bot_iff]
      rintro ⟨⟨a, b⟩, hab⟩ ⟨h1, h2⟩
      apply Subtype.ext; exact Prod.ext h1 h2
    have hne_i : ∃ i ∈ I, i ≠ 0 := by
      by_contra h
      push Not at h
      apply hI0
      rw [eq_bot_iff]
      intro x hx; exact h x hx
    rcases hne_i with ⟨i₀, hi₀, hi₀ne⟩
    have hnot12 : ¬ O1I R I ≤ O2I R I := by
      intro hle
      have : (⟨(0, i₀), ⟨0, i₀, hi₀, rfl, by ring⟩⟩ : RJoinI R I) ∈ O2I R I := hle rfl
      exact hi₀ne this
    have hnot21 : ¬ O2I R I ≤ O1I R I := by
      intro hle
      have : (⟨(i₀, 0), ⟨i₀, -i₀, I.neg_mem hi₀, rfl, by ring⟩⟩ : RJoinI R I) ∈ O1I R I := hle rfl
      exact hi₀ne this
    rw [minimalPrimes_eq_minimals]
    ext Q
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hQp, hQmin⟩
      have hle_inf : O1I R I ⊓ O2I R I ≤ Q := by rw [hinf]; exact bot_le
      rcases hQp.inf_le.mp hle_inf with h1 | h2
      · left; exact le_antisymm (hQmin hp1 h1) h1
      · right; exact le_antisymm (hQmin hp2 h2) h2
    · rintro (rfl | rfl)
      · refine ⟨hp1, fun P hPp hP1 => ?_⟩
        rcases hPp.inf_le.mp (by rw [hinf]; exact bot_le) with h1 | h2
        · exact h1
        · exfalso; exact hnot21 (le_trans h2 hP1)
      · refine ⟨hp2, fun P hPp hP2 => ?_⟩
        rcases hPp.inf_le.mp (by rw [hinf]; exact bot_le) with h1 | h2
        · exfalso; exact hnot12 (le_trans h1 hP2)
        · exact h2

theorem prove_claim_12 : claim_12 := by
  intro R _ I hI0 hI1
  let E := ESubmoduleOfIdeal R I
  have hE := ESubmoduleOfIdeal_mul R I
  have heq_dim : ringKrullDim (RJoinI R I) = ringKrullDim R := by
    have h6 := prove_claim_6 R E hE
    have h1 : ringKrullDim (RJoinI R I) = ringKrullDim (RJoinE R E hE) :=
      ringKrullDim_eq_of_ringEquiv (RJoinIEquivRJoinE R I)
    have h2 : ringKrullDim (RPlusE R E hE) = ringKrullDim R :=
      ringKrullDim_eq_of_ringEquiv (RPlusEOfIdealEquiv R I).symm
    rw [h1, h6.2.2.1, h6.2.2.2, h2, max_self]
  have hnoeth : IsNoetherianRing R ↔ IsNoetherianRing (RJoinI R I) := by
    have h7 := (prove_claim_7 R E hE).out 1 3
    have hRE : IsNoetherianRing R ↔ IsNoetherianRing (RPlusE R E hE) :=
      ⟨fun _ => isNoetherianRing_of_ringEquiv R (RPlusEOfIdealEquiv R I),
       fun _ => isNoetherianRing_of_ringEquiv (RPlusE R E hE) (RPlusEOfIdealEquiv R I).symm⟩
    have hJ : IsNoetherianRing (RJoinI R I) ↔ IsNoetherianRing (RJoinE R E hE) :=
      ⟨fun _ => isNoetherianRing_of_ringEquiv (RJoinI R I) (RJoinIEquivRJoinE R I),
       fun _ => isNoetherianRing_of_ringEquiv (RJoinE R E hE) (RJoinIEquivRJoinE R I).symm⟩
    rw [hJ, ← h7]
    exact ⟨fun h => ⟨h, hRE.mp h⟩, And.left⟩
  have hRJoin_eq : RJoinIInTR R I = RJoinEInTR R E hE := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨r, i, hi, rfl, rfl⟩
      exact ⟨r, algebraMap R (FractionRing R) i, ⟨i, hi, rfl⟩, rfl, map_add _ _ _⟩
    · rintro ⟨r, _, ⟨i, hi, rfl⟩, rfl, rfl⟩
      exact ⟨r, i, hi, rfl, (map_add _ _ _).symm⟩
  have hRPlus_eq : RPlusE R E hE = (algebraMap R (FractionRing R)).range := by
    ext z
    constructor
    · rintro ⟨r, _, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨r + i, map_add _ _ _⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r, 0, E.zero_mem, by simp⟩
  have hProd_eq : RProdRInTR R = RProdRPlusEInTR R E hE := by
    rw [RProdRInTR, RProdRPlusEInTR, hRPlus_eq]
  have hic_RPlus : (integralClosure (RPlusE R E hE) (FractionRing R)).toSubring =
      (integralClosure R (FractionRing R)).toSubring := by
    ext x
    change IsIntegral (RPlusE R E hE) x ↔ IsIntegral R x
    constructor
    · rintro ⟨p, hpMon, hpEval⟩
      refine ⟨p.map (RPlusEOfIdealEquiv R I).symm.toRingHom, hpMon.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap R (FractionRing R)).comp (RPlusEOfIdealEquiv R I).symm.toRingHom =
          algebraMap (RPlusE R E hE) (FractionRing R) := by
        ext z
        exact congrArg Subtype.val ((RPlusEOfIdealEquiv R I).apply_symm_apply z)
      rw [hcomp]; exact hpEval
    · rintro ⟨p, hpMon, hpEval⟩
      refine ⟨p.map (RPlusEOfIdealEquiv R I).toRingHom, hpMon.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hpEval
  have h9 := prove_claim_9 R E hE
  have hfinRPlus : Module.Finite R (RPlusESubalgebra R E hE) := by
    rw [Module.finite_def]
    refine ⟨{1}, ?_⟩
    rw [eq_top_iff]
    rintro ⟨z, r, _, ⟨i, hi, rfl⟩, rfl⟩ _
    have hmem : (1 : RPlusESubalgebra R E hE) ∈ Submodule.span R ({1} : Finset (RPlusESubalgebra R E hE)) :=
      Submodule.subset_span (by simp)
    have hiE : algebraMap R (FractionRing R) i ∈ E := ⟨i, hi, rfl⟩
    have heq : (r + i) • (1 : RPlusESubalgebra R E hE) =
        ⟨algebraMap R (FractionRing R) r + Algebra.linearMap R (FractionRing R) i,
          ⟨r, Algebra.linearMap R (FractionRing R) i, hiE, rfl⟩⟩ := by
      apply Subtype.ext
      change (r + i) • (1 : FractionRing R) = _
      rw [Algebra.smul_def, mul_one, map_add]; rfl
    rw [← heq]
    exact Submodule.smul_mem _ (r + i) hmem
  refine ⟨heq_dim, hnoeth, ⟨?_, ?_⟩, ?_⟩
  · rw [h9.1.2.2 hfinRPlus, hic_RPlus]
  · rw [hRJoin_eq, h9.1.1, h9.1.2.1, hic_RPlus]
  · rintro ⟨e, heI, heReg⟩
    have heECap : e ∈ ECapR R E := ⟨e, heI, rfl⟩
    have h9b := h9.2 ⟨e, heECap, heReg⟩
    have hc_prod : (completeIntegralClosure (RProdRInTR R) (FractionRing R × FractionRing R)).toSubring =
        (completeIntegralClosure R (FractionRing R)).toSubring.prod
          (completeIntegralClosure R (FractionRing R)).toSubring := by
      ext ⟨x, y⟩
      change IsAlmostIntegral (RProdRInTR R) (x, y) ↔
        IsAlmostIntegral R x ∧ IsAlmostIntegral R y
      constructor
      · rintro ⟨⟨⟨d₁, d₂⟩, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩, hdReg, hdn⟩
        dsimp only at hr₁ hr₂
        have hr₁_reg : r₁ ∈ nonZeroDivisors R := by
          rw [mem_nonZeroDivisors_iff_right]
          intro c hc
          have hc' : (⟨(algebraMap R (FractionRing R) c, 0), ⟨⟨c, rfl⟩, ⟨0, map_zero _⟩⟩⟩ : RProdRInTR R) *
              ⟨(d₁, d₂), ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩⟩ = 0 := by
            apply Subtype.ext; apply Prod.ext
            · change algebraMap R (FractionRing R) c * d₁ = 0
              rw [← hr₁, ← map_mul, hc, map_zero]
            · change 0 * d₂ = 0; ring
          have h0 := (mem_nonZeroDivisors_iff_right.mp hdReg) _ hc'
          exact IsFractionRing.injective R (FractionRing R) (by simpa using congrArg (fun p => p.1.1) h0)
        have hr₂_reg : r₂ ∈ nonZeroDivisors R := by
          rw [mem_nonZeroDivisors_iff_right]
          intro c hc
          have hc' : (⟨(0, algebraMap R (FractionRing R) c), ⟨⟨0, map_zero _⟩, ⟨c, rfl⟩⟩⟩ : RProdRInTR R) *
              ⟨(d₁, d₂), ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩⟩ = 0 := by
            apply Subtype.ext; apply Prod.ext
            · change 0 * d₁ = 0; ring
            · change algebraMap R (FractionRing R) c * d₂ = 0
              rw [← hr₂, ← map_mul, hc, map_zero]
          have h0 := (mem_nonZeroDivisors_iff_right.mp hdReg) _ hc'
          exact IsFractionRing.injective R (FractionRing R) (by simpa using congrArg (fun p => p.1.2) h0)
        refine ⟨⟨r₁, hr₁_reg, fun n => ?_⟩, ⟨r₂, hr₂_reg, fun n => ?_⟩⟩
        · rcases hdn n with ⟨⟨⟨a₁, a₂⟩, ⟨u₁, hu₁⟩, _⟩, ha⟩
          refine ⟨u₁, ?_⟩
          have h1 : a₁ = d₁ * x ^ n := congrArg Prod.fst ha
          change algebraMap R (FractionRing R) u₁ = r₁ • x ^ n
          rw [Algebra.smul_def, hr₁, ← h1, hu₁]
        · rcases hdn n with ⟨⟨⟨a₁, a₂⟩, _, ⟨u₂, hu₂⟩⟩, ha⟩
          refine ⟨u₂, ?_⟩
          have h2 : a₂ = d₂ * y ^ n := congrArg Prod.snd ha
          change algebraMap R (FractionRing R) u₂ = r₂ • y ^ n
          rw [Algebra.smul_def, hr₂, ← h2, hu₂]
      · rintro ⟨⟨r₁, hr₁, hx⟩, ⟨r₂, hr₂, hy⟩⟩
        have hdReg : (⟨(algebraMap R (FractionRing R) r₁, algebraMap R (FractionRing R) r₂),
            ⟨⟨r₁, rfl⟩, ⟨r₂, rfl⟩⟩⟩ : RProdRInTR R) ∈ nonZeroDivisors (RProdRInTR R) := by
          rw [mem_nonZeroDivisors_iff_right]
          intro z hz
          have hu : IsUnit (algebraMap R (FractionRing R) r₁, algebraMap R (FractionRing R) r₂) :=
            Prod.isUnit_iff.mpr ⟨IsLocalization.map_units (FractionRing R) ⟨r₁, hr₁⟩,
              IsLocalization.map_units (FractionRing R) ⟨r₂, hr₂⟩⟩
          apply Subtype.ext
          exact hu.mul_right_cancel (by simpa using congrArg Subtype.val hz)
        refine ⟨⟨(algebraMap R (FractionRing R) r₁, algebraMap R (FractionRing R) r₂),
            ⟨⟨r₁, rfl⟩, ⟨r₂, rfl⟩⟩⟩, hdReg, fun n => ?_⟩
        rcases hx n with ⟨a₁, ha₁⟩
        rcases hy n with ⟨a₂, ha₂⟩
        refine ⟨⟨(algebraMap R (FractionRing R) a₁, algebraMap R (FractionRing R) a₂),
            ⟨⟨a₁, rfl⟩, ⟨a₂, rfl⟩⟩⟩, ?_⟩
        apply Prod.ext
        · change algebraMap R (FractionRing R) a₁ = algebraMap R (FractionRing R) r₁ * x ^ n
          simpa [Algebra.smul_def] using ha₁
        · change algebraMap R (FractionRing R) a₂ = algebraMap R (FractionRing R) r₂ * y ^ n
          simpa [Algebra.smul_def] using ha₂
    refine ⟨?_, ?_, hc_prod⟩
    · rw [hRJoin_eq]; exact h9b.1
    · rw [hRJoin_eq, h9b.2.2, ← hProd_eq, hc_prod]

theorem prove_claim_13 : claim_13 := by
  intro R _ I hI0 hI1 J
  have hJ1_prod : J1I R I J = Ideal.comap (uPrimeI R I) (Ideal.prod J ⊤) := by
    ext ⟨⟨a, b⟩, hab⟩; simp [J1I, vPrimeI, uPrimeI, Ideal.mem_comap, Ideal.mem_prod]
  have hJ1_sup : J1I R I J = Ideal.comap (uPrimeI R I) (Ideal.prod J (J ⊔ I)) := by
    ext ⟨⟨a, b⟩, ⟨r, i, hi, h1, h2⟩⟩
    dsimp only at h1 h2
    simp only [J1I, vPrimeI, uPrimeI, Ideal.mem_comap, Ideal.mem_prod, RingHom.comp_apply,
      Subring.coe_subtype, RingHom.coe_fst]
    constructor
    · intro ha
      refine ⟨ha, ?_⟩
      rw [h2, ← h1]
      exact Submodule.add_mem _ (Ideal.mem_sup_left ha) (Ideal.mem_sup_right hi)
    · exact And.left
  have hJ1_set : (J1I R I J : Set (RJoinI R I)) =
      {x : RJoinI R I | ∃ j ∈ J, ∃ i ∈ I, x.1.1 = j ∧ x.1.2 = j + i} := by
    ext ⟨⟨a, b⟩, ⟨r, i, hi, h1, h2⟩⟩
    dsimp only at h1 h2
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq, J1I, Ideal.mem_comap, vPrimeI,
      RingHom.comp_apply, Subring.coe_subtype, RingHom.coe_fst]
    constructor
    · intro ha; exact ⟨a, ha, i, hi, rfl, by rw [h2, h1]⟩
    · rintro ⟨j, hj, i', _, h1', _⟩; rw [h1']; exact hj
  have hJ2_set : (J2I R I J : Set (RJoinI R I)) =
      {x : RJoinI R I | ∃ j ∈ J, ∃ i ∈ I, x.1.1 = j + i ∧ x.1.2 = j} := by
    ext ⟨⟨a, b⟩, ⟨r, i, hi, h1, h2⟩⟩
    dsimp only at h1 h2
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq, J2I, Ideal.mem_comap, uPrimeI,
      Subring.coe_subtype, Ideal.mem_prod, Submodule.mem_top, true_and]
    constructor
    · intro hb; exact ⟨b, hb, -i, I.neg_mem hi, by linear_combination h1 - h2, rfl⟩
    · rintro ⟨j, hj, _, _, _, h2'⟩; rw [h2']; exact hj
  have hJI_prod : JI R I J = Ideal.comap (uPrimeI R I) (Ideal.prod J J) := by
    ext ⟨⟨a, b⟩, hab⟩
    simp [JI, J1I, J2I, vPrimeI, uPrimeI, Ideal.mem_comap, Ideal.mem_prod]
  have hJI_set1 : (JI R I J : Set (RJoinI R I)) =
      {x : RJoinI R I | ∃ j ∈ J, ∃ i' ∈ I ⊓ J, x.1.1 = j ∧ x.1.2 = j + i'} := by
    ext ⟨⟨a, b⟩, ⟨r, i, hi, h1, h2⟩⟩
    dsimp only at h1 h2
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq, hJI_prod, Ideal.mem_comap, uPrimeI,
      Subring.coe_subtype, Ideal.mem_prod, Submodule.mem_inf]
    constructor
    · rintro ⟨ha, hb⟩
      refine ⟨a, ha, b - a, ⟨?_, J.sub_mem hb ha⟩, rfl, by ring⟩
      have : b - a = i := by linear_combination h2 - h1
      rw [this]; exact hi
    · rintro ⟨j, hj, i', ⟨_, hi'J⟩, h1', h2'⟩
      rw [h1', h2']
      exact ⟨hj, J.add_mem hj hi'J⟩
  have hJI_set2 : (JI R I J : Set (RJoinI R I)) =
      {x : RJoinI R I | x.1.1 ∈ J ∧ x.1.2 ∈ J ∧ x.1.1 - x.1.2 ∈ I} := by
    ext ⟨⟨a, b⟩, ⟨r, i, hi, h1, h2⟩⟩
    dsimp only at h1 h2
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq, hJI_prod, Ideal.mem_comap, uPrimeI,
      Subring.coe_subtype, Ideal.mem_prod]
    constructor
    · rintro ⟨ha, hb⟩
      refine ⟨ha, hb, ?_⟩
      have : a - b = -i := by linear_combination h1 - h2
      rw [this]; exact I.neg_mem hi
    · rintro ⟨ha, hb, _⟩; exact ⟨ha, hb⟩
  have hJ0_set : (J0I R I J : Set (RJoinI R I)) =
      {x : RJoinI R I | ∃ j ∈ J, ∃ i'' ∈ J * I, x.1.1 = j ∧ x.1.2 = j + i''} := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq, J0I]
    constructor
    · intro hmem
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨j, hj, rfl⟩
        exact ⟨j, hj, 0, Ideal.zero_mem _, rfl, by simp [deltaI]⟩
      · exact ⟨0, J.zero_mem, 0, Ideal.zero_mem _, rfl, by simp⟩
      · rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ _ _ ⟨j₁, hj₁, k₁, hk₁, ha₁, hb₁⟩ ⟨j₂, hj₂, k₂, hk₂, ha₂, hb₂⟩
        dsimp only at ha₁ hb₁ ha₂ hb₂
        refine ⟨j₁ + j₂, J.add_mem hj₁ hj₂, k₁ + k₂, (J * I).add_mem hk₁ hk₂,
          by change a₁ + a₂ = _; rw [ha₁, ha₂], by change b₁ + b₂ = _; rw [hb₁, hb₂]; ring⟩
      · rintro ⟨⟨r, s⟩, ⟨r', i, hi, hr', hs⟩⟩ ⟨⟨a₁, b₁⟩, h₁⟩ _ ⟨j₁, hj₁, k₁, hk₁, ha₁, hb₁⟩
        dsimp only at hr' hs ha₁ hb₁
        subst hr'
        refine ⟨r * j₁, J.mul_mem_left r hj₁, r * k₁ + j₁ * i + i * k₁, ?_,
          by change r * a₁ = _; rw [ha₁], by change s * b₁ = _; rw [hs, hb₁]; ring⟩
        exact (J * I).add_mem ((J * I).add_mem ((J * I).mul_mem_left r hk₁)
          (Ideal.mul_mem_mul hj₁ hi)) ((J * I).mul_mem_left i hk₁)
    · rcases x with ⟨⟨a, b⟩, hab⟩
      rintro ⟨j, hj, k, hk, h1, h2⟩
      dsimp only at h1 h2
      have hkI : k ∈ I := Ideal.mul_le_right hk
      have hdecomp : (⟨(a, b), hab⟩ : RJoinI R I) =
          deltaI R I j + ⟨(0, k), ⟨0, k, hkI, rfl, by ring⟩⟩ := by
        apply Subtype.ext; apply Prod.ext
        · change a = j + 0; rw [h1]; ring
        · change b = j + k; exact h2
      rw [hdecomp]
      apply Ideal.add_mem
      · exact Ideal.mem_map_of_mem (deltaI R I) hj
      · have hzero : ∀ m, m ∈ J * I → ∃ hmI : m ∈ I,
            (⟨(0, m), ⟨0, m, hmI, rfl, by ring⟩⟩ : RJoinI R I) ∈ Ideal.map (deltaI R I) J := by
          intro m hm
          rw [← Ideal.smul_eq_mul] at hm
          refine Submodule.smul_induction_on hm ?_ ?_
          · intro j' hj' i' hi'
            refine ⟨I.mul_mem_left j' hi', ?_⟩
            have hmul : (⟨(0, j' • i'), ⟨0, j' • i', I.mul_mem_left j' hi', rfl, by ring⟩⟩ : RJoinI R I) =
                ⟨(0, i'), ⟨0, i', hi', rfl, by ring⟩⟩ * deltaI R I j' := by
              apply Subtype.ext; apply Prod.ext
              · simp [deltaI]
              · change j' • i' = i' * j'; rw [smul_eq_mul]; ring
            rw [hmul]
            exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem (deltaI R I) hj')
          · rintro x y ⟨hxI, hxmem⟩ ⟨hyI, hymem⟩
            refine ⟨I.add_mem hxI hyI, ?_⟩
            have hadd : (⟨(0, x + y), ⟨0, x + y, I.add_mem hxI hyI, rfl, by ring⟩⟩ : RJoinI R I) =
                ⟨(0, x), ⟨0, x, hxI, rfl, by ring⟩⟩ + ⟨(0, y), ⟨0, y, hyI, rfl, by ring⟩⟩ := by
              apply Subtype.ext; apply Prod.ext <;> simp
            rw [hadd]
            exact Ideal.add_mem _ hxmem hymem
        rcases hzero k hk with ⟨_, hmem⟩
        exact hmem
  have hJ0_le : J0I R I J ≤ JI R I J := by
    rw [J0I, Ideal.map_le_iff_le_comap]
    intro j hj
    exact ⟨hj, ⟨Submodule.mem_top, hj⟩⟩
  refine ⟨⟨hJ1_prod, hJ1_sup, hJ1_set, ?_⟩, hJ2_set, ⟨hJI_prod, hJI_set1, hJI_set2⟩, hJ0_set,
      hJ0_le, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · ext ⟨a, b⟩
    simp only [Set.mem_image, SetLike.mem_coe, Ideal.mem_prod]
    constructor
    · rintro ⟨⟨⟨a', b'⟩, ⟨r, i, hi, h1, h2⟩⟩, ha', heq⟩
      dsimp only at h1 h2
      have ha : a' = a := congrArg Prod.fst heq
      have hb : b' = b := congrArg Prod.snd heq
      subst ha; subst hb
      have h1' : a' ∈ I := ha'
      refine ⟨h1', ?_⟩
      rw [h2, ← h1]; exact I.add_mem h1' hi
    · rintro ⟨ha, hb⟩
      exact ⟨⟨(a, b), ⟨a, b - a, I.sub_mem hb ha, rfl, by ring⟩⟩, ha, rfl⟩
  · constructor
    · intro heq i hi
      have hmem : (⟨(0, i), ⟨0, i, hi, rfl, by ring⟩⟩ : RJoinI R I) ∈ J1I R I J := J.zero_mem
      rw [heq] at hmem
      exact hmem.2
    · intro hle
      ext ⟨⟨a, b⟩, ⟨r, i, hi, h1, h2⟩⟩
      dsimp only at h1 h2
      simp only [J1I, J2I, Ideal.mem_comap, vPrimeI, uPrimeI, RingHom.comp_apply,
        Subring.coe_subtype, RingHom.coe_fst, Ideal.mem_prod, Submodule.mem_top, true_and]
      rw [h2, ← h1]
      constructor
      · intro ha; exact J.add_mem ha (hle hi)
      · intro hab; simpa using J.sub_mem hab (hle hi)
  · intro hcop
    have hinf_eq : I ⊓ J = J * I := by
      apply le_antisymm
      · intro x ⟨hxI, hxJ⟩
        have h1 : (1 : R) ∈ I ⊔ J := by rw [hcop]; exact Submodule.mem_top
        rcases Submodule.mem_sup.mp h1 with ⟨a, haI, b, hbJ, hab⟩
        have hx : x = x * a + b * x := by linear_combination -x * hab
        rw [hx]
        exact (J * I).add_mem (Ideal.mul_mem_mul hxJ haI) (Ideal.mul_mem_mul hbJ hxI)
      · exact le_inf Ideal.mul_le_right Ideal.mul_le_left
    apply le_antisymm hJ0_le
    intro x hx
    have hx' : x ∈ (JI R I J : Set (RJoinI R I)) := hx
    rw [hJI_set1, hinf_eq, ← hJ0_set] at hx'
    exact hx'
  · ext r; rfl
  · ext r; simp [J2I, uPrimeI, deltaI, Ideal.mem_comap, Ideal.mem_prod]
  · apply le_antisymm
    · exact le_trans (Ideal.comap_mono hJ0_le) (le_of_eq (by ext r; simp [JI, J1I, J2I, vPrimeI, uPrimeI, deltaI, Ideal.mem_comap, Ideal.mem_prod]))
    · intro j hj; exact Ideal.mem_map_of_mem (deltaI R I) hj
  · ext r; simp [JI, J1I, J2I, vPrimeI, uPrimeI, deltaI, Ideal.mem_comap, Ideal.mem_prod]

private lemma RJoinI_isIntegral_prod (R : Type) [CommRing R] (I : Ideal R) :
    (uPrimeI R I).IsIntegral := by
  intro ⟨a, b⟩
  let u₁ : RJoinI R I := deltaI R I a
  let u₂ : RJoinI R I := deltaI R I b
  refine ⟨(Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂),
    (Polynomial.monic_X_sub_C u₁).mul (Polynomial.monic_X_sub_C u₂), ?_⟩
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
  apply Prod.ext
  · change (a - a) * (a - b) = 0; ring
  · change (b - a) * (b - b) = 0; ring

private lemma deltaI_isIntegral (R : Type) [CommRing R] (I : Ideal R) :
    (deltaI R I).IsIntegral := by
  intro ⟨⟨a, b⟩, hab⟩
  refine ⟨(Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b),
    (Polynomial.monic_X_sub_C a).mul (Polynomial.monic_X_sub_C b), ?_⟩
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
  apply Subtype.ext; apply Prod.ext
  · change (a - a) * (a - b) = 0; ring
  · change (b - a) * (b - b) = 0; ring

private noncomputable def residueFieldEquivJ1 (R : Type) [CommRing R] (I P : Ideal R) [P.IsPrime] :
    P.ResidueField ≃+* (J1I R I P).ResidueField :=
  let f₁ : P.ResidueField →+* (J1I R I P).ResidueField :=
    Ideal.ResidueField.map P (J1I R I P) (deltaI R I) (by ext r; rfl)
  let f₂ : (J1I R I P).ResidueField →+* P.ResidueField :=
    Ideal.ResidueField.map (J1I R I P) P (vPrimeI R I) (by ext x; rfl)
  RingEquiv.ofRingHom f₁ f₂
    (by
      apply Ideal.ResidueField.ringHom_ext
      ext x
      change f₁ (f₂ (algebraMap (RJoinI R I) (J1I R I P).ResidueField x)) =
        algebraMap (RJoinI R I) (J1I R I P).ResidueField x
      dsimp only [f₁, f₂]
      rw [Ideal.ResidueField.map_algebraMap, Ideal.ResidueField.map_algebraMap]
      have hdiff : x - deltaI R I (vPrimeI R I x) ∈ J1I R I P := by
        change x.1.1 - x.1.1 ∈ P; simp
      have hker : algebraMap (RJoinI R I) (J1I R I P).ResidueField
          (x - deltaI R I (vPrimeI R I x)) = 0 := by
        rw [← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]
        exact hdiff
      rw [map_sub, sub_eq_zero] at hker
      exact hker.symm)
    (by
      apply Ideal.ResidueField.ringHom_ext
      ext r
      simp [f₁, f₂, Ideal.ResidueField.map_algebraMap, deltaI, vPrimeI])

private noncomputable def residueFieldEquivJ2 (R : Type) [CommRing R] (I P : Ideal R) [P.IsPrime] :
    P.ResidueField ≃+* (J2I R I P).ResidueField :=
  have hJ2eq : J2I R I P = Ideal.comap (pi2JoinI R I) P := by
    ext ⟨⟨a, b⟩, hab⟩; simp [J2I, pi2JoinI, uPrimeI, Ideal.mem_comap, Ideal.mem_prod]
  let f₁ : P.ResidueField →+* (J2I R I P).ResidueField :=
    Ideal.ResidueField.map P (J2I R I P) (deltaI R I) (by
      ext r; simp [J2I, uPrimeI, deltaI, Ideal.mem_comap, Ideal.mem_prod])
  let f₂ : (J2I R I P).ResidueField →+* P.ResidueField :=
    Ideal.ResidueField.map (J2I R I P) P (pi2JoinI R I) hJ2eq
  RingEquiv.ofRingHom f₁ f₂
    (by
      apply Ideal.ResidueField.ringHom_ext
      ext x
      change f₁ (f₂ (algebraMap (RJoinI R I) (J2I R I P).ResidueField x)) =
        algebraMap (RJoinI R I) (J2I R I P).ResidueField x
      dsimp only [f₁, f₂]
      rw [Ideal.ResidueField.map_algebraMap, Ideal.ResidueField.map_algebraMap]
      have hdiff : x - deltaI R I (pi2JoinI R I x) ∈ J2I R I P := by
        rw [hJ2eq]; change x.1.2 - x.1.2 ∈ P; simp
      have hker : algebraMap (RJoinI R I) (J2I R I P).ResidueField
          (x - deltaI R I (pi2JoinI R I x)) = 0 := by
        rw [← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]
        exact hdiff
      rw [map_sub, sub_eq_zero] at hker
      exact hker.symm)
    (by
      apply Ideal.ResidueField.ringHom_ext
      ext r
      simp [f₁, f₂, Ideal.ResidueField.map_algebraMap, deltaI, pi2JoinI])

private lemma localizationAtPrime_prod_snd (R : Type) [CommRing R] (P : Ideal R) [P.IsPrime] :
    Nonempty (Localization.AtPrime (Ideal.prod (⊤ : Ideal R) P) ≃+* Localization.AtPrime P) := by
  let Q := Ideal.prod (⊤ : Ideal R) P
  have : Q.IsPrime := Ideal.isPrime_ideal_prod_top'
  have hmap : ∀ y : Q.primeCompl, IsUnit (algebraMap R (Localization.AtPrime P) (RingHom.snd R R y.1)) := by
    rintro ⟨⟨a, b⟩, hy⟩
    have hb : b ∈ P.primeCompl := fun h => hy ⟨Submodule.mem_top, h⟩
    exact IsLocalization.map_units (M := P.primeCompl) (Localization.AtPrime P) ⟨b, hb⟩
  let φ : Localization.AtPrime Q →+* Localization.AtPrime P :=
    IsLocalization.lift (M := Q.primeCompl) (g := (algebraMap R (Localization.AtPrime P)).comp (RingHom.snd R R)) hmap
  let ψ : Localization.AtPrime P →+* Localization.AtPrime Q :=
    IsLocalization.lift (M := P.primeCompl)
      (g := (algebraMap (R × R) (Localization.AtPrime Q)).comp (RingHom.prod (RingHom.id R) (RingHom.id R)))
      (fun ⟨s, hs⟩ =>
        have hss : (s, s) ∈ Q.primeCompl := fun h => hs h.2
        IsLocalization.map_units (M := Q.primeCompl) (Localization.AtPrime Q) ⟨(s, s), hss⟩)
  refine ⟨RingEquiv.ofRingHom φ ψ ?_ ?_⟩
  · apply IsLocalization.ringHom_ext P.primeCompl
    ext r
    change φ (ψ (algebraMap R (Localization.AtPrime P) r)) = algebraMap R (Localization.AtPrime P) r
    dsimp only [φ, ψ]
    rw [IsLocalization.lift_eq]
    change (IsLocalization.lift hmap) (algebraMap (R × R) (Localization.AtPrime Q) (r, r)) = _
    rw [IsLocalization.lift_eq]
    rfl
  · apply IsLocalization.ringHom_ext Q.primeCompl
    ext ⟨a, b⟩
    change ψ (φ (algebraMap (R × R) (Localization.AtPrime Q) (a, b))) =
      algebraMap (R × R) (Localization.AtPrime Q) (a, b)
    dsimp only [φ, ψ]
    rw [IsLocalization.lift_eq]
    change IsLocalization.lift _ (algebraMap R (Localization.AtPrime P) b) = _
    rw [IsLocalization.lift_eq]
    change algebraMap (R × R) (Localization.AtPrime Q) (b, b) =
      algebraMap (R × R) (Localization.AtPrime Q) (a, b)
    have hdiff : (a, b) - (b, b) = (a - b, 0) := Prod.ext rfl (sub_self b)
    have hkill : ((0 : R), (1 : R)) * ((a, b) - (b, b)) = 0 := by
      apply Prod.ext <;> simp
    have h01 : ((0 : R), (1 : R)) ∈ Q.primeCompl := fun h =>
      (inferInstance : P.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem P h.2 isUnit_one)
    have hu01 : IsUnit (algebraMap (R × R) (Localization.AtPrime Q) (0, 1)) :=
      IsLocalization.map_units (Localization.AtPrime Q) ⟨(0, 1), h01⟩
    have hsub0 : algebraMap (R × R) (Localization.AtPrime Q) ((a, b) - (b, b)) = 0 := by
      apply hu01.mul_left_cancel
      rw [← map_mul, hkill, map_zero, mul_zero]
    rw [map_sub, sub_eq_zero] at hsub0
    exact hsub0.symm

private lemma localizationAtPrime_RJoinI_J2 (R : Type) [CommRing R] (I P : Ideal R) [P.IsPrime]
    (hnot : ¬ I ≤ P) :
    Nonempty (Localization.AtPrime (J2I R I P) ≃+* Localization.AtPrime (Ideal.prod (⊤ : Ideal R) P)) := by
  let Q := Ideal.prod (⊤ : Ideal R) P
  have hi_ex : ∃ i ∈ I, i ∉ P := by
    by_contra h; push Not at h; exact hnot h
  rcases hi_ex with ⟨i₀, hi₀I, hi₀P⟩
  let e₀ : RJoinI R I := ⟨(0, i₀), ⟨0, i₀, hi₀I, rfl, by ring⟩⟩
  have he₀_notJ2 : e₀ ∉ J2I R I P := fun h => hi₀P h.2
  have he₀_notQ : (e₀ : R × R) ∉ Q := fun h => hi₀P h.2
  let φ : Localization.AtPrime (J2I R I P) →+* Localization.AtPrime Q :=
    Localization.localRingHom (J2I R I P) Q (uPrimeI R I) (by ext x; rfl)
  have hbij : Function.Bijective φ := by
    constructor
    · intro x y hxy
      obtain ⟨⟨a₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective (J2I R I P).primeCompl x
      obtain ⟨⟨a₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective (J2I R I P).primeCompl y
      simp only [φ, Localization.localRingHom_mk'] at hxy
      rw [IsLocalization.eq] at hxy ⊢
      rcases hxy with ⟨⟨c, hcQ⟩, hceq⟩
      have hce₀_mem : c * e₀.1 ∈ RJoinI R I := by
        refine ⟨0, c.2 * i₀, I.mul_mem_left c.2 hi₀I, ?_, ?_⟩
        · change c.1 * 0 = 0; ring
        · change c.2 * i₀ = 0 + c.2 * i₀; ring
      have hce₀_not : (⟨c * e₀.1, hce₀_mem⟩ : RJoinI R I) ∉ J2I R I P := by
        intro hmem
        have hc2 : c.2 ∉ P := fun h => hcQ ⟨Submodule.mem_top, h⟩
        have hmul : c.2 * i₀ ∈ P := hmem.2
        rcases (inferInstance : P.IsPrime).mem_or_mem hmul with h1 | h2
        · exact hc2 h1
        · exact hi₀P h2
      refine ⟨⟨⟨c * e₀.1, hce₀_mem⟩, hce₀_not⟩, ?_⟩
      apply Subtype.ext
      change c * e₀.1 * (s₂.1.1 * a₁.1) = c * e₀.1 * (s₁.1.1 * a₂.1)
      have hceq' : c * (s₂.1.1 * a₁.1) = c * (s₁.1.1 * a₂.1) := hceq
      calc c * e₀.1 * (s₂.1.1 * a₁.1)
          = e₀.1 * (c * (s₂.1.1 * a₁.1)) := by ring
        _ = e₀.1 * (c * (s₁.1.1 * a₂.1)) := by rw [hceq']
        _ = c * e₀.1 * (s₁.1.1 * a₂.1) := by ring
    · intro z
      obtain ⟨⟨⟨a, b⟩, ⟨⟨s, t⟩, hstQ⟩⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl z
      have ha_mem : (0, b * i₀) ∈ RJoinI R I := ⟨0, b * i₀, I.mul_mem_left b hi₀I, rfl, by ring⟩
      have hs_mem : (0, t * i₀) ∈ RJoinI R I := ⟨0, t * i₀, I.mul_mem_left t hi₀I, rfl, by ring⟩
      have hs_not : (⟨(0, t * i₀), hs_mem⟩ : RJoinI R I) ∈ (J2I R I P).primeCompl := by
        intro hmem
        have ht : t ∉ P := fun h => hstQ ⟨Submodule.mem_top, h⟩
        rcases (inferInstance : P.IsPrime).mem_or_mem hmem.2 with h1 | h2
        · exact ht h1
        · exact hi₀P h2
      refine ⟨IsLocalization.mk' (M := (J2I R I P).primeCompl) (Localization.AtPrime (J2I R I P))
          ⟨(0, b * i₀), ha_mem⟩ ⟨⟨(0, t * i₀), hs_mem⟩, hs_not⟩, ?_⟩
      simp only [φ, Localization.localRingHom_mk']
      rw [IsLocalization.eq]
      have h01Q : ((0 : R), (1 : R)) ∈ Q.primeCompl := fun h =>
        (inferInstance : P.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem P h.2 isUnit_one)
      refine ⟨⟨(0, 1), h01Q⟩, ?_⟩
      apply Prod.ext
      · simp
      · dsimp only [uPrimeI]; change 1 * (t * (b * i₀)) = 1 * (t * i₀ * b); ring
  exact ⟨RingEquiv.ofBijective φ hbij⟩

theorem prove_claim_14 : claim_14 := by
  intro R _ I hI0 hI1
  have h1a : ∀ (P : Ideal R) [P.IsPrime] (Q : Ideal (RJoinI R I)),
      (Q.IsPrime ∧ Ideal.comap (deltaI R I) Q = P) ↔ (Q = J1I R I P ∨ Q = J2I R I P) := by
    intro P hPp Q
    have hJ1p : (J1I R I P).IsPrime := Ideal.IsPrime.comap (vPrimeI R I)
    have hJ2eq : J2I R I P = Ideal.comap (pi2JoinI R I) P := by
      ext ⟨⟨a, b⟩, hab⟩; simp [J2I, pi2JoinI, uPrimeI, Ideal.mem_comap, Ideal.mem_prod]
    have hJ2p : (J2I R I P).IsPrime := by rw [hJ2eq]; exact Ideal.IsPrime.comap (pi2JoinI R I)
    have h13 := prove_claim_13 R I hI0 hI1 P
    constructor
    · rintro ⟨hQp, hQover⟩
      have hOinf : O1I R I ⊓ O2I R I ≤ Q := by
        rintro ⟨⟨a, b⟩, hab⟩ ⟨h1, h2⟩
        have h0 : (⟨(a, b), hab⟩ : RJoinI R I) = 0 := Subtype.ext (Prod.ext h1 h2)
        rw [h0]; exact Q.zero_mem
      rcases hQp.inf_le.mp hOinf with hO1 | hO2
      · left
        ext ⟨⟨a, b⟩, ⟨r, i, hi, h1, h2⟩⟩
        dsimp only at h1 h2
        have hdiff : (⟨(a, b), ⟨r, i, hi, h1, h2⟩⟩ : RJoinI R I) - deltaI R I a ∈ O1I R I := by
          change a - a = 0; ring
        have hdiffQ : (⟨(a, b), ⟨r, i, hi, h1, h2⟩⟩ : RJoinI R I) - deltaI R I a ∈ Q := hO1 hdiff
        simp only [J1I, Ideal.mem_comap, vPrimeI, RingHom.comp_apply, Subring.coe_subtype, RingHom.coe_fst]
        rw [← hQover, Ideal.mem_comap]
        constructor
        · intro hx; simpa using Q.sub_mem hx hdiffQ
        · intro ha; simpa using Q.add_mem hdiffQ ha
      · right
        ext ⟨⟨a, b⟩, ⟨r, i, hi, h1, h2⟩⟩
        dsimp only at h1 h2
        have hdiff : (⟨(a, b), ⟨r, i, hi, h1, h2⟩⟩ : RJoinI R I) - deltaI R I b ∈ O2I R I := by
          change b - b = 0; ring
        have hdiffQ : (⟨(a, b), ⟨r, i, hi, h1, h2⟩⟩ : RJoinI R I) - deltaI R I b ∈ Q := hO2 hdiff
        rw [hJ2eq, Ideal.mem_comap, ← hQover, Ideal.mem_comap]
        change (⟨(a, b), ⟨r, i, hi, h1, h2⟩⟩ : RJoinI R I) ∈ Q ↔ deltaI R I b ∈ Q
        constructor
        · intro hx; simpa using Q.sub_mem hx hdiffQ
        · intro hb; simpa using Q.add_mem hdiffQ hb
    · rintro (rfl | rfl)
      · exact ⟨hJ1p, h13.2.2.2.2.2.2.2.1⟩
      · exact ⟨hJ2p, h13.2.2.2.2.2.2.2.2.1⟩
  have hrad : ∀ (P : Ideal R) [P.IsPrime], JI R I P = (J0I R I P).radical := by
    intro P hPp
    have h13 := prove_claim_13 R I hI0 hI1 P
    have hJ1p : (J1I R I P).IsPrime := Ideal.IsPrime.comap (vPrimeI R I)
    have hJ2eq : J2I R I P = Ideal.comap (pi2JoinI R I) P := by
      ext ⟨⟨a, b⟩, hab⟩; simp [J2I, pi2JoinI, uPrimeI, Ideal.mem_comap, Ideal.mem_prod]
    have hJ2p : (J2I R I P).IsPrime := by rw [hJ2eq]; exact Ideal.IsPrime.comap (pi2JoinI R I)
    rw [Ideal.radical_eq_sInf]
    apply le_antisymm
    · refine le_sInf fun Q ⟨hJ0Q, hQp⟩ => ?_
      have hPQ : P ≤ Ideal.comap (deltaI R I) Q := Ideal.map_le_iff_le_comap.mp hJ0Q
      have hOinf : O1I R I ⊓ O2I R I ≤ Q := by
        rintro ⟨⟨a, b⟩, hab⟩ ⟨h1, h2⟩
        have h0 : (⟨(a, b), hab⟩ : RJoinI R I) = 0 := Subtype.ext (Prod.ext h1 h2)
        rw [h0]; exact Q.zero_mem
      rcases hQp.inf_le.mp hOinf with hO1 | hO2
      · intro x hx
        have hx1 : x ∈ J1I R I P := hx.1
        have hda : deltaI R I x.1.1 ∈ Q := hPQ hx1
        have hdiff : x - deltaI R I x.1.1 ∈ O1I R I := by change x.1.1 - x.1.1 = 0; ring
        simpa using Q.add_mem (hO1 hdiff) hda
      · intro x hx
        have hx2 : x ∈ J2I R I P := hx.2
        have hdb : deltaI R I x.1.2 ∈ Q := hPQ hx2.2
        have hdiff : x - deltaI R I x.1.2 ∈ O2I R I := by change x.1.2 - x.1.2 = 0; ring
        simpa using Q.add_mem (hO2 hdiff) hdb
    · exact le_inf (sInf_le ⟨le_trans h13.2.2.2.2.1 inf_le_left, hJ1p⟩)
        (sInf_le ⟨le_trans h13.2.2.2.2.1 inf_le_right, hJ2p⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P hPp
    have h13 := prove_claim_13 R I hI0 hI1 P
    refine ⟨h1a P, ?_, ?_, ?_⟩
    · intro hIP
      have h12 : J1I R I P = J2I R I P := h13.2.2.2.2.2.1.mpr hIP
      refine ⟨h12, ?_, hrad P, ⟨residueFieldEquivJ1 R I P⟩⟩
      simp [JI, h12]
    · intro hnot
      have hne : J1I R I P ≠ J2I R I P := fun h => hnot (h13.2.2.2.2.2.1.mp h)
      refine ⟨hne, hrad P, ⟨residueFieldEquivJ1 R I P⟩, ⟨residueFieldEquivJ2 R I P⟩⟩
    · intro hPm
      have hJ1p : (J1I R I P).IsPrime := Ideal.IsPrime.comap (vPrimeI R I)
      have hJ2eq : J2I R I P = Ideal.comap (pi2JoinI R I) P := by
        ext ⟨⟨a, b⟩, hab⟩; simp [J2I, pi2JoinI, uPrimeI, Ideal.mem_comap, Ideal.mem_prod]
      have hJ2p : (J2I R I P).IsPrime := by rw [hJ2eq]; exact Ideal.IsPrime.comap (pi2JoinI R I)
      refine ⟨Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (deltaI R I) (deltaI_isIntegral R I) (J1I R I P)
          (by rw [h13.2.2.2.2.2.2.2.1]; exact hPm),
        Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (deltaI R I) (deltaI_isIntegral R I) (J2I R I P)
          (by rw [h13.2.2.2.2.2.2.2.2.1]; exact hPm)⟩
  · intro hlocR
    let M := IsLocalRing.maximalIdeal R
    have hMm : M.IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
    have hMp : M.IsPrime := hMm.isPrime
    have hIM : I ≤ M := IsLocalRing.le_maximalIdeal hI1
    have h13 := prove_claim_13 R I hI0 hI1 M
    have h12 : J1I R I M = J2I R I M := h13.2.2.2.2.2.1.mpr hIM
    have hJM : JI R I M = J1I R I M := by simp [JI, h12]
    have hJ1m : (J1I R I M).IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (deltaI R I) (deltaI_isIntegral R I) (J1I R I M)
        (by rw [h13.2.2.2.2.2.2.2.1]; exact hMm)
    have huniq : ∃! Q : Ideal (RJoinI R I), Q.IsMaximal := by
      refine ⟨J1I R I M, hJ1m, fun Q hQm => ?_⟩
      have hQm_comap : (Ideal.comap (deltaI R I) Q).IsMaximal :=
        Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (deltaI R I) (deltaI_isIntegral R I) Q
      have hcomap_eq : Ideal.comap (deltaI R I) Q = M :=
        IsLocalRing.eq_maximalIdeal hQm_comap
      have := (h1a M Q).mp ⟨hQm.isPrime, hcomap_eq⟩
      rcases this with rfl | rfl
      · rfl
      · exact h12.symm
    let hlocJ : IsLocalRing (RJoinI R I) := IsLocalRing.of_unique_max_ideal huniq
    refine ⟨hlocJ, ?_, hrad M, hJM⟩
    have hmax := @IsLocalRing.maximalIdeal.isMaximal (RJoinI R I) _ hlocJ
    rw [hJM]
    exact huniq.unique hmax hJ1m
  · constructor
    · intro hR
      refine ⟨fun ⟨⟨a, b⟩, hab⟩ ⟨n, hn⟩ => ?_⟩
      have hn1 : a ^ n = 0 := congrArg (fun x => x.1.1) hn
      have hn2 : b ^ n = 0 := congrArg (fun x => x.1.2) hn
      apply Subtype.ext; exact Prod.ext (IsReduced.eq_zero a ⟨n, hn1⟩) (IsReduced.eq_zero b ⟨n, hn2⟩)
    · intro hJ
      refine ⟨fun r ⟨n, hn⟩ => ?_⟩
      have hdn : (deltaI R I r) ^ n = 0 := by
        apply Subtype.ext; apply Prod.ext <;> exact hn
      exact congrArg (fun x => x.1.1) (IsReduced.eq_zero (deltaI R I r) ⟨n, hdn⟩)
  · intro Q hQp
    constructor
    · intro hnotO1
      dsimp only
      let P : Ideal R := Ideal.comap (deltaI R I) Q
      have hPp : P.IsPrime := Ideal.IsPrime.comap (deltaI R I)
      have h13 := prove_claim_13 R I hI0 hI1 P
      have hQ12 := (h1a P Q).mp ⟨hQp, rfl⟩
      have hQ_eq : Q = J2I R I P := by
        rcases hQ12 with h1 | h2
        · exfalso; apply hnotO1
          rw [h1]; intro x hx
          have hx0 : x.1.1 = 0 := hx
          change x.1.1 ∈ P; rw [hx0]; exact P.zero_mem
        · exact h2
      have hnotIP : ¬ I ≤ P := by
        intro hIP
        have h12 : J1I R I P = J2I R I P := h13.2.2.2.2.2.1.mpr hIP
        apply hnotO1
        rw [hQ_eq, ← h12]; intro x hx
        have hx0 : x.1.1 = 0 := hx
        change x.1.1 ∈ P; rw [hx0]; exact P.zero_mem
      have hne12 : J1I R I P ≠ J2I R I P := fun h => hnotIP (h13.2.2.2.2.2.1.mp h)
      have hQbar_comap : Ideal.comap (uPrimeI R I) (Ideal.prod ⊤ P) = Q := hQ_eq.symm
      have huniqQbar : ∃! Qbar : Ideal (R × R), Qbar.IsPrime ∧ Ideal.comap (uPrimeI R I) Qbar = Q := by
        refine ⟨Ideal.prod ⊤ P, ⟨Ideal.isPrime_ideal_prod_top', hQbar_comap⟩, ?_⟩
        rintro Qbar ⟨hQbarP, hQbarC⟩
        rcases (Ideal.ideal_prod_prime Qbar).mp hQbarP with ⟨p, hpp, rfl⟩ | ⟨q, hqp, rfl⟩
        · exfalso; apply hnotO1
          rw [← hQbarC]
          intro x hx
          have hx0 : x.1.1 = 0 := hx
          exact ⟨by change x.1.1 ∈ p; rw [hx0]; exact p.zero_mem, Submodule.mem_top⟩
        · congr 1
          have hcomap_q : Ideal.comap (deltaI R I) Q = q := by
            rw [← hQbarC]; ext r; simp [Ideal.mem_comap, uPrimeI, deltaI, Ideal.mem_prod]
          exact hcomap_q.symm
      have hloc1 : Nonempty (Localization.AtPrime Q ≃+* Localization.AtPrime (Ideal.prod (⊤ : Ideal R) P)) := by
        obtain ⟨e2⟩ := localizationAtPrime_RJoinI_J2 R I P hnotIP
        have e1 : Localization.AtPrime Q ≃+* Localization.AtPrime (J2I R I P) :=
          IsLocalization.ringEquivOfRingEquiv (M := Q.primeCompl) (T := (J2I R I P).primeCompl)
            (Localization.AtPrime Q) (Localization.AtPrime (J2I R I P))
            (RingEquiv.refl (RJoinI R I)) (by ext x; simp [Ideal.primeCompl, hQ_eq])
        exact ⟨e1.trans e2⟩
      have hrf : Nonempty (Q.ResidueField ≃+* P.ResidueField) := by
        have e1 : Q.ResidueField ≃+* (J2I R I P).ResidueField :=
          Ideal.residueFieldRingEquiv Q (J2I R I P) (RingEquiv.refl (RJoinI R I))
            (by ext x; simp [Ideal.mem_comap, hQ_eq])
        exact ⟨e1.trans (residueFieldEquivJ2 R I P).symm⟩
      have hQset : (Q : Set (RJoinI R I)) =
          {x : RJoinI R I | ∃ p ∈ P, ∃ i ∈ I, x.1.1 = p + i ∧ x.1.2 = p} := by
        rw [hQ_eq]; exact h13.2.1
      exact ⟨huniqQbar, hQbar_comap, hnotIP, hne12, hQ_eq, hQset, hloc1,
        localizationAtPrime_prod_snd R P, hrf⟩
    · intro hO1Q
      have hsurj1 : Function.Surjective (vPrimeI R I) := fun r => ⟨deltaI R I r, rfl⟩
      have huniqP : ∃! P : Ideal R, P.IsPrime ∧ Q = Ideal.comap (vPrimeI R I) P := by
        let P := Ideal.comap (deltaI R I) Q
        have hPp : P.IsPrime := Ideal.IsPrime.comap (deltaI R I)
        have hQeq : Q = J1I R I P := by
          ext ⟨⟨a, b⟩, ⟨r, i, hi, h1, h2⟩⟩
          dsimp only at h1 h2
          have hdiff : (⟨(a, b), ⟨r, i, hi, h1, h2⟩⟩ : RJoinI R I) - deltaI R I a ∈ O1I R I := by
            change a - a = 0; ring
          have hdiffQ := hO1Q hdiff
          simp only [J1I, Ideal.mem_comap, vPrimeI, RingHom.comp_apply, Subring.coe_subtype, RingHom.coe_fst]
          change _ ∈ Q ↔ deltaI R I a ∈ Q
          constructor
          · intro hx; simpa using Q.sub_mem hx hdiffQ
          · intro ha; simpa using Q.add_mem hdiffQ ha
        refine ⟨P, ⟨hPp, hQeq⟩, ?_⟩
        rintro P' ⟨_, hP'⟩
        ext r
        change r ∈ P' ↔ deltaI R I r ∈ Q
        rw [hP']; rfl
      refine ⟨huniqP, fun P hPp hQeq => ?_⟩
      have h13 := prove_claim_13 R I hI0 hI1 P
      have hPmap : P = Ideal.map (vPrimeI R I) Q := by
        rw [hQeq, Ideal.map_comap_of_surjective (vPrimeI R I) hsurj1]
      have hquot : Nonempty ((RJoinI R I ⧸ Q) ≃+* (R ⧸ P)) := by
        have hker : RingHom.ker ((Ideal.Quotient.mk P).comp (vPrimeI R I)) = Q := by
          rw [hQeq]; ext x
          simp [RingHom.mem_ker, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem]
        have hsurj : Function.Surjective ((Ideal.Quotient.mk P).comp (vPrimeI R I)) :=
          Ideal.Quotient.mk_surjective.comp hsurj1
        exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)⟩
      have hrf : Nonempty (Q.ResidueField ≃+* P.ResidueField) := by
        have e1 : Q.ResidueField ≃+* (J1I R I P).ResidueField :=
          Ideal.residueFieldRingEquiv Q (J1I R I P) (RingEquiv.refl (RJoinI R I))
            (by ext x; simp [Ideal.mem_comap, J1I, hQeq])
        exact ⟨e1.trans (residueFieldEquivJ1 R I P).symm⟩
      refine ⟨hPmap,
        fun hIP => ⟨hQeq, h13.2.2.2.2.2.1.mpr hIP⟩,
        fun hnot => ⟨hQeq, fun h => hnot (h13.2.2.2.2.2.1.mp h)⟩,
        hQeq ▸ h13.1.2.2.1, hquot, hrf⟩

/-- Open complement of V(I) inside Spec(R) as a Scheme.Opens. -/
noncomputable def specOpenCompl (R : Type) [CommRing R] (I : Ideal R) :
    (AlgebraicGeometry.Spec (CommRingCat.of R)).Opens :=
  ⟨(PrimeSpectrum.zeroLocus (I : Set R))ᶜ, (PrimeSpectrum.isClosed_zeroLocus (I : Set R)).isOpen_compl⟩

/-- The canonical projection R Join I -> R / I, (x, x + i) |-> x + I (Proposition 3.9). -/
def vTildePrimeI (R : Type) [CommRing R] (I : Ideal R) : RJoinI R I →+* R ⧸ I :=
  (Ideal.Quotient.mk I).comp (vPrimeI R I)

/-- The diagonal embedding R / I -> (R / I) x (R / I) (Proposition 3.9). -/
def uTildeI (R : Type) [CommRing R] (I : Ideal R) : R ⧸ I →+* (R ⧸ I) × (R ⧸ I) :=
  RingHom.prod (RingHom.id (R ⧸ I)) (RingHom.id (R ⧸ I))

/-- The canonical surjection R x R -> (R / I) x (R / I) (Proposition 3.9). -/
def vTildeI (R : Type) [CommRing R] (I : Ideal R) : R × R →+* (R ⧸ I) × (R ⧸ I) :=
  RingHom.prodMap (Ideal.Quotient.mk I) (Ideal.Quotient.mk I)

/-- Theorem 3.8 of arXiv:math/0605602v2. -/
def claim_15 : Prop :=
  ∀ (R : Type) [CommRing R] (I : Ideal R), I ≠ ⊥ → I ≠ ⊤ →
    let X := AlgebraicGeometry.Spec (CommRingCat.of R)
    let Y := AlgebraicGeometry.Spec (CommRingCat.of (RJoinI R I))
    let Z := AlgebraicGeometry.Spec (CommRingCat.of (R × R))
    let α : Z ⟶ Y := AlgebraicGeometry.Spec.map (CommRingCat.ofHom (uPrimeI R I))
    let O1Z : Ideal (R × R) := Ideal.prod (⊥ : Ideal R) I
    let O2Z : Ideal (R × R) := Ideal.prod I (⊥ : Ideal R)
    let UZ1 : Z.Opens := specOpenCompl (R × R) O1Z
    let UZ2 : Z.Opens := specOpenCompl (R × R) O2Z
    let UY1 : Y.Opens := specOpenCompl (RJoinI R I) (O1I R I)
    let UY2 : Y.Opens := specOpenCompl (RJoinI R I) (O2I R I)
    let UX : X.Opens := specOpenCompl R I
    -- (a)
    ((∃ h1 : UZ1 ≤ (TopologicalSpace.Opens.map α.base).obj UY1,
        CategoryTheory.IsIso (α.resLE UY1 UZ1 h1)) ∧
     (∃ h2 : UZ2 ≤ (TopologicalSpace.Opens.map α.base).obj UY2,
        CategoryTheory.IsIso (α.resLE UY2 UZ2 h2)) ∧
     Nonempty ((UZ1 : AlgebraicGeometry.Scheme) ≅ (UX : AlgebraicGeometry.Scheme)) ∧
     Nonempty ((UZ2 : AlgebraicGeometry.Scheme) ≅ (UX : AlgebraicGeometry.Scheme)) ∧
     (∀ (P : Ideal R) [P.IsPrime], ¬ I ≤ P →
       let Pbar1 : Ideal (R × R) := Ideal.prod P ⊤
       let Pbar2 : Ideal (R × R) := Ideal.prod ⊤ P
       have h1 : P = Ideal.comap (deltaI R I) (J1I R I P) := by ext r; rfl
       have h2 : P = Ideal.comap (deltaI R I) (J2I R I P) := by
         ext r; simp [J2I, uPrimeI, deltaI, Ideal.mem_comap, Ideal.mem_prod]
       have h1' : J1I R I P = Ideal.comap (uPrimeI R I) Pbar1 := by
         ext ⟨⟨a, b⟩, hab⟩; simp [J1I, vPrimeI, uPrimeI, Pbar1, Ideal.mem_comap, Ideal.mem_prod]
       have h2' : J2I R I P = Ideal.comap (uPrimeI R I) Pbar2 := rfl
       Function.Bijective (Localization.localRingHom P (J1I R I P) (deltaI R I) h1) ∧
       Function.Bijective (Localization.localRingHom (J1I R I P) Pbar1 (uPrimeI R I) h1') ∧
       Function.Bijective (Localization.localRingHom P (J2I R I P) (deltaI R I) h2) ∧
       Function.Bijective (Localization.localRingHom (J2I R I P) Pbar2 (uPrimeI R I) h2'))) ∧
    -- (b)
    (PrimeSpectrum.zeroLocus (O1I R I : Set (RJoinI R I)) ∩
       PrimeSpectrum.zeroLocus (O2I R I : Set (RJoinI R I)) =
       PrimeSpectrum.zeroLocus ((O1I R I ⊔ O2I R I : Ideal (RJoinI R I)) : Set (RJoinI R I)) ∧
     (∃ hle : I ≤ Ideal.comap (deltaI R I) (O1I R I ⊔ O2I R I),
       CategoryTheory.IsIso
         (AlgebraicGeometry.Spec.map
           (CommRingCat.ofHom (Ideal.Quotient.lift I
             ((Ideal.Quotient.mk (O1I R I ⊔ O2I R I)).comp (deltaI R I))
             (fun a ha => by
               rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
               exact hle ha))))) ∧
     Nonempty
       (({q : PrimeSpectrum (RJoinI R I) |
           q ∈ PrimeSpectrum.zeroLocus (O1I R I : Set (RJoinI R I)) ∩
               PrimeSpectrum.zeroLocus (O2I R I : Set (RJoinI R I))} : Set _) ≃ₜ
        ({p : PrimeSpectrum R | p ∈ PrimeSpectrum.zeroLocus (I : Set R)} : Set _))) ∧
    -- (c)
    (∀ (P : Ideal R) [P.IsPrime] (hIP : I ≤ P),
      let Pcal : Ideal (RJoinI R I) := J1I R I P
      let IP : Ideal (Localization.AtPrime P) := Ideal.map (algebraMap R (Localization.AtPrime P)) I
      have hvp : Pcal = Ideal.comap (vPrimeI R I) P := rfl
      have hpi2 : Pcal = Ideal.comap (pi2JoinI R I) P := by
        ext ⟨⟨a, b⟩, ⟨r, i, hi, h1, h2⟩⟩
        dsimp only at h1 h2
        simp only [Pcal, J1I, vPrimeI, pi2JoinI, Ideal.mem_comap, RingHom.comp_apply,
          Subring.coe_subtype, RingHom.coe_fst, RingHom.coe_snd]
        rw [h2, ← h1]
        exact ⟨fun ha => P.add_mem ha (hIP hi), fun hab => by simpa using P.sub_mem hab (hIP hi)⟩
      let locV : Localization.AtPrime Pcal →+* Localization.AtPrime P :=
        Localization.localRingHom Pcal P (vPrimeI R I) hvp
      let locU : Localization.AtPrime Pcal →+* Localization.AtPrime P × Localization.AtPrime P :=
        RingHom.prod locV (Localization.localRingHom Pcal P (pi2JoinI R I) hpi2)
      (∃! Q : Ideal (RJoinI R I), Q.IsPrime ∧ Ideal.comap (deltaI R I) Q = P) ∧
      ((uMapI (Localization.AtPrime P) IP).comp locV = (vMapI (Localization.AtPrime P) IP).comp locU ∧
       (∀ (A : Type) [CommRing A] (f : A →+* Localization.AtPrime P)
          (g : A →+* Localization.AtPrime P × Localization.AtPrime P),
         (uMapI (Localization.AtPrime P) IP).comp f = (vMapI (Localization.AtPrime P) IP).comp g →
         ∃! h : A →+* Localization.AtPrime Pcal, locV.comp h = f ∧ locU.comp h = g)) ∧
      Nonempty (Localization.AtPrime Pcal ≃+* RJoinI (Localization.AtPrime P) IP))

/-- Proposition 3.9 of arXiv:math/0605602v2. -/
def claim_16 : Prop :=
  ∀ (R : Type) [CommRing R] (I : Ideal R), I ≠ ⊥ → I ≠ ⊤ →
    (uTildeI R I).comp (vTildePrimeI R I) = (vTildeI R I).comp (uPrimeI R I) ∧
    (∀ (A : Type) [CommRing A] (f : A →+* R ⧸ I) (g : A →+* R × R),
      (uTildeI R I).comp f = (vTildeI R I).comp g →
      ∃! h : A →+* RJoinI R I, (vTildePrimeI R I).comp h = f ∧ (uPrimeI R I).comp h = g)

/-- Corollary 3.10 of arXiv:math/0605602v2. -/
def claim_17 : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R],
    (integralClosure R (FractionRing R)).toSubring = (algebraMap R (FractionRing R)).range →
    let M : Ideal R := IsLocalRing.maximalIdeal R
    (integralClosure (RJoinIInTR R M) (FractionRing R × FractionRing R)).toSubring = RProdRInTR R ∧
    (∀ x : FractionRing R × FractionRing R,
      x ∈ (integralClosure (RJoinIInTR R M) (FractionRing R × FractionRing R)).toSubring →
      x ^ 2 ∈ RJoinIInTR R M → x ^ 3 ∈ RJoinIInTR R M → x ∈ RJoinIInTR R M)

/-- Remark 2.13 (also cited as Proposition 2.13) of arXiv:math/0605602v2. -/
def claim_18 : Prop :=
  ∀ (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ * e₂ ∈ E),
    let O1Z : Ideal (R × RPlusE R E hE) := Ideal.prod (⊥ : Ideal R) (EIdealInRPlusE R E hE)
    -- (a)
    Function.Surjective (PrimeSpectrum.comap (uPrimeE R E hE)) ∧
    -- (b)
    ((∃ hmap : ∀ q : PrimeSpectrum (R × RPlusE R E hE),
        q ∉ PrimeSpectrum.zeroLocus (O1Z : Set (R × RPlusE R E hE)) →
        PrimeSpectrum.comap (uPrimeE R E hE) q ∉
          PrimeSpectrum.zeroLocus (O1E R E hE : Set (RJoinE R E hE)),
      IsHomeomorph (fun q : ({p : PrimeSpectrum (R × RPlusE R E hE) |
          p ∉ PrimeSpectrum.zeroLocus (O1Z : Set (R × RPlusE R E hE))} : Set _) =>
        (⟨PrimeSpectrum.comap (uPrimeE R E hE) q.1, hmap q.1 q.2⟩ :
          ({p : PrimeSpectrum (RJoinE R E hE) |
            p ∉ PrimeSpectrum.zeroLocus (O1E R E hE : Set (RJoinE R E hE))} : Set _)))) ∧
     (∀ (Q : Ideal (R × RPlusE R E hE)) [Q.IsPrime], ¬ O1Z ≤ Q →
       have : (Ideal.comap (uPrimeE R E hE) Q).IsPrime := Ideal.IsPrime.comap (uPrimeE R E hE)
       Function.Bijective
         (Localization.localRingHom (Ideal.comap (uPrimeE R E hE) Q) Q (uPrimeE R E hE) rfl))) ∧
    -- (c)
    ((∃ hmap : ∀ p : PrimeSpectrum R,
        PrimeSpectrum.comap (vPrimeE R E hE) p ∈
          PrimeSpectrum.zeroLocus (O1E R E hE : Set (RJoinE R E hE)),
      IsHomeomorph (fun p : PrimeSpectrum R =>
        (⟨PrimeSpectrum.comap (vPrimeE R E hE) p, hmap p⟩ :
          ({q : PrimeSpectrum (RJoinE R E hE) |
            q ∈ PrimeSpectrum.zeroLocus (O1E R E hE : Set (RJoinE R E hE))} : Set _)))) ∧
     (∀ (Q : Ideal (RJoinE R E hE)) [Q.IsPrime], O1E R E hE ≤ Q →
       Nonempty ((RJoinE R E hE ⧸ Q) ≃+* (R ⧸ Ideal.map (vPrimeE R E hE) Q))))

private lemma isHomeomorph_of_continuous_bijective_isClosedMap
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hc : Continuous f) (hbij : Function.Bijective f) (hcl : IsClosedMap f) :
    IsHomeomorph f := by
  let e : X ≃ Y := Equiv.ofBijective f hbij
  have hinv_cont : Continuous e.symm := by
    rw [continuous_iff_isClosed]
    intro s hs
    have hpre : e.symm ⁻¹' s = f '' s := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hy
        refine ⟨e.symm y, hy, ?_⟩
        exact e.apply_symm_apply y
      · rintro ⟨x, hx, rfl⟩
        have : e.symm (f x) = x := e.symm_apply_apply x
        rw [this]; exact hx
    rw [hpre]
    exact hcl s hs
  exact Homeomorph.isHomeomorph
    { toEquiv := e
      continuous_toFun := hc
      continuous_invFun := hinv_cont }

private lemma isClosedMap_restrict_preimage
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hcl : IsClosedMap f) (U : Set Y)
    (g : (f ⁻¹' U : Set X) → U) (hg : ∀ x, (g x : Y) = f x.1) :
    IsClosedMap g := by
  intro s hs
  rw [isClosed_induced_iff] at hs ⊢
  rcases hs with ⟨C, hC, rfl⟩
  refine ⟨f '' C, hcl C hC, ?_⟩
  ext ⟨y, hy⟩
  simp only [Set.mem_preimage, Set.mem_image, Subtype.exists]
  constructor
  · rintro ⟨x, hxC, hfx⟩
    have hxU : x ∈ f ⁻¹' U := by show f x ∈ U; rw [hfx]; exact hy
    refine ⟨x, hxU, hxC, ?_⟩
    apply Subtype.ext; rw [hg]; exact hfx
  · rintro ⟨x, hxU, hxC, hgx⟩
    refine ⟨x, hxC, ?_⟩
    have := congrArg Subtype.val hgx
    rw [hg] at this
    exact this

private lemma commRingCat_isIso_of_bijective {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (hbij : Function.Bijective f) :
    CategoryTheory.IsIso (CommRingCat.ofHom f) := by
  let e : A ≃+* B := RingEquiv.ofBijective f hbij
  refine ⟨⟨CommRingCat.ofHom e.symm.toRingHom, ?_, ?_⟩⟩
  · ext x; exact e.symm_apply_apply x
  · ext x; exact e.apply_symm_apply x

private lemma isIso_of_arrowIso {C : Type*} [CategoryTheory.Category C]
    {X₁ Y₁ X₂ Y₂ : C} {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂}
    (e : CategoryTheory.Arrow.mk f ≅ CategoryTheory.Arrow.mk g)
    [hg : CategoryTheory.IsIso g] : CategoryTheory.IsIso f := by
  have h1 : f = CategoryTheory.CategoryStruct.comp e.hom.left
      (CategoryTheory.CategoryStruct.comp g e.inv.right) := by
    have hw : CategoryTheory.CategoryStruct.comp f e.hom.right =
        CategoryTheory.CategoryStruct.comp e.hom.left g := e.hom.w.symm
    have hri : CategoryTheory.CategoryStruct.comp e.hom.right e.inv.right =
        CategoryTheory.CategoryStruct.id Y₁ :=
      congrArg CategoryTheory.Arrow.Hom.right e.hom_inv_id
    calc f = CategoryTheory.CategoryStruct.comp f (CategoryTheory.CategoryStruct.id Y₁) :=
          (CategoryTheory.Category.comp_id f).symm
      _ = CategoryTheory.CategoryStruct.comp f
            (CategoryTheory.CategoryStruct.comp e.hom.right e.inv.right) := by rw [← hri]
      _ = CategoryTheory.CategoryStruct.comp
            (CategoryTheory.CategoryStruct.comp f e.hom.right) e.inv.right :=
          (CategoryTheory.Category.assoc f e.hom.right e.inv.right).symm
      _ = CategoryTheory.CategoryStruct.comp
            (CategoryTheory.CategoryStruct.comp e.hom.left g) e.inv.right := by rw [hw]
      _ = CategoryTheory.CategoryStruct.comp e.hom.left
            (CategoryTheory.CategoryStruct.comp g e.inv.right) :=
          CategoryTheory.Category.assoc e.hom.left g e.inv.right
  have : CategoryTheory.IsIso e.hom.left :=
    ⟨⟨e.inv.left, congrArg CategoryTheory.Arrow.Hom.left e.hom_inv_id,
      congrArg CategoryTheory.Arrow.Hom.left e.inv_hom_id⟩⟩
  have : CategoryTheory.IsIso e.inv.right :=
    ⟨⟨e.hom.right, congrArg CategoryTheory.Arrow.Hom.right e.inv_hom_id,
      congrArg CategoryTheory.Arrow.Hom.right e.hom_inv_id⟩⟩
  rw [h1]
  infer_instance

private lemma specMap_resLE_isIso {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (I : Ideal R) (J : Ideal S)
    (hpre : ∀ q : PrimeSpectrum S,
      q ∈ PrimeSpectrum.zeroLocus (J : Set S) ↔
      PrimeSpectrum.comap f q ∈ PrimeSpectrum.zeroLocus (I : Set R))
    (hcl_f : IsClosedMap (PrimeSpectrum.comap f))
    (hinj : ∀ q₁ q₂ : PrimeSpectrum S,
      q₁ ∉ PrimeSpectrum.zeroLocus (J : Set S) →
      q₂ ∉ PrimeSpectrum.zeroLocus (J : Set S) →
      PrimeSpectrum.comap f q₁ = PrimeSpectrum.comap f q₂ → q₁ = q₂)
    (hsurj : ∀ p : PrimeSpectrum R,
      p ∉ PrimeSpectrum.zeroLocus (I : Set R) →
      ∃ q : PrimeSpectrum S, q ∉ PrimeSpectrum.zeroLocus (J : Set S) ∧
        PrimeSpectrum.comap f q = p)
    (hstalk : ∀ q : PrimeSpectrum S, q ∉ PrimeSpectrum.zeroLocus (J : Set S) →
      Function.Bijective
        (Localization.localRingHom (PrimeSpectrum.comap f q).asIdeal q.asIdeal f rfl)) :
    ∃ hle : specOpenCompl S J ≤
        (TopologicalSpace.Opens.map (AlgebraicGeometry.Spec.map (CommRingCat.ofHom f)).base).obj
          (specOpenCompl R I),
      CategoryTheory.IsIso
        ((AlgebraicGeometry.Spec.map (CommRingCat.ofHom f)).resLE
          (specOpenCompl R I) (specOpenCompl S J) hle) := by
  let α := AlgebraicGeometry.Spec.map (CommRingCat.ofHom f)
  let U := specOpenCompl R I
  let V := specOpenCompl S J
  have hle : V ≤ (TopologicalSpace.Opens.map α.base).obj U := by
    intro q hq hmem
    exact hq ((hpre q).mpr hmem)
  refine ⟨hle, ?_⟩
  rw [AlgebraicGeometry.isIso_iff_isIso_stalkMap]
  constructor
  · rw [TopCat.isIso_iff_isHomeomorph]
    let g := α.resLE U V hle
    have hcomm : ∀ x : V, U.ι (g.base x) = PrimeSpectrum.comap f (V.ι x) := by
      intro x
      have hc := congrArg (fun φ => φ.base x) (AlgebraicGeometry.Scheme.Hom.resLE_comp_ι α hle)
      exact hc
    have hbij : Function.Bijective g.base := by
      constructor
      · intro x₁ x₂ heq
        apply V.ι.isOpenEmbedding.injective
        exact hinj (V.ι x₁) (V.ι x₂) x₁.2 x₂.2
          ((hcomm x₁).symm.trans ((congrArg U.ι heq).trans (hcomm x₂)))
      · intro y
        obtain ⟨q, hq, hfq⟩ := hsurj (U.ι y) y.2
        refine ⟨⟨q, hq⟩, ?_⟩
        apply U.ι.isOpenEmbedding.injective
        rw [hcomm]
        exact hfq
    have hcl : IsClosedMap g.base := by
      intro s hs
      rw [V.ι.isOpenEmbedding.isInducing.isClosed_iff] at hs
      rw [U.ι.isOpenEmbedding.isInducing.isClosed_iff]
      rcases hs with ⟨C, hC, rfl⟩
      refine ⟨PrimeSpectrum.comap f '' C, hcl_f C hC, ?_⟩
      ext y
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨q, hqC, hfq⟩
        have hqV : q ∉ PrimeSpectrum.zeroLocus (J : Set S) := by
          intro hmem; apply y.2
          have : PrimeSpectrum.comap f q ∈ PrimeSpectrum.zeroLocus (I : Set R) := (hpre q).mp hmem
          rw [hfq] at this; exact this
        refine ⟨⟨q, hqV⟩, hqC, ?_⟩
        apply U.ι.isOpenEmbedding.injective
        rw [hcomm]
        exact hfq
      · rintro ⟨x, hxC, hgx⟩
        exact ⟨V.ι x, hxC, (hcomm x).symm.trans (congrArg U.ι hgx)⟩
    exact isHomeomorph_of_continuous_bijective_isClosedMap g.base.hom.continuous hbij hcl
  · intro x
    let q : PrimeSpectrum S := V.ι x
    have he1 := AlgebraicGeometry.Scheme.Hom.resLEStalkMap α hle x
    have he2 := AlgebraicGeometry.Scheme.arrowStalkMapSpecIso (CommRingCat.ofHom f) q
    have hIsoStalk : CategoryTheory.IsIso (CommRingCat.ofHom
        (Localization.localRingHom (PrimeSpectrum.comap f q).asIdeal q.asIdeal f rfl)) :=
      commRingCat_isIso_of_bijective _ (hstalk q x.2)
    exact isIso_of_arrowIso (hg := hIsoStalk) (he1.trans he2)

private lemma localizationAtPrime_prod_fst_bij (R : Type) [CommRing R] (P : Ideal R) [P.IsPrime] :
    Function.Bijective (Localization.localRingHom (Ideal.prod P (⊤ : Ideal R)) P (RingHom.fst R R)
      (by ext ⟨a, b⟩; simp [Ideal.mem_comap, Ideal.mem_prod])) := by
  let Q := Ideal.prod P (⊤ : Ideal R)
  have hQP : Q = Ideal.comap (RingHom.fst R R) P := by ext ⟨a, b⟩; simp [Q, Ideal.mem_comap, Ideal.mem_prod]
  let φ := Localization.localRingHom Q P (RingHom.fst R R) hQP
  let ψ : Localization.AtPrime P →+* Localization.AtPrime Q :=
    IsLocalization.lift (M := P.primeCompl)
      (g := (algebraMap (R × R) (Localization.AtPrime Q)).comp (RingHom.prod (RingHom.id R) (RingHom.id R)))
      (fun ⟨s, hs⟩ =>
        have hss : (s, s) ∈ Q.primeCompl := fun h => hs h.1
        IsLocalization.map_units (M := Q.primeCompl) (Localization.AtPrime Q) ⟨(s, s), hss⟩)
  have h1 : φ.comp ψ = RingHom.id _ := by
    apply IsLocalization.ringHom_ext P.primeCompl
    ext r
    change φ (ψ (algebraMap R (Localization.AtPrime P) r)) = algebraMap R (Localization.AtPrime P) r
    dsimp only [φ, ψ]
    rw [IsLocalization.lift_eq]
    change Localization.localRingHom Q P (RingHom.fst R R) hQP (algebraMap (R × R) (Localization.AtPrime Q) (r, r)) = _
    rw [Localization.localRingHom_to_map]
    rfl
  have h2 : ψ.comp φ = RingHom.id _ := by
    apply IsLocalization.ringHom_ext Q.primeCompl
    ext ⟨a, b⟩
    change ψ (φ (algebraMap (R × R) (Localization.AtPrime Q) (a, b))) =
      algebraMap (R × R) (Localization.AtPrime Q) (a, b)
    dsimp only [φ, ψ]
    rw [Localization.localRingHom_to_map]
    change IsLocalization.lift _ (algebraMap R (Localization.AtPrime P) a) = _
    rw [IsLocalization.lift_eq]
    change algebraMap (R × R) (Localization.AtPrime Q) (a, a) =
      algebraMap (R × R) (Localization.AtPrime Q) (a, b)
    have hdiff : (a, b) - (a, a) = (0, b - a) := Prod.ext (sub_self a) rfl
    have hkill : ((1 : R), (0 : R)) * ((a, b) - (a, a)) = 0 := by apply Prod.ext <;> simp
    have h10 : ((1 : R), (0 : R)) ∈ Q.primeCompl := fun h =>
      (inferInstance : P.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem P h.1 isUnit_one)
    have hu10 : IsUnit (algebraMap (R × R) (Localization.AtPrime Q) (1, 0)) :=
      IsLocalization.map_units (M := Q.primeCompl) (Localization.AtPrime Q) ⟨(1, 0), h10⟩
    have hsub0 : algebraMap (R × R) (Localization.AtPrime Q) ((a, b) - (a, a)) = 0 := by
      apply hu10.mul_left_cancel
      rw [← map_mul, hkill, map_zero, mul_zero]
    rw [map_sub, sub_eq_zero] at hsub0
    exact hsub0.symm
  exact (RingEquiv.ofRingHom φ ψ h1 h2).bijective

private lemma localizationAtPrime_prod_snd_bij (R : Type) [CommRing R] (P : Ideal R) [P.IsPrime] :
    Function.Bijective (Localization.localRingHom (Ideal.prod (⊤ : Ideal R) P) P (RingHom.snd R R)
      (by ext ⟨a, b⟩; simp [Ideal.mem_comap, Ideal.mem_prod])) := by
  let Q := Ideal.prod (⊤ : Ideal R) P
  have hQP : Q = Ideal.comap (RingHom.snd R R) P := by ext ⟨a, b⟩; simp [Q, Ideal.mem_comap, Ideal.mem_prod]
  let φ := Localization.localRingHom Q P (RingHom.snd R R) hQP
  let ψ : Localization.AtPrime P →+* Localization.AtPrime Q :=
    IsLocalization.lift (M := P.primeCompl)
      (g := (algebraMap (R × R) (Localization.AtPrime Q)).comp (RingHom.prod (RingHom.id R) (RingHom.id R)))
      (fun ⟨s, hs⟩ =>
        have hss : (s, s) ∈ Q.primeCompl := fun h => hs h.2
        IsLocalization.map_units (M := Q.primeCompl) (Localization.AtPrime Q) ⟨(s, s), hss⟩)
  have h1 : φ.comp ψ = RingHom.id _ := by
    apply IsLocalization.ringHom_ext P.primeCompl
    ext r
    change φ (ψ (algebraMap R (Localization.AtPrime P) r)) = algebraMap R (Localization.AtPrime P) r
    dsimp only [φ, ψ]
    rw [IsLocalization.lift_eq]
    change Localization.localRingHom Q P (RingHom.snd R R) hQP (algebraMap (R × R) (Localization.AtPrime Q) (r, r)) = _
    rw [Localization.localRingHom_to_map]
    rfl
  have h2 : ψ.comp φ = RingHom.id _ := by
    apply IsLocalization.ringHom_ext Q.primeCompl
    ext ⟨a, b⟩
    change ψ (φ (algebraMap (R × R) (Localization.AtPrime Q) (a, b))) =
      algebraMap (R × R) (Localization.AtPrime Q) (a, b)
    dsimp only [φ, ψ]
    rw [Localization.localRingHom_to_map]
    change IsLocalization.lift _ (algebraMap R (Localization.AtPrime P) b) = _
    rw [IsLocalization.lift_eq]
    change algebraMap (R × R) (Localization.AtPrime Q) (b, b) =
      algebraMap (R × R) (Localization.AtPrime Q) (a, b)
    have hdiff : (a, b) - (b, b) = (a - b, 0) := Prod.ext rfl (sub_self b)
    have hkill : ((0 : R), (1 : R)) * ((a, b) - (b, b)) = 0 := by apply Prod.ext <;> simp
    have h01 : ((0 : R), (1 : R)) ∈ Q.primeCompl := fun h =>
      (inferInstance : P.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem P h.2 isUnit_one)
    have hu01 : IsUnit (algebraMap (R × R) (Localization.AtPrime Q) (0, 1)) :=
      IsLocalization.map_units (M := Q.primeCompl) (Localization.AtPrime Q) ⟨(0, 1), h01⟩
    have hsub0 : algebraMap (R × R) (Localization.AtPrime Q) ((a, b) - (b, b)) = 0 := by
      apply hu01.mul_left_cancel
      rw [← map_mul, hkill, map_zero, mul_zero]
    rw [map_sub, sub_eq_zero] at hsub0
    exact hsub0.symm
  exact (RingEquiv.ofRingHom φ ψ h1 h2).bijective

private lemma localizationAtPrime_RJoinI_J1_bij (R : Type) [CommRing R] (I P : Ideal R) [P.IsPrime]
    (hnot : ¬ I ≤ P) :
    Function.Bijective
      (Localization.localRingHom (J1I R I P) (Ideal.prod P (⊤ : Ideal R)) (uPrimeI R I)
        (by ext ⟨⟨a, b⟩, hab⟩; simp [J1I, vPrimeI, uPrimeI, Ideal.mem_comap, Ideal.mem_prod])) := by
  let Q := Ideal.prod P (⊤ : Ideal R)
  have hi_ex : ∃ i ∈ I, i ∉ P := by by_contra h; push Not at h; exact hnot h
  rcases hi_ex with ⟨i₀, hi₀I, hi₀P⟩
  let e₀ : RJoinI R I := ⟨(i₀, 0), ⟨i₀, -i₀, I.neg_mem hi₀I, rfl, by ring⟩⟩
  let φ := Localization.localRingHom (J1I R I P) Q (uPrimeI R I)
    (by ext ⟨⟨a, b⟩, hab⟩; simp [J1I, vPrimeI, uPrimeI, Q, Ideal.mem_comap, Ideal.mem_prod])
  constructor
  · intro x y hxy
    obtain ⟨⟨a₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective (J1I R I P).primeCompl x
    obtain ⟨⟨a₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective (J1I R I P).primeCompl y
    simp only [Localization.localRingHom_mk'] at hxy
    rw [IsLocalization.eq] at hxy ⊢
    rcases hxy with ⟨⟨c, hcQ⟩, hceq⟩
    have hce₀_mem : c * e₀.1 ∈ RJoinI R I := by
      refine ⟨c.1 * i₀, -(c.1 * i₀), I.neg_mem (I.mul_mem_left c.1 hi₀I), ?_, ?_⟩
      · change c.1 * i₀ = c.1 * i₀; rfl
      · change c.2 * 0 = c.1 * i₀ + -(c.1 * i₀); ring
    have hce₀_not : (⟨c * e₀.1, hce₀_mem⟩ : RJoinI R I) ∈ (J1I R I P).primeCompl := by
      intro hmem
      have hc1 : c.1 ∉ P := fun h => hcQ ⟨h, Submodule.mem_top⟩
      rcases (inferInstance : P.IsPrime).mem_or_mem (show c.1 * i₀ ∈ P from hmem) with h1 | h2
      · exact hc1 h1
      · exact hi₀P h2
    refine ⟨⟨⟨c * e₀.1, hce₀_mem⟩, hce₀_not⟩, ?_⟩
    apply Subtype.ext
    have hceq' : c * (s₂.1.1 * a₁.1) = c * (s₁.1.1 * a₂.1) := hceq
    change c * e₀.1 * (s₂.1.1 * a₁.1) = c * e₀.1 * (s₁.1.1 * a₂.1)
    calc c * e₀.1 * (s₂.1.1 * a₁.1) = e₀.1 * (c * (s₂.1.1 * a₁.1)) := by ring
      _ = e₀.1 * (c * (s₁.1.1 * a₂.1)) := by rw [hceq']
      _ = c * e₀.1 * (s₁.1.1 * a₂.1) := by ring
  · intro z
    obtain ⟨⟨⟨a, b⟩, ⟨⟨s, t⟩, hstQ⟩⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl z
    have ha_mem : (a * i₀, 0) ∈ RJoinI R I :=
      ⟨a * i₀, -(a * i₀), I.neg_mem (I.mul_mem_left a hi₀I), rfl, by ring⟩
    have hs_mem : (s * i₀, 0) ∈ RJoinI R I :=
      ⟨s * i₀, -(s * i₀), I.neg_mem (I.mul_mem_left s hi₀I), rfl, by ring⟩
    have hs_not : (⟨(s * i₀, 0), hs_mem⟩ : RJoinI R I) ∈ (J1I R I P).primeCompl := by
      intro hmem
      have hs : s ∉ P := fun h => hstQ ⟨h, Submodule.mem_top⟩
      rcases (inferInstance : P.IsPrime).mem_or_mem (show s * i₀ ∈ P from hmem) with h1 | h2
      · exact hs h1
      · exact hi₀P h2
    refine ⟨IsLocalization.mk' (M := (J1I R I P).primeCompl) (Localization.AtPrime (J1I R I P))
        ⟨(a * i₀, 0), ha_mem⟩ ⟨⟨(s * i₀, 0), hs_mem⟩, hs_not⟩, ?_⟩
    simp only [Localization.localRingHom_mk']
    rw [IsLocalization.eq]
    have h10Q : ((1 : R), (0 : R)) ∈ Q.primeCompl := fun h =>
      (inferInstance : P.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem P h.1 isUnit_one)
    refine ⟨⟨(1, 0), h10Q⟩, ?_⟩
    apply Prod.ext
    · dsimp only [uPrimeI]; change 1 * (s * (a * i₀)) = 1 * (s * i₀ * a); ring
    · simp

private lemma localizationAtPrime_RJoinI_J2_bij (R : Type) [CommRing R] (I P : Ideal R) [P.IsPrime]
    (hnot : ¬ I ≤ P) :
    Function.Bijective
      (Localization.localRingHom (J2I R I P) (Ideal.prod (⊤ : Ideal R) P) (uPrimeI R I)
        (by ext x; rfl)) := by
  let Q := Ideal.prod (⊤ : Ideal R) P
  have hi_ex : ∃ i ∈ I, i ∉ P := by by_contra h; push Not at h; exact hnot h
  rcases hi_ex with ⟨i₀, hi₀I, hi₀P⟩
  let e₀ : RJoinI R I := ⟨(0, i₀), ⟨0, i₀, hi₀I, rfl, by ring⟩⟩
  let φ := Localization.localRingHom (J2I R I P) Q (uPrimeI R I) (by ext x; rfl)
  constructor
  · intro x y hxy
    obtain ⟨⟨a₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective (J2I R I P).primeCompl x
    obtain ⟨⟨a₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective (J2I R I P).primeCompl y
    simp only [Localization.localRingHom_mk'] at hxy
    rw [IsLocalization.eq] at hxy ⊢
    rcases hxy with ⟨⟨c, hcQ⟩, hceq⟩
    have hce₀_mem : c * e₀.1 ∈ RJoinI R I := by
      refine ⟨0, c.2 * i₀, I.mul_mem_left c.2 hi₀I, ?_, ?_⟩
      · change c.1 * 0 = 0; ring
      · change c.2 * i₀ = 0 + c.2 * i₀; ring
    have hce₀_not : (⟨c * e₀.1, hce₀_mem⟩ : RJoinI R I) ∈ (J2I R I P).primeCompl := by
      intro hmem
      have hc2 : c.2 ∉ P := fun h => hcQ ⟨Submodule.mem_top, h⟩
      rcases (inferInstance : P.IsPrime).mem_or_mem hmem.2 with h1 | h2
      · exact hc2 h1
      · exact hi₀P h2
    refine ⟨⟨⟨c * e₀.1, hce₀_mem⟩, hce₀_not⟩, ?_⟩
    apply Subtype.ext
    have hceq' : c * (s₂.1.1 * a₁.1) = c * (s₁.1.1 * a₂.1) := hceq
    change c * e₀.1 * (s₂.1.1 * a₁.1) = c * e₀.1 * (s₁.1.1 * a₂.1)
    calc c * e₀.1 * (s₂.1.1 * a₁.1) = e₀.1 * (c * (s₂.1.1 * a₁.1)) := by ring
      _ = e₀.1 * (c * (s₁.1.1 * a₂.1)) := by rw [hceq']
      _ = c * e₀.1 * (s₁.1.1 * a₂.1) := by ring
  · intro z
    obtain ⟨⟨⟨a, b⟩, ⟨⟨s, t⟩, hstQ⟩⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl z
    have ha_mem : (0, b * i₀) ∈ RJoinI R I := ⟨0, b * i₀, I.mul_mem_left b hi₀I, rfl, by ring⟩
    have hs_mem : (0, t * i₀) ∈ RJoinI R I := ⟨0, t * i₀, I.mul_mem_left t hi₀I, rfl, by ring⟩
    have hs_not : (⟨(0, t * i₀), hs_mem⟩ : RJoinI R I) ∈ (J2I R I P).primeCompl := by
      intro hmem
      have ht : t ∉ P := fun h => hstQ ⟨Submodule.mem_top, h⟩
      rcases (inferInstance : P.IsPrime).mem_or_mem hmem.2 with h1 | h2
      · exact ht h1
      · exact hi₀P h2
    refine ⟨IsLocalization.mk' (M := (J2I R I P).primeCompl) (Localization.AtPrime (J2I R I P))
        ⟨(0, b * i₀), ha_mem⟩ ⟨⟨(0, t * i₀), hs_mem⟩, hs_not⟩, ?_⟩
    simp only [Localization.localRingHom_mk']
    rw [IsLocalization.eq]
    have h01Q : ((0 : R), (1 : R)) ∈ Q.primeCompl := fun h =>
      (inferInstance : P.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem P h.2 isUnit_one)
    refine ⟨⟨(0, 1), h01Q⟩, ?_⟩
    apply Prod.ext
    · simp
    · dsimp only [uPrimeI]; change 1 * (t * (b * i₀)) = 1 * (t * i₀ * b); ring

private lemma localRingHom_bijective_of_eq {A B : Type} [CommRing A] [CommRing B]
    {P₁ P₂ : Ideal A} [P₁.IsPrime] [P₂.IsPrime] {Q₁ Q₂ : Ideal B} [Q₁.IsPrime] [Q₂.IsPrime]
    (f : A →+* B) (hP : P₁ = P₂) (hQ : Q₁ = Q₂)
    (h1 : P₁ = Ideal.comap f Q₁) (h2 : P₂ = Ideal.comap f Q₂)
    (hbij : Function.Bijective (Localization.localRingHom P₂ Q₂ f h2)) :
    Function.Bijective (Localization.localRingHom P₁ Q₁ f h1) := by
  subst hP; subst hQ; exact hbij

theorem prove_claim_15 : claim_15 := by
  intro R _ I hI0 hI1
  dsimp only
  let X := AlgebraicGeometry.Spec (CommRingCat.of R)
  let Y := AlgebraicGeometry.Spec (CommRingCat.of (RJoinI R I))
  let Z := AlgebraicGeometry.Spec (CommRingCat.of (R × R))
  let α : Z ⟶ Y := AlgebraicGeometry.Spec.map (CommRingCat.ofHom (uPrimeI R I))
  let O1Z : Ideal (R × R) := Ideal.prod (⊥ : Ideal R) I
  let O2Z : Ideal (R × R) := Ideal.prod I (⊥ : Ideal R)
  let UZ1 : Z.Opens := specOpenCompl (R × R) O1Z
  let UZ2 : Z.Opens := specOpenCompl (R × R) O2Z
  let UY1 : Y.Opens := specOpenCompl (RJoinI R I) (O1I R I)
  let UY2 : Y.Opens := specOpenCompl (RJoinI R I) (O2I R I)
  let UX : X.Opens := specOpenCompl R I
  have h14 := prove_claim_14 R I hI0 hI1
  have hO1_iff : ∀ q : PrimeSpectrum (R × R),
      q ∈ PrimeSpectrum.zeroLocus (O1Z : Set (R × R)) ↔
      PrimeSpectrum.comap (uPrimeI R I) q ∈ PrimeSpectrum.zeroLocus (O1I R I : Set (RJoinI R I)) := by
    intro q
    simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
    constructor
    · intro hle x hx
      apply hle
      have hx0 : x.1.1 = 0 := hx
      rcases x.2 with ⟨r, i, hi, h1, h2⟩
      refine ⟨hx0, ?_⟩
      have : x.1.2 = i := by linear_combination h2 - h1 + hx0
      change x.1.2 ∈ I
      rw [this]; exact hi
    · rintro hle ⟨a, b⟩ ⟨ha, hb⟩
      have ha0 : a = 0 := ha
      subst ha0
      exact hle (show (⟨(0, b), ⟨0, b, hb, rfl, by ring⟩⟩ : RJoinI R I) ∈ O1I R I from rfl)
  have hO2_iff : ∀ q : PrimeSpectrum (R × R),
      q ∈ PrimeSpectrum.zeroLocus (O2Z : Set (R × R)) ↔
      PrimeSpectrum.comap (uPrimeI R I) q ∈ PrimeSpectrum.zeroLocus (O2I R I : Set (RJoinI R I)) := by
    intro q
    simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
    constructor
    · intro hle x hx
      apply hle
      have hx0 : x.1.2 = 0 := hx
      rcases x.2 with ⟨r, i, hi, h1, h2⟩
      refine ⟨?_, hx0⟩
      have : x.1.1 = -i := by linear_combination h1 - h2 + hx0
      change x.1.1 ∈ I
      rw [this]; exact I.neg_mem hi
    · rintro hle ⟨a, b⟩ ⟨ha, hb⟩
      have hb0 : b = 0 := hb
      subst hb0
      exact hle (show (⟨(a, 0), ⟨a, -a, I.neg_mem ha, rfl, by ring⟩⟩ : RJoinI R I) ∈ O2I R I from rfl)
  have hα_closed : IsClosedMap (PrimeSpectrum.comap (uPrimeI R I)) :=
    PrimeSpectrum.isClosedMap_comap_of_isIntegral (uPrimeI R I) (RJoinI_isIntegral_prod R I)
  have h_iso1 : ∃ h1 : UZ1 ≤ (TopologicalSpace.Opens.map α.base).obj UY1,
      CategoryTheory.IsIso (α.resLE UY1 UZ1 h1) := by
    refine specMap_resLE_isIso (uPrimeI R I) (O1I R I) O1Z hO1_iff hα_closed ?_ ?_ ?_
    · intro q₁ q₂ hq₁ _ hcomap_eq
      have hnotO1 : ¬ O1I R I ≤ (PrimeSpectrum.comap (uPrimeI R I) q₁).asIdeal := fun hle =>
        hq₁ ((hO1_iff q₁).mpr hle)
      have := (PrimeSpectrum.comap (uPrimeI R I) q₁).isPrime
      have huniq := ((h14.2.2.2 (PrimeSpectrum.comap (uPrimeI R I) q₁).asIdeal).1 hnotO1).1
      apply PrimeSpectrum.ext
      exact huniq.unique ⟨q₁.isPrime, rfl⟩ ⟨q₂.isPrime, (congrArg PrimeSpectrum.asIdeal hcomap_eq).symm⟩
    · intro y hy
      have hnotO1 : ¬ O1I R I ≤ y.asIdeal := fun hle => hy hle
      have := y.isPrime
      obtain ⟨Qbar, ⟨hQbarP, hQbarC⟩, _⟩ := ((h14.2.2.2 y.asIdeal).1 hnotO1).1
      let q : PrimeSpectrum (R × R) := ⟨Qbar, hQbarP⟩
      have hq_mem : q ∉ PrimeSpectrum.zeroLocus (O1Z : Set (R × R)) := fun hmem => by
        apply hy
        have h' := (hO1_iff q).mp hmem
        have hceq : PrimeSpectrum.comap (uPrimeI R I) q = y := PrimeSpectrum.ext hQbarC
        rw [← hceq]; exact h'
      exact ⟨q, hq_mem, PrimeSpectrum.ext hQbarC⟩
    · intro q hq
      have hq_form : ∃ P : Ideal R, ∃ (_ : P.IsPrime), ¬ I ≤ P ∧ q.asIdeal = Ideal.prod (⊤ : Ideal R) P := by
        rcases (Ideal.ideal_prod_prime q.asIdeal).mp q.isPrime with ⟨p, hpp, hp⟩ | ⟨p, hpp, hp⟩
        · exfalso; apply hq
          rw [PrimeSpectrum.mem_zeroLocus, hp]
          rintro ⟨a, b⟩ ⟨ha, _⟩
          exact ⟨(show a = 0 from ha) ▸ p.zero_mem, Submodule.mem_top⟩
        · refine ⟨p, hpp, ?_, hp⟩
          intro hIP; apply hq
          rw [PrimeSpectrum.mem_zeroLocus, hp]
          rintro ⟨a, b⟩ ⟨_, hb⟩
          exact ⟨Submodule.mem_top, hIP hb⟩
      rcases hq_form with ⟨P, hPp, hnotIP, hqeq⟩
      have hcomap : (PrimeSpectrum.comap (uPrimeI R I) q).asIdeal = J2I R I P := by
        change Ideal.comap (uPrimeI R I) q.asIdeal = J2I R I P
        rw [hqeq]; rfl
      exact localRingHom_bijective_of_eq (uPrimeI R I) hcomap hqeq rfl rfl
        (localizationAtPrime_RJoinI_J2_bij R I P hnotIP)
  have h_iso2 : ∃ h2 : UZ2 ≤ (TopologicalSpace.Opens.map α.base).obj UY2,
      CategoryTheory.IsIso (α.resLE UY2 UZ2 h2) := by
    refine specMap_resLE_isIso (uPrimeI R I) (O2I R I) O2Z hO2_iff hα_closed ?_ ?_ ?_
    · intro q₁ q₂ hq₁ hq₂ hcomap_eq
      have hform : ∀ q : PrimeSpectrum (R × R), q ∉ PrimeSpectrum.zeroLocus (O2Z : Set (R × R)) →
          ∃ p : Ideal R, p.IsPrime ∧ ¬ I ≤ p ∧ q.asIdeal = Ideal.prod p ⊤ := by
        intro q hq
        rcases (Ideal.ideal_prod_prime q.asIdeal).mp q.isPrime with ⟨p, hpp, hp⟩ | ⟨p, hpp, hp⟩
        · refine ⟨p, hpp, ?_, hp⟩
          intro hIP; apply hq
          rw [PrimeSpectrum.mem_zeroLocus, hp]
          rintro ⟨a, b⟩ ⟨ha, _⟩; exact ⟨hIP ha, Submodule.mem_top⟩
        · exfalso; apply hq
          rw [PrimeSpectrum.mem_zeroLocus, hp]
          rintro ⟨a, b⟩ ⟨_, hb⟩; exact ⟨Submodule.mem_top, (show b = 0 from hb) ▸ p.zero_mem⟩
      rcases hform q₁ hq₁ with ⟨p₁, hp₁, _, hq₁eq⟩
      rcases hform q₂ hq₂ with ⟨p₂, hp₂, _, hq₂eq⟩
      apply PrimeSpectrum.ext
      rw [hq₁eq, hq₂eq]
      congr 1
      ext r
      have h1 : deltaI R I r ∈ (PrimeSpectrum.comap (uPrimeI R I) q₁).asIdeal ↔ r ∈ p₁ := by
        change (r, r) ∈ q₁.asIdeal ↔ r ∈ p₁; rw [hq₁eq]; simp [Ideal.mem_prod]
      have h2 : deltaI R I r ∈ (PrimeSpectrum.comap (uPrimeI R I) q₂).asIdeal ↔ r ∈ p₂ := by
        change (r, r) ∈ q₂.asIdeal ↔ r ∈ p₂; rw [hq₂eq]; simp [Ideal.mem_prod]
      rw [← h1, ← h2, hcomap_eq]
    · intro y hy
      have := y.isPrime
      let P := Ideal.comap (deltaI R I) y.asIdeal
      have hPp : P.IsPrime := Ideal.IsPrime.comap (deltaI R I)
      have hy12 := ((h14.1 P).1 y.asIdeal).mp ⟨y.isPrime, rfl⟩
      have hy_eq : y.asIdeal = J1I R I P := by
        rcases hy12 with h1 | h2
        · exact h1
        · exfalso; apply hy
          rw [PrimeSpectrum.mem_zeroLocus, h2]
          intro x hx
          have hx0 : x.1.2 = 0 := hx
          exact ⟨Submodule.mem_top, by change x.1.2 ∈ P; rw [hx0]; exact P.zero_mem⟩
      let q : PrimeSpectrum (R × R) := ⟨Ideal.prod P ⊤, Ideal.isPrime_ideal_prod_top⟩
      have hq_comap : PrimeSpectrum.comap (uPrimeI R I) q = y := by
        apply PrimeSpectrum.ext
        rw [hy_eq]
        ext ⟨⟨a, b⟩, hab⟩; simp [q, J1I, vPrimeI, uPrimeI, Ideal.mem_comap, Ideal.mem_prod]
      have hq_mem : q ∉ PrimeSpectrum.zeroLocus (O2Z : Set (R × R)) := fun hmem =>
        hy (hq_comap ▸ (hO2_iff q).mp hmem)
      exact ⟨q, hq_mem, hq_comap⟩
    · intro q hq
      have hq_form : ∃ P : Ideal R, ∃ (_ : P.IsPrime), ¬ I ≤ P ∧ q.asIdeal = Ideal.prod P (⊤ : Ideal R) := by
        rcases (Ideal.ideal_prod_prime q.asIdeal).mp q.isPrime with ⟨p, hpp, hp⟩ | ⟨p, hpp, hp⟩
        · refine ⟨p, hpp, ?_, hp⟩
          intro hIP; apply hq
          rw [PrimeSpectrum.mem_zeroLocus, hp]
          rintro ⟨a, b⟩ ⟨ha, _⟩; exact ⟨hIP ha, Submodule.mem_top⟩
        · exfalso; apply hq
          rw [PrimeSpectrum.mem_zeroLocus, hp]
          rintro ⟨a, b⟩ ⟨_, hb⟩; exact ⟨Submodule.mem_top, (show b = 0 from hb) ▸ p.zero_mem⟩
      rcases hq_form with ⟨P, hPp, hnotIP, hqeq⟩
      have hcomap : (PrimeSpectrum.comap (uPrimeI R I) q).asIdeal = J1I R I P := by
        change Ideal.comap (uPrimeI R I) q.asIdeal = J1I R I P
        rw [hqeq]; ext ⟨⟨a, b⟩, hab⟩; simp [J1I, vPrimeI, uPrimeI, Ideal.mem_comap, Ideal.mem_prod]
      exact localRingHom_bijective_of_eq (uPrimeI R I) hcomap hqeq rfl
        (by ext ⟨⟨a, b⟩, hab⟩; simp [J1I, vPrimeI, uPrimeI, Ideal.mem_comap, Ideal.mem_prod])
        (localizationAtPrime_RJoinI_J1_bij R I P hnotIP)
  have hUZ1_iso_UX : Nonempty ((UZ1 : AlgebraicGeometry.Scheme) ≅ (UX : AlgebraicGeometry.Scheme)) := by
    have hpre2 : ∀ p : PrimeSpectrum R,
        p ∈ PrimeSpectrum.zeroLocus (I : Set R) ↔
        PrimeSpectrum.comap (RingHom.snd R R) p ∈ PrimeSpectrum.zeroLocus (O1Z : Set (R × R)) := by
      intro p
      simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
      constructor
      · rintro hle ⟨a, b⟩ ⟨_, hb⟩; exact hle hb
      · intro hle i hi; exact hle (show ((0 : R), i) ∈ O1Z from ⟨rfl, hi⟩)
    obtain ⟨hle, hIso⟩ := specMap_resLE_isIso (RingHom.snd R R) O1Z I hpre2
      PrimeSpectrum.isClosedEmbedding_comap_snd.isClosedMap
      (fun p₁ p₂ _ _ h => PrimeSpectrum.isClosedEmbedding_comap_snd.injective h)
      (fun q hq => by
        rcases (Ideal.ideal_prod_prime q.asIdeal).mp q.isPrime with ⟨p, hpp, hp⟩ | ⟨p, hpp, hp⟩
        · exfalso; apply hq
          rw [PrimeSpectrum.mem_zeroLocus, hp]
          rintro ⟨a, b⟩ ⟨ha, _⟩; exact ⟨(show a = 0 from ha) ▸ p.zero_mem, Submodule.mem_top⟩
        · refine ⟨⟨p, hpp⟩, fun hmem => hq (by
            rw [PrimeSpectrum.mem_zeroLocus, hp]; rintro ⟨a, b⟩ ⟨_, hb⟩; exact ⟨Submodule.mem_top, hmem hb⟩),
            PrimeSpectrum.ext (by rw [hp]; ext ⟨a, b⟩; simp [Ideal.mem_comap, Ideal.mem_prod])⟩)
      (fun p _ => by
        have := p.isPrime
        have hcomap_eq : (PrimeSpectrum.comap (RingHom.snd R R) p).asIdeal = Ideal.prod (⊤ : Ideal R) p.asIdeal := by
          ext ⟨a, b⟩; simp [Ideal.mem_comap, Ideal.mem_prod]
        exact localRingHom_bijective_of_eq (RingHom.snd R R) hcomap_eq rfl rfl
          (by ext ⟨a, b⟩; simp [Ideal.mem_comap, Ideal.mem_prod])
          (localizationAtPrime_prod_snd_bij R p.asIdeal))
    exact ⟨(CategoryTheory.asIso ((AlgebraicGeometry.Spec.map (CommRingCat.ofHom (RingHom.snd R R))).resLE UZ1 UX hle)).symm⟩
  have hUZ2_iso_UX : Nonempty ((UZ2 : AlgebraicGeometry.Scheme) ≅ (UX : AlgebraicGeometry.Scheme)) := by
    have hpre1 : ∀ p : PrimeSpectrum R,
        p ∈ PrimeSpectrum.zeroLocus (I : Set R) ↔
        PrimeSpectrum.comap (RingHom.fst R R) p ∈ PrimeSpectrum.zeroLocus (O2Z : Set (R × R)) := by
      intro p
      simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
      constructor
      · rintro hle ⟨a, b⟩ ⟨ha, _⟩; exact hle ha
      · intro hle i hi; exact hle (show (i, (0 : R)) ∈ O2Z from ⟨hi, rfl⟩)
    obtain ⟨hle, hIso⟩ := specMap_resLE_isIso (RingHom.fst R R) O2Z I hpre1
      PrimeSpectrum.isClosedEmbedding_comap_fst.isClosedMap
      (fun p₁ p₂ _ _ h => PrimeSpectrum.isClosedEmbedding_comap_fst.injective h)
      (fun q hq => by
        rcases (Ideal.ideal_prod_prime q.asIdeal).mp q.isPrime with ⟨p, hpp, hp⟩ | ⟨p, hpp, hp⟩
        · refine ⟨⟨p, hpp⟩, fun hmem => hq (by
            rw [PrimeSpectrum.mem_zeroLocus, hp]; rintro ⟨a, b⟩ ⟨ha, _⟩; exact ⟨hmem ha, Submodule.mem_top⟩),
            PrimeSpectrum.ext (by rw [hp]; ext ⟨a, b⟩; simp [Ideal.mem_comap, Ideal.mem_prod])⟩
        · exfalso; apply hq
          rw [PrimeSpectrum.mem_zeroLocus, hp]
          rintro ⟨a, b⟩ ⟨_, hb⟩; exact ⟨Submodule.mem_top, (show b = 0 from hb) ▸ p.zero_mem⟩)
      (fun p _ => by
        have := p.isPrime
        have hcomap_eq : (PrimeSpectrum.comap (RingHom.fst R R) p).asIdeal = Ideal.prod p.asIdeal (⊤ : Ideal R) := by
          ext ⟨a, b⟩; simp [Ideal.mem_comap, Ideal.mem_prod]
        exact localRingHom_bijective_of_eq (RingHom.fst R R) hcomap_eq rfl rfl
          (by ext ⟨a, b⟩; simp [Ideal.mem_comap, Ideal.mem_prod])
          (localizationAtPrime_prod_fst_bij R p.asIdeal))
    exact ⟨(CategoryTheory.asIso ((AlgebraicGeometry.Spec.map (CommRingCat.ofHom (RingHom.fst R R))).resLE UZ2 UX hle)).symm⟩
  refine ⟨⟨h_iso1, h_iso2, hUZ1_iso_UX, hUZ2_iso_UX, ?_⟩, ?_, ?_⟩
  · intro P hPp hnotIP
    have hbij_u1 := localizationAtPrime_RJoinI_J1_bij R I P hnotIP
    have hbij_u2 := localizationAtPrime_RJoinI_J2_bij R I P hnotIP
    have hbij_f1 := localizationAtPrime_prod_fst_bij R P
    have hbij_f2 := localizationAtPrime_prod_snd_bij R P
    have hf1_eq : Ideal.prod P (⊤ : Ideal R) = Ideal.comap (RingHom.fst R R) P := by
      ext ⟨a, b⟩; simp [Ideal.mem_comap, Ideal.mem_prod]
    have hf2_eq : Ideal.prod (⊤ : Ideal R) P = Ideal.comap (RingHom.snd R R) P := by
      ext ⟨a, b⟩; simp [Ideal.mem_comap, Ideal.mem_prod]
    have hcomp1 : (Localization.localRingHom (Ideal.prod P (⊤ : Ideal R)) P (RingHom.fst R R) hf1_eq).comp
        ((Localization.localRingHom (J1I R I P) (Ideal.prod P (⊤ : Ideal R)) (uPrimeI R I)
          (by ext ⟨⟨a, b⟩, hab⟩; simp [J1I, vPrimeI, uPrimeI, Ideal.mem_comap, Ideal.mem_prod])).comp
          (Localization.localRingHom P (J1I R I P) (deltaI R I) (by ext r; rfl))) = RingHom.id _ := by
      apply IsLocalization.ringHom_ext P.primeCompl
      ext r; simp [Localization.localRingHom_to_map, deltaI, uPrimeI]
    have hbij_d1 : Function.Bijective (Localization.localRingHom P (J1I R I P) (deltaI R I) (by ext r; rfl)) := by
      have hfu := hbij_f1.comp hbij_u1
      have hid : ∀ x, (Localization.localRingHom (Ideal.prod P (⊤ : Ideal R)) P (RingHom.fst R R) hf1_eq)
          ((Localization.localRingHom (J1I R I P) (Ideal.prod P (⊤ : Ideal R)) (uPrimeI R I)
            (by ext ⟨⟨a, b⟩, hab⟩; simp [J1I, vPrimeI, uPrimeI, Ideal.mem_comap, Ideal.mem_prod]))
            ((Localization.localRingHom P (J1I R I P) (deltaI R I) (by ext r; rfl)) x)) = x :=
        fun x => RingHom.congr_fun hcomp1 x
      constructor
      · intro x y h; rw [← hid x, ← hid y, h]
      · intro y
        refine ⟨Localization.localRingHom (Ideal.prod P (⊤ : Ideal R)) P (RingHom.fst R R) hf1_eq
          (Localization.localRingHom (J1I R I P) (Ideal.prod P (⊤ : Ideal R)) (uPrimeI R I)
            (by ext ⟨⟨a, b⟩, hab⟩; simp [J1I, vPrimeI, uPrimeI, Ideal.mem_comap, Ideal.mem_prod]) y), ?_⟩
        apply hfu.1
        exact hid _
    have hcomp2 : (Localization.localRingHom (Ideal.prod (⊤ : Ideal R) P) P (RingHom.snd R R) hf2_eq).comp
        ((Localization.localRingHom (J2I R I P) (Ideal.prod (⊤ : Ideal R) P) (uPrimeI R I) (by ext x; rfl)).comp
          (Localization.localRingHom P (J2I R I P) (deltaI R I)
            (by ext r; simp [J2I, uPrimeI, deltaI, Ideal.mem_comap, Ideal.mem_prod]))) = RingHom.id _ := by
      apply IsLocalization.ringHom_ext P.primeCompl
      ext r; simp [Localization.localRingHom_to_map, deltaI, uPrimeI]
    have hbij_d2 : Function.Bijective
        (Localization.localRingHom P (J2I R I P) (deltaI R I)
          (by ext r; simp [J2I, uPrimeI, deltaI, Ideal.mem_comap, Ideal.mem_prod])) := by
      have hfu := hbij_f2.comp hbij_u2
      have hid : ∀ x, (Localization.localRingHom (Ideal.prod (⊤ : Ideal R) P) P (RingHom.snd R R) hf2_eq)
          ((Localization.localRingHom (J2I R I P) (Ideal.prod (⊤ : Ideal R) P) (uPrimeI R I) (by ext x; rfl))
            ((Localization.localRingHom P (J2I R I P) (deltaI R I)
              (by ext r; simp [J2I, uPrimeI, deltaI, Ideal.mem_comap, Ideal.mem_prod])) x)) = x :=
        fun x => RingHom.congr_fun hcomp2 x
      constructor
      · intro x y h; rw [← hid x, ← hid y, h]
      · intro y
        refine ⟨Localization.localRingHom (Ideal.prod (⊤ : Ideal R) P) P (RingHom.snd R R) hf2_eq
          (Localization.localRingHom (J2I R I P) (Ideal.prod (⊤ : Ideal R) P) (uPrimeI R I) (by ext x; rfl) y), ?_⟩
        apply hfu.1
        exact hid _
    exact ⟨hbij_d1, hbij_u1, hbij_d2, hbij_u2⟩
  · -- (b) V_Y(O1) cap V_Y(O2) = V_Y(O1 + O2) ~= V_X(I)
    have hO12_eq : O1I R I ⊔ O2I R I = J1I R I I := by
      apply le_antisymm
      · refine sup_le ?_ ?_
        · intro x hx; change x.1.1 ∈ I; rw [show x.1.1 = 0 from hx]; exact I.zero_mem
        · intro x hx
          rcases x.2 with ⟨r, i, hi, h1, h2⟩
          have hx0 : x.1.2 = 0 := hx
          have : x.1.1 = -i := by linear_combination h1 - h2 + hx0
          change x.1.1 ∈ I; rw [this]; exact I.neg_mem hi
      · intro x hx
        rcases x.2 with ⟨r, i, hi, h1, h2⟩
        have hx1 : x.1.1 ∈ I := hx
        have hdecomp : x = ⟨(0, x.1.2), ⟨0, x.1.2, by rw [h2, ← h1]; exact I.add_mem hx1 hi, rfl, by ring⟩⟩ +
            ⟨(x.1.1, 0), ⟨x.1.1, -x.1.1, I.neg_mem hx1, rfl, by ring⟩⟩ := by
          apply Subtype.ext; apply Prod.ext <;> simp
        rw [hdecomp]
        exact Submodule.add_mem_sup rfl rfl
    have hzero_inter : PrimeSpectrum.zeroLocus (O1I R I : Set (RJoinI R I)) ∩
        PrimeSpectrum.zeroLocus (O2I R I : Set (RJoinI R I)) =
        PrimeSpectrum.zeroLocus ((O1I R I ⊔ O2I R I : Ideal (RJoinI R I)) : Set (RJoinI R I)) := by
      ext q
      simp only [Set.mem_inter_iff, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, sup_le_iff]
    have hleI : I ≤ Ideal.comap (deltaI R I) (O1I R I ⊔ O2I R I) := by
      rw [hO12_eq]; intro i hi; exact hi
    have hIso_b : CategoryTheory.IsIso
        (AlgebraicGeometry.Spec.map
          (CommRingCat.ofHom (Ideal.Quotient.lift I
            ((Ideal.Quotient.mk (O1I R I ⊔ O2I R I)).comp (deltaI R I))
            (fun a ha => by
              rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
              exact hleI ha)))) := by
      let f : R ⧸ I →+* RJoinI R I ⧸ (O1I R I ⊔ O2I R I) :=
        Ideal.Quotient.lift I
          ((Ideal.Quotient.mk (O1I R I ⊔ O2I R I)).comp (deltaI R I))
          (fun a ha => by
            rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
            exact hleI ha)
      let g : RJoinI R I ⧸ (O1I R I ⊔ O2I R I) →+* R ⧸ I :=
        Ideal.Quotient.lift (O1I R I ⊔ O2I R I) ((Ideal.Quotient.mk I).comp (vPrimeI R I)) (fun x hx => by
          rw [hO12_eq] at hx
          rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
          exact hx)
      have hfg : f.comp g = RingHom.id _ := by
        apply Ideal.Quotient.ringHom_ext
        ext x
        change f (Ideal.Quotient.mk I x.1.1) = Ideal.Quotient.mk (O1I R I ⊔ O2I R I) x
        change Ideal.Quotient.mk (O1I R I ⊔ O2I R I) (deltaI R I x.1.1) = Ideal.Quotient.mk (O1I R I ⊔ O2I R I) x
        rw [Ideal.Quotient.eq, hO12_eq]
        change x.1.1 - x.1.1 ∈ I; simp
      have hgf : g.comp f = RingHom.id _ := by
        apply Ideal.Quotient.ringHom_ext
        ext r; rfl
      have : CategoryTheory.IsIso (CommRingCat.ofHom f) :=
        commRingCat_isIso_of_bijective f (RingEquiv.ofRingHom f g hfg hgf).bijective
      infer_instance
    have hhomeo : Nonempty
        (({q : PrimeSpectrum (RJoinI R I) |
            q ∈ PrimeSpectrum.zeroLocus (O1I R I : Set (RJoinI R I)) ∩
                PrimeSpectrum.zeroLocus (O2I R I : Set (RJoinI R I))} : Set _) ≃ₜ
         ({p : PrimeSpectrum R | p ∈ PrimeSpectrum.zeroLocus (I : Set R)} : Set _)) := by
      have hclosed_d : IsClosedMap (PrimeSpectrum.comap (deltaI R I)) :=
        PrimeSpectrum.isClosedMap_comap_of_isIntegral (deltaI R I) (deltaI_isIntegral R I)
      have hmem_iff : ∀ q : PrimeSpectrum (RJoinI R I),
          q ∈ PrimeSpectrum.zeroLocus (O1I R I : Set (RJoinI R I)) ∩
              PrimeSpectrum.zeroLocus (O2I R I : Set (RJoinI R I)) ↔
          PrimeSpectrum.comap (deltaI R I) q ∈ PrimeSpectrum.zeroLocus (I : Set R) := by
        intro q
        rw [hzero_inter, hO12_eq]
        simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
        constructor
        · intro hle i hi; exact hle (show deltaI R I i ∈ J1I R I I from hi)
        · intro hle x hx
          have hx1 : x.1.1 ∈ I := hx
          have hdx : deltaI R I x.1.1 ∈ q.asIdeal := hle hx1
          have hOinf : O1I R I ⊓ O2I R I ≤ q.asIdeal := by
            rintro ⟨⟨a, b⟩, hab⟩ ⟨h1, h2⟩
            have h0 : (⟨(a, b), hab⟩ : RJoinI R I) = 0 := Subtype.ext (Prod.ext h1 h2)
            rw [h0]; exact q.asIdeal.zero_mem
          rcases q.isPrime.inf_le.mp hOinf with hO1 | hO2
          · have hdiff : x - deltaI R I x.1.1 ∈ O1I R I := by change x.1.1 - x.1.1 = 0; ring
            simpa using q.asIdeal.add_mem (hO1 hdiff) hdx
          · rcases x.2 with ⟨r, i, hi, h1, h2⟩
            have hx2 : x.1.2 ∈ I := by rw [h2, ← h1]; exact I.add_mem hx1 hi
            have hdx2 : deltaI R I x.1.2 ∈ q.asIdeal := hle hx2
            have hdiff : x - deltaI R I x.1.2 ∈ O2I R I := by change x.1.2 - x.1.2 = 0; ring
            simpa using q.asIdeal.add_mem (hO2 hdiff) hdx2
      let g : ({q : PrimeSpectrum (RJoinI R I) |
          q ∈ PrimeSpectrum.zeroLocus (O1I R I : Set (RJoinI R I)) ∩
              PrimeSpectrum.zeroLocus (O2I R I : Set (RJoinI R I))} : Set _) →
          ({p : PrimeSpectrum R | p ∈ PrimeSpectrum.zeroLocus (I : Set R)} : Set _) :=
        fun q => ⟨PrimeSpectrum.comap (deltaI R I) q.1, (hmem_iff q.1).mp q.2⟩
      have hcont : Continuous g :=
        Continuous.subtype_mk ((PrimeSpectrum.continuous_comap (deltaI R I)).comp continuous_subtype_val) _
      have hbij : Function.Bijective g := by
        constructor
        · intro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ heq
          apply Subtype.ext
          have hcomap := congrArg Subtype.val heq
          have := (PrimeSpectrum.comap (deltaI R I) q₁).isPrime
          have hIP : I ≤ (PrimeSpectrum.comap (deltaI R I) q₁).asIdeal := (hmem_iff q₁).mp hq₁
          have h12 := ((h14.1 (PrimeSpectrum.comap (deltaI R I) q₁).asIdeal).2.1 hIP).1
          have hq1_eq := ((h14.1 (PrimeSpectrum.comap (deltaI R I) q₁).asIdeal).1 q₁.asIdeal).mp ⟨q₁.isPrime, rfl⟩
          have hq2_eq := ((h14.1 (PrimeSpectrum.comap (deltaI R I) q₁).asIdeal).1 q₂.asIdeal).mp
            ⟨q₂.isPrime, (congrArg PrimeSpectrum.asIdeal hcomap).symm⟩
          apply PrimeSpectrum.ext
          rcases hq1_eq with h1 | h1 <;> rcases hq2_eq with h2 | h2
          · rw [h1, h2]
          · rw [h1, h2, h12]
          · rw [h1, h2, h12]
          · rw [h1, h2]
        · intro ⟨p, hp⟩
          have := p.isPrime
          let q : PrimeSpectrum (RJoinI R I) := ⟨J1I R I p.asIdeal, inferInstance⟩
          have hq_comap : PrimeSpectrum.comap (deltaI R I) q = p := PrimeSpectrum.ext (by ext r; rfl)
          have hq_mem : q ∈ PrimeSpectrum.zeroLocus (O1I R I : Set (RJoinI R I)) ∩
              PrimeSpectrum.zeroLocus (O2I R I : Set (RJoinI R I)) :=
            (hmem_iff q).mpr (by rw [hq_comap]; exact hp)
          exact ⟨⟨q, hq_mem⟩, Subtype.ext hq_comap⟩
      have hcl : IsClosedMap g := by
        intro s hs
        rw [isClosed_induced_iff] at hs ⊢
        rcases hs with ⟨C, hC, rfl⟩
        refine ⟨PrimeSpectrum.comap (deltaI R I) '' C, hclosed_d C hC, ?_⟩
        ext ⟨p, hp⟩
        simp only [Set.mem_preimage, Set.mem_image, Subtype.exists]
        constructor
        · rintro ⟨q, hqC, hfq⟩
          have hqM := (hmem_iff q).mpr (by rw [hfq]; exact hp)
          exact ⟨q, hqM, hqC, Subtype.ext hfq⟩
        · rintro ⟨q, _, hqC, hgp⟩
          exact ⟨q, hqC, congrArg Subtype.val hgp⟩
      exact ⟨(isHomeomorph_of_continuous_bijective_isClosedMap hcont hbij hcl).homeomorph⟩
    exact ⟨hzero_inter, ⟨hleI, hIso_b⟩, hhomeo⟩
  · -- (c) Localization at P >= I: (R Join I)_Pcal ~= R_P Join I_P and pullback
    intro P hPp hIP
    let Pcal : Ideal (RJoinI R I) := J1I R I P
    let IP : Ideal (Localization.AtPrime P) := Ideal.map (algebraMap R (Localization.AtPrime P)) I
    have hpi2 : Pcal = Ideal.comap (pi2JoinI R I) P := by
      ext ⟨⟨a, b⟩, ⟨r, i, hi, h1, h2⟩⟩
      dsimp only at h1 h2
      simp only [Pcal, J1I, vPrimeI, pi2JoinI, Ideal.mem_comap, RingHom.comp_apply,
        Subring.coe_subtype, RingHom.coe_fst, RingHom.coe_snd]
      rw [h2, ← h1]
      exact ⟨fun ha => P.add_mem ha (hIP hi), fun hab => by simpa using P.sub_mem hab (hIP hi)⟩
    let locV : Localization.AtPrime Pcal →+* Localization.AtPrime P :=
      Localization.localRingHom Pcal P (vPrimeI R I) rfl
    let locU : Localization.AtPrime Pcal →+* Localization.AtPrime P × Localization.AtPrime P :=
      RingHom.prod locV (Localization.localRingHom Pcal P (pi2JoinI R I) hpi2)
    have huniq : ∃! Q : Ideal (RJoinI R I), Q.IsPrime ∧ Ideal.comap (deltaI R I) Q = P := by
      refine ⟨Pcal, ⟨inferInstance, by ext r; rfl⟩, ?_⟩
      intro Q hQ
      have h12 := ((h14.1 P).2.1 hIP).1
      rcases ((h14.1 P).1 Q).mp hQ with h1 | h2
      · exact h1
      · rw [h2, ← h12]
    -- Build ring isomorphism Localization.AtPrime Pcal ≃+* RJoinI (Localization.AtPrime P) IP
    let baseHom : RJoinI R I →+* RJoinI (Localization.AtPrime P) IP :=
      { toFun := fun x =>
          ⟨(algebraMap R (Localization.AtPrime P) x.1.1, algebraMap R (Localization.AtPrime P) x.1.2), by
            rcases x.2 with ⟨r, i, hi, h1, h2⟩
            refine ⟨algebraMap R (Localization.AtPrime P) r, algebraMap R (Localization.AtPrime P) i,
              Ideal.mem_map_of_mem _ hi, by rw [h1], by rw [h2, map_add]⟩⟩
        map_one' := by apply Subtype.ext; apply Prod.ext <;> simp
        map_mul' := fun x y => by apply Subtype.ext; apply Prod.ext <;> simp
        map_zero' := by apply Subtype.ext; apply Prod.ext <;> simp
        map_add' := fun x y => by apply Subtype.ext; apply Prod.ext <;> simp }
    have hbase_units : ∀ s : Pcal.primeCompl, IsUnit (baseHom s.1) := by
      rintro ⟨⟨⟨a, b⟩, ⟨r, i, hi, h1, h2⟩⟩, hs⟩
      dsimp only at h1 h2
      have haP : a ∈ P.primeCompl := hs
      have hbP : b ∈ P.primeCompl := by
        intro hb; apply hs
        change a ∈ P
        have : a = b - i := by linear_combination h1 - h2
        rw [this]; exact P.sub_mem hb (hIP hi)
      obtain ⟨ua, hua⟩ := IsLocalization.map_units (M := P.primeCompl) (Localization.AtPrime P) ⟨a, haP⟩
      obtain ⟨ub, hub⟩ := IsLocalization.map_units (M := P.primeCompl) (Localization.AtPrime P) ⟨b, hbP⟩
      let ia : Localization.AtPrime P := ↑(ua⁻¹)
      let ib : Localization.AtPrime P := ↑(ub⁻¹)
      have hinv_mem : (ia, ib) ∈ RJoinI (Localization.AtPrime P) IP := by
        refine ⟨ia, ib - ia, ?_, rfl, by ring⟩
        have hdiff : ib - ia =
            (ia * ib) * (algebraMap R (Localization.AtPrime P) a - algebraMap R (Localization.AtPrime P) b) := by
          rw [← hua, ← hub]
          calc ib - ia
              = (ia * ↑ua) * ib - ia * (ib * ↑ub) := by rw [ua.inv_mul, ub.inv_mul]; ring
            _ = (ia * ib) * (↑ua - ↑ub) := by ring
        rw [hdiff]
        apply IP.mul_mem_left
        rw [← map_sub]
        have : a - b = -i := by linear_combination h1 - h2
        rw [this]
        exact Ideal.mem_map_of_mem _ (I.neg_mem hi)
      refine ⟨⟨baseHom ⟨(a, b), ⟨r, i, hi, h1, h2⟩⟩, ⟨(ia, ib), hinv_mem⟩, ?_, ?_⟩, rfl⟩
      · apply Subtype.ext; apply Prod.ext
        · change algebraMap R (Localization.AtPrime P) a * ia = 1; rw [← hua]; exact ua.mul_inv
        · change algebraMap R (Localization.AtPrime P) b * ib = 1; rw [← hub]; exact ub.mul_inv
      · apply Subtype.ext; apply Prod.ext
        · change ia * algebraMap R (Localization.AtPrime P) a = 1; rw [← hua]; exact ua.inv_mul
        · change ib * algebraMap R (Localization.AtPrime P) b = 1; rw [← hub]; exact ub.inv_mul
    let φ : Localization.AtPrime Pcal →+* RJoinI (Localization.AtPrime P) IP :=
      IsLocalization.lift (M := Pcal.primeCompl) (g := baseHom) hbase_units
    have hbase : ∀ a, φ (algebraMap (RJoinI R I) (Localization.AtPrime Pcal) a) = baseHom a :=
      fun a => IsLocalization.lift_eq hbase_units a
    have hφ_bij : Function.Bijective φ := by
      constructor
      · intro x y hxy
        obtain ⟨⟨a₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective Pcal.primeCompl x
        obtain ⟨⟨a₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective Pcal.primeCompl y
        have hmul_eq : baseHom (s₂.1 * a₁) = baseHom (s₁.1 * a₂) := by
          have hx : φ (IsLocalization.mk' (Localization.AtPrime Pcal) a₁ s₁) * baseHom s₁.1 = baseHom a₁ := by
            rw [← hbase s₁.1, ← map_mul, IsLocalization.mk'_spec, hbase]
          have hy : φ (IsLocalization.mk' (Localization.AtPrime Pcal) a₂ s₂) * baseHom s₂.1 = baseHom a₂ := by
            rw [← hbase s₂.1, ← map_mul, IsLocalization.mk'_spec, hbase]
          rw [map_mul, map_mul, ← hx, ← hy, hxy]; ring
        have h1eq : algebraMap R (Localization.AtPrime P) (s₂.1 * a₁).1.1 =
            algebraMap R (Localization.AtPrime P) (s₁.1 * a₂).1.1 := congrArg (fun p => p.1.1) hmul_eq
        have h2eq : algebraMap R (Localization.AtPrime P) (s₂.1 * a₁).1.2 =
            algebraMap R (Localization.AtPrime P) (s₁.1 * a₂).1.2 := congrArg (fun p => p.1.2) hmul_eq
        rw [IsLocalization.eq_iff_exists P.primeCompl] at h1eq h2eq
        rcases h1eq with ⟨c₁, hc₁⟩
        rcases h2eq with ⟨c₂, hc₂⟩
        have hc12 : deltaI R I (c₁.1 * c₂.1) ∈ Pcal.primeCompl := by
          intro hmem
          have hmulP : c₁.1 * c₂.1 ∈ P := hmem
          rcases hPp.mem_or_mem hmulP with h1 | h2
          · exact c₁.2 h1
          · exact c₂.2 h2
        rw [IsLocalization.eq]
        refine ⟨⟨deltaI R I (c₁.1 * c₂.1), hc12⟩, ?_⟩
        have hc₁' : c₁.1 * (s₂.1.1.1 * a₁.1.1) = c₁.1 * (s₁.1.1.1 * a₂.1.1) := hc₁
        have hc₂' : c₂.1 * (s₂.1.1.2 * a₁.1.2) = c₂.1 * (s₁.1.1.2 * a₂.1.2) := hc₂
        apply Subtype.ext; apply Prod.ext
        · change c₁.1 * c₂.1 * (s₂.1.1.1 * a₁.1.1) = c₁.1 * c₂.1 * (s₁.1.1.1 * a₂.1.1)
          calc c₁.1 * c₂.1 * (s₂.1.1.1 * a₁.1.1) = c₂.1 * (c₁.1 * (s₂.1.1.1 * a₁.1.1)) := by ring
            _ = c₂.1 * (c₁.1 * (s₁.1.1.1 * a₂.1.1)) := by rw [hc₁']
            _ = c₁.1 * c₂.1 * (s₁.1.1.1 * a₂.1.1) := by ring
        · change c₁.1 * c₂.1 * (s₂.1.1.2 * a₁.1.2) = c₁.1 * c₂.1 * (s₁.1.1.2 * a₂.1.2)
          calc c₁.1 * c₂.1 * (s₂.1.1.2 * a₁.1.2) = c₁.1 * (c₂.1 * (s₂.1.1.2 * a₁.1.2)) := by ring
            _ = c₁.1 * (c₂.1 * (s₁.1.1.2 * a₂.1.2)) := by rw [hc₂']
            _ = c₁.1 * c₂.1 * (s₁.1.1.2 * a₂.1.2) := by ring
      · rintro ⟨⟨x, y⟩, ⟨z, w, hw, hx, hy⟩⟩
        dsimp only at hx hy
        obtain ⟨⟨a, s⟩, hzs⟩ := IsLocalization.surj P.primeCompl z
        have hw_frac : ∃ (b : R) (t : P.primeCompl), b ∈ I ∧
            w * algebraMap R (Localization.AtPrime P) t.1 = algebraMap R (Localization.AtPrime P) b := by
          have : ∀ u ∈ IP, ∃ (b : R) (t : P.primeCompl), b ∈ I ∧
              u * algebraMap R (Localization.AtPrime P) t.1 = algebraMap R (Localization.AtPrime P) b := by
            intro u hu
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
            · rintro _ ⟨i, hi, rfl⟩
              exact ⟨i, ⟨1, fun h => hPp.ne_top (Ideal.eq_top_of_isUnit_mem P h isUnit_one)⟩, hi, by simp⟩
            · exact ⟨0, ⟨1, fun h => hPp.ne_top (Ideal.eq_top_of_isUnit_mem P h isUnit_one)⟩, I.zero_mem, by simp⟩
            · rintro u₁ u₂ _ _ ⟨b₁, t₁, hb₁, h1⟩ ⟨b₂, t₂, hb₂, h2⟩
              refine ⟨b₁ * t₂.1 + b₂ * t₁.1, t₁ * t₂, I.add_mem (I.mul_mem_right _ hb₁) (I.mul_mem_right _ hb₂), ?_⟩
              simp only [Submonoid.coe_mul, map_mul, map_add]
              calc (u₁ + u₂) * (algebraMap R (Localization.AtPrime P) t₁.1 * algebraMap R (Localization.AtPrime P) t₂.1)
                  = (u₁ * algebraMap R (Localization.AtPrime P) t₁.1) * algebraMap R (Localization.AtPrime P) t₂.1 +
                    (u₂ * algebraMap R (Localization.AtPrime P) t₂.1) * algebraMap R (Localization.AtPrime P) t₁.1 := by ring
                _ = algebraMap R (Localization.AtPrime P) b₁ * algebraMap R (Localization.AtPrime P) t₂.1 +
                    algebraMap R (Localization.AtPrime P) b₂ * algebraMap R (Localization.AtPrime P) t₁.1 := by rw [h1, h2]
            · rintro c u₁ _ ⟨b₁, t₁, hb₁, h1⟩
              obtain ⟨⟨r_c, s_c⟩, hc⟩ := IsLocalization.surj P.primeCompl c
              refine ⟨r_c * b₁, s_c * t₁, I.mul_mem_left r_c hb₁, ?_⟩
              simp only [Submonoid.coe_mul, map_mul, smul_eq_mul]
              calc (c * u₁) * (algebraMap R (Localization.AtPrime P) s_c.1 * algebraMap R (Localization.AtPrime P) t₁.1)
                  = (c * algebraMap R (Localization.AtPrime P) s_c.1) * (u₁ * algebraMap R (Localization.AtPrime P) t₁.1) := by ring
                _ = algebraMap R (Localization.AtPrime P) r_c * algebraMap R (Localization.AtPrime P) b₁ := by rw [hc, h1]
          exact this w hw
        rcases hw_frac with ⟨b, t, hbI, hwt⟩
        have hst : deltaI R I (s.1 * t.1) ∈ Pcal.primeCompl := by
          intro hmem
          rcases hPp.mem_or_mem (show s.1 * t.1 ∈ P from hmem) with h1 | h2
          · exact s.2 h1
          · exact t.2 h2
        let num : RJoinI R I :=
          ⟨(a * t.1, a * t.1 + b * s.1), ⟨a * t.1, b * s.1, I.mul_mem_right _ hbI, rfl, rfl⟩⟩
        refine ⟨IsLocalization.mk' (M := Pcal.primeCompl) (Localization.AtPrime Pcal) num ⟨deltaI R I (s.1 * t.1), hst⟩, ?_⟩
        apply (hbase_units ⟨deltaI R I (s.1 * t.1), hst⟩).mul_right_cancel
        have hspec : φ (IsLocalization.mk' (M := Pcal.primeCompl) (Localization.AtPrime Pcal) num ⟨deltaI R I (s.1 * t.1), hst⟩) *
            baseHom (deltaI R I (s.1 * t.1)) = baseHom num := by
          rw [← hbase (deltaI R I (s.1 * t.1)), ← map_mul, IsLocalization.mk'_spec, hbase]
        rw [hspec]
        apply Subtype.ext; apply Prod.ext
        · change algebraMap R (Localization.AtPrime P) (a * t.1) =
            x * algebraMap R (Localization.AtPrime P) (s.1 * t.1)
          rw [hx, map_mul, map_mul, ← hzs]; ring
        · change algebraMap R (Localization.AtPrime P) (a * t.1 + b * s.1) =
            y * algebraMap R (Localization.AtPrime P) (s.1 * t.1)
          rw [hy, map_add, map_mul, map_mul, map_mul, ← hzs, ← hwt]; ring
    let eLoc : Localization.AtPrime Pcal ≃+* RJoinI (Localization.AtPrime P) IP :=
      RingEquiv.ofBijective φ hφ_bij
    have hcomp_v : (vPrimeI (Localization.AtPrime P) IP).comp eLoc.toRingHom = locV := by
      apply IsLocalization.ringHom_ext Pcal.primeCompl
      ext x
      change (φ (algebraMap (RJoinI R I) (Localization.AtPrime Pcal) x)).1.1 =
        locV (algebraMap (RJoinI R I) (Localization.AtPrime Pcal) x)
      simp [φ, locV, baseHom, IsLocalization.lift_eq, Localization.localRingHom_to_map, vPrimeI]
    have hcomp_u : (uPrimeI (Localization.AtPrime P) IP).comp eLoc.toRingHom = locU := by
      apply IsLocalization.ringHom_ext Pcal.primeCompl
      ext x
      · change (φ (algebraMap (RJoinI R I) (Localization.AtPrime Pcal) x)).1.1 =
          locV (algebraMap (RJoinI R I) (Localization.AtPrime Pcal) x)
        simp [φ, locV, baseHom, IsLocalization.lift_eq, Localization.localRingHom_to_map, vPrimeI]
      · change (φ (algebraMap (RJoinI R I) (Localization.AtPrime Pcal) x)).1.2 =
          Localization.localRingHom Pcal P (pi2JoinI R I) hpi2 (algebraMap (RJoinI R I) (Localization.AtPrime Pcal) x)
        simp [φ, baseHom, IsLocalization.lift_eq, Localization.localRingHom_to_map, pi2JoinI]
    have hpb_base : (uMapI (Localization.AtPrime P) IP).comp (vPrimeI (Localization.AtPrime P) IP) =
        (vMapI (Localization.AtPrime P) IP).comp (uPrimeI (Localization.AtPrime P) IP) := by
      ext ⟨⟨a, b⟩, ⟨r, i, hi, h1, h2⟩⟩
      · rfl
      · dsimp only at h1 h2
        change Ideal.Quotient.mk IP a = Ideal.Quotient.mk IP b
        rw [Ideal.Quotient.eq, h1, h2]
        simpa using IP.neg_mem hi
    refine ⟨huniq, ⟨?_, ?_⟩, ⟨eLoc⟩⟩
    · change (uMapI (Localization.AtPrime P) IP).comp locV = (vMapI (Localization.AtPrime P) IP).comp locU
      rw [← hcomp_v, ← hcomp_u, ← RingHom.comp_assoc, ← RingHom.comp_assoc, hpb_base]
    · intro A _ f g hfg
      have hmem : ∀ a : A, g a ∈ RJoinI (Localization.AtPrime P) IP := by
        intro a
        have ha : uMapI (Localization.AtPrime P) IP (f a) = vMapI (Localization.AtPrime P) IP (g a) :=
          RingHom.congr_fun hfg a
        have h1 : f a = (g a).1 := congrArg Prod.fst ha
        have h2 : Ideal.Quotient.mk IP (f a) = Ideal.Quotient.mk IP (g a).2 := congrArg Prod.snd ha
        rw [Ideal.Quotient.eq] at h2
        refine ⟨f a, (g a).2 - f a, ?_, h1.symm, by ring⟩
        simpa using IP.neg_mem h2
      let h0 : A →+* RJoinI (Localization.AtPrime P) IP :=
        { toFun := fun a => ⟨g a, hmem a⟩
          map_one' := by apply Subtype.ext; exact g.map_one
          map_mul' := fun x y => by apply Subtype.ext; exact g.map_mul x y
          map_zero' := by apply Subtype.ext; exact g.map_zero
          map_add' := fun x y => by apply Subtype.ext; exact g.map_add x y }
      refine ⟨eLoc.symm.toRingHom.comp h0, ⟨?_, ?_⟩, ?_⟩
      · change locV.comp (eLoc.symm.toRingHom.comp h0) = f
        rw [← hcomp_v]
        ext a
        change (eLoc (eLoc.symm (h0 a))).1.1 = f a
        rw [eLoc.apply_symm_apply]
        exact (congrArg Prod.fst (RingHom.congr_fun hfg a)).symm
      · change locU.comp (eLoc.symm.toRingHom.comp h0) = g
        rw [← hcomp_u]
        ext a
        · change (eLoc (eLoc.symm (h0 a))).1.1 = (g a).1; rw [eLoc.apply_symm_apply]; rfl
        · change (eLoc (eLoc.symm (h0 a))).1.2 = (g a).2; rw [eLoc.apply_symm_apply]; rfl
      · intro h' ⟨_, hu'⟩
        have hu'' : locU.comp h' = g := hu'
        ext a
        apply eLoc.injective
        change eLoc (h' a) = eLoc (eLoc.symm (h0 a))
        rw [eLoc.apply_symm_apply]
        apply Subtype.ext
        have hu1 := RingHom.congr_fun (by rw [← hcomp_u] at hu''; exact hu'' :
          (uPrimeI (Localization.AtPrime P) IP).comp (eLoc.toRingHom.comp h') = g) a
        exact hu1

theorem prove_claim_16 : claim_16 := by
  intro R _ I hI0 hI1
  constructor
  · ext ⟨⟨a, b⟩, ⟨r, i, hi, h1, h2⟩⟩
    · rfl
    · dsimp only at h1 h2
      change Ideal.Quotient.mk I a = Ideal.Quotient.mk I b
      rw [Ideal.Quotient.eq, h1, h2]
      simpa using I.neg_mem hi
  · intro A _ f g hfg
    have hmem : ∀ a : A, g a ∈ RJoinI R I := by
      intro a
      have ha : uTildeI R I (f a) = vTildeI R I (g a) := RingHom.congr_fun hfg a
      have h1 : f a = Ideal.Quotient.mk I (g a).1 := congrArg Prod.fst ha
      have h2 : f a = Ideal.Quotient.mk I (g a).2 := congrArg Prod.snd ha
      have h12 : Ideal.Quotient.mk I (g a).1 = Ideal.Quotient.mk I (g a).2 := h1.symm.trans h2
      rw [Ideal.Quotient.eq] at h12
      refine ⟨(g a).1, (g a).2 - (g a).1, ?_, rfl, by ring⟩
      simpa using I.neg_mem h12
    refine ⟨{
      toFun := fun a => ⟨g a, hmem a⟩
      map_one' := by apply Subtype.ext; exact g.map_one
      map_mul' := fun x y => by apply Subtype.ext; exact g.map_mul x y
      map_zero' := by apply Subtype.ext; exact g.map_zero
      map_add' := fun x y => by apply Subtype.ext; exact g.map_add x y
    }, ⟨?_, ?_⟩, ?_⟩
    · ext a
      exact (congrArg Prod.fst (RingHom.congr_fun hfg a)).symm
    · ext a <;> rfl
    · intro h' ⟨_, hu'⟩
      ext a
      · exact congrArg Prod.fst (RingHom.congr_fun hu' a)
      · exact congrArg Prod.snd (RingHom.congr_fun hu' a)

theorem prove_claim_17 : claim_17 := by
  intro R _ _ hic
  dsimp only
  let M : Ideal R := IsLocalRing.maximalIdeal R
  have hMm : M.IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
  have hMne1 : M ≠ ⊤ := hMm.ne_top
  have hic_J : (integralClosure (RJoinIInTR R M) (FractionRing R × FractionRing R)).toSubring = RProdRInTR R := by
    let E := ESubmoduleOfIdeal R M
    have hE := ESubmoduleOfIdeal_mul R M
    have h9 := prove_claim_9 R E hE
    have hRJoin_eq : RJoinIInTR R M = RJoinEInTR R E hE := by
      ext ⟨a, b⟩
      constructor
      · rintro ⟨r, i, hi, rfl, rfl⟩
        exact ⟨r, algebraMap R (FractionRing R) i, ⟨i, hi, rfl⟩, rfl, map_add _ _ _⟩
      · rintro ⟨r, _, ⟨i, hi, rfl⟩, rfl, rfl⟩
        exact ⟨r, i, hi, rfl, (map_add _ _ _).symm⟩
    have hic_RPlus : (integralClosure (RPlusE R E hE) (FractionRing R)).toSubring =
        (integralClosure R (FractionRing R)).toSubring := by
      ext x
      change IsIntegral (RPlusE R E hE) x ↔ IsIntegral R x
      constructor
      · rintro ⟨p, hpMon, hpEval⟩
        refine ⟨p.map (RPlusEOfIdealEquiv R M).symm.toRingHom, hpMon.map _, ?_⟩
        rw [Polynomial.eval₂_map]
        have hcomp : (algebraMap R (FractionRing R)).comp (RPlusEOfIdealEquiv R M).symm.toRingHom =
            algebraMap (RPlusE R E hE) (FractionRing R) := by
          ext z; exact congrArg Subtype.val ((RPlusEOfIdealEquiv R M).apply_symm_apply z)
        rw [hcomp]; exact hpEval
      · rintro ⟨p, hpMon, hpEval⟩
        refine ⟨p.map (RPlusEOfIdealEquiv R M).toRingHom, hpMon.map _, ?_⟩
        rw [Polynomial.eval₂_map]; exact hpEval
    rw [hRJoin_eq, h9.1.1, h9.1.2.1, hic_RPlus, hic]; rfl
  refine ⟨hic_J, ?_⟩
  rintro ⟨x, y⟩ hmem hsq hcube
  rw [hic_J] at hmem
  rcases hmem with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  dsimp only at ha hb
  subst ha; subst hb
  rcases hsq with ⟨r2, m2, hm2, h2a, h2b⟩
  rcases hcube with ⟨r3, m3, hm3, h3a, h3b⟩
  have ha2 : a ^ 2 = r2 := IsFractionRing.injective R (FractionRing R) (by simpa [map_pow] using h2a)
  have hb2 : b ^ 2 = r2 + m2 := IsFractionRing.injective R (FractionRing R) (by simpa [map_pow] using h2b)
  have ha3 : a ^ 3 = r3 := IsFractionRing.injective R (FractionRing R) (by simpa [map_pow] using h3a)
  have hb3 : b ^ 3 = r3 + m3 := IsFractionRing.injective R (FractionRing R) (by simpa [map_pow] using h3b)
  have : Field (R ⧸ M) := Ideal.Quotient.field M
  let qa : R ⧸ M := Ideal.Quotient.mk M a
  let qb : R ⧸ M := Ideal.Quotient.mk M b
  have hq2 : qa ^ 2 = qb ^ 2 := by
    change Ideal.Quotient.mk M (a ^ 2) = Ideal.Quotient.mk M (b ^ 2)
    rw [Ideal.Quotient.eq, ha2, hb2]
    simpa using M.neg_mem hm2
  have hq3 : qa ^ 3 = qb ^ 3 := by
    change Ideal.Quotient.mk M (a ^ 3) = Ideal.Quotient.mk M (b ^ 3)
    rw [Ideal.Quotient.eq, ha3, hb3]
    simpa using M.neg_mem hm3
  have hq : qa = qb := by
    by_cases h0 : qa = 0
    · have hb0 : qb ^ 2 = 0 := by rw [← hq2, h0]; ring
      have : qb = 0 := eq_zero_of_pow_eq_zero hb0
      rw [h0, this]
    · have hsq0 : qa ^ 2 ≠ 0 := pow_ne_zero 2 h0
      have hmul : qa * qa ^ 2 = qb * qa ^ 2 := by
        calc qa * qa ^ 2 = qa ^ 3 := by ring
          _ = qb ^ 3 := hq3
          _ = qb * qb ^ 2 := by ring
          _ = qb * qa ^ 2 := by rw [hq2]
      exact mul_right_cancel₀ hsq0 hmul
  have habM : b - a ∈ M := by
    have : a - b ∈ M := Ideal.Quotient.eq.mp hq
    simpa using M.neg_mem this
  exact ⟨a, b - a, habM, rfl, by dsimp only; congr 1; ring⟩

theorem prove_claim_18 : claim_18 := by
  intro R _ E hE
  let O1Z : Ideal (R × RPlusE R E hE) := Ideal.prod (⊥ : Ideal R) (EIdealInRPlusE R E hE)
  have h6 := prove_claim_6 R E hE
  have hint : Algebra.IsIntegral (RJoinE R E hE) (R × RPlusE R E hE) := h6.2.1
  have hsurj_a : Function.Surjective (PrimeSpectrum.comap (uPrimeE R E hE)) := by
    intro q
    have := q.isPrime
    have hbot : Ideal.under (RJoinE R E hE) (⊥ : Ideal (R × RPlusE R E hE)) ≤ q.asIdeal := by
      intro x hx
      have hx0 : (x : R × RPlusE R E hE) = 0 := hx
      have : x = 0 := Subtype.ext hx0
      rw [this]; exact q.asIdeal.zero_mem
    obtain ⟨P, -, hPp, hPlies⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral q.asIdeal (⊥ : Ideal (R × RPlusE R E hE)) hbot
    exact ⟨⟨P, hPp⟩, PrimeSpectrum.ext hPlies⟩
  have hO1_iff : ∀ q : PrimeSpectrum (R × RPlusE R E hE),
      q ∈ PrimeSpectrum.zeroLocus (O1Z : Set (R × RPlusE R E hE)) ↔
      PrimeSpectrum.comap (uPrimeE R E hE) q ∈ PrimeSpectrum.zeroLocus (O1E R E hE : Set (RJoinE R E hE)) := by
    intro q
    simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
    constructor
    · intro hle x hx
      apply hle
      have hx0 : x.1.1 = 0 := hx
      rcases x.2 with ⟨r, e, he, h1, h2⟩
      refine ⟨hx0, ?_⟩
      change (x.1.2 : FractionRing R) ∈ E
      rw [h2, ← h1, hx0, map_zero, zero_add]
      exact he
    · rintro hle ⟨a, b⟩ ⟨ha, hb⟩
      have ha0 : a = 0 := ha
      subst ha0
      exact hle (show (⟨(0, b), ⟨0, b.1, hb, rfl, by simp⟩⟩ : RJoinE R E hE) ∈ O1E R E hE from rfl)
  have hloc_bij : ∀ (Q : Ideal (R × RPlusE R E hE)) [Q.IsPrime], ¬ O1Z ≤ Q →
      have : (Ideal.comap (uPrimeE R E hE) Q).IsPrime := Ideal.IsPrime.comap (uPrimeE R E hE)
      Function.Bijective
        (Localization.localRingHom (Ideal.comap (uPrimeE R E hE) Q) Q (uPrimeE R E hE) rfl) := by
    intro Q hQp hnotO1
    have : (Ideal.comap (uPrimeE R E hE) Q).IsPrime := Ideal.IsPrime.comap (uPrimeE R E hE)
    rcases (Ideal.ideal_prod_prime Q).mp hQp with ⟨p, hpp, hp⟩ | ⟨q, hqp, hq⟩
    · exfalso; apply hnotO1
      rw [hp]; rintro ⟨a, b⟩ ⟨ha, _⟩; exact ⟨(show a = 0 from ha) ▸ p.zero_mem, Submodule.mem_top⟩
    · have he_ex : ∃ e : RPlusE R E hE, e ∈ EIdealInRPlusE R E hE ∧ e ∉ q := by
        by_contra h; push Not at h; apply hnotO1
        rw [hq]; rintro ⟨a, b⟩ ⟨_, hb⟩; exact ⟨Submodule.mem_top, h b hb⟩
      rcases he_ex with ⟨e₀, he₀E, he₀q⟩
      let eJ : RJoinE R E hE := ⟨(0, e₀), ⟨0, e₀.1, he₀E, rfl, by simp⟩⟩
      let φ := Localization.localRingHom (Ideal.comap (uPrimeE R E hE) Q) Q (uPrimeE R E hE) rfl
      constructor
      · intro x y hxy
        obtain ⟨⟨a₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective (Ideal.comap (uPrimeE R E hE) Q).primeCompl x
        obtain ⟨⟨a₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective (Ideal.comap (uPrimeE R E hE) Q).primeCompl y
        simp only [Localization.localRingHom_mk'] at hxy
        rw [IsLocalization.eq] at hxy ⊢
        rcases hxy with ⟨⟨c, hcQ⟩, hceq⟩
        have hce_mem : c * eJ.1 ∈ RJoinE R E hE := by
          refine ⟨0, (c.2 * e₀).1, (EIdealInRPlusE R E hE).mul_mem_left c.2 he₀E, ?_, ?_⟩
          · change c.1 * 0 = 0; ring
          · change (c.2 * e₀).1 = algebraMap R (FractionRing R) 0 + (c.2 * e₀).1; simp
        have hce_not : (⟨c * eJ.1, hce_mem⟩ : RJoinE R E hE) ∈ (Ideal.comap (uPrimeE R E hE) Q).primeCompl := by
          intro hmem
          have hmemQ : c * eJ.1 ∈ Q := hmem
          have hcQ' : c ∉ Q := hcQ
          rw [hq] at hmemQ hcQ'
          have hc2 : c.2 ∉ q := fun h => hcQ' ⟨Submodule.mem_top, h⟩
          rcases hqp.mem_or_mem hmemQ.2 with h1 | h2
          · exact hc2 h1
          · exact he₀q h2
        refine ⟨⟨⟨c * eJ.1, hce_mem⟩, hce_not⟩, ?_⟩
        apply Subtype.ext
        have hceq' : c * (s₂.1.1 * a₁.1) = c * (s₁.1.1 * a₂.1) := hceq
        change c * eJ.1 * (s₂.1.1 * a₁.1) = c * eJ.1 * (s₁.1.1 * a₂.1)
        calc c * eJ.1 * (s₂.1.1 * a₁.1) = eJ.1 * (c * (s₂.1.1 * a₁.1)) := by ring
          _ = eJ.1 * (c * (s₁.1.1 * a₂.1)) := by rw [hceq']
          _ = c * eJ.1 * (s₁.1.1 * a₂.1) := by ring
      · intro z
        obtain ⟨⟨⟨a, b⟩, ⟨⟨s, t⟩, hstQ⟩⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl z
        have ha_mem : (0, b * e₀) ∈ RJoinE R E hE :=
          ⟨0, (b * e₀).1, (EIdealInRPlusE R E hE).mul_mem_left b he₀E, rfl, by simp⟩
        have hs_mem : (0, t * e₀) ∈ RJoinE R E hE :=
          ⟨0, (t * e₀).1, (EIdealInRPlusE R E hE).mul_mem_left t he₀E, rfl, by simp⟩
        have hs_not : (⟨(0, t * e₀), hs_mem⟩ : RJoinE R E hE) ∈ (Ideal.comap (uPrimeE R E hE) Q).primeCompl := by
          intro hmem
          have hmemQ : ((0 : R), t * e₀) ∈ Q := hmem
          have hstQ' : (s, t) ∉ Q := hstQ
          rw [hq] at hmemQ hstQ'
          have ht : t ∉ q := fun h => hstQ' ⟨Submodule.mem_top, h⟩
          rcases hqp.mem_or_mem hmemQ.2 with h1 | h2
          · exact ht h1
          · exact he₀q h2
        refine ⟨IsLocalization.mk' (M := (Ideal.comap (uPrimeE R E hE) Q).primeCompl)
            (Localization.AtPrime (Ideal.comap (uPrimeE R E hE) Q))
            ⟨(0, b * e₀), ha_mem⟩ ⟨⟨(0, t * e₀), hs_mem⟩, hs_not⟩, ?_⟩
        simp only [Localization.localRingHom_mk']
        rw [IsLocalization.eq]
        have h01Q : ((0 : R), (1 : RPlusE R E hE)) ∈ Q.primeCompl := by
          change ((0 : R), (1 : RPlusE R E hE)) ∉ Q
          rw [hq]; intro h
          exact hqp.ne_top (Ideal.eq_top_of_isUnit_mem q h.2 isUnit_one)
        refine ⟨⟨(0, 1), h01Q⟩, ?_⟩
        apply Prod.ext
        · simp
        · dsimp only [uPrimeE]; change 1 * (t * (b * e₀)) = 1 * (t * e₀ * b); ring
  refine ⟨hsurj_a, ⟨?_, hloc_bij⟩, ⟨?_, ?_⟩⟩
  · have hmap : ∀ q : PrimeSpectrum (R × RPlusE R E hE),
        q ∉ PrimeSpectrum.zeroLocus (O1Z : Set (R × RPlusE R E hE)) →
        PrimeSpectrum.comap (uPrimeE R E hE) q ∉
          PrimeSpectrum.zeroLocus (O1E R E hE : Set (RJoinE R E hE)) :=
      fun q hq hmem => hq ((hO1_iff q).mpr hmem)
    refine ⟨hmap, ?_⟩
    let g : ({p : PrimeSpectrum (R × RPlusE R E hE) |
          p ∉ PrimeSpectrum.zeroLocus (O1Z : Set (R × RPlusE R E hE))} : Set _) →
        ({p : PrimeSpectrum (RJoinE R E hE) |
          p ∉ PrimeSpectrum.zeroLocus (O1E R E hE : Set (RJoinE R E hE))} : Set _) :=
      fun q => ⟨PrimeSpectrum.comap (uPrimeE R E hE) q.1, hmap q.1 q.2⟩
    have hcont : Continuous g :=
      Continuous.subtype_mk ((PrimeSpectrum.continuous_comap (uPrimeE R E hE)).comp continuous_subtype_val) _
    have hcl_u : IsClosedMap (PrimeSpectrum.comap (uPrimeE R E hE)) :=
      PrimeSpectrum.isClosedMap_comap_of_isIntegral (uPrimeE R E hE)
        (fun x => hint.isIntegral x)
    have hbij : Function.Bijective g := by
      constructor
      · intro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ heq
        apply Subtype.ext
        have hcomap : PrimeSpectrum.comap (uPrimeE R E hE) q₁ = PrimeSpectrum.comap (uPrimeE R E hE) q₂ :=
          congrArg Subtype.val heq
        have hform : ∀ q : PrimeSpectrum (R × RPlusE R E hE),
            q ∉ PrimeSpectrum.zeroLocus (O1Z : Set (R × RPlusE R E hE)) →
            ∃ qp : Ideal (RPlusE R E hE), qp.IsPrime ∧ ¬ EIdealInRPlusE R E hE ≤ qp ∧ q.asIdeal = Ideal.prod ⊤ qp := by
          intro q hq
          rcases (Ideal.ideal_prod_prime q.asIdeal).mp q.isPrime with ⟨p, hpp, hp⟩ | ⟨qp, hqp, hqp_eq⟩
          · exfalso; apply hq
            rw [PrimeSpectrum.mem_zeroLocus, hp]
            rintro ⟨a, b⟩ ⟨ha, _⟩; exact ⟨(show a = 0 from ha) ▸ p.zero_mem, Submodule.mem_top⟩
          · refine ⟨qp, hqp, ?_, hqp_eq⟩
            intro hle; apply hq
            rw [PrimeSpectrum.mem_zeroLocus, hqp_eq]
            rintro ⟨a, b⟩ ⟨_, hb⟩; exact ⟨Submodule.mem_top, hle hb⟩
        rcases hform q₁ hq₁ with ⟨qp₁, hqp₁, hnot₁, hq₁eq⟩
        rcases hform q₂ hq₂ with ⟨qp₂, hqp₂, hnot₂, hq₂eq⟩
        apply PrimeSpectrum.ext
        rw [hq₁eq, hq₂eq]
        congr 1
        ext ⟨z, r, e, he, hz⟩
        let w : RJoinE R E hE := ⟨(r, ⟨z, ⟨r, e, he, hz⟩⟩), ⟨r, e, he, rfl, hz⟩⟩
        have h1 : w ∈ (PrimeSpectrum.comap (uPrimeE R E hE) q₁).asIdeal ↔ ⟨z, ⟨r, e, he, hz⟩⟩ ∈ qp₁ := by
          change (r, ⟨z, ⟨r, e, he, hz⟩⟩) ∈ q₁.asIdeal ↔ _; rw [hq₁eq]; simp [Ideal.mem_prod]
        have h2 : w ∈ (PrimeSpectrum.comap (uPrimeE R E hE) q₂).asIdeal ↔ ⟨z, ⟨r, e, he, hz⟩⟩ ∈ qp₂ := by
          change (r, ⟨z, ⟨r, e, he, hz⟩⟩) ∈ q₂.asIdeal ↔ _; rw [hq₂eq]; simp [Ideal.mem_prod]
        rw [← h1, ← h2, hcomap]
      · intro ⟨y, hy⟩
        obtain ⟨q, hq⟩ := hsurj_a y
        have hq_mem : q ∉ PrimeSpectrum.zeroLocus (O1Z : Set (R × RPlusE R E hE)) := by
          intro hmem; apply hy; rw [← hq]; exact (hO1_iff q).mp hmem
        exact ⟨⟨q, hq_mem⟩, Subtype.ext hq⟩
    have hcl : IsClosedMap g := by
      intro s hs
      rw [isClosed_induced_iff] at hs ⊢
      rcases hs with ⟨C, hC, rfl⟩
      refine ⟨PrimeSpectrum.comap (uPrimeE R E hE) '' C, hcl_u C hC, ?_⟩
      ext ⟨y, hy⟩
      simp only [Set.mem_preimage, Set.mem_image, Subtype.exists]
      constructor
      · rintro ⟨q, hqC, hfq⟩
        have hqM : q ∉ PrimeSpectrum.zeroLocus (O1Z : Set (R × RPlusE R E hE)) := by
          intro hmem; apply hy; rw [← hfq]; exact (hO1_iff q).mp hmem
        exact ⟨q, hqM, hqC, Subtype.ext hfq⟩
      · rintro ⟨q, _, hqC, hgp⟩
        exact ⟨q, hqC, congrArg Subtype.val hgp⟩
    exact isHomeomorph_of_continuous_bijective_isClosedMap hcont hbij hcl
  · have hsurj_v : Function.Surjective (vPrimeE R E hE) := fun r => ⟨deltaE R E hE r, rfl⟩
    have hmap : ∀ p : PrimeSpectrum R,
        PrimeSpectrum.comap (vPrimeE R E hE) p ∈
          PrimeSpectrum.zeroLocus (O1E R E hE : Set (RJoinE R E hE)) := by
      intro p x hx
      change (vPrimeE R E hE x) ∈ p.asIdeal
      rw [show vPrimeE R E hE x = 0 from hx]; exact p.asIdeal.zero_mem
    refine ⟨hmap, ?_⟩
    let g : PrimeSpectrum R →
        ({q : PrimeSpectrum (RJoinE R E hE) |
          q ∈ PrimeSpectrum.zeroLocus (O1E R E hE : Set (RJoinE R E hE))} : Set _) :=
      fun p => ⟨PrimeSpectrum.comap (vPrimeE R E hE) p, hmap p⟩
    have hce := PrimeSpectrum.isClosedEmbedding_comap_of_surjective R (vPrimeE R E hE) hsurj_v
    have hcont : Continuous g :=
      Continuous.subtype_mk ((PrimeSpectrum.continuous_comap (vPrimeE R E hE))) _
    have hbij : Function.Bijective g := by
      constructor
      · intro p₁ p₂ heq
        exact hce.injective (congrArg Subtype.val heq)
      · intro ⟨q, hq⟩
        have hq_mem : q ∈ Set.range (PrimeSpectrum.comap (vPrimeE R E hE)) := by
          rw [range_comap_of_surjective R (vPrimeE R E hE) hsurj_v]
          exact hq
        rcases hq_mem with ⟨p, hp⟩
        exact ⟨p, Subtype.ext hp⟩
    have hcl : IsClosedMap g := by
      intro s hs
      rw [isClosed_induced_iff]
      refine ⟨PrimeSpectrum.comap (vPrimeE R E hE) '' s, hce.isClosedMap s hs, ?_⟩
      ext ⟨q, hq⟩
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨p, hps, hfp⟩; exact ⟨p, hps, Subtype.ext hfp⟩
      · rintro ⟨p, hps, hgp⟩; exact ⟨p, hps, congrArg Subtype.val hgp⟩
    exact isHomeomorph_of_continuous_bijective_isClosedMap hcont hbij hcl
  · intro Q hQp hO1Q
    have hsurj_v : Function.Surjective (vPrimeE R E hE) := fun r => ⟨deltaE R E hE r, rfl⟩
    let P := Ideal.map (vPrimeE R E hE) Q
    have hker : RingHom.ker ((Ideal.Quotient.mk P).comp (vPrimeE R E hE)) = Q := by
      ext x
      simp only [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, P]
      constructor
      · intro hx
        have hx' : x ∈ Ideal.comap (vPrimeE R E hE) (Ideal.map (vPrimeE R E hE) Q) := hx
        rw [Ideal.comap_map_of_surjective (vPrimeE R E hE) hsurj_v] at hx'
        exact (sup_eq_left.mpr hO1Q) ▸ hx'
      · intro hx; exact Ideal.mem_map_of_mem (vPrimeE R E hE) hx
    have hsurj : Function.Surjective ((Ideal.Quotient.mk P).comp (vPrimeE R E hE)) :=
      Ideal.Quotient.mk_surjective.comp hsurj_v
    exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)⟩

end Audit.A3549
