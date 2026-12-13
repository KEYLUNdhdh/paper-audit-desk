import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

set_option autoImplicit false

namespace Audit.A3104

open scoped BigOperators Classical
open Filter Topology

-- D6. U x b i is the coefficient on Alice's x for input logical i and half b.
-- The full code vector on x,b uses U x b i divided by the square root of q^c.
abbrev Words (q m : ℕ) := Fin m → Fin q
abbrev Enc (q n k c : ℕ) := Words q n → Words q c → Words q k → ℂ

def isEncoding {q n k c : ℕ} (U : Enc q n k c) : Prop :=
  ∀ b b' i j, ∑ x, star (U x b i) * U x b' j =
    if b = b' ∧ i = j then 1 else 0

def supportedOn {q n : ℕ} (S : Finset (Fin n)) (E : Words q n → Words q n → ℂ) : Prop :=
  ∃ B : (S → Fin q) → (S → Fin q) → ℂ, ∀ x y,
    E x y = if ∀ t, t ∉ S → x t = y t then
       B (fun t => x t.val) (fun t => y t.val) else 0

-- Compression of E tensor the identity on the receiver. At k=0 require purity.
def detects {q n k c : ℕ} (U : Enc q n k c) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card < d → ∀ E : Words q n → Words q n → ℂ,
    supportedOn S E → ∃ z : ℂ,
      (k = 0 → z * (q : ℂ)^n = ∑ x, E x x) ∧
      ∀ i j, (∑ b, ∑ x, ∑ y, star (U x b i) * E x y * U y b j) =
        if i = j then (q : ℂ)^c * z else 0

def validEncoding {q n k c : ℕ} (U : Enc q n k c) (d : ℕ) : Prop :=
  IsPrimePow q ∧ 0 < n ∧ 0 < d ∧ d ≤ n + 1 ∧ isEncoding U ∧ detects U d

-- K,C are signed expressions. Neither logical size nor entanglement is truncated.
def EA (q n : ℕ) (K : ℤ) (d : ℕ) (C : ℤ) : Prop :=
  ∃ k c : ℕ, (k : ℤ) = K ∧ (c : ℤ) = C ∧ ∃ U : Enc q n k c, validEncoding U d

def singletonEq (n : ℕ) (K : ℤ) (d : ℕ) (C : ℤ) : Prop :=
  (n : ℤ) + C - K = 2 * ((d : ℤ) - 1)

def mdsea (q n : ℕ) (K : ℤ) (d : ℕ) (C : ℤ) : Prop :=
  EA q n K d C ∧ singletonEq n K d C

def maxEA (q n : ℕ) (K : ℤ) (d : ℕ) (C : ℤ) : Prop :=
  EA q n K d C ∧ C = (n : ℤ) - K

abbrev Code (F : Type) [Field F] (n : ℕ) := Submodule F (Fin n → F)
abbrev Mat (F : Type) (a b : ℕ) := Matrix (Fin a) (Fin b) F
def alphabet (F : Type) [Fintype F] (q : ℕ) : Prop :=
  IsPrimePow q ∧ Fintype.card F = q
def sizeCode {F : Type} [Field F] {n : ℕ} (C : Code F n) (k : ℕ) : Prop :=
  0 < k ∧ k ≤ n ∧ Module.finrank F C = k
noncomputable def wt {F : Type} [Field F] {n : ℕ} (x : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i => x i ≠ 0)).card
def distCode {F : Type} [Field F] {n : ℕ} (C : Code F n) (d : ℕ) : Prop :=
  0 < d ∧ IsLeast {r : ℕ | ∃ x ∈ C, x ≠ 0 ∧ wt x = r} d
def linear {F : Type} [Field F] {n : ℕ} (C : Code F n) (k d : ℕ) : Prop :=
  sizeCode C k ∧ distCode C d
def dual {F : Type} [Field F] {n : ℕ} (t : ℕ) (C : Code F n) : Code F n where
  carrier := {x | ∀ y ∈ C, ∑ j, x j * y j ^ t = 0}
  zero_mem' := by intro y hy; simp
  add_mem' := by
    intro x y hx hy z hz
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx z hz, hy z hz, add_zero]
  smul_mem' := by
    intro a x hx y hy
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx y hy, mul_zero]
noncomputable def hdim {F : Type} [Field F] {n : ℕ} (t : ℕ) (C : Code F n) : ℕ :=
  Module.finrank F (C ⊓ dual t C : Code F n)
def LCD {F : Type} [Field F] {n : ℕ} (C : Code F n) : Prop :=
  C ⊓ dual 1 C = ⊥
def gen {F : Type} [Field F] {n k : ℕ} (G : Mat F k n) (C : Code F n) : Prop :=
  LinearIndependent F (fun i => G i) ∧ Submodule.span F (Set.range fun i => G i) = C
def checkM {F : Type} [Field F] {n r : ℕ} (H : Mat F r n) (C : Code F n) : Prop :=
  gen H (dual 1 C)
def dagger {F : Type} [Field F] {n r : ℕ} (t : ℕ) (H : Mat F r n) : Mat F n r :=
  Matrix.of (fun i j => H j i ^ t)

def nodes {F : Type} [Field F] {n : ℕ} (γ w : Fin n → F) : Prop :=
  (∀ j, γ j ≠ 0) ∧ Function.Injective w
def vand {F : Type} [Field F] {n : ℕ} (k : ℕ) (γ w : Fin n → F) : Mat F k n :=
  Matrix.of (fun i j => γ j * w j ^ i.val)
noncomputable def grs {F : Type} [Field F] {n : ℕ} (k : ℕ) (γ w : Fin n → F) : Code F n :=
  Submodule.span F (Set.range fun i => vand k γ w i)

-- Formula (1) retains the final v_n. Its binding is unresolved. Formula (2) has its own check.
def evalPrint {F : Type} [Field F] {n : ℕ} (k : ℕ) (γ w : Fin n → F) (vLast : F) :
    Set (Fin n → F) :=
  {x | ∃ f : Polynomial F, f.degree < (k : WithBot ℕ) ∧
      ∀ j : Fin n, x j = γ j * f.eval (if j.val+1 = n then vLast else w j)}

def claim_32 : Prop :=
  ∀ (ℓ n k : ℕ) (F : Type) [Field F] [Fintype F], alphabet F ℓ →
    0 < n → n ≤ ℓ → k ≤ n →
    let q := Fintype.card F
    n ≤ q → ∀ γ w : Fin n → F, nodes γ w →
      Module.finrank F (grs k γ w) = k ∧ gen (vand k γ w) (grs k γ w) ∧
      (grs k γ w : Set (Fin n → F)) = {x | ∃ f : Polynomial F, f.degree < (k : WithBot ℕ) ∧
        ∀ j : Fin n, x j = γ j * f.eval (w j)}

-- The empty minimum at dimension zero is conventionally n+1 in MDS statements.
def linearOrZero {F : Type} [Field F] {n : ℕ} (C : Code F n) (k d : ℕ) : Prop :=
  linear C k d ∨ (C = ⊥ ∧ k = 0 ∧ d = n+1)

def claim_33 : Prop :=
  ∀ (l n k : ℕ) (F : Type) [Field F] [Fintype F], alphabet F l →
    0 < n → n ≤ l → k ≤ n → ∀ γ w : Fin n → F, nodes γ w →
      linearOrZero (grs k γ w) k (n-k+1) ∧
      (∀ q : ℕ, IsPrimePow q → l = q^2 →
        ∃ β v : Fin n → F, nodes β v ∧ dual q (grs k γ w) = grs (n-k) β v)

-- D15. Block columns at index zero and last row at index r.
def extended {F : Type} [Field F] {n r : ℕ} (H : Mat F r n)
    (x : Fin n → F) (a : F) : Mat F (r+1) (n+1) :=
  Matrix.of fun i => Fin.lastCases (Fin.cons a x) (fun t => Fin.cons 0 (H t)) i



def claim_13 : Prop :=
  ∀ (q n k : ℕ) (F : Type) [Field F] [Fintype F], IsPrimePow q → 2 < q →
    alphabet F (q^2) → 1 ≤ n → n ≤ q^2 →
    ∀ γ w : Fin n → F, nodes γ w →
      let C := grs k γ w
      linear C k (n-k+1) → dual q C ≤ C →
      ∃ β v : Fin n → F, nodes β v ∧ gen (vand (n-k) β v) (dual q C) ∧
        let H := vand (n-k) β v
        let x := fun j => β j * v j ^ (n-k)
        ∀ a : F, a ≠ 0 → a^(q+1) ≠ -(∑ j, x j * x j^q) →
          let H' := extended H x a
          (∃ C' : Code F (n+1), checkM H' C' ∧ linear C' k (n-k+2)) ∧
          (H' * dagger q H').rank = 1 ∧ mdsea q (n+1) (2*(k : ℤ)-n) (n-k+2) 1 ∧
          mdsea q (n+1) 1 (k+1) (2*(k : ℤ)-n-1)

def lengthChoice (q n r : ℕ) : Prop :=
  1 ≤ r ∧ r ≤ q+1 ∧ (n = (q-1)*r ∨ n = (q-1)*r+1)

-- The three clauses are implications. No extra case is inserted at the gap.


lemma noFirstRuleAtOne (q : ℕ) (hq : 2 < q) {i : ℕ}
    (hi : 0 < i) (hl : (i-1)*(q-1) < 1) :
    ¬(1 = (i-1)*(q-1)) ∧ ¬((i-1)*(q-1)+1 < 1 ∧ 1 ≤ q*(i-1)+i+1) ∧
      ¬(q*(i-1)+i+1 < 1 ∧ 1 ≤ i*(q-1)) := by
  omega

noncomputable def hSeq {F : Type} [Field F] {n : ℕ}
    (q : ℕ) (γ w : Fin n → F) (k : ℕ) : ℤ := hdim q (grs k γ w)

def claim_17 : Prop :=
  ∀ (q n r : ℕ) (F : Type) [Field F] [Fintype F], IsPrimePow q → 2 < q →
    alphabet F (q^2) → lengthChoice q n r → Nat.Coprime r q →
      ∃ γ w : Fin n → F, nodes γ w ∧
        let h := hSeq q γ w
        h 0 = 0 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n →
          ∃ i : ℕ, 0 < i ∧ (i-1)*(q-1) < k ∧ k ≤ i*(q-1) ∧
            (k = (i-1)*(q-1) → h k = h (k-1)) ∧
            ((i-1)*(q-1)+1 < k → k ≤ q*(i-1)+i+1 → h k = h (k-1)-1) ∧
            (q*(i-1)+i+1 < k → k ≤ i*(q-1) → h k = h (k-1)+1)

def scaledLCD (F : Type) [Field F] (q k d s N c : ℕ) : Prop :=
  ∃ (d' : ℕ) (C : Code F N) (H : Mat F (N-k) N), d ≤ d' ∧ d' ≤ s*d-1 ∧
    linear C k d' ∧ LCD C ∧ checkM H C ∧ (H * H.transpose).rank = c ∧
    EA q N k d' c ∧ ((k : ℝ)-c)/N > 0 ∧ (k : ℝ)/N > 1/2

def claim_26 : Prop :=
  ∀ (q n k d : ℕ) (F : Type) [Field F] [Fintype F], alphabet F q →
    (∃ C : Code F n, linear C k d) →
      (Even q → (k : ℝ)/n > 2/3 → scaledLCD F q k d 2 (2*n-k) (2*n-2*k)) ∧
      (q%4 = 1 → (k : ℝ)/n > 3/4 → scaledLCD F q k d 3 (3*n-2*k) (3*n-3*k)) ∧
      (q%4 = 3 → (k : ℝ)/n > 4/5 → scaledLCD F q k d 4 (4*n-3*k) (4*n-4*k))

def cyclic {F : Type} [Field F] {n : ℕ} (C : Code F n) : Prop :=
  ∀ x ∈ C, (fun i : Fin n => x ⟨(i.val+n-1)%n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) ∈ C

noncomputable def polyWord {F : Type} [Field F] {n : ℕ} (x : Fin n → F) : Polynomial F :=
  ∑ i, Polynomial.C (x i) * Polynomial.X ^ i.val

def generatedBy {F : Type} [Field F] {n : ℕ} (C : Code F n) (g : Polynomial F) : Prop :=
  g.Monic ∧ g ∣ Polynomial.X^n - 1 ∧ ∀ x, x ∈ C ↔ g ∣ polyWord x

def reciprocal {F : Type} [Field F] (g : Polynomial F) : Prop :=
  g.eval 0 ≠ 0 ∧ g = Polynomial.C (g.eval 0)⁻¹ * g.reverse

def claim_23 : Prop :=
  ∀ (q n k d : ℕ) (F : Type) [Field F] [Fintype F], alphabet F q →
    Nat.Coprime n q → ∀ (C : Code F n) (g : Polynomial F),
      linear C k d → cyclic C → generatedBy C g → (LCD C ↔ reciprocal g)

def primitiveRoot {E : Type} [Field E] (a : E) (n : ℕ) : Prop :=
  a^n = 1 ∧ ∀ m : ℕ, a^m = 1 → n ∣ m
def rootSet {F E : Type} [Field F] [Field E] [Algebra F E]
    (n : ℕ) (g : Polynomial F) (a : E) : Set ℕ :=
  {i | i < n ∧ g.eval₂ (algebraMap F E) (a^i) = 0}
def cosetOf (n q m a : ℕ) : Set ℕ :=
  {b | ∃ j : ℕ, j < m ∧ b = a * q^j % n}

noncomputable def rsGen {F : Type} [Field F] (a : F) (t : ℕ) : Polynomial F :=
  ∏ i ∈ Finset.range t, (Polynomial.X - Polynomial.C (a^(i+1)))

def claim_9 : Prop :=
  ∀ (q n k r : ℕ) (F : Type) [Field F] [Fintype F], alphabet F q →
    n = q-1 → 1 ≤ k → k ≤ n → 1 ≤ r → k+r = n+1 →
    ∀ a : F, primitiveRoot a n →
      ∃ C : Code F n, cyclic C ∧ generatedBy C (rsGen a (r-1)) ∧ linear C k r ∧
        (∀ b : ℕ, b < n → cosetOf n q 1 b = {b}) ∧
        generatedBy (dual 1 C) (rsGen a k) ∧
        (n < 2*k ↔ 2*r < n+1) ∧
        (n < 2*k →
          let l := 2*k-n
          dual 1 C ≤ C ∧ rootSet n (rsGen a (r-1)) a = Set.Icc 1 r ∧
          rootSet n (rsGen a k) a = {i : ℕ | 1 ≤ i ∧ (i:ℤ) ≤ (r:ℤ)-l} ∧
          (3 < q → ∀ c : ℕ, c ≤ l → ∃ d' : ℕ, d' ≥ n-k+1 ∧
            EA q (q+c-1) (2*(k : ℤ)+1-q) d' c))

theorem pow4prime : IsPrimePow 4 := isPrimePow_nat_iff 4 |>.mpr ⟨2,2,by decide,by decide,by decide⟩
theorem pow16prime : IsPrimePow (4^2) := pow4prime.pow (by decide)

theorem primitiveUnit (F : Type) [Field F] [Fintype F] (n : ℕ) (hc : Fintype.card F = n+1) :
    ∃ a : F, a ≠ 0 ∧ primitiveRoot a n := by
  obtain ⟨u,hu⟩ := IsCyclic.exists_generator (α := Fˣ)
  have ord : orderOf u = n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_units, Nat.card_eq_fintype_card, hc]
    simp
  refine ⟨u, u.ne_zero, ?_, ?_⟩
  · have ht : u ^ n = 1 := by rw [← ord, pow_orderOf_eq_one]
    simpa using congrArg (fun t : Fˣ => (t : F)) ht
  · intro j hj
    rw [← ord, orderOf_dvd_iff_pow_eq_one]
    apply Units.ext
    simpa using hj

theorem refute_claim_9 : ¬ claim_9 := by
  intro h
  let F := GaloisField 2 2
  let _ : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 2 (by decide)
  obtain ⟨a,_,ha⟩ := primitiveUnit F 3 hc
  obtain ⟨_,_,_,_,_,_,heq,_⟩ := h 4 3 2 2 F ⟨pow4prime,hc⟩ rfl (by decide)
    (by decide) (by decide) (by decide) a ha
  exact (show ¬ 2*2 < 3+1 by decide) (heq.mp (by decide))

lemma rsBoundaryComparison {n k r : ℕ} (h : k+r=n+1) :
    (n < 2*k ↔ 2*r ≤ n+1) ∧ (2*r = n+1 → n < 2*k ∧ ¬ 2*r < n+1) := by
  omega

theorem terminalHull {F : Type} [Field F] [CharP F 2] {n : ℕ} (γ w : Fin n → F) (hn : nodes γ w) :
    hSeq 4 γ w n = 0 := by
  have hb : dual 4 (grs n γ w) = ⊥ := by
    apply bot_unique
    intro x hx
    let y := fun j => x j * γ j ^ 4
    have hy : y = 0 := by
      apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (f := fun j => w j ^ 4)
      · intro i j heq
        apply hn.2
        apply sub_eq_zero.mp
        have hz : (w i - w j) ^ (2^2) = 0 := by
          rw [sub_pow_char_pow]
          exact sub_eq_zero.mpr heq
        exact eq_zero_of_pow_eq_zero hz
      · intro i
        have hm : vand n γ w i ∈ grs n γ w := Submodule.subset_span ⟨i,rfl⟩
        have ht : (∑ j, x j * (vand n γ w i j)^4) = 0 := hx _ hm
        simp only [vand, Matrix.of_apply, mul_pow] at ht
        simpa only [y, mul_assoc, ← pow_mul, Nat.mul_comm 4] using ht
    change x = 0
    funext j
    exact (mul_eq_zero.mp (congrFun hy j)).resolve_right (pow_ne_zero _ (hn.1 j))
  simp [hSeq, hdim, hb]

theorem refute_claim_17 : ¬ claim_17 := by
  intro h
  let F := GaloisField 2 4
  let _ : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = 4^2 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 4 (by decide)
  obtain ⟨γ,w,hn,_,hs⟩ := h 4 3 1 F pow4prime (by decide) ⟨pow16prime,hc⟩
    ⟨by decide,by decide,Or.inl rfl⟩ (by decide)
  obtain ⟨i,ipos,il,iu,_,_,eq⟩ := hs 3 (by decide) le_rfl
  have hi : i = 1 := by omega
  subst i
  have he := eq (by decide) (by decide)
  rw [terminalHull γ w hn] at he
  unfold hSeq at he
  omega

lemma selfDualObstruction : ¬ claim_13 := by
  intro h
  let F := GaloisField 2 4
  let _ : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = 4^2 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 4 (by decide)
  obtain ⟨a,ha,_,hord⟩ := primitiveUnit F 15 hc
  let γ : Fin 2 → F := fun _ => 1
  let w : Fin 2 → F := ![0,1]
  have hn : nodes γ w := by
    refine ⟨fun j => one_ne_zero, ?_⟩
    intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim ((zero_ne_one : (0:F) ≠ 1) he)
    · exact False.elim ((one_ne_zero : (1:F) ≠ 0) he)
    · rfl
  let C := grs 1 γ w
  have hγ : γ ≠ 0 := by
    intro he
    exact one_ne_zero (congrFun he 0)
  have hrow (i : Fin 1) : vand 1 γ w i = γ := by
    funext j
    simp [vand]
  have hs : C = Submodule.span F ({γ} : Set (Fin 2 → F)) := by
    unfold C grs
    simp only [hrow,Set.range_const]
  have hm (v : Fin 2 → F) : v ∈ C ↔ v 0 = v 1 := by
    rw [hs, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨b,rfl⟩
      rfl
    · intro hv
      refine ⟨v 0, ?_⟩
      funext i
      fin_cases i <;> simp [γ,hv]
  have hd : dual 4 C = C := by
    ext v
    rw [hm]
    constructor
    · intro hv
      have e : (∑ j, v j * γ j ^ 4) = 0 := hv γ ((hm γ).mpr rfl)
      simp only [Fin.sum_univ_two, γ, one_pow, mul_one] at e
      exact sub_eq_zero.mp (by rw [CharTwo.sub_eq_add]; exact e)
    · intro hv y hy
      rw [Fin.sum_univ_two,hv,(hm y).mp hy,CharTwo.add_self_eq_zero]
  have hw (v : Fin 2 → F) (hv : v ∈ C) (hv0 : v ≠ 0) : wt v = 2 := by
    have hall (i : Fin 2) : v i ≠ 0 := by
      have eq := (hm v).mp hv
      intro hvi
      apply hv0
      funext j
      fin_cases i <;> fin_cases j <;> simp_all [Fin.isValue]
    simp [wt,hall]
  have hC : linear C 1 2 := by
    refine ⟨⟨by decide, by decide, ?_⟩, by decide, ⟨γ,(hm γ).mpr rfl,hγ,
      hw γ ((hm γ).mpr rfl) hγ⟩, ?_⟩
    · rw [hs,finrank_span_singleton hγ]
    · rintro r ⟨v,hv,hv0,rfl⟩
      exact (hw v hv hv0).ge
  obtain ⟨β,v,_,_,hβ⟩ := h 4 2 1 F pow4prime (by decide) ⟨pow16prime,hc⟩ (by decide)
    (by decide) γ w hn hC hd.le
  let x := fun j => β j * v j ^ (2-1)
  let t := -(∑ j, x j * x j^4)
  have hex : ∃ z : F, z ≠ 0 ∧ z^(4+1) ≠ t := by
    by_cases ht : (1:F) = t
    · refine ⟨a,ha,?_⟩
      rw [← ht]
      exact fun hpow => (show ¬ 15 ∣ 5 by decide) (hord _ hpow)
    · exact ⟨1,one_ne_zero,by simpa using ht⟩
  obtain ⟨z,hz,hnz⟩ := hex
  have hr := hβ z hz hnz
  obtain ⟨_,c,_,hc',_⟩ := hr.2.2.2.1
  omega

open Matrix Module
open scoped Matrix BigOperators Classical

abbrev QSpace (F : Type) (n : ℕ) := Fin n → F
abbrev QCode (F : Type) [Field F] (n : ℕ) := Submodule F (QSpace F n)
abbrev QMat (F : Type) (k n : ℕ) := Matrix (Fin k) (Fin n) F

noncomputable def qWeight {F : Type} [Field F] {n : ℕ} (v : QSpace F n) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => v i ≠ 0).card

def qLinear {F : Type} [Field F] {n : ℕ} (C : QCode F n) (k d : ℕ) : Prop :=
  0 < k ∧ k ≤ n ∧ 0 < d ∧ finrank F C = k ∧
  (∀ v ∈ C, v ≠ 0 → d ≤ qWeight v) ∧ ∃ v ∈ C, v ≠ 0 ∧ qWeight v = d

def qPerp {F : Type} [Field F] {n : ℕ} (s : F →+* F) (C : QCode F n) : QCode F n where
  carrier := {v | ∀ w ∈ C, ∑ i, s (w i) * v i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv w hw
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hu w hw,hv w hw,add_zero]
  smul_mem' := by
    intro a v h w hw
    simpa only [Pi.smul_apply,smul_eq_mul,mul_left_comm a] using
      (show ∑ i, s (w i) * (a * v i) = 0 by
        simp_rw [mul_left_comm (s _) a]
        rw [← Finset.mul_sum,h w hw,mul_zero])

abbrev qEuclid {F : Type} [Field F] {n : ℕ} (C : QCode F n) := qPerp (RingHom.id F) C
noncomputable def qRows {F : Type} [Field F] {n k : ℕ} (A : QMat F k n) : QCode F n :=
  LinearMap.range Aᵀ.mulVecLin

def qCheck {F : Type} [Field F] {n k : ℕ} (C : QCode F n) (H : QMat F k n) : Prop :=
  LinearMap.ker H.mulVecLin = C ∧ qRows H = qEuclid C

noncomputable def qHull {F : Type} [Field F] {n : ℕ} (s : F →+* F) (C : QCode F n) :=
  finrank F ↥(C ⊓ qPerp s C)

def claim_16 : Prop :=
  ∀ (ℓ : ℕ), IsPrimePow ℓ → ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = ℓ →
    ∀ i : ℕ, (∑ a : Fˣ, (a : F)^i) = 0 ↔ ¬ (ℓ-1 ∣ i)

theorem prove_claim_16 : claim_16 := by
  classical
  intro ℓ hp F _ _ hc i
  rw [← hc,FiniteField.sum_pow_units]
  split <;> simp_all only [neg_eq_zero,one_ne_zero,not_true_eq_false,not_false_eq_true]

lemma qRowDim {F : Type} [Field F] {n k : ℕ} (A : QMat F k n) :
    finrank F (qRows A) = A.rank := rank_transpose A

lemma qGramDim {F : Type} [Field F] {n k t : ℕ} (A : QMat F k n) (B : QMat F t n) :
    (A * Bᵀ).rank + finrank F ↥(qRows B ⊓ LinearMap.ker A.mulVecLin) = B.rank := by
  let E := qRows B
  let f := A.mulVecLin.comp E.subtype
  have hy : (LinearMap.ker f).map E.subtype = E ⊓ LinearMap.ker A.mulVecLin := by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w.2,hw⟩
    · intro hv
      exact ⟨⟨v,hv.1⟩,hv.2,rfl⟩
  have he : LinearMap.range f = LinearMap.range (A * Bᵀ).mulVecLin := by
    dsimp only [f]
    rw [mulVecLin_mul, LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype]
    rfl
  have eq := f.finrank_range_add_finrank_ker
  rw [he,← Submodule.finrank_map_subtype_eq E (LinearMap.ker f),hy] at eq
  exact eq.trans (qRowDim B)

lemma qDualRows {F : Type} [Field F] {n k : ℕ} (s : F →+* F) (A : QMat F k n) :
    qPerp s (qRows A) = LinearMap.ker (A.map s).mulVecLin := by
  ext v
  change (∀ w ∈ qRows A, ∑ i, s (w i) * v i = 0) ↔ (A.map s) *ᵥ v = 0
  constructor
  · intro h
    funext j
    have hm : A j ∈ qRows A := by
      rw [qRows,Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨j,rfl⟩
    exact h (A j) hm
  · intro h w hw
    rcases hw with ⟨z,rfl⟩
    simp only [mulVecLin_apply,mulVec,dotProduct,transpose_apply,map_sum,map_mul,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    have hj : ∑ i, s (A j i) * v i = 0 := congrFun h j
    simpa only [mul_left_comm, mul_assoc,Finset.mul_sum, mul_zero] using
      congrArg (fun x => s (z j) * x) hj

lemma qMapVec {F : Type} [Field F] {k n : ℕ} (s : F →+* F)
    (M : QMat F k n) (x : QSpace F n) :
    (M.map s) *ᵥ (s ∘ x) = s ∘ (M *ᵥ x) := by
  funext i
  simp [Matrix.mulVec,dotProduct,map_sum]

lemma qInvVec {F : Type} [Field F] {n : ℕ} {s : F →+* F}
    (hs : Function.Involutive s) (v : QSpace F n) :
    s ∘ (s ∘ v) = v := by funext i; exact hs _

lemma qPerpCheck {F : Type} [Field F] {k n : ℕ} {C : QCode F n} {s : F →+* F}
    (hs : Function.Involutive s) {H : QMat F k n} (hp : qCheck C H) :
    qPerp s C = qRows (H.map s) := by
  ext v
  have iff : v ∈ qPerp s C ↔ s ∘ v ∈ qRows H := by
    rw [hp.2]
    change (∀ w ∈ C, ∑ i, s (w i) * v i = 0) ↔
      (∀ w ∈ C, ∑ i, w i * s (v i) = 0)
    constructor <;> intro h w hw <;>
      simpa only [map_sum,map_mul,hs _,map_zero] using congrArg s (h w hw)
  rw [iff]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨s ∘ y,?_⟩
    change (Hᵀ.map s) *ᵥ (s ∘ y) = v
    rw [qMapVec,show Hᵀ *ᵥ y = s ∘ v from hy,qInvVec hs v]
  · rintro ⟨y,hy⟩
    refine ⟨s ∘ y,?_⟩
    change Hᵀ *ᵥ (s ∘ y) = s ∘ v
    have h := qMapVec s (Hᵀ.map s) y
    have e : (Hᵀ.map s).map s = Hᵀ := by ext; exact hs _
    rw [e,show Hᵀ.map s *ᵥ y = v from hy] at h
    exact h

lemma qFullRows {F : Type} [Field F] {k n : ℕ} {s : F →+* F}
    (hs : Function.Involutive s) (H : QMat F k n) (hr : H.rank = k) :
    (H.map s).rank = k := by
  have h := Hᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [show finrank F (LinearMap.range Hᵀ.mulVecLin) = k from (qRowDim H).trans hr,
      finrank_pi,Fintype.card_fin] at h
  have hb : LinearMap.ker Hᵀ.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  have ht : LinearMap.ker (H.map s)ᵀ.mulVecLin = ⊥ := by
    apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
    intro v hv
    have e : (Hᵀ.map s).map s = Hᵀ := by ext; exact hs _
    have h1 := qMapVec s (Hᵀ.map s) v
    rw [e,show Hᵀ.map s *ᵥ v = 0 from hv] at h1
    have h0 : (s ∘ v) = 0 := Matrix.ker_mulVecLin_eq_bot_iff.mp hb _ (by
      rw [h1];ext; simp)
    rw [← qInvVec hs v, h0];ext; simp
  have ht' := (H.map s)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [ht,finrank_bot,add_zero,finrank_pi,Fintype.card_fin] at ht'
  exact (qRowDim (H.map s)).symm.trans ht'

lemma qCheckDim {F : Type} [Field F] {n k : ℕ} {C : QCode F n}
    {H : QMat F k n} (hp : qCheck C H) : H.rank + finrank F C = n := by
  have h := H.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin,hp.1] at h
  exact h

lemma qDoubleDual {F : Type} [Field F] {n k : ℕ} {C : QCode F n} {s : F →+* F}
    (hs : Function.Involutive s) {H : QMat F k n} (hp : qCheck C H) :
    qPerp s (qPerp s C) = C := by
  have e : (H.map s).map s = H := by ext; exact hs _
  rw [qPerpCheck hs hp,qDualRows,e,hp.1]

def qRanks {F : Type} [Field F] {n : ℕ} (s : F →+* F) (C : QCode F n) (k : ℕ) : Prop :=
  ∀ (H : QMat F (n-k) n), qCheck C H → ∀ (G : QMat F k n), qRows G = C →
    let h := qHull s C
    let h' := qHull s (qPerp s C)
    (H * (H.map s)ᵀ).rank + h = n-k ∧ (H * (H.map s)ᵀ).rank + h' = n-k ∧
    (G * (G.map s)ᵀ).rank + h = k ∧ (G * (G.map s)ᵀ).rank + h' = k

lemma qRankProof {F : Type} [Field F] {n k : ℕ} {C : QCode F n} {s : F →+* F}
    (hs : Function.Involutive s) (hc : finrank F C = k) : qRanks s C k := by
  intro H hp G hg
  have hh : qHull s (qPerp s C) = qHull s C := by
    unfold qHull
    rw [qDoubleDual hs hp,inf_comm]
  have hH : H.rank = n-k := by
    have aux := qCheckDim hp
    omega
  have h1 := qGramDim H (H.map s)
  rw [qFullRows hs H hH, ← qPerpCheck hs hp, hp.1,inf_comm] at h1
  have h2 := qGramDim (G.map s) G
  have hG := qRowDim G
  rw [hg,hc] at hG
  rw [← qDualRows,hg,← hG,← rank_transpose ((G.map s) * Gᵀ),transpose_mul,transpose_transpose] at h2
  dsimp only
  rw [hh]
  exact ⟨h1,h1,h2,h2⟩

def claim_4 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k d : ℕ) (C : QCode F n),
    qLinear C k d → qRanks (RingHom.id F) C k

theorem prove_claim_4 : claim_4 := by
  intro F _ _ n k d C hc
  exact qRankProof (fun _ => rfl) hc.2.2.2.1

def claim_6 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime], 0 < m → ∀ (F : Type) [Field F] [Fintype F] [CharP F p],
    Fintype.card F = (p^m)^2 → ∀ (n k d : ℕ) (C : QCode F n),
      qLinear C k d → qRanks (iterateFrobenius F p m) C k

theorem prove_claim_6 : claim_6 := by
  intro p m _ hm F _ _ _ hF n k d C hc
  apply qRankProof _ hc.2.2.2.1
  intro z
  change (z ^ (p^m)) ^ (p^m) = z
  rw [← pow_mul,← sq,← hF,FiniteField.pow_card]

def claim_21 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k : ℕ), 0 < k → k ≤ n →
  ∀ (C : QCode F n), finrank F C = k → ∀ (H : QMat F (n-k) n),
    qCheck C H → (C ⊓ qEuclid C = ⊥ ↔ (H * Hᵀ).det ≠ 0)

theorem prove_claim_21 : claim_21 := by
  intro F _ _ n k hk hkn C hc H hp
  have h := qGramDim H H
  have hr := qCheckDim hp
  rw [hp.2,hp.1,inf_comm] at h
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_surjective_iff_isUnit,
    Matrix.mulVec_surjective_iff_rank_eq_card,Fintype.card_fin,← Submodule.finrank_eq_zero]
  omega

-- The tensor basis for q-ary blocks, including a separate copy of the c paired particles.
abbrev QKet (q n : ℕ) := Fin n → Fin q
abbrev QEncoder (q n k c : ℕ) := QKet q k → QKet q c → QKet q n → ℂ

def qIso {q n k c : ℕ} (U : QEncoder q n k c) : Prop :=
  ∀ i a j b, (∑ x, star (U i a x) * U j b x) = if i = j ∧ a = b then 1 else 0

-- Matrix units on S tensored with identity off S. The same Bob index is contracted
-- on both sides. A common factor q^(-c) is absorbed in the scalar.
noncomputable def qCompressed {q n k c : ℕ} (U : QEncoder q n k c)
    (S : Finset (Fin n)) (a b : QKet q n) (i j : QKet q k) : ℂ :=
  ∑ z, ∑ x, ∑ y,
    if (∀ r ∈ S, x r = a r ∧ y r = b r) ∧ (∀ r ∉ S, x r = y r)
    then star (U i z x) * U j z y else 0

def qDetect {q n k c : ℕ} (U : QEncoder q n k c) (S : Finset (Fin n)) : Prop :=
  ∀ a b, ∃ t : ℂ, (∀ i j, qCompressed U S a b i j = if i = j then t else 0) ∧
    (k = 0 → t * (q:ℂ)^S.card = if ∀ r ∈ S, a r = b r then (q:ℂ)^c else 0)

def qCan (q n k d c : ℕ) : Prop :=
  0 < d ∧ ∃ U : QEncoder q n k c, qIso U ∧
    ∀ S : Finset (Fin n), S.card < d → qDetect U S

def qEA (q n : ℕ) (k d c : ℤ) : Prop :=
  0 ≤ k ∧ 0 < d ∧ 0 ≤ c ∧ qCan q n k.toNat d.toNat c.toNat

def qMDS (q n : ℕ) (k d c : ℤ) : Prop :=
  qEA q n k d c ∧ (n:ℤ) + c - k = 2 * (d-1)

def qHerm {F : Type} [Field F] (q : ℕ) {n : ℕ} (C : QCode F n) : QCode F n where
  carrier := {x | ∀ w ∈ C, ∑ i, (w i)^q * x i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy w hw
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hx w hw,hy w hw,add_zero]
  smul_mem' := by
    intro a v h w hw
    simp only [Pi.smul_apply,smul_eq_mul]
    simp_rw [mul_left_comm (_^q) a]
    rw [← Finset.mul_sum,h w hw,mul_zero]

noncomputable def qHD {F : Type} [Field F] (q : ℕ) {n : ℕ} (C : QCode F n) :=
  finrank F ↥(C ⊓ qHerm q C)

def qLens (q n : ℕ) : Prop :=
  ∃ r : ℕ, 1 ≤ r ∧ r ≤ q+1 ∧ (n=(q-1)*r ∨ n=(q-1)*r+1) ∧ Nat.gcd n q = 1

def qCor (q n k a : ℕ) : Prop :=
  (∃ (F : Type) (_inst : Field F) (_ft : Fintype F), Fintype.card F = q^2 ∧
    ∃ C : QCode F n, qLinear C k (n-k+1) ∧ qLinear (qHerm q C) (n-k) (k+1) ∧
      (qHD q C : ℤ) = (k:ℤ) - a) ∧
  qMDS q n a ((n:ℤ) - k + 1) ((n:ℤ) - 2*k + a) ∧
  qMDS q n ((n:ℤ) - 2*k + a) ((k:ℤ) + 1) a

lemma hullLeDual {F : Type} [Field F] (q : ℕ) {n k d : ℕ} (C : QCode F n)
    (hd : qLinear (qHerm q C) k d) : qHD q C ≤ k := by
  exact (Submodule.finrank_mono (show C ⊓ qHerm q C ≤ qHerm q C from inf_le_right)).trans
    hd.2.2.2.1.le

lemma hullLeCode {F : Type} [Field F] (q : ℕ) {n k d : ℕ} (C : QCode F n)
    (hd : qLinear C k d) : qHD q C ≤ k := by
  exact (Submodule.finrank_mono (show C ⊓ qHerm q C ≤ C from inf_le_left)).trans
    hd.2.2.2.1.le

def claim_18 : Prop :=
  ∀ q : ℕ, 2 < q → IsPrimePow q → ∀ n : ℕ, (∃ r : ℕ, 1 ≤ r ∧ r ≤ q+1 ∧
      (n = (q-1)*r ∨ n = (q-1)*r+1) ∧ Nat.gcd n q = 1) →
    ∀ k : ℕ, 1 ≤ k → k < q-1 →
      ∃ m d : ℕ, (m:ℤ)=(n:ℤ)-k ∧ (d:ℤ)=(n:ℤ)-k+1 ∧
      (∃ (F : Type) (_inst : Field F) (_ft : Fintype F), Fintype.card F = q^2 ∧
        ∃ C : QCode F n, qLinear C k d ∧ qLinear (qHerm q C) m (k+1) ∧
          (qHD q C : ℤ) = (k:ℤ) - 1) ∧
      mdsea q n 1 d ((n:ℤ) - 2*k + 1) ∧
      mdsea q n ((n:ℤ) - 2*k + 1) (k+1) 1

def claim_19 : Prop :=
  ∀ q : ℕ, 2 < q → IsPrimePow q → ∀ n : ℕ, (∃ r : ℕ, 1 ≤ r ∧ r ≤ q+1 ∧
      (n = (q-1)*r ∨ n = (q-1)*r+1) ∧ Nat.gcd n q = 1) →
    ∀ k : ℕ, q-1 ≤ k → k < 2*(q-1) →
      ∃ m d : ℕ, (m:ℤ)=(n:ℤ)-k ∧ (d:ℤ)=(n:ℤ)-k+1 ∧
      (∃ (F : Type) (_inst : Field F) (_ft : Fintype F), Fintype.card F = q^2 ∧
        ∃ C : QCode F n, qLinear C k d ∧ qLinear (qHerm q C) m (k+1) ∧
          (qHD q C : ℤ) = (k:ℤ) - 2) ∧
      mdsea q n 2 d ((n:ℤ) - 2*k + 2) ∧
      mdsea q n ((n:ℤ) - 2*k + 2) (k+1) 2

-- The strict inequality after q on p.14 is missing its RHS. This test ranges over
-- every proposed constant bound at once, independently of the eventual reading.
def qCor13Above (cut : ℕ) : Prop :=
  ∀ q : ℕ, cut < q → IsPrimePow q → ∀ n : ℕ, qLens q n → qCor q n (2*(q-1)) 3

theorem refute_claim_18 : ¬ claim_18 := by
  intro h
  obtain ⟨m,d,hm,he,⟨F,_,_,_,C,_,hd,dim⟩,_⟩ := (h 5 (by decide) ((by decide : Nat.Prime 5).isPrimePow) 4
    ⟨1,by decide,by decide,Or.inl rfl,by decide⟩ 3 (by decide) (by decide))
  have upper := hullLeDual 5 C hd
  omega

theorem refute_claim_19 : ¬ claim_19 := by
  intro h
  obtain ⟨m,d,hm,he,⟨F,_,_,_,C,_,hd,dim⟩,_⟩ := (h 5 (by decide) ((by decide : Nat.Prime 5).isPrimePow) 8
    ⟨2,by decide,by decide,Or.inl rfl,by decide⟩ 6 (by decide) (by decide))
  have upper := hullLeDual 5 C hd
  omega

theorem qCor13Bad (cut : ℕ) : ¬ qCor13Above cut := by
  intro h
  obtain ⟨q,hq,pr⟩ := Nat.exists_infinite_primes (cut+5)
  have cp : Nat.Coprime ((q-1)*2+1) q := by
    have h0 : Nat.Coprime q ((q-1)*2+1) := by
      apply pr.coprime_iff_not_dvd.mpr
      intro hd
      have h1 := Nat.dvd_sub (dvd_refl q |>.mul_right 2) hd
      rw [show q*2-((q-1)*2+1) = 1 by omega] at h1
      exact pr.not_dvd_one h1
    exact h0.symm
  have bad := (h q (by omega) pr.isPrimePow ((q-1)*2+1)
    ⟨2,by omega,by omega,Or.inr rfl,cp⟩).2.1.1.2.2.1
  omega

noncomputable def qVand {F : Type} [Field F] {n : ℕ}
    (k : ℕ) (γ w : QSpace F n) : QMat F k n :=
  Matrix.of fun i j => γ j * (w j)^(i.val)

def qData {F : Type} [Field F] {n : ℕ} (γ w : QSpace F n) : Prop :=
  (∀ i, γ i ≠ 0) ∧ Function.Injective w

def qFits {F : Type} [Field F] {n : ℕ} (C : QCode F n) (k : ℕ) : Prop :=
  ∃ γ w : QSpace F n, qData γ w ∧ qRows (qVand k γ w) = C

def qpRowTwoOpen (q n k m r : ℕ) : Prop :=
  1 ≤ m ∧ m ≤ q ∧ m*q-q+1 ≤ n ∧ n ≤ m*q ∧
  (n:ℚ) - ((q:ℚ)-1-(⌊(r:ℚ)/m⌋:ℤ))/2 ≤ (k:ℚ) ∧ k+2 ≤ n

def qTab134 (q n k : ℕ) : Prop :=
  (∃ m r : ℕ, 0 < m ∧ m ∣ q^2-1 ∧ r*m ≤ q^2-1 ∧ r*m ≤ n ∧ n ≤ r*m+1 ∧
    1 ≤ k ∧ k*(q+1) ≤ m-1) ∨
  (∃ a m : ℕ, 0 < a ∧ 0 < m ∧ q = 2*a*m+1 ∧ n*a = q^2-1 ∧
    n ≤ k+(a+1)*m ∧ k+1 ≤ n) ∨
  (∃ a m : ℕ, 0 < a ∧ 0 < m ∧ q+1 = 2*a*m ∧ (n+q-1)*(2*a) = q^2-1 ∧
    n+3 ≤ k+(a+1)*m ∧ k+1 ≤ n)

def tableOneConclusion (q n k : ℕ) : Prop :=
    (∃ (F : Type) (_inst : Field F) (_ft : Fintype F), Fintype.card F = q^2 ∧
      ∃ (C : QCode F n) (D : QCode F (n+1)), qFits C k ∧
        qLinear C k (n-k+1) ∧ qHerm q C ≤ C ∧ qLinear D k (n-k+2) ∧ qHD q D = n-k) ∧
    mdsea q (n+1) (2*(k:ℤ)-n) (n-k+2) 1 ∧
    mdsea q (n+1) 1 (k+1) (2*(k:ℤ)-n-1)

def tableOneRowTwoAt (r : ℕ) : Prop :=
  ∀ q n k m : ℕ, IsPrimePow q → 1 ≤ n → n ≤ q^2 → 1 ≤ k → k ≤ n →
    qpRowTwoOpen q n k m r → tableOneConclusion q n k

lemma tableOneMembershipDependsOnR :
    qpRowTwoOpen 5 5 3 1 0 ∧ ¬qpRowTwoOpen 5 5 3 1 1 := by
  norm_num [qpRowTwoOpen]

def claim_29 : Prop :=
  ∀ q : ℕ, IsPrimePow q → ∀ n k : ℕ, 1 ≤ n → n ≤ q^2 → 1 ≤ k → k ≤ n →
    qTab134 q n k → tableOneConclusion q n k

theorem refute_claim_29 : ¬ claim_29 := by
  intro h
  have hi : qTab134 5 12 1 := Or.inl
    ⟨12,1,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  obtain ⟨F,_,_,_,C,D,_,_,_,hD,dim⟩ := (h 5 (by decide : Nat.Prime 5).isPrimePow 12 1
    (by decide) (by decide) (by decide) (by decide) hi).1
  have upper := hullLeCode 5 D hD
  omega

-- Only a statement about possible completions of the free symbol.
lemma tableOneFailureIndependentOfRowTwo (r : ℕ) :
    ¬ (claim_29 ∧ tableOneRowTwoAt r) := fun h => refute_claim_29 h.1

lemma qRowsBasis {F : Type} [Field F] {n : ℕ} (C : QCode F n) :
    ∃ A : QMat F (finrank F C) n, qRows A = C := by
  let b := Module.finBasis F C
  let A : QMat F (finrank F C) n := Matrix.of fun i => (b i).val
  refine ⟨A,?_⟩
  have h := congrArg (Submodule.map C.subtype) b.span_eq
  rw [Submodule.map_span,← Set.range_comp,Submodule.map_top,Submodule.range_subtype] at h
  rw [qRows,Matrix.range_mulVecLin]
  exact h

lemma qEuclidDim {F : Type} [Field F] {n : ℕ} (C : QCode F n) :
    finrank F C + finrank F (qEuclid C) = n := by
  obtain ⟨A,h⟩ := qRowsBasis C
  have hh : qEuclid C = LinearMap.ker A.mulVecLin := by
    calc
      qEuclid C = qEuclid (qRows A) := congrArg qEuclid h.symm
      _ = LinearMap.ker A.mulVecLin := qDualRows (RingHom.id F) A
  have hr := A.mulVecLin.finrank_range_add_finrank_ker
  have e := qRowDim A
  rw [h] at e
  rw [hh]
  rw [finrank_pi,Fintype.card_fin] at hr
  exact (congrArg (fun t => t + finrank F (LinearMap.ker A.mulVecLin)) e).trans hr

lemma qDoubleEuclid {F : Type} [Field F] {n : ℕ} (C : QCode F n) :
    qEuclid (qEuclid C) = C := by
  have hn := qEuclidDim C
  have hm := qEuclidDim (qEuclid C)
  symm
  apply Submodule.eq_of_le_of_finrank_eq _ (by omega)
  intro v hv w hw
  simpa only [RingHom.id_apply,mul_comm] using hw v hv

lemma qMinWeight {F : Type} [Field F] {n k : ℕ} (C : QCode F n)
    (hc : finrank F C = k) (hk : k ≠ 0) : ∃ d, qLinear C k d := by
  have ht : C ≠ ⊥ := by intro e; apply hk; rw [← hc,e,finrank_bot]
  obtain ⟨v,hv,hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht
  let p (d : ℕ) := ∃ w ∈ C, w ≠ 0 ∧ qWeight w = d
  have h : ∃ d, p d := ⟨_,v,hv,hz,rfl⟩
  refine ⟨Nat.find h,Nat.pos_of_ne_zero hk,?_,?_,hc,?_,Nat.find_spec h⟩
  · have := qEuclidDim C
    omega
  · obtain ⟨w,hw,hw',hwe⟩ := Nat.find_spec h
    rw [← hwe]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hw'
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  · intro w hw hw'
    exact Nat.find_min' h ⟨w,hw,hw',rfl⟩

lemma qLCDProper {F : Type} [Field F] {n k d : ℕ} {C : QCode F n}
    (hc : qLinear C k d) (hlt : k < n) (hl : C ⊓ qEuclid C = ⊥) :
    (∃ e, qLinear (qEuclid C) (n-k) e) ∧ qEuclid C ⊓ qEuclid (qEuclid C) = ⊥ := by
  have hd := hc.2.2.2.1
  have hh := qEuclidDim C
  exact ⟨qMinWeight _ (by omega) (by omega),by rw [qDoubleEuclid,inf_comm,hl]⟩

def claim_37 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k d : ℕ) (C : QCode F n),
    qLinear C k d → ∀ H : QMat F (n-k) n, qCheck C H →
      (H * Hᵀ).rank ≤ n-k ∧ ((H * Hᵀ).rank = n-k ↔ C ⊓ qEuclid C = ⊥)

theorem prove_claim_37 : claim_37 := by
  intro F _ _ n k d C hc H hp
  have h := qGramDim H H
  have hr := qCheckDim hp
  have hk := hc.2.2.2.1
  rw [hp.2,hp.1,inf_comm] at h
  rw [← Submodule.finrank_eq_zero]
  omega

noncomputable def qUnpack {F K : Type} [Field F] [Field K] [Algebra F K]
    {n m : ℕ} (b : Basis (Fin m) F K) : QSpace K n →ₗ[F] ((Fin n × Fin m) → F) where
  toFun v ij := b.equivFun (v ij.1) ij.2
  map_add' v w := by funext ij; simp
  map_smul' a v := by funext ij; simp

lemma qUnpackInj {F K : Type} [Field F] [Field K] [Algebra F K]
    {n m : ℕ} (b : Basis (Fin m) F K) : Function.Injective (qUnpack (n:=n) b) := by
  intro x y h
  funext i
  apply b.equivFun.injective
  funext j
  exact congrFun h (i,j)

noncomputable def qFlat {F K : Type} [Field F] [Field K] [Algebra F K]
    {n m : ℕ} (b : Basis (Fin m) F K) : QSpace K n →ₗ[F] QSpace F (n*m) where
  toFun v k := qUnpack b v (finProdFinEquiv.symm k)
  map_add' v w := by ext i; simp
  map_smul' a v := by ext i; simp

lemma qFlatInj {F K : Type} [Field F] [Field K] [Algebra F K]
    {n m : ℕ} (b : Basis (Fin m) F K) : Function.Injective (qFlat (n:=n) b) := by
  intro x y h
  apply (qUnpackInj b)
  funext ij
  have e := congrFun h (finProdFinEquiv ij)
  simpa only [qFlat,LinearMap.coe_mk,AddHom.coe_mk,Equiv.symm_apply_apply] using e

lemma qFlatWeight {F K : Type} [Field F] [Field K] [Algebra F K]
    {n m : ℕ} (b : Basis (Fin m) F K) (v : QSpace K n) :
    qWeight v ≤ qWeight (qFlat b v) := by
  let S := Finset.univ.filter (fun i => v i ≠ 0)
  let T := Finset.univ.filter (fun k => qFlat b v k ≠ 0)
  let ix : Fin (n*m) → Fin n := fun k => (finProdFinEquiv.symm k).1
  suffices S ⊆ T.image ix from (Finset.card_le_card this).trans Finset.card_image_le
  intro i hi
  have hn : v i ≠ 0 := (Finset.mem_filter.mp hi).2
  have hb : b.equivFun (v i) ≠ 0 := by simpa using hn
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hb
  refine Finset.mem_image.mpr ⟨finProdFinEquiv (i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
  · change qUnpack b v (finProdFinEquiv.symm (finProdFinEquiv (i,j))) ≠ 0
    rw [Equiv.symm_apply_apply]
    exact hj
  · simp only [ix,Equiv.symm_apply_apply]

def claim_38 : Prop :=
  ∀ (q n k m d : ℕ), IsPrimePow q → 0 < m →
    ∀ (F K : Type) [Field F] [Field K] [Fintype F] [Fintype K] [Algebra F K],
      Fintype.card F = q → Fintype.card K = q^m →
      ∀ (C : QCode K n), qLinear C k d → ∀ b : Basis (Fin m) F K,
        ∃ d₂ : ℕ, d ≤ d₂ ∧ qLinear ((C.restrictScalars F).map (qFlat b)) (m*k) d₂

theorem prove_claim_38 : claim_38 := by
  intro q n k m d hp hm F K _ _ _ _ _ hf hg C hc b
  let _ : Module.Finite F K := .of_basis b
  have hdim : finrank F ((C.restrictScalars F).map (qFlat b)) = m*k := by
    have he := LinearEquiv.finrank_eq
      (LinearEquiv.ofInjective (qFlat b |>.comp (C.restrictScalars F).subtype)
       ((qFlatInj b).comp (C.restrictScalars F).subtype_injective))
    rw [LinearMap.range_comp,Submodule.range_subtype] at he
    rw [← he]
    change finrank F C = m*k
    rw [← Module.finrank_mul_finrank F K C,Module.finrank_eq_card_basis b,Fintype.card_fin,hc.2.2.2.1]
  obtain ⟨e,he⟩ := qMinWeight _ hdim (Nat.mul_pos hm hc.1).ne'
  refine ⟨e,?_,he⟩
  obtain ⟨z,⟨v,hv,rfl⟩,hz,hw⟩ := he.2.2.2.2.2
  have hne : v ≠ 0 := by rintro rfl; simp at hz
  rw [← hw]
  exact (hc.2.2.2.2.1 v hv hne).trans (qFlatWeight b v)

open Polynomial

def qZeroSet {F K : Type} [Field F] [Field K] [Algebra F K]
    (g : F[X]) (α : K) (n : ℕ) : Set ℕ :=
  {i | i < n ∧ aeval (α ^ i) g = 0}

def qOrbit (q m n a : ℕ) : Set ℕ := {i | ∃ j : ℕ, j < m ∧ i = a * q^j % n}

def qCoset (q n a : ℕ) : Set ℕ :=
  {i | ∃ m : ℕ, IsLeast {u : ℕ | 0 < u ∧ a * q^u % n = a} m ∧ i ∈ qOrbit q m n a}

def claim_31 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n : ℕ), 0 < n →
    ∀ (g : F[X]), g.Monic → g ∣ X^n - 1 →
      ∀ (K : Type) [Field K] [Algebra F K] (α : K), orderOf α = n →
      qZeroSet g α n = ⋃ a ∈ qZeroSet g α n, qCoset (Fintype.card F) n a

theorem prove_claim_31 : claim_31 := by
  intro F _ _ n hn g hg hd K _ _ α hα
  have hcop : Nat.Coprime (Fintype.card F) n := by
    let φ := FiniteField.frobeniusAlgHom F K
    have heq : orderOf (α ^ Fintype.card F) = orderOf α :=
      orderOf_injective φ.toMonoidHom φ.injective α
    rw [orderOf_pow' α (Fintype.card_pos (α:=F)).ne', hα] at heq
    apply Nat.Coprime.symm
    apply Nat.coprime_iff_gcd_eq_one.mpr
    have hpos := Nat.gcd_pos_of_pos_left (Fintype.card F) hn
    by_contra h
    have hlt := Nat.div_lt_self hn (show 1 < n.gcd (Fintype.card F) by omega)
    omega
  ext i
  constructor
  · intro hi
    have hex : ∃ u : ℕ, 0 < u ∧ i * Fintype.card F ^ u % n = i := by
      refine ⟨n.totient, Nat.totient_pos.mpr hn, ?_⟩
      have h := (Nat.ModEq.pow_totient hcop).mul_left i
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hi.1] using h
    exact Set.mem_iUnion₂.mpr ⟨i,hi,Nat.find hex,
      ⟨Nat.find_spec hex,fun _ hx => Nat.find_min' hex hx⟩,
      0,(Nat.find_spec hex).1,by simp [Nat.mod_eq_of_lt hi.1]⟩
  · intro h
    obtain ⟨a,ha,m,hm,j,hj,rfl⟩ := Set.mem_iUnion₂.mp h
    refine ⟨Nat.mod_lt _ hn,?_⟩
    rw [← hα,pow_mod_orderOf]
    clear h hj
    induction j with
    | zero => simpa using ha.2
    | succ j ih =>
      have he := aeval_algHom_apply (FiniteField.frobeniusAlgHom F K)
        (α ^ (a * Fintype.card F ^ j)) g
      rw [pow_succ,← mul_assoc,pow_mul]
      exact he.trans (by rw [ih,map_zero])

-- Matrix-unit compression expresses detection below the designed distance.
-- Input (k+c) qudits, output n, Bob retains half of each of c shared pairs.
def EAQECC (q n : ℕ) (k d c : ℤ) : Prop :=
  IsPrimePow q ∧ 0 < n ∧ k+c ≤ n ∧ d ≤ n+1 ∧ qEA q n k d c
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k₁ k₂ d₁ d₂ : ℕ) (C D : QCode F n),
    qLinear C k₁ d₁ → qLinear D k₂ d₂ →
    ∀ (H₁ : QMat F (n-k₁) n) (H₂ : QMat F (n-k₂) n), qCheck C H₁ → qCheck D H₂ →
      let c := (H₁ * H₂ᵀ).rank
      EAQECC (Fintype.card F) n ((k₁:ℤ)+k₂-n+c) (min d₁ d₂) c

def claim_2 : Prop :=
  ∀ (q : ℕ), IsPrimePow q → ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = q^2 →
  ∀ (n k d : ℕ) (C : QCode F n), qLinear C k d →
  ∀ (H : QMat F (n-k) n), qCheck C H →
    let c := (H * (H.map (fun z => z^q))ᵀ).rank
    EAQECC q n (2*(k:ℤ)-n+c) d c

def claim_3 : Prop :=
  ∀ (q n k d c : ℕ), IsPrimePow q → 0 < n → 0 ≤ c → c ≤ n-1 →
    EAQECC q n k d c → (n:ℤ) + c - k ≥ 2*((d:ℤ)-1)

def claim_5 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k d e : ℕ) (C : QCode F n),
    qLinear C k d → qLinear (qEuclid C) (n-k) e →
    let q := Fintype.card F
    let h : ℤ := qHull (RingHom.id F) C
    qEA q n (k-h) d ((n:ℤ)-k-h) ∧ qEA q n ((n:ℤ)-k-h) e (k-h) ∧
    (d = n-k+1 → qMDS q n (k-h) d ((n:ℤ)-k-h) ∧ qMDS q n ((n:ℤ)-k-h) e (k-h))

def qAugment (q n k d ℓ : ℕ) : Prop :=
  ∀ c : ℕ, c ≤ ℓ → ∃ d' : ℕ, d ≤ d' ∧ d' ≤ d+c ∧
    qEA q (n+c) (2*(k:ℤ)-n) d' c

def qOne (q n k d c : ℕ) : Prop :=
  ∃ d' : ℕ, (d'=d ∨ d'=d+1) ∧ qEA q (n+1) (2*(k:ℤ)-n-1+c) d' c

def claim_8 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], 3 < Fintype.card F →
    ∀ (n k d ℓ : ℕ) (C : QCode F n), qLinear C k d → qEuclid C ≤ C →
    finrank F C = finrank F (qEuclid C) + ℓ → qAugment (Fintype.card F) n k d ℓ

def claim_10 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k d c : ℕ) (C : QCode F n),
    qLinear C k d → qEuclid C ≤ C → 0 < c → c ≤ n-k+1 →
    let q := Fintype.card F
    ((q=2 ∧ Odd c) ∨ (q=3 ∧ ¬3 ∣ c) ∨ 4 ≤ q) → qOne q n k d c

def claim_12 : Prop :=
  ∀ (q : ℕ), 2 < q → IsPrimePow q → ∀ (F : Type) [Field F] [Fintype F],
    Fintype.card F = q^2 → ∀ (n k d ℓ : ℕ) (C : QCode F n),
    qLinear C k d → qHerm q C ≤ C →
    finrank F C = finrank F (qHerm q C) + ℓ → qAugment q n k d ℓ

def claim_14 : Prop :=
  ∀ (q : ℕ), 2 < q → IsPrimePow q → ∀ (F : Type) [Field F] [Fintype F],
    Fintype.card F = q^2 → ∀ (n k d c : ℕ) (C : QCode F n),
    qLinear C k d → qHerm q C ≤ C → 0 < c → c ≤ n-k+1 → qOne q n k d c

open Filter Topology

def claim_36 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k d : ℕ) (C : QCode F n),
    qLinear C k d → C ⊓ qEuclid C = ⊥ →
      finrank F (qEuclid C) = n-k ∧ qEuclid C ⊓ qEuclid (qEuclid C) = ⊥ ∧
      (k < n → ∃ e, qLinear (qEuclid C) (n-k) e)

theorem prove_claim_36 : claim_36 := by
  intro F _ _ n k d C hc hl
  have h := qEuclidDim C
  rw [hc.2.2.2.1] at h
  exact ⟨by omega,by rw [qDoubleEuclid,inf_comm,hl],fun hk => (qLCDProper hc hk hl).1⟩

def claim_22 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k d : ℕ) (C : QCode F n),
    qLinear C k d → C ⊓ qEuclid C = ⊥ →
    qCan (Fintype.card F) n k d (n-k) ∧
    (k < n → ∃ e, qLinear (qEuclid C) (n-k) e ∧ qCan (Fintype.card F) n (n-k) e k) ∧
    (∀ e, qLinear (qEuclid C) (n-k) e → qCan (Fintype.card F) n (n-k) e k)

def claim_24 : Prop :=
  ∀ q : ℕ, IsPrimePow q → ∀ k : ℕ, 1 ≤ k → k ≤ q+1 →
    (Even q ∨ (Odd q ∧ Odd k)) → qMDS q (q+1) k ((q:ℤ)-k+2) ((q:ℤ)+1-k)

def qCases (q s : ℕ) : Prop :=
  (Even q ∧ s=2) ∨ (q%4=1 ∧ s=3) ∨ (q%4=3 ∧ s=4) ∨ s=5

def claim_25 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k d : ℕ) (C : QCode F n),
    qLinear C k d → ∀ s, qCases (Fintype.card F) s →
    ∃ e : ℕ, d ≤ e ∧ e ≤ s*d-1 ∧ qCan (Fintype.card F) (s*n-(s-1)*k) k e (s*n-s*k)

def qAuto {F : Type} [Field F] {n : ℕ} (C : QCode F n) : Prop :=
  ∀ i j : Fin n, ∃ σ : Equiv.Perm (Fin n), σ i = j ∧ ∀ v ∈ C, (fun r => v (σ r)) ∈ C

def qClassSeq (q : ℕ) (R δ : ℝ) : Prop :=
  ∃ (F : Type) (_i : Field F) (_t : Fintype F), Fintype.card F = q ∧
  ∃ (n k d : ℕ → ℕ) (C : ∀ j, QCode F (n j)),
    (∀ j, qLinear (C j) (k j) (d j) ∧ qAuto (C j)) ∧
    Tendsto n atTop atTop ∧
    (∃ r : ℝ, R ≤ r ∧ Tendsto (fun j => (k j : ℝ) / n j) atTop (𝓝 r)) ∧
    (∃ t : ℝ, δ ≤ t ∧ Tendsto (fun j => (d j : ℝ) / n j) atTop (𝓝 t))

def claim_27 : Prop :=
  ∀ ℓ : ℕ, IsPrimePow (ℓ^2) → ∀ R δ : ℝ, 0 < R → 0 < δ → R = 1-δ-1/((ℓ:ℝ)-1) →
    qClassSeq (ℓ^2) R δ

def claim_28 : Prop :=
  ∀ ℓ m : ℕ, ℓ.Prime → Odd ℓ → 0 < m →
    ∃ n k d c : ℕ → ℕ, (∀ j, 0 < n j ∧ qCan (ℓ^(2*m)) (n j) (k j) (d j) (c j)) ∧
    (∃ r : ℝ, 0 < r ∧ Tendsto (fun j => (k j : ℝ)/n j) atTop (𝓝 r)) ∧
    (∃ t : ℝ, 0 < t ∧ Tendsto (fun j => (d j : ℝ)/n j) atTop (𝓝 t))

def qRemark (q n k d : ℕ) : Prop :=
  (∀ c : ℕ, c ≤ n-k → ∃ e : ℕ, d ≤ e ∧ qEA q (n+c) (2*(k:ℤ)-n) e c) ∧
  (∀ c : ℕ, 1 ≤ c → c ≤ n-k+1 → ∃ e : ℕ, d ≤ e ∧ qEA q (n+1) (2*(k:ℤ)-n-1+c) e c)

def qpHermitian (F : Type) [Field F] [Fintype F] (q n : ℕ) (K : ℤ) (d : ℕ) : Prop :=
  ∃ m : ℕ, ∃ C : QCode F n, ∃ H : QMat F (n-m) n,
    qLinear C m d ∧ qRows H = qHerm q C ∧ H.rank = n-m ∧ qRows H ≤ C ∧
    K = 2*(m:ℤ)-n ∧ EA q n K d 0

def claim_15 : Prop :=
  ∀ (q : ℕ), IsPrimePow q → ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = q^2 →
    (∀ n k_classical d : ℕ, 0 < k_classical → k_classical ≤ n → 0 < d →
      (qpHermitian F q n (2*(k_classical:ℤ)-n) d ↔
        ∃ C : QCode F n, qLinear C k_classical d ∧ qHerm q C ≤ C)) ∧
    (∀ n k_css d : ℕ, 0 < n → k_css ≤ n → 0 < d →
      qpHermitian F q n k_css d →
      (∀ c : ℕ, c ≤ n-k_css → ∃ d' : ℕ, d ≤ d' ∧
        EA q (n+c) (2*(k_css:ℤ)-n) d' c) ∧
      (∀ c : ℕ, 1 ≤ c → c ≤ n-k_css+1 → ∃ d' : ℕ, d ≤ d' ∧
        EA q (n+1) (2*(k_css:ℤ)-n-1+c) d' c))

lemma qSmallCode (F : Type) [Field F] [CharP F 2] :
    ∃ C : QCode F 3, qLinear C 2 1 ∧ qHerm 4 C ≤ C := by
  let f : QSpace F 3 →ₗ[F] F := {
    toFun := fun v => v 0 - v 1
    map_add' := by intro v w; simp; ring
    map_smul' := by intro a v; simp [mul_sub] }
  let C : QCode F 3 := LinearMap.ker f
  have mem : ∀ v, v ∈ C ↔ v 0 = v 1 := by
    intro v
    change v 0 - v 1 = 0 ↔ _
    exact sub_eq_zero
  have sur : Function.Surjective f := by
    intro y
    refine ⟨fun i => if i = 0 then y else 0,?_⟩
    simp [f]
  have hdim : finrank F C = 2 := by
    have aux := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_self,finrank_pi,Fintype.card_fin] at aux
    change finrank F (LinearMap.ker f) = 2
    omega
  refine ⟨C,⟨by decide,by decide,by decide,hdim,?_,?_⟩,?_⟩
  · intro v _ hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  · let z : QSpace F 3 := fun i => if i = 2 then 1 else 0
    refine ⟨z,(mem z).mpr (by simp [z]),fun he => ?_,?_⟩
    · have := congrFun he 2
      simp [z] at this
    · have hs : Finset.univ.filter (fun i => z i ≠ 0) = {2} := by ext; simp [z]
      unfold qWeight
      rw [hs];simp
  · intro v hv
    rw [mem]
    have hh := hv (fun _ => 1) ((mem _).mpr rfl)
    have hb := hv (fun i => if i = 2 then 1 else 0) ((mem _).mpr (by simp))
    simp [Fin.sum_univ_succ] at hh hb
    have ht : (2:F) = 0 := by simpa using CharP.cast_eq_zero F 2
    have he : v 0 + v 1 = 0 := by simpa [hb] using hh
    calc
      v 0 = (v 0 + v 1) + v 1 := by rw [add_assoc,← two_mul,ht,zero_mul,add_zero]
      _ = v 1 := by rw [he,zero_add]

theorem refute_claim_15 : ¬ claim_15 := by
  intro h
  let F := GaloisField 2 4
  let _ : Fintype F := Fintype.ofFinite F
  have card : Fintype.card F = 4^2 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 4 (by decide)
  have pr : IsPrimePow 4 := ⟨2,2,by decide,by decide,rfl⟩
  have hh := h 4 pr F card
  have hcss := (hh.1 3 2 1 (by decide) (by decide) (by decide)).mpr (qSmallCode F)
  norm_num at hcss
  obtain ⟨d',_,K,c,hK,_⟩ := (hh.2 3 1 1 (by decide) (by decide) (by decide) hcss).1 0 (by decide)
  omega

noncomputable def qRot (F : Type) [Field F] (n : ℕ) [NeZero n] :
    Module.End F (QSpace F n) where
  toFun x j := x (j - 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def qCyclic {F : Type} [Field F] {n : ℕ} [NeZero n] (B : QCode F n) : Prop :=
  ∀ v ∈ B, qRot F n v ∈ B

noncomputable def qWord {F : Type} [Field F] {n : ℕ} (v : QSpace F n) : F[X] :=
  ∑ i, Polynomial.C (v i) * X^i.val

def qGenerated {F : Type} [Field F] {n : ℕ} (B : QCode F n) (g : F[X]) : Prop :=
  g.Monic ∧ g ∣ X^n-1 ∧ ∀ v, v ∈ B ↔ g ∣ qWord v

def claim_30 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n : ℕ) [NeZero n] (B : QCode F n),
    qCyclic B → ∃ g : F[X], qGenerated B g

open Fin.NatCast in
lemma qShiftPower {F : Type} [Field F] {n : ℕ} [NeZero n] (k : ℕ)
    (v : QSpace F n) (i : Fin n) : ((qRot F n)^k) v i = v (i - (k:Fin n)) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp]
    change ((qRot F n)^k) v (i-1) = _
    rw [ih,Nat.cast_succ,add_comm (k:Fin n),← sub_sub]

lemma qClose {F : Type} [Field F] {n : ℕ} [NeZero n] (B : QCode F n)
    (hb : qCyclic B) (x : QSpace F n) (hx : x ∈ B) (p : F[X]) :
    (aeval (qRot F n) p) x ∈ B := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,Module.algebraMap_end_apply]
    exact B.smul_mem _ hx
  | add p r hp hr =>
    rw [map_add,LinearMap.add_apply]
    exact B.add_mem hp hr
  | monomial m a ih =>
    rw [pow_succ',← mul_assoc,mul_comm (Polynomial.C a),mul_assoc,map_mul,aeval_X,mul_apply_eq_comp]
    exact hb _ ih

noncomputable def qIdeal {F : Type} [Field F] {n : ℕ} [NeZero n]
    (B : QCode F n) (hb : qCyclic B) (x : QSpace F n) : Ideal F[X] where
  carrier := {p | (aeval (qRot F n) p) x ∈ B}
  zero_mem' := by simp
  add_mem' := by
    intro p r hp hr
    simp only [Set.mem_ofPred_eq,map_add,LinearMap.add_apply]
    exact B.add_mem hp hr
  smul_mem' := by
    intro p r hr
    simp only [Set.mem_ofPred_eq,smul_eq_mul,map_mul,mul_apply_eq_comp]
    exact qClose B hb _ hr p

lemma qRetrieve {F : Type} [Field F] {n : ℕ} [NeZero n] (v : QSpace F n) :
    (aeval (qRot F n) (qWord v)) (Pi.single 0 1) = v := by
  funext i
  simp only [qWord,map_sum,map_mul,aeval_C,map_pow,aeval_X,LinearMap.sum_apply,Finset.sum_apply,
    mul_apply_eq_comp,Module.algebraMap_end_apply,Pi.smul_apply,smul_eq_mul,qShiftPower]
  simp [Pi.single_apply,sub_eq_zero]

theorem prove_claim_30 : claim_30 := by
  intro F _ _ n _ B hb
  let I := qIdeal B hb (Pi.single 0 1)
  have mem : X^n-1 ∈ I := by
    change (aeval (qRot F n) ((X:F[X])^n-1)) (Pi.single 0 1) ∈ B
    have e : (qRot F n)^n = 1 := by
      apply LinearMap.ext
      intro v
      funext i
      rw [qShiftPower]
      simp
    rw [map_sub,map_pow,aeval_X,map_one,e,sub_self,LinearMap.zero_apply]
    exact B.zero_mem
  let g := Submodule.IsPrincipal.generator I
  have dg : g ∣ X^n-1 := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp mem
  have ng : g ≠ 0 := by
    intro he
    rw [he,zero_dvd_iff] at dg
    have h0 := congrArg (Polynomial.eval (0:F)) dg
    simp [NeZero.ne n] at h0
  refine ⟨normalize g,Polynomial.monic_normalize ng,(normalize_dvd_iff).mpr dg,?_⟩
  intro v
  rw [normalize_dvd_iff]
  change v ∈ B ↔ Submodule.IsPrincipal.generator I ∣ qWord v
  rw [← Submodule.IsPrincipal.mem_iff_generator_dvd]
  change v ∈ B ↔ (aeval (qRot F n) (qWord v)) (Pi.single 0 1) ∈ B
  rw [qRetrieve]

lemma qValInj {F : Type} [Field F] {n k : ℕ} {γ w : Fin n → F}
    (hd : nodes γ w) {a : Fin k → F} (s : Fin k ↪ Fin n)
    (hz : ∀ i, (vand k γ w)ᵀ.mulVec a (s i) = 0) : a = 0 := by
  apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (hd.2.comp s.injective)
  intro i
  apply (mul_eq_zero.mp (show γ (s i) * ∑ j, w (s i)^j.val * a j = 0 from ?_)).resolve_left (hd.1 _)
  rw [Finset.mul_sum]
  simpa only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,vand,Matrix.of_apply,mul_assoc] using hz i

lemma qVandRows {F : Type} [Field F] {n k : ℕ} (γ w : Fin n → F) :
    grs k γ w = LinearMap.range (vand k γ w)ᵀ.mulVecLin := by
  rw [Matrix.range_mulVecLin]
  rfl

lemma qVandDim {F : Type} [Field F] {n k : ℕ} {γ w : Fin n → F}
    (hd : nodes γ w) (hk : k ≤ n) :
    finrank F (grs k γ w) = k ∧ gen (vand k γ w) (grs k γ w) := by
  let s : Fin k ↪ Fin n := Fin.castLEEmb hk
  have hi : LinearIndependent F (fun i => vand k γ w i) := by
    change LinearIndependent F (vand k γ w)ᵀ.col
    apply Matrix.mulVec_injective_iff.mp
    change Function.Injective (vand k γ w)ᵀ.mulVecLin
    apply LinearMap.ker_eq_bot.mp
    apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
    intro a h
    exact qValInj hd s (fun i => congrFun h _)
  exact ⟨(finrank_span_eq_card hi).trans (Fintype.card_fin k),hi,rfl⟩

lemma qWordDeg {F : Type} [Field F] {n : ℕ} (v : QSpace F n) :
    (qWord v).degree < (n : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  rw [qWord,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  simp [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,show j ≠ i.val by omega]

lemma qWordRecover {F : Type} [Field F] {n : ℕ} (p : F[X])
    (hp : p.degree < (n : WithBot ℕ)) : qWord (n:=n) (fun i => p.coeff i.val) = p := by
  by_cases h : p = 0
  · simp [qWord,h]
  have hh : p.natDegree < n := by simpa [degree_eq_natDegree h] using hp
  unfold qWord
  exact (Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (p.coeff i) * X^i) n).trans
    (p.as_sum_range_C_mul_X_pow' hh).symm

lemma qEvalVand {F : Type} [Field F] {n k : ℕ} (γ w : Fin n → F) (a : Fin k → F)
    (j : Fin n) :
    (vand k γ w)ᵀ.mulVecLin a j = γ j * (qWord a).eval (w j) := by
  simp [qWord,Matrix.mulVec,dotProduct,vand,Polynomial.eval_finsetSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem prove_claim_32 : claim_32 := by
  intro l n k F _ _ hl hn hnl hk q hnq γ w hd
  obtain ⟨h1,h2⟩ := qVandDim hd hk
  refine ⟨h1,h2,?_⟩
  ext x
  rw [qVandRows]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨qWord a,qWordDeg a,fun j => qEvalVand γ w a j⟩
  · rintro ⟨f,hf,hx⟩
    refine ⟨fun i => f.coeff i.val,?_⟩
    funext j
    rw [qEvalVand,qWordRecover f hf,hx j]

def qWeak {F : Type} [Field F] {n : ℕ} (C : QCode F n) (d : ℕ) :=
  ∀ x ∈ C, x ≠ 0 → d ≤ qWeight x

def qSuppSmall {F : Type} [Field F] {n : ℕ} (v : QSpace F n) (s : Finset (Fin n)) : Prop :=
  ∀ i, i ∉ s → v i = 0

lemma qWeightLe {F : Type} [Field F] {n : ℕ} {v : QSpace F n} {s : Finset (Fin n)}
    (hs : qSuppSmall v s) : qWeight v ≤ s.card := by
  apply Finset.card_le_card
  intro i hi
  by_contra h
  exact (Finset.mem_filter.mp hi).2 (hs i h)

lemma qVanishing {F : Type} [Field F] {n d : ℕ} {C : QCode F n} (h : qWeak C d)
    {s : Finset (Fin n)} (hs : s.card < d) {v : QSpace F n} (hv : v ∈ C)
    (hw : qSuppSmall v s) : v = 0 := by
  by_contra hn
  exact (not_lt_of_ge ((h v hv hn).trans (qWeightLe hw))) hs

lemma qSepSmall {F : Type} [Field F] {n d : ℕ} {C : QCode F n} (h : qWeak C d)
    {s : Finset (Fin n)} (hs : s.card < d) {v w : QSpace F n}
    (hw : v - w ∈ C) (he : ∀ i ∉ s, v i = w i) : v = w :=
  sub_eq_zero.mp (qVanishing h hs hw (fun i hi => sub_eq_zero.mpr (he i hi)))

def qOutside (F : Type) [Field F] {n : ℕ} (s : Finset (Fin n)) : QCode F n where
  carrier := {x | ∀ i ∈ s, x i = 0}
  zero_mem' := by simp
  add_mem' := by intro v w h k i hi; simp [h i hi,k i hi]
  smul_mem' := by intro a v h i hi; simp [h i hi]

lemma qMatchSmall {F : Type} [Field F] {n d : ℕ} {C : QCode F n} (h : qWeak C d)
    {s : Finset (Fin n)} (hs : s.card < d) (v : QSpace F n) :
    ∃ y ∈ qEuclid C, ∀ i ∈ s, y i = v i := by
  let D := qEuclid C ⊔ qOutside F s
  have ht : qEuclid D = ⊥ := by
    apply bot_unique
    intro x hx
    change x = 0
    have hc : x ∈ qEuclid (qEuclid C) := fun w hw =>
      hx w (Submodule.mem_sup_left hw)
    rw [qDoubleEuclid] at hc
    apply qVanishing h hs hc
    intro i hi
    have e : Pi.single i 1 ∈ qOutside F s := by
      intro j hj
      simp [Pi.single_apply, show j ≠ i from fun hji => hi (hji ▸ hj)]
    simpa [Pi.single_apply] using hx _ (Submodule.mem_sup_right e)
  have hD := qEuclidDim D
  rw [ht,finrank_bot,add_zero] at hD
  have hd : D = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa using hD)
  have hv : v ∈ D := by simp [hd]
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hv
  exact ⟨y,hy,fun i hi => by simp [hz i hi]⟩

def qPuncture {F : Type} [Field F] {n : ℕ} (C : QCode F n) (s : Finset (Fin n)) :
    C →ₗ[F] (↥s → F) where
  toFun x i := x.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma qPunctureInj {F : Type} [Field F] {n d : ℕ} {C : QCode F n} (h : qWeak C d)
    {s : Finset (Fin n)} (hs : n < s.card+d) : Function.Injective (qPuncture C s) := by
  intro v w H
  apply Subtype.ext
  apply qSepSmall h (s:=sᶜ) _ (C.sub_mem v.2 w.2)
  · intro i hi
    exact congrFun H ⟨i,by simpa using hi⟩
  · rw [Finset.card_compl,Fintype.card_fin]
    have := Finset.card_le_univ s
    rw [Fintype.card_fin] at this
    omega

lemma qSingleton {F : Type} [Field F] {n d : ℕ} {C : QCode F n}
    (h : qWeak C d) (hp : 0 < finrank F C) : finrank F C + d ≤ n+1 := by
  have hx := qEuclidDim C
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq (s:= (Finset.univ : Finset (Fin n))) (n:=finrank F C - 1)
    (by rw [Finset.card_univ,Fintype.card_fin]; omega)
  by_contra! hbad
  have hn : n < s.card + d := by omega
  have hl := LinearMap.finrank_le_finrank_of_injective (qPunctureInj h hn)
  rw [finrank_pi,Fintype.card_coe] at hl
  omega

lemma qOrthogonalMDS {F : Type} [Field F] {n k : ℕ} {C : QCode F n}
    (hd : finrank F C = k) (hc : qWeak C (n-k+1)) : qWeak (qEuclid C) (k+1) := by
  intro v hv hn
  by_contra! he
  obtain ⟨s,hs,hsize⟩ := Finset.exists_superset_card_eq
    (s:=Finset.univ.filter fun i => v i ≠ 0) (n:=k) (by exact Nat.le_of_lt_succ he)
    (by rw [Fintype.card_fin]; have := qEuclidDim C; omega)
  have h1 := qPunctureInj hc (s:=s) (by omega)
  have h2 : Function.Surjective (qPuncture C s) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hd,hsize])).mp h1
  apply hn
  funext i
  by_cases hi : i ∈ s
  · obtain ⟨w,hw⟩ := h2 (fun j => (Pi.single i 1 : Fin n → F) j.1)
    have eq : ∀ j, w.val j * v j = (Pi.single i 1 : Fin n → F) j * v j := by
      intro j
      by_cases hj : j ∈ s
      · exact congrArg (· * v j) (congrFun hw ⟨j,hj⟩)
      · have hz : v j = 0 := by by_contra h'; exact hj (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩))
        rw [hz,mul_zero,mul_zero]
    have ha := hv w.val w.property
    simp only [RingHom.id_apply,eq] at ha
    simpa [Pi.single_apply] using ha
  · by_contra h'
    exact hi (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩))

lemma qGRSbound {F : Type} [Field F] {n k : ℕ} {γ w : Fin n → F}
    (hd : nodes γ w) (hk : k ≤ n) : qWeak (grs k γ w) (n-k+1) := by
  intro v hv hn
  by_contra! hbad
  let T := Finset.univ.filter fun i => v i ≠ 0
  have ht : k ≤ (Tᶜ).card := by
    change T.card < n-k+1 at hbad
    rw [Finset.card_compl,Fintype.card_fin]; omega
  obtain ⟨s,hs,hc⟩ := Finset.exists_subset_card_eq ht
  let j := (Fintype.equivFinOfCardEq (α:=↥s) (by simpa using hc)).symm
  let e : Fin k ↪ Fin n := j.toEmbedding.trans (Function.Embedding.subtype _)
  have h0 : ∀ i, v (e i) = 0 := by
    intro i
    have hi : e i ∈ Tᶜ := hs (j i).property
    simpa [T] using hi
  rw [qVandRows] at hv
  obtain ⟨a,ha⟩ := hv
  have hx : a = 0 := qValInj hd e (by intro i; rw [← ha] at h0; exact h0 i)
  exact hn (by rw [← ha,hx,map_zero])

lemma qGRSmds {F : Type} [Field F] {n k : ℕ} {γ w : Fin n → F}
    (hd : nodes γ w) (hk : k ≤ n) : linearOrZero (grs k γ w) k (n-k+1) := by
  have h := (qVandDim hd hk).1
  by_cases h0 : k = 0
  · exact .inr ⟨Submodule.finrank_eq_zero.mp (h.trans h0),h0,by simp [h0]⟩
  obtain ⟨e,he⟩ := qMinWeight _ h h0
  rcases he with ⟨ha,hb,hd',hc,hw,hw'⟩
  have hi := qSingleton hw (by omega)
  have hlow := qGRSbound hd hk
  obtain ⟨v,hv,hn,heq⟩ := hw'
  have hle := hlow v hv hn
  have he' : e = n-k+1 := by omega
  rw [← he']
  left
  refine ⟨⟨ha,hb,hc⟩,hd',⟨v,hv,hn,heq⟩,?_⟩
  rintro m ⟨x,hx,hne,rfl⟩
  exact hw x hx hne

lemma qAllNonzero {F : Type} [Field F] {n : ℕ} (hn : 0 < n) (w : Fin n → F)
    (hw : Function.Injective w) :
    ∃ lam : Fin n → F, (∀ i, lam i ≠ 0) ∧
      ∀ r : ℕ, r < n-1 → ∑ i, w i ^ r * lam i = 0 := by
  let U := grs (n-1) (fun _ => 1) w
  have hd : nodes (fun _ => 1) w := ⟨fun _ => one_ne_zero,hw⟩
  have he : finrank F U = n-1 := (qVandDim hd (by omega)).1
  have hf := qEuclidDim U
  have hnz : qEuclid U ≠ ⊥ := by
    intro h
    have hf0 : finrank F (qEuclid U) = 0 := Submodule.finrank_eq_zero.mpr h
    rw [hf0,he] at hf
    omega
  obtain ⟨y,hy,hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnz
  have hlow := qOrthogonalMDS he (qGRSbound hd (by omega)) y hy hy0
  have hall : ∀ i, y i ≠ 0 := by
    intro i hi
    have hs : qSuppSmall y ({i} : Finset (Fin n))ᶜ := by
      intro j hj
      have e : j = i := by simpa using hj
      exact e ▸ hi
    have hlt := qWeightLe hs
    rw [Finset.card_compl,Fintype.card_fin,Finset.card_singleton] at hlt
    omega
  refine ⟨y,hall,?_⟩
  intro r hr
  have hh : vand (n-1) (fun _ => 1) w ⟨r,hr⟩ ∈ U :=
    Submodule.subset_span ⟨⟨r,hr⟩,rfl⟩
  simpa [vand] using hy _ hh

lemma qAut {F : Type} [Field F] [Fintype F] {q : ℕ} (hq : IsPrimePow q)
    (hc : Fintype.card F = q^2) : ∃ s : F →+* F, ∀ x, s x = x^q := by
  obtain ⟨p,m,hp,hm,hq'⟩ := (isPrimePow_nat_iff q).mp hq
  obtain ⟨t,ht,j,hj,hf⟩ := FiniteField.card' F
  have ht0 : t ∣ (p^m)^2 := by
    rw [hq',← hc,hf]
    exact dvd_pow_self _ j.pos.ne'
  have ht' : t ∣ p := hj.dvd_of_dvd_pow (hj.dvd_of_dvd_pow ht0)
  have hpt := (Nat.prime_dvd_prime_iff_eq hj hp).mp ht'
  subst t
  letI : CharP F p := ht
  letI : Fact p.Prime := ⟨hp⟩
  refine ⟨iterateFrobenius F p m,fun x => ?_⟩
  rw [← hq',iterateFrobenius_def]

theorem prove_claim_33 : claim_33 := by
  intro l n k F _ _ hl hn _ hk γ w hd
  refine ⟨qGRSmds hd hk,?_⟩
  intro q hq he
  obtain ⟨s,hs⟩ := qAut hq (hl.2.trans he)
  let a := s ∘ γ
  let u := s ∘ w
  have hu : nodes a u := ⟨fun i => (map_ne_zero_iff s s.injective).mpr (hd.1 _),
    s.injective.comp hd.2⟩
  obtain ⟨lam,hlam,hkill⟩ := qAllNonzero hn u hu.2
  let β (i : Fin n) := lam i / a i
  have hb : nodes β u := ⟨fun i => div_ne_zero (hlam _) (hu.1 _),hu.2⟩
  refine ⟨β,u,hb,?_⟩
  have heq : dual q (grs k γ w) = qEuclid (grs k a u) := by
    have h1 : dual q (grs k γ w) = qPerp s (grs k γ w) := by
      ext v
      change (∀ y ∈ grs k γ w, ∑ i, v i * y i ^ q = 0) ↔ ∀ y ∈ grs k γ w, ∑ i, s (y i) * v i = 0
      simp only [hs,mul_comm]
    rw [h1,qVandRows,qVandRows]
    change qPerp s (qRows _) = qPerp (RingHom.id F) (qRows _)
    rw [qDualRows,qDualRows]
    have hx : (vand k γ w).map s = (vand k a u).map (RingHom.id F) := by
      ext i j
      simp [vand,a,u]
    rw [hx]
  rw [heq]
  have hv := (qVandDim hb (show n-k ≤ n by omega)).1
  have hw := (qVandDim hu hk).1
  have ht := qEuclidDim (grs k a u)
  symm
  apply Submodule.eq_of_le_of_finrank_eq _ (by rw [hv]; rw [hw] at ht; exact Nat.sub_eq_of_eq_add (ht.symm.trans (Nat.add_comm _ _)))
  rw [qVandRows (k:=k) a u]
  change grs _ _ _ ≤ qPerp (RingHom.id F) (qRows (vand k a u))
  rw [qDualRows]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext i
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.map_apply,RingHom.id_apply,
    vand,Matrix.of_apply,Pi.zero_apply]
  refine Eq.trans ?_ (hkill (i.val+j.val) (by omega))
  apply Finset.sum_congr rfl
  intro t _
  dsimp [β]
  rw [pow_add]
  field_simp [hu.1 t]

variable {q n k c d : ℕ} {H : Type} [Fintype H]

noncomputable def qAmp (H : Type) [Fintype H] : ℂ :=
  (Real.sqrt (Fintype.card H) : ℂ)⁻¹

lemma qNorm [Nonempty H] : (Fintype.card H : ℂ) * (star (qAmp H) * qAmp H) = 1 := by
  have hp : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h0 : ((Real.sqrt (Fintype.card H) : ℂ))^2 = (Fintype.card H : ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  unfold qAmp
  rw [star_inv₀,Complex.star_def,Complex.conj_ofReal,← mul_inv,← sq,h0]
  exact mul_inv_cancel₀ hp

variable (f : QKet q k → QKet q c → H → QKet q n)
noncomputable def qWave : QEncoder q n k c :=
  fun i z x => ∑ h, if f i z h = x then qAmp H else 0

lemma qWaveSum (i j : QKet q k) (z b : QKet q c) (A : QKet q n → QKet q n → ℂ) :
    (∑ x, ∑ y, A x y * (star (qWave f i z x) * qWave f j b y)) =
      ∑ h, ∑ g, A (f i z h) (f j b g) * (star (qAmp H) * qAmp H) := by
  have ha (y : QKet q n) :
      (∑ x, A x y * (star (qWave f i z x) * qWave f j b y)) =
      ∑ h, A (f i z h) y * (star (qAmp H) * qWave f j b y) := by
    generalize qWave f j b y = r
    unfold qWave
    simp only [star_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    rw [Finset.sum_eq_single (f i z h)]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  rw [Finset.sum_comm]
  simp_rw [ha]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  simp only [qWave,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite]

lemma qIsoWave [Nonempty H]
    (hi : ∀ i z h j b g, f i z h = f j b g → i = j ∧ z = b ∧ h = g) :
    qIso (qWave f) := by
  intro i z j b
  have hr := qWaveSum f i j z b (fun x y => if x = y then 1 else 0)
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at hr
  rw [hr]
  have eq : ∀ h g, f i z h = f j b g ↔ i = j ∧ z = b ∧ h = g :=
    fun h g => ⟨hi _ _ _ _ _ _,by rintro ⟨rfl,rfl,rfl⟩;rfl⟩
  by_cases he : i = j ∧ z = b
  · simp only [eq]
    simp only [he.1,he.2,true_and,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,qNorm]
  · simp [eq,← and_assoc,he]

variable (s : Finset (Fin n))
def qRest (x : QKet q n) : ↥s → Fin q := fun i => x i.1

lemma qDiagWave
    (hi : ∀ i z h j b g, f i z h = f j b g → i = j ∧ z = b ∧ h = g)
    (hs : ∀ i z h j g, (∀ r ∉ s, f i z h r = f j z g r) → f i z h = f j z g)
    (a b : QKet q n) (i j : QKet q k) :
    qCompressed (qWave f) s a b i j =
      if i = j ∧ qRest s a = qRest s b then
        ∑ z, ∑ h, if qRest s (f i z h) = qRest s a then star (qAmp H) * qAmp H else 0
      else 0 := by
  let P (x y : QKet q n) := (∀ r ∈ s, x r = a r ∧ y r = b r) ∧ (∀ r ∉ s, x r = y r)
  unfold qCompressed
  have hm : ∀ z, (∑ x, ∑ y, if P x y then star (qWave f i z x) * qWave f j z y else 0) =
      ∑ h, ∑ g, if P (f i z h) (f j z g) then star (qAmp H) * qAmp H else 0 := by
    intro z
    simpa only [ite_mul,one_mul,zero_mul] using qWaveSum f i j z z (fun x y => if P x y then 1 else 0)
  have he : ∀ z h g, P (f i z h) (f j z g) ↔
      (i = j ∧ qRest s a = qRest s b) ∧ qRest s (f i z h) = qRest s a ∧ h = g := by
    intro z h g
    constructor
    · rintro ⟨hr,ht⟩
      obtain ⟨h1,_,h2⟩ := hi _ _ _ _ _ _ (hs _ _ _ _ _ ht)
      subst j g
      exact ⟨⟨rfl,funext fun t => (hr t t.2).1.symm.trans (hr t t.2).2⟩,
          funext fun t => (hr t t.2).1,rfl⟩
    · rintro ⟨⟨rfl,hab⟩,hx,rfl⟩
      exact ⟨fun r hr => ⟨congrFun hx ⟨r,hr⟩,congrFun (hx.trans hab) ⟨r,hr⟩⟩,fun _ _ => rfl⟩
  change (∑ z, ∑ x, ∑ y, if P x y then star (qWave f i z x) * qWave f j z y else 0) = _
  simp only [hm,he]
  split
  · rename_i hc
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro h _
    simp only [show (i = j ∧ qRest s a = qRest s b) = True from eq_true hc,true_and]
    split
    · rename_i ha
      simp only [ha,true_and,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    · rename_i ha
      simp only [ha,false_and,and_false,ite_false,Finset.sum_const_zero]
  · rename_i hc
    simp [hc]

lemma qBalance {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (g : X → Y)
    (he : ∀ a b, ∃ e : X ≃ X, ∀ x, g x = a ↔ g (e x) = b)
    (w : ℂ) (a : Y) :
    (∑ x, if g x = a then w else 0) * (Fintype.card Y : ℂ) = (Fintype.card X : ℂ) * w := by
  have ht : ∀ b, (∑ x, if g x = a then w else 0) = (∑ x, if g x = b then w else 0) := by
    intro b
    obtain ⟨e,h⟩ := he a b
    exact Fintype.sum_equiv e _ _ (fun x => by simp only [h x])
  rw [mul_comm,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine Eq.trans (Finset.sum_congr rfl fun b _ => ht b) ?_
  rw [Finset.sum_comm]
  simp [nsmul_eq_mul]

lemma qUniform [Nonempty H] [NeZero q]
    (he : ∀ i (a b : ↥s → Fin q), ∃ e : QKet q c × H ≃ QKet q c × H,
      ∀ x, qRest s (f i x.1 x.2) = a ↔ qRest s (f i (e x).1 (e x).2) = b)
    (i : QKet q k) (a : ↥s → Fin q) :
    (∑ z, ∑ h, if qRest s (f i z h) = a then star (qAmp H) * qAmp H else 0) =
      (q:ℂ)^c / (q:ℂ)^s.card := by
  apply (eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q)))).mpr
  have ht := qBalance (fun x : QKet q c × H => qRest s (f i x.1 x.2)) (he i)
    (star (qAmp H) * qAmp H) a
  rw [Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,
    Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at ht
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,mul_assoc _ (Fintype.card H : ℂ),qNorm,mul_one] at ht
  exact ht

lemma qDetection [Nonempty H] [NeZero q]
    (hi : ∀ i z h j b g, f i z h = f j b g → i = j ∧ z = b ∧ h = g)
    (hs : ∀ i z h j g, (∀ r ∉ s, f i z h r = f j z g r) → f i z h = f j z g)
    (he : ∀ i (a b : ↥s → Fin q), ∃ e : QKet q c × H ≃ QKet q c × H,
      ∀ x, qRest s (f i x.1 x.2) = a ↔ qRest s (f i (e x).1 (e x).2) = b) :
    qDetect (qWave f) s := by
  intro a b
  refine ⟨if qRest s a = qRest s b then (q:ℂ)^c / (q:ℂ)^s.card else 0,?_,?_⟩
  · intro i j
    rw [qDiagWave f s hi hs,qUniform f s he i]
    by_cases h : i = j <;> simp [h]
  · intro _
    have h : qRest s a = qRest s b ↔ ∀ r ∈ s, a r = b r :=
      ⟨fun h r hr => congrFun h ⟨r,hr⟩,fun h => funext fun i => h i i.2⟩
    rw [if_congr h rfl rfl]
    split
    · exact div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q)))
    · exact zero_mul _

lemma qComp {F : Type} [Field F] {N X : QCode F n} (h : N ≤ X) :
    ∃ L : QCode F n, L ≤ X ∧ N ⊔ L = X ∧ Disjoint N L ∧
      finrank F L = finrank F X - finrank F N := by
  obtain ⟨M,hM⟩ := N.exists_isCompl
  have he : N ⊔ M ⊓ X = X := by rw [← sup_inf_assoc_of_le M h,hM.sup_eq_top,top_inf_eq]
  have hd : Disjoint N (M ⊓ X) := hM.disjoint.mono_right inf_le_left
  have ht := Submodule.finrank_sup_add_finrank_inf_eq N (M ⊓ X)
  rw [he,hd.eq_bot,finrank_bot,add_zero] at ht
  exact ⟨M ⊓ X,inf_le_right,he,hd,(Nat.sub_eq_of_eq_add (ht.trans (Nat.add_comm _ _))).symm⟩

noncomputable def qNum {F : Type} [Field F] [Fintype F] (X : QCode F n) :
    QKet (Fintype.card F) (finrank F X) ≃ X := by
  letI := Fintype.ofFinite X
  exact Fintype.equivOfCardEq (by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin, Module.card_eq_pow_finrank (K:=F) (V:=X)])

lemma qBuildCSS {F : Type} [Field F] [Fintype F] {C D : QCode F n} (hd : 0 < d)
    (hC : qWeak C d) (hD : qWeak D d) :
    qCan (Fintype.card F) n (finrank F C - finrank F ↥(C ⊓ qEuclid D)) d
      (finrank F (qEuclid D) - finrank F ↥(C ⊓ qEuclid D)) := by
  let B := qEuclid D
  let N := C ⊓ B
  letI := Fintype.ofFinite N
  obtain ⟨L,hL,_,hNL,hl⟩ := qComp (N:=N) (X:=C) inf_le_left
  obtain ⟨R,hR,hsR,hNR,hr⟩ := qComp (N:=N) (X:=B) inf_le_right
  change qCan _ n (finrank F C - finrank F N) d (finrank F B - finrank F N)
  rw [← hl,← hr]
  let e := Fintype.equivFin F
  let I := QKet (Fintype.card F) (finrank F L)
  let Z := QKet (Fintype.card F) (finrank F R)
  let l : I → QSpace F n := fun i => (qNum L i).val
  let r : Z → QSpace F n := fun z => (qNum R z).val
  let A : I → Z → N → QSpace F n := fun i z h => l i + r z + h.val
  let f₀ : I → Z → N → QKet (Fintype.card F) n := fun i z h => e ∘ A i z h
  have hi : ∀ i z h j b g, f₀ i z h = f₀ j b g → i = j ∧ z = b ∧ h = g := by
    intro i z h j b g hx
    have ht : l i + r z + h.val = l j + r b + g.val := funext fun t => e.injective (congrFun hx t)
    have he : l i - l j = (r b - r z) + (g.val - h.val) := by
      calc
        _ = (l i + r z + h.val) - (l j + r z + h.val) := by abel
        _ = _ := by rw [ht];abel
    have hxL := L.sub_mem (qNum L i).property (qNum L j).property
    have hxB : l i - l j ∈ B := by
      rw [he]
      exact B.add_mem (B.sub_mem (hR (qNum R b).property) (hR (qNum R z).property))
        (B.sub_mem g.property.2 h.property.2)
    have h1 : i = j := (qNum L).injective (Subtype.ext (sub_eq_zero.mp
      (Submodule.disjoint_def.mp hNL _ ⟨hL hxL,hxB⟩ hxL)))
    subst j
    have h2 : r z - r b = g.val - h.val := by
      have h' := add_left_cancel (a:=l i) (show l i + (r z + h.val) = l i + (r b + g.val) by simpa [add_assoc] using ht)
      calc
        _ = (r z + h.val) - (r b + h.val) := by abel
        _ = _ := by rw [h'];abel
    have hN : r z - r b ∈ N := h2.symm ▸ N.sub_mem g.property h.property
    have h3 : z = b := (qNum R).injective (Subtype.ext (sub_eq_zero.mp
      (Submodule.disjoint_def.mp hNR _ hN (R.sub_mem (qNum R z).property (qNum R b).property))))
    subst b
    exact ⟨rfl,rfl,Subtype.ext (add_left_cancel ht)⟩
  refine ⟨hd,qWave f₀,qIsoWave f₀ hi,?_⟩
  intro S hs
  apply qDetection f₀ S hi
  · intro i z h j g he
    have hsub : A i z h - A j z g ∈ C := by
      have ht : A i z h - A j z g = (l i - l j) + (h.val - g.val) := by unfold A; abel
      rw [ht]
      exact C.add_mem (C.sub_mem (hL (qNum L i).property) (hL (qNum L j).property))
        (C.sub_mem h.property.1 g.property.1)
    have eq := qSepSmall hC hs hsub (fun t ht => e.injective (he t ht))
    exact congrArg (fun x => e ∘ x) eq
  · intro i a b
    let v : QSpace F n := fun t =>
      if ht : t ∈ S then e.symm (b ⟨t,ht⟩) - e.symm (a ⟨t,ht⟩) else 0
    obtain ⟨y,hy,hmatch⟩ := qMatchSmall hD hs v
    change y ∈ B at hy
    rw [← hsR] at hy
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
    let ez := ((qNum R).trans (Equiv.addRight (⟨w,hw⟩ : R))).trans (qNum R).symm
    let eh := Equiv.addRight (⟨u,hu⟩ : N)
    refine ⟨Equiv.prodCongr ez eh,?_⟩
    intro x
    have hr' : r (ez x.1) = r x.1 + w := by simp [ez,r]
    have hA : A i (ez x.1) (eh x.2) = A i x.1 x.2 + (u + w) := by
      unfold A
      rw [hr']
      change _ + (x.2.val + u) = _
      abel
    change (fun t : ↥S => e (A i x.1 x.2 t)) = a ↔
      (fun t : ↥S => e (A i (ez x.1) (eh x.2) t)) = b
    rw [hA,funext_iff,funext_iff]
    apply forall_congr'
    intro t
    have ht : (u+w) t = e.symm (b t) - e.symm (a t) := by simpa [v,t.2] using hmatch t t.2
    rw [Pi.add_apply,ht,Equiv.apply_eq_iff_eq_symm_apply,Equiv.apply_eq_iff_eq_symm_apply]
    constructor
    · intro hx;rw [hx];abel
    · intro hx;exact add_right_cancel (hx.trans (show _ = e.symm (a t) + (e.symm (b t) - e.symm (a t)) by abel))

lemma qCssEA {F : Type} [Field F] [Fintype F] {C D : QCode F n} (hd : 0 < d)
    (hC : qWeak C d) (hD : qWeak D d) :
    qEA (Fintype.card F) n ((finrank F C:ℤ) - finrank F ↥(C ⊓ qEuclid D)) d
      ((n:ℤ) - finrank F D - finrank F ↥(C ⊓ qEuclid D)) := by
  have h1 := Submodule.finrank_mono (show C ⊓ qEuclid D ≤ C from inf_le_left)
  have h2 := Submodule.finrank_mono (show C ⊓ qEuclid D ≤ qEuclid D from inf_le_right)
  have h3 := qEuclidDim D
  refine ⟨by omega,by omega,by omega,?_⟩
  rw [Int.toNat_natCast,show ((n:ℤ)-finrank F D) = finrank F (qEuclid D) by omega]
  simpa only [Int.toNat_sub,Int.toNat_natCast] using qBuildCSS hd hC hD

theorem prove_claim_1 : claim_1 := by
  intro F _ _ n k₁ k₂ d₁ d₂ C D hC hD H₁ H₂ hp hq
  have hn : 0 < n := hC.1.trans_le hC.2.1
  have hbound : d₁ ≤ n := by
    obtain ⟨v,_,_,hv⟩ := hC.2.2.2.2.2
    rw [← hv]
    exact (Finset.card_filter_le _ _).trans (by simp)
  refine ⟨FiniteField.isPrimePow_card F,hn,?_,?_,?_⟩
  · have hu := (Matrix.rank_mul_le_left H₁ H₂ᵀ).trans (Matrix.rank_le_height H₁)
    have hv := (Matrix.rank_mul_le_right H₁ H₂ᵀ).trans (Matrix.rank_le_width H₂ᵀ)
    have hg₁ := hC.2.1
    have hg₂ := hD.2.1
    omega
  · have := min_le_left d₁ d₂
    omega
  have hg := qGramDim H₁ H₂
  rw [hq.2,hp.1,inf_comm] at hg
  have ht := qCheckDim hq
  have hk₁ := hC.2.2.2.1
  have hk₂ := hD.2.2.2.1
  have hh := qCssEA (C:=C) (D:=D) (lt_min hC.2.2.1 hD.2.2.1)
    (fun v hv hn => (min_le_left _ _).trans (hC.2.2.2.2.1 v hv hn))
    (fun v hv hn => (min_le_right _ _).trans (hD.2.2.2.2.1 v hv hn))
  convert hh using 1 <;> omega

theorem prove_claim_5 : claim_5 := by
  intro F _ _ n k d e C hc hh
  have ht := qCssEA hc.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.1
  have hu := qCssEA hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.1
  have hk := hc.2.1
  rw [hc.2.2.2.1] at ht
  rw [hh.2.2.2.1,qDoubleEuclid,inf_comm,Int.natCast_sub hk,
    show (n:ℤ) - (n-k) = k by omega] at hu
  refine ⟨ht,hu,?_⟩
  intro hd
  subst d
  have hi := qOrthogonalMDS hc.2.2.2.1 hc.2.2.2.2.1
  obtain ⟨v,hv,hn,hw⟩ := hh.2.2.2.2.2
  have hl := hi v hv hn
  have he := hh.2.2.2.1
  have hs := qSingleton hh.2.2.2.2.1 (by rw [he];exact hh.1)
  exact ⟨⟨ht,by omega⟩,⟨hu,by omega⟩⟩

lemma qMaxCan {F : Type} [Field F] [Fintype F] {C : QCode F n}
    (hc : qLinear C k d) (hl : C ⊓ qEuclid C = ⊥) :
    qCan (Fintype.card F) n k d (n-k) := by
  have ht : finrank F C = k ∧ 0 < d ∧ qWeak C d := by
    exact ⟨hc.2.2.2.1,hc.2.2.1,hc.2.2.2.2.1⟩
  have he := qEuclidDim C
  have h := qBuildCSS ht.2.1 ht.2.2 ht.2.2
  rw [hl,finrank_bot,ht.1,Nat.sub_zero,Nat.sub_zero,
    show finrank F (qEuclid C) = n-k by omega] at h
  exact h

theorem prove_claim_22 : claim_22 := by
  intro F _ _ n k d C hc hl
  have hdual (e : ℕ) (he : qLinear (qEuclid C) (n-k) e) :
      qCan (Fintype.card F) n (n-k) e k := by
    have h := qMaxCan he (by rw [qDoubleEuclid,inf_comm,hl])
    rw [Nat.sub_sub_self hc.2.1] at h
    exact h
  refine ⟨qMaxCan hc hl,?_,hdual⟩
  intro hk
  obtain ⟨e,he⟩ := (qLCDProper hc hk hl).1
  exact ⟨e,he,hdual e he⟩

def qPad (F : Type) [Field F] (n c : ℕ) : QSpace F n →ₗ[F] QSpace F (n+c) where
  toFun v i := if h : i.val < n then v ⟨i.val,h⟩ else 0
  map_add' v w := by funext i; simp; split <;> simp
  map_smul' a v := by funext i; simp

lemma qPadL {F : Type} [Field F] (v : QSpace F n) (c : ℕ) (i : Fin n) :
    qPad F n c v (Fin.castAdd c i) = v i := by simp [qPad]

lemma qPadR {F : Type} [Field F] (v : QSpace F n) (i : Fin c) :
    qPad F n c v (Fin.natAdd n i) = 0 := by simp [qPad]

lemma qPadCheck {F : Type} [Field F] (C : QCode F n) (c : ℕ) (x : QSpace F n) :
    qPad F n c x ∈ qEuclid (C.map (qPad F n c)) ↔ x ∈ qEuclid C := by
  have h : ∀ y : QSpace F n, ∑ i, qPad F n c y i * qPad F n c x i = ∑ i, y i * x i := by
    intro y
    rw [Fin.sum_univ_add]
    simp only [qPadL,qPadR,zero_mul,Finset.sum_const_zero,add_zero]
  constructor
  · intro he y hy
    simp only [RingHom.id_apply]
    rw [← h y]
    exact he _ (Submodule.mem_map_of_mem hy)
  · intro he _ hz
    obtain ⟨y,hy,rfl⟩ := hz
    exact (h y).trans (he _ hy)

lemma qPadWeak {F : Type} [Field F] {C : QCode F n} (hc : qWeak C d) (c : ℕ) :
    qWeak (C.map (qPad F n c)) d := by
  rintro _ ⟨x,hx,rfl⟩ hn
  refine (hc x hx (fun h => hn (by rw [h,map_zero]))).trans ?_
  apply Finset.card_le_card_of_injOn (Fin.castAdd c)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [qPadL]; exact (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ hij
    exact Fin.ext (congrArg (@Fin.val (n+c)) hij)

theorem prove_claim_8 : claim_8 := by
  intro F _ _ _ n k d ℓ C hc he _ c _
  let E := qPad F n c
  let D := C.map E
  have hi : Function.Injective E := by
    intro x y h
    funext i
    exact (qPadL x c i).symm.trans ((congrFun h _).trans (qPadL y c i))
  have hD : finrank F D = k := (C.equivMapOfInjective E hi).finrank_eq.symm.trans hc.2.2.2.1
  have hx : D ⊓ qEuclid D = (qEuclid C).map E := by
    ext v
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hy⟩
      exact ⟨x,(qPadCheck C c x).mp hy,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,he hx,rfl⟩,(qPadCheck C c x).mpr hx⟩
  have hh : finrank F ↥(D ⊓ qEuclid D) = finrank F (qEuclid C) := by
    rw [hx]
    exact ((qEuclid C).equivMapOfInjective E hi).finrank_eq.symm
  have ht := qEuclidDim C
  rw [hc.2.2.2.1] at ht
  have hd : qWeak D d := qPadWeak hc.2.2.2.2.1 c
  have h := qCssEA hc.2.2.1 hd hd
  rw [hD,hh] at h
  refine ⟨d,le_rfl,by omega,?_⟩
  convert h using 1 <;> omega

open Matrix
open scoped Matrix
variable {q n k c : ℕ}

-- Kraus representation of a channel. Completeness is trace preservation.
def krausTP {I J : Type} [Fintype J] {r : ℕ} (A : Fin r → Matrix J I ℂ) : Prop :=
  ∀ i j, (∑ t, ∑ x, star (A t x i) * A t x j) = if i = j then 1 else 0

noncomputable def krausApply {I J : Type} [Fintype I] {r : ℕ}
    (A : Fin r → Matrix J I ℂ) (ρ : Matrix I I ℂ) : Matrix J J ℂ :=
  ∑ t, A t * ρ * (A t)ᴴ

-- Each noise operator on n systems is tensored with the identity on c systems.
noncomputable def assistedNoise {r : ℕ}
    (N : Fin r → Matrix (Words q n) (Words q n) ℂ) (c : ℕ) :
    Fin r → Matrix (Words q n × Words q c) (Words q n × Words q c) ℂ :=
  fun t => Matrix.of fun x y => if x.2 = y.2 then N t x.1 y.1 else 0

-- Entry expansion of (U ⊗ I)(ρ ⊗ |Φ⟩⟨Φ|)(U ⊗ I)† with the distant half untouched.
noncomputable def assistedState (U : Enc q n k c)
    (ρ : Matrix (Words q k) (Words q k) ℂ) :
    Matrix (Words q n × Words q c) (Words q n × Words q c) ℂ :=
  Matrix.of fun x y => ∑ j, ∑ i, (U x.1 x.2 i * ρ i j * star (U y.1 y.2 j)) *
    (star (qAmp (Words q c)) * qAmp (Words q c))








-- Prepare the pair locally and send its second half along the noiseless lines.
noncomputable def localPairs (U : Enc q n k c) :
    Matrix (Words q n × Words q c) (Words q k) ℂ :=
  Matrix.of fun x i => U x.1 x.2 i * qAmp (Words q c)

lemma localPairsIso [NeZero q] (U : Enc q n k c) (hU : isEncoding U)
    (i j : Words q k) :
    (∑ x, star (localPairs U x i) * localPairs U x j) = if i = j then 1 else 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h (b : Words q c) :
      (∑ x, star (localPairs U (x,b) i) * localPairs U (x,b) j) =
      (if i = j then 1 else 0) * (star (qAmp (Words q c)) * qAmp (Words q c)) := by
    have iso := hU b b i j
    simp only [true_and] at iso
    rw [← iso, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    simp only [localPairs,Matrix.of_apply,star_mul]
    ring
  simp_rw [h]
  by_cases he : i = j
  · simp only [if_pos he, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact qNorm (H:=Words q c)
  · simp [he]

lemma localPairsAction (U : Enc q n k c) (ρ : Matrix (Words q k) (Words q k) ℂ) :
    localPairs U * ρ * (localPairs U)ᴴ = assistedState U ρ := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, localPairs, Matrix.of_apply,
    star_mul, assistedState, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

-- T34 p.4, lines 205–208. A catalytic encoder transmits t payload qudits
-- plus the c returned qudits. Errors on the n noisy lines have support < d.
-- The joint signal includes all superpositions of payload and catalyst.
def catalyticCode {q n k c : ℕ} (d : ℕ)
    (V : Matrix (Words q n × Words q c) (Words q k) ℂ) : Prop :=
  ∃ t : ℕ, 0 < t ∧ t+c = k ∧
    ∃ e : (Words q t × Words q c) ≃ Words q k,
    (∀ i j, (∑ x, star (V x i) * V x j) = if i = j then 1 else 0) ∧
    ∀ S : Finset (Fin n), S.card < d → ∀ E : Words q n → Words q n → ℂ,
      supportedOn S E → ∃ z : ℂ, ∀ i j : Words q t × Words q c,
        (∑ b, ∑ x, ∑ y, star (V (x,b) (e i)) * E x y * V (y,b) (e j)) =
          if i = j then z else 0

def claim_34 : Prop :=
  ∀ (q n k d c : ℕ) (U : Enc q n k c), validEncoding U d →
    0 < ((k:ℝ)-c)/n →
    ∃ V : Matrix (Words q n × Words q c) (Words q k) ℂ, catalyticCode d V

lemma catalyticWitness {q n k d c : ℕ} (U : Enc q n k c) (h : validEncoding U d)
    (rate : 0 < ((k:ℝ)-c)/n) : catalyticCode d (localPairs U) := by
  obtain ⟨pr,hpos,_,_,iso,hd⟩ := h
  have hlarge : (c:ℝ) < k := by
    have hp : (0:ℝ) < n := by exact_mod_cast hpos
    exact sub_pos.mp ((div_pos_iff_of_pos_right hp).mp rate)
  have hkc : c < k := by exact_mod_cast hlarge
  haveI : NeZero q := ⟨pr.ne_zero⟩
  let e : (Words q (k-c) × Words q c) ≃ Words q k :=
    Fintype.equivOfCardEq (by simp [Words, ← pow_add, Nat.sub_add_cancel hkc.le])
  refine ⟨k-c,by omega,by omega,e,localPairsIso U iso,?_⟩
  intro S hs E hE
  obtain ⟨z,_,hz⟩ := hd S hs E hE
  let a := qAmp (Words q c)
  refine ⟨(q:ℂ)^c*z*(star a*a),?_⟩
  intro i j
  have hn : (if i = j then (q:ℂ)^c*z*(star a*a) else 0) =
      (if e i = e j then (q:ℂ)^c*z else 0)*(star a*a) := by
    by_cases he : i = j <;> simp [he]
  rw [hn, ← hz]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => ?_
  simp only [a, localPairs, Matrix.of_apply, star_mul]
  ring

theorem prove_claim_34 : claim_34 := by
  intro q n k d c U h rate
  exact ⟨localPairs U,catalyticWitness U h rate⟩

-- R10/R14. Separate evidence for the same V. This identity returns the
-- complete catalyst along with the payload, including their correlations.
lemma jointRecovery {q n k c t r s : ℕ} (U : Enc q n k c)
    (N : Fin r → Matrix (Words q n) (Words q n) ℂ)
    (D : Fin s → Matrix (Words q k) (Words q n × Words q c) ℂ)
    (recover : ∀ ρ, krausApply D (krausApply (assistedNoise N c) (assistedState U ρ)) = ρ)
    (e : (Words q t × Words q c) ≃ Words q k)
    (ρ : Matrix (Words q t × Words q c) (Words q t × Words q c) ℂ) :
    (krausApply D (krausApply (assistedNoise N c)
      (localPairs U * ρ.submatrix e.symm e.symm * (localPairs U)ᴴ))).submatrix e e = ρ := by
  rw [localPairsAction,recover]
  ext i j
  simp


def qpSwap (F : Type) [Field F] {n : ℕ} (i j : Fin n) : QSpace F n →ₗ[F] QSpace F n where
  toFun x t := x (Equiv.swap i j t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma qpInj {F : Type} [Field F] (i j : Fin n) : Function.Injective (qpSwap F i j) := by
  intro x y h
  funext a
  simpa [qpSwap] using congrFun h (Equiv.swap i j a)

lemma qpPair {F : Type} [Field F] (x y : QSpace F n) (i j : Fin n) :
    (∑ t, qpSwap F i j y t * x t) =
    (∑ t, y t * x t) - (y i - y j) * (x i - x j) := by
  by_cases h : i = j
  · subst j; simp [qpSwap]
  have hs : (∑ t, (qpSwap F i j y t * x t - y t * x t)) =
      ∑ t ∈ ({i,j} : Finset (Fin n)), (qpSwap F i j y t * x t - y t * x t) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro t _ ht
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ht
    simp [qpSwap,Equiv.swap_apply_of_ne_of_ne ht.1 ht.2]
  rw [Finset.sum_sub_distrib,Finset.sum_pair h] at hs
  simp only [qpSwap,LinearMap.coe_mk,AddHom.coe_mk,Equiv.swap_apply_left,Equiv.swap_apply_right] at hs ⊢
  linear_combination hs

lemma qpCommon {F : Type} [Field F] (x y : QSpace F n)
    (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : ∃ i, x i = 0) (hy0 : ∃ i, y i = 0) :
    ∃ i j, x i ≠ x j ∧ y i ≠ y j := by
  obtain ⟨a,ha⟩ := hx0
  obtain ⟨b,hb⟩ := hy0
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  change x j ≠ 0 at hj
  by_contra! h
  have ha' : y j = y a := h j a (by rwa [ha])
  have e (i) : y i = y a := by
    by_cases hi : x i = x a
    · exact (h i j (by rw [hi,ha]; exact hj.symm)).trans ha'
    · exact h i a hi
  exact hy (funext fun i => (e i).trans ((e b).symm.trans hb))

lemma qpDim {F : Type} [Field F] {C D : QCode F n}
    (e : finrank F C = finrank F D) :
    finrank F ↥(C ⊓ qEuclid D) = finrank F ↥(D ⊓ qEuclid C) := by
  have hp : qEuclid (C ⊔ qEuclid D) = D ⊓ qEuclid C := by
    rw [inf_comm,←qDoubleEuclid D]
    rw [qDoubleEuclid (qEuclid D)]
    ext v
    constructor
    · intro h
      exact ⟨fun x hx => h x (Submodule.mem_sup_left hx),fun x hx => h x (Submodule.mem_sup_right hx)⟩
    · rintro ⟨h1,h2⟩ x hx
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
      simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib,h1 a ha,h2 b hb,add_zero]
  have h := qEuclidDim (C ⊔ qEuclid D)
  rw [hp] at h
  have := qEuclidDim D
  have := Submodule.finrank_sup_add_finrank_inf_eq C (qEuclid D)
  omega

def qpZero {F : Type} [Field F] (C : QCode F n) : Prop :=
  ∀ x ∈ C, ∃ i, x i = 0

lemma qpExists {F : Type} [Field F] {C : QCode F n} (hc : 0 < finrank F C) :
    ∃ x ∈ C, x ≠ 0 := by
  by_contra! h
  have : C = ⊥ := by
    apply le_bot_iff.mp
    exact fun x hx => (Submodule.mem_bot F).mpr (h x hx)
  rw [this,finrank_bot] at hc
  omega

lemma qpDrop {F : Type} [Field F] {C D : QCode F n}
    (e : finrank F C = finrank F D) (hd : qWeak D d) (zc : qpZero C) (zd : qpZero D)
    (ht : 0 < finrank F ↥(C ⊓ qEuclid D)) :
    ∃ B : QCode F n, finrank F C = finrank F B ∧ qWeak B d ∧ qpZero B ∧
      finrank F ↥(C ⊓ qEuclid B) + 1 = finrank F ↥(C ⊓ qEuclid D) := by
  obtain ⟨x,⟨hc,hx⟩,hn⟩ := qpExists ht
  obtain ⟨y,⟨hy,hc'⟩,hn'⟩ := qpExists (show 0 < finrank F ↥(D ⊓ qEuclid C) from qpDim e ▸ ht)
  obtain ⟨i,j,hi,hj⟩ := qpCommon x y hn hn' (zc x hc) (zd y hy)
  let T := qpSwap F i j
  let B := D.map T
  have hb : finrank F C = finrank F B := e.trans (D.equivMapOfInjective T (qpInj i j)).finrank_eq
  refine ⟨B,hb,?_,?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩ hnz
    refine (hd v hv (fun hv0 => hnz (by rw [hv0,map_zero]))).trans ?_
    apply Finset.card_le_card_of_injOn (Equiv.swap i j)
    · intro a ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      simpa [T,qpSwap] using (Finset.mem_filter.mp ha).2
    · exact (Equiv.swap i j).injective.injOn
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨a,ha⟩ := zd v hv
    exact ⟨Equiv.swap i j a, by simpa [T,qpSwap] using ha⟩
  let L : QSpace F n →ₗ[F] F := {
    toFun := fun v => v i - v j
    map_add' := fun a b => by simp; ring
    map_smul' := fun a v => by simp [mul_sub] }
  have hk (v : QSpace F n) : v ∈ LinearMap.ker L ↔ v i = v j := by
    simp [LinearMap.mem_ker,L,sub_eq_zero]
  let X := C ⊓ qEuclid D
  have eq : C ⊓ qEuclid B = X ⊓ LinearMap.ker L := by
    ext v
    constructor
    · rintro ⟨hv,hw⟩
      have hu := hw _ (show T y ∈ B from ⟨y,hy,rfl⟩)
      have h0 : (∑ t, y t * v t) = 0 := by
        simpa only [RingHom.id_apply,mul_comm] using hc' v hv
      change (∑ t, qpSwap F i j y t * v t) = 0 at hu
      rw [qpPair,h0,zero_sub,neg_eq_zero,mul_eq_zero] at hu
      have ev := hu.resolve_left (sub_ne_zero.mpr hj)
      refine ⟨⟨hv,?_⟩,(hk v).mpr (sub_eq_zero.mp ev)⟩
      intro w h
      have tt := hw _ (show T w ∈ B from ⟨w,h,rfl⟩)
      change (∑ t, qpSwap F i j w t * v t) = 0 at tt
      rw [qpPair,ev,mul_zero,sub_zero] at tt
      exact tt
    · rintro ⟨⟨hc0,hv⟩,hw⟩
      refine ⟨hc0,?_⟩
      rintro _ ⟨w,hw',rfl⟩
      change (∑ t, qpSwap F i j w t * v t) = 0
      rw [qpPair,(hk v).mp hw,sub_self,mul_zero,sub_zero]
      exact hv w hw'
  rw [eq]
  have strict : X ⊓ LinearMap.ker L < X :=
    lt_of_le_not_ge inf_le_left fun h => hi ((hk x).mp (h (show x ∈ X from ⟨hc,hx⟩)).2)
  have hp := Submodule.finrank_lt_finrank_of_lt strict
  have h1 := L.finrank_range_add_finrank_ker
  have h2 := Submodule.finrank_le (LinearMap.range L)
  have h3 := Submodule.finrank_le (X ⊔ LinearMap.ker L)
  rw [finrank_self] at h2
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq X (LinearMap.ker L)
  change finrank F ↥(X ⊓ LinearMap.ker L) + 1 = finrank F X
  omega

lemma qpReach {F : Type} [Field F] (C : QCode F n) (hc : qWeak C d) (zc : qpZero C)
    (m : ℕ) (hm : m ≤ finrank F ↥(C ⊓ qEuclid C)) :
    ∃ B : QCode F n, finrank F C = finrank F B ∧ qWeak B d ∧
      finrank F ↥(C ⊓ qEuclid B) = m := by
  suffices a : ∀ t : ℕ, ∀ D : QCode F n, finrank F C = finrank F D → qWeak D d → qpZero D →
      finrank F ↥(C ⊓ qEuclid D) = m+t →
      ∃ B : QCode F n, finrank F C = finrank F B ∧ qWeak B d ∧ finrank F ↥(C ⊓ qEuclid B) = m from
    a (finrank F ↥(C ⊓ qEuclid C) - m) C rfl hc zc (by omega)
  intro t
  induction t with
  | zero => exact fun D e hd _ h => ⟨D,e,hd,h⟩
  | succ t ih =>
    intro D e hd zd h
    obtain ⟨B,eb,hb,zb,he⟩ := qpDrop e hd zc zd (by omega)
    exact ih B eb hb zb (by omega)

lemma qpPad {F : Type} [Field F] {C : QCode F n}
    (hc : qLinear C k d) {u : ℕ} (hu : 0 < u) :
    let D := C.map (qPad F n u)
    qWeak D d ∧ qpZero D ∧ finrank F D = k ∧
    finrank F ↥(D ⊓ qEuclid D) = finrank F ↥(C ⊓ qEuclid C) := by
  intro D
  let E := qPad F n u
  have hi : Function.Injective E := by
    intro x y h
    funext i
    exact (qPadL x u i).symm.trans ((congrFun h _).trans (qPadL y u i))
  refine ⟨qPadWeak hc.2.2.2.2.1 u,?_,(C.equivMapOfInjective E hi).finrank_eq.symm.trans hc.2.2.2.1,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨_,qPadR x (⟨0,hu⟩ : Fin u)⟩
  · have hx : D ⊓ qEuclid D = (C ⊓ qEuclid C).map E := by
      ext v
      constructor
      · rintro ⟨⟨x,hx,rfl⟩,hy⟩
        exact ⟨x,⟨hx,(qPadCheck C u x).mp hy⟩,rfl⟩
      · rintro ⟨x,⟨hx,hy⟩,rfl⟩
        exact ⟨⟨x,hx,rfl⟩,(qPadCheck C u x).mpr hy⟩
    rw [hx]
    exact ((C ⊓ qEuclid C).equivMapOfInjective E hi).finrank_eq.symm

def qpSymmetric (F : Type) [Field F] [Fintype F] (n : ℕ) (K : ℤ) (d : ℕ) : Prop :=
  ∃ r : ℕ, ∃ H : QMat F r n,
    H.rank = r ∧ qRows H ≤ LinearMap.ker H.mulVecLin ∧
    qLinear (LinearMap.ker H.mulVecLin) (n-r) d ∧
    K = (n:ℤ) - 2*r ∧ qEA (Fintype.card F) n K d 0

def claim_11 : Prop :=
  ∀ (q n k d : ℕ) (F : Type) [Field F] [Fintype F],
    alphabet F q → 0 < k → k ≤ n → 0 < d →
    (qpSymmetric F n (2*(k:ℤ)-n) d ↔ ∃ C : QCode F n, qLinear C k d ∧ qEuclid C ≤ C) ∧
    (qpSymmetric F n (2*(k:ℤ)-n) d → qRemark q n k d)

lemma qpOnce {F : Type} [Field F] [Fintype F] {C : QCode F n}
    (hc : qLinear C k d) (hl : qEuclid C ≤ C) (lo : 0 < c) (hi : c ≤ n-k+1) :
    qEA (Fintype.card F) (n+1) (2*(k:ℤ)-n-1+c) d c := by
  let A := C.map (qPad F n 1)
  obtain ⟨hw,hz,hk,hm⟩ := qpPad hc (show 0 < 1 by decide)
  rw [inf_eq_right.mpr hl] at hm
  have hf := qEuclidDim C
  rw [hc.2.2.2.1] at hf
  let r := n-k+1-c
  have hh : r ≤ finrank F ↥(A ⊓ qEuclid A) := by
    dsimp [A,r]
    rw [hm]
    omega
  obtain ⟨B,hb,hB,he⟩ := qpReach A hw hz r hh
  have ha : finrank F A = k := hk
  have h := qCssEA hc.2.2.1 (show qWeak A d from hw) hB
  rw [he,← hb,ha] at h
  dsimp [r] at h
  convert h using 1 <;> omega

theorem prove_claim_10 : claim_10 := by
  intro F _ _ n k d c C h l lo hi _ _
  exact ⟨d,Or.inl rfl,qpOnce h l lo hi⟩

lemma qpBase {F : Type} [Field F] [Fintype F] {C : QCode F n}
    (hc : qLinear C k d) (hl : qEuclid C ≤ C) (c : ℕ) :
    qEA (Fintype.card F) (n+c) (2*(k:ℤ)-n) d c := by
  have hw : qWeak C d := hc.2.2.2.2.1
  have hf := qEuclidDim C
  rw [hc.2.2.2.1] at hf
  by_cases h : c = 0
  · subst c
    have h' := qCssEA hc.2.2.1 hw hw
    rw [inf_eq_right.mpr hl,hc.2.2.2.1] at h'
    convert h' using 1 <;> omega
  obtain ⟨hu,_,hk,hm⟩ := qpPad hc (Nat.pos_of_ne_zero h)
  rw [inf_eq_right.mpr hl] at hm
  have h' := qCssEA hc.2.2.1 hu hu
  rw [hk,hm] at h'
  convert h' using 1 <;> omega

theorem prove_claim_11 : claim_11 := by
  intro q n k d F _ _ hq hk hkn hd
  have e : qpSymmetric F n (2*(k:ℤ)-n) d ↔
      ∃ C : QCode F n, qLinear C k d ∧ qEuclid C ≤ C := by
    constructor
    · rintro ⟨r,H,_,hle,hc,he,_⟩
      rw [show n-r=k by omega] at hc
      refine ⟨_,hc,?_⟩
      have h0 : qEuclid (qRows H) = LinearMap.ker H.mulVecLin := qDualRows (RingHom.id F) H
      rw [←h0,qDoubleEuclid]
      exact hle.trans h0.ge
    · rintro ⟨C,hc,hl⟩
      obtain ⟨H,hH⟩ := qRowsBasis (qEuclid C)
      have h0 : qEuclid (qRows H) = LinearMap.ker H.mulVecLin := qDualRows (RingHom.id F) H
      rw [hH,qDoubleEuclid] at h0
      have hf := qEuclidDim C
      rw [hc.2.2.2.1] at hf
      refine ⟨_,H,?_,?_,?_,by omega,?_⟩
      · rw [←qRowDim,hH]
      · rw [hH,←h0]
        exact hl
      · rw [←h0,show n - finrank F (qEuclid C) = k by omega]
        exact hc
      · simpa using qpBase hc hl 0
  refine ⟨e,?_⟩
  intro h
  obtain ⟨C,hc,hl⟩ := e.mp h
  rw [← hq.2]
  exact ⟨fun c _ => ⟨d,le_rfl,qpBase hc hl c⟩,fun c lo hi => ⟨d,le_rfl,qpOnce hc hl lo hi⟩⟩

lemma qpAnyPad {F : Type} [Field F] [Fintype F] {C : QCode F n} (hc : qLinear C k d)
    (u : ℕ) (hu : 0 < u ∨ k = n) :
    qCan (Fintype.card F) (n+u) k d (n+u-k) := by
  by_cases hp : 0 < u
  · obtain ⟨hw,hz,hk,_⟩ := qpPad hc hp
    obtain ⟨B,hb,hB,he⟩ := qpReach _ hw hz 0 (Nat.zero_le _)
    have hh := qEuclidDim B
    rw [←hb,hk] at hh
    have h := qBuildCSS hc.2.2.1 hw hB
    rw [he,hk,show finrank F (qEuclid B) = n+u-k by omega] at h
    exact h
  obtain rfl : u = 0 := by omega
  have he := qEuclidDim C
  rw [hc.2.2.2.1] at he
  have hz := Submodule.finrank_mono (show C ⊓ qEuclid C ≤ qEuclid C from inf_le_right)
  have hw : qWeak C d := hc.2.2.2.2.1
  have h := qBuildCSS hc.2.2.1 hw hw
  rw [hc.2.2.2.1,show finrank F ↥(C ⊓ qEuclid C) = 0 by omega] at h
  convert h using 1 <;> omega

theorem prove_claim_25 : claim_25 := by
  intro F _ _ n k d C hc s hs
  have hn := hc.2.1
  have hd := hc.2.2.1
  refine ⟨d,le_rfl,?_,?_⟩
  · rcases hs with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|rfl <;> omega
  have e := qpAnyPad hc ((s-1)*(n-k)) (by
    rcases hs with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|rfl <;> omega)
  rcases hs with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|rfl <;> convert e using 1 <;> omega

theorem refute_claim_13 : ¬ claim_13 := by
  intro h
  let F := GaloisField 3 2
  let _ : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = 3^2 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 2 (by decide)
  have hp : IsPrimePow 3 := (by decide : Nat.Prime 3).isPrimePow
  have h3 : (3:F) = 0 := by simpa using CharP.cast_eq_zero F 3
  have h1 : (1:F) ≠ -1 := by
    intro ht
    have ha : (1:F) + 1 = 0 := eq_neg_iff_add_eq_zero.mp ht
    apply one_ne_zero (α:=F)
    calc
      (1:F) = 3 - (1 + 1) := by ring
      _ = 0 := by rw [ha,h3,sub_zero]
  let γ : Fin 3 → F := fun _ => 1
  let w : Fin 3 → F := ![0,1,-1]
  have hn : nodes γ w := by
    refine ⟨fun _ => one_ne_zero, ?_⟩
    intro i j he
    fin_cases i <;> fin_cases j <;> simp [w,h1,Ne.symm h1] at he ⊢
  let C := grs 2 γ w
  have hγ : γ ∈ C := by
    refine Submodule.subset_span ⟨(0:Fin 2),?_⟩
    funext j
    simp [vand]
  have hw : w ∈ C := by
    refine Submodule.subset_span ⟨(1:Fin 2),?_⟩
    funext j
    simp [vand,γ]
  have hd : dual 3 C ≤ C := by
    intro v hv
    have he : ∑ i, v i * γ i ^ 3 = 0 := hv γ hγ
    simp [γ,Fin.sum_univ_succ] at he
    have hlast : v 2 = v 0 + (v 1 - v 0) * (-1) := by
      calc
        v 2 = v 0 + (v 1 - v 0)*(-1) + (v 0 + (v 1 + v 2)) - 3*v 0 := by ring
        _ = _ := by rw [he,h3,zero_mul,add_zero,sub_zero]
    have hv' : v = v 0 • γ + (v 1 - v 0) • w := by
      funext i
      fin_cases i <;> simp [γ,w,hlast]
    rw [hv']
    exact C.add_mem (C.smul_mem _ hγ) (C.smul_mem _ hw)
  have hC : linear C 2 2 := by
    have h0 : w ≠ 0 := fun he => one_ne_zero (α:=F) (congrFun he 1)
    have ht : wt w = 2 := by
      have hs : Finset.univ.filter (fun i => w i ≠ 0) = {1,2} := by
        ext i
        fin_cases i <;> simp [w]
      unfold wt
      rw [hs]
      decide
    refine ⟨⟨by decide,by decide,(qVandDim hn (by decide : 2 ≤ 3)).1⟩,
      by decide, ⟨w,hw,h0,ht⟩,?_⟩
    rintro z ⟨v,hv,hv0,rfl⟩
    exact qGRSbound hn (by decide : 2 ≤ 3) v hv hv0
  obtain ⟨β,v,_,_,hβ⟩ := h 3 3 2 F hp (by decide) ⟨hp.pow (by decide),hc⟩
    (by decide) (by decide) γ w hn hC hd
  let x := fun j => β j * v j ^ (3-2)
  let t := -(∑ j, x j * x j ^ 3)
  have hex : ∃ z : F, z ≠ 0 ∧ z^(3+1) ≠ t := by
    by_cases ht : (1:F) = t
    · obtain ⟨a,ha,_,hord⟩ := primitiveUnit F 8 hc
      refine ⟨a,ha,?_⟩
      rw [← ht]
      exact fun hpow => (show ¬ 8 ∣ 4 by decide) (hord _ hpow)
    · exact ⟨1,one_ne_zero,by simpa using ht⟩
  obtain ⟨z,hz,hnz⟩ := hex
  have wrong := (hβ z hz hnz).2.2.2.2
  unfold singletonEq at wrong
  norm_num at wrong

end Audit.A3104
