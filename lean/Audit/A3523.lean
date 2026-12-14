import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3523

/-- 分级代数的分量族：内部直和、乘法相容、单位元在恒等分量。 -/
def IsGradedDecomp {F G A : Type*} [Field F] [Group G] [DecidableEq G] [Ring A] [Algebra F A]
    (S : G → Submodule F A) : Prop :=
  DirectSum.IsInternal S ∧
    (∀ g h : G, ∀ x ∈ S g, ∀ y ∈ S h, x * y ∈ S (g * h)) ∧
    (1 : A) ∈ S 1

/-- 分级理想：双边理想且由各分量交生成的齐次部分生成。 -/
def IsGradedIdeal {F G A : Type*} [Field F] [Group G] [Ring A] [Algebra F A]
    (S : G → Submodule F A) (I : Submodule F A) : Prop :=
  (∀ a : A, ∀ x ∈ I, a * x ∈ I ∧ x * a ∈ I) ∧ I = ⨆ g, (I ⊓ S g)

/-- 分级单代数：非零且无非平凡分级理想。 -/
def IsGradedSimple {F G A : Type*} [Field F] [Group G] [Ring A] [Algebra F A]
    (S : G → Submodule F A) : Prop :=
  (∃ x : A, x ≠ 0) ∧
    ∀ I : Submodule F A, IsGradedIdeal S I → I = ⊥ ∨ I = ⊤

/-- 多重线性多项式的求值：系数按置换排列的单项式之和，变量按 Fin N 顺序乘积。 -/
def evalPoly {F A : Type*} [Field F] [Ring A] [Algebra F A] {N : ℕ}
    (c : Equiv.Perm (Fin N) → F) (a : Fin N → A) : A :=
  ∑ π : Equiv.Perm (Fin N), c π • ((List.finRange N).map (fun k => a (π k))).prod

/-- 满足给定分级型 (deg) 的恒等式子空间。 -/
def idSub {F G A : Type*} [Field F] [Group G] [Ring A] [Algebra F A] {N : ℕ}
    (S : G → Submodule F A) (deg : Fin N → G) :
    Submodule F (Equiv.Perm (Fin N) → F) where
  carrier := {c | ∀ a : Fin N → A, (∀ k, a k ∈ S (deg k)) → evalPoly c a = 0}
  add_mem' := by
    intro c d hc hd a ha
    have h1 := hc a ha
    have h2 := hd a ha
    simp only [evalPoly] at h1 h2 ⊢
    simp [Pi.add_apply, add_smul, Finset.sum_add_distrib, h1, h2]
  zero_mem' := by
    intro a ha
    simp [evalPoly]
  smul_mem' := by
    intro s c hc a ha
    have h1 := hc a ha
    simp only [evalPoly] at h1 ⊢
    simp [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, h1]

/-- 固定分级型 (deg) 的余维数：商空间的维数。 -/
noncomputable def codimPattern {F G A : Type*} [Field F] [Group G] [Ring A] [Algebra F A] {N : ℕ}
    (S : G → Submodule F A) (deg : Fin N → G) : ℕ :=
  Module.finrank F ((Equiv.Perm (Fin N) → F) ⧸ idSub S deg)

/-- G-余维数：对全部赋值型 deg 求和。 -/
noncomputable def codimG {F G A : Type*} [Field F] [Group G] [Fintype G] [Ring A] [Algebra F A]
    (S : G → Submodule F A) (n : ℕ) : ℕ :=
  ∑ deg : Fin n → G, codimPattern S deg

/-- 系数层面的交错性：在交错集内左乘对换变号。 -/
def altCoeff {F : Type*} [Field F] {N : ℕ}
    (c : Equiv.Perm (Fin N) → F) (T : Finset (Fin N)) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, ∀ π : Equiv.Perm (Fin N), c (Equiv.swap i j * π) = -c π

/-- 求值层面的交错性：交换交错集内两个变量的赋值变号。 -/
def altEval {F G : Type*} [Field F] [Group G] (A : Type*) [Ring A] [Algebra F A] {N : ℕ}
    (c : Equiv.Perm (Fin N) → F) (deg : Fin N → G) (copy : Fin N → ℕ)
    (isY : Fin N → Bool) : Prop :=
  ∀ (g : G) (j : ℕ) (k1 k2 : Fin N),
    deg k1 = g → deg k2 = g → copy k1 = j → copy k2 = j →
    isY k1 = false → isY k2 = false → k1 ≠ k2 →
    ∀ a : Fin N → A, evalPoly c (fun k => a (Equiv.swap k1 k2 k)) = -evalPoly c a

/-- 呈现模型的分级：基元 (h,i,j) 的次数为 g_i^{-1} h g_j。 -/
def modelDeg {G : Type*} [Group G] {H : Subgroup G} {r : ℕ}
    (gs : Fin r → G) (h : H) (i j : Fin r) : G :=
  (gs i)⁻¹ * (h : G) * (gs j)

/-- 呈现模型中次数为 γ 的分量：相应基元的张成。 -/
def modelComp {F G : Type*} [Field F] [Group G] [DecidableEq G] {H : Subgroup G} {r : ℕ}
    (gs : Fin r → G) (γ : G) : Submodule F (H × Fin r × Fin r → F) :=
  Submodule.span F
    {f | ∃ (h : H) (i j : Fin r), modelDeg gs h i j = γ ∧ f = Pi.single (h, i, j) 1}

/-- 扭曲群代数与矩阵相容的模型乘法（坐标公式）。 -/
noncomputable def modelMul {F G : Type*} [Field F] [Group G] [DecidableEq G] [Fintype G]
    {H : Subgroup G} {r : ℕ} (α : H → H → Fˣ)
    (f g : H × Fin r × Fin r → F) : H × Fin r × Fin r → F := by
  classical
  exact fun t => ∑ h1 : H, ∑ h2 : H, ∑ k : Fin r,
    if h1 * h2 = t.1 then (α h1 h2 : F) * f (h1, t.2.1, k) * g (h2, k, t.2.2) else 0

/-- 呈现：线性同构保持乘法（模型乘法）、保持分级、α 为二上循环。 -/
def HasPresentation {F G A : Type*} [Field F] [Group G] [DecidableEq G] [Fintype G]
    [Ring A] [Algebra F A] {H : Subgroup G} {r : ℕ}
    (S : G → Submodule F A) (α : H → H → Fˣ) (gs : Fin r → G)
    (e : A ≃ₗ[F] (H × Fin r × Fin r → F)) : Prop :=
  (∀ x y : A, e (x * y) = modelMul α (e x) (e y)) ∧
    (∀ γ : G, ∀ x : A, x ∈ S γ ↔ e x ∈ modelComp gs γ) ∧
    (∀ a b c : H, α a b * α (a * b) c = α b c * α a (b * c))

/-- 多重交错结论在固定呈现下的一阶形式。 -/
def MultiAltConcl {F G A : Type*} [Field F] [Group G] [DecidableEq G] [Fintype G]
    [Ring A] [Algebra F A] [FiniteDimensional F A] {H : Subgroup G} {r : ℕ}
    (S : G → Submodule F A)
    (e : A ≃ₗ[F] (H × Fin r × Fin r → F)) (t Yb : ℕ) : Prop :=
    ∃ tg : G → ℕ, (∀ g, 2 * t ≤ tg g ∧ tg g ≤ 2 * t * Fintype.card G) ∧
      ∃ (N : ℕ) (deg : Fin N → G) (copy : Fin N → ℕ) (isY : Fin N → Bool)
        (c : Equiv.Perm (Fin N) → F),
        (Finset.univ.filter fun k => isY k).card ≤ Yb ∧
          (∀ g, ∀ j, j < tg g →
            (Finset.univ.filter
              (fun k => isY k = false ∧ deg k = g ∧ copy k = j)).card =
              Module.finrank F (S g)) ∧
          altEval A c deg copy isY ∧
          (∃ (i j : Fin r) (a : Fin N → A), (∀ k, a k ∈ S (deg k)) ∧
            evalPoly c a = e.symm (Pi.single (1, i, j) 1))

/-- 循环子群情形的充分构造（命题1.3 前件）在一阶形式下。 -/
def CyclicConcl {F G A : Type*} [Field F] [Group G] [DecidableEq G] [Fintype G]
    [Ring A] [Algebra F A] [FiniteDimensional F A] {H : Subgroup G} {r : ℕ}
    (S : G → Submodule F A)
    (e : A ≃ₗ[F] (H × Fin r × Fin r → F)) (ifirst jlast : Fin r) (g : G) (t : ℕ) : Prop :=
    ∃ (N : ℕ) (deg : Fin N → G) (copy : Fin N → ℕ) (isY : Fin N → Bool)
      (c : Equiv.Perm (Fin N) → F),
      (Finset.univ.filter fun k => isY k).card + 1 ≤ r ∧
        (∀ j, j < orderOf g → ∀ i, i < 2 * t →
          (Finset.univ.filter
            (fun k => isY k = false ∧ deg k = g ^ j ∧ copy k = i)).card =
            Module.finrank F (S (g ^ j))) ∧
        altEval A c deg copy isY ∧
        (∃ (l : ℕ) (_hl : l < orderOf g) (h : H) (_ : (h : G) = g ^ l) (a : Fin N → A),
          (∀ k, a k ∈ S (deg k)) ∧
            evalPoly c a = e.symm (Pi.single (h, ifirst, jlast) 1))

/-- 权重：与该子空间在某分量相交非零的次数集合。 -/
def weightSet {F G A : Type*} [Field F] [Group G] [Ring A] [Algebra F A]
    (S : G → Submodule F A) (D : Submodule F A) : Set G :=
  {γ | ∃ x ∈ D, x ∈ S γ ∧ x ≠ 0}

/-- 等价关系（页分解用）：经 H 的元素把 g_i^{-1} H g_j 与 S 相交非空。 -/
def RelSim {G : Type*} [Group G] {r : ℕ}
    (H S : Subgroup G) (τ : Fin r → G) (i j : Fin r) : Prop :=
  ∃ h : G, h ∈ H ∧ (τ i)⁻¹ * h * (τ j) ∈ S

/-- Grassmann 单项式乘积的符号：交换奇偶性由逆序对计数决定。 -/
def envSign (F : Type*) [Field F] (S T : Finset ℕ) : F :=
  if Even (Finset.card (Finset.filter (fun p : ℕ × ℕ => p.2 < p.1) (S ×ˢ T)))
    then 1 else -1

/-- Grassmann 包络元素的乘法（有限支坐标上的符号卷积）。 -/
noncomputable def envMul (F : Type*) [Field F] {B : Type*} [Ring B] [Algebra F B]
    (x y : Finset ℕ →₀ B) : Finset ℕ →₀ B :=
  x.sum fun S xS => y.sum fun T yT =>
    if Disjoint S T then Finsupp.single (S ∪ T) (envSign F S T • (xS * yT)) else 0

/-- 包络中的多重线性多项式求值。 -/
noncomputable def evalEnvPoly {F B : Type*} [Field F] [Ring B] [Algebra F B] {N : ℕ}
    (c : Equiv.Perm (Fin N) → F) (a : Fin N → (Finset ℕ →₀ B)) :
    Finset ℕ →₀ B :=
  ∑ π : Equiv.Perm (Fin N),
    c π • ((List.finRange N).map (fun k => a (π k))).foldr (envMul F) (Finsupp.single ∅ 1)

/-- 包络恒等式子空间：赋值落在相应 (G×Z2) 分量者。 -/
noncomputable def idEnvSub {F G B : Type*} [Field F] [Group G] [Ring B] [Algebra F B] {N : ℕ}
    (B2 : G × Multiplicative (ZMod 2) → Submodule F B) (deg : Fin N → G) :
    Submodule F (Equiv.Perm (Fin N) → F) where
  carrier := {c | ∀ a : Fin N → (Finset ℕ →₀ B),
    (∀ k S, a k S ∈ B2 (deg k, Multiplicative.ofAdd ((S.card : ZMod 2)))) →
      evalEnvPoly c a = 0}
  add_mem' := by
    intro c d hc hd a ha
    have h1 := hc a ha
    have h2 := hd a ha
    simp only [evalEnvPoly] at h1 h2 ⊢
    simp [Pi.add_apply, add_smul, Finset.sum_add_distrib, h1, h2]
  zero_mem' := by
    intro a ha
    simp [evalEnvPoly]
  smul_mem' := by
    intro s c hc a ha
    have h1 := hc a ha
    simp only [evalEnvPoly] at h1 ⊢
    simp [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, h1]

/-- 包络余维数（固定赋值型）。 -/
noncomputable def codimEnvPattern {F G B : Type*} [Field F] [Group G] [Ring B] [Algebra F B] {N : ℕ}
    (B2 : G × Multiplicative (ZMod 2) → Submodule F B) (deg : Fin N → G) : ℕ :=
  Module.finrank F ((Equiv.Perm (Fin N) → F) ⧸ idEnvSub B2 deg)

/-- 包络的 G-余维数。 -/
noncomputable def codimEnv {F G B : Type*} [Field F] [Group G] [Fintype G] [Ring B] [Algebra F B]
    (B2 : G × Multiplicative (ZMod 2) → Submodule F B) (n : ℕ) : ℕ :=
  ∑ deg : Fin n → G, codimEnvPattern B2 deg

/-- 可容许链的乘积极非零。 -/
def admProdNe {F B : Type*} [Field F] [Ring B] [Algebra F B] {k : ℕ}
    (Bs : Fin k → Submodule F B) (J : Submodule F B) {h : ℕ}
    (idx : Fin h → Fin k) : Prop :=
  Function.Injective idx ∧
    ∃ (x : Fin h → B) (y : Fin h → B), (∀ a, x a ∈ Bs (idx a)) ∧ (∀ a, y a ∈ J) ∧
      (((List.finRange h).flatMap fun a => [x a, y a]).take (2 * h - 1)).prod ≠ 0

/-- p(B)：全部可容许子代数维数的最大值。 -/
noncomputable def pInv {F B : Type*} [Field F] [Ring B] [Algebra F B] {k : ℕ}
    (Bs : Fin k → Submodule F B) (J : Submodule F B) : ℕ := by
  classical
  exact (Finset.univ.filter
    (fun q : Σ h : Fin (k + 1), Fin h.val → Fin k =>
      0 < q.1.val ∧ admProdNe Bs J q.2)).sup
    (fun q => Module.finrank F ↥(⨆ a : Fin q.1.val, Bs (q.2 a)))

/-- 块子代数：块内基元在循环子群方向的张成（命题1.5 用）。 -/
def blockSpan {F G A : Type*} [Field F] [Group G] [DecidableEq G] [Ring A] [Algebra F A]
    {H : Subgroup G} {r : ℕ} (e : A ≃ₗ[F] (H × Fin r × Fin r → F)) (gs : Fin r → G)
    (g : G) (block : Finset (Fin r)) : Submodule F A :=
  Submodule.span F {x | ∃ (h : H) (u v : Fin r), u ∈ block ∧ v ∈ block ∧
    (∃ a : ℕ, modelDeg gs h u v = g ^ a) ∧ x = e.symm (Pi.single (h, u, v) 1)}

/-- 页：块内次数恰为 γ 的基元张成。 -/
def pageSpan {F G A : Type*} [Field F] [Group G] [DecidableEq G] [Ring A] [Algebra F A]
    {H : Subgroup G} {r : ℕ} (e : A ≃ₗ[F] (H × Fin r × Fin r → F)) (gs : Fin r → G)
    (block : Finset (Fin r)) (γ : G) : Submodule F A :=
  Submodule.span F {x | ∃ (h : H) (u v : Fin r), u ∈ block ∧ v ∈ block ∧
    modelDeg gs h u v = γ ∧ x = e.symm (Pi.single (h, u, v) 1)}



/-- Theorem 1.1（主叙述）：有限维分级单代数的 Bahturin-Sehgal-Zaicev 呈现。 -/
def claim_1 : Prop :=
  ∀ (F G A : Type*) [Field F] [CharZero F] [IsAlgClosed F] [Group G] [Fintype G]
    [DecidableEq G] [Ring A] [Algebra F A] [FiniteDimensional F A] [Nontrivial A]
    (S : G → Submodule F A), IsGradedDecomp S → IsGradedSimple S →
    ∃ (H : Subgroup G) (α : H → H → Fˣ) (r : ℕ) (gs : Fin r → G)
      (e : A ≃ₗ[F] (H × Fin r × Fin r → F)), HasPresentation S α gs e

/-- Theorem 1.1（特别句，照印刷版）：所有 1⊗e_{i,j} 都是次数 e 的齐次元。 -/
def claim_2 : Prop :=
  ∀ (F G : Type) [Field F] [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) (r : ℕ) (gs : Fin r → G) (i j : Fin r),
    Pi.single ((1 : H), i, j) (1 : F) ∈ modelComp (H := H) gs (1 : G)

theorem refute_claim_2 : ¬claim_2 := by
  intro h
  have hm := h ℚ (Multiplicative (ZMod 2)) ⊥ 2
    (fun i => Multiplicative.ofAdd (i.val : ZMod 2)) 0 1
  have hle : modelComp (fun i : Fin 2 => Multiplicative.ofAdd (i.val : ZMod 2))
        (1 : Multiplicative (ZMod 2)) ≤
      LinearMap.ker (LinearMap.proj (R := ℚ)
        (φ := fun _ : (⊥ : Subgroup (Multiplicative (ZMod 2))) × Fin 2 × Fin 2 => ℚ)
        (1, 0, 1)) := by
    rw [modelComp, Submodule.span_le]
    intro f hf
    obtain ⟨hh, i, j, hdeg, rfl⟩ := hf
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply, Pi.single_eq_of_ne]
    intro heq
    have hi : i = 0 := (congrArg (fun x => x.2.1) heq).symm
    have hj : j = 1 := (congrArg (fun x => x.2.2) heq).symm
    have hh1 : (hh : Multiplicative (ZMod 2)) = 1 := by
      have hmem := hh.2
      rwa [Subgroup.mem_bot] at hmem
    rw [hi, hj] at hdeg
    simp [modelDeg, hh1] at hdeg
  have hker := hle hm
  rw [LinearMap.mem_ker, LinearMap.proj_apply, Pi.single_eq_same] at hker
  norm_num at hker

/-- Theorem 1.2：多重交错分级多项式的构造（主构造定理）。 -/
def claim_3 : Prop :=
  ∀ (F G A : Type*) [Field F] [CharZero F] [IsAlgClosed F] [Group G] [Fintype G]
    [DecidableEq G] [Ring A] [Algebra F A] [FiniteDimensional F A] [Nontrivial A]
    (S : G → Submodule F A), IsGradedDecomp S → IsGradedSimple S →
    ∃ (Yb : ℕ) (H : Subgroup G) (α : H → H → Fˣ) (r : ℕ) (gs : Fin r → G)
      (e : A ≃ₗ[F] (H × Fin r × Fin r → F)), HasPresentation S α gs e ∧
      ∀ t : ℕ, 1 ≤ t → MultiAltConcl S e t Yb

/-- Proposition 1.3：只须对循环子群构造（归约命题）。 -/
def claim_4 : Prop :=
  ∀ (F G A : Type*) [Field F] [CharZero F] [IsAlgClosed F] [Group G] [Fintype G]
    [DecidableEq G] [Ring A] [Algebra F A] [FiniteDimensional F A] [Nontrivial A]
    (S : G → Submodule F A), IsGradedDecomp S → IsGradedSimple S →
    ∀ (H : Subgroup G) (α : H → H → Fˣ) (r : ℕ) (gs : Fin r → G)
      (e : A ≃ₗ[F] (H × Fin r × Fin r → F)), HasPresentation S α gs e →
    ((∀ (ifirst jlast : Fin r), ifirst.val = 0 → jlast.val + 1 = r →
        ∀ (g : G) (t : ℕ), 1 ≤ t → CyclicConcl S e ifirst jlast g t) →
      ∃ Yb : ℕ, ∀ t : ℕ, 1 ≤ t → MultiAltConcl S e t Yb)

/-- Proposition 1.5：A_S 的简单块与页分解。 -/
def claim_5 : Prop :=
  ∀ (F G A : Type*) [Field F] [CharZero F] [IsAlgClosed F] [Group G] [Fintype G]
    [DecidableEq G] [Ring A] [Algebra F A] [FiniteDimensional F A] [Nontrivial A]
    (S : G → Submodule F A), IsGradedDecomp S →
    ∀ (H : Subgroup G) (α : H → H → Fˣ) (r : ℕ) (gs : Fin r → G)
      (e : A ≃ₗ[F] (H × Fin r × Fin r → F)), HasPresentation S α gs e →
    ∀ g : G,
    ∃ (l : ℕ) (block : Fin l → Finset (Fin r)),
      (∀ i, (block i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (block i) (block j)) ∧
      Finset.univ.biUnion block = Finset.univ ∧
      (∑ i, (block i).card) = r ∧
      (∀ i j, i ≠ j → Disjoint (blockSpan e gs g (block i)) (blockSpan e gs g (block j))) ∧
      (⨆ i, blockSpan e gs g (block i)) = ⨆ j : Fin (orderOf g), S (g ^ j.val) ∧
      (∀ i, ∃ rep ∈ block i, (∀ u, u ∈ block i ↔ RelSim H (Subgroup.zpowers g) gs rep u) ∧
        ∃ (C : Subgroup G),
          C = Subgroup.map (MulAut.conj (gs rep)⁻¹) H ⊓ Subgroup.zpowers g ∧
          ∃ (w : Fin (block i).card → G)
            (e2 : ↥(blockSpan e gs g (block i)) ≃ₗ[F]
              (C × Fin (block i).card × Fin (block i).card → F)),
            (∀ (x y : ↥(blockSpan e gs g (block i)))
              (hxy : (x : A) * (y : A) ∈ blockSpan e gs g (block i)),
              e2 ⟨(x : A) * (y : A), hxy⟩ =
                modelMul (fun _ _ => 1) (e2 x) (e2 y)) ∧
            (∀ (γ : G) (x : ↥(blockSpan e gs g (block i))),
              (x : A) ∈ S γ ↔ e2 x ∈ modelComp w γ)) ∧
      (∀ i, (blockSpan e gs g (block i)) =
        ⨆ γ : ↥(Subgroup.zpowers g), pageSpan e gs (block i) (γ : G)) ∧
      (∀ i, ∀ γ δ : ↥(Subgroup.zpowers g), γ ≠ δ →
        weightSet S (pageSpan e gs (block i) (γ : G)) ∩
          weightSet S (pageSpan e gs (block i) (δ : G)) = ∅)

/-- Lemma 1.7：同一类内交集的基数相等且互为余集陪集。 -/
def claim_6 : Prop :=
  ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (H S : Subgroup G) [IsCyclic ↥S]
    (r : ℕ) (τ : Fin r → G) (k0 i j : Fin r),
    RelSim H S τ i k0 → RelSim H S τ j k0 →
    Nat.card {x : G // x ∈ S ∧ ∃ h : G, h ∈ H ∧ x = (τ i)⁻¹ * h * (τ j)} =
      Nat.card {x : G // x ∈ S ∧ ∃ h : G, h ∈ H ∧ x = (τ k0)⁻¹ * h * (τ k0)} ∧
    ∃ s0 : G, s0 ∈ S ∧ (∃ h : G, h ∈ H ∧ s0 = (τ i)⁻¹ * h * (τ j)) ∧
      ∀ x : G, (x ∈ S ∧ ∃ h : G, h ∈ H ∧ x = (τ i)⁻¹ * h * (τ j)) ↔
        ∃ u : G, (u ∈ S ∧ ∃ h : G, h ∈ H ∧ u = (τ k0)⁻¹ * h * (τ k0)) ∧ x = u * s0

/-- Theorem 2.2：余维数的多项式乘指数双边估计。 -/
def claim_7 : Prop :=
  ∀ (F G B : Type*) [Field F] [CharZero F] [IsAlgClosed F] [Group G] [Fintype G]
    [DecidableEq G] [Ring B] [Algebra F B] [FiniteDimensional F B] [Nontrivial B]
    (B2 : G × Multiplicative (ZMod 2) → Submodule F B), IsGradedDecomp B2 →
    ∀ (k : ℕ) (Bs : Fin k → Submodule F B) (J : Submodule F B),
      DirectSum.IsInternal
        (fun o : Option (Fin k) => match o with | none => J | some i => Bs i) →
      (∀ i, Bs i ≠ ⊥ ∧ (∀ x ∈ Bs i, ∀ y ∈ Bs i, x * y ∈ Bs i) ∧
        ∀ I : Submodule F B, I ≤ Bs i →
          (∀ a ∈ Bs i, ∀ x ∈ I, a * x ∈ I ∧ x * a ∈ I) →
          I = ⨆ γ, (I ⊓ B2 γ) → I = ⊥ ∨ I = Bs i) →
      (∀ a : B, ∀ x ∈ J, a * x ∈ J ∧ x * a ∈ J) →
      J = ⨆ γ, (J ⊓ B2 γ) →
      (∀ x : B, x ∈ J ↔ x ∈ Ring.jacobson B) →
      ∃ (C1 C2 : ℝ) (k1 k2 : ℕ), 0 < C1 ∧ ∀ n : ℕ, 1 ≤ n →
        C1 * (n : ℝ) ^ k1 * ((pInv Bs J : ℕ) : ℝ) ^ n ≤ (codimEnv B2 n : ℝ) ∧
        (codimEnv B2 n : ℝ) ≤ C2 * (n : ℝ) ^ k2 * ((pInv Bs J : ℕ) : ℝ) ^ n

/-- Theorem 2.3：G-指数存在且为整数（主定理）。 -/
def claim_8 : Prop :=
  ∀ (F G A : Type*) [Field F] [CharZero F] [Group G] [Fintype G] [DecidableEq G]
    [Ring A] [Algebra F A]
    (S : G → Submodule F A), IsGradedDecomp S →
    (∃ (N : ℕ) (c : Equiv.Perm (Fin N) → F), c ≠ 0 ∧
      ∀ a : Fin N → A, evalPoly c a = 0) →
    ∃ m : ℕ, Filter.Tendsto (fun n => ((codimG S n : ℝ)) ^ ((n : ℝ)⁻¹))
      Filter.atTop (nhds (m : ℝ))



/-- 辅助：置换重标记下求值不变（系数左乘 σ 对应赋值右乘 σ^{-1}）。 -/
theorem evalPoly_comp_perm {F A : Type*} [Field F] [Ring A] [Algebra F A] {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (c : Equiv.Perm (Fin N) → F) (a : Fin N → A) :
    evalPoly (fun π => c (σ * π)) a = evalPoly c (fun k => a (σ⁻¹ k)) := by
  calc evalPoly (fun π => c (σ * π)) a
      = ∑ π : Equiv.Perm (Fin N),
          c (σ * π) • ((List.finRange N).map (fun k => a (π k))).prod := rfl
    _ = ∑ π : Equiv.Perm (Fin N),
          c π • ((List.finRange N).map (fun k => a (σ⁻¹ (π k)))).prod := by
        apply (Finset.sum_congr rfl (fun π _ => ?_)).trans
          (Equiv.sum_comp (Equiv.mulLeft σ)
            (fun π => c π • ((List.finRange N).map (fun k => a (σ⁻¹ (π k)))).prod))
        simp only [Equiv.coe_mulLeft, Equiv.Perm.mul_apply]
        congr 1
        congr 1
        apply List.map_congr_left
        intro k _
        congr 1
        have hkk : σ⁻¹ (σ (π k)) = π k := by
          rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, inv_mul_cancel,
            one_mul]
        exact hkk.symm
    _ = evalPoly c (fun k => a (σ⁻¹ k)) := rfl

/-- Proof step: 交错系数给出交错求值（命题1.2 中各交错集的求值性质）。 -/
def claim_9 : Prop :=
  ∀ {F A : Type*} [Field F] [Ring A] [Algebra F A] {N : ℕ}
    (c : Equiv.Perm (Fin N) → F) (T : Finset (Fin N)), altCoeff c T →
    ∀ i ∈ T, ∀ j ∈ T, ∀ a : Fin N → A,
      evalPoly c (fun k => a (Equiv.swap i j k)) = -evalPoly c a

theorem prove_claim_9 : claim_9 := by
  intro F A _ _ _ N c T hc i hi j hj a
  have hswapinv : (Equiv.swap i j)⁻¹ = Equiv.swap i j := Equiv.swap_inv i j
  have h1 : evalPoly c (fun k => a (Equiv.swap i j k)) =
      evalPoly (fun π => c (Equiv.swap i j * π)) a := by
    rw [evalPoly_comp_perm (Equiv.swap i j) c a, hswapinv]
  rw [h1]
  have h2 : (fun π => c (Equiv.swap i j * π)) = (fun π => -c π) :=
    funext fun π => hc i hi j hj π
  rw [h2]
  simp [evalPoly, neg_smul, Finset.sum_neg_distrib]

/-- Proof step: 交错多项式在两变量取同值时求值为零。 -/
def claim_10 : Prop :=
  ∀ {F A : Type*} [Field F] [CharZero F] [Ring A] [Algebra F A] {N : ℕ}
    (c : Equiv.Perm (Fin N) → F) (T : Finset (Fin N)), altCoeff c T →
    ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ a : Fin N → A, a i = a j → evalPoly c a = 0

theorem prove_claim_10 : claim_10 := by
  intro F A _ _ _ _ N c T hc i hi j hj hij a hab
  have h9 := prove_claim_9 c T hc i hi j hj a
  have hfun : (fun k => a (Equiv.swap i j k)) = a := by
    funext k
    by_cases hki : k = i
    · subst hki
      rw [Equiv.swap_apply_left]
      exact hab.symm
    · by_cases hkj : k = j
      · subst hkj
        rw [Equiv.swap_apply_right]
        exact hab
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  rw [hfun] at h9
  have h2 : evalPoly c a + evalPoly c a = 0 := by
    nth_rewrite 2 [h9]
    simp
  have h2' : (2 : F) • evalPoly c a = 0 := by
    rw [two_smul]
    exact h2
  have h2ne : (2 : F) ≠ 0 := by
    have h22 : ((2 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (by norm_num)
    exact_mod_cast h22
  rcases smul_eq_zero.mp h2' with hcontra | hzero
  · exact absurd hcontra h2ne
  · exact hzero

/-- Proof step: 单项多项式（δ 系数）的求值就是有序乘积。 -/
def claim_11 : Prop :=
  ∀ {F A : Type*} [Field F] [Ring A] [Algebra F A] {N : ℕ}
    (π0 : Equiv.Perm (Fin N)) (a : Fin N → A),
    evalPoly (Pi.single π0 (1 : F)) a =
      ((List.finRange N).map (fun k => a (π0 k))).prod

theorem prove_claim_11 : claim_11 := by
  intro F A _ _ _ N π0 a
  rw [evalPoly, Finset.sum_eq_single π0]
  · simp [Pi.single_eq_same]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zero_smul]
  · intro hπ0
    exact absurd (Finset.mem_univ π0) hπ0

/-- Proof step: 求值对系数加法与标量乘法线性。 -/
def claim_12 : Prop :=
  ∀ {F A : Type*} [Field F] [Ring A] [Algebra F A] {N : ℕ}
    (c d : Equiv.Perm (Fin N) → F) (a : Fin N → A),
    evalPoly (c + d) a = evalPoly c a + evalPoly d a ∧
      ∀ (s : F) (c : Equiv.Perm (Fin N) → F) (a : Fin N → A),
        evalPoly (s • c) a = s • evalPoly c a

theorem prove_claim_12 : claim_12 := by
  intro F A _ _ _ N c d a
  constructor
  · simp [evalPoly, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · intro s c a
    simp [evalPoly, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]

/-- Proof step: 固定分级型的余维数不超过单项式总数 N!。 -/
def claim_13 : Prop :=
  ∀ {F G A : Type*} [Field F] [Group G] [Ring A] [Algebra F A] {N : ℕ}
    (S : G → Submodule F A) (deg : Fin N → G),
    codimPattern S deg ≤ Nat.factorial N

theorem prove_claim_13 : claim_13 := by
  intro F G A _ _ _ _ N S deg
  have h := Submodule.finrank_quotient_add_finrank (idSub S deg)
  have hfin : Module.finrank F (Equiv.Perm (Fin N) → F) = Nat.factorial N := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_perm, Fintype.card_fin]
  rw [hfin] at h
  show Module.finrank F ((Equiv.Perm (Fin N) → F) ⧸ idSub S deg) ≤ Nat.factorial N
  omega

/-- Proof step: 余维数只依赖各分量计数，与变量标号无关（式 (coG) 的基础）。 -/
def claim_14 : Prop :=
  ∀ {F G A : Type*} [Field F] [Group G] [DecidableEq G] [Ring A] [Algebra F A] {N : ℕ}
    (S : G → Submodule F A) (deg : Fin N → G) (σ : Equiv.Perm (Fin N)),
    codimPattern S (deg ∘ σ) = codimPattern S deg

theorem prove_claim_14 : claim_14 := by
  intro F G A _ _ _ _ _ N S deg σ
  classical
  let e : (Equiv.Perm (Fin N) → F) ≃ₗ[F] (Equiv.Perm (Fin N) → F) :=
    { toFun := fun c π => c (σ * π)
      map_add' := fun c d => rfl
      map_smul' := fun s c => rfl
      invFun := fun c π => c (σ⁻¹ * π)
      left_inv := by
        intro c
        funext π
        simp [← mul_assoc]
      right_inv := by
        intro c
        funext π
        simp [← mul_assoc] }
  have hev : ∀ (c : Equiv.Perm (Fin N) → F) (a' : Fin N → A),
      evalPoly (e.toLinearMap c) a' = evalPoly c (fun k => a' (σ⁻¹ k)) := by
    intro c a'
    show evalPoly (fun π => c (σ * π)) a' = evalPoly c (fun k => a' (σ⁻¹ k))
    exact evalPoly_comp_perm σ c a'
  have hmap : (idSub S deg).map e.toLinearMap = idSub S (deg ∘ σ) := by
    ext c'
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨c, hc, rfl⟩
      intro a' ha'
      rw [hev]
      apply hc
      intro k
      have hmem := ha' (σ⁻¹ k)
      have hkk : σ (σ⁻¹ k) = k := by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      show a' (σ⁻¹ k) ∈ S (deg k)
      rwa [Function.comp_apply, hkk] at hmem
    · intro hc'
      refine ⟨e.symm c', ?_, e.apply_symm_apply c'⟩
      intro a ha
      have hcomp := evalPoly_comp_perm σ⁻¹ c' a
      rw [inv_inv] at hcomp
      show evalPoly (e.symm c') a = 0
      have hsymm : evalPoly (e.symm c') a =
          evalPoly (fun π => c' (σ⁻¹ * π)) a := rfl
      rw [hsymm, hcomp]
      apply hc'
      intro k
      exact ha (σ k)
  have hfin := LinearEquiv.finrank_map_eq e (idSub S deg)
  have h1 := Submodule.finrank_quotient_add_finrank ((idSub S deg).map e.toLinearMap)
  have h2 := Submodule.finrank_quotient_add_finrank (idSub S deg)
  rw [hmap] at h1 hfin
  show Module.finrank F ((Equiv.Perm (Fin N) → F) ⧸ idSub S (deg ∘ σ)) =
    Module.finrank F ((Equiv.Perm (Fin N) → F) ⧸ idSub S deg)
  omega

/-- Proof step: 二项式界（式 (run2) 中的 binom 估计）。 -/
def claim_15 : Prop :=
  ∀ (N n : ℕ), Nat.choose (N + n) n ≤ (N + n) ^ N

theorem prove_claim_15 : claim_15 := by
  intro N n
  calc Nat.choose (N + n) n = Nat.choose (N + n) N := by
        rw [← Nat.choose_symm (show n ≤ N + n by omega)]
        congr 1
        omega
    _ ≤ (N + n) ^ N := Nat.choose_le_pow _ _

/-- Proof step: 多项式支配（(n+K)^K 被 C n^t 控制）。 -/
def claim_16 : Prop :=
  ∀ (m K : ℕ), ∃ C t : ℕ, ∀ n : ℕ, 1 ≤ n → m * (K + n) ^ K ≤ C * n ^ t

theorem prove_claim_16 : claim_16 := by
  intro m K
  refine ⟨m * (K + 1) ^ K, K, fun n hn => ?_⟩
  have hle : K + n ≤ (K + 1) * n := by
    calc K + n ≤ K * n + n := Nat.add_le_add_right (Nat.le_mul_of_pos_right K hn) n
      _ = (K + 1) * n := by ring
  calc m * (K + n) ^ K ≤ m * ((K + 1) * n) ^ K :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle K)
    _ = (m * (K + 1) ^ K) * n ^ K := by rw [mul_pow]; ring

/-- Proof step: 维数界合并形式（式 (run2)：dim L_n ≤ C n^t 型估计）。 -/
def claim_17 : Prop :=
  ∀ (N m : ℕ), ∃ C t : ℕ, ∀ n : ℕ, 1 ≤ n →
    m * Nat.choose (N + n) n ≤ C * n ^ t

theorem prove_claim_17 : claim_17 := by
  intro N m
  obtain ⟨C, t, ht⟩ := prove_claim_16 m N
  refine ⟨C, t, fun n hn => ?_⟩
  exact le_trans (Nat.mul_le_mul_left m (prove_claim_15 N n)) (ht n hn)

theorem root_pow_tendsto_aux (k : ℕ) :
    Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ k) ^ ((n : ℝ)⁻¹))
      Filter.atTop (nhds 1) := by
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have hcomp := (Real.isLittleO_log_id_atTop.comp_tendsto
      tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero
    simpa using hcomp
  have hexp : Filter.Tendsto
      (fun n : ℕ => Real.exp ((k : ℝ) * (Real.log (n : ℝ) / (n : ℝ))))
      Filter.atTop (nhds 1) := by
    have hmul : Filter.Tendsto (fun n : ℕ => (k : ℝ) * (Real.log (n : ℝ) / (n : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using hlog.const_mul (k : ℝ)
    have hcont := (Real.continuous_exp.tendsto 0).comp hmul
    simpa only [Function.comp_def, Real.exp_zero] using hcont
  apply Filter.Tendsto.congr' _ hexp
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Real.rpow_def_of_pos (pow_pos hnR k), Real.log_pow]
  congr 1
  rw [div_eq_mul_inv]
  ring

theorem root_const_tendsto_aux (C : ℝ) (hC : 0 < C) :
    Filter.Tendsto (fun n : ℕ => C ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds 1) := by
  have hinv : Filter.Tendsto (fun n : ℕ => ((n : ℝ)⁻¹))
      Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hexp : Filter.Tendsto
      (fun n : ℕ => Real.exp (Real.log C * ((n : ℝ)⁻¹)))
      Filter.atTop (nhds 1) := by
    have hmul : Filter.Tendsto (fun n : ℕ => Real.log C * ((n : ℝ)⁻¹))
        Filter.atTop (nhds 0) := by
      simpa using hinv.const_mul (Real.log C)
    have hcont := (Real.continuous_exp.tendsto 0).comp hmul
    simpa only [Function.comp_def, Real.exp_zero] using hcont
  apply Filter.Tendsto.congr' _ hexp
  filter_upwards [Filter.eventually_ge_atTop 1] with n _hn
  rw [Real.rpow_def_of_pos hC]

/-- Proof step: 双边多项式指数估计推出根极限（Theorem 2.2 到 Theorem 2.3 的解析步）。 -/
def claim_18 : Prop :=
  ∀ (c : ℕ → ℝ) (p C1 C2 : ℝ) (k1 k2 : ℕ), 0 ≤ p → 0 < C1 → 0 < C2 →
    (∀ n : ℕ, 1 ≤ n → C1 * (n : ℝ) ^ k1 * p ^ n ≤ c n ∧
      c n ≤ C2 * (n : ℝ) ^ k2 * p ^ n) →
    Filter.Tendsto (fun n => (c n) ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds p)

theorem prove_claim_18 : claim_18 := by
  intro c p C1 C2 k1 k2 hp hC1 hC2 hbd
  have hppow : ∀ n : ℕ, 1 ≤ n → (p ^ n) ^ ((n : ℝ)⁻¹) = p := by
    intro n hn
    have hnR : ((n : ℝ)) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [← Real.rpow_natCast p n, ← Real.rpow_mul hp, mul_inv_cancel₀ hnR,
      Real.rpow_one]
  have hbound_tendsto : ∀ (C : ℝ) (k : ℕ), 0 < C →
      Filter.Tendsto (fun n : ℕ => (C * (n : ℝ) ^ k * p ^ n) ^ ((n : ℝ)⁻¹))
        Filter.atTop (nhds p) := by
    intro C k hC
    have hprod : Filter.Tendsto
        (fun n : ℕ => C ^ ((n : ℝ)⁻¹) * (((n : ℝ) ^ k) ^ ((n : ℝ)⁻¹)) *
          ((p ^ n) ^ ((n : ℝ)⁻¹))) Filter.atTop (nhds (1 * 1 * p)) :=
      ((root_const_tendsto_aux C hC).mul (root_pow_tendsto_aux k)).mul
        (Filter.Tendsto.congr' (by
          filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          rw [hppow n hn]) tendsto_const_nhds)
    have hlim : Filter.Tendsto
        (fun n : ℕ => C ^ ((n : ℝ)⁻¹) * (((n : ℝ) ^ k) ^ ((n : ℝ)⁻¹)) *
          ((p ^ n) ^ ((n : ℝ)⁻¹))) Filter.atTop (nhds p) := by
      simpa using hprod
    apply Filter.Tendsto.congr' _ hlim
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) ≤ (n : ℝ) := by positivity
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ C * (n : ℝ) ^ k) (by positivity),
      Real.mul_rpow hC.le (by positivity)]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hbound_tendsto C1 k1 hC1) (hbound_tendsto C2 k2 hC2)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    apply Real.rpow_le_rpow _ (hbd n hn).1 (by positivity)
    positivity
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    apply Real.rpow_le_rpow _ (hbd n hn).2 (by positivity)
    have hle1 := (hbd n hn).1
    have hnn : (0 : ℝ) ≤ C1 * (n : ℝ) ^ k1 * p ^ n := by positivity
    exact le_trans hnn hle1

/-- Proof step: 包络单项式乘法公式（不交时为符号单项式，相交时为零）。 -/
def claim_19 : Prop :=
  ∀ {F B : Type*} [Field F] [Ring B] [Algebra F B] (S T : Finset ℕ) (x y : B),
    envMul F (Finsupp.single S x) (Finsupp.single T y) =
      if Disjoint S T then Finsupp.single (S ∪ T) (envSign F S T • (x * y)) else 0

theorem prove_claim_19 : claim_19 := by
  intro F B _ _ _ S T x y
  simp [envMul, Finsupp.sum_single_index]

/-- Proof step: 次数集 T 在乘法下封闭时，对应分量张成是子代数（A_S 型构造）。 -/
def claim_20 : Prop :=
  ∀ {F G A : Type*} [Field F] [Group G] [DecidableEq G] [Ring A] [Algebra F A]
    (S : G → Submodule F A), IsGradedDecomp S →
    ∀ (T : Set G), (∀ γ ∈ T, ∀ δ ∈ T, γ * δ ∈ T) →
    ∀ x ∈ (⨆ γ : T, S γ.val), ∀ y ∈ (⨆ γ : T, S γ.val),
      x * y ∈ (⨆ γ : T, S γ.val)

theorem prove_claim_20 : claim_20 := by
  intro F G A _ _ _ _ _ S hS T hT x hx
  obtain ⟨-, hmul, -⟩ := hS
  refine Submodule.iSup_induction (fun γ : T => S γ.val)
    (motive := fun x => ∀ y ∈ (⨆ γ : T, S γ.val), x * y ∈ (⨆ γ : T, S γ.val)) hx ?_ ?_ ?_
  · intro γ x hxS y hy
    refine Submodule.iSup_induction (fun δ : T => S δ.val)
      (motive := fun y => x * y ∈ (⨆ γ : T, S γ.val)) hy ?_ ?_ ?_
    · intro δ y hyS
      have hxy : x * y ∈ S (γ.val * δ.val) := hmul γ.val δ.val x hxS y hyS
      exact le_iSup (fun ε : T => S ε.val)
        ⟨γ.val * δ.val, hT γ.val γ.2 δ.val δ.2⟩ hxy
    · rw [mul_zero]
      exact Submodule.zero_mem _
    · intro y1 y2 hy1 hy2
      rw [mul_add]
      exact add_mem hy1 hy2
  · intro y hy
    rw [zero_mul]
    exact Submodule.zero_mem _
  · intro x1 x2 hx1 hx2 y hy
    rw [add_mul]
    exact add_mem (hx1 y hy) (hx2 y hy)

/-- Proof step: 不同分量交集为零（内部直和的相容性）。 -/
def claim_21 : Prop :=
  ∀ {F G A : Type*} [Field F] [Group G] [DecidableEq G] [Ring A] [Algebra F A]
    (S : G → Submodule F A), DirectSum.IsInternal S →
    ∀ {g h : G}, g ≠ h → ∀ x ∈ S g, x ∈ S h → x = 0

theorem prove_claim_21 : claim_21 := by
  intro F G A _ _ _ _ _ S hInt g h hg x hxg hxh
  have hindep := hInt.submodule_iSupIndep g
  have hle : S h ≤ ⨆ (j : G), ⨆ _ : j ≠ g, S j :=
    le_iSup_of_le h (le_iSup_of_le (Ne.symm hg) le_rfl)
  have hd : Disjoint (S g) (S h) := Disjoint.mono le_rfl hle hindep
  exact (Submodule.disjoint_def.mp hd) x hxg hxh



theorem aux_unique_subgroup_eq_of_card_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G] {g : G}
    {U V : Subgroup G}
    (hU : U ≤ Subgroup.zpowers g) (hV : V ≤ Subgroup.zpowers g)
    (hcard : Nat.card U = Nat.card V) : U = V := by
  classical
  haveI : Finite G := Finite.of_fintype G
  set c : ↥(Subgroup.zpowers g) := ⟨g, Subgroup.mem_zpowers g⟩ with hcdef
  have hcgen : ∀ x : ↥(Subgroup.zpowers g), x ∈ Subgroup.zpowers c := by
    intro x
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp x.2
    refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
    ext
    simp [hcdef, hk]
  have horder : orderOf c = Nat.card ↥(Subgroup.zpowers g) :=
    orderOf_eq_card_of_forall_mem_zpowers hcgen
  have hcardU' : ∀ W : Subgroup G, W ≤ Subgroup.zpowers g →
      Nat.card ↥(W.subgroupOf (Subgroup.zpowers g)) = Nat.card W := by
    intro W hW
    apply Nat.card_congr
    refine ⟨fun x => ⟨x.1.1, ?_⟩, fun x => ⟨⟨x.1, ?_⟩, ?_⟩, fun x => ?_, fun x => ?_⟩
    · exact Subgroup.mem_subgroupOf.mp x.2
    · exact hW x.2
    · exact Subgroup.mem_subgroupOf.mpr x.2
    · rfl
    · rfl
  set U' := U.subgroupOf (Subgroup.zpowers g) with hU'def
  set V' := V.subgroupOf (Subgroup.zpowers g) with hV'def
  have hcardU's : Nat.card U' = Nat.card U := hcardU' U hU
  have hcardV's : Nat.card V' = Nat.card V := hcardU' V hV
  have hcardSub : ∀ (W0 W1 : Subgroup ↥(Subgroup.zpowers g)), W0 ≤ W1 →
      Nat.card ↥(W0.subgroupOf W1) = Nat.card W0 := by
    intro W0 W1 hW
    apply Nat.card_congr
    refine ⟨fun x => ⟨x.1.1, ?_⟩, fun x => ⟨⟨x.1, ?_⟩, ?_⟩, fun x => ?_, fun x => ?_⟩
    · exact Subgroup.mem_subgroupOf.mp x.2
    · exact hW x.2
    · exact Subgroup.mem_subgroupOf.mpr x.2
    · rfl
    · rfl
  set m := Nat.card ↥(Subgroup.zpowers g) with hmdef
  set t := Nat.card U' with htdef
  have htpos : 0 < t := Nat.card_pos
  have hmpos : 0 < m := Nat.card_pos
  have htdvd : t ∣ m := Subgroup.card_subgroup_dvd_card U'
  have hmem_a : ∀ W' : Subgroup ↥(Subgroup.zpowers g), Nat.card W' = t →
      c ^ (m / t) ∈ W' := by
    intro W' hW'card
    have hnorm : W'.Normal := by
      refine ⟨fun n hn g => ?_⟩
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hcgen g)
      obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.mp (hcgen n)
      rw [← hk, ← hl]
      have hgrp : c ^ k * c ^ l * (c ^ k)⁻¹ = c ^ l := by group
      rw [hgrp, hl]
      exact hn
    have hindex : W'.index * t = m := by
      have hh := Subgroup.index_mul_card W'
      rw [hW'card] at hh
      exact hh
    have hindex_eq : W'.index = m / t := by
      rw [← hindex, mul_comm W'.index t, Nat.mul_div_cancel_left _ htpos]
    have hkgen : ∀ x : ↥(Subgroup.zpowers g) ⧸ W',
        x ∈ Subgroup.zpowers ((QuotientGroup.mk' W') c) := by
      intro x
      obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective W' x
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hcgen y)
      refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
      rw [← hy, ← hk]
      exact (map_zpow (QuotientGroup.mk' W') c k).symm
    have hord : orderOf ((QuotientGroup.mk' W') c) = W'.index := by
      have hh := orderOf_eq_card_of_forall_mem_zpowers hkgen
      rwa [← Subgroup.index_eq_card] at hh
    have hpow1 : ((QuotientGroup.mk' W') c) ^ (m / t) = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one, hord, hindex_eq]
    have hmk1 : (QuotientGroup.mk' W') (c ^ (m / t)) = 1 := by
      rw [map_pow]
      exact hpow1
    exact (QuotientGroup.eq_one_iff (c ^ (m / t))).mp hmk1
  have hzpow_le : ∀ W' : Subgroup ↥(Subgroup.zpowers g), Nat.card W' = t →
      Subgroup.zpowers (c ^ (m / t)) ≤ W' :=
    fun W' hW' => Subgroup.zpowers_le.mpr (hmem_a W' hW')
  have hord_a : orderOf (c ^ (m / t)) = t := by
    have htdvd2 : t ∣ m := htdvd
    obtain ⟨s, hs⟩ := htdvd
    have hdiv : m / t = s := by
      rw [hs]
      exact Nat.mul_div_cancel_left s htpos
    have hspos : 0 < s := by
      rw [← hdiv]
      exact Nat.div_pos (Nat.le_of_dvd hmpos htdvd2) htpos
    have hgcd : Nat.gcd m (m / t) = m / t :=
      Nat.gcd_eq_right ⟨t, by rw [hdiv, hs, mul_comm]⟩
    rw [orderOf_pow, horder, hgcd, hdiv, hs, mul_comm t s,
      Nat.mul_div_cancel_left t hspos]
  have hEq_of : ∀ W' : Subgroup ↥(Subgroup.zpowers g), Nat.card W' = t →
      W' = Subgroup.zpowers (c ^ (m / t)) := by
    intro W' hW'card
    apply le_antisymm
    · intro x hx
      have hle := hzpow_le W' hW'card
      have hcard0 : Nat.card ↥((Subgroup.zpowers (c ^ (m / t))).subgroupOf W') =
          Nat.card W' := by
        rw [hcardSub (Subgroup.zpowers (c ^ (m / t))) W' hle, Nat.card_zpowers,
          hord_a, hW'card]
      have htop : (Subgroup.zpowers (c ^ (m / t))).subgroupOf W' = ⊤ :=
        (Subgroup.card_eq_iff_eq_top _).mp hcard0
      have hxmem : (⟨x, hx⟩ : ↥W') ∈
          (Subgroup.zpowers (c ^ (m / t))).subgroupOf W' := by
        rw [htop]
        exact Subgroup.mem_top _
      exact Subgroup.mem_subgroupOf.mp hxmem
    · exact hzpow_le W' hW'card
  have hUeq : U' = Subgroup.zpowers (c ^ (m / t)) := hEq_of U' rfl
  have hVeq : V' = Subgroup.zpowers (c ^ (m / t)) :=
    hEq_of V' (hcardV's.trans (hcard.symm.trans hcardU's.symm))
  have hh : U' = V' := by rw [hUeq, hVeq]
  ext x
  constructor
  · intro hxU
    have hmem : (⟨x, hU hxU⟩ : ↥(Subgroup.zpowers g)) ∈ U' :=
      Subgroup.mem_subgroupOf.mpr hxU
    rw [hh] at hmem
    exact Subgroup.mem_subgroupOf.mp hmem
  · intro hxV
    have hmem : (⟨x, hV hxV⟩ : ↥(Subgroup.zpowers g)) ∈ V' :=
      Subgroup.mem_subgroupOf.mpr hxV
    rw [← hh] at hmem
    exact Subgroup.mem_subgroupOf.mp hmem

theorem prove_claim_6 : claim_6 := by
  intro G _ _ _ H S hSinst r τ k0 i j hik hjk
  classical
  haveI := hSinst
  obtain ⟨h1, hh1H, h1S⟩ := hik
  obtain ⟨h2, hh2H, h2S⟩ := hjk
  have hcard_eq : ∀ (a b c : Fin r),
      (∃ h : G, h ∈ H ∧ (τ a)⁻¹ * h * (τ c) ∈ S) →
      (∃ h : G, h ∈ H ∧ (τ b)⁻¹ * h * (τ c) ∈ S) →
      Nat.card {x : G // x ∈ S ∧ ∃ h : G, h ∈ H ∧ x = (τ a)⁻¹ * h * (τ b)} =
        Nat.card {x : G // x ∈ S ∧ ∃ h : G, h ∈ H ∧ x = (τ c)⁻¹ * h * (τ c)} := by
    intro a b c ⟨ha, hhH1, hMem1⟩ ⟨hb, hhH2, hMem2⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    apply le_antisymm
    · refine Fintype.card_le_of_injective
        (fun x => ⟨((τ a)⁻¹ * ha * (τ c))⁻¹ * x.1 * ((τ b)⁻¹ * hb * (τ c)), ?_⟩) ?_
      · obtain ⟨hxS, hx, hxH, hxeq⟩ := x.2
        refine ⟨mul_mem (mul_mem (inv_mem hMem1) hxS) hMem2, ha⁻¹ * hx * hb,
          mul_mem (mul_mem (inv_mem hhH1) hxH) hhH2, ?_⟩
        rw [hxeq]
        group
      · intro x y hxy
        apply Subtype.ext
        have h2v := congrArg Subtype.val hxy
        exact mul_left_cancel (mul_right_cancel h2v)
    · refine Fintype.card_le_of_injective
        (fun x => ⟨((τ a)⁻¹ * ha * (τ c)) * x.1 * (((τ b)⁻¹ * hb * (τ c)))⁻¹, ?_⟩) ?_
      · obtain ⟨hxS, hx, hxH, hxeq⟩ := x.2
        refine ⟨mul_mem (mul_mem hMem1 hxS) (inv_mem hMem2), ha * hx * hb⁻¹,
          mul_mem (mul_mem hhH1 hxH) (inv_mem hhH2), ?_⟩
        rw [hxeq]
        group
      · intro x y hxy
        apply Subtype.ext
        have h2v := congrArg Subtype.val hxy
        exact mul_left_cancel (mul_right_cancel h2v)
  refine ⟨hcard_eq i j k0 ⟨h1, hh1H, h1S⟩ ⟨h2, hh2H, h2S⟩, ?_⟩
  obtain ⟨s, hsgen⟩ := IsCyclic.exists_generator (α := S)
  have hSeq : S = Subgroup.zpowers (s : G) := by
    apply le_antisymm
    · intro x hxS
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hsgen ⟨x, hxS⟩)
      refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
      have h2v := congrArg Subtype.val hk
      simpa using h2v
    · exact Subgroup.zpowers_le.mpr s.2
  set Ui : Subgroup G := Subgroup.map (MulAut.conj (τ i)⁻¹) H ⊓ S with hUiDef
  set Uk : Subgroup G := Subgroup.map (MulAut.conj (τ k0)⁻¹) H ⊓ S with hUkDef
  have hUi_le : Ui ≤ Subgroup.zpowers (s : G) := by
    rw [← hSeq]
    exact inf_le_right
  have hUk_le : Uk ≤ Subgroup.zpowers (s : G) := by
    rw [← hSeq]
    exact inf_le_right
  have hcardUi : Nat.card Ui =
      Nat.card {x : G // x ∈ S ∧ ∃ h : G, h ∈ H ∧ x = (τ i)⁻¹ * h * (τ i)} := by
    apply Nat.card_congr
    refine ⟨fun x => ⟨x.1, ?_⟩, fun x => ⟨x.1, ?_⟩, fun x => ?_, fun x => ?_⟩
    · obtain ⟨hxmap, hxS⟩ := Subgroup.mem_inf.mp x.2
      obtain ⟨h, hhH, hheq⟩ := Subgroup.mem_map.mp hxmap
      exact ⟨hxS, h, hhH, by simpa [MulAut.conj_apply] using hheq.symm⟩
    · obtain ⟨hxS, hx, hxH, hxeq⟩ := x.2
      refine Subgroup.mem_inf.mpr ⟨⟨hx, hxH, ?_⟩, hxS⟩
      simpa [MulAut.conj_apply] using hxeq.symm
    · rfl
    · rfl
  have hcardUk : Nat.card Uk =
      Nat.card {x : G // x ∈ S ∧ ∃ h : G, h ∈ H ∧ x = (τ k0)⁻¹ * h * (τ k0)} := by
    apply Nat.card_congr
    refine ⟨fun x => ⟨x.1, ?_⟩, fun x => ⟨x.1, ?_⟩, fun x => ?_, fun x => ?_⟩
    · obtain ⟨hxmap, hxS⟩ := Subgroup.mem_inf.mp x.2
      obtain ⟨h, hhH, hheq⟩ := Subgroup.mem_map.mp hxmap
      exact ⟨hxS, h, hhH, by simpa [MulAut.conj_apply] using hheq.symm⟩
    · obtain ⟨hxS, hx, hxH, hxeq⟩ := x.2
      refine Subgroup.mem_inf.mpr ⟨⟨hx, hxH, ?_⟩, hxS⟩
      simpa [MulAut.conj_apply] using hxeq.symm
    · rfl
    · rfl
  have hUiUk : Ui = Uk := by
    apply aux_unique_subgroup_eq_of_card_eq hUi_le hUk_le
    rw [hcardUi, hcardUk]
    exact hcard_eq i i k0 ⟨h1, hh1H, h1S⟩ ⟨h1, hh1H, h1S⟩
  set s0 : G := (τ i)⁻¹ * h1 * (τ k0) * ((τ k0)⁻¹ * h2⁻¹ * (τ j)) with hs0def
  have hs0S : s0 ∈ S := by
    have hinv : (τ k0)⁻¹ * h2⁻¹ * (τ j) = ((τ j)⁻¹ * h2 * (τ k0))⁻¹ := by group
    rw [hs0def, hinv]
    exact mul_mem h1S (inv_mem h2S)
  have hs0form : ∃ h : G, h ∈ H ∧ s0 = (τ i)⁻¹ * h * (τ j) :=
    ⟨h1 * h2⁻¹, mul_mem hh1H (inv_mem hh2H), by rw [hs0def]; group⟩
  refine ⟨s0, hs0S, hs0form, ?_⟩
  intro x
  constructor
  · rintro ⟨hxS, hx, hxH, hxeq⟩
    have huS : x * s0⁻¹ ∈ S := mul_mem hxS (inv_mem hs0S)
    have huUi : x * s0⁻¹ ∈ Ui := by
      refine Subgroup.mem_inf.mpr ⟨⟨hx * h2 * h1⁻¹,
        mul_mem (mul_mem hxH hh2H) (inv_mem hh1H), ?_⟩, huS⟩
      have hgoal : (τ i)⁻¹ * (hx * h2 * h1⁻¹) * (τ i) = x * s0⁻¹ := by
        rw [hs0def, hxeq]
        group
      simpa [MulAut.conj_apply] using hgoal
    rw [hUiUk] at huUi
    obtain ⟨hu, huH, hueq⟩ := Subgroup.mem_map.mp (Subgroup.mem_inf.mp huUi).1
    refine ⟨x * s0⁻¹, ⟨huS, hu, huH, ?_⟩, by group⟩
    simpa [MulAut.conj_apply] using hueq.symm
  · rintro ⟨u, ⟨huS, hu, huH, hueq⟩, rfl⟩
    have huUi : u ∈ Ui := by
      rw [hUiUk]
      refine Subgroup.mem_inf.mpr ⟨⟨hu, huH, by simpa [MulAut.conj_apply] using hueq.symm⟩, huS⟩
    obtain ⟨hu', hu'H, hu'eq⟩ := Subgroup.mem_map.mp (Subgroup.mem_inf.mp huUi).1
    have huform : u = (τ i)⁻¹ * hu' * (τ i) := by
      simpa [MulAut.conj_apply] using hu'eq.symm
    refine ⟨mul_mem huS hs0S, hu' * h1 * h2⁻¹,
      mul_mem (mul_mem hu'H hh1H) (inv_mem hh2H), ?_⟩
    rw [huform, hs0def]
    group

end Audit.A3523
