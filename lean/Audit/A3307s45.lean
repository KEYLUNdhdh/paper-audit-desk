import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s45

open Classical Filter

noncomputable def indC {G : Type*} (A : Set G) : G → ℂ :=
  A.indicator 1

noncomputable def cardR {G : Type*} (s : Finset G) : ℝ :=
  (s.card : ℝ)

noncomputable def folnerTermR {G : Type*} [Group G] (s : Finset G) (g : G) : ℝ :=
  cardR (((s.image fun x => x * g) \ s) ∪ (s \ (s.image fun x => x * g)))

noncomputable def folnerTermL {G : Type*} [Group G] (s : Finset G) (g : G) : ℝ :=
  cardR (((s.image fun x => g * x) \ s) ∪ (s \ (s.image fun x => g * x)))

def FolnerTwoSided {G : Type*} [Group G] (Φ : ℕ → Finset G) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧
  ∀ g : G,
    Tendsto (fun N => folnerTermR (Φ N) g / cardR (Φ N)) atTop (nhds 0) ∧
    Tendsto (fun N => folnerTermL (Φ N) g / cardR (Φ N)) atTop (nhds 0)

noncomputable def densSeq {G : Type*} (Φ : ℕ → Finset G) (A : Set G) : ℕ → ℝ :=
  fun N => cardR ((Φ N).filter fun x => x ∈ A) / cardR (Φ N)

noncomputable def bilinSeq {G : Type*} (Ψ : ℕ → Finset G) (f h : G → ℂ) : ℕ → ℂ :=
  fun N => ((Ψ N).card : ℂ)⁻¹ * ∑ n ∈ Ψ N, f n * star (h n)

noncomputable def seqLim (u : ℕ → ℂ) : ℂ :=
  if h : ∃ L, Tendsto u atTop (nhds L) then Classical.choose h else 0

noncomputable def bilinLim {G : Type*} (Ψ : ℕ → Finset G) (f h : G → ℂ) : ℂ :=
  seqLim (bilinSeq Ψ f h)

noncomputable def ultraLim {G : Type*} (p : Ultrafilter G) (f : G → ℂ) : ℂ :=
  if h : ∃ L, Tendsto f (p : Filter G) (nhds L) then Classical.choose h else 0

noncomputable def shiftR {G : Type*} [Group G] (g : G) (f : G → ℂ) : G → ℂ :=
  fun h => f (h * g)

noncomputable def shiftUltra {G : Type*} [Group G] (p : Ultrafilter G) (f : G → ℂ) : G → ℂ :=
  fun h => ultraLim p (fun g => f (h * g))

noncomputable def claim_1 : Prop :=
  ∀ (G : Type) [Group G] [Countable G],
    (∃ Φ₀ : ℕ → Finset G, FolnerTwoSided Φ₀) →
    ∀ (A : Set G) (Φ : ℕ → Finset G), FolnerTwoSided Φ →
      (∃ d : ℝ, Tendsto (densSeq Φ A) atTop (nhds d)) →
      ∀ ε : ℝ, ε > 0 →
        ∃ (Ψ : ℕ → Finset G) (σ : ℕ → ℕ),
          StrictMono σ ∧ Ψ = Φ ∘ σ ∧
          ∃ p : Ultrafilter G,
            (∀ g : G, p ≠ pure g) ∧
            (∀ g : G, ∃ L : ℂ,
              Tendsto (bilinSeq Ψ (shiftR g (indC A)) (shiftUltra p (indC A))) atTop (nhds L)) ∧
            (ultraLim p (fun g => bilinLim Ψ (shiftR g (indC A)) (shiftUltra p (indC A)))).re ≥
              (bilinLim Ψ (fun _ => 1) (indC A)).re ^ 2 - ε

end Audit.A3307s45
