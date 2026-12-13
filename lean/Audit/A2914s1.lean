import Mathlib

set_option autoImplicit false

namespace Audit.A2914s1

structure RightOpenInterval where
  carrier : Set ℝ
  convex : Convex ℝ carrier
  nonempty : Set.Nonempty carrier
  rightAccumulating : ∀ x ∈ carrier, ∀ δ > 0, ∃ y ∈ carrier, x < y ∧ y < x + δ
  noMaximum : ∀ b, (∀ x ∈ carrier, x < b) → b ∉ carrier

def DirectionalDerivative (D : Type) (J : RightOpenInterval)
    (f : D → {x : ℝ // x ∈ J.carrier} → ℝ)
    (df : D → {x : ℝ // x ∈ J.carrier} → ℝ)
    (x : D) (t : {x : ℝ // x ∈ J.carrier}) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ s : {x : ℝ // x ∈ J.carrier},
    s.val ≠ t.val →
      |(f x s - f x t) / (s.val - t.val) - df x t| < ε

def RightDerivativeAt (J : RightOpenInterval)
    (g h : {x : ℝ // x ∈ J.carrier} → ℝ)
    (t : {x : ℝ // x ∈ J.carrier}) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ s : {x : ℝ // x ∈ J.carrier},
    t.val < s.val → s.val < t.val + δ →
      |(g s - g t) / (s.val - t.val) - h t| < ε

def RightDerivativeOn (J : RightOpenInterval)
    (g h : {x : ℝ // x ∈ J.carrier} → ℝ) : Prop :=
  ∀ t : {x : ℝ // x ∈ J.carrier}, RightDerivativeAt J g h t

def claim_1 : Prop :=
  ∀ (D : Type) [MetricSpace D]
    (I : RightOpenInterval)
    (f : D → {x : ℝ // x ∈ I.carrier} → ℝ)
    (f0 : {x : ℝ // x ∈ I.carrier} → ℝ)
    (df : D → {x : ℝ // x ∈ I.carrier} → ℝ)
    (u : {x : ℝ // x ∈ I.carrier} → D),
    (∀ t : {x : ℝ // x ∈ I.carrier},
      Set.Nonempty (Set.range fun x : D => f x t)) ∧
    (∀ t : {x : ℝ // x ∈ I.carrier},
      BddAbove (Set.range fun x : D => f x t)) ∧
    (∀ t : {x : ℝ // x ∈ I.carrier},
      f0 t = sSup (Set.range fun x : D => f x t)) ∧
    (∀ t : {x : ℝ // x ∈ I.carrier},
      f0 t = f (u t) t) ∧
    (∀ t : {x : ℝ // x ∈ I.carrier},
      DirectionalDerivative D I f df (u t) t) ∧
    ContinuousOn u (Set.univ : Set {x : ℝ // x ∈ I.carrier}) ∧
    ContinuousOn
      (fun p : D × {x : ℝ // x ∈ I.carrier} => df p.1 p.2)
      (Set.univ : Set (D × {x : ℝ // x ∈ I.carrier})) ∧
    RightDerivativeOn I f0 (fun t : {x : ℝ // x ∈ I.carrier} => df (u t) t)

end Audit.A2914s1
