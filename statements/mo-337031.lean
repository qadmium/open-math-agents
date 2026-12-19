import Mathlib

/-!
# Is the space of $p$-geometric rough paths is Homeomorphic to Frechet Space

Source: https://mathoverflow.net/questions/337031
Credit: @qadmium
Conventions: Boutaib and Lyons, https://arxiv.org/abs/1510.07833, Definitions 2.23, 2.26,
2.30, 2.31, 2.33 and Remark 2.29 (finite 1-variation characterizes BV signatures).
-/

namespace OMA.S_mo_337031

open Set

abbrev Increments (n : ℕ) := List (Fin n) → ℝ → ℝ → ℝ

def simplex (T : ℝ) : Set (ℝ × ℝ) :=
  {u | 0 ≤ u.1 ∧ u.1 ≤ u.2 ∧ u.2 ≤ T}

def IsMultiplicative {n : ℕ} (N : ℕ) (T : ℝ) (X : Increments n) : Prop :=
  (∀ w s t, (N < w.length ∨ (s, t) ∉ simplex T) → X w s t = 0) ∧
  (∀ s t, (s, t) ∈ simplex T → X [] s t = 1) ∧
  (∀ w, ContinuousOn (fun u : ℝ × ℝ => X w u.1 u.2) (simplex T)) ∧
  (∀ w, w ≠ [] → ∀ t ∈ Icc 0 T, X w t t = 0) ∧
  ∀ w, w.length ≤ N → ∀ s u t : ℝ, 0 ≤ s → s ≤ u → u ≤ t → t ≤ T →
    X w s t = ∑ i ∈ Finset.range (w.length + 1), X (w.take i) s u * X (w.drop i) u t

def HasControl {n : ℕ} (q T : ℝ) (X : Increments n) : Prop :=
  ∃ ω : ℝ × ℝ → ℝ, ContinuousOn ω (simplex T) ∧
    (∀ u ∈ simplex T, 0 ≤ ω u) ∧
    (∀ s u t : ℝ, 0 ≤ s → s ≤ u → u ≤ t → t ≤ T → ω (s, u) + ω (u, t) ≤ ω (s, t)) ∧
    ∀ w, w ≠ [] → ∀ s t, (s, t) ∈ simplex T →
      |X w s t| ^ (q / (w.length : ℝ)) ≤ ω (s, t)

def InVariationBall {n : ℕ} (p T : ℝ) (X Y : Increments n) (ε : ℝ) : Prop :=
  ∃ b : ℝ, 0 ≤ b ∧ b < ε ∧
    ∀ w : List (Fin n), w ≠ [] → w.length ≤ ⌊p⌋₊ →
    ∀ k : ℕ, ∀ t : ℕ → ℝ, t 0 = 0 → t k = T → Monotone t →
      (∑ j ∈ Finset.range k, |X w (t j) (t (j+1)) - Y w (t j) (t (j+1))| ^
        (p / (w.length : ℝ))) ≤ b

def Geometric (n : ℕ) (p T : ℝ) : Set (Increments n) :=
  {X | IsMultiplicative ⌊p⌋₊ T X ∧ HasControl p T X ∧
    ∀ ε : ℝ, 0 < ε → ∃ Y : Increments n,
      IsMultiplicative ⌊p⌋₊ T Y ∧ HasControl 1 T Y ∧ InVariationBall p T X Y ε}

abbrev variationTopology (n : ℕ) (p T : ℝ) : TopologicalSpace (Geometric n p T) :=
  TopologicalSpace.generateFrom
    {U | ∃ X : Geometric n p T, ∃ ε : ℝ, 0 < ε ∧
      U = {Y : Geometric n p T | InVariationBall p T X.val Y.val ε}}

def HomeomorphicToFrechet (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : MetricSpace E),
    IsTopologicalAddGroup E ∧ ContinuousSMul ℝ E ∧ LocallyConvexSpace ℝ E ∧
    (∀ x y z : E, dist (x + z) (y + z) = dist x y) ∧ CompleteSpace E ∧
    Nonempty (Homeomorph X E)

theorem main :
    ∀ (n : ℕ) (p T : ℝ), 1 ≤ p → 0 ≤ T →
      @HomeomorphicToFrechet (Geometric n p T) (variationTopology n p T) := by
  sorry

end OMA.S_mo_337031
