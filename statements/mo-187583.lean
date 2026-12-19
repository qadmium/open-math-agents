import Mathlib

/-!
# Topology of the space of foliations on a 3-manifold

Source: https://mathoverflow.net/questions/187583
Credit: @qadmium
The weak homotopy equivalence question for the full inclusion (compare Eynard-Bontemps, arXiv:1404.5884, p.3). An ambient orientation and a positive conormal determine the plane orientation. Normalize separately in each oriented chart. Frobenius says exactly that the exterior derivative of a defining form vanishes on the plane. Families are continuous in the C∞ topology, with derivatives taken only in space. The relative disk criterion tests all homotopy groups and path components, including the disk of dimension zero.
-/

namespace OMA.S_mo_187583

open Set
open scoped ContDiff Manifold

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Conormals (M : Type) := M → E → E →L[ℝ] ℝ

variable {M : Type} [TopologicalSpace M] [ChartedSpace E M]

def PositiveCharts (M : Type) [TopologicalSpace M] [ChartedSpace E M] : Prop :=
  ∀ a b x : M, x ∈ (chartAt E a).source → x ∈ (chartAt E b).source →
    let T := fun y => chartAt E b ((chartAt E a).symm y)
    0 < LinearMap.det (fderiv ℝ T (chartAt E a x)).toLinearMap

def PlaneField (p : Conormals M) : Prop :=
  (∀ a, ContDiffOn ℝ ∞ (p a) (chartAt E a).target) ∧
  (∀ a y, y ∈ (chartAt E a).target → ‖p a y‖ = 1) ∧
  (∀ a y, y ∉ (chartAt E a).target → p a y = 0) ∧
  ∀ a b x : M, x ∈ (chartAt E a).source → x ∈ (chartAt E b).source →
    let T := fun y => chartAt E b ((chartAt E a).symm y)
    ∃ c : ℝ, 0 < c ∧ ∀ u : E,
      p b (chartAt E b x) (fderiv ℝ T (chartAt E a x) u) = c * p a (chartAt E a x) u

def Foliated (p : Conormals M) : Prop :=
  ∀ a, ∀ y ∈ (chartAt E a).target, ∀ u v : E, p a y u = 0 → p a y v = 0 →
    fderiv ℝ (p a) y u v = fderiv ℝ (p a) y v u

def ContinuousFamily {P : Type} [TopologicalSpace P] (p : P → Conormals M) : Prop :=
  (∀ z, PlaneField (p z)) ∧
  ∀ (a : M) (k : ℕ), ContinuousOn
    (fun w : P × E => iteratedFDeriv ℝ k (p w.1 a) w.2)
    (univ ×ˢ (chartAt E a).target)

abbrev Disk (d : ℕ) := ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)

theorem main :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M],
      PositiveCharts M →
      ∀ (d : ℕ) (p : Disk d → Conormals M), ContinuousFamily p →
        (∀ x : Disk d, ‖x.val‖ = 1 → Foliated (p x)) →
        ∃ H : unitInterval × Disk d → Conormals M, ContinuousFamily H ∧
          (∀ x, H (0, x) = p x) ∧
          (∀ t, ∀ x : Disk d, ‖x.val‖ = 1 → H (t, x) = p x) ∧
          ∀ x, Foliated (H (1, x)) := by
  sorry

end OMA.S_mo_187583
