import Mathlib

/-!
# Topology of Brody hyperbolic manifolds

Source: https://mathoverflow.net/questions/372825
Credit: @qadmium
Brody hyperbolicity means every entire curve is constant (arXiv:2308.13240, §1, with empty exceptional set).
Projectivity is given by a holomorphic embedding into some complex projective space:
the homogeneous representatives need only have holomorphic ratios on the affine charts.
An injective immersion of the compact source is an embedding. The product decomposition
is topological; no smooth or complex structure on the other manifold P is required.
-/

namespace OMA.S_mo_372825

abbrev Coord (n : ℕ) := Fin n → ℂ
abbrev Atlas (n : ℕ) (X : Type) [TopologicalSpace X] :=
  X → OpenPartialHomeomorph X (Coord n)

abbrev SphereTwo := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

variable {n : ℕ} {X : Type} [TopologicalSpace X]

def ComplexAtlas (A : Atlas n X) : Prop :=
  (∀ x : X, x ∈ (A x).source) ∧
  ∀ i j x : X, x ∈ (A i).source → x ∈ (A j).source →
    DifferentiableAt ℂ (fun z => A j ((A i).symm z)) (A i x)

def Projective (A : Atlas n X) : Prop :=
  ∃ (r : ℕ) (Z : X → Fin (r + 1) → ℂ),
    (∀ x, ∃ j, Z x j ≠ 0) ∧
    (∀ x y, ∀ a : ℂ, a ≠ 0 → (∀ j, Z x j = a * Z y j) → x = y) ∧
    ∀ j, IsOpen {x | Z x j ≠ 0} ∧
      ∀ i x, x ∈ (A i).source → Z x j ≠ 0 →
        let ratio := fun z : Coord n => fun k =>
          Z ((A i).symm z) k / Z ((A i).symm z) j
        DifferentiableAt ℂ ratio (A i x) ∧ Function.Injective (fderiv ℂ ratio (A i x))

def BrodyHyperbolic (A : Atlas n X) : Prop :=
  ∀ f : ℂ → X, Continuous f →
    (∀ i z, f z ∈ (A i).source → DifferentiableAt ℂ (fun u => A i (f u)) z) →
    ∀ z, f z = f 0

theorem main :
    ∃ (n : ℕ) (X : Type) (_topX : TopologicalSpace X),
      T2Space X ∧ CompactSpace X ∧ SimplyConnectedSpace X ∧
      ∃ A : Atlas n X, ComplexAtlas A ∧ Projective A ∧ BrodyHyperbolic A ∧
        ∃ (d : ℕ) (P : Type) (_topP : TopologicalSpace P),
          T2Space P ∧ Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d)) P) ∧
          Nonempty (X ≃ₜ P × SphereTwo) := by
  sorry

end OMA.S_mo_372825
