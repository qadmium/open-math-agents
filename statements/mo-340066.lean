import Mathlib

/-!
# A Calabi-Yau manifold with finite simple fundamental group?

Source: https://mathoverflow.net/questions/340066
Credit: @qadmium
Conventions: the question uses the compact Kähler definition with torsion c₁,
in arbitrary complex dimension. A₅ is an example of the requested group type.
The first Chern class of the holomorphic tangent bundle equals that of its
determinant line. Under classification of topological complex line bundles by
integral H², torsion means some positive tensor power admits a nowhere-zero
continuous section. The chart coefficients below transform by that power of
the Jacobian determinant. See https://people.ucsc.edu/~rmont/classes/RiemSurfaces/2013/lectures/lineBundles.pdf (1.1).
-/

namespace OMA.S_mo_340066

open scoped ContDiff

abbrev Coordinate (n : ℕ) := Fin n → ℂ
abbrev Atlas (n : ℕ) (X : Type) [TopologicalSpace X] :=
  X → OpenPartialHomeomorph X (Coordinate n)
abbrev RealTwoForm (n : ℕ) :=
  ContinuousAlternatingMap ℝ (Coordinate n) ℝ (Fin 2)

variable {n : ℕ} {X : Type} [TopologicalSpace X]

def ComplexAtlas (A : Atlas n X) : Prop :=
  (∀ a, a ∈ (A a).source) ∧
    ∀ a b x, x ∈ (A a).source → x ∈ (A b).source →
      DifferentiableAt ℂ (fun u => A b ((A a).symm u)) (A a x)

def HasKahlerForm (B : Atlas n X) : Prop :=
  ∃ F : X → Coordinate n → RealTwoForm n,
    (∀ a, ContDiffOn ℝ ∞ (F a) (B a).target) ∧
    (∀ a b x, x ∈ (B a).source → x ∈ (B b).source →
      let T := fun u => B b ((B a).symm u)
      F a (B a x) = (F b (B b x)).compContinuousLinearMap (fderiv ℝ T (B a x))) ∧
    ∀ a, ∀ u ∈ (B a).target,
      extDeriv (F a) u = 0 ∧
      (∀ v w, F a u ![Complex.I • v, Complex.I • w] = F a u ![v, w]) ∧
      ∀ v, v ≠ 0 → 0 < F a u ![v, Complex.I • v]

def TorsionFirstChern (A : Atlas n X) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ s : X → X → ℂ,
    (∀ a, ContinuousOn (s a) (A a).source) ∧
    (∀ a, ∀ x ∈ (A a).source, s a x ≠ 0) ∧
    ∀ a b x, x ∈ (A a).source → x ∈ (A b).source →
      let T := fun u => A b ((A a).symm u)
      s b x = (LinearMap.det (fderiv ℂ T (A a x)).toLinearMap) ^ m * s a x

theorem main :
    ∃ (d : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : SecondCountableTopology M) (_ : CompactSpace M) (_ : ConnectedSpace M)
      (A : Atlas d M) (x : M),
      ComplexAtlas A ∧ HasKahlerForm A ∧ TorsionFirstChern A ∧
      Finite (FundamentalGroup M x) ∧ IsSimpleGroup (FundamentalGroup M x) ∧
      ¬ IsCyclic (FundamentalGroup M x) := by
  sorry

end OMA.S_mo_340066
