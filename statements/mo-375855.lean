import Mathlib

/-!
# Kähler forms on open manifolds

Source: https://mathoverflow.net/questions/375855
Credit: @qadmium
Conventions: The title question as restored in revision 3. Open means without boundary and without compact components. The initial complex atlas presents the underlying smooth structure. The other atlas must agree only as a real smooth atlas, as clarified in the comments. No completeness assumption is made.
-/

namespace OMA.S_mo_375855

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

def SameSmoothStructure (A B : Atlas n X) : Prop :=
  ∀ a b x, x ∈ (A a).source → x ∈ (B b).source →
    ContDiffAt ℝ ∞ (fun u => B b ((A a).symm u)) (A a x) ∧
    ContDiffAt ℝ ∞ (fun u => A a ((B b).symm u)) (B b x)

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

theorem main :
    ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X],
      (∀ x : X, ¬ IsCompact (connectedComponent x)) →
      ∀ A : Atlas n X, ComplexAtlas A →
        ∃ B : Atlas n X, ComplexAtlas B ∧ SameSmoothStructure A B ∧ HasKahlerForm B := by
  sorry

end OMA.S_mo_375855
