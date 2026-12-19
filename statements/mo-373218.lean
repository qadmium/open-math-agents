import Mathlib

/-!
# Exotic smooth structures on Fano manifolds

Source: https://mathoverflow.net/questions/373218
Credit: @qadmium
Conventions: complex projective manifolds, with no orientation condition on the homeomorphism or the diffeomorphism. Pull the second atlas back along any given homeomorphism; the complex dimensions agree by invariance of dimension. The diffeomorphism sought need not be this identification.
A positive power of the determinant of the holomorphic tangent bundle gives a projective embedding. Its section coefficients transform by the Jacobian determinant to that power. The coordinate ratios give an immersion; compactness and separation of points give an embedding. See the question’s reference, arXiv:1707.05657, Theorem 1.5, for results under additional restrictions.
-/

namespace OMA.S_mo_373218

open scoped ContDiff

abbrev Coord (n : ℕ) := Fin n → ℂ
abbrev Atlas (n : ℕ) (X : Type) [TopologicalSpace X] :=
  X → OpenPartialHomeomorph X (Coord n)
abbrev LocalFunctions (n : ℕ) (X : Type) := X → Coord n → ℂ

variable {n : ℕ} {X : Type} [TopologicalSpace X]

def ComplexAtlas (A : Atlas n X) : Prop :=
  (∀ x : X, x ∈ (A x).source) ∧
  ∀ i j x : X, x ∈ (A i).source → x ∈ (A j).source →
    DifferentiableAt ℂ (fun z => A j ((A i).symm z)) (A i x)

def AnticanonicalSection (A : Atlas n X) (m : ℕ) (s : LocalFunctions n X) : Prop :=
  (∀ i, DifferentiableOn ℂ (s i) (A i).target) ∧
  (∀ i z, z ∉ (A i).target → s i z = 0) ∧
  ∀ i j x : X, x ∈ (A i).source → x ∈ (A j).source →
    let T := fun z => A j ((A i).symm z)
    s j (A j x) = s i (A i x) * LinearMap.det (fderiv ℂ T (A i x)).toLinearMap ^ m

def Fano (A : Atlas n X) : Prop :=
  ComplexAtlas A ∧
  ∃ (m r : ℕ) (s : Fin (r + 1) → LocalFunctions n X),
    0 < m ∧ (∀ j, AnticanonicalSection A m (s j)) ∧
    (∀ x y : X, ∀ a : ℂ, a ≠ 0 →
      (∀ j, s j x (A x x) = a * s j y (A y y)) → x = y) ∧
    ∀ x : X, ∃ j : Fin (r + 1), s j x (A x x) ≠ 0 ∧
      Function.Injective (fderiv ℂ
        (fun z : Coord n => fun k => s k x z / s j x z) (A x x))

def SmoothMap (A B : Atlas n X) (f : X → X) : Prop :=
  ∀ i j x : X, x ∈ (A i).source → f x ∈ (B j).source →
    ContDiffAt ℝ ∞ (fun z => B j (f ((A i).symm z))) (A i x)

theorem main :
    ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X]
      [CompactSpace X] [ConnectedSpace X] (A B : Atlas n X),
      Fano A → Fano B →
        ∃ f : X ≃ₜ X, SmoothMap A B f ∧ SmoothMap B A f.symm := by
  sorry

end OMA.S_mo_373218
