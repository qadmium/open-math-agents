import Mathlib

/-!
# Almost-Kahler Einstein four manifolds

Source: https://mathoverflow.net/questions/57442
Credit: @qadmium
Conventions: Revisions 6 and 7: compact, and odd degree. Real dimension four. Use the compatible triple with closed fundamental form g(J·,·) as in Apostolov and Draghici, arXiv:math/0302152, (1). No integrability of J or sign of the Einstein constant is assumed. Betti numbers are the dimensions of rational singular homology.
-/

namespace OMA.S_mo_57442

open scoped ContDiff

abbrev Point (n : ℕ) := Fin n → ℝ
abbrev Coefficients (n : ℕ) := Point n → Matrix (Fin n) (Fin n) ℝ
noncomputable def partialAt {n : ℕ} (f : Point n → ℝ) (x : Point n) (i : Fin n) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

noncomputable def christoffel {n : ℕ} (g : Coefficients n) (x : Point n)
    (l i j : Fin n) : ℝ :=
  (∑ k, (g x)⁻¹ l k *
    (partialAt (fun y => g y j k) x i + partialAt (fun y => g y i k) x j -
      partialAt (fun y => g y i j) x k)) / 2

noncomputable def curvatureComponent {n : ℕ} (g : Coefficients n) (x : Point n)
    (l i j k : Fin n) : ℝ :=
  partialAt (fun y => christoffel g y l j k) x i -
  partialAt (fun y => christoffel g y l i k) x j +
  ∑ a, (christoffel g x l i a * christoffel g x a j k -
    christoffel g x l j a * christoffel g x a i k)

abbrev Atlas (n : ℕ) (X : Type) [TopologicalSpace X] :=
  X → OpenPartialHomeomorph X (Point n)

def SmoothAtlas {n : ℕ} {X : Type} [TopologicalSpace X] (A : Atlas n X) : Prop :=
  (∀ a, a ∈ (A a).source) ∧
    ∀ a b x, x ∈ (A a).source → x ∈ (A b).source →
      ContDiffAt ℝ ∞ (fun u => A b ((A a).symm u)) (A a x)

def SmoothMetric {n : ℕ} {X : Type} [TopologicalSpace X]
    (A : Atlas n X) (g : X → Coefficients n) : Prop :=
  (∀ a i j, ContDiffOn ℝ ∞ (fun u => g a u i j) (A a).target) ∧
  (∀ a u, u ∈ (A a).target → (g a u).PosDef) ∧
  ∀ a b x, x ∈ (A a).source → x ∈ (A b).source →
    let F := fun u => A b ((A a).symm u)
    ∀ i j, g a (A a x) i j =
      ∑ k, ∑ l, g b (A b x) k l *
        partialAt (fun u => F u k) (A a x) i * partialAt (fun u => F u l) (A a x) j

variable {X : Type} [TopologicalSpace X]

def Einstein (A : Atlas 4 X) (g : X → Coefficients 4) : Prop :=
  ∃ c : ℝ, ∀ a, ∀ u ∈ (A a).target, ∀ j k,
    (∑ i, curvatureComponent (g a) u i i j k) = c * g a u j k

def AlmostKahler (A : Atlas 4 X) (g : X → Coefficients 4) : Prop :=
  ∃ J : X → Coefficients 4,
    (∀ a i j, ContDiffOn ℝ ∞ (fun u => J a u i j) (A a).target) ∧
    (∀ a b x, x ∈ (A a).source → x ∈ (A b).source →
      let T := fun u => A b ((A a).symm u)
      let D := fderiv ℝ T (A a x)
      ∀ v, D ((J a (A a x)).mulVec v) = (J b (A b x)).mulVec (D v)) ∧
    ∀ a, ∀ u ∈ (A a).target,
      J a u * J a u = -1 ∧
      (J a u).transpose * g a u * J a u = g a u ∧
      let F := fun v => (J a v).transpose * g a v
      ∀ i j k, partialAt (fun v => F v j k) u i + partialAt (fun v => F v k i) u j +
        partialAt (fun v => F v i j) u k = 0

open AlgebraicTopology CategoryTheory

noncomputable abbrev BettiSpace (Y : Type) [TopologicalSpace Y] (k : ℕ) :=
  ((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of Y)

theorem main :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      (A : Atlas 4 M) (g : M → Coefficients 4),
      SmoothAtlas A → SmoothMetric A g → AlmostKahler A g → Einstein A g →
      ∀ k : ℕ, Odd k → ∃ r : ℕ, Nonempty ((BettiSpace M k) ≃ₗ[ℚ] (Fin (2 * r) → ℚ)) := by
  sorry

end OMA.S_mo_57442
