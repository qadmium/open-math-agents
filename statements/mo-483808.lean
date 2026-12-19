import Mathlib

/-!
# Harmonic map in the homotopy class of the identity map

Source: https://mathoverflow.net/questions/483808
Credit: @qadmium
Conventions: The hyperbolic metric is on the domain. The target is the same smooth manifold
with an arbitrary smooth Riemannian metric. For the tension field see Daskalopoulos
and Mese, Notes on Harmonic Maps, https://arxiv.org/abs/2301.04190, Definition 1.5 and (1.3).
-/

namespace OMA.S_mo_483808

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

def Oriented {n : ℕ} {X : Type} [TopologicalSpace X] (A : Atlas n X) : Prop :=
  ∀ a b x, x ∈ (A a).source → x ∈ (A b).source →
    0 < (Matrix.of (fun i j : Fin n =>
      partialAt (fun u => A b ((A a).symm u) i) (A a x) j)).det

def Hyperbolic {n : ℕ} {X : Type} [TopologicalSpace X]
    (A : Atlas n X) (h : X → Coefficients n) : Prop :=
  ∀ a u, u ∈ (A a).target → ∀ l i j k : Fin n,
    curvatureComponent (h a) u l i j k =
      (if l = j then h a u i k else 0) - (if l = i then h a u j k else 0)

def Harmonic {n : ℕ} {X : Type} [TopologicalSpace X]
    (A : Atlas n X) (h g : X → Coefficients n) (f : C(X, X)) : Prop :=
  ∀ a b x, x ∈ (A a).source → f x ∈ (A b).source →
    let F := fun u => A b (f ((A a).symm u))
    let v := A a x
    ContDiffAt ℝ ∞ F v ∧ ∀ l : Fin n,
      (∑ i, ∑ j, (h a v)⁻¹ i j *
        (partialAt (fun u => partialAt (fun y => F y l) u j) v i -
          (∑ k, christoffel (h a) v k i j * partialAt (fun u => F u l) v k) +
          ∑ s, ∑ t, christoffel (g b) (F v) l s t *
            partialAt (fun u => F u s) v i * partialAt (fun u => F u t) v j)) = 0

theorem main :
    ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      (A : Atlas n X), SmoothAtlas A → Oriented A →
      ∀ h g : X → Coefficients n, SmoothMetric A h → Hyperbolic A h → SmoothMetric A g →
        ∃ f : C(X, X), ContinuousMap.Homotopic (ContinuousMap.id X) f ∧ Harmonic A h g f := by
  sorry

end OMA.S_mo_483808
