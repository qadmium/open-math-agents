import Mathlib

/-!
# Complete Lorentz metric on (compact) manifolds

Source: https://mathoverflow.net/questions/404715
Credit: @qadmium
Conventions: connected smooth manifolds without boundary, as in the question's
opening existence criterion. The signature has one negative direction, as in
https://arxiv.org/abs/math/0604265 §2. Completeness includes all causal types
(https://arxiv.org/abs/math/0610144 §3.1). Smooth ODE uniqueness makes this
equivalent to a global affinely parametrized geodesic for each initial vector.
The compact case uses the rational Euler characteristic.
-/

namespace OMA.S_mo_404715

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

abbrev Atlas (n : ℕ) (X : Type) [TopologicalSpace X] :=
  X → OpenPartialHomeomorph X (Point n)

def SmoothAtlas {n : ℕ} {X : Type} [TopologicalSpace X] (A : Atlas n X) : Prop :=
  (∀ a, a ∈ (A a).source) ∧
    ∀ a b x, x ∈ (A a).source → x ∈ (A b).source →
      ContDiffAt ℝ ∞ (fun u => A b ((A a).symm u)) (A a x)

def IndexOne (d : ℕ) (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : Prop :=
  ∃ B : Point (d + 1) ≃ₗ[ℝ] Point (d + 1), ∀ v w,
    (∑ i, ∑ j, g i j * v i * w j) =
      -(B v 0) * B w 0 + ∑ i : Fin d, B v i.succ * B w i.succ

def LorentzMetric {X : Type} [TopologicalSpace X] (d : ℕ)
    (A : Atlas (d + 1) X) (g : X → Coefficients (d + 1)) : Prop :=
  (∀ a i j, ContDiffOn ℝ ∞ (fun u => g a u i j) (A a).target) ∧
  (∀ a, ∀ u ∈ (A a).target, IndexOne d (g a u)) ∧
  ∀ a b x, x ∈ (A a).source → x ∈ (A b).source →
    let F := fun u => A b ((A a).symm u)
    ∀ i j, g a (A a x) i j =
      ∑ k, ∑ l, g b (A b x) k l *
        partialAt (fun u => F u k) (A a x) i * partialAt (fun u => F u l) (A a x) j

def GeodesicallyComplete {n : ℕ} {X : Type} [TopologicalSpace X]
    (A : Atlas n X) (g : X → Coefficients n) : Prop :=
  ∀ x : X, ∀ v : Point n, ∃ c : ℝ → X,
    Continuous c ∧ c 0 = x ∧ deriv (fun t => A x (c t)) 0 = v ∧
    ∀ t : ℝ, ∀ a, c t ∈ (A a).source →
      let y := fun s => A a (c s)
      ContDiffAt ℝ ∞ y t ∧ ∀ k : Fin n,
        deriv (deriv y) t k +
          (∑ i, ∑ j, christoffel (g a) (y t) k i j * deriv y t i * deriv y t j) = 0

open AlgebraicTopology CategoryTheory

noncomputable abbrev BettiSpace (Y : Type) [TopologicalSpace Y] (k : ℕ) :=
  ((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of Y)

def EulerZero (n : ℕ) (M : Type) [TopologicalSpace M] : Prop :=
  (∑ k ∈ Finset.range (n + 1),
    (-1 : ℤ) ^ k * (Module.finrank ℚ (BettiSpace M k) : ℤ)) = 0

theorem main :
    ∀ (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [ConnectedSpace M] (A : Atlas (d + 1) M),
      SmoothAtlas A →
      ((CompactSpace M ∧ EulerZero (d + 1) M) ∨ ¬ CompactSpace M) →
      ∃ g : M → Coefficients (d + 1), LorentzMetric d A g ∧ GeodesicallyComplete A g := by
  sorry

end OMA.S_mo_404715
