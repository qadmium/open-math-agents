import Mathlib

/-!
# Connectedness of the space of negatively curved metrics of a compact 3-manifold

Source: https://mathoverflow.net/questions/483679
Credit: @qadmium
Conventions: smooth topology on the full space of smooth metrics, as in
Farrell and Ontaneda, https://arxiv.org/abs/math/0607367, Section 0.
Strict negativity is open in the C² topology by compactness. Thus the space is
locally path connected; connectedness is tested on pairs of metrics, including
vacuously when there are none. No quotient by diffeomorphisms or flow is imposed.
-/

namespace OMA.S_mo_483679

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

noncomputable def sectionalNumerator {n : ℕ} (g : Coefficients n) (x u v : Point n) : ℝ :=
  ∑ l, (∑ a, g x l a * u a) *
    (∑ i, ∑ j, ∑ k, u i * v j * v k * curvatureComponent g x l i j k)

def NegativelyCurved {X : Type} [TopologicalSpace X]
    (A : Atlas 3 X) (g : X → Coefficients 3) : Prop :=
  SmoothMetric A g ∧
    ∀ a, ∀ x ∈ (A a).target, ∀ u v : Point 3,
      (∀ r s : ℝ, r • u + s • v = 0 → r = 0 ∧ s = 0) →
      sectionalNumerator (g a) x u v < 0

def SmoothPath {X : Type} [TopologicalSpace X]
    (A : Atlas 3 X) (P : unitInterval → X → Coefficients 3) : Prop :=
  ∀ (a : X) (i j : Fin 3) (k : ℕ),
    ContinuousOn (fun z : unitInterval × Point 3 =>
      iteratedFDeriv ℝ k (fun x => P z.1 a x i j) z.2)
      (Set.univ ×ˢ (A a).target)

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      (A : Atlas 3 X), SmoothAtlas A →
      ∀ g h : X → Coefficients 3, NegativelyCurved A g → NegativelyCurved A h →
        ∃ P : unitInterval → X → Coefficients 3,
          P 0 = g ∧ P 1 = h ∧ SmoothPath A P ∧
          ∀ t, NegativelyCurved A (P t) := by
  sorry

end OMA.S_mo_483679
