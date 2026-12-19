import Mathlib

/-!
# Gromov-Hausdorff and Lipschitz convergence of a non-collapsing sequence of manifolds with Ricci curvature bounded below

Source: https://mathoverflow.net/questions/133389
Credit: @qadmium
Conventions: Use the diffeomorphisms in the question's parenthetical clarification.
For compact spaces, exact midpoints give a length metric. The local two-sided
comparisons identify its lengths with those from the smooth metric tensor.
The common dimension includes the limit. Only the approximants have a Ricci hypothesis.
-/

namespace OMA.S_mo_133389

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

abbrev Atlas (n : ℕ) (X : Type) [MetricSpace X] :=
  X → OpenPartialHomeomorph X (Point n)

noncomputable def normAt {n : ℕ} (g : Coefficients n) (x v : Point n) : ℝ :=
  Real.sqrt (∑ i, ∑ j, g x i j * v i * v j)

def ChartSmooth {n : ℕ} {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (A : Atlas n X) (B : Atlas n Y) (f : X → Y) : Prop :=
  ∀ a b x, x ∈ (A a).source → f x ∈ (B b).source →
    ContDiffAt ℝ ∞ (fun u => B b (f ((A a).symm u))) (A a x)

def Riemannian {n : ℕ} {X : Type} [MetricSpace X]
    (A : Atlas n X) (g : X → Coefficients n) : Prop :=
  (∀ a, a ∈ (A a).source) ∧ ChartSmooth A A id ∧
  (∀ a i j, ContDiffOn ℝ ∞ (fun u => g a u i j) (A a).target) ∧
  (∀ a u, u ∈ (A a).target → (g a u).PosDef) ∧
  (∀ a b x, x ∈ (A a).source → x ∈ (A b).source →
    let F := fun u => A b ((A a).symm u)
    ∀ i j, g a (A a x) i j =
      ∑ k, ∑ l, g b (A b x) k l *
        partialAt (fun u => F u k) (A a x) i * partialAt (fun u => F u l) (A a x) j) ∧
  (∀ a x, x ∈ (A a).source → ∀ ε : ℝ, 0 < ε →
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ (A a).source ∧
      ∀ y ∈ U, ∀ z ∈ U,
        let r := normAt (g a) (A a x) (A a y - A a z)
        dist y z ≤ (1 + ε) * r ∧ r ≤ (1 + ε) * dist y z) ∧
  ∀ x y : X, ∃ z : X, dist x z = dist x y / 2 ∧ dist z y = dist x y / 2

def RicciLower {n : ℕ} {X : Type} [MetricSpace X]
    (A : Atlas n X) (g : X → Coefficients n) : Prop :=
  ∀ a u, u ∈ (A a).target → ∀ v : Point n,
    (1 - (n : ℝ)) * (∑ i, ∑ j, g a u i j * v i * v j) ≤
      ∑ j, ∑ k, (∑ i, curvatureComponent (g a) u i i j k) * v j * v k

def NearIsometry {n : ℕ} {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (A : Atlas n X) (B : Atlas n Y) (ε : ℝ) : Prop :=
  ∃ F : X ≃ₜ Y, ChartSmooth A B F ∧ ChartSmooth B A F.symm ∧
    ∀ x y : X, dist (F x) (F y) ≤ (1 + ε) * dist x y ∧
      dist x y ≤ (1 + ε) * dist (F x) (F y)

open Filter Topology

theorem main :
    ∃ (n : ℕ) (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : Nonempty X)
      (A : Atlas n X) (g : X → Coefficients n)
      (Y : ℕ → Type) (_ : ∀ i, MetricSpace (Y i)) (_ : ∀ i, CompactSpace (Y i))
      (_ : ∀ i, Nonempty (Y i)) (B : ∀ i, Atlas n (Y i)) (h : ∀ i, Y i → Coefficients n),
    Riemannian A g ∧ (∀ i, Riemannian (B i) (h i) ∧ RicciLower (B i) (h i)) ∧
    Tendsto (fun i => GromovHausdorff.ghDist (Y i) X) atTop (𝓝 0) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ i ≥ N, ¬ NearIsometry (B i) A ε := by
  sorry

end OMA.S_mo_133389
