import Mathlib

/-!
# Gromov's compactness theorem for manifolds with boundary

Source: https://mathoverflow.net/questions/212452
Credit: @qadmium
Conventions: Perales, arXiv:1310.0850, Thm. 3.6, with the upper bound on II removed.
Use Wong's outward normal convention (arXiv:0711.3483, Notations and Conventions).
On a smooth double, extend the metric smoothly and take h to be signed distance near
the boundary, negative inside. Conversely a unit conormal on the zero level makes
this a smooth domain, with II given by the restricted Hessian. Midpoints and local
length comparisons use intrinsic distances even on the boundary. The two choices
of the flag cover the Ricci question and its sectional variant.
-/

namespace OMA.S_mo_212452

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
        partialAt (fun u => F u k) (A a x) i * partialAt (fun u => F u l) (A a x) j)

noncomputable def innerAt {n : ℕ} (g : Coefficients n) (x u v : Point n) : ℝ :=
  ∑ i, ∑ j, g x i j * u i * v j

def CurvatureLower {n : ℕ} (sectional : Bool) (K : ℝ) (g : Coefficients n)
    (x : Point n) : Prop :=
  if sectional then
    ∀ v w : Point n,
      K * (innerAt g x v v * innerAt g x w w - innerAt g x v w ^ 2) ≤
        ∑ l, ∑ i, ∑ j, ∑ k, curvatureComponent g x l i j k * v i * w j * w k *
          (∑ a, g x l a * v a)
  else
    ∀ v : Point n, K * innerAt g x v v ≤
      ∑ j, ∑ k, (∑ i, curvatureComponent g x i i j k) * v j * v k

def BoundaryLower {n : ℕ} (g : Coefficients n) (h : Point n → ℝ)
    (x : Point n) (b : ℝ) : Prop :=
  (∑ i, ∑ j, (g x)⁻¹ i j * partialAt h x i * partialAt h x j) = 1 ∧
  ∀ v : Point n, fderiv ℝ h x v = 0 →
    b * innerAt g x v v ≤ ∑ i, ∑ j, v i * v j *
      (partialAt (fun y => partialAt h y j) x i -
        ∑ k, christoffel g x k i j * partialAt h x k)

def RealizesDomain (n : ℕ) (sectional : Bool) (K b : ℝ) (X : Type) [MetricSpace X] : Prop :=
  ∃ (M : Type) (_ : MetricSpace M) (_ : CompactSpace M)
      (A : Atlas n M) (g : M → Coefficients n) (h : M → ℝ) (e : X → M),
    Riemannian A g ∧
    (∀ a, ContDiffOn ℝ ∞ (h ∘ (A a).symm) (A a).target) ∧
    (∃ z, h z = 0) ∧ Topology.IsEmbedding e ∧ Set.range e = {z | h z ≤ 0} ∧
    (∀ a z, z ∈ (A a).source →
      (h z ≤ 0 → CurvatureLower sectional K (g a) (A a z)) ∧
      (h z = 0 → BoundaryLower (g a) (h ∘ (A a).symm) (A a z) b)) ∧
    (∀ x y : X, ∃ z : X, dist x z = dist x y / 2 ∧ dist z y = dist x y / 2) ∧
    ∀ a x, e x ∈ (A a).source → ∀ ε : ℝ, 0 < ε →
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ e ⁻¹' (A a).source ∧
        ∀ y ∈ U, ∀ z ∈ U,
          let r := normAt (g a) (A a (e x)) (A a (e y) - A a (e z))
          dist y z ≤ (1 + ε) * r ∧ r ≤ (1 + ε) * dist y z

open Filter Topology

theorem main :
    ∀ (sectional : Bool) (n : ℕ), 1 ≤ n → ∀ K b D : ℝ,
      ∀ (X : ℕ → Type) [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
        [∀ i, Nonempty (X i)],
        (∀ i, RealizesDomain n sectional K b (X i) ∧
          Metric.diam (Set.univ : Set (X i)) ≤ D) →
        ∃ (s : ℕ → ℕ) (_ : StrictMono s) (Y : Type) (_ : MetricSpace Y)
          (_ : CompactSpace Y) (_ : Nonempty Y),
          Tendsto (fun i => GromovHausdorff.ghDist (X (s i)) Y) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_212452
