import Mathlib

/-!
# Gromov Hausdorff limit and Ricci flow

Source: https://mathoverflow.net/questions/257697
Credit: @qadmium
Conventions: the unnormalized Ricci flow on a connected closed manifold, with finite
maximal time T. The second question adds a uniform diameter bound. Compact
time slices with exact midpoints have their length metric, identified locally
by the metric tensor. The limit need not be a manifold. For the 3D case see
https://arxiv.org/abs/2606.13301, Theorem 1.1.
-/

namespace OMA.S_mo_257697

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

def RicciFlow {n : ℕ} {X : Type} [TopologicalSpace X] (A : Atlas n X)
    (T : ℝ) (g : ℝ → X → Coefficients n) : Prop :=
  (∀ t ∈ Set.Ico 0 T, SmoothMetric A (g t)) ∧
  (∀ a i j, ContDiffOn ℝ ∞ (fun w : ℝ × Point n => g w.1 a w.2 i j)
    (Set.Ico 0 T ×ˢ (A a).target)) ∧
  ∀ t ∈ Set.Ico 0 T, ∀ a u, u ∈ (A a).target → ∀ j k,
    HasDerivWithinAt (fun s => g s a u j k)
      (-2 * ∑ i, curvatureComponent (g t a) u i i j k) (Set.Ico 0 T) t

def MaximalAt {n : ℕ} {X : Type} [TopologicalSpace X] (A : Atlas n X)
    (T : ℝ) (g : ℝ → X → Coefficients n) : Prop :=
  RicciFlow A T g ∧ ¬ ∃ (S : ℝ) (h : ℝ → X → Coefficients n), T < S ∧
    RicciFlow A S h ∧ ∀ t ∈ Set.Ico 0 T, ∀ a u, u ∈ (A a).target → h t a u = g t a u

noncomputable def normAt {n : ℕ} (g : Coefficients n) (x v : Point n) : ℝ :=
  Real.sqrt (∑ i, ∑ j, g x i j * v i * v j)

def IntrinsicDistance {n : ℕ} {X : Type} [TopologicalSpace X] (A : Atlas n X)
    (g : X → Coefficients n) (Y : Type) [MetricSpace Y] : Prop :=
  (∀ x y : Y, ∃ z : Y, dist x z = dist x y / 2 ∧ dist z y = dist x y / 2) ∧
  ∃ F : X ≃ₜ Y, ∀ a x, x ∈ (A a).source → ∀ ε : ℝ, 0 < ε →
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ (A a).source ∧
      ∀ y ∈ U, ∀ z ∈ U,
        let r := normAt (g a) (A a x) (A a y - A a z)
        dist (F y) (F z) ≤ (1 + ε) * r ∧ r ≤ (1 + ε) * dist (F y) (F z)

open Filter Topology

def LimitQuestion (assumeDiameterBound : Bool) : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (A : Atlas n X) (T : ℝ) (g : ℝ → X → Coefficients n),
    SmoothAtlas A → 0 < T → MaximalAt A T g →
    ∀ (Y : ℝ → Type) [∀ t, MetricSpace (Y t)] [∀ t, CompactSpace (Y t)] [∀ t, Nonempty (Y t)],
      (∀ t ∈ Set.Ico 0 T, IntrinsicDistance A (g t) (Y t)) →
      (assumeDiameterBound = true → ∃ D : ℝ, ∀ t ∈ Set.Ico 0 T,
        Metric.diam (Set.univ : Set (Y t)) ≤ D) →
      ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z) (_ : Nonempty Z),
        Tendsto (fun t => GromovHausdorff.ghDist (Y t) Z) (𝓝[<] T) (𝓝 0)

theorem main : LimitQuestion false ∧ LimitQuestion true := by
  sorry

end OMA.S_mo_257697
