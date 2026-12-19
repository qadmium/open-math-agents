import Mathlib

/-!
# Is there a fiber bundle for Alexandrov spaces collapsing to a manifold?

Source: https://mathoverflow.net/questions/294150
Credit: @qadmium
The final question is existential for all sufficiently large indices. No empty-boundary assumption is placed on the approximants (compare Jiang–Yao, arXiv:2612.03920v1, Theorem 1.1). Four-point comparison follows Kapovitch–Lebedeva–Petrunin, arXiv:2607.12842, Definition 1.2. In compact spaces exact midpoints give geodesics. Local comparisons identify the intrinsic distance of the smooth limit.
-/

namespace OMA.S_mo_294150

open scoped ContDiff

abbrev Point (n : ℕ) := Fin n → ℝ
abbrev Coefficients (n : ℕ) := Point n → Matrix (Fin n) (Fin n) ℝ
noncomputable def partialAt {n : ℕ} (f : Point n → ℝ) (x : Point n) (i : Fin n) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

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

open Filter Topology

def HasMidpoints (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ z : X, dist x z = dist x y / 2 ∧ dist z y = dist x y / 2

def ClosedRiemannian (m : ℕ) (Y : Type) [MetricSpace Y] : Prop :=
  HasMidpoints Y ∧
  ∃ (A : Atlas m Y) (g : Y → Coefficients m), Riemannian A g ∧
    ∀ a x, x ∈ (A a).source → ∀ ε : ℝ, 0 < ε →
      ∃ U : Set Y, IsOpen U ∧ x ∈ U ∧ U ⊆ (A a).source ∧
        ∀ y ∈ U, ∀ z ∈ U,
          let r := normAt (g a) (A a x) (A a y - A a z)
          dist y z ≤ (1 + ε) * r ∧ r ≤ (1 + ε) * dist y z

noncomputable def comparisonAngle (k a b c : ℝ) : ℝ :=
  Real.arccos (if k = 0 then (a^2 + b^2 - c^2) / (2*a*b) else
    let s := Real.sqrt |k|
    if 0 < k then
      (Real.cos (s*c) - Real.cos (s*a) * Real.cos (s*b)) /
        (Real.sin (s*a) * Real.sin (s*b))
    else
      (Real.cosh (s*a) * Real.cosh (s*b) - Real.cosh (s*c)) /
        (Real.sinh (s*a) * Real.sinh (s*b)))

def Alexandrov (n : ℕ) (k : ℝ) (X : Type) [MetricSpace X] : Prop :=
  dimH (Set.univ : Set X) = n ∧ HasMidpoints X ∧
  ∀ p x y z : X, p ≠ x → p ≠ y → p ≠ z →
    let short := fun a b : X =>
      0 < k → Real.sqrt k * (dist p a + dist p b + dist a b) < 2 * Real.pi
    let angle := fun a b : X => comparisonAngle k (dist p a) (dist p b) (dist a b)
    short x y → short y z → short z x →
      angle x y + angle y z + angle z x ≤ 2 * Real.pi

def BundlesOver (X Y : Type) [MetricSpace X] [MetricSpace Y] : Prop :=
  ∃ f : X → Y, Continuous f ∧ Function.Surjective f ∧
    ∃ (F : Type) (_ : TopologicalSpace F),
      ∀ y : Y, ∃ t : Bundle.Trivialization F f, y ∈ t.baseSet

theorem main :
    ∀ (n m : ℕ) (k : ℝ), m < n →
      ∀ (Y : Type) [MetricSpace Y] [CompactSpace Y] [Nonempty Y],
        ClosedRiemannian m Y →
        ∀ (X : ℕ → Type) [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
          [∀ i, Nonempty (X i)],
          (∀ i, Alexandrov n k (X i)) →
          Tendsto (fun i => GromovHausdorff.ghDist (X i) Y) atTop (𝓝 0) →
          ∀ᶠ i in atTop, BundlesOver (X i) Y := by
  sorry

end OMA.S_mo_294150
