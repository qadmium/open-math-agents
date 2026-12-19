import Mathlib

/-!
# Can a simple Riemannian metric on the disc be extended to a Zoll metric on the sphere?

Source: https://mathoverflow.net/questions/119332
Credit: @qadmium
Conventions: The question includes the n-disc. Zoll means a common least period at
unit speed (Álvarez Paiva, https://arxiv.org/abs/2106.10095, Definition 4.1).
Metrics are smooth near the closed ball or the unit sphere, where only their
restrictions are used. The Jacobi equation linearizes the geodesic equation.
-/

namespace OMA.S_mo_119332

open scoped ContDiff

abbrev Point (n : ℕ) := Fin n → ℝ
abbrev Coefficients (n : ℕ) := Point n → Matrix (Fin n) (Fin n) ℝ

def disk (n : ℕ) : Set (Point n) := {x | (∑ i, x i ^ 2) ≤ 1}

def sphere (n : ℕ) : Set (Point (n + 1)) := {x | (∑ i, x i ^ 2) = 1}

def Tangent {n : ℕ} (x v : Point n) : Prop := (∑ i, x i * v i) = 0

def MetricNear {n : ℕ} (g : Coefficients n) (s : Set (Point n)) : Prop :=
  ∃ U : Set (Point n), IsOpen U ∧ s ⊆ U ∧
    (∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U) ∧ ∀ x ∈ U, (g x).PosDef

noncomputable def pairing {n : ℕ} (g : Coefficients n) (x u v : Point n) : ℝ :=
  ∑ i, ∑ j, g x i j * u i * v j

noncomputable def partialAt {n : ℕ} (f : Point n → ℝ) (x : Point n) (i : Fin n) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

noncomputable def christoffel {n : ℕ} (g : Coefficients n) (x : Point n)
    (l i j : Fin n) : ℝ :=
  (∑ k, (g x)⁻¹ l k *
    (partialAt (fun y => g y j k) x i + partialAt (fun y => g y i k) x j -
      partialAt (fun y => g y i j) x k)) / 2

noncomputable def connectionTerm {n : ℕ} (g : Coefficients n)
    (xv : Point n × Point n) : Point n :=
  fun k => ∑ i, ∑ j, christoffel g xv.1 k i j * xv.2 i * xv.2 j

noncomputable def acceleration {n : ℕ} (g : Coefficients n) (γ : ℝ → Point n)
    (t : ℝ) : Point n :=
  deriv (deriv γ) t + connectionTerm g (γ t, deriv γ t)

def StrictBoundary {n : ℕ} (g : Coefficients n) : Prop :=
  ∀ x v : Point n, (∑ i, x i ^ 2) = 1 → Tangent x v → v ≠ 0 →
    0 < ∑ i, (v i ^ 2 - x i * connectionTerm g (x, v) i)

def NoConjugatePoints {n : ℕ} (g : Coefficients n) : Prop :=
  ∀ γ J : ℝ → Point n, ContDiff ℝ ∞ γ → ContDiff ℝ ∞ J →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ disk n ∧ acceleration g γ t = 0) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, deriv (deriv J) t +
      fderiv ℝ (connectionTerm g) (γ t, deriv γ t) (J t, deriv J t) = 0) →
    J 0 = 0 → J 1 = 0 → ∀ t ∈ Set.Icc (0 : ℝ) 1, J t = 0

def SimpleDisk {n : ℕ} (g : Coefficients n) : Prop :=
  MetricNear g (disk n) ∧ StrictBoundary g ∧ NoConjugatePoints g

def UnitGeodesic {n : ℕ} (h : Coefficients (n + 1)) (γ : ℝ → Point (n + 1)) : Prop :=
  ContDiff ℝ ∞ γ ∧ ∀ t : ℝ, γ t ∈ sphere n ∧
    pairing h (γ t) (deriv γ t) (deriv γ t) = 1 ∧
    ∀ v, Tangent (γ t) v → pairing h (γ t) (acceleration h γ t) v = 0

def Zoll {n : ℕ} (h : Coefficients (n + 1)) : Prop :=
  MetricNear h (sphere n) ∧ ∃ L : ℝ, 0 < L ∧
    ∀ γ, UnitGeodesic h γ →
      Function.Periodic γ L ∧ ∀ l : ℝ, 0 < l → Function.Periodic γ l → L ≤ l

def IsometricEmbedding {n : ℕ} (g : Coefficients n) (h : Coefficients (n + 1)) : Prop :=
  ∃ F : Point n → Point (n + 1), ContDiff ℝ ∞ F ∧
    Set.MapsTo F (disk n) (sphere n) ∧ Set.InjOn F (disk n) ∧
    ∀ x ∈ disk n, ∀ u v, pairing g x u v =
      pairing h (F x) (fderiv ℝ F x u) (fderiv ℝ F x v)

def Extension (n : ℕ) : Prop :=
  ∀ g : Coefficients n, SimpleDisk g →
    ∃ h : Coefficients (n + 1), Zoll h ∧ IsometricEmbedding g h

theorem main : ∀ n : ℕ, 2 ≤ n → Extension n := by
  sorry

end OMA.S_mo_119332
