import Mathlib

/-!
# Bound the volume of a variety of general type by its topology

Source: https://mathoverflow.net/questions/458218
Credit: @qadmium
Conventions: In the author's final revision the manifolds are diffeomorphic. Transport their structures to one X; smooth compatibility is imposed for all ordered pairs. A positive tensor power of the canonical bundle gives a projective embedding. Its local coefficients are extended by zero outside the charts. For ample K the normalized plurigenus limit is K^n by asymptotic Riemann–Roch (Ein et al., arXiv:math/0505054, Definition 1.1 and Theorem 1.2).
-/

namespace OMA.S_mo_458218

open Filter Topology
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

def SameSmoothStructure (A B : Atlas n X) : Prop :=
  ∀ i j x : X, x ∈ (A i).source → x ∈ (B j).source →
    ContDiffAt ℝ ∞ (fun z => B j ((A i).symm z)) (A i x)

def SectionOfPower (A : Atlas n X) (m : ℕ) (s : LocalFunctions n X) : Prop :=
  (∀ i, DifferentiableOn ℂ (s i) (A i).target) ∧
  (∀ i z, z ∉ (A i).target → s i z = 0) ∧
  ∀ i j x : X, x ∈ (A i).source → x ∈ (A j).source →
    let T := fun z => A j ((A i).symm z)
    s i (A i x) = s j (A j x) * LinearMap.det (fderiv ℂ T (A i x)).toLinearMap ^ m

def AmpleCanonical (A : Atlas n X) : Prop :=
  ∃ (m r : ℕ) (s : Fin (r + 1) → LocalFunctions n X),
    0 < m ∧ (∀ j, SectionOfPower A m (s j)) ∧
    (∀ x y : X, ∀ a : ℂ, a ≠ 0 →
      (∀ j, s j x (A x x) = a * s j y (A y y)) → x = y) ∧
    ∀ x : X, ∃ j : Fin (r + 1), s j x (A x x) ≠ 0 ∧
      Function.Injective (fderiv ℂ
        (fun z : Coord n => fun k => s k x z / s j x z) (A x x))

def Plurigenus (A : Atlas n X) (m d : ℕ) : Prop :=
  IsGreatest {k : ℕ | ∃ s : Fin k → LocalFunctions n X,
    (∀ j, SectionOfPower A m (s j)) ∧ LinearIndependent ℂ s} d

def CanonicalVolume (A : Atlas n X) (v : ℝ) : Prop :=
  ∃ h : ℕ → ℕ, (∀ m, Plurigenus A m (h m)) ∧
    Tendsto (fun m : ℕ => (n.factorial : ℝ) * h m / (m : ℝ) ^ n) atTop (𝓝 v)

theorem main :
    ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      (A : ℕ → Atlas n X),
      (∀ i, ComplexAtlas (A i) ∧ AmpleCanonical (A i)) →
      (∀ i j, SameSmoothStructure (A i) (A j)) →
      ∃ C : ℝ, ∀ i, ∃ v : ℝ, CanonicalVolume (A i) v ∧ v ≤ C := by
  sorry

end OMA.S_mo_458218
