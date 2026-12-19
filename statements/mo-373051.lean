import Mathlib

/-!
# Kähler manifolds deformation equivalent to projective manifolds

Source: https://mathoverflow.net/questions/373051
Credit: @qadmium
Conventions: Case 2 of the question. The disk is the open complex unit disk. Use charts adapted to a submersion by the holomorphic submersion theorem. A compact fiber is projective if it embeds holomorphically into projective space; normalized coordinates and their local inverse extend in ambient charts. Density is relative to the disk, as in H.-Y. Lin, arXiv:1710.01083, introduction.
-/

namespace OMA.S_mo_373051

open scoped ContDiff

abbrev Coordinate (n : ℕ) := Fin n → ℂ
abbrev Atlas (n : ℕ) (X : Type) [TopologicalSpace X] :=
  X → OpenPartialHomeomorph X (Coordinate n)
abbrev RealTwoForm (n : ℕ) :=
  ContinuousAlternatingMap ℝ (Coordinate n) ℝ (Fin 2)

variable {n : ℕ} {X : Type} [TopologicalSpace X]

def ComplexAtlas (A : Atlas n X) : Prop :=
  (∀ a, a ∈ (A a).source) ∧
    ∀ a b x, x ∈ (A a).source → x ∈ (A b).source →
      DifferentiableAt ℂ (fun u => A b ((A a).symm u)) (A a x)

def HasKahlerForm (B : Atlas n X) : Prop :=
  ∃ F : X → Coordinate n → RealTwoForm n,
    (∀ a, ContDiffOn ℝ ∞ (F a) (B a).target) ∧
    (∀ a b x, x ∈ (B a).source → x ∈ (B b).source →
      let T := fun u => B b ((B a).symm u)
      F a (B a x) = (F b (B b x)).compContinuousLinearMap (fderiv ℝ T (B a x))) ∧
    ∀ a, ∀ u ∈ (B a).target,
      extDeriv (F a) u = 0 ∧
      (∀ v w, F a u ![Complex.I • v, Complex.I • w] = F a u ![v, w]) ∧
      ∀ v, v ≠ 0 → 0 < F a u ![v, Complex.I • v]

def ProperSubmersion (A : Atlas (n + 1) X) (π : X → ℂ) : Prop :=
  Continuous π ∧ Set.range π = Metric.ball 0 1 ∧
  (∀ K : Set ℂ, K ⊆ Metric.ball 0 1 → IsCompact K → IsCompact (π ⁻¹' K)) ∧
  ∀ x : X, A x x = 0 ∧ ∀ y ∈ (A x).source, π y = π x + A x y 0

def Projective (A : Atlas n X) (S : Set X) : Prop :=
  ∃ (N : ℕ) (F : X → Coordinate (N + 1)),
    (∀ x ∈ S, ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → F x = c • F y → x = y) ∧
    ∀ x ∈ S,
      ∃ (j : Fin (N + 1)) (U : Set X) (V : Set (Coordinate (N + 1)))
        (h : Coordinate n → Coordinate (N + 1))
        (g : Coordinate (N + 1) → Coordinate n),
        IsOpen U ∧ x ∈ U ∧ U ⊆ (A x).source ∧ IsOpen V ∧
        DifferentiableOn ℂ h (A x '' U) ∧ DifferentiableOn ℂ g V ∧
        ∀ y ∈ U, y ∈ S →
          F y j ≠ 0 ∧ h (A x y) = (F y j)⁻¹ • F y ∧ h (A x y) ∈ V ∧
          g (h (A x y)) = A x y

def IsFiber {M : Type} [TopologicalSpace M] (B : Atlas n M)
    (A : Atlas (n + 1) X) (π : X → ℂ) (t : ℂ) : Prop :=
  ∃ e : M → X, Topology.IsEmbedding e ∧ Set.range e = {x | π x = t} ∧
    ∀ y : M,
      let h := fun z => A (e y) (e ((B y).symm z))
      DifferentiableAt ℂ h (B y y) ∧ Function.Injective (fderiv ℂ h (B y y))

def ProjectiveLocus (A : Atlas (n + 1) X) (π : X → ℂ) : Set ℂ :=
  {t | t ∈ Metric.ball 0 1 ∧ Projective A {x | π x = t}}

def RealizesLocus {M : Type} [TopologicalSpace M] (B : Atlas n M) (P : Set ℂ) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (A : Atlas (n + 1) Y) (π : Y → ℂ),
    T2Space Y ∧ SecondCountableTopology Y ∧ ComplexAtlas A ∧
    ProperSubmersion A π ∧ IsFiber B A π 0 ∧ P = ProjectiveLocus A π

theorem main :
    ∃ (n : ℕ) (M : Type) (_ : TopologicalSpace M) (B : Atlas n M),
      T2Space M ∧ SecondCountableTopology M ∧ CompactSpace M ∧
      ComplexAtlas B ∧ HasKahlerForm B ∧ ¬ Projective B Set.univ ∧
      (∃ P, RealizesLocus B P ∧ P.Nonempty) ∧
      ¬ ∃ P, RealizesLocus B P ∧ Metric.ball 0 1 ⊆ closure P := by
  sorry

end OMA.S_mo_373051
