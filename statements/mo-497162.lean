import Mathlib

/-!
# Is a small semistable smoothing of a projective normal crossing variety always Kähler?

Source: https://mathoverflow.net/questions/497162
Credit: @qadmium
Conventions: Reduced normal crossings in local complex coordinates, allowing self-intersections. The coordinate product gives flatness over the disk. The whole compact central fiber embeds in one projective space: normalized coordinates and their local inverse extend holomorphically to ambient charts. As in the fourth bullet of the question, one fixed M is biholomorphic to every sufficiently near nonzero fiber; no simultaneous trivialization is assumed.
-/

namespace OMA.S_mo_497162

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

def Semistable (A : Atlas (n + 1) X) (π : X → ℂ) : Prop :=
  Continuous π ∧ Set.range π = Metric.ball 0 1 ∧
  (∀ K : Set ℂ, K ⊆ Metric.ball 0 1 → IsCompact K → IsCompact (π ⁻¹' K)) ∧
  ∀ x : X, A x x = 0 ∧
    if π x = 0 then
      ∃ I : Finset (Fin (n + 1)), I.Nonempty ∧
        ∀ y ∈ (A x).source, π y = ∏ i ∈ I, A x y i
    else
      ∀ y ∈ (A x).source, π y = π x + A x y 0

def ProjectiveCentralFiber (A : Atlas (n + 1) X) (π : X → ℂ) : Prop :=
  ∃ (N : ℕ) (F : X → Coordinate (N + 1)),
    (∀ x y, π x = 0 → π y = 0 → ∀ c : ℂ, c ≠ 0 → F x = c • F y → x = y) ∧
    ∀ x, π x = 0 →
      ∃ (j : Fin (N + 1)) (U : Set X) (V : Set (Coordinate (N + 1)))
        (h : Coordinate (n + 1) → Coordinate (N + 1))
        (g : Coordinate (N + 1) → Coordinate (n + 1)),
        IsOpen U ∧ x ∈ U ∧ U ⊆ (A x).source ∧ IsOpen V ∧
        DifferentiableOn ℂ h (A x '' U) ∧ DifferentiableOn ℂ g V ∧
        ∀ y ∈ U, π y = 0 →
          F y j ≠ 0 ∧ h (A x y) = (F y j)⁻¹ • F y ∧ h (A x y) ∈ V ∧
          g (h (A x y)) = A x y

def IsFiber {M : Type} [TopologicalSpace M] (B : Atlas n M)
    (A : Atlas (n + 1) X) (π : X → ℂ) (t : ℂ) : Prop :=
  ∃ e : M → X, Topology.IsEmbedding e ∧ Set.range e = {x | π x = t} ∧
    ∀ y : M,
      let h := fun z => A (e y) (e ((B y).symm z))
      DifferentiableAt ℂ h (B y y) ∧ Function.Injective (fderiv ℂ h (B y y))

theorem main :
    ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      (A : Atlas (n + 1) X) (B : Atlas n M) (π : X → ℂ),
      ComplexAtlas A → ComplexAtlas B → Semistable A π → ProjectiveCentralFiber A π →
      (∃ ε : ℝ, 0 < ε ∧ ∀ t : ℂ, t ≠ 0 → ‖t‖ < ε → IsFiber B A π t) →
      HasKahlerForm B := by
  sorry

end OMA.S_mo_497162
