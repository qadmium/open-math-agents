import Mathlib

/-!
# Does an 8 dimensional compact Riemannian manifold contain an embedded minimal hypersurface?

Source: https://mathoverflow.net/questions/314582
Credit: @qadmium
Conventions: the existence question in the final sentence, for a closed ambient
manifold and nonzero stationary varifolds. See Li and Wang, arXiv:2205.01047,
§§1–2, pp. 2, 6–8. An everywhere regular stationary hypersurface has smooth
embedded minimal support; conversely such a closed hypersurface gives the
multiplicity-one stationary varifold. In slice charts the last coordinate
identifies the normal quotient, so the traced Christoffel component detects
vanishing mean curvature even without a global normal.
-/

namespace OMA.S_mo_314582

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

def SmoothMetric {n : ℕ} {X : Type} [TopologicalSpace X]
    (A : Atlas n X) (g : X → Coefficients n) : Prop :=
  (∀ a i j, ContDiffOn ℝ ∞ (fun u => g a u i j) (A a).target) ∧
  (∀ a u, u ∈ (A a).target → (g a u).PosDef) ∧
  ∀ a b x, x ∈ (A a).source → x ∈ (A b).source →
    let F := fun u => A b ((A a).symm u)
    ∀ i j, g a (A a x) i j =
      ∑ k, ∑ l, g b (A b x) k l *
        partialAt (fun u => F u k) (A a x) i * partialAt (fun u => F u l) (A a x) j

def TraceFreeSlice (h : Coefficients 8) (u : Point 8) : Prop :=
  let induced : Matrix (Fin 7) (Fin 7) ℝ := (h u).submatrix Fin.castSucc Fin.castSucc
  (∑ i : Fin 7, ∑ j : Fin 7,
    induced⁻¹ i j * christoffel h u (Fin.last 7) i.castSucc j.castSucc) = 0

def MinimalHypersurface {X : Type} [TopologicalSpace X] (A : Atlas 8 X)
    (g : X → Coefficients 8) (S : Set X) : Prop :=
  S.Nonempty ∧ IsClosed S ∧
    ∀ p ∈ S, ∃ (b : OpenPartialHomeomorph X (Point 8)) (h : Coefficients 8),
      p ∈ b.source ∧
      (∀ x ∈ b.source, x ∈ S ↔ b x (Fin.last 7) = 0) ∧
      (∀ a x, x ∈ b.source → x ∈ (A a).source →
        let F := fun u => A a (b.symm u)
        ContDiffAt ℝ ∞ F (b x) ∧
        ContDiffAt ℝ ∞ (fun v => b ((A a).symm v)) (A a x) ∧
        ∀ i j, h (b x) i j =
          ∑ k, ∑ l, g a (A a x) k l *
            partialAt (fun u => F u k) (b x) i * partialAt (fun u => F u l) (b x) j) ∧
      TraceFreeSlice h (b p)

theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : Nonempty X)
      (_ : CompactSpace X) (A : Atlas 8 X) (g : X → Coefficients 8),
      SmoothAtlas A ∧ SmoothMetric A g ∧ ¬ ∃ S : Set X, MinimalHypersurface A g S := by
  sorry

end OMA.S_mo_314582
