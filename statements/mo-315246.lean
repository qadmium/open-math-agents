import Mathlib

/-!
# Projectively flat Weyl connection on closed higher genus surface

Source: https://mathoverflow.net/questions/315246
Credit: @qadmium
Conventions: The abelianized fundamental group of a closed connected oriented surface is free of rank twice its genus. In local straightening charts the symbols have pure trace, hence zero torsion. See Mettler, arXiv:0910.2618, (2.1) and (2.7) for projective equivalence and the conformal derivative. Non-Riemannian excludes every parallel Riemannian metric, not just a chosen representative. No convexity assumption.
-/

namespace OMA.S_mo_315246

open scoped ContDiff

abbrev Point (n : ℕ) := Fin n → ℝ
abbrev Coefficients (n : ℕ) := Point n → Matrix (Fin n) (Fin n) ℝ
noncomputable def partialAt {n : ℕ} (f : Point n → ℝ) (x : Point n) (i : Fin n) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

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

variable {X : Type} [TopologicalSpace X]

abbrev Symbols (X : Type) := X → Point 2 → Fin 2 → Fin 2 → Fin 2 → ℝ

def Oriented (A : Atlas 2 X) : Prop :=
  SmoothAtlas A ∧
    ∀ a b x, x ∈ (A a).source → x ∈ (A b).source →
      0 < LinearMap.det (fderiv ℝ (fun u => A b ((A a).symm u)) (A a x)).toLinearMap

def Straight (A : Atlas 2 X) (Γ : Symbols X) : Prop :=
  (∀ a, ∃ α : Point 2 → Point 2, ContDiffOn ℝ ∞ α (A a).target ∧
    ∀ u ∈ (A a).target, ∀ l i j,
      Γ a u l i j = (if l = i then α u j else 0) + (if l = j then α u i else 0)) ∧
  ∀ a b x, x ∈ (A a).source → x ∈ (A b).source →
    let F := fun u => A b ((A a).symm u)
    let J := fun u : Point 2 => fun k i : Fin 2 => partialAt (fun v => F v k) u i
    let u := A a x
    ∀ l i j, (∑ k, J u l k * Γ a u k i j) =
      partialAt (fun v => J v l j) u i +
        ∑ h, ∑ k, Γ b (F u) l h k * J u h i * J u k j

noncomputable def covariant (Γ : Symbols X) (g : X → Coefficients 2)
    (a : X) (u : Point 2) (i j k : Fin 2) : ℝ :=
  partialAt (fun v => g a v j k) u i -
    ∑ l, (Γ a u l i j * g a u l k + Γ a u l i k * g a u j l)

def Weyl (A : Atlas 2 X) (Γ : Symbols X) : Prop :=
  ∃ g : X → Coefficients 2, SmoothMetric A g ∧
    ∀ a, ∃ β : Point 2 → Point 2, ContDiffOn ℝ ∞ β (A a).target ∧
      ∀ u ∈ (A a).target, ∀ i j k, covariant Γ g a u i j k = 2 * β u i * g a u j k

def Riemannian (A : Atlas 2 X) (Γ : Symbols X) : Prop :=
  ∃ g : X → Coefficients 2, SmoothMetric A g ∧
    ∀ a, ∀ u ∈ (A a).target, ∀ i j k, covariant Γ g a u i j k = 0

theorem main :
    ∃ (g : ℕ) (_ : 2 ≤ g) (M : Type) (T : TopologicalSpace M)
      (_ : T2Space M) (_ : ConnectedSpace M) (_ : CompactSpace M)
      (x : M) (_ : Nonempty (Additive (Abelianization (FundamentalGroup M x)) ≃+ (Fin (2 * g) → ℤ)))
      (A : Atlas 2 M) (Γ : Symbols M),
      Oriented A ∧ Straight A Γ ∧ Weyl A Γ ∧ ¬ Riemannian A Γ := by
  sorry

end OMA.S_mo_315246
