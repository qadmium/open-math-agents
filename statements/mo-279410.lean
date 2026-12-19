import Mathlib

/-!
# Einstein metrics on compact nilmanifolds

Source: https://mathoverflow.net/questions/279410
Credit: @qadmium
Conventions: G/Γ as in Gorodnik–Spatzier, https://arxiv.org/abs/1210.2271 §1.1.
Exponential coordinates are global on a simply connected nilpotent Lie group
(https://arxiv.org/abs/0901.3120 p. 7). Only the lattice acts by deck transformations.
-/

namespace OMA.S_mo_279410

open scoped ContDiff

abbrev Point (n : ℕ) := Fin n → ℝ
abbrev Coefficients (n : ℕ) := Point n → Matrix (Fin n) (Fin n) ℝ

noncomputable def partialAt {n : ℕ} (f : Point n → ℝ) (x : Point n) (i : Fin n) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

def SmoothGroupChart {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    (φ : G ≃ₜ Point n) : Prop :=
  ContDiff ℝ ∞ (fun xy : Point n × Point n => φ (φ.symm xy.1 * φ.symm xy.2)) ∧
  ContDiff ℝ ∞ (fun x : Point n => φ (φ.symm x)⁻¹)

def Descends {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    (φ : G ≃ₜ Point n) (Γ : Subgroup G) (g : Coefficients n) : Prop :=
  ∀ γ ∈ Γ, ∀ (x : Point n) (i j : Fin n),
    let R : Point n → Point n := fun y => φ (φ.symm y * γ)
    g x i j = ∑ a, ∑ b, g (R x) a b *
      partialAt (fun y => R y a) x i * partialAt (fun y => R y b) x j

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

def EinsteinMetric {n : ℕ} (g : Coefficients n) : Prop :=
  (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) ∧
  (∀ x, (g x).PosDef) ∧
  ∃ c : ℝ, ∀ (x : Point n) (j k : Fin n),
    (∑ i, curvatureComponent g x i i j k) = c * g x j k

theorem main :
    ∃ n : ℕ, 3 < n ∧
      ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (φ : G ≃ₜ Point n),
        SmoothGroupChart φ ∧ Group.IsNilpotent G ∧
        (∃ a b : G, a * b ≠ b * a) ∧
        ∃ Γ : Subgroup G, DiscreteTopology Γ ∧ CompactSpace (G ⧸ Γ) ∧
          ∃ g : Coefficients n, EinsteinMetric g ∧ Descends φ Γ g := by
  sorry

end OMA.S_mo_279410
