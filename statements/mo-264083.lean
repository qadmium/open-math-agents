import Mathlib

/-!
# From nonnegative sectional curvature to positive sectional curvature

Source: https://mathoverflow.net/questions/264083
Credit: @qadmium
Conventions: opposite stereographic charts, with transition x / |x|² off the origin.
The curvature sign uses g(R(u,v)v,u) on independent vectors. Paths are continuous
in the compact-open smooth topology (joint continuity of every spatial derivative).
-/

namespace OMA.S_mo_264083

open scoped ContDiff

abbrev Point (n : ℕ) := Fin n → ℝ
abbrev Coefficients (n : ℕ) := Point n → Matrix (Fin n) (Fin n) ℝ
abbrev ChartPair (n : ℕ) := Bool → Coefficients n

noncomputable def transition {n : ℕ} (x : Point n) : Point n :=
  fun i => x i / (∑ j, (x j) ^ 2)

noncomputable def partialAt {n : ℕ} (f : Point n → ℝ) (x : Point n) (i : Fin n) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

def SphereMetric {n : ℕ} (g : ChartPair n) : Prop :=
  (∀ c i j, ContDiff ℝ ∞ (fun x => g c x i j)) ∧
  (∀ c x, (g c x).PosDef) ∧
  ∀ (x : Point n), x ≠ 0 → ∀ i j,
    g false x i j =
      ∑ a, ∑ b, g true (transition x) a b *
        partialAt (fun y => transition y a) x i *
        partialAt (fun y => transition y b) x j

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

noncomputable def sectionalNumerator {n : ℕ} (g : Coefficients n) (x u v : Point n) : ℝ :=
  ∑ l, (∑ a, g x l a * u a) *
    (∑ i, ∑ j, ∑ k, u i * v j * v k * curvatureComponent g x l i j k)

def CurvatureSign {n : ℕ} (g : ChartPair n) (strict : Bool) : Prop :=
  ∀ (c : Bool) (x u v : Point n),
    (∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0) →
    if strict then 0 < sectionalNumerator (g c) x u v
    else 0 ≤ sectionalNumerator (g c) x u v

def SmoothTopologyPath {n : ℕ} (g : unitInterval → ChartPair n) : Prop :=
  ∀ (c : Bool) (i j : Fin n) (k : ℕ),
    Continuous (fun tx : unitInterval × Point n =>
      iteratedFDeriv ℝ k (fun y => g tx.1 c y i j) tx.2)

theorem main :
    ∀ (n : ℕ), 7 ≤ n → ∀ g : ChartPair n, SphereMetric g → CurvatureSign g false →
      ∃ path : unitInterval → ChartPair n,
        path 0 = g ∧ SmoothTopologyPath path ∧
        (∀ t, SphereMetric (path t) ∧ CurvatureSign (path t) false) ∧
        CurvatureSign (path 1) true := by
  sorry

end OMA.S_mo_264083
