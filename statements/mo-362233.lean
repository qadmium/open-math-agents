import Mathlib

/-!
# Rational cobordism classes of manifolds fibered over spheres

Source: https://mathoverflow.net/questions/362233
Credit: @qadmium
Frenck and Reinhold, arXiv:2109.10306, Appendix A, Definition A.1 and Problem A.2(ii).
Put m = a+1. Clear denominators and represent sums by oriented connected sums. On a connected representative the real middle cup form has signature zero iff some subspace equals its orthogonal complement. L is the full preimage among cocycles, using the Alexander–Whitney product.
A positive multiple belongs to the integral fibering subgroup iff it bounds together with a possibly empty union of oriented total spaces of bundles over the sphere. Realize the bordism as h ≤ 0 in its oriented double. The h-coordinate goes first for outward-normal-first collars. On the other boundary components the restricted map is a submersion, hence a smooth bundle over the sphere by compactness and Ehresmann's theorem.
-/

namespace OMA.S_mo_362233

open scoped Manifold ContDiff

abbrev E (d : ℕ) := Fin d → ℝ
abbrev Simplex (X : Type) (k : ℕ) := stdSimplex ℝ (Fin (k + 1)) → X
abbrev Cochain (X : Type) (k : ℕ) := Simplex X k → ℝ

noncomputable def delta {X : Type} {k : ℕ}
    (c : Cochain X k) (s : Simplex X (k + 1)) : ℝ :=
  ∑ i : Fin (k + 2), (-1 : ℝ) ^ i.val * c (s ∘ stdSimplex.map i.succAbove)

def Cocycle {X : Type} [TopologicalSpace X] {k : ℕ} (c : Cochain X k) : Prop :=
  ∀ s : Simplex X (k + 1), Continuous s → delta c s = 0

def CupVanishes {X : Type} [TopologicalSpace X] (a : ℕ)
    (u v : Cochain X (2 * (a + 1))) : Prop :=
  ∃ b : Cochain X (4 * a + 3), ∀ s : Simplex X (4 * a + 4), Continuous s →
    u (s ∘ stdSimplex.map (fun i => ⟨i.val, by omega⟩)) *
      v (s ∘ stdSimplex.map (fun i => ⟨2 * (a + 1) + i.val, by omega⟩)) = delta b s

def SignatureZero (X : Type) [TopologicalSpace X] (a : ℕ) : Prop :=
  ∃ L : Set (Cochain X (2 * (a + 1))),
    ∀ u, u ∈ L ↔ Cocycle u ∧ ∀ v ∈ L, CupVanishes a u v

def PositiveAtlas (d : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (E d) X] : Prop :=
  ∀ a b x : X, x ∈ (chartAt (E d) a).source → x ∈ (chartAt (E d) b).source →
    let T := fun z => chartAt (E d) b ((chartAt (E d) a).symm z)
    0 < LinearMap.det (fderiv ℝ T (chartAt (E d) a x)).toLinearMap

def PositiveCollar {d : ℕ} {X W : Type} [TopologicalSpace X] [TopologicalSpace W]
    [ChartedSpace (E d) X] [ChartedSpace (E (d + 1)) W]
    (h : W → ℝ) (e : ℝ × X → W) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E d)) 𝓘(ℝ, E (d + 1)) ∞ e ∧
  (∀ t : ℝ, |t| < 1 → ∀ x : X, h (e (t, x)) = t) ∧
  ∀ x : X,
    let A := chartAt (E d) x
    let B := chartAt (E (d + 1)) (e (0, x))
    let F := fun z : E (d + 1) => B (e (z 0, A.symm (fun i => z i.succ)))
    let z₀ : E (d + 1) := Fin.cons (α := fun _ => ℝ) 0 (A x)
    0 < LinearMap.det (fderiv ℝ F z₀).toLinearMap

def FiberedPart {d : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (E (d + 1)) W]
    (k : ℕ) (h : W → ℝ) (U : Set W) : Prop :=
  ∃ p : W → EuclideanSpace ℝ (Fin (k + 1)),
    ContMDiffOn 𝓘(ℝ, E (d + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞ p U ∧
    ∀ y ∈ U, h y = 0 → ‖p y‖ = 1 ∧
      ∀ v, inner ℝ (p y) v = 0 → ∃ w,
        mfderiv 𝓘(ℝ, E (d + 1)) 𝓘(ℝ, ℝ) h y w = 0 ∧
        mfderiv 𝓘(ℝ, E (d + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) p y w = v

def RationallyFibers (X : Type) [TopologicalSpace X] (d k : ℕ)
    [ChartedSpace (E d) X] : Prop :=
  ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : ChartedSpace (E (d + 1)) W) (_ : IsManifold 𝓘(ℝ, E (d + 1)) ∞ W),
    PositiveAtlas (d + 1) W ∧ ∃ h : W → ℝ,
      ContMDiff 𝓘(ℝ, E (d + 1)) 𝓘(ℝ, ℝ) ∞ h ∧
      (∀ y, h y = 0 → Function.Surjective (mfderiv 𝓘(ℝ, E (d + 1)) 𝓘(ℝ, ℝ) h y)) ∧
      ∃ (r : ℕ) (e : Fin (r + 1) → ℝ × X → W),
        (∀ i, PositiveCollar (d := d) h (e i)) ∧
        Function.Injective (fun z : Fin (r + 1) × X => e z.1 (0, z.2)) ∧
        ∃ U : Set W, IsOpen U ∧
          (∀ y, h y = 0 → (y ∈ U ↔ ¬ ∃ i x, e i (0, x) = y)) ∧
          FiberedPart (d := d) k h U

theorem main :
    ∀ k : ℕ, 1 ≤ k → ∃ m₀ : ℕ, ∀ a : ℕ, m₀ ≤ a + 1 →
      ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
        [ChartedSpace (E (4 * (a + 1))) X] [IsManifold 𝓘(ℝ, E (4 * (a + 1))) ∞ X],
        PositiveAtlas (4 * (a + 1)) X →
        (SignatureZero X a ↔ RationallyFibers X (4 * (a + 1)) k) := by
  sorry

end OMA.S_mo_362233
