import Mathlib

/-!
# Nonsmoothable 4-manifolds

Source: https://mathoverflow.net/questions/463026
Credit: @qadmium
Friedl–Nagel–Orson–Powell, arXiv:1910.07372v3, Proposition 7.14, proof of Theorem 8.4 and Theorem 9.2(4). Nonzero top real cohomology detects orientability here. By the Wu formula and Poincaré duality, spin then means every mod-two degree-two class has zero square. On a closed spin four-manifold the Kirby–Siebenmann invariant is signature/8 mod 2, so it vanishes under the stated signature condition (comments 1212368 and 1212372).
Cochains are tested only on continuous singular simplices. Use the Alexander–Whitney product. Signature zero means that some subspace equals its orthogonal complement for the real middle pairing; L is its full preimage among cocycles.
-/

namespace OMA.S_mo_463026

open scoped ContDiff Manifold
open TopologicalSpace

abbrev Four := EuclideanSpace ℝ (Fin 4)
abbrev Simplex (X : Type) (k : ℕ) := stdSimplex ℝ (Fin (k + 1)) → X
abbrev Cochain (X R : Type) (k : ℕ) := Simplex X k → R

noncomputable def delta {X R : Type} [CommRing R] {k : ℕ}
    (c : Cochain X R k) (s : Simplex X (k + 1)) : R :=
  ∑ i : Fin (k + 2), (-1 : R) ^ i.val * c (s ∘ stdSimplex.map i.succAbove)

def Cocycle {X R : Type} [TopologicalSpace X] [CommRing R] {k : ℕ}
    (c : Cochain X R k) : Prop :=
  ∀ s : Simplex X (k + 1), Continuous s → delta c s = 0

def ExactTop {X R : Type} [TopologicalSpace X] [CommRing R]
    (a : Cochain X R 4) : Prop :=
  ∃ b : Cochain X R 3, ∀ s : Simplex X 4, Continuous s → a s = delta b s

def CupVanishes {X R : Type} [TopologicalSpace X] [CommRing R]
    (u v : Cochain X R 2) : Prop :=
  ExactTop (fun s : Simplex X 4 =>
    u (s ∘ stdSimplex.map (fun i => ⟨i.val, by omega⟩)) *
    v (s ∘ stdSimplex.map (fun i => ⟨2 + i.val, by omega⟩)))

def TopologicalSpin (X : Type) [TopologicalSpace X] : Prop :=
  (∃ a : Cochain X ℝ 4, Cocycle a ∧ ¬ ExactTop a) ∧
    ∀ u : Cochain X (ZMod 2) 2, Cocycle u → CupVanishes u u

def SignatureZero (X : Type) [TopologicalSpace X] : Prop :=
  ∃ L : Set (Cochain X ℝ 2), ∀ u, u ∈ L ↔ Cocycle u ∧ ∀ v ∈ L, CupVanishes u v

def Smoothable (X : Type) [TopologicalSpace X] : Prop :=
  ∃ a : ChartedSpace Four X, letI := a; IsManifold 𝓘(ℝ, Four) ∞ X

theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : SecondCountableTopology X)
      (_ : CompactSpace X) (_ : ConnectedSpace X) (_ : ChartedSpace Four X),
      TopologicalSpin X ∧ SignatureZero X ∧ ¬ Smoothable X := by
  sorry

end OMA.S_mo_463026
