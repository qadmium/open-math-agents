import Mathlib

/-!
# When can we extend a diffeomorphism from a surface to its neighborhood as identity?

Source: https://mathoverflow.net/questions/474688
Credit: @qadmium
Conventions: The final clarification (comments 1242778 and 1242798) permits the surface to move during the isotopy. A smooth isotopy on the unit interval can be reparametrized to be constant near both ends and extended over the real line. Integral cohomology uses all singular cochains.
-/

namespace OMA.S_mo_474688

open scoped ContDiff Manifold
open CategoryTheory

abbrev E (n : ℕ) := Fin n → ℝ

def PositiveCharts (S : Type) [TopologicalSpace S] [ChartedSpace (E 2) S] : Prop :=
  ∀ a b x : S, x ∈ (chartAt (E 2) a).source → x ∈ (chartAt (E 2) b).source →
    let T := fun y => chartAt (E 2) b ((chartAt (E 2) a).symm y)
    0 < LinearMap.det (fderiv ℝ T (chartAt (E 2) a x)).toLinearMap

abbrev Simplex (M : Type) [TopologicalSpace M] (k : ℕ) :=
  (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op (SimplexCategory.mk k))

noncomputable def coboundary {M : Type} [TopologicalSpace M] {k : ℕ}
    (c : Simplex M k → ℤ) (s : Simplex M (k + 1)) : ℤ :=
  ∑ i : Fin (k + 2), (-1 : ℤ) ^ i.val * c ((TopCat.toSSet.obj (TopCat.of M)).δ i s)

noncomputable def pull {M : Type} [TopologicalSpace M] {k : ℕ} (f : C(M, M))
    (c : Simplex M k → ℤ) (s : Simplex M k) : ℤ :=
  c ((TopCat.toSSet.map (TopCat.ofHom f)).app (Opposite.op (SimplexCategory.mk k)) s)

def TrivialOnCohomology {M : Type} [TopologicalSpace M] (f : C(M, M)) : Prop :=
  (∀ c : Simplex M 0 → ℤ, coboundary c = 0 → pull f c = c) ∧
    ∀ k : ℕ, ∀ c : Simplex M (k + 1) → ℤ, coboundary c = 0 →
      ∃ b : Simplex M k → ℤ, pull f c - c = coboundary b

abbrev SelfDiffeo (M : Type) [TopologicalSpace M] [ChartedSpace (E 4) M] :=
  Diffeomorph 𝓘(ℝ, E 4) 𝓘(ℝ, E 4) M M ∞

theorem main :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [SimplyConnectedSpace M] [ChartedSpace (E 4) M] [IsManifold 𝓘(ℝ, E 4) ∞ M]
      (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S]
      [ChartedSpace (E 2) S] [IsManifold 𝓘(ℝ, E 2) ∞ S],
      PositiveCharts S →
      ∀ e : S → M, Topology.IsEmbedding e → ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E 4) ∞ e →
        (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 4) e x)) →
        ∀ f : SelfDiffeo M, TrivialOnCohomology ⟨f, f.toHomeomorph.continuous⟩ →
          (∀ x, f (e x) = e x) →
          ∃ F : ℝ → SelfDiffeo M, F 0 = f ∧
            ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E 4)) 𝓘(ℝ, E 4) ∞
              (fun y : ℝ × M => F y.1 y.2) ∧
            ∃ U : Set M, IsOpen U ∧ Set.range e ⊆ U ∧ Set.EqOn (F 1) id U := by
  sorry

end OMA.S_mo_474688
