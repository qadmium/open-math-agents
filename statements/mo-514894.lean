import Mathlib

/-!
# Tame, PL and smooth embedding theories are "almost the same" in low dimensions

Source: https://mathoverflow.net/questions/514894
Credit: @qadmium
Use Salvatore–Turchin (2026), arXiv:2407.14699, §3, (3.2)–(3.3): the normal extensions preserve the simplex parameter. The PL condition includes that parameter. In locally finite barycentric coordinates a continuous selection from finitely many affine maps is PL locally: subdivide along their coincidence loci. The inverse on the image of a PL embedding is PL.
Take the quotient of the disjoint union of the parameter simplices by the face and degeneracy identifications, with the final topology. Compare requires the actual forgetful maps to be homotopy equivalences. Its last two clauses for the smooth inclusion spell out injectivity and surjectivity on path components.
-/

namespace OMA.S_mo_514894

open scoped Manifold ContDiff
open Set

abbrev V (k : ℕ) := Fin k → ℝ
abbrev D (k : ℕ) := ↥(stdSimplex ℝ (Fin (k + 1)))
abbrev Bary := ℕ → ℝ
abbrev Rule (M N : Type) := ∀ k : ℕ, (D k → M → N) → Prop

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]

def simplex (d : ℕ) : Set (V d) :=
  {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}

noncomputable def face {d : ℕ} (j : Fin (d + 1) ↪ ℕ) (t : V d) (i : ℕ) : ℝ :=
  (if j 0 = i then 1 - ∑ k, t k else 0) +
    ∑ k : Fin d, if j k.succ = i then t k else 0

def Triangulates (m : ℕ) [ChartedSpace (V m) M] (b : M → Bary) : Prop :=
  Topology.IsEmbedding b ∧
  ∃ K : AbstractSimplicialComplex ℕ,
    (∀ i, {σ ∈ K.faces | i ∈ σ}.Finite) ∧
    (∀ x : Bary, x ∈ range b ↔ ∃ σ ∈ K.faces,
      (∀ i, 0 ≤ x i) ∧ (∀ i ∉ σ, x i = 0) ∧ ∑ i ∈ σ, x i = 1) ∧
    ∀ (d : ℕ) (j : Fin (d + 1) ↪ ℕ), Finset.univ.map j ∈ K.faces →
      ∃ (U : Set (V d)) (g : V d → M), IsOpen U ∧ simplex d ⊆ U ∧
        Topology.IsEmbedding (fun t : U => g t) ∧
        ContMDiffOn 𝓘(ℝ, V d) 𝓘(ℝ, V m) ∞ g U ∧
        (∀ t ∈ U, Function.Injective (mfderiv 𝓘(ℝ, V d) 𝓘(ℝ, V m) g t)) ∧
        ∀ t ∈ simplex d, b (g t) = face j t

def LocallyPL {k d : ℕ} (b : M → Bary) (c : N → Bary)
    (U : Set M) (W : Set (D k)) (h : M → V d → D k → N) : Prop :=
  ∀ a ∈ U, ∀ v : V d, ∀ t ∈ W,
    ∃ O : Set (M × V d × D k), IsOpen O ∧ (a, v, t) ∈ O ∧
      ∃ L : Finset ((Bary × V d × V (k + 1)) →ᵃ[ℝ] Bary),
        ∀ x ∈ U, ∀ y : V d, ∀ s ∈ W, (x, y, s) ∈ O →
          ∃ l ∈ L, c (h x y s) = l (b x, y, s.val)

def Flat (d : ℕ) (b : M → Bary) (c : N → Bary) (pl : Bool) : Rule M N :=
  fun k f =>
    Topology.IsEmbedding (fun z : M × D k => (f z.2 z.1, z.2)) ∧
    ∀ x : M, ∀ t : D k, ∃ (U : Set M) (W : Set (D k)) (h : M → V d → D k → N),
      IsOpen U ∧ x ∈ U ∧ IsOpen W ∧ t ∈ W ∧
      (∀ a ∈ U, ∀ s ∈ W, h a 0 s = f s a) ∧
      Topology.IsEmbedding (fun z : U × V d × W =>
        (h z.1 z.2.1 z.2.2, z.2.2)) ∧
      (pl = true → LocallyPL b c U W h)

def Smooth (m n : ℕ) [ChartedSpace (V m) M] [ChartedSpace (V n) N] : Rule M N :=
  fun k f =>
    Topology.IsEmbedding (fun z : M × D k => (f z.2 z.1, z.2)) ∧
    (∀ t x, Function.Injective (mfderiv 𝓘(ℝ, V m) 𝓘(ℝ, V n) (f t) x)) ∧
    ∀ x : M, ∀ t : D k,
      ∃ (U : Set (M × V (k + 1))) (F : M × V (k + 1) → N),
        IsOpen U ∧ (x, t.val) ∈ U ∧
        ContMDiffOn (𝓘(ℝ, V m).prod 𝓘(ℝ, V (k + 1))) 𝓘(ℝ, V n) ∞ F U ∧
        ∀ y : M, ∀ s : D k, (y, s.val) ∈ U → F (y, s.val) = f s y

abbrev Marked (P : Rule M N) := Σ k : ℕ, {f // P k f} × D k

def Glue (P : Rule M N) (a b : Marked P) : Prop :=
  ∃ u : Fin (a.1 + 1) →o Fin (b.1 + 1),
    b.2.2 = stdSimplex.map u a.2.2 ∧
    ∀ t, a.2.1.val t = b.2.1.val (stdSimplex.map u t)

abbrev SpaceOf (P : Rule M N) := Quot (Glue P)

def Cell (P : Rule M N) (k : ℕ) (f : D k → M → N) (h : P k f) (t : D k) :
    SpaceOf P := Quot.mk (Glue P) ⟨k, ⟨f, h⟩, t⟩

abbrev RealizationTopology (P : Rule M N) : TopologicalSpace (SpaceOf P) :=
  TopologicalSpace.generateFrom {U | ∀ k f h, IsOpen (Cell P k f h ⁻¹' U)}

def Compare (P T : Rule M N) (components : Bool) : Prop :=
  letI : TopologicalSpace (SpaceOf P) := RealizationTopology P
  letI : TopologicalSpace (SpaceOf T) := RealizationTopology T
  ∃ j : C(SpaceOf P, SpaceOf T),
    (∀ k f (h : P k f), ∃ h' : T k f, ∀ t, j (Cell P k f h t) = Cell T k f h' t) ∧
    (∃ g : C(SpaceOf T, SpaceOf P),
      ContinuousMap.Homotopic (g.comp j) (ContinuousMap.id _) ∧
      ContinuousMap.Homotopic (j.comp g) (ContinuousMap.id _)) ∧
    (components = true →
      (∀ x y, Joined (j x) (j y) → Joined x y) ∧
      ∀ y, ∃ x, Joined (j x) y)

theorem main :
    ∀ (m n : ℕ), m ≤ n → n ≤ 3 →
    ∀ (M N : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [ChartedSpace (V m) M] [IsManifold 𝓘(ℝ, V m) ∞ M]
      [ChartedSpace (V n) N] [IsManifold 𝓘(ℝ, V n) ∞ N]
      (b : M → Bary) (c : N → Bary),
      Triangulates m b → Triangulates n c →
        Compare (Flat (n - m) b c true) (Flat (n - m) b c false) false ∧
        Compare (Smooth m n) (Flat (n - m) b c false) true := by
  sorry

end OMA.S_mo_514894
