import Mathlib

/-!
# Projective dimension of analytic coherent sheaves

Source: https://mathoverflow.net/questions/490328
Credit: @qadmium
Stacks Project, Tags 01BU and 06XP, Definition 13.27.4 and Lemma 13.27.5. Scalars on an open set are represented by functions holomorphic there, with action independent of values outside. A degree k+1 extension is a splice of k+1 short exact sequences of coherent modules. Two such extensions define the same class exactly when they admit a common refinement fixing both endpoints.
-/

namespace OMA.S_mo_490328

open scoped Manifold
open TopologicalSpace

abbrev Model (d : ℕ) := EuclideanSpace ℂ (Fin d)

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Model d) X]

def Hol (d : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (Model d) X]
    (U : Opens X) (a : X → ℂ) : Prop :=
  MDifferentiableOn 𝓘(ℂ, Model d) 𝓘(ℂ, ℂ) a U

structure AnalyticModule (d : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Model d) X] where
  obj : Opens X → AddCommGrpCat.{0}
  res : ∀ {V U : Opens X}, V ≤ U → (obj U →+ obj V)
  ident : ∀ U (s : obj U), res le_rfl s = s
  trans : ∀ {U V W : Opens X} (h : V ≤ U) (k : W ≤ V) (s : obj U),
    res k (res h s) = res (k.trans h) s
  glue : ∀ (U : Opens X) (I : Type) (V : I → Opens X) (h : ∀ i, V i ≤ U),
    (∀ x ∈ U, ∃ i, x ∈ V i) → ∀ s : ∀ i, obj (V i),
    (∀ i j, res (inf_le_left (b := V j)) (s i) = res (inf_le_right (a := V i)) (s j)) →
    ∃! t : obj U, ∀ i, res (h i) t = s i
  mul : ∀ U, (X → ℂ) → (obj U →+ obj U)
  one : ∀ U (s : obj U), mul U 1 s = s
  plus : ∀ U a b, Hol d U a → Hol d U b → ∀ s, mul U (a + b) s = mul U a s + mul U b s
  times : ∀ U a b, Hol d U a → Hol d U b → ∀ s, mul U (a * b) s = mul U a (mul U b s)
  local_mul : ∀ {U V} (h : V ≤ U) a b, Hol d U a → Hol d V b → Set.EqOn a b V →
    ∀ s, res h (mul U a s) = mul V b (res h s)

def Relates (F : AnalyticModule d X) {U : Opens X} {k : ℕ} (s : Fin k → F.obj U)
    {V : Opens X} (h : V ≤ U) (a : Fin k → X → ℂ) : Prop :=
  (∀ i, Hol d V (a i)) ∧ ∑ i, F.mul V (a i) (F.res h (s i)) = 0

def Coherent (F : AnalyticModule d X) : Prop :=
  (∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∃ (k : ℕ) (s : Fin k → F.obj U),
    ∀ (V : Opens X) (h : V ≤ U) (t : F.obj V), ∀ y ∈ V, ∃ (W : Opens X) (e : W ≤ V),
      y ∈ W ∧ ∃ a : Fin k → X → ℂ, (∀ i, Hol d W (a i)) ∧
        F.res e t = ∑ i, F.mul W (a i) (F.res (e.trans h) (s i))) ∧
  ∀ (U : Opens X) (k : ℕ) (s : Fin k → F.obj U), ∀ x ∈ U, ∃ (V : Opens X) (h : V ≤ U),
    x ∈ V ∧ ∃ (m : ℕ) (b : Fin m → Fin k → X → ℂ),
      (∀ j, Relates F s h (b j)) ∧
      ∀ (W : Opens X) (e : W ≤ V) (a : Fin k → X → ℂ), Relates F s (e.trans h) a →
        ∀ y ∈ W, ∃ Z : Opens X, Z ≤ W ∧ y ∈ Z ∧ ∃ r : Fin m → X → ℂ,
          (∀ j, Hol d Z (r j)) ∧ ∀ i, ∀ z ∈ Z, a i z = ∑ j, r j z * b j i z

abbrev Coh (d : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Model d) X] :=
  {F : AnalyticModule d X // Coherent F}

structure Arrow (F G : Coh d X) where
  app : ∀ U, F.val.obj U →+ G.val.obj U
  natural : ∀ {U V : Opens X} (h : V ≤ U) s, app V (F.val.res h s) = G.val.res h (app U s)
  linear : ∀ U a, Hol d U a → ∀ s, app U (F.val.mul U a s) = G.val.mul U a (app U s)

def identity (F : Coh d X) : Arrow F F where
  app U := AddMonoidHom.id (F.val.obj U)
  natural := by intros; rfl
  linear := by intros; rfl

structure Row (A B : Coh d X) where
  mid : Coh d X
  inc : Arrow A mid
  out : Arrow mid B
  mono : ∀ U, Function.Injective (inc.app U)
  exactAt : ∀ U s, out.app U s = 0 ↔ ∃ r, inc.app U r = s
  epi : ∀ U (s : B.val.obj U), ∀ x ∈ U, ∃ (V : Opens X) (h : V ≤ U),
    x ∈ V ∧ ∃ t, out.app V t = B.val.res h s

def Diagram {A B A' B' : Coh d X} (e : Row A B) (e' : Row A' B')
    (u : Arrow A A') (v : Arrow B B') : Prop :=
  ∃ w : Arrow e.mid e'.mid,
    (∀ U s, w.app U (e.inc.app U s) = e'.inc.app U (u.app U s)) ∧
    (∀ U s, e'.out.app U (w.app U s) = v.app U (e.out.app U s))

inductive Extension (F : Coh d X) : ℕ → Coh d X → Type 1 where
  | last {G} : Row G F → Extension F 0 G
  | join {k G H} : Row G H → Extension F k H → Extension F (k + 1) G

inductive Over (F : Coh d X) : ∀ {k G G'}, Arrow G G' →
    Extension F k G → Extension F k G' → Prop where
  | last {G G'} {u : Arrow G G'} {e : Row G F} {e' : Row G' F} :
      Diagram e e' u (identity F) → Over F u (.last e) (.last e')
  | join {k G G' H H'} {u : Arrow G G'} {v : Arrow H H'}
      {e : Row G H} {e' : Row G' H'} {a : Extension F k H} {b : Extension F k H'} :
      Diagram e e' u v → Over F v a b → Over F u (.join e a) (.join e' b)

theorem main :
    ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      [ChartedSpace (Model d) X] [IsManifold 𝓘(ℂ, Model d) 1 X] (F G : Coh d X),
      ∃ n : ℕ, 0 < n ∧ ∀ k : ℕ, n ≤ k + 1 → ∀ a b : Extension F k G,
        ∃ c : Extension F k G, Over F (identity G) c a ∧ Over F (identity G) c b := by
  sorry

end OMA.S_mo_490328
