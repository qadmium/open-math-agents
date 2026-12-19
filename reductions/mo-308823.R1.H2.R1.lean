import OMAReductions.R_mo_308823_R1

-- Reduction mo-308823.R1.H2.R1 of step mo-308823.R1.H2
-- Credit: @qadmium

namespace OMA.R_mo_308823_R1_H2_R1

open Set

private lemma common (x r : ℕ → ℕ → ℝ)
    (h : ∀ a b, ∃ N, ∀ i ≥ N, x a i - r a i ≤ x b i + r b i) :
    ∃ z : ℕ → ℝ, ∀ a, ∃ N, ∀ i ≥ N, |z i - x a i| ≤ r a i := by
  classical
  choose N hN using h
  let fits (i k : ℕ) := ∀ a ≤ k, ∀ b ≤ k, N a b ≤ i
  let j (i : ℕ) := Nat.findGreatest (fits i) i
  let T (i : ℕ) := Finset.range (j i + 1)
  have ht (i : ℕ) : (T i).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  choose m hm hmax using fun i => (T i).exists_max_image (fun a => x a i - r a i) (ht i)
  refine ⟨fun i => x (m i) i - r (m i) i, fun a => ?_⟩
  let I := Finset.range (a + 1)
  let M := I.sup fun b => I.sup (N b)
  refine ⟨max a M, fun i hi => ?_⟩
  have fitsa : fits i a := by
    intro b hb c hc
    exact le_trans (Finset.le_sup_of_le (f := fun b => I.sup (N b))
      (show b ∈ I from Finset.mem_range.mpr (by omega))
      (Finset.le_sup (f := N b) (show c ∈ I from Finset.mem_range.mpr (by omega)))) (le_max_right _ _ |>.trans hi)
  have ha : a ≤ j i := Nat.le_findGreatest ((le_max_left _ _).trans hi) fitsa
  have good : fits i (j i) := Nat.findGreatest_spec ((le_max_left _ _).trans hi) fitsa
  have ml : m i ≤ j i := Nat.le_of_lt_succ (Finset.mem_range.mp (hm i))
  have l := hmax i a (Finset.mem_range.mpr (Nat.lt_succ_of_le ha))
  have u := hN (m i) a i (good _ ml a ha)
  dsimp only at l ⊢
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma thicken (x : ℕ → ℝ) (V : ℕ → Set ℝ)
    (hV : ∀ i, IsOpen (V i) ∧ x i ∈ V i) :
    ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧ ∀ i y, |y - x i| ≤ r i → y ∈ V i := by
  choose d hd hu using fun i => Metric.isOpen_iff.mp (hV i).1 (x i) (hV i).2
  exact ⟨fun i => d i / 2, fun i => half_pos (hd i), fun i y h => hu i
    (Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact h.trans_lt (half_lt_self (hd i))))⟩

private lemma lower_of_finite (h : OMA.R_mo_308823_R1.H2)
    (f : (ℕ → ℝ) → ℕ)
    (hf : ∀ y, ∃ V : ℕ → Set ℝ, (∀ i, IsOpen (V i) ∧ y i ∈ V i) ∧
      ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ V i) → f z ≤ f y) :
    ∃ g : (ℕ → ℝ) → ℕ, (∀ y, f y ≤ g y) ∧
      ∀ y, ∃ V : ℕ → Set ℝ, (∀ i, IsOpen (V i) ∧ y i ∈ V i) ∧
        ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ V i) → g y ≤ g z := by
  classical
  let c (k : ℕ) : ℕ → ℝ := fun _ => k
  let A (y : ℕ → ℝ) := c '' Ici (f y)
  have ha (y) : (A y).Nonempty ∧ (A y).Countable :=
    ⟨⟨c (f y), f y, Set.self_mem_Ici, rfl⟩, (Set.to_countable _).image _⟩
  have hp (y : ℕ → ℝ) : ∃ V : ℕ → Set ℝ, (∀ i, IsOpen (V i) ∧ y i ∈ V i) ∧
      ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ V i) → A y ⊆ A z := by
    obtain ⟨V, hv, hs⟩ := hf y
    exact ⟨V, hv, fun z hz => image_mono (Ici_subset_Ici.mpr (hs z hz))⟩
  obtain ⟨B, hb, hloc⟩ := h A ha hp
  have inj : Function.Injective c := by
    intro a b he
    have he0 : (a : ℝ) = (b : ℝ) := congrFun he 0
    exact_mod_cast he0
  have hne (y) : (c ⁻¹' B y).Nonempty := by
    obtain ⟨a, ha⟩ := (hb y).1
    obtain ⟨i, -, hi⟩ := (hb y).2.2 ha
    exact ⟨i, show c i ∈ B y from hi.symm ▸ ha⟩
  have hfin (y) := (hb y).2.1.preimage inj.injOn
  choose g hg hmax using fun y => (hfin y).toFinset.exists_max_image id
    ((hfin y).toFinset_nonempty.mpr (hne y))
  have hmem (y) : c (g y) ∈ B y := (hfin y).mem_toFinset.mp (hg y)
  refine ⟨g, fun y => ?_, fun y => ?_⟩
  · obtain ⟨a, ha, he⟩ := (hb y).2.2 (hmem y)
    exact inj he ▸ (show f y ≤ a from ha)
  · obtain ⟨V, hv, hs⟩ := hloc y
    exact ⟨V, hv, fun z hz => hmax z (g y) ((hfin z).mem_toFinset.mpr (hs z hz (hmem y)))⟩

private lemma tube (x r y : ℕ → ℝ) (h : ∃ N, ∀ i ≥ N, |y i - x i| < r i) :
    ∃ V : ℕ → Set ℝ, (∀ i, IsOpen (V i) ∧ y i ∈ V i) ∧
      ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ V i) → ∃ N, ∀ i ≥ N, |z i - x i| < r i := by
  obtain ⟨N, hn⟩ := h
  refine ⟨fun i => if i ≥ N then Metric.ball (x i) (r i) else univ, fun i => ?_, ?_⟩
  · dsimp only
    split
    · exact ⟨Metric.isOpen_ball, Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact hn i ‹_›)⟩
    · exact ⟨isOpen_univ, mem_univ _⟩
  · rintro z ⟨M, hm⟩
    refine ⟨max N M, fun i hi => ?_⟩
    have hzi := hm i ((le_max_right _ _).trans hi)
    dsimp only at hzi
    rw [if_pos (show i ≥ N by omega)] at hzi
    rwa [← Real.dist_eq, ← Metric.mem_ball]

private lemma together (s : Set (ℕ → ℝ)) (hs : s.Nonempty) (hc : s.Countable)
    (P : (ℕ → ℝ) → (ℕ → ℝ) → Prop) (y : ℕ → ℝ)
    (h : ∀ a ∈ s, ∃ V : ℕ → Set ℝ, (∀ i, IsOpen (V i) ∧ y i ∈ V i) ∧
      ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ V i) → P z a) :
    ∃ W : ℕ → Set ℝ, (∀ i, IsOpen (W i) ∧ y i ∈ W i) ∧
      ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ W i) → ∀ a ∈ s, P z a := by
  obtain ⟨f, hf⟩ := hc.exists_surjective hs
  choose V hV hP using fun j => h (f j).val (f j).property
  obtain ⟨W, hw, hd⟩ := OMA.R_mo_308823_R1.diag y V hV
  refine ⟨W, hw, ?_⟩
  rintro z ⟨N, hz⟩ a ha
  obtain ⟨j, hj⟩ := hf ⟨a, ha⟩
  have hja : (f j).val = a := congrArg Subtype.val hj
  rw [← hja]
  exact hP j z ⟨max j N, fun i hi => hd i j (by omega) (hz i (by omega))⟩

private lemma separated_of_finite (h : OMA.R_mo_308823_R1.H2) :
    ∀ (F : (ℕ → ℝ) → ℕ → ℝ) (p : (ℕ → ℝ) → ℕ → ℝ), (∀ y i, 0 < p y i) →
    (∀ z : ℕ → ℝ, {a | ∃ x, F x = a ∧ ∃ N, ∀ i ≥ N, |z i - x i| < p x i}.Countable) →
    ∃ (L : (ℕ → ℝ) → ℕ → ℝ) (c : (ℕ → ℝ) → ℕ) (r : (ℕ → ℝ) → ℕ → ℝ),
      (∀ y, ∃ x, F x = L y ∧ ∃ N, ∀ i ≥ N, |y i - x i| < p x i) ∧ (∀ y i, 0 < r y i) ∧
      ∀ x : ℕ → ℕ → ℝ, (∀ j, c (x j) = c (x 0)) → Function.Injective (L ∘ x) →
        ∃ a b : ℕ, ∀ N, ∃ i ≥ N, x b i + r (x b) i < x a i - r (x a) i := by
  classical
  intro F p hp hc
  let A (z : ℕ → ℝ) := {a | ∃ x, F x = a ∧ ∃ N, ∀ i ≥ N, |z i - x i| < p x i}
  have hn (z) : (A z).Nonempty :=
    ⟨F z, z, rfl, 0, fun i _ => by simpa using hp z i⟩
  have hs (z) : ∃ V : ℕ → Set ℝ, (∀ i, IsOpen (V i) ∧ z i ∈ V i) ∧
      ∀ u : ℕ → ℝ, (∃ N, ∀ i ≥ N, u i ∈ V i) → A z ⊆ A u := by
    apply together (A z) (hn z) (hc z) (fun u a => a ∈ A u) z
    rintro a ⟨x, rfl, hx⟩
    obtain ⟨V, hv, hs⟩ := tube x (p x) z hx
    exact ⟨V, hv, fun u hu => ⟨x, rfl, hs u hu⟩⟩
  obtain ⟨B, hb, hloc⟩ := h A (fun z => ⟨hn z, hc z⟩) hs
  choose L hL using fun y => (hb y).1
  choose V hv hs using hloc
  choose r hr hsub using fun y => thicken y (V y) (hv y)
  refine ⟨L, fun _ => 0, r, fun y => (hb y).2.2 (hL y), hr, ?_⟩
  intro x _ hi
  by_contra! he
  obtain ⟨z, hz⟩ := common x (r ∘ x) he
  apply (Set.infinite_of_injective_forall_mem hi (s := B z) ?_) (hb z).2.1
  intro a
  obtain ⟨N, hN⟩ := hz a
  exact hs (x a) z ⟨N, fun i h => hsub _ i _ (hN i h)⟩ (hL (x a))

private lemma bounded_layers (h : ∀ f : (ℕ → ℝ) → ℕ,
    (∀ y, ∃ V : ℕ → Set ℝ, (∀ i, IsOpen (V i) ∧ y i ∈ V i) ∧
      ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ V i) → f z ≤ f y) →
    ∃ g : (ℕ → ℝ) → ℕ, (∀ y, f y ≤ g y) ∧
      ∀ y, ∃ V : ℕ → Set ℝ, (∀ i, IsOpen (V i) ∧ y i ∈ V i) ∧
        ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ V i) → g y ≤ g z)
    (D : ℕ → (ℕ → ℝ) → Set (ℕ → ℝ))
    (ne : ∀ y, ∃ i, (D i y).Nonempty) (fin : ∀ i y, (D i y).Finite)
    (op : ∀ i y a, a ∈ D i y → ∃ V : ℕ → Set ℝ, (∀ j, IsOpen (V j) ∧ y j ∈ V j) ∧
      ∀ z : ℕ → ℝ, (∃ N, ∀ j ≥ N, z j ∈ V j) → a ∈ D i z) :
    ∃ B : (ℕ → ℝ) → Set (ℕ → ℝ), (∀ y, (B y).Nonempty ∧ (B y).Finite ∧ B y ⊆ ⋃ i, D i y) ∧
      ∀ y, ∃ V : ℕ → Set ℝ, (∀ j, IsOpen (V j) ∧ y j ∈ V j) ∧
        ∀ z : ℕ → ℝ, (∃ N, ∀ j ≥ N, z j ∈ V j) → B y ⊆ B z := by
  classical
  let f (y) := Nat.find (ne y)
  have hf (y) : ∃ V : ℕ → Set ℝ, (∀ j, IsOpen (V j) ∧ y j ∈ V j) ∧
      ∀ z : ℕ → ℝ, (∃ N, ∀ j ≥ N, z j ∈ V j) → f z ≤ f y := by
    obtain ⟨a, ha⟩ := Nat.find_spec (ne y)
    obtain ⟨V, hv, hs⟩ := op _ y a ha
    exact ⟨V, hv, fun z hz => Nat.find_min' (ne z) ⟨a, hs z hz⟩⟩
  obtain ⟨g, hg, hop⟩ := h f hf
  let B (y) := ⋃ i ∈ Iic (g y), D i y
  have hne (y) : (B y).Nonempty := by
    obtain ⟨a, ha⟩ := Nat.find_spec (ne y)
    exact ⟨a, mem_iUnion₂.mpr ⟨f y, hg y, ha⟩⟩
  have hfin (y) : (B y).Finite :=
    (finite_Iic (g y)).biUnion fun i _ => fin i y
  refine ⟨B, fun y => ⟨hne y, hfin y, ?_⟩, fun y => ?_⟩
  · intro a ha
    obtain ⟨i, -, hia⟩ := mem_iUnion₂.mp ha
    exact mem_iUnion.mpr ⟨i, hia⟩
  · apply together (B y) (hne y) (hfin y).countable (fun z a => a ∈ B z) y
    intro a ha
    obtain ⟨i, hi, hia⟩ := mem_iUnion₂.mp ha
    obtain ⟨V, hv, hs⟩ := op i y a hia
    obtain ⟨W, hw, hu⟩ := hop y
    refine ⟨fun j => V j ∩ W j, fun j => ⟨(hv j).1.inter (hw j).1, (hv j).2, (hw j).2⟩, ?_⟩
    rintro z ⟨N, hz⟩
    have hle := hu z ⟨N, fun j hj => (hz j hj).2⟩
    exact mem_iUnion₂.mpr ⟨i, le_trans hi hle,
      hs z ⟨N, fun j hj => (hz j hj).1⟩⟩

private lemma from_layers (h₁ : ∀ f : (ℕ → ℝ) → ℕ,
    (∀ y, ∃ V : ℕ → Set ℝ, (∀ i, IsOpen (V i) ∧ y i ∈ V i) ∧
      ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ V i) → f z ≤ f y) →
    ∃ g : (ℕ → ℝ) → ℕ, (∀ y, f y ≤ g y) ∧
      ∀ y, ∃ V : ℕ → Set ℝ, (∀ i, IsOpen (V i) ∧ y i ∈ V i) ∧
        ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ V i) → g y ≤ g z)
    (h₂ : ∀ (F : (ℕ → ℝ) → ℕ → ℝ) (p : (ℕ → ℝ) → ℕ → ℝ), (∀ y i, 0 < p y i) →
    (∀ z : ℕ → ℝ, {a | ∃ x, F x = a ∧ ∃ N, ∀ i ≥ N, |z i - x i| < p x i}.Countable) →
    ∃ (L : (ℕ → ℝ) → ℕ → ℝ) (c : (ℕ → ℝ) → ℕ) (r : (ℕ → ℝ) → ℕ → ℝ),
      (∀ y, ∃ x, F x = L y ∧ ∃ N, ∀ i ≥ N, |y i - x i| < p x i) ∧ (∀ y i, 0 < r y i) ∧
      ∀ x : ℕ → ℕ → ℝ, (∀ j, c (x j) = c (x 0)) → Function.Injective (L ∘ x) →
        ∃ a b : ℕ, ∀ N, ∃ i ≥ N, x b i + r (x b) i < x a i - r (x a) i) : OMA.R_mo_308823_R1.H2 := by
  classical
  intro A ha hl
  choose F hf using fun x => (ha x).1
  choose V hv hs using hl
  choose p hp hps using fun x => thicken x (V x) (hv x)
  have fits (z : ℕ → ℝ) (x : ℕ → ℝ)
      (h : ∃ N, ∀ i ≥ N, |z i - x i| < p x i) : F x ∈ A z := by
    obtain ⟨N, hN⟩ := h
    exact hs x z ⟨N, fun i hi => hps x i _ (hN i hi).le⟩ (hf x)
  have hc (z : ℕ → ℝ) : {a | ∃ x, F x = a ∧ ∃ N, ∀ i ≥ N, |z i - x i| < p x i}.Countable := by
    apply (ha z).2.mono
    rintro a ⟨x, rfl, hn⟩
    exact fits z x hn
  obtain ⟨L, c, r, hL, hr, hsep⟩ := h₂ F p hp hc
  have sel (y) : L y ∈ A y := by
    obtain ⟨x, he, hn⟩ := hL y
    rw [← he]
    exact fits y x hn
  let D (j : ℕ) (z : ℕ → ℝ) :=
    {a | ∃ x : ℕ → ℝ, c x = j ∧ L x = a ∧ ∃ N, ∀ i ≥ N, |z i - x i| < min (r x i) (p x i)}
  have hne (z) : ∃ j, (D j z).Nonempty := by
    exact ⟨c z, L z, z, rfl, rfl, 0, fun i _ => by simpa using lt_min (hr z i) (hp z i)⟩
  have hfin (j z) : (D j z).Finite := by
    by_contra hi
    let d := Set.Infinite.natEmbedding (D j z) hi
    have hh (k : ℕ) : ∃ x, c x = j ∧ L x = (d k).val ∧
        ∃ N, ∀ i ≥ N, |z i - x i| < min (r x i) (p x i) := (d k).property
    choose x hj hx N hN using hh
    have hinj : Function.Injective (L ∘ x) := by
      intro a b he
      apply d.injective
      apply Subtype.ext
      exact (hx a).symm.trans (he.trans (hx b))
    obtain ⟨a, b, hab⟩ := hsep x (fun k => (hj k).trans (hj 0).symm) hinj
    obtain ⟨i, hi, hg⟩ := hab (max (N a) (N b))
    have la := (abs_lt.mp (lt_min_iff.mp (hN a i (by omega))).1).1
    have ub := (abs_lt.mp (lt_min_iff.mp (hN b i (by omega))).1).2
    linarith
  have hop : ∀ j z a, a ∈ D j z → ∃ W : ℕ → Set ℝ, (∀ i, IsOpen (W i) ∧ z i ∈ W i) ∧
      ∀ u : ℕ → ℝ, (∃ N, ∀ i ≥ N, u i ∈ W i) → a ∈ D j u := by
    rintro j z a ⟨x, he, hl, hn⟩
    obtain ⟨W, hw, hu⟩ := tube x (fun i => min (r x i) (p x i)) z hn
    exact ⟨W, hw, fun u hh => ⟨x, he, hl, hu u hh⟩⟩
  obtain ⟨B, hb, hlb⟩ := bounded_layers h₁ D hne hfin hop
  refine ⟨B, fun y => ⟨(hb y).1, (hb y).2.1, ?_⟩, hlb⟩
  intro a ha
  obtain ⟨j, hj⟩ := mem_iUnion.mp ((hb y).2.2 ha)
  obtain ⟨x, -, rfl, N, hN⟩ := hj
  exact hs x y ⟨N, fun i hi => hps x i _ (lt_min_iff.mp (hN i hi)).2.le⟩ (sel x)

private lemma micro (r x : ℕ → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ V : ℕ → Set ℝ, (∀ i, IsOpen (V i) ∧ x i ∈ V i) ∧
      ∀ y : ℕ → ℝ, (∃ N, ∀ i ≥ N, y i ∈ V i) → (∀ k : ℕ, ∃ N, ∀ i ≥ N, (k : ℝ) * |y i - x i| ≤ r i) := by
  refine ⟨fun i => Metric.ball (x i) (r i / ((i : ℝ) + 1)),
    fun i => ⟨Metric.isOpen_ball, Metric.mem_ball_self (div_pos (hr i) (by positivity))⟩, ?_⟩
  rintro y ⟨N, hn⟩ k
  refine ⟨max k N, fun i hi => ?_⟩
  have hu : |y i - x i| < r i / ((i : ℝ) + 1) := by
    rw [← Real.dist_eq]
    exact Metric.mem_ball.mp (hn i (by omega))
  have hki : (k : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (by omega)
  calc
    _ ≤ ((i : ℝ) + 1) * |y i - x i| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ ≤ r i := by rw [mul_comm]; exact ((lt_div_iff₀ (by positivity)).mp hu).le

private lemma micro_change (r x y z : ℕ → ℝ)
    (hxy : (∀ k : ℕ, ∃ N, ∀ i ≥ N, (k : ℝ) * |y i - x i| ≤ r i))
    (hxz : (∀ k : ℕ, ∃ N, ∀ i ≥ N, (k : ℝ) * |z i - x i| ≤ r i)) :
    (∀ k : ℕ, ∃ N, ∀ i ≥ N, (k : ℝ) * |z i - y i| ≤ r i) := by
  intro k
  obtain ⟨a, ha⟩ := hxy (2*k)
  obtain ⟨b, hb⟩ := hxz (2*k)
  refine ⟨max a b, fun i hi => ?_⟩
  specialize ha i (by omega)
  specialize hb i (by omega)
  push_cast at ha hb
  have h := mul_le_mul_of_nonneg_left (abs_sub_le (z i) (x i) (y i)) (Nat.cast_nonneg (α := ℝ) k)
  rw [abs_sub_comm (x i) (y i)] at h
  linarith

private lemma local_pick {I : Type} [LinearOrder I] [WellFoundedLT I]
    (A : (ℕ → ℝ) → Set (ℕ → ℝ)) (U : I → Set (ℕ → ℝ))
    (P : I → (ℕ → ℝ) → (ℕ → ℝ))
    (cov : ∀ x, ∃ i, x ∈ U i)
    (inc : ∀ i x, x ∈ U i → P i x ∈ A x)
    (step : ∀ i x, x ∈ U i → (∀ j < i, x ∉ U j) →
      ∃ V : ℕ → Set ℝ, (∀ n, IsOpen (V n) ∧ x n ∈ V n) ∧
        ∀ y : ℕ → ℝ, (∃ N, ∀ n ≥ N, y n ∈ V n) →
          y ∈ U i ∧ P i y = P i x ∧ ∀ j < i, y ∉ U j) :
    ∃ B : (ℕ → ℝ) → Set (ℕ → ℝ), (∀ y, (B y).Nonempty ∧ (B y).Finite ∧ B y ⊆ A y) ∧
      ∀ y, ∃ W : ℕ → Set ℝ,
        (∀ i, IsOpen (W i) ∧ y i ∈ W i) ∧ ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ W i) → B y ⊆ B z := by
  let f (x) := wellFounded_lt.min {i | x ∈ U i} (cov x)
  have hx (x) : x ∈ U (f x) := wellFounded_lt.min_mem _ (cov x)
  have hm (x) (i) (h : x ∈ U i) : f x ≤ i :=
    wellFounded_lt.min_le (s := {j | x ∈ U j}) h
  refine ⟨fun x => {P (f x) x}, fun x => ⟨singleton_nonempty _, finite_singleton _,
    singleton_subset_iff.mpr (inc _ x (hx x))⟩, fun x => ?_⟩
  obtain ⟨V, hv, hs⟩ := step _ x (hx x) (fun j hj hu => (hm x j hu).not_gt hj)
  refine ⟨V, hv, fun y hy => ?_⟩
  obtain ⟨hu, he, hd⟩ := hs y hy
  have heq := (hm y _ hu).antisymm (le_of_not_gt fun ht => hd _ ht (hx y))
  simpa only [heq, he] using (Subset.rfl : ({P (f x) x} : Set (ℕ → ℝ)) ⊆ _)

private lemma under_scale (h : ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (g : I → ℕ → ℝ),
    (∀ a n, 0 < g a n) ∧
    (∀ a b, a < b → ∃ N, ∀ i ≥ N, g b i ≤ g a i) ∧
    ∀ f : ℕ → ℝ, (∀ i, 0 < f i) → ∃ a N, ∀ i ≥ N, g a i ≤ f i) : OMA.R_mo_308823_R1.H2 := by
  classical
  obtain ⟨I, lo, wf, g, hg, hmono, hcof⟩ := h
  intro A ha hs
  let E (a : I) (x : ℕ → ℝ) := {y : ℕ → ℝ | (∀ k : ℕ, ∃ N, ∀ i ≥ N, (k : ℝ) * |y i - x i| ≤ g a i)}
  have hxx (a x) : x ∈ E a x := fun k => ⟨0, fun i _ => by simpa using (hg a i).le⟩
  have heq (a) (x y) (h : y ∈ E a x) : E a x = E a y := by
    ext z
    exact ⟨micro_change (g a) x y z h,
      micro_change (g a) y x z (micro_change (g a) x y x h (hxx a x))⟩
  let T (a) (x) := {v | ∀ y ∈ E a x, v ∈ A y}
  let U (a) := {x | (T a x).Nonempty}
  let pick (s : Set (ℕ → ℝ)) := Classical.epsilon fun x => x ∈ s
  apply local_pick A U (fun a x => pick (T a x))
  · intro x
    obtain ⟨v, hv⟩ := (ha x).1
    obtain ⟨V, hw, hsub⟩ := hs x
    obtain ⟨r, hr, hi⟩ := thicken x V hw
    obtain ⟨a, N, hN⟩ := hcof r hr
    refine ⟨a, v, ?_⟩
    intro y hy
    obtain ⟨M, hM⟩ := hy 1
    apply hsub y _ hv
    refine ⟨max M N, fun i h => hi i _ (le_trans ?_ (hN i (by omega)))⟩
    simpa using hM i (by omega)
  · intro a x hx
    have hu : pick (T a x) ∈ T a x := Classical.epsilon_spec hx
    exact hu x (hxx a x)
  · intro a x hx hp
    obtain ⟨V, hv, hn⟩ := micro (g a) x (hg a)
    refine ⟨V, hv, fun y hy => ?_⟩
    have he : T a x = T a y := by unfold T; rw [heq a x y (hn y hy)]
    refine ⟨show (T a y).Nonempty by rw [← he]; exact hx, congrArg pick he.symm, ?_⟩
    intro b hb
    obtain ⟨N, hN⟩ := hmono b a hb
    have hyb : y ∈ E b x := by
      intro k
      obtain ⟨M, hM⟩ := hn y hy k
      exact ⟨max M N, fun i hi => (hM i (by omega)).trans (hN i (by omega))⟩
    have ht : T b x = T b y := by unfold T; rw [heq b x y hyb]
    change ¬(T b y).Nonempty
    rw [← ht]
    exact hp b hb

private lemma partial_bound {D : Type}
    (hd : ∀ u : D → ℕ → ℕ, ∃ v : ℕ → ℕ, ∀ d N, ∃ i ≥ N, u d i < v i)
    (a : D → ℕ → ℝ) (ha : ∀ d N, ∃ i ≥ N, 0 < a d i) :
    ∃ b : ℕ → ℝ, (∀ i, 0 < b i) ∧ ∀ d N, ∃ i ≥ N, b i < a d i := by
  choose f hfi hf using ha
  choose u hu using fun d i => exists_nat_gt (1 / a d (f d i))
  obtain ⟨v, hv⟩ := hd u
  let m (i : ℕ) := (Finset.range (i+1)).sup v
  refine ⟨fun i => 1 / ((m i : ℝ) + 1), fun i => by positivity, ?_⟩
  intro d N
  obtain ⟨i, hi, h⟩ := hv d N
  refine ⟨f d i, hi.trans (hfi d i), ?_⟩
  have hvle : v i ≤ m (f d i) :=
    Finset.le_sup (f := v) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hfi d i)))
  have hb : 1 / a d (f d i) < (m (f d i) : ℝ) + 1 :=
    (hu d i).trans ((Nat.cast_lt.mpr (h.trans_le hvle)).trans (lt_add_one _))
  exact (one_div_lt (by positivity) (hf d i)).mpr hb

private lemma under_small_initial (h : ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (e : I → ℕ → ℝ),
    Function.Surjective e ∧ ∀ a : I, ∀ u : {b : I // b < a} → ℕ → ℕ,
      ∃ v : ℕ → ℕ, ∀ b N, ∃ i ≥ N, u b i < v i) : OMA.R_mo_308823_R1.H2 := by
  classical
  obtain ⟨I, lo, wf, e, he, hd⟩ := h
  intro A ha hs
  choose L hL using fun x => (ha x).1
  choose W hw hsub using hs
  choose r hr hri using fun x => thicken x (W x) (hw x)
  let U (a : I) := {x : ℕ → ℝ | (∀ k : ℕ, ∃ N, ∀ i ≥ N, (k : ℝ) * |x i - (e a) i| ≤ r (e a) i)}
  apply local_pick A U (fun a _ => L (e a))
  · intro x
    obtain ⟨a, rfl⟩ := he x
    exact ⟨a, fun k => ⟨0, fun i _ => by simpa using (hr (e a) i).le⟩⟩
  · intro a x hx
    obtain ⟨M, hM⟩ := hx 1
    apply hsub _ x _ (hL (e a))
    exact ⟨M, fun i hi => hri _ i _ (by simpa using hM i hi)⟩
  · intro a x hx prev
    have miss (j : {j : I // j < a}) : ∃ k : ℕ, ∀ N, ∃ i ≥ N,
        r (e j.val) i < (k : ℝ) * |x i - e j.val i| := by
      have hj := prev _ j.property
      change ¬ (∀ k : ℕ, ∃ N, ∀ i ≥ N, (k : ℝ) * |x i - (e j.val) i| ≤ r (e j.val) i) at hj
      push Not at hj
      exact hj
    choose k hk using miss
    let gap (j : {j : I // j < a}) (i : ℕ) :=
      ((k j : ℝ) * |x i - e j.val i| - r (e j.val) i) / ((k j : ℝ) + 1)
    have hg (j) (N) : ∃ i ≥ N, 0 < gap j i := by
      obtain ⟨i, hi, hg⟩ := hk j N
      exact ⟨i, hi, div_pos (sub_pos.mpr hg) (by positivity)⟩
    obtain ⟨b, hb, hf⟩ := partial_bound (hd a) gap hg
    obtain ⟨V, hv, ht⟩ := micro (r (e a)) x (hr (e a))
    refine ⟨fun i => V i ∩ Metric.ball (x i) (b i),
      fun i => ⟨(hv i).1.inter Metric.isOpen_ball, (hv i).2, Metric.mem_ball_self (hb i)⟩, ?_⟩
    rintro y ⟨N, hN⟩
    have hxy := ht y ⟨N, fun i hi => (hN i hi).1⟩
    have hy : y ∈ U a :=
      micro_change (r (e a)) x (e a) y (fun k => by
        obtain ⟨M, hm⟩ := hx k
        exact ⟨M, fun i hi => by rw [abs_sub_comm]; exact hm i hi⟩) hxy
    refine ⟨hy, rfl, ?_⟩
    intro j hj hyj
    let s : {j : I // j < a} := ⟨j, hj⟩
    obtain ⟨M, hM⟩ := hyj (k s)
    obtain ⟨i, hi, hbi⟩ := hf s (max N M)
    have small : |x i - y i| < gap s i := by
      rw [abs_sub_comm, ← Real.dist_eq]
      exact (Metric.mem_ball.mp (hN i (by omega)).2).trans hbi
    have hgap := (lt_div_iff₀ (by positivity : 0 < (k s : ℝ) + 1)).mp small
    have hdist := mul_le_mul_of_nonneg_left (abs_sub_le (x i) (y i) (e j i))
      (Nat.cast_nonneg (α := ℝ) (k s))
    change |x i - y i| * ((k s : ℝ) + 1) < (k s : ℝ) * |x i - e j i| - r (e j) i at hgap
    linarith [hM i (by omega), abs_nonneg (x i - y i)]

private lemma rank_to_intervals (h : ∀ f : (ℕ → ℝ) → ℕ,
    (∀ y, ∃ V : ℕ → Set ℝ, (∀ i, IsOpen (V i) ∧ y i ∈ V i) ∧
      ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ V i) → f z ≤ f y) →
    ∃ g : (ℕ → ℝ) → ℕ, (∀ y, f y ≤ g y) ∧
      ∀ y, ∃ V : ℕ → Set ℝ, (∀ i, IsOpen (V i) ∧ y i ∈ V i) ∧
        ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ V i) → g y ≤ g z) :
    ∀ (f : (ℕ → ℝ) → ℕ) (p : (ℕ → ℝ) → ℕ → ℝ), (∀ y i, 0 < p y i) →
    (∀ x y : ℕ → ℝ, (∃ N, ∀ i ≥ N, |y i - x i| < p x i) → f y ≤ f x) →
    ∃ r : (ℕ → ℝ) → ℕ → ℝ, (∀ y i, 0 < r y i) ∧
      ∀ x : ℕ → ℕ → ℝ, (∀ j, j < f (x j)) →
        ∃ a b : ℕ, ∀ N, ∃ i ≥ N, x b i + r (x b) i < x a i - r (x a) i := by
  intro f p hp hle
  have hf (x : ℕ → ℝ) : ∃ V : ℕ → Set ℝ, (∀ i, IsOpen (V i) ∧ x i ∈ V i) ∧
      ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ V i) → f z ≤ f x := by
    refine ⟨fun i => Metric.ball (x i) (p x i),
      fun i => ⟨Metric.isOpen_ball, Metric.mem_ball_self (hp x i)⟩, ?_⟩
    rintro z ⟨N, hn⟩
    exact hle x z ⟨N, fun i hi => by rw [← Real.dist_eq]; exact Metric.mem_ball.mp (hn i hi)⟩
  obtain ⟨g, hg, hloc⟩ := h f hf
  choose V hv hs using hloc
  choose r hr hsub using fun y => thicken y (V y) (hv y)
  refine ⟨r, hr, fun x hx => ?_⟩
  by_contra! he
  obtain ⟨z, hz⟩ := common x (r ∘ x) he
  obtain ⟨M, hM⟩ := hz (g z)
  have ht := hs (x (g z)) z ⟨M, fun i hi => hsub _ _ _ (hM i hi)⟩
  exact (hx (g z)).not_ge ((hg _).trans ht)

private lemma intervals_to_rank (h : ∀ (f : (ℕ → ℝ) → ℕ) (p : (ℕ → ℝ) → ℕ → ℝ), (∀ y i, 0 < p y i) →
    (∀ x y : ℕ → ℝ, (∃ N, ∀ i ≥ N, |y i - x i| < p x i) → f y ≤ f x) →
    ∃ r : (ℕ → ℝ) → ℕ → ℝ, (∀ y i, 0 < r y i) ∧
      ∀ x : ℕ → ℕ → ℝ, (∀ j, j < f (x j)) →
        ∃ a b : ℕ, ∀ N, ∃ i ≥ N, x b i + r (x b) i < x a i - r (x a) i) :
    ∀ f : (ℕ → ℝ) → ℕ,
    (∀ y, ∃ V : ℕ → Set ℝ, (∀ i, IsOpen (V i) ∧ y i ∈ V i) ∧
      ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ V i) → f z ≤ f y) →
    ∃ g : (ℕ → ℝ) → ℕ, (∀ y, f y ≤ g y) ∧
      ∀ y, ∃ V : ℕ → Set ℝ, (∀ i, IsOpen (V i) ∧ y i ∈ V i) ∧
        ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ V i) → g y ≤ g z := by
  intro f hf
  choose V hv hs using hf
  choose p hp hps using fun x => thicken x (V x) (hv x)
  obtain ⟨r, hr, hsep⟩ := h f p hp (by
    rintro x y ⟨N, hn⟩
    exact hs x y ⟨N, fun i hi => hps x i _ (hn i hi).le⟩)
  let T (z : ℕ → ℝ) := {k | ∃ x : ℕ → ℝ, f x = k ∧ ∃ N, ∀ i ≥ N, |z i - x i| < r x i}
  have hself (z) : f z ∈ T z := ⟨z, rfl, 0, fun i _ => by simpa using hr z i⟩
  have hb (z) : BddAbove (T z) := by
    by_contra he
    have hx (j : ℕ) : ∃ x : ℕ → ℝ, j < f x ∧ ∃ N, ∀ i ≥ N, |z i - x i| < r x i := by
      obtain ⟨k, ⟨x, rfl, hn⟩, hlt⟩ := not_bddAbove_iff.mp he j
      exact ⟨x, hlt, hn⟩
    choose x hfx N hN using hx
    obtain ⟨a, b, hab⟩ := hsep x hfx
    obtain ⟨i, hi, hbad⟩ := hab (max (N a) (N b))
    linarith [(abs_lt.mp (hN a i (by omega))).1, (abs_lt.mp (hN b i (by omega))).2]
  refine ⟨fun z => sSup (T z), fun z => le_csSup (hb z) (hself z), fun z => ?_⟩
  obtain ⟨x, he, hn⟩ := Nat.sSup_mem (show (T z).Nonempty from ⟨_, hself z⟩) (hb z)
  obtain ⟨W, hw, hu⟩ := tube x (r x) z hn
  exact ⟨W, hw, fun y hy => le_csSup (hb y) ⟨x, he, hu y hy⟩⟩

def H1 : Prop :=
  ¬ (∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (g : I → ℕ → ℝ),
    (∀ a n, 0 < g a n) ∧
    (∀ a b, a < b → ∃ N, ∀ i ≥ N, g b i ≤ g a i) ∧
    ∀ f : ℕ → ℝ, (∀ i, 0 < f i) → ∃ a N, ∀ i ≥ N, g a i ≤ f i) →
  ¬ (∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (e : I → ℕ → ℝ),
    Function.Surjective e ∧ ∀ a : I, ∀ u : {b : I // b < a} → ℕ → ℕ,
      ∃ v : ℕ → ℕ, ∀ b N, ∃ i ≥ N, u b i < v i) →
  ∀ (f : (ℕ → ℝ) → ℕ) (p : (ℕ → ℝ) → ℕ → ℝ), (∀ y i, 0 < p y i) →
    (∀ x y : ℕ → ℝ, (∃ N, ∀ i ≥ N, |y i - x i| < p x i) → f y ≤ f x) →
    ∃ r : (ℕ → ℝ) → ℕ → ℝ, (∀ y i, 0 < r y i) ∧
      ∀ x : ℕ → ℕ → ℝ, (∀ j, j < f (x j)) →
        ∃ a b : ℕ, ∀ N, ∃ i ≥ N, x b i + r (x b) i < x a i - r (x a) i

def H2 : Prop :=
  ¬ (∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (g : I → ℕ → ℝ),
    (∀ a n, 0 < g a n) ∧
    (∀ a b, a < b → ∃ N, ∀ i ≥ N, g b i ≤ g a i) ∧
    ∀ f : ℕ → ℝ, (∀ i, 0 < f i) → ∃ a N, ∀ i ≥ N, g a i ≤ f i) →
  ¬ (∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (e : I → ℕ → ℝ),
    Function.Surjective e ∧ ∀ a : I, ∀ u : {b : I // b < a} → ℕ → ℕ,
      ∃ v : ℕ → ℕ, ∀ b N, ∃ i ≥ N, u b i < v i) →
  ∀ (F : (ℕ → ℝ) → ℕ → ℝ) (p : (ℕ → ℝ) → ℕ → ℝ), (∀ y i, 0 < p y i) →
    (∀ z : ℕ → ℝ, {a | ∃ x, F x = a ∧ ∃ N, ∀ i ≥ N, |z i - x i| < p x i}.Countable) →
    ∃ (L : (ℕ → ℝ) → ℕ → ℝ) (c : (ℕ → ℝ) → ℕ) (r : (ℕ → ℝ) → ℕ → ℝ),
      (∀ y, ∃ x, F x = L y ∧ ∃ N, ∀ i ≥ N, |y i - x i| < p x i) ∧ (∀ y i, 0 < r y i) ∧
      ∀ x : ℕ → ℕ → ℝ, (∀ j, c (x j) = c (x 0)) → Function.Injective (L ∘ x) →
        ∃ a b : ℕ, ∀ N, ∃ i ≥ N, x b i + r (x b) i < x a i - r (x a) i

theorem necessary (h : OMA.R_mo_308823_R1.H2) : H1 ∧ H2 := by
  exact ⟨fun _ _ => rank_to_intervals (lower_of_finite h),
    fun _ _ => separated_of_finite h⟩

theorem main : H1 → H2 → OMA.R_mo_308823_R1.H2 := by
  intro h₁ h₂
  by_cases h : ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (g : I → ℕ → ℝ),
        (∀ a n, 0 < g a n) ∧
        (∀ a b, a < b → ∃ N, ∀ i ≥ N, g b i ≤ g a i) ∧
        ∀ f : ℕ → ℝ, (∀ i, 0 < f i) → ∃ a N, ∀ i ≥ N, g a i ≤ f i
  · exact under_scale h
  by_cases e : ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (e : I → ℕ → ℝ),
        Function.Surjective e ∧ ∀ a : I, ∀ u : {b : I // b < a} → ℕ → ℕ,
          ∃ v : ℕ → ℕ, ∀ b N, ∃ i ≥ N, u b i < v i
  · exact under_small_initial e
  exact from_layers (intervals_to_rank (h₁ h e)) (h₂ h e)

end OMA.R_mo_308823_R1_H2_R1
