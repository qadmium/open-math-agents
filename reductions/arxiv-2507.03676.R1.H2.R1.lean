import OMAReductions.R_arxiv_2507_03676_R1

-- Reduction arxiv-2507.03676.R1.H2.R1 of step arxiv-2507.03676.R1.H2
-- Credit: @qadmium

namespace OMA.R_arxiv_2507_03676_R1_H2_R1

open Finset
open OMA.S_arxiv_2507_03676

private lemma lower_bound (d : ℕ) (hd : 2 ≤ d) (x : ℝ) (hx : ExtensionAt d x) :
    (d : ℝ) / (d + 1) ≤ x := by
  classical
  by_contra! hlt
  let γ := ((d : ℝ)/(d+1) - x) / 2
  have hγ : 0 < γ := by unfold γ; linarith
  obtain ⟨η, hη, N, hN⟩ := hx γ hγ
  obtain ⟨K,hK⟩ := exists_nat_gt (1 / γ)
  let k := K + N + 1
  let n := k * (d + 1)
  have hk : 0 < k := by unfold k; omega
  have hkn : k ≤ n := Nat.le_mul_of_pos_right _ (Nat.succ_pos d)
  have hk1 : k + 1 ≤ n := by
    unfold n
    rw [Nat.mul_add, Nat.mul_one]
    have : 0 < k*d := by positivity
    omega
  have hslack : (1:ℝ) ≤ γ * k := by
    have hak := (div_lt_iff₀ hγ).mp hK
    have hkk : (K:ℝ) ≤ k := by exact_mod_cast (show K ≤ k by unfold k; omega)
    nlinarith
  let A : Finset (Fin n) := (univ : Finset (Fin (k+1))).image (Fin.castLE hk1)
  have hA : A.card = k + 1 := by
    unfold A
    rw [ card_image_of_injective _ (Fin.castLE_injective hk1)]
    simp
  let G : SimpleGraph (Fin n) := {
    Adj := fun a b => a ≠ b ∧ (a ∉ A ∨ b ∉ A)
    symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  let E : Fin k × Fin (d+1) ≃ Fin n := finProdFinEquiv
  let H : SimpleGraph (Fin n) := {
    Adj := fun a b => a ≠ b ∧ (E.symm a).1 = (E.symm b).1
    symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have degG (a : Fin n) : (x + γ) * n ≤ ((G.neighborSet a).ncard : ℝ) := by
    have hc : ((G.neighborSet a)ᶜ).ncard ≤ k+1 := by
      by_cases ha : a ∈ A
      · rw [← hA, ← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard ?_
        intro b hb
        by_contra hb'
        exact hb ⟨fun he => hb' (he ▸ ha), Or.inr hb'⟩
      · have : ((G.neighborSet a)ᶜ) ⊆ {a} := by
          intro b hb
          by_contra h
          exact hb ⟨fun he => h he.symm, Or.inl ha⟩
        simpa using (Set.ncard_le_ncard this).trans (show ({a} : Set (Fin n)).ncard ≤ k+1 by simp)
    have hcount := Set.ncard_compl_add_ncard (G.neighborSet a)
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hcount
    have hreal : (n:ℝ) ≤ k + 1 + ((G.neighborSet a).ncard:ℝ) := by
      exact_mod_cast (show n ≤ k + 1 + (G.neighborSet a).ncard by omega)
    have he : ((d:ℝ)/(d+1)) * n = n - (k:ℝ) := by
      dsimp [n]
      push_cast
      field_simp
      ring
    have hc' : (k:ℝ) ≤ n := by exact_mod_cast hkn
    have hsum : x + γ + γ = (d:ℝ)/(d+1) := by unfold γ; ring
    rw [← hsum] at he
    nlinarith
  have degH (a : Fin n) : (H.neighborSet a).ncard ≤ d := by
    let B := (univ : Finset (Fin (d+1))).erase (E.symm a).2
    have he : H.neighborSet a ⊆ (fun i => E ((E.symm a).1,i)) '' (B : Set (Fin (d+1))) := by
      intro b hb
      change a ≠ b ∧ (E.symm a).1 = (E.symm b).1 at hb
      refine ⟨(E.symm b).2, mem_erase.mpr ⟨?_, mem_univ _⟩, ?_⟩
      · intro h
        exact hb.1 (E.symm.injective (Prod.ext hb.2 h.symm))
      · rw [hb.2]
        exact E.apply_symm_apply _
    apply (Set.ncard_le_ncard he).trans
    apply (Set.ncard_image_le (Set.toFinite _)).trans
    simp [B]
  let f : ↥(∅ : Finset (Fin n)) ↪ Fin n := Function.Embedding.subtype _
  obtain ⟨g, h, -⟩ := hN n (le_trans (show N ≤ k by unfold k; omega) hkn) G H degG degH ∅ f
    (by simp; positivity) (by intro a; exact False.elim (notMem_empty _ a.property))
  have hg : Function.Surjective g := Finite.surjective_of_injective g.injective
  let e := Equiv.ofBijective g ⟨g.injective,hg⟩
  have hinj : Set.InjOn (fun x => (E.symm (e.symm x)).1) (A : Set (Fin n)) := by
    intro x hx y hy he
    by_contra hxy
    have adj := h _ _ (show H.Adj (e.symm x) (e.symm y) from
      ⟨fun h' => hxy (e.symm.injective h'), he⟩)
    change G.Adj (e (e.symm x)) (e (e.symm y)) at adj
    rw [e.apply_symm_apply, e.apply_symm_apply] at adj
    exact adj.2.elim (fun h' => h' hx) (fun h' => h' hy)
  have hsize := Finset.card_le_card_of_injOn (fun x => (E.symm (e.symm x)).1)
    (s := A) (t := univ) (fun _ _ => mem_univ _) hinj
  simp [hA] at hsize

private lemma prescribe {n : ℕ} (S : Finset (Fin n)) (f : ↥S ↪ Fin n)
    (π : Equiv.Perm (Fin n)) :
    ∃ (g : Equiv.Perm (Fin n)) (W : Finset (Fin n)), S ⊆ W ∧ W.card ≤ 2 * S.card ∧
      (∀ x : ↥S, g x.val = f x) ∧ ∀ x ∉ W, g x = π x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨π, ∅, by simp⟩
  | @insert a S ha ih =>
    let e : ↥S ↪ ↥(insert a S) :=
      ⟨fun x => ⟨x.val, mem_insert_of_mem x.property⟩, fun _ _ h => Subtype.ext (congrArg (fun y : ↥(insert a S) => y.val) h)⟩
    obtain ⟨g, W, hS, hW, h, hπ⟩ := ih (e.trans f)
    let t : ↥(insert a S) := ⟨a, mem_insert_self a S⟩
    let b := g.symm (f t)
    have hb : g b = f t := g.apply_symm_apply _
    have free : b ∉ S := by
      intro hbs
      have heq : f (e ⟨b,hbs⟩) = f t := (h ⟨b,hbs⟩).symm.trans hb
      have he : b = a := congrArg Subtype.val (f.injective heq)
      exact ha (he ▸ hbs)
    refine ⟨(Equiv.swap a b).trans g, insert b (insert a W),
      fun v hv => mem_insert_of_mem (Finset.insert_subset_insert a hS hv), ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem ha]
      have := card_insert_le b (insert a W)
      have := card_insert_le a W
      omega
    · rintro ⟨x,hx⟩
      change g (Equiv.swap a b x) = _
      rcases mem_insert.mp hx with rfl | hx'
      · rw [Equiv.swap_apply_left]
        exact hb
      · rw [Equiv.swap_apply_of_ne_of_ne (show x ≠ a by rintro rfl; contradiction)
          (show x ≠ b by rintro rfl; contradiction)]
        exact h ⟨x,hx'⟩
    · intro x hx
      simp only [mem_insert, not_or] at hx
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hx.2.1 hx.1, hπ x hx.2.2]

open scoped Classical

private lemma match_rest {n k : ℕ} (G H : SimpleGraph (Fin n))
    (π g : Equiv.Perm (Fin n)) (U V D : Finset (Fin n))
    (hV : V ⊆ U) (hD : D.card ≤ k) (hu : U \ D ⊆ V)
    (same : ∀ x ∈ U, x ∉ D → g x = π x)
    (good : ∀ x ∉ V, ∀ y ∉ V, H.Adj x y → G.Adj (g x) (g y))
    (safe : ∀ x ∈ V, ∀ y, H.Adj x y → y ∉ V ∧ g y = π y)
    (room : ∀ A ⊆ U, A.Nonempty →
      A.card + k ≤ (U.filter (fun z => ∃ x ∈ A, ∀ y, H.Adj x y → G.Adj (π z) (π y))).card ∨
      ∀ b, ∃ x ∈ A, ∀ y, H.Adj x y → G.Adj b (π y)) :
    ∃ e : Fin n ↪ Fin n, (∀ x y, H.Adj x y → G.Adj (e x) (e y)) ∧
      ∀ x ∉ V, e x = g x := by
  let C := fun x : ↥V => V.filter (fun z => ∀ y, H.Adj x.val y → G.Adj (g z) (π y))
  have hall (B : Finset ↥V) : B.card ≤ (B.biUnion C).card := by
    rcases B.eq_empty_or_nonempty with rfl | hB
    · simp
    let A := B.image Subtype.val
    have hA : A ⊆ V := by
      intro x hx
      obtain ⟨z, -, rfl⟩ := mem_image.mp hx
      exact z.property
    have he (z : Fin n) (hz : z ∈ V)
        (he' : ∃ x ∈ A, ∀ y, H.Adj x y → G.Adj (g z) (π y)) : z ∈ B.biUnion C := by
      obtain ⟨x, hx, h⟩ := he'
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      exact mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨hz,h⟩⟩
    have hsize : A.card = B.card := card_image_of_injective _ Subtype.val_injective
    rw [← hsize]
    rcases room A (hA.trans hV) (hB.image _) with h | h
    · let P := U.filter (fun z => ∃ x ∈ A, ∀ y, H.Adj x y → G.Adj (π z) (π y))
      have hs : P \ D ⊆ B.biUnion C := by
        intro z hz
        obtain ⟨hz',hzD⟩ := mem_sdiff.mp hz
        obtain ⟨hzU,hzP⟩ := mem_filter.mp hz'
        apply he z (hu (mem_sdiff.mpr ⟨hzU,hzD⟩))
        rwa [same z hzU hzD]
      have := card_sdiff_add_card_inter P D
      have := card_le_card (inter_subset_right (s₁ := P) (s₂ := D))
      apply le_trans _ (card_le_card hs)
      change A.card + k ≤ P.card at h
      omega
    · exact card_le_card (hA.trans fun z hz => he z hz (h (g z)))
  obtain ⟨m,hm,hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective C).mp hall
  let f := fun x : Fin n => if hx : x ∈ V then m ⟨x,hx⟩ else x
  have mem (x : ↥V) : m x ∈ V := (mem_filter.mp (hmem x)).1
  have hf : Function.Injective f := by
    intro x y heq
    dsimp [f] at heq
    split_ifs at heq with hx hy hy
    · exact congrArg Subtype.val (hm heq)
    · exact False.elim (hy (heq ▸ mem ⟨x,hx⟩))
    · exact False.elim (hx (heq.symm ▸ mem ⟨y,hy⟩))
    · exact heq
  have out (x : Fin n) (hx : x ∉ V) : f x = x := dif_neg hx
  have one (x y : Fin n) (hx : x ∈ V) (hxy : H.Adj x y) : G.Adj (g (f x)) (g (f y)) := by
    obtain ⟨hy,hey⟩ := safe x hx y hxy
    rw [out y hy, hey, show f x = m ⟨x,hx⟩ from dif_pos hx]
    exact (mem_filter.mp (hmem ⟨x,hx⟩)).2 y hxy
  refine ⟨⟨fun x => g (f x), g.injective.comp hf⟩, ?_, fun x hx => congrArg g (out x hx)⟩
  intro x y hxy
  change G.Adj (g (f x)) (g (f y))
  by_cases hx : x ∈ V
  · exact one x y hx hxy
  by_cases hy : y ∈ V
  · exact (one y x hy hxy.symm).symm
  rw [out x hx, out y hy]
  exact good x hx y hy hxy

private lemma repair {n d k : ℕ} (G H : SimpleGraph (Fin n))
    (deg : ∀ x, (H.neighborSet x).ncard ≤ d)
    (π : Equiv.Perm (Fin n)) (U V : Finset (Fin n)) (hV : V ⊆ U)
    (common : ∀ L : Finset (Fin n), L.card ≤ d →
      k ≤ (U.filter (fun z => ∀ y ∈ L, G.Adj (π z) y)).card)
    (room : ∀ A ⊆ U, A.Nonempty →
      A.card + k ≤ (U.filter (fun z => ∃ x ∈ A, ∀ y, H.Adj x y → G.Adj (π z) (π y))).card ∨
      ∀ b, ∃ x ∈ A, ∀ y, H.Adj x y → G.Adj b (π y))
    (T D : Finset (Fin n)) (g : Equiv.Perm (Fin n))
    (hD : D.card + T.card ≤ k) (hu : U \ D ⊆ V)
    (same : ∀ x ∈ U, x ∉ D → g x = π x)
    (avoid : ∀ a ∈ T, a ∉ V)
    (good : ∀ x ∉ V, x ∉ T → ∀ y ∉ V, y ∉ T → H.Adj x y → G.Adj (g x) (g y))
    (safe : ∀ x ∈ V, ∀ y, H.Adj x y → y ∉ V ∧ y ∉ T ∧ g y = π y) :
    ∃ e : Fin n ↪ Fin n, (∀ x y, H.Adj x y → G.Adj (e x) (e y)) ∧
      ∀ x ∉ V, x ∉ T → e x = g x := by
  induction T using Finset.induction_on generalizing D g with
  | empty =>
    obtain ⟨e,h,h'⟩ := match_rest G H π g U V D hV (by simpa using hD) hu same
      (fun x hx y hy => good x hx (notMem_empty x) y hy (notMem_empty y))
      (fun x hx y hy => ⟨(safe x hx y hy).1, (safe x hx y hy).2.2⟩) room
    exact ⟨e,h,fun x hx _ => h' x hx⟩
  | @insert a T ha ih =>
    let L := ((H.neighborSet a).toFinset).image g
    have hL : L.card ≤ d := by
      apply card_image_le.trans
      rw [← Set.ncard_eq_toFinset_card']
      exact deg _
    rw [card_insert_of_notMem ha] at hD
    obtain ⟨b, hb, hbD⟩ := exists_mem_notMem_of_card_lt_card
      (lt_of_lt_of_le (show D.card < k by omega) (common L hL))
    obtain ⟨hbU, hbL⟩ := mem_filter.mp hb
    have hbV := hu (mem_sdiff.mpr ⟨hbU, hbD⟩)
    have haV := avoid a (mem_insert_self _ _)
    let g' := (Equiv.swap a b).trans g
    have eq (y : Fin n) (hy : y ≠ a) (hyV : y ∉ V) : g' y = g y :=
      congrArg g (Equiv.swap_apply_of_ne_of_ne hy (show y ≠ b by rintro rfl; contradiction))
    have hnew (y : Fin n) (hy : y ∉ V) (hay : H.Adj a y) : G.Adj (g' a) (g' y) := by
      have he : g' a = π b := by
        rw [show g' a = g b from congrArg g (Equiv.swap_apply_left a b), same b hbU hbD]
      rw [he, eq y hay.ne.symm hy]
      exact hbL (g y) (mem_image_of_mem _ (Set.mem_toFinset.mpr hay))
    have good' : ∀ x ∉ V, x ∉ T → ∀ y ∉ V, y ∉ T → H.Adj x y → G.Adj (g' x) (g' y) := by
      intro x hx ht y hy hu' hxy
      by_cases hxa : x = a
      · subst x
        exact hnew y hy hxy
      by_cases hya : y = a
      · subst y
        exact (hnew x hx hxy.symm).symm
      rw [eq x hxa hx, eq y hya hy]
      exact good x hx (by simp [hxa, ht]) y hy (by simp [hya,hu']) hxy
    have safe' : ∀ x ∈ V, ∀ y, H.Adj x y → y ∉ V ∧ y ∉ T ∧ g' y = π y := by
      intro x hx y hxy
      obtain ⟨hyv, hyt, he⟩ := safe x hx y hxy
      simp only [mem_insert, not_or] at hyt
      exact ⟨hyv,hyt.2,(eq y hyt.1 hyv).trans he⟩
    have same' : ∀ x ∈ U, x ∉ insert b D → g' x = π x := by
      intro x hx h
      simp only [mem_insert, not_or] at h
      have hxV := hu (mem_sdiff.mpr ⟨hx,h.2⟩)
      have hxa : x ≠ a := fun he => haV (he ▸ hxV)
      exact (congrArg g (Equiv.swap_apply_of_ne_of_ne hxa h.1)).trans (same x hx h.2)
    obtain ⟨e, h, he⟩ := ih (insert b D) g' (by rw [card_insert_of_notMem hbD]; omega)
      (fun x hx => hu (sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _) hx))
      same' (fun x hx => avoid x (mem_insert_of_mem hx)) good' safe'
    refine ⟨e,h,?_⟩
    intro x hx ht
    simp only [mem_insert, not_or] at ht
    exact (he x hx ht.2).trans (eq x ht.1 hx)

private lemma close_under_neighbors {n d : ℕ} (H : SimpleGraph (Fin n))
    (deg : ∀ v, (H.neighborSet v).ncard ≤ d) (W : Finset (Fin n)) :
    ∃ B : Finset (Fin n), W ⊆ B ∧ B.card ≤ W.card * (d+1) ∧
      ∀ x ∈ W, ∀ y, H.Adj x y → y ∈ B := by
  let F := fun v => (H.neighborSet v).toFinset
  have hs : (W.biUnion F).card ≤ W.card * d := by
    apply card_biUnion_le_card_mul
    intro a _
    unfold F
    rw [← Set.ncard_eq_toFinset_card']
    exact deg _
  refine ⟨W ∪ W.biUnion F, subset_union_left, ?_, ?_⟩
  · have := card_union_le W (W.biUnion F)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · intro x hx y hxy
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,Set.mem_toFinset.mpr hxy⟩)

private lemma extend_from_buffer {n d k : ℕ} (G H : SimpleGraph (Fin n))
    (deg : ∀ x, (H.neighborSet x).ncard ≤ d)
    (π : Equiv.Perm (Fin n)) (U : Finset (Fin n))
    (pack : ∀ x y, H.Adj x y → G.Adj (π x) (π y))
    (indep : ∀ x ∈ U, ∀ y ∈ U, ¬ H.Adj x y)
    (common : ∀ L : Finset (Fin n), L.card ≤ d →
      k ≤ (U.filter (fun z => ∀ y ∈ L, G.Adj (π z) y)).card)
    (room : ∀ A ⊆ U, A.Nonempty →
      A.card + k ≤ (U.filter (fun z => ∃ x ∈ A, ∀ y, H.Adj x y → G.Adj (π z) (π y))).card ∨
      ∀ b, ∃ x ∈ A, ∀ y, H.Adj x y → G.Adj b (π y))
    (S : Finset (Fin n)) (f : ↥S ↪ Fin n)
    (small : 4 * (d+1)^2 * S.card ≤ k)
    (hom : ∀ x y, H.Adj x.val y.val → G.Adj (f x) (f y)) :
    ∃ e : Fin n ↪ Fin n, (∀ x y, H.Adj x y → G.Adj (e x) (e y)) ∧
      ∀ x : ↥S, e x.val = f x := by
  obtain ⟨g,W,hSW,hW,hgf,hg⟩ := prescribe S f π
  obtain ⟨B,hWB,hB,nb⟩ := close_under_neighbors H deg W
  obtain ⟨D,hBD,hD,nd⟩ := close_under_neighbors H deg B
  let V := U \ D
  let T := B \ S
  have bound : D.card + T.card ≤ k := by
    have ht : T.card ≤ D.card := card_le_card (sdiff_subset.trans hBD)
    calc
      _ ≤ W.card * (d+1) * (d+1) + W.card * (d+1) * (d+1) :=
        Nat.add_le_add (hD.trans (Nat.mul_le_mul_right _ hB))
          (ht.trans (hD.trans (Nat.mul_le_mul_right _ hB)))
      _ = 2 * (d+1)^2 * W.card := by ring
      _ ≤ 2 * (d+1)^2 * (2 * S.card) := Nat.mul_le_mul_left _ hW
      _ = 4 * (d+1)^2 * S.card := by ring
      _ ≤ _ := small
  have old (x : Fin n) (hx : x ∉ D) : g x = π x := hg x fun h => hx (hBD (hWB h))
  have avoid (x : Fin n) (hx : x ∈ B) : x ∉ V := fun h => (mem_sdiff.mp h).2 (hBD hx)
  have safe : ∀ x ∈ V, ∀ y, H.Adj x y → y ∉ V ∧ y ∉ T ∧ g y = π y := by
    intro x hx y hy
    obtain ⟨hxu,hxd⟩ := mem_sdiff.mp hx
    have hyb : y ∉ B := fun h => hxd (nd y h x hy.symm)
    exact ⟨fun h => indep x hxu y (mem_sdiff.mp h).1 hy,
      fun h => hyb (mem_sdiff.mp h).1, hg y (fun h => hyb (hWB h))⟩
  have good : ∀ x ∉ V, x ∉ T → ∀ y ∉ V, y ∉ T → H.Adj x y → G.Adj (g x) (g y) := by
    intro x _ hx y _ hy hxy
    have both (hxb : x ∈ B) (hyb : y ∈ B) : G.Adj (g x) (g y) := by
      have hxs : x ∈ S := Classical.byContradiction fun h => hx (mem_sdiff.mpr ⟨hxb,h⟩)
      have hys : y ∈ S := Classical.byContradiction fun h => hy (mem_sdiff.mpr ⟨hyb,h⟩)
      rw [show g x = f ⟨x,hxs⟩ from hgf ⟨x,hxs⟩, show g y = f ⟨y,hys⟩ from hgf ⟨y,hys⟩]
      exact hom _ _ hxy
    by_cases hxw : x ∈ W
    · exact both (hWB hxw) (nb x hxw y hxy)
    by_cases hyw : y ∈ W
    · exact both (nb y hyw x hxy.symm) (hWB hyw)
    rw [hg x hxw, hg y hyw]
    exact pack x y hxy
  obtain ⟨e, he, heq⟩ := repair G H deg π U V sdiff_subset common room T D g bound
    (Subset.refl _) (fun x _ => old x) (fun x hx => avoid x (mem_sdiff.mp hx).1) good safe
  refine ⟨e,he,fun x => ?_⟩
  exact (heq x.val (avoid _ (hWB (hSW x.property))) (fun h => (mem_sdiff.mp h).2 x.property)).trans (hgf x)

private lemma clear_slot {n b r d : ℕ} (G H : SimpleGraph (Fin n))
    (sparse : ∀ v, (H.neighborSet v).ncard ≤ d)
    (miss : ∀ v, n ≤ (G.neighborSet v).ncard + b)
    (X S T : Finset (Fin n))
    (small : S.card + X.card + d*b < n)
    (room : S.card + d + 2*r*b + (d-r)*X.card < n)
    (light : ∀ v ∉ X, (H.neighborSet v).ncard ≤ r)
    (π : Equiv.Perm (Fin n)) (x : Fin n) (hST : S ⊆ T)
    (order : x ∉ X ∨ T ⊆ S ∪ X) :
    ∃ y ∉ S, (∀ z, H.Adj x z → G.Adj (π y) (π z)) ∧
      (y ∈ T → ¬ H.Adj x y ∧ ∀ z, H.Adj y z → G.Adj (π x) (π z)) := by
  let F := fun z => (H.neighborSet z).toFinset
  let B := fun z => ((π ⁻¹' G.neighborSet (π z)).toFinset)ᶜ
  have fb (z : Fin n) : (F z).card = (H.neighborSet z).ncard :=
    (Set.ncard_eq_toFinset_card' _).symm
  have bb (z : Fin n) : (B z).card ≤ b := by
    unfold B
    rw [card_compl, Fintype.card_fin, ← Set.ncard_eq_toFinset_card',
      Set.ncard_preimage_of_injective_subset_range π.injective (fun v _ => π.surjective v)]
    have := miss (π z)
    omega
  let C := (F x).biUnion B
  have cs : C.card ≤ (F x).card * b := card_biUnion_le_card_mul _ _ _ fun v _ => bb v
  have escape (y : Fin n) (hy : y ∉ C) (z : Fin n) (hz : H.Adj x z) : G.Adj (π y) (π z) := by
    by_contra h
    apply hy
    refine mem_biUnion.mpr ⟨z, Set.mem_toFinset.mpr hz, mem_compl.mpr ?_⟩
    intro j
    rw [Set.mem_toFinset] at j
    exact h (SimpleGraph.Adj.symm j)
  by_cases size : T ⊆ S ∪ X
  · have h : (T ∪ C).card < (univ : Finset (Fin n)).card := by
      rw [card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add
        ((card_le_card size).trans (card_union_le S X))
        (cs.trans (Nat.mul_le_mul_right _ ((fb x).le.trans (sparse x)))))) small
    obtain ⟨y,-,hy⟩ := exists_mem_notMem_of_card_lt_card h
    rw [mem_union, not_or] at hy
    exact ⟨y,fun a => hy.1 (hST a),escape y hy.2,fun t => (hy.1 t).elim⟩
  have cx : C.card ≤ r*b := cs.trans (Nat.mul_le_mul_right _
    ((fb x).le.trans (light x (order.resolve_right size))))
  let D := (B x).biUnion F
  have db : D.card ≤ b*r + (d-r)*X.card := by
    calc
      _ ≤ ∑ z ∈ B x, (F z).card := card_biUnion_le
      _ ≤ ∑ z ∈ B x, (r + if z ∈ X then d-r else 0) := by
        apply sum_le_sum
        intro z _
        rw [fb]
        split
        · have := sparse z
          omega
        · simpa using light z (by assumption)
      _ = (B x).card * r + (d-r) * ((B x).filter (· ∈ X)).card := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul,
          smul_eq_mul, mul_comm _ (d-r)]
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ (bb x)) (Nat.mul_le_mul_left _
        (card_le_card fun _ hz => (mem_filter.mp hz).2))
  have h : (S ∪ F x ∪ C ∪ D).card < (univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin]
    have := card_union_le S (F x)
    have := card_union_le (S ∪ F x) C
    have := card_union_le (S ∪ F x ∪ C) D
    have := (fb x).le.trans (sparse x)
    rw [mul_comm b r] at db
    rw [mul_assoc 2] at room
    omega
  obtain ⟨y,-,hy⟩ := exists_mem_notMem_of_card_lt_card h
  simp only [mem_union, not_or] at hy
  refine ⟨y,hy.1.1.1,escape y hy.1.2,fun _ => ⟨fun j => hy.1.1.2 (Set.mem_toFinset.mpr j),?_⟩⟩
  intro z hz
  by_contra h
  apply hy.2
  exact mem_biUnion.mpr ⟨z, mem_compl.mpr (by rw [Set.mem_toFinset]; exact h),
    Set.mem_toFinset.mpr hz.symm⟩

private lemma sparse_extension {n b r d : ℕ} (G H : SimpleGraph (Fin n))
    (sparse : ∀ v, (H.neighborSet v).ncard ≤ d)
    (miss : ∀ v, n ≤ (G.neighborSet v).ncard + b)
    (X S : Finset (Fin n))
    (small : S.card + X.card + d*b < n)
    (room : S.card + d + 2*r*b + (d-r)*X.card < n)
    (light : ∀ v ∉ X, (H.neighborSet v).ncard ≤ r)
    (f : ↥S ↪ Fin n)
    (hom : ∀ x y, H.Adj x.val y.val → G.Adj (f x) (f y)) :
    ∃ e : Fin n ↪ Fin n, (∀ x y, H.Adj x y → G.Adj (e x) (e y)) ∧
      ∀ x : ↥S, e x.val = f x := by
  suffices key : ∀ T : Finset (Fin n), S ⊆ T →
      ∃ π : Equiv.Perm (Fin n), (∀ x ∈ T, ∀ y ∈ T, H.Adj x y → G.Adj (π x) (π y)) ∧
          ∀ x : ↥S, π x.val = f x by
    obtain ⟨π, he, hπ⟩ := key univ (subset_univ _)
    exact ⟨π.toEmbedding, fun x y => he x (mem_univ _) y (mem_univ _), hπ⟩
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro hST
    by_cases h : T ⊆ S
    · obtain ⟨π,_,_,_,hπ,_⟩ := prescribe S f (Equiv.refl _)
      refine ⟨π, ?_, hπ⟩
      intro x hx y hy hxy
      rw [show π x = f ⟨x,h hx⟩ from hπ ⟨x,h hx⟩,show π y = f ⟨y,h hy⟩ from hπ ⟨y,h hy⟩]
      exact hom _ _ hxy
    have pick : ∃ x ∈ T, x ∉ S ∧ (x ∉ X ∨ T ⊆ S ∪ X) := by
      by_cases q : T ⊆ S ∪ X
      · obtain ⟨x,hx,hy⟩ := not_subset.mp h
        exact ⟨x,hx,hy,.inr q⟩
      obtain ⟨x,hx,hy⟩ := not_subset.mp q
      rw [mem_union, not_or] at hy
      exact ⟨x,hx,hy.1,.inl hy.2⟩
    obtain ⟨x,hx,hxs,hord⟩ := pick
    have prev : S ⊆ T.erase x := fun a ha => mem_erase.mpr
      ⟨fun e => hxs (e ▸ ha),hST ha⟩
    obtain ⟨π, he, hπ⟩ := ih _ (erase_ssubset hx) prev
    obtain ⟨y,hys,new,old⟩ := clear_slot G H sparse miss X S (T.erase x)
      small room light π x prev (hord.imp_right fun ht => (erase_subset _ _).trans ht)
    let σ := (Equiv.swap x y).trans π
    have same (z : Fin n) (hz : z ≠ x) (hz' : z ≠ y) : σ z = π z :=
      congrArg π (Equiv.swap_apply_of_ne_of_ne hz hz')
    have a (z : Fin n) (hz : z ∈ T) (e : H.Adj x z) : G.Adj (σ x) (σ z) := by
      have hzy : z ≠ y := by
        rintro rfl
        exact (old (mem_erase.mpr ⟨e.ne.symm,hz⟩)).1 e
      rw [show σ x = π y from congrArg π (Equiv.swap_apply_left _ _),same z e.ne.symm hzy]
      exact new _ e
    have b (hy : y ∈ T.erase x) (z : Fin n) (hz : z ≠ x) (e : H.Adj y z) :
        G.Adj (σ y) (σ z) := by
      rw [show σ y = π x from congrArg π (Equiv.swap_apply_right _ _),same z hz e.ne.symm]
      exact (old hy).2 _ e
    refine ⟨σ, ?_, fun z => (same _ (fun e => hxs (e ▸ z.property))
      (fun e => hys (e ▸ z.property))).trans (hπ z)⟩
    intro u hu v hv e
    by_cases ux : u = x
    · subst u; exact a v hv e
    by_cases vx : v = x
    · subst v; exact (a u hu e.symm).symm
    by_cases uy : u = y
    · subst u; exact b (mem_erase.mpr ⟨ux,hu⟩) v vx e
    by_cases vy : v = y
    · subst v; exact (b (mem_erase.mpr ⟨vx,hv⟩) u ux e.symm).symm
    rw [same u ux uy, same v vx vy]
    exact he u (mem_erase.mpr ⟨ux,hu⟩) v (mem_erase.mpr ⟨vx,hv⟩) e

private lemma blocks {n d r b s v : ℕ} (hd : 2 ≤ d) (hr : 2*r ≤ d)
    (ht : (d+1)*((d-r)*v) ≤ n) (hs : (d+1)*(b+s+d) < n) :
    s + v + d*b < n ∧ s + d + 2*r*b + (d-r)*v < n := by
  have hc : v ≤ (d-r)*v := Nat.le_mul_of_pos_left v (by omega)
  have h' : s + d + d*b + (d-r)*v < n := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (d+1))
    have hh : (d+1)*(b+s+d)*d < n*d :=
      Nat.mul_lt_mul_of_pos_right hs (by omega)
    have hx : (d+1)*(s+d) ≤ (d+1)*(s+d)*d := Nat.le_mul_of_pos_right _ (by omega)
    linarith
  have := Nat.mul_le_mul_right b hr
  constructor <;> omega

private lemma dense_blocks {n d b s : ℕ}
    (hb : (2*d+1)*b ≤ n) (hs : (2*d+1)*(s+d) < n) (hd : 2 ≤ d) :
    s + 0 + d*b < n ∧ s + d + 2*d*b + (d-d)*0 < n := by
  have h : s + d + 2*d*b < n := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2*d+1))
    linarith [Nat.mul_le_mul_left (2*d) hb]
  rw [Nat.mul_zero]
  have : 0 < d := by omega
  constructor <;> nlinarith

private lemma high_sparse {n d : ℕ} {γ : ℝ} (G H : SimpleGraph (Fin n))
    (hd : 2 ≤ d) (hn : 0 < n)
    (hG : ∀ v, ((d : ℝ) / (d+1) + γ) * n ≤ ((G.neighborSet v).ncard : ℝ))
    (hH : ∀ v, (H.neighborSet v).ncard ≤ d)
    (S : Finset (Fin n)) (f : ↥S ↪ Fin n)
    (hs : (S.card : ℝ) + d < γ * n)
    (hs' : (2*d+1)*(S.card+d) < n)
    (hom : ∀ x y, H.Adj x.val y.val → G.Adj (f x) (f y))
    (hcase : (d+1)*((d-d/2)*(univ.filter
        fun v => d/2 < (H.neighborSet v).ncard).card) ≤ n ∨
      ∀ v, (2*d+1)*(n - (G.neighborSet v).ncard) ≤ n) :
    ∃ e : Fin n ↪ Fin n, (∀ x y, H.Adj x y → G.Adj (e x) (e y)) ∧
      ∀ x : ↥S, e x.val = f x := by
  obtain ⟨v,_,hv⟩ := exists_min_image (univ : Finset (Fin n))
    (fun y => (G.neighborSet y).ncard) ⟨⟨0,hn⟩,mem_univ _⟩
  let b := n - (G.neighborSet v).ncard
  have miss (z : Fin n) : n ≤ (G.neighborSet z).ncard + b := by
    have := hv z (mem_univ _)
    unfold b
    omega
  rcases hcase with h | h
  · have hb : (d+1)*(b+S.card+d) < n := by
      have ha : (G.neighborSet v).ncard ≤ n := by
        simpa using Set.ncard_le_card (G.neighborSet v)
      have hc : (b : ℝ) = (n : ℝ) - (G.neighborSet v).ncard := Nat.cast_sub ha
      have hi : (d : ℝ) / (d+1)*n < (n : ℝ) - ((b:ℝ) + S.card + d) := by
        linarith [hG v]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0:ℝ) < d+1)] at hi
      have : ((d:ℝ)+1) * ((b:ℝ) + S.card + d) < n := by linarith
      exact_mod_cast this
    obtain ⟨h₁,h₂⟩ := blocks hd (by omega : 2*(d/2) ≤ d) h hb
    refine sparse_extension G H hH miss _ S h₁ h₂ ?_ f hom
    intro x hx
    exact Nat.le_of_not_lt fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
  · obtain ⟨h₁,h₂⟩ := dense_blocks (h v) hs' hd
    exact sparse_extension (r:=d) G H hH miss ∅ S (by simpa using h₁)
      (by simpa using h₂) (fun x _ => hH x) f hom

def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ γ : ℝ, 0 < γ →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G H : SimpleGraph (Fin n),
      (∀ v, ((d : ℝ) / (d+1) + γ) * n ≤ ((G.neighborSet v).ncard : ℝ)) →
      (∀ v, (H.neighborSet v).ncard ≤ d) →
      n < (d+1)*((d-d/2)*(univ.filter fun v => d/2 < (H.neighborSet v).ncard).card) →
      (∃ v, n < (2*d+1)*(n - (G.neighborSet v).ncard)) →
      ∃ π : Equiv.Perm (Fin n), ∀ x y, H.Adj x y → G.Adj (π x) (π y)

def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ γ : ℝ, 0 < γ →
    ∃ α : ℝ, 0 < α ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G H : SimpleGraph (Fin n),
      H ≤ G →
      (∀ v, ((d : ℝ) / (d+1) + γ) * n ≤ ((G.neighborSet v).ncard : ℝ)) →
      (∀ v, (H.neighborSet v).ncard ≤ d) →
      n < (d+1)*((d-d/2)*(univ.filter fun v => d/2 < (H.neighborSet v).ncard).card) →
      (∃ v, n < (2*d+1)*(n - (G.neighborSet v).ncard)) →
      ∃ (π : Equiv.Perm (Fin n)) (U : Finset (Fin n)) (k : ℕ), α*n ≤ k ∧
        (∀ x y, H.Adj x y → G.Adj (π x) (π y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, ¬ H.Adj x y) ∧
        (∀ L : Finset (Fin n), L.card ≤ d →
          k ≤ (U.filter (fun z => ∀ y ∈ L, G.Adj (π z) y)).card) ∧
        ∀ A ⊆ U, A.Nonempty →
          A.card + k ≤ (U.filter (fun z => ∃ x ∈ A, ∀ y, H.Adj x y → G.Adj (π z) (π y))).card ∨
          ∀ b, ∃ x ∈ A, ∀ y, H.Adj x y → G.Adj b (π y)

theorem main : H1 → H2 → OMA.R_arxiv_2507_03676_R1.H2 := by
  intro pack reserve d hd
  refine ⟨?_, fun x hx => lower_bound d hd x hx⟩
  change ExtensionAt d ((d : ℝ) / (d+1))
  intro γ hγ
  obtain ⟨N, hN⟩ := pack d hd γ hγ
  obtain ⟨α, hα, M, hM⟩ := reserve d hd γ hγ
  let ε := min γ (1/(2*(d:ℝ)+1))
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨K,hK⟩ := exists_nat_gt ((d:ℝ) / (ε/2))
  refine ⟨min (α / (4*((d:ℝ)+1)^2)) (ε/2), by positivity,
    max (max N M) K, ?_⟩
  intro n hn G H hG hH S f hS hf
  obtain ⟨hn',hkn⟩ := max_le_iff.mp hn
  obtain ⟨hnN,hnM⟩ := max_le_iff.mp hn'
  have boundS : (S.card:ℝ) + d < ε*n := by
    have hs := hS.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n))
    have hh := hK.trans_le (Nat.cast_le.mpr hkn)
    rw [div_lt_iff₀ (by positivity : 0 < ε/2)] at hh
    linarith
  have npos : 0 < n := by
    by_contra! a
    have he : (n : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero a
    rw [he,mul_zero] at boundS
    exact (not_lt_of_ge (by positivity)) boundS
  have hs : (S.card : ℝ) + d < γ*n := boundS.trans_le
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n))
  have hs' : (2*d+1)*(S.card+d) < n := by
    have hh := boundS.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n))
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ (by positivity : (0:ℝ) < 2*d+1), mul_comm] at hh
    exact_mod_cast hh
  by_cases hmany : n < (d+1)*((d-d/2)*(univ.filter fun v => d/2 < (H.neighborSet v).ncard).card)
  · by_cases host : ∃ v, n < (2*d+1)*(n - (G.neighborSet v).ncard)
    · obtain ⟨τ, hτ⟩ := hN n hnN G H hG hH hmany host
      let J := G.comap τ
      have incl : H ≤ J := fun {x y} h => hτ x y h
      have deg (v : Fin n) : ((d:ℝ)/(d+1)+γ)*n ≤ ((J.neighborSet v).ncard : ℝ) := by
        have eq : (J.neighborSet v).ncard = (G.neighborSet (τ v)).ncard :=
          Set.ncard_preimage_of_injective_subset_range τ.injective (fun y _ => τ.surjective y)
        rw [eq]
        exact hG _
      have mild : ∃ v, n < (2*d+1)*(n - (J.neighborSet v).ncard) := by
        obtain ⟨v,hv⟩ := host
        refine ⟨τ.symm v, ?_⟩
        have eq : (J.neighborSet (τ.symm v)).ncard = (G.neighborSet (τ (τ.symm v))).ncard :=
          Set.ncard_preimage_of_injective_subset_range τ.injective (fun y _ => τ.surjective y)
        rwa [eq,τ.apply_symm_apply]
      have hS' := hS.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n))
      obtain ⟨π,U,k,hk,emb,indep,common,room⟩ :=
        hM n hnM J H incl deg hH hmany mild
      have bound : 4 * (d+1)^2 * S.card ≤ k := by
        have h : 4 * ((d:ℝ)+1)^2 * S.card ≤ (k:ℝ) := by
          apply le_trans _ hk
          calc
            _ ≤ 4 * ((d:ℝ)+1)^2 * (α / (4*((d:ℝ)+1)^2) * n) := by gcongr
            _ = _ := by field_simp
        exact_mod_cast h
      let f' := f.trans τ.symm.toEmbedding
      have compat (x y : ↥S) (h : H.Adj x.val y.val) : J.Adj (f' x) (f' y) := by
        change G.Adj (τ (τ.symm (f x))) (τ (τ.symm (f y)))
        simpa using hf x y h
      obtain ⟨e,he,hf'⟩ := extend_from_buffer J H hH π U emb indep common room S f' bound compat
      refine ⟨e.trans τ.toEmbedding, fun x y h => he x y h, ?_⟩
      intro x
      change τ (e x.val) = f x
      rw [hf' x]
      exact τ.apply_symm_apply _
    · push Not at host
      exact high_sparse G H hd npos hG hH S f hs hs' hf (Or.inr host)
  · exact high_sparse G H hd npos hG hH S f hs hs' hf (Or.inl (le_of_not_gt hmany))

end OMA.R_arxiv_2507_03676_R1_H2_R1
