import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1_H2_R1

-- Step opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R1.H2.R1.H1: hypothesis H1 of reduction opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R1.H2.R1
-- Credit: @qadmium
-- H1 := ∀ k : ℕ, 3 ≤ k → k = 3 → numSpanningTrees (⊤ : SimpleGraph (Fin k)) = k ^ (k - 2)

open SimpleGraph
open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

lemma OMA.delete_edge_connected (e : Sym2 (Fin 3)) :
    (fromEdgeSet ((⊤ : SimpleGraph (Fin 3)).edgeSet \ {e})).Connected := by
  have center : ∃ v : Fin 3, v ∉ e := by
    induction e using Sym2.ind with
    | _ x y =>
      have h : ∀ a b : Fin 3, ∃ v : Fin 3, v ≠ a ∧ v ≠ b := by decide
      simpa only [Sym2.mem_iff, not_or] using h x y
  obtain ⟨v, hv⟩ := center
  refine (connected_iff_exists_forall_reachable _).2 ⟨v, fun w => ?_⟩
  by_cases h : v = w
  · subst w
    exact Reachable.rfl
  apply Adj.reachable
  refine (fromEdgeSet_adj _).2 ⟨⟨(mem_edgeSet _).2 ((top_adj _ _).2 h), ?_⟩, h⟩
  exact Set.notMem_singleton_iff.mpr fun he => hv (he ▸ Sym2.mem_mk_left v w)

theorem OMA.solution : OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1_H2_R1.H1 := by
  intro k _ hk
  subst k
  let E := (⊤ : SimpleGraph (Fin 3)).edgeSet
  have size : E.ncard = 3 := by
    unfold E
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
    rfl
  have tree (T : Set (Sym2 (Fin 3))) (hT : T ⊆ E) :
      (fromEdgeSet T).IsTree ↔ (fromEdgeSet T).Connected ∧ T.ncard = 2 := by
    have edges : (fromEdgeSet T).edgeSet = T := by
      rw [edgeSet_fromEdgeSet]
      exact Set.Subset.antisymm Set.sdiff_subset fun _ he =>
        ⟨he, (⊤ : SimpleGraph (Fin 3)).not_isDiag_of_mem_edgeSet (hT he)⟩
    rw [isTree_iff_connected_and_card, edges, Nat.card_coe_set_eq, Nat.card_fin]
    exact and_congr_right fun _ => ⟨Nat.succ.inj, congrArg Nat.succ⟩
  have bij : Set.BijOn (fun e => E \ {e}) E
      {T | T ⊆ E ∧ (fromEdgeSet T).IsTree} := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      refine ⟨Set.sdiff_subset, (tree _ Set.sdiff_subset).2 ⟨OMA.delete_edge_connected e, ?_⟩⟩
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr he), size, Set.ncard_singleton]
    · intro e he f hf h
      apply Set.singleton_injective
      exact (Set.sdiff_sdiff_cancel_left (Set.singleton_subset_iff.mpr he)).symm.trans
        ((congrArg (fun T => E \ T) h).trans
          (Set.sdiff_sdiff_cancel_left (Set.singleton_subset_iff.mpr hf)))
    · rintro T ⟨hT, ht⟩
      have missing : (E \ T).ncard = 1 := by
        rw [Set.ncard_sdiff hT, size, ((tree T hT).1 ht).2]
      obtain ⟨e, he⟩ := Set.ncard_eq_one.mp missing
      refine ⟨e, ?_, ?_⟩
      · have hm : e ∈ E \ T := by rw [he]; exact Set.mem_singleton e
        exact hm.1
      · change E \ {e} = T
        rw [← he, Set.sdiff_sdiff_cancel_left hT]
  exact bij.ncard_eq.symm.trans size
