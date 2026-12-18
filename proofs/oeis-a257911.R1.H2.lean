import OMAReductions.R_oeis_a257911_R1

-- Step oeis-a257911.R1.H2: hypothesis H2 of reduction oeis-a257911.R1
-- Credit: @qadmium
-- H2 := ∀ (a1 : ℕ) (d1 : ℤ),     (a1 = 0 → Set.MapsTo (aSeq a1 d1) {n : ℕ | 1 ≤ n} Set.univ ∧               Set.SurjOn (aSeq a1 d1) {n : ℕ | 1 ≤ n} Set.univ) ∧     (0 < a1 → Set.MapsTo (aSeq a1 d1) {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧               Set.SurjOn (aSeq a1 d1) {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m})

open OMA.S_oeis_a257911
open OMA.R_oeis_a257911_R1

namespace OMA

noncomputable def term (u : ℕ) (d : ℤ) (k : ℕ) : ℕ :=
  (state u d k).1.getD 0 0

lemma indexed (u : ℕ) (d : ℤ) (k : ℕ) : aSeq u d (k + 1) = term u d k := by
  rw [aSeq_eq u d _ (by omega), Nat.add_sub_cancel]
  rfl

lemma distinct_terms (u : ℕ) (d : ℤ) : Function.Injective (term u d) := by
  intro i j e
  rw [← indexed, ← indexed] at e
  exact Nat.succ.inj (inj_a u d (show 1 ≤ i + 1 by omega) (show 1 ≤ j + 1 by omega) e)

lemma next_term (u : ℕ) (d : ℤ) (k : ℕ) :
    term u d (k + 1) =
      sInf {v : ℕ | 1 ≤ v ∧ v ∉ (state u d k).1 ∧ (v : ℤ) - term u d k ∉ (state u d k).2} :=
  rfl

lemma seen_term {u v : ℕ} {d : ℤ} {k : ℕ} (h : v ∈ (state u d k).1) :
    ∃ i, term u d i = v := by
  induction k with
  | zero =>
    have : v = u := by simpa [state] using h
    exact ⟨0, this.symm⟩
  | succ k ih =>
    change v ∈ term u d (k + 1) :: (state u d k).1 at h
    rcases List.mem_cons.mp h with e | e
    · exact ⟨k + 1, e.symm⟩
    · exact ih e

lemma seen_step {u : ℕ} {d z : ℤ} {k : ℕ} (h : z ∈ (state u d k).2) :
    z = d ∨ ∃ i < k, z = (term u d (i+1) : ℤ) - term u d i := by
  induction k with
  | zero => exact Or.inl (by simpa [state] using h)
  | succ k ih =>
    change z ∈ ((term u d (k+1) : ℤ) - term u d k) :: (state u d k).2 at h
    rcases List.mem_cons.mp h with e | e
    · exact Or.inr ⟨k, Nat.lt_succ_self k, e⟩
    rcases ih e with h0 | ⟨i, hi, h0⟩
    · exact Or.inl h0
    · exact Or.inr ⟨i, by omega, h0⟩

lemma record_term {f : ℕ → ℕ} (hf : Function.Injective f) (m b : ℕ) :
    ∃ k, b < f k ∧ (∀ i < k, f i < f k) ∧ (∀ i, f (i+1) ≤ m → f i + m < f k) := by
  have hj : Function.Injective (fun i => f (i+1)) := fun _ _ h => Nat.succ.inj (hf h)
  have hs := (Set.finite_Iic m).preimage hj.injOn
  obtain ⟨B, hb⟩ := (hs.image f).bddAbove
  have h : ∃ k, B + b + m < f k := by
    by_contra! h
    exact (Set.infinite_range_of_injective hf)
      ((Set.finite_Iic (B + b + m)).subset (by rintro _ ⟨i, rfl⟩; exact h i))
  have hk := Nat.find_spec h
  refine ⟨Nat.find h, by omega, ?_, ?_⟩
  · intro i hi
    have := Nat.find_min h hi
    omega
  · intro i hi
    have : f i ≤ B := hb ⟨i, hi, rfl⟩
    omega

lemma hits (u : ℕ) (d : ℤ) (m : ℕ) (hm : 0 < m) : ∃ i, term u d i = m := by
  obtain ⟨k, hk, record, large⟩ := record_term (distinct_terms u d) m (m + d.natAbs)
  by_contra h
  have newValue : m ∉ (state u d k).1 := fun hm => h (seen_term hm)
  have newStep : (m : ℤ) - term u d k ∉ (state u d k).2 := by
    intro hd
    rcases seen_step hd with e | ⟨i, hi, e⟩
    · omega
    have lt := record i hi
    have := large i (by omega)
    omega
  have small : term u d (k+1) ≤ m := by
    rw [next_term]
    exact Nat.sInf_le ⟨hm, newValue, newStep⟩
  have := large k small
  omega

end OMA

theorem OMA.solution : OMA.R_oeis_a257911_R1.H2 := by
  intro u d
  have hit (m : ℕ) (hm : 0 < m) : ∃ n ≥ 1, aSeq u d n = m := by
    obtain ⟨i, hi⟩ := OMA.hits u d m hm
    exact ⟨i+1, by omega, (OMA.indexed u d i).trans hi⟩
  constructor
  · intro hu
    refine ⟨fun _ _ => Set.mem_univ _, ?_⟩
    intro m _
    by_cases hm : m = 0
    · exact ⟨1, show (1 : ℕ) ≤ 1 from le_rfl, (OMA.indexed u d 0).trans (hu.trans hm.symm)⟩
    · exact hit m (by omega)
  · intro hu
    refine ⟨?_, fun m hm => hit m hm⟩
    intro n hn
    change 1 ≤ n at hn
    change 1 ≤ aSeq u d n
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [OMA.indexed]
    cases k with
    | zero => exact hu
    | succ k => exact (cand_spec (state u d k)).1
