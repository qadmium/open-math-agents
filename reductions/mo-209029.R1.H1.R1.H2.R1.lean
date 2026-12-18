import OMAReductions.R_mo_209029_R1_H1_R1

-- Reduction mo-209029.R1.H1.R1.H2.R1 of step mo-209029.R1.H1.R1.H2
-- Credit: @qadmium

namespace OMA.R_mo_209029_R1_H1_R1_H2_R1

open Finset
variable {a d : ℕ → ℤ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65244e08263e7b43e5a7f4f0ded0953e97e4a286/proofs/mo-209029.R1.H1.R1.H1.lean#L49-L54 (via LTS Wiki)
lemma step_mem (hr : (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1))) (k : ℕ) :
    -a k < d (k + 1) ∧ (∀ i ≤ k, d i ≠ d (k + 1)) ∧ ∀ i ≤ k, a i ≠ a (k + 1) := by
  obtain ⟨h1, h2, h3⟩ := (hr k).1.1
  refine ⟨h1, h2, fun i hi => ?_⟩
  rw [(hr k).2]
  exact h3 i hi

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65244e08263e7b43e5a7f4f0ded0953e97e4a286/proofs/mo-209029.R1.H1.R1.H1.lean#L56-L58 (via LTS Wiki)
lemma step_min (hr : (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1))) (k : ℕ) (h : ℤ) (h1 : -a k < h) (h2 : ∀ i ≤ k, d i ≠ h)
    (h3 : ∀ i ≤ k, a i ≠ a k + h) : d (k + 1) ≤ h :=
  (hr k).1.2 ⟨h1, h2, h3⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65244e08263e7b43e5a7f4f0ded0953e97e4a286/proofs/mo-209029.R1.H1.R1.H1.lean#L60-L63 (via LTS Wiki)
lemma pos_succ (hr : (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1))) (k : ℕ) : 0 < a (k + 1) := by
  have h := (step_mem hr k).1
  rw [(hr k).2]
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65244e08263e7b43e5a7f4f0ded0953e97e4a286/proofs/mo-209029.R1.H1.R1.H1.lean#L65-L68 (via LTS Wiki)
lemma nonneg (h0 : a 0 = 0) (hr : (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1))) (k : ℕ) : 0 ≤ a k := by
  cases k with
  | zero => rw [h0]
  | succ k => exact (pos_succ hr k).le

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65244e08263e7b43e5a7f4f0ded0953e97e4a286/proofs/mo-209029.R1.H1.R1.H1.lean#L70-L72 (via LTS Wiki)
lemma a_ne (hr : (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1))) {i j : ℕ} (hij : i < j) : a i ≠ a j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact (step_mem hr k).2.2 i (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65244e08263e7b43e5a7f4f0ded0953e97e4a286/proofs/mo-209029.R1.H1.R1.H1.lean#L74-L79 (via LTS Wiki)
lemma a_inj (hr : (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1))) : Function.Injective a := by
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (a_ne hr h)
  · exact h
  · exact absurd hij.symm (a_ne hr h)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65244e08263e7b43e5a7f4f0ded0953e97e4a286/proofs/mo-209029.R1.H1.R1.H1.lean#L81-L83 (via LTS Wiki)
lemma d_ne (hr : (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1))) {i j : ℕ} (hij : i < j) : d i ≠ d j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact (step_mem hr k).2.1 i (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65244e08263e7b43e5a7f4f0ded0953e97e4a286/proofs/mo-209029.R1.H1.R1.H1.lean#L85-L90 (via LTS Wiki)
lemma d_inj (hr : (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1))) : Function.Injective d := by
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (d_ne hr h)
  · exact h
  · exact absurd hij.symm (d_ne hr h)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65244e08263e7b43e5a7f4f0ded0953e97e4a286/proofs/mo-209029.R1.H1.R1.H1.lean#L92-L95 (via LTS Wiki)
lemma d_ne_zero (hd0 : d 0 = 0) (hr : (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1))) (k : ℕ) : d (k + 1) ≠ 0 := by
  have h := (step_mem hr k).2.1 0 (Nat.zero_le k)
  rw [hd0] at h
  exact fun e => h e.symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65244e08263e7b43e5a7f4f0ded0953e97e4a286/proofs/mo-209029.R1.H1.R1.H1.lean#L99-L133 (via LTS Wiki)
lemma succ_le (h0 : a 0 = 0) (hd0 : d 0 = 0) (hr : (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1))) (k : ℕ) :
    a (k + 1) ≤ 2 * (k : ℤ) + 1 := by
  classical
  set B : Finset ℤ := (Icc 1 k).image a ∪ (Icc 1 k).image (fun i => a k + d i) with hB
  have hBcard : B.card ≤ 2 * k := by
    calc B.card ≤ ((Icc 1 k).image a).card + ((Icc 1 k).image (fun i => a k + d i)).card :=
          card_union_le _ _
      _ ≤ (Icc 1 k).card + (Icc 1 k).card := add_le_add card_image_le card_image_le
      _ = 2 * k := by rw [Nat.card_Icc]; omega
  have hIcard : (Icc (1 : ℤ) (2 * (k : ℤ) + 1)).card = 2 * k + 1 := by
    rw [Int.card_Icc]; omega
  obtain ⟨c, hc, hcB⟩ := exists_mem_notMem_of_card_lt_card
    (s := B) (t := Icc (1 : ℤ) (2 * (k : ℤ) + 1)) (by rw [hIcard]; omega)
  rw [mem_Icc] at hc
  have h2 : ∀ i ≤ k, d i ≠ c - a k := by
    intro i hi h
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [hd0] at h
      have hck : c = a k := by linarith
      have hk : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · rw [h0] at hck; omega
        · exact hk
      exact hcB (mem_union_left _ (mem_image.2 ⟨k, mem_Icc.2 ⟨hk, le_rfl⟩, hck.symm⟩))
    · exact hcB (mem_union_right _ (mem_image.2 ⟨i, mem_Icc.2 ⟨hipos, hi⟩, by linarith⟩))
  have h3 : ∀ i ≤ k, a i ≠ a k + (c - a k) := by
    intro i hi h
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [h0] at h
      have : c = 0 := by linarith
      omega
    · exact hcB (mem_union_left _ (mem_image.2 ⟨i, mem_Icc.2 ⟨hipos, hi⟩, by linarith⟩))
  have hmin := step_min hr k (c - a k) (by linarith) h2 h3
  have := (hr k).2
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65244e08263e7b43e5a7f4f0ded0953e97e4a286/proofs/mo-209029.R1.H1.R1.H1.lean#L135-L141 (via LTS Wiki)
lemma le_twice (h0 : a 0 = 0) (hd0 : d 0 = 0) (hr : (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1))) (k : ℕ) : a k ≤ 2 * (k : ℤ) := by
  cases k with
  | zero => simp [h0]
  | succ k =>
    have := succ_le h0 hd0 hr k
    push_cast
    linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65244e08263e7b43e5a7f4f0ded0953e97e4a286/proofs/mo-209029.R1.H1.R1.H1.lean#L144-L165 (via LTS Wiki)
lemma two_sum_ge (T : Finset ℤ) (hpos : ∀ x ∈ T, 1 ≤ x) :
    (T.card : ℤ) * (T.card + 1) ≤ 2 * ∑ x ∈ T, x := by
  induction' hn : T.card with n ih generalizing T
  · simp [Finset.card_eq_zero.mp hn]
  · have hne : T.Nonempty := by
      rw [← Finset.card_pos]; omega
    have hMmem : T.max' hne ∈ T := T.max'_mem hne
    have hsub : T ⊆ Icc 1 (T.max' hne) :=
      fun x hx => mem_Icc.2 ⟨hpos x hx, T.le_max' x hx⟩
    have hcard : ((n : ℤ) + 1) ≤ T.max' hne := by
      have h1 := card_le_card hsub
      rw [Int.card_Icc, hn] at h1
      have hM1 := hpos _ hMmem
      omega
    have herase : (T.erase (T.max' hne)).card = n := by
      rw [card_erase_of_mem hMmem, hn]; rfl
    have ih' := ih (T.erase (T.max' hne)) (fun x hx => hpos x (mem_of_mem_erase hx)) herase
    have hsum : ∑ x ∈ T, x = ∑ x ∈ T.erase (T.max' hne), x + T.max' hne :=
      (sum_erase_add T (fun x => x) hMmem).symm
    rw [hsum]
    push_cast
    nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65244e08263e7b43e5a7f4f0ded0953e97e4a286/proofs/mo-209029.R1.H1.R1.H1.lean#L167-L175 (via LTS Wiki)
lemma two_sum_ge_of_injOn {ι : Type*} (S : Finset ι) (f : ι → ℤ) (hinj : Set.InjOn f S)
    (hpos : ∀ x ∈ S, 1 ≤ f x) : (S.card : ℤ) * (S.card + 1) ≤ 2 * ∑ x ∈ S, f x := by
  classical
  have h := two_sum_ge (S.image f) (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact hpos x hx)
  rw [card_image_of_injOn hinj, sum_image (fun x hx y hy hxy => hinj hx hy hxy)] at h
  exact h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65244e08263e7b43e5a7f4f0ded0953e97e4a286/proofs/mo-209029.R1.H1.R1.H1.lean#L177-L180 (via LTS Wiki)
lemma sum_d (h0 : a 0 = 0) (hr : (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1))) (n : ℕ) : ∑ k ∈ range n, d (k + 1) = a n := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [sum_range_succ, ih, (hr n).2]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65244e08263e7b43e5a7f4f0ded0953e97e4a286/proofs/mo-209029.R1.H1.R1.H1.lean#L183-L224 (via LTS Wiki)
lemma up_steps_linear (h0 : a 0 = 0) (hd0 : d 0 = 0) (hr : (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1))) (n : ℕ) :
    n ≤ 6 * ((range n).filter (fun k => 0 < d (k + 1))).card := by
  classical
  have hcard := card_filter_add_card_filter_not (s := range n) (fun k => 0 < d (k + 1))
  rw [card_range] at hcard
  have hsplit := sum_filter_add_sum_filter_not (range n) (fun k => 0 < d (k + 1))
    (fun k => d (k + 1))
  rw [sum_d h0 hr n] at hsplit
  have hup : ∑ k ∈ (range n).filter (fun k => 0 < d (k + 1)), d (k + 1) ≤
      ((range n).filter (fun k => 0 < d (k + 1))).card * (2 * (n : ℤ)) := by
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro k hk
    have hk' := mem_range.1 (mem_filter.1 hk).1
    have h1 := le_twice h0 hd0 hr (k + 1)
    have h2 := nonneg h0 hr k
    have h3 := (hr k).2
    have h4 : ((k + 1 : ℕ) : ℤ) ≤ n := by exact_mod_cast hk'
    linarith
  have hdown := two_sum_ge_of_injOn ((range n).filter (fun k => ¬ 0 < d (k + 1)))
    (fun k => -d (k + 1))
    (by
      intro i _ j _ hij
      have : d (i + 1) = d (j + 1) := by simpa using hij
      exact Nat.succ_injective (d_inj hr this))
    (by
      intro k hk
      have h1 := (mem_filter.1 hk).2
      have h2 := d_ne_zero hd0 hr k
      omega)
  rw [sum_neg_distrib] at hdown
  have hn := nonneg h0 hr n
  by_contra hcon
  rw [not_le] at hcon
  set r := ((range n).filter (fun k => 0 < d (k + 1))).card with hrdef
  set r' := ((range n).filter (fun k => ¬ 0 < d (k + 1))).card with hr'def
  have e1 : (r' : ℤ) = n - r := by
    have : (r : ℤ) + r' = n := by exact_mod_cast hcard
    linarith
  have e2 : (6 : ℤ) * r + 1 ≤ n := by exact_mod_cast hcon
  have e3 : (0 : ℤ) ≤ r := Int.natCast_nonneg r
  nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65244e08263e7b43e5a7f4f0ded0953e97e4a286/proofs/mo-209029.R1.H1.R1.H1.lean#L228-L252 (via LTS Wiki)
lemma exists_pos_after (h0 : a 0 = 0) (hd0 : d 0 = 0) (hr : (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1))) (L : ℕ) :
    ∃ i, L < i ∧ 0 < d i := by
  by_contra hcon
  have hneg : ∀ i, L < i → d i ≤ -1 := by
    intro i hi
    have h1 : ¬ 0 < d i := fun h => hcon ⟨i, hi, h⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have h2 := d_ne_zero hd0 hr j
    omega
  have hdec : ∀ j : ℕ, a (L + j) ≤ a L - j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : a (L + j + 1) = a (L + j) + d (L + j + 1) := (hr (L + j)).2
      have h2 := hneg (L + j + 1) (by omega)
      have e : L + (j + 1) = L + j + 1 := rfl
      rw [e, h1]
      push_cast
      linarith
  have h1 := hdec ((a L).toNat + 1)
  have h2 := nonneg h0 hr (L + ((a L).toNat + 1))
  have h3 : ((a L).toNat : ℤ) = a L := Int.toNat_of_nonneg (nonneg h0 hr L)
  push_cast at h1
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65244e08263e7b43e5a7f4f0ded0953e97e4a286/proofs/mo-209029.R1.H1.R1.H1.lean#L257-L385 (via LTS Wiki)
theorem values (h0 : a 0 = 0) (hd0 : d 0 = 0) (hr : (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1))) :
    ∀ n : ℕ, 0 < n → ∃ k, a k = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  by_contra hcon
  have hnot : ∀ k, a k ≠ (n : ℤ) := fun k hk => hcon ⟨k, hk⟩
  have hbound : ∀ b, b ≤ n → ∃ K, ∀ m : ℕ, m < b → 0 < m → ∃ i, i < K ∧ a i = (m : ℤ) := by
    intro b
    induction b with
    | zero => intro _; exact ⟨0, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
    | succ b ihb =>
      intro hb
      obtain ⟨K, hK⟩ := ihb (by omega)
      by_cases hb0 : 0 < b
      · obtain ⟨i, hi⟩ := ih b (by omega) hb0
        refine ⟨max K (i + 1), fun m hm hm0 => ?_⟩
        by_cases hmb : m = b
        · exact ⟨i, lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right K (i + 1)), by rw [hi, hmb]⟩
        · obtain ⟨i', hi', hai'⟩ := hK m (by omega) hm0
          exact ⟨i', lt_of_lt_of_le hi' (le_max_left K (i + 1)), hai'⟩
      · exact ⟨K, fun m hm hm0 => by omega⟩
  obtain ⟨K, hK⟩ := hbound n le_rfl
  have hlarge : ∀ k, K + 1 ≤ k → (n : ℤ) < a k := by
    intro k hk
    by_contra hle
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hpos := pos_succ hr j
    have hne := hnot (j + 1)
    have hlt : a (j + 1) < (n : ℤ) := by omega
    have hm : ((a (j + 1)).toNat : ℤ) = a (j + 1) := Int.toNat_of_nonneg hpos.le
    obtain ⟨i, hi, hai⟩ := hK (a (j + 1)).toNat (by omega) (by omega)
    rw [hm] at hai
    exact a_ne hr (show i < j + 1 by omega) hai
  have hblock : ∀ k, K + 1 ≤ k → ∃ i, i ≤ k ∧ d i = (n : ℤ) - a k := by
    intro k hk
    by_contra hno
    have hfresh : ∀ i ≤ k, d i ≠ (n : ℤ) - a k := fun i hi h => hno ⟨i, hi, h⟩
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    have hmin := step_min hr k ((n : ℤ) - a k) (by linarith) hfresh
      (fun i _ h => hnot i (by rw [h]; ring))
    have h1 : a (k + 1) = a k + d (k + 1) := (hr k).2
    have h2 := hlarge (k + 1) (by omega)
    linarith
  choose! g hg using hblock
  have hnegcard : ∀ N, K + 1 ≤ N →
      N + 1 - (K + 1) ≤ ((Finset.range (N + 1)).filter (fun i => d i < 0)).card := by
    intro N hN
    have hmaps : ∀ k ∈ Finset.Icc (K + 1) N,
        g k ∈ (Finset.range (N + 1)).filter (fun i => d i < 0) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      obtain ⟨h1, h2⟩ := hg k hk.1
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [h2]
      have := hlarge k hk.1
      linarith
    have hinj : Set.InjOn g (Finset.Icc (K + 1) N : Set ℕ) := by
      intro k hk k' hk' hgg
      rw [Finset.mem_coe, Finset.mem_Icc] at hk hk'
      have e1 := (hg k hk.1).2
      have e2 := (hg k' hk'.1).2
      rw [hgg] at e1
      have e3 : a k = a k' := by linarith
      exact a_inj hr e3
    have hcard := Finset.card_le_card_of_injOn g
      (fun k hk => hmaps k (Finset.mem_coe.1 hk)) hinj
    rw [Nat.card_Icc] at hcard
    exact hcard
  have hsum : ∀ N, ((Finset.range (N + 1)).filter (fun i => d i < 0)).card +
      ((Finset.range (N + 1)).filter (fun i => 0 < d i)).card ≤ N := by
    intro N
    have hdisj : Disjoint ((Finset.range (N + 1)).filter (fun i => d i < 0))
        ((Finset.range (N + 1)).filter (fun i => 0 < d i)) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      linarith
    rw [← Finset.card_union_of_disjoint hdisj]
    have hsub : (Finset.range (N + 1)).filter (fun i => d i < 0) ∪
        (Finset.range (N + 1)).filter (fun i => 0 < d i) ⊆ Finset.Icc 1 N := by
      intro i hi
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      have hi0 : i ≠ 0 := by
        rintro rfl
        rw [hd0] at hi
        rcases hi with ⟨_, h⟩ | ⟨_, h⟩ <;> exact lt_irrefl _ h
      rcases hi with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    omega
  have hposcard : ∀ m, ∃ N, m ≤ ((Finset.range (N + 1)).filter (fun i => 0 < d i)).card := by
    intro m
    induction m with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ m ihm =>
      obtain ⟨N, hN⟩ := ihm
      obtain ⟨i, hi, hdi⟩ := exists_pos_after h0 hd0 hr N
      refine ⟨i, ?_⟩
      have hsub : insert i ((Finset.range (N + 1)).filter (fun i => 0 < d i)) ⊆
          (Finset.range (i + 1)).filter (fun i => 0 < d i) := by
        intro j hj
        rw [Finset.mem_insert] at hj
        rw [Finset.mem_filter, Finset.mem_range]
        rcases hj with rfl | hj
        · exact ⟨by omega, hdi⟩
        · rw [Finset.mem_filter, Finset.mem_range] at hj
          exact ⟨by omega, hj.2⟩
      have hnotin : i ∉ (Finset.range (N + 1)).filter (fun i => 0 < d i) := by
        intro h
        rw [Finset.mem_filter, Finset.mem_range] at h
        omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnotin] at hcard
      omega
  obtain ⟨N₀, hN₀⟩ := hposcard (K + 1)
  have hmono : ((Finset.range (N₀ + 1)).filter (fun i => 0 < d i)).card ≤
      ((Finset.range (max N₀ (K + 1) + 1)).filter (fun i => 0 < d i)).card := by
    apply Finset.card_le_card
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj ⊢
    have := le_max_left N₀ (K + 1)
    exact ⟨by omega, hj.2⟩
  have h1 := hnegcard (max N₀ (K + 1)) (le_max_right _ _)
  have h2 := hsum (max N₀ (K + 1))
  have h3 := le_max_right N₀ (K + 1)
  omega

open Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65244e08263e7b43e5a7f4f0ded0953e97e4a286/proofs/mo-209029.R1.H1.R1.H1.lean#L419-L425 (via LTS Wiki)
lemma cnt_succ (p : ℕ → Prop) [DecidablePred p] (N : ℕ) :
    ((range ((N + 1) + 1)).filter p).card = ((range (N + 1)).filter p).card + if p (N + 1) then 1 else 0 := by
  rw [show range (N + 1 + 1) = insert (N + 1) (range (N + 1)) from Finset.range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65244e08263e7b43e5a7f4f0ded0953e97e4a286/proofs/mo-209029.R1.H1.R1.H1.lean#L427-L429 (via LTS Wiki)
lemma cnt_zero (p : ℕ → Prop) [DecidablePred p] (hp : ¬ p 0) : ((range (0 + 1)).filter p).card = 0 := by
  simp [hp]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65244e08263e7b43e5a7f4f0ded0953e97e4a286/proofs/mo-209029.R1.H1.R1.H1.lean#L438-L457 (via LTS Wiki)
lemma abel (p : ℕ → Prop) [DecidablePred p] (N : ℕ) :
    ∑ n ∈ (range (N + 1)).filter p, (n : ℤ) + ∑ X ∈ range N, (((range (X + 1)).filter p).card : ℤ) = N * ((range (N + 1)).filter p).card := by
  induction N with
  | zero =>
    have h : ∀ n ∈ (range (0 + 1)).filter p, (n : ℤ) = 0 := by
      intro n hn
      have h1 := mem_range.1 (mem_filter.1 hn).1
      have h2 : n = 0 := by omega
      simp [h2]
    rw [sum_eq_zero h]
    simp
  | succ N ih =>
    rw [sum_range_succ, cnt_succ, show range (N + 1 + 1) = insert (N + 1) (range (N + 1)) from Finset.range_add_one, filter_insert]
    split_ifs with h
    · rw [sum_insert (by simp)]
      push_cast
      linear_combination ih
    · push_cast
      linear_combination ih

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65244e08263e7b43e5a7f4f0ded0953e97e4a286/proofs/mo-209029.R1.H1.R1.H1.lean#L459-L465 (via LTS Wiki)
lemma two_sum_range (n : ℕ) : 2 * ∑ X ∈ range n, (X : ℤ) = (n : ℤ) * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    linear_combination ih

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65244e08263e7b43e5a7f4f0ded0953e97e4a286/proofs/mo-209029.R1.H1.R1.H1.lean#L473-L486 (via LTS Wiki)
lemma cnt_up_add_cnt_dn (hd0 : d 0 = 0) (hr : (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1))) (τ : ℕ → ℕ) (N : ℕ) :
    ((range (N + 1)).filter (fun n : ℕ => 0 < n ∧ 0 < d (τ n + 1))).card + ((range (N + 1)).filter (fun n : ℕ => 0 < n ∧ d (τ n + 1) < 0)).card = N := by
  induction N with
  | zero => simp [Finset.filter_singleton]
  | succ N ih =>
    rw [cnt_succ, cnt_succ]
    have h := d_ne_zero hd0 hr (τ (N + 1))
    by_cases h1 : 0 < d (τ (N + 1) + 1)
    · have hu : (0 < N+1 ∧ 0 < d (τ (N+1)+1)) := ⟨by omega, h1⟩
      have hdn : ¬ (0 < N+1 ∧ d (τ (N+1)+1) < 0) := fun h => by have := h.2; omega
      rw [if_pos hu, if_neg hdn]; omega
    · have hu : ¬ (0 < N+1 ∧ 0 < d (τ (N+1)+1)) := fun h => h1 h.2
      have hdn : (0 < N+1 ∧ d (τ (N+1)+1) < 0) := ⟨by omega, by omega⟩
      rw [if_neg hu, if_pos hdn]; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65244e08263e7b43e5a7f4f0ded0953e97e4a286/proofs/mo-209029.R1.H1.R1.H1.lean#L492-L621 (via LTS Wiki)
theorem finite_surplus (h0 : a 0 = 0) (hd0 : d 0 = 0) (hr : (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1))) (τ : ℕ → ℕ)
    (hτ : ∀ n : ℕ, 0 < n → a (τ n) = (n : ℤ)) (C : ℕ) :
    ∃ N ≤ 200 * (C + 1), N + 2 * C < 2 * ((range (N + 1)).filter (fun n : ℕ => 0 < n ∧ 0 < d (τ n + 1))).card := by
  by_contra hcon
  have hall : ∀ X ≤ 200 * (C + 1), X ≤ 2 * ((range (X + 1)).filter (fun n : ℕ => 0 < n ∧ d (τ n + 1) < 0)).card + 2 * C := by
    intro X hx
    have h1 : ¬ (X + 2 * C < 2 * ((range (X + 1)).filter (fun n : ℕ => 0 < n ∧ 0 < d (τ n + 1))).card) := fun h => hcon ⟨X, hx, h⟩
    have h2 := cnt_up_add_cnt_dn hd0 hr τ X
    omega
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 200 * (C + 1) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset ℕ, Q = (range (N + 1)).filter (fun n : ℕ => 0 < n ∧ d (τ n + 1) < 0) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ((range (N + 1)).filter (fun n : ℕ => 0 < n ∧ d (τ n + 1) < 0)).card := ⟨_, rfl⟩
  have hqQ : Q.card = q := by rw [hQ, hq]
  have hmemQ : ∀ n ∈ Q, 0 < n ∧ d (τ n + 1) < 0 := by
    intro n hn
    rw [hQ] at hn
    exact (mem_filter.1 hn).2
  have habel := abel (fun n : ℕ => 0 < n ∧ d (τ n + 1) < 0) N
  rw [← hq, ← hQ] at habel
  have hsumD : (N : ℤ) * (N - 1) ≤ 4 * ∑ X ∈ range N, (((range (X + 1)).filter (fun n : ℕ => 0 < n ∧ d (τ n + 1) < 0)).card : ℤ) + 4 * C * N := by
    have h1 : ∑ X ∈ range N, (X : ℤ) ≤ ∑ X ∈ range N, (2 * (((range (X + 1)).filter (fun n : ℕ => 0 < n ∧ d (τ n + 1) < 0)).card : ℤ) + 2 * C) := by
      apply sum_le_sum
      intro X hX
      have := hall X (by rw [← hN]; exact (mem_range.mp hX).le)
      exact_mod_cast this
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at h1
    have h2 := two_sum_range N
    linarith
  have hident : ∑ n ∈ Q, (n : ℤ) = ∑ n ∈ Q, a (τ n + 1) + ∑ n ∈ Q, (-d (τ n + 1)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro n hn
    have h1 := hτ n (hmemQ n hn).1
    have h2 := (hr (τ n)).2
    linarith
  have hτinj : ∀ n ∈ Q, ∀ n' ∈ Q, τ n = τ n' → n = n' := by
    intro n hn n' hn' h
    have h1 := hτ n (hmemQ n hn).1
    have h2 := hτ n' (hmemQ n' hn').1
    rw [h] at h1
    have : (n : ℤ) = n' := by rw [← h1, ← h2]
    exact_mod_cast this
  have hmag := two_sum_ge_of_injOn Q (fun n => -d (τ n + 1))
    (by
      intro n hn n' hn' h
      have h' : d (τ n + 1) = d (τ n' + 1) := by simpa using h
      exact hτinj n (mem_coe.1 hn) n' (mem_coe.1 hn') (Nat.succ_injective (d_inj hr h')))
    (by
      intro n hn
      have := (hmemQ n hn).2
      show 1 ≤ -d (τ n + 1)
      omega)
  rw [hqQ] at hmag
  obtain ⟨R, hR⟩ : ∃ R : Finset ℕ, R = (range (q / 4)).filter (fun k => 0 < d (k + 1)) :=
    ⟨_, rfl⟩
  have hRcard : q / 4 ≤ 6 * R.card := by
    rw [hR]
    convert up_steps_linear h0 hd0 hr (q / 4) using 3
  obtain ⟨Tg, hTg⟩ : ∃ Tg : Finset ℤ, Tg = Q.image (fun n => a (τ n + 1)) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Finset ℤ, U = R.image (fun k => a (k + 1)) := ⟨_, rfl⟩
  have hTgcard : Tg.card = q := by
    rw [hTg, card_image_of_injOn, hqQ]
    intro n hn n' hn' h
    exact hτinj n (mem_coe.1 hn) n' (mem_coe.1 hn') (Nat.succ_injective (a_inj hr h))
  have hUcard : U.card = R.card := by
    rw [hU, card_image_of_injOn]
    intro k _ k' _ h
    exact Nat.succ_injective (a_inj hr h)
  have hdisj : Disjoint Tg U := by
    rw [disjoint_left]
    intro x hx hx'
    rw [hTg] at hx
    rw [hU] at hx'
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hx
    obtain ⟨k, hk, hk'⟩ := mem_image.1 hx'
    have e : k + 1 = τ n + 1 := a_inj hr hk'
    rw [hR] at hk
    have h1 := (mem_filter.1 hk).2
    have h2 := (hmemQ n hn).2
    rw [e] at h1
    linarith
  have hpos : ∀ x ∈ Tg ∪ U, 1 ≤ x := by
    intro x hx
    rcases mem_union.1 hx with h | h
    · rw [hTg] at h
      obtain ⟨n, _, rfl⟩ := mem_image.1 h
      have := pos_succ hr (τ n)
      omega
    · rw [hU] at h
      obtain ⟨k, _, rfl⟩ := mem_image.1 h
      have := pos_succ hr k
      omega
  have hunion := two_sum_ge (Tg ∪ U) hpos
  rw [card_union_of_disjoint hdisj, sum_union hdisj, hTgcard, hUcard] at hunion
  have hUsum : 2 * ∑ x ∈ U, x ≤ R.card * (q : ℤ) := by
    rw [mul_sum, ← hUcard, ← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro x hx
    rw [hU] at hx
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
    rw [hR] at hk
    have hk' := mem_range.1 (mem_filter.1 hk).1
    have h1 := le_twice h0 hd0 hr (k + 1)
    have h2 : 4 * ((k + 1 : ℕ) : ℤ) ≤ q := by
      have : 4 * (k + 1) ≤ q := by omega
      exact_mod_cast this
    linarith
  have hTgsum : ∑ x ∈ Tg, x = ∑ n ∈ Q, a (τ n + 1) := by
    rw [hTg, sum_image]
    intro n hn n' hn' h
    exact hτinj n hn n' hn' (Nat.succ_injective (a_inj hr h))
  rw [hTgsum] at hunion
  obtain ⟨r, hr'⟩ : ∃ r : ℕ, r = R.card := ⟨_, rfl⟩
  rw [← hr'] at hunion hUsum hRcard
  have hNq := hall N hN.le
  rw [← hq] at hNq
  have hq' : (99 : ℤ) * (C + 1) ≤ q := by
    exact_mod_cast (show 99 * (C + 1) ≤ q by omega)
  have hr0 : (4 : ℤ) * (C + 1) ≤ r := by
    exact_mod_cast (show 4 * (C + 1) ≤ r by omega)
  push_cast at hunion
  have hNz : (N : ℤ) = 200 * (C + 1) := by exact_mod_cast hN
  have key : 2 * (r : ℤ) ^ 2 + 2 * q * r ≤ N + 4 * C * N := by
    nlinarith [sq_nonneg (2 * (q : ℤ) - N), Int.natCast_nonneg q, Int.natCast_nonneg r]
  have hC : (0 : ℤ) ≤ C := Int.natCast_nonneg C
  have hqr := mul_le_mul hq' hr0 (by positivity) (by positivity)
  have hrr := mul_le_mul hr0 hr0 (by positivity) (by positivity)
  nlinarith [sq_nonneg (C : ℤ)]

lemma prefix_mask {m y i : ℕ} (h : m % 2^(y+1) = 2^y - 1) (hi : i ≤ y) :
    m.testBit i = true ↔ i < y := by
  have e := congrArg (fun w : ℕ => w.testBit i) h
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,
    decide_eq_true (show i < y+1 by omega), Bool.true_and] at e
  rw [e, decide_eq_true_eq]

lemma certify_one (hr : (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1))) (k x m b y : ℕ)
    (hx : a k = x) (hxb : x ≤ 16384)
    (hm : ∀ i, m.testBit i = true ↔ ∃ j ≤ k, a j = i)
    (hb : ∀ i, b.testBit i = true ↔ ∃ j ≤ k, d j + 16384 = i)
    (hy : 0 < y)
    (hc : (m ||| (b >>> (16384-x))) % 2^(y+1) = 2^y - 1) :
    a (k + 1) = y := by
  have hh (i : ℕ) (hi : i ≤ y) :
      ((∃ j ≤ k, a j = i) ∨ ∃ j ≤ k, d j + 16384 = ↑(16384 - x + i : ℕ)) ↔ i < y := by
    have hf := prefix_mask hc hi
    rw [Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true, hm, hb] at hf
    exact hf
  have hn := mt (hh y le_rfl).mp (lt_irrefl _)
  have hu := step_min hr k ((y : ℤ) - x) (by omega)
    (by intro j hj he; exact hn (.inr ⟨j, hj, by omega⟩))
    (by intro j hj he; exact hn (.inl ⟨j, hj, by omega⟩))
  have hs := (hr k).2
  have hp := pos_succ hr k
  by_contra hne
  have lt : (a (k+1)).toNat < y := by omega
  rcases (hh _ lt.le).mpr lt with ⟨j, hj, he⟩ | ⟨j, hj, he⟩
  · exact (step_mem hr k).2.2 j hj (by omega)
  · exact (step_mem hr k).2.1 j hj (by omega)

lemma certify_prefix (h0 : a 0 = 0) (hd0 : d 0 = 0) (hr : (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1)))
    (p k : ℕ) :
    let s := (fun s : ℕ × ℕ × ℕ × ℕ =>
      let x := s.2.2.1
      let y := s.2.2.2 % 16384
      let mask := s.1 ||| (s.2.1 >>> (16384 - x))
      if x ≤ 16384 ∧ 0 < y ∧ mask % 2^(y+1) = 2^y-1 then
        (s.1 ||| 2^y, s.2.1 ||| 2^(16384-x+y), y, s.2.2.2 >>> 14)
      else (0,0,0,0))^[k] (1,2^16384,0,p)
    s = (0,0,0,0) ∨
    (a k = s.2.2.1 ∧
    (∀ i, s.1.testBit i = true ↔ ∃ j ≤ k, a j = i) ∧
    (∀ i, s.2.1.testBit i = true ↔ ∃ j ≤ k, d j + 16384 = i)) := by
  induction k with
  | zero =>
    right
    refine ⟨h0, ?_, ?_⟩
    · intro i
      change (2^0 : ℕ).testBit i = true ↔ _
      simp only [Nat.testBit_two_pow, decide_eq_true_eq]
      simp [h0, eq_comm]
    · intro i
      change (2^16384 : ℕ).testBit i = true ↔ _
      rw [Nat.testBit_two_pow, decide_eq_true_eq]
      simp [hd0]
      omega
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let s := (fun s : ℕ × ℕ × ℕ × ℕ =>
      let x := s.2.2.1
      let y := s.2.2.2 % 16384
      let mask := s.1 ||| (s.2.1 >>> (16384 - x))
      if x ≤ 16384 ∧ 0 < y ∧ mask % 2^(y+1) = 2^y-1 then
        (s.1 ||| 2^y, s.2.1 ||| 2^(16384-x+y), y, s.2.2.2 >>> 14)
      else (0,0,0,0))^[k] (1,2^16384,0,p)
    change s = (0,0,0,0) ∨ _ at ih
    change (let t := (fun s : ℕ × ℕ × ℕ × ℕ =>
      let x := s.2.2.1
      let y := s.2.2.2 % 16384
      let mask := s.1 ||| (s.2.1 >>> (16384 - x))
      if x ≤ 16384 ∧ 0 < y ∧ mask % 2^(y+1) = 2^y-1 then
        (s.1 ||| 2^y, s.2.1 ||| 2^(16384-x+y), y, s.2.2.2 >>> 14)
      else (0,0,0,0)) s; t = (0,0,0,0) ∨
      (a (k+1) = t.2.2.1 ∧
       (∀ i, t.1.testBit i = true ↔ ∃ j ≤ k+1, a j = i) ∧
       (∀ i, t.2.1.testBit i = true ↔ ∃ j ≤ k+1, d j + 16384 = i)))
    rcases ih with bad | ⟨hx,hm,hb⟩
    · left; rw [bad]; rfl
    dsimp only
    split_ifs with good
    · right
      let y := s.2.2.2 % 16384
      have hy : a (k+1) = y :=
        certify_one hr k s.2.2.1 s.1 s.2.1 y hx good.1 hm hb good.2.1 good.2.2
      refine ⟨hy, ?_, ?_⟩
      · intro i
        change (s.1 ||| 2^y).testBit i = true ↔ _
        rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, hm]
        constructor
        · rintro (⟨j,hj,he⟩ | he)
          · exact ⟨j, by omega, he⟩
          · exact ⟨k+1, le_rfl, by omega⟩
        · rintro ⟨j,hj,he⟩
          rcases Nat.eq_or_lt_of_le hj with rfl | hj'
          · right; omega
          · exact .inl ⟨j, by omega, he⟩
      · intro i
        change (s.2.1 ||| 2^(16384-s.2.2.1+y)).testBit i = true ↔ _
        rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, hb]
        have heq := (hr k).2
        have hxb : s.2.2.1 ≤ 16384 := good.1
        change a k = s.2.2.1 at hx
        rw [hx, hy] at heq
        have hindex : (↑(16384-s.2.2.1+y : ℕ) : ℤ) = d (k+1) + 16384 := by
          rw [Nat.cast_add, Nat.cast_sub hxb]
          omega
        constructor
        · rintro (⟨j,hj,he⟩ | he)
          · exact ⟨j, by omega, he⟩
          · exact ⟨k+1, le_rfl, by rw [← he]; exact hindex.symm⟩
        · rintro ⟨j,hj,he⟩
          rcases Nat.eq_or_lt_of_le hj with rfl | hj'
          · exact .inr (by exact_mod_cast hindex.trans he)
          · exact .inl ⟨j, by omega, he⟩
    · left; rfl

set_option maxRecDepth 72000 in
set_option maxHeartbeats 6000000 in
lemma first_steps (h0 : a 0 = 0) (hd0 : d 0 = 0) (hr : (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1)))
    (z : ℕ) (hz : 0 < z) (hsmall : z ≤ 4096) : ∃ j, d j = z := by
  let go := fun s : ℕ × ℕ × ℕ × ℕ =>
    let x := s.2.2.1
    let y := s.2.2.2 % 16384
    let mask := s.1 ||| (s.2.1 >>> (16384 - x))
    if x ≤ 16384 ∧ 0 < y ∧ mask % 2^(y+1) = 2^y-1 then
      (s.1 ||| 2^y, s.2.1 ||| 2^(16384-x+y), y, s.2.2.2 >>> 14)
    else (0,0,0,0)
  have hex : ∃ k p : ℕ, ((go^[k] (1,2^16384,0,p)).2.1 >>> 16385) % 2^4096 = 2^4096-1 := by
    refine ⟨8192, 0xa76d9d9a7759dda7559d4a7519d5a7419d2a7399d1a78d9e9a72d9cfa7259cea7159cca7099caa7499dba6fd9c9a6ed9c6a6e59c5a6e99c7a6d59c3a6cd9c2a6c59c1a6b99bfa6ad9bda6a19bba6959b9a6899b7a67d9b5a7d9a0da6719b4a6699b3a6599b0a6859bca6399aba6499aea6219a6a61d9a7a6119a3a60d9a4a5fd9a1a5f59a0a5e599da6459b6a5d199aa5c5999a5bd996a5b9997a5d599fa591990a58d98ea58998fa57998ca5ad99ba569989a56598ba54d984a555988a545985a549987a52197ea529981a51597da50d97ca4fd979a4e5974a4f997aa4d9973a50597fa4b996ea4d5976a4ad96aa53d991a491968a4a996da48d969a481965a47d966a45995ea4a5972a44995ca44195ba43995aa42d958a44595fa411953a415955a401952a3f994fa3f5950a3e194ca3d594aa3c5947a3fd956a3b5946a3c1948a3a9944a39d942a3bd94ba38193da37993ca389941a36993aa359938a355936a345934a339932a41d96ca329930a35193ba31992ea31192da32d935a2f992aa2ed926a38594ea2e9928a2e1927a2cd923a2c1921a2e592ba2ad91ea2a191ca2a991fa285917a27d916a275915a26d914a261912a24590ca27991ba23d90ba23990da219904a215905a209903a1f9901a1f58ffa1e58fea1f1900a1d98fca1d18fba269922a1b98f7a1b18f6a1ed906a1a58f5a19d8f4a1ad8f9a1918f3a1758eda1818f1a1558e8a15d8e9a1598eaa1418e5a1358e3a14d8eba1298e1a1198dfa1058dba1258e4a0f18d8a721a65a0e18d6a0fd8dea0c98d3a0d18d4a0c18d2a0b18d1a0a98cda0a18cca0cd8d9a08d8caa09d8cfa0758c6a06d8c5a0718c7a0598c2a0518c1a0458bfa0318bca03d8bea01d8b8a0398c0a00d8b6a0058b5a2b99639fe98b0a0418c99fd58ac9fcd8ab9fb58a89fb18a69fad8a79f9d8a49f8d8a19fc98b19f7d89f9f818a29f7189d9f6d8a09f598999f518989f458979f3d8969f4d89b9f2d8949f218929f0d88f9f0988da0858ee9ef188a9f058909ed58859edd8889eb98809ebd8829eb58819ea587e9e9d87d9ec988b9e7d8769e758759e8987c9e5d8749e618739e598729e4d8719e4186f9e3586d9e2986b9e558779e118679e058659e1d86c9df98649df18639de98629ddd8609e718869dcd85e9dc585da0699079db185b9dad8599d9d8589d918549da985c9d8d8579d7d8529d858569d5584b9d718539d5184d9d418489d318469d3d84a9d218449d118419d2d8499cf983d9cfd83f9ce583a9cdd8399cd58389cc58369cb98329cb58339ca58309c9d82f9ce98439c8982c9c8182b9c758299cbd83c9c698289c5d8279c558249c518259c3581f9c418239c2981e9c2181da475a339bfd8169c058199be98139bd98129bdd8119bd58109bb580a9c3d82d9ba98099bbd80f9b958069b818029b798019bd18189b657fe9b5d7fd9b9980e9b497f99b457fa9b397f89b698059b017ec9afd7ed9af97eb9b197f59ae17e89af57ee9add7e99ad17e79ad97ea9abd7e49aad7e19aa57e09aa97e29a817d99b157ff9a617d39a8d7df9a557d29a7d7dd9a497d19a417d09a717de9a297cb9a1d7ca9a0d7c79a257ce99f97c499f17c399f57c699dd7bf99d97c099cd7be99b57b999ad7b899b17ba998d7b299c97c2997d7b199797af99757b099697ae9a157da99517aa99557ac99457a999357a699257a399297a5992d7a799157a2990d7a198f579c99b97cf98dd79798e579b98d979998c579598bd79498d179a98a178f98b9796989578e988d78d988578c987d78b98717899865787984d7829851784983d780983577f9855788982577d981977c9811779980d77a97f977797f577597f177697e177397d977297dd77497c176e97b976d98cd7b397997679791766977976197817659771760976d762975975c975575d974975b9765763973175797357599725756971d755970d752971175496f975096ed74c96e174b96e974e96bd74496c574799817f796ad74396d974f969d741969173f968573d968d740966d7399665738965973698597b7964973496397319641735962972e961d72d9625732961172b960972a964573b95e572695e972595e1724960572f95c972195dd72795b171d95b972095a171b95897179595719959171a9565710955970e9569713954170a9539709954d70f952970795217069519705955571594f96ff950570394ed6fe953571294d56f994c96f894d16fb94bd6f794b56f694a16f294a56f4948d6f094856ed94756eb94816ef94656e994516e594b970094456e4942d6df94316e1941d6dd94156dc94596ee94056da94216e393f16d693ed6d793e16d593d16d293c96d193bd6cf93a96cb93b56d093956c793916c8937d6c493716c293996cd93596be93696c393496bc93a16d393396ba93416bd93296b893216b793156b593016b1930d6b692ed6af92e56ab92dd6ac92c96a892c16a793056b992ad6a492e16b292a16a392996a292a56a692816a0927d69d926d69a925d698926969c923d69492516979231690922568f922d693921d68e924969b91ed685921969191f568991d968391d168291c968191c168091e168a91ad67c91a967d919967b9195679919167a91856789179676916d6749d79978914966d914166c91516719119669913566b9121667910d6659111664910966390f566190e565f910566690cd65c90c965990c165890b165690bd65a90a16549091651908965092756cc907164c907964f906d64d905d64a90556499101675903d645902d6429029643901d63f9019640900963d8ff963a8ffd63c8fe56378fe96398fd56358fcd6348fd16368fb96318fad62f8fa162d8f9162a8fa56308f756258f6d6248f656238f796298f556218f4561f8f4161d8f3d61e8f196168f116158f016138f096148ef56118eed6108f0d6198ed560c8ecd60b8eb96088eb56068eb16078ea16048e996038e9d6058e8d6028e856018e795ff8e695fc8f2d62e8e515f88f056268e355f68e3d5f58e2d5f28e255f18e195f08e215f38e015ec8e315f98ded5e98de15e78de95ea8dc55e28dd15e68dc95e58dc15e48da95df8da55e08d915da8d8d5db8d6d5d48d715d68d5d5d28d555d18d595d38d395cc8d695d98d2d5cb8d255ca8d1d5c98d095c58d115c88cf15c18cf55c38ced5c28cdd5c08cc55b98cc15ba8ca55b48ca95b68c915b191656e88c795ae8c855af8c6d5ac8c655ab8c595a98c4d5a78c415a58c7d5b58c295a28c1d59e8c395a88c1959f8c0959d8c155a38bf959a8bf15998be15978bed59b8bcd5948bd15968bc15938ba558d8ba958f8b9958c8c815c78b815888b6d5858b655828b8d58e8b515808c455be8b4557f8b615878b3157c8b3557e8b2557b8b2957d8b155798b2d5818af55728af95758af15748acd56c8ad556f8ac156b8b1d5838aa55668aa95688aa15678a815608ab556e8a7555f8a895658a6955e8a6155d8a6d5618a455598a415578a3d5588a2d5558a255548a195528a0d55089f954c8a0955189e15488a4956389d554789c954689b954389b554089b1542899553c89a55418981539897953889715378955531894d5328949530894552e89ad54b892152a891d52889115278909526893d53488f952488f152388f552588e5522899154e88cd51e88bd51b88c951f88ad51988a551888b551d88855138881511887d512885d50b891953b885150a88415098845508883d507884950c8829505881d503881150288094ff883950d87f94fe87e94fb87d94f8880550487c54f587bd4f487cd4fa87a94f087a54f187954ee87854eb87894ed875d4e387654e6876d4e987554e487494e287514e5872d4dd87314df87214dc87114d987714f287014d786f94d687054da86e54d386dd4d286d54d186c54cf86c14cd86bd4ce86a54c9869d4c886894c586854c386814c4866d4c087594fc86614bf86554bd86454ba86494bc862d4b886294b586214b486154b3860d4b2861d4b785f54ae85ed4ad85e14ab85d14a88c3164185c14a685b94a585bd4a785a54a285994a0857d49c858d49e858549d857549b858149f854d493855149585394908535494852948d851548b851948a8511489850148884f5487850d48c84e5484850948e84cd48084c547f84c948284a947b84a547884a147a848d4768485475849d47c84714728465470847d477845146e844546a844146b843146884294678415463843546c8409462843946f83f145e83e545c840146483d545b83d145983cd45a83b945783b145483ad455839d452839545183c145d838144e837144b836d44c83554458351446834544484f14b083314418335443831d43e835944f830143a82fd43782f543882e543582dd43482f943c82cd43282c143182b943082ad42b82c943682a942d829542a82a542f82754248269422825d4208265423824941d823d41b826d428821d415822141782454218209413820141281ed40f81e940d81d140981d540b81cd40a81bd40781dd410819d40181913ff81853fd81e541681753fb819540581653f881613f981553f7813d3f281593fa811d3ed812d3f081293f1810d3eb81113ef80f93e780e93e680dd3e180f13e980c53df80d53e480b53dd80ad3dc80b13de80a13db80993da81013f580813d680cd3ea80593ce80693d3804d3cd80453cc803d3cb80353ca802d3c980213c8800d3c280013c17ff93c07fe93bd80093c67fd53bc7fd13b97fc93b87fb53b57fc53ba7fb13b67f993b17f893ae80d94037f6d3a97f813af7f5d3a77f553a67f693ac7f413a37f593aa7f313a27f2d3a07f293a17f1939e7f1139d7f0139a7f0539c7eed3977ed53927ecd3917ec53907f953c57ead38c7f493b47e993897e913887e893877e7d3867e753837e713847e613817e5d3827e5137e7e4d37f7e3d37c7e3537b7e2937a7e1d3767e8d3947e053737e193797df13707df93757de93727dd13697dc93687db13667dc536a7dc136b7d993627d8935f7d8135e7d953647d7135c7d6935b7d6135a7d593597d413547d393537d313527d1934d7d653617d0d34c7d0534b7d293577cf13477ce13447ce93487cdd3467cc93427cc13417cad33e7cb93407ca533d7c9533a7cb53437c853387c7d3377c6d334894166a7c5d3327c553317ced3587c453307c4132e7c3d32f7c2532a7c153277c493357c013247c053267bf53237c093297be53217bd131d7bd93207bc531c7ba93167bb13197b953137ba13177b813107b913157b893147b6130b7b9d31b7b5530a7b6530f7b2d3027b5130c7b313057b1d3017b253047afd2fb7b012ff7af12fc7ae92f77ae12f682194c77ab12ef7ad92f87ab92f27ad52fa7a9d2ed7add2fe7a852ea7a7d2e77a792e87a692e67a652e47a512e17a552e37a492e27a312db7a252da7a2d2dd7a192d97a612ec7a052d679ed2d179e12cf79e92d279cd2cc79c12ca79c92cd79a12c479992c3798d2c1799d2c679812c079792bf79712be79552ba79592b979952c979492b879412b779352b579512bd79252b379152b179112af790d2b078f92ac79912d378dd2a878e52a978e12ab78c12a578bd2a178b92a278a529f789529d78b52a47881299789129e78712977869298785d293785529478512917849292782928b784d2957819289781128878852a777f9283780128777f128477f528677d928077e928577c927e77a927877bd27c77b927d77992767791275778127377a527b7775271775d26c775126a77452687771274773526678b12c777252637721265770d261770525d770125f76f925e76e925b771526776cd25676dd25c76b925276bd25576b5254769d24f769524e768d24d768524c76fd26b767524a766d2497665248765d2477655246764d2457681253762523d761523a760d239761123b75f123575e923275e523375d923175ed23775c522e75c923075b522d75b122b75ad22c759d229759522875852258cad7f0756521f7575224755d220755121c754d21d753521875692267525216751d21575292197509214750121074f920f74e520c74dd20b74e120d74cd20974c520874b520574f521774a5202749920174a120474891ff747d1fd74711fb74611f974691fa74551f774651fc743d1f374351f2742d1f174251f074011e874111ef73f91e773ed1e573e91e673f11e973c91e077a12d873b11db73a51da739d1d973911d773a11dc73851d673791d473ad1e273691d273611d173511ce73491cd735d1d373351ca73191c6731d1c573151c473091c373011c272f51c072d91ba73051c772cd1b873111cb72b51b572b91b772a91b472ad1b672911b072891af72811ae728d1b372611a972591a572551a772391a172411a472311a2722d1a072511ab7201198720919b71f119671e919571e119471fd19c71d119271c919171b918e71b118d71a518b72291ad7191188719d18c7179184717d1867175185715517e715d181714917d714117c718918f7121176713117b712917a7111175710917470fd17270ed16f710d17970dd16c70c516870d916e70d116d70b116670a516470ad16770a1165708115e70a9169706915a707115d705d159705515872c91f67035152703d1557029151700d14b700514a704915c6ff91496ff1148700114e6fd91436fcd1426fc51416fd51476fb913f6fad13e6fa113c6f9513a6f791346fe114f6f7d1376f691336f8113b6f5112e6f711386f4d1306f3d12d6fb514c6f091226f1d1286f2112c6efd1216ef51206ef91236edd11e6ed511b6ef11246eb11156ec911d6e991106ea11146e951136e7510a6e7d10e6e7110c6e5d1086ecd1266e3d1016e6d10f6e391036e411066e190fd6e251026e0d0fb6e090fc6dfd0fa6df10f86e291076dd50f36ddd0f66dc10f16dbd0ef6da90ed6da50eb6da10ec6d910e96db90f46d810e76d790e66d690e36d610e26d550e06d650e56d350da6d2d0d96d190d76d1d0d66d150d56d010d26de110b6cf10d06d090d86cdd0cc6cd90cd6ccd0cb6cb10c76cad0c46ca50c36c950c16ca10c56c850bf6c7d0be6d110e46c610bb6c650ba6c5d0b96c4d0b76c390b36c590bc6c250b06c2d0b46c150af6c090aa6bf10a86c050ac6c010ae6be10a76bdd0a46bcd0a36bc50a26bb90a06bd90a96ba509d6bd50ab6b9909b6b8d09a6b9509e6b710966b6d0936b5d0926b650956b510916b690996b2d0896b190876b210886b2908c6afd0836af50806af10816ae507f6ad907d6acd07b6c290d36aad0756aed0866aa90766a950726b1d0976a890706a7906d6a990776a7506f6a6106b6a810746a390636a4d0696a410676a3d0686a210606a1505f6a0905d6a2506569f905c69f505a69e105769e505969d105569c905469c105369ad04f69f10616985047699904d69750456ed119d6959041695103e694d03f694103d69a1056692d03a693103c692103969190386939043690903568f9032690103668e903168e103068d902f68c902c68ed03768a10236895022689d025688101f68a5029687101d686d01e685d019685901c684d01768450166839015682d01368f5046681500f684101b680d011680500d67fd00c67ed00a67f900e67dd00867d100667c5004683102067a8fff67b50036794ffc678cffb6778ff76790ffe675cff26770ff86760ff56758ff46740fef674cff36734fee672cfed6720feb68b90526700fe56710fea66e8fe166e0fe066f8fe766c8fdc66bcfdb66c4fdf66b4fd866a4fd666a8fd96694fd56688fd366a0fda6670fcf6678fd26660fcd6654fcc664cfc96648fca6634fc666b0fe66628fc56618fc26650fd16608fc06600fbf660cfc365ecfbc65dcfb965d4fb865c4fb665c0fb4692909065acfb2659cfb165bcfba6590fac6588fab6574fa96580fad6564fa7655cfa66550fa46534f9e6544fa36524f9c6584fb5650cf986514f9b6500f9764f8f9664dcf9064fcf9964ccf8e64c4f8d64bcf8c64b0f8a64a4f886494f8564e4f9a6480f826474f816464f7c6490f896460f7e6468f83644cf7a6444f7b6440f786438f796428f766420f756424f776408f71643cf7f63e8f6b63e0f6a63f4f7063c8f6663c0f6563b0f62639cf5e6388f5a6398f5f6374f576380f5b6368f5663bcf6c635cf556354f546370f5c6338f4f6340f52632cf4e6320f4c630cf486310f4a62f4f4562ecf4262e8f4362dcf416a1d11262c8f3e62ccf4062bcf3d62b4f3c62a4f3962a8f3b6294f37628cf3662e4f4d6278f336270f326268f3162b8f466254f2e624cf2d6244f2c6230f286238f2b6224f27620cf226210f2461fcf20621cf2a61e8f1c61ecf1f61e4f1e61c0f1661b8f1561e0f2161a4f1161a8f1461a0f136198f12617cf0c6184f0f6168f0962d0f646154f066140f026138f01613cf03611cefc6114efb6144f086108efa6100ef960f8ef860ecef660dcef360d4ef260c4eef6130f0b60a8eea6098ee760b8ef06088ee66084ee46070ee16068ee06080ee9605cede6054edd60d0efe6034ed96030ed7602ced86020ed66050ee3600ced36010ed56000ed2601cedb5ff0ecf5feced15fd8ecd5fd0ec95fccecb5fbcec85fc4ecc5f98ec05f8cebf5f94ec35f70eb95f6ceba5f58eb65f50eb55fc8ed45f30eb05f60ebb5f34eb25f20eae5f14eac5f24eb15f04eaa5ef4ea75eecea65f54ec15ed0ea15ed8ea45ef0eab5eb4e9d5eace9c5ea0e9a5ed4ea85e90e995e7ce935e80e975e78e945e74e955e60e915e48e8d5e44e8b5e4ce8f5e28e885e18e835e0ce825e04e815df8e7f5e40e925de0e7b5e14e895dc4e775dc0e755dbce765da8e745dace735da4e725d90e6f5d78e6a5d7ce6c5d68e685d60e675db0e7c5d4ce645d44e635d34e615d28e5d5da0e7d5d20e5e5d24e605d08e5a5d18e5f5cf8e585cf0e575ce8e565cdce545cc0e4e5ccce525cb0e4c5ca4e4a5ca0e4b5c8ce455dece9f5c78e435c70e425c88e495c60e405c58e3f5c50e3e5c44e3c5c34e3a5c30e385c7ce4d5c20e375c2ce3b5c10e365c08e335c04e355bf4e305be8e2f5bf0e325bd4e2c5bcce2b5bc4e2a5bb0e265ba8e255b98e225b9ce245b88e205b80e1f5b78e1e5b6ce1c5b60e1a5f5cf1a5b50e185d14e8a5b38e145b28e115b24e125b18e0e5b14e0f5b04e0c5afce0b5b00e0d5aece095b64e295ad0e035acce055ab8dff5ac0e045aa8dfd5aa4dfe5a94dfb5a7cdf65a84df95a78df75a64df35ab4e085a58df25a48def5a34deb5a54df45a30dec5a20dea5a1cde85a2cdee59fcde35a10de959f8de459dcdde5a18df059c0dd859ccddc59b8dd959bcddb59c8ddf59a0dd65980dcf5978dce5988dd3596cdcd5974dd1594cdc65948dc7592cdc15938dc55920dc05918dbf5910dbe595cdd258ecdb758f8dbb58e0db65954dd458c8db258ccdb558b0dad591cdca58acdaf589cdac58a0dae5880da85888dab5870da3585cda2586cda55860da45848d9f5868da9583cd9d5834d9e5828d9a5824d9b57f8d9357f4d9057ecd8f57dcd8d57d0d8b5800d9857bcd8857b4d8757acd8657a0d8457e8d97578cd8157b8d8e5784d825778d7d5774d7f5770d805760d7b5754d7c5740d755738d74573cd775718d6f5710d6e5734d7856fcd6b56f4d6a56ecd6956dcd6656f0d6d56ccd6356c0d6256c8d6556b4d6156a8d5f5838dc45690d5b5698d5e5680d59575cd915670d575684d5d5660d555654d545644d4f5648d525640d515624d4c562cd4d5618d4a5610d495628d5055e8d4155e0d4055d8d3f55ccd3e55c4d3b55dcd4355c0d3d55b4d3c55a8d3855a4d395590d355570d2e5568d2d5588d365558d2b554cd29556cd32553cd275534d265524d235514d205510d2154fcd1b5528d2854e8d1954f8d1e54ccd1454f4d1f54d4d1854bcd1354b4d1254acd1154a4d1054b0d155484d095470d065468d055480d0c5458d035450d025440d00543ccfe5438cff5418cf8545cd0b5404cf45454d0a53f4cf35400cf753e4cf154d8d3053dccf053cccee53d8cf253bccec53a8ce953a0ce6539cce753b0ced5378ce15384ce3536ccdf5360cdd5350cda5354cdc5380ce85330cd6532ccd45340cdb5318cd25304cce5308cd052f8ccd52e4cc952ecccc52d8cc852c4cc45328cde52a8cbf52bccc552b0cc35290cbc52a4cc25284cbb528ccbe5264cb65260cb4525ccb55268cb95248cb2523ccb05258cb85218ca95214cab520cca751f8ca35204ca851f4ca551e4ca251d0c9e51c4c9c51b4c9951ccca051a4c97606d04b5198c955194c965180c925184c94517cc935158c8b5160c8e514cc8a5140c885244cca5128c855134c895124c83511cc845108c815100c7e50fcc7f50ecc7c50e4c7b50f4c8050ccc7750b8c7350b0c725120c8f509cc705098c6e50a4c74507cc695078c6a5064c665068c685060c675050c645070c6d5038c605030c5f5044c655020c5d5018c5c5010c5b5008c5a5000c594ff8c584ff0c5756e0e164fd8c524fd0c514fb8c4d4fb0c4c4fa0c494fccc554f8cc464f80c444f88c474f60c3e4f5cc424f64c404f50c3c4f48c3b4f40c3a4f54c414f1cc344f94c534f0cc324f10c354efcc2f4ef8c304eecc2e4edcc2b5094c9a4eccc294ec0c274eacc234f44c4a4ea0c224ec8c2d4e90c204eb4c2a4e7cc1d4e94c244e58c164e6cc1c4e64c1e4e60c1a4e54c184e38c124e2cc114e34c144e4cc1b4e14c0e4e3cc194df4c084e00c0c4e28c174ddcc054de0c074dd0c044dbcc004dc4c034db0bff4d94bf94db4c024d9cbfd4d80bf74d8cbfc4d58bee4d54bef4d74bf84d40bed4d3cbeb4db8c0d4d28be84d24be94d14be64d38bf04cfcbe24d44bf54cecbe04ce4bdf4cf0be34cd8bde4cccbdd4cb4bd64cb0bd74ca0bd44cacbd84c88bd04c78bcd4c7cbcf4c68bcb4c60bca4c94bd94c48bc54c34bc24c38bc44c24bc04c1cbbf4c20bc14c0cbbd4c44bcc4c00bbc4bf4bba4be4bb94bd4bb34bc4bb04bc0bb14bd0bb64bacbae4ba4bad4b94baa4bb8bb44b80ba74b78ba64b70ba54b7cba94b5cba34b54ba04b40b9d4b38b9c4b2cb9a4b14b954b20b994b08b944bccbc64aecb8f4af0b914ad8b8c4ad0b8b4ac8b8a4ab4b864aa8b844ab8b894a98b824a8cb804a80b7e4a70b7c4a6cb7a4c18be74a58b784a68b7d4a3cb754a40b744a38b734a28b714a34b764a08b6a49fcb694a04b6c49e8b664a30b7949e4b6849dcb6749c0b5e49bcb6149b8b5f49c8b6549a4b5d49b4b624990b5a4988b594980b584964b544968b534960b524b50bd14944b4d495cb554940b4f492cb4c4910b484904b44490cb434900b4248f0b4148e0b3e48d0b3c48fcb4648bcb3848d8b4048a8b35489cb3348f8b4b488cb324888b304884b314878b2f4868b2c486cb2e4908b564844b264848b284838b25484cb2b4828b234818b20481cb224800b1c47f8b1b480cb2147d4b1447e0b1847d0b1547b8b1147acb1047b4b0f4790b08478cb09477cb074778b0547a8b134760b024754b004784b0d4740afd4774b0b473cafe4730afc4720af94724afb4704af446f4af346f8af246f0af146e4af046fcaf846c8aea46ecaf546c4aec46a8ae646a0ae54698ae4468cae2467cadf46b0aed465cada4668adc464cad74678ae34640ad647b0b344628ad1461cad04624ad3460cace4608acf4600acc45fcacd45e0ac74664aeb45ccac345c4ac245dcacb45acabe45c0ac545a8ac14588aba4584ab7458cabd4580ab9456cab6457cabb4550ab1455cab54540aaf454cab34534aae4518aa94514aa74510aa844f4aa24500aa644e4aa044d8a9e4558ac044c8a9b44bca9a44c4a9d44aca9844a4a97449ca964494a954470a8d447ca914468a8f4464a8c445ca8b4460a8e4444a884434a854424a8244a8aa44410a7f4414a814400a7e43fca7c43f8a7d43e4a7943dca7843d4a774458a9943c8a7643c0a7543b8a7443a8a7143a0a704384a6a4374a694378a684370a67437ca6c4350a624344a60436ca6b4338a5f433ca614328a5d4320a5c4318a5b4300a5642f4a544308a5a42e0a5142d4a4f42c4a4c42c8a4e42b4a4a42d8a554298a444294a454284a42427ca4144d4ad84270a404260a3d4324a6f4250a3b423ca38422ca334234a374238a3a4214a304208a2f4210a3241f8a2d41e8a2a41e0a2941e4a2b41c4a2441cca2741b8a2341b0a2241a8a2141f0a344198a1f4190a1e4188a1d4228a464178a1b416ca194160a174140a104138a0f4144a154130a0e4124a0c4120a0d4108a084100a074128a1240eca0540d09fd40cc9fe40b89fa4110a1140ac9f940b49fc40989f740a09f840909f640849f4409c9fb40609ed40689f040509eb40489ea40409e940a8a04402c9e640249e7401c9e340149e440089df40009e13fe89da3fe49db3fd89d940049e53fc09d53fc49d73fb09d34f3cdb83fa49d13fa09d23f8c9ce3f909d03f889cf3f749cb3f789cd3f5c9c73f509c53f389c03f409c33ff49f23f209bc3f2c9c13f109bb3f049ba3ef89b63eec9b53ef49b83edc9b33f1c9c43ecc9b23ec09ae3ebc9b13ea89aa3e949a83ea09ac3e889a33e749a23eb89b43e7c9a63e5099e3e5499d3e4899b3e3c99a3e2c9973e4c9a13e1c9943e109933e189963e009913df498f3e449a43dc89873dd09883dbc9863db89843db49853da49823d9c9813dcc98e3d8c97f3d8497e3d7497c3d649773d609783d4c9753d449723d409733d2c96f3d2496e3d1c96d3d1096b3da09903cfc9683d8098c3ce89643e849cc3ce09663cd49623cd09633cbc95f3cc09613ca495c3c989583c8c9573c749523c9495b3c649503c5c94f3c609513c4094b3c389483c349493c289473c6c9593c109453c1c9463c009403bf493f3bfc9423bdc93c3bd49393bd093a3bc49383c1494d3bb09353bb49373bac9363ba09343b949323b889303b689293b7c92f3b7092d3b409223b389213b2891e3bb89433b1891c3b1091b3b0891a3af89183af49163af09173ae09143b1c9253ad09113acc9123abc90f3ab490e3aa490d3a949073a8c9063a809053a789043a6c9023a8890a3a609013a589003a408fb3adc9243a308fa3a388fd3a1c8f33a148f53a188f73a008f239f88f13a108f939e48ed39e88f039e08ef39c48e939c08ea39b88e739b48e839948e139988e339888e039ac8eb39708db39648da396c8dd39548d839448d639408d4393c8d539208cf39188ce39108cd39048cb391c8d238f48c938e48c638d08c238c48c038b48bd394c8e4389c8b938b88c1388c8b738848b638a08be38748b4386c8b338648b2385c8b138548b0384c8af38408ad3e80a3e38288aa381c8a638188a738088a438008a338048a537f08a137e88a037e089f37d489d37c489a37b48973b149703794892379c8933788891378488f3780890377488e376888c3798899375c88b375488a374088639a4920372c88437248813720882370c87e373088836f487a370888036e487836f087c36d087536c487336cc87636c087436a886f369886c369c86e368086836e888336708663664864368486d365486236488603650863363085d362885a362485b3614858360c857365886b35e885035f885535d884f35cc84d35c884a35c484c35b084835e4856359c84535a084735908443580841357083e3558839356083c354c83835688403538836352c835352082f351482e350882d351c83334e882735c085e34dc826351083434cc82434c482334bc82234d082834b082134a8820349481c348881a351883f3468814349081f34708183458813347481b343480c345c817343880f343c812342080a34108083404806341c80e33e480133f080233d47fe33d880033bc7fa33f480933a87f733ac7f933947f633907f333ec80b33807f233887f533607ec33647ee334c7e933447e8333c7e7332c7e433547ef33187e1331c7e333007dd32f47db32e87d932dc7d733047e232cc7d5335c7fc32c47d432b87d232a87d032b07d332987ce32907cd32847cb32b47d832747c9326c7c832607c632bc7de32447c132407c232347be32307bf32187ba321c7bc32087b833e883231e87b131f47b731e47b231d47b031e07b431c47ae31bc7ad31d87b631b07ab31ac7ac318c7a531847a431887a631787a3327c7e5315079c315879f3140797312c79531387993114791310c790313c79d30fc78e30f478d312079a30d878930e478a30dc78b30cc78830c478730b0783309877e30a0781309477f307c77a308477d3054772304c771303c76e30e0798302c76c302476b302876d301876a304077530047672ff87662fec7622fd875f2fe87642fc475d2fcc75e2fb07592fa87582fc87612f847522f947552f907562f707502f6c74e2f5474a2f687512f4c7492f387462f1c7402f4874c2f0c73f2f247442f207452ef873c2eec73a2ee07382ed47362ec87342ebc7322eb07302fd07792ea072e2edc73e2e9072c2e8872b2e7c7292e6c7262e7872a2e587232eac7392e4c7222e407202e3471e2e387212e2071a2e147192e0c7182e047172dfc7162e1c71f2dec7152e607312ddc7132dc070d2dc87112dbc70a2db870c2dac70b2db470e2d807032d907062d707002d8c7082d6c7022d446f72d5c6ff2d406f92d386fa2d1c6f12d286f52d246f62cfc6ed2d146f42cec6eb2ce46ea2ce86ec2cd86e92e5c74b2cb46e22cf46f32c9c6df2ca86e12c906dd2ca46e42c7c6d92c786db2c746dc2c686d62c5c6d52c486d22c586d72c306ce2c386d12c286d02c186ca2c106c92c046c82bfc6c72c0c6cc2be86c42bdc6c22c646e52bbc6bc2bb86bd2ba46b72bd86c62b9c6b82ba06ba2b846b62b806b32b786b22b6c6b12b646b02b746b52b546ae2b486ac2e8477c2b286a72b246a52b206a62b106a32b506b42afc6a02b186a82af069f2ad06982ac86972ac06962ab06952ab46942aac6932ae06a22a946902a8c68f2a8468e2a7c68d2a7068b2aa869a2a506852a486842a406832a4c6882a2867e2a1867d2a1067a2a0c67b2a006792a1c68129e867529ec67729c866f29cc67229b866c29b466d2a2468a29906662994668299866a2978663298c6692964661296065f294865b294065a295c662292465729346592920655291c656290c653292c65c28fc65128f064f28e464d28d864b28c46472e487a928b064428d465028a0641289864028b864a288063d2894643287063b286863a28586372850636294c676282c62f284c638281862c286063f2828633280c62d2804629280062b282463527cc62427d4622280863027c462027bc61f27b061e27fc63227a061c27b8623278861a27806162774614277061527786182760613275861227506112cdc776271860627286082708604272460a26fc60326f860126f460226e45ff26dc5fe272061026b45f726c05f926a45f4269c5f326945f226bc5fd267c5ee26705ec26805f126605ea26545e826645ed26485e7262c5e226285e026245e126345e626005da25f45d826ac60725e45d625d85d525ec5d925d05d4260c5e425b05ce25a85cd25e85de25945ca25a45cf25805c725785c6259c5d025685c425745c925585c325545c025505c225385bd25305bc25285bb254c5c525045b425105b824f45b224ec5b124c45a824f85b624cc5ac24b85ab24b05a724ac5a524a05a4248c5a1249c5a6247c59f247459e246459b24985a92454599244c598244059625c45f82430594242c59524245922420593240c58f23f858b23f058a23fc58e23e058823d858723d058623b858123b058024a85bf239457b2388579237c577237057523785782364574235c5732398583234c572234456f233056e232856d231c5672314566232056c22fc564231056b22f056222ec56322e056122d455f22e856522ac55722b855c22a455622b055b2288553227054c2278550226c54e225854a2250549225454b223454422a05602224542221c5412214540226055421fc53c21f453b21ec53a21e453921dc53821c853421c053321a852e21c4536219c52d219452c21a4531218452a217c52921705272164525230c590214451f214c522213851e212c51c214852421185192150528210c518210851a20f451320ec51220dc510212452320c450c20e851620c050e20b050b20ac50820a4509209450620a850d2078500207450120644fe20544fb23405b720404f820444fa20344f72058503201c4f220104f020144f31ff44ec1fec4eb1fe04e91ffc4f11fc44e41fd04e81fc04e71fb44e21fac4e11f984de1fa84e31f7c4d91f804db1f704d81f684d71f584d4200c5021f444d11f304cd1f284cc1f3c4d21f144c91f0c4c81f004c61f104cb1ef44c51eec4c41ee44c31ecc4be1ed44c11ebc4bc1f1c4d61ea04b61ea84ba1e9c4b91e884b31e784b11e804b41e6c4b01e844b81e584ae1e504aa1e484ab1e3c4a91e304a71e184a31e144a11e084a01e0049f1e104a41dec49c1de049b1dd04961dcc4981dc04941dbc4951da048f1da44911d9448e1d8c48d1ddc4a21d6c4871d5c4861d704891d504821d4c4831d3c4801d3447f1d1c47a1d2047c1d0c4791d084771d044781cf44751cec4741d8049a1cdc4721cd44711ccc4701cbc46d1cb446c1e4c4d31ca04691c9c46a1c944671c904681c704611c744631c6c4621c4845a1c5045d1c3c4591c4045b1c1c4531c244561c104521c144541bf444d1bf844f1bf044e1be044b1bc84461bec4501bb84451bc04481ba043e1b9843f1b8c43d1c0445c1b8043c1b7843b1b684381b9c4471b504331b604391b3c4311b344301b4c4371b1442a1b2c4321b0c42c1b044271b004281afc4291aec4261ae44251abc41d1ab441c1aac4181af842e1a904161aa841b1a844151a784111aa441f1a744121a644101a704141a4440a1a4840c1a304071a244051a184031a084001a6c41a19f03fc1a1c40819e03fb1a0040219d03f819c43f619b83f419c03f719ac3f319903ed199c3f119803eb19783ea19943f219603e619743ec19503e419483e319383e019303df19243dd19183db19203de19083d919cc40b18f83d718f03d618e43d418d03d019143e218c43cf18b83cd18a83ca18a03c918943c71d684fd18843c518983cb18743c3186c3c218643c1185c3c0189c3d118343ba18383b918303b818243b718143b4183c3bf18003b1182c3be17f03ae17ec3af17e83b017d83ab17d43ac17bc3a717c03a917a43a317ac3a617943a1178c3a01bbc4ad176c39a177c39f175c399177439e174c396174439517483981730391172c392172039017703a516f8388170438c16e838619fc44c16d438316cc38216e438916bc38016b437f16b838116a837e168c3781680376168837916683731674375165c3711670377164436e163436916c038e1624368163036c16103651614367160836615f036115fc36215f836415d835d15e836315c435915c035a15a835515a035415a4357157834b15f436d1568349157434e156034a1554348156434d15343421544347153c346151c33f151433e150c33d14fc33b14f833914f433a151834414dc33614d433514c833414c033114bc33214ac32f149832b1548358148032714843291474326146c3251520353145c3231454322144431f143c31e1450324142831b141c31a141431713fc313141031913f031213e431013d430d13d830f13bc30a13b830813a830613d0311139430313b430c137c2ff138030213742fe13682fd137030013542fa13402f7133c2f513382f6131c2f013282f413082ee13002eb12ec2e812fc2ed12dc2e612d42e512c82e312bc2e112b02df12f42f112a02dd139831d12982dc12942de12782d612742d712642d4125c2d312482cf12402ce124c2d212302cc12282cb12202ca12142c812042c5122c2d011f42c311ec2c211f82c611d82bf11cc2bd11bc2ba11ac2b811b82bc11982b211942b411802b1117c2af11902b6115c2aa11542a911602ad11442a712102db11242a111282a5111029d110c29f110829c110429e10e829811002a010d429410d829710d029610bc29210b429110ac290109028b108c289108028810782871064284108828c105c283104c280103827c103c27e103427d102427a108429310102771004275101827b0ff42730fe82710ff82760fe42720fc026b0fbc2690fb826a0fa42670fa02650f942640f842610f9c2680f7025e0f6825d0f6025c0f5425b0f4c2580f482590f382560f302550fd427f0f202530f182520f1025111782ec0ef424c0eec24b0ed82490ed42460ecc2450ef02500eb42420ec82480ea82410ea02400e9023d0e8823c0e742390e702370e5c2340e4c2310e6c23a0e3c22f0e3422e0e502360e2822d0e1c22c0e142290e1022a0df02250df42240dec2230e2c2350dd021f0dc821e0de82270dbc21d0dac21a0dc02200da821b0d7c2130d782100d7020f0d802150d5820c0d6c2120d4820a0d4420b0d402090d302070ffc2bb0d142020d3c20d0d001ff0d042010cf01fd0d0c2050cdc1fa0ce01fc0ccc1f80cb01f40cc01f60cb81f50ca81f30cb41f70c801eb0c841ed0c701e90c581e50c541e30c501e40c381df0c601ea0c2c1de0c241dd0c101d90c141db0c041d80ca02000bec1d40bf01d70be41d30be01d50bcc1cf0bc81d00bbc1ce0ba81ca0c1c1e80b9c1c90ba41cc0b901c80b881c70b801c60b681c20b641c00b541be0b441bb0b601c30b341b90b241b60b1c1b50b101b40b041b00af81af0adc1a90ad41a80acc1a70ae41ae0ab81a50ab01a20aac1a30aa01a10a9019e0a8819d0a8c19f0a6c1990a681970a641980a541950ac01b20a3c1900a981aa0a381910a2818f0a341930a1818d0a1418e0a0818a0a0418b09e018309e418509d018209c017f09bc17c09b417d099817709b017e098c1780988175098017409b8184095c16e0968172095016d097c1790938169093c16b0928167091c165093416c090c163091016608fc16008ec15e08e015d08cc15708f8164062422b05482300560226053c23205702210530228055021c0528222054c21905202180514217051c2140518211051020e0508216052c20604f020804fc20304ec20404f41fe04e02c007ec13707e413607c813107c412f07b812e07b012d07c0133079c129079812a07881280784126078012707701240768123075812007bc13a074811e073411a074411f072c11b07141140710119070411206fc11106f010f06e010c06e811006cc10a06c410906b410706b010506ac10606dc113069810306800fe06700fb06680fa066c0fc06580f806500f706480f606f412206300f2069010b061c0ef06200f106180f006040ec06000ed05ec0e705d80e405e80ea05c00df05c40e205bc0e105a80dd05a00dc05cc0e805840d7057c0d605880db05680d205640d305580d105440cf05400cc05380cb056c0da05240c905340d0050c0c405040c304f80c205000c504e40bf04d00be04d40bc04c80ba04b00b505540e004940b104ac0b804840b004740ab04c00c004700ae04580a704540a804600ac04340a204380a4042009f045c0af040809c040409a040009b03f409904100a103e409703d409503d009303cc09403b809003ac08e03fc0a302dc0e502280e302240e602340de02180e902480d802080d902100d402000d5020c0ce01ec0cd01f00c801e40c701dc0c601e00c101d00ca01f80bb01c00bd01cc0b401b00b301a80b201ac0ad019c0aa01940b901d40a501880a601900a0017c0a901a409d017809e0180098016c0960168091015808f015408b014808c01500870140085013c0b6020404d01fc04c01f404b01e8049022005801d804701c804401c404501b804101b404201a003e019803d0184039018c03c017003601740380164035015c034014c03101bc04e00b805100c804a00b004800ac04600a804300a4040009403b008803f009c037008003a00900330078030007002d006802f0074026005402800600230050021004c01f0048019003401b004401700300160038010001c00f002000b001800a00100090014002000c001, ?_⟩
    unfold go
    decide +kernel
  obtain ⟨k,p,hp⟩ := hex
  let s := go^[k] (1,2^16384,0,p)
  change (s.2.1 >>> 16385) % 2^4096 = 2^4096-1 at hp
  have hbit := congrArg (fun n : ℕ => n.testBit (z-1)) hp
  have hz' : z-1 < 4096 := by omega
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, decide_eq_true hz',
    Bool.true_and, Nat.testBit_shiftRight] at hbit
  have hs := certify_prefix h0 hd0 hr p k
  change s = (0,0,0,0) ∨ (a k = s.2.2.1 ∧ _ ∧ (∀ i, s.2.1.testBit i = true ↔ ∃ j ≤ k, d j + 16384 = i)) at hs
  rcases hs with bad | ⟨_,_,hb⟩
  · rw [bad] at hbit
    simp at hbit
  · obtain ⟨j,_,hj⟩ := (hb _).mp hbit
    exact ⟨j, by omega⟩

lemma forced (hr : (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1))) {k : ℕ} {z : ℤ}
    (ha : 0 ≤ a k) (hz : 0 < z) (hbig : z < d (k+1)) (hmiss : ∀ j, d j ≠ z) :
    ∃ i < k, a i = a k + z := by
  by_contra h
  have hu := step_min hr k z (by omega) (fun i _ => hmiss i) (by
    intro i hi eq
    rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · omega
    · exact h ⟨i,lt,eq⟩)
  omega

lemma prior_jump (h0 : a 0 = 0) (hr : (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1))) {j k : ℕ} {z : ℤ}
    (ha : 0 < a k) (hz : 0 < z) (hlt : j < k) (he : a j = a k + z) :
    ∃ i < j, d i = d j - z := by
  cases j with
  | zero => omega
  | succ j =>
    have hs := (hr j).2
    by_contra h
    have hu := step_min hr j (d (j+1) - z) (by omega)
      (by intro i hi eq; exact h ⟨i, by omega, eq⟩)
      (by intro i hi eq; exact a_ne hr (show i < k by omega) (by omega))
    omega

lemma cover_large (h0 : a 0 = 0) (hd0 : d 0 = 0) (hr : (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1)))
    (τ : ℕ → ℕ) (hτ : ∀ n : ℕ, 0 < n → a (τ n) = (n : ℤ)) (z : ℕ) (hz : 4096 < z)
    (hI : ((range (400 * z + 200 + 1)).filter (fun n : ℕ => 0 < n ∧ 0 < d (τ n) ∧ 0 < d (τ n + 1))).card ≤ z)
    (hJ : ((range (400 * z + 200 + 1)).filter (fun n : ℕ =>
      0 < n ∧ d (τ n) < 0 ∧ ∃ i < τ n, d i = d (τ n) - z)).card ≤ z) :
    ∃ k, d k = z := by
  by_contra h
  have hmiss : ∀ j, d j ≠ z := fun j hj => h ⟨j,hj⟩
  obtain ⟨N,hN,hs⟩ := finite_surplus h0 hd0 hr τ hτ (2*z)
  let U := (range (N+1)).filter (fun n : ℕ => 0 < n ∧ 0 < d (τ n + 1))
  let D := (range (N+1)).filter (fun n : ℕ => 0 < n ∧ d (τ n + 1) < 0)
  let I := ((range (400 * z + 200 + 1)).filter (fun n : ℕ => 0 < n ∧ 0 < d (τ n) ∧ 0 < d (τ n + 1)))
  let J := ((range (400 * z + 200 + 1)).filter (fun n : ℕ =>
      0 < n ∧ d (τ n) < 0 ∧ ∃ i < τ n, d i = d (τ n) - z))
  let T := Icc (N+1) (N+z)
  let L := U.filter (fun n => (z : ℤ) < d (τ n+1))
  let S := U.filter (fun n => ¬ (z : ℤ) < d (τ n+1))
  have hpart : L.card + S.card = U.card :=
    card_filter_add_card_filter_not (s := U) (fun n => (z : ℤ) < d (τ n+1))
  have hsplit : U.card + D.card = N := cnt_up_add_cnt_dn hd0 hr τ N
  have hS : S.card ≤ z := by
    have hmap : S.card ≤ (Icc (1 : ℤ) z).card := by
      apply card_le_card_of_injOn (fun n => d (τ n+1))
      · intro n hn
        obtain ⟨hu,he⟩ := mem_filter.mp (mem_coe.mp hn)
        have hp := (mem_filter.mp hu).2.2
        change d (τ n + 1) ∈ Icc (1 : ℤ) z
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro n hn m hm e
        have ht : τ n = τ m := Nat.succ.inj (d_inj hr e)
        have hn' := hτ n (mem_filter.mp (mem_filter.mp (mem_coe.mp hn)).1).2.1
        have hm' := hτ m (mem_filter.mp (mem_filter.mp (mem_coe.mp hm)).1).2.1
        rw [ht] at hn'
        omega
    rw [Int.card_Icc] at hmap
    omega
  have hL : L.card ≤ (D ∪ T ∪ I ∪ J).card := by
    apply card_le_card_of_injOn (fun n => n + z)
    · intro n hn
      obtain ⟨hu,hbig⟩ := mem_filter.mp (mem_coe.mp hn)
      obtain ⟨hnN,hpos,_⟩ := mem_filter.mp hu
      have hnle := mem_range.mp hnN
      have hval := hτ n hpos
      have hsum := hτ (n+z) (by omega)
      obtain ⟨j,hj,he⟩ := forced hr (by omega) (by omega) hbig hmiss
      have hid : j = τ (n+z) := a_inj hr (by omega)
      subst j
      change n+z ∈ (D ∪ T ∪ I ∪ J)
      rw [mem_union, mem_union, mem_union]
      by_cases hbound : N < n+z
      · exact .inl (.inl (.inr (mem_Icc.mpr ⟨by omega, by omega⟩)))
      have hlim : n+z ∈ range (400 * z + 200 + 1) := mem_range.mpr (by omega)
      have hup := d_ne_zero hd0 hr (τ (n+z))
      by_cases hdown : d (τ (n+z)+1) < 0
      · exact .inl (.inl (.inl (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hdown⟩)))
      by_cases hprev : 0 < d (τ (n+z))
      · exact .inl (.inr (mem_filter.mpr ⟨hlim, by omega, hprev, by omega⟩))
      have hpr : d (τ (n+z)) ≠ 0 := fun h' => by
        have hh : τ (n+z) = 0 := d_inj hr (h'.trans hd0.symm)
        rw [hh] at hsum
        omega
      exact .inr (mem_filter.mpr ⟨hlim, by omega, by omega,
        prior_jump h0 hr (by omega) (by omega) hj he⟩)
    · intro n _ m _ e
      exact Nat.add_right_cancel e
  have hT : T.card = z := by simp [T, Nat.card_Icc]
  have h1 := card_union_le D T
  have h2 := card_union_le (D ∪ T) I
  have h3 := card_union_le (D ∪ T ∪ I) J
  change I.card ≤ z at hI
  change J.card ≤ z at hJ
  change N + 2 * (2*z) < 2 * U.card at hs
  omega

def H1 : Prop :=
  ∀ a d : ℕ → ℤ, a 0 = 0 → d 0 = 0 →
    (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1)) →
    ∀ τ : ℕ → ℕ, (∀ n : ℕ, 0 < n → a (τ n) = (n : ℤ)) →
    ∀ z : ℕ, 4096 < z →
    ((range (400 * z + 200 + 1)).filter (fun n : ℕ => 0 < n ∧ 0 < d (τ n) ∧ 0 < d (τ n + 1))).card ≤ z

def H2 : Prop :=
  ∀ a d : ℕ → ℤ, a 0 = 0 → d 0 = 0 →
    (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1)) →
    ∀ τ : ℕ → ℕ, (∀ n : ℕ, 0 < n → a (τ n) = (n : ℤ)) →
    ∀ z : ℕ, 4096 < z →
    ((range (400 * z + 200 + 1)).filter (fun n : ℕ =>
      0 < n ∧ d (τ n) < 0 ∧ ∃ i < τ n, d i = d (τ n) - z)).card ≤ z

theorem main : H1 → H2 → OMA.R_mo_209029_R1_H1_R1.H2 := by
  intro hI hJ a d h0 hd0 hr z hz _
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hz.le
  by_cases hsmall : n ≤ 4096
  · exact first_steps h0 hd0 hr n (by omega) hsmall
  choose! τ hτ using values h0 hd0 hr
  exact cover_large h0 hd0 hr τ hτ n (by omega)
    (hI a d h0 hd0 hr τ hτ n (by omega)) (hJ a d h0 hd0 hr τ hτ n (by omega))

end OMA.R_mo_209029_R1_H1_R1_H2_R1
