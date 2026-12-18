import OMAReductions.R_mo_515117_R2

-- Step mo-515117.R2.H1: hypothesis H1 of reduction mo-515117.R2
-- Credit: @qadmium
-- H1 := ∀ Q : ℕ → Prop,     (∀ m, Q m ↔ ∃ p, 11 ≤ p ∧ p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (p + 8).Prime ∧       (m = p ∨ m = p + 2 ∨ m = p + 6 ∨ m = p + 8)) →     ∀ A : ℕ → Prop,     (∀ n, A n ↔       (n % 30 = 22 ∧ n % 7 ∈ ({4, 5, 6, 0, 1} : Finset ℕ)) ∨       (n % 30 = 24 ∧ (n - 2) % 7 ∈ ({4, 5, 6, 0, 1} : Finset ℕ)) ∨       (n % 30 = 28 ∧ (n - 6) % 7 ∈ ({4, 5, 6, 0, 1} : Finset ℕ)) ∨       (n % 30 = 0 ∧ (n - 8) % 7 ∈ ({4, 5, 6, 0, 1} : Finset ℕ))) →     (∀ n, 1560 < n → n ≤ 1770 → A n →       ∃ T : Finset ℕ, T.card ≤ 6 ∧ (∀ t ∈ T, Q t) ∧ ∑ t ∈ T, t = n) ∧     (∀ n, 53370 < n → n ≤ 53580 → A n →       ∃ T : Finset ℕ, T.card ≤ 4 ∧ (∀ t ∈ T, Q t) ∧ ∑ t ∈ T, t = n)

set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_mo_515117_R2.H1 := by
  intro Q hQ A hA
  have quad (p : ℕ) (h : 11 ≤ p ∧ p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (p + 8).Prime) :
      Q p ∧ Q (p + 2) ∧ Q (p + 6) ∧ Q (p + 8) := by
    obtain ⟨hl, h0, h2, h6, h8⟩ := h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply (hQ _).mpr <;> exact ⟨p, hl, h0, h2, h6, h8, by simp⟩
  have q11 : Q 11 ∧ Q 13 ∧ Q 17 ∧ Q 19 := quad 11 (by norm_num)
  have q101 : Q 101 ∧ Q 103 ∧ Q 107 ∧ Q 109 := quad 101 (by norm_num)
  have q191 : Q 191 ∧ Q 193 ∧ Q 197 ∧ Q 199 := quad 191 (by norm_num)
  have q821 : Q 821 ∧ Q 823 ∧ Q 827 ∧ Q 829 := quad 821 (by norm_num)
  have q1481 : Q 1481 ∧ Q 1483 ∧ Q 1487 ∧ Q 1489 := quad 1481 (by norm_num)
  have q3251 : Q 3251 ∧ Q 3253 ∧ Q 3257 ∧ Q 3259 := quad 3251 (by norm_num)
  have q9431 : Q 9431 ∧ Q 9433 ∧ Q 9437 ∧ Q 9439 := quad 9431 (by norm_num)
  have q15641 : Q 15641 ∧ Q 15643 ∧ Q 15647 ∧ Q 15649 := quad 15641 (by norm_num)
  have q15731 : Q 15731 ∧ Q 15733 ∧ Q 15737 ∧ Q 15739 := quad 15731 (by norm_num)
  have q18911 : Q 18911 ∧ Q 18913 ∧ Q 18917 ∧ Q 18919 := quad 18911 (by norm_num)
  constructor
  · intro n hlo hhi ha
    rcases (hA n).mp ha with h | h | h | h
    · have cases_n : n = 1582 ∨ n = 1642 ∨ n = 1672 ∨ n = 1702 ∨ n = 1762 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        omega
      rcases cases_n with rfl | rfl | rfl | rfl | rfl
      · exact ⟨{101, 1481}, by decide, by simp [q101, q1481], by decide⟩
      · exact ⟨{11, 13, 17, 19, 101, 1481}, by decide, by simp [q11, q101, q1481], by decide⟩
      · exact ⟨{191, 1481}, by decide, by simp [q191, q1481], by decide⟩
      · exact ⟨{11, 13, 191, 1487}, by decide, by simp [q11, q191, q1481], by decide⟩
      · exact ⟨{11, 101, 821, 829}, by decide, by simp [q11, q101, q821], by decide⟩
    · have cases_n : n = 1584 ∨ n = 1644 ∨ n = 1674 ∨ n = 1704 ∨ n = 1764 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        omega
      rcases cases_n with rfl | rfl | rfl | rfl | rfl
      · exact ⟨{101, 1483}, by decide, by simp [q101, q1481], by decide⟩
      · exact ⟨{821, 823}, by decide, by simp [q821], by decide⟩
      · exact ⟨{191, 1483}, by decide, by simp [q191, q1481], by decide⟩
      · exact ⟨{11, 13, 191, 1489}, by decide, by simp [q11, q191, q1481], by decide⟩
      · exact ⟨{11, 101, 823, 829}, by decide, by simp [q11, q101, q821], by decide⟩
    · have cases_n : n = 1588 ∨ n = 1648 ∨ n = 1678 ∨ n = 1708 ∨ n = 1768 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        omega
      rcases cases_n with rfl | rfl | rfl | rfl | rfl
      · exact ⟨{101, 1487}, by decide, by simp [q101, q1481], by decide⟩
      · exact ⟨{821, 827}, by decide, by simp [q821], by decide⟩
      · exact ⟨{191, 1487}, by decide, by simp [q191, q1481], by decide⟩
      · exact ⟨{11, 13, 197, 1487}, by decide, by simp [q11, q191, q1481], by decide⟩
      · exact ⟨{11, 101, 827, 829}, by decide, by simp [q11, q101, q821], by decide⟩
    · have cases_n : n = 1590 ∨ n = 1650 ∨ n = 1680 ∨ n = 1710 ∨ n = 1770 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        omega
      rcases cases_n with rfl | rfl | rfl | rfl | rfl
      · exact ⟨{101, 1489}, by decide, by simp [q101, q1481], by decide⟩
      · exact ⟨{821, 829}, by decide, by simp [q821], by decide⟩
      · exact ⟨{191, 1489}, by decide, by simp [q191, q1481], by decide⟩
      · exact ⟨{11, 13, 197, 1489}, by decide, by simp [q11, q191, q1481], by decide⟩
      · exact ⟨{11, 103, 827, 829}, by decide, by simp [q11, q101, q821], by decide⟩
  · intro n hlo hhi ha
    rcases (hA n).mp ha with h | h | h | h
    · have cases_n : n = 53422 ∨ n = 53452 ∨ n = 53512 ∨ n = 53542 ∨ n = 53572 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        omega
      rcases cases_n with rfl | rfl | rfl | rfl | rfl
      · exact ⟨{9431, 9433, 15641, 18917}, by decide, by simp [q9431, q15641, q18911], by decide⟩
      · exact ⟨{3251, 15641, 15643, 18917}, by decide, by simp [q3251, q15641, q18911], by decide⟩
      · exact ⟨{9431, 9433, 15731, 18917}, by decide, by simp [q9431, q15731, q18911], by decide⟩
      · exact ⟨{3251, 15641, 15731, 18919}, by decide, by simp [q3251, q15641, q15731, q18911], by decide⟩
      · exact ⟨{11, 15731, 18911, 18919}, by decide, by simp [q11, q15731, q18911], by decide⟩
    · have cases_n : n = 53424 ∨ n = 53454 ∨ n = 53514 ∨ n = 53544 ∨ n = 53574 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        omega
      rcases cases_n with rfl | rfl | rfl | rfl | rfl
      · exact ⟨{9431, 9433, 15641, 18919}, by decide, by simp [q9431, q15641, q18911], by decide⟩
      · exact ⟨{3251, 15641, 15643, 18919}, by decide, by simp [q3251, q15641, q18911], by decide⟩
      · exact ⟨{9431, 9433, 15731, 18919}, by decide, by simp [q9431, q15731, q18911], by decide⟩
      · exact ⟨{3251, 15641, 15733, 18919}, by decide, by simp [q3251, q15641, q15731, q18911], by decide⟩
      · exact ⟨{11, 15731, 18913, 18919}, by decide, by simp [q11, q15731, q18911], by decide⟩
    · have cases_n : n = 53428 ∨ n = 53458 ∨ n = 53518 ∨ n = 53548 ∨ n = 53578 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        omega
      rcases cases_n with rfl | rfl | rfl | rfl | rfl
      · exact ⟨{9431, 9433, 15647, 18917}, by decide, by simp [q9431, q15641, q18911], by decide⟩
      · exact ⟨{3251, 15641, 15647, 18919}, by decide, by simp [q3251, q15641, q18911], by decide⟩
      · exact ⟨{9431, 9433, 15737, 18917}, by decide, by simp [q9431, q15731, q18911], by decide⟩
      · exact ⟨{3251, 15641, 15737, 18919}, by decide, by simp [q3251, q15641, q15731, q18911], by decide⟩
      · exact ⟨{11, 15731, 18917, 18919}, by decide, by simp [q11, q15731, q18911], by decide⟩
    · have cases_n : n = 53430 ∨ n = 53460 ∨ n = 53520 ∨ n = 53550 ∨ n = 53580 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        omega
      rcases cases_n with rfl | rfl | rfl | rfl | rfl
      · exact ⟨{9431, 9433, 15647, 18919}, by decide, by simp [q9431, q15641, q18911], by decide⟩
      · exact ⟨{3251, 15641, 15649, 18919}, by decide, by simp [q3251, q15641, q18911], by decide⟩
      · exact ⟨{9431, 9433, 15737, 18919}, by decide, by simp [q9431, q15731, q18911], by decide⟩
      · exact ⟨{3251, 15641, 15739, 18919}, by decide, by simp [q3251, q15641, q15731, q18911], by decide⟩
      · exact ⟨{11, 15733, 18917, 18919}, by decide, by simp [q11, q15731, q18911], by decide⟩
