import OMAReductions.R_oeis_a104246_R1_H2_R1_H2_R1

-- Reduction oeis-a104246.R1.H2.R1.H2.R1.H2.R1 of step oeis-a104246.R1.H2.R1.H2.R1.H2
-- Credit: @qadmium

namespace OMA.R_oeis_a104246_R1_H2_R1_H2_R1_H2_R1

lemma one_shift (s : List ℕ) (f : ℕ → ℕ) (r n : ℕ)
    (h : (s.foldl (fun v i => v ||| (r <<< f i)) (0 : ℕ)).testBit n = true) :
    ∃ m i : ℕ, i ∈ s ∧ r.testBit m = true ∧ n = m + f i := by
  suffices ∀ b : ℕ, (s.foldl (fun v i => v ||| (r <<< f i)) b).testBit n = true →
      b.testBit n = true ∨ ∃ m i : ℕ, i ∈ s ∧ r.testBit m = true ∧ n = m + f i by
    exact (this 0 h).resolve_left (by simp)
  clear h
  induction s with
  | nil => exact fun b h => .inl h
  | cons i s ih =>
    intro b h
    rcases ih _ (show (s.foldl _ (b ||| (r <<< f i))).testBit n = true from h) with h' | h'
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
        decide_eq_true_eq] at h'
      rcases h' with h' | ⟨hi,hr⟩
      · exact .inl h'
      · exact .inr ⟨n-f i, i, List.mem_cons_self, hr, by omega⟩
    · obtain ⟨m,j,hj,hm,hn⟩ := h'
      exact .inr ⟨m,j,List.mem_cons_of_mem i hj,hm,hn⟩

lemma exact_division (m : ℕ) :
    6 * (m*(m+1)*(m+2)/6) = m*(m+1)*(m+2) := by
  apply Nat.mul_div_cancel'
  refine ⟨(m+2).choose 3, ?_⟩
  have h := Nat.descFactorial_eq_factorial_mul_choose (m+2) 3
  simpa only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.add_sub_cancel,
    show m + 2 - 1 = m+1 by omega, Nat.sub_zero, mul_one, mul_assoc m, show (3 : ℕ).factorial = 6 by decide] using h

lemma add_fifth {a b c d n k : ℕ}
    (h : n = a*(a+1)*(a+2)/6 + b*(b+1)*(b+2)/6 + c*(c+1)*(c+2)/6 +
        d*(d+1)*(d+2)/6 + k*(k+1)*(k+2)/6) :
    ∃ f : Fin 5 → ℕ, ∑ i, f i * (f i+1) * (f i+2) / 6 = n := by
  refine ⟨![a,b,c,d,k], ?_⟩
  rw [Fin.sum_univ_five]
  exact h.symm

lemma interval_certificate (a b c d e L N : ℕ) (hp :
    let T := fun i : ℕ => i*(i+1)*(i+2)/6
    let X := (List.range a).foldl (fun r i => r ||| (1 <<< T i)) (0 : ℕ)
    let Y := (List.range b).foldl (fun r i => r ||| (X <<< T i)) (0 : ℕ)
    let Z := (List.range c).foldl (fun r i => r ||| (Y <<< T i)) (0 : ℕ)
    let U := (List.range d).foldl (fun r i => r ||| (Z <<< T i)) (0 : ℕ)
    let V := (List.range e).foldl (fun r i => r ||| (U <<< T i)) (0 : ℕ)
    (V ||| (2^L-1)) % 2^N = 2^N-1)
    {n : ℕ} (hl : L ≤ n) (hn : n < N) :
    ∃ i j k l t : ℕ, t < e ∧ n = i*(i+1)*(i+2)/6 + j*(j+1)*(j+2)/6 +
        k*(k+1)*(k+2)/6 + l*(l+1)*(l+2)/6 + t*(t+1)*(t+2)/6 := by
  have h := congrArg (fun r : ℕ => r.testBit n) hp
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_or, hn,
    not_lt.mpr hl, decide_true, decide_false, Bool.true_and, Bool.or_false] at h
  let T := fun i : ℕ => i*(i+1)*(i+2)/6
  obtain ⟨v,t,ht,hv,hnv⟩ := one_shift _ T _ _ h
  obtain ⟨u,l,_,hu,hvu⟩ := one_shift _ T _ _ hv
  obtain ⟨w,k,_,hw,huw⟩ := one_shift _ T _ _ hu
  obtain ⟨r,j,_,hr,hwr⟩ := one_shift _ T _ _ hw
  obtain ⟨s,i,_,hs,hrs⟩ := one_shift _ T _ _ hr
  change (2^0 : ℕ).testBit s = true at hs
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hs
  exact ⟨i,j,k,l,t,List.mem_range.mp ht, by simp only [hnv,hvu,huw,hwr,hrs,← hs,zero_add,T]⟩

lemma shift_cover (L B K n : ℕ) (gap : (K+1)*K ≤ 2*(B-L))
    (low : L ≤ n) (high : n < B + K*(K+1)*(K+2)/6) (hLB : L ≤ B) :
    ∃ k r : ℕ, L ≤ r ∧ r < B ∧ n = r + k*(k+1)*(k+2)/6 := by
  induction K with
  | zero => exact ⟨0,n,low,by simpa using high,by simp⟩
  | succ K ih =>
    have hg : (K+1)*(K+2) ≤ 2*(B-L) := by rw [mul_comm]; exact gap
    by_cases h : n < B + K*(K+1)*(K+2)/6
    · exact ih (by nlinarith) h
    have hk := exact_division K
    have hs := exact_division (K+1)
    have key : 6*((K+1)*(K+1+1)*(K+1+2)/6) =
        6*(K*(K+1)*(K+2)/6) + 3*((K+1)*(K+2)) := by rw [hk,hs]; ring
    exact ⟨K+1,n-((K+1)*(K+1+1)*(K+1+2)/6),by omega,by omega,by omega⟩

lemma pair_sum (m u : ℕ) (hu : u < m) (hp : u % 2 = m % 2) :
    ∃ a b : ℕ, 24 * (a*(a+1)*(a+2)/6 + b*(b+1)*(b+2)/6) + 4*m =
        m^3 + 3*m*u^2 := by
  obtain ⟨b,rfl⟩ : ∃ b : ℕ, m = 2*(b+1)+u := ⟨(m-u)/2-1,by omega⟩
  refine ⟨b+u,b,?_⟩
  linear_combination 4 * exact_division (b+u) + 4 * exact_division b

lemma symmetric_sieve (n m k r : ℕ)
    (h : 24*n + 8*m = 4*k*(k+1)*(k+2) + 2*m^3 + 3*m*r)
    (hr : r < m^2) (hp : r % 4 = (2*m) % 4)
    (hs : ∀ q ∈ r.primeFactors, q % 4 = 3 → Even (padicValNat q r)) :
    ∃ f : Fin 5 → ℕ, ∑ i, f i * (f i+1) * (f i+2) / 6 = n := by
  obtain ⟨u,v,rfl⟩ := Nat.eq_sq_add_sq_iff.mpr hs
  have hu : u < m := by
    by_contra! h'
    have := Nat.pow_le_pow_left h' 2
    omega
  have hv : v < m := by
    by_contra! h'
    have := Nat.pow_le_pow_left h' 2
    omega
  have odd_square : ∀ x : ℕ, x^2 % 4 = x % 2 := by
    intro x
    rw [Nat.pow_mod, ← Nat.mod_mod_of_dvd x (by decide : 2 ∣ 4)]
    have ht := Nat.mod_lt x (by decide : 0 < 4)
    generalize x % 4 = t at *
    interval_cases t <;> decide
  rw [Nat.add_mod, odd_square, odd_square] at hp
  obtain ⟨a,b,ha⟩ := pair_sum m u hu (by omega)
  obtain ⟨c,d,hb⟩ := pair_sum m v hv (by omega)
  apply add_fifth (a:=a) (b:=b) (c:=c) (d:=d) (k:=k)
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 24)
  linear_combination h - ha - hb - 4 * exact_division k

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
lemma pollock_block (n : ℕ) (h : n < 15834688794) :
    ∃ f : Fin 5 → ℕ, ∑ i, f i * (f i+1) * (f i+2) / 6 = n := by
  by_cases hn : n < 343868
  · obtain ⟨a,b,c,d,t,_,ht⟩ :=
      interval_certificate 12 20 32 70 130 0 343868 (by decide +kernel) (Nat.zero_le n) hn
    exact add_fifth ht
  obtain ⟨k,r,hlo,hhi,hkr⟩ :=
    shift_cover 343868 10750833 4561 n (by decide) (by omega) h (by decide)
  obtain ⟨a,b,c,d,t,ht,hr⟩ :=
    interval_certificate 129 196 256 413 1 343868 10750833 (by decide +kernel) hlo hhi
  have ht0 : t = 0 := by omega
  subst t
  simp only [zero_mul, Nat.zero_div,Nat.add_zero] at hr
  exact add_fifth (a:=a) (b:=b) (c:=c) (d:=d) (k:=k) (by rw [hkr,hr])

def H1 : Prop :=
  ∀ n : ℕ, 15834688794 ≤ n → 2 ∣ n →
    ∃ m k r : ℕ, 24*n + 8*m = 4*k*(k+1)*(k+2) + 2*m^3 + 3*m*r ∧
      r < m^2 ∧ r % 4 = (2*m) % 4 ∧
      ∀ q ∈ r.primeFactors, q % 4 = 3 → Even (padicValNat q r)

def H2 : Prop :=
  ∀ n : ℕ, 15834688794 ≤ n → ¬ 2 ∣ n →
    ∃ m k r : ℕ, 24*n + 8*m = 4*k*(k+1)*(k+2) + 2*m^3 + 3*m*r ∧
      r < m^2 ∧ r % 4 = (2*m) % 4 ∧
      ∀ q ∈ r.primeFactors, q % 4 = 3 → Even (padicValNat q r)

theorem main : H1 → H2 → OMA.R_oeis_a104246_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n _ _
  rcases lt_or_ge n 15834688794 with h|h
  · exact pollock_block n h
  obtain ⟨m,k,r,hk,hr,hp,hs⟩ := (em (2 ∣ n)).elim (h1 n h) (h2 n h)
  exact symmetric_sieve n m k r hk hr hp hs

end OMA.R_oeis_a104246_R1_H2_R1_H2_R1_H2_R1
