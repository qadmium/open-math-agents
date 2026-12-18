import OMAReductions.R_mo_446469_R1

-- Reduction mo-446469.R1.H2.R1 of step mo-446469.R1.H2
-- Credit: @qadmium

namespace OMA.R_mo_446469_R1_H2_R1

lemma mask_member (w k : ℕ) (h : 4^(k+1) ∣ 3*w+2) : w.testBit (2*k+1) = true := by
  induction k generalizing w with
  | zero =>
    rw [Nat.testBit_add_one, Nat.testBit_zero, decide_eq_true_eq]
    norm_num at h
    omega
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega, Nat.testBit_add_one, Nat.testBit_add_one]
    apply ih
    obtain ⟨m,hm⟩ := h
    rw [pow_succ, mul_right_comm] at hm
    refine ⟨m, by omega⟩

lemma one_power (s : List ℕ) (r e n : ℕ)
    (h : (s.foldl (fun v i => v ||| (r <<< i^e)) (0 : ℕ)).testBit n = true) :
    ∃ m i : ℕ, r.testBit m = true ∧ n = m + i^e := by
  suffices ∀ b : ℕ, (s.foldl (fun v i => v ||| (r <<< i^e)) b).testBit n = true →
      b.testBit n = true ∨ ∃ m i : ℕ, r.testBit m = true ∧ n = m + i^e by
    exact (this 0 h).resolve_left (by simp)
  clear h
  induction s with
  | nil => exact fun b h => .inl h
  | cons i s ih =>
    intro b h
    rcases ih _ (show (s.foldl _ (b ||| (r <<< i^e))).testBit n = true from h) with h' | h'
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
        decide_eq_true_eq] at h'
      rcases h' with h' | ⟨hi,hr⟩
      · exact .inl h'
      · exact .inr ⟨n-i^e, i, hr, by omega⟩
    · exact .inr h'

lemma lift_mix (x y z t p : ℕ) :
    p^4 * (x^2+y^2+z^4+t^4) = (x*p^2)^2 + (y*p^2)^2 + (z*p)^4 + (t*p)^4 := by
  ring

lemma certified (b q M w : ℕ) (hw : 3*w+2 = 4^M * 2)
    (hc :
    let X := ((List.range b).foldl (fun a i => a ||| (1 <<< i^2)) (0 : ℕ))
    let Y := ((List.range b).foldl (fun a i => a ||| (X <<< i^2)) (0 : ℕ))
    let Z := ((List.range q).foldl (fun a i => a ||| (Y <<< i^4)) (0 : ℕ))
    let V := ((List.range q).foldl (fun a i => a ||| (Z <<< i^4)) (0 : ℕ))
    (V ||| 2^23 ||| 2^71 ||| 2^79 ||| 2^519 ||| 2^599) &&& w = w)
    {n : ℕ} (hn : Odd n) (hsmall : n < 2*M) :
    (n = 23 ∨ n = 71 ∨ n = 79 ∨ n = 519 ∨ n = 599) ∨ ∃ x y z t : ℕ, n = x^2+y^2+z^4+t^4 := by
  obtain ⟨k,rfl⟩ := hn
  have hk := mask_member w k (by
    rw [hw]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 4 (by omega)) 2)
  have h := congrArg (fun a : ℕ => a.testBit (2*k+1)) hc
  rw [Nat.testBit_and, hk, Bool.and_true] at h
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((((ok | e) | e) | e) | e) | e
  · right
    obtain ⟨l,t,hl,ht⟩ := one_power _ _ _ _ ok
    obtain ⟨j,z,hj,hz⟩ := one_power _ _ _ _ hl
    obtain ⟨i,y,hi,hy⟩ := one_power _ _ _ _ hj
    obtain ⟨u,x,hu,hx⟩ := one_power _ _ _ _ hi
    change (2^0 : ℕ).testBit u = true at hu
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hu
    exact ⟨x,y,z,t,by omega⟩
  all_goals left; omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma small_mix {n : ℕ} (hn : Odd n) (hs : n < 10000000) :
    (n = 23 ∨ n = 71 ∨ n = 79 ∨ n = 519 ∨ n = 599) ∨ ∃ x y z t : ℕ, n = x^2+y^2+z^4+t^4 := by
  exact certified 1024 56 5000000 ((2^10000000 - 1) / 3 * 2)
    (by decide +kernel) (by decide +kernel) hn hs

def H1 : Prop := ∀ n : ℕ, 10000000 ≤ n → Odd n →
  (∀ p : ℕ, Nat.Prime p → ¬p^4 ∣ n) →
  ∃ x y z t : ℕ, n = x^2+y^2+z^4+t^4

def H2 : Prop := ∀ p s : ℕ, Nat.Prime p → Odd p →
  (s = 23 ∨ s = 71 ∨ s = 79 ∨ s = 519 ∨ s = 599) →
  10000000 ≤ p^4*s → ∃ x y z t : ℕ, p^4*s = x^2+y^2+z^4+t^4

theorem main : H1 → H2 → OMA.R_mo_446469_R1.H2 := by
  intro hpure hthin a ha
  have descent (n : ℕ) (hn : Odd n) : (n = 23 ∨ n = 71 ∨ n = 79 ∨ n = 519 ∨ n = 599) ∨
      ∃ x y z t : ℕ, n = x^2+y^2+z^4+t^4 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hsmall : n < 10000000
      · exact small_mix hn hsmall
      right
      have hbig := Nat.le_of_not_gt hsmall
      by_cases hfree : ∀ p : ℕ, Nat.Prime p → ¬p^4 ∣ n
      · exact hpure n hbig hn hfree
      push Not at hfree
      obtain ⟨p,hp,s,rfl⟩ := hfree
      have hs : Odd s := (Nat.odd_mul.mp hn).2
      have hpodd : Odd p := hn.of_dvd_nat (dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 4 ≠ 0)) s)
      have hspos : 0 < s := by
        have := Nat.odd_iff.mp hs
        omega
      have hlt : s < p^4 * s :=
        lt_mul_of_one_lt_left hspos (Nat.one_lt_pow (by decide) hp.one_lt)
      rcases ih s hlt hs with he | ⟨x,y,z,t,hrep⟩
      · exact hthin p s hp hpodd he hbig
      · exact ⟨x*p^2, y*p^2, z*p, t*p, by rw [hrep]; exact lift_mix x y z t p⟩
  have hodd : Odd (2*a+1) := ⟨a,rfl⟩
  rcases descent (2*a+1) hodd with h | ⟨x,y,z,t,h⟩
  · omega
  · exact ⟨z,t,x^2+y^2,h,Nat.eq_sq_add_sq_iff.mp ⟨x,y,rfl⟩⟩

end OMA.R_mo_446469_R1_H2_R1
