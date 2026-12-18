import OMAReductions.R_oeis_a350021_R1_H2_R1_H2_R1_H2_R1

-- Reduction oeis-a350021.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step oeis-a350021.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @qadmium

namespace OMA.R_oeis_a350021_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7187e546694baf1c620290f2d5b2bee1eafc2b4a/proofs/CongruentNumber.Tunnell_odd_converse.R3.H1.lean#L163-L243 (via LTS Wiki)
private lemma exists_rep {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ x y : ℤ, (p : ℤ) = 2 * x ^ 2 + y ^ 2 := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ : IsSquare (-2 : ZMod p) :=
    (ZMod.exists_sq_eq_neg_two_iff (by omega)).2 h8
  set m := Nat.sqrt p with hm
  have hm1 : m * m ≤ p := Nat.sqrt_le p
  have hm2 : p < (m + 1) * (m + 1) := Nat.lt_succ_sqrt p
  have hm3 : m * m ≠ p := by
    intro h
    have hd : m ∣ p := ⟨m, h.symm⟩
    rcases (Nat.dvd_prime hp).1 hd with h1 | h1
    · have : p = 1 := by rw [← h, h1]
      have := hp.two_le; omega
    · have e : p * p = p := by rw [h1] at h; exact h
      have := hp.two_le
      nlinarith
  let f : Fin (m + 1) × Fin (m + 1) → ZMod p := fun uv => (uv.1.val : ZMod p) + r * (uv.2.val : ZMod p)
  obtain ⟨⟨u1, v1⟩, ⟨u2, v2⟩, hne, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp only [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact hm2)
  set a : ℤ := (u1.val : ℤ) - u2.val with ha
  set b : ℤ := (v1.val : ℤ) - v2.val with hb
  have hab : (a : ZMod p) = -r * (b : ZMod p) := by
    simp only [f] at hf
    rw [ha, hb]
    push_cast
    linear_combination hf
  have hdiv : (p : ℤ) ∣ a ^ 2 + 2 * b ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hab]
    linear_combination (-(b : ZMod p) ^ 2) * hr
  have hu1 := u1.isLt
  have hu2 := u2.isLt
  have hv1 := v1.isLt
  have hv2 := v2.isLt
  have ha1 : a ≤ m := by rw [ha]; omega
  have ha2 : -(m : ℤ) ≤ a := by rw [ha]; omega
  have hb1 : b ≤ m := by rw [hb]; omega
  have hb2 : -(m : ℤ) ≤ b := by rw [hb]; omega
  have hmm : (m : ℤ) * m < p := by
    have : m * m < p := lt_of_le_of_ne hm1 hm3
    exact_mod_cast this
  have hasq : a ^ 2 ≤ (m : ℤ) * m := by nlinarith
  have hbsq : b ^ 2 ≤ (m : ℤ) * m := by nlinarith
  have hpos : 0 < a ^ 2 + 2 * b ^ 2 := by
    rcases eq_or_ne a 0 with h0 | h0
    · have hb0 : b ≠ 0 := by
        intro hb0
        apply hne
        have e1 : u1.val = u2.val := by rw [ha] at h0; omega
        have e2 : v1.val = v2.val := by rw [hb] at hb0; omega
        rw [Fin.ext e1, Fin.ext e2]
      have := pow_pos (abs_pos.2 hb0) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg a]
    · have := pow_pos (abs_pos.2 h0) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg b]
  obtain ⟨k, hk⟩ := hdiv
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hk1 : 0 < k := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hk2 : k < 3 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hk3 : k = 1 ∨ k = 2 := by omega
  rcases hk3 with rfl | rfl
  · exact ⟨b, a, by linarith⟩
  ·
    have hae : Even a := by
      have h2 : Even (a ^ 2) := ⟨(p : ℤ) - b ^ 2, by linarith⟩
      exact (Int.even_pow.1 h2).1
    obtain ⟨c, hc⟩ := hae
    rw [hc] at hk
    have e : (c + c) ^ 2 = 4 * c ^ 2 := by ring
    exact ⟨c, b, by linarith⟩

lemma norm_product {m n : ℕ} (hm : ∃ x y : ℤ, (m:ℤ) = 2*x^2+y^2)
    (hn : ∃ x y : ℤ, (n:ℤ) = 2*x^2+y^2) :
    ∃ x y : ℤ, ((m*n:ℕ):ℤ) = 2*x^2+y^2 := by
  obtain ⟨a,b,ha⟩ := hm
  obtain ⟨c,d,hc⟩ := hn
  exact ⟨a*d+b*c,b*d-2*a*c,by rw [Nat.cast_mul, ha, hc]; ring⟩

lemma norm_criterion (m : ℕ) (hm : 0 < m)
    (hf : ∀ p ∈ m.primeFactors, (p%8 = 5 ∨ p%8 = 7) → Even (m.factorization p)) :
    ∃ a b : ℕ, m = a^2 + 2*b^2 := by
  let P := fun j : ℕ => ∃ x y : ℤ, (j:ℤ) = 2*x^2+y^2
  have pone : P 1 := ⟨0,1,by norm_num⟩
  have he : P m := by
    rw [Nat.prod_primeFactors_coe_pow_factorization hm.ne']
    apply Finset.prod_induction _ P (fun _ _ => norm_product) pone
    rintro ⟨p,hp⟩ _
    change P (p ^ m.factorization p)
    by_cases hb : p%8 = 5 ∨ p%8 = 7
    · obtain ⟨s,hs⟩ := hf p hp hb
      exact ⟨0,(p:ℤ)^s,by rw [hs,pow_add]; push_cast; ring⟩
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hp' : P p := by
      rcases hpr.eq_two_or_odd with hh | hh
      · rw [hh]
        exact ⟨1,0,by norm_num⟩
      · exact exists_rep hpr (by omega)
    suffices ∀ j : ℕ, P (p^j) from this _
    intro j
    induction j with
    | zero => simpa only [pow_zero] using pone
    | succ j ih =>
      rw [pow_succ]
      exact norm_product ih hp'
  obtain ⟨x,y,hxy⟩ := he
  refine ⟨y.natAbs,x.natAbs,?_⟩
  apply Int.ofNat_inj.mp
  push_cast
  simpa only [add_comm, sq_abs] using hxy

lemma one_gap (m a b : ℕ) (h : a^2+2*b^2+1 = 2*m) : ∃ y : ℕ, (y+1)^2+y^2+b^2 = m := by
  have ho : Odd a := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp (by rw [Nat.odd_iff]; omega)
  obtain ⟨y,rfl⟩ := ho
  exact ⟨y,by nlinarith⟩
lemma one_shift (s : List ℕ) (f : ℕ → ℕ) (r n : ℕ)
    (h : (s.foldl (fun v i => v ||| (r <<< f i)) (0 : ℕ)).testBit n = true) :
    ∃ m i : ℕ, r.testBit m = true ∧ n = m + f i := by
  suffices ∀ b : ℕ, (s.foldl (fun v i => v ||| (r <<< f i)) b).testBit n = true →
      b.testBit n = true ∨ ∃ m i : ℕ, r.testBit m = true ∧ n = m + f i by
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
      · exact .inr ⟨n-f i, i, hr, by omega⟩
    · exact .inr h'

lemma shifted_even (s : List ℕ) (r n : ℕ)
    (h : (s.foldl (fun v j => v ||| ((r >>> (2*4^j)) <<< (4*4^j))) (0 : ℕ)).testBit n = true) :
    ∃ m j : ℕ, r.testBit m = true ∧ 2*4^j ≤ m ∧ n = m + 2*4^j := by
  suffices ∀ b : ℕ,
      (s.foldl (fun v j => v ||| ((r >>> (2*4^j)) <<< (4*4^j))) b).testBit n = true →
        b.testBit n = true ∨ ∃ m j : ℕ, r.testBit m = true ∧ 2*4^j ≤ m ∧ n = m + 2*4^j by
    exact (this 0 h).resolve_left (by simp)
  clear h
  induction s with
  | nil => exact fun b h => .inl h
  | cons j s ih =>
    intro b h
    rcases ih _ (show (s.foldl _ (b ||| ((r >>> (2*4^j)) <<< (4*4^j)))).testBit n = true from h)
        with h' | h'
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
        decide_eq_true_eq, Nat.testBit_shiftRight] at h'
      rcases h' with h' | ⟨hi,hr⟩
      · exact .inl h'
      · exact .inr ⟨_, j, hr, by omega, by omega⟩
    · exact .inr h'

lemma mask_gap (a b c d M : ℕ) (hp :
    let X := (List.range a).foldl (fun v i => v ||| (1 <<< ((i+1)^2+i^2))) (0 : ℕ)
    let Y := (List.range a).foldl (fun v i => v ||| (1 <<< (2*i^2))) (0 : ℕ)
    let E := (List.range b).foldl (fun v j => v ||| ((Y >>> (2*4^j)) <<< (4*4^j))) (0 : ℕ)
    let Z := (List.range c).foldl (fun v i => v ||| ((X ||| E) <<< i^2)) (0 : ℕ)
    let V := (List.range d).foldl (fun v i => v ||| (Z <<< i^4)) (0 : ℕ)
    (V ||| 1) % 2^M = 2^M-1)
    {n : ℕ} (hn : 0 < n) (hs : n < M) :
    ∃ w x y z k : ℕ, x = y+2^k ∧ w^4+x^2+y^2+z^2 = n := by
  have h := congrArg (fun v : ℕ => v.testBit n) hp
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hs, decide_true,
    Bool.true_and, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  case inr =>
    change (2^0 : ℕ).testBit n = true at h
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
    omega
  obtain ⟨m,w,h₁,h₂⟩ := one_shift _ (fun i => i^4) _ _ h
  obtain ⟨p,z,h₃,h₄⟩ := one_shift _ (fun i => i^2) _ _ h₁
  rw [Nat.testBit_or, Bool.or_eq_true] at h₃
  rcases h₃ with hu | hv
  · obtain ⟨l,i,h₅,h₆⟩ := one_shift _ (fun i => (i+1)^2+i^2) _ _ hu
    change (2^0 : ℕ).testBit l = true at h₅
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at h₅
    exact ⟨w,i+1,i,z,0,rfl,by omega⟩
  obtain ⟨q,j,hq,hlo,he⟩ := shifted_even _ _ _ hv
  obtain ⟨l,i,h₅,h₆⟩ := one_shift _ (fun i => 2*i^2) _ _ hq
  change (2^0 : ℕ).testBit l = true at h₅
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at h₅
  have hj : (2^j)^2 = (4:ℕ)^j := by rw [← pow_mul, mul_comm, pow_mul]; rfl
  have hi : 2^j ≤ i := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le hi
  refine ⟨w,y+2^(j+1),y,z,j+1,rfl,?_⟩
  have heq : (y+2^(j+1))^2+y^2 = 2*i^2 + 2*4^j := by rw [hy,← hj,pow_succ]; ring
  omega

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
lemma small_gap {n : ℕ} (hn : 0 < n) (hs : n < 2750000) :
    ∃ w x y z k : ℕ, x = y+2^k ∧ w^4+x^2+y^2+z^2 = n :=
  mask_gap 900 11 1480 42 2750000 (by decide +kernel) hn hs

lemma gap_reduce (n c : ℕ)
    (step : let Bad := fun m : ℕ => ∃ p ∈ m.primeFactors, (p%8=5 ∨ p%8=7) ∧ ¬ Even (m.factorization p)
    (∀ w : ℕ, c*w^4 < n → Bad (2*(n-c*w^4)-1)) →
    (∀ w : ℕ, c*w^4+2 ≤ n → IsSquare (n-(c*w^4+2)) ∨ Bad (n-(c*w^4+2))) →
    ∃ w a b j : ℕ, 2^j ≤ b ∧ n = c*w^4+a^2+2*b^2+2*4^j) :
    ∃ w x y z k : ℕ, x = y+2^k ∧ c*w^4+x^2+y^2+z^2 = n := by
  let Bad := fun m : ℕ => ∃ p ∈ m.primeFactors, (p%8=5 ∨ p%8=7) ∧ ¬ Even (m.factorization p)
  have norm (m : ℕ) (hm : m > 0) (hb : ¬ Bad m) : ∃ a b : ℕ, m = a^2+2*b^2 := by
    apply norm_criterion m hm
    intro p hp h
    by_contra ho
    exact hb ⟨p,hp,h,ho⟩
  by_cases hs : ∀ w : ℕ, c*w^4 < n → Bad (2*(n-c*w^4)-1)
  case neg =>
    push Not at hs
    obtain ⟨w,hw,hb⟩ := hs
    obtain ⟨a,b,hab⟩ := norm _ (by omega) hb
    obtain ⟨y,hy⟩ := one_gap (n-c*w^4) a b (by omega)
    exact ⟨w,y+1,y,b,0,rfl,by omega⟩
  by_cases he : ∀ w : ℕ, c*w^4+2 ≤ n → IsSquare (n-(c*w^4+2)) ∨ Bad (n-(c*w^4+2))
  case neg =>
    push Not at he
    obtain ⟨w,hw,hn,hb⟩ := he
    have hpos : 0 < n-(c*w^4+2) := by
      by_contra! h
      exact hn ⟨0, by omega⟩
    obtain ⟨a,b,hab⟩ := norm _ hpos hb
    have hne : b ≠ 0 := by
      rintro rfl
      exact hn ⟨a, by simpa [sq] using hab⟩
    obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b by omega)
    refine ⟨w,y+2,y,a,1,rfl,?_⟩
    have hh : (y+2)^2+y^2 = 2*b^2+2 := by rw [hy]; ring
    omega
  obtain ⟨w,a,b,j,hb,hn⟩ := step hs he
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le hb
  refine ⟨w,y+2^(j+1),y,a,j+1,rfl,?_⟩
  have hj : (2^j)^2 = (4:ℕ)^j := by rw [← pow_mul, mul_comm, pow_mul]; rfl
  rw [hn,hy,← hj,pow_succ]
  ring

def H1 : Prop :=
  ∀ n : ℕ, 2750000 ≤ n → ¬ 8 ∣ n →
    let Bad := fun m : ℕ => ∃ p ∈ m.primeFactors, (p%8=5 ∨ p%8=7) ∧ ¬ Even (m.factorization p)
    (∀ w : ℕ, 1*w^4 < n → Bad (2*(n-1*w^4)-1)) →
    (∀ w : ℕ, 1*w^4+2 ≤ n → IsSquare (n-(1*w^4+2)) ∨ Bad (n-(1*w^4+2))) →
    ∃ w a b j : ℕ, 2^j ≤ b ∧ n = 1*w^4+a^2+2*b^2+2*4^j

def H2 : Prop :=
  ∀ n : ℕ, 687500 ≤ n → n % 4 = 2 →
    let Bad := fun m : ℕ => ∃ p ∈ m.primeFactors, (p%8=5 ∨ p%8=7) ∧ ¬ Even (m.factorization p)
    (∀ w : ℕ, 4*w^4 < n → Bad (2*(n-4*w^4)-1)) →
    (∀ w : ℕ, 4*w^4+2 ≤ n → IsSquare (n-(4*w^4+2)) ∨ Bad (n-(4*w^4+2))) →
    ∃ w a b j : ℕ, 2^j ≤ b ∧ n = 4*w^4+a^2+2*b^2+2*4^j

theorem main : H1 → H2 → OMA.R_oeis_a350021_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂
  suffices ∀ n : ℕ, 0 < n → ∃ w x y z k : ℕ, x = y+2^k ∧ w^4+x^2+y^2+z^2 = n by
    exact fun n hn => this n (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases lt_or_ge n 2750000 with hs | hs
    · exact small_gap hn hs
    by_cases hd : 16 ∣ n
    · obtain ⟨m,rfl⟩ := hd
      obtain ⟨w,x,y,z,k,hx,he⟩ := ih m (by omega) (by omega)
      refine ⟨2*w,4*x,4*y,4*z,k+2,?_,?_⟩
      · rw [hx, pow_add]; ring
      · rw [← he]; ring
    by_cases he : 8 ∣ n
    · have hn4 : n = 4*(n/4) := by omega
      obtain ⟨w,x,y,z,k,hx,ht⟩ := gap_reduce (n/4) 4 (h₂ _ (by omega) (by omega))
      refine ⟨2*w,2*x,2*y,2*z,k+1,?_,?_⟩
      · rw [hx,pow_succ]; ring
      · calc
          _ = 4*(4*w^4+x^2+y^2+z^2) := by ring
          _ = n := by rw [ht,← hn4]
    · simpa only [one_mul] using gap_reduce n 1 (h₁ n hs he)

end OMA.R_oeis_a350021_R1_H2_R1_H2_R1_H2_R1_H2_R1
