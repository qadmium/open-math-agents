import OMAReductions.R_oeis_a373646_R1_H2_R1

-- Reduction oeis-a373646.R1.H2.R1.H2.R1 of step oeis-a373646.R1.H2.R1.H2
-- Credit: @qadmium

namespace OMA.R_oeis_a373646_R1_H2_R1_H2_R1

open OMA.S_oeis_a373646 OMA.R_oeis_a373646_R1_H2_R1

lemma twice_lower {m : ℕ} (hm : IsPractical m) :
    2*m ≤ (∑ i ∈ m.divisors, i) + 1 := by
  have pos := hm.1
  obtain ⟨s,sub,hs⟩ := hm.2 (m-1) (by omega)
  have h : m ∉ s := by
    intro he
    have := Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) he
    omega
  have ins : insert m s ⊆ m.divisors :=
    Finset.insert_subset (Nat.mem_divisors_self _ pos.ne') sub
  have e := Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) ins
  rw [Finset.sum_insert h,hs] at e
  omega

lemma extend_small {m n : ℕ} (hm : IsPractical m) (hn : 0 < n) (le : n ≤ 2*m) :
    IsPractical (m*n) :=
  practical_mul hm hn (le.trans (twice_lower hm))

lemma extend_square {m p : ℕ} (hm : IsPractical m) (hp : 0 < p) (le : p ≤ 2*m) :
    IsPractical (m*p^2) := by
  rw [pow_two,← mul_assoc]
  exact extend_small (extend_small hm hp le) hp
    (le.trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ hp)))

lemma small_primes (e y : ℕ) (hy : 0 < y)
    (hp : ∀ q : ℕ, q.Prime → q ∣ y → q ≤ 2*2^e) : IsPractical (2^e*y) := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases h : y = 1
    · simpa only [h,mul_one] using practical_two_pow e
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd h
    have le := hp q hq hd
    obtain ⟨z,rfl⟩ := hd
    have hz : 0 < z := Nat.pos_of_mul_pos_left hy
    have shorter := ih z (by nlinarith [hq.two_le]) hz
      (fun r hr hdiv => hp r hr (dvd_mul_of_dvd_right hdiv q))
    rw [mul_comm q,← mul_assoc]
    exact extend_small shorter hq.pos
      (le.trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ hz)))

lemma sigma_scaled (e z : ℕ) (h : Nat.Coprime 2 z) :
    (∑ i ∈ (2^e*z).divisors, i) = (2*2^e-1) * ∑ i ∈ z.divisors, i := by
  have cop := Nat.Coprime.pow_left e h
  have hmul := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime cop
  simp only [ArithmeticFunction.sigma_apply,pow_one] at hmul
  rw [hmul,Nat.sum_divisors_prime_pow Nat.prime_two,Nat.geomSum_eq (by decide),pow_succ]
  simp only [Nat.reduceSub,Nat.div_one]
  rw [mul_comm (2^e) 2]

lemma times_nine (e : ℕ) (he : 6 ≤ 2^e) (y : ℕ) (hy : 0 < y) (hi : y < 24*2^e) :
    IsPractical (2^e*3^2*y) := by
  have hp := extend_square (practical_two_pow e) (by decide : 0 < 3) (by omega)
  apply practical_mul hp hy
  rw [sigma_scaled e _ (by decide),show (∑ i ∈ (3^2 : ℕ).divisors, i) = 13 by decide]
  omega

lemma val_poly (z : ℕ) : z*(8*z-7)+7*z = 8*z*z := by
  cases z with
  | zero => simp
  | succ z =>
    rw [mul_comm 7,← mul_add,Nat.sub_add_cancel (by omega : 7 ≤ 8*(z+1))]; ring

lemma delta_once (x t p : ℕ) (hx : x < t*p)
    (root : 16*x ≡ 7 [MOD p]) :
    ∃ h : ℕ, h < 24*t ∧ h%2=1 ∧ (x+t*p)*(8*(x+t*p)-7) = x*(8*x-7) + t*p^2*h := by
  have ht : 0 < t*p := by omega
  have eq : 7 ≡ 16*x+8*t*p [MOD p] := by
    apply root.symm.trans
    apply (Nat.modEq_iff_dvd' (by omega : 16*x ≤ 16*x+8*t*p)).mpr
    rw [Nat.add_sub_cancel_left]; exact dvd_mul_left _ _
  obtain ⟨h,he⟩ := (Nat.modEq_iff_dvd' (by nlinarith only [ht,Nat.zero_le x] :
    7 ≤ 16*x+8*t*p)).mp eq
  have h1 : p*h+7 = 16*x+8*t*p := by
    rw [← he,Nat.sub_add_cancel (by nlinarith only [ht,Nat.zero_le x])]
  refine ⟨h,?_,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := p)
    nlinarith only [h1,hx]
  · by_contra hh
    have : 2 ∣ h := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨j,rfl⟩ := this
    rw [show p*(2*j) = 2*(p*j) by ring,show 8*t*p=8*(t*p) by ring] at h1
    omega
  · have E := congrArg (fun a => t*p*a) h1
    nlinarith only [E,val_poly (x+t*p),val_poly x]

lemma lift_out (n p : ℕ) (y : ℕ) (hy : 0 < y)
    (e x : ℕ) (hx : x < 2^e*p) (hr : 16*x ≡ 7 [MOD p])
    (he : n = x*(8*x-7) + 2^e*p^2*y) :
    ∃ e x y : ℕ, x < 2^e*p ∧ 16*x ≡ 7 [MOD p] ∧ 0 < y ∧ y%2=1 ∧ y < 24*2^e ∧
      n = x*(8*x-7) + 2^e*p^2*y ∧ n ≤ (x+2^e*p)*(8*(x+2^e*p)-7) := by
  induction y using Nat.strong_induction_on generalizing e x with
  | h y ih =>
    by_cases even : y%2=0
    · obtain ⟨z,ez⟩ := Nat.dvd_of_mod_eq_zero even
      exact ih z (by omega) (by omega) (e+1) x
        (by rw [pow_succ]; nlinarith only [hx,Nat.zero_le x]) hr
        (by rw [he,ez,pow_succ]; ring)
    obtain ⟨h,hh,ho,hv⟩ := delta_once x (2^e) p hx hr
    by_cases hsmall : y ≤ h
    · exact ⟨e,x,y,hx,hr,hy,by omega,by omega,he,by
        rw [he,hv]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hsmall) _⟩
    have hr' : 16*(x+2^e*p) ≡ 7 [MOD p] := by
      rw [mul_add,← mul_assoc 16 (2^e) p]
      exact (Nat.ModEq.add_left (16*x) (show (16*(2^e)*p) ≡ 0 [MOD p] by
        exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _))).trans (by simpa using hr)
    let z := (y-h)/2
    have ez : y = h + 2*z := by dsimp [z]; omega
    exact ih z (by omega) (by omega) (e+1) (x+2^e*p)
      (by rw [pow_succ]; nlinarith only [hx]) hr'
      (by rw [he,hv,ez,pow_succ]; ring)

lemma init_root (n p : ℕ) (hp : 0 < p) (hd : p^2 ∣ 32*n+49) :
    ∃ x < p, 16*x ≡ 7 [MOD p] ∧ x*(8*x-7) ≡ n [MOD p^2] := by
  have hn : Nat.Coprime 32 (32*n+49) := by
    rw [Nat.add_comm,Nat.coprime_add_mul_left_right]; decide
  have cop := Nat.Coprime.of_dvd_right ((show p ∣ p^2 by rw [pow_two]; exact dvd_mul_right ..).trans hd) hn
  let : NeZero p := ⟨hp.ne'⟩
  let inv := ZMod.unitOfCoprime 16 (Nat.Coprime.of_dvd_left (by decide : 16 ∣ 32) cop)
  let x := (↑inv⁻¹*7 : ZMod p).val
  have hx : 16*x ≡ 7 [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    dsimp only [x]; push_cast; rw [ZMod.natCast_zmod_val]
    change (inv:ZMod p)*(↑inv⁻¹*7)=7
    rw [←mul_assoc,Units.mul_inv,one_mul]
  exact ⟨x,ZMod.val_lt _,hx,lift_square n p x cop hx hd⟩

lemma start_lift (n p x : ℕ) (hx : x < p) (hr : 16*x ≡ 7 [MOD p])
    (hc : x*(8*x-7) ≡ n [MOD p^2]) (hlt : x*(8*x-7) < n) :
    ∃ e x y : ℕ, x < 2^e*p ∧ 16*x ≡ 7 [MOD p] ∧ 0 < y ∧ y%2=1 ∧ y < 24*2^e ∧
      n = x*(8*x-7) + 2^e*p^2*y ∧ n ≤ (x+2^e*p)*(8*(x+2^e*p)-7) := by
  obtain ⟨y,he⟩ := (Nat.modEq_iff_dvd' hlt.le).mp hc
  have hy : 0 < y := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at he
    omega
  apply lift_out n p y hy 0 x _ hr
  · simp only [pow_zero,one_mul]; omega
  · simpa using hx

lemma nine_case (n : ℕ) (hn : 8541224 < n) (h : 9 ∣ 32*n+49) : IsRepresentable n := by
  obtain ⟨x,hx,hr,hc⟩ := init_root n 3 (by decide) h
  have hlt : x*(8*x-7)<n := by nlinarith [val_poly x]
  obtain ⟨e,k,y,hk,_,hy,_,ht,he,hb⟩ := start_lift n 3 x hx hr hc hlt
  have hl : 6 ≤ 2^e := by
    by_contra! hs
    have l : k+2^e*3 ≤ 30 := by omega
    nlinarith only [Nat.pow_le_pow_left l 2, hb, val_poly (k+2^e*3),hn,Nat.zero_le (k+2^e*3)]
  exact ⟨_,k,times_nine e hl y hy ht,by rw [eighteen]; omega⟩

lemma binary_short (n : ℕ) (hn : 8541224 < n) :
    ∃ e x y : ℕ, 6 ≤ 2^e ∧ x < 2^e ∧ 0 < y ∧ y%2=1 ∧ y+23 ≤ 24*2^e ∧
      n = x*(8*x-7) + 2^e*y ∧ n ≤ (x+2^e)*(8*(x+2^e)-7) := by
  obtain ⟨e,x,y,hx,_,hy,ho,_,he,hb⟩ := lift_out n 1 n (by omega) 0 0 (by decide) (by decide) (by simp)
  simp only [one_pow,mul_one] at hx he hb
  have hl : 6 ≤ 2^e := by
    by_contra! hs
    have l : x+2^e ≤ 10 := by omega
    nlinarith only [Nat.pow_le_pow_left l 2,hb,val_poly (x+2^e),hn,Nat.zero_le (x+2^e)]
  refine ⟨e,x,y,hl,hx,hy,ho,?_,he,hb⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^e by positivity)
  have le := Nat.mul_le_mul_left (2^e) (show x+1 ≤ 2^e by omega)
  nlinarith only [le,he,hb,val_poly (x+2^e),val_poly x]

lemma short_composite (e y : ℕ) (he : 6 ≤ 2^e) (hy : 0 < y) (ho : y%2=1)
    (hs : y+23 ≤ 24*2^e) (hc : ¬ y.Prime) : IsPractical (2^e*y) := by
  by_cases one : y = 1
  · rw [one,mul_one]; exact practical_two_pow e
  have hq := Nat.minFac_prime one
  have sq := Nat.minFac_sq_le_self hy hc
  have le : y.minFac ≤ 2*2^e := by
    by_contra! h
    nlinarith only [he,hs,sq,Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)]
  have big : 3 ≤ y.minFac := by
    have h := Nat.minFac_dvd y
    by_contra! bad
    rw [show y.minFac=2 by have := hq.two_le; omega] at h
    have := Nat.mod_eq_zero_of_dvd h
    omega
  generalize heq : y.minFac = q at *
  have dvd : q ∣ y := heq ▸ Nat.minFac_dvd y
  obtain ⟨r,er⟩ := dvd
  have hr : 0 < r := Nat.pos_of_mul_pos_left (er ▸ hy : 0 < q*r)
  have hp := extend_small (practical_two_pow e) hq.pos le
  rw [er,← mul_assoc]
  by_cases h3 : q = 3
  · subst h3
    apply practical_mul hp hr
    rw [sigma_scaled e _ (by decide),show (∑ i ∈ (3 : ℕ).divisors, i) = 4 by decide]
    omega
  apply extend_small hp hr
  have b4 : 4 ≤ q := by omega
  have rbound : 4*r ≤ y := er.symm ▸ Nat.mul_le_mul_right r b4
  nlinarith only [hs,rbound,Nat.mul_le_mul_left (2^e) b4,Nat.zero_le (2^e)]

lemma gap_suffices (m : ℕ) (hm : 0 < m)
    (gap : ∀ d : ℕ, d ∣ m → 1 < d → d.minFac ≤ (∑ i ∈ (m/d).divisors, i) + 1) :
    IsPractical m := by
  have aux (d : ℕ) : ∀ a : ℕ, m = a*d → IsPractical a → IsPractical m := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro a eq ha
      have pos : 0 < d := Nat.pos_of_mul_pos_left (eq ▸ hm : 0 < a*d)
      by_cases h1 : d = 1
      · simpa only [eq,h1,mul_one] using ha
      have bound := gap d ⟨a,by rw [eq,mul_comm]⟩ (by omega)
      rw [Nat.div_eq_of_eq_mul_left pos eq] at bound
      have hp := Nat.minFac_prime h1
      have next := practical_mul ha hp.pos bound
      have hd := Nat.mul_div_cancel' (Nat.minFac_dvd d)
      apply ih (d/d.minFac) _ (a*d.minFac) _ next
      · nlinarith [hp.two_le]
      · rw [mul_assoc,hd,eq]
  exact aux m 1 (by simp) practical_one

lemma tiny_core (n p u x : ℕ) (hn : 8541224 < n) (hp : 5 ≤ p)
    (he : 32*n+49 = p^2*u) (hx : x < p) (hr : 16*x ≡ 7 [MOD p])
    (hlt : n ≤ x*(8*x-7)) : u ≤ 225 := by
  have pos : 0 < x := by
    by_contra! h
    rw [show x=0 by omega,zero_mul] at hlt
    omega
  obtain ⟨b,hb⟩ := (Nat.modEq_iff_dvd' (by omega : 7 ≤ 16*x)).mp hr.symm
  have h : p*b+7=16*x := by omega
  have h15 : b ≤ 15 := by
    by_contra! bad
    nlinarith only [h,hx,Nat.mul_le_mul_left p (show 16 ≤ b by omega)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p^2 by positivity)
  have hj := congrArg (fun a : ℕ => a^2) h
  have hpb := Nat.mul_le_mul_left (p^2) (Nat.pow_le_pow_left h15 2)
  nlinarith only [he,hlt,hj,hpb,val_poly x,h]

lemma prime_bound (n p : ℕ) (hp : p.Prime) (hd : p^2 ∣ 32*n+49)
    (h9 : ¬9 ∣ 32*n+49) : 5 ≤ p := by
  by_contra! h
  have := hp.two_le
  interval_cases p
  · omega
  · exact h9 hd
  · revert hp; decide

lemma small_core_free (n p u : ℕ) (hn : 8541224 < n)
    (range : ∀ d : ℕ, d^2 ∣ 32*n+49 → 5 ≤ d → n < 8*d^4)
    (he : 32*n+49 = p^2*u) (hu : u ≤ 225) (h9 : ¬9 ∣ 32*n+49) :
    Squarefree u := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro d hd hdd
  have hx : d^2 ∣ 32*n+49 := by rw [he,pow_two d]; exact dvd_mul_of_dvd_right hdd _
  have pos : 0 < u := Nat.pos_of_mul_pos_left (show 0 < p^2*u by rw [← he]; omega)
  have le := Nat.le_of_dvd pos hdd
  have dl : d ≤ 15 := by nlinarith
  have high := range d hx (prime_bound n d hd hx h9)
  have := Nat.pow_le_pow_left dl 4
  omega

lemma many_factors (n p e k y : ℕ) (hp : 5 ≤ p) (hy : 0 < y)
    (hs : y < 24*2^e) (eq : n = k*(8*k-7)+2^e*p^2*y)
    (easy : p ≤ 2*2^e ∨
       (p ≤ 2*(2^e*y) ∧ ∀ r : ℕ, r.Prime → r ∣ y → r ≤ 2*2^e)) :
    IsRepresentable n := by
  refine ⟨2^e*p^2*y,k,?_,by rw [eighteen]; omega⟩
  rcases easy with h | ⟨h,hq⟩
  · apply extend_small (extend_square (practical_two_pow e) (by omega) h) hy
    have h25 := Nat.pow_le_pow_left hp 2
    nlinarith only [hs,Nat.mul_le_mul_left (2^e) h25,Nat.zero_le (2^e)]
  · rw [mul_right_comm]
    exact extend_square (small_primes e y hy hq) (by omega) h

def H1 : Prop :=
  ∀ n e x q p u : ℕ, 8541224 < n → 6 ≤ 2^e → x < 2^e → q.Prime →
    2*2^e < q → q+23 ≤ 24*2^e → n = x*(8*x-7) + 2^e*q →
    n ≤ (x+2^e)*(8*(x+2^e)-7) → (¬9 ∣ 32*n+49) →
    p.Prime → 5 ≤ p → n < 8*p^4 → 32*n+49 = p^2*u →
    u ≤ 225 → Squarefree u →
    ∃ k < x+2^e, k ≠ x ∧ k*(8*k-7) < n ∧
      ∀ d : ℕ, d ∣ n-k*(8*k-7) → 1 < d →
        d.minFac ≤ (∑ i ∈ ((n-k*(8*k-7))/d).divisors, i) + 1

def H2 : Prop :=
  ∀ n e x q p u : ℕ, 8541224 < n → 6 ≤ 2^e → x < 2^e → q.Prime →
    2*2^e < q → q+23 ≤ 24*2^e → n = x*(8*x-7) + 2^e*q →
    n ≤ (x+2^e)*(8*(x+2^e)-7) → (¬9 ∣ 32*n+49) →
    p.Prime → 5 ≤ p → n < 8*p^4 → 32*n+49 = p^2*u →
    225 < u → ∀ j b y : ℕ, b < 2^j*p → 16*b ≡ 7 [MOD p] →
    0 < y → y%2=1 → y < 24*2^j → n = b*(8*b-7) + 2^j*p^2*y →
    n ≤ (b+2^j*p)*(8*(b+2^j*p)-7) → 2*2^j < p →
    (2*(2^j*y) < p ∨ ∃ r : ℕ, r.Prime ∧ r ∣ y ∧ 2*2^j < r) →
    ∃ k < x+2^e, k ≠ x ∧ k*(8*k-7) < n ∧
      ∀ d : ℕ, d ∣ n-k*(8*k-7) → 1 < d →
        d.minFac ≤ (∑ i ∈ ((n-k*(8*k-7))/d).divisors, i) + 1

theorem main : H1 → H2 → OMA.R_oeis_a373646_R1_H2_R1.H2 := by
  intro small large n hn bad range
  by_cases h9 : 9 ∣ 32*n+49
  · exact nine_case n hn h9
  obtain ⟨e,x,q,he,hx,hq,ho,bound,eq,stop⟩ := binary_short n hn
  by_cases easy : q ≤ 2*2^e
  · exact ⟨_,x,extend_small (practical_two_pow e) hq easy,by rw [eighteen]; omega⟩
  by_cases pr : q.Prime
  case neg =>
    exact ⟨_,x,short_composite e q he hq ho bound pr,by rw [eighteen]; omega⟩
  rw [Nat.squarefree_iff_prime_squarefree] at bad
  push Not at bad
  obtain ⟨p,hp,hd⟩ := bad
  rw [← pow_two] at hd
  have h5 := prime_bound n p hp hd h9
  have high := range p hd h5
  obtain ⟨u,hu⟩ := hd
  have finish (h : ∃ k < x+2^e, k ≠ x ∧ k*(8*k-7) < n ∧
      ∀ d : ℕ, d ∣ n-k*(8*k-7) → 1 < d →
        d.minFac ≤ (∑ i ∈ ((n-k*(8*k-7))/d).divisors, i) + 1) : IsRepresentable n := by
    obtain ⟨k,_,_,hk,hg⟩ := h
    exact ⟨n-k*(8*k-7),k,gap_suffices _ (by omega) hg,by rw [eighteen]; omega⟩
  by_cases tu : u ≤ 225
  · apply finish
    exact small n e x q p u hn he hx pr (by omega) bound eq stop h9 hp h5 high hu tu
      (small_core_free n p u hn range hu tu h9)
  obtain ⟨a,ha,hr,hc⟩ := init_root n p hp.pos ⟨u,hu⟩
  have hlt : a*(8*a-7) < n := by
    by_contra! hf
    exact tu (tiny_core n p u a hn h5 hu ha hr hf)
  obtain ⟨j,b,y,hb,hrb,hy,odd,bs,eb,sb⟩ := start_lift n p a ha hr hc hlt
  by_cases simple : p ≤ 2*2^j ∨
      (p ≤ 2*(2^j*y) ∧ ∀ r : ℕ, r.Prime → r ∣ y → r ≤ 2*2^j)
  · exact many_factors n p j b y h5 hy bs eb simple
  have low : 2*2^j < p := Nat.lt_of_not_ge (fun h => simple (.inl h))
  have hard : 2*(2^j*y) < p ∨ ∃ r : ℕ, r.Prime ∧ r ∣ y ∧ 2*2^j < r := by
    by_contra! h
    exact simple (.inr h)
  apply finish
  exact large n e x q p u hn he hx pr (by omega) bound eq stop h9 hp h5 high hu
    (by omega) j b y hb hrb hy odd bs eb sb low hard

end OMA.R_oeis_a373646_R1_H2_R1_H2_R1
