import OMAReductions.R_oeis_a282173_R1

-- Reduction oeis-a282173.R1.H1.R1 of step oeis-a282173.R1.H1
-- Credit: @qadmium

namespace OMA.R_oeis_a282173_R1_H1_R1

open OMA.S_oeis_a282173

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

lemma offset_shift (s : List ℕ) (f : ℕ → ℕ) (r L n : ℕ)
    (h : (s.foldl (fun v i => v ||| ((r <<< (f i - L)) >>> (L - f i))) (0 : ℕ)).testBit n = true) :
    ∃ m i : ℕ, i ∈ s ∧ r.testBit m = true ∧ L + n = m + f i := by
  suffices ∀ b : ℕ, (s.foldl (fun v i => v ||| ((r <<< (f i - L)) >>> (L - f i))) b).testBit n = true →
      b.testBit n = true ∨ ∃ m i : ℕ, i ∈ s ∧ r.testBit m = true ∧ L + n = m + f i by
    exact (this 0 h).resolve_left (by simp)
  clear h
  induction s with
  | nil => exact fun b h => .inl h
  | cons i s ih =>
    intro b h
    rcases ih _ (show (s.foldl _ (b ||| ((r <<< (f i - L)) >>> (L - f i)))).testBit n = true from h) with h' | h'
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq] at h'
      rcases h' with h' | ⟨hi,hr⟩
      · exact .inl h'
      · exact .inr ⟨_, i, List.mem_cons_self, hr, by omega⟩
    · obtain ⟨m,j,hj,hm,hn⟩ := h'
      exact .inr ⟨m,j,List.mem_cons_of_mem i hj,hm,hn⟩

lemma exact_division (m : ℕ) : 6*(m*(m+1)*(2*m+1)/6) = m*(m+1)*(2*m+1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h : (m+1)*(m+1+1)*(2*(m+1)+1) = m*(m+1)*(2*m+1) + 6*(m+1)^2 := by ring
    rw [h]
    omega

lemma shift_cover (L B K n : ℕ) (gap : K^2 ≤ B-L)
    (low : L ≤ n) (high : n < B + K*(K+1)*(2*K+1)/6) (hLB : L ≤ B) :
    ∃ k r : ℕ, L ≤ r ∧ r < B ∧ n = r + k*(k+1)*(2*k+1)/6 := by
  induction K with
  | zero => exact ⟨0,n,low,by simpa using high,by simp⟩
  | succ K ih =>
    by_cases h : n < B + K*(K+1)*(2*K+1)/6
    · exact ih ((Nat.pow_le_pow_left (Nat.le_succ K) 2).trans gap) h
    have key : 6*((K+1)*(K+1+1)*(2*(K+1)+1)/6) =
        6*(K*(K+1)*(2*K+1)/6) + 6*(K+1)^2 := by rw [exact_division,exact_division]; ring
    exact ⟨K+1,n-((K+1)*(K+1+1)*(2*(K+1)+1)/6),by omega,by omega,by omega⟩

lemma square_certificate (a b c d e f L N : ℕ) (hp :
    let P := fun i : ℕ => i*(i+1)*(2*i+1)/6
    let X := (List.range a).foldl (fun r i => r ||| (1 <<< P i)) (0 : ℕ)
    let Y := (List.range b).foldl (fun r i => r ||| (X <<< P i)) (0 : ℕ)
    let Z := (List.range c).foldl (fun r i => r ||| (Y <<< P i)) (0 : ℕ)
    let U := (List.range d).foldl (fun r i => r ||| ((Z <<< (P i - L)) >>> (L - P i))) (0 : ℕ)
    let V := (List.range e).foldl (fun r i => r ||| (U <<< P i)) (0 : ℕ)
    let W := (List.range f).foldl (fun r i => r ||| (V <<< P i)) (0 : ℕ)
    W % 2^N = 2^N-1)
    {n : ℕ} (hl : L ≤ n) (hn : n < L+N) :
    ∃ i j k l t u : ℕ, t < e ∧ u < f ∧ n = i*(i+1)*(2*i+1)/6 + j*(j+1)*(2*j+1)/6 +
        k*(k+1)*(2*k+1)/6 + l*(l+1)*(2*l+1)/6 + t*(t+1)*(2*t+1)/6 + u*(u+1)*(2*u+1)/6 := by
  have h := congrArg (fun r : ℕ => r.testBit (n-L)) hp
  have hn' : n - L < N := by omega
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hn',
    decide_true, Bool.true_and] at h
  let P := fun i : ℕ => i*(i+1)*(2*i+1)/6
  obtain ⟨w,u,hu,hw,hnw⟩ := one_shift _ P _ _ h
  obtain ⟨v,t,ht,hv,hwv⟩ := one_shift _ P _ _ hw
  obtain ⟨y,l,_,hy,hvy⟩ := offset_shift _ P _ _ _ hv
  obtain ⟨r,k,_,hr,hyr⟩ := one_shift _ P _ _ hy
  obtain ⟨x,j,_,hx,hrx⟩ := one_shift _ P _ _ hr
  obtain ⟨s,i,_,hs,hxs⟩ := one_shift _ P _ _ hx
  change (2^0 : ℕ).testBit s = true at hs
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hs
  refine ⟨i,j,k,l,t,u,List.mem_range.mp ht,List.mem_range.mp hu,?_⟩
  change n = P i + P j + P k + P l + P t + P u
  omega

lemma finish {a b c d e f n : ℕ}
    (h : n = a*(a+1)*(2*a+1)/6 + b*(b+1)*(2*b+1)/6 + c*(c+1)*(2*c+1)/6 +
        d*(d+1)*(2*d+1)/6 + e*(e+1)*(2*e+1)/6 + f*(f+1)*(2*f+1)/6) :
    ∃ b : Fin 6 → ℕ, (∀ i, IsSquarePyramidal (b i)) ∧ ∑ i, b i = n := by
  let t : Fin 6 → ℕ := ![a,b,c,d,e,f]
  refine ⟨fun i => t i * (t i+1)*(2*t i+1)/6, fun i => ⟨t i, rfl⟩, ?_⟩
  rw [Fin.sum_univ_six]
  exact h.symm

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma pyramid_block (n : ℕ) (h : n < 1154927780307594) :
    ∃ b : Fin 6 → ℕ, (∀ i, IsSquarePyramidal (b i)) ∧ ∑ i, b i = n := by
  by_cases hsmall : n < 909
  · obtain ⟨i,j,k,l,t,u,_,_,he⟩ :=
      square_certificate 4 5 7 8 9 14 0 909 (by decide +kernel) (Nat.zero_le n) hsmall
    exact finish he
  obtain ⟨f,v,hlo,hhi,hv⟩ :=
    shift_cover 909 22897074459 151317 n (by decide) (by omega) h (by decide)
  by_cases hmid : v < 15744273
  · obtain ⟨i,j,k,l,t,u,_,hu,he⟩ :=
      square_certificate 40 74 139 362 25 1 909 15743364 (by decide +kernel) hlo hmid
    have hu' : u = 0 := by omega
    subst u
    simp only [zero_mul,Nat.zero_div,Nat.add_zero] at he
    exact finish (a:=i) (b:=j) (c:=k) (d:=l) (e:=t) (f:=f) (by rw [hv,he])
  obtain ⟨e,r,hl,hr,hvr⟩ :=
    shift_cover 15744273 32500000 4093 v (by decide) (by omega) hhi (by decide)
  obtain ⟨i,j,k,l,t,u,ht,hu,he⟩ :=
    square_certificate 186 255 330 460 1 1 15744273 16755727 (by decide +kernel) hl hr
  have ht' : t = 0 := by omega
  have hu' : u = 0 := by omega
  subst t u
  simp only [zero_mul,Nat.zero_div,Nat.add_zero] at he
  exact finish (a:=i) (b:=j) (c:=k) (d:=l) (e:=e) (f:=f) (by rw [hv,hvr,he])

private lemma first_prime (a : ℕ) (h : ¬ ∃ x y : ℕ, a = x^2 + y^2) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ a ∧ Odd (padicValNat p a) := by
  rw [Nat.eq_sq_add_sq_iff] at h
  push Not at h
  obtain ⟨p,hp,h4,ho⟩ := h
  exact ⟨p, Nat.prime_of_mem_primeFactors hp, h4, Nat.dvd_of_mem_primeFactors hp,
    Nat.not_even_iff_odd.mp ho⟩

private lemma bad_pair (a : ℕ) (ha : a%4 = 1) (h : ¬ ∃ x y : ℕ, a=x^2+y^2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p%4 = 3 ∧ q%4 = 3 ∧ p*q ∣ a ∧
      Odd (padicValNat p a) ∧ Odd (padicValNat q a) := by
  obtain ⟨p,hp,hp4,hpa,hpo⟩ := first_prime a h
  have : Fact p.Prime := ⟨hp⟩
  let e := padicValNat p a
  have hn : a ≠ 0 := by omega
  obtain ⟨b,hb⟩ := (pow_padicValNat_dvd (n := a) (p := p) : p^e ∣ a)
  have hp0 : p^e ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hb0 : b ≠ 0 := by intro he; rw [he, mul_zero] at hb; contradiction
  have hbc : ¬ p ∣ b := by
    have hu : padicValNat p (p^e * b) = e := congrArg (padicValNat p) hb.symm
    rw [padicValNat.mul hp0 hb0, padicValNat.pow, padicValNat.self hp.one_lt, mul_one] at hu
    have he : padicValNat p b = 0 := by omega
    exact (padicValNat.eq_zero_iff.mp he).resolve_left hp.ne_one |>.resolve_left hb0
  have hb4 : b%4 = 3 := by
    have he : p^e%4 = 3 := by
      obtain ⟨t, ht⟩ : Odd e := hpo
      rw [ht, pow_succ, pow_mul]
      have hs : p^2 ≡ 1 [MOD 4] := by rw [Nat.ModEq, Nat.pow_mod, hp4]
      exact ((hs.pow t).mul (show p ≡ 3 [MOD 4] from hp4)).trans
        (by simp only [one_pow, one_mul]; exact Nat.ModEq.refl _)
    rw [hb, Nat.mul_mod, he] at ha
    omega
  have hbne : ¬ ∃ x y : ℕ, b = x^2 + y^2 := by
    rintro ⟨x,y,hxy⟩
    have hs (z : ℕ) : z^2%4 = 0 ∨ z^2%4 = 1 := by
      rw [Nat.pow_mod]
      have : z%4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases z%4 <;> decide
    rw [hxy, Nat.add_mod] at hb4
    have := hs x
    have := hs y
    omega
  obtain ⟨q,hq,hq4,hqb,hqo⟩ := first_prime b hbne
  have hneq : p ≠ q := by rintro rfl; contradiction
  have hqa : q ∣ a := by rw [hb]; exact dvd_mul_of_dvd_right hqb _
  have ho : Odd (padicValNat q a) := by
    have : Fact q.Prime := ⟨hq⟩
    have hqp : ¬ q ∣ p := (Nat.coprime_primes hq hp).mpr (Ne.symm hneq) |>
      hq.coprime_iff_not_dvd.mp
    rw [hb, padicValNat.mul hp0 hb0, padicValNat.pow,
      padicValNat.eq_zero_of_not_dvd hqp, mul_zero, zero_add]
    exact hqo
  have hdiv := ((Nat.coprime_primes hp hq).mpr hneq).mul_dvd_of_dvd_of_dvd hpa hqa
  rcases lt_or_gt_of_ne hneq with lt | gt
  · exact ⟨p,q,hp,hq,lt,hp4,hq4,hdiv,hpo,ho⟩
  · exact ⟨q,p,hq,hp,gt,hq4,hp4,by rw [mul_comm]; exact hdiv,ho,hpo⟩

lemma pyramid_permutation (i e : ℕ) :
    Function.Bijective (fun t : Fin (3^e) =>
      (⟨((3*t.val+i)*(3*t.val+i+1)*(2*(3*t.val+i)+1)/6) % (3^e),
        Nat.mod_lt _ (by positivity)⟩ : Fin (3^e))) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro u v h
  let x := u.val
  let y := v.val
  let T := fun m : ℕ => m*(m+1)*(2*m+1)/6
  have ht : T (3*x+i) ≡ T (3*y+i) [MOD 3^e] := congrArg Fin.val h
  let D := 6*(x^2+x*y+y^2)+(6*i+3)*(x+y)+2*i^2+2*i
  have hxy : 2*T (3*x+i) + y*(3*D+1) = 2*T (3*y+i) + x*(3*D+1) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    dsimp [D, T]
    linear_combination exact_division (3*x+i) - exact_division (3*y+i)
  have hc : (3^e).Coprime (3*D+1) := by
    apply Nat.Coprime.pow_left
    exact Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  have hyx : y * (3*D+1) ≡ x * (3*D+1) [MOD 3^e] :=
    (ht.mul_left 2).add_left_cancel (by rw [hxy])
  exact Fin.ext ((Nat.ModEq.cancel_right_of_coprime hc hyx).eq_of_lt_of_lt v.isLt u.isLt).symm

lemma inverse_family (e : ℕ) :
    ∃ g : ℕ → ℕ → ℕ, ∀ i r : ℕ, r < 3^e → g i r < 3^e ∧
      (3*g i r+i)*(3*g i r+i+1)*(2*(3*g i r+i)+1)/6 % (3^e) = r := by
  classical
  have h (i r : ℕ) : ∃ t : ℕ, t < 3^e ∧
      (3*t+i)*(3*t+i+1)*(2*(3*t+i)+1)/6 % (3^e) = r % (3^e) := by
    obtain ⟨t, ht⟩ := (pyramid_permutation i e).surjective ⟨r % (3^e), Nat.mod_lt _ (by positivity)⟩
    exact ⟨t, t.isLt, congrArg Fin.val ht⟩
  choose g hg using h
  exact ⟨g, fun i r hr => ⟨(hg i r).1, (hg i r).2.trans (Nat.mod_eq_of_lt hr)⟩⟩

lemma pair (m x : ℕ) (hx : x ≤ m) :
    (m+x)*(m+x+1)*(2*(m+x)+1)/6 + (m-x)*(m-x+1)*(2*(m-x)+1)/6 =
    2*(m*(m+1)*(2*m+1)/6) + (2*m+1)*x^2 := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hx
  rw [Nat.add_sub_cancel_left]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6)
  linear_combination exact_division (x+b+x) + exact_division b - 2 * exact_division (x+b)

lemma symmetric_six (m k j r n : ℕ)
    (he : n = 4*(m*(m+1)*(2*m+1)/6) + k*(k+1)*(2*k+1)/6 + j*(j+1)*(2*j+1)/6 + (2*m+1)*r)
    (hs : r ≤ m^2) (hr : r%4=1)
    (hp : ¬ ∃ p : ℕ, p.Prime ∧ p%4 = 3 ∧ p^2 < r ∧ Odd (padicValNat p r)) :
    ∃ b : Fin 6 → ℕ, (∀ i, IsSquarePyramidal (b i)) ∧ ∑ i, b i = n := by
  have h : ∃ x y : ℕ, r = x^2 + y^2 := by
    by_contra h
    obtain ⟨p,q,hp',_,hlt,hmod,_,hd,hodd,_⟩ := bad_pair r hr h
    exact hp ⟨p,hp',hmod,by
      rw [pow_two]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt hp'.pos)
        (Nat.le_of_dvd (by omega) hd),hodd⟩
  obtain ⟨x,y,hxy⟩ := h
  have hx : x ≤ m := by
    by_contra! hh
    have := Nat.pow_lt_pow_left hh (by decide : 2 ≠ 0)
    omega
  have hy : y ≤ m := by
    by_contra! hh
    have := Nat.pow_lt_pow_left hh (by decide : 2 ≠ 0)
    omega
  apply finish (a:=m+x) (b:=m-x) (c:=m+y) (d:=m-y) (e:=k) (f:=j)
  rw [add_assoc (_+_) _ ((m-y)*(m-y+1)*(2*(m-y)+1)/6), pair m x hx, pair m y hy, he, hxy]
  ring

open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, 1154927780307594 ≤ n →
    let P := fun i : ℕ => i*(i+1)*(2*i+1)/6
    let q := 3 ^ Nat.log 27 n
    let m := q / 2
    ∀ g : ℕ → ℕ → ℕ, (∀ i s : ℕ, s < q → g i s < q ∧ P (3*g i s+i) % q = s) →
      let A := fun z : ℕ × ℕ => 4*P m + P z.1
      let J := fun z : ℕ × ℕ => 3*g z.2 ((n-A z)%q) + z.2
      let R := fun z : ℕ × ℕ => (n-A z-P (J z))/q
      let C := ((Finset.range (5*q)) ×ˢ (Finset.range 3)).filter
        (fun z => A z + P (J z) ≤ n ∧ R z ≤ m^2 ∧ R z % 4 = 1)
      q ≤ 1000*C.card

def H2 : Prop :=
  ∀ n : ℕ, 1154927780307594 ≤ n →
    let P := fun i : ℕ => i*(i+1)*(2*i+1)/6
    let q := 3 ^ Nat.log 27 n
    let m := q / 2
    ∀ g : ℕ → ℕ → ℕ, (∀ i s : ℕ, s < q → g i s < q ∧ P (3*g i s+i) % q = s) →
      let A := fun z : ℕ × ℕ => 4*P m + P z.1
      let J := fun z : ℕ × ℕ => 3*g z.2 ((n-A z)%q) + z.2
      let R := fun z : ℕ × ℕ => (n-A z-P (J z))/q
      let C := ((Finset.range (5*q)) ×ˢ (Finset.range 3)).filter
        (fun z => A z + P (J z) ≤ n ∧ R z ≤ m^2 ∧ R z % 4 = 1)
      let D := C.filter (fun z => ∃ p : ℕ, p.Prime ∧ p%4=3 ∧ p^2 < R z ∧ Odd (padicValNat p (R z)))
      (Nat.log 2 q + 1)*D.card ≤ Nat.log 2 q * C.card

theorem main : H1 → H2 → OMA.R_oeis_a282173_R1.H1 := by
  intro h₁ h₂ n
  rcases lt_or_ge n 1154927780307594 with hearly | hn
  · exact pyramid_block n hearly
  let P := fun i : ℕ => i*(i+1)*(2*i+1)/6
  let q := 3 ^ Nat.log 27 n
  let m := q / 2
  have hq : 0 < q := by dsimp [q]; positivity
  have hmq : 2*m+1 = q := by
    have ho : Odd q := Odd.pow (by decide : Odd (3:ℕ))
    rw [Nat.odd_iff] at ho
    omega
  obtain ⟨g,hg⟩ := inverse_family (Nat.log 27 n)
  let A := fun z : ℕ × ℕ => 4*P m + P z.1
  let J := fun z : ℕ × ℕ => 3*g z.2 ((n-A z)%q) + z.2
  let R := fun z : ℕ × ℕ => (n-A z-P (J z))/q
  let C := ((Finset.range (5*q)) ×ˢ (Finset.range 3)).filter
    (fun z => A z + P (J z) ≤ n ∧ R z ≤ m^2 ∧ R z % 4 = 1)
  let D := C.filter (fun z => ∃ p : ℕ, p.Prime ∧ p%4=3 ∧ p^2 < R z ∧ Odd (padicValNat p (R z)))
  have hpos : q ≤ 1000*C.card := h₁ n hn g hg
  have hbd : (Nat.log 2 q + 1)*D.card ≤ Nat.log 2 q * C.card := h₂ n hn g hg
  have hlt : D.card < C.card := by
    by_contra! h
    have := Nat.mul_le_mul_left (Nat.log 2 q) h
    rw [add_mul,one_mul] at hbd
    omega
  obtain ⟨z,hz,hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hs : ¬ ∃ p : ℕ, p.Prime ∧ p%4=3 ∧ p^2 < R z ∧ Odd (padicValNat p (R z)) :=
    fun h => hgood (Finset.mem_filter.mpr ⟨hz,h⟩)
  obtain ⟨_,hle,hsz,hres⟩ := Finset.mem_filter.mp hz
  have hmod : P (J z) % q = (n-A z)%q := (hg z.2 _ (Nat.mod_lt _ hq)).2
  have hdiv : q ∣ n-A z-P (J z) :=
    (Nat.modEq_iff_dvd' (show P (J z) ≤ n-A z by omega)).mp hmod
  have heq : q * R z = n-A z-P (J z) := Nat.mul_div_cancel' hdiv
  apply symmetric_six m z.1 (J z) (R z) n _ hsz hres hs
  change n = A z + P (J z) + (2*m+1)*R z
  rw [hmq,heq]
  omega

end OMA.R_oeis_a282173_R1_H1_R1
