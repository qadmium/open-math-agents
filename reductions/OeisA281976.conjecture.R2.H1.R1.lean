import OMAReductions.R_OeisA281976_conjecture_R2

-- Reduction OeisA281976.conjecture.R2.H1.R1 of step OeisA281976.conjecture.R2.H1
-- Credit: @qadmium

namespace OMA.R_OeisA281976_conjecture_R2_H1_R1

private lemma one_shift {α : Type} (s : List α) (f : α → ℕ) (r n : ℕ)
    (h : (s.foldl (fun v i => v ||| (r <<< f i)) (0 : ℕ)).testBit n = true) :
    ∃ (m : ℕ) (i : α), i ∈ s ∧ r.testBit m = true ∧ n = m + f i := by
  suffices ∀ b : ℕ, (s.foldl (fun v i => v ||| (r <<< f i)) b).testBit n = true →
      b.testBit n = true ∨ ∃ (m : ℕ) (i : α), i ∈ s ∧ r.testBit m = true ∧ n = m + f i by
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
      · exact .inr ⟨n-f i, i, by simp, hr, by omega⟩
    · obtain ⟨m,j,hj,hb,he⟩ := h'
      exact .inr ⟨m, j, List.mem_cons_of_mem i hj, hb, he⟩

private lemma cert (N : ℕ) (xs ys ts : List ℕ)
    (h : let Z := xs.foldl (fun w i => w ||| (1 <<< i^2)) (0 : ℕ)
         let W := ys.foldl (fun w i => w ||| (Z <<< i^2)) (0 : ℕ)
         let rays := ([1, 2, 5, 26, 36, 50, 90, 145, 226, 260, 356, 626] : List ℕ).product ts
         let R := (rays.filter fun ct => decide (ct.1*ct.2^4 < N)).foldl
           (fun w ct => w ||| (W <<< (ct.1*ct.2^4))) (0 : ℕ)
         R % 2^N = 2^N - 1)
    (n : ℕ) (hn : n < N) : ∃ c ∈ ([1, 2, 5, 26, 36, 50, 90, 145, 226, 260, 356, 626] : List ℕ), ∃ t z w : ℕ, n = c*t^4 + z^2 + w^2 := by
  have he := congrArg (fun r : ℕ => r.testBit n) h
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hn,
    decide_true, Bool.true_and] at he
  let Z := xs.foldl (fun w i => w ||| (1 <<< i^2)) (0 : ℕ)
  let W := ys.foldl (fun w i => w ||| (Z <<< i^2)) (0 : ℕ)
  let rs := (([1, 2, 5, 26, 36, 50, 90, 145, 226, 260, 356, 626] : List ℕ).product ts).filter fun ct => decide (ct.1*ct.2^4 < N)
  obtain ⟨m,⟨c,t⟩,hr,hw,eq⟩ := one_shift rs (fun ct => ct.1*ct.2^4) W n he
  have hc := (List.mem_product.mp (List.mem_filter.mp hr).1).1
  obtain ⟨l,w,_,hz,h2⟩ := one_shift ys (fun i => i^2) Z m hw
  obtain ⟨k,z,_,hk,h3⟩ := one_shift xs (fun i => i^2) 1 l hz
  change (2^0 : ℕ).testBit k = true at hk
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hk
  change n = m + c * t^4 at eq
  exact ⟨c,hc,t,z,w,by omega⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 6500000 in
private lemma finite_case (n : ℕ) (hn : n < 16777216) : ∃ c ∈ ([1, 2, 5, 26, 36, 50, 90, 145, 226, 260, 356, 626] : List ℕ), ∃ t z w : ℕ, n = c*t^4 + z^2 + w^2 := by
  exact cert 16777216 (List.range 4096) (List.range 2900) (List.range 64) (by decide +kernel) n hn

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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cd61d5a6642ed47474b058d98be87a0740364fd4/reductions/oeis-a343391.R2.H2.R1.lean#L208-L221 (via LTS Wiki)
private lemma fourth_same_parity {x y p : ℕ} (pp : p.Prime) (pm : p%4 = 3)
    (hx : x < p) (hy : y < p) (hs : x%2 = y%2) (eq : x^4 ≡ y^4 [MOD p]) : x = y := by
  let _ : Fact p.Prime := ⟨pp⟩
  have e : (x:ZMod p)^4 = (y:ZMod p)^4 := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr eq
  have f (a : ZMod p) : (a^4)^(p/4+1) = a^2 := by
    rw [← pow_mul,show 4*(p/4+1) = p+1 by omega,pow_succ,ZMod.pow_card,pow_two]
  have sq : (x:ZMod p)^2 = (y:ZMod p)^2 := by rw [← f,← f (y:ZMod p),e]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h
  · exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).eq_of_lt_of_lt (by omega) (by omega)
  · have zero : ((x+y:ℕ):ZMod p) = 0 := by rw [Nat.cast_add,h,neg_add_cancel]
    have dv := (ZMod.natCast_eq_zero_iff _ _).mp zero
    obtain ⟨k,hk⟩ := dv
    have hk2 : k < 2 := by
      by_contra! h
      have := Nat.mul_le_mul_left p h
      omega
    interval_cases k <;> simp only [mul_zero, mul_one] at hk <;> omega

private lemma same_row {n c p t u : ℕ} (pp : p.Prime) (pm : p % 4 = 3)
    (hc : ¬ p ∣ c) (ht : t < p) (hu : u < p) (hh : t%2 = u%2)
    (h1 : c*t^4 < n) (h2 : c*u^4 < n)
    (dt : p ∣ n - c*t^4) (du : p ∣ n - c*u^4) : t = u := by
  apply fourth_same_parity pp pm ht hu hh
  have ht' := (Nat.modEq_iff_dvd' h1.le).mpr dt
  have hu' := (Nat.modEq_iff_dvd' h2.le).mpr du
  have hp : Fact p.Prime := ⟨pp⟩
  have hne : (c : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have h := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (ht'.trans hu'.symm)
  rw [Nat.cast_mul,Nat.cast_mul] at h
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mp (mul_left_cancel₀ hne h)

private lemma distinct_primes (n c K : ℕ) (S : Finset ℕ)
    (safe : ∀ p : ℕ, p.Prime → p%4=3 → K < p → ¬ p ∣ c)
    (OK : ∀ t ∈ S, t ≤ K ∧ t%2 = (n/2)%2 ∧ c*t^4 < n ∧
      (n-c*t^4)%4=1 ∧ ∀ p ∈ (n-c*t^4).primeFactors, p%4=3 → p ≤ K →
      Even (padicValNat p (n-c*t^4)))
    (bad : ∀ t ∈ S, ¬ ∃ z w : ℕ, n-c*t^4=z^2+w^2) :
    let D := (∏ t ∈ S, (n-c*t^4)).primeFactors
    2*S.card ≤ (D.filter fun p => p%4=3 ∧ K < p ∧ p^3 ≤ n).card +
      (D.filter fun p => p%4=3 ∧ K < p ∧ n < p^3).card := by
  intro D
  let A (t : ℕ) := (n-c*t^4).primeFactors.filter fun p => p%4=3 ∧ K < p
  have two (t) (ht : t ∈ S) : 2 ≤ (A t).card := by
    obtain ⟨_,_,_,h4,small⟩ := OK t ht
    obtain ⟨p,q,hp,hq,hlt,hp4,hq4,dvd,po,qo⟩ := bad_pair _ h4 (bad t ht)
    have mem (r : ℕ) (hr : r.Prime) (hd : r ∣ n-c*t^4) (h : r%4=3)
        (ro : Odd (padicValNat r (n-c*t^4))) : r ∈ A t := by
      have hr' := Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩
      exact Finset.mem_filter.mpr ⟨hr',h,lt_of_not_ge
        (fun le => Nat.not_even_iff_odd.mpr ro (small r hr' h le))⟩
    rw [← Finset.card_pair hlt.ne]
    apply Finset.card_le_card
    exact Finset.insert_subset (mem p hp (dvd_of_mul_right_dvd dvd) hp4 po)
      (Finset.singleton_subset_iff.mpr (mem q hq (dvd_of_mul_left_dvd dvd) hq4 qo))
  have disj : (S : Set ℕ).PairwiseDisjoint A := by
    intro t ht u hu htu
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨h,pm,hK⟩ := Finset.mem_filter.mp hp
    have pp := Nat.prime_of_mem_primeFactors h
    obtain ⟨htK,hte,htn,_⟩ := OK t ht
    obtain ⟨huK,hue,hun,_⟩ := OK u hu
    exact htu (same_row pp pm (safe p pp pm hK) (htK.trans_lt hK) (huK.trans_lt hK)
      (hte.trans hue.symm) htn hun (Nat.dvd_of_mem_primeFactors h)
        (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1))
  have all : S.biUnion A ⊆ (D.filter fun p => p%4=3 ∧ K < p ∧ p^3 ≤ n) ∪
      (D.filter fun p => p%4=3 ∧ K < p ∧ n < p^3) := by
    intro p hp
    obtain ⟨t,ht,hh⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨h,pm,hK⟩ := Finset.mem_filter.mp hh
    have hD : p ∈ D := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors h,
        (Nat.dvd_of_mem_primeFactors h).trans (Finset.dvd_prod_of_mem (fun i => n-c*i^4) ht),
        Finset.prod_ne_zero_iff.mpr fun i hi => Nat.sub_ne_zero_of_lt (OK i hi).2.2.1⟩
    rcases le_or_gt (p^3) n with h|h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hD,pm,hK,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hD,pm,hK,h⟩)
  calc
    2*S.card = ∑ _ ∈ S, (2:ℕ) := by simp [mul_comm]
    _ ≤ ∑ t ∈ S, (A t).card := Finset.sum_le_sum two
    _ = (S.biUnion A).card := (Finset.card_biUnion disj).symm
    _ ≤ _ := (Finset.card_le_card all).trans (Finset.card_union_le _ _)

def H1 : Prop :=
  ∀ n : ℕ, 16777216 ≤ n → n % 2 = 1 → (∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ n) →
    (∃ p ∈ n.primeFactors, p%4 = 3 ∧ Odd (padicValNat p n)) →
    let K := n.sqrt.sqrt
    let C := ({2,26,50,90,226,626} : Finset ℕ)
    let S (c : ℕ) := (Finset.Icc 1 K).filter fun t =>
      t%2 = (n/2)%2 ∧ c*t^4 < n ∧ (n-c*t^4)%4=1 ∧
      ∀ p ∈ (n-c*t^4).primeFactors, p%4=3 → p ≤ K → Even (padicValNat p (n-c*t^4))
    let D (c : ℕ) := (∏ t ∈ S c, (n-c*t^4)).primeFactors
    3 * (∑ c ∈ C, ((D c).filter fun p => p%4=3 ∧ K < p ∧ p^3 ≤ n).card) ≤
      2 * (∑ c ∈ C, (S c).card)

def H2 : Prop :=
  ∀ n : ℕ, 16777216 ≤ n → n % 2 = 1 → (∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ n) →
    (∃ p ∈ n.primeFactors, p%4 = 3 ∧ Odd (padicValNat p n)) →
    let K := n.sqrt.sqrt
    let C := ({2,26,50,90,226,626} : Finset ℕ)
    let S (c : ℕ) := (Finset.Icc 1 K).filter fun t =>
      t%2 = (n/2)%2 ∧ c*t^4 < n ∧ (n-c*t^4)%4=1 ∧
      ∀ p ∈ (n-c*t^4).primeFactors, p%4=3 → p ≤ K → Even (padicValNat p (n-c*t^4))
    let D (c : ℕ) := (∏ t ∈ S c, (n-c*t^4)).primeFactors
    3 * (∑ c ∈ C, ((D c).filter fun p => p%4=3 ∧ K < p ∧ n < p^3).card) <
      4 * (∑ c ∈ C, (S c).card)

theorem main : H1 → H2 → OMA.R_OeisA281976_conjecture_R2.H1 := by
  intro h₁ h₂ n hn hf
  by_cases small : n < 16777216
  · obtain ⟨c,hc,t,z,w,he⟩ := finite_case n small
    exact ⟨c,hc,t,by omega,Nat.eq_sq_add_sq_iff.mp ⟨z,w,by omega⟩⟩
  by_cases sq : ∃ z w : ℕ, n = z^2+w^2
  · exact ⟨1,by simp,0,by simp,by simpa using Nat.eq_sq_add_sq_iff.mp sq⟩
  obtain ⟨p,hp,h4,hpn,hpo⟩ := first_prime n sq
  have obs : ∃ p ∈ n.primeFactors, p%4 = 3 ∧ Odd (padicValNat p n) :=
    ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpn,by omega⟩,h4,hpo⟩
  let K := n.sqrt.sqrt
  let C := ({2,26,50,90,226,626} : Finset ℕ)
  let S (c : ℕ) := (Finset.Icc 1 K).filter fun t =>
      t%2 = (n/2)%2 ∧ c*t^4 < n ∧ (n-c*t^4)%4=1 ∧
      ∀ p ∈ (n-c*t^4).primeFactors, p%4=3 → p ≤ K → Even (padicValNat p (n-c*t^4))
  let D (c : ℕ) := (∏ t ∈ S c, (n-c*t^4)).primeFactors
  let L (c : ℕ) := ((D c).filter fun p => p%4=3 ∧ K < p ∧ p^3 ≤ n).card
  let U (c : ℕ) := ((D c).filter fun p => p%4=3 ∧ K < p ∧ n < p^3).card
  have lo : 3 * (∑ c ∈ C, L c) ≤ 2 * (∑ c ∈ C, (S c).card) :=
    h₁ n (by omega) hn hf obs
  have hi : 3 * (∑ c ∈ C, U c) < 4 * (∑ c ∈ C, (S c).card) :=
    h₂ n (by omega) hn hf obs
  have hK : 64 ≤ K := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr (by omega))
  by_contra miss
  have each (c : ℕ) (hc : c ∈ C) : 2 * (S c).card ≤ L c + U c := by
    have incl : ∀ c ∈ ({2,26,50,90,226,626} : Finset ℕ),
        0 < c ∧ c ≤ 626 ∧ c ∈ ([1, 2, 5, 26, 36, 50, 90, 145, 226, 260, 356, 626] : List ℕ) := by decide
    obtain ⟨pos,cmax,allowed⟩ := incl c hc
    apply distinct_primes n c K
    · intro r hr h4r hKr hrdiv
      have rb := Nat.le_of_dvd pos hrdiv
      have safe : ∀ d ∈ ({2,26,50,90,226,626} : Finset ℕ),
          ∀ q ∈ Finset.Icc 65 626, q.Prime → q%4=3 → ¬ q ∣ d := by decide +kernel
      exact safe c hc r (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) hr h4r hrdiv
    · intro t ht
      obtain ⟨ht',hh⟩ := Finset.mem_filter.mp ht
      exact ⟨(Finset.mem_Icc.mp ht').2,hh⟩
    · intro t ht hrep
      exact miss ⟨c,allowed,t,(Finset.mem_filter.mp ht).2.2.1.le,Nat.eq_sq_add_sq_iff.mp hrep⟩
  have total := Finset.sum_le_sum each
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at total
  omega

end OMA.R_OeisA281976_conjecture_R2_H1_R1
