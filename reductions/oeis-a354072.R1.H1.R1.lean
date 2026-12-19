import OMAReductions.R_oeis_a354072_R1

-- Reduction oeis-a354072.R1.H1.R1 of step oeis-a354072.R1.H1
-- Credit: @qadmium

namespace OMA.R_oeis_a354072_R1_H1_R1

open ArithmeticFunction Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b8d7569858cba4a3edea2d629b16db903a6ceed/proofs/oeis-a247822.lean#L30-L31 (via LTS Wiki)
private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  simpa [sum_range_succ, Nat.add_comm] using sigma_one_apply_prime_pow (i := 1) hp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b8d7569858cba4a3edea2d629b16db903a6ceed/proofs/oeis-a247822.lean#L154-L172 (via LTS Wiki)
private lemma geom_even_length {x l e : ℕ} (hx : x % 2 = 1) (hl : 2 ≤ l)
    (h : ∑ i ∈ range l, x ^ i = 2 ^ e) : l % 2 = 0 := by
  have hpar (j : ℕ) : (∑ i ∈ range j, x ^ i) % 2 = j % 2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ]
      have hpow : x ^ j % 2 = 1 := by rw [Nat.pow_mod, hx]; simp
      omega
  have hle : (∑ i ∈ range 2, x ^ i) ≤ (∑ i ∈ range l, x ^ i) :=
    sum_le_sum_of_subset (range_subset_range.mpr hl)
  have he : e ≠ 0 := by
    rintro rfl
    simp [h, sum_range_succ] at hle
    omega
  have hdvd := dvd_pow_self 2 he
  have hh := hpar l
  rw [h] at hh
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b8d7569858cba4a3edea2d629b16db903a6ceed/proofs/oeis-a247822.lean#L174-L181 (via LTS Wiki)
private lemma geom_pair (x c : ℕ) :
    ∑ i ∈ range (2 * c), x ^ i = (1 + x) * ∑ i ∈ range c, (x ^ 2) ^ i := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [show 2 * (c + 1) = (2 * c + 1) + 1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b8d7569858cba4a3edea2d629b16db903a6ceed/proofs/oeis-a247822.lean#L183-L211 (via LTS Wiki)
private lemma prime_pow_sigma_two {p d e : ℕ} (hp : p.Prime) (hodd : Odd p) (hd : d ≠ 0)
    (h : sigma 1 (p ^ d) = 2 ^ e) : d = 1 ∧ p = mersenne e := by
  have hmod := Nat.odd_iff.mp hodd
  have hd1 : d = 1 := by
    by_contra hd1
    rw [sigma_one_apply_prime_pow hp] at h
    have hl := geom_even_length hmod (show 2 ≤ d + 1 by omega) h
    obtain ⟨c, hc⟩ : ∃ c : ℕ, d + 1 = 2 * c := ⟨(d + 1) / 2, by omega⟩
    rw [hc, geom_pair] at h
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro_left _ h)
    have hp2 : (p ^ 2) % 2 = 1 := by rw [Nat.pow_mod, hmod]
    have hce := geom_even_length hp2 (by omega : 2 ≤ c) hi
    obtain ⟨j, hj⟩ : ∃ j : ℕ, c = 2 * j := ⟨c / 2, by omega⟩
    rw [hj, geom_pair] at hi
    obtain ⟨v, -, hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro _ hi)
    have hv2 : 2 ≤ v := by
      by_contra! hlt
      have hp2 := hp.two_le
      interval_cases v <;> norm_num at hv <;> nlinarith
    have h4 : 4 ∣ 1 + p ^ 2 := by
      rw [hv]
      exact pow_dvd_pow 2 hv2
    obtain ⟨t, rfl⟩ := hodd
    have hid : 1 + (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 2 := by ring
    omega
  refine ⟨hd1, ?_⟩
  rw [hd1, pow_one, sigma_prime hp] at h
  unfold mersenne
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b8d7569858cba4a3edea2d629b16db903a6ceed/proofs/oeis-a247822.lean#L213-L243 (via LTS Wiki)
private lemma mersenne_factors {n e : ℕ} (hodd : Odd n) (h : sigma 1 n = 2 ^ e) :
    ∃ E : Finset ℕ, (∀ i ∈ E, (mersenne i).Prime ∧ mersenne i ∣ n) ∧
      n = ∏ i ∈ E, mersenne i := by
  induction n using Nat.recOnPrimeCoprime generalizing e with
  | zero => simp at hodd
  | prime_pow p d hp =>
    rcases eq_or_ne d 0 with rfl | hd
    · exact ⟨∅, by simp⟩
    · have hpo : Odd p := (Nat.odd_pow_iff hd).mp hodd
      obtain ⟨rfl, hpEq⟩ := prime_pow_sigma_two hp hpo hd h
      refine ⟨{e}, ?_, by simpa⟩
      intro i hi
      rw [mem_singleton] at hi
      subst i
      simpa only [← hpEq, pow_one] using And.intro hp (dvd_refl p)
  | coprime a b _ _ hab iha ihb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab] at h
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro _ h)
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro_left _ h)
    have hpar := Nat.odd_mul.mp hodd
    obtain ⟨E, hE, hEa⟩ := iha hpar.1 hi
    obtain ⟨F, hF, hFb⟩ := ihb hpar.2 hj
    have hdis : Disjoint E F := by
      rw [disjoint_left]
      intro i hiE hiF
      exact (hE i hiE).1.ne_one (Nat.eq_one_of_dvd_coprimes hab (hE i hiE).2 (hF i hiF).2)
    refine ⟨E ∪ F, ?_, by rw [prod_union hdis, ← hEa, ← hFb]⟩
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact ⟨(hE i hi).1, dvd_mul_of_dvd_left (hE i hi).2 b⟩
    · exact ⟨(hF i hi).1, dvd_mul_of_dvd_right (hF i hi).2 a⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b8d7569858cba4a3edea2d629b16db903a6ceed/proofs/oeis-a247822.lean#L245-L251 (via LTS Wiki)
private lemma sigma_mersenne_product (E : Finset ℕ) (hE : ∀ i ∈ E, (mersenne i).Prime) :
    sigma 1 (∏ i ∈ E, mersenne i) = 2 ^ (∑ i ∈ E, i) := by
  have hcop : (E : Set ℕ).Pairwise (fun i j => (mersenne i).Coprime (mersenne j)) := by
    intro i hi j hj hij
    exact (Nat.coprime_primes (hE i hi) (hE j hj)).mpr (strictMono_mersenne.injective.ne hij)
  rw [isMultiplicative_sigma.map_prod mersenne E hcop, ← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun i hi => (sigma_prime (hE i hi)).trans (succ_mersenne i)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b8d7569858cba4a3edea2d629b16db903a6ceed/proofs/oeis-a247822.lean#L26-L28 (via LTS Wiki)
private lemma sigma_two_pow (e : ℕ) : sigma 1 (2 ^ e) = mersenne (e + 1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two, Nat.geomSum_eq (by decide : 2 ≤ 2)]
  simp [mersenne]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b8d7569858cba4a3edea2d629b16db903a6ceed/proofs/oeis-a239546.R1.H1.lean#L22-L32 (via LTS Wiki)
theorem eq_two_pow_mul_odd {n : ℕ} (hpos : 0 < n) : ∃ k m : ℕ, n = 2 ^ k * m ∧ ¬Even m := by
  have h := Nat.finiteMultiplicity_iff.2 ⟨Nat.prime_two.ne_one, hpos⟩
  obtain ⟨m, hm⟩ := pow_multiplicity_dvd 2 n
  use multiplicity 2 n, m
  refine ⟨hm, ?_⟩
  rw [even_iff_two_dvd]
  have hg := h.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
  contrapose hg
  rcases hg with ⟨k, rfl⟩
  apply Dvd.intro k
  rw [pow_succ, mul_assoc, ← hm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b8d7569858cba4a3edea2d629b16db903a6ceed/proofs/oeis-a239546.R1.H1.lean#L34-L71 (via LTS Wiki)
theorem eq_two_pow_mul_prime_mersenne_of_even_perfect {n : ℕ} (ev : Even n) (perf : Nat.Perfect n) :
    ∃ k : ℕ, Nat.Prime (mersenne (k + 1)) ∧ n = 2 ^ k * mersenne (k + 1) := by
  have hpos := perf.2
  rcases eq_two_pow_mul_odd hpos with ⟨k, m, rfl, hm⟩
  use k
  rw [even_iff_two_dvd] at hm
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos, ← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime (Nat.prime_two.coprime_pow_of_not_dvd hm).symm,
    sigma_two_pow, ← mul_assoc, ← pow_succ'] at perf
  obtain ⟨j, rfl⟩ := ((Odd.coprime_two_right (by simp)).pow_right _).dvd_of_dvd_mul_left
    (Dvd.intro _ perf)
  rw [← mul_assoc, mul_comm _ (mersenne _), mul_assoc] at perf
  have h := mul_left_cancel₀ (by positivity) perf
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, ← succ_mersenne, add_mul,
    one_mul, add_comm] at h
  have hj := add_left_cancel h
  cases Nat.sum_properDivisors_dvd (by rw [hj]; apply Dvd.intro_left (mersenne (k + 1)) rfl) with
  | inl h_1 =>
    have j1 : j = 1 := Eq.trans hj.symm h_1
    rw [j1, mul_one, Nat.sum_properDivisors_eq_one_iff_prime] at h_1
    simp [h_1, j1]
  | inr h_1 =>
    have jcon := Eq.trans hj.symm h_1
    rw [← one_mul j, ← mul_assoc, mul_one] at jcon
    have jcon2 := mul_right_cancel₀ ?_ jcon
    · exfalso
      match k with
      | 0 =>
        apply hm
        rw [← jcon2, pow_zero, one_mul, one_mul] at ev
        rw [← jcon2, one_mul]
        exact even_iff_two_dvd.mp ev
      | .succ k =>
        apply ne_of_lt _ jcon2
        rw [mersenne, ← Nat.pred_eq_sub_one, Nat.lt_pred_iff, ← pow_one (Nat.succ 1)]
        apply pow_lt_pow_right₀ (Nat.lt_succ_self 1) (Nat.succ_lt_succ k.succ_pos)
    contrapose hm
    simp [hm]

private lemma odd_quotient {M D k : ℕ} (hd : D ∣ 2 ^ k * M) (h : Odd D) : D ∣ M :=
  (h.coprime_two_right.pow_right k).dvd_of_dvd_mul_left hd

private lemma pair_odd {q c k M : ℕ} (hq : q.Prime) (ho : Odd q)
    (hp : M.Prime) (hm : M % 4 = 3)
    (h : (∑ i ∈ range c, (q ^ 2) ^ i) ∣ 2 ^ k * M) :
    Odd (∑ i ∈ range c, (q ^ 2) ^ i) := by
  have par (j : ℕ) : (∑ i ∈ range j, (q ^ 2) ^ i) % 2 = j % 2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ]
      have hh := Nat.odd_iff.mp (show Odd ((q^2)^j) from ho.pow.pow)
      omega
  rw [Nat.odd_iff, par]
  by_contra hnot
  have hc : c = 2 * (c/2) := by omega
  rw [hc, geom_pair] at h
  have hd := (Nat.dvd_mul_right _ _).trans h
  have hq8 : (q^2) % 8 = 1 := by
    rw [Nat.pow_mod]
    have := Nat.odd_iff.mp ho
    have : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
    rcases this with h1|h1|h1|h1 <;> rw [h1]
  let b := (q^2+1)/2
  have hb : b ∣ 1 + q^2 := ⟨2, by dsimp [b]; omega⟩
  have ho' : Odd b := Nat.odd_iff.mpr (by dsimp [b]; omega)
  have hq3 := hq.two_le
  have hb1 : 1 < b := by
    dsimp [b]
    have : 4 ≤ q^2 := by nlinarith
    omega
  rcases (Nat.dvd_prime hp).mp (odd_quotient (hb.trans hd) ho') with H|H
  · omega
  · have : b % 4 = 1 := by dsimp [b]; omega
    omega

private lemma exceptional_factor {M n k : ℕ} (hp : M.Prime) (hm : M % 4 = 3)
    (ho : Odd n) (h : sigma 1 n = 2^k * M) :
    ∃ E : Finset ℕ, (∀ i ∈ E, (mersenne i).Prime ∧ mersenne i ∣ n) ∧
      ((∑ i ∈ E, i) = k ∨ ∃ j : ℕ, 0 < j ∧ (∑ i ∈ E, i) + j = k ∧ (2^j * M - 1).Prime) := by
  induction n using Nat.recOnPrimeCoprime generalizing k with
  | zero => simp at ho
  | prime_pow q d hq =>
    by_cases hk : k = 0
    · exact ⟨∅, by simp, Or.inl (by simp [hk])⟩
    have hd : d ≠ 0 := by
      rintro rfl
      have hh : 2 ∣ 2^k * M := dvd_mul_of_dvd_left (dvd_pow_self 2 hk) _
      rw [← h, pow_zero] at hh
      simp at hh
    have hqodd := (Nat.odd_pow_iff hd).mp ho
    rw [sigma_one_apply_prime_pow hq] at h
    have he : 2 ∣ (∑ i ∈ range (d+1), q ^ i) := by
      rw [h]
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 hk) _
    have hd2 : d + 1 = 2 * ((d+1)/2) := by
      have par (j : ℕ) : (∑ i ∈ range j, q ^ i) % 2 = j % 2 := by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [sum_range_succ]
          have := Nat.odd_iff.mp (show Odd (q^j) from hqodd.pow)
          omega
      have H := par (d+1)
      omega
    rw [hd2, geom_pair] at h
    have hv := Nat.dvd_mul_left (∑ i ∈ range ((d+1)/2), (q^2)^i) (1+q)
    rw [h] at hv
    rcases (Nat.dvd_prime hp).mp (odd_quotient hv (pair_odd hq hqodd hp hm hv)) with hh|hh
    · rw [hh, mul_one] at h
      exact ⟨∅, by simp, Or.inr ⟨k, Nat.pos_of_ne_zero hk, by simp, by rw [← h, Nat.add_sub_cancel_left]; exact hq⟩⟩
    · rw [hh] at h
      have ht := Nat.eq_of_mul_eq_mul_right hp.pos h
      have hqM : mersenne k = q := by unfold mersenne; omega
      refine ⟨{k}, ?_, Or.inl (by simp)⟩
      intro i hi
      rw [mem_singleton] at hi
      rw [hi, hqM]
      exact ⟨hq, dvd_pow_self _ hd⟩
  | coprime a b _ _ hab iha ihb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab] at h
    obtain ⟨ha,hb⟩ := Nat.odd_mul.mp ho
    have step (x y : ℕ) (hy : Odd y) (hc : x.Coprime y)
        (hh : sigma 1 x * sigma 1 y = 2^k * M)
        (hd : M ∣ sigma 1 x)
        (ih : ∀ {i : ℕ}, Odd x → sigma 1 x = 2^i * M →
          ∃ E : Finset ℕ, (∀ t ∈ E, (mersenne t).Prime ∧ mersenne t ∣ x) ∧
          ((∑ t ∈ E, t) = i ∨ ∃ j : ℕ, 0 < j ∧ (∑ t ∈ E, t) + j = i ∧ (2^j * M - 1).Prime))
        (hx : Odd x) :
        ∃ E : Finset ℕ, (∀ i ∈ E, (mersenne i).Prime ∧ mersenne i ∣ x * y) ∧
          ((∑ i ∈ E, i) = k ∨ ∃ j : ℕ, 0 < j ∧ (∑ i ∈ E, i) + j = k ∧ (2^j * M - 1).Prime) := by
      obtain ⟨t, ht⟩ := hd
      rw [ht, mul_assoc, mul_comm (2^k)] at hh
      have he := Nat.eq_of_mul_eq_mul_left hp.pos hh
      obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro _ he)
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro_left _ he)
      rw [hi,hj,← pow_add] at he
      have hk := pow_right_injective₀ (by decide : (0:ℕ)<2) (by decide) he
      obtain ⟨E, hE, hES⟩ := ih hx (show sigma 1 x = 2^i * M by rw [ht,hi,mul_comm])
      obtain ⟨F,hF,hFP⟩ := mersenne_factors hy hj
      have hFS := sigma_mersenne_product F (fun t ht => (hF t ht).1)
      rw [← hFP,hj] at hFS
      have hf := pow_right_injective₀ (by decide : (0:ℕ)<2) (by decide) hFS
      have dis : Disjoint E F := by
        rw [disjoint_left]
        intro p pe pf
        exact (hE p pe).1.ne_one (Nat.eq_one_of_dvd_coprimes hc (hE p pe).2 (hF p pf).2)
      refine ⟨E ∪ F, ?_, ?_⟩
      · intro p hmem
        rcases mem_union.mp hmem with h1|h1
        · exact ⟨(hE p h1).1, dvd_mul_of_dvd_left (hE p h1).2 _⟩
        · exact ⟨(hF p h1).1, dvd_mul_of_dvd_right (hF p h1).2 _⟩
      · rw [sum_union dis]
        rcases hES with hx'|⟨l,hl,ht',hn⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨l,hl,by omega,hn⟩
    rcases hp.dvd_mul.mp (show M ∣ sigma 1 a * sigma 1 b by rw [h]; exact dvd_mul_left _ _) with h1|h1
    · exact step a b hb hab h h1 iha ha
    · rw [mul_comm a b]
      exact step b a ha hab.symm ((mul_comm _ _).trans h) h1 ihb hb

private lemma sigma_shape {p : ℕ} (hp : (mersenne p).Prime) :
    (∃ n : ℕ, 1 ≤ n ∧ sigma 1 n = 2^(p-1) * mersenne p) ↔
    ∃ E : Finset ℕ, (∀ i ∈ E, (mersenne i).Prime) ∧
      ((∑ i ∈ E, i) = p - 1 ∨
        ∃ j : ℕ, 0 < j ∧ (∑ i ∈ E, i) + j = p - 1 ∧ (2^j * mersenne p - 1).Prime) := by
  have hp2 := hp.of_mersenne.two_le
  constructor
  · rintro ⟨n, hn, hs⟩
    obtain ⟨e, m, rfl, hodd⟩ := eq_two_pow_mul_odd hn
    have ho := Nat.not_even_iff_odd.mp hodd
    rw [isMultiplicative_sigma.map_mul_of_coprime (ho.coprime_two_right.pow_right e).symm,
      sigma_two_pow] at hs
    have he : Odd (mersenne (e+1)) := by simp
    have hd : mersenne (e+1) ∣ 2^(p-1) * mersenne p := Dvd.intro _ hs
    rcases (Nat.dvd_prime hp).mp (odd_quotient hd he) with H|H
    · have hm : mersenne p % 4 = 3 := by
        have h4 := pow_dvd_pow (2 : ℕ) hp2
        change 4 ∣ 2^p at h4
        have := succ_mersenne p
        omega
      rw [H, one_mul] at hs
      obtain ⟨E,hE,h⟩ := exceptional_factor hp hm ho hs
      exact ⟨E, fun i hi => (hE i hi).1, h⟩
    · rw [H, mul_comm (mersenne p)] at hs
      have h := Nat.mul_right_cancel hp.pos hs
      obtain ⟨E,hE,hF⟩ := mersenne_factors ho h
      have hE' := fun i hi => (hE i hi).1
      have Hs := sigma_mersenne_product E hE'
      rw [← hF,h] at Hs
      exact ⟨E,hE',Or.inl (pow_right_injective₀ (by decide : (0:ℕ) < 2) (by decide) Hs.symm)⟩
  · rintro ⟨E, hE, he⟩
    have hpos : 0 < ∏ i ∈ E, mersenne i := prod_pos fun i hi => (hE i hi).pos
    rcases he with hs|⟨j,hj,hs,hq⟩
    · have hcop : Nat.Coprime 2 (∏ i ∈ E, mersenne i) := by
        apply Nat.Coprime.prod_right
        intro i hi
        rw [Nat.coprime_two_left]
        have := (hE i hi).of_mersenne.two_le
        cases i with
        | zero => omega
        | succ i => simp
      refine ⟨2^(p-1) * (∏ i ∈ E, mersenne i), Nat.mul_pos (by positivity) hpos, ?_⟩
      rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left _),
        sigma_two_pow, Nat.sub_add_cancel (by omega), sigma_mersenne_product E hE, hs, mul_comm]
    · let q := 2^j * mersenne p - 1
      have hcop : q.Coprime (∏ i ∈ E, mersenne i) := by
        apply Nat.Coprime.prod_right
        intro i hi
        apply (Nat.coprime_primes hq (hE i hi)).mpr
        have hle : i ≤ ∑ t ∈ E, t := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hi
        have hm := strictMono_mersenne (show i < p by omega)
        have hmp := Nat.le_mul_of_pos_left (mersenne p) (by positivity : 0 < 2^j)
        have hh := Nat.mul_le_mul_right (mersenne p) (Nat.pow_le_pow_right (by decide : 0<2) hj)
        change 2 * mersenne p ≤ _ at hh
        have := hp.pos
        omega
      refine ⟨q * (∏ i ∈ E, mersenne i), Nat.mul_pos hq.pos hpos, ?_⟩
      have hsucc : 2^j * mersenne p - 1 + 1 = 2^j * mersenne p :=
        Nat.sub_add_cancel (Nat.mul_pos (by positivity) hp.pos)
      rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_prime hq, hsucc,
        sigma_mersenne_product E hE, ← hs, pow_add]
      ring

private lemma from_mask (L : List ℕ) (hL : L.Nodup) (k : ℕ)
    (h : (L.foldr (fun i w => w ||| (w <<< i)) (1:ℕ)).testBit k = true) :
    ∃ E : Finset ℕ, (∀ i ∈ E, i ∈ L) ∧ (∑ i ∈ E, i) = k := by
  induction L generalizing k with
  | nil =>
    have h0 : k = 0 := by
      rw [List.foldr_nil, show (1:ℕ) = 2^0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq] at h
      exact h.symm
    exact ⟨∅,by simp,by simp [h0]⟩
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    rw [List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨E,hE,hk⟩ := ih hL.2 _ h
      exact ⟨E, fun i hi => List.mem_cons_of_mem _ (hE i hi), hk⟩
    · obtain ⟨hge,ht⟩ := Bool.and_eq_true _ _ |>.mp h
      obtain ⟨E,hE,hk⟩ := ih hL.2 _ ht
      refine ⟨insert a E, ?_, ?_⟩
      · intro i hi
        simpa only [mem_insert, List.mem_cons] using
          (mem_insert.mp hi).imp_right (hE i)
      · have hna : a ∉ E := fun ha => hL.1 (hE a ha)
        rw [sum_insert hna, hk, Nat.add_sub_of_le (of_decide_eq_true hge)]

private lemma circle_prime {N e a b : ℕ}
    (he : (mersenne e).Prime) (hn : 2 ≤ N) (hodd : Odd N)
    (hs : N < (mersenne e - 1)^2) (ha : 1 ≤ a) (hc : (a - 1).Coprime N)
    (hu : (a * a + b * b) % N = 1)
    (hit : (fun v : ℕ × ℕ =>
      ((v.1 * v.1 + (N - 1) * (v.2 * v.2)) % N, (2 * v.1 * v.2) % N))^[e] (a,b) = (a,b)) :
    N.Prime := by
  by_contra hn'
  let p := N.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hd : p ∣ N := Nat.minFac_dvd N
  have hp2 : p ≠ 2 := fun h => by
    have ho := hodd.of_dvd_nat hd
    rw [h] at ho
    exact (by decide : ¬ Odd 2) ho
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : Fact (mersenne e).Prime := ⟨he⟩
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : (AlgebraicClosure (ZMod p))) (by decide : 0 < 2)
  have hN : (N : (AlgebraicClosure (ZMod p))) = 0 := (CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod p)) p N).mpr hd
  have hn1 : ((N - 1 : ℕ) : (AlgebraicClosure (ZMod p))) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), hN, Nat.cast_one, zero_sub]
  have reduce (t : ℕ) : ((t % N : ℕ) : (AlgebraicClosure (ZMod p))) = (t : (AlgebraicClosure (ZMod p))) := by
    have h := congrArg (Nat.cast : ℕ → (AlgebraicClosure (ZMod p))) (Nat.mod_add_div t N)
    simpa [hN] using h
  have hu' : (a:(AlgebraicClosure (ZMod p))) * a + (b:(AlgebraicClosure (ZMod p))) * b = 1 := by
    simpa [reduce] using congrArg (Nat.cast : ℕ → (AlgebraicClosure (ZMod p))) hu
  let z : (AlgebraicClosure (ZMod p)) := a + b * i
  have hz : z * ((a:(AlgebraicClosure (ZMod p))) - b * i) = 1 := by
    dsimp [z]
    rw [← sq_sub_sq, mul_pow, hi, sq, sq]
    linear_combination hu'
  have hnz := left_ne_zero_of_mul_eq_one hz
  have hz1 : z ≠ 1 := by
    intro h
    rw [h, one_mul] at hz
    have htwo : (2:(AlgebraicClosure (ZMod p))) ≠ 0 := by
      have h : ((2 : ℕ) : (AlgebraicClosure (ZMod p))) ≠ 0 := fun t => hp2
        ((Nat.dvd_prime Nat.prime_two).mp ((CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod p)) p 2).mp t) |>.resolve_left hp.ne_one)
      simpa using h
    have h1 : (a:(AlgebraicClosure (ZMod p))) = 1 := by
      dsimp [z] at h
      apply mul_left_cancel₀ htwo
      linear_combination h + hz
    have hpa : p ∣ a - 1 := (CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod p)) p _).mp (by
      rw [Nat.cast_sub ha, Nat.cast_one, h1, sub_self])
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hc hpa hd)
  let f := fun v : ℕ × ℕ =>
    ((v.1 * v.1 + (N - 1) * (v.2 * v.2)) % N, (2 * v.1 * v.2) % N)
  let val := fun v : ℕ × ℕ => (v.1:(AlgebraicClosure (ZMod p))) + v.2 * i
  have hv (j : ℕ) : val (f^[j] (a,b)) = z^(2^j) := by
    induction j with
    | zero => simp [val, z]
    | succ j ih =>
      rw [Function.iterate_succ_apply', pow_succ, pow_mul, ← ih]
      generalize f^[j] (a, b) = t
      simp only [val, f, reduce, Nat.cast_mul, Nat.cast_add, hn1, Nat.cast_ofNat]
      linear_combination - (t.2:(AlgebraicClosure (ZMod p)))^2 * hi
  have ht : z^(mersenne e) = 1 := by
    have hv' := hv e
    change f^[e] (a,b) = (a,b) at hit
    rw [hit, ← succ_mersenne, pow_succ] at hv'
    apply mul_right_cancel₀ hnz
    rw [one_mul]
    exact hv'.symm
  have horder := orderOf_eq_prime ht hz1
  have fi : i^p = i ∨ i^p = -i := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    calc
      (i^p)^2 = frobenius (AlgebraicClosure (ZMod p)) p (i^2) := by rw [frobenius_def, ← pow_mul, ← pow_mul, mul_comm p]
      _ = i^2 := by rw [hi, map_neg, map_one]
  have hzpow : z^p = a + b * i^p := by
    change frobenius (AlgebraicClosure (ZMod p)) p ((a:(AlgebraicClosure (ZMod p))) + b * i) = _
    rw [map_add, map_mul, map_natCast, map_natCast, frobenius_def]
  have bound : mersenne e ≤ p + 1 := by
    rcases fi with hi' | hi'
    · rw [hi'] at hzpow
      have hy : z^(p-1) = 1 := by
        apply mul_right_cancel₀ hnz
        rw [← pow_succ, Nat.sub_add_cancel hp.pos, one_mul]
        exact hzpow
      have h := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p - 1) (orderOf_dvd_of_pow_eq_one hy)
      omega
    · have hy : z^(p+1) = 1 := by
        rw [pow_succ, hzpow, hi', mul_neg, ← sub_eq_add_neg, mul_comm]
        exact hz
      rw [← horder]
      exact Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hy)
  exact hs.not_ge ((Nat.pow_le_pow_left (show mersenne e - 1 ≤ p by omega) 2).trans
    (Nat.minFac_sq_le_self (by omega) hn'))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma spike (h : (mersenne 521).Prime) :
    Nat.Prime (2^167 * mersenne 521 - 1) := by
  apply circle_prime (a := 1270901040999419624988175881571486201231411729728277986176167207679631058903238197932973823272128686257651599491036341567674353982438382652941104713961513083760135550214962435430448021322100759995403319788963) (b := 1082409358732708938090071485464964729298883972647440906235890383455660395047889389261242645298281529259335572740653883201673470763500937735309871734348962431960964534366378540706009447252260961249835476326425) h
  all_goals decide +kernel

private lemma ll_iff (p : ℕ) (hp : 3 ≤ p) : (mersenne p).Prime ↔
    (fun t : ℕ => (t * t + (2^p - 1 - 2)) % (2^p - 1))^[p-2] 4 % (2^p - 1) = 0 := by
  have hp' : 2 ≤ 2^p - 1 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hp
    omega
  have hn : NeZero (2^p - 1) := ⟨by omega⟩
  have hcast : ((2^p - 1 : ℕ) : ZMod (2^p-1)) = 0 := ZMod.natCast_self _
  have h (i : ℕ) : LucasLehmer.sZMod p i =
      (((fun t : ℕ => (t * t + (2^p - 1 - 2)) % (2^p - 1))^[i] 4 : ℕ) : ZMod (2^p - 1)) := by
    induction i with
    | zero => simp [LucasLehmer.sZMod]
    | succ i ih =>
      rw [LucasLehmer.sZMod, Function.iterate_succ_apply', ih]
      simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp', hcast,
        Nat.cast_ofNat, sq, sub_eq_add_neg, zero_add]
  rw [show (mersenne p).Prime ↔ LucasLehmerTest p from
    ⟨lucas_lehmer_necessity p hp, lucas_lehmer_sufficiency p (by omega)⟩]
  unfold LucasLehmerTest LucasLehmer.lucasLehmerResidue
  rw [h, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2400000 in
private lemma list_prime (i : ℕ) (hi : i ∈ [2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 521, 607, 1279, 2203, 2281, 3217, 4253, 4423, 9689, 9941, 11213]) : (mersenne i).Prime := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by decide : Nat.Prime (mersenne 2))
  all_goals rw [ll_iff _ (by decide)]
  all_goals decide +kernel

set_option maxRecDepth 4096 in
private lemma remove_holes (p : ℕ) (hp : (mersenne p).Prime) (h : p ∈ [2, 5, 7, 521, 487, 491, 499, 503, 509, 523, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1777, 1783, 1787, 1789]) :
    p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 521 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  all_goals rw [ll_iff _ (by decide)] at hp
  all_goals exact False.elim ((by decide +kernel : ¬_) hp)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1800000 in
private lemma mask_check :
    let w := ([2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 521, 607, 1279, 2203, 2281, 3217, 4253, 4423, 9689, 9941, 11213] : List ℕ).foldr (fun i z => z ||| (z <<< i)) (1:ℕ)
    (List.range 48298).all (fun p =>
      w.testBit (p-1) || decide (p ∈ [2, 5, 7, 521, 487, 491, 499, 503, 509, 523, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1777, 1783, 1787, 1789]) || !decide p.Prime) = true := by
  decide +kernel

private lemma closed_range (p : ℕ) (hp : (mersenne p).Prime) (h7 : p ≠ 7) (h : p < 48298) :
    ∃ m : ℕ, 1 ≤ m ∧ sigma 1 m = 2^(p-1) * mersenne p := by
  apply (sigma_shape hp).mpr
  have C := List.all_eq_true.mp mask_check p (List.mem_range.mpr h)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    hp.of_mersenne, not_true_eq_false, or_false] at C
  rcases C with hbit|hbad
  · obtain ⟨E,hE,hs⟩ := from_mask _ (by decide) (p-1) hbit
    exact ⟨E, fun i hi => list_prime i (hE i hi), Or.inl hs⟩
  rcases remove_holes p hp hbad with rfl|rfl|rfl|rfl
  · exact ⟨∅, by simp, Or.inr ⟨1, by decide, by decide, by decide⟩⟩
  · exact ⟨{3}, by simp; decide, Or.inr ⟨1, by decide, by decide, by decide⟩⟩
  · exact (h7 rfl).elim
  · refine ⟨{3,5,7,13,17,31,61,89,127}, ?_, Or.inr ⟨167, by decide, by decide, spike hp⟩⟩
    intro i hi
    apply list_prime
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private lemma decode_window (w k a b : ℕ) (hl : a ≤ k) (hh : k < a+b)
    (h : (w >>> a) % 2^b = 2^b-1) : w.testBit k = true := by
  have htk := congrArg (fun v : ℕ => v.testBit (k-a)) h
  change ((w >>> a) % 2^b).testBit (k-a) = (2^b-1).testBit (k-a) at htk
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    Nat.add_sub_of_le hl, decide_eq_true (show k-a < b by omega), Bool.true_and] at htk
  exact htk

private lemma thick_interval (k : ℕ) (hk : 1812 ≤ k) (hu : k ≤ 48296) :
    ∃ E : Finset ℕ, (∀ i ∈ E, (mersenne i).Prime ∧ i ≤ 11213) ∧ (∑ i ∈ E, i) = k := by
  let L : List ℕ := [2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 521, 607, 1279, 2203, 2281, 3217, 4253, 4423, 9689, 9941, 11213]
  let w := L.foldr (fun i z => z ||| (z <<< i)) (1:ℕ)
  have hw : w >>> 1812 % 2^46485 = 2^46485 - 1 := by decide +kernel
  have htk := decode_window w k 1812 46485 hk (by omega) hw
  obtain ⟨E,hE,hs⟩ := from_mask L (by decide) k htk
  have hmax : ∀ i ∈ L, i ≤ 11213 := by decide
  exact ⟨E, fun i hi => ⟨list_prime i (hE i hi), hmax i (hE i hi)⟩,hs⟩

private lemma no_gap (A : Finset ℕ)
    (hlo : ∀ i ∈ A, (mersenne i).Prime ∧ 11213 < i)
    (hstep : ∀ i ∈ A, i ≤ 46485 + ∑ j ∈ A.filter (· < i), j)
    (k : ℕ) (hl : 1812 ≤ k) (hu : k ≤ 48296 + ∑ i ∈ A, i) :
    ∃ E : Finset ℕ, (∀ i ∈ E, (mersenne i).Prime) ∧ (∑ i ∈ E, i) = k ∧
      ∀ i ∈ E, i ≤ 11213 ∨ i ∈ A := by
  induction A using Finset.induction_on_max generalizing k with
  | empty =>
    rw [sum_empty, add_zero] at hu
    obtain ⟨E,hE,he⟩ := thick_interval k hl hu
    exact ⟨E,fun i hi => (hE i hi).1, he, fun i hi => Or.inl (hE i hi).2⟩
  | insert a A ha ih =>
    have hna : a ∉ A := fun h => (ha a h).false
    have hle := hstep a (mem_insert_self a A)
    have hh : (insert a A).filter (· < a) = A := by
      ext i
      simp only [mem_filter,mem_insert]
      exact ⟨fun h => h.1.resolve_left h.2.ne, fun hi => ⟨Or.inr hi, ha i hi⟩⟩
    rw [hh] at hle
    have H : ∀ i ∈ A, i ≤ 46485 + ∑ j ∈ A.filter (· < i), j := by
      intro i hi
      have t := hstep i (mem_insert_of_mem hi)
      rw [filter_insert, if_neg (not_lt.mpr (ha i hi).le)] at t
      exact t
    specialize ih (fun i hi => hlo i (mem_insert_of_mem hi)) H
    by_cases hk : k ≤ 48296 + ∑ i ∈ A, i
    · obtain ⟨E,hE,he,hf⟩ := ih k hl hk
      exact ⟨E,hE,he,fun i hi => (hf i hi).imp_right (fun h => mem_insert_of_mem h)⟩
    rw [sum_insert hna] at hu
    obtain ⟨E,hE,he,hf⟩ := ih (k-a) (by omega) (by omega)
    have ha' := hlo a (mem_insert_self a A)
    have hnot : a ∉ E := fun h => (hf a h).elim (not_le.mpr ha'.2) hna
    refine ⟨insert a E, ?_, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact ha'.1
      · exact hE i hi
    · rw [sum_insert hnot, he, Nat.add_sub_of_le (by omega)]
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inr (mem_insert_self _ _)
      · exact (hf i hi).imp_right (fun h => mem_insert_of_mem h)

set_option maxRecDepth 22737 in
set_option maxHeartbeats 4800000 in
private lemma M19937 : (mersenne 19937).Prime := by
  rw [ll_iff _ (by decide)]
  decide +kernel

set_option maxRecDepth 24501 in
set_option maxHeartbeats 4800000 in
private lemma M21701 : (mersenne 21701).Prime := by
  rw [ll_iff _ (by decide)]
  decide +kernel

set_option maxRecDepth 26009 in
set_option maxHeartbeats 4800000 in
private lemma M23209 : (mersenne 23209).Prime := by
  rw [ll_iff _ (by decide)]
  decide +kernel

set_option maxRecDepth 47297 in
set_option maxHeartbeats 4800000 in
private lemma M44497 : (mersenne 44497).Prime := by
  rw [ll_iff _ (by decide)]
  decide +kernel

private lemma odd_shift {p j : ℕ} (hp : (mersenne p).Prime) (hp2 : 2 < p)
    (hj : (2^j * mersenne p - 1).Prime) : Odd j := by
  have hp' := hp.of_mersenne.odd_of_ne_two hp2.ne'
  obtain ⟨d, hd⟩ := hp'
  have h4 (t : ℕ) : 4^t % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have hr : 2^p % 3 = 2 := by
    rw [hd, pow_succ, pow_mul, Nat.mul_mod, show (2:ℕ)^2 = 4 by rfl, h4]
  have hs := succ_mersenne p
  have pow := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) hp2
  change 8 ≤ 2^p at pow
  by_contra hne
  obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp hne
  have hj3 : 2^j % 3 = 1 := by
    rw [hk, ← two_mul, pow_mul]
    exact h4 k
  have hm : mersenne p % 3 = 1 := by omega
  have hdiv : 3 ∣ 2^j * mersenne p - 1 := by
    have h := Nat.mul_mod (2^j) (mersenne p) 3
    rw [hj3,hm] at h
    omega
  have := Nat.le_mul_of_pos_left (mersenne p) (show 0 < 2^j by positivity)
  rcases (Nat.dvd_prime hj).mp hdiv with hh|hh <;> omega

theorem gap_criterion (p : ℕ) (hp : (mersenne p).Prime) (h2 : 2 < p)
    (miss : ∀ E : Finset ℕ, (∀ i ∈ E, (mersenne i).Prime) → (∑ i ∈ E, i) ≠ p-1) :
    (∃ m : ℕ, 1 ≤ m ∧ sigma 1 m = 2^(p-1) * mersenne p) ↔
    ∃ E : Finset ℕ, (∀ i ∈ E, (mersenne i).Prime) ∧
      ∃ j : ℕ, Odd j ∧ (∑ i ∈ E, i) + j = p - 1 ∧ (2^j * mersenne p - 1).Prime := by
  rw [sigma_shape hp]
  constructor
  · rintro ⟨E, hE, he⟩
    obtain ⟨j, -, hs, hj⟩ := he.resolve_left (miss E hE)
    exact ⟨E, hE, j, odd_shift hp h2 hj, hs, hj⟩
  · rintro ⟨E, hE, j, hj, hs, hq⟩
    exact ⟨E, hE, Or.inr ⟨j, hj.pos, hs, hq⟩⟩

private lemma extended_window (k : ℕ) (hl : 1812 ≤ k) (hu : k ≤ 157640) :
    ∃ E : Finset ℕ, (∀ i ∈ E, (mersenne i).Prime) ∧ (∑ i ∈ E, i) = k := by
  let A : Finset ℕ := {19937, 21701, 23209, 44497}
  have hA : ∀ i ∈ A, (mersenne i).Prime ∧ 11213 < i := by
    intro i hi
    simp only [A, mem_insert, mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact ⟨M19937, by decide⟩
    · exact ⟨M21701, by decide⟩
    · exact ⟨M23209, by decide⟩
    · exact ⟨M44497, by decide⟩
  obtain ⟨E,hE,hs,-⟩ := no_gap A hA (by decide) k hl
    (by rw [show (∑ i ∈ A, i) = 109344 by decide]; omega)
  exact ⟨E,hE,hs⟩

def H1 : Prop :=
  ∀ p : ℕ, 157641 < p → (mersenne p).Prime →
    let A := (range p).filter fun i => 11213 < i ∧ (mersenne i).Prime
    46485 + (∑ i ∈ A, i) < p →
    (∀ E : Finset ℕ, (∀ i ∈ E, (mersenne i).Prime) → (∑ i ∈ E, i) ≠ p-1) →
    ∃ E : Finset ℕ, (∀ i ∈ E, (mersenne i).Prime) ∧
      ∃ j : ℕ, Odd j ∧ (∑ i ∈ E, i) + j = p - 1 ∧ (2^j * mersenne p - 1).Prime

def H2 : Prop :=
  ∀ p : ℕ, 157641 < p → (mersenne p).Prime →
    let A := (range p).filter fun i => 11213 < i ∧ (mersenne i).Prime
    p ≤ 46485 + (∑ i ∈ A, i) →
    (∃ i ∈ A, 46485 + (∑ j ∈ A.filter (· < i), j) < i) →
    (∀ E : Finset ℕ, (∀ i ∈ E, (mersenne i).Prime) → (∑ i ∈ E, i) ≠ p-1) →
    ∃ E : Finset ℕ, (∀ i ∈ E, (mersenne i).Prime) ∧
      ∃ j : ℕ, Odd j ∧ (∑ i ∈ E, i) + j = p - 1 ∧ (2^j * mersenne p - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a354072_R1.H1 := by
  intro h1 h2 n hn hev hn8
  obtain ⟨k,hp,rfl⟩ := eq_two_pow_mul_prime_mersenne_of_even_perfect hev hn
  have hp7 : k+1 ≠ 7 := by
    rintro he
    have : k = 6 := by omega
    subst k
    exact hn8 (by decide)
  by_cases hk : k+1 < 48298
  · exact closed_range (k+1) hp hp7 hk
  by_cases hs : k ≤ 157640
  · obtain ⟨E,hE,he⟩ := extended_window k (by omega) hs
    exact (sigma_shape hp).mpr ⟨E,hE,Or.inl he⟩
  by_cases hrest : ∃ E : Finset ℕ, (∀ i ∈ E, (mersenne i).Prime) ∧ (∑ i ∈ E, i) = k
  · obtain ⟨E,hE,he⟩ := hrest
    exact (sigma_shape hp).mpr ⟨E,hE,Or.inl he⟩
  have miss : ∀ E : Finset ℕ, (∀ i ∈ E, (mersenne i).Prime) → (∑ i ∈ E, i) ≠ k+1-1 :=
    fun E he h => hrest ⟨E,he,h⟩
  apply (gap_criterion (k+1) hp (by omega) miss).mpr
  let A := (range (k+1)).filter fun i => 11213 < i ∧ (mersenne i).Prime
  by_cases hbig : 46485 + (∑ i ∈ A, i) < k+1
  · exact h1 (k+1) (by omega) hp hbig miss
  apply h2 (k+1) (by omega) hp (not_lt.mp hbig) _ miss
  by_contra! h
  have HA : ∀ i ∈ A, (mersenne i).Prime ∧ 11213 < i := fun i hi => (mem_filter.mp hi).2.symm
  obtain ⟨E,hE,he,-⟩ := no_gap A HA h k (by omega) (by omega)
  exact hrest ⟨E,hE,he⟩

end OMA.R_oeis_a354072_R1_H1_R1
