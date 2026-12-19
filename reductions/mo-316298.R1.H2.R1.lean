import OMAReductions.R_mo_316298_R1

-- Reduction mo-316298.R1.H2.R1 of step mo-316298.R1.H2
-- Credit: @qadmium

namespace OMA.R_mo_316298_R1_H2_R1

lemma fast_prime (p : ℕ) (hp : p < 5600) :
    (if p ≤ 74 then decide p.Prime else decide (p.gcd (Nat.factorial 74) = 1)) = true ↔ p.Prime := by
  split
  · exact decide_eq_true_iff
  · rename_i h
    rw [decide_eq_true_iff]
    constructor
    · intro hc
      by_contra hn
      have hq := Nat.minFac_prime (show p ≠ 1 by omega)
      have hs := Nat.minFac_sq_le_self (show 0 < p by omega) hn
      have hb : p.minFac ≤ 74 := by nlinarith
      apply hq.not_dvd_one
      rw [← hc]
      exact Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial hq.pos hb)
    · intro hq
      exact hq.coprime_iff_not_dvd.mpr (fun d => h (hq.dvd_factorial.mp d))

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
      · exact .inr ⟨n-f i, i, by simp, hr, by omega⟩
    · obtain ⟨m,j,hj,hb,he⟩ := h'
      exact .inr ⟨m, j, List.mem_cons_of_mem i hj, hb, he⟩

lemma sum_certificate (x y z : List ℕ) (g : ℕ → ℕ) (L M : ℕ)
    (h : let X := x.foldl (fun r i => r ||| (1 <<< i^2)) (0 : ℕ)
         let Y := y.foldl (fun r i => r ||| (X <<< i^2)) (0 : ℕ)
         let Z := z.foldl (fun r i => r ||| (Y <<< g i)) (0 : ℕ)
         (Z ||| (2^L-1)) % 2^M = 2^M-1)
    {n : ℕ} (lo : L ≤ n) (hi : n < M) :
    ∃ a b p : ℕ, p ∈ z ∧ n = a^2 + b^2 + g p := by
  have he := congrArg (fun r : ℕ => r.testBit n) h
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow_sub_one, hi,
    Nat.not_lt.mpr lo, decide_false, Bool.or_false, decide_true, Bool.true_and] at he
  obtain ⟨l,p,hp,hl,eq⟩ := one_shift z g _ _ he
  obtain ⟨k,b,_,hk,eq'⟩ := one_shift y (fun i => i^2) _ _ hl
  obtain ⟨m,a,_,hm,eq''⟩ := one_shift x (fun i => i^2) _ _ hk
  change (2^0 : ℕ).testBit m = true at hm
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hm
  exact ⟨a,b,p,hp,by omega⟩

lemma phi_prime_sq {p : ℕ} (hp : p.Prime) :
    (p^2).totient = p * (p-1) := by
  rw [Nat.totient_prime_pow hp (by decide)]
  simp

set_option maxRecDepth 4096 in
lemma initial_cases {n : ℕ} (lo : 1 ≤ n) (hi : n < 55251) :
    ∃ x y z : ℕ, 0 < z ∧ n = x^2 + y^2 + Nat.totient (z^2) := by
  obtain ⟨x,y,z,hz,e⟩ := sum_certificate (List.range 236) (List.range 236)
    ((List.range 237).filter (fun p => decide (1 ≤ p ∧ (p ≤ 12 ∨ p.Prime))))
    (fun p => if p ≤ 12 then (p^2).totient else p*(p-1))
    1 55251 (by decide +kernel) lo hi
  obtain ⟨h,h'⟩ := of_decide_eq_true (List.mem_filter.mp hz).2
  refine ⟨x,y,z,h,?_⟩
  split at e
  · exact e
  · rename_i he
    rwa [phi_prime_sq (h'.resolve_left he)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
lemma prime_interval {n : ℕ} (lo : 55251 ≤ n) (hi : n < 16777216) :
    ∃ x y p : ℕ, p.Prime ∧ 2 < p ∧ n = x^2 + y^2 + p*(p-1) := by
  obtain ⟨x,y,p,hp,e⟩ := sum_certificate (List.range 1200)
    (List.range 1700 ++ [1701, 1708, 1709, 1711, 1717, 1718, 1723, 1725, 1731, 1733, 1736, 1737, 1739, 1741, 1744, 1747, 1751, 1756, 1758, 1760, 1762, 1766, 1771, 1775, 1782, 1793, 1802, 1805, 1807, 1810, 1823, 1826, 1832, 1835, 1844, 1845, 1849, 1850, 1852, 1855, 1859, 1861, 1869, 1870, 1872, 1876, 1886, 1926, 1951, 1968, 1970, 1982, 1993, 2000, 2009, 2014, 2030, 2033, 2054, 2065, 2152, 2184, 2228])
    ((List.range 4097).filter (fun p =>
      decide (2 < p) && (if p ≤ 74 then decide p.Prime else decide (p.gcd (Nat.factorial 74) = 1))))
    (fun p => p*(p-1)) 55251 16777216 (by decide +kernel) lo hi
  obtain ⟨h, h'⟩ := List.mem_filter.mp hp
  obtain ⟨hlo,hq⟩ := Bool.and_eq_true _ _ |>.mp h'
  exact ⟨x,y,p,(fast_prime p (by have := List.mem_range.mp h; omega)).mp hq,
    of_decide_eq_true hlo,e⟩

lemma twice_phi {z : ℕ} (ho : ¬ 2 ∣ z) :
    ((2*z)^2).totient = 2 * (z^2).totient := by
  rw [show (2*z)^2 = 2 * (2 * z^2) by ring,
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right _ _),
    Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two
      (fun h => ho (Nat.prime_two.dvd_of_dvd_pow h))]
  simp

lemma four_phi {z : ℕ} (he : 2 ∣ z) :
    ((2*z)^2).totient = 4 * (z^2).totient := by
  have h : 2 ∣ z^2 := dvd_pow he (by decide)
  rw [show (2*z)^2 = 2 * (2 * z^2) by ring,
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right _ _),
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two h]
  ring

lemma doubled {m a b p : ℕ} (hp : p.Prime) (hpo : 2 < p)
    (h : m = a^2 + b^2 + p*(p-1)) :
    ∃ x y z : ℕ, 0 < z ∧ 2 ∣ z ∧ 2*m = x^2 + y^2 + Nat.totient (z^2) := by
  have ho : ¬ 2 ∣ p := by have := hp.eq_two_or_odd; omega
  refine ⟨a+b, ((a : ℤ)-b).natAbs, 2*p, by omega, dvd_mul_right _ _, ?_⟩
  rw [twice_phi ho, phi_prime_sq hp, h]
  have e : (a+b)^2 + ((a : ℤ)-b).natAbs^2 = 2*(a^2+b^2) := by
    zify
    rw [sq_abs]
    ring
  rw [e]
  ring

lemma dyadic_lift
    (hs : ∀ n : ℕ, 55251 ≤ n → n < 16777216 →
      ∃ a b p : ℕ, p.Prime ∧ 2 < p ∧ n = a^2 + b^2 + p*(p-1))
    (hl : ∀ n : ℕ, 16777216 ≤ n → ¬4 ∣ n →
      ∃ a b p : ℕ, p.Prime ∧ 2 < p ∧ n = a^2 + b^2 + p*(p-1))
    (m : ℕ) (hm : 55251 ≤ m) :
    ∃ x y z : ℕ, 0 < z ∧ 2 ∣ z ∧ 2*m = x^2 + y^2 + Nat.totient (z^2) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases e : m < 16777216
    · obtain ⟨a,b,p,hp,ho,eq⟩ := hs m hm e
      exact doubled hp ho eq
    by_cases d : 4 ∣ m
    · obtain ⟨k, rfl⟩ := d
      obtain ⟨x,y,z,hz,hze,eq⟩ := ih k (by omega) (by omega)
      refine ⟨2*x, 2*y, 2*z, by omega, dvd_mul_right _ _, ?_⟩
      rw [four_phi hze]
      calc
        2 * (4*k) = 4 * (2*k) := by ring
        _ = _ := by rw [eq]; ring
    · obtain ⟨a,b,p,hp,ho,eq⟩ := hl m (by omega) d
      exact doubled hp ho eq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e635c1f3ffe20e8d1f62d2e07a84960d752e9eec/reductions/oeis-a090531.R1.H2.R1.lean#L335-L365 (via LTS Wiki)
lemma balanced_pair {n : ℕ} (hn : 1 < n) (hr : n < n.minFac^3) (hnp : ¬n.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < p^2 ∧ p*q = n := by
  let p := n.minFac
  let q := n/p
  have hp : p.Prime := Nat.minFac_prime hn.ne'
  have he : p*q=n := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hpq : p ≤ q := Nat.minFac_le_div (by omega) hnp
  have hs : q < p^2 := by
    by_contra! hq
    exact (not_le_of_gt hr) (calc
      p^3 = p*p^2 := by ring
      _ ≤ p*q := Nat.mul_le_mul_left _ hq
      _ = n := he)
  have hq : 1 < q := hp.one_lt.trans_le hpq
  have hq' : q.Prime := by
    by_contra hbad
    have hlow : p ≤ q.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hq.ne').two_le
      (by rw [← he]; exact (Nat.minFac_dvd _).mul_left _)
    exact (not_le_of_gt hs)
      ((Nat.pow_le_pow_left hlow _).trans (Nat.minFac_sq_le_self (by omega) hbad))
  exact ⟨p,q,hp,hq',hpq,hs,he⟩

lemma sphere_prime {n x y t : ℕ} (ht : 3 ≤ t)
    (e : 4*n+1 = (2*x)^2 + (2*y)^2 + (2*t-1)^2) :
    n = x^2 + y^2 + t*(t-1) := by
  have ht1 : t-1+1 = t := Nat.sub_add_cancel (by omega)
  have hh : (2*t-1)^2 = 4*(t*(t-1))+1 := by
    have h : 2*t-1 = 2*(t-1)+1 := by omega
    rw [h]
    nth_rw 2 [← ht1]
    ring
  rw [hh] at e
  nlinarith

open scoped Classical

lemma sieve_gap (A : Finset ℕ) (ha : ∀ t ∈ A, 3 ≤ t)
    (h1 : (A.filter (fun t => t < t.minFac^4)).card <
      2 * (A.filter (fun t => t < t.minFac^3)).card)
    (h2 : 2 * (A.filter (fun t => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
        p ≤ q ∧ q < p^2 ∧ p*q = t)).card ≤ (A.filter (fun t => t < t.minFac^4)).card) :
    ∃ t ∈ A, t.Prime := by
  by_contra! he
  have sub : A.filter (fun t => t < t.minFac^3) ⊆
      A.filter (fun t => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < p^2 ∧ p*q = t) := by
    intro t ht
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hm,balanced_pair (by have := ha t hm; omega) hp (he t hm)⟩
  exact (not_le_of_gt h1) ((Nat.mul_le_mul_left 2 (Finset.card_le_card sub)).trans h2)

def H1 : Prop :=
  ∀ n : ℕ, 16777216 ≤ n → ¬4 ∣ n →
    let A := (Finset.Icc 3 (n.sqrt+1)).filter (fun t =>
      ∃ x y : ℕ, 4*n+1 = (2*x)^2 + (2*y)^2 + (2*t-1)^2)
    (A.filter (fun t => t < t.minFac^4)).card <
      2 * (A.filter (fun t => t < t.minFac^3)).card

def H2 : Prop :=
  ∀ n : ℕ, 16777216 ≤ n → ¬4 ∣ n →
    let A := (Finset.Icc 3 (n.sqrt+1)).filter (fun t =>
      ∃ x y : ℕ, 4*n+1 = (2*x)^2 + (2*y)^2 + (2*t-1)^2)
    2 * (A.filter (fun t => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
        p ≤ q ∧ q < p^2 ∧ p*q = t)).card ≤ (A.filter (fun t => t < t.minFac^4)).card

theorem main : H1 → H2 → OMA.R_mo_316298_R1.H2 := by
  intro h1 h2
  have large : ∀ n : ℕ, 16777216 ≤ n → ¬4 ∣ n →
      ∃ a b p : ℕ, p.Prime ∧ 2 < p ∧ n = a^2 + b^2 + p*(p-1) := by
    intro n hn hd
    let A := (Finset.Icc 3 (n.sqrt+1)).filter (fun t =>
      ∃ x y : ℕ, 4*n+1 = (2*x)^2 + (2*y)^2 + (2*t-1)^2)
    have ha : ∀ t ∈ A, 3 ≤ t :=
      fun _ h => (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
    obtain ⟨p,hp,hprime⟩ := sieve_gap A ha (h1 n hn hd) (h2 n hn hd)
    obtain ⟨x,y,eq⟩ := (Finset.mem_filter.mp hp).2
    exact ⟨x,y,p,hprime,ha p hp,sphere_prime (ha p hp) eq⟩
  intro n hn
  by_cases small : n < 55251
  · exact initial_cases (by omega) small
  by_cases mid : n < 16777216
  · obtain ⟨a,b,p,hp,_,he⟩ := prime_interval (by omega : 55251 ≤ n) mid
    exact ⟨a,b,p,hp.pos,by rwa [phi_prime_sq hp]⟩
  by_cases e : 2 ∣ n
  · obtain ⟨m, rfl⟩ := e
    obtain ⟨x,y,z,hz,_,he⟩ :=
      dyadic_lift (fun _ => prime_interval) large m (by omega)
    exact ⟨x,y,z,hz,he⟩
  · obtain ⟨a,b,p,hp,_,he⟩ := large n (by omega) (by omega)
    exact ⟨a,b,p,hp.pos,by rwa [phi_prime_sq hp]⟩

end OMA.R_mo_316298_R1_H2_R1
