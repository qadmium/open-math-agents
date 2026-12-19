import OMAReductions.R_oeis_a290342_R1_H2_R1

-- Reduction oeis-a290342.R1.H2.R1.H2.R1 of step oeis-a290342.R1.H2.R1.H2
-- Credit: @qadmium

namespace OMA.R_oeis_a290342_R1_H2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5b7fafab00b5387466879004388a033b0b95da37/proofs/oeis-a255350.lean#L4-L996 (via LTS Wiki)
/-!
Legendre–Gauss three squares, sufficiency. The squarefree reduction, auxiliary primes, and Minkowski argument are from Kenta Kitamura, KitaKen1/lean-eval-conway-schneeberger-fifteen, Submission/ConwayFifteen.lean at commit 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c. Copyright 2026 Kenta Kitamura. Used under the Apache License, Version 2.0. The source project includes benchmark scaffolding copyright 2026 Lean FRO, LLC under the same license. This extraction uses only the proof and adds the natural-number and zero cases.
-/
open Matrix
namespace ThreeSquares

theorem mul_sq_of_three {n : ℤ} (k : ℤ) (h : (fun (n : ℤ) => ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n) n) :
    (fun (n : ℤ) => ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n) (k ^ 2 * n) := by
  obtain ⟨x, y, z, hxyz⟩ := h
  exact ⟨k * x, k * y, k * z, by linear_combination (k ^ 2) * hxyz⟩

private lemma odd_sq_mod8 {k : ℕ} (hk : ¬ 2 ∣ k) : k ^ 2 % 8 = 1 := by
  obtain ⟨j, hj⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, j * (j + 1) = 2 * t := (Nat.even_mul_succ_self j).exists_two_nsmul _
  have : k ^ 2 = 8 * t + 1 := by subst hj; ring_nf; nlinarith [ht]
  omega

theorem isSum3Sq_of_core
    (core : ∀ m : ℕ, Squarefree m →
      (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) →
      (fun (n : ℤ) => ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n) (m : ℤ)) :
    ∀ n : ℕ, 0 < n → (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) →
      (fun (n : ℤ) => ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n) (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn hform
    by_cases h4 : 4 ∣ n
    · obtain ⟨m, rfl⟩ := h4
      have hm : (fun (n : ℤ) => ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n) (m : ℤ) :=
        IH m (by omega) (by omega)
          (fun a b hab => hform (a + 1) b (by rw [hab]; ring))
      obtain ⟨x, y, z, hxyz⟩ := hm
      exact ⟨2 * x, 2 * y, 2 * z, by push_cast; linear_combination (4 : ℤ) * hxyz⟩
    · by_cases h8 : n % 8 = 7
      · exact absurd (by omega : n = 4 ^ 0 * (8 * (n / 8) + 7))
          (hform 0 (n / 8))
      · -- strip the square part
        obtain ⟨m, k, hmk, hsf⟩ := Nat.sq_mul_squarefree n
        have hk2 : ¬ 2 ∣ k := by
          intro ⟨j, hj⟩
          exact h4 ⟨j ^ 2 * m, by subst hj; rw [← hmk]; ring⟩
        have hkodd : k ^ 2 % 8 = 1 := odd_sq_mod8 hk2
        have hmmod : m % 8 = n % 8 := by
          have h1 : n % 8 = k ^ 2 % 8 * (m % 8) % 8 := by
            rw [← Nat.mul_mod, hmk]
          rw [hkodd, one_mul] at h1
          omega
        have hcore : (fun (n : ℤ) => ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n) (m : ℤ) := by
          refine core m hsf ?_
          have hmod4 : ¬ n % 4 = 0 := fun hc => h4 (Nat.dvd_of_mod_eq_zero hc)
          omega
        have := mul_sq_of_three (k : ℤ) hcore
        rwa [show ((k : ℤ)) ^ 2 * (m : ℤ) = ((n : ℕ) : ℤ) by
          rw [← hmk]; push_cast; ring] at this
end ThreeSquares
namespace Dirichlet

open Finset Function

theorem exists_prime_with_residues (n : ℕ) (hn : Squarefree n)
    (hodd : ¬ 2 ∣ n) (hpos : 0 < n) (c : ZMod 8) (hc : IsUnit c)
    (b : ∀ i : n.primeFactors, ZMod (i : ℕ)) (hb : ∀ i, b i ≠ 0) (N₀ : ℕ) :
    ∃ q : ℕ, q.Prime ∧ N₀ < q ∧ (q : ZMod 8) = c ∧
      ∀ i : n.primeFactors, (q : ZMod (i : ℕ)) = b i := by
  classical
  have hprime : ∀ i : n.primeFactors, Nat.Prime (i : ℕ) := fun i =>
    Nat.prime_of_mem_primeFactors i.2
  set a : n.primeFactors → ℕ := fun i => (i : ℕ) with ha
  have hprod : ∏ i, a i = n := by
    rw [ha]
    calc (∏ i : n.primeFactors, ((i : ℕ) : ℕ))
        = ∏ p ∈ n.primeFactors, p :=
          Finset.prod_coe_sort n.primeFactors (fun p => p)
      _ = n := Nat.prod_primeFactors_of_squarefree hn
  have hcop : Pairwise (Nat.Coprime on a) := by
    intro i j hij
    have hne : (i : ℕ) ≠ (j : ℕ) := fun hc' => hij (Subtype.ext hc')
    exact (Nat.coprime_primes (hprime i) (hprime j)).mpr hne
  have h8P : Nat.Coprime 8 (∏ i, a i) := by
    rw [hprod]
    have h2 : Nat.Coprime 2 n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have := h2.pow_left 3
    norm_num at this
    exact this
  haveI : NeZero (8 * ∏ i, a i) :=
    ⟨by rw [hprod]; exact Nat.mul_ne_zero (by norm_num) hpos.ne'⟩
  set eP := ZMod.prodEquivPi a hcop with heP
  set e2 := ZMod.chineseRemainder h8P with he2
  set β : ZMod (∏ i, a i) := eP.symm b with hβ
  set α : ZMod (8 * ∏ i, a i) := e2.symm (c, β) with hα
  have hunitβ : IsUnit β := by
    refine IsUnit.map eP.symm ?_
    rw [Pi.isUnit_iff]
    intro i
    haveI : Fact (Nat.Prime (i : ℕ)) := ⟨hprime i⟩
    exact isUnit_iff_ne_zero.mpr (hb i)
  have hunitα : IsUnit α := by
    refine IsUnit.map e2.symm ?_
    rw [Prod.isUnit_iff]
    exact ⟨hc, hunitβ⟩
  obtain ⟨q, hqgt, hqp, hqeq⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod hunitα N₀
  refine ⟨q, hqp, hqgt, ?_, ?_⟩
  all_goals
    have hsplit : ((q : ZMod 8), (q : ZMod (∏ i, a i))) = (c, β) := by
      have h1 : e2 ((q : ℕ) : ZMod (8 * ∏ i, a i)) = (c, β) := by
        rw [hqeq, hα, RingEquiv.apply_symm_apply]
      rw [map_natCast] at h1
      rw [← h1, Prod.ext_iff]
      exact ⟨(Prod.fst_natCast q).symm, (Prod.snd_natCast q).symm⟩
  · exact (Prod.mk.injEq _ _ _ _).mp hsplit |>.1
  · intro i
    have hβq : (q : ZMod (∏ i, a i)) = β :=
      (Prod.mk.injEq _ _ _ _).mp hsplit |>.2
    have h2 : eP ((q : ℕ) : ZMod (∏ i, a i)) = b := by
      rw [hβq, hβ, RingEquiv.apply_symm_apply]
    rw [map_natCast] at h2
    have := congrFun h2 i
    simpa using this

end Dirichlet

namespace Ankeny

theorem c_mul_formPsi {m c b h' : ℤ} (hch : c * h' = b ^ 2 + m) (x y : ℤ) :
    c * (fun (c b h' x y : ℤ) => c * x ^ 2 + 2 * b * x * y + h' * y ^ 2) c b h' x y = (c * x + b * y) ^ 2 + m * y ^ 2 := by
  dsimp only
  linear_combination y ^ 2 * hch

theorem formPsi_nonneg {m c b h' : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) (x y : ℤ) : 0 ≤ (fun (c b h' x y : ℤ) => c * x ^ 2 + 2 * b * x * y + h' * y ^ 2) c b h' x y := by
  have h := c_mul_formPsi hch x y
  nlinarith [sq_nonneg (c * x + b * y), sq_nonneg y]

theorem formPsi_pos {m c b h' : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < (fun (c b h' x y : ℤ) => c * x ^ 2 + 2 * b * x * y + h' * y ^ 2) c b h' x y := by
  have h := c_mul_formPsi hch x y
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := by
      rcases hxy with h' | h'
      · exact h'
      · exact absurd rfl h'
    have hcx : c * x ≠ 0 := mul_ne_zero hc.ne' hx
    have h2 : 0 < (c * x) ^ 2 := by
      rcases lt_or_gt_of_ne hcx with h' | h' <;> nlinarith
    nlinarith [h]
  · have hy2 : 0 < y ^ 2 := by
      rcases lt_or_gt_of_ne hy with h' | h' <;> nlinarith
    nlinarith [h, sq_nonneg (c * x + b * y), mul_pos hm hy2]

theorem formQ_pos {m c b h' t : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) {x y z : ℤ}
    (hxyz : ¬(x = 0 ∧ y = 0 ∧ z = 0)) :
    0 < (fun (m c b h' t x y z : ℤ) => (fun (m c b t x y z : ℤ) => t * (c * x + b * y) + m * z) m c b t x y z ^ 2 + (fun (c b h' x y : ℤ) => c * x ^ 2 + 2 * b * x * y + h' * y ^ 2) c b h' x y) m c b h' t x y z := by
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    have hz : z ≠ 0 := fun hz => hxyz ⟨rfl, rfl, hz⟩
    have hQ : (fun (m c b h' t x y z : ℤ) => (fun (m c b t x y z : ℤ) => t * (c * x + b * y) + m * z) m c b t x y z ^ 2 + (fun (c b h' x y : ℤ) => c * x ^ 2 + 2 * b * x * y + h' * y ^ 2) c b h' x y) m c b h' t 0 0 z = (m * z) ^ 2 := by
      dsimp only
      ring
    rw [hQ]
    have hmz : m * z ≠ 0 := mul_ne_zero hm.ne' hz
    rcases lt_or_gt_of_ne hmz with h' | h' <;> nlinarith
  · have hxy' : x ≠ 0 ∨ y ≠ 0 := by tauto
    have h1 := formPsi_pos hc hm hch hxy'
    have h2 := sq_nonneg ((fun (m c b t x y z : ℤ) => t * (c * x + b * y) + m * z) m c b t x y z)
    dsimp only
    linarith

theorem m_dvd_formQ {m c b h' t : ℤ} (hch : c * h' = b ^ 2 + m)
    (hmt : m ∣ c * t ^ 2 + 1) (hcm : IsCoprime c m) (x y z : ℤ) :
    m ∣ (fun (m c b h' t x y z : ℤ) => (fun (m c b t x y z : ℤ) => t * (c * x + b * y) + m * z) m c b t x y z ^ 2 + (fun (c b h' x y : ℤ) => c * x ^ 2 + 2 * b * x * y + h' * y ^ 2) c b h' x y) m c b h' t x y z := by
  obtain ⟨k, hk⟩ := hmt
  have hdvd : m ∣ c * (fun (m c b h' t x y z : ℤ) => (fun (m c b t x y z : ℤ) => t * (c * x + b * y) + m * z) m c b t x y z ^ 2 + (fun (c b h' x y : ℤ) => c * x ^ 2 + 2 * b * x * y + h' * y ^ 2) c b h' x y) m c b h' t x y z := by
    refine ⟨k * (c * x + b * y) ^ 2 + 2 * c * t * (c * x + b * y) * z
      + c * m * z ^ 2 + y ^ 2, ?_⟩
    dsimp only
    linear_combination ((c * x + b * y) ^ 2) * hk + y ^ 2 * hch
  exact hcm.symm.dvd_of_dvd_mul_left hdvd

theorem eq_of_dvd_of_lt_two_mul {m v : ℤ} (hm : 0 < m) (hv : m ∣ v)
    (h0 : 0 < v) (h2 : v < 2 * m) : v = m := by
  obtain ⟨k, rfl⟩ := hv
  have h1 : 1 ≤ k := by nlinarith
  have hk2 : k < 2 := by nlinarith
  have hk : k = 1 := by omega
  rw [hk, mul_one]

theorem formQ_eq_m {m c b h' t : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) (hmt : m ∣ c * t ^ 2 + 1) (hcm : IsCoprime c m)
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : (fun (m c b h' t x y z : ℤ) => (fun (m c b t x y z : ℤ) => t * (c * x + b * y) + m * z) m c b t x y z ^ 2 + (fun (c b h' x y : ℤ) => c * x ^ 2 + 2 * b * x * y + h' * y ^ 2) c b h' x y) m c b h' t x y z < 2 * m) :
    (fun (m c b h' t x y z : ℤ) => (fun (m c b t x y z : ℤ) => t * (c * x + b * y) + m * z) m c b t x y z ^ 2 + (fun (c b h' x y : ℤ) => c * x ^ 2 + 2 * b * x * y + h' * y ^ 2) c b h' x y) m c b h' t x y z = m :=
  eq_of_dvd_of_lt_two_mul hm (m_dvd_formQ hch hmt hcm x y z)
    (formQ_pos hc hm hch hne) hlt

theorem even_factorization_of_not_isSquare {p m : ℕ} [hp : Fact p.Prime]
    (hns : ¬ IsSquare (-(m : ZMod p))) :
    ∀ N a b : ℕ, N = a ^ 2 + m * b ^ 2 → N ≠ 0 → Even (N.factorization p) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro a b hN hN0
    by_cases hpN : p ∣ N
    · have hpb : p ∣ b := by
        by_contra hpb
        apply hns
        have hb0 : (b : ZMod p) ≠ 0 := fun hb0 =>
          hpb ((CharP.cast_eq_zero_iff (ZMod p) p b).mp hb0)
        have hzero : ((a : ZMod p)) ^ 2 + (m : ZMod p) * ((b : ZMod p)) ^ 2 = 0 := by
          have h1 : ((N : ℕ) : ZMod p) = 0 := (CharP.cast_eq_zero_iff _ p N).mpr hpN
          rw [hN] at h1
          push_cast at h1
          exact h1
        refine ⟨(a : ZMod p) * ((b : ZMod p))⁻¹, ?_⟩
        field_simp
        linear_combination -hzero
      have hpa : p ∣ a := by
        have hmb : p ∣ m * b ^ 2 := Dvd.dvd.mul_left (dvd_pow hpb two_ne_zero) m
        have ha2 : p ∣ a ^ 2 := by
          have hsub := Nat.dvd_sub hpN hmb
          have heq : N - m * b ^ 2 = a ^ 2 := by omega
          rwa [heq] at hsub
        exact hp.out.dvd_of_dvd_pow ha2
      obtain ⟨a', rfl⟩ := hpa
      obtain ⟨b', rfl⟩ := hpb
      have hNfac : N = p ^ 2 * (a' ^ 2 + m * b' ^ 2) := by rw [hN]; ring
      have hN'0 : a' ^ 2 + m * b' ^ 2 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hNfac
        exact hN0 hNfac
      have hplt : 2 ≤ p := hp.out.two_le
      have hlt : a' ^ 2 + m * b' ^ 2 < N := by
        have h1 : 0 < a' ^ 2 + m * b' ^ 2 := Nat.pos_of_ne_zero hN'0
        have hp4 : 4 ≤ p ^ 2 := by nlinarith
        nlinarith [hNfac, h1, hp4]
      have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.out.pos.ne'
      have hval : N.factorization p
          = 2 + (a' ^ 2 + m * b' ^ 2).factorization p := by
        rw [hNfac, Nat.factorization_mul hp2 hN'0, Finsupp.add_apply, hp.out.factorization_pow, Finsupp.single_eq_same]
      rw [hval]
      exact Even.add ⟨1, rfl⟩ (IH _ hlt a' b' rfl hN'0)
    · rw [Nat.factorization_eq_zero_of_not_dvd hpN]
      exact Even.zero

theorem core_of_minkowski_point
    {m : ℕ} (hm : 0 < m) (hsf : Squarefree m)
    {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    {δ c b h' t : ℤ} (hδ : δ = 1 ∨ δ = 2) (hcδ : c = δ * q)
    (hch : c * h' = b ^ 2 + (m : ℤ))
    (hmt : (m : ℤ) ∣ c * t ^ 2 + 1)
    (hcm : IsCoprime c (m : ℤ))
    (hC1 : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ 2 → IsSquare ((-c : ℤ) : ZMod p))
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : (fun (m c b h' t x y z : ℤ) => ((fun (m c b t x y z : ℤ) => t * (c * x + b * y) + m * z) m c b t x y z ^ 2 + (fun (c b h' x y : ℤ) => c * x ^ 2 + 2 * b * x * y + h' * y ^ 2) c b h' x y : ℤ)) (m : ℤ) c b h' t x y z < 2 * m) :
    (fun (n : ℤ) => ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n) (m : ℤ) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
  have hc : 0 < c := by
    rcases hδ with h1 | h1 <;> rw [hcδ, h1] <;> linarith
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hQm := formQ_eq_m hc hmZ hch hmt hcm hne hlt
  have hcpsi := c_mul_formPsi hch x y
  have hv0 : 0 ≤ (fun (c b h' x y : ℤ) => c * x ^ 2 + 2 * b * x * y + h' * y ^ 2) c b h' x y := formPsi_nonneg hc hmZ hch x y
  set v : ℤ := (fun (c b h' x y : ℤ) => c * x ^ 2 + 2 * b * x * y + h' * y ^ 2) c b h' x y with hvd
  set R₁ : ℤ := (fun (m c b t x y z : ℤ) => t * (c * x + b * y) + m * z) (m : ℤ) c b t x y z with hRd
  have hv : R₁ ^ 2 + v = (m : ℤ) := by rw [hRd, hvd]; exact hQm
  have hVv : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg hv0
  have h2sq : ∃ X Y : ℕ, v.toNat = X ^ 2 + Y ^ 2 := by
    rw [Nat.eq_sq_add_sq_iff]
    intro p hpmem hp43
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    haveI : Fact p.Prime := ⟨hpp⟩
    have hpV : p ∣ v.toNat := Nat.dvd_of_mem_primeFactors hpmem
    have hV0 : v.toNat ≠ 0 := (Nat.mem_primeFactors.mp hpmem).2.2
    have hp2 : p ≠ 2 := by omega
    have hpq : p ≠ q := by intro h; rw [h] at hp43; omega
    have hppZ : Prime ((p : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hpp
    have hpvZ : ((p : ℕ) : ℤ) ∣ v := by
      have h := Int.natCast_dvd_natCast.mpr hpV
      rwa [hVv] at h
    have hpc : ¬ ((p : ℕ) : ℤ) ∣ c := by
      rw [hcδ]
      intro hdvd
      rcases hppZ.dvd_mul.mp hdvd with hdδ | hdq
      · rcases hδ with h1 | h1 <;> rw [h1] at hdδ
        · exact hppZ.not_unit (isUnit_of_dvd_one hdδ)
        · have h2' : p ∣ 2 := by exact_mod_cast hdδ
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h2')
      · have hq' : p ∣ q := by exact_mod_cast hdq
        exact hpq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp hq')
    have hpcZ : ((c : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      exact hpc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
    by_cases hpm : p ∣ m
    · -- impossible branch
      exfalso
      have hpmZ : ((p : ℕ) : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hpm
      have hpR : ((p : ℕ) : ℤ) ∣ R₁ := by
        refine hppZ.dvd_of_dvd_pow (n := 2) ?_
        have hRe : R₁ ^ 2 = (m : ℤ) - v := by rw [← hv]; ring
        rw [hRe]
        exact dvd_sub hpmZ hpvZ
      have hpA : ((p : ℕ) : ℤ) ∣ (c * x + b * y) := by
        refine hppZ.dvd_of_dvd_pow (n := 2) ?_
        have hAe : (c * x + b * y) ^ 2 = c * v - (m : ℤ) * y ^ 2 := by
          rw [hvd, hcpsi]; ring
        rw [hAe]
        exact dvd_sub (Dvd.dvd.mul_left hpvZ c) (Dvd.dvd.mul_right hpmZ (y ^ 2))
      obtain ⟨m₁, hm₁⟩ := hpm
      have hpm₁ : ¬ p ∣ m₁ := by
        rintro ⟨k, hk⟩
        have hu := Nat.isUnit_iff.mp (hsf p ⟨k, by rw [hm₁, hk]; ring⟩)
        have h2le := hpp.two_le
        omega
      obtain ⟨R', hR'⟩ := hpR
      obtain ⟨A', hA'⟩ := hpA
      have hmZcast : (m : ℤ) = ((p : ℕ) : ℤ) * ((m₁ : ℕ) : ℤ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hm₁
      have hpne : ((p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
      have hcancel : (c - y ^ 2) * ((m₁ : ℕ) : ℤ)
          = ((p : ℕ) : ℤ) * (c * R' ^ 2 + A' ^ 2) := by
        refine mul_left_cancel₀ hpne ?_
        linear_combination (-c) * hv + hcpsi + (c * (R₁ + ((p : ℕ) : ℤ) * R')) * hR'
          + ((c * x + b * y) + ((p : ℕ) : ℤ) * A') * hA'
          + (-(c - y ^ 2)) * hmZcast
      have hdvd2 : ((p : ℕ) : ℤ) ∣ (c - y ^ 2) := by
        rcases hppZ.dvd_mul.mp ⟨c * R' ^ 2 + A' ^ 2, hcancel⟩ with h | h
        · exact h
        · exact absurd (Int.natCast_dvd_natCast.mp h) hpm₁
      have hsqc : IsSquare ((c : ℤ) : ZMod p) := by
        have h0 : ((c - y ^ 2 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd2
        push_cast at h0
        exact ⟨((y : ℤ) : ZMod p), by linear_combination h0⟩
      have hsqnc : IsSquare ((-c : ℤ) : ZMod p) := hC1 p hpp ⟨m₁, hm₁⟩ hp2
      have hsqneg : IsSquare (-1 : ZMod p) := by
        have hmul := hsqnc.mul hsqc.inv
        have he : ((-c : ℤ) : ZMod p) * ((c : ℤ) : ZMod p)⁻¹ = -1 := by
          push_cast
          field_simp
        rwa [he] at hmul
      rw [ZMod.exists_sq_eq_neg_one_iff] at hsqneg
      exact hsqneg hp43
    · -- descent branch
      have hmp0 : ((m : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        exact hpm ((CharP.cast_eq_zero_iff (ZMod p) p m).mp h0)
      have hnsm : ¬ IsSquare (-((m : ℕ)) : ZMod p) := by
        intro hsq
        have hsqm : IsSquare ((m : ℕ) : ZMod p) := by
          have hveq : ((v : ℤ) : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpvZ
          have hcast := congrArg (fun w : ℤ => (w : ZMod p)) hv
          push_cast at hcast
          rw [hveq] at hcast  -- placeholder; fixed below if needed
          exact ⟨((R₁ : ℤ) : ZMod p), by linear_combination -hcast⟩
        have hone : IsSquare (-1 : ZMod p) := by
          have hmul := hsq.mul hsqm.inv
          have he : (-((m : ℕ)) : ZMod p) * ((m : ℕ) : ZMod p)⁻¹ = -1 := by
            field_simp
          rwa [he] at hmul
        rw [ZMod.exists_sq_eq_neg_one_iff] at hone
        exact hone hp43
      -- ℕ-side equation `c·v = A² + m·y²`
      have hcN : ((c.natAbs : ℕ) : ℤ) = c := Int.natAbs_of_nonneg hc.le
      have hEqN : c.natAbs * v.toNat
          = (c * x + b * y).natAbs ^ 2 + m * y.natAbs ^ 2 := by
        have hcast : ((c.natAbs * v.toNat : ℕ) : ℤ)
            = (((c * x + b * y).natAbs ^ 2 + m * y.natAbs ^ 2 : ℕ) : ℤ) := by
          push_cast
          rw [abs_of_nonneg hc.le, sq_abs, sq_abs, hVv]
          linarith [hcpsi]
        exact_mod_cast hcast
      have hcabs0 : c.natAbs ≠ 0 := by
        intro h0
        rw [Int.natAbs_eq_zero] at h0
        exact hc.ne' h0
      have hprod0 : c.natAbs * v.toNat ≠ 0 := Nat.mul_ne_zero hcabs0 hV0
      have heven := even_factorization_of_not_isSquare hnsm
        (c.natAbs * v.toNat) (c * x + b * y).natAbs y.natAbs hEqN hprod0
      have hpcabs : ¬ p ∣ c.natAbs := by
        intro hdvd
        exact hpc (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd))
      rw [Nat.factorization_mul hcabs0 hV0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hpcabs, zero_add] at heven
      first
      | simpa only [Nat.factorization_def _ hpp] using heven
      | simpa only [Nat.padicValNat_def, Nat.factorization_def _ hpp] using heven
  obtain ⟨X, Y, hXY⟩ := h2sq
  refine ⟨R₁, X, Y, ?_⟩
  have hvXY : v = (X : ℤ) ^ 2 + (Y : ℤ) ^ 2 := by
    rw [← hVv]
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hXY
  linarith [hv, hvXY]

theorem exists_prime_delta (m₀ : ℕ) (hm₀ : 0 < m₀) (hodd : ¬ 2 ∣ m₀)
    (δ : ℕ) (hδ : δ = 1 ∨ δ = 2) (r : ℕ) (hr : r = 1 ∨ r = 5) (N₀ : ℕ) :
    ∃ q : ℕ, q.Prime ∧ N₀ < q ∧ q % 8 = r ∧ (m₀ : ℤ) ∣ (δ : ℤ) * q + 1 := by
  haveI : NeZero m₀ := ⟨hm₀.ne'⟩
  haveI : NeZero (8 * m₀) := ⟨by positivity⟩
  have h8m : Nat.Coprime 8 m₀ := by
    have h2 : Nat.Coprime 2 m₀ := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have h8 := h2.pow_left 3
    norm_num at h8
    exact h8
  have hδu : IsUnit ((δ : ℕ) : ZMod m₀) := by
    rcases hδ with h1 | h1 <;> subst h1
    · simp
    · rw [Nat.cast_ofNat]
      refine (ZMod.isUnit_iff_coprime 2 m₀).mpr ?_
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
  have hru : IsUnit ((r : ℕ) : ZMod 8) := by
    rcases hr with h1 | h1 <;> subst h1
    · simp
    · exact ⟨⟨5, 5, by decide, by decide⟩, by rfl⟩
  set w : ZMod m₀ := -(((δ : ℕ) : ZMod m₀))⁻¹ with hw
  have hwu : IsUnit w := by
    rw [hw]
    have hmul : (-((((δ : ℕ) : ZMod m₀)))⁻¹) * (-(((δ : ℕ) : ZMod m₀))) = 1 := by
      rw [neg_mul_neg, mul_comm]
      exact ZMod.mul_inv_of_unit _ hδu
    exact ⟨⟨_, _, hmul, by rwa [mul_comm] at hmul⟩, rfl⟩
  set e2 := ZMod.chineseRemainder h8m with he2
  set α : ZMod (8 * m₀) := e2.symm (((r : ℕ) : ZMod 8), w) with hα
  have hunitα : IsUnit α := by
    refine IsUnit.map e2.symm ?_
    rw [Prod.isUnit_iff]
    exact ⟨hru, hwu⟩
  obtain ⟨q, hqgt, hqp, hqeq⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunitα N₀
  have hsplit : ((q : ZMod 8), (q : ZMod m₀)) = (((r : ℕ) : ZMod 8), w) := by
    have h1 : e2 ((q : ℕ) : ZMod (8 * m₀)) = (((r : ℕ) : ZMod 8), w) := by
      rw [hqeq, hα, RingEquiv.apply_symm_apply]
    rw [map_natCast] at h1
    rw [← h1, Prod.ext_iff]
    exact ⟨(Prod.fst_natCast q).symm, (Prod.snd_natCast q).symm⟩
  have hq8 : q % 8 = r := by
    have h1 : (q : ZMod 8) = ((r : ℕ) : ZMod 8) := (Prod.mk.injEq _ _ _ _).mp hsplit |>.1
    have h2 : q % 8 = r % 8 := (ZMod.natCast_eq_natCast_iff' q r 8).mp h1
    rcases hr with h3 | h3 <;> omega
  have hqm₀ : (m₀ : ℤ) ∣ (δ : ℤ) * q + 1 := by
    have h1 : (q : ZMod m₀) = w := (Prod.mk.injEq _ _ _ _).mp hsplit |>.2
    have h2 : (((δ : ℤ) * q + 1 : ℤ) : ZMod m₀) = 0 := by
      push_cast
      rw [h1, hw]
      have := ZMod.mul_inv_of_unit _ hδu
      ring_nf
      ring_nf at this
      linear_combination -this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m₀).mp h2
  exact ⟨q, hqp, hqgt, hq8, hqm₀⟩

open scoped NumberTheorySymbols in

theorem jacobi_chain_odd {m : ℕ} (hm2 : m % 2 = 1)
    {δ q : ℕ} (hq4 : q % 4 = 1) (hqodd : q % 2 = 1)
    (hδcase : (δ = 1 ∧ m % 4 = 1) ∨ (δ = 2 ∧ m % 8 = 3))
    (hres : (m : ℤ) ∣ (δ : ℤ) * q + 1) :
    J((-(m : ℤ)) | q) = 1 := by
  have hoddm : Odd m := Nat.odd_iff.mpr hm2
  have hoddq : Odd q := Nat.odd_iff.mpr hqodd
  have h1 : J((-(m : ℤ)) | q) = J((-1 : ℤ) | q) * J(((m : ℕ) : ℤ) | q) := by
    rw [← jacobiSym.mul_left]
    congr 1
    ring
  have h2 : J((-1 : ℤ) | q) = 1 := by
    rw [jacobiSym.at_neg_one hoddq, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hqodd, hq4]
  have h3 : J(((m : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | m) :=
    (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hoddm).symm
  have hδm : Int.gcd ((δ : ℕ) : ℤ) m = 1 := by
    rcases hδcase with ⟨h6, _⟩ | ⟨h6, _⟩ <;> subst h6
    · simp
    · have hcop : Nat.Coprime 2 m :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      simpa [Int.gcd] using hcop
  have h4 : J(((δ : ℕ) : ℤ) | m) * J(((q : ℕ) : ℤ) | m) = J((-1 : ℤ) | m) := by
    rw [← jacobiSym.mul_left]
    refine jacobiSym.mod_left' ?_
    have hmodeq : (((δ : ℕ) : ℤ) * ((q : ℕ) : ℤ)) ≡ (-1 : ℤ) [ZMOD (m : ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show (((δ : ℕ) : ℤ) * ((q : ℕ) : ℤ)) - (-1) = (δ : ℤ) * q + 1 by ring]
        exact hres))
    exact hmodeq
  have hsq := jacobiSym.sq_one hδm
  have h5 : J(((q : ℕ) : ℤ) | m)
      = J(((δ : ℕ) : ℤ) | m) * J((-1 : ℤ) | m) := by
    calc J(((q : ℕ) : ℤ) | m)
        = J(((δ : ℕ) : ℤ) | m) ^ 2 * J(((q : ℕ) : ℤ) | m) := by rw [hsq, one_mul]
      _ = J(((δ : ℕ) : ℤ) | m)
          * (J(((δ : ℕ) : ℤ) | m) * J(((q : ℕ) : ℤ) | m)) := by ring
      _ = J(((δ : ℕ) : ℤ) | m) * J((-1 : ℤ) | m) := by rw [h4]
  rcases hδcase with ⟨h6, hm4⟩ | ⟨h6, hm8⟩ <;> subst h6
  · have e1 : J(((1 : ℕ) : ℤ) | m) = 1 := by
      norm_num [jacobiSym.one_left]
    have e2 : J((-1 : ℤ) | m) = 1 := by
      rw [jacobiSym.at_neg_one hoddm, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm2, hm4]
    rw [h1, h2, h3, h5, e1, e2]
    norm_num
  · have hm4 : m % 4 = 3 := by omega
    have e1 : J(((2 : ℕ) : ℤ) | m) = -1 := by
      rw [show ((2 : ℕ) : ℤ) = (2 : ℤ) by norm_num,
        jacobiSym.at_two hoddm, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hm2, hm8]
    have e2 : J((-1 : ℤ) | m) = -1 := by
      rw [jacobiSym.at_neg_one hoddm, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm2, hm4]
    rw [h1, h2, h3, h5, e1, e2]
    norm_num

open scoped NumberTheorySymbols in

theorem jacobi_chain_even {m₀ : ℕ} (hm₀2 : m₀ % 2 = 1)
    {q : ℕ} (hqodd : q % 2 = 1) (hq4 : q % 4 = 1)
    (hcase : (m₀ % 4 = 1 ∧ q % 8 = 1) ∨ (m₀ % 4 = 3 ∧ q % 8 = 5))
    (hres : (m₀ : ℤ) ∣ (q : ℤ) + 1) :
    J((-((2 * m₀ : ℕ) : ℤ)) | q) = 1 := by
  have hoddm : Odd m₀ := Nat.odd_iff.mpr hm₀2
  have hoddq : Odd q := Nat.odd_iff.mpr hqodd
  have h1 : J((-((2 * m₀ : ℕ) : ℤ)) | q)
      = J((-1 : ℤ) | q) * (J((2 : ℤ) | q) * J(((m₀ : ℕ) : ℤ) | q)) := by
    rw [← jacobiSym.mul_left, ← jacobiSym.mul_left]
    congr 1
    push_cast
    ring
  have h2 : J((-1 : ℤ) | q) = 1 := by
    rw [jacobiSym.at_neg_one hoddq, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hqodd, hq4]
  have h3 : J(((m₀ : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | m₀) :=
    (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hoddm).symm
  have h4 : J(((q : ℕ) : ℤ) | m₀) = J((-1 : ℤ) | m₀) := by
    refine jacobiSym.mod_left' ?_
    have hmodeq : (((q : ℕ) : ℤ)) ≡ (-1 : ℤ) [ZMOD (m₀ : ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show (((q : ℕ) : ℤ)) - (-1) = (q : ℤ) + 1 by ring]
        exact hres))
    exact hmodeq
  rcases hcase with ⟨hm4, hq8⟩ | ⟨hm4, hq8⟩
  · have e1 : J((2 : ℤ) | q) = 1 := by
      rw [jacobiSym.at_two hoddq, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hqodd, hq8]
    have e2 : J((-1 : ℤ) | m₀) = 1 := by
      rw [jacobiSym.at_neg_one hoddm, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm₀2, hm4]
    rw [h1, h2, h3, h4, e1, e2]
    norm_num
  · have e1 : J((2 : ℤ) | q) = -1 := by
      rw [jacobiSym.at_two hoddq, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hqodd, hq8]
    have e2 : J((-1 : ℤ) | m₀) = -1 := by
      rw [jacobiSym.at_neg_one hoddm, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm₀2, hm4]
    rw [h1, h2, h3, h4, e1, e2]
    norm_num

theorem exists_b_h' {m q : ℕ} [Fact q.Prime] (hqodd : q % 2 = 1)
    {δ : ℕ} (hδ : δ = 1 ∨ δ = 2) (hmδ : δ = 2 → m % 2 = 1)
    (hsq : IsSquare (-((m : ℕ) : ZMod q))) :
    ∃ b h' : ℤ, ((δ : ℤ) * q) * h' = b ^ 2 + (m : ℤ) := by
  obtain ⟨r, hr⟩ := hsq
  have hb₀ : (q : ℤ) ∣ ((r.val : ℤ)) ^ 2 + m := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    push_cast at hr ⊢
    rw [ZMod.natCast_rightInverse r]
    linear_combination -hr
  rcases hδ with h1 | h1 <;> subst h1
  · obtain ⟨h', hh'⟩ := hb₀
    refine ⟨(r.val : ℤ), h', ?_⟩
    push_cast
    linarith [hh']
  · have hm2 := hmδ rfl
    set b : ℤ := if 2 ∣ (r.val : ℤ) then (r.val : ℤ) + q else (r.val : ℤ) with hb
    have hqb : (q : ℤ) ∣ b ^ 2 + m := by
      rw [hb]
      split_ifs with h
      · have hexp : ((r.val : ℤ) + q) ^ 2 + m
            = ((r.val : ℤ) ^ 2 + m) + (q : ℤ) * (2 * r.val + q) := by ring
        rw [hexp]
        exact dvd_add hb₀ (Dvd.intro _ rfl)
      · exact hb₀
    have hbodd : ¬ (2 : ℤ) ∣ b := by
      rw [hb]
      split_ifs with h
      · intro h2
        omega
      · exact h
    have h2b : (2 : ℤ) ∣ b ^ 2 + m := by
      obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 1 := ⟨(b - 1) / 2, by omega⟩
      obtain ⟨j, hj⟩ : ∃ j, (m : ℤ) = 2 * j + 1 := ⟨((m : ℤ) - 1) / 2, by omega⟩
      exact ⟨2 * k ^ 2 + 2 * k + j + 1, by rw [hk, hj]; ring⟩
    have hcop : IsCoprime (2 : ℤ) (q : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hc : Nat.Coprime 2 q :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      simpa [Int.gcd] using hc
    obtain ⟨h', hh'⟩ := hcop.mul_dvd h2b hqb
    refine ⟨b, h', ?_⟩
    push_cast
    linarith [hh']

theorem exists_ankeny_data {m : ℕ} (hm : 0 < m)
    (hmod : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) :
    ∃ (q : ℕ) (δ c b h' t : ℤ),
      q.Prime ∧ q % 4 = 1 ∧ (δ = 1 ∨ δ = 2) ∧ c = δ * q ∧
      c * h' = b ^ 2 + (m : ℤ) ∧ ((m : ℤ) ∣ c * t ^ 2 + 1) ∧
      IsCoprime c (m : ℤ) ∧
      (∀ p : ℕ, p.Prime → p ∣ m → p ≠ 2 → IsSquare ((-c : ℤ) : ZMod p)) := by
  by_cases hpar : m % 2 = 1
  · -- odd case
    set δN : ℕ := if m % 8 = 3 then 2 else 1 with hδN
    have hδN12 : δN = 1 ∨ δN = 2 := by rw [hδN]; split_ifs <;> simp
    obtain ⟨q, hqp, hqgt, hq8, hres⟩ :=
      exists_prime_delta m hm (by omega) δN hδN12 1 (Or.inl rfl) m
    haveI : Fact q.Prime := ⟨hqp⟩
    have hq4 : q % 4 = 1 := by omega
    have hqodd : q % 2 = 1 := by omega
    have hδcase : (δN = 1 ∧ m % 4 = 1) ∨ (δN = 2 ∧ m % 8 = 3) := by
      rw [hδN]
      split_ifs with h
      · exact Or.inr ⟨rfl, h⟩
      · exact Or.inl ⟨rfl, by omega⟩
    have hJ := jacobi_chain_odd hpar hq4 hqodd hδcase hres
    have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
      have hs := ZMod.isSquare_of_jacobiSym_eq_one hJ
      push_cast at hs
      exact hs
    obtain ⟨b, h', hch⟩ := exists_b_h' hqodd hδN12 (fun _ => hpar) hsq
    have hqm : Nat.Coprime q m := by
      have hd1 : (Nat.gcd q m : ℤ) ∣ (δN : ℤ) * q + 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q m)) hres
      have hd2 : (Nat.gcd q m : ℤ) ∣ (δN : ℤ) * q :=
        Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q m)) _
      have hd3 : (Nat.gcd q m : ℤ) ∣ 1 := by
        have hsub := dvd_sub hd1 hd2
        simpa using hsub
      have hd4 : (Nat.gcd q m : ℤ) = 1 :=
        Int.eq_one_of_dvd_one (by positivity) hd3
      exact_mod_cast hd4
    have hδm : Nat.Coprime δN m := by
      rcases hδN12 with h1 | h1 <;> rw [h1]
      · exact Nat.coprime_one_left m
      · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    have hcm : IsCoprime ((δN : ℤ) * q) ((m : ℕ) : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hcast : ((δN : ℤ) * q) = (((δN * q : ℕ)) : ℤ) := by push_cast; ring
      rw [hcast, Int.gcd_natCast_natCast]
      exact Nat.Coprime.mul_left hδm hqm
    refine ⟨q, (δN : ℤ), (δN : ℤ) * q, b, h', 1, hqp, hq4, ?_, rfl, hch, ?_, hcm, ?_⟩
    · rcases hδN12 with h1 | h1
      · exact Or.inl (by rw [h1]; norm_num)
      · exact Or.inr (by rw [h1]; norm_num)
    · rw [one_pow, mul_one]
      exact hres
    · intro p hpp hpm hp2
      have hpd : ((p : ℕ) : ℤ) ∣ (δN : ℤ) * q + 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hpm) hres
      have h0 : (((δN : ℤ) * q + 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
      refine ⟨1, ?_⟩
      push_cast at h0 ⊢
      linear_combination -h0
  · -- even case
    have hm₀odd : (m / 2) % 2 = 1 := by omega
    have hm₀pos : 0 < m / 2 := by omega
    have hm2 : m = 2 * (m / 2) := by omega
    set r : ℕ := if m % 8 = 2 then 1 else 5 with hrdef
    have hr15 : r = 1 ∨ r = 5 := by rw [hrdef]; split_ifs <;> simp
    obtain ⟨q, hqp, hqgt, hq8, hres⟩ :=
      exists_prime_delta (m / 2) hm₀pos (by omega) 1 (Or.inl rfl) r hr15 m
    haveI : Fact q.Prime := ⟨hqp⟩
    have hq4 : q % 4 = 1 := by rcases hr15 with h | h <;> omega
    have hqodd : q % 2 = 1 := by rcases hr15 with h | h <;> omega
    have hres' : ((m / 2 : ℕ) : ℤ) ∣ (q : ℤ) + 1 := by
      have hres2 := hres
      rw [Nat.cast_one, one_mul] at hres2
      exact hres2
    have hcase : ((m / 2) % 4 = 1 ∧ q % 8 = 1) ∨ ((m / 2) % 4 = 3 ∧ q % 8 = 5) := by
      rw [hrdef] at hq8
      split_ifs at hq8 with h
      · exact Or.inl ⟨by omega, hq8⟩
      · exact Or.inr ⟨by omega, hq8⟩
    have hJ := jacobi_chain_even hm₀odd hqodd hq4 hcase hres'
    have hJm : jacobiSym (-(m : ℤ)) q = 1 := by
      have hmcast : ((m : ℕ) : ℤ) = ((2 * (m / 2) : ℕ) : ℤ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hm2
      rw [hmcast]
      exact hJ
    have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
      have hs := ZMod.isSquare_of_jacobiSym_eq_one hJm
      push_cast at hs
      exact hs
    obtain ⟨b, h', hch⟩ :=
      exists_b_h' hqodd (Or.inl rfl) (fun h => absurd h (by norm_num)) hsq
    have hmdvd : (m : ℤ) ∣ (q : ℤ) + 1 := by
      have h2d : (2 : ℤ) ∣ (q : ℤ) + 1 := by omega
      have hcop2 : IsCoprime (2 : ℤ) ((m / 2 : ℕ) : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one,
          show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, Int.gcd_natCast_natCast]
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      have hmul := hcop2.mul_dvd h2d hres'
      have hmcast : ((m : ℕ) : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) := by
        push_cast
        omega
      rw [hmcast]
      exact hmul
    have hqm : Nat.Coprime q m := by
      have hd1 : (Nat.gcd q m : ℤ) ∣ (q : ℤ) + 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q m)) hmdvd
      have hd2 : (Nat.gcd q m : ℤ) ∣ (q : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q m)
      have hd3 : (Nat.gcd q m : ℤ) ∣ 1 := by
        have hsub := dvd_sub hd1 hd2
        simpa using hsub
      have hd4 : (Nat.gcd q m : ℤ) = 1 :=
        Int.eq_one_of_dvd_one (by positivity) hd3
      exact_mod_cast hd4
    have hcm : IsCoprime ((1 : ℤ) * q) ((m : ℕ) : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, one_mul, Int.gcd_natCast_natCast]
      exact hqm
    refine ⟨q, 1, (1 : ℤ) * q, b, h', 1, hqp, hq4, Or.inl rfl, rfl, ?_, ?_, hcm, ?_⟩
    · have hch2 := hch
      rw [Nat.cast_one] at hch2
      exact hch2
    · rw [one_pow, mul_one, one_mul]
      exact hmdvd
    · intro p hpp hpm hp2
      have hpm₀ : p ∣ m / 2 := by
        rcases (Nat.Prime.dvd_mul hpp).mp (hm2 ▸ hpm) with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h) hp2
        · exact h
      have hpd : ((p : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hpm₀) hres'
      have h0 : (((q : ℤ) + 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
      refine ⟨1, ?_⟩
      push_cast at h0 ⊢
      linear_combination -h0

theorem isSum3Sq_of_minkowskiPoint (W3 : (∀ m c b h' t : ℤ, 0 < m → 0 < c → c * h' = b ^ 2 + m → ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧ (fun (m c b h' t x y z : ℤ) => (fun (m c b t x y z : ℤ) => t * (c * x + b * y) + m * z) m c b t x y z ^ 2 + (fun (c b h' x y : ℤ) => c * x ^ 2 + 2 * b * x * y + h' * y ^ 2) c b h' x y) m c b h' t x y z < 2 * m)) :
    ∀ n : ℕ, 0 < n → (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) →
      (fun (n : ℤ) => ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n) (n : ℤ) := by
  refine ThreeSquares.isSum3Sq_of_core ?_
  intro m hsf hmod
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
  obtain ⟨q, δ, c, b, h', t, hqp, hq4, hδ, hcδ, hch, hmt, hcm, hC1⟩ :=
    exists_ankeny_data hm hmod
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hqp.pos
  have hc : 0 < c := by
    rcases hδ with h1 | h1 <;> rw [hcδ, h1] <;> linarith
  obtain ⟨x, y, z, hne, hlt⟩ :=
    W3 ((m : ℕ) : ℤ) c b h' t (by exact_mod_cast hm) hc hch
  exact core_of_minkowski_point hm hsf hqp hq4 hδ hcδ hch hmt hcm hC1 hne hlt
end Ankeny

open Matrix
namespace Ankeny

private lemma gamma_five_half : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
  rw [Real.Gamma_add_one (by norm_num), show ((3 : ℝ) / 2) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

private lemma sqrt_pi_pos : 0 < Real.sqrt Real.pi :=
  Real.sqrt_pos.mpr Real.pi_pos

private lemma volume_const_gt {m : ℝ} (hm : 0 < m) :
    8 * (m * Real.sqrt m)
      < Real.sqrt (2 * m) ^ 3
        * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1)) := by
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsπ := sqrt_pi_pos
  have h2m : Real.sqrt (2 * m) = Real.sqrt 2 * Real.sqrt m :=
    Real.sqrt_mul (by norm_num) m
  have hmm : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm.le
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hππ : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hπ3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hs21 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hgam : Real.sqrt Real.pi ^ 3 / (3 / 4 * Real.sqrt Real.pi)
      = 4 / 3 * Real.pi := by
    rw [div_eq_iff (by positivity)]
    linear_combination Real.sqrt Real.pi * hππ
  have hcube : (Real.sqrt 2 * Real.sqrt m) ^ 3
      = 2 * Real.sqrt 2 * (m * Real.sqrt m) := by
    linear_combination (Real.sqrt 2 * Real.sqrt m ^ 3) * h22
      + (2 * Real.sqrt 2 * Real.sqrt m) * hmm
  rw [gamma_five_half, h2m, hgam, hcube,
    show 2 * Real.sqrt 2 * (m * Real.sqrt m) * (4 / 3 * Real.pi)
      = 2 * Real.sqrt 2 * (4 / 3 * Real.pi) * (m * Real.sqrt m) by ring]
  refine mul_lt_mul_of_pos_right ?_ (mul_pos hm hsm)
  nlinarith [hπ3, hs21, hs2]

private lemma matM_entries (m c b t : ℝ) (w : Fin 3 → ℝ) :
    ((fun (m c b t : ℝ) => !![t * c, t * b, m; Real.sqrt c, b / Real.sqrt c, 0; 0, Real.sqrt (m / c), 0]) m c b t).mulVec w 0 = t * c * w 0 + t * b * w 1 + m * w 2
    ∧ ((fun (m c b t : ℝ) => !![t * c, t * b, m; Real.sqrt c, b / Real.sqrt c, 0; 0, Real.sqrt (m / c), 0]) m c b t).mulVec w 1
        = Real.sqrt c * w 0 + b / Real.sqrt c * w 1
    ∧ ((fun (m c b t : ℝ) => !![t * c, t * b, m; Real.sqrt c, b / Real.sqrt c, 0; 0, Real.sqrt (m / c), 0]) m c b t).mulVec w 2 = Real.sqrt (m / c) * w 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma matM_det {m c b t : ℝ} (hc : 0 < c) :
    ((fun (m c b t : ℝ) => !![t * c, t * b, m; Real.sqrt c, b / Real.sqrt c, 0; 0, Real.sqrt (m / c), 0]) m c b t).det = m * Real.sqrt m := by
  have h1 : Real.sqrt c * Real.sqrt (m / c) = Real.sqrt m := by
    rw [← Real.sqrt_mul hc.le, mul_div_cancel₀ _ hc.ne']
  rw [Matrix.det_fin_three]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_fin_const,
    Matrix.cons_val_fin_one, Matrix.of_apply]
  linear_combination m * h1

private lemma matM_normsq {m c b h' t : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hch : c * h' = b ^ 2 + m) (w : Fin 3 → ℝ) :
    (((fun (m c b t : ℝ) => !![t * c, t * b, m; Real.sqrt c, b / Real.sqrt c, 0; 0, Real.sqrt (m / c), 0]) m c b t).mulVec w 0) ^ 2 + (((fun (m c b t : ℝ) => !![t * c, t * b, m; Real.sqrt c, b / Real.sqrt c, 0; 0, Real.sqrt (m / c), 0]) m c b t).mulVec w 1) ^ 2
      + (((fun (m c b t : ℝ) => !![t * c, t * b, m; Real.sqrt c, b / Real.sqrt c, 0; 0, Real.sqrt (m / c), 0]) m c b t).mulVec w 2) ^ 2
      = (t * (c * w 0 + b * w 1) + m * w 2) ^ 2
        + (c * w 0 ^ 2 + 2 * b * w 0 * w 1 + h' * w 1 ^ 2) := by
  obtain ⟨e0, e1, e2⟩ := matM_entries m c b t w
  rw [e0, e1, e2]
  set sc : ℝ := Real.sqrt c with hscdef
  set u : ℝ := Real.sqrt (m / c) with hudef
  have hscpos : 0 < sc := Real.sqrt_pos.mpr hc
  have hscne : sc ≠ 0 := hscpos.ne'
  have hsc : sc * sc = c := Real.mul_self_sqrt hc.le
  have hu : u * u * c = m := by
    rw [hudef, Real.mul_self_sqrt (by positivity)]
    exact div_mul_cancel₀ m hc.ne'
  have hbs : b / sc = b * sc / c := by
    rw [div_eq_div_iff hscne hc.ne']
    linear_combination (-b) * hsc
  rw [hbs]
  field_simp
  ring_nf
  linear_combination (w 1 ^ 2 * c) * hu + ((c * w 0 + b * w 1) ^ 2) * hsc
    + (-(c * w 1 ^ 2)) * hch

open MeasureTheory in

private theorem exists_int_point {m c b h' t : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hch : c * h' = b ^ 2 + m) :
    ∃ n : Fin 3 → ℤ, ¬(n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0) ∧
      (t * (c * (n 0 : ℝ) + b * (n 1 : ℝ)) + m * (n 2 : ℝ)) ^ 2
        + (c * (n 0 : ℝ) ^ 2 + 2 * b * (n 0 : ℝ) * (n 1 : ℝ)
            + h' * (n 1 : ℝ) ^ 2) < 2 * m := by
  classical
  have hsqm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have h2m : (0 : ℝ) < 2 * m := by linarith
  have hrpos : (0 : ℝ) < Real.sqrt (2 * m) := Real.sqrt_pos.mpr h2m
  have hdet : LinearMap.det (Matrix.toLin' ((fun (m c b t : ℝ) => !![t * c, t * b, m; Real.sqrt c, b / Real.sqrt c, 0; 0, Real.sqrt (m / c), 0]) m c b t)) = m * Real.sqrt m := by
    rw [LinearMap.det_toLin']
    exact matM_det hc
  have hdetpos : (0 : ℝ) < m * Real.sqrt m := mul_pos hm hsqm
  have hdetne : LinearMap.det (Matrix.toLin' ((fun (m c b t : ℝ) => !![t * c, t * b, m; Real.sqrt c, b / Real.sqrt c, 0; 0, Real.sqrt (m / c), 0]) m c b t)) ≠ 0 := by
    rw [hdet]
    exact hdetpos.ne'
  have hs₀ball : {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * m}
      = (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
          Metric.ball 0 (Real.sqrt (2 * m)) := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    rw [EuclideanSpace.norm_eq]
    have hcoords : ∀ i : Fin 3,
        ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3)) i‖ = |v i| := fun i => rfl
    simp only [hcoords, Fin.sum_univ_three, sq_abs]
    rw [Real.sqrt_lt_sqrt_iff (by positivity)]
  have hs₀vol : volume {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * m}
      = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt (2 * m))) := by
    rw [hs₀ball]
    exact (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      measurableSet_ball.nullMeasurableSet
  have hs₀conv : Convex ℝ {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * m} := by
    rw [hs₀ball]
    exact Convex.linear_preimage
      (f := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap)
      (convex_ball 0 _)
  set S : Set (Fin 3 → ℝ) :=
    ⇑(Matrix.toLin' ((fun (m c b t : ℝ) => !![t * c, t * b, m; Real.sqrt c, b / Real.sqrt c, 0; 0, Real.sqrt (m / c), 0]) m c b t)) ⁻¹'
      {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * m} with hSdef
  have hSconv : Convex ℝ S :=
    Convex.linear_preimage hs₀conv (Matrix.toLin' ((fun (m c b t : ℝ) => !![t * c, t * b, m; Real.sqrt c, b / Real.sqrt c, 0; 0, Real.sqrt (m / c), 0]) m c b t))
  have hSsymm : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    simp only [hSdef, Set.mem_preimage, map_neg, Set.mem_setOf_eq, Pi.neg_apply,
      neg_sq] at hx ⊢
    exact hx
  have hSvol : volume S
      = ENNReal.ofReal ((m * Real.sqrt m)⁻¹)
        * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt (2 * m))) := by
    rw [hSdef, Measure.addHaar_preimage_linearMap volume hdetne, hdet,
      hs₀vol, abs_of_pos (inv_pos.mpr hdetpos)]
  have hfund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) volume
  have hvolF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have hone : (Matrix.of ⇑(Pi.basisFun ℝ (Fin 3)))
        = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j
      simp [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [hone, Matrix.det_one]
    simp
  have hballvol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3))
        (Real.sqrt (2 * m)))
      = ENNReal.ofReal (Real.sqrt (2 * m) ^ 3
          * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1))) := by
    rw [EuclideanSpace.volume_ball]
    rw [← ENNReal.ofReal_pow hrpos.le, ← ENNReal.ofReal_mul (by positivity)]
    norm_num [Fintype.card_fin]
  have hineq : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)))
      * 2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume S := by
    rw [hvolF, one_mul, hSvol, hballvol, ← ENNReal.ofReal_mul (by positivity)]
    have hrank : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by
      simp
    rw [hrank, show ((2 : ENNReal) ^ 3) = ENNReal.ofReal 8 by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ENNReal.ofReal_pow (by norm_num)]
      norm_num]
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have hkey := volume_const_gt hm
    rw [lt_inv_mul_iff₀ hdetpos]
    linarith
  haveI : Countable
      ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))).toAddSubgroup :=
    (inferInstance :
      Countable ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))))
  obtain ⟨x, hx0, hxS⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hfund hSsymm hSconv hineq
  have hxmem : (x : Fin 3 → ℝ)
      ∈ Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3))) := by
    have := x.2
    rwa [Submodule.mem_toAddSubgroup] at this
  obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hxmem
  have hxfun : ∀ j, (x : Fin 3 → ℝ) j = (n j : ℝ) := by
    intro j
    rw [← hn]
    simp [Pi.basisFun_apply, Pi.single_apply, zsmul_eq_mul]
  refine ⟨n, ?_, ?_⟩
  · rintro ⟨h0, h1, h2⟩
    apply hx0
    have hcoe : (x : Fin 3 → ℝ) = 0 := by
      funext j
      rw [hxfun j]
      fin_cases j <;> simp [h0, h1, h2]
    exact (ZeroMemClass.coe_eq_zero).mp hcoe
  · have hxS' := hxS
    rw [hSdef, Set.mem_preimage, Matrix.toLin'_apply, Set.mem_setOf_eq] at hxS'
    rw [matM_normsq hm hc hch] at hxS'
    rw [hxfun 0, hxfun 1, hxfun 2] at hxS'
    exact hxS'

theorem minkowskiPoint_holds : (∀ m c b h' t : ℤ, 0 < m → 0 < c → c * h' = b ^ 2 + m → ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧ (fun (m c b h' t x y z : ℤ) => (fun (m c b t x y z : ℤ) => t * (c * x + b * y) + m * z) m c b t x y z ^ 2 + (fun (c b h' x y : ℤ) => c * x ^ 2 + 2 * b * x * y + h' * y ^ 2) c b h' x y) m c b h' t x y z < 2 * m) := by
  intro m c b h' t hm hc hch
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hchR : (c : ℝ) * (h' : ℝ) = (b : ℝ) ^ 2 + (m : ℝ) := by exact_mod_cast hch
  obtain ⟨n, hn0, hnlt⟩ := exists_int_point (t := (t : ℝ)) hmR hcR hchR
  refine ⟨n 0, n 1, n 2, hn0, ?_⟩
  have hcast : (((fun (m c b h' t x y z : ℤ) => (fun (m c b t x y z : ℤ) => t * (c * x + b * y) + m * z) m c b t x y z ^ 2 + (fun (c b h' x y : ℤ) => c * x ^ 2 + 2 * b * x * y + h' * y ^ 2) c b h' x y) m c b h' t (n 0) (n 1) (n 2) : ℤ) : ℝ)
      < (((2 : ℤ) * m : ℤ) : ℝ) := by
    dsimp only
    push_cast
    ring_nf
    ring_nf at hnlt
    linarith
  exact_mod_cast hcast

theorem sum_three_squares (n : ℕ) (hn : 0 < n)
    (hform : ∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) :=
  isSum3Sq_of_minkowskiPoint minkowskiPoint_holds n hn hform
end Ankeny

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

private lemma cover (s t u : List ℕ) (M : ℕ)
    (h : let A := s.foldl (fun r x => r ||| (1 <<< x^2)) (0 : ℕ)
         let B := t.foldl (fun r y => r ||| (A <<< (2*(y+1)^2))) (0 : ℕ)
         let C := u.foldl (fun r z => r ||| (B <<< ((z+1)*(z+2)/2))) (0 : ℕ)
         (C ||| 7) % 2^M = 2^M-1)
    {n : ℕ} (hn : 2 < n) (hm : n < M) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = n := by
  have ht := congrArg (fun r : ℕ => r.testBit n) h
  have h7 : Nat.testBit 7 n = false := by
    change Nat.testBit (2^3-1) n = false
    simp only [Nat.testBit_two_pow_sub_one, Nat.not_lt.mpr hn, decide_false]
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    hm, h7, Bool.or_false, decide_true, Bool.true_and] at ht
  obtain ⟨i,z,_,hz,ez⟩ := one_shift u (fun z => (z+1)*(z+2)/2) _ _ ht
  obtain ⟨j,y,_,hy,ey⟩ := one_shift t (fun y => 2*(y+1)^2) _ _ hz
  obtain ⟨k,x,_,hx,ex⟩ := one_shift s (fun x => x^2) _ _ hy
  change (2^0 : ℕ).testBit k = true at hx
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hx
  exact ⟨x,y+1,z+1,by omega,by omega,by change x^2 + 2*(y+1)^2 + (z+1)*(z+2)/2 = n; omega⟩

set_option maxRecDepth 36000 in
set_option maxHeartbeats 6000000 in
private lemma finite_range {n : ℕ} (hn : 2 < n) (he : n < 16777216) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = n := by
  exact cover (List.range 500) (List.range 400) (List.range 5793) 16777216
    (by decide +kernel) hn he

private lemma qres (u : ℤ) : u^2 % 8 = if u % 2 = 1 then 1 else if u % 4 = 0 then 0 else 4 := by
  have hz : u^2%8=(u%8)^2%8 := ((Int.mod_modEq u 8).pow 2).symm
  rw [hz]
  have hv : u % 8 = 0 ∨ u % 8 = 1 ∨ u % 8 = 2 ∨ u % 8 = 3 ∨
      u % 8 = 4 ∨ u % 8 = 5 ∨ u % 8 = 6 ∨ u % 8 = 7 := by omega
  split_ifs <;> rcases hv with e|e|e|e|e|e|e|e <;> first | omega | (rw [e]; decide)

private lemma parity (n : ℕ) (u v w : ℤ) (h : u^2+v^2+2*w^2=8*(n:ℤ)+1) (hu : u%2=1) :
    v%4=0 ∧ w%2=0 := by
  have u2 := qres u
  rw [if_pos hu] at u2
  have v2 := qres v
  have w2 := qres w
  split_ifs at v2 w2 <;> omega

private lemma represented {n : ℕ} {u v w : ℤ} (h : u^2+v^2+2*w^2=8*(n:ℤ)+1) (hu : u%2=1)
    (hv : v ≠ 0) (hz : |u| ≠ 1) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = n := by
  obtain ⟨v4,w2⟩ := parity n u v w h hu
  have uu : u.natAbs ≠ 1 := by
    intro he
    apply hz
    rw [← Int.natCast_natAbs,he]
    norm_num
  have h1 : u.natAbs = 2 * (u.natAbs/2) + 1 := by omega
  have h2 : v.natAbs = 4 * (v.natAbs/4) := by omega
  have h3 : w.natAbs = 2 * (w.natAbs/2) := by omega
  have hh : u.natAbs^2+v.natAbs^2+2*w.natAbs^2=8*n+1 := by
    apply Int.ofNat_inj.mp
    push_cast
    simpa only [sq_abs] using h
  let z := u.natAbs/2
  let y := v.natAbs/4
  let x := w.natAbs/2
  have hd : (2*z+1)^2 + (4*y)^2 + 2*(2*x)^2 = 8*n+1 := by
    rwa [← show u.natAbs=2*z+1 from h1, ← show v.natAbs=4*y from h2, ← show w.natAbs=2*x from h3]
  refine ⟨x,y,z,by unfold y; omega,by unfold z; omega,?_⟩
  have hq := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self z)
  nlinarith only [hd,hq]

private lemma ternary (n : ℕ) (a b c : ℤ)
    (h : a^2+b^2+c^2=16*(n:ℤ)+2) :
    ∃ u v w : ℤ, u^2+v^2+2*w^2=8*(n:ℤ)+1 ∧ u%2=1 := by
  have aux (i j k : ℤ) (hi : i%2=1) (hj : j%2=1) (hk : k%2=0)
      (E : i^2+j^2+k^2=16*(n:ℤ)+2) :
      ∃ u v w : ℤ, u^2+v^2+2*w^2=8*(n:ℤ)+1 ∧ u%2=1 := by
    let s := (i+j)/2
    let t := (i-j)/2
    let r := k/2
    have hs : 2*s=i+j := by unfold s; omega
    have ht : 2*t=i-j := by unfold t; omega
    have hr : 2*r=k := by unfold r; omega
    have eq : s^2+t^2+2*r^2=8*(n:ℤ)+1 := by
      have h1 := congrArg (fun x : ℤ => x^2) hs
      have h2 := congrArg (fun x : ℤ => x^2) ht
      have h3 := congrArg (fun x : ℤ => x^2) hr
      nlinarith only [h1,h2,h3,E]
    by_cases so : s%2=1
    · exact ⟨s,t,r,eq,so⟩
    · exact ⟨t,s,r,by rwa [add_comm (t^2)],by omega⟩
  have A := qres a
  have B := qres b
  have C := qres c
  have e : a%2=1 ∧ b%2=1 ∧ c%2=0 ∨ a%2=1 ∧ c%2=1 ∧ b%2=0 ∨
      b%2=1 ∧ c%2=1 ∧ a%2=0 := by
    split_ifs at A B C <;> omega
  rcases e with ⟨e,f,g⟩ | ⟨e,f,g⟩ | ⟨e,f,g⟩
  · exact aux a b c e f g h
  · exact aux a c b e f g (by linarith)
  · exact aux b c a e f g (by linarith)
private lemma solve_bound {x y a b c d : ℤ}
    (h1 : |a*x+b*y| ≤ 117) (h2 : |c*x+d*y| ≤ 117)
    (hb : |b| ≤ 64) (hd : |d| ≤ 64) (h : 4 ≤ |a*d-b*c|) : |x| ≤ 3744 := by
  have le : 4*|x| ≤ 117*64+117*64 := by
    calc
      _ ≤ |a*d-b*c| * |x| := mul_le_mul_of_nonneg_right h (abs_nonneg _)
      _ = |(a*x+b*y)*d-(c*x+d*y)*b| := by rw [← abs_mul]; congr 1; ring
      _ ≤ |(a*x+b*y)*d| + |(c*x+d*y)*b| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul h1 hd (abs_nonneg _) (by decide))
          (mul_le_mul h2 hb (abs_nonneg _) (by decide))
  omega

private lemma bounded_line {a b c v w p : ℤ}
    (ha : |a| ≤ 64) (hp : 0 < p) (he : p ≤ 53)
    (h : |a+b*v+c*w| ≤ p) : |b*v+c*w| ≤ 117 := by
  have := abs_le.mp ha
  have := abs_le.mp h
  exact abs_le.mpr (by omega)

private lemma line_pair {n : ℕ} {b c B C v w : ℤ}
    (hl : 16777216 ≤ n) (hn : (1:ℤ)^2+v^2+2*w^2=8*(n:ℤ)+1)
    (l : |b*v+c*w| ≤ 117) (r : |B*v+C*w| ≤ 117)
    (hb : |b| ≤ 64) (hc : |c| ≤ 64) (hB : |B| ≤ 64) (hC : |C| ≤ 64)
    (hd : 4 ≤ |b*C-c*B|) : False := by
  have hv := abs_le.mp (solve_bound l r hc hC hd)
  have dw : 4 ≤ |c*B-b*C| := by rwa [← neg_sub, abs_neg]
  have hw := abs_le.mp (solve_bound (x := w) (y := v) (a := c) (b := b) (c := C) (d := B)
    (by rwa [add_comm]) (by rwa [add_comm]) hb hB dw)
  have hn' : (16777216 : ℤ) ≤ n := by exact_mod_cast hl
  nlinarith [mul_nonneg (sub_nonneg.mpr hv.1) (sub_nonneg.mpr hv.2),
    mul_nonneg (sub_nonneg.mpr hw.1) (sub_nonneg.mpr hw.2)]
private lemma rotate_integral {p u v w : ℤ} {n : ℕ}
    (hp : 0 < p) (ho : p%2=1)
    (hu : u%2=1) (hn : u^2+v^2+2*w^2=8*(n:ℤ)+1)
    {a b c d e f g h i : ℤ} (hm : a^2+d^2+2*g^2=p^2 ∧ b^2+e^2+2*h^2=p^2 ∧ c^2+f^2+2*i^2=2*p^2 ∧
      a*b+d*e+2*g*h=0 ∧ a*c+d*f+2*g*i=0 ∧ b*c+e*f+2*h*i=0 ∧
      a%2=1 ∧ b%2=0 ∧ c%2=0 ∧ d%8=4 ∧ f%4=0 ∧
      |a| ≤ 64 ∧ |b| ≤ 64 ∧ |c| ≤ 64 ∧ |d| ≤ 64 ∧ |e| ≤ 64 ∧ |f| ≤ 64) (hs : (a*u+b*v+c*w)%p=0 ∧ (d*u+e*v+f*w)%p=0 ∧ (g*u+h*v+i*w)%p=0) :
    ∃ U V W : ℤ, U^2+V^2+2*W^2=8*(n:ℤ)+1 ∧ U%2=1 ∧
      a*u+b*v+c*w=p*U ∧ d*u+e*v+f*w=p*V ∧ (v=0 → V≠0) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,ha,hb,hc,hd,hf,_⟩ := hm
  obtain ⟨s1,s2,s3⟩ := hs
  obtain ⟨U,eu⟩ := Int.dvd_of_emod_eq_zero s1
  obtain ⟨V,ev⟩ := Int.dvd_of_emod_eq_zero s2
  obtain ⟨W,ew⟩ := Int.dvd_of_emod_eq_zero s3
  have par : U%2=1 := by
    have ht := congrArg (fun t : ℤ => t%2) eu
    change (a*u+b*v+c*w)%2 = p*U%2 at ht
    rw [Int.add_emod,Int.add_emod (a*u) (b*v),Int.mul_emod a,Int.mul_emod b,Int.mul_emod c,
      Int.mul_emod p,ha,hu,hb,hc,ho] at ht
    omega
  refine ⟨U,V,W,?_,par,eu,ev,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne')
    rw [← hn]
    calc
      _ = (p*U)^2 + (p*V)^2 + 2*(p*W)^2 := by ring
      _ = _ := by
        rw [← eu, ← ev, ← ew]
        linear_combination u^2*h1 + v^2*h2 + w^2*h3 + 2*u*v*h4 + 2*u*w*h5 + 2*v*w*h6
  · intro hv hV
    have hw := (parity n u v w hn hu).2
    obtain ⟨k,hk⟩ : ∃ k : ℤ, d=8*k+4 := ⟨d/8,by omega⟩
    obtain ⟨s,hs⟩ : ∃ s : ℤ, u=2*s+1 := ⟨u/2,by omega⟩
    obtain ⟨t,ht⟩ : ∃ t : ℤ, f=4*t := ⟨f/4,by omega⟩
    obtain ⟨r,hr⟩ : ∃ r : ℤ, w=2*r := ⟨w/2,by omega⟩
    rw [hk,hs,hv,ht,hr,hV] at ev
    ring_nf at ev
    omega

private lemma short_row {n : ℕ} {v w p a b c d e f g h i : ℤ}
    (hn : (1:ℤ)^2+v^2+2*w^2=8*(n:ℤ)+1) (bad : ¬ ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = n)
    (hp : 0 < p) (hm : p ≤ 53) (ho : p%2=1)
    (hmx : a^2+d^2+2*g^2=p^2 ∧ b^2+e^2+2*h^2=p^2 ∧ c^2+f^2+2*i^2=2*p^2 ∧
      a*b+d*e+2*g*h=0 ∧ a*c+d*f+2*g*i=0 ∧ b*c+e*f+2*h*i=0 ∧
      a%2=1 ∧ b%2=0 ∧ c%2=0 ∧ d%8=4 ∧ f%4=0 ∧
      |a| ≤ 64 ∧ |b| ≤ 64 ∧ |c| ≤ 64 ∧ |d| ≤ 64 ∧ |e| ≤ 64 ∧ |f| ≤ 64)
    (hs : (a*1+b*v+c*w)%p=0 ∧ (d*1+e*v+f*w)%p=0 ∧ (g*1+h*v+i*w)%p=0) :
    |b*v+c*w| ≤ 117 ∨ |e*v+f*w| ≤ 117 := by
  obtain ⟨U,V,W,hr,hU,hx,hy,_⟩ := rotate_integral hp ho (by decide) hn hmx hs
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ha,_,_,hd,_⟩ := hmx
  by_cases hV : V = 0
  · right
    apply bounded_line hd hp hm
    rw [mul_one] at hy
    rw [hy, hV, mul_zero, abs_zero]
    exact hp.le
  left
  have h1 : |U| = 1 := by
    by_contra e
    exact bad (represented hr hU hV e)
  apply bounded_line ha hp hm
  rw [mul_one] at hx
  rw [hx,abs_mul,h1,mul_one,abs_of_pos hp]

set_option maxHeartbeats 2600000 in
private lemma filtered {n : ℕ} (hl : 16777216 ≤ n) (bad : ¬ ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = n)
    (initial : ∃ u v w : ℤ, u^2+v^2+2*w^2=8*(n:ℤ)+1 ∧ u%2=1)
    (p : ℤ) (L : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) (hp : 0 < p) (he : p ≤ 53) (ho : p%2=1)
    (pr : ∀ A ∈ L, A.1.1^2+A.2.1.1^2+2*A.2.2.1^2=p^2 ∧ A.1.2.1^2+A.2.1.2.1^2+2*A.2.2.2.1^2=p^2 ∧ A.1.2.2^2+A.2.1.2.2^2+2*A.2.2.2.2^2=2*p^2 ∧
      A.1.1*A.1.2.1+A.2.1.1*A.2.1.2.1+2*A.2.2.1*A.2.2.2.1=0 ∧ A.1.1*A.1.2.2+A.2.1.1*A.2.1.2.2+2*A.2.2.1*A.2.2.2.2=0 ∧ A.1.2.1*A.1.2.2+A.2.1.2.1*A.2.1.2.2+2*A.2.2.2.1*A.2.2.2.2=0 ∧
      A.1.1%2=1 ∧ A.1.2.1%2=0 ∧ A.1.2.2%2=0 ∧ A.2.1.1%8=4 ∧ A.2.1.2.2%4=0 ∧
      |A.1.1| ≤ 64 ∧ |A.1.2.1| ≤ 64 ∧ |A.1.2.2| ≤ 64 ∧ |A.2.1.1| ≤ 64 ∧ |A.2.1.2.1| ≤ 64 ∧ |A.2.1.2.2| ≤ 64)
    (one : ∀ j ∈ List.range p.toNat, ∀ k ∈ List.range p.toNat,
        ((1:ℤ)^2+(j:ℤ)^2+2*(k:ℤ)^2)%p ∉ ((List.range p.toNat).map (fun k => (k:ℤ)^2%p)) →
        ∃ A ∈ L, (A.1.1*1+A.1.2.1*(j:ℤ)+A.1.2.2*(k:ℤ))%p=0 ∧ (A.2.1.1*1+A.2.1.2.1*(j:ℤ)+A.2.1.2.2*(k:ℤ))%p=0 ∧ (A.2.2.1*1+A.2.2.2.1*(j:ℤ)+A.2.2.2.2*(k:ℤ))%p=0 ∧
          ∃ B ∈ L, (B.1.1*1+B.1.2.1*(j:ℤ)+B.1.2.2*(k:ℤ))%p=0 ∧ (B.2.1.1*1+B.2.1.2.1*(j:ℤ)+B.2.1.2.2*(k:ℤ))%p=0 ∧ (B.2.2.1*1+B.2.2.2.1*(j:ℤ)+B.2.2.2.2*(k:ℤ))%p=0 ∧
              4 ≤ |A.1.2.1*B.2.1.2.2-A.1.2.2*B.2.1.2.1| ∧ 4 ≤ |A.1.2.1*B.1.2.2-A.1.2.2*B.1.2.1| ∧
              4 ≤ |A.2.1.2.1*B.2.1.2.2-A.2.1.2.2*B.2.1.2.1| ∧ 4 ≤ |A.2.1.2.1*B.1.2.2-A.2.1.2.2*B.1.2.1|)
    (zero : ∀ j ∈ List.range p.toNat, ∀ k ∈ List.range p.toNat,
        ((j:ℤ)^2+(0:ℤ)^2+2*(k:ℤ)^2)%p ∉ ((List.range p.toNat).map (fun k => (k:ℤ)^2%p)) →
        ∃ A ∈ L, (A.1.1*(j:ℤ)+A.1.2.1*0+A.1.2.2*(k:ℤ))%p=0 ∧ (A.2.1.1*(j:ℤ)+A.2.1.2.1*0+A.2.1.2.2*(k:ℤ))%p=0 ∧ (A.2.2.1*(j:ℤ)+A.2.2.2.1*0+A.2.2.2.2*(k:ℤ))%p=0) :
    (8*(n:ℤ)+1)%p ∈ ((List.range p.toNat).map (fun k => (k:ℤ)^2%p)) := by
  by_contra out
  have cv (x : ℤ) : ∃ i ∈ List.range p.toNat, (i:ℤ) ≡ x [ZMOD p] := by
    have h0 := Int.emod_nonneg x hp.ne'
    have h1 := Int.emod_lt_of_pos x hp
    refine ⟨(x%p).toNat,List.mem_range.mpr (by omega),?_⟩
    rw [Int.toNat_of_nonneg h0]
    exact Int.mod_modEq x p
  have reject {x y z x' y' z' : ℤ} (hn : x^2+y^2+2*z^2=8*(n:ℤ)+1)
      (hx : x' ≡ x [ZMOD p]) (hy : y' ≡ y [ZMOD p]) (hz : z' ≡ z [ZMOD p]) :
      (x'^2+y'^2+2*z'^2)%p ∉ ((List.range p.toNat).map (fun k => (k:ℤ)^2%p)) := by
    have e : x'^2+y'^2+2*z'^2 ≡ x^2+y^2+2*z^2 [ZMOD p] :=
      ((hx.pow 2).add (hy.pow 2)).add ((hz.pow 2).mul_left 2)
    rw [hn] at e
    unfold Int.ModEq at e
    rwa [e]
  have transport {x y z x' y' z' : ℤ}
      (hx : x' ≡ x [ZMOD p]) (hy : y' ≡ y [ZMOD p]) (hz : z' ≡ z [ZMOD p])
      {a b c : ℤ} (e : (a*x'+b*y'+c*z')%p=0) : (a*x+b*y+c*z)%p=0 := by
    have fa := ((hx.mul_left a).add (hy.mul_left b)).add (hz.mul_left c)
    unfold Int.ModEq at fa
    rwa [←fa]
  have impossible (v w : ℤ) (h : (1:ℤ)^2+v^2+2*w^2=8*(n:ℤ)+1) : False := by
    obtain ⟨j,hj,ej⟩ := cv v
    obtain ⟨k,hk,ek⟩ := cv w
    have H : (1:ℤ) ≡ 1 [ZMOD p] := .refl _
    obtain ⟨A,hA,A1,A2,A3,B,hB,B1,B2,B3,d1,d2,d3,d4⟩ :=
      one j hj k hk (reject h H ej ek)
    have a := pr A hA
    have b := pr B hB
    have sa := short_row h bad hp he ho a ⟨transport H ej ek A1,transport H ej ek A2,transport H ej ek A3⟩
    have sb := short_row h bad hp he ho b ⟨transport H ej ek B1,transport H ej ek B2,transport H ej ek B3⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ab,ac,_,ae,af⟩ := a
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,bb,bc,_,be,bf⟩ := b
    rcases sa with a|a <;> rcases sb with b|b
    · exact line_pair hl h a b ab ac bb bc d2
    · exact line_pair hl h a b ab ac be bf d1
    · exact line_pair hl h a b ae af bb bc d4
    · exact line_pair hl h a b ae af be bf d3
  have vanish {u v w : ℤ} (h : u^2+v^2+2*w^2=8*(n:ℤ)+1) (hu : u%2=1) : v=0 := by
    by_contra hv
    by_cases he : |u|=1
    · apply impossible v w
      rwa [show (1:ℤ)^2 = u^2 by nth_rw 1 [← he]; rw [sq_abs]]
    exact bad (represented h hu hv he)
  obtain ⟨u,v,w,h,hu⟩ := initial
  have hv := vanish h hu
  subst v
  obtain ⟨j,hj,ej⟩ := cv u
  obtain ⟨k,hk,ek⟩ := cv w
  have H : (0:ℤ) ≡ 0 [ZMOD p] := .refl _
  obtain ⟨A,hA,A1,A2,A3⟩ := zero j hj k hk (reject h ej H ek)
  obtain ⟨U,V,W,h',hu',_,_,hnz⟩ := rotate_integral hp ho hu h (pr A hA) ⟨transport ej H ek A1,transport ej H ek A2,transport ej H ek A3⟩
  exact hnz rfl (vanish h' hu')

set_option maxHeartbeats 1100000 in
private lemma prim_square {p : ℕ} (hp : p.Prime) (hl : 3 < p) :
    ∃ u v w : ℤ, u^2+v^2+2*w^2=(p:ℤ)^2 ∧ u%2=1 ∧ |u|≠1 ∧ v≠0 := by
  by_contra hn
  have direct (a b c d : ℤ) (hs : a^2+b^2+c^2+d^2=(p:ℤ)) (ho : (a^2-d^2)%2=1)
      (hu : 3 ≤ a^2-d^2+2*b*c) (hv : 0 < b^2-c^2+2*a*d) : False := by
    apply hn
    refine ⟨a^2-d^2+2*b*c,b^2-c^2+2*a*d,a*(b-c)-d*(b+c),?_,by rw [mul_assoc]; omega,?_,hv.ne'⟩
    · rw [← hs]; ring
    · rw [abs_of_pos (by omega)]
      omega
  have mixed (a b c d : ℤ) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d)
      (hs : a^2+b^2+c^2+d^2=(p:ℤ)) (ho : (a^2-d^2)%2=1) : False := by
    have sep : a^2 ≥ d^2+3 ∨ d^2 ≥ a^2+3 := by
      rcases lt_trichotomy a d with l|l|l
      · right
        nlinarith [mul_nonneg (show 0 ≤ d-a-1 by omega) (show 0 ≤ d+a by omega)]
      · subst a; omega
      · left
        nlinarith [mul_nonneg (show 0 ≤ a-d-1 by omega) (show 0 ≤ d+a by omega)]
    have bc := mul_nonneg hb hc
    have ad := mul_pos ha hd
    rcases sep with ad'|ad' <;> rcases le_total (c^2) (b^2) with h|h
    · exact direct a b c d hs ho (by linarith) (by linarith)
    · exact direct a c b d (by linarith) ho (by linarith) (by linarith)
    · exact direct d b c a (by linarith) (by omega) (by linarith) (by linarith)
    · exact direct d c b a (by linarith) (by omega) (by linarith) (by linarith)
  have oriented (a b c d : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
      (hs : a^2+b^2+c^2+d^2=(p:ℤ)) (ho : a^2%2=1) (he : d^2%2=0) : False := by
    have ha' : 0 < a := by
      by_contra! ht; have : a=0 := by omega
      subst a; norm_num at ho
    have hd0 : d=0 := by
      by_contra h
      exact mixed a b c d ha' hb hc (by omega) hs (by omega)
    subst d
    norm_num at hs
    have hh := hp.odd_of_ne_two (by omega)
    rw [Nat.odd_iff] at hh
    by_cases hbo : b^2%2=0
    · have hb0 : b=0 := by
        by_contra h
        exact mixed a 0 c b ha' (by decide) hc (by omega) (by linarith) (by omega)
      have hc0 : c=0 := by
        by_contra h
        exact mixed a b 0 c ha' hb (by decide) (by omega) (by linarith) (by omega)
      rw [hb0,hc0] at hs
      have eq : a.natAbs*a.natAbs=p := by
        apply Int.ofNat_inj.mp
        rw [Nat.cast_mul,←pow_two,Int.natAbs_sq]
        linarith
      have e := (Nat.dvd_prime hp).mp (show a.natAbs ∣ p from ⟨a.natAbs,eq.symm⟩)
      rcases e with e|e <;> rw [e] at eq <;> nlinarith
    have hb' : 1 ≤ b := by
      by_contra! ht; have : b=0 := by omega
      subst b; norm_num at hbo
    have hc' : 1 ≤ c := by
      by_contra! ht; have : c=0 := by omega
      subst c; norm_num at hs; omega
    have same (i j k : ℤ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
        (h : i^2+j^2+k^2=(p:ℤ)) (o : i^2%2=1) : j^2 = k^2 := by
      have ht := mul_le_mul hj hk (by decide) (by omega)
      rcases lt_trichotomy (j^2) (k^2) with l|l|l
      · exact (direct i k j 0 (by linarith) (by simpa using o) (by nlinarith) (by linarith)).elim
      · exact l
      · exact (direct i j k 0 (by linarith) (by simpa using o) (by nlinarith) (by linarith)).elim
    have e := same a b c ha' hb' hc' hs ho
    have f := same b a c hb' ha' hc' (by linarith) (by omega)
    have hp3 : 3 ∣ p := by
      have h3 : (3:ℤ) ∣ (p:ℤ) := ⟨c^2,by linarith⟩
      exact_mod_cast h3
    exact (Nat.dvd_prime hp |>.mp hp3).elim (by omega) (by omega)
  obtain ⟨a,b,c,d,e⟩ := Nat.sum_four_squares p
  have e' : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2+(d:ℤ)^2=p := by exact_mod_cast e
  have hh := hp.odd_of_ne_two (by omega)
  rw [Nat.odd_iff] at hh
  have A : 0 ≤ (a:ℤ) := by omega
  have B : 0 ≤ (b:ℤ) := by omega
  have C : 0 ≤ (c:ℤ) := by omega
  have D : 0 ≤ (d:ℤ) := by omega
  by_cases aa : (a:ℤ)^2%2=1
  · by_cases bb : (b:ℤ)^2%2=0
    · exact oriented a c d b A C D B (by linarith) aa bb
    by_cases cc : (c:ℤ)^2%2=0
    · exact oriented a b d c A B D C (by linarith) aa cc
    exact oriented a b c d A B C D e' aa (by omega)
  by_cases bb : (b:ℤ)^2%2=1
  · exact oriented b c d a B C D A (by linarith) bb (by omega)
  by_cases cc : (c:ℤ)^2%2=1
  · exact oriented c b d a C B D A (by linarith) cc (by omega)
  exact oriented d c b a D C B A (by linarith) (by omega) (by omega)

private lemma dilate {n p : ℕ} (hp : p%2=1) {u v w : ℤ}
    (e : (p:ℤ)^2*(u^2+v^2+2*w^2)=8*(n:ℤ)+1)
    (hu : u%2=1) (hv : v≠0) (hz : |u|≠1 ∨ 1<p) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = n := by
  have hpos : 0 < (p:ℤ) := by omega
  apply represented (u := (p:ℤ)*u) (v := (p:ℤ)*v) (w := (p:ℤ)*w)
  · rw [← e]; ring
  · rw [Int.mul_emod,hu,show (p:ℤ)%2=1 by omega]; decide
  · exact mul_ne_zero hpos.ne' hv
  · rw [abs_mul,abs_of_pos hpos]
    have m1 : 1 ≤ |u| := by
      have h := abs_pos.mpr (show u≠0 by omega)
      omega
    rcases hz with z|z
    · nlinarith [show 2 ≤ |u| by omega, mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ p by omega) (abs_nonneg u)]
    · nlinarith

private lemma lifted {n : ℕ} (hn : 16777216 ≤ n)
    (ih : ∀ k : ℕ, k < n → 2 < k → ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = k)
    (h : ¬ Squarefree (8*n+1)) : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = n := by
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨p,hp,m,hm⟩ := h
  have odd : p%2=1 := by
    rcases hp.eq_two_or_odd with h2|h2
    · subst p; omega
    exact h2
  have pm : p^2%8=1 := by
    have h := qres p
    rw [if_pos (by omega)] at h
    exact_mod_cast h
  have mm : m%8=1 := by
    have ez : (p^2*m)%8=1 := by rw [pow_two,←hm]; omega
    rw [Nat.mul_mod,pm,one_mul,Nat.mod_mod] at ez
    exact ez
  let k := m/8
  have ek : m = 8*k+1 := by unfold k; omega
  have ee : (p:ℤ)^2 * (8*(k:ℤ)+1) = 8*(n:ℤ)+1 := by
    rw [ek,←pow_two] at hm
    exact_mod_cast hm.symm
  have hpp := hp.two_le
  by_cases hk : 2 < k
  · have kn : k < n := by
      nlinarith [mul_le_mul_of_nonneg_right (show 4 ≤ p*p by nlinarith) (Nat.zero_le m)]
    obtain ⟨x,y,z,hy,hz,E⟩ := ih k kn hk
    apply dilate (p := p) (u := 2*(z:ℤ)+1) (v := 4*(y:ℤ)) (w := 2*(x:ℤ)) odd
    · rw [← ee]
      congr 1
      have hval : (2*z+1)^2+(4*y)^2+2*(2*x)^2=8*k+1 := by
        nlinarith only [Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self z), E]
      exact_mod_cast hval
    · omega
    · omega
    · left; rw [abs_of_nonneg (by omega)]; omega
  have hp3 : 3 < p := by
    by_contra! h
    have : p=3 := by omega
    rw [this] at hm
    omega
  by_cases kt : k=2
  · apply dilate (p := p) (u := 1) (v := 4) (w := 0) odd _ (by decide) (by decide) (.inr hpp)
    rw [←ee, kt]; norm_num
  obtain ⟨a,b,c,e,ha,za,hb⟩ := prim_square hp hp3
  by_cases kz : k=0
  · apply represented (u := a) (v := b) (w := c) _ ha hb za
    rw [e,←ee,kz]; norm_num
  apply dilate (p := 3) (u := a) (v := b) (w := c) (by decide) _ ha hb (.inl za)
  rw [e, ←ee, show k=1 by omega]; norm_num; ring

private lemma side {n : ℕ} {u v w : ℤ} (hn : u^2+v^2+2*w^2=8*(n:ℤ)+1)
    (hu : u%2=1) (bad : ¬ ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = n) (hv : v≠0) :
    |u|=1 ∧ (w/2)^2 + 2*(v/4)^2=(n:ℤ) := by
  have h1 : |u|=1 := by
    by_contra hh
    exact bad (represented hn hu hv hh)
  have q := congrArg (fun x : ℤ => x^2) h1
  change |u|^2 = 1^2 at q
  rw [sq_abs] at q
  obtain ⟨a,b⟩ := parity n u v w hn hu
  have v4 : 4*(v/4)=v := by omega
  have w2 : 2*(w/2)=w := by omega
  rw [← v4, ← w2] at hn
  exact ⟨h1,by nlinarith only [q,hn]⟩

private lemma border {n : ℕ}
    (initial : ∃ u v w : ℤ, u^2+v^2+2*w^2=8*(n:ℤ)+1 ∧ u%2=1)
    (bad : ¬ ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = n) : (∃ x y : ℤ, x^2+2*y^2=(n:ℤ)) ∨ (∃ x y : ℤ, x^2+2*y^2=8*(n:ℤ)+1) := by
  obtain ⟨u,v,w,h,hu⟩ := initial
  by_cases hv : v=0
  · exact .inr ⟨u,w,by simpa [hv] using h⟩
  exact .inl ⟨_,_,(side h hu bad hv).2⟩

private lemma too_few {n : ℕ} (bad : ¬ ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = n)
    (B C : Finset (ℤ × ℤ))
    (hb : B.card^3 ≤ 8*n+1) (hc : C.card^3 ≤ n)
    (hB : ∀ x y : ℤ, x^2+2*y^2=((8*n+1:ℕ):ℤ) → (x,y) ∈ B)
    (hC : ∀ x y : ℤ, x^2+2*y^2=(n:ℤ) → (x,y) ∈ C)
    (S : Finset (ℤ × ℤ × ℤ))
    (hs : ∀ a ∈ S, a.1^2+a.2.1^2+2*a.2.2^2=8*(n:ℤ)+1 ∧ a.1%2=1) :
    S.card^3 ≤ 8*(8*n+1) := by
  let F := fun a : ℤ × ℤ × ℤ => a.2.1=0
  let Z := S.filter F
  let O := S.filter (fun a => ¬ F a)
  have hz : Z.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn (fun a => (a.1,a.2.2))
    · rintro ⟨u,v,w⟩ h
      obtain ⟨h0,hv⟩ := Finset.mem_filter.mp h
      change v=0 at hv
      apply hB
      simpa [hv] using (hs _ h0).1
    · rintro ⟨u,v,w⟩ h ⟨u',v',w'⟩ h' eq
      have h0 : v=0 := (Finset.mem_filter.mp h).2
      have h1 : v'=0 := (Finset.mem_filter.mp h').2
      simpa only [Prod.mk.injEq, h0, h1, true_and] using eq
  have eqO (u v w : ℤ) (h : (u,v,w) ∈ O) :
      |u|=1 ∧ (w/2)^2 + 2*(v/4)^2=(n:ℤ) ∧ v%4=0 ∧ w%2=0 := by
    obtain ⟨h0,hv⟩ := Finset.mem_filter.mp h
    obtain ⟨e,hu⟩ := hs _ h0
    have f := side e hu bad hv
    exact ⟨f.1,f.2,parity _ _ _ _ e hu⟩
  have ho : O.card ≤ 2*C.card := by
    have h : O.card ≤ (({(-1:ℤ),1} : Finset ℤ) ×ˢ C).card := by
      apply Finset.card_le_card_of_injOn (fun a => (a.1,a.2.2/2,a.2.1/4))
      · rintro ⟨u,v,w⟩ h
        have H := eqO u v w h
        apply Finset.mem_product.mpr
        refine ⟨?_,hC _ _ H.2.1⟩
        simp only [Finset.mem_insert,Finset.mem_singleton]
        rcases le_total 0 u with h|h
        · exact .inr (by simpa [abs_of_nonneg h] using H.1)
        · left; have e := H.1; rw [abs_of_nonpos h] at e; omega
      · rintro ⟨u,v,w⟩ h ⟨u',v',w'⟩ h' eq
        obtain ⟨_,_,v4,w2⟩ := eqO u v w h
        obtain ⟨_,_,v4',w2'⟩ := eqO u' v' w' h'
        simp only [Prod.mk.injEq] at eq ⊢
        omega
    rw [Finset.card_product, show ({(-1:ℤ),1} : Finset ℤ).card = 2 by decide] at h
    exact h
  have he : Z.card + O.card = S.card := Finset.card_filter_add_card_filter_not F
  have le : S.card ≤ 2*max B.card (2*C.card) := by omega
  have hh : (max B.card (2*C.card))^3 ≤ 8*n+1 := by
    rcases max_choice B.card (2*C.card) with k|k
    · rwa [k]
    · rw [k,mul_pow]
      omega
  calc
    _ ≤ (2*max B.card (2*C.card))^3 := Nat.pow_le_pow_left le _
    _ ≤ _ := by rw [mul_pow]; omega

private lemma initial_norm (n : ℕ) : ∃ u v w : ℤ, u^2+v^2+2*w^2=8*(n:ℤ)+1 ∧ u%2=1 := by
  obtain ⟨a,b,c,h⟩ := Ankeny.sum_three_squares (16*n+2) (by omega) (by
    intro r s eq
    cases r with
    | zero => rw [pow_zero,one_mul] at eq; omega
    | succ r =>
      have h4 : 4 ∣ 16*n+2 := ⟨4^r*(8*s+7),by rw [eq,pow_succ]; ring⟩
      omega)
  apply ternary n a b c
  push_cast at h
  exact h

set_option maxRecDepth 7000 in
set_option maxHeartbeats 12000000 in
private lemma rotations {n : ℕ} (hl : 16777216 ≤ n) (bad : ¬ ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = n)
    (initial : ∃ u v w : ℤ, u^2+v^2+2*w^2=8*(n:ℤ)+1 ∧ u%2=1) :
    ∀ p ∈ ([5,7,13,23,29,31,37,47,53] : List ℤ), (8*(n:ℤ)+1)%p ∈ ((List.range p.toNat).map (fun k => (k:ℤ)^2%p)) := by
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact filtered hl bad initial 5 [((1,-4,-4),(4,-1,4),(2,2,-3)),
    ((1,-4,4),(4,-1,-4),(2,2,3)),
    ((1,4,-4),(4,1,4),(2,-2,-3)),
    ((1,4,4),(4,1,-4),(2,-2,3)),
    ((3,-4,0),(4,3,0),(0,0,5)),
    ((3,4,0),(4,-3,0),(0,0,5))]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact filtered hl bad initial 7 [((1,-4,-8),(4,5,-4),(4,-2,3)),
    ((1,-4,8),(4,5,4),(4,-2,-3)),
    ((1,4,-8),(4,-5,-4),(4,2,3)),
    ((1,4,8),(4,-5,4),(4,2,-3)),
    ((5,-4,-4),(4,1,8),(2,4,-3)),
    ((5,-4,4),(4,1,-8),(2,4,3)),
    ((5,4,-4),(4,-1,8),(2,-4,-3)),
    ((5,4,4),(4,-1,-8),(2,-4,3))]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact filtered hl bad initial 13 [((5,-12,0),(12,5,0),(0,0,13)),
    ((5,-4,-16),(4,-11,8),(8,4,3)),
    ((5,-4,16),(4,-11,-8),(8,4,-3)),
    ((5,4,-16),(4,11,8),(8,-4,3)),
    ((5,4,16),(4,11,-8),(8,-4,-3)),
    ((5,12,0),(12,-5,0),(0,0,13)),
    ((9,-4,-12),(4,-9,12),(6,6,5)),
    ((9,-4,12),(4,-9,-12),(6,6,-5)),
    ((9,4,-12),(4,9,12),(6,-6,5)),
    ((9,4,12),(4,9,-12),(6,-6,-5)),
    ((11,-4,-8),(4,-5,16),(4,8,3)),
    ((11,-4,8),(4,-5,-16),(4,8,-3)),
    ((11,4,-8),(4,5,16),(4,-8,3)),
    ((11,4,8),(4,5,-16),(4,-8,-3))]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact filtered hl bad initial 23 [((1,-20,-16),(4,-11,28),(16,2,-3)),
    ((1,-20,16),(4,-11,-28),(16,2,3)),
    ((1,-4,-32),(20,-11,4),(8,14,-3)),
    ((1,-4,32),(20,-11,-4),(8,14,3)),
    ((1,4,-32),(20,11,4),(8,-14,-3)),
    ((1,4,32),(20,11,-4),(8,-14,3)),
    ((1,20,-16),(4,11,28),(16,-2,-3)),
    ((1,20,16),(4,11,-28),(16,-2,3)),
    ((11,-20,-4),(4,-1,32),(14,8,-3)),
    ((11,-20,4),(4,-1,-32),(14,8,3)),
    ((11,-4,-28),(20,-1,16),(2,16,-3)),
    ((11,-4,28),(20,-1,-16),(2,16,3)),
    ((11,4,-28),(20,1,16),(2,-16,-3)),
    ((11,4,28),(20,1,-16),(2,-16,3)),
    ((11,20,-4),(4,1,32),(14,-8,-3)),
    ((11,20,4),(4,1,-32),(14,-8,3)),
    ((15,-4,-24),(4,-21,12),(12,6,13)),
    ((15,-4,24),(4,-21,-12),(12,6,-13)),
    ((15,4,-24),(4,21,12),(12,-6,13)),
    ((15,4,24),(4,21,-12),(12,-6,-13)),
    ((21,-4,-12),(4,-15,24),(6,12,13)),
    ((21,-4,12),(4,-15,-24),(6,12,-13)),
    ((21,4,-12),(4,15,24),(6,-12,13)),
    ((21,4,12),(4,15,-24),(6,-12,-13))]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact filtered hl bad initial 29 [((5,-28,-8),(4,-5,40),(20,4,-3)),
    ((5,-28,8),(4,-5,-40),(20,4,3)),
    ((5,-4,-40),(28,-5,8),(4,20,-3)),
    ((5,-4,40),(28,-5,-8),(4,20,3)),
    ((5,4,-40),(28,5,8),(4,-20,-3)),
    ((5,4,40),(28,5,-8),(4,-20,3)),
    ((5,28,-8),(4,5,40),(20,-4,-3)),
    ((5,28,8),(4,5,-40),(20,-4,3)),
    ((7,-28,-4),(20,7,-28),(14,2,21)),
    ((7,-28,4),(20,7,28),(14,2,-21)),
    ((7,-20,-28),(28,7,4),(2,-14,21)),
    ((7,-20,28),(28,7,-4),(2,-14,-21)),
    ((7,-12,-36),(12,25,-12),(18,-6,11)),
    ((7,-12,36),(12,25,12),(18,-6,-11)),
    ((7,12,-36),(12,-25,-12),(18,6,11)),
    ((7,12,36),(12,-25,12),(18,6,-11)),
    ((7,20,-28),(28,-7,4),(2,14,21)),
    ((7,20,28),(28,-7,-4),(2,14,-21)),
    ((7,28,-4),(20,-7,-28),(14,-2,21)),
    ((7,28,4),(20,-7,28),(14,-2,-21)),
    ((21,-20,0),(20,21,0),(0,0,29)),
    ((21,20,0),(20,-21,0),(0,0,29)),
    ((25,-12,-12),(12,7,36),(6,18,-11)),
    ((25,-12,12),(12,7,-36),(6,18,11)),
    ((25,-4,-20),(4,-25,20),(10,10,21)),
    ((25,-4,20),(4,-25,-20),(10,10,-21)),
    ((25,4,-20),(4,25,20),(10,-10,21)),
    ((25,4,20),(4,25,-20),(10,-10,-21)),
    ((25,12,-12),(12,-7,36),(6,-18,-11)),
    ((25,12,12),(12,-7,-36),(6,-18,11))]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact filtered hl bad initial 31 [((7,-28,-16),(20,13,-28),(16,-2,21)),
    ((7,-28,16),(20,13,28),(16,-2,-21)),
    ((7,-20,-32),(28,13,-4),(8,-14,21)),
    ((7,-20,32),(28,13,4),(8,-14,-21)),
    ((7,20,-32),(28,-13,-4),(8,14,21)),
    ((7,20,32),(28,-13,4),(8,14,-21)),
    ((7,28,-16),(20,-13,-28),(16,2,21)),
    ((7,28,16),(20,-13,28),(16,2,-21)),
    ((13,-28,-4),(20,7,32),(14,8,-21)),
    ((13,-28,4),(20,7,-32),(14,8,21)),
    ((13,-20,-28),(28,7,16),(2,16,-21)),
    ((13,-20,28),(28,7,-16),(2,16,21)),
    ((13,-12,-36),(12,-23,24),(18,12,5)),
    ((13,-12,36),(12,-23,-24),(18,12,-5)),
    ((13,12,-36),(12,23,24),(18,-12,5)),
    ((13,12,36),(12,23,-24),(18,-12,-5)),
    ((13,20,-28),(28,-7,16),(2,-16,-21)),
    ((13,20,28),(28,-7,-16),(2,-16,21)),
    ((13,28,-4),(20,-7,32),(14,-8,-21)),
    ((13,28,4),(20,-7,-32),(14,-8,21)),
    ((19,-20,-20),(20,23,-8),(10,-4,27)),
    ((19,-20,20),(20,23,8),(10,-4,-27)),
    ((19,20,-20),(20,-23,-8),(10,4,27)),
    ((19,20,20),(20,-23,8),(10,4,-27)),
    ((23,-20,-8),(20,19,20),(4,10,-27)),
    ((23,-20,8),(20,19,-20),(4,10,27)),
    ((23,-12,-24),(12,-13,36),(12,18,5)),
    ((23,-12,24),(12,-13,-36),(12,18,-5)),
    ((23,12,-24),(12,13,36),(12,-18,5)),
    ((23,12,24),(12,13,-36),(12,-18,-5)),
    ((23,20,-8),(20,-19,20),(4,-10,-27)),
    ((23,20,8),(20,-19,-20),(4,-10,27))]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact filtered hl bad initial 37 [((1,-36,-12),(36,-1,12),(6,6,-35)),
    ((1,-36,12),(36,-1,-12),(6,6,35)),
    ((1,-20,-44),(4,31,-28),(26,-2,3)),
    ((1,-20,44),(4,31,28),(26,-2,-3)),
    ((1,-4,-52),(20,31,-4),(22,-14,3)),
    ((1,-4,52),(20,31,4),(22,-14,-3)),
    ((1,4,-52),(20,-31,-4),(22,14,3)),
    ((1,4,52),(20,-31,4),(22,14,-3)),
    ((1,20,-44),(4,-31,-28),(26,2,3)),
    ((1,20,44),(4,-31,28),(26,2,-3)),
    ((1,36,-12),(36,1,12),(6,-6,-35)),
    ((1,36,12),(36,1,-12),(6,-6,35)),
    ((13,-20,-40),(20,29,-16),(20,-8,21)),
    ((13,-20,40),(20,29,16),(20,-8,-21)),
    ((13,20,-40),(20,-29,-16),(20,8,21)),
    ((13,20,40),(20,-29,16),(20,8,-21)),
    ((29,-20,-16),(20,13,40),(8,20,-21)),
    ((29,-20,16),(20,13,-40),(8,20,21)),
    ((29,-4,-32),(4,-35,16),(16,8,27)),
    ((29,-4,32),(4,-35,-16),(16,8,-27)),
    ((29,4,-32),(4,35,16),(16,-8,27)),
    ((29,4,32),(4,35,-16),(16,-8,-27)),
    ((29,20,-16),(20,-13,40),(8,-20,-21)),
    ((29,20,16),(20,-13,-40),(8,-20,21)),
    ((31,-20,-4),(4,1,52),(14,22,-3)),
    ((31,-20,4),(4,1,-52),(14,22,3)),
    ((31,-4,-28),(20,1,44),(2,26,-3)),
    ((31,-4,28),(20,1,-44),(2,26,3)),
    ((31,4,-28),(20,-1,44),(2,-26,-3)),
    ((31,4,28),(20,-1,-44),(2,-26,3)),
    ((31,20,-4),(4,-1,52),(14,-22,-3)),
    ((31,20,4),(4,-1,-52),(14,-22,3)),
    ((35,-12,0),(12,35,0),(0,0,37)),
    ((35,-4,-16),(4,-29,32),(8,16,27)),
    ((35,-4,16),(4,-29,-32),(8,16,-27)),
    ((35,4,-16),(4,29,32),(8,-16,27)),
    ((35,4,16),(4,29,-32),(8,-16,-27)),
    ((35,12,0),(12,-35,0),(0,0,37))]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact filtered hl bad initial 47 [((3,-20,-60),(20,39,-24),(30,-12,11)),
    ((3,-20,60),(20,39,24),(30,-12,-11)),
    ((3,20,-60),(20,-39,-24),(30,12,11)),
    ((3,20,60),(20,-39,24),(30,12,-11)),
    ((25,-36,-24),(36,29,-12),(12,-6,43)),
    ((25,-36,24),(36,29,12),(12,-6,-43)),
    ((25,-28,-40),(4,35,-44),(28,10,21)),
    ((25,-28,40),(4,35,44),(28,10,-21)),
    ((25,-4,-56),(28,35,20),(20,-22,21)),
    ((25,-4,56),(28,35,-20),(20,-22,-21)),
    ((25,4,-56),(28,-35,20),(20,22,21)),
    ((25,4,56),(28,-35,-20),(20,22,-21)),
    ((25,28,-40),(4,-35,-44),(28,-10,21)),
    ((25,28,40),(4,-35,44),(28,-10,-21)),
    ((25,36,-24),(36,-29,-12),(12,6,43)),
    ((25,36,24),(36,-29,12),(12,6,-43)),
    ((29,-36,-12),(36,25,24),(6,12,-43)),
    ((29,-36,12),(36,25,-24),(6,12,43)),
    ((29,-20,-44),(4,41,-32),(26,8,27)),
    ((29,-20,44),(4,41,32),(26,8,-27)),
    ((29,-4,-52),(20,41,16),(22,-16,27)),
    ((29,-4,52),(20,41,-16),(22,-16,-27)),
    ((29,4,-52),(20,-41,16),(22,16,27)),
    ((29,4,52),(20,-41,-16),(22,16,-27)),
    ((29,20,-44),(4,-41,-32),(26,-8,27)),
    ((29,20,44),(4,-41,32),(26,-8,-27)),
    ((29,36,-12),(36,-25,24),(6,-12,-43)),
    ((29,36,12),(36,-25,-24),(6,-12,43)),
    ((35,-28,-20),(4,25,-56),(22,20,21)),
    ((35,-28,20),(4,25,56),(22,20,-21)),
    ((35,-4,-44),(28,25,40),(10,-28,21)),
    ((35,-4,44),(28,25,-40),(10,-28,-21)),
    ((35,4,-44),(28,-25,40),(10,28,21)),
    ((35,4,44),(28,-25,-40),(10,28,-21)),
    ((35,28,-20),(4,-25,-56),(22,-20,21)),
    ((35,28,20),(4,-25,56),(22,-20,-21)),
    ((39,-20,-24),(20,3,60),(12,30,-11)),
    ((39,-20,24),(20,3,-60),(12,30,11)),
    ((39,20,-24),(20,-3,60),(12,-30,-11)),
    ((39,20,24),(20,-3,-60),(12,-30,11)),
    ((41,-20,-16),(4,29,-52),(16,22,27)),
    ((41,-20,16),(4,29,52),(16,22,-27)),
    ((41,-4,-32),(20,29,44),(8,-26,27)),
    ((41,-4,32),(20,29,-44),(8,-26,-27)),
    ((41,4,-32),(20,-29,44),(8,26,27)),
    ((41,4,32),(20,-29,-44),(8,26,-27)),
    ((41,20,-16),(4,-29,-52),(16,-22,27)),
    ((41,20,16),(4,-29,52),(16,-22,-27))]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact filtered hl bad initial 53 [((15,-44,-36),(28,-15,60),(30,18,-19)),
    ((15,-44,36),(28,-15,-60),(30,18,19)),
    ((15,-28,-60),(44,-15,36),(18,30,-19)),
    ((15,-28,60),(44,-15,-36),(18,30,19)),
    ((15,28,-60),(44,15,36),(18,-30,-19)),
    ((15,28,60),(44,15,-36),(18,-30,19)),
    ((15,44,-36),(28,15,60),(30,-18,-19)),
    ((15,44,36),(28,15,-60),(30,-18,19)),
    ((19,-44,-32),(20,29,-56),(32,4,27)),
    ((19,-44,32),(20,29,56),(32,4,-27)),
    ((19,-36,-48),(36,35,-24),(24,-12,37)),
    ((19,-36,48),(36,35,24),(24,-12,-37)),
    ((19,-20,-64),(44,29,8),(16,-28,27)),
    ((19,-20,64),(44,29,-8),(16,-28,-27)),
    ((19,20,-64),(44,-29,8),(16,28,27)),
    ((19,20,64),(44,-29,-8),(16,28,-27)),
    ((19,36,-48),(36,-35,-24),(24,12,37)),
    ((19,36,48),(36,-35,24),(24,12,-37)),
    ((19,44,-32),(20,-29,-56),(32,-4,27)),
    ((19,44,32),(20,-29,56),(32,-4,-27)),
    ((29,-44,-8),(20,19,-64),(28,16,27)),
    ((29,-44,8),(20,19,64),(28,16,-27)),
    ((29,-20,-56),(44,19,32),(4,-32,27)),
    ((29,-20,56),(44,19,-32),(4,-32,-27)),
    ((29,20,-56),(44,-19,32),(4,32,27)),
    ((29,20,56),(44,-19,-32),(4,32,-27)),
    ((29,44,-8),(20,-19,-64),(28,-16,27)),
    ((29,44,8),(20,-19,64),(28,-16,-27)),
    ((35,-36,-24),(36,19,48),(12,24,-37)),
    ((35,-36,24),(36,19,-48),(12,24,37)),
    ((35,-28,-40),(4,-35,56),(28,20,21)),
    ((35,-28,40),(4,-35,-56),(28,20,-21)),
    ((35,-4,-56),(28,-35,40),(20,28,21)),
    ((35,-4,56),(28,-35,-40),(20,28,-21)),
    ((35,4,-56),(28,35,40),(20,-28,21)),
    ((35,4,56),(28,35,-40),(20,-28,-21)),
    ((35,28,-40),(4,35,56),(28,-20,21)),
    ((35,28,40),(4,35,-56),(28,-20,-21)),
    ((35,36,-24),(36,-19,48),(12,-24,-37)),
    ((35,36,24),(36,-19,-48),(12,-24,37)),
    ((45,-28,0),(28,45,0),(0,0,53)),
    ((45,28,0),(28,-45,0),(0,0,53)),
    ((47,-20,-20),(20,49,-4),(10,-2,51)),
    ((47,-20,20),(20,49,4),(10,-2,-51)),
    ((47,20,-20),(20,-49,-4),(10,2,51)),
    ((47,20,20),(20,-49,4),(10,2,-51)),
    ((49,-20,-4),(20,47,20),(2,10,-51)),
    ((49,-20,4),(20,47,-20),(2,10,51)),
    ((49,-4,-28),(4,-49,28),(14,14,45)),
    ((49,-4,28),(4,-49,-28),(14,14,-45)),
    ((49,4,-28),(4,49,28),(14,-14,45)),
    ((49,4,28),(4,49,-28),(14,-14,-45)),
    ((49,20,-4),(20,-47,20),(2,-10,-51)),
    ((49,20,4),(20,-47,-20),(2,-10,51))]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def H1 : Prop :=
  ∀ m : ℕ, 16777216 ≤ m → ∃ B : Finset (ℤ × ℤ), B.card^3 ≤ m ∧
    ∀ x y : ℤ, x^2+2*y^2=(m:ℤ) → (x,y) ∈ B

def H2 : Prop :=
  ∀ n : ℕ, 16777216 ≤ n → Squarefree (8*n+1) →
    (∀ p ∈ ([5,7,13,23,29,31,37,47,53] : List ℤ), (8*(n:ℤ)+1)%p ∈ ((List.range p.toNat).map (fun k => (k:ℤ)^2%p))) →
    ((∃ x y : ℤ, x^2+2*y^2=(n:ℤ)) ∨ (∃ x y : ℤ, x^2+2*y^2=8*(n:ℤ)+1)) →
    ∃ S : Finset (ℤ × ℤ × ℤ), 8*(8*n+1)<S.card^3 ∧
      ∀ a ∈ S, a.1^2+a.2.1^2+2*a.2.2^2=8*(n:ℤ)+1 ∧ a.1%2=1

theorem main : H1 → H2 → OMA.R_oeis_a290342_R1_H2_R1.H2 := by
  intro h1 h2 n h0
  suffices ∀ k : ℕ, 2 < k → ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = k from this n
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hs : k < 16777216
    · exact finite_range hk hs
    have hl := Nat.le_of_not_gt hs
    by_cases sf : Squarefree (8*k+1)
    · by_contra bp
      have init := initial_norm k
      obtain ⟨S,size,hS⟩ := h2 k hl sf (rotations hl bp init) (border init bp)
      obtain ⟨B,b,hB⟩ := h1 (8*k+1) (by omega)
      obtain ⟨C,c,hC⟩ := h1 k hl
      exact (Nat.not_lt.mpr (too_few bp B C b c hB hC S hS)) size
    exact lifted hl ih sf

end OMA.R_oeis_a290342_R1_H2_R1_H2_R1
