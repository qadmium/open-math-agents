import OMAReductions.R_oeis_a282058_R1_H1_R1
import Mathlib

-- Reduction oeis-a282058.R1.H1.R1.H2.R1 of step oeis-a282058.R1.H1.R1.H2
-- Credit: @qadmium

namespace OMA.R_oeis_a282058_R1_H1_R1_H2_R1

open OMA.S_oeis_a282058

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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5b7fafab00b5387466879004388a033b0b95da37/reductions/oeis-a282058.R2.H1.R1.H2.R1.lean#L53-L220 (via LTS Wiki)
/- Adapted from the quaternion lift by @MattGaiser. The coordinate
type and the matrix of generators are inlined here. -/
namespace A004432ShortVectors

open MeasureTheory Module
open scoped ENNReal

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/oeis-a004432.R2.H1.lean#L12-L60 (via LTS Wiki)
/-- The rank-four Minkowski bound needed for quaternion lattices of index p². -/
theorem exists_short_vector (p : ℕ) (hp : 0 < p)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 4))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hc : ZLattice.covolume L = (p : ℝ) ^ 2) :
    ∃ v : L, v ≠ 0 ∧ ‖(v : (EuclideanSpace ℝ (Fin 4)))‖ ^ 2 < 2 * (p : ℝ) := by
  let b := Free.chooseBasis ℤ L
  let F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hfund := ZLattice.isAddFundamentalDomain b (volume : Measure (EuclideanSpace ℝ (Fin 4)))
  change IsAddFundamentalDomain L F volume at hfund
  have hFfinite : volume F ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  have hF : volume F = ENNReal.ofReal ((p : ℝ) ^ 2) := by
    rw [← hc, ZLattice.covolume_eq_measure_fundamentalDomain L volume hfund,
      measureReal_def, ENNReal.ofReal_toReal hFfinite]
  let r := Real.sqrt (2 * (p : ℝ))
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) r
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = 2 * (p : ℝ) := Real.sq_sqrt (by positivity)
  have hvol : volume F * 2 ^ finrank ℝ (EuclideanSpace ℝ (Fin 4)) < volume B := by
    have hf : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by simp
    have hball := InnerProductSpace.volume_ball_of_dim_even (k := 2) (by omega :
      finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 2 * 2) (0 : EuclideanSpace ℝ (Fin 4)) r
    change volume B = _ at hball
    rw [hF, hball, hf, ← ENNReal.ofReal_pow hr]
    have h16 : (2 : ℝ≥0∞) ^ 4 = ENNReal.ofReal 16 := by norm_num
    rw [h16, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2
    have hpi : 8 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hnum := mul_lt_mul_of_pos_right hpi (sq_pos_of_pos hpr)
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hrsq]
    norm_num
    nlinarith
  have hsymm : ∀ x ∈ B, -x ∈ B := by
    intro x hx
    simpa [B, Metric.mem_ball, dist_zero_right] using hx
  have : Countable ↥L.toAddSubgroup := by
    change Countable ↥L
    exact b.repr.injective.countable
  obtain ⟨v, hv, hnorm⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (L := L.toAddSubgroup) hfund hsymm (convex_ball _ _) hvol
  have hnorm' : ‖(v : (EuclideanSpace ℝ (Fin 4)))‖ < r := by
    simpa only [B, Metric.mem_ball, dist_zero_right] using hnorm
  refine ⟨v, hv, ?_⟩
  rw [← hrsq]
  exact pow_lt_pow_left₀ hnorm' (norm_nonneg _) (by decide)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/oeis-a004432.R2.H1.lean#L61-L79 (via LTS Wiki)
/-- If squared norms in the lattice are integral multiples of p, the short
vector has squared norm exactly p. -/
theorem exists_vector_of_squared_norm (p : ℕ) (hp : 0 < p)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 4))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hc : ZLattice.covolume L = (p : ℝ) ^ 2)
    (hdiv : ∀ v : L, ∃ k : ℤ, ‖(v : (EuclideanSpace ℝ (Fin 4)))‖ ^ 2 = (p : ℝ) * (k : ℝ)) :
    ∃ v : L, ‖(v : (EuclideanSpace ℝ (Fin 4)))‖ ^ 2 = (p : ℝ) := by
  obtain ⟨v, hv, hlt⟩ := exists_short_vector p hp L hc
  obtain ⟨k, hk⟩ := hdiv v
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hv' : (v : (EuclideanSpace ℝ (Fin 4))) ≠ 0 := fun h => hv (Subtype.ext h)
  have hpos : 0 < ‖(v : (EuclideanSpace ℝ (Fin 4)))‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv')
  rw [hk] at hpos hlt
  have hkpos : (0 : ℝ) < (k : ℝ) := pos_of_mul_pos_right hpos hp'.le
  have hklt : (k : ℝ) < 2 := by
    rw [mul_comm (2 : ℝ)] at hlt
    exact (mul_lt_mul_iff_right₀ hp').mp hlt
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hkpos
  have hk2 : k < (2 : ℤ) := by exact_mod_cast hklt
  have hki : k = 1 := by omega
  exact ⟨v, by simpa [hki] using hk⟩

end A004432ShortVectors

open Module Matrix MeasureTheory

namespace A004432Congruence

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/oeis-a004432.R2.H1.lean#L87-L173 (via LTS Wiki)
set_option maxHeartbeats 1000000 in
/-- A norm-p integral quaternion in the two prescribed congruence planes.
The scalar and final coordinates are determined modulo p by the middle two. -/
theorem exists_norm_lift (p : ℕ) (hp : 0 < p) (A B : ℤ)
    (hab : (A : ZMod p)^2 + (B : ZMod p)^2 + 1 = 0) :
    ∃ r s t u : ℤ, r^2+s^2+t^2+u^2 = (p : ℤ) ∧
      (r : ZMod p) = (A : ZMod p)*s + (B : ZMod p)*t ∧
      (u : ZMod p) = (B : ZMod p)*s - (A : ZMod p)*t := by
  classical
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    !![(p:ℝ),0,0,0; 0,p,0,0; A,B,1,0; B,-(A:ℝ),0,1]
  have hd : M.det = (p : ℝ)^2 := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [Fin.prod_univ_four, M, pow_two]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim ((by decide : ¬ _ ) hij)
  have hne : M.det ≠ 0 := by rw [hd]; positivity
  let b := basisOfPiSpaceOfLinearIndependent (Matrix.linearIndependent_rows_of_det_ne_zero hne)
  have hb : ⇑b = M.row := coe_basisOfPiSpaceOfLinearIndependent _
  let L := Submodule.span ℤ (Set.range b)
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  let LE := ZLattice.comap ℝ L e.toLinearMap
  have hcov : ZLattice.covolume LE = (p : ℝ)^2 := by
    trans ZLattice.covolume L volume
    · exact ZLattice.covolume_comap L volume volume (e := e) (PiLp.volume_preserving_ofLp _)
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume (ZSpan.isAddFundamentalDomain b volume),
      ZSpan.volume_real_fundamentalDomain, hb]
    change |M.det| = _
    simp [hd]
  have integerCoords (v : LE) : ∃ r s t u : ℤ,
      (v : (EuclideanSpace ℝ (Fin 4))) 0 = (r : ℝ) ∧
      (v : (EuclideanSpace ℝ (Fin 4))) 1 = (u : ℝ) ∧
      (v : (EuclideanSpace ℝ (Fin 4))) 2 = (s : ℝ) ∧
      (v : (EuclideanSpace ℝ (Fin 4))) 3 = (t : ℝ) ∧
      (r : ZMod p) = (A : ZMod p)*s + (B : ZMod p)*t ∧
      (u : ZMod p) = (B : ZMod p)*s - (A : ZMod p)*t := by
    have hmem : e v.val ∈ Submodule.span ℤ (Set.range b) := v.property
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
    rw [hb] at hc
    have hcoords (i : Fin 4) := congrFun hc i
    refine ⟨p*c 0 + A*c 2 + B*c 3, c 2, c 3, p*c 1 + B*c 2 - A*c 3,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := hcoords 0
      simp [Fin.sum_univ_four, M, Matrix.row, e] at h
      push_cast
      linarith
    · have h := hcoords 1
      simp [Fin.sum_univ_four, M, Matrix.row, e] at h
      push_cast
      linarith
    · have h := hcoords 2
      simpa [Fin.sum_univ_four, M, Matrix.row, e] using h.symm
    · have h := hcoords 3
      simpa [Fin.sum_univ_four, M, Matrix.row, e] using h.symm
    · simp
    · simp
  have normCoords (v : LE) (r s t u : ℤ)
      (hr : (v : (EuclideanSpace ℝ (Fin 4))) 0 = (r : ℝ))
      (hu : (v : (EuclideanSpace ℝ (Fin 4))) 1 = (u : ℝ))
      (hs : (v : (EuclideanSpace ℝ (Fin 4))) 2 = (s : ℝ))
      (ht : (v : (EuclideanSpace ℝ (Fin 4))) 3 = (t : ℝ)) :
      ‖(v : (EuclideanSpace ℝ (Fin 4)))‖^2 =
        ((r^2+s^2+t^2+u^2 : ℤ) : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, hr, hu, hs, ht]
    push_cast
    ring
  have hdiv (v : LE) : ∃ k : ℤ, ‖(v : (EuclideanSpace ℝ (Fin 4)))‖^2 =
      (p : ℝ) * (k : ℝ) := by
    obtain ⟨r,s,t,u,hr,hu,hs,ht,h₁,h₂⟩ := integerCoords v
    have hz : ((r^2+s^2+t^2+u^2 : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [h₁, h₂]
      linear_combination ((s : ZMod p)^2+(t : ZMod p)^2)*hab
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    refine ⟨k, (normCoords v r s t u hr hu hs ht).trans ?_⟩
    exact_mod_cast hk
  obtain ⟨v,hv⟩ := A004432ShortVectors.exists_vector_of_squared_norm p hp LE hcov hdiv
  obtain ⟨r,s,t,u,hr,hu,hs,ht,h₁,h₂⟩ := integerCoords v
  refine ⟨r,s,t,u, ?_, h₁, h₂⟩
  rw [normCoords v r s t u hr hu hs ht] at hv
  exact_mod_cast hv

end A004432Congruence

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/oeis-a004432.R2.H1.lean#L563-L601 (via LTS Wiki)
set_option maxHeartbeats 2000000 in
lemma conjugateZero {F : Type} [Field F] (A B r s t u x y z : F)
    (hab : A^2+B^2+1=0) (hr : r=A*s+B*t) (hu : u=B*s-A*t)
    (perp : -B*x+A*y+z=0) :
    (r^2+s^2-t^2-u^2)*x + 2*(s*t+r*u)*y + 2*(s*u-r*t)*z = 0 ∧
    2*(s*t-r*u)*x + (r^2-s^2+t^2-u^2)*y + 2*(t*u+r*s)*z = 0 ∧
    2*(s*u+r*t)*x + 2*(t*u-r*s)*y + (r^2-s^2-t^2+u^2)*z = 0 := by
  rw [hr,hu]
  refine ⟨?_,?_,?_⟩
  · linear_combination ((s^2-t^2)*x+2*s*t*y)*hab + 2*(B*(s^2-t^2)-2*A*s*t)*perp
  · linear_combination (2*s*t*x-(s^2-t^2)*y)*hab + 2*(A*(s^2-t^2)+2*B*s*t)*perp
  · linear_combination ((s^2+t^2)*z)*hab - 2*(s^2+t^2)*perp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5b7fafab00b5387466879004388a033b0b95da37/reductions/oeis-a282058.R2.H1.R1.H2.R1.lean#L335-L341 (via LTS Wiki)
lemma squareEight (x : ℤ) :
    x^2%8 = if x%2=1 then 1 else if x%4=2 then 4 else 0 := by
  have e : x^2%8=(x%8)^2%8 := by simpa only [pow_two] using Int.mul_emod x x 8
  rw [e,show x%2=x%8%2 by omega,show x%4=x%8%4 by omega]
  have lo : 0 ≤ x%8 := by omega
  have hi : x%8 < 8 := by omega
  interval_cases x%8 <;> decide

lemma exists_turn_prime (m : ℕ) (h₁ : m % 8 = 1) (h₂ : ¬ IsSquare m) :
    ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ IsSquare (-(m : ZMod q)) := by
  obtain ⟨s,d,hs,_,h,hsf⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < m by omega)
  have h4 : s % 4 = 1 := by
    have e : d^2 * s % 4 = 1 := by rw [h]; omega
    rw [Nat.mul_mod, Nat.pow_mod] at e
    have := Nat.mod_lt d (by decide : 0 < 4)
    interval_cases i : d % 4 <;> norm_num at e <;> omega
  have hs1 : s ≠ 1 := by
    intro h1
    exact h₂ ⟨d, by rw [← h,h1,mul_one,sq]⟩
  obtain ⟨p,hp,b,hpb⟩ := Nat.exists_prime_and_dvd hs1
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by intro e; rw [e,two_mul] at hpb; omega
  have co : p.Coprime b := Nat.coprime_of_squarefree_mul (hpb ▸ hsf)
  obtain ⟨w, hw⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hneg : jacobiSym (w.val : ℤ) p = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_neg_one_iff]
    simpa using hw
  obtain ⟨v,hv,hb⟩ := Nat.chineseRemainder co w.val 1
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero b := ⟨fun z => by rw [z,mul_zero] at hpb; omega⟩
  have jv : jacobiSym v s = -1 := by
    rw [hpb,jacobiSym.mul_right,
      jacobiSym.mod_left' (a₁ := (v:ℤ)) (a₂ := (w.val:ℤ)) (b := p) (by exact_mod_cast (show v % p = w.val % p from hv)),
      jacobiSym.mod_left' (a₁ := (v:ℤ)) (a₂ := 1) (b := b) (by exact_mod_cast (show v % b = 1 % b from hb)),
      jacobiSym.one_left,mul_one,hneg]
  have cv : v.Coprime s := by
    have e : jacobiSym v s ≠ 0 := by omega
    have g : Int.gcd (v:ℤ) (s:ℤ) = 1 := by
      by_contra he
      exact e (jacobiSym.eq_zero_iff.mpr ⟨by omega,he⟩)
    simpa [Int.gcd,Nat.Coprime] using g
  have co4 : Nat.Coprime 4 s :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).symm.pow_left 2
  obtain ⟨r,hr4,hr⟩ := Nat.chineseRemainder co4 3 v
  have cr : r.Coprime s := by
    unfold Nat.Coprime at cv ⊢
    rwa [Nat.gcd_comm, Nat.gcd_rec,show r % s = v % s from hr,← Nat.gcd_rec, Nat.gcd_comm]
  have cru : r.Coprime (4*s) := by
    have : r % 4 = 3 := hr4
    exact Nat.Coprime.mul_right ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).pow_right 2) cr
  have : NeZero (4*s) := ⟨by omega⟩
  obtain ⟨q,_,hq,hqr⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    ((ZMod.isUnit_iff_coprime r (4*s)).mpr cru) m
  have : Fact q.Prime := ⟨hq⟩
  have eq := (ZMod.natCast_eq_natCast_iff q r (4*s)).mp hqr
  have q4 : q % 4 = 3 := (eq.of_dvd (dvd_mul_right 4 s)).trans hr4
  have qs : q % s = v % s := (eq.of_dvd (dvd_mul_left s 4)).trans hr
  have qo : Odd q := Nat.odd_iff.mpr (by omega)
  have j : jacobiSym (-(s:ℤ)) q = 1 := by
    rw [← neg_one_mul, jacobiSym.mul_left,jacobiSym.at_neg_one qo,ZMod.χ₄_nat_eq_if_mod_four,
      if_neg (by omega),if_neg (by omega),jacobiSym.quadratic_reciprocity_one_mod_four h4 qo,
      jacobiSym.mod_left' (a₂ := (v:ℤ)) (by exact_mod_cast qs),jv]
    norm_num
  obtain ⟨u,hu⟩ := ZMod.isSquare_of_jacobiSym_eq_one j
  push_cast at hu
  refine ⟨q,hq,q4,d*u,?_⟩
  rw [← h]
  push_cast
  linear_combination (d:ZMod q)^2 * hu

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5b7fafab00b5387466879004388a033b0b95da37/reductions/oeis-a282058.R2.H1.R1.H2.R1.lean#L225-L245 (via LTS Wiki)
lemma polar_plane {p : ℕ} [Fact p.Prime] (hp : p%4=3)
    {x y z : ZMod p} (hs : IsSquare (-(x^2+y^2+z^2))) :
    ∃ A B : ZMod p, A^2+B^2+1=0 ∧ -B*x+A*y+z=0 := by
  obtain ⟨w, hw⟩ := hs
  by_cases den : x^2+y^2=0
  · have vanish (u v : ZMod p) (e : u^2+v^2=0) : v=0 := by
      by_contra hv
      apply ZMod.exists_sq_eq_neg_one_iff.mp _ hp
      refine ⟨u/v,?_⟩
      field_simp
      linear_combination -e
    have hy := vanish x y den
    have hx := vanish y x (by rwa [add_comm])
    have hz := vanish w z (by rw [den] at hw; linear_combination -hw)
    obtain ⟨A,B,h⟩ := ZMod.sq_add_sq p (-1:ZMod p)
    exact ⟨A,B,by linear_combination h,by simp [hz,hy,hx]⟩
  refine ⟨(w*x-z*y)/(x^2+y^2), (w*y+z*x)/(x^2+y^2), ?_, ?_⟩
  · field_simp
    linear_combination -(x^2+y^2) * hw
  · field_simp
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5b7fafab00b5387466879004388a033b0b95da37/reductions/oeis-a282058.R2.H1.R1.H2.R1.lean#L261-L333 (via LTS Wiki)
set_option maxHeartbeats 2000000 in
lemma change_pair {m p : ℕ} [Fact p.Prime] (hp : p%4=3) (hs : IsSquare (-(m:ZMod p)))
    {x y z r : ℤ} (eq : x^2+y^2+z^2=(m:ℤ))
    (hx : x%2=1) (hr' : r=0 ∨ r=2) (hy : y%4=r) (hz : z%4=r) :
    ∃ a b c : ℤ, a^2+b^2+c^2=(m:ℤ) ∧ a%2=1 ∧ b%4=2-r ∧ c%4=2-r := by
  have polar : IsSquare (-((x:ZMod p)^2+(y:ZMod p)^2+(z:ZMod p)^2)) := by
    have e := congrArg (fun t : ℤ => (t:ZMod p)) eq
    push_cast at e
    rw [e]; exact hs
  obtain ⟨A,B,hab,perp⟩ := polar_plane hp polar
  let k := r
  have hk : k=0 ∨ k=2 := hr'
  have hyk : y%4=k := hy
  have hzk : z%4=k := hz
  have ca : ((A.val:ℤ):ZMod p)=A := by simp
  have cb : ((B.val:ℤ):ZMod p)=B := by simp
  obtain ⟨r,s,t,u,norm,hr,hu⟩ := A004432Congruence.exists_norm_lift p
    (by omega) A.val B.val (by rw [ca,cb]; exact hab)
  rw [ca,cb] at hr hu
  let X := (r^2+s^2-t^2-u^2)*x + 2*(s*t+r*u)*y + 2*(s*u-r*t)*z
  let Y := 2*(s*t-r*u)*x + (r^2-s^2+t^2-u^2)*y + 2*(t*u+r*s)*z
  let Z := 2*(s*u+r*t)*x + 2*(t*u-r*s)*y + (r^2-s^2-t^2+u^2)*z
  have div : (X:ZMod p)=0 ∧ (Y:ZMod p)=0 ∧ (Z:ZMod p)=0 := by
    dsimp [X,Y,Z]
    push_cast
    exact conjugateZero A B r s t u x y z hab hr hu perp
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp div.1
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp div.2.1
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp div.2.2
  have out : a^2+b^2+c^2=(m:ℤ) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (by omega : (p:ℤ)≠0))
    calc
      _ = ((p:ℤ)*a)^2+((p:ℤ)*b)^2+((p:ℤ)*c)^2 := by ring
      _ = (r^2+s^2+t^2+u^2)^2*(x^2+y^2+z^2) := by
        rw [← ha,← hb,← hc]
        dsimp [X,Y,Z]
        ring
      _ = _ := by rw [norm,eq]
  have change4 (l k : ℤ) (e : l%4=k%4) : (l:ZMod 4)=(k:ZMod 4) :=
    (ZMod.intCast_eq_intCast_iff' _ _ _).mpr e
  have cast4 (l k : ℤ) (e : (l:ZMod 4)=(k:ZMod 4)) : l%4=k%4 :=
    (ZMod.intCast_eq_intCast_iff' _ _ _).mp e
  have hn : ((r^2+s^2+t^2+u^2:ℤ):ZMod 4)=3 := by
    rw [norm]
    simpa using change4 p 3 (by omega)
  have ex : (x:ZMod 4)=1 ∨ (x:ZMod 4)=3 := by
    by_cases h : x%4=1
    · left; simpa using change4 x 1 (by omega)
    · right; simpa using change4 x 3 (by omega)
  have ey : (y:ZMod 4)=k := change4 y k (by omega)
  have ez : (z:ZMod 4)=k := change4 z k (by omega)
  have ek : (k:ZMod 4)=0 ∨ (k:ZMod 4)=2 := by rcases hk with h|h <;> simp [h]
  have table : ∀ r s t u x k : ZMod 4, r^2+s^2+t^2+u^2=3 → (x=1 ∨ x=3) →
      (k=0 ∨ k=2) →
      2*(s*t-r*u)*x + (r^2-s^2+t^2-u^2)*k + 2*(t*u+r*s)*k = 3*(2-k) ∧
      2*(s*u+r*t)*x + 2*(t*u-r*s)*k + (r^2-s^2-t^2+u^2)*k = 3*(2-k) := by decide +kernel
  have mod4 : (((p:ℤ)*b:ℤ):ZMod 4)=3*(2-(k:ZMod 4)) ∧
      (((p:ℤ)*c:ℤ):ZMod 4)=3*(2-(k:ZMod 4)) := by
    rw [← hb,← hc]
    dsimp [Y,Z]
    push_cast at hn ⊢
    rw [ey,ez]
    exact table r s t u x k hn ex ek
  push_cast at mod4
  have pp : (p:ZMod 4)=3 := by simpa using change4 p 3 (by omega)
  rw [pp] at mod4
  have cancel : ∀ a b : ZMod 4, 3*a=3*b → a=b := by decide +kernel
  have finish (v : ℤ) (hv : 3*(v:ZMod 4)=3*(2-(k:ZMod 4))) : v%4=2-k := by
    have e := cast4 v (2-k) (by push_cast; exact cancel _ _ hv)
    omega
  have bv := finish b mod4.1
  have cv := finish c mod4.2
  refine ⟨a,b,c,out,?_,bv,cv⟩
  have par (x : ℤ) : x^2%2 = x%2 := by
    rw [sq,Int.mul_emod]
    rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with h|h <;> rw [h] <;> decide
  have sa := par a
  have sb := par b
  have sc := par c
  have sx := par x
  have sy := par y
  have sz := par z
  clear * - sa sb sc sx sy sz bv cv hx hk hyk hzk out eq
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5b7fafab00b5387466879004388a033b0b95da37/proofs/oeis-a282058.R2.H2.lean#L502-L647 (via LTS Wiki)
namespace A282058Rotation

theorem squares_rotate (a b c d x y z : ℤ) :
    let v := (fun (a b c d x y z : ℤ) => ((a^2+b^2-c^2-d^2)*x + 2*(b*c-a*d)*y + 2*(b*d+a*c)*z, 2*(b*c+a*d)*x + (a^2-b^2+c^2-d^2)*y + 2*(c*d-a*b)*z, 2*(b*d-a*c)*x + 2*(c*d+a*b)*y + (a^2-b^2-c^2+d^2)*z)) a b c d x y z
    v.1^2 + v.2.1^2 + v.2.2^2 =
      (a^2+b^2+c^2+d^2)^2 * (x^2+y^2+z^2) := by
  simp only
  ring

private theorem move_residues
    {a b c d x y z a' b' c' d' x' y' z' : ℤ}
    (ha : a ≡ a' [ZMOD 8]) (hb : b ≡ b' [ZMOD 8])
    (hc : c ≡ c' [ZMOD 8]) (hd : d ≡ d' [ZMOD 8])
    (hx : x ≡ x' [ZMOD 8]) (hy : y ≡ y' [ZMOD 8]) (hz : z ≡ z' [ZMOD 8]) :
    let v := (fun (a b c d x y z : ℤ) => ((a^2+b^2-c^2-d^2)*x + 2*(b*c-a*d)*y + 2*(b*d+a*c)*z, 2*(b*c+a*d)*x + (a^2-b^2+c^2-d^2)*y + 2*(c*d-a*b)*z, 2*(b*d-a*c)*x + 2*(c*d+a*b)*y + (a^2-b^2-c^2+d^2)*z)) a b c d x y z
    let w := (fun (a b c d x y z : ℤ) => ((a^2+b^2-c^2-d^2)*x + 2*(b*c-a*d)*y + 2*(b*d+a*c)*z, 2*(b*c+a*d)*x + (a^2-b^2+c^2-d^2)*y + 2*(c*d-a*b)*z, 2*(b*d-a*c)*x + 2*(c*d+a*b)*y + (a^2-b^2-c^2+d^2)*z)) a' b' c' d' x' y' z'
    (v.1 ≡ w.1 [ZMOD 8]) ∧ (v.2.1 ≡ w.2.1 [ZMOD 8]) ∧
      (v.2.2 ≡ w.2.2 [ZMOD 8]) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact ((((ha.pow 2).add (hb.pow 2)).sub (hc.pow 2)).sub (hd.pow 2)).mul hx
      |>.add (((hb.mul hc).sub (ha.mul hd)).mul_left 2 |>.mul hy)
      |>.add (((hb.mul hd).add (ha.mul hc)).mul_left 2 |>.mul hz)
  · exact (((hb.mul hc).add (ha.mul hd)).mul_left 2 |>.mul hx)
      |>.add ((((ha.pow 2).sub (hb.pow 2)).add (hc.pow 2)).sub (hd.pow 2) |>.mul hy)
      |>.add (((hc.mul hd).sub (ha.mul hb)).mul_left 2 |>.mul hz)
  · exact (((hb.mul hd).sub (ha.mul hc)).mul_left 2 |>.mul hx)
      |>.add (((hc.mul hd).add (ha.mul hb)).mul_left 2 |>.mul hy)
      |>.add ((((ha.pow 2).sub (hb.pow 2)).sub (hc.pow 2)).add (hd.pow 2) |>.mul hz)

private theorem smaller_mod {a b m : ℤ} (h : a ≡ b [ZMOD 8]) (hm : m ∣ (8 : ℤ)) :
    a % m = b % m :=
  (Int.modEq_of_dvd (hm.trans h.dvd)).eq

private theorem desired_of_congr {v w : ℤ × ℤ × ℤ}
    (hX : v.1 ≡ w.1 [ZMOD 8]) (hY : v.2.1 ≡ w.2.1 [ZMOD 8])
    (hZ : v.2.2 ≡ w.2.2 [ZMOD 8]) (hw : (fun (v : ℤ × ℤ × ℤ) => v.1 % 2 = 1 ∧ v.2.1 % 4 = 0 ∧ v.2.2 % 4 = 0 ∧ (v.2.1+v.2.2)%8=4) w) : (fun (v : ℤ × ℤ × ℤ) => v.1 % 2 = 1 ∧ v.2.1 % 4 = 0 ∧ v.2.2 % 4 = 0 ∧ (v.2.1+v.2.2)%8=4) v := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (smaller_mod hX (by decide)).trans hw.1
  · exact (smaller_mod hY (by decide)).trans hw.2.1
  · exact (smaller_mod hZ (by decide)).trans hw.2.2.1
  · exact (hY.add hZ).eq.trans hw.2.2.2

private theorem residue_parity (v s : ℤ) (hs0 : 0 ≤ s) (hs2 : s < 2) (hv : v % 2 = s) :
    ∃ i : Fin 4, v ≡ 2*(i.val : ℤ)+s [ZMOD 8] := by
  have hv0 := Int.emod_nonneg v (by decide : (8 : ℤ) ≠ 0)
  have hv8 := Int.emod_lt_of_pos v (by decide : (0 : ℤ) < 8)
  have hq : 0 ≤ v%8/2 := by omega
  let i : Fin 4 := ⟨(v%8/2).toNat, by omega⟩
  refine ⟨i, ?_⟩
  have hi : (i.val : ℤ) = v%8/2 := Int.toNat_of_nonneg hq
  rw [hi, show 2*(v%8/2)+s=v%8 by omega]
  exact (Int.mod_modEq v 8).symm

private theorem residue_even (v : ℤ) (h : v % 2 = 0) :
    ∃ i : Fin 4, v ≡ 2*(i.val : ℤ) [ZMOD 8] := by
  simpa using residue_parity v 0 (by decide) (by decide) h

private theorem residue_odd (v : ℤ) (h : v % 2 = 1) :
    ∃ i : Fin 4, v ≡ 2*(i.val : ℤ)+1 [ZMOD 8] :=
  residue_parity v 1 (by decide) (by decide) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem one_odd_table :
    ∀ a b c d x : Fin 4, ∀ e : Fin 2,
      (2*(c.val : ℤ)) % 4 ≠ (2*(d.val : ℤ)) % 4 →
      (fun (v : ℤ × ℤ × ℤ) => v.1 % 2 = 1 ∧ v.2.1 % 4 = 0 ∧ v.2.2 % 4 = 0 ∧ (v.2.1+v.2.2)%8=4) ((fun (a b c d x y z : ℤ) => ((a^2+b^2-c^2-d^2)*x + 2*(b*c-a*d)*y + 2*(b*d+a*c)*z, 2*(b*c+a*d)*x + (a^2-b^2+c^2-d^2)*y + 2*(c*d-a*b)*z, 2*(b*d-a*c)*x + 2*(c*d+a*b)*y + (a^2-b^2-c^2+d^2)*z)) (2*(a.val:ℤ)+1) (2*(b.val:ℤ)) (2*(c.val:ℤ)) (2*(d.val:ℤ))
        (2*(x.val:ℤ)+1) (4*(e.val:ℤ)) (4*(e.val:ℤ))) := by
  decide +kernel

theorem one_odd (a b c d x y z : ℤ)
    (ha : a%2=1) (hb : b%2=0) (hc : c%2=0) (hd : d%2=0) (hx : x%2=1)
    (hcd : c%4≠d%4) (hyz : y%2=z%2) :
    (fun (v : ℤ × ℤ × ℤ) => v.1 % 2 = 1 ∧ v.2.1 % 4 = 0 ∧ v.2.2 % 4 = 0 ∧ (v.2.1+v.2.2)%8=4) ((fun (a b c d x y z : ℤ) => ((a^2+b^2-c^2-d^2)*x + 2*(b*c-a*d)*y + 2*(b*d+a*c)*z, 2*(b*c+a*d)*x + (a^2-b^2+c^2-d^2)*y + 2*(c*d-a*b)*z, 2*(b*d-a*c)*x + 2*(c*d+a*b)*y + (a^2-b^2-c^2+d^2)*z)) a b c d x (4*y) (4*z)) := by
  obtain ⟨A,hA⟩ := residue_odd a ha
  obtain ⟨B,hB⟩ := residue_even b hb
  obtain ⟨C,hC⟩ := residue_even c hc
  obtain ⟨D,hD⟩ := residue_even d hd
  obtain ⟨X,hX⟩ := residue_odd x hx
  have he0 := Int.emod_nonneg y (by decide : (2 : ℤ) ≠ 0)
  have he2 := Int.emod_lt_of_pos y (by decide : (0 : ℤ) < 2)
  let E : Fin 2 := ⟨(y%2).toNat, by omega⟩
  have he : (E.val : ℤ) = y%2 := Int.toNat_of_nonneg he0
  have scale (v : ℤ) (h : v%2=y%2) : 4*v ≡ 4*(E.val : ℤ) [ZMOD 8] := by
    apply Int.modEq_of_dvd
    exact ⟨-(v/2), by rw [he, ← h]; omega⟩
  obtain ⟨pX,pY,pZ⟩ := move_residues hA hB hC hD hX (scale y rfl) (scale z hyz.symm)
  have hcd' : (2*(C.val : ℤ))%4 ≠ (2*(D.val : ℤ))%4 := by
    rw [← smaller_mod hC (by decide), ← smaller_mod hD (by decide)]
    exact hcd
  exact desired_of_congr pX pY pZ (one_odd_table A B C D X E hcd')

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem three_odd_table (a : Fin 4) :
    ∀ b c d x y z : Fin 4,
      (fun (v : ℤ × ℤ × ℤ) => v.1 % 2 = 1 ∧ v.2.1 % 4 = 0 ∧ v.2.2 % 4 = 0 ∧ (v.2.1+v.2.2)%8=4) ((fun (a b c d x y z : ℤ) => ((a^2+b^2-c^2-d^2)*x + 2*(b*c-a*d)*y + 2*(b*d+a*c)*z, 2*(b*c+a*d)*x + (a^2-b^2+c^2-d^2)*y + 2*(c*d-a*b)*z, 2*(b*d-a*c)*x + 2*(c*d+a*b)*y + (a^2-b^2-c^2+d^2)*z)) (2*(a.val:ℤ)+1) (2*(b.val:ℤ)+1) (2*(c.val:ℤ)+1) (2*(d.val:ℤ))
        (2*(x.val:ℤ)+1) (2*(2*(y.val:ℤ)+1)) (2*(2*(z.val:ℤ)+1))) ∨
      (fun (v : ℤ × ℤ × ℤ) => v.1 % 2 = 1 ∧ v.2.1 % 4 = 0 ∧ v.2.2 % 4 = 0 ∧ (v.2.1+v.2.2)%8=4) ((fun (a b c d x y z : ℤ) => ((a^2+b^2-c^2-d^2)*x + 2*(b*c-a*d)*y + 2*(b*d+a*c)*z, 2*(b*c+a*d)*x + (a^2-b^2+c^2-d^2)*y + 2*(c*d-a*b)*z, 2*(b*d-a*c)*x + 2*(c*d+a*b)*y + (a^2-b^2-c^2+d^2)*z)) (2*(a.val:ℤ)+1) (-(2*(b.val:ℤ)+1)) (2*(c.val:ℤ)+1) (2*(d.val:ℤ))
        (2*(x.val:ℤ)+1) (2*(2*(y.val:ℤ)+1)) (2*(2*(z.val:ℤ)+1))) := by
  fin_cases a
  all_goals decide +kernel

theorem three_odd (a b c d x y z : ℤ)
    (ha : a%2=1) (hb : b%2=1) (hc : c%2=1) (hd : d%2=0)
    (hx : x%2=1) (hy : y%2=1) (hz : z%2=1) :
    (fun (v : ℤ × ℤ × ℤ) => v.1 % 2 = 1 ∧ v.2.1 % 4 = 0 ∧ v.2.2 % 4 = 0 ∧ (v.2.1+v.2.2)%8=4) ((fun (a b c d x y z : ℤ) => ((a^2+b^2-c^2-d^2)*x + 2*(b*c-a*d)*y + 2*(b*d+a*c)*z, 2*(b*c+a*d)*x + (a^2-b^2+c^2-d^2)*y + 2*(c*d-a*b)*z, 2*(b*d-a*c)*x + 2*(c*d+a*b)*y + (a^2-b^2-c^2+d^2)*z)) a b c d x (2*y) (2*z)) ∨
      (fun (v : ℤ × ℤ × ℤ) => v.1 % 2 = 1 ∧ v.2.1 % 4 = 0 ∧ v.2.2 % 4 = 0 ∧ (v.2.1+v.2.2)%8=4) ((fun (a b c d x y z : ℤ) => ((a^2+b^2-c^2-d^2)*x + 2*(b*c-a*d)*y + 2*(b*d+a*c)*z, 2*(b*c+a*d)*x + (a^2-b^2+c^2-d^2)*y + 2*(c*d-a*b)*z, 2*(b*d-a*c)*x + 2*(c*d+a*b)*y + (a^2-b^2-c^2+d^2)*z)) a (-b) c d x (2*y) (2*z)) := by
  obtain ⟨A,hA⟩ := residue_odd a ha
  obtain ⟨B,hB⟩ := residue_odd b hb
  obtain ⟨C,hC⟩ := residue_odd c hc
  obtain ⟨D,hD⟩ := residue_even d hd
  obtain ⟨X,hX⟩ := residue_odd x hx
  obtain ⟨Y,hY⟩ := residue_odd y hy
  obtain ⟨Z,hZ⟩ := residue_odd z hz
  rcases three_odd_table A B C D X Y Z with h | h
  · obtain ⟨pX,pY,pZ⟩ := move_residues hA hB hC hD hX (hY.mul_left 2) (hZ.mul_left 2)
    exact Or.inl (desired_of_congr pX pY pZ h)
  · have hB' := (Int.neg_modEq_neg).mpr hB
    obtain ⟨pX,pY,pZ⟩ := move_residues hA hB' hC hD hX (hY.mul_left 2) (hZ.mul_left 2)
    exact Or.inr (desired_of_congr pX pY pZ h)

theorem decode_rotation (v : ℤ × ℤ × ℤ) (hv : (fun (v : ℤ × ℤ × ℤ) => v.1 % 2 = 1 ∧ v.2.1 % 4 = 0 ∧ v.2.2 % 4 = 0 ∧ (v.2.1+v.2.2)%8=4) v) :
    Odd v.1 ∧ Odd (v.2.1/4 + v.2.2/4) ∧
      v.1^2+v.2.1^2+v.2.2^2 =
        v.1^2 + 16*((v.2.1/4)^2 + (v.2.2/4)^2) := by
  rcases hv with ⟨h1,h2,h3,h4⟩
  have hY : v.2.1 = 4*(v.2.1/4) := by omega
  have hZ : v.2.2 = 4*(v.2.2/4) := by omega
  refine ⟨Int.odd_iff.mpr h1, Int.odd_iff.mpr (by omega), ?_⟩
  calc
    _ = v.1^2 + (4*(v.2.1/4))^2+(4*(v.2.2/4))^2 := by
      nth_rw 1 [hY]
      nth_rw 1 [hZ]
    _ = _ := by ring

end A282058Rotation

open A282058Rotation

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5b7fafab00b5387466879004388a033b0b95da37/proofs/oeis-a282058.R2.H2.lean#L654-L674 (via LTS Wiki)
private theorem sq_mod_four (x : ℤ) : x ^ 2 ≡ x % 2 [ZMOD 4] := by
  change x ^ 2 % 4 = (x % 2) % 4
  have hs : x ^ 2 % 4 = (x % 4) ^ 2 % 4 := by
    simp only [pow_two]
    rw [← Int.mul_emod]
  have h2 : (x % 2) % 4 = (x % 4) % 2 := by omega
  rw [hs, h2]
  have hlo := Int.emod_nonneg x (by decide : (4 : ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 4)
  interval_cases hx : x % 4 using hlo, hhi <;> norm_num [hx]

private theorem odd_square_count (a b c d : ℤ) :
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) % 4 =
      (a % 2 + b % 2 + c % 2 + d % 2) % 4 :=
  (((sq_mod_four a).add (sq_mod_four b)).add (sq_mod_four c)).add (sq_mod_four d)

private theorem int_four_squares (p : ℕ) :
    ∃ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ) := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares p
  exact ⟨a, b, c, d, by exact_mod_cast h⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5b7fafab00b5387466879004388a033b0b95da37/proofs/oeis-a282058.R2.H2.lean#L691-L718 (via LTS Wiki)
private theorem three_odd_shape (p : ℕ) (hp : (p : ℤ) % 4 = 3) :
    ∃ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ) ∧
      a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ d % 2 = 0 := by
  obtain ⟨a, b, c, d, h⟩ := int_four_squares p
  have hs := odd_square_count a b c d
  rw [h, hp] at hs
  rcases (show a % 2 = 0 ∨ b % 2 = 0 ∨ c % 2 = 0 ∨ d % 2 = 0 from by omega) with
    ha | hb | hc | hd
  · exact ⟨b, c, d, a, by simpa only [add_comm, add_left_comm, add_assoc] using h,
      by omega, by omega, by omega, ha⟩
  · exact ⟨a, c, d, b, by simpa only [add_comm, add_left_comm, add_assoc] using h,
      by omega, by omega, by omega, hb⟩
  · exact ⟨a, b, d, c, by simpa only [add_comm, add_left_comm, add_assoc] using h,
      by omega, by omega, by omega, hc⟩
  · exact ⟨a, b, c, d, h, by omega, by omega, by omega, hd⟩

private theorem place_distinct_residues {a b c d u : ℤ}
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = u)
    (ha : a % 2 = 1) (hb : b % 2 = 0) (hc : c % 2 = 0) (hd : d % 2 = 0)
    (hmix : b % 4 ≠ c % 4 ∨ b % 4 ≠ d % 4) :
    ∃ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = u ∧
      a % 2 = 1 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 0 ∧ c % 4 ≠ d % 4 := by
  rcases hmix with hbc | hbd
  · exact ⟨a, d, b, c, by simpa only [add_comm, add_left_comm, add_assoc] using h,
      ha, hd, hb, hc, hbc⟩
  · exact ⟨a, c, b, d, by simpa only [add_comm, add_left_comm, add_assoc] using h,
      ha, hc, hb, hd, hbd⟩

lemma two_types (m : ℕ) (hm : m%8=1) (ns : ¬ IsSquare m) (k : ℤ) (hk : k=0 ∨ k=2) :
    ∃ x y z : ℤ, x^2+y^2+z^2 = (m:ℤ) ∧ x%2=1 ∧ y%4=k ∧ z%4=k := by
  obtain ⟨a,b,c,h⟩ := Ankeny.sum_three_squares m (by omega) (by
    intro r s eq
    cases r with
    | zero => rw [pow_zero,one_mul] at eq; omega
    | succ r =>
      have h4 : 4 ∣ m := ⟨4^r*(8*s+7),by rw [eq,pow_succ]; ring⟩
      omega)
  have ones : ∃ x y z : ℤ, x^2+y^2+z^2=(m:ℤ) ∧ x%2=1 := by
    by_cases ha : a%2=1
    · exact ⟨a,b,c,h,ha⟩
    by_cases hb : b%2=1
    · exact ⟨b,a,c,by rw [add_comm (b^2),h],hb⟩
    refine ⟨c,a,b,by linear_combination h,?_⟩
    have e := squareEight a
    have f := squareEight b
    have g := squareEight c
    split_ifs at e f g <;> omega
  obtain ⟨x,y,z,eq,hx⟩ := ones
  have types : (y%4=0 ∧ z%4=0) ∨ (y%4=2 ∧ z%4=2) := by
    have e := squareEight x
    have f := squareEight y
    have g := squareEight z
    rw [if_pos hx] at e
    split_ifs at f g <;> omega
  obtain ⟨q,hq,q4,hs⟩ := exists_turn_prime m hm ns
  have : Fact q.Prime := ⟨hq⟩
  rcases types with ⟨hy,hz⟩ | ⟨hy,hz⟩ <;> rcases hk with rfl | rfl
  · exact ⟨x,y,z,eq,hx,hy,hz⟩
  · exact change_pair q4 hs eq hx (Or.inl rfl) hy hz
  · exact change_pair q4 hs eq hx (Or.inr rfl) hy hz
  · exact ⟨x,y,z,eq,hx,hy,hz⟩

lemma mixed_quaternion (p : ℕ) (hp : 5 ≤ p) (hp4 : p%4 = 1) :
    ∃ a b c d : ℤ, a^2+b^2+c^2+d^2=(p:ℤ) ∧
      a%2=1 ∧ b%2=0 ∧ c%2=0 ∧ d%2=0 ∧ c%4 ≠ d%4 := by
  have pick : ∃ a t : ℕ, a%2=1 ∧ p=a^2+4*t ∧ (t%4=1 ∨ t%4=2) := by
    by_cases low : p%16=5 ∨ p%16=9
    · exact ⟨1,(p-1)/4,rfl,by norm_num; omega,by omega⟩
    · exact ⟨3,(p-9)/4,rfl,by norm_num; omega,by omega⟩
  obtain ⟨a,t,ho,e,ht⟩ := pick
  obtain ⟨b,c,d,eq⟩ := Ankeny.sum_three_squares t (by omega) (by
    intro r s er
    cases r with
    | zero => rw [pow_zero,one_mul] at er; omega
    | succ r =>
      have h4 : 4 ∣ t := ⟨4^r*(8*s+7),by rw [er,pow_succ]; ring⟩
      omega)
  have ne : 2*b%4 ≠ 2*c%4 ∨ 2*b%4 ≠ 2*d%4 := by
    have f := squareEight b
    have g := squareEight c
    have h := squareEight d
    split_ifs at f g h <;> omega
  have val : (a:ℤ)^2+(2*b)^2+(2*c)^2+(2*d)^2=(p:ℤ) := by
    rw [e]
    push_cast
    linear_combination 4 * eq
  exact place_distinct_residues val (by omega) (by omega) (by omega) (by omega) ne

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5b7fafab00b5387466879004388a033b0b95da37/proofs/oeis-a282058.R2.H2.lean#L34-L57 (via LTS Wiki)
theorem triPlusTwoOddSq_of_squares {n : ℕ} {X Y Z : ℤ}
    (hX : Odd X) (hYZ : Odd (Y + Z))
    (h : 8 * (n : ℤ) + 1 = X ^ 2 + 16 * (Y ^ 2 + Z ^ 2)) :
    IsTriPlusTwoOddSq n := by
  have hdiff : Odd (Y - Z) := by
    obtain ⟨b, hb⟩ := hYZ
    exact ⟨b - Z, by omega⟩
  obtain ⟨k, hk⟩ := hX.natAbs
  obtain ⟨i, hi⟩ := hYZ.natAbs
  obtain ⟨j, hj⟩ := hdiff.natAbs
  have hkSq : ((↑(2 * k + 1) : ℤ) ^ 2) = X ^ 2 := by
    rw [← hk, Int.natCast_natAbs, sq_abs]
  have hiSq : ((↑(2 * i + 1) : ℤ) ^ 2) = (Y + Z) ^ 2 := by
    rw [← hi, Int.natCast_natAbs, sq_abs]
  have hjSq : ((↑(2 * j + 1) : ℤ) ^ 2) = (Y - Z) ^ 2 := by
    rw [← hj, Int.natCast_natAbs, sq_abs]
  have hsum : 8 * (n : ℤ) + 1 =
      (↑(2 * k + 1) : ℤ) ^ 2 + 8 * ((↑(2 * i + 1) : ℤ) ^ 2 + (↑(2 * j + 1) : ℤ) ^ 2) := by
    rw [hkSq, hiSq, hjSq, h]
    ring
  have hnat : 8 * n + 1 = (2 * k + 1) ^ 2 + 8 * ((2 * i + 1) ^ 2 + (2 * j + 1) ^ 2) := by
    exact_mod_cast hsum
  have even := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)
  have tri : (2*k+1)^2 = 8*(k*(k+1)/2)+1 := by nlinarith only [even]
  rw [tri] at hnat
  exact ⟨k, i, j, by omega⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5b7fafab00b5387466879004388a033b0b95da37/proofs/oeis-a282058.R2.H2.lean#L751-L756 (via LTS Wiki)
private theorem representation_of_rotation {n : ℕ} {v : ℤ × ℤ × ℤ}
    (hv : (fun (v : ℤ × ℤ × ℤ) => v.1 % 2 = 1 ∧ v.2.1 % 4 = 0 ∧ v.2.2 % 4 = 0 ∧ (v.2.1+v.2.2)%8=4) v) (h : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 8 * (n : ℤ) + 1) :
    IsTriPlusTwoOddSq n := by
  obtain ⟨hx, hyz, hd⟩ := decode_rotation v hv
  exact triPlusTwoOddSq_of_squares hx hyz (h.symm.trans hd)

lemma finish_turn {m n p : ℕ} {a b c d x y z : ℤ}
    (eq : 8*n+1=p^2*m) (four : a^2+b^2+c^2+d^2=(p:ℤ))
    (three : x^2+y^2+z^2=(m:ℤ)) (ok : (fun (v : ℤ × ℤ × ℤ) => v.1 % 2 = 1 ∧ v.2.1 % 4 = 0 ∧ v.2.2 % 4 = 0 ∧ (v.2.1+v.2.2)%8=4) ((fun (a b c d x y z : ℤ) => ((a^2+b^2-c^2-d^2)*x + 2*(b*c-a*d)*y + 2*(b*d+a*c)*z, 2*(b*c+a*d)*x + (a^2-b^2+c^2-d^2)*y + 2*(c*d-a*b)*z, 2*(b*d-a*c)*x + 2*(c*d+a*b)*y + (a^2-b^2-c^2+d^2)*z)) a b c d x y z)) :
    IsTriPlusTwoOddSq n := by
  apply representation_of_rotation ok
  have v := squares_rotate a b c d x y z
  dsimp only at v
  rw [v,four,three]
  exact_mod_cast eq.symm

lemma nonsq (n : ℕ) (ht : ¬ IsTri n) : ¬ IsSquare (8*n+1) := by
  rintro ⟨u,hu⟩
  have hodd : u%2=1 := by
    have m := congrArg (fun t : ℕ => t%2) hu
    change (8*n+1)%2=u*u%2 at m
    rw [Nat.mul_mod] at m
    by_contra ne
    rw [show u%2=0 by omega] at m
    omega
  let k := u/2
  have he : u=2*k+1 := by dsimp [k]; omega
  rw [he] at hu
  have even := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)
  exact ht ⟨k,by nlinarith only [even,hu]⟩

lemma square_lift (n p : ℕ) (hp : p.Prime) (hd : p^2 ∣ 8*n+1) (ht : ¬ IsTri n) :
    IsTriPlusTwoOddSq n := by
  obtain ⟨m,eq⟩ := hd
  have even : p ≠ 2 := by
    intro e
    rw [e] at eq
    norm_num at eq
    omega
  have ho := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left even)
  have pm : p^2%8 = 1 := by
    rw [Nat.pow_mod]
    have e : p%8 < 8 := by omega
    interval_cases h : p%8 <;> first | decide | omega
  have hm : m%8=1 := by
    have e : (p^2*m)%8=1 := by rw [← eq]; omega
    rwa [Nat.mul_mod,pm,one_mul,Nat.mod_mod] at e
  have ns : ¬ IsSquare m := by
    rintro ⟨v,hv⟩
    exact nonsq n ht ⟨p*v,by rw [eq,hv];ring⟩
  by_cases h1 : p%4=1
  · have hl := hp.two_le
    obtain ⟨x,y,z,xyz,hx,hy,hz⟩ := two_types m hm ns 0 (Or.inl rfl)
    obtain ⟨u,rfl⟩ := Int.dvd_of_emod_eq_zero hy
    obtain ⟨v,rfl⟩ := Int.dvd_of_emod_eq_zero hz
    by_cases par : u%2=v%2
    · obtain ⟨a,b,c,d,e,ha,hb,hc,hd,hdc⟩ := mixed_quaternion p (by omega) h1
      exact finish_turn eq e xyz (one_odd a b c d x u v ha hb hc hd hx hdc par)
    · apply triPlusTwoOddSq_of_squares (X := (p:ℤ)*x) (Y := (p:ℤ)*u) (Z := (p:ℤ)*v)
      · exact Odd.mul (by exact_mod_cast Nat.odd_iff.mpr ho) (Int.odd_iff.mpr hx)
      · rw [← mul_add]
        exact Odd.mul (by exact_mod_cast Nat.odd_iff.mpr ho) (Int.odd_iff.mpr (by omega))
      · have he : 8*(n:ℤ)+1=(p:ℤ)^2*m := by exact_mod_cast eq
        rw [he,← xyz]
        ring
  · obtain ⟨a,b,c,d,e,ha,hb,hc,hd⟩ := three_odd_shape p (by omega)
    obtain ⟨x,y,z,xyz,hx,hy,hz⟩ := two_types m hm ns 2 (Or.inr rfl)
    let u := y/2
    let v := z/2
    have ey : y=2*u := by dsimp [u];omega
    have ez : z=2*v := by dsimp [v];omega
    rw [ey,ez] at xyz
    rcases three_odd a b c d x u v ha hb hc hd hx (by omega) (by omega) with h|h
    · exact finish_turn eq e xyz h
    · exact finish_turn eq (by simpa only [neg_sq] using e) xyz h

lemma nonsquarefree (n : ℕ) (h : ¬ Squarefree (8*n+1)) (ht : ¬ IsTri n) :
    IsTriPlusTwoOddSq n := by
  by_contra bad
  apply h
  intro d hd
  by_contra ne
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (Nat.isUnit_iff.not.mp ne)
  exact bad (square_lift n p hp (by rw [sq];exact dvd_trans (mul_dvd_mul pd pd) hd) ht)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/30e75e18ab6b01495dfca86fae132630269928e8/reductions/oeis-a282058.R2.H1.R1.H2.R1.lean#L1574-L1585 (via LTS Wiki)
lemma factorFive {m : ℕ} (hm : m%8=5)
    (two : ∃ a b : ℕ, m=a^2+b^2) :
    ∃ a b : ℤ, a^2+b^2=(m:ℤ) ∧ a%2=1 ∧ b%4=2 := by
  obtain ⟨a,b,eq⟩ := two
  have e : (a:ℤ)^2+(b:ℤ)^2=m := by exact_mod_cast eq.symm
  have aa := squareEight a
  have bb := squareEight b
  have cases : ((a:ℤ)%2=1 ∧ (b:ℤ)%4=2) ∨ ((b:ℤ)%2=1 ∧ (a:ℤ)%4=2) := by
    split_ifs at aa bb <;> omega
  rcases cases with ⟨ha,hb⟩|⟨hb,ha⟩
  · exact ⟨a,b,e,ha,hb⟩
  · exact ⟨b,a,by rwa [add_comm],hb,ha⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/30e75e18ab6b01495dfca86fae132630269928e8/reductions/oeis-a282058.R2.H1.R1.H2.R1.lean#L1589-L1643 (via LTS Wiki)
lemma gaussianProduct {n k a b p : ℕ} (rep : 8*n+1=16*k^2+(a^2+b^2))
    (prime : p.Prime) (hp : p ∣ a^2+b^2) (h5 : p%8=5) : IsTriPlusTwoOddSq n := by
  obtain ⟨m,hm⟩ := hp
  have pm : 8*n+1=16*k^2+p*m := by rw [rep,hm]
  have m5 : m%8=5 := by
    have e : (p*m)%8=1 := by omega
    rw [Nat.mul_mod p m,h5] at e
    omega
  have ft : Fact p.Prime := ⟨prime⟩
  have two : ∃ u v : ℕ, m=u^2+v^2 := by
    have e := (Nat.eq_sq_add_sq_iff (n:=p*m)).mp ⟨a,b,hm.symm⟩
    rw [Nat.eq_sq_add_sq_iff]
    intro q hq h3
    obtain ⟨pq,dq,m0⟩ := Nat.mem_primeFactors.mp hq
    have fq : Fact q.Prime := ⟨pq⟩
    have ne : ¬ q ∣ p := fun h =>
      have same := (Nat.prime_dvd_prime_iff_eq pq prime).mp h
      by omega
    have good := e q (Nat.mem_primeFactors.mpr
      ⟨pq,dvd_mul_of_dvd_right dq p,mul_ne_zero prime.ne_zero m0⟩) h3
    rwa [padicValNat.mul prime.ne_zero m0,padicValNat.eq_zero_of_not_dvd ne,zero_add] at good
  obtain ⟨r,s,rs⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
  obtain ⟨a,b,e,ha,hb⟩ := factorFive h5 ⟨r,s,rs.symm⟩
  obtain ⟨c,d,f,hc,hd⟩ := factorFive m5 two
  have norm : (a^2+b^2)*(c^2+d^2)+(4*(k:ℤ))^2=8*(n:ℤ)+1 := by
    rw [e,f]
    have pm' : 8*(n:ℤ)+1=16*(k:ℤ)^2+(p:ℤ)*m := by exact_mod_cast pm
    rw [pm']
    ring
  have even (x y : ℤ) (hx : x%2=1) (hy : y%4=2) : (x*y)%4=2 := by
    obtain ⟨X,hX⟩ : ∃ X, x=2*X+1 := ⟨x/2,by omega⟩
    obtain ⟨Y,hY⟩ : ∃ Y, y=4*Y+2 := ⟨y/4,by omega⟩
    rw [hX,hY]
    ring_nf
    omega
  have ad := even a d ha hd
  have bc : (b*c)%4=2 := by rw [mul_comm]; exact even c b hc hb
  have odd : (a*c)%2=1 := by rw [Int.mul_emod,ha,hc]; decide
  have ev : (b*d)%2=0 := by rw [Int.mul_emod,show b%2=0 by omega]; simp
  have get (x y : ℤ) (h : x^2+y^2+(4*(k:ℤ))^2=8*(n:ℤ)+1)
      (ox : x%2=1) (ey : y%4=0) (diff : y%8≠(4*(k:ℤ))%8) :
      IsTriPlusTwoOddSq n := by
    exact representation_of_rotation (v := (x,y,4*(k:ℤ))) ⟨ox,ey,by dsimp; omega,by dsimp; omega⟩ h
  by_cases h : (a*d+b*c)%8=(4*(k:ℤ))%8
  · exact get (a*c+b*d) (a*d-b*c) (by linear_combination norm) (by omega) (by omega) (by omega)
  · exact get (a*c-b*d) (a*d+b*c) (by linear_combination norm) (by omega) (by omega) h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c2045a802f10cab810f4fb196477d745a632befd/reductions/oeis-a282058.R2.H1.R1.lean#L992-L1027 (via LTS Wiki)
theorem normalize_pair_of_four (y z : ℤ) (hy4 : y%4=0) (hz4 : z%4=0)
    (hpos : 0 < y^2+z^2) :
    ∃ u v : ℤ, u%4=0 ∧ v%4=0 ∧ (u%5≠0 ∨ v%5≠0) ∧ u^2+v^2=y^2+z^2 := by
  suffices general : ∀ n : ℕ, ∀ y z : ℤ, (n:ℤ)=y^2+z^2 → y%4=0 → z%4=0 →
      0 < y^2+z^2 → ∃ u v : ℤ, u%4=0 ∧ v%4=0 ∧ (u%5≠0 ∨ v%5≠0) ∧
        u^2+v^2=y^2+z^2 by
    exact general (y^2+z^2).toNat y z (Int.toNat_of_nonneg hpos.le) hy4 hz4 hpos
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y z hn hy hz pos
    by_cases have_good : y%5≠0 ∨ z%5≠0
    · exact ⟨y,z,hy,hz,have_good,rfl⟩
    push Not at have_good
    let y₀ := y/5
    let z₀ := z/5
    have eqy : y=5*y₀ := by dsimp [y₀]; omega
    have eqz : z=5*z₀ := by dsimp [z₀]; omega
    have eq : y^2+z^2=25*(y₀^2+z₀^2) := by rw [eqy,eqz]; ring
    have pos₀ : 0 < y₀^2+z₀^2 := by omega
    have hy₀ : y₀%4=0 := by omega
    have hz₀ : z₀%4=0 := by omega
    let n₀ := (y₀^2+z₀^2).toNat
    have hn₀ : (n₀:ℤ)=y₀^2+z₀^2 := Int.toNat_of_nonneg pos₀.le
    have small : n₀<n := by omega
    obtain ⟨u,v,hu,hv,prim,norm⟩ := ih n₀ small y₀ z₀ hn₀ hy₀ hz₀ pos₀
    by_cases hp : (3*u+4*v)%5=0
    · have hv' : (3*u-4*v)%5≠0 := by
        intro hm
        exact prim.elim (by omega) (by omega)
      refine ⟨3*u-4*v,4*u+3*v,by omega,by omega,Or.inl hv',?_⟩
      rw [eq,← norm]
      ring
    · refine ⟨3*u+4*v,3*v-4*u,by omega,by omega,Or.inl hp,?_⟩
      rw [eq,← norm]
      ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c2045a802f10cab810f4fb196477d745a632befd/reductions/oeis-a282058.R2.H1.R1.lean#L1139-L1144 (via LTS Wiki)
private theorem square_mod_five (x : ℤ) :
    x^2%5=0 ∨ x^2%5=1 ∨ x^2%5=4 := by
  rw [show x^2%5=(x%5)^2%5 by simpa only [pow_two] using Int.mul_emod x x 5]
  have lo : 0≤x%5 := by omega
  have hi : x%5<5 := by omega
  interval_cases x%5 <;> decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c2045a802f10cab810f4fb196477d745a632befd/reductions/oeis-a282058.R2.H1.R1.lean#L1146-L1151 (via LTS Wiki)
private theorem square_zero_mod_five {x : ℤ} (h : x^2%5=0) : x%5=0 := by
  have eq : x^2%5=(x%5)^2%5 := by simpa only [pow_two] using Int.mul_emod x x 5
  rw [eq] at h
  have lo : 0≤x%5 := by omega
  have hi : x%5<5 := by omega
  interval_cases x%5 <;> simp_all

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c2045a802f10cab810f4fb196477d745a632befd/reductions/oeis-a282058.R2.H1.R1.lean#L1155-L1172 (via LTS Wiki)
theorem five_pair_or_both_zero (x y z : ℤ)
    (h5 : (x^2+y^2+z^2)%5=1 ∨ (x^2+y^2+z^2)%5=4) :
    (x^2+y^2)%5=0 ∨ (x^2+z^2)%5=0 ∨ (y%5=0 ∧ z%5=0) := by
  have sums : (x^2+y^2+z^2)%5=(x^2%5+y^2%5+z^2%5)%5 := by
    rw [Int.add_emod (x^2+y^2) (z^2),Int.add_emod (x^2) (y^2)]
    omega
  rw [sums] at h5
  by_cases hxy : (x^2+y^2)%5=0
  · exact Or.inl hxy
  by_cases hxz : (x^2+z^2)%5=0
  · exact Or.inr (Or.inl hxz)
  rw [Int.add_emod (x^2) (y^2)] at hxy
  rw [Int.add_emod (x^2) (z^2)] at hxz
  refine Or.inr (Or.inr ⟨square_zero_mod_five ?_,square_zero_mod_five ?_⟩)
  all_goals
    rcases square_mod_five x with x0|x1|x4 <;>
      rcases square_mod_five y with y0|y1|y4 <;>
      rcases square_mod_five z with z0|z1|z4 <;> omega

private lemma five_norm_pair {n : ℕ} (x y z : ℤ)
    (he : x^2+y^2+z^2=8*(n:ℤ)+1) (hz : z%4=0) (h : (x^2+y^2)%5=0) :
    IsTriPlusTwoOddSq n := by
  let k := z/4
  have zk : z=4*k := by dsimp [k]; omega
  have eq : 8*n+1=16*k.natAbs^2+(x.natAbs^2+y.natAbs^2) := by
    zify
    simp only [sq_abs]
    rw [zk] at he
    linarith
  have hd : 5 ∣ x.natAbs^2+y.natAbs^2 := by
    zify
    simp only [sq_abs]
    exact Int.dvd_of_emod_eq_zero h
  exact gaussianProduct eq (by decide : Nat.Prime 5) hd (by decide)

private lemma five_complete (n : ℕ) (ht : ¬ IsTri n) (hm : (8*n+1)%5=1 ∨ (8*n+1)%5=4) :
    IsTriPlusTwoOddSq n := by
  have ns := nonsq n ht
  obtain ⟨x,y,z,eq,_,hy,hz⟩ := two_types (8*n+1) (by omega) ns 0 (Or.inl rfl)
  push_cast at eq
  have pos : 0 < y^2+z^2 := by
    by_contra! bad
    have h : y^2+z^2=0 := le_antisymm bad (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have e : 8*n+1=x.natAbs^2 := by
      zify
      rw [sq_abs]
      linarith
    exact ns ⟨x.natAbs,by rw [e,pow_two]⟩
  obtain ⟨b,c,hb,hc,hbc,norm⟩ := normalize_pair_of_four y z hy hz pos
  have e : x^2+b^2+c^2=8*(n:ℤ)+1 := by omega
  rcases five_pair_or_both_zero x b c (by omega) with h|h|⟨hb',hc'⟩
  · exact five_norm_pair x b c e hc h
  · exact five_norm_pair x c b (by omega) hb h
  · exact (hbc.elim (fun k => k hb') (fun k => k hc')).elim

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4ba5ff8d55d6ff16a37a31196bba7e71c10989a/proofs/mo-98278.lean#L1093-L1130 (via LTS Wiki)
private theorem thue_pigeonhole {p : ℕ} (hp_pos : 0 < p) (u : ℤ) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ |x| ≤ (Nat.sqrt (2*p) : ℤ) ∧ |y| ≤ (Nat.sqrt (p/2) : ℤ) ∧
      (p : ℤ) ∣ (x - u * y) := by
  set a := Nat.sqrt (2*p)
  set b := Nat.sqrt (p/2)
  have ha : 2*p < (a+1)*(a+1) := Nat.lt_succ_sqrt _
  have hb : p/2 < (b+1)*(b+1) := Nat.lt_succ_sqrt _
  have hp : p < 2*((b+1)*(b+1)) := by omega
  have hlt : p < (a+1)*(b+1) := by
    have hmul := Nat.mul_lt_mul_of_lt_of_lt ha hp
    by_contra! hh
    have hc := Nat.mul_le_mul hh hh
    nlinarith only [hmul, hc]
  let I := Finset.range (a+1)
  let J := Finset.range (b+1)
  have hcard : p < (I ×ˢ J).card := by
    simpa only [I, J, card_product, card_range] using hlt
  let f : ℕ × ℕ → Fin p := fun q =>
    ⟨(((q.1 : ℤ) - u * (q.2 : ℤ)).emod (p : ℤ)).toNat, by
      have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
      have hnn := Int.emod_nonneg ((q.1 : ℤ) - u * (q.2 : ℤ)) hpz.ne'
      have hlt := Int.emod_lt_of_pos ((q.1 : ℤ) - u * (q.2 : ℤ)) hpz
      exact (Int.toNat_lt hnn).mpr hlt⟩
  have hcard' : (Finset.univ : Finset (Fin p)).card < (I ×ˢ J).card := by simpa using hcard
  obtain ⟨q₁, hq₁, q₂, hq₂, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard' (f := f) fun _ _ => mem_univ _
  simp only [I, J, mem_product, mem_range] at hq₁ hq₂
  refine ⟨(q₁.1 : ℤ) - (q₂.1 : ℤ), (q₁.2 : ℤ) - (q₂.2 : ℤ), ?_, ?_, ?_, ?_⟩
  · by_contra h
    apply hne
    ext <;> omega
  · rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> omega
  · have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
    have hval : (((q₁.1 : ℤ) - u * (q₁.2 : ℤ)) % (p : ℤ)).toNat =
        (((q₂.1 : ℤ) - u * (q₂.2 : ℤ)) % (p : ℤ)).toNat := by
      exact congrArg Fin.val hfeq
    have hn1 := Int.emod_nonneg ((q₁.1 : ℤ) - u * (q₁.2 : ℤ)) hpz.ne'
    have hn2 := Int.emod_nonneg ((q₂.1 : ℤ) - u * (q₂.2 : ℤ)) hpz.ne'
    have hmod : ((q₁.1 : ℤ) - u * (q₁.2 : ℤ)) % (p : ℤ) =
        ((q₂.1 : ℤ) - u * (q₂.2 : ℤ)) % (p : ℤ) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hval
      rwa [Int.toNat_of_nonneg hn1, Int.toNat_of_nonneg hn2] at this
    have hdvd : (p : ℤ) ∣ (((q₁.1 : ℤ) - u * (q₁.2 : ℤ)) - ((q₂.1 : ℤ) - u * (q₂.2 : ℤ))) := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod, sub_self, Int.zero_emod]
    convert hdvd using 1; ring

private lemma sq_three (a : ℤ) : a^2%3 = if a%3=0 then 0 else 1 := by
  have e : a^2%3=(a%3)^2%3 := by simpa only [pow_two] using Int.mul_emod a a 3
  rw [e]
  have lo : 0 ≤ a%3 := by omega
  have hi : a%3 < 3 := by omega
  interval_cases a%3 <;> decide

private lemma divide_norm (p : ℕ) (x y k : ℤ)
    (h : x^2+6*y^2=(p:ℤ)*k) (hk : 0 < k ∧ k < 5) :
    (∃ a b : ℤ, (p:ℤ) = a^2+6*b^2) ∨ (∃ a b : ℤ, (p:ℤ) = 2*a^2+3*b^2) := by
  have sx := squareEight x
  have sy := squareEight y
  have tx := sq_three x
  rcases hk with ⟨lo,hi⟩
  interval_cases k
  · exact Or.inl ⟨x,y,by linarith⟩
  · have e : x=2*(x/2) := by split_ifs at sx <;> omega
    exact Or.inr ⟨x/2,y,by rw [e] at h; linarith⟩
  · have e : x=3*(x/3) := by split_ifs at tx <;> omega
    exact Or.inr ⟨y,x/3,by rw [e] at h; linarith⟩
  · have e : x=2*(x/2) ∧ y=2*(y/2) := by split_ifs at sx sy <;> omega
    exact Or.inl ⟨x/2,y/2,by rw [e.1,e.2] at h; linarith⟩

lemma root_form (p : ℕ) (hodd : p%2 = 1) (splitp : ∃ u : ℤ, (p:ℤ) ∣ u^2 + 6) :
    (∃ a b : ℤ, (p:ℤ) = a^2+6*b^2) ∨ (∃ a b : ℤ, (p:ℤ) = 2*a^2+3*b^2) := by
  obtain ⟨u,hu⟩ := splitp
  obtain ⟨x,y,ne,hx,hy,he⟩ := thue_pigeonhole (p:=p) (by omega) u
  have hd : (p:ℤ) ∣ x^2+6*y^2 := by
    rw [show x^2+6*y^2=(x-u*y)*(x+u*y)+(u^2+6)*y^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_left he _) (dvd_mul_of_dvd_left hu _)
  obtain ⟨k,hk⟩ := hd
  apply divide_norm p x y k hk
  have bound (z : ℤ) (m : ℕ) (hz : |z| ≤ (m.sqrt:ℤ)) : z^2 ≤ (m:ℤ) := by
    have he : (m.sqrt:ℤ)^2 ≤ (m:ℤ) := by exact_mod_cast Nat.sqrt_le' m
    rw [← sq_abs]
    exact le_trans (pow_le_pow_left₀ (abs_nonneg z) hz _) he
  have hh := bound x (2*p) hx
  have hl := bound y (p/2) hy
  push_cast at hh
  have hp : (0:ℤ)<p := by omega
  constructor
  · by_contra! hn
    have bad := mul_nonpos_of_nonneg_of_nonpos hp.le hn
    rcases ne with a|b
    · linarith [sq_pos_of_ne_zero a, sq_nonneg y]
    · linarith [sq_pos_of_ne_zero b, sq_nonneg x]
  · by_contra! hn
    have := mul_le_mul_of_nonneg_left hn hp.le
    omega

private lemma sq_tag (p : ℕ) (u v : ℤ) (hp : p%8=5 ∨ p%8=7)
    (he : (p:ℤ) = u^2+6*v^2 ∨ (p:ℤ) = 2*u^2+3*v^2) :
    u%2=1 ∧ v%2=1 := by
  have hu := squareEight u
  have hv := squareEight v
  split_ifs at hu hv <;> omega

set_option maxHeartbeats 1200000 in
lemma tagged_product (p q : ℕ) (hp : p%8=5 ∨ p%8=7) (hq : q%8=p%8)
    (rp : ∃ u : ℤ, (p:ℤ) ∣ u^2+6) (rq : ∃ u : ℤ, (q:ℤ) ∣ u^2+6) :
    ∃ t w : ℤ, Odd w ∧ (p:ℤ)*q=t^2+24*w^2 := by
  obtain (⟨a,b,ha⟩|⟨a,b,ha⟩) := root_form p (by omega) rp <;>
    obtain (⟨c,d,hc⟩|⟨c,d,hc⟩) := root_form q (by omega) rq
  all_goals
    have sa := squareEight a
    have sb := squareEight b
    have sc := squareEight c
    have sd := squareEight d
  all_goals
    have h1 := sq_tag p a b hp (by first | exact Or.inl ha | exact Or.inr ha)
    have h2 := sq_tag q c d (by omega) (by first | exact Or.inl hc | exact Or.inr hc)
    have e : Odd (a*d) := Odd.mul (Int.odd_iff.mpr h1.1) (Int.odd_iff.mpr h2.2)
    have f : Odd (b*c) := Odd.mul (Int.odd_iff.mpr h1.2) (Int.odd_iff.mpr h2.1)
    obtain ⟨i,hi⟩ := e
    obtain ⟨j,hj⟩ := f
    have hs : (∃ w : ℤ, Odd w ∧ a*d+b*c=2*w) ∨ (∃ w : ℤ, Odd w ∧ a*d-b*c=2*w) := by
      by_cases h : (i+j)%2=0
      · exact Or.inl ⟨i+j+1,Int.odd_iff.mpr (by omega),by omega⟩
      · exact Or.inr ⟨i-j,Int.odd_iff.mpr (by omega),by omega⟩
  · rw [ha,hc]
    rcases hs with ⟨w,hw,he⟩|⟨w,hw,he⟩
    · exact ⟨a*c-6*b*d,w,hw,by linear_combination 6*(a*d+b*c+2*w)*he⟩
    · exact ⟨a*c+6*b*d,w,hw,by linear_combination 6*(a*d-b*c+2*w)*he⟩
  · rw [if_pos h1.1] at sa; rw [if_pos h1.2] at sb; rw [if_pos h2.1] at sc; rw [if_pos h2.2] at sd; omega
  · rw [if_pos h1.1] at sa; rw [if_pos h1.2] at sb; rw [if_pos h2.1] at sc; rw [if_pos h2.2] at sd; omega
  · rw [ha,hc]
    rcases hs with ⟨w,hw,he⟩|⟨w,hw,he⟩
    · exact ⟨2*a*c-3*b*d,w,hw,by linear_combination 6*(a*d+b*c+2*w)*he⟩
    · exact ⟨2*a*c+3*b*d,w,hw,by linear_combination 6*(a*d-b*c+2*w)*he⟩

open scoped NumberTheorySymbols

lemma symbol_six (q : ℕ) (h : q%24 = 5 ∨ q%24 = 7) : J((-6 : ℤ) | q) = 1 := by
  have ho : Odd q := Nat.odd_iff.mpr (by omega)
  have h2 : q%2=1 := by omega
  have hm : (-6:ℤ) = (-1:ℤ)*2*((3:ℕ):ℤ) := by norm_num
  rw [hm, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_two ho,
      jacobiSym.at_neg_one ho, ZMod.χ₄_nat_eq_if_mod_four, ZMod.χ₈_nat_eq_if_mod_eight]
  rcases h with h|h
  · have h4 : q%4=1 := by omega
    have h8 : q%8=5 := by omega
    have ht : J((q:ℤ) | 3) = -1 := by
      rw [jacobiSym.mod_left,show (q:ℤ)%(3:ℕ)=2 by omega]
      norm_num
    rw [← jacobiSym.quadratic_reciprocity_one_mod_four h4 (by decide : Odd (3:ℕ)),ht]
    norm_num [h2,h4,h8]
  · have h4 : q%4=3 := by omega
    have h8 : q%8=7 := by omega
    have ht : J((q:ℤ) | 3) = 1 := by
      rw [jacobiSym.mod_left,show (q:ℤ)%(3:ℕ)=1 by omega]
      norm_num
    rw [jacobiSym.quadratic_reciprocity_three_mod_four (by decide : (3:ℕ)%4=3) h4,ht]
    norm_num [h2,h4,h8]

lemma pass_factors (q : ℕ) (hq : 0 < q) (hs : J((-6:ℤ) | q) = 1)
    (lo : ∀ r ∈ q.primeFactors, r^2 ≤ q → J((-6:ℤ) | r) = 1) :
    ∀ r ∈ q.primeFactors, J((-6:ℤ) | r) = 1 := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hu : q=1
    · simp [hu]
    by_cases hp : q.Prime
    · simpa [hp.primeFactors] using hs
    let p := q.minFac
    have hpr := Nat.minFac_prime hu
    have hd : p ∣ q := Nat.minFac_dvd _
    have hsmp : J((-6:ℤ) | p) = 1 :=
      lo p (Nat.mem_primeFactors.mpr ⟨hpr,hd,hq.ne'⟩) (Nat.minFac_sq_le_self hq hp)
    obtain ⟨t,ht⟩ := hd
    have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at ht; omega)
    have hlt : t < q := by
      calc
        _ = 1*t := by simp
        _ < p*t := Nat.mul_lt_mul_of_pos_right hpr.one_lt ht0
        _ = q := ht.symm
    have : NeZero p := ⟨hpr.ne_zero⟩
    have : NeZero t := ⟨ht0.ne'⟩
    have hst : J((-6:ℤ) | t) = 1 := by
      rwa [ht, jacobiSym.mul_right, hsmp, one_mul] at hs
    intro r hr
    have rp := Nat.prime_of_mem_primeFactors hr
    have rd := Nat.dvd_of_mem_primeFactors hr
    rw [ht] at rd
    rcases rp.dvd_mul.mp rd with dv|dv
    · rwa [(Nat.prime_dvd_prime_iff_eq rp hpr).mp dv]
    · apply ih t hlt ht0 hst _ r (Nat.mem_primeFactors.mpr ⟨rp,dv,ht0.ne'⟩)
      intro s sm smq
      have sd := Nat.dvd_of_mem_primeFactors sm
      exact lo s (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors sm,by
        rw [ht]; exact dvd_mul_of_dvd_right sd _,hq.ne'⟩) (smq.trans hlt.le)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/100f8cf567d4d73f900fb2d6f4a952346d30f52a/reductions/OeisA191004.conjecture_3.R1.lean#L22-L63 (via LTS Wiki)
private theorem lift_square {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a : ℤ)
    (ha : (a : ZMod p) ≠ 0) (hs : IsSquare (a : ZMod p)) (e : ℕ) :
    IsSquare (a : ZMod (p^e)) := by
  have hbase : ∃ r : ℤ, (p : ℤ) ∣ a-r^2 := by
    obtain ⟨b,hb⟩ := (isSquare_iff_exists_sq _).mp hs
    refine ⟨b.valMinAbs, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
    simp [hb]
  have lift (k : ℕ) : ∃ r : ℤ, (p : ℤ)^(k+1) ∣ a-r^2 := by
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      obtain ⟨r,w,hw⟩ := ih
      let P : ℤ := (p:ℤ)^(k+1)
      have hpP : (p:ℤ) ∣ P := dvd_pow_self _ (by omega)
      have hPr : P ∣ a-r^2 := ⟨w,hw⟩
      have hr : (r : ZMod p) ≠ 0 := by
        have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hpP.trans hPr)
        intro hzero
        simp [hzero, ha] at hh
      have h2 : (2 : ZMod p) ≠ 0 := by
        change ((2:ℕ) : ZMod p) ≠ 0
        intro hz
        exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp hz))
      let d : ℤ := ((w : ZMod p) / (2*r)).valMinAbs
      have hd : (p:ℤ) ∣ w - 2*r*d := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, d, ZMod.coe_valMinAbs]
        rw [mul_div_cancel₀ _ (mul_ne_zero h2 hr), sub_self]
      obtain ⟨j,hj⟩ := hd
      obtain ⟨l, hl⟩ := hpP
      refine ⟨r+P*d, j-l*d^2, ?_⟩
      change a-(r+P*d)^2 = P*p*(j-l*d^2)
      change a-r^2=P*w at hw
      linear_combination hw + P * hj - P*d^2*hl
  rcases e with _ | e
  · rw [pow_zero]
    exact ⟨1, Subsingleton.elim _ _⟩
  · obtain ⟨r,hr⟩ := lift e
    refine (isSquare_iff_exists_sq _).2 ⟨(r:ZMod _), ?_⟩
    apply sub_eq_zero.mp
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (a-r^2) (p^(e+1))).mpr (by exact_mod_cast hr)
    simpa only [Int.cast_sub, Int.cast_pow] using hh

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/100f8cf567d4d73f900fb2d6f4a952346d30f52a/reductions/OeisA191004.conjecture_3.R1.lean#L67-L92 (via LTS Wiki)
theorem of_symbols {N : ℕ} (ho : Odd N)
    (h : ∀ p ∈ N.primeFactors, jacobiSym (-6) p = 1) : IsSquare ((-6:ℤ) : ZMod N) := by
  classical
  have hn (p : ℕ) (hm : p ∈ N.primeFactors) : ((-6:ℤ) : ZMod p) ≠ 0 := by
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hm⟩
    have e := h p hm
    rw [← jacobiSym.legendreSym.to_jacobiSym] at e
    intro he
    have : legendreSym p (-6) = 0 := (legendreSym.eq_zero_iff p (-6)).mpr he
    omega
  let F := ZMod.equivPi N ho.pos.ne'
  have localSq (p : N.primeFactors) : IsSquare ((-6:ℤ) : ZMod (p.val^(N.factorization p.val))) := by
    have : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    have hz := ZMod.isSquare_of_jacobiSym_eq_one (h p.val p.property)
    exact lift_square
      (ho.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors p.property)) (-6:ℤ)
      (hn p.val p.property) hz (N.factorization p.val)
  choose r hr using fun p => (isSquare_iff_exists_sq _).1 (localSq p)
  refine (isSquare_iff_exists_sq _).2 ⟨F.symm r, F.injective ?_⟩
  rw [map_intCast, map_pow, RingEquiv.apply_symm_apply]
  funext p
  exact hr p

lemma find_six (q : ℕ) (h : q%24 = 5 ∨ q%24 = 7)
    (lo : ∀ r ∈ q.primeFactors, r^2 ≤ q → jacobiSym (-6) r = 1) :
    ∃ u : ℤ, (q:ℤ) ∣ u^2+6 := by
  have h0 : 0 < q := by omega
  have : NeZero q := ⟨h0.ne'⟩
  obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp
    (of_symbols (Nat.odd_iff.mpr (by omega : q%2=1))
      (pass_factors q h0 (symbol_six q h) lo))
  refine ⟨x.valMinAbs,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  rw [Int.cast_add,Int.cast_pow,ZMod.coe_valMinAbs,←hx]
  push_cast
  ring

lemma pair_six (m b p q : ℕ) (he : m=2*b^2+p*q)
    (hv : p*q%24=1) (hp : p.Prime) (hp' : p%24=5 ∨ p%24=7)
    (lo : ∀ r ∈ q.primeFactors, r^2 ≤ q → jacobiSym (-6) r = 1) :
    ∃ t b w : ℤ, Odd w ∧ (m:ℤ)=t^2+2*b^2+24*w^2 := by
  have hq : q%24=p%24 := by
    rw [Nat.mul_mod] at hv
    rcases hp' with e|e <;> rw [e] at hv ⊢ <;> omega
  have rp := find_six p hp' (by
    intro r hr _
    rw [hp.primeFactors,Finset.mem_singleton] at hr
    rw [hr]
    exact symbol_six p hp')
  have rq := find_six q (by omega) lo
  obtain ⟨x,z,hz,ex⟩ := tagged_product p q (by omega) (by omega) rp rq
  refine ⟨x,b,z,hz,?_⟩
  rw [he]
  push_cast
  linarith only [ex]

lemma mixed_tags (p q : ℕ) (hp : p%8=5) (hq : q%8=7)
    (rp : ∃ u : ℤ, (p:ℤ) ∣ u^2+6) (rq : ∃ u : ℤ, (q:ℤ) ∣ u^2+6) :
    ∃ t w : ℤ, Odd w ∧ 3*(p:ℤ)*q=t^2+24*w^2 := by
  obtain ⟨a,b,ha⟩ : ∃ a b : ℤ, (p:ℤ)=2*a^2+3*b^2 := by
    rcases root_form p (by omega) rp with ⟨a,b,e⟩|hh
    · have sa := squareEight a
      have sb := squareEight b
      split_ifs at sa sb <;> omega
    · exact hh
  obtain ⟨c,d,hc⟩ : ∃ c d : ℤ, (q:ℤ)=c^2+6*d^2 := by
    rcases root_form q (by omega) rq with hh|⟨c,d,e⟩
    · exact hh
    · have sc := squareEight c
      have sd := squareEight d
      split_ifs at sc sd <;> omega
  obtain ⟨oa,ob⟩ := sq_tag p a b (.inl hp) (.inr ha)
  obtain ⟨oc,od⟩ := sq_tag q c d (.inr hq) (.inl hc)
  obtain ⟨i,hi⟩ := Odd.mul (Int.odd_iff.mpr oa) (Int.odd_iff.mpr oc)
  obtain ⟨j,hj⟩ := Odd.mul (Int.odd_iff.mpr ob) (Int.odd_iff.mpr od)
  rw [ha,hc]
  by_cases h : (i+j)%2=1
  · have he : a*c+3*b*d=2*(i+3*j+2) := by linarith only [hi,hj]
    exact ⟨3*(b*c-2*a*d),i+3*j+2,Int.odd_iff.mpr (by omega),by
      linear_combination 6*(a*c+3*b*d+2*(i+3*j+2))*he⟩
  · have he : a*c-3*b*d=2*(i-3*j-1) := by linarith only [hi,hj]
    exact ⟨3*(b*c+2*a*d),i-3*j-1,Int.odd_iff.mpr (by omega),by
      linear_combination 6*(a*c-3*b*d+2*(i-3*j-1))*he⟩

lemma pair_mixed (m b p q : ℕ) (he : m=2*b^2+3*p*q)
    (hv : p*q%24=11) (hp : p.Prime) (hp' : p%24=5 ∨ p%24=7)
    (lo : ∀ r ∈ q.primeFactors, r^2 ≤ q → jacobiSym (-6) r = 1) :
    ∃ t b w : ℤ, Odd w ∧ (m:ℤ)=t^2+2*b^2+24*w^2 := by
  have hq : (p%24=5 ∧ q%24=7) ∨ (p%24=7 ∧ q%24=5) := by
    rw [Nat.mul_mod] at hv
    rcases hp' with e|e <;> rw [e] at hv <;> omega
  have rp := find_six p hp' (by
    intro r hr _
    rw [hp.primeFactors,Finset.mem_singleton] at hr
    rw [hr]
    exact symbol_six p hp')
  have rq := find_six q (by omega) lo
  have ex : ∃ t w : ℤ, Odd w ∧ 3*(p:ℤ)*q=t^2+24*w^2 := by
    rcases hq with h|h
    · exact mixed_tags p q (by omega) (by omega) rp rq
    · rw [mul_right_comm]
      exact mixed_tags q p (by omega) (by omega) rq rp
  obtain ⟨x,z,hz,e⟩ := ex
  refine ⟨x,b,z,hz,?_⟩
  rw [he]
  push_cast
  linarith only [e]

private lemma three_split (x y z m : ℤ) (hz : Odd z)
    (h : x^2+8*y^2+8*z^2=3*m) (dz : z%3=0) :
    ∃ t b w : ℤ, Odd w ∧ m=t^2+2*b^2+24*w^2 := by
  have sx := sq_three x
  have sy := sq_three y
  have sz := sq_three z
  rw [if_pos dz] at sz
  have sign : ∃ v : ℤ, v^2=y^2 ∧ 3 ∣ x-2*v := by
    by_cases e : 3 ∣ x-2*y
    · exact ⟨y,rfl,e⟩
    refine ⟨-y,neg_sq y,?_⟩
    have ya : y%3=0 ∨ y%3=1 ∨ y%3=2 := by omega
    rcases ya with y0|y1|y2 <;> split_ifs at sx sy <;> omega
  obtain ⟨v,hv,u,hu⟩ := sign
  obtain ⟨w,hw⟩ := Int.dvd_of_emod_eq_zero dz
  refine ⟨u+2*v,u,w,?_,?_⟩
  · rw [Int.odd_iff] at hz ⊢
    omega
  · rw [← hv,show x=3*u+2*v by omega,hw] at h
    linarith only [h]

private lemma from_three (n : ℕ) (t b w : ℤ) (hw : Odd w)
    (hn : 8*(n:ℤ)+1=3*(t^2+2*b^2+24*w^2)) :
    IsTriPlusTwoOddSq n := by
  have et := squareEight t
  have eb := squareEight b
  have par : t%2=1 ∧ b%2=1 := by split_ifs at et eb <;> omega
  have bs : ∃ d : ℤ, d^2=b^2 ∧ (t-d)%4=2 := by
    by_cases e : (t-b)%4=2
    · exact ⟨b,rfl,e⟩
    exact ⟨-b,neg_sq b,by omega⟩
  obtain ⟨d,hd,modd⟩ := bs
  let A := (t-d+6*w)/4
  let B := (t-d-6*w)/4
  rw [Int.odd_iff] at hw
  have ha : t-d+6*w=4*A := by dsimp [A]; omega
  have hb : t-d-6*w=4*B := by dsimp [B]; omega
  apply triPlusTwoOddSq_of_squares (X:=t+2*d) (Y:=A) (Z:=B)
  · rw [Int.odd_iff]; omega
  · rw [Int.odd_iff]; omega
  · rw [hn,← hd]
    have h1 := congrArg (fun q : ℤ => q^2) ha
    have h2 := congrArg (fun q : ℤ => q^2) hb
    linear_combination h1+h2

lemma ternary_equiv (n m : ℕ) (h : 8*n+1=3*m) :
    IsTriPlusTwoOddSq n ↔ ∃ t b w : ℤ, Odd w ∧ (m:ℤ)=t^2+2*b^2+24*w^2 := by
  have e : 8*(n:ℤ)+1=3*(m:ℤ) := by exact_mod_cast h
  constructor
  · rintro ⟨k,i,j,eq⟩
    have ev := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)
    have e' : (2*k+1)^2+8*(2*i+1)^2+8*(2*j+1)^2=3*m := by
      rw [← h,eq]
      nlinarith only [ev]
    have v : (2*(k:ℤ)+1)^2+8*(2*(i:ℤ)+1)^2+8*(2*(j:ℤ)+1)^2=3*(m:ℤ) := by
      exact_mod_cast e'
    have hi : Odd (2*(i:ℤ)+1) := ⟨i,rfl⟩
    have hj : Odd (2*(j:ℤ)+1) := ⟨j,rfl⟩
    by_cases d : (2*(j:ℤ)+1)%3=0
    · exact three_split _ (2*(i:ℤ)+1) _ _ hj v d
    have e1 := sq_three (2*(k:ℤ)+1)
    have e2 := sq_three (2*(i:ℤ)+1)
    have e3 := sq_three (2*(j:ℤ)+1)
    rw [if_neg d] at e3
    exact three_split (2*(k:ℤ)+1) (2*(j:ℤ)+1) _ _ hi (by linarith only [v])
      (by split_ifs at e1 e2 <;> omega)
  · rintro ⟨t,b,w,ho,hm⟩
    exact from_three n t b w ho (by rw [e,hm])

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

private lemma unpack (s u v : List ℕ) (M : ℕ)
    (h : let A := s.foldl (fun w k => w ||| (1 <<< (k*(k+1)/2+2))) (0 : ℕ)
         let B := u.foldl (fun w i => w ||| (A <<< (4*i*i+3*i)) |||
             (A <<< (4*i*i+5*i+1))) (0 : ℕ)
         let C := v.foldl (fun w j => w ||| (B <<< (6*j*(j+1)))) (0 : ℕ)
         (C ||| 1 ||| 2^1 ||| 2^7 ||| 2^11 ||| 2^26 ||| 2^28) % 2^M = 2^M-1)
    (d : ℕ) (hi : d < M) (hn : 6*d+1 ∉ known) (ht : ¬ IsTri (6*d+1)) :
    IsTriPlusTwoOddSq (6*d+1) := by
  have bad : d ≠ 0 ∧ d ≠ 1 ∧ d ≠ 7 ∧ d ≠ 11 ∧ d ≠ 26 ∧ d ≠ 28 := by
    have h0 : d ≠ 0 := by rintro rfl; exact ht ⟨1,rfl⟩
    simp only [known, Finset.mem_insert, Finset.mem_singleton] at hn
    omega
  let A := s.foldl (fun w k => w ||| (1 <<< (k*(k+1)/2+2))) (0 : ℕ)
  let B := u.foldl (fun w i => w ||| (A <<< (4*i*i+3*i)) |||
      (A <<< (4*i*i+5*i+1))) (0 : ℕ)
  let C := v.foldl (fun w j => w ||| (B <<< (6*j*(j+1)))) (0 : ℕ)
  have e := congrArg (fun w : ℕ => w.testBit d) h
  change Nat.testBit ((C ||| 2^0 ||| 2^1 ||| 2^7 ||| 2^11 ||| 2^26 ||| 2^28) % 2^M) d =
    Nat.testBit (2^M-1) d at e
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow,
    Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and, Bool.or_eq_true,
    decide_eq_true_eq] at e
  have ec : C.testBit d = true := by rcases e with (((((e|e)|e)|e)|e)|e)|e <;> first | exact e | omega
  obtain ⟨a,j,_,eb,ed⟩ := one_shift v (fun j => 6*j*(j+1)) B d ec
  have step (xs : List ℕ) (b : ℕ)
      (hh : (xs.foldl (fun w i => w ||| (A <<< (4*i*i+3*i)) |||
          (A <<< (4*i*i+5*i+1))) b).testBit a = true) :
      b.testBit a = true ∨ ∃ r i : ℕ, A.testBit r = true ∧
        (a = r + (4*i*i+3*i) ∨ a = r + (4*i*i+5*i+1)) := by
    induction xs generalizing b with
    | nil => exact Or.inl hh
    | cons i xs ih =>
      rcases ih _ hh with hh'|w
      · rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
            Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true,
            decide_eq_true_eq, decide_eq_true_eq] at hh'
        rcases hh' with (e0|⟨l,r⟩)|⟨l,r⟩
        · exact Or.inl e0
        · exact Or.inr ⟨_,i,r,Or.inl (by omega)⟩
        · exact Or.inr ⟨_,i,r,Or.inr (by omega)⟩
      · exact Or.inr w
  obtain ⟨r,i,ea,er⟩ := (step u 0 eb).resolve_left (by simp)
  obtain ⟨t,k,_,et,ek⟩ := one_shift s (fun k => k*(k+1)/2+2) 1 r ea
  change Nat.testBit (2^0) t = true at et
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at et
  have h2 := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)
  apply (ternary_equiv _ (16*d+3) (by omega)).mpr
  rcases er with h|h
  · refine ⟨8*(i:ℤ)+3,2*(k:ℤ)+1,2*(j:ℤ)+1,⟨j,rfl⟩,?_⟩
    exact_mod_cast (show 16*d+3=(8*i+3)^2+2*(2*k+1)^2+24*(2*j+1)^2 by
      nlinarith only [et,ed,ek,h,h2])
  · refine ⟨8*(i:ℤ)+5,2*(k:ℤ)+1,2*(j:ℤ)+1,⟨j,rfl⟩,?_⟩
    exact_mod_cast (show 16*d+3=(8*i+5)^2+2*(2*k+1)^2+24*(2*j+1)^2 by
      nlinarith only [et,ed,ek,h,h2])

set_option maxRecDepth 19000 in
set_option maxHeartbeats 9000000 in
lemma finite_ternary (d : ℕ) (hd : d < 16777216) (hn : 6*d+1 ∉ known) (ht : ¬ IsTri (6*d+1)) :
    IsTriPlusTwoOddSq (6*d+1) :=
  unpack (List.range 1200) (List.range 950) (List.range 1600) 16777216 (by decide +kernel) d hd hn ht

def H1 : Prop :=
  ∀ d : ℕ, 16777216 ≤ d → Squarefree (48*d+9) →
  (48*d+9)%5 ≠ 1 → (48*d+9)%5 ≠ 4 →
  (∀ k a b p : ℕ, 48*d+9=16*k^2+(a^2+b^2) → p.Prime → p ∣ a^2+b^2 → p%8≠5) →
  ∃ S : Finset (ℕ × ℕ), S.Nonempty ∧ (∀ p q : ℕ, (p,q) ∈ S ↔
      p.Prime ∧ (p%24=5 ∨ p%24=7) ∧
      (∃ b : ℕ, (16*d+3 = 2*b^2+p*q ∧ p*q%24 = 1) ∨
                (16*d+3 = 2*b^2+3*p*q ∧ p*q%24 = 11)) ∧
      ∀ r ∈ q.primeFactors, r^3 ≤ q → jacobiSym (-6) r = 1)

def H2 : Prop :=
  ∀ d : ℕ, 16777216 ≤ d → Squarefree (48*d+9) →
  (48*d+9)%5 ≠ 1 → (48*d+9)%5 ≠ 4 →
  (∀ k a b p : ℕ, 48*d+9=16*k^2+(a^2+b^2) → p.Prime → p ∣ a^2+b^2 → p%8≠5) →
  ∀ S : Finset (ℕ × ℕ), S.Nonempty → (∀ p q : ℕ, (p,q) ∈ S ↔
      p.Prime ∧ (p%24=5 ∨ p%24=7) ∧
      (∃ b : ℕ, (16*d+3 = 2*b^2+p*q ∧ p*q%24 = 1) ∨
                (16*d+3 = 2*b^2+3*p*q ∧ p*q%24 = 11)) ∧
      ∀ r ∈ q.primeFactors, r^3 ≤ q → jacobiSym (-6) r = 1) →
    (∑ x ∈ S, (x.2.primeFactors.filter fun r => x.2 < r^3 ∧ r^2 ≤ x.2 ∧
      jacobiSym (-6) r ≠ 1).card) < S.card

theorem main : H1 → H2 → OMA.R_oeis_a282058_R1_H1_R1.H2 := by
  intro h₁ h₂ n ho h3 _ ht hknown
  have hodd := Nat.odd_iff.mp ho
  let d := n/6
  have hd : n=6*d+1 := by dsimp [d]; omega
  by_cases low : d<16777216
  · rw [hd] at ht hknown ⊢
    exact finite_ternary d low hknown ht
  have high := Nat.le_of_not_lt low
  have hd' : 8*n+1 = 48*d+9 := by omega
  by_contra no
  have hs : Squarefree (48*d+9) := by
    rw [← hd']
    by_contra bad
    exact no (nonsquarefree n bad ht)
  have ha : (48*d+9)%5 ≠ 1 := fun h => no (five_complete n ht (by omega))
  have hb : (48*d+9)%5 ≠ 4 := fun h => no (five_complete n ht (by omega))
  have hg : ∀ k a b p : ℕ, 48*d+9=16*k^2+(a^2+b^2) → p.Prime → p ∣ a^2+b^2 → p%8≠5 :=
    fun _ _ _ _ e hp hv h5 => no (gaussianProduct (hd'.trans e) hp hv h5)
  obtain ⟨S,hS,hpair⟩ := h₁ d high hs ha hb hg
  have hdensity := h₂ d high hs ha hb hg S hS hpair
  let hits := fun x : ℕ × ℕ => (x.2.primeFactors.filter fun r => x.2 < r^3 ∧ r^2 ≤ x.2 ∧
      jacobiSym (-6) r ≠ 1).card
  have cover : ∀ x ∈ S, 1 ≤ hits x := by
    rintro ⟨p,q⟩ hx
    obtain ⟨hp,hp',⟨b,hb⟩,small⟩ := (hpair p q).mp hx
    have obstruction : ¬ (∀ r ∈ q.primeFactors, r^2 ≤ q → jacobiSym (-6) r = 1) := by
      intro all
      apply no
      apply (ternary_equiv n (16*d+3) (by omega)).mpr
      rcases hb with ⟨eq,hv⟩|⟨eq,hv⟩
      · exact pair_six _ b p q eq hv hp hp' all
      · exact pair_mixed _ b p q eq hv hp hp' all
    push Not at obstruction
    obtain ⟨r,hr,hr2,hbad⟩ := obstruction
    have hr3 : q < r^3 := lt_of_not_ge fun h => hbad (small r hr h)
    exact Finset.card_pos.mpr ⟨r,Finset.mem_filter.mpr ⟨hr,hr3,hr2,hbad⟩⟩
  have e : S.card ≤ ∑ x ∈ S, hits x := by
    simpa using (Finset.sum_le_sum (f:=fun _ => (1:ℕ)) (g:=hits) cover)
  exact hdensity.not_ge e

end OMA.R_oeis_a282058_R1_H1_R1_H2_R1
