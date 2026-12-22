import OMAStatements.S_mo_300948
import Mathlib

-- Problem: Periodic algebras from periodic simple modules
-- Upstream: formal-conjectures statements/mo-300948.lean:0 (declaration OMA.S_mo_300948.main)
-- Credit: @qadmium (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-
Counterexample: K = F_2(t), L = K(s) with s^2 = t, A = L[x]/(x^2).
The only simple module xA is periodic of period one, so End(W) = A.
Over the enveloping algebra R of A put sg = s.1 + 1.s and xi = x.1 + 1.x.
The syzygies of A are K_n = {v in R^(n+1) | v_0 in (sg, xi), sg v_(i+1) + xi v_i = 0}.
The element sg kills A but does not kill K_n, so A is not periodic.
-/

namespace OMA.Mo300948

open OMA.S_mo_300948
open scoped TensorProduct

section Covers

variable {R : Type} [Ring R]

/-- Kernels of projective covers of isomorphic modules are isomorphic. -/
theorem ker_unique {P X P' X' : ModuleCat.{0} R} {f : P →ₗ[R] X} {f' : P' →ₗ[R] X'}
    (hf : covers P X f) (hf' : covers P' X' f') (e : X ≃ₗ[R] X') :
    Nonempty (LinearMap.ker f ≃ₗ[R] LinearMap.ker f') := by
  obtain ⟨-, hP, hfs, hfU⟩ := hf
  obtain ⟨-, hP', hfs', hfU'⟩ := hf'
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f' (e.toLinearMap ∘ₗ f) hfs'
  have hg' : ∀ p, f' (g p) = e (f p) := fun p => LinearMap.congr_fun hg p
  have hgs : Function.Surjective g := by
    rw [← LinearMap.range_eq_top]
    apply hfU'
    rw [eq_top_iff]
    rintro y -
    obtain ⟨p, hp⟩ := hfs (e.symm y)
    exact ⟨g p, ⟨p, rfl⟩, by rw [hg', hp, e.apply_symm_apply]⟩
  obtain ⟨h, hh⟩ := Module.projective_lifting_property g LinearMap.id hgs
  have hh' : ∀ p, g (h p) = p := fun p => LinearMap.congr_fun hh p
  have hhs : Function.Surjective h := by
    rw [← LinearMap.range_eq_top]
    apply hfU
    rw [eq_top_iff]
    rintro y -
    obtain ⟨p, hp⟩ := hfs' (e y)
    refine ⟨h p, ⟨p, rfl⟩, e.injective ?_⟩
    rw [← hg', hh', hp]
  have hgi : Function.Injective g := by
    intro a b hab
    obtain ⟨a, rfl⟩ := hhs a
    obtain ⟨b, rfl⟩ := hhs b
    rw [hh', hh'] at hab
    rw [hab]
  let G : P ≃ₗ[R] P' := LinearEquiv.ofBijective g ⟨hgi, hgs⟩
  refine ⟨G.ofSubmodules _ _ ?_⟩
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' : f p = 0 := hp
    change f' (g p) = 0
    rw [hg', hp', map_zero]
  · intro hy
    obtain ⟨p, rfl⟩ := hgs y
    have hy' : f' (g p) = 0 := hy
    refine ⟨p, ?_, rfl⟩
    change f p = 0
    apply e.injective
    rw [← hg', hy', map_zero]

end Covers

section Abstract

variable {R : Type} [Ring R]

/-- Two central square-zero elements with contracting operators, in characteristic two. -/
structure Dat (sg xi : R) (th ph : R →+ R) : Prop where
  csg : ∀ r, r * sg = sg * r
  cxi : ∀ r, r * xi = xi * r
  sg2 : sg * sg = 0
  xi2 : xi * xi = 0
  two : ∀ r : R, r + r = 0
  hth : ∀ r, th (sg * r) = sg * th r + r
  hthxi : ∀ r, th (xi * r) = xi * th r
  hph : ∀ r, ph (xi * r) = xi * ph r + r
  ne : (1 : R) ≠ 0

variable {sg xi : R} {th ph : R →+ R}

theorem Dat.eq_of_add (D : Dat sg xi th ph) {a b : R} (h : a + b = 0) : a = b := by
  have h2 := D.two b
  have : a + b = b + b := by rw [h, h2]
  exact add_right_cancel this

theorem Dat.ann_sg (D : Dat sg xi th ph) {r : R} (h : sg * r = 0) : r = sg * th r := by
  have h1 := D.hth r
  rw [h, map_zero] at h1
  exact (D.eq_of_add h1.symm).symm

theorem Dat.ann_xi (D : Dat sg xi th ph) {r : R} (h : xi * r = 0) : r = xi * ph r := by
  have h1 := D.hph r
  rw [h, map_zero] at h1
  exact (D.eq_of_add h1.symm).symm

theorem Dat.ann_sgxi (D : Dat sg xi th ph) {r : R} (h : sg * (xi * r) = 0) :
    ∃ a b, r = sg * a + xi * b := by
  have h1 := D.ann_sg h
  have h2 : xi * (r + sg * th r) = 0 := by
    have h3 : xi * (sg * th r) = sg * (xi * th r) := by
      rw [← mul_assoc, ← D.cxi sg, mul_assoc]
    rw [mul_add, h3, ← D.hthxi]
    nth_rw 1 [h1]
    exact D.two _
  have h4 := D.ann_xi h2
  refine ⟨th r, ph (r + sg * th r), ?_⟩
  rw [← h4, add_comm r, ← add_assoc, D.two, zero_add]

theorem Dat.sgxi_ne (D : Dat sg xi th ph) : sg * xi ≠ 0 := by
  intro h
  have h1 : xi * sg = 0 := by rw [← D.cxi sg, h]
  obtain h2 := D.ann_sg h
  have h3 : th xi = xi * th 1 := by
    have := D.hthxi 1
    rwa [mul_one] at this
  have h4 : xi = 0 := by
    rw [h2, h3, ← mul_assoc, h, zero_mul]
  have h5 := D.hph 1
  rw [h4, zero_mul, zero_mul, map_zero, zero_add] at h5
  exact D.ne h5.symm

/-- The syzygies. -/
def Syz (D : Dat sg xi th ph) (n : ℕ) : Submodule R (Fin (n + 1) → R) where
  carrier := {v | (∃ a b, v 0 = sg * a + xi * b) ∧
    ∀ i : Fin n, sg * v i.succ + xi * v i.castSucc = 0}
  zero_mem' := ⟨⟨0, 0, by simp⟩, fun i => by simp⟩
  add_mem' := by
    rintro v w ⟨⟨a, b, h⟩, h'⟩ ⟨⟨c, d, k⟩, k'⟩
    refine ⟨⟨a + c, b + d, ?_⟩, fun i => ?_⟩
    · rw [Pi.add_apply, h, k, mul_add, mul_add]; abel
    · have := congrArg₂ (· + ·) (h' i) (k' i)
      simp only [add_zero] at this
      rw [← this, Pi.add_apply, Pi.add_apply, mul_add, mul_add]; abel
  smul_mem' := by
    rintro r v ⟨⟨a, b, h⟩, h'⟩
    refine ⟨⟨r * a, r * b, ?_⟩, fun i => ?_⟩
    · rw [Pi.smul_apply, h, smul_eq_mul, mul_add, ← mul_assoc, ← mul_assoc, D.csg, D.cxi,
        mul_assoc, mul_assoc]
    · have := congrArg (r * ·) (h' i)
      simp only [mul_zero] at this
      rw [← this, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_add,
        ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, D.csg, D.cxi]

theorem mem_Syz (D : Dat sg xi th ph) (n : ℕ) (v : Fin (n + 1) → R) :
    v ∈ Syz D n ↔ (∃ a b, v 0 = sg * a + xi * b) ∧
      ∀ i : Fin n, sg * v i.succ + xi * v i.castSucc = 0 := Iff.rfl

/-- The differential of the resolution. -/
def dif (D : Dat sg xi th ph) (n : ℕ) : (Fin (n + 1) → R) →ₗ[R] (Fin n → R) where
  toFun w := fun i => sg * w i.succ + xi * w i.castSucc
  map_add' v w := by
    funext i
    simp only [Pi.add_apply, mul_add]; abel
  map_smul' r v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, D.csg, D.cxi]

theorem dif_apply (D : Dat sg xi th ph) (n : ℕ) (w : Fin (n + 1) → R) (i : Fin n) :
    dif D n w i = sg * w i.succ + xi * w i.castSucc := rfl

theorem dif_mem (D : Dat sg xi th ph) (n : ℕ) (w : Fin (n + 2) → R) :
    dif D (n + 1) w ∈ Syz D n := by
  refine ⟨⟨_, _, rfl⟩, fun i => ?_⟩
  rw [dif_apply, dif_apply, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← mul_assoc, D.sg2, D.xi2, zero_mul, zero_mul, zero_add, add_zero, ← D.cxi sg,
    Fin.succ_castSucc]
  exact D.two _

theorem exact (D : Dat sg xi th ph) (n : ℕ) : ∀ v ∈ Syz D n, ∃ w, dif D (n + 1) w = v := by
  induction n with
  | zero =>
    rintro v ⟨⟨a, b, h⟩, -⟩
    refine ⟨![b, a], ?_⟩
    funext i
    fin_cases i
    simpa [dif_apply] using h.symm
  | succ n ih =>
    rintro v ⟨h, h'⟩
    obtain ⟨w, hw⟩ := ih (fun i => v i.castSucc) ⟨h, fun i => by
      have := h' i.castSucc
      rwa [Fin.succ_castSucc] at this⟩
    have hw' : ∀ i : Fin (n + 1), sg * w i.succ + xi * w i.castSucc = v i.castSucc :=
      fun i => congrFun hw i
    have h1 := h' (Fin.last n)
    rw [← hw', mul_add, ← mul_assoc xi xi, D.xi2, zero_mul, add_zero, ← mul_assoc,
      ← D.cxi sg, mul_assoc, ← mul_add] at h1
    have h2 := D.ann_sg h1
    set c := th (v (Fin.last n).succ + xi * w (Fin.last n).succ) with hc
    refine ⟨Fin.snoc w c, ?_⟩
    funext i
    rw [dif_apply]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, ← h2, Fin.succ_last, add_assoc,
        D.two, add_zero]
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, hw']

theorem ker_dif (D : Dat sg xi th ph) (n : ℕ) : LinearMap.ker (dif D (n + 1)) = Syz D (n + 1) := by
  ext v
  rw [LinearMap.mem_ker, mem_Syz]
  constructor
  · intro h
    have h' : ∀ i : Fin (n + 1), sg * v i.succ + xi * v i.castSucc = 0 := fun i => congrFun h i
    refine ⟨D.ann_sgxi ?_, h'⟩
    have h1 := congrArg (sg * ·) (h' 0)
    simp only [mul_add, mul_zero] at h1
    rwa [← mul_assoc, D.sg2, zero_mul, zero_add, Fin.castSucc_zero] at h1
  · rintro ⟨-, h⟩
    funext i
    exact h i

/-- Submodules that generate modulo (sg, xi) are everything. -/
theorem nak (D : Dat sg xi th ph) {m : ℕ} (U : Submodule R (Fin m → R))
    (h : ∀ p : Fin m → R, ∃ u ∈ U, ∃ a b : Fin m → R, p = u + sg • a + xi • b) : U = ⊤ := by
  rw [eq_top_iff]
  have cs : ∀ (r : R) (v : Fin m → R), r • sg • v = sg • r • v := fun r v => by
    rw [smul_smul, smul_smul, D.csg]
  have cx : ∀ (r : R) (v : Fin m → R), r • xi • v = xi • r • v := fun r v => by
    rw [smul_smul, smul_smul, D.cxi]
  have ss : ∀ v : Fin m → R, sg • sg • v = 0 := fun v => by rw [smul_smul, D.sg2, zero_smul]
  have xx : ∀ v : Fin m → R, xi • xi • v = 0 := fun v => by rw [smul_smul, D.xi2, zero_smul]
  have h1 : ∀ p : Fin m → R, sg • xi • p ∈ U := by
    intro p
    obtain ⟨u, hu, a, b, rfl⟩ := h p
    rw [smul_add, smul_add, smul_add, smul_add, xx, smul_zero, add_zero, cs xi, ss, add_zero]
    exact U.smul_mem _ (U.smul_mem _ hu)
  have h2 : ∀ p : Fin m → R, sg • p ∈ U := by
    intro p
    obtain ⟨u, hu, a, b, rfl⟩ := h p
    rw [smul_add, smul_add, ss, add_zero]
    exact U.add_mem (U.smul_mem _ hu) (h1 _)
  have h3 : ∀ p : Fin m → R, xi • p ∈ U := by
    intro p
    obtain ⟨u, hu, a, b, rfl⟩ := h p
    rw [smul_add, smul_add, xx, add_zero, cs]
    exact U.add_mem (U.smul_mem _ hu) (h1 _)
  rintro p -
  obtain ⟨u, hu, a, b, rfl⟩ := h p
  exact U.add_mem (U.add_mem hu (h2 _)) (h3 _)

/-- The next step of the resolution. -/
theorem covers_dif (D : Dat sg xi th ph) (n : ℕ) :
    covers (ModuleCat.of R (Fin (n + 2) → R)) (ModuleCat.of R (Syz D n))
      ((dif D (n + 1)).codRestrict (Syz D n) (dif_mem D n)) := by
  refine ⟨inferInstanceAs (Module.Finite R (Fin (n + 2) → R)),
    inferInstanceAs (Module.Projective R (Fin (n + 2) → R)), ?_, ?_⟩
  · rintro ⟨v, hv⟩
    obtain ⟨w, hw⟩ := exact D n v hv
    exact ⟨w, Subtype.ext hw⟩
  · intro U hU
    refine nak D (m := n + 2) U fun p => ?_
    have h1 : ((dif D (n + 1)).codRestrict (Syz D n) (dif_mem D n)) p ∈
        U.map ((dif D (n + 1)).codRestrict (Syz D n) (dif_mem D n)) := by
      rw [hU]; trivial
    obtain ⟨u, hu, hup⟩ := h1
    have h2 : dif D (n + 1) u = dif D (n + 1) p := congrArg Subtype.val hup
    have h3 : p - u ∈ LinearMap.ker (dif D (n + 1)) := by
      rw [LinearMap.mem_ker, map_sub, h2, sub_self]
    rw [ker_dif] at h3
    obtain ⟨w, hw⟩ := exact D (n + 1) _ h3
    refine ⟨u, hu, fun i => w i.succ, fun i => w i.castSucc, ?_⟩
    have h4 : p = u + (p - u) := by abel
    rw [add_assoc]
    refine h4.trans ?_
    rw [← hw]
    rfl

theorem steps_Syz (D : Dat sg xi th ph) (T : ModuleCat.{0} R) (k : ℕ) :
    ∀ (n : ℕ) (X : ModuleCat.{0} R), Nonempty (X ≃ₗ[R] Syz D n) → steps T k X →
      ∃ m, Nonempty (T ≃ₗ[R] Syz D m) := by
  induction k with
  | zero =>
    rintro n X ⟨e⟩ ⟨e'⟩
    exact ⟨n, ⟨e'.symm.trans e⟩⟩
  | succ k ih =>
    rintro n X ⟨e⟩ ⟨P, f, hf, hs⟩
    obtain ⟨g⟩ := ker_unique hf (covers_dif D n) e
    refine ih (n + 1) _ ⟨g.trans (LinearEquiv.ofEq _ _ ?_)⟩ hs
    rw [LinearMap.ker_codRestrict]
    exact ker_dif D n

theorem not_periodic (D : Dat sg xi th ph) (M : Type) [AddCommGroup M] [Module R M] (m0 : M)
    (hm : ∀ m : M, ∃ r : R, r • m0 = m)
    (hk : ∀ r : R, r • m0 = 0 ↔ ∃ a b, r = sg * a + xi * b) : ¬ periodic R M := by
  rintro ⟨n, P, f, hf, hs⟩
  let g : (Fin 1 → R) →ₗ[R] M := (LinearMap.toSpanSingleton R M m0) ∘ₗ LinearMap.proj 0
  have hg : ∀ v, g v = v 0 • m0 := fun v => rfl
  have hker : LinearMap.ker g = Syz D 0 := by
    ext v
    rw [LinearMap.mem_ker, hg, hk, mem_Syz]
    exact ⟨fun h => ⟨h, fun i => i.elim0⟩, fun h => h.1⟩
  have hc : covers (ModuleCat.of R (Fin 1 → R)) (ModuleCat.of R M) g := by
    refine ⟨inferInstanceAs (Module.Finite R (Fin 1 → R)),
      inferInstanceAs (Module.Projective R (Fin 1 → R)), ?_, ?_⟩
    · intro m
      obtain ⟨r, hr⟩ := hm m
      exact ⟨fun _ => r, hr⟩
    · intro U hU
      refine nak D (m := 1) U fun p => ?_
      have h1 : g p ∈ U.map g := by rw [hU]; trivial
      obtain ⟨u, hu, hup⟩ := h1
      have h3 : p - u ∈ LinearMap.ker g := by
        rw [LinearMap.mem_ker, map_sub, hup, sub_self]
      rw [hker] at h3
      obtain ⟨w, hw⟩ := exact D 0 _ h3
      refine ⟨u, hu, fun i => w i.succ, fun i => w i.castSucc, ?_⟩
      have h4 : p = u + (p - u) := by abel
      rw [add_assoc]
      refine h4.trans ?_
      rw [← hw]
      rfl
  obtain ⟨e0⟩ := ker_unique hf hc (LinearEquiv.refl R M)
  obtain ⟨m, ⟨e⟩⟩ := steps_Syz D _ n 0 _ ⟨e0.trans (LinearEquiv.ofEq _ _ hker)⟩ hs
  have hkill : ∀ y : M, sg • y = 0 := by
    intro y
    obtain ⟨r, rfl⟩ := hm y
    rw [smul_smul, ← D.csg, ← smul_smul, (hk sg).2 ⟨1, 0, by simp⟩, smul_zero]
  have hkill' : ∀ y : Syz D m, sg • y = 0 := by
    intro y
    have := congrArg e (hkill (e.symm y))
    rw [map_smul, map_zero] at this
    rwa [LinearEquiv.apply_symm_apply] at this
  have h5 := hkill' ⟨Pi.single 0 xi, ⟨0, 1, by simp⟩, fun i => by
    rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i), mul_zero, zero_add]
    by_cases h : i.castSucc = 0
    · rw [h, Pi.single_eq_same, D.xi2]
    · rw [Pi.single_eq_of_ne h, mul_zero]⟩
  have h6 := congrFun (congrArg Subtype.val h5) 0
  apply D.sgxi_ne
  simpa using h6

end Abstract
section Enveloping

open MulOpposite

/-- Generators, relations and derivations of the four-dimensional algebra. -/
structure Gen (K B : Type) [Field K] [Ring B] [Algebra K B] (a : K) (s x : B)
    (ds dx : B →ₗ[K] B) : Prop where
  comm : ∀ b c : B, b * c = c * b
  ss : s * s = algebraMap K B a
  xx : x * x = 0
  two : ∀ b : B, b + b = 0
  gen : Algebra.adjoin K {s, x} = ⊤
  dss : ∀ b, ds (s * b) = s * ds b + b
  dsx : ∀ b, ds (x * b) = x * ds b
  dxs : ∀ b, dx (s * b) = s * dx b
  dxx : ∀ b, dx (x * b) = x * dx b + b
  ne : (1 : B) ≠ 0

variable {K B : Type} [Field K] [Ring B] [Algebra K B] {a : K} {s x : B} {ds dx : B →ₗ[K] B}

/-- A linear map acting on the opposite factor. -/
def opm (d : B →ₗ[K] B) : B ⊗[K] Bᵐᵒᵖ →+ B ⊗[K] Bᵐᵒᵖ :=
  (TensorProduct.map (LinearMap.id : B →ₗ[K] B)
    ((opLinearEquiv K).toLinearMap ∘ₗ d ∘ₗ (opLinearEquiv K).symm.toLinearMap)).toAddMonoidHom

theorem opm_tmul (d : B →ₗ[K] B) (b c : B) :
    opm d (b ⊗ₜ[K] op c) = b ⊗ₜ[K] op (d c) := rfl

/-- The difference of the two actions of an element. -/
def dl (K : Type) {B : Type} [Field K] [Ring B] [Algebra K B] (s : B) : B ⊗[K] Bᵐᵒᵖ :=
  s ⊗ₜ[K] (1 : Bᵐᵒᵖ) + (1 : B) ⊗ₜ[K] op s

theorem two_env (G : Gen K B a s x ds dx) (r : B ⊗[K] Bᵐᵒᵖ) : r + r = 0 := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul b c => rw [← TensorProduct.add_tmul, G.two, TensorProduct.zero_tmul]
  | add p q hp hq =>
    have : p + q + (p + q) = (p + p) + (q + q) := by abel
    rw [this, hp, hq, add_zero]

theorem comm_env (G : Gen K B a s x ds dx) (r q : B ⊗[K] Bᵐᵒᵖ) : r * q = q * r := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => rw [add_mul, mul_add, hp, hq]
  | tmul b c =>
    induction q using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => rw [add_mul, mul_add, hp, hq]
    | tmul b' c' =>
      induction c using MulOpposite.rec' with | _ c => ?_
      induction c' using MulOpposite.rec' with | _ c' => ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        G.comm b b', ← op_mul, ← op_mul, G.comm c c']

theorem dl_mul (s b c : B) :
    dl K s * (b ⊗ₜ[K] op c) = (s * b) ⊗ₜ[K] op c + b ⊗ₜ[K] op (c * s) := by
  rw [dl, add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, one_mul, ← op_mul]

theorem opm_dl (G : Gen K B a s x ds dx) (d : B →ₗ[K] B) (y : B) (z : K)
    (h : ∀ b, d (y * b) = y * d b + z • b) (r : B ⊗[K] Bᵐᵒᵖ) :
    opm d (dl K y * r) = dl K y * opm d r + z • r := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add, smul_add]; abel
  | tmul b c =>
    induction c using MulOpposite.rec' with | _ c => ?_
    rw [dl_mul, map_add, opm_tmul, opm_tmul, opm_tmul, dl_mul, G.comm c y, h,
      G.comm (d c) y, op_add, TensorProduct.tmul_add, op_smul, TensorProduct.tmul_smul, add_assoc]

theorem dl_sq (G : Gen K B a s x ds dx) (y : B) (z : K) (h : y * y = algebraMap K B z) :
    dl K y * dl K y = 0 := by
  nth_rw 2 [dl]
  have h1 : (1 : Bᵐᵒᵖ) = op 1 := rfl
  rw [mul_add, h1, dl_mul, dl_mul, one_mul, mul_one, h, Algebra.algebraMap_eq_smul_one, op_smul,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul', add_assoc, ← add_assoc (y ⊗ₜ[K] op y),
    two_env G, zero_add]
  exact two_env G _

theorem dat (G : Gen K B a s x ds dx) : Dat (dl K s) (dl K x) (opm ds) (opm dx) where
  csg r := comm_env G _ _
  cxi r := comm_env G _ _
  sg2 := dl_sq G s a G.ss
  xi2 := dl_sq G x 0 (by rw [G.xx, map_zero])
  two := two_env G
  hth r := by
    have := opm_dl G ds s 1 (fun b => by rw [G.dss, one_smul]) r
    rwa [one_smul] at this
  hthxi r := by
    have := opm_dl G ds x 0 (fun b => by rw [G.dsx, zero_smul, add_zero]) r
    rwa [zero_smul, add_zero] at this
  hph r := by
    have := opm_dl G dx x 1 (fun b => by rw [G.dxx, one_smul]) r
    rwa [one_smul] at this
  ne h := by
    have h1 := congrArg (LinearMap.mul' K B ∘ₗ
      TensorProduct.map LinearMap.id (opLinearEquiv K).symm.toLinearMap) h
    rw [map_zero, Algebra.TensorProduct.one_def] at h1
    apply G.ne
    simpa using h1

/-- The ideal generated by the two differences. -/
def J (K : Type) {B : Type} [Field K] [Ring B] [Algebra K B] (s x : B) : Set (B ⊗[K] Bᵐᵒᵖ) :=
  {r | ∃ p q, r = dl K s * p + dl K x * q}

theorem J_add {r q : B ⊗[K] Bᵐᵒᵖ} (hr : r ∈ J K s x) (hq : q ∈ J K s x) : r + q ∈ J K s x := by
  obtain ⟨a, b, rfl⟩ := hr
  obtain ⟨c, d, rfl⟩ := hq
  exact ⟨a + c, b + d, by rw [mul_add, mul_add]; abel⟩

theorem J_mul {r : B ⊗[K] Bᵐᵒᵖ} (hr : r ∈ J K s x) (q : B ⊗[K] Bᵐᵒᵖ) : r * q ∈ J K s x := by
  obtain ⟨a, b, rfl⟩ := hr
  exact ⟨a * q, b * q, by rw [add_mul, mul_assoc, mul_assoc]⟩

theorem dl_mem (G : Gen K B a s x ds dx) (b : B) : dl K b ∈ J K s x := by
  have hb : b ∈ Algebra.adjoin K {s, x} := by rw [G.gen]; trivial
  induction hb using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  | algebraMap r =>
    refine ⟨0, 0, ?_⟩
    rw [mul_zero, mul_zero, add_zero, dl, Algebra.algebraMap_eq_smul_one, op_smul,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    exact two_env G _
  | add y z _ _ hy hz =>
    have : dl K (y + z) = dl K y + dl K z := by
      rw [dl, dl, dl, op_add, TensorProduct.tmul_add, TensorProduct.add_tmul]; abel
    rw [this]
    exact J_add hy hz
  | mul y z _ _ hy hz =>
    have h1 : (1 : Bᵐᵒᵖ) = op 1 := rfl
    have : dl K (y * z) = dl K y * (z ⊗ₜ[K] 1) + dl K z * ((1 : B) ⊗ₜ[K] op y) := by
      rw [h1, dl_mul, dl_mul, dl, h1, one_mul, mul_one, add_assoc, ← add_assoc (z ⊗ₜ[K] op y),
        two_env G, zero_add]
    rw [this]
    exact J_add (J_mul hy _) (J_mul hz _)

theorem not_periodicAlgebra (G : Gen K B a s x ds dx) : ¬ periodicAlgebra K B := by
  rintro ⟨inst, hact, hper⟩
  refine not_periodic (dat G) B 1 (fun m => ⟨m ⊗ₜ[K] op 1, ?_⟩) (fun r => ?_) hper
  · rw [hact, mul_one, mul_one]
  have key : ∀ r : B ⊗[K] Bᵐᵒᵖ, r + (r • (1 : B)) ⊗ₜ[K] (1 : Bᵐᵒᵖ) ∈ J K s x := by
    intro r
    induction r using TensorProduct.induction_on with
    | zero =>
      refine ⟨0, 0, ?_⟩
      rw [inst.zero_smul, TensorProduct.zero_tmul, mul_zero, mul_zero]
    | add p q hp hq =>
      have := J_add hp hq
      rw [add_smul, TensorProduct.add_tmul]
      convert this using 1
      abel
    | tmul b c =>
      induction c using MulOpposite.rec' with | _ c => ?_
      have := J_mul (dl_mem G c) (b ⊗ₜ[K] op 1)
      rw [dl_mul, one_mul] at this
      rw [hact, mul_one, G.comm b c, add_comm]
      exact this
  have sm : ∀ b : B, dl K b • (1 : B) = 0 := by
    intro b
    have h1 : (1 : Bᵐᵒᵖ) = op 1 := rfl
    rw [dl, add_smul, h1, hact, hact, mul_one, mul_one, one_mul, one_mul]
    exact G.two b
  constructor
  · intro h
    have := key r
    rwa [h, TensorProduct.zero_tmul, add_zero] at this
  · rintro ⟨p, q, rfl⟩
    rw [comm_env G _ p, comm_env G _ q, add_smul, mul_smul, mul_smul, sm, sm, smul_zero,
      smul_zero, add_zero]

/-- Transfer along an algebra isomorphism. -/
theorem Gen.transfer {A : Type} [Ring A] [Algebra K A] {s x : A} {ds dx : A →ₗ[K] A}
    (G : Gen K A a s x ds dx) (f : B ≃ₐ[K] A) :
    Gen K B a (f.symm s) (f.symm x)
      (f.symm.toLinearMap ∘ₗ ds ∘ₗ f.toLinearMap) (f.symm.toLinearMap ∘ₗ dx ∘ₗ f.toLinearMap) where
  comm b c := f.injective (by rw [map_mul, map_mul, G.comm])
  ss := by rw [← map_mul, G.ss, AlgEquiv.commutes]
  xx := by rw [← map_mul, G.xx, map_zero]
  two b := f.injective (by rw [map_add, G.two, map_zero])
  gen := by
    have h := congrArg (Subalgebra.map f.symm.toAlgHom) G.gen
    rw [AlgHom.map_adjoin, Set.image_pair, Algebra.map_top] at h
    refine h.trans ?_
    rw [AlgHom.range_eq_top]
    exact f.symm.surjective
  dss b := f.injective (by simp [G.dss])
  dsx b := f.injective (by simp [G.dsx])
  dxs b := f.injective (by simp [G.dxs])
  dxx b := f.injective (by simp [G.dxx])
  ne h := G.ne (by rw [← map_one f, h, map_zero])

end Enveloping
section Simple

/-- In a local ring whose maximal ideal is generated by a square-zero element,
the socle of the regular module has period one. -/
theorem simple_periodic (R : Type) [Ring R] (x : R) (xx : x * x = 0) (hx : x ≠ 0)
    (H : ∀ y : R, (∃ z, z * y = 1) ∨ ∃ z, y = z * x)
    (M : Type) [AddCommGroup M] [Module R M] (e : R ≃ₗ[R] M) : periodic R (socle R M) := by
  let f0 : R →ₗ[R] M := LinearMap.toSpanSingleton R M (e x)
  have hf0 : ∀ r, f0 r = e (r * x) := fun r => by
    rw [← smul_eq_mul, map_smul]; rfl
  have hex : e x ≠ 0 := fun h => hx (e.injective (by rw [h, map_zero]))
  have hmem : e x ∈ LinearMap.range f0 := ⟨1, by rw [hf0, one_mul]⟩
  have hle : ∀ U : Submodule R M, U ≠ ⊥ → LinearMap.range f0 ≤ U := by
    intro U hU
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff U).1 hU
    have hexU : e x ∈ U := by
      obtain ⟨y, rfl⟩ := e.surjective u
      rcases H y with ⟨z, hz⟩ | ⟨z, rfl⟩
      · have := U.smul_mem (x * z) hu
        rwa [← map_smul, smul_eq_mul, mul_assoc, hz, mul_one] at this
      · rcases H z with ⟨w, hw⟩ | ⟨w, rfl⟩
        · have := U.smul_mem w hu
          rwa [← map_smul, smul_eq_mul, ← mul_assoc, hw, one_mul] at this
        · exact absurd (by rw [mul_assoc, xx, mul_zero, map_zero]) hu0
    rintro _ ⟨r, rfl⟩
    exact U.smul_mem r hexU
  have hne : LinearMap.range f0 ≠ ⊥ := fun h => hex (by rw [h] at hmem; exact hmem)
  have hatom : IsAtom (LinearMap.range f0) := by
    refine ⟨hne, fun b hb => ?_⟩
    by_contra hb0
    exact absurd (hle b hb0) (not_le_of_gt hb)
  have hS : socle R M = LinearMap.range f0 := by
    apply le_antisymm
    · refine sSup_le fun U hU => ?_
      rcases hU.le_iff.1 (hle U hU.1) with h | h
      · exact absurd h hne
      · exact h.ge
    · exact le_sSup hatom
  rw [hS]
  have hann : ∀ r : R, r * x = 0 → ∃ z, r = z * x := by
    intro r hr
    rcases H r with ⟨z, hz⟩ | h
    · exact absurd (by rw [← one_mul x, ← hz, mul_assoc, hr, mul_zero]) hx
    · exact h
  refine ⟨0, ModuleCat.of R R, f0.rangeRestrict, ⟨inferInstanceAs (Module.Finite R R),
    inferInstanceAs (Module.Projective R R), LinearMap.surjective_rangeRestrict f0, ?_⟩, ?_⟩
  · intro U hU
    have h1 : f0.rangeRestrict (1 : R) ∈ U.map f0.rangeRestrict := by rw [hU]; trivial
    obtain ⟨u, hu, hu1⟩ := h1
    have h2 : f0 u = f0 1 := congrArg Subtype.val hu1
    rw [hf0, hf0, one_mul] at h2
    have h3 : u * x = x := e.injective h2
    rcases H u with ⟨z, hz⟩ | ⟨z, rfl⟩
    · have h4 : (1 : R) ∈ U := by
        rw [← hz]
        exact U.smul_mem z hu
      rw [eq_top_iff]
      rintro r -
      have := U.smul_mem r h4
      rwa [smul_eq_mul, mul_one] at this
    · rw [mul_assoc, xx, mul_zero] at h3
      exact absurd h3.symm hx
  · refine ⟨e.ofSubmodules _ _ ?_⟩
    rw [LinearMap.ker_rangeRestrict]
    ext m
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hr' : f0 r = 0 := hr
      rw [hf0] at hr'
      obtain ⟨z, rfl⟩ := hann r (e.injective (by rw [hr', map_zero]))
      exact ⟨z, hf0 z⟩
    · rintro ⟨r, rfl⟩
      refine ⟨r * x, ?_, (hf0 r).symm⟩
      change f0 (r * x) = 0
      rw [hf0, mul_assoc, xx, mul_zero, map_zero]

end Simple

section Concrete

open QuadraticAlgebra

variable {K : Type} [Field K] (a : K)

/-- The field extension, generated by a square root. -/
abbrev LL := QuadraticAlgebra K a 0

/-- Dual numbers over the extension. -/
abbrev AA := QuadraticAlgebra (LL a) 0 0

/-- The square root. -/
def sA : AA a := ⟨⟨0, 1⟩, 0⟩

/-- The nilpotent generator. -/
def xA : AA a := ⟨0, 1⟩

/-- Coordinates. -/
def mkA (p q r t : K) : AA a := ⟨⟨p, q⟩, ⟨r, t⟩⟩

theorem mkA_surj (y : AA a) : ∃ p q r t, y = mkA a p q r t :=
  ⟨y.re.re, y.re.im, y.im.re, y.im.im, rfl⟩

theorem mkA_mul (p q r t p' q' r' t' : K) : mkA a p q r t * mkA a p' q' r' t' =
    mkA a (p * p' + a * (q * q')) (p * q' + q * p')
      (p * r' + r * p' + a * (q * t' + t * q')) (p * t' + t * p' + q * r' + r * q') := by
  ext <;> simp [mkA] <;> ring

theorem mkA_add (p q r t p' q' r' t' : K) : mkA a p q r t + mkA a p' q' r' t' =
    mkA a (p + p') (q + q') (r + r') (t + t') := rfl

theorem mkA_smul (k p q r t : K) : k • mkA a p q r t =
    mkA a (k * p) (k * q) (k * r) (k * t) := rfl

theorem mkA_one : (1 : AA a) = mkA a 1 0 0 0 := rfl

theorem mkA_zero : (0 : AA a) = mkA a 0 0 0 0 := rfl

theorem mkA_s : sA a = mkA a 0 1 0 0 := rfl

theorem mkA_x : xA a = mkA a 0 0 1 0 := rfl

theorem mkA_alg (k : K) : algebraMap K (AA a) k = mkA a k 0 0 0 := rfl

theorem mkA_inj {p q r t p' q' r' t' : K} (h : mkA a p q r t = mkA a p' q' r' t') :
    p = p' ∧ q = q' ∧ r = r' ∧ t = t' := by
  simp only [mkA, QuadraticAlgebra.mk.injEq] at h
  tauto

/-- Derivative in the direction of the square root. -/
def dsA : AA a →ₗ[K] AA a where
  toFun y := mkA a y.re.im 0 y.im.im 0
  map_add' y z := by rw [mkA_add]; simp
  map_smul' k y := by rw [RingHom.id_apply, mkA_smul]; simp

/-- Derivative in the direction of the nilpotent generator. -/
def dxA : AA a →ₗ[K] AA a where
  toFun y := mkA a y.im.re y.im.im 0 0
  map_add' y z := by rw [mkA_add]; simp
  map_smul' k y := by rw [RingHom.id_apply, mkA_smul]; simp

theorem dsA_mk (p q r t : K) : dsA a (mkA a p q r t) = mkA a q 0 t 0 := rfl

theorem dxA_mk (p q r t : K) : dxA a (mkA a p q r t) = mkA a r t 0 0 := rfl

theorem genA (h2 : ∀ k : K, k + k = 0) : Gen K (AA a) a (sA a) (xA a) (dsA a) (dxA a) where
  comm := mul_comm
  ss := by rw [mkA_s, mkA_mul, mkA_alg]; congr 1 <;> ring
  xx := by rw [mkA_x, mkA_mul, mkA_zero]; congr 1 <;> ring
  two b := by
    obtain ⟨p, q, r, t, rfl⟩ := mkA_surj a b
    rw [mkA_add, h2, h2, h2, h2, mkA_zero]
  gen := by
    rw [eq_top_iff]
    rintro y -
    obtain ⟨p, q, r, t, rfl⟩ := mkA_surj a y
    have hs : sA a ∈ Algebra.adjoin K {sA a, xA a} := Algebra.subset_adjoin (by simp)
    have hx : xA a ∈ Algebra.adjoin K {sA a, xA a} := Algebra.subset_adjoin (by simp)
    have : mkA a p q r t = algebraMap K (AA a) p + q • sA a + r • xA a + t • (sA a * xA a) := by
      rw [mkA_s, mkA_x, mkA_mul, mkA_alg, mkA_smul, mkA_smul, mkA_smul, mkA_add, mkA_add, mkA_add]
      congr 1 <;> ring
    rw [this]
    exact add_mem (add_mem (add_mem (Subalgebra.algebraMap_mem _ _) (Subalgebra.smul_mem _ hs _))
      (Subalgebra.smul_mem _ hx _)) (Subalgebra.smul_mem _ (mul_mem hs hx) _)
  dss b := by
    obtain ⟨p, q, r, t, rfl⟩ := mkA_surj a b
    rw [mkA_s, mkA_mul, dsA_mk, dsA_mk, mkA_mul, mkA_add]
    congr 1
    · ring
    · linear_combination - h2 q
    · ring
    · linear_combination - h2 t
  dsx b := by
    obtain ⟨p, q, r, t, rfl⟩ := mkA_surj a b
    rw [mkA_x, mkA_mul, dsA_mk, dsA_mk, mkA_mul]
    congr 1 <;> ring
  dxs b := by
    obtain ⟨p, q, r, t, rfl⟩ := mkA_surj a b
    rw [mkA_s, mkA_mul, dxA_mk, dxA_mk, mkA_mul]
    congr 1 <;> ring
  dxx b := by
    obtain ⟨p, q, r, t, rfl⟩ := mkA_surj a b
    rw [mkA_x, mkA_mul, dxA_mk, dxA_mk, mkA_mul, mkA_add]
    congr 1
    · ring
    · ring
    · linear_combination - h2 r
    · linear_combination - h2 t
  ne h := by
    rw [mkA_one, mkA_zero] at h
    exact one_ne_zero (mkA_inj a h).1

theorem xA_ne : xA a ≠ 0 := by
  intro h
  rw [mkA_x, mkA_zero] at h
  exact one_ne_zero (mkA_inj a h).2.2.1

/-- Every element is a unit or a multiple of the nilpotent generator. -/
theorem localA (h2 : ∀ k : K, k + k = 0) (ha : ∀ k : K, k * k ≠ a) (y : AA a) :
    (∃ z, z * y = 1) ∨ ∃ z, y = z * xA a := by
  obtain ⟨p, q, r, t, rfl⟩ := mkA_surj a y
  by_cases hN : p * p + a * (q * q) = 0
  · right
    have hq : q = 0 := by
      by_contra hq
      apply ha (p / q)
      have h3 : p * p = a * (q * q) := by linear_combination hN - h2 (a * (q * q))
      rw [div_mul_div_comm, h3]
      field_simp
    have hp : p = 0 := by
      rw [hq, mul_zero, mul_zero, add_zero] at hN
      exact mul_self_eq_zero.1 hN
    refine ⟨mkA a r t 0 0, ?_⟩
    rw [mkA_x, mkA_mul, hp, hq]
    congr 1 <;> ring
  · left
    refine ⟨(p * p + a * (q * q))⁻¹ • mkA a p q r t, ?_⟩
    rw [smul_mul_assoc, mkA_mul, mkA_smul, mkA_one]
    congr 1
    · exact inv_mul_cancel₀ hN
    · linear_combination (p * p + a * (q * q))⁻¹ * h2 (p * q)
    · linear_combination (p * p + a * (q * q))⁻¹ * (h2 (p * r) + a * h2 (q * t))
    · linear_combination (p * p + a * (q * q))⁻¹ * (h2 (p * t) + h2 (q * r))

theorem symmetricA (h2 : ∀ k : K, k + k = 0) (ha : ∀ k : K, k * k ≠ a) :
    symmetric K (AA a) := by
  let l : AA a →ₗ[K] K :=
    { toFun := fun y => y.im.re
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hl : l (xA a) = 1 := rfl
  have key : ∀ y : AA a, y ≠ 0 → ∃ z, z * y = xA a := by
    intro y hy
    rcases localA a h2 ha y with ⟨z, hz⟩ | ⟨z, rfl⟩
    · exact ⟨xA a * z, by rw [mul_assoc, hz, mul_one]⟩
    · rcases localA a h2 ha z with ⟨w, hw⟩ | ⟨w, rfl⟩
      · exact ⟨w, by rw [← mul_assoc, hw, one_mul]⟩
      · exact absurd (by rw [mul_assoc, (genA a h2).xx, mul_zero]) hy
  refine ⟨l, fun y z => by rw [mul_comm], fun y hy => ?_⟩
  obtain ⟨z, hz⟩ := key y hy
  exact ⟨z, by rw [mul_comm, hz, hl]; exact one_ne_zero⟩

theorem idemA (h2 : ∀ k : K, k + k = 0) (ha : ∀ k : K, k * k ≠ a) (y : AA a) (hy : y * y = y) :
    y = 0 ∨ y = 1 := by
  rcases localA a h2 ha y with ⟨z, hz⟩ | ⟨z, hz⟩
  · right
    calc y = z * y * y := by rw [hz, one_mul]
      _ = 1 := by rw [mul_assoc, hy, hz]
  · left
    calc y = y * y := hy.symm
      _ = z * z * (xA a * xA a) := by rw [hz]; ring
      _ = 0 := by rw [(genA a h2).xx, mul_zero]

theorem primitiveA (h2 : ∀ k : K, k + k = 0) (ha : ∀ k : K, k * k ≠ a) :
    primitive (1 : AA a) := by
  refine ⟨(genA a h2).ne, one_mul 1, fun b c hb hc hbc _ hs => ?_⟩
  rcases idemA a h2 ha b hb with h | h
  · exact Or.inl h
  · right
    rwa [h, one_mul] at hbc

theorem representativesA (h2 : ∀ k : K, k + k = 0) (ha : ∀ k : K, k * k ≠ a) :
    representatives (fun _ : Fin 1 => (1 : AA a)) := by
  refine ⟨fun _ => primitiveA a h2 ha, fun i j _ => Subsingleton.elim i j, fun p hp => ⟨0, ?_⟩⟩
  rcases idemA a h2 ha p hp.2.1 with h | h
  · exact absurd h hp.1
  · rw [h]; exact ⟨LinearEquiv.refl _ _⟩

/-- The projective module of the unit is the regular module. -/
noncomputable def projOne : (AA a)ᵐᵒᵖ ≃ₗ[(AA a)ᵐᵒᵖ] proj (1 : AA a) :=
  LinearEquiv.ofInjective _ (by
    intro y z h
    simpa using h)

theorem chosenA (h2 : ∀ k : K, k + k = 0) (ha : ∀ k : K, k * k ≠ a) :
    periodic (AA a)ᵐᵒᵖ (socle (AA a)ᵐᵒᵖ (proj (1 : AA a))) := by
  refine simple_periodic (AA a)ᵐᵒᵖ (MulOpposite.op (xA a)) ?_ ?_ ?_ _ (projOne a)
  · rw [← MulOpposite.op_mul, (genA a h2).xx, MulOpposite.op_zero]
  · intro h
    exact xA_ne a (MulOpposite.op_injective h)
  · intro y
    induction y using MulOpposite.rec' with | _ y => ?_
    rcases localA a h2 ha y with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact Or.inl ⟨MulOpposite.op z, by rw [← MulOpposite.op_mul, mul_comm, hz, MulOpposite.op_one]⟩
    · exact Or.inr ⟨MulOpposite.op z, by rw [← MulOpposite.op_mul, mul_comm, ← hz]⟩

theorem mainA (h2 : ∀ k : K, k + k = 0) (ha : ∀ k : K, k * k ≠ a) :
    ¬ periodicAlgebra K (Module.End (AA a)ᵐᵒᵖ (W (fun _ : Fin 1 => (1 : AA a)))) := by
  let _ : Unique (chosen (fun _ : Fin 1 => (1 : AA a))) :=
    { default := ⟨0, chosenA a h2 ha⟩
      uniq := fun i => Subtype.ext (Subsingleton.elim _ _) }
  let e1 : W (fun _ : Fin 1 => (1 : AA a)) ≃ₗ[(AA a)ᵐᵒᵖ] (AA a)ᵐᵒᵖ :=
    (LinearEquiv.piUnique (AA a)ᵐᵒᵖ
      (fun _ : chosen (fun _ : Fin 1 => (1 : AA a)) => proj (1 : AA a))).trans (projOne a).symm
  let e2 : Module.End (AA a)ᵐᵒᵖ (W (fun _ : Fin 1 => (1 : AA a))) ≃ₐ[K] AA a :=
    (e1.conjAlgEquiv K).trans
      ((AlgEquiv.moduleEndSelf K (A := (AA a)ᵐᵒᵖ)).symm.trans (AlgEquiv.opOp K (AA a)).symm)
  exact not_periodicAlgebra ((genA a h2).transfer e2)

theorem finiteA : Module.Finite K (AA a) :=
  Module.Finite.trans (LL a) (AA a)

end Concrete

theorem two_ratFunc (k : RatFunc (ZMod 2)) : k + k = 0 := by
  have h : (2 : RatFunc (ZMod 2)) = 0 := by
    have h1 := map_ofNat (algebraMap (ZMod 2) (RatFunc (ZMod 2))) 2
    rw [← h1]
    have h3 : (OfNat.ofNat 2 : ZMod 2) = 0 := by decide
    rw [h3, map_zero]
  rw [← two_mul, h, zero_mul]

theorem X_not_square (k : RatFunc (ZMod 2)) : k * k ≠ RatFunc.X := by
  intro h
  have hk : k ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h
    exact RatFunc.X_ne_zero h.symm
  have h1 := congrArg RatFunc.intDegree h
  rw [RatFunc.intDegree_mul hk hk, RatFunc.intDegree_X] at h1
  omega

end OMA.Mo300948

theorem OMA.solution : type_of% @OMA.S_mo_300948.main :=
  ⟨RatFunc (ZMod 2), OMA.Mo300948.AA (RatFunc.X : RatFunc (ZMod 2)), inferInstance, inferInstance,
    inferInstance, OMA.Mo300948.finiteA _, 1, fun _ => 1,
    OMA.Mo300948.symmetricA _ OMA.Mo300948.two_ratFunc OMA.Mo300948.X_not_square,
    OMA.Mo300948.representativesA _ OMA.Mo300948.two_ratFunc OMA.Mo300948.X_not_square,
    OMA.Mo300948.mainA _ OMA.Mo300948.two_ratFunc OMA.Mo300948.X_not_square⟩