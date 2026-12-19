import OMAReductions.R_oeis_a358337_R1_H2_R1

-- Step oeis-a358337.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a358337.R1.H2.R1
-- Credit: @qadmium
-- H1 := let valid := fun (K : ℕ) (p : ℕ → ℤ) =>     (∀ i < K, ∀ j < K, p i = p j → i = j) ∧     (∀ i < K, ∀ S : Finset ℕ,       (∀ j, j ∈ S ↔ Adjacent (spiralCell j) (spiralCell i)) →       (∀ j ∈ S, j < K) → p i = S.sum p)   ∀ m : ℕ, ∃ K : ℕ, m ≤ K ∧     ∀ p : ℕ → ℤ, valid K p →       ∃ b : ℕ → ℤ, IsSumSpiral b ∧ ∀ i < m, b i = p i

open OMA.S_oeis_a358337

namespace SpiralProof

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L7-L11 (via LTS Wiki)
private def border (r k : ℤ) : ℤ × ℤ :=
  if k < 2*r then (r,1-r+k)
  else if k < 4*r then (3*r-1-k,r)
  else if k < 6*r then (-r,5*r-1-k)
  else (1-7*r+k,-r)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L13-L13 (via LTS Wiki)
private def radius (u : ℤ × ℤ) : ℤ := max (max u.1 (-u.1)) (max u.2 (-u.2))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L15-L19 (via LTS Wiki)
private def offset (u : ℤ × ℤ) (r : ℤ) : ℤ :=
  if u.1=r ∧ -r<u.2 then u.2+r-1
  else if u.2=r then 3*r-1-u.1
  else if u.1 = -r then 5*r-1-u.2
  else u.1+7*r-1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L21-L24 (via LTS Wiki)
private theorem border_parameters {r k : ℤ} (hr : 0<r) (h0 : 0≤k) (hk : k<8*r) :
    radius (border r k)=r ∧ offset (border r k) r=k := by
  unfold border
  split_ifs <;> simp only [radius,offset] <;> constructor <;> (try split_ifs) <;> (try simp only [true_and] at *) <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L26-L42 (via LTS Wiki)
private theorem recover_vertex (u : ℤ × ℤ) (hu : u≠(0,0)) :
    let r := radius u
    let k := offset u r
    0<r ∧ 0≤k ∧ k<8*r ∧ border r k=u := by
  obtain ⟨x,y⟩ := u
  let r := radius (x,y)
  change 0<r ∧ 0≤offset (x,y) r ∧ offset (x,y) r<8*r ∧ border r (offset (x,y) r)=(x,y)
  have hxy : x≠0 ∨ y≠0 := by
    by_contra! h
    exact hu (Prod.ext h.1 h.2)
  have hside : (-r≤x ∧ x≤r ∧ -r≤y ∧ y≤r) ∧
      (x=r ∨ x= -r ∨ y=r ∨ y= -r) := by
    simp only [r,radius]
    omega
  have hr : 0<r := by omega
  simp only [offset]
  split_ifs <;> simp only [border] <;> (try split_ifs) <;> simp only [Prod.mk.injEq] <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L44-L55 (via LTS Wiki)
private theorem index_bounds {n : ℕ} (hn : n≠0) :
    let r := spiralRadius n
    0<r ∧ (2*r-1)^2≤n ∧ n<(2*r+1)^2 := by
  let s := n.sqrt
  let r := spiralRadius n
  have lo := Nat.sqrt_le' n
  have hi := Nat.lt_succ_sqrt' n
  have hs : 0<s := Nat.sqrt_pos.mpr (by omega)
  have hlow : 2*r-1 ≤ s := by dsimp [r,spiralRadius,s]; omega
  have hupp : s+1 ≤ 2*r+1 := by dsimp [r,spiralRadius,s]; omega
  exact ⟨by dsimp [r,spiralRadius,s] at *;omega, (Nat.pow_le_pow_left hlow 2).trans lo,
    hi.trans_le (Nat.pow_le_pow_left hupp 2)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L57-L61 (via LTS Wiki)
private theorem shell_size (r : ℕ) (hr : 0<r) : (2*r+1)^2=(2*r-1)^2+8*r := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  rw [show 2*s.succ-1=2*s+1 by omega]
  simp only [Nat.succ_eq_add_one]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L63-L68 (via LTS Wiki)
private theorem shell_radius (r k : ℕ) (hr : 0<r) (hk : k<8*r) :
    spiralRadius ((2*r-1)^2+k)=r := by
  have lo : 2*r-1 ≤ Nat.sqrt ((2*r-1)^2+k) := Nat.le_sqrt'.2 (by omega)
  have hi : Nat.sqrt ((2*r-1)^2+k) < 2*r+1 := Nat.sqrt_lt'.2 (by rw [shell_size r hr]; omega)
  unfold spiralRadius
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L70-L76 (via LTS Wiki)
private theorem shell_at (r k : ℕ) (hr : 0<r) (hk : k<8*r) :
    spiralCell ((2*r-1)^2+k)=border r k := by
  have ht : 0 < (2*r-1)^2 := pow_pos (by omega) 2
  simp only [spiralCell,show (2*r-1)^2+k≠0 by omega,if_false,shell_radius r k hr hk,
    Nat.add_sub_cancel_left]
  unfold border
  split_ifs <;> first | rfl | exfalso; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L78-L86 (via LTS Wiki)
private theorem parameters (n : ℕ) (hn : n≠0) :
    ∃ r k : ℕ, 0<r ∧ k<8*r ∧ n=(2*r-1)^2+k := by
  obtain ⟨hr,hl,hu⟩ := index_bounds hn
  let r := spiralRadius n
  change (2*r-1)^2≤n at hl
  refine ⟨r,n-(2*r-1)^2,hr,?_,by omega⟩
  change n<(2*r+1)^2 at hu
  rw [shell_size r hr] at hu
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L88-L128 (via LTS Wiki)
theorem spiral_bijective : Function.Bijective spiralCell := by
  constructor
  · intro m n he
    by_cases hm : m=0
    · subst m
      by_contra hn
      obtain ⟨r,k,hr,hk,rfl⟩ := parameters n (by omega)
      rw [shell_at r k hr hk] at he
      have h := (border_parameters (r:=(r:ℤ)) (k:=(k:ℤ)) (by omega) (by omega) (by omega)).1
      rw [←he] at h
      change 0=(r:ℤ) at h
      omega
    by_cases hn : n=0
    · subst n
      obtain ⟨r,k,hr,hk,rfl⟩ := parameters m hm
      rw [shell_at r k hr hk] at he
      have h := (border_parameters (r:=(r:ℤ)) (k:=(k:ℤ)) (by omega) (by omega) (by omega)).1
      rw [he] at h
      change 0=(r:ℤ) at h
      omega
    obtain ⟨r,k,hr,hk,rfl⟩ := parameters m hm
    obtain ⟨s,l,hs,hl,rfl⟩ := parameters n hn
    rw [shell_at r k hr hk,shell_at s l hs hl] at he
    obtain ⟨hR,hK⟩ := border_parameters (r:=(r:ℤ)) (k:=(k:ℤ)) (by omega) (by omega) (by omega)
    obtain ⟨hS,hL⟩ := border_parameters (r:=(s:ℤ)) (k:=(l:ℤ)) (by omega) (by omega) (by omega)
    rw [he, hS] at hR
    have eqrs : r=s := by omega
    subst s
    rw [he,hL] at hK
    have eqkl : k=l := by omega
    subst l
    rfl
  · intro u
    by_cases hu : u=(0,0)
    · exact ⟨0,by simp [spiralCell,hu]⟩
    obtain ⟨hr,hk,hupp,hrecover⟩ := recover_vertex u hu
    let r := (radius u).toNat
    let k := (offset u (radius u)).toNat
    have hcr : (r:ℤ)=radius u := Int.toNat_of_nonneg (by omega)
    have hck : (k:ℤ)=offset u (radius u) := Int.toNat_of_nonneg hk
    exact ⟨(2*r-1)^2+k,by rw [shell_at r k (by omega) (by omega),hcr,hck]; exact hrecover⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L135-L135 (via LTS Wiki)
private def neigh (x y : ℤ) : Finset (ℤ × ℤ) := {(x-1,y),(x+1,y),(x,y-1),(x,y+1)}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L137-L140 (via LTS Wiki)
private theorem neigh_mem (x y : ℤ) (v : ℤ × ℤ) : v∈neigh x y ↔ Adjacent v (x,y) := by
  obtain ⟨a,b⟩ := v
  simp only [neigh,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,Adjacent,abs_eq_max_neg]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L142-L151 (via LTS Wiki)
private theorem neigh_sum (g : ℤ × ℤ → ℤ) (x y : ℤ) :
    (neigh x y).sum g = g (x-1,y)+g (x+1,y)+g (x,y-1)+g (x,y+1) := by
  have edge1 : (x-1,y)∉({(x+1,y),(x,y-1),(x,y+1)} : Finset (ℤ×ℤ)) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq];omega
  have edge2 : (x+1,y)∉({(x,y-1),(x,y+1)} : Finset (ℤ×ℤ)) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq];omega
  have edge3 : (x,y-1)∉({(x,y+1)} : Finset (ℤ×ℤ)) := by
    simp only [Finset.mem_singleton,Prod.mk.injEq];omega
  rw [neigh,Finset.sum_insert edge1,Finset.sum_insert edge2,Finset.sum_insert edge3,Finset.sum_singleton]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L153-L173 (via LTS Wiki)
theorem spiral_of_lattice (g : ℤ × ℤ → ℤ) (hi : Function.Injective g)
    (hg : ∀ x y, g (x,y)=g (x-1,y)+g (x+1,y)+g (x,y-1)+g (x,y+1)) :
    IsSumSpiral (g ∘ spiralCell) := by
  classical
  let e := Equiv.ofBijective spiralCell spiral_bijective
  refine ⟨hi.comp spiral_bijective.1,?_⟩
  intro n
  let v := spiralCell n
  refine ⟨(neigh v.1 v.2).map e.symm.toEmbedding,?_,?_⟩
  · intro i
    rw [Finset.mem_map]
    constructor
    · rintro ⟨u,hu,he⟩
      have eq : e i=u := by simpa using (congrArg e he).symm
      exact (neigh_mem _ _ _).1 (show e i∈neigh v.1 v.2 by simpa [eq] using hu)
    · intro ha
      exact ⟨e i,(neigh_mem _ _ _).2 ha,e.symm_apply_apply i⟩
  · rw [Finset.sum_map]
    change g v=∑ i∈neigh v.1 v.2,g (e (e.symm i))
    simp only [Equiv.apply_symm_apply,neigh_sum]
    exact hg v.1 v.2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L180-L183 (via LTS Wiki)
def kernel : ℕ → ℤ → ℤ
  | 0, t => if t=0 then 1 else 0
  | 1, t => (if t=0 then 1 else 0) - (if t=1 then 1 else 0) - (if t= -1 then 1 else 0)
  | n+2, t => kernel (n+1) t - kernel (n+1) (t-1) - kernel (n+1) (t+1) - kernel n t

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L185-L191 (via LTS Wiki)
theorem kernel_right (n : ℕ) (t : ℤ) (h : (n:ℤ)<t) : kernel n t=0 := by
  induction n using Nat.twoStepInduction generalizing t with
  | zero => simp [kernel,show t≠0 by omega]
  | one => simp [kernel,show t≠0 by omega,show t≠1 by omega,show t≠-1 by omega]
  | more n ih ih' =>
    rw [kernel,ih' _ (by omega),ih' _ (by omega),ih' _ (by omega),ih _ (by omega)]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L193-L199 (via LTS Wiki)
theorem kernel_symm (n : ℕ) (t : ℤ) : kernel n (-t)=kernel n t := by
  induction n using Nat.twoStepInduction generalizing t with
  | zero => simp [kernel]
  | one => simp only [kernel]; split_ifs <;> omega
  | more n ih ih' =>
    rw [kernel,kernel,show -t-1= -(t+1) by ring,show -t+1= -(t-1) by ring,ih',ih',ih',ih]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L201-L209 (via LTS Wiki)
theorem kernel_edge (n : ℕ) : kernel n n= (-1:ℤ)^n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih ih' =>
    rw [kernel,kernel_right (n+1) _ (by omega),
      show ((n+2:ℕ):ℤ)-1 = ((n+1:ℕ):ℤ) by omega,ih',
      kernel_right (n+1) _ (by omega), kernel_right n _ (by omega),pow_succ]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L211-L219 (via LTS Wiki)
theorem kernel_near (n : ℕ) : kernel (n+1) n = (n+1:ℤ)*(-1:ℤ)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [kernel,kernel_edge,
      show ((n+1:ℕ):ℤ)-1=(n:ℤ) by omega,ih,
      kernel_right (n+1) _ (by omega),kernel_right n _ (by omega),pow_succ]
    push_cast
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L225-L229 (via LTS Wiki)
structure Site where
  row : Bool
  x : ℤ
  depth : ℕ
deriving DecidableEq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L231-L231 (via LTS Wiki)
def Site.right (a : Site) : ℤ := a.x+a.depth
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L232-L232 (via LTS Wiki)
def Site.left (a : Site) : ℤ := a.x-a.depth

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L234-L236 (via LTS Wiki)
def companion : ℕ → ℤ → ℤ
  | 0, _ => 0
  | n+1,t => -kernel n t

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L238-L239 (via LTS Wiki)
def Site.coeff (a : Site) (b : Bool × ℤ) : ℤ :=
  if b.1=a.row then kernel a.depth (b.2-a.x) else companion a.depth (b.2-a.x)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L241-L245 (via LTS Wiki)
theorem companion_right (r : ℕ) (t : ℤ) (ht : (r:ℤ) ≤ t) :
    companion r t=0 := by
  cases r with
  | zero => rfl
  | succ n => simp [companion,kernel_right n t (by omega)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L247-L248 (via LTS Wiki)
theorem companion_symm (r : ℕ) (t : ℤ) : companion r (-t)=companion r t := by
  cases r <;> simp [companion,kernel_symm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L250-L256 (via LTS Wiki)
theorem kernel_near' (r : ℕ) : kernel r ((r:ℤ)-1) = -(r:ℤ)*(-1:ℤ)^r := by
  cases r with
  | zero => decide
  | succ n =>
    rw [show ((n+1:ℕ):ℤ)-1=(n:ℤ) by omega,kernel_near,pow_succ]
    push_cast
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L258-L261 (via LTS Wiki)
theorem Site.outsideRight (a : Site) (b : Bool × ℤ) (h : a.right<b.2) : a.coeff b=0 := by
  have hr : (a.depth:ℤ)<b.2-a.x := by unfold Site.right at h; omega
  simp only [Site.coeff]
  split <;> simp [kernel_right _ _ hr,companion_right _ _ hr.le]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L263-L265 (via LTS Wiki)
theorem Site.at_right (a : Site) (s : Bool) : a.coeff (s,a.right)=if s=a.row then (-1:ℤ)^a.depth else 0 := by
  simp only [Site.coeff,Site.right,add_sub_cancel_left]
  split <;> simp [kernel_edge,companion_right]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L267-L271 (via LTS Wiki)
theorem Site.near_right (a : Site) :
    a.coeff (a.row,a.right-1)= -(a.depth:ℤ)*(-1:ℤ)^a.depth := by
  simp only [Site.coeff,Site.right]
  rw [show a.x+a.depth-1-a.x=(a.depth:ℤ)-1 by ring,kernel_near']
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L273-L295 (via LTS Wiki)
theorem distinct_right {a b : Site} (hab : a≠b) (h : b.right ≤ a.right) :
    ∃ z : Bool × ℤ, a.right-1 ≤ z.2 ∧ a.coeff z ≠ b.coeff z := by
  by_cases he : b.right=a.right
  · by_cases hs : a.row=b.row
    · by_cases hv : (-1:ℤ)^a.depth=(-1:ℤ)^b.depth
      · refine ⟨(a.row,a.right-1),le_rfl,?_⟩
        have hd : a.depth ≠ b.depth := by
          intro eq
          have hx : a.x=b.x := by unfold Site.right at he; omega
          cases a; cases b; simp_all
        rw [a.near_right,←he,hs,b.near_right,hv]
        intro eq
        have hh := mul_right_cancel₀ (pow_ne_zero b.depth (by decide : (-1:ℤ)≠0)) eq
        omega
      · refine ⟨(a.row,a.right),by dsimp;omega,?_⟩
        rw [a.at_right,←he,b.at_right,if_pos rfl,if_pos hs]
        exact hv
    · refine ⟨(a.row,a.right),by dsimp;omega,?_⟩
      rw [a.at_right,←he,b.at_right,if_pos rfl,if_neg hs]
      positivity
  · refine ⟨(a.row,a.right),by dsimp;omega,?_⟩
    rw [a.at_right,if_pos rfl,b.outsideRight _ (by dsimp;omega)]
    exact pow_ne_zero _ (by decide)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L297-L297 (via LTS Wiki)
def Site.flip (a : Site) : Site := ⟨a.row,-a.x,a.depth⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L299-L302 (via LTS Wiki)
theorem Site.flip_coeff (a : Site) (b : Bool × ℤ) : a.flip.coeff (b.1,-b.2)=a.coeff b := by
  simp only [Site.flip,Site.coeff]
  rw [show -b.2 - -a.x= -(b.2-a.x) by ring,kernel_symm,companion_symm]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L304-L315 (via LTS Wiki)
theorem distinct_left {a b : Site} (hab : a≠b) (h : a.left ≤ b.left) :
    ∃ z : Bool × ℤ, z.2 ≤ a.left+1 ∧ a.coeff z ≠ b.coeff z := by
  have hf : a.flip ≠ b.flip := by
    intro eq; apply hab
    cases a;cases b; simpa [Site.flip] using congrArg Site.flip eq
  obtain ⟨⟨s,i⟩,hi,hv⟩ := distinct_right hf (by
    simp only [Site.flip,Site.right,Site.left] at h ⊢
    omega)
  refine ⟨(s,-i),?_,?_⟩
  · simp only [Site.flip,Site.right,Site.left] at hi ⊢
    omega
  · simpa only [← a.flip_coeff (s,-i),← b.flip_coeff (s,-i),neg_neg] using hv

open Finset Filter

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L322-L324 (via LTS Wiki)
noncomputable def boundaryEnum : ℕ ≃ Bool × ℤ := by
  letI := Denumerable.ofEncodableOfInfinite (Bool × ℤ)
  exact (Denumerable.eqv _).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L326-L330 (via LTS Wiki)
theorem Site.outsideLeft (a : Site) (z : Bool × ℤ) (h : z.2<a.left) : a.coeff z=0 := by
  rw [← a.flip_coeff z]
  apply Site.outsideRight
  simp only [Site.flip,Site.right,Site.left] at h ⊢
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L332-L337 (via LTS Wiki)
theorem Site.coeff_finite (a : Site) : (Function.support (fun i => a.coeff (boundaryEnum i))).Finite := by
  have h := (Set.finite_univ (α:=Bool)).prod (Set.finite_Icc a.left a.right)
  apply (h.preimage boundaryEnum.injective.injOn).subset
  intro i hi
  have hz : a.coeff (boundaryEnum i)≠0 := hi
  exact ⟨Set.mem_univ _,le_of_not_gt fun h => hz (a.outsideLeft _ h),le_of_not_gt fun h => hz (a.outsideRight _ h)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L339-L339 (via LTS Wiki)
noncomputable def Site.form (a : Site) : ℕ →₀ ℤ := Finsupp.ofSupportFinite _ a.coeff_finite

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L341-L341 (via LTS Wiki)
theorem Site.form_apply (a : Site) (i : ℕ) : a.form i = a.coeff (boundaryEnum i) := rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L343-L343 (via LTS Wiki)
noncomputable def spanBound (k : ℕ) : ℤ := ∑ i∈range (k+1), |(boundaryEnum i).2|

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L345-L347 (via LTS Wiki)
theorem spanBound_spec {i k : ℕ} (hi : i≤k) : |(boundaryEnum i).2| ≤ spanBound k := by
  unfold spanBound
  exact single_le_sum (fun u _ => abs_nonneg (boundaryEnum u).2) (mem_range.mpr (by omega))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L349-L351 (via LTS Wiki)
noncomputable def siteBox (b : ℤ) : Finset Site :=
  ((univ : Finset Bool) ×ˢ (Icc (-b) b ×ˢ range (b.toNat+1))).image
    (fun (z : Bool × ℤ × ℕ) => (⟨z.1,z.2.1,z.2.2⟩ : Site))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L353-L359 (via LTS Wiki)
theorem Site.mem_box (a : Site) (b : ℤ) (hl : -b≤a.left) (hr : a.right≤b) : a∈siteBox b := by
  classical
  apply mem_image.mpr
  refine ⟨(a.row,a.x,a.depth),?_,rfl⟩
  simp only [mem_product,mem_univ,true_and,mem_Icc,mem_range]
  simp only [Site.left,Site.right] at hl hr
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L361-L362 (via LTS Wiki)
noncomputable def pairs (k : ℕ) : Finset (Site × Site) :=
  siteBox (spanBound k+1) ×ˢ siteBox (spanBound k+1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L364-L390 (via LTS Wiki)
theorem mem_pairs {a b : Site} {k : ℕ} (hneq : a≠b)
    (hs : ∀ i : ℕ, k < i → a.form i=b.form i) : (a,b)∈pairs k := by
  have bounded (z : Bool × ℤ) (hz : a.coeff z≠b.coeff z) :
      -spanBound k ≤ z.2 ∧ z.2 ≤ spanBound k := by
    have lt : boundaryEnum.symm z≤k := by
      by_contra! h
      have hh := hs (boundaryEnum.symm z) h
      rw [Site.form_apply,Site.form_apply,boundaryEnum.apply_symm_apply] at hh
      exact hz hh
    simpa using abs_le.mp (spanBound_spec lt)
  have rr : a.right≤ spanBound k+1 ∧ b.right≤ spanBound k+1 := by
    rcases le_total a.right b.right with hh|hh
    · obtain ⟨z,hi,hz⟩ := distinct_right hneq.symm hh
      have := (bounded z hz.symm).2
      omega
    · obtain ⟨z,hi,hz⟩ := distinct_right hneq hh
      have := (bounded z hz).2
      omega
  have ll : -(spanBound k+1)≤a.left ∧ -(spanBound k+1)≤b.left := by
    rcases le_total a.left b.left with hh|hh
    · obtain ⟨z,hi,hz⟩ := distinct_left hneq hh
      have := (bounded z hz).1
      omega
    · obtain ⟨z,hi,hz⟩ := distinct_left hneq.symm hh
      have := (bounded z hz.symm).1
      omega
  exact mem_product.mpr ⟨a.mem_box _ ll.1 rr.1,b.mem_box _ ll.2 rr.2⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L392-L403 (via LTS Wiki)
theorem forms_injective : Function.Injective Site.form := by
  intro a b h
  by_contra hne
  rcases le_total a.right b.right with hh|hh
  · obtain ⟨z,_,hz⟩ := distinct_right (Ne.symm hne) hh
    have same := DFunLike.congr_fun h (boundaryEnum.symm z)
    simp only [Site.form_apply,Equiv.apply_symm_apply] at same
    exact hz same.symm
  · obtain ⟨z,_,hz⟩ := distinct_right hne hh
    have same := DFunLike.congr_fun h (boundaryEnum.symm z)
    simp only [Site.form_apply,Equiv.apply_symm_apply] at same
    exact hz same

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L429-L429 (via LTS Wiki)
noncomputable def valSite (weight : ℕ → ℤ) (a : Site) : ℤ := Finsupp.linearCombination ℤ weight a.form

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L470-L471 (via LTS Wiki)
private def amplitude (s row : Bool) (r : ℕ) (t : ℤ) : ℤ :=
  if row=s then kernel r t else companion r t

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L473-L476 (via LTS Wiki)
private theorem amp_first (s row : Bool) (t : ℤ) :
    amplitude s row 0 t=amplitude s row 0 (t+1)+amplitude s row 0 (t-1)+
      amplitude (!s) row 0 t+amplitude s row 1 t := by
  cases s <;> cases row <;> simp [amplitude,companion,kernel] <;> split_ifs <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L478-L492 (via LTS Wiki)
private theorem amp_next (s row : Bool) (r : ℕ) (t : ℤ) :
    amplitude s row (r+1) t=amplitude s row (r+1) (t+1)+amplitude s row (r+1) (t-1)+
      amplitude s row r t+amplitude s row (r+2) t := by
  have step (j : ℕ) : kernel (j+2) t = kernel (j+1) t - kernel (j+1) (t-1) - kernel (j+1) (t+1) - kernel j t := rfl
  by_cases h : row=s
  · simp only [amplitude,if_pos h]
    rw [step r]
    ring
  · simp only [amplitude,if_neg h]
    cases r with
    | zero => simp [companion,kernel]; split_ifs <;> omega
    | succ n =>
      simp only [companion]
      rw [step n]
      ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L494-L501 (via LTS Wiki)
private theorem form_first (s : Bool) (x : ℤ) :
    (Site.mk s x 0).form=(Site.mk s (x-1) 0).form+(Site.mk s (x+1) 0).form+
      (Site.mk (!s) x 0).form+(Site.mk s x 1).form := by
  ext i
  let z := boundaryEnum i
  simp only [Finsupp.add_apply,Site.form_apply,Site.coeff]
  simpa only [z,amplitude,show (boundaryEnum i).2-(x-1)=(boundaryEnum i).2-x+1 by ring,show (boundaryEnum i).2-(x+1)=(boundaryEnum i).2-x-1 by ring] using
    amp_first s z.1 (z.2-x)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L503-L511 (via LTS Wiki)
private theorem form_next (s : Bool) (x : ℤ) (r : ℕ) :
    (Site.mk s x (r+1)).form=
      (Site.mk s (x-1) (r+1)).form+(Site.mk s (x+1) (r+1)).form+
      (Site.mk s x r).form+(Site.mk s x (r+2)).form := by
  ext i
  let z := boundaryEnum i
  simp only [Finsupp.add_apply,Site.form_apply,Site.coeff]
  simpa only [z,amplitude,show (boundaryEnum i).2-(x-1)=(boundaryEnum i).2-x+1 by ring,show (boundaryEnum i).2-(x+1)=(boundaryEnum i).2-x-1 by ring] using
    amp_next s z.1 r (z.2-x)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L513-L516 (via LTS Wiki)
private theorem val_first (weight : ℕ → ℤ) (s : Bool) (x : ℤ) :
    valSite weight ⟨s,x,0⟩=valSite weight ⟨s,x-1,0⟩+valSite weight ⟨s,x+1,0⟩+
      valSite weight ⟨!s,x,0⟩+valSite weight ⟨s,x,1⟩ := by
  simpa only [valSite,map_add] using congrArg (Finsupp.linearCombination ℤ weight) (form_first s x)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L518-L521 (via LTS Wiki)
private theorem val_next (weight : ℕ → ℤ) (s : Bool) (x : ℤ) (r : ℕ) :
    valSite weight ⟨s,x,r+1⟩=valSite weight ⟨s,x-1,r+1⟩+valSite weight ⟨s,x+1,r+1⟩+
      valSite weight ⟨s,x,r⟩+valSite weight ⟨s,x,r+2⟩ := by
  simpa only [valSite,map_add] using congrArg (Finsupp.linearCombination ℤ weight) (form_next s x r)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L523-L524 (via LTS Wiki)
private def locate (v : ℤ × ℤ) : Site :=
  if 0<v.2 then ⟨true,v.1,(v.2-1).toNat⟩ else ⟨false,v.1,(-v.2).toNat⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L526-L529 (via LTS Wiki)
private theorem locate_injective : Function.Injective locate := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  unfold locate at h
  split_ifs at h <;> simp_all <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L531-L556 (via LTS Wiki)
private theorem label_sum (weight : ℕ → ℤ) (x y : ℤ) :
    valSite weight (locate (x,y))=valSite weight (locate (x-1,y))+valSite weight (locate (x+1,y))+
      valSite weight (locate (x,y-1))+valSite weight (locate (x,y+1)) := by
  by_cases hz : y=0
  · subst y
    simpa [locate,add_comm,add_left_comm,add_assoc] using val_first weight false x
  by_cases ho : y=1
  · subst y
    simpa [locate,add_comm,add_left_comm,add_assoc] using val_first weight true x
  by_cases hp : 0<y
  · let r := (y-2).toNat
    have h1 : 0<y-1 := by omega
    have h2 : 0<y+1 := by omega
    have e1 : (y-1).toNat=r+1 := by dsimp [r];omega
    have e2 : (y-1-1).toNat=r := by dsimp [r];omega
    have e3 : (y+1-1).toNat=r+2 := by dsimp [r];omega
    simpa only [locate,if_pos hp,if_pos h1,if_pos h2,e1,e2,e3] using val_next weight true x r
  · let r := (-y-1).toNat
    have h1 : ¬0<y-1 := by omega
    have h2 : ¬0<y+1 := by omega
    have e1 : (-y).toNat=r+1 := by dsimp [r];omega
    have e2 : (-(y-1)).toNat=r+2 := by dsimp [r];omega
    have e3 : (-(y+1)).toNat=r := by dsimp [r];omega
    simp only [locate,if_neg hp,if_neg h1,if_neg h2,e1,e2,e3]
    have h := val_next weight false x r
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L410-L413 (via LTS Wiki)
private noncomputable def extend (u : ℕ → ℤ) (cut : ℕ) : (k : ℕ) → ℤ
  | k => if k ≤ cut then u k else
      1 + ∑ p ∈ pairs k, |∑ i : Fin k, (p.1.form i.val - p.2.form i.val) * extend u cut i.val|
termination_by k => k
decreasing_by exact Fin.isLt _

private theorem extend_eq (u : ℕ → ℤ) {cut k : ℕ} (h : k ≤ cut) : extend u cut k = u k := by
  rw [extend, if_pos h]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L421-L427 (via LTS Wiki)
private theorem later_major (u : ℕ → ℤ) {a b : Site} {k cut : ℕ} (hl : cut < k)
    (hp : (a,b) ∈ pairs k) :
    |∑ i ∈ range k, (a.form i - b.form i) * extend u cut i| < extend u cut k := by
  conv_rhs => rw [extend, if_neg (not_le.mpr hl)]
  have h := single_le_sum (f := fun p : Site × Site => |∑ i : Fin k,
    (p.1.form i.val - p.2.form i.val) * extend u cut i.val|) (fun p _ => abs_nonneg _) hp
  rw [Fin.sum_univ_eq_sum_range (fun i => (a.form i - b.form i) * extend u cut i)] at h
  omega

private theorem keep_form (u : ℕ → ℤ) {cut : ℕ} (d : ℕ →₀ ℤ)
    (hd : ∀ i ∈ d.support, i ≤ cut) :
    Finsupp.linearCombination ℤ (extend u cut) d = Finsupp.linearCombination ℤ u d := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  apply Finsupp.sum_congr
  intro i hi
  rw [extend_eq u (hd i hi)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L431-L464 (via LTS Wiki)
private theorem separate (u : ℕ → ℤ) (cut : ℕ)
    (hu : Set.InjOn (valSite u) ↑(siteBox (spanBound cut + 1))) :
    Function.Injective (valSite (extend u cut)) := by
  classical
  intro a b hab
  by_contra hne
  let d := a.form - b.form
  have hd : d ≠ 0 := sub_ne_zero.mpr (fun e => hne (forms_injective e))
  have hnon := Finsupp.support_nonempty_iff.mpr hd
  let k := d.support.max' hnon
  have hz : d k ≠ 0 := Finsupp.mem_support_iff.mp (max'_mem _ _)
  have htop : ∀ i ∈ d.support, i ≤ k := fun _ hi => le_max' _ _ hi
  have hp (j : ℕ) (hj : k ≤ j) : (a,b) ∈ pairs j := by
    apply mem_pairs hne
    intro i hi
    have hnot : i ∉ d.support := fun hh => (hj.trans_lt hi).not_ge (htop i hh)
    exact sub_eq_zero.mp (show d i = 0 from Finsupp.notMem_support_iff.mp hnot)
  have hzero : Finsupp.linearCombination ℤ (extend u cut) d = 0 := by
    dsimp only [d]
    rw [map_sub]
    exact sub_eq_zero.mpr hab
  rcases le_or_gt k cut with hk | hk
  · rw [keep_form u d (fun i hi => (htop i hi).trans hk)] at hzero
    dsimp only [d] at hzero
    rw [map_sub] at hzero
    obtain ⟨ha, hb⟩ := mem_product.mp (hp cut hk)
    exact hne (hu ha hb (sub_eq_zero.mp hzero))
  have hsub : d.support ⊆ range (k+1) :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (htop i hi))
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset d hsub _ (by simp)] at hzero
  simp only [zsmul_eq_mul, Finset.sum_range_succ] at hzero
  change (∑ i ∈ range k, d i * extend u cut i) + d k * extend u cut k = 0 at hzero
  have small := later_major u hk (hp k le_rfl)
  change |∑ i ∈ range k, d i * extend u cut i| < extend u cut k at small
  have hpos := (abs_nonneg _).trans_lt small
  have eq := congrArg abs (show -(∑ i ∈ range k, d i * extend u cut i) = d k * extend u cut k by omega)
  rw [abs_neg, abs_mul, abs_of_pos hpos] at eq
  have low : (1 : ℤ) ≤ |d k| := by have := abs_pos.mpr hz; omega
  have := mul_le_mul_of_nonneg_right low hpos.le
  rw [one_mul] at this
  omega

private def Window (K : ℕ) (p : ℕ → ℤ) : Prop :=
    (∀ i < K, ∀ j < K, p i = p j → i = j) ∧
    (∀ i < K, ∀ S : Finset ℕ,
      (∀ j, j ∈ S ↔ Adjacent (spiralCell j) (spiralCell i)) →
      (∀ j ∈ S, j < K) → p i = S.sum p)

private noncomputable def grid : ℕ ≃ ℤ × ℤ :=
  Equiv.ofBijective spiralCell spiral_bijective

private def pos (a : Site) : ℤ × ℤ :=
  (a.x, if a.row then (a.depth : ℤ) + 1 else -(a.depth : ℤ))

private theorem locate_pos (a : Site) : locate (pos a) = a := by
  rcases a with ⟨s,x,r⟩
  cases s <;> simp [pos, locate, show 0 < (r:ℤ) + 1 by omega]

private noncomputable def idx (a : Site) : ℕ := grid.symm (pos a)

private theorem idx_injective : Function.Injective idx :=
  grid.symm.injective.comp (Function.LeftInverse.injective locate_pos)

private theorem idx_cell (i : ℕ) : idx (locate (spiralCell i)) = i := by
  apply grid.symm_apply_eq.mpr
  exact locate_injective (locate_pos _)

private noncomputable def initial (p : ℕ → ℤ) (i : ℕ) : ℤ :=
  p (idx ⟨(boundaryEnum i).1,(boundaryEnum i).2,0⟩)

private theorem first_row (p : ℕ → ℤ) (s : Bool) (x : ℤ) :
    valSite (initial p) ⟨s,x,0⟩ = p (idx ⟨s,x,0⟩) := by
  have hh : (Site.mk s x 0).form = Finsupp.single (boundaryEnum.symm (s,x)) 1 := by
    ext i
    simp only [Site.form_apply, Finsupp.single_apply, Equiv.symm_apply_eq]
    simp only [Site.coeff, companion, kernel, sub_eq_zero]
    generalize boundaryEnum i = y
    obtain ⟨r,y⟩ := y
    simp only [Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [valSite, hh, Finsupp.linearCombination_single, one_smul]
  simp only [initial, Equiv.apply_symm_apply]

private theorem grid_window (x y : ℤ) :
    ∀ᶠ K : ℕ in atTop, ∀ p : ℕ → ℤ, Window K p →
      p (grid.symm (x,y)) = p (grid.symm (x-1,y)) + p (grid.symm (x+1,y)) +
        p (grid.symm (x,y-1)) + p (grid.symm (x,y+1)) := by
  let S := (neigh x y).map grid.symm.toEmbedding
  have he : ∀ᶠ K : ℕ in atTop, ∀ i ∈ S, i < K :=
    (eventually_all_finset S).mpr fun i _ => eventually_gt_atTop i
  filter_upwards [he, eventually_gt_atTop (grid.symm (x,y))] with K hS hi p hp
  have adj (i : ℕ) : i ∈ S ↔ Adjacent (spiralCell i) (spiralCell (grid.symm (x,y))) := by
    change i ∈ S ↔ Adjacent (grid i) (grid (grid.symm (x,y)))
    rw [Equiv.apply_symm_apply, ← neigh_mem, Finset.mem_map]
    constructor
    · rintro ⟨u, hu, eq⟩
      have h : u = grid i := grid.symm_apply_eq.mp eq
      rwa [← h]
    · exact fun h => ⟨grid i, h, grid.symm_apply_apply i⟩
  rw [hp.2 _ hi S adj hS]
  dsimp only [S]
  rw [Finset.sum_map]
  exact neigh_sum (fun z => p (grid.symm z)) x y

private theorem recover (d : ℕ) (s : Bool) (x : ℤ) :
    ∀ᶠ K : ℕ in atTop, ∀ p : ℕ → ℤ, Window K p →
      valSite (initial p) ⟨s,x,d⟩ = p (idx ⟨s,x,d⟩) := by
  induction d using Nat.twoStepInduction generalizing s x with
  | zero => exact Eventually.of_forall (fun _ p _ => first_row p s x)
  | one =>
    filter_upwards [grid_window x (if s then 1 else 0)] with K hg p hp
    have eq := val_first (initial p) s x
    simp only [first_row] at eq
    specialize hg p hp
    cases s <;> simp [idx, pos] at hg eq ⊢ <;> omega
  | more d ih ih' =>
    filter_upwards [grid_window x (if s then (d:ℤ) + 2 else -((d:ℤ) + 1)),
      ih' s x, ih' s (x-1), ih' s (x+1), ih s x] with K hg hc hl hr hb p hp
    have eq := val_next (initial p) s x d
    rw [hc p hp, hl p hp, hr p hp, hb p hp] at eq
    specialize hg p hp
    cases s <;> simp [idx, pos] at hg eq ⊢ <;> ring_nf at hg eq ⊢ <;> omega

private theorem recover_on (U : Finset Site) :
    ∀ᶠ K : ℕ in atTop, ∀ a ∈ U, idx a < K ∧
      ∀ p : ℕ → ℤ, Window K p → valSite (initial p) a = p (idx a) := by
  apply (eventually_all_finset U).mpr
  rintro ⟨s,x,d⟩ _
  exact (eventually_gt_atTop _).and (recover d s x)

theorem extend_window (m : ℕ) : ∃ K : ℕ, m ≤ K ∧ ∀ p : ℕ → ℤ, Window K p →
    ∃ b : ℕ → ℤ, IsSumSpiral b ∧ ∀ i < m, b i = p i := by
  classical
  let T := (range m).image (locate ∘ spiralCell)
  let cut := (T.biUnion (fun a => a.form.support)).sup id
  let U := siteBox (spanBound cut + 1)
  obtain ⟨K, hm, hT, hU⟩ := ((eventually_ge_atTop m).and
    ((recover_on T).and (recover_on U))).exists
  refine ⟨K, hm, ?_⟩
  intro p hp
  have hinj : Set.InjOn (valSite (initial p)) ↑U := by
    intro a ha b hb he
    rw [(hU a ha).2 p hp, (hU b hb).2 p hp] at he
    exact idx_injective (hp.1 _ (hU a ha).1 _ (hU b hb).1 he)
  let w := extend (initial p) cut
  refine ⟨(valSite w ∘ locate) ∘ spiralCell,
    spiral_of_lattice _ ((separate (initial p) cut hinj).comp locate_injective) (label_sum w), ?_⟩
  intro i hi
  let a := locate (spiralCell i)
  have ha : a ∈ T := mem_image_of_mem _ (mem_range.mpr hi)
  have hs : ∀ j ∈ a.form.support, j ≤ cut := by
    intro j hj
    exact le_sup (f := id) (mem_biUnion.mpr ⟨a, ha, hj⟩)
  change Finsupp.linearCombination ℤ (extend (initial p) cut) a.form = p i
  rw [keep_form (initial p) a.form hs]
  exact ((hT a ha).2 p hp).trans (congrArg p (idx_cell i))

end SpiralProof

theorem OMA.solution : OMA.R_oeis_a358337_R1_H2_R1.H1 := SpiralProof.extend_window
