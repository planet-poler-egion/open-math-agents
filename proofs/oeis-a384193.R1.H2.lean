import OMAReductions.R_oeis_a384193_R1

namespace OMA.R_oeis_a384193_R1.Phase
open OMA.S_oeis_a384193

/- A shared cell has both old periods. For a history of length 258,
   the only distinct pair that needs more than two jumps is 129,130.
   Consecutive jumps settle that case. -/
abbrev Field := Int → Int → Bool

def W (x h : Int) := h ≤ 2*x ∧ x ≤ 2*h
instance (x h : Int) : Decidable (W x h) := by unfold W; infer_instance

def Near (x h a b : Int) :=
   x-1 ≤ a ∧ a ≤ x+1 ∧ h-1 ≤ b ∧ b ≤ h+1 ∧ x-h-1 ≤ a-b ∧ a-b ≤ x-h+1

def cut (x h : Int) := max (x+3073) (h+12289)

def cone (n : Nat) (x h : Int) :=
  (n:Int) + (x-h) ≤ 73061 ∧ (n:Int) + (h-x) ≤ 73061

def Local (f : Nat → Field) : Prop :=
  ∀ (n m : Nat) (x h : Int), (∀ a b : Int, Near x h a b → f n a b = f m a b) →
    f (n+1) x h = f (m+1) x h

def Exterior (f : Nat → Field) : Prop :=
  ∀ (n : Nat) (x h : Int), ¬ W x h → f n x h = false

def fits (f : Nat → Field) (n q : Nat) (a b : Int) :=
  ∀ i : Nat, i+q<258 → f (n+(i+q)) a b = f (n+i) a b

def Follows (f : Nat → Field) (w : Nat → Bool) (n : Nat) (x h : Int) :=
  ∃ q : Nat, 0<q ∧ q≤130 ∧ (∀ a b, Near x h a b → fits f n q a b) ∧
    (x=h → f (n+(73061-n)%q) x h = w x.toNat)

def Core (f : Nat → Field) (w : Nat → Bool) (n : Nat) (r : Int) :=
  ∀ x h : Int, W x h → cone n x h → cut x h ≤ r → Follows f w n x h

def Period {α : Type} (w : Nat → α) (L p : Nat) : Prop :=
  ∀ i : Nat, i+p<L → w (i+p)=w i

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem adjacent {α : Type} {w : Nat → α} (m : Nat)
    (u : Period w (m+m+2) (m+1)) (v : Period w (m+m+2) (m+2)) :
    w (m+1) = w m := by
  have h (i : Nat) (hi : i<m) : w i = w (i+1) := by
    calc
      w i = w (i+(m+2)) := (v i (by omega)).symm
      _ = w ((i+1)+(m+1)) := by rw [show i+(m+2)=i+1+(m+1) by omega]
      _ = w (i+1) := u _ (by omega)
  have flat (i : Nat) (hi : i≤m) : w i = w 0 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (h i (by omega)).symm.trans (ih (by omega))
  rw [← Nat.zero_add (m+1),u 0 (by omega)]
  exact (flat m (by omega)).symm

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem tight {α : Type} {w : Nat → α} {L p q : Nat}
    (lt : p<q) (large : 2*q-2≤L) (small : L<p+q) (hp : 0<p)
    (u : Period w L p) (v : Period w L q) :
    w (L-p) = w (L-q) := by
  cases p with
  | zero => omega
  | succ m =>
    have a : q=m+2 := by omega
    have b : L=m+m+2 := by omega
    subst q L
    rw [show m+m+2-(m+1)=m+1 by omega,show m+m+2-(m+2)=m by omega]
    exact adjacent m u v

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem overlap {α : Type} {w : Nat → α} {M L p q : Nat}
    (large : 2*M-2≤L) (hp : 0<p) (up : p≤M) (hq : 0<q) (uq : q≤M)
    (u : Period w L p) (v : Period w L q) :
    w (L-p)=w (L-q) := by
  by_cases e : p=q
  · rw [e]
  by_cases enough : p+q≤L
  · have left := v (L-p-q) (by omega)
    have right := u (L-p-q) (by omega)
    rw [show L-p-q+q=L-p by omega] at left
    rw [show L-p-q+p=L-q by omega] at right
    exact left.trans right.symm
  by_cases lt : p<q
  · exact tight lt (by omega) (by omega) hp u v
  exact (tight (by omega) (by omega) (by omega) hq v u).symm

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem endValue {f : Nat → Field} {w : Nat → Bool} (ext : Exterior f) (loc : Local f)
    {n : Nat} {x h : Int} (go : W x h → Follows f w n x h) :
    ∃ p : Nat, 0<p ∧ p≤130 ∧ fits f n p x h ∧
      f (n+258) x h = f (n+(258-p)) x h := by
  by_cases hw : W x h
  · obtain ⟨p,hp,lp,e,_⟩ := go hw
    refine ⟨p,hp,lp,e x h (by unfold Near;omega),?_⟩
    rw [show n+258=n+257+1 by omega,show n+(258-p)=n+(257-p)+1 by omega]
    apply loc
    intro a b ha
    have t := e a b ha (257-p) (by omega)
    rwa [show 257-p+p=257 by omega] at t
  · refine ⟨1,by decide,by decide,?_,?_⟩
    · intro i _
      rw [ext _ _ _ hw,ext _ _ _ hw]
    · rw [ext _ _ _ hw,ext _ _ _ hw]

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem continueFit {f : Nat → Field} {w : Nat → Bool} (ext : Exterior f) (loc : Local f)
    {n q : Nat} {a b : Int} (hq : 0<q) (lq : q≤130)
    (e : fits f n q a b) (h : W a b → Follows f w n a b) : fits f (n+1) q a b := by
  intro i hi
  by_cases old : 1+i+q<258
  · rw [show n+1+(i+q)=n+(1+i+q) by omega,show n+1+i=n+(1+i) by omega]
    exact e (1+i) old
  obtain ⟨p,hp,lp,e',last⟩ := endValue ext loc h
  have eq := overlap (w:=fun i => f (n+i) a b) (L:=258) (M:=130)
    (by decide) hp lp hq lq e' e
  change f (n+(258-p)) a b = f (n+(258-q)) a b at eq
  rw [show n+1+(i+q)=n+258 by omega,show n+1+i=n+(258-q) by omega,last,eq]

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem predictStep {f : Nat → Field} {n q : Nat} {x h : Int} (hn : n<73061) (hq : 0<q) (lq : q≤130)
    (e : fits f n q x h) :
    f (n+1+(73061-(n+1))%q) x h = f (n+(73061-n)%q) x h := by
  let a := (73061-(n+1))%q
  have ha : a < q := Nat.mod_lt _ hq
  have hm : (73061-n)%q = (a+1)%q := by
    unfold a
    rw [Nat.mod_add_mod,show 73061-(n+1)+1=73061-n by omega]
  rw [hm]
  change f (n+1+a) x h = _
  by_cases t : a+1=q
  · rw [t,Nat.mod_self,show n+1+a=n+(0+q) by omega]
    exact e 0 (by omega)
  · rw [Nat.mod_eq_of_lt (show a+1<q by omega),show n+1+a=n+(a+1) by omega]

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem stepCore {f : Nat → Field} {w : Nat → Bool} (ext : Exterior f) (loc : Local f)
    {n : Nat} {r : Int} (hn : n < 73061) (c : Core f w n r) :
    Core f w (n+1) (r-1) := by
  intro x h w b k
  obtain ⟨q,hq,lq,e,pred⟩ := c x h w (by unfold cone at *;omega) (by omega)
  refine ⟨q,hq,lq,?_,?_⟩
  · intro a b' near
    apply continueFit ext loc hq lq (e a b' near)
    intro w'
    unfold Near at near
    apply c a b' w'
    · unfold cone at *;omega
    · unfold cut at *;omega
  · intro r
    rw [predictStep hn hq lq (e x h (by unfold Near;omega))]
    exact pred r

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem propagate : H2 := by
  unfold H2
  dsimp only
  intro f ext loc w n r hn h
  exact stepCore (f:=f) (w:=w) (r:=r) ext loc hn h

end OMA.R_oeis_a384193_R1.Phase

theorem OMA.solution : OMA.R_oeis_a384193_R1.H2 := OMA.R_oeis_a384193_R1.Phase.propagate
