import OMAReductions.R_oeis_a384193_R1

namespace OMA.R_oeis_a384193_R1.Geometry
open OMA.S_oeis_a384193

/- The even-time parity observation also appears on statement PR 187585.
   The two reflections sort (x,y,-x-y) including equality on both walls.
   In folded coordinates h = x+y. -/
abbrev Field := Int → Int → Bool

def W (x h : Int) := h ≤ 2*x ∧ x ≤ 2*h
instance (x h : Int) : Decidable (W x h) := by unfold W; infer_instance

def E (a b c : Bool) := (a ^^ b ^^ c) ^^ (a && b && c)

def subs (a b : Bool) (p : Prop) [Decidable p] := if p then b else a

def d (f : Field) (x h : Int) : Bool :=
  E (subs (f x h) (f x (h+1)) (x=2*h+1))
    (f (x+1) (h+1))
    (subs (f x (h+1)) (f (x+1) (h+1)) (h=2*x))

def step (f : Field) (x h : Int) : Bool :=
  if W x h then
    f x h ^^ E (d f x h)
      (subs (d f (x-1) (h-1)) (subs (d f x (h-1)) (d f x h) (x=2*h)) (h=2*x))
      (subs (d f x (h-1)) (d f x h) (x=2*h))
  else false

def state : Nat → Field
  | 0 => fun x h => (x==0) && (h==0)
  | n+1 => step (state n)

def Near (x h a b : Int) :=
   x-1 ≤ a ∧ a ≤ x+1 ∧ h-1 ≤ b ∧ b ≤ h+1 ∧ x-h-1 ≤ a-b ∧ a-b ≤ x-h+1

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem exterior (n : Nat) (x h : Int) (e : ¬W x h) : state n x h = false := by
  cases n with
  | zero =>
    by_cases hx : x=0
    · have hh : h≠0 := by unfold W at e;omega
      simp [state,hh]
    · simp [state,hx]
  | succ n => simp only [state,step,if_neg e]

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem locality {u v : Field} {x h : Int}
    (eq : ∀ a b, Near x h a b → u a b = v a b) : step u x h = step v x h := by
  simp only [step,d,Int.sub_add_cancel]
  rw [eq x h (by unfold Near;omega),eq (x+1) (h+1) (by unfold Near;omega),
    eq x (h+1) (by unfold Near;omega),eq (x-1) (h-1) (by unfold Near;omega),
    eq (x-1) h (by unfold Near;omega),eq x (h-1) (by unfold Near;omega),
    eq (x+1) h (by unfold Near;omega)]

def gate (a b c : Bool) : Bool := (a ^^ b ^^ c) ^^ (a && b && c)

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem gateRule (u a b c : Bool) : rule210 u a b c = (u ^^ gate a b c) := by
  cases u <;> cases a <;> cases b <;> cases c <;> decide

def up (n : Nat) (x y : Int) : Bool := cell (2*n) .up x y
def down (n : Nat) (x y : Int) : Bool :=
  gate (up n x y) (up n (x+1) y) (up n x (y+1))

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem downEven (n : Nat) (x y : Int) : cell (2*n) .down x y = false := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have step (a b : Int) : cell (2*n+1) .up a b = cell (2*n) .up a b := by
      rw [cell, ih, ih, ih]
      simp only [gateRule, gate, Bool.xor_false, Bool.false_and]
    rw [show 2*(n+1) = 2*n+1+1 by omega, cell, step, step, step,
      cell, ih]
    rw [gateRule, gateRule]
    simp

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem upOdd (n : Nat) (x y : Int) : cell (2*n+1) .up x y = up n x y := by
  simp only [cell, downEven, gateRule, gate, Bool.xor_false, Bool.false_and, up]

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem downOdd (n : Nat) (x y : Int) : cell (2*n+1) .down x y = down n x y := by
  rw [cell, downEven, gateRule, Bool.false_xor]
  rfl

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem twoStep (n : Nat) (x y : Int) :
    up (n+1) x y = (up n x y ^^ gate (down n x y) (down n (x-1) y) (down n x (y-1))) := by
  unfold up
  rw [show 2*(n+1) = 2*n+1+1 by omega, cell, upOdd, downOdd, downOdd, downOdd, gateRule]
  rfl

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem gate23 (a b c : Bool) : gate a b c = gate a c b := by
  cases a <;> cases b <;> cases c <;> decide

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem gate13 (a b c : Bool) : gate a b c = gate c b a := by
  cases a <;> cases b <;> cases c <;> decide

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem gate12 (a b c : Bool) : gate a b c = gate b a c := by
  cases a <;> cases b <;> cases c <;> decide

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
@[simp] theorem gateDup (a b : Bool) : gate a b b = (a && !b) := by
  cases a <;> cases b <;> decide

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem upXY (n : Nat) (x y : Int) : up n y x = up n x y := by
  induction n generalizing x y with
  | zero => simp [up, cell, Bool.and_comm]
  | succ n ih =>
    have h (a b : Int) : down n b a = down n a b := by
      unfold down
      rw [ih a b, ih a (b+1), ih (a+1) b, gate23]
    rw [twoStep, twoStep, ih x y, h x y, h x (y-1), h (x-1) y, gate23]

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem downXY (n : Nat) (x y : Int) : down n y x = down n x y := by
  unfold down
  rw [upXY n x y, upXY n x (y+1), upXY n (x+1) y, gate23]

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem upYZ (n : Nat) (x y : Int) : up n x (-x-y) = up n x y := by
  induction n generalizing x y with
  | zero =>
    by_cases h : x = 0
    · simp [up, cell, h]
    · have hz : (x == 0) = false := by simp [h]
      simp [up, cell, hz]
  | succ n ih =>
    have h (a b : Int) : down n a (-1-a-b) = down n a b := by
      unfold down
      rw [show -1-a-b+1 = -a-b by omega, ih a b,
        show -1-a-b = -a-(b+1) by omega, ih a (b+1),
        show -a-(b+1) = -(a+1)-b by omega, ih (a+1) b, gate13]
    rw [twoStep, twoStep, ih x y, show -x-y-1 = -1-x-y by omega, h x y,
      show -x-y = -1-x-(y-1) by omega, h x (y-1),
      show -1-x-(y-1) = -1-(x-1)-y by omega, h (x-1) y, gate13]

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem downYZ (n : Nat) (x y : Int) : down n x (-1-x-y) = down n x y := by
  unfold down
  rw [show -1-x-y+1 = -x-y by omega, upYZ n x y,
    show -1-x-y = -x-(y+1) by omega, upYZ n x (y+1),
    show -x-(y+1) = -(x+1)-y by omega, upYZ n (x+1) y, gate13]

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem downBridge (n : Nat) (f : Field)
    (hyp : ∀ x h : Int, W x h → f x h = up n x (h-x))
    (x h : Int) (l : h≤2*x) (r : x≤2*h+1) :
    d f x h = down n x (h-x) := by
  have b : f (x+1) (h+1) = up n (x+1) (h-x) := by
    rw [hyp (x+1) (h+1) (by unfold W;omega),show h+1-(x+1)=h-x by omega]
  have a : subs (f x h) (f x (h+1)) (x=2*h+1) = up n x (h-x) := by
    unfold subs
    split
    · rw [hyp x (h+1) (by unfold W;omega),show h+1-x = -x-(h-x) by omega,upYZ]
    · exact hyp x h (by unfold W;omega)
  have c : subs (f x (h+1)) (f (x+1) (h+1)) (h=2*x) = up n x (h-x+1) := by
    unfold subs
    split
    · rw [b,show h-x=x by omega,upXY n x (x+1)]
    · rw [hyp x (h+1) (by unfold W;omega),show h+1-x=h-x+1 by omega]
  rw [d,a,c,b]
  rfl

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem fromOrigin (n : Nat) : ∀ x h : Int, W x h →
    state n x h = up n x (h-x) := by
  induction n with
  | zero =>
    intro x h _
    by_cases z : x=0
    · simp [state,up,cell,z]
    · have zz : (x==0) = false := by simp [z]
      simp [state,up,cell,zz]
  | succ n ih =>
    intro x h w
    have l := w.1
    have r := w.2
    have a := downBridge n _ ih x h l (by omega)
    have c : subs (d (state n) x (h-1)) (d (state n) x h)
        (x=2*h) = down n x (h-x-1) := by
      unfold subs
      split
      · rw [a,show h-x-1 = -1-x-(h-x) by omega,downYZ]
      · rw [downBridge n _ ih x (h-1) (by omega) (by omega),show h-1-x=h-x-1 by omega]
    have b : subs (d (state n) (x-1) (h-1))
        (subs (d (state n) x (h-1)) (d (state n) x h) (x=2*h))
        (h=2*x) = down n (x-1) (h-x) := by
      rw [c]
      unfold subs
      split
      · rw [show h-x=x by omega,downXY n x (x-1)]
      · rw [downBridge n _ ih (x-1) (h-1) (by omega) (by omega),show h-1-(x-1)=h-x by omega]
    rw [state,step,if_pos w,ih x h w,b,c,a,twoStep]
    rfl

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem geometry : H3 := by
  let f := fun (n : Nat) (x h : Int) =>
    if h ≤ 2*x ∧ x ≤ 2*h then cell (2*n) .up x (h-x) else false
  have eq (n : Nat) (x h : Int) : f n x h = state n x h := by
    unfold f
    by_cases c : h ≤ 2*x ∧ x ≤ 2*h
    · rw [if_pos c]
      exact (fromOrigin n x h c).symm
    · rw [if_neg c,exterior n x h c]
  refine ⟨downEven,?_⟩
  intro n m x h same
  change f (n+1) x h = f (m+1) x h
  rw [eq,eq,state,state]
  apply locality
  intro a b g
  rw [← eq,← eq]
  exact same a b g

end OMA.R_oeis_a384193_R1.Geometry

theorem OMA.solution : OMA.R_oeis_a384193_R1.H3 := OMA.R_oeis_a384193_R1.Geometry.geometry
