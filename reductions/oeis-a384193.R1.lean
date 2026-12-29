import OMAStatements.S_oeis_a384193
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Periodic

/- Paul Cousin, OEIS A384193. The even-time parity observation appears
   in the discussion on lefttosolve2/open-math-agents PR 187585.

   The finite observations concern the actual automaton. Here n counts
   pairs of steps and h = x + y. Restrict to the sector h ≤ 2x, x ≤ 2h.
   A site has a joint period on its seven-site neighbourhood, but different
   centres need not use the same period. The 258-frame snapshots below
   end before the requested row. Their diagonal phases predict the interior.
   The exposed end of the diagonal is read directly. -/
namespace OMA.R_oeis_a384193_R1
open OMA.S_oeis_a384193

/-- Numerical certificate with three witnesses against proper cyclic periods. -/
def H1 : Prop :=
  let f := fun (n : Nat) (x h : Int) =>
    if h ≤ 2*x ∧ x ≤ 2*h then cell (2*n) .up x (h-x) else false
  let near := fun (x h a b : Int) =>
    x-1 ≤ a ∧ a ≤ x+1 ∧ h-1 ≤ b ∧ b ≤ h+1 ∧ x-h-1 ≤ a-b ∧ a-b ≤ x-h+1
  ∃ w : Nat → Bool,
  let core := fun (n : Nat) (r : Int) =>
    ∀ x h : Int, (h ≤ 2*x ∧ x ≤ 2*h) →
      ((n:Int)+(x-h) ≤ 73061 ∧ (n:Int)+(h-x) ≤ 73061) →
      max (x+3073) (h+12289) ≤ r →
      ∃ q : Nat, 0 < q ∧ q ≤ 130 ∧
        (∀ a b : Int, near x h a b → ∀ i : Nat, i+q < 258 →
          f (n+(i+q)) a b = f (n+i) a b) ∧
        (x=h → f (n+(73061-n)%q) x h = w x.toNat)
  core 72704 72704 ∧
    (∀ x : Int, 59488 ≤ x → x ≤ 73061 → f 73061 x x = w x.toNat) ∧
    (∀ i : Nat, i < 30720 → w (8311+30720+i) = w (8311+i)) ∧
    w 23672 ≠ w 8312 ∧ w 19131 ≠ w 8891 ∧ w 14573 ≠ w 8429

/-- Local propagation of the phase prediction on a shrinking region. -/
def H2 : Prop :=
  let near := fun (x h a b : Int) =>
    x-1 ≤ a ∧ a ≤ x+1 ∧ h-1 ≤ b ∧ b ≤ h+1 ∧ x-h-1 ≤ a-b ∧ a-b ≤ x-h+1
  ∀ f : Nat → Int → Int → Bool,
  (∀ (n : Nat) (x h : Int), ¬ (h ≤ 2*x ∧ x ≤ 2*h) → f n x h = false) →
  (∀ (n m : Nat) (x h : Int), (∀ a b : Int, near x h a b → f n a b = f m a b) →
    f (n+1) x h = f (m+1) x h) →
  ∀ w : Nat → Bool,
  let core := fun (n : Nat) (r : Int) =>
    ∀ x h : Int, (h ≤ 2*x ∧ x ≤ 2*h) →
      ((n:Int)+(x-h) ≤ 73061 ∧ (n:Int)+(h-x) ≤ 73061) →
      max (x+3073) (h+12289) ≤ r →
      ∃ q : Nat, 0 < q ∧ q ≤ 130 ∧
        (∀ a b : Int, near x h a b → ∀ i : Nat, i+q < 258 →
          f (n+(i+q)) a b = f (n+i) a b) ∧
        (x=h → f (n+(73061-n)%q) x h = w x.toNat)
  ∀ (n : Nat) (r : Int), n < 73061 → core n r → core (n+1) (r-1)

/-- At even times all downward cells are off. The restricted upward
field evolves by a local rule throughout the closed sector. -/
def H3 : Prop :=
  let f := fun (n : Nat) (x h : Int) =>
    if h ≤ 2*x ∧ x ≤ 2*h then cell (2*n) .up x (h-x) else false
  let near := fun (x h a b : Int) =>
    x-1 ≤ a ∧ a ≤ x+1 ∧ h-1 ≤ b ∧ b ≤ h+1 ∧ x-h-1 ≤ a-b ∧ a-b ≤ x-h+1
  (∀ (n : Nat) (x y : Int), cell (2*n) .down x y = false) ∧
  ∀ (n m : Nat) (x h : Int), (∀ a b : Int, near x h a b → f n a b = f m a b) →
    f (n+1) x h = f (m+1) x h

open Function

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem natPeriodMod {f : ℕ → Bool} {m n : ℕ} (hm : Periodic f m)
    (hn : Periodic f n) : Periodic f (n % m) := by
  intro x
  have hd := hm.nat_mul (n / m) (x + n % m)
  simp only [Nat.cast_id] at hd
  rw [Nat.mul_comm (n / m) m, Nat.add_assoc, Nat.mod_add_div, hn x] at hd
  exact hd.symm

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem natPeriodGcd (f : ℕ → Bool) (m n : ℕ) :
    Periodic f m → Periodic f n → Periodic f (Nat.gcd m n) := by
  induction m, n using Nat.gcd.induction with
  | H0 n => simp
  | H1 m n _ ih =>
    intro hm hn
    rw [Nat.gcd_rec]
    exact ih (natPeriodMod hm hn) hm

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem natPeriodDvd {f : ℕ → Bool} {d m : ℕ} (hd : Periodic f d)
    (div : d ∣ m) : Periodic f m := by
  obtain ⟨k,rfl⟩ := div
  rw [Nat.mul_comm]
  exact hd.nat_mul k

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem periods61440 {f : ℕ → Bool} {d : ℕ} (hd : Periodic f d)
    (hdiv : d ∣ 61440) (hlt : d < 61440) :
    Periodic f 30720 ∨ Periodic f 20480 ∨ Periodic f 12288 := by
  obtain ⟨k,hk⟩ := hdiv
  have hk1 : k ≠ 1 := by
    intro he
    rw [he, Nat.mul_one] at hk
    omega
  obtain ⟨p,hp,hpk⟩ := Nat.exists_prime_and_dvd hk1
  have hpd : p * d ∣ 61440 := by
    rw [hk, Nat.mul_comm p d]
    exact Nat.mul_dvd_mul_left d hpk
  have hpc : p ∣ (2^12 * 3 * 5 : ℕ) := by
    have hh : p ∣ 61440 := dvd_trans (dvd_mul_right p d) hpd
    exact hh
  have hdv := Nat.dvd_div_of_mul_dvd hpd
  rcases hp.dvd_mul.mp hpc with h | h
  · rcases hp.dvd_mul.mp h with ht | ht
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp
        (hp.dvd_of_dvd_pow ht)
      subst p
      exact Or.inl (natPeriodDvd hd hdv)
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp ht
      subst p
      exact Or.inr (Or.inl (natPeriodDvd hd hdv))
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h
    subst p
    exact Or.inr (Or.inr (natPeriodDvd hd hdv))

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem primitive (b : Nat → Bool)
    (d2 : b (3+30720) ≠ b 3) (d3 : b (1161+20480) ≠ b 1161)
    (d5 : b (237+12288) ≠ b 237)
    (k : Nat) (hk : 0 < k) (hu : k < 61440) :
    ∃ i : Nat, i < 61440 ∧ b ((i+k)%61440) ≠ b i := by
  let rot := fun i : Nat => b (i%61440)
  by_contra hn
  have hp : Periodic rot k := by
    intro i
    have h : b ((i%61440+k)%61440) = b (i%61440) := by
      by_contra hf
      exact hn ⟨i%61440,Nat.mod_lt _ (by decide),hf⟩
    simpa only [rot,Nat.mod_add_mod] using h
  have h0 : Periodic rot 61440 := by
    intro i
    simp only [rot,Nat.add_mod_right]
  have g := natPeriodGcd rot k 61440 hp h0
  have le := Nat.le_of_dvd hk (Nat.gcd_dvd_left k 61440)
  rcases periods61440 g (Nat.gcd_dvd_right k 61440) (by omega) with h|h|h
  · exact d2 (h 3)
  · exact d3 (h 1161)
  · exact d5 (h 237)

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a384193.main := by
  intro data move geom
  let f := fun (n : Nat) (x h : Int) =>
    if h ≤ 2*x ∧ x ≤ 2*h then cell (2*n) .up x (h-x) else false
  let near := fun (x h a b : Int) =>
    x-1 ≤ a ∧ a ≤ x+1 ∧ h-1 ≤ b ∧ b ≤ h+1 ∧ x-h-1 ≤ a-b ∧ a-b ≤ x-h+1
  obtain ⟨w,start,tail,twins,d2,d3,d5⟩ := data
  let core := fun (n : Nat) (r : Int) =>
    ∀ x h : Int, (h ≤ 2*x ∧ x ≤ 2*h) →
      ((n:Int)+(x-h) ≤ 73061 ∧ (n:Int)+(h-x) ≤ 73061) →
      max (x+3073) (h+12289) ≤ r →
      ∃ q : Nat, 0 < q ∧ q ≤ 130 ∧
        (∀ a b : Int, near x h a b → ∀ i : Nat, i+q < 258 →
          f (n+(i+q)) a b = f (n+i) a b) ∧
        (x=h → f (n+(73061-n)%q) x h = w x.toNat)
  have outside (n : Nat) (x h : Int) (e : ¬ (h ≤ 2*x ∧ x ≤ 2*h)) :
      f n x h = false := if_neg e
  have next : ∀ (n : Nat) (r : Int), n < 73061 → core n r → core (n+1) (r-1) :=
    move f outside geom.2 w
  have iterate (k : Nat) (le : k ≤ 357) : core (72704+k) (72704-k) := by
    induction k with
    | zero => exact start
    | succ k ih =>
      rw [show (72704:Int)-↑(k+1)=72704-(k:Int)-1 by omega]
      exact next (72704+k) _ (by omega) (ih (by omega))
  have diagonal (x : Int) (hx : 0 ≤ x) (ht : x ≤ 73061) : f 73061 x x = w x.toNat := by
    by_cases e : 59488 ≤ x
    · exact tail x e ht
    obtain ⟨q,_,_,_,m⟩ := iterate 357 (by decide) x x (by omega) (by omega) (by omega)
    have u := m rfl
    rw [show 73061-(72704+357)=0 by decide, Nat.zero_mod, Nat.add_zero] at u
    exact u
  let b := fun i : Nat => sliceBit 146122 (16621+i)
  have digit (i : Nat) (hi : i < 122880) :
      b i = if i%2=0 then false else w (8311+i/2) := by
    unfold b
    rw [sliceBit]
    by_cases p : i%2=0
    · rw [if_neg (by omega : ¬(16621+i)%2=0),if_pos p]
      exact geom.1 73061 _ _
    · rw [if_pos (by omega : (16621+i)%2=0),if_neg p]
      let x : Int := ↑((16621+i)/2)
      have hx : 0 ≤ x := by unfold x;omega
      have dx := diagonal x hx (by unfold x;omega)
      unfold f at dx
      rw [if_pos (by omega : x ≤ 2*x ∧ x ≤ 2*x),Int.sub_self,
        show x.toNat = 8311+i/2 by unfold x;omega] at dx
      exact dx
  refine ⟨146122,16621,61440,by decide,by decide,by decide,by decide,?_,?_⟩
  · intro i hi
    rw [Nat.add_assoc]
    change b (61440+i) = b i
    rw [digit _ (by omega),digit _ (by omega),show (61440+i)%2=i%2 by omega]
    split
    · rfl
    · rw [show 8311+(61440+i)/2=8311+30720+i/2 by omega]
      exact twins _ (by omega)
  · apply primitive b
    · rw [digit _ (by decide),digit _ (by decide)]
      exact d2
    · rw [digit _ (by decide),digit _ (by decide)]
      exact d3
    · rw [digit _ (by decide),digit _ (by decide)]
      exact d5

end OMA.R_oeis_a384193_R1
