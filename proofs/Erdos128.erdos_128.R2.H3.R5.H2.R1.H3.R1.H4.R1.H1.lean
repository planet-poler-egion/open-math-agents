import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.SplitIfs
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Basic

/-!
# A sparse fractional half on models 8, 9 from the terminal list

The proof handles all nonnegative real weights of total mass one satisfying
the independent-set cap. The other obstruction hypotheses are not needed.
Two orbit maxima break symmetries. A complete tree of sign decisions then
covers the chamber. At each leaf a nonnegative combination of policy
margins, products of known nonnegative forms and squares is checked by the
kernel in packed integer arithmetic. There is no dependency on the optimizer.

The host list is from damred (#384102). The verifier adapts the 13-site
certificate code in #388152 (planet-poler-egion), following DonnieFi's Vega
work (#261787), which credits W22Vega13. Reused material is from
lefttosolve2/open-math-agents, Apache-2.0, copyright 2026 Guillaume Baud
and the Left to Solve contributors. The host data, search transcripts,
orientation comparisons and direct proofs for real weights are specific
to the present models.
-/

/- Arithmetic framework reused from the public Vega proof PR #261787, Apache-2.0. Packed width changed from 56 to 224. The certificate is for a different graph. -/
/-!
Packed certificate arithmetic adapted from W22Vega13 in
proofs/Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.lean
(open-math-agents, Apache-2.0, revision db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23).
The witness normalization, mixture rule and half-selector decoder below
also handle variable mass; no hypotheses of the sibling step are used.
-/
namespace H1Mix.AffineSelectors
open scoped BigOperators
variable {V : Type*} [Fintype V]
noncomputable def line (A : V → V → ℤ) (w : V → ℝ) (i : V) : ℝ :=
  ∑ j, (A i j : ℝ) * w j
noncomputable def energy (R : V → V → Prop) [DecidableRel R] (s : V → ℝ) : ℝ :=
  ∑ i, ∑ j, if R i j then s i * s j else 0
theorem energy_div (R : V → V → Prop) [DecidableRel R] (L : V → ℝ) (D : ℝ) :
    energy R (fun i => L i / D) = energy R L / D ^ 2 := by
  unfold energy
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, div_mul_div_comm, pow_two]
  · simp only [if_neg h, zero_div]
end H1Mix.AffineSelectors
namespace H1Mix.PackedRadix
abbrev Coeff (n : ℕ) := Fin n → ℤ
def pack (base : ℤ) : {n : ℕ} → Coeff n → ℤ
  | 0, _ => 0
  | _ + 1, f => f 0 + base * pack base (fun i => f i.succ)
theorem pack_add (base : ℤ) {n : ℕ} (f g : Coeff n) :
    pack base (fun i => f i + g i) = pack base f + pack base g := by
  induction n with
  | zero => simp only [pack, add_zero]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    ring
theorem pack_zero (base : ℤ) (n : ℕ) : pack base (fun _ : Fin n => (0 : ℤ)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pack, ih, mul_zero, add_zero]
def checkGuards (base guard : ℤ) : ℕ → ℤ → Bool
  | 0, _ => true
  | n + 1, value => decide (guard ≤ value % base) && checkGuards base guard n (value / base)
theorem checkGuards_sound (base guard : ℤ) {n : ℕ} (f : Coeff n)
    (hb : 0 < base) (hbound : ∀ i, 0 ≤ guard + f i ∧ guard + f i < base)
    (hc : checkGuards base guard n (pack base (fun i => guard + f i)) = true) :
    ∀ i, 0 ≤ f i := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    let tail : Coeff n := fun i => f i.succ
    let tv : ℤ := pack base (fun i => guard + tail i)
    change (decide (guard ≤ (guard + f 0 + base * tv) % base) &&
      checkGuards base guard n ((guard + f 0 + base * tv) / base)) = true at hc
    obtain ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp hc
    have hh : 0 ≤ f 0 := by
      have hh' := of_decide_eq_true hhead
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (hbound 0).1 (hbound 0).2] at hh'
      linarith
    have hq : (guard + f 0 + base * tv) / base = tv := by
      rw [Int.add_mul_ediv_left _ _ (ne_of_gt hb),
        Int.ediv_eq_zero_of_lt (hbound 0).1 (hbound 0).2, zero_add]
    rw [hq] at htail
    have htail' : ∀ i, 0 ≤ tail i := ih tail (fun i => hbound i.succ) htail
    exact Fin.cases hh (fun i => htail' i)
end H1Mix.PackedRadix
namespace H1Mix.QuadraticCertificate
open scoped BigOperators
abbrev Linear (n : ℕ) := Fin n → ℤ
abbrev Quadratic (n : ℕ) := Fin n → Fin n → ℤ
noncomputable def evalLinear {n : ℕ} (l : Linear n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (l i : ℝ) * x i
noncomputable def eval {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (q i j : ℝ) * x i * x j
def add {n : ℕ} (q r : Quadratic n) : Quadratic n := fun i j => q i j + r i j
def sub {n : ℕ} (q r : Quadratic n) : Quadratic n := fun i j => q i j - r i j
def scale {n : ℕ} (a : ℕ) (q : Quadratic n) : Quadratic n := fun i j => (a : ℤ) * q i j
def transpose {n : ℕ} (q : Quadratic n) : Quadratic n := fun i j => q j i
def outer {n : ℕ} (l m : Linear n) : Quadratic n := fun i j => l i * m j
theorem eval_add {n : ℕ} (q r : Quadratic n) (x : Fin n → ℝ) :
    eval (add q r) x = eval q x + eval r x := by
  simp only [eval, add, Int.cast_add, add_mul, Finset.sum_add_distrib]
theorem eval_sub {n : ℕ} (q r : Quadratic n) (x : Fin n → ℝ) :
    eval (sub q r) x = eval q x - eval r x := by
  simp only [eval, sub, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
theorem eval_scale {n : ℕ} (a : ℕ) (q : Quadratic n) (x : Fin n → ℝ) :
    eval (scale a q) x = (a : ℝ) * eval q x := by
  simp only [eval, scale, Int.cast_mul, Int.cast_natCast, mul_assoc, Finset.mul_sum]
theorem eval_transpose {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ) :
    eval (transpose q) x = eval q x := by
  unfold eval transpose
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
theorem eval_outer {n : ℕ} (l m : Linear n) (x : Fin n → ℝ) :
    eval (outer l m) x = evalLinear l x * evalLinear m x := by
  calc
    _ = ∑ i, ∑ j, ((l i : ℝ) * x i) * ((m j : ℝ) * x j) := by
      unfold eval outer
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Int.cast_mul]
      ring
    _ = _ := by
      unfold evalLinear
      symm
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
theorem eval_nonneg_of_coefficients {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hq : ∀ i j, 0 ≤ q i j) : 0 ≤ eval q x := by
  unfold eval
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (mul_nonneg (Int.cast_nonneg (hq i j)) (hx i)) (hx j)
theorem eval_nonneg_of_symmetric_coefficients {n : ℕ}
    (q : Quadratic n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hq : ∀ i j, i ≤ j → 0 ≤ q i j + q j i) : 0 ≤ eval q x := by
  have hall (i j : Fin n) : 0 ≤ q i j + q j i := by
    by_cases hij : i ≤ j
    · exact hq i j hij
    · simpa only [add_comm] using hq j i (le_of_not_ge hij)
  have hs := eval_nonneg_of_coefficients (add q (transpose q)) x hx hall
  rw [eval_add, eval_transpose] at hs
  linarith
def combination {n : ℕ} (terms : List (ℕ × Quadratic n)) : Quadratic n :=
  fun i j => (terms.map fun t => (t.1 : ℤ) * t.2 i j).sum
theorem combination_cons {n : ℕ} (t : ℕ × Quadratic n)
    (terms : List (ℕ × Quadratic n)) :
    combination (t :: terms) = add (scale t.1 t.2) (combination terms) := by
  funext i j
  simp only [combination, List.map_cons, List.sum_cons, add, scale]
theorem eval_combination {n : ℕ} (terms : List (ℕ × Quadratic n)) (x : Fin n → ℝ) :
    eval (combination terms) x = (terms.map fun t => (t.1 : ℝ) * eval t.2 x).sum := by
  induction terms with
  | nil =>
    simp only [combination, List.map_nil, List.sum_nil, eval, Int.cast_zero,
      zero_mul, Finset.sum_const_zero]
  | cons t terms ih =>
    rw [combination_cons, eval_add, eval_scale, ih]
    simp only [List.map_cons, List.sum_cons]
theorem eval_combination_nonneg {n : ℕ} (terms : List (ℕ × Quadratic n))
    (x : Fin n → ℝ) (ht : ∀ t ∈ terms, 0 ≤ eval t.2 x) :
    0 ≤ eval (combination terms) x := by
  rw [eval_combination]
  apply List.sum_nonneg
  intro a ha
  obtain ⟨t, ht', rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (Nat.cast_nonneg t.1) (ht t ht')
abbrev ProductTerm (m : ℕ) := ℕ × Fin m × Fin m
abbrev SquareTerm (n : ℕ) := ℕ × Linear n
def products {n m : ℕ} (forms : Fin m → Linear n)
    (terms : List (ProductTerm m)) : Quadratic n :=
  combination (terms.map fun t => (t.1, outer (forms t.2.1) (forms t.2.2)))
def squares {n : ℕ} (terms : List (SquareTerm n)) : Quadratic n :=
  combination (terms.map fun t => (t.1, outer t.2 t.2))
def generators {n m : ℕ} (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) : Quadratic n :=
  add (add (products forms pt) (squares st)) (scale d density)
theorem eval_products_nonneg {n m : ℕ} (forms : Fin m → Linear n)
    (terms : List (ProductTerm m)) (x : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ evalLinear (forms i) x) : 0 ≤ eval (products forms terms) x := by
  apply eval_combination_nonneg
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  rw [eval_outer]
  exact mul_nonneg (hf u.2.1) (hf u.2.2)
theorem eval_squares_nonneg {n : ℕ} (terms : List (SquareTerm n))
    (x : Fin n → ℝ) : 0 ≤ eval (squares terms) x := by
  apply eval_combination_nonneg
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  rw [eval_outer]
  exact mul_self_nonneg _
theorem eval_generators_nonneg {n m : ℕ} (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) (x : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ evalLinear (forms i) x) (hd : 0 ≤ eval density x) :
    0 ≤ eval (generators forms pt st d density) x := by
  rw [generators, eval_add, eval_add, eval_scale]
  exact add_nonneg (add_nonneg (eval_products_nonneg forms pt x hf)
    (eval_squares_nonneg st x)) (mul_nonneg (Nat.cast_nonneg d) hd)
end H1Mix.QuadraticCertificate
namespace H1Mix.AffineEnergy
open scoped BigOperators
open H1Mix.QuadraticCertificate
open H1Mix.AffineSelectors
def sumMatrices {K : Type*} {n : ℕ} (s : Finset K) (f : K → Quadratic n) : Quadratic n :=
  fun i j => ∑ k ∈ s, f k i j
theorem eval_sumMatrices {K : Type*} {n : ℕ} (s : Finset K) (f : K → Quadratic n)
    (x : Fin n → ℝ) : eval (sumMatrices s f) x = ∑ k ∈ s, eval (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sumMatrices, Finset.sum_empty, eval, Int.cast_zero, zero_mul, Finset.sum_const_zero]
  | @insert k s hk ih =>
    have hi : sumMatrices (insert k s) f = add (f k) (sumMatrices s f) := by
      funext i j
      simp only [sumMatrices, add, Finset.sum_insert hk]
    rw [hi, eval_add, ih, Finset.sum_insert hk]
def pullback {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (A : Quadratic n) :
    Quadratic n :=
  sumMatrices Finset.univ (fun i => sumMatrices Finset.univ (fun j =>
    if R i j then outer (A i) (A j) else (fun _ _ => 0)))
theorem eval_pullback {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (A : Quadratic n) (x : Fin n → ℝ) : eval (pullback R A) x = energy R (line A x) := by
  unfold pullback energy
  rw [eval_sumMatrices]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_sumMatrices]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, eval_outer, line, evalLinear]
  · simp only [if_neg h, eval, Int.cast_zero, zero_mul, Finset.sum_const_zero]
end H1Mix.AffineEnergy
namespace H1Mix
def z13 (f : Fin 13 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12
theorem z13_eq (f : Fin 13 → ℤ) : z13 f = ∑ i, f i := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, z13, ← add_assoc]
  rfl
end H1Mix

namespace H1Mix.AffineCoeffBound
open scoped BigOperators
open QuadraticCertificate AffineEnergy
abbrev Cap (q : Quadratic 13) (b : ℤ) := ∀ i j, |q i j| ≤ b
def linNorm (l : Linear 13) : ℤ := z13 fun i => |l i|
def matNorm (A : Quadratic 13) : ℤ := z13 fun i => linNorm (A i)
theorem norm_nonneg (l : Linear 13) : 0 ≤ linNorm l := by
  rw [linNorm, z13_eq]
  exact Finset.sum_nonneg fun i _ => abs_nonneg (l i)
theorem entry_le (l : Linear 13) (i : Fin 13) : |l i| ≤ linNorm l := by
  rw [linNorm, z13_eq]
  exact Finset.single_le_sum (fun k _ => abs_nonneg (l k)) (Finset.mem_univ i)
theorem cap_outer (l m : Linear 13) : Cap (outer l m) (linNorm l * linNorm m) := by
  intro i j
  rw [outer, abs_mul]
  exact mul_le_mul (entry_le l i) (entry_le m j) (abs_nonneg _) (norm_nonneg l)
theorem cap_add {a b : ℤ} {q r : Quadratic 13} (hq : Cap q a) (hr : Cap r b) :
    Cap (add q r) (a+b) := fun i j => (abs_add_le _ _).trans (add_le_add (hq i j) (hr i j))
theorem cap_sub {a b : ℤ} {q r : Quadratic 13} (hq : Cap q a) (hr : Cap r b) :
    Cap (sub q r) (a+b) := by
  intro i j
  change |q i j - r i j| ≤ a + b
  have h := abs_sub_le (q i j) 0 (r i j)
  simp only [sub_zero, zero_sub, abs_neg] at h
  exact h.trans (add_le_add (hq i j) (hr i j))
theorem cap_scale {b : ℤ} {q : Quadratic 13} (a : ℕ) (hq : Cap q b) :
    Cap (scale a q) ((a : ℤ)*b) := by
  intro i j
  unfold scale
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg a)]
  exact mul_le_mul_of_nonneg_left (hq i j) (Int.natCast_nonneg a)
theorem cap_sum {K : Type*} (s : Finset K) (f : K → Quadratic 13) (b : K → ℤ)
    (h : ∀ k ∈ s, Cap (f k) (b k)) : Cap (sumMatrices s f) (∑ k ∈ s, b k) := by
  intro i j
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => h k hk i j)
theorem cap_pull (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Quadratic 13) :
    Cap (pullback R A) ((matNorm A)^2) := by
  have he : (matNorm A)^2 = ∑ i, ∑ j, linNorm (A i) * linNorm (A j) := by
    simp only [matNorm, z13_eq, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [he]
  apply cap_sum
  intro i _
  apply cap_sum
  intro j _
  by_cases h : R i j
  · simp only [if_pos h]
    exact cap_outer _ _
  · simp only [if_neg h]
    intro _ _
    simpa only [abs_zero] using mul_nonneg (norm_nonneg (A i)) (norm_nonneg (A j))
theorem cap_combination {K : Type*} (ts : List K) (a : K → ℕ) (q : K → Quadratic 13) (b : K → ℤ)
    (h : ∀ t ∈ ts, Cap (q t) (b t)) :
    Cap (combination (ts.map fun v => (a v,q v))) ((ts.map fun v => (a v : ℤ)*b v).sum) := by
  induction ts with
  | nil => intro i j; simp only [List.map_nil, List.sum_nil, combination, abs_zero, le_refl]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, combination_cons]
    exact cap_add (cap_scale _ (h t List.mem_cons_self)) (ih fun u hu => h u (List.mem_cons_of_mem t hu))
def genBound {m : ℕ} (forms : Fin m → Linear 13) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (B : ℤ) : ℤ :=
  (pt.map (fun t => (t.1:ℤ)*(linNorm (forms t.2.1)*linNorm (forms t.2.2)))).sum +
  (st.map (fun t => (t.1:ℤ)*(linNorm t.2*linNorm t.2))).sum + (d:ℤ)*B
theorem cap_generators {m : ℕ} (forms : Fin m → Linear 13) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (density : Quadratic 13) (B : ℤ) (hd : Cap density B) :
    Cap (generators forms pt st d density) (genBound forms pt st d B) := by
  apply cap_add _ (cap_scale d hd)
  apply cap_add
  · exact cap_combination pt Prod.fst (fun t => outer (forms t.2.1) (forms t.2.2))
      (fun t => linNorm (forms t.2.1) * linNorm (forms t.2.2)) (fun _ _ => cap_outer _ _)
  · exact cap_combination st Prod.fst (fun t => outer t.2 t.2)
      (fun t => linNorm t.2 * linNorm t.2) (fun _ _ => cap_outer _ _)
end H1Mix.AffineCoeffBound

namespace H1Mix.SidonPacking
open scoped BigOperators
abbrev Q := QuadraticCertificate.Quadratic 13
abbrev L := QuadraticCertificate.Linear 13
def mark : Fin 13 → ℕ := ![0, 7, 8, 17, 21, 36, 47, 63, 69, 81, 101, 104, 106]
theorem mark_le (i : Fin 13) : mark i ≤ 106 := by revert i; decide
def slot (i j : Fin 13) : Fin 213 :=
  ⟨mark i + mark j, by have hi := mark_le i; have hj := mark_le j; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem marks_sidon : ∀ i j a b : Fin 13,
    mark i + mark j = mark a + mark b → (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  decide +kernel
theorem slot_eq_iff (i j a b : Fin 13) :
    slot i j = slot a b ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  constructor
  · intro h
    exact marks_sidon i j a b (congrArg Fin.val h)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · apply Fin.ext
      exact Nat.add_comm _ _
def coefficients (q : Q) (k : Fin 213) : ℤ :=
  ∑ i, ∑ j, if k = slot i j then q i j else 0
def linearValue (base : ℤ) (l : L) : ℤ := z13 fun i => l i * base ^ mark i
def matrixValue (base : ℤ) (q : Q) : ℤ := ∑ i, ∑ j, q i j * base ^ (mark i + mark j)
theorem pack_single (base : ℤ) {n : ℕ} (k : Fin n) (v : ℤ) :
    PackedRadix.pack base (fun i => if i = k then v else 0) = v * base ^ k.val := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [PackedRadix.pack, Fin.succ_ne_zero, ↓reduceIte,
        PackedRadix.pack_zero, mul_zero, add_zero, Fin.val_zero, pow_zero, mul_one]
    · have hz : (0 : Fin (n + 1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
      simp only [PackedRadix.pack, if_neg hz, zero_add, Fin.succ_inj,
        ih, Fin.val_succ, pow_succ]
      ring
theorem pack_sum (base : ℤ) {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → PackedRadix.Coeff n) :
    PackedRadix.pack base (fun i => ∑ a ∈ s, f a i) =
      ∑ a ∈ s, PackedRadix.pack base (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, PackedRadix.pack_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [PackedRadix.pack_add, ih]
theorem pack_coefficients (base : ℤ) (q : Q) :
    PackedRadix.pack base (coefficients q) = matrixValue base q := by
  unfold coefficients matrixValue
  rw [pack_sum]
  simp_rw [pack_sum, pack_single]
  rfl
theorem matrixValue_outer (base : ℤ) (l m : L) :
    matrixValue base (QuadraticCertificate.outer l m) = linearValue base l * linearValue base m := by
  unfold matrixValue linearValue QuadraticCertificate.outer
  simp only [z13_eq]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring
theorem pack_outer (base : ℤ) (l m : L) :
    PackedRadix.pack base (coefficients (QuadraticCertificate.outer l m)) =
      linearValue base l * linearValue base m := by
  rw [pack_coefficients, matrixValue_outer]
theorem coefficients_slot (q : Q) (i j : Fin 13) :
    coefficients q (slot i j) = if i = j then q i i else q i j + q j i := by
  by_cases hdiag : i = j
  · subst j
    have he (a b : Fin 13) :
        (if slot i i = slot a b then q a b else 0) =
          if a = i then (if b = i then q i i else 0) else 0 := by
      by_cases ha : a = i
      · subst a
        by_cases hb : b = i
        · subst b; simp
        · simp [slot_eq_iff, hb, Ne.symm hb]
      · by_cases hb : b = i
        · subst b; simp [slot_eq_iff, ha, Ne.symm ha]
        · simp [slot_eq_iff, ha, Ne.symm ha, Ne.symm hb]
    unfold coefficients
    simp_rw [he]
    simp
  · have he (a b : Fin 13) :
        (if slot i j = slot a b then q a b else 0) =
          (if a = i then (if b = j then q i j else 0) else 0) +
          (if a = j then (if b = i then q j i else 0) else 0) := by
      by_cases hai : a = i <;> by_cases haj : a = j <;>
        by_cases hbi : b = i <;> by_cases hbj : b = j <;>
        simp_all [slot_eq_iff, eq_comm]
    unfold coefficients
    simp_rw [he, Finset.sum_add_distrib]
    simp [hdiag]
end H1Mix.SidonPacking

namespace H1Mix.AffinePackedValue
open scoped BigOperators
open QuadraticCertificate AffineEnergy SidonPacking
theorem mv_add (base : ℤ) (q r : Q) :
    matrixValue base (add q r) = matrixValue base q + matrixValue base r := by
  simp only [matrixValue, add, add_mul, Finset.sum_add_distrib]
theorem mv_sub (base : ℤ) (q r : Q) :
    matrixValue base (sub q r) = matrixValue base q - matrixValue base r := by
  simp only [matrixValue, sub, sub_mul, Finset.sum_sub_distrib]
theorem mv_scale (base : ℤ) (a : ℕ) (q : Q) :
    matrixValue base (scale a q) = (a : ℤ) * matrixValue base q := by
  simp only [matrixValue, scale, mul_assoc, Finset.mul_sum]
theorem mv_sum {K : Type*} (base : ℤ) (s : Finset K) (f : K → Q) :
    matrixValue base (sumMatrices s f) = ∑ k ∈ s, matrixValue base (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [matrixValue, sumMatrices, Finset.sum_empty, zero_mul, Finset.sum_const_zero]
  | @insert k s hk ih =>
    have he : sumMatrices (insert k s) f = add (f k) (sumMatrices s f) := by
      funext i j
      simp only [sumMatrices, add, Finset.sum_insert hk]
    rw [he, mv_add, ih, Finset.sum_insert hk]
def policyVal (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Q) : ℤ :=
  z13 fun i => z13 fun j => if R i j then linearValue base (A i) * linearValue base (A j) else 0
theorem mv_pull (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Q) :
    matrixValue base (pullback R A) = policyVal base R A := by
  unfold pullback policyVal
  simp only [z13_eq]
  rw [mv_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mv_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, matrixValue_outer]
  · simp only [if_neg h, matrixValue, zero_mul, Finset.sum_const_zero]
theorem mv_combination (base : ℤ) (ts : List (ℕ × Q)) :
    matrixValue base (combination ts) = (ts.map (fun t => (t.1 : ℤ) * matrixValue base t.2)).sum := by
  induction ts with
  | nil => simp only [combination, matrixValue, List.map_nil, List.sum_nil, zero_mul, Finset.sum_const_zero]
  | cons t ts ih =>
    rw [combination_cons, mv_add, mv_scale, ih]
    simp only [List.map_cons, List.sum_cons]
def genVal {m : ℕ} (base : ℤ) (forms : Fin m → L) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (densityValue : ℤ) : ℤ :=
  (pt.map (fun t => (t.1 : ℤ) * (linearValue base (forms t.2.1) * linearValue base (forms t.2.2)))).sum +
  (st.map (fun t => (t.1 : ℤ) * (linearValue base t.2 * linearValue base t.2))).sum +
  (d : ℤ) * densityValue
theorem mv_generators {m : ℕ} (base : ℤ) (forms : Fin m → L) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (density : Q) :
    matrixValue base (generators forms pt st d density) =
      genVal base forms pt st d (matrixValue base density) := by
  simp only [generators, products, squares, genVal, mv_add, mv_scale, mv_combination,
    List.map_map, Function.comp_def, matrixValue_outer]
end H1Mix.AffinePackedValue

namespace H1Mix.PackedGuardMask
def mask (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ bits + 2 ^ (bits + 1) * mask bits n
theorem guard_lt_base (bits : ℕ) : (2 : ℕ) ^ bits < 2 ^ (bits + 1) := by
  have h : 0 < (2 : ℕ) ^ bits := Nat.pow_pos (by decide)
  rw [pow_succ]
  omega
theorem mask_mod (bits n : ℕ) : mask bits (n + 1) % 2 ^ (bits + 1) = 2 ^ bits := by
  rw [mask, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (guard_lt_base bits)]
theorem mask_div (bits n : ℕ) : mask bits (n + 1) / 2 ^ (bits + 1) = mask bits n := by
  rw [mask, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt (guard_lt_base bits), Nat.zero_add]
theorem mask_implies_guards (bits n value : ℕ)
    (hm : value &&& mask bits n = mask bits n) :
    PackedRadix.checkGuards ((2 : ℕ) ^ (bits + 1) : ℕ) ((2 : ℕ) ^ bits : ℕ)
      n (value : ℤ) = true := by
  induction n generalizing value with
  | zero => rfl
  | succ n ih =>
    have head := congrArg (fun z : ℕ => z % 2 ^ (bits + 1)) hm
    change (value &&& mask bits (n + 1)) % 2 ^ (bits + 1) =
      mask bits (n + 1) % 2 ^ (bits + 1) at head
    rw [Nat.and_mod_two_pow, mask_mod] at head
    have hhead : 2 ^ bits ≤ value % 2 ^ (bits + 1) := by
      rw [← head]
      exact Nat.and_le_left
    have tail := congrArg (fun z : ℕ => z >>> (bits + 1)) hm
    change (value &&& mask bits (n + 1)) >>> (bits + 1) =
      mask bits (n + 1) >>> (bits + 1) at tail
    rw [Nat.shiftRight_and_distrib] at tail
    simp only [Nat.shiftRight_eq_div_pow, mask_div] at tail
    have ht := ih (value / 2 ^ (bits + 1)) tail
    rw [PackedRadix.checkGuards]
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      exact_mod_cast hhead
    · simpa only [Int.natCast_ediv] using ht
def check (bits n : ℕ) (value : ℤ) : Bool :=
  decide (0 ≤ value) && decide (value.toNat &&& mask bits n = mask bits n)
theorem check_sound (bits n : ℕ) (value : ℤ) (hc : check bits n value = true) :
    PackedRadix.checkGuards ((2 : ℕ) ^ (bits + 1) : ℕ) ((2 : ℕ) ^ bits : ℕ) n value = true := by
  obtain ⟨hv', hm'⟩ := Bool.and_eq_true_iff.mp hc
  have hv : 0 ≤ value := of_decide_eq_true hv'
  have hm : value.toNat &&& mask bits n = mask bits n := of_decide_eq_true hm'
  have h := mask_implies_guards bits n value.toNat hm
  rwa [Int.toNat_of_nonneg hv] at h
end H1Mix.PackedGuardMask

namespace H1Mix.FastPacked
def guard (bits : ℕ) : ℤ := ((2 : ℕ) ^ bits : ℕ)
def base (bits : ℕ) : ℤ := ((2 : ℕ) ^ (bits + 1) : ℕ)
end H1Mix.FastPacked
namespace H1Mix.SidonResidual
open SidonPacking
theorem coefficient_bounds (M : ℤ) (q : Q) (hM : 0 ≤ M)
    (hEntries : ∀ i j, -M ≤ q i j ∧ q i j ≤ M) (k : Fin 213) :
    -(2*M) ≤ coefficients q k ∧ coefficients q k ≤ 2*M := by
  by_cases h : ∃ (i j : Fin 13), k = slot i j
  · obtain ⟨i, j, rfl⟩ := h
    rw [coefficients_slot]
    by_cases hdiag : i = j
    · subst j
      simp only [if_true]
      have hb := hEntries i i
      omega
    · simp only [if_neg hdiag]
      have hb := hEntries i j
      have hb' := hEntries j i
      omega
  · have empty (i j : Fin 13) : k ≠ slot i j := fun he => h ⟨i, j, he⟩
    simp only [coefficients, if_neg (empty _ _), Finset.sum_const_zero]
    omega
theorem pack_constant_guard (bits n : ℕ) :
    PackedRadix.pack (FastPacked.base bits) (fun _ : Fin n => FastPacked.guard bits) =
      (PackedGuardMask.mask bits n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change FastPacked.guard bits + FastPacked.base bits *
      PackedRadix.pack (FastPacked.base bits) (fun _ : Fin n => FastPacked.guard bits) = _
    rw [ih, PackedGuardMask.mask]
    simp only [Nat.cast_add, Nat.cast_mul, FastPacked.guard, FastPacked.base]
def maskedValue (bits : ℕ) (q : Q) : ℤ :=
  (PackedGuardMask.mask bits 213 : ℤ) + matrixValue (FastPacked.base bits) q
theorem eval_nonneg_of_mask (bits : ℕ) (M : ℤ) (q : Q) (hM : 0 ≤ M)
    (hEntries : ∀ i j, -M ≤ q i j ∧ q i j ≤ M)
    (hGuard : 2*M < FastPacked.guard bits)
    (hMask : PackedGuardMask.check bits 213 (maskedValue bits q) = true)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ QuadraticCertificate.eval q x := by
  have hb : FastPacked.base bits = 2 * FastPacked.guard bits := by
    simp only [FastPacked.base, FastPacked.guard, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hbase : 0 < FastPacked.base bits := by rw [hb]; omega
  have he : PackedRadix.pack (FastPacked.base bits)
      (fun k => FastPacked.guard bits + coefficients q k) = maskedValue bits q := by
    calc
      _ = PackedRadix.pack (FastPacked.base bits) (fun _ : Fin 213 => FastPacked.guard bits) +
          PackedRadix.pack (FastPacked.base bits) (coefficients q) :=
        PackedRadix.pack_add _ _ _
      _ = _ := by rw [pack_constant_guard, pack_coefficients]; rfl
  have hc := PackedGuardMask.check_sound bits 213 (maskedValue bits q) hMask
  have hn := PackedRadix.checkGuards_sound (FastPacked.base bits) (FastPacked.guard bits)
    (coefficients q) hbase (fun k => by
      have hu := coefficient_bounds M q hM hEntries k
      omega) (by rw [he]; exact hc)
  apply QuadraticCertificate.eval_nonneg_of_symmetric_coefficients q x hx
  intro i j _
  have hpos := hn (slot i j)
  rw [coefficients_slot] at hpos
  by_cases h : i = j
  · subst j
    simp only [if_true] at hpos
    omega
  · simpa only [if_neg h] using hpos
end H1Mix.SidonResidual



/- Verification of variable-mass mixtures over a common cone. -/

namespace H1Mix
open QuadraticCertificate AffineSelectors AffineEnergy AffinePackedValue AffineCoeffBound SidonPacking
abbrev V := Fin 13
variable {m : ℕ}
structure Imp (m : ℕ) where
  den : ℕ := 1
  terms : List (ℕ × Fin m) := []
def lin (f : Fin m → L) (ts : List (ℕ × Fin m)) : L :=
  fun i => (ts.map fun t => (t.1 : ℤ) * f t.2 i).sum
def Imp.check (c : Imp m) (f : Fin m → L) (goal : L) : Bool :=
  decide (0 < c.den ∧ ∀ i, lin f c.terms i ≤ (c.den : ℤ) * goal i)
theorem lin_pos (f : Fin m → L) (ts : List (ℕ × Fin m)) (x : V → ℝ)
    (hf : ∀ j, 0 ≤ evalLinear (f j) x) : 0 ≤ evalLinear (lin f ts) x := by
  induction ts with
  | nil => simp [lin, evalLinear]
  | cons t ts ih =>
    have e : evalLinear (lin f (t::ts)) x =
        (t.1 : ℝ) * evalLinear (f t.2) x + evalLinear (lin f ts) x := by
      simp only [lin, evalLinear, List.map_cons, List.sum_cons, Int.cast_add,
        Int.cast_mul, Int.cast_natCast, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    rw [e]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hf _)) ih
theorem Imp.sound {c : Imp m} {f : Fin m → L} {goal : L} {x : V → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x)
    (hc : c.check f goal = true) : 0 ≤ evalLinear goal x := by
  obtain ⟨hd, h⟩ := of_decide_eq_true hc
  apply nonneg_of_mul_nonneg_right _ (show 0 < (c.den : ℝ) from Nat.cast_pos.mpr hd)
  apply (lin_pos f c.terms x hf).trans
  simp only [evalLinear, Finset.mul_sum, ← mul_assoc]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h i) (hx i)
def total (A : Q) : L := fun j => 2 * (z13 fun i => A i j)
theorem total_eval (A : Q) (x : V → ℝ) : evalLinear (total A) x = 2 * (∑ i, line A x i) := by
  simp only [total, z13_eq, evalLinear, Int.cast_mul, Int.cast_ofNat, Int.cast_sum, mul_assoc, ← Finset.mul_sum]
  simp only [line, Finset.sum_mul]
  rw [Finset.sum_comm]
structure Policy (m : ℕ) where
  weight : ℕ
  den : ℕ
  A : Q
  mass : Imp m
  lo : V → Imp m
  hi : V → Imp m
def Policy.check (p : Policy m) (f : Fin m → L) : Bool :=
  decide (0 < p.weight ∧ 0 < p.den ∧
    p.mass.check f (fun i => total p.A i - p.den) = true ∧
    ∀ i, (p.lo i).check f (p.A i) = true ∧
      (p.hi i).check f (fun j => (if i = j then (p.den : ℤ) else 0) - p.A i j) = true)

variable (R : V → V → Prop) [DecidableRel R]
def gap (A : Q) : Q := sub (outer (total A) (total A)) (scale 25 (pullback R A))
def Goal (x : V → ℝ) := ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1/2 ∧
    25 * energy R s ≤ 1
theorem good_policy (p : Policy m) (f : Fin m → L) (x : V → ℝ) (hs : ∑ i, x i = 1)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x)
    (hc : p.check f = true) (hg : 0 ≤ eval (gap R p.A) x) : Goal R x := by
  obtain ⟨_, hd, hm, hl⟩ := of_decide_eq_true hc
  let D := 2 * ∑ i, line p.A x i
  have hde : (p.den : ℝ) ≤ D := by
    have h := Imp.sound hx hf hm
    rw [← sub_nonneg]
    unfold D
    rw [← total_eval]
    simpa only [evalLinear, Int.cast_sub, Int.cast_natCast, sub_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hs, mul_one] using h
  have hd0 : 0 < D := (Nat.cast_pos.mpr hd).trans_le hde
  refine ⟨fun i => line p.A x i / D, fun i => ⟨div_nonneg (Imp.sound hx hf (hl i).1) hd0.le, ?_⟩, ?_, ?_⟩
  · apply (div_le_iff₀ hd0).mpr
    rw [mul_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right hde (hx i))
    have hi := Imp.sound hx hf (hl i).2
    rw [← sub_nonneg]
    simpa [evalLinear, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, ite_mul, line] using hi
  · rw [← Finset.sum_div, div_eq_iff hd0.ne']
    unfold D
    ring
  · rw [energy_div, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hd0), one_mul]
    simpa only [gap, eval_sub, eval_outer, total_eval, eval_scale, eval_pullback, Nat.cast_ofNat,
      sub_nonneg, D, sq] using hg

theorem sum_nonpos (s : List ℝ) (h : ∀ x ∈ s, x ≤ 0) : s.sum ≤ 0 := by
  induction s with
  | nil => exact le_rfl
  | cons t ts ih =>
    rw [List.sum_cons]
    exact add_nonpos (h t List.mem_cons_self) (ih fun x hx => h _ (List.mem_cons_of_mem _ hx))

end H1Mix


namespace H1Mix
open QuadraticCertificate AffineSelectors AffineEnergy AffinePackedValue AffineCoeffBound SidonPacking
variable {m : ℕ}
variable (R : V → V → Prop) [DecidableRel R]
def gapBound (A : Q) : ℤ := linNorm (total A) * linNorm (total A) + 25*(matNorm A)^2
theorem cap_gap (A : Q) : Cap (gap R A) (gapBound A) := by
  simpa only [gap, gapBound, Nat.cast_ofNat] using
    cap_sub (cap_outer (total A) (total A)) (cap_scale 25 (cap_pull R A))
def gapVal (base : ℤ) (A : Q) : ℤ :=
  linearValue base (total A) * linearValue base (total A) - 25 * policyVal base R A
theorem mv_gap (base : ℤ) (A : Q) :
    matrixValue base (gap R A) = gapVal R base A := by
  simp only [gap, gapVal, mv_sub, mv_scale, mv_pull, matrixValue_outer, Nat.cast_ofNat]
def H (weight mask : ℕ) (pivot : V) (lo hi : Imp m) : Policy m :=
  ⟨weight,2,(fun i j =>
    if i = pivot then (if mask.testBit j.val then -1 else 1)
    else if i = j && mask.testBit i.val then 2 else 0),
    ⟨1,[]⟩,(fun i => if i = pivot then lo else ⟨1,[]⟩),
    (fun i => if i = pivot then hi else ⟨1,[]⟩)⟩
def N (weight mask : ℕ) (mass : Imp m) : Policy m :=
  ⟨weight,1,(fun i j => if i = j && mask.testBit i.val then 1 else 0),
    mass,(fun _ => ⟨1,[]⟩),(fun _ => ⟨1,[]⟩)⟩
end H1Mix
/- Keep the independent part of a support and shrink the other vertices.
The quadratic lower bound on the reciprocal works for all real parameters. -/
namespace H1Mix
open QuadraticCertificate AffineSelectors AffineEnergy AffinePackedValue AffineCoeffBound SidonPacking Finset
variable (R : V → V → Prop) [DecidableRel R]

theorem chooseRates (a m e t : ℝ) (hm : 1 / 2 ≤ m)
    (hp : e ≤ 1 + (m-1/2)*(2*t-t^2*(1/2-a))) :
    ∃ b c : ℝ, (0 ≤ b ∧ b ≤ 1) ∧ (0 ≤ c ∧ c ≤ 1) ∧
      b*a+c*(m-a) = 1/2 ∧ c*e ≤ 1 := by
  by_cases ha : 1/2 ≤ a
  · have h : 0 < a := by linarith
    refine ⟨(1/2)/a, 0, ⟨by positivity, (div_le_iff₀ h).2 (by linarith)⟩,
      ⟨le_rfl,zero_le_one⟩, ?_, by norm_num⟩
    rw [div_mul_cancel₀ _ h.ne',zero_mul,add_zero]
  · have h : 0 < m-a := by linarith
    have r : 0 ≤ 1/2-a := by linarith
    refine ⟨1,(1/2-a)/(m-a),⟨zero_le_one, le_rfl⟩,
      ⟨div_nonneg r h.le,(div_le_iff₀ h).2 (by linarith)⟩, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ h.ne']; ring
    · rw [div_mul_eq_mul_div, div_le_iff₀ h]
      have ht := mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg (1-t*(1/2-a)))
      linarith only [ht,mul_le_mul_of_nonneg_left hp r]

theorem fill (x y : V → ℝ) (P : V → Bool)
    (hi : ∀ i j, P i = true → P j = true → ¬ R i j)
    (hx : ∀ i, 0 ≤ y i ∧ y i ≤ x i) (hm : 1 / 2 ≤ ∑ i, y i) (t : ℝ)
    (hp : 25 * energy R y ≤ 1 + ((∑ i, y i)-1/2)*
      (2*t-t^2*(1/2-∑ i, if P i then y i else 0))) : Goal R x := by
  obtain ⟨b,c,hb,hc,h1,h2⟩ := chooseRates _ _ _ _ hm hp
  let f (i : V) := if P i then b else c
  have hf (i : V) : 0 ≤ f i ∧ f i ≤ 1 := by unfold f; split <;> assumption
  refine ⟨fun i => f i * y i, fun i => ⟨mul_nonneg (hf i).1 (hx i).1,
    (mul_le_of_le_one_left (hx i).1 (hf i).2).trans (hx i).2⟩, ?_, ?_⟩
  · rw [← h1, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold f
    cases h : P i <;> simp [h]
  · have he : energy R (fun i => f i * y i) ≤ c * energy R y := by
      simp only [energy,mul_sum]
      apply sum_le_sum;intro i _
      apply sum_le_sum;intro j _
      by_cases hij : R i j
      · rw [if_pos hij,if_pos hij,mul_mul_mul_comm]
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hx i).1 (hx j).1)
        by_cases hpi : P i = true
        · have hpj : P j ≠ true := fun h => hi i j hpi h hij
          rw [show f j = c by simp [f,hpj]]
          exact mul_le_of_le_one_left hc.1 (hf i).2
        · rw [show f i = c by simp [f,hpi]]
          exact mul_le_of_le_one_right hc.1 (hf j).2
      · simp only [if_neg hij, mul_zero, le_refl]
    linarith only [he,h2]
end H1Mix

/- An integer quadratic form, four times the proportional-fill margin. -/
namespace H1Mix.DProof
open QuadraticCertificate AffineSelectors AffineEnergy AffinePackedValue AffineCoeffBound SidonPacking Finset
abbrev Bits := V → Bool
def part (T : Bits) : Q := fun i j => if i = j then (if T i then 1 else 0) else 0
def one : L := fun _ => 1
def surplus (T : Bits) : L := fun i => if T i then 1 else -1
def price (T P : Bits) (t : ℕ) : L := fun i =>
  4 * (t : ℤ) - (t : ℤ)^2 * (1-2*(if P i && T i then (1 : ℤ) else 0))
theorem ypart (T : Bits) (x : V → ℝ) (i : V) :
    line (part T) x i = if T i then x i else 0 := by
  by_cases h : T i = true <;> simp [line, part, h, ite_mul]
theorem one_ev (x : V → ℝ) (hs : ∑ i, x i = 1) : evalLinear one x = 1 := by
  simpa [one,evalLinear] using hs
theorem surplus_ev (T : Bits) (x : V → ℝ) (hs : ∑ i, x i = 1) :
    evalLinear (surplus T) x = 2*(∑ i, line (part T) x i)-1 := by
  unfold evalLinear
  conv_rhs => rhs; rw [← hs]
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [ypart];unfold surplus
  by_cases h : T i = true <;> simp [h]; ring
theorem price_ev (T P : Bits) (t : ℕ) (x : V → ℝ) (hs : ∑ i, x i = 1) :
    evalLinear (price T P t) x =
    4*(t:ℝ)-(t:ℝ)^2*(1-2*(∑ i, if P i then line (part T) x i else 0)) := by
  have h : (∑ i, ((price T P t i : ℤ) : ℝ) * x i) =
      (∑ i, (4*(t:ℝ)*x i - (t:ℝ)^2*(x i-2*(if P i then line (part T) x i else 0)))) := by
    apply sum_congr rfl; intro i _
    rw [ypart]
    by_cases u : T i = true <;> by_cases v : P i = true <;> simp [price,u,v] <;> ring
  unfold evalLinear
  rw [h,sum_sub_distrib,← mul_sum,← mul_sum,sum_sub_distrib,← mul_sum,hs,mul_one]
variable (R : V → V → Prop) [DecidableRel R]
def delta (T P : Bits) (t : ℕ) : Q :=
  sub (add (scale 4 (outer one one)) (outer (surplus T) (price T P t)))
    (scale 100 (pullback R (part T)))
theorem valid {m : ℕ} (f : Fin m → L) (x : V → ℝ) (hs : ∑ i, x i = 1)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x)
    (T P : Bits) (t : ℕ) (c : Imp m)
    (h : c.check f (surplus T) = true)
    (hi : ∀ i j, P i = true → P j = true → ¬ R i j)
    (hg : 0 ≤ eval (delta R T P t) x) : Goal R x := by
  have he := Imp.sound hx hf h
  rw [surplus_ev T x hs] at he
  apply fill R x (line (part T) x) P hi _ (by linarith only [he]) t
  · rw [delta,eval_sub,eval_add,eval_scale,eval_scale,eval_outer,eval_outer,eval_pullback,
      one_ev x hs,surplus_ev T x hs,price_ev T P t x hs] at hg
    push_cast at hg
    linarith only [hg]
  · intro i
    rw [ypart];split <;> simp [hx]
def db (T P : Bits) (t : ℕ) : ℤ :=
  (4*(linNorm one * linNorm one) + linNorm (surplus T)*linNorm (price T P t)) +
    100*(matNorm (part T))^2
def dv (base : ℤ) (T P : Bits) (t : ℕ) : ℤ :=
  4*(linearValue base one * linearValue base one)+
    linearValue base (surplus T)*linearValue base (price T P t) -
    100*policyVal base R (part T)
theorem cap_delta (T P : Bits) (t : ℕ) : Cap (delta R T P t) (db T P t) := by
  simpa only [db,delta,Nat.cast_ofNat] using
    cap_sub (cap_add (cap_scale 4 (cap_outer one one))
      (cap_outer (surplus T) (price T P t))) (cap_scale 100 (cap_pull R (part T)))
theorem mv_delta (base : ℤ) (T P : Bits) (t : ℕ) :
    matrixValue base (delta R T P t) = dv R base T P t := by
  simp only [delta,dv,mv_sub,mv_add,mv_scale,mv_pull,matrixValue_outer,Nat.cast_ofNat]
end H1Mix.DProof

/- Packed checker with proportional-fill (D), pivot (H), and normalization (Q) policies. -/
namespace H1Mix.DProof
open QuadraticCertificate AffineSelectors AffineEnergy AffinePackedValue AffineCoeffBound SidonPacking
variable {m : ℕ}
theorem hpivot (w b : ℕ) (u : V) (l h : Imp m) (f : Fin m → L)
    (hw : 0 < w) (hu : b.testBit u.val = false)
    (hl : l.check f ((H w b u l h).A u) = true)
    (hh : h.check f (fun j => (if u = j then 2 else 0) - (H w b u l h).A u j) = true) :
    (H w b u l h).check f = true := by
  apply decide_eq_true
  refine ⟨hw,by simp [H],?_,?_⟩
  · apply decide_eq_true
    refine ⟨by simp [H], fun j => ?_⟩
    have ht : total (H w b u l h).A j = 2 := by
      rw [total,z13_eq]
      have e (i : V) : (H w b u l h).A i j =
          (if i = u then (if b.testBit j.val then (-1:ℤ) else 1) else 0) +
          (if i = j then (if b.testBit j.val then (2:ℤ) else 0) else 0) := by
        by_cases hi : i = u
        · subst i
          by_cases hj : u = j
          · subst j; simp [H,hu]
          · simp [H,hj]
        · by_cases hj : i = j
          · subst j; simp [H,hi]
          · simp [H,hi,hj]
      simp only [e,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      cases b.testBit j.val <;> norm_num
    simp only [ht]
    simp [H,lin]
  · intro i
    by_cases hi : i = u
    · subst i
      simpa [H] using And.intro hl hh
    · constructor <;> apply decide_eq_true <;> refine ⟨by simp [H,hi],fun j => ?_⟩ <;>
        by_cases hj : i = j
      · subst j; cases hb : b.testBit i.val <;> simp [H,hi,lin,hb]
      · simp [H,hi,lin,hj]
      · subst j; cases hb : b.testBit i.val <;> simp [H,hi,lin,hb]
      · simp [H,hi,lin,hj]
inductive Pick (m : ℕ) where
  | norm (p : Policy m)
  | pivot (w b : ℕ) (u : V) (l h : Imp m)
  | keep (weight : ℕ) (T P : Bits) (t : ℕ) (c : Imp m)
def Pick.weight : Pick m → ℕ
  | .norm p => p.weight
  | .pivot w _ _ _ _ => w
  | .keep w _ _ _ _ => w
def Pick.bound : Pick m → ℤ
  | .norm p => gapBound p.A
  | .pivot w b u l h => gapBound (H w b u l h).A
  | .keep _ T P t _ => db T P t
variable (R : V → V → Prop) [DecidableRel R]
def Pick.form : Pick m → Q
  | .norm p => gap R p.A
  | .pivot w b u l h => gap R (H w b u l h).A
  | .keep _ T P t _ => delta R T P t
def Pick.value (base : ℤ) : Pick m → ℤ
  | .norm p => gapVal R base p.A
  | .pivot w b u l h => gapVal R base (H w b u l h).A
  | .keep _ T P t _ => dv R base T P t
def Pick.check (p : Pick m) (f : Fin m → L) : Bool :=
  match p with
  | .norm a => a.check f
  | .pivot w b u l h => decide (0 < w ∧ b.testBit u.val = false ∧
    l.check f ((H w b u l h).A u) = true ∧
    h.check f (fun j => (if u = j then 2 else 0) - (H w b u l h).A u j) = true)
  | .keep w T P _ c => decide (0 < w ∧ c.check f (surplus T) = true ∧
      ∀ i j, P i = true → P j = true → ¬ R i j)
theorem Pick.pos (p : Pick m) (f : Fin m → L) (hc : p.check R f = true) : 0 < p.weight := by
  cases p with
  | norm a => exact (of_decide_eq_true (show a.check f = true from hc)).1
  | pivot w b u l h => rw [check] at hc; exact (of_decide_eq_true hc).1
  | keep w T P t c =>
    rw [check] at hc
    exact (of_decide_eq_true hc).1
theorem cap_pick (p : Pick m) : Cap (p.form R) p.bound := by
  cases p with
  | norm a => exact cap_gap R a.A
  | pivot w b u l h => exact cap_gap R (H w b u l h).A
  | keep _ T P t _ => exact cap_delta R T P t
theorem mv_pick (base : ℤ) (p : Pick m) :
    matrixValue base (p.form R) = p.value R base := by
  cases p with
  | norm a => exact mv_gap R base a.A
  | pivot w b u l h => exact mv_gap R base (H w b u l h).A
  | keep _ T P t _ => exact mv_delta R base T P t
theorem good (p : Pick m) (f : Fin m → L) (x : V → ℝ) (hs : ∑ i, x i = 1)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x)
    (hc : p.check R f = true) (hg : 0 ≤ eval (p.form R) x) : Goal R x := by
  cases p with
  | norm a => exact good_policy R a f x hs hx hf hc hg
  | pivot w b u l h =>
    rw [Pick.check] at hc
    obtain ⟨hw,hu,hl,hh⟩ := of_decide_eq_true hc
    exact good_policy R (H w b u l h) f x hs hx hf (hpivot w b u l h f hw hu hl hh) hg
  | keep w T P t c =>
    rw [Pick.check] at hc
    obtain ⟨_,h,hi⟩ := of_decide_eq_true hc
    exact valid R f x hs hx hf T P t c h hi hg
def left (ps : List (Pick m)) : Q :=
  combination (ps.map fun p => (p.weight, p.form R))
theorem mixture (ps : List (Pick m)) (f : Fin m → L) (x : V → ℝ) (hs : ∑ i, x i = 1)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x)
    (hn : ps ≠ []) (hc : ∀ p ∈ ps, p.check R f = true) (hg : 0 ≤ eval (left R ps) x) : Goal R x := by
  by_contra h
  have bad (p : Pick m) (hp : p ∈ ps) : (p.weight : ℝ) * eval (p.form R) x < 0 := by
    have hw := Pick.pos R p f (hc p hp)
    exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hw) (lt_of_not_ge fun he =>
      h (good R p f x hs hx hf (hc p hp) he))
  have neg : eval (left R ps) x < 0 := by
    simp only [left, eval_combination, List.map_map, Function.comp_def]
    cases ps with
    | nil => exact (hn rfl).elim
    | cons t ts =>
      rw [List.map_cons,List.sum_cons]
      apply add_neg_of_neg_of_nonpos (bad t List.mem_cons_self)
      apply sum_nonpos
      intro u hu
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
      exact (bad p (List.mem_cons_of_mem _ hp)).le
  exact (not_lt_of_ge hg) neg
structure Packet (m : ℕ) where
  bits : ℕ
  ps : List (Pick m)
  pt : List (ProductTerm m)
  st : List (SquareTerm 13) := []
def Packet.bound (c : Packet m) (f : Fin m → L) : ℤ :=
  (c.ps.map fun p => (p.weight : ℤ) * p.bound).sum + genBound f c.pt c.st 0 0
def Packet.masked (c : Packet m) (f : Fin m → L) : ℤ :=
  (PackedGuardMask.mask c.bits 213 : ℤ) +
    ((c.ps.map fun p => (p.weight : ℤ) * p.value R (FastPacked.base c.bits)).sum -
      genVal (FastPacked.base c.bits) f c.pt c.st 0 0)
def Packet.check (c : Packet m) (f : Fin m → L) : Bool :=
  !c.ps.isEmpty && c.ps.all (fun p => p.check R f) &&
    decide (2 * c.bound f < FastPacked.guard c.bits) &&
      PackedGuardMask.check c.bits 213 (c.masked R f)
theorem Packet.sound (c : Packet m) (f : Fin m → L) (hc : c.check R f = true)
    (x : V → ℝ) (hs : ∑ i, x i = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ j, 0 ≤ evalLinear (f j) x) : Goal R x := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
    decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨hn,hp⟩, hguard⟩, hmask⟩
  apply mixture R c.ps f x hs hx hf hn hp
  let den : Q := fun _ _ => 0
  let q := sub (left R c.ps) (generators f c.pt c.st 0 den)
  have hcap : Cap q (c.bound f) := by
    apply cap_sub _ (cap_generators f c.pt c.st 0 den 0 (fun i j => le_of_eq (abs_zero)))
    exact cap_combination c.ps Pick.weight (fun p => p.form R) (fun p => p.bound)
      fun p _ => cap_pick R p
  have hm : PackedGuardMask.check c.bits 213 (SidonResidual.maskedValue c.bits q) = true := by
    have hZ : matrixValue (FastPacked.base c.bits) den = 0 := by simp [matrixValue,den]
    simpa only [q, left, SidonResidual.maskedValue, mv_sub, mv_combination, mv_pick, List.map_map,
      Function.comp_def, mv_generators, hZ, masked] using hmask
  have hM0 : 0 ≤ c.bound f := (abs_nonneg _).trans (hcap 0 0)
  have hpos := SidonResidual.eval_nonneg_of_mask c.bits (c.bound f) q hM0
    (fun i j => abs_le.mp (hcap i j)) hguard hm x hx
  unfold q at hpos
  rw [eval_sub] at hpos
  exact (eval_generators_nonneg f c.pt c.st 0 den x hf (by simp [den,eval])).trans (sub_nonneg.mp hpos)

def unpack (stride data : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => data % stride :: unpack stride (data/stride) n

def deltas (n small wide skip : ℕ) (data index : ℕ) : ℕ → List (ProductTerm (n+1))
  | 0 => []
  | k+1 =>
    let a := if data%2=0 then 2^skip else (n+1)*(n+1)
    let b := if data/2%2=0 then 2^small else 2^wide
    let idx := index+data/4%a
    let weight := data/(4*a)%b+1
    (weight,Fin.ofNat (n+1) (idx/(n+1)),Fin.ofNat (n+1) idx) ::
      deltas n small wide skip (data/(4*a*b)) (idx+1) k

def products (n data : ℕ) : List (ProductTerm (n+1)) :=
  deltas n (data/128%512) (data/65536%512) (data/33554432%16)
    (data/536870912) 0 (data%128)

def signed (b d : ℕ) : ℤ := ((d % (2^(b+1)) : ℕ) : ℤ) - (2^b : ℕ)
def table (n b t : ℕ) (i : Fin n) (j : V) : ℤ :=
  signed b (t / 2^((13*i.val+j.val)*(b+1)))
def unpackL (b t : ℕ) : L := fun j => signed b (t / 2^(j.val*(b+1)))
def insert (b p t : ℕ) : ℕ := p%2^(13*(b+1)) + 2^(13*(b+1))*t
theorem lowDigit (b p t j : ℕ) (hj : j < 13) :
    signed b (insert b p t / 2^(j*(b+1))) = signed b (p / 2^(j*(b+1))) := by
  have h : j*(b+1) + (b+1) + ((12-j)*(b+1)) = 13*(b+1) := by
    have e : j + 1 + (12-j) = 13 := by omega
    simpa only [add_mul, one_mul] using congrArg (fun a => a * (b+1)) e
  have hmod (z : ℕ) :
      (z%2^(13*(b+1))) / 2^(j*(b+1)) % 2^(b+1) = z / 2^(j*(b+1)) % 2^(b+1) := by
    rw [← h,pow_add 2 (j*(b+1)+(b+1)),pow_add 2 (j*(b+1)),
      mul_assoc,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
  unfold signed
  have u : insert b p t % 2^(13*(b+1)) = p % 2^(13*(b+1)) := by
    rw [insert,Nat.add_mul_mod_self_left,Nat.mod_mod]
  rw [← hmod (insert b p t), u, hmod]
theorem table_first (n b p t : ℕ) :
    table (n+1) b (insert b p t) 0 = unpackL b p := by
  funext j
  simp only [table, Fin.val_zero, mul_zero, zero_add, unpackL, lowDigit _ _ _ _ j.isLt]
theorem table_rest (n b p t : ℕ) (i : Fin n) :
    table (n+1) b (insert b p t) i.succ = table n b t i := by
  funext j
  have h : (13*i.succ.val+j.val)*(b+1)=13*(b+1)+(13*i.val+j.val)*(b+1) := by
    rw [Fin.val_succ]; ring
  have he : insert b p t / 2^(13*(b+1)) = t := by
    rw [insert, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), zero_add]
  simp only [table,h,pow_add,← Nat.div_div_eq_div_mul,he]
theorem table_ok (n b p t : ℕ) (x : V → ℝ) (h : 0 ≤ evalLinear (unpackL b p) x)
    (hf : ∀ i, 0 ≤ evalLinear (table n b t i) x) :
    ∀ i, 0 ≤ evalLinear (table (n+1) b (insert b p t) i) x := by
  intro i
  cases i using Fin.cases with
  | zero => simpa only [table_first] using h
  | succ j => simpa only [table_rest] using hf j

def readImp (n d : ℕ) : Imp (n+1) × ℕ :=
  if d%2 = 0 then (⟨1,[(1,Fin.ofNat (n+1) (d/2))]⟩,d/(2*(n+1)))
  else
    let count := d/2%16
    if count = 0 then (⟨1,[]⟩,d/32)
    else
      let w := d/32%64+1
      let den := d/2048%2^w+1
      let rest := d/(2048*2^w)
      let stride := (n+1)*2^w
      (⟨den,(unpack stride rest count).map fun u => (u/(n+1)+1,Fin.ofNat (n+1) u)⟩,rest / stride^count)
def policy (n d : ℕ) : Pick (n+1) :=
  let tag := d%16
  let mask := d/16%8192
  let a := readImp n (d/131072)
  if tag = 0 then .norm (N a.2 mask a.1)
  else if tag = 14 then .keep (a.2/131072) (fun i => mask.testBit i.val)
    (fun i => (a.2%8192).testBit i.val) (a.2/8192%16) a.1
  else
    let b := readImp n a.2
    .pivot b.2 mask (Fin.ofNat 13 (tag-1)) a.1 b.1
def sqrs (d : ℕ) : List (SquareTerm 13) :=
  let count := d%128
  let b := d/128%64
  let w := d/8192%512
  let Q := 2^(13*(b+1))
  (unpack (Q*2^w) (d/4194304) count).map fun u => (u/Q,unpackL b u)

def decode (n : ℕ) (ps : List ℕ) (pt st : ℕ) : Packet (n+1) :=
  ⟨224,ps.map (policy n),products n pt,sqrs st⟩
def negative (b p : ℕ) : ℕ :=
  2^(b+1)*((2^(13*(b+1))-1)/(2^(b+1)-1))-p
inductive Tree where
  | win (ps : List ℕ) (pt st : ℕ)
  | cut (p : ℕ) (l r : Tree)

def Tree.check (b n t : ℕ) : Tree → Bool
  | .win ps pt st => (decode n ps pt st).check R (table (n+1) b t)
  | .cut p l r =>
    let q := negative b p
    decide (∀ j, unpackL b q j = -unpackL b p j) &&
      l.check b (n+1) (insert b p t) && r.check b (n+1) (insert b q t)
theorem Tree.sound (tree : Tree) (b n t : ℕ) (hc : tree.check R b n t = true)
    (x : V → ℝ) (hs : ∑ i, x i = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ j, 0 ≤ evalLinear (table (n+1) b t j) x) : Goal R x := by
  induction tree generalizing n t with
  | win ps pt st =>
    exact Packet.sound R (decode n ps pt st) (table (n+1) b t) hc x hs hx hf
  | cut p l r il ir =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases h : 0 ≤ evalLinear (unpackL b p) x
    · exact il _ _ hc.1.2 (table_ok _ _ _ _ _ h hf)
    · have he : evalLinear (unpackL b (negative b p)) x = -evalLinear (unpackL b p) x := by
        unfold evalLinear
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [hc.1.1 j, Int.cast_neg, neg_mul]
      exact ir _ _ hc.2 (table_ok _ _ _ _ _ (he.ge.trans' (neg_nonneg.mpr (le_of_not_ge h))) hf)
end H1Mix.DProof


/-! Orbit reduction and deletion of a zero-weight padding label.
The proofs work with real weights and do not use rational approximation. -/
namespace WeightTools
open Finset H1Mix

def Half {m : ℕ} (R : Fin m → Fin m → Prop) [DecidableRel R] (w : Fin m → ℝ) : Prop :=
  ∃ s : Fin m → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
    (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1

def Caps {m : ℕ} (R : Fin m → Fin m → Prop) (w : Fin m → ℝ) : Prop :=
  ∀ I : Finset (Fin m), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) → 5*(∑ i ∈ I, w i) < 2

def Preserves (R : V → V → Prop) (l : ℕ) (p : V ≃ V) : Prop :=
  (∀ i j, R (p i) (p j) ↔ R i j) ∧ (∀ i, l ≤ i.val → l ≤ (p i).val)

lemma orient (R : V → V → Prop) (l : ℕ) (u : V → ℝ) (a b : (V → ℝ) → ℝ) :
    ∃ p : V ≃ V, Preserves R l p ∧
      ∀ r : V ≃ V, Preserves R l r →
        a ((u ∘ p) ∘ r) ≤ a (u ∘ p) ∧
        (a ((u ∘ p) ∘ r) = a (u ∘ p) → b ((u ∘ p) ∘ r) ≤ b (u ∘ p)) := by
  classical
  let S := univ.filter (Preserves R l)
  have hn : S.Nonempty := ⟨Equiv.refl V,mem_filter.mpr
    ⟨mem_univ _,(fun _ _ => Iff.rfl),fun _ h => h⟩⟩
  obtain ⟨q,hq,hmax⟩ := S.exists_max_image (fun p => a (u ∘ p)) hn
  let U := S.filter (fun p : V ≃ V => a (u ∘ p) = a (u ∘ q))
  have hu : U.Nonempty := ⟨q,mem_filter.mpr ⟨hq,rfl⟩⟩
  obtain ⟨p,hp,hb⟩ := U.exists_max_image (fun p => b (u ∘ p)) hu
  have hm : Preserves R l p := (mem_filter.mp (mem_filter.mp hp).1).2
  have he : a (u ∘ p) = a (u ∘ q) := (mem_filter.mp hp).2
  refine ⟨p,hm,?_⟩
  intro r hr
  have hz : r.trans p ∈ S := mem_filter.mpr ⟨mem_univ _,
    fun i j => (hm.1 _ _).trans (hr.1 _ _), fun i h => hm.2 _ (hr.2 _ h)⟩
  exact ⟨(hmax _ hz).trans he.ge,fun h => hb _ (mem_filter.mpr ⟨hz,h.trans he⟩)⟩

lemma cap_map {R : V → V → Prop} {l : ℕ} (p : V ≃ V) (h : Preserves R l p)
    (u : V → ℝ) (hc : Caps R u) : Caps R (u ∘ p) := by
  intro I hi
  have ht : ∀ i ∈ I.map p.toEmbedding, ∀ j ∈ I.map p.toEmbedding, ¬ R i j := by
    intro i x j y
    obtain ⟨a,ha,rfl⟩ := mem_map.mp x
    obtain ⟨b,hb,rfl⟩ := mem_map.mp y
    exact fun e => hi _ ha _ hb ((h.1 a b).mp e)
  exact (by simpa only [sum_map,Equiv.toEmbedding_apply,Function.comp_apply] using hc _ ht)

lemma pull {R : V → V → Prop} [DecidableRel R] {l : ℕ}
    (p : V ≃ V) (h : Preserves R l p) (u : V → ℝ) (hs : Half R (u ∘ p)) :
    Half R u := by
  obtain ⟨s,hs,hsm,he⟩ := hs
  refine ⟨s ∘ p.symm,fun i => ?_,(p.symm.sum_comp s).trans hsm,?_⟩
  · simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hs (p.symm i)
  · rw [← Equiv.sum_comp p]
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    suffices (∑ i, ∑ j, if R (p i) j then s i * s (p.symm j) else 0) =
        ∑ i, ∑ j, if R i j then s i * s j else 0 by rw [this]; exact he
    refine sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp p]
    simp only [Equiv.symm_apply_apply,h.1]

lemma move (p : V ≃ V) (a b : Finset V) (hab : ∀ i, i ∈ a ↔ p i ∈ b) (v : V → ℝ) :
    ∑ i ∈ a, (v ∘ p) i = ∑ i ∈ b, v i := by
  have ht : a.map p.toEmbedding = b := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      exact (hab _).mp hj
    · intro hi
      exact mem_map.mpr ⟨p.symm i,(hab _).mpr (by simpa only [Equiv.apply_symm_apply] using hi),
        p.apply_symm_apply i⟩
  rw [← ht,sum_map]
  rfl

lemma twelve
    (R : V → V → Prop) [DecidableRel R] (H : Fin 12 → Fin 12 → Prop) [DecidableRel H]
    (compat : ∀ i j : Fin 12, R i.castSucc j.castSucc ↔ H i j)
    (solve : ∀ v : V → ℝ, (∀ i, 0 ≤ v i) → (∑ i, v i) = 1 →
      (∀ i, 12 ≤ i.val → v i = 0) → Caps R v → Half R v)
    (u : Fin 12 → ℝ) (hu : ∀ i, 0 ≤ u i) (hm : (∑ i, u i) = 1) (hc : Caps H u) :
    Half H u := by
  let v : V → ℝ := Fin.snoc (α := fun _ => ℝ) u 0
  have hv : ∀ i, 0 ≤ v i := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [v,Fin.snoc_last,le_refl]
    · simpa only [v,Fin.snoc_castSucc] using hu j
  have hz : v (Fin.last 12) = 0 := by simp only [v,Fin.snoc_last]
  have hv1 : (∑ i, v i) = 1 := by
    rw [Fin.sum_univ_castSucc,hz,add_zero]
    simpa only [v,Fin.snoc_castSucc] using hm
  have hsupp (i : V) (hi : 12 ≤ i.val) : v i = 0 := by
    have he : i = Fin.last 12 := by apply Fin.ext; simp; omega
    exact he.symm ▸ hz
  have hcap : Caps R v := by
    intro I hi
    let J := univ.filter (fun i : Fin 12 => i.castSucc ∈ I)
    have hj : ∀ i ∈ J, ∀ j ∈ J, ¬ H i j :=
      fun i x j y e => hi _ (mem_filter.mp x).2 _ (mem_filter.mp y).2 ((compat i j).mpr e)
    have hh : (∑ i ∈ I, v i) = ∑ j ∈ J, u j := by
      calc
        _ = ∑ i : V, if i ∈ I then v i else 0 := by
          rw [← sum_filter,filter_mem_eq_inter,univ_inter]
        _ = _ := by
          rw [Fin.sum_univ_castSucc,hz,ite_self,add_zero]
          simp only [J,v,Fin.snoc_castSucc,sum_filter]
    rw [hh]
    exact hc J hj
  obtain ⟨s,hs,hsm,he⟩ := solve v hv hv1 hsupp hcap
  have hsz : s (Fin.last 12) = 0 :=
    le_antisymm ((hs _).2.trans hz.le) (hs _).1
  refine ⟨fun i => s i.castSucc,fun i => ?_,?_,?_⟩
  · simpa only [v,Fin.snoc_castSucc] using hs i.castSucc
  · rwa [Fin.sum_univ_castSucc,hsz,add_zero] at hsm
  · rw [Fin.sum_univ_castSucc] at he
    simp only [hsz,zero_mul,ite_self,sum_const_zero,add_zero] at he
    have inner (i : Fin 12) : (∑ j, if R i.castSucc j then s i.castSucc*s j else 0) =
        (∑ j : Fin 12, if H i j then s i.castSucc*s j.castSucc else 0) := by
      rw [Fin.sum_univ_castSucc]
      simp only [hsz,mul_zero,ite_self,add_zero,compat]
    simp_rw [inner] at he
    exact he

end WeightTools

namespace Terminal8
open H1Mix H1Mix.DProof
def masks : V → ℕ := ![3840,3232,3168,2704,1352,774,660,330,177,105,23,15,0]
def graph (i j : V) : Prop := (masks i).testBit j.val = true
instance (i j : V) : Decidable (graph i j) := by unfold graph; infer_instance
def code : ℕ := 59731793591689310081202711738250888096435417039163445622972253319185033137379636248448346473872318022476084754863204701032257869699635774752403126956014003284775258316313049992467299028408735262329233324500651637832923261434018876456695680281893420324863206558885063247195995748075234452906214642286252693095210442067035736894704673508982531061489915294606704732172357250436000988767786071448649277562713448252397862928506989634446520952605002021
abbrev State := ℕ × ℕ
def base : State := (37,code)
def a (s : State) (p : ℕ) : State := (s.1+1,insert 2 p s.2)
def b (s : State) (p : ℕ) : State := a s (negative 2 p)
def Covers (s : State) : Prop := ∃ t : Tree, Tree.check graph 2 s.1 s.2 t = true
theorem win (s : State) (t : Tree) (h : Tree.check graph 2 s.1 s.2 t = true) : Covers s := ⟨t,h⟩
theorem fork (s : State) (p : ℕ)
    (e : ∀ j, unpackL 2 (negative 2 p) j = -unpackL 2 p j)
    (l : Covers (a s p)) (r : Covers (b s p)) : Covers s := by
  obtain ⟨x,hx⟩ := l
  obtain ⟨y,hy⟩ := r
  refine ⟨.cut p x y,?_⟩
  simp only [Tree.check,Bool.and_eq_true]
  exact ⟨⟨decide_eq_true e,hx⟩,hy⟩
end Terminal8

/- A cheap, uniform cap on entries and a specialized packed value for the pivot
   and keep policies. This optimization proves that the original check passes. -/
namespace Terminal8.Quick
open H1Mix H1Mix.DProof H1Mix.QuadraticCertificate H1Mix.AffineCoeffBound H1Mix.SidonPacking
open H1Mix.AffinePackedValue H1Mix.AffineEnergy Finset
variable {m : ℕ}

lemma zabs (l : V → ℤ) (b : ℤ) (h : ∀ i, |l i| ≤ b) : linNorm l ≤ 13 * b := by
  rw [linNorm,z13_eq]
  apply (sum_le_sum (fun i (_ : i ∈ univ) => h i)).trans
  simp

lemma zbound (l : V → ℤ) (b : ℤ) (h : ∀ i, l i ≤ b) : z13 l ≤ 13 * b := by
  rw [z13_eq]
  apply (sum_le_sum (fun i (_ : i ∈ univ) => h i)).trans
  simp

lemma mat_le (A : Q) (h : ∀ i j, |A i j| ≤ 2) : matNorm A ≤ 338 := by
  unfold matNorm
  exact (zbound _ _ (fun i => zabs _ _ (h i))).trans (by norm_num)

lemma mat_pos (A : Q) : 0 ≤ matNorm A := by
  rw [matNorm,z13_eq]
  exact sum_nonneg (fun i _ => norm_nonneg _)

lemma gap_cap (A : Q) (h : ∀ i j, |A i j| ≤ 2) : gapBound A ≤ 4000000 := by
  have ht : linNorm (total A) ≤ 676 := by
    apply (zabs (total A) 52 ?_).trans (by norm_num)
    intro j
    rw [total,abs_mul,z13_eq]
    have u : |∑ i, A i j| ≤ 26 := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact (zabs (fun i => A i j) 2 (fun i => h i j) |>.trans (by norm_num)) |>.trans'
        (by simp only [linNorm,z13_eq,le_refl])
    norm_num
    linarith only [u]
  have ha := mat_le A h
  unfold gapBound
  have u := mul_self_le_mul_self (H1Mix.AffineCoeffBound.norm_nonneg (total A)) ht
  have v := mul_self_le_mul_self (mat_pos A) ha
  rw [sq]
  linarith only [u,v]

def bound : Pick m → ℤ
  | .norm p => gapBound p.A
  | .pivot _ _ _ _ _ => 4000000
  | .keep _ _ _ t _ => 12000000 + 169 * (4*(t:ℤ) + (t:ℤ)^2)

lemma bound_ge (p : Pick m) : p.bound ≤ bound p := by
  cases p with
  | norm p => exact le_rfl
  | pivot w b u l h =>
    apply gap_cap
    intro i j
    simp only [H]
    split_ifs <;> norm_num
  | keep w T P t c =>
    have hu : matNorm (part T) ≤ 338 := by
      apply mat_le
      intro i j
      simp only [part]
      split_ifs <;> norm_num
    have hv := mul_self_le_mul_self (mat_pos _) hu
    have hm : linNorm (surplus T) ≤ 13 := by
      apply (zabs _ 1 ?_).trans (by norm_num)
      intro i
      simp only [surplus]
      split_ifs <;> norm_num
    have ho : linNorm one = 13 := by decide +kernel
    have hw : linNorm (price T P t) ≤ 13*(4*(t:ℤ)+(t:ℤ)^2) := by
      apply zabs
      intro i
      simp only [price]
      split_ifs <;> apply abs_le.mpr <;> constructor <;> nlinarith [sq_nonneg (t:ℤ)]
    have h' := mul_le_mul hm hw (norm_nonneg _) (by norm_num : (0:ℤ) ≤ 13)
    simp only [Pick.bound,bound,db,ho]
    rw [sq (matNorm _)]
    linarith only [hv,h']

def cap (c : Packet m) (f : Fin m → L) : ℤ :=
  (c.ps.map fun p => (p.weight : ℤ) * bound p).sum + genBound f c.pt c.st 0 0
lemma cap_ok (c : Packet m) (f : Fin m → L) : c.bound f ≤ cap c f := by
  apply add_le_add_left
  suffices ∀ ps : List (Pick m), (ps.map fun p => (p.weight : ℤ) * p.bound).sum ≤
      (ps.map fun p => (p.weight : ℤ) * bound p).sum from this c.ps
  intro ps
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (bound_ge _) (by positivity)) ih
end Terminal8.Quick

namespace Terminal8.Quick
open H1Mix H1Mix.DProof H1Mix.QuadraticCertificate H1Mix.AffineCoeffBound H1Mix.SidonPacking
open H1Mix.AffinePackedValue H1Mix.AffineEnergy Finset
variable {m : ℕ}

def ee (x : V → ℤ) : ℤ := 2 * (x 0 * x 8 +
    x 0 * x 9 +
    x 0 * x 10 +
    x 0 * x 11 +
    x 1 * x 5 +
    x 1 * x 7 +
    x 1 * x 10 +
    x 1 * x 11 +
    x 2 * x 5 +
    x 2 * x 6 +
    x 2 * x 10 +
    x 2 * x 11 +
    x 3 * x 4 +
    x 3 * x 7 +
    x 3 * x 9 +
    x 3 * x 11 +
    x 4 * x 6 +
    x 4 * x 8 +
    x 4 * x 10 +
    x 5 * x 8 +
    x 5 * x 9 +
    x 6 * x 7 +
    x 6 * x 9 +
    x 7 * x 8)
def calcEnergy (x : V → ℤ) : ℤ := z13 fun i => z13 fun j => if graph i j then x i * x j else 0
set_option maxHeartbeats 6000000 in
theorem ee_ok (x : V → ℤ) : calcEnergy x = ee x := by
  have a0_0 : graph 0 0 ↔ False := by decide
  have a0_1 : graph 0 1 ↔ False := by decide
  have a0_2 : graph 0 2 ↔ False := by decide
  have a0_3 : graph 0 3 ↔ False := by decide
  have a0_4 : graph 0 4 ↔ False := by decide
  have a0_5 : graph 0 5 ↔ False := by decide
  have a0_6 : graph 0 6 ↔ False := by decide
  have a0_7 : graph 0 7 ↔ False := by decide
  have a0_8 : graph 0 8 ↔ True := by decide
  have a0_9 : graph 0 9 ↔ True := by decide
  have a0_10 : graph 0 10 ↔ True := by decide
  have a0_11 : graph 0 11 ↔ True := by decide
  have a0_12 : graph 0 12 ↔ False := by decide
  have a1_0 : graph 1 0 ↔ False := by decide
  have a1_1 : graph 1 1 ↔ False := by decide
  have a1_2 : graph 1 2 ↔ False := by decide
  have a1_3 : graph 1 3 ↔ False := by decide
  have a1_4 : graph 1 4 ↔ False := by decide
  have a1_5 : graph 1 5 ↔ True := by decide
  have a1_6 : graph 1 6 ↔ False := by decide
  have a1_7 : graph 1 7 ↔ True := by decide
  have a1_8 : graph 1 8 ↔ False := by decide
  have a1_9 : graph 1 9 ↔ False := by decide
  have a1_10 : graph 1 10 ↔ True := by decide
  have a1_11 : graph 1 11 ↔ True := by decide
  have a1_12 : graph 1 12 ↔ False := by decide
  have a2_0 : graph 2 0 ↔ False := by decide
  have a2_1 : graph 2 1 ↔ False := by decide
  have a2_2 : graph 2 2 ↔ False := by decide
  have a2_3 : graph 2 3 ↔ False := by decide
  have a2_4 : graph 2 4 ↔ False := by decide
  have a2_5 : graph 2 5 ↔ True := by decide
  have a2_6 : graph 2 6 ↔ True := by decide
  have a2_7 : graph 2 7 ↔ False := by decide
  have a2_8 : graph 2 8 ↔ False := by decide
  have a2_9 : graph 2 9 ↔ False := by decide
  have a2_10 : graph 2 10 ↔ True := by decide
  have a2_11 : graph 2 11 ↔ True := by decide
  have a2_12 : graph 2 12 ↔ False := by decide
  have a3_0 : graph 3 0 ↔ False := by decide
  have a3_1 : graph 3 1 ↔ False := by decide
  have a3_2 : graph 3 2 ↔ False := by decide
  have a3_3 : graph 3 3 ↔ False := by decide
  have a3_4 : graph 3 4 ↔ True := by decide
  have a3_5 : graph 3 5 ↔ False := by decide
  have a3_6 : graph 3 6 ↔ False := by decide
  have a3_7 : graph 3 7 ↔ True := by decide
  have a3_8 : graph 3 8 ↔ False := by decide
  have a3_9 : graph 3 9 ↔ True := by decide
  have a3_10 : graph 3 10 ↔ False := by decide
  have a3_11 : graph 3 11 ↔ True := by decide
  have a3_12 : graph 3 12 ↔ False := by decide
  have a4_0 : graph 4 0 ↔ False := by decide
  have a4_1 : graph 4 1 ↔ False := by decide
  have a4_2 : graph 4 2 ↔ False := by decide
  have a4_3 : graph 4 3 ↔ True := by decide
  have a4_4 : graph 4 4 ↔ False := by decide
  have a4_5 : graph 4 5 ↔ False := by decide
  have a4_6 : graph 4 6 ↔ True := by decide
  have a4_7 : graph 4 7 ↔ False := by decide
  have a4_8 : graph 4 8 ↔ True := by decide
  have a4_9 : graph 4 9 ↔ False := by decide
  have a4_10 : graph 4 10 ↔ True := by decide
  have a4_11 : graph 4 11 ↔ False := by decide
  have a4_12 : graph 4 12 ↔ False := by decide
  have a5_0 : graph 5 0 ↔ False := by decide
  have a5_1 : graph 5 1 ↔ True := by decide
  have a5_2 : graph 5 2 ↔ True := by decide
  have a5_3 : graph 5 3 ↔ False := by decide
  have a5_4 : graph 5 4 ↔ False := by decide
  have a5_5 : graph 5 5 ↔ False := by decide
  have a5_6 : graph 5 6 ↔ False := by decide
  have a5_7 : graph 5 7 ↔ False := by decide
  have a5_8 : graph 5 8 ↔ True := by decide
  have a5_9 : graph 5 9 ↔ True := by decide
  have a5_10 : graph 5 10 ↔ False := by decide
  have a5_11 : graph 5 11 ↔ False := by decide
  have a5_12 : graph 5 12 ↔ False := by decide
  have a6_0 : graph 6 0 ↔ False := by decide
  have a6_1 : graph 6 1 ↔ False := by decide
  have a6_2 : graph 6 2 ↔ True := by decide
  have a6_3 : graph 6 3 ↔ False := by decide
  have a6_4 : graph 6 4 ↔ True := by decide
  have a6_5 : graph 6 5 ↔ False := by decide
  have a6_6 : graph 6 6 ↔ False := by decide
  have a6_7 : graph 6 7 ↔ True := by decide
  have a6_8 : graph 6 8 ↔ False := by decide
  have a6_9 : graph 6 9 ↔ True := by decide
  have a6_10 : graph 6 10 ↔ False := by decide
  have a6_11 : graph 6 11 ↔ False := by decide
  have a6_12 : graph 6 12 ↔ False := by decide
  have a7_0 : graph 7 0 ↔ False := by decide
  have a7_1 : graph 7 1 ↔ True := by decide
  have a7_2 : graph 7 2 ↔ False := by decide
  have a7_3 : graph 7 3 ↔ True := by decide
  have a7_4 : graph 7 4 ↔ False := by decide
  have a7_5 : graph 7 5 ↔ False := by decide
  have a7_6 : graph 7 6 ↔ True := by decide
  have a7_7 : graph 7 7 ↔ False := by decide
  have a7_8 : graph 7 8 ↔ True := by decide
  have a7_9 : graph 7 9 ↔ False := by decide
  have a7_10 : graph 7 10 ↔ False := by decide
  have a7_11 : graph 7 11 ↔ False := by decide
  have a7_12 : graph 7 12 ↔ False := by decide
  have a8_0 : graph 8 0 ↔ True := by decide
  have a8_1 : graph 8 1 ↔ False := by decide
  have a8_2 : graph 8 2 ↔ False := by decide
  have a8_3 : graph 8 3 ↔ False := by decide
  have a8_4 : graph 8 4 ↔ True := by decide
  have a8_5 : graph 8 5 ↔ True := by decide
  have a8_6 : graph 8 6 ↔ False := by decide
  have a8_7 : graph 8 7 ↔ True := by decide
  have a8_8 : graph 8 8 ↔ False := by decide
  have a8_9 : graph 8 9 ↔ False := by decide
  have a8_10 : graph 8 10 ↔ False := by decide
  have a8_11 : graph 8 11 ↔ False := by decide
  have a8_12 : graph 8 12 ↔ False := by decide
  have a9_0 : graph 9 0 ↔ True := by decide
  have a9_1 : graph 9 1 ↔ False := by decide
  have a9_2 : graph 9 2 ↔ False := by decide
  have a9_3 : graph 9 3 ↔ True := by decide
  have a9_4 : graph 9 4 ↔ False := by decide
  have a9_5 : graph 9 5 ↔ True := by decide
  have a9_6 : graph 9 6 ↔ True := by decide
  have a9_7 : graph 9 7 ↔ False := by decide
  have a9_8 : graph 9 8 ↔ False := by decide
  have a9_9 : graph 9 9 ↔ False := by decide
  have a9_10 : graph 9 10 ↔ False := by decide
  have a9_11 : graph 9 11 ↔ False := by decide
  have a9_12 : graph 9 12 ↔ False := by decide
  have a10_0 : graph 10 0 ↔ True := by decide
  have a10_1 : graph 10 1 ↔ True := by decide
  have a10_2 : graph 10 2 ↔ True := by decide
  have a10_3 : graph 10 3 ↔ False := by decide
  have a10_4 : graph 10 4 ↔ True := by decide
  have a10_5 : graph 10 5 ↔ False := by decide
  have a10_6 : graph 10 6 ↔ False := by decide
  have a10_7 : graph 10 7 ↔ False := by decide
  have a10_8 : graph 10 8 ↔ False := by decide
  have a10_9 : graph 10 9 ↔ False := by decide
  have a10_10 : graph 10 10 ↔ False := by decide
  have a10_11 : graph 10 11 ↔ False := by decide
  have a10_12 : graph 10 12 ↔ False := by decide
  have a11_0 : graph 11 0 ↔ True := by decide
  have a11_1 : graph 11 1 ↔ True := by decide
  have a11_2 : graph 11 2 ↔ True := by decide
  have a11_3 : graph 11 3 ↔ True := by decide
  have a11_4 : graph 11 4 ↔ False := by decide
  have a11_5 : graph 11 5 ↔ False := by decide
  have a11_6 : graph 11 6 ↔ False := by decide
  have a11_7 : graph 11 7 ↔ False := by decide
  have a11_8 : graph 11 8 ↔ False := by decide
  have a11_9 : graph 11 9 ↔ False := by decide
  have a11_10 : graph 11 10 ↔ False := by decide
  have a11_11 : graph 11 11 ↔ False := by decide
  have a11_12 : graph 11 12 ↔ False := by decide
  have a12_0 : graph 12 0 ↔ False := by decide
  have a12_1 : graph 12 1 ↔ False := by decide
  have a12_2 : graph 12 2 ↔ False := by decide
  have a12_3 : graph 12 3 ↔ False := by decide
  have a12_4 : graph 12 4 ↔ False := by decide
  have a12_5 : graph 12 5 ↔ False := by decide
  have a12_6 : graph 12 6 ↔ False := by decide
  have a12_7 : graph 12 7 ↔ False := by decide
  have a12_8 : graph 12 8 ↔ False := by decide
  have a12_9 : graph 12 9 ↔ False := by decide
  have a12_10 : graph 12 10 ↔ False := by decide
  have a12_11 : graph 12 11 ↔ False := by decide
  have a12_12 : graph 12 12 ↔ False := by decide
  simp only [calcEnergy,z13,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a0_8,a0_9,a0_10,a0_11,a0_12,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a1_8,a1_9,a1_10,a1_11,a1_12,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a2_8,a2_9,a2_10,a2_11,a2_12,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a3_8,a3_9,a3_10,a3_11,a3_12,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a4_8,a4_9,a4_10,a4_11,a4_12,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a5_8,a5_9,a5_10,a5_11,a5_12,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a6_8,a6_9,a6_10,a6_11,a6_12,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7,a7_8,a7_9,a7_10,a7_11,a7_12,a8_0,a8_1,a8_2,a8_3,a8_4,a8_5,a8_6,a8_7,a8_8,a8_9,a8_10,a8_11,a8_12,a9_0,a9_1,a9_2,a9_3,a9_4,a9_5,a9_6,a9_7,a9_8,a9_9,a9_10,a9_11,a9_12,a10_0,a10_1,a10_2,a10_3,a10_4,a10_5,a10_6,a10_7,a10_8,a10_9,a10_10,a10_11,a10_12,a11_0,a11_1,a11_2,a11_3,a11_4,a11_5,a11_6,a11_7,a11_8,a11_9,a11_10,a11_11,a11_12,a12_0,a12_1,a12_2,a12_3,a12_4,a12_5,a12_6,a12_7,a12_8,a12_9,a12_10,a12_11,a12_12,if_true,if_false,ee]
  ring

lemma part_ev (b : ℤ) (T : Bits) (i : V) :
    linearValue b (part T i) = if T i then b ^ mark i else 0 := by
  rw [linearValue,z13_eq]
  by_cases h : T i = true <;> simp [part, h, ite_mul]
def hline (b : ℤ) (k : ℕ) (u i : V) : ℤ :=
  if i = u then linearValue b (fun j => if k.testBit j.val then -1 else 1)
  else if k.testBit i.val then 2 * b ^ mark i else 0
lemma hline_ok (b : ℤ) (w k : ℕ) (u i : V) (l h : Imp m) :
    linearValue b ((H w k u l h).A i) = hline b k u i := by
  by_cases e : i = u
  · simp only [H,e,hline,if_true]
  · rw [linearValue,z13_eq]
    by_cases ht : k.testBit i.val = true <;> simp [H,e,hline,ht,ite_mul]

def htot (k : ℕ) (u j : V) : ℤ :=
  2*((if k.testBit j.val then -1 else 1)+(if j ≠ u ∧ k.testBit j.val then 2 else 0))
lemma total_ok (w k : ℕ) (u : V) (l h : Imp m) : total (H w k u l h).A = htot k u := by
  funext j
  have e (i : V) : (H w k u l h).A i j = (if i = u then (if k.testBit j.val then -1 else 1) else 0)
      + (if i = j then (if j ≠ u ∧ k.testBit j.val then 2 else 0) else 0) := by
    by_cases hi : i = j
    · subst j
      by_cases hu : i = u <;> simp [H,hu]
    · by_cases hu : i = u
      · subst i
        simp [H,hi]
      · simp [H,hu,hi]
  simp only [total,z13_eq,e,sum_add_distrib,htot]
  simp

def fastVal (b : ℤ) : Pick m → ℤ
 | .norm p => gapVal graph b p.A
 | .pivot _ k u _ _ => linearValue b (htot k u) * linearValue b (htot k u) - 25 * ee (hline b k u)
 | .keep _ T P t _ => 4 * (linearValue b one * linearValue b one) +
      linearValue b (surplus T) * linearValue b (price T P t) -
      100 * ee (fun i => if T i then b ^ mark i else 0)
lemma fv_ok (b : ℤ) (p : Pick m) : p.value graph b = fastVal b p := by
  cases p with
  | norm p => rfl
  | pivot w k u l h =>
    have e : policyVal b graph (H w k u l h).A = ee (hline b k u) := by
      rw [← ee_ok]
      simp only [policyVal,calcEnergy,hline_ok]
    simp only [Pick.value,fastVal,gapVal,total_ok,e]
  | keep w T P t c =>
    have e : policyVal b graph (part T) = ee (fun i => if T i then b ^ mark i else 0) := by
      rw [← ee_ok]
      simp only [policyVal,calcEnergy,part_ev]
    simp only [Pick.value,fastVal,dv,e]
end Terminal8.Quick

namespace Terminal8.Quick
open H1Mix H1Mix.DProof H1Mix.QuadraticCertificate H1Mix.AffineCoeffBound H1Mix.SidonPacking
open H1Mix.AffinePackedValue H1Mix.AffineEnergy Finset
variable {m : ℕ}

def val (c : Packet m) (f : Fin m → L) : ℤ :=
  (PackedGuardMask.mask c.bits 213 : ℤ) +
    ((c.ps.map fun p => (p.weight : ℤ) * fastVal (FastPacked.base c.bits) p).sum -
      genVal (FastPacked.base c.bits) f c.pt c.st 0 0)
lemma val_eq (c : Packet m) (f : Fin m → L) : c.masked graph f = val c f := by
  simp only [Packet.masked,fv_ok,val]
def check (c : Packet m) (f : Fin m → L) : Bool :=
  !c.ps.isEmpty && c.ps.all (fun p => p.check graph f) &&
    decide (2 * cap c f < FastPacked.guard c.bits) &&
      PackedGuardMask.check c.bits 213 (val c f)
lemma check_ok (c : Packet m) (f : Fin m → L) (hc : check c f = true) : c.check graph f = true := by
  simp only [Packet.check,check,Bool.and_eq_true,decide_eq_true_eq,val_eq] at *
  exact ⟨⟨hc.1.1,lt_of_le_of_lt (mul_le_mul_of_nonneg_left (cap_ok c f) (by norm_num)) hc.1.2⟩,hc.2⟩
def fast (n t : ℕ) : Tree → Bool
  | .win ps pt st => check (decode n ps pt st) (table (n+1) 2 t)
  | .cut p l r =>
    let q := negative 2 p
    decide (∀ j, unpackL 2 q j = -unpackL 2 p j) &&
      fast (n+1) (insert 2 p t) l && fast (n+1) (insert 2 q t) r
theorem fast_ok (t : Tree) (n q : ℕ) (h : fast n q t = true) : Tree.check graph 2 n q t = true := by
  induction t generalizing n q with
  | win ps pt st => exact check_ok _ _ h
  | cut p l r hl hr =>
    simp only [fast,Tree.check,Bool.and_eq_true] at *
    exact ⟨⟨h.1.1,hl _ _ h.1.2⟩,hr _ _ h.2⟩
theorem close (s : State) (t : Tree) (h : fast s.1 s.2 t = true) : Covers s :=
  ⟨t,fast_ok t s.1 s.2 h⟩
end Terminal8.Quick

namespace Terminal8.Limits
open H1Mix H1Mix.DProof H1Mix.QuadraticCertificate H1Mix.AffineCoeffBound H1Mix.SidonPacking
open H1Mix.AffinePackedValue H1Mix.AffineEnergy Finset
variable {m : ℕ}

lemma cell_le (t : ℕ) (i : Fin m) (j : V) : |table m 2 t i j| ≤ 4 := by
  have h (z : ℕ) : |((z % 8 : ℕ) : ℤ) - 4| ≤ 4 := by
    rw [abs_le]
    omega
  exact h (t / 2^((13*i.val+j.val)*3))

def productsCap (ts : List (ProductTerm m)) : ℤ :=
  2704 * ((ts.map Prod.fst).sum : ℕ)

lemma productsCap_ok (t : ℕ) (ts : List (ProductTerm m)) :
    (ts.map (fun u => (u.1 : ℤ) * (linNorm (table m 2 t u.2.1) * linNorm (table m 2 t u.2.2)))).sum ≤ productsCap ts := by
  have h (i : Fin m) : linNorm (table m 2 t i) ≤ 52 := by
    exact (Quick.zabs _ 4 (cell_le t i)).trans (by norm_num)
  unfold productsCap
  induction ts with
  | nil => simp
  | cons u ts ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
    apply add_le_add _ ih
    rw [mul_comm (2704 : ℤ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (mul_le_mul (h _) (h _) (norm_nonneg _) (by norm_num)).trans (by norm_num)

def cap (c : Packet m) : ℤ :=
  (c.ps.map fun p => (p.weight : ℤ) * Quick.bound p).sum +
    (productsCap c.pt + (c.st.map (fun u => (u.1 : ℤ)*(linNorm u.2*linNorm u.2))).sum)
lemma cap_ge (t : ℕ) (c : Packet m) : Quick.cap c (table m 2 t) ≤ cap c := by
  simp only [Quick.cap,genBound,cap,Nat.cast_zero,zero_mul,add_zero]
  exact add_le_add_right (add_le_add_left (productsCap_ok t _) _) _

def check (c : Packet m) (t : ℕ) : Bool :=
  !c.ps.isEmpty && c.ps.all (fun p => p.check graph (table m 2 t)) &&
    decide (2 * cap c < FastPacked.guard c.bits) &&
      PackedGuardMask.check c.bits 213 (Quick.val c (table m 2 t))
lemma check_ok (c : Packet m) (t : ℕ) (hc : check c t = true) : c.check graph (table m 2 t) = true := by
  apply Quick.check_ok
  simp only [Quick.check,check,Bool.and_eq_true,decide_eq_true_eq] at *
  exact ⟨⟨hc.1.1,lt_of_le_of_lt (mul_le_mul_of_nonneg_left (cap_ge t c) (by norm_num)) hc.1.2⟩,hc.2⟩
def fast (n t : ℕ) : Tree → Bool
  | .win ps pt st => check (decode n ps pt st) t
  | .cut p l r =>
    let q := negative 2 p
    decide (∀ j, unpackL 2 q j = -unpackL 2 p j) &&
      fast (n+1) (insert 2 p t) l && fast (n+1) (insert 2 q t) r
theorem fast_ok (t : Tree) (n q : ℕ) (h : fast n q t = true) : Tree.check graph 2 n q t = true := by
  induction t generalizing n q with
  | win ps pt st => exact check_ok _ _ h
  | cut p l r hl hr =>
    simp only [fast,Tree.check,Bool.and_eq_true] at *
    exact ⟨⟨h.1.1,hl _ _ h.1.2⟩,hr _ _ h.2⟩
theorem close (s : State) (t : Tree) (h : fast s.1 s.2 t = true) : Covers s :=
  ⟨t,fast_ok t s.1 s.2 h⟩
end Terminal8.Limits

namespace Terminal8.EdgeCheck
open H1Mix H1Mix.DProof H1Mix.QuadraticCertificate H1Mix.AffineCoeffBound H1Mix.SidonPacking
open H1Mix.AffinePackedValue H1Mix.AffineEnergy Finset
variable {m : ℕ}

def sparseI (P : Bits) : Bool := !((P 0 && P 8) ||
  (P 0 && P 9) ||
  (P 0 && P 10) ||
  (P 0 && P 11) ||
  (P 1 && P 5) ||
  (P 1 && P 7) ||
  (P 1 && P 10) ||
  (P 1 && P 11) ||
  (P 2 && P 5) ||
  (P 2 && P 6) ||
  (P 2 && P 10) ||
  (P 2 && P 11) ||
  (P 3 && P 4) ||
  (P 3 && P 7) ||
  (P 3 && P 9) ||
  (P 3 && P 11) ||
  (P 4 && P 6) ||
  (P 4 && P 8) ||
  (P 4 && P 10) ||
  (P 5 && P 8) ||
  (P 5 && P 9) ||
  (P 6 && P 7) ||
  (P 6 && P 9) ||
  (P 7 && P 8))
set_option synthInstance.maxSize 20000 in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem placed : ∀ i j : V, graph i j → ((i = 0 ∧ j = 8) ∨
    (i = 0 ∧ j = 9) ∨
    (i = 0 ∧ j = 10) ∨
    (i = 0 ∧ j = 11) ∨
    (i = 1 ∧ j = 5) ∨
    (i = 1 ∧ j = 7) ∨
    (i = 1 ∧ j = 10) ∨
    (i = 1 ∧ j = 11) ∨
    (i = 2 ∧ j = 5) ∨
    (i = 2 ∧ j = 6) ∨
    (i = 2 ∧ j = 10) ∨
    (i = 2 ∧ j = 11) ∨
    (i = 3 ∧ j = 4) ∨
    (i = 3 ∧ j = 7) ∨
    (i = 3 ∧ j = 9) ∨
    (i = 3 ∧ j = 11) ∨
    (i = 4 ∧ j = 6) ∨
    (i = 4 ∧ j = 8) ∨
    (i = 4 ∧ j = 10) ∨
    (i = 5 ∧ j = 8) ∨
    (i = 5 ∧ j = 9) ∨
    (i = 6 ∧ j = 7) ∨
    (i = 6 ∧ j = 9) ∨
    (i = 7 ∧ j = 8) ∨
    (i = 8 ∧ j = 0) ∨
    (i = 9 ∧ j = 0) ∨
    (i = 10 ∧ j = 0) ∨
    (i = 11 ∧ j = 0) ∨
    (i = 5 ∧ j = 1) ∨
    (i = 7 ∧ j = 1) ∨
    (i = 10 ∧ j = 1) ∨
    (i = 11 ∧ j = 1) ∨
    (i = 5 ∧ j = 2) ∨
    (i = 6 ∧ j = 2) ∨
    (i = 10 ∧ j = 2) ∨
    (i = 11 ∧ j = 2) ∨
    (i = 4 ∧ j = 3) ∨
    (i = 7 ∧ j = 3) ∨
    (i = 9 ∧ j = 3) ∨
    (i = 11 ∧ j = 3) ∨
    (i = 6 ∧ j = 4) ∨
    (i = 8 ∧ j = 4) ∨
    (i = 10 ∧ j = 4) ∨
    (i = 8 ∧ j = 5) ∨
    (i = 9 ∧ j = 5) ∨
    (i = 7 ∧ j = 6) ∨
    (i = 9 ∧ j = 6) ∨
    (i = 8 ∧ j = 7)) := by decide +kernel
set_option synthInstance.maxSize 20000 in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
lemma sparse_ok (P : Bits) (h : sparseI P = true) :
    ∀ i j, P i = true → P j = true → ¬ graph i j := by
  intro i j hi hj he
  have h' : ¬(P 0 = true ∧ P 8 = true) ∧
    ¬(P 0 = true ∧ P 9 = true) ∧
    ¬(P 0 = true ∧ P 10 = true) ∧
    ¬(P 0 = true ∧ P 11 = true) ∧
    ¬(P 1 = true ∧ P 5 = true) ∧
    ¬(P 1 = true ∧ P 7 = true) ∧
    ¬(P 1 = true ∧ P 10 = true) ∧
    ¬(P 1 = true ∧ P 11 = true) ∧
    ¬(P 2 = true ∧ P 5 = true) ∧
    ¬(P 2 = true ∧ P 6 = true) ∧
    ¬(P 2 = true ∧ P 10 = true) ∧
    ¬(P 2 = true ∧ P 11 = true) ∧
    ¬(P 3 = true ∧ P 4 = true) ∧
    ¬(P 3 = true ∧ P 7 = true) ∧
    ¬(P 3 = true ∧ P 9 = true) ∧
    ¬(P 3 = true ∧ P 11 = true) ∧
    ¬(P 4 = true ∧ P 6 = true) ∧
    ¬(P 4 = true ∧ P 8 = true) ∧
    ¬(P 4 = true ∧ P 10 = true) ∧
    ¬(P 5 = true ∧ P 8 = true) ∧
    ¬(P 5 = true ∧ P 9 = true) ∧
    ¬(P 6 = true ∧ P 7 = true) ∧
    ¬(P 6 = true ∧ P 9 = true) ∧
    ¬(P 7 = true ∧ P 8 = true) := by
    unfold sparseI at h
    simp only [Bool.not_eq_true',Bool.or_eq_false_iff] at h
    simp only [← Bool.and_eq_true,Bool.not_eq_true]
    tauto
  rcases placed _ _ he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals simp [hi,hj] at h'

def validate (p : Pick m) (f : Fin m → L) : Bool :=
  match p with
  | .norm a => a.check f
  | .pivot w b u l h => decide (0 < w ∧ b.testBit u.val = false ∧
    l.check f ((H w b u l h).A u) = true ∧
    h.check f (fun j => (if u = j then 2 else 0) - (H w b u l h).A u j) = true)
  | .keep w T P _ c => decide (0 < w ∧ c.check f (surplus T) = true ∧ sparseI P = true)
lemma validate_ok (p : Pick m) (f : Fin m → L) (h : validate p f = true) : p.check graph f = true := by
  cases p with
  | norm => exact h
  | pivot => exact h
  | keep w T P t c =>
    simpa only [Pick.check,decide_eq_true_eq] using
      (show 0 < w ∧ c.check f (surplus T) = true ∧ ∀ i j, P i = true → P j = true → ¬ graph i j from by
        simp only [validate,decide_eq_true_eq] at h
        exact ⟨h.1,h.2.1,sparse_ok _ h.2.2⟩)

def check (c : Packet m) (t : ℕ) : Bool :=
  !c.ps.isEmpty && c.ps.all (fun p => validate p (table m 2 t)) &&
    decide (2 * Limits.cap c < FastPacked.guard c.bits) &&
      PackedGuardMask.check c.bits 213 (Quick.val c (table m 2 t))
lemma check_ok (c : Packet m) (t : ℕ) (hc : check c t = true) : c.check graph (table m 2 t) = true := by
  apply Limits.check_ok
  simp only [Limits.check,check,Bool.and_eq_true,List.all_eq_true] at *
  exact ⟨⟨⟨hc.1.1.1,fun p hp => validate_ok _ _ (hc.1.1.2 _ hp)⟩,hc.1.2⟩,hc.2⟩

def fast (n t : ℕ) : Tree → Bool
  | .win ps pt st => check (decode n ps pt st) t
  | .cut p l r =>
    let q := negative 2 p
    decide (∀ j, unpackL 2 q j = -unpackL 2 p j) &&
      fast (n+1) (insert 2 p t) l && fast (n+1) (insert 2 q t) r
theorem fast_ok (t : Tree) (n q : ℕ) (h : fast n q t = true) : Tree.check graph 2 n q t = true := by
  induction t generalizing n q with
  | win ps pt st => exact check_ok _ _ h
  | cut p l r hl hr =>
    simp only [fast,Tree.check,Bool.and_eq_true] at *
    exact ⟨⟨h.1.1,hl _ _ h.1.2⟩,hr _ _ h.2⟩
theorem close (s : State) (t : Tree) (h : fast s.1 s.2 t = true) : Covers s :=
  ⟨t,fast_ok t s.1 s.2 h⟩
end Terminal8.EdgeCheck

namespace Terminal8.Digits
open H1Mix H1Mix.DProof H1Mix.QuadraticCertificate H1Mix.AffineCoeffBound H1Mix.SidonPacking
open H1Mix.AffinePackedValue H1Mix.AffineEnergy Finset
variable {m : ℕ}
def nz (f : V → ℕ) : ℕ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12
lemma nz_eq (f : V → ℕ) : nz f = ∑ i, f i := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,nz,← add_assoc]
  rfl
def bit (_b r j : ℕ) : ℕ := (r / 2^(j*3))%8
def take (t : ℕ) (i : Fin m) := t / 2^(39*i.val)
def asc (b r : ℕ) : ℕ := nz fun j => (bit b r j.val) <<< ((b+1)*mark j)
def basis (b : ℕ) : ℕ := nz fun j => 4 <<< ((b+1)*mark j)
def lv (b t : ℕ) (i : Fin m) : ℤ := (asc b (take t i) : ℤ) - (basis b : ℤ)

lemma td (b t : ℕ) (i : Fin m) (j : V) :
    table m 2 t i j = (bit b (take t i) j.val : ℤ) - 4 := by
  unfold table signed bit take
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  rw [show (13*i.val+j.val)*(2+1)=39*i.val+j.val*3 by omega]
  rfl
lemma bit_ev (b t : ℕ) (i : Fin m) :
    linearValue (FastPacked.base b) (table m 2 t i) = lv b t i := by
  unfold lv linearValue
  rw [z13_eq,asc,nz_eq,basis,nz_eq,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [td b,sub_mul,Nat.shiftLeft_eq,Nat.shiftLeft_eq,pow_mul,FastPacked.base]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

def generator (b t : ℕ) (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) : ℤ :=
  (pt.map (fun u => (u.1 : ℤ) * (lv b t u.2.1 * lv b t u.2.2))).sum +
  (st.map (fun u => (u.1 : ℤ) * (linearValue (FastPacked.base b) u.2 *
    linearValue (FastPacked.base b) u.2))).sum
lemma gen_eq (b t : ℕ) (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :
    genVal (FastPacked.base b) (table m 2 t) pt st 0 0 = generator b t pt st := by
  simp only [genVal,generator,bit_ev,Nat.cast_zero,zero_mul,add_zero]
def val (c : Packet m) (t : ℕ) : ℤ :=
  (PackedGuardMask.mask c.bits 213 : ℤ) +
    ((c.ps.map fun p => (p.weight : ℤ) * Quick.fastVal (FastPacked.base c.bits) p).sum -
      generator c.bits t c.pt c.st)
lemma val_ok (c : Packet m) (t : ℕ) :
    Quick.val c (table m 2 t) = val c t := by
  simp only [Quick.val,val,gen_eq]
end Terminal8.Digits

namespace Terminal8.Rapid
open H1Mix H1Mix.DProof H1Mix.QuadraticCertificate H1Mix.AffineCoeffBound H1Mix.SidonPacking
open H1Mix.AffinePackedValue H1Mix.AffineEnergy Finset
variable {m : ℕ}

def check (c : Packet m) (t : ℕ) : Bool :=
  !c.ps.isEmpty && c.ps.all (fun p => EdgeCheck.validate p (table m 2 t)) &&
    decide (2 * Limits.cap c < FastPacked.guard c.bits) &&
      PackedGuardMask.check c.bits 213 (Digits.val c t)
lemma check_ok (c : Packet m) (t : ℕ) (hc : check c t = true) : c.check graph (table m 2 t) = true := by
  apply EdgeCheck.check_ok
  simpa only [EdgeCheck.check,check,Digits.val_ok] using hc
def fast (n t : ℕ) : Tree → Bool
  | .win ps pt st => check (decode n ps pt st) t
  | .cut p l r =>
    let q := negative 2 p
    decide (∀ j, unpackL 2 q j = -unpackL 2 p j) &&
      fast (n+1) (insert 2 p t) l && fast (n+1) (insert 2 q t) r
theorem fast_ok (t : Tree) (n q : ℕ) (h : fast n q t = true) : Tree.check graph 2 n q t = true := by
  induction t generalizing n q with
  | win ps pt st => exact check_ok _ _ h
  | cut p l r hl hr =>
    simp only [fast,Tree.check,Bool.and_eq_true] at *
    exact ⟨⟨h.1.1,hl _ _ h.1.2⟩,hr _ _ h.2⟩
theorem close (s : State) (t : Tree) (h : fast s.1 s.2 t = true) : Covers s :=
  ⟨t,fast_ok t s.1 s.2 h⟩
end Terminal8.Rapid

namespace Terminal8
open Finset SimpleGraph H1Mix H1Mix.QuadraticCertificate H1Mix.SidonPacking H1Mix.DProof
open WeightTools
def rho0 : V → V := ![0,2,1,4,3,5,7,6,9,8,11,10,12]
def rho1 : V → V := ![5,10,11,6,7,0,3,4,8,9,1,2,12]
def rho2 : V → V := ![5,11,10,7,6,0,4,3,9,8,2,1,12]
def rho3 : V → V := ![8,3,6,1,10,9,2,11,0,5,4,7,12]
def cell (m : ℕ) : Finset V := univ.filter (fun i => m.testBit i.val = true)
def M : Fin 20 → ℕ := ![15,23,75,105,149,177,270,330,534,660,774,1128,1352,2224,2704,3168,3232,3392,3712,3840]
def e (j : V) : L := fun i => if i = j then 1 else 0
def cap (S : Finset V) : L := fun i => 2 - if i ∈ S then 5 else 0
def comparison (s t : ℕ) : L := fun i =>
  (if i ∈ cell s then 1 else 0) - (if i ∈ cell t then 1 else 0)
def initial (j : Fin 38) : L :=
  if h : j.val < 13 then e ⟨j.val,h⟩
  else if h : j.val < 33 then cap (cell (M ⟨j.val-13,by omega⟩))
  else if j.val = 33 then comparison 335 663
  else if j.val = 34 then comparison 335 3432
  else if j.val = 35 then comparison 335 3760
  else if j.val = 36 then comparison 663 3432
  else (fun i => -e 12 i)
set_option maxHeartbeats 4000000 in
theorem rows_eq : ∀ j i, table 38 2 code j i = initial j i := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem indM : ∀ j, ∀ i ∈ cell (M j), ∀ k ∈ cell (M j), ¬ graph i k := by decide +kernel

def perm0 : V ≃ V := ⟨rho0, ![0,2,1,4,3,5,7,6,9,8,11,10,12],
  by intro j; fin_cases j <;> rfl, by intro j; fin_cases j <;> rfl⟩
theorem auto0 : Preserves graph 12 perm0 :=
  ⟨by decide +kernel, by decide +kernel⟩

def perm1 : V ≃ V := ⟨rho1, ![5,10,11,6,7,0,3,4,8,9,1,2,12],
  by intro j; fin_cases j <;> rfl, by intro j; fin_cases j <;> rfl⟩
theorem auto1 : Preserves graph 12 perm1 :=
  ⟨by decide +kernel, by decide +kernel⟩

def perm2 : V ≃ V := ⟨rho2, ![5,11,10,7,6,0,4,3,9,8,2,1,12],
  by intro j; fin_cases j <;> rfl, by intro j; fin_cases j <;> rfl⟩
theorem auto2 : Preserves graph 12 perm2 :=
  ⟨by decide +kernel, by decide +kernel⟩

def perm3 : V ≃ V := ⟨rho3, ![8,3,6,1,10,9,2,11,0,5,4,7,12],
  by intro j; fin_cases j <;> rfl, by intro j; fin_cases j <;> rfl⟩
theorem auto3 : Preserves graph 12 perm3 :=
  ⟨by decide +kernel, by decide +kernel⟩

lemma goodComp (w : V → ℝ) (s t : ℕ)
    (h : (∑ i ∈ cell t, w i) ≤ ∑ i ∈ cell s, w i) :
    0 ≤ evalLinear (comparison s t) w := by
  have a : evalLinear (comparison s t) w =
      (∑ i ∈ cell s, w i) - ∑ i ∈ cell t, w i := by
    simp [evalLinear,comparison,sub_mul,sum_sub_distrib,ite_mul]
  exact a.symm ▸ sub_nonneg.mpr h

lemma goodCap (w : V → ℝ) (I : Finset V) (hm : (∑ i, w i) = 1)
    (h : 5 * (∑ i ∈ I, w i) < 2) : 0 ≤ evalLinear (cap I) w := by
  have a : evalLinear (cap I) w = 2 * (∑ i,w i) - 5 * (∑ i ∈ I,w i) := by
    simp [evalLinear,cap,sub_mul,sum_sub_distrib,ite_mul,mul_sum]
  rw [a, hm, mul_one]
  exact sub_nonneg.mpr h.le

set_option maxHeartbeats 6000000 in
theorem weighted (tree : Covers base)
    (u : V → ℝ) (hu : ∀ i, 0 ≤ u i) (hm : (∑ i, u i) = 1)
    (hz : ∀ i, 12 ≤ i.val → u i = 0) (hc : Caps graph u) : Half graph u := by
  obtain ⟨p,hp,ho⟩ := WeightTools.orient graph 12 u
    (fun w => ∑ i ∈ cell 335, w i) (fun w => ∑ i ∈ cell 663, w i)
  let w : V → ℝ := u ∘ p
  have hw (i) : 0 ≤ w i := hu (p i)
  have hm' : (∑ i, w i) = 1 := (p.sum_comp u).trans hm
  have hcap : Caps graph w := cap_map p hp u hc
  have hzero : w 12 = 0 := hz _ (hp.2 12 (by decide))
  have z0 : (∑ j ∈ cell 663, w j) ≤ ∑ j ∈ cell 335, w j := by
    rw [← WeightTools.move perm0 (cell 335) (cell 663) (by decide +kernel) w]
    exact (ho perm0 auto0).1
  have z1 : (∑ j ∈ cell 3432, w j) ≤ ∑ j ∈ cell 335, w j := by
    rw [← WeightTools.move perm1 (cell 335) (cell 3432) (by decide +kernel) w]
    exact (ho perm1 auto1).1
  have z2 : (∑ j ∈ cell 3760, w j) ≤ ∑ j ∈ cell 335, w j := by
    rw [← WeightTools.move perm2 (cell 335) (cell 3760) (by decide +kernel) w]
    exact (ho perm2 auto2).1
  have z3 : (∑ j ∈ cell 3432, w j) ≤ ∑ j ∈ cell 663, w j := by
    rw [← WeightTools.move perm3 (cell 663) (cell 3432) (by decide +kernel) w]
    apply (ho perm3 auto3).2
    exact WeightTools.move perm3 (cell 335) (cell 335) (by decide +kernel) w
  have hrow : ∀ j, 0 ≤ evalLinear (table 38 2 code j) w := by
    intro j
    rw [funext (rows_eq j)]
    unfold initial
    split
    · simpa [e,evalLinear,ite_mul] using hw (⟨j.val,by assumption⟩ : V)
    split
    · exact goodCap w _ hm' (hcap _ (indM _))
    split
    · exact goodComp w 335 663 z0
    split
    · exact goodComp w 335 3432 z1
    split
    · exact goodComp w 335 3760 z2
    split
    · exact goodComp w 663 3432 z3
    · simp [evalLinear,e,ite_mul,hzero]
  apply WeightTools.pull p hp u
  obtain ⟨t,hit⟩ := tree
  exact Tree.sound graph t 2 37 code hit w hm' hw hrow

end Terminal8

namespace Terminal8
open H1Mix H1Mix.DProof
def s1 := a base 235643714411
def s22 := b base 235643714411
def s2 := a s1 235882272605
def s3 := b s1 235882272605
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c2 : Covers s2 := Rapid.close s2 (.win [0x4ece6f5c82ee414fe,0x3541a9085d20297e,0x27df516894dc0297e,0x34df465c99c80297e,0x8402936d293c1c040cad6be,0x10774c1e2dc81b940cafb4e,6632387903498576,0x7b1b863940d6a3] 0x1ac7c7df75f7d30b0f54f18685aed55ec4fb76dde2b75f4e3d3c622b8f8f3d6257f5d560cc56d0e30d8ee5fd2c03fd91dc86880797c457a3d486974e7dd741bb36080ffe26d8460a5175d3f189ede841225e22746a65c02f1da6bba9fd81dd22707a3c4b4fc0eeb93bfb636ff3bbf65928842fa11f4f864ecd640267491fe5bc88e2f3363632621a9e80f8615fe8f95220555d5f44a9bbcd8e23f2bc2ef2d29f2df65ec63d31210a8447439960b2ca8efe6deb706e099d8d4db799e3eab58735c0c5b01755857f2a0c2026a1e248eeb729b9fa6e02e4995cc860a04634f1df63f8ba9f8c642c54cc19680e1209cc4f0a68f57fce000a16cf2ff6b22291a246d5ecacfbe066d6d41e22d7b84ee60b1f1849f49e126c6722e5564b72038da662bbc336982adca325fde93f7100c74fe01c3a63ee444c91c7fa04cf7c59f18407035afd48230f41 0) (by decide +kernel)
def s4 := a s3 235911633771
def s7 := b s3 235911633771
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c4 : Covers s4 := Rapid.close s4 (.cut 237794940779
(.win [6404622783742,0x7953d89c14fe,0x59b6e717f800a297e,0x358a0239b800a297e,0x41b70c08610e7,0x7c491408614a3,0x2571ce3d4254eb13,0x734c1303e8d682,52586257592814,40863903527406,0x64545e7431ee] 0x3748015a2812fbbcbe8b3bf8e8889f3508f5b9f161d655e726dddcf82d92e43c38295d1a13cb99e7af24c0f4ff30c097f0cd308036b61d41c3a2d078b8da3c438ef40693d4f509776bd6a289e404e48c1d919191b804c4222f7e2a6fda7b9517f7bfd69f53d470319613aa1bde75e14c87bb28e876c4909f33453ea0bc7960ee00292c104958a416236f900bbf5d77c81261be2be527b800ff80f9fd50f32094c4065d82a6700354c10bab9a08e6065940ee1093a016334d10c25cf08a1005c8 0xcd1248d4b64b670472cb24b1bd791c92c72c7016103)
(.win [0xbd7adca82e2314414fe,0x3d85ce1935a9b17f800a297e,0x3880e1bf5533639b800a297e,0x8b8c2590a496303e8d682,0x137e8277922f45bc00ad6ae,0x18898407db3b13431ee,0xb3bc1715345e7431ee,0xaff390cf54fbf431ee,0x144ae524e63fbf431ee] 0x53f84efde5fcd77a7ccf7e1f613884100866d812d693afdfc80256282f92cd8ec71e0123c2a8e21d6fa7b32e04b486edda48364fc7819c8aeb57a06200cee42cbc87a1d762227737762113d46b8cf1b305d92ccec9f8960a8e9b00cac2d0a072a2effb5c32b2a7fc6c956056cc76a2a128d968190a0b947a92051db0cd6a172ed6fb609cba941585a02c2efda2c735753ca3d4e4133a470a17fd45a6e70c672946a26ea919fbcaffbe8b553f3da19bfae5db67aaa986b554ddee41eed4c3083d28098602b87de0e61edfde24e57fd54ddee463a95f09d3b36dc50134c9092841b3188ea2bf241db2fba81706a1f5d1a68b347e6438c0026b604353c49b3aef44c78c712eef74d8e3ce1873174d8d2bfe0366e4c15aa859eb1e3421e2b84719f35b4eefd70fdc16842d18e84c6a02d5d3e7f80071bacd6121813ab2e8005b101bbf76f1bbf1283a27782ce18fb9e96c9ecc3ad2c4d4c1800a16c045ecfab06d26d0ac57b125c7bb0164f951e45ed3aaf1c7725486586009dfb029e1c505daca073c2c2b440a4224b827c7aebd6631818cdf1d6cad0e16d7a3aeebf3693cd68c38e00a3f1d8108c71764c1d375842e2262e1d3281060f5f0ff702d384a3c64a10c2c13c9 0x83ef76a5709bbab9450081)) (by decide +kernel)
def s8 := a s7 235643714285
def s9 := b s7 235643714285
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c8 : Covers s8 := Rapid.close s8 (.win [0x830e790f1800a297e,0x5ee19430d800a297e,163763720423,0xd6c7d303e8d682,239600939495,8606834223350969,0x37fca1408614a1] 0xab58bb335a24acd96c32d66c4e57e7e58faef4a35ef95894713c00f0ecb297cd4e9da909d0b1569a5e817b46384c8b9d6a6678cb9cd70b7e2bc32697eb4f39e6c81a37ddd7eec54f6c23088f956c42eee23fbee0588bfa0eed7dd91e0a6cb57c02169b4f70f0f95ded25daf9533f5d14ea0bb88dbe6fa23285ac0922a34f599cc35cfb9130bc75a4eb6ac45d59e1902550788e6bdb5a45451374e15f34679a20e4b09456eaa9b9a7c5b622db340fb729bbf302ba71568319fef29e7f5812700205f0442a304a1106c7 0x1aa2a96eaea2a4ddd5cad8cad97bf81a083) (by decide +kernel)
def s10 := a s9 235911633773
def s15 := b s9 235911633773
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c10 : Covers s10 := Rapid.close s10 (.cut 237761910507
(.win [0x920f5d58d6400a297e,0x676724e50e400a297e,0xf073190384eb17,0x1b967b2603802952,0x9bf9c640418d682,2356996223463,0x12eb7dcebd600ace1e,0x3ff0bec0bd600ace1e,0x9bfa6e814b3,931947946979838,786821166674430,0x3a7de142431fe] 0xeb5c468465666c9a69b7fa1115b8fd9719962f282406f6aef2f89d50b16411a3d43708d5b8e8849d55917ee61c9ca1692090d857a4b5a24ed4c652f12bdf82ef28db77683be936248858be001697fca5b73b4b31f60bf18fb2d982ee07222c0111c958d22b348664b4b922bfbf67254d8433da2f99d052e9dc8f148e1ac44a4ea5b55f34c541eed1d6a35123892f8345e7a9217658ce8b675c40c5d9b8a62439f390aa9eae80b7cd328d5abbb05e93b941d0cf2c3d17f344230b241b08b14633e40fbcc22af98cad4f3037e620e43c006e598f3db7810b5b0ca150842 0x8cd9266d491dd48a01248dcb24b29f591cb2c92c6dba112571bb2db265d11c92c72c7022105)
(.cut 235882338141
(.win [0x2872066b7e0db44cebe00a297e,0xb167e0a937999431f7600a297e,0x1f6ae7f3cb0ddc24c3982952,0xa274361d5b82e70c430d682,0x4d32153751a24abd16e00ad6ae,0x3529309cc3bb5d831e7,0x59c89e4ce5069738e400ace1e,0x436d75f5960e70e599c00ace1e,0x98e267d2fad4be414b3,0xaf0c39300fe19dc439ceb03,0x213eb806e5d6f8031e1,0x1c74162e3647ae42956] 0x2c7be29bb0a2cc5c7921039ef31ac95bd966365bb2c111aa702dc973c1076d02636882b7b72aa5906ff011babf85b60f9c97f1ae2db874eac51bbd79187e36917fc373640825ab99dc3e18109785661cb4cf77f638b1c99bfcf8eca172ad1df32fbfb59efe040234d7bf2739fbade83f8b2c24f8b3626156ec8f91f4a8d480e464f8260597d0dc931f0c71bba680afa382d4b0e55ff3e6a314c2cdca78756e9f975b185c11e4e31ba6daa83970a6a4e34df9fcfa66ff3d94d293298269d95c9564a03e961038be80053ce0d5de1a5f0747490243f8e7ef71bcd226f3b2cec65fa5f23b6ad2d7394eb230e65f6b38560651773b4a039c10fb1c778a210b550ec133a5fc46e4f98e6e92d3d4db0e41e46feea6fa2720352289e928235e5f3001318e7787ed5181576a53f12fe6c504d601255d16b624ff5dcb1dd33f044f9931e1384382539f5eb3f513cc12701d5e0f46e6059a55f1f069fd4430a3f787f5d3900e8ae66a341de6232383d67cad73976781215b82f000fe0c25b7f17963222c9abe306dd23aa19bab6c4e68920e1b666f13084648da247b23842263573736a5cb04c2a31972036e643c2a0c82ddb31814cfdaec235d920fe0c25b7f17c21babbac59351e2822968d5db018b820b27163224aba61207558d112ec10f29810e2b6e608c3518c2 0x7d2c7d33474499b524775a30e061c03922491b964962f84adb7f23011cb2c92c6c64103)
(.win [0xff100c5e975173664cebe00a297e,0xc3dc7604c9cff2e831f7600a297e,0x3eec977d0494555eeec3842952,0xc2af8416a0e08082c8430d682,0x8e183a7eb4ce42a8bd16400ad6ae,0x661537f20c187181831e7,0x81acd69d06144c64e599c00ace1e,0x12d23155505264b30414b3,0x1bc3190e74831eeb6c439ceb03,0x4a195026c2340a1e831e1,0x16b6558df103e35cfc3842b52,0x2edaef6e5cd75d94d72d400ad4ae] 0x13691599a629a9ac1b8414f718327250c83952f509ef54a5f0bcba07a8b0bd761e899acd2dfdf8757b2135ec536229f002a979d4052b9ea53d1c46909b0b11544d8b70734d20e93f5bedc05c0dc2c063c09d93b2e323efb93cee05ccfd354f518e4fae0be9e37f322e0b9f38e7eab1511ffc12f2e232dd5286f5b42d3bb5f640b8c3700e0359a7235c9f3dbe267d1e4341d40d806d7b9eb6b5edebb96c1d7530f874df83e2ffd739ef51ca8fa044041ee85bf05c505d677128ed19d1f91b5b6d581c842a760b5985ab22a11518bd80aa282b29fca5a11d8cce5fc3f8d7d0b3e9d001804a411ac881c87e1c1ea7db4d0916fe1dcb9d921f02917d62989b0bb0500b72ec368a7379a422e4aca0af22e352c9049af3fcc506d6da1df6001fca67259aa01f7441105d7f4a56451865a7ef5079f4300fa7d13e4526a77c024f6df7555ff863140a0e523588b0549e24fc819f1e20414382203c61ea468ff6609a4f75230ccadff841fe7e825a197bfe484f2d08c14de0a9ec0827ce503b8b33348a301ff1b35858e21e4068412630b019e9cc4dcb2c037d2dedf393f78a6dd597bfb80046fe9ddee47d1658d06075d42942638c4e0153942ce37bea029a1c08cfe8d0f8232910bdeef94eae685d2caa521ddbbb8424c5d27a753d956101b94efbb2057b396063b6e1b94f11ecb1a335895c595f910c51030c45c30aa68f401adf1fe5ebc2e7c2209dbb54899fedb1409d6340d7de4a71e2c0ba1fbf031610f921ae23afcb03c92e308b1475ce58fd79b405687622f8a29c630c3f1d43 0x12bcf35e435c211266d491dd66ed58c2dd1abdc492372c92c37831fd9190f3311cb2c92c6c76103))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c15 : Covers s15 := Rapid.close s15 (.cut 235882272619
(.cut 237791197933
(.win [0x899b71e82014fe,0x3825dd2d014297e,0x2b6c187ea439ceb13,0xdb6e3a3039ceb17,378842564536658,0x4cce70a4c388d682,559770486183091,60690200539639,0xbf7f552f039cca07,0xe032ee79599800ace0e,0x849b40492b9800ace0e,68083620566674,8646348772539] 0x7e365d17bcdbdb07be53fdda9dcfce45b216c58394be70a52c5fb808783760d592bf231195a6bcc054f7e383edd6c4de94fd7750c13fb1ca7e64c3a4dc2c596289dc4dfcecfd72ce0f05f5afc88d591df6d7d82e56d348c64e1bfb889d145aaf840cf2ab25edc77ec6438a405453e2901514ea0e1cb08917f3507f9b2f0b10b236f5cb58dba1ff1c05453a83872aad5638bf24949cf2ce8db5b0d5aee4da1bfca21aa9c5b6f176334a78799000b0ead7743370de43d63985db5a8574a5e1ac6a3e7449771b4ce16b9d95d9bc303edac70211ab01c784c54ef1204faf9c2ef099fa4c1a0ab9 0)
(.win [0xaabd1e82014fe,0x423502d014297e,0x38946070839ceb13,33196735211858,46274665518259,0x8991406839ceb03,6259826242039,0x10eb4249039cca07,0x13a2bb19599800ace0e,0xa2d3c092b9800ace0e,0x28afe662c388d692,0xb24a3d643400aab4e] 0x16486484d2ccc59ff32513a7d26356dea5e5c33fe1197c131f11edb0797dee9f07415f760d1869991d0ba7eb9e12ea339f31b2d10c73c0f6b966f965c3bbc405bc66b10be4b1f6dad94b3e996bb750528363ac54d796cbaae14fff654f9171802af7e300559e6d415ccb9e7176eed99c24c8a58aead5a4d6985974f551e1813f075d8c0157be5db915ed6b0b96ed4baa5117e72a3d365509811617167622a5e35c7648d9a6e166b35fb0cb9166d2c8698e7e062ba83eb389092cf83e77a02ab09af0e04179cfc7830d67a724607fa2097dae5cc17093c 0))
(.cut 235882338141
(.win [0x20a16e39e82014fe,0x681289bfd44e600a297e,0x3d8176a44332000acf9e,0x5096f05e0eb13,0xc96581f106c3982952,58320523637223,0xbf4a7fe89599800ace1e,0xbbbcc51792b9800ace1e,9514617062823091,0x56b03d2d031f7,0x1d020ff00e039cca07,0x914c762061c430d681,6668062714767702,543258126636195,0x1d7a06f701039ccb17] 0x2d20c85c3ff1d879fe988171f1d942e82eecbbdcad983de1e1b164e7e4653fec1ae747d615a981a1fb08aa803cf951be83385cee1be0beacd806ce6d9ce4820b29b3ff0ae92733f00331043ddc3baa3e1e54a7a011f420b0b0e3734574f08aed3ac60261a1b63ee4b67a15bcabc5482d97a56df50090d8ef6dab231d315302a77e2b43651111e82e4980f7cb42763e81f76b59254ae218c9e67cd256215315eab2a0054a0713c06787cb76b7fc8283a6701ab5c0f3cb05afb7faec60e87a1f44664de11509f0f4274afd07de1327aa5042bf0460034be013a1bc6c01e3a3cb86012ed8b041c4cda7c0270f609e45b8de34c306d314bbccabda28384252d47b0c064656660488e341654c200db9 0x80f8cc0aa5bab838081)
(.win [0x244e5691e82014fe,0x6f4ee8dfa31f7600a297e,0x1bf6180d3e1f7600a297e,0x280b0004686039ceb17,0xe71c20379e9c3842952,0x85baaee8a831e7,0x2ec38844aac14b3,0x69e7b001cb439ceb13,0x31f576c43310430d688,0x104147ec299599800ace0e,0xc39e1318492b9800ace0e,0x31f93adfe73c430d681,0x122ce9977e1c3842b52] 0x1ef44c96fa73a00328ef1200997a0ba9c80ac8f325fa146b06f02f458aaee91be5eb41cbc4f27d65138574420684a20795016d06a90e7491a13569834efa22bc6fc284209d2367b0c1eb66cba8a55189e0d2e62fcf0153b7bbf03a38691b5acd13ff3d5e5e44caef50a3eefa3218906a06d24f4cc36d4a829c6b5f5aa6ad52877738ad9dc1aa0a71a448c41d9763e513ace16caadc2ee5d8e5a2579f9f1f5cb909bbd62e683e2fe1499a9c6119721c9ab47197d79b2644661cba9ee7695b9019077d92581828857d04e6fd47915735ab13be856b196e3dd3c1f69c88602b75c02b56739fb675df1efbab5e3b46b995ed967bc3e4ef75933430fe3430efc9b3ffb26a1a40ecf728acde0d02bbb59c84f4d6ca22512c137a64a27e0bb24db1b2b6baadf9557dfcccbfef0113f90c20acc7f66f69ffb4ebd139566703843740724d05de403b454606d9cc418ad9768f7299888240fc2 0x121574a09bbab94bb2bb2c2b65efeb3b641909ab9b9840083))) (by decide +kernel)
theorem c9 : Covers s9 := fork s9 235911633773 (by decide +kernel) c10 c15
theorem c7 : Covers s7 := fork s7 235643714285 (by decide +kernel) c8 c9
theorem c3 : Covers s3 := fork s3 235911633771 (by decide +kernel) c4 c7
theorem c1 : Covers s1 := fork s1 235882272605 (by decide +kernel) c2 c3
def s23 := a s22 235613837165
def s42 := b s22 235613837165
def s24 := a s23 235912149867
def s27 := b s23 235912149867
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c24 : Covers s24 := Rapid.close s24 (.cut 235643714285
(.win [52586917926142,0x699361d0297e,950963796757274,26430567363822,84159816283374,0xcb47ec08604b9,0xa500c994248eb49] 0x138cce0652b39a81c45ec5c596fb5b37c31ede202241da10adc19073748d0c9054c12cf4350bef465a058d5d7aa30c7f80809f739d6d5c8f86c3a65fb163d0cbc5dcc9f8138fa2dda447ce3fdc7802cb2412ba7323ea94bc4f895250f72be53108603cb5a3d4e9ca5e0ce2a1a0a4b8076c0bcc126a698fbcaf5dfffcf89f9ddb4d488f8c80f0537 0)
(.win [0x1f7343f561600a14fe,0x2a5314c419600a14fe,0x632c1832a7600a14fe,9513607604742526,0xe6e704d83e4eb01,0x51555fc454250f688,0x1b8e11d834ccb1a,283759831430382,0x100669a70d26b63d3513edb29cf6e122cf1e] 0x2d8388371e334ff4a8b023f40e3c6f9314cc6634dc3ac6b7abe39e606b5fe2f31a0aaa2c20f7c32f1d782b80ed70d732be5f37a9b63fbd698857ebf611b9e98975f1556a08a330df1780c54aa6a6a9f0a5e1eada8f7c13a365e4b6b9fad0b74889d2fb0f8683429986c5758cfc2420d158012cbae86e58efcbc7be53054b98a6244068a2f6a2b15212d6da7297950c4e6b485317463366ad15bcfde8c9e5138c81c1d48afd9ae150f3c6c8bfd0eb2582c34ff0412c0e1af6b801efa304173e628a0388957e105915e9220c382126bb3412c56485ee9e13213305574e083f44c711109b285fe3230de02f7231ca1407ca 0x64285d4bd5d2c78a6ede6822082)) (by decide +kernel)
def s28 := a s27 238059633515
def s37 := b s27 238059633515
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c28 : Covers s28 := Rapid.close s28 (.cut 235610168173
(.win [0x27ec127f4000a14fe,0x1b39ee0a2000a14fe,0x97dfa00a2000a14fe,0xecbd99985800a14fe,461616902580606,443888697878910,0x6884e0c0860952,0x8e17302bc3e8f682,0x376fbc129c3e8f688,0x1c6edce03608b1b] 0x5805e6e4da372dd68d505a79e9f0005ec6c36835e8cee403138298a53fc27b1f62c2b35bdd3d8f681f36c3a3ee301a40385682fd176c14f00bb9c3a5eb17fdbafe06c6b3e4175efc40177b82c672a475f6de2cbdfecd157663c27a96044c18a02e6b9c14cc77662608d83218c40628f482268fb287d51516f001ab57204c98f1a3437d66b1e7e84fa254a797040d016730cb28d1fb4ffe7e129c3174d4efadfec69a1aa9192506e840e4d2d0214fd017423a70910e2319c483981b1730a062248f491fb85e87ac81206c7 0xb79266a38a4b52e92c71cd5caf1f92396576393ef91c92c72c701a104)
(.cut 237790672621
(.cut 238030346075
(.cut 235613838173
(.win [0xa378e0008e00a14fe,0x657b21de6e00a14fe,118850584952,0x176432083b0f688,0x84e4cbd074ee] 0x25fc93e308542d37e987d3d43ce00e4c27c6178f924f567a2953d5285a6c3ca8365a778fc36244ca1687080e7e483a2957cbfee76c5cb4c1830a2abd46559d79cc3e1af8437ce92ab9a4d103d2c54c5a6771297d1dd6a87ee979835c517fbe26b3106282a8ec375b71825801e5c9da019e84fb190e288885812773a545b5004aba245b458b847e7d2d666248ac42288b594db0bd300473d3e14c44d3fa672620d5dadc97d17d408b5035108d85bb10f9c80affbc2ed38b3be8c7b0247c4b6f0176c009321f8c40bb794c6e43c5d0318f382f6e36dba0811064e 0x1178a6ede681a081)
(.win [0x541b9bdaf512aef800e00a14fe,0x1d08c6c9fa086a16b30297e,0xc897b7c8a02a467083ac14e1,0x24789384fddef2c9f8444eb01,0x449041429b848dec0178,0x3d04d3ae3839db50083b0f688,0x122e05280c2ce5a7883ac34e1,0x77e322994757e49434eb,0xd26c6a9351b6343783a88b1b,0x39aad5594cfd6346083a405f9] 0x5ace74e91d29b96741ccfb88181d71d230882d0a53ecef16f3f79c56d19e3887dfaa97b65eb3b5202e452223fa1fca5a49fe9c7b669c093bfb560eb6cf9c8b55c09488bc45efed26de0feeb2c9a52fdf12d30e5242140ad03e4201881fe66859a93be93f2810f0b77061795c154b23703d4e736645f7854a7d54cf395e04f657b07595c488bf56917aa6b1482d57f99f8bfaeea04bf5071fef32cf34a3c65ae0b440f39d5d14e3c5555a3918b252f9bb181df72a6a7aafc5c23a2602db4149b169a9c0bbc79f0b84281c6649b3cced8cddc19e0c1e28773ac253ec97157578d0e3c24539d7e4fb894aa11072d1963be0f9fb12ef96ce1807d6f3bd27dd865b8f8041b530d779d7e8291d57beeefb249978acf6b51091b8ace257a7db1cfc4be2d84f9708e3b8a697db392e3daf8b68acf5e06921ea4df13327a2543c5fae3a0567936317f98327882444c30ea7e7727794f97966fc50a1e635f328155d58145d121f8ada348ea144578f16674ec05a155cc580495fe77b983c7f4dca90558f14ce7d306ac36a2c34be80f1fd11568897d6c92c5b60e6e43fc813e318a7f028657fc8aaae9eb11078415e45ab186906d3a8c9bb25607df8a946e55cf3e9bb0d5f705a16a7c20f65576ee593828e70de0a0af7fb700e03de6ec2350ed41f068088bc2c3cad1392d15d5fe41f076920fb5d1cde5bd9443a3ada9cecb023403389c8bb1ac6fe7c09d90b8cfc17c3d307dfe3752e7460564ee009f9492543e676ee458194094fc736c8ac785d7c0e8a81a752586f0aa39fa29e2a3a1b48 0x46215618c8ac12496c723729faa647ce8fd1348d391dd3483c2fa1cdac123965763906a103))
(.win [0x15bfe9336842ceb01,62182903513464,0x11812e8730398f688,95891298465003,0x2304d774c838c05f9,0x3732a92b9c00acf1e,343042163192,0xb28f97c880b7e] 0x7e36d6f903ce4c6e223ed816a93303edeb67dcad0b045ee0cf8f215eb0a77b656b754d9fed5ae5fa054afdfbd4e0979affcdb9a1b2dd1cb6c8e973778fe6c383abbd4bd27c288f43d61b038caf8d47f717d0332849f0545f23facd3ec04df7c1d731c8c559d5e595af277a2af8b8949cec49479a35b25401ade7620cb21c157ff404aa14ed9816dfed0352ec1f733e04e6bf0050e0c3b039bd6be65ad9fe386a53cd99985fa93352bdd3727183ac48b1d9a47f166bde7ad507a23ee74382ed7ebf288642d90668587d24a832ed2ddfc49c1cea07841ec10c494ff2784afe13e3d88ee38e526c1d900ce99f5c7881c66690388a662ec192a2f8e1efba34ca1809c5 0))
(.win [0x756cf3a96200a14fe,0xc64ad01d76200a14fe,8406429538986366,0x49d325590414eb01,0xe3fbf040178,0x1dde0a1c0860952,0x18dbd4430380f688,0x29550d5b037c34e1,6384532600043,0x25b06f9903788b1b,0x1387b0db037405f9,0xe09f2030414eb09,0x3ce5c0a6009fe] 0x44300b94c2c935cf92c72d1e9c64616e6e7f8083b8def01593973211038c64b0c4930bffb61ba71eb4c58b11ddfac4fe55bff8d670e40351944c07571cca5b2472f927c67a0b136d4dc0908c89e3fe5ccd7573f7478c04cdf682f0358e07701088e48ea792aaa52e6913b1b44f823cbf6ef5f9b5d2392fbf0118c5ae6bafc5ba6806598d23fcc6bf854fa2f2dc09c1126f6024edf013fc18020d6c43f60e0229b37851a17961a9ccc11869fed8bc7b40b8f98c3931e85f0160161e3383e818c3d7fd40183e00ae1b28341c39e28b77f55ff9e10af6b105bbbc8127f0d51ad86b0254b28750f9c24cf3cb081b2e184c5fb0ca160946 0x20b81348d391dd0ed8893351c525a64b84b1c73572ba2202472caec72027911c92c72c7024105))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c37 : Covers s37 := Rapid.close s37 (.cut 235610233709
(.cut 237790738157
(.win [0x2073c6e76855a3a96200a14fe,0x17fe339e66b1b1d76200a14fe,0x775e9e5345c0fe0297e,0x61f71f3c94d90e0414eb01,0xae6c5d27e0a040860178,0x9a5e6e0ffbfd7d1e4580f682,0x876e264f07fc0fe0097e,0xa28a6a6106fc6680097e,0x9c242256af225b037834e1,0xf1675673f1e30e039240860b1c,0x62a6ec8c79357d76457874ec,0xa46455a53fbca105400a8b1e,0x23e514fae95c0a6029fe,0x722ffd4b69a0fd407fe,0x48a376b0659a483407fe,0x178982a19bdc0fe009fe,0x73c9ba52577a58d6200a15fe] 0x76b88d68d39a00b22323d1f356112e837edd2f4b30e614d926f757f105c1d04edd9888d2d6820ecbded180a2a6bd976073f51d0d05ddc6251d55ee59fe80365495651931c634d8b66fb65c4eee15af15b5d80d6d7f37490551184eb35769e78bf01b37687aa0b9757b9e9359e0e53084c5f3e2d166619d24a87e8b7515880d702fea5c82f368a56832254831ef5b673b949e1c42c1e6e0795a93537e7076c91179c95e9b5b7172e6d69eef81901d61b1f7a46c13d4f5021c4581b6e1aabdf228b83e0eee422c1585d7a43fb331469abe18eeb3f939eff9164ad8b93105fb104b375b14ad714c2ef74f24f5f878f12b9002c98d1e0e0a13f3e571d341569b02cba897129517c4362d97c4cc9d62af3c3b5f29951bf9a23f2bc16c332a4b6b5d81d627356873d8fd583fcd4af7e449b243d48ab79890fd992ace4072366d65f1c51f59e70d960b4f3df84bc6c53eddfea3be8f43c9af8c87dc71186bec16514de6dbf800a2c58d45fe112e12031767a00c0895a55aaf94278b13bcd42e0849d922ed215c10815eb39b453d636582d3cf7ef03feb9664687cd60698db303f08a3015be 0)
(.win [0xe8c0f3a96200a14fe,0xec8901d76200a14fe,538874086435198,0x18db9ce0414eb01,0xa040a040860178,0x3be1d7d1e4580f682,0x25efe8e039240860b1c,0x33ebbfd76457874ec,0x8daa0e039640868b01] 0x31347c4baa820f31ac155e04a1bcdd9d8f37f0b25321738d90df21244d66e9de03df497a5130467dba1a9daae1788e0cb0c0bdc112df2454539c11d676ecf90b3399c26407a0ffdd360fe20f4c43c4300bf3ecf8e3f807f83f3aa80d31c566d96d2da1aa9816556ee467bfa0996adee453aef042909bee94bb80aae8865129d8fbe8e281e08f87b03e6e1cc02c68d8c3d9fd067816d3954ffdf3aba3aceecf58786e5391c4fc008188137fc41339ec8535a43af98413cb843575b4cbf2070e0135c08df8831b8223780e0c0d77b0116f9481206c8 0x12613175b9248ccb12476c92c6fec12c71cd5cac1a103))
(.win [0x3e57dbedb0a2000a14fe,0x13fc8e1cf74da240caf4ee,0x51b5caa28243fceb01,0xfdf6cca00437d40860b1c,0xb82011af3881c3e074ec,0x11f9dd370a2009fe,0x8ccfe222807f8,0x31471d9aa983fceb09,0x31b84fa2738368f008,862957830930936,0xb33f60d5b035c05f9,0x16e37dbcc90d280a56e3f0f790de0b52,0xa9836e700e86750ce6f006e3f0f790de0b5c,0x30b7e4e3ae1bd9aafa6d50ea4c020f482,0x9ebe0f3398368f608] 0x39d15022c82adb14137a71bdbde087051b932fdf7d2f3331424aa55f89b4cd9885589c44b44c224750e172cb13e53b80505a2f8f716d3662e54433fb7f8577adef724956c2745e5e4914ed3a3acdb40a27f9d12e3ac059595bf46c9a185928d9332a55694bec7c11df4fb4bb79d999c441975a0fa6a92cd2aacec8f890ade18b4c45ea9cb7c870c1aa5cb340027e6a09f0e598d24574ffcafa6d4d82d2f90fffb81d0a139c03da418c754aefe92627f2a78ac31add994ed039afce0fa0325d8264e0766001286160c8995afb304d96605c4195afb328ff6e54d8208a987004f2134f032b5f6718561f75c10a0e8fb1a306516464010d25a3c19e5917708316f04c111962d70c1e33f3ae74c1f0d3b 0)) (by decide +kernel)
theorem c27 : Covers s27 := fork s27 238059633515 (by decide +kernel) c28 c37
theorem c23 : Covers s23 := fork s23 235912149867 (by decide +kernel) c24 c27
def s43 := a s42 235610159981
def s62 := b s42 235610159981
def s44 := a s43 235613838189
def s47 := b s43 235613838189
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c44 : Covers s44 := Rapid.close s44 (.cut 235882272605
(.win [0xad84ec08600f7,4640865717191859,89111513795070,57195891034,0xdfe9340862941] 0x4167d48c94df99f1e633f6ba582a0078cd080ffb1d71e1dc9da7645b4389f298f39e619dfb5e72b5de15e20af10578109cc15e03bf1109f848db47a99c47e0936011f039f988ec06f6225f72cbb0b2e01b7223f118f9836c0c7e249f40f9b4a2bc080e05a8 0)
(.win [0x479768a1c14fe,0x5abd6b26c14fe,0x1ee4d44d8200a297e,0x22ff430bdf200a297e,0x1bc02b88364eb01,0x86a640c400d68a,0x3b5f46c08600f7,0x5ffd5cd3c3e4fb07,0x342734c360f604,0x13f845765c558d681,0x3c1702dc35c2952] 0x1459095e2f050cbef46f0e39e0635ead81fcedea3ee06efed1eb4456f5117071cc12856f106cf37c52d933d5df093bab196f1c1a93e127d21221a62f33d5958f23841375c56ee9478925008a69c718e847de47a029fc322a75e45e7711986ff628188a581efe7a8faccceb0af0471b281f88bec84b734c58e61fa20ba27d06e1d8e3d7199d75e831b84b90715467b6873e6440d98530c59f8fa352bb7b7c2d1d76627cc3030f7cfae7f8ded829fd2a0154fe17bdf41aaa7c315f3cc05ba4e4f47b8db1b610ef2f807443625841f1988130746 0x10112b5257539a2aa472db5cadb734923965763901e103)) (by decide +kernel)
def s48 := a s47 235915827051
def s51 := b s47 235915827051
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c48 : Covers s48 := Rapid.close s48 (.cut 235882272605
(.win [393737697760510,460259004000638,0x45f71e4e8940cacf9e,0xcbefc5c4396e,296799757941102,40601389402,0x573efed64570d6a1,0x6fc4ce0370d6aa] 0x50a46b956c52e9748343d0d3f74c7592f83ce6d396ece2a34a5ad99330afec828e1cb448d89414ddedf4ad97fb572b1259a8fccb3c097ff7d0193e46317b1afd8b2b81ad14743060f8eea04467ac364fe8d7411fb625d7add520631a05b8a392c4354f489a37a0608ba136fd03c494e3441f2a04382373e25cab4bdd787fdfa231db8f01d4ec4f7007b4673cd803aa72bffd883b127cd80bb5b41bb3889eec1f3f8c811063d 0x3f91baecb354c12101)
(.win [0x7a11a0a5c14fe,0x3fa91a339c14fe,0xa6bd1d58d6400a297e,0x5b599f3546400a297e,0x4c1c513546400a297e,0x4140a11e4e8940cacf9e,0x83b5e1424396e,0xb099bb1b90578d681,0x1986c2a603702952,0x237c51f80418d682] 0xf1801f0992735570babdbab0ac8cd96dc074caadb8d740d815ef7fe31bc7992e6228aff2585a10b475129643437d76748aeb91a8400a6c3968da4bbd23eddb403130dc269cdff0a7f6c9d014a8fad6998137c8901c7221b1f59ee81d7a8b8c0df0d00cefabed7f8fa4829e83731caaea5c6162481d8888201bb72deef4015a5977a3691526e8a91462804dda605ecfbdbc09a16b4e2d13664780c20314b12c1a3e169a09ab2865a67888666e44e687154d3138c6a78b40d4c540509e677a62f904527e8b54e42dcc21a4f54987a342db672e28555643baf3cb453dba38d0038d88b31e0ee56de011146d41492dd461708c6 0x19d411baecb354da55125b1bd2caf17a91cb6d72b6deab9239657639022104)) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c51 : Covers s51 := Rapid.close s51 (.cut 235610225389
(.win [55087424345342,0x1129d58d6400a297e,140142706935,6590201048990899,0x2ba1e90c5200ac69e,0x5358bcebd200ac69e,0x62520c08604b6,6386106350569106] 0x133119f0bf3f83ce95e0a20ee9ebeabd97607096e34975a88bf086253598b6c5760ee07e574e3a529ebd72db960f850b706655708d6407f0267d8d7b82bea0186b8bf250d950245597622d08c311f415b38903866cf69b807f8380613d9fe66589a8854921a0e522ce7140c76f75d61a3671e3ed5e4b779a02554e21bf90dff084c054e64abc0613c201e00f8d951ef0253b896d9810ce1387213d9013ae365731f3d07cfe90793844cce105379c81005c4 0x1809bfdb5412081)
(.cut 237757709037
(.cut 238026086109
(.win [0x1efe4ae3ced3c0448d68a,0x411be296e50000f7,0x1481a27ea69804b3,0x5445c1e06635fc04fe,0xac4f248fe2009f7,0x166f93ec651e403a809fa,0x142a48fb8801403a43961,0x19c09dcd1d8108448d681,0x8d45193c7c3608e00ac69e,0xe0af1dcb59806b3,0x4048fd41153806bb,0xd3442b3ace05039cb94b,0x13820ee5d38001f7,0x724aad40d55d03acf903,0xeb2c786c2140448d60a] 0x111356d910e3fb9891a4157449d828ffd5fab3fa505943e896a87e8c0b51a7143a9ff2728185b412776229ccc4c5f54ba9d4cf19c0c67992aef1ca03ff0ab8d35743a5b2b041b5344ea618a8d57dacd5a623d4608252c239cf5a6e165a82221bf5f70ae554dbf17a37a3a7b79a1736834c1c917a892775afcc1ced12cb1ec9f4f99a7eafc66b538f8277bac2c6e1a3afe447191face947c832ad0ff845fb300ce32778dccf67d63de215a8a01c4bca6018313d0c26b33f99838670aa6f2f4f9c1b0e058f6317781f8dd4ac5fc5b1a13731fa98f8edebc52e8509860cd91113c6238e5d1019f72241df3968f0a9bf049c33b255c01c71eb6575455b69a9b99755507befaa505869ff2a85ead22328c1d4a313855b82a33cfb8135c42067592efb48cc5ee05addba6cb59a9bbb61f8293cc6ed11b735f96b56faa8f02c98a9c36e607e28de24e685a9f4ecfd79f03efb50d12e4c62e4392c6307d572fd2e4009db315ae3876829ab02b82080db9e98ce4cc2a123f 0x1eb551ae4491ab748ddff575a7b12d5238de9046102)
(.win [942698259027198,0xc69a029d5000a297e,0x16f5869b3000a297e,0x2f0fef40448d68a,96638861559,4558685363,0xdf84c403a809fa,73784325570836833,0x232e2e88448d681,0x4259f7608e00ac69e,250844022451,216356357819,0x8a1c4d039cb94b,89203080447678,0x68242ac446be] 0x10fdbebdb76b64b26cb1257878d0fb958cef140123e2515415bf222b6504397ddcb1192a858d8c832aa8ab592dfdccbad8e86a8632a50b8f0f24f2e49e9313bfd1152375bef90e4acedb259868458bccd5f7da1c1716370c116b6c87486a0d2b5aabfce373839c66bc2337ed9af52dad1a822fe6650cd6b970e70821b6a1561cfc48e70050bac3a02e1350e00ad391669bc437f40ad7c05e3182f5a8030c0169ec05013047b21926afc408676c9033b823179224dc4098ee0a11b18a120740 0x7391c8e4b258d8f12d5238de92f592c715714d24091cb6d72b6c1d11d9744ec7498923965763901a106))
(.cut 235882272605
(.win [0xba1ce6f7da60297e,0x14649c512403acfb07,0xbd0dcf460adc04fe,0xf788f6f8009f7,0x4c6d1836b009fa,0x2fad35ac08217000af60e,9348878219098465,0xe6cd5a6a408398d681,0x71e9f459f406b3,0x224a853530183a4396c,0x6a51b4d908839c46bc,0x1584ce456088398d6a1,0xdc5d7888c0398d60a,0x3cc1a8e09983acf903,0x117803ab9c03acfa07] 0x3450adf2a77eda822cec1757e117e0879d389b8a4aa21d8b4735fd9464cef643bfc1d539ceffa8ddf7a5b0e021003f20037538f534221b8cb17bfb67b01a25fd29365f4d84d2cd0c613b6efec4736537f913c42543f403d7dcd960c3be1ff2fc47567cb28a0a0cbfd3e2828325e6a212544a36e239a607e691c5438bd51f74eacb8e38762bc3b6430fe890271770049830525ae2862978b55b3a49caaa86a925d5f6917ce7dce6da7d85e3c3b49e2783f80bcbac2057302e0277f97270405fee71dc9c2c0fb18f0d3ed50f63d0d69a20e62c4915b26b928b351f9ca02c87a87f870f5d619ac03e2ce2060e0cdcae998491e58a0c089e8ecf6100b1cf9c9889775414c78e210e35 0x9676430bed5ab838081)
(.cut 238063310683
(.win [0x64848b1c14fe,7167078569214,0x9db6cf4fca00a297e,0x45b07e4460d68a,53424161015,2465466871,0x77996cc3c009fa,0x4e68e6c3bc3961,0x688abc8460d681,0xab141b03bc396c,46474479283,4900538419529404,0x430b973cf000ab94e,92299999389472386,0x293c7d874e00ad6ae,4900588896704010,76439681283] 0x2de2d376f32b68c8068aee487ce85493b4e02bc6e42773d687011c3ee496de5f67c7f9a41ed655f4062e8dca5a658e0ad6adbb6a4ef38d446258c41328fa4a20605db7162e734e401eace52ffc83182ff131632ba4cf1b696fbf81f749d7d02e85a9982b534f7b4c9dcb74c6ba6f5d4584f697fca09f7c352ba00d758a1eb301def3dfe80f9fc10c2fc30590c707f9039f017ce1045c61e180587090e62332c8087c423310117f0ca11063c 0x48a925b2c91c6c2b092cd527ab8af44b1c91c72517025b2b6e49600a925b1bd2cac1c105)
(.win [0x7364541bb0b1c14fe,0x3b7b0982ab55da00a297e,0x2b5ce8ab64d4fca00a297e,0x1cac5ea73ef43c4fb07,9163742706403831,0x4075061f615c3c009fa,0x4b00eca4a58c3bc3961,0x72a4e1747df8460d681,0x1ac8f9695d806b3,0x24c2620c17303bc396c,0x56fe5a9d8846b3,0x1442c5967ea83b446bc,0xa0154e64fc3cf000ab94e,0x46144b34c368d000ab94e,0x16134b1eed1c3b02952,0x833512844ab83b4469c,0xcfb09a5dfed4460d60a,0x35c653186401f7,0x3563db024e03c4b903,0x3256929d97603c4f903] 0x144ca5ac801cfc36701e057da5396f98ae808fe76de7ba34f04dcd52d4b437159ab71006677c7dd90eb05e7efa1e8b47b50f34cbd3e18719fe7827e0461226bcaf9159c8a4071ab4f9e0dbc2035d34ab4c1bccc8f2d5ae9260828cc8aa5a083432404da5ddce4a964080a0d116cd36ca5e939e5fabdc43746abd94365db56e352cc1f81d7b8038ed73a5f16aad926501f6da7a6d5ec606589ac34fd9756e41835c3dd884901aa6edc8a91b6c991311bde19436becbb778d733584ec83704667b8cafb4c8c78a54a766b39e37c953c25c01129b13b2316793e8adf7aa584157892f7c95ddd36f4fb02c103c7405b1fcbe7ad02e624bea866cf262587050411df3c651a223fa026e610f0e2c2a9e3d30e3c46b084d67a4c240fb6 0x67acfdc258e492392c3889a6c496cb2471b5852d18892cd527ab90e9b2d512d95b724b040104))))) (by decide +kernel)
theorem c47 : Covers s47 := fork s47 235915827051 (by decide +kernel) c48 c51
theorem c43 : Covers s43 := fork s43 235613838189 (by decide +kernel) c44 c47
def s63 := a s62 235613903709
def s202 := b s62 235613903709
def s64 := a s63 235613902685
def s81 := b s63 235613902685
def s65 := a s64 235915827051
def s70 := b s64 235915827051
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c65 : Covers s65 := Rapid.close s65 (.cut 235911633771
(.win [0x2fada1dd3400a14fe,0x84c08b044e600a297e,0xd2de68244e600a297e,0x1eadd15c898b40cacf9e,0x611d3df839c14e1,0x10c50744c398097a,86490628769240714,5696835972500446,3921906239830,74382628421503763,600605275208046,0x616be3dd831ee,0x8169ef77831ee,0x8c4ffa03831ee] 0x11e7d15f6de44aaafdcbb85910296f47de64bf2dc84ba41fd41f2305af83e39bada51d0b8c16fb4b49360868fc3f59119c47c3566f39669f268646c50bd0a19f389d78c7cabb38b6cc0a44a20ea3c7754eb4c7e2bd8bc828a18798dac2fc41a20b678e04ade14b50feada186fe03915ac6ff2650f625d4f87459d9b7db9943213c5d3620b93a727036cf0889114eaec10a207e4ac8b613712e402f84f0c7b1f2010cd1821c69843d33c46b8db406798422638c3fcf80215dcc53f78070d99863098c42f1b48485801eef982ae388089e9cb1869fe682258f0ca1608c0 0x2a86124713b24d0c1611d9744ec7422102)
(.cut 238059116381
(.win [0xa1577a9d5000a297e,70039829220318,57395783142366,0x73a17f440bde,68856318294,18933614966,0x470cb03a4f4a6,38877278696,0x4bbb1183a0c698,0x1b1705d78a00ace1e,0x87097156a00ace1e,0x24e1f156a00ace1e,0x214a09f98a00acf1e] 0x282466411e7139407d53381e4395af9afc873fc17230f037d15c2dbafe21c7c67f75dac5b5900e95c401b66d10bba73d77a07de97d4b04338726595c4c7b006d37a19c0601094cd816257057ab1a0b5c4f84c6f13ca72d30577460d47ea69de2583da1f3f8109df850fb049be084bc21a78209798138b000bb30e79e0181c236dc2437000863012c50625cb87e1c0ac1800d75c0de9901cc28190053100e6b8209614c1005be 0x3012b91d99bb246491c4ec9343c91d9744ec7416103)
(.win [0x24d507e1f9ef6829d5000a297e,0x81070a0a922d7fe9b3000a297e,0x6ffcb6323e49a4083b414e1,0x270e413ed66736b240bde,0xfc5995f5ee8417f440bde,0x3e00a16a416a66b240b5e,0x7898c716b3d04431e8,0x8ed2d041b659ad183a0c698,0x145e9512ed1fc14f8a00ace1e,0x1fb5a74a76ce86b156a00ace1e,0x10f8d758f9df087be8510c699,0x30a73f26a0581d5f98a00acf1e] 0x156916079b655513d2d45219bbdda796b5c56535ff34cda144b3eb08e7c907dda93ebb054ef065f8017b11e985293496a4cb39b0323599cda86ce0d04e364dde26505b3aafa65cceb6aa11609cc205e60326a161f03b87cdd86434d69b29c05b1e91f94afe458f37ca898c0403fbe51344edb1d0d21ea58f1cd3ee53f7996d3f5e0ec8c469cf5f33c41f67afed9553876089cab89b6a9e2bb1351f17e44123ea8d263713fcd697d12f6bba4bd654d49754976ecc98f00dd75304275ff3952b46af160b7031e26f66b4f496031574d6b7d1d2b69927aa439bf0ca9d4ae456158217a0d1f01b42c4f3f64f7bb814750a6b8b9e24f265452db6d1d7193ab23c156ba4980637e0d07141193db91243d49dc77ffff5817368635fc88f46bcab10f0a0e256f6079bb981bdc19884d999db1fd25445ad8640041b68f5fc76f8e668953207a5c39b58efa5d58d1bfb439bff83431ad0b725a42abe67197331536277ef7a8459b9d8a6118694a51622dfb3ef3afa36ab638aa6303f818e90279e5c3e03c96db4b539a43b0bf95139cb5b528e7d0a81fd4f72c6569655a5db4da0464f3002bdf0bcd40b1dd144749231ffa6a1cd3501f4d57c0b357bf1c43f57e81bf96ff7f57618e9aba625142a6c298db3f443862167fad3e45967e377ce5f50047bf957443d009e33ea3c8cb0bc8351844 0x821533c4ccd12b91d99bb13265a5146204925d4b71d0ee6a5e94d111d9744ec745e103))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c70 : Covers s70 := Rapid.close s70 (.cut 235614427869
(.win [0x5795b7e50d47c00a14fe,0x10bccd7e83f42e00a297e,0x899fd980244e600a297e,0xa53267e2b042ceb01,0x5e5067e3eac398097a,0x25dce35de8cc0bde,0x29dd8f9dfc7c0bde,0x74edd2f9340860b13,0x512fe6b81c3883961,0x2089692bf9331e00ac69e,0x1004793dc9d40f9e,0x24bb605dfc740f9e] 0x4517c6e3e78562440c3d984dd2397d6c6db0af0129840f27871346500ceca240c8d6beeb02ee4180882e5dbb46b627b342875f8003747673ece4c9ef2857586d6a53fc2ae85e28246b179520b8086b710d8b5116df68c3dbc3d6788424c2051f80945482854dedfe171907075f117972719fd09545e84b3ffd4639d8905c021c99d62dade0437458c52b60a6e5f20d7adb481f20de9f30a9b1c345d4cc1c2aee247f0275f6adb66a1904f570b9ab3afcfcaeec3d4e9f00602ee8d12d9054f8f25cbbdab01dbfe5a8e4d29fb0841e090fad803947811e9af1a01f7c8b6dade16c3e02faf07feb0b46319f3871eace98c1b781d8ce91b377c81591188e10562f20be921382760231aa11941b949d9c21178fb2e91634c26c2fa83af212c6dbe475755ae24692e56c44b407e668a1e47e07ada51f18305fe0f85c091378881f0d46 0xf783f88e59a37a286e3ff1249752dc7430102)
(.cut 235613838189
(.win [0x2ca760008e00a14fe,0x54e27a9d5000a297e,0xeb1029d5000a297e,29143150627806,35465680128990,0x87df7608c00ace9e,10057158547,0x81d30ac809fe,0xed36b1809fe] 0xaa0fddf7b865dceb1b63cc5c2b650ebfd509c7b08fb182e6248f0031dd417aa02eb7007a2f4b1dfec9927f9dc80977c475dc3dffb18e22d891115f41768c08443d486b049f11ac67d9e4b61f452b2daefc7fed8b86fa4b5606828957c50a6ec66219963a3d23a6a38c4d378d96b5c60b14f16ba105088e7acfd47680ffc2ccdac2e7d6b329597b8b0e863635b8572c255d2a869b3462cc91e8b6f8dd12451e45c49d11071b5ba881005c3 0x1024b24b5b7545aa39668de8a13d249752dc7414103)
(.cut 237761911517
(.cut 237790738157
(.win [0xdd193ef7819f045b9a00a14fe,0x75e5e7f03cbfb9c39c00a297e,0x139fe6e5390425a803c8097a,0x1ac75408a221b980478d68a,0x198b9e83f1ef084d40bde,0x99a291cfebb5a803d03961,0x65d969fb0f39bb00478d681,0x1d83e2a949dfa1dcf4800ace9e,0x2c5280c33f5578c0f93,0x3216f1ddf9078809f6,0x7d7d99d6c8545a803c809fa,0x1b26a303e96898c0f9b,0x63004ddc8ae0b9803d4f406] 0xec9277a874d5bd6408052bf869cc333cf435ed37a11dcbd0f2f65c25391b04d74cdac230b3ffef1c9538cbd1c68949ff2e7de6355f910c9261ea169330abb06ff699b86f36b81f02cdc0a41da8ee81ae43b7457fbcadfbd0c8e87b4b3e7bdaccf44b8918ad29b18264302bb1433a7a037d953c76d19b6cc8d831d38c94a3b84bc26aa6763d41489d4cd21f3331c7b3d98c602cc3e424152b0840d5a7105e872b3cd67994d27749d07274969d7a93d1c24b9c35fae8be8ef1d037ec70f1c45345a83a1b67f1facec231a1bc9f367467e281236e45ae8b59dd3308bd4618e96a8ae56e7da127749e841eed89c4ce0421008f21d35aaaaf262334cb3323950f1ab023393bda4bd49ae92445d8f15467f640d2392125b8f17e1c22a29020a3f0c0865d062c2de38702b3b3027e83ac481aca5f2b4a7ce35bb309317a67c22300bb3662a58a0be96d9f8ed25d6827c1b7fe1b3d6452075484eccfcf04803604616bd61c0b0d17d1a9d1f8a4c8584403456f932d65e2e35bc81ecd89354e29d4103d663c3bd36007bb632419df79f66ec6b0b8bc7081e1e1cd64566414a465afd452c40569ccbebe9b820aca8633fceb08016a4133551e41eeb0a4ab3d3c002d92f54890a2e6cc3517bf 0)
(.win [0x363f2a0b9c00a297e,0x21ffb9c39c00a297e,0x700f5a803c8097a,0x993eb980478d68a,0x64ea86fd40bde,0xd8a884d40bde,0x886c5a803d03961,0x29a8bb00478d681,0x4f1a1dcf4800ace9e,0xf46f8c0f93,745437399542,0x6465a803c809fa,1331197382555,0x9ca84ec44f9e,805372101414814] 0x1e8848df8a3f1de003a11ed0b73f2d4dd5dd570a5604c34d840237be10d477f15d87ddff0fa61769dbcd4b4622a0704123f2aa12194b702f06556d7dbad58d3598c5ed3bb19082876b4736960324122b9de1e270ff6426ea61cb44e1918f62199a630d0c6102a062956b6584a56495a56014c46408c76303be641769628c61e801806783eb64025806b474ce40bf26792fe61824c668c6d3e480be6287ce660d81e01c58e28185e08fa8e48233e301c4e180bded0745608639618c14083b 0x2439083df07c6327c23000e20e7b4d4c5a3342731b0420f94a318c1cf6bdc78845ef8be1093df188d7907be318c610845af41821283a518ba2d83e2c5241f18465073e307c41c207))
(.cut 235916352363
(.win [0x72ff045b9a00a14fe,0x96ff2a0b9c00a297e,0xaf5a803c8097a,0x5078b980478d68a,0x1784bd40474eb09,0xd2a86fd40bde,0x298dbb00478d681,0xf2bf840f93,747853318646,0x7bc45a803c809fa,0x7a21b8c03d0396c,337146826643,0x567bbb003c44f9c,81218278308246534,951998482902] 0xa789a7ad39e9a5c31cd0c9af2c694fa88cb55fb7d2945b6927f36cdec49f820181c05889f843540cf0992efcdb43c2511925b1c3b9459150e92424c64f564b74ee9d3f4aa368154d1c0ee85c0cc467baa1458b4adae164722b4740e7e8c12e63a92140ae048f3c22279865c23100ac571ad6e6109e5c502e71ca9d6180059328e97619efcc424dda40de3480a08342174ef8168c8023edc9802b901c1f702e1e305c7c50baf8a04af19178b7400f96f1c89c00e5b8215b700967e08c1407bc 0x2a22a62aa521dd69df88bba8978847850f8222d5e161e6e9c8848c878984896aa3a82222265de221a789c889889877897824922a1aa65a561e41c187)
(.win [0xcc7973d045b9a00a14fe,0xa944baf045b9a00a14fe,0x724fd655a803c8097a,0x15796eebd40474eb09,0x63098475a803c03961,0x32b5c26b800478d681,0x63028dd7b474000ac69e,0x5b1e0da1dcf4000ace9e,0x336d3aa7840f93,8054800648694,0xbd0faa55a803c809fa,0x6647edcb8c03c0396c,0x838917eb8003c44f9c,0x7adf52ab9803d4f406,0x8eaa05a045b9c00a29fe,0x1fadf92b8003c44e9c] 0x1e1e45f52e9f3696c63cb8e5fb0ad08652b5cb6a268d558ce605380c9622229f9d08a40fe7e58c423a5215d910aaa10eb14b69d515d558609f7ea79e365877f960049f55662f707ed3ef36e11221c74b7041b8baf026a258b437567585a9b2bb11a2c75ddd7de9c9f969a5b1d9fab144242c8d04dfdfdf4ce6a3ffdfdfde83138000aec13ed950470a20b2ab21fc8a593864ac56917b44bd9ba92e607e3e18106528cf0eaefe3df107b159bf187b159bf087b159bf140ef4600fab2d05c7f8004322517c39996397c40856bf9cf0253e0ebf34879ef1ef84352c3e40af2043f1891993de103ea8c2e18218a1ce203ea8c2e305bee3ce105bc768e41693717e88479883e50a0e4b5e204fe7e5e080c1b41e59d553a7e70c210e3b 0))))) (by decide +kernel)
theorem c64 : Covers s64 := fork s64 235915827051 (by decide +kernel) c65 c70
def s82 := a s81 237790673643
def s83 := b s81 237790673643
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c82 : Covers s82 := Rapid.close s82 (.win [0x13fb8f3a96200a14fe,0xac375b038414e1,0x2587eef0414eb01,0x3036d260380097a,0x16fd4a40418d68a,0x6a187bbbd800af68e,0x21ac2db037c04f9,0x73ee1c380bde,786624979405790,297024100562094,508527121579,0x68b1a5c0865482] 0x2d889c40ffac9cbd675d0ff922f62becca5c9b1472374000d1ba80bd8d5b067f51b1b55687b82e2033c88e809f2c3863fb1debf46e7b603877b7917044bea89d7ea53c2da1556adb6cd72b344e137a8857f089d73656f4968c9c102c317e9f262bcc7f15b6bd130826d7929152bcf3ac82c49f37daa9e0703681ee4c24a335cfb4d79f3ea8f2400675c21998f084572bdc4ff6e3a6071bbd911d714e66d0be5bc567410a2b998453f38c67199171902b7a9893a0eab98896794404f9c3471ad645908120741 0x3388aea56dc1c081) (by decide +kernel)
def s84 := a s83 237757643499
def s85 := b s83 237757643499
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c84 : Covers s84 := Rapid.close s84 (.win [0xd0230d47c00a14fe,0xdff8fdd3400a14fe,0x31ef2cebe00a297e,0xa0af1f42e00a297e,0x71702d2a000aeb1e,0x18e0c413de00af68e,58394154155] 0x2a3f29e3965dc746aeee1949180b1799e67975164db7c01fd7727f18eb8a3dfbc59fe51a2033386e56e601f14cc942f387e272e32aa7a1d72e010fd81f1a371da653eb9d899daef706bfccff8942c041cc87c55505ca5ccc80d0696028428694db8c275178290f38ee14cd85570aa6643716ffe15dc19f8f37a0ff65e17377e700b59c449267df14118cf2ae810d79eed412129093ebb468037e69ee8c763c55b81292286f8046241488002620d98e3e7e3506840c7614c0e054a 90264018081620097) (by decide +kernel)
def s86 := a s85 235609643741
def s91 := b s85 235609643741
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c86 : Covers s86 := Rapid.close s86 (.cut 235916408541
(.win [0x5675d46d71ff340ca56fe,0x3ee1ebc6967f140caab7e,0xf11efa00b54,0x264db5a23b29e529380a9a737c7812206b5,0x974989a90ca91d647ec837c7811e0b34,0x7a0b7326726800a16fe,0xa287d859dcaa00a2b7e,0x264db5a23b29e528a308551270b812206d5,0x124501e0bb8e5dc334f4e377fe908f064,0x24a012a52e43ccbf34f4e36c3e908f065,0xad42c96083b0f464,0x5c2d0cf947ca30f865] 0xfb27d79d97938af2935af109a082f951d374a77189e00b736795949375e318e2285cae7ac42a6f3b6d2e344b28d1aea64e93225839f4dda8a5f31b0794ee6490f7a36bb76a5f9c85384ca405c1466732b9fe36d6fdf7a749b986db50a832bb66d6f48b9c711c89dad3fcea5ea859fb84f7436000ee468b7e3ffc2f60caa7af2b19e0b505e394eb2bb826ca78f5b441ab9c45719c7e22b901500cd36f0b29a78970c37826b36dac2b6c03c095b601e7df231620c9ec608da79f10c190a31 0)
(.cut 237761846123
(.win [0x1bd47ad4543b60d5540ca56fe,0x2147ddfa96f8d0d5540ca56fe,0x344ac1ee39f150d5340caab7e,0x3e0406fd95a803e0097a,0x4a30635c4be00478d68a,0x148e5aa1559c03dc04f9,0x949509f8bbc03c8f424,0x9c31cc957cf7fcaf629762ff84a487790e602f5,0x75b72e20987fee520dd211acdea890e20374,0x35433f2ee83f60e27c6382e8dee1484790ea06b5,0x4611f7e59a1dab9a00a16fe,0x5c50c1d65a31eb9c00a2b7e,0x25fd2f441d554f715675fad84790de06d5,0xa1ef1dd82bbc03c8f464,0x449dd0728819717dab1ef4435766b48f825,0x113d7045924fbd84bc8f865] 0x3bba682aeba18154b34a185b3fc0016fb3d3f596e77de951ee4c550b08e7b0862b885e8f12644a2e36a608a695fcabd9a855f9890e9b4404470070eb3cd9768cde228956ce805b5d2854d1fa9ff84603cc4977570597df151fca6fb48b98369169dd7749a1cf117b2caf6fc9533945855a7e6804f473c91e1d166064881da6ff44c1ea7c91bfeed58fc77f6a26086680a92eeb08b0b28b8071a41e63df9362809655c54e7fcb5dd9b93461e05ce14b02b877009f084911efb8e732964e5469d5d3c1fb5f86f3cf621781622566593931973a0dfdeb69bbba527dfcd656040cff673058d81d81586185b6295bdfdba1ac438f7a208c9bfccef32730e7760f78f7fa7c97112ae02fb02c0bbbaf3e1f2f7f5578aadc4f5a34fc888bcbe9fd386eeb8fb65da5cd187983de7743838a50ae4edab0c09a359a9567339de4234d9129e080e39dedb80cdc6b973e0a4dcbdbbf8529e58276e7a8497d3e9f48a2911bd 0x63158fca107bdef8423084612435d79682107be0f7c6507c1e0c3f8a7042af741f8950ef85044203)
(.win [0xb1c70143b60d5540ca56fe,0xaba18d6f8d0d5540ca56fe,0x180ef039f150d5340caab7e,0x7e7f2d5a803e0097a,0x33d242ebe00478d68a,0x1a8428159c03dc04f9,0xd52703140b54,0xc6ed70488edcf5ad847e0d602f5,0x11111b488edcf5ad847e0d606b5,0x1e99ba5a1dab9a00a16fe,0x2ac955da31eb9c00a2b7e,0x6704f45554f715672a4fe4790de06d5,0x198f2b6f80cdcb8aa954f85cdf53f46db68648f065,0x420fc9ebbc03c8f464,0x8fcf8924fbd84bc8f865] 0xc9218366bde9db0aae389b3d9d00f7ed84d23f9dc4424f65edc093fef10ec20558bf9d6cad499e6960c943f639cf7f7836fb062825bc62b7e219dce0cf2038ca31077f7e3ee723440bfa5ee8a5c6c5ad69279fe9e88edc7fd52013a468a43f777470436fdf4a27bea5c75c25010470dbf456b8101922d37624e05a506fa33cefd2ffea0789c5246a3cb17fcb3d02ab5c64652cd91e5abb16fe8938c758f9aee6704a794fe8783ebcf4beb2df70b7fb27489b6c84b5941a49e94cdef044f280b1a07d8db70b2d5084c4c34227890453d40f06b09a09c6020085779f274c93cf024abe569f0489893782287291e015d4867b84821c7f50c1f0d36 0x31574011b6e4b259832101))) (by decide +kernel)
def s92 := a s91 238026143581
def s167 := b s91 238026143581
def s93 := a s92 235882272605
def s112 := b s92 235882272605
def s94 := a s93 235610225517
def s103 := b s93 235610225517
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c94 : Covers s94 := Rapid.close s94 (.cut 235613838189
(.win [0x338960ba8600a14fe,0x1b1f730a0600a14fe,0x906f7470297e,0x40044b2cb6e40caf96e,0xe17d74880bde,0xceef74880bde,0x3c21ea40862941,0x153709694ef0d6a1,233336734966,0xa96f520c06fe] 0x41560752e78d569ba26051408a3b8f4b5340d1eee82fe14006782d33d0bd1bc42a8b0d1c669275314d976b363decede8335285caaebd6ddeb1b2ac2c8bc58ffad803859d92da6d2e4b231284858146a08af0822bb118bf1cf881f8ce6cf0e99eeeb97f40c2a69be08688e19d50c0776432b132198231630bbbc417fef59720b5ef22d27a84d6d20fbb5819b07fe0126748e22d2098f18b94c69fee3270003a83a8e518f108cce2160ba8512c21b601f3f8c81005c4 0xd6422a254e55cd5e00887988a99769752111330ef2f310e0221e26a22625dd816184)
(.cut 235613903581
(.win [4059441670526,0x1257e9daa3040caf96e,0x86930d0c0bde,137811462490,0x9dcab40862941,21575969277694,0xf91fd3b406fe] 0x208056f3b3c456323da7dd4c33f08289db6d7d4cd53187a7d0c69540d80b319dfab6038e119e289da556e3736524f10a70edec80a09471e843bdcb0285623b7a179b107d30a350573b6a9310bacb9c783c497469bff0eb1166aedfee8295761d83c6e7191545add0e09c57f49d2b39430c57b04f6290f72418b9b162525ff771dc648d5597b206fb9cb40c4064a8650d4ba1c6ea21b26ef4b2657cf9ef5a0945e6a67e3855e51ccdd703808881005c1 0x1b110f111312ef32888989a9b8966364d443cc454cbb4be0a265ddda9e266412184)
(.cut 238063310699
(.cut 235915827051
(.win [0x1380a8e30c00a14fe,0x73f84a2200bde,0x53ac4fb900bde,0x431c512c00bde,696738646362,0xf21e0540862941,0xec2166aded3b8d6a1,182732195062,685519042512638,0x54765236259f3b5e1f23165e40def94e,0x643fc00f8396e] 0xe0aee0fef1f1b5e3a6cc478fd61f089d2e38601b14e370d124b5419d2e7dddd02626be53efb2abf136a15c6e5aa29f5ea1c363c658422a4e9515f5d266aa0574630a69c63170750de63071750e48786dd056b22059833b384c15ea14ae7327d4600aea9c0923bd07562fb4408a0e25d14509917d1018da6b5a2284fbf1e9d8635ac5ee43d14d1ffd564e4ed80fd86983f96abb0a34c1f80aa4ea02db37e0f311e2f96d60b3b86113eed48597811c40e1cc1207b9 0x10641d05a63484a30c5712907be507c2108424f86642307c2317c1f07c750907463083def9460f02a4251842538c1ee5b80e10a565b824ae5daac32c422f7c6319460e7bfd810846307be2f8c20f68a4231836509c60e6441a209)
(.win [8100127181178,0x80eaac74438d68a,0x258d948845404f9,0x264719fb900bde,0x35208b0a8438d6a1,4269544047862,423626969188094,0x1e3283ed0450f423,0x3c1a9570407fe,0xe4b2d4fb7347cb89df23165e40def94e,4614186350945,3531622332779,0x348c9e57fc00ac69e,0x130efb8a1f400ac69e] 0x55e654e0f56342264bc3da0725286de2797fdc813ff6bc4ec274110cb0c7fc46329354cc1aa3bfb6a2d5851787147d3087696917c973e649971b2ca51a3bc56bbe048ff3af84dd11a8846ade37c482a70edfc6e2dec1def3e7b5c64e9569256d16bc64e5519c7262be5646709d61fb77295b3d3c7d38141a084a21e0ff886d4b0bc60e50c94694e3589331626e669a312e2a303f21f2649bc4b07871510ed5cb688bee3032335824878401ddc42652e7055f1f3ccebd90248fe611426f045477b4a160938 0xb910741698d2128c315407641ef941f08421093c019109beb76c1105c60e0b4442108ba127c1f09c055a108c1f08c5f07c1f104ca418f4a24fdd32c65a0eb107be0f7c211842712e8042107be0f7c23194418d107c61183a31945ce39d641f09420f83e3083c6e2908bdf084a117c2301f7a4232742518c6106bc2220c))
(.win [0x5f43bc0afff7bb3db67920297e,0x15eb2075aef0b2f08b81850297e,0x12ed5b19342c6f48b9c2fc3000acf9e,0x1a5ad2fe89c01d47ce2780420d6a1,0x1161d0b525bb11f4e60c04f6,0x7381e047058758eeed47041cf906,0x425cb86d43745ddf0b4809f6,0xcfda91fc7c2b6bc8f98809fa,0xf910a4ed2495dcbe93050438f423,0x3e8d11a6a44aa16ff7d780420d681,0x55cbdbb1d7baf3844a4dd323c72f42790e0da06b3,0xa2817275caa5f9a384803961,0x13a2a75f6cb508be0a299e8c53c4804ad4095b743cf903,0x8404ab93b264f9a56c4809d6] 0x4b831d17ab02af7eefaad7957ccfeafb2fd8f3bcf2e132d786cd251c8ab1e37b5cb5b45806640e44b0eb946a675ca144077f0443f691c68a3e54e52877b8cae623785cc46eafd12e6b0e59f62641899fbd417b6f3319d4a0c65075ad8ea0ff0bdf09068cefbff01c5fb582dda4d4c9a58c4cd4c0937628d51f26bee2ae45ceed7585940b24709633ddf37a7c24695732ab92170b6f052f10a3487ba2f010237709f8adcab6c75619d9363434209e39041826a6de3c0da70ea5a1e7f8069b52e3ed6e8b451e110021b42c339da0e59a4fdf272826aea8bb43c02be79270b28b6fce927b998e35696b1cb18e13a0ce38848bcdcc0781ba1d2242318baf3413cc7d5a105078e02bb1f486cd6ee8eb9b19f68b717515160e461c6774010501804fd28c389161c89dc14ad7893a2141da5d95ba6af8844155b4938f91c3dd51ef3577200c553cd32afa854091c4a745c2ef5a22b84a1cf325bcc09146c38510d5f6cdb03da572d65a8c3febc9583ddb2eccb8203d702ecbbed28275d1b64423b9e3c97085d328ec5bc243e4f7b92d73b6678186182e48c6bb288642f02ab71997c8f58bd2c349ef5d456e61cbdea29657485445e413dbc821b2f8bb1dc77c751a8862495b4cbfe2c1add738b5a37fa699d9671a11315db6a4ba45f3127cc281600b2f59f8641dde572add533b89e214d4965225f92026278c29838488aee4336d2e11402237923e52098f3840a922a277b678de13ce2d39571a91a1639568f9a039b9f484d99e8d8ce20c4a2337 0x8f3b25f82e7d901c22a15ea266259c84378584bdbc14b02229e1d9e2a5e4724d756b22e354c8226261e59dda685dd76aa989fed2242192eda2665e58d7e16fc14eec1e48221e1e6a5da21cc076b748aae493c8211d9a269eeaaa061ee8f92989f134222222626221de902bf0fb548a247022e15a6225e226f506c3ff36fb265421e25e32659e5e6e92b1c421a695d821e221de2266608818a)))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c103 : Covers s103 := Rapid.close s103 (.cut 235610233581
(.cut 235915826923
(.win [0x148fcf3f8a800bde,0x57e7dc5ba80b54,0x144579602b08420f424,0x2759de91c80b5a,0x1a7bc9832b19dd088d6a1,0x24e9e6600aa040406f9,6418802434115317,0x296033779800400f845,0x320b883f7c56068cfcfb0f1129087d20f3621662961,0xa62e685f7c8408d4aa] 0x246c0498c6fbf095bb0ba9c66c08aceea53b0898cc3fa0796925aaf5f0a4fa00353ce59e4000f6780519480df49309e6c0a1691baae860ea9f2a753309a96c7c6100346610804205295279174c1412a56cd9f4b061afca51e8a7fe30a0b524960135260ffdbd29f625b3abd87dbc569d8d0cef0c207b95fe4dec3d19ab916467eab470dc582d520aac8f3863903ffe6b53386141f12ed84087bef920b6a21f4c4a33bb21e951dd0fb3a0a87201c17cc573fc0f598b27f67d93f9a0f31637b5ad5d84b13bfec0e82b424462149b92f971f7b05d45b56acbc2325c002b397ce2027ee93f20142932cbb111501961c0a6420bee212480d4704c5a6a6f8c73e57cbc1384eeabe98248e65ff12b480b41a018b1fcbc82b6347e698119382f10a5599a1923f377bdc61309231f80616e057043d170afac6f79a89c503981dfe48c210ec2 0x2d48df0bf9757c34081)
(.win [1873769924986,715724263787486,2825773386580,0x3238c008420f424,0x4b95e340862941,0x6cefe419dd088d6a1,0xc17d738040406f9,0x2b9734d90000af90e,0xbe63dd00400f845,0x1b8f3795d24db6cb6409a2961,0x61076268408d4aa,0x51723a69998e00ae929] 0x1d688046c4d8681b67bdf5d9001125596949ff517efd492fd4775f31b2cb2847951f8e4259f1a376fbc148f88df3d83f4f298bc979613304ee6c653d4b8c5da0f83b7764b224d502b0aaca385244e676d950e33a7d6a84d9d55e6b6eac34e2b1de25814cdcfcfef97c36de2c9a60e06ac1f66654c7931355451b18cd75f7d9c7e5f1420a462c7bec93701840cd5b0213926257e6c114c7900d0af22395e51619c51fd39e40cf2013f26c42511c88446981328b188ffe88d6df22b25a008b4302de5610c1307be 0x6908a5589aab768721521979d2191eea4240859b87676ba861be22eeea259e184c4f48677799a9a767a4321e221de226661ef488878987889792f72261e22221e2241c188))
(.cut 235614427885
(.cut 238029756251
(.win [0x3504d51d5200a14fe,0x6f020ab80bde,79175460850654,0xbd3679380bde,106437019994,0x31352c40862941,0x944db9da5220d6a1,0x8500ad0420d6aa,0xac9c3d3b600af90e,0x12cae3d3b600af90e,0x1ab2c4e5b400af84e,0x1812e3d3b400af84e] 0x14af6d8e1889b962469feb17e6722f478af44307a33db636ea4b85d64c2e4fed05b2a4df91b071912db42f37889623d72bdd860ac0508bfd2beca2a0b70ddfd3580a7392eca9e2508839fefeebdaaf6cfbb39afdccdd0433b9ecd3b307b781aebe60a6b9b22c978bb04a6da1f31372efc10a4ccbb022f6268a8ee59353642ca109fc1f72851e20e2e03e7f6c286e187c01d78448f1805710b8d962a760b8dca10a304402c140380fe708a0f063f 0x6d935ba371c4844113d5a6eecf5012472c725742092d6dace5b467123965763901a105)
(.win [0x2b1ffcaa0555044414e1,0x3621c1a4820ab80bde,0xa20b1f50279380bde,0xbcb69dbf9640b54,0x54f4dd5e492d0438f424,0x8bbe529a40b5a,0x1827b1f1ec802941,0xa32b7fcc4b80420d6a1,0x67446e182f15041c06f9,0x122427c3593d3b600af90e,0x7312d9fc99920414f048,0x294c4cdbfa2d0420d4aa] 0x47f43f6ae0d7ae2b32a56fb003820d2836026605d80d8528e7943e7596845aad27ecda71f22fc0b7fa7a80afc2b2effbdb050c4e1bb47834a7aa512943903010946c7ab8bd1b28f2d9df29df871ddffed843a6444fba0e8767323c9c7366fea0122dd8457df4c756c731867ac123ba498afaa95d892fc96131f51e5133310f47423debbe311dc66332ee9996a95c2249670beb6d7842cf68f32f828f8c35ca547bf2537e3709ef18e0b1f0f3853d5a52556baab88e9d4c0f2c5866a459e376a01f6db75c168a32722fa21a9b0efc8128bcd85fe60ce2ceaaf880fb771bf718ae9b9862f8162d97390e306a55869f8c54732cae6091d5c57379c6d25e8db620557760e1489523107ee28857f3baad900a2e84347624415e9c059911baf9d8d9e5438fed40b6c115780aab6e88f986fc19e44f7a3c4ec10cf1ff1ee610be136ca28c26113a 0xa9fa25ae2396371db2131c753d11b72b96e7044102))
(.win [0x44c791eb7000a14fe,0x702d5d887c00af96e,477186075134942,0x4291ff6e00bde,0xecccf88420f424,0xf42e3b40862941,0x21089799dd088d6a1,0xcf7587040406f9,0x2e0462888000af90e,0x7e6d46d9c00af84e,0x7a37e2887c00af84e,0xe0a7908420f423] 0xb5882618a59a2f42f4ae95467cdf35acb687c91cce391abfd2489d31076f76bc6abe4403bf12ee473098327d4847f82bfcd45b0a82f51400bd6afbcea0a51e8186509bc3735a57cebefb1c4e9b33267a6fd3d669a0a3a6161b2ecfb720d4dc928cfdc5ad6357941108d4cc50d0146b0d2213c083383bcd91a96b9275bf6b1cbb6d02faba75b65b4e90458f157cb8427b0b01665e2be10511ae39ee4dd2c251ba0e5f8027ba0b1b883397ee132e4b68ccaf6d4083ce95036006523587711948130740 0x33b227ab4ddd986c498dcdd91dc0896b6d672db119239657639018104))) (by decide +kernel)
theorem c93 : Covers s93 := fork s93 235610225517 (by decide +kernel) c94 c103
def s113 := a s112 235882272619
def s114 := b s112 235882272619
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c113 : Covers s113 := Rapid.close s113 (.win [0x93b983a05e94a19478c00a14fe,0x37883690ee7e5925dd6c00a14fe,0x59bee52c3a9786f950297e,0xae3dbcc98cd7f5098b97e,0x30aac1fb310f2be283fc14e1,0x7c39c0574bbb8f82048ceb01,0x137f976a6a409d200b54,0xe126cbe56f1cafc2952,0x81561793e48674abc3d4d682,0x3ece1a0fd5e3e612c3d4d692,0x303a86d6013abeebc3d4d69a] 0x302528519f4dd8ab6360af2f78ee5aa7589882cbb8e6e0dfdd13283c3011943210dc392e95c1e512648add53f71dbb62db63b8c6413a5d5e4f31c6787e238af9dc2c21ea0295ce219fea8fedbb72ffd0b5612bdbfa5dad4f3320caf2b727ccbf5cf85d0543dc7366c8391e6cdebb573e24dc89f6d44f9fd7cf2c439855a62bfa5e3f624bfe0ab6a4b1f74c57e659c14b20b1f9be1612aa084415d09c24680d0886c697241447e527437aa24de93842780f5959eeb765c07d3e2bb1db31ceab225d2d3db3298032f91b4d3d75bb1603dac74e7fd5bfc635aee5cf9da366e48300e1a53cbd52c7720917e53a91ea1f4ff481ac14dd5250612aacbc84c0c8eda74e621ba3106acfd58a44af52a4b8ccb2e4d3744d870b2248a730554a8a2236fd777533901e00e7b4f45d8bc0041141f28a45584abcab61c23580dea8ac09f6f6b28298770f8dbfc0ade454d139237003953abe30dc5a75559a1c5ccb89ff4f8bfa8d573be377c9c689b50aa47d0d123f4b292ce9f7732fc43e1fdaec98b562a80542001362c43daa7f3888c6f00fac8fe6f702db930699d0f7ab855afd849ad74f9c54801cfa282f657d85ba3f5b1d9f5c2fa1f6aa10d273a3e853b14059af7e40b1bc9883d9499efb3333181be671df03386a0291744131859ae7871625dc9c9e638954a07827fb7ad48b989a329c37460041dfa3fce6ad8c185be318d840cf8c669895b5d64a7401b6283815e3e8e6cc3719c5 0x15fc6686b3a1b12372c96476824984d02af825ba56e291841e502724de44bac4f36f3132c274c234a88ecba2763a592d16943fb71239657639068105) (by decide +kernel)
def s115 := a s114 235614418795
def s122 := b s114 235614418795
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c115 : Covers s115 := Rapid.close s115 (.cut 235911633771
(.win [0x224d935ef0800a14fe,0x49dc3c772200a297e,0x252921eb5da00a297e,0x47ea770853740cacf9e,0x683af6042c14e1,0xd730d300bde,0x1849b4504c0d681,0xfa33ba70800ad69e,547283374977518,0x3f621298831ee] 0x1c3a3978060e4218127ed16a4a1aa4b5b89b61d51513a1915c09076922a304f296ebc472a3bc0fcd879a26762c7a9e1d27c9571ed5507706bdfb18db61d856232a96f5fc676151b6fb58f4905b59043c722d71718ebf99428a9d365b6c70342993e0e7c1e2cbb562e5557f708ada07ee058df3bb3052147dfd6471aeb6e398173c61b36810db0c6ab920e29ec852ffcc2d1f164b788269c10b2e38eb7141569910979c2a2de21a0704113f8915ffca88fe084c304ee984332c03a76c025b70223dd831304c0889ee04c1106c5 0x2b792c895d5ad40f92e79b6b68c3c935bacf19242112d6dace5b4439249752dc74f4923965763901a106)
(.cut 235915827051
(.cut 235912158059
(.win [0x1354d404345360b170f56deeb9c06400a14fe,0x2e3cbed216ffc737eb43a57d042de00a297e,0xe973db6e554cfd861b658843f7b1600a297e,0x2318a49e550006dac1f9825e4845c14e1,0x1b588aa03d0d5e7fe14343dd9e845404f9,0xa4b920b3d8bfec89eeba0b5200b54,0xded09662a38cbf0157e6d1cb7ed800af4ae,0x56079bc7679095405c620c086fc4382952,0x1cfa62c2582c12a015ce9ce57784f0d681,0xfc30d5316f9a3416f3189dae93f800ace1e,0x2f5f38acca7cb28690488953031e8,0x411108ddbe1df0b26ad8ecb6ae0428c698,0xe080009529767f869e54701148428c699,0x43cde6287231adad2918e71ff30424ca17] 0xb17c87b05ea007760717a4a87549e8229326ca36633de83853ea735e720ffc312248e8bb94b165e9c48b78f08e42e33cf7d7f288d386fe77744911a2b3fda70a09ea07aa866b8ebdeee7712b721193a3e06f44d1fb4715d46114218c84ff1c864657743637fe0d46c1c03cb7f1f58f682c1ca06eeb7271c66b185dffb6e66213b7c914868d4029fa5f549bcb2b77a2ed67b852f81fc9221a5b37c85c4179b886af156092c671f36b413e6d34c40edcef166bb2a4b5a8ee16596d9946c259e23dac763c860dac01a90bb5d8acb00ba87ba86a17db1f041c6fe3cd6def125000605d428c44a2cb62f282c448ac46d949c5bfc5ffe136c59de24a15ad38d5aa70e8a62f8d5b690698b1cd68196cdc96d2fc1c2a9637b6c651796fc9df42becf75c7fc2e08a52f817e5479eb8036fc3a0144cc3c093e8784db5eb14a0be2ea96e2f4d6a92bcc3b9a050c8d5fc25c2fc4d90971d000d96fe91b5cb13ed676904cf3c61f1dbda6e446efc88c86b6641d9b6fc0a918dd3f9d8ca1115fde8dc9aef863da5388fe00bf6609fd5cfca665e583acc845f8006662ac435fbab1900af76ec866a5681692c42a119b4b2d800adb34f0890216514729304675ac6c7597d43c0c1e8c1f3798009ad37ffc2a9026746266f88042b669b9aaf3bcba9f46fb442634037a9b88e33cc6ea366055f1386acc2bb21e59412580284844ae371bdb3e83411d628437fc36776868ee991ec139012bc8f8b3d6b28e5460374ea03a6243822c3d2e45696a72bb902badf0c9173ecf4a6e3fded0002bd9c6c9b8fdcc9fa18b9847fc5077f1a5c9f64a92a4e794e635a316906e03c34f32f860384ba352ce065eafef28df70a5b6cef10dbd1eaf5860638a045ac6fb243681246778c96f8c5e2d33 0x2368ea4de03fdee1b549c41ee721f77bdcd9dc0b8c0016a3a38736609c0109cded5c29194e6d8ee542770738dce2b6ac1041ef8be2f84df084507bfb961cd5d3bcd9402c10945f093a307c5cf3c55f9cbafc8b2f2217a0841f18c5ef846328386cef93832ba8e7d55469110641d29c58f845f105813e22192ea02ae7be88420f6ca306c1d48be1d9fb00a75662e18fc576107421174210946500827432a93df7c1b991f68427692b0bc4a0b1c05df5c6405e55ef363e1e6108425073e5093e3032b3346a5bc1776881168c41f19460e83e5183911bdd85721ba23906020e107be11841f28461002ad6d838214dbe178d3144230839d1945ee94412dd1e7c7e6e0befb6d6f107bd6f7ca4e945f32f9983904c78c00686da7c41ce8c1f0742129c4be036694bc0842cfd6c8e1083df08c211841f1497dd3a1054710bf53df88420f846117c60f840b2211)
(.win [0x1fc2c2502c00a14fe,0x71296e30c00a14fe,0x23e05042de00a297e,0xc3f4fb900bde,18782206561246,0x728e07ed800af4ae,0x2578bdc4382952,0x51c28c84f0d681,0x3f68e393f400ace1e,0xc935193f400aca1e] 0x1f5d3b0fc710694eb31b7854bccf4b068008d4ab554c2cd7fb5c9e4d588a6aeee6c706c4504d43d1728ae4be050a1e83dea4389a416ea05529a20ea764d00bd8060114d3187677950956d824cf510e2607f99ffb07893b790177e2fdf000611449c33daaf453843205db58dd80a9764ac464662b7705f9811e00ecfcb7e9058c4d4300bd404289675c20e01d9602da5ecd2247f002e2d242247c7139c8881005be 0x448875a98586c97a043bcb2dcc42dd8ba1dcddea9aa5ecf1153353170eaaaf8899a8977868877843c4d444c4bbb46a226221dde25e412187))
(.win [0x100cd51d5200a14fe,0xae7ce8eb5200a14fe,0x8ecd01585400a297e,0x54b5806cd400a297e,0xc44da20440097a,75183320983143673,77294872944765705,0xfe0221780bde,72029016951774,227102952276,0x39756e204202952,0x25892204102961,77294258764699265,0x99760603b200ace1e,0x5f5e1b23b200ace1e,0xb67e12fc3000ac69e,0x2ef64a7b000ac69e,0x479a0603b000ac69e] 0xc6bbb7d44a8a2384a8dc0900126d76674d743f966fed15fb6fd7e0250dd8ccbb678b20c0e05304f5cc549ce6ed15f9d5d9627e3ba9caa06d31889a6b6f7773745ef1c9348828bf8f6d9b47ed90201c9b9bcc736230a76106467979f93c2ca1f5a12f6190433c3119685613eb85dfd576e95b99bd3bdff8385f1d3f750251f20e279b42750d8d0441bc9d207c16b95c4713ec04e363026063497808120635 0x6a243cd4c343d4c31762119da61de6a2c0291310cd352ed5206c85798986899987184334c3c34455ce322266a5e21dde58369153353170eaaa8c48877898898879f7a44cd44bbc3443a97226616a2e619241a18a))) (by decide +kernel)
def s123 := a s122 235915884269
def s158 := b s122 235915884269
def s124 := a s123 235613838173
def s125 := b s123 235613838173
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c124 : Covers s124 := Rapid.close s124 (.win [0x184612948d200a14fe,0xb90d3d16d200a14fe,0x7f559412e1240caf96e,0x108adc75ee1240caf96e,87865362976347361,0x489c8220440097a,0x49d1755043c04f9,0xe43679100bde,987046026939358,1231961721684,0x75de1ac04d8d682] 0x12b603d9eeb34bddc5934ca8c4ea63d2de276b53e8d4ca43c226f7fac3ec2bab373f307e7733db266b371900bbe616afed7e9ade11f6d401a39eebfb193ea43c3c1003f7c5be53f703b452a4525f248909000cb729ba56e334b6bf68289af185441b54810efa47303fa35f7547b9997a3da6e2f25e5afe4f8627d7184c65463167dbc3f7409c728e28996e75255051a93a8d2824220b0039c789a460532f474dd8286ff56c300d7ee270fe10829e1661c0c49a82bb30260b0b48e604b6e5626e809ddea1445d26678081206c5 0x9a215a4e707be2e73d415c4211841cf842518bd59083e118421184210785d104b50794772ab99844e2127be109462e7463f2241ce8c1f0742129c41c206) (by decide +kernel)
def s126 := a s125 235613903581
def s127 := b s125 235613903581
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c126 : Covers s126 := Rapid.close s126 (.win [0xa8725a78b334e7845c14e1,0x73afed4610adb204eceb01,0x5a6d95f0c65c0cc458097a,0x1e16670e7737ca4845404f9,0x4e22ffaface9b84eceb09,0x881bb214dcaa12940bde,0x46b8a4d3283ba00b54,0x24d29e0fa48099c4382952,0x153c2e04e1d764ec4f0d682,0x95695f921154670424f464,0x651332eb9d5156f40f9e] 0x1669a1d1dd5e7819219057156eec32658873ce0145ba992831762091fd81b75d6af2af7c7b2aa3b2bc8dc3c99a393750f48b8bf552e7be60e571a809c94f3bce6258054e7785da99362b9f0608343cfa9db90392cf3841633c539fa5e5fc7b7ab2f0dd5eea7143cfc3bdb51efa8335d04f9e7cd98e1a591d88cae14277211f181f82854c3f90659ab619750d7374327293a124db7022d60a8f6f0e5861df0262fdb513ca6bb89e602cf93593e35844e53993a44e39ce429f9f69757c7240dfe93a511856caea4c75a7f17e8125b6c3f5608df9f30bc4181f506a7aab1a6a69dc58a70aea3931d2254068a0806bc140b3c04530c2939f2d283897e79486c7a8c019e1569f3cb64ea8b5625e801ce1ab2889c88bbf63998c3b23b87458ea58fd7acfd281b0e0d5360366ee07729e76ae21fc49b48e852e14627ed4a3caada850a107478acdbfd3129b68626e24f1ab41de7bcbf95af7d3cd48f8953a036c9c3002e3eed9f357a01a25b00f7dc801b6de395d98810960acbbb3986674466398f483db1febecac702e39b90c83641863c72cea6dec085d0f082699cc8821ebe63887ac4adf292dc28b826d708b553e7200f8caa1eff8b02158bd35db62b26b262d49249620559bd729386a2c3545ba510f7204c3015c5 0x54944abd781083e2f7c62f83e500c333761aa0818ae7460a8caf6d589f92e479842118c1ef8be3083c58203) (by decide +kernel)
def s128 := a s127 235610225389
def s129 := b s127 235610225389
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c128 : Covers s128 := Rapid.close s128 (.win [0x15a0632e57bf3620edf7e00a14fe,0xacc346c46f273482df7e00a14fe,0x908c4a6904555305d0000a297e,0x8a11bbff0991b87a41e000a297e,0x11b40dcfec6ca349b2693d40cacf9e,0xc820842928810ff76bd3640caf96e,0x37632770b66b410a00470097a,0x588a1b07e9637f362846c04f9,0x85aa152615b1858c0b54,0x6079bdd6681a71da8468f424,0x2c93c3065f20ba3ff0508d682,0x3c8b072cf616050998508d681,0x17a17542d0d506f440b93,0x93b1c295112d24006b0] 0x4431d50786e3c2350b46abbceb301b10764467b8b4101e590aaa2485570a45983cd745f3fac6a6f9cda8d61866bac691ff236e8a39f39f298244bf754da1773a13be809b08074b92834d40dcc5fffed71cc2a977435ccbdd79d97a1adf37173cd345da78deba3f154b8a8bb0e3f0a7917461eb88a1c0e60d059adf67d5a351958c6fbf6513f9ce0d7a569634f7c25c3ad0d1944e70933328d447fcdb7154e2d4a1a3b2edc861520d62aeb264bc437d01d078aa4747958c60b68857a19c2e3a5b2fd07afa93de7f7244c34cba1f9726f89e781d67682106b878777b73c20e0077997f8bfac15d807e1868151bf19f53a90acdcabbd422f0c76bf4c3fdc39e8686c9209f920aea64f3c9466f457e4bf76de2f8ae579e64bbfd32c883ed59891d04f81e6ab164ce7206f0e3ab1ccd404d7cc615478548cfbdac62ec44c5f4581181999132ce47e3845e5cbf08ce576845e5cbf2b8d03ad97c155b118361f97c15ea4bcbfd6accdab1ed27ca38abaeac0188e014cc199ac5135edb913a246643147f21e689e2d7dee91001a50814c11e147b94aeacd44c5e5cc55f2e912fac88b9e18af52ee5172536644f3dfe1011d6af1ef35d70c582f091d74ec60a183295c45a196a6ad63bb6ffade4ccb601a68036c63346100677935c84f477865efafa102451f4731061545d87a5a00c3b1abd 0x145f7c646c3822073d19162a6dc62fe8f3a96a2543042319422f7c1d083c6c202) (by decide +kernel)
def s130 := a s129 237791270621
def s147 := b s129 237791270621
def s131 := a s130 237761378029
def s136 := b s130 237761378029
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c131 : Covers s131 := Rapid.close s131 (.cut 237757183837
(.win [0xcb72e0441430d7a0da66fb943a6466840ca39fe,0x73f9cd245e78da2365229c20a7bb96340cacf9e,0xa2f644c9b9b2b2d6c84c434fdbc4b8097a,0x5e7c65c09bc0bbfb213e19b305ec550d68a,0x27910f373ec9b4390372c4c5d4184b404f9,0x171e5b1919132a356de810ac81de00bde,0x2a940a11502e0ed5224e18c34d004b0f424,0x57551a028a7861af1a02167498aec000af4ae,0x710e3f927c691d63dff00217a85cc000af4ae,0x506d195497238638465ed87d8aa8550d681,0x18d2eaca7678cf3b7d749945c680b93,0xbd3800a605faf9f122ace0c5dd254600a29fe,0x2a9664e658bdd0d380e78e7ce0518600a29fe] 0x1845e39533eac55e68c8e20f6e7bd3c991fe0333f8a377a24963300d3a35c8965f655c7cc624f67a930237fb1dc0d5839da0e34cc20b73911ae61e13ded67d9c9bcd4c35f6a9dd4d74cdc1ee3c2c86c8b1adddffd0017f9767b93e5d58926830018d946eeed52240dde711169b34268885fff32f3f7a912b4916f9573e3a5cc3358feb58cfda4c1f3536ff3ab3f81ada60d6b1ff9b743e9e2b77df172cfb4b0307fc1053ef13f5eca3f411ad48144b541779260b5b8e686a7b54b5d93c85d41f8834e310ed3431d59d6fbf92939323305c3dfeb0ea421d5f710708d1a43e69e104c292c90328ec716fafdf373fa450d6df1d8059c726503f4fa76613100fb04f3cf7d9270481e6b1618b85d2dc449bce3701a635dfae45f4f9c3519bee699c2e406cbd63e080a5fe7507142a097a0a5a915c22e8989f410c74cc55fd74c2afcb0db6e8ef4d1ea12a63cebd56ceca69448c6b5f10f6a84e090678891c1f6243fb5c1593521d0729df962e7ff63ed1ac0d6a101051d949eaa94d484fd160df28014c79c56e502001e70e2d350eed48cb06297459db06c69663f49b254718371390d6fd42ce8d72fdf5c6de2ddef28c3e85fb7161aab862168f74e2ab0b290074744638ceb7852cdcea23eb84762ed1177f9082ea92940deb7a9dac1dd6e9615f191be5a69a1a454594c189eaddf9c6f5ed69f55b32f1e6551be53446bbb9296c703d4729a13d41460a3d913de9d887e70a3669ce20bd111d30819e83fb141ee796644e42ddde9f46384dedbff48cc8a2e0ba50a262789d6ac27536e1b8c8978836e39ae8030764c9604e4456e5561a4d6e861962777c0842a3f5216886242a36d24bbe2c08339d930295c57c068426b7ebcbc85478f998d67f10cd84ef4842917caa09639e8b6e2ed3cea971a2375591b9b533451b1d1ce0c6a0e1d61abd12427e0f02b82201ca2959405225f520e821b8705453917785421ba3ddc5e2f306c37382092e61f20d12e527970b425046984ec343a70895be3c071b89e842932a5a9b8dd0790040583f816c60442c5c6bc49f290572ffbb62a0ca09854c979c180ab35b3d29289812a8d8b070872fa5885d57cbe013907bea4301cf4a4528bcbbffa98d2e57261ba5fd9f41cc0d31b1b568ede023eda759fd30af587a7e7bc38c74e622ec0 0x2c72ed049134a018931b2b81020c17d060407d01ec27f04006fbaf33dda6aee4eaa630409325a52558602496ca536005de6e17e1b117a6c794ca10204080f9f41750e14089141ab3c47b229f0a2523f2d384074e9dbd84fa2428911f4505fb56c8e756fe044fb6b061020c1830debf78fe04284fc180c92509bbd1d21f268e48406ede23c82f1d437b22447d9ede71b5c9430c59c62fc21020c185020bf7f01f4080fcbe307)
(.cut 237761911517
(.win [0xaf5e2025cf600a14fe,0x1163bf1b007600a14fe,0x7cc19bc604d0097a,0x57d6909b0568d68a,0x3f77e84784cc04f9,0x3ceb5187480bde,0x36a1d1a0a80bde,0x9ced0ba0a80bde,0x662776c784c8f424,0x8440227995600af4ae,0x8416b4af0568d682,0x6d86fd808568d681,0xe968b5f284f9e,6330213254844318,0xa000efe404f9e] 0xcac7dc5ae8bf308cdb6268f2f70d0bab4e14bb8c01d3cd1fabd0dbac195cf511d7b83aaea3402c9ec70d336e5032e773bb592d854d294a8c3d23df8a4f3b922179dcffaf0ecc670d5cb0e2eb5e3a8db46d863134d7a495d2624b55b2f4bde3ebd83cd0809152773a1ae6ad1ecd66eb74167f0cf6500d0582991b36faf3023fb0cf20a1f3102d19e491c8a20499a1b592288ec41b57e084e634c1869fe0408a42d3b9b1e18beab145a43900cefc70503b99307c7db121b11f27e6dc72d2ce381470ef2a512e10c1708b7 0x199e4191a29cdbb2cc93c01c6437cc5076869645a43fae420e7c612749f18c40502421184a0e7c2136c3189841ef73a319462f7c83a4e422f74652745d184414ae42948c1d4ac9a792c2b7442338c60d73a536bc1510416a3c974536f7968208a40e7a322c54db8c5c4a6e42107c62f7c2127c02b92422f84212849ce8c006ec416b7c1f04c217ad811584250741f0845ef9442620e)
(.win [0x52270ee9553a7975bd68006cbd6215180ffe,0x1ca09a1c7276a28faf260eabcf9511b007600a14fe,0x16afd8579f679628193497657323ea6b250540cacf9e,0x1a36be79ed0b9faf62bbf8078cc4ae1d450540cacf9e,0x1194fb9357293c97d48059c6a9d502e604d0097a,0xbb0400cf7bc87e06f51ee00a61d7b6b0568d68a,0xcb0dd922ab64abae8e12cbf8f7054d784cc04f9,0x1312c2e5a552af1dccea340ef4d3cba0a80bde,0x1027d7fe52fea5037685c1251b6f3ea784c8f424,0x60d675d325edc6a1bddfe770c89dd970568d682,0x148d3cb7913a2e084a9223afef53dbb08568d681,0xa43a27def740c6736906ddbd956edd04c8f426,0x32e09ad53e8836d780767c9545e48200b93,0x108a32be49c3343b2248f07f3e211484000af94e,0x53adb6e8c2aae711aa4d7330c8766cc83800ab06e] 0xc725aecdc51f5ba856555a4897a5b787f7a94f1040ff01ec9b655d96f7859421e906e619872421655eecdca57a67c5edbd7a3cb5acd105ccc99a0bf021ce9d73402ce5988bb9c79ba09d440a9f4cdcfc6346cdc443b44c377b027667946fa1b534db3636db8b41876e235fc45654b34c97ea6cfa3d851317c515274462e6421a9aff4567b8b3435272dd05669384d607a5ccbd19bb6b7b6906a7f6bede8dbfa4b9ade45fda378a390573b6b3895678eaaf652d431b9a1ab1a265189f246eb283bc44386a9290bd8840fe1dac5685f60bbde45e6bac8f7a78976a358e0edd6fbaac14f627e6f65f4ed96a47102fb929af6fdf9df862a183444bcc984aef84a9a400e1aadf282b876b2e603b72cc43a7b3f5a2fec92bff02b53d8cabffe14f2cba92487589224fb31dea95de76514ba7e13e0d29fe2d104734a2228d772b10db9d4a880648f1c0f8127347e7c914026a7cdf941dbc2566dcea2573088724c88ad54c8bd6777177c4becb4bf9ec231a07252c921f07ad032709f701f5c2fc8fc744894fe67a8b0d3852492450de35413b5efb8b1f11e01e1fc90f4c89a053679939811e287ab3d6c3dc20c9b7e7d7dab9356845f0bf81323ee8f604acceaa2593df37f0960e275d2d2e58b2a5a2ae413e9e4cb71606701d25246e5c7456ae98779701ed469e7c1ef7e4466bd0893f55419bd997f4a2c0491d4510345fd7f9e1326f950740a4a46b983ccd22af83e33c156be05f8318eb6beff5a6c15bd0db2a8476ee944bca9cb458908923f38f2e0be291c84d5bce9b0a4a20ec491f098262a7fa577ce4256de9b197c33a1c9f5470d810511ce63a65e8cbc00ac8e8568a2fd08115dc64ecc4d39005010033b7861195f90db9a2a22110023dfa1d28aec5dddd7ef05fd0d608a2e047ae888152c478a055e786fd3066028cdc8760f3574f8ba5e4181dc0832f1781d57967db813ac379e79e753bda0b5fbc3a0034978aaa70e5275800a87300f20b1fd75a6cd4b014a8308421f52be70088d5544f61d5e142e292bde1bdb21bb3a988506ce41bd3c30de58dc08a0ebe761dccc3eba2e5980b0335488362ee41824226b7b48a3930c166a25cb43e995da986113ffaa4fd70090d9ec61486efde1c286e53674c1a5d7fdbd6494876566cb8cca5d6002ea8619ccc476c5d6120222c351c40e4b06c59174cf56a62da8eb513fa46c26564c219586fa76a9a6c6c19750058131f539711099913fa7891b0218c7437ba 0x13163e73f58eec4245813f3a3064191a29cdbb2cc93c353f8008221e3cdc7a898687b644190735d173db1a583b8abb0090bcc11df37c627195a41f3a45ac63a5574543b3ed0351b3260f1d1c074138a420e7c612749f18c462a8bbcd22715e1379bbcf896ea421184a0e7c2136c073351625d60f06243e890e6cba0414a5b64ea4a94756a4d6c42c366d5cc94301833c78041ef73a319462f7c85c6f1109c46037b71920305985e422f74652745d1845750cfc989be0c949abdc6db1c0442307c631745d17c42bc9ded2f02a4d6ddbd94f987e840e7a322c54db8c5ec0d0a4f05f1c6d6fc68947e506042319422f7c1d083e10b954e2fca6218f3e88d0656a042118420f7be117c4de20c))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c136 : Covers s136 := Rapid.close s136 (.cut 235614427869
(.cut 235915819741
(.cut 235882339037
(.win [0xa63642d86c9d16e1d7420d208ed429d148000a14fe,0x422a17b109abadc8e71d1d56c05a945b04ec14e1,0x3cc536c66715c162439a648e384bab25c4e8097a,0x589045f7cf166350f9f09da3cd7c41704e404f9,0x4020896d71afffa12b7ee4974fd73c23700bde,0xa4acc0287a2f7a016e02134b12a6723700bde,0xcb12cb71ac52ca50002239a24e276980b54,0x194c73ca37c26abd2cfd45dbd83db78ec3c00af4ae,0xb76e8be76f8483e5c4e529952b7ea15c4c82952,0x650e1d5d9b6cb94e070bad2aaf308808c580d682,0xc46a5e2881fc9bb8e19090f0a4bbbba5c200ad6ae,0x2a95cc578213b84b630a5dc9f285d801c4c42961,0x18bf260106f774b452da3c4de40244620580d681,0x1a689d1660a8a6f3aadf2d0410a51cb704e0f423,0x5ac8232700d106ead677ed4495c1132df8600af94e,0x91d0c9a5ac2557e7debd07f49d86b7a23e600af94e,0x5f22b6cbabb4f58202b625ec1e07813304a4f067] 0x1ffa851f0cdbce47ab4d460603ad6750a8921e12c2f31228840ac6e904399ce3142e6fa82c031e28396f677540e721ec02a8957007033fed7c26cf53281ee879ccbf9cd1344809bddcf2742b42388fa815c19643cf95668ec404e1dfbd6fd69b42427821dec3131ff90e2509cdcb388bd778078f79d9f96bb80c9e01e2493b1a0fcfdf08d1778613c51019fcdb37cf8a4e551fbe39423ae206d38899d9d0695678c2a28ea5fd7ed5d91f181caaa3cc868de6eaa8d4164e56a8c400bfb10f98f595dae5309106f067ba77077404d6c37455f8af3c423e6a25125ce80c89219a0b807987779a4d62e47762968da14a6d09bad94261edd6505be8615295a6c592432bfa93114fffd554fe6d56a43dda6184f09c4a26690f76153e65e5255a66e703fcdadff903f32835507c082e0f90d78d0e5a246ce53986e281528c38dec66706ebf7ce66da980097c1945133ffe7ae96da52f4f65e4a8f54faeead5392225098ab1e6978f317619195f9a8c52d2d3c3343ed3dd1c2a8be48ac1682f3c2f8f88b5191ad5a76d99b031f99f17b1792342719e58b936e3cb43dce058e140b582d4e413e256a7327d2a0b1f51ca03978cf4670cf19787eb85d59e2c8c32e7ce450cc90961aa5286d5ed2bdb9fac5b154c01f7d4c4349bf6ff9a195937cb0700c16ef9296da9a358fd97bf0a610fccc50e9066851a3a5387f26e6699327773901868668be93ce4d1fbb9ee40ef4d321bb65d0b42a80c2a6689b126b686e23dbc6c42d464e953acd57e36baba63b7947ca62fb6181de87749fa89780187c29c5489ff59b2106d950f452063c2f1eee10eb17a49eb665c7f6691a82325c1bfb9b2f14a53e32b61dcebd4154b36b326b63831e511a08967fb07653f6e1e6b675e34700b14ca4a992397502b269eff2f8607d94c3f3c4b687a0aab978bea5fe387212e17564f2a1f309e5b4d83b83850249fe8f191b4321fbe854a78053ff2b11c7e19e95017c51ff447dffe2fbc2022baddd52d55863195bf077905ef0a5fe48e65e3928b1ddfb4caed3a2fd88a782ca0fe5cb3fb15cb085a89e1f640431fb4cebd8ff21a19b06ca87ac4e021252446563b579413601047947678600715d097cb29e85357c0605e9a5e2009367ff38a699945d545ce56866bbc9c17c6835dedfc5b0be1c373b41640784829ed52eb32a63c172001feaadef330b088c8c38c20ba6f8f629223812dde08e7638b8 0x47c83c2c947ab7d7c018b2b0840408b162be7afa33d84f613a001a38a65d9b23cc791949b4d7881021359f115ce72adf36d8fd2f1c37f68b057bafc3b67c03548040850a0c081020407efdfbf005cd29cc14343fa9fc251107c24101ec47d09ebd8ef644184e81982c88ccb44a55c756fd0a517d04074eddbc850634284f60c506ce05ab7eb2f4789714341488c810204282fdec186f61bd80fc06cad801988391a1df473882c9f0409315f3e90f634870e1dbdf6b673799915f5a2c0fed2a63eb01020407efe0c0830603f7f0434edd19347a9cb26db6bf54d8e9040830a03e81021c082f9f4000508361d8443ef1042a462d11e8101e3e8509fbe76fe0c683007f3f641aeeb535852b93d24ac7b0407efe0bf7f020bf830214017d2d6e9f64a5b611237930a6e341020418301fbf82fe0c080fce630c)
(.win [0x1dc926fc865200a297e,0x20f8f85e04ec14e1,0x39ad5409a00bde,0x44f85423700bde,0xf95594a84e0f424,0x765d8fba5cc00af4ae,0x27291d12c580d682,0x4a9029e80580d681,0x202bb0ff84a4f067] 0x323b777c0e5a4d0303cfcd343d9fad87ae19fdded10c05271df43b755e5a2a070b6539fce5d58b457892dbc76d463bb5a37c20420ec6de4b81468980abc8a6b52c659d98b782554b1f4c31a5bea3ceff83d95a9a0a6e34d6ccaec10cd3ebacebfac5ea6f945f4c608865445fa2a9d42f1123126442014be12aa29462f0fbc5a64c85be9b80a67892bf7d8d2d6a3ed13b178cf474de7b559e9d5ef00b6ea1ca4dcde4e8bcf9a1c0fc22a9dede33e276e8b753f68c9fb059c0f48adb684a9fcc6e09806f5f22950fe4732ec2807982f1cf1825d6017351c210d1d8c81508c1 0x8202e22e3d828a2a6e90f8f221e45322022615f9fa21f61a21e1e1edf40da202060a09fdf6060dfa09f605f813a201f1ca7dca2dc9ba399226560a3a22020e0e120dee05f9f201fe0df00da201fe0a0609edfa05f21a0605f80432020e0e01f21dfa1611f9f9e5f80932023631b1f61dfe39fe29e19e180992023a2e2e1a1201edfdd9e5f1c8012201ddde11f205f1ea0df622221c4c720205fe0202020a0209f9fa06031dc20206060a0205fdfe01fa0201fc2038c))
(.win [0x68ef8d3007600a14fe,0x1021cd1b007600a14fe,0x14f7283b75600a14fe,0x815e7bda5f800a297e,0x7c72a05a5f800a297e,0x61c3971e04d0097a,0x6dc82a30568d68a,0x4c450ba0a80bde,19547631127380,0x1259f48f0568d682,0xa1e82d408568d681,0x481740b6ec000af94e,0x5c02225484000af94e,3224084155287,0x50af99c6848cf067] 0x7ce56b49651c2a0828fe478f2b3f5d615a65e926fe6a99844b8063b1aa550e65c91a4291a8b22d6f90c264dbfefed910712fa66459f8a76c19857e2233139b66c92469dcdffb46cbf7005fbd3d836e1b06d711e601e51428eb8b7bff8bba478e2eb523f71378e4f299f0c72930710b973f2d63390791c07607a87dedec3c24624433cb71c76dc06de643875f5d9ea8a14767385b15699d5b0630faebad8116e2cc90a12c604fb0e388d9f00655ec12ba7628eae01945e503647b0ca1608b5 0x6b49021c3890ddc17cf203f86f04d0101fc28309dbe82f234182f80a190203f76ea1c38d0e0bb77148e39021c17f060c27d01f3f81000331022417b1624078f9fc56efc11b1020bf7d061427d05f418104396102244890a03e7cf60c27cec11d101b387ee9f4379060c591280131026cc58f63bf9cfe5384f1800f1022c279062408301fbf7500018902146da82e9c9980db684c9d10901f3e80fdfc17f0204185082e490203e7afe3427d0df427708245102143870e43c7d01e4272ec767101bb788f20bc750dec8911c310101ec0870613f7efa1c17afad2b1020407f020c07f020417f0422311))
(.cut 237761846123
(.win [0x2d9aa025cf600a14fe,0x224e0f163b800a297e,0x90e83963b800a297e,0x359afc33a9800a297e,0x19797bde04d0097a,0x7a2801f84cc04f9,519019002596318,0x5e4cba0a80bde,0x15dd100784c8f424,0x27d176f0568d682,0x1cc580808568d681,0xa32f48484c8f423,2365614985107,0x1aeb83a3efa00af06e] 0x113c9e152e425df6a1ce6f58b128e23cb54d20dac6914b0b3cf04ca72059fd7e9e2b30db99eea09dda60dba3b01f4603ce25b9a7641fe766a9dcc3ed6ace15cc2df92be51854b3fe161dc4b236fead93eb2d3785f1f4276d09468c230fa0cd7de518022071805d621b82c32c7b9405eb7811f03100985f2e17a650166c819d7882cbb5008a7f0aafbe58270fe243b6c30a3fb80628b8d758b001f4620813c63511c87ddf10303e113b2c0312786529700abe610c1407b8 0x190410c10bcfcb042f3b14000d2086182089e7e0822760054102eb2f3332a8dc95cf6816482485d96481c79f9577c018416d863b3bf73f5303cc10420babae69206df5997120be904b1390c904303efb500e2481c82285f7617e389f7aa1040f3d03efc2fc104314414a208e079f8607e07a082300c10450c7540e24ebb4c4e924881e7db8617de7e395d8c08c411471c7438f40e44cb61722072185f7df8df8e185d0ba9044fbf0411430bcf430856882081f82181f82085f841e290)
(.cut 238059108203
(.win [0x1b0192e865200a297e,0xfe9c988f96e,0x8c88344c4e8097a,0x732ac2fc580d68a,0x5f1767e04e404f9,0x517a6ff84e0f424,0x157bccf23fc00af4ae,0xafe28cd0580d681,378310495123,107682264099,2134005256083,0x1c971fd7dd1c8f9b,8754377027694,941531079405678] 0x4051daa8b390d5e708abbcd75da2adfc359b05b6f84932cc73b026e6740768abaaa011ae9a43c2338e65f577617f0cfdbf3d50588df3342ab18e8bda8de3975920a9a96e511fe66e9911d44f9c38e129e1b1e12cc6c3ca4cd9e995c0332a8a16d37fc23f9ae6f329fd2026e78bcc4d381ff7d230ff54cc6229059cab6965c4b449a5d41c6df9dc4e3d54840a334d21b410259f768d4019e5995bec7166621a8f0c7018e023172218b94104d702270fe6485704073f60cc1306bb 0x186215bce6f8cdaf5b5282906ba2f8c2af9c20e17083df174252845d1804043358b5f9ac1629b81c21edeed482de64b0548109ce3383dcf7c1ed10882d4792e8a6def2d0b842519ea0c135b99348420e7ae317b9f3ab66161094e73c31d06492bab8832317bdf37ce316a4e4231945f083def8b81820c)
(.win [0x10c039f56a1536f0a80bdfbfe1be1fafc706d595a000a14fe,0x2a5a8202382110c773b785d59941e7ba6756e865200a297e,0x376d287948ff294fc2c41b0b5a57127553c0e73c4e8097a,0x2a3595771d32a485a70c42747f61f6dbc4d6fee04e404f9,0x5f29bb12b0ddd919023b85328793f564d2ab48057ceb09,0x35d951d87df34d7f2ca34baa31e91963c8f23700bde,0xd51f2cfcc2da5d153f42c0d8ff9a7a6a0bc21fc580d682,0x27a67191f5b050cb21086bf72e077c2f8b09a25c4c42961,0x2ee5434a109683a8908cf2f799b7a1b62e494ef0580d681,0x793bd329c809df040e32ca5bb12a0cdbe734bcc4e0f426,0x359c71447a26bec16251fab1691db11b28f7f80b93,0x2fb97c919a707f203f3a5f401c87940f5922c6f04e0f423,0x122da22cfcdc3503ffe5f2a0b7f0dee5eaeeaf23e600af94e,0xb7bb9819469f27f834d53bcc5e62649be4e6900f93,0x5d754524d17edb1f40438dd723b800004878f3509000af06e,0x947144c573530e7a79643dd540f7a35d40489484a40f9c,0x83adf953859a0390e976d4cea35b050b361fda049c706c] 0x2637334dd24b218d70cf57a949acc061a0a5a6ade8e6e4dfbeb2e3051531b27bfcaf2fbb3674ba4a30b05afbd106549896946cea1380a5bef31028fb56ec42d17a783d27b7d3aac302c1b7cd3c8d59252f8d3ff30c1780a5b34fe6bfa3344e9ce28ae9a852bc4d4947626c11f5a470b563c8599006d6708b9321b9f066179a970e30962150c02feb40e24a37560ed376306e430872cafe56cb7e4ef772e28b4c8fbc47ef3df78b02ab7c4623ac99dde5f2387498ebb496dbe851ea27d0a579c005613f13ef122a8a5edc496c048f150ff2bca5cc434ea8b5eb4b27c0586ca496119b0216ace8211925b80c1b8b1b44285669093468b3c5db7ae462aa08abfc328df165e428561e240785efcd91a03b343400f3b27fd839678227b2f86cb863e9fe8239b95456f1908fb3ed779bcd94ca1f96da31251fae392cde0bb042cb5ea6336447ebf980958741b738fd956c6ada21aaabff03b39f1347d9165a64f62638f879413f83ffa03f97f597db1308021c2ca7c9d38df31e4a407c56fd4d183096dd5bb07542449191585a4c7a475a97d35cb84ac704d79091bcdc5263aab7c54ffdb6f1fbaa316325e9437ba90691dd66d02e91450a5831cd62a206e015aaa2b93534249bb39dc13bae4cf0bf8f4fc2c5d5b8427863049643f5d226137b3990129b40f734113f9cfae7a7885c5124b4e3e2ed7a96c3131cce0f90a67aa858c38218745f59e8a22ed1e0e6b2c5753c638675224a396658601083d9caff3c71457706dd9a56a5056289e4b7621de22d16028de5bc857810c7204980f6d341cf6be62b231302e00da82480b39bbd83a69db6a552e48980c5e9d03006b52c0b810ace610e82d1a4a427a75d299ec2a81ab4f10a4a8f1cb2675a2b19d7c6e3852451dd85a50721c71141f26aa66b8d1b2cc91ecbaa79a8c62fa25a371254b14bd734adaf4fc0c5c0a8f517bb1bd8819c102cff4a321754c87ba32565854e4c098dbb78601d9eb1b71c31fae5137a9f01b9ce895aacc2603ead2d48d73841405a69219b61a5e632ac8cdc75025b688a7e9dc25f21ee001af92a6d2a1cfef91f6dc741db710d3786ed4b28de48e6f05a0b02657c3b4eafe06423557165786d3dd62b731b5823e2c9b33a41bfcf81e02c9d7326b7874226ec67ed4a2761de2f31837aaab2c7b7095d6c3deb43016375ea9133cfae09600533f1550bb6db7f1af8c3b959d32bca7b48a08f63dac1474a242b9bd81a0425ed825264e51bdf18fc22e7b49aacd3157c1653c53ba775d988effe79203545908884196194f58ef79a12d4188124b1620a8ac051b97215efbc57337062dcd23e628d42290087f2585c3090c89e059df31691f54ebdd3807fc4d6318d0e959dd05fd65dc444da80162945d7080d4dfd60123317131200047f26cca2e671ab891ab17d2a3bfc2875972c914636 0x4941973cbc5e9f1b58b0fe0795fbbe4586207a085e79f8a08a086000a43fca64a60a04785d5d69ad86576249f411c0b566609997c54c800a96ccaeeb2648a742d3e06b8c49ed37848267dc4a5ce48e14a09818e90f016cb79a9b031ee357a4ea4f8854904b23ad52f533c0d2af8067a8b565426f21e471a2de09dc20b0e7e208608a28d57a08a679d01e02050bc155d110119d35be695cb9e830411493db01ce310d6cac1ca7caa94be69122a78bdc2370ef0e2ebac81d7a17e18257e3820780c34ee68c70c404257472c4b71fb9c1cff9032ec5038bc7145344f8ff8e4725ef2ccea17baf2d1c8c84fa14fc207df85e8228a085e860db77850075a33a0572d5664257af6b08a9540fc103f0410c10c10c0138e1c3fe3b3eb82e63c6468cf8ec19c08c81f79c85d89f6e68a1880872f00c3ac612e59026bf8abee2ad7dee103cf40fbf0bf0410c510af22d6619803bbc0c66ef83c2e0c4c110e2086186375f71f82289f0aa55d55291171d0ee856cae4fac113c2dc40baf2390b8d46ed144f5916e8f2f4f75a509e20bb97884ff06b6208218628217df81e8207d1a28f)))) (by decide +kernel)
theorem c130 : Covers s130 := fork s130 237761378029 (by decide +kernel) c131 c136
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c147 : Covers s147 := Rapid.close s147 (.cut 237761846123
(.win [0x17e71d45ee8a00a14fe,0x1076abd0d20e140cacf9e,0x2d229c604a414e1,0x33d475d404a0097a,0x12f4e4c00538d68a,0x54a299c6049c04f9,0x4afa8c82980bde,0x6278c9b180bde,2187156786004,0xc398960498f424,0x2868ebd404802952,0x3a5332500538d682,0x201e9bd4047c2961,0x3a90d4420538d681,0x21da160a0498f423,0x4cf76bd092400af94e,0x73a1b4d612400af94e] 0xbb89f7f07c6c9c1c20c745b68fbbd92ea842dd0a48aed4005843d32d53fb4a3a45302001a32328e10630aedcc9f59d0e9e49fc9eac979aed63cee4c00bc30eb4e6bed54f2163b9bd5d1a4f9fa11ab846e9ad9c58be054894f9086de90041aed37e19d939a02e7f183d7ce4e9bfa997ccfc05979d013f4c14848b6a9d2a3fd8a0e9465001b38a0b51be2d5e278c08c2e287bc7840434600d4b98c016660002f38a06bde48136b8a0d386805d13885342e1081f1803918628c160934 0x3a20420f84230742117c41b69083e2f8c56d7c6320cf242d54ae98c46064c859c1093dce8ce1273633095a40c87a9d364635c680e190f6f76a416f32582246c42128419193a6e93ca3f109ce3383dcf7c1ed0708427073e307c1d084c0b7909467a8304d6e64d230241cf5c62f73e756cc469109bdef745f27bab2286e42b49ce0f7c5ce7a839d105adf07c13085eb61eba424f7c2128c5ce8c684c908c6517c20f7be2e0e8c41ce8c610846317bc22211)
(.cut 238063311595
(.cut 235609709405
(.win [0x6ff3ba5cf600a14fe,0x13f82313d600a14fe,0x40517163b800a297e,0x10afc33a9800a297e,0x893ba3f0000af96e,0xf4b87080bde,0x8e2ba0680bde,5021396680365698,0x5770a5484000af94e] 0x666c37dd1ffd17e060a6f588379969052084d64829554d4fa4006ac96b8f0e14f4d0daff2165d558d47b2d8e02420f5f3dd2e98a63fdb007702c1c834b7bf9685b6d7fbd322893d7d2ca06a20ce49aa897e2aa557a2eade91c5da83795ed0b5458f35ee42dd9a39c30b2b140a3f6cb72f164d2bf76303f54906f401051939bdb3981e5685434a3d00436941e982c34a2c92101ae4aee297609752995d0498ac4081fd8080f053f 0x6508c20e8c652739f15341ee945d2741f1abc710925cb8d6d49b26f1541ed8422b83e7373ca509ce3383dcf7c1ed03433ccbf06b512a38861094e73c31d06492b174210749ee73673746f50ad27383df1739ea12416b7c1f04c217ad85904b50794772ab9988741ce8c610846317bc1220c)
(.win [0x201a78ffab22010d21db4cfe5d083b75600a14fe,0x949b53807b69c5fc7ffb8c94921263f0000af96e,0x7c8e5d8a0578a2119714dec836890f84d414e1,0x2379e624423da402b62214ee396b698564eb01,0x2659cdba0897132d5979bf9a35dc8e04d0097a,0x26e1411d9f7670537c50445a7a1faf84cc04f9,0x193b4c783ee08a47f07041074051a0a80bde,0xde8c51210eaf8a0454a1c2c4a0dfc0b54,0x4e8a37b26726dc44217328a7dc1b570568d682,0xa6076380110ef00fa39118813685809d6,0xc202b630ab3980d66446aaebf2376ec000af94e,0x355b7345bd5508966cdabb68939cb84000af94e,0x8c6e83fe71fbbe51d03bdb84d1b91484000af94e] 0x33fc2e784f632d0a7cf1a124333d9638686543cceaf46901aef4c980418b9b28adf14ca933e61f6a74f0520bf447b7c6330d33b3d722697de40e1b8ff5ac54dbc4ea676e0592bdecec198f63c49c8700be8e5b05218c14580b0e13d38b5eb77a729620effaf1388027a708c985ad9ca5f6ef5faff164e7bcecc51ac1f58cadaded73f6b10e1ca0d28c828ce27fd10de991925b1e6e627582444d09ef4c6e61955930e2f38d1c31cfd37a847ca41673646fdf6371eefca9d8ec741c084e0a29730e76111bd16d300861a7f2d939372bbb6320434ff1321b5211fbd359f2c1a23dcdf27f475c291550e510ce67dd1f5ac9b0b33c588c75e3cbb390f052737f74f247be24dc0dd94688d3fede7a2a337ea17cf4dc986482b1b0778278d493c48804b15b690724722814769ca83494eb7b0670fc435f3da8d85c74a6e83b1825556c4f2b81fe8740dbca062fe218e2043a4a6f2f553b8f9ae4e19d6e87d12d889b5144e8c7e7e53b0f31c2568420c75323284e4a32debb1755928258b619753b71a32f2cca460c070f87f7e7b927397c38f7b0bd5b6fd82f8d1bc6f78a9e841d327f5e6a13217ed6562b0f6bbfb213af0b32a5fc37b6f0692f70776533c07dd86dbca49782554decbc3907a1ec23858d812bd59a2b329c371cedbc7d02a865d17a5cff6a7826969fdcea7a9ba78c216ad672ed6ecbbd6548ba0655ba134feb496ff6b42c36d205daec890a4637f1c02bf4eea1ca484699b02e92717c65959a9d582d9e4c7a386c7e95ecb8549a8a5e6b10790c08c7af6808b597052e96e403f2a7109a8f38053d83b51b3fe059563f9c387f840c13372dd98a9c6575308643f64e2c14ddacffd63117cd7c88292ab5b993c888e1bd34f118f15e26cb418c20f5e9610e00ed7dddac939616be1846e4364aaa3f59dc580a767f2b24594f2e04380d421f106d7548bf902d260468ad4d746e466106c0e3c43afea7a595662e4bf910fca164e08958e0d988a436ce471259087b72ca0c9552b9dc6a8563a6ffffb1fb859fd9bfadd1448afbc181eee63c01746693842a298a16a857a386bf401540bdf835a7c3b4d2aa89aff418b0613f157eed9b89732f0981c4737fcc6e34b7 0x1a9251da58baeece91a29388608777889a986a70086d9b6d83d07876973100214464accad3e40bb33eb2fa49db2952103b6ef3562195a2622a662684023cc8f4022a6c080aca61b11310d3354ccf3d3dbb9a35b1d9846bc80b11aa0888898878797802620e7f5bfcc7526d61de20504121eca4fce440cb319c0c9b8ea8292aee47e4a210a21ed1e2f2c34547d043530c0c3a54d8b3d010f55114acb6b0098159b7410f9b3a5a2ca36bf886531ecba667f1ba8003465f2d8c412cd13b870444443ccd435c12857dc8f8740dd03f90427c9821a2221a5ea9dc050331488090ece65fdebdec610932eef6f732ad48f308caad4e68cfa47d001788887997788a78014e7928c5329ce308657e38a444bc44545334c2e1aa3258a9986964bf31dba822221e261e225e4d218f))
(.cut 235915828075
(.win [0x1da840d3007600a14fe,0x128e97bda5f800a297e,0x125d6b05a5f800a297e,0xa549884eb250540cacf9e,0x19bcf2a6f84d414e1,0x21541c83604d0097a,0xf4e0d39f84cc04f9,0x235d8f8c8564eb09,0x399b110c080bde,0x346c5187480bde,0x283b103f604ac2961,0xcccbfd808568d681,0x6e38bb3809d6,18265415093139,0x1ce93a2684c8f423,0xc8413f25484000af94e,0x6d40dbd7039ee] 0x5dc4cee881c1f42ce9d30e86dd93cbd105d62a772f61be82d740d61c1ec70ae05e9993207f64df383a94b31b036663c68edcec6557603f535ab78417809e82cbb53e33b1ee095bd9e7b633e47c6ac8181eba9757f5c00135d56ee92cc4d8acdb0234e059b2c97afe1a409e00d0cbaca68dcfc269630fb4b64bbb2cb2d086fa732cc830aebe50f423fcf04eaff81fff3602c53ce5ae0d4f2577159c1edc320762fec1232aca1bc8d9c572ff4088a17a0221bf40f6fd3a6ab9c708a180a31 0x3439054191a2187b6db605ea20d8db2b63e38a5484b10424f9464f7420f6becb3c83def845d17464f843b59093e138bdf16c58f2d78211931f08460d8428a63441eb639f39da2f948334482d33939cb8bed78965c109c6546c5d07ba2d256521172e0eb468d752436c242147b6159b5cc944280885a98c1dec755b128f0310b552ba631181932096921edeed482de64b04f7cc42738ce0f73df07b45ad882d4792e8a6def2d00e090cf32fc1ad44a8e21ba52129ce7863a0c92566ac44210749ee7367374424213)
(.cut 237761911517
(.win [0x9342a7595a000a14fe,0x3c4249cbc4e8097a,0x2953776057ceb09,0xe4284f240000afb0e,0xdeab38c400bde,0x42d071b84580d681,3466291055062,3997379333011,0x8726c8f23e600af94e,7079956711231390,0x50b6f232c4f9e] 0x6ce552fb9e42b0a29a4935a907cbb0463b31739a05570107012c10b9fc2e751842e4211edbadcf37b074199a653c4578e92734c62e4d57167ad96f572c5519f28fd08e86124bda56f2588b2320b6e7568192f946e710a56583a53211717b261963a21ad96dec3e8e1618ddde8111ee9142be101cd6017c9e60916e80fcce5811e3b8a27c75c0eb61bb0704dc08fdec802276e34e17e10df5640123a3362813080d1fb8762ff92233f9c3f31822d37a4481388044b3c382543e1c18ce20c150838 0x7208a051d8e2b2395f59f62490451c51c2fc0f3efbae816481f8a281b8648e47a3727a240fbcf42fc0fc11450c201320ba68e48a49ad6556d1065903edb8f3f1c7342fc510ec882179b81e9a191d7a4880f840cae83f23acbd0df15e1072075e81999f8a872086491a903f0c0fc1045043042f851081661f69e8dc861968a87fc41045142e42f3d0bf1be00220babae69206df5997122b390411410390c4f46f44fb8f48238e18e07de7df81f7413e411431d503893aed313b0ff209648e381f7e179e7da0b49032eb0bc50d714af394001881d8238627df7a385d781e293)
(.win [0x45084aaeaae6a8b534c2fddbb595a000a14fe,0x46d0720b692f9846d860b7ad4fdc4e8097a,0x140f9af9cd7a3c2f021410b107fc580d68a,0x3328b68da85a0c47a54a1c2b48d04e404f9,0x14075eb9cda53db3010a3cac11f057ceb09,0x454992946d44a20637a68b6a0614580d681,0x32b8bb932b2ed4766f74784f1409d6,0x15e0e655f8c81a7621febb1e458c4e0f426,0xb5392b02ce79fb894c28c82ff80b93,0x11efe5826e842f4be8fc0e189e584e0f423,0x2d80356122e04577c8b7428d33025dd2039e1,0x2e47d23d1d39969af272816b84f93,0x3a3913c6443d1dd6a6dc4b48388449c4f9c,0x496d5c4f1bc25c15e0f9381bd80f93,0x104c67582f8f867e4e7c025f88384a0396c] 0x3ba395bbb25e4631feade9b45a87b353e588f24b7b7d757e12c69b7130b3cde052ad1f456d1fa2e25d63a7d99630cf43451154ef69ebab376794bd4184da271989c5e5402bdbac5700a00874d253958383416fc657562ecc7a3df959516292330de073f016f12409dc14f75604d99a4ebfce431ce73974c8e2927da9b9309d0dd045d3606d8b14f35106a718c18070bc469721a5d9f4187a5f1ea76b5aa490ff36a332c49d0b33b35cf58c9178895e2961aa1535ff71bfd952ab3a23903934dbb5e509aca00b5d0ea167eeff11f1af73dd67cf2e7d747d9ced9686840c37cad9cd31f1869b99e06432b888f9974bc903e33fd772fc1bd90375a21f031dd228b61eec145a3aa8750c3bc603d480af690f1d277ecd183323b2d4153b744e8428b126c680dc713b9d7eecff48194ec77b4c0972da8884b452645773fc05c709e150b5f1c08489c9a2c6092e3856a23eb01a40784a7297d3d65b3bfc7dfd7cee96db5587ea7525700ffae15d689023020e01792dc18a2eebe2d27db9631358d906f1e86d9840998ddc299d01cc50900336a09ffa44c196ca407a3bcc3eb03923ec7b79ed8899e5117e991d42bbb3bb5bdcaaa151c2a0272a6817803df427570d379d478856398303da9a2841e5437d597189b32a7b0e5a36cbcd8baeff316d64f961e7ce7bfbff90cfcfa1927391b5183c15edd53c2a0a70beac22fda425e0acafb60b237e07b9d1ad81f7c249ee45fca08035ca8f3778371337501ba0db8cec84eb0cb6716f6c29c2b1e15a56c8ce07d0d33d839d96d7f3bfb17488cac4281c3fbed4fda90d697368e959b2d748a91d77ea032d02f26ba749655f5667cad1cc9e49c02cfe922d5c097d8988d987c641774e135bdad96fb1e1cc35b18bd06648beb3ed27c920ad698405d934c319f907ca0602676c511f00f60de5a3620d96bee4659cfba9c0c6706c4295f3fb7f50e741b0964b96b89aa442d6aa00c8a89852993819626f3141cb10e1e3889ef24ee3f4a969cec8c612eb8 0x14ec525d0eb8f23a2df94908c1d38bdd1645d10828abc6431c14687c1980c41f28422f83a117c4137288a5635bbe7589fa4f909d23483a4f8bd8b051a69911693b7baa6d002041ab322cedd2b254dfff94716b102b905129f4c107b9d17c1f094a312e32ddc687cb2ab2c4d97e841f1941f183e0f8c1d324edfaad28631891ea78108c1f1845d07c21133d506f94f38c2e4cee928a41f183e10942308bdc7843fc96c78646b7a4a261073a0f7c5f0846520bc189606c0b7542a4aba4240e7a322c54db8c5f43da0f5742ba30a064838d9083df08c211841f113c73adf8cae04f2c5dc6bc42118420f7be117c4ba20c))))) (by decide +kernel)
theorem c129 : Covers s129 := fork s129 237791270621 (by decide +kernel) c130 c147
theorem c127 : Covers s127 := fork s127 235610225389 (by decide +kernel) c128 c129
theorem c125 : Covers s125 := fork s125 235613903581 (by decide +kernel) c126 c127
theorem c123 : Covers s123 := fork s123 235613838173 (by decide +kernel) c124 c125
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c158 : Covers s158 := Rapid.close s158 (.cut 235610225501
(.cut 237791270621
(.win [0xa4cde2502c00a14fe,0x15f56e50e6e00a297e,0xdbab9446a600a297e,0x1728b7f7b1600a297e,0x2ae66312ff1440caf96e,0x2ba8804c458097a,0x83549a8c4f0d68a,0x37b9fc8845404f9,627243649862622,0x53af9fb900bde,0x7e9a12c00bde,339035032404,0x810f06184f0d681,50103583990,0x46dd94c62d3a8f923,0x92c956f807fe] 0x11f7c53e279259d15b1087aa619990ae39e26613f8ffc6ca788b3d0658f79be261a5917a7b6a60927f32eb94072f914bd13f78ada4bbcc7aaed200b5b0244d4a4b71b12cd47e0b56be51e01241b961c3c1e4fe156ddbd32054bb1ae285c35d40cf3080cb691a8cc30a71fe045764115b685d11c63c259c0f7f0c16ae08584c0020580001b10d356011f4c91bb98a018b2c07b61979ec423499e1387f2e6d4e202659c2b3f3960e27102cd6582305c7a71f8e201b1057ae28c1307bb 0x74418e68e50e4e6c6589590a428f846535b22c6d641ef9c1917c230a3956107464f7be2f9422f38a41f17ce0d6ba537450c10941b08c2107c212112416b7c1f04c217adb4e908c6517c20f7be2e26c41b09c64f7ba716b81a209)
(.cut 237795465965
(.win [0x20ea6ff983fe00a14fe,0x7c9abc183fe00a14fe,0xcf8adc45d0000a297e,0x2abbff136c000a297e,0x2295ada71ba000a297e,0x3c3239f6bd3640caf96e,0x3a35967b0508d68a,0x25271d9a846c04f9,0x2d617d7de80bde,0x926572e18508d681,0x101d52402e35540f923,0x3cbbeaa58440f906,824621051415550] 0x58ec87e75c3b8e83ec654e5d4f4a9a28017e2a85a7ddd38c1091edbdacfc0b34c1b14bf95b596a5f70045f00cab6d2a2d34d5ab0fdddb1470fc0dd26640bb4eae7e0c736848b805b7e539d61c8cdfb45027eba7e58696aca4defca8bd9bcd239901f32f7e45303f834b53b54aebfa7b8001d2e7855918a101961049c4da109c2ce3c5136f81578f630937d8a16eae001987ae0f75e6b4693d88095636350b47a622586283b7b195441b60834159c0b4de111c37841536be2db1f58e006ffb0bd298612a5e38c160938 0x18e404210a153cebf45ae640af2207de8a57dd6dd7e491f3176904103efbd0c10c10470d28c881f7a17e17df85f861842504413492cb0bee44d3b0b610e32089f7de8218a27de8a01ecc10450bcfc4fbf03f0bd08090481c89f6218e686171f9de03e410c31410c10c2f3cfbe2188208208607e17e181f86003ea904503d04103f0bf03f0898fc82285e86081f85f7e0880c40413d2c52d471332bcf36025a20964a2695c5636a37180781103efc70390bf043048f0018c8216a581d92091f7e35c194040f3d0c0fc0f410451c21681208a07a07e08217df8a101bc9042f4103f141140f4300d43c8217df82082085f8218026294)
(.win [0x1630e2114d07803494d48c1fb023983fe00a14fe,0x43c92e4c38347a5b9ce4cf97be8183fe00a14fe,0x3cdf1354a77ff62f5ad2784523fa41e000a297e,0x17003d00fb81f2f463b1648d305a71ba000a297e,0x2b4e9917e2f326b067ef45e73e8630508d68a,0x5bcbb5a82026a8e060f8b7f9204a846c04f9,0x12955af6393e832cfd57f7aedfd7de80bde,0x4ebbd005fb8a67a6bd6325612ec0b54,0x3cc3aed4bcadfbbcc05d4dc710bc98508d681,0x3e7471d5dff55542225e523dfa9060440f923,0x29b05d01a98860f5840ed0aeafe558440f906,0x7b6d3ec1916bed645d4b935203f60468f423] 0x796c54b98062bb5a6fc88106ccddae230a26f163d08cbb1bd837176a27ad30ac8cd92e5d28e7879e8c075c924b619ad76713fbe8ab8ff8aa211aec851d8e1382a0dd77af3cbd706f4320350f16ba3e1a6270c387804ae3d4c3c14a8a1b5a68dfb17f686537ebe30789d4336335a24546eb3415c14900f0a80690f4088247aecac9a62842020a3c1e507e4a287154388772aa9fa6d4de16b534432c92c0e804b21e0aaaa8a3e503e98a5dbead89154d432c4706c189de6967ee07e7fafca3b2126fee2c3d342210de5afacf86e1abd049dc1d422640741b53c9fc2d2b39dff06049d5c9bbecfa4df1d9b1c4a3770b34e581992bda7baa5b3f9f6ef8c46cc7658aa44eca902ca4a3760534e269996a409cf0fec716d6333a86e8373c6f37eefe2df23ed3abc55ec675556b53bee6dccc9a3c0745bafbc43a39177da97e87ef8af209557db000c66ca56d9699d10262d055ef1f915073d30c6ac8f307d31c0b64d060c8094fa82179dd81d7fe82c9e0d0ae31860f6729f41763b15a64b36d88705dc412bdf2935a39b034627492e8d84912fdb17b69ad48d3bd5c42d122573b34b423715b2e3ed8346b3bd180be71918f7cb7db3d43ed5303ac8450916df9d79b6e7aabf48b5fc08960c92d3bbbceef5c3388a15050fbbacf7bd85e350988aba07f28b8561f6d090955f95d0ca51b91b6e28e60f3761e8c3e5af46013da1960dec9d2dd12e503193a58bad9acfe7878091dee9d50126cd2558126a23221d296136a3281cbc8de48856ffef181d4c2567c2f01ac09a8de6613518932c3c94fdc9ae1087d443dd9b6fb9dda525ab8a5bf547987f57ef973460ac500e70ef1ff4c0024a1c586b7fb7bee9648150c8f39dfba1ef025d4913021bc42dbe36fb8b88c6bc47d4298a29f2f1d34552c686ff66ff4229d2741331535756113de18f790064e7ea235ec7553f26e04ae35e85da49fdcba4894c284b60edb0f1c15a0448ab1373265e6e87f8bf4408c30dc3293095a0d2f6311a1e630f3a80e891a0963350f7885fa7141127958ab203b89271c9d56a78013bf31432bb4b1c15ed728385d702644c7038d4da09bcb0b297aab6ecc65eb8bac4c0eadcbb378d738c413a65d1abbe78f77fe43cc51d90310fbeab2ea688cf9adf59cc633212eb81aa910f83bf6540c96a3840bb511bcd12516652c0e1de6bce2059eddcd8e09d0f28cbd8447e10222cd6c0368f6168b2f68fd2878b05b073d36c979ab2d7b7b7c4c2f1c2d0345d6c81d2d6836fb7f2472030d7840948090e819ebc3f0938a4a4acbb1c1731f4465a45d4a7c53180795c3383b48afb33f989be88c6a32c4 0x154c32286b2e1e685d809aab04542bbc453cbc838c34991e972106322a1112021dab5d4d5f31d93bdb33add80e87e20a4489c1110eed3131172f60ceb4b807bf691bbb966b0087697977979991df69433718045276da68bfd04766ecba512c994c6e8dd0a7db78ed49f85550229dda26a9daa1f0a38e33fd400943a069212a1152cf4ef0f2d3a9ff5a38c968475d3ecd1aac0899a8989966770cac4bc340e876fe0164f7730466af94224d628dc1bd620598639072d9a978c225a21ea2a1a60ca18a)))
(.cut 235911633629
(.win [0x919298e534400a14fe,0xf3a40d446a600a297e,0x72081c646a600a297e,0xf6380f40ef600af96e,0x1988c179845c14e1,0x5c5170a7845404f9,0xbe839fb900bde,23634598955860,0xb6de8700450f424,0x5ad2a704c4f0d682,0x7ba1f807ece00ad6ae,0x7829fb0ec4342961,0x27f3185684f0d681,9375645383003134] 0x603263bcfe1cfd027d55eead30a3ea62e6299b021d42285225f1fe07d64d96475219226232efec429517f47abddd5aee9ac9ef584aa67142169ba87e99ea3769d61d9b4eade0e2b772d8bfb0ce2d89c285f98f64779cebaa220361388d4fc018d4d3220b67f0716b8180841874a6a13c6201230bd7c47eade4f53f5c14a9d96da34bc23bc5109841efed76c1c4c7a638613850aa2362c159f8207b1e10a80580155f6201035804e60e081d178e08c5d6c451eab8f4c15640c833b06fbe6593d679e499f64079e58a11b5e485057805225e28c16093c 0x1e1049136ec0fc503d03f30047881242b56c5d4b54b6bb0030a414c544b13af46b3732e0c4e2091f75f86086179f86302901044fbb0470c31baf411066d881f8a27db7e17e17e47c0ee4410befc10c3042f3d04404ad2075f71e72091f9a08a30d78103f0bf1c0ebaf451bd0d35cc81e7a181f81e8208a384195e410c3142fc103efbf0bc1206207608e189f7de8e175e00a590410c303efc2fc3040fb36b882081f82181f82085f842628e)
(.win [0x10ac62502c00a14fe,0x38c33b6e30c00a14fe,0xcdf40e534400a14fe,0x27ca11042de00a297e,0x51cb4ff7b1600a297e,0x33d254604eceb01,0x58f32b7c458097a,0x22a4593c4f0d68a,75128880126756089,0x1a8c92184eceb09,0x9b4e48af00bde,51559507430366,193235258196,0x842eacf0450f424,78643139416479362,0x7fa38df84f0d681] 0x4f57d1a27a48083a2a579e9761e36fcd2c024dfb410e94607d1ffb59cabae8ddb543664962b3cac9691abfd41ab03c8032e5715995bd8d434687dffadcb64b7ba57f91b05beaea4ab093e9fb3755edcbbb7899b3ce4c24adb03a7719a6feda5ffcd9b292a2cdf89df9bef1d4cb78d2b2799af1918f8a087e3010a0c78a8b0cb7ec2085f0c7d2c10117000dcd0025558b0624f0a2d2cb0221d8712ee01abd90381e089659c54ee301c34d38be710070db0bef080c6e61cc13073a 0x7020490ad5b1752d52daec04bc8227dd8238618dd7a08800b20a687286e49198d9759033481f85f8e075d7a28de84095208a07608608207e08220a7881e86281d7207e386080b592079e8607e07a08228e187e482186285f8207df7e178286207608e189f7de8e175e077881e7a186082086185f7df29208618a085f7e07a081f0a448217df86186286079f7d09e208207e08607e08217e100a882082086285d7df81f842028e))) (by decide +kernel)
theorem c122 : Covers s122 := fork s122 235915884269 (by decide +kernel) c123 c158
theorem c114 : Covers s114 := fork s114 235614418795 (by decide +kernel) c115 c122
theorem c112 : Covers s112 := fork s112 235882272619 (by decide +kernel) c113 c114
theorem c92 : Covers s92 := fork s92 235882272605 (by decide +kernel) c93 c112
def s168 := a s167 237791198059
def s171 := b s167 237791198059
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c168 : Covers s168 := Rapid.close s168 (.cut 238059116269
(.win [0xab59c1a7ce00a297e,0xa495cad983fc14e1,0x1e54247f048ceb01,0x714110cdc3f8097a,0x14172d7ec490d68a,0x35382168c9600af68e,0x288f4fc9848ceb09,0x2dde4bf2300bde,4634080861752286,4121543314260,0xc54428802a000af4ae,27132537345259,768487947785454,0x771d90b2454ee] 0x329506adfa91cdd2e53bf8fbda823cd94c5026b1a6f3447d3d9350adb14dd29c9522498de9a884580cfb34ae11c19b327671b8bf62b7c21d114d331c8cb8d47581d9874ff32379c569f0bb4c3094d21e1808411c711621b94373dd784c583dd4c4e08b4de1771b502b9bafe3392c3ae2e7c64995f7d5a1b13b48a0b8f1ef17d794138213e555208a5256ab3bc8f5aae9f247b8c79d84d504c626e8ec201f0950dc28907eb0e2e09900538c02610e1904872414633c6adb661825f378f08889e0c5fffd892557ca20bc6087fe700a0f79e0b7b5e341ae418f2e14c803e36212bbf2c30d3fc995d2638c1608c3 0x740321de222a261a2454f444444444c4bc3c1e1089985a8b986496d559113110eef12f2261d222226a55de1e426185)
(.win [0x7f24ed6478c00a14fe,0x79358c7dd6c00a14fe,0x4f38230d0c600a297e,0xb71ec0695be00a297e,0x19bd340183fc14e1,0x1adb8720048ceb01,0x303ac1b2ae000aeb1e,0x1cf614ffc490d68a,0x5939a9f800bde,2128838396756,0x77442b003f0f424,0xb97dc802a000af4ae,22686995691] 0x18361340e773194d6e40bd2f4ea1d5c6ce8272f61f6ddca59e5789d809fafb522b4622d420db9dea5c7056e60a82ed234ea23c9fd945201e47f89cae2abbbac186343767aeb17fcbe27030bea82f7471f7ab8feb62aa0b239ea20a346090809b580e71005b69a705b95be829078b6d0c20a663a8a9b628c9e32800c16327757250ffcf4cb7a7d6a9a985654d1768a851869fc18bd2c11ede4939094333384108aec730ddc8297f481496c0069f8e357b4a18b1e6084f320861cea020743021e8a68339e29e09f2842d00861405ac0945fc1822fd62c302a10c150841 0x2374a1de222a261a24963a21de1e2662261d80a1a1e665e225e1b2d225a6a21a22218870a226621a1e661d111a26616a2e61924aa821e26a22625dd94772261e22221e2254a22265ddda9e2664bc721e22261e261e02018a)) (by decide +kernel)
def s172 := a s171 235610225517
def s179 := b s171 235610225517
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c172 : Covers s172 := Rapid.close s172 (.cut 238059181789
(.cut 238059633515
(.win [0xa04d47ef0800a14fe,0xbeb45eb5da00a297e,0x7472aed040814e1,0x1849b51c4bceb01,0x3ac2e61c428097a,0x64e3444042404f9,0xe5ff8a800bde,0x3f61fa0d00bde,1456645606228,0x2cc82e10404f906,692746736874] 0x1158509180c242e119265a2955c15c5fdef3ce75b200e0897d21768b00ad426cd568c171d0b612029c566287405917fa80ee62588750e1d6eb573b2d2a9deaa6229ab9d66d019857ef074100d05a9456fcd6d7dfb217a9c20078a950491852fb2c716218b34b0f67d0cd6db8948bf21fa4550da6677d0d03e4387ef3b6a5b831801177e640f38873fe402c998364e6083db78f15f6a85a38c485e284d9bb102be49347845b26009cd8012ce18059a84f3e2048918109a06051878e329e6862382186e103198c27368023258d523f70c120745 0x1de249648dbb9c34a25b55ba36db2f12c8a4724d433c91d8a6b1567424914b656ed123227acba44d5c9134b1b9248c1c107)
(.win [0x1c37e3eb7000a14fe,0x30759475b200a297e,0x4ff0f203fc14e1,0x1a80980042404f9,505225814215646,77872273296350,163883518804,5510792438,0xcc6a620404f906,0xeac667841c0b1c,0x26708283fc74ec,0xaa0107842940868b01] 0x1f691544526e5f901b84cfc0e510631c21157b366d5d6162a53df57920cc706dc6ef89d0aa816a04db6b30724c80f4ff7e6035c4de8f3a758250fb7c02d618d2a86a5ac149c503f19ed0c9840a114f537ee006143fdce758ad7db4c17cd030e00b3e1bf10938de0205f7fae46191242977fdfdc349f484d5a0a49597e72d9e4f23f61856e10f1e5ba4951b5d9f7d04501b36a6080969b215e12183fdaa579d3cf2b424ad42246d06990811063e 0x3172226221dde69e19122665a66a1dddc7f22621a21e222a462221e61a2a61a5c7d2221a26625de645621de2ddda22e1c9b21e1e62629e220a822a261de22221c67216611a99deb3818189))
(.cut 235647448813
(.win [0x10551aa2e22800a14fe,0x38147c772200a297e,0x850c11eb5da00a297e,0x17f80782040814e1,0x48952905c4bceb01,0x5e8b16cc042404f9,0xf445fa0d00bde,17987090778964,0xd3844298420f424,0xee69e441b4658d681] 0x1d6310aa67a35d95b35a57d964f7fe281159437bc9ba50d5aa2a8b9fd698db6a46c0f3041f2fe81329bf1e2e703da2d7665be2d474ec9b6f7aa9aab390679338968582f7a2a5fb068cc0f4b68ebfb27dcd1cd344e3aa7657870901e21589197da1ee1adb21a8da40a6d67678eea8ca34610c8d1b8dcf22686e7a4cb63cda43b1aa2e7d03afe94cf994a77fc4a1b42622fe1b870d5160806c79624d3e0892d1940a983f0c54458a0dd6610263bd8b695eea82a4518710966106fe58426dbeb8536b8e0acd9e04d521960d15e9070318a45f7e20309ada31302e401c0f983924e282f2258f01e4630b181803070e08c160944 0x109122a262da619d555a29130f10cf1370efeac878799888788820f4446344ccbcbb40e6b22a719dfad91dc10a9131510d0d32ee14688778b77688b87dbd64544c3bc444439018216611a99deb3822189)
(.win [0x1361551eb7000a14fe,0xbeb3a4f85000a14fe,0x199253c772200a297e,0x32eafeb040814e1,0xbc38b0c4bceb01,0x27e975ac428097a,0x581c54d042404f9,0x799f8a800bde,7557545462750,1115727334228,0x693c0d8420f424,0x3ebeebb0404f906,0x188bee1954658d681,0x47ba44ec4bcab01] 0xb61fd5d085ff963e09e49390b144713d5d22d058b5326c21ebc0688796085d483295359c48fe9f489cbf37c44d396acb23e86b64afa0b24ff3e2fb29f057db79ef927c45b949e7f42f78a61b4c60da1b9d0c7d4c18311c24c75f253ed38d1b4a2e01d348fdba02913363ef315b56896c6085e3f0c9871816199a2698412d848078071f84083aff35ad004ecc75fc4406d01265f5869df5598b58585b9633d3cf02ec8067a6c90fe2128fa0376b157fb2820ab9208c6d128ec03ced0144e609c7e583c7b24a1206c2 0x2d990f0b10eef5712f588a8978687898743a43454c43bccbb1e421e26265e25de03e11538cefd6c8ee6308778b77688b87f164544c3bc44443b7a216611a99deb381a188))) (by decide +kernel)
def s180 := a s179 238059633515
def s197 := b s179 238059633515
def s181 := a s180 235911690973
def s194 := b s180 235911690973
def s182 := a s181 235643779821
def s193 := b s181 235643779821
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c182 : Covers s182 := Rapid.close s182 (.cut 235613902701
(.win [0x1bbb54502c00a14fe,0x320c1c0843814e1,0x1b42485c4eceb01,0x29874c1c458097a,0x1e743be843404f9,0xd9c0684eceb09,306738288921566,0xf2d7800b54,0xcfd8ff843854e1,927901439210,0x18b409bc4308b1a,321080474760430,0x98e7010474ee,0x4af1e58428e949] 0x142d9f27aa3391e8d4fd04a80e14c6ab2fc17effacda36ce12e5cb9091f0530a5c18834474fbc7cc80a8bdf9c10525bffa94fde6154463833382730d9890ad0b138cf3bb9b5991065476ad43c4a1ee2be085374423f8c79ac3270ff645d33c208180131c60c0fe4c361336dc9820a90c18cd7980bb2023f884ecc1062e0803f005c98c3ffce1a2650467fc6707860a5c223a6786c714155985153c7063960dd33081007811afac28422e14c1106bb 0xe22221a66a261e1c14486d5ac899aa341d7225a2222661a9c15c8a9947987758c0262121aaa925e6a224c8889977778a8809c2226221de229e0b1487988899887977e22266a5e1de2259078889888787997837722a261de22221c1c18b)
(.cut 235911632605
(.cut 238063302365
(.cut 235610233709
(.win [0x179ef504803e612e00af96e,0x205d059ee500534eb01,0xc2fc6d9808c0b54,0x19e9abd86460a0498f424,0x205c02b9731c6048054e1,0x2369b044a8b813000aab1e,0xf71694ca71c06f9,0x1f1dead28aa054ea,0xfb897c5d82420470e949,0x31061ac8148c0b74,0x11581d44885d4046c0b7a,0x2523ae35a01c06f5] 0x216559997b9c38f52a34a407875581f42a38c619bcfc192a496238feb27ac0243591df5965c687bcd0ee4f0b29b97a2f36bfd39b1ebd05f226cef2ef449f9d329826a69f0e3b706674d732e063d4fbcb382d169281a31c594fe507a8ca0349971f12833217d5fcafe4c1c5a172ddcc21157a3f5c91320d053467defcc318611712c6ae856d2a9b19d8c572a4d0309e7fdb503844985cbbac958e663ebea2ed5d29a558dae0a131369a1821076937425c91a2fb3a316028de77cfb56ff21317fa046c5ccb385cac5b3edafc95ee5da63d25d878bf7d5c6030678130fafb2a4f97ef4e1dbd06e8b51b20385a231a23ee042308e812e12a3de9bcc695e7a8aaf04c28e99552b2c1642fbd709b195040ff45b5f9edced8db344028d6fb82e8377940245a3195662db68265598b6da711008fb521dda38fcf04f40a369b9e2c7108c466d95b12d92291bf98c27113a 0x46ba76ace4924763af42d731feb492492491e9a3f1c18912bae4923b048103)
(.win [0x711cfdadc6048014e1,0xc77d1568c0b54,0x25edf6a480a0498f424,0x2a2647e51c6048054e1,6801789802252025,0xb790b4c3e612000af90e,0x2f8d4030a054ea,0x16ae64387e00470e949,0x739521d68c0b74,0x393e912fd4046c0b7a,4582483387484152] 0x6185784552b87f3c6b2f148b39082872a2450198353faa5a5963d4eb767e3488d44fbf60e8318053c21c9b8ace4d22fd914f309cb8c039e776779b46827110de6408599bf5eb6adb9e6375a092087bf2cc015e797f92e07f7da9486bab7fe34b102cdedd6934215167cab5137e73aa67157db63e27df4b23f0a5ba4d8178d4860816719f3fcf41d13d2775d4f51f7e269d9ec0dcab94a1a77553b1e0c694201e5464f02e2de9caffc6465a6b1e0b78abdeecaa9bd7b1f432cf967f774e6184aad4fa37412311ed846c1ae21fb8e356341eb7d8eb0bb3969886c357bf049bf95fe30114dc8fe0c114dc8fe74a2131466ec78e32fd80ae0c52be79e38cbf823c7197f141459b3971ea75b29ea0c200db8 0x194f44f92491d8ebd1788855913525b2d96273f0b12bae4923b03a103))
(.win [0x9c2d49faa809510a2000a14fe,0x112aaf54684c1c21455b800af96e,0x9f5cef38a1d716e32c51ceb01,0xd2fdf54195c3c0752c454097a,0x86bf370c40c508700b54,0xd525acda85e89419c0480f424,0x237b2095d6f899ed77046854e1,0x35086c63264c0982806f9,0x2b4fb316393b359fc54ea,0x13f7505b41ea1cdc5b0458e949,0x7df50d9a646610c600b74,0x1a5162f3a8b5016efc4540b7a,0x33c293c3d8c6ee207c51cab01] 0x167e443c8ef83b2eca42886e512a06b13af830ad51aa995ccd03ee66766751f5cb57f5d088d7e14441c94776b85b43ed12034458f3ec992465911675a007999b761bb526f3f19b75eebab55a150181d1d9eeea3fa18f9206664e45129ee93dadef8a546b24a9ada68bbf335ac2cc529b8150a972b38fef0c256a354b9a4949725a066bd4e0d07230bf8ea34d849969828886a28fe017348ee806aa868ec350f0176bc3e4e5f886ccbb48a2f1bafa467cc8872c688007a24fbe6216ab66816c4aaf2ffe001bf82a78f255a911eb50f2430d1c1ad92ba581c39e49e941e8a1db4ca2ae2a890373f4029153e7663d7bba725977ed93ac8d8b84773d669bcc6c0f0ed4cef3f3c9d2e6eebcaa22d588b982298284f67d604f0f62fd326e65cd071679f42029cdeb1ed9f05097856e49b9c3688292a8c98cfbe97e346c8215ad2b451f0d10c28dabedf2fe29cf9b0098eb65475d6a98a9f7b71f3b0d0b1851b81984636d1f72e26b5993651f7316fa1576221387b49f646970cf330aa10c3467fc331e2eddf8b7673621e5d43fc287d6592beb598dc930b9ef4f4ee841d6ed722114f676a030bd5ebcb1729fcf1e57bc2b297e50ac2f3c37348766403f2749c36453e6e8d6aa716badedae3075a69e036ed11e4021f2464bdeda4e41baf119193a7bfe2885071ece2a8fba6f41290e03a10932e280dc649f505dd4e8833039a46344e9f64d22d25cbcab32ca006d5c9c29d5ef7618e169b8d06c9e5a0876ba1c6fdeb15608c3c1c42 0x39bf54c2503ac44545443bc3c3bb8ec70d44433cd22225de25e21e59af9c072fa32a111132d0cf0f5009801114c324b48c6b876876a5895d951354c0d4c44bcbc44443cc032428022c976d2255ea1e61e65c72186))
(.cut 237757717357
(.win [0x1aabc53d046814e1,0x8295018c51ceb01,0xa131bcc454097a,0x7a2c3010520d68a,0x27415b50046404f9,0x92e13400b54,0x5d9cc950480f424,0x260ba33a046854e1,0x2add5b455b800af90e,6881675072746,0x198e28c10458e949,4636169210740,0x7f317e1b5126e58a9bbcd490710d98f0d681,0x1c152ea0480f404,0xac27282c51cab01] 0x229dc9cd6a3abdb38393183081f02dd1a1b43d7349870fbd700f787411bda15c772f2f09258d17ae706a4723504d085cb325db17a214218781fdb4a828cc3d9f1b055cb72d6d2d81cffa722280791132d04e10b31875d4804a2748fb1a7afb82cf2e3b0466b61c82a9b8787de203a7b69dfe3db5850b176361c31f22d70b0ef62800c00385cd15e7c110f9cd17f9d8082bcd0740ed022756542acf78192e18390e715d0e70b54609339628e12e1165b60030de886916d0bf5e20c150838 0xc8c41ac649f48c64c9c452442ae72e70c51cc5c94de42309c9ce73df283c11841ce6d20f8ca128384d242136cdf1c468f4a98e2422f8bdf18c20e8c017a41854b7099e5d59554d2418d5be8e956128485d841f28b9ef8be12748a3e41d56ca908c6525b09ea422e842108c60e93c40242518b1f183ded8526e241f383e3083e1174609c42508c1ef8421083c1e20e)
(.win [0x50a1f7e94fabcc33fa00a297e,0x66b39e13fc5cc133fa00a297e,0xf0f808814d8e3da046814e1,0x6d5c7824c82ebe00b54,0xed6da0c532fcf460480f424,0x1e9a17215abd8409046854e1,0x1049c4646045579cc51ceb01,0xe6a087da428e3455ac00af90e,0x3589aa8d98b08ec54ea,0x17d339bc83be61806f9,0x1f6b1677c8ef80248458e949,0xc3ca16c7e36f0108480f008,0x80d2754ccfd3b007f8,0xc721756a7cf01c8458e909] 0x2aff446d6c0aaf9c53683819c0481945afa81d734fd1fdba9a587806f24fd6a70bfec212c21092ac9b37b205c8038eb1d3ee23c13878d671cfcf1930ef63fd21a4c6baec2787d81fb7073a6501bb09080c77bab9c1dc595d2ba5e3c6b84fe2d923bb18b173b8cc8283e93f2b8066b30872dd9d5e36b8ab529594a40b489a7dd7016d46a5d9d9c6f6d5558f6836969225bc1b6c66ba4470424e5b26e82179d202d8a3cb95a720142bcac510f25dfda5a542bb8540c52c1ad881eb295e4b503988208642dc3fefed451eba2b27add8b4355cbce72d216f06735f02a95ea2163d2d5208e4ac15a3a199373c62c64cf04a207e1caf8e4a1a4020212e3131a1e7aef59a5c08a5c81e9a8c54a8ae96d1b0b75e057a231e58cf3f2f1baa2befe7d71477ef8ada29ce5a885eef7d28fe0b7248c7ce20e3c3c2a75db4c57f278e77ab03a1e64685f9dd78fbeed6918425da41c815091c71d6a98e1b9e5a8bd1619dd060dab50346b3c0c1a34d378af39aaed172592c9e80c44ad71e531dc168421ad4195906f7b8542026304ddc0d73fb34e2833f615c6b025ee48666b1dded3cc073a9a620a618611f25d957db72009e5aa30ddd635a59bbd3eb749628ebd1983d8fecf18c307a6d38382399efa9e628f04c30b10703f06287a4af7debe9862c17e71fd128996acc3417c3 0x3122d5f70212a72cba3acd8b7c29256f11c76c7656e9d03cb7abe591d72c924901da01df2ba91297a3b1dac62104)))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c193 : Covers s193 := Rapid.close s193 (.win [0x3a4cd51d5200a14fe,0x995ce8eb5200a14fe,0x71c1aa03d400a297e,0x5226ca03d400a297e,0x487a2e20440097a,0x20731d404d8d68a,0x8c8515041c04f9,0xeb14640b54,0x16a926d0438f424,0x4e1bf55042054e1,0x1f4f715041c06f9,0x91aa93d3b600af90e,313361716458,0x50b933804d4eb03] 0x72598671d44a744ee5dee6a5f79666f3f6f55a227c4ff8c7a5783f6c62b22b2c579e8b705ebe3cf46dcd158db3bf479aba966e59c0bc146ef72a879592940f104e6e34bb98e7e810181ea2ae2fc8b5fe45542201fa4dc39b1f782bf5902978e478d54807304d1c51b6f54d9fc01637141d5cd0c03189bac3068b1ab269f9137f80067e882abc0066c3b24adc70ddb100d8ca1e773823fc90d4f08508c302f558f1946003a1800a2e00b2380031e392e1841d2629eef8e569e388f1861a1e08c130740 0x1e191f8ec8e5567b923add923d50412a91bb24b03a91d8ee723937b12dd5c6e4a8a812a75b75d94bc934a9cce3b6c89259238ed728c11c92d924701a109) (by decide +kernel)
theorem c181 : Covers s181 := fork s181 235643779821 (by decide +kernel) c182 c193
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c194 : Covers s194 := Rapid.close s194 (.cut 235882338141
(.win [0x5ca0e8eb5200a14fe,0x17f93d16d200a14fe,0x6f1d01585400a297e,74579414219756769,76086668579629825,0x63c1620440097a,0xd7020ab80bde,105182923604,92392430304293924,0xa64415042054e1,63850960106,93568895834,0x623818402b5e] 0x7a8aae5cbc302da9a4ef9173248686d09871f9452a08348105dddbfdffce220a3bb3570fd51f405b04a8c3ac040bc46391a6dc66033111d5e484e4719044d54238c2f5244b5401c3c443163c3c370e77fbaa9bd08f365ffdfa522fd350e283b6bf166fd4edce39dcb16ea47440b62064c628d8032308cde8930ce04e6e98e58c1fb04136b1624e08bbc21e78040b0000ec05fc41d9800add810db9890a2f991af30147b363e6204bd60c24be1cc1005c0 0x221222e1c9ef658c0225e5a219e5e2817221e6de55e225adc2226221de229e3f62266a5e1de22589222a259e29e1e67412226221e1e65e11a22a261de22221cd521e222662221e018189)
(.win [0x86f608eb5200a14fe,0xfb265d16d200a14fe,0xf5c8d7c15400a297e,0x376132c04d4eb01,0x198b5620440097a,0x30f179404d8d68a,0x3772815041c04f9,86353027691506441,565159600327646,0xa3028ff80bde,0x269e2b80438f424,0x28b2695042054e1,350221260010,0xd70474e874ee,0x24cee6204102b52,0x38fd22c04102b5c] 0xb9391bd75b161ab462e18d95a41428b8600aa0a01d4d509afa2198599a2bd58d93b4810b7eda96514532b3d410ca26c4e5f72a995503a754df033b017d3a7b3d967328d8ba2e52a04222487c2115d50dc337aac6eadc6dc95954ac344c3f83787514f75ca684d35aea8cc6a391c12294a543a0aa6372e8488e84933041ffac082beacdc7dcbc9a0638c8033430e282bd4981698fd75c6bb883e8c827fe0048b2012782204d809ffb02b838e0c5360c0bb442278c1ca361c51f59b0b1d614c1206c1 0xc8c88a87998787690f921222e1c9ef65823488988978879784f021e61e69e21e23994899a978778896ac72226221e1e65e01c186)) (by decide +kernel)
theorem c180 : Covers s180 := fork s180 235911690973 (by decide +kernel) c181 c194
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c197 : Covers s197 := Rapid.close s197 (.cut 235610233709
(.cut 235610232685
(.win [0x2288d7c15400a297e,0xf7cb95041814e1,0x6f8c5404d8d68a,0x17216d5041c04f9,88768654737730313,0xd0b679380bde,458180936600542,0x1cd43ed0438f424,0x9a4d5041c06f9,0x1ffd6cdbb600af90e,0x1eb4d1204340b1c,8448999605668700,0xfb0112043e40868b01,0x427d9f0410f805,43662951057406] 0x2ba2eb1c65b998808211cd59758c35702166e86ea8da7620744f80808201128349619f603ac48012c2524368cbd3a7d1a00756474cd56b992a49cbed930b2a93d166b8f19541abb0aa9d1daf8fea1e9ccce87eb952aee22828ff66d6166970ee7f4893675242a941ed650c3d8be3aecac13998fa0a1585911c1900208614fe60008df976ad922fb96026f664be6010c6011b61020e00f6e11cde51446101c7f8d05797c440e1946e40c6628cfe0076e0812e191de401f3f9342582047be1cc120643 0x4290d7112d5734cc0d48aa6797658b6a98444cd4bc3bc44b061216611a99deb381a184)
(.win [0x668a84bea91aba7c15400a297e,0x115161534c1d9d1585400a297e,0xf635af6b5ded955041814e1,0x14175df72dab53620440097a,0x568487c0cb7afad5041c04f9,0x1ad587b378adb61f04d4eb09,0x11aa81051ff8421780bde,0xb881b4b00e0bc640b54,0xb3c82fef8ef8e6d0438f424,0x68ee14b1f45da93d3c200af4ae,0x21fcf2113b25629204340b5c,0xddb6b9e09c17a6d041874ec,0x43936239ee65d912043e40868b01,0x771453c229d0a9204d4eb01,0x9899b65046385dac03400a8b1e,0x352a6b7c106d67e6bb400a8b1e,0x7219116dbbe4bac06f5,0x395ea549cc3d7d1f0414f805,0x36ee207d3686412b407fe,0x1db6bb386316427d407fe] 0x42116218968fe3ded7903b2aa9a3322399a11a44e9ae1a40fae4a8ba364f4865c8bcb6d6aa85e0cdafcd928b73265d2f306a3d002994be6acd3825651c26a375d06aa05aa2bc0e359bbddd48f3c5bf489afd8a0d15325e097c3456c54e5f641f89f766b0f6df049ba56aca5f721914fd9dc34968c1f30c79a54aeff3c4bff57294646f0ac27dfbd6c17bb363bcf32711343b1748fae285411368e1cbe754bfc25405949cfa2f7ebf89e910f8e339069f97bac7cd5a434ee56a500160d050034b80b1d79162dc6658b2b76b313818f5bed3c834ce4dc9f58f14a4159f3ba22ef894f94299920ad9e1d0dbcac809594b4cc2d7250d9396fa8b1f030f6f4526a31e33dc3c0b1f907fae45a643b6ee41f7c45f1b0d173d7e93274b3dd48501483556fe3802cf3b4cdd95af04089ab1cc254497b54189ed79081fe240bef24c368991e0a3181daf5e85bc4827c9bb49b80f872388f60d2db8f066c3f1aca816ae0400bfd4e9a265c50236b163f7a37852ee236c70b567040604007df90b4f1b4dbaeba62e68e1840c6138c60cfc0013de68e437399c1d0ef0034ec1af9200d10d371664f1e3f9dea614c93e3069b398362a07db0e371939 0x162eb8618328435c3d4c444348871eb99a5ec22a99e5d962da80661882a6621157934a94b28a97ea44942ac08877979687899393b3d72f0ea444444d44c3c3ec1707ae2d5822a261de22221c62186))
(.win [0xa8573d89175b200a297e,0x1b950a45040014e1,0x40d65dc26ec4c0d68a,0x307df1af1703fc04f9,0x118d28622b784bceb09,0x3dd9c5ef8d300bde,0x24fc7744100b54,0x421a8b9f2b8420f424,0x83e91cbdeb040054e1,0x8df2df821d03fc06f9,0xf9891937eb441c0b1c,0x7872c3f917441c0b5c,0xce41a914735d08074e1,0xcb3ca99835840074ec,0x39a668e7c2442940868b01,0x467fe0d17a44bceb01,0x7564cef0c180bfe,0x1d6f574f8d300bfe,0x983e8075007f8,0xcbd843c16f8420f008,0xdffe1f47d887c00af80e] 0x11ca6eaa0644b32666122941e78c768db32109695db37de96f0e2cc69a1d9e5801fb9a9400abf6ade47551f2a3df5d23ccd7e9ef81794165cac277eb639c0e7983263ba604b93dc02104308281287d20047c6fdb9555deb59d954a4dcbcf227f30110b445d8f1ef46a135dd70254fa3989fc42fdb0c4c8b979c068e34d64475b0a29c15fe52b12c9888dc42e6b1a9ec6bc624c8cd57076a0415d6d40ff94cb4c895a570090da726cf13be941ad86be72a0b8449194440f021721ff42670ced0816413a777c75165c3cfa5e7b610ce6e45722343ef9820d8214c10ab6cd16646218045bd6c02b81a1b960414ef8d991635f0318110e8f321910715d09ea713acb2f180863ebcf12275965ee0c200db8 0xb30c34d2492e9638c36101)) (by decide +kernel)
theorem c179 : Covers s179 := fork s179 238059633515 (by decide +kernel) c180 c197
theorem c171 : Covers s171 := fork s171 235610225517 (by decide +kernel) c172 c179
theorem c167 : Covers s167 := fork s167 237791198059 (by decide +kernel) c168 c171
theorem c91 : Covers s91 := fork s91 238026143581 (by decide +kernel) c92 c167
theorem c85 : Covers s85 := fork s85 235609643741 (by decide +kernel) c86 c91
theorem c83 : Covers s83 := fork s83 237757643499 (by decide +kernel) c84 c85
theorem c81 : Covers s81 := fork s81 237790673643 (by decide +kernel) c82 c83
theorem c63 : Covers s63 := fork s63 235613902685 (by decide +kernel) c64 c81
def s203 := a s202 235882338141
def s350 := b s202 235882338141
def s204 := a s203 238059707117
def s349 := b s203 238059707117
def s205 := a s204 235882272619
def s206 := b s204 235882272619
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c205 : Covers s205 := Rapid.close s205 (.win [0x97e225264de030b21400a14fe,0x144fe26d6320bb21400a14fe,0xdfe6aa1c21de8c4297e,0x1411e136292168c4297e,0xff77d9af5f3f5010297e,0x1f26ef529cc0127d08b40cacf9e,0xdd94e1844bf22108b40cacf9e,0x370aaa907bcbe9a72000aeb1e,0x2d4e21f97e74fd2a000aeb1e,0x115397a73fcf00b89a00af42e,0x72568758b9542769a00af42e,0x8dc3e79e0902d0182b5e,0x247ee709a64fc7c40c704d698] 0x379e42766091f8bd8b7559981eaa52fc3204863f3f5af688d006d03cf2f7e2de4265b966a250f80173815df496aa9b5b653d5fe11c5c4c3711e87cbc419d07518f6b953f9ca6fd44f5293f9e5226e0e8010d72337144562cefc5a9cac4fec1eb16bd476e5a75bb0ae3bc9f5cc5ed48199f50de4e2be677ac622e6792b77071fdc7793bc513952077a83df09474f8807af6e10a3f97db21e89ca731f516707ad4c2cea696e474bacfdc17cc5033f455b1b79539bd8ef8e3cc27da820e31d604bac6fb60e47dc02d7378c60f4b199ec7fea9e32314b7e636471f16db4eb53d24e5cd818566d6ba417d4805f8a6d768705cd44e32e5acb2f42e91cbb41395d56ea26f9658c7468f18f383904470b7a41455ec15cd55c04084fd2a72f425310565ce71538a254127acc4fb005721ef7b1b803438d0a61bf883439fcefa4f823b2e423a19fb608144393a6ecc995a28b7c003c10061fa538fbc70618fcdaa95d03c34c889dc5cc31f920cac91c4026e93cd5bd1e3403b70481beed813b3e33a380f0e2728190393f942b6d9727d3900f04f7b7bcb8ff05834ab5a5e6f8c0dcbe7ec00836783bd1a6e836c202160fb5d808ff051457bf3ee654c082fe273b090be259d44610e00608c311643 0x77acba67b90b6ede6856081) (by decide +kernel)
def s207 := a s206 235614427997
def s334 := b s206 235614427997
def s208 := a s207 235643714285
def s225 := b s207 235643714285
def s209 := a s208 235613903725
def s218 := b s208 235613903725
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c209 : Covers s209 := Rapid.close s209 (.cut 235912158043
(.cut 237757709037
(.win [0x4722f3aa414fe,0xc7a25912800a297e,0x1710fe20410097a,280575083769,0x12c7c3691a800af42e,0x7092be91a800af42e,0x666651a0404d4aa,0x294e2ea03fc2961,128557517783,0x5be8c5a03f8f027,420795648978,736052340853758,983226371294910,0xfa7d520846be,0xa940714046be] 0x12d0afd32a4315052ccebf79829c8028ed96d79e7b263b3861fa96d1a98bd2ebbaa9561658cde8893d7eb7d78a4c52bf0c04a812f30e9b4bd8f09ef7fd71877008d49672998e94d26c95e9e6bed7745af7492007145b1c686d9279d372b72941f3d4a0081b1ee4802646d280dace00239527825b7d354a8b0df79147ee77bb83bad00c5c00530de66dc39befb95b581b5edb732526b0f36791fdebb884a583bef3c82b55e5093029731030158c8130739 0x2122269a665a629a03b10d0cb319370d55c089769998977884d2444354ccd3343a0821961e22621e6974112f2ef332ed30cf48667787899b9a2fc43ccc43c3ccc3b5e21a22222a25e5c1a189)
(.cut 235610233581
(.win [0x6de35e00cb17d014e1,0xb9d7efcd0ec8738d1e00af42e,0x10d421f593321824a8e00af42e,0x28ad1eafaaef141441cd4aa,0x2ee03c057d010e102b5e,0x49f01b0a53c50b7c4142961,0x338edc748fe49c0bd7,0x569e6228c57e954410f027,0x36d33d615fa440d4a1,0x3ae676aa0368c8eb41,0xe009b326cf87c0bd2,0x12dcfd9ccdb32f6c80bfe,0x4cba96c4dd730d180bfe,0x814171d5796f4446b9,0xdd69367552834d8fe00ab94e,0xc54bc2f5c1f95103e00af46e,0x672903b7c6ed90103e00af46e,0x1bf01ec943f63c46b5,0x2155253fe18bb6343fcf845,0x67bb6c4c59b0c06b5,0x1118774fec3d8ab41] 0x57b86141db57b2feab9876c59e36b0cc7a070dca16513237951f2ca92034f5863c2887c03b7bb21fd6e8aeb9028a0b29457c6d1c998566bad984b7c0edf6e81f5775c3b0d111abe75c41f50860ab5088477c939527589b2d0347d3190811b39373fdbec7fb5aa988dea0393bb2a3f576faa6df065bd847cb5f278933bc76709e95666ebe42e17eb4ccef1f21d480b48c88a9c0867c3d95a5d68be04bc563ea7287bd9b4eed98a69f377916c84afcbe10305ae4d1a1585ec06e03b24864feaefbdaba9151826b64c48241accd989e7711c651fddb3865e43f1f7ec93d2371f0f5e95c432228531938f34df62e8eb3b60c6724f1d7a1b34e3712bd0de23e6e67a1e28b54b961bbf3e9ff18cf495c7db97bd5c8602918525fa7c28110f8c80005ecfe3af61460bbcab402e19964ea5fc029836554665e660c40383602e502fec1447a43dda04c558e0155c2237845c9360f32bd0694563ffa85430ccc9a7fdc0998e00530dde4b813370a890748a331734 0x34b629fc72412b56d95b905a101)
(.win [0x1d9e2c1768ce014e1,0x5fda60edce8224a8e00af42e,0x5d424bc1815c0bda,0x4e357a29b9da4441cd4aa,0x9b04c43b7ad90c4142961,0x7c7d4c47570c0bd7,0x7bcddf1aef53c00fde,0x13dd09a924b98d4a1,0x1a6e9335e5d8eb41,0xd20ead2b0ff40bd2,0x1bda2ad896776c80bfe,0x148b4743f9db446b9,0xbe1a4fb40080103e00af46e,0xee44b1fa3aad887c00af84e,0x5011ba7e45440b5a,0x47f93269812854a1,0x3e7a2658eae8f440ca949,0x417e2cad85db3840ce949] 0x3398e9a1814e21fe14738e2ea2c17bfb924a5f61ed2a18198382ead215921e3c272b6da6eb63f627a900076f48da4789e66b43a28c46af3d43d7581752a473f1f22cb94903130fdd902f7135e9eda78a2562232120c7fdd9fdeeb266e56aca0cc88f1f8ce0ca8f992ec73ed303754568105447503b7462109d1e95cfc715d95a21b50a0a26d4e36cf17a75d5d2fc6a65100fd45caf5eeaa57383996e27e95ccb55592d30dbc03cce388f680f0599e0be602391751cbec3a18597822497091f05223f1fba1df2212433754d088d8dde8e39bacee9d82b7db86ce5641fd42f0f1d84b5f0591156602754b36114c33133d7b800984ff7c7c415c1204ce3837202b0427edbfe0cd3000bbfe92ca9818f9a671322b57639a40fa8f2955e008d6cec80b8c176351c0c612fb7381f32640d297044159b4c8c8bf486ce0424cebbef7b68fc9f1405ed182bbc3993a42efcf51946207d500a0f98432b01ba866127e2377e381408252f0b7dbbca2c13bb 0xd9786c2df12b56d95b904e101)))
(.cut 235614427869
(.win [419941411198206,0x2194d3691a800af42e,0x9ee5df756800af42e,131257600986,0x27568520404d4aa,604244020183,0x79ca203e8f027,263535723705,897924203769,424753763489,40816667457,555799808978,0x1c0359a03e8f067,0x906f52080f9e] 0x36a436d77a6323cc7c5ab207266f9b5bba74b36cbde4aed6ea760821492c48b237916242204d04c9a81610ed574d22b8bb3260a8509b0b2fb9d5a501a26e61d3cf5d4c111155cb83039e4bdb13c18c75de013f4f2a84eb329cfbbc47b53965ebd8dfc39f8c0dd2d6da2fc3e267bc7833ee9af0c316a99f59db920899ef940179cadfc20106005f75023fa00ba4e29913000c99c9f1c212e7a0540bb651ec0070930ca130736 0x1f095e66c91cd5ae492592c6ab12a24b5ab2472b739245adb928c47889cd1377580e6491d935b2a01a2495b92596305924d5b51ccd15096b72aaa3c24448dd92d6eb019266a4ae2b282c114924d2bac1c10c)
(.win [364965829809406,303121643083006,0x8a45da0410097a,0x22f49df756800af42e,0xdc0267756800af42e,0xc37e4a03fc2961,97100237783,1879653483769,789107968978,0x2ed920a03f0f402,0x4c1194821800af46e,318609821587] 0xe9057051b95f26e27f08aed1b0df6bbb3e297fe18de88dd6865aff6eaf06cafb248197ab9e91f8e6756d30d83dd17ec3fb4d893b57ac525bbea2df57cb42cbd4ebed8705c17a8d279388433d1ea8e7132d014c6dc7f575e6ff39a32649dc6d79f60adf837c8f6249582d01100efbbfe2c9c5798013f41f7b00260cc1065b18003cc5bcb082bb7c10dc7a1a94c045231832a8c927cb880f6ec0dcf71419bee21df68573d651a328d1ee271e718261c001a34959ace0aa5f14488c00858f1ca1307bf 0x3625799b247307d924964b1aac2f092d6ac91cb3ea4916b6e4a3036227344ddd639d12d6e5554781c106))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c218 : Covers s218 := Rapid.close s218 (.cut 235614427869
(.cut 235610233565
(.win [0x1d43dba52080ffe,0xdd6eeb01dc14fe,0x2f83bba521456fe,0x132d4e83570404d4aa,0x7aa4afb8a03fc2961,0x63ba37cb484a8d681,0x742635ec14a1,0x299708b01dc14be,832996639247351,0x774f34faf03e8f067,0x6dc4fa52080f9e,0x1de56c6ef7114ee8f865] 0x71ed665cbbe181d7ce0df6affac50b0ea051e17e4d16963c58686340e8a0afc1ecf0078c758a4bd5ade05869d444e70d19aa8e57db377a4e193eedd4b922d486490d3e19beb25083379a5456e82d62115c0f2e91506861907fbcc2024703d211d1ab921224b3c0d66542b4cbc050f5dc80bb66bff321280160a773aa00490340c707eb139f84f55521d5aafca897d1bcebdd8228b5b4220834278a161a50f9270332da4a510c400875d6edd3714bc441114874d396a8cf88e9e295cf9ac5a9d363eae5aa0ba8c5bfb79eced60b507966160dd43cbd53f1b4ba10d4fee99182e5007ca2c93064bcedc61ba7ff821d4a83002bcb3ea0eda1e2e6cc1c0bbb 0)
(.cut 235915827931
(.win [6554876125910270,0x33d5f4e51c41cd4aa,21702911462359,29954552108193,35482883855585,81425029190817,5986739874625,0xf94528070814be,83511394175991,0x495dd109e4404f068,62647195929495] 0x16dffe07a5df82b3f19a66398241b33e193c10a2d6b8b2198571176eef0dd199dcaa555d977a9523ff92a267f48cd6dd0b6f07f0b0e2721fbdf598bfff3596f7792031a0871ab4df019be2683b34c0dcf23f09c0ff2f2b7050be1c519799db8353ea7d60c4e9c58863ccba144b9eae0bb0b8c2f50c6d330df5dcba000e52adfc3efec960b948a1aa35839b93222998804b45ae0da9cce7089c523b9466c180052dc7e0d19b06080c69ed83586d79c0dd580eeccabbfa009aafa0b9986802b36670c1a0a31 0x1e55a12d6e69323028101)
(.win [0x9628144a8200af42e,0x66372c9c41cd4aa,885078100951,395574772921,729674159265,43852557121,49146498039,58852641786,297334474648,0x7482bab4404f068,0x57eb4e47e00af86e,26018862241,78199874393790,7033367361] 0x14420b7a622759a9de08e488727592ebf1784e8dab3f165ee886e9fd43844cf2e6c40f520f37fdd73eda1105f3ca858ea9f2b0a3cca41290f528d2ee0be699e7cd32065ca4817e1d305370e9d56d4c9376bcc25d199c2c56ff1c26274366dc5aaa795c495dfef15e410ff7553d54ee42b8c50ec413af9df380381339cfa5da31f40f6a02ac7010f5b836e7003f3abc7d7cb887bcba2bc24f3fcd08dff3044e5b6a2b9d00cfc1539a9e3d90813073a 0xa221184a0e7ca106c638b842317be128424e6c030083e2f8c60f8ca50702c908ce8d7ba2e6adf4075214ace107c1cd7a9e04042307ce523c9ef8340f4841f183e31841d17843108c5ef845d1741f200a2118ba127c9f08b6210441d0842109422f8bc1c20a)))
(.win [0xdd2bb97414fe,0x4da5c9744600af42e,0xc8c52c3ecd4aa,6058637710644865,71829818359,0x681a35c3e0f007,0x675ac8247400af06e,0x4e3cac24400af06e] 0x5bfce7671038bc672a0910a1f72a5ab1d9b9205f2007f9bd683ec140a9483050704fb8c3bd812212f132848365b199c7ce5354ffe73982504a1cf6857664ecd375f7273c7aeab193610745dfbdd2ac0e6bdd8cb0a79e6a11bc46ef1630fa1643697b9ffe8c224eb14d80367c5ef981ae7685ac8d73520dec2b721a7ec1a3bbc12ab487cfe1069808110632 0)) (by decide +kernel)
theorem c208 : Covers s208 := fork s208 235613903725 (by decide +kernel) c209 c218
def s226 := a s225 235643190125
def s231 := b s225 235643190125
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c226 : Covers s226 := Rapid.close s226 (.cut 235614362477
(.cut 235613903725
(.win [0x5e6f0bc014fe,0x12a0b019f4800a297e,0xeea899f4800a297e,0xa1539d912800a297e,0xc4709304a8d68a,2055263749369,0x31053691a800af42e,2130026957783,0x1b2db6383f0ef03,0x9e1207203e8f402] 0x1530acc4b06a40fd4b18033d71256e1cc3156a14455b4b674697a0c78ba03ce4ec67c0d214073797ea84bf582eaa40c3e0b66ddb57ae23e477a46407ae5382426098594daabb0a513c4d35d26f1ade812fb937fb78d56ef3b0265b56be05f533dece9a2b87755747a92480c4773841197a6706427f89fdebef329c985870c74cdeabf0d5bf6e3a10da523ba43b625f9b0c8b12b9635a2714def8c141c1328601f8f24243e68528b04270fe0c0b9cc2812bf8725bc60300187343c30251b9b0bf5f0270d841022f7e71394445c305f5b874c2cb03bf48c1306c5 0x1cd22266221de225e077c4444cbb5bd4b348f4888799879898703610d16cd16f8d2e18a22265e21de25e41e185)
(.win [0xd2f0bc014fe,0x3b2290c136e40caf96e,43306191865,34262223866,0xca28ee03ecf007] 0x2967a80ecbe624fa5fab57243a9531ec40e2fc964dcec35a63dfa1a86198024674ca48d96d36114a4b3ecb7ea79954703b4c888ca5b024f3048fb6a1ce9ede3c6e6b172aafb2b4ed475e157769194c95d9c6b61ff8bdc9a902fbca964df5515103929c30f41fa77363f36981f608b06493c6009fe082b618d7e61c36087ee0863658c1e08736085c641246183560985e09cb6081ffa801650d3e6093e011ce418be3882651bae00c100640 0x8b248ed8ecb19192457551c7414102))
(.win [0x1e7186db8b8014fe,0x210708f906a7ce00a297e,0xde6c99d92bc3d4097a,0x4429cf123004f9,0x401a56db0cc25200af42e,0x283cc1023fc25200af42e,0x31ca00e59c0bd7,0x95b82f2550700fde,0xff6110d87900fde,0x5a4fc4956303d8ef03,0x327c66873e83d8ef09] 0xadc97b3354db4ac169be149feae2ecb7b72f10f29da97e09c356cadec789d2355c8516219e1d4d40cd61e70aa8fe9f3c9aecbc6dd3165a5ac01492aeeecac6606cc5bdee6872d7d420f4e5bafa06d536bb11b277a2e7c872641843527d1d6e6b3b9597a4c001f805a2fe0769673e36c6503690d11462852728a03e51d948d4604ab6aa4e88e33b6ff26b362cbdd7ae3f1d9ecd9af4468610c827ea3a26f7bcf0a75a26c58099ae1409e6439472a1f9d8f298f3449f9f627eac436bc25cb5f7b23db9742bac457415668cb15602d21834f66405dd0508c77b80cc261b04893874f68b64b6b5041ae5eaeb83388c571841bbe9cb944d55a4d9e129b35d5c584b627d460546a94ae11a62a05e401786ae670a4324ae7287028aa7041ed505b08243338b242ae878ff8d0bbc84334382338f5661cc210e40 0)) (by decide +kernel)
def s232 := a s231 235878078317
def s247 := b s231 235878078317
def s233 := a s232 235610225517
def s240 := b s232 235610225517
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c233 : Covers s233 := Rapid.close s233 (.cut 235610233581
(.cut 237790738285
(.win [0x432404e18cb7b9f513f54e1240caf96e,0x21b2f184c0c43950c10097a,0x55cb62c86c0b6242e4ff3c400af42e,0x5050f16f7d7465932e3d3c400af42e,0xe76a48fa137a13a3efc2961,0x21d0655c34adb821093041cd681,0x1ac48ac0423afa250e80bd7,0xd71cd194c3eccfa2e7a0428f027,0x2be5aa44f9dd6875d013041cde81,0x25bcfe6ed2ba7e34a6c04f6,0x1929aeee92da0508823cf407be,0x1d7be7c8e461f71922555407be,0x161451aa02aee2c316555407be,0x2621f88791b3fe1bc65c9ae75ac0266c7a9d40def16e] 0xe0a1874e1aaebcd3d9d2f7012ed281f0e86a1c013ae0c5a7f84f17d6f89f76f5850304d25a236d6327c7076feb4446b20cdb55a086d26708ff45502f92888260142d1ad658ff3569d171d208b7c8d3e4b82c472ef2d9e7f0fa2374b1fa13c2307cc86180fec9d620886e19594575c6f95cef7d3dc75a8aacf7215dbdf6896a93fa3a84919b69fbac0134d8fd2e32f6d4539310b51cdbd364d5c2f9864ce109b3a6f2cc8726216a2698b849f0214561a03811717d3d42705daa24329cf15d6a51326ee5db5e2dcf7c2e9ab9898cc0d669e50fae363a4c5774058ef88ce39f8c2b138ee808d0fb3f1025c2a2404e7117c4bad59f6424663f9ca4537b28c7ab2e06c6c389c3f0dd83dde12b8c42ab9e92473f8265a7b5de83cd62f2f954e5eeb00fe4aed6452ded233b68ec65673d9e668bafe91d5b81a6048f8121035049c250edeadb5029d930fc168a2c36d586e567cf674c9575de4a130629c8d3915b8be181ba91bef76128094ce31c942b78939c40845cce08e439f6fe4010faf63b241d0107f910f9472526d6c15fe8e2ccbd4955f10b6f1b87a13fa611fe83d9073bc20219b5d12bd2b3ebff4e49808bda7ed25c85a8438d915140c2ecd142207c255d2b7bcc6f68945b86aaaab51ebcf2092aedd3322aa78a3b0096a1bdb7766a4585e3c79a035533dca2f07249c07ad0d8ebd99d392068556ba408c63e6c822ccaa3ae70eea22e0021e8ef5db903cf7c39553f7ba33ab7acdfc4214ae803163a90e97e18c4620ba 0x135b2e399733f3c10b596dae6ed995300346cb39b6bfb3a0418c8b24cb5e705ca7ed0ba634b9adde10841d1842117c1f10189859195f07d2842529d52f4bd4fabcf949d5672d4fda01094a0f846317b1f00dd50cdcd154b80041ad93dd08c22d94882206)
(.win [0x10575540e4e1240caf96e,19454835558778,0xae4ce4ff3c400af42e,0x25516e3d3c400af42e,28230240971105,0x5d2fe1d3041cd681,0x64e1757a0428f027,0x1125b093041cde81,0xde31694041cde8a,21758529504502,579675578697662,0x418936555407be,0x2b03bc82b33675ac0266c7a9d40def16e] 0x67a8538e841d965c16e80ae0d5a2445d286013f021ed65574146a61a0a4039efe921235cb7dfbbfa503d0e8494e4cce56aaf1c95585f17666cf546c893d76712a38b294dc426fa4e3a9f7bfb04e01a3f622ff8fc89e2d85d5cfeaaaa6612bd9473253c56d82ce09cb01610484f40e18e2783d7df58b7f9a78caea38438c85b027ad7c0194ba3b045487cb04eff5916eab628f423fd384483004ecbc306293101273de0d5cb480647c330f0b244debd5327e70008b5de1cb129901696e505a118405efe2816281c5824927877490e012975907fdf608c17093c 0x2da107468f8ca0d8364e053c41697a9d3ace4d856a6f108c5b18c1f17c1f2b33241f0941f08c22f8b80cc90a4e797b54f64a2b48464230841d18c9ee83d8f290739ef83e118ce323a5e424f742117c1d184422208))
(.cut 238063310699
(.win [0x169ea5e61e510097a,0x3ec87eb2cf6d4041cd68a,0x3f5d16c864e3d3c400af42e,0x344cca367e9fc2961,0x46b524f40afd3041cd681,0x63618b8fffe80bd7,0xf0784ffa444ba0428f027,0x73caddee42193041cde81,0xe1b987b61b6c04f6,0x145ce2d0f76ef25b200af84e,0x319206f0e39f25b200af84e,0x2bec15beb2e3d3b200af84e,0x184324725da4406b3,0xbeaa5fab310450418f803] 0x1045b7a332f646379ce48f9b7df78813795c601ba09e707f835061c0fa4fa919a638bc82a9bfba75f4a040c74b7a00b07d950bc68f7c17565c5778de8dd85864888c175c4146fef6ae5d0be1b8c34a57aecf7ee1d335a530b125755a3cd84964ed97f8c1d3c634b71fe8e9ebd0e9c2de2b9386ae03607ed38d6f1545a51500cedcec6b70fb477d65591e6868f42baee79ba836cabaee79ba340990c75f0386e8d726074c1dbbe75ee80512c4fea73b10fdd4e45a8892f4fe47f95d0ac02f899982df7556603e218f1c7a40db3039b419541a1ea9d92aeae59eea8893bc11e1779e7d53ba1492a4ab047ca58ec5c3ed9328809472093d492ab3f00fe45de1a674b4539ad40202bf7bbafde879a8c9257e65bc01bdf79141ad5264dd62819929a1050244601f25fba262c8622e0c8aba1dc427d399d8022f80dfe8a1e2021eb8c13f836fb013e1e216e3998f18c826c4a0a7cb92529c2b2a1f3cda2b09568ee85ac5b0a425e8cc2c13ba 0x3fd122b6c46f3933d2a897fd651b12d9736a5504e102)
(.win [0x56454f9c21f51d5200a14fe,0x1346f5795ae10097a,0x3dcd65656688704d4eb09,0x14f6d0f046e4ff3c400af42e,0x2c8bf5a67d4e3d3c400af42e,0x7496419069480bda,0x3515b19ebc4e02961,0x695b775c87680bd7,0x15808763d7e17a0428f027,0x1b9c2e44a23d78041cde81,0x3b0803f498c6c04f6,0x24a10f46544070418f906,0x30b7d5b4c4a8850418f903,0xd110da7e301b8041407bc,0x24b236dd08a603961] 0x18b6c973835aa79b4dde7b3be1841796365ce807fc35eff0bcbd52c462feeb507bc27f3ffee986281f492de9f96a6b731f1b4a620b2d9cd3d306232acd9619ffd7c5bb342cb90de0eb32497a5f026ffaa213b95cdb07c280a1a5bf1b68df2440d9746e944bc61f8cf20802b5149a53a3cc2f19aaec30be2673e0ca968f2bd8593a5d009b803eeada001143135a247822b475ea9eb34738730a1e5a33f859a8dc8730f915bf1b1b603495ec6e70e75a3e7401ef0479444466e12999a71d32d03575016970a2c5580ff6986bcab08663f46809df1f07cd1b2198f3bbf49b2db1f54d0a022ac8274d719c2ef2a2cc8c616e1a0be0a6150bbec174791ce4a0e7f2fdf7d1c0c7c3d2b4688e4a2863424b70648c3282e9bc551e30b4a007fa6b10089236d9644c8a71b090584629d7f97e436f0cb44a7fd50a806b8b996d29d30830f497d5f716d030228c7100dca30f4118c3ccc6c00cfc4355f377a04e906e57dda91b4002bac3066986015d618334c400aeb0c19a6300575860cd308852329065990097ff0e0207e94c2e14be 0))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c240 : Covers s240 := Rapid.close s240 (.cut 235911632731
(.cut 235915818843
(.win [0x5b2e02eb29ef8488ae5300e20000] 0 0)
(.win [0xa315023a412bc297e,0x58fc03d737b1ec297e,0x25e280f25b1ec297e,0x183efd5ce674e4f96e,0x4061717db03004f96e,0x253184f858fa0434d4aa,0x2ab5ecfe8ffc2961,0xaf0279836753041cd681,0x146ebcb9b5e80bd7,0xf1af5e8d23fa0428f027,0x4927ca0bfccc0863065] 0x1c84a6cbd9c372eb70113aa07a4248402c35d531d95a31e282aa10a3a6ba3d7e086d2d49c593515f7c33bfada88a513e9f1eb8d6bcc44aa25fb3fc9cd8f25fd61d1136c81ca972f3a06e395ccd3333951e0a7f162c539c6b9dbc404336c2aa49db0dc99e90c243f82caacb7fa56ca1a4966727628106bbf562fa1a911c12fe3d24b9d727c31edaf122348db9cda60110b8bd6942e6800cc5611b36b365f15a013b2a553ad518ae8519b7e209245b78fb00fd21fd0249f5691057523834747fb5a336c7db084ce4633ac54b81ce6615d290644cf1668b9bcb477d0cc0a0fc667e2ddb9e38e27fb5dda80d8328f724e68fe60a56bfce0b095b4e513b557eb4fc9bda676a8441ccb9566b1a6ebf1338b1c28f54f90929f4abbc08b5ed49eebfde6b35499d30b21af38388bcd91291a8b0ce33cac30d1d7573d72bf2a4e2bf29d99214137518a1d83fa03dd6034c324617686f37d360f832196fb819f60b827b661330bd9bc66243b6172433e3442690df08eabdcec6a6da5d837720a52f8b911eeec4c881d9e82811c4 0x1bb28732115eed8abab65bbb166124b148e4904a102))
(.cut 235613903725
(.win [0x16226e3d3c400af42e,92996392900154538,991038286177,0x1754c93041cd681,83727745402,0x19cffd5041806f9,0xb682e3d3b400af94e,529647090535422,7930922404862] 0x5fbec0e1c595eb133bd74f6802a280a31aeecd1586018ad0f28f5ff06265a89b500dc9bb3f14591722204d7b2501d335321a712329e1eaa91a936aff0e571c968c1ceeb914e403f1deac753b7743e86324786ddfe3484dcfb80012390215ff06760c448f54e7392c4cd40e3a28706dc5d3452d4c9dc20bc416675033ba40238850bc2028e084732012afc089ae00617188b78a270fea412b183af9004dc69c317189092567c1770c1478e33fc104c6a812308acd8e433d52586888d704c1f805afc0354610c1206c6 0x71326eaded6da4bd55d2e0cb59fd781a083)
(.win [0x872a6b8041cd68a,0x6828a4ff3b000af42e,0x60e5ae3d3b000af42e,18323529804129,0x225c9013041cd681,0x28d09a380428f027,0xd637015041806f9,0x13fd557ceb3675ac0266c7a9d40def16e,0x8881ae3d3b400af94e,0x17f5e54e9cd3fcbc6fdd7e48905a6e12207fe,4474345098231,792561978362,0x12ac2bb80434d4aa] 0x12dd494a31116dae10c0a1d581248ccf58ed36358ca4a4095ff2c126caccfec0c694f907fb588fc17c486374cd4ecf4458727b0571d208064e6f5219993ef4edb5c01204837250d684aee6350a54e8612a90e51101318ab10a96839122418558f8ad816f4f94495a4a13e1f0440b461f297d173e3deec234574249fda9b4e74fb3e0b23be3d5101d8863dfc40fd263004df04183ebc1a37866060ce3890f1ace29766386b1f184c65800bf9c0028087620a728caa9e968129036810c37c6aaafe78305f002c7b880a82863d98fb0426409cc8f0a610c1608bf 0x39ed91cb24aecacf8f925cd589194d5212492d523b1c6f11bb2492c8e78e12b71db5bb022105))) (by decide +kernel)
theorem c232 : Covers s232 := fork s232 235610225517 (by decide +kernel) c233 c240
def s248 := a s247 235609643755
def s249 := b s247 235609643755
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c248 : Covers s248 := Rapid.close s248 (.win [0x47966122980920000] 0 0) (by decide +kernel)
def s250 := a s249 237761312603
def s251 := b s249 237761312603
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c250 : Covers s250 := Rapid.close s250 (.win [0x20a9fe772200a297e,0x6a190b5da00a297e,0xd9f7e49400aeb1e] 0x1bf468f11727b3abfc0bc0d3ea4d4c4dc0262434b487f10b96ed3c1bfe25a2c97197ba39de0d07e0701019ad1e7073c1c39f54fa4b8cc9ad72cbb846258268bb4b59f8ea522b49bbaccc2e8ecaf9cee3ac2be64e4d668348ce40e0dd670863906246073f589eba4ea485f60f6210787bdcb4c0b1b4859e299417aa9354eeade40564c83728b3e11ce3adbb3c07ac5527793386461c82bce4708ae037c32a0401b9e81a3613632fffa9072a80e0547 0) (by decide +kernel)
def s252 := a s251 235609643757
def s253 := b s251 235609643757
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c252 : Covers s252 := Rapid.close s252 (.win [90118026170366,0x174fd51d5200a14fe,0x15553d16d200a14fe,0x1403aa03d400a297e,0x2dc2ce7cc400af42e,0x1754c3d3c400af42e,0x12b1aa2dba00aeb4e,0x16a88e97b600ade8e] 0x4403b0dfab4bd4181d4acbdd417482a25d6b4388e9c5cd87fb08dd73fd723d82606e08109a0fd2b7a0f42cfd15f18195d60f3888831d06831c186b794a4af5ca060871ccf770016079b656cf0ca122ef99fc772ef04decfd7735cb6b1bf2519a4044ba73d2a812d9b31ba2c1be1a07c6a9ce58a6a6362bd4a063b73b8d891129facda2ec95d639a0df3279a80f7a41700a6a182a6b54dd7e7056e317c7ae3e428d6a0cb77f0834114b64a4374470278ef4204378b10fe0227080c255408ae41562004fec10c0f05cb 0x27522725d63ac12101) (by decide +kernel)
def s254 := a s253 238026151771
def s301 := b s253 238026151771
def s255 := a s254 237791263453
def s292 := b s254 237791263453
def s256 := a s255 235614418795
def s273 := b s255 235614418795
def s257 := a s256 235882272605
def s258 := b s256 235882272605
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c257 : Covers s257 := Rapid.close s257 (.win [0xcae34b5c4a0d464180297e,0x45e98b6801396550d20e140cacf9e,0x31f0d0084af2bf51060da40caf96e,0x136a38eba065201a6e0da40caf96e,0x24ca64dc33cb4640097a,0x865ef0ccb94afaa40460d4aa,0x459d6d4340870e082961,0x6f1114381832c3b80bd7,0x54b421710b053fc6048414b3,0x63964f9eb327f780d6a1,0x11abaf6b8de8a04a40460d6aa] 0xaf9688fab2e958cb0dfc44a974570d7a364ed3912c8f54dc5a8b4dfc23f1a84e808a7ebbaf80f4d4a101c4df8338b88d3c7227c074a8aa3f7ecaed8229b0fac12e9a130fc2ad37f4441ec840c0d64eb86779a2b2b01675538e562b04a87eec5143bc5633ae88c895b36ca0b96a2e8f10f684bcbacd43a04c4a87166f7928e6990ae8802afb8280704b21a7ce6f7ad3546b921e29f388df6ee0d29ba8f46765b30945a3928f35d18d3917854dba743176e7b89ad76590b294a58759421d1ab3259a04542fab8d53585e073222d25f4462a78facb08c800a9bdc7f0e1d374306d8da88322560e2498c7a7280500042a9aabcad5a75e24ea6e41fa24f46adf3c606dd8ab400ab0a7ae20cd918544814fbdf348e739aeb6b4ca445f8e90917f9efb1f22aee1692cf8e94c68aac6bc8199085b386e5f481b532fe13bcb997f06792715306605913491115da381fc2e6895d64e8d3596e3695b94cff2140eadf46d7b6ec51ebdda95f323b8547fa21b9d345fb8ec4a23adc95aea0571c97b762e8d02fa9cd0894f4d9151763765feb673037fe2408b3d4e60683a04495523d0296c4a26c2f45a0109294bbdaeeba37c93f4b04493e0082fe18ecc71ebde513feb693f95d884879761a9205b00c01d235f2f05b60c79b7fbaa1d1cce21adf15c3bac9893efaeba30bf93d2a9bbddd49f4d760a1feaead2e781d267028a1e74c8ab91c95794a41af16060b94f6496756048a0ec64a2679402462a782b6c5e808391ac5 0x7659f86ebf4c8492b76c8eb27fc579275f408e2b9cb7a8644b43add1f613492471c7468103) (by decide +kernel)
def s259 := a s258 238026086235
def s260 := b s258 238026086235
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c259 : Covers s259 := Rapid.close s259 (.win [0x18bd5c124a7600a297e,0x4f65fb81bb96340cacf9e,0xf45a92d3086340cacf9e,0x1e01ba7c1c4b8097a,0x9a26915244acd4aa,0xca40173f849c14b3,29257903691393,0x5a60655ec4782952,0x91c5c43bc4acd4a6,0xfca289f4c550d682] 0x218c8d2b0159eca8deb860604f35706ddeddce18c6e2f684a1aca56008dbd6f1b80faffbca4f3fd34dc27497a9cb131325af8ce65c9aa5f68f8a79ef58bee8078606e4023f9ddba66779b937dd33c2ab72bf65ae5f23e503e775c8d480f2b7f5e0d4baa4c232ee543baa0517ee1e0e664a5da5331105f44188b638314493578037266bde5bd2ef1edf6384c5648b687e58252c1e3c7a11fef40f496c83c4ba624df0b61011bc60820cf76442237ee8400df63de4136283ad36a0d1086101eafe2831a16283f4ce00208be28110163073b8e003eff6e2c86cfe090a326289b94631a5d9608c180a3d 0x107822e59e266161a59881221a1e25e22664650c22222661a61de4f513226a661e1de1d8189e215599e2e666a937f9219de261a229eb5fea221de2222226242ac32199a22d29e2a8976822a62e61a5de18a76e22ea2a225d9d985d8322666661a221dc2818b) (by decide +kernel)
def s261 := a s260 235912148843
def s270 := b s260 235912148843
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c261 : Covers s261 := Rapid.close s261 (.cut 235647973083
(.cut 235915818859
(.win [0x63bfb6f90106a23eb4030242ed5a0f96e,0x3215f7c02968ff03cb94562bf2f050414e1,0x2845290deb3faf5c91531463fa4604f4d4aa,0x12ea526a64cdc0f71e416d39e080bd7,0x1123408c1723dda7397823ef0b0604e8f027,0x29f89fb83f6e4a6a51deb1f343af04e414b3,0x8e0c692914a4b0a6ecc47340bbb0594eb03,0x4572f06e5734ccc5a33a2f95fbe04c8a961,0x492e8ecb0f8cde243783d8d3443e04c02952,0xe9acb85a245c10a27b876ccb702956,0x3a19cd94cc00f8827223223520f404f4d4a6,0x606e16b0762880543625fa4d8b40598d682,0x7187dee8b963dadd3dd5f055dd27565eb8cb97,0x14d77eefad0f5851ee3aa651b1f304b8cb1a,0x72b29c86c314f6844f8f768207a7565eb0c798,0x5269b06eb8d2d454eb098a9dbc0c699,0x59abaaa3032c6b9f72bb814310604f4d42a] 0x1aba4eb3130dbbd23be84e2ef037feacee04031924c422287b17870f3da3884ed0b9464ff5c68eb8a2f72d712458b61649e8f837e582bd13d580a4187d1301a53871899f7ed612b8d8f4d858326e1b19f9966627d7f3ea52085867dd6a3d56928779faf67c8cd41d75d320ab84fd6dddac11652b598dedc86b05513fd361eccb4b1739427aed28ca6879a2baf1ab9699aff038903446f5919f4ef7e5c89571d93b298f3fd436e00d1d2522774e0ad276149c7c41d2c16d542446ceacfe6b7a3e535661b12086d2d6030330551a62ccee931cbc7ea50ea4cc6505cac3d082fc2e5da08bfc97c2db8534dfef16464976e2debc57c2fd0fdbdd12f5534dc04f98fd976b01acbd0eb7b9e71e27e5310e105f837355a695415573573619043c9a2d10af185533c63819ac9b27e562d3c7aef7930412946372c2dc83406de1d436c3b1af2de1909ec13a881a62607c8a50d251f80f42348e0df9d7697f0c06cff2a61c0ec48fa3b9465e81135d783e318362484caf94e731c6a97d6e080175d77a7539045be01f4c4e40311edc7c3ce265f0fab374ed71e1819909e13d56c2e3d230fa3dcf492b931586ad19693efc8123a60d1fa3c3619f71b65ae312308da87c406760167dbdf9e9a2962c61e8c309dce466af52570c44dc6125414080b140f32bae5d154c12cb63cf23171bea366ab8cd5d034f4cf71e2209784b0f2931bd22d428f882927fd18f1d6c6c2e80f2e0856ae392fd5c097aea6fa0d22b2ee8217ec8f3c868a16e820edc3a98f78086dbade16f6ee02db16c2d6ebd8fc94ec2b37166566f8cbf72f6b3a2e6ef5cb2e0010190d56821d96c39e925e4030e68691ea64e0f961ecab9015304ca7ae9a421a756dbd53d5e73101ed4254ba8a66db2ee96983c9810e18d791baf66d91ed99f71e3c5829295a63c7ea2a4678cb1d13744afec11f889b360ce810065d768c653033 0xa9c6d018afaab0a78fe986905b1af9ba319c9d500db379fe3a94eb371a9571441da72f951a21c1a4024f8abb6c88d57af686def90e3a8b5e1422a3f2124050633ed3dbfd93f3dfc441f08be1083e4f8c0a5eb2f4ece6aaa291ace18390941f08be2f749b1074c8a4b70579988b262456a41d18422f8be5073cfcc9a74a04690a090f5358c108c5ae84e4f9b5d22995542cff9457a5a65fe52a420c5c1f48468d9508e7ceba7dc5bd9e43ebfba710839d08c2128c2129fabe9541d9ce1176ebc33424271842108c1cf7bc024f85a45e560c2e3df1e7b107424e74a0f83e304cd774311ff3e607ee4b0ea641ef7c2307c211844c220c)
(.win [0x7c29b7241c400a297e,0x3faa9e941000acf9e,0x67efc3c604f4d4aa,0x25b751fe04c82961,7321571350145,4662414019543,0x3338b7af04e414b3,0x1535fa7e04c8a961,0x13c18abe04c02952,0x81faf7404f4d4a6,0x2ba511b40598d682,0x5bbb3fb804b8cb97,93613901753272208,0xbb71a7e941000ac79e] 0x1c24a3fa8ca229738e442265969cad6aa8b4897add15ec97a0dfdb1772c0b73437149c60f6a8f2000d1491d0e4d15633d2070b661dbbb8b77f1486f22531ce5cb9cdbe8e24ceeddf149e016b8555cd03b564958f2c47bd8f51121535e20df8264e9d9ad58a25e4be74ee12304d9c9529587f8a52ee47ae13df7a691892f58437fd015cac43fb860169772c08333c0b4a1e1816ef04cb2b881869fe0416825b92a33cf0236e1178af04b233820691c1126e62051a639d585ccc17b9628c1608b6 0xbb1026c68b0e1bc7901b3d82e423210203e7f09fbd890e0c0830043a9021417b021bf8305fc0790a1d710203e7d020c0810a0c0810899a1021c181020408301f3f7efc2c59022c7831203d86f9ec076e8a9f101ec17f0213f81021417b042181023478511fbf82f9e4074e84f7101ebd7cf9fc087060c1850a2d690203f7f020408102041810400990204113d0677802fa3e7d04dff90204181060bf7efe0c17f0103c1021c07f05fc08105f40810004c101fbd80f9f427f0a03e870c2230e))
(.cut 237761845995
(.win [0x1a3b3a912d4200a14fe,0x24477013cc200a14fe,0x95702b1b24400a297e,0x78758bfe65a940cacf9e,0x3144fc0de5a940cacf9e,0x129741240598d68a,0x164dc8430fb400af42e,0x94f33a8d681,0x587e57ef04e414b3,0x6641a8be04c02952,0x1ad4a0340598d682,0x37a89327565eb8cb97] 0x17f93248ecbaa6fc11f7eba77fa14f3c8c67f0fce4c3fda324df3e9303b5414340ccedeefde136bbf7fab62bde133e4a14a895cd059c596eb2952c0ef4cb5a84ca94c0195dc5e4366a3d11b2b0fe7f6431bc8d117f2fe86771712117e2edfa8fc23b37c61d9effdde6bae2f6baa2998581876045bc94625871b457aa52fe86213eccd223cf83f38523c164d99544194d93fa5fa032aa66078453d4d212a1e3048a320c5a7804781c4014164027f380bf65841c0ad60a8d263a403310a160936 0x376104b347138ecd1c503ad03d02075a76089e7e08648e40974410c91450bef3d040eba02e481963d7ea193ec9b6b600b490412c903eec6ec70bcd8a61209248a17628a27dc81b12164134f148fbf0bce40d34000481f71b7608a38e08609831990510c1243136fb2dc6e803a2081e75d7a492171c8a3035241342dc10cae40c38fc8ad8081f81f7e082282081f84308903efc51bd03afbb144f68db208e282282085f79f79e0e4040fbefbd0410bf04304424f48208208a281e86181f7c22290)
(.cut 237761320813
(.win [0xfa133214abc00a14fe,0x13314802e78e00a297e,0x3b6491dde5aab40cacf9e,0x3999a556c518097a,0x76d69c585aceb09,0x1a9682042d7a00af42e,0x347d44fab7a00af42e,0x93696ca450cd4aa,0xfc265cd681,0x4b8a2fed84fc14b3,0x2c26f8acc4d82952,0x340f592fc5b0d682] 0x770ac5d3d88dcc4e45805b2051255273e5224ecbec223bb752a5718acd5ce6ccd075be9d9ad980053a57343353786e0713af5d85d42dd4143ccc4dc60473632a78e0b67a847a06481dff4c6fbfd03257cb0232af1e30d3fe89a2de001147447f938006da4e9414b57f74a14e904c71f4aac4b9807b8a6ad6da318b69daa5826c01a5fe4196cbbc3ff18226bbc2081de88fcb3182e6d8858efc602ecf702a729a6047f860471cf244e3d921761d32810e3906b3380bf59c18aa2608c1608b6 0x25f207de8e572959e4de99c1f908208e389e7a182185f701df207db7e181f7e08629220d5c8209228df81d81f81e742852081b8227e276171f9a0471081c71f7a07a18a58e2901072075e85c7a28a18608e1030081976485f6de764a237cd0a2096492681c81b7607d826ac81d69d82279f82192390787208648a285f79e82075d01e481963d7ea193ec9b6b600cb208259207dd8dd8e179b9c7081d79e7e27de7e18a0902df209a78a47df85e72069a0b6482075d8637dd81f8a18c4bc2075e8218226e27e18a1066482685b82195c81871f9020292)
(.win [0x77eedd9034600a297e,0x3402ffdde5aab40cacf9e,0xbba50bda5fa440caf96e,0x3bc7431bc4c4097a,0xe200a842d7a00af42e,0x304ff97c450cd4aa,0x21c309acc4e02961,6576641201793,2975570070487,0x6c898df084fc14b3,0x116b2f14c4d82952,0x27c3114ec5b0d682] 0x598697d478ed660c95e4435f23749a5c5c31b1f9a6131d2908be1252b103a01fa8179bf3f0e016da4135a13e64031fa18b8d9a6702bedf0caa93a8dc4e3464acf50cc7569aae5585ae5cd0a0ea76ec71ba053c74fab0fe02f65ab5dee0cd5970a63fec1f012ec117c95a11051b214eece11fb2e61188ee0a6cf86e95e43f89c05944c0041e8e281e771237f6608eb6b03a39fa475e7a000ff00cc0b28858f2927cf28a0e7a10387189da710a1608b3 0x662908ce528362e8c9cc00c883dd3ab32670dd660a60420b849f26c58fb412be20c63dd0746559ca8644907460e8c60f841d10094825b48bd6e6d3137854442b4a5a0c82db07a008f20e7c1cfa3e0d74640989044a8b659af8ba13673c84e2e6c6528c18f90c3e4294945b2949ec82cd3b20c6c5cf93a528ca41ec90b5e547be2e6414a0bdc8421373252941d37000242906b1b4c560984a2a721094a0f842127c1c0521095eb1941497b5cd07488358e6468e7c1d2a95ca420e7c2119460f8bc20213)))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c270 : Covers s270 := Rapid.close s270 (.cut 238059108203
(.win [0x630c7edd148000a14fe,0xbc7a70f148000a14fe,0x4cf3defc865200a297e,0x212ae5c09e600acf9e,0x1dd0104ebd1e00acf9e,0x1aeb014cc8de00acf9e,0x27119ec2c4e8097a,0x2eb6b103c580d68a,0x185c4f0f057ceb09,0x3a0b3b90c5fe00af42e,0xaf81c47144dcd4aa,0xa45f7640bd7,0x34d59b5b0580d688,0x80ebf7c6c4a82952,0x78e5b9fe449c8f9b] 0x12781eac5547c28f5390daab0bf7f491318c4e53eccd10ed1cbc259ad81ed4a390fed5c2f68634ccc7d1e227bb49e2c7ce9598907f7a31efba9227286ace6fd96f10b28235ecdd99458c30ea12bc3e7d8d004a0a2a2c36693f41e17f0cfddfd8067ea56805ff26eb06a2c9b2ccb25194a6854eb8d19d67f283409860013b6e8843b2e0819e56388772e0035d86181a25628902a6402a10691bafe61152ce6309b6e638e2c1e3813d6e80f43863840a18e3c670be10ef7ae400ef5620c180a32 0x822901fc084fde43850603d84fc6b36407cf5fc08101fc181060c3189b9020c18305fc18301fbe80f82a62407d062407cfa1c08afe13b1374101fbe7efa04080fe0c185080492407b24f583b96294d2f5fbc05e0101fbd8301f4181060408704d0cc407efdfbf8301fbf810204303a01020c882f20c288f1fbb72f8502e4087121c37d09f4178f203ce7aa1020c2830603f80fdfc07ef80012409b0a3b39ada0c764fdec2568e90203f7f020408102041810400404081044f419de00be8f9f4108af101ebe7efdfc18102041830c41584081020bf7f060c080fe0bf48d09021c2810a04082fdf3f7cf8928e407efdfbe81020bf81060420a1410214280f9fc28301fbd810026313)
(.win [0xa146bdd148000a14fe,0x7a66f4f148000a14fe,0x3ee7e3c865200a297e,0xcf6335c09e400acf9e,0x815e259c4e8097a,0xf72e087057ceb09,0xc82a450c5fe00af42e,0x3c02092044dcd4aa,0x9549ba40bd7,0x2d5c693a04cc14b3,0x46120bdb0580d688,0x5544b67cc4a82952,0x113e797c8de00acb9e,0x37e93e709e400a8f9e] 0x4d93f375a2be2c67b9e358db30c565b4e9c988b5b758e61bb1de0091e16b667b5775fd027d9501f6039b4be659422a85722d5558ec19add6d318dc4de9da1a178d6b4b853f8d9e2e0f1836dfb481419517244940b65b0668c6339a139da383a27852a6248eda28cacc40dde088e4c9ef98e95edba1f168ba1fcdd629a2b6cabb8824f139446cb709e93003b6f6011f7000af39017debd36ccec202d75b44d9a350234bc8785750104300508319c6eb08a1708b2 0xbd103f044fb91c50c0ec4f8786207de71b8a385f7df8260cec40d3f13cfbb03d2c71c20f7881f86196071d86295d7ceaa903cebf04103f0c10c318574209257e18dc81d8616df9e4c410c30c2fc30c0fbd03c007481e5dfa4fb21b206289002e103d0c903cf4704afc4d925b207de7de82081f8618a20dec40fbefbf0c0fbf04104603b08289d89246a09e48558d299903efc1040f410c514300aed2085f79f8618207df82203dc41242f3f0431bee3ef4018f88207e079f8a285f76184622103af3efbf0c10410c31a3c72082085f7e186081f85f0076414c524d430ad8749136400c8238a08a08217de7de7822294)) (by decide +kernel)
theorem c260 : Covers s260 := fork s260 235912148843 (by decide +kernel) c261 c270
theorem c258 : Covers s258 := fork s258 238026086235 (by decide +kernel) c259 c260
theorem c256 : Covers s256 := fork s256 235882272605 (by decide +kernel) c257 c258
def s274 := a s273 235614427869
def s283 := b s273 235614427869
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c274 : Covers s274 := Rapid.close s274 (.cut 237757709037
(.cut 235610225389
(.win [0x2464d3007600a14fe,0x103c93bb75600a14fe,0x34d2c33a9800a297e,32760407314334,0xd6b25505800af42e,0xd6bdd485800af42e,0x7d04e604c4d4aa,19537122945,471189574127518,310414935222,8553578776364690] 0x1e82ebdad84b20496f10c0ab002e6d58bbd23cd803b44fb5911b609aa3df43a7ebce15e25f6253483f70c6c74ca472ab005c0ccfb52c9ff50774f0800bdab2b3066d2a64d0d2cec00c8150c8c422ad490213131ad6864fd7e90f5ba2b98793a368f6066de91cde8a891f5002939a36fa9ff8c0f9b86bac1037f817c640db88047f0644d8076783276198392193f221c9e14149d882758112872a4a9e342df41c930611662c380c782a38d3d6f1226860c375cb82019332af060b1604c0f0545 0x98912f30f2d0ef501b23699e62a5d9640e4333445a53c551548a98b986977861a1112cf310ef2f663225de25b22315c16186)
(.win [0x1118715730568d68a,0x928829784cc04f9,0xb8066ec8564eb09,0x18a3e16d505800af42e,0x1aec275d604c4d4aa,0x246e45b1604982961,8552341100161,54339810888663,0xf0563b660490f027,0xe40cdb8784b414b3,0x497f5c58564eb03,0x3fd8a8260490f067,0xa6ab625f300f9e,53170439980731,0x6ddf125483800af94e,20275687085697] 0x6663724363be8ee4a5a191fbdf7c1f894fa91126bd9bd4a7098b1a11a8fddd180d938e71077041ce697a8b1dfb4cbdd8ca857f7e181c4d2f330cb22e98a0c4c0e965160fddd017ebe38af0f7bd0cbb5b2d337afdb1d2190c32899e10987d32f29c72e28993a6208b9a639dbc57282432e5966d4e38382b8ee44d5e67896a26d0af0be18126ce4846b60e046e75e002c85e100119610728d648360ae309388e10221d5e4c589766015d4631a2b2e70035d6705139e395051e58bbf560032976fe4c180a33 0x50b483a35ab98a742f359726642528c1f183ded8bc3e3520f745ee8460f84e20277904c6508ba70ac9cd00954852ca7d5f3742078cc7d6420f7c210842118440cf520e84e0f8bdf0651e126e107b5ce83e918c9f312b3083dd27ba0e7be15907d2441cf732119c22f85072b520e6ca2e83e1084e001ae90ece947d1ef51a280047886df2bbe898a0f660226c41f3abd8f93610a3165db20f741ef83e1084e420b2108c6507420f7be2f214608522e846518b9ad888b5041f1939f27be0b9c028212))
(.cut 235878603485
(.cut 235915892443
(.win [0x16dcf39441173b5fbc4e8097a,0x25e1c6ec18504a35a44dcd4aa,0x3f09f0ab2a5aa5702c4b02961,0x35352cad5de6a5240bd7,0x31c28aa4e268dc12144a8f027,0x86e18d8f796307fa857ceb03,0x12a572cbdb9cd4754c4b0a961,0x1d9b1582105bc64cd681,0x36deccb84447fa14a44a8f067,0x72b4e3c34e0df60d80f9e,0x8be3a1452129bc5046b9,0x39b5de3dbe604d62770000ab94e] 0x3bb7642083ad5621c330bc14422ab6bcead2182899aa13767753c5d33fb6e9f158f4935a78e2362db1d1aa42328b1bf0ddcf4849c6292a000d7e617aca5c8e1a95e8231caadaba0f880310485cae28cbc8d82d446e09d687be01376bb070b324b17374674e37fd1f971f932835e4da1e287299e267c96e37851a93a3ee785e4f5c275d9c8ca207e95a9e42b461d35d3d19982129f625e9f8fe95cfc3acec41d2d43bd69b29ecbfeabdbf6f52acb700ceb769a86c2988c83c4daf675e3ae371b9bb61a7872cc73a517f27b56d5cf230c6ce111295fda9a42de27786d1688633fe088f389fe1a77126b4aee095df6bee57d14b64b997ce670636347ea5a4408da6555c7f6ceddcf7cb16d4c77c679f65caa64ca447f997fd9fa4810884a540201312f0a0562b40871a7d25a9b9cf3d2612a43b41712d7ee7927f10b0b94b7ec3d9395504b9cfe7938c830164f3647002d0055f05ce3e181e00394ae897c1018b2f3456dffaa7424d1d08238ab9fa6ec1126021e3b6d00859a4e22cafc1461e00394ae897fc82fac34bb588ad726d297fe6bdfc2ef9eac4d0e27e6f4d0d024038be64ea202e848a5811a85c1826b0ec882b027bd4e2ce0a1986e4ce1449fc7063bc82f252faf094d877dc40d3918ca097078e03e26db25fb90dc886027164ea17b0eb4c3919bd 0x636f3ce880ab4455cc444443ab2255a876ac06c22299e62e621a655dfcb723933110ef111310f526da34af27dd18888c8687689b50acccc91c9de4433bcc43c45548793cf0135a82222a9dde9dde206a186)
(.win [0x66ed104c4e8097a,0x102bfd0c5fe00af42e,193954319322,0x3513f1b44dcd4aa,0xb18cebbc4b02961,178951818199,0xdf16a4744a8f027,0x7bc5c404cc14b3,0x22465b1857ceb03,0x26aeb2cc4b0a961,653536319105,0x42fbfb044a8f067,1368940103353,0x51741f04b0a969,0xadbf07df8000ab94e,0x114485770000ab94e,0x1fe49f7770000ab94e] 0x954a15d943f55dcbbf7132c926a090872749e6a751f698e20fd9e71335ac9fc03708d6b3ad2b52f4350a9be0d2f29f4d08411de195688875c684f786e979d72844106b3898bd10e39be5d637a9550e3ade6b3d80c4d5b143290c175210ae532d90907f1e75fcf1ec3187d3459e69ce5a244ae008a38058fe98901ca103e00dd99c1145b2e42cc709b35c015c00ad774180c0303b04098861cc130731 0x8c8206626aa71aa9b95a8a3690451c3041041040fbaf090208e46df92386281e56102040fb49cafd2e3d4b8f4a0048195e08a9716a67cdc6095903b0bafc2fc90c30c31120207e07df8208e085f86107c40f36e40fc30c2fbd2ca87c82282181f85e7de762873a103cfc503efbefc30c701012086286186075f86179e62440ebaf410c0fc30c8fc4b9081e79e75f8a18a07e28c3e104d1450c10c4fbcd40e859207e07a189f8218637a033c41142dc11c32431bae421d082182285d85a79c8a4801a291))
(.win [0x34ece04c46d0c8596658bd08de6f8e99f163b800a297e,0x273f7099db80409cc5aff3f519f603460b3a9800a297e,0x461e7aa8272d1f81c3ae105fdc5a247961b0568d68a,0x5c89b88c4f9e8f3a40ad997c7e7440076ce04c4d4aa,0xd13307a5c4fa7b379d7dbe159ca1f29544e04982961,0x3840c9183ee458f4107c933fe7c9ab6de0d681,0xf02167191b8d394ca938c92e7e165131200bd7,0x16c070f9ba95954b5eee52ec0f0db58a21e0490f027,0x2ff743c00d41c2d784319c669e285005f7f84b414b3,0x344e8cd6daf2161395c90ad96d5d7ebf5958564eb03,0x8514c0a34bf990287812a74e2c063ba5c9e0490f067,0x1799b46d01c8046b329c1d696bd744ca25f300f9e,0x7ad7df98b4de700ff55f0ecf0101471d0446b9,0x4483505ce9a3bfef12794b07d8b31cf5656cba00ab94e,0x29f276c7fadd82fae59363576e3372fbacc83a00ab94e,0x11c5a5dc4ae7ee871241b6748000296a82e04c4d42a] 0xf287bd4f55951dbe6c357edc4fb947b49bd499b2b5c4fb3414101f2c17dd7491c9829873f36b6135a0678a8ef8d301c8ad6887a63856086b5e15a1b49c20c4694dcce6faa94febcb43ad41f47d7989809f18f6a4c1f75f0249638660491f6ec4eebe0e2e84af7d1b9a95504c0e1e2dddd71c4421f47166b7e4f853a1ddb2e8ecfab310ca4bddf6cc649a3b91eba07006cd0b5f6f1909f4e9fd4e10f5a46c58d719643eb81b2d63cbf5b80d512c94c411bcdb54fe04bdb1fd2fba879c0e885511799037c6695dbee6bbb18087f631e14aa6fa6309ea5efe15ab1501663c7891a7e53d556a73a27f93a273a89f6430b48594d91564960ccef0c4a6d96311ac3d228460522c2dc56a53b682ad319df62eb060e1ebd476bb50c582da157c49252580dfbc42224cc79d62b55aaaf387ae9cf3e191aeea503fe3e9bfeb7f74ed35c1c0692ba5efa533e80ee971246a51e33827e319019411429dab734fd9f4ac54fe59802cdda2ae5b93009ac49128cc03012f61d1c21746ac5608242334f77c8afa414c27ee3408edfabf3e69ae9895b5437b56af9de64528a790db51cbefb5e40334998deb0f68126c628d65fcd5f644b0f27897222144f208a0639268fb5a2ad492c7ef724e35221b62f7a70d52fe0f673a68cea106121498e76f96abdb2632220dc716c2d2ddc34c5ddbdd896cc73f66c711975b4ae7feda7283451b32faa7a36516118056d72124252eba06747c16e406030e341333a94364148342910a26992fdeee774eafb69410e7eb09634fed3d0f283af58a85571ea897ef1b427e4c83c61bab4c11d9c6cc7706b72ed4d72ddf8eecd734e955fc21b28744522bdf6ede8c4ad23481ed00cfe81980fffef119ac0b29c72bcdd190fc5764237cba611b928cf498eb73daef0a48a07cd08ca6ad96c3f13bf390e0650a93dad9a08c55f97a62e84a1c72aacd5b22319f14babe2369d34e544e71bc8210d85d460c7ff1eeb7069462cffb1120075cb4d519de7e10a90867519580f2b1561b2d5f735ae743c46ba4c2771ef4261ebfa28bfaa8a59b0a7feff265c79e58ac49afdb33985b516e8004d6d7caa8dd3ca1c8224fd8c5c8a05f5aab8977a7ef257a3f70beba285e5874aa5b97ac01a117e91b23e67e87df728f57c60d425f8730dad40994ae1278e546d5eb1cebc6a87bbd778de1b87f9d0adfa188d2427fedc35ee8e34dc99b95f8002053e2efa5f94fe951ee5503dd987c843e30206081262a1e3d3e89c62c18513fcb3e378c3810417df83f064e5d319c5c8056ed9dfb5e14c823eb6 0x2a9bed95fe6586a5a7a3fac36c6149104f23aec904913ad39000ef08e1354cf7d3575c80472711228208658a38da89c8666da1550da452ddb1705f69acb0917bc6b041041041042f43042fc00d56036ec9a3e4bf6205be7dfbf80f8821988c4ae2c1fa5a078b8baf146b2b92227e189087b5c5e81104503af431471bef3b0afff0e03d788975acf8a0955242ee902069c79e8608a18a382409cd02bc0a368a04832210470949f9c410b713ee45146f3b2c010527ec71026e74ac4ee60b4dcc123081f65e7df89f85d863941c8654fc1abfb8f21fcf87296474d1104724703efc6f40dc6db9fb4ad039297ff5dba60638e77e34e208e17608a089f7e0720342eb9ce57a1e922a813c5452b00b7c40fb8dbd1c12470bd049039c30909b1beae0d15facf9fbd00e08217e181f85e81f7e28006ffdf9d917613bf76b4a407033b8c103f03d0c4fc10c31bd003a566436b9686ef7134895dd904b7e2085e7e07e186279f8a1019069e0090c0a11b22dfe39b8b863c412c503ef451bad3b0be42517b681f917e083f8fe00f31d022081f86082181e82085f80fa290))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c283 : Covers s283 := Rapid.close s283 (.cut 235613903725
(.cut 237761903325
(.cut 237790738157
(.cut 237761846123
(.win [0x321f2912d4200a14fe,0x441cefbe0500097a,0x22d6ada40598d68a,0x2b0bd26f04fc04f9,0x47a80430fb400af42e,0x34fad07efb400af42e,0x19af4b4604f4d4aa,1955588527745,1591554345943,1616087355283,0x309cf0604bcf402,6115359199131,0x187cc5b404b8b16b,0x4a95621884e9e] 0x3427d595b3f4a4e7938a806eb90eb76118af49ef917a282c3c6a8c97a7489f9358b5be017722dfc07012b78775e9a74d9696c166531b33ec1c1135b23a1f5c594e61f1fcc390966f0fcc503c0099935cd7349a0ba27c1c5765659c43c4ea5ed81c07f1644983fbdeac7f2b04f4bed4b03429811b637b5c9fe650d7bf921fc99675d7fe237b9412199c34759406192d2ae6fe50284464c122e09802628c15082e 0x4841ad73e4f5a59685c0b841cb5b9d47d1cdae022242108422e6be517cd3c242318c5f29cdef8ac2d042306ca4f73d927c821c40e66c62c6d61bb56ca44210842107c1f08442c4422f7c211945d18b82a2418b41a37a5e2d8ec146410a8c60d6be17ac80b4422f6c72c739d34d0ffa43168ce3183dac5ac97642348c66ea3a4f5ac046420f7ce4d4be147d03a44232c654a53df7a98158422e7c1f1845d19443fa425273e7093e4f6418f441ed6c24f7ca137d00fc40ed63e91d2f9563012e41ee7b1d494a2b950cc041ee849f0741f294008c420eaaeaa959728bc11c4270a59cd3b9739c07e8421093def8c2508bc1e218)
(.win [0x1ba8c1557784b09f83a286fe0500097a,0x5a47074add7e267a71ebd88a40598d68a,0x5d8ed0f297c2673a4df4e2b6f04fc04f9,0x3828525a93839fcfbfcc52150594eb09,0xaa7b68844fbb2158aa4cac430fb400af42e,0x6cd79ac3136fd667f2ddd74fe04c82961,0x30c95ed02e2c67bc3231d1d9d0598d688,0xa48a44f71c4ef196542eb1500f93,0x2813f1938a894aa8a6eacb4f404e8f023,0x3a22f28df7559187f6df45e80bd2,0x2c19adf64f73f74dabad180604bcf402,0xbdffaa4cc014f93a4a94ded00f9b,0x1a6d509dd35d3b77dfbe2863404b8b16b,0x2c8034bdff6a4ac153e687f7404b8b06b] 0x10272c2d9a810ac52fc049b542d1240676d567a500a6af95c578707cbeb5c807d5c371b4b85eb2ea62585277284ae5c52a15816b7653c07ade5b50347cf5c04ba53c25cfb7733fa7f0e5d1143b02db03e029fc224934ee25f2d18b4344f448c5abc0670968d58cb4b06a5fc6800d050087224a70a5f2424e0c1d697ecd28841eb33a15edd54416201a201b86a10cf30a6565a981caecdb61006ae58c3302f71f732bd68358df84fc5bd856269c78887f37fcc3cf121f6c452f5a45abd3f545f9655a91691830a5f3964e5114df3d82baaa2b1c2a4d6554d0bd8751e7d6a8549084b461dd63dda028771ce6a40ae3c591e5e245f29e5400853bcec67d6e722f55b2c0dc3b33988486ee1247dcd209c1d43329b389e566665896962dacb9f05ccc0d579577336a0bd514b3afc3cb67a2e19499f1dfc4de1ecec9487e4502d19537bab71e3b51a00a4a2a3aeb7b578670849c229408c81ec41a3a8bba86e811ba351302d532f6853caca45b8c5692731b39cf7d3aeb123d1ab94ca6c2ca2766ed8d152c5b9029d2836b7b181ce5c0f97a8fe20824fca84a3aeb43a31a63d4f09a11c1a7de543b083bd294a757b55a2e3a1ad2fecdadd611b127c8ec6f0c8819036f39f06bc7e90bc064be335a506e3822aeb45403b1bb2bd1ef90c86ea67f37ecf863466cbc74f43ff92561d7cbe7505f645cf89782fbd6d930e65b78b510bd6533f964e682e99faf4dc9fc76dd4d5766d583720c553adf8f6f1186aa70d08fa618a08883565c82575c65ac616663b470705aca18db02ad0111fb450ee7029d28d757140dc398b1cb0ef7608a2938811266e252dcf0f9f0e5d4ce060a1c914dd6f50947c46432af7b61e3e6b4ad746dea00a62167f3d0d93ed3f5ac3cfc8243f378eca3a082a34c256201f56bae1f4b9b80e7a8c7042c0d14ab2bc5a8da2da379208be8c82b152e92d8d3ee2e0debe3d6f3a994461b6d9f7001652ad5c50c815d0486f8fcc989de66df8e8b84d5b72de60c5a2abc 0x50a98bdf36ea67bd0f0e42d694173645e88449942072cf8003dcec256084210845cd7ca2f99876f820a69809b66fdb910739cf84a6ea461000349dcd327f570c019782118c62f94e6f7c5620054ab55c19831d3151641ce9c98f63db3b3dd81cdfcf534aa2fc9fdd4842108420f83e1088fa059ec2aa8273d3d66e908c6317c1f07c20fcaf611a74f93f61f6f3bf20f7bdf08c63084223b74ae464befebf81d82a41ce735f28ca0f94cac209))
(.win [0x1baf0ca78f148000a14fe,0xa379ad5d09c4e8097a,0x37e3182ba2c580d68a,0x17bb7eead604e404f9,0x120d34e597057ceb09,0xa4b1aeb50c5fe00af42e,0x75e2bf80f23fe00af42e,0x2d7ec6511044dcd4aa,8216418040206977,0x3c00348ac0bd7,0x15b7210d7f0580d688,5254460499299282,0x9bc1e8e8ddc0bfe,598102454833051,0x23f87ad297c4a0b16b,0x2d0f656ee0d04e9e,0x1a8d7f28fe44e9e,0x7193e0f0c6c4a0b06b] 0x13cf5869e68f42d8a87a6ff9a64e98240003686974dc32235f26a1cf5441d4aaa3a37ddff4057a1c2a80c141e7263a2cada12b1bf52a5fbfb7664772d34f82069b997a52757bd15a7149427dcb9e04b4daeaefcc7eb7f8ac46c58ee495a2184c8c9423e27292bb515ee095830024922b1880a8592e681dd04c2c697353eb18784b93d8156c5cb4c11a14f36e4f00fbb80322728e7885bb5fa66f69f6f483ef4599016db296400101f1920329ef608d988dfdc57aaebe48e3cbfd940a0c808b9604015ccb1c028272806097eee02450ee183199e12618c1f0d2e 0xc2a41073e2f749d383a911e1f44422e7ca31645d384090bda90631cc9420f9c61621d9e041ef945f0646118c028a29106ca517be52a3a2eb6434042118c20f9423083908cce906422e8ba4d93df30375b8428eb4a082ccf7c417b20310735cd846118465404ea1441ae64eeb94a575c001274907c4c39f7d378d964413b843168ce3183dac5ac015d8909d2475e68f68dd4045b2842348c66ea3a4f5ac034e91084e11a3e4d8bd2f0b717a4232c654a53df7a98228e2107b9ec752528ae540aeb6841d08422e8c2527c089a5e90945709c6919b59145ecfa4252839f28c1ed84032214))
(.win [0xa45ac49327430fbfeb94025cf600a14fe,0x6575af085132952a312d99604d0097a,0x1a031e4bf78023a07081d2130568d68a,0x1ccf2c48e31cd878b10a4ecf84cc04f9,0x389d2fcf457e0cb7da3daa5505800af42e,0x14e6d7d4ab876aa765630dd485800af42e,0x2dbe0187ade0bf17fc07b9ee04982961,0x1f43788602895f3ab972660d681,0x167242184fc090a7940c90488568d688,0x2387ecc9a43541c9e005d79c4a00ade8e,0x2c846e9438a214b18bc26c80f93,0x29f2cf93db85e49e08085263efc00af06e,0x221ee26eacaab4edcd465b00bd2,0xd4bdb624a4671fac9820886048cf402,0x12ad2dd4bffdbfb3f2b81204e99,0x9b19261f136ad0e31ce073a3ef800ab16e,0x87b3f0928cb2dca5fe1ee63ef800ab16e,0x53e0d4311a52efd70e0ce63ef800ab96e] 0x10b880dd1b2257a13a4fe4151c8428d48e205ca8a16ee7c3a3e16e895142639c4b97d4ba35d7d33f39cb01d9bb01c824c9699f01d4f4aea82956d4dda1b4611664a7c63e67189379ecd1d55c60fb6f52d3854590a321528e395962ffa06b1d92935950d6006bd72895d4ec9ff64b0342ce03b2ab33bdc226e0455a2ebceb11143b9a45b04a4ee01a9c6f790606a2bde26d6d6b11aed8edff26a9d2b1f1b7515da0acd75ac1674a06f2db35f89d82b8f589bd495b663a7ffc6722abdf3d875aec99537820159cd72411779858f590eac9da0cfc80cd78f371b43e3355b8dfe45e2152339aed0e2c1d7fd0e398ebfceeaef0a99e6a94a466c13c841a45ec7888e0c42fcfb9a9cae01e492bc90c122431541c9dd95de011bb424d64e3765e9c533f71295ccf737e773be544bdad593c83486ff0d31bc15756d49498fcf449e45a71931384f04429b85db5d631f8061655cba47700210ca9d4f2837cc2365fb460337ed025d6fcbf05543bbdd9431830baeabcbc3d72ab772a63c8b1789a920db153aeec99802f1b30d0c33afbc542326340826e34d33daaccc0d6b48d4f97817ebb9f5a0107b49c50e3c6683d83d8cbdbe1907106e0d387f33bd4387388027c8ebade3917a8e64ea67409098a35ca4e24431e3318d00cb73299e700cab5f89aa262b7e4debb4107317799e027e2d4fd1a9a37110d9a618b94d9d820bdbb3d4d7b257c94115eaab7f6f7087ae05393d45d5e6f9b35c0a269503bd648595893bbdd122688c3c7aaa239058a132c7580824e5fd783abf6f22b0891751efd4cbcdccd24df978050a1506aa5946b5cb54588070c2c679661b0eda4f9923de0e9bc950c52e1d9718220b7fded2239f92a23cf821922d44e08425978d243a203fe45e792a530ee2cfdb65557313cab21cc4113755228c56283a 0x18b3acc8a2c1eaaf5f242266b1d959e65822ecc4f91063a3adf362049a9d95ef37466f0ed47260d8cf8fb021da669b22a5948820e5add1349f0c724225daa6221e1a709575677bcc3308f1602261e221e1e224b941b60a0e7cd5d3ef2221e5de6a65e9858dc059547f0343abce219995ea6a1ead1c3a2a68affcd853dda22ae6625d9d9dccc15595dc5f85f4304221e622221e6220a0189))
(.win [0x10d1e834f12400a14fe,0x6f86ab3ac474097a,0x4eb580c784b404f9,0x24ec5984854ceb09,0x53a2c518aea400af42e,0x108be17a84acd4aa,78796523099777,0x4e8f582e8550d688,0x61ee7a5c480a961,0xd8d93a3ac4a0f023,32104529267703,0x2871c87784a0f007,0x21f5f70a5dd600af86e,0x1e2c61d5dd600af86e] 0x211c89ec9b2b265f3a813c7ab036218d7caedc3a8c1e59e67264a7f2ec6629c1bd77b33809403aa38b5df3f3237cbe646f91c67e0bfa3c2667db5c2a32f391ad53af7cc1cc2794ff22af5414b5272a767e68b4514864a38f61b6c6d7c8118999cd723584aca74349560e03c6ffd64c032276974aa42eff845a68b3976b0e7c31fd8bf85281b53142c699724cba23af2fa474de30929d66b511a96ddbeecd3469153a203814bc6b26429bdf4f98e32ca6cf84e4218a043471cdbdc2fa05b4b30005a8f78b70593000464e880c913f1e54876300de3130205b2600c1909ba 0x9e080d3ca42a5f3af8bafd16b7c8208618207a07a18a07c28cc81f7e289d7e08e17e478fa5481e7e186285e8218207c466c8268dd7e286089d75d88026082181e82186185f81f80351881c86589f7a17648216d562482181e7e086289f7e1807eac81e79e8208dc89f822880eb88258a07de8a375a7617e161481f7df7a08217e0860882428b)) (by decide +kernel)
theorem c273 : Covers s273 := fork s273 235614427869 (by decide +kernel) c274 c283
theorem c255 : Covers s255 := fork s255 235614418795 (by decide +kernel) c256 c273
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c292 : Covers s292 := Rapid.close s292 (.cut 237761911531
(.cut 235915818859
(.win [0x155fae3773dac066732f3e3e848a00a14fe,0x8fb8f27bdc23f39f921b1e3cd88c00a297e,0xfc0a50329405e71270ad6aaee0e140cacf9e,0x28ab2060070065df2fd56ace0534eb01,0xe2727c2851e0e5727969a52e13c00af42e,0x6c1c16df3d07a7aa72cf80bda,0x76e5f0a7c5bab495c118eca40494d4aa,0xaa1c079ac9bb91f5c8cd5d4048c2961,0x875c4bb5170d2b9ed555a47a0538d681,0x1a0e15d97afd3f2d12a0709c6048414b3,0x2ba2aa38dbc6309332bc0500534eb07,0x4d9baaadd7298185745154420538d688,0x10f9b3e347d6735f3d2127e628c5860c798] 0x1c41e9bac1327589b9fec532e8e05b731fec02634a6df94ffc1a63e16a657b3991aaa58dc43b853886ff78a505a2c0ded658fe99289d685d68f9662f57d891b021f01452fd822ceac043cd3d4f61c56433c865b4fb0dfc17991f2131e041a53f0df425deb53b2d67fcdf5b3fd0ce6514abef7b08553b03d3425be0343f8b299871be62a601a4a9e53c30feb75338cceb73f47912710b29194901eb39c433f7e9e854de1a067e93133dbcb64ceb9534816ffd521b1d3dfb862e168f13c378fb7d63950929f66eb30a81c520ea676944dc802f77a6b22f67da74ec9a56d5ee486e66197046d319f8a024978b22c1f76b5acc48c449a28e32ede593e7e51c1876d9f6973e06d6b5775c2e7a8e7038f6776af4f81434f20dd51684c33c5e7a0dcc9c19632b7948bb724915d05f65fe1da1a9fae1447ea85d469c937e654d159aeb1d809e024933776d7b5cad16c37896affefa3e4701145d5d68ac992c1436be18b3a756cd34b714c45e4d25b729145eba377fc1158a6c3e899aca1035f4fec1efdbfe3c22a5463f24f4492016ece4c1cfbf04b7a6b0c93265c7dfa3cda5a1f00be20ab465080581360d62bf015836036842f0947004b62e473a4f26b9d681259bec296184fd6c57e0313c1a1bc911019e187bf5175c05f51c302194c4f7d8f113a98c14c781f8e4ee70effcbc55c87461a21537358ccc362049488e085452c44ecc67d85ec08a60c36f9379a9d5b0dffad56644384f778bd22b53cf7c8e6100a915f1d4fdb03f3952357030756a5434a0b99989fbd1a8b9d613fd6aa99cf8a041768b1ddf1022707061902dedf82086759ea2f59a5f53a939960280e6d8fbf6491a2316a0c1d27e67873b2751ed20629410352cf377d508b064105a4117c2bdd6553e3dc8f470d4983c6f6b9f846abe9690e6c0039ffad5fae55b5543f7ac381db631bdf43ff348af62c79cc24f8a2081723f6d1cac5068998b8497cff5536153c58e5829bc 0x36bbecdf83a87250740621e70ad66d22242d0717f9d1b7b0b84bcc2261a29a6669a08ded99ebe1d41e8ed80e226e66621e599a07a72c14270980556bde21da1e25e62264b9c8eb55f3cff0c3537a22222661e221e01ac373a914fa7096ba98219269d9ea6ae0892f0159ee414391090221de2265e21de4f925fd188f2e9f55c00c21e22261e265e03db2c3358361c9726b4e225d622265a9e8751e7b3f9c14b9ca910421ddda225e2628a818a)
(.win [0xcd863e848a00a14fe,0x10aae0c9c8c00a297e,0x2ab2e3cd88c00a297e,0x80f5e8932000acf9e,0x1bcdbba53c00af42e,0x376252e13c00af42e,88243109650289834,0x495ae7a0538d681,0x317aa8933600ad69e,0x9b009c6048414b3,0x1dfa4500534eb07,0x33c00420538d688,0x1ef5e8932000ac79e,0xfcaa8932000ac79e] 0x67376ddb09ae4b703733cf59cd0ff66b99cc8fec8f50795f9376deac656da9e2ca7584c59e84b9fe71444b80801f84462f0c402fad73f2019a16336533db5fe52f27903741c73994ebe4f10c4c75ede832cdec6f36b84420daf386476b6f0f029186ce44071c59fc51bff101afd407373c985c4089708905c01503104c0c60efb44082c604156fc0a9c324324c714fb0c0bac016eb0436ac803d34847ec1181700706c125b75400ad50adf0c14bfe240c98c68fe38c13073c 0xc481d3db38c88b3f84678907ba0f845f1842314512108423183e1083e008841f3ace2e8426c82c60884652941f1841ef680b1094a1383a107c5ee10920c7c2327bdf49ba331c41ef7b9f08c2118c811083df384a4c745b188649094e31845ee7b9ef15a2108c651841f07bdc33041ef8c2117c60e9401c20c))
(.cut 235915827051
(.win [0x65465dce68a00a14fe,0xc9c1d793a8c00a297e,0xbd88bd0d20e140cacf9e,93902502157617530,0x99940b20534eb09,0xcd97ad2e13c00af42e,0x20cb70a40494d4aa,0x80def5d4048c2961,0x3172d27a0538d681,0xc7f86a40488f027,0x2b1ef5c6048414b3,0x15bdb0420538d688,6735361896135022,0x5561aa540b96e,0xc91282c2969,0x1ab9387a0460c699,0x930c6a540396e] 0x61b4f27493b4c0b22bb44a5e1130778c773856e2a1b61cb1c2bca9b4a5f6e4b9041afce65ead595297a88255087e2d9a61c4b6e3a7359611d26bbc8d64599b7873db4ed8aa042ffeebcb3c29765ccd78716394050b8777f137dc64365532a2eca2fca2de6183f7d8605e2e201b63880404608b5cd9c1869fe0c139988196562022143830293668b8a7801574e280819b00c76460501d38045b4e902a7d882c8c6505ae58a0f60e40a5eb8823916312ae98625e3e0094bb8a589260042d99c0f8a6704f3c5a51acde00044b801e08600c16093c 0x32b8101f3f7efa04181060c1810a7bb1020c17f0214082fe040790027c101fc085021417b0213f7f0000f1024c59e7e7b297652367d10843101e3f810613f7efe2437d043991020c57cfe03d8f020c07b039e5901fbf7ef9fc08302041830a901901fc1830204081020c080fe5b1901fc08301fbf83020c0830022309)
(.cut 237757709149
(.win [0xca3d5f9cdf437f461da49aa724a7600a297e,0x47e17e4a8a05fe0c073bd976ec4b8097a,0x76d39759df6d381375f010580c550d68a,0x5a9260af9a4a74300cb227ff4984b404f9,0x323b12f6f01e96bee9020c4987854ceb09,0x4b55502aad582dda15d1106b6aec200af42e,0x62a5e92f9cd9f310004c6dfe85cc200af42e,0x60c05ecc62ff3f237613107dbfc550d681,0x2b0832818a98570ecba8fdc6c0bd7,0x26a03bb3beb0a1fb32447a119144a0f027,0x9120e958ff25da308f3660d37849c14b3,0x1594789da1f3a7a25bad41ee018550d688,0x31c432a8d2357a274da1d351d1c4783961,0x616c36a1c6eba7ec061eefa83a4478396c,0x325dcafb19d036f3c6c7ad7628c480469c,0x1133a51e3a44979c7a9c98104096e00ace9e] 0x1a5ce446b809577d9f1ab2d422a1156f1fe3686dcf1e8b54a03672f9565e274bd1aefb0fb73b43394773c125e8294dde174ff1dc954ab9f7629117726320e915cdb3bd15e5cb2fadcf299f2be94088712d48d7dca358defdcc372c08e1f8698b575a1c38c07d641974e423ae07e39a61f359391bd3c881cddc229c923cb747a72ced6da3fbc1fc5b4afabb11c44b95750b92202ba27532f82ad89e0af8be27689dd0962ef33ff4e5615ded202083d5794bc1932dbb6323a829f770559c0c814f3b5b59b3b69ede6a35805e74278b7b0e43e96e60c7b7c36132566b04fcf427e0b789af5fa587aca30fabc1bda531064f0cecdc19b076223ad65463063c705543d3f92cff7c4eedd582ad9ce1df960aab5f1513fb033959c7195149fbe92b79379b78716066f23f4973c4d34564527cedef17e5f1236ae091a8bdbb69163d144d476860b37b6e69a3d25681b2e5825cb45f22bcba129494765f7b93adb1950705a280771be20679ae216e5d1ea28e45d357c78bb655622ed9eef0873a8494cbc8ececf755321959be3bbc0d1d1142b365c9cb116e03b42617ee0ae23410326d1b382a236c0250baf18f962f1c244567cd29a31fc84f628213099192543326b5cd383901d2729829110ff650833586c3a1f276f062a4c8be233ed631cd238f3522b64fcdc677175c90a5d26d1e467920a91a2a7f21c0534fcca6ad16e39b26039802322c2743bb13c1bfc154d67002a5817661c49072d14bc3840c65ea4807ce4d5efc564c640032d0aadc9a932611e00838c1e845bcedcb8f022bf2268dd4ace5eab530689ba2bdd3a2500257fe9f7d83efa06e9912bcf00f89dbd6ddcb3926b0d49314380ee1fee920e057cad53a1a90d2f7abb041ad3092cec67660719a2769e03d577c7c309ba62c0cf6b80bcf3ea536334c641109bbc1e7ac5bc593f64a59c22e0496cb829c40bd837db28823360e83dbe62bc021b179ae4d08bc860744d2e987d94b6b8c5d2d39 0x4c199d695ec866f3e441f225da25e2226247202e01c0e42266e16db588aa8889a976760715c5fc9addcc1a33ec062221d9226d6ae0794def305fa1a992d450e8869b97898a6a7223e60bd1be40ca146da03226de2a32699580ab60cbbe5dabde87b718c88997b756a66c84fd0cb1c1e1cc39fc449d22626e1d9de658fbb5ecf595e44fa002afa48678887899aa81941ecdeca3b325c528789222626de22a19c13e96f3ebc5619da0e385887a5678d9898982fb9a1f176c3b65a1e01c219dda2626662815e366cba570719f2dbcb4878a8a958a7781db29c3dbac5f55462af0b2225a29ea26560b418d)
(.win [0x13f7cfd24a7600a297e,0x7a825c55c4b8097a,0x572fbbc784b404f9,0x60931600854ceb09,0xb610b98aec200af42e,0x89fd9012c550d681,0x56a6ac3744a0f027,0x4e474bc8849c14b3,0x26ad509054ceb03,0xe7a3e0a5dd400ab96e,0x9881562c4783961,0x94eb20128478396c,0x2be9174fc474469c,0x117d3dc1096e00ace9e] 0x5eb627dfb7f2172dea6eea0fab8756749c0c603b50264e4a9aa6e1682d6b21054cf04c0713330020fcfe7f99ca69b1aaf7f5a4b14300c276cd35d9060494b31cc1138b59bf9e1f6be101bd510866d0e55d9c29aa7e29a4ffe723801cefe7df71b2e724487d3e5a7373882192e304293800f9d620b75d800897867440bc1970901660c1c359442e1e21611380274aee8468e5830bf5264d8843905d83e00bd5b88025fe8061a7fa935af6b094f9980a0d6a0213818709a7fec5196f8c5d15e30c6f9a22982e00489eb831217a60cc16093a 0x66ac8217de8217e082086084029482d7a0e977d249a96b413e788218df82282486279d7ae73c8218218e07de7df86179e15c81e7e08207e08618a28068c08208608637e082281e7c5fd881e86381f8208217e08010ac81f89d79f82586086087045081e7df7a086086186088bb5082185f8228217e081c8075f881f82282285d8227df800f4081e81f7e07e1861862889b1082282082085f7df7de8124c48218a28a07e18207df742428e)))) (by decide +kernel)
theorem c254 : Covers s254 := fork s254 237791263453 (by decide +kernel) c255 c292
def s302 := a s301 238059181789
def s321 := b s301 238059181789
def s303 := a s302 235614427869
def s312 := b s302 235614427869
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c303 : Covers s303 := Rapid.close s303 (.cut 235610233581
(.cut 237761378157
(.win [0x153be52f12400a14fe,0x9bb838139c00a14fe,0x395c304a7600a297e,0x924c924a7600a297e,0xabc81daccf9e,0x504529384bc14e1,0x4939b519d200af42e,0x2ad9ab6aec200af42e,0x29264e38550d681,432730278871,0x5a108054ceb03,94866659610526,423896590061470,870189412386750,0xba07dd8807be] 0xd27a20ce3aeba30fce775e0d4a80a0936e0b89d6689ba87eaf30ddd86b2aa47bd99c1f54545a34178aead79afdfb8187599d73a30e52495b7bee613065650211eacb1af6fc75eb80fa5be1180bece3967e4afa457a4b7d50ae6adf864ed50764e6e155c82376640f2572539d4400785b1e985b5e3c3f82aed5c42f8fed58e68e9e44c2cf024453f09411e78339be0c63abe4724dc1703acfbe5742e5293e5c011fe2cc77a3a0bda2c8d9481206ba 0x8c90945cf94e517b1b0056216d4db25ddd0b0da08a4254a41928360b8bbd0c8420f7c231845ef881d907b9b29b9d17ce1249f20e7c5d07c5f2942245c42107be0f7c21284813c8422e7c6107be2f99f51094a0e7ca307b6102442108c651841f07bdc06e421093def8c2508bc1c20b)
(.cut 235882339037
(.win [0x146754a66ef68ae8aaad97249eed3007600a14fe,0x2e0b8a5580b727c4f43868b21630b3a9800a297e,0x5f931482f436f040732baa92575ce04d0097a,0x136326ecb137841b4c898111198d1784cc04f9,0x5fc2c99e9c20b916044b503a072ed505800af42e,0x51e175edb9b90b2d214a87e66993e04c4d4aa,0x10ee205d69f3fcc602d95a0475ebde04bc2961,0x1009519ec4bc36b178815d86e4d500bd7,0x1256585dc69d45260066c36fb55ea60494f027,0x1bc24869ff4543d0841e4915cd01ed8564eb03,0xf027b07f7642ae9bb821e467245ce0494f067,0x5a2311382c1220c973b743abdab440007be,0xcd2ca4d9d22643302a3d05c70cb5f3007be] 0x25cb53529b695d9a8091752bc7fc657eb8f04f629beb3c2fc270d600e73561478bdaf0f32cc571ff51029da2f211fb7dd797039744621ddbbe77b7260f6c1c8de2169183e184c49c239409917768837ef5788875790f22f32d011c7931534841109a8aa8283a9c537648e719a8b07abff69e911bc71da6e538ffb18b433dafb1a87a36c828fe33139982612b10b48b8b93930cf5355bf1bd055431723e41ec5f4ff50bf126ac8ff5d7ada01a7552981bae51db42c8f057e4342da13f725b1cafea55f25f6e7db3d3d6d2598562ccb7faabdadf381f462bf28e1472cd53688eff99ca68377db6b1404052a1297ab067d2e363acf1a4c1dec8c4c6f3102b84cc203fc7a24a173c0ec38bf265781f14c11f4e368a61fde777a0eae889f2e483d70b6ee4adda97c2252b5da7f04780ac05e06f1b8cf390980fd986b0d11531b243d8dd432d76030e542beff486b31eada9d8edd8b02b219686a2e459ead42f54c620cd32747f6c4915593676cda27eaf1f8661e5ebe4962f56323cb8d3949855e862c4c9ccd9a77f6036e293372067d84450e6c21e893b84fe05ccd75ed7a4f3490b6db1c42fbd7e7a876116c80a9bb0810f39a08daa6b990bbdba2855989a914f708e92c88840a33c3dfc10404e846649b41e3fe2498b2bc64d5b224c9e879140f3c6fb03b1496b49f208d8f15bda2cd759b44842c636806392825bc1f6f2cc8c2ea1c94698122282b4d8778917c71422483eb7449e74a62331b144bb93a8683d1242783029b4f25d693a3e07cfd6a7b2fac09e9b3ccd5a02f4e7fa68e3b1db9c5414577c81a9841a24185f223b003d955e9e8a93d6da70b06064be6845549fdb7a09665ee136db346d00a56a4ea1cf6d948f47ff48293920a7c680aef7abcfad53ae986a228b4704e4675ed284191add12c956240ddbf4166ef421b8d4cd797c427024b17d67422e9d7f3be3247562621609f77bfb224e3db3362d9c28e329fdb1a17001618b5c343538f08a076e68169fab22cf86803a32747130c42a2001b22a79ff71c7d08e7d8b00ae959b65967695c77a9a16d3787f8c6cb2dded3ff75a65bac012003d7bbd8a6cb4499afa2d52022ce4d4e88b470d7d54db8136fe51118120ed186e3f7b5be3d815dea599803b098dd20a1ef1a42a9aa8b5a5303b391971b1772a8deff4d71ff6c838d32e7815b7c74b807d4011b162417253a0908c2f1c3ac6e734ec925413f14ee5d6d7079a2120b5ea9a3fcc6c33be 0x3c0ed29bceda4512f651a17a10938f0cab57d00b93ae0d2d985120467051e9a48674a9988999903ce8696c5e743400711107b1e45e346cdb4ca205c24fd493e3ff1df9a920783e219dd9eea9cea45ca4edba65eaa7327c494ab161132f13330f0d0139d5536f146ade656fea38e60887887a8886a705448a276836d034780cdce7cc414bbbcbc3be7639eaf7f5e9feef92aae33e8de2221de26625de4a09debc64d0b7193a0c81c1c110cf2d0f2f5512006425db3786ada4e192db21f087759a8898a690cfff6b25bdc3aedad76e9b148434cbbc4bcc4c0fe99567a24712f315554376e622ae6625d9d9dcd218c)
(.win [0x455983b75600a14fe,0x90611f84d414e1,0x38d835604d0097a,0x357ec7784cc04f9,0xe2f425505800af42e,0x2076f6d505800af42e,0x428537604bc2961,0x3c494ca8568d681,0x55c745e0494f027,0x34efdff84b414b3,0x16836f58564eb03,0x54c515f3007be] 0x1b2817e908d56fb73335d0a60439841ae133bea65243f8bdf6c3c7b97d6a9e6e89eeb0d1a7352148d208f464ffbc2e9ca0aa95fc68141faa4c3f528c84474edd5f7681a568728103842aaec7116309d7c857d901d6c21ccf317fb20d8bd476fd20106b30a79829cd9a167ac50ae3e68193e847180efdd4437e0255768149a415ed60a486380cb20d0d98670c6529600bf7396e380185ecd007e40f1f00be1cc1d9c60917eaa1ab0108780171fc35e8e034a700a12073d 0x2e416891b42af5bc5d4002418a5ba4d94a747601d0425173e53945ec6c00a841ae8464e73e348c41e4420f7c6518421083ad4042107be118c22f7c4308418c845b46ba4eac407c429353274a462a5cc04a42307be1073df084c93841cf83def942328442d442118ca3083e0f7b81e20b)))
(.cut 235912214235
(.win [0x4fd364af6e3a383cf4ee00a297e,0x5faeb84a6e2a055d8ccf9e,0x126b1f354e56615ba84bc14e1,0xa7d55b967cd37e2d44acd4aa,0x20772358d4da2b6108550d681,0x9b7f5dc15c87cd22447cf027,0x3980f5e354aec19e4849c14b3,0x169028f9f0fed865c054ceb03,0x322f589120ac92d3b447cf067,0x358bcc77a6b830fbfc47cf068,0x15419003ed756d9dac4f9e,0x1833905f38a7fc8cdc47cf048,0x2873986b4444abb40798,0x3c4f5c5401b3f39c0b97,0x67c8d008cff620f40b5a] 0xc76d35417e5c31da745b5ff52c523f76ff5233eb9f57c9d39b22494db51b22a81194cdefe04ed8f3e704e2065b1290805ec9f11edb4ead4111403e15483e6167ccaf0d8bb5b79df08d54e0d3014fb6a160380db302f9f1deb492f3428d190e998ad301822a521ddc230e64db1f6caee7f891c3050fb98750bbb6fc26d123285f609d3716e597a36819387afec8ab2370e0faf654c933e42fed5600c8ebcff8ec89530d1ec6df36e060fb9a9e0abebfcb49767f6df5563cdb02c3229881f031cd0e66263f405595ff16ea9810809c4ecbe82c791bdd820a1edebdb2300719ad2d72ef27aa5c5ff567d823aee77f13574e7174dd6743f4c7f1f27417da0326991fb21039a0bec1587ae98d8daec800293aa98cd7f323a574feb77a3a982032f715bffd6622266907ee14a63ff0024aa58615444b810194820683d7dc08f5ca80bd079ee04c206dcb55b75f0a0c0e23f9745459c9431f618eb531c271d065ee2b7ffacc444cd20fdc294c7fe002f4c6612f4a57063d72a02f41e7b812196d9de89f14cc0385c0e3466de5b1d4276c954b4aa5c508a839a19bc53c481b53d09b8df2674109b8c10ed5f097c5441c7778a6cf0e000b8306f50a3d6983825bf43fb8d1ea60609ed35c34eef8584ad54fac09d4a7cf0e391a3b 0x370f6a1b4ef4049a39348dc0b2997237073f11ecdd4ecb0957214f408f8c4b2491c8e5a2a5ad5bad8531246e5b2b746e104)
(.win [0x6b1b0dcf4ee00a297e,0x21504e73c550d68a,0xb9008cc84b404f9,0xad88376aec200af42e,0x163b2e8b44acd4aa,0x1114f1eec4a42961,0xa0ff9440bd7,0xa6d4080e849c14b3,0xf49bd47054ceb03,2287741962168,0xab7d8f8c47cf068,0x35c3196cec600af84e,0x4df4cd798a600af84e,0x3be924a5ca600af84e,0x5d1e81dac4f9e,0x498bd9dac4f9e,0x5695b6f9c47cf048,7769320851352,5173939095,8590727580506,0x6dff48b244acd42a] 0x70a01540c31cd5e8927669ac9276da082b3c20ed44f0e4bf7f3dd0154e90e2138bb296875d776314b2ebb6f271a3bea5f50ec0f7fcf8351909b68c2148c4cd28ebbd990c44221c7a4abac19c0c39f6dba143ce2895add6b3c2bfc15a4b5679424c332f5b8f31ae1cc6efa8adc1e79a0a5b16e658a0d46bcced156bc8ae5ad0423f3bc4baa940276b216db840e2b4cb9cec610c1608aa 0x3d7e420f7c62f7c2117c4060a425074dd47420d9380db2431c9be6aac1cd2b001e6422f746308bd8f844048842108bdf193def93c430e41f08c20f83e318401aec42328c1f17be0d842472042107be118c22f7c4030e42717c66c6c9d66bc1aa84272949f0945ee82c0b344252941f0635ee8480366429353274a462a5cc153641ab8320f9cdef9542b5c41cf8ba0f8be5284400e441ef6c65084612744035e41ed4b99c6ce46bdc3748421083e1273ded9480c2642538c6117b9ee7bc0ab4421093def8c2508bc130c41ce8420f6c6358c4b97241f08c1ef8c2308c007a2420e7c2119460f8bc26216))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c312 : Covers s312 := Rapid.close s312 (.cut 238059108203
(.cut 238063835867
(.win [0x5c5c34f12400a14fe,0xa92b0f04a7600a297e,768969625367790,0x3401d79c84bc14e1,0xe0904bac4b8097a,0x1fcd2b42c550d68a,0x722fb10584b404f9,0xbe36348854ceb09,0x143749d8aec200af42e,0x225460a5cc200af42e,7987630181335,0x12e5c866054ceb03,0x2680191c54ceb07,0x1d13a21c086306b,5732309438355,0x146ef13632d9f88f9b,0x440a4af9b0200af4ae,0x7e57a0a5cc200af4ae] 0x3042d6e37c57350dac3a6bcda17a6a26b2ed423eb3cabf41e2b77bbd3c1a2fdd81e8cfffa7b3aa8ab1654590fda7ec98bc46ff427214a504a637daea6bba534a4926ef7f6a6e8fe915837436a9593eed2547b209489e7af28489890a43d6b3c75a6f5ffc8961007c64470eeb4394239f2831fdf88708525e18050681c37931cf7d339ac8a101f5441e0610805e45816fd26bfdb20cfc163db513841d3b6316b57900c63e3800478209c4f38862f8060b7608c160932 0xc22109bdadaca3683603b4109c9f1749ae736127f2484e538c21183e0f58ddc41ee846119422d93c2ec2107c22f7b26c9c6593890a4633846117360dc24c8420f8be71841b08031a41f0839f183e30848d5c2108c5f08ca1273de17f908c20f7bdaf84633290c8318d6c9f49ce4f985a842717c66c6c9d66be71321183df0839ef8426116107b52e671b391af7048c84a108420f83e0f88a20422f7c22ea42146bc20210)
(.win [0x138cd9b7abbc1764cd0a9e78704a7600a297e,0x537ba4ffcbb7b0d6a3ecc8a41b84bc14e1,0x2450b175a6f741b8117b4d2f7dc4b8097a,0x335cd7b96b5799eb9403752441c550d68a,0x1eb4813ba2fc3653a8f1cf4dd5cc600af68e,0x77d8c3d332328cc048960c13e784b404f9,0x330210ce919d0b70c55f6eac32854ceb09,0x1c82a16253dc3bef1f0de3cbd8aec200af42e,0x2d03ee9c7652db5e23af5841d5cc200af42e,0x41a71fd1e32d60f8889d243728550d681,0xa18a5982a3021f6f3f0b73f240bd7,0x84becafd88c4a10d4c92657b15cf06e,0x56b184feb693d5ad525a2c6e9c086306b,0xe1468da6a8de2d732886ac5de832d9f88f9b] 0xf0beedbe06f1fe9d976e83303dbd1b98e34599cbf643dfaa976b67a47e4e1c1676727183e3becba319ee2b16be072a5e0e428eae0cc520bb885ae5baf7a1deb0a30314d2080ed2745a5a2f057f5e20dd55fedebddb245d57a35323db28e28c6aeedd3d9d40a4035d2ec505fa0424a88c8d32b21d6c0aad96dc96a1f3086aaba0fe12b749c0f8fcd1ff15f34e893b9ed486613ca2910dab3e420acbe0b751a71032363c1f6a313f4f0d62348e744491adeae098d0089eac5e3a61aa763efdf41ded86e32f5c140ff14f5541af6ede3598159543aa40628bfb0f043919edf0345fbd9a5bd2e041e0517507ee96d318a5508258c1aff265eab99a56fad8758844721a6ea220ac83b2d4a267f55912f39e5f84a368502909034f5405ee343f31c1b1e4fa7502cebb9378546ccabd2c53108c17ffbe5dace78bc950f21a1b8388bd80865b315b4995b6752ebef9e7de26cc7acc58a4f0b6fb4bfa707f9ebfc889ba1ee58589c66fcca0f26d1eb0c11fb628a7a036127ca7624c1a02ca209b295b5bea4637d6e46f57f0c7f56df25381d732dc0a6dc20f5cc7d9e4c0cefaaf48d6c433ea07543fa0c3f35e259ab3de55c37027b20832263ce11df4874478637a6a38feb340c8595303fc51bcd1dbd06c30dd014e265e989040aaa39e49bba2fc94df28131340fbf2e2577dec6a67bc1833748a40497ce27536fd4773ac73006144fd0dc72531c4f9a536ed4965538fef9f05de3d9308a654dcf6efdd4e51921a300a03ed5edceaae2e75ce21641607dfd7ae0b7eeb67157fd62dc7e0ac808953dcaab73aca1d5478142eb747667828aee195fe04c09d7d9755d0ca0eb006ce7b0b93a828c8b71fc25820a03ed5edceaae2e75ce21c70430aecc8c919f01268446592a7b7da86be60e4192e71f8b82615c7d5a4195c66ce27b38c403dd4fb541ba08e8a01da0ff221e1957b530bad8fa274b618037dfd895108d4fc44bd790d20628126512dfd5d6647bbf62907ab7ca4918f22e239b91b08e769733f0dca8026c9adcd80075bee9f99e03db18fdbbe6ab4c5e2cbc 0x17c2d23e1e33570ccc5fac45d3cb52b32c52358b98231e4159be8b2d622eae62261e1cc5daa81ed784a0004c7f77111552d0c6f30f4c6d6af5472e8045f690688c99b89896585771d5dd459eca4bf7b2afc44443b5bc3b4d0b684cf6fa51557981c80c21d9dde1a62a6c40879851245d72697d703113556b2caed4db7587a52e6c370bce431ac8899789a8a67720f00e64bb138bddb2073a465925e64c91d9f8e83563d65eb849de1fe226265a6659698b218a))
(.cut 237761911531
(.win [0x5120b9a139c00a14fe,0x2a410f04a7600a297e,0x19cd1924a7600a297e,0x5427d9984bc14e1,0x3a8bf2ec4b8097a,0x2a6b9bd4c550d68a,0x7af0914684b404f9,0x188770d8aec200af42e,0x375988a5cc200af42e,0x355d6b1dc4a42961,0xad6ef188550d681,9796653419479,0x13447516849c14b3,0x30536be0054ceb03,0x453b28c04a0f023,0x2f49cad1c47c0f9c,0x2cfe05900478706c,0x40ab29d97ae00a8f9e] 0xfab5cfd2f838fe05d82ad0e2abb49ad2e91fe18318d6595129e3521f7a61a650914dd874e6b521a8dcda26acc103639fb03f823aec96e106edaa49e193b5de82a667a48bee9c7cd62f5ebe7e8af5125c131bbc315f9ca1497d603e04e142986b061035d9d62159a064b8d9a7cfc10fb8c001d9c91444c6103ac0009ecd21afc00082d11e08d2067c6f85159e001cea71a168818712edbc04de9c2a6a3c902b8c038d7c10313660cc150831 0x4bc906b1f174a0f83a923df241ef94a0e8c1f28b50db1083e0f83e118ca1107624336949d08bdb16a52e2107c2309361184e0f0cb841af7c22d7c2357c8ba5907c20d8460f93df31696425484a11841ed6be0db909ce2f8c2717b5cd1018423294db1735ee93802310395909b637972523276418c6b64fa4e727cc060908c2307c5f07ba300c924272949f0945ee82c22610a4d4c9d2918a9737c6041cf8ba0f8be528440c2907b52e671b391af7099c41ed839d27ca0e9cc22212)
(.cut 235916352347
(.win [0x3ec8411e04d0097a,0x4d3e5c430568d68a,0xc4bb54bf84cc04f9,0x3358323c8564eb09,0x1e6a336d505800af42e,0x6740d0de04bc2961,0xbdfad400bd7,0x6b3c7d1e04b8f027,0x8d8205f84b414b3,0xd8c62158564eb03,0x37e73eb184b8f023,0x77d1c96304940f9c,0x5a240ab18490706c] 0x1c022c339861ef7f5e01a45495094c29723c4a382b4d8568ab120c50c33d6e8c6f07ef06ec9abd17a253678e79472ba98d93a3c6219d5b0f27c13c33e6c51c7c154912e2ed492a8c2a031924d6851ee1cb68198cdb3627a68d9b5db4dafac3d2a9c8bb15d510621f748f834292f932159e1ffe15e3a9f5f110ffcb3d6a5716b1907c65b406aee7166838881f794479637c1a859ceb7a13bf8c16bf6283b7438b2e876a0d167a20972e0037e9965c7c6c0552f825436618c160934 0x571842108c22f946118340fa9093e948290f54e8f133041ee7cd748362fab8a9b90631cf83a119da52079a42109462f9c61282c02e907bd48db2957d0d70a8242986c1d7a9f09340fec10631ee7460daca54395642307c1f1741cf848e15108c5f07ca2f939f00d4241ee845b27bdcf9c45ab908bdf1845d1736323028425484a11841ed6bc713909ce2f8c2717b5cd339e41ee7bdf0746128ce51d108ca536c5cd7ba4e3d6c42308c1f17c1ee8c00e7907b613745b17c68f587a4272949f0945ee82c45390a4d4c9d2918a973302a41ed839d27ca0e9cc22215)
(.win [0x20d0f0662788e0bbda5f800a297e,0x29b4fd4476f5861ff84d414e1,0x11365cf9d627f27a9e04d0097a,0xd01e563f1a30c6f030568d68a,0x42b7a9c4142f44d4df84cc04f9,0x86a26597ade0649dc8564eb09,0x49a5e8570491a6325505800af42e,0x90b3dae77138627dd485800af42e,0x7c490bbd22882bade04bc2961,0x3b7d90073d1505200bd7,0xf382a52112d72f2bf0564eb07,0x1757318fadea74d8c0f93,0x9b2736c91e8934e63efe00af06e,0x352692e1218104519304940f9c] 0x36208603ad9dc761bf663dd6afe8d471cac2c18d6343f7ff2e7ffc29a33acf62b2c0b104f9d52df56ccd995f79ddd428399da555c4e5bd287e6cb94f27aaa03adc639a710505370bd7756de1a61ba8f85b4f596797854bcc39c41a8e9cdd51133e4a123754ee6c95f3cb7934bb5bd3e2121ceaba07d0820d1a535a6856030c92b3c84f88db43f2bb25ce0d808259c9d023a2264c3d92fd8c51d11c111dcf84b5e618f58f688b027af92ebb81b899e7ba686e24bc5eb2c3fc86bbf966c01e992775e9aa8e77d6382465684e3e2b8fd46b647a6b9ff3b18027597837e4c268a827282a6ad4981d16e3b33b92bbc47ec3f5a236143f3cf3042edd27792d6cf4cb51f44fbc0c546bb81a7f5c98ec43b172d891dc249338f0214719384c4f50be36733127f9a7b6e898ed2a3f26ee8e67ee7ded7652964a4a0f00ec5a78f80cfff9b212ef979d42fc50c2022b2bba9853cfcdf454fcc7ebf268b253271f1a6ff78a4b0a7596dd5acb5689fbddf546de3a355df069836e1200404408bd61ade0164e3e7a4ce6d6033e46de06d77b4b4087d51e2c259edfc890ccc6412457ae4b62594556ebdc7513a2ee11a3e7862342590fc1bceac0726be773ae72b6507aa9ab401e35b861dee25dd1f223801d2a6aaacf63e29e2e51a7a8ea064d9637c909f6f28a358e2be616de3767e0a406303169104238dc292ae692602c7334d01e31020609aeec10303c782594f15cb29c6563a2af333cb02721cd1e803191e0dab19421f12a92a50c3d1c42 0x16de1e86ef79c010842308be518460d03a88ac9fd40d041ef5236ca55f435e5395e68d911c2108c5f07ca2f939f062a72432142b244231846308c5cf83872204)))) (by decide +kernel)
theorem c302 : Covers s302 := fork s302 235614427869 (by decide +kernel) c303 c312
def s322 := a s321 235610225389
def s323 := b s321 235610225389
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c322 : Covers s322 := Rapid.close s322 (.win [0x1dc5b0e0a800a14fe,0xc34b52e0a800a14fe,0xa03158e527f40cacf9e,0x1850c15427f40cacf9e,0x5b5f6f851ceb01,0x95c2b4c51ceb07,0x57258c40860692] 0x82ab752f7d92a968a0cfc2c8a500dc097ffd42ee355f7a0be6fcf57021985a40d63efebe77d46d92be581587ad3d01c44432b15e2d339400be51a0ddf4311d3aa25486a289a1ad1b226996afafa6df6b7beb0fa6d9dcabab09b33cf5bd1dc93d8a0996327d58b5808e1116fafcf91a84482689d380126e775f02d8cc11f907b8cb176b5c384e9017785a6cb1f3f249bc428b1033ecf0f971deac025371c3cc22eb28218c713fc0eac0167b044e2c143f30d5c048300a0f05c3 0x29821e21e5e2226242e22a66a2221d9d803222aada2a29a506f219e1ddea26a247e226e1e629a1d9d662262262225de1c2c22221e299dd6a80f2221de1de22a2840221de1b0addb682c22266a621e1dd89b219a221d6676644121de6225e61aa01818c) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c323 : Covers s323 := Rapid.close s323 (.cut 235647384301
(.win [0x3475d793a8c00a297e,0x14efb5f93a8c00a297e,0x17906bcd88c00a297e,0xebc13fc604a414e1,0x41ff68ce0534eb01,0x8769c3c6049c04f9,0x1956bad2e13c00af42e,0x363e1ea40494d4aa,0x33fdfc7a0538d681,34861573737431,0x650b005e0534eb03,0x16250b4d612200af94e] 0x73375eff9df509fe066a43c83961e3cab277c31adb83d38410e1de597ccedac42be04c24c279455a1d0dbe8f616422ebda62b9bf41dbc6a07fda8185aac4e06b8b5afd252ffd3aef6c1c2fbe7c21bf1c5b5a5601de527df71349943c1f767aaa8bfbe75c9c28c95069de851487d85f835db1bfbb593729144a3812a1e558642033535fd64e556c6d235a3490d6a9743477cf9113f06bc8180c35da471e8738fbc76ec9283a13eb4c240b2c03e15cc6dc0e0d7a6f4117197707231f0ab83b0029381acab85908170937 0x359120d6c61453e0eac22337a41ef83df09c2517c594d8841ef8c21184210795cf908c9b45d22fabe0e137a20f845af85a2f7c2003ae420f8be4e849f17c03cec8526c4d6539396ca4972906b5ce8be108ca341dd420f845ef84e107c6156d441f083e2f84211844c1c48422e7c632845ee89287108c210845f07be103de220e7b9f27ca0f93e2013e41ed4b99c6ce46bddfb64841f08be3193df1787071083dd18c61383e2f2bfc20e742107b631ac620a8c420e7c2119460f8bc24212)
(.cut 235912214237
(.cut 238063826779
(.cut 235614427869
(.win [0x37b04cf148000a14fe,0x4b44253c865200a297e,0x5fd20ee0cccf9e,0xcc60ed02c4e8097a,0xfd35caf304e404f9,0x1a81849ec5fe00af42e,0x99a2b90c5fe00af42e,0x4a48164a44dcd4aa,0x10200adfe0580d681,37148826536919,0x2019cba3b04cc14b3,0x6d670edf857ceb03,0x3b87f307df8400af94e,0x252b5b18bfe400af94e,0x19fd5368144dcd42a,5150420144754590] 0xd5cd19e98e8c5743e3253605e37374d5184742e369a1b631b9bf620afff844214acb23f0a982d4baa21a2ab6e79eadf5dfb8751efc41a438042280f613fc1fdaf98998b789a88c2e44669bf0495886230bf181ce1510a0ef8118dbd4b228f5450d15b9031663b76901afc570c5588362c16e86e3c181ecb03d31af98a6f1947fcef28b20fe0856cec10672d9a71f1f48a41e630c1809a7 0x73d081d75e91896482672384e22240f3efbefc30450430c49ffd208e48a185e8607e075c0223903ee3ef42e4f04713d0002108268564299699df597a856b440f3f03d236fc324cfc214992079d9217de7636e38df0b2490430451390c70bee40fa7d6881f7df81f860821821842fca40f3d1bb0b72c324104201192079f7de85f8a186282107fa903f04103d1430c0f430896c48208607a18227e079f842ac240eb8fb71befc10470ca10732079fa6479b76372291c0484103efc103d14103cfc3087ac482179f89c9208a07a27c702c410c50c313cfbf042f3fd91e2081f85f89e8227e17e079ef103aebcf42fc1043143227f3081f8207e17e0820860840518410c51b903d240f3f0401235207de99f81d7a37218dff4a590430c0fc10450befbf04532482182082085f81f7e080145a40f3f03efbf1410c50423e442081f8a179f8a082085e318c9041040fc113cfbeec5100ce08228e186085f79f79f7c2629d)
(.cut 235878595421
(.win [0x2598eb1b24400a297e,0x152453cc75a940cacf9e,0x132356be0500097a,0x119488ef04fc04f9,0xbabd07efb400af42e,0xdbcb3190598d681,245811907543,0x75d3b0604e8f027,0x2fe482f04e414b3,0x16f7a6f04e010f7,0x143d714b79a00af94e,0x3a088cfaf9a00af94e,0xe16907ef9a00af94e,0xbfc754604f4d42a] 0x5c7d0f91ed33ce376a2051437a554b55bb1bc6fb1e32921904d35bf715a74e0d1b21a7e2290afde31cabb670545b33c52debc6d7531403ce8bb97b4db238307484601f2f924ec1375b8b2892ec50b47f55d41b1035248a5983833969847b668be90d446e90efa26f431191c01ff2a7b6ae861e6c71f704a8e28e59c526ad8e040b2c5a56a0adec503979a3fa7882746b82ae8c6814d961e8b0c429601217c70e919e265714fa5e28df9c621859652b310826610c1307ba 0x118208628636e581d79c85e03b88228196a29628e16dd9c146206dd81c7619248228a308d081f8a28db8a67a179f7001d20a5b32c56fb5bcd369f06448227dd86189c81d7e08bee9207df7e07e182086086106408207de81e91f7de7618c10f2085e7e272482281e89f0ae88228a28a37608207de740772065b85d81f6dd8649a602b482182086081e81f820810ae2075d79e85f82086286402e08207e285e7e2820821782028e)
(.win [0xf7cfe8e712d4200a14fe,0x2464a4ae13cc200a14fe,0x398d8f4a91b24400a297e,0x238973a53cc75a940cacf9e,0xfe3befff91e5a940cacf9e,0x4773c42f7e0500097a,0x802a32ef6f04fc04f9,0x1df28119550594eb09,0xdf8bcd4230fb400af42e,0x23d5f4d4430fb400af42e,0x67381f507efb400af42e,0x44443b23190598d681,707730734582743,0x90d9c601af04e414b3,0x21dffc2c6c0594eb07,0x1415fcb772799a00af94e,0x46d83fcafaf9a00af94e,0x19cdb21ce7ef9a00af94e,0x6f5f9eb54604f4d42a] 0x5488aa793d304864bac6622cf344f4bf2c9f688fb5c781476f6ed2e44fb1fcec520dd1212ba02c11b49e82278648cdb36dd4e3d0af31cb8d8f01de0e21ec9e6b271385e4aa5dadeca26fa4eedeb2f82d9d5d74838c7089a9a9811c9aba76ae5206752b466cb590c3b7db240fa8e4493d3d6430f7b0195441d47fedcb117badd0c165f71a5be308bf0ef3f440f0587701521123e1176f4ae607b4b71fa59bb10b01898a6718a1f0ca3 0x236a24080ee6cb8ac5a40791e3b7001651080d15cdb0b9cac5ee295a6e018de8101f4492fa2b4890e1497ae406aa82203f850a1bb8519f417cfde0090af840810e4bc84de44a7911eba002cca0811653d71122bb86d9e3d8a03b006101fbf7efdec28705fc08104010f3c203476edd3d89160c68b0a48178320407ef623c86f214a77020410085e6c80f5d3b7cf63438309e418c047e4a9021417d0a0c278f60be810000e19120407d09fc179160c082f9f800c9804072e1f417b11bc16f163c70995d38810a1c186fa13e80f5f407c0991c0101f3f7efdfc1810a04183080022ab205fc4050d3e144a61345ae00129064084ee0b4a0eda4d750e04700dbee880f63427cfe23c7cf9fc28409035a901f3f80fa23b7f062467f0601432a203f7efe03f83020418106080b63d4407d01fbf83020388b06041022356880e9dbc7cf9fc0831a3438c08e94190203e7b01fc37f01e3f850402b19620397705ec07eedec1891a310a4866407af5f3e82fe040830a0c40386100810604081020428101fbf7e0919129020c380fe0c084fa03f7cfc3831b)))
(.win [0x168c46d3007600a14fe,0xe79e9bda5f800a297e,0x1f29144eb250540cacf9e,0x3d51216e04d0097a,0xb0de51df84cc04f9,0x9cdbc1c8564eb09,0x718f825505800af42e,0x1719a96d505800af42e,0x2a53684604bc2961,0x2fc03fba8568d681,8272144763863,0x1c2daaee04b8f027,0x363d51784b414b3,0x4cdc1ca70564eb07,0x3101c8608568d688,0x6124152ca3e00af94e,0x5a276dd483e00af94e,0xdecc725483e00af94e] 0x10cec6cfb72aee94ce6f4712d7d9784404d86068cf3bfdfe5a7c6fd50dc7f1b4bc3a07040f9f107b2fdf9a1b780ff74719a00c6493505fc3a701c6f108ba7cd0474ffc41fccbfb692b77a1f108c87fd8dae81023f9940fc75d0e3a4a3bd125926d7b3300a1168d5cd652e2d0c0c8373563a6f0061be1e5aaf2a494510dc03d1a55fdbaed890e56f1fd55a60c92e60526858b1869fe04939fa40877d62dd88f807fc0e102613a403dde402e9d99732ace38cce1840764e08c160933 0xcda418a8cdcf4be35b480cf4839ef745f28c65089517907c21074a3183a310c6b20d63d737be109c6a4cbc420f741d47bdcd8cdb340846308460e83e10803079073f3472db364a8c43c52129461084a2e73dc10c4429363df49ba4b74042f484a5294db0841ee6e64f9083e2f93a127c5f006612095c5b07adb1a5aceb24423084610741f0841206c835ae745f084651a311f1094632842107b9ee36112129c6308bdcf73de058a42128422f7be127c024211))
(.win [0x104fd1dd254400a14fe,0xd7f7bd2f12400a14fe,0x13f7b6704a7600a297e,0xf9e24124a7600a297e,0xcb47fa2854ceb09,0x25f05df6aec200af42e,0x580ab9ba8550d681,4609764756439,0x7bb0b92a849c14b3,0x26560daf054ceb03,73570631636488439,0x5cf163abc54ceb07,0x24d9fd85c4942178,0x8f6393b274800af94e,0xf4a91d274800af94e,0x190261798a800af94e] 0x4eba5ceb4a9083f5cadea6601251ea969f88218a0dfbcf087556189fef6f67f2c8d1007956bc09901134bf964f00eabdce0ad5898f37d69b60eef27446e54c3ae195066cf52d44128420b7f87401f063c283a4f118c412d3d224fd6f0f44efc6fe3c88c16734d93037db3d716d9292b2fd0f9e9e33338a1bf2866dd98bcec3f696221a7c1458d3102773c68d20d745a9179c850d937f4dd92ff445217320bf66cb82d3db3259cd8412f8c50306610217f4406ef800036c205b03f06122cec7b587e20c1608b7 0x6642129a9aead5126b647d64425294a6d8420f7340788839d5a39eac3a93680d210a41f18be536b5ef025720a5b1ce7c236b4ec08c0412b8b60f5b634b58ea60835ae745f084651a4d09907c20f8be1084611bfcd2118c1f084a2f7be020b8421294dd09424e8b0bca8846108422f83df0805e79094a6e839f05c63003d520f6a5cce367235ee0a4e423383e3093a0f73ceeb0846108c2108bdf07823e9083e5173e508422e0c4c2107c22f8c64f7c5ea6e842538c6117b9ee7bc24212))) (by decide +kernel)
theorem c321 : Covers s321 := fork s321 235610225389 (by decide +kernel) c322 c323
theorem c301 : Covers s301 := fork s301 238059181789 (by decide +kernel) c302 c321
theorem c253 : Covers s253 := fork s253 238026151771 (by decide +kernel) c254 c301
theorem c251 : Covers s251 := fork s251 235609643757 (by decide +kernel) c252 c253
theorem c249 : Covers s249 := fork s249 237761312603 (by decide +kernel) c250 c251
theorem c247 : Covers s247 := fork s247 235609643755 (by decide +kernel) c248 c249
theorem c231 : Covers s231 := fork s231 235878078317 (by decide +kernel) c232 c247
theorem c225 : Covers s225 := fork s225 235643190125 (by decide +kernel) c226 c231
theorem c207 : Covers s207 := fork s207 235643714285 (by decide +kernel) c208 c225
def s335 := a s334 237761911645
def s348 := b s334 237761911645
def s336 := a s335 235613903725
def s347 := b s335 235613903725
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c336 : Covers s336 := Rapid.close s336 (.cut 235911632747
(.win [0x62a96be2d600a297e,0xc2cbd0d0c600a297e,0x210301a7ce00a297e,0x74b4a247a00af4ee,0x29a45aa5a00af42e,0x155cc8f85a00af42e,0x3e44ecf43dcb02b,303791753137150,487162650985,0x2a34a9c0863065] 0x659a4ae27314c1cc5ff70737710f8551c9e79e64c85b087571e801dd42d34ef55b3e3cdf096a830af591488f5682fde4926b51d80dd06cadc4bedb71a3be666dd9dcaacd77914606ff4cbecfc52486c3f9241229cb9768ad0f9c7103cc767cc0e1997c7b64b8e13f990813cf012361ae0fcd78daec2167ee9b34cb3fda0737c8735da4f2dbfdca45cc8c06f6c832c12128fa239562f71980790b5a5e9bfc79186617933faaaf6f9cf5c989fc2827164884131cd39067340653f3a3d683dac4899b170341667202cc03734f2d478081206c6 0x20044eb377c6b0148999238e6f4992592c7257018103)
(.cut 235614419821
(.cut 237761911517
(.cut 235610224365
(.win [0xd18ad9483a08eb5200a14fe,0x6994f06dd39fcebc00af4ee,0xa030e30b9c93d3c800afe8e,0xc595e7f53d9e104d4eb01,0x202fb4aada5ae20440097a,0x21984ac1062955043c04f9,0xb03f760c5193d3bc00af42e,0x55935c950e422042c2961,0x280be2b1da6980fd2,0x17c8f656c47f51d5200a15fe,0x12bd8e78a77f7c15200a15fe,0x162bd6f5fdf9fcebc00af46e,0x2a696b99a002460420f402,0x55a9c560532380f9b] 0x79dde38299f2562f08b136a3b02f735f5aa352b376ca33746f519be2a94724765cb3c0005a693e784aa3c736498b13cd870e8ade14b8cb0cee5578f1ca3225c0a2c683faa0bbf184d238fd4e469379a6a519542bc6b7b3a1a45c82c71d3238d12f304fcf30a0b2a54f185489e92feb9bbbab73d87a9983cd549ec35d39d50b80d7eb0d9a2c2f5470db9e91d1f08480ba7887af6611be6908f6743471f296b0d73d748a6d0be9ccf89ede156eb9fc7af3609b6bd14101892e8d1b90c9250cb8d4eb570398074c953b85ef71a2fdd535e578abe3a028e8e114f7ffb1d67568a8540dfcd1683937b6ca5c34a9d1c23b835fa5c42cecae42686b13de182a4393d73f1bf5eb0b3e4481e9afc20d2a4d4ca517fd79af989a344f1105b83eaca7cdc9d09177dd9c2b1eb9d8140d6be936a9369c0f83c7dd5e4bf2e9e49f3b610b46347c26c66388e1d8a7dec73d16a8bfb556750c46526d62bbe9f8c2fc21c8d98b8ccc516c7a7a0a6c91080b95316c9063de33ca5fe8cc2d143a 0)
(.win [0x1b951a79e52365f51d5200a14fe,0x15a9a677f93afc4948d200a14fe,0x2e5265fcb159205d16d200a14fe,0x104cfb93e313a34e104d4eb01,0x168dcc0a001c2b8620440097a,0x16dd3ed7c5665a295043c04f9,0x1a1524f424bb524704d4eb09,0x61f2de90c9206693d3bc00af42e,0x1280bc732ab8b1de2042c2961,0x2bd2b448d304eed80fd2,0x17c9b8d749162df51d5200a15fe,0x1c032940a6d06380fdb,0x21ec0b5ae4b74c3c60420f402,0x2ecc42f13f1cf5060414b06b,0x4444b97481ee22b80f9b] 0x176f0ce6a1e3e4783790c918c80bc7cd270c86fe0ab00621fbe8201ef62e039a40d7a956ebe79909a5e62b3dc88265ebfe721f1a7c5f1d1058627b4e2e7ed204acd757aa287846c695e927d0e27846d3d62715061b94e928ef0018528b804b7f8099bc1cb5694c4db35b3aa3709343b1bc699e43ef6c71e99abd57a18b2cb5015cf8ae574cc6ac32d5b1b20641a3009b57305efc4e2e178a3d69058e272fc9b2971f0721463287d4ac51950bb8ca1d8714ba764a94e592ed059c30c17685632512f5244cc4f459e734dfe362dc6a89959a26e9db2670de9ef759cfdbcbf366405afd5238cf233ec72b784733d00266fc6a6b68c7422f88092bb97c61a2d6175db70af3e7d9a9daa34bdb46192352de736aab4e71f34197546633eb0ea15a518dbcb7b03a0e108c7d51bfa8f5ca341a74c10c5f3449d224b206d2e925cadee7e1e5982f953295d7c00b791e7fb3eaa633dc69c1b0435b2b947541a98ad58a3419f1cd97b23890a28ec4f23be81c094293cd0b5c84303a435ef46a5c8877c54db41f40ee99795ac5b7b9a74828567d513b1f52fce88054a9ef2c28d60424d299781bc42026d8f7fdd9713634c391a36 0x1151412f743c445544c3b33d4b095bcf59ea5828aa8c97795975497cf2a8c1dc11330ef0d133131b93b1a80ed8226622659e29a466184))
(.cut 235614354285
(.win [0x591f7c15400a297e,72163787175892193,0x416d620440097a,0x28bf1404d8d68a,77598948029367545,83937847321881353,143186726866,0x19e10460420f402,0x37c345041c316c,2971946899,0x9c9a1f04144f9c] 0x289f94734557717005eca7784901874d54cb727860a25b06a293d1d1c92968eafdb95f8a3f6401c965cc2a6923394bb45785420f3e5445dd3fd4d5273e738d66d57923dee61526e2f86794c2cb5ee5837b0ef6042af29fc6c924ca8b7009458a6de522294a4dd0881aa59341a5887ad7e9d2052e2693ca9d97379913815e248f38bbda877bb5780a0f962e62d56b2d46b4aba1c47b1e8638ddd271ee5a3064065b645ace1866641c0e003c76647e6080f66829260c7e631c2e11a5e2006e08c100646 0x206465d4c33cb3ba83c8965a89a748870910f1134f5132ec61222a6a5e9269d0c443b453bdd43cb0248dcb77697c7732211330eeecf14f41b221dea6225e21c16188)
(.win [0x201b3c08eb5200a14fe,0x73deb515044414e1,0x3195a0ae104d4eb01,0xe0d24f220440097a,0x54fab6055041004f9,0x78620db804d4eb09,0x464ad93d3b000afb0e,0x14ea0c0a2042c2961,84321932677074,0x21da499fceb200af46e,0x3e3236ec60420f402,0x5055640c400bfe,0x27196412c00bfe,0x2b67fc685041c316c,0x25486ca1f04144f9c,0x1556dad7c4c038137e8e14af34dd40de2952] 0x1e59dffd7b2db2fb801c6b6cad18f2613a6702797d68ed880bec18f5e73722d3de145d596a4b73908b7b9d58ebe0d42d786d76547e17cb38e12968b5f7f39f6d21b22d21872d6293b3229e012c80d47c3c2e8cf7ec3d3d16bf6c05bf56ad2a209c713808987196d979cc7cd2420323b3f18f64093b40880e5a32e4b10e433f0326273ceb599eafe0b0d33ef3ac8d65355b6a5faa82f7395385fbcf455be3225347ba579dbdd1aa4f5352af44cadc481d9314f07de3a6da6386a820f32540a3d797f9947b2faf64985f26a63262e601c30d7c4f650baf786a0f04cdb5986c22097075c838d6408080dfaf11be7dc00697688c1a0abd 0)))
(.win [28239711965182,0x24d0019f4800a297e,0xa0cf02d6000af42e,0xd96b6003f4b02b,35113678146558] 0x1f1a444875e5fe4fbf6e4df609720e02fa7df946550ea4dd6f1f8606d2633a5fe65cef91d1644a285689260273157a857d5ea9a60b48c45b1cfb9ab95ef16a24cb1bac98de5a636e998c6293011cc09d3c1262e71354339ce6a068cab49456a549f00bfaef2df5fb41272552884b87054e852692409a21bcc702c9a0b39dd0b72499ae006570c0b049d1060a3023c8042bcc953822bf0886a08e04911e800f9f912591825a08c1005bf 0x21d2d92d4e655852d8db4e67812102))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c347 : Covers s347 := Rapid.close s347 (.win [0x4eed153b9a00a14fe,0xfed5cf39a00a14fe,0x3cbb800478d68a,0x538338474000af42e,0x596b8003ed4086f007] 0x66061afc0910a2807b3bb7b081cbd13ca33f81c58f269c01c61e15b8291dd65d588a083f69f1037bf8ea924d3c59565d151bdbebbc4ff4de27fccf439cbe22e8d7815210f63c33f7420c103e39f1788d7b02f93879d76c79da15b3624f9ee7aed8fa282f4b02064d2bb3652598d130f22631f232771965f6e5e1c5263c00fdc60a5c22c0c20e9c01bdd22c8f935fc4221c40a0c60eacd2e5c40204e0c14608ece1058600c11063c 0x2e12d8db4e67812101) (by decide +kernel)
theorem c335 : Covers s335 := fork s335 235613903725 (by decide +kernel) c336 c347
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c348 : Covers s348 := Rapid.close s348 (.win [0x277b05c722ff09000a14fe,0x20a7c11d92b55da00a297e,0x2e0920e791f03cc14e1,0x12c6fbb52df303c404f9,0xc6099c63da1045ceb09,0x205d707a835bc5800afb0e,0x441432d6fc5bc4c00af42e,0xa4cc27213ec3b42961,0x639ca255d9127ca2c0fd2,0x17b80734445bc4c00af02e,0xa860a0412afa7c00af46e,0x767420743db83d3c086306c,0x2ce96a10545268b66a337b0428abf0c0f9c] 0x154871a3691c648ed1268a0cb93773e9de9ee405fed09a3f0374f131ef46bc1516b4c172eed4164864f9f657e61569f29433b7f9d211bf987e187894686308446d8e00bddbb16fbe1ddd2a5277e08595d68f912a325de174f6c06905a3adb66f70c7d1a47f13e3c6028f68bf0cf39a643dc6f3797079ac3f574e1969db374db00c183fd646758a72be1b205f22cf0437d7eb687ee2ee0e6dcead0ed5b4bfb1277e638bdbc332fb483d79984dee39136bb851d5311a40d1b4e1f9012fda62feaaec67a82b06e14073e5ba6c12d9f9a215672909b2dd1e0b01798026aa701eddf49dccccaa6d508f3795987563fd59b82afc5ccfb31b2104bee98440c5c2a1fa8a5d85b755c08e8030edcdc83a04cbfbe96b0aa2704fbc60b199ee6f9208f8995ff9a08423c8b1de66bcb2d30089fb6f86415a1d5a4d211a37cd798130cbd4cd8613d838d4182b062e06f60a25103f 0) (by decide +kernel)
theorem c334 : Covers s334 := fork s334 237761911645 (by decide +kernel) c335 c348
theorem c206 : Covers s206 := fork s206 235614427997 (by decide +kernel) c207 c334
theorem c204 : Covers s204 := fork s204 235882272619 (by decide +kernel) c205 c206
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c349 : Covers s349 := Rapid.close s349 (.win [0x49e1f3546400a297e,0x6d313546400a297e,0x2d958c17e400a297e,0x65bfdd3d600afb0e,0x3f0f1dbd400af42e] 0x3781c3d936d558653d1688faa5eaf5c2cb19f384dcfdbc6a70d4ae59152edac5ebb05a6b5f91ac48378b444cad25e4bfbfffc2748a585d872775019fda24449cd0f2f7e6f0a2918acfff4988e9c4f3398de08e339397fb8609dbc7249b7a163d21667093fec8b13df32d031b2d2536988bc2d7f82034d6379eaa10b64290eec55666583f581714a90dd76f9407f7b60a5113322b120a2fc97f9fc19042cad320f00d1a0282009bc4151a12e000cb8046c011941548a06a55609b68c8110649 0) (by decide +kernel)
theorem c203 : Covers s203 := fork s203 238059707117 (by decide +kernel) c204 c349
def s351 := a s350 235610168173
def s360 := b s350 235610168173
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c351 : Covers s351 := Rapid.close s351 (.cut 235643714285
(.cut 235882272619
(.win [18885117113,5572924577] 0x294633c9c3d27cdd7c170dcc4b6f3c380efa835e8aebfc4260eed44ae09e1af9f7c31d6df670d4e45f83e92453482a8e7a1497eca84b65ef63d3752c1eeb20cd7d25aa98dffd85ca85316f6e3bf9e273763ca61006c9a76046c0b6d711d437d214c51fc20ad31ad401e11b5852b922b882b981ab1ad3203b635060906394e01b60847c99f1834af025ee44c0b0440 0)
(.win [961665557075198,19662044927230,0x5d37029d5000a297e,0x45f1cac03b0097a,86533124250982026,0x8d14df839ceb09,0x9b27c0697000af42e,0xd50434217000af42e,0xadc1988448d682,746671310069,401625842873,439345747105,75245690340305729,708777255897086,0x6de135f007fe,0x27a2d460448d681] 0x2f0b2bf6213eef403524da1f8c37911b417b7645fadd62d6b49543c75609cec4f76be1bf76cd665ed805648dfc307fe0304e106f7585ffc56ebe493eedfbb0b9d4fc31d824c3815242d2f2b2a25f0674b10f453f2c780c4dc9c72e42e1e4ad680bf2233e9672315f08e49c698f97597ed2dc314cd4e5700219ddaa6afbbde74c05dd11666cb62ff5ceaa43612b83aa4eef4f32e9949116afe22e40974d6c87a0c4696a49a0850a122f60436b235e989bd87af7aa4a744fb9dd7adfd65f8b8ffce02628130741 0x8e515537d6922c9fa67e41e082))
(.cut 237761902443
(.cut 235878079341
(.win [0xfa797b5b7800a14fe,0xaa96eb55da00a297e,0x47c3520d200a297e,0x83795ec460d68a,0x311847045ceb09,0xb09b2bc5600af42e,76247160762455682,0x883a0003b8fa05,0x9966082821fe] 0x268e5dd66dbe3a3707f6d07c246e3bce3e043bc5858c1a2017e13387a15f8ab4afc5ea1da2f056485c8d4147470ae79195aa4f5654d996450c1d82dc62aac7eefa436222797d8170affae8e8bf8a8cefeb23a1daf05405d919627347941f3f810aecc1a07c1122c21c2c5257c4072c1126ce034260417f702ce71818f1830704c39fcc7320d00379e2d9b6b842eb1a060837bb2a0cff830ed8006f8811f8000f84457aa3e3821798e3eb80047ac280fc016bc50c5c0151dd12ec1031ae0cc110644 0x1422472daec6edea49249636ec7088e6ae5b6420593399c54c96b023965ae47241646e49658e4d408ed91c76c63111d92c6e47418108)
(.win [0x1817bf3b5b7800a14fe,0xd142f2b55da00a297e,0x9d7cf4d4fca00a297e,0x1049a245845ceb01,0x1664837ee5600af42e,0x4f6db39ee5600af42e,0x1da5f3178460d682,0x21dcd6340a400ad4ae,839735837941,83381923916347909,0x17177b9903b414b3,0x129fae56c3ac21f8,0x1cee2e1c8460d688,0xdff793983b8fa07] 0x628e2eba295704150c11995136d853a92116ff21efe45adfdaf187b4021308ca37821773d5b299cc23d6f4144fc014a2f3b305ad8ea87c7934eb97fdada5caa185c6b877ecae60bf7ccfd2c30e26c9ec7cf40006a81ff79ecb5e34ca2386ff35c65e448714bdfafa328eed59b9a32a037d4a7ecdebe3cdc13dbed99eaa9bccb23a5b3a7b40f2b2210752772be6aec5d874e9b8dd4ded1b691e1b771725438699cdfd054eaeba616ecf0c26b072eebd683f21900bf2d0f6b98a9da800dc32de41118287ee3a92d666ee2707a86605971cc028d9881608be 0x26ce12396d763761bc1249258dbb0d7411cd5cb6c848b993399c54c957e891cb2d7239343f91b9259639087111db238ed8daa191d92c6e47422108))
(.win [0xa46b258008e00a14fe,0x60273167800e00a14fe,0x79a6f85a119000a297e,0x16ff5ade0f7000a297e,0x61a2e97b0448d68a,0x984e3ab78444eb09,0x338e6048697000af42e,0x5ad931688448d682,24605285942517,0x76e88330839c14b3,0x2bcd652bbea00aeb4e,9825377917601790] 0x40c9a97c9fbe53f2768289473a959491d23fb3aebf25883ada3c0cbf2639ea269325fdc07adf4f6634f3d3f20867b02ebbc1ecf03329ad98efbb752407d1aa8864f13d6e9b6c8a1b36d0fcd8c5fb91756eff2271b966cdebbb0e85ee323fb2c2d159e826a7917364f7ecaf45c75786aabb153fd6955e12ddc21d9392a50d3cf67dd3b6ae392baa069bd5a50f57eb8b72ac4147e18a093e39008b2d1810f423fc3811ff9e149cdec50108b1e041a9cc50167d4e3dbc31c601819ae0c0cd5bb1609ec758306231dc3818c33624e039c217b1d80376cf903864e08e6c9c00b5bb8840b57185036e882049df1a075cf78747c7740553d60801f0c520107946cc3f08bf42e08c1909c6 0x3bca89249147b39d19c91bb6c92c8cd26524b1dadc8f42db646e49658e447ad48ed91c76c652fe91d92c6e47428106))) (by decide +kernel)
def s361 := a s360 235912149867
def s366 := b s360 235912149867
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c361 : Covers s361 := Rapid.close s361 (.cut 235643714285
(.win [740388841723134,0x4c3a1ed3014fe,0x10b15a119000a297e,0x14e3e2119000a297e,0x8e5730448d68a,0x670bc216c00afb0e,0xebbec0697000af42e,0x127ac34217000af42e,0xb0ba088448d682,0x1f39317eae00ad4ae,298452784362,118706935009] 0x24e9b107990d652b0033d42024eab3c734872f95b007d66026dafb77483b6cfa1a2b0f206551d44aa470862eda586ff1f6b3b693efd38d0318de4875155c6ed62639985dc3d0bf87e03633fe4ab16ab6fee87c309585ef5a48bd3a9ac102b315e92d40a7a581924ad928b6f2515924f20c41f7174548ec756ce2a218aeeefbf97d473e84ecd15a1c29ed61cd100a15fefda86d59ee203d73683d646d3cc11d8017ecd20d3f0497ec217599067303b93e588f01817a210dc08d8610999f189c3f8c81306c3 0x1a92b71d954b010101)
(.cut 237790747373
(.win [0x80f47516ff09000a14fe,0xa52ffcf3e1e7000a14fe,0xabb04ae801e7000a14fe,0x2556e84f4fca00a297e,0x8d98b29571ac200a297e,0x774a40e191ac200a297e,0xb21482035c460d68a,0x1baa77761bc45ceb09,0x9e3521937ee5600af42e,0x9fe203cf0bc5600af42e,0x10e7f5355bc5200afa0e,0x46a234d387034ee,0x1b6e3eb28903b014b3,0x1088c6c309c45cea09] 0x62a5b9836b0adc9a584a4e6e707a5bc6cbdaf29400392a0aa6391eb8055f4941fdaa6b0cb972ea8f1ccb4be0975931196067dfbee8454aeb9c46ecbccf7f70e690e4492bba08bb38019a59fb0b361ab947c7afc5e6948a23731f5f71446c751cbe0ef425fb67e300665cad4f2b42c8efd5f336d98a0b14fef647542710665be07965ad978db692da8d6d8958485b788b24c6db352f6089da594614bebc1ff87064f79f614272ad318eb0a8d861eb3f1c111ca90e801e690b240a01b19234ecd0c9030bdc610163c830c3e86ff940c11f026456f2ab310b210b1862d6461d30308acb7221dcb4d8004e4c98665bdf0870c41a3c5b077e629c404db9b0b2228d75bcc62c097c039fde4e08c1e0cbc 0xb5d4dc87778889899881653d04543bb3bcc54c826e2c22261e5e1a62209070f10f10ef150f11218e24c8879d779a8a6536299c444cccbb344b4d52a7f22661dde1e6a2032187)
(.win [0x1ae1ca401e7000a14fe,0x2dda02b55da00a297e,0x64b9e0d4fca00a297e,0x6cf35d71ac200a297e,0xb7c0d9845ceb01,0x4f9b11dc460d68a,0x35aa47f2c45ceb09,0x810a670bc5600af42e,0x1596872bc5600af42e,0x1483a69b8460d682,0x410e7c3cee00aeb4e] 0xcea41c4ba7eeaf21ba408221e92480b29e0d8dc6bf359ebe60b0801b54c8965bb67b88c06ac485ceba655ca2b28d30d5f6c215842dda0874f201ced369dd3b67554549592cecc57d789f571293d731216523213ff262583ccbdd34553e85d2899aca35c6842893b85b1f78b5356d8986af774735a7807362821e13996c124736db36db480a0372f76229064387e61a7f83293ac00476e001467d8521b9c002f46006a2710bbbf8634ded21ca1e98e97324100d841b90cb02506101ff3391042d962507f3808a5d8057e5e90244a312177dbcc9bbee2808ab4418a94c4aed4e40c1608c1 0xa2222661e5d6266267c721e2265e226221d1d2225e1de62266235a2261de1e622660aad221e75de6a29940742226665d9a25a66c422661dde1e6a20d8c221e2661e621e0dd9225de1e625a26020189))) (by decide +kernel)
def s367 := a s366 235610233709
def s384 := b s366 235610233709
def s368 := a s367 235613903725
def s383 := b s367 235613903725
def s369 := a s368 238059633515
def s380 := b s368 238059633515
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c369 : Covers s369 := Rapid.close s369 (.cut 235643198317
(.cut 237757183725
(.cut 238059633499
(.win [0x1eadd475b200a297e,92008768390826362,0x45d482fc4c0d68a,0x2d622889200af68e,0x2767ea2041804f9,0x60d162888e00af42e,85741664854095073,411964802550,0x6d4856c410f806,698309938130,0x1dba4d7440cf402,864570324203,298699720185,0x31766f1c404ee09,0x343ffa5676529c59b293f4408f718dd0d681] 0x23b74528e3d5315d5eae85b37b8aef9eebde04472056a9195ca017a611591863617aee83430f78293eb3b85d84b8352f413b2938b5ddf267ab33eeddc9f6d9fa805fa52ae72f2306ae7c2818351fb1aec4a925650fb8eeaa827c0b41ed24ecb53606dc74e1775566be1f7d4f87027c938b61418580004e10251a2152862432bdb108c610cad8a02f6595598e0d34e3d64384104e319bb9611ce3811b880eac6747558079ee0031bf890ed0e052ed80599600c12073b 0xb02108c5f27c1b28be0c764210842117c1ef8440d084e317b1ec8be5291c4908460e8c60f83e1101621de61364e6aa518c24e421083df08c2318bf3b08461083e0f8be10880f907b9916cd527ca9317c20f7c67183e1083a0302420f8c5f08ca1083c1c20a)
(.win [0xda297c8bc041414e1,0x725629f11c4c0d68a,0x1015230915041434e1,0x447565fb405f6,0x12333598ec410f806,51286490483666,0xc024e3c27440cf402,0x4b64c5f8d1c0bfe,742578716161259,0x13e2ef757dc404ee09] 0x4c7bbf8aeb8550dd4dd6b38ba21b65c924773a8e76cc5089f4754af685cafd011bd58a869a39a262666cb492b6a2ee6ea0ff87bbf8e13e516ddce6c474252110823dd317c058cb6a64f0b6f6c1c994a5c578e5d24a84648cabd86c51ab1d8ac47217abd8e7829dbbf52c24cfe11339858ac1c16044580f006c3d6c0e508cc2295baeae78d34c3c7aee42ebd1620f389b59db56bd7446c464def33819b66a5ec716a3047704a066472fdcce5bc2757cd5a7548c83b15ca074c4641276ef0ff07c69a409c1bcfa9884be5f700b086090e3548c610930d60a0295ac80b8c86c9060a3ff4029456fe508b68422296c9954402280c3438f47d08e042291bb12221e30848f20eb03cabc969cc1c0bbf 0x321b2696bfa682c081))
(.cut 235613902701
(.win [0x4f64c4e772200a297e,0x1881aaee041414e1,0x8a450cf04bceb01,0x8c4b3bec4c0d68a,0x18ecf1d5041804f9,0x76075fbc4bceb09,0x16be4b79041434e1,4888903550454,0x77672dc410f806,1703230049234,0x21fb894c43fcf402,3945188046059,0x341e86c04088b1b,0x3d063356c74ee,0x1a0f64e4c404ee09,2190061865334,0x673608c3fcf486] 0x10d1ffffca4a98aac0e4c6abe41238cfa09dda364f0eb4930c376dc422b4ef9101cdfd280554ca693ac85bdd9dad7e88c1e3e9933b9f910ce443969bf968a51a6611d264c8625355b546ffbc1473e86ca50e9a50f8e1f77a01f6110f4f40ababeb88bdf0f4fa2238be70fb5e404c473461a7f8756f7c337a56c85e331065fb9631fcd802196c86529b529675d03201c02c6d7f02515f9a33ff904b67c006b2e81a6632c68c986080afcb873de3834eb900163825104c409c2650322f14076fa67bf6ce0fe7e08c1508bb 0xa5841f28420f7365184430e211731cf8be119c28323907c6317bdef8c61002fc855d09ba0e9b2716147041ef945f08c9f0935fbd20e6b1ee9465184a6303909c62f63d917ca5277a884230746307c1f0881fa43bcc26c9cd54a31803a20e8bdd083d938c275ad907be108c63083e1023a483df19c60f8420e807464250845ef741f27c42020d)
(.win [0x16143bc772200a297e,0x61993e6041414e1,0x17263a884c0d68a,0x36962ca041804f9,0x1ad16e0c4bceb09,0x3aa2c24a8e00af42e,0x36a1c104bceb01,0x580c02cc410f806,743761942939646,70861923026942,0x5f62604440cf402,555096749291,0xd2e3b56c74ee,0x79d6b56c74ee,171929766772] 0x125746d15766413ac514f76f30674035f95de52ffdeeaa574d8731af73c3ddad5befdc53a9cecb2d4802778c1cfa8edfa3c8ab2786547426e2cc807072a3c8f552e06a4107d061db5c4dd31e5593c4e2079207c690c3f98677e2165584004e2815d9a1387f0e0bf761c1440c1962778564c006d720584c308a3d8b0adea83578a02ce6044afc984efd475bfd12cb9803dc816fb0c072cd009b3c22a762d2098a2eb7b94718007d6382aba06a16384c5fc590cb00d04c006ed3816e9630c13073e 0xb444b233cbc4dc60f721e665ddde66200d11ad16d0d69728244877a9789a78a51e2432a3b54d4c558c622e65d1d25eaab5091130d330f0f1261c8779a98889886b1c43bcc4cc4434414321e62261de21e41a18a)))
(.cut 237795400539
(.win [0x1735c730a0600a14fe,0x88fc899f4800a297e,0x648d6a583fc14e1,0xd1ca4c84a4eb01,0x5967e8b04a8d68a,0x1a677b5840004f9,0xcdf9c904a4eb09,0xc123be91a800af42e,0x3fbf4749a800af42e,0x4bf767756800af42e,0x74549d84a8d682,87775548763276793,0x2c3a36a16200acb1e,0x9a3482a16200acb1e,270114751990,97168588552075270,0x871022a03f4f402,152097273067,0x1b4c39284a4eb07,0x115f36a15a00aee0e,0x425082a15a00aee0e,0x61f0c91d5a00aee0e] 0x37ee20d05c30affdfeaf07500ea7ca53c69e53e7b0005b3917f8eac3c438b3bb99a9592708f41219787918f08983313348f993a7d89f639f42dbb59c52004505a221df686037abcd461e6c149489d53e817171f84aa0852a481e75a945e9ee95fd4a64f781a25b5e9691b1bc0f67f58546396a707dd62b3029b0f8ed220b4d0470c775adc3c745f5e9d2d73e97a34ccdae786c5d502bb8c184e1fdf91478e59ab1012160007ac113dd80504700466e28c1407b8 0x8d0420f74210949f08bc0a443bcc26c9cd54a318d2c4230841f07c5f08442c041ef8ca308423083815841ee645b3549f2a4c39a41d17ba107b27184e76a41ef842318c20f8401e207)
(.win [0x18ddb9f8b7cbaf38dbe600a14fe,0x8714829d3940632b8800a297e,0x231588e537d95899f4800a297e,0x14c166f0e484dbfd83fc14e1,0x228ea8927f81e57304a8d68a,0xc34c3765de31d3d840004f9,0x13c5558295bff1349a800af42e,0x4111c759f43c0ad840005f9,0x4086f0d0b333b2d83fc34e1,0x11fca20bdee2b9e518200acb1e,0x73b73e1281ad042a16200acb1e,0x1e18519a2067b18103f8f806,0x5fd21730b944d00bd2,0x520b2dde0afb11ca03f4f402,0x24824a9c02a1a7434eb,0xfcda3ea38d856284a4eb07,0x307538015c89a82a15a00aee0e] 0x1b4c27f3afcd62aa15a8a162cc31e3c0f60e20e870d4291e74cd3e03f1d581bfae5d552cb604c274061f5a9c8458338597721801a5be2874e6dc532bcfe8fb920fcfe3724e9360a1f94223e256966d0e34eb0cb8d28d2234b452274140478dc53a7e441cb76ca8a7864b87e21d63e7a57bbc287a60d224c2050cff3b2e77da96abb1f722d0660423f216d3ae8cb6108fc826ec67e8461d2fccdc926a42c8678b5413111940b29b44b235e35b928fb9dc56a98e9b8f23b9399f406b0f8d300795fcc784e03e4152589afb13b5fde2b8e379c85415fa3d764964b91ccb6584d88a1208ae0cf7d15809f5755da89817ef45fc91661f7370c57afb6efd8a8453f78e00f6896f2d8bfba6fb2198e12ca151bfa6fc6e373846629e2ff44c0adf134eb39d89ee1425d51a010a034a6745036ea3fc6137b88dfe85068b7857efc990c5355b9feb903c8bcf6be659d1d04db51652f46a734790fdbca884723b1d048f07b422c3bfc6dcaba8aa8bc92389e5d81d70a3a70375d31f9bc73e1492b7b1ecdeae60633f0ed64c3eb00a04e4d2103d581142e7805de40cec4c5a5781379cef0c361838 0x18b3d4b47b842497b72bb15bb2cf340b2e11b92db239064102))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c380 : Covers s380 := Rapid.close s380 (.cut 235614427997
(.win [0xc07390d0c600a297e,0x211552d0c600a297e,0x2e64c3883d814e1,0x56268bc48ceb01,0x1b3525d83e804f9,0x47b1a7bc48ceb09,0xa6bf49745200af42e,0x1636dbf0490d682,0x256aee883e805f9,0xea32a405f6,0x1636db2c3e0f806,269439732690,0x501be0f43dcf402,0x53401a1c3ec0b1c,0x7c89731fc600a8f1e,0x17c8fad03d874ac,25178147799] 0x18819fb644730c66d0568d97764a018bbe544da3241884fae5051756e6f8556f30daaa4ee416b1d582e6067f271b11ce399841b040058dd31b6653412db76672c4e3ff4c06fa1c60381f6118fd130723a9fc26b7ee84bc96a5869029ffd0b20700749c5098358270fe3c2726c186475446dc415fb103ddc809885c31796f95a78a062e30a8f9815867199b822bde60447da40a6108838a0e4e182f18a680eb00d3904c8610799c02bc6016158439be08c13073b 0x5f4859a8ca85a679aa71133312eeef0f009e22a1da26299e5c72444454c444cc4a840c87997aa86879801110ef353111310c17c21d9256ca9eb2c1e187)
(.win [0x362f89000e2d600a297e,0x44771703a7ce00a297e,0xe7479a30183d814e1,0x14f4f823e7c490d68a,0x3bdd5b770dc48ceb09,0x5797f86c2e83e805f9,0x2567b25d2783d834e1,0xd9f9edc4c05f6,0x27e2a3f13ac3e0f806,0x9504c2d397807fe,0x67be79029f83dcf402,0x350f655878c0bfe,0x4f55679445c3d40b1c,0x3de71d26e2ace00a8b1e,0x137ec77884c48ccb01] 0x25636867da36f8468f52abce9175cb0ecd5e5ee677053e922965bbdc023031f374e4aa3e6633683e136acfe2c2a5aebaa30361fa0115ceb58e27f9a96dad3082841beff8e909e6d09a88ba62a9f9c793e9c4c1f510fc5b8668b1a22165c8558a4d1a18778525d02d954bc28006a3eb656857e574a9ab184fff4a4de4fe99decbfc09028aecd97413aafeaed1ff87475c8e07ca3999410c86ee0b4f7408789708f7b31e56b82751454112774904da7c6476aad27e655083c0d107dd59a78bd0fdf0b4d60f066552d3643a2b8857e7a400bf46ee20ad9f586e4a412713365279251168ceb8e6bd132e41eb720898dfce7257e54c6bdd525b7ff76ff12083bb139e19a7c8bc6d85680123d960c189ec5e2da9032c0a668a7bb418402f92e64034340b4c18707d11f835a1ff8e68c1f0d42 0x1d13fe896bfa6832081)) (by decide +kernel)
theorem c368 : Covers s368 := fork s368 238059633515 (by decide +kernel) c369 c380
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c383 : Covers s383 := Rapid.close s383 (.win [0x40f3fb5b7800a14fe,0x58b2f78460d68a,7130069912578825,0x8e0f9ee4c00af42e,0x8b65068460d682,0x2b507e40a400ad4ae,0x2ded05c3b0f806,0x7624cd2007fe,0x10a218783d74086d40a,0xfbdf8083b0f007] 0x5d785f8236872fd32bc31696bd3b44e62b3ac8a47f72902ae575c27b0f16ea1c2661a5ce417e183170b5a5b0a5a3e79ed1c030a122ce1de390b76e2439c90591a5a8669c3256c5e0aba8284b8f340205ee65425e1d5fb91012888e8c057d79d388f35da0da0074e71dbd9a9cc8b3b7096f95a9d6942bc92610e7b2f2e464764889fec7d507bd3b8940b7b54270c0dbac812c89ef43f43103c240b6018a26e82ec0190ed96b547f9ff46375f266b43b9e2674c4297c813f20f8ee13fc8bf5c178f2108e05a7c494f8881206c9 0x1009a4ada8f3b8249636ecbab19256e3b2a962991d92c6e47414104) (by decide +kernel)
theorem c367 : Covers s367 := fork s367 235613903725 (by decide +kernel) c368 c383
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c384 : Covers s384 := Rapid.close s384 (.cut 238059633515
(.cut 237790746347
(.win [0x41716c249dba40474eb01,0x98e5e9e7cbe00478d68a,0x26383bf1007c875000af68e,0x56f16f605dba474c00af42e,0x4666a7239e38474c00af42e,0x2a6f281c3e5a803d42b52,0xe276178b559c03cc34e1,0x32525393d8d474600acb1e,0x314393498a501d84bc807f8,0x31399d569db9803ecc086e809,0xe8cdf1c74e38474400af80e,0x10bb12768d18c34eb] 0x763cd70d1c2fbf5b681a5d65a025e151fb3969786ccf8db9406650ddf427ce895abbd4e8147329302bcd6070b9e0a65d47e97189a55650214bb222860e56e283e50ef03f5ff4212d22de0a0311e10522aafb8c43e376204a924ffc35db42eff28fdfbfcfee3c1702dded41bf4be7c196e0608a0180db0131e8ac8ea0b3ba928245dc4d300c5548a71e189b91178e09bc358b74ea26f8ab96ce69d8c6ae47f472dcb91de13d3b6b35c5942e5d58ab450f930e5e3f0d34a7710c3af9561f9d676297241a614e8003cbfbc318a734a0498228863a8ce546781a487648502b7b7020e3ab8cb26020309c7c96b6a660088f49f6b0b8ad9d23c781e77fb6110968dc19f9f12244c50c30b41849d4dbf0f987c1331bbf18e20194925afe0d5e7e6ee924ccb308069f187e7fd503f800ec55e919c701658a72a55c1b2203bd62601d99b8f0b71802c263020f716078892596371e0391f16ebe50e07b32e843bb1e124b957558210108595ae90a56b0d6f230fcdad9633141c74e0227882aa918270cb00a76ac8da3c386fd187b16180507f97fbc244c2c12c3 0)
(.win [0xcba8ba40474eb01,0xdb5be00478d68a,0x519459c03c804f9,0x9042ba474c00af42e,0x2080338474c00af42e,0x67d55a803d42b52,0x1b0d59c03c805f9,0x46059c03cc34e1,0xb91c501d84bc807f8,0x26eab9803ecc086e809,0xb366b9803ed4086f008,2098251707627,99694613394670] 0xf6fa8f792e932722c655464f70b594cd2f0a50de8e0ec48c1bf7b3dcf8f10753685d1d43c6f5d6b77081a325c4033b91e71f85ee1aac30f7d285b209a3c7a233be91e271838921d42442c81846fd2d17ed60abb96fab069af2173034fa3d9c0b31889ddef74b6e4df377f584ba1ea0cf0d69be642afc6212b033f4d322f23158d8f13c0154ed863474554353efd45e96fcf97b695ede6293c99c059079306a139f0342183338e01eb382036119502cd78b22460809f8e1c7e9ac14d6a894982787e006778614ee180538c018eb8f7f8a2dc608095161cc140745 0xfa2199f1ae21d5e4418868799876997980621dd6a21a1e5e63c88998876889b78526221e69a22de21c1c185))
(.cut 235614419821
(.win [0x1a445d8218b8c0474eb01,0x59bdc830abe00478d68a,0x6972cf1ddba475000af68e,0xddbb35bb159c03c804f9,0x8d0b4a49cb980474eb09,0x33cb7811adba474c00af42e,0x693bb93e8e38474c00af42e,0x2e119180d5a803d42b52,0xe4b5a4ae159c03c805f9,0x17e2ec120559c03c434e1,0x390c48c6c00807f8,0x331dfec8b0b9803c0f008,0xedb4fd97e38474400af80e,0x1d51ddbdbeb8c03d40b1c,0xaf0ab208cb8c03d42b5c,0xb11343cc6bbc03c474ec,0x21180e3eda320f4200a8b1e,0x1bd76ab3cbbc03c454ac,0x123a26cf8bbc03c474ac] 0x68f3ebce7523ba543bca4b2217d53ba082bc3bf98a612f43e21ca7d009f35c1f473105073d2252b34399a4ca7a589bc881ba1b1fd20d5c57732a7ce47de67579f8069c291c5c1e777755cdfa51f4c448014351e3ebe8bd2550b5eec0bf0aa573f96f315f9deeb475706d2fd202ad123c374482dac2d925499bdf1e0eeed4c3cf07cc3597f33f7c420d9a886f4bd3086079e37014dae2473ade22d5a4e71dcc9756aaed2ecb1a76c1c66d47980e45c3a87413b836d9310cdf8cf3a725c370a3cc346ed398af9bf62c80d45f8da1a956bab57dfbddf12972babb9ebf1b4172e6bb5ffe8800c55cec345b88e63fcba0d7eaea407db51c31919c35239d54311e458639a9db04b2e286d8aa18756296bdc359abaf15ec233be956a79f8162013e5b47a5313bdf17f778ffef42685922ee368949c51159ea473e0884c1939b708c2c76e69ba06bbf5395ec102238c236e73a09553c7b79e3d9a6589bc813e834ae2ff0c2a12bc 0x1bd9b87f096b89497bb48677c9612d6acae49048102)
(.win [0x3ced069b9c00a297e,0xb12b8c0474eb01,0xb8338475000af68e,0x5b1b800474eb09,0x4c2ba474c00af42e,0x1d8338474c00af42e,0x1e12501d84bc807f8,0x1073b9803ed4086f008,0x4beb8c03d40b1c,0xa1bbc03c474ec,0x344b8c03ea40868b01,0xf2fbbc03c454ac] 0x5826ca6bfa89fd058a892b91cfe84b05700c3677ddc6c661fb884e16e337c899af1e1720e3ee2c60bf41ee78dca2b6a7fd4331da773a8833e19f0ff76349ad08d6d52aff45a7e1c89c84bdefd50338781991bc713546e2df2484315372b52cd09c11f89490c95a65382e5c602bf5ef3e6bdf44bc83f221c9cf463ec09c13902a55dfda0e11e3fb97c00efc0215616a7b020db183cc474f528dcc4cbb059c02ebc04a9610f9fe23874070d00f139c12a72884dc9130223c8a17c39acc08178c1dff19d3c810b98c8110648 0xa291b3a451d7416101))) (by decide +kernel)
theorem c366 : Covers s366 := fork s366 235610233709 (by decide +kernel) c367 c384
theorem c360 : Covers s360 := fork s360 235912149867 (by decide +kernel) c361 c366
theorem c350 : Covers s350 := fork s350 235610168173 (by decide +kernel) c351 c360
theorem c202 : Covers s202 := fork s202 235882338141 (by decide +kernel) c203 c350
theorem c62 : Covers s62 := fork s62 235613903709 (by decide +kernel) c63 c202
theorem c42 : Covers s42 := fork s42 235610159981 (by decide +kernel) c43 c62
theorem c22 : Covers s22 := fork s22 235613837165 (by decide +kernel) c23 c42
theorem c0 : Covers base := fork base 235643714411 (by decide +kernel) c1 c22
end Terminal8

namespace Terminal9
open H1Mix H1Mix.DProof
def masks : V → ℕ := ![3840,3712,3392,3264,2848,1232,556,298,149,83,47,31,0]
def graph (i j : V) : Prop := (masks i).testBit j.val = true
instance (i j : V) : Decidable (graph i j) := by unfold graph; infer_instance
def code : ℕ := 1189477965104501571286154225575886206881654233049894245638762569868504018012736143742961405463577533810512343103055662803336183052342736868812041251990287325583479099327709144765296028094281404334078697243820332319817055371032746381125282592217044473775282439215023281734503515093430077259598455745838457678052560545575300780610256009447511313402342956223066918573787194818676245111392549
abbrev State := ℕ × ℕ
def base : State := (32,code)
def a (s : State) (p : ℕ) : State := (s.1+1,insert 2 p s.2)
def b (s : State) (p : ℕ) : State := a s (negative 2 p)
def Covers (s : State) : Prop := ∃ t : Tree, Tree.check graph 2 s.1 s.2 t = true
theorem win (s : State) (t : Tree) (h : Tree.check graph 2 s.1 s.2 t = true) : Covers s := ⟨t,h⟩
theorem fork (s : State) (p : ℕ)
    (e : ∀ j, unpackL 2 (negative 2 p) j = -unpackL 2 p j)
    (l : Covers (a s p)) (r : Covers (b s p)) : Covers s := by
  obtain ⟨x,hx⟩ := l
  obtain ⟨y,hy⟩ := r
  refine ⟨.cut p x y,?_⟩
  simp only [Tree.check,Bool.and_eq_true]
  exact ⟨⟨decide_eq_true e,hx⟩,hy⟩
end Terminal9

/- A cheap, uniform cap on entries and a specialized packed value for the pivot
   and keep policies. This optimization proves that the original check passes. -/
namespace Terminal9.Quick
open H1Mix H1Mix.DProof H1Mix.QuadraticCertificate H1Mix.AffineCoeffBound H1Mix.SidonPacking
open H1Mix.AffinePackedValue H1Mix.AffineEnergy Finset
variable {m : ℕ}

lemma zabs (l : V → ℤ) (b : ℤ) (h : ∀ i, |l i| ≤ b) : linNorm l ≤ 13 * b := by
  rw [linNorm,z13_eq]
  apply (sum_le_sum (fun i (_ : i ∈ univ) => h i)).trans
  simp

lemma zbound (l : V → ℤ) (b : ℤ) (h : ∀ i, l i ≤ b) : z13 l ≤ 13 * b := by
  rw [z13_eq]
  apply (sum_le_sum (fun i (_ : i ∈ univ) => h i)).trans
  simp

lemma mat_le (A : Q) (h : ∀ i j, |A i j| ≤ 2) : matNorm A ≤ 338 := by
  unfold matNorm
  exact (zbound _ _ (fun i => zabs _ _ (h i))).trans (by norm_num)

lemma mat_pos (A : Q) : 0 ≤ matNorm A := by
  rw [matNorm,z13_eq]
  exact sum_nonneg (fun i _ => norm_nonneg _)

lemma gap_cap (A : Q) (h : ∀ i j, |A i j| ≤ 2) : gapBound A ≤ 4000000 := by
  have ht : linNorm (total A) ≤ 676 := by
    apply (zabs (total A) 52 ?_).trans (by norm_num)
    intro j
    rw [total,abs_mul,z13_eq]
    have u : |∑ i, A i j| ≤ 26 := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact (zabs (fun i => A i j) 2 (fun i => h i j) |>.trans (by norm_num)) |>.trans'
        (by simp only [linNorm,z13_eq,le_refl])
    norm_num
    linarith only [u]
  have ha := mat_le A h
  unfold gapBound
  have u := mul_self_le_mul_self (H1Mix.AffineCoeffBound.norm_nonneg (total A)) ht
  have v := mul_self_le_mul_self (mat_pos A) ha
  rw [sq]
  linarith only [u,v]

def bound : Pick m → ℤ
  | .norm p => gapBound p.A
  | .pivot _ _ _ _ _ => 4000000
  | .keep _ _ _ t _ => 12000000 + 169 * (4*(t:ℤ) + (t:ℤ)^2)

lemma bound_ge (p : Pick m) : p.bound ≤ bound p := by
  cases p with
  | norm p => exact le_rfl
  | pivot w b u l h =>
    apply gap_cap
    intro i j
    simp only [H]
    split_ifs <;> norm_num
  | keep w T P t c =>
    have hu : matNorm (part T) ≤ 338 := by
      apply mat_le
      intro i j
      simp only [part]
      split_ifs <;> norm_num
    have hv := mul_self_le_mul_self (mat_pos _) hu
    have hm : linNorm (surplus T) ≤ 13 := by
      apply (zabs _ 1 ?_).trans (by norm_num)
      intro i
      simp only [surplus]
      split_ifs <;> norm_num
    have ho : linNorm one = 13 := by decide +kernel
    have hw : linNorm (price T P t) ≤ 13*(4*(t:ℤ)+(t:ℤ)^2) := by
      apply zabs
      intro i
      simp only [price]
      split_ifs <;> apply abs_le.mpr <;> constructor <;> nlinarith [sq_nonneg (t:ℤ)]
    have h' := mul_le_mul hm hw (norm_nonneg _) (by norm_num : (0:ℤ) ≤ 13)
    simp only [Pick.bound,bound,db,ho]
    rw [sq (matNorm _)]
    linarith only [hv,h']

def cap (c : Packet m) (f : Fin m → L) : ℤ :=
  (c.ps.map fun p => (p.weight : ℤ) * bound p).sum + genBound f c.pt c.st 0 0
lemma cap_ok (c : Packet m) (f : Fin m → L) : c.bound f ≤ cap c f := by
  apply add_le_add_left
  suffices ∀ ps : List (Pick m), (ps.map fun p => (p.weight : ℤ) * p.bound).sum ≤
      (ps.map fun p => (p.weight : ℤ) * bound p).sum from this c.ps
  intro ps
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (bound_ge _) (by positivity)) ih
end Terminal9.Quick

namespace Terminal9.Quick
open H1Mix H1Mix.DProof H1Mix.QuadraticCertificate H1Mix.AffineCoeffBound H1Mix.SidonPacking
open H1Mix.AffinePackedValue H1Mix.AffineEnergy Finset
variable {m : ℕ}

def ee (x : V → ℤ) : ℤ := 2 * (x 0 * x 8 +
    x 0 * x 9 +
    x 0 * x 10 +
    x 0 * x 11 +
    x 1 * x 7 +
    x 1 * x 9 +
    x 1 * x 10 +
    x 1 * x 11 +
    x 2 * x 6 +
    x 2 * x 8 +
    x 2 * x 10 +
    x 2 * x 11 +
    x 3 * x 6 +
    x 3 * x 7 +
    x 3 * x 10 +
    x 3 * x 11 +
    x 4 * x 5 +
    x 4 * x 8 +
    x 4 * x 9 +
    x 4 * x 11 +
    x 5 * x 6 +
    x 5 * x 7 +
    x 5 * x 10 +
    x 6 * x 9 +
    x 7 * x 8)
def calcEnergy (x : V → ℤ) : ℤ := z13 fun i => z13 fun j => if graph i j then x i * x j else 0
set_option maxHeartbeats 6000000 in
theorem ee_ok (x : V → ℤ) : calcEnergy x = ee x := by
  have a0_0 : graph 0 0 ↔ False := by decide
  have a0_1 : graph 0 1 ↔ False := by decide
  have a0_2 : graph 0 2 ↔ False := by decide
  have a0_3 : graph 0 3 ↔ False := by decide
  have a0_4 : graph 0 4 ↔ False := by decide
  have a0_5 : graph 0 5 ↔ False := by decide
  have a0_6 : graph 0 6 ↔ False := by decide
  have a0_7 : graph 0 7 ↔ False := by decide
  have a0_8 : graph 0 8 ↔ True := by decide
  have a0_9 : graph 0 9 ↔ True := by decide
  have a0_10 : graph 0 10 ↔ True := by decide
  have a0_11 : graph 0 11 ↔ True := by decide
  have a0_12 : graph 0 12 ↔ False := by decide
  have a1_0 : graph 1 0 ↔ False := by decide
  have a1_1 : graph 1 1 ↔ False := by decide
  have a1_2 : graph 1 2 ↔ False := by decide
  have a1_3 : graph 1 3 ↔ False := by decide
  have a1_4 : graph 1 4 ↔ False := by decide
  have a1_5 : graph 1 5 ↔ False := by decide
  have a1_6 : graph 1 6 ↔ False := by decide
  have a1_7 : graph 1 7 ↔ True := by decide
  have a1_8 : graph 1 8 ↔ False := by decide
  have a1_9 : graph 1 9 ↔ True := by decide
  have a1_10 : graph 1 10 ↔ True := by decide
  have a1_11 : graph 1 11 ↔ True := by decide
  have a1_12 : graph 1 12 ↔ False := by decide
  have a2_0 : graph 2 0 ↔ False := by decide
  have a2_1 : graph 2 1 ↔ False := by decide
  have a2_2 : graph 2 2 ↔ False := by decide
  have a2_3 : graph 2 3 ↔ False := by decide
  have a2_4 : graph 2 4 ↔ False := by decide
  have a2_5 : graph 2 5 ↔ False := by decide
  have a2_6 : graph 2 6 ↔ True := by decide
  have a2_7 : graph 2 7 ↔ False := by decide
  have a2_8 : graph 2 8 ↔ True := by decide
  have a2_9 : graph 2 9 ↔ False := by decide
  have a2_10 : graph 2 10 ↔ True := by decide
  have a2_11 : graph 2 11 ↔ True := by decide
  have a2_12 : graph 2 12 ↔ False := by decide
  have a3_0 : graph 3 0 ↔ False := by decide
  have a3_1 : graph 3 1 ↔ False := by decide
  have a3_2 : graph 3 2 ↔ False := by decide
  have a3_3 : graph 3 3 ↔ False := by decide
  have a3_4 : graph 3 4 ↔ False := by decide
  have a3_5 : graph 3 5 ↔ False := by decide
  have a3_6 : graph 3 6 ↔ True := by decide
  have a3_7 : graph 3 7 ↔ True := by decide
  have a3_8 : graph 3 8 ↔ False := by decide
  have a3_9 : graph 3 9 ↔ False := by decide
  have a3_10 : graph 3 10 ↔ True := by decide
  have a3_11 : graph 3 11 ↔ True := by decide
  have a3_12 : graph 3 12 ↔ False := by decide
  have a4_0 : graph 4 0 ↔ False := by decide
  have a4_1 : graph 4 1 ↔ False := by decide
  have a4_2 : graph 4 2 ↔ False := by decide
  have a4_3 : graph 4 3 ↔ False := by decide
  have a4_4 : graph 4 4 ↔ False := by decide
  have a4_5 : graph 4 5 ↔ True := by decide
  have a4_6 : graph 4 6 ↔ False := by decide
  have a4_7 : graph 4 7 ↔ False := by decide
  have a4_8 : graph 4 8 ↔ True := by decide
  have a4_9 : graph 4 9 ↔ True := by decide
  have a4_10 : graph 4 10 ↔ False := by decide
  have a4_11 : graph 4 11 ↔ True := by decide
  have a4_12 : graph 4 12 ↔ False := by decide
  have a5_0 : graph 5 0 ↔ False := by decide
  have a5_1 : graph 5 1 ↔ False := by decide
  have a5_2 : graph 5 2 ↔ False := by decide
  have a5_3 : graph 5 3 ↔ False := by decide
  have a5_4 : graph 5 4 ↔ True := by decide
  have a5_5 : graph 5 5 ↔ False := by decide
  have a5_6 : graph 5 6 ↔ True := by decide
  have a5_7 : graph 5 7 ↔ True := by decide
  have a5_8 : graph 5 8 ↔ False := by decide
  have a5_9 : graph 5 9 ↔ False := by decide
  have a5_10 : graph 5 10 ↔ True := by decide
  have a5_11 : graph 5 11 ↔ False := by decide
  have a5_12 : graph 5 12 ↔ False := by decide
  have a6_0 : graph 6 0 ↔ False := by decide
  have a6_1 : graph 6 1 ↔ False := by decide
  have a6_2 : graph 6 2 ↔ True := by decide
  have a6_3 : graph 6 3 ↔ True := by decide
  have a6_4 : graph 6 4 ↔ False := by decide
  have a6_5 : graph 6 5 ↔ True := by decide
  have a6_6 : graph 6 6 ↔ False := by decide
  have a6_7 : graph 6 7 ↔ False := by decide
  have a6_8 : graph 6 8 ↔ False := by decide
  have a6_9 : graph 6 9 ↔ True := by decide
  have a6_10 : graph 6 10 ↔ False := by decide
  have a6_11 : graph 6 11 ↔ False := by decide
  have a6_12 : graph 6 12 ↔ False := by decide
  have a7_0 : graph 7 0 ↔ False := by decide
  have a7_1 : graph 7 1 ↔ True := by decide
  have a7_2 : graph 7 2 ↔ False := by decide
  have a7_3 : graph 7 3 ↔ True := by decide
  have a7_4 : graph 7 4 ↔ False := by decide
  have a7_5 : graph 7 5 ↔ True := by decide
  have a7_6 : graph 7 6 ↔ False := by decide
  have a7_7 : graph 7 7 ↔ False := by decide
  have a7_8 : graph 7 8 ↔ True := by decide
  have a7_9 : graph 7 9 ↔ False := by decide
  have a7_10 : graph 7 10 ↔ False := by decide
  have a7_11 : graph 7 11 ↔ False := by decide
  have a7_12 : graph 7 12 ↔ False := by decide
  have a8_0 : graph 8 0 ↔ True := by decide
  have a8_1 : graph 8 1 ↔ False := by decide
  have a8_2 : graph 8 2 ↔ True := by decide
  have a8_3 : graph 8 3 ↔ False := by decide
  have a8_4 : graph 8 4 ↔ True := by decide
  have a8_5 : graph 8 5 ↔ False := by decide
  have a8_6 : graph 8 6 ↔ False := by decide
  have a8_7 : graph 8 7 ↔ True := by decide
  have a8_8 : graph 8 8 ↔ False := by decide
  have a8_9 : graph 8 9 ↔ False := by decide
  have a8_10 : graph 8 10 ↔ False := by decide
  have a8_11 : graph 8 11 ↔ False := by decide
  have a8_12 : graph 8 12 ↔ False := by decide
  have a9_0 : graph 9 0 ↔ True := by decide
  have a9_1 : graph 9 1 ↔ True := by decide
  have a9_2 : graph 9 2 ↔ False := by decide
  have a9_3 : graph 9 3 ↔ False := by decide
  have a9_4 : graph 9 4 ↔ True := by decide
  have a9_5 : graph 9 5 ↔ False := by decide
  have a9_6 : graph 9 6 ↔ True := by decide
  have a9_7 : graph 9 7 ↔ False := by decide
  have a9_8 : graph 9 8 ↔ False := by decide
  have a9_9 : graph 9 9 ↔ False := by decide
  have a9_10 : graph 9 10 ↔ False := by decide
  have a9_11 : graph 9 11 ↔ False := by decide
  have a9_12 : graph 9 12 ↔ False := by decide
  have a10_0 : graph 10 0 ↔ True := by decide
  have a10_1 : graph 10 1 ↔ True := by decide
  have a10_2 : graph 10 2 ↔ True := by decide
  have a10_3 : graph 10 3 ↔ True := by decide
  have a10_4 : graph 10 4 ↔ False := by decide
  have a10_5 : graph 10 5 ↔ True := by decide
  have a10_6 : graph 10 6 ↔ False := by decide
  have a10_7 : graph 10 7 ↔ False := by decide
  have a10_8 : graph 10 8 ↔ False := by decide
  have a10_9 : graph 10 9 ↔ False := by decide
  have a10_10 : graph 10 10 ↔ False := by decide
  have a10_11 : graph 10 11 ↔ False := by decide
  have a10_12 : graph 10 12 ↔ False := by decide
  have a11_0 : graph 11 0 ↔ True := by decide
  have a11_1 : graph 11 1 ↔ True := by decide
  have a11_2 : graph 11 2 ↔ True := by decide
  have a11_3 : graph 11 3 ↔ True := by decide
  have a11_4 : graph 11 4 ↔ True := by decide
  have a11_5 : graph 11 5 ↔ False := by decide
  have a11_6 : graph 11 6 ↔ False := by decide
  have a11_7 : graph 11 7 ↔ False := by decide
  have a11_8 : graph 11 8 ↔ False := by decide
  have a11_9 : graph 11 9 ↔ False := by decide
  have a11_10 : graph 11 10 ↔ False := by decide
  have a11_11 : graph 11 11 ↔ False := by decide
  have a11_12 : graph 11 12 ↔ False := by decide
  have a12_0 : graph 12 0 ↔ False := by decide
  have a12_1 : graph 12 1 ↔ False := by decide
  have a12_2 : graph 12 2 ↔ False := by decide
  have a12_3 : graph 12 3 ↔ False := by decide
  have a12_4 : graph 12 4 ↔ False := by decide
  have a12_5 : graph 12 5 ↔ False := by decide
  have a12_6 : graph 12 6 ↔ False := by decide
  have a12_7 : graph 12 7 ↔ False := by decide
  have a12_8 : graph 12 8 ↔ False := by decide
  have a12_9 : graph 12 9 ↔ False := by decide
  have a12_10 : graph 12 10 ↔ False := by decide
  have a12_11 : graph 12 11 ↔ False := by decide
  have a12_12 : graph 12 12 ↔ False := by decide
  simp only [calcEnergy,z13,a0_0,a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7,a0_8,a0_9,a0_10,a0_11,a0_12,a1_0,a1_1,a1_2,a1_3,a1_4,a1_5,a1_6,a1_7,a1_8,a1_9,a1_10,a1_11,a1_12,a2_0,a2_1,a2_2,a2_3,a2_4,a2_5,a2_6,a2_7,a2_8,a2_9,a2_10,a2_11,a2_12,a3_0,a3_1,a3_2,a3_3,a3_4,a3_5,a3_6,a3_7,a3_8,a3_9,a3_10,a3_11,a3_12,a4_0,a4_1,a4_2,a4_3,a4_4,a4_5,a4_6,a4_7,a4_8,a4_9,a4_10,a4_11,a4_12,a5_0,a5_1,a5_2,a5_3,a5_4,a5_5,a5_6,a5_7,a5_8,a5_9,a5_10,a5_11,a5_12,a6_0,a6_1,a6_2,a6_3,a6_4,a6_5,a6_6,a6_7,a6_8,a6_9,a6_10,a6_11,a6_12,a7_0,a7_1,a7_2,a7_3,a7_4,a7_5,a7_6,a7_7,a7_8,a7_9,a7_10,a7_11,a7_12,a8_0,a8_1,a8_2,a8_3,a8_4,a8_5,a8_6,a8_7,a8_8,a8_9,a8_10,a8_11,a8_12,a9_0,a9_1,a9_2,a9_3,a9_4,a9_5,a9_6,a9_7,a9_8,a9_9,a9_10,a9_11,a9_12,a10_0,a10_1,a10_2,a10_3,a10_4,a10_5,a10_6,a10_7,a10_8,a10_9,a10_10,a10_11,a10_12,a11_0,a11_1,a11_2,a11_3,a11_4,a11_5,a11_6,a11_7,a11_8,a11_9,a11_10,a11_11,a11_12,a12_0,a12_1,a12_2,a12_3,a12_4,a12_5,a12_6,a12_7,a12_8,a12_9,a12_10,a12_11,a12_12,if_true,if_false,ee]
  ring

lemma part_ev (b : ℤ) (T : Bits) (i : V) :
    linearValue b (part T i) = if T i then b ^ mark i else 0 := by
  rw [linearValue,z13_eq]
  by_cases h : T i = true <;> simp [part, h, ite_mul]
def hline (b : ℤ) (k : ℕ) (u i : V) : ℤ :=
  if i = u then linearValue b (fun j => if k.testBit j.val then -1 else 1)
  else if k.testBit i.val then 2 * b ^ mark i else 0
lemma hline_ok (b : ℤ) (w k : ℕ) (u i : V) (l h : Imp m) :
    linearValue b ((H w k u l h).A i) = hline b k u i := by
  by_cases e : i = u
  · simp only [H,e,hline,if_true]
  · rw [linearValue,z13_eq]
    by_cases ht : k.testBit i.val = true <;> simp [H,e,hline,ht,ite_mul]

def htot (k : ℕ) (u j : V) : ℤ :=
  2*((if k.testBit j.val then -1 else 1)+(if j ≠ u ∧ k.testBit j.val then 2 else 0))
lemma total_ok (w k : ℕ) (u : V) (l h : Imp m) : total (H w k u l h).A = htot k u := by
  funext j
  have e (i : V) : (H w k u l h).A i j = (if i = u then (if k.testBit j.val then -1 else 1) else 0)
      + (if i = j then (if j ≠ u ∧ k.testBit j.val then 2 else 0) else 0) := by
    by_cases hi : i = j
    · subst j
      by_cases hu : i = u <;> simp [H,hu]
    · by_cases hu : i = u
      · subst i
        simp [H,hi]
      · simp [H,hu,hi]
  simp only [total,z13_eq,e,sum_add_distrib,htot]
  simp

def fastVal (b : ℤ) : Pick m → ℤ
 | .norm p => gapVal graph b p.A
 | .pivot _ k u _ _ => linearValue b (htot k u) * linearValue b (htot k u) - 25 * ee (hline b k u)
 | .keep _ T P t _ => 4 * (linearValue b one * linearValue b one) +
      linearValue b (surplus T) * linearValue b (price T P t) -
      100 * ee (fun i => if T i then b ^ mark i else 0)
lemma fv_ok (b : ℤ) (p : Pick m) : p.value graph b = fastVal b p := by
  cases p with
  | norm p => rfl
  | pivot w k u l h =>
    have e : policyVal b graph (H w k u l h).A = ee (hline b k u) := by
      rw [← ee_ok]
      simp only [policyVal,calcEnergy,hline_ok]
    simp only [Pick.value,fastVal,gapVal,total_ok,e]
  | keep w T P t c =>
    have e : policyVal b graph (part T) = ee (fun i => if T i then b ^ mark i else 0) := by
      rw [← ee_ok]
      simp only [policyVal,calcEnergy,part_ev]
    simp only [Pick.value,fastVal,dv,e]
end Terminal9.Quick

namespace Terminal9.Quick
open H1Mix H1Mix.DProof H1Mix.QuadraticCertificate H1Mix.AffineCoeffBound H1Mix.SidonPacking
open H1Mix.AffinePackedValue H1Mix.AffineEnergy Finset
variable {m : ℕ}

def val (c : Packet m) (f : Fin m → L) : ℤ :=
  (PackedGuardMask.mask c.bits 213 : ℤ) +
    ((c.ps.map fun p => (p.weight : ℤ) * fastVal (FastPacked.base c.bits) p).sum -
      genVal (FastPacked.base c.bits) f c.pt c.st 0 0)
lemma val_eq (c : Packet m) (f : Fin m → L) : c.masked graph f = val c f := by
  simp only [Packet.masked,fv_ok,val]
def check (c : Packet m) (f : Fin m → L) : Bool :=
  !c.ps.isEmpty && c.ps.all (fun p => p.check graph f) &&
    decide (2 * cap c f < FastPacked.guard c.bits) &&
      PackedGuardMask.check c.bits 213 (val c f)
lemma check_ok (c : Packet m) (f : Fin m → L) (hc : check c f = true) : c.check graph f = true := by
  simp only [Packet.check,check,Bool.and_eq_true,decide_eq_true_eq,val_eq] at *
  exact ⟨⟨hc.1.1,lt_of_le_of_lt (mul_le_mul_of_nonneg_left (cap_ok c f) (by norm_num)) hc.1.2⟩,hc.2⟩
def fast (n t : ℕ) : Tree → Bool
  | .win ps pt st => check (decode n ps pt st) (table (n+1) 2 t)
  | .cut p l r =>
    let q := negative 2 p
    decide (∀ j, unpackL 2 q j = -unpackL 2 p j) &&
      fast (n+1) (insert 2 p t) l && fast (n+1) (insert 2 q t) r
theorem fast_ok (t : Tree) (n q : ℕ) (h : fast n q t = true) : Tree.check graph 2 n q t = true := by
  induction t generalizing n q with
  | win ps pt st => exact check_ok _ _ h
  | cut p l r hl hr =>
    simp only [fast,Tree.check,Bool.and_eq_true] at *
    exact ⟨⟨h.1.1,hl _ _ h.1.2⟩,hr _ _ h.2⟩
theorem close (s : State) (t : Tree) (h : fast s.1 s.2 t = true) : Covers s :=
  ⟨t,fast_ok t s.1 s.2 h⟩
end Terminal9.Quick

namespace Terminal9.Limits
open H1Mix H1Mix.DProof H1Mix.QuadraticCertificate H1Mix.AffineCoeffBound H1Mix.SidonPacking
open H1Mix.AffinePackedValue H1Mix.AffineEnergy Finset
variable {m : ℕ}

lemma cell_le (t : ℕ) (i : Fin m) (j : V) : |table m 2 t i j| ≤ 4 := by
  have h (z : ℕ) : |((z % 8 : ℕ) : ℤ) - 4| ≤ 4 := by
    rw [abs_le]
    omega
  exact h (t / 2^((13*i.val+j.val)*3))

def productsCap (ts : List (ProductTerm m)) : ℤ :=
  2704 * ((ts.map Prod.fst).sum : ℕ)

lemma productsCap_ok (t : ℕ) (ts : List (ProductTerm m)) :
    (ts.map (fun u => (u.1 : ℤ) * (linNorm (table m 2 t u.2.1) * linNorm (table m 2 t u.2.2)))).sum ≤ productsCap ts := by
  have h (i : Fin m) : linNorm (table m 2 t i) ≤ 52 := by
    exact (Quick.zabs _ 4 (cell_le t i)).trans (by norm_num)
  unfold productsCap
  induction ts with
  | nil => simp
  | cons u ts ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
    apply add_le_add _ ih
    rw [mul_comm (2704 : ℤ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (mul_le_mul (h _) (h _) (norm_nonneg _) (by norm_num)).trans (by norm_num)

def cap (c : Packet m) : ℤ :=
  (c.ps.map fun p => (p.weight : ℤ) * Quick.bound p).sum +
    (productsCap c.pt + (c.st.map (fun u => (u.1 : ℤ)*(linNorm u.2*linNorm u.2))).sum)
lemma cap_ge (t : ℕ) (c : Packet m) : Quick.cap c (table m 2 t) ≤ cap c := by
  simp only [Quick.cap,genBound,cap,Nat.cast_zero,zero_mul,add_zero]
  exact add_le_add_right (add_le_add_left (productsCap_ok t _) _) _

def check (c : Packet m) (t : ℕ) : Bool :=
  !c.ps.isEmpty && c.ps.all (fun p => p.check graph (table m 2 t)) &&
    decide (2 * cap c < FastPacked.guard c.bits) &&
      PackedGuardMask.check c.bits 213 (Quick.val c (table m 2 t))
lemma check_ok (c : Packet m) (t : ℕ) (hc : check c t = true) : c.check graph (table m 2 t) = true := by
  apply Quick.check_ok
  simp only [Quick.check,check,Bool.and_eq_true,decide_eq_true_eq] at *
  exact ⟨⟨hc.1.1,lt_of_le_of_lt (mul_le_mul_of_nonneg_left (cap_ge t c) (by norm_num)) hc.1.2⟩,hc.2⟩
def fast (n t : ℕ) : Tree → Bool
  | .win ps pt st => check (decode n ps pt st) t
  | .cut p l r =>
    let q := negative 2 p
    decide (∀ j, unpackL 2 q j = -unpackL 2 p j) &&
      fast (n+1) (insert 2 p t) l && fast (n+1) (insert 2 q t) r
theorem fast_ok (t : Tree) (n q : ℕ) (h : fast n q t = true) : Tree.check graph 2 n q t = true := by
  induction t generalizing n q with
  | win ps pt st => exact check_ok _ _ h
  | cut p l r hl hr =>
    simp only [fast,Tree.check,Bool.and_eq_true] at *
    exact ⟨⟨h.1.1,hl _ _ h.1.2⟩,hr _ _ h.2⟩
theorem close (s : State) (t : Tree) (h : fast s.1 s.2 t = true) : Covers s :=
  ⟨t,fast_ok t s.1 s.2 h⟩
end Terminal9.Limits

namespace Terminal9.EdgeCheck
open H1Mix H1Mix.DProof H1Mix.QuadraticCertificate H1Mix.AffineCoeffBound H1Mix.SidonPacking
open H1Mix.AffinePackedValue H1Mix.AffineEnergy Finset
variable {m : ℕ}

def sparseI (P : Bits) : Bool := !((P 0 && P 8) ||
  (P 0 && P 9) ||
  (P 0 && P 10) ||
  (P 0 && P 11) ||
  (P 1 && P 7) ||
  (P 1 && P 9) ||
  (P 1 && P 10) ||
  (P 1 && P 11) ||
  (P 2 && P 6) ||
  (P 2 && P 8) ||
  (P 2 && P 10) ||
  (P 2 && P 11) ||
  (P 3 && P 6) ||
  (P 3 && P 7) ||
  (P 3 && P 10) ||
  (P 3 && P 11) ||
  (P 4 && P 5) ||
  (P 4 && P 8) ||
  (P 4 && P 9) ||
  (P 4 && P 11) ||
  (P 5 && P 6) ||
  (P 5 && P 7) ||
  (P 5 && P 10) ||
  (P 6 && P 9) ||
  (P 7 && P 8))
set_option synthInstance.maxSize 20000 in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem placed : ∀ i j : V, graph i j → ((i = 0 ∧ j = 8) ∨
    (i = 0 ∧ j = 9) ∨
    (i = 0 ∧ j = 10) ∨
    (i = 0 ∧ j = 11) ∨
    (i = 1 ∧ j = 7) ∨
    (i = 1 ∧ j = 9) ∨
    (i = 1 ∧ j = 10) ∨
    (i = 1 ∧ j = 11) ∨
    (i = 2 ∧ j = 6) ∨
    (i = 2 ∧ j = 8) ∨
    (i = 2 ∧ j = 10) ∨
    (i = 2 ∧ j = 11) ∨
    (i = 3 ∧ j = 6) ∨
    (i = 3 ∧ j = 7) ∨
    (i = 3 ∧ j = 10) ∨
    (i = 3 ∧ j = 11) ∨
    (i = 4 ∧ j = 5) ∨
    (i = 4 ∧ j = 8) ∨
    (i = 4 ∧ j = 9) ∨
    (i = 4 ∧ j = 11) ∨
    (i = 5 ∧ j = 6) ∨
    (i = 5 ∧ j = 7) ∨
    (i = 5 ∧ j = 10) ∨
    (i = 6 ∧ j = 9) ∨
    (i = 7 ∧ j = 8) ∨
    (i = 8 ∧ j = 0) ∨
    (i = 9 ∧ j = 0) ∨
    (i = 10 ∧ j = 0) ∨
    (i = 11 ∧ j = 0) ∨
    (i = 7 ∧ j = 1) ∨
    (i = 9 ∧ j = 1) ∨
    (i = 10 ∧ j = 1) ∨
    (i = 11 ∧ j = 1) ∨
    (i = 6 ∧ j = 2) ∨
    (i = 8 ∧ j = 2) ∨
    (i = 10 ∧ j = 2) ∨
    (i = 11 ∧ j = 2) ∨
    (i = 6 ∧ j = 3) ∨
    (i = 7 ∧ j = 3) ∨
    (i = 10 ∧ j = 3) ∨
    (i = 11 ∧ j = 3) ∨
    (i = 5 ∧ j = 4) ∨
    (i = 8 ∧ j = 4) ∨
    (i = 9 ∧ j = 4) ∨
    (i = 11 ∧ j = 4) ∨
    (i = 6 ∧ j = 5) ∨
    (i = 7 ∧ j = 5) ∨
    (i = 10 ∧ j = 5) ∨
    (i = 9 ∧ j = 6) ∨
    (i = 8 ∧ j = 7)) := by decide +kernel
set_option synthInstance.maxSize 20000 in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
lemma sparse_ok (P : Bits) (h : sparseI P = true) :
    ∀ i j, P i = true → P j = true → ¬ graph i j := by
  intro i j hi hj he
  have h' : ¬(P 0 = true ∧ P 8 = true) ∧
    ¬(P 0 = true ∧ P 9 = true) ∧
    ¬(P 0 = true ∧ P 10 = true) ∧
    ¬(P 0 = true ∧ P 11 = true) ∧
    ¬(P 1 = true ∧ P 7 = true) ∧
    ¬(P 1 = true ∧ P 9 = true) ∧
    ¬(P 1 = true ∧ P 10 = true) ∧
    ¬(P 1 = true ∧ P 11 = true) ∧
    ¬(P 2 = true ∧ P 6 = true) ∧
    ¬(P 2 = true ∧ P 8 = true) ∧
    ¬(P 2 = true ∧ P 10 = true) ∧
    ¬(P 2 = true ∧ P 11 = true) ∧
    ¬(P 3 = true ∧ P 6 = true) ∧
    ¬(P 3 = true ∧ P 7 = true) ∧
    ¬(P 3 = true ∧ P 10 = true) ∧
    ¬(P 3 = true ∧ P 11 = true) ∧
    ¬(P 4 = true ∧ P 5 = true) ∧
    ¬(P 4 = true ∧ P 8 = true) ∧
    ¬(P 4 = true ∧ P 9 = true) ∧
    ¬(P 4 = true ∧ P 11 = true) ∧
    ¬(P 5 = true ∧ P 6 = true) ∧
    ¬(P 5 = true ∧ P 7 = true) ∧
    ¬(P 5 = true ∧ P 10 = true) ∧
    ¬(P 6 = true ∧ P 9 = true) ∧
    ¬(P 7 = true ∧ P 8 = true) := by
    unfold sparseI at h
    simp only [Bool.not_eq_true',Bool.or_eq_false_iff] at h
    simp only [← Bool.and_eq_true,Bool.not_eq_true]
    tauto
  rcases placed _ _ he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals simp [hi,hj] at h'

def validate (p : Pick m) (f : Fin m → L) : Bool :=
  match p with
  | .norm a => a.check f
  | .pivot w b u l h => decide (0 < w ∧ b.testBit u.val = false ∧
    l.check f ((H w b u l h).A u) = true ∧
    h.check f (fun j => (if u = j then 2 else 0) - (H w b u l h).A u j) = true)
  | .keep w T P _ c => decide (0 < w ∧ c.check f (surplus T) = true ∧ sparseI P = true)
lemma validate_ok (p : Pick m) (f : Fin m → L) (h : validate p f = true) : p.check graph f = true := by
  cases p with
  | norm => exact h
  | pivot => exact h
  | keep w T P t c =>
    simpa only [Pick.check,decide_eq_true_eq] using
      (show 0 < w ∧ c.check f (surplus T) = true ∧ ∀ i j, P i = true → P j = true → ¬ graph i j from by
        simp only [validate,decide_eq_true_eq] at h
        exact ⟨h.1,h.2.1,sparse_ok _ h.2.2⟩)

def check (c : Packet m) (t : ℕ) : Bool :=
  !c.ps.isEmpty && c.ps.all (fun p => validate p (table m 2 t)) &&
    decide (2 * Limits.cap c < FastPacked.guard c.bits) &&
      PackedGuardMask.check c.bits 213 (Quick.val c (table m 2 t))
lemma check_ok (c : Packet m) (t : ℕ) (hc : check c t = true) : c.check graph (table m 2 t) = true := by
  apply Limits.check_ok
  simp only [Limits.check,check,Bool.and_eq_true,List.all_eq_true] at *
  exact ⟨⟨⟨hc.1.1.1,fun p hp => validate_ok _ _ (hc.1.1.2 _ hp)⟩,hc.1.2⟩,hc.2⟩

def fast (n t : ℕ) : Tree → Bool
  | .win ps pt st => check (decode n ps pt st) t
  | .cut p l r =>
    let q := negative 2 p
    decide (∀ j, unpackL 2 q j = -unpackL 2 p j) &&
      fast (n+1) (insert 2 p t) l && fast (n+1) (insert 2 q t) r
theorem fast_ok (t : Tree) (n q : ℕ) (h : fast n q t = true) : Tree.check graph 2 n q t = true := by
  induction t generalizing n q with
  | win ps pt st => exact check_ok _ _ h
  | cut p l r hl hr =>
    simp only [fast,Tree.check,Bool.and_eq_true] at *
    exact ⟨⟨h.1.1,hl _ _ h.1.2⟩,hr _ _ h.2⟩
theorem close (s : State) (t : Tree) (h : fast s.1 s.2 t = true) : Covers s :=
  ⟨t,fast_ok t s.1 s.2 h⟩
end Terminal9.EdgeCheck

namespace Terminal9.Digits
open H1Mix H1Mix.DProof H1Mix.QuadraticCertificate H1Mix.AffineCoeffBound H1Mix.SidonPacking
open H1Mix.AffinePackedValue H1Mix.AffineEnergy Finset
variable {m : ℕ}
def nz (f : V → ℕ) : ℕ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12
lemma nz_eq (f : V → ℕ) : nz f = ∑ i, f i := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,nz,← add_assoc]
  rfl
def bit (_b r j : ℕ) : ℕ := (r / 2^(j*3))%8
def take (t : ℕ) (i : Fin m) := t / 2^(39*i.val)
def asc (b r : ℕ) : ℕ := nz fun j => (bit b r j.val) <<< ((b+1)*mark j)
def basis (b : ℕ) : ℕ := nz fun j => 4 <<< ((b+1)*mark j)
def lv (b t : ℕ) (i : Fin m) : ℤ := (asc b (take t i) : ℤ) - (basis b : ℤ)

lemma td (b t : ℕ) (i : Fin m) (j : V) :
    table m 2 t i j = (bit b (take t i) j.val : ℤ) - 4 := by
  unfold table signed bit take
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  rw [show (13*i.val+j.val)*(2+1)=39*i.val+j.val*3 by omega]
  rfl
lemma bit_ev (b t : ℕ) (i : Fin m) :
    linearValue (FastPacked.base b) (table m 2 t i) = lv b t i := by
  unfold lv linearValue
  rw [z13_eq,asc,nz_eq,basis,nz_eq,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [td b,sub_mul,Nat.shiftLeft_eq,Nat.shiftLeft_eq,pow_mul,FastPacked.base]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

def generator (b t : ℕ) (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) : ℤ :=
  (pt.map (fun u => (u.1 : ℤ) * (lv b t u.2.1 * lv b t u.2.2))).sum +
  (st.map (fun u => (u.1 : ℤ) * (linearValue (FastPacked.base b) u.2 *
    linearValue (FastPacked.base b) u.2))).sum
lemma gen_eq (b t : ℕ) (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :
    genVal (FastPacked.base b) (table m 2 t) pt st 0 0 = generator b t pt st := by
  simp only [genVal,generator,bit_ev,Nat.cast_zero,zero_mul,add_zero]
def val (c : Packet m) (t : ℕ) : ℤ :=
  (PackedGuardMask.mask c.bits 213 : ℤ) +
    ((c.ps.map fun p => (p.weight : ℤ) * Quick.fastVal (FastPacked.base c.bits) p).sum -
      generator c.bits t c.pt c.st)
lemma val_ok (c : Packet m) (t : ℕ) :
    Quick.val c (table m 2 t) = val c t := by
  simp only [Quick.val,val,gen_eq]
end Terminal9.Digits

namespace Terminal9.Rapid
open H1Mix H1Mix.DProof H1Mix.QuadraticCertificate H1Mix.AffineCoeffBound H1Mix.SidonPacking
open H1Mix.AffinePackedValue H1Mix.AffineEnergy Finset
variable {m : ℕ}

def check (c : Packet m) (t : ℕ) : Bool :=
  !c.ps.isEmpty && c.ps.all (fun p => EdgeCheck.validate p (table m 2 t)) &&
    decide (2 * Limits.cap c < FastPacked.guard c.bits) &&
      PackedGuardMask.check c.bits 213 (Digits.val c t)
lemma check_ok (c : Packet m) (t : ℕ) (hc : check c t = true) : c.check graph (table m 2 t) = true := by
  apply EdgeCheck.check_ok
  simpa only [EdgeCheck.check,check,Digits.val_ok] using hc
def fast (n t : ℕ) : Tree → Bool
  | .win ps pt st => check (decode n ps pt st) t
  | .cut p l r =>
    let q := negative 2 p
    decide (∀ j, unpackL 2 q j = -unpackL 2 p j) &&
      fast (n+1) (insert 2 p t) l && fast (n+1) (insert 2 q t) r
theorem fast_ok (t : Tree) (n q : ℕ) (h : fast n q t = true) : Tree.check graph 2 n q t = true := by
  induction t generalizing n q with
  | win ps pt st => exact check_ok _ _ h
  | cut p l r hl hr =>
    simp only [fast,Tree.check,Bool.and_eq_true] at *
    exact ⟨⟨h.1.1,hl _ _ h.1.2⟩,hr _ _ h.2⟩
theorem close (s : State) (t : Tree) (h : fast s.1 s.2 t = true) : Covers s :=
  ⟨t,fast_ok t s.1 s.2 h⟩
end Terminal9.Rapid

namespace Terminal9
open Finset SimpleGraph H1Mix H1Mix.QuadraticCertificate H1Mix.SidonPacking H1Mix.DProof
open WeightTools
def rho0 : V → V := ![0,2,1,3,4,5,7,6,9,8,10,11,12]
def rho1 : V → V := ![3,1,2,0,5,4,8,9,6,7,11,10,12]
def rho2 : V → V := ![3,2,1,0,5,4,9,8,7,6,11,10,12]
def cell (m : ℕ) : Finset V := univ.filter (fun i => m.testBit i.val = true)
def M : Fin 16 → ℕ := ![31,47,83,149,209,298,322,556,644,808,1232,2848,3264,3392,3712,3840]
def e (j : V) : L := fun i => if i = j then 1 else 0
def cap (S : Finset V) : L := fun i => 2 - if i ∈ S then 5 else 0
def comparison (s t : ℕ) : L := fun i =>
  (if i ∈ cell s then 1 else 0) - (if i ∈ cell t then 1 else 0)
def initial (j : Fin 33) : L :=
  if h : j.val < 13 then e ⟨j.val,h⟩
  else if h : j.val < 29 then cap (cell (M ⟨j.val-13,by omega⟩))
  else if j.val = 29 then comparison 64 128
  else if j.val = 30 then comparison 64 256
  else if j.val = 31 then comparison 64 512
  else (fun i => -e 12 i)
set_option maxHeartbeats 4000000 in
theorem rows_eq : ∀ j i, table 33 2 code j i = initial j i := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem indM : ∀ j, ∀ i ∈ cell (M j), ∀ k ∈ cell (M j), ¬ graph i k := by decide +kernel

def perm0 : V ≃ V := ⟨rho0, ![0,2,1,3,4,5,7,6,9,8,10,11,12],
  by intro j; fin_cases j <;> rfl, by intro j; fin_cases j <;> rfl⟩
theorem auto0 : Preserves graph 12 perm0 :=
  ⟨by decide +kernel, by decide +kernel⟩

def perm1 : V ≃ V := ⟨rho1, ![3,1,2,0,5,4,8,9,6,7,11,10,12],
  by intro j; fin_cases j <;> rfl, by intro j; fin_cases j <;> rfl⟩
theorem auto1 : Preserves graph 12 perm1 :=
  ⟨by decide +kernel, by decide +kernel⟩

def perm2 : V ≃ V := ⟨rho2, ![3,2,1,0,5,4,9,8,7,6,11,10,12],
  by intro j; fin_cases j <;> rfl, by intro j; fin_cases j <;> rfl⟩
theorem auto2 : Preserves graph 12 perm2 :=
  ⟨by decide +kernel, by decide +kernel⟩

lemma goodComp (w : V → ℝ) (s t : ℕ)
    (h : (∑ i ∈ cell t, w i) ≤ ∑ i ∈ cell s, w i) :
    0 ≤ evalLinear (comparison s t) w := by
  have a : evalLinear (comparison s t) w =
      (∑ i ∈ cell s, w i) - ∑ i ∈ cell t, w i := by
    simp [evalLinear,comparison,sub_mul,sum_sub_distrib,ite_mul]
  exact a.symm ▸ sub_nonneg.mpr h

lemma goodCap (w : V → ℝ) (I : Finset V) (hm : (∑ i, w i) = 1)
    (h : 5 * (∑ i ∈ I, w i) < 2) : 0 ≤ evalLinear (cap I) w := by
  have a : evalLinear (cap I) w = 2 * (∑ i,w i) - 5 * (∑ i ∈ I,w i) := by
    simp [evalLinear,cap,sub_mul,sum_sub_distrib,ite_mul,mul_sum]
  rw [a, hm, mul_one]
  exact sub_nonneg.mpr h.le

set_option maxHeartbeats 6000000 in
theorem weighted (tree : Covers base)
    (u : V → ℝ) (hu : ∀ i, 0 ≤ u i) (hm : (∑ i, u i) = 1)
    (hz : ∀ i, 12 ≤ i.val → u i = 0) (hc : Caps graph u) : Half graph u := by
  obtain ⟨p,hp,ho⟩ := WeightTools.orient graph 12 u
    (fun w => ∑ i ∈ cell 64, w i) (fun w => ∑ i ∈ cell 64, w i)
  let w : V → ℝ := u ∘ p
  have hw (i) : 0 ≤ w i := hu (p i)
  have hm' : (∑ i, w i) = 1 := (p.sum_comp u).trans hm
  have hcap : Caps graph w := cap_map p hp u hc
  have hzero : w 12 = 0 := hz _ (hp.2 12 (by decide))
  have z0 : (∑ j ∈ cell 128, w j) ≤ ∑ j ∈ cell 64, w j := by
    rw [← WeightTools.move perm0 (cell 64) (cell 128) (by decide +kernel) w]
    exact (ho perm0 auto0).1
  have z1 : (∑ j ∈ cell 256, w j) ≤ ∑ j ∈ cell 64, w j := by
    rw [← WeightTools.move perm1 (cell 64) (cell 256) (by decide +kernel) w]
    exact (ho perm1 auto1).1
  have z2 : (∑ j ∈ cell 512, w j) ≤ ∑ j ∈ cell 64, w j := by
    rw [← WeightTools.move perm2 (cell 64) (cell 512) (by decide +kernel) w]
    exact (ho perm2 auto2).1
  have hrow : ∀ j, 0 ≤ evalLinear (table 33 2 code j) w := by
    intro j
    rw [funext (rows_eq j)]
    unfold initial
    split
    · simpa [e,evalLinear,ite_mul] using hw (⟨j.val,by assumption⟩ : V)
    split
    · exact goodCap w _ hm' (hcap _ (indM _))
    split
    · exact goodComp w 64 128 z0
    split
    · exact goodComp w 64 256 z1
    split
    · exact goodComp w 64 512 z2
    · simp [evalLinear,e,ite_mul,hzero]
  apply WeightTools.pull p hp u
  obtain ⟨t,hit⟩ := tree
  exact Tree.sound graph t 2 32 code hit w hm' hw hrow

end Terminal9

namespace Terminal9
open H1Mix H1Mix.DProof
def s1 := a base 235911691115
def s302 := b base 235911691115
def s2 := a s1 237791205099
def s65 := b s1 237791205099
def s3 := a s2 235878136685
def s28 := b s2 235878136685
def s4 := a s3 235643721453
def s7 := b s3 235643721453
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c4 : Covers s4 := Rapid.close s4 (.cut 235610167149
(.win [0x8ca1627f4a3032ee,0x35a0db1fbf3c552e,0x2099675aebf3c552e,0x1dda03c81cc08602fa,8146979157486290,0x1a8329b886f7f3c00dd0a,0xb4b37cce1bf022fe,0x9b492cce314c553e,0x18e47afe314c153e,0x1806cb2ebf34153e,0x10bc8d8acde0cd52e,0x6a0dd391c408601f7,0x78bd56605d40860533,0x3591448ebfcb3bf8fa83,0x1653c17e0da8057e] 0x7f63389faea0596cf2b0cb3cc7b1943582aff6cc799043ebb04a9cdd57cf06fcb0a69bd623da9f8125a5a6c645642c831f30bd3c97372b6bb0720ad015eb6c8e214b333e475d2e636918bfa1a0b6b0e28c306c5d07e09f4a8d5f6aaa1d4ccf1f33a3f14917ead4eef633a744b34b516dbe66476be15862c3cb67a1b659d8b36784f755efb32372bf39019c6ee53870d777d9db9a9a91e155f93bcc6de259b6f8e0336de43fdbb56ce0509a3019fd989b2e2f8523d5c0892cc3504ca34481f56cf65239ed66a31bbfdcdad94355b921379922c1cbb46a38500eefead0aa3a6a316e36ea22809dd5adacd47ac85fea18e48c2765c98bd256c2c7453a72c5a7bf2368b86cf555db8bcdacd3ec19f92e2fb8dacd466496402ba1338fd2c205b576cf640b1c9ceea3e08210ebd 0)
(.win [799483637019374,0xc5c064a3032ee,841430797923054,5275481473307950,0x42d7ebf3c552e,0x436c81e0c552e,0x76384af7f3c00dd0a,0xed0f844aa400a07fe,0x6b538aa32400a07fe,114337776953,0x49f45314c153e,0x82f4cde0cd52e,1490694440313,0x291df6998800afa8e] 0x46a6fc71228a9a207290284317a24451ec76d1f224bed5aee7ce4950b42e78bf6dda5b9817cb35dc14c8c2b2b4d5e3be2905ea54859892c023819df326591e72fcaf42290c9acd9efe44ed2b5587b5aaf478c1a2272c16709e06c7444d20a627367daef0635d750039e48e47a47e94e8fe7019b648bb974079247f2c24d5388086fc20c3605afdf83187b58edc1c62d29bea7a97058b0c02a1eb493503da5375b9ac03e618aac02311897edf91d424c62dc7906e1c612e5bd05a35bd8cc06047b0c4007df00eb300272e0406ac056018081408c1 0x293f12591c9247413993392c763b022102)) (by decide +kernel)
def s8 := a s7 235609709421
def s9 := b s7 235609709421
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c8 : Covers s8 := Rapid.close s8 (.win [0xb97157562340ca4dfe,0x24faaa86a2340ca4dfe,0xee064a3032ee,0x9e0dfd032ee,63251443364590,94580292474158,0xec78f8c552e,0x1a5410f7f3c00dd0a,31744572007166,0x7c053154553e,9278212773642742,0x31883cc08602f5] 0x69354e2a1e5c925e5cbb8e853f5f43634b33950666a699928dbbb04e1efd55f033f6feeb94085ac6d769040abc9d6d0b90dbf1a37e878b4c8865bdb00d0f73084afaad83dc2474aa968ef6dbe06028f0671ba033ce8cc7609bdbb960d45c560b6739422fc3eb8c10101e229357d5932c751f07c762821ead4738e6be0ce11f407588273a221ea0a98d245198837004af0473cc323b9bdb00566025bd0b61b8c6f007f780dffce21f8297f5b68f40bad41759959f425262181c0c1b8081106c5 0x68124b656e29814101) (by decide +kernel)
def s10 := a s9 235911691099
def s11 := b s9 235911691099
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c10 : Covers s10 := Rapid.close s10 (.win [0x6bc9d2d032ee,27220194645294,64743482610990,766929544434990,22027221082878,622365773669118,0xf294448553e,0x8228a031caadb,57477432314,0x1c64ccf8ee00afc0e,0xbb79463dbd8ccd33,15233240377] 0x14a6c0e36049379f779434183382a3f105eae25106a2209efa0cbae2b7683f6165393de86ac6f9e895577ccd7a5c00f34389ba141f6685e0af1b5ee4c988bb178f3c626e6f0f30ea1be2d6ac3c067ccf573b38453e7a3d1faa81fa8ec82a60e6d2027d12572760d87e976c4922d2056e125b777eab088ccf249eea643ef933afe3285fe068fef59d49d9d1ad00da12ed74d4407089c6e62b39808ba3a4621280c61247959f7014de616fbc0194d8c81106be 0xb312595c69b980593352ad54f5941249247258f0893392c763b01a104) (by decide +kernel)
def s12 := a s11 237794868075
def s17 := b s11 237794868075
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c12 : Covers s12 := Rapid.close s12 (.cut 235915892571
(.win [0x8a16f9d9432ee,0x6857e74e60552e,0x2cb4b04e60552e,9711462908666,1481621678802,9157492580033278,5214067234107,0x12d4c188834caadb,0x6146df0e7ea00afc0e,0xb120e1832c2,0x1ca95b450350cd12,0x30b677184348dc0a,0x1795d1f9a98a7c00af807,0x258f17fd18d52e,0x2f8dfd16834003f7] 0x59eef1ab384fc4fe36b11f376de21ad0a326fe8f91617f61b16b7cc13143cc28422cceb740cac6dcb9e49792cfc74c903ff5abbffd7131fbcaeeb41250de5c603ca0cfd98a2489160c53a62cc25f1bb3deda9ed099acb95ece35df82dd5bcef81a3effa809219ee78f1c24086719d71afff093941c2f56d6222fa088b62570c9dc745c88d63d0faf2cd0073b2051f8fd746486af794b45d6c935c1a45dc15944f058e70797a624c751e39ff6114dc306f317efa217c9c3a21254b99b7b964fb38037a68f35af4763a50a4aa794fad6009f47f0832b578ccec790817093d 0x16182472631daf4709824b73b4b6aad2493392c763b024103)
(.cut 237794876253
(.win [0x8bfa091b515c5520,0x3e7d0177b6f5d49c552e,0x702b2a7bf4ee8dd02,0x7a4753a5efeff80360dd0a,0x6c3d3f1c45ab9e3f400a07fe,0x13f784067b4464153b,0x1d8d3167d851728364aadb,0x2700e51414682c32c2,0x141e5804c523b200360dc0a,0x1fdcb4b9ceaab21cd52e,0x8513e9d9d652b9035803f7] 0x17ccd662054057c5df97b83d876ed8347be6f0c60517d34b8a50a2232cc1ea9708c79d87dd8a5fb4f9f68dc65009cc3cfecbb1af4c22d0a9b7bf1dffecc210f4d3763e9ca5ab4559261d9ea3831da15c5707e67ed3d4eb1a6a936f75a2ff08e9f371927ae7251857596172053328fd6f7ce9a1fe322eb3229bab73f7e5a1e5bd891fcf666ebd727f71a0769c340e1dfd4d4423be81de47e20809a75584d779e47b8ebf5f5faa4e9484b3b2519785584f37f9c94b38504f7c57735cd99401840881b4ca8fbb9d673b5f5b2ee7706129301b278c8bbd4dcab8b6dd48a0a29ac938192e68260469828493260e47a9b7af73fec24cc4970084750772d2ae570913323e40e1ec3a18a4670b84cc923a10ae2bee40848fed91b841c097636af5db271027db0c68961807c58414c75aeaeaefcb9feec37b1223d7a15d5ea1ac49e433816ab25cd08091fefa78d8e4ad10cd5b234c6a0bff84eece75ea0951113de206c24b06477c840273329adbdc2d2d74312f296ec2a77b951cefffeb48c4b0ed62150a6571d303cb3d2c9b8c61793a572ce9d205ef34d3caac30847be6139bc20868e5928fec5082b3b3d760c0053881f4f46c10f60e584340c20503e23e950ee1d5b087434dde81bd414468cd61015914054126000501756753e184159d9ebb060844a59d9500ee0c311649 0)
(.win [913901673730,0x1829da80360dd0a,2222555665723,2210554196674,0xf8fd8580360dc0a,0x57c2a99035803f7] 0x3e0fb996c42608cd0d3e01274e207a775cff0974bd12e0b150a5be714d730425fa8c6a1f949ff1f1c647e68e115b8243bb9cb38b8129f27807d6ff92f6070e99b15c0e6b29ffa9bb10395999577e931e19c6330b9470a3f66bcd7afe0efc09cb37a27370a6fd07469f907c67cfce70db2fa1c91882117598374a4eec95533896388a5571c45011304d79afbb26e1d70e594a53057812817e87115051e2799a2b5874b2e380319056398f0c48522e60a8b88a140738 0))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c17 : Covers s17 := Rapid.close s17 (.cut 235647457005
(.win [0x6e44802d7c0cd34a0552e,0x33df0ef8517e4f4e60552e,0x585570f2ee0a684e60552e,0x4c5c65a9233ce94358552e,0x21df09a5da5527b402fa,0x13bf217a9b80fb544553e,0x125885acffb10fc0153b,0x567661765b856e032c2,0xabd331d8a25c03cd0350cd12,0x80901a66f3ad33a54348dc0a,0x237801e52749ce32f78a7c00af807,0x48e3e3cef8d17fd18d52e,0xd9d77faf0dbb3e2834003f7,0x577e35d736ddfbc5b2afc10c8194d76509aca9e03854041536,0x134150383ab64d1e3032fe] 0xce024c0bf56fd93f4e377ce59a8e0b18381c7d0e4098a856474d5c5189d54af5255e9526d2ffc02caebfcb2aaeb6a79bbc980e837655fe27dab2d3e7750f402d26e1849c7711c25fc5752bc5e9f5c36ef0260971e39c0058c2765bebfef58f7a6734ef7bd161794cb6e2361d7b433539a8fdf63b6ea4505e12d51c7886ee244536db2d7d93239dc8c2cbd5dd7d19a57bc886504d9302bc4f4b6e75edac1091d0c4a8d9a33b7e9b06365fbd3fb3b491bb2bce74a913bac32a00f6b429ae27a648073253512218cd42908b067dda8daf948eea8c242c5e6cc05bf4fd348e0259d080dbf80d1d1708da2db896080b57cf7802d4f8d1ffba6331a6abb2cab7ee9372e382296f37967642170308f8d6dc19a733f04d220b69e1877ed8f976391e40ecf66b15e50fe514e5fece054c9e1924f05f53395ce006985014b0c26e39d62df6ffedc4e195ff2a6ecebb3e18219791aecf513e449d6edefdf291e50f51bc20bcbdbe100b295e5bccdfea84ac5184bb2d3e21041926bfbcbbe4830f2b79b95d6deac64118b6cd4dfe40785575817e43e6837218976b613e901e43475be4e3f401b59a58931c5e30b048efba3c51e180b0a33f6cd97e3842ebf2408fefe68209026b2d6c1e287aa850067f83e081208ded2baebe90b30b369d120fe20203ad8f00dfae01434648d7ec7be109096ecbc36ede018bf157f8954fe08c381a42 0x86bc1219e9e813392c763b066101)
(.cut 237757650669
(.cut 235614361325
(.win [0x5260e3912364dd02,0x21f53de9e3075ac22fe,0x13638a9bb9338153b,0xd87a57aaf5b1037caadb,0x19914f79567b78800aeace,0xfe69c79fa15c03fa,0x1d3b50b97720a4378dd0a,0x70e4cc7299832c2,0x1232c5ad55d0ccd12,0x20636541ea737c4cd3e,0x402088665d9efe2a64400af807,0xee9c07348bac0360bacb] 0xc9018667efe3057b5fab5b2698626d5f8328e4498a4cb687ff6bb4cefbbbd7fc7c236efd243c9cf9b80214877abcd8b7549499edd3b8344e24dcb8b4373376d696ae5541df292f4f9504f565a338f90afb7cc3b4d926594dbf42f122827fb4a6b1e9f7afa1e8b2678ca2aeb598bdb907b36b4ad75d14bc5b19d7b6782d192fb6ec54469d553f4592df5a8646031083d6e4e06580122095de32d00e693a3612189b64ff5137b64ea9ca91223e5e0d7d8ba123b7f3930935e8dbdded936b44b1bbe55d183dd043f85a24670533290537d236b0673ced3a1bc5ab5cf528bbf2daad3a40f10dcb059e3b12deee6d79688066be38bfc11d314a026982124a49b1cf0405961541b629219885816c00a0b9179a78a0980a98a19f0a56600cfc3e30716fad322c90a00273e52beb0915f9b0ef1415a1b09b01f6d746ab5ff5e3034b7da3cb8620a2c25cb3640c702cc84650241fdb350c4296fcd5e8f8c447fa4c6f76416a2ef2076205f061c1b8c42831627dbb8c28fecaad87601fa7c9be362903f554b00c513f3e456179218456d0d1b76a6adf533e5e082b82a92afd22212acff7d8a1598033f0f0808746c9e2600c2b13c7 0x7b9babd198492d95c6db057f0f2e4895cce491d601fde015111bb5d8a37450103)
(.win [3617991688954,43673974529282,81880770333647614,0x50d28f37c8553e,65121010324795,70940504622074,0xf345658b4378dd0a,0xb75930432c2,42276899573010,0x1558d3252d8a64400af807,0xf03e2c688360bacb,98166206106939] 0x1d8780104e9d084b44b34aa52b08114cfda1b76c144364207cde69a90920e20f01ae50413fbad38abfe12bec43026e8d4607469d9ab71574f39654cc4f3506314e2176e6ed0e38fec4112606f9a3ab4e38fbe2bd7255027fc68a1cce3f446ee4d00ee41553caba6462c6af8df4289f9289f4a743932bfffb40136b6a524a9c69e12c6fd5afc533cce712cee2c92dc80f16b52871b71a52cc4ee822572ebb2110eb638207058e3a5d6631e60c1a639fb4628417a788082f4e210a32d941bb1d6d10e9738a3649f6282b623860e68547ccc1a0b35 0x406140abed9542e081))
(.cut 235610168173
(.cut 237791205085
(.win [436074445288174,0xa5b70f724552e,562888148538670,324993025018,0x1e0e9ef0398cd12,0x21a1afa0390dc0a,0x95231c24d52e,434453873655,0xd7c0fa0374fa07,756576626673150] 0x1a02287fb987e7d146e8eee15a9b4d986875f5076b3e1c9c83a05ea8e8d81a0d5157f28a6458da3a479d9d8a2e661125afa45cc8e353a8d72d3ccdc328fae056d1a14f170f4aaa988e03dead57bf2e59b3df76a3b9b5acbbbeaa1f0f6cf1efd056ade2a21c6dd1941800b791934168c561cb6e5f6c5fc4bd82fc3dde63f70983d05eb1e87870942cac7f284e1fc535170915fd21a23200bbec62b30140ec0107f08219ec1220f4002bce1e2718009d8321b0005dc674a300314ac1099b704a5ac013430889ac44d7300a1307c2 0xcb881d8e07208208e189e78b02079f8a47a281c81f7a115c8207228a789b7de7e07a5e2081f8617e17df85f82000881e7977605f5476d5e7c18285)
(.win [0x4925a7630bdd7e6832ee,0x166c1dbd561dc3884552e,0xa3e4aaea1747cdd84552e,0x3ecb776a9033ef724552e,0x1e49d510c0c631802fa,0x7d10c58a4ffdd7e6022fe,0x866f20dc1fc9a3934553e,0x1429389ad718c7c153b,0x144d53836d69dd432c2,0xc0730404e144f2f0398cd12,0x18fa86707625d53a0390dc0a,0x2a1f657b7a9c53a0374f807,0x12fc4272177e51c24d52e,0x73fba4d693dc70e0394aad9,0x22fa16e5098617803f7,0x94f7ff062c13a0374fa07,0x69622456a64dc391405fe] 0x1e163bab2a3f437f9f01b6f2fa7b4ebb01fce91e6c688c74c44d5b2b4d09689728ec93576f952b001bb80973cd3f3cf07f7c2fce89d6ee35c13f0a1b0f731b9171e8768e6a38d04d89dc0d5da984b6bb83ab763370984d8d45b0edbc46408d8e618c3678ae8e41c710649b9497bdd0db21def72ca011dd826dfdf9f9cf6d97168407c67357b2a4c73d3eaaf59bd6b14d6b6978a5d79fb8213f88469cf9e0dcaabf2dfb5c15654a48af4e66b9d2f1875ee3021636b1feef9fe879b836240f5b55b66d350f373db947d4114705464f7d1c40c9d1ded8b9f9333b0abdbc8fe127ccf71bcdc2e55f6d42639994d9c99c63b3917adb91212bf85175a115af6ee64d16035d0a637f60e7646d506a5b35173736e6a1cb2895578f6e6a24a797c8d4cf8d43f2f80075ba181835f000eb7430306be009ad173d2b5fc858f760a03b9fb859f3eb8e8c5f081a54a59c81fbd055f1bb5840dff906cff619721fc00ef72f66fbdfa41fc371f29bdf296c22e6aad337e0615fd0a8aa0bec8321f517dbe2c2086eff384b93b5e98101e63cbfbfc826828e56026f94410248515d1f00b89744d7803f428bb3e99c8dc6a04f05736991f941806dbf2b9dfc8a35183c 0x5989b5f0d020ef297149dcb852181))
(.win [0x63914b81aaf3738552e,0xbbcbb78dc2fd878552e,0x146f96dea79e5e0552e,0x1788b74feb88402fa,0x7efcd2f22c71fb022fe,0x513f6de8ea6b7e4553e,0x58c2da865c340153b,0x4e3782f95b7b403fa,0x6931a8a16fd00d2600afc0e,0x352424454fed832c2,0x1b4f5fde6227f78380cd12,0x1ed8552a62407c4378dc0a,0xc828169a3b25236a64400af807,0x1382b1d3ee4f6720d52e,0x10d99f10e45428437caad9,0x1bfcc7b78a4f00d1c00afa0e] 0x27a6f54a7d916dea3d1dc60513e14948c78b78322fde1a0dfb350bc5481bf972c9c50400e5745b85876c27a979e5c3aba508be018677e5ae097f08cfb79c854930e9a4c54f2b2eb3a8c71ed56cf4dc4d14d0acd18b501f5b519d929f0db13334c218e726d0042c8b6939bf2c1d05d61732faf4d114688aa28591126b00bc9c7e362d079ebc55441531ae4b186ee56fd838e224ffde5576264f845d64928d02baa2f8fdc43363b9125c47d75954bc70c7ed2a59001118714655e275a064979017ed2d6c5fe367471908f5f70f7e76e9e97f954e96178e6e61e4c216d0dd25db2c41e3572bdc02409471cc8c955d80a78e6f4ec27304c44f9b8260d15f810f31ba2b7c858daf143b72382613cb94a8f482dd1faacdf039d14994b3c7830e050d924704cf54d0491621332f4e5bffe09a95b22316167a0899aba310d9a27cb68c407d59e379f6ff1c98dd7adab51f74d1a500c482f8c43fda1e04cd2df3240ff05d2e1e59b6aeb68e7a82e14b8 0)))) (by decide +kernel)
theorem c11 : Covers s11 := fork s11 237794868075 (by decide +kernel) c12 c17
theorem c9 : Covers s9 := fork s9 235911691099 (by decide +kernel) c10 c11
theorem c7 : Covers s7 := fork s7 235609709421 (by decide +kernel) c8 c9
theorem c3 : Covers s3 := fork s3 235643721453 (by decide +kernel) c4 c7
def s29 := a s28 237761844973
def s40 := b s28 237761844973
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c29 : Covers s29 := Rapid.close s29 (.cut 235609709421
(.win [37142265089534,21490322944766,6067095384830,987495045018350,0x9e04a3032ee,15978734329,143107607826,418386476289342,0xee07db844d3e,8285903529574902,288444908277,0x2500f2f333bf8fc06] 0xe7fd8a4f6c256e63d2a21e7f1f9ea00ed8e6aa8194f65da97e896dd59942ce397266df938fd2381b531f8cf87aba51eb74d150d619050d136690076a21b60739617cac44e744f7f4598aba5af11f42b8aadb6bceb717afe8eb3785937416ea712a61728594a6d3008b9e327e3caed7d4b63cc02dd7e947b24c8d2cbad8e7dd6819f3495a0aa34998ab4ef1934b2b61666f107590b63c8a6db3090fd8d1572697786aa8d86eb6243aa5623ee4f19a35e4a20bd1a35138439f897eb81671808120743 0x148456d724b1d8c124b656e29816102)
(.cut 235614361453
(.cut 235643722477
(.cut 237791196907
(.win [2025573331694,4846036473134,0xeaadd00552e,0x36a52026e00add0e,0x5e26d3dee00add0e,0x102b4f9ea00afc0e,0xf5ad3dea00afc0e,0x51d6f3dea00afc0e,35662427067838,0xea84e4c15be] 0x36091bdad2c957742bd61549820909581d049a23deb2ff106e78c25d7b3d576a058baa62b884e7ff6b91b02aee6c86448dd2504b2f78c8e8793f512a2ddd87427bf08d05ac346370a796657cc410728e92c34dd42f8b389ea97cbdc3d4aae955a76034a90bc4dbbf2cb1e27cf9fad7161144323e43f90f9ec75e04d6a24b12640f0ec806209807208e03fa18650534a82489bdc40ff0c60e04c2 0xa4923936ae32e91c6e4b667533392c763b010103)
(.win [5111564668252910,92476380979156270,6401808798340398,0x42e309dd18552e,0x3347bf55c350cd19,7189962738962,0x2d2b9472f9ea00afc0e,0x4dbcc6df7c0d7e,0x69f70705ec0d7e,0xc35005ec0d7e,0xe233c6b53015be,20872645587650,1456041905426,0x57d121a3c350cd09] 0x5d82c3a06c19724ee9fafc9db60325643085734b77b46f04ecf082021dbe5b5830581989d8c276435044df7d920e75afbdbd97b4989a53fd1b51f9ffce464d6fe8a162ba2689670de6fd30b6769af2139cde52c6d640b4bc4296a0dfbdb1b37e1083eb8d337825b27e8127b4ec07c89e29316f7009ef5e895eabe6832a5c604428ae39469ae005a304e2c4d8a630d1bf6693deee705e30660c615764010366202f07661ccca61036474634cdf5e380e21e48e1c8e093d93ea0e5b2600279cb6955bfbe609122609fda4e292b79600275fa60c043562162c2e4808f9e689178e002f52d60c2db746145f81e18c699f08254f0624c180a42 0x11d94924726d5c7b00448a392d72c470c23b2496c8e7d9c13392c763b024104))
(.cut 235916351197
(.win [0xe188f9d9432ee,6830238781420270,9912411986875694,0xa7d349dd18552e,302447338233,3844441165074,0xcfe05f2f9ea00afc0e,0x11e0f994f9ea00afc0e,902040661527934,0x8fd86df7c0d7e,0x4c040705ec0d7e,7452639892923,26732574020907,0x5a787f79c350cd09,4516077118185,8122407865618,0xf44f95ec34caa5b] 0x471c9a1e7fd22677350015484921a1235506c896aca4d371c901153e6455508f648fe1472f43c49dcde7913a988fd0364ef591c20ec7320660b1e04adfa03b5e0f54b6f19938eeac92d9de2523b391425e8cb614bf727778c1fac48b65db3c02e2681a80f13e8478b1923dd4e54013cdc0783c1836ad43982216860c4b42dc59d98d9004953001c6d64825325c484b1bf911369af420902648bb4bbcc912e8383177d1b621d44263456a6cc68ff4982475673c2bcc679aaffc604026181593dbe032cee804d56ec6b153f8e1eccf1426ffe2831051c7a98678c10c0f30a4a88e08c1709bd 0x6de21e46e7537d25c3e6f232a1ee5e5995e7365221e1e2225e261d55a225e2625de1e601c4322261de2622d616495221e1de226629c022421a665e22261e428187)
(.win [428876603077358,0xfc94358552e,727369305838894,480475620089,0xf1de20c350cd19,0x26618f2f9ea00afc0e,0x1db00d3dea00afc0e,39885461523838,68236540644734,111176586683,491029009707,81104293088775433] 0xfa38d85f435aaa8993543f1f4c145be5cd62170225880efda4bc329306ece083335222e0c64e4d36e0297e1a72324f82adf91a62196de815b7ab487d7fa8aca135ec03f6c0503278e5d6aff83150ea52bb9ba596c8ab0c5528cf7404e68db6ce50393d0a587252e30eeb2e95dcef323c2d9f231ab266dc04d111460fe2909c680f38c1e9e1b44311369e5d5f8f89f8b8c350a34fe41e0bcd5a4eae9e64359ec75e642d266025e0169680a6e431ce062760094780935b083ab18ce6b902f7908130741 0x1f892c6e5939834648a392d72c84123b2496c8e269115b5c92c741c104)))
(.win [32585160078062,841965733425902,418683821503214,0xea624448552e,380998509417774,48673573590318,73371530886696217,0x47767bed7200add0e,290045295086910,0x400ab534ee00afc0e,0x3e8e8cf8ee00afc0e,0x6b126662ee00afc0e,0x9c22a026ee00afc0e,149960002939,0x4ee5a026ec00af28e] 0xff66624a3d797165417674d48eb4c0b5528bf13643f511a99844551096e529055e7af2a64beb4beb2ca5ad3c9954a641e8f13e818ce78e5abd77145b768d5ea579727217928a058e542dbf54643b02139b4d4c128690f948d7fbe5df111381c6a4ce402797bb429de0d1f30e723802f6cb3d2e50d870c0c23c088ce306f718f763c6233608d73502ba7c08ab6590130c0df80070cc020db0a186ecc983e38897380838c28432b2223d963f6c033be004cb104e1fc884a4b02a61806d6c125ee08c1206c2 0x33a476492d91c8748adae4963a31924b656e29818103))) (by decide +kernel)
def s41 := a s40 235614361453
def s62 := b s40 235614361453
def s42 := a s41 235613838189
def s45 := b s41 235613838189
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c42 : Covers s42 := Rapid.close s42 (.cut 235609709419
(.win [0xf8c1cd832ee,0xf8c5d280d7e,22593720028542,0x92e1e408601f6] 0x9cdeefbd3872a054f8b1cd116890e7b8252b085391e1b446b539361e4af7f5e184006936685d38cdeeaf6b076fb6c230764babda906ce81c3493c68c45a3a6c33244cd1b4b9ddc3963c4ec71bbc65b7fa8086a6436c20708f25815ef350ccdaab1875158018917ae6b164b0913d3143441f805c937c0a4f3224c222c845b130ae0ec012d041d19746b78c42d884277092e833eca6390c300d663d5c1cad5010022438444c8080d04c9 0)
(.win [500715761447662,470650990375662,0x502e43354552e,0xdc564c954552e,0xe9d19022f9,0x86855080338cd19,819739021020542,0xb48c82a80d7e,0x364d5e408601f8,0x6bd64136409fe,0x6fe6ae316000afc1e] 0x79a78ecdc048da9c6822433e82b1e0af8ec384572034b2b51b578a48311ca344ccdd0df27d699a35fb7c20798926d3f63b6b7aeebd28cd9c1309d71fe1615a8a6ba5d0f535854b57fba74c840504dae77b579e18a4c66e465e85104c469d52b78adc53e788e0407ffb9545f1f0663f423f40e84ba04578c8fb67d5fcac69f6925ef0291df86b8efd1090927093316573c31bd5964f9a89b70a1a9b1b3c83564a21e30b4fc440b862dc63696afe97a9053391f28be3ea493d7b475ad350245407b030a46fe1325ff0261ba56478874a6130842 0x3c748e49258ec85ba4ca49256ecb68a2b6b9258ed95524b656e2981c104)) (by decide +kernel)
def s46 := a s45 235882339165
def s59 := b s45 235882339165
def s47 := a s46 235613903725
def s54 := b s46 235613903725
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c47 : Covers s47 := Rapid.close s47 (.cut 235643262813
(.cut 238029813611
(.win [0x587f95e3f3738552e,0x11413641da9e5e0552e,0x2b07e066628720552e,0x166ab9c9d937422f9,0x35c307e72cc49c380cd19,0x12d3e18c91b7d32a00add0e,0xc8fe4ae19dd84d39,0x322efd375bd04d33,0x186c25e0b1c0809f7,0x22aa3f930c318370f287,0x19200ed1d098cd425,0x193eef193cec009f6,0x9c89a77adbf422e9,0x87393954343d0a2800ab2ee,0x5a28831f86100d33] 0x3f5076c66a89d34e574fd1a918051c3f8b336d3300dfe387dbc608b5d510057abf377b09e328cd18f3aeda3d36aeb5c22cdc69c64f5fb9d7be96ac72b6cfdd044f34deb043f1fbf781da0c67fa1fa7459bfc812dd26f15b674dc1860ca31e84d042bbde98a0681789031dee5f49f3f87c2c6d7d5ddb0ef3b30b5e060ed371b9e127afd8f5dfde634330a10d25f1dbdd880faf6080b2b08080fd3eb98fca5a0308c1664491f90f78c92a0d1638387e5b2048898e36a77571e64a4c581db822d4e5101f666ce708714ad5a0d33f0a04a22c5c120339c13e6e0f0eae27cb4df8e73fad10cef3386e405363fd3d5efa07c8e4a6055da7a4ecdb20e3910b5090ff14b4ebaf98d9fc0c036376048d45b3c6276a6e02d1b96e73a973cdba70fe84a3afc38be3a6ef126da6d5db5dfbdfdd4411d6e2c3ff7954459ce2f9f66d8cb57b7d5ea0c3304051440f41bfa27958f9ed1191b1036e00b1a3a01fc71e38027edfe381b6357fd81c3d5dcffd87047fae2ff0d293378eff0e88fd5b4bd10670c5e77c954cf47e1bc862c13c0 0x1b066a86c012cb54a9c8850101)
(.win [823157932172025,0x286aecc37d32a00add0e,0x1933511f7b78800ab2ce,0xa332ebb204d33,981744349088247,0x37ebe89ed8370f287,0x2787eb3dd0a2400af60e,0x590eec764d425,0xb7b0513f009f6,0x6438d6bcc22e9,0x12639fb3360370b283] 0x1bc02180b80afd6f348d6cbdcd3da23c2abee7facdbd090ca168af758a30ffa6950c58bfb1f38097d45935b5f01ff222719330403559c78ea175813ee35868afabcc8c1404fde2c14be0e4acca067f11bb29ab6acdec93d1beb0f6a62c11a6f383847d3bb566d3a749d10545c2131edacdf2e5a5c417cf7ad0073f21cae5d31b6a6dc41b2fc5dc68c4d0ea3423401f7fe981e5476ace549b351a648ecf7a51268e15e93391d8ebbcdd55023f8e5a7bacc90efcba99956b4733b0bce1e62b291a8e7543e0f4da27a9035c1246a39e1891a8e70c48d4739c1374572e0411bb037a7255101c21d1595e8015c8b89830ba7d4265cc1e0cb6 0x4fd34112cb54a9c8834101))
(.cut 238063367915
(.win [0x79fb89f0432ee,0x44f3ec5878552e,0x2e316e65e0552e,8158746780409,0x23385846c380cd19,0x3793f8b037caad9,4073568340471,0x16abd79e8370f287,0x4450fed8364f406,6428262141235,2324711353045,2613639121271,5342615053033,0xb0234778370f207] 0xd83e20cbc82f95f42466d71a3aec2611cdce4a13fec18528cd9eff535aed7e714a2078a8cf9e9d42f970e3c5c079860b8487424015602f6a2062ef32d298853c1ad050dbe8cdc30c26adeb07549e6ac8a358d2a6262aabf49efd6487a9e445810a94366c7f819625276004a0b8614336002469f95552ce803dcfb2235d2e345fb38a1d6a6689a401891e827406539ce0275ea83e719a17fc06ac2afd8022d1e6345495b047d3e0973a7800d626102a738612be2ef586238208d1b64d555d8205d467043ad9a11e6e60c762382110cae34c16093c 0xfa48dbd949a66557109511110eef32f3302be7225de222661e606aaa43d4bc3bcccbc0694c879ba49a587780ba2912ed532ed11111863222662622619e01db44454c442bccc40069089798789788883a8011531131110ef00f8722622222661de02618b)
(.win [95213502870254,496894840689966,267761492729,312263855411,109656934903,9557653058548359,0x59fd20a2400af60e,177582953509,142549191158,0x16aba3f8364f406,65655547890686,223078255923,3947375317] 0x6bdd557bf41753531dd154a55bf43d8fb2f486733810add9674dc7d8e449189b3666a3aa1d2372ef2269862c46b8c4ad9e16341e73214f6c32c17df3fde92d59ec1a6940b19fdfbddf9b68543fd224d18697f662f940e667ab73dab9b3bd1b91d2652fdd16754cc8708f6ca014335bb397e5234e01c16da668f29f40d9e866067bb763ebe7237527593e5f0705d13ff1a28173b4de8265b70c4e84b4c4151f8d4472122e0122e010d907e3016762076c0027c0258b98dfee0e26c21a298c81106c3 0x1c511eae376d705412b5ad6a4935192bb1cae4909213592c923702d91fcdbb6b714f92c924b63701a106))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c54 : Covers s54 := Rapid.close s54 (.cut 238063368939
(.win [41044536210158,152777007865,0x87a58d0368cd19,0x4a99928364aad9,419043757363,0x1bd66d28358f283,53729298935,34373948453,0x2450f688350d40a,0xa62b508358f007,0x278dd08358f287,359810214613,146280826169,82399463799,71368459561,366392923173,6042162195657223] 0x14fa34e57b4cda3c1b3e88aa7429bcadbf671275a2733f1b43feb294271013ec464d0a7533ba0c0e1f9cdfe59c9c982d5861ae587869a6fe183d549ac90d2b6e38d0d1ada0d305b9f39047d31093a7e997b7b2460e824a652668f291fc2967e7a831d8d5e45200816fa015b73c638fb7c9776ddc66b0d93c93ebd01346bb0e99f787974bf2b6977795d635fd2bc9e15518aa02b2b3406877d91789d4f96e92758bb823673aeea079e1c07880ed8949990fdd80d7588812073e 0x1cc222a621e265de0ee21de2a59e2661c80216acee5a1ad566622622222661de1e1229a222225de6018185)
(.cut 235878144877
(.win [0x2feb8334d84d39,0x31e90c9eb7b78800ab2ce,0x4d06453ce84d33,0x1994c5519b50370f283,0x5aeaf4c21809f7,7840132237153317,0x3a3078d1b00bfa,0x1ea080fd9d1035cd40a,0x3d0abfab87d32000af40e,0x627560e1f02ad5,0x2f2c4d75984539,5602375735184691,0x6e541d98422e9,0x19473b69105c35cdc05,0xed3ae9a8cc035cdc0a] 0xa56ff2f1c8113e87e969b8553c5aca838c94fb880218a56f01cc984837bf0582ca18668fedaa107e5fad2c85347be82fb8562a8ff3f5bbb104fbf4adce18be3ef3bd12a3b31785faa90e8dd6516a2ab78f459bdb4ff70b337d2f0e777419123fbc05a05a54d6b4f94f7958bd028fa69fede80520298656380090b4d2b2a13a64457841ce18c6ddd584492333649a23dcb4f209a93fad7126fe6294fcb05f0271d1ff091f03a1c1b9e01636195f36f3f6fcac529ee46ff6dc577db6edf91227db14e5e4dde3ce7adf55a77d4f08c09774b2678889575fa86bb671d7945baaf4f43706fd25586e82dd7c3df58a477869b593cede68a537211b81520ef0618a9077838849d7fa96088a64b05924decb716a8d8f19df86212fdb861836bbde18417eddea628e77ae2f8a0905cc4cfb4c220f3d 0x1b04b30124b2bb149038101)
(.win [0x71770c800d7e,44662565589,0x60d580368d40a,0x4523340368d42a,105735269077,29196553523,0xd6b8068368d408] 0x1521cb002e621ee8e3ff6116cc06a9d43975b90841d052af3db884350a44e4ad57bc020a2dec15e79d4fb5f883294a08034864fce27b2950cce86f536ff8443952d110ad2163f56ef10fcabb5495da6ba8caaf3f27283834d18e78acf36d7308ae5b59c16db00351a1cf1c1b4aaaa7e800754c5c7ba84124236f64c68e6194e18096086c60059e106fe2050e0837e402ad625186786a608346102ce005e6082ce0803e0038e319de2814620b7690a5e3099e1822c63d88e00a86008ce20423e14395e14c100649 0))) (by decide +kernel)
theorem c46 : Covers s46 := fork s46 235613903725 (by decide +kernel) c47 c54
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c59 : Covers s59 := Rapid.close s59 (.cut 235609709419
(.win [676640381481710,304730960057646,56802072352046,68236540906878,62602188688766,0xad005f00d7e,5916747001557639,288001513491966,287313494518,88208615671135253,0x3cfbb60334fc16] 0x22a58486cf2d701d88373f9a640af1a0b065f295d90fca1eb703dfc1559ab5e2a512919f1a4e50c25d15bcbdcc77a497bc4d54b8f539e1179c80133f76d490411dd81631d68b1942515c1b6956812579dcefe83dabde437d39b86327860504b90c6dba5bc0e772f2e3bc379e8cf15f8b58205e807e1dca4ab6ff1b21597fbb6f0443c0c52eaf6abca31ac89f6bbd803f17afac2eca99b0befbd4b654e255b9ffaf0cfd7325331edb54ebd77dfdebfb4c3fd491829bee56ee368564514c009ddc20a87ca0b93ca5358081206c6 0x39a48e492c8ec0e12d7347aa9016102)
(.win [0xc350e44c32ee,338540942611758,321638530831662,0x3a009dd18552e,163197494009,0x6b41a0c350cd19,0x7175ef3dee00add0e,0x9506b5380d7e,0xc9e78c0340f287,0x1cc9c520340f207,0x80af93e80dfe,17786353243582,28792206939454,0x79ab2f3de400afc1e,0x2e280b2be400afc1e] 0x4c27e87aedd8d41c770dde9b43466dd5e48048191c4e06ef321a13a31bb537668f800d6634e1c396d2f6daeb92d5401f5aaf26ac423dbc26a13410e205f59b22342f92a642a5da666aa7b862492784b44306d3e7781ecef7d366bdb36db7354632ce97c520afabad899b919696eb212242d18c468d9fd420d807cce0f249f7a4b0d1d65dded020d42320b2459dd833bcae14746b2ffde04dc7d220bb3526673a103a48a6cc4a921232af565efc7b9668fe01e959eda48f43250c5f586d754d368093f40cb38881307c2 0x87c123924b23b00ac4ce36e43b4232915b5c92c741e103)) (by decide +kernel)
theorem c45 : Covers s45 := fork s45 235882339165 (by decide +kernel) c46 c59
theorem c41 : Covers s41 := fork s41 235613838189 (by decide +kernel) c42 c45
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c62 : Covers s62 := Rapid.close s62 (.cut 235609709421
(.win [0xf16c70a3415b5fb846540ca4dfe,0xe765a2ffd3c2d2e432ee,0xf0924789e4036c7432ee,0x5194430bda05a0d0552e,0x7f9b73d120186422f9,0xdeddc7737126dc320cd19,0x7ecf603cb5edeed7200add0e,0x593a9170bdc36ff8f200add0e,0x402ada06a923c84d39,0x62fcd59911b53af7f000ab2ce,0xa927766951130342e00af28e,0x58c8af5ec7b67f7ee00af28e,0x53a8f409e7d4326ee00af28e,0x1941d667e7c68d408601f6,0x418500f08eaf15d7fbd8cfc06] 0x10618d7e1779fd699ccf3ae38406053487597ac1e22d10afcdad87bbf3d14449e651fa58e926c7ec79338f9b6f319bf9ea7c920666161ffe33ea2e55ad0eabece58495866ddb74c8a26c017618aeda38a31a107a08fcf5bb2e71848195e045c49501f1c8ff3c598104269543b6a13191fbf3e47b6d3dfddc75046195832f742291535bbd71601cddeb23bebf0fbf97a2e3c445bfd45ae35014350a590c480f4c24fe3b6b5384a11f0e0188bb0b97d21c6d06a753b4252460c30e6007fd28d3153b3430e25840753245f961e1f940a25f2921f47a9662d913ccfb521cc269b16085e7dc0c54e8cc43ef6269a4bb9b91e50ef395b88772518bb79173d28b40d799e401cac5de3a7b5dc8c41b8ba1ca14304c4cc4f33a3e107c6cc536b61cd7a373c45582ff60c7f821238cb97440dc7052900a978d1e48d79c3de5b7c21855753badb900532d80ef883d50fb518f40f00e482d70c0dd4e833439977e83c6fb962edd9def097184fa95969edea0471a686cba278c28e9a75299c78e0dc116cad6a5d92655e809e838c094d90617c53cf151d75cc4ab8e185057ce3af34b0586c9ca8a1f6b265979ffd67d402e7daaca6aae0b4df52f5043c810e66bc2dc3ee581880506a0187155b563c1cab6102c499e3eaf57042a372d26dc77a22b03663fb7fc03d6e2a37f4578aae362ae879b20a321647 0x99f856b2b4096b9a3d548dc22fe7f50115b5c92c7458102)
(.win [0xe582d2e432ee,290038384702190,338282033722094,0xef41b208552e,0xc8edd6c320cd19,71054675257,0x1adacb342e00af28e,0x1080ed342e00af28e,0x799a026ee00af28e,0x1f5d3534ec00afc0e,0xb26a0cf8ec00afc0e,0x799a026ec00afc0e] 0x4cbe5a5676da390978b107b6d424ac70c874715d72f59c09f5eff028a88c30eeb1872e9b7f65e1155adae529180eb4efd3a945e05214056ea8723550ca80909e05a08c5f78c7d07044bc86c70d31877a371998e0a1b634fb3f88689dbef8249f04138df233bb810e99a33cdc1069ce3815c70484e027dc818f90ceb01506e34dcc05bf659dcc222da09c3a80fe98e18f092d6a38ec4028fea829e705e9eb03dd25c980a3b00d4640a923040c319e17fbc306d3e09d3e66ff8417b38dd64011ab0c4fe00248b1ca120646 0x9c115b5c92c7416101)) (by decide +kernel)
theorem c40 : Covers s40 := fork s40 235614361453 (by decide +kernel) c41 c62
theorem c28 : Covers s28 := fork s28 237761844973 (by decide +kernel) c29 c40
theorem c2 : Covers s2 := fork s2 235878136685 (by decide +kernel) c3 c28
def s66 := a s65 235882330973
def s179 := b s65 235882330973
def s67 := a s66 235911691099
def s88 := b s66 235911691099
def s68 := a s67 235613903725
def s83 := b s67 235613903725
def s69 := a s68 235878136683
def s70 := b s68 235878136683
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c69 : Covers s69 := Rapid.close s69 (.win [72953556382446,21864921180894,0x7589d2dc2ade] 0x8222d1a5c64792c35173d6cc0d9c949564a17d54bfde8c74006ee093cd28165520b89255967c92a1891cd09dff53b572896ad4296db9a58fe08e74249ad0269c7418212d420d61092801cd00b9e015cf052b20334d1b702433406e003cb385408708233c2a00140a003364300700a0f05ab 0) (by decide +kernel)
def s71 := a s70 235878136685
def s72 := b s70 235878136685
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c71 : Covers s71 := Rapid.close s71 (.win [55585350103790,0x5d0d5b902ade,22598281865950,0x12ac8da43f2ccd33,39084695751678,18518123241] 0x1cb51d3935e8a3ab45dfdaf2d1c9c1cd8e0afc38867a615d0d7c04a91ea289abd1d996db15964e0f85c41459ea2781f980be63df35a438adbb6a10488e8f33797970d96da43184a7965cef1c87f381f843f433b13a24d3c4d90b35b592db8d1be973ba4da640d0fabbe8e526cb8a29ed56d7787136407c32f284f5488bc227cc15104ed01bb21151e61a1480d04ba 0) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c72 : Covers s72 := Rapid.close s72 (.cut 235878144877
(.cut 238029757277
(.cut 235609709421
(.win [59566728162014,221161202377,0x10c42eb87c3f4cd33,160088466169,0x588c6ec374cd39,59745469753822,0xbf689408601f6,149289698037,0xb27c6a81c3dcfc06] 0x11091ec3d7fb69011c0d32d9fef0ea2db4cab240176ef9ce271ce952c6d58e0ce8bbe74bf08eb0226f12d87ab67f07a182523dd3c3eb203e6ac11eac738f3e81ea32f837879b9019f352b781b9e4c7c84fdc7a79854a0525e0f197659a310e2348a1c1174662cc81a3e0ecdd86e35108854e46124aafb21913969468dfcd712f2e7bb9a7919b6ce00bf7949163d87d50feb011e18f76b030e109ae504f361ca9e11f5e102146441e61839e30d7e29e5e40d8e007cfe05b7e195462072e00c100646 0x1c926aeb7658bd13cce3aa56859349248ac75611b95d9239412104)
(.win [0xa09d89ef832ee,7624206727260894,745296911674078,1770276004553,0x1b7efddc0863283,0x3070111b87c3f4cd33,0x44c5754c374cd19,0x61cb6e4382bde,2870554665721,0xec19ec22f5,0xd237e01469de,786667027065310,449918272504,1880697603066,0x665c7958364dc0a] 0x1c1254259f2d123b9bb189d1802a942f99baa2b2cce4c03cc2328ccdd29edbf5d4bcfcd0b23f28f24b14c3e3b10ac442ccc2a6862ef81de1471f8457410add92a277757054cb014946038c64a7ade4a6a1a5678f70bea874702b43494b26d47bf1c08cf7886b35a4da1e48e8c167f7bfc72575f0db61251d30ee0118b1cb82352623208daaa2121d15e5f0abae845d320fdd4eb07a0aa6d24405c0006b8b9bbd58e0ab184b639f9035a1d3231ced82392702a051a4049fc4027de00155b402cbd840a6feeaac70e18c1508bd 0x220042128be2f7c611838612907b9f0841f1846302eec41f07c5f18be0f8482c2109c24f83e2e845ee006e42ae57a5e2b18332a934107c21084211842101e0242508421083a307c422207))
(.win [0x33055d2bd94d14b2fe,0x70f6e3d36cf8aade,0x2ca7227def46cf82ade,0x569b647ef67822c9,0x247c96eff174c0863283,0x58f02ae7a7bb089425ccd33,0x1b1f69f9dbfcb035ccd19,0x8b3190579f7822f9,0x4bb7bda5c9822f5,0x21049666d746ce423fe,0x5e43e2944a069d6,0x1df0f1f8be5f3a7800a962e,0x314429a53a029d6,0x47e971e5bce227f2843daa7a9babe3653311e9227,0x2a215ba2443c60360d426] 0xc0a54cfc91fe85d00741d17510b2dfc7d22a50d1989ee97bc908fa6ed9f50815b935376f76dd7c59c09bf61ae91429b072fa329dc908834063f6edab129492b1856d208deeaa1b708b8a98e026537314b0db125a1e73f87262ccde68cc63f411605a137e64e3eca9e87b8a0caafd595538724cfc7c5779e801b89cf30dca32ef51de45332d6e0c88b3d4fe7a17a6b9d08ef1ace20ebfd55424b0b72ef53a9451dea6c17a03a872de5930d588ba0cc1167e0533a1db1c7f08d66bf2247bd9ae1fdb5c89cc19c9ec7f29515c04768ad30f450862c44177e2f672be0492d1b952b84c05301fd72f1b894458e11295d077fd5ba2d406175a9bfc6c06d15bfbfc2bd922b1e12bea8b9f40378d9d4cad12a2c249e46bf4d295daebfc1d621568c990a0350556a020b63444ee02c14971105cf58915c65cffa8beaa7768665e77fd92e4d1c37a0391b77d943259e5a7791f463ef6bb392660ab94ce1bc1ecf705b66bc21dc7db25f345de47d2516b76ddaf399a9703ebe113a794e220622426af428bfe35b3f356b4862b1341 0))
(.cut 235614361437
(.cut 235882273629
(.win [0xdd8ff2c5add875ac2ade,0x215e366967ed360cd33,0x17addc5c8f2c76c0374cd39,0x13b040f47fae6e822e9,0xba7efd6702bbc822f9,0x1e2c815ae4aad320378d528,0x28451087adc85e0374cc09,0x68cda84fb987ed80370f408,0x2a2db9752be67641c2bde,0x44b507641791b4f2a3,0x5df18994101410983c3e0f2a7,0x5c909494f62f641c29de,0x191e2cd0e2450b0b029de] 0xdbca9bd2b0ffa217e390a696fa190c09668d487cef6ec131368b3d4a601883d23779540f11f2bbab513c842952ec63af526f6f95cbeef25742e60c64cac5a3c01f454174790ae59a5aa8fadcb29380ba9902d53361b2c8ef07571098c86dddf1ada520e3dc7a64e784c906bfa477f3dbbed8d1b3025b7dea5ccc677f2084fa013f2dc00c4713780dbf4d01308ce33741f838f149c3d05fdc0243b307b0e63cc1eb30cd64d46581b29e03a00cc591dbbea4f95542aabf4a4b334590bba7d244adc281b172a18ea6c52228d616186535aca3d8233badac863ef0d13b71c28c563dea9db69a5f49d98e5b1444b8611ebe1cfd326df215598a9ad3fad59a72ac41fef2c97ab863e28e319ef1a30e8f77c31a1ed141c7fd69543f650276cbedf88e744f1db0776c973936ad5692ca86b1b14ee52d510a58cecd5818d77ca39abffe9f731fd1db2a3706bdf403671c4f55f37f7323fdba2215b396daa5f9219cb6ad049d6eb43f736af420aee3c598433d8443c7024de961fa325c2a1eaadaf0f139413317f08fbc2ba17cecba0022ef3c0fdd743e7f8e4026c25d7cfa23e04206f8559f923e843cb9b56c929c601230c5a0f3380183fd088404f0c04a5ace8dadec0c3417bf 0x2daf602a868420b53d3433d5d94c20883ea087898988a87783cd9622870810f11111131110786a023ee9c21de25e6221e245e184)
(.win [91976692483018035,0xbb0d577bc822e9,0x9ae860099822f9,0x1578ecc51f00378d528,0x15cbb93ba370370d408,0x42611f034db0370f408,0xd86f2c2764382bde,0x1dc586925748360f2a7,0xa7e4fe81c829d6,0x22a508f8c2e6ac00ad62e] 0x1e8dee5e90c6a0d3fbc0a33a6e93cb90e99ffc7498a36b8d49ff68b96269a557e8d325b708afc28b4ab505c4666c61926be4c593d5d70ae8164cc86512e21d900f14d6328a2283d979c145b030bdd5b039c46be8082e71a92fd87aa66f0da55ecb3c398aa3862ff43fa90ec9c2a49ba7649554becb5fc981e7e4e356b7fa9a37a2729508d4d6080a243cb960fc7e08cb0d6e69dbebbe4a3c4eba57fdac780309694617e82deca60b13903352d8dc4d7e9963753860784af0bf751570eaaa9a054992259e7eb79249104e2758180da439bbb487b4fa89daab69680c41cbb94b5ac58d42bed76211e4a4ac05fc5dc9c1d7931f16c3b9db4c5021ae503260889842ee407c4b681699aeb02e56fb4a634507b80dc0144205f38a25af3a4f04ad5cc5ce682bcab535e845461157d803b599d9fc0849c9690fd390d6269780032a1d372c19aa9faea0c240fc0 0))
(.win [381621036659438,323894870813406,0xf331c089425ccd33,123114627817,0x54c610835ccd39,152709636857,0x5708e08360d528,33382736888,0x1ac71908358d408,0x1315b461b800af2ae] 0x11bed8f758dc74bc6ba61e53a1f668482d07471a17382581c145844750c54e8a25db4ff5c62d0fd185e13461138caed57096adea277050d2e30f06eeac6ffa80ca57fcf1b6c33bcb0d5119f94fbfd7a56864bf05d030cd37f1ac22803623b48249fcc89df4b119cbaee9c61b09663d5bd4cb0651c0d2afd75446283b33011e221c29ac0c434e0a8c593be6ad820b9b5c32fb64e98867deb51d58329b011fb37d6f5d2c701318039d082f4bb3a2a78075efe1a178badc0130b3068bcc6110644 0x53a472cb268dc1a89639252ed86e91b95d9239418103))) (by decide +kernel)
theorem c70 : Covers s70 := fork s70 235878136685 (by decide +kernel) c71 c72
theorem c68 : Covers s68 := fork s68 235878136683 (by decide +kernel) c69 c70
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c83 : Covers s83 := Rapid.close s83 (.cut 235610167149
(.cut 235878144877
(.win [5198806044652270,0x3b30c895b902ade,75744847395302110,0x8e2e0fe1c08622c9,0x38084e88d043f2ccd39,0x78c789480bf7,0xc9271af40320d40a,0xacb6b516b16400af40e,0x1208456e316400af40e,0xa71f354c0d33,0x7780c2f40330d42a,0x7176af40324f207,48801629139587,0x64160ef40320dc0a] 0x7bdb3bef8531ee2279f1d6721aed5d53886677efe39fd6d4fd4d502cd389436eba205f094d68e3f56351145d6448bd201e71855f5c2db025dd5fd6c273196b9a8836b737f8720bce9036da8fdedecd05b487c08dff8720a6fce2cdb807167113f4afbfa57a9bb0590ab98c19bbfe40dd70105f99e5c73b1be22951f8508afece65d4cef821fa85e4824bcaf9701feee21e4d939033e40e009bccf8046086e5816ae3ba02449e295561ba47a7cde09b4f2b8a173dae212b3a782325c2e289e40786107240f94c1a0b32 0)
(.win [65032558750430] 0xc8475ede07b65189cde0ade6e8a3ac242827f649b6751e1648972bb5c8d5cc277f74e98e41d3900ec696742f63c1430dd0fb0e1d8571129be991d212534a303cebd4c74ee1b7c879cec98043f7e45484bae422e31481870d28b3f08217440c5f86f94a22957c68f8f6826f18c4a084b881970080e0530 0))
(.win [5398231967609582,370442748048110,0x9d8c2d2dc2ade,8072931441388254,70274397252318,0x43aa549c0863283,0x2cc5d95da1bd94cd39,0xd29eeac11bd900bf7,0x175b51534318d40a,0x6b7bf454318d52a,0x399176026ee00af40e,0xb6eec0342c00afa8e] 0x649b780627d5f7a3fd77eb36b8e5607307c646bdffcb44cf06fba2fea6738866f1752fda2d254a60c07fc5459d457f963ec09f2b0595765cbf9cbb5f57dcd2520df0beb5cdaa1e8ecae43176e1b9822a3929b83dd11416763b7b40a0b3ac9fd78f183ad413a6e406f83151d077220916ab2962fc67e619da3e1aeb0f039b7e0f27d1900b0bc2128c6180d1f0c83f1a42d87c00f15ae1d30bb102e91860944dc0b29ce2907e33020fd781741fc30c82d66c42b3088387bc398ec100d2e004d7b481baa18751ddc0086c9e0cc1508bd 0x1ba509aeae6822081)) (by decide +kernel)
theorem c67 : Covers s67 := fork s67 235613903725 (by decide +kernel) c68 c83
def s89 := a s88 235614361453
def s168 := b s88 235614361453
def s90 := a s89 235643255659
def s93 := b s89 235643255659
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c90 : Covers s90 := Rapid.close s90 (.cut 235882273629
(.win [0x5cdc8136433fe,0x86dd7e001c440cad7be,0x4529cad381bc40cafe0e,0xdd48c1cc432ee,4635045931528942,764595909176030,94065614924510,0x11fd74fe0324cd12,0x5afc81d6432fe,5069179663165918,27922781972958,7856446830029278] 0x7765b25f5d23b6f4dc54cf0433ad8bb2c355e4e37b0f472f70f6c5cfa36f66fb552fe31094b8ef96dbd7258488a3c1bc4d039c40507e64e21241939268cddc278115f967c7ac1d1de630419bd02c6b34be729d663cb4a6006547620f8c220bd43e0005851ce2b3e46f2fbf22f1731f5aa554e8a48a49d7574c4172c3bae3d79072efbe88b4c7a76edf1dde08d53e678115920913ed598476d3ea20ab09eb2bb0e44963a392f1af7261a7f9c6bb600aa25630245be71fb580d0760500fb0326c3840797809f126d061c1e55be1800bdbdac3abe003af56f05059ff6d07888160843 0x24ed91c924964900f391599cb639422102)
(.win [627323405873902,0xfa655b902ade,0x72610fe0324cd12,0x26ad5ec08602f9,0xbda4c8b243f24ed19,0xdc0c81d6432fe,2177766533590,0x707cae00330d526,0x13a2f78d56000ad62e] 0x18045c1125edda7eac18ab42a0aa2e9b0c502cc27eb84e56095308a22d2955e658917fb4a5f041042ee20df97a6967774b676e6c4b762314cdf631572c654f23969360c014f7b4b1101dae4edd84b55bde9279328b41c44cdd9840c8ab447ff1bf97077c81c135e8d4c51da8c09897c5dac55ed326f64a87374ee518840bba81ca9a49b26677ce3dac9fd71a87bb331a2bc640c0eb4c476edcf381830398aaa8b7e68a4d07a0366a7730216b798d1ecbd21c53dfc373cfd8ee6279488809af343dbeea248704489f823d6763f63712ce7d3d11661b736e101ada464384bf6eba8150846 0x3bb209aaaea824081)) (by decide +kernel)
def s94 := a s93 235878136669
def s97 := b s93 235878136669
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c94 : Covers s94 := Rapid.close s94 (.cut 235613903725
(.win [0x6457e44c32ee,65424770476766,0x8af005f00d7e,87274037953,0xaa6df740bfe] 0xcea9eed4945f34e307950b5e781e9c690b65267a35eab49575c12d7bc84ee05b01d22a60e7b261d6b5c1c865d30f612b6127d042289a090f321d36029bd5d9b70b8370546b42e1d9cc4b9fe82926def2793c7fb0e84bd1ca7e43b47485f0db6524bd010344207011dca26e6396591cd058ac4e0023b441a42098464e51cbf04cd98ee62812bf1ca0e05b5 0)
(.win [0xe326e64342ade,901750207170,0xe520b0e8338dd21,0x5db97ad240d72e610d2e0da0d33,0xa3e858c7c5567dc949c17d01ba8f283,266225585143,828469939194,0x16902ae2be400af40e] 0x2b039cb983ff362a4060429e95cf01048d8acb030fe93b504b23ab8c001eae002095b4531e37893857e21bae882fb6225c9922143121d6b6b951a74bbd10d3deb4b30e94f957e6d13ff11d57b11cdfe8253a7a4553aa5ef7a072b0097e0df2f74d61a470d096f1e2c5c2e232c2e5619e76d4e9587e8c2da4785327b5b2890c347ae582e2bbacd1ad94ac5a0ef33cd994829d957821d23c8220860852570498c58a0e28fc38bef77a4c1508b2 0)) (by decide +kernel)
def s98 := a s97 235614361325
def s115 := b s97 235614361325
def s99 := a s98 235643255661
def s100 := b s98 235643255661
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c99 : Covers s99 := Rapid.close s99 (.win [462252947286750,0xadd3367c0d7e,641374062644606,0xd90aad8368cd1a,54698451672,0x23ae2cb0360d528,0x49a63140860538,664038806241] 0xea52db08c390e18ec70aa70f35c8cb664504533bf91c4f06a09ca75de13cac6496a36d7c2acd900c5ad5d2efbd97c0e9af3c0de98e25f322fb4f69e6cd5a175d78ea40c9a746df952420658c0bc53af53d2189bd960985d6d389b45a73c859b43e3b81be4286c78d41fd8e86c02d40809033aea2d14418d387f1863f69690c8e3381be3104e6772b17ce79db8662f28bb2e1182ce215159c8fbb166e02bdc059be081106b8 0) (by decide +kernel)
def s101 := a s100 238059632477
def s108 := b s100 238059632477
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c101 : Covers s101 := Rapid.close s101 (.cut 235643722477
(.cut 238029814491
(.win [0x3211326042af5572832c2,0x23cd5c2ac9ea19dba6c0d7e,0x2b81becec30f65e13040d7e,0x20c5cde0203314466e43b0cd1a,0x3fcb86d3bd11f001c22d8,0x2e467253e88e127080538,0x19c9b89b4d3f459eccd12,0x110611df0186df93a6c0d3e,0x1d4018583cd6703e412fa,0x29a9f2c0bf8ec462504d3e,0x9a1286635d335013a6015be,0x511b4316f6542a1e26c15be,0x292651918f11c21e26c17be] 0x36bbeed2d91c5b3ac1194900904fe88f515386cb22ae0967c4204702def37b875165a20b3a2c300ff71113031c4ddf509aa80fef3317df16c96d1ab849627a936cfa34bd50ae13f3a1cff14ef3b2c1d4d4ed0b35b34f3720c8a2abef73e3709e5e8db012bbb7a47ad959e58647c7970bc2ebb8c19c570e6807324471926c10aef70557235db9779a1f941ee5d3262ee7ffcd6985541f753007f2899aecfc214796a7ad9b5417f7daddd95bf88e0b03bd7e4014a34e067e95ef942c0d3745afe53ecedb9918a3693fac378f8ba1934ffa2bb9d1f1e2f622e620be2a4b67340912f6b27b4a8a78398bdbd4ea344d87acaba8f9a40fb768c33f812bb92f7aa02636482df6e2da8b20e735b74e372ef3f02044844773e557456e1eff454a6aed1f60a244f576913cca56fe600cd05cd37ec8afdfd4211ac1de144c9b006e408b2099810bf2d27e6b174c7de8644b853a2e54458cf45391b823fb7a022e44142d50b90d59073bd83618f963fee49d7d658c27b3585a1634f739905028bd3b18aea958797a7a933af5d54efdd3ad1f3403dd38cba9ce44d1fe9fa61f363bfda43860f6ab7062d50c826f9b26c50345bab69911d5686979235b8428fa1c9f2393cbac3d161d9b2ee1612380a44c118d5d71d567ea6d787cc6b6067a10d4540743c82e4f3351b5922acd13c14003e6c2ee137c107a0c96e9aaa935e20ffa2191e28b57eb1fa0e8734308e27aeda9cb18625e6c899d1f400ec2c51824563e26a7d30575421bf80a3d1bc2 0xaf1e594a43b404334dc4d4522d46aa105e80bd822a21e21d9e2646a182)
(.win [25422030713582,248694452930,5568729834,0x1fa1c8943b0cd1a,303855051480,0x4833e440860538,81846914322,61837939450,0xe19dba6015be,0xd0be626c15be] 0xec8ded31f93d4253f1685fd208400ba1e8c75867508c69b774b868120bdc6f5c6a95989fdefe9a2f7223a20497d5684ac4bf2c31c14819af63c57a212b14075b6002f77aebb35a59683dc4633ab019937b357b415afb3ae7f8f4a9b0d8924a3be08db1a39b7a699c4740fd4fd25f36965382efca8a4504cb91c285d3f24ad39978b3286f6f9d44e302238884f01d6fd7bbf4845c6639f081c26d3e52ffd68764841b7ed5312ccd3aa5a13ab6804e008f3096d84fb6198ec0adf9c8110644 0x2a219a6e26a291695a43b452c43c3dc618898899877778810110f3113310ed23021a21e2225e65c16185))
(.cut 235643788013
(.win [0x2fa5828e44be2f44f42ade,0x642855b2aede4f832c2,0x1e6a3e76bd563e13040d7e,0xdea141bbf92319fc43b0cd1a,0xfd6aebbc6f45a4422d8,0x1d5a12e79c9d4f44c3a8d528,0x147ab3ac1ac9b4f40538,0x1008c3e030fe8614cd12,0x2d57415de280793a6c0d3e,0x209f6404cc425e1c12fa,0x823a979a05069efd29600aea4e,0xfbe959ee7b26e4415b6,0x13318c4afe2b43d4c384e846] 0x15fe88ec43f6128e26ee9d62f6c4c690ec15de0850cdb23fa4c93c1fc50f5864483d2b9f440e38274fed0535b404b6fadaff6bb2992cf31aeb5dd2f9a431d16931b8c4af365d875e92d1cda847e40637c3ec0eb71624e7421ce685255158ca8364e149ce9404369ddadc62fa5fd73ab211adb648c7c0e2d09a89815b9efa9db870033225e79009b4e7189daddeaaf8686527e5e1bbe8fcadec8871e361d5f9e4863b48a64957429b8fcd10d9bd5d892d3dca3db709bf6fe0031b573f499ad9e71b60896a7936a796e3c90ed834bd55106e2417821e2158020cab965ffa8e0e4b72e9f756e1cbb0f4c06cdb70f4a1fd721a0c473f41dc04d3d2b78dee34ebe1b63b76be79dac6798821ac9208558e673b05d302880b49f3024911fa61ee8a175f778753962204b0b6b74e9576652f91431b9e936f3c0015748307a215af7e88eeb60b963de7063b8f8371e2b5b73662854d1300891091327732780bd0eb839b68ff44bb0973d103e4b206961c29b0fbfd51e44dbfabc6bc7f304f1bbe769119eeebbd0d925ebc4ce54cd921aa1bbb3ab7ef03d8156475fa7a34883d2bdad5cb9e655794d44a4c5520ca75d13e29fddc55d7f0b5381287abb86baefb4bf378d426da92a989fca20e52f25385eca574715ee7ef3b26a7a091718321e60bbe483819be 0x2d1d9e502894132764863d3938bcc405301348e469cb462102)
(.win [0x1bea06149a00afd0e,0x98509fc82ade,0xe17207142ade,0xa95dba6c0d7e,0x6f38bd43b0cd1a,0x7cbdec6fb400ae84e,0x1fcf22d29400ae84e] 0x16922c0ca65e7cbfe39e23a3fc316ca0cfd7f00078ee04c4b5b6a8f25f7c5cca082f696c0c11ab6a5b872c5aac6fd942db639f8b979615c691ce8df0da98e2ff638248aa6b886bed9878ace5260c9e8df2fbb655b234f2a220c8784a51c641a0f33c764c2519df8d3becc429b569f0645d730309129b4bb0312e5daeb7089ce143e1ab12bfde1cd9a549d1d4acce668c99cf8df47b732a78842f611f3fbc6bee3132f941a0eb08d78481005bf 0x21b2ebe55a48caafaa5c18082))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c108 : Covers s108 := Rapid.close s108 (.cut 235643263853
(.win [7057694244481758,4010581431018,0x9cb4f0e0398cd1a,0x5f583c340860538,614319583938,0x4789a391c0d3e,0x5b21a8fbc0d3e,4416590058234,666869699317,0x8b7c00e0370ec05,956137387070462] 0xa382a9936a2b37ef18642351d74484745ae37520cc9828266fc36c0d52744387b1a4231343015b51afe97f4f3319292252cbf9a947e95cb53c78c80500e779e045c274d8e22aae57fa94f3250f6e6ebdb1a16ca8b15eae13185c7f0ff30f3704e46798058a6a9ffa7058e9605542beeeb7f7be0368feb5a1af5ce7bc940d9aabbb3ceb0bc03ec470ea517e84e8fa9d432f087c306cc6fd5e275e97c065dd42bdeb588689c620043ea1b7ea013ec449fb999bbb618531da9c2da87b9b413181ca28558081408bb 0xbe42307ce4f82dee8c4f00107c5d093a0f7c271131e41b08c6318ca4f64c31a10a5e747cdf073968c9f64210845f083e0f8c0015106c62f7c5d57be300e00420f8c2118c20f744141909d6326c66d9c98e50f04210846308420f7c56199083e11842107be11036c41d1849f08c60f8442220b)
(.cut 235643787117
(.cut 237757708011
(.win [0x23538ddc019f5432c2,0x1223aec1ba5e2dd03c8cd1a,0x196c43e9d2cd7822d8,0xa703bf9de6b0eb03c0d528,0x23c30feae83c1540860538,0x21931f1b520760cd12,0x2354205a72e1512f48acf2c8,0x2f10ac53449d0812fa,0xee8d7452afcb813f7,0xbe9bf7cab22b2d039ce807,0x107965690f8f27116c00aec0e] 0x257f6c5090f5bc924e92fb0a736078408e6edb00d01f843c090dfa13bfddd79a0a6e4fc8ccdd9d9caca05d9924ea6253105c69f88917f2881298a740faa0e7e583d8cb84734d1dcfd6f00ceb0e680814334c9474abebd080fface00ec4cee629086edebb99aa6b9b4f1c3c3a92cb8469850bcdf456c8de6354679c828fcaa25d3b3182cb03c557071c50ee92b1b1d5bab74b85b9be5c7c6411a2e2a38d6cf058c1df5fdc7a28a0a75343db76ff4a2bb182d8f6df5d8ac7ddf0e14b505f49d12acbb71e0a23bd09a15957b1b32f1caa00127d7a3873012fab3d18e64be863e68ec5e4d9a91e6fa0a1b60efefcede3c680787e363d124ee583e6569766277794f86985ef34420a9098301dad9c8bf2b52af96ec4b3eb3067849dee08a585d6c35a398dd91eae285a9916ee0a4c69b767c688eb90bb74e87ef74458d14a1faad41308522a162897bd9d28899beee4827ba9c88fc3dda8acb6a48a8a880146f28262ad9170856cba431a0ac021dbbb9845be004bfa4d5552e1828c2ac43fbef8c311638 0x3f61d2f41a12daed30b8d44083463662372b92c76545d82bab744923934d92b710a772ff08dbcdd76664a554fcae61348e469cb458105)
(.win [0xd380ce0a19c57cf082ade,0xcaa71b23467e8d432c2,0x8ff366ed5c56f7c812ea,0x276d32a5bf49dc8d503c8cd1a,0xa7407937224a33d822d8,0x134898358b7b11e5b03c0d528,0x74934e3ec479525540860538,0xc0cf98ac732985c0cd12,0x2a390db05cb2727112f48acf2c8,0x745c12d25c5634e812fa,0x4cb32088c7f1281813f7,0x3b7e4d923bfd9ef95039ce807,0xa1eea280a614433596c00aec0e] 0xd3f584e20dc964bf777bdd6127925cd53c17f6a429325b82f6e04027986c638c37c5c9f2fd726bb6f91df65117feb124fdba6d3fba9061984cd2c06ef75fc9036619a68a357a4d908157ac4a4a8ef52b8a25fd568878acdce479c9d2d0a5bf297b3fe63ae927dbc99ea66b81d889af8af0ac2fb8eb701ebd2f40338739bb9def250de2848f3b6d85e80ab5a32c68d412ee9917d131ebe5966b7b9c1f517831e85f342b901f74bfbb4a844463f0b2551763eb7460b02d739a25b65834a961f20cd07f8f6e5bc3c5da7f20a63ae4c5bee00b4eeb262142081e9491fe0479cb1c1a26b99600b1adb0c3395f34626e4199e25b2d135309889b2e136c78a161bd2abec4d5eeaf7a1ae92e46061e92302bbd05117421b9fdc8952102dbcc77dd8648eef5cd35f3be7e5ddb546ccc0464b04b5e248cf356d9613221e9020bf7ec232c3a4daa8a8aad1453c18a086497771a961defad1b8f27f1fab31bcbbb9ca7645c05e91d9a76f0148a725379912726fa39404d3d3047b407e2951205db4c62f78a1004699f1eb9ad60c4f7cc0c770972fbd5998eee5f80ade009bcebf9878a37b8160de8bf274cbe084105964081501880f2b850a5a2c4e081ad8a8b3f603b8810e7b80987f986d802180f8165b93b068230fc0e03c4e602907c3d31d097881c30df85739ab628c3a1b3d 0x3140dab319012c89ca4ed0256b0f5c60eae4b6bb4c2e3af72af033bc1391b95c963b0949f24bc542b2476391eb6417c1c1a2ad69d9248e4d364935af70fece77046de6ebb3315c47a3f087b212495c8e3b1e32f8d8bb1fee4925b248dd07c640852d76a1348e469cb46e109))
(.win [0x27623a33a87142ade,0x176a3673c6032c2,0xb4f1c5d458fc3b0cd1a,0xd1760500e422d8,0x659c629e89dc3a8d528,0x227c2b9bd600538,84012369778101522,0x1553cf575458394f2c8,0x1fc2ea58cb412fa,0x9cc37c171a81ec70813f7,0xc7274c1f369c3ae4086e807] 0x50b31b8f27647d02a9833abcd2354e9fe7f1a9497a67f61d096ea3509a34ab55d2b0d9bf8d4f02231274655658f7650d41d6f8ca8e2547550cab2efb1790ff254c2211f4cacddd9abe0646479d78bdc003ec6a957ebc9f802ca9605dd157bec481c821d128eef52bd5ef1a2ae43e35865bf7a50ace39bb6720575d37a5d6d3edffab6f9187ff4cfd5679e73f26118f28772331cf1b65feb3d8bef16f47d2e88ed01cc32a6f5527021651cdf49b0c6fbf01cca70799b8e904e297b3b31114ff968974afcc275f66b068d3e0c99e88a4c14bd04f81fc7c695209d2c9c718c12727fc6b555d43a28d181b79a2a90409073758327ad45c6babe259570a9fefae5012bd771015b58fc9cdf9d5959838d05087142946e1162847b1a678c19263da53bbb55dbe9f73072344f4e086d7c664d9132762a38617f857d3181a7689b06a4c230fbe 0x6401fa409247269b252239cf111b79baeccc40102))) (by decide +kernel)
theorem c100 : Covers s100 := fork s100 238059632477 (by decide +kernel) c101 c108
theorem c98 : Covers s98 := fork s98 235643255661 (by decide +kernel) c99 c100
def s116 := a s115 235878136685
def s145 := b s115 235878136685
def s117 := a s116 235609709421
def s118 := b s116 235609709421
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c117 : Covers s117 := Rapid.close s117 (.win [65470854869742,0x43eccc0380cd12,0xb2b8f880d7e,0xc1ebb7d80d7e,182272139986,0xc7769f9822fe,5082637463323381] 0x1e647de37fa0ca2d421bec2dc72f6024ccdddbb78b43a82b662100e8853bb2e039fb4f90c6fcc1b80cb7112c1f5842abeef094b11fcaf8e3202abcab04c98a41789a4cba160ba0424983caf658bc24fa8cc89ebfaf1792709b5a4aa8058ef9b34e0a7bb6fd836ce0367b0d558c2a08dee393deafa481948bb40ae29025d3680d77747061743ff689d20654731044c1e3db029ee3bb278a0e0a30ebaa5593fc30abc8b23d422d610c7333788c4f45ce631f97089759c8a2d6a16020f23478880f05c9 0x1492c76392b9a8246e59648e4fc12396491b9416103) (by decide +kernel)
def s119 := a s118 235643263853
def s130 := b s118 235643263853
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c119 : Covers s119 := Rapid.close s119 (.cut 235912148829
(.cut 235643713373
(.win [0xf83c5c348844c948fc82ade,0x70ec4f5fb4f8d4cf082ade,0xbaeaf6746a4d0fc432c2,0x8e3b93b13094f57d83c8cd12,0xfb84641a8fbc03123d9a00acd3e,0x4ac849e173b511a7b7a00acd3e,0x5da309ff8fcfd5d0303c0d528,0x3d0b95aa60e4643340d33,0x1602229865923d3f083a8dd0a,0x12ea2d7ee4945bd0c03fa,0xcc81d8b8cafa1894696e00afc0e,0x25f49b773b88dd74b83a403f7,0x8b08a7479ce48c66d1acdadd09e0d632a3,0x4cbd3e9f959be041883a8dc0a] 0x4548303443e50d11f5641dd54877bba143095516770770e12049fec5c2abf796474a5dff78cb6d148c931607f36122a3b6fc6320296876ab6a96da7372cee58ca1edb2bd3792e2401f58d23707952d329aebe7b9daef4f8fce12ded83f3c3fdc2d87b59efa6167e054b02dccb4b3037c7d35557d6ac800ec57c70a4867878ba6a47c4fe21b1a5c2b2c7361f85b7196da43df3dca2bc95648c5b6465581e8553a0d32f063bbb78da5c0873ea4f13db1f4304835abb8ba3104e642cd912e1dd5fc5c8a90a63dd9eaa591cbbb719835e185d9655b1a3bfd1a0c60c61710927813e25d86b0d64a36c4c8f8583776c30a7567528fc9c0098d415c5cc5404c242f801a38004a45dbc82ad6b045c87781a5ed7391d636b3b8065f17bde10e92f2c349e103c0ebb739393f2e8a9493b6e414e1cab7f78b9b079cbe3fa0b8b4f0c2db0f4d6e474cdc87d563174e06900e89853a331fee4f69ae63979a84f7636c3d969cac7fa2451c4f0194308359a320282eb63b63ee8907c03979961a2b90033c32b3da9d05554339103358bfa5c502e2f20b6742505527b842f91fb25648e4c4a4a8c3a31d7c013489aba6e18f190bb234bbd3d40f70a154abd62088066454cca5fc13ee7047ef97c3a2d747856946958379b737300924ea9f8f210e0837e41354cd2e7c506b31a14c585fc6c3a45e572fb2728f8c1d45520476b37b08a17d4c0e7c464e30c3c1bbf 0x3bee3cebe54a2229ed5deddf20227b0a80b504086588798977a9dc138e77dc5fa21de2626221e206c183)
(.cut 235882265437
(.cut 235882264413
(.win [0x8329e3002ade,53499159645566,78239001742718,51851477650814] 0x49cfc7a7e5eda700aef618b5ed4ba5865f744083894f9c27cc67b56d7ed9a13161fc4572fa127afaaf3344b86e46234295a43e7ac5da08c6a39fab6836d2eaf7d493c9a98f3b57cd4479ed58b515760408081302286f63e4130ad51516ee033d67ba6bd09f8c01793b17bf2456d380b5f003c6f234889d6967138eb46357274da7dbee87932620c38e54109194321c5e321dc681dd19980a8b312eb125a390ffc856e61b83133306f6e300201387d60808082b841932504a82481005c6 0x52109cf5092a0d839ab03a118bdf17c9f18be22041ae93232849f183c1183e2e8466e83df0804b0736107c6117be510d60f745f093df08c1dc941ef846118420f84014207)
(.win [396552740287214,0x80a7a5e3832ee,0x6c0aa5e3832ee,0x88e79a1042ade,3847706391234,0x31fdbec03f8cd1a,1188659471064,0x21aa0be003c4d528,9951424286003,3518888150009,0x33ca65c03d403f7,0x2a8ccbbc03d8dc0a,6874522986580,0x3edbb8003c4d724] 0x1030d51fa8e23b76d813ca8f3b89b825b7a9768bbf9b3ca63b254592573d5c029fa8c51a03a9485468e0569b6d1b099e3929bd8394d480ae761ae505f52d9198d51a7928ccbece342dc9aba123fc9bb9f2a67f88456c8efaa07c60331d3cac1c9acf06e41b31b0954f851bf458d3051ea418986d5b0448f38699b5a9f6e86be85a720127429119e87f701e51ca2746c13504ff8135f48a8858043aae417407f96701313c1c0ba1ec1508b1 0x4e907ba308460f7c20f74a04210849f17c1ee8bc3d6909cf5092a0d839ab053a41cc9b985d6275cc416f10941f56be2e83a306fa242317be2f93e317c411f10945cf94d6f73df0013a41f193a2f7c61183c1df109ca11739f37be8f359c42308c210836107c2168108c5f27c2107be30020e42757be0b9c65474c224906ba4c8ca127c60f0aa442127cdaf7cdefa4026e10949f283e2e83df20354422f83a118b6118404a290842165c64d93e0c11704232845f083e307bc22212))
(.cut 235882330971
(.win [73289904435950,429538089120494,33717074014958,53505108749022,0xdea9e3002ade,66792993474,7595288948692280] 0x233354780abdd0775aef2254e531e97e45877085b2b21edee908c376773cb931381cdb0b5196748d61fcdf87a286ab1c63818b7dbaac2f4b24d26e1815cd5f2aeec6fbf6c0d42c463041a9e7428bc2848b9925171a21c102298f1b6113da4306ffa4dc304ad87186013d82044f2a00cb1103a36060913884ce18bd8a118f3212f78c373c5863240ec6097280d7654b59e0ce00ab862ae0840ecc9ee983128b0a7cfe24b25c286b78513670a1d3e04c0f0542 0xa4144d94d2aacc2c30db13d207df8627e27df81e7e02390450befc2f3f0c314108408217e07a086176086080064104104cdc313b13f038012085d8a186286081c72108104b13efc2fc2e430bf0bc48207e086082081f7e08416288)
(.win [0xa08a822b832ee,745988033098478,897926796161774,0xb8279a13832ee,3549340381890,3110799942360,0x262dbe003f0d528,0xc90271c0d33,195841753850,120948261882,3648139822073,2847462926550,0xdabdb8c03f0d526,0x412fabbc03d8dc0a,6078754466497,0x215c6b8003f0d521] 0x79d2deb4c67b256a92398d627ca0b088421fcdfc748c8482009c7f8288fa4891f6d998576dc6ba5e1d6a620a872e396449cb20e7c36a21172680267394e3c52eddb2fd14b05e4f2f61b9d913c9ecba6d1ceca0fb2c4b341fb2587e2c1f36ee7ca9e03d70089c40fbc094bca532be801a679204de658221bf261ca6500967b60af54e3c202bd930085f38ff65c81c48618aed596010d6a04ba1a6686ff70c16092d 0xa88289b29a555985861b605302086082279e85f8a08601a408217e07e282176285e81169207df8627e27df81e7e025b881f82375f7a2862862778ce208627e279e862860861398c82181e8de7e18207e2840c12085f7e08a085d8207e1190482285f7e179f8618a086a182086086082081d8207e0279082185f89f82081f7e1802d2208e57df81b8e18a47a3217481d7a27218a089f8607d03c207e17a08637a07df820007c82181f8608207a07e180dff208617e079f8208218e0315482082099b8627627e0700682085d8a186286081c72101f082589f7e17e172185f840c52086181f8a08218207a014248207e086082081f7e08420295))))
(.win [74894037758702,0x711f44f4aade,0x6e11207142ade,5387602799897310,3074896179906,0x4542e2683b0cd12,718108775419262,7492559442666,0x2547dd4c3a8d528,6160052129075,0x28ad6c6149800afc0e,0x670ff4d29800afc0e,11702633465,0x13ffa5ec0388ec09,0xd56fda11013fe] 0x3c0dfada1c723a641978ec0c340c893e0b55db7ea678a4bcb824253d86ee30728d57515693f44cdce6fb19729a7660801c1d18ed1a06d86e7c87080588c213e1e6d40854e1a13aefa4dc9fc58e59355c4700fd3919579b90b5b4fa3703ca81dafba072764f0ca134ea5c809228bca57b7f296bab83869f75b54b8f6720edbeb0b0b1cf2029eb883d9808496c2b43cc204675e3c3e8df7e122dd8d08a1fc0beb9d60205dc0a6c6ecd7d06105695722252b38d0a233c48094c00247d406442e0c118771e093dd8116bd8008b45c086aea60cc15083e 0x13b988888788898987219a444471cd2d3c200182256a66a6211244a590ed0d310d172d2eb487789898887881938443c4c4443bc4828b21a21e2225e65c22187)) (by decide +kernel)
def s131 := a s130 235610167149
def s134 := b s130 235610167149
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c131 : Covers s131 := Rapid.close s131 (.cut 235882330971
(.win [3853143519982,7020389348078,0xc228fa02ade,27832885970,22628297353934,0xed4cee02ace] 0xd289b37df065e60e4177a8f659ae1421dafc4b239cc3f10b927640d348c72cb6340aab38b7108d4c45aa77bf9c79404e1ca8cf5984259daaae76d07bc72d909a10a67dc099343fb1de4924f7d70470463453a32bbbe72d870edebaddd4c4cb305e825c67188b5c174706ca0f79815a3040ca0a21d700a82ad9a6a80a9084aa12383dd8c680a411ec23e684d48ea015d5209a9480d03c5 0x344cbcc3c3bcc48a2ed3174f14b1c510d12d32d112f68a87887848a97344ad4cd4c4224aa369de5e5265e40a186)
(.win [0x1d9074c48fc82ade,0xfae79528fc82ade,0x6f0df0bdb1da00acd3e,0x16b24f42d03c8cd1a,0x65cb2f99b03c0d528,0x67e6e92840d33,0xf304a469b03a8dd02,0xe78ff2ed03a8dd0a,65099229823991,0x68ab25602ac1,0x21c208bdb1c800ad53e] 0x5dbeb1b5acc5731a4448772178a89e543d8a02b3c0724b5f97c8e640b775371ba204408d4dbad7dae195b65a6c5a887f83d095a6b1a113b6ad2ca7fa375935b7168eaf725553cc39e37afdf97fa0abcd7f1dbd83ffcd4ececef6c0577c6e48abcc446ff1b5c6526c631633655b9fe5ac156b3e01ca0dd7abf0156327b073323c43de5dec1d0264dac30968390c3dbc16483a3ade19d240e899f121e491f2cfe267f14315d7f206ad78f040d44f8f8745dacf8e0cd11a7d799d3a53e6c227f3fa0c1d0c2c 0)) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c134 : Covers s134 := Rapid.close s134 (.cut 235643788013
(.cut 235643722477
(.cut 235610168045
(.win [0x9881e212a9e3302ade,0x716830b77d2c32c2,0x25d57e73a179f5600acd3e,0x12e055b42cbb003f8cd1a,0xd7cfd49922022d8,0x39cde4caaf1c0d33,0xb6cb4195a9ca74e00af2ce,0x9a5418253be003d8dd02,0xa56764b501013f7,0x285f5fc8a9bb003d8dc0a,0x125779be70f18017be,0xfd7d23dd81013b7,0x56ed474f703e4005be] 0x61c775fd31919610ca0d985a345cda578f08cd8420f95fe48184ab9ade41883f301a53e60cb247bf699d62ae837dca5fff3cacdc758d6cca372c8361cda65593f20b07a6ab299e7664ae824bd20a3bfcca1a7cc2c8f879586e1b02543cac370d4b1b7b030a177c9d3348363f6e199073deacd26e7d8752d3cccb5e73a72dd21cc8aec9c37477a3980eabb800f7bbb0f4fccad9f978a932107719056c2f8a806733b6f8f1be36af3b60e02c68fb2b2415f72c1c470bb44f3472f9a5a09b84d3967b13ca7e66c826cdd5ec6f7bafd68847ba09b23bfd3796d30e5cca409e534ee94999f6c9fa6c54172a93f59eae0da00dffdb4720cd1fa1fa1771184c78e9f4f48d6bb883be549873f363e2102a0ffbfe016a0a99de6295f7a31d2651983d6e356081238f1fee1ca0e2878b266f920dbce575ac050bffb2f5df8875d8143cb0cd43d0c646bcc291238 0)
(.cut 235878144875
(.win [0xa74a858a20bd29e42ade,0x2e30ab6c309d6d442ade,0x12b838073ea043832c2,0x13f70eb9e04ff29df400acd3e,0x2e761ad289adab0c410cd1a,0x3d6fd941b1410c22d8,0x678fd055d28ea00d33,0x63d50a73f053728400f283,0x16ce96f73c724d3fb400af2ce,0x98e697d7d308088400f288,0x641064db89e57f9c3d4dc0a,0x14a43fa3abd4abf9415be,0x27f49764092bb769015be,0x762b35da9139411b7,0x1297dfdcb7fb399c3dcea49] 0x6eb93d0c846ee153eefbd6e376f5a7a46d7f8bca2e032c1fc2109b36538ff2269296dfa7bddacb0218a55de805133c699ece3a8a6b723eeee28842d8ca8ca1ac12115cc38b9f99a172cd547992ee162a9287c6ecf5c1c1d25bfccd76d8abbd7950402e1b72bc9486acddf0fa976efb886f50381d43811d9da1d96ac7b4d7220bf5ca2fcf0b8a3bf1b6c8fe07c798f9153cd7257050ca02d162ffe38b1f6aa712e34e91186b5375877d398adfba2ea3a54838c9c192ba6c352bee1218bf4c4f5c7fe66574f83ceae053025caa87903cf2f21a79173c96120c5f55d1f712b0eaa962d015233f062e851c304f42702c315b597cce3a1002590ad1fe1b11b843ac25f011fbac7038f6762a71bdee079759c6cc6603ad1aeb2603cd3517b7397e100fccef0719bfdeca9655632aaec903fdf4fa7cee7161b44af7d505ed090239c72a87ead6f835d65b01f20375b723af5f6817a02f55c550c95235ba9986692e0ecc067028c9cd3691dd4146befb1354c6a77a8e1b8c439ac76c47829acbab742030a441020ef8c16357b9912ab5563592e3006d96bc92e7a25c32870fea66385968e4cb8208c594756d2e59e08c33173d 0x518aad1fbf10aa7ba9c5e081)
(.win [0x949e308982d6d29ec32ee,0x1d998d0b37402d6d442ade,0x1eec3e817f056b6832c2,0xef6a93b92e266b38410cd12,0x221559c0487e0629df400acd3e,0x353b51b4b3aaba93c410cd1a,0x6bdb0be9d18ee3c22d8,0x290902c67cd6233ec408d528,0x141f69d1ba0528180d33,0x7fca98c4b89f3b28400f283,0xfd91aa27baa7e96c3f0dd0a,0xc92bb0aebaac7d78400f288,0xc6be804912d55d70c3f0dc0a,0x4d9940d747d1fb769015be,0x220f69ec919df1f8c3dcea49] 0xc4ab62f3aac63c351b49d5a5132adc54b59aece2711c3f3a27018b898f1c72f046dc0817df157cd3bd9c425c18269c08e310abe9fcc2e889ec91e040b0c9963591d0a5b835f3d1be0b913c3692ba156cc913c36a41a0386c24272d3327b41e604169081e955a6ed9611d915f2a8ba26b26eee881e70eec90f95f16ca1e8e442ab4a211e8b9cdfcd045950094c7cc5abd69f4591a2a442bb1bf9acb351e82ab51c8addde2d1fef0fd1936716701bc7d1091b386b8f0dc91c852d9120a75c8acfa585d8e820b802005f19e7eca907d740be53ddcb4bce1fd0609d53dbea7b8605d7c88989f17ba38211d82062deb086f5c0f2a15fe7863c3500b15a3e000935434d1331e4941d7c0c277066309112312eaf88ff9a77d3820f21ae282d6174691aa0e4883a138461f1ee002f3b38d11ac5e700499d85a3ea4e198c12bdfdebf667085821f586b9be58076ca9d175c2ec11716ce0a24baed02fab4d0b5706f08330c38e3f779e7008c1b88b4f88e005b64eb65da8bed06540b8e48711e6808f1328578cfef89e5d554edbb5e3951d545a69285e402b5219942171ef8553cfb3ade1f628c381a37 0x3569dfde9d2844ccdbb234a549c108ec103170888879898887944da0be1b34f1132f2eef111518fbfe8f826ac22661ea22621a066184)))
(.cut 235878136683
(.win [0xc28bb70228032ee,0x1fa6eeb71a10032ee,0x17f9706a9e3302ade,0xc9f5d87182c32c2,0x1e163b335bb003c0cd1a,0x3e94e507a2022d8,0x61da8934f1c0d33,0x452e5f50a9ca74e00af2ce,0x1763ba564be003c0dd02,0xb7e7ff0234022fe,0x3bb0e56d96474800afc0e,0x2fd03d508bb003c0dc0a,0x8a9bd6b3bb003c8e847,0x8e9a8ebbb0415b6,0xb1df9769b8c03c8e846] 0x24002900eeef471bd4832b4f4663538129cfaa634ba5f78c8351f9446a0b7df0f823f902d6e2eb9fbb90ce75b9debc9f267acce22a2d17503489274aee314db9fa289390d0a8b45d424ad84550ba1a6596c9a6140274d451de412eccdd448460c709a19583c6a96c9a5f0076e7975dd0c58d526ada89f6b2b0cee1a80ce92ea3d977309e0a35593fd8a5f6f7546a557ac46beb6baa1f31e2461e20b01ef268556e1d86892ecb8cf4c853394afae50dcf1c28bfa7f3fe14ae788d9dbd89801340174c6287b22e133b9908139731f6b41b435695b6698202f6a41554b2f6f862c11c3b2e188ebf399f904569e7e5e804f8b969cc26015bd3d6f86248e45bb43738afcbe201472ebd784088bae90b23cc261131 0x402bb3f1a49249756eca4ca0f51248b48e47444102)
(.win [0x337fc5b6ac6a9a13832ee,0x4784a386cca7863f02ade,0x20bbaf80f30a9e3302ade,0x657cfe035eddd2c32c2,0x9785a1f6e29fbb003f8cd1a,0x141913a3988722022d8,0x3f60077022febe003f0d528,0x3e83b5d3842af1c0d33,0x46dce9eb2355be003d8dd02,0x17c6d9fee7e7bb003d8dd0a,0x1f8d11a5fd9a9bb003d8dc0a,0x86c630dbcb34bb003c8e847,0x3bb1aedc8a5730415b6,0x9631af8322a2b8003d8dd01] 0xc161f73dcd0ba6ee913d9e9b45e76fa421648ba4332492f3c20dd5bde28203a864b965c570e5230e93e24c123839588226c0e9d4e39ac23136074ea444f5b035304a2bf17b10c4c887ac0252b5e4f750ae0d5e655a0a30070ae5a59acc37c39ae876dcdebb67ac15a95c6b102a55d35f93d5989eeeb9b9b50de4d9d14b6c8a0329c507db5ca1257cd1f7e9996fd31d4a98e93722f424ebd291d8494a0791ae5b365ae0f6a9e6dc6ad957d971faf77e419a4b5e2ffb7318479bba9f5362a20135a23124867be5bfa51ef3c49aaa3587fcba226252f7ee77b7d07e140de0dcece7cd1c85495cebf0047da3c6c914d8a12a1770dcb1a9cc8440d5a4cc3c866d2f66570d585b1c1274b98b5367b85b07b67a25c64826d0b7db6b346185efef7612f9b30595f48b7bbf3b4089d32e88e677d0007f58ecccc680800fa2a599e7000bfcf20736179a4da28b17e63fc2017f9e40e6c2e08c3518ae 0xb940928f88626c96565d2b7a23ed573a8492492eadd866e769447409245a4723a091b4500c6212d8f49645060104)))
(.win [0xbc09601cf87e344f032ee,0x3e46591729e922cf082ade,0x18b2e8ddcac1e62432c2,0x1aaede9204d5a13bc80d7e,0x3d4ea00cd877af8503c8cd1a,0xc350a7ffc3184b822d8,0x513c4c06070434f303c0d528,0x92cea4b587623740d33,0x480d5f5e8e4a66802fa,0x42fda2127d28a3957f48a013f7,0x123608b9496f477183b8f288,0xf8d8a2b993e0fdb503a8dc0a,0x22f65325fdce8213116800ae84e] 0x3bc6432c6489475783414df76dce6752d45eb874d35359edbe49791ed9f8006f2250cdf5c01b4b4dca20d71ba15b7e829493b8800dedd29ae66cef49ef277b93910606fdf78ce8b63c6c7bf9219cc12d3ad5438cef2e0d8a0710be75a38b41d678b654c4f29ce341404b981a71b81b1ed329b168f9825994501461dac55e97fbea2f670e4a7435a9548c4b3a171fbfa756b3653bc2544ecd956e6066b7ac06e46029238dabe2f496bf9324b53fe46749e26f0459394935e84425fa158b09aeddcc9e594da66ca7763cd3f60e282fbbdce4bf4dd718ead5c902274efb0da347dd68e559c2fb49b5f96679f72fe9233c250a649573df4d984bb0e8cc4ec053fc6bb884b796456ef4b26222e8e8fe97665f946544aa755f0d4842a5609864ff0819d10b5ebca0670fb2633f21b306d23575a24a65738a13bf8c19c671d5c960d2e4b7fb07a007aa337a2944e619d5e849f7f8b805d9b7d5ad21af1415e7368113dd3b2a5df93822bb6260813fc70b9123e9654b4d310962dd4c0042e13d176d19fc985a89f5cb189bb4059418a874f4a4970dd95de2d61af1c1ea75459712eea819a46b68a8811a4cc3819b7 0xb1b05e725a6812d8f49645066101)) (by decide +kernel)
theorem c130 : Covers s130 := fork s130 235610167149 (by decide +kernel) c131 c134
theorem c118 : Covers s118 := fork s118 235643263853 (by decide +kernel) c119 c130
theorem c116 : Covers s116 := fork s116 235609709421 (by decide +kernel) c117 c118
def s146 := a s145 235878144861
def s149 := b s145 235878144861
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c146 : Covers s146 := Rapid.close s146 (.cut 235878078301
(.win [0x705fdfaca81d8383e8440cafe0e,0x4d64e5dca4829b7e6832ee,0x2bf7c5a063ca1b7e602ade,0x398b0c63dd737d7e602ade,0x42cf0632c7a99d450398cd12,0xbb2fa66729fea39bde00acd3e,0x24109d2ee849dc66880d7e,0x4be787a352f618822d8,0x157558181223f44c0d33,0x884e42a7e2d0f190388f283,0x8e8cf37eff85dc822f9,0x36c0480e12af40822f5,0x1260ec880c80c50e0398cd09,0x6945a13a22dcb30e0370dc05,0x2c36071faff3dc15680dfe] 0x10af1d5979005c2f430b59cbda42f268d66baf7fbea01b7fe8ecb25336c7d38b1aa3e73c80e806d1543734146ab9877f81cae766869fbd03a0619ed3016955082dcaa12dd9ce01de71af2e8a1b2795638fb6caf8664b86cf916bcc4b07b4981c8fbfd27512d5ab5e0ee9ae2e47788d0c7958a844dceeae122f6726b463ace277f7614cd093773afbe63393eff789d826d74944a0eb3a6e32ba383af243477fdcd37bee8b652d8bbcb5c11636581da4fd090730f425d2bfa60a6c754c4ef722d0975fb5c7c1db0f31de6c69294fa1356e9219fe9530874faa149068fb535f53543b629709fdc674504e6711878913f45944fa59b876a44b273d40ec809848fb7d770d4740e736f46459ea90085c7d1d3b0454d05df660f733dd4e97c4f9bc2220e6d82954e7b4fea75dca0e3110706a72be77100280a4a30524f6b1d0327b15114c56cea8a304e0373f0fb8ea2493d94c43128b1043f0d753ddb24c7f4bdbce948f14b295e29143800c969f01ef982a90e4b8f443ed38845fadb4965835a703c71bb30afe2a81fc2483dc17c566ac9c87a96d6056838bcd4de004e9c19782f33dc1acd0482401fb12116bd67dc859c9dd43f7083a2ed1d162b6c070d49828854550e3a869480c4272968e7db4c4cf310da910120886fcf5eed772bd97123d816a00ca083719c0 0x2b6fe4cc1da0225c96ad2a26b07d3ada4b78e0219e256a665a20941bd83c6ad0221e262221de26bec025f4eb502222222261e22068184)
(.win [0x8251b7e6832ee,5860326081833694,969578132162,0x946bac50398cd12,0x8511a66880d7e,224504849112,5888279317811,0x6d2b590388f283,2630152102649,739974324981,0x294494e0374dc25,0x7e110e0398cd09,0x10df3c8e0374dc05,533108879789566] 0x9244eb3479f32b1a0f1ad18a964893ecae3973fb37ccb8c9d8a89ab4fc21fd4cc269d508f1302ceca5db77e67085ed1884132a661493b67bc52f88eff4ed67e6f5b1d24d984435af5318ba4b9666ae19f2adb171447f6ad3a1c63a8383f03cbe01650dbb5133eb9ca43db1de2aa3da9c732fb95af506d8f5563ab132367aff35a9568780f43479ebc94c853320a4fbee4a787edf035e346d30b4721689a4f2c7fab351e1784bab52822b9cd498e66453e1d8ff1fb2e196eb217d1e963a041e7b492682c8d0e895d88815083e 0x1cc21da96b15ea204c02219e256a665a208cd2222221e9da268b3d22a5e5de229de847a21a26225e621dccf0221a21ee1a21dacdf21de2626221e2020187)) (by decide +kernel)
def s150 := a s149 235911690987
def s151 := b s149 235911690987
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c150 : Covers s150 := Rapid.close s150 (.win [0xc349acce032ee,0x64c1c2b8032ee,3952495833794,88168939840916762,0x87d42430390d528,0x3e9973a1d600af2ce,0x8ee578e0370cd19] 0x11244e17617d1f28022cbb4d26817e5313f6a4f8adcf3e7f847dbdcb0a29039f15e54393e0228bb3d527396812865d1ed64cbf8afab588f66d9f9d8ddfe3a11ebd6cb6fc3485092713c7c229db8b0379c36d0ff0d6fda121d4e1434159798e1c5ae67dcf09be4d24b766b478e2c8fbc4654ef8aae3bc3cbe3bf1f17b5384a9e5eb2154b6fad55d11952d7467b7245275f7c20f070ff337e72d9a3652227f14d8d2230e37a4cc09e01f70f22de0ce399621bf4da405ac2d418ee9df279b2ae06603197e03e056547d1f9443f26b0dadf9c1816012ef882064e1153b908140844 0xab021de5ea221e1e313c86898897988775ab221a21ee1a21d809c8987a8886878a13721e1dea231e2241c185) (by decide +kernel)
def s152 := a s151 235614427883
def s167 := b s151 235614427883
def s153 := a s152 237757126491
def s154 := b s152 237757126491
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c153 : Covers s153 := Rapid.close s153 (.win [0x3fd4b7639fd4dad3ffa13a41220000] 0 0) (by decide +kernel)
def s155 := a s154 238030273261
def s166 := b s154 238030273261
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c155 : Covers s155 := Rapid.close s155 (.cut 235643255661
(.cut 235878144877
(.win [0x441e5aa37432ee,0xca3f4d6d442ade,0xf64fd5012ea,0x3b6e25150410cd1a,48539001955032,0xfe0a03cc0408d528,0x5e232a780d33,0x7e21e88c0408d428,48659899364003,0x3330ce6943d8cd09,9196934271713,0x7fef0ba40012fe,18826846282485,0x4510b92203d4dc02,0xcd21f0422e9] 0x41aec953f690380ff9f917b37f059bae41e01785a558fcabcbae143f7a73a08cc97a7f8879f005d8be8914bc4752506c0382ba1819c37fe9a6bf55e42c6a2388279bdb9fdf29e9752fd53495c561f1944d6712504b1e1976b3da89e0e70e108b8de803a34360c2c8ee7edb8be7883d32161cb15363050b56182b2a600039d691c0807f167c0f28309186543ea5461c26c3e080c53628d83b6007286e0976ce6509140619438ee107a11fe3c2ecd4e1452fdce1424c67e04f35562813766684a30ae64c631e68c180a34 0xec81d7e129f7e5a9dba598204a40e3d0430c2f4703d1bc0b9e207e18e279e8e27e27dc2bfa9047144fbcf42fc513d09699481f86289f7e18207e174251441240ebf041040f40fca6fe22081e8e27df85f86081b15b19040ec4d48fc2ec31bd1020f8825861a5d86065d75b86f96640fbcfc1142fbefbf0c00a37207de8e17e081f8a085b1282904503cf450befbd0c10a2a5881e81f7a281f8df861842628d)
(.win [424808458496734,0x3cb2d4f8410cd12,170274071256,0xa5236b8408d528,0x2779c58410cd19,94745142232,0x1d0ef028408d428,624759157411,8584920282221833,0x71147903d8ed01,74604094456,0x2b154cf83d8cc09] 0x2593b3458f4278dcbd3e6d8b01ee3f11586f12bd442c5a1cb6e06c616cc92d6f021d90f3931d99a953494abd32c3572a3e9fda519579d5ead062174b36af6199c117ef5124ddb7069aaec99da51d1033bda5a710a677bd8975ca5452f8ce1c96e26bc89b6223752d048fe75ed36a76b2928ce2e5888d5b88cde58013802ae6100ff8e270fe2c0d7b46456381f78203ce00c359809f6107a38024ce106418011ee59b95846b7e0823839702c600c12073a 0x5242718bdee83e327c038420d92a8f8b6337498c41af7c2317c5f08c70441ee7c2517bdef8c046425073a517bdd18441641ce8c6307c22f8380c42b3cdaa46ca4f3485442108c9d09362f8386842535ba91645b09bc4c42307be107c6108c83641d08c2117c6107bc1620b))
(.cut 235647915867
(.cut 235882273629
(.win [0x26e32ca8087b7040cafe0e,0x12dbbc7eb2a032ee,0x113597bf778032ee,0x642ca6df432c2,0x3fd6bdcc812ea,0x72db0b1bc22d8,0x24faf7e98d8420d528,0xdf8927da40d33,0x3529a1fdf20428cd19,287696907416227,0x14596c6c9d83e8d628,0x3209413ef72029de] 0xdb0f0157da5d13bbaa8dfb335651c4395a3911b53d49800bdd1f71159cd790143e4db007f5ff1417bd9b4b386620f74edb4711b1d314fb1a8ca6c371431d11ce3f076a9cbf7a8a2eddec4c88404bcbd1279fbeb7645f0c7fc7eae5694aaf084a9c640db5d92bd2454fc187e719dbda9775d801bff242d7b5be215cd80072469a06d90ec89be3c8b978134a21d50ee14a26a00f6f789f6726be026482df5527b680a9ce9e593e581e2a858e0b8b2cf80f71df4056f5b86645025b5316eb653b2820181b79100c2c9943ac9799804b07eec08499725e3c52e82608604da60046e20cf160e1d64fa50a55cf6cc842b470e74c1d0c36 0x398f6101ec07b0603e830e0c18708e887a2040810e1bc7b11f428109da16d8040830a03b7d06041830e0bf02d7808121e4b6351dca52fe32f7cc24cc90203f8309fbf82fa04082f95b986203f810614182fe03f7cfa0fba9ba408101f40830214080fe0c1000200802c6d1297d564459b5add975d64101f3e830a04082fe04080f406118204999423d162da5b96abdd8cafda4082f9ebc8709f447cfe046091d84811e14684f1fc27105fbc7c0962b101f408501fbf81060c280f413021204078ddbcc88ea0ba830e2b060044083021417f020bd8301fbd0809bc81061417d01fbf81061407b884229020c18501fbf81020c07efc30311)
(.win [0x62ce3eb2a032ee,0x5ef3f778032ee,0x51af0b2982ade,0x3b7370f7582ade,0xf5f571432c2,0x77ec6b08428cd12,0x7efefa3780d7e,6257797239530,24537047245528,31042098695475,0x5f1961620428cd19,0x18514d58420d528,0x524c8e320428cd09,0x97a80ff60420d426] 0xa4d86c400c94d17cb0b66bed483fa91cc06038b3de56fda3c4c53af4bbde720ff1c38014e88f34c7883760bbebd72bbd42d7cb26d91909eaa568e71d819ed70323fad5409a2bb8914eb612d3873f99c5686236bb1ae5f31141bdf61981d880ee2583f5499b226ab9236e1129de3c9803afc6bf31060317042e9c8c35353c1020db5cb2aa2680171f9a539f6602c60ac49269b2c0906166c059fb64e58e08216d8009a8ff160baa162427d7a8011165947c18c0378608c170932 0xa464078f60438509fbf7efa03f0021200b1b44a5f5591166d6b760971101f3e830a04082fe04080f45b7881020c17cfdf4185061417c051a4082f9ebc8709f447cfe0460dc5203e810a03f7f020c18501e84cf90203c6ede6447505d418714025880f5f3e792203b90f603f86659e407efe0c2810204180f9fc1a2712041810a0bf8105ec180fde808e901fbe83060418105fbf7f00004c8119f3a94fa4be74f1c40726ef0407cf9fc18305fc180fe04101f02045872634568f61427eda1074710214376fa2417905ec086fc5d8880fdfbe83020408301fc18663b0407cfdfc18109fbf7efe0c107b2203f7efdfc0810214081061180e10203f81060408101fbf810424313))
(.cut 235643779821
(.win [0x67bdd23602ade,0x7695eb2982ade,5374374851266,443994986777982,6135900279530,0x352a8a70428cd1a,314941645528,8326010375475,8585049135444611,0x5466167756800add0e,0x15dff5420428cd09,0x41180c655c00aed0e,0xfd9d345816be,0x9c47de8d016be,0xa18ddfb9016be] 0x665b460ec291a51ef895ac85556ca3e98753b4652ff5ec4b5447b0db4c7d7f9cbe0137ade2ed3fa19c10d46891cefb7af50b1126cb9a30998519be62ce2bfd0473c6e54c874299491884542a5fec8eaf4d5ad477e71fa44286605bb62fc6d89a24bba97eb9a7c372d1927ff52eb8aa419987bfeb2bfce43de4121e5e52e6ef33485d3a1362cc57dddb9badca5e06e45a32824f60770637582ec5ef6c022938820f49f809030160be801c8d0d4d101a942c6fc840ae4f8081508b7 0x6d084dd573a3092a1b155e8462f6462f93a30a006441f08be107c6128383262128b9718b66e942c011906b9ccc41786c1f33d2083df1942108c1cf8840b4230945f08b6307b404021672b4ecb94c44120241073e2f8c5f37c1f0155e846107c1f07c2317c07641ef846118420f8402020b)
(.win [0x1417829fb7040cafe0e,0x14188087b7040cafe0e,0x49dbd23602ade,5553072338119390,2759488451266,3844761719530,5877585415475,0x1931d67756800add0e,0x17fbbcda0428cd09] 0x697b739d3a455001f38be4462171ad4c2af46e36b5e15be1f514e7ce726c80456ec0ea7c6dc42881ca64ad331c3b8f4530372c1d16e550f9be00e3347534436635a98618320f9e40e01768cfc13bbd1378b91bae594d50dc99ab9be0edfc16ae2a1aba5c3491f24f3ecb472ea7462e47195d3687b972c1c9ac55de8314ae50214d96f34a6f2133bf323b4a82a238fe01fafe48e3be1934be80c5f650bf5e3164e600ebce088cbe39c38618bc3e1045ce5042ae381f9e1944ae1994f6093786319d5e219ce600c14083d 0xdb906b856b59d87326c02c831036e7335ca4f7938418e8d652865ec54cb52128b9718b66e942c15108c5f18420e8ba123ac85f1a71cf053e349f5442937b9ef832128c49c21184a2f845b183dac210741ee941f37c631a6c846107c1f07c231781e420f83a10945d18bc1820b)))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c166 : Covers s166 := Rapid.close s166 (.win [0x9e4c6188432ee,0x72f55a1382ade,6389087470365406,6802051173683,5994917405433,0x10d1e02c43e0cd19,0xb6c4ed982bde,0xde7b60783d8d428,548127126179,0xeb27d7bc3e0cd13] 0x1410e36f25187c74b24961bc4cdf65913c0c272cac13ec80f82300e38e80ee388d86b301e97dcf36778e0bc28cc6143f0066712f2b118766c57501b353d2472926355f4245a6fc93174e79b0bb5ded898f36a87b67b3394fc604ff4d2bee045699df5558cf9920e93fc051b649c22992d68ce73071b5108b897c4e95fe1545ea0bbb1995cfb9df4a17872b92b5ea2189e8a5d7ddb2f8b97deb1736979eb32f6ac9601b8caba6591ae2427a638203609184619466e78dc97c962ee003241e157cc6401c7600ce5628fe5e41456e003a9962c391e40c140841 0xd24221de665de1e21b642266a1de2261dd043219e5e65ede1e033a22acdb252562de4f521dda622261e6cc7b22221aa9e1a1dd59622621e1e1e265cc5021de2626221e2020188) (by decide +kernel)
theorem c154 : Covers s154 := fork s154 238030273261 (by decide +kernel) c155 c166
theorem c152 : Covers s152 := fork s152 237757126491 (by decide +kernel) c153 c154
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c167 : Covers s167 := Rapid.close s167 (.win [0x16654f244f42ade,9710416179906,730650911448,0x46edf70103a8d528,65538931821875,0x4e85d2fa43b0cd19,0xa9d7de8e82bde,0x70aba0ca03a8d428,33641815356067,0x1656ef5bc3b0cd13,6829006660329,0x2e48dbb4591388adf7c175ab85a55815efc0e,0x4bf7e9ded3cdef5077c175ab85a55815efc0e] 0x4b5a513c1012d140e3a09e2d9b412f05f4701c329bc1e06dcda8e0fe00d4b5d08367475449c9d9d043b8ff90ae30cd953bcddbd93ac39d6ca9f38e616aa3c64340be7663c92e48afa2c9b43222cddae60c85024b338256af3d2fdc3b3e28cddfe0a492e6045fcfb28d4dbe3023afb509528e9a8f4e2398b406d5bf5f51211c61e32d755f5ee09abb788138639e751aca1ed6285866d2b26ba6233b5c1e8a73350c39e6b5d67b4f61ecc5d68e9f9e148d5c8088da6181f9eb0801dcb8803ccbc116cb76292d78b005602f88643e1c00ebb5610c190ab7 0xa2d52262a2621a219ac41d21de1e622625e077e7222a61de66221c59a2219de629ddde64333422221aa9e1a1de01c521ddde222a2268057921de5ea221e1e000162261de21e6226847bd21dde6661dde60730021a225e22e6220692d226a23a55d5cdc04c221e1dea231e2240ea5221e262221de242818d) (by decide +kernel)
theorem c151 : Covers s151 := fork s151 235614427883 (by decide +kernel) c152 c167
theorem c149 : Covers s149 := fork s149 235911690987 (by decide +kernel) c150 c151
theorem c145 : Covers s145 := fork s145 235878144861 (by decide +kernel) c146 c149
theorem c115 : Covers s115 := fork s115 235878136685 (by decide +kernel) c116 c145
theorem c97 : Covers s97 := fork s97 235614361325 (by decide +kernel) c98 c115
theorem c93 : Covers s93 := fork s93 235878136669 (by decide +kernel) c94 c97
theorem c89 : Covers s89 := fork s89 235643255659 (by decide +kernel) c90 c93
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c168 : Covers s168 := Rapid.close s168 (.cut 235878136685
(.cut 235609709421
(.win [27917771354862,55408204460782,8792785951444242,0x8b7de016400af28e,0x620c1d6422fe,0xc81e408601f6,0x47e1ec08602f5] 0x725c5ce2ab03ec435558cc59c71f1003cd7b3ef8f2656dd054a36d087820ec15c2422758826e027e594257bd3d17f26bf4cde2d292b1eae8635f4e6ef5dc678a054c15f5d6967f01f24d4c3e55e5a16aa8fd72865bc969ebf1d1476ad79c3839c4efe29954709a00bf00448881c633a128548db90d8490425d68a721b0c13aaa03b003f849c4a1a0c913a30b8e083f00dd94c889a255031af147385a7040c8833c428a1053092ea8b2a8edeca29e429108a0d054a 0x229258e491e8c12101)
(.cut 235614362477
(.cut 235643255661
(.win [433572961858286,6223904647902,0xc3222338000af28e,0x451b169e7c00afc0e,0xdedaf167c00afc0e,0x1a0a77167c00afc0e,6996823903624202,39791365492,14798029817] 0xf54bc568c8814e37a7cca25d847938097c54388a74e68c89b289e12374eac30e588189e77ca45246d7d9c7f2629a186de10affe07c73199c97bc66023e0099e48b3fc9c5638bd63023e88076382ce7228131811f647cf14dd7005cf005cf0049f0484f0812704627045cf341405a502b8c28d802ddc226d8e6c7a40736f087cfe1c576295e618a660818b73a0b6b890b1dc283f4e04c110636 0)
(.win [0x9833b21e5032ee,0x5f2b72c3b032ee,719895072617154,0x17ac8faa8368cd12,0x995144fa15e200acd3e,0x1b6eb17f60354dd0a,79741339602526974,74076374172666,0x1125fdda70e7c00afc0e,0x4c17ab0f30354dc0a,0x101e76925fd163c00af807,313781106249076,0xccb06760368cd1a] 0x274675792beff3bc8e3285cb45d57e536fc62fb72b97e4e2abfd4c2a63c3e222c15bfb1e4cd3683369161adb84ed5bce1d8e0281a9611056ba63b6261a7fa737d091391bd306a7bf32a93b5085d30eb640c7168f543846af32b647b3cf7f6bd428865d24570027e39e0f687e682c58535c0d105df58a9b4950a22b7519ca5311322121b7c3ce7629adb9f909678b9f09215cf5d5370e8215a421d9d81d147266c21e206f25f307200d5c696709407fb4b93f25b05d26a2ad3115e78f5a3cc4115349f34cdf419b67eddb17d5ec1b0bb1 0x3a6dd11b94cb6dac2a101))
(.win [0xd68b64d1d9432ee,38274147298000,0x36e255f664442ade,0x3013947bc032c2,0x207ede12938350cd12,0xd06b3235b3c0400acd3e,0x66d45acce2be400af28e,0x326a46a43ec33cdd0a,0x1c894cdd1e2422fe,998806566732794,0x11ffd090f7f9e600afc0e,0x9f2148767ac33cdc0a,0x35b6a091e1c889000af807] 0x4e3ac2674cb06b33d519a1326cf822056f4870e76d7a09ee90c40e769f5af04563ddd82183528440e3b932ae0e3b28e606d5bceab7c97b1517552fc436170cadf22cc0f434587fef37ce4b22b148d12507f1821a111ddf4483b35b236482bbdb41f789014f0eeaaceeae883660582a17309c67289889d4c3d75687cf8398f545f24560ee16bfea1d6f9583ef8fbf64e09c4b5f78500d330fa023ac25e9067e3138839e1fcf14824fdce2831224327a4150417e604bbbb46c704e18258c37ff7f7007874dae482f78aace0c2b08602e25951526d108bfb13da600f1f71871f042ff462487468fe639933f79041c6bf8664c200db3 0)))
(.cut 235609709421
(.win [0x7364ba5832ee,0xfcbd0676600acd3e,0x12e22e316400af28e,69751546617,0x2ce8ea0338cd19,769788070986230,52848493301,10066600693,0x43808ad43f20fc06] 0x122187bab52c9cd00c955ff95086e39d5c541824e696d5787be9dda9b1e6ccf9c062ae1c6ffa01efb9f2386876513f2045dc44cdd32f4a2c6832b65806f66783042fd889d3b9bf17bb776119b8259a7125065172eeef8b53ede0358c5530cab30e0933f46525343bd7b81c218eb3b87fa258626bee0cbf3f95d83f601fb002d9861c8276067f014fa02bc8336a1047884c9fc37f035f6776b0021d878dc04e4053230fc031cc22e46702f21f78080f05c7 0x4b496eef5816081)
(.win [0x3f265f91832ee,93888458009310,0x59d4fe0338cd12,0x3d1bd0676600acd3e,0xd17fde016400af28e,0x781aea0338cd19,0x629e56b16200add0e,546362843778313,0x70a1bdb16000afc0e,0xa75e3db16000afc0e,0x12ee56b16000afc0e,0x1be95316000afc0e] 0x2478c214793d8aff273230d6aface1ffc8ae5a9bb0849f3aadb09190350fa296f9b50d027b03db386440c3017903d3b15fd610daa67cd3317aca78afdb4629f75c857bb09103129da68b3a4b5b5eb57b5b79ede56e33cb326f3c41f6f17adeff770ab667986552751c7eb5f2383b42d5038a22491b20f3aa2594e0d1e98928316a2ea216e0a73b83fd1291725d245f691224af388af1c026cf0ab1f9c993c2317e10a93012a3808c9c003ae7219b01463b40fd2618bbf304e1fcb065ea0f6b8041f8067ad81bbe1059f103fdcc4bdc2142603fa708a130749 0x22c49639247a31a9238a4d55ac16102))) (by decide +kernel)
theorem c88 : Covers s88 := fork s88 235614361453 (by decide +kernel) c89 c168
theorem c66 : Covers s66 := fork s66 235911691099 (by decide +kernel) c67 c88
def s180 := a s179 235609709421
def s191 := b s179 235609709421
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c180 : Covers s180 := Rapid.close s180 (.cut 235878136685
(.win [0xf009157562340ca4dfe,0x8e6ed7562340ca4dfe,0x98851b6032ee,319157694378734,0xa206dfd032ee,0x933090304552c,0x39ff6c408601f6,0x82f92cc08602f5,0x13008ef333bfcfc06,0x1e59ca102f8dd02,794255885345534] 0x823ada084809ede6554d87fba12a5960969f3551b17d7a7847dd86cffbdeef9b9f417204c9e3b40a41afe29c2860ad8e9232f0249dfc47b2c6370890e45d6f4308791967dc40798cf1fe7532c235e79f7b1d9ffbf376fcdf5f1222e35c5bca8d3d86fc15e1d5a1fa75dcc4b00aafefc0495ed44a539b51f116291d5ea6bd1f9346326de46cb566ad7a68a38a356d6172636227ebcff066c69e06554977240395873090468226a2bf19ba902ab9427afde68a2113826df81cc9e2953e02b99a85f0b11426429cbcc6120746 0x2f88adb2c962dd1924b656e29818102)
(.cut 235614361437
(.cut 235613838189
(.win [0x30a5de408601f6,150219522805,0xe755fc0860957,137595718931,6099094998398,39085765037438,66584911826302,0xa64136009fe,0xa5645d2009fe] 0x12671f13bc650c295f9a592974ff4b0489a37e82a30a83c33ef79620aab6093e7b5e81176c38bf9522ab05fae8ffbf9654b6ec62b31650482fccf8e818381835f829e850c448231e1c505f0d8694499c86a302477f944d477fa41156b5de15a24803a7b8c7b4a8f0cf5abb89d18e0ebb0f1e7b807dc00c6673b41a7e015c631e4384f6c0b5e231310319ce185748440d6c3e0603203a0d2b8e01f3fdc6a4630a519481005be 0x6292b6ed89d9014101)
(.win [0x4cb94516b16800ad52e,0xd3e779c001f6,0x3b8712ee0032cfc06,0x908f0bc822f5,547912963072761,0xa1c73d58cd13,0x57a33dae00324f2a7,0x237a3c85d240d7e,0x4c5808b02044d7e,0x4f86e2cf4032cdc05,325250785485545,353486776568310,386672067873271,0x4c040516b16000af60e] 0x1b42a14f2b612bbf60de27ba73bffc0fc2dd2bbe7e169d32bfe9b09194d94d930d4a8be70eecc809fcaf326c0fecb970317cdab5ab82b4adeff404aa8dfcfb8afd41279a6fafeeec061052daa6cbe021802ab06bf661e8071676ad0ac5136907f2781e6f3d963cde293a5ebe009547ee0181991e002dfac2e147c9e2e28345854eacadc10dfc431a663e0c3b50aea028775fe7d8542ee11c8c65ed04ef42e106a42f6301449e6285b88ce482f6420e8c00ee96301b4ec608ab27261025572de5d4139fb99b9461608f7b316013939ee309bcc5e4019306e18522cf660c9e36bbe043ed66069c3b2eee9044caee71786966091d987e006b917ea87708b46154139fb68c1c0c3e 0))
(.cut 237761845085
(.cut 235911690989
(.win [40062199811582,90603392348910,0x9f4885bc32ee,0x1d4ef3dee00ad52e,0x58f97408601f6,103202161397,0x37ddb5f0c0c4fc06,0xb8e494350cd19,25709294243,21175258387] 0xc715dc04e7e64868dc36c46acc77c5a81859d7c01b650399ad37a826ba4b22636faf697fe9b29e26110b31135d20b53c23c2a05a3dc7edbe2076a1c2a91746661296bc68b0b054c062fe159f6982ab17a0d9446291bf1d049ece762351e1537f4a7307ecc8e13974ac15fbfe2132709d76df00761ba9b13c55b674f8c7e8edfc0a6a874f97a4cf81de7918f8458aa68e7322dc264ff4d06d98458b392a2f8cda14b03379137a096c47d82df88f6b11e1e22cad4927ba7b03068112dc60e054c 0xa123b649248e0f92375d9737014102)
(.win [0x10cb582acfbe9d9432ee,0x45f9a193eb79d9432ee,0xb90fcf2640e44c32ee,0x5d7375792181f408601f6,0x85da847dee7f402f5,0x58e94aa397470df0c0c4fc06,0xaeabf48683a2422f9,0xe2bc1103a61290338b2ab,0x11c11f926b3cd08350cd13,0x663644b76af9e3832fe,0x2ca77565bd0815444d7e,0xc2ddc0e6377eb4344dc05,0x734f414f4dd5f840bfe,0x6b67bf08a41c22e9] 0x1ffd5b490b9908d1491342053a60742cdeda1d2573e994384c3c0e1f8f678bd1408676c27f68c5ea6e01628d41b34960a6df3557dd2e97d8b99e931bbf724ae7c69f1e73e1a11ded73623dbd20e06ef5007b28aca3801222b599796c76eb8a44adf71f55952575ae3f1798d6c13dad7ddcef9529b5349328b5e70b49cb5a7b1713c8c38b285ad170229340b9a81dd5f8b2678ca1655d02a6cc150fb6cd709365327b36eed61c9a8dd35ed8ba86144c24cef1f053d265c200c7db8fba32ed3d6601c9bf4c96f9a88f8d939d947606d74dcc6d439e7c4bb19366b9da2bf75f8973307c6ad3d84212652a4d9653cc0b9b4ee67a78350ce26dc48966b1ac00884ad614a3dace316bcc5779ae717f0e87d240c269d6774836335897f08240eb10ad2b540f7a19a034b15955d293af0cea1aa3477fae2d24ed0818adab36d6e2abcf56da0012053f1481a51f0bb4741b9e06bf84c8c0d5917136ba5a8e1bb08092a72eca651ebb60ab87c5fe15c10b3dfdaf4a280050036ada485e3d86a6565d8cded3b286701dd06ac1295c8cada6c088edb2b0420df5d5df973d96aae1db428301540 0x33ae705c889faaa984c081))
(.win [0x7a3961781c740ca4dfe,676629631742702,88393553294062,227394716405,0x510af4032cfc05,0x133bc8ad43f2cfc06,80656999161,0xf3fa656000ab2ae,0x415ec716000ab2ae] 0x4006883aaded27cc559eb6a8c77de7dd22c630f6056987f944703c0df15ee35d74e27d7beefdb981960e4a4a2562b29040574f4c61e6c1e2860952133cb22f90de4898a52a9a2434a179a6f68ae4baee7279429a7a1bb80424411752297efbae5f514ddbfcf9115a479f7ba14d9187e4e8256182ee5ab7dd5d1a23512f2a18ee92a43a9c158d3b2e5aa7ea65f7740b3dea06c3351e9b81161557afe8a979328ebd0ea536b6a26f6885b4ec1f5bb00338a1b30355e38516e79b8dc15fa4b58884107d82e4730a110647 0xb748dd765cdc98256ddb13b233d15b6592c5814103)))) (by decide +kernel)
def s192 := a s191 235878144877
def s293 := b s191 235878144877
def s193 := a s192 235911691099
def s206 := b s192 235911691099
def s194 := a s193 235614361453
def s205 := b s193 235614361453
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c194 : Covers s194 := Rapid.close s194 (.cut 235882273629
(.cut 235613903725
(.win [0x390ee27a79cb146cec32ee,0x82b3fd8e35a75124c32ee,0xffcb399ae2f3aa783602adc,0x6d7a06fee6d5cf403fa,0x39f749567792457a8358dc0a,0x4af067ed65596822c9,0x58dc34ce62a47583283,0x28f7bab837584ccd33,0x1abca56a27290b8f283,0x423e0e0b588d261d00d7e,0x7f2f3730fde0bcc4d33,0xbafe1e3821568e82ad5,0x21f6d9dcc6fb7f3d034cd625,0x16a3260d6af7e9130c29de,0x5f2bc357789efac0d33] 0x73911b3d111b40986cf4800198d8d008a9cefe7413dc2f9eebda20576cc1c5d921606d70e85a0ea776713d7724654ce20ad9734114f6f45c2a9a2a47d49b5f96a078f3abc93f79e4120e50c604a89b61beabcb183220a77a10ce5214dbed62056fbffc5088b7446a5098c063f0a80a655c77b4f1a4f5e8480a15f5cee5f84b1ff4ae6747236c0f3f7dc68ce369a78ee55997ce8b2df920209c325cac333651a482fca245bf545e40af63a7c80d73abc166a675dcee875aee40e64a3bda910ec4c35e9fc7de1bd4f31e14a5dcaa01adff62e3e7fcbbefc1b1551ae30580886cb540780136cc9055f9ce4186a0c89fb56dbc285c5cc27351e181c941e779839864038cd5646336608706b6b499e1d830820a8cf532706642849baf14921d9510186e087090e28cd4eef68562fca0a203129dcd4e002c25e0993e31a20b557ae5f9e9866c25bfaf8bf5237830ec5a14a9468a00022d64c1f67b8a1a02a4705820e0034faec1054a479f48fc10eb4683201f1b86151b35400581f0e39057ec099920432eb6ba6e40309f0db9126080327e0d364b18c0d4738119b6e60809c879c7c48b8412842b51a6de7e7d6ac04917b2b3020a2a6a1727972a54b2e6e4c0071d800917a72ff3f5e208a16e9abd8dba027b1a2bb44a83e1562bb5571c553820fd0b7a1071cba24c361941 0x793b5fd4b4d0963cf490cb5558664199610d76cb5c9460102)
(.cut 235882338157
(.win [0xf3daf8aac03fa,0xa6de14fa2d4370dc0a,0x2b4f42ef6422c9,0x6b3a88250cc36ccd39,4957984669364867,0x2112cdd737d00d7e,0xeddabd78c780d7e,0x4c04268384d33,0x2cf645569c2ad5,0x870f18a600d33,0x785242b4c54368f287,0x11af61e77d31e00af40e,5193233918069239,0x8bb173ea3c36cc539,0xcfa8a5aeb5c364d425,0x7a2550ed794368f207,0xa6ce3c16409da] 0x5e788ffd08de28d9664f39444432e818b73909753804becb50a3ffd6394de50370f68f739dc2d5ad763336d5735c52a3063af96f4a7774206dc78d51c55616c2a18b3a5f618b5893f949199a2354166742608dc56d8c66b2ae7c56ff8b3206c4c5af62e180be1296ebab1295e37846504dca17eeed1b0caa8c20a36755b017801f7bad24ddd44a0a5d257090bb638bcda13da199c4adb91eebcfcd8de8107ca47d34b492be52c8c5e37782cac978548a44e76647d4bd6561781ef3e3bff47a20b5a48f8036573b008f9f491429143a4fe79f626ec6866396a50be8c629223e0898928b60881a839e10660cd2e19757beee0133942f6503cd5c45e0ca71682ea82c983ff510e08d3e6841bb1bd6e40c4125e41ea88dfe08a4e0bfe284d95251e1c440046be0d6cb699fb0c200e3f 0x37be500afa7f5c34081)
(.win [59745492544510,0xc777f5a032ee,0x9c789ef032ee,0x46a14cd31e00afc0e,3968610947,5460031993335097,65657374248318,0x66b6938429de,6377491147230,77480674732510,0xae7994364d40a,0x49fdb5c364d425] 0x4a3e35caf7fa656530d81fffb5e5c8c11f0a306ca5b3658d3303b193d5e1758001f760c86e70721d2bf5086aaf564032f34177cd0867ef31252607b7f19b94c7cc18ba04b8e8412aa01d02d2586e600918e1281291a4154d8ccc011912c4fee2cfc637d6b8445b049f8316fd0aacd46aecc9700640e4611062a 0)))
(.cut 235882339163
(.cut 235882273645
(.win [0xb6d111619f4dbc7f5a032ee,0x63c2af2c0b02abdc83782adc,0xe322ee188b4195803fa,0x8b9c0b9ee6b53b4800370dc0a,0x209083851f45e7f5a032ce,0xe72b3cdf88eadb4f283,0x8154be4e1a679f64280d7e,0x6a448726514a8df84d33,0x4892f7fc6c2cb3f029d6,0xb6a19f29d4f470a42ad5,0x25186a86ee67e83570360d436,0x1373c44d0e6a791580d33,0x2c584125b879dffaa0360d426,0x2bd3e4ba48097c2829c6,0x4a65a71adec2cdfc2c360d425,0x1bdde8b2c27ba66829d2,0x10f81c5f0df8f4551837403f7,0x3209ca7b356c1af42ac9] 0x9f8999f1c140fe804e0beb41c57b5b6f25fe9ea4b4a263ee4a941cac0edde33d07de1176d87a7250d5ac43913093017e5814ad26bd4620ea90cdfd2a868461aa9b6184cb00900f9f29698a7e0ed1cad72cca652d8a3e200d3ff8bfc2b1d2a6bc77577d82a85e42579dd2f8dda5ca1c3c8f920492e88fa111f8054d8e60ec8c93e6e7827d6e9b489047f0ca4195072e9b7363b9dbc35046d69a2231f34129993f6d2db97df8e21606d004dda8e606f26f22e3ff87dce7682f81240498f386ba00a8f116f99216a126d88f46d854a6254cb16bc13821da861c0661fc30008cdf849fd755e080f1c49c7ff289cf002fb888fa0ff7a822833e078f2d6b405cad24e6b8263de0de5cf1258542becc2ecd254d89df27802182f14998e8cb3c0eb25f0ac170068070532c2060e564d0239b86f336279821e681b6846ca935099588f3f3caff6215128722ae98c8ca044463252d2733b870b1f74274e990ab06308117d21e9496001f9a51ac2d047c52983fe4fa8b4838009f8b7db7e3a21346678d921699121fa9af2512f220400c006edaf3ceaa4125b30bd52db0136a85b0a583573fc00e5d261567ceb79321748441bb89db3b501dc960c2e48293672af140efb994db1322ee02a7eddb8c98edfc98563918db6414382015367ace48ccf6c90f157a470ecc208c3b1bbc 0x1150a68da457046accb3bb4c4c582dc719a8fb9087778798888991e7ea81a5fbd61131519aacca7484f92110c337a2219da265de6606e184)
(.win [0x27d6c3c6e875a032ee,0x21466727a7b78c00aaade,0x27be7ecba7c83782adc,0x3071ec6136003fa,0x3933a56bcd750370dc0a,0x100e0f5a3e0ac36ccd39,0xb421b587764280d7e,0x2ae57ec1a184d33,0x4499c8839ec2ad5,0x9d1bd0483388360d436,0x44a653616700d33,0x1835986c76658360d426,0x24f7c8b5bccb283,0x130e264a38aac360d425] 0x3c202b18a00fec8dec5daab573af83d6bb13565aca6693eb85a28bf8f9efa3e1756467a5f6bfb952d481a3c93693dac9896fa706ecd5522048aadc64ef69800b6eb02a01dceb1e0b16c82e988005b54efdb74bbc589661e1f5905a78e692a477d2ed3a2bafed2b4225ee865d699b093fd9150161f75b6f68f5faf3817af94bb6616e87f0291675fb818d94750737e8a9189c645dc960c7130a5a8a60889e5939a42e20101e347e7db98f11086af9c1f3f632196a1e66f867edd5100616448d4d67080d774d91885014ecd5cf3517a5926a00fae53f48c29d7a8ddee6824231d829cf82358766ed8b1302add2c50467f548e1913be5cf728042d47a4fe9d73fbe75b980a79210d562cbe4180ab0072428dfd8a72631b7cc0016f4cafe79d093fc02e2702f7d4029986086811d5402e27d84c66845d3d8f3900bd8157eaeec1b9bd08d8e0b06c91d366854a215613c1576b72580491d88c9c10032e816e1987794eef3c10c5095646141a970093000768a009c634c2710c4 0x6d551642262a3355994e83a181))
(.win [433570186015470,0x165393783602adc,0x60ab169e8400ad52e,0xa89169e8200afc0e,19511116794,0x24089f28358dc0a,75903857283,0x79530f200d7e,0x6ed336800d7e,64129797721470,116575194419,0x116a818cba00ad62e,0x1a0a169e7a00ad62e,0x739e169e7800ad43e] 0x35d5164886a0c56fb4b9960c3aad06774da482a7dd9d09a76d35cbf5a30afafccb771345f74eb7bff2b6debfd03929d9b3e8720b6e65e600f9a5521f8491730dda8cb8737be293a64410e49bb5ad9e4afe85e6a1d8e5301c3d337bba0c21a19e5ce980e2109a330837ef6164c37283b4d3fe71bc7552ba6b5044374085069e0119461e82c1c0965c06176297fa3b3c444380124f941319a427a394f6f70cb6c251d46cf982559a4633010460462cccc58881206c1 0xde91151130ef12d2ca22a22a3211d5a016182))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c205 : Covers s205 := Rapid.close s205 (.win [0xd05d6b16600afc0e,0x86256b16600afc0e,20993549001,0x6d762c0863283] 0x6295e35603668402a14c4debb7fc21cbd42aec948b9e08c604dd0e534fea5b0131deeec91533f721ef2f676c27d4e980d934cc25a99ba6ac4d8a8f2ec36f26aca5f381f20a68829a790a20c6cd02085106360e5022472c29a38f901f20bb5860e0527 0) (by decide +kernel)
theorem c193 : Covers s193 := fork s193 235614361453 (by decide +kernel) c194 c205
def s207 := a s206 235614361453
def s280 := b s206 235614361453
def s208 := a s207 235614361325
def s217 := b s207 235614361325
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c208 : Covers s208 := Rapid.close s208 (.cut 235647457117
(.win [0xd55131e5032ee,0x2ea19c6e30600aaade,0xc84ef8f83602adc,0x2d1f5ddd0364552c,0x2be87b1a8358dc0a,4042669699778,0xb18ff0d035c03f7,5380542669000062,0xe8593892c0d7e,0x22c355140860538,3052009426194] 0xed108dc19b26a3e27041d5780cbf8a0d77869d05145901040c872a9142d5826137ef2cc7f210d2c290dfb893e0a70cf07547ff2017adb9cd87c6d3fbaf010b374b1ba5d4a98759e7b0cbdb2483f7fe12b99486923f9c159049a14dd310cef0896811efd98aea6c49375fee40bcd00291923e3c0633cc287f031c63d25cd5abd585f0cb77159150ce6a33375a9a8b61f98c3dac19531ba67a7e2b3f1f6caae8ff72ba2f7544afa72de037d1b70e229e4be3380917d836db22dc4c992330004be86d9abd0088d084b3228afd0264747cc9c861508c0 0x26adc42308423183e1074005f041ce826cf942556600c0c41ae7c9af8c2509ccb4bc42108463183a0f7c426204)
(.cut 235643263853
(.cut 237791206125
(.win [0xa4b1a1fc832ee,0x6fc173a1e200aaade,0x1cb944b7be200aaade,0x1566b6b7be200aaade,0x590929b03902adc,0x28120b900394552c,0xc2f411dbe000ad52e,0x5737ff39bde00afc0e,0x19b4e5c50388dc0a,4517077463746,999868124434,0x1c26256f038c03f7,0x9221a391c0d7e,0x9f5c2c340860538,1678870578169,0xcf51a391055be,756579383137726] 0x25710e9cce9e36c39d43f02c37bf862a619c820cc3c1c42529157046c6cdcb186b3fff77d39bc2da24092b835434c6e0f9142d4843ddd8cf4c35928db6a85c625265186ae49b6b41a11e32114547c8cde8b603a082db3b7c9f2700ce0e4523511c253b022c056c4462866ada25ee03a960a76e1b88e0398816df003615dedb74a4b63a3ffb782540d8a06ca6613cc7887c7d600232ef8312483e1c23ea3811d3ce306d4d8a07c0e405dc1a0134be216a6196003f6082d078814cae30453879d4007611c0758009cb4e0431599a70bb6e000affa83219e18c16093e 0x345621e61dde2a2a58b1622edb221d9d68811e21a66221ea65d8d05226262e5dddd6011e21e265e5e25e1cb832222222261e22020186)
(.win [557014841832174,0x5edf500370552c,0x3343f39bde00afc0e,0x32daa050388dc0a,205265842882,84318670098,780765883010430,34535638009,114766665144,0x2380050037055bc,0x4252686dd000aaa4e,0xb1e04b7bd000aaa4e] 0x9e5fa01735f4e728bc72733f177ae13c37050e763c28b64b735471cced73d7a1df7c021a02966663393329b9c5ef5f128c59c69ad5c672c2721fd6668b641dc9d65b1cdd1d59d42ce45f36f0b5e04d27ba32eff144e010f18ba27df8f7b96df649306fc13485f76faec7df1bf29af72ff7c756b6d336a307f812bb423a0d4b2f13013aea0ec7ba07aa56807954e4e720ad4dbdd995a4acbc8256ed2c170ac49bb7049eb5f5fae32a1d8b4e8edbcef2104ec384e0d58d477aa3711a663e4bd49a7808120742 0x2d721e61dde2a2a588322edb221d9d688d422a5e2de2621a018183))
(.cut 235643722477
(.win [0x7aad32035b03902adc,0x27ca4d6d9d00394552c,0x864b01033c54e000ad52e,0x834b7d395830388dc0a,0xe0d97c37cc32c2,0x22f3f5a7062037403f7,0xe4ff63014340860538,0xd3ac62c48cd12,0xfb45859c391c0d3e,0x2bc3d4762830398cd1a,0x1c1e46cfc391015be,0xdf95c73cdd6015be] 0xdbb7d44d1725b4cca2c1404b84f2075d492ed4c022708acc65c6104e89862b6fa549e48e982d06cb998ddc1b0f14e94f6bd85c2cb14e261db9e08c3ae8ce7524b93c1e644d0f066467c22eb3609aed36f7602292a0ba82d9969e19cfa0f7949126ce87a637dc2a8c9e3eef58ee49503a1c79feff3dd4b786da62cf6ebc9575fa9c68c6a70730cf7918cc4bdd1b820c39ce0a1fb5cc38d3867fc598320cbfc426d99c2e25ee8a25f7fa9eb773524fee7241035b30d884701eafbbd44c9b251961d53cd2f840e947000f02174d9c8e00ae1242bc20d0db2d7b2374d1c4f0010756671b1208fa540bb12a4fac51759f749cd3ca014b944b880c47202700721a5b3e281bc8925be3c1ec29c4ae949aedbf7ca01f5c1239a04da5b10f85405f00cd103df5b0f618c240fb9 0)
(.win [0x2e7febb10dc1fc832ee,0x1147e1890736b7be200aaade,0x84fc94b6bbb6db03902adc,0x428bf885f9bfd00394552c,0x1f2439b8113d7830388dc0a,0x1a67187e27b8cc32c2,0x44cec295df9a391c0d7e,0xc14e47ed2b048cd12,0x4636ecd2dfbc391c0d3e,0x1ff100c5a3fc8fbc0d3e,0x7565696e21f08246457413f7,0x58418f1ba39c830398cd1a,0x6621efb15450d7bd200aec0e,0xb593ab6baf0c412fa,0x2414bac37ba7201538,0x47f374f9031ef8037ce2c8] 0x1fd9992ed87b478632e855ae0c8f4766453ed02e9918522508eda3c0c164137cbb36e65d23310c1ea36e09631ed225cf625ff4000cecb3b57147f3e22f725e1288043af3959b41ad2cec8fd2ac841257f304737071e775f7067670925b71d35eff2afc278072dbee95aff14a059d742d5e4cf722ca6df948ec2bb38ae3acef7b6a33f457f3fe0cf282b6f95a9175258da7c36ba6372440fad999656fe8624d024eef5abc0197a2561bcbc77ee82a34e95e8df763515db36bab932e8095731c01c253a606884da3f67761f76396def12b72b5943e24c33c7fbc4c7c78aba1564484e539d90eaaa39e32afe1caf180681fddba609cb6de723595ac6d07fb774d693ea759abacc11d68d8f89e45841dc5f7ba0c2e7249c011f7e2dc15da9533bb176d1e775124cfb148923f16e28e9781259598866f1b443997cb1735aa72cb8fdcaa0c80310710dca79cb16ff676a20b816a755af06c6c8924eac927b788f08eaaaacda22899b540571114372fc76856b1698014a0903958cf41cb74ed3196f0fba998a5be67eb1358ba3871760f0c27b2944dbb5289771970326ee1867396ee5561876541bd02927d4be75e22f5f5b875b5c88311640 0)))) (by decide +kernel)
def s218 := a s217 235878136685
def s253 := b s217 235878136685
def s219 := a s218 235610167149
def s228 := b s218 235610167149
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c219 : Covers s219 := Rapid.close s219 (.cut 235643721453
(.win [0x59e936d6534100394552c,0xb80c3195f211dbe000ad52e,0x9d5121ac66c1dbde00afc0e,0xca1cbfa1271850378dc0a,0x18b404894e45432c2,0x3619c8f294ef0398cd12,0xad7b1d43fafc03f7,0x19df711c49c0fd40d7e,0xc9916a96526c0d33,0xbe7b3c72c6dc03fa,0x1e5a6e91737602ad2,0x2d41473387d7e4822fe,0x2b814b2760c6c0533,0x15c6ce2a7fc3910d53e,0xb420e940938c0539,0x62669e7ebaedd60153e] 0x73e8b50ffd9ee61b15f1ac779c01833ee26e74ce9944abdaac1833f5c5c5be0697bec2695e6f70ec6fa64a004699ddc4c3dfb3739c57a0d0209ed1af20dd2cff6d07a70114b837beb072b294841e122dbd41e6368da04902f58c740a0c238ea02afa42d42e65e122dbc95c6d80af915928de06fe75854ef7ebee442dfde6950601e51e708e87dc2fdff8a6c2dc90a66114e5df7afe2e26559415d2f6816092b032bc52eeb32fc928e8197feeedcd874fffa5c866f055c46050123a4a3822a160124bb8a3251061601415e181e5e28a27becb0060091fc755d0619464c4d11def04ee9f715d608b927488aaee16e4b4b66965837c43f8e3e000897dfb60e302a4690cd1681a3a9561756101de2d29626302722db73c860412ed400d2e20c2c142e 0x1f669a006225b17724aed23fd5f24b11b9258e49054102)
(.cut 235647457131
(.win [0x92fdf071c32ee,0x25cc9ff7a800aaade,0x404ecb003a82adc,0xe408bb0c3ac552c,0x6b0425b8a400afc0e,0x29ab92bd8390dc0a,132971508418,79445856971967762,792064951287,0x8439dba640d7e,2195633734394,1498107872250,5378560240338,0xde402c390dd02,872752873975,2023615628595,0xb1f6e5838cfa87,0x6d05d9034057e,3776454595891] 0x5979c8a0adae18e73ceb9dc684f4a335630f245d14793323144ab5d1550821d1b2b2530f68a10267b11f0b19719db4369e9e524f17aed3411b76ac26c2b55f98a817de79eed60ffdbbb3ca7b3accdf0656ae920301ba4cd94cdb3535e488aee5bb40e8b39aa5585a00ce52c78e92c1279ec50251b65c4323f0a3747fa12eed8204bf8223ef8604598d085464e5c1906bce091fda52a0d9204b71c294f3c504a89e05a81610c150832 0xcc1083e128462e8b9f3009a2117ce30a41c664120e1a42307c98f8c1f18c013448460f8b9f08c231708a1106b64c82e138ce9316cd2108be2e7c2308c5e289241ef836508c2127c41a1884a108c610741ef91321107be308c5ef7c1ef305f2118c1d37c2108be30c1e41ef8421183e108402420b)
(.cut 238025620315
(.win [0x23febf22b583a8dc0a,696400924652226,0xf25c1f9403f7,0x3ca90f6700d33,715048526021370,877999558240978,0x10b3a9908103a8dd02,0x4bce317b583a8dd0a,908805167646003,0xd0c5880cfa83,0x39f83d53db1dc00ad53e,0x600b5378fa0eace,0x1c5b9c63bb405fe] 0x6163f79c9885f0a1e7ebbd5a2f8d5ba6566a08e996cc567b1f2896224783997ab57abb7f1474b47ee31671862d6cfa407d5ad07d5e66a6ef197709d4850c70849505c732ab14661a0a33d509058ce958a392e760aa0feeadfff0a18406bab18556038bbd5b5be56e9694b041e9af09f228b8bf6eadc20ab4aa0aa1cbdcb4a762b5dc4d998451fd1d133bd06c14bef5b7e4a6b030fa275e186bc1b2aeccf06202f1fcca1d16f97b8c13632c1712832eebc160576222ee3eb0aa258b60fefd690352dd9c1711c54eda5da48940a695d1edb5a4a6c850bfe8131b038a2ba01e42c0e6fce04019536285167c538ca1e0c36 0x1e6727896ae6a832081)
(.cut 235915892571
(.win [0xb5244df24b83d82adc,0x107d1be93eba03c0dc0a,0x3d30470ca832c2,0x34f2a57eb3d040d7e,0x1c86d46fd480d33,0x7df1ab967003fa,0x224885560bc2ad2,0x5749a378bbdc3c0dd02,0x2b4916c79303c0dd0a,0x88c2e0460001f7,0x27636e2b923c3bcfa83,0x5996540b3d04057e,0x99bf11da50a5fa00ad53e,0xf2a862633031b200aeace] 0x742bef34990daf2a7fcb8ebf2d9717f974c10482ac33d105a98aa5af3fd2947e7ed22dd79447e43ba2372ebb3f107dc451598ac1aecdb4ee811f93510d6301816f0b1a1653fc36b592dd79f107214037c2d624c583ec93480c1173cde85eb3e72b1c04d0304c9556fb0143633014fcd5ef086e2371ab9df2ba8e23bd0eb95dc003035c70ff7bba84d9317f9536b5b8ed8c2b7b1023c661efc87c954c0d4f1409cfe4828659f7ef8a6cc37c788574e2b06e792ac0b43662912e8964cf8a3d225aa9b4983bef61ff9d825544bffe280575a7f86375eec4eb01fc7d3d9402c60bc518362c7e17e280f878ed9e34594c6178a11fac1b038f13e80ab7404cb3955a80733dac5185593347de398e0456b887475a5be7863088d1c0412400b71868d31679027212ebe5826d0c479042b1f91a40c240f3c 0x37567b244b5e2ed92c1368624124924b1c903e102)
(.win [0x1bdae7b53df03c0dc0a,0x3102e7b05032c2,0xf35e345d003f7,7941099918724403,0xf60f6c04003fa,7761448534813394,0x119ef3bccc6c3c0dd02,7761448509899255,0xc4f4ec1ee7c3bcfa83,0xf6d821740a5fa00ad53e,0x25dd6ae78c1533,0xaef29299031b200aeace] 0x1653fc777ef6a78377920a32b1137d6dc7e7d948aed400a1e59ee7d86cd96fba51bf937352c2502af3379ca1f9d823918688846c294d4b5969f2587560065407b2ea9d765e9e53bf061ca7cc1c2ee169484ea48cae41829a1b9c55ca67965276371ea33f61f4f9f8d77fd908f745f42937d3faccc6d89010aafe27aa1570234b34df3b7de18e39eb44acfbacb0ef7a6b27e5fa1c2e44aacbab986aac9cb82e3e63c04fa16010f4cc7d5d273835973e722d841e8fdfba335f53826f6c46ccbc11eac8c7c532aba3fc4202e10fc70af620be60803adae9049b3d4f51ff4a36dc021d32dc32bda8f5c62e1066ac4202e10fc6033bfed86b4c210e34 0x106c87623757a9c8dcea399112d8eb924903c102))))) (by decide +kernel)
def s229 := a s228 237794940779
def s244 := b s228 237794940779
def s230 := a s229 235643263853
def s235 := b s229 235643263853
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c230 : Covers s230 := Rapid.close s230 (.cut 238059108205
(.cut 237791205101
(.win [846925012415214,0x7d72ef983d82adc,0xff5abcdc3dc552c,0x2ca4ab9ee6200ad52e,0x16cd2176a6000afc0e,0x1d45e90386000afc0e,0x1c59441003c0dc0a,3122700759746,0x15170c7e43d403f7,594992842149246,3421355642163,2727574242042,794618505938,0x28fd96703c0dd0a,2441387988257,0x3758f7d83acaac1,0x84984bcf4553e] 0x65227ecf3e1dce3b78bc5314da79b8fb3678b2e33e318081d7fc41f6856a83541c59a73482ec5758238dc57a12255c106383c7f06d1ffd8276320ea708f65b19d9957911b553232142d4e8daa0d08b4954aa955447e65907860b34eac1d3d13fd2d46c61d7f7d66134cce44cf321a4f7ff1969bc036ade75216650c66e195a2e0010d3d890a9b9408751e7421aea8a68e49499f9883c6693e86600adff851d7b840e01c60474663090468016af682e1ec8b88608e5a600c160837 0x2ac425174dce94a3084038641f17a64f962b6643e7841d183e30846317c0fd242108c1f27b9ce93c07e423084a518b24f6483c6422f8c611839ef7c1ebe420f841f083df093c54441ec942527b20e839b5641f08c5f1745ef8bbbc042108c2317b9ef7c4d7c41ef836508c2127c460441f08c5f17c22f83c1e20c)
(.win [0x99284a1fc32ee,0x1b608b68c3ac552c,0x3ca6f9ee6200ad52e,0x4547d76a6000afc0e,0x3b1ace4603c0dc0a,4481213280962,0x25cc6cb243d403f7,575613949709694,0x87c4bd100d7e,458802335027,0x6614edf03c8f283,1795261727482,5934497934034,857206162808,24373101561,0x1cbd124cc3ac553c] 0x204ebc61418262eea9a18b5cb87b8ace628cec4e4fc4bd059ac22a950c9a62a6479ad3ccfa3e36aac70af8cadc36dd6e74ca808f14241f822e51f2af15ae974c065f378275e3bd9c10d78971564cd8012c3f4f70f2bfb60142720081d8417baec957ab84159066026a3801a2fe50412d8826f460835ef844da4e502f13bcb22247100b8bce0943ce350d9d8a0d292e2c517d78f0a2b668405a58e047466846a1801c5de30e2618a03f2e69c861ae017e600c160933 0x24d10945d373a528c2108ae883e2f841ee9ba129061e41f17a64f962b66403fb21093e327c5ef8ba618b108422d8c5f0845f007308421183e4f739d2797e442317c9ef8c2307cc5bb2105bdae7dd76bba1028108be318460e7bdf091f0841f083e107be12783b241ec942527b20e83964020f8462f8ba2f7c5c1f090845ed8bd565b6b6211c83df06ca118424f891d042108c6117be0e8482020f))
(.win [0x804ca1214032ee,0x7a025cac83c02adc,0x758f30d903c4552c,0x701e127597a00afc0e,0xe25a36cd83a8dc0a,33126778417858,0x167cbc0e83c8cd12,0x21f22b5b4dfc5c80c03f7,0x34bda13bc00d7e,6464581406003,0x1dc3364783b0f283,0x1ba51a9d83a8dd0a,0xcc558cc0578,0x9ab8f9403f9,7751995629507582] 0x6249a7063227486ba3581d4065a87e2d965363bd0736e6bf5ecad29c2314b0fb643c3fd0d49b366a7af7b8534490a808e956bb97c55696655c127485a0f90373c20445875d7b34990a3b327547d97a0de1769a991673643661a2cb37f6d62abe3000626682ddf4f241a32e284903e7811ca6201bd56307a11fe342c79e4126bde790ebbe2827b9f604290c06444c7fd6740b076a91a09710d92e628a650e6935a4e208cc46482dd5619acde648a1b9e11cc69628620b2e642a6a6001e93e3833d3600002862838656e4407bf628c463e0065c16187ef7e08c180a3a 0x7241a65c5798b73389f2dae42108b6317c2117c1882a42108c1f27b9ce93cc764423084a518b24f6480348420b7b5cfbaed77400c5041ec942527b20e8391cd241f08c5f1745ef8b8d69e41ef8421183e10841d69c41f08c5f17c22f83c502242108c6117be0e8482620a)) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c235 : Covers s235 := Rapid.close s235 (.cut 235878136683
(.cut 238026143453
(.cut 237761387243
(.win [0xdfcbff9c14a9ca75a00aaade,0x59b9fda23e4c1c03f02adc,0x6cd08771836c1003f4552c,0x1c91e44c18b0ba403c8dc0a,0x1c8937192e332432c2,0x189fbef3a9703e600d7e,0x2279367ff27c1c0d33,0x2379f3caba7bd403e0f283,0x5345807c66a9ca74e00af2ce,0x2d9bbcf7b6b0c02fa,0x6c90989f582c1003c8dd02,0x214f6e948c140578,0x269138f3cf9bbc03e0f288,0xc9ee7ac2a4e501d84bcc13f7,0x8d4b537b186bec03c8dd12,0x1586af14fbfb0c12fa,0x256ed7972df0234832fe] 0x730249f4d627d17ce68add026d065ee937a61b75e93c5339560fce838bcbe7f5ac46efa19e6700b7f5c0081346bd935348f2d85e9f8b00dcc3828cac7604a4f502bfe45063397176619b460e9c4429d057e63ebc6aec625903b2d4ca1b459452a02828d645fa02779c1746b59523492c20541de594b02f33050de146d99f092853b846cf17a5bf16b8a64d6b2dcf0fa9a41e8c081109c7327fe10e5c985b1370dd63866577a9993e1a27878a832a98f093a82c665e4313beb6ec154341851c2ad3996cf4bbdf1a7cfdb33538aef90f69f264f0bf001c7e64d155c16fad558af20581ef1cb62d2a2d094ee2108c5c6e3d86001e3085d9c4f302bd7b5313175816e36a3a015f961613b627a6b24fab6fc7ed1f1c401793372f320a340bf68d77340fcacca3b1ad852e91525401b88730f79698f5aa033cb6d956ba6501d7804fb08005adcfdd9bc94d9b3df0de14ed02fc0ba34d09cd01e3ea74ef7c60caf75e05364f0fb5945b284d0077c9b395ab36e4c14ddc7b0be0854cdbf496d620b70d95bdad621288c91528de806a7f290468620508a4c19e1e783c94d482206283e57fc748760002525380ed708c31163f 0x2f5d5e6f64229349756ec478b01b0411bb2d6dc6c54102)
(.win [0x29d54e9d12ca3afa9ca75a00aaade,0x11bde0914f31b5c9c1c03f02adc,0x1a9e8d0774378f97c1003f4552c,0x6d22fa4f78cb4847ba403c8dc0a,0x9bbb77954e20b4032432c2,0x73b21b740a96db703e600d7e,0x6e72b6ce8b1d72b41c0d33,0x8ecd0742c40922fbd403e0f283,0x1eae7af29d11229a9ca74e00af2ce,0xe6ca5ed16269b830c02fa,0xf79a18c55ac8d8bc1003c8dd02,0x4ea55413d3a28afba403c8dd0a,0xbf10585ca83c716bbc03e0f288,0x31bbfb8ae2b22f10501d84bcc13f7,0x205c39c0a97560dbbec03c8dd12,0x2e1be838d26fe3ab0c12fa,0x8bd7513c4c4c31f0234832fe] 0x3c5280f46618549f07bdf7d307a744ce7bba5ced86f1fffcecc4c3573b61e021ecef58a10fb9b14c56c0aa8afe5b3de7057fd9e58f32f4fad97e0e80a7b5d3305b393a1af8a1f3798914c83c13d92b08c6296d5b6f78c5bcd04cfa477ac03bccae4e4f0b920f11096adbfb7f146a5721b735c8033be07e10e432fd4da55e2f20a04135f4dde193481f5f55c644ca22da259109608096dd8c02904ba999ace5e7ad8121f9e211443dd551874dd2b8454124d55c3dc257563378a81dcc4a173107d107b102f767ae041b5d9521df8f977af1dc2ca771b2e1f7ef3d8ea568f86183edff84237aed746380fa01073b055f5d58ed2e376e1e076d2e5da24c631a92a084ef11bbb2788124b6e245a106e4c058791f32009651aa99e7842290085988776f288ed35b2e07255aa69cd23d10bfa6a2fad9ce61aa3016929afefded51e5b08bd9dbeb75cdd9c421b18509e94e9c5ff818eaedf72159aafd4020dc6d7b68dde8dfdf1c220a9d21d9979e080d45c6b1c973e398215f34fb222b88f5618931d24c3d9f69559053c5b53904455fde6815153fb7594c25ccc7b9b45b5ab90bfa69500d2efc5edd0b28ccf01495446f98a1dc310bc7de2a3787b9444002d9b78ec572bc6469b04a74e15af9457c574292eaf0fe91828e8d409ab982b5bd3e6253c37e019c4b7beca9d0080fdf9324ea20397b92b060e91e4474d8608464be86e81d866f882ce645d863c16966213ff9972bd3f12858c0adf0f66c217e3ae4862976f1026d9b6188102f374acff44403280efdcd10e5ceea79a02bb0c514f2d395a20c431f40 0x103d49b57ec6604410bb148e4503cfbd041b0e198b9674874207a082282086285f7e1039fb7ef8495b9106b9b36cccb73385cd506e0197c716c1b88249dc917728aa77e16876284))
(.win [0x35cf8bd31c400aaade,0x153840a783d82adc,0x1729b201c3dc552c,0x3384f576a5000afc0e,0x282005b303b0dc0a,6212355109570,2672031173939,0x797d05b03c8f283,778305809106,0x12d4be9403b0dd0a,0x3daf2df83c8f288,0x32a3cfb727ca3413f7,2610500211706,0x1924a49e83b0dd12,0xd55f68c03b0dd1a] 0xa306363d78aaa1bbd4d260ce4da8ba99c625244a01d5e7160248249c54b8a8df1373a302acb8766fdd1eebcc1e13d06d3642f3bb64c5fba05cdebc9083c4b0ee4fa43739fe4968b976539d1c27f21e6cef71a44ec09ee03a70716a8b85f9aeffd76be7dff44eac990a8c710690048d1cbca7c3fe3d0fa89e7eca5a5bc39237343eaa0189aa66501a678608a8e6977eb8e75326882db7ae22046612925a05080e294ac78e3062e30231f865c436501c7b8206d4e38184b8c1869fe743b2b801426ec8140f8444afea86173800928e08c16093d 0x10885a2e9b9d46b5f2888a642918ca716b98b7d00c6211ac22e8330d649084c108ba327460c7be2d0adc84a0f6c5f07ba527a2f4424f8b2b182a116c5b8320f8bdd17c2509c202849082ded73eebb5dd095cc83df06ca118424f8992041d18c611842307482020a))
(.cut 237791205101
(.win [0x1da6f99a9185a04fd3d54083d82adc,0x3517d7a4bdd0d841f6e92ac3dc552c,0x86ec9a58d4be7b18bafa9703c0dc0a,0x770a7418de0e183545fe032c2,0xade2258b81e23ec744b800d33,0xc4d52f960cce9987436503c8f283,0x41ce165139f832c4b0efc2ad2,0xe65e9b1c8544f113f0f8c03c0dd0a,0x15876e30dd3855ef523f80578,0x2b569b7706eae12f1a66383c8f288,0x475bf6343319873c06500727ca3413f7,0x131f26dc82f45ba9ab536f03e0cd1a,0x1fb7529b5592da7d3700e643c0dd01] 0x27661beecc75ce16a5905f10c81c314f7912c0d803788e2681c7e071c32b959fc9d3581e17e968b39eb26566e203a4c3dcc3ff6349c00004d80b6055677316b1cd3c5fa83c2353b74d966fac311e3648ab0c20aff92d7ff7889371c8b957aaf94fc71d74054379cbf6a0eb28bf27046dce67f6c10cd25b54cb72013410af2ef2a7aa6a0cca48905020c419017ea77145b5fedc016d7570157d3cb7aa0e155a1095266304cf39bdb18e55aa2fdb0c83102f44b006cb470cf8d43b4842d8ff2646cabaaa1aa2f0d89f3a60be7691f3a6fdac183eda0964ad1426f334766a770dfd45a2cceca49990919408c153911db6935468d4510d522edeb443d6b69f9b116b58d4615e8a8bb2dbccb2596c87735f679104e546002553a8705999f5324be839e6600da93b60953739de3763f89703d6fb614175e7061420bcb55d3ff71d3e8d738420f7c50c0759b78e5dd6a0c37c762931fcd331726eae6180b916d95722fd88177a83d23b6cd0009961e9655dedbc90ee3295b59b148fc4be5aa117cb1e6e324d321982d4a871047b34974ecc87b6a91c439ddd8432ae6632cd872814c27e0403d30219a27f25f46ea7c2da9fcb43889248761efd8e4bd0c572e380f1428c8cfa958566382072690b9aefbccec5867007587c4ed2bfe601918c3f49e6d0a4724aaea26202e0956db4bc1dc6735a40a6f46cb03f933ba956206058a1ae46607a198980519fc56a34b155c8e1628126cf151f1c03b6c9f2ce8469e1af867d13d56ec2856ef4f3678ffe68a583628e0df2c84656a2cbd519624253a0a4998ae580be40115e5e68fe3aa18ddadd2a158571132ebecb33bf00b2f0e01708598f142f411cd54bc751703385d631c002c798c5addb9f62fc008e7d0c76f2a6458f6b5409ecc96e932da7c6a2c694c4f253e 0x10094103a46ffa22841897310eb335ba4429614e17e0d5394a820e845ef8be31749b3bd6a2492945a46331083e346c5ed7be2f2b06a1430b7e9a04f883a117ca2e939d082d134e31593d860618422f8c611839ef7c002734a1cc013d01922108bdb17aacb6d6d73aa32268f383243510942118c20e83df2cffcb166f0f539d57083def7c211842318cc132f158b3f7c743c421083e30841f08bc90209)
(.win [0x1a0a19883d82adc,0x83d7176a5000afc0e,0x51309d303c0dc0a,795973006018,469225704755,0x609eda03c0dd0a,12913214840,0x3903fa83c8f288,0x1026bcb27ca3413f7,0x1a22d76a5000aec0e,0x16603f943c0dd01,0x3349b8ac3ac553c,0x3a7dfc184c00aaace] 0x433e57fb309ff980c521829c89a48dde60830f4dc14ac1ca8d46b7d9bfae52973b6cd23e068bc52fe51f58eb78aafcd26b0603d9d775eeb45f8cae8cc8ac99ddaa3107d7d3a5d35722bc7918e1bd07ff7a4f21e398ad3ea512ed975c905efa409acc015780179c60a6b501eec101970c031ca026a3c96036483958e062e083ed9e0a6e287978a0b4e3024b7c4822b28dc5c013330014dd302b7785308e28eeb922276084c39a381e6952b846e3ec0bd7a433a6103df80251e08c13073f 0xd021626225e661e05c229e53660a25660221e5da5e2a2e208c220dd59fcfbda0742225d65cb8d77a9a21de16a26229e418186))) (by decide +kernel)
theorem c229 : Covers s229 := fork s229 235643263853 (by decide +kernel) c230 c235
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c244 : Covers s244 := Rapid.close s244 (.cut 235610168173
(.cut 238026144475
(.cut 238059174747
(.win [0x3a9247ce803c0dc0a,0xad06687832c2,0x2149ebf0a5f400acd3e,34877805167607,7654057947696510,45144944938291,0x10087f622c3c0dd02,67308381275508,0x174babb8783b4fa04,0x32b09830a5fa00ad53e,0x24b8b4bf83ac8d3b] 0x10a4c582df2bbf622150d343886837efdbbcf854a224c04b8760f885a488ba0c268a1311cfb82087b55b5aedb90c50700b71628832c6be13f53bee99b28cc359537d6329f33539d1f544e6c2bbdc907a06d2e26e7ff73b4beebaa82dff7ed04256dc0691b8fdf6ca0607b889789e5dbde54cfc0263c7f3f83bc266075baa550c945d8c5b556737499d054ea7662c0d4a668fef878d8e15bb2e70f683051f1de12cbae8d15b8b6a6bee7d1a3ebdef6ae0e71e2229fa4b09ed83f8b6b361feb5a5a22e8e920e6bfb829233c3a716d98040f46c58e9cde6d41445cd0288b8a0940b0cef03690c1909bb 0)
(.win [0x7392c07103c0dc0a,23392678326978,0x41949f0a5e400acd3e,4271317189623,818153639644542,5636900785459,0x1fb8a98ac3c0dd02,137993651576,8359592854900,0x2da6b99d83b4fa04,0x62f33d0a5fa00ad53e,0x487a09383c40d3c,0x1b4d80a5e400a8d3e] 0x5d3b91c0b0eb9328071a66e77c3b8813f3240dc001d11fd0011f6be30487caf9c697de7b917cef5d1cfea4d3f48bb7bb577f2e2aeaa2d85c2a02a8422ce8d1ca0aada759d78223a7b5c3a58e82113105144cd52befcb341207c0d58a6b12dcdd4b851406c9a9a89c03b3977496e7dac21059cf93955161d0362adc178d8c28208c5458b6e402c025f8760e0da83a8992139b5147b233ce15e303092efca67316d986b56e713d8e05ec8626adfca11b1e6a4f2df446cb85497f356bac68af58c223386c160837 0))
(.cut 237794868077
(.win [0xbaec2683d82adc,0x3f5e1b0c3dc552c,0x9ca35d703c0dc0a,1287029535426,544383435767,675376794931,236389149394,0x2dbe43703b4fa07,0xebeb16cc05fe,0x13c0a0a5fa00ad53e,76693430402602242] 0x18d09b3dc8ad60f0d8b24b47364602367a5cf86d4de1d0cd2c611bd0c6c85bca1145542b8b52eb55e418ca5be0d421e2b908808104e17838bc1ed2c95805ebcaafe96f7d2d0130dc32dceaf45ebaf7e6bd65951f0f894752a56a4e1fee82619f103ce78355fd893af041adc501f70c537c00a8324281d502a11870ede3036bc20993316497c9169300652c00fbb30749c705dbdc29ed00077080ebee250c18e0a662959b823546301477c98a67140e7c202553892a3e384f18e4d6e18c13073f 0x6a042307ba4f7c61283c0590442745d5aeb35cf2864230849d09bdee8c43b9083e127c62e83a13c56422f841f08ba108442b108bdef8be506c65142042317ba2f842527c81290842308c5ee7bdf172a41ef836508c2127c5ac907be308c5ef7c1ef1ee423183a6f842117c41a20b)
(.win [0x23b9be021abe5ca03c0dc0a,0x47a934ff231a2832c2,0xf9090e1a56f9803f7,0x3d456f57554b3d100d7e,0x245c4655955bc00d33,0xcfe289c545b942ad2,0x739cc95acf4ae83c8f288,0x3eb21feeb65db283b4fa04,0x18205ad4213b16cc05fe,0x179d5c442bb640a5fa00ad53e] 0x2431a2bffce40116ab76f6dfc4ab3e7f1fe2039e4ab368daf3b4acb0befbb6eb798bf58f1faa0d6c968b13f2995fbb0454d7d7cb366f91ec64849d1359cc6e32c462dab89f24b7844e37ce86ec13685f11af2e7e933ee9c78df157c5a195a08b3b3496523b67184ec51d77c5b80a4d76da8999b9d9bbe9ed8d1c2cfa15f08ad7e950da201a5ed3a965aebce38ee2b5367f7b39059f00013705a262e40192bba4dc54f78b83b85c6349dc984ef3c5de3e7fd756bccaeab8a40a15e6b7f90be41d48a38f200b4d9950cfbdabd81fdf1367c30886e4e3578f7c3e5ca8e848ae7640569ea95c0bfdf27fbbffd09f675d52e4ee19a65291545e6c77cb70240088560cbb3b9a83992b028d666db5ab4e3b129bac7ea0eb2c36a7b98869381012b7caf67493b211d50a4a59aa9b185bbcc21d7cc9257c0fca1a87a56d1ebdba0532e289a84de65ff964303b4d1efe7e6c88d368f9037304ebe575b3d212f3f36720e7a663a115b083afbe10375f1ee7eccd64bf54cd54101d09b5e625ab2ecc9c8af36f688c0026fde0361446c3026eaaea5fe4c48038462f9e40c8841afdd0e083250a5cb05aa0db1603d179e0841eeae9012e1007d58115e0e98ff82400243a1170e6567d3a608c311643 0x1c08510e5404b1ace49a417f91a1961092c962924905208878d812d71ab6db458103)))
(.win [0x2b303d5696daf5381ac3ac552c,0x10b439453fe5d81fe83b600ad52e,0xe1253400a26f117c5b8a600ad52e,0x3badc99e19e42b96fd2a400afc0e,0x9547e15a36674d78308390dc0a,0x162e8255e3bb2a37a032c2,0x2d2cfd2c077965809583a403f7,0x21447b8ab6ca2a1dba700d7e,0x9de6838a5171e52780d33,0x16140ccbae1602f4f9c390dd02,0xddc29b3938e161211822fe,0x3d2ed6dff0b0c101f3f9400afa0e,0x1c7063011956a68df4d29400afa0e,0xcbe4aa2c9a44f994769400afa0e] 0xfc080499e11f3c951fab264cf0c56545c24cffa99603ca7e8de62848f7b44325dfc29537fd91b04baf45d6c83e5bd4d2f166f1a7a97d8fdd17a23c7c33364fd82b3028a8165956a7d75b78bc903d2dcb5739e261f686ac9ed49d08e04c2ab5aa59c758f6231bca21fe263357dd1e5be72f6220838beb5e72f3362e6a27918a0f98ea64782a5adf1890b5fe85e8167d639421a98449b61f60bd7e7c1ba8f57ac745e0bb953eafb3de2a11efe55cb3aa6128ebd646747805d1471544b5e919340d5ccbede7c29550981eabe662cc2894490fa3986dd34af7e14660d5ee1a2351961e4ede4d611f313ff086e7126b869ba61cf2017955e4c0bf588f2cc3af4496fa3df36ee685e884a871aec4ba24889423f1140a8e32c42b7353123adf494e9950a557560f38d014f96aef279b1d0e36708163d54ada900e181991f6977575d47843acf758047349d09622bb34fbbbcc7e905118098896cccf08587447b1cf140c9e66d52cd6d334fdf0a49ffd857cc90e885b75b3131866f79e04568a66894eb25be296a5e09ffad6edc1276af387a9c94f7047a3265f925dfa7c702390c0e653b882b812522c2f6000fc6ea0c6237fff6840338c6f71ecc9f2bc9ee6009b9e5eef60d63c8147109022c1988e28f9491a3228393b82092e567fd1b394e082bb983b9e67c5b8044742e024c64dde08c82e210942a4ab8816ffda53e95a76d7760866aff02e464cce14c584d02afed20b8a72b65b31016a60e105a8ef84245cb979006711d971ec2e8c70afb7544761b2f9cc50a89863052d1667100a57f7e37700739e04c3f1d44 0x3682b416bf733091cb2571cd52546046f9490125723b64b070102)) (by decide +kernel)
theorem c228 : Covers s228 := fork s228 237794940779 (by decide +kernel) c229 c244
theorem c218 : Covers s218 := fork s218 235610167149 (by decide +kernel) c219 c228
def s254 := a s253 235882339165
def s279 := b s253 235882339165
def s255 := a s254 238063368939
def s272 := b s254 238063368939
def s256 := a s255 235911690987
def s257 := b s255 235911690987
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c256 : Covers s256 := Rapid.close s256 (.win [5325752224985838,0x358cbfb82032ee,0x292bf37b2a800aaade,0x2f27ef62c3ac552c,0x3b6cfa4683a0dc0a,0xb7e31630384cd12,0xdabe76683a403f7,4028145077555,0x54fcfcf4c704cd5a] 0x7045650ff12bfac5134fad2f7928c64760f226798cc6a5ddf566228c150610192233931a60986f6e9560a9612774765dc4e025bc8d675dada298abd7f06b854e692559fa34880722b8650188987f9e2baa89d17a4462ad62391207579f1b830d13f25269041f7cb7a1884d54ff448fe08287fd982c4f8013ffee202edae904b6e8f009126e729cd640a8133994248de0a549992643fd9f4ae3a5993945636db4c2f012e594d5cac0363b72e2d39f6abda707cba6b43b4c264d2c7b0335d6748bf7948f854bcee724eb98c21fa73963aee6ec8c45663a0521575844b9651537ecae5bbc081508c2 0x77e225edeaa165d200238877e98399c854a381225e5e625a25a408b88998876988999255c225da9aa5a1e64840889978779978a818a92225e21e66226024187) (by decide +kernel)
def s258 := a s257 235643255659
def s259 := b s257 235643255659
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c258 : Covers s258 := Rapid.close s258 (.win [7808598991188718,0x67df52483c02adc,1584409084922,0xf2fa16b300d7e,922051939635,401794409205,3910612820729,99920390869,0x8d00c9903a4d425,0x4d87c16cbb58684d428] 0xeeaef5bec0bb5daac12f31bb300c63e9776cda0c34426b2ece5b29d26f85223fc21a8c05d5c48796661495f6e4f06493e286afeb02e2fd084e7f0697bc32bca80832b345365fbe727bffd418c41c31c32afcd99eed8f6856d1a8b7939fc3b992f0afc8ec13c8c209701f4439a0e25e10b42371619682a85815e92cb869de671bf18cc5e0858e8e4dab5e91f35e805369e7430e9e6d1dbbe0cd2c758584679d9e7d8cb6ef87172e9c1c76c83cc6e0451b1e3c1b0e89a5565939b7483966502de162c72ce00d7f62945d638505b63d869fe04c190e242c3ee042ea1e242dff614c140844 0x18ed8888a7978899682be044cc544443b4409dd22ddfcde5a9a5c45b913112f10f110e4e3c89797989689690caa43ac3bbd3d54c3d8e21dd9a69a9e29c22187) (by decide +kernel)
def s260 := a s259 235643787099
def s265 := b s259 235643787099
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c260 : Covers s260 := Rapid.close s260 (.cut 235882273629
(.win [0x5dc79a13832ee,0xbf1bc1c03f02adc,0x10832c1003f4552c,0x3402ba475600afc0e,348146893818,0x265d3c0403e8dc0a,1599693140674,0x69ca86fe00d7e,8133394828595,0x26eabd403e0f283,2026102072057,1778119617237,0x978ec1003c0d425,1288038003363,929273746154,0x4c91c1003c0d625,0xc187815c029de,389744387172830] 0x449734692deed82e0d980a26b04e828aeb02273bc0e64c780f2b9c3456da873430801ecea028f4fbf50286d7d8f5f5e7f09ef852d67bf105e1c04c34ff1f111ad08f467840a1d6c4c9083202678d081c977a6c4bd78aaff2847ffc49945b2024a8c0021503bf111f4c042533f252b5ac4901878411127ce529b7800c3bad3c2b831804bbcd01cc700028ac1946df001612c18a9ef0c48b7c3811530801c1c1808bf040c997c5c2e7b1833a8c00e1508b3 0x304c908c5f1849f07ba0e046a41ed82e567b612744009109beac822ad9d9f20bec420f7c96f8c6319b8208107c5f183e108c2334fe441f08ba0e8c6328449e2908c612842107ba10297c4251949cd9b6517c0731108426ea460e7c18f3fd641ed7bdf1842318c81f7107bed182e31a41ac3394422f8be308ba117441fe907bdef84230846313f2641ef8421183e108402220e)
(.cut 238059109229
(.win [0x66367aa37432ee,5065087739245294,0x4657fb646432ee,0x103231cf504082adc,0xb4ae9ff4c40c552c,0x2480245548400dc0a,6539944851934590,0x66802bf2380d7e,65405768437043,1713532314357,0xff144422f9,20192816802517,0x9a9def9fc3ecd425,24320701371114,0xab606ac2c3ecd426,0xdd0d12c22e9] 0x1f762a45ff2167bc5833f53d039e379871cde5c88074a803de796b09be4c115be3bee00251c23184ba3293983264b5ad40bd5b961f7209684c3938768c39c583dc0e87b248167876b993356557538826a716e8c4013f1705616d95b9ed4adfa9e6b8b12e9f36467a9c4838272f7d3b8f5086ac354b3d7f04447780ab9e5cf3aebb925bddfc60486f3cdaf02bd932a84cb174f5c411762c3020d91e04c9be60838036400bf2e78403462023a0660bfcfe08c190a2e 0xeec042518c2507be0f74044f020f7d1f0551f49b9e168610946175b651832504db24839ef83e108c23270ada042128d98b9422f934bb8420f73def842308ca027c1108465183631841ed070a48426f7d5ee83e0f8daa8c42317c6127c1ee83801ed20f4d6057e15aa4a60524108ce537b23293a1006568841ef92df18c633702cbc41f2732d2651af845c81a20f845d0746319422efeb908424f8be108c5d02250884a32939b36ca2f80525442109ba91839f063c1f2a2108c9ef6c61294228081108be2f8c22e845d1484d483db07bdf27ca518258ae41ef7be108c2118c428215)
(.win [6459131044311790,5846297301758702,0x347cea8804082adc,0x187cc1d2c40c552c,0x8202a50e8400dc0a,5139168656625022,21650600889651,0x582fee383f8f283,926772634357,2323930950357,0x1e8105ccc3ecd425,5657502946026,0x272da8dec3ecd426] 0x2936b5eb84029ef28174697e98b212150b4e76f24f3acbd0fb54a22a009c91acc45dbc98be0490a8fdf0c38e9de4c948afed5722f5f00ded5b07aa88ea8efc0651b7c0989f0890ea5658f8ad8c124982716d1771c8a9817d8aefbb6b4edeb5c4f3b149a85993649f72d19aa8e82785348b14223a9acd91da22b9c3748d5376c30899f128882a330248a1bfb68876d4f92daeba8688bf256652d890370c00cedb100965c30b6db340d9ff6140c3b802642e60c170932 0x10e641ae7b26f7c67295c00f4834d22ce6eabead287ed107bdb1855d073a311271212a49b5939ce82e4973a42518c2507be0f740279483df47c1547d26e7810590946175b6518325004b6210946cc5ca117c9a0022426d759d7741888383e30841f0839b27ce52a120d908465183631841edfcac2118be3093e0f741c1cec41ed82e567b612744e7a483e11741d18c6508924a108424f8be108c5d027f82128ca4e6cdb28be0583441ed83def93e528c024211))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c265 : Covers s265 := Rapid.close s265 (.cut 235912157021
(.cut 237791206123
(.win [620311983960814,0x4a4ed29ec32ee,0x9777aa104082adc,0x1b79811cc40c552c,167708197882,0x3f100c938400dc0a,2538160009922,0x1f4d6d10410cd12,357665846857086,330729430453630,7461232708915,2934456462037,0x1aed3dec3ecd425,377876218653662,2442488459939,4016883914020,918063686377] 0x5e6cc0364a1f8ba123450868898747a986e609b4beb2939c0512a46134eb3d8b844d25e7276259fba79c5e2423e649b5217f306a5db807c4cf7e6d9e29047496e5398f8aa488be6c638247abac7501cde1a1ea1d35d9972db5e2a28c028f38d54fae1370ecab1dd513321901394816a16a628c231290e92dbaf2b8a04526d024638a0242e0041fd800021e3824f5a2086b6d04c8f8a0fac6781373842622ec00b9f8000fd600c160930 0x95c445443b454cc589702224e5ed755b18291111314f0cf2f1014608b6877778989802644556f99e1d3ba8080232e6b255d551445b913376a94f510e30548768598889a89000e42a2a3553d65d83252221a1a1e9e6da61790f12d0d3335122e008a9aa65b5a9781d844445b64c33c23825722269dd662aa24e89112f2f312d12d253488758777a7aa9812b643bb34d353c5391b721de22261e222022192)
(.cut 237791206125
(.win [0x9862f243032ee,371840703804142,0x16155cca84202adc,0x11082ebd03ec552c,0x498640657200afc0e,0x6b9060288418dc0a,3738595766978,0x2797cc1041c03f7,0xa96f12200d7e,557381336436094,0xb315b640d33,0x4fa176e8410f283,4839365421781,0xeb32eb50404d425,4084624274083,132803203818,0x457f7c503ec55ac,0x33e5920d5da00aaa5e,2993684764065,0x763c9a83e8aa41,564252416431550,0xda66ffb9055be] 0x1b1ae2cc226c915fcc8fcf645d3fe83d32c5285b69ec6082b8f1c21541b1afa7f3c7607de3026533c90bd67e06e2d762075b77860d900d0de727040db21f1c08c118183887f831b1ba00c283b0108d4fe4a1b8fcc643df6900b20ccf43fa23c18b6ae882e043858352ca97a6e2820d7001ceb802240c0860261881df0003b436422afb3456d98507f96b1505978f043f070906b1863e03c48180bf81a618d70e16082d 0xac84210841cf84e508c04ff908c20e9468c65173058441b44e65b549677b019810acd9674dd5531ce01ca424f9d96e9362e7c80f01094ab75ae8b93ded115642938ca916bdad634178908422f8be308c5d15a8e42319cdac93e5083c2bc9084252732709c5f202e641f2732d2651af847e52107c22e83a318ca11228e42109ba91839f063c029909bdf75be2e93a2f102a422f8be308ba117448db108bdd274a2e83e31055841d18c6118423074822211)
(.win [639843360060142,0x7fc6fe91032ee,0x17a3ff8604202adc,0x46edb2503e8552c,0x66ab3f608418dc0a,419940731456894,0x6342f41000d7e,6750472506675,0x10fad4868410f283,0xf0db8022f5,3096107821781,0x144b99ed0404d425,2929879683818,0x2faad503e855ac,0x171e7c8503e855bc,0x26ec098d5d800aaa4e,0x58356089d5800aaa4e] 0x1b5e7be22df111577e5dd8957af85abe824f5d4cf499177741da9381b13cbb6d155eb3a75c827efd56b57253e90da091223d168f90fc6bc7898be3e0d43fe231881bdc2b9a6bd93fcf9927cb92f08918ed55442b226c8a9d941d7a732b95b79af924df851f7de55ab817ddaa2345ad5549b64af2b3f127b549909b5e1aca63750c1f0c585376083ef704106f80055ac402cd67010ebb917094c01e14e0077931c4edd800607ce9defa378b8c9e204fb4e7cbaf308c405ae3ec2c21945e00c1608b7 0x7c24210841cf84e508c0184108420f9c5d17bdef06d0423083a51a31945cc3c110acd9674dd5531ce721a421184210846107c879790a4e32a45af6b58d41c442319cdac93e5083c01a9095b6f90a8c9d1930b30422e75972939ed9bc8709084252732709c5f2082041f2732d2651af846ab4907c22e83a318ca11222642109ba91839f063c2220d)))
(.win [94993475379156268,0x418296475600afc0e,0x4916c0403e8dc0a,177924747970,0xa0816803ec03f7,53499159121278,333600001331,0x2f3bd403e0f283,0x16bf9ca74e00af2ce,95943144187157509,685265916650] 0x27e6bbeb936ba9ecf004e4bad098eca005ec7ed01dfdfc145f63024d33f94c57681b0ad4eee36c58e1dfcf03bed692a3bb496e33a77584cca245032d3c51c882903e580e286c2b8fee8be2987b3aa1d7ba721f680f0aef8b4608219fa5005e2049e1072f140298001ade05beb02fff94013c401de604d2183064e322fe496c72088b9204136e4adf881b5ac2c8d61596f8121bdf139c21286102af24501860ddc206c6b0a92184069fe0cc83009c98a0e6c7070e00c1206be 0xf190a8a8d54f59762988966e3aa675b705042b2ca3e454ee17b2221a1a1e9e6da2d10f12d0d333512168888b6c986784704245bbf9bcb534bb9f225e5e625a25a41a188)) (by decide +kernel)
theorem c259 : Covers s259 := fork s259 235643787099 (by decide +kernel) c260 c265
theorem c257 : Covers s257 := fork s257 235643255659 (by decide +kernel) c258 c259
theorem c255 : Covers s255 := fork s255 235911690987 (by decide +kernel) c256 c257
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c272 : Covers s272 := Rapid.close s272 (.cut 235613903725
(.win [0x62c855e3e00b2587303a82adc,0x912eea1c51c4fbb003fa,0x15e8250673dcdc06aa83a0dc0a,0xbb7d2bfa436df98c03b0cd12,0xe694800664f11110400d7e,0x11f0cfc1ea31bf968d80d7e,0x3e500e4b3e2ff13980d33,0x8da70aff546c5bec22f5,0x4e5a6cdd62184b4422f9,0x94701762ad0887c743b0cd19,0x6534a6c8e053652ed43a0dc05,0x729e7c9900bbf0142ad5,0x1170befff80bb030bc38cd425,0x9bf84f399254e84c22e9,0xa905f6f9ecbb4f8803f8,0x4b814f6d0d2acde8c40bfe] 0x855c0a57f0627ef50944e868523912fc75a46be467046eb85e2408476ae20799f690b9ffa91511ca8bf2b32acfc31feef4f68a5db61d7ec34ac4aab41f3d62dda1d6dafa30fa2a7611d8e9f1fd456090091665ca69d34ef008f0dadfb40b2bd3da99b74f0b03d718319833cb7c13a255828a8b2146ca534abf6bb58b78b01d8c8e190530e7fbbd451088225959a74ab0978bf59eba270304d6fc132acae9ad42482373dd4cfbdf1ffd63e58d59e81e25b3228b17f83e7acd894bccd7133cfd4fdf026775be81d080cc383fb2048527c41b6ed500c6b99560f7bf94c692a838935365830d9ac4fd7aa4b5eee0aefd512b5faa0df7bad0bb7be56bf971248adf229f8dc1cee242233bac0761948b0f6582050d2c848e193fbab9cd1d840e513676803ba33b6edba5e463ca27628ecc1844493151ddfd6638e4c5986adfade0b0321231e58219203747d30312d437d3bcca0cf1290e76b9e05f1800f4fffdef18fa8421c094ee10b884032f078c4e20d98c21a7570921d030ac9b1f1ef06a95981c79562ec66a0bb33cd786d843c0a4b0fdcc363801695f24b8b6dde10859efe5f0d62dc61eba47d41b573d9800363e19c1f75328292252934804f273d6f4b5fe417924a213f771b6fa846fd47950d7c3a3a901f40da0e399624ea059282a2e086ba5b7538a3d1c3b 0x7515c68149d77124abd71c4e63ad2ebfe678444e396c72c985d389759ca712baecaa557e97c66fcae6744b646ac96d2e20bbbecaca11198dbcf6b1c8fdf20e2a6d44ad65aa8ed1d3573df75d82125723b64b06e107)
(.cut 237794940763
(.win [0x104b554d68dc4183b8dc0a,0x14bdfa84659dc32c2,0xe22d9823adfdb1d600acd3e,0x2de36131cfbb40d33,0xdffb31cb921022f5,0x889e65c54865403b8dc05,0x131bfc7a00b182ad5,0x3d01892d7408903a4d425,0x50bf9e15ba7022e9,0x14e605d5554e409f7,0x47030329383b983b0f207,0x7f511e4870a40977] 0x2b9f626a23a8ea9d2b432b36b4e35c5ede52b9a420d87824469d6f1a22d48426e62ba0902fab207defb116d7956a522edf057b5435a386114c4da223c2b64025ee984d095ce1ce420ece7b2a5154c87b31635cfa852cf380878d2cdaac1aae0a96628b6ebecfee9ae271413ea7ef4fe19f2c5fcb59626a075fbee2bd62726ca0fcac14662a54dcc2be5914fbd7d15c6f80b9f9ebbcb0bead4a539e26e87b5f30b6e26b0e3932db61f11015cbdbb572aeccd21a49115e170966d3bdf5e7e412c3c5ce9937baeb748e9fb5d47ae92aaabd98053b42147aac4d3092cb9f1d4a366b51e7f104eaa3c3e5906a1ede64f1a7d33177e412d6aa4c0698ada310eddc2da0712bc0f9eb79cae67effc017475c926d94a34e2830b8153c810109d5caeb2e1fe180da593d01c91640a5f2798c0ce5ee979cd910402e0da6ff9b06e4ea8d23044a233f96f65156ce5c71be61c3c1d849198196bb5c5ecd8f402e0da6ff5042f0b9044e181234ad334e624ef0f56888c1030e5c3a938a075bf8b584f8712b8dae537580a97db4e6e2866b32e9a3c603d509f7439855e1f7787f04402e0da6fe58c2c13c4 0xc1e81bdf086484dd866859a84d2579211330f2d1114f3601067f90226225e21e221c4e183)
(.cut 235647982299
(.win [0x8eda3b8c21a1a5be0803d0dc0a,0x8258d709d66e3d46832c2,0x5b3201b53aa71a64e83e0cd12,0x74ca39e0eff6b98e0a5f400acd3e,0x2226a189e109d9d0700d33,0x79fd24e91f6dbf60422f5,0x1ff3c514ce813e6d343e0cd19,0x40f433972ee734ca4743d0dc05,0xcf9a705f43dd4e5cc2ad5,0x227d99f05fa9462f8dc3bcd425,0x3068ed53a9a559a6422e9,0x2508558836d1cff6009f7,0x4d1a9fdce2e2ca2d4603c8f207,0x8d14d67c7a6ff2b16e00dfe,0x382d09b846f10ea00977] 0x71868b30923e9eea401111eb9a1338b2a4caf4a185180e7239262b03ebea17d6b8cd8e74744cda0ea99ced4c67428203e7e62ac1353c8dcec00e59da7daad7bb81a15084758f69e6745bb46fb3c9d1a67ebd709ace18fb017171bc2d3bb84e2077d7a3b1d09f7a774e1873780b57274deb9382cf2bee4f89a077a3aa8c9c7e912d99d2506e9ff5813b3f721bf8673d9ac1f7756e3d32ec7818d27de188e579d03135ad8dbd8389ffc663ab990c153ad8c9da2bbcb1418794c4e378e01edb16a82d810afe09e7ce12d9cc99fe12eaff3e0a3fbc84ccdbff3da28e168b6cba04c7e76f1f251b5bb099bcba1eef7d6cbfb4cf27e06b33df57fcbc7ad1a7088235f0a2939c003f0c7504b3eee3919899a33576bc36049e280405466a0486731594d053527d8cc49e04cfac901ccfa4c6aaa98b0fd9310d0d314da8d540b951c70974e18a93efa5b121f5d92497a499e9be5e0e301931c8627d0eeed64589f6ad0286f669a0342c9bf2fd2240e1842b2d8c7f249738c7d2803dc313c57e107e7314e314abffbc0f481f50655e38e081738ee5be9aa2b8636e5b6e1b5799de2037fb81a66ffbab8e09f4eab03e75eec78f0800b71a2088d46a88fe6b1debf51878603046fd92ab0974b89376789825c5e1ce08e253615ac98e878a71798b989c23c6e39c0bff14b4e8ec79c12ce69474ac57be30641b7edd63ec379400a8d1fd477781e200cda7ebbaf588fa0188c39d83a626ff78430154302bab0f82096734a3a562bde10c401d40 0x9641468feb00c41f17461572e3272c02fda3cb9b1b4882112912d27b19a78716272a3fc177109c9d55b1d09ca5096734a3a562be02118ca2f646118c202ba3f50ea0af00422f8be308ba1174474205)
(.win [0x4171c2b67503d0dc0a,0x405e21a8032c2,0x28b0a9540a5f400acd3e,5871881588051251,496395834106613,0x28fec1bdb443d0dc05,0x8cb2e4a742ad5,0x12a2dbb0b0c3bcd425,4576049692158942,0x3daa44b9422e9,87354960251383,0x2f55e8343d03c8f207] 0x2aa216b15fb880f1f7d3ba62435c49ab8c57771f00809eed355edcfc5d5402f522a5f417a02182cee5dce10015d55e0f61bcade9f76a7318606c13a3713a71e61348068f3c520b74ba832088bd6add55a15fbf246472d86be2129cf604b28662b751746a592dbed8369404eaa7adde5d38785e0cdbd08630e14ba68d47011c73f2e60690999acac603e926b871c77fe9066842a82a015331042efc1623489e98d914b92dac75f278f4ec27770c497d2ec92e00e771816d25a2e44ceba8e9c25f994e0865f2a1946f93cee90575cd7a0025fbe61845e3df880aebed6382882a2cdd91c92b30cc2f884c406f4a9f043d02d3c5026eb8038f4985d9aa8097ef9ce253356e780510e98e627b796a8c1f0d3c 0x94cd5c2266a5d262662034181)))) (by decide +kernel)
theorem c254 : Covers s254 := fork s254 238063368939 (by decide +kernel) c255 c272
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c279 : Covers s279 := Rapid.close s279 (.win [0x5b910c1fbd0a2800afe0e,0xdccda550689837c552c,0xa5bc7d7c97d31c00ad52e,0x2006ce46207c0370dc0a,0x2f98b611d832c2,0x35687857ce1837403f7,0xb451360aa00d33,0x83558c3e2c22f5,0xa7cad032b34370dc05,0x17db2380faaef1e00add0e,0xe7755e29eb8370d402] 0x2815fa96888495bbbe9c07541fc20575721ad1b93a3290f20d877b21582ef1445dd69240c8793012742ca6307af7d3cbe506efe39cad0b4f72271c5dae853c858be58dfda0165de48a89247c8f518cd22bed721adf5169deb4c649369e8b94f32f629ed6c79768f9be18aa947c327abe8f3c6a011aec942b4805110023062a9a67bb01d88bcc548e3d6df4df0f2e54a1bd54a6edb46a1b8536b4ae8ae6f19f255f88a28094edddb85d9bc00c2fe47edaef7dc42f325a7208569c80004c0ef2173d1c28cbdfa2144bf2ee99cb7fb0e989168e43588bae35b511c215777b1f65a448652e22f7aa21df1ff564893f18e20612e8861b9a03815aa2e4083cc3fb88126eb82e8124c603b981509fbdd7ccdcf688cf04626cdce90c8f8adb624fb9e94d8841375206c1808444fc12647b94e405a3489e46308791b9936d0bb44e19b80921d0b1c8c826103e 0x90ebfce09649ab52281bf72e01198dbcf6b040102) (by decide +kernel)
theorem c253 : Covers s253 := fork s253 235882339165 (by decide +kernel) c254 c279
theorem c217 : Covers s217 := fork s217 235878136685 (by decide +kernel) c218 c253
theorem c207 : Covers s207 := fork s207 235614361325 (by decide +kernel) c208 c217
def s281 := a s280 235610168173
def s290 := b s280 235610168173
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c281 : Covers s281 := Rapid.close s281 (.cut 235878136683
(.cut 238029814619
(.win [0x5dbc8aef2800afc0e,0x4038d010360dc0a,2690132226754,1196296766455,0x7415da4c364fa04,438255104034302,0xc866c378360dd12,447119510483710] 0x79d953d91c6762f1e28310938bd353a7f3a0562cac3d15c493255b6ff7bb9e8738ff1dbf545f605237b18bf32a22726e44723f2d28c94393eec64f19cdb32fe4a4639e0d32d44535196af7ac068d1dc1cf5e6d54dafc296ff5c702aeb6a53f041deba75b8db21ba57d07cf3b5662390525d157109f0272de59de1886fdf182a525af093704ae5e81ce7d9016d9e4c946c603f47f2454fc901035e74c1507b0 0)
(.win [0x3b6dcaef2800afc0e,0xc5bc3d0360dc0a,824020841154,261786960887,56272355831,0x22f433ac364fa04,0xad78c10364fa07,0x5ee737cc05fe,0x26100a58360dd12] 0x42d8a3f1aa23c7ca8cf73c9e640d4c8ba5ca43eaa63d4c318f148fbbaaf2d41f85857b42242746bc9392e6d8069ee7414ceb8902defc1d4e9907356a37a3b10b8ae7bd89b439071eca9a7961997760cb6ec827928f67e86cc6dc805d675b90e80654e2310075f72c72f10c9d8c17f335e261a408b735ef2782234c92cd6300ccac2a0cf103ab1c0bb7e7cc1306ae 0))
(.cut 238063369051
(.cut 238026077917
(.win [0x31af3b5407c1fc832ee,0x10278c8265dacd0832ee,0x9b37cb8c65c2ba832ee,0x1160a7bb4fa11dbe000ad52e,0xc728152519a39bde00afc0e,0x30b2f3cc1e50450388dc0a,0x480ad2e04cb5432c2,0x2be621cbcdab3d95a00acd3e,0xa75b00a2903c03f7,0x1b9bc93c60b00d74,0x1117917b034924037cfa04,0x68f66d7cbaa4e0398cd19] 0x46c074c043fe066362819b79c15a5499675cf10b20a7c32d6c9a27587486b1dc66957b491b88091cada4dae9cd5afa0de88e6c0d91ddcadb82ded4b2e8ccc483f74ca85f50bd03d4adcca27a62f11ed95c3b745732b53f316d1aa7d6d34411f10fef83e30eb887f7bdfbd329a6d12327311abda9495196baa460ff5b2475d52307fad9257502fa5f0e64bbb983d97dcd26be8926be49611e4e12dd4ee6c0cf5e8f544734264bc3ad5c5b371fd686d68953f184210042d90950acf0d34c252e8567869a613313ac21b16d496648366e63a15a435c96530d3059d17e3aad0edee7ce549858bb273cbe7aad93fa1f9339db8e1cf7dd83cc8d3fa0dee294781948d10687db5569049b6511a0f09fde5cfa972face82c576db23e062bf0c97c699f5fefb1f240c0a6b6a51d8d32a6c4ff179c085a85760cc763c39966603c878a1c54058e87fab16742ede869d088d4df9467c31b9cb02567c80386710d5ea6ecd0713cdf875895bac75176c8c2d1439 0x1a42dd5a7f1126e5aedd050101)
(.win [7087933721424622,85608044118168876,0x242bff39bde00afc0e,133108073466,0x1a932a050388dc0a,3528446980802,0x664daf2fd800af28e,548182688759,1239411592564,0x1dd03a4037cfa04,0x39ebf45037cfa07,0x9cf354e0398cd19,0x9f0811dbd400add1e,0xe25c207832fe] 0x296f5c39b9f6b94242610f0529e98839ad3eba7ab8f2ab62869c7757c7d6b15df27d3462e940bea814dedcb7a118544f4a5d3e513a075caa474a0721da67eba5ac408cc2ef32c8dd21a03a1036fc87f3b6b85ad08b611747af6575f7945fc0fa92024d168a05e462dd6da5e2946229a5461b4ac18da5c18ba32b54225ee7d1adeb1a8b8c30d3fc590218408256cbbb8ba20c0768152758b60bf28850e91537c7132f8c237f101e8e18a5ed012378202c71c0a4418e29ff140f2e08a98cb0afd9204260c08b3b885ca300592e20c1507c0 0x2c822ad99d6aa62de2c64333bc4cbccd42a70889a6a7859a641cf90eb5536eaeed24a622e59a1a5a2ae802644cbbc354cbcc9b2484666995d89bd125912f0f712ef2f48fc221a25e69dda241e189))
(.win [0x325594d9f0432ee,0x20a0d80aef2800afc0e,0x52996a7d32800afc0e,9310313645050,0x24cc6c0270370dc0a,0x30bd8c3a8380cd12,0xb33ad4cf4f400acd3e,17782876406775,40273153101172,0x1bb4066eac364fa04,0xc14c683d4380cd19] 0x2029ee5be9a500f63f3bb337a87c05d8852c69dfa323150412e4fcd8a859908b16e07a40348f429a347dd00517c563dc82c7fd822422b3880a969a8e6f17aac263a59a1aa4a5a3435c232a4abf267f25853fecacdcef16a51a4e146f337caf8ecbbfa84637001d00c954c512145ebf6dc752b7490618d3c6d0131c642a8902d5e14547df38742f5ba330b3784449439447661b84cb57c639abb8839abb884775bce0c197d0339959e02339f6d5f033701b30ee481175f58d155715e441d4399c302c591ea428adab8b1c01f92470539a058c68eb409b9af89008a18c44943840ce143e7cc1a0a3b 0))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c290 : Covers s290 := Rapid.close s290 (.cut 238026077931
(.win [0x10522f71a21e5032ee,0x4e3aa58faad8cc400ad52e,0x12929b512a270e8200afc0e,0x110c8d7e4c7868200afc0e,0xf5061e1bacfa8358dc0a,0x324d2f564eac32c2,0x4a20244f59d58368cd12,0xe847a9f9f7a15de00acd3e,0x45ccc658b23167c00af28e,0x222fff8014f52b16e400af806,0x26a3b0e6021ef832fe] 0xb1cd4f1b50b7b790fb41b34a2bbdbd454c907cc3fbe7a638151ce11b1abc6f0183371589aa732076a7a8df2f0021619c39b793236e475efaccb5d5ccdb76b4fbff973de9abbb182fd3cafe370b6ea235db9c5c2909a0485b4e35a8222cb82eb823da11ce97d901ca2626f4153921b1b0d0fe1de77deedbc2a7cea8e08fe47e68701537e5859188f6bdebb3ae2255604eb5ef709530b54c12b3d19bd78ba7d9249ac9e95bf5afd948636af747033c0f0915798669fb02e93ae6825eba723053cdb4fde966cdfb4b67d9aedcf49b458e36b0c7d80caeb17f4fac92e565241120f5c9caf161ddddd87c49c11231c8ed3fcb67d3c89de9656ac8cf817cd6f2826041a8fdc943efb093e0820254457841036239fe20125d5ac27605e20223a58a328f00f5299502b0dd9be90c4bd0b03882c7fe829e0013d169c99e0218a138f1813f4f8162e580ce24d0986310f87afe3889dd58b7801e9fb10b62800c0c0eb921be31af6238c281140 0)
(.win [497061368705774,444931830199022,5276463641146094,0x39755126032ee,0x3ac2b3f00600aaade,0x348cd330e8200afc0e,0x12bf0fb0e8200afc0e,0x14d5a7728358dc0a,2044082270914,0xbd6d6d58368cd12,0x43e585035c03f7,0x19f4c22337c00af28e,0x217efea337c00af28e,0x1097ca17a7c00af28e,0x97bcd97a7a00afa0e,0x1850a17a7a00afa0e,0x116e11eb16e400af806,929994083152638] 0x3be2497937df2b042ad4ce11a7ea0f99223f96efdf55222a05c1bd5a07ea6ab8b505c454977be5c5dcd15f175fdcd97c91612d20ff59fda41ed6030bc6732055feae29ad165821920512ab8f2d7a57172f0bea4da1f9ab995a3666ba3b8e17d4ef6ae261e144258d372d94baf8e6f83b8a1c52b4e5e724aec5d3a6cf4dbaf891191217ab7593ffbeac2214250b077a2d0e006f6e28c34ff220dd838562f99c0f7d8005ed821a2b8a30d59a08c58209bf9c08479ae146cbe00638621bf9600573690541e488d2600cc561912160144fe00283e10c150841 0x1c7088a77869a88988a222aa5a1dd9f2141c182)) (by decide +kernel)
theorem c280 : Covers s280 := fork s280 235610168173 (by decide +kernel) c281 c290
theorem c206 : Covers s206 := fork s206 235614361453 (by decide +kernel) c207 c280
theorem c192 : Covers s192 := fork s192 235911691099 (by decide +kernel) c193 c206
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c293 : Covers s293 := Rapid.close s293 (.cut 235911690987
(.win [485685310010094,0x23cfd2f80200ad52e,0x1140ecf8f200ad52e,0x5b855534ee00afc0e,0xe7b8fc08612aa,0xc655d905bd8ccd5a] 0x14c14f4329d6fe39996b622760090db1f067e1533297b43860c0bfd7b98f7d6a1fce5179ad250de17cc762d2e51396812ad9e10baae251f6c37e59173da830a6788b274b1ad01348a44d4907c10ebfe0fa5b2ac4430c53bc0a8200d362ae7a0cc8e2058569abd99d528d6f0fcb8bd009b9670a2c88e89942320f26616b8c22d71cdfaf304bef3118cc43b8083b006ee021dc02a3883401aab76e3b6c007f8881106b8 0)
(.cut 235613903707
(.cut 235882273627
(.win [78589469689,0x670ca84350cd19,0xf93a9b4334d408,226652336803,0xc0708b0350cd13,8581000040076853,406161615497678] 0x37e5318a5ec61936b8e75630bfe215796b7bf7c13dea451d51cd38e1e706b65d583e3918be8990f37bddffa0c395d6adf74e88fd0c35b411073d83f04ab6c7e78ca261ed106545e779df68cc1eca9d2850b119c5a52db0699f4d803c69c810eddaa9ca1eb3867491cd155b7c90c5bee923920d80f3c129961fd337c4407fe5c47217c8201ce464695269fc9cc7c98acf2d0bb1785979c0fdc2eaa915e0da7de66e33a37af481d626a053195a9e58446ce517b237b262a47589b2052dcc6110647 0x9321a2e5a566252014181)
(.win [0x20a3299ad256650cf4140caf6ae,0xc1f4faba72d1d9432ee,0x315a4158e5fd37c34c552c,0x7fb9c569c4b2af3dee00ad52e,0xb8aca9fb58612f3dea00afc0e,0x1b79f42bc5090423f9,0x33888cf1c4cbe34350cd19,0x47492787424e344338d408,0x2f5c0ef442f367f9ea00adc0e,0xbefa7002a2e7323dea00adc0e,0x852d94915a854032a3,0x43b8ece7e84ca2d0350cd13,0x18447849fb9e3c2ad5,0x114cf409ba1340b4338f438,0x65af1f4fc2870829c6,0x461656254685448338f436] 0x2cc42d18a5df4a1b0727608cd8dac2976b141e2d2f8a635869c0ae2548d21da6c9f17a1c9d0cfa651d095fbde03aa76ba7696ad4dfa8dc73af9d7a525b8b8a99bd26783fbe5d7d9d30012bea37ee8509d5a92c88cdef88cb0aee35e9132d906e1d7e3ade4d99dea4166e40e25c78b5193bcfd12aa43072b9a8873ff86c315e5c3cf3b3eea7cba10d80495c46ba60f2bbb273a7980f8c66b9616485c0922265b650ca7cdf7b90428b4ea1a8de0dbca7338a73a082011363bf6bb3fb0b95f03bf279f246263c05b35cc369183817880be746faced59a4035658e499875fa47ad65eb5a7bf0de5aabac7f9b4fbee68ecdc47b991522a95e3f1b6d77b72732e02b3b39cc0b317559619d3be725b3cbc3aee747ef101e7d07367f9f767a195a5ccd93d76f35329a8076114b9bc19a39ddb2007c22e340aa02fc95dd861d7f41d202081805ae9abbcb5be09a4eb0c2cd87841ec66d7e3a3e102598a6bebcea64c0c17da018539e1422aae6b5709f20c1ec737f32a8e3741313534dc0e5e2cbc075f658378c03697409bd7e10d2306f0b8bf866fbb373a14de0088dfb13e7778a3ceeedaae5fe28c58f09f0b9faa08616553e79e702b59a90d55f860f597a93f65e28c34173f 0))
(.cut 235882273629
(.win [51339987792622,5028838749525292,0xbabf946fe00ad52e,6804831349033993,0x3bee874350cd19,0x35b2fbf4334d408,402917962403,0x1af2a160350cd13,87912602230117925,0xeb5f44334d628,496321579723230,0x7b681c9029de] 0x512b194d374615ee2b7d25adbaa34f5d4b8533c4c71f639d586cfb9cb263a0db0651996aec04ecfbb31d0f8d6736118f6abe5b5fe6b651697d46454021fe8c65c72edf1c4ef1bcedb3f1dbe1ac0c768aee09c65e51343034b205b893d86b6591ad89bbb2445e8a35a0693dbe58c3bfd32e0b9596ab96941c64c63328157bc482c63e23d2ec6b2ce1970b000af885bbc207caf029858013b2e5425718f08f473c18b004cb8038ed71bf64927f14a2d80110969464659d119c2255600c1206c0 0x1893476466c9410101)
(.win [0x67963dd03482adc,0x191b7f8c34c552c,0x1f33caf3dee00ad52e,0x51957223dee00ad52e,0x11c2fd4f9ea00afc0e,0x34d9d6f3dea00afc0e,142045094905,0x608dceb4350cd19,0x13d019b54359c086d408,2000765858467,0x145066d50350cd13,0x62ad3946f400ad62e,0x30d97af3de400ad62e] 0x3e6374eed3bd1284637cde8135b86c5a09add18df72906a2f0fcd3703024b8c9cd105766053f6073fdb502b79be861207c31dceb829f514139b4c910539ef5abfb186d404176df87bbba188f173ecc42d4022aeeb67e113af860d15eb0806120e0436e3102113882485df0991e9819e7340836ae340c171815b79e025a2b2e1084f67ca1370806cb88296cf80366bd871277c22e4860890bb04c0b38a0d01c2024b6b87065657220a6dde0c0dcdac5817ea3c54b4dc41bcae09028f0c11a98a1326d7018d7f8d423cc500816f8c1708bc 0x150826ef7bdeba6aaf1f3c90741b18c5d37ba91d9c21084610842307c20f3841f094210749f07c01c204)))) (by decide +kernel)
theorem c191 : Covers s191 := fork s191 235878144877 (by decide +kernel) c192 c293
theorem c179 : Covers s179 := fork s179 235609709421 (by decide +kernel) c180 c191
theorem c65 : Covers s65 := fork s65 235882330973 (by decide +kernel) c66 c179
theorem c1 : Covers s1 := fork s1 237791205099 (by decide +kernel) c2 c65
def s303 := a s302 235609709421
def s312 := b s302 235609709421
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c303 : Covers s303 := Rapid.close s303 (.cut 235911691117
(.cut 235878136685
(.win [0xc6480fedb0140ca4dfe,41504122909438,0x158992178200acd1e,0xd84bd0cba00acd1e,8704778805051894,0x6d7823c08602f5,0x2b3d7c32eba6cfc06,0xa5642d42e4cd01,23686558433,0x7d334942e4dd01,0x10f622378ba64dd0a,0x3f9dc9b2c22fe] 0xe061428582abedbd3cf9122d46d2080650161afd64a6752f2743896a7a241a947f0121918201cd0f0b174c4930fe13bd91cd64068ed841cd0f0aa943ff5f34f9a9ca2792edfa137c0c654459dee058af0bd04a3c2cac7fda6d8c345a8d031e496a98f1ca3cc373bda79a1df76653cc16d486d15cc7ec33dfdf324e2136d7fdbfcefb7fbc7b119c5e088f411bb3dce4bdd1fa6b83168fa82f0b603da263b7ea9afff523fbef500c94c1436ca0cbc24c8cc0820b044e1fc93fac6063c30439b08a1306c3 0x48c4d63ae3963b52124b63764901e102)
(.cut 237761845997
(.win [0x6460512684dfe,5980552368770558,0x18d264c408601f6,6558573658869,0x3b214acf333c04fc06,2806506336993,0x95090540300cd01,4276739121913,0x11f8d81f8300cd09,0x5ae0531484dbe,0x6cfc7db804dbe] 0x6680bb650379691c10ff71f98f24e269672d3fd16770e3051d297df5d028312893ef3c6e84c8d7f113e454c06478f18afba9f74eed78d559c7af6af98be2cd3dfef819a14efdbe09322ca2f575204a7707ce70c59b9c57f9ec2818858cb35bc74b51afb05ab33a63fcc1d48b8835f8fe113ccfcb9cdd1753005baa678a89143ac04ca2e6a6fb2191fc5c2402e3b39b5dd462ddb6af3cc0c4f692596084aded05864f1c615f516f6f183e7309a41fa0822f09bb6f10084a5c92ca0c004467ffc69230009749c953f2d80b1ec60b04d672d3ce7965e01308d63d4bca03494b0ca1708c4 0x3ac64b22d2a765226e26b1d71cb1c5ca124b637649024103)
(.cut 235614361437
(.win [0x10cb67eed7600acd1e,93291660028805622,0x365c94037fbd9cfc06,0xdb08364318cd01,3872460907253,4558240621305,3366003166643,0xb14af8a43104d3c,85812960177817943,0x1133990269bd8cf2a7,0xf0d00c4d33,0x2a87aa430cb283,0x5c4ffb430cb2a3] 0x27d5cf82a905c1e26138310d5a285922b775d3663e4bb46a321b9dac1c2e9281623032f523899d1ae25fada55203f55b4810de30caa5fb7b16358967f1038f5fee8b9e120aa523474230ff1e6bf6bae0beb46e73334ac7aa8177be5be56c22c0465c921a66822c4ebe626fe2294021e125dec23d85c4803ddf5a8585c4cc6bd01001ee0c06698237d378afc61596dc4b7915ece3f8d2ae6bf24aae0aba1af3317f7622b46c1832008c05d2132b5bdb1278d98a6084db85ff11b5865d63f73bddea7f0c027f0c45455e412817e086a52b34a1608bf 0)
(.win [0xc1de29db256540ca4dfe,0x1b04084eed7600acd1e,0x8407b5408601f6,92563965477621,0x51a3342297fbd9cfc06,0x69c09c324318cd01,0x6ef9d452dc32fe,0x854b5e0022f9,0x444e502c0318cd09,0x35c31c4ecd9bd904db3,0x1d476bd743104d3c,0x248de2a7f7ec00af2ae] 0x40135f9532ca1e190780b520f5ebc72f0de2fefcc22e78a114a22a72856e2696a49468921caac558222f78761488bfa58335dea577a789dc202053db2492d7503fb9f3d3d7c9dc796193df2fe7bbd3c2d6f12cd9bdf813f02e689eb4bc2a1e23f06c09f22830cba4a6377b01ef6a94bd4ca7b1b6239466f93fab689446a7b1b33047f97df574e6c6ea10c0d977337e26f77ab6366d5af7849f3a7af3c29edb7791e5fc30e807f4811ea21e7c11c537c386c92f142741fc308fef7305f36fc301c457186fbfcc035f9930019d92c41cc5ef241f378ca0239177870d097e0015e095c0a2f4d3c07c7b7c10267770070cebc90e708f940d5fbc6153d7f0c979c7c602843cf8125e71e08c1b0b43 0xc8640abe5ea828081))))
(.win [0x238f4b238d4fc06,0x238f78238d032fc] 0xf4cf484ca817be79040b17ba7cbe3b8214be2c3e3b3095c4d30ca5e262f888c3eadf95bf2b7e08093b42680c090396 0)) (by decide +kernel)
def s313 := a s312 237761844973
def s324 := b s312 237761844973
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c313 : Covers s313 := Rapid.close s313 (.cut 235878136685
(.cut 235613903725
(.win [0x232cea103b000acd1e,0x2342e73848e00afc0e,0x35bfbb848e00afc0e,0xc595d2148e00afc0e,747415331163454,971991836282174,0x51f87db884d3e,1803365909498,791918162657,0x67244dc02fcdd01,0x8b82dba82fcdd0a,329605624111870,0x1000d589030403f7,0x87d91b402fccd01,426232251384,528062402268158] 0x33212b70c9dceb7bea32600bf59b276fc12c8555f64898c3b349d416227358a34447a02f60f2ea08109f935b66eb8387856d8c2d4af6442f8a388a70d0f49bee22a22b26a83ced277ce9e3c4a93ad94e3a55b2749de5ca55b754baf2203ba20de282b64f3802d223bb8c139ad809c5b5dd4f94523c103462cf2bff30894c06e2311712c619943eb0eaff0157bf05eb3dc0267fe90e300cf156f00648ee043d7c304bafc507874d7293308096ff34197af2da5fc86bf31059c23040e4b304a1507ba 0x3edcb6795f81c081)
(.cut 235614361325
(.win [0x60edbfcfe00acd1e,0x20d97534ee00afc0e,0x10830862ee00afc0e,0x29679740860d12] 0x95ee3d9aa4039cef16710bcd9bc6d35de1aed99f419c05211ef96712a93c1fa148596ae9b0c8e9ae994b9da0b83459ff4c37c58478a0c30455e28f4c10f9fc184b1ee8f5cc1eb2850608a0c71bfb20acf93453086fe094ed70e50ceab5a623f00d8600c1005a5 0)
(.cut 235614361453
(.win [0x186e116b16400afc0e,0xa920b1c032cdd01,0x51d8ef4032cdd0a,880474126557950,478214097914,0xec50f4032cd40a,0x47690f40320f007,2848016567611,0x9d36ea0330b2cb,197132553523] 0x1959307c103c7f9af4bd8712291f983a595905a2ce5cbf43c1aa465f42f14f64f62b40ad14ee4996b6d08772cc737e516368c65d2fa25bf2a1264e44a0e7c13721486e2ba3ec515890a7fa21c5ac85c183138af0f672578c001c96629165357c3d331bd4abb501bc4058a279e151e3cf8801d4176fda39e8c40cb1c02133e6289fc0025417ecc150828 0)
(.win [0x13c8fdb16400afc0e,0x5690516b16400afc0e,469826548449,0x266af31c032cdd01,0x12b700f4032cdd0a,0xd2fc95b8c22fe,1665202129914,0x567c6f4032cd40a,0x1147d0f40345c086f007,0xa0a55000d3b,0x36f16e316000af28e] 0x2d4815579b332a257bc35be826f7a2f974ad516870fcba97dba1783f2eb6fb08e6a5b1f0d0c0f38580436cfe2f543ad78b8988542fcd48e3bc68941513cfb56dea1a168e97eadecc344215e8d4103259f05b2ac8ab3a159d90f1082e406600417439938a2eae474f783719f84435326af75a6e6322d47dbcfdda2c5f8c0b30d33c27370e7cee46a1675ed00c9dac4ad1dc000fd518b07cfc002566f0208ec5ee46d5e483906b0c17082f 0))))
(.cut 235614361453
(.win [0x15a8e103b000acd1e,0x42cafb849000acd1e,0x562373848e00afc0e,0x99847b848e00afc0e,0x1186e92148e00afc0e,0x1551210c8e00afc0e,699105539018046,0x73b57c204d3e,577689669356862,0x7e5dd5568a00add0e,0x4107bb848a00add0e,521371201834366,97191641746814,615543909911934] 0x3659474b1abdc7991e0a8b0c6aa5f55516c07944782b32f9ffa398fdb5783a67254c70b108f8a972920d0c5f065424028e5b268aeef51ece682fb57c47a268b78f1305a7b474ad8d015eab0ddfb33a4b4a7babd1aeb2b6105c72afba6fa23bb147a110607b12f194fbc4b396e00597f1eb4fca857e5530b061191015955a13280c60042780014028c34fd5817e01311a4d0208d0b04c2b02083240418f842aca8581204098452a990af82125390a102040fd8102d9409890008161e08ae0a003d0103b2aa04d67060419214c1306c5 0x4348ec926aeb9c972b8ec6ddb018102)
(.win [0x46ffff3848e00afc0e,0xf08d0a148e00afc0e,0x4fd652148e00afc0e,0x1b5f9590c8e00afc0e,81524856737086,0xc0d81db884d3e,825766980373822,0x75dc8d568a00add0e,0x248aad5568a00add0e,0x8b103b848a00add0e,0xc42cd2148a00add0e,902469520763,0x1a7a71e0300b2cb,0x75455e308800af28e,0x16e19a10c8800af28e,0x286b8d0c8800af28e] 0x1da6f51c5c191d5efa9a3f3ecfc1a396ac4b260b47bb9ae3ab2e277dadaa556e833db62471dfb9c64cac1c6680f7822f5783fc1060f60c8eb62abb7a6b394a56e13bf0e237b83dae33ed819ba0c0e02360a2968d7776b31be3bdea500accdbd883d0c4f9c9e1e9449ce85433bbee16b14189e0ad981e0d7ae9c5d3dc49bbaeb776ac2dcfc0a1379bc997d8b95a5e90a4b369272ce33c60c34fe2c2f39e6db20004b375a039f18d0684fc58661240936b9304f694183a35e544c83d2ab0e440ee128bd34402a9ca3c8d78260ca50068a502f19ce01992e1cc150743 0x38b476493575c9752b8ec6ddb016102))) (by decide +kernel)
def s325 := a s324 235878144877
def s346 := b s324 235878144877
def s326 := a s325 235610168173
def s341 := b s325 235610168173
def s327 := a s326 235614361453
def s332 := b s326 235614361453
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c327 : Covers s327 := Rapid.close s327 (.cut 235878136685
(.win [0x1d2916b16a00afc0e,92080920603938108,50332959738,0xd0f9120320dc0a,42096509592574,58763510775,0xed4b120328fa07,226514439475,0x4a351c0320dd01,91574532842238,30200570593] 0x1fd4a684028a1e1047f0840608731a095bc7f06ee922ebfb5869f93a71e9c59323904355c74103c7bcadf6e6ab9044830975a6e9e03fbc616c7bc918609d62eb76505904a303373bb852c0f971c125ced0883881f3f9f36fc708c9e7c63f9cce38436fd4338e70c1106a4 0)
(.cut 235613903725
(.win [0x312776ade43484d3c,0x150d1ca6c4b4e00ab2ce,0xdabbfe29cee00ab2ce,0x16bc3c2d8e0344dc0a,9132388123639,0x6c7aefa40340fa07,0x3af3e4d13e805fe,0x5b8926d13e40dfe,313113013669171,555213850414387,0x623bb6e422f5,0x9cc1e24f8c344dc05,0xc80c3cb043484d1c,8005394171169790] 0x5b60afc13a3815dbcb2bb6f0715d057e76f2a2862f672e74c774ed67e35c9b3973039886030d5708288c0b0a68d6f9fa87e4d08f500218516faa690cf753b263d9c3e013bc70fb47c8b226ba8e31bb97a9001eb14426096724a0c53b593a23451939e8c3f3814f442bf97871a042b84fc30afe5e1e8923233800353517c78edc5f8421fddf700e266338b2d266f0009e8df38dc9c3c104f3f78637270f106e4e1e3899ca8e71a18c62fd001247c7215c278e05e87f540cdfef51c62b7c002eeef840534573011afedfab42b84fa83cb21e6827787df267bd58e08818c0c914256b8a080ef7780fcfa600c1d0bb8 0x7bd590a6ae6982e081)
(.win [0x1eb1bfa43484d3c,0x53fadc4b4e00ab2ce,0x6c843528344dc0a,57236416111614,0xff89d28340fa07,403783094371838,319258137726462,353456901427,681310948659,91744379637,0x2bb55d2c344dc05,86456142842] 0x4b488ca9535404a26664348c495269472c0df276c58dad4970f2fe993f8a2a67c8e32c72b85b6a8b0509a3d7e8d4ffe35ce198280d8c14de835e1381f5c32e6fc3b17afae4cf5f5c99fc459ad3fcab2e42d45ebeb875edcd3f0d5cadd59f8e537e04c5fa8a8da3e8cfef1c0946edc6cbc845ae5017b8a080e7563fbd22edf5c4b9cd07a11b5103e409738e4c8e78c13072e 0))) (by decide +kernel)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c332 : Covers s332 := Rapid.close s332 (.cut 235878136685
(.win [0x2c5a0fdb16c00acd1e,0xbee0fdb16a00afc0e,0x1ea1916b16a00afc0e,3942647071738,0x8dfaab120320dc0a,0xcf3c95b8023fe,1937811702775,0x2cd393120328fa07,9051214405174782,0x2c0a8833e805fe,9150335815028,0x48e90708033832cc,6922280907489,0x27804b1c0320dd01] 0x1069a65302f9cb0c1d497eabea44a02723c1c7f04eb493ad5ca0bfb6d1bc83c98306ac4183c7306f0fdc172b34e077239c3af8cfa47a7cb58195db86ada99dc256ab3b84ad4dddf70bd14838cb3afa208ddb16b7cd77bc4f2502c5db79c8e19ec56ec496529320b722bef555c0dddc83208581f6730b03ecdf1916edfe4ff70e677211408d1c84e490763bf789e5f155a00ff2bef28a0efae0ebe375a28310eb5aa17882ccde2016309c68c8e0fa75153e00341ba64122e70c170934 0)
(.cut 235911691117
(.cut 235643255661
(.win [0x1a076937a800acd1e,0x56474e9e8600afc0e,7951620904596204,14886374772,0x19fcaf167e00af28e,52718220001] 0x68979eaf358ba7f934fd67402102a1e1dcd0346bb59e43e52a98af47ad98b28c9b2cc2960048ec92ab9ad3430267e6d7ef6ad63f59c11e5980d4be81842a0a6ed0943f55433276a8acc9f4281368e7734e1c0f033b08cb21da80692aa3b0ac925cbea6a9a94ee739dec017691e190bd668be7a2d2c417603170858fdf0bcb04038401c00ffb042f4c3080f04a0f0535 0)
(.cut 237795399387
(.win [0x32b34c657600acd1e,0xaf4d5ad32c00afc0e,0x9f1b8cd32c00afc0e,0x76ed50d2c00afc0e,0x9ee9e7c38032ec,0x905b1943784d3c,0x465a078374dc0a,0x701853986400af28e,126068204281,265665393377,0x6d2c724364cd01,89295047897854] 0x111105b63d9d64c16a4db6bf332d85a33e517e3ff4dffc55068878f16b1b97dd46bbf26caab8d4801765a01786c6fd8cf57450445575327d7306c1ab9e077d9f1ac47b24612d2326636ae51438f348b777c84fda1419a1343cd24c651c731c68b8007bc424d61849b340bb3d18ade5084fa010fb436ac609365049b8024780229c503de00d6f0092f80126c5315e283c218706127c4407086f5b22f1c20452bca1349c29256003ff040810c5910601697140d9fcb8515302def844a3c1185e10c1206c3 0x14891b75db699418101)
(.win [0x25510baef2c00afc0e,0x4ac2ef243784d3c,0x11d9437b78a00ab2ce,0x394dc42d8374dc0a,463492088823,0x1df318a8370fa07,7048449705379326,2033932832116,0x9db3348370fa04,152333198069,0x126e0ba6c374dc05,2916028265185,77170916943252737,0x4d6cfc364cd09,0x19c679dbc38032cc,0x645063f8370f204,986395424853502] 0x30f13e6f04ee177535e50ac1a353dabf9a774ca1842c83f5aa37db467d2447b1692cd0babfc0054a3993e7a41697b3b7a9225a5627f5f3c4e6027397c0dbf19a4d694a394451809313b6fc2cabbfcbe3980bdf4f4c954d5c1dbfb753211cc844b5f7d253785b9ef506d9c1e0b41b87f7d9b846ef8ffdcb3f93dfb9fc9e99326bd213f8063b86af769418dfef7337f035d673ea20a63f622987212180d035122cb38eba2e084e677baaf989e99c2eb5eab3a27dcfb14f99bfe22208bbcd615d10ec49a21329d18626eae884c83ce0076c8c15083f 0)))
(.win [0x8bcd329cee00ab2ce,0x13802ce80344dc0a,0xa4d9d13e805fe,1397851426164,76367945961372164,77642867445,841754358517,0x6f039c883484d3c,0x3e0bee78344dc05,86432535025038028] 0x61643443cb33ad20c5019fa6402ee12c0db1a4ed89eeba3b1b27dd4c8c0cbbc6241fa1ed81a5262ebb415cd08d63342d8634380b2305eed69ded54520a63b791fb633d6b08dba45245f2a053651460f6b01d654a3159fe126e08c016aef87a539087a54c9f6c8c8f9178f33dea52a67c44a88348c41da165e7b7ee99278ef878a6c74da3c6b7549c49a3d2da5db5cc6316c791ab0b6180dbe200dbe080dbe11b3261068a367cc140834 0))) (by decide +kernel)
theorem c326 : Covers s326 := fork s326 235614361453 (by decide +kernel) c327 c332
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c341 : Covers s341 := Rapid.close s341 (.cut 237761845101
(.cut 235911691117
(.win [0xa8ecb0d16c00acd1e,0x33dd1d6b16a00afc0e,0x1c86e56b16a00afc0e,0x1fbfeae316a00afc0e,0xc54108033832ec,0x538e71c03304d3c,221523477498,0xe6a6b12032cdc0a,528630405669886,0x4da516c716400afa0e,0xb1215316400afa0e,0x26c1b1c03304d1c,3612995505459,0x2bef080324b283,63755006689,0x5a1651c0320cd01,0xb9c81d6032fe] 0x14c3bd4657ab638295db4e8a5b18ceccc091aac4fc11b1c4b2646dcf224a303f8c98839ccba8f7c2c8850a0a1ade3445eca65ddbbafa2a259ed496c3c871ca3e69ce23ba6e7274188004b5b184e51601f2471003cd5252a0bc26a15e0d040882e29b993bdb382d09b39844890f103380885b8f498f5b40cd4270419e6086e4c10c158a5b7b1861a7f8f23376084a6794afcb0efb841b4f4cb7d6201746b02048b18b16ff1065b7181a95f020b4858b419f14672600498c12e779c77eb04e5c600fadc0086bd6618b6c5be650c1507c0 0x34c82dae9ae16fcaa7a5f820082)
(.win [0x1151bdb16a00afc0e,0x5a63db16a00afc0e,0x98215316a00afc0e,0xe96c716400afa0e,33576471859,7143389660204300] 0x6c1bd630f6566ddaa828542d81e6e0f4c18ee4d54178db89c02e9df7604355bf789444dbc78417eaa6d17200bd8c4d31d3c7ac2b4eda5e0107e481551a96631f8a7cb863e7d6b3b00091e2c0522034000e66015182508f92f006b820352c122c0c1843197b141a040680c1ec003d08304150ee64505b4033e618c0f0530 0))
(.win [0x3189334f400afc0e,0x483c18314dc0a,0x39be38320328c,0x90a2d832ec086b204] 0x42f879b3d98390521a6391e84f8ac7431dcedc2bb765b0bb9cce616185eb0ae34d32b8c14a6b9626aeed7b9cf4bfb9256c3cfac16f94d508945410d411ec02140214104420440044221403550214922c20ec822c1025664c620c0d0428 0)) (by decide +kernel)
theorem c325 : Covers s325 := fork s325 235610168173 (by decide +kernel) c326 c341
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c346 : Covers s346 := Rapid.close s346 (.win [0xcd03ea03a00acd1e,0x1188d0a03a00acd1e,0x2e5d1f83054086cc09,0x2a7fce8305c086d408] 0x349b45087e2a3b19a68092f3cd7f4079d70a2ae18eb220a70a50f4d20fbf9b9e315b83efe6e7bdc9878b077b86fa3230f589a683bac8021087119ea21c800758121c801d6810758f05a0c15b8c00e10059c 0) (by decide +kernel)
theorem c324 : Covers s324 := fork s324 235878144877 (by decide +kernel) c325 c346
theorem c312 : Covers s312 := fork s312 237761844973 (by decide +kernel) c313 c324
theorem c302 : Covers s302 := fork s302 235609709421 (by decide +kernel) c303 c312
theorem c0 : Covers base := fork base 235911691115 (by decide +kernel) c1 c302
end Terminal9


theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1.H1 := by
  intro k
  fin_cases k
  · intro _ _ w h hm _ hcap
    exact WeightTools.twelve Terminal8.graph
      (fun i j => (((#[3840,3232,3168,2704,1352,774,660,330,177,105,23,15] : Array ℕ)[i.val]?).getD 0).testBit j.val = true)
      (by decide +kernel) (Terminal8.weighted Terminal8.c0)
      w (fun i => (h i).1) hm (fun I hi => (hcap I hi).1)
  · intro _ _ w h hm _ hcap
    exact WeightTools.twelve Terminal9.graph
      (fun i j => (((#[3840,3712,3392,3264,2848,1232,556,298,149,83,47,31] : Array ℕ)[i.val]?).getD 0).testBit j.val = true)
      (by decide +kernel) (Terminal9.weighted Terminal9.c0)
      w (fun i => (h i).1) hm (fun I hi => (hcap I hi).1)
