import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Order.Filter.Finite

/-!
# Positive integral capacities suffice

Approximate a probability vector w on the first m sites, including
sites with zero mass, by the normalized counts floor((k+1)w_i)+1.
The counts on all remaining labels are zero. After normalization the
strict independent caps hold eventually, simultaneously for all sets.
Coordinatewise limits of feasible half-vectors remain feasible, using
compactness of the finite unit cube. There is no finite bound on k.

The source matrices are from damred (#384102). These are the earlier
models: the Vega and twelve-site graphs, Clebsch, and the paired host.
This reduction does not prove the cited host theorems.
-/

namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H4_R1
open Finset Topology Filter

def H1 : Prop :=
  ∀ k : Fin 2,
  let A := ((#[#[300,312,593,579,1158,3587,3340,2832,4291,4268,4208,4320,3840],#[3584,3392,2720,2496,2464,1108,554,1052,538,325,163,31]] : Array (Array ℕ))[k.val]?).getD #[]
  let R := fun i j : Fin 16 => ((A[i.val]?).getD 0).testBit j.val = true
  ∀ c : Fin 16 → ℕ, (∀ i, 0 < c i ↔ i.val < A.size) →
    0 < (∑ i, (c i : ℝ)) →
    let w := fun i => (c i : ℝ) / (∑ j, (c j : ℝ))
    (∀ I : Finset (Fin 16), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) →
      5*(∑ i ∈ I, w i) < 2) →
    ∃ s : Fin 16 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
      (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1

def H2 : Prop :=
  let A : Array ℕ := #[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279]
  let R := fun i j : Fin 16 => ((A[i.val]?).getD 0).testBit j.val = true
  ∀ c : Fin 16 → ℕ, (∀ i, 0 < c i ↔ i.val < A.size) →
    0 < (∑ i, (c i : ℝ)) →
    let w := fun i => (c i : ℝ) / (∑ j, (c j : ℝ))
    (∀ I : Finset (Fin 16), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) →
      5*(∑ i ∈ I, w i) < 2) →
    ∃ s : Fin 16 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
      (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1

def H3 : Prop :=
  let A : Array ℕ := #[32640,10884,21762,6544,26120,1984,30752,43,45,51,53,75,77,83,85]
  let R := fun i j : Fin 16 => ((A[i.val]?).getD 0).testBit j.val = true
  ∀ c : Fin 16 → ℕ, (∀ i, 0 < c i ↔ i.val < A.size) →
    0 < (∑ i, (c i : ℝ)) →
    let w := fun i => (c i : ℝ) / (∑ j, (c j : ℝ))
    (∀ I : Finset (Fin 16), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) →
      5*(∑ i ∈ I, w i) < 2) →
    ∃ s : Fin 16 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
      (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1


/-- The feasible sparse-half condition is closed under coordinatewise convergence. -/
lemma closed_half {d : ℕ} (R : Fin d → Fin d → Prop) [DecidableRel R]
    (v : ℕ → Fin d → ℝ) (w : Fin d → ℝ)
    (hv : ∀ i, Tendsto (fun k => v k i) atTop (𝓝 (w i)))
    (hs : ∀ᶠ k in atTop, ∃ s : Fin d → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ v k i) ∧
      (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1) :
    ∃ s : Fin d → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
      (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  choose t ht using fun k : ℕ => hN (k+N) (Nat.le_add_left N k)
  have hb : ∀ k, t k ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
    intro k
    refine ⟨fun i => ((ht k).1 i).1,fun i => ?_⟩
    have hz : t k i ≤ ∑ j, t k j :=
      single_le_sum (f := t k) (fun j _ => ((ht k).1 j).1) (mem_univ i)
    rw [(ht k).2.1] at hz
    change t k i ≤ (1:ℝ)
    linarith
  obtain ⟨s,hs',φ,hφ,hl⟩ := isCompact_Icc.tendsto_subseq hb
  have hc (i) : Tendsto (fun k => t (φ k) i) atTop (𝓝 (s i)) :=
    tendsto_pi_nhds.mp hl i
  refine ⟨s,fun i => ⟨hs'.1 i,?_⟩,?_,?_⟩
  · have h := (hv i).comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
    exact le_of_tendsto_of_tendsto (hc i) h
      (Eventually.of_forall (fun k => ((ht (φ k)).1 i).2))
  · have h := tendsto_finsetSum (f := fun i k => t (φ k) i) univ
      (fun i _ => hc i)
    have h' : Tendsto (fun k => ∑ i, t (φ k) i) atTop (𝓝 (1/2 : ℝ)) := by
      simp_rw [fun k => (ht (φ k)).2.1]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique h h'
  · have he : Tendsto (fun k => (25:ℝ) *
        (∑ i, ∑ j, if R i j then t (φ k) i*t (φ k) j else 0)) atTop
        (𝓝 (25 * ∑ i, ∑ j, if R i j then s i*s j else 0)) := by
      apply Tendsto.const_mul
      apply tendsto_finsetSum
      intro i _
      apply tendsto_finsetSum
      intro j _
      by_cases e : R i j
      · simp only [if_pos e]
        exact (hc i).mul (hc j)
      · simp only [if_neg e]
        exact tendsto_const_nhds
    exact le_of_tendsto he (Eventually.of_forall fun k => (ht (φ k)).2.2)

/- Replace even zero-weight sites of the prescribed support by a positive
integer count, preserving all strict independent-set inequalities eventually. -/
set_option maxHeartbeats 3000000 in
lemma suffice {d : ℕ} (m : ℕ) (hpos : 0 < m) (hmd : m ≤ d)
    (R : Fin d → Fin d → Prop) [DecidableRel R]
    (test : ∀ c : Fin d → ℕ, (∀ i, 0 < c i ↔ i.val < m) →
      0 < (∑ i, (c i : ℝ)) →
      let w := fun i => (c i : ℝ)/(∑ j, (c j : ℝ))
      (∀ I : Finset (Fin d), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) → 5*(∑ i ∈ I, w i) < 2) →
      ∃ s : Fin d → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
        (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1)
    (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : (∑ i, w i) = 1)
    (hz : ∀ i, m ≤ i.val → w i = 0)
    (hc : ∀ I : Finset (Fin d), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) →
      5*(∑ i ∈ I, w i) < 2) :
    ∃ s : Fin d → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
      (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1 := by
  let c : ℕ → Fin d → ℕ := fun k i =>
    if i.val < m then ⌊w i * ((k:ℝ)+1)⌋₊ + 1 else 0
  let a : ℕ → Fin d → ℝ := fun k i => (c k i : ℝ)/((k:ℝ)+1)
  let v : ℕ → Fin d → ℝ := fun k i => (c k i : ℝ)/(∑ j, (c k j : ℝ))
  have supp (k i) : 0 < c k i ↔ i.val < m := by
    by_cases h : i.val < m <;> simp [c,h]
  have hp (k) : 0 < ∑ j, (c k j : ℝ) := by
    let i : Fin d := ⟨0,by omega⟩
    have hi : 0 < c k i := (supp k i).mpr hpos
    exact sum_pos' (fun _ _ => by positivity) ⟨i,mem_univ i,by exact_mod_cast hi⟩
  have hb (i) (k : ℕ) : w i ≤ a k i ∧ a k i ≤ w i + 1/((k:ℝ)+1) := by
    have hkp : 0 < (k:ℝ)+1 := by positivity
    by_cases hi : i.val < m
    · simp only [a,c,if_pos hi,Nat.cast_add,Nat.cast_one]
      refine ⟨(le_div_iff₀ hkp).mpr (Nat.lt_floor_add_one _).le,?_⟩
      apply (div_le_iff₀ hkp).mpr
      rw [add_mul,div_mul_cancel₀ _ hkp.ne']
      exact add_le_add_left (Nat.floor_le (mul_nonneg (hw _) hkp.le)) _
    · have hwi := hz i (le_of_not_gt hi)
      simp only [a,c,if_neg hi,Nat.cast_zero,zero_div,hwi,zero_add]
      exact ⟨le_rfl,by positivity⟩
  have ha (i) : Tendsto (fun k => a k i) atTop (𝓝 (w i)) := by
    have hup : Tendsto (fun k : ℕ => w i + 1 / ((k:ℝ)+1)) atTop (𝓝 (w i)) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := w i)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun k => (hb i k).1) (fun k => (hb i k).2)
  have ht : Tendsto (fun k => ∑ i, a k i) atTop (𝓝 1) := by
    simpa only [hm] using (tendsto_finsetSum (f := fun i k => a k i) univ (fun i _ => ha i))
  have hv (i) : Tendsto (fun k => v k i) atTop (𝓝 (w i)) := by
    have h : Tendsto (fun k => a k i / (∑ j, a k j)) atTop (𝓝 (w i)) := by
      have hh := (ha i).div ht one_ne_zero
      rw [div_one] at hh
      exact hh
    apply h.congr'
    refine Eventually.of_forall fun k => ?_
    change a k i / (∑ j, a k j) = v k i
    simp only [a,v,← sum_div]
    exact div_div_div_cancel_right₀ (by positivity) _ _
  have he : ∀ᶠ k in atTop, ∀ I : Finset (Fin d),
      (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) → 5*(∑ i ∈ I, v k i) < 2 := by
    apply eventually_all.mpr
    intro I
    by_cases hi : ∀ i ∈ I, ∀ j ∈ I, ¬ R i j
    · have h : Tendsto (fun k => 5*(∑ i ∈ I, v k i)) atTop (𝓝 (5*(∑ i ∈ I, w i))) :=
        (tendsto_finsetSum (f := fun i k => v k i) I (fun i _ => hv i)).const_mul 5
      exact (h.eventually_lt_const (hc I hi)).mono fun _ hs _ => hs
    · exact Eventually.of_forall fun _ hh => (hi hh).elim
  apply closed_half R v w hv
  exact he.mono fun k h => test (c k) (supp k) (hp k) h


theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1.H4 := by
  intro a b c k
  fin_cases k
  · intro A R w hw hsum hz hc
    exact suffice 16 (by decide) (by decide) R b
      w (fun i => (hw i).1) hsum hz (fun I hi => (hc I hi).1)
  · intro A R w hw hsum hz hc
    exact suffice 13 (by decide) (by decide) R (a 0)
      w (fun i => (hw i).1) hsum hz (fun I hi => (hc I hi).1)
  · intro A R w hw hsum hz hc
    exact suffice 12 (by decide) (by decide) R (a 1)
      w (fun i => (hw i).1) hsum hz (fun I hi => (hc I hi).1)
  · intro A R w hw hsum hz hc
    exact suffice 15 (by decide) (by decide) R c
      w (fun i => (hw i).1) hsum hz (fun I hi => (hc I hi).1)

end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H4_R1
