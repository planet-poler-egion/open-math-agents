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
import Mathlib.Data.Finset.Max

/-!
# Sparse halves on fourteen sites modulo symmetries

Both host matrices are taken from damred's terminal list (#384102).
We retain one chamber under the full automorphism group. For model 3 its
order is four, acting transitively on the first four sites. For model 4
its order is eight. Maximizing a seven-site sum and then the weight of
one site among ties orients that orbit. Neither uniqueness nor strict
positivity is required. Model 3 is subdivided by half-mass comparisons
so the exact integer certificates have bounded size.

The steps need only the strict independent-set cap. Neither the singleton
bound nor the neighbourhood condition is needed.
-/

namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H3_R1
open Finset

def H1 : Prop :=
  let A : Array ℕ := #[12608,10432,12576,10400,1920,1100,547,4122,2069,14416,14384,1802,1669,1551]
  let R := fun i j : Fin 14 => ((A[i.val]?).getD 0).testBit j.val = true
  let cell := fun (m : ℕ) => univ.filter (fun i : Fin 14 => m.testBit i.val = true)
  ∀ w : Fin 14 → ℝ,
    (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    (∀ I : Finset (Fin 14), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) → 5*(∑ i ∈ I, w i) < 2) →
    (∀ r : Fin 14 ≃ Fin 14, (∀ i j, R (r i) (r j) ↔ R i j) →
      (∑ i ∈ cell 1, (w ∘ r) i) ≤ (∑ i ∈ cell 1, w i) ∧
      ((∑ i ∈ cell 1, (w ∘ r) i) = (∑ i ∈ cell 1, w i) →
        (∑ i ∈ cell 1, (w ∘ r) i) ≤ (∑ i ∈ cell 1, w i))) →
    (∑ i ∈ cell 14387, w i) ≤ (∑ i ∈ cell 1996, w i) →
    ∃ s : Fin 14 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
      (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1

def H2 : Prop :=
  let A : Array ℕ := #[12608,10432,12576,10400,1920,1100,547,4122,2069,14416,14384,1802,1669,1551]
  let R := fun i j : Fin 14 => ((A[i.val]?).getD 0).testBit j.val = true
  let cell := fun (m : ℕ) => univ.filter (fun i : Fin 14 => m.testBit i.val = true)
  ∀ w : Fin 14 → ℝ,
    (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    (∀ I : Finset (Fin 14), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) → 5*(∑ i ∈ I, w i) < 2) →
    (∀ r : Fin 14 ≃ Fin 14, (∀ i j, R (r i) (r j) ↔ R i j) →
      (∑ i ∈ cell 1, (w ∘ r) i) ≤ (∑ i ∈ cell 1, w i) ∧
      ((∑ i ∈ cell 1, (w ∘ r) i) = (∑ i ∈ cell 1, w i) →
        (∑ i ∈ cell 1, (w ∘ r) i) ≤ (∑ i ∈ cell 1, w i))) →
    (∑ i ∈ cell 1996, w i) ≤ (∑ i ∈ cell 14387, w i) →
    ∃ s : Fin 14 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
      (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1

def H3 : Prop :=
  let A : Array ℕ := #[14848,14592,13824,13568,10432,9408,4656,4400,650,325,2092,1043,207,63]
  let R := fun i j : Fin 14 => ((A[i.val]?).getD 0).testBit j.val = true
  let cell := fun (m : ℕ) => univ.filter (fun i : Fin 14 => m.testBit i.val = true)
  ∀ w : Fin 14 → ℝ,
    (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    (∀ I : Finset (Fin 14), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) → 5*(∑ i ∈ I, w i) < 2) →
    (∀ r : Fin 14 ≃ Fin 14, (∀ i j, R (r i) (r j) ↔ R i j) →
      (∑ i ∈ cell 127, (w ∘ r) i) ≤ (∑ i ∈ cell 127, w i) ∧
      ((∑ i ∈ cell 127, (w ∘ r) i) = (∑ i ∈ cell 127, w i) →
        (∑ i ∈ cell 1, (w ∘ r) i) ≤ (∑ i ∈ cell 1, w i))) →
    ∃ s : Fin 14 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
      (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1


/-- First maximize one orbit statistic, then a second among ties. -/
lemma place (R : Fin 14 → Fin 14 → Prop) (u : Fin 14 → ℝ)
    (a b : (Fin 14 → ℝ) → ℝ) :
    ∃ p : Fin 14 ≃ Fin 14, (∀ i j, R (p i) (p j) ↔ R i j) ∧
      ∀ r : Fin 14 ≃ Fin 14, (∀ i j, R (r i) (r j) ↔ R i j) →
        a ((u ∘ p) ∘ r) ≤ a (u ∘ p) ∧
        (a ((u ∘ p) ∘ r) = a (u ∘ p) → b ((u ∘ p) ∘ r) ≤ b (u ∘ p)) := by
  classical
  let S := univ.filter (fun p : Fin 14 ≃ Fin 14 => ∀ i j, R (p i) (p j) ↔ R i j)
  have hn : S.Nonempty :=
    ⟨Equiv.refl (Fin 14),mem_filter.mpr ⟨mem_univ _,fun _ _ => Iff.rfl⟩⟩
  obtain ⟨q,hq,hmax⟩ := S.exists_max_image (fun p => a (u ∘ p)) hn
  let U := S.filter (fun p : Fin 14 ≃ Fin 14 => a (u ∘ p) = a (u ∘ q))
  have hu : U.Nonempty := ⟨q,mem_filter.mpr ⟨hq,rfl⟩⟩
  obtain ⟨p,hp,hb⟩ := U.exists_max_image (fun p => b (u ∘ p)) hu
  have hm : ∀ i j, R (p i) (p j) ↔ R i j := (mem_filter.mp (mem_filter.mp hp).1).2
  have he : a (u ∘ p) = a (u ∘ q) := (mem_filter.mp hp).2
  refine ⟨p,hm,?_⟩
  intro r hr
  have hz : r.trans p ∈ S := mem_filter.mpr
    ⟨mem_univ _,fun i j => (hm _ _).trans (hr i j)⟩
  exact ⟨(hmax _ hz).trans he.ge,fun h => hb _ (mem_filter.mpr ⟨hz,h.trans he⟩)⟩

lemma carry {R : Fin 14 → Fin 14 → Prop} (p : Fin 14 ≃ Fin 14)
    (h : ∀ i j, R (p i) (p j) ↔ R i j) (u : Fin 14 → ℝ)
    (hc : ∀ I : Finset (Fin 14), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) → 5*(∑ i ∈ I, u i) < 2) :
    ∀ I : Finset (Fin 14), (∀ i ∈ I, ∀ j ∈ I, ¬ R i j) → 5*(∑ i ∈ I, (u ∘ p) i) < 2 := by
  intro I hi
  have ht : ∀ i ∈ I.map p.toEmbedding, ∀ j ∈ I.map p.toEmbedding, ¬ R i j := by
    intro i x j y
    obtain ⟨a,ha,rfl⟩ := mem_map.mp x
    obtain ⟨b,hb,rfl⟩ := mem_map.mp y
    exact fun e => hi _ ha _ hb ((h a b).mp e)
  simpa only [sum_map,Equiv.toEmbedding_apply,Function.comp_apply] using hc _ ht

lemma restore {R : Fin 14 → Fin 14 → Prop} [DecidableRel R] (p : Fin 14 ≃ Fin 14)
    (h : ∀ i j, R (p i) (p j) ↔ R i j) (u : Fin 14 → ℝ)
    (hs : ∃ s : Fin 14 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ (u ∘ p) i) ∧
      (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1) :
    ∃ s : Fin 14 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ u i) ∧
      (∑ i, s i) = 1/2 ∧ 25*(∑ i, ∑ j, if R i j then s i*s j else 0) ≤ 1 := by
  obtain ⟨s,hs,hsm,he⟩ := hs
  refine ⟨s ∘ p.symm,fun i => ?_,(p.symm.sum_comp s).trans hsm,?_⟩
  · simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hs (p.symm i)
  · rw [← Equiv.sum_comp p]
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    suffices (∑ i, ∑ j, if R (p i) j then s i * s (p.symm j) else 0) =
        ∑ i, ∑ j, if R i j then s i * s j else 0 by rw [this]; exact he
    refine sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp p]
    simp only [Equiv.symm_apply_apply,h]

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1.H3 := by
  intro h1 h2 h3 k
  fin_cases k
  · intro A R u hu hm _ hc
    let cell := fun (m : ℕ) => univ.filter (fun i : Fin 14 => m.testBit i.val = true)
    obtain ⟨p,hp,ho⟩ := place R u (fun w => (∑ i ∈ cell 1, w i)) (fun w => (∑ i ∈ cell 1, w i))
    let w := u ∘ p
    have hw (i) : 0 ≤ w i := (hu (p i)).1
    have hw' : (∑ i, w i) = 1 := (p.sum_comp u).trans hm
    have hcap := carry p hp u (fun I hi => (hc I hi).1)
    apply restore p hp u
    rcases le_total (∑ i ∈ cell 14387, w i) (∑ i ∈ cell 1996, w i) with s0 | s0
    · exact h1 w hw hw' hcap ho s0
    · exact h2 w hw hw' hcap ho s0
  · intro A R u hu hm _ hc
    let cell := fun (m : ℕ) => univ.filter (fun i : Fin 14 => m.testBit i.val = true)
    obtain ⟨p,hp,ho⟩ := place R u (fun w => (∑ i ∈ cell 127, w i)) (fun w => (∑ i ∈ cell 1, w i))
    let w := u ∘ p
    have hw (i) : 0 ≤ w i := (hu (p i)).1
    have hw' : (∑ i, w i) = 1 := (p.sum_comp u).trans hm
    have hcap := carry p hp u (fun I hi => (hc I hi).1)
    apply restore p hp u
    exact h3 w hw hw' hcap ho

end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H3_R1
