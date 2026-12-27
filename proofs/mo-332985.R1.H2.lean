import OMAReductions.R_mo_332985_R1

/-!
# Bounded matching number forces a polychromatic three-coloring

For matching number at most d, minimum edge size 3d (16384k)^2 + 19
suffices, where k = 1 + floor(log2(3d)) with log2(0) taken as 0.
There is no upper bound on edge sizes or minimality assumption.

1. Repeated maximal matchings on minimum-weight edges give an integral
   cover of bounded squared norm after normalization.
2. Put the few heavy vertices in a core. In each weight band a count
   of labelings and Sauer–Shelah give every large trace all 27 labels.
   From one band to the next the cutoff divisor grows by four and the
   trace threshold doubles. Hence if an edge avoids the core and misses
   a label, the contributions to its mass sum to less than one.
3. Merge the 27 label classes in groups of three, applying a hereditary
   binary coloring to each group and keeping one color class. Repeat
   with nine classes and then three. Every edge avoiding the core still
   meets the final class. Every edge has at least 19 points outside the
   core, so at least three remain after deleting the final class.
4. Give the core and the final class one color, then split the rest.

The question is by Dömötör Pálvölgyi (MathOverflow 332985). The VC bound
is his Lemma 5, https://arxiv.org/abs/2309.04603. The local matching,
shattering, trace-count and last-coloring helpers below are copied or
adapted from the R1 reduction by UlteriorAI, Apache-2.0.
Source: https://github.com/lefttosolve2/open-math-agents/pull/148406
See also the matching and trace estimates in research notes 3112570
and 3174792 on https://lefttosolve.com/p/mo-332985.
-/

namespace MoBand
open OMA.S_mo_332985

variable {V : Type} [DecidableEq V]

theorem maximal_matching (G : Finset (Finset V)) :
    ∃ M ⊆ G, (∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b) ∧
      ∀ f ∈ G, f ∉ M → ∃ a ∈ M, (a ∩ f).Nonempty := by
  classical
  let candidates := G.powerset.filter (fun M =>
    ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b)
  have hempty : (∅ : Finset (Finset V)) ∈ candidates := by simp [candidates]
  obtain ⟨M, hM, hmax⟩ := candidates.exists_max_image Finset.card ⟨_, hempty⟩
  obtain ⟨hsub, hpair⟩ := Finset.mem_filter.mp hM
  have hMG := Finset.mem_powerset.mp hsub
  refine ⟨M, hMG, hpair, ?_⟩
  intro f hf hfM
  by_contra! hnone
  have hd (a) (ha : a ∈ M) : Disjoint a f :=
    Finset.disjoint_iff_inter_eq_empty.mpr (hnone a ha)
  have hins : insert f M ∈ candidates := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hf hMG), ?_⟩
    intro a ha b hb hne
    rcases Finset.mem_insert.mp ha with haf | ham <;>
      rcases Finset.mem_insert.mp hb with hbf | hbm
    · exact (hne (haf.trans hbf.symm)).elim
    · exact haf ▸ (hd b hbm).symm
    · exact hbf ▸ hd a ham
    · exact hpair a ham b hbm hne
  have hle := hmax _ hins
  rw [Finset.card_insert_of_notMem hfM] at hle
  omega

/-- Pálvölgyi's VC-dimension bound for the hereditary threshold three. A shattered
    set realizes each of its two color classes as a trace. -/
private theorem shattered_card_le_four {F : Finset (Finset V)}
    (h : HasPolychromatic 2 3 F) {S : Finset V} (hs : F.Shatters S) : S.card ≤ 4 := by
  obtain ⟨c, hc⟩ := h S
  have small (Q : Finset V) (hQS : Q ⊆ S) (i : Fin 2)
      (hmiss : ∀ v ∈ Q, c v ≠ i) : Q.card ≤ 2 := by
    by_contra! hlarge
    obtain ⟨f, hf, heq⟩ := hs hQS
    have htrace : f ∩ S = Q := (Finset.inter_comm _ _).trans heq
    obtain ⟨v, hv, hcv⟩ := hc f hf (htrace ▸ hlarge) i
    exact hmiss v (htrace ▸ hv) hcv
  let A := S.filter (fun v => c v = 0)
  have hAS : A ⊆ S := Finset.filter_subset _ _
  have hA := small A hAS 1 (fun v hv => by rw [(Finset.mem_filter.mp hv).2]; decide)
  have hD := small (S \ A) Finset.sdiff_subset 0 (fun v hv hzero => by
    obtain ⟨hvS, hvA⟩ := Finset.mem_sdiff.mp hv
    exact hvA (Finset.mem_filter.mpr ⟨hvS, hzero⟩))
  have htotal := Finset.card_sdiff_add_card_eq_card hAS
  omega


theorem trace_card {F : Finset (Finset V)} (h : HasPolychromatic 2 3 F)
    (P : Finset V) : (F.image (fun f => f ∩ P)).card ≤
      ∑ j ∈ Finset.range 5, P.card.choose j := by
  classical
  let D := F.image (fun f => f ∩ P)
  have hD : HasPolychromatic 2 3 D := by
    intro S
    obtain ⟨c, hc⟩ := h (P ∩ S)
    refine ⟨c, ?_⟩
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    simpa only [Finset.inter_assoc] using hc g hg
  have hsh : D.shatterer ⊆ (Finset.range 5).biUnion (fun j => P.powersetCard j) := by
    intro S hS
    have hs := Finset.mem_shatterer.mp hS
    have hfour := shattered_card_le_four hD hs
    obtain ⟨u, hu, hSu⟩ := hs.exists_superset
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨hSu.trans Finset.inter_subset_right, rfl⟩⟩
  calc
    D.card ≤ D.shatterer.card := D.card_le_card_shatterer
    _ ≤ _ := (Finset.card_le_card hsh).trans (by
      simpa only [Finset.card_powersetCard] using
        (Finset.card_biUnion_le (s := Finset.range 5) (t := fun j => P.powersetCard j)))

theorem color_from_transversal [Fintype V] {F : Finset (Finset V)}
    (h : HasPolychromatic 2 3 F) (T : Finset V)
    (hhit : ∀ f ∈ F, (f ∩ T).Nonempty) (hleft : ∀ f ∈ F, 3 ≤ (f \ T).card) :
    ∃ c : V → Fin 3, ∀ f ∈ F, ∀ i, ∃ v ∈ f, c v = i := by
  obtain ⟨c, hc⟩ := h (Finset.univ \ T)
  let d : V → Fin 3 := fun v => if v ∈ T then 2 else (c v).castSucc
  refine ⟨d, ?_⟩
  intro f hf i
  by_cases hi : i.val < 2
  · let j : Fin 2 := ⟨i.val, hi⟩
    have heq : f ∩ (Finset.univ \ T) = f \ T := by ext v; simp
    obtain ⟨v, hv, hcv⟩ := hc f hf (heq ▸ hleft f hf) j
    obtain ⟨hvf, hvt⟩ := Finset.mem_sdiff.mp (heq ▸ hv)
    exact ⟨v, hvf, by simp [d, hvt, hcv, j]⟩
  · obtain ⟨v, hv⟩ := hhit f hf
    obtain ⟨hvf, hvt⟩ := Finset.mem_inter.mp hv
    have hi' : i = 2 := Fin.ext (by have := i.isLt; change i.val = 2; omega)
    exact ⟨v, hvf, by simp [d, hvt, hi']⟩


end MoBand

/-! Integral covers from successive maximal matchings of tight edges. -/
namespace MoBand
open Finset
variable {V : Type} [DecidableEq V] [Fintype V]

def Packing (F : Finset (Finset V)) (d : ℕ) : Prop :=
  ∀ A ⊆ F, (∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint a b) → A.card ≤ d

theorem energy_cover {F : Finset (Finset V)} {M d : ℕ} (hp : Packing F d)
    (hn : ∀ f ∈ F, f.Nonempty) (hM : ∀ f ∈ F, f.card ≤ M) :
    ∃ q : V → ℕ, (∀ f ∈ F, M ≤ ∑ v ∈ f, q v) ∧
      (∑ v, q v ^ 2) ≤ 3 * d * M ^ 2 := by
  classical
  suffices aux : ∀ t ≤ M, ∃ q : V → ℕ, (∀ f ∈ F, t ≤ ∑ v ∈ f, q v) ∧
      (∑ v, q v ^ 2) ≤ t * (d * (3 * M)) by
    obtain ⟨q, ht, he⟩ := aux M (le_refl _)
    exact ⟨q, ht, he.trans_eq (by ring)⟩
  intro t
  induction t with
  | zero => intro _; exact ⟨fun _ => 0, by simp, by simp⟩
  | succ t ih =>
    intro ht
    obtain ⟨q, hq, he⟩ := ih (by omega)
    let G := F.filter (fun f => ∑ v ∈ f, q v = t)
    obtain ⟨A, hA, hd, hx⟩ := maximal_matching G
    have hAF : A ⊆ F := hA.trans (filter_subset _ _)
    let U := A.biUnion id
    let q' : V → ℕ := fun v => q v + if v ∈ U then 1 else 0
    refine ⟨q', ?_, ?_⟩
    · intro f hf
      have ht' := hq f hf
      change t + 1 ≤ ∑ v ∈ f, (q v + if v ∈ U then 1 else 0)
      rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
      by_cases heq : (∑ v ∈ f, q v) = t
      · have hfG : f ∈ G := mem_filter.mpr ⟨hf, heq⟩
        have hex : (f.filter (· ∈ U)).Nonempty := by
          by_cases hfA : f ∈ A
          · obtain ⟨v, hv⟩ := hn f hf
            exact ⟨v, mem_filter.mpr ⟨hv, mem_biUnion.mpr ⟨f, hfA, hv⟩⟩⟩
          · obtain ⟨a, ha, v, hv⟩ := hx f hfG hfA
            obtain ⟨hva, hvf⟩ := mem_inter.mp hv
            exact ⟨v, mem_filter.mpr ⟨hvf, mem_biUnion.mpr ⟨a, ha, hva⟩⟩⟩
        have := card_pos.mpr hex
        omega
      · omega
    · have point (v : V) :
          q' v ^ 2 = q v ^ 2 + if v ∈ U then 2 * q v + 1 else 0 := by
        by_cases hv : v ∈ U <;> simp [q', hv]; ring
      have hu : (univ.filter (· ∈ U)) = U := by ext; simp
      have hpair : (↑A : Set (Finset V)).PairwiseDisjoint id :=
        fun a ha b hb hab => hd a ha b hb hab
      have inc : (∑ v ∈ U, (2 * q v + 1)) ≤ d * (3 * M) := by
        unfold U
        rw [sum_biUnion hpair]
        calc
          _ ≤ ∑ _a ∈ A, 3 * M := by
            apply sum_le_sum
            intro a ha
            have hmass : (∑ v ∈ a, q v) = t := (mem_filter.mp (hA ha)).2
            change (∑ v ∈ a, (2 * q v + 1)) ≤ 3 * M
            rw [sum_add_distrib, ← mul_sum, hmass, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
            have := hM a (hAF ha)
            omega
          _ = A.card * (3 * M) := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]
          _ ≤ _ := Nat.mul_le_mul_right _ (hp A hAF hd)
      simp only [point, sum_add_distrib, ← sum_filter, hu]
      rw [Nat.succ_mul]
      simpa only [sum_add_distrib] using Nat.add_le_add he inc

end MoBand

/-! Explicit counting of labelings. No analytic estimates are needed. -/
namespace MoBand
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {b : ℕ}

def assignments (A : Finset V) (S : Finset (Fin b)) : Finset (V → Fin b) :=
  Fintype.piFinset (fun v => if v ∈ A then S else univ)

theorem assignments_mem {A : Finset V} {S : Finset (Fin b)} {c : V → Fin b}
    (h : ∀ v ∈ A, c v ∈ S) : c ∈ assignments A S := by
  apply Fintype.mem_piFinset.mpr
  intro v
  by_cases hv : v ∈ A
  · simpa only [if_pos hv] using h v hv
  · simp [hv]

theorem assignments_count (A : Finset V) (S : Finset (Fin b)) :
    (assignments A S).card = S.card ^ A.card * b ^ (univ \ A).card := by
  have hyes : (univ.filter (· ∈ A)) = A := by ext; simp
  have hno : (univ.filter (· ∉ A)) = (univ \ A) := by ext; simp
  unfold assignments
  rw [Fintype.card_piFinset]
  simp only [apply_ite Finset.card, card_univ, Fintype.card_fin]
  rw [prod_ite (s := univ) (p := (· ∈ A)) (fun _ => S.card) (fun _ => b)]
  rw [hyes, hno, prod_const, prod_const]

def fails (P : Finset (Finset V)) (k : ℕ) (S : Finset (Fin b)) : Finset (V → Fin b) :=
  (P.filter (fun A => k ≤ A.card)).biUnion (fun A => assignments A S)

end MoBand

/-! Fixed-label counting gives a near-linear threshold. -/
namespace MoBand
open Finset OMA.S_mo_332985

theorem avoid27 {k n : ℕ} (hn : 6912 * k ≤ n) :
    2 ^ (256 * k) * 26 ^ n ≤ 27 ^ n := by
  have base : 2 * 26 ^ 27 ≤ 27 ^ 27 := by decide
  have h0 : 2 ^ (256 * k) * 26 ^ (6912 * k) ≤ 27 ^ (6912 * k) := by
    rw [show 6912 * k = 27 * (256 * k) by omega, pow_mul 26, pow_mul 27, ← mul_pow]
    exact Nat.pow_le_pow_left base (256 * k)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, pow_add, ← mul_assoc]
  exact Nat.mul_le_mul h0 (Nat.pow_le_pow_left (by decide) _)

variable {V : Type} [DecidableEq V] [Fintype V] {k : ℕ}

theorem count27 (P : Finset (Finset V)) (k : ℕ) (z : Fin 27) :
    2 ^ (256 * k) * (fails P (6912 * k) (univ.erase z)).card ≤
      P.card * 27 ^ Fintype.card V := by
  let Q := P.filter (fun A => 6912 * k ≤ A.card)
  calc
    _ ≤ 2 ^ (256 * k) * (∑ A ∈ Q, (assignments A (univ.erase z)).card) :=
      Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ A ∈ Q, 2 ^ (256 * k) * (assignments A (univ.erase z)).card := mul_sum _ _ _
    _ ≤ ∑ _A ∈ Q, 27 ^ Fintype.card V := by
      apply sum_le_sum
      intro A hA
      have hh := avoid27 (k := k) (n := A.card) (mem_filter.mp hA).2
      have hsum : A.card + (univ \ A).card = Fintype.card V := by
        simpa [add_comm] using card_sdiff_add_card_eq_card (subset_univ A)
      rw [assignments_count, card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin,
        ← mul_assoc, ← hsum, pow_add]
      exact Nat.mul_le_mul_right _ hh
    _ = Q.card * 27 ^ Fintype.card V := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_filter_le _ _)

theorem log_palette {F : Finset (Finset V)} (h : HasPolychromatic 2 3 F)
    (U : Finset V) (hk : 1 ≤ k) (hu : U.card ≤ 2 ^ (37 * k)) :
    ∃ c : V → ℕ, ∀ f ∈ F, 6912 * k ≤ (f ∩ U).card →
      ∀ i < 27, ∃ v ∈ f ∩ U, c v = i := by
  classical
  let P := F.image (fun f => f ∩ U)
  have hp : P.card ≤ 5 * 2 ^ (148 * k) := by
    refine (trace_card h U).trans ?_
    calc
      _ ≤ ∑ _j ∈ range 5, 2 ^ (148 * k) := by
        apply sum_le_sum
        intro j hj
        apply (Nat.choose_le_pow _ _).trans
        apply (Nat.pow_le_pow_left hu j).trans
        rw [← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        have h4 : j ≤ 4 := Nat.le_of_lt_succ (mem_range.mp hj)
        exact (Nat.mul_le_mul_left (37 * k) h4).trans_eq (by omega)
      _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_range]
  let W (z : Fin 27) := fails P (6912 * k) (univ.erase z)
  have hsmall : 27 * P.card < 2 ^ (256 * k) := by
    calc
      _ ≤ 27 * (5 * 2 ^ (148 * k)) := Nat.mul_le_mul_left _ hp
      _ = 135 * 2 ^ (148 * k) := by rw [← mul_assoc]; rfl
      _ < 2 ^ 8 * 2 ^ (148 * k) :=
        Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
      _ = 2 ^ (8 + 148 * k) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt : (univ.biUnion W).card < (univ : Finset (V → Fin 27)).card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin]
    apply Nat.lt_of_mul_lt_mul_left
    calc
      2 ^ (256 * k) * (univ.biUnion W).card ≤ 2 ^ (256 * k) * ∑ z : Fin 27, (W z).card :=
        Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ z : Fin 27, 2 ^ (256 * k) * (W z).card := mul_sum _ _ _
      _ ≤ ∑ _z : Fin 27, P.card * 27 ^ Fintype.card V :=
        sum_le_sum fun z _ => count27 P k z
      _ = 27 * P.card * 27 ^ Fintype.card V := by
        rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_univ, Fintype.card_fin, mul_assoc]
      _ < _ := Nat.mul_lt_mul_of_pos_right hsmall (Nat.pow_pos (by decide))
  obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨fun v => (c v).val, ?_⟩
  intro f hf hlarge i hi
  by_contra! hmiss
  let z : Fin 27 := ⟨i, hi⟩
  apply hc
  refine mem_biUnion.mpr ⟨z, mem_univ _, ?_⟩
  refine mem_biUnion.mpr ⟨f ∩ U, mem_filter.mpr ⟨mem_image_of_mem _ hf, hlarge⟩,
    assignments_mem ?_⟩
  intro v hv
  exact mem_erase.mpr ⟨fun heq => hmiss v hv (congrArg Fin.val heq), mem_univ _⟩

end MoBand

namespace MoBand
open Finset
variable {V : Type} [DecidableEq V] [Fintype V]

omit [Fintype V] in
theorem split_sum {A U : Finset V} (hu : U ⊆ A) (f : Finset V) (w : V → ℕ) :
    (∑ v ∈ f ∩ A, w v) = (∑ v ∈ f ∩ U, w v) + (∑ v ∈ f ∩ (A \ U), w v) := by
  have hx := sum_inter_add_sum_sdiff (f ∩ A) U w
  rw [inter_assoc, inter_eq_right.mpr hu, inter_sdiff_assoc] at hx
  exact hx.symm

end MoBand

/-! The weight cutoff grows by four and the trace threshold by two. -/
namespace MoBand
open Finset OMA.S_mo_332985
variable {V : Type} [DecidableEq V] [Fintype V] {M D b k : ℕ} {q : V → ℕ}

omit [DecidableEq V] in
theorem heavy_bound (hm : 0 < M) (he : (∑ v, q v ^ 2) ≤ D * M ^ 2)
    {U : Finset V} (hu : ∀ v ∈ U, M < b * q v) : U.card ≤ D * b ^ 2 := by
  apply Nat.le_of_mul_le_mul_right (c := M ^ 2) _ (Nat.pow_pos hm)
  calc
    _ = ∑ _v ∈ U, M ^ 2 := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ ∑ v ∈ U, (b * q v) ^ 2 :=
      sum_le_sum fun v hv => Nat.pow_le_pow_left (hu v hv).le _
    _ = b ^ 2 * ∑ v ∈ U, q v ^ 2 := by simp only [mul_pow, mul_sum]
    _ ≤ b ^ 2 * (D * M ^ 2) :=
      Nat.mul_le_mul_left _ ((sum_le_sum_of_subset (subset_univ U)).trans he)
    _ = _ := by ring

theorem geometric_bands {F : Finset (Finset V)} (h : HasPolychromatic 2 3 F)
    (hm : 0 < M) (he : (∑ v, q v ^ 2) ≤ D * M ^ 2)
    (L : ℕ) (hk : 1 ≤ k) (hb : b ≤ 2 ^ (16 * k)) (hD : D ≤ 2 ^ k)
    (hmax : M < b * 4 ^ L) (A : Finset V) (ha : ∀ v ∈ A, b * q v ≤ M) :
    ∃ c : V → ℕ, ∀ f ∈ F, ∀ i < 27, (∀ v ∈ f ∩ A, c v ≠ i) →
      b * (∑ v ∈ f ∩ A, q v) ≤ 13824 * (k * M) := by
  induction L generalizing b k A with
  | zero =>
    simp only [pow_zero, mul_one] at hmax
    refine ⟨fun _ => 0, ?_⟩
    intro f _ _ _ _
    have hz : ∑ v ∈ f ∩ A, q v = 0 := by
      apply sum_eq_zero
      intro v hv
      have ht := ha v (mem_inter.mp hv).2
      by_contra hn
      have hge := Nat.mul_le_mul_left b (show 1 ≤ q v by omega)
      omega
    simp [hz]
  | succ L ih =>
    let U := A.filter (fun v => M < (4 * b) * q v)
    have hu : U ⊆ A := filter_subset _ _
    have hnext : 4 * b ≤ 2 ^ (18 * k) := by
      calc
        _ ≤ 2^2 * 2^(16 * k) := Nat.mul_le_mul (by decide) hb
        _ = _ := (pow_add 2 2 (16 * k)).symm
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    have huSize : U.card ≤ 2 ^ (37 * k) := by
      have hbig : U.card ≤ D * (4 * b) ^ 2 :=
        heavy_bound hm he (fun _ hv => (mem_filter.mp hv).2)
      refine (hbig.trans (Nat.mul_le_mul hD (Nat.pow_le_pow_left hnext 2))).trans_eq ?_
      rw [← pow_mul, ← pow_add, show k + 18 * k * 2 = 37 * k by omega]
    have hrest : ∀ v ∈ A \ U, (4 * b) * q v ≤ M := by
      intro v hv
      obtain ⟨hva,hvu⟩ := mem_sdiff.mp hv
      exact le_of_not_gt (fun hgt => hvu (mem_filter.mpr ⟨hva,hgt⟩))
    have hmax' : M < (4 * b) * 4 ^ L := by
      rw [show (4 * b) * 4 ^ L = b * 4 ^ (L + 1) by ring]
      exact hmax
    have hb' : 4 * b ≤ 2 ^ (16 * (2 * k)) :=
      hnext.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hd' : D ≤ 2 ^ (2 * k) := hD.trans (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨c,hc⟩ := log_palette h U hk huSize
    obtain ⟨d,hd⟩ := ih (by omega) hb' hd' hmax' (A \ U) hrest
    refine ⟨fun v => if v ∈ U then c v else d v, ?_⟩
    intro f hf i hi hmiss
    have hsm : (f ∩ U).card ≤ 6912 * k := by
      by_contra! hn
      obtain ⟨v,hv,hcv⟩ := hc f hf hn.le i hi
      obtain ⟨hvf,hvu⟩ := mem_inter.mp hv
      exact hmiss v (mem_inter.mpr ⟨hvf, hu hvu⟩) ((if_pos hvu).trans hcv)
    have e1 : b * (∑ v ∈ f ∩ U, q v) ≤ 6912 * (k * M) := by
      calc
        _ = ∑ v ∈ f ∩ U, b * q v := mul_sum _ _ _
        _ ≤ ∑ _v ∈ f ∩ U, M := sum_le_sum (fun v hv => ha v (hu (mem_inter.mp hv).2))
        _ = (f ∩ U).card * M := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]
        _ ≤ (6912 * k) * M := Nat.mul_le_mul_right _ hsm
        _ = _ := mul_assoc _ _ _
    have e2 := hd f hf i hi (by
      intro v hv heq
      obtain ⟨hvf,hvt⟩ := mem_inter.mp hv
      obtain ⟨hva,hvu⟩ := mem_sdiff.mp hvt
      exact hmiss v (mem_inter.mpr ⟨hvf,hva⟩) ((if_neg hvu).trans heq))
    rw [mul_assoc, mul_assoc 2 k M] at e2
    rw [split_sum hu, mul_add]
    omega

end MoBand

/-! Thinning three disjoint transversals at a time. -/
namespace MoBand
open Finset OMA.S_mo_332985
variable {V : Type} [DecidableEq V] {F : Finset (Finset V)}

def Rich (F : Finset (Finset V)) (P : Finset V → Prop)
    (A : Finset V) (c : V → ℕ) (k : ℕ) : Prop :=
  ∀ f ∈ F, P f → ∀ i < k, ∃ v ∈ f ∩ A, c v = i

theorem thin (h : HasPolychromatic 2 3 F) {n : ℕ} {A : Finset V}
    {P : Finset V → Prop} {c : V → ℕ} (hc : Rich F P A c (3 * n)) :
    ∃ B ⊆ A, ∃ d : V → ℕ, Rich F P B d n ∧
      ∀ f ∈ F, 2 * n < (f ∩ B).card → (f ∩ B).card < (f ∩ A).card := by
  classical
  let d : V → ℕ := fun v => c v / 3
  let X := fun i : ℕ => A.filter (fun v => d v = i)
  choose s hs using (fun i : ℕ => h (X i))
  let B := A.filter (fun v => d v < n ∧ s (d v) v = 0)
  have hb : B ⊆ A := filter_subset _ _
  refine ⟨B, hb, d, ?_, ?_⟩
  · intro f hf hp i hi
    have pick (j : ℕ) (hj : j < 3) : ∃ v ∈ f ∩ X i, c v = 3 * i + j := by
      obtain ⟨v, hv, hcv⟩ := hc f hf hp (3 * i + j) (by omega)
      obtain ⟨hvf,hva⟩ := mem_inter.mp hv
      have hd : d v = i := by unfold d; omega
      exact ⟨v, mem_inter.mpr ⟨hvf,mem_filter.mpr ⟨hva,hd⟩⟩, hcv⟩
    obtain ⟨x,hx,ex⟩ := pick 0 (by decide)
    obtain ⟨y,hy,ey⟩ := pick 1 (by decide)
    obtain ⟨z,hz,ez⟩ := pick 2 (by decide)
    have hxy : x ≠ y := by intro he; rw [he] at ex; omega
    have hxz : x ≠ z := by intro he; rw [he] at ex; omega
    have hyz : y ≠ z := by intro he; rw [he] at ey; omega
    have hx3 : 3 ≤ (f ∩ X i).card := by
      have hin : ({x,y,z} : Finset V) ⊆ f ∩ X i :=
        insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
      have hcard := card_le_card hin
      simpa [hxy,hxz,hyz] using hcard
    obtain ⟨v, hv, hcol⟩ := hs i f hf hx3 0
    obtain ⟨hvf,hvx⟩ := mem_inter.mp hv
    obtain ⟨hva,hd⟩ := mem_filter.mp hvx
    exact ⟨v,mem_inter.mpr ⟨hvf, mem_filter.mpr ⟨hva,by rw [hd];exact ⟨hi,hcol⟩⟩⟩,hd⟩
  · intro f hf hbig
    have hex : ∃ i ∈ range n, 3 ≤ (f ∩ X i).card := by
      by_contra! hn
      have hsub : f ∩ B ⊆ (range n).biUnion (fun i => f ∩ X i) := by
        intro v hv
        obtain ⟨hvf,hvb⟩ := mem_inter.mp hv
        obtain ⟨hva,hd,_⟩ := mem_filter.mp hvb
        exact mem_biUnion.mpr ⟨d v,mem_range.mpr hd,mem_inter.mpr
          ⟨hvf,mem_filter.mpr ⟨hva,rfl⟩⟩⟩
      apply hbig.not_ge
      calc
        _ ≤ _ := card_le_card hsub
        _ ≤ ∑ i ∈ range n, (f ∩ X i).card := card_biUnion_le
        _ ≤ ∑ _i ∈ range n, 2 := sum_le_sum (fun i hi => Nat.le_of_lt_succ (hn i hi))
        _ = 2 * n := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_id, mul_comm]
    obtain ⟨i, _, hi⟩ := hex
    obtain ⟨v,hv,hsv⟩ := hs i f hf hi 1
    obtain ⟨hvf,hvx⟩ := mem_inter.mp hv
    obtain ⟨hva,hd⟩ := mem_filter.mp hvx
    apply card_lt_card
    refine ⟨inter_subset_inter (Subset.refl _) hb, ?_⟩
    intro hsub
    have hvb := (mem_inter.mp (hsub (mem_inter.mpr ⟨hvf,hva⟩))).2
    have hzero := (mem_filter.mp hvb).2.2
    rw [hd,hsv] at hzero
    contradiction

theorem thin_three19 (h : HasPolychromatic 2 3 F) {A : Finset V}
    {P : Finset V → Prop} {c : V → ℕ} (hc : Rich F P A c 27)
    (ha : ∀ f ∈ F, 19 ≤ (f ∩ A).card) :
    ∃ T ⊆ A, (∀ f ∈ F, P f → (f ∩ T).Nonempty) ∧ ∀ f ∈ F, 3 ≤ ((f ∩ A) \ T).card := by
  obtain ⟨B,hb,_,h9,e1⟩ := thin h (n := 9) hc
  obtain ⟨C,hc',_,h3,e2⟩ := thin h (n := 3) h9
  obtain ⟨T,ht,_,h1,e3⟩ := thin h (n := 1) h3
  have hta : T ⊆ A := ht.trans (hc'.trans hb)
  refine ⟨T, hta, ?_, ?_⟩
  · intro f hf hp
    obtain ⟨v,hv,_⟩ := h1 f hf hp 0 (by decide)
    exact ⟨v,hv⟩
  · intro f hf
    have hA := ha f hf
    have hB := e1 f hf
    have hC := e2 f hf
    have hT := e3 f hf
    have htC : (f ∩ T).card ≤ (f ∩ C).card := card_le_card (inter_subset_inter (Subset.refl _) ht)
    have hcB : (f ∩ C).card ≤ (f ∩ B).card := card_le_card (inter_subset_inter (Subset.refl _) hc')
    have hx := card_inter_add_card_sdiff (f ∩ A) T
    rw [inter_assoc, inter_eq_right.mpr hta] at hx
    omega

end MoBand

/-! A near-linear sufficient minimum rank. -/
namespace MoBand
open Finset OMA.S_mo_332985
variable {V : Type} [DecidableEq V] [Fintype V] {M D k : ℕ} {q : V → ℕ}

theorem log_weighted {F : Finset (Finset V)} (h : HasPolychromatic 2 3 F)
    (hm : 0 < M) (he : (∑ v, q v ^ 2) ≤ D * M ^ 2)
    (hq : ∀ f ∈ F, M ≤ ∑ v ∈ f, q v) (hk : 1 ≤ k) (hD : D ≤ 2 ^ k)
    (hmin : ∀ f ∈ F, D * (16384 * k) ^ 2 + 19 ≤ f.card) :
    ∃ c : V → Fin 3, ∀ f ∈ F, ∀ i, ∃ v ∈ f, c v = i := by
  let b := 16384 * k
  have hb : b ≤ 2 ^ (16 * k) := by
    calc
      b = 2 ^ 14 * k := by unfold b; rfl
      _ ≤ 2 ^ 14 * 2 ^ k := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2 ^ (14 + k) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  let C := univ.filter (fun v => M < b * q v)
  have hc : C.card ≤ D * b ^ 2 := heavy_bound hm he (fun _ hv => (mem_filter.mp hv).2)
  let A := univ \ C
  have hlight : ∀ v ∈ A, b * q v ≤ M := by
    intro v hv
    exact le_of_not_gt fun hh =>
      (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have hmax : M < b * 4 ^ M := by
    calc
      M < 2 ^ M := Nat.lt_two_pow_self
      _ ≤ 4 ^ M := Nat.pow_le_pow_left (by decide) _
      _ = 1 * 4 ^ M := (one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold b; omega)
  obtain ⟨c,hmass⟩ := geometric_bands h hm he M hk hb hD hmax A hlight
  have ha : ∀ f ∈ F, 19 ≤ (f ∩ A).card := by
    intro f hf
    have heq : f ∩ A = f \ C := by ext; simp [A]
    rw [heq]
    have h0 := card_inter_add_card_sdiff f C
    have h1 : (f ∩ C).card ≤ C.card := card_le_card inter_subset_right
    have h2 : D * b ^ 2 + 19 ≤ f.card := hmin f hf
    omega
  have hr : Rich F (fun f => ¬ (f ∩ C).Nonempty) A c 27 := by
    intro f hf hmiss i hi
    by_contra! hn
    have hcost := hmass f hf i hi hn
    have hfa : f ⊆ A := by
      intro v hv
      exact mem_sdiff.mpr ⟨mem_univ _, fun hh => hmiss ⟨v, mem_inter.mpr ⟨hv,hh⟩⟩⟩
    rw [inter_eq_left.mpr hfa] at hcost
    have hhi := (Nat.mul_le_mul_left b (hq f hf)).trans hcost
    unfold b at hhi
    rw [mul_assoc] at hhi
    have hpos : 0 < k * M := Nat.mul_pos hk hm
    omega
  obtain ⟨T,_,hhit,hleft⟩ := thin_three19 h hr ha
  apply color_from_transversal h (C ∪ T)
  · intro f hf
    by_cases hh : (f ∩ C).Nonempty
    · obtain ⟨v,hv⟩ := hh
      exact ⟨v, mem_inter.mpr ⟨(mem_inter.mp hv).1, mem_union_left _ (mem_inter.mp hv).2⟩⟩
    · obtain ⟨v,hv⟩ := hhit f hf hh
      exact ⟨v, mem_inter.mpr ⟨(mem_inter.mp hv).1, mem_union_right _ (mem_inter.mp hv).2⟩⟩
  · intro f hf
    have hs : (f ∩ A) \ T = f \ (C ∪ T) := by ext; simp [A]; tauto
    rw [← hs]
    exact hleft f hf

def threshold (d : ℕ) : ℕ := 3 * d * (16384 * ((3 * d).log2 + 1)) ^ 2 + 19

/-- The minimum size needed for a three-coloring is O(d log²(d + 2)).
    No bound on the maximum rank and no minimality are assumed. -/
theorem matching_coloring (d : ℕ) (F : Finset (Finset V))
    (h : HasPolychromatic 2 3 F)
    (hp : ∀ A ⊆ F, (∀ a ∈ A, ∀ c ∈ A, a ≠ c → Disjoint a c) → A.card ≤ d)
    (hmin : ∀ f ∈ F, threshold d ≤ f.card) :
    ∃ c : V → Fin 3, ∀ f ∈ F, ∀ i, ∃ v ∈ f, c v = i := by
  have hn : ∀ f ∈ F, f.Nonempty := by
    intro f hf
    have := hmin f hf
    unfold threshold at this
    exact card_pos.mp (by omega)
  have hu : ∀ f ∈ F, f.card ≤ Fintype.card V + 1 :=
    fun f _ => (card_le_univ f).trans (Nat.le_succ _)
  obtain ⟨q, hq, he⟩ := energy_cover (d := d) hp hn hu
  exact log_weighted h (Nat.succ_pos _) he hq
    (k := (3 * d).log2 + 1) (by omega) Nat.lt_log2_self.le hmin

end MoBand

theorem OMA.solution : OMA.R_mo_332985_R1.H2 := by
  intro d
  refine ⟨0, MoBand.threshold d, ?_⟩
  intro V _ _ F h hmin hbad hp
  exact (hbad.1 (MoBand.matching_coloring d F h hp hmin)).elim
