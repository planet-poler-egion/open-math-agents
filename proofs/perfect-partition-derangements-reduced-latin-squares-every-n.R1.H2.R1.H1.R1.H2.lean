import OMAReductions.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1_H1_R1
-- Source: Local two-cover step from @qtyan0721, reduction PR #381910.
-- Credit: OpenAI Codex, AI-generated construction and Lean proof.
-- Related connectivity theorem of Hong and Miklos, arXiv:2103.11990, Theorem 4.4.
-- The proof here derives the required three-row estimate directly.

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
abbrev Board (X : Type) := X → Finset X
variable {X I K : Type} [DecidableEq X]

def loadAt (A : I → Finset X) (U : Finset I) (y : X) :=
  (U.filter (fun i => y∈A i)).card
def rect (A : I → Finset X) (U : Finset I) (T : Finset X) :=
  ∑ x ∈ U, (A x ∩ T).card
lemma rotate (A : I → Finset X) (U : Finset I) (T : Finset X) :
    rect A U T = ∑ y ∈ T, loadAt A U y := by
  unfold rect loadAt
  simp_rw [show ∀ x, A x ∩ T=T.filter (fun y => y∈A x) by intro x;ext; simp [and_comm],
    Finset.card_filter]
  rw [Finset.sum_comm]

lemma total [Fintype X] (A : I → Finset X) (U : Finset I) :
    ∑ y, loadAt A U y = ∑ x∈U, (A x).card := by
  rw [← rotate]
  simp [rect]
lemma sum_fixed [Fintype X] (A : I → Finset X) (U : Finset I) (d : ℕ)
    (h : ∀ x∈U, (A x).card=d) : ∑ y, loadAt A U y = U.card*d := by
  rw [total,Finset.sum_congr rfl h,Finset.sum_const,smul_eq_mul]

lemma load_le {A B : I → Finset X} {U V : Finset I} (hs : U⊆V)
    (h : ∀ i ∈ U, A i⊆B i) (y : X) : loadAt A U y ≤ loadAt B V y := by
  apply Finset.card_le_card
  intro i hi;obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hs a,h i a b⟩

lemma squeeze {A : I → Finset X} (U : Finset I) (y : X) : loadAt A U y ≤ U.card :=
  Finset.card_filter_le .. 

lemma load_union [DecidableEq I] (A : I → Finset X) {U V : Finset I}
    (h : Disjoint U V) (y : X) :
    loadAt A (U ∪ V) y = loadAt A U y + loadAt A V y := by
  unfold loadAt
  rw [Finset.filter_union,Finset.card_union_of_disjoint (h.mono
    (Finset.filter_subset ..) (Finset.filter_subset ..))]

lemma load_diff (A B : I → Finset X) (U : Finset I) (h : ∀ x ∈ U, B x ⊆ A x) (y : X) :
    loadAt (fun x => A x \ B x) U y + loadAt B U y = loadAt A U y := by
  let r := U.filter (fun x => y∈A x)
  let s := U.filter (fun x => y∈B x)
  have hs : s ⊆ r := fun x hx => by
    obtain ⟨u,v⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨u,h x u v⟩
  classical
  have he : U.filter (fun x => y∈A x \ B x) = r \ s := by
    ext x;simp only [mem_filter,mem_sdiff,r,s];grind
  unfold loadAt
  rw [he]
  exact Finset.card_sdiff_add_card_eq_card hs

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
variable {X I : Type} [Fintype I] [DecidableEq X]

theorem quotas (N : I → Finset X) (k : I → ℕ)
    (h : ∀ S : Finset I, ∑ i∈S, k i ≤ (S.biUnion N).card) :
    ∃ f : I → Finset X, (∀ i, f i ⊆ N i ∧ (f i).card=k i) ∧
      ∀ i j, i≠j → Disjoint (f i) (f j) := by
  classical
  let J := Σ i, Fin (k i)
  let family := fun a : J => N a.1
  have hh (S : Finset J) : S.card ≤ (S.biUnion family).card := by
    let T := S.image Sigma.fst
    have sub : S ⊆ T.sigma (fun i => (univ : Finset (Fin (k i)))) :=
      fun a ha => mem_sigma.mpr ⟨mem_image_of_mem _ ha,mem_univ _⟩
    apply (card_le_card sub).trans
    rw [card_sigma]
    simp only [card_univ,Fintype.card_fin]
    apply (h T).trans
    apply card_le_card
    intro x hx;obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨a,ha,hy⟩
  obtain ⟨g,hg,mg⟩ := (all_card_le_biUnion_card_iff_existsInjective' family).mp hh
  refine ⟨fun i => univ.image (fun a => g ⟨i,a⟩),fun i => ⟨?_,?_⟩,?_⟩
  · intro x hx;obtain ⟨a,_,rfl⟩ := mem_image.mp hx; exact mg _
  · rw [card_image_of_injective,card_univ,Fintype.card_fin]
    intro a b e; exact eq_of_heq (Sigma.mk.inj (hg e)).2
  intro i j hne;apply disjoint_left.mpr
  intro x hx hy;obtain ⟨a,_,rfl⟩ := mem_image.mp hx;obtain ⟨b,_,he⟩ := mem_image.mp hy
  exact hne (congrArg Sigma.fst (hg he.symm))

variable [Fintype X]
def lanes (A : Board X) (C : Finset X) : X ⊕ X → Finset (X×X)
  | .inl x => {x} ×ˢ (A x)
  | .inr y => (C.filter fun x => y∈A x) ×ˢ {y}

omit [Fintype X] in
lemma lane_count (A : Board X) (C : Finset X) (T : Finset (X⊕X))
    (U V : Finset X) (hu : U ⊆ T.toLeft) (hv : V ⊆ T.toRight) :
    (∑x∈U, (A x \ V).card) + (∑ y∈V, loadAt A C y) ≤
       (T.biUnion (lanes A C)).card := by
  let L := fun x => ({x} : Finset X) ×ˢ (A x \ V)
  let R := fun y => (C.filter fun x => y∈A x) ×ˢ ({y} : Finset X)
  have hL : (U.biUnion L).card=∑x∈U, (A x \ V).card := by
    rw [card_biUnion];simp [L]
    intro x _ z _ e;apply disjoint_left.mpr
    intro u hu hv
    exact e ((mem_singleton.mp (mem_product.mp hu).1).symm.trans
      (mem_singleton.mp (mem_product.mp hv).1))
  have hR : (V.biUnion R).card=∑y∈V, loadAt A C y := by
    rw [card_biUnion];simp [R,loadAt]
    intro x _ z _ e;apply disjoint_left.mpr
    intro u hu hv
    exact e ((mem_singleton.mp (mem_product.mp hu).2).symm.trans
      (mem_singleton.mp (mem_product.mp hv).2))
  have dis : Disjoint (U.biUnion L) (V.biUnion R) := by
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hu
    obtain ⟨y,hy,he⟩ := mem_biUnion.mp hv
    exact (mem_sdiff.mp (mem_product.mp hx).2).2
      ((mem_singleton.mp (mem_product.mp he).2).symm ▸ hy)
  rw [← hL,← hR,← card_union_of_disjoint dis]
  apply card_le_card
  intro u hm
  rcases mem_union.mp hm with h|h
  · obtain ⟨x,hx,he⟩ := mem_biUnion.mp h
    obtain ⟨s,t⟩ := mem_product.mp he
    exact mem_biUnion.mpr ⟨.inl x,mem_toLeft.mp (hu hx),
      mem_product.mpr ⟨s,(mem_sdiff.mp t).1⟩⟩
  obtain ⟨y,hy,he⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨.inr y,mem_toRight.mp (hv hy),he⟩

def CutRule (A : Board X) (C : Finset X) (d : ℕ) (b : X → ℕ) :=
    ∀ U ⊆ C, ∀ V : Finset X, U.card*d ≤
      (∑x∈U, (A x \ V).card) + ∑ y∈V, b y

lemma requested_lanes (A : Board X) (C : Finset X) (d : ℕ) (b : X → ℕ)
    (hb : ∀ y, b y≤loadAt A C y) (h : CutRule A C d b) :
    ∃ f : X ⊕ X → Finset (X×X),
      (∀ i, f i ⊆ lanes A C i ∧ (f i).card =
        Sum.elim (fun x => if x∈C then d else 0) (fun y => loadAt A C y-b y) i) ∧
      ∀ i j, i≠j → Disjoint (f i) (f j) := by
  apply quotas
  intro T
  let U := T.toLeft.filter (fun x => x∈C)
  let V := T.toRight
  rw [sum_sum_eq_sum_toLeft_add_sum_toRight]
  simp only [Sum.elim_inl,Sum.elim_inr,← sum_filter,sum_const,smul_eq_mul]
  apply le_trans _ (lane_count A C T U V (filter_subset ..) (Subset.refl _))
  have hw := h U (fun _ e => (mem_filter.mp e).2) V
  have he : (∑ y∈V, (loadAt A C y-b y)) + ∑ y∈V, b y = ∑ y∈V, loadAt A C y := by
    rw [← sum_add_distrib];exact sum_congr rfl (fun i _ => Nat.sub_add_cancel (hb i))
  change U.card*d + (∑ y∈V, (loadAt A C y-b y)) ≤ _
  omega


theorem fill_from_cut (A : Board X) (C : Finset X) (d : ℕ) (b : X → ℕ)
    (hb : ∀ y, b y≤loadAt A C y) (h : CutRule A C d b)
    (ht : ∑ y,b y=C.card*d) :
    ∃ Y : Board X, (∀ x∈C, Y x ⊆ A x ∧ (Y x).card=d) ∧ ∀ y, loadAt Y C y=b y := by
  obtain ⟨f,hf,hd⟩ := requested_lanes A C d b hb h
  let Y : Board X := fun x => (f (.inl x)).image Prod.snd
  have xprop (x u) (hu : u∈f (.inl x)) : u.1=x ∧ u.2∈A x := by
    simpa only [lanes,mem_product,mem_singleton,mem_filter] using (hf _).1 hu
  have yprop (y u) (hu : u∈f (.inr y)) : (u.1∈C ∧ y∈A u.1) ∧ u.2=y := by
    simpa only [lanes,mem_product,mem_singleton,mem_filter] using (hf _).1 hu
  have hx (x) (hC : x∈C) : Y x⊆A x ∧ (Y x).card=d := by
    constructor
    · intro y hy;obtain ⟨u,hu,rfl⟩ := mem_image.mp hy; exact (xprop _ _ hu).2
    have e : (Y x).card=(f (.inl x)).card :=
      card_image_iff.mpr (fun u hu v hv w =>
        Prod.ext ((xprop _ _ hu).1.trans (xprop _ _ hv).1.symm) w)
    rw [e,(hf _).2];simp [hC]
  have hy (y : X) : loadAt Y C y ≤ b y := by
    let W := (f (.inr y)).image Prod.fst
    have cw : W.card=loadAt A C y-b y := by
      have e : W.card=(f (.inr y)).card :=
        card_image_iff.mpr (fun u hu v hv w =>
          Prod.ext w ((yprop _ _ hu).2.trans (yprop _ _ hv).2.symm))
      exact e.trans (hf _).2
    let V := C.filter fun x => y∈Y x
    have dis : Disjoint V W := by
      apply disjoint_left.mpr
      intro x hv hw
      obtain ⟨u,hu,e⟩ := mem_image.mp (mem_filter.mp hv).2
      obtain ⟨v,hv',ev⟩ := mem_image.mp hw
      have eq : u=v := Prod.ext ((xprop _ _ hu).1.trans ev.symm)
        (e.trans (yprop _ _ hv').2.symm)
      exact disjoint_left.mp (hd (.inl x) (.inr y) (by simp)) hu (eq.symm ▸ hv')
    have hs : V ∪ W ⊆ C.filter fun x => y∈A x := by
      intro x h'
      rcases mem_union.mp h' with a|a
      · obtain ⟨u,v⟩ := mem_filter.mp a
        exact mem_filter.mpr ⟨u,(hx _ u).1 v⟩
      obtain ⟨v,hv,rfl⟩ := mem_image.mp a
      exact mem_filter.mpr (yprop _ _ hv).1
    have le := card_le_card hs
    rw [card_union_of_disjoint dis,cw] at le
    change V.card+(loadAt A C y-b y) ≤ loadAt A C y at le
    change V.card≤b y
    omega
  exact ⟨Y,hx,fun y => (sum_eq_sum_iff_of_le (s:=univ) (fun i _ => hy i)).mp
    ((sum_fixed Y C d (fun x h => (hx x h).2)).trans ht.symm) y (mem_univ _)⟩

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
variable {X : Type} [Fintype X] [DecidableEq X]

lemma dense_cut (A : Board X) (C : Finset X) (d e : ℕ) (b : X → ℕ)
    (he : 40 ≤ e) (hn : Fintype.card X ≤ d+e+10) (hd : ∀ x, (A x).card = d+e)
    (hb : ∀ y, b y ≤ loadAt A C y) (hl : ∀ y, C.card ≤ 4*b y)
    (ht : ∑ y,b y=C.card*d) : CutRule A C d b := by
  intro U hu V
  have basic (x) : d+e ≤ V.card + (A x \ V).card := by
    have z := card_le_card_sdiff_add_card (s:=A x) (t:=V)
    rw [hd] at z;omega
  by_cases h : V.card ≤ e
  · have h1 : ∑ _x ∈ U, d ≤ ∑ x ∈ U, (A x \ V).card :=
      sum_le_sum (fun x _ => by have := basic x;omega)
    rw [sum_const,smul_eq_mul] at h1
    exact h1.trans (Nat.le_add_right _ _)
  by_cases v : V.card ≤ e+10
  · have h1 : (∑ _x∈U,d) ≤ ∑ x ∈ U, ((A x \ V).card+10) :=
      sum_le_sum (fun x _ => by have := basic x;omega)
    rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul] at h1
    have w : (∑ _y∈V,C.card) ≤ ∑ y∈V, 4*b y := sum_le_sum (fun y _ => hl y)
    rw [sum_const,smul_eq_mul,← Finset.mul_sum] at w
    have u := Nat.mul_le_mul_right C.card (by omega : 40≤V.card)
    have z := card_le_card hu
    omega
  have wc : Vᶜ.card ≤ d := by rw [Finset.card_compl];omega
  have m : (∑ y∈Vᶜ,b y) ≤ rect A C Vᶜ := by
    rw [rotate]
    exact sum_le_sum (fun y _ => hb y)
  have r : rect A C Vᶜ = ∑ x∈C, (A x \ V).card := by
    unfold rect;exact sum_congr rfl (fun x _ => by rw [sdiff_eq_inter_compl])
  rw [r,← sum_sdiff hu] at m
  have l : ∑ x∈C \ U, (A x \ V).card ≤ ∑ _x∈C \ U, d := by
    apply sum_le_sum
    intro x _
    apply le_trans _ wc;apply card_le_card
    exact fun y hy => mem_compl.mpr (mem_sdiff.mp hy).2
  rw [sum_const,smul_eq_mul] at l
  have co := sum_compl_add_sum V b
  rw [ht] at co
  have p := congrArg (fun a => a*d) (card_sdiff_add_card_eq_card hu)
  simp only [add_mul] at p
  omega

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]

omit [Fintype X] in
lemma lightest (W : Finset X) (d : ℕ) (hd : d≤W.card) (u : X→ℕ) :
    ∃ S ⊆ W, S.card=d ∧ ∀ x∈S, ∀ y∈W, y∉S → u x≤u y := by
  let Z := W.powerset.filter fun T => T.card=d
  obtain ⟨A,ha,hc⟩ := exists_subset_card_eq hd
  have he : Z.Nonempty := ⟨A,mem_filter.mpr ⟨mem_powerset.mpr ha,hc⟩⟩
  obtain ⟨S,hs,hm⟩ := exists_min_image Z (fun T => ∑ x ∈ T, u x) he
  obtain ⟨hw,hk⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp hw
  refine ⟨S,sub,hk,?_⟩
  intro x hx y hy hn
  have ny : y∉S.erase x := fun e => hn (mem_erase.mp e).2
  have t : insert y (S.erase x)∈Z := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset hy ((erase_subset ..).trans sub)),?_⟩
    rw [card_insert_of_notMem ny,card_erase_of_mem hx]
    have := card_pos.mpr ⟨x,hx⟩;omega
  have a := hm _ t
  rw [sum_insert ny] at a
  have e := sum_erase_add S u hx
  omega

omit [Fintype X] in
lemma increment (Y : I → Finset X) (i : I) (U : Finset I) (hi : i∉U) (x : X) :
    loadAt Y (insert i U) x = loadAt Y U x + if x∈Y i then 1 else 0 := by
  by_cases h : x∈Y i
  · unfold loadAt;rw [filter_insert,if_pos h,card_insert_of_notMem,if_pos h]
    exact fun e => hi (mem_filter.mp e).1
  · simp [loadAt,filter_insert,h]

lemma choose_balanced (W : I → Finset X) (d : ℕ) (hw : ∀ i, d≤(W i).card)
    (U : Finset I) :
    ∃ Y : I → Finset X, (∀ i∈U,Y i⊆W i ∧ (Y i).card=d) ∧
      ∀ x y, loadAt Y U x ≤ loadAt Y U y + loadAt (fun i => (W i)ᶜ) U y + 1 := by
  induction U using Finset.induction_on with
  | empty => exact ⟨W,by simp,by simp [loadAt]⟩
  | @insert i U hi ih =>
    obtain ⟨Y,hy,lb⟩ := ih
    obtain ⟨S,hs,cs,minS⟩ := lightest (W i) d (hw i) (loadAt Y U)
    let Z := Function.update Y i S
    have zi : Z i=S := Function.update_self ..
    have zj (j) (hj : j∈U) : Z j=Y j := Function.update_of_ne
      (by rintro rfl;contradiction) _ _
    have eq (x) : loadAt Z U x=loadAt Y U x := by
      unfold loadAt
      exact congrArg card (filter_congr (fun j hj => by rw [zj _ hj]))
    refine ⟨Z,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with e|e
      · rw [e,zi];exact ⟨hs,cs⟩
      · rw [zj _ e];exact hy _ e
    intro x y
    rw [increment _ _ _ hi,increment _ _ _ hi,increment _ _ _ hi,eq,eq,zi]
    have h := lb x y
    by_cases hx : x∈S
    · by_cases h1 : y∈S
      · rw [if_pos hx,if_pos h1];omega
      by_cases h2 : y∈W i
      · have hle := minS _ hx _ h2 h1
        rw [if_pos hx];omega
      have h3 := mem_compl.mpr h2
      rw [if_pos hx,if_pos h3];omega
    · rw [if_neg hx];omega

omit [DecidableEq I] in
lemma near_half [Fintype I] (hi : Fintype.card I=256) (hn : 4000 ≤ Fintype.card X)
    {d : ℕ} (hd : 2*d ≤ Fintype.card X+1) (hl : Fintype.card X≤2*d+11)
    (Y W : I → Finset X) (hy : ∀ i, (Y i).card=d)
    (hw : ∀ y, loadAt (fun i => (W i)ᶜ) univ y≤10)
    (hb : ∀ x y, loadAt Y univ x ≤ loadAt Y univ y +
      loadAt (fun i => (W i)ᶜ) univ y + 1) (x : X) :
    116 ≤ loadAt Y univ x ∧ loadAt Y univ x ≤ 140 := by
  have p (y z) : loadAt Y univ y ≤ loadAt Y univ z + 11 := by
    have := hb y z
    have := hw z;omega
  have e := sum_fixed Y univ d (fun i _ => hy i)
  rw [card_univ,hi] at e
  constructor
  · by_contra h
    have l : (∑ y,loadAt Y univ y) ≤ ∑ _y : X, 126 :=
      sum_le_sum (fun y _ => by have := p y x;omega)
    rw [sum_const,card_univ,smul_eq_mul] at l;omega
  · by_contra h
    have l : (∑ _y : X,130) ≤ ∑ y,loadAt Y univ y :=
      sum_le_sum (fun y _ => by have := p x y;omega)
    rw [sum_const,card_univ,smul_eq_mul] at l;omega

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
abbrev Band (X : Type) (s : ℕ) := (Fin 256 × Fin s) ↪ X
variable {X : Type} [DecidableEq X] {s : ℕ}

def tissue (f : Band X s) (i : Fin 256) : Finset X :=
  univ.image fun a => f (i,a)
def zone (f : Band X s) : Finset X := univ.image f
@[simp] lemma zone_mem {f : Band X s} {x : X} : x∈zone f ↔ ∃ z, f z=x := by
  simp [zone]
@[simp] lemma tissue_mem {f : Band X s} {i} {x : X} :
    x∈tissue f i ↔ ∃ j, f (i,j)=x := by simp [tissue]
lemma zone_card (f : Band X s) : (zone f).card = 256*s := by
  rw [zone,card_image_of_injective _ f.injective]
  simp
lemma tissue_card (f : Band X s) (i) : (tissue f i).card = s := by
  rw [tissue,card_image_of_injective,card_univ,Fintype.card_fin]
  intro a b h;exact (Prod.mk.inj (f.injective h)).2

lemma band_load (f : Band X s) (Y : Board X) (L : Fin 256 → Finset X)
    (he : ∀ i j, Y (f (i,j))=L i) (y : X) :
    loadAt Y (zone f) y = loadAt L univ y * s := by
  let U := univ.filter (fun i => y∈L i)
  have e : ((zone f).filter (fun x => y∈Y x)) =
      (U ×ˢ (univ : Finset (Fin s))).image f := by
    ext x
    simp only [mem_filter,zone_mem,mem_image,U,mem_product,mem_univ,true_and,and_true]
    constructor
    · rintro ⟨⟨⟨i,j⟩,rfl⟩,h⟩
      rw [he] at h;exact ⟨(i,j),h,rfl⟩
    rintro ⟨⟨i,j⟩,h,rfl⟩
    exact ⟨⟨(i,j),rfl⟩,by rw [he];exact h⟩
  unfold loadAt
  rw [e,card_image_of_injective _ f.injective,card_product,card_univ,Fintype.card_fin]

variable [Fintype X]
def Regular (A : Board X) (d : ℕ) := (∀ x, (A x).card=d) ∧ ∀ y, loadAt A univ y=d
def patch (f : Band X s) (A : Board X) (i : Fin 256) :=
  (tissue f i).biUnion fun x => (A x)ᶜ

lemma patch_size (f : Band X s) (A : Board X) {m : ℕ} (h : Regular A m)
    (hn : Fintype.card X≤ m+10) (i) : (patch f A i).card ≤ s*10 := by
  apply card_biUnion_le.trans
  have hw (x : X) : (A x)ᶜ.card ≤ 10 := by rw [card_compl,h.1];omega
  simpa [tissue_card] using (sum_le_card_nsmul (tissue f i) _ 10 (fun x _ => hw x))

lemma patch_load (f : Band X s) (A : Board X) {m : ℕ} (h : Regular A m)
    (hn : Fintype.card X≤ m+10) (y : X) : loadAt (patch f A) univ y≤10 := by
  let S := univ.filter fun i => y∈patch f A i
  let T := univ.filter fun x => y∉A x
  have ht : T.card≤10 := by
    have e := card_filter_add_card_filter_not (s:=univ) (fun x => y∈A x)
    rw [card_univ] at e
    change loadAt A univ y + T.card=Fintype.card X at e
    rw [h.2] at e;omega
  have w (i : ↥S) : ∃ x, x∈tissue f i.val ∧ y∈(A x)ᶜ :=
    mem_biUnion.mp (mem_filter.mp i.property).2
  choose x hx using w
  let u : ↥S → ↥T := fun i => ⟨x i,mem_filter.mpr ⟨mem_univ _,mem_compl.mp (hx i).2⟩⟩
  have inj : Injective u := by
    intro i j e
    have eq : x i=x j := congrArg Subtype.val e
    obtain ⟨a,ha⟩ := tissue_mem.mp (hx i).1
    obtain ⟨b,hb⟩ := tissue_mem.mp (hx j).1
    exact Subtype.ext (Prod.mk.inj (f.injective (ha.trans (eq.trans hb.symm)))).1
  have z := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe,Fintype.card_coe] at z
  exact z.trans ht

def Uniform (f : Band X s) (Y : Board X) :=
  ∀ i a b, Y (f (i,a))=Y (f (i,b))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem band_choice (f : Band X s) (A : Board X) {m d : ℕ} (h : Regular A m)
    (hn : Fintype.card X≤ m+10) (hn0 : 4000 ≤ Fintype.card X)
    (hz : 768*s ≤ Fintype.card X)
    (hd : 2*d≤Fintype.card X+1) (hl : Fintype.card X≤2*d+11) :
    ∃ Y : Board X, Uniform f Y ∧
      (∀ x ∈ zone f,Y x⊆A x ∧ (Y x).card=d) ∧
        ∀ y, 116*s ≤ loadAt Y (zone f) y ∧ loadAt Y (zone f) y≤140*s := by
  let W := fun i => (patch f A i)ᶜ
  have hw (i) : d≤(W i).card := by
    rw [show W i=(patch f A i)ᶜ from rfl,card_compl]
    have z := patch_size f A h hn i;omega
  obtain ⟨L,hL,hb⟩ := choose_balanced W d hw univ
  let Y : Board X := extend f (fun z => L z.1) (fun _ => ∅)
  have he (i j) : Y (f (i,j))=L i := f.injective.extend_apply _ _ _
  refine ⟨Y,fun i a b => (he i a).trans (he i b).symm,?_,?_⟩
  · intro x hx;obtain ⟨⟨i,j⟩,rfl⟩ := (zone_mem (f:=f)).mp hx
    rw [he];refine ⟨?_,(hL i (mem_univ _)).2⟩
    intro y hy
    have k : y∉patch f A i := mem_compl.mp ((hL i (mem_univ _)).1 hy)
    by_contra hbad
    exact k (mem_biUnion.mpr ⟨f (i,j),tissue_mem.mpr ⟨j,rfl⟩,mem_compl.mpr hbad⟩)
  intro y
  have hP : ∀ y, loadAt (fun i => (W i)ᶜ) univ y≤10 := by
    simpa [W] using patch_load f A h hn
  have z := near_half (Fintype.card_fin 256) hn0 hd hl L W
    (fun i => (hL i (mem_univ _)).2) hP hb y
  rw [band_load f Y L he]
  exact ⟨Nat.mul_le_mul_right s z.1,Nat.mul_le_mul_right s z.2⟩

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
variable {X : Type} [DecidableEq X]
lemma load_congr {U : Finset X} {A B : Board X} (h : ∀ x∈U,A x=B x) (y : X) :
    loadAt A U y=loadAt B U y := by
  unfold loadAt
  exact congrArg card (filter_congr (fun i hi => by rw [h i hi]))

variable [Fintype X]
lemma load_compl (A : Board X) (U : Finset X) (y : X) :
    loadAt A U y + loadAt A Uᶜ y = loadAt A univ y := by
  rw [← load_union A disjoint_compl_right,show U ∪ Uᶜ=univ by ext x;simp]

lemma high_load {A : Board X} {m : ℕ} (h : Regular A m) (hn : Fintype.card X≤ m+10)
    (U : Finset X) (y : X) : U.card≤loadAt A U y+10 := by
  have b := squeeze (A:=A) Uᶜ y
  rw [card_compl] at b
  have h1 := load_compl A U y
  rw [h.2] at h1;have := card_le_univ U;omega

lemma fill_regular {A P : Board X} {d e : ℕ} (ha : Regular A (d+e))
    (hn : Fintype.card X ≤ d+e+10) (he : 40≤e) (U : Finset X)
    (hp : ∀ x∈U, P x⊆A x ∧ (P x).card=d)
    (hw : ∀ y, loadAt P U y≤d ∧ d≤loadAt P U y+loadAt A Uᶜ y ∧
      Uᶜ.card ≤ 4*(d-loadAt P U y)) :
    ∃ H : Board X, Regular H d ∧ (∀ x,H x⊆A x) ∧ ∀ x∈U,H x=P x := by
  let b := fun y => d-loadAt P U y
  have hb (y) : b y≤loadAt A Uᶜ y := by unfold b;have := hw y;omega
  have hl (y) : Uᶜ.card≤4*b y := (hw y).2.2
  have c := dense_cut A Uᶜ d e b he hn ha.1 hb hl
  have ht : ∑ y, b y=Uᶜ.card*d := by
    have k : (∑ y,b y)+∑ y,loadAt P U y=∑ _y : X,d := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun y _ => Nat.sub_add_cancel (hw y).1)
    rw [sum_fixed P U d (fun x hx => (hp x hx).2),sum_const,card_univ,smul_eq_mul] at k
    have e : Uᶜ.card+U.card=Fintype.card X := by
      rw [card_compl];have := card_le_univ U;omega
    rw [← e,add_mul] at k
    exact Nat.add_right_cancel k
  obtain ⟨Y,hy,hc⟩ := fill_from_cut A Uᶜ d b hb (c ht) ht
  let H := fun x => if x∈U then P x else Y x
  have h1 (x) (hx : x∈U) : H x=P x := if_pos hx
  have h2 (x) (hx : x∈Uᶜ) : H x=Y x := if_neg (mem_compl.mp hx)
  have hd (x) : H x⊆A x ∧ (H x).card=d := by
    by_cases hx : x∈U
    · rw [h1 x hx];exact hp _ hx
    rw [h2 x (mem_compl.mpr hx)]
    exact hy _ (mem_compl.mpr hx)
  refine ⟨H,⟨fun x => (hd x).2,fun y => ?_⟩,fun x => (hd x).1,h1⟩
  rw [← load_compl H U,load_congr h1,load_congr h2,hc]
  exact Nat.add_sub_of_le (hw y).1

lemma rest_regular {A H : Board X} {d e : ℕ} (ha : Regular A (d+e)) (hh : Regular H d)
    (hs : ∀ x,H x⊆A x) : Regular (fun x => A x \ H x) e := by
  constructor
  · intro x;rw [card_sdiff_of_subset (hs _),ha.1,hh.1,Nat.add_sub_cancel_left]
  intro y
  have h := load_diff A H univ (fun x _ => hs x) y
  rw [hh.2,ha.2] at h;omega

lemma fill_arithmetic (n s d u w z r : ℕ)
    (hn : 4000 ≤ n) (hs : 768*s ≤ n)
    (hd : 2*d ≤ n+1) (hl : n≤2*d+11)
    (hu : u=512*s) (hy : 116*s≤w ∧ w≤140*s)
    (hz : 116*s≤z ∧ z≤140*s)
    (hr : 256*s≤r+10 ∧ r≤256*s)
    (k l : ℕ) (hk : k+z=w+r) (hc : n-u ≤ l+10) :
    k≤d ∧ d≤k+l ∧ n-u ≤ 4*(d-k) := by omega

set_option maxRecDepth 4096 in
lemma split_boards {s d e : ℕ} {A : Board X} (f g : Band X s)
    (hs : Disjoint (zone f) (zone g))
    (ha : Regular A (d+e)) (hd : d≤e) (he : e≤d+1)
    (hn : Fintype.card X ≤ d+e+10) (hm : d+e≤Fintype.card X)
    (hn0 : 4000 ≤ Fintype.card X) (hz : 768*s ≤ Fintype.card X) :
    ∃ H : Board X, Regular H d ∧ (∀ x,H x⊆A x) ∧ Uniform f H ∧
      Uniform g (fun x => A x \ H x) := by
  obtain ⟨Y,hy,sy,ly⟩ := band_choice f A ha hn hn0 hz (d:=d) (by omega) (by omega)
  obtain ⟨Z,hz',sz,lz⟩ := band_choice g A ha hn hn0 hz (d:=e) (by omega) (by omega)
  let P := fun x => if x∈zone f then Y x else A x \ Z x
  let U := zone f ∪ zone g
  have h1 (x) (hx : x∈zone f) : P x=Y x := if_pos hx
  have h2 (x) (hx : x∈zone g) : P x=A x\Z x :=
    if_neg (disjoint_left.mp hs.symm hx)
  have hp (x) (hx : x∈U) : P x⊆A x ∧ (P x).card=d := by
    rcases mem_union.mp hx with u|v
    · rw [h1 _ u];exact sy x u
    rw [h2 _ v]
    refine ⟨sdiff_subset,?_⟩
    rw [card_sdiff_of_subset (sz x v).1,ha.1,(sz x v).2,Nat.add_sub_cancel]
  have cu : U.card=512*s := by
    unfold U;rw [card_union_of_disjoint hs,zone_card,zone_card];omega
  have hw (y) : loadAt P U y≤d ∧ d≤loadAt P U y+loadAt A Uᶜ y ∧
      Uᶜ.card ≤ 4*(d-loadAt P U y) := by
    have k : loadAt P U y + loadAt Z (zone g) y =
        loadAt Y (zone f) y + loadAt A (zone g) y := by
      rw [load_union P hs,load_congr h1,load_congr h2,add_assoc,
        load_diff A Z _ (fun x hx => (sz x hx).1)]
    have l := high_load ha hn Uᶜ y
    rw [card_compl] at l ⊢
    have lo := high_load ha hn (zone g) y
    have hi := squeeze (A:=A) (zone g) y
    rw [zone_card] at lo hi
    exact fill_arithmetic _ _ _ _ _ _ _ hn0 hz (by omega) (by omega) cu
      (ly y) (lz y) ⟨lo,hi⟩ _ _ k l
  obtain ⟨H,hH,hS,hE⟩ := fill_regular ha hn (by omega) U hp hw
  refine ⟨H,hH,hS,?_,?_⟩
  · have eq (i j) : H (f (i,j))=Y (f (i,j)) := by
      have e : f (i,j)∈zone f := zone_mem.mpr ⟨_,rfl⟩
      exact (hE _ (mem_union_left _ e)).trans (h1 _ e)
    intro i a b;rw [eq,eq,hy i a b]
  have eq (i j) : A (g (i,j)) \ H (g (i,j)) = Z (g (i,j)) := by
    have e : g (i,j)∈zone g := zone_mem.mpr ⟨_,rfl⟩
    rw [hE _ (mem_union_right _ e),h2 _ e]
    exact Finset.sdiff_sdiff_eq_self (sz _ e).1
  intro i a b;exact (eq i a).trans ((hz' i a b).trans (eq i b).symm)

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
variable {X : Type} [DecidableEq X]
abbrev Rows (X : Type) := Finset (Perm X)

def Factor (A : Board X) (P : Rows X) :=
  ∀ x, Set.InjOn (fun p : Perm X => p x) ↑P ∧
    P.image (fun p : Perm X => p x)=A x

lemma Factor.has {A : Board X} {P : Rows X} (h : Factor A P)
    {p} (hp : p∈P) (x) : p x∈A x := by
  rw [← (h x).2];exact mem_image_of_mem _ hp
lemma Factor.choose {A : Board X} {P : Rows X} (h : Factor A P)
    {x y} (hy : y∈A x) : ∃! p,p∈P ∧ p x=y := by
  rw [← (h x).2] at hy
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  exact ⟨p,⟨hp,rfl⟩,fun q hq => (h x).1 hq.1 hp hq.2⟩

variable [Fintype X]

lemma Factor.join {A B : Board X} {P Q : Rows X} (hp : Factor A P) (hq : Factor B Q)
    (h : ∀ x, Disjoint (A x) (B x)) :
    Factor (fun x => A x ∪ B x) (P∪Q) := by
  intro x
  refine ⟨?_,by rw [image_union,(hp x).2,(hq x).2]⟩
  intro u hu v hv eq
  change u x=v x at eq
  rcases mem_union.mp hu with a|a <;> rcases mem_union.mp hv with b|b
  · exact (hp x).1 a b eq
  · exact (disjoint_left.mp (h x) (hp.has a x) (eq.symm ▸ hq.has b x)).elim
  · exact (disjoint_left.mp (h x) (hp.has b x) (eq ▸ hq.has a x)).elim
  · exact (hq x).1 a b eq

lemma Factor.merge {A H : Board X} {P Q : Rows X} (hs : ∀ x,H x⊆A x)
    (hp : Factor H P) (hq : Factor (fun x => A x \ H x) Q) :
    Factor A (P∪Q) := by
  have u : (fun x => H x ∪ (A x \ H x))=A := by
    funext x;rw [union_comm,Finset.sdiff_union_of_subset (hs x)]
  exact u ▸ hp.join hq (fun _ => Finset.sdiff_disjoint.symm)

def single (p : Perm X) : Board X := fun x => {p x}
omit [Fintype X] in
lemma singleton_works (p : Perm X) : Factor (single p) {p} := by
  intro x
  exact ⟨by rw [coe_singleton];exact Set.injOn_singleton _ _,by simp [single]⟩

lemma Factor.card [Nonempty X] {A : Board X} {d : ℕ} {P : Rows X} (hp : Factor A P)
    (h : Regular A d) : P.card=d := by
  obtain ⟨x⟩ := ‹Nonempty X›
  rw [← card_image_iff.mpr (hp x).1,(hp x).2,h.1]

lemma singleton_reg (p : Perm X) : Regular (single p) 1 := by
  refine ⟨fun _ => card_singleton _,fun y => ?_⟩
  have e : (univ.filter (fun x => y∈single p x)) = {p.symm y} := by
    ext x;simp only [mem_filter,mem_univ,true_and,single,mem_singleton]
    rw [p.eq_symm_apply];exact eq_comm
  unfold loadAt;rw [e,card_singleton]

lemma match_board (A : Board X) {m : ℕ} (hm : 0< m) (h : Regular A m) :
    ∃ p : Perm X, ∀ x,p x∈A x := by
  have hall (U : Finset X) : U.card ≤ (U.biUnion A).card := by
    let V := U.biUnion A
    have r : rect A U V=U.card*m := by
      have l (x) (hx : x∈U) : (A x ∩ V).card=m := by
        rw [Finset.inter_eq_left.mpr (subset_biUnion_of_mem A hx),h.1]
      rw [rect,sum_congr rfl l,sum_const,smul_eq_mul]
    have t (y) : loadAt A U y ≤ m :=
      (load_le (subset_univ U) (A:=A) (B:=A) (fun x _ => Subset.refl _) y).trans (h.2 y).le
    apply Nat.le_of_mul_le_mul_right _ hm
    rw [← r,rotate]
    simpa using sum_le_card_nsmul V _ m (fun i _ => t i)
  obtain ⟨p,hp,w⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  exact ⟨Equiv.ofBijective p ⟨hp,Finite.surjective_of_injective hp⟩,w⟩

theorem factorize (A : Board X) {m : ℕ} (h : Regular A m) : ∃ P, Factor A P := by
  induction m generalizing A with
  | zero =>
    refine ⟨∅,fun x => ⟨by rw [coe_empty];exact Set.injOn_empty _,?_⟩⟩
    rw [image_empty,card_eq_zero.mp (h.1 x)]
  | succ m ih =>
    obtain ⟨p,hp⟩ := match_board A (Nat.succ_pos _) h
    have sub (x) : single p x⊆A x := singleton_subset_iff.mpr (hp x)
    have hs : Regular A (1+m) := by rw [Nat.add_comm];exact h
    obtain ⟨Q,hQ⟩ := ih _ (rest_regular hs (singleton_reg p) sub)
    exact ⟨{p}∪Q,Factor.merge sub (singleton_works p) hQ⟩

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
variable {X : Type} {s : ℕ}
abbrev Settings (s : ℕ) := Fin 256 → Perm (Fin s)
set_option maxRecDepth 4096 in
noncomputable def shuffle (f : Band X s) (k : Settings s) : X → X :=
  extend f (fun z => f (z.1,k z.1 z.2)) id

set_option maxRecDepth 4096 in
lemma shuffle_in (f : Band X s) (k : Settings s) (i j) :
    shuffle f k (f (i,j))=f (i,k i j) :=
  f.injective.extend_apply _ _ _
variable [DecidableEq X]
set_option maxRecDepth 4096 in
lemma shuffle_out (f : Band X s) (k : Settings s) {x : X} (h : x∉zone f) :
    shuffle f k x=x := extend_apply' _ _ _ (mt zone_mem.mpr h)
set_option maxRecDepth 4096 in
lemma shuffle_inv (f : Band X s) (k : Settings s) (x : X) :
    shuffle f (fun i => (k i)⁻¹) (shuffle f k x) = x := by
  by_cases hx : x∈zone f
  · obtain ⟨⟨i,j⟩,rfl⟩ := zone_mem.mp hx
    rw [shuffle_in,shuffle_in];simp
  rw [shuffle_out _ _ hx,shuffle_out _ _ hx]

set_option maxRecDepth 4096 in
noncomputable def move (f : Band X s) (k : Settings s) : Perm X :=
  ⟨shuffle f k,shuffle f (fun i => (k i)⁻¹),shuffle_inv f k,
    by intro x;simpa using shuffle_inv f (fun i => (k i)⁻¹) x⟩

set_option maxRecDepth 4096 in
lemma move_injective (f : Band X s) : Injective (move f) := by
  intro k l h
  funext i;apply Equiv.ext;intro j
  have e : shuffle f k (f (i,j))=shuffle f l (f (i,j)) :=
    congrArg (fun p : Perm X => p (f (i,j))) h
  rw [shuffle_in,shuffle_in] at e
  exact (Prod.mk.inj (f.injective e)).2

set_option maxRecDepth 4096 in
lemma preserve {A : Board X} {f : Band X s} (h : Uniform f A)
    (k : Settings s) (x : X) : A (move f k x)=A x := by
  change A (shuffle f k x)=_
  by_cases hx : x∈zone f
  · obtain ⟨⟨i,j⟩,rfl⟩ := zone_mem.mp hx
    rw [shuffle_in];exact h _ _ _
  rw [shuffle_out _ _ hx]

variable [Fintype X]
set_option maxRecDepth 4096 in
lemma rearrange {A : Board X} {P : Rows X} (h : Factor A P)
    (u : Perm X) (hu : ∀ x, A (u x)=A x) :
    Factor A (P.image fun p => p*u) := by
  intro x
  constructor
  · intro a ha b hb e
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    rw [(h (u x)).1 hp hq e]
  rw [image_image]
  exact ((h (u x)).2.trans (hu x))

set_option maxRecDepth 4096 in
theorem regular_avoid [Nonempty X] {A : Board X} {f : Band X s} {m : ℕ}
    (h : Regular A m) (hf : Uniform f A) (G : Rows X)
    (hsize : m*G.card < s.factorial^256) :
    ∃ P : Rows X, Factor A P ∧ Disjoint P G := by
  obtain ⟨P,hP⟩ := factorize _ h
  let good := (univ : Finset (Settings s)).image (move f)
  let bad := (P ×ˢ G).image (fun z => z.1⁻¹*z.2)
  have hg : good.card = s.factorial^256 := by
    rw [show good=univ.image (move f) from rfl,card_image_of_injective _ (move_injective f)]
    simp [Settings,Fintype.card_perm]
  have hb : bad.card ≤ m*G.card := by
    apply le_trans card_image_le
    rw [card_product,hP.card h]
  obtain ⟨u,hu,hn⟩ := exists_mem_notMem_of_card_lt_card (hb.trans_lt (hsize.trans_eq hg.symm))
  obtain ⟨k,_,rfl⟩ := mem_image.mp hu
  refine ⟨_,rearrange hP _ (preserve hf k),disjoint_left.mpr ?_⟩
  intro p hp he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  exact hn (mem_image.mpr ⟨(a,a*move f k),mem_product.mpr ⟨ha,he⟩,inv_mul_cancel_left _ _⟩)

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

lemma eight_factorial (s : ℕ) : s^s ≤ s.factorial*8^s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases z : s≤1
    · have h : s=0 ∨ s=1 := by omega
      rcases h with rfl|rfl <;> decide
    let t := (s+1)/2
    have ht : t<s := by unfold t;omega
    have e := ih t ht
    have h1 : s^s ≤ (2*t)^s := Nat.pow_le_pow_left (by unfold t;omega) _
    have h2 : t.factorial*t^(s-t)≤ s.factorial :=
      Nat.factorial_mul_pow_sub_le_factorial ht.le
    have p : 2^s*(8:ℕ)^t ≤ 8^s := by
      rw [show 8=(2:ℕ)^3 by decide,← pow_mul,← pow_mul,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold t;omega
    apply h1.trans
    rw [mul_pow,show t^s=t^t*t^(s-t) by rw [← pow_add,Nat.add_sub_of_le ht.le]]
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ e)).trans
    apply le_trans _ (Nat.mul_le_mul h2 p)
    exact le_of_eq (by ring)

lemma one_chunk (n s : ℕ) (h : 2^64 ≤ n) (hs : n≤1024*s) :
    n^(51*s) ≤ s.factorial^64 := by
  have hn : 0<n := by omega
  have a : n^51 * ((8*1024:ℕ)^64) ≤ n^64 := by
    have b := Nat.pow_le_pow_left h 13
    rw [show (8*1024:ℕ)^64 = (2^64)^13 by decide]
    apply (Nat.mul_le_mul_left _ b).trans
    exact le_of_eq (pow_add n 51 13).symm
  have w := a.trans (Nat.pow_le_pow_left hs 64)
  have x : n^51*8^64≤ s^64 := by
    rw [mul_pow,mul_pow,← mul_assoc,mul_comm (1024^64)] at w
    exact Nat.le_of_mul_le_mul_right w (by exact Nat.pow_pos (by decide))
  have y := Nat.pow_le_pow_left x s
  rw [mul_pow,← pow_mul n,← pow_mul 8,← pow_mul s] at y
  have z := Nat.pow_le_pow_left (eight_factorial s) 64
  rw [mul_pow,← pow_mul,← pow_mul 8,Nat.mul_comm s 64] at z
  exact Nat.le_of_mul_le_mul_right (y.trans z) (Nat.pow_pos (by decide))

theorem plenty (n : ℕ) (h : 2^64≤n) :
    n*(n^64*n^(n/4)) < (n/768).factorial^256 := by
  let s := n/768
  have up : n ≤ 1024*s := by unfold s;omega
  have ht : (n/4+65) * 64 < 51*s*256 := by unfold s;omega
  have h1 : (n*(n^64*n^(n/4)))^64 < (s.factorial^256)^64 := by
    rw [← pow_add,← pow_succ',← pow_mul,show 64+n/4+1=n/4+65 by omega]
    apply lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega : 1<n) ht)
    rw [pow_mul n (51*s),← pow_mul s.factorial,mul_comm 256 64,pow_mul s.factorial 64]
    exact Nat.pow_le_pow_left (one_chunk n s h up) _
  by_contra hh
  exact (Nat.not_le_of_lt h1) (Nat.pow_le_pow_left (Nat.le_of_not_gt hh) _)

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
variable {X : Type} [DecidableEq X] [Fintype X]
set_option maxRecDepth 4096 in
lemma two_bands {s : ℕ} (h : 512*s ≤ Fintype.card X) :
    ∃ f g : Band X s, Disjoint (zone f) (zone g) := by
  have w : Fintype.card (Bool × Fin 256 × Fin s) ≤ Fintype.card X := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨z⟩ := Function.Embedding.nonempty_of_card_le w
  let f := fun b : Bool => (⟨fun x => z (b,x),fun _ _ h => (Prod.mk.inj (z.injective h)).2⟩ : Band X s)
  refine ⟨f false,f true,disjoint_left.mpr ?_⟩
  intro x hx hy
  obtain ⟨i,rfl⟩ := (zone_mem (f:=f false)).mp hx
  obtain ⟨j,e⟩ := (zone_mem (f:=f true)).mp hy
  have b : true=false := (Prod.mk.inj (z.injective e)).1
  contradiction

set_option maxRecDepth 4096 in
theorem dense_factor (A : Board X) {m : ℕ} (ha : Regular A m)
    (hn : Fintype.card X ≤ m+10) (h : 2^64 ≤ Fintype.card X)
    (G : Rows X) (hg : G.card ≤ (Fintype.card X)^64 * (Fintype.card X)^(Fintype.card X/4)) :
    ∃ P, Factor A P ∧ Disjoint P G := by
  have hx : 0<Fintype.card X := by omega
  have hne := Fintype.card_pos_iff.mp hx
  obtain ⟨x⟩ := hne
  have : Nonempty X := ⟨x⟩
  have hm : m ≤ Fintype.card X := (ha.1 x).symm.le.trans (card_le_univ _)
  let s := Fintype.card X/768
  let d := m/2
  let e := m-d
  have eq : d+e=m := by unfold d e;omega
  have a : Regular A (d+e) := by rw [eq];exact ha
  have hde : d≤e ∧ e≤d+1 := by unfold e d;omega
  have hs : 768*s ≤ Fintype.card X := by unfold s;omega
  obtain ⟨f,g,dis⟩ := two_bands (X:=X) (by omega : 512*s ≤ Fintype.card X)
  obtain ⟨H,hH,sub,u,v⟩ := split_boards f g dis a hde.1 hde.2
    (by omega) (by omega) (by omega) hs
  have size (k) (hk : k≤ m) : k*G.card < s.factorial^256 :=
    lt_of_le_of_lt (Nat.mul_le_mul (hk.trans hm) hg) (plenty _ h)
  obtain ⟨P,hP,gP⟩ := regular_avoid hH u G (size d (by omega))
  obtain ⟨Q,hQ,gQ⟩ := regular_avoid (rest_regular a hH sub) v G (size e (by omega))
  exact ⟨P∪Q,Factor.merge sub hP hQ,disjoint_union_left.mpr ⟨gP,gQ⟩⟩

set_option maxRecDepth 4096 in
lemma Factor.regular {A : Board X} {P : Rows X} (hp : Factor A P) :
    Regular A P.card := by
  constructor
  · intro x;rw [← (hp x).2]; exact card_image_iff.mpr (hp x).1
  intro y
  let f := fun p : Perm X => p.symm y
  unfold loadAt
  symm
  apply card_nbij f
  · intro p h
    exact mem_filter.mpr ⟨mem_univ _,by simpa [f] using hp.has h (f p)⟩
  · intro p h q g e
    have h1 : p (f p)=y := p.apply_symm_apply y
    have h2 : q (f q)=y := q.apply_symm_apply y
    rw [e] at h1
    exact (hp (f q)).1 h g (h1.trans h2.symm)
  · intro x h
    obtain ⟨p,⟨hm,he⟩,_⟩ := hp.choose (mem_filter.mp h).2
    exact ⟨p,hm,show p.symm y=x by rw [← he,Equiv.symm_apply_apply]⟩

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n
open Finset
variable {n : ℕ}
def offboard (n : ℕ) : Board (Fin n) := fun x => univ.erase x

lemma offboard_regular (n : ℕ) : Regular (offboard n) (n-1) := by
  constructor
  · intro x;rw [offboard,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  intro y
  have e : (univ.filter fun x => y∈offboard n x)=univ.erase y := by
    ext x;simp [offboard,ne_comm]
  rw [loadAt,e,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

lemma perfect_factor [NeZero n] {P : Rows (Fin n)} (h : Factor (offboard n) P) :
    IsPerfectSet n P := by
  refine ⟨?_,h.card (offboard_regular n),fun i j he => h.choose ?_⟩
  · intro p hp
    exact Set.mem_toFinset.mpr (show ∀ x,p x≠x from fun x =>
      (mem_erase.mp (h.has hp x)).1)
  · exact mem_erase.mpr ⟨he.symm,mem_univ _⟩

def Sparse (F : Rows (Fin n)) := ∀ p∈F,∀ q∈F,p≠q → ∀ x,p x≠q x

theorem fresh_extension (hn : 2^64 ≤ n)
    (F : Rows (Fin n)) (hf : F⊆D n) (hu : Sparse F) (hc : F.card≤9)
    (G : Rows (Fin n)) (hg : G.card≤n^64*n^(n/4)) :
    ∃ P, IsPerfectSet n P ∧ F⊆P ∧ Disjoint (P\F) G := by
  have : NeZero n := ⟨by omega⟩
  let E : Board (Fin n) := fun x => F.image (fun p => p x)
  have hE : Factor E F := by
    intro x;refine ⟨?_,rfl⟩
    intro p hp q hq e
    by_contra h;exact hu p hp q hq h x e
  have sub (x) : E x⊆offboard n x := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    have hder : ∀ i,p i≠i := Set.mem_toFinset.mp (hf hp)
    exact mem_erase.mpr ⟨hder _,mem_univ _⟩
  let m := n-1-F.card
  have h : Regular (offboard n) (F.card + m) := by
    rw [show F.card+m=n-1 by unfold m;omega]
    exact offboard_regular n
  obtain ⟨Q,hQ,dQ⟩ := dense_factor _ (rest_regular h hE.regular sub)
    (by rw [Fintype.card_fin];unfold m;omega)
    (by rw [Fintype.card_fin];exact hn) G (by rw [Fintype.card_fin];exact hg)
  refine ⟨F∪Q,perfect_factor (Factor.merge sub hE hQ),subset_union_left,?_⟩
  exact dQ.mono_left (fun x hx =>
    (mem_union.mp (mem_sdiff.mp hx).1).resolve_left (mem_sdiff.mp hx).2)

theorem fresh_audit :
    ∀ n : ℕ, 2^64 ≤ n →
      ∀ F : Finset (Equiv.Perm (Fin n)), F ⊆ (derangements (Fin n)).toFinset →
        (∀ p∈F, ∀ q∈F,p≠q → ∀ x,p x≠q x) → F.card≤9 →
      ∀ G : Finset (Equiv.Perm (Fin n)), G.card≤n^64*n^(n/4) →
        ∃ P : Finset (Equiv.Perm (Fin n)),
          (P ⊆ (derangements (Fin n)).toFinset ∧ P.card=n-1 ∧
            ∀ i j : Fin n, i≠j → ∃! p, p∈P ∧ p i=j) ∧ F⊆P ∧ Disjoint (P\F) G := by
  intro n;exact fresh_extension


end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
variable {X : Type} [DecidableEq X] [Fintype X]
def Near (f : X → X) := Fintype.card X ≤ (univ.image f).card+1
def Wrong (t : Perm X) (f : X → X) := univ.filter fun x => f x≠t x

lemma near_start (r : Perm X) : Near r := by
  unfold Near
  rw [card_image_of_injective _ r.injective,card_univ];omega

lemma near_next {f : X → X} {t : Perm X} (hf : Near f) (h : f≠⇑t) :
    ∃ x : X, f x≠t x ∧ Near (update f x (t x)) ∧
      (Wrong t (update f x (t x))).card < (Wrong t f).card := by
  let I := univ.image f
  have h0 : ∃ x, f x≠t x ∧ (I=univ ∨ t x∉I) := by
    by_cases q : I=univ
    · obtain ⟨x,hx⟩ := not_forall.mp (show ¬∀x, f x=t x from fun he => h (funext he))
      exact ⟨x,hx,Or.inl q⟩
    have ll : I.card < (univ : Finset X).card :=
      card_lt_card ⟨subset_univ _,fun hh => q (Subset.antisymm (subset_univ _) hh)⟩
    obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card ll
    obtain ⟨x,rfl⟩ := t.surjective y
    exact ⟨x,fun e => hy (e ▸ mem_image_of_mem f (mem_univ x)),Or.inr hy⟩
  obtain ⟨x,hx,q⟩ := h0
  let g := update f x (t x)
  have gx : g x=t x := update_self ..
  have gg (z) (hz : z≠x) : g z=f z := update_of_ne hz _ _
  refine ⟨x,hx,?_,?_⟩
  · have sub : insert (t x) I ⊆ insert (f x) (univ.image g) := by
      intro y hy;rcases mem_insert.mp hy with rfl|h1
      · exact mem_insert_of_mem (mem_image.mpr ⟨x,mem_univ _,gx⟩)
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h1
      by_cases e : z=x
      · rw [e];exact mem_insert_self ..
      exact mem_insert_of_mem (mem_image.mpr ⟨z,hz,gg z e⟩)
    have le := (card_le_card sub).trans (card_insert_le _ _)
    change Fintype.card X ≤ (univ.image g).card+1
    rcases q with q|q
    · rw [q,insert_eq_of_mem (mem_univ _),card_univ] at le;exact le
    rw [card_insert_of_notMem q] at le
    exact hf.trans le
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨a,b⟩ := mem_filter.mp hz
    have ne : z≠x := by rintro rfl;exact b gx
    exact mem_filter.mpr ⟨a,fun e => b ((gg z ne).trans e)⟩
  intro sub
  exact (mem_filter.mp (sub (show x∈Wrong t f from mem_filter.mpr ⟨mem_univ _,hx⟩))).2 gx

lemma avoid_marker {A : Board X} (h : Regular A 3) (f : X → X)
    (sub : ∀ x, f x∈A x) (hf : Near f) :
    ∃ p : Perm X, (∀ x,p x∈A x) ∧ (∀ x,p x≠f x) := by
  let B := fun x => (A x).erase (f x)
  have hb (x) : (B x).card=2 := by rw [show B x=(A x).erase _ from rfl,card_erase_of_mem (sub x),h.1]
  have hall (U : Finset X) : U.card ≤ (U.biUnion B).card := by
    let V := U.biUnion B
    have a : rect B U V=U.card*2 := by
      have l (x) (hx : x∈U) : (B x ∩ V).card=2 := by
        rw [inter_eq_left.mpr (subset_biUnion_of_mem B hx),hb]
      rw [rect,sum_congr rfl l,sum_const,smul_eq_mul]
    let W := univ.filter fun x => f x∈V
    have b : V.card≤W.card+1 := by
      have q : univ.image f ⊆ Vᶜ ∪ W.image f := by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        by_cases e : f x∈V
        · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hx,e⟩))
        exact mem_union_left _ (mem_compl.mpr e)
      have k := hf.trans (Nat.add_le_add_right ((card_le_card q).trans (card_union_le _ _)) 1)
      rw [card_compl] at k
      have := card_image_le (s:=W) (f:=f)
      have := card_le_univ V
      omega
    have c : rect B U V ≤ rect B univ V := by
      rw [rotate,rotate]
      exact sum_le_sum (fun y _ => load_le (subset_univ U) (fun x _ => Subset.refl _) y)
    have l (x) : (B x ∩ V).card + (if f x∈V then 1 else 0)=(A x ∩ V).card := by
      have k : B x ∩ V=(A x ∩ V).erase (f x) := by ext;simp [B]
      rw [k]
      by_cases hx : f x∈V
      · have m := mem_inter.mpr (And.intro (sub x) hx)
        rw [if_pos hx,card_erase_of_mem m];have := card_pos.mpr ⟨_,m⟩;omega
      rw [if_neg hx,erase_eq_of_notMem (fun e => hx (mem_inter.mp e).2),Nat.add_zero]
    have z : rect B univ V + W.card=V.card*3 := by
      have e : rect A univ V=V.card*3 := by
        rw [rotate,sum_congr rfl (fun y _ => h.2 y),sum_const,smul_eq_mul]
      rw [← e,show W=univ.filter (fun x => f x∈V) from rfl,card_filter,rect,rect,← sum_add_distrib]
      exact sum_congr rfl (fun x _ => l x)
    change U.card≤V.card;omega
  obtain ⟨p,hp,w⟩ := (all_card_le_biUnion_card_iff_existsInjective' B).mp hall
  exact ⟨Equiv.ofBijective p ⟨hp,Finite.surjective_of_injective hp⟩,
    fun x => (mem_erase.mp (w x)).2,fun x => (mem_erase.mp (w x)).1⟩

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
variable {X : Type} [DecidableEq X] [Fintype X]
abbrev Trade (X : Type) := Rows X × Rows X
abbrev Plan (X : Type) := List (Trade X)
def atom (P : Rows X) (p : Perm X) : ℕ := if p∈P then 1 else 0
def wt (P : Rows X) (p : Perm X) : ℤ := (atom P p:ℤ)
def tally (L : Plan X) (p : Perm X) : ℕ := (L.map fun a => atom a.1 p).sum
def back (L : Plan X) (p : Perm X) : ℕ := (L.map fun a => atom a.2 p).sum
def net (L : Plan X) (p : Perm X) : ℤ := (tally L p:ℤ) - back L p
def patchOf (P : Rows X) : Board X := fun x => P.image (fun p => p x)
def Allowed (B : Board X) (u : Trade X) :=
  ∃ A : Board X, (∀ x,A x⊆B x) ∧ Factor A u.1 ∧ Factor A u.2
def Acts (B : Board X) (k : ℕ) (v : Perm X→ℤ) :=
  ∃ L : Plan X, L.length≤k ∧ (∀ u∈L,Allowed B u ∧ u.1.card≤3) ∧ ∀ p,net L p=v p

lemma wt_join {P Q : Rows X} (h : Disjoint P Q) (p : Perm X) :
    wt (P∪Q) p=wt P p+wt Q p := by
  by_cases e : p∈P
  · simp [wt,atom,e,disjoint_left.mp h e]
  simp [wt,atom,e]

lemma Factor.restrict {A : Board X} {P Q : Rows X} (h : Factor A P) (s : Q⊆P) :
    Factor (patchOf Q) Q ∧ (∀ x,patchOf Q x⊆A x) ∧
    Factor (fun x => A x \ patchOf Q x) (P\Q) := by
  refine ⟨fun x => ⟨fun _ a _ b => (h x).1 (s a) (s b),rfl⟩,fun x => ?_,fun x => ⟨?_,?_⟩⟩
  · intro y hy;obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    exact h.has (s hp) x
  · exact fun _ a _ b => (h x).1 (mem_sdiff.mp a).1 (mem_sdiff.mp b).1
  ext y;constructor
  · intro hy;obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    refine mem_sdiff.mpr ⟨h.has (mem_sdiff.mp hp).1 x,?_⟩
    intro e;obtain ⟨q,hq,eq⟩ := mem_image.mp e
    exact (mem_sdiff.mp hp).2 (((h x).1 (s hq) (mem_sdiff.mp hp).1 eq) ▸ hq)
  intro hy;obtain ⟨p,⟨hp,rfl⟩,_⟩ := h.choose (mem_sdiff.mp hy).1
  exact mem_image.mpr ⟨p,mem_sdiff.mpr ⟨hp,fun e => (mem_sdiff.mp hy).2
    (mem_image_of_mem _ e)⟩,rfl⟩

lemma Acts.zero (B : Board X) (k : ℕ) (v : Perm X→ℤ) (h : ∀ p,v p=0) :
    Acts B k v := ⟨[],by simp,by simp,fun p => by simp [net,tally,back,h]⟩

lemma Acts.single {A B : Board X} {P Q : Rows X} (h : ∀ x,A x⊆B x)
    (hp : Factor A P) (hq : Factor A Q) (hs : P.card≤3) :
    Acts B 1 (fun p => wt P p - wt Q p) :=
  ⟨[(P,Q)],by simp,by simp only [List.mem_singleton];rintro _ rfl;exact ⟨⟨A,h,hp,hq⟩,hs⟩,
    fun p => by simp [net,wt,tally,back]⟩

lemma Acts.lift {B C : Board X} {v w : Perm X→ℤ} {k l : ℕ}
    (u : Acts B k v) (h : ∀ x,B x⊆C x) (le : k≤l) (e : ∀ p,v p=w p) :
    Acts C l w := by
  obtain ⟨L,hn,hh,hv⟩ := u
  refine ⟨L,hn.trans le,?_,fun p => (hv p).trans (e p)⟩
  intro a ha;obtain ⟨⟨A,s,i,o⟩,m⟩ := hh a ha
  exact ⟨⟨A,fun x => (s x).trans (h x),i,o⟩,m⟩

lemma Acts.plus {B : Board X} {v w z : Perm X→ℤ} {k l m : ℕ}
    (u : Acts B k v) (t : Acts B l w) (le : k+l≤ m) (e : ∀ p,v p+w p=z p) :
    Acts B m z := by
  obtain ⟨L,hl,ha,hv⟩ := u
  obtain ⟨R,hr,hb,hw⟩ := t
  refine ⟨L++R,by rw [List.length_append];omega,fun a h =>
    (List.mem_append.mp h).elim (ha a) (hb a),?_⟩
  intro p
  rw [← e p,← hv p,← hw p]
  simp only [net,tally,back,List.map_append,List.sum_append,Nat.cast_add];omega

variable [Nonempty X]
lemma change_rows {A : Board X} {P Q R : Rows X}
    (h : Factor A P) (s : Q⊆P) (m : Q.card≤3) (w : Factor (patchOf Q) R) :
    Factor A (R∪(P\Q)) ∧ Acts A 1 (fun p => wt P p - wt (R∪(P\Q)) p) := by
  obtain ⟨u,v,z⟩ := h.restrict s
  have d : Disjoint R (P\Q) := by
    obtain ⟨x⟩ := ‹Nonempty X›
    exact disjoint_left.mpr fun p hp hj => (mem_sdiff.mp (z.has hj x)).2 (w.has hp x)
  refine ⟨Factor.merge v w z,(Acts.single v u w m).lift (fun x => Subset.refl _) le_rfl ?_⟩
  intro p
  have eq : wt P p=wt Q p+wt (P\Q) p := by
    rw [← wt_join (show Disjoint Q (P\Q) from sdiff_disjoint.symm),union_comm,sdiff_union_of_subset s]
  rw [wt_join d,eq];omega

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
variable {X : Type} [DecidableEq X] [Fintype X] [Nonempty X]
def Rides (P : Rows X) (f : X→X) :=
  ∃ S⊆P,S.card=2 ∧ ∀ x,f x∈patchOf S x

lemma board_head {A : Board X} {k : ℕ} (h : Regular A (1+k))
    {p : Perm X} (hp : ∀ x,p x∈A x) :
    ∃ S : Rows X, S.card=k ∧ Factor A ({p}∪S) ∧
      ∀ x y,y∈A x → y≠p x → y∈patchOf S x := by
  have sub (x) : single p x⊆A x := singleton_subset_iff.mpr (hp x)
  have a := rest_regular h (singleton_reg p) sub
  obtain ⟨S,hS⟩ := factorize _ a
  refine ⟨S,hS.card a,Factor.merge sub (singleton_works p) hS,?_⟩
  intro x y hy hn
  unfold patchOf;rw [(hS x).2]
  exact mem_sdiff.mpr ⟨hy,fun e => hn (mem_singleton.mp e)⟩

lemma advance {P : Rows X} {A : Board X} {f : X→X} {x : X} {y : X}
    (h : Factor A P) (r : Rides P f) (hy : y∈A x)
    (hf : Near (update f x y)) :
    ∃ Q : Rows X, Factor A Q ∧ Rides Q (update f x y) ∧
      Acts A 1 (fun p => wt P p-wt Q p) := by
  obtain ⟨S,sub,cs,u⟩ := r
  obtain ⟨b,⟨hb,be⟩,_⟩ := h.choose hy
  have covered (T : Rows X) (a : S⊆T) (m : b∈T) (z) :
      update f x y z∈patchOf T z := by
    by_cases e : z=x
    · rw [e,update_self];exact mem_image.mpr ⟨b,m,be⟩
    rw [update_of_ne e]
    obtain ⟨p,hp,eq⟩ := mem_image.mp (u z)
    exact mem_image.mpr ⟨p,a hp,eq⟩
  by_cases e : b∈S
  · exact ⟨P,h,⟨S,sub,cs,covered S (Subset.refl _) e⟩,Acts.zero _ _ _ (fun p => sub_self _)⟩
  let T := insert b S
  have st : T⊆P := insert_subset hb sub
  have a : Regular (patchOf T) 3 := by
    have := (h.restrict st).1.regular
    rw [show T.card=3 by rw [show T=insert b S from rfl,card_insert_of_notMem e,cs]] at this
    exact this
  have u0 := covered T (subset_insert ..) (mem_insert_self ..)
  obtain ⟨c,hc,ne⟩ := avoid_marker a _ u0 hf
  obtain ⟨L,cl,zs,m⟩ := board_head (k:=2) a hc
  have t : T.card≤3 := by rw [show T=insert b S from rfl,card_insert_of_notMem e,cs]
  obtain ⟨hq,act⟩ := change_rows h st t zs
  exact ⟨_,hq,⟨L,subset_union_right.trans subset_union_left,cl,
    fun z => m z _ (u0 z) (ne z).symm⟩,act⟩

set_option maxHeartbeats 800000 in
lemma capture {A : Board X} (t : Perm X) (ht : ∀ x,t x∈A x) (k : ℕ)
    {P : Rows X} (h : Factor A P) {f : X→X} (hf : Near f)
    (r : Rides P f) (size : (Wrong t f).card≤k) :
    ∃ Q : Rows X, Factor A Q ∧ t∈Q ∧ Acts A (k+1) (fun p => wt P p-wt Q p) := by
  induction k using Nat.strong_induction_on generalizing P f with
  | h k ih =>
    by_cases e : f=⇑t
    · subst f
      obtain ⟨S,sub,cs,u⟩ := r
      have a := (h.restrict sub).1.regular
      rw [cs] at a
      obtain ⟨L,_,zs,_⟩ := board_head (k:=1) a u
      obtain ⟨hq,act⟩ := change_rows h sub (by omega) zs
      exact ⟨_,hq,mem_union_left _ (mem_union_left _ (mem_singleton_self _)),
        act.lift (fun x => Subset.refl _) (by omega) (fun _ => rfl)⟩
    obtain ⟨x,_,hn,hl⟩ := near_next hf e
    obtain ⟨Q,hQ,rQ,aQ⟩ := advance h r (ht x) hn
    obtain ⟨L,hL,mt,uL⟩ := ih (k-1) (by omega) hQ hn rQ (by omega)
    exact ⟨L,hL,mt,aQ.plus uL (by omega) (by intro p;omega)⟩

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
variable {X : Type} [DecidableEq X] [Fintype X] [Nonempty X]
theorem connect {k : ℕ} {A : Board X} (a : Regular A k)
    {P Q : Rows X} (hp : Factor A P) (hq : Factor A Q) :
    Acts A (k*(Fintype.card X+1)) (fun p => wt P p-wt Q p) := by
  induction k generalizing A P Q with
  | zero =>
    have cp := card_eq_zero.mp (hp.card a)
    have cq := card_eq_zero.mp (hq.card a)
    exact Acts.zero _ _ _ (fun p => by rw [cp,cq,sub_self])
  | succ k ih =>
    have cp := hp.card a
    have cq := hq.card a
    by_cases sm : P.card≤3
    · exact (Acts.single (fun x => Subset.refl _) hp hq sm).lift (fun x => Subset.refl _)
        (by rw [Nat.succ_mul];omega) (fun _ => rfl)
    obtain ⟨t,ht⟩ := card_pos.mp (show Q.card>0 by omega)
    obtain ⟨S,hs,cs⟩ := exists_subset_card_eq (by omega : 2≤P.card)
    obtain ⟨r,hr⟩ := card_pos.mp (show S.card>0 by omega)
    have rides : Rides P r := ⟨S,hs,cs,fun x => mem_image_of_mem _ hr⟩
    obtain ⟨R,hR,hrT,c⟩ := capture t (hq.has ht) (Fintype.card X) hp
      (near_start r) rides (card_le_univ _)
    have qr := singleton_subset_iff.mpr ht
    have rr := singleton_subset_iff.mpr hrT
    have ar : Regular (fun x => A x \ patchOf {t} x) k := by
      have z := (hq.restrict qr).2.2.regular
      rw [card_sdiff_of_subset qr,card_singleton,cq,Nat.succ_sub_one] at z
      exact z
    have fin := ih ar (hR.restrict rr).2.2 (hq.restrict qr).2.2
    have z := fin.lift (fun x => sdiff_subset (s:=A x) (t:=patchOf {t} x)) le_rfl (fun _ => rfl)
    refine c.plus z (by rw [Nat.succ_mul];omega) ?_
    intro p
    have h (T : Rows X) (s : {t}⊆T) : wt T p = wt {t} p +wt (T\{t}) p := by
      rw [← wt_join (show Disjoint ({t}:Rows X) (T\{t}) from sdiff_disjoint.symm),
        union_comm,sdiff_union_of_subset s]
    rw [h R rr,h Q qr];omega


end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
variable {X : Type} [DecidableEq X] [Fintype X]

def Flexible (U V : Finset X) (A G : Rows X) :=
    ∃ f : X→X, Set.InjOn f ↑U ∧ (∀ x∈U, f x∈V ∧ ∀ p∈A, p x≠f x) ∧
        ∀ p∈G, ∃ x∈U,p x≠f x

lemma free_hall (U V : Finset X) (A : Rows X) (e : U.card=V.card) (h : 2*A.card≤V.card) :
    Flexible U V A ∅ := by
  let N := fun x => if x∈U then V \ A.image (fun p => p x) else univ
  have hall (S : Finset X) : S.card≤(S.biUnion N).card := by
    by_cases s : S⊆U
    · by_cases z : S.card≤A.card
      · by_cases empty : S=∅
        · simp [empty]
        obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr empty
        apply le_trans _ (card_le_card (subset_biUnion_of_mem N hx))
        rw [show N x=V\A.image (fun p => p x) from if_pos (s hx)]
        have l := card_le_card_sdiff_add_card (s:=V) (t:=A.image (fun p => p x))
        have le : (A.image (fun p => p x)).card≤A.card := card_image_le
        omega
      have w : V⊆S.biUnion N := by
        intro y hy
        have l : (A.image (fun p => p.symm y)).card≤A.card := card_image_le
        obtain ⟨x,hx,ne⟩ := exists_mem_notMem_of_card_lt_card (l.trans_lt (Nat.lt_of_not_ge z))
        refine mem_biUnion.mpr ⟨x,hx,?_⟩
        rw [show N x=V\A.image (fun p => p x) from if_pos (s hx)]
        refine mem_sdiff.mpr ⟨hy,?_⟩
        intro bad;obtain ⟨p,hp,rfl⟩ := mem_image.mp bad
        exact ne (mem_image.mpr ⟨p,hp,p.symm_apply_apply x⟩)
      exact (card_le_card s).trans (e.le.trans (card_le_card w))
    obtain ⟨x,hx,ne⟩ := not_subset.mp s
    have l := subset_biUnion_of_mem N hx
    rw [show N x=univ from if_neg ne] at l
    exact card_le_card ((subset_univ S).trans l)
  obtain ⟨f,hf,g⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  refine ⟨f,hf.injOn,?_,by simp⟩
  intro x hx
  have t := g x
  rw [show N x=V\A.image (fun p => p x) from if_pos hx] at t
  exact ⟨(mem_sdiff.mp t).1,fun p hp eq =>
    (mem_sdiff.mp t).2 (mem_image.mpr ⟨p,hp,eq⟩)⟩

set_option maxHeartbeats 800000 in
lemma many_half (U V : Finset X) (A G : Rows X) (b k : ℕ) (e : U.card=V.card)
    (h : b+k+2*A.card≤V.card) (size : G.card<b^k) :
    Flexible U V A G := by
  induction k generalizing U V G with
  | zero =>
    rw [pow_zero] at size;rw [card_eq_zero.mp (by omega : G.card=0)]
    exact free_hall U V A e (by omega)
  | succ k ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : U.card>0)
    let W := V \ A.image (fun p => p x)
    have ll : b≤W.card := by
      have l := card_le_card_sdiff_add_card (s:=V) (t:=A.image (fun p => p x))
      have le : (A.image (fun p => p x)).card≤A.card := card_image_le
      unfold W;omega
    have pick : ∃ y∈W, (G.filter (fun p => p x=y)).card < b^k := by
      by_contra! bad
      have p : (∑ _∈W, b^k) ≤ ∑ y∈W,(G.filter (fun p => p x=y)).card :=
        sum_le_sum bad
      rw [sum_const,smul_eq_mul,sum_card_fiberwise_eq_card_filter G W (fun p => p x)] at p
      rw [pow_succ'] at size
      exact Nat.not_le_of_lt size ((Nat.mul_le_mul_right _ ll).trans
        (p.trans (card_filter_le ..)))
    obtain ⟨y,hy,py⟩ := pick
    have vy := (mem_sdiff.mp hy).1
    obtain ⟨f,inj,ok,av⟩ := ih (U.erase x) (V.erase y) _
      (by rw [card_erase_of_mem hx,card_erase_of_mem vy,e])
      (by rw [card_erase_of_mem vy];omega) py
    let g := update f x y
    have gx : g x=y := update_self ..
    have gn (z) (hz : z≠x) : g z=f z := update_of_ne hz _ _
    have ng (z) (hz : z∈U) (ne : z≠x) : g z≠g x := by
      rw [gx,gn z ne]
      exact (mem_erase.mp (ok z (mem_erase.mpr ⟨ne,hz⟩)).1).1
    refine ⟨g,?_,?_,?_⟩
    · intro u hu v hv eq
      by_cases a : u=x
      · subst u;exact Eq.symm (Classical.byContradiction (fun b => ng v hv b eq.symm))
      by_cases l : v=x
      · subst v;exact (ng u hu a eq).elim
      rw [gn u a,gn v l] at eq
      exact inj (mem_erase.mpr ⟨a,hu⟩) (mem_erase.mpr ⟨l,hv⟩) eq
    · intro u hu
      by_cases a : u=x
      · subst u;rw [gx]
        exact ⟨vy,fun p hp eq => (mem_sdiff.mp hy).2 (mem_image.mpr ⟨p,hp,eq⟩)⟩
      rw [gn u a]
      obtain ⟨l,m⟩ := ok u (mem_erase.mpr ⟨a,hu⟩)
      exact ⟨(mem_erase.mp l).2,m⟩
    intro p hp
    by_cases b : p x=y
    · obtain ⟨z,hz,nz⟩ := av p (mem_filter.mpr ⟨hp,b⟩)
      exact ⟨z,(mem_erase.mp hz).2,by rw [gn z (mem_erase.mp hz).1];exact nz⟩
    exact ⟨x,hx,by rw [gx];exact b⟩

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
variable {X : Type} [DecidableEq X] [Fintype X]
def Side (p : Perm X) (U : Finset X) (f : X→X) :=
  Set.InjOn f ↑U ∧ ∀ x∈U, f x∈U.image p
omit [Fintype X] in
lemma stays (p : Perm X) (U : Finset X) : Side p U p :=
  ⟨p.injective.injOn, fun _ h => mem_image_of_mem _ h⟩
lemma combine {p : Perm X} {U : Finset X} {f g : X→X} (hf : Side p U f)
    (hg : Side p Uᶜ g) : ∃ q : Perm X, (∀ x∈U, q x=f x) ∧ ∀ x∈Uᶜ,q x=g x := by
  let h := fun x => if x∈U then f x else g x
  have l (x) (hx : x∈U) : h x=f x := if_pos hx
  have r (x) (hx : x∈Uᶜ) : h x=g x := if_neg (mem_compl.mp hx)
  have neq (x y) (hx : x∈U) (hy : y∈Uᶜ) : h x≠h y := by
    obtain ⟨a,ha,ea⟩ := mem_image.mp (hf.2 x hx)
    obtain ⟨b,hb,eb⟩ := mem_image.mp (hg.2 y hy)
    rw [l _ hx,r _ hy,← ea,← eb]
    exact fun e => mem_compl.mp hb (p.injective e ▸ ha)
  have inj : Injective h := by
    intro x y e
    rcases em (x∈U) with hx|hx <;> rcases em (y∈U) with hy|hy
    · rw [l _ hx,l _ hy] at e;exact hf.1 hx hy e
    · exact (neq _ _ hx (mem_compl.mpr hy) e).elim
    · exact (neq _ _ hy (mem_compl.mpr hx) e.symm).elim
    have a := mem_compl.mpr hx;have b := mem_compl.mpr hy
    rw [r _ a,r _ b] at e;exact hg.1 a b e
  exact ⟨Equiv.ofBijective h ⟨inj,Finite.surjective_of_injective inj⟩,l,r⟩

lemma options (n : ℕ) (hn : 2^64 ≤ n) :
    n^64*n^(n/4)<(n/8)^(n/3) := by
  have upper : n≤16*(n/8) := by omega
  have a : n^60 * 16^64 ≤ n^64 := by
    rw [show (16:ℕ)^64=(2^64)^4 by decide]
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 4)).trans
    exact le_of_eq (pow_add n 60 4).symm
  have b := a.trans (Nat.pow_le_pow_left upper 64)
  rw [mul_pow,mul_comm (16^64)] at b
  have c := Nat.le_of_mul_le_mul_right b (Nat.pow_pos (by decide))
  have d : (n^64*n^(n/4))^64<((n/8)^(n/3))^64 := by
    rw [← pow_add,← pow_mul,← pow_mul,mul_comm (n/3) 64,pow_mul (n/8)]
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_left c (n/3))
    rw [← pow_mul];exact Nat.pow_lt_pow_right (by omega) (by omega)
  exact lt_of_not_ge fun e => Nat.not_le_of_lt d (Nat.pow_le_pow_left e _)

def Apart (p q : Perm X) := ∀ x,p x≠q x
lemma duo {p q : Perm X} (h : Apart p q) :
    Factor (fun x => {p x,q x}) {p,q} := by
  simpa [single] using (singleton_works p).join (singleton_works q)
    (fun x => by simp [single,h x])

lemma half_free (p : Perm X) (U : Finset X) (A G : Rows X)
    (hn : 2^64 ≤ Fintype.card X) (hu : Fintype.card X/2 ≤ U.card)
    (ha : A.card≤19) (hg : G.card≤(Fintype.card X)^64*(Fintype.card X)^(Fintype.card X/4)) :
    ∃ f : X→X,Side p U f ∧ (∀ x∈U, ∀ q∈A, q x≠f x) ∧ ∀ q∈G,∃ x∈U,q x≠f x := by
  have c := card_image_of_injective U p.injective
  obtain ⟨f,inj,ok,good⟩ := many_half U (U.image p) A G _ _ c.symm
    (by rw [c];omega) (hg.trans_lt (options _ hn))
  exact ⟨f,⟨inj,fun x hx => (ok x hx).1⟩,fun x hx => (ok x hx).2,good⟩

theorem relay (p : Perm X) (A G : Rows X) (hp : p∈A)
    (hn : 2^64 ≤ Fintype.card X)
    (ha : A.card≤19) (hg : G.card≤(Fintype.card X)^64*(Fintype.card X)^(Fintype.card X/4)) :
    ∃ z v w : Perm X, (∀ q∈A,Apart q z) ∧ Disjoint ({z,v,w}:Rows X) G ∧
      z≠v ∧ z≠w ∧ v≠w ∧ Factor (fun x => {p x,z x}) {v,w} := by
  obtain ⟨U,_,cu⟩ := exists_subset_card_eq (s:=(univ : Finset X))
    (by rw [card_univ];omega : Fintype.card X/2 ≤ univ.card)
  obtain ⟨f,hf,nf,ef⟩ := half_free p U A G hn cu.ge ha hg
  obtain ⟨g,hg',ng,eg⟩ := half_free p Uᶜ A G hn (by rw [card_compl];omega) ha hg
  obtain ⟨z,zf,zg⟩ := combine hf hg'
  obtain ⟨v,vp,vg⟩ := combine (stays p U) hg'
  obtain ⟨w,wf,wp⟩ := combine hf (stays p Uᶜ)
  obtain ⟨x,hx⟩ := card_pos.mp (show U.card>0 by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show Uᶜ.card>0 by rw [card_compl];omega)
  have l (a : Perm X) (he : ∀ i∈U,a i=f i) : a∉G := by
    intro h;obtain ⟨i,hi,ne⟩ := ef a h;exact ne (he i hi)
  have r : v∉G := by
    intro h;obtain ⟨i,hi,ne⟩ := eg v h;exact ne (vg i hi)
  have d (q) (hq : q∈A) (i) : q i≠z i := by
    by_cases a : i∈U
    · rw [zf _ a];exact nf _ a _ hq
    rw [zg _ (mem_compl.mpr a)];exact ng _ (mem_compl.mpr a) _ hq
  have vv : v x≠w x := by rw [vp x hx,wf x hx];exact nf x hx p hp
  refine ⟨z,v,w,d,by simp [l z zf,l w wf,r],?_,?_,fun e => vv (congrArg (fun a : Perm X => a x) e),?_⟩
  · intro e;apply d p hp x;rw [e,vp x hx]
  · intro e;apply d p hp y;rw [e,wp y hy]
  have a : Apart v w := by
    intro i
    by_cases e : i∈U
    · rw [vp i e,wf i e];exact nf i e p hp
    have h := mem_compl.mpr e
    rw [vg i h,wp i h];exact (ng i h p hp).symm
  have eq : (fun i => ({v i,w i}:Finset X))=(fun i => {p i,z i}) := by
    funext i
    by_cases e : i∈U
    · rw [vp i e,wf i e,zf i e]
    have h := mem_compl.mpr e
    rw [vg i h,wp i h,zg i h,pair_comm]
  rw [← eq];exact duo a

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n
variable {n : ℕ}
abbrev Row (n : ℕ) := Perm (Fin n)
def Good (p : Row n) := ∀ x,p x≠x
def SamePair (a b c d : Row n) := ∀ x,(a x=c x ∧ b x=d x) ∨ (a x=d x ∧ b x=c x)
def one (a p : Row n) : ℤ := wt {a} p

lemma simple_pair [NeZero n] {a b c d : Row n} (ha : Good a) (hb : Good b)
    (h : Apart a b) (e : SamePair a b c d) :
    Acts (offboard n) 1 (fun p => one a p+one b p-one c p-one d p) := by
  have u : Apart c d := by
    intro x;have z := h x;rcases e x with ⟨l,r⟩|⟨l,r⟩ <;> grind
  have m : (fun x => ({c x,d x}: Finset (Fin n))) = (fun x => {a x,b x}) := by
    funext x;rcases e x with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r]
    rw [l,r,pair_comm]
  have q := duo u;rw [m] at q
  have sub (x) : ({a x,b x}: Finset (Fin n))⊆offboard n x := by
    intro y hy;rcases mem_insert.mp hy with rfl|m
    · exact mem_erase.mpr ⟨ha x,mem_univ _⟩
    rw [mem_singleton.mp m];exact mem_erase.mpr ⟨hb x,mem_univ _⟩
  have ne (f g : Row n) (s : Apart f g) : f≠g := by
    intro e;subst g;exact s 0 rfl
  refine (Acts.single sub (duo h) q (by simp [ne _ _ h])).lift
    (fun x => Subset.refl _) le_rfl ?_
  intro p
  have t (f g : Row n) (s : Apart f g) : wt {f,g} p=one f p+one g p := by
    simpa [one] using wt_join (show Disjoint ({f}:Rows (Fin n)) {g} by simp [ne _ _ s]) p
  rw [t _ _ h,t _ _ u];omega

set_option maxHeartbeats 800000 in
lemma two_small (hn : 2^64≤n) {a b c d : Row n} (ha : Good a) (hb : Good b)
    (hc : Good c) (e : SamePair a b c d) (hl : (Wrong c a).card≤n/2) :
    Acts (offboard n) 2 (fun p => one a p+one b p-one c p-one d p) := by
  have : NeZero n := ⟨by omega⟩
  let L := Wrong c a
  let E := ({(1:Row n),a,b}:Rows (Fin n))
  have ce : E.card≤3 := by
    have l := card_insert_le (1:Row n) {a,b}
    have r := card_insert_le a {b}
    rw [card_singleton] at r;unfold E;omega
  have cl : Lᶜ.card≥n/2 := by
    rw [card_compl,Fintype.card_fin];unfold L;omega
  have z (x) (hx : x∈Lᶜ) : a x=c x ∧ b x=d x := by
    have k : a x=c x := by
      by_contra h;exact mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    rcases e x with h|⟨r,s⟩
    · exact h
    exact ⟨k,s.trans (k.symm.trans r)⟩
  have m : Lᶜ.image a=Lᶜ.image c := image_congr (fun x hx => (z x hx).1)
  obtain ⟨w,iw,hw,_⟩ := free_hall Lᶜ (Lᶜ.image a) E
    (card_image_of_injective _ a.injective).symm (by rw [card_image_of_injective _ a.injective];omega)
  have sc : Side c Lᶜ w := ⟨iw, fun x hx => by rw [← m]; exact (hw x hx).1⟩
  have sa : Side a Lᶜ w := ⟨iw, fun x hx => (hw x hx).1⟩
  obtain ⟨u,uc,uw⟩ := combine (stays c L) sc
  obtain ⟨v,va,vw⟩ := combine (stays a L) sa
  have g (f p : Row n) (hp : Good p) (l : ∀ x∈L,f x=p x)
      (r : ∀ x∈Lᶜ,f x=w x) : Good f := by
    intro x
    by_cases h : x∈L
    · rw [l x h];exact hp x
    have y := mem_compl.mpr h
    rw [r x y];exact ((hw x y).2 1 (by simp [E])).symm
  have prop (x) : (a x≠u x ∧ b x≠v x) ∧
      ((a x=c x ∧ u x=v x) ∨ (a x=v x ∧ u x=c x)) ∧
      ((b x=d x ∧ v x=u x) ∨ (b x=u x ∧ v x=d x)) := by
    by_cases h : x∈L
    · have l : a x≠c x := (mem_filter.mp h).2
      rw [uc x h,va x h]
      rcases e x with t|⟨r,s⟩
      · exact (l t.1).elim
      exact ⟨⟨l,fun he => l (he.symm.trans s)⟩,Or.inr ⟨rfl,rfl⟩,Or.inr ⟨s,r⟩⟩
    have y := mem_compl.mpr h
    rw [uw x y,vw x y]
    exact ⟨⟨(hw x y).2 a (by simp [E]),(hw x y).2 b (by simp [E])⟩,
      Or.inl ⟨(z x y).1,rfl⟩,Or.inl ⟨(z x y).2,rfl⟩⟩
  have h1 := simple_pair (c:=c) (d:=v) ha (g u c hc uc uw)
    (fun x => (prop x).1.1) (fun x => (prop x).2.1)
  have h2 := simple_pair (c:=d) (d:=u) hb (g v a ha va vw)
    (fun x => (prop x).1.2) (fun x => (prop x).2.2)
  exact h1.plus h2 le_rfl (by intro p;omega)

theorem two_switch (hn : 2^64≤n) {a b c d : Row n} (ha : Good a) (hb : Good b)
    (hc : Good c) (hd : Good d) (e : SamePair a b c d) :
    Acts (offboard n) 2 (fun p => one a p+one b p-one c p-one d p) := by
  by_cases h : (Wrong c a).card≤n/2
  · exact two_small hn ha hb hc e h
  have dis : Disjoint (Wrong c a) (Wrong d a) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (e x).elim (fun k => (mem_filter.mp hx).2 k.1) (fun k => (mem_filter.mp hy).2 k.1)
  have l := card_le_univ (Wrong c a ∪ Wrong d a)
  rw [card_union_of_disjoint dis,Fintype.card_fin] at l
  have z := two_small (d:=c) hn ha hb hd (fun x => (e x).symm) (by omega)
  exact z.lift (fun x => Subset.refl _) le_rfl (by intro p;omega)

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n
variable {n : ℕ}
def mult (Z : Rows (Fin n)) (x y : Fin n) := (Z.filter fun p => p x=y).card
def bit (p : Row n) (x y : Fin n) : ℕ := if p x=y then 1 else 0

lemma mult_dis {P Q : Rows (Fin n)} (d : Disjoint P Q) (x y) :
    mult (P∪Q) x y=mult P x y+mult Q x y := by
  unfold mult;rw [filter_union,card_union_of_disjoint (d.mono (filter_subset ..) (filter_subset ..))]
lemma mult_ins {P : Rows (Fin n)} {a : Row n} (u : a∉P) (x y) :
    mult (insert a P) x y=bit a x y+mult P x y := by
  unfold mult bit;rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun e => u (mem_filter.mp e).1),add_comm]
  simp
lemma wt_ins {P : Rows (Fin n)} {a : Row n} (u : a∉P) (p) :
    wt (insert a P) p=one a p+wt P p := by
  simpa [one] using wt_join (show Disjoint ({a}:Rows (Fin n)) P by simp [u]) p
lemma missing (hn : 2^64≤n) (P : Rows (Fin n)) (hs : P⊆D n) (hc : P.card=n-2)
    (hu : ∀ x y,x≠y → mult P x y≤1) :
    ∃ c : Row n,Good c ∧ c∉P ∧ Factor (offboard n) (insert c P) ∧
      ∀ x y,x≠y → bit c x y+mult P x y=1 := by
  have h : Factor (patchOf P) P := by
    intro x;refine ⟨?_,rfl⟩
    intro p hp q hq eq
    have g : Good p := Set.mem_toFinset.mp (hs hp)
    exact card_le_one_iff.mp (hu x (p x) (g x).symm)
      (mem_filter.mpr ⟨hp,rfl⟩) (mem_filter.mpr ⟨hq,eq.symm⟩)
  have sub (x) : patchOf P x⊆offboard n x := by
    intro y hy;obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    have g : Good p := Set.mem_toFinset.mp (hs hp)
    exact mem_erase.mpr ⟨g x,mem_univ _⟩
  have b : Regular (offboard n) (P.card+1) := by
    rw [show P.card+1=n-1 by omega];exact offboard_regular _
  obtain ⟨c,w⟩ := match_board _ (by decide : 0<1) (rest_regular b h.regular sub)
  have g : Good c := fun x => (mem_erase.mp (mem_sdiff.mp (w x)).1).1
  obtain ⟨x⟩ := Fin.pos_iff_nonempty.mp (show 0<n by omega)
  have ne : c∉P := fun e => (mem_sdiff.mp (w x)).2 (h.has e x)
  have j : Factor (offboard n) (insert c P) := by
    have t := h.join (singleton_works c) (fun z => by
      simp [single,(mem_sdiff.mp (w z)).2])
    have a : (fun z => patchOf P z∪single c z) = offboard n := by
      funext z
      apply eq_of_subset_of_card_le (union_subset (sub z)
        (singleton_subset_iff.mpr (mem_sdiff.mp (w z)).1))
      rw [b.1,card_union_of_disjoint (by simp [(mem_sdiff.mp (w z)).2]),
        h.regular.1,card_singleton]
    rw [a,union_comm] at t;simpa using t
  refine ⟨c,g,ne,j,fun i y he => ?_⟩
  rw [← mult_ins ne]
  apply card_eq_one_iff_existsUnique.mpr
  simp only [mem_filter];exact j.choose (mem_erase.mpr ⟨he.symm,mem_univ _⟩)

lemma infer_pair {a b c d : Row n} (g : Good a) (h : Good b)
    (w : ∀ x y,x≠y → bit a x y+bit b x y=bit c x y+bit d x y) :
    SamePair a b c d := by
  intro x
  have l := w x (a x) (g x).symm
  have r := w x (b x) (h x).symm
  unfold bit at l r
  by_cases eq : a x=b x
  · rw [eq] at l ⊢
    simp only [if_true] at l
    split_ifs at l <;> omega
  have ne := Ne.symm eq
  simp only [if_true,if_neg ne,if_neg eq] at l r
  split_ifs at l r <;> omega

set_option maxHeartbeats 1100000 in
theorem boundary (hn : 2^64≤n) (Z : Rows (Fin n)) (hz : Z⊆D n)
    (hc : Z.card=(n-1)*2) (h2 : ∀ x y,x≠y → mult Z x y=2)
    (U : Rows (Fin n)) (su : U⊆Z) (cu : U.card=n-1)
    (a : Row n) (au : a∈U) (b : Row n) (bv : b∈Z\U)
    (h : ∀ x y,x≠y → mult (U.erase a) x y≤1 ∧ mult ((Z\U).erase b) x y≤1)
    (Q R : Rows (Fin n)) (dq : Disjoint Q R)
    (hq : Factor (offboard n) Q) (hr : Factor (offboard n) R) :
    Acts (offboard n) (2*n^2) (fun p => wt Z p - wt (Q∪R) p) := by
  have : NeZero n := ⟨by omega⟩
  let V := Z\U
  have av : a∉U.erase a := by simp
  have bp : b∉V.erase b := by simp
  have uv : U∪V=Z := by rw [union_comm];exact sdiff_union_of_subset su
  have du : Disjoint U V := sdiff_disjoint.symm
  obtain ⟨c,gc,nc,fc,ec⟩ := missing hn (U.erase a) (((erase_subset ..).trans su).trans hz)
    (by rw [card_erase_of_mem au];omega) (fun x y ne => (h x y ne).1)
  obtain ⟨d,gd,nd,fd,ed⟩ := missing hn (V.erase b) (((erase_subset ..).trans sdiff_subset).trans hz)
    (by rw [card_erase_of_mem bv,show V.card=Z.card-U.card from card_sdiff_of_subset su];omega)
    (fun x y ne => (h x y ne).2)
  have ga : Good a := Set.mem_toFinset.mp (hz (su au))
  have gb : Good b := Set.mem_toFinset.mp (hz (mem_sdiff.mp bv).1)
  have e := infer_pair (c:=c) (d:=d) ga gb (by
    intro x y ne
    have l := h2 x y ne
    rw [← uv,mult_dis du,← insert_erase au,← insert_erase (show b∈V from bv),mult_ins av,mult_ins bp] at l
    have := ec x y ne;have := ed x y ne;omega)
  have m := two_switch hn ga gb gc gd e
  have u := connect (offboard_regular n) fc hq
  have v := connect (offboard_regular n) fd hr
  have t := u.plus v le_rfl (fun p => rfl)
  refine m.plus t ?_ ?_
  · rw [Fintype.card_fin]
    have w : (n-1)*(n+1)+1=n^2 := by
      have eq : n=n-1+1 := by omega
      calc
        _ = (n-1)*((n-1+1)+1)+1 := by congr 3
        _ = (n-1+1)^2 := by ring
        _ = n^2 := by rw [← eq]
    omega
  intro p
  have wu := wt_ins av p;rw [insert_erase au] at wu
  have wv := wt_ins bp p;rw [insert_erase (show b∈V from bv)] at wv
  have wz := wt_join du p;rw [uv] at wz
  rw [wt_ins nc,wt_ins nd,wt_join dq];omega

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
variable {n : ℕ} [NeZero n]
abbrev Pool (n : ℕ) := Rows (Fin n)
abbrev Event (n : ℕ) := Trade (Fin n)
abbrev Logbook (n : ℕ) := Plan (Fin n)
def Legal (R : Pool n) (a : Event n) := Allowed (offboard n) a ∧
    a.1.card + (a.1∩R).card + (a.2∩R).card ≤ 9

lemma Allowed.size {a : Event n} (h : Allowed (offboard n) a) : a.1.card=a.2.card := by
  obtain ⟨B,_,u,v⟩ := h;exact u.card v.regular
lemma Legal.rev {R : Pool n} {a : Event n} (h : Legal R a) : Legal R a.swap := by
  have sz := h.1.size
  obtain ⟨⟨B,u,v,w⟩,m⟩ := h
  exact ⟨⟨B,u,w,v⟩,by simp only [Prod.fst_swap,Prod.snd_swap];omega⟩
omit [NeZero n] in
lemma Legal.loop {R : Pool n} {a : Event n} (h : Legal R a) {p : Row n}
    (l : p∈a.1) (r : p∈a.2) : Legal R (a.1.erase p,a.2.erase p) := by
  obtain ⟨⟨B,s,u,v⟩,m⟩ := h
  have i := (u.restrict (singleton_subset_iff.mpr l)).2.2
  have o := (v.restrict (singleton_subset_iff.mpr r)).2.2
  rw [sdiff_singleton_eq_erase] at i o
  refine ⟨⟨_,fun x => sdiff_subset.trans (s x),i,o⟩,?_⟩
  simp only
  exact le_trans (Nat.add_le_add (Nat.add_le_add (card_le_card (erase_subset ..))
    (card_le_card (inter_subset_inter_right (erase_subset ..))))
    (card_le_card (inter_subset_inter_right (erase_subset ..)))) m

def change (a : Event n) (p z v w : Row n) : Event n :=
  ({v,w}∪a.1.erase p,insert z a.2)

set_option maxHeartbeats 700000 in
lemma Legal.adjust {R : Pool n} {a : Event n} (h : Legal R a) {p z v w : Row n}
    (l : p∈a.1) (pr : p∈R) (nz : z∉R) (nv : v∉R) (nw : w∉R)
    (gz : Good z) (az : ∀ q∈a.1,Apart q z)
    (fac : Factor (fun x => {p x,z x}) {v,w}) : Legal R (change a p z v w) := by
  obtain ⟨⟨B,s,u,o⟩,m⟩ := h
  have no (x) : z x∉B x := by
    intro e;obtain ⟨q,⟨hq,eq⟩,_⟩ := u.choose e
    exact az q hq x eq
  have dz (x) : Disjoint (single z x) (B x) := by simp [single,no x]
  have i := (singleton_works z).join u dz
  have j := (singleton_works z).join o dz
  rw [singleton_union] at i j
  have ss : ({p,z}:Pool n)⊆insert z a.1 := by simp [insert_subset,l]
  obtain ⟨_,b,y⟩ := i.restrict ss
  have eq : patchOf ({p,z}:Pool n)=(fun x => ({p x,z x}:Finset (Fin n))) := by
    funext x;simp [patchOf]
  rw [eq] at b y
  have y1 : (insert z a.1)\({p,z}:Pool n)=a.1.erase p := by
    have nza : z∉a.1 := fun e => az z e 0 rfl
    ext t;simp;grind
  rw [y1] at y
  refine ⟨⟨_,fun x => union_subset (singleton_subset_iff.mpr
    (mem_erase.mpr ⟨gz x,mem_univ _⟩)) (s x),Factor.merge b fac y,j⟩,?_⟩
  have e1 : ({v,w}∪a.1.erase p)∩R=(a.1∩R).erase p := by ext q;simp;grind
  have e2 : (insert z a.2)∩R=a.2∩R := by ext q;simp;grind
  have c1 : ({v,w}:Pool n).card≤2 := by
    have k := card_insert_le v {w};rw [card_singleton] at k;exact k
  have c2 := card_union_le ({v,w}:Pool n) (a.1.erase p)
  rw [card_erase_of_mem l] at c2
  unfold change;simp only
  rw [e1,e2,card_erase_of_mem (mem_inter.mpr ⟨l,pr⟩)]
  have := card_pos.mpr ⟨p,l⟩;have := card_pos.mpr ⟨p,mem_inter.mpr ⟨l,pr⟩⟩
  omega

omit [NeZero n] in
lemma atom_erase {P : Pool n} {p} (l : p∈P) (q : Row n) :
    atom (P.erase p) q + atom {p} q=atom P q := by
  by_cases e : q=p
  · subst q;simp [atom,l]
  simp [atom,e]

omit [NeZero n] in
lemma changed {a : Event n} {p z v w : Row n} (l : p∈a.1)
    (u : v∉a.1) (d : w∉a.1) (r : z∉a.2) (q : Row n) :
    atom (change a p z v w).1 q+atom {p} q=atom a.1 q+atom {v,w} q ∧
    atom (change a p z v w).2 q=atom a.2 q+atom {z} q := by
  have s := atom_erase l q
  by_cases e : q=v
  · subst q;simp [change,atom,u] at *;grind
  by_cases f : q=w
  · subst q;simp [change,atom,d] at *;grind
  by_cases g : q=z
  · subst q;simp [change,atom,e,f,r] at *;omega
  simp [change,atom,e,f,g] at *;omega

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
variable {n : ℕ}
def listed : Logbook n→Pool n
| [] => ∅
| a::L => a.1∪(a.2∪listed L)
@[simp] lemma tally_cons (a : Event n) (L : Logbook n) (p : Row n) :
    tally (a::L) p=atom a.1 p+tally L p := by simp [tally]
@[simp] lemma back_cons (a : Event n) (L : Logbook n) (p : Row n) :
    back (a::L) p=atom a.2 p+back L p := by simp [back]
@[simp] lemma tally_empty (p : Row n) : tally [] p=0 := rfl
@[simp] lemma back_empty (p : Row n) : back [] p=0 := rfl
lemma atom_le (S : Pool n) (p) : atom S p≤1 := by unfold atom;split <;> omega
lemma not_listed {L : Logbook n} {p} : p∉listed L ↔ tally L p=0 ∧ back L p=0 := by
  induction L with
  | nil => simp [listed]
  | cons a L ih => simp [listed,ih,atom];tauto
lemma hit {L : Logbook n} {p} :
    (0<tally L p ↔ ∃ a∈L,p∈a.1) ∧ (0<back L p ↔ ∃ a∈L,p∈a.2) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [tally_cons,back_cons,List.mem_cons]
    simp [atom];grind
lemma pull {a : Event n} {L : Logbook n} (h : a∈L) :
    ∃ M : Logbook n, M.length+1=L.length ∧ (∀ b∈M,b∈L) ∧
      ∀ p, tally L p=atom a.1 p+tally M p ∧ back L p=atom a.2 p+back M p := by
  induction L with
  | nil => simp at h
  | cons b L ih =>
    rcases List.mem_cons.mp h with e|e
    · subst b;exact ⟨L,rfl,fun _ q => List.mem_cons_of_mem _ q,fun _ => ⟨rfl,rfl⟩⟩
    obtain ⟨M,m,s,t⟩ := ih e
    refine ⟨b::M,by simp [m],fun c hc => ?_,fun p => ?_⟩
    · simp only [List.mem_cons] at hc ⊢;exact hc.imp id (s _)
    rw [tally_cons,back_cons,tally_cons,back_cons];have := t p;omega
variable [NeZero n]
lemma list_bound {L : Logbook n} {R} (h : ∀ a∈L,Legal R a) :
    (listed L).card≤18*L.length := by
  induction L with
  | nil => simp [listed]
  | cons a L ih =>
    have l := h a (by simp);have := l.1.size;have k := l.2
    have b := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have u := card_union_le a.1 (a.2∪listed L)
    have v := card_union_le a.2 (listed L)
    rw [listed,List.length_cons];omega

lemma spare {n : ℕ} (hn : 2^64≤n) : n^12*n^(n/4)+n^8 ≤ n^64*n^(n/4) := by
  have h : 1<n := by omega
  have l : n^8≤n^12*n^(n/4) := by
    rw [← pow_add];exact Nat.pow_le_pow_right (by omega) (by omega)
  have a : n^12*n^(n/4)*n≤n^64*n^(n/4) := by
    rw [← pow_add,← pow_succ,← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have b := Nat.mul_le_mul_left (n^12*n^(n/4)) (by omega : 2≤n)
  omega

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
variable {n : ℕ} [NeZero n]
set_option maxHeartbeats 1200000 in
theorem reduce_link (hn : 2^64≤n) (L : Logbook n) (R G : Pool n)
    (h : ∀ a∈L,Legal R a) (p : Row n) (pr : p∈R)
    (pl : 0<tally L p) (pt : 0<back L p)
    (sz : (G∪(R∪listed L)).card≤n^64*n^(n/4)) :
    ∃ (M : Logbook n) (T : Pool n), M.length=L.length ∧ (∀ a∈M,Legal R a) ∧
      Disjoint T (G∪(R∪listed L)) ∧
      ∀ q,tally M q+atom {p} q=tally L q+atom T q ∧
        back M q+atom {p} q=back L q+atom T q := by
  obtain ⟨a,ha,l⟩ := hit.1.mp pl
  obtain ⟨K,k,s,e⟩ := pull ha
  have u := h a ha
  by_cases o : p∈a.2
  · refine ⟨(a.1.erase p,a.2.erase p)::K,∅,k,?_,by simp,?_⟩
    · intro d hd;rcases List.mem_cons.mp hd with rfl|m
      · exact u.loop l o
      exact h d (s d m)
    intro q;rw [tally_cons,back_cons,(e q).1,(e q).2]
    have := atom_erase l q;have := atom_erase o q
    rw [show atom (∅:Pool n) q=0 by simp [atom]];simp only;omega
  have z0 : atom a.2 p=0 := by simp [atom,o]
  have t := (e p).2
  obtain ⟨b,hb,r⟩ := (hit (L:=K) (p:=p)).2.mp (by omega)
  obtain ⟨J,j,d,f⟩ := pull hb
  have y := h b (s b hb)
  let A := insert (1 : Row n) (a.1∪b.2)
  let B := G∪(R∪listed L)
  have ca : A.card≤19 := by
    have := card_insert_le (1:Row n) (a.1∪b.2)
    have := card_union_le a.1 b.2
    have := u.2;have := y.rev.2
    simp only [Prod.fst_swap,Prod.snd_swap] at *
    unfold A;omega
  obtain ⟨z,v,w,df,dis,zv,zw,_,ft⟩ := relay p A B
    (mem_insert_of_mem (mem_union_left _ l)) (by rw [Fintype.card_fin];exact hn)
    ca (by rw [Fintype.card_fin];exact sz)
  have ng (q) (hq : q∈({z,v,w}:Pool n)) : q∉B := disjoint_left.mp dis hq
  have nr (q) (hq : q∈({z,v,w}:Pool n)) : q∉R :=
    fun he => ng q hq (mem_union_right _ (mem_union_left _ he))
  have nl (q) (hq : q∈({z,v,w}:Pool n)) : tally L q=0 ∧ back L q=0 :=
    not_listed.mp fun he => ng q hq (mem_union_right _ (mem_union_right _ he))
  have ax (q) (hq : q∈({z,v,w}:Pool n)) :
      q∉a.1 ∧ q∉a.2 ∧ q∉b.1 ∧ q∉b.2 := by
    have t1 := nl q hq;have t2 := e q;have t3 := f q
    unfold atom at t2 t3;split_ifs at t2 t3 <;> first | omega | assumption | tauto
  have sz0 : z∈({z,v,w}:Pool n) := by simp
  have sv : v∈({z,v,w}:Pool n) := by simp
  have sw : w∈({z,v,w}:Pool n) := by simp
  have gz : Good z := fun x => (df 1 (mem_insert_self ..) x).symm
  have iu := u.adjust l pr (nr _ sz0) (nr _ sv) (nr _ sw) gz
    (fun q hq => df q (mem_insert_of_mem (mem_union_left _ hq))) ft
  have iy := y.rev.adjust r pr (nr _ sz0) (nr _ sv) (nr _ sw) gz
    (fun q hq => df q (mem_insert_of_mem (mem_union_right _ hq))) ft
  refine ⟨change a p z v w::(change b.swap p z v w).swap::J,{z,v,w},
    by rw [List.length_cons,List.length_cons,j,k],?_,dis,?_⟩
  · intro c hc
    rcases List.mem_cons.mp hc with u1|u1
    · rw [u1];exact iu
    rcases List.mem_cons.mp u1 with u2|u2
    · rw [u2];exact iy.rev
    exact h c (s c (d c u2))
  intro q
  have aa := changed (a:=a) (p:=p) (z:=z) (v:=v) (w:=w) l
    (ax _ sv).1 (ax _ sw).1 (ax _ sz0).2.1 q
  have bb := changed (a:=b.swap) (p:=p) (z:=z) (v:=v) (w:=w) r
    (ax _ sv).2.2.2 (ax _ sw).2.2.2 (ax _ sz0).2.2.1 q
  have qq : atom {z,v,w} q=atom {z} q+atom {v,w} q := by
    by_cases eq : q=z
    · subst q;simp [atom,zv,zw]
    simp [atom,eq]
  have := e q;have := f q
  simp only [Prod.fst_swap,Prod.snd_swap,tally_cons,back_cons] at bb ⊢
  omega

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
variable {n : ℕ} [NeZero n]
def Clean (G : Pool n) (L : Logbook n) :=
  ∀ q,tally L q≤1 ∧ back L q≤1 ∧ (q∈G → tally L q=0 ∨ back L q=0)
omit [NeZero n] in
lemma room (hn : 2^64≤n) :
    n≤n^2 ∧ n^2≤n^3 ∧ n^12*n^(n/4)+1000*n^3 ≤ n^64*n^(n/4) := by
  have a : n≤n^2 := by simpa using Nat.pow_le_pow_right (by omega : 0<n) (by decide : 1≤2)
  have b : n^2≤n^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have e : 1000≤n^5 := by
    have := Nat.pow_le_pow_right (by omega : 0<n) (by decide : 2≤5)
    omega
  have l := Nat.mul_le_mul_right (n^3) e;rw [← pow_add] at l
  exact ⟨a,b,(Nat.add_le_add_left l _).trans (spare hn)⟩
set_option maxHeartbeats 900000 in
theorem normalize (hn : 2^64≤n) (G R : Pool n)
    (sg : G.card≤n^12*n^(n/4)+10*n^2) (sr : R.card≤36*n^2)
    (L : Logbook n) (sl : L.length≤2*n^2) (hl : ∀ a∈L,Legal R a)
    (nb : ∀ q,-1≤net L q ∧ net L q≤1)
    (safe : ∀ q,q∉R → tally L q≤1 ∧ back L q≤1 ∧ (q∈G → tally L q=0 ∨ back L q=0)) :
    ∃ M : Logbook n, M.length=L.length ∧ (∀ a∈M,Legal R a) ∧
        Clean G M ∧ ∀ q,net M q=net L q := by
  generalize hsize : (∑ q∈R,tally L q) = k
  induction k using Nat.strong_induction_on generalizing L with
  | h k ih =>
    by_cases c : ∀ q∈R,tally L q=0 ∨ back L q=0
    · refine ⟨L,rfl,hl,?_,fun _ => rfl⟩
      intro q;by_cases m : q∈R
      · have e := nb q;unfold net at e
        have l := c q m;exact ⟨by omega,by omega,fun _ => l⟩
      exact safe q m
    push Not at c
    obtain ⟨p,pr,pl,pt⟩ := c
    have sz : (G∪(R∪listed L)).card≤n^64*n^(n/4) := by
      have := room hn;have := list_bound hl;have := card_union_le R (listed L)
      have := card_union_le G (R∪listed L);omega
    obtain ⟨M,T,m,w,d,z⟩ := reduce_link hn L R G hl p pr (by omega) (by omega) sz
    have e (q) : net M q=net L q := by have := z q;unfold net;omega
    have ez (q) (hq : q∈R) : atom T q=0 := by
      have ng : q∉T := fun u => disjoint_left.mp d u (mem_union_right _ (mem_union_left _ hq))
      simp [atom,ng]
    have less : (∑ q∈R,tally M q)<k := by
      rw [← hsize];apply sum_lt_sum
      · intro q hq;have := z q;have := ez q hq;omega
      refine ⟨p,pr,?_⟩
      have := z p;have := ez p pr;have : atom {p} p=1 := by simp [atom]
      omega
    have new (q) (nq : q∉R) : tally M q≤1 ∧ back M q≤1 ∧
        (q∈G → tally M q=0 ∨ back M q=0) := by
      have t := z q;have ne : q≠p := by rintro rfl;contradiction
      have a : atom {p} q=0 := by simp [atom,ne]
      by_cases b : q∈T
      · have no := disjoint_left.mp d b
        have l := not_listed.mp (show q∉listed L from fun u => no (by simp [u]))
        have := atom_le T q
        exact ⟨by omega,by omega,fun u => (no (mem_union_left _ u)).elim⟩
      have s := safe q nq;have at0 : atom T q=0 := by simp [atom,b]
      exact ⟨by omega,by omega,fun u => by have := s.2.2 u;omega⟩
    obtain ⟨O,no,ho,co,eo⟩ := ih _ less M (by omega) w (fun q => by rw [e];exact nb q) new rfl
    exact ⟨O,no.trans m,ho,co,fun q => (eo q).trans (e q)⟩

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n
variable {n : ℕ} [NeZero n]
def Full (L : Logbook n) := ∀ a∈L,IsPerfectSet n a.1 ∧ IsPerfectSet n a.2
omit [NeZero n] in
lemma full_bound {L : Logbook n} (h : Full L) : (listed L).card≤2*n*L.length := by
  induction L with
  | nil => simp [listed]
  | cons a L ih =>
    have m := h a (by simp)
    have := m.1.2.1;have := m.2.2.1
    have b := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have u := card_union_le a.1 (a.2∪listed L)
    have v := card_union_le a.2 (listed L)
    rw [listed,List.length_cons,Nat.mul_succ];omega
lemma common (hn : 2^64≤n) {a : Event n} {R} (h : Legal R a)
    (G : Pool n) (hg : G.card≤n^64*n^(n/4)) :
    ∃ T : Pool n, Disjoint T G ∧ IsPerfectSet n (a.1∪T) ∧ IsPerfectSet n (a.2∪T) := by
  obtain ⟨⟨B,s,u,v⟩,m⟩ := h
  have t : Regular (offboard n) (a.1.card + (n-1-a.1.card)) := by
    rw [show a.1.card + (n-1-a.1.card)=n-1 by omega]
    exact offboard_regular _
  obtain ⟨T,hT,d⟩ := dense_factor _ (rest_regular t u.regular s)
    (by rw [Fintype.card_fin];omega) (by rw [Fintype.card_fin];exact hn) G
    (by rw [Fintype.card_fin];exact hg)
  exact ⟨T,d,perfect_factor (Factor.merge s u hT),perfect_factor (Factor.merge s v hT)⟩

set_option maxHeartbeats 950000 in
theorem complete_book (hn : 2^64≤n) (G S R : Pool n) (gs : G⊆S)
    (sg : S.card≤n^12*n^(n/4)+100*n^2) (L : Logbook n) (sl : L.length≤2*n^2)
    (hl : ∀ a∈L,Legal R a) (sub : listed L⊆S) (cl : Clean G L) :
    ∃ M : Logbook n, M.length=L.length ∧ Full M ∧ Clean G M ∧
      (∀ q,net M q=net L q) ∧ ∀ q∈S,tally M q=tally L q ∧ back M q=back L q := by
  induction L with
  | nil => exact ⟨[],rfl,by simp [Full],cl,fun _ => rfl,fun _ _ => ⟨rfl,rfl⟩⟩
  | cons a L ih =>
    rw [List.length_cons] at sl
    have l (q) (hq : q∈a.1) : q∈S := sub (mem_union_left _ hq)
    have r (q) (hq : q∈a.2) : q∈S := sub (mem_union_right _ (mem_union_left _ hq))
    have b : Clean G L := by
      intro q
      have c := cl q;rw [tally_cons,back_cons] at c
      exact ⟨by omega,by omega,fun g => by have := c.2.2 g;omega⟩
    obtain ⟨M,m,hm,cm,e,fix⟩ := ih (by omega) (fun t ht => hl t (List.mem_cons_of_mem _ ht))
      (fun _ h => sub (mem_union_right _ (mem_union_right _ h))) b
    have size : (S∪listed M).card≤n^64*n^(n/4) := by
      have w := full_bound hm
      have v := Nat.mul_le_mul_left (2*n) (show M.length≤2*n^2 by omega)
      rw [show 2*n*(2*n^2)=4*n^3 by ring] at v
      have := room hn;have := card_union_le S (listed M);omega
    obtain ⟨T,d,i,o⟩ := common hn (hl a (by simp)) (S∪listed M) size
    let P : Event n := (a.1∪T,a.2∪T)
    have ff (q) (hq : q∈S) : tally (P::M) q=tally (a::L) q ∧ back (P::M) q=back (a::L) q := by
      have u : q∉T := fun t => disjoint_left.mp d t (mem_union_left _ hq)
      simp only [tally_cons,back_cons,(fix q hq).1,(fix q hq).2]
      simp [P,atom,u]
    have oo (q) (hq : q∉S) : atom P.1 q=atom T q ∧ atom P.2 q=atom T q ∧
        atom a.1 q=0 ∧ atom a.2 q=0 := by
      have j : q∉a.1 := fun k => hq (l q k)
      have k : q∉a.2 := fun t => hq (r q t)
      simp [atom,P,j,k]
    refine ⟨P::M,by simp [m],?_,?_,?_,ff⟩
    · intro t ht;rcases List.mem_cons.mp ht with rfl|v
      · exact ⟨i,o⟩
      exact hm _ v
    · intro q
      by_cases v : q∈S
      · rw [(ff q v).1,(ff q v).2];exact cl q
      have k := oo q v
      refine ⟨?_,?_,fun g => (v (gs g)).elim⟩
      all_goals
        simp only [tally_cons,back_cons]
        by_cases y : q∈T
        · have w := not_listed.mp (show q∉listed M from fun u =>
            disjoint_left.mp d y (mem_union_right _ u))
          have := atom_le T q;omega
        have := cm q;have z : atom T q=0 := by simp [atom,y]
        omega
    intro q
    by_cases v : q∈S
    · unfold net;rw [(ff q v).1,(ff q v).2]
    have k := oo q v;have u := e q
    simp only [net,tally_cons,back_cons] at u ⊢;omega

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n
variable {n : ℕ}
def times (B : List (Pool n)) (q : Row n) := (B.map (fun P => atom P q)).sum
@[simp] lemma times_cons (P : Pool n) (B) (q) : times (P::B) q=atom P q+times B q := by
  simp [times]
lemma counted (B : List (Pool n)) (q) :
    0<times B q ↔ ∃ P∈B,q∈P := by
  induction B with
  | nil => simp [times]
  | cons P B ih => rw [times_cons];simp [atom];grind
lemma exactly_once (B : List (Pool n)) (q) (h : times B q=1) :
    ∃! P,P∈B ∧ q∈P := by
  induction B with
  | nil => simp [times] at h
  | cons P B ih =>
    rw [times_cons] at h
    by_cases a : q∈P
    · have e : atom P q=1 := by simp [atom,a]
      refine ⟨P,⟨by simp,a⟩,?_⟩
      rintro Q ⟨m,s⟩
      rcases List.mem_cons.mp m with eq|l
      · exact eq
      have := (counted B q).mpr ⟨Q,l,s⟩;omega
    have e : atom P q=0 := by simp [atom,a]
    obtain ⟨T,⟨ht,qt⟩,u⟩ := ih (by omega)
    refine ⟨T,⟨List.mem_cons_of_mem _ ht,qt⟩,?_⟩
    rintro Q ⟨m,s⟩
    exact u Q ⟨(List.mem_cons.mp m).resolve_left (fun l => a (l ▸ s)),s⟩

def Tiled (S : Pool n) := ∃ q : Finpartition S, ∀ p∈q.parts, IsPerfectSet n p
theorem tile_from_list (hn : 2≤n) (B : List (Pool n)) (S : Pool n)
    (h : ∀ P∈B,IsPerfectSet n P) (e : ∀ q,times B q=atom S q) : Tiled S := by
  let T := B.toFinset
  have all (P) (hp : P∈T) : IsPerfectSet n P := h P (List.mem_toFinset.mp hp)
  have ne : ∅∉T := by
    intro m;have w := (all ∅ m).2.1;rw [card_empty] at w;omega
  have sub (P) (hp : P∈T) : P⊆S := by
    intro q hq
    have u := (counted B q).mpr ⟨P,List.mem_toFinset.mp hp,hq⟩
    by_contra l;rw [e] at u;simp [atom,l] at u
  have un (q) (hq : q∈S) : ∃! P,P∈T ∧ q∈P := by
    simpa [T] using exactly_once B q (by rw [e];simp [atom,hq])
  exact ⟨Finpartition.ofExistsUnique T sub un ne,all⟩

lemma atom_union {S T : Pool n} (d : Disjoint S T) (q) :
    atom (S∪T) q=atom S q+atom T q := by
  have := wt_join d q;unfold wt at this;omega
set_option maxHeartbeats 850000 in
theorem finalize (hn : 2^64≤n) (G Z Q R : Pool n)
    (hq : IsPerfectSet n Q) (hr : IsPerfectSet n R) (d : Disjoint Q R)
    (dg : Disjoint (Q∪R) (G∪Z))
    (M : Logbook n) (full : Full M) (sm : M.length≤2*n^2)
    (cl : Clean (G∪Z) M) (ne : ∀ q, net M q=wt Z q-wt (Q∪R) q) :
    ∃ A : Pool n, A⊆D n ∧ Disjoint A (G∪Z) ∧ A.card≤2*n^3 ∧ Tiled A ∧ Tiled (A∪Z) := by
  let A := (listed M).filter (fun q => 0<back M q)
  have aa (q) : q∈A ↔ 0<back M q := by
    rw [show A=(listed M).filter _ from rfl,mem_filter]
    exact and_iff_right_of_imp (fun h => Classical.byContradiction fun m =>
      (Nat.ne_of_gt h) (not_listed.mp m).2)
  have b (q) : back M q=atom A q := by
    have := (cl q).2.1;simp only [atom,aa];split <;> omega
  have ag : Disjoint A (G∪Z) := by
    apply disjoint_left.mpr;intro q hq hg
    have u := (aa q).mp hq
    have k := (cl q).2.2 hg
    have l := ne q
    have w : atom (Q∪R) q=0 := by simp [atom,disjoint_right.mp dg hg]
    unfold net wt at l;omega
  have ad : A⊆D n := by
    intro q hq;obtain ⟨a,ma,mq⟩ := hit.2.mp ((aa q).mp hq)
    exact (full a ma).2.1 mq
  have sz : A.card≤2*n^3 := by
    let C := (M.map Prod.snd).toFinset
    have l : A⊆C.biUnion id := by
      intro q hq;obtain ⟨a,ma,mq⟩ := hit.2.mp ((aa q).mp hq)
      exact mem_biUnion.mpr ⟨a.2,List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ma,rfl⟩),mq⟩
    have b1 : C.card≤M.length := by
      simpa [C] using (List.toFinset_card_le (l:=M.map Prod.snd))
    apply (card_le_card l).trans
    apply card_biUnion_le.trans
    have b2 (P) (hp : P∈C) : (id P).card≤n := by
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
      rw [id,(full a ma).2.2.1];omega
    apply (sum_le_card_nsmul C _ n b2).trans
    rw [smul_eq_mul,show 2*n^3=2*n^2*n by ring]
    exact Nat.mul_le_mul_right _ (b1.trans sm)
  refine ⟨A,ad,ag,sz,tile_from_list (by omega) (M.map Prod.snd) A ?_ ?_,
    tile_from_list (by omega) (Q::R::M.map Prod.fst) (A∪Z) ?_ ?_⟩
  · intro P h;obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h;exact (full a ha).2
  · intro q;simpa [times,back,Function.comp_def] using b q
  · intro P h;rcases List.mem_cons.mp h with rfl|h
    · exact hq
    rcases List.mem_cons.mp h with rfl|h
    · exact hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h;exact (full a ha).1
  intro q
  have v : times (M.map Prod.fst) q=tally M q := by simp [times,tally,Function.comp_def]
  rw [times_cons,times_cons,v,atom_union (ag.mono_right subset_union_right)]
  have e := ne q;unfold net wt at e
  rw [atom_union d] at e
  have := b q;omega

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n
variable {n : ℕ}

set_option maxHeartbeats 1200000 in
theorem absorber (hn : 2^64≤n) (Z : Pool n) (hz : Z⊆D n)
    (hc : Z.card=(n-1)*2) (h2 : ∀ x y,x≠y → mult Z x y=2)
    (hu : ∃ U⊆Z, U.card=n-1 ∧ ∃ a∈U,∃ b∈Z\U,
      ∀ x y,x≠y → mult (U.erase a) x y≤1 ∧ mult ((Z\U).erase b) x y≤1)
    (G : Pool n) (hg : G.card≤n^12*n^(n/4)) :
    ∃ A : Pool n,A⊆D n ∧ Disjoint A (G∪Z) ∧ A.card≤2*n^3 ∧ Tiled A ∧ Tiled (A∪Z) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨U,su,cu,a,au,b,bv,m⟩ := hu
  have bound := room hn
  have sg : (G∪Z).card≤n^12*n^(n/4)+10*n^2 := by
    have := card_union_le G Z;omega
  have gen (H : Pool n) (s : H.card≤n^64*n^(n/4)) :
      ∃ Q,Factor (offboard n) Q ∧ Disjoint Q H :=
    dense_factor _ (offboard_regular n) (by rw [Fintype.card_fin];omega)
      (by rw [Fintype.card_fin];exact hn) H (by rw [Fintype.card_fin];exact s)
  obtain ⟨Q,hq,dq⟩ := gen (G∪Z) (by omega)
  have pq := perfect_factor hq
  have c := pq.2.1
  obtain ⟨Y,hy,dy⟩ := gen (Q∪(G∪Z)) (by have := card_union_le Q (G∪Z);omega)
  have d := (disjoint_union_right.mp dy).1.symm
  obtain ⟨L,sl,hl,e⟩ := boundary hn Z hz hc h2 U su cu a au b bv m Q Y d hq hy
  let R := listed L
  have legal (t) (ht : t∈L) : Legal R t := by
    obtain ⟨u,v⟩ := hl t ht
    refine ⟨u,?_⟩
    have := u.size;have := card_le_card (inter_subset_left (s₁:=t.1) (s₂:=R))
    have := card_le_card (inter_subset_left (s₁:=t.2) (s₂:=R))
    omega
  have sr : R.card≤36*n^2 := by have := list_bound legal;unfold R;omega
  have nb (q) : -1≤net L q ∧ net L q≤1 := by
    simp only [e,wt];have := atom_le Z q;have := atom_le (Q∪Y) q;omega
  obtain ⟨M,ml,hm,cm,em⟩ := normalize hn (G∪Z) R sg sr L sl legal nb
    (by intro q hq;obtain ⟨l,r⟩ := not_listed.mp hq;exact ⟨l.le.trans (by decide),r.le.trans (by decide),fun _ => Or.inl l⟩)
  let S := (G∪Z)∪listed M
  have se : S.card≤n^12*n^(n/4)+100*n^2 := by
    have := list_bound hm;have := card_union_le (G∪Z) (listed M);unfold S;omega
  obtain ⟨N,nm,fn,cn,en,_⟩ := complete_book hn (G∪Z) S R subset_union_left se M
    (by omega) hm subset_union_right cm
  exact finalize hn G Z Q Y pq (perfect_factor hy) d
    (disjoint_union_left.mpr ⟨dq,(disjoint_union_right.mp dy).2⟩) N fn (by omega) cn
    (fun q => (en q).trans ((em q).trans (e q)))


end Fresh

theorem OMA.solution : OMA.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1_H1_R1.H2 := by
  intro n hn Z hz hc h2 _ h G _ hg
  obtain ⟨A,ha,d,b,u,v⟩ := Fresh.absorber hn Z hz hc h2 h G hg
  refine ⟨A,ha,d,b.trans ?_,u,v⟩
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))
