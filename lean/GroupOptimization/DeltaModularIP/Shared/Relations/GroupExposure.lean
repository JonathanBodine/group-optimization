import GroupOptimization.DeltaModularIP.Shared.Mark.Pool
import GroupOptimization.DeltaModularIP.Shared.Relations.SignalParity
import GroupOptimization.DeltaModularIP.Shared.Trace.Cost

/-! # Extending a linking contraction

If a remaining nonterminal is still live after pinning the opposite
shore, pinning it costs one rank there. Submodularity then preserves
the required order bound.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Relations.Exposing

open Module Binary Mark Block Wing

variable {ι : Type} [Fintype ι] {T : Space ι} {X Q H : Set ι} {k : ℕ}

theorem increase {S : Set ι} {x : Bits ι} (hx : x ∈ center T S)
    {i : ι} (nz : x i ≠ 0) : rk T S < rk T (insert i S) := by
  let z := restrictCoords (ZMod 2) {i} x
  have hz : z ∈ project (center T S) {i} := mem_project.mpr ⟨x,hx,rfl⟩
  have ne : z ≠ 0 := fun h ↦ nz (congrFun h ⟨i,rfl⟩)
  have : Nontrivial (project (center T S) {i}) :=
    ⟨⟨⟨z,hz⟩,0,fun h ↦ ne (congrArg Subtype.val h)⟩⟩
  have pos : 0 < rk (center T S) {i} := Module.finrank_pos
  rw [← Set.singleton_union,← Outside.pin_rank]
  omega

theorem extend (h : Holds T X Q H k) {i : ι}
    (growth : rk T (Xᶜ ∪ H) < rk T (insert i (Xᶜ ∪ H))) :
    Holds T X Q (insert i H) k := by
  have cost : rk T (insert i H) ≤ rk T H + 1 := Saturation.finrank_project_insert_le T H i
  have drop : rk T (insert i (Q ∪ Xᶜ ∪ H)) + rk T (Q ∪ H) ≤
      rk T (insert i (Q ∪ H)) + rk T (Q ∪ Xᶜ ∪ H) := by
    have sub : Q ∪ H ⊆ Q ∪ Xᶜ ∪ H := Set.union_subset_union_left _ Set.subset_union_left
    have u : insert i (Q ∪ H) ∪ (Q ∪ Xᶜ ∪ H) = insert i (Q ∪ Xᶜ ∪ H) := by
      rw [Set.insert_union,Set.union_eq_self_of_subset_left sub]
    have le := Linking.mono T (Set.subset_inter (Set.subset_insert i _) sub)
    have sm := finrank_project_submodular T (insert i (Q ∪ H)) (Q ∪ Xᶜ ∪ H)
    rw [u] at sm
    exact (Nat.add_le_add_left le _).trans sm
  unfold Holds at h ⊢
  rw [Set.union_insert,Set.union_insert,Set.union_insert]
  omega

theorem maximal (init : ∃ H ⊆ X \ Q, Holds T X Q H k) :
    ∃ H ⊆ X \ Q, k ≤ rk (center T H) Q ∧
      ∀ x ∈ center T (Xᶜ ∪ H), ∀ i ∈ X \ Q, x i = 0 := by
  obtain ⟨H,⟨sub,hold⟩,largest⟩ := Set.exists_max_image
    {H | H ⊆ X \ Q ∧ Holds T X Q H k} Set.ncard (Set.toFinite _) init
  refine ⟨H,sub,?_,?_⟩
  · have mono : rk T (Xᶜ ∪ H) ≤ rk T (Q ∪ Xᶜ ∪ H) :=
      Linking.mono T (Set.union_subset_union_left _ Set.subset_union_right)
    have pin := Outside.pin_rank T H Q
    unfold Holds at hold
    omega
  intro x hx i hi
  by_contra nz
  have next := extend hold (increase hx nz)
  have bound := largest (insert i H) ⟨Set.insert_subset hi sub,next⟩
  have out : i ∉ H := fun mem ↦ nz ((mem_center_iff.mp hx).2 i (.inr mem))
  rw [Set.ncard_insert_of_notMem out] at bound
  omega

end GroupOptimization.DeltaModularIP.Shared.Relations.Exposing

/-! # Exposing the mark space by physical pins

A large minimum cut gives a linking contraction supported away from
both terminals. Extending it maximally isolates the relation on the
prescribed physical positions while retaining large mark rank.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Binary Mark Block Wing

theorem exposure :
    open Finset Matrix Module Function in
    open scoped Classical in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Rel E M) (R : Set E) (b : ℕ),
      Faithful T → (∀ D, Disjoint D R → Isolates T D R →
        finrank (ZMod 2) (attainable T D) ≤ b) → Separates T R b := by
  intro E M _ _ T R b faithful bound
  let X : Set (E ⊕ M) := (Sum.inl '' R)ᶜ
  let Q : Set (E ⊕ M) := Set.range Sum.inr
  have qx : Q ⊆ X := by
    rintro _ ⟨a,rfl⟩ ⟨e,_,h⟩
    cases h
  by_contra fail
  have order (S) (qs : Q ⊆ S) (sx : S ⊆ X) : b + 1 ≤ cutOrder T S := by
    by_contra! low
    exact fail ⟨S,qs,Set.disjoint_left.mpr (fun _ h ↦ sx h),Nat.le_of_lt_succ low⟩
  obtain ⟨H,sub,rank,dead⟩ := Exposing.maximal (link T X Q _ qx order)
  let D : Set E := Sum.inl ⁻¹' H
  have dis : Disjoint D R :=
    Set.disjoint_left.mpr fun e he hr ↦ (sub he).1 ⟨e,hr,rfl⟩
  have pins : Sum.inl '' D = H := by
    refine Set.Subset.antisymm (Set.image_preimage_subset _ _) ?_
    rintro (e|a) hit
    · exact ⟨e,hit,rfl⟩
    exact ((sub hit).2 ⟨a,rfl⟩).elim
  have iso : Isolates T D R := by
    intro x hx zero
    rw [pinned,pins,mem_center_iff] at hx
    have mem : x ∈ center T (Xᶜ ∪ H) := by
      apply mem_center_iff.mpr
      refine ⟨hx.1,?_⟩
      rintro i (hi|hi)
      · obtain ⟨e,he,rfl⟩ := not_not.mp hi
        exact zero e he
      exact hx.2 i hi
    apply faithful hx.1 T.zero_mem
    funext e
    by_cases he : e ∈ R
    · exact zero e he
    refine dead x mem (.inl e) ⟨?_,?_⟩
    · rintro ⟨u,hu,eq⟩
      exact he (Sum.inl.inj eq ▸ hu)
    rintro ⟨a,eq⟩
    cases eq
  have upper := bound D dis iso
  rw [attainable,pins] at upper
  rw [rk,show Q = Set.range Sum.inr from rfl,Trace.finrank_project_range] at rank
  exact (Nat.not_succ_le_self b) (rank.trans upper)

end GroupOptimization.DeltaModularIP.Shared.Relations

/-! # Stabilizing the pins at a fixed pure set

Maximize the number of pins already zero on the grouped section.
A nonzero residual at an unpaired type permits an exchange which
keeps the pure set and makes another pin identically zero.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Finset Block Wing
open scoped Classical

namespace Stabilizing

variable {E M I : Type} [Fintype M] {T L : Rel E M} {d : E} {g : M → I}

theorem blank (h : d ∈ rest L) : Typed L g d ∅ :=
  ⟨fun x hx ↦ (h x hx).trans (parity_empty _).symm,.inl rfl⟩

variable [Fintype E] [Fintype I] {s r : ℕ} {C : Space I}
    {F : Set M} {i j : I} {y : Bits (E ⊕ M)}

theorem pure_subset (even : EvenMarks T) (mx : Maximum T s r)
    (grp : Grouped T L s r g C) (all : active L = Set.univ)
    (lit : Literal L g d i F) (absent : ¬ ∃ e, Literal L g e i (fiber g i \ F))
    (more : OneMore T L y) (hit : residual d F y = 1)
    (next : Grouped T (pivot L y d) s r (transfer g F j) C)
    (full : active (pivot L y d) = Set.univ) :
    pureSet (pivot L y d) (transfer g F j) ⊆ pureSet L g := by
  intro e he
  have exclude (G) (typed : Typed L g e G) (ne : G ≠ fiber g i \ F) : False :=
    Typed.not_pure next full (update T L s r g C y d i F even mx grp all more lit hit
      j next full e G typed ne) he
  rcases readLaws T L s r g C e even mx grp all with pure|⟨k,G,hg⟩
  · refine ⟨pure,fun old ↦ exclude ∅ (blank old) ?_⟩
    obtain ⟨a,ha,out⟩ := Set.not_subset.mp lit.1.2.2
    have ne : (fiber g i \ F).Nonempty := ⟨a,ha,out⟩
    exact (Set.nonempty_iff_ne_empty.mp ne).symm
  exfalso
  refine exclude G ⟨hg.2,.inr ⟨k,hg.1⟩⟩ ?_
  rintro rfl
  obtain ⟨a,ha⟩ := hg.1.1
  have eq : k = i := (show g a = k from hg.1.2.1 ha).symm.trans ha.1
  exact absent ⟨e,eq ▸ hg⟩

theorem grow (grp : Grouped T L s r g C) (all : active L = Set.univ)
    (lit : Literal L g d i F) {D : Set E} (hd : d ∈ D)
    (pin : y ∈ pinned T (D ∩ rest L)) :
    D ∩ rest L ⊂ D ∩ rest (pivot L y d) := by
  constructor
  · rintro e ⟨he,zero⟩
    refine ⟨he,fun z hz ↦ ?_⟩
    rcases mem_bump.mp hz.1 with old|⟨w,hw,rfl⟩
    · exact zero z old
    rw [Pi.add_apply,(mem_center_iff.mp pin).2 _ ⟨e,⟨he,zero⟩,rfl⟩,zero w hw,add_zero]
  intro le
  have old : d ∈ rest L :=
    (le ⟨hd,fun _ hz ↦ (mem_center_iff.mp hz).2 _ rfl⟩).2
  have eq := unique T L s r g C d F ∅ grp all ⟨lit.2,.inr ⟨i,lit.1⟩⟩ (blank old)
  exact Set.nonempty_iff_ne_empty.mp lit.1.1 eq

end Stabilizing

theorem stabilize :
    open Matrix Module Binary Function in
    ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
      (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I), EvenMarks T → Maximum T s r →
      Grouped T L s r g C → active L = Set.univ →
      MinimalPure T L s r g C → ∀ D, Disjoint D (pureSet L g) →
      ∃ L' g', Grouped T L' s r g' C ∧ active L' = Set.univ ∧
        pureSet L' g' = pureSet L g ∧ Stable T L' g' D := by
  intro E M I _ _ _ T L s r g C even mx grp all minimal D _
  let choices := univ.filter fun S : Set E ↦
    ∃ L' g', Grouped T L' s r g' C ∧ active L' = Set.univ ∧
      pureSet L' g' = pureSet L g ∧ D ∩ rest L' = S
  have ne : choices.Nonempty :=
    ⟨_,mem_filter.mpr ⟨mem_univ _,L,g,grp,all,rfl,rfl⟩⟩
  obtain ⟨S,mem,best⟩ := choices.exists_max_image Set.ncard ne
  obtain ⟨H,h,groups,full,same,rfl⟩ := (mem_filter.mp mem).2
  refine ⟨H,h,groups,full,same,?_⟩
  intro d hd i F lit absent x hx
  by_contra nz
  obtain ⟨y,pin,more,hit⟩ := exposeResidual T H groups.sectioned full
    (D ∩ rest H) Set.inter_subset_right d F lit.2 ⟨x,hx,nz⟩
  obtain ⟨j,next,act⟩ := exchange T H s r h C y d i F even mx groups full more lit hit
  have sub := Stabilizing.pure_subset even mx groups full lit absent more hit next act
  rw [same] at sub
  have eq := Set.eq_of_subset_of_ncard_le sub (minimal _ _ next act)
  have bound := best (D ∩ rest (pivot H y d))
    (mem_filter.mpr ⟨mem_univ _,_,_,next,act,eq,rfl⟩)
  exact (Set.ncard_lt_ncard (Stabilizing.grow groups full lit hd pin)).not_ge bound

end GroupOptimization.DeltaModularIP.Shared.Relations

/-! # A cut of order at most twice the number of groups -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

theorem pureCut :
    ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
      (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I), EvenMarks T → Maximum T s r →
      Grouped T L s r g C → active L = Set.univ →
      Faithful T → MinimalPure T L s r g C → Separates T (pureSet L g) (2*r) := by
  intro E M I _ _ _ T L s r g C even mx grp all faith minimal
  apply exposure T _ _ faith
  intro D dis iso
  obtain ⟨L',g',gr,act,same,stable⟩ :=
    stabilize T L s r g C even mx grp all minimal D dis
  exact pinnedRank T L' s r g' C even mx gr act D (by rwa [same]) stable (by rwa [same])

end GroupOptimization.DeltaModularIP.Shared.Relations

end

/-! # An enlargement of cost at most three times the number of groups -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

theorem fullEnlarge : FullEnlarge := by
  intro E M I _ _ _ T L s r g C even faith mx _ grp all
  let choices := {p : Rel E M × (M → I) |
    Grouped T p.1 s r p.2 C ∧ active p.1 = Set.univ}
  obtain ⟨⟨H,f⟩,⟨gr,act⟩,minim⟩ := Set.exists_min_image choices
    (fun p ↦ (pureSet p.1 p.2).ncard) (Set.toFinite _) ⟨(L,g),grp,all⟩
  have minimal : MinimalPure T H s r f C :=
    fun H' f' h e ↦ minim (H',f') ⟨h,e⟩
  have sep := pureCut T H s r f C even mx gr act faith minimal
  obtain ⟨P,_,gen,bound⟩ := opening T H s r f C even mx gr act
  rw [show 3*r = 2*r+r by omega]
  exact attach T (opened T P) (pureSet H f) (2*r) r le_sup_left sep gen
    (fun S dis ↦ (Nat.le_add_right _ _).trans (bound S dis))

theorem activeEnlarge : ActiveEnlarge := dropInactive fullEnlarge

theorem faithfulEnlarge : FaithfulEnlarge := activeReduction activeEnlarge

theorem enlarge : Enlarge := addCopies faithfulEnlarge

end GroupOptimization.DeltaModularIP.Shared.Relations

end

/-! # Restoring even parity on marked coordinates

Fix an odd light generator if one exists. It has weight one. Adding it
to each odd generator maps the span onto its even part, and all the
resulting generators still have weight at most two.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Relations.Parity

open Function Finset
open scoped Classical

variable {E M : Type} [Fintype M]

def total (M : Type) [Fintype M] : Bits M →ₗ[ZMod 2] ZMod 2 where
  toFun x := ∑ i, x i
  map_add' x y := by simp [sum_add_distrib]
  map_smul' a x := by simp [mul_sum]

private theorem small {x : Bits M} (bound : wt x ≤ 2) (odd : total M x ≠ 0) :
    wt x ≤ 1 := by
  by_contra! h
  have two : wt x = 2 := by omega
  obtain ⟨i,j,ne,pair⟩ := Set.ncard_eq_two.mp two
  have one (k : M) (hk : k ∈ support x) : x k = 1 :=
    (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hk
  apply odd
  change ∑ i, x i = 0
  rw [← sum_subset (subset_univ ({i,j} : Finset M)) ?_,sum_pair ne,
    one i (by simp [pair]),one j (by simp [pair]),CharTwo.add_self_eq_zero]
  intro l _ hl
  by_contra hne
  have hh : l ∈ support x := hne
  exact hl (by simpa [pair] using hh)

theorem generated {U : Space M} (g : Generated U) :
    Generated (U ⊓ LinearMap.ker (total M)) := by
  let V := U ⊓ LinearMap.ker (total M)
  by_cases odd : ∃ y ∈ light U, total M y ≠ 0
  · obtain ⟨y,⟨hy,wy⟩,ny⟩ := odd
    let f : Bits M →ₗ[ZMod 2] Bits M := LinearMap.id + (total M).smulRight y
    have val (x) : f x = x + total M x • y := rfl
    have bit : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have send (x) (hx : x ∈ light U) : f x ∈ light V := by
      rw [val]
      by_cases nx : total M x = 0
      · rw [nx,zero_smul,add_zero]
        exact ⟨⟨hx.1,LinearMap.mem_ker.mpr nx⟩,hx.2⟩
      rw [bit _ nx,one_smul]
      refine ⟨⟨U.add_mem hx.1 hy,LinearMap.mem_ker.mpr ?_⟩,?_⟩
      · rw [map_add,bit _ nx,bit _ ny,CharTwo.add_self_eq_zero]
      exact (Set.ncard_le_ncard (support_add x y)).trans ((Set.ncard_union_le _ _).trans
        (Nat.add_le_add (small hx.2 nx) (small wy ny)))
    have map : U ≤ (Submodule.span (ZMod 2) (light V)).comap f :=
      g.trans (Submodule.span_le.mpr fun x hx ↦ Submodule.subset_span (send x hx))
    intro x hx
    have h : f x ∈ Submodule.span (ZMod 2) (light V) := map hx.1
    rwa [val,LinearMap.mem_ker.mp hx.2,zero_smul,add_zero] at h
  push Not at odd
  exact inf_le_left.trans (g.trans (Submodule.span_mono fun x hx ↦
    ⟨⟨hx.1,LinearMap.mem_ker.mpr (odd x hx)⟩,hx.2⟩))

def evenPart (W : Rel E M) : Rel E M := W ⊓ LinearMap.ker ((total M).comp (marks E M))

theorem pairGen {W : Rel E M} (g : PairGen W) : PairGen (evenPart W) := by
  intro D
  have eq : attainable (evenPart W) D = attainable W D ⊓ LinearMap.ker (total M) := by
    ext y
    constructor
    · rintro ⟨x,⟨⟨hx,he⟩,pin⟩,rfl⟩
      exact ⟨⟨x,⟨hx,pin⟩,rfl⟩,LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp he)⟩
    rintro ⟨⟨x,⟨hx,pin⟩,rfl⟩,he⟩
    exact ⟨x,⟨⟨hx,LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp he)⟩,pin⟩,rfl⟩
  rw [eq]
  exact generated (g D)

end GroupOptimization.DeltaModularIP.Shared.Relations.Parity
