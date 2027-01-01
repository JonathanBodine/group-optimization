import GeneralDeltaIP.AstraRegular.GridProtect

/-! # Assigning independent columns to the pairs -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

variable {E : Type} {P : Set (Set E)} {C D : Set E}

theorem Pieces.omit_pair (p : Pieces P) (c : C ∈ P) (d : D ∈ P) :
    (⋃₀ P) \ (C ∪ D) = ⋃₀ (P \ {C,D}) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro i ⟨⟨S,s,hi⟩,off⟩
    refine ⟨S,⟨s,?_⟩,hi⟩
    rintro (rfl|rfl)
    · exact off (.inl hi)
    exact off (.inr hi)
  rintro i ⟨S,⟨s,ne⟩,hi⟩
  refine ⟨⟨S,s,hi⟩,?_⟩
  rintro (ic|id)
  · exact Set.disjoint_left.mp (p.apart S s C c (fun eq ↦ ne (.inl eq))) hi ic
  exact Set.disjoint_left.mp (p.apart S s D d (fun eq ↦ ne (.inr eq))) hi id

theorem testPair : TestPair 𝕜 := by
  rintro E _ U P C D dir ⟨c,d,ne⟩
  change C ∈ P at c
  change D ∈ P at d
  change C ≠ D at ne
  have removed := dir.toPieces.omit_pair c d
  have pair := (pinDirect U P dir).2 (P \ {C,D}) Set.sdiff_subset
  have sub : ({C,D} : Set (Set E)) ⊆ P :=
    Set.insert_subset c (Set.singleton_subset_iff.mpr d)
  rw [Set.sdiff_sdiff_cancel_left sub,← removed] at pair
  have left : C ∈ ({C,D} : Set (Set E)) := .inl rfl
  have right : D ∈ ({C,D} : Set (Set E)) := .inr rfl
  have eq : ({C,D} : Set (Set E)) \ {C} = {D} := by
    ext S
    simp only [Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff]
    grind
  have skew := pair.skew C left
  rw [eq,Set.sUnion_singleton] at skew
  refine ⟨removed,?_,skew⟩
  rw [nullity,Set.ncard_union_eq (dir.apart C c D d ne),
    (overlap_zero_iff _ _ _).mp skew,(pair.circuit C left).card_eq,
    (pair.circuit D right).card_eq]
  omega

theorem makeLink : MakeLink 𝕜 := by
  intro E _ U P C D k dir pair test
  let A := (⋃₀ P) \ (C ∪ D)
  have c : C ∈ P := pair.1
  have d : D ∈ P := pair.2.1
  have dis := dir.apart C c D d pair.2.2
  have incl : C ∪ D ⊆ ⋃₀ P :=
    Set.union_subset (Set.subset_sUnion_of_mem c) (Set.subset_sUnion_of_mem d)
  have total : A ∪ (C ∪ D) = ⋃₀ P := Set.sdiff_union_of_subset incl
  obtain ⟨J,link,capacity⟩ := maximumLink (center U A) C D k dis test
  have skew : overlap (center U A) C D = 0 := (testPair U P C D dir pair).2.2
  rw [link.formula,skew,zero_add,← center_union,total] at capacity
  refine ⟨J,?_,capacity,?_,?_⟩
  · have avoid : Disjoint A J := by
      apply Set.disjoint_left.mpr
      intro i ha hj
      have one := Capacity.sub_ind link.ind (Set.singleton_subset_iff.mpr hj)
      have zero := Outside.pin_rank U A {i}
      rw [Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr ha)] at zero
      rw [Set.ncard_singleton] at one
      omega
    exact total ▸ Set.disjoint_union_left.mpr ⟨avoid,link.off⟩
  · have eq : (⋃₀ P) \ C = A ∪ D := by
      ext i
      have inside : i ∈ D → i ∈ ⋃₀ P := fun hi ↦ Set.subset_sUnion_of_mem d hi
      have no : i ∈ D → i ∉ C := fun hi ↦ Set.disjoint_right.mp dis hi
      simp only [A,Set.mem_sdiff,Set.mem_union]
      tauto
    rw [eq,center_union]
    have pin := Outside.pin_rank (center U A) D J
    rw [Set.union_comm,link.right,add_comm] at pin
    exact Nat.add_left_cancel pin
  · have eq : (⋃₀ P) \ D = A ∪ C := by
      ext i
      have inside : i ∈ C → i ∈ ⋃₀ P := fun hi ↦ Set.subset_sUnion_of_mem c hi
      have no : i ∈ C → i ∉ D := fun hi ↦ Set.disjoint_left.mp dis hi
      simp only [A,Set.mem_sdiff,Set.mem_union]
      tauto
    rw [eq,center_union]
    have pin := Outside.pin_rank (center U A) C J
    rw [Set.union_comm,link.left,add_comm] at pin
    exact Nat.add_left_cancel pin

end

section

namespace ColumnChoice

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {B L J : Set E}

theorem independent (ind : rk U J = J.ncard) (sub : B ⊆ J) (inc : L ⊆ J \ B) :
    rk (center U B) L = L.ncard := by
  have dis : Disjoint L B := Set.disjoint_left.mpr fun _ h ↦ (inc h).2
  have joint := Capacity.sub_ind ind (Set.union_subset (inc.trans Set.sdiff_subset) sub)
  rw [Set.ncard_union_eq dis,← Outside.pin_rank,Capacity.sub_ind ind sub] at joint
  exact Nat.add_right_cancel joint

end ColumnChoice

theorem chooseColumns : ChooseColumns 𝕜 := by
  intro E _ U Y C D J c off many first last
  obtain ⟨B,sub,_,span,add⟩ := rank_extend U Y J
  have skew : overlap U B Y = 0 := by
    rw [overlap_comm,overlap_zero_iff]
    have := Capacity.card U B
    have := Capacity.subadd U Y B
    omega
  have enough : c ≤ (J \ B).ncard := by
    have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard J B
    rw [Set.inter_eq_right.mpr sub] at count
    have rank := Outside.pin_rank U Y J
    rw [Set.union_comm] at rank
    unfold nullity at many
    omega
  obtain ⟨L,inc,size⟩ := Set.exists_subset_card_eq enough
  have lj := inc.trans Set.sdiff_subset
  refine ⟨B,sub,L,lj,skew,size,off.mono_right lj,?_,?_,?_⟩
  · rw [hull_center]
    intro i hi
    change rk U (insert i (Y ∪ B)) = rk U (Y ∪ B)
    have inside : insert i (Y ∪ B) ⊆ Y ∪ J :=
      Set.insert_subset (.inr (lj hi)) (Set.union_subset_union_right _ sub)
    exact le_antisymm ((Linking.mono U inside).trans_eq span.symm)
      (Linking.mono U (Set.subset_insert _ _))
  · rw [← center_union,Set.union_comm B,center_union]
    exact ColumnChoice.independent first sub inc
  · rw [← center_union,Set.union_comm B,center_union]
    exact ColumnChoice.independent last sub inc

end

section

namespace ColumnChoice

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {Y B S L : Set E}

theorem keep (skew : overlap U B Y = 0) (sub : S ⊆ hull U Y) :
    rk (center U B) S = rk U S := by
  have zero : overlap U (hull U Y) B = 0 := by
    have lo := Linking.mono U (Set.union_subset_union_left B (sub_hull U Y))
    rw [overlap_comm,overlap_zero_iff] at skew
    rw [overlap,rank_hull]
    exact Nat.sub_eq_zero_of_le (skew.symm.trans_le lo)
  have localZero := Nat.eq_zero_of_le_zero ((overlap_mono U sub Set.Subset.rfl).trans_eq zero)
  have eq := (overlap_zero_iff _ _ _).mp localZero
  rw [← Outside.pin_rank] at eq
  exact Nat.add_right_cancel eq

theorem quotient (skew : overlap U B Y = 0) (span : L ⊆ hull U Y) (sub : S ⊆ Y) :
    rk (center (center U B) S) L = rk (center U S) L := by
  have ss := sub.trans (sub_hull U Y)
  have before := Outside.pin_rank U S L
  have after := Outside.pin_rank (center U B) S L
  rw [keep skew ss,keep skew (Set.union_subset span ss)] at after
  exact Nat.add_right_cancel (after.trans before.symm)

end ColumnChoice

theorem keepColumns : KeepColumns 𝕜 := by
  intro E _ U P B dir skew
  have rank {S : Set E} (sub : S ⊆ ⋃₀ P) : rk (center U B) S = rk U S :=
    ColumnChoice.keep skew (sub.trans (sub_hull U _))
  constructor
  · refine ⟨dir.toPieces,?_,?_⟩
    · intro C c
      have inc := Set.subset_sUnion_of_mem c
      refine ⟨(rank inc).trans_lt (dir.circuit C c).dep,fun S ss ↦ ?_⟩
      exact (rank (ss.1.trans inc)).trans ((dir.circuit C c).minimal S ss)
    intro C c
    have left := Set.subset_sUnion_of_mem c
    have right : ⋃₀ (P \ {C}) ⊆ ⋃₀ P := Set.sUnion_mono Set.sdiff_subset
    rw [overlap, rank left, rank right, rank (Set.union_subset left right)]
    exact dir.skew C c
  intro C D L pair
  refine ⟨pair.off,?_,?_,?_⟩
  · rw [hull_center]
    exact pair.span.trans (hull_mono U Set.subset_union_left)
  · exact (ColumnChoice.quotient skew pair.span Set.sdiff_subset).trans pair.first
  · exact (ColumnChoice.quotient skew pair.span Set.sdiff_subset).trans pair.last

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {Y D S B J L : Set E}
    {P : Set (Set E)} {K : Set (Set E × Set E)} {p : Set E × Set E}
    {M : Set E × Set E → Set E} {n b c h t s : ℕ}

theorem avoid_nullity (U : Space 𝕜 E) (J D : Set E) :
    nullity U J ≤ nullity U (J \ D) + D.ncard := by
  have rank := Linking.mono U (show J \ D ⊆ J from Set.sdiff_subset)
  have eq := Set.ncard_inter_add_ncard_sdiff_eq_ncard J D
  have small := Set.ncard_le_ncard (Set.inter_subset_right (s := J) (t := D))
  unfold nullity
  omega

omit [Fintype E] in
theorem Assigned.insert (rest : Assigned U Y (K \ {p}) M c)
    (new : PairColumns U Y p.1 p.2 L) (num : L.ncard = c) (sep : Disjoint L D)
    (avoid : ∀ q ∈ K \ {p}, Disjoint (M q) (D ∪ L)) :
    ∃ N, Assigned U Y K N c ∧ ∀ q ∈ K, Disjoint (N q) D := by
  let N := fun q ↦ if q = p then L else M q
  have value : N p = L := by simp [N]
  have other (q) (ne : q ≠ p) : N q = M q := by simp [N,ne]
  refine ⟨N,⟨?_,?_,?_⟩,?_⟩
  · intro q mem
    by_cases eq : q = p
    · rwa [eq,value]
    rw [other _ eq]
    exact rest.cols _ ⟨mem,eq⟩
  · intro q mem
    by_cases eq : q = p
    · rwa [eq,value]
    rw [other _ eq]
    exact rest.size _ ⟨mem,eq⟩
  · intro q mem r inside ne
    by_cases e : q = p
    · have diff := ne.symm.trans_eq e
      rw [e,value,other _ diff]
      exact ((avoid r ⟨inside,diff⟩).mono_right Set.subset_union_right).symm
    rw [other _ e]
    by_cases f : r = p
    · rw [f,value]
      exact (avoid q ⟨mem,e⟩).mono_right Set.subset_union_right
    rw [other _ f]
    exact rest.apart q ⟨mem,e⟩ r ⟨inside,f⟩ ne
  intro q mem
  by_cases eq : q = p
  · rwa [eq,value]
  rw [other _ eq]
  exact (avoid q ⟨mem,eq⟩).mono_right Set.subset_union_left

omit [Fintype E] in
theorem PairTest.lower {C F : Set E} (h : PairTest U Y C F t) (le : b ≤ t) :
    PairTest U Y C F b := fun _ x y ↦ le.trans (h _ x y)

end

section

theorem assignPairs_of_links (many : PreserveMany 𝕜) (make : MakeLink 𝕜)
    (chooseCols : ChooseColumns 𝕜) (keep : KeepColumns 𝕜) : AssignPairs 𝕜 := by
  intro n c p s hn hc
  induction p generalizing s with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro E _ U P K D _ _ _ size _ _
    have empty : K = ∅ := Set.eq_empty_of_forall_notMem fun q m ↦
      ((Set.ncard_pos K.toFinite).mpr ⟨q,m⟩).ne' size
    subst K
    refine ⟨∅,fun _ ↦ ∅,?_,⟨by simp,by simp,by simp⟩,by simp⟩
    simp [overlap,rank_empty]
  | succ p ih =>
    obtain ⟨b,hb,next⟩ := ih (s+c)
    obtain ⟨t,bt,threshold⟩ := many n b hn hb
    obtain ⟨k,ck,protect⟩ := threshold p c hc
    refine ⟨t+k+s,by omega,?_⟩
    intro E _ U P K D exc dir pairs count budget test
    let Y := ⋃₀ P
    obtain ⟨q,qk⟩ := (Set.ncard_pos K.toFinite).mp (by omega)
    let R := K \ {q}
    have sub : R ⊆ K := Set.sdiff_subset
    have size : R.ncard = p := by
      rw [show R = K \ {q} from rfl,Set.ncard_sdiff_singleton_of_mem qk,count]
      omega
    obtain ⟨J,off,num,left,right⟩ := make _ _ q.1 q.2 _ dir (pairs qk) (test q qk)
    have enough : k ≤ nullity (center U Y) (J \ D) := by
      have drop := avoid_nullity (center U Y) J D
      change t + k + s ≤ nullity (center U Y) J at num
      omega
    obtain ⟨S,inside,large,ok⟩ := protect U P R (J \ D) exc dir (sub.trans pairs) size
      (off.mono_right Set.sdiff_subset) (fun r m ↦ (test r (sub m)).lower (by omega)) enough
    have sj := inside.trans Set.sdiff_subset
    obtain ⟨B,bs,L,ls,price,cl,col⟩ := chooseCols U Y q.1 q.2 S c
      (off.mono_right sj) large (Capacity.sub_ind left sj) (Capacity.sub_ind right sj)
    have cut := (paddedExclusion n U B exc).1
    have after := (keep U P B dir price).1
    have cost := (Set.ncard_union_le D L).trans (Nat.add_le_add budget cl.le)
    obtain ⟨B',M,price',rest,dis⟩ := next (center U B) P R (D ∪ L) cut after
      (sub.trans pairs) size cost (fun r m ↦ (ok r m).fewer bs)
    have new := (keep _ _ _ after price').2 q.1 q.2 L col
    have sep : Disjoint L D := Set.disjoint_left.mpr fun _ i ↦ (inside (ls i)).2
    obtain ⟨N,assigned,avoid⟩ := Assigned.insert (K := K) (p := q) rest new cl sep dis
    refine ⟨B ∪ B',N,?_,by rwa [center_union],avoid⟩
    rw [← overlap_pin,price,price',zero_add]

end

section

theorem preserveMany [Fintype 𝕜] : PreserveMany 𝕜 := preserveMany_of_test testPair

theorem assignPairs [Fintype 𝕜] : AssignPairs 𝕜 := assignPairs_of_links preserveMany makeLink chooseColumns keepColumns

theorem allPairs [Fintype 𝕜] : AllPairs 𝕜 := by
  intro n c m hn hc
  choose h _pos useAt using fun k ↦ assignPairs (𝕜 := 𝕜) n c k 0 hn hc
  let bound := (Finset.range (m*m+1)).sup h
  refine ⟨bound+1,Nat.succ_pos _,?_⟩
  intro E _ U P exc dir size high
  let K := tests P
  have le : K.ncard ≤ m*m := by
    have sub : K ⊆ P ×ˢ P := fun _ q ↦ ⟨q.1,q.2.1⟩
    exact (Set.ncard_le_ncard sub).trans_eq (by rw [Set.ncard_prod,size])
  have low : h K.ncard ≤ bound :=
    Finset.le_sup (f := h) (Finset.mem_range.mpr (Nat.lt_succ_of_le le))
  have linked (q : Set E × Set E) (mem : q ∈ K) :
      PairTest U (⋃₀ P) q.1 q.2 (h K.ncard) := by
    refine PairTest.lower ?_ (low.trans (Nat.le_succ _))
    unfold PairTest
    rw [dir.toPieces.omit_pair mem.1 mem.2.1]
    exact high _ mem.1 _ mem.2.1 mem.2.2
  obtain ⟨B,L,zero,assign,_⟩ :=
    useAt K.ncard U P K ∅ exc dir Set.Subset.rfl rfl (by simp) linked
  exact ⟨center U B,L,(paddedExclusion n U B exc).1,(keepColumns _ _ _ dir zero).1,assign⟩

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
