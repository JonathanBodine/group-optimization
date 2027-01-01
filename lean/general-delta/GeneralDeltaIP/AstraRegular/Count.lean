import GeneralDeltaChallenges.AstraRegularCount
import GeneralDeltaIP.Paper2.TUTrees

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open StarRefinement
open scoped Classical
open private joined_self joined_rev joined_cat joined_link same_far below_iff reach_deleted_end
  from GroupOptimization.TU.StarRefinement
open private ports port_mem port_size from GroupOptimization.TU.LaminarTreeAlg

namespace Sides

variable {T : SumTree} {n : ℕ} {k l : Link} {a b : ℕ}

abbrev without (ls : List Link) (l : Link) := ls.filter (fun k ↦ k.id != l.id)

def far (T : SumTree) (a : ℕ) (l : Link) :=
  (T.bags.map Bag.id).toFinset.filter fun x ↦ ¬ joined (without T.links l) a x

def opp (l : Link) (a b : ℕ) := (a = l.left ∧ b = l.right) ∨ (a = l.right ∧ b = l.left)

theorem partner (inc : l.incident a) : ∃ b, opp l a b :=
  inc.elim (fun e ↦ ⟨_,.inl ⟨e,rfl⟩⟩) (fun e ↦ ⟨_,.inr ⟨e,rfl⟩⟩)

theorem facts (h : T.topology) (hl : l ∈ T.links) (o : opp l a b) :
    a ∈ T.bags.map Bag.id ∧ b ∈ T.bags.map Bag.id ∧
      ¬ joined (without T.links l) a b := by
  obtain ⟨x,y,no⟩ := h.2.2.2.1 l hl
  rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨x,y,no⟩
  exact ⟨y,x,fun t ↦ no (joined_rev t)⟩

theorem close (h : T.topology) (hl : l ∈ T.links) (hk : k ∈ T.links) (ne : l ≠ k)
    (o : opp l a b) : joined (without T.links k) a b := by
  have diff : l.id ≠ k.id := fun e ↦ ne (List.inj_on_of_nodup_map h.2.2.1 hl hk e)
  have m : l ∈ without T.links k := List.mem_filter.mpr ⟨hl,by simpa using diff⟩
  rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact joined_link m
  exact joined_rev (joined_link m)

theorem apart (h : T.topology) (hl : l ∈ T.links) (hk : k ∈ T.links)
    (il : l.incident a) (ik : k.incident a) (ne : l ≠ k)
    {x} (hx : x ∈ T.bags.map Bag.id) (off : ¬ joined (without T.links k) a x) :
    joined (without T.links l) a x := by
  obtain ⟨b,o⟩ := partner ik
  obtain ⟨ha,hb,ab⟩ := facts h hk o
  have xb := same_far h hk ha hx hb off ab
  by_contra miss
  have diff : ¬ joined (without T.links l) x b :=
    fun e ↦ miss (joined_cat (close h hk hl ne.symm o) (joined_rev e))
  have xl := reach_deleted_end h hl (fun _ e ↦ (List.mem_filter.mp e).1) xb diff
  apply off
  apply joined_rev
  refine joined_cat xl ?_
  rcases il with rfl|rfl
  · exact joined_self ..
  exact close h hl hk ne (.inl ⟨rfl,rfl⟩)

theorem smaller (h : T.topology) (hl : l ∈ T.links) (hk : k ∈ T.links)
    (o : opp l a b) (ik : k.incident b) (ne : l ≠ k) : (far T b k).card < (far T a l).card := by
  obtain ⟨_,hb,off⟩ := facts h hl o
  have il : l.incident b := o.elim (fun t ↦ .inr t.2) (fun t ↦ .inl t.2)
  apply Finset.card_lt_card
  refine ⟨fun x m ↦ ?_,fun back ↦ ?_⟩
  · obtain ⟨m,no⟩ := Finset.mem_filter.mp m
    have reach := apart h hl hk il ik ne (List.mem_toFinset.mp m) no
    exact Finset.mem_filter.mpr ⟨m,fun ax ↦ off (joined_cat ax (joined_rev reach))⟩
  exact (Finset.mem_filter.mp (back (Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr hb,off⟩))).2 (joined_self ..)

open Finset

def real (b : Bag) (n : ℕ) := univ.filter (fun i : Fin n ↦ i.val ∈ b.labels)
def other (T : SumTree) (b : Bag) (l : Link) := (ports T.links b).toFinset.erase l

theorem labels (h : T.labelling n) {b : Bag} (hb : b ∈ T.bags) (l : Link) :
    b.edges ≤ (real b n).card + l.keys.length + ∑ k ∈ other T b l, k.keys.length := by
  let keys (k : Link) := k.keys.toFinset
  let phys := (real b n).image Fin.val
  let all := univ.image b.label
  have sub : all ⊆ (phys ∪ keys l) ∪ (other T b l).biUnion keys := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have mem : b.label i ∈ b.labels := Set.mem_range_self i
    by_cases lt : b.label i < n
    · exact mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨⟨_,lt⟩,mem_filter.mpr ⟨mem_univ _,mem⟩,rfl⟩))
    obtain ⟨k,hk,inc,key⟩ := (h.2.2.2.2 b hb _ (by omega)).mp mem
    by_cases eq : k = l
    · subst k
      exact mem_union_left _ (mem_union_right _ (List.mem_toFinset.mpr key))
    exact mem_union_right _ (mem_biUnion.mpr ⟨k,
      mem_erase.mpr ⟨eq,List.mem_toFinset.mpr (port_mem.mpr ⟨hk,inc⟩)⟩,List.mem_toFinset.mpr key⟩)
  have size : all.card = b.edges := by
    simp [all,card_image_of_injective _ (h.1 b hb).1]
  rw [← size]
  refine (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add ?_ ?_))
  · exact (card_union_le ..).trans (Nat.add_le_add card_image_le (List.toFinset_card_le ..))
  exact card_biUnion_le.trans (sum_le_sum fun _ _ ↦ List.toFinset_card_le ..)

theorem member {b : Bag} (m : k ∈ other T b l) : k ≠ l ∧ k ∈ T.links ∧ k.incident b.id :=
  ⟨(mem_erase.mp m).1,port_mem.mp (List.mem_toFinset.mp (mem_erase.mp m).2)⟩

theorem sites (h : T.proper n) (hl : l ∈ T.links) {b : Bag} (hb : b ∈ T.bags)
    (o : opp l a b.id) :
    (real b n).card + ∑ k ∈ other T b l, (T.below b.id k n).ncard ≤ (T.below a l n).ncard := by
  obtain ⟨ha,hb',off⟩ := facts h.1 hl o
  have il : l.incident b.id := o.elim (fun t ↦ .inr t.2) (fun t ↦ .inl t.2)
  let Y (k : Link) := (T.below b.id k n).toFinset
  have pair : Set.PairwiseDisjoint ↑(other T b l) Y := by
    intro i hi j hj ne
    obtain ⟨_,h₁,i₁⟩ := member hi
    obtain ⟨_,h₂,i₂⟩ := member hj
    apply disjoint_left.mpr
    intro x u v
    obtain ⟨c,⟨hc,hx⟩,_⟩ := h.2.1.2.1 x
    have p := (below_iff h.1 h.2.1 hb' h₁ hc hx).mp (Set.mem_toFinset.mp u)
    have q := (below_iff h.1 h.2.1 hb' h₂ hc hx).mp (Set.mem_toFinset.mp v)
    exact p (apart h.1 h₁ h₂ i₁ i₂ ne (List.mem_map_of_mem hc) q)
  have dis : Disjoint (real b n) ((other T b l).biUnion Y) := by
    apply disjoint_left.mpr
    intro x u v
    obtain ⟨k,hk,m⟩ := mem_biUnion.mp v
    exact (below_iff h.1 h.2.1 hb' (member hk).2.1 hb (mem_filter.mp u).2).mp
      (Set.mem_toFinset.mp m) (joined_self ..)
  have sub : real b n ∪ (other T b l).biUnion Y ⊆ (T.below a l n).toFinset := by
    intro x hx
    apply Set.mem_toFinset.mpr
    rcases mem_union.mp hx with u|v
    · exact (below_iff h.1 h.2.1 ha hl hb (mem_filter.mp u).2).mpr off
    obtain ⟨k,hk,m⟩ := mem_biUnion.mp v
    obtain ⟨neq,hk',ik⟩ := member hk
    obtain ⟨c,⟨hc,hx⟩,_⟩ := h.2.1.2.1 x
    have p := (below_iff h.1 h.2.1 hb' hk' hc hx).mp (Set.mem_toFinset.mp m)
    have reach := apart h.1 hl hk' il ik neq.symm (List.mem_map_of_mem hc) p
    exact (below_iff h.1 h.2.1 ha hl hc hx).mpr fun ax ↦ off (joined_cat ax (joined_rev reach))
  have bound := card_le_card sub
  rw [card_union_of_disjoint dis,card_biUnion pair] at bound
  simpa only [Y,Set.toFinset_card,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] using bound

theorem lower (h : T.proper n) (hl : l ∈ T.links) (inc : l.incident a) :
    l.keys.length < (T.below a l n).ncard := by
  induction eq : (far T a l).card using Nat.strong_induction_on generalizing a l with
  | ind m ih =>
    obtain ⟨b,o⟩ := partner inc
    obtain ⟨B,hb,rfl⟩ := List.mem_map.mp (facts h.1 hl o).2.1
    have ib : l.incident B.id := o.elim (fun t ↦ .inr t.2) (fun t ↦ .inl t.2)
    have big := (port_size h hb (port_mem.mpr ⟨hl,ib⟩)).1
    have compact := labels h.2.1 hb l
    have room := sites h hl hb o
    have small : (∑ k ∈ other T B l, k.keys.length) ≤
        ∑ k ∈ other T B l, (T.below B.id k n).ncard := by
      refine sum_le_sum fun k hk ↦ ?_
      obtain ⟨ne,mem,ik⟩ := member hk
      exact (ih _ ((smaller h.1 hl mem o ik ne.symm).trans_eq eq) mem ik rfl).le
    omega

end Sides

theorem properSides : ProperSides := by
  intro T n h l hl
  have x := Sides.lower h hl (a := l.left) (.inl rfl)
  have y := Sides.lower h hl (a := l.right) (.inr rfl)
  have ne := (h.1.2.2.2.1 l hl).2.2
  unfold SumTree.below at x y
  rw [ite_eq_left (joined_self ..)] at x
  rw [ite_eq_right ne] at y
  exact ⟨y,x⟩

theorem signedTrees : SignedTrees := ⟨Paper.S2.signedLaminarTrees,properSides⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular
