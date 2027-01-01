import GeneralDeltaIP.Paper3.KpLow
import GeneralDeltaIP.CliqueBalanced.Select
import GeneralDeltaIP.SignedClosed.Results

/-! # A two-connected closed core meeting all clique branches -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

open Signed

variable {n : ℕ} {G : Net V} {S D A : Set V} {L : Fin n → Set V}

structure Robust (G : Net V) (S : Set V) : Prop where
  linked : Signed.Connected G S
  remove : ∀ v, Signed.Connected G (S \ {v})

/- A component after deleting a vertex, with the deleted vertex put back,
contains all simple paths between its vertices. -/
omit [Fintype V] in
theorem component_closed {x v : V} :
    Closed G S ({v} ∪ {y | Signed.Joined G (S \ {v}) x y}) := by
  intro a ha b hb l U path sub y hy
  by_cases eq : y = v
  · exact .inl eq
  right
  obtain ⟨i,j,P,Q,p,q,rfl,cross,_⟩ := path.split hy
  by_cases miss : v ∉ P
  · have start : Signed.Joined G (S \ {v}) x a :=
      ha.resolve_left (fun e ↦ miss ((show a = v from e) ▸ p.left))
    exact start.trans ⟨i,P,fun z hz ↦ ⟨sub (.inl hz),fun e ↦
      miss ((show z = v from e) ▸ hz)⟩,p⟩
  have off : v ∉ Q := by
    intro hit
    have mem : v ∈ P ∩ Q := ⟨not_not.mp miss,hit⟩
    rw [cross] at mem
    exact eq (Eq.symm mem)
  have last : Signed.Joined G (S \ {v}) x b :=
    hb.resolve_left (fun e ↦ off ((show b = v from e) ▸ q.right))
  exact last.trans ⟨j,Q,fun z hz ↦ ⟨sub (.inr hz),fun e ↦
    off ((show z = v from e) ▸ hz)⟩,q.reverse⟩

omit [Fintype V] in
theorem link_branches (full : Full G L) {i j : Fin n} {x y : V}
    (hx : x ∈ L i) (hy : y ∈ L j) (li : L i ⊆ S) (lj : L j ⊆ S) :
    Signed.Joined G S x y := by
  by_cases h : i = j
  · subst j
    exact (full.2.2.1 i _ hx _ hy).mono li
  obtain ⟨b,a,ha,c,hc,edge⟩ := full.2.2.2 _ _ h
  exact ((full.2.2.1 i _ hx _ ha).mono li |>.extend edge (lj hc)).trans
    ((full.2.2.1 j _ hc _ hy).mono lj)

theorem robust_core (large : 3 ≤ n) (full : Full G L) (sub : ∀ i, L i ⊆ D) :
    ∃ S ⊆ D, Closed G D S ∧ Full G (fun i ↦ L i ∩ S) ∧ Robust G S := by
  let family := {S : Set V | S ⊆ D ∧ Closed G D S ∧ ∀ i, (L i ∩ S).Nonempty}
  have mem : D ∈ family := by
    refine ⟨Set.Subset.rfl,fun _ _ _ _ _ _ _ h ↦ h,fun i ↦ ?_⟩
    obtain ⟨x,hx⟩ := full.1 i
    exact ⟨x,hx,sub i hx⟩
  obtain ⟨S,⟨inc,closed,hit⟩,least⟩ := Set.exists_min_image family Set.ncard family.toFinite ⟨D,mem⟩
  let C := fun i ↦ L i ∩ S
  have model : Full G C := closedModel G L D S full closed sub hit
  have cut (v : V) : Signed.Connected G (S \ {v}) := by
    obtain ⟨i,miss⟩ : ∃ i, v ∉ C i := by
      let a : Fin n := ⟨0,by omega⟩
      let b : Fin n := ⟨1,by omega⟩
      by_contra! all
      exact Set.disjoint_left.mp (model.2.1 (show a ≠ b by simp [a,b])) (all a) (all b)
    obtain ⟨x,hx⟩ := model.1 i
    let T := {v} ∪ {y | Signed.Joined G (S \ {v}) x y}
    have within (j : Fin n) (off : v ∉ C j) : C j ⊆ S \ {v} := by
      intro y hy
      exact ⟨hy.2,fun eq ↦ off ((show y=v from eq) ▸ hy)⟩
    have small : S ∩ T ∈ family := by
      refine ⟨Set.inter_subset_left.trans inc,?_,?_⟩
      · intro u hu w hw b P p subP
        have here := closed _ hu.1 _ hw.1 b P p subP
        exact Set.subset_inter here (component_closed _ hu.2 _ hw.2 _ _ p here)
      intro j
      by_cases hv : v ∈ C j
      · exact ⟨v,hv.1,hv.2,.inl rfl⟩
      obtain ⟨y,hy⟩ := model.1 j
      exact ⟨y,hy.1,hy.2,.inr (link_branches model hx hy (within _ miss) (within _ hv))⟩
    have all : S ⊆ S ∩ T :=
      (Set.eq_of_subset_of_ncard_le Set.inter_subset_left (least _ small)).symm.subset
    have reach (y) (hy : y ∈ S \ {v}) : Signed.Joined G (S \ {v}) x y :=
      (all hy.1).2.resolve_left hy.2
    exact fun y hy z hz ↦ (reach y hy).symm.trans (reach z hz)
  refine ⟨S,inc,closed,model,?_,cut⟩
  intro x hx y hy
  have count : 3 ≤ S.ncard := by
    choose z hz using model.1
    have inj : Injective z := fun i j eq ↦ by_contra fun ne ↦
      Set.disjoint_left.mp (model.2.1 ne) (hz i) (eq.symm ▸ hz j)
    have bound := Set.ncard_le_ncard (show Set.range z ⊆ S by rintro _ ⟨i,rfl⟩; exact (hz i).2)
    rw [Set.ncard_range_of_injective inj,Nat.card_fin] at bound
    exact large.trans bound
  obtain ⟨v,hv⟩ : ∃ v, v ∉ ({x,y} : Set V) := by
    by_contra! all
    have low := (Set.ncard_le_ncard (show S ⊆ ({x,y} : Set V) from fun v _ ↦ all v)).trans
      (Set.ncard_insert_le x {y})
    rw [Set.ncard_singleton] at low
    omega
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hv
  exact (cut v x ⟨hx,Ne.symm hv.1⟩ y ⟨hy,Ne.symm hv.2⟩).mono Set.sdiff_subset

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
