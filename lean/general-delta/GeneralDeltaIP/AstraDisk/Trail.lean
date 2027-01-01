import GeneralDeltaIP.AstraDisk.Thread

/-! # Evenness and local connectedness give an Euler tour of incidences -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

namespace Book

variable {I J E V F : Type} {a b : E → V} {c d : E → F}
    {l r : I → F} {x y z : F} {u v : V}
    {s t : Mark I F} {L M N : List (Mark I F)}
    {S T : Finset I} {i : I}

structure Local (l r : I → F) (S : Finset I) : Prop where
  even : ∀ f : Bits F, ∑ i ∈ S, (f (l i) + f (r i)) = 0
  same : ∀ f : Bits F, (∀ i ∈ S, f (l i) = f (r i)) →
    ∃ z, ∀ i ∈ S, f (l i) = z ∧ f (r i) = z

def used (L : List (Mark I F)) := (L.map Mark.key).toFinset

lemma mem_used : i ∈ used L ↔ ∃ s ∈ L, s.key = i := by
  simp [used]

lemma Trail.extend (p : Trail l r L x y) (m : i ∉ used L) (k : l i = y ∨ r i = y) :
    ∃ z N, Trail l r N x z ∧ used N = insert i (used L) := by
  have ex : ∃ t : Mark I F, t.key = i ∧ t.src = y ∧ sound l r t := by
    rcases k with rfl|rfl
    · exact ⟨⟨i,l i,r i⟩,rfl,rfl,rfl⟩
    exact ⟨⟨i,r i,l i⟩,rfl,rfl,pair_comm ..⟩
  obtain ⟨t,rfl,eq,step⟩ := ex
  refine ⟨t.dst,L ++ [t],⟨p.spells.add ⟨eq.symm,rfl⟩,?_,?_⟩,?_⟩
  · intro s h
    rcases List.mem_append.mp h with a|a
    · exact p.step _ a
    rwa [List.mem_singleton.mp a]
  · rw [List.map_append,List.nodup_append]
    refine ⟨p.unique,by simp,?_⟩
    simp only [used,List.mem_toFinset] at m
    simp only [List.map_singleton,List.mem_singleton]
    rintro u hu v rfl rfl
    exact m hu
  ext j
  simp [used]

lemma Trail.rotate (p : Trail l r L x x) (m : i ∈ used L) (k : l i = z ∨ r i = z) :
    ∃ N, Trail l r N z z ∧ used N = used L := by
  obtain ⟨s,sm,rfl⟩ := mem_used.mp m
  have hit : z ∈ ({s.src,s.dst} : Set F) := (p.step s sm).ge (by
    rcases k with rfl|rfl <;> simp)
  obtain ⟨P,Q,rfl⟩ := List.mem_iff_append.mp sm
  have first := p.cycle
  rcases hit with rfl|h
  · exact ⟨_,first,by ext; simp [used,or_comm]⟩
  obtain rfl : z = s.dst := h
  have a := first.spells.2
  have b : Trail l r ((Q ++ P) ++ [s]) s.dst s.dst := by
    refine ⟨a.add ⟨rfl,rfl⟩,?_,?_⟩
    · intro t k
      apply p.step
      simp only [List.mem_append,List.mem_cons] at *
      tauto
    exact ((List.perm_append_comm (l₁ := [s]) (l₂ := Q ++ P)).map _).nodup_iff.mp first.unique
  exact ⟨_,b,by ext; simp [used,or_comm]⟩

def attains (l r : I → F) (T : Finset I) := ∃ x y L, Trail l r L x y ∧ used L = T

lemma Local.maximal [Fintype I] (_g : Local l r S) (m : i ∈ S) :
    ∃ L x y, Trail l r L x y ∧ (used L).Nonempty ∧ used L ⊆ S ∧
    ∀ i ∈ S, i ∉ used L → ¬attains l r (insert i (used L)) := by
  let A := Finset.univ.filter (fun T : Finset I ↦ T ⊆ S ∧ attains l r T)
  let t : Mark I F := ⟨i,l i,r i⟩
  have a : Trail l r [t] (l i) (r i) :=
    ⟨⟨rfl,rfl⟩,fun _ h ↦ by rw [List.mem_singleton.mp h]; rfl,by simp⟩
  have ne : A.Nonempty :=
    ⟨{i},Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.singleton_subset_iff.mpr m,
      _,_,_,a,by simp [used,t]⟩⟩
  obtain ⟨T,m,k⟩ := Finset.exists_max_image A Finset.card ne
  obtain ⟨_,sub,x,y,L,p,rfl⟩ := Finset.mem_filter.mp m
  refine ⟨L,x,y,p,?_,sub,fun i h fresh q ↦ ?_⟩
  · have a' : ({i} : Finset I) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.singleton_subset_iff.mpr ‹i ∈ S›,_,_,_,a,by simp [used,t]⟩
    exact Finset.card_pos.mp ((by simp : 0 < ({i} : Finset I).card).trans_le (k _ a'))
  have le := k (insert i (used L)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.insert_subset h sub,q⟩)
  rw [Finset.card_insert_of_notMem fresh] at le
  omega

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
