module

public import GroupOptimization.Graphic.Circulation

/-!
# Disjoint tokens and the sums of selected cycles
-/

@[expose] public section

namespace GroupOptimization.Graphic

open GainGraphs Finset

variable {V E G : Type*} [DecidableEq E]

structure Cycles (D : GainMultidigraph V E G) (S : Finset E) where
  count : ℕ
  cycle : Fin count → SimpleCycle D
  apart : Pairwise fun i j ↦ Disjoint (cycle i).arcs.toFinset (cycle j).arcs.toFinset
  cover : (univ.biUnion fun j ↦ (cycle j).arcs.toFinset) = S

namespace Cycles

variable {D : GainMultidigraph V E G} {S : Finset E} (Z : Cycles D S)

def arcs (J : Finset (Fin Z.count)) : Finset E :=
  J.biUnion fun j ↦ (Z.cycle j).arcs.toFinset

@[simp] theorem all : Z.arcs univ = S := Z.cover

theorem arc_iff {a : E} {J : Finset (Fin Z.count)} :
    a ∈ Z.arcs J ↔ ∃ i ∈ J, a ∈ (Z.cycle i).arcs := by simp [arcs]

theorem subset (J) : Z.arcs J ⊆ S := by
  refine Finset.Subset.trans ?_ Z.all.subset
  exact biUnion_subset_biUnion_of_subset_left _ (subset_univ J)

theorem mem {i a} (ha : a ∈ (Z.cycle i).arcs) : a ∈ S :=
  Z.subset univ (Z.arc_iff.mpr ⟨i,mem_univ _,ha⟩)

theorem sum_arcs {A : Type*} [AddCommMonoid A] (f : E → A) (J) :
    ∑ a ∈ Z.arcs J, f a = ∑ i ∈ J, ((Z.cycle i).arcs.map f).sum := by
  rw [arcs, sum_biUnion]
  · exact sum_congr rfl fun i _ ↦ List.sum_toFinset f (List.Nodup.of_map _ (Z.cycle i).nodupVerts)
  · exact fun _ _ _ _ h ↦ Z.apart h

theorem sum_all {A : Type*} [AddCommMonoid A] (f : E → A) :
    ∑ a ∈ S, f a = ∑ i, ((Z.cycle i).arcs.map f).sum :=
  by simpa using Z.sum_arcs f univ

theorem net [DecidableEq V] (J) : ∑ a ∈ Z.arcs J, unitArc D a = 0 := by
  rw [Z.sum_arcs]
  simp [cycle_net]

def prepend (C : SimpleCycle D) (hc : ∀ a ∈ C.arcs, a ∈ S)
    (Y : Cycles D (S \ C.arcs.toFinset)) : Cycles D S where
  count := Y.count + 1
  cycle := Fin.cons C Y.cycle
  apart := by
    have hp (i) : Disjoint C.arcs.toFinset (Y.cycle i).arcs.toFinset :=
      disjoint_left.mpr fun _ h h' ↦
        (mem_sdiff.mp (Y.mem (List.mem_toFinset.mp h'))).2 h
    rw [pairwise_fin_succ_iff]
    simp only [Fin.cons_succ, Fin.cons_zero]
    exact ⟨fun i ↦ (hp i).symm,hp,Y.apart⟩
  cover := by
    ext a
    have he : (∃ i, a ∈ (Y.cycle i).arcs) ↔ a ∈ S ∧ a ∉ C.arcs := by
      simpa using (Y.arc_iff (a := a) (J := univ)).symm
    simp only [mem_biUnion,mem_univ,true_and,List.mem_toFinset,Fin.exists_fin_succ,
      Fin.cons_zero,Fin.cons_succ,he]
    exact ⟨fun h ↦ h.elim (hc _) And.left, fun h ↦ or_iff_not_imp_left.mpr fun h' ↦ ⟨h,h'⟩⟩

theorem of_balance [Fintype V] [DecidableEq V] (h : ∑ a ∈ S, unitArc D a = 0) :
    Nonempty (Cycles D S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with rfl | ne
    · exact ⟨⟨0, Fin.elim0, fun i ↦ i.elim0, by simp⟩⟩
    obtain ⟨C,hc⟩ := cycle_of_balance h ne
    have hs : C.arcs.toFinset ⊆ S := fun a ha ↦ hc a (List.mem_toFinset.mp ha)
    have hn : S \ C.arcs.toFinset ⊂ S := by
      obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil C.arcs C.nonempty
      exact ⟨sdiff_subset,fun e ↦ (mem_sdiff.mp (e (hc _ ha))).2 (List.mem_toFinset.mpr ha)⟩
    have hz := sum_sdiff hs (f := unitArc D)
    rw [h,List.sum_toFinset _ (List.Nodup.of_map _ C.nodupVerts),cycle_net,add_zero] at hz
    obtain ⟨Y⟩ := ih _ hn hz
    exact ⟨prepend C hc Y⟩

end Cycles
end GroupOptimization.Graphic
