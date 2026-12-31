import GeneralDeltaIP.FlowEquality.Words
import GeneralDeltaIP.CriticalStep.Component

/-! # Deletion and assembly on physical regions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open GainGraphs PackingTransversals Finset BrambleWall Packing Critical
open scoped Classical
open private Joins Joins.step Joins.refl from GeneralDeltaIP.LiveCore.Results

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R T U X : Finset V} {S : Finset (State V)} {d k : ℕ} {H : AddSubgroup G}

theorem gains_le : gains f γ R ≤ H ↔ Trapped (gainLift f γ) (both R) H := by
  rw [gains,AddSubgroup.closure_le]
  constructor
  · exact fun h C sub ↦ h ⟨C,sites_sub.mpr sub,rfl⟩
  rintro h _ ⟨C,sub,rfl⟩
  exact h C (sites_sub.mp sub)

theorem gains_mono (sub : R ⊆ T) : gains f γ R ≤ gains f γ T :=
  AddSubgroup.closure_mono fun _ ⟨C,h,eq⟩ ↦ ⟨C,h.trans sub,eq⟩

theorem cycle_mem (C : SimpleCycle (gainLift f γ)) (sub : sites C.verts ⊆ R) :
    C.gain ∈ gains f γ R := AddSubgroup.subset_closure ⟨C,sub,rfl⟩

def Solved (f : I → Dart V) (γ : I → G) (R : Finset V) (d : ℕ) : Prop :=
  ∃ X : Finset V, X.card ≤ d ∧ ∀ g ∈ gains f γ (R \ X), Realized f γ R g

theorem Solved.weaken (h : Solved f γ R d) (le : d ≤ k) : Solved f γ R k := by
  obtain ⟨X,small,ok⟩ := h
  exact ⟨X,small.trans le,ok⟩

theorem Solved.prepend (h : Solved f γ (R \ X) d) (le : X.card + d ≤ k) :
    Solved f γ R k := by
  obtain ⟨Y,small,ok⟩ := h
  refine ⟨X ∪ Y,(card_union_le ..).trans ((Nat.add_le_add_left small _).trans le),?_⟩
  rw [← sdiff_sdiff_left]
  exact fun g hg ↦ (ok g hg).mono sdiff_subset

theorem cycle_live (C : SimpleCycle (gainLift f γ)) : Live (directed f) C.verts := by
  refine ⟨⟨_,cycle_start_mem C⟩,fun v hv ↦ ?_⟩
  simp only [SimpleCycle.verts,List.mem_toFinset] at hv
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
  exact ⟨_,(cycle_visit C).mp (head_mem_verts _ he),_,reading f γ e⟩

theorem cycle_strong [Fintype V] (C : SimpleCycle (gainLift f γ)) :
    SimpleIsStronglyConnectedSet (directed f) C.verts := by
  refine ⟨(cycle_live C).1,fun x hx y hy ↦ ?_⟩
  have free : C.toWalk.Avoids (univ \ C.verts) :=
    fun _ h k ↦ (mem_sdiff.mp k).2 ((cycle_visit C).mp h)
  obtain ⟨Q,hs,ht,hv⟩ := reach_iff_avoiding.mp (cycle_reaches C free hx hy)
  have ch : Q.verts.IsChain (fun u v ↦ (directed f).Adj u v ∧ v ∈ C.verts) := by
    refine Q.chain.imp_of_mem_imp fun _ v _ h edge ↦ ?_
    obtain ⟨e,rfl,rfl⟩ := edge
    exact ⟨⟨_,reading f γ e⟩,by simpa using hv _ h⟩
  have base : Joins (directed f) C.verts x Q.start := hs.symm ▸ Joins.refl _ hx
  exact ht ▸ ch.induction (Joins (directed f) C.verts x) Q.verts
    (fun _ _ e prev ↦ Joins.step prev e.1 e.2) (fun _ ↦ base) Q.finish (List.getLast_mem _)

theorem Solved.split [Fintype V] (block : Block f R S)
    (h : Solved f γ (sites S) d) (k' : Solved f γ (R \ sites S) k) :
    Solved f γ R (d+k) := by
  obtain ⟨X,small,a⟩ := h
  obtain ⟨Y,tiny,b⟩ := k'
  refine ⟨X ∪ Y,(card_union_le ..).trans (Nat.add_le_add small tiny),?_⟩
  have le : gains f γ (R \ (X ∪ Y)) ≤ gains f γ (sites S \ X) ⊔
      gains f γ ((R \ sites S) \ Y) := by
    apply gains_le.mpr
    intro C sub
    have within := sites_sub.mpr sub
    have inside := within.trans sdiff_subset
    by_cases dis : Disjoint (sites S) (sites C.verts)
    · apply le_sup_right (α := AddSubgroup G)
      apply cycle_mem
      intro v hv
      obtain ⟨hr,hxy⟩ := mem_sdiff.mp (within hv)
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hr,disjoint_right.mp dis hv⟩,
        fun hy ↦ hxy (mem_union_right _ hy)⟩
    apply le_sup_left (α := AddSubgroup G)
    apply cycle_mem
    have hs : sites C.verts ⊆ sites S := by
      rcases block.orient inside (cycle_strong C) (cycle_live C) dis with e | e
      · exact sites_mono e
      simpa only [sites_reverse] using sites_mono e
    exact fun _ hv ↦ mem_sdiff.mpr ⟨hs hv,fun hx ↦
      (mem_sdiff.mp (within hv)).2 (mem_union_left _ hx)⟩
  intro g hg
  obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp (le hg)
  exact (a x hx).add (b y hy) disjoint_sdiff_self_right block.sub sdiff_subset

end GroupOptimization.GeneralDeltaIP.Flow.Equality
