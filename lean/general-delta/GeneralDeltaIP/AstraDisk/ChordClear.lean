import GeneralDeltaIP.AstraDisk.ChordCut

/-! # No pair of edges crosses in the resulting linear order -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

namespace Book

variable {E V F : Type} {a b : E → V} {c d : E → F}
    {P : Set V} {x : F} {s t : Record E F} {i j : Port E}
    {L M N : List (Record E F)} {A B C : List (Port E)}

lemma count_eq (A : Finset (Port E)) (p : Port E) :
    count A p.1 = 0 ↔ (p ∈ A ↔ twin p ∈ A) := by
  rcases p with ⟨e,_|_⟩ <;> by_cases l : (e,true) ∈ A <;> by_cases r : (e,false) ∈ A <;>
    simp [count,twin,l,r,doubleZero]

lemma close_middle {p : Port E} 
    (hp : p ∈ A) (hq : twin p ∈ A) (eq : i.1 = j.1)
    (ne : p.1 ≠ i.1) (h : Close Prod.fst A p.1) :
    p ∈ middle A i j ↔ twin p ∈ middle A i j := by
  have no (q : Port E) (m : q ∈ A) (l : q.1 = p.1) :
      loc A q ≠ loc A i ∧ loc A q ≠ loc A j := by
    refine ⟨fun e ↦ ne (l.symm.trans (congrArg Prod.fst (loc_inj m e))),
      fun e ↦ ne (l.symm.trans ((congrArg Prod.fst (loc_inj m e)).trans eq.symm))⟩
  have := no p hp rfl
  have := no (twin p) hq rfl
  have := h _ hp _ hq rfl rfl
  have := h _ hq _ hp rfl rfl
  simp only [middle,mem_ofPred_eq]
  omega

lemma Cluster.complete (k : Cluster a b c d (active a b) L x) (p : Port E) :
    p ∈ names L := (k.keys _).mpr (owner_mem a b _)

lemma Cluster.flat [Fintype E] (g : Plan a b c d)
    (k : Cluster a b c d (active a b) (L ++ s :: (M ++ t :: N)) x)
    (eq : s.key.1 = t.key.1)
    (long : ¬ Close Prod.fst (names (L ++ s :: (M ++ t :: N))) s.key.1) :
    ∀ e, e ≠ s.key.1 → count (used M) e = 0 := by
  obtain ⟨f,cut⟩ := g.chord k.trail eq
  have const := k.span f (by
    intro e l r h
    have ne : e ≠ s.key.1 := fun d ↦ long (d ▸ h)
    have zero : count (used M) e = 0 := by
      rw [count_eq _ (e,false),located k.trail.unique (k.complete _),
        located k.trail.unique (k.complete _)]
      exact close_middle (k.complete _) (k.complete _) eq ne h
    exact add_right_cancel (((cut e ne).symm.trans zero).trans (doubleZero _).symm))
  intro e ne
  rw [cut e ne,const (a e) (.inl (mem_range_self _)) (b e) (.inr (mem_range_self _)),doubleZero]

lemma Cluster.edges [Fintype E] (g : Plan a b c d)
    (k : Cluster a b c d (active a b) L x) : Clear Prod.fst (names L) := by
  intro i hi j hj p hp q hq ij jp pq ip jq
  obtain ⟨A,s,B,t,C,rfl,rfl,rfl⟩ := mark_pair k.trail.unique hi hp (ij.trans jp)
  have long : ¬Close Prod.fst (names (A ++ s :: (B ++ t :: C))) s.key.1 :=
    fun h ↦ by have := h _ hi _ hp rfl ip.symm (ij.trans jp); omega
  by_contra ne
  have count := Cluster.flat g k ip long j.1 (Ne.symm ne)
  have inB : j ∈ used B := (located k.trail.unique hj).mpr ⟨ij,jp⟩
  have eq : q = twin j := (both jq.symm).resolve_left (by rintro rfl; omega)
  have hit := ((count_eq _ j).mp count).mp inB
  rw [← eq] at hit
  exact pq.not_ge ((located k.trail.unique hq).mp hit).2.le

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
