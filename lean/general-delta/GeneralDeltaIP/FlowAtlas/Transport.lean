import GeneralDeltaIP.FlowAtlas.Roots

/-! # Numbered quotient lifts, preserving individual arc occurrences -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

namespace Atlas

open GroupConstrainedIP FlowPrivate Terminals ResiduePatterns Stable
open Terrain.Sorted.Farm

variable {G : Type} [AddCommGroup G] {g r n m : ℕ} {J : Instance G}

abbrev Id (n : ℕ) := Fin (number n).n
variable (R : J.Roots (Fin m)) (H : AddSubgroup G)

def start (k : Id m) := (number J.n).e.symm (R.graph.tail ((number m).e k))
def stop (k : Id m) := (number J.n).e.symm (R.graph.head ((number m).e k))

def graph : GainMultidigraph (Id J.n) (Id m) (G ⧸ H) where
  tail := start R
  head := stop R
  gain k := (QuotientAddGroup.mk' H) (R.graph.gain ((number m).e k))

theorem upPath {x y} {l : List (Fin m × Bool)} (h : Follows R.graph x l y) :
    Follows (graph R H) ((number J.n).e.symm x) (l.map (number m).e.symm)
      ((number J.n).e.symm y) := by
  induction l generalizing x with
  | nil => exact congrArg _ (show x = y from h)
  | cons j l ih =>
    obtain ⟨eq,f⟩ := h
    simp only [List.map_cons,Follows,graph,start,stop,Equiv.apply_symm_apply,eq]
    exact ⟨trivial,ih f⟩

theorem downPath {x y} {l : List (Id m)} (h : Follows (graph R H) x l y) :
    Follows R.graph ((number J.n).e x) (l.map (number m).e) ((number J.n).e y) := by
  induction l generalizing x with
  | nil => exact congrArg _ (show x = y from h)
  | cons j l ih =>
    obtain ⟨eq,f⟩ := h
    subst x
    exact ⟨by simp [graph,start],by simpa only [graph,stop,Equiv.apply_symm_apply] using ih f⟩

def up (w : Walk R.graph) : Walk (graph R H) :=
  ⟨_,_,_,upPath R H w.follows⟩

def down (w : Walk (graph R H)) : Walk R.graph :=
  ⟨_,_,_,downPath R H w.follows⟩

theorem upGain (w : Walk R.graph) :
    (up R H w).gain = (QuotientAddGroup.mk' H) w.gain := by
  simp [up,Walk.gain,List.map_map,Function.comp_def,graph,map_list_sum]

theorem downGain (w : Walk (graph R H)) :
    (QuotientAddGroup.mk' H) (down R H w).gain = w.gain := by
  simp [down,Walk.gain,List.map_map,Function.comp_def,graph,map_list_sum]

def cycle (z : SimpleCycle (graph R H)) : SimpleCycle R.graph where
  toWalk := down R H z.toWalk
  closed := congrArg (number J.n).e z.closed
  nonempty := by simpa [down] using z.nonempty
  nodupVerts := by
    have h := z.nodupVerts.map (number J.n).e.injective
    simpa [down,List.map_map,Function.comp_def,graph,start] using h

theorem outside (z : SimpleCycle (graph R H)) (ne : z.gain ≠ 0) :
    (cycle R H z).gain ∉ H := by
  intro mem
  exact ne ((downGain R H z.toWalk).symm.trans ((QuotientAddGroup.eq_zero_iff _).mpr mem))

theorem apart (z : SimpleCycle (graph R H)) (X : Finset (State (Fin J.n)))
    (dis : Disjoint z.verts (X.map (number J.n).e.symm.toEmbedding)) :
    Disjoint (cycle R H z).verts X := by
  refine disjoint_left.mpr fun v hv hx ↦ ?_
  simp only [cycle,down,SimpleCycle.verts,List.mem_toFinset,List.map_map,List.mem_map] at hv
  obtain ⟨k,hk,rfl⟩ := hv
  refine disjoint_left.mp dis (show (graph R H).tail k ∈ z.verts from ?_) ?_
  · simp only [SimpleCycle.verts,List.mem_toFinset,List.mem_map]
    exact ⟨k,hk,rfl⟩
  exact Finset.mem_map.mpr ⟨_,hx,rfl⟩

end Atlas
end GroupOptimization.GeneralDeltaIP.Flow.Tables
