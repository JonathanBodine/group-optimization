import GroupOptimization.GroupConstrainedIP.Lemmas.Routing.Windows

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Routing

open Finset GainGraphs
open scoped Classical

variable {V E G : Type} [AddCommGroup G] {D : GainMultidigraph V E G}
  {A B I O H J : Finset V} {L M N : Region V E} {w l t : ℕ} {g : E → G} {K : AddSubgroup G}

theorem vertexCases (p : ArcPath D) {v} (hv : v ∈ p.toWalk.verts) :
    v = p.start ∨ v = p.finish ∨ v ∈ p.toWalk.verts.tail.dropLast := by
  have frame : ∃ t, p.toWalk.verts = [p.start] ∨ p.toWalk.verts = p.start :: (t ++ [p.finish]) := by
    have hs : p.toWalk.verts = p.start :: p.arcs.map D.head := rfl
    cases e : p.arcs.map D.head with
    | nil => exact ⟨[],.inl (hs.trans (by rw [e]))⟩
    | cons a l =>
      have hv : p.toWalk.verts = p.start :: a :: l := hs.trans (by rw [e])
      have he : (a::l).getLast (by simp) = p.finish := by
        have hh : p.toWalk.verts.getLast (by rw [hv]; simp) = p.finish := by simp [walk_verts_eq]
        simpa only [hv,List.getLast_cons_cons] using hh
      exact ⟨(a::l).dropLast,.inr (by rw [hv,← he,List.dropLast_append_getLast])⟩
  obtain ⟨t,hs|hs⟩ := frame
  · exact .inl (List.mem_singleton.mp (hs ▸ hv))
  · simp only [hs,List.mem_cons,List.mem_append,List.tail_cons,
      List.dropLast_concat] at hv ⊢
    tauto

variable (C : Chain D w l true)

def idx := atOffset (⟨0,C.pos⟩ : Fin l)
def block (a b : ℕ) := intervalRegion C ⟨0,C.pos⟩ a b
def entry (a : ℕ) := (C.cluster (idx C a)).I
def exitSet (b : ℕ) := (C.cluster (idx C (b-1))).O

theorem successor (i : ℕ) : idx C (i+1) = finRotate l (idx C i) :=
  Function.iterate_succ_apply' _ _ _

theorem indexVal {i} (hi : i < l) : (idx C i).val = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have : NeZero l := ⟨by omega⟩
    rw [successor,finRotate_apply,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < l by omega),
      ih (by omega),Nat.mod_eq_of_lt hi]

theorem indexInj {i j} (hi : i < l) (hj : j < l) (e : idx C i = idx C j) : i = j := by
  simpa only [indexVal _ hi,indexVal _ hj] using congrArg Fin.val e

variable {C} {a b c i j : ℕ} {v : V}

theorem loc (h : C.Trimmed) (hi : i+1 < l) (hj : j < l) {P : ArcLinkage D w}
    (hp : C.join (idx C i) = some P) {k} (hv : v ∈ (P.path k).toWalk.verts)
    (hv' : v ∈ (C.cluster (idx C j)).part.nodes) :
    (j = i ∧ v = (P.path k).start) ∨ (j = i+1 ∧ v = (P.path k).finish) := by
  obtain ⟨hs,ht⟩ := C.ends _ _ hp
  rw [← successor] at ht
  rcases vertexCases _ hv with e|e|e
  · left
    refine ⟨indexInj C hj (by omega) (by_contra fun hn ↦ ?_),e⟩
    apply Set.disjoint_left.mp (C.apart hn) hv'
    exact (singleBand h _).out v (by rw [← hs,e]; exact mem_image.mpr ⟨k,mem_univ _,rfl⟩)
  · right
    refine ⟨indexInj C hj hi (by_contra fun hn ↦ ?_),e⟩
    apply Set.disjoint_left.mp (C.apart hn) hv'
    exact (singleBand h _).inp v (by rw [← ht,e]; exact mem_image.mpr ⟨k,mem_univ _,rfl⟩)
  exact (C.interiors _ _ hp k _ v e hv').elim

theorem node :
    v ∈ (block C a b).nodes ↔
    (∃ i, (a ≤ i ∧ i < b) ∧ v ∈ (C.cluster (idx C i)).part.nodes) ∨
    ∃ i, (a ≤ i ∧ i < b-1) ∧ ∃ P, C.join (idx C i) = some P ∧ P.UsesVertex v := by
  simp only [block,intervalRegion,Chain.region,Set.mem_ofPred_eq,Set.exists_mem_image,
    Set.mem_Ico,idx]

theorem edge {e : E} :
    e ∈ (block C a b).edges ↔
    (∃ i, (a ≤ i ∧ i < b) ∧ e ∈ (C.cluster (idx C i)).part.edges) ∨
    ∃ i, (a ≤ i ∧ i < b-1) ∧ ∃ P, C.join (idx C i) = some P ∧ e ∈ (track P).edges := by
  simp only [block,intervalRegion,Chain.region,Set.mem_ofPred_eq,Set.exists_mem_image,
    Set.mem_Ico,idx]

theorem edgeSub {d} (h : a ≤ b) (k : c ≤ d) :
    (block C b c).edges ⊆ (block C a d).edges := by
  intro e he
  rw [edge] at he ⊢
  rcases he with ⟨i,h',u⟩|⟨i,h',u⟩
  · exact Or.inl ⟨i,by omega,u⟩
  exact Or.inr ⟨i,by omega,u⟩

end GroupOptimization.GroupConstrainedIP.Routing
