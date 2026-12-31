import GeneralDeltaChallenges.RuralFork
import GeneralDeltaIP.WallGraphTravel.Results
import GeneralDeltaIP.WallGraphSector.Results

/-! # First contacts and separable exit paths -/

namespace GroupOptimization.GeneralDeltaIP.Rural

open WallGraph

theorem firstHit : FirstHit := by
  rintro E V a b H D W S T feeds sub ⟨x,hx⟩ tied dis no
  have comp := makeComponent a b H (D \ T) S
    (fun v hv ↦ ⟨sub hv,Set.disjoint_left.mp dis hv⟩) tied
  refine ⟨_,comp.contains,comp.within,comp.tied,?_⟩
  by_contra miss
  obtain ⟨R,small,conn,start,y,hy,hw⟩ := feeds x (sub hx)
  have cover : R ⊆ sector a b H (D \ T) S := by
    apply conn.closed _ start (comp.contains hx)
    intro u _ hu v hv edge
    exact comp.extend u hu v ⟨small hv,fun hit ↦ miss ⟨v,hit,u,hu,edge⟩⟩ edge
  exact no ⟨_,comp.contains,comp.within,comp.tied,y,cover hy,hw⟩

theorem oneExit : OneExit := by
  rintro E V a b H D W S T feeds left right ⟨x,hx⟩ _ s t dis
  have cs := makeComponent a b H (D \ T) S
    (fun v hv ↦ ⟨left hv,Set.disjoint_left.mp dis hv⟩) s
  have ct := makeComponent a b H (D \ S) T
    (fun v hv ↦ ⟨right hv,Set.disjoint_right.mp dis hv⟩) t
  obtain ⟨R,small,conn,start,y,hy,hw⟩ := feeds x (left hx)
  have cover : R ⊆ sector a b H (D \ T) S ∪ sector a b H (D \ S) T := by
    apply conn.closed _ start (Or.inl (cs.contains hx))
    rintro u _ (hu | hu) v hv edge
    · by_cases hit : v ∈ T
      · exact Or.inr (ct.contains hit)
      exact Or.inl (cs.extend u hu v ⟨small hv,hit⟩ edge)
    by_cases hit : v ∈ S
    · exact Or.inl (cs.contains hit)
    exact Or.inr (ct.extend u hu v ⟨small hv,hit⟩ edge)
  rcases cover hy with hs | ht
  · exact Or.inl ⟨_,cs.contains,cs.within,cs.tied,y,hs,hw⟩
  exact Or.inr ⟨_,ct.contains,ct.within,ct.tied,y,ht,hw⟩

theorem splitExit : SplitExit := by
  rintro E V a b H W T x tied _ ⟨u,hu,edge⟩ ⟨v,hv,exit⟩
  obtain ⟨n,p,walk,rfl,rfl,sub⟩ := travel a b H T tied u hu v hv
  have left (k : Fin (n+1)) : Tied a b H (insert x (p '' Set.Icc 0 k)) :=
    (traceWalk a b H n p walk 0 k (Fin.zero_le _)).adjoin
      ⟨0,⟨le_rfl,Fin.zero_le _⟩,rfl⟩ edge
  have all : Tied a b H (Set.range p) := by
    have eq : Set.Icc (0 : Fin (n+1)) (Fin.last n) = Set.univ :=
      Set.eq_univ_of_forall fun i ↦ ⟨Fin.zero_le _,Fin.le_last _⟩
    simpa only [eq,Set.image_univ] using traceWalk a b H n p walk 0 (Fin.last n) (Fin.zero_le _)
  refine ⟨_,sub,all,⟨_,Set.mem_range_self 0,edge⟩,⟨_,Set.mem_range_self _,exit⟩,?_⟩
  rintro _ ⟨k,rfl⟩
  refine ⟨p '' Set.Iio k,Set.image_subset_range _ _,p '' Set.Icc k (Fin.last n),
    Set.image_subset_range _ _,?_,⟨k,⟨le_rfl,Fin.le_last k⟩,rfl⟩,
    ⟨_,⟨_,⟨Fin.le_last k,le_rfl⟩,rfl⟩,exit⟩,traceWalk a b H n p walk _ _ (Fin.le_last k),?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩
    exact (not_le_of_gt hi) (walk.1 eq ▸ hj.1)
  · cases k using Fin.cases with
    | zero =>
      have eq : Set.Iio (0 : Fin (n+1)) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun i ↦ not_lt_of_ge (Fin.zero_le i)
      rw [eq,Set.image_empty]
      rw [show insert x (∅ : Set V) = {x} by ext; simp]
      rintro _ _ _ rfl _ rfl
      rfl
    | succ i =>
      have eq : Set.Iio i.succ = Set.Icc 0 i.castSucc := by
        ext j
        simp only [Set.mem_Iio,Set.mem_Icc,Fin.zero_le,true_and]
        exact Nat.lt_succ_iff
      rw [eq]
      exact left i.castSucc
  have eq : Set.Icc 0 k = insert k (Set.Iio k) := by
    ext j
    simp only [Set.mem_Icc,Fin.zero_le,true_and,Set.mem_insert_iff,Set.mem_Iio]
    exact le_iff_eq_or_lt
  simpa only [eq,Set.image_insert_eq,Set.insert_comm (p k) x] using left k

end GroupOptimization.GeneralDeltaIP.Rural
