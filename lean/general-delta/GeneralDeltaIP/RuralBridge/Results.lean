import GeneralDeltaIP.RuralBridge.Basic

/-! # A forced connection between the arms of a fork -/

namespace GroupOptimization.GeneralDeltaIP.Rural

open WallGraph

theorem bridgeOf (both : Both) (splitExit : SplitExit) (firstHit : FirstHit) : Bridge := by
  intro E V n a b H A D s t x y z w P M Q S T inside rail fork feeds flat
  have outside : y ∉ T := fun hy ↦ (rail.two rail.middle).2 (fork.second hy)
  obtain ⟨B,bt,tiedB,byEdge,bw,split⟩ := splitExit a b H (Set.range w) T y
    fork.connected outside fork.middle fork.exits
  obtain ⟨u,us,ux⟩ := fork.left
  obtain ⟨g,gs,gz⟩ := fork.right
  have bd := bt.trans fork.second
  have blocked : ¬ reaches a b H (D \ B) S (Set.range w) := by
    rintro ⟨R,sr,rd,tied,reach⟩
    apply both a b H A D s t x y z w P M Q R B inside rail _ reach flat
    exact ⟨fun _ h ↦ (rd h).1,bd,Set.disjoint_left.mpr (fun _ h ↦ (rd h).2),
      tied,tiedB,⟨u,sr us,ux⟩,⟨g,sr gs,gz⟩,byEdge,bw⟩
  obtain ⟨R,sr,rd,tiedR,v,vb,k,kr,kv⟩ := firstHit a b H D (Set.range w) S B
    feeds fork.first ⟨u,us⟩ fork.tied (fork.apart.mono_right bt) blocked
  obtain ⟨L,lb,N,nb,ln,vn,nw,tiedN,head,attach⟩ := split v vb
  have nd := nb.trans bd
  have ld := lb.trans bd
  have rsub : R ⊆ D := fun _ h ↦ (rd h).1
  have apart {Y Z : Set V} (out : Y ⊆ A \ D) (sub : Z ⊆ D) : Disjoint Y Z :=
    Set.disjoint_left.mpr fun _ h g ↦ (out h).2 (sub g)
  have rb : Disjoint R B := Set.disjoint_left.mpr fun _ h ↦ (rd h).2
  have pn := apart rail.one nd
  have qn := apart rail.three nd
  have pa : P ⊆ A := fun _ h ↦ (rail.one h).1
  have ma : M ⊆ A := fun _ h ↦ (rail.two h).1
  have qa : Q ⊆ A := fun _ h ↦ (rail.three h).1
  have meet : (M ∩ insert y L).Nonempty := ⟨y,rail.middle,.inl rfl⟩
  have tiedM : Tied a b H (M ∪ L) := by
    have h := rail.center.merge head meet
    rwa [Set.union_insert,Set.insert_eq_of_mem (Set.mem_union_left L rail.middle)] at h
  have addM (j) (join : Tied a b H (insert j M)) :
      Tied a b H (insert j (M ∪ L)) := by
    have h := join.merge head ⟨y,.inr rail.middle,.inl rfl⟩
    rwa [Set.insert_union,Set.union_insert,
      Set.insert_eq_of_mem (Set.mem_union_left L rail.middle)] at h
  have addV : Tied a b H (insert v (M ∪ L)) := by
    have h := rail.center.merge attach ⟨y,rail.middle,.inr (.inl rfl)⟩
    rwa [Set.union_insert,Set.union_insert,
      Set.insert_eq_of_mem (Set.mem_union_left L rail.middle)] at h
  have pair : Pairwise (fun i j : Fin 3 ↦ Disjoint (![P,Q,N] i) (![P,Q,N] j)) := by
    intro i j ne
    fin_cases i <;> fin_cases j <;>
      first | exact (ne rfl).elim | exact rail.pq | exact rail.pq.symm |
        exact pn | exact pn.symm | exact qn | exact qn.symm
  refine Bridging.assemble ![x,z,v] ![P,Q,N] pair ?_
    (Set.disjoint_union_right.mpr ⟨(apart rail.two rsub).symm,rb.mono_right lb⟩)
    (rsub.trans inside) (Set.union_subset ma (ld.trans inside))
    ⟨k,kr⟩ ⟨y,.inl rail.middle⟩ tiedR tiedM ?_ ?_
  · intro i
    fin_cases i
    · exact ⟨rail.first,pa,⟨s,rail.start,0,by simp [ring]⟩,rail.left,apart rail.one rsub,
        Set.disjoint_union_right.mpr ⟨rail.pm,apart rail.one ld⟩⟩
    · exact ⟨rail.third,qa,⟨t,rail.last,(0 : Fin (n+1)).succ,by simp [ring]⟩,rail.right,
        apart rail.three rsub,Set.disjoint_union_right.mpr ⟨rail.mq.symm,apart rail.three ld⟩⟩
    obtain ⟨_,inN,j,rfl⟩ := nw
    exact ⟨vn,nd.trans inside,⟨w j,inN,j.succ.succ,by simp [ring]⟩,tiedN,
      (rb.mono_right nb).symm,Set.disjoint_union_right.mpr ⟨(apart rail.two nd).symm,ln.symm⟩⟩
  · intro i
    fin_cases i
    · exact tiedR.adjoin (sr us) ux
    · exact tiedR.adjoin (sr gs) gz
    exact tiedR.adjoin kr kv
  intro i
  fin_cases i
  · exact addM x rail.before
  · exact addM z rail.after
  exact addV

end GroupOptimization.GeneralDeltaIP.Rural
