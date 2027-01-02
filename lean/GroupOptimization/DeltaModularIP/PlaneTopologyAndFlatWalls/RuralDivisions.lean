import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.Definitions.Layout
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.RuralDivisions.Facial

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical

namespace Disk

open Function (Bijective Injective Involutive Surjective comp_apply)
open GroupSFM.Machine hiding Small
open PlaneWall (Sphere)
open Interface (Operations)


/-- Graph Minors XIII (8.6), the initial call to (8.1). The negative
case can assume that there is no cross when bounding the number of flaps. -/
private theorem ruralDivisions_aux_alternatives (negative : ruralDivisions_aux_negativeProgram) :
    ∃ (code : List GraphRAM.Instruction) (a b : ℕ),
      ∀ i : ruralDivisions_aux_instance, ∃ out,
        GraphRAM.Exec code (a*(i.u+1)*(i.m+i.u+1)) ((i.u+i.m+2)^b) i.input out ∧
          ruralDivisions_aux_verdict i out := by
  obtain ⟨test,search,check,find,a,d,e,h⟩ := ruralDivisions_aux_twoPaths
  obtain ⟨display,b,k,neg⟩ := negative
  refine ⟨(ruralDivisions_aux_switchRAM check find display).place 0,
    ruralDivisions_aux_instance.arrayCost+3*a+3*max a b+2+ruralDivisions_aux_packCost*64,
    max d (max d k)+8,fun i ↦ ?_⟩
  obtain ⟨⟨_,_,_,_,_,_,_,tested,flag,rfl,iff⟩,positive⟩ := h i.graph i.corners i.distinct
  have choose : ∃ out,
      GraphRAM.Exec (if flag then find else display) (max a b*(i.u+1)*(i.m+i.u+1))
        ((i.u+i.m+2)^max d k) i.input out ∧ ruralDivisions_aux_verdict i out ∧ i.sizedAnswer out := by
    cases flag with
    | true =>
      obtain ⟨_,_,_,_,_,_,_,run,P,Q,first,second,dis,rfl⟩ := positive (iff.mp rfl)
      exact ⟨_,ruralDivisions_aux_extendExec run (le_max_left _ _) (le_max_left _ _),
        .inl ⟨P,Q,first,second,dis,rfl⟩,ruralDivisions_aux_instance.pathLengths (i := i) P Q⟩
    | false =>
      obtain ⟨out,run,ok,size⟩ := neg i (fun h ↦ Bool.false_ne_true (iff.mpr h))
      exact ⟨out,ruralDivisions_aux_extendExec run (le_max_right _ _) (le_max_right _ _),ok,size⟩
  obtain ⟨out,run,ok,size⟩ := choose
  exact ⟨out,ruralDivisions_aux_switchRun (i := i) tested run size,ok⟩

/-- The combinatorial version of (8.6). The charged construction above allows register
arithmetic. Here the program must work from the index unit and the society alone. -/
theorem ruralDivisions_aux_graphSociety :
    ∃ (q : Program) (code : List GraphRAM.Instruction) (a d e : ℕ),
      ∀ i : ruralDivisions_aux_instance, graphRun q code a d e i.u i.m i.input
        (ruralDivisions_aux_verdict i) := by
  suffices core : ruralDivisions_aux_instance.displayProgram by
    obtain ⟨code,a,b,h⟩ := ruralDivisions_aux_alternatives core.negative
    choose out ram ok using h
    obtain ⟨q,d,e,run⟩ := ruralDivisions_aux_runSociety (out := out) ram ok
    exact ⟨q,code,a,d,e,run⟩
  exact ruralDivisions_aux_instance.display

/-- Robertson and Seymour, Graph Minors XIII, (8.6), specialized to societies
with four boundary vertices. The algorithm returns a cross or a rural division. -/
private theorem ruralDivisions_aux_GMXIII_8_6 :
    ∃ (q : Program) (code : List GraphRAM.Instruction) (a d e : ℕ), ∀ {u m : ℕ} (Γ : Graph (Fin u) (Fin m))
      (c : Fin 4 → Fin u), Injective c → graphRun q code a d e u m
        (.pair (graphCode Γ) (.vec 4 fun i ↦ .idx (c i).val))
        (fun out ↦ (∃ P Q : Path Γ, P.between (c 0) (c 2) ∧ Q.between (c 1) (c 3) ∧
          Disjoint (Set.range P.v) (Set.range Q.v) ∧
          out = .pair (ruralDivisions_aux_pathCode P) (ruralDivisions_aux_pathCode Q)) ∨
          ∃ D, rural Γ c D ∧ out = flapCode D) := by
  obtain ⟨q,code,a,d,e,run⟩ := ruralDivisions_aux_graphSociety
  exact ⟨q,code,a,d,e,fun Γ c inj ↦ run ⟨_,_,Γ,c,inj⟩⟩

/-- Theorem 8.10 (Rural divisions, Robertson and Seymour). Given a flat compass and the
four corners in perimeter order, find a rural division in polynomially many Appendix A
operations and O((u+1)(m+u+1)) random-access steps on bits and polynomially bounded indices.
The graph supplied is the compass itself. -/
theorem ruralDivisions :
    ∃ (q : Program) (code : List GraphRAM.Instruction) (a d e : ℕ),
      ∀ {u m h : ℕ} {Γ : Graph (Fin u) (Fin m)}
      (H : Wall Γ (h+1)) (c : Fin 4 → Fin u), isCompass H → H.corners c →
      H.flat Set.univ → graphRun q code a d e u m
        (.pair (graphCode Γ) (.vec 4 fun i ↦ .idx (c i).val))
        (fun out ↦ ∃ D, rural Γ c D ∧ out = flapCode D) := by
  obtain ⟨q,code,a,d,e,run⟩ := ruralDivisions_aux_GMXIII_8_6
  refine ⟨q,code,a,d,e,?_⟩
  intro u m h Γ H c compass corners flat
  have inj : Injective c := by
    intro i j eq
    obtain ⟨p,hi,hp⟩ := corners i
    obtain ⟨r,hj,hr⟩ := corners j
    have e := hp.symm.trans ((congrArg Subtype.val
      (H.vertex.injective (hi.symm.trans (eq.trans hj)))).trans hr)
    have size := compass.1.1
    fin_cases i <;> fin_cases j <;> first | rfl | (simp at e; first | omega | (split_ifs at e <;> omega))
  obtain ⟨t,out,exec,calls,time,bits,ops,ram,cross | rural⟩ := run Γ c inj
  · obtain ⟨P,Q,hP,hQ,dis,_⟩ := cross
    exact (flat ⟨c,P,Q,corners,hP,hQ,dis,by rw [compass.2]; exact Set.subset_univ _,
      Set.subset_univ _⟩).elim
  exact ⟨t,out,exec,calls,time,bits,ops,ram,rural⟩

end Disk
end GroupOptimization.DeltaModularIP
end
