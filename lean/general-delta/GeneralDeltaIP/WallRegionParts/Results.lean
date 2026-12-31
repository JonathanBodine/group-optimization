import GeneralDeltaChallenges.WallRegionParts
import GeneralDeltaIP.CliqueComponents.Split
import GeneralDeltaIP.Replication.Read

/-! # Refining the physical labels to connected summands -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Binary Relations Replication TableRegion PortCut Patchwork Perimeter
open scoped Classical

theorem refineParts : Refine := by
  intro F H V _ T q parts
  obtain ⟨t,ind,comp⟩ := Clique.splitComponents (T.map (phys F V))
  have finer : Clique.Refines t q := by
    intro i j same
    let A := t ⁻¹' {t j}
    let B := q ⁻¹' {q j}
    have closed : Clique.ClosedOn (T.map (phys F V)) (A ∩ B) := by
      rintro _ ⟨z,hz,rfl⟩
      have mask : B.indicator (phys F V z) ∈ T.map (phys F V) := parts (q j) z hz
      have eq : (A ∩ B).indicator (phys F V z) = A.indicator (B.indicator (phys F V z)) := by
        funext e
        by_cases he : e ∈ A <;> simp [Set.indicator,he]
      rw [eq]
      exact (comp j).2.1 _ mask
    have eq := (comp j).2.2 _ Set.inter_subset_left ⟨j,rfl,rfl⟩ closed
    exact (eq.symm.subset same).2
  refine ⟨t,finer,?_,comp,?_⟩
  · intro h z hz
    exact ind {h} (phys F V z) ⟨z,hz,rfl⟩
  rintro i v ⟨z,hz,off,live⟩
  exact ⟨z,hz,fun e ne ↦ off e (mt (finer e i) ne),live⟩

private theorem represented {F V : Type} {T : Relations.Rel F V} {t : F → F} {j : F} {v : V}
    (faith : Faithful T) (hit : meets T t j v) : j ∈ Set.range t := by
  obtain ⟨z,hz,off,nz⟩ := hit
  by_contra miss
  have zero : phys F V z = phys F V 0 := funext fun e ↦ off e (fun eq ↦ miss ⟨e,eq⟩)
  exact nz (congrFun (faith hz T.zero_mem zero) _)

theorem refineSquare : RefineSquare := by
  intro F H _ r D T q X o k faith parts patch reg
  obtain ⟨t,_,support,conn,transfer⟩ := refineParts T q parts
  refine ⟨t,support,conn,?_,?_⟩
  · rintro j ⟨P,hP,v,own,hit⟩
    obtain ⟨i,rfl⟩ := represented faith hit
    rintro A B ⟨a,na,ha,ma⟩ ⟨b,nb,hb,mb⟩
    exact patch (q i) ⟨P,hP,v,own,transfer i v hit⟩ A B
      ⟨a,na,ha,transfer i a ma⟩ ⟨b,nb,hb,transfer i b mb⟩
  have sub : region D T t X ⊆ region D T q X := by
    rintro _ (⟨i,⟨P,hP,v,own,hit⟩,rfl⟩ | he)
    · exact .inl ⟨i,⟨P,hP,v,own,transfer i v hit⟩,rfl⟩
    exact .inr he
  have inherited := Replication.regular (Set.inclusion sub) reg
  change Regular (copies (copies (wallSpace D T) Subtype.val) (Set.inclusion sub)) at inherited
  rw [copies_comp] at inherited
  exact inherited

end GroupOptimization.GeneralDeltaIP.WallRegion
