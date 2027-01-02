import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.Alignment
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.LimitClusterArcs
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.LimitClusterClassesHelpers
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.LimitClusterInduced

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor
open Shared in
private theorem limitClusterClasses_aux_admissible {p h kTr : ℕ} (D : ReadingLimit p)
    (recD : D.Recurrent h kTr) : Admissible D.A := by
  intro I J _ _ a b x y
  have good : Timed.admissible (Cross.outer (limitConsecutiveJump_aux_pattern D)) :=
    Cross.outerAdmissible _ (limitConsecutiveJump_aux_consistent D recD)
  rw [limitConsecutiveJump_aux_outer] at good
  have eq : Timed.table (asTimed D.A) a b x y = asChart (D.A.array a b x y) := by
    unfold Timed.table asChart
    congr 1
    funext i j
    simp [Timed.reading,asTimed,Data.array,Data.A₁]
  have valid : Border.valid (asChart (D.A.array a b x y)) := eq ▸ good a b x y
  intro U V _ _ u v iu iv
  exact valid u v iu iv

/-- Lemma D.42, Step 4(e) (Classes). The clusters admit the indexing of Lemma D.41.
Distinct clusters in a class are joined by edges and ◁ strictly totally orders each class. -/
theorem limitClusterClasses {p h kTr : ℕ} (D : ReadingLimit p) (_rec : D.Recurrent h kTr) :
    ∃ (classes : Setoid (Fin p)) (u v : Fin p → ℤ → ℤ), D.Aligned classes u v ∧
      (∀ P Q, P ≠ Q → classes.r P Q → ∃ i j, D.A.jump (P, i) (Q, j) = 1) ∧
      ∀ P, IsStrictTotalOrder {Q // classes.r P Q} (fun Q Q' ↦ D.Earlier Q.val Q'.val) := by
  let L (P : Fin p) : InducedPath D.A :=
    ⟨Prod.mk P, Prod.mk P, fun _ _ e ↦ (Prod.mk.inj e).2,
      fun _ _ e ↦ (Prod.mk.inj e).2,limitClusterInduced D _rec P⟩
  have dis (P Q : Fin p) (ne : P ≠ Q) :
      Disjoint (Set.range (Prod.mk P : ℤ → ReadingRole p)) (Set.range (Prod.mk Q)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,rfl⟩ ⟨j,eq⟩
    exact ne (Prod.mk.inj eq).1.symm
  obtain ⟨C,u,v,idx,diff⟩ := alignment D.A (limitClusterClasses_aux_admissible D _rec)
    p L (fun P Q ne ↦ ⟨dis P Q ne,dis P Q ne⟩)
  have aligned : D.Aligned C u v := by
    refine ⟨idx,?_⟩
    intro P Q i j
    by_cases ne : P = Q
    · subst Q
      rw [limitClusterInduced D _rec,and_iff_right (C.refl P),abs_eq_max_neg]
      rcases limitClusterClasses_aux_formula (idx P) with f|f <;>
        have := (f i).1 <;> have := (f j).2 <;> omega
    exact diff P Q ne i j
  have edges (P Q : Fin p) (_ne : P ≠ Q) (eq : C.r P Q) :
      ∃ i j, D.A.jump (P,i) (Q,j) = 1 := by
    obtain ⟨a,ea⟩ := ((idx P).1 0).1
    obtain ⟨b,eb⟩ := ((idx Q).1 0).1
    rcases limitClusterClasses_aux_formula (idx Q) with f|f
    · refine ⟨0,a-b,(aligned.2 P Q _ _).mpr ⟨eq,?_⟩⟩
      rw [abs_eq_max_neg,(f _).2]
      omega
    refine ⟨0,b-a,(aligned.2 P Q _ _).mpr ⟨eq,?_⟩⟩
    rw [abs_eq_max_neg,(f _).2]
    omega
  refine ⟨C,u,v,aligned,edges,?_⟩
  intro P
  have total (Q R : {Q // C.r P Q}) (ne : Q ≠ R) :
      D.Earlier Q.val R.val ∨ D.Earlier R.val Q.val := by
    have diff : Q.val ≠ R.val := fun e ↦ ne (Subtype.ext e)
    obtain ⟨i,j,edge⟩ := edges Q R diff (C.trans (C.symm Q.property) R.property)
    have e := (Shared.Cross.read _ (limitConsecutiveJump_aux_order D _rec)
      (Q.val,i) (R.val,j)).1 false
    rcases e with e|e
    · exact .inl ⟨diff,i,j,false,.inl ⟨edge,e⟩⟩
    exact .inr ⟨diff.symm,i,j,false,.inr ⟨edge,e⟩⟩
  refine { irrefl := fun Q e ↦ e.1 rfl, trichotomous := ?_, trans := ?_ }
  · intro Q R qr rq
    exact by_contra fun ne ↦ (total Q R ne).elim qr rq
  intro Q R S qr rs
  have ne : Q ≠ S := by
    rintro rfl
    exact limitClusterArcs D _rec _ _ qr rs
  refine (total Q S ne).resolve_right fun sq ↦ ?_
  obtain ⟨irr,_,_,_,trans⟩ := Shared.Cross.beforeLaws _
    (limitConsecutiveJump_aux_order D _rec)
  exact irr _ (trans _ _ _ (limitClusterArcs_aux_before D _rec qr)
    (trans _ _ _ (limitClusterArcs_aux_before D _rec rs) (limitClusterArcs_aux_before D _rec sq)))

end GroupOptimization.DeltaModularIP
end
