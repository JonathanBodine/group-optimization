import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.SignsAlongTheDoubleCover
import GroupOptimization.DeltaModularIP.Shared.Flow.ClipMinimal

noncomputable section

namespace GroupOptimization.DeltaModularIP.Words

open SignedGraph
open scoped Classical

variable {V E U G : Type} {H : SignedGraph V E} {a b n k : ℕ}

variable {Ψ : Subgraph H}

variable {q d b₀ r₀ : ℕ} {η : ℝ}

/-! ## Statements -/

section

variable [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

variable {A : Finset V} {Ω : Finset V → Set (State V)} {M : Path (cover H)}

open private LinkedFence.join LinkedFence.join_start LinkedFence.join_finish from GroupOptimization.EP.WellLinkedFence
open Shared

def rounding_aux_code : State V ≃ Flow.State V where
  toFun x := (x.1, decide (x.2 = 1))
  invFun x := (x.1, if x.2 then 1 else -1)
  left_inv := by
    rintro ⟨v,u⟩
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
  right_inv := by rintro ⟨v,_|_⟩ <;> norm_num

omit [Fintype V] in
lemma rounding_aux_mate (x : State V) :
    rounding_aux_code (mate x) = Flow.mate (rounding_aux_code x) := by
  rcases x with ⟨v,u⟩
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num [mate, rounding_aux_code, Flow.mate]

omit [Fintype V] in
lemma rounding_aux_back (x : Flow.State V) :
    rounding_aux_code.symm (Flow.mate x) = mate (rounding_aux_code.symm x) := by
  apply rounding_aux_code.injective
  rw [rounding_aux_mate, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

def rounding_aux_dart (hH : Loopless H) (e : E) : Flow.Dart V :=
  ⟨rounding_aux_code (H.left e, H.ε e), rounding_aux_code (mate (H.right e, H.ε' e)), hH e⟩

omit [Fintype E] [Fintype V] in
lemma rounding_aux_goes (hH : Loopless H) (e : E) (x y : Flow.State V) :
    (rounding_aux_dart hH e).Goes x y ↔
      H.CoverArc e (rounding_aux_code.symm x) (rounding_aux_code.symm y) := by
  simp only [Flow.Dart.Goes, rounding_aux_dart, CoverArc, ← rounding_aux_mate,
    signsAlongTheDoubleCover_aux_mate, Equiv.symm_apply_eq]

lemma rounding_aux_unbalanced (hH : Loopless H) (hq : H.PackingAtMost q)
    (S : Finset (Flow.State V)) (bad : (Flow.lift (Set.range (rounding_aux_dart hH))).Bad S) :
    ∃ C : H.Cycle, C.Unbalanced ∧ Set.range C.vertex ⊆ (Flow.sites S : Set V) := by
  let D := Flow.lift (Set.range (rounding_aux_dart hH))
  let u := fun x : Flow.State V ↦ (rounding_aux_code.symm x).2
  have along {l x y} (w : D.Walk S l x y) :
      ∃ W : Walk V E, W.InGraph H ∧ W.first = x.1 ∧ W.last = y.1 ∧
        W.sign H = u x * u y ∧ Set.range W.vertex ⊆ (Flow.sites S : Set V) := by
    induction w with
    | @here v hv =>
      refine ⟨⟨0,fun _ ↦ v.1,Fin.elim0⟩,fun i ↦ i.elim0,rfl,rfl,?_,?_⟩
      · simp [Walk.sign,Int.units_mul_self]
      · rintro _ ⟨i,rfl⟩
        exact Finset.mem_image_of_mem _ hv
    | @step k x y z hx he tail ih =>
      obtain ⟨W,hw,first,last,sign,sub⟩ := ih
      obtain ⟨_,⟨e,rfl⟩,h⟩ := he
      have step : H.Joins e x.1 y.1 ∧ H.σ e = u x * u y := by
        rcases h with h|h
        · exact signsAlongTheDoubleCover_aux_join ((rounding_aux_goes hH _ _ _).mp h)
        · obtain ⟨hh,g⟩ := signsAlongTheDoubleCover_aux_join ((rounding_aux_goes hH _ _ _).mp h)
          exact ⟨Or.symm hh,g.trans (mul_comm _ _)⟩
      let v : Fin (W.length+1+1) → V := Fin.cons x.1 W.vertex
      let a : Fin (W.length+1) → E := Fin.cons e W.edge
      refine ⟨⟨W.length+1,v,a⟩,?_,by simp [Walk.first,v],?_,?_,?_⟩
      · intro i
        change H.Joins (a i) (v i.castSucc) (v i.succ)
        cases i using Fin.cases with
        | zero =>
          simpa only [a,v,Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,← first,Walk.first] using step.1
        | succ i =>
          simpa only [a,v,Fin.castSucc_succ,Fin.cons_succ] using hw i
      · change v (Fin.last (W.length+1)) = _
        rw [← Fin.succ_last]
        simpa only [v,Fin.cons_succ,Walk.last] using last
      · change (∏ i, H.σ (a i)) = _
        rw [Fin.prod_univ_succ]
        simp only [a,Fin.cons_zero,Fin.cons_succ]
        change H.σ e * W.sign H = _
        rw [step.2,sign,← mul_assoc,mul_assoc (u x),Int.units_mul_self,mul_one]
      · rintro _ ⟨i,rfl⟩
        change v i ∈ Flow.sites S
        cases i using Fin.cases with
        | zero =>
          simp only [v,Fin.cons_zero]
          exact Finset.mem_image_of_mem _ hx
        | succ i =>
          simp only [v,Fin.cons_succ]
          exact sub (Set.mem_range_self i)
  obtain ⟨_,x,_,_,_,w⟩ := bad
  obtain ⟨W,hw,first,last,sign,sub⟩ := along w
  have neg : W.sign H = -1 := by
    change W.sign H = u x * u (Flow.mate x) at sign
    unfold u at sign
    rw [rounding_aux_back] at sign
    exact sign.trans ((mul_neg _ _).trans (congrArg Neg.neg (Int.units_mul_self _)))
  obtain ⟨C,hc,inside,_⟩ := (signsAlongTheDoubleCover H hH hq (0 : E → ZMod 2)).2.1 W hw
    (first.trans last.symm) neg
  exact ⟨C,hc,inside.trans sub⟩

lemma rounding_aux_pack (hH : Loopless H) (hq : H.PackingAtMost q) :
    (Flow.lift (Set.range (rounding_aux_dart hH))).Pack Finset.univ q := by
  intro A good dis
  by_contra! h
  obtain ⟨f,hf'⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin (q+1)) (s := A) (by simpa using h)
  have hf (i) : f i ∈ A := hf' (Set.mem_range_self i)
  choose C hc sub using fun i ↦ rounding_aux_unbalanced hH hq (f i) (good _ (hf i)).2.2
  refine hq ⟨C,hc,fun i j hij ↦ Set.disjoint_left.mpr fun v hi hj ↦ ?_⟩
  obtain ⟨⟨x,s⟩, hx,rfl⟩ := Finset.mem_image.mp (sub i hi)
  obtain ⟨⟨y,t⟩, hy,he⟩ := Finset.mem_image.mp (sub j hj)
  change y = x at he
  subst y
  apply Finset.disjoint_left.mp (dis _ (hf i) _ (hf j) (f.injective.ne hij)) hx
  have hy' : Flow.mate (x,t) ∈ f j := (good _ (hf j)).2.1 _ hy
  cases s <;> cases t <;> first | exact hy | exact hy'

def rounding_aux_set (S : Set (State V)) := S.toFinset.image rounding_aux_code

lemma rounding_aux_mem (S : Set (State V)) (x : Flow.State V) :
    x ∈ rounding_aux_set S ↔ rounding_aux_code.symm x ∈ S := by
  rw [rounding_aux_set, Finset.mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [Equiv.symm_apply_apply]
    exact Set.mem_toFinset.mp hy
  · exact fun h ↦ ⟨_,Set.mem_toFinset.mpr h,Equiv.apply_symm_apply _ _⟩

lemma rounding_aux_sheet {S : Set (State V)} (hs : MateFree S) :
    Flow.Sheet (rounding_aux_set S) := by
  intro x hx hm
  rw [rounding_aux_mem] at hx hm
  rw [rounding_aux_back] at hm
  exact signsAlongTheDoubleCover_aux_distinct _ (hs hx hm rfl)

end
end GroupOptimization.DeltaModularIP.Words
end
