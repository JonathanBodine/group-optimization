import GeneralDeltaChallenges.RailsCenter

/-! # Three common row corrections for the ordered lists -/

namespace GroupOptimization.GeneralDeltaIP.Rails

open Function Relations PairRepair SquareTest Records Module
open scoped Classical

variable {I J K : Type} {n h m : ℕ} {P : J → Bits (Rim n)}

private theorem patch (f : Fin m → I → J) (v : I → K) (base : J → K)
    (consistent : ∀ i j a b, f i a = f j b → v a = v b) :
    ∃ w : J → K, (∀ i a, w (f i a) = v a) ∧ ∀ j, (∀ i a, f i a ≠ j) → w j = base j := by
  let w (j : J) := if hj : j ∈ Set.range (uncurry f) then v hj.choose.2 else base j
  refine ⟨w, ?_, ?_⟩
  · intro i a
    have hj : f i a ∈ Set.range (uncurry f) := ⟨(i,a),rfl⟩
    simp only [w,dite_eq_left hj]
    exact consistent hj.choose.1 i _ _ hj.choose_spec
  · intro j outside
    have no : j ∉ Set.range (uncurry f) := by
      rintro ⟨⟨i,a⟩,eq⟩
      exact outside i a eq
    simp [w,no]

private theorem eraser_eq (p : Pattern P h m) (rev : Bool) (large : 2 ≤ m)
    (i j : Fin m) (a b : Arm) (eq : ends p.gaps i a = ends p.gaps j b) :
    eraser p rev a = eraser p rev b := by
  have same : i = j := by
    rcases lt_trichotomy i j with lt | same | gt
    · exact (p.ordered.apart i j lt a b eq).elim
    · exact same
    · exact (p.ordered.apart j i gt b a eq.symm).elim
  subst j
  have agree (k) : ends p.gaps k a = ends p.gaps k b := by
    apply le_antisymm
    · exact le_of_not_gt fun lt ↦ ((p.ordered.atOne k i b a).mp lt).ne eq.symm
    · exact le_of_not_gt fun lt ↦ ((p.ordered.atOne k i a b).mp lt).ne eq
  let u : Fin m := ⟨0,by omega⟩
  let v : Fin m := ⟨1,by omega⟩
  have test := p.constant.2 u v Nat.zero_lt_one
  cases rev
  · change p.high a = p.high b
    have read := congrFun test.1 ()
    rw [← read]
    exact congrArg (P (p.row u)) (agree v)
  · change p.low a = p.low b
    have read := congrFun test.2 ()
    rw [← read]
    exact congrArg (P (p.row v)) (agree u)

private theorem corrections (p : Pattern P h m) (rev : Bool) (large : 2 ≤ m) :
    ∃ w : Option Bool → Bits (Rim n),
      (∀ a j b, w (some a) (p.first.col j b) = p.first.above a b) ∧
      (∀ i a j b, w (some a) (ends p.gaps j b) = P (p.first.row i a) (ends p.gaps j b)) ∧
      (∀ j b, w none (ends p.gaps j b) = eraser p rev b) ∧
      (∀ i j a, w none (p.first.col j a) = P (p.row i) (p.first.col j a)) := by
  let u : Fin m := ⟨0,by omega⟩
  have first (a : Bool) := patch p.first.col (p.first.above a) (P (p.first.row u a))
    (fun i j b c eq ↦ congrArg (p.first.above a) (congrArg Prod.snd
      (p.first.cols (a₁ := (i,b)) (a₂ := (j,c)) eq)))
  choose w onFirst offFirst using first
  obtain ⟨z,onSecond,offSecond⟩ := patch (ends p.gaps) (eraser p rev) (P (p.row u))
    (eraser_eq p rev large)
  refine ⟨fun t ↦ t.elim z w, onFirst, ?_, onSecond, ?_⟩
  · intro i a j b
    exact (offFirst a _ fun k c ↦ (p.separate k j k j c b).1).trans
      (congrFun (congrFun (p.vertical u j i j) a) b)
  · intro i j a
    exact (offSecond _ fun k b ↦ (p.separate j k j k a b).1.symm).trans
      (congrFun (congrFun (p.horizontal u j i j) ()) a)

private theorem edit_rows (P : J → Bits (Rim n)) (w : Option Bool → Bits (Rim n))
    (tag : J → Option Bool) : Laminar.edit P (P - w ∘ tag) Set.univ 3 := by
  have sub : rows (P - (P - w ∘ tag)) Set.univ ≤ Submodule.span (ZMod 2) (Set.range w) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,_,rfl⟩
    rw [sub_sub_cancel]
    exact Submodule.subset_span ⟨tag j,rfl⟩
  refine (Submodule.finrank_mono sub).trans ((finrank_span_le_ncard _ (Set.toFinite _)).trans ?_)
  rw [← Set.image_univ]
  exact le_trans Set.ncard_image_le (by simp [Set.ncard_univ])

theorem center : Center := by
  intro J _ n h m P p rev large
  obtain ⟨w, first, vertical, second, horizontal⟩ := corrections p rev large
  obtain ⟨tag,onFirst,offFirst⟩ := patch p.first.row some (fun _ ↦ none)
    (fun i j a b eq ↦ congrArg some (congrArg Prod.snd
      (p.first.rows (a₁ := (i,a)) (a₂ := (j,b)) eq)))
  let Q := P - w ∘ tag
  have onSecond (i) : tag (p.row i) = none := offFirst _ fun j a ↦ p.outside j i a
  refine ⟨Q,?_, edit_rows P w tag⟩
  constructor
  · constructor
    · intro i
      funext a b
      simp [block,Q,onFirst,first,p.first.diag]
    · intro i j lt
      constructor
      · funext a b
        simp [block,Q,onFirst,first,p.first.upper i j lt]
      · funext a b
        simp [block,Q,onFirst,first,p.first.lower i j lt,firstTail]
  · have read (i j : Fin m) (a : Arm) : Q (p.row i) (ends p.gaps j a) =
        P (p.row i) (ends p.gaps j a) - eraser p rev a := by
      simp [Q,onSecond,second]
    constructor
    · intro i
      funext _ a
      exact (read _ _ _).trans (congrArg (· - eraser p rev a)
        (congrFun (congrFun (p.constant.1 (transform rev i)) ()) a))
    · intro i j lt
      cases rev
      · have test := p.constant.2 i j lt
        constructor
        · funext _ a
          exact (read i j a).trans ((congrArg (· - p.high a)
            (congrFun (congrFun test.1 ()) a)).trans (sub_self _))
        · funext _ a
          exact (read j i a).trans (congrArg (· - p.high a) (congrFun (congrFun test.2 ()) a))
      · have test := p.constant.2 j.rev i.rev (by simp [lt])
        constructor
        · funext _ a
          exact (read i.rev j.rev a).trans ((congrArg (· - p.low a)
            (congrFun (congrFun test.2 ()) a)).trans (sub_self _))
        · funext _ a
          exact (read j.rev i.rev a).trans ((congrArg (· - p.low a)
            (congrFun (congrFun test.1 ()) a)).trans
              ((by decide : ∀ x y : ZMod 2, x-y = y-x) _ _))
  · intro i j a b
    simp [Q,onFirst,vertical i]
  · intro i j a
    simp [Q,onSecond,horizontal i]

end GroupOptimization.GeneralDeltaIP.Rails
