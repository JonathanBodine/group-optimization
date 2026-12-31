import GeneralDeltaChallenges.RecordsChoose

/-! # Selecting one gap in each pair and retaining the ordered records -/

namespace GroupOptimization.GeneralDeltaIP.Records

open Function

theorem filterGaps : FilterGaps := by
  intro J n h t P f g H D L large data
  let i : Fin t := ⟨0,by omega⟩
  let j : Fin t := ⟨1,by omega⟩
  have lt : i < j := Nat.zero_lt_one
  let read := fun (X : Unit → Relations.Bits Endpoint) (a : Fin 3) (u : Bool) ↦
    X () ((a,u),false) + X () ((a,u),true)
  have pick (a : Fin 3) : ∃ u, read D a u ≠ read H a u := by
    have hi : read H a false = read H a true := by
      rw [← (data.2 i j lt).1]
      exact g.equal i j lt a
    have diag : read D a false ≠ read D a true := by
      rw [← data.1 j]
      exact g.opposite j a
    by_cases first : read D a false = read H a false
    · exact ⟨true, fun second ↦ diag (first.trans (hi.trans second.symm))⟩
    exact ⟨false, first⟩
  choose b diff using pick
  exact ⟨b,diff⟩

theorem finish : Finish := by
  intro J n h t P f g H D L b test first order sep vert horiz data
  let gaps := fun (i : Fin t) (a : Fin 3) ↦ (g.item i).pair a (b a)
  let row := fun i ↦ (g.item i).row
  refine ⟨⟨f,row,gaps,H () ∘ port b,D () ∘ port b,L () ∘ port b,first,?_,?_,g.away,
    g.rows,?_,fun i a ↦ g.margin i (port b a),?_,horiz,?_,test⟩⟩
  · exact ⟨fun i j a ↦ order.sideEq i j (port b a),
      fun i j a c ↦ order.atOne i j (port b a) (port b c),
      fun i j u w ij uw a c ↦ order.pair i j u w ij uw (port b a) (port b c),
      fun i j ij a c ↦ order.apart i j ij (port b a) (port b c)⟩
  · exact fun i j u d a c ↦ sep i j u d a (port b c)
  · intro i a c eq
    exact congrArg Prod.fst (g.different i (a₁ := (a,b a)) (a₂ := (c,b c)) eq)
  · intro i j u d
    funext a c
    exact congrFun (congrFun (vert i j u d) a) (port b c)
  · let keep := fun (X : Unit → Relations.Bits Endpoint) (_ : Unit) ↦ X () ∘ port b
    exact ⟨fun i ↦ congrArg keep (data.1 i), fun i j lt ↦
      ⟨congrArg keep (data.2 i j lt).1, congrArg keep (data.2 i j lt).2⟩⟩

end GroupOptimization.GeneralDeltaIP.Records
