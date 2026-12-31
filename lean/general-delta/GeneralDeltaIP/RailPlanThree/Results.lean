import GeneralDeltaChallenges.RailPlan

/-! # Two pivots on distinct tracks and three readings on the remaining track -/

namespace GroupOptimization.GeneralDeltaIP.RailPlan

open Relations

namespace ThreeTracks

private abbrev K := ZMod 2
private abbrev Table := Bool → Bits (Fin 3)

private def keep : Bool → Spot Bool := fun b ↦ if b then (2,true) else (1,false)

private def support : Set (Spot Bool) :=
  {(0,false),(0,true),(1,false),(2,true)}

private def pack (a b x y : K) : Bits (Spot Bool) := fun i ↦
  ![fun c ↦ if c then b else a, fun c ↦ if c then 0 else x,
    fun c ↦ if c then y else 0, fun _ ↦ 0] i.1 i.2

private theorem packEq (w : Bits (Spot Bool)) (off : ∀ i ∉ support, w i = 0) :
    pack (w (0,false)) (w (0,true)) (w (1,false)) (w (2,true)) = w := by
  funext ⟨i,c⟩
  fin_cases i <;> cases c <;> first | rfl | exact (off _ (by simp [support])).symm

private theorem packOff (a b x y : K) : ∀ i ∉ support, pack a b x y i = 0 := by
  rintro ⟨i,c⟩ off
  fin_cases i <;> cases c <;> first | rfl | exact (off (by simp [support])).elim

-- Moving a stop away from the empty fourth item toggles one coefficient.
-- Choose the first stop to make the x coefficient of reading (0,2) equal
-- to one, then the second to make its y coefficient equal to 1 + L true 2.
private def delta (L : Table) := 1 + L false 0 + L false 1 - L false 2
private def eps (L : Table) := 1 + L true 0 + L true 1 - delta L * L true 0
private def high (L : Table) : Fin 4 := if delta L = 1 then 1 else 3
private def low (L : Table) : Fin 4 := if eps L = 1 then 2 else 3

-- Solve the two ties for the marks in item zero, leaving x and y free.
private def pivotA (L : Table) (x y : K) :=
  delta L * (x + y * L true 0) - (x * L false 0 + y * L true 0)

private def pivotB (L : Table) (x y : K) :=
  eps L * y - (x * L false 1 + y * L true 1)

private def plan (L : Table) : Upper 2 where
  keep := keep
  support := support
  start := ![(0,0),(0,1)]
  stop := ![(high L,0),(low L,1)]
  target := if L true 2 = 1 then ![(0,2),(2,2),(1,2)] else ![(1,2),(2,2),(0,2)]
  encode z := pack (pivotA L (z false) (z true)) (pivotB L (z false) (z true)) (z false) (z true)

private theorem bit (u : K) : u = 1 ∨ u = 0 := (by decide : ∀ s : K, s = 1 ∨ s = 0) u

private theorem reads (L : Table) (a b x y : K) :
    let f := signal Laminar.triple L (pack a b x y)
    f (0,0) = a + (x * L false 0 + y * L true 0) ∧
    f (0,1) = b + (x * L false 1 + y * L true 1) ∧
    f (high L,0) = delta L * (x + y * L true 0) ∧
    f (low L,1) = eps L * y ∧
    f (0,2) = a + b + (x * L false 2 + y * L true 2) ∧
    f (1,2) = x + y * L true 2 ∧ f (2,2) = y := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  case refine_3 =>
    rcases bit (delta L) with h|h <;>
      simp [high,h,signal,Fintype.sum_prod_type,Fin.sum_univ_succ,
        entry,pack,Laminar.triple]
  case refine_4 =>
    rcases bit (eps L) with h|h <;>
      simp [low,h,signal,Fintype.sum_prod_type,Fin.sum_univ_succ,
        entry,pack,Laminar.triple]
  all_goals
    simp [signal,Fintype.sum_prod_type,Fin.sum_univ_succ,entry,pack,Laminar.triple]
  exact add_comm b a

private theorem fitsPack (L : Table) (a b x y : K) :
    fits Laminar.triple L (plan L) (pack a b x y) ↔
    pivotA L x y = a ∧ pivotB L x y = b := by
  obtain ⟨h₀,h₁,h₂,h₃,_⟩ := reads L a b x y
  constructor
  · intro fit
    have e₀ := fit.2 0
    have e₁ := fit.2 1
    simp only [plan,Matrix.cons_val_zero,Matrix.cons_val_one,h₀,h₁,h₂,h₃] at e₀ e₁
    exact ⟨sub_eq_iff_eq_add.mpr e₀.symm,sub_eq_iff_eq_add.mpr e₁.symm⟩
  · rintro ⟨ra,rb⟩
    refine ⟨packOff _ _ _ _,?_⟩
    intro i
    fin_cases i
    · exact h₀.trans ((sub_eq_iff_eq_add.mp ra).symm.trans h₂.symm)
    · exact h₁.trans ((sub_eq_iff_eq_add.mp rb).symm.trans h₃.symm)

private theorem output (L : Table) (z : Bits Bool) (i : Fin 3) :
    signal Laminar.triple L ((plan L).encode z) ((plan L).target i) = colors z i := by
  let x := z false
  let y := z true
  obtain ⟨_,_,_,_,first,next,last⟩ := reads L (pivotA L x y) (pivotB L x y) x y
  have sum : pivotA L x y + pivotB L x y + (x * L false 2 + y * L true 2) =
      x + y * (1 + L true 2) := by
    unfold pivotA pivotB eps delta
    ring
  rw [sum] at first
  change signal Laminar.triple L (pack (pivotA L x y) (pivotB L x y) x y) _ = _
  rcases bit (L true 2) with h | h
  · simp [h,show (1 : K) + 1 = 0 by decide] at first next
    simp only [plan,h,ite_true]
    fin_cases i
    · exact first
    · exact last
    · exact next
  · simp [h] at first next
    simp only [plan,h,zero_ne_one,ite_false]
    fin_cases i
    · exact next
    · exact last
    · exact first

private theorem solved (L : Table) : Solves Laminar.triple L (plan L) colors := by
  constructor
  · intro i a
    fin_cases i <;> rfl
  · change pack (pivotA L 0 0) (pivotB L 0 0) 0 0 = 0
    simp [pivotA,pivotB]
    exact packEq 0 (fun _ _ ↦ rfl)
  · intro z
    exact (fitsPack L _ _ _ _).mpr ⟨rfl,rfl⟩
  · intro z
    funext i
    cases i <;> rfl
  · intro w fit
    have eq := packEq w fit.1
    rw [← eq] at fit
    obtain ⟨a,b⟩ := (fitsPack L _ _ _ _).mp fit
    change pack (pivotA L (w (1,false)) (w (2,true))) (pivotB L (w (1,false)) (w (2,true)))
      (w (1,false)) (w (2,true)) = w
    rw [a,b,eq]
  · exact output L

end ThreeTracks

open ThreeTracks

theorem three : Three := by
  intro T L eq
  refine ⟨2,plan L,?_,?_,solved L⟩
  · constructor
    · intro i
      apply (eq _ _).mpr
      fin_cases i <;> simp [plan] <;> split <;> rfl
    · intro i
      apply (eq _ _).mpr
      fin_cases i <;> rfl
    · intro i
      rw [eq]
      simp only [plan]
      fin_cases i <;> decide
    · intro i j ne
      rw [eq]
      simp only [plan]
      fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | decide
    · intro i
      fin_cases i <;> simp [plan,high,low] <;> split <;> decide
  · simp only [plan]
    split <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide

end GroupOptimization.GeneralDeltaIP.RailPlan
