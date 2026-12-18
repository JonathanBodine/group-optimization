import GroupOptimization.Minimization.Machine

/-! # Including ordinary programs in the language with literals -/

noncomputable section
namespace GroupOptimization.GroupSFM.Machine.LiteralLift

/-! An ordinary subroutine is also an expression in the extended syntax.
The charge for constructing pairs will be paid again on compilation. -/

def liftOp : Prim → WithLiterals.Prim
  | .fst => .fst | .snd => .snd | .len => .len | .get => .get | .not => .not
  | .and => .and | .or => .or | .add => .add | .sub => .sub | .mul => .mul
  | .lt => .lt | .eq => .eq | .addQ => .addQ | .subQ => .subQ | .mulQ => .mulQ
  | .divQ => .divQ | .leQ => .leQ

theorem op_eq (p : Prim) (x : Value) : (liftOp p).eval x = p.eval x := by
  cases p <;> cases x <;> try rfl
  all_goals rename_i a b; cases a <;> cases b <;> rfl

def liftQ : Code → WithLiterals.Code
  | .prim p => .prim (liftOp p)
  | .ask => .ask
  | .pair p q => .pair (liftQ p) (liftQ q)
  | .comp p q => .comp (liftQ p) (liftQ q)
  | .branch p q r => .branch (liftQ p) (liftQ q) (liftQ r)
  | .tab p q => .tab (liftQ p) (liftQ q)
  | .loop p q r => .loop (liftQ p) (liftQ q) (liftQ r)

def liftZ : ICode → WithLiterals.ICode
  | .rational p => .rational (liftQ p)
  | .divide => .divide
  | .pair p q => .pair (liftZ p) (liftZ q)
  | .comp p q => .comp (liftZ p) (liftZ q)
  | .branch p q r => .branch (liftZ p) (liftZ q) (liftZ r)
  | .tab p q => .tab (liftZ p) (liftZ q)
  | .loop p q r => .loop (liftZ p) (liftZ q) (liftZ r)

theorem many_le {n : ℕ} {a b : Fin n → Cost}
    (ht : ∀ i, (a i).time ≤ (b i).time) (hw : ∀ i, (a i).bits ≤ (b i).bits) :
    (Cost.many a).time ≤ (Cost.many b).time ∧ (Cost.many a).bits ≤ (Cost.many b).bits :=
  ⟨Nat.add_le_add_right (Finset.sum_le_sum fun i _ ↦ ht i) _,
    Finset.sup_le (s := Finset.univ) fun i _ ↦ (hw i).trans (Cost.many_le (a := b) i).2.2⟩

theorem ofQ {p x t y} (h : Exec silent p x t y) :
    ∃ a, WithLiterals.Exec silent (liftQ p) x a y ∧ a.time ≤ t.time ∧ a.bits ≤ t.bits := by
  induction h with
  | prim h => exact ⟨_,.prim (by rw [op_eq]; exact h),le_rfl,le_rfl⟩
  | ask h _ => exact False.elim h
  | pair _ _ ih jh =>
    obtain ⟨_,ha,ta,wa⟩ := ih
    obtain ⟨_,hb,tb,wb⟩ := jh
    exact ⟨_,.pair ha hb, by simp only [Cost.pair,Cost.join]; omega,
      (max_le_max wa wb).trans (le_max_left ..)⟩
  | comp _ _ ih jh | branchT _ _ ih jh | branchF _ _ ih jh =>
    obtain ⟨_,ha,ta,wa⟩ := ih
    obtain ⟨_,hb,tb,wb⟩ := jh
    first
    | exact ⟨_,.comp ha hb,Nat.add_le_add_right (Nat.add_le_add ta tb) _,max_le_max wa wb⟩
    | exact ⟨_,.branchT ha hb,Nat.add_le_add_right (Nat.add_le_add ta tb) _,max_le_max wa wb⟩
    | exact ⟨_,.branchF ha hb,Nat.add_le_add_right (Nat.add_le_add ta tb) _,max_le_max wa wb⟩
  | tab _ _ ih jh =>
    obtain ⟨_,ha,ta,wa⟩ := ih
    choose b hb tb wb using jh
    have ⟨t,w⟩ := many_le (a := b) tb wb
    exact ⟨_,.tab ha hb,Nat.add_le_add_right (Nat.add_le_add ta t) _,max_le_max wa w⟩
  | @loop _ _ _ _ _ _ _ _ y _ _ _ ih jh kh =>
    obtain ⟨_,ha,ta,wa⟩ := ih
    obtain ⟨_,hb,tb,wb⟩ := jh
    choose c hc tc wc using kh
    have ⟨t,w⟩ := many_le (a := c) tc wc
    exact ⟨_,.loop (y := y) ha hb hc, by simp only [Cost.join]; omega,
      max_le_max wa (max_le_max wb w)⟩

theorem ofZ {p x t y} (h : IExec p x t y) :
    ∃ a, WithLiterals.IExec (liftZ p) x a y ∧ a.time ≤ t.time ∧ a.bits ≤ t.bits := by
  induction h with
  | rational h =>
    obtain ⟨_,h,t,b⟩ := ofQ h
    exact ⟨_,.rational h,t,b⟩
  | divide h hx hy => exact ⟨_,.divide h hx hy,le_rfl,le_rfl⟩
  | pair _ _ ih jh =>
    obtain ⟨_,ha,ta,wa⟩ := ih
    obtain ⟨_,hb,tb,wb⟩ := jh
    exact ⟨_,.pair ha hb, by simp only [Cost.pair,Cost.join]; omega,
      (max_le_max wa wb).trans (le_max_left ..)⟩
  | comp _ _ ih jh | branchT _ _ ih jh | branchF _ _ ih jh =>
    obtain ⟨_,ha,ta,wa⟩ := ih
    obtain ⟨_,hb,tb,wb⟩ := jh
    first
    | exact ⟨_,.comp ha hb,Nat.add_le_add_right (Nat.add_le_add ta tb) _,max_le_max wa wb⟩
    | exact ⟨_,.branchT ha hb,Nat.add_le_add_right (Nat.add_le_add ta tb) _,max_le_max wa wb⟩
    | exact ⟨_,.branchF ha hb,Nat.add_le_add_right (Nat.add_le_add ta tb) _,max_le_max wa wb⟩
  | tab _ _ ih jh =>
    obtain ⟨_,ha,ta,wa⟩ := ih
    choose b hb tb wb using jh
    have ⟨t,w⟩ := many_le (a := b) tb wb
    exact ⟨_,.tab ha hb,Nat.add_le_add_right (Nat.add_le_add ta t) _,max_le_max wa w⟩
  | @loop _ _ _ _ _ _ _ _ y _ _ _ ih jh kh =>
    obtain ⟨_,ha,ta,wa⟩ := ih
    obtain ⟨_,hb,tb,wb⟩ := jh
    choose c hc tc wc using kh
    have ⟨t,w⟩ := many_le (a := c) tc wc
    exact ⟨_,.loop (y := y) ha hb hc, by simp only [Cost.join]; omega,
      max_le_max wa (max_le_max wb w)⟩

end GroupOptimization.GroupSFM.Machine.LiteralLift
