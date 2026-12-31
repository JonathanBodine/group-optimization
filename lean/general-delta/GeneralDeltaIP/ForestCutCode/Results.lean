import GeneralDeltaIP.ForestCutCode.Basic

/-! # Computing all terminal cuts and adding one root -/

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open ForestLift StarCode GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
    {T : ∀ i, ForestLift.Tree (Fin (m i))} {D : ∀ i, Table (N i) (m i)}
    {t u v : ∀ i, Fin (m i)} {e : ∀ i, Fin (N i)}

private theorem armMask (forest : Known E T) (left : SP E (fun i ↦ .idx (u i).val))
    (right : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .mask ((T i).arm (u i) (v i)).toFinset) := by
  have p := forest.paths.get (i := u) left
  have q := forest.paths.get (i := v) right
  refine p.len.mask fun _ l j ↦ ?_
  refine (((p.pull l).mem j).conj ((q.pull l).mem j).neg).iff fun _ ↦ ?_
  rw [Set.mem_toFinset,Set.mem_toFinset,Set.mem_toFinset]
  rfl

private theorem interLimits (forest : Known E T) (key : SP E (fun i ↦ .idx (t i).val))
    {S R : ∀ i, Set (Fin (m i))}
    (left : SP E (fun i ↦ .mask (S i).toFinset))
    (right : SP E (fun i ↦ .mask (R i).toFinset)) :
    SP E (fun i ↦ .bit (decide (limits (T i) (S i ∩ R i) (t i)))) := by
  refine limitsCode forest (fun i ↦ S i ∩ R i) ?_ key
  exact (left.inter right).congr fun i ↦ congrArg Value.mask (by ext; simp)

theorem sliceCode (forest : Known E T) (data : Given E D)
    (edge : SP E (fun i ↦ .idx (e i).val)) (key : SP E (fun i ↦ .idx (t i).val)) :
    SP E (fun i ↦ .bit (decide (slice (T i) (D i).r ((D i).R (e i))
      ((D i).u (e i)) ((D i).v (e i)) ((D i).x (e i)) ((D i).y (e i)) (t i)))) := by
  have p := data.u.get (i := e) edge
  have q := data.v.get (i := e) edge
  have x := disagreeCode data edge (fun i ↦ (D i).x (e i)) fun j ↦ (data.x j).entry edge
  have y := disagreeCode data edge (fun i ↦ (D i).y (e i)) fun j ↦ (data.y j).entry edge
  have special := (interLimits forest key (armMask forest p q) x).disj
    (interLimits forest key (armMask forest q p) x)
  have ordinary := (interLimits forest key (forest.paths.get (i := fun i ↦ (D i).u (e i)) p) x).disj
    (interLimits forest key (forest.paths.get (i := fun i ↦ (D i).v (e i)) q) y)
  refine ((oppositeCode data edge).ite special ordinary).congr fun i ↦ ?_
  unfold slice
  split <;> simp [*]

theorem cutCode : CutCode := by
  intro Ω E N m T D P forest data mask
  refine forest.up.len.mask fun _ l t ↦ ?_
  refine ((mask.len.pull l).any (R := fun (i : Steps m) e ↦ e ∈ P i.1 ∧
    slice (T i.1) (D i.1).r ((D i.1).R e) ((D i.1).u e) ((D i.1).v e)
      ((D i.1).x e) ((D i.1).y e) i.2) ?_).iff fun _ ↦ by simp [Table.cuts]
  intro F k e
  have tree : Known F (fun i ↦ T i.1.1) :=
    ⟨forest.up.pull (k.trans l),forest.ht.pull (k.trans l),forest.paths.pull (k.trans l),
      forest.liveMask.pull (k.trans l)⟩
  have rows : Given F (fun i ↦ D i.1.1) :=
    ⟨data.u.pull (k.trans l),data.v.pull (k.trans l),fun j ↦ (data.dom j).pull (k.trans l),
      fun j ↦ (data.r j).pull (k.trans l),fun j ↦ (data.x j).pull (k.trans l),
      fun j ↦ (data.y j).pull (k.trans l)⟩
  exact (((mask.pull (k.trans l)).mem e).conj (sliceCode tree rows e (t.pull k))).iff
    fun _ ↦ by rw [Set.mem_toFinset]

theorem terminalCode : TerminalCode := by
  intro Ω E N m T D P forest data mask
  have root : SP E (fun i ↦ .mask (roots (T i))) := by
    refine forest.liveMask.len.mask fun _ l v ↦ ?_
    exact ((forest.liveMask.pull l).mem v).neg.iff fun _ ↦ by simp [roots]
  exact unionCode (cutCode forest data mask) (stepCode root.len.empty root)

end GroupOptimization.GeneralDeltaIP.ForestCode
