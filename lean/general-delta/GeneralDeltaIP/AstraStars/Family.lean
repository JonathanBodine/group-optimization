import GeneralDeltaIP.AstraStars.Find

/-! # One comparison routine for all graph sizes and support bounds -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Stars

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading GroupSFM GroupSFM.Machine GroupConstrainedIP IP StarRepair Subdivision Actual
open scoped Classical


theorem after_filter {N m p r b d : ℕ}
    (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m) (B : Fin b → Fractions N)
    (A : Matrix (Fin N) (Fin m) ℤ) (good : allowed d H a z B)
    (pre : Preliminary (Cap.rowSpace H) a z A) (s : Fin p → Fin m)
    (sel : Retains A (keep A (listed B)) s) :
    accepts 200009 d H a z B (result s (A.submatrix id s)) := by
  obtain ⟨S,hit⟩ := pre.shape
  obtain ⟨thinStar,support⟩ := Actual.restrict (p := p) a z S A hit
  have sparse : ∀ w ∈ listed B, w ∈ dual (Cap.rowSpace H) ∧ thin A w d :=
    fun w hw ↦ ⟨(good w hw).1,(thinStar w).trans (good w hw).2⟩
  have ok := selectionSound A _ (listed B) pre.simple pre.near pre.gap sparse s sel
  refine ⟨p,s,_,rfl,sel.1,support s ok.simple ok.root,ok.simple,ok.root,ok.exactRelations,
    ok.near.trans ?_,ok.cap.trans (Nat.pow_le_pow_right (by decide) ?_),?_⟩
  · nlinarith [Nat.zero_le (d * beta (Cap.rowSpace H) a z)]
  · nlinarith [Nat.zero_le (d * beta (Cap.rowSpace H) a z)]
  intro w sets apart bad
  exact (ok.packing sets apart bad).trans (by
    nlinarith [Nat.zero_le (d * beta (Cap.rowSpace H) a z)])

private theorem empty_solution {N b q : ℕ} (R : Set (Fin N → ℚ))
    (Y : Matrix (Fin N) (Fin 0) ℤ) : Solution ⊥ R Y b q := by
  have simple : ∀ e, Simple (Y e) := fun e ↦ Or.inl (funext fun j ↦ Fin.elim0 j)
  have root : grounded Y := by
    intro S ne
    exact (ne (Finset.ext fun j ↦ Fin.elim0 j)).elim
  have empty : readings ℚ Y = ⊥ := by
    rw [readings,Set.range_eq_empty,Submodule.span_empty]
  have bound : rho (readings ℚ Y) ≤ 2 ^ q := by
    rw [empty,rho_bot]
    exact Nat.one_le_pow _ _ (by decide)
  refine ⟨simple,root,?_,?_,bound,packing simple root bound⟩
  · intro r _
    rw [empty]
    apply mem_dual.mpr
    intro x hx
    rw [show x = 0 from hx,zero_dotProduct]
  rw [empty,distance_self]
  exact Nat.zero_le _

theorem emptyLift {N m r b d : ℕ} (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m)
    (B : Fin b → IP.Fractions N) (zero : r = 0) :
    accepts 200009 d H a z B (.pair (.integerMatrix H) (.integerMatrix H)) := by
  subst r
  let Y : Matrix (Fin N) (Fin 0) ℤ := 0
  let s : Fin 0 → Fin m := Fin.elim0
  refine ⟨0,s,Y,?_,fun i ↦ Fin.elim0 i,fun _ i ↦ Fin.elim0 i,?_⟩
  · have left : Value.integerMatrix H = Path.labels s :=
      congrArg (Value.vec 0) (funext fun i ↦ Fin.elim0 i)
    have right : H = Yᵀ := Matrix.ext fun i ↦ Fin.elim0 i
    exact congrArg₂ Value.pair left (congrArg Value.integerMatrix right)
  rw [Cap.rowSpace,Set.range_eq_empty,Submodule.span_empty]
  exact empty_solution _ _



variable {Ω : Type} {E : Env Ω} {N m r b d : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)} {B : ∀ i, Fin (b i) → Fractions (N i)}

theorem positive_code (src : SP E (fun i ↦ problem (H i) (a i) (z i) (B i)))
    (full : ∀ i, LinearIndependent ℚ (overQ (H i)).row)
    (good : ∀ i, allowed (d i) (H i) (a i) (z i) (B i))
    (pos : ∀ i, 0 < r i) :
    ∃ y, SP E y ∧ ∀ i, accepts 200009 (d i) (H i) (a i) (z i) (B i) (y i) := by
  let _ : ∀ i, Nonempty (Fin (m i)) := fun i ↦ vertexPositive _ (a i) (full i) (pos i)
  obtain ⟨A,rawA,pre⟩ := find src.fst
  obtain ⟨p,s,sel,out⟩ := filterList rawA src.snd (fun i ↦ (pre i).simple)
  exact ⟨_,out,fun i ↦ after_filter _ _ _ _ _ (good i) (pre i) (s i) (sel i)⟩

theorem familyLift : FamilyLift := by
  refine ⟨200009,by decide,?_⟩
  intro Ω E N m r b d H a z B src full good
  let C := fun i ↦ r i = 0
  have mat := src.fst.snd.fst
  obtain ⟨y,code,ok⟩ := positive_code (src.pull (E.on_lift (fun i ↦ ¬ C i)))
    (fun i ↦ full i.val) (fun i ↦ good i.val) (fun i ↦ Nat.pos_of_ne_zero i.property)
  let out (i : Ω) := if h : C i then
    Value.pair (.integerMatrix (H i)) (.integerMatrix (H i)) else y ⟨i,h⟩
  have run : SP E out := by
    refine Run.branch (C := C) (mat.len.eq (Run.const E 0)) ?_ ?_
    · exact ((mat.both mat).pull (E.on_lift C)).congr fun i ↦
        by unfold out; rw [dite_eq_left i.property]
    exact code.congr fun i ↦ by unfold out; rw [dite_eq_right i.property]
  have done (i) : accepts 200009 (d i) (H i) (a i) (z i) (B i) (out i) := by
    unfold out
    split
    · exact emptyLift _ _ _ _ (by assumption)
    rename_i h
    exact ok ⟨i,h⟩
  unfold accepts at done
  choose p s Y eq good' using done
  exact ⟨p,s,Y,run.congr eq,good'⟩

end GroupOptimization.GeneralDeltaIP.Astra.Stars
