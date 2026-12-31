import GeneralDeltaIP.FlowBusy.Roots

/-! # Equal boundary status and complete coverage of an uncut table -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset GainGraphs
open scoped Classical

variable {G : Type} [AddCommGroup G] {J : Instance G}
  {E : Type} {R : J.Roots E}

variable {i : Fin J.s} {X : Finset (State (Fin J.n))}

private def inside (J : Instance G) (i : Fin J.s) (X : Finset (State (Fin J.n))) (k : Fin 3) :=
  ∃ v a, J.A i k = some (v,a) ∧ ∀ s, (v,s) ∈ X

omit [AddCommGroup G] in
private theorem inside_iff {k} {v a} (pv : J.A i k = some (v,a)) :
    inside J i X k ↔ ∀ s, (v,s) ∈ X := by simp [inside,pv]

private theorem across {u : E} (table : R.table u = i)
    (no : ∀ s, ¬ Atlas.crosses R.graph X (u,s)) :
    inside J i X (R.plus u) ↔ inside J i X (R.minus u) := by
  subst i
  rw [inside_iff (R.atPlus u),inside_iff (R.atMinus u)]
  have f : (R.dart u).tail ∈ X ↔ (R.dart u).head ∈ X := not_not.mp (no true)
  have b : mate (R.dart u).head ∈ X ↔ mate (R.dart u).tail ∈ X := not_not.mp (no false)
  have atBoth (x : State (Fin J.n)) :
      (∀ s, (x.1,s) ∈ X) ↔ x ∈ X ∧ mate x ∈ X := by
    obtain ⟨v,_|_⟩ := x <;> simp [mate,Bool.forall_bool,and_comm]
  rw [atBoth,atBoth,f,b]

private theorem intersect {P : Fin 3 → Prop} {k l a b c d}
    (ab : a ≠ b) (cd : c ≠ d) (fk : k = a ∨ k = b) (fl : l = c ∨ l = d)
    (one : P a ↔ P b) (two : P c ↔ P d) : P k ↔ P l := by
  have mid : P a ↔ P c := by
    have : a = c ∨ b = c ∨ a = d ∨ b = d := by omega
    rcases this with rfl | rfl | rfl | rfl
    · rfl
    · exact one
    · exact two.symm
    exact one.trans two.symm
  rcases fk with rfl|rfl <;> rcases fl with rfl|rfl
  · exact mid
  · exact mid.trans two
  · exact one.symm.trans mid
  exact one.symm.trans (mid.trans two)

variable [Fintype G] {r : ℕ} {y : J.Word} {L : List (SimpleCycle R.graph)}
  {W : List (Walk R.graph)} {Y : Finset (State (Fin J.n))}

theorem uncovered (_ready : J.Ready r) (trace : Trace R y L)
    (both : ∀ e ∈ L.flatMap (fun C ↦ C.arcs), ∀ s : Bool, (e.1,s) ∈ W.flatMap Walk.arcs)
    (nb : i ∉ R.busy W X) {k l : Fin 3} {v w : Fin J.n} {a b : Bool}
    (pv : J.A i k = some (v,a)) (pw : J.A i l = some (w,b))
    (mk : J.move i (y i) k ≠ 0) (ml : J.move i (y i) l ≠ 0) :
    (∀ s, (v,s) ∈ X) ↔ (∀ s, (w,s) ∈ X) := by
  obtain ⟨e,he,te,ek⟩ := trace.moved.mp mk
  obtain ⟨f,hf,tf,fl⟩ := trace.moved.mp ml
  rw [← inside_iff pv,← inside_iff pw]
  exact intersect (R.ends_ne _) (R.ends_ne _) ek fl
    (across te (Roots.no_cross nb te (both _ he)))
    (across tf (Roots.no_cross nb tf (both _ hf)))

theorem covered {A : Atlas J.n G} {H : AddSubgroup G} {b : ℚ} {π : Fin J.n → G} {σ : G}
    {U : Fin J.s → Finset (Fin 3)}
    (_ready : J.Ready r) (trace : Trace R y L)
    (both : ∀ e ∈ L.flatMap (fun C ↦ C.arcs), ∀ s : Bool, (e.1,s) ∈ W.flatMap Walk.arcs)
    (nbX : i ∉ R.busy W X) (nbY : i ∉ R.busy W Y)
    (data : A.PieceData R H b X Y π σ U)
    (fresh : ∀ k v a, J.A i k = some (v,a) → J.move i (y i) k ≠ 0 → A.Fresh X Y v) :
    ∀ k ∉ U i, J.move i (y i) k = 0 := by
  intro k hk
  by_contra mk
  obtain ⟨e,he,table,pos⟩ := trace.moved.mp mk
  have ht := fresh _ _ _ (table ▸ R.atPlus e.1 : J.A i (R.plus e.1) = some (R.dart e.1).tail)
    (trace.moved.mpr ⟨e,he,table,Or.inl rfl⟩)
  have hh := fresh _ _ _ (table ▸ R.atMinus e.1 : J.A i (R.minus e.1) = some (R.dart e.1).head)
    (trace.moved.mpr ⟨e,he,table,Or.inr rfl⟩)
  have cv := data.covers e.1 ht hh (Roots.no_cross nbX table (both _ he))
    (Roots.no_cross nbY table (both _ he))
  rw [table] at cv
  exact hk (pos.elim (fun eq ↦ eq.symm ▸ cv.1) (fun eq ↦ eq.symm ▸ cv.2))

theorem flowBusy : FlowBusy := by
  intro G E _ _ J R W X
  refine ⟨R.busy_card W X,?_⟩
  intro r y L i ready trace both nb
  refine ⟨?_,?_⟩
  · intro k l v w a b pv pw mk ml
    exact uncovered ready trace both nb pv pw mk ml
  intro Y A H b π σ U nbY data fresh
  exact covered ready trace both nb nbY data fresh

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
