import GeneralDeltaIP.FiberCode.Call
import TrimodularIP.RecoveryCode.Midpoint

/-! # A counted search using the original decision program

Each iteration reads the current endpoints and the query. When there is
no interior integer, the branch returns the endpoints without another call.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Gain.ValueCode

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open TrimodularIP.UnitBox.Recovery (interval advance pack mid midCode interval_size)
open scoped Classical

variable {Ω : Type} {J : Ω → Task} {Ξ : Type} (π : Ξ → Ω)
  {I : ∀ i, Box (J (π i)).n} {c : ∀ i, Fin (J (π i)).n → ℤ}
  {src : Ξ → Value} {a b : Ξ → ℤ}

private theorem step (h : DecisionCode J)
    (arg : Binary src (fun i ↦ (J (π i)).query (I i) (c i)))
    (ends : Binary src (fun i ↦ .integerPair (a i) (b i))) :
    Binary src (fun i ↦ pack (advance ((J (π i)).answer (I i) (c i)) (a i) (b i))) := by
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst.fst
  let C := fun i ↦ b i ≤ a i + 1
  have done : Binary src (fun i ↦ .bit (decide (C i))) := by
    refine Binary.map seed ends fun D g ↦ (g.snd.leQ (g.fst.addQ (Run.oneQ D))).iff ?_
    intro i
    unfold C
    norm_cast
  refine Binary.split (C := C) done ?_ ?_
  · exact (ends.pull Subtype.val).congr fun i ↦ by rw [advance, ite_eq_left i.property]; rfl
  let p := Subtype.val (p := fun i ↦ ¬ C i)
  have hm := midCode seed ends
  have ht := h.call π (I := I) (c := c) (V := fun i ↦ mid (a i) (b i)) (arg.pair hm)
  refine Binary.map (seed.pull p) ((ends.pair (hm.pair ht)).pull p) fun D g ↦ ?_
  have yes : SP D (fun i ↦ .bit (decide ((J (π i.val)).answer (I i.val) (c i.val)
      (mid (a i.val) (b i.val)) = true))) := g.snd.snd.congr fun _ ↦ by simp [p]
  have next := yes.ite (g.snd.fst.both g.fst.snd) (g.fst.fst.both g.snd.fst)
  refine next.congr fun i ↦ ?_
  rw [advance, ite_eq_right i.property]
  dsimp only [p, pack, Value.integerPair]
  split <;> rfl

/-- Nested intervals keep register sizes bounded by the initial pair. -/
theorem loop (h : DecisionCode J) {n : Ξ → ℕ}
    (arg : Binary src (fun i ↦ (J (π i)).query (I i) (c i)))
    (ends : Binary src (fun i ↦ .integerPair (a i) (b i)))
    (count : Binary src (fun i ↦ .idx (n i))) (hab : ∀ i, a i < b i) :
    Binary src (fun i ↦ .rat (interval ((J (π i)).answer (I i) (c i)) (a i) (b i) (n i)).1) := by
  let v := fun i ↦ interval ((J (π i)).answer (I i) (c i)) (a i) (b i)
  have out : Binary src (fun i ↦ pack (v i (n i))) := by
    refine Binary.loop (v := fun i j ↦ pack (v i j)) count ends ?_ ?_
    · exact (ends.sized.pull Sigma.fst).mono fun i ↦ interval_size (hab i.1) _ _
    let d := Binary.arg (fun i : Steps n ↦ src i.1)
      (fun i ↦ .pair (.idx i.2.val) (pack (v i.1 i.2.val)))
    exact step (Ξ := Steps n) (fun i ↦ π i.1) (I := fun i ↦ I i.1) (c := fun i ↦ c i.1)
      (a := fun i ↦ (v i.1 i.2.val).1) (b := fun i ↦ (v i.1 i.2.val).2)
      h (d.fst.seq (arg.pull Sigma.fst)) d.snd.snd
  exact out.fst

end GroupOptimization.GeneralDeltaIP.Gain.ValueCode
