import TrimodularIP.Timing.Finish

/-!
The zero-variable case in the literal-free integer machine.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short.Translation

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

open Program

variable {Ω : Type*} {E : Env Ω} {m : Ω → ℕ} {b : ∀ i, Vec ℤ (m i)}
  {I : Ω → TrimodularIP.Instance}

/-- Scan the right hand side. Subtracting each entry from itself gives
a legal zero even if all registers were zero at the start. -/
theorem nonnegativeCode (hb : Seed.SP E (fun i ↦ .integerVector (b i))) :
    Seed.SP E (fun i ↦ .bit (decide (∀ j, 0 ≤ b i j))) := by
  refine hb.len.all (R := fun i j ↦ 0 ≤ b i j) fun _ l hj ↦ ?_
  have hv := (hb.pull l).get (i := fun j ↦ j.2) hj
  exact ((hv.subQ hv).leQ hv).iff fun _ ↦ by simp

theorem scanAct (hb : Act E (fun i ↦ .integerVector (b i))) (hp : ∀ i, 0 < m i) :
    Act E (fun i ↦ .bit (decide (∀ j, 0 ≤ b i j))) := by
  obtain ⟨_,h⟩ := hb
  let D : Env Ω := ⟨fun _ ↦ silent,E.N,fun i ↦ .integerVector (b i),
    E.pre,h.out.1,h.out.2⟩
  obtain ⟨q,hq⟩ := Seed.Integral.discrete (E := D) (fun _ ↦ rfl)
    (nonnegativeCode (b := b) (Seed.Run.arg D))
  have pad := h.pair (h.pair h)
  have a := pad.comp (Seed.Integral.start hp pad.out)
  exact ⟨_,((a.comp a.out.first).pair h).comp hq⟩

theorem nonnegativeAct (hb : Act E (fun i ↦ .integerVector (b i))) :
    Act E (fun i ↦ .bit (decide (∀ j, 0 ≤ b i j))) := by
  apply hb.len.byZero
  · have h := actOn hb.len (fun i ↦ m i = 0)
    refine actCongr (h.bool true) fun i ↦ ?_
    have he (j : Fin (m i.val)) : 0 ≤ b i.val j := by
      have := j.isLt
      have := i.2
      omega
    simp [he]
  exact scanAct (actOn hb (fun i ↦ ¬ m i = 0)) fun i ↦ Nat.pos_of_ne_zero i.2

theorem emptyAct (arg : Act E (fun i ↦ (I i).input)) (hn : ∀ i, (I i).n = 0) :
    Computes E (fun i ↦ acceptable (I i)) := by
  let C := fun i ↦ ∀ j, 0 ≤ (I i).b j
  have ht := nonnegativeAct (b := fun i ↦ (I i).b) arg.snd.fst
  have hz (i) (x : Vec ℤ (I i).n) : x = 0 := by
    ext j
    have := j.isLt
    have := hn i
    omega
  have he : Act E (fun i ↦ .integerVector (0 : Vec ℤ (I i).n)) :=
    actCongr arg.snd.snd.fst (fun i ↦ congrArg Value.integerVector (hz i _))
  refine branchAct (C := C) ht ?_ ?_
  · have hc := actOn he C
    have out := (hc.len.bool true).pair ((hc.len.bool false).pair hc)
    refine ⟨_,out,fun i ↦ ⟨.optimal 0,rfl,?_,?_⟩⟩
    · have hb : 0 ≤ (I i.1).b := i.2
      simpa only [mulVec_zero] using hb
    intro x _
    rw [hz i.val x]
  have hc := (actOn he (fun i ↦ ¬ C i)).len.bool false
  refine ⟨_,hc.pair hc,fun i ↦ ⟨.infeasible,rfl,fun x hx ↦ i.2 ?_⟩⟩
  change (I i.1).A *ᵥ x ≤ (I i.1).b at hx
  rwa [hz i.val x,mulVec_zero] at hx

end GroupOptimization.TrimodularIP.Short.Translation
