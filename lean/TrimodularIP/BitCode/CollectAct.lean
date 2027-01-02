import TrimodularIP.BitCode.TreeCode

/-! # Dimension-bounded child generation and collection for Lemma 3.3(a) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Nearby.Node

open GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine Program
open scoped Classical

variable {Ω : Type} {E : Env Ω} {A : Ω → Node}

theorem countAct (ha : Act E (fun i ↦ (A i).source)) :
    Act E (fun i ↦ .idx (A i).count) :=
  mapAct ha.fst.fst ha fun D h ↦ h.snd.len.add (Run.one D)

theorem childAct {a : ∀ i, Fin (A i).count}
    (ha : Act E (fun i ↦ (A i).source)) (hi : Act E (fun i ↦ .idx (a i).val)) :
    Act E (fun i ↦ ((A i).child (a i)).source) :=
  mapAct ha.fst.fst (ha.pair hi) fun _ h ↦ childCode (A := A) (a := a) h.fst h.snd

/-- Collect one successful child if possible. The all-false branch
certifies the absence of a qualifying point in the whole subtree. -/
theorem collectAct {d : ℕ} {v : ∀ i, Fin (A i).count → Value}
    (ha : Act E (fun i ↦ (A i).source))
    (h : Act E (fun i ↦ .vec (A i).count (v i)))
    (hv : ∀ i j, ((A i).child j).reply d (v i j)) :
    Computes E (fun i ↦ (A i).reply (d+1)) := by
  choose b z e yes no using fun i j ↦ shape (hv i j)
  have hp : Act E (fun i ↦ pack (b i) (z i)) :=
    actCongr h fun i ↦ congrArg (Value.vec _) (funext (e i))
  let C := fun i ↦ ∃ j, b i j = true
  have test : Act E (fun i ↦ .bit (decide (C i))) :=
    mapAct ha.fst.fst hp fun _ r ↦ anyCode r
  refine branchAct (C := C) test ?_ ?_
  · have hx (i : {i // C i}) : ∃ j, b i.val j = true := i.property
    have pickResult : Act (E.on C) (fun i ↦ v i.val (pick (hx i))) :=
      mapAct (actOn ha.fst.fst C) (actOn hp C)
        fun _ r ↦ (pickCode r hx).congr fun i ↦ (e i.val _).symm
    exact ⟨_,pickResult,fun i ↦ .inl (yes i.val _ (pick_spec (hx i)))⟩
  have miss : Act (E.on fun i ↦ ¬ C i) (fun _ ↦ Job.miss) :=
    mapAct (actOn ha.fst.fst _) (actOn ha _) fun D _ ↦ (Run.no D).both (.no D)
  exact ⟨_,miss,fun i ↦ (A i.val).miss_all fun j ↦ no i.val j (Bool.eq_false_iff.mpr
    (fun he ↦ i.property ⟨j,he⟩))⟩

end GroupOptimization.TrimodularIP.Nearby.Node
