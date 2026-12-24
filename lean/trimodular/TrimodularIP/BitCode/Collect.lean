import TrimodularIP.BitCode.LeafCode

/-!
# Reading a successful child, or certifying failure of all children
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Nearby.Node

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin UnitBox
open scoped Classical



variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {b : ∀ i, Fin (n i) → Bool} {z : ∀ i, Fin (n i) → Value}

def pack {n : ℕ} (b : Fin n → Bool) (z : Fin n → Value) :=
  Value.vec n (fun i ↦ .pair (.bit (b i)) (z i))

theorem anyCode (h : SP E (fun i ↦ pack (b i) (z i))) :
    SP E (fun i ↦ .bit (decide (∃ j, b i j = true))) := by
  exact h.len.any (R := fun i j ↦ b i j = true)
    fun _ l hi ↦ ((h.pull l).get (i := fun i ↦ i.2) hi).fst.holds

theorem pickCode (h : SP E (fun i ↦ pack (b i) (z i)))
    (hex : ∀ i, ∃ j, b i j = true) :
    SP E (fun i ↦ .pair (.bit (b i (pick (hex i)))) (z i (pick (hex i)))) := by
  have hj := h.len.selectIndex (R := fun i j ↦ b i j = true) hex
    fun _ l hi ↦ ((h.pull l).get (i := fun i ↦ i.2) hi).fst.holds
  exact h.get (i := fun i ↦ pick (hex i)) hj

variable {A : Ω → Node} {d : ℕ}

theorem shape {a : Node} {v : Value} (h : a.reply d v) :
    ∃ b z, v = .pair (.bit b) z ∧
      (b = true → a.I.found v) ∧ (b = false → a.reply d Job.miss) := by
  rcases h with ⟨x,e,ok⟩|⟨e,hn⟩
  · exact ⟨true,_,e,fun _ ↦ ⟨x,e,ok⟩,fun h ↦ by contradiction⟩
  exact ⟨false,_,e,fun h ↦ by contradiction,fun _ ↦ .inr ⟨rfl,hn⟩⟩

theorem collect {v : ∀ i, Fin (A i).count → Value}
    (h : Binary (fun i ↦ (A i).source) (fun i ↦ .vec (A i).count (v i)))
    (hv : ∀ i j, ((A i).child j).reply d (v i j)) :
    Procedure (fun i ↦ (A i).source) (fun i ↦ (A i).reply (d+1)) := by
  choose b z e yes no using fun i j ↦ shape (hv i j)
  have h' : Binary (fun i ↦ (A i).source) (fun i ↦ pack (b i) (z i)) :=
    h.congr fun i ↦ congrArg (Value.vec _) (funext (e i))
  let C := fun i ↦ ∃ j, b i j = true
  have test : Binary (fun i ↦ (A i).source) (fun i ↦ .bit (decide (C i))) :=
    Binary.map seed h' fun _ a ↦ anyCode a
  refine Procedure.branch test ?_ ?_
  · let S := {i // C i}
    have hx (i : S) : ∃ j, b i.1 j = true := i.2
    have hh : Binary (fun i : S ↦ (A i.1).source)
        (fun i ↦ v i.1 (pick (hx i))) :=
      Binary.map (seed (A := fun i : S ↦ A i.1)) (h'.pull Subtype.val)
        fun _ a ↦ (pickCode a hx).congr fun i ↦ (e i.1 _).symm
    exact hh.result fun i ↦ .inl (yes i.1 _ (pick_spec (hx i)))
  exact (missCode (A := fun i : {i // ¬ C i} ↦ A i.1)).result
    fun i ↦ (A i.1).miss_all fun j ↦ no i.1 j (Bool.eq_false_iff.mpr
      (fun he ↦ i.property ⟨j,he⟩))

end GroupOptimization.TrimodularIP.Nearby.Node
