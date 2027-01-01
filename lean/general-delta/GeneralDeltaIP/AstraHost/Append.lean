import GeneralDeltaIP.AstraHost.Origin
import GeneralDeltaIP.AstraHost.Start

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Reindexing and marker programs -/

namespace Code

open findingSeparation_aux_search

variable {Ω : Type*} {E : Env Ω} {n m p : Ω → ℕ}

theorem concatenate {x : ∀ u, Fin (m u) → Value} {y : ∀ u, Fin (n u) → Value}
    (hx : SP E (fun u ↦ .vec (m u) (x u))) (hy : SP E (fun u ↦ .vec (n u) (y u))) :
    SP E (fun u ↦ .vec (m u+n u) (Fin.addCases (x u) (y u))) := by
  refine (hx.appendArray hy).congr fun u ↦ congrArg (Value.vec _) ?_
  ext i
  induction i using Fin.addCases <;> simp

theorem appendIndex {x : ∀ u, Fin (m u) → Fin (p u)} {y : ∀ u, Fin (n u) → Fin (p u)}
    (hx : SP E (fun u ↦ numbers (x u))) (hy : SP E (fun u ↦ numbers (y u))) :
    SP E (fun u ↦ numbers (Fin.addCases (x u) (y u))) := by
  refine (hx.appendArray hy).congr fun u ↦ congrArg (Value.vec _) ?_
  ext i
  induction i using Fin.addCases <;> simp

theorem find {x : ∀ u, Fin (m u) → Fin (p u)} {y : ∀ u, Fin (n u) → Fin (p u)}
    {z : ∀ u, Fin (n u) → Fin (m u)}
    (hx : SP E (fun u ↦ numbers (x u))) (hy : SP E (fun u ↦ numbers (y u)))
    (inj : ∀ u, Function.Injective (x u)) (hz : ∀ u i, x u (z u i) = y u i) :
    SP E (fun u ↦ numbers (z u)) := by
  refine hy.len.vec fun _ l i ↦ ?_
  let P (t : Steps n) (j : Fin (m t.1)) := x t.1 j = y t.1 t.2
  have g (t : Steps n) : ∃ j, P t j := ⟨_,hz _ _⟩
  refine ((hx.len.pull l).selectIndex (R := P) g ?_).congr fun t ↦ ?_
  · intro _ v j
    exact (((hx.pull (v.trans l)).indexAt j).eq (((hy.pull l).indexAt i).pull v)).iff
      fun _ ↦ Fin.val_inj
  have e := inj t.1 ((show x t.1 (Machine.pick (g t)) = y t.1 t.2 from
    Machine.pick_spec (g t)).trans (hz _ _).symm)
  rw [e]

theorem marker {t : Ω → Bool} (hk : SP E (fun u ↦ .idx (n u))) (small : ∀ u, n u ≤ 2)
    (ht : SP E (fun u ↦ .bit (t u))) : SP E (fun u ↦ .mat (overQ (three (t u) (n u)))) := by
  refine cases3 hk small ?_
  intro Ω' F f l j _ he
  have lit (b) : SP F (fun _ ↦ .mat (overQ (three b j))) :=
    Run.fixedVector fun _ ↦ Run.fixedVector fun _ ↦ Run.literalInt F _
  refine ((ht.pull l).holds.ite (lit true) (lit false)).congr fun u ↦ ?_
  rw [he u]
  cases t (f u) <;> rfl

end Code

end GroupOptimization.GeneralDeltaIP.Astra.Host
