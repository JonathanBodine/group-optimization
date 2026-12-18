import GroupOptimization.Tape.Window

/-!
# Reading a finite configuration

The two blank boundary cells of the cslib input are handled before
any lookup in the input string, including for the empty string.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open Turing Tape

variable {Ω : Type*} {E : Env Ω} {k q : ℕ} {r : Ω → ℕ}
  {x : Ω → List Bool} {c : ∀ u, State k q (x u)}

theorem inputRead (hx : SP E (fun u ↦ .list .bit (x u)))
    (hi : SP E (fun u ↦ .idx (c u).inputPos.val)) :
    SP E (fun u ↦ .idx (symbol (c u).inputSymbol)) := by
  let C := fun u ↦ (c u).inputPos.val = 0 ∨ (c u).inputPos.val = (x u).length + 1
  have hb := (hi.eq (zero E)).disj (hi.eq (hx.len.add (one E)))
  apply hb.branch (C := C)
  · exact (zero _).congr fun u ↦ by rw [inputSymbol_eq_none_of_boundary u.2]; rfl
  have l := E.on_lift fun u ↦ ¬ C u
  have h (u : {u // ¬ C u}) : 0 < (c u.1).inputPos.val ∧
      (c u.1).inputPos.val - 1 < (x u.1).length := by
    have ht := (c u.1).inputPos.isLt
    have hu := u.2
    unfold C at hu
    omega
  let j := fun u : {u // ¬ C u} ↦
    (⟨(c u.1).inputPos.val - 1, (h u).2⟩ : Fin (x u.1).length)
  have hs := (hx.pull l).listGet (i := j) ((hi.pull l).sub (one _))
  refine (hs.holds.ite (const _ 2) (one _)).congr fun u ↦ ?_
  have hv := (h u).1
  rw [inputSymbolInner ((c u.1).inputPos.val - 1) (by omega) (h u).2]
  simp only [j, List.get_eq_getElem]
  exact (show ∀ b : Bool, (if b = true then Value.idx 2 else .idx 1) = .idx (symbol (some b))
    from by intro b; cases b <;> rfl) _

theorem workRead (hr : SP E (fun u ↦ .idx (r u)))
    (hc : SP E (fun u ↦ view (r u) (c u))) (i : Fin k) :
    SP E (fun u ↦ .idx (symbol ((c u).workTapeSymbols i))) := by
  have ht := hc.snd.fst.get (i := fun _ ↦ i) (const E i.val)
  let j := fun u ↦ (⟨r u, by omega⟩ : Fin (2*r u+1))
  refine (ht.get (i := j) hr).congr fun u ↦ ?_
  simp [j, Cfg.workTapeSymbols]

theorem readKey (hx : SP E (fun u ↦ .list .bit (x u)))
    (hr : SP E (fun u ↦ .idx (r u))) (hc : SP E (fun u ↦ view (r u) (c u)))
    (a : Key k q) :
    SP E (fun u ↦ .bit (decide (key (c u) = a))) := by
  have hq := hc.fst.fst.eq (const E (label a.1))
  have hi := (inputRead (c := c) hx hc.fst.snd).eq (const E (symbol a.2.1))
  have hw := fixedAll (P := fun u i ↦
    symbol ((c u).workTapeSymbols i) = symbol (a.2.2 i))
    fun i ↦ (workRead hr hc i).eq (const E (symbol (a.2.2 i)))
  refine (hq.conj (hi.conj hw)).iff fun u ↦ ?_
  rcases a with ⟨s, i, w⟩
  simp only [key, Prod.mk.injEq, label_injective.eq_iff, symbol_injective.eq_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ funext_iff.symm

end GroupOptimization.GroupSFM.Machine.Run
