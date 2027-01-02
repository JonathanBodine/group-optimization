import TrimodularIP.Compression.Storage

/-!
# Running a verified finite bit program in Paper II's machine
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.PriceReduction

open OAI.Optimization.LinearProgramming OracleSpec GroupSFM GroupSFM.Machine
open scoped Classical



variable {Ω : Type} {E : Env Ω} {t : Ω → ℕ} {x : Ω → Word} {o : Ω → Word → Word}

def live (p : BitProgram) (o : Ω → Word → Word) (x : Ω → Word) (i : Ω) (j : ℕ) :=
  view p (orbit p (o i) (p.initial (x i)) j)

theorem stored (p : BitProgram) (ht : Time E.N t)
    (hx : Time E.N (fun i ↦ (x i).length)) (ho : ∀ i w, (o i w).length ≤ 2) :
    Storage E t (live p o x) (fun _ _ _ ↦ True) := by
  have b := (hx.add (.const 1)).add ht
  have w := (b.add b).add (.const 1)
  have a := Small.const (N := E.N) (P := fun _ _ ↦ True) p.stackCount
  have f : Time E.N (fun i ↦ footprint p ((x i).length + 1 + t i)) :=
    ((Small.const (Fintype.card (Option (Fin p.states)))).add ((((a.mul w).add a).add (.const 1)).add w |>.add
      (.const 1))).add (.const 1)
  constructor
  · apply (f.pull Sigma.fst).mono
    intro u
    refine bounded ?_
    have h := fits_start (x u.1) (ho u.1) p u.2.val
    have le : (x u.1).length+1+u.2.val ≤ (x u.1).length+1+t u.1 :=
      Nat.add_le_add le_rfl u.2.isLt.le
    exact ⟨h.1.trans le,fun s ↦ (h.2 s).trans le⟩
  exact (Small.const 0).mono fun i ↦ (width_zero _).le

/-- A stateless word oracle that can be computed from the original input.
No additional external oracle is queried. -/
def Service (E : Env Ω) (o : Ω → Word → Word) :=
  ∀ {A : Type} {D : Env A} {g : A → Ω}, Lift D E g →
    ∀ w : A → Word, SP D (fun i ↦ bits (w i)) →
      SP D (fun i ↦ bits (o (g i) (w i)))

theorem simulate {y : Ω → Word} {p : BitProgram} (ht : SP E (fun i ↦ .idx (t i)))
    (hx : SP E (fun i ↦ bits (x i)))
    (ho : ∀ i w, (o i w).length ≤ 2) (hs : Service E o)
    (hr : ∀ i, p.ComputesWithin (fun _ ↦ o i) (x i) (t i) (fun _ z ↦ z = y i)) :
    SP E (fun i ↦ bits (y i)) := by
  have hh : SP E (fun i ↦ live p o x i (t i)) := by
    refine ht.fold (initialCode p hx) (stored p ht.idx_time hx.len.idx_time ho) ?_
    intro D l _ h
    exact advanceCode h (hs l)
  refine (reverseCode hh.snd.snd).congr fun i ↦ ?_
  obtain ⟨_,_,h,hk,hp,hy⟩ := hr i
  rw [padded h hp hk,hy]

end GroupOptimization.TrimodularIP.PriceReduction
