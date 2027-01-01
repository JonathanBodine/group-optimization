import GeneralDeltaIP.Paper6.Slices

/-! # Strongly polynomial computation of the summand input -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Slice

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

def flags {n : ℕ} (S : Set (Fin n)) : Value := .vec n fun j ↦ .bit (decide (j ∈ S))

variable {Ω : Type*} {E : Env Ω} {n r : Ω → ℕ} {S : ∀ i, Set (Fin (n i))}

theorem endsCode {v : ∀ i, Vec (Option ℤ) (n i)}
    (u : SP E (fun i ↦ flags (S i))) (w : SP E (fun i ↦ .ends (v i))) :
    SP E (fun i ↦ .ends (limits (S i) (v i))) := by
  unfold flags at u
  unfold Value.ends at w ⊢
  refine u.len.vec fun F l j ↦ ?_
  have f := (u.pull l).get (i := fun i ↦ i.2) j
  have x := (w.pull l).get (i := fun i ↦ i.2) j
  refine (f.ite x ((Run.yes F).both (Run.zeroQ F))).congr fun i ↦ ?_
  by_cases hi : i.2 ∈ S i.1 <;> simp [limits,hi,Value.endpoint]

theorem fractionsCode {v : ∀ i, Fractions (n i)}
    (u : SP E (fun i ↦ flags (S i))) (w : SP E (fun i ↦ .fractions (v i))) :
    SP E (fun i ↦ .fractions (offset (S i) (v i))) := by
  unfold flags at u
  refine Run.both (u.len.vector fun F l j ↦ ?_) w.snd
  have f := (u.pull l).get (i := fun i ↦ i.2) j
  refine (f.ite ((w.fst.pull l).entry j) (Run.zeroQ F)).congr fun i ↦ ?_
  by_cases hi : i.2 ∈ S i.1 <;> simp [offset,hi]

theorem basisCode {A : ∀ i, Mat ℤ (n i) (r i)}
    (u : SP E (fun i ↦ flags (S i))) (a : SP E (fun i ↦ .mat (overQ (A i))))
    (size : SP E (fun i ↦ .idx (r i))) :
    SP E (fun i ↦ .integerMatrix (basis (masked (S i) (A i)))) := by
  unfold flags at u
  have b : SP E (fun i ↦ .mat (overQ (masked (S i) (A i)))) := by
    refine u.len.vec fun _ l j ↦ (size.pull l).vector fun F t k ↦ ?_
    have f := (u.pull l).get (i := fun i ↦ i.2) j
    refine ((f.pull t).ite ((((a.pull l).line j).pull t).entry k) (Run.zeroQ F)).congr
      fun i ↦ ?_
    by_cases hi : i.1.2 ∈ S i.1.1 <;> simp [masked,overQ,hi]
  have m : SP E (fun i ↦ .mat (overQ (masked (S i) (A i))ᵀ)) := b.transposed size
  exact (m.pickRows (m.greedyOrder m.len.empty fun _ ↦ rfl)).transposed a.len

theorem partsCode {D g : ℕ} {I : Ω → S1.Box} (v : ∀ i, LocalCap (I i) D g)
    (u : SP E (fun i ↦ (I i).input)) : SP E (fun i ↦ (parts (v i)).input) := by
  have p := u.snd.snd
  have x := p.snd.snd
  have a : SP E (fun i ↦ .mat (overQ (I i).A)) := p.fst
  have r : SP E (fun i ↦ .idx (I i).r) :=
    (a.greedyOrder a.len.empty (fun i ↦ (raw (v i)).1)).len
  have h := matrixCode v p.fst
  refine u.fst.both (u.snd.fst.both (x.snd.snd.both (a.len.vec fun F l j ↦ ?_)))
  have f : SP F (fun i ↦ flags (cell (H (v i.1)) i.2)) :=
    (a.len.pull l).vec fun _ t k ↦ cellCode (a := fun i ↦ i.1.2) (b := fun i ↦ i.2)
      (h.pull (t.trans l)) (j.pull t) k
  exact (basisCode f (a.pull l) (r.pull l)).both ((fractionsCode f (p.snd.fst.pull l)).both
    ((endsCode f (x.fst.pull l)).both (endsCode f (x.snd.fst.pull l))))

end GroupOptimization.GeneralDeltaIP.Paper.S6.Slice
