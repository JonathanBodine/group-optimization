import GeneralDeltaIP.Paper2.LPStandard
import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Support

/-! # Recovering the signed Farkas and dual certificates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Certifying

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {m n : ℕ}

open Certificates

def payload (a z : Bool) (x d : Fractions n) (y : Value) :=
  if a then (if z then Value.pair (.fractions x) y
    else .pair (.fractions x) (.fractions d)) else y

def report (a z : Bool) (x d : Fractions n) (y : Value) :=
  Value.pair (.pair (.bit a) (.bit z)) (payload a z x d y)

theorem recover {A : Mat ℤ m n} {b : Fractions m} {c : Fractions n} {out : Value}
    (h : LPReply (dual Aᵀ) (rhs n b).val c.val out) :
    ∃ (a z : Bool) (x d : Fractions n) (y : Fractions (n+(m+m))),
      out = report a z x d (.fractions y) ∧
      Standard A b.val c.val (report a z x d (.rats (diff n m y.val))) := by
  rcases h with ⟨y,e,hy,he,lt⟩|⟨x,d,e,hx,hd,lt⟩|⟨x,y,e,hx,hy,he,hv,v⟩
  · refine ⟨false,false,c,c,y,e,Or.inl ⟨_,rfl,?_,?_⟩⟩
    · exact he.symm.trans_le (slack y.val hy)
    · rwa [← dot y.val]
  · obtain ⟨x0,xb⟩ := (feasible x.val).mp hx
    obtain ⟨d0,db⟩ := (ray d.val).mp hd
    exact ⟨true,false,x,d,rhs n b,e,Or.inr (Or.inl ⟨x,d,rfl,x0,xb,d0,db,lt⟩)⟩
  · obtain ⟨x0,xb⟩ := (feasible x.val).mp hx
    exact ⟨true,true,x,x,y,e,Or.inr (Or.inr ⟨x,_,rfl,x0,xb,he.symm.trans_le (slack y.val hy),
      hv.trans (dot _),vertex (v (dual_rank _))⟩)⟩

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}

theorem read {x : ∀ i, Fractions (n i)}
    (h : SP E (fun i ↦ .fractions (x i))) :
    SP E (fun i ↦ .rats (x i).val) := by
  refine h.fst.len.vector fun F l j ↦ ?_
  exact (((h.fst.pull l).entry j).divQ ((h.snd.pull l).entry j) (fun i ↦ by
    simp [Nat.ne_of_gt ((x i.1).pos i.2)])).congr fun i ↦ by simp [Fractions.val]

theorem diff_code {v : ∀ i, Vec ℚ (n i+(m i+m i))}
    (h : SP E (fun i ↦ .rats (v i))) (num : SP E (fun i ↦ .idx (n i)))
    (rows : SP E (fun i ↦ .idx (m i))) :
    SP E (fun i ↦ .rats (diff (n i) (m i) (v i))) := by
  refine rows.vector fun F l j ↦ ?_
  have p := (h.pull l).entry (j := fun i : Steps m ↦ Fin.natAdd (n i.1) (i.2.castAdd (m i.1)))
    ((num.pull l).add j)
  have q := (h.pull l).entry (j := fun i : Steps m ↦ Fin.natAdd (n i.1) (Fin.natAdd (m i.1) i.2))
    ((num.pull l).add ((rows.pull l).add j))
  exact p.subQ q

end GroupOptimization.GeneralDeltaIP.Paper.S2.Certifying
