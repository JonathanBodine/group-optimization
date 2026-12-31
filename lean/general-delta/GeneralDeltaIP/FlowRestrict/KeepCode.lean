import GeneralDeltaIP.FlowRestrict.Data

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Limit

variable {G : Type} [AddCommGroup G] {g n r D : ℕ} {J : Instance G}

open TrimodularIP.Margin GroupConstrainedIP Certificates

variable {Ω : Type} {E : Env Ω} {e : Fin g ≃ G} {K : Ω → Instance G}
    {C : ∀ i, Rule (K i)} {j : ∀ i, Fin (K i).s}
    {x : ∀ i, Fin ((K i).T (j i)).size}

omit [AddCommGroup G] in
theorem levelCode {n : ℕ} {k : Ω → Fin n} {T : Ω → ℚ}
    (t : SP E (fun i ↦ .rat (T i))) (u : SP E (fun i ↦ .idx (k i).val)) :
    SP E (fun i ↦ .rat (level (T i) (k i))) := by
  have vals : SP E (fun i ↦ .vec n fun j ↦ .rat (level (T i) j)) := by
    refine Run.fixedVector fun j ↦ ?_
    exact (t.divQ (Run.const E (2^j.val)).castQ fun _ ↦ by positivity).congr
      fun _ ↦ by simp [level]
  exact vals.get (i := k) u

omit [AddCommGroup G] in
theorem cutCode (D : ℕ) (pos : ∀ i, 0 < (C i).T)
    (data : SP E (fun i ↦ (K i).input e))
    (h : SP E (fun i ↦ (C i).data e)) (a : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .rat (cut e D (C i) (j i) (pos i))) := by
  have m := boxCode D data h a
  have t := h.snd.snd.snd.snd
  let B := bound g D
  apply levelCode (k := fun i ↦ key e D (C i) (j i) (pos i)) t
  refine (Run.const E (B+1)).selectIndex
    (R := fun i k ↦ ∀ x ∈ box D (C i) (j i), ((K i).weight (j i) x : ℚ) ≤
      2*level (C i).T k → ((K i).weight (j i) x : ℚ) ≤ level (C i).T k)
    (fun i ↦ gap _ _ _ (pos i) (count e D (C i) (j i))) fun _ l k ↦ ?_
  have z := levelCode (k := fun i : Steps (fun _ : Ω ↦ B+1) ↦ i.2) (t.pull l) k
  refine (m.len.pull l).all (R := fun (i : Steps (fun _ : Ω ↦ B+1)) (x : Fin ((K i.1).T (j i.1)).size) ↦ x ∈ box D (C i.1) (j i.1) →
    ((K i.1).weight (j i.1) x : ℚ) ≤ 2*level (C i.1).T i.2 →
      ((K i.1).weight (j i.1) x : ℚ) ≤ level (C i.1).T i.2) fun _ u b ↦ ?_
  have w := weightCode (K := fun i : Steps
      (fun i : Steps (fun _ : Ω ↦ B+1) ↦ ((K i.1).T (j i.1)).size) ↦ K i.1.1)
    (j := fun i ↦ j i.1.1) (x := fun i ↦ i.2) (data.pull (u.trans l)) (a.pull (u.trans l)) b
  have mem := (m.pull (u.trans l)).mem (i := fun i ↦ i.2) b
  exact (mem.imp ((w.leQ ((z.pull u).addQ (z.pull u))).imp (w.leQ (z.pull u)))).iff
    fun _ ↦ by simp [two_mul]

omit [AddCommGroup G] in
theorem keptCode (D : ℕ) (pos : ∀ i, 0 < (C i).T)
    (data : SP E (fun i ↦ (K i).input e))
    (h : SP E (fun i ↦ (C i).data e)) (a : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .mask (kept e D (C i) (j i) (pos i))) := by
  have m := boxCode D data h a
  have z := cutCode D pos data h a
  have old := data.snd.fst.get (i := j) a
  have w := weightCode (x := fun i ↦ (K i).x (j i)) data a old
  have on := h.fst.mem (i := j) a
  refine m.len.mask fun _ l b ↦ ?_
  have v := weightCode (K := fun i : Steps (fun i ↦ ((K i).T (j i)).size) ↦ K i.1)
    (j := fun i ↦ j i.1) (x := fun i ↦ i.2) (data.pull l) (a.pull l) b
  have mem := (m.pull l).mem (i := fun i ↦ i.2) b
  exact ((b.eqFin (old.pull l)).disj ((on.pull l).conj
    (((w.leQ z).pull l).conj (mem.conj (v.leQ (z.pull l)))))).iff fun _ ↦ by simp [kept]

end Limit

end GroupOptimization.GeneralDeltaIP.Flow.Tables
