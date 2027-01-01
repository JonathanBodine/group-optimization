import GeneralDeltaIP.Paper6.OrderBound

/-! # Counting only crossings with both endpoints in the current cell -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Orders

open Finset Flow.Orders GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open scoped Classical


variable {n : ℕ} {d : Space n} {A B X Y : Finset (Fin n)} {k l r t C : ℕ}
    {T : Trace d} {a : ℚ}

def within (T : Trace d) (A X : Finset (Fin n)) :=
  ∑ i ∈ range T.last, if T.x i ∈ A ∧ T.x (i+1) ∈ A then T.jump X i else 0

theorem inside_le : within T A X ≤ T.changes X := by
  exact sum_le_sum fun i _ ↦ by split <;> omega

theorem left_le : within T A (X ∪ (A \ B)) ≤ within T (A ∩ B) X + T.changes B := by
  unfold within Trace.changes
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  simp only [Trace.jump,mem_union,mem_sdiff,mem_inter]
  grind

theorem right_le (sub : X ⊆ A \ B) :
    within T A X ≤ within T (A \ B) X + T.changes B := by
  unfold within Trace.changes
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  have f : T.x i ∈ X → T.x i ∈ A \ B := fun h ↦ sub h
  have g : T.x (i+1) ∈ X → T.x (i+1) ∈ A \ B := fun h ↦ sub h
  simp only [Trace.jump,mem_sdiff] at *
  grind

def Local (T : Trace d) (C r : ℕ) (A X : Finset (Fin n)) :=
  X ⊆ A ∧ within T A X ≤ budget C r

def Seek (T : Trace d) (C r : ℕ) (A : Finset (Fin n)) :=
  Form d (splits C-r) A → T.changes A ≤ (splits C-r)*cost C →
    Chain d (nesting C+r) (Local T C r A) A ∅

theorem Seek.up (h : Seek T C r A) : Seek T C (r+1) A := by
  intro f c
  have le : splits C-(r+1) ≤ splits C-r := by omega
  refine (h (f.up le) (c.trans (Nat.mul_le_mul_right _ le))).raise (by omega) ?_
  exact fun _ z ↦ ⟨z.1,z.2.trans (by rw [step]; omega)⟩

theorem Seek.single (u) (nearby : A ⊆ near d u) : Seek T C r A := by
  intro f _
  apply Chain.one (f.up (by unfold nesting; omega)) Form.none _ (empty_subset _) u
    (sdiff_subset.trans nearby)
  exact ⟨Subset.rfl,by
    have zero : within T A A = 0 := sum_eq_zero fun i _ ↦ by
      simp only [Trace.jump]
      grind
    omega⟩

theorem keep_left (form : Form d k (A \ B)) (cut : T.changes B ≤ cost C)
    (h : Chain d k (Local T C r (A ∩ B)) X Y) :
    Chain d (k+1) (Local T C (r+1) A) (X ∪ (A \ B)) (Y ∪ (A \ B)) := by
  induction h with
  | refl => exact .refl
  | @tail U V _ e ih =>
    obtain ⟨f,g,⟨sub,c⟩,lt,u,nearby⟩ := e
    refine Relation.ReflTransGen.tail ih ⟨f.union form,g.union form,⟨?_,?_⟩,⟨?_,?_⟩,u,?_⟩
    · exact union_subset (sub.trans inter_subset_left) sdiff_subset
    · rw [step]
      exact left_le.trans (Nat.add_le_add c cut)
    · exact union_subset_union lt.1 Subset.rfl
    · intro bad
      exact lt.2 fun v hv ↦ (mem_union.mp (bad (mem_union_left _ hv))).resolve_right
        (fun hz ↦ (mem_sdiff.mp hz).2 (mem_inter.mp (sub hv)).2)
    intro v hv
    simp only [mem_sdiff,mem_union] at hv
    exact nearby (mem_sdiff.mpr (by tauto))

theorem Seek.split (bound : r < splits C) (disk : Form d 0 B) (cut : T.changes B ≤ cost C)
    (left : Seek T C r (A ∩ B)) (right : Seek T C r (A \ B)) : Seek T C (r+1) A := by
  intro form c
  have e : splits C-(r+1)+1 = splits C-r := by omega
  have f := form.inter (disk.up (Nat.zero_le _))
  have g := form.diff (disk.up (Nat.zero_le _))
  rw [e] at f g
  have pay : (splits C-(r+1))*cost C + cost C = (splits C-r)*cost C := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,e]
  obtain ⟨a,b⟩ := T.changes_cut A B
  have l := left f (a.trans ((Nat.add_le_add c cut).trans_eq pay))
  have v := right g (b.trans ((Nat.add_le_add c cut).trans_eq pay))
  have u := keep_left (g.up (by unfold nesting; omega)) cut l
  rw [show A ∩ B ∪ A \ B = A by ext; simp,empty_union] at u
  refine Chain.join u (v.raise (by omega) ?_)
  intro X h
  refine ⟨h.1.trans sdiff_subset,?_⟩
  rw [step]
  exact (right_le h.1).trans (Nat.add_le_add h.2 cut)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Orders
