import TrimodularIP.BitCode.Trial

/-!
# All masks with at most K exceptions are searched
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Nearby

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin UnitBox
open scoped Classical



/-- A node of the trial tree. Duplicating an already used row is allowed. -/
structure Node where
  I : Job
  F : Finset (Fin I.m)

namespace Node
variable (A : Node)

def source := Value.pair A.I.src (.mask A.F)

def count := A.I.m + 1

def extend (i : Fin A.count) :=
  univ.filter (fun j : Fin A.I.m ↦ j ∈ A.F ∨ j.val = i.val)

def child (i : Fin A.count) : Node := ⟨A.I,A.extend i⟩

theorem last : A.extend (Fin.last A.I.m) = A.F := by
  ext j
  simp [extend,ne_of_lt j.isLt]

theorem newRow (j : Fin A.I.m) : A.extend j.castSucc = insert j A.F := by
  ext k
  simp [extend,Fin.ext_iff,or_comm]

theorem descend {d : ℕ} {x : Vec ℤ A.I.n} (h : A.I.reaches A.F (d+1) x) :
    ∃ i, A.I.reaches (A.extend i) d x := by
  let S := A.I.changes x
  by_cases he : S \ A.F = ∅
  · refine ⟨Fin.last _,?_⟩
    rw [A.last]
    exact ⟨h.1,by change (S \ A.F).card ≤ _; simp [he]⟩
  obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr he
  refine ⟨j.castSucc,?_⟩
  rw [A.newRow]
  refine ⟨insert_subset (mem_sdiff.mp hj).1 h.1,?_⟩
  have e : S \ insert j A.F = (S \ A.F).erase j := by
    ext
    simp
    tauto
  change (S \ insert j A.F).card ≤ _
  rw [e,card_erase_of_mem hj]
  exact Nat.sub_le_iff_le_add.mpr h.2

def reply (d : ℕ) := A.I.result A.F d

theorem miss_all {d : ℕ} (h : ∀ i, (A.child i).reply d Job.miss) :
    A.reply (d+1) Job.miss := by
  refine .inr ⟨rfl,fun x hx hr ↦ ?_⟩
  obtain ⟨i,hi⟩ := A.descend hr
  rcases h i with ⟨y,hy,_⟩|⟨_,hh⟩
  · simp [Job.miss] at hy
  exact hh x hx hi

end Node

end GroupOptimization.TrimodularIP.Nearby
