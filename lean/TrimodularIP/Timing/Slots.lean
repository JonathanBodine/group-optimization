import TrimodularIP.Timing.ShiftCode
import GroupOptimization.Graphic.GridProgram

/-!
A canonical ordering of private columns for Step 3 of Proposition 2.3.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short.Translation

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical



open Graphic.Grid Finset

variable {m : ℕ} (k : Fin m → ℕ) (s : ℕ)

/-- A selected slot denotes one private column. -/
def slots : Finset (Fin (m*s)) :=
  univ.filter fun a ↦ (col a).val + 1 < k (Graphic.Grid.row a)

def entry (j : Fin (slots k s).card) :=
  (slots k s).orderEmbOfFin rfl j

def parent (j : Fin (slots k s).card) := Graphic.Grid.row (entry k s j)

theorem entry_mem (j : Fin (slots k s).card) :
    (col (entry k s j)).val < k (parent k s j) - 1 := by
  have ha := (slots k s).orderEmbOfFin_mem (h := rfl) j
  have hh : (col (entry k s j)).val + 1 < k (parent k s j) := (mem_filter.mp ha).2
  omega

theorem entry_surj {a : Fin (m*s)} (h : a ∈ slots k s) :
    ∃ j, entry k s j = a := by
  have he : a ∈ Set.range ((slots k s).orderEmbOfFin rfl) := by
    simpa only [range_orderEmbOfFin] using (show a ∈ (↑(slots k s) : Set (Fin (m*s))) from h)
  exact he

theorem column_count (hk : ∀ i, k i ≤ s) : Private (parent k s) k := by
  intro i
  have mem (j) : j ∈ group (parent k s) i ↔ parent k s j = i := by simp [group]
  have hh (j) (hj : j ∈ group (parent k s) i) : (col (entry k s j)).val < k i - 1 := by
    have := entry_mem k s j
    rwa [(mem j).mp hj] at this
  rw [← Fintype.card_fin (k i - 1),← card_univ]
  refine card_bij (fun j hj ↦ (⟨_,hh j hj⟩ : Fin (k i - 1))) (fun _ _ ↦ mem_univ _) ?_ ?_
  · intro a ha b hb he
    have hc : col (entry k s a) = col (entry k s b) := Fin.ext (congrArg (@Fin.val (k i - 1)) he)
    have hr : Graphic.Grid.row (entry k s a) = Graphic.Grid.row (entry k s b) :=
      ((mem a).mp ha).trans ((mem b).mp hb).symm
    apply ((slots k s).orderEmbOfFin rfl).injective
    change entry k s a = entry k s b
    simpa using congrArg₂ Graphic.Grid.pack hr hc
  intro j _
  let t : Fin s := ⟨j.val,lt_of_lt_of_le j.isLt ((Nat.sub_le ..).trans (hk i))⟩
  have ha : pack i t ∈ slots k s := by
    simp only [slots,mem_filter,mem_univ,row_pack,col_pack,true_and,t]
    omega
  obtain ⟨a,he⟩ := entry_surj k s ha
  have hi : parent k s a = i := by rw [parent,he,row_pack]
  refine ⟨a,(mem a).mpr hi,Fin.ext ?_⟩
  change (col (entry k s a)).val = j.val
  rw [he,col_pack]

theorem slots_bound : (slots k s).card ≤ m*s := by
  simpa using card_le_univ (slots k s)

section
variable {Ω : Type*} {E : Env Ω} {m s : Ω → ℕ} {k : ∀ i, Vec ℕ (m i)}

theorem slotsCode (hk : SP E (fun i ↦ .indices (k i))) (hs : SP E (fun i ↦ .idx (s i))) :
    SP E (fun i ↦ .mask (slots (k i) (s i))) := by
  refine (hk.len.mul hs).vec fun D l hj ↦ ?_
  have hr := (hk.len.pull l).gridRow (hs.pull l) hj
  have hc := (hs.pull l).unpackVertex (hk.len.pull l) hj
  have hv := (hk.pull l).get (i := fun j ↦ Graphic.Grid.row j.2) hr
  exact ((hc.add (Run.one D)).lt hv).iff fun j ↦ by simp [slots,Graphic.Grid.col]

theorem parentCode (hk : SP E (fun i ↦ .indices (k i))) (hs : SP E (fun i ↦ .idx (s i))) :
    SP E (fun i ↦ .indices (fun j ↦ (parent (k i) (s i) j).val)) := by
  have h := (slotsCode hk hs).orderedIndices (r := fun i ↦ (slots (k i) (s i)).card) fun _ ↦ rfl
  refine h.len.vec fun _ l hj ↦ ?_
  exact (hk.len.pull l).gridRow (hs.pull l) ((h.pull l).get (i := fun j ↦ j.2) hj)

end

end GroupOptimization.TrimodularIP.Short.Translation
