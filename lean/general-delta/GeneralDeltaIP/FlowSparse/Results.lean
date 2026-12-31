import GeneralDeltaChallenges.FlowSparse
import GeneralDeltaIP.FlowFixed.Results
import GroupOptimization.Graphic.GridProgram

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Few

open Graphic.Grid

variable {G : Type} {g m b : ℕ} (J : Instance G)

def width := (∑ i, (J.T i).size) + 1

def add (w : Fin m → J.Word) (a : Fin (m*(J.s+1)*width J)) : J.Word :=
  fun i ↦ if h : i.val = (col (row a)).val ∧ (col a).val < (J.T i).size then
    ⟨(col a).val,h.2⟩ else w (row (row a)) i

def diff (y : J.Word) := univ.filter fun i ↦ y i ≠ J.x i

theorem cover {w : Fin m → J.Word} (hw : ∀ y, (diff J y).card ≤ b → ∃ i, w i = y)
    (y : J.Word) (small : (diff J y).card ≤ b+1) : ∃ i, add J w i = y := by
  by_cases le : (diff J y).card ≤ b
  · obtain ⟨i,h⟩ := hw y le
    refine ⟨Graphic.Grid.pack (Graphic.Grid.pack i (Fin.last J.s)) ⟨0,Nat.succ_pos _⟩,?_⟩
    funext j
    simp [add,ne_of_lt j.isLt,h]
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (diff J y).card by omega)
  let z := Function.update y k (J.x k)
  have ss : diff J z ⊆ (diff J y).erase k := by
    intro i hi
    have ne : i ≠ k := by rintro rfl; simp [diff,z] at hi
    exact mem_erase.mpr ⟨ne,by simpa [diff,z,ne] using hi⟩
  obtain ⟨i,h⟩ := hw z ((card_le_card ss).trans (by rw [card_erase_of_mem hk];omega))
  have size : (y k).val < width J := (y k).isLt.trans_le ((single_le_sum
    (f := fun j ↦ (J.T j).size) (fun _ _ ↦ Nat.zero_le _) (mem_univ k)).trans (Nat.le_succ _))
  refine ⟨Graphic.Grid.pack (Graphic.Grid.pack i k.castSucc) ⟨_,size⟩,?_⟩
  funext j
  by_cases eq : j = k
  · subst j; simp [add]
  simp [add,show j.val ≠ k.val from fun h ↦ eq (Fin.ext h),h,z,eq]

theorem addCode {Ω : Type} {s : Ω → ℕ} {D : Ω → Instance G} {E : Env Ω}
    {e : Fin g ≃ G} {w : ∀ i, Fin (s i) → (D i).Word}
    (data : SP E (fun i ↦ (D i).input e))
    (prev : SP E (fun i ↦ .vec (s i) fun j ↦ (D i).keys (w i j))) :
    SP E (fun i ↦ .vec (s i*((D i).s+1)*width (D i)) fun j ↦
      (D i).keys (add (D i) (w i) j)) := by
  have menus := data.fst.snd
  have cap : SP E (fun i ↦ .idx (width (D i))) := by
    refine Run.add (menus.len.sumIdx (x := fun i j ↦ ((D i).T j).size) ?_) (Run.one E)
    exact fun _ l j ↦ ((menus.pull l).get (i := fun i ↦ i.2) j).len
  have rows := menus.len.add (Run.one E)
  have prod := prev.len.mul rows
  refine (prod.mul cap).vec fun _ l j ↦ ?_
  have a := (prod.pull l).gridRow (cap.pull l) j
  have z := (cap.pull l).unpackVertex (prod.pull l) j
  have idx := (prev.len.pull l).gridRow (rows.pull l) a
  have k := (rows.pull l).unpackVertex (prev.len.pull l) a
  have old := (prev.pull l).get (i := fun i ↦ row (row i.2)) idx
  refine old.len.vec fun _ h t ↦ ?_
  have dim := ((menus.pull (h.trans l)).get (i := fun i ↦ i.2) t).len
  have v := z.pull h
  refine (((t.eq (k.pull h)).conj (v.lt dim)).ite v
    ((old.pull h).get (i := fun i ↦ i.2) t)).congr fun i ↦ ?_
  unfold add
  unfold Graphic.Grid.col
  split <;> rfl

end Few

theorem sparse : Sparse := by
  intro b G _ g e Ω src J hs data
  have seed := bitData_iff.mp hs
  have arg := bitData_iff.mp data
  induction b with
  | zero =>
    refine ⟨fun _ ↦ 1,fun i _ ↦ (J i).x,bitData_iff.mpr ?_,?_⟩
    · exact Binary.map seed arg.snd.fst fun _ h ↦ Run.fixedVector fun _ ↦ h
    intro i y hy
    refine ⟨0,?_⟩
    funext j
    by_contra ne
    have := card_pos.mpr (show (univ.filter fun k ↦ y k ≠ (J i).x k).Nonempty from
      ⟨j,mem_filter.mpr ⟨mem_univ _,fun eq ↦ ne eq.symm⟩⟩)
    omega
  | succ b ih =>
    obtain ⟨m,w,c,h⟩ := ih
    refine ⟨_,fun i ↦ Few.add (J i) (w i),bitData_iff.mpr ?_,fun i ↦ Few.cover (J i) (h i)⟩
    exact Binary.map seed (arg.pair (bitData_iff.mp c)) fun _ a ↦
      Few.addCode (D := J) (w := w) (e := e) a.fst a.snd

end GroupOptimization.GeneralDeltaIP.Flow.Tables
