import GeneralDeltaIP.Paper3.PhysicalData

/-! # Computing the segments between successive crossings -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open WallGraph Grid Interior Replication Relations Function Diamond
open scoped Classical

namespace Lane

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {z : ∀ i, Bits (Tile (n i))}
  {u : ∀ i, Bits (Place (n i))}
  {H : ∀ i, Lines (z i) (u i) (m i)}
  {V : ∀ i, Lines (rotate (z i)) (rotate (u i)) (m i)}
  {a b : ∀ i, Fin (m i+1)} {x y : ∀ i, Fin (2*n i+1)}

def ht {n m : ℕ} {z : Bits (Tile n)} {u : Bits (Place n)} (H : Lines z u m)
    (a : Fin (m+1)) (x : Fin (2*n+1)) : Fin (2*n+1) :=
  ⟨H.h a x.val,Nat.lt_succ_of_le ((H.path a).valid _ (Nat.le_of_lt_succ x.isLt))⟩

theorem heightCode (ch : SP E fun i ↦ lines (H i)) (ca : SP E fun i ↦ .idx (a i).val)
    (cx : SP E fun i ↦ .idx (x i).val) :
    SP E fun i ↦ .idx (ht (H i) (a i) (x i)).val :=
  (ch.get (i := a) ca).get (i := x) cx

theorem beforeCode (ch : SP E fun i ↦ lines (H i)) (cv : SP E fun i ↦ lines (V i))
    (ca : SP E fun i ↦ .idx (a i).val) (cb : SP E fun i ↦ .idx (b i).val)
    (cx : SP E fun i ↦ .idx (x i).val) :
    SP E fun i ↦ .bit (decide ((H i).start (V i) (a i) (b i) ≤ (x i).val)) := by
  have len := (ch.get (i := a) ca).len
  let fit := fun i (y : Fin (2*n i+1)) ↦ y.val ≤ (x i).val ∧
    (V i).h (b i) ((H i).h (a i) y.val) = y.val
  have test : SP E (fun i ↦ .bit (decide (∃ y, fit i y))) := by
    refine len.any (R := fit) fun D l j ↦ ?_
    have first := heightCode (ch.pull l) (ca.pull l) j
    have second := heightCode (cv.pull l) (cb.pull l) first
    exact ((j.le (cx.pull l)).conj (second.eq j)).iff fun _ ↦ Iff.rfl
  refine test.iff fun i ↦ ⟨?_,?_⟩
  · rintro ⟨y,le,eq⟩
    apply le_trans _ le
    exact Nat.find_min' _ ⟨Nat.le_of_lt_succ y.isLt,eq⟩
  intro le
  obtain ⟨bound,eq⟩ := (H i).spec (V i) (a i) (b i)
  exact ⟨⟨_,Nat.lt_succ_of_le bound⟩,le,eq⟩

theorem segmentCode (ch : SP E fun i ↦ lines (H i)) (cv : SP E fun i ↦ lines (V i))
    (ca : SP E fun i ↦ .idx (a i).val) (cb : SP E fun i ↦ .idx (b i).val)
    (cx : SP E fun i ↦ .idx (x i).val) :
    SP E fun i ↦ .bit (decide ((H i).Segment (V i) (a i) (b i) (x i).val)) := by
  have early := beforeCode ch cv ca cb cx
  have endpt := cv.len.all (R := fun i j ↦ (b i).val < j.val →
      ¬ (H i).start (V i) (a i) j ≤ (x i).val) fun D l k ↦
    ((cb.pull l).lt k).imp (beforeCode (ch.pull l) (cv.pull l) (ca.pull l) k (cx.pull l)).neg
  refine (early.conj endpt).iff fun i ↦ ?_
  simp only [Lines.Segment,Nat.le_of_lt_succ (x i).isLt,true_and,not_le,gt_iff_lt,Fin.lt_def]

end Lane

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
