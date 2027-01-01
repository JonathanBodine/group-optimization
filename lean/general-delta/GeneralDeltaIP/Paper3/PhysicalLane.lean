import GeneralDeltaIP.Paper3.PhysicalCross
import GeneralDeltaIP.Paper3.PhysicalPaint

/-! # Translating the two families of lanes to grid membership masks -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open WallGraph Grid Interior Replication Relations Function Diamond
open scoped Classical

namespace Lane

def flipCoord {n : ℕ} (r : Bool) (x y s t : Fin (2*n+1)) : Prop :=
  if r then Paint.coord y x s t else Paint.coord x y s t

def ribbon {n m : ℕ} {z : Bits (Tile n)} {u : Bits (Place n)} (H : Lines z u m)
    (V : Lines (rotate z) (rotate u) m) (r : Bool) (a b : Fin (m+1)) (s t : Fin (2*n+1)) : Prop :=
  ∃ x : Fin (2*n+1), H.Segment V a b x.val ∧ flipCoord r x (ht H a x) s t

section Spec

variable {n m : ℕ} {z : Bits (Tile n)} {u : Bits (Place n)} {E : Type}
  {l h : E → Vertex (2*n)} {S : Set E} (F : Placement z u l h S)
  (H : Lines z u m) (V : Lines (rotate z) (rotate u) m)

theorem ribbon_iff (r : Bool)
    (eq : ∀ x y, F.f x y = if r then site n y x else site n x y)
    (a b : Fin (m+1)) (s t : Fin (2*n+1)) :
    ribbon H V r a b s t ↔ (s,t) ∈ F.lane H V a b := by
  have same (x : Fin (2*n+1)) :
      flipCoord r x (ht H a x) s t ↔ F.f x.val (H.h a x.val) = (s,t) := by
    have e := (H.path a).even x.val (Nat.le_of_lt_succ x.isLt)
    rw [eq]
    unfold flipCoord
    split <;> rw [Paint.coord_iff] <;>
      exact and_iff_right (by unfold ht; simp only; omega)
  constructor
  · rintro ⟨x,hx,ok⟩
    exact ⟨x.val,hx,(same x).mp ok⟩
  rintro ⟨x,hx,ok⟩
  let i : Fin (2*n+1) := ⟨x,Nat.lt_succ_of_le hx.1⟩
  exact ⟨i,hx,(same i).mpr ok⟩

end Spec

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {z : ∀ i, Bits (Tile (n i))}
  {u : ∀ i, Bits (Place (n i))}
  {H : ∀ i, Lines (z i) (u i) (m i)}
  {V : ∀ i, Lines (rotate (z i)) (rotate (u i)) (m i)}
  {a b : ∀ i, Fin (m i+1)} {x y : ∀ i, Fin (2*n i+1)}
variable {s t : ∀ i, Fin (2*n i+1)}

theorem flipCode (r : Bool) (d : SP E fun i ↦ .idx (2*n i+1))
    (cx : SP E fun i ↦ .idx (x i).val) (cy : SP E fun i ↦ .idx (y i).val)
    (cs : SP E fun i ↦ .idx (s i).val) (ct : SP E fun i ↦ .idx (t i).val) :
    SP E fun i ↦ .bit (decide (flipCoord r (x i) (y i) (s i) (t i))) := by
  cases r
  · exact (Paint.coordCode d cx cy cs ct).iff fun _ ↦ Iff.rfl
  exact (Paint.coordCode d cy cx cs ct).iff fun _ ↦ Iff.rfl

theorem ribbonCode (r : Bool) (ch : SP E fun i ↦ lines (H i)) (cv : SP E fun i ↦ lines (V i))
    (ca : SP E fun i ↦ .idx (a i).val) (cb : SP E fun i ↦ .idx (b i).val)
    (cs : SP E fun i ↦ .idx (s i).val) (ct : SP E fun i ↦ .idx (t i).val) :
    SP E fun i ↦ .bit (decide (ribbon (H i) (V i) r (a i) (b i) (s i) (t i))) := by
  have d := (ch.get (i := a) ca).len
  refine (d.any (R := fun i x ↦ (H i).Segment (V i) (a i) (b i) x.val ∧
    flipCoord r x (ht (H i) (a i) x) (s i) (t i)) ?_).iff fun _ ↦ Iff.rfl
  intro D l j
  have first := segmentCode (ch.pull l) (cv.pull l) (ca.pull l) (cb.pull l) j
  have y := heightCode (ch.pull l) (ca.pull l) j
  exact first.conj (flipCode r (d.pull l) j y (cs.pull l) (ct.pull l))

end Lane

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
