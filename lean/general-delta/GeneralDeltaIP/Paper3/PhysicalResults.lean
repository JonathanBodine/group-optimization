import GeneralDeltaIP.Paper3.PhysicalLane

/-! # The embedded model for the selected checkerboard -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open WallGraph Grid Interior Replication Relations Function Diamond
open scoped Classical

open Subdivision

def square {n : ℕ} (z : Bits (Grid.Edge (2*n))) (u : Bits (Place n)) :
    Placement (z ∘ labels) u left right {e | difference (2*n) (Paint.lift u) e = z e} := by
  let p := Paint.lift u
  have lift := Paint.value u
  let S := {e | difference (2*n) p e = z e}
  have selected (e : Tile n) (ok : fitted (z ∘ labels) u e) : labels e ∈ S := by
    have c := lift (Diamond.corner e) (by
      simp [Diamond.corner,edgeCoord]; split_ifs <;> omega)
    have s := lift (middle e) (by simp [middle,midCoord]; omega)
    have eq : p (point (Diamond.corner e)) + p (point (middle e)) = z (labels e) := by
      unfold p
      rw [c,s]
      exact (fitted_iff _ _ _).mp ok
    change difference (2*n) p (labels e) = z (labels e)
    rw [show difference (2*n) p (labels e) = p (left (labels e)) + p (right (labels e)) from
      GridBasis.value _ _]
    rcases link_spec e with ⟨l,r⟩|⟨l,r⟩
    · rwa [l,r]
    rwa [l,r,add_comm]
  exact ⟨site n,site_separate,fun e ok ↦ ⟨labels e,selected e ok,link_spec e⟩⟩

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {z : ∀ i, Bits (Grid.Edge (2*n i))}
    {u : ∀ i, Bits (Place (n i))}
    {H : ∀ i, Lines (z i ∘ labels) (u i) (m i)}
    {V : ∀ i, Lines (rotate (z i ∘ labels)) (rotate (u i)) (m i)}
    {a b : ∀ i, Fin (m i+1)} {s t : ∀ i, Fin (2*n i+1)}

theorem siteCode (ch : SP E fun i ↦ lines (H i)) (cv : SP E fun i ↦ lines (V i))
    (ca : SP E fun i ↦ .idx (a i).val) (cb : SP E fun i ↦ .idx (b i).val)
    (cs : SP E fun i ↦ .idx (s i).val) (ct : SP E fun i ↦ .idx (t i).val) :
    SP E fun i ↦ .bit (decide ((s i,t i) ∈
      (square (z i) (u i)).bags (H i) (V i) (a i,b i))) := by
  have h := Lane.ribbonCode false ch cv cb ca cs ct
  have v := Lane.ribbonCode true (H := V) (V := H) cv ch ca cb cs ct
  refine (h.disj v).iff fun i ↦ ?_
  let F := square (z i) (u i)
  exact or_congr (Lane.ribbon_iff F (H i) (V i) false (fun _ _ ↦ rfl) ..)
    (Lane.ribbon_iff F.transpose (V i) (H i) true (fun _ _ ↦ rfl) ..)

theorem regionCode (ch : SP E fun i ↦ lines (H i)) (cv : SP E fun i ↦ lines (V i))
    (cu : SP E fun i ↦ plane (u i)) :
    SP E fun i ↦ regions ((square (z i) (u i)).bags (H i) (V i)) := by
  refine ch.len.vec fun _ l a ↦ (ch.len.pull l).vec fun _ r b ↦ ?_
  refine (cu.len.pull (r.trans l)).vec fun _ k s ↦
    (cu.len.pull (k.trans (r.trans l))).mask fun _ j t ↦ ?_
  have path := j.trans (k.trans (r.trans l))
  have h := siteCode (ch.pull path) (cv.pull path) (a.pull (j.trans (k.trans r)))
    (b.pull (j.trans k)) (s.pull j) t
  exact h.iff fun _ ↦ by simp

theorem physicalCode (ch : SP E fun i ↦ lines (H i)) (cv : SP E fun i ↦ lines (V i))
    (cu : SP E fun i ↦ plane (u i)) :
    ∃ (p : ∀ i, Bits (Vertex (2*n i))) (R : ∀ i, Vertex (m i) → Set (Vertex (2*n i))),
      SP E (fun i ↦ plane (p i)) ∧ SP E (fun i ↦ regions (R i)) ∧
      ∀ i, Model left right {e | difference (2*n i) (p i) e = z i e}
        (left : Edge (m i) → Vertex (m i)) right (R i) :=
  ⟨_,_,Paint.liftCode cu,regionCode ch cv cu,fun i ↦ (square (z i) (u i)).model (H i) (V i)⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
