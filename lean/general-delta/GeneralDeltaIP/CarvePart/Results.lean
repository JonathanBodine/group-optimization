import GeneralDeltaChallenges.CarvePart
import GeneralDeltaIP.CarvePaint.Results

/-! # Restrict the binary parity equation to one class of faces -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Carve

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces

variable {E V F I J : Type} {m n k h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin m → V} {q : Fin m → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {u : ZMod 2}

theorem off (col : Color c d H q e t) {i : E} (hi : i ∈ H) (he : i ∉ Set.range e) :
    t (c i) = t (d i) := by
  by_contra bad
  exact he ((col.cross i hi).mp bad)

theorem away (col : Color c d H q e t) (u : ZMod 2) :
    Disjoint (side c d H t u) (Set.range e) := by
  refine Set.disjoint_left.mpr fun i hi he ↦ ?_
  exact (col.cross i hi.1).mpr he (hi.2.1.trans hi.2.2.symm)

theorem cover_word [Fintype E] (row : Loop a b H y e) (col : Color c d H q e t)
    (u : ZMod 2) (w z : Bits E) (inK : ∀ i ∈ side c d H t u, w i = z i)
    (zero : ∀ i ∈ H, i ∉ Set.range e → i ∉ side c d H t u → w i = 0)
    (x : Bits V) :
    Surface.word a b H x ⬝ᵥ w = Surface.word a b (side c d H t u) x ⬝ᵥ z +
      rim y x (w ∘ e) := by
  rw [← labelSum row, dotProduct, dotProduct, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  change H.indicator (Clique.cuts a b x) i * _ =
    (side c d H t u).indicator (Clique.cuts a b x) i * _ +
      (Set.range e).indicator (Clique.cuts a b x) i * _
  by_cases he : i ∈ Set.range e
  · have no := Set.disjoint_right.mp (away col u) he
    simp [he,no,row.sub he]
  by_cases hs : i ∈ side c d H t u
  · simp [he,hs,hs.1,inK i hs]
  by_cases hi : i ∈ H
  · simp [he,hs,zero i hi he hs]
  simp [he,hs,hi]

theorem front (row : Loop a b H y e) (col : Color c d H q e t)
    (u : ZMod 2) (f : Bits F) :
    Clique.cuts c d (flag t u f) ∘ e = f ∘ lip c d t e u := by
  funext i
  have ne := (col.cross _ (row.sub (Set.mem_range_self i))).mpr (Set.mem_range_self i)
  change flag t u f (c (e i)) + flag t u f (d (e i)) = f (lip c d t e u i)
  by_cases h : t (c (e i)) = u
  · simp [flag,lip,h,show t (d (e i)) ≠ u from ne.symm.trans_eq h]
  have hr := (by decide : ∀ x y u : ZMod 2, x ≠ y → x ≠ u → y = u) _ _ _ ne h
  simp [flag,lip,h,hr]

theorem part : Part := by
  intro E V F _ m n a b H p c d q y e t wit row col u f x
  let w := Clique.cuts c d (flag t u f)
  have eq : Faces.cycle a b H p w (flag t u f ∘ q) :=
    (wit.law _ _).mpr ⟨_,fun _ _ ↦ rfl,rfl⟩
  have hit (i) (hi : i ∈ side c d H t u) : w i = Clique.cuts c d f i := by
    change flag t u f (c i) + flag t u f (d i) = f (c i) + f (d i)
    simp [flag,hi.2.1,hi.2.2]
  have rest (i) (hi : i ∈ H) (he : i ∉ Set.range e) (hs : i ∉ side c d H t u) : w i = 0 := by
    have same := off col hi he
    have h : t (c i) ≠ u := fun h ↦ hs ⟨hi,h,same.symm.trans h⟩
    change flag t u f (c i) + flag t u f (d i) = 0
    simp [flag,← same,h]
  have h := eq x
  rw [cover_word row col u w _ hit rest,show w ∘ e = _ from front row col u f,
    add_assoc,add_comm (rim y _ _)] at h
  exact h

end GroupOptimization.GeneralDeltaIP.Carve
