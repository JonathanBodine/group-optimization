import GroupOptimization.Minimization.Vectors
import GroupOptimization.Minimization.BasisBounds

/-!
# Arithmetic programs for changing one column of a basis

Every inverse entry is updated by a row operation at a certified nonzero pivot.
-/

namespace GroupOptimization.GroupSFM.Machine

open Schrijver RationalTape

namespace Value

variable {r c : ℕ}

def column (s : Option (Fin c)) : Value :=
  pair (.bit s.isSome) (.idx (s.elim 0 Fin.val))

def frame (b : Frame r c) : Value :=
  pair (vec r fun i ↦ column (b.slot i)) (.pair (.mat b.inv) (.rats b.coef))

theorem frame_words (b : Frame r c) :
    (frame b).words ≤ (r * (c + 3) + r + 1) +
      (r * (r + r + 1) + r + 1 + (r + r + 1) + 1) + 1 := by
  have hslot (i : Fin r) : (column (b.slot i)).words ≤ c + 3 := by
    cases b.slot i <;> simp [column, words]
    omega
  unfold frame
  rw [words, words, words, mat_words, rats_words]
  gcongr
  calc
    _ ≤ ∑ _i : Fin r, (c + 3) := Finset.sum_le_sum fun i _ ↦ hslot i
    _ = _ := by simp

theorem frame_width {B : ℕ} {b : Frame r c} (h : ∀ i j, ratSize (b.inv i j) ≤ B)
    (k : ∀ i, ratSize (b.coef i) ≤ B) : (frame b).width ≤ B := by
  unfold frame
  rw [width, width, width]
  exact max_le (Finset.sup_le fun _ _ ↦ Nat.zero_le _) (max_le (mat_width h) (rats_width k))

end Value

variable {Ω : Type*} {E : Env Ω} {r c : Ω → ℕ} {b : ∀ u, Frame (r u) (c u)}
variable {x : ∀ u, Fin (r u) → ℚ} {p : ∀ u, Fin (r u)} {j : ∀ u, Fin (c u)} {t g : Ω → ℚ}

namespace Run

theorem origin (hr : SP E (fun u ↦ .idx (r u))) :
    SP E (fun u ↦ .frame (Frame.origin (r u) (c u))) := by
  have h1 : SP E (fun u ↦ .vec (r u) fun _ ↦ .column (none : Option (Fin (c u)))) :=
    hr.vec fun D _ _ ↦ (no D).both (.zero D)
  have h2 : SP E (fun u ↦ .mat (1 : Matrix (Fin (r u)) (Fin (r u)) ℚ)) := by
    refine hr.vec fun D l hi ↦ (hr.pull l).vector fun F k hj ↦ ?_
    exact (((hi.pull k).eqFin hj).iteQ (.oneQ F) (.zeroQ F)).congr fun _ ↦ by
      rw [Matrix.one_apply]
  have h3 : SP E (fun u ↦ .rats (0 : Fin (r u) → ℚ)) :=
    hr.vector fun D _ _ ↦ zeroQ D
  exact h1.both (h2.both h3)

theorem adjusted (hb : SP E (fun u ↦ .frame (b u))) (hx : SP E (fun u ↦ .rats (x u)))
    (ht : SP E (fun u ↦ .rat (t u))) :
    SP E (fun u ↦ .rats (fun i ↦ (b u).coef i + t u * x u i)) := by
  refine hx.len.vector fun D l hi ↦ ?_
  exact ((hb.snd.snd.pull l).entry hi).addQ ((ht.pull l).mulQ ((hx.pull l).entry hi))

theorem absorb (hb : SP E (fun u ↦ .frame (b u))) (hx : SP E (fun u ↦ .rats (x u)))
    (hg : SP E (fun u ↦ .rat (g u))) :
    SP E (fun u ↦ .frame ((b u).absorb (x u) (g u))) :=
  hb.fst.both (hb.snd.fst.both (hb.adjusted hx hg))

theorem put (hb : SP E (fun u ↦ .frame (b u))) (hj : SP E (fun u ↦ .idx (j u).val))
    (hx : SP E (fun u ↦ .rats (x u))) (hp : SP E (fun u ↦ .idx (p u).val))
    (hn : ∀ u, x u (p u) ≠ 0) (ht : SP E (fun u ↦ .rat (t u)))
    (hg : SP E (fun u ↦ .rat (g u))) :
    SP E (fun u ↦ .frame ((b u).put (j u) (x u) (p u) (t u) (g u))) := by
  have hh : SP E (fun u ↦ .column (some (j u))) := (yes E).both hj
  have hs := hb.fst.update (U := fun u ↦ Option (Fin (c u))) (e := fun _ ↦ Value.column)
    (v := fun u ↦ (b u).slot) (a := fun u ↦ some (j u)) hp hh
  have hw := (hb.adjusted hx ht).updateQ hp (hg.subQ ht)
  have hm := hb.snd.fst
  have hi : SP E (fun u ↦ .mat ((b u).put (j u) (x u) (p u) (t u) (g u)).inv) := by
    refine hx.len.vec fun D l hi ↦ (hx.len.pull l).vector fun F k hk ↦ ?_
    have hd := (((hm.line hp).pull (k.trans l)).entry hk).divQ
      ((hx.entry hp).pull (k.trans l)) fun _ ↦ hn _
    have h₁ := (((hm.pull l).line hi).pull k).entry hk
    have h₂ := (((hx.pull l).entry hi).pull k).mulQ hd
    refine (((hi.eqFin (hp.pull l)).pull k).iteQ hd (h₁.subQ h₂)).congr fun i ↦ ?_
    rw [(Frame.put_eq ..).2.1]
  exact hs.both (hi.both hw)

theorem cap (hb : SP E (fun u ↦ .frame (b u))) (hx : SP E (fun u ↦ .rats (x u)))
    (hg : SP E (fun u ↦ .rat (g u))) :
    SP E (fun u ↦ .rats ((b u).cap (x u) (g u))) := by
  refine hx.len.vector fun D l hi ↦ ?_
  have ha := (hx.pull l).entry hi
  refine (ha.ltQ (.zeroQ D)).branchOn ?_ ?_
  · intro F k
    have hn := (ha.negQ.pull k)
    have hd := (((hb.snd.snd.pull l).entry hi).pull k).divQ hn
      fun i ↦ neg_ne_zero.mpr (ne_of_lt i.2)
    exact ((hg.pull (k.trans l)).minQ hd).congr fun i ↦ by
      rw [Frame.cap_eq, ite_eq_left i.2]
  · intro F k
    exact (hg.pull (k.trans l)).congr fun i ↦ by
      rw [Frame.cap_eq, ite_eq_right i.2]

end Run

end GroupOptimization.GroupSFM.Machine
