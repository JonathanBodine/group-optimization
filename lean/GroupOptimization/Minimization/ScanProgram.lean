import GroupOptimization.Minimization.FramePrograms

/-!
# Program for the complete support-reduction scan
-/

namespace GroupOptimization.GroupSFM.Machine

open Schrijver RationalTape
open scoped Classical Matrix

variable {Ω : Type*} {E : Env Ω} {r c : Ω → ℕ}
variable {b : ∀ u, Frame (r u) (c u)} {x : ∀ u, Fin (r u) → ℚ}
variable {p : ∀ u, Fin (r u)} {j : ∀ u, Fin (c u)} {g : Ω → ℚ}

namespace Run

theorem dummy (hb : SP E (fun u ↦ .frame (b u))) (hx : SP E (fun u ↦ .rats (x u)))
    (hp : SP E (fun u ↦ .idx (p u).val)) :
    SP E (fun u ↦ .bit (decide ((b u).Dummy (x u) (p u)))) := by
  have hs := (hb.fst.get (i := p) hp).fst.falsity
  have hz := ((hx.entry hp).eqQ (.zeroQ E)).neg
  exact (hs.conj hz).iff fun _ ↦ by simp [Frame.Dummy]

variable [∀ u, NeZero (r u)]

omit [∀ u, NeZero (r u)] in
private theorem leastEntry (hx : SP E (fun u ↦ .rats (x u)))
    (hex : ∀ u, ∃ i, ∀ j, x u i ≤ x u j) :
    SP E (fun u ↦ .idx (pick (hex u)).val) := by
  refine hx.len.selectIndex hex fun D l hi ↦ ?_
  have h := (hx.pull l).entry hi
  exact (hx.len.pull l).all (R := fun i j ↦ x i.1 i.2 ≤ x i.1 j)
    fun _ k hj ↦ (h.pull k).leQ ((hx.pull (k.trans l)).entry hj)

theorem leastCap (hb : SP E (fun u ↦ .frame (b u))) (hx : SP E (fun u ↦ .rats (x u)))
    (hg : SP E (fun u ↦ .rat (g u))) :
    SP E (fun u ↦ .idx (pick ((b u).exists_least (x u) (g u))).val) :=
  leastEntry (hb.cap hx hg) fun u ↦ (b u).exists_least (x u) (g u)

theorem advance (hb : SP E (fun u ↦ .frame (b u))) (hj : SP E (fun u ↦ .idx (j u).val))
    (hx : SP E (fun u ↦ .rats (x u))) (hg : SP E (fun u ↦ .rat (g u))) :
    SP E (fun u ↦ .frame ((b u).advance (j u) (x u) (g u))) := by
  have hd := hx.len.any (R := fun u ↦ (b u).Dummy (x u))
    fun _ l hi ↦ (hb.pull l).dummy (hx.pull l) hi
  refine hd.branchOn ?_ ?_
  · intro D l
    have hi := (hx.len.pull l).selectIndex (R := fun u ↦ (b u.1).Dummy (x u.1))
      (fun u ↦ u.2) fun _ k hi ↦ (hb.pull (k.trans l)).dummy (hx.pull (k.trans l)) hi
    have hp := (hb.pull l).put (hj.pull l) (hx.pull l) hi
      (fun u ↦ (pick_spec u.2).2) (.zeroQ D) (hg.pull l)
    exact hp.congr fun u ↦ by rw [Frame.advance, dite_eq_left u.2]
  · intro D l
    have hi := (hb.leastCap hx hg).pull l
    have ht := ((hb.cap hx hg).pull l).entry hi
    refine (ht.ltQ (hg.pull l)).branchOn ?_ ?_
    · intro F k
      have hp := (hb.pull (k.trans l)).put (hj.pull (k.trans l)) (hx.pull (k.trans l))
        (hi.pull k) (fun u ↦ Frame.cap_hits _ _ _ _ u.2) (ht.pull k) (hg.pull (k.trans l))
      exact hp.congr fun u ↦ by
        rw [Frame.advance, dite_eq_right u.1.2]
        dsimp only
        rw [ite_eq_left u.2]
    · intro F k
      exact ((hb.absorb hx hg).pull (k.trans l)).congr fun u ↦ by
        rw [Frame.advance, dite_eq_right u.1.2]
        dsimp only
        rw [ite_eq_right u.2]

variable {A : ∀ u, Matrix (Fin (c u)) (Fin (r u)) ℚ} {γ : ∀ u, Fin (c u) → ℚ}

private theorem scan_storage (hr : Time E.N r) (hc : Time E.N c)
    (hγ : ∀ u j, 0 ≤ γ u j)
    (hw : Small E.N E.pre (fun u ↦ (Value.pair (.mat (A u)) (.rats (γ u))).width)) :
    Storage E c (fun u k ↦ .frame (Frame.scan (A u) (γ u) k)) (fun _ _ _ ↦ True) := by
  let W := fun u ↦ (Value.pair (.mat (A u)) (.rats (γ u))).width
  constructor
  · have hs := ((hr.mul (hc.add (.const 3))).add hr).add (.const 1)
    have hv := (hr.add hr).add (.const 1)
    have hm := ((hr.mul hv).add hr).add (.const 1)
    exact (((hs.add ((hm.add hv).add (.const 1))).add (.const 1)).pull Sigma.fst).mono
      fun _ ↦ Value.frame_words _
  · have h := growth_scan (Growth.time hr) (Growth.time hc) (Growth.small hw)
    have lim : Small E.N E.pre (fun u ↦ scanLimit (r u) (c u) (W u)) :=
      h.majorize fun _ _ t ↦ ⟨t, le_rfl⟩
    refine ((lim.pull Sigma.fst).restrict fun _ _ t ↦ t.1).mono fun i ↦ ?_
    have hb := Frame.scan_limit (A := A i.1) (B := W i.1)
      (fun j k ↦ (Value.mat_entry _ j k).trans (le_max_left ..))
      (hγ i.1) (fun j ↦ (Value.rats_entry _ j).trans (le_max_right ..)) i.2.val i.2.isLt.le
    exact Value.frame_width hb.1 hb.2

/-- Full, deterministic support reduction over rational columns. Explicitly pass the row
count to allow a table with no columns. -/
theorem reduceBasis (hr : SP E (fun u ↦ .idx (r u))) (hA : SP E (fun u ↦ .mat (A u)))
    (hg : SP E (fun u ↦ .rats (γ u))) (hγ : ∀ u j, 0 ≤ γ u j) :
    SP E (fun u ↦ .frame (Frame.scan (A u) (γ u) (c u))) := by
  refine (hA.both hg).share fun D l h hw ↦ ?_
  have hstore := scan_storage (A := A) (hr.pull l).idx_time h.snd.len.idx_time hγ hw
  refine h.snd.len.fold ?_ hstore ?_
  · exact ((hr.pull l).origin (c := c)).congr fun _ ↦ rfl
  · intro F k hi hb
    have hj := (h.snd.pull k).entry hi
    have hx := hb.snd.fst.mulVec ((h.fst.pull k).line hi)
    have hs := hb.advance hi hx hj
    refine ((hj.eqQ (.zeroQ F)).ite hb hs).congr fun i ↦ ?_
    rw [Frame.scan_step (A i.1) (γ i.1) i.2]
    split <;> rfl

end Run

end GroupOptimization.GroupSFM.Machine
