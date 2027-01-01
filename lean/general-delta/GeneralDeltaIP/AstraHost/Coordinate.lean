import GeneralDeltaIP.AstraHost.Palette
import GeneralDeltaIP.AstraHost.Search

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Lemma F.5. The coordinate program -/

open findingSeparation_aux_search

variable {m : ℕ} (S : Shore m)

theorem Board.pos (B : Board m) : 0 < B.d := by
  have h := B.indep.fintype_card_le_finrank
  simp at h
  have := B.large
  omega

theorem holds_iff : S.holds S.Y ↔ S.data.Q * S.W = 0 := by
  constructor
  · intro h
    ext i j
    have e := h j
    rw [← S.sideY] at e
    obtain ⟨z,hz⟩ := e
    have f : (overQ (S.data.Q * S.W)).col j = 0 := by
      rw [mapZ,col_mul_eq_mulVec_col,← hz,mulVecLin_apply,mulVec_mulVec,← mapZ,S.invert.2.1]
      simp [overQ]
    simpa [overQ] using congrFun f i
  intro h i
  rw [← S.sideY]
  have e : S.data.L * S.data.R * S.W = S.W := by
    rw [eq_sub_of_add_eq' S.total,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,h,Matrix.mul_zero,sub_zero]
  have t := ran_le S.data.L (S.data.R * S.W) (ran_mem _ i)
  rw [← Matrix.mul_assoc,e] at t
  exact t

namespace Code

variable {Ω : Type*} {E : Env Ω} {m p n : Ω → ℕ} {S : ∀ u, Shore (m u)}

theorem decideEq {P : Prop} (h₁ h₂ : Decidable P) : @decide P h₁ = @decide P h₂ := by
  rw [Subsingleton.elim h₁ h₂]

theorem zeroTest {A : ∀ u, Mat ℤ (p u) (n u)} (ha : SP E (fun u ↦ .mat (overQ (A u))))
    (hn : SP E (fun u ↦ .idx (n u))) : SP E (fun u ↦ .bit (decide (A u = 0))) := by
  refine (ha.len.all (R := fun u i ↦ ∀ j : Fin (n u), A u i j = 0) ?_).iff fun _ ↦
    ⟨fun h ↦ Matrix.ext h,fun e i j ↦ congrFun (congrFun e i) j⟩
  intro _ l hi
  refine ((hn.pull l).all (R := fun t j ↦ A t.1 t.2 j = 0) ?_).congr fun _ ↦ ?_
  · intro F v hj
    exact ((((ha.pull l).line hi).pull v).entry hj).eqQ (Run.literalInt F 0) |>.iff fun _ ↦ by
      simp [overQ]
  exact congrArg Value.bit (decideEq _ _)

theorem terminals {B : ∀ u, Board (m u)} (h : SP E (fun u ↦ (B u).code)) :
    SP E (fun u ↦ .idx (m u+1)) := by
  let i (u) : Fin (B u).d := ⟨0,(B u).pos⟩
  have w : SP E (fun u ↦ .mat (overQ (B u).W)) := h.snd.snd
  exact (w.line (i := i) (Run.const E 0)).len

theorem data (ha : SP E (fun u ↦ .mat (overQ (S u).H)))
    (hy : SP E (fun u ↦ .mask (S u).Y)) (hk : SP E (fun u ↦ .idx (S u).k)) :
    SP E (fun u ↦ (S u).data.code) := by
  have hmain := ha.representingSeparation_aux_shoreChart hy
  have htop := ha.representingSeparation_aux_topMask hy
  have above := htop.orderedIndices (fun _ ↦ rfl)
  have below := htop.findingSeparation_aux_otherShore.orderedIndices (fun _ ↦ rfl)
  have hu := fun u ↦ (S u).tu
  have hd := ha.representingSeparation_aux_shoreOld hy hu
  have hc := ha.representingSeparation_aux_shoreMixed hy hu
  have hi : SP E (fun u ↦ numbers (S u).cutChart.I) :=
    choose hc hy.findingSeparation_aux_otherShore.card.empty
      fun u ↦ (representingSeparation_aux_mixed_dim _ (hu u)).trans (S u).split.2.2.2
  have hz := ha.representingSeparation_aux_columnsZ hmain
  have hp := project (F := fun u ↦ (S u).main) ha hmain hu
  have hK := hz.representingSeparation_aux_columnsZ below
  have hQ := hp.representingSeparation_aux_rowsZ below
  have hL := (hz.representingSeparation_aux_columnsZ above).representingSeparation_aux_matrixMulZ
    (replacement hc hi) above.len
  have hR := (undo hc hi (fun u ↦ (S u).cut_tu)).representingSeparation_aux_matrixMulZ
    (hp.representingSeparation_aux_rowsZ above) ha.len
  have ht := color hy.card hk hd (hc.representingSeparation_aux_columnsZ hi) (fun u ↦ (S u).small)
  have hx := hy.findingSeparation_aux_otherShore.orderedIndices (fun _ ↦ rfl)
  exact (compose hmain below).both ((compose hmain above).both ((compose hx hi).both
    ((row hc hi).both (hK.both (hL.both (hQ.both (hR.both ht)))))))

theorem coordinates (hb : SP E (fun u ↦ (S u).toBoard.code))
    (hy : SP E (fun u ↦ .mask (S u).Y)) (hk : SP E (fun u ↦ .idx (S u).k)) :
    SP E (fun u ↦ .pair (.bit (decide ((S u).holds (S u).Y))) (S u).data.code) := by
  have c := data (S := S) hb.snd.fst hy hk
  have nq := terminals hb
  have q : SP E (fun u ↦ .mat (overQ (S u).data.Q)) := c.snd.snd.snd.snd.snd.snd.fst
  have w : SP E (fun u ↦ .mat (overQ (S u).W)) := hb.snd.snd
  exact ((zeroTest (q.representingSeparation_aux_matrixMulZ w nq) nq).iff
    (fun u ↦ (holds_iff (S u)).symm)).both c

end Code

theorem coordinates : Coordinates := by
  refine ⟨fun S ↦ ⟨S.dim,S.anchors⟩,?_⟩
  let x (u : Σ m, Shore m) := u.2.src
  have a : Binary x x := Act.arg _ rfl
  have p : Binary x (fun u ↦ .pair (.bit (decide (u.2.holds u.2.Y))) u.2.data.code) :=
    Binary.map a.fst a.snd fun _ h ↦ Code.coordinates (S := fun u : Σ m, Shore m ↦ u.2) h.fst h.snd.snd h.snd.fst
  exact bitRun_iff.mpr (Procedure.iff_binary.mpr ⟨_,p,fun u ↦ ⟨_,_,u.2.valid,decide_eq_true_iff, rfl⟩⟩)

end GroupOptimization.GeneralDeltaIP.Astra.Host
