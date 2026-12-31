import GeneralDeltaChallenges.SlotSchemeCode
import GeneralDeltaIP.BinaryAdvance.Basic
import GeneralDeltaIP.PathAttach.Results
import GroupOptimization.Tape.Tables

/-! # Computing, checking and applying group charts -/

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset GroupSFM GroupSFM.Machine BinaryCode PathCube PathTest
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r m : Ω → ℕ} {k : ℕ}

private theorem plusCode {x y : ∀ i, Bits (r i)}
    (a : SP E (fun i ↦ vector (x i))) (b : SP E (fun i ↦ vector (y i))) :
    SP E (fun i ↦ vector (x i + y i)) :=
  (difference a b).congr fun i ↦ by rw [sub_eq_add_neg,minus]

private theorem sumCode {ι : Type} {x : ∀ i, ι → Bits (r i)}
    (size : SP E (fun i ↦ .idx (r i))) (terms : ∀ u, SP E (fun i ↦ vector (x i u)))
    (S : Finset ι) : SP E (fun i ↦ vector (∑ u ∈ S, x i u)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact size.vec fun D _ _ ↦ (Run.no D).congr fun _ ↦ by simp
  | @insert u S hu ih =>
    exact (plusCode (terms u) ih).congr fun _ ↦ by rw [sum_insert hu]

private theorem offsetCode {z : ∀ i, Fin (m i) → Bits (r i)} {h : ∀ i, Links k (m i)}
    (size : SP E (fun i ↦ .idx (r i))) (mat : SP E (fun i ↦ matrix (Matrix.of (z i))))
    (root : ∀ u, SP E (fun i ↦ .idx ((h i).root u).val))
    (used : ∀ u e, SP E (fun i ↦ .bit (decide (e ∈ (h i).used u))))
    (first : ∀ e, SP E (fun i ↦ .idx ((h i).first e).val))
    (last : ∀ e, SP E (fun i ↦ .idx ((h i).last e).val)) (u : Fin k) :
    SP E (fun i ↦ vector ((h i).offset (z i) u)) := by
  let term := fun i e ↦ if e ∈ (h i).used u then
    z i ((h i).first e) - z i ((h i).last e) else (0 : Bits (r i))
  have zero : SP E (fun i ↦ vector (0 : Bits (r i))) :=
    size.vec fun D _ _ ↦ (Run.no D).congr fun _ ↦ by simp
  have terms (e) : SP E (fun i ↦ vector (term i e)) := by
    have a := mat.get (i := fun i ↦ (h i).first e) (first e)
    have b := mat.get (i := fun i ↦ (h i).last e) (last e)
    refine ((used u e).ite (difference a b) zero).congr fun i ↦ ?_
    unfold term
    split <;> rfl
  have init := mat.get (i := fun i ↦ (h i).root u) (root u)
  refine (plusCode init (sumCode (x := term) size terms univ)).congr fun i ↦ ?_
  simp only [term,← sum_filter,Links.offset]
  rw [show univ.filter (fun e ↦ e ∈ (h i).used u) = (h i).used u by ext; simp]
  rfl

theorem linksCode : LinksCode := by
  intro Ω E r m k g z h size grp mat cls root used first last
  have names : SP E (fun i ↦ points ((h i).cls)) := Run.fixedVector cls
  have offsets : SP E (fun i ↦ .vec k fun u ↦ vector ((h i).offset (z i) u)) :=
    Run.fixedVector (offsetCode (h := h) size mat root used first last)
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · refine grp.len.vec fun _ l j ↦ ?_
    have u := (grp.pull l).get (i := fun i ↦ i.2) j
    exact (names.pull l).get (i := fun i ↦ g i.1 i.2) u
  refine grp.len.vec fun _ l j ↦ ?_
  have u := (grp.pull l).get (i := fun i ↦ i.2) j
  exact difference ((mat.pull l).get (i := fun i ↦ i.2) j)
    ((offsets.pull l).get (i := fun i ↦ g i.1 i.2) u)

private theorem eqBits {x y : ∀ i, Bits (r i)}
    (a : SP E (fun i ↦ vector (x i))) (b : SP E (fun i ↦ vector (y i))) :
    SP E (fun i ↦ .bit (decide (x i = y i))) := by
  have d := difference a b
  refine (d.len.all (R := fun i j ↦ ¬ (x i - y i) j ≠ 0)
    (fun _ l j ↦ ((d.pull l).get (i := fun i ↦ i.2) j).neg)).iff fun i ↦ ?_
  simp [funext_iff,sub_eq_zero]

theorem agreesCode : AgreesCode := by
  intro Ω E r m k g z y grp a b
  refine (grp.len.all (R := fun i j ↦ ∀ l, g i j = g i l →
      y i j - y i l = z i j - z i l) ?_).iff fun _ ↦ Iff.rfl
  intro _ l j
  have gj := (grp.pull l).get (i := fun i ↦ i.2) j
  have zj := (a.pull l).get (i := fun i ↦ i.2) j
  have yj := (b.pull l).get (i := fun i ↦ i.2) j
  refine (grp.len.pull l).all fun _ q u ↦ ?_
  have gu := (grp.pull (q.trans l)).get (i := fun i ↦ i.2) u
  have zu := (a.pull (q.trans l)).get (i := fun i ↦ i.2) u
  have yu := (b.pull (q.trans l)).get (i := fun i ↦ i.2) u
  have eq := eqBits (difference (yj.pull q) yu) (difference (zj.pull q) zu)
  exact (((gj.pull q).eqFin gu).neg.disj eq).iff fun _ ↦ imp_iff_not_or.symm

theorem applyCode : ApplyCode := by
  intro Ω E r m k p v schema vals
  refine schema.fst.len.vec fun _ l j ↦ ?_
  have u := (schema.fst.pull l).get (i := fun i ↦ i.2) j
  exact plusCode ((vals.pull l).get (i := fun i ↦ (p i.1).group i.2) u)
    ((schema.snd.pull l).get (i := fun i ↦ i.2) j)

end GroupOptimization.GeneralDeltaIP.PathSlots
