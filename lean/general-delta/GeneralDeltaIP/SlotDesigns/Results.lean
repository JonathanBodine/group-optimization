import GeneralDeltaChallenges.SlotAvailable
import GeneralDeltaIP.BinaryAdvance.Basic
import GroupOptimization.Tape.Tables

/-! # Choosing the chart indexed by the active groups -/

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset Matrix GroupSFM GroupSFM.Machine PathTest PathCube BinaryCode
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r m s : Ω → ℕ} {k : ℕ}

theorem Available.pull {Ξ : Type} {F : Env Ξ} {π : Ξ → Ω}
    {p : ∀ i, Advice (s i) k (m i)} (h : Available E p) (l : Lift F E π) :
    Available F (fun i ↦ p (π i)) :=
  ⟨h.lone.pull l,fun u ↦ (h.cls u).pull l,fun u ↦ (h.root u).pull l,
    fun u e ↦ (h.used u e).pull l,fun e ↦ (h.first e).pull l,fun e ↦ (h.last e).pull l,
    h.origin.pull l,fun u ↦ (h.base u).pull l,fun u ↦ (h.ref u).pull l,
    fun u ↦ (h.side u).pull l,fun u e ↦ (h.meet u e).pull l,fun u e ↦ (h.left u e).pull l,
    fun u e ↦ (h.right u e).pull l,fun u ↦ (h.guess u).pull l,fun u ↦ (h.fixed u).pull l⟩

private theorem different {x y : ∀ i, Bits (r i)}
    (a : SP E (fun i ↦ vector (x i))) (b : SP E (fun i ↦ vector (y i))) :
    SP E (fun i ↦ .bit (decide (x i ≠ y i))) := by
  have d := difference a b
  refine (d.len.any (R := fun i j ↦ (x i - y i) j ≠ 0)
    (fun _ l j ↦ (d.pull l).get (i := fun i ↦ i.2) j)).iff fun i ↦ ?_
  simp [Function.ne_iff,sub_eq_zero]

private theorem activeAt {g : ∀ i, Fin (m i) → Fin k} {z : ∀ i, Fin (m i) → Bits (r i)}
    (labels : SP E (fun i ↦ points (g i))) (values : SP E (fun i ↦ matrix (Matrix.of (z i))))
    (u : Fin k) : SP E (fun i ↦ .bit (decide (u ∈ active (g i) (z i)))) := by
  refine (labels.len.any (R := fun i j ↦ ∃ t, g i j = u ∧ g i t = u ∧ z i j ≠ z i t) ?_).iff
    fun _ ↦ by simp [active]
  intro _ l j
  have first := (labels.pull l).get (i := fun i ↦ i.2) j
  have x := (values.pull l).get (i := fun i ↦ i.2) j
  refine (labels.len.pull l).any fun F q t ↦ ?_
  have last := (labels.pull (q.trans l)).get (i := fun i ↦ i.2) t
  have y := (values.pull (q.trans l)).get (i := fun i ↦ i.2) t
  have a := (first.pull q).eqFin (j := fun _ ↦ u) (Run.const F u.val)
  have b := last.eqFin (j := fun _ ↦ u) (Run.const F u.val)
  exact a.conj (b.conj (different (x.pull q) y))

theorem activeCode : ActiveCode := by
  intro Ω E r m k g z labels values A
  refine (Run.fixedAll (P := fun i u ↦ u ∈ active (g i) (z i) ↔ u ∈ A) ?_).iff
    (fun _ ↦ Finset.ext_iff.symm)
  intro u
  have test := activeAt labels values u
  by_cases h : u ∈ A
  · exact test.iff fun _ ↦ by simp [h]
  exact test.neg.iff fun _ ↦ by simp [h]

theorem designsCode_of (charts : ChartCode) : DesignsCode := by
  intro Ω E s r n m k g T G arg avail b
  have entries : SP E (fun i ↦ data (T i) b) := by
    cases b
    · exact arg.snd.snd.snd.fst
    exact arg.snd.snd.snd.snd
  refine entries.len.vec fun F l j ↦ ?_
  have test := (entries.pull l).get (i := fun i ↦ i.2) j
  have labels := arg.snd.snd.fst.pull l
  let z (i : Steps s) := (T i.1 i.2 b).z
  let key (i : Steps s) := active (g i.1) (z i)
  have chart : SP F (fun i ↦ (design (g i.1) (T i.1) (G i.1) i.2 b).encode) := by
    refine Run.finiteBranch (key := key) (body := fun A i ↦
      ((G i.1 A).chart (g i.1) (T i.1) A i.2 (z i)).encode)
      (activeCode (Ω := Steps s) (g := fun i ↦ g i.1) (z := z) labels test.snd.snd) ?_
    intro A
    exact charts (Ω := Steps s) (g := fun i ↦ g i.1) (T := fun i ↦ T i.1)
      (j := fun i ↦ i.2) (z := z)
      (arg.pull l) ((avail A).pull l) j test.snd.snd A
  exact (arg.fst.pull l).both ((arg.snd.fst.pull l).both (labels.both (test.both chart)))

end GroupOptimization.GeneralDeltaIP.PathSlots
