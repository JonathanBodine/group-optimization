import GeneralDeltaChallenges.RegularBase
import GeneralDeltaIP.Preprocess.Results
import GeneralDeltaIP.RegularFactor.Program
import GeneralDeltaIP.DisplayFactor.Results
import GeneralDeltaIP.ProductLabels.Results
import GeneralDeltaIP.Cap.Bounds

/-! # Regular base pricing without supplementary input

The regular factor solver also handles a task with no gain coordinates.
In that case the original labelling already represents the extension,
and the extra residue condition is vacuous.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open GroupSFM GroupSFM.Machine TrimodularIP.Margin

private def plainTask (J : Base) : Task :=
  ⟨J.n,J.h,0,J.L,J.T,0,J.f,0,1,J.extra⟩

private theorem plainExtends (J : Base) : (plainTask J).Extends J.L := by
  refine ⟨by simp [plainTask],fun x ↦ ?_⟩
  rw [augmentedLabel_iff]
  exact ⟨fun h ↦ ⟨h,0,funext fun i ↦ Fin.elim0 i⟩,fun h ↦ h.1⟩

private theorem plainQuery {Ω : Type} {src : Ω → Value} {J : Ω → Base}
    {I : ∀ i, Box (J i).n} {c : ∀ i, Fin (J i).n → ℤ}
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i))) :
    Binary src (fun i ↦ (plainTask (J i)).query (I i) (c i)) := by
  have empty : Binary src (fun i ↦ Value.pair (.integerMatrix (plainTask (J i)).W)
      (.integerVector (plainTask (J i)).t)) := by
    refine Binary.map arg.fst arg.fst fun E _ ↦ ?_
    refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
    · exact (Run.zero E).vec fun D _ _ ↦ (Run.zeroQ D).congr fun i ↦ Fin.elim0 i.2
    exact (Run.zero E).vector fun D _ _ ↦ (Run.zeroQ D).congr fun i ↦ Fin.elim0 i.2
  have sys := arg.snd.fst
  have lab := arg.snd.snd.snd.fst
  have rows := sys.fst.pair (sys.snd.pair arg.snd.snd.fst)
  exact (arg.fst.pair (empty.pair (arg.fst.fst.pair (lab.pair rows)))).pair arg.snd.snd.snd.snd

theorem regularBase : RegularBase := by
  intro D g
  apply Base.compile
  intro Ω J ready I c
  let src := fun i ↦ (J i).input (I i) (c i)
  have arg : Binary src src := Binary.arg _ _
  have query := plainQuery (J := J) (I := I) (c := c) arg
  have solve := RegularFactor.call (J := fun i ↦ plainTask (J i)) (I := I) (b := c)
    (L := fun i ↦ (J i).L) query arg.snd.snd.snd.fst (fun i ↦ plainExtends (J i))
    (fun i ↦ (ready i).order) (fun i ↦ (ready i).full)
    (fun i ↦ Cap.rho_le_iff.mp (ready i).display)
  exact solve.mono fun i out ↦ (DisplayFactor.optimal (plainExtends (J i)) (I i) (c i) out).mpr

end GroupOptimization.GeneralDeltaIP.Gain
