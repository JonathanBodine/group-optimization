import GeneralDeltaIP.AstraWalks.Sweep
import GeneralDeltaIP.AstraWalks.LPInput

/-! # Exposing the cost vector and rows of the optimal potential -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}

namespace Balance

open Matrix

namespace Code

open GroupSFM GroupSFM.Machine GroupConstrainedIP Stable TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {J : Ω → Job}


variable {P : ∀ i, Price (J i).graph} {v y : ∀ i, Fin (J i).n}
    {s : ∀ i, Stage (Fin (J i).n)} {F : ∀ i, Finset (Fin (J i).m)}

open Price

def payload {J : Job} (P : Price J.graph) : Value :=
  .pair J.data (.pair (.rat P.p)
    (.pair (.integerVector P.cost) (.vec J.n (fun v ↦ .integerVector (P.height v)))))

def stage {n} (s : Stage (Fin n)) := Value.pair (.mask s.fixed) (.mask s.flip)

abbrev Cert (J : Job) := FiniteLP.Witness (Row (Fin J.m) (Fin J.n)) (Col (Fin J.m) (Fin J.n))

theorem load {Z : ∀ i, Cert (J i)} (c : ∀ i, (model (J i).graph).Cert (Z i))
    (h : SP E (fun i ↦ (J i).data))
    (a : SP E (fun i ↦ Value.pair (.rat (Z i).p) ((cols (J i)).weights (Z i).x))) :
    SP E (fun i ↦ payload (J := J i) (prices (c i))) := by
  have p : SP E (fun i ↦ .rat ((prices (c i)).p : ℚ)) := a.fst.congr fun i ↦ by simp [prices]
  have x : SP E (fun i ↦ .integerVector (fun k ↦ (Z i).x ((cols (J i)).e k))) := a.snd
  refine h.both (p.both (Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_))
  · refine h.snd.len.vector fun F l j ↦ ?_
    have k := edgeKey (E := F) (J := fun i ↦ J i.1) (e := fun i ↦ i.2) j
    exact (((Run.const F 8).castQ).mulQ ((x.pull l).entry k)).congr fun i ↦ by
      simp [prices]
  refine h.fst.vec fun _ l u ↦ (h.fst.pull l).vector fun F d v ↦ ?_
  have k := coord ((h.pull l).pull d) (u.pull d) v
  exact (((Run.const F 4).castQ).mulQ (((x.pull l).pull d).entry k)).congr fun i ↦ by
    simp [prices]

theorem heightCode (p : SP E (fun i ↦ payload (P i)))
    (a : SP E (fun i ↦ .idx (v i).val)) (b : SP E (fun i ↦ .idx (y i).val)) :
    SP E (fun i ↦ .rat ((P i).height (v i) (y i) : ℚ)) :=
  (p.snd.snd.snd.get (i := v) a).entry b

theorem scoreCode (p : SP E (fun i ↦ payload (P i)))
    (a : SP E (fun i ↦ .idx (v i).val)) (b : SP E (fun i ↦ .idx (y i).val)) :
    SP E (fun i ↦ .rat ((P i).score (v i) (y i) : ℚ)) :=
  (heightCode p a b).absQ.congr fun _ ↦ by simp [score]

theorem ballCode (p : SP E (fun i ↦ payload (P i)))
    (a : SP E (fun i ↦ .idx (v i).val)) (b : SP E (fun i ↦ .idx (y i).val)) :
    SP E (fun i ↦ .mask ((P i).ball (v i) ((P i).score (v i) (y i)))) := by
  refine p.fst.fst.mask fun _ l j ↦ ?_
  refine (((scoreCode p a b).pull l).leQ (scoreCode (p.pull l) (a.pull l) j)).iff fun i ↦ ?_
  rw [mem_ball]
  exact Int.cast_le

theorem sumCode (p : SP E (fun i ↦ payload (P i))) (u : SP E (fun i ↦ .mask (F i))) :
    SP E (fun i ↦ .rat ((P i).weight (F i) : ℚ)) := by
  refine (u.len.sumQ (x := fun i j ↦ if j ∈ F i then ((P i).cost j : ℚ) else 0) ?_).congr
    fun i ↦ by simp [weight]
  intro D l j
  exact ((u.pull l).mem j).iteQ ((p.snd.snd.fst.pull l).entry j) (Run.zeroQ D)

end Code
end Balance
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
