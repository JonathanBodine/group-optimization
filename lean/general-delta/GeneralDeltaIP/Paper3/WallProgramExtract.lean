import GeneralDeltaIP.Paper3.WallProgramPrune

/-! # Reading the physical subdivision in increasing edge order -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot


open Wiring Grid Interior

theorem baseFit (G : Host) : 0+2*G.t ≤ Search.stage G.t 0 := by
  simp [Search.stage]
  omega

def baseBags {G : Host} (u : Node G 0) := u.grid.val ∘ move (baseFit G)

theorem baseModel {G : Host} (u : Node G 0) :
    Model (G.a ∘ u.f) (G.b ∘ u.f) Set.univ (lo G.t) (hi G.t) (onWall (baseBags u)) := by
  have H := enlarge (local_model u.grid.property (baseFit G))
  exact ⟨fun i ↦ H.live i.val,fun _ _ v hi hj ↦ Subtype.ext (H.apart _ _ v hi hj),
    fun i ↦ H.tied i.val,fun e ↦ H.crosses e.val⟩

theorem readRoute {G : Host} (u : Node G 0) :
    ∃ R : Route u, R.data = indices ((Wiring.result (G.a ∘ u.f) (G.b ∘ u.f) (baseBags u)).toFinset.orderEmbOfFin rfl) := by
  let S := Wiring.result (G.a ∘ u.f) (G.b ∘ u.f) (baseBags u)
  let f := S.toFinset.orderEmbOfFin rfl
  have eq : Set.range f = S := by rw [Finset.range_orderEmbOfFin]; simp
  obtain ⟨T,h⟩ := Wiring.result_eq _ _ _ (baseModel u)
  have both := eq.trans h.symm
  choose p apply using fun i ↦ (show ∃ j, T.steps j = f i from both.le (Set.mem_range_self i))
  have inj : Injective p := fun i j same ↦ f.injective
    ((apply i).symm.trans ((congrArg T.steps same).trans (apply j)))
  have sur : Surjective p := by
    intro y
    obtain ⟨x,hx⟩ := both.ge (Set.mem_range_self y)
    exact ⟨x,T.edges ((apply x).trans hx)⟩
  let e := Equiv.ofBijective p ⟨inj,sur⟩
  refine ⟨⟨T,_,e⟩,?_⟩
  exact congrArg indices (show T.steps ∘ e = f from funext apply)

theorem routeCode : RouteCode := by
  intro Ω E G u U
  choose R eq using fun i ↦ readRoute (u i)
  have a := compose (a := fun i ↦ (G i).a) (f := fun i ↦ (u i).f) U.fst.snd.fst U.snd.fst
  have b := compose (a := fun i ↦ (G i).b) (f := fun i ↦ (u i).f) U.fst.snd.snd U.snd.fst
  have t : SP E (fun i ↦ .idx (G i).t) := U.fst.fst.snd
  have d : SP E (fun i ↦ bags (baseBags (u i))) := by
    have w := ((Run.const E 2).mul t).add (Run.one E)
    refine w.vec fun F l x ↦ (w.pull l).vec fun _ p y ↦ ?_
    exact readBag (R := fun i : Steps (fun j : Steps (fun s ↦ 2*(G s).t+1) ↦ 2*(G j.1).t+1) ↦ (u i.1.1).grid.val) (p := fun i ↦ move (baseFit (G i.1.1)) (i.1.2,i.2))
      (U.snd.snd.pull (p.trans l)) (((Run.zero F).add x).pull p) y
  have m := resultCode t a b d
  let S := fun i ↦ Wiring.result ((G i).a ∘ (u i).f) ((G i).b ∘ (u i).f) (baseBags (u i))
  exact ⟨R,(m.orderedIndices (r := fun i ↦ (S i).toFinset.card) (fun _ ↦ rfl)).congr
    fun i ↦ (eq i).symm⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
