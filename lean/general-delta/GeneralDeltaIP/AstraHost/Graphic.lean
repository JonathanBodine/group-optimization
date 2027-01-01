import GeneralDeltaIP.AstraHost.Traces
import GroupOptimization.TU.RankWitness

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical
open Terminal Relations Function BinaryMatroids findingSeparation_aux_search

/-! # Passing from a binary drawing to the signed network matrix -/

open private TableauTests.selected_basis from GroupOptimization.TU.RankWitness

variable {m d n : ℕ}

theorem graphic {A : Mat ℤ d n}
    {V : Type} [Fintype V] [Nonempty V] {h : Bits (Fin d) →ₗ[(ZMod 2)] Bits V}
    (inj : Injective h) (s : ∀ j, Simple (h ((red A).col j))) :
    GraphicMatroids.Graphic (columnMatroid A) := by
  let e := Fintype.equivFin V
  let f := (collapse e).comp h
  have one (j) : ∃ a b, f ((red A).col j) = pair a b := by
    rcases (s j).rename e with u|u
    · obtain ⟨a⟩ := ‹Nonempty V›
      refine ⟨e a,e a,u.trans ?_⟩
      ext i
      simp [pair,Pi.single_apply]
      split <;> decide
    exact u
  choose a b arc using one
  let G : Digraph (Fintype.card V) n := ⟨b,a⟩
  have inc : (red G.incidence).col = f ∘ (red A).col := by
    ext j i
    rw [Function.comp_apply,arc]
    simp only [red,col_apply,map_apply,Int.coe_castRingHom,Digraph.incidence,G,
      pair,Pi.add_apply,Pi.single_apply]
    simp only [show a j = i ↔ i = a j from eq_comm,show b j = i ↔ i = b j from eq_comm]
    split_ifs <;> decide
  have rep : BinaryMatroids.Represents (red G.incidence) (columnMatroid A) := by
    intro X hx
    rw [inc,(findingSeparation_aux_rep A) X hx]
    exact ⟨fun li ↦ LinearIndependent.map' li f
      (LinearMap.ker_eq_bot.mpr ((rename_inj e.injective).comp inj)),
      fun li ↦ LinearIndependent.of_comp f li⟩
  refine ⟨_,_,G,_,Function.Embedding.refl _,⟨by simp,rep⟩,?_⟩
  apply Matroid.ext_indep
  · simp
  intro X _
  rw [Matroid.mapEmbedding_indep_iff]
  exact and_iff_left (fun i _ ↦ ⟨i,rfl⟩)

theorem Board.realizable (B : Board m) (none : Earlier (overQ B.H) 3) :
    TreePaths.Realizable B.H := by
  obtain ⟨t,pub,read⟩ := public_map B.w B.wli B.large
  obtain ⟨V,iv,h,inj,_,s⟩ := Terminal.ambient B.S B.Q t pub (B.traces read) (B.strong none)
  have hi : Injective h := fun _ _ e ↦ inj
    (by rw [B.fills]; exact Submodule.mem_top) (by rw [B.fills]; exact Submodule.mem_top) e
  obtain ⟨I,unit⟩ := B.units
  let J : Fin (B.d+B.n) → Fin B.n := Fin.addCases I id
  have eq : tableau B.H = B.H.submatrix id J := by
    ext i j
    induction j using Fin.addCases with
    | left j =>
      have u : B.H i (I j) = (1 : Mat ℤ B.d B.d) i j := congrFun (congrFun unit i) j
      simp [BinaryMatroids.tableau,J,u]
    | right j => simp [BinaryMatroids.tableau,J]
  have tu : (tableau B.H).IsTotallyUnimodular := eq.symm ▸ B.tu.submatrix id J
  exact TableauTests.selected_basis (M := columnMatroid (tableau B.H)) B.tu
    ⟨by simp, findingSeparation_aux_rational_rep tu⟩
    (graphic (A := tableau B.H) hi (fun j ↦ s _ ⟨J j,by rw [eq]; rfl⟩))

end GroupOptimization.GeneralDeltaIP.Astra.Host
