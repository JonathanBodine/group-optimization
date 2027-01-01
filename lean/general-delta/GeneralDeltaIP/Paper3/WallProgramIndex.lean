import GeneralDeltaChallenges.Paper3WallProgramGraph
import GeneralDeltaIP.Paper3.WallProgramOutside
import GeneralDeltaIP.Paper3.SubwallResults

/-! # Reading edge lists, cutting columns and computing the incidence matrix -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot

def incidence {v n : ℕ} (a b : Fin n → Fin v) : Matrix (Fin v) (Fin n) ℤ :=
  Matrix.of fun i e ↦ (if i = b e then 1 else 0) - (if i = a e then 1 else 0)

theorem gradients {v n : ℕ} (a b : Fin n → Fin v) (K : Type) [Field K] :
    Submodule.span K (Set.range ((incidence a b).map (Int.castRingHom K)).row) =
      Subdivision.tension K a b := by
  have eval (x : Fin v → K) :
      (∑ i, x i • ((incidence a b).map (Int.castRingHom K)).row i) =
        Subdivision.diff K a b x := by
    funext j
    simp [Finset.sum_apply,incidence,Subdivision.diff,mul_sub,Finset.sum_sub_distrib,mul_ite]
  ext y
  simp only [Submodule.mem_span_range_iff_exists_fun,eval,Subdivision.tension,LinearMap.mem_range]

variable {Ω : Type} {E : Env Ω} {n m p v : Ω → ℕ} {k : ℕ}
    {a b : ∀ i, Fin (n i) → Fin (v i)}
    {f : ∀ i, Fin (m i) → Fin (n i)}
    {G : Ω → Host} {u : ∀ i, Node (G i) k}

theorem compose (A : SP E fun i ↦ indices (a i)) (F : SP E fun i ↦ indices (f i)) :
    SP E fun i ↦ indices (a i ∘ f i) := by
  refine F.len.vec fun _ l j ↦ ?_
  exact (A.pull l).get (i := fun i ↦ f i.1 i.2) ((F.pull l).get (i := fun i ↦ i.2) j)

theorem incidenceCode (size : SP E fun i ↦ .idx (v i))
    (A : SP E fun i ↦ indices (a i)) (B : SP E fun i ↦ indices (b i)) :
    SP E fun i ↦ .integerMatrix (incidence (a i) (b i)) := by
  refine size.vec fun _ l j ↦ (A.len.pull l).vector fun D t e ↦ ?_
  have tail := (A.pull (t.trans l)).get (i := fun i ↦ i.2) e
  have head := (B.pull (t.trans l)).get (i := fun i ↦ i.2) e
  have x := ((j.pull t).eqFin tail).iteQ (Run.oneQ D) (Run.zeroQ D)
  have y := ((j.pull t).eqFin head).iteQ (Run.oneQ D) (Run.zeroQ D)
  exact (y.subQ x).congr fun i ↦ by simp [incidence]

theorem graphCode (U : SP E fun i ↦ (u i).data) :
    ∃ B : ∀ i, Matrix (Fin (G i).v) (Fin (u i).n) (ZMod 2),
      (SP E fun i ↦ BinaryCode.matrix (B i)) ∧ ∀ i, BinaryCode.space (B i) = (u i).space := by
  let C := fun i ↦ incidence ((G i).a ∘ (u i).f) ((G i).b ∘ (u i).f)
  refine ⟨fun i ↦ (C i).map (Int.castRingHom (ZMod 2)),?_,fun i ↦ ?_⟩
  · have A := compose (a := fun i ↦ (G i).a) (f := fun i ↦ (u i).f) U.fst.snd.fst U.snd.fst
    have B := compose (a := fun i ↦ (G i).b) (f := fun i ↦ (u i).f) U.fst.snd.snd U.snd.fst
    have size : SP E (fun i ↦ .idx (G i).v) := U.fst.fst.fst
    refine size.vec fun _ l j ↦ (A.len.pull l).vec fun _ t e ↦ ?_
    have x := (A.pull (t.trans l)).get (i := fun i ↦ i.2) e
    have y := (B.pull (t.trans l)).get (i := fun i ↦ i.2) e
    have a := (j.pull t).eqFin x
    have b := (j.pull t).eqFin y
    refine ((b.conj a.neg).disj (b.neg.conj a)).iff fun i ↦ ?_
    simp only [C,Matrix.map_apply,incidence,of_apply,Int.coe_castRingHom]
    split_ifs <;> simp_all
  rw [Node.space,graph_tension]
  exact gradients _ _ _

theorem childCode {x : ∀ i, Node (G i) (k+1)} {c : ∀ i, Crop (x i)}
    (U : SP E fun i ↦ (x i).data) (C : SP E fun i ↦ (c i).data) :
    SP E fun i ↦ (c i).child.data :=
  U.fst.both ((compose (a := fun i ↦ (x i).f) (f := fun i ↦ (c i).keep)
    U.snd.fst C.fst).both C.snd)

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
