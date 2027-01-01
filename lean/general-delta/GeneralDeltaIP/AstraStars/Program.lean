import GeneralDeltaIP.AstraStars.Family

/-! # A single integer program, independent of all defect and support bounds -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Stars

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading GroupSFM GroupSFM.Machine GroupConstrainedIP IP StarRepair Subdivision Actual
open scoped Classical


open GroupConstrainedIP.Certificates TrimodularIP.Program

structure Input where
  N : ℕ
  m : ℕ
  r : ℕ
  b : ℕ
  d : ℕ
  H : Matrix (Fin r) (Fin N) ℤ
  a : Fin N → Fin m
  z : Fin N → Fin m
  B : Fin b → Fractions N
  full : LinearIndependent ℚ (overQ H).row
  support : allowed d H a z B


def Input.size (I : Input) := I.N + I.m + I.r + I.b
def Input.src (I : Input) := problem I.H I.a I.z I.B
def Input.accept (I : Input) := accepts 200009 I.d I.H I.a I.z I.B


theorem Input.words :
    Time (Input.size) (fun I ↦ I.src.words) := by
  have n : Time (Input.size) Input.N :=
    Small.base.mono fun i ↦ by unfold Input.size; omega
  have v : Time (Input.size) Input.m :=
    Small.base.mono fun i ↦ by unfold Input.size; omega
  have r : Time (Input.size) Input.r :=
    Small.base.mono fun i ↦ by unfold Input.size; omega
  have b : Time (Input.size) Input.b :=
    Small.base.mono fun i ↦ by unfold Input.size; omega
  have row := (n.add n).add (.const 1)
  have matrix := ((r.mul row).add r).add (.const 1)
  have pair := ((labelWords Input.a n v).add (labelWords Input.z n v)).add (.const 1)
  have data := ((v.add (.const 1)).add ((matrix.add pair).add (.const 1))).add (.const 1)
  have relations := ((b.mul ((row.add row).add (.const 1))).add b).add (.const 1)
  simp only [Input.src,problem,StarCode.pack,listData,Value.integerMatrix,Value.fractions,
    Value.words,Value.integerVector,Value.rats_words,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul]
  exact (data.add relations).add (.const 1)


private theorem positive {Ω : Type} {E : Env Ω} {I : Ω → Input}
    (arg : Act E (fun i ↦ (I i).src)) (pos : ∀ i, 0 < (I i).r) :
    Computes E (fun i ↦ (I i).accept) := by
  let _ : ∀ i, Nonempty (Fin (I i).m) :=
    fun i ↦ vertexPositive (I i).H (I i).a (I i).full (pos i)
  have seed := eqSeed arg.fst.snd.fst (fun i ↦ (I i).full) pos
  refine Core.chooseAct seed arg fun F data ↦ ?_

  exact positive_code data (fun i ↦ (I i).full) (fun i ↦ (I i).support) pos

theorem uniformLift : UniformLift := by
  refine ⟨200009,by decide,?_⟩
  let Ω := Input
  let E := make (Input.size) Input.src Input.words
  have arg : Act E Input.src := Act.arg _ rfl
  let C := fun i : Ω ↦ i.r = 0
  have proc : Computes E Input.accept := by
    have mat := arg.fst.snd.fst
    refine branchAct (C := C) mat.len.empty ?_ ?_
    · exact ⟨_,actOn (mat.pair mat) C,fun i ↦
        emptyLift i.val.H i.val.a i.val.z i.val.B i.property⟩
    exact positive (I := fun i : {i // ¬ C i} ↦ i.val)
      (actOn arg (fun i ↦ ¬ C i)) (fun i ↦ Nat.pos_of_ne_zero i.property)
  obtain ⟨_,data,ok⟩ := proc
  obtain ⟨q,f,g,run⟩ := Act.finish (N := Input.size) (src := Input.src)
    (h := Input.words) (accept := Input.accept) data ok
  exact ⟨q,f,g,fun {_ _ _ _ d} H a z B full good ↦
    run ⟨_,_,_,_,d,H,a,z,B,full,good⟩⟩


end GroupOptimization.GeneralDeltaIP.Astra.Stars
