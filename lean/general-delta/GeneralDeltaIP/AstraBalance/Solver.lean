import GeneralDeltaChallenges.AstraBalance
import GeneralDeltaIP.AstraBalance.Scale

/-! # Theorem 16.2. First test for empty tables -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Balance

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset FlowPrivate Terminals Flow.Tables

open Certificates TrimodularIP.Program

namespace Input

variable (J : Input)


theorem menu_words : (menus J.T J.L.e).words ≤
    (∑ i, (J.T i).size) * (J.L.m + 12) + J.s + J.s + 1 := by
  rw [menus,Value.words,sum_mul]
  conv_rhs => rw [show (∑ i, (J.T i).size * (J.L.m + 12)) + J.s =
    ∑ i, ((J.T i).size * (J.L.m + 12) + 1) by simp [sum_add_distrib]]
  refine Nat.add_le_add_right (Nat.add_le_add_right (sum_le_sum fun i _ ↦ ?_) _) _
  rw [Menu.input,Value.words]
  have le (j) : (Value.pair (.integerVector ((J.T i).q j))
      (.pair (.groupIndex J.L.e ((J.T i).h j)) (.rat ((J.T i).c j)))).words ≤ J.L.m + 10 := by
    have h := (J.L.e.symm ((J.T i).h j)).isLt
    simp only [Value.integerVector,Value.words,Value.rats_words,Value.groupIndex]
    omega
  have h := sum_le_sum (s := univ) fun j _ ↦ le j
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  rw [Nat.mul_add] at h ⊢
  omega

theorem path_words : (paths J.A).words =
    J.s * (3*(J.n + J.n + 1) + 3 + 1) + J.s + 1 := by
  simp only [paths,Value.words,Value.integerMatrix,Value.integerVector,Value.rats_words,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

theorem words {Ω : Type} {N : Ω → ℕ} {A : Ω → Input}
    (h : Time N (fun i ↦ (A i).size)) : Time N (fun i ↦ (A i).input.words) := by
  have n : Time N (fun i ↦ (A i).n) := h.mono fun i ↦ by unfold size; omega
  have s : Time N (fun i ↦ (A i).s) := h.mono fun i ↦ by unfold size; omega
  have m : Time N (fun i ↦ (A i).L.m) := h.mono fun i ↦ by unfold size; omega
  have t : Time N (fun i ↦ ∑ j, ((A i).T j).size) := h.mono fun i ↦ by unfold size; omega
  have grp := (((m.mul (((m.mul m).add m).add (.const 1))).add m).add (.const 1)).add
    (m.add (.const 3))
  have xy := (n.add n).add (.const 1)
  have path := ((s.mul ((((Small.const 3).mul xy).add (.const 3)).add (.const 1))).add s).add (.const 1)
  have menu := (((t.mul (m.add (.const 12))).add s).add s).add (.const 1)
  refine ((((grp.add path).add menu).add xy).add (.const 20)).mono fun i ↦ ?_
  have a := (A i).menu_words
  have b := (A i).path_words
  have c := labelWords (A i).L
  simp only [input,Value.words,Value.integerVector,Value.rats_words]
  omega

theorem solve {Ω : Type} {E : Env Ω} {A : Ω → Input} {p g : ℕ}
    (ok : ∀ i, (A i).suitable p g) (arg : Act E (fun i ↦ (A i).input)) :
    Computes E (fun i ↦ (A i).reply) := by
  let C := fun i ↦ (A i).live
  have check : Act E (fun i ↦ .bit (decide (C i))) := by
    refine mapAct arg.fst arg.snd.snd.snd.fst fun _ a ↦ ?_
    refine (a.len.all (R := fun i j ↦ 0 < ((A i).T j).size) ?_).iff fun _ ↦ Iff.rfl
    exact fun F l j ↦ (Run.zero F).lt ((a.pull l).get (i := fun i ↦ i.2) j).len
  refine branchAct (C := C) check ?_ ?_
  · let U := fun i : {i // C i} ↦ (A i.1).task i.2
    have x : Act (E.on C) (fun i ↦ (U i).input) := actOn arg C
    have z := mapAct x.fst x fun _ a ↦ scaleCode (J := U) g a
    obtain ⟨y,t,h⟩ := Paper.S6.Balance.execute (J := fun i ↦ scaled (U i) g)
      (fun i ↦ Balance.suitable (ok i.1) i.2) z
    exact ⟨y,t,fun i ↦ .inr (recover (J := U i) (g := g) (h i))⟩
  have f := (actOn arg.fst.fst (fun i ↦ ¬ C i)).bool false
  refine ⟨_,f.pair f,fun i ↦ .inl ⟨rfl,?_⟩⟩
  rintro ⟨x⟩
  exact i.2 fun j ↦ Nat.zero_lt_of_lt (x j).isLt

end Input

theorem balances : Balances := by
  intro p g
  by_contra h
  push Not at h
  let Ω := ICode × ℕ × ℕ
  choose J ok bad using fun i : Ω ↦ h i.1 i.2.1 i.2.2
  let N := fun i ↦ (J i).size
  let src := fun i ↦ (J i).input
  have w : Time N (fun i ↦ (src i).words) := Input.words (A := J) Small.base
  let E := make N src w
  have a : Act E src := Act.arg _ rfl
  obtain ⟨y,v,c⟩ := Input.solve ok a
  obtain ⟨q,d,e,r⟩ := Act.finish (N := N) (src := src) (h := w)
    (accept := fun i ↦ (J i).reply) v c
  exact bad (q,d,e) (r (q,d,e))

end GroupOptimization.GeneralDeltaIP.Astra.Balance
