import GeneralDeltaChallenges.FlowLong
import GeneralDeltaIP.FlowRestrict.Data
import GeneralDeltaIP.FlowAtlas.Index
import GeneralDeltaIP.FlowRepair.Basic

/-! # Polynomially many guesses for the positive excess -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Long

open Finset GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
    {Ω : Type} {E : Env Ω} {src : Ω → Value} {e : Fin g ≃ G} {K : Ω → Instance G}

open Terrain.Sorted.Farm Graphic.Grid Flow.Tables.Instance

theorem multiple {s : ℕ} {z w : ℤ} (pos : 0 < z) (top : z ≤ s * w) (small : w ≤ 2*z) :
    ∃ k : Fin s, z ≤ (k.val + 1 : ℤ) * w ∧ (k.val + 1 : ℤ) * w ≤ 4 * z := by
  have ex : ∃ i : ℕ, z ≤ i * w := ⟨s,top⟩
  have h := Nat.find_spec ex
  have b := Nat.find_min' ex top
  generalize eq : Nat.find ex = j at h b
  cases j with
  | zero => simp at h; omega
  | succ l =>
    have prev : ¬ z ≤ l * w := Nat.find_min ex (show l < Nat.find ex by omega)
    refine ⟨⟨l,by omega⟩,by simpa using h,?_⟩
    change (l+1 : ℤ) * w ≤ _
    rw [add_mul,one_mul]
    omega

def count (J : Instance G) := (blocks (Atlas.widths J)).n * J.s

def time (J : Instance G) (j : Fin (count J)) : ℤ :=
  let a := (blocks (Atlas.widths J)).e (row j)
  max 1 (((col j).val + 1 : ℤ) * J.weight a.1 a.2)

omit [AddCommGroup G] in
theorem time_pos (J : Instance G) (j : Fin (count J)) : 0 < time J j :=
  lt_of_lt_of_le (by decide : (0:ℤ) < 1) (le_max_left ..)

theorem guesses (ok : J.Ready r) {y : J.Word} (opt : J.optimal y)
    (large : 2 * J.q.R ≤ J.excess y) :
    ∃ j, J.excess y ≤ time J j ∧ time J j ≤ 4 * J.excess y := by
  let w := fun i ↦ J.weight i (y i)
  have nn (i) : 0 ≤ w i := weight_nonneg ok _ _
  have pos := ok.gap y opt.1
  have bal : J.effect y = 0 := by rw [effect_eq,opt.1.1,sub_self]
  have cost : ∑ i, w i = J.excess y + 2 * J.q.R := by
    simp only [w,Instance.weight,sum_add_distrib,← Finset.mul_sum,ok.quoted.budget]
    rw [← expense_eq bal]
    rfl
  have lb : J.excess y ≤ ∑ i, w i := by have := budget_nonneg ok; omega
  have nonempty : (univ : Finset (Fin J.s)).Nonempty := by
    by_contra bad
    rw [not_nonempty_iff_eq_empty.mp bad,sum_empty] at lb
    omega
  obtain ⟨i,hi,big⟩ := exists_max_image univ w nonempty
  have le := single_le_sum (s := univ) (f := w) (fun j _ ↦ nn j) hi
  have top : J.excess y ≤ J.s * w i :=
    lb.trans (by simpa using sum_le_sum big)
  obtain ⟨k,h,b⟩ := multiple pos top (show w i ≤ 2 * J.excess y by omega)
  let v : Index (Atlas.widths J) := ⟨i,y i⟩
  refine ⟨Graphic.Grid.pack ((blocks (Atlas.widths J)).e.symm v) k,?_⟩
  unfold time
  rw [row_pack,col_pack,Equiv.apply_symm_apply]
  exact ⟨h.trans (le_max_right ..),max_le (by omega) b⟩

open private locate from GeneralDeltaIP.FarmLP.Numbering

omit [AddCommGroup G] in
theorem timeCode (data : SP E (fun i ↦ (K i).input e)) :
    SP E (fun i ↦ .integerVector (time (K i))) := by
  have w := Atlas.widthsCode data
  have len := totalCode w
  refine (len.mul w.len).vector fun D l j ↦ ?_
  have p := (len.pull l).gridRow (w.len.pull l) j
  have q := (w.len.pull l).unpackVertex (len.pull l) j
  obtain ⟨a,b⟩ := locate (t := fun i ↦ row i.2) (w.pull l) p
  have z := Limit.weightCode (K := fun i : Steps (fun i ↦ count (K i)) ↦ K i.1)
    (data.pull l) a b
  exact ((Run.oneQ D).maxQ ((q.castQ.addQ (Run.oneQ D)).mulQ z)).congr
    fun _ ↦ by simp [time]; rfl

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Long
