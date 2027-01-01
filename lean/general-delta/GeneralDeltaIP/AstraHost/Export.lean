import GeneralDeltaIP.AstraHost.Sites

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Preservation of circuit exports -/

namespace Stage

variable (S : Stage)

theorem past (j) : S.owner (S.first j) ≠ S.star ↔ S.survives j := by
  by_cases h : S.keep (S.C.owner j)
  · simp [survives,owner,first,label,h,star,Fin.ext_iff]
    omega
  simp [survives,owner,first,label,h]

theorem new (j) : S.owner (S.fresh j) = S.star := by simp [owner,fresh]

theorem at_star {j} (g : S.owner j = S.star) :
    S.P.col j = (slots S.D.s * S.channel).col j := by
  have proxy : S.D.R * S.moving = slots S.D.s * (S.D.proj * S.moving) := by
    have h := S.move_zero
    rw [Shore.O,Matrix.sub_mul,Matrix.mul_assoc (slots _),sub_eq_zero] at h
    exact h
  have x : S.D.R * S.X = slots S.D.s * (S.D.proj * S.X) := by
    have h := S.shore.o_zero
    rw [Shore.O,Matrix.sub_mul,Matrix.mul_assoc (slots _),sub_eq_zero] at h
    exact h
  induction j using Fin.addCases with
  | left j =>
    have no : ¬ S.survives j := fun h ↦ ((S.past j).mpr h) g
    rw [P,channel,col_mul_eq_mulVec_col,col_mul_eq_mulVec_col,
      cjoin_col_left,cjoin_col_left,← S.move_no no,
      ← col_mul_eq_mulVec_col,← col_mul_eq_mulVec_col,proxy]
  | right j =>
    rw [P,channel,col_mul_eq_mulVec_col,col_mul_eq_mulVec_col,cjoin_col_right,cjoin_col_right,
      ← col_mul_eq_mulVec_col,← col_mul_eq_mulVec_col,x]

theorem output {z} (h : Circuits.Circuit (Circuits.null S.M) z) {j} (hj : z j ≠ 0) :
    RepresentsDir (S.T (S.owner j)) (S.P *ᵥ z) := by
  have support (l) (hl : z l ≠ 0) : S.owner j = S.owner l :=
    confine (owner := S.owner) (row := S.owner ∘ S.pivot) S.locality h hj hl
  by_cases a : S.owner j = S.star
  · have eq := sum_equal (z := z) fun l hl ↦ S.at_star ((support l hl).symm.trans a)
    rw [a,eq,← mulVec_mulVec]
    have s : S.T S.star = S.merged := by simp [T,star]
    rw [s]
    exact S.merged_reads (protected_export S.small ⟨_,S.munit⟩ S.protectedStack _ h)
  have miss (l) (hl : z l ≠ 0) : S.owner l ≠ S.star :=
    fun e ↦ a ((support l hl).trans e)
  have zero : z ∘ Fin.natAdd S.C.e = (0 : Fin S.Yᶜ.card → ℤ) :=
    funext fun i ↦ not_not.mp fun hl ↦ miss (S.fresh i) hl (S.new i)
  have vanish (i) (hi : z (S.first i) ≠ 0) : (S.D.Q * S.C.P).col i = 0 :=
    S.keep_zero ((S.past i).mp (miss _ hi))
  induction j using Fin.addCases with
  | right i => exact (a (S.new i)).elim
  | left j =>
    have old := restrict_old (M := S.C.M) (B := S.D.Q * S.C.P) (C := S.D.Q * S.X) S.mtu h hj vanish
    have rep := S.valid.exports _ old j hj
    have keep : S.keep (S.C.owner j) := (S.past _).mp a
    have eq : S.T (S.owner (S.first j)) = S.D.R * S.C.T (S.C.owner j) := by
      simp [owner,first,label,keep,T,tag]
    rw [eq,P,← mulVec_mulVec,cjoin_vec,zero,mulVec_zero,add_zero]
    exact rep.map S.D.R

theorem valid_next : S.next.Valid where
  tu := S.mtu
  units := S.munit
  clear := S.clear
  localRows := S.locality
  marked := S.marked
  shape := S.triangle
  exports _ h _ hj := S.output h hj

end Stage

end GroupOptimization.GeneralDeltaIP.Astra.Host
