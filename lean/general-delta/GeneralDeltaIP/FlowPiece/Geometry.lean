import GeneralDeltaIP.FlowPiece.Masks
import GeneralDeltaIP.FlowRepair.Basic

/-! # The common correction on every cheap supported step -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Atlas

open Finset GainGraphs GroupSFM GroupSFM.Machine ResiduePatterns
open scoped Classical

variable {G : Type} [AddCommGroup G] {n r g P M B : ℕ}
  {J : Instance G} {E : Type} {R : J.Roots E} {A : Atlas J.n G}
  {b : ℚ} {H : AddSubgroup G}
  {o x y z : State (Fin J.n)} {X Y : Finset (State (Fin J.n))}

theorem transfer_cases {x : Triple} (h : x ∈ UnitTransferOrZero) :
    x = 0 ∨ ∃ a b, a ≠ b ∧ x = rootKey a b := by
  have sum : x 0 + x 1 + x 2 = 0 := h.1
  have h0 := abs_le.mp (h.2 0)
  have h1 := abs_le.mp (h.2 1)
  have h2 := abs_le.mp (h.2 2)
  by_cases z : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0
  · left
    funext k
    fin_cases k <;> simp [z]
  right
  have poss : (x 0 = 1 ∧ x 1 = -1) ∨ (x 0 = 1 ∧ x 2 = -1) ∨
      (x 1 = 1 ∧ x 0 = -1) ∨ (x 1 = 1 ∧ x 2 = -1) ∨
      (x 2 = 1 ∧ x 0 = -1) ∨ (x 2 = 1 ∧ x 1 = -1) := by omega
  rcases poss with h|h|h|h|h|h
  · refine ⟨0,1,by decide,?_⟩
    funext k; fin_cases k <;> norm_num [rootKey] <;> omega
  · refine ⟨0,2,by decide,?_⟩
    funext k; fin_cases k <;> norm_num [rootKey] <;> omega
  · refine ⟨1,0,by decide,?_⟩
    funext k; fin_cases k <;> norm_num [rootKey] <;> omega
  · refine ⟨1,2,by decide,?_⟩
    funext k; fin_cases k <;> norm_num [rootKey] <;> omega
  · refine ⟨2,0,by decide,?_⟩
    funext k; fin_cases k <;> norm_num [rootKey] <;> omega
  refine ⟨2,1,by decide,?_⟩
  funext k; fin_cases k <;> norm_num [rootKey] <;> omega

variable {σ : G}

private theorem cheap_arc (pos : 0 < b) (u : E) (a : Bool)
    (ht : A.Fresh X Y (R.dart u).tail.1) (hh : A.Fresh X Y (R.dart u).head.1)
    (cost : (R.w u : ℚ) ≤ b/32) : A.len R b (u,a) ≤ 1/4 := by
  have le : (R.w u : ℚ) / b ≤ 1/32 := (div_le_iff₀ pos).mpr (by linarith)
  have end1 := ht.2.2 (!(R.dart u).tail.2)
  have end2 := hh.2.2 (R.dart u).head.2
  cases a <;> simp [len,Instance.Roots.graph,gainLift,mate] <;> linarith

private theorem arc_correction (good : A.Good R H b P M B) (pos : 0 < b)
    (near : X \ Y ⊆ A.close o) (hs : A.SumTag o (X \ Y) σ) (u : E)
    (pk : R.plus u ∈ A.mask X Y (J.A (R.table u)))
    (mk : R.minus u ∈ A.mask X Y (J.A (R.table u)))
    (cost : (R.w u : ℚ) ≤ b/32) :
    R.gain u - correction (A.potential o (X \ Y) σ) σ (R.dart u).val ∈ H := by
  obtain ⟨ht,hh,ok⟩ := align (R.atPlus u) (R.atMinus u) pk mk
  have t := Fresh.either (x := (R.dart u).tail) ht
  have h := Fresh.either (x := (R.dart u).head) hh
  rw [eval_dart]
  by_cases use : Paired (X \ Y) ∨ ((R.dart u).tail ∈ X \ Y ∧ (R.dart u).head ∈ X \ Y)
  · exact compare good (u,true)
      (round_signed good near hs t (use.elim Or.inr (fun e ↦ Or.inl e.1)))
      (round_signed good near hs h (use.elim Or.inr (fun e ↦ Or.inl e.2)))
      (cheap_arc pos u true ht hh cost)
  have nt : mate (R.dart u).tail ∈ X \ Y := t.resolve_left fun a ↦
    use (ok.imp_right fun eq ↦ ⟨a,eq.mp a⟩)
  have nh : mate (R.dart u).head ∈ X \ Y := h.resolve_left fun a ↦
    use (ok.imp_right fun eq ↦ ⟨eq.mpr a,a⟩)
  have back := compare good (u,false)
    (round_signed good near hs (Or.inl nh) (Or.inl nh))
    (round_signed good near hs (Or.inl nt) (Or.inl nt))
    (cheap_arc pos u false ht hh cost)
  simp only [Instance.Roots.graph,gainLift,Bool.false_eq_true,ite_false] at back
  rw [signed_mate,signed_mate,sub_sub_sub_cancel_left] at back
  exact back

theorem pieceData (ready : J.Ready r) (full : R.Full) (good : A.Good R H b P M B)
    (pos : 0 < b) (near : X \ Y ⊆ A.close o) (hs : A.SumTag o (X \ Y) σ) :
    A.PieceData R H b X Y (A.potential o (X \ Y) σ) σ (fun i ↦ A.mask X Y (J.A i)) := by
  refine ⟨fun _ _ ↦ slots,fun u ↦ slots_cover u,?_⟩
  intro τ le i hi j frozen cost step
  rcases transfer_cases step with z|⟨a,c,ne,m⟩
  · have mem : J.shift i j ∈ H := by
      by_contra no
      apply (mem_sdiff.mp hi).2
      apply mem_filter.mpr
      refine ⟨mem_univ _,j,z,no,?_⟩
      rw [← Instance.reduced_base z]
      have red := (Int.cast_le (R := ℚ)).mpr (Instance.reduced_le ready i j)
      linarith
    simpa [Instance.contrib,z,Instance.emit_zero,correction] using mem
  have ka : a ∈ A.mask X Y (J.A i) := by
    by_contra h
    have := frozen a h
    simp [m,rootKey,ne] at this
  have kc : c ∈ A.mask X Y (J.A i) := by
    by_contra h
    have := frozen c h
    simp [m,rootKey,ne.symm] at this
  obtain ⟨u,rfl,eq,rfl,rfl⟩ := full i j a c ne m
  obtain rfl := Fin.ext eq
  rw [R.contrib_eq]
  exact arc_correction good pos near hs u ka kc cost

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Atlas
