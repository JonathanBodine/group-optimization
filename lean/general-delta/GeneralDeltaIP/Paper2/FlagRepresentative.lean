import GeneralDeltaIP.Paper2.FlagImage

/-! # Sparse search representatives suffice at every triangular pivot -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag

open Matrix Module Saturation Cap GroupConstrainedIP Finset Polyhedra
open scoped Classical

variable {h k r n D : ℕ} {X Y : Submodule ℚ (Fin n → ℚ)}

namespace Frame

variable (F : Frame X Y h k r)

theorem first {y} (hy : y ∈ Y) (whole : Whole y) :
    ∃ w z, Counts w (F.A.s-1) ∧ Whole (F.candidate w z) ∧
      F.increment w z = F.coord y := by
  obtain ⟨v,rfl⟩ := whole
  let x := intVec ℚ v
  let u := v ∘ F.A.I
  obtain ⟨w,hw,he,_⟩ := compress F.A.label u
  rw [F.A.card] at hw
  have h : Whole (x - F.A.lift (u-w)) :=
    Whole.sub ⟨v,rfl⟩ (F.A.integral (by rw [map_sub,he,sub_self]))
  have e : x - F.A.lift (u-w) = F.A.lift w + F.coord x ᵥ* F.T := by
    rw [F.A.lift_sub,show F.A.lift u = F.base x from rfl]
    have eq := F.decompose (show x ∈ Y from hy)
    have e' : x - F.base x = F.coord x ᵥ* F.T :=
      sub_eq_iff_eq_add'.mpr eq.symm
    rw [← e']
    abel
  rw [e] at h
  obtain ⟨v',hv'⟩ := h
  let z := fun j ↦ v' (F.col j) - ⌊F.A.lift w (F.col j)⌋
  have hz : F.increment w z = F.coord x := by
    ext j
    have hr := congrFun hv' (F.col j)
    rw [Pi.add_apply,F.tail_read] at hr
    change (v' (F.col j) : ℚ) = _ at hr
    rw [increment,Int.fract]
    simp only [z,Int.cast_sub,hr]
    ring
  refine ⟨w,z,hw,?_,hz⟩
  rw [candidate,hz]
  exact ⟨v',hv'⟩

theorem shorten {i : Fin r} {y} (hy : y ∈ Y) (whole : Whole y) (lead : F.Leads i y) :
    ∃ w z, Counts w (F.A.s-1) ∧ Counts z F.B.s ∧ Whole (F.candidate w z) ∧
      F.Leads i (F.candidate w z) ∧ F.increment w z i ≤ F.coord y i := by
  obtain ⟨w,z,hw,hz,he⟩ := F.first hy whole
  have init (j) (hj : j < i) :
      z j = 0 ∧ Int.fract (F.A.lift w (F.col j)) = 0 := by
    have e := (congrFun he j).trans (lead.1 j hj)
    rw [increment,sub_eq_zero] at e
    have a : (0 : ℚ) ≤ z j := e.symm ▸ Int.fract_nonneg _
    have b : (z j : ℚ) < 1 := by rw [e]; exact Int.fract_lt_one _
    have a' : 0 ≤ z j := by exact_mod_cast a
    have b' : z j < 1 := by exact_mod_cast b
    have eq : z j = 0 := by omega
    exact ⟨eq,by rw [← e,eq,Int.cast_zero]⟩
  have pos : 0 < z i := by
    have a : 0 < F.increment w z i := by rw [he]; exact lead.2
    have b := (Int.fract_nonneg _).trans_lt (sub_pos.mp a)
    exact_mod_cast b
  let u : Fin r → ℤ := Pi.single i 1
  obtain ⟨v,hv,ev,le⟩ := compress F.charge (z-u)
  rw [F.B.card] at hv
  have mass : Counts (u+v) F.B.s := by
    have x := hv.add_one i
    rw [Nat.sub_add_cancel F.B.pos] at x
    exact x
  have eq : F.charge z = F.charge (u+v) := by
    rw [map_add,ev,map_sub,add_sub_cancel]
  refine ⟨w,u+v,hw,mass,F.change_second _ _ _ eq hz,?_,?_⟩
  · rw [Leads,F.coord_candidate]
    constructor
    · intro j hj
      obtain ⟨a,b⟩ := init j hj
      have ej : (z-u) j = 0 := by simp [u,a,Pi.single_apply,hj.ne]
      have val := le j (by rw [ej])
      rw [ej] at val
      have zero := le_antisymm val (hv.nonneg j)
      simp [increment,u,b,zero,Pi.single_apply,hj.ne]
    · apply sub_pos.mpr
      refine (Int.fract_lt_one _).trans_le ?_
      have a : 1 ≤ (u+v) i := by simp [u,hv.nonneg i]
      exact_mod_cast a
  · rw [← he,increment,increment]
    refine sub_le_sub ?_ le_rfl
    have b := le i (by simp [u]; omega)
    simp only [Pi.sub_apply,u,Pi.single_eq_same] at b
    have a : (u+v) i ≤ z i := by simp [u]; omega
    exact_mod_cast a

end Frame
end GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag
