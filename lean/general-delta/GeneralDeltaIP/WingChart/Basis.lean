import GeneralDeltaIP.WingChart.Basic

/-! # Exchanging a private coordinate

The old pivot row adjusts the new coordinate without changing any
other retained slot. A private word vanishing on those retained slots
is a multiple of that row, hence is detected by the new coordinate.
-/

namespace GroupOptimization.GeneralDeltaIP.Wing.Exchange

open Function Block
open scoped Classical

variable {ι : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)} {D : Set ι}
    {P : Chart U D} {i e : ι}

theorem away {j : ι} (hi : i ∈ P.slots) (hj : j ∈ P.slots \ {i}) :
    P.row i j = 0 := by
  rw [P.entry i hi j hj.1,ite_eq_right (Ne.symm hj.2)]

theorem add_support {x y : ι → ZMod 2} (hx : support x ⊆ D) (hy : support y ⊆ D)
    (a : ZMod 2) : support (x + a • y) ⊆ D := by
  intro j ne
  by_contra out
  have xj : x j = 0 := by_contra fun hn ↦ out (hx hn)
  have yj : y j = 0 := by_contra fun hn ↦ out (hy hn)
  exact ne (by simp [xj,yj])

private theorem detect (hi : i ∈ P.slots) (hit : P.row i e = 1)
    {x : ι → ZMod 2} (hx : x ∈ U) (sub : support x ⊆ D)
    (zero : ∀ j ∈ P.slots \ {i}, x j = 0) (he : x e = 0) : x = 0 := by
  have eq : x = x i • P.row i := by
    refine (P.basis x).unique ⟨hx,sub,fun _ _ ↦ rfl⟩
      ⟨U.smul_mem _ (P.mem i hi),?_,?_⟩
    · intro j ne
      exact P.supp i hi (show P.row i j ≠ 0 from fun hz ↦ ne (by simp [hz]))
    intro j hj
    by_cases same : j = i
    · subst j
      simp [P.entry i hi i hi]
    have mem : j ∈ P.slots \ {i} := ⟨hj.2,same⟩
    simp [away hi mem,zero _ mem]
  have xi : x i = 0 := by simpa [he,hit] using (congrFun eq e).symm
  exact eq.trans (by rw [xi,zero_smul])

theorem basis (hi : i ∈ P.slots) (he : e ∈ D) (hit : P.row i e = 1) :
    Private U D (insert e (P.slots \ {i})) := by
  intro x
  obtain ⟨z,⟨hz,sub,eq⟩,_⟩ := P.basis x
  let y := z + (x e - z e) • P.row i
  have mem : y ∈ U := U.add_mem hz (U.smul_mem _ (P.mem i hi))
  have supp : support y ⊆ D := add_support sub (P.supp i hi) _
  have read (j) (hj : j ∈ D ∩ insert e (P.slots \ {i})) : y j = x j := by
    rcases hj.2 with rfl | old
    · simp [y,hit]
    simp [y,away hi old,eq j ⟨hj.1,old.1⟩]
  refine ⟨y,⟨mem,supp,read⟩,?_⟩
  rintro w ⟨hw,sw,ew⟩
  have agree (j) (hj : j ∈ D ∩ insert e (P.slots \ {i})) : (w - y) j = 0 :=
    sub_eq_zero.mpr ((ew j hj).trans (read j hj).symm)
  refine sub_eq_zero.mp (detect hi hit (U.sub_mem hw mem) ?_ (fun j hj ↦
    agree j ⟨P.inside hj.1,Or.inr hj⟩) (agree e ⟨he,Or.inl rfl⟩))
  simpa only [neg_one_smul,sub_eq_add_neg] using add_support sw supp (-1)

end GroupOptimization.GeneralDeltaIP.Wing.Exchange
