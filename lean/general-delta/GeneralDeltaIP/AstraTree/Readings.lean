import GeneralDeltaIP.AstraTree.Pad

/-! # Selecting independent readings on a projected space -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary Module
open scoped BigOperators

variable {n m W b c : ℕ} {L : Space n} {a : Vec ℚ n} {S A B C : Mask n}
  {x y z l u : Vec ℤ n} {Q : Mat ℤ m n}

variable {r t : ℕ} {P : Mat ℤ n r}

theorem Proj.known {v : Vec ℚ n} (h : v ∈ proj L S) : pad S v = v := by
  obtain ⟨_,_,rfl⟩ := mem_proj.mp h
  exact pad_twice _

theorem Detects.ker (h : Detects L S Q) :
    proj L S ⊓ LinearMap.ker (overQ Q).mulVecLin = sect L S := by
  ext x
  rw [Submodule.mem_inf, LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · rintro ⟨u,v⟩
    exact mem_sect.mpr ⟨(h x u).mp v, Proj.known u⟩
  intro he
  exact ⟨sect_le he,(h x (sect_le he)).mpr (mem_sect.mp he).1⟩

theorem detects_eq (h : Detects L S Q) (hx : Aff L a S (intVec ℚ x))
    (hy : Aff L a S (intVec ℚ y)) : Same L x y ↔ Q *ᵥ x = Q *ᵥ y := by
  rw [Same, ← h _ (hx.sub hy),mulVec_sub,cast_mulVec,cast_mulVec,sub_eq_zero,cast_inj]

theorem rank_read (h : Detects L S Q)
    (p : Cap.rowSpace Pᵀ = proj L S) :
    (overQ Q * overQ P).rank = cutOrder L S := by
  have t := finrank_map_add_finrank_inf_ker (proj L S) (overQ Q).mulVecLin
  rw [h.ker,← dims,add_left_inj] at t
  rw [Cap.rowSpace_eq_range] at p
  change LinearMap.range (overQ P).mulVecLin = proj L S at p
  unfold Matrix.rank
  rw [mulVecLin_mul,LinearMap.range_comp,p]
  exact t

def pick (h : Detects L S Q) (p : Cap.rowSpace Pᵀ = proj L S) :=
  Greedy.order (overQ Q * overQ P) ∅ (rank_read h p)

def rows (h : Detects L S Q) (p : Cap.rowSpace Pᵀ = proj L S) := Q.submatrix (pick h p) id

def Onto (L : Space n) (S : Mask n) (M : Mat ℤ t n) : Prop :=
  ∀ y : Vec ℚ t, ∃ x ∈ proj L S, overQ M *ᵥ x = y

theorem hits (h : Detects L S Q) (p : Cap.rowSpace Pᵀ = proj L S) :
    Onto L S (rows h p) := by
  let R := overQ Q * overQ P
  have hi : LinearIndependent ℚ (overQ (rows h p) * overQ P).row := by
    have e : overQ (rows h p) * overQ P = R.submatrix (pick h p) id := by
      rw [show R = _ from (rfl : R = overQ Q * overQ P),
        submatrix_mul _ _ _ id _ Function.bijective_id]
      rfl
    rw [e]
    exact (Greedy.order_spec _ _ (rank_read h p)).2
  intro y
  obtain ⟨w,hw⟩ := hi.mulVec_surjective y
  refine ⟨overQ P *ᵥ w,?_,by rw [mulVec_mulVec]; exact hw⟩
  rw [← p,Cap.rowSpace_eq_range]
  exact ⟨w,rfl⟩

theorem detects_rows (h : Detects L S Q) (p : Cap.rowSpace Pᵀ = proj L S) :
    Detects L S (rows h p) := by
  let A := rows h p
  have sub : sect L S ≤ proj L S ⊓ LinearMap.ker (overQ A).mulVecLin := by
    intro x hx
    have e := (h x (sect_le hx)).mpr (mem_sect.mp hx).1
    exact ⟨sect_le hx, show overQ A *ᵥ x = 0 from funext fun i ↦ congrFun e (pick h p i)⟩
  have full : (proj L S).map (overQ A).mulVecLin = ⊤ := by
    exact top_unique fun v _ ↦ hits h p v
  have dim := finrank_map_add_finrank_inf_ker (proj L S) (overQ A).mulVecLin
  rw [full, finrank_top,finrank_pi,Fintype.card_fin,← dims,add_right_inj] at dim
  have e := Submodule.eq_of_le_of_finrank_le sub dim.le
  intro x hx
  have s : x ∈ sect L S ↔ x ∈ L :=
    mem_sect.trans (and_iff_left (Proj.known hx))
  rw [← s,e,Submodule.mem_inf,LinearMap.mem_ker,mulVecLin_apply,and_iff_right hx]

theorem enumerate (h : Detects L S Q) (onto : Onto L S Q)
    (a : Vec ℚ n) (rhs : Vec ℚ m) :
    ∃ p, ∀ x, (Aff L a S x ∧ overQ Q *ᵥ x = rhs) ↔ x - p ∈ sect L S := by
  obtain ⟨w,hw,he⟩ := onto (rhs - overQ Q *ᵥ pad S a)
  let p := w + pad S a
  have hp : Aff L a S p := by simpa [Aff,p] using hw
  have eq : overQ Q *ᵥ p = rhs := by simp [p,mulVec_add,he]
  refine ⟨p,fun x ↦ ?_⟩
  rw [← h.ker,Submodule.mem_inf,LinearMap.mem_ker,mulVecLin_apply,mulVec_sub,eq,sub_eq_zero]
  exact and_congr ⟨fun k ↦ k.sub hp,fun k ↦ by simpa [Aff] using (proj L S).add_mem k hp⟩ Iff.rfl

end GroupOptimization.GeneralDeltaIP.Astra.Shore
