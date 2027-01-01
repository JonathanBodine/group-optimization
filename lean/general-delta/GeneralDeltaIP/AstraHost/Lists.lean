import GeneralDeltaIP.AstraHost.Assign

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Terminal lists of the resulting sites -/

variable {v m d : ℕ} {B : Board m}

def endpoints (T : Mat ℤ v 3) := Finset.univ.filter fun i ↦ ∃ j, T i j ≠ 0

theorem endpoints_eq (T : Mat ℤ v 3) : endpoints T =
    touches (T.col 0) ∪ touches (T.col 1) ∪ touches (T.col 2) := by
  ext i
  rw [Finset.mem_union,Finset.mem_union]
  have a (x : Fin v → ℤ) : i ∈ touches x ↔ x i ≠ 0 :=
    ⟨fun h ↦ (Finset.mem_filter.mp h).2,fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  rw [a,a,a,endpoints,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  exact ⟨by rintro ⟨j,e⟩; fin_cases j; exact .inl (.inl e); exact .inl (.inr e); exact .inr e,
    fun h ↦ h.elim (fun a ↦ a.elim (fun e ↦ ⟨0,e⟩) (fun e ↦ ⟨1,e⟩)) (fun e ↦ ⟨2,e⟩)⟩

theorem arity {T : Mat ℤ v 3} (shape : Shape T) (a : ∀ i, Arrow (T.col i)) :
    (endpoints T).card ≤ 3 := by
  rw [endpoints_eq]
  rcases shape with ⟨u,w⟩|⟨u,w,k,b,s,e⟩
  · rw [u,w,show touches (0 : Fin v → ℤ) = ∅ by simp [touches],Finset.union_empty,Finset.union_empty]
    by_cases z : T.col 0 = 0
    · rw [z]; simp [touches]
    obtain ⟨i,j,h,g⟩ := (a 0).oriented z
    rw [g,touches_edge h]
    exact Finset.card_le_two.trans (by decide)
  have nz : T.col 2 ≠ 0 := by
    intro h
    rw [h] at e
    have f := eq_neg_of_add_eq_zero_left e.symm
    apply k
    rw [f,← neg_smul]
    exact Dir.scale s.neg _
  exact (faces (a 0) (a 1) (a 2) u w nz isUnit_one s (by rw [one_smul,e])).le

theorem arrow_endpoints {T : Mat ℤ v 3} {x : Fin v → ℤ} (a : ∀ i, Arrow (T.col i))
    (r : RepresentsDir T x) : x = 0 ∨ ∃ i ∈ endpoints T, ∃ j ∈ endpoints T, x = edge i j := by
  by_cases z : x = 0
  · exact .inl z
  obtain ⟨k,h⟩ := r.resolve_left z
  obtain ⟨i,j,ne,e⟩ := ((a k).dir h).oriented z
  have sub : touches x ⊆ endpoints T := by
    rw [h.touches_eq]
    intro l hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,(Finset.mem_filter.mp hl).2⟩
  rw [e,touches_edge ne] at sub
  exact .inr ⟨i,sub (by simp),j,sub (by simp),e⟩

namespace Network.Valid

variable {N : Network B} (h : N.Valid)

include h in
theorem carries {x} (r : RepresentsDir B.H x) : Arrow (N.U *ᵥ x) := by
  rcases r with rfl|⟨j,a⟩
  · exact .inl (mulVec_zero _)
  exact Arrow.dir (.inr ⟨_,_,h.arcs j⟩) (a.map N.U)

include h in
theorem shape {T : Mat ℤ B.d 3} (s : Shape T) : Shape (N.U * T) := by
  rcases s with ⟨a,b⟩|⟨a,b,c,r,u,e⟩
  · left
    simp [col_mul_eq_mulVec_col,a,b]
  have f := qinj h.injective
  simp only [Shape,col_mul_eq_mulVec_col]
  exact .inr ⟨fun z ↦ a (f (z.trans (mulVec_zero _).symm)),
    fun z ↦ b (f (z.trans (mulVec_zero _).symm)),fun z ↦ c (Dir.before f z),
    r,u,by rw [e,mulVec_add,mulVec_smul]⟩

end Network.Valid

end GroupOptimization.GeneralDeltaIP.Astra.Host
