import GeneralDeltaIP.AstraHost.Origin
import GeneralDeltaChallenges.AstraHostNetwork

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Directed edges and triples -/

variable {m n : ℕ} {x y z : Fin m → ℤ} {a b c d : Fin m}

def touches (x : Fin m → ℤ) := Finset.univ.filter fun i ↦ x i ≠ 0

theorem flip (a b : Fin m) : -edge a b = edge b a := neg_sub _ _

theorem Arrow.dir (h : Arrow x) (e : Dir y x) : Arrow y := by
  rcases e with rfl|rfl
  · exact h
  rcases h with rfl|⟨i,j,rfl⟩
  · exact .inl neg_zero
  exact .inr ⟨_,_,flip _ _⟩

theorem Arrow.oriented (h : Arrow x) (ne : x ≠ 0) :
    ∃ i j, i ≠ j ∧ x = edge i j := by
  obtain ⟨i,j,rfl⟩ := h.resolve_left ne
  exact ⟨i,j,fun e ↦ ne (by rw [e,edge,sub_self]),rfl⟩

theorem Arrow.small (h : Arrow x) (i) : |x i| ≤ 1 := by
  rcases h with rfl|⟨a,b,rfl⟩
  · simp
  simp [edge,Pi.single_apply]
  split_ifs <;> norm_num

theorem Arrow.pos (h : Arrow x) {i j} (hi : 0 < x i) (hj : 0 < x j) : i = j := by
  rcases h with rfl|⟨a,b,rfl⟩
  · simp at hi
  simp [edge,Pi.single_apply] at hi hj
  split_ifs at hi hj <;> omega

theorem edge_pos (ne : a ≠ b) : edge a b c = 1 ↔ c = a := by
  simp [edge,Pi.single_apply]
  split_ifs <;> simp_all

theorem edge_neg (ne : a ≠ b) : edge a b c = -1 ↔ c = b := by
  rw [← edge_pos ne.symm,← flip,Pi.neg_apply,neg_eq_iff_eq_neg,neg_neg]

theorem edge_eq (ne : a ≠ b) (h : edge a b = edge c d) : a = c ∧ b = d := by
  have k : c ≠ d := by
    intro eq
    have t := (edge_pos ne).mpr (rfl : a = a)
    rw [h,eq,edge,sub_self] at t
    exact zero_ne_one t
  exact ⟨(edge_pos k).mp (by rw [← h];exact (edge_pos ne).mpr rfl),
    (edge_neg k).mp (by rw [← h];exact (edge_neg ne).mpr rfl)⟩

theorem meet (p : a ≠ b) (q : c ≠ d) (h : Arrow (edge a b - edge c d)) :
    a = c ∨ b = d := by
  by_contra bad
  obtain ⟨ac,bd⟩ := not_or.mp bad
  have u : edge a b a = 1 := (edge_pos p).mpr rfl
  have w : edge c d d = -1 := (edge_neg q).mpr rfl
  have v : edge c d a ≤ 0 := by simp [edge,ac,Pi.single_apply]; split <;> omega
  have r : 0 ≤ edge a b d := by simp [edge,Ne.symm bd,Pi.single_apply]; split <;> omega
  have e := h.pos (i := a) (j := d) (by rw [Pi.sub_apply]; omega) (by rw [Pi.sub_apply]; omega)
  have z := abs_le.mp (h.small a)
  rw [Pi.sub_apply,u,e,w] at z
  omega

theorem Dir.touches_eq (h : Dir x y) : touches x = touches y := by
  rcases h with rfl|rfl
  · rfl
  simp [touches]

theorem touches_edge (ne : a ≠ b) : touches (edge a b) = {a,b} := by
  ext i
  simp [touches,edge,Pi.single_apply]
  split_ifs <;> simp_all

theorem three_vertices (hx : Arrow x) (hy : Arrow y) (hz : Arrow (x-y))
    (u : x ≠ 0) (v : y ≠ 0) (w : x-y ≠ 0) :
    (touches x ∪ touches y ∪ touches (x-y)).card = 3 := by
  obtain ⟨a,b,ab,rfl⟩ := hx.oriented u
  obtain ⟨c,d,cd,rfl⟩ := hy.oriented v
  rcases meet ab cd hz with rfl|rfl
  · have bd : b ≠ d := by intro e; exact w (by rw [e,sub_self])
    have eq : edge a b - edge a d = edge d b := by unfold edge; abel
    rw [eq,touches_edge ab,touches_edge cd,touches_edge bd.symm,
      show ({a,b} ∪ {a,d} ∪ {d,b} : Finset _) = {a,b,d} by ext; simp]
    simp [ab,cd,bd]
  have ac : a ≠ c := by intro e; exact w (by rw [e,sub_self])
  have eq : edge a b - edge c b = edge a c := by unfold edge; abel
  rw [eq,touches_edge ab,touches_edge cd,touches_edge ac,
    show ({a,b} ∪ {c,b} ∪ {a,c} : Finset _) = {a,c,b} by ext; simp; tauto]
  simp [ab,cd,ac]

end GroupOptimization.GeneralDeltaIP.Astra.Host
