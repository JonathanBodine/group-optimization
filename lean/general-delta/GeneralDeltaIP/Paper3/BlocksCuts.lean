import GeneralDeltaIP.Paper3.BlocksRectangle
import GeneralDeltaIP.Paper3.BlocksTags

/-!
# Every off-block rectangle has rank at most twice the witness size
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Function TableCluster
open Module (finrank)
open scoped Classical

namespace Test

open Flow.Equality Matrix

variable {K I E : Type} [Field K] {M : Matrix I E K}
  {R R' : Set I} {C C' : Set E} {p : I → E}

variable [Fintype E] [Fintype I] {W : Type} {P H Q S T : Set E}
    {a b : E → E → K} {m : ℕ} {F : E → Set W}

def Off (M : Matrix I E K) (row : I → W) (col : E → W) (Q : Set E) (m : ℕ) :=
  ∀ R C, C ⊆ Q → (∀ i ∈ R, ∀ e ∈ C, row i ≠ col e) → (rect M R C).rank ≤ m

def side (Q : Set E) (F : E → Set W) (f : Set W → Prop) := {e ∈ Q | f (F e)}

structure Guard (M : Matrix I E K) (p : I → E) (Q : Set E) (F : E → Set W)
    (m : ℕ) : Prop where
  identity : Identity M p
  inside : ∀ i, p i ∈ Q
  cut : ∀ f : Set W → Prop, Monotone f →
    finrank K ↥(cols M (side Q F f) ⊓ cols M (Q \ side Q F f)) ≤ m

theorem guard (id : Identity M p) (inside : Set.range p ⊆ Q) (phys : P ⊆ Q)
    (w : Witness M P S T m H) (ca : Coeff M (H ∪ S) a) (cb : Coeff M (H ∪ T) b)
    (pr : Propagates Q H a b F) : Guard M p Q F m := by
  refine ⟨id,fun i ↦ inside (Set.mem_range_self i),?_⟩
  intro f h
  let X := side Q F f
  let Y := Q \ X
  have span : cols M X ⊔ cols M Y = ⊤ := by
    apply eq_top_iff.mpr
    rw [← all_physical id]
    apply cols_le
    intro e he
    by_cases hx : e ∈ X
    · exact Submodule.mem_sup_left (col_mem hx)
    exact Submodule.mem_sup_right (col_mem ⟨inside he,hx⟩)
  have left : cols M X ≤ cols M ((H ∩ X) ∪ S) := by
    apply cols_le
    intro e he
    apply ca.build
    rintro z (hz|hz) nz
    · exact col_mem (Or.inl ⟨hz,phys (w.inside hz),h (pr.left _ he.1 z hz nz) he.2⟩)
    exact col_mem (Or.inr hz)
  have right : cols M Y ≤ cols M ((H \ X) ∪ T) := by
    apply cols_le
    intro e he
    apply cb.build
    rintro z (hz|hz) nz
    · refine col_mem (Or.inl ⟨hz,fun zx ↦ he.2 ⟨he.1,?_⟩⟩)
      exact h (pr.right _ he.1 z hz nz) zx.2
    exact col_mem (Or.inr hz)
  have left' := ((Submodule.finrank_mono left).trans (rank_le _ _)).trans
    (Set.ncard_union_le _ _)
  have right' := ((Submodule.finrank_mono right).trans (rank_le _ _)).trans
    (Set.ncard_union_le _ _)
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (cols M X) (cols M Y)
  rw [span,finrank_top,Module.finrank_pi] at eq
  have cnt := Set.ncard_union_add_ncard_inter H X
  rw [← Set.ncard_sdiff_add_ncard] at cnt
  rw [w.a] at left'
  rw [w.b] at right'
  have tot := w.size
  change finrank K ↥(cols M X ⊓ cols M Y) ≤ m
  unfold Y at *
  omega

namespace Guard

variable (g : Guard M p Q F m)
include g

theorem from_inside {f : Set W → Prop} (mono : Monotone f)
    (hr : ∀ i ∈ R, ¬f (F (p i))) (hc : C ⊆ Q) (yes : ∀ e ∈ C, f (F e)) :
    (rect M R C).rank ≤ m := by
  refine (rect_inter g.identity ?_ ?_ ?_).trans (g.cut f mono)
  · intro i
    by_cases h : p i ∈ side Q F f
    · exact Or.inl h
    exact Or.inr ⟨g.inside i,h⟩
  · exact fun i hi ↦ ⟨g.inside i,fun h ↦ hr i hi h.2⟩
  exact fun e he ↦ ⟨hc he,yes e he⟩

theorem from_outside {f : Set W → Prop} (mono : Monotone f)
    (hr : ∀ i ∈ R, f (F (p i))) (hc : C ⊆ Q) (no : ∀ e ∈ C, ¬f (F e)) :
    (rect M R C).rank ≤ m := by
  have lim := g.cut f mono
  rw [inf_comm] at lim
  refine (rect_inter g.identity ?_ ?_ ?_).trans lim
  · intro i
    by_cases h : p i ∈ side Q F f
    · exact Or.inr h
    exact Or.inl ⟨g.inside i,h⟩
  · exact fun i hi ↦ ⟨g.inside i,hr i hi⟩
  exact fun e he ↦ ⟨hc he,fun h ↦ no e he h.2⟩

theorem bound : Off M (fun i ↦ label (F (p i))) (fun e ↦ label (F e)) Q (2*m) := by
  intro R C hc ne
  let A := (fun i ↦ label (F (p i))) '' R
  let B := (fun e ↦ label (F e)) '' C
  have left (i) (hi : i ∈ R) : label (F (p i)) ∈ A := ⟨i,hi,rfl⟩
  have right (e) (he : e ∈ C) : label (F e) ∈ B := ⟨e,he,rfl⟩
  have apart : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,hi,rfl⟩ ⟨e,he,eq⟩
    exact ne i hi e he eq.symm
  rw [two_mul]
  by_cases h : none ∈ A
  · have empty : none ∉ B := Set.disjoint_left.mp apart h
    rw [rect_split_rows _ _ _ {i | many (F (p i))}]
    refine (rank_add _ _).trans (Nat.add_le_add ?_ ?_)
    · exact g.from_outside many_mono (fun _ hi ↦ hi.2) hc
        (fun e he ↦ ((lower_iff empty _).mp (right e he)).2)
    refine g.from_inside (upper_mono empty) ?_ hc
      (fun e he ↦ Or.inr (right _ he))
    exact fun i hi up ↦ Set.disjoint_left.mp apart (left i hi.1) (up.resolve_left hi.2)
  rw [rect_split_cols _ _ _ {e | many (F e)}]
  refine (rank_add _ _).trans (Nat.add_le_add ?_ ?_)
  · exact g.from_inside many_mono
      (fun i hi ↦ ((lower_iff h _).mp (left i hi)).2)
      (fun _ he ↦ hc he.1) (fun _ he ↦ he.2)
  refine g.from_outside (upper_mono h) (fun i hi ↦ Or.inr (left i hi))
    (fun _ he ↦ hc he.1) ?_
  exact fun e he up ↦ Set.disjoint_left.mp apart (up.resolve_left he.2) (right e he.1)

end Guard

end Test

end GroupOptimization.GeneralDeltaIP.Paper.S3
