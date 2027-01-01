import GeneralDeltaIP.Paper6.ArityLevels

/-! # A missing elementary reading separates two linear forms -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Finset Matrix Module Binary Function Block
open Clique Relations Terminal
open scoped Classical

variable {E J R : Type} {A X : Space E} {S D : Set E}
  {g : Bits E →ₗ[F] Bits R} {x : Bits E} {p : E → J}

open private two_readings rank_drop from GeneralDeltaIP.CliqueComponents.Results

theorem piece_elementary {j : J} (h : Pair.Elementary (piece A p j) x) :
    Pair.Elementary A x := by
  obtain ⟨mem,hx⟩ := mem_piece.mp h.1
  exact ⟨mem,h.2.1,fun y hy ny sub ↦
    h.2.2 y (mem_piece.mpr ⟨hy,sub.trans hx⟩) ny sub⟩

theorem sum_mask [Fintype J] (a : Bits E →ₗ[F] F) (f : E → J) (T : Set J)
    (ind : Clique.Independent A f)
    (z : ∀ j ∈ T, ∀ y ∈ piece A f j, a y = 0) (hx : x ∈ A) :
    a ((f ⁻¹' T).indicator x) = 0 := by
  let y := (f ⁻¹' T).indicator x
  change a y = 0
  rw [← sum_pieces f y,map_sum]
  refine sum_eq_zero fun j _ ↦ ?_
  by_cases hit : j ∈ T
  · exact z _ hit _ (mem_piece.mpr ⟨ind _ _ (ind T _ hx), Set.support_indicator_subset ..⟩)
  have dis : Disjoint (f ⁻¹' {j}) (f ⁻¹' T) :=
    Set.disjoint_left.mpr fun i hi t ↦ hit ((show f i = j from hi) ▸ t)
  unfold y
  rw [Set.indicator_indicator,Set.disjoint_iff_inter_eq_empty.mp dis,
    Set.indicator_empty]
  exact map_zero a

theorem separate_forms [Fintype E] (a b : Bits E →ₗ[F] F)
    (miss : ∀ y, Pair.Elementary A y → a y ≠ 0 → b y ≠ 0 → False) :
    ∃ S : Set E, ClosedOn A S ∧ ClosedOn A Sᶜ ∧
      (∀ y ∈ A, a (S.indicator y) = 0) ∧ (∀ y ∈ A, b (Sᶜ.indicator y) = 0) := by
  obtain ⟨t,ind,comp⟩ := splitComponents A
  let T := {j | ∀ y ∈ piece A t j, a y = 0}
  have side : ∀ j ∈ Tᶜ, ∀ y ∈ piece A t j, b y = 0 := by
    intro j no y hy
    by_contra nz
    have ne : y ≠ 0 := fun eq ↦ nz (by rw [eq,map_zero])
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    have eq : t i = j := (mem_piece.mp hy).2 hi
    subst j
    change ¬ ∀ y ∈ piece A t (t i), a y = 0 at no
    push Not at no
    obtain ⟨z,elem,u,v⟩ := together A _ (comp i) a b no ⟨y,hy,nz⟩
    exact miss z (piece_elementary (p := t) (j := t i) elem) u v
  exact ⟨t ⁻¹' T,ind T,ind Tᶜ,fun _ hx ↦ sum_mask a t T ind (fun _ h ↦ h) hx,
    fun _ hx ↦ sum_mask b t Tᶜ ind side hx⟩

variable [Fintype R] {z : Bits R}

/-- Kernel directions of these two forms meet trivially on the image,
and each of the two restricted images drops to a line. -/
structure Divide (X : Space E) (g : Bits E →ₗ[F] Bits R) (S : Set E)
    (a b : Bits R →ₗ[F] F) : Prop where
  left : ClosedOn X S
  right : ClosedOn X Sᶜ
  zero : ∀ x ∈ X, a (g (S.indicator x)) = 0
  away : ∀ x ∈ X, b (g (Sᶜ.indicator x)) = 0
  unique : ∀ v ∈ X.map g, a v = 0 → b v = 0 → v = 0
  lp : finrank F ↥(X.map g ⊓ LinearMap.ker a) ≤ 1
  rp : finrank F ↥(X.map g ⊓ LinearMap.ker b) ≤ 1

omit [Fintype R] in
theorem Divide.swap {a b : Bits R →ₗ[F] F} (h : Divide X g S a b) :
    Divide X g Sᶜ b a :=
  ⟨h.right,by simpa using h.left,h.away,by simpa using h.zero,
    fun _ hv u v ↦ h.unique _ hv v u,h.rp,h.lp⟩

theorem division [Fintype E] (low : finrank F (X.map g) ≤ 2)
    (hz : z ∈ X.map g) (nz : z ≠ 0)
    (miss : ¬∃ y, Pair.Elementary X y ∧ g y = z) :
    ∃ S a b, Divide X g S a b ∧ a z ≠ 0 ∧ b z ≠ 0 := by
  obtain ⟨a,b,ha,hb,only⟩ := two_readings _ low z hz nz
  obtain ⟨S,l,r,u,v⟩ := separate_forms (A := X) (a.comp g) (b.comp g)
    (fun y hy cy dy ↦ miss ⟨y,hy,only _ ⟨y,hy.1,rfl⟩ cy dy⟩)
  refine ⟨S,a,b,⟨l,r,u,v,?_,?_,?_⟩,ha,hb⟩
  · intro t ht z1 z2
    have eq := only _ ((X.map g).add_mem ht hz) (by simpa [z1] using ha)
      (by simpa [z2] using hb)
    exact add_right_cancel (eq.trans (zero_add _).symm)
  · exact Nat.le_of_lt_succ ((rank_drop hz a ha).trans_le low)
  exact Nat.le_of_lt_succ ((rank_drop hz b hb).trans_le low)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
