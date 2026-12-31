import GeneralDeltaChallenges.MarkEnds
import GeneralDeltaIP.Glue.Markers
import GeneralDeltaIP.TangleClosure.Cut

/-! # The cut defined by a dual triangle

The triangle indicator is a tension. The two constant-potential shores
admit independent readings on their internal edges. The indicator itself
lies in the kernel of this joint reading, saving one dimension.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark.Bond

open Binary Module
open scoped Classical

variable {ι V : Type} [Fintype ι] {G : Ends ι V} {e : Fin 3 → ι}

theorem potential (tri : Triangle (dual (tension G)) e) :
    ∃ p : V → ZMod 2, ∀ j, j ∈ Set.range e ↔ p (G.head j) ≠ p (G.tail j) := by
  let w : ι → ZMod 2 := Pi.single (e 0) 1 + Pi.single (e 1) 1 + Pi.single (e 2) 1
  have mem : w ∈ tension G := by
    rw [← dual_dual (tension G),mem_dual]
    intro x hx
    simp only [w,dotProduct_add,dotProduct_single,mul_one,tri.relation hx]
    exact CharTwo.add_self_eq_zero _
  obtain ⟨p,hp⟩ := mem
  refine ⟨p,fun j ↦ ?_⟩
  rw [← sub_ne_zero]
  change j ∈ Set.range e ↔ G.diff p j ≠ 0
  rw [hp]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [w,tri.1.eq_iff]
  intro ne
  by_contra off
  have miss (i) : j ≠ e i := fun eq ↦ off ⟨i,eq.symm⟩
  exact ne (by simp [w,miss])

def interior (G : Ends ι V) (p : V → ZMod 2) (d : ZMod 2) : Set ι :=
  {j | p (G.head j) = d ∧ p (G.tail j) = d}

theorem split_rank (G : Ends ι V) (p : V → ZMod 2) (nz : G.diff p ≠ 0) :
    finrank (ZMod 2) (project (tension G) (interior G p 0)) +
      finrank (ZMod 2) (project (tension G) (interior G p 1)) <
      finrank (ZMod 2) (tension G) := by
  let X := interior G p 0
  let Y := interior G p 1
  let U := tension G
  let f := (restrictCoords (ZMod 2) X).prod (restrictCoords (ZMod 2) Y)
  have sub : (project U X).prod (project U Y) ≤ U.map f := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain ⟨_,⟨a,rfl⟩,rfl⟩ := mem_project.mp hx
    obtain ⟨_,⟨b,rfl⟩,rfl⟩ := mem_project.mp hy
    let c := fun v ↦ if p v = 0 then a v else b v
    refine ⟨G.diff c,⟨c,rfl⟩,Prod.ext ?_ ?_⟩
    · funext i
      change G.diff c i.val = G.diff a i.val
      simp [Ends.diff,c,i.property.1,i.property.2]
    funext i
    change G.diff c i.val = G.diff b i.val
    simp [Ends.diff,c,i.property.1,i.property.2]
  have mem : G.diff p ∈ U ⊓ LinearMap.ker f := by
    refine ⟨⟨p,rfl⟩,LinearMap.mem_ker.mpr (Prod.ext ?_ ?_)⟩
    · funext i
      change G.diff p i.val = 0
      simp [Ends.diff,i.property.1,i.property.2]
    funext i
    change G.diff p i.val = 0
    simp [Ends.diff,i.property.1,i.property.2]
  have pos : 0 < finrank (ZMod 2) ↥(U ⊓ LinearMap.ker f) := by
    by_contra! h
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h),Submodule.mem_bot] at mem
    exact nz mem
  have le := Submodule.finrank_mono sub
  rw [((project U X).prodEquiv (project U Y)).finrank_eq,Module.finrank_prod] at le
  exact le.trans_lt ((Nat.lt_add_of_pos_right pos).trans_eq
    (finrank_map_add_finrank_inf_ker U f))

theorem order_le {U : Submodule (ZMod 2) (ι → ZMod 2)} {X Y Q : Set ι}
    (rank : finrank (ZMod 2) (project U X) + finrank (ZMod 2) (project U Y) <
      finrank (ZMod 2) U) (three : Q.ncard = 3) (eq : Xᶜ = Y ∪ Q) :
    cutOrder U X ≤ 2 := by
  have upper := (project U Q).finrank_le
  rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at upper
  have := finrank_project_submodular U Y Q
  have cut := cutOrder_add_finrank U X
  rw [eq] at cut
  omega

/-- A shore with no internal edge supplies a vertex whose entire star
is contained in the marked triple. -/
theorem empty_shore (hc : InternalFour (tension G)) (large : 11 ≤ Fintype.card ι)
    (inj : Function.Injective e) {p : V → ZMod 2}
    (cut : ∀ j, j ∈ Set.range e ↔ p (G.head j) ≠ p (G.tail j)) :
    ∃ d, interior G p d = ∅ := by
  let Q := Set.range e
  let X := interior G p 0
  let Y := interior G p 1
  have size : Q.ncard = 3 := by rw [Set.ncard_range_of_injective inj,Nat.card_fin]
  have exact_cut (a b : ZMod 2) (ne : a ≠ b) :
      (interior G p a)ᶜ = interior G p b ∪ Q := by
    ext j
    simp only [Set.mem_compl_iff,Set.mem_union,Q,cut,interior,Set.mem_ofPred_eq]
    exact (by decide : ∀ a b x y : ZMod 2, a ≠ b →
      (¬ (x = a ∧ y = a) ↔ (x = b ∧ y = b) ∨ x ≠ y)) _ _ _ _ ne
  have apart (d) : Disjoint (interior G p d) Q :=
    Set.disjoint_left.mpr fun j hj hq ↦ (cut j).mp hq (hj.1.trans hj.2.symm)
  have nz : G.diff p ≠ 0 := fun h ↦ (cut (e 0)).mp ⟨0,rfl⟩
    (sub_eq_zero.mp (congrFun h (e 0)))
  have rank := split_rank G p nz
  have x : Xᶜ = Y ∪ Q := exact_cut 0 1 zero_ne_one
  have y : Yᶜ = X ∪ Q := exact_cut 1 0 one_ne_zero
  have lx := order_le rank size x
  rw [add_comm] at rank
  have ly := order_le rank size y
  have ux := (hc.2 X).2
  have uy := (hc.2 Y).2
  have total := Set.ncard_add_ncard_compl X
  simp only [Nat.card_coe_set_eq] at ux uy
  rw [Nat.card_eq_fintype_card] at total
  rw [x,Set.ncard_union_eq (apart 1)] at ux total
  rw [y,Set.ncard_union_eq (apart 0)] at uy
  by_contra! h
  have px : 0 < X.ncard := (Set.ncard_pos X.toFinite).mpr (h 0)
  have py : 0 < Y.ncard := (Set.ncard_pos Y.toFinite).mpr (h 1)
  dsimp only [X,Y] at ux uy total px py
  omega

end GroupOptimization.GeneralDeltaIP.Mark.Bond
