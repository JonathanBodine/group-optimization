import GeneralDeltaIP.Paper6.SignedPartition

/-! # The binary rank loss counts unmarked components -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Signed

open Matrix Polyhedra Finset Function Module Gain.Reading Stable.Clause Cap
open Stable.Box (act atLit)
open scoped Classical

variable {t m c : ℕ} {A : Mat ℤ m t} {B : Fin c → Finset (Fin t)} {p : Fin c → ℕ}
  (h : Components A B)

theorem link_eq {i j} (e : (physical A).ban i j) : coord A i.1 = coord A j.1 := by
  obtain ⟨_,⟨r,b⟩,hr⟩ := e
  apply LinearMap.ext
  intro x
  have hz := congrFun (LinearMap.mem_ker.mp x.property) r
  have eq : (fun k ↦ (A r k : ZMod 2)) = fun k ↦ (Gain.Reading.row A (r,b) k : ZMod 2) := by
    cases b <;> simp [Gain.Reading.row,act,ZMod.neg_eq_self_mod_two]
  change (fun k ↦ (A r k : ZMod 2)) ⬝ᵥ x.val = 0 at hz
  rw [eq,hr] at hz
  simp only [Pi.add_apply,Int.cast_add] at hz
  change ((fun k ↦ (unit i k : ZMod 2)) + fun k ↦ (unit j k : ZMod 2)) ⬝ᵥ x.val = 0 at hz
  rw [add_dotProduct,unitMod,unitMod,← sub_neg_eq_add,ZMod.neg_eq_self_mod_two] at hz
  exact sub_eq_zero.mp hz

include h in
theorem constant_coord {i j k} (hi : i ∈ B k) (hj : j ∈ B k) : coord A i = coord A j := by
  let S := univ.filter (fun l ↦ coord A i = coord A l)
  have closed : Closed A S := by
    intro a b e
    simp [S,link_eq e]
  exact (mem_filter.mp ((h.connected k S closed i hi j hj).mp
    (mem_filter.mpr ⟨mem_univ _,rfl⟩))).2

include h in
theorem marked_zero {k i} (hi : i ∈ B k) (mark : Marked A (B k)) : coord A i = 0 := by
  obtain ⟨r,j,hj,hr⟩ := mark
  exact (constant_coord h hi hj).trans (unary hr)

def chooseSite (k : Fin c) : Fin t := (h.live k).choose

theorem choose_mem (k : Fin c) : chooseSite h k ∈ B k := (h.live k).choose_spec

abbrev Unmarked (A : Mat ℤ m t) (B : Fin c → Finset (Fin t)) :=
  {k // ¬ Marked A (B k)}

def restrict : K A →ₗ[ZMod 2] (Unmarked A B → ZMod 2) :=
  LinearMap.pi (fun k ↦ coord A (chooseSite h k.val))

theorem restrict_inj : Injective (restrict h) := by
  intro x y eq
  apply Subtype.ext
  funext i
  change coord A i x = coord A i y
  by_cases mark : Marked A (B (idx h i))
  · rw [marked_zero h (idx_mem h i) mark]; rfl
  rw [constant_coord h (idx_mem h i) (choose_mem h _)]
  exact congrFun eq (⟨_,mark⟩ : Unmarked A B)

theorem restrict_onto (s : ∀ e, Simple (A e)) : Surjective (restrict h) := by
  intro f
  let v (k) := if h' : Marked A (B k) then (0 : ZMod 2) else f ⟨k,h'⟩
  let x := fun i ↦ v (idx h i)
  have ok : x ∈ K A := by
    apply LinearMap.mem_ker.mpr
    funext r
    change (fun j ↦ (A r j : ZMod 2)) ⬝ᵥ x = 0
    rcases s r with hz | ⟨i,hi⟩ | ⟨i,j,ne,he⟩
    · simp [hz,dotProduct]
    · have mark : Marked A (B (idx h i.1)) := ⟨r,i,idx_mem h _,hi⟩
      rw [hi,unitMod]
      exact dite_eq_left mark
    have same := idx_link h (show (physical A).ban i j from ⟨ne,(r,true),he⟩)
    simp only [he,Pi.add_apply,Int.cast_add]
    change ((fun k ↦ (unit i k : ZMod 2)) + fun k ↦ (unit j k : ZMod 2)) ⬝ᵥ x = 0
    rw [add_dotProduct,unitMod,unitMod,← sub_neg_eq_add,ZMod.neg_eq_self_mod_two]
    exact sub_eq_zero.mpr (congrArg v same)
  refine ⟨⟨x,ok⟩,?_⟩
  funext k
  change v (idx h (chooseSite h k.val)) = f k
  rw [idx_eq h (choose_mem h k.val)]
  exact dite_eq_right k.property

include h in
theorem loss_count (s : ∀ e, Simple (A e)) : loss A = Fintype.card (Unmarked A B) := by
  have dim := (LinearEquiv.ofBijective (restrict h)
    ⟨restrict_inj h,restrict_onto h s⟩).finrank_eq
  rw [finrank_pi] at dim
  have rk := (binary A).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at rk
  change (binary A).rank + finrank (ZMod 2) (K A) = t at rk
  change t - (binary A).rank = _
  rw [dim] at rk
  omega

end GroupOptimization.GeneralDeltaIP.Paper.S6.Signed
