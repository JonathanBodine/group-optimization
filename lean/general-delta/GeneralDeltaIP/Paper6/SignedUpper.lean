import GeneralDeltaChallenges.Paper6Signed
import GeneralDeltaIP.ThreePowers.Results
import GeneralDeltaIP.ReadingBox.Results

/-! # A signed square minor has magnitude at most 2 to the packing number

The nonzero coordinate functionals on its binary nullspace partition the
ungrounded vertices into classes. Each class is unbalanced: otherwise a
signed indicator would vanish on every selected row over the integers.
This also applies when the full catalogue has no unary in a component. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6

open Finset Matrix Polyhedra Gain.Reading Stable.Clause Function Module
open Stable.Box (act atLit)
open scoped Classical

namespace Signed

variable {t m : ℕ}

abbrev binary (A : Mat ℤ m t) := A.map (Int.castRingHom (ZMod 2))

abbrev K (A : Mat ℤ m t) := LinearMap.ker (binary A).mulVecLin

def coord (A : Mat ℤ m t) (i : Fin t) : K A →ₗ[ZMod 2] ZMod 2 :=
  (LinearMap.proj i).comp (K A).subtype

theorem unitMod (i : Literal (Fin t)) (x : Fin t → ZMod 2) :
    (fun j ↦ (unit i j : ZMod 2)) ⬝ᵥ x = x i.1 := by
  rcases i with ⟨i,b⟩
  cases b <;> simp [unit,act,dotProduct,ite_mul,ZMod.neg_eq_self_mod_two]

theorem unary {A : Mat ℤ m t} {e : Fin m} {i : Literal (Fin t)} (h : A e = unit i) :
    coord A i.1 = 0 := by
  apply LinearMap.ext
  intro x
  have hz := congrFun (LinearMap.mem_ker.mp x.property) e
  change (fun j ↦ (A e j : ZMod 2)) ⬝ᵥ x.val = 0 at hz
  rw [h,unitMod] at hz
  exact hz

theorem pair {A : Mat ℤ m t} {e : Fin m} {i j : Literal (Fin t)}
    (h : A e = unit i + unit j) : coord A i.1 = coord A j.1 := by
  apply LinearMap.ext
  intro x
  have hz := congrFun (LinearMap.mem_ker.mp x.property) e
  change (fun k ↦ (A e k : ZMod 2)) ⬝ᵥ x.val = 0 at hz
  rw [h] at hz
  simp only [Pi.add_apply,Int.cast_add] at hz
  change ((fun k ↦ (unit i k : ZMod 2)) + fun k ↦ (unit j k : ZMod 2)) ⬝ᵥ x.val = 0 at hz
  rw [add_dotProduct,unitMod,unitMod,← sub_neg_eq_add,ZMod.neg_eq_self_mod_two] at hz
  exact sub_eq_zero.mp hz

private theorem opposite {a b x y : Bool} (h : (a == x) ≠ (b == y)) :
    act x (act a (1 : ℤ)) + act y (act b (1 : ℤ)) = 0 := by
  cases a <;> cases b <;> cases x <;> cases y <;> simp_all [act]

private theorem notBalanced (L : Mat ℤ m t) (J : Fin t → Fin m)
    (simple : ∀ e, Simple (L e)) (nz : (L.submatrix J id).det ≠ 0)
    (p : K (L.submatrix J id) →ₗ[ZMod 2] ZMod 2)
    (seen : p ∈ Set.range (coord (L.submatrix J id))) (live : p ≠ 0) :
    ¬ Balanced (physical L) (univ.filter fun i ↦ coord (L.submatrix J id) i = p) := by
  let A := L.submatrix J id
  rintro ⟨c,ok⟩
  let x := fun i ↦ if coord A i = p then act (c i) (1 : ℤ) else 0
  have hx : A *ᵥ x = 0 := by
    funext e
    change L (J e) ⬝ᵥ x = 0
    rcases simple (J e) with h | ⟨i,h⟩ | ⟨i,j,ne,h⟩
    · rw [h,zero_dotProduct]
    · have hi : coord A i.1 ≠ p := fun hp ↦ live (hp.symm.trans (unary (A := A) (e := e) h))
      rw [h,unit_dot]
      simp [x,atLit,act,hi]
    have he := pair (A := A) (e := e) h
    rw [h,add_dotProduct,unit_dot,unit_dot]
    by_cases hi : coord A i.1 = p
    · have hj := he.symm.trans hi
      have link : (physical L).ban i j := ⟨ne,(J e,true),h⟩
      have diff := ok i j (mem_filter.mpr ⟨mem_univ _,hi⟩) (mem_filter.mpr ⟨mem_univ _,hj⟩) link
      simp only [atLit,x,ite_eq_left hi,ite_eq_left hj]
      exact opposite diff
    have hj : coord A j.1 ≠ p := fun hp ↦ hi (he.trans hp)
    simp [atLit,x,hi,hj,act]
  have zero : x = 0 := (mulVec_injective_of_det_ne_zero nz) (hx.trans (mulVec_zero _).symm)
  obtain ⟨i,hi⟩ := seen
  have h := congrFun zero i
  change coord A i = p at hi
  simp [x,hi,act] at h
  split at h <;> norm_num at h

theorem nullity (L : Mat ℤ m t) (J : Fin t → Fin m) (s : ℕ)
    (simple : ∀ e, Simple (L e)) (pack : Packing (physical L) s)
    (nz : (L.submatrix J id).det ≠ 0) :
    t - (binary (L.submatrix J id)).rank ≤ s := by
  let A := L.submatrix J id
  let U := {p : K A →ₗ[ZMod 2] ZMod 2 // p ∈ Set.range (coord A) ∧ p ≠ 0}
  let _ : Finite U := Set.Finite.to_subtype ((Set.finite_range (coord A)).subset
    (show {p | p ∈ Set.range (coord A) ∧ p ≠ 0} ⊆ Set.range (coord A) from fun _ h ↦ h.1))
  let _ : Fintype U := Fintype.ofFinite U
  let f := (Fintype.equivFin U).symm
  let B := fun i ↦ univ.filter fun j ↦ coord A j = (f i).val
  have dis : Pairwise (fun i j ↦ Disjoint (B i) (B j)) := by
    intro i j ne
    exact disjoint_left.mpr fun _ hi hj ↦ ne (f.injective (Subtype.ext
      ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)))
  have bound : Fintype.card U ≤ s := pack B dis fun i ↦
    notBalanced L J simple nz _ (f i).property.1 (f i).property.2
  let eval : K A →ₗ[ZMod 2] (U → ZMod 2) :=
    { toFun := fun x p ↦ p.val x
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add ..
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul .. }
  have inj : Injective eval := by
    intro x y eq
    apply Subtype.ext
    funext i
    by_cases hi : coord A i = 0
    · change coord A i x = coord A i y
      rw [hi]; rfl
    exact congrFun eq (⟨coord A i,⟨i,rfl⟩,hi⟩ : U)
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi] at dim
  have rk := (binary A).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at rk
  change (binary A).rank + finrank (ZMod 2) (K A) = t at rk
  change t - (binary A).rank ≤ _
  omega

end Signed

theorem catalogueBound : CatalogueBound := by
  intro t m s L simple pack J
  rw [Cap.magnitude,← transpose_submatrix,det_transpose]
  by_cases nz : (L.submatrix J id).det = 0
  · simp [nz]
  rw [ThreeRead.signedDet (L.submatrix J id) (fun i ↦ simple (J i)) nz]
  exact Nat.pow_le_pow_right (by decide) (Signed.nullity L J s simple pack nz)

end GroupOptimization.GeneralDeltaIP.Paper.S6
