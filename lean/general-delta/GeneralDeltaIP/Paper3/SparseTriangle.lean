import GeneralDeltaIP.Paper3.SparseCover

/-!
# The three-edge strip obstruction over a field
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Sparse

open Binary Function Matrix Replication
open Module (finrank)
open scoped Classical

variable {K E V I J W M F R : Type} [Field K] {m n p q k c r t s L h : ℕ}
variable {U X : Code K E} {Y : Code K I} {Z : Code K J} {C : Finset K}

open Finset
variable {a b z : E → V} {A : I → V → K} {q' : V → W} {T X' Y' : Set V}

open Module

variable [Fintype V] [Fintype J]

def approx (U : Code K V) (x : Word K V) :=
  ∃ y ∈ U, wt (x-y) ≤ 1

/-- Away from coordinates supporting short errors, a light triangle
has a vanishing endpoint or the two nonzero endpoints are proportional. -/
theorem reduce (U : Code K V) :
    ∃ W : Code K V, finrank K W ≤ 4 * finrank K U ∧
    ∀ x y, approx U x → approx U y → approx U (x-y) →
      x ∈ W ∨ y ∈ W ∨ ∃ t : K, y - t • x ∈ W := by
  obtain ⟨S,small,covers⟩ := cover U 3
  let T := LinearMap.ker (restrictCoords K Sᶜ)
  let W := U ⊔ T
  have outside (x a) (ha : a ∈ U) (off : x ∉ W) :
      ∃ i ∉ S, (x-a) i ≠ 0 := by
    by_contra! zero
    apply off
    refine Submodule.mem_sup.mpr ⟨a,ha,x-a,?_,add_sub_cancel _ _⟩
    exact LinearMap.mem_ker.mpr (funext fun i ↦ zero i i.property)
  refine ⟨W,?_,?_⟩
  · have dim : finrank K T ≤ S.ncard := by
      have hm := finrank_sectionSpace_eq_finrank_inf_ker (⊤ : Code K V) S
      rw [top_inf_eq] at hm
      unfold T
      rw [← hm]
      have ht := (sectionSpace (⊤ : Code K V) S).finrank_le
      rw [← Set.fintypeCard_eq_ncard]
      simpa only [finrank_pi] using ht
    have := Submodule.finrank_sup_add_finrank_inf_eq U T
    unfold W
    omega
  rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩ ⟨d,hd,hz⟩
  by_cases out : x ∈ W
  · exact .inl out
  by_cases out' : y ∈ W
  · exact .inr (.inl out')
  obtain ⟨i,hi,xi⟩ := outside x a ha out
  obtain ⟨j,hj,yj⟩ := outside y b hb out'
  let u := x-a
  let v := y-b
  let z := x-y-d
  have sub : support (u-v-z) ⊆ S := by
    apply covers
    · rw [show u-v-z = d-(a-b) by unfold u v z; abel]
      exact U.sub_mem hd (U.sub_mem ha hb)
    exact (wt_sub _ _).trans (by have := wt_sub u v; unfold u v z at *; omega)
  have outsideS (l : V) (hl : l ∉ S) : z l = u l - v l := by
    symm
    exact sub_eq_zero.mp (by_contra fun ne ↦ hl (sub ne))
  have ux (l) (h : l ≠ i) : u l = 0 :=
    by_contra fun ne ↦ h (Set.ncard_le_one_iff_subsingleton.mp hx ne xi)
  have vy (l) (h : l ≠ j) : v l = 0 :=
    by_contra fun ne ↦ h (Set.ncard_le_one_iff_subsingleton.mp hy ne yj)
  have eq : i = j := by
    by_contra ne
    have zi : z i ≠ 0 := by rw [outsideS _ hi,vy i ne,sub_zero]; exact xi
    have zj : z j ≠ 0 := by rw [outsideS _ hj,ux j (Ne.symm ne),zero_sub]; exact neg_ne_zero.mpr yj
    exact ne (Set.ncard_le_one_iff_subsingleton.mp hz zi zj)
  subst j
  let t : K := v i / u i
  have rel : v = t • u := by
    funext l
    by_cases h : l = i
    · subst l
      exact (div_mul_cancel₀ (v i) xi).symm
    rw [vy l h,Pi.smul_apply,ux l h,smul_zero]
  change y - b = t • (x-a) at rel
  have eq : y - t • x = b - t • a := by
    rw [smul_sub] at rel
    calc
      _ = (y-b) + b - t • x := by abel
      _ = _ := by rw [rel]; abel
  exact .inr (.inr ⟨t,eq.symm ▸ (show b - t • a ∈ W from
    (show U ≤ W from le_sup_left) (U.sub_mem hb (U.smul_mem t ha)))⟩)

theorem transversal (W : Code K V) (x : J × Bool → Word K V)
    (ind : LinearIndependent K x) (hit : ∀ i, x (i,true) ∈ W ∨ x (i,false) ∈ W ∨
      ∃ t : K, x (i,false) - t • x (i,true) ∈ W) :
    Fintype.card J ≤ finrank K W := by
  have pick (i : J) : ∃ d : Bool → K, (∃ b, d b = 1) ∧
      (∑ b, d b • x (i,b)) ∈ W := by
    rcases hit i with h|h|⟨t,h⟩
    · exact ⟨Pi.single true 1,⟨true,by simp⟩,by simpa [Fintype.sum_bool] using h⟩
    · exact ⟨Pi.single false 1,⟨false,by simp⟩,by simpa [Fintype.sum_bool] using h⟩
    exact ⟨fun i ↦ if i then -t else 1,⟨false,rfl⟩,
      by simpa [Fintype.sum_bool,add_comm,sub_eq_add_neg] using h⟩
  choose d live mem using pick
  let y (i : J) : W := ⟨_,mem i⟩
  have independent : LinearIndependent K y := by
    refine Fintype.linearIndependent_iff.mpr fun c zero i ↦ ?_
    have h : ∑ t : J × Bool, (c t.1 * d t.1 t.2) • x t = 0 := by
      have eq := congrArg W.subtype zero
      rw [Fintype.sum_prod_type]
      simpa only [map_sum,map_smul,map_zero,y,Submodule.subtype_apply,
        Finset.smul_sum,mul_smul] using eq
    obtain ⟨b,hb⟩ := live i
    have van := Fintype.linearIndependent_iff.mp ind (fun t ↦ c t.1 * d t.1 t.2) h (i,b)
    simpa [hb] using van
  exact independent.fintype_card_le_finrank

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
