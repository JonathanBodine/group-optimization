import GeneralDeltaChallenges.Paper6Tables
import GeneralDeltaIP.FlowPrivate.Exchange

/-! # Pricing a finite family and conformal steps for any projecting TU kernel -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Tables

open Matrix Polyhedra Finset FlowPrivate ResiduePatterns GroupConstrainedIP Ports
open scoped Classical

variable {X G : Type} [AddCommGroup G]

omit [AddCommGroup G] in
theorem family_minimum (F : Family X G) (valid : ∀ x ∈ F.states, F.q x ∈ W) :
    ∃ T : Menu G, Minimum F T := by
  let key := fun x ↦ (F.q x,F.h x)
  let J := F.states.image key
  let e := (Fintype.equivFin J).symm
  let part (j : Fin (Fintype.card J)) := F.states.filter fun x ↦ key x = (e j).val
  have live (j) : (part j).Nonempty := by
    obtain ⟨x,hx,eq⟩ := mem_image.mp (e j).property
    exact ⟨x,mem_filter.mpr ⟨hx,eq⟩⟩
  choose x hx low using fun j ↦ (part j).exists_min_image F.c (live j)
  have state (j) := (mem_filter.mp (hx j)).1
  have eq (j) := (mem_filter.mp (hx j)).2
  have inj : Function.Injective (fun j ↦ (F.q (x j),F.h (x j))) := by
    intro i j h
    exact e.injective (Subtype.ext ((eq i).symm.trans (h.trans (eq j))))
  refine ⟨⟨_,fun j ↦ F.q (x j),fun j ↦ F.h (x j),fun j ↦ F.c (x j),
    fun j ↦ valid _ (state j),inj⟩,fun j ↦ ⟨_,state j,rfl,rfl,rfl⟩,?_⟩
  intro y hy
  obtain ⟨j,hj⟩ := e.surjective ⟨key y,mem_image_of_mem _ hy⟩
  have z : (e j).val = key y := congrArg Subtype.val hj
  exact ⟨j,congrArg Prod.fst ((eq j).trans z),congrArg Prod.snd ((eq j).trans z),
    low j y (mem_filter.mpr ⟨hy,z.symm⟩)⟩

def readKey {n : ℕ} (π : Fin 3 → Fin n) : (Fin n → ℤ) →+ Triple where
  toFun x := x ∘ π
  map_zero' := rfl
  map_add' _ _ := rfl

theorem projected_exchange {n r : ℕ} {A : Mat ℤ r n} {b : Fin r → ℤ} {lo hi : Fin n → ℤ}
    {π : Fin 3 → Fin n} {γ : (Fin n → ℤ) →+ G} {c : Fin n → ℤ} {T : Menu G}
    (tu : A.IsTotallyUnimodular)
    (valid : ∀ x ∈ (projected A b lo hi π γ c).states, x ∘ π ∈ W)
    (ok : Minimum (projected A b lo hi π γ c) T) : T.Exchange := by
  intro i j
  obtain ⟨x,hx,qi,gi,ci⟩ := ok.row i
  obtain ⟨y,hy,qj,gj,cj⟩ := ok.row j
  obtain ⟨lx,ex⟩ := mem_filter.mp hx
  obtain ⟨ly,ey⟩ := mem_filter.mp hy
  obtain ⟨xl,xu⟩ := mem_Icc.mp lx
  obtain ⟨yl,yu⟩ := mem_Icc.mp ly
  have zero : A *ᵥ (y-x) = 0 := by rw [mulVec_sub,ex,ey,sub_self]
  obtain ⟨L,sum,step⟩ := liftSteps tu _ zero
  let f := L.get
  have full : ∑ l, f l = y-x := by unfold f; rw [← Fin.sum_ofFn,List.ofFn_get,sum]
  have h (l) := step _ (L.get_mem l)
  have works (S : Finset (Fin L.length)) :
      x + ∑ l ∈ S, f l ∈ (projected A b lo hi π γ c).states := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ?_,?_⟩
    · have bound := conformal_subsum (c := f) (fun l _ ↦ (h l).2.2) (subset_univ S)
      rw [full] at bound
      have z (k) : lo k ≤ (x + ∑ l ∈ S, f l) k ∧ (x + ∑ l ∈ S, f l) k ≤ hi k := by
        have bk := bound k
        have h1 : lo k ≤ x k := xl k
        have h2 : x k ≤ hi k := xu k
        have h3 : lo k ≤ y k := yl k
        have h4 : y k ≤ hi k := yu k
        simp only [Pi.sub_apply,Pi.add_apply] at bk ⊢
        omega
      exact ⟨fun k ↦ (z k).1,fun k ↦ (z k).2⟩
    rw [mulVec_add,ex,mulVec_sum]
    rw [sum_eq_zero (fun l _ ↦ (h l).1),add_zero]
  change T.q i = readKey π x at qi
  change T.q j = readKey π y at qj
  change T.h i = γ x at gi
  change T.h j = γ y at gj
  change T.c i = price c x at ci
  change T.c j = price c y at cj
  refine ⟨L.length,fun l ↦ readKey π (f l),fun l ↦ γ (f l),fun l ↦ price c (f l),
    ?_,?_,?_,?_,?_⟩
  · rw [← map_sum,full,map_sub,qj,qi]
  · rw [← map_sum,full,map_sub,gj,gi]
  · rw [← map_sum,full,map_sub,cj,ci]
  · intro l
    rw [qi,qj,← map_sub]
    refine ⟨⟨?_,fun k ↦ (h l).2.1 (π k)⟩,?_⟩
    · have a := valid _ hx
      have z := valid _ (works {l})
      simp only [W,Set.mem_ofPred,Function.comp_apply,Pi.add_apply,sum_singleton] at a z
      change f l (π 0) + f l (π 1) + f l (π 2) = 0
      omega
    intro k
    have z := (h l).2.2 (π k)
    change min 0 ((y-x) (π k)) ≤ f l (π k) ∧ f l (π k) ≤ max 0 ((y-x) (π k)) at z
    change ((y-x) (π k) = 0 → f l (π k) = 0) ∧ 0 ≤ f l (π k) * ((y-x) (π k))
    exact ⟨fun e ↦ by omega,
      mul_nonneg_iff.mpr (by omega)⟩
  intro S
  obtain ⟨l,ql,hl,cl⟩ := ok.best _ (works S)
  change T.q l = readKey π (x + ∑ a ∈ S, f a) at ql
  change T.h l = γ (x + ∑ a ∈ S, f a) at hl
  change T.c l ≤ price c (x + ∑ a ∈ S, f a) at cl
  simp only [map_add,← qi,← gi,← ci,map_sum] at ql hl cl
  exact ⟨T.c l,⟨l,ql,hl,rfl⟩,cl⟩

theorem tuRealization : TURealization := by
  intro G _ n r A b lo hi π γ c tu valid
  obtain ⟨T,hT⟩ := family_minimum (projected A b lo hi π γ c) valid
  exact ⟨T,hT,projected_exchange tu valid hT⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Tables
