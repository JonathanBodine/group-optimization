import GroupOptimization.GroupConstrainedIP.Lemmas.Restore.Subdivision

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Restore

open Polyhedra Matrix StarRefinement Assembly Signed Finset Bonds
open scoped Classical

variable {n p v r w : ℕ} {A : Mat ℤ p n} {K : Graph v n} {D : Graph w r}
  {c : Fin r → Fin n} {g : Fin 3 ↪ Fin r} {z : Fin w}

structure Star (K : Graph v n) (D : Graph w r) (A : Mat ℤ p n) (c : Fin r → Fin n)
    (g : Fin 3 ↪ Fin r) (z : Fin w) : Prop where
  core : CographicPiece A K
  projects : ∀ x : Vec Binary r, Kernel (.cographic w D) x ↔ Kernel (.cographic v K) (total c x)
  onto : Function.Surjective c
  separate : Function.Injective (c ∘ g)
  tri : Triangle A (univ.image (c ∘ g))
  loopless : D.Loopless
  points : ∀ i ∈ Set.range g, D.head i = z
  all : ∀ i, D.tail i = z ∨ D.head i = z → i ∈ Set.range g

namespace Star

theorem extendsAll (H : Star K D A c g z) (b : Vec Binary 3) :
    ∃ y, Kernel (.cographic w D) y ∧ y ∘ g = b := by
  obtain ⟨x,hx,hb⟩ := extend H.core H.tri ⟨_,H.separate⟩
    (fun j ↦ by simp [Set.mem_range]) b
  have pick (a : Fin n) : ∃ i, c i = a ∧ ∀ j, c (g j) = a → i = g j := by
    by_cases h : ∃ j, c (g j) = a
    · obtain ⟨j,rfl⟩ := h
      exact ⟨_,rfl,fun k hk ↦ congrArg g (H.separate hk.symm)⟩
    obtain ⟨i,hi⟩ := H.onto a
    exact ⟨i,hi,fun j hj ↦ (h ⟨j,hj⟩).elim⟩
  choose f hf he using pick
  let y := fun i ↦ if i = f (c i) then x (c i) else 0
  have tot : total c y = x := by
    ext a
    unfold total
    rw [sum_eq_single_of_mem (⟨f a,hf a⟩ : {i // c i = a}) (mem_univ _)]
    · simp [y,hf]
    intro i _ hi
    exact ite_eq_right fun eq ↦ hi (Subtype.ext (eq.trans (congrArg f i.2)))
  refine ⟨y, (H.projects y).mpr (tot.symm ▸ hx),funext fun i ↦ ?_⟩
  change y (g i) = _
  rw [show y (g i) = x (c (g i)) from ite_eq_left (he _ i rfl).symm]
  exact congrFun hb i

private theorem constant (H : Star K D A c g z) (x : Vec Binary r)
    (hx : Kernel (.cographic w D) x) (hz : ∀ i ∉ Set.range g, x i = 0) :
    ∀ i ∈ Set.range g, ∀ j ∈ Set.range g, x i = x j := by
  have ker := (H.core.2.2.2.2.2.2 _).mpr ((H.projects x).mp hx)
  have sup (a : Fin n) (ha : a ∉ univ.image (c ∘ g)) : total c x a = 0 := by
    refine sum_eq_zero fun i _ ↦ hz _ ?_
    rintro ⟨j,hj⟩
    exact ha (mem_image.mpr ⟨j,mem_univ _,(congrArg c hj).trans i.2⟩)
  have eq (j) : total c x (c (g j)) = x (g j) := by
    refine sum_eq_single_of_mem (⟨g j,rfl⟩ : {i // c i = c (g j)}) (mem_univ _)
      fun i _ hi ↦ hz _ ?_
    rintro ⟨k,hk⟩
    have : k = j := H.separate ((congrArg c hk).trans i.2)
    exact hi (Subtype.ext (hk.symm.trans (congrArg g this)))
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  rw [← eq, ← eq j]
  by_cases hn : ∃ a, total c x a ≠ 0
  · have he := full_support H.tri ker sup hn
    have h (i) : total c x (c (g i)) = 1 :=
      bit1 ((he _).mp (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
    rw [h,h]
  push Not at hn
  rw [hn,hn]

theorem line (H : Star K D A c g z) {R : Type} [CommRing R] :
    LineOn (Set.range g) (Kernel (R := R) (.cographic w D)) := by
  intro x hx
  constructor
  · rintro ⟨φ,hφ⟩ i hi j hj
    let test := fun t ↦ if φ t = φ (D.tail i) then (1 : Binary) else 0
    let y := fun a ↦ test (D.head a) - test (D.tail a)
    have sup (a) (ha : a ∉ Set.range g) : y a = 0 := by
      have eq := sub_eq_zero.mp ((hφ a).symm.trans (hx a ha))
      simp [y,test,eq]
    have eq : y i = y j := H.constant y ⟨test,fun _ ↦ rfl⟩ sup i hi j hj
    simp only [y,H.points i hi,H.points j hj,sub_right_inj] at eq
    have he : φ (D.tail j) = φ (D.tail i) := by
      by_contra he
      simp [test,he] at eq
    rw [hφ,hφ,H.points i hi,H.points j hj,he]
  · intro same
    refine ⟨fun u ↦ if u = z then x (g 0) else 0, fun i ↦ ?_⟩
    by_cases hi : i ∈ Set.range g
    · have hn : D.tail i ≠ z := by rw [← H.points i hi]; exact H.loopless _
      simp [same i hi _ ⟨0,rfl⟩,H.points i hi,hn]
    have hn := mt (H.all i) hi
    simp [hx i hi,(not_or.mp hn).1,(not_or.mp hn).2]

theorem form (H : Star K D A c g z) : MarkerForm (Set.range g) (.cographic w D) := by
  refine ⟨H.line,H.line,?_⟩
  change Inward D _
  refine ⟨by rw [Set.ncard_range_of_injective g.injective]; simp,z,?_,?_,?_⟩
  · exact Set.ext fun i ↦ ⟨fun h ↦ Or.inr (H.points _ h),H.all i⟩
  · exact fun i hi ↦ ⟨H.points i hi,fun eq ↦ H.loopless i (eq.trans (H.points i hi).symm)⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ eq
    obtain ⟨y,⟨φ,hφ⟩,hy⟩ := H.extendsAll (fun a ↦ if a = i then 1 else 0)
    have he : y (g i) = y (g j) := by
      rw [hφ,hφ,H.points _ ⟨i,rfl⟩,H.points _ ⟨j,rfl⟩,eq]
    change (y ∘ g) i = (y ∘ g) j at he
    rw [hy] at he
    by_contra hn
    simp at he
    exact hn (congrArg g he.symm)

end Star
end GroupOptimization.GroupConstrainedIP.Restore
