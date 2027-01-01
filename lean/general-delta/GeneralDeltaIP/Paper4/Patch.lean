import GeneralDeltaIP.Paper4.Order

/-! # Restoring the independent summands after a wing removal -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S4.Pruning

open Binary DisplayTree Cap Saturation
open scoped Classical

variable {n m k : ℕ} {K : Type} [Field K] {A : Tree n m k} {u : Fin m}

theorem apart {j l : Fin k} (hj : A.meets u j) (hl : A.meets u l) (ne : j ≠ l)
    {i} (hi : i ∈ A.away u j) : i ∉ A.away u l := by
  intro ht
  rcases hj with ej|ej <;> rcases hl with el|el
  · simp [Tree.away,ej,el,Tree.side] at hi ht
    exact Finset.disjoint_left.mp (A.T.siblings (ej.trans el.symm) ne) hi ht
  · have nl : A.T.parent l ≠ u := el ▸ (A.T.distinct l).symm
    simp [Tree.away,ej,nl,Tree.side] at hi ht
    exact ht (A.T.nested (el.trans ej.symm) hi)
  · have nj : A.T.parent j ≠ u := ej ▸ (A.T.distinct j).symm
    simp [Tree.away,nj,el,Tree.side] at hi ht
    exact hi (A.T.nested (ej.trans el.symm) ht)
  · exact ne (A.T.injective (ej.trans el.symm))

theorem slice_mem {V : Submodule K (Fin n → K)} {X : Finset (Fin n)} {p : Bool} {x} :
    restrictCoords K (↑X : Set (Fin n))ᶜ x ∈ slice V (↑X : Set (Fin n))ᶜ p ↔
      ∃ z ∈ V, (p = true → ∀ i ∈ X, z i = 0) ∧ ∀ i ∉ X, z i = x i := by
  have eq (z : Fin n → K) : restrictCoords K (↑X : Set (Fin n))ᶜ z =
      restrictCoords K (↑X : Set (Fin n))ᶜ x ↔ ∀ i ∉ X, z i = x i :=
    ⟨fun e i hi ↦ congrFun e ⟨i,hi⟩,fun h ↦ funext fun i ↦ h _ i.2⟩
  cases p
  · simp [slice,mem_project,eq]
  · have zero (z : Fin n → K) :
        restrictCoords K (↑X : Set (Fin n))ᶜᶜ z = 0 ↔ ∀ i ∈ X, z i = 0 := by
      rw [compl_compl]
      exact ⟨fun e i hi ↦ congrFun e ⟨i,hi⟩,fun h ↦ funext fun i ↦ h _ i.2⟩
    simp only [slice,ite_true,mem_sectionSpace,zero,eq,true_implies]

theorem remove_mem {V : Submodule K (Fin n → K)} {X : Finset (Fin n)} {p : Bool} {x} :
    x ∈ remove V X p ↔
      (∃ z ∈ V, (p = true → ∀ i ∈ X, z i = 0) ∧ ∀ i ∉ X, z i = x i) ∧
      ∀ i ∈ X, x i = 0 := by
  rw [remove,mem_cutSum,slice_mem,Submodule.mem_bot,compl_compl]
  exact and_congr_right' ⟨fun e i hi ↦ congrFun e ⟨i,hi⟩,fun h ↦ funext fun i ↦ h _ i.2⟩

def patch (O R : Rational n) (X : Finset (Fin n)) (p : Bool) :=
  cutSum (↑X : Set (Fin n)) (sectionSpace O (↑X)) (slice R (↑X : Set (Fin n))ᶜ p)

theorem patch_bound (O R : Rational n) (X : Finset (Fin n)) (p : Bool) :
    codimSum O (patch O R X p) ≤ 2 * cutOrder O (↑X) + codimSum O R := by
  apply (codimSum_triangle _ (patch O O X p) _).trans
  apply Nat.add_le_add (forkCost O (↑X) true p)
  unfold patch
  rw [codimSum_cutSum,codimSum_self,zero_add]
  cases p
  · exact (Nat.le_add_left _ _).trans (codimSum_section_project_le O R (↑X))
  exact (Nat.le_add_right _ _).trans (codimSum_section_project_le O R (↑X : Set (Fin n))ᶜ)

theorem lives_append {s : Actions k} {j p i} :
    A.lives u (s ++ [(j,p)]) i ↔ A.lives u s i ∧ i ∉ A.away u j := by
  simp [Tree.lives,or_imp,forall_and]

theorem restored_empty (A : Tree n m k) (u : Fin m) (L : Rational n) :
    A.restored u [] L L L := by
  intro x
  constructor
  · exact fun hx ↦ ⟨by simp, x, hx, fun _ _ ↦ rfl⟩
  rintro ⟨_,y,hy,e⟩
  rwa [← show y = x from funext fun i ↦ e i (by simp [Tree.lives])]

theorem restored_step {s : Actions k} {j : Fin k} {O V R : Rational n}
    (prior : A.restored u s O V R) (free : ∀ i ∈ A.away u j, A.lives u s i) (p : Bool) :
    A.restored u (s ++ [(j,p)]) O (remove V (A.away u j) p) (patch O R (A.away u j) p) := by
  let X := A.away u j
  have agree {x y : Fin n → ℚ} (e : ∀ i ∉ X, y i = x i)
      (l) (hl : l ∈ s.map Prod.fst) :
      restrictCoords ℚ (↑(A.away u l)) y = restrictCoords ℚ (↑(A.away u l)) x :=
    funext fun i ↦ e i (fun hi ↦ free i hi l hl i.2)
  intro x
  rw [patch,mem_cutSum,slice_mem]
  simp only [List.map_append,List.map_cons,List.map_nil,List.mem_append,
    List.mem_singleton,or_imp,forall_and,forall_eq]
  constructor
  · rintro ⟨hx,y,hy,hp,he⟩
    obtain ⟨old,z,hz,ez⟩ := (prior y).mp hy
    refine ⟨⟨fun l hl ↦ ?_,hx⟩,fun i ↦ if i ∈ X then 0 else z i,remove_mem.mpr
      ⟨⟨z,hz,fun h i hi ↦ (ez i (free i hi)).trans (hp h i hi),
        fun i hi ↦ (ite_eq_right hi).symm⟩,fun i hi ↦ ite_eq_left hi⟩,?_⟩
    · rw [← agree he l hl]
      exact old l hl
    intro i hi
    obtain ⟨live,ni⟩ := lives_append.mp hi
    exact (ite_eq_right ni).trans ((ez i live).trans (he i ni))
  · rintro ⟨⟨old,hx⟩,w,hw,ew⟩
    obtain ⟨⟨z,hz,hp,ez⟩,_⟩ := remove_mem.mp hw
    let y := fun i ↦ if i ∈ X then z i else x i
    have he : ∀ i ∉ X, y i = x i := fun i hi ↦ ite_eq_right hi
    refine ⟨hx,y,(prior y).mpr ⟨fun l hl ↦ ?_,z,hz,?_⟩,
      fun h i hi ↦ (ite_eq_left hi).trans (hp h i hi),he⟩
    · rw [agree he l hl]
      exact old l hl
    intro i live
    by_cases hi : i ∈ X
    · exact (ite_eq_left hi).symm
    exact (ez i hi).trans ((ew i (lives_append.mpr ⟨live,hi⟩)).trans (he i hi).symm)

end GroupOptimization.GeneralDeltaIP.Paper.S4.Pruning
