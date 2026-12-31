import GeneralDeltaIP.MarkSimple.Triples

/-! # Excluding zero and parallel labels from a smallest frame

An unmarked coordinate determined by at most one other coordinate can
be removed while preserving the order of the boundary. The stopping
criterion excludes this. Inside the marks, independence of the first
two entries and of pairs of marks excludes both degeneracies directly.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Binary Block Wing Module
open scoped Classical

namespace Distinct

variable {ι C : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)} {e : C → Fin 3 → ι}

theorem live {a : Fin 3 → ι} (h : Triangle B a) (i : Fin 3) :
    ∃ x ∈ B, x (a i) ≠ 0 := by
  obtain ⟨x,hx,x0,_,x2⟩ := (h.2 1 0 1).mpr (by simp)
  obtain ⟨y,hy,_,y1,_⟩ := (h.2 0 1 1).mpr (by simp)
  fin_cases i
  · exact ⟨x,hx,x0.symm ▸ one_ne_zero⟩
  · exact ⟨y,hy,y1.symm ▸ one_ne_zero⟩
  exact ⟨x,hx,x2.symm ▸ one_ne_zero⟩

theorem distinct {a : Fin 3 → ι} (h : Triangle B a) {i j : Fin 3}
    (same : ∀ x ∈ B, x (a i) = x (a j)) : i = j := by
  obtain ⟨x,hx,x0,x1,x2⟩ := (h.2 1 0 1).mpr (by simp)
  obtain ⟨y,hy,y0,y1,y2⟩ := (h.2 0 1 1).mpr (by simp)
  have eq := And.intro (same x hx) (same y hy)
  fin_cases i <;> fin_cases j <;> simp [x0,x1,x2,y0,y1,y2] at eq ⊢

theorem movable (B : Submodule (ZMod 2) (ι → ZMod 2)) (e : C → Fin 3 → ι)
    (X Q : Set ι) (small : Q.Subsingleton) : Movable B e X Q ∅ := by
  by_cases bare : Bare e Q
  · refine Or.inr ⟨bare,?_⟩
    rintro i hi j hj ⟨x,_,ne⟩
    exact (ne (congrArg x (small hi hj))).elim
  unfold Bare at bare
  push Not at bare
  obtain ⟨c,i,hi⟩ := bare
  exact Or.inl ⟨c,fun j hj ↦ ⟨i,small hi hj⟩⟩

variable [Fintype ι]

theorem holds {X Q : Set ι}
    (det : ∀ x ∈ B, (∀ i ∈ Q, x i = 0) → ∀ i ∈ X, x i = 0) :
    Holds B X Q ∅ (cutOrder B X) := by
  have sub : center B Q ≤ center B X := by
    rintro x ⟨hx,hq⟩
    exact ⟨hx,LinearMap.mem_ker.mpr (funext fun j ↦ det x hx
      (fun i hi ↦ congrFun (LinearMap.mem_ker.mp hq) ⟨i,hi⟩) j j.property)⟩
  have loss (D : Set ι) : rk B D + finrank (ZMod 2) (center B D) = finrank (ZMod 2) B :=
    finrank_map_add_finrank_inf_ker B (restrictCoords (ZMod 2) D)
  have empty : rk B ∅ = 0 := Nat.eq_zero_of_le_zero
    (by simpa [rk] using (project B (∅ : Set ι)).finrank_le)
  have cut : cutOrder B X + finrank (ZMod 2) B = rk B X + rk B Xᶜ :=
    cutOrder_add_finrank B X
  have top : rk B (Q ∪ Xᶜ) ≤ finrank (ZMod 2) B := finrank_project_le B _
  have := loss Q
  have := loss X
  have := Submodule.finrank_mono sub
  simp only [Holds,empty,Set.union_empty]
  omega

variable [Fintype C] {i j : ι}

theorem unmarked (step : Stop) (h : Smallest B e) {Q : Set ι} (small : Q.Subsingleton)
    (off : ∀ c k, e c k ≠ i)
    (det : ∀ x ∈ B, (∀ t ∈ Q, x t = 0) → x i = 0) : i ∈ Q := by
  have bare : Bare e (insert i Q \ Q) := by
    rintro c k ⟨eq | ok,no⟩
    · exact off c k eq
    exact no ok
  have keep : Holds B (insert i Q) Q ∅ (cutOrder B (insert i Q)) := by
    apply holds
    rintro x hx zero t (rfl | ht)
    · exact det x hx zero
    exact zero t ht
  exact step B e _ _ _ h (Set.subset_insert _ _) (Set.empty_subset _) bare
    (movable B e _ _ small) keep (Set.mem_insert _ _)

theorem marked_of_parallel (step : Stop) (h : Smallest B e)
    (ne : i ≠ j) (eq : ∀ x ∈ B, x i = x j) : ∃ c k, e c k = i := by
  by_contra! off
  have mem := unmarked step h (Q := {j}) Set.subsingleton_singleton off fun x hx zero ↦
    (eq x hx).trans (zero j rfl)
  exact ne mem

end Distinct

theorem simple_of_stop (step : Stop) : SimpleFrame := by
  intro ι C _ _ B e h
  obtain ⟨tri,diff⟩ := tripleTest B e h.toFrame
  refine ⟨?_,?_,fun i ↦ .inr ⟨i,Set.mem_univ _,fun _ _ ↦ rfl⟩⟩
  · intro i _
    by_contra! zero
    have off (c k) : e c k ≠ i := by
      obtain ⟨x,hx,ne⟩ := Distinct.live (tri c) k
      exact fun eq ↦ ne (eq.symm ▸ zero x hx)
    exact Distinct.unmarked step h Set.subsingleton_empty off (fun x hx _ ↦ zero x hx)
  intro i _ j _ eq
  by_contra ne
  obtain ⟨c,k,rfl⟩ := Distinct.marked_of_parallel step h ne eq
  obtain ⟨d,l,rfl⟩ := Distinct.marked_of_parallel step h (Ne.symm ne) fun x hx ↦ (eq x hx).symm
  by_cases same : c = d
  · subst d
    exact ne (congrArg (e c) (Distinct.distinct (tri c) eq))
  obtain ⟨x,hx,sep⟩ := diff c d same k l
  exact sep (eq x hx)

end GroupOptimization.GeneralDeltaIP.Mark
