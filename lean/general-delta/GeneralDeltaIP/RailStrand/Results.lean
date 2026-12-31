import GeneralDeltaChallenges.RailStrands
import GeneralDeltaIP.RailOrientSecond.Results
import GeneralDeltaIP.RailsSides.Results

/-! # Locating each passage and each tie in its own strip -/

namespace GroupOptimization.GeneralDeltaIP.RailOrder

open Records SquareTest RailGrid Rails RailPlan

private theorem span_sub {n : ℕ} {S : Set (Rim n)} {x y : Rim n}
    (hx : x ∈ S) (hy : y ∈ S) : region x y ⊆ hull S := by
  intro z hz
  rcases le_total x y with le | le
  · rw [region,min_eq_left le,max_eq_right le] at hz
    exact ⟨x,hx,y,hy,hz⟩
  · rw [region,min_eq_right le,max_eq_left le] at hz
    exact ⟨y,hy,x,hx,hz⟩

theorem lay : Lay := by
  intro R M W n p k v u a e dir order margin loc orientation oriented
  let f := route v (u.target ∘ e)
  let g := links v u
  have outputs (i : Fin p) (j : Fin 3) : f (i,j) ∈ positions v i a :=
    ⟨u.target (e j),loc.outputs (e j),rfl⟩
  have path (i : Fin p) (j l : Fin 3) : passage f i j l ⊆ strip v i a :=
    span_sub (outputs i j) (outputs i l)
  have pins (i : Laces p k) : pinRange g i ⊆ strip v i.1 (u.start i.2).2 := by
    have big : 3 ≤ p*4 := by have := i.1.isLt; omega
    have eq := (cohorts v big order).1
    exact span_sub ⟨u.start i.2,eq.refl _,rfl⟩ ⟨u.stop i.2,eq.symm (loc.ties i.2),rfl⟩
  change Strand v dir f g
  constructor
  · intro i
    exact margin _ _
  · intro i j l
    have big : 3 ≤ p*4 := by have := i.isLt; omega
    have eq := (cohorts v big order).1
    exact sides v order _ _ (eq.trans (loc.outputs (e j)) (eq.symm (loc.outputs (e l)))) _ _
  · rintro ⟨i,j⟩ ⟨s,t⟩ lt
    simp [ord,Fin.lt_def,finProdFinEquiv] at lt
    by_cases same : i = s
    · subst s
      exact oriented i j t (by omega)
    have mem (x : Fin p) (y : Fin 3) : f (x,y) ∈ strip v x a :=
      ⟨_,outputs x y,_,outputs x y,le_rfl,le_rfl⟩
    rw [← orientation]
    exact inOrder v order i s (by omega) a _ (mem i j) _ (mem s t)
  · exact ⟨a,fun i j l ↦ (path i j l).trans (strip_sub _ _ _)⟩
  · intro i b
    have safe := margin (item i.1 (if b then u.stop i.2 else u.start i.2).1)
      (if b then u.stop i.2 else u.start i.2).2
    unfold Records.safe at safe ⊢
    unfold g links group
    omega
  · intro i
    exact sides v order _ _ (loc.ties i.2) _ _
  · exact fun i ↦ ⟨_,(pins i).trans (strip_sub _ _ _)⟩
  · intro i j ne
    apply Disjoint.mono (pins i) (pins j)
    apply stripOrder v order
    by_cases eq : i.1 = j.1
    · exact .inr (loc.apart _ _ (fun same ↦ ne (Prod.ext eq same)))
    · exact .inl eq
  · intro i j s t
    exact (stripOrder v order _ _ _ _ (.inr (loc.away i.2))).mono (pins i) (path j s t)

end GroupOptimization.GeneralDeltaIP.RailOrder
