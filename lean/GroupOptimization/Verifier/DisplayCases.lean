import GroupOptimization.Recognition.ExtraProgram

/-!
# Dispatch on the three tags of a signed display

The branch receives exactly the payload already in memory. It may
also use the outer data through the usual environment lift.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open StarRefinement Polyhedra Recognition

universe w

variable {Ω : Type w} {E : Env Ω} {e : Ω → ℕ} {d : ∀ i, Display (e i)}

theorem byDisplay (h : SP E (fun i ↦ .signedDisplay (d i)))
    (F : ∀ i, Display (e i) → Value)
    (hg : ∀ {U : Type w} {j : U → Ω} {v : U → ℕ} (D : Env U), Lift D E j →
      ∀ (G : ∀ i, Graph (v i) (e (j i))), SP D (fun i ↦ .signedGraph (G i)) →
        SP D (fun i ↦ F (j i) (.graphic _ (G i))))
    (hc : ∀ {U : Type w} {j : U → Ω} {v : U → ℕ} (D : Env U), Lift D E j →
      ∀ (G : ∀ i, Graph (v i) (e (j i))), SP D (fun i ↦ .signedGraph (G i)) →
        SP D (fun i ↦ F (j i) (.cographic _ (G i))))
    (hm : ∀ {U : Type w} {j : U → Ω} {r : U → ℕ} (D : Env U), Lift D E j →
      ∀ (A : ∀ i, Mat ℤ (r i) (e (j i))), SP D (fun i ↦ .mat ((A i).map Int.cast)) →
        SP D (fun i ↦ F (j i) (.matrix _ (A i)))) :
    SP E (fun i ↦ F i (d i)) := by
  have ht := h.displayPair.fst
  have hp := h.displayPair.snd
  refine (ht.eq (zero E)).branchOn ?_ ?_
  · intro D l
    have he (i : {i // tag (d i) = 0}) : ∃ v G, d i.1 = .graphic v G := by
      have hi := i.2
      cases hd : d i.1 <;> simp [hd,tag] at hi ⊢
    choose v G hv using he
    have hh := (hp.pull l).congr (y := fun i ↦ .signedGraph (G i)) fun i ↦ by rw [hv]; rfl
    exact (hg D l G hh).congr fun i ↦ by rw [hv]
  intro D l
  refine ((ht.pull l).eq (one D)).branchOn ?_ ?_
  · intro B k
    have he (i : {i : {i // ¬tag (d i) = 0} // tag (d i.1) = 1}) :
        ∃ v G, d i.1.1 = .cographic v G := by
      have hi := i.2
      cases hd : d i.1.1 <;> simp [hd,tag] at hi ⊢
    choose v G hv using he
    have hh := (hp.pull (k.trans l)).congr (y := fun i ↦ .signedGraph (G i))
      fun i ↦ by simp only [hv]; rfl
    exact (hc B (k.trans l) G hh).congr fun i ↦ by simp [hv]
  intro B k
  have he (i : {i : {i // ¬tag (d i) = 0} // ¬tag (d i.1) = 1}) :
      ∃ r A, d i.1.1 = .matrix r A := by
    have hi := i.2
    have hj := i.1.2
    cases hd : d i.1.1 <;> simp [hd,tag] at hi hj ⊢
  choose r A hr using he
  have hh := (hp.pull (k.trans l)).congr (y := fun i ↦ .mat ((A i).map Int.cast))
    fun i ↦ by simp only [hr]; rfl
  exact (hm B (k.trans l) A hh).congr fun i ↦ by simp [hr]

end GroupOptimization.GroupSFM.Machine.Run
