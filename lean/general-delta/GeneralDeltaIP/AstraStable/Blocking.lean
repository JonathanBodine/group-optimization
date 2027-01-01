import GeneralDeltaIP.AstraStable.Signs
import GeneralDeltaIP.PolynomialHits.Results
import GeneralDeltaIP.CubeDegree.Expansion

/-! # Lemma 15.1, including the bound when every nonempty set changes the label -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.StableSets

open scoped Classical

open Finset PolyHit

variable {V H : Type} [Fintype V] [DecidableEq V] [AddCommGroup H]

theorem real_reward {L : Finset (Finset V)} {F : Finset V → ℝ} (h : Super L F) :
    ∃ G, Reward L G ∧ ∀ X, 0 < G X ↔ 0 < F X := by
  obtain ⟨y,q⟩ := replace F
  refine ⟨fun S ↦ y S - y ∅,⟨h.empty,h.union,h.inter,sub_self _,?_⟩,?_⟩
  · intro X Y a b
    linarith [(q _ _ _ _ (h.sup a b)).1]
  intro X
  constructor
  · intro g
    by_contra! p
    have l := (q X ∅ ∅ ∅ (by linarith [h.zero])).1
    linarith
  intro t
  have v : F ∅ + F ∅ < F X + F ∅ := by linarith [h.zero]
  linarith [(q _ _ _ _ v.le).2 v]

theorem blocking : Blocking := by
  intro g d _ _
  obtain ⟨c,h⟩ := polynomialHits g d
  refine ⟨c,?_⟩
  intro V H _ _ _ _ hg f loc
  have dg : Degree d f := by
    obtain ⟨n,R,a,l,v,r⟩ := loc
    rw [funext r]
    exact Degree.sum fun i _ ↦ localDegree _ _ (l i) (v i)
  have main (L F) (s : Super L F) (test : ∀ X ∈ L, 0 < F X → f X ≠ f ∅) :
      ∃ P : Finset V, P.card ≤ c ∧ ∀ X ∈ L, 0 < F X → (X ∩ P).Nonempty := by
    obtain ⟨G,t,p⟩ := real_reward s
    obtain ⟨P,k,l⟩ := h H hg t dg fun X hx e ↦
      le_of_not_gt fun a ↦ test X hx ((p X).mp a) e
    refine ⟨P,k,fun X hx hx' ↦ ?_⟩
    exact not_disjoint_iff_nonempty_inter.mp fun z ↦
      ((p X).mpr hx').not_ge (l X hx z)
  refine ⟨main,fun e ↦ ?_⟩
  let F : Finset V → ℝ := fun X ↦ X.card
  have a : Super univ F := by
    refine ⟨mem_univ _,fun _ _ _ _ ↦ mem_univ _,fun _ _ _ _ ↦ mem_univ _,by simp [F],?_⟩
    intro X Y _ _
    unfold F
    exact_mod_cast (show X.card + Y.card ≤ (X ∩ Y).card + (X ∪ Y).card by
      rw [add_comm (X ∩ Y).card,card_union_add_card_inter])
  obtain ⟨P,k,p⟩ := main _ _ a fun X _ z ↦ e X fun l ↦ by simp [l,F] at z
  have sub : univ ⊆ P := by
    intro x _
    obtain ⟨y,hy⟩ := p {x} (mem_univ _) (by simp [F])
    obtain ⟨e,a⟩ := mem_inter.mp hy
    exact mem_singleton.mp e ▸ a
  exact (card_univ.symm.trans_le (card_le_card sub)).trans k

end GroupOptimization.GeneralDeltaIP.Astra.StableSets
