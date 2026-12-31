import GeneralDeltaIP.FlowEquality.Link
import GeneralDeltaIP.FlowEquality.Compare
import GeneralDeltaIP.FlowEquality.Access
import GeneralDeltaIP.FlowEquality.Words

/-! # Surviving switches force large principal responses -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset GainGraphs
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {w : ℕ}
  {f : I → Dart V} {γ : I → G} {τ : Terminals V w} {x y : State V}

omit [AddCommGroup G] in
private theorem reach {S X : Finset (State V)} (L : List (I × Bool))
    (h : Follows (gainLift f γ) x L y) (a : Access (directed f) S X x)
    (safe : ∀ e ∈ L, (gainLift f γ).head e ∉ X) : Access (directed f) S X y := by
  induction L generalizing x with
  | nil => obtain rfl : x = y := h; exact a
  | cons e L ih =>
    obtain ⟨rfl,h⟩ := h
    exact ih h (.step a ⟨_,reading f γ e⟩ (safe _ List.mem_cons_self))
      (fun _ m ↦ safe _ (List.mem_cons_of_mem _ m))

theorem large [Fintype I] [Fintype V] {p b : ℕ} {H : AddSubgroup G}
    (pack : (lift (Set.range f)).Pack univ p) (detect : Detects f γ τ b H)
    (d : Bool) : b < (principal (response f γ τ 1) d).rank + p := by
  let s := τ ∘ Prod.mk d
  let t := hole τ ∘ Prod.mk d
  have joins : Joins (directed f) (univ.image s) (univ.image t) (b+1) := by
    rw [accessMenger]
    intro X block
    by_contra! lt
    obtain ⟨g,u,v,W,start,finish,free,_⟩ :=
      (detect (sites X) (card_image_le.trans (by omega))).1 d
    have safe (x) (m : x ∈ W.verts) : x ∉ X :=
      fun e ↦ free x m (both_sites X e)
    have a : Access (directed f) (univ.image s) X W.start :=
      .start (mem_image.mpr ⟨u,mem_univ _,start.symm⟩) (safe _ (start_mem_verts _))
    exact block _ (mem_image.mpr ⟨v,mem_univ _,finish.symm⟩)
      (reach _ W.follows a (fun _ h ↦ safe _ (head_mem_verts W h)))
  exact linkRank f p _ (twist γ 1) s t pack (by simp [twist]) (baseline γ _) joins

end GroupOptimization.GeneralDeltaIP.Flow.Equality
