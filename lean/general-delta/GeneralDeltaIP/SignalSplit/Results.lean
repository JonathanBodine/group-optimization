import GeneralDeltaIP.SignalSplit.Basic

/-! # The two light signals of a repeated copy -/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Function SignalSplit
open scoped Classical

namespace SignalSplit

variable {K X D J : Type} {B : Space K} {q : Bits K →ₗ[ZMod 2] Bits X}
    {h : Bits K →ₗ[ZMod 2] Bits D} {p : D → J} {v x : Bits K}
    {z t : Bits J} {d e : D}

theorem light_of_mismatch (test : Testbed B q h p) (iso : Isolated B q h p v z)
    (ne : d ≠ e) (same : p d = p e) (hx : x ∈ B) (sub : support (q x) ⊆ support (q v))
    (mis : ∀ a, h x a = t (p a) + (Pi.single d 1 : Bits D) a) : wt t ≤ 2 := by
  have trivial (u) (hu : u ∈ B) (inside : support (q u) ⊆ support (q x))
      (w : Bits J) (read : ∀ a, h u a = w (p a)) : w = 0 := by
    have zero : q u = 0 := by
      refine (iso.line u hu (inside.trans sub) w read).resolve_right fun eq ↦ ?_
      exact smaller test iso ne same hx sub mis (eq ▸ inside)
    funext j
    obtain ⟨a,rfl⟩ := test.onto j
    rw [← read,test.zero _ hu zero]
    rfl
  refine line_light (test.fewer (support (q x)) _ (omit_copy d))
    ⟨x,hx,Set.Subset.refl _,?_⟩ ?_
  · intro a ha
    rw [mis,Pi.single_eq_of_ne (show a ≠ d from ha),add_zero]
  rintro w ⟨u,hu,inside,agree⟩
  rcases classify agree with full | other
  · exact .inl (trivial _ hu inside _ full)
  right
  have eq : w + t = 0 := by
    refine trivial _ (B.add_mem hu hx) (both inside (Set.Subset.refl _)) _ ?_
    intro a
    rw [map_add,Pi.add_apply,other,mis,add_add_add_comm,double_zero,add_zero,Pi.add_apply]
  exact funext fun i ↦ sum_zero.mp (congrFun eq i)

end SignalSplit

theorem splitCopy : SplitCopy := by
  intro K X D J _ _ _ _ B q h p v z test iso d e ne same
  obtain ⟨x,hx,sub,t,mis⟩ := mismatch test iso d
  refine ⟨x,hx,sub,t,mis,light_of_mismatch test iso ne same hx sub mis,?_⟩
  refine light_of_mismatch test iso ne same (B.add_mem iso.mem hx)
    (both (Set.Subset.refl _) sub) ?_
  intro a
  rw [map_add,Pi.add_apply,iso.read,mis,Pi.add_apply,add_assoc]

end GroupOptimization.GeneralDeltaIP.Relations
