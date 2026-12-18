import GroupOptimization.Minimization.Pinned

/-!
# Appendix D, ordinary minimization on a restriction

These variants of Lemma D.1 use literal expressions and a stricter oracle boundary than
congruence-constrained minimization. Every read must belong to the specified
pin. In particular, an inconsistent pin permits no oracle reads.
-/

namespace GroupOptimization.GroupSFM

open Machine

namespace Machine

variable {Ω : Type*} {N n : Ω → ℕ} {d : ∀ u, Presentation (Fin (n u))}

theorem Time.mask {X : ∀ u, Finset (Fin (n u))} (hn : Time N n) :
    Time N (fun u ↦ (Value.mask (X u)).words) := by
  simp only [Value.mask_words]
  exact (hn.add hn).add (.const 1)

theorem Time.presentation (hn : Time N n) (ha : Time N (fun u ↦ (d u).arcs.length)) :
    Time N (fun u ↦ (Value.presentation (d u)).words) := by
  have hw := (hn.add hn).add (.const 1)
  have ht := ((ha.mul hw).add ha).add (.const 1)
  refine (((Small.const 1).add ((((hw.add hw).add (.const 1)).add ht).add
    (.const 1))).add (.const 1)).mono fun u ↦ ?_
  have hb := Value.list_words (xs := (d u).arcs) (enc := Value.arc)
    (w := n u + n u + 1) fun a _ ↦ by
      simp only [Value.arc, Value.words]
      exact Nat.add_le_add_right (Nat.add_le_add a.1.isLt a.2.isLt) _
  simp only [Value.presentation, Value.words, Value.mask_words]
  omega

@[simp] theorem Value.presentation_width {n : ℕ} (d : Presentation (Fin n)) :
    (Value.presentation d).width = 0 := by
  simp [Value.presentation, Value.list, Value.arc, Value.width]

end Machine

/-- A standalone pin pair. The function is constrained only on the pin. -/
structure Restricted where
  n : ℕ
  d : Presentation (Fin n)
  P : Finset (Fin n)
  Q : Finset (Fin n)
  f : Finset (Fin n) → ℚ
  submodular : SubmodularOn (pin d.family P Q) f

namespace Restricted

def family (I : Restricted) := pin I.d.family I.P I.Q

def input (I : Restricted) : Value :=
  .pair (.presentation I.d) (.pair (.mask I.P) (.mask I.Q))

def oracle (I : Restricted) : Oracle := ⟨I.n, fun X ↦ X ∈ I.family, I.f⟩

def dim (I : Restricted) := I.n + I.d.arcs.length

def env : Env Restricted := by
  have hn : Time dim n := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have ha : Time dim (fun I ↦ I.d.arcs.length) := Small.base.mono fun _ ↦ Nat.le_add_left ..
  refine ⟨oracle, dim, input, fun _ _ ↦ True, ?_, ?_⟩
  · exact ((hn.presentation (d := d) ha).add
      (((hn.mask (X := P)).add (hn.mask (X := Q))).add (.const 1))).add (.const 1)
  · simp only [input, Value.width, Value.presentation_width, Value.mask_width]
    exact .const 0

theorem access : Access env (fun I ↦ pin I.d.family I.P I.Q) f := fun _ ↦ rfl

end Restricted

end GroupOptimization.GroupSFM
