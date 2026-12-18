import GroupOptimization.Minimization.EvaluatesOn
import GroupOptimization.Minimization.Replies

/-!
# Ordinary minimization with no access outside the restriction

In Appendix D the oracle wrapper need accept only members of the current pin.
Thus even submodularity is required only on this restriction.
-/

namespace GroupOptimization.GroupSFM

variable {n : ℕ} {d : Presentation (Fin n)} {P Q : Finset (Fin n)}
variable {f : Finset (Fin n) → ℚ}

theorem pinned_correct (hf : SubmodularOn (pin d.family P Q) f) :
    OptimalReply (pin d.family P Q) f
      (explicit (List.finRange n) d f (Schrijver.solve n) (P, Q)) := by
  have ht := d.build_correct P Q
  simp only [explicit]
  cases he : d.build P Q with
  | none => rw [he] at ht; exact ht
  | some T =>
    rw [he] at ht
    have rep : Represents (pin d.family P Q) T := ht
    have hr := pin_ring d.ring P Q
    have hb := T.priced (vs := List.finRange n) (fun _ ↦ by simp) f
    have hopt := Schrijver.correct _ _ (hb.submodular rep hr hf)
    exact ⟨hb.minimizes rep hr hopt, rfl⟩

namespace Machine

universe w

variable {Ω : Type w} {E : Env Ω} {n : Ω → ℕ} {R : Ω → ℕ → ℕ}
variable {d : ∀ u, Presentation (Fin (n u))} {P Q : ∀ u, Finset (Fin (n u))}
variable {T : ∀ u, Table (Fin (n u))} {f : ∀ u, Finset (Fin (n u)) → ℚ}

namespace EvaluatesOn

/-- Successful build. All requests are in the restriction. A stored copy of the
penalty feeds the oracle expression used by the cube solver. -/
private theorem nonempty_call
    (access : EvaluatesOn E (fun u ↦ pin (d u).family (P u) (Q u)) f R)
    (hf : ∀ u, SubmodularOn (pin (d u).family (P u) (Q u)) (f u))
    (built : ∀ u, (d u).build (P u) (Q u) = some (T u))
    (ht : SP E (fun u ↦ .table (T u))) :
    SP E (fun u ↦ .reply (explicit (List.finRange (n u)) (d u) (f u) (Schrijver.solve (n u))
      (P u, Q u))) := by
  have queries := fun u ↦ explicit_queries (List.finRange (n u)) (built u)
  have hi : ∀ u X, (T u).inside X ∈ pin (d u).family (P u) (Q u) :=
    fun u X ↦ (queries u).2 X
  have hb := access.price ht fun u ↦ (queries u).1
  refine hb.share fun D l hp hw ↦ ?_
  have ev := (access.pull l).extension (ht.pull l) hi hp hw
  have sub := fun u ↦ ((T u).priced (vs := List.finRange (n u)) (fun _ ↦ by simp) (f u))
  have hx := Schrijver.program (ht.fst.len.pull l) ev (fun u ↦ by
    have hr := (d u).build_correct (P u) (Q u)
    rw [built] at hr
    exact (sub u).submodular hr (pin_ring (d u).ring (P u) (Q u)) (hf u))
  refine ((ht.pull l).inside hx).share fun F r ha _ ↦ ?_
  have hz := (access.query (r.trans l) ha fun _ ↦ hi _ _).forget
  exact (ha.someReply hz).congr fun u ↦ by simp only [explicit, built, id_eq]

/-- An explicit ordinary minimization call with emptiness, projections and final
evaluation, with every query restricted to this particular pin pair. -/
theorem ordinary
    (access : EvaluatesOn E (fun u ↦ pin (d u).family (P u) (Q u)) f R)
    (hf : ∀ u, SubmodularOn (pin (d u).family (P u) (Q u)) (f u))
    (hd : SP E (fun u ↦ .presentation (d u)))
    (hp : SP E (fun u ↦ .mask (P u))) (hq : SP E (fun u ↦ .mask (Q u))) :
    SP E (fun u ↦ .reply (explicit (List.finRange (n u)) (d u) (f u) (Schrijver.solve (n u))
      (P u, Q u))) := by
  let C := fun u ↦ (d u).empty = false ∧
      Disjoint ((d u).closure ((d u).required ∪ P u)) ((d u).excluded ∪ Q u)
  apply (hd.inhabited hp hq).branch
  · have l := E.on_lift C
    have ht := (hd.rowTable hp hq).pull l
    refine ht.share fun F r h _ ↦ nonempty_call (access.pull (r.trans l))
      (fun u ↦ hf u.1) ?_ h
    intro u
    exact ite_eq_left u.2
  · have l := E.on_lift fun u ↦ ¬ C u
    refine (hp.len.noReply.pull l).congr fun u ↦ ?_
    have he : (d u.1).build (P u.1) (Q u.1) = none := ite_eq_right u.2
    simp only [explicit, he]

end EvaluatesOn

end Machine

end GroupOptimization.GroupSFM
