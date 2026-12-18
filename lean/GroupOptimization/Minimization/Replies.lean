import GroupOptimization.Minimization.Cube

/-!
# Encoding witnesses and all ordinary calls on the explicit ring family
-/

namespace GroupOptimization.GroupSFM.Machine

universe w

/-- Fixed-size answer slot. The mask and value on a negative tag are placeholders
filled with zero. The positive tag encodes the set and the exact objective value. -/
def Value.reply {n : ℕ} (a : Reply (Fin n) ℚ) :=
  pair (.bit a.isSome) (.pair (.mask (a.getD (∅, 0)).1) (.rat (a.getD (∅, 0)).2))

variable {Ω : Type w} {E : Env Ω} {n : Ω → ℕ}
variable {d : ∀ u, Presentation (Fin (n u))} {X P Q : ∀ u, Finset (Fin (n u))}
variable {T : ∀ u, Table (Fin (n u))} {f : ∀ u, Finset (Fin (n u)) → ℚ}
variable {solve : ∀ n, Cube (Fin n) ℚ}

theorem Run.noReply (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .reply (none : Reply (Fin (n u)) ℚ)) :=
  (Run.no E).both (hn.empty.both (.zeroQ E))

theorem Run.someReply {z : Ω → ℚ} (hx : SP E (fun u ↦ .mask (X u)))
    (hz : SP E (fun u ↦ .rat (z u))) :
    SP E (fun u ↦ .reply (some (X u, z u))) :=
  (Run.yes E).both (hx.both hz)

/-- Successful build. All requests are in the restriction. A stored copy of the
penalty feeds the oracle expression used by the cube solver. -/
private theorem nonempty_call (program : CubeProgram.{w} solve)
    (hf : ∀ u, SubmodularOn (d u).family (f u))
    (access : Access E (fun u ↦ (d u).family) f)
    (built : ∀ u, (d u).build (P u) (Q u) = some (T u))
    (ht : SP E (fun u ↦ .table (T u))) :
    SP E (fun u ↦ .reply (explicit (List.finRange (n u)) (d u) (f u) (solve (n u))
      (P u, Q u))) := by
  have queries := fun u ↦ explicit_queries (List.finRange (n u)) (built u)
  have hi : ∀ u X, (T u).inside X ∈ (d u).family :=
    fun u X ↦ (mem_pin.mp ((queries u).2 X)).1
  have hb := access.price ht fun u Y h ↦ (mem_pin.mp ((queries u).1 Y h)).1
  refine hb.share fun D l hp hw ↦ ?_
  have ev := (access.pull l).extension (ht.pull l) hi hp hw
  have sub := fun u ↦ ((T u).priced (vs := List.finRange (n u)) (fun _ ↦ by simp) (f u))
  have hx := program (ht.fst.len.pull l) ev (fun u ↦ by
    have hr := (d u).build_correct (P u) (Q u)
    rw [built] at hr
    exact (sub u).submodular hr (pin_ring (d u).ring (P u) (Q u)) ((hf u).restrict _ _))
  refine ((ht.pull l).inside hx).share fun F r ha _ ↦ ?_
  have hz := ((access.pull (r.trans l)).query ha fun _ ↦ hi _ _).forget
  exact (ha.someReply hz).congr fun u ↦ by simp only [explicit, built, id_eq]

/-- An explicit ordinary minimization call with emptiness, projections and final
evaluation, compiled uniformly assuming only a full-cube program. -/
theorem Run.ordinary (program : CubeProgram.{w} solve)
    (hf : ∀ u, SubmodularOn (d u).family (f u))
    (access : Access E (fun u ↦ (d u).family) f)
    (hd : SP E (fun u ↦ .presentation (d u)))
    (hp : SP E (fun u ↦ .mask (P u))) (hq : SP E (fun u ↦ .mask (Q u))) :
    SP E (fun u ↦ .reply (explicit (List.finRange (n u)) (d u) (f u) (solve (n u))
      (P u, Q u))) := by
  let C := fun u ↦ (d u).empty = false ∧
      Disjoint ((d u).closure ((d u).required ∪ P u)) ((d u).excluded ∪ Q u)
  apply (hd.inhabited hp hq).branch
  · have l := E.on_lift C
    have ht := (hd.rowTable hp hq).pull l
    refine ht.share fun F r h _ ↦ nonempty_call program (fun u ↦ hf u.1)
      (access.pull (r.trans l)) ?_ h
    intro u
    exact ite_eq_left u.2
  · have l := E.on_lift fun u ↦ ¬ C u
    refine (hp.len.noReply.pull l).congr fun u ↦ ?_
    have he : (d u.1).build (P u.1) (Q u.1) = none := ite_eq_right u.2
    simp only [explicit, he]

end GroupOptimization.GroupSFM.Machine
