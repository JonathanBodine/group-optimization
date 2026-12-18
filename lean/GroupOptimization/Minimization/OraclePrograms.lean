import GroupOptimization.Minimization.Pinned
import GroupOptimization.Minimization.Groups

/-!
# Compiling congruence-constrained optimization with a supplied ordinary routine

The ordinary routine can be the general Schrijver solver on a computed objective
or a specialized program, such as a directed minimum cut on an auxiliary network.
Only the syntax and cost certificate are needed here. The mathematical proof of
coverage applies separately to the very same routine.
-/

namespace GroupOptimization.GroupSFM.Machine

universe w

variable {Ω Ω' : Type w} {E : Env Ω} {D : Env Ω'} {π : Ω' → Ω}
variable {n m h : Ω → ℕ} {d : ∀ u, Presentation (Fin (n u))}
variable {P Q : ∀ u, Finset (Fin (n u))} {f : ∀ u, Finset (Fin (n u)) → ℚ}
variable {call : ∀ u, Ordinary (Fin (n u)) ℚ}

/-- Ordinary calls are implemented as charged programs on their two pin masks. -/
def Implements (E : Env Ω) (call : ∀ u, Ordinary (Fin (n u)) ℚ) : Prop :=
  ∀ {Ω' : Type w} {D : Env Ω'} {π : Ω' → Ω}, Lift D E π →
    ∀ {P Q : ∀ i, Finset (Fin (n (π i)))}, SP D (fun i ↦ .mask (P i)) →
      SP D (fun i ↦ .mask (Q i)) →
      SP D (fun i ↦ .reply (call (π i) (P i, Q i)))

theorem EvaluatesOn.implements {R : Ω → ℕ → ℕ}
    (ev : EvaluatesOn E (fun u ↦ (d u).family) f R)
    (hf : ∀ u, SubmodularOn (d u).family (f u))
    (hd : SP E (fun u ↦ .presentation (d u))) :
    Implements E (fun u ↦ explicit (List.finRange (n u)) (d u) (f u) (Schrijver.solve (n u))) := by
  intro Ω' D π l A B ha hb
  exact ((ev.pull l).pinned A B).ordinary (fun i ↦ (hf _).restrict _ _) (hd.pull l) ha hb

namespace Implements

theorem pull (h : Implements E call) (l : Lift D E π) :
    Implements D (fun i ↦ call (π i)) :=
  fun r ↦ h (r.trans l)

theorem recover (hc : Implements E call)
    (hp : SP E (fun u ↦ .mask (P u))) (hq : SP E (fun u ↦ .mask (Q u))) :
    SP E (fun u ↦ .reply (slot (call u) (P u, Q u))) := by
  have hb := hc (.refl E) hp hq
  have ht := hp.len.vec (x := fun u v ↦ .reply (call u (P u, Insert.insert v (Q u))))
    fun _ l hi ↦ hc l (hp.pull l) ((hq.pull l).insert hi)
  refine (hb.both ht).share fun D _ h _ ↦ ?_
  exact h.fst.recoverSet (test := fun u v ↦ call u (P u, Insert.insert v (Q u))) h.snd

theorem slots (hc : Implements E call) (hn : SP E (fun u ↦ .idx (n u)))
    (hh : SP E (fun u ↦ .idx (h u))) (size : Time E.N (fun u ↦ (n u + 1) ^ h u)) :
    SP E (fun u ↦ .list Value.reply
      ((pairs (List.finRange (n u)) (h u)).map (slot (call u)))) := by
  have hp := hn.pairsList hh size
  refine hp.listMap (B := fun u ↦ Reply (Fin (n u)) ℚ)
    (f := fun u ↦ slot (call u)) fun _ l ha ↦ ?_
  exact recover (hc.pull l) ha.fst ha.snd

variable {G : Ω → Type*} [∀ u, AddCommGroup (G u)] [∀ u, DecidableEq (G u)]
variable {e : ∀ u, Fin (m u) ≃ G u} {g : ∀ u, Fin (n u) → G u} {r : ∀ u, G u}

theorem constrained (hc : Implements E call)
    (ht : SP E (fun u ↦ .group (e u))) (hg : SP E (fun u ↦ .labels (e u) (g u)))
    (hr : SP E (fun u ↦ .element (e u) (r u)))
    (hh : SP E (fun u ↦ .idx (h u))) (size : Time E.N (fun u ↦ (n u + 1) ^ h u)) :
    SP E (fun u ↦ .reply (best (matching (g u) (r u))
      (candidates (List.finRange (n u)) (h u) (call u)))) := by
  have hx := hc.slots hg.len hh size
  exact (ht.winner hg hr hx).congr fun _ ↦ by
    simp only [candidates, List.filterMap_map, Function.comp_apply, id_eq]

end Implements

end GroupOptimization.GroupSFM.Machine
