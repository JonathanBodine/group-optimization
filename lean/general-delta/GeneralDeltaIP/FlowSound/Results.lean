import GeneralDeltaIP.FlowSound.Step

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix GainGraphs GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Sound

variable {G : Type} [AddCommGroup G] {g n r D P M B N : ℕ} {J : Instance G}


variable {m : ℕ} {w : Fin m → J.Offer} {d : J.Word}

structure Suffix (d : J.Word) (q : J.Node) (x : J.Word) (c : ℤ) : Prop where
  support : ∀ i, x i ≠ J.x i → d i = J.x i ∧ ¬ J.paid q.1 i
  key : ∀ v, J.effect x v = remain J d q v
  gain : J.net x = (J.stopNode d).2.2 - q.2.2
  fee : cost J.T x = cost J.T J.x + c

theorem cons {q u : J.Node} {x y : J.Word} {c : ℤ} (h : Step d q u x)
    (t : Suffix d u y c) : Suffix d q (J.overlay x y) (cost J.T x - cost J.T J.x + c) := by
  have dis : J.separate x y := by
    intro i ne
    by_contra bad
    exact (t.support i bad).2 (h.support i ne).2.2
  constructor
  · intro i ne
    by_cases e : x i = J.x i
    · obtain ⟨hd,hp⟩ := t.support i (by simpa [overlay,e] using ne)
      exact ⟨hd,fun p ↦ hp (paid_of h.shrinks.1 p)⟩
    exact ⟨(h.support i e).1,(h.support i e).2.1⟩
  · intro v
    rw [dis.effect,Pi.add_apply,h.key,t.key,sub_add_cancel]
  · rw [dis.net,h.gain,t.gain];abel
  rw [dis.cost_eq,t.fee];omega

theorem path (step : ∀ j, (w j).yes → Step d (w j).test.src (w j).test.dst
    ((w j).test.label (w j).child)) {q} {L : List (Fin m)}
    (h : (board w d).Path q L (J.stopNode d)) :
    Suffix d q (retrieve w L) (L.map (board w d).price).sum := by
  induction L generalizing q with
  | nil =>
    rw [Chain.Path] at h
    subst q
    rw [retrieve]
    constructor
    · simp
    · intro v
      simp [effect,remain,delta,stopNode,pending]
    · simp [net]
    simp
  | cons j l ih =>
    rw [Chain.Path] at h
    obtain ⟨ok,rfl,tail⟩ := h
    rw [retrieve,List.map_cons,List.sum_cons]
    exact cons (step j ok) (ih tail)

theorem finish {x : J.Word} {c : ℤ} (t : Suffix d J.startNode x c) :
    J.feasible (J.overlay d x) ∧ cost J.T (J.overlay d x) = cost J.T d + c := by
  have dis : J.separate d x := separate.symm (fun i ne ↦ (t.support i ne).1)
  have bal : J.effect (J.overlay d x) = 0 := by
    rw [dis.effect]
    funext v
    rw [Pi.add_apply,t.key]
    simp [remain,startNode,delta,pending]
  have grp := dis.net
  rw [t.gain,net_eq] at grp
  change mark J.T (J.overlay d x) - mark J.T J.x =
    J.net d + (J.a - mark J.T J.x - J.net d - 0) at grp
  rw [sub_zero,add_sub_cancel] at grp
  rw [effect_eq] at bal
  exact ⟨⟨sub_eq_zero.mp bal,sub_left_inj.mp grp⟩,by rw [dis.cost_eq,t.fee];omega⟩

end Sound

theorem boardSound : BoardSound := by
  intro G E _ J R H A d r m B D N w τ b ready complete
  constructor
  · refine ⟨fun v ↦ Fintype.card (State (Fin J.n)) - v.1.card,fun i hi ↦ ?_⟩
    have lt := card_lt_card (complete.valid i hi).1.2.2.1
    have le := card_le_univ (w i).test.X
    change _ - (w i).test.X.card < _ - (w i).test.Y.card
    omega
  intro L path
  apply Sound.finish
  refine Sound.path (d := d) (w := w) (fun i hi ↦ ?_) path
  obtain ⟨edge,sep,fits,live⟩ := complete.valid i hi
  exact Sound.step ready.valid edge.2.2.1 sep fits live

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
