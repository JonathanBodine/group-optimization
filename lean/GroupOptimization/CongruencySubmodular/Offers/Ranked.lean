import GroupOptimization.CongruencySubmodular.Offers.Choice
import GroupOptimization.Minimization.Seed.Layers

namespace GroupOptimization.GroupSFM.Machine.Seed.Bids

open CongruencySubmodular CongruencySubmodular.Offers

def enc {α : Type} (e : α → Value) (a : Bid α) : Value :=
  .list (fun z ↦ .pair (e z.1) (.rat z.2)) a.toList

variable {Ω : Type*} {E : Env Ω} {A : Ω → Type}
variable {e : ∀ u, A u → Value} {a b : ∀ u, Bid (A u)}

abbrev Enc (E : Env Ω) {A : Ω → Type} (e : ∀ u, A u → Value) (a : ∀ u, Bid (A u)) :=
  SP E (fun u ↦ enc (e u) (a u))

theorem empty (E : Env Ω) (e : ∀ u, A u → Value) : Enc E e (fun _ ↦ none) :=
  Run.nil E (fun u (z : A u × ℚ) ↦ .pair (e u z.1) (.rat z.2))

theorem full {x : ∀ u, A u} {z : Ω → ℚ} (h : SP E (fun u ↦ e u (x u)))
    (hz : SP E (fun u ↦ .rat (z u))) : Enc E e (fun u ↦ some (x u,z u)) :=
  Run.singleton (A := fun u ↦ A u × ℚ) (a := fun u ↦ (x u,z u))
    (e := fun u v ↦ .pair (e u v.1) (.rat v.2)) (h.both hz)

theorem found (h : Enc E e a) : SP E (fun u ↦ .bit (decide ((a u).isSome = true))) :=
  ((Run.zero E).lt h.len).iff fun u ↦ by cases a u <;> simp

theorem value (h : Enc E e a) (ha : ∀ u, (a u).isSome = true) :
    SP E (fun u ↦ .pair (e u ((a u).get (ha u)).1) (.rat ((a u).get (ha u)).2)) := by
  have pos (u) : 0 < (a u).toList.length := by
    obtain ⟨x,he⟩ := Option.isSome_iff_exists.mp (ha u)
    simp [he]
  have elt (u) : (a u).toList.get ⟨0,pos u⟩ = (a u).get (ha u) := by
    generalize_proofs h k
    revert h k
    cases a u <;> simp
  exact (h.get (i := fun u ↦ ⟨0,pos u⟩) (Run.zero E)).congr fun u ↦ by simp only [elt]

theorem step (ha : Enc E e a) (hb : Enc E e b) : Enc E e (fun u ↦ merge (a u) (b u)) := by
  apply (found ha).branch
  · have l := liftOn E fun u ↦ (a u).isSome = true
    have h := value (a := fun u : {i // (a i).isSome = true} ↦ a u.1) (ha.pull l) (fun u ↦ u.2)
    apply (found (a := fun u : {i // (a i).isSome = true} ↦ b u.1) (hb.pull l)).branch
    · have k := liftOn (E.on fun i ↦ (a i).isSome = true) fun u ↦ (b u.1).isSome = true
      have y := value (a := fun u : {v : {i // (a i).isSome = true} // (b v.1).isSome = true} ↦ b u.1.1)
        (hb.pull (k.trans l)) (fun u ↦ u.2)
      refine (((h.snd.pull k).leQ y.snd).ite (ha.pull (k.trans l)) (hb.pull (k.trans l))).congr ?_
      intro u
      obtain ⟨x,ex⟩ := Option.isSome_iff_exists.mp u.1.2
      obtain ⟨y,ey⟩ := Option.isSome_iff_exists.mp u.2
      simp only [ex,ey,merge,Option.get_some]
      split <;> rfl
    · have k := liftOn (E.on fun i ↦ (a i).isSome = true) fun u ↦ ¬ (b u.1).isSome = true
      exact (ha.pull (k.trans l)).congr fun u ↦ by
        simp only [Option.not_isSome_iff_eq_none.mp u.2]
        cases a u.1.1 <;> rfl
  · have l := liftOn E fun u ↦ ¬ (a u).isSome = true
    exact (hb.pull l).congr fun u ↦ by simp [Option.not_isSome_iff_eq_none.mp u.2,merge]

theorem chooseBest {xs : ∀ u, List (Bid (A u))}
    (h : SP E (fun u ↦ .list (enc (e u)) (xs u))) :
    Enc E e (fun u ↦ Offers.best (xs u)) := by
  refine h.select (g := fun u ys ↦ enc (e u) (Offers.best ys)) (empty E e) ?_ ?_
  · intro u a ys
    change enc (e u) (merge a (Offers.best ys)) = _ ∨ _
    rcases source a (Offers.best ys) with he | he
    · right
      simp only [Offers.best,List.foldr_cons,show merge a (ys.foldr merge none) = a from he]
      exact ⟨le_rfl,le_rfl⟩
    · exact .inl (congrArg (enc (e u)) he)
  · intro D k x ys hx hy
    exact step hx hy

end GroupOptimization.GroupSFM.Machine.Seed.Bids
