import GroupOptimization.Minimization.Seed.Choices

namespace GroupOptimization.GroupSFM.Machine.Seed
namespace Select

variable {n : ℕ}

/-- Keep a cheaper answer. Empty slots are always ignored. -/
def merge (a b : Reply (Fin n) ℚ) : Reply (Fin n) ℚ :=
  match a with
  | none => b
  | some x => cheaper x b

def winner (xs : List (Reply (Fin n) ℚ)) :=
  best (fun _ ↦ true) (xs.filterMap id)

theorem cons (a : Reply (Fin n) ℚ) (xs : List (Reply (Fin n) ℚ)) :
    winner (a::xs) = merge a (winner xs) := by
  cases a <;> simp [winner,best,merge]

theorem picks (a b : Reply (Fin n) ℚ) : merge a b = a ∨ merge a b = b := by
  cases a <;> cases b <;> simp [merge,cheaper]
  exact or_iff_not_imp_left.mpr fun h t ↦ False.elim (h fun l ↦ False.elim (not_lt.mpr t l))

variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ} {a b : ∀ u, Reply (Fin (n u)) ℚ}

abbrev Enc (E : Env Ω) {n : Ω → ℕ} (x : ∀ u, Reply (Fin (n u)) ℚ) :=
  SP E (fun u ↦ .minimumReply (x u))

theorem empty (E : Env Ω) (n : Ω → ℕ) : Enc E (fun u ↦ (none : Reply (Fin (n u)) ℚ)) := by
  refine (Run.zero E).vec ?_
  exact fun _ _ _ ↦ (Run.no _).congr fun i ↦ Fin.elim0 i.2

theorem found (h : Enc E a) :
    SP E (fun u ↦ .bit (decide ((a u).isSome = true))) :=
  ((Run.zero E).lt h.len).iff fun u ↦ by cases a u <;> simp

theorem value (h : Enc E a) (ha : ∀ u, (a u).isSome = true) :
    SP E (fun u ↦ .pair (.mask ((a u).getD (∅,0)).1) (.rat ((a u).getD (∅,0)).2)) := by
  have pos (u) : 0 < (a u).toList.length := by
    obtain ⟨x,e⟩ := Option.isSome_iff_exists.mp (ha u)
    simp [e]
  have elt (u) : (a u).toList.get ⟨0,pos u⟩ = (a u).getD (∅,0) := by
    generalize_proofs h
    revert h
    cases a u <;> simp
  exact (h.get (i := fun u ↦ ⟨0,pos u⟩) (Run.zero E)).congr fun u ↦ by simp only [elt]

theorem step (ha : Enc E a) (hb : Enc E b) : Enc E (fun u ↦ merge (a u) (b u)) := by
  apply (found ha).branch
  · have l := liftOn E fun u ↦ (a u).isSome = true
    have h := value (a := fun u : {i // (a i).isSome = true} ↦ a u.1) (ha.pull l) (fun u ↦ u.2)
    apply (found (a := fun u : {i // (a i).isSome = true} ↦ b u.1) (hb.pull l)).branch
    · have k := liftOn (E.on fun i ↦ (a i).isSome = true) fun u ↦ (b u.1).isSome = true
      have y := value (a := fun u : {v : {i // (a i).isSome = true} // (b v.1).isSome = true} ↦ b u.1.1) (hb.pull (k.trans l)) (fun u ↦ u.2)
      refine (((h.snd.pull k).leQ y.snd).ite (ha.pull (k.trans l)) (hb.pull (k.trans l))).congr ?_
      intro u
      obtain ⟨x,ex⟩ := Option.isSome_iff_exists.mp u.1.2
      obtain ⟨y,ey⟩ := Option.isSome_iff_exists.mp u.2
      simp only [ex,ey,merge,cheaper,Option.getD_some]
      split <;> rfl
    · have k := liftOn (E.on fun i ↦ (a i).isSome = true) fun u ↦ ¬ (b u.1).isSome = true
      exact (ha.pull (k.trans l)).congr fun u ↦ by
        have he := Option.not_isSome_iff_eq_none.mp u.2
        simp only [he]
        cases a u.1.1 <;> rfl
  · have l := liftOn E fun u ↦ ¬ (a u).isSome = true
    exact (hb.pull l).congr fun u ↦ by simp [Option.not_isSome_iff_eq_none.mp u.2,merge]

theorem chooseBest {xs : ∀ u, List (Reply (Fin (n u)) ℚ)}
    (h : SP E (fun u ↦ .list Value.minimumReply (xs u))) :
    Enc E (fun u ↦ winner (xs u)) := by
  refine h.select (g := fun _ ys ↦ .minimumReply (winner ys)) (empty E n) ?_ ?_
  · intro u a ys
    simp only [cons]
    rcases picks a (winner ys) with e | e
    · rw [e]
      exact .inr ⟨le_rfl,le_rfl⟩
    · rw [e]
      exact .inl rfl
  · intro D k x ys hx hy
    simp only [cons]
    exact step hx hy

theorem selection (h : Enc E a) (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .selection ((a u).map Prod.fst)) := by
  apply (found h).branch
  · have l := liftOn E fun u ↦ (a u).isSome = true
    have v := value (a := fun u : {i // (a i).isSome = true} ↦ a u.1) (h.pull l) (fun u ↦ u.2)
    exact ((Run.yes _).both v.fst).congr fun u ↦ by
      obtain ⟨x,e⟩ := Option.isSome_iff_exists.mp u.2
      simp [e,Value.selection]
  · have l := liftOn E fun u ↦ ¬(a u).isSome = true
    exact ((Run.no _).both (hn.empty.pull l)).congr fun u ↦ by
      simp [Option.not_isSome_iff_eq_none.mp u.2, Value.selection]

end Select
end GroupOptimization.GroupSFM.Machine.Seed
