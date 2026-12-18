import GroupOptimization.Minimization.CandidatePrograms

/-!
# Finite groups by explicit addition tables

The chosen numbering can be arbitrary, with the identity provided separately.
Every group operation is reduced to charged table lookups.
-/

namespace GroupOptimization.GroupSFM.Machine

namespace Value

variable {G : Type*} {m : ℕ}

def element (e : Fin m ≃ G) (a : G) : Value := idx (e.symm a).val

def group [AddCommGroup G] (e : Fin m ≃ G) : Value :=
  pair (element e 0) (vec m fun i ↦ vec m fun j ↦ element e (e i + e j))

end Value

variable {Ω : Type*} {E : Env Ω} {n m : Ω → ℕ} {G : Ω → Type*} [∀ u, AddCommGroup (G u)]
variable {e : ∀ u, Fin (m u) ≃ G u} {a b : ∀ u, G u} {g : ∀ u, Fin (n u) → G u}
variable {X : ∀ u, Finset (Fin (n u))}

namespace Run

theorem plus (ht : SP E (fun u ↦ .group (e u)))
    (ha : SP E (fun u ↦ .element (e u) (a u))) (hb : SP E (fun u ↦ .element (e u) (b u))) :
    SP E (fun u ↦ .element (e u) (a u + b u)) := by
  have h := ht.snd.get (i := fun u ↦ (e u).symm (a u)) ha
  exact (h.get (i := fun u ↦ (e u).symm (b u)) hb).congr fun u ↦ by simp

theorem labelSum (ht : SP E (fun u ↦ .group (e u)))
    (hg : SP E (fun u ↦ .labels (e u) (g u))) (hx : SP E (fun u ↦ .mask (X u))) :
    SP E (fun u ↦ .element (e u) (∑ i ∈ X u, g u i)) := by
  let v := fun u (i : Fin (n u)) ↦ if i ∈ X u then g u i else 0
  have hv : SP E (fun u ↦ .vec (n u) fun i ↦ .element (e u) (v u i)) := by
    refine hx.len.vec fun D l hi ↦ ?_
    have hm := (hx.pull l).mem hi
    have hg' := (hg.pull l).get (i := fun i ↦ i.2) hi
    exact (hm.ite hg' (ht.fst.pull l)).congr fun i ↦ by unfold v; split <;> rfl
  refine (hv.sumArray (G := G) (x := v) (enc := fun u ↦ Value.element (e u))
    ht.fst ⟨?_, .const 0⟩ (fun _ l a b ↦ (ht.pull l).plus a b)).congr ?_
  · exact (ht.snd.len.idx_time.pull Sigma.fst).mono fun i ↦
      ((e i.1).symm (upto (v i.1) i.2.val)).isLt
  · intro u
    unfold v
    rw [← Finset.sum_filter]
    simp

variable [∀ u, DecidableEq (G u)]

theorem matchesLabel (ht : SP E (fun u ↦ .group (e u)))
    (hg : SP E (fun u ↦ .labels (e u) (g u))) (hx : SP E (fun u ↦ .mask (X u)))
    (ha : SP E (fun u ↦ .element (e u) (a u))) :
    SP E (fun u ↦ .bit (matching (g u) (a u) (X u))) := by
  have h := ht.labelSum hg hx
  exact (h.eqFin (i := fun u ↦ (e u).symm (∑ i ∈ X u, g u i))
    (j := fun u ↦ (e u).symm (a u)) ha).congr fun _ ↦ by simp [matching]

end Run

private def update {n : ℕ} (ok : Finset (Fin n) → Bool) (x y : Reply (Fin n) ℚ) : Bool :=
  x.isSome && ok (x.getD (∅, 0)).1 &&
    (!y.isSome || decide ((x.getD (∅, 0)).2 ≤ (y.getD (∅, 0)).2))

private theorem best_step {n : ℕ} (ok : Finset (Fin n) → Bool) (a : Reply (Fin n) ℚ)
    (xs : List (Reply (Fin n) ℚ)) :
    let b := best ok (xs.filterMap id)
    best ok ((a :: xs).filterMap id) = if update ok a b then a else b := by
  dsimp only
  cases a with
  | none => simp [update]
  | some a =>
    simp only [List.filterMap_cons, id_eq, best]
    cases best ok (xs.filterMap (fun x ↦ x)) with
    | none => simp [cheaper, update]
    | some b =>
      cases h : ok a.1 <;> simp [cheaper, update, h]

private theorem selected {n : ℕ} (ok : Finset (Fin n) → Bool) :
    Selects Value.reply (fun xs ↦ Value.reply (best ok (xs.filterMap id))) := by
  intro a xs
  dsimp only
  rw [best_step]
  split
  · exact .inr ⟨le_rfl, le_rfl⟩
  · exact .inl rfl

variable [∀ u, DecidableEq (G u)]

theorem Run.winner {xs : ∀ u, List (Reply (Fin (n u)) ℚ)}
    (ht : SP E (fun u ↦ .group (e u))) (hg : SP E (fun u ↦ .labels (e u) (g u)))
    (ha : SP E (fun u ↦ .element (e u) (a u))) (hx : SP E (fun u ↦ .list Value.reply (xs u))) :
    SP E (fun u ↦ .reply (best (matching (g u) (a u)) ((xs u).filterMap id))) := by
  refine hx.select (g := fun u ys ↦ .reply (best (matching (g u) (a u)) (ys.filterMap id)))
    hg.len.noReply (fun _ ↦ selected _) ?_
  intro D l x ys h k
  have hm := (ht.pull l).matchesLabel (hg.pull l) h.snd.fst (ha.pull l)
  have htest := (h.fst.and hm).and (k.fst.not.or (h.snd.snd.leQ k.snd.snd))
  refine (htest.holds.ite h k).congr fun i ↦ ?_
  dsimp only
  rw [best_step]
  unfold update
  split <;> rfl

end GroupOptimization.GroupSFM.Machine
