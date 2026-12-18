import GroupOptimization.Minimization.Pivots

/-!
# Programs for the SchrijverSFM pivot tests
-/

namespace GroupOptimization.GroupSFM.Machine

open Schrijver SchrijverSFM
open scoped Classical

def Value.indices {n : ℕ} (d : Fin n → ℕ) := vec n fun i ↦ idx (d i)

universe w

variable {Ω : Type w} {E : Env Ω} {n : Ω → ℕ}
variable {P : ∀ u, State (n u)} {o : ∀ u, Order (n u)} {f : ∀ u, ValueFunction (n u)}
variable {s t : ∀ u, Fin (n u)} {i : ∀ u, Fin (n u + 1)}
variable {x : ∀ u, Fin (n u) → ℚ} {d : ∀ u, Fin (n u) → ℕ}

namespace Run

theorem indexAt (hd : SP E (fun u ↦ .indices (d u))) (hs : SP E (fun u ↦ .idx (s u).val)) :
    SP E (fun u ↦ .idx (d u (s u))) :=
  hd.get (i := s) hs

theorem intervalMask (ho : SP E (fun u ↦ .order (o u))) (hs : SP E (fun u ↦ .idx (s u).val))
    (ht : SP E (fun u ↦ .idx (t u).val)) :
    SP E (fun u ↦ .mask (interval (o u) (s u) (t u))) := by
  refine ho.len.mask fun D l hi ↦ ?_
  have hv := (ho.pull l).rank hi
  exact ((((ho.rank hs).pull l).lt hv).conj (hv.le ((ho.rank ht).pull l))).iff
    fun _ ↦ by simp [interval]

theorem target (hx : SP E (fun u ↦ .rats (x u))) (hd : SP E (fun u ↦ .indices (d u)))
    (ht : SP E (fun u ↦ .idx (t u).val)) :
    SP E (fun u ↦ .bit (decide (Target (x u) (d u) (t u)))) := by
  have h₁ := (hx.entry ht).ltQ (.zeroQ E)
  have h₂ := (hd.indexAt ht).lt hx.len
  have h₃ := hx.len.all (R := fun u v ↦ x u v < 0 → d u v < n u →
    d u v < d u (t u) ∨ (d u v = d u (t u) ∧ v ≤ t u)) ?_
  · exact (h₁.conj (h₂.conj h₃)).iff fun _ ↦ Iff.rfl
  · intro D l hv
    have hneg := ((hx.pull l).entry hv).ltQ (.zeroQ D)
    have h := (hd.pull l).indexAt hv
    have k := (hd.indexAt ht).pull l
    have hle := (hv.le (ht.pull l)).iff (B := fun i ↦ i.2 ≤ t i.1) fun _ ↦ Iff.rfl
    exact hneg.imp ((h.lt (hx.len.pull l)).imp ((h.lt k).disj ((h.eq k).conj hle)))

theorem predecessor (hp : SP E (fun u ↦ .pack (P u))) (hv : ∀ u, (P u).Valid)
    (hd : SP E (fun u ↦ .indices (d u))) (hs : SP E (fun u ↦ .idx (s u).val))
    (ht : SP E (fun u ↦ .idx (t u).val)) :
    SP E (fun u ↦ .bit (decide (Predecessor (P u) (d u) (s u) (t u)))) := by
  have h₁ := hp.arc hv hs ht
  have h₂ := ((hd.indexAt hs).add (.one E)).eq (hd.indexAt ht)
  have h₃ := hd.len.all (R := fun u v ↦ Arc (P u).mix v (t u) →
    d u v + 1 = d u (t u) → v ≤ s u) ?_
  · exact (h₁.conj (h₂.conj h₃)).iff fun _ ↦ Iff.rfl
  · intro D l hi
    have ha := (hp.pull l).arc (fun i ↦ hv i.1) hi (ht.pull l)
    have he := (((hd.pull l).indexAt hi).add (.one D)).eq ((hd.indexAt ht).pull l)
    exact ha.imp (he.imp ((hi.le (hs.pull l)).iff fun _ ↦ Iff.rfl))

theorem longest (hp : SP E (fun u ↦ .pack (P u))) (hs : SP E (fun u ↦ .idx (s u).val))
    (ht : SP E (fun u ↦ .idx (t u).val)) (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .bit (decide (Longest (P u) (s u) (t u) (i u)))) := by
  have ho := hp.orderAt hi
  have h₁ := ((hp.weightAt hi).eqQ (.zeroQ E)).neg
  have h₂ := ((ho.rank hs).lt (ho.rank ht)).iff
    (B := fun u ↦ (P u).ord (i u) (s u) < (P u).ord (i u) (t u)) fun _ ↦ Iff.rfl
  have h₃ := hp.snd.len.all (R := fun u j ↦ (P u).wt j ≠ 0 →
    (interval ((P u).ord j) (s u) (t u)).card ≤
      (interval ((P u).ord (i u)) (s u) (t u)).card) ?_
  · exact (h₁.conj (h₂.conj h₃)).iff fun _ ↦ Iff.rfl
  · intro D l hj
    have hw := (((hp.pull l).weightAt hj).eqQ (.zeroQ D)).neg
    have hj' := ((hp.pull l).orderAt hj).intervalMask (hs.pull l) (ht.pull l)
    exact hw.imp (hj'.card.le ((ho.intervalMask hs ht).card.pull l))

theorem pivot (hp : SP E (fun u ↦ .pack (P u))) (hv : ∀ u, (P u).Valid)
    (hx : SP E (fun u ↦ .rats (SchrijverSFM.point (f u) (P u).mix)))
    (hnt : ∀ u, ¬ Terminal (f u) (P u).mix) :
    SP E (fun u ↦ .triple (Schrijver.triple (pivot_exists (hv u) (hnt u)))) := by
  have hd : SP E (fun u ↦ .indices (distance (f u) (P u).mix)) := hp.distances hv hx
  refine hx.len.triple (fun u ↦ pivot_exists (hv u) (hnt u)) ?_
  intro _ _ π l s t i hs ht hi
  have a := (hx.pull l).target (hd.pull l) ht
  have b := (hp.pull l).predecessor (fun j ↦ hv (π j)) (hd.pull l) hs ht
  have c := (hp.pull l).longest hs ht hi
  exact (a.conj (b.conj c)).iff fun _ ↦ Iff.rfl

end Run

end GroupOptimization.GroupSFM.Machine
