import GroupOptimization.CongruencySubmodular.Offers.Rows

namespace GroupOptimization.CongruencySubmodular.Offers

open Tables GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {n k d : ℕ}

abbrev Payload (G : Type) (n k : ℕ) := Finset (Fin n) × Choices G ℚ k

def payload (e : Fin (Fintype.card G) ≃ G) (p : Payload G n k) :=
  Value.pair (.mask p.1) (.vec k fun i ↦ optionInput e (p.2 i))

def score (g : Fin n → G) (a r : G) (T : Fin k → Tables.Table (Fin n) G ℚ d)
    (X : Finset (Fin n)) (z : ℚ) (P : Plan G k) : Bid (Payload G n k) :=
  let w := chosen X T P
  if (∀ i, (offer X (T i) (P i)).isSome = true) ∧ total g a X w = r then
    some ((X,w),z + penalties w)
  else none

end GroupOptimization.CongruencySubmodular.Offers

namespace GroupOptimization.GroupSFM.Machine.Seed

variable {m : ℕ} {Ω : Type*} {E : Env Ω} {n : Ω → ℕ} {P : Ω → ℕ → Prop}
open GroupOptimization.RationalTape

private theorem upto_size (x : Fin m → ℚ) (k : ℕ) :
    ratSize (upto x k) ≤
      2 * (m * ((Finset.univ.sup fun i ↦ ratSize (x i)) + 2)) + 3 := by
  refine (ratSize_sum _ _).trans ?_
  gcongr
  calc
    _ ≤ ∑ _i : Fin m, ((Finset.univ.sup fun i ↦ ratSize (x i)) + 2) := by
      apply Finset.sum_le_sum
      intro i _
      have := Finset.le_sup (f := fun j ↦ ratSize (x j)) (Finset.mem_univ i)
      split
      · omega
      · rw [ratSize_zero]; omega
    _ = _ := by simp

theorem Run.sumQArray {x : ∀ u, Fin (n u) → ℚ}
    (zero : SP E (fun _ ↦ .rat 0)) (v : Run E (fun u ↦ .vec (n u) fun i ↦ .rat (x u i)) P) :
    SP E (fun u ↦ .rat (∑ i, x u i)) := by
  refine v.share fun D l hv hw ↦ ?_
  refine hv.sumArray (G := fun _ ↦ ℚ) (x := x) (enc := fun _ ↦ .rat)
    (zero.pull l) ⟨.const 1, ?_⟩ fun _ _ a b ↦ a.addQ b
  have hb := ((Small.const 2).mul (hv.len.idx_time.of_time.mul (hw.add (.const 2)))).add
    (.const 3)
  exact ((hb.pull Sigma.fst).restrict fun _ _ h ↦ h.1).mono
    fun i ↦ upto_size (x i.1) i.2.val


namespace Bids

open CongruencySubmodular CongruencySubmodular.Offers CongruencySubmodular.Tables

variable {k : Ω → ℕ}
variable {G : Ω → Type} [∀ u, AddCommGroup (G u)] [∀ u, Fintype (G u)]
variable [∀ u, DecidableEq (G u)] {d : Ω → ℕ} {e : ∀ u, Fin (Fintype.card (G u)) ≃ G u}


omit [∀ u, DecidableEq (G u)] in
theorem defaultOption {a : ∀ u, Bid (G u)} (h : Enc E (fun u ↦ Value.element (e u)) a)
    (ht : SP E (fun u ↦ .group (e u))) (hz : SP E (fun _ ↦ .rat 0)) :
    SP E (fun u ↦ optionInput (e u) ((a u).getD (0,0))) := by
  apply (found h).branch
  · have l := liftOn E fun u ↦ (a u).isSome = true
    refine (value (a := fun u : {i // (a i).isSome = true} ↦ a u.1) (h.pull l) (fun u ↦ u.2)).congr ?_
    intro u
    obtain ⟨x,he⟩ := Option.isSome_iff_exists.mp u.2
    simp [he,optionInput,Value.groupIndex,Value.element]
  · have l := liftOn E fun u ↦ ¬ (a u).isSome = true
    exact ((ht.fst.both hz).pull l).congr fun u ↦ by
      simp only [Option.not_isSome_iff_eq_none.mp u.2]
      rfl

variable {X : ∀ u, Finset (Fin (n u))} {z : Ω → ℚ}
variable {T : ∀ u, Fin (k u) → Tables.Table (Fin (n u)) (G u) ℚ (d u)}
variable {g : ∀ u, Fin (n u) → G u} {a r : ∀ u, G u}

theorem tuple {plan : ∀ u, Plan (G u) (k u)}
    (_hg : SP E (fun u ↦ .group (e u)))
    (hx : SP E (fun u ↦ .mask (X u))) (hz : SP E (fun _ ↦ .rat 0))
    (ht : SP E (fun u ↦ .vec (k u) fun j ↦ tableInput (e u) (T u j)))
    (hp : SP E (fun u ↦ spec (e u) (plan u))) :
    SP E (fun u ↦ .vec (k u) fun j ↦ enc (Value.element (e u))
      (offer (X u) (T u j) (plan u j))) := by
  refine ht.len.vec fun D l hj ↦ ?_
  exact bid (hx.pull l) ((ht.pull l).get (i := fun v ↦ v.2) hj)
    ((hp.pull l).get (i := fun v ↦ v.2) hj) (hz.pull l)

omit [∀ u, DecidableEq (G u)] in
theorem sums {w : ∀ u, Choices (G u) ℚ (k u)} (hg : SP E (fun u ↦ .group (e u)))
    (hz : SP E (fun _ ↦ .rat 0))
    (hw : SP E (fun u ↦ .vec (k u) fun j ↦ optionInput (e u) (w u j))) :
    SP E (fun u ↦ .element (e u) (∑ i, (w u i).1)) ∧ SP E (fun u ↦ .rat (penalties (w u))) := by
  have v : SP E (fun u ↦ .labels (e u) (fun i ↦ (w u i).1)) :=
    hw.len.vec fun D l hj ↦ ((hw.pull l).get (i := fun v ↦ v.2) hj).fst
  have z : SP E (fun u ↦ .vec (k u) fun i ↦ .rat (w u i).2) :=
    hw.len.vec fun D l hj ↦ ((hw.pull l).get (i := fun v ↦ v.2) hj).snd
  exact ⟨Run.labelSum (G := G) (e := e) hg v hw.len.univ, hz.sumQArray z⟩

theorem price {plan : ∀ u, Plan (G u) (k u)}
    (hg : SP E (fun u ↦ .group (e u))) (hv : SP E (fun u ↦ .labels (e u) (g u)))
    (ha : SP E (fun u ↦ .element (e u) (a u))) (hr : SP E (fun u ↦ .element (e u) (r u)))
    (hx : SP E (fun u ↦ .mask (X u))) (hz : SP E (fun u ↦ .rat (z u)))
    (ht : SP E (fun u ↦ .vec (k u) fun j ↦ tableInput (e u) (T u j)))
    (hp : SP E (fun u ↦ spec (e u) (plan u))) :
    Enc E (fun u ↦ payload (e u)) (fun u ↦ score (g u) (a u) (r u) (T u) (X u) (z u) (plan u)) := by
  have zero := (hz.subQ hz).congr (y := fun _ ↦ .rat 0) fun _ ↦ by simp
  have bids := tuple hg hx zero ht hp
  have ok := ht.len.all (R := fun u j ↦ (offer (X u) (T u j) (plan u j)).isSome = true)
    fun _ l hi ↦ found ((bids.pull l).get (i := fun v ↦ v.2) hi)
  let w := fun u ↦ chosen (X u) (T u) (plan u)
  have hw : SP E (fun u ↦ .vec (k u) fun j ↦ optionInput (e u) (w u j)) :=
    ht.len.vec fun _ l hi ↦ defaultOption ((bids.pull l).get (i := fun v ↦ v.2) hi)
      (hg.pull l) (zero.pull l)
  obtain ⟨hl,hc⟩ := sums hg zero hw
  have sum := Run.labelSum (G := G) (e := e) hg hv hx
  have left := Run.plus (G := G) (e := e) hg ha sum
  have total := Run.plus (G := G) (e := e) hg left hl
  have test := ok.conj (sameG total hr)
  have valid := full (e := fun u ↦ payload (e u)) (x := fun u ↦ (X u,w u))
    (hx.both hw) (hz.addQ hc)
  refine (test.ite valid (empty E (A := fun u ↦ Payload (G u) (n u) (k u))
    (fun u ↦ payload (e u)))).congr fun u ↦ ?_
  dsimp only [score,Tables.total,w]
  split <;> rename_i h <;> simp [h]

end Bids
end GroupOptimization.GroupSFM.Machine.Seed
