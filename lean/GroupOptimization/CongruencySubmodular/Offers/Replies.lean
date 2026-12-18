import GroupOptimization.CongruencySubmodular.Offers.Selection
import GroupOptimization.Minimization.Seed.Select

namespace GroupOptimization.CongruencySubmodular.Offers

open GroupSFM GroupSFM.Machine
variable {n : ℕ}

abbrev Batch (n : ℕ) := Slot n × (Fin n → Slot n)

def receipt (b : Batch n) : Value :=
  .pair (.minimumReply b.1) (.vec n fun i ↦ .minimumReply (b.2 i))

def decodeBatch (b : Batch n) := recover b.1 b.2

end GroupOptimization.CongruencySubmodular.Offers

namespace GroupOptimization.GroupSFM.Machine.Seed.Bids

open CongruencySubmodular CongruencySubmodular.Offers CongruencySubmodular.Tables

variable {Ω : Type*} {E : Env Ω} {n k : Ω → ℕ} {z : Ω → ℚ}

theorem raises {b : ∀ u, Slot (n u)} (hb : Select.Enc E b) (hz : SP E (fun u ↦ .rat (z u))) :
    SP E (fun u ↦ .bit (raised (z u) (b u))) := by
  apply (Select.found hb).branch
  · have l := liftOn E fun u ↦ (b u).isSome = true
    have h := Select.value (a := fun u : {i // (b i).isSome = true} ↦ b u.1)
      (hb.pull l) (fun u ↦ u.2)
    exact ((hz.pull l).ltQ h.snd).congr fun u ↦ by
      obtain ⟨x,he⟩ := Option.isSome_iff_exists.mp u.2
      simp [he,raised]
  · exact (Run.yes _).congr fun u ↦ by simp [Option.not_isSome_iff_eq_none.mp u.2,raised]

theorem recovered {b : ∀ u, Batch (n u)} (hb : SP E (fun u ↦ receipt (b u))) :
    Select.Enc E (fun u ↦ decodeBatch (b u)) := by
  have base : Select.Enc E (fun u ↦ (b u).1) := hb.fst
  apply (Select.found base).branch
  · have l := liftOn E fun u ↦ (b u).1.isSome = true
    have h := Select.value (a := fun u : {i // (b i).1.isSome = true} ↦ (b u.1).1)
      (base.pull l) (fun u ↦ u.2)
    let S := fun u : {i // (b i).1.isSome = true} ↦ Finset.univ.filter
      fun v ↦ raised ((b u.1).1.getD (∅,0)).2 ((b u.1).2 v)
    have hs : SP (E.on fun u ↦ (b u).1.isSome = true) (fun u ↦ .mask (S u)) := by
      refine (hb.snd.pull l).len.mask ?_
      intro D t hi
      have y := ((hb.snd.pull l).pull t).get (i := fun v ↦ v.2) hi
      exact (raises y (h.snd.pull t)).congr fun _ ↦ by simp [S]
    refine (full (e := fun _ ↦ Value.mask) hs h.snd).congr fun u ↦ ?_
    obtain ⟨x,he⟩ := Option.isSome_iff_exists.mp u.2
    simp only [decodeBatch,recover,S,he,Option.getD_some,Option.map_some]
    rfl
  · exact (Select.empty _ _).congr fun u ↦ by
      simp [decodeBatch,recover,Option.not_isSome_iff_eq_none.mp u.2]; rfl

variable {G : Ω → Type} [∀ u, AddCommGroup (G u)] [∀ u, Fintype (G u)]
variable [∀ u, DecidableEq (G u)] {d : Ω → ℕ} {e : ∀ u, Fin (Fintype.card (G u)) ≃ G u}

variable {T : ∀ u, Fin (k u) → Tables.Table (Fin (n u)) (G u) ℚ (d u)}
variable {g : ∀ u, Fin (n u) → G u} {a r : ∀ u, G u}

theorem atSet (plansSP : SP E (fun u ↦ .list (spec (e u))
      (plans (groupList (e u)) (k u) (Fintype.card (G u)))))
    (hg : SP E (fun u ↦ .group (e u))) (hv : SP E (fun u ↦ .labels (e u) (g u)))
    (ha : SP E (fun u ↦ .element (e u) (a u))) (hr : SP E (fun u ↦ .element (e u) (r u)))
    (ht : SP E (fun u ↦ .vec (k u) fun j ↦ tableInput (e u) (T u j)))
    {s : ∀ u, Slot (n u)} (hs : Select.Enc E s) :
    Enc E (fun u ↦ payload (e u)) (fun u ↦ Offers.evaluate (e u) (g u) (a u) (r u) (T u) (s u)) := by
  apply (Select.found hs).branch
  · have l := liftOn E fun u ↦ (s u).isSome = true
    have h := Select.value (a := fun u : {i // (s i).isSome = true} ↦ s u.1)
      (hs.pull l) (fun u ↦ u.2)
    have opts := plansSP.pull l
    have vals := opts.listMap
      (f := fun u ↦ score (g u.1) (a u.1) (r u.1) (T u.1)
        ((s u.1).getD (∅,0)).1 ((s u.1).getD (∅,0)).2)
      (d := fun u ↦ enc (payload (e u.1))) fun D t hp ↦
        price ((hg.pull l).pull t) ((hv.pull l).pull t) ((ha.pull l).pull t)
          ((hr.pull l).pull t) (h.fst.pull t) (h.snd.pull t) ((ht.pull l).pull t) hp
    refine (chooseBest vals).congr fun u ↦ ?_
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp u.2
    simp [hx,Offers.evaluate]
  · exact (empty _ (A := fun u : {i // ¬(s i).isSome = true} ↦ Payload (G u.1) (n u.1) (k u.1))
      (fun u ↦ payload (e u.1))).congr fun u ↦ by simp [Option.not_isSome_iff_eq_none.mp u.2,Offers.evaluate]

omit [∀ u, DecidableEq (G u)] [∀ u, AddCommGroup (G u)] in
theorem printResult {y : ∀ u, Bid (Payload (G u) (n u) (k u))}
    (h : Enc E (fun u ↦ payload (e u)) y) :
    SP E (fun u ↦ Offers.output (e u) (y u)) := by
  apply (found h).branch
  · have l := liftOn E fun u ↦ (y u).isSome = true
    have v := value (a := fun u : {i // (y i).isSome = true} ↦ y u.1) (h.pull l) (fun u ↦ u.2)
    exact v.fst.congr fun u ↦ by
      obtain ⟨x,he⟩ := Option.isSome_iff_exists.mp u.2
      simp [he,Offers.output]
  · exact (Run.no _).congr fun u ↦ by simp [Option.not_isSome_iff_eq_none.mp u.2,Offers.output]

theorem finish (plansSP : SP E (fun u ↦ .list (spec (e u))
      (plans (groupList (e u)) (k u) (Fintype.card (G u)))))
    (hg : SP E (fun u ↦ .group (e u))) (hv : SP E (fun u ↦ .labels (e u) (g u)))
    (ha : SP E (fun u ↦ .element (e u) (a u))) (hr : SP E (fun u ↦ .element (e u) (r u)))
    (ht : SP E (fun u ↦ .vec (k u) fun j ↦ tableInput (e u) (T u j)))
    {xs : ∀ u, List (Batch (n u))} (hs : SP E (fun u ↦ .list receipt (xs u))) :
    SP E (fun u ↦ Offers.output (e u) (race (e u) (g u) (a u) (r u) (T u) ((xs u).map decodeBatch))) := by
  have v := hs.listMap (f := fun _ ↦ decodeBatch) (d := fun _ ↦ Value.minimumReply)
    fun _ _ h ↦ recovered h
  exact printResult (chooseBest (v.listMap
    (f := fun u ↦ Offers.evaluate (e u) (g u) (a u) (r u) (T u)) (d := fun u ↦ enc (payload (e u)))
    fun _ l x ↦ atSet (plansSP.pull l) (hg.pull l) (hv.pull l) (ha.pull l) (hr.pull l) (ht.pull l) x))

end GroupOptimization.GroupSFM.Machine.Seed.Bids
