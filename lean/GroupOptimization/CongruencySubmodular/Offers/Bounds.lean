import GroupOptimization.CongruencySubmodular.Offers.Programs

noncomputable section
namespace GroupOptimization.GroupSFM.Machine.Seed.Bids

open CongruencySubmodular CongruencySubmodular.Offers CongruencySubmodular.Tables

variable {G : Type} [Fintype G] [AddCommGroup G] {d : ℕ} (e : Fin (Fintype.card G) ≃ G)

theorem prepareAll (h : ℕ) :
    ∃ (p : Code) (c b : ℕ), ∀ I : Instance G d,
      ∃ t, Exec silent p (raw e I) t (front e h I) ∧
        t.time ≤ (dim I+2)^c ∧ t.bits ≤ (dim I+(raw e I).width+2)^b := by
  obtain ⟨p,t,run,fit,_⟩ := before (d := d) e h
  have hu : Time (@dim G d) (fun u ↦ unitCost (t u).time) :=
    (((Small.const 8).mul fit.time).add (.const 80)).pow 2
  have bound : Time (@dim G d) (fun u ↦
      (t u).time * factor (t u).time + (6*(t u).time+58) * unitCost (t u).time) :=
    (fit.time.mul ((Small.const 64).mul hu)).add
      ((((Small.const 6).mul fit.time).add (.const 58)).mul hu)
  obtain ⟨c,hc⟩ := bound.bound
  obtain ⟨b,hb⟩ := fit.bits.max (.const 3)
  refine ⟨.comp (.pair right left) (.comp prepare p),c,b,fun I ↦ ?_⟩
  have hi : Trace silent false p (initial e I) (t I) (front e h I) := run I
  obtain ⟨r,hr,rt,rb,rs⟩ := hi.simulate (le_max_right (t I).bits 3) le_rfl (le_max_left _ _)
  have prep : Short silent (t I).time (max (t I).bits 3) (initial e I) prepare
      (prefixValue e I) (6*(t I).time+52) :=
    prepare_short (x := .pair (.pair (.groupIndex e I.a) (.groupIndex e I.r))
      (.vec I.k fun j ↦ tableInput e (I.T j))) (z := .labels e I.g)
      (v := fun i ↦ .vec (Fintype.card G) fun j ↦ .groupIndex e (e i + e j))
      Fintype.card_pos hi.sized.2.1 (hi.sized.2.2.1.trans (le_max_left _ 3))
  have pre : Short silent (t I).time (max (t I).bits 3) (raw e I) (.pair right left) (initial e I) 4 :=
    Pot.swap_short hi.sized.2.1 (hi.sized.2.2.1.trans (le_max_left _ 3))
  obtain ⟨q,hq,qt,qb,qs⟩ := prep
  obtain ⟨s,hs,st,sb,ss⟩ := pre
  refine ⟨_,.comp hs (.comp hq hr), le_trans ?_ (hc I), ?_⟩
  · have := positiveCost (t I).time
    rw [Nat.add_mul] at qt
    simp only [Cost.join,Nat.add_mul]
    omega
  · have seen := rs.symm.trans (noQueries hr).2
    exact (max_le sb (max_le qb rb)).trans (hb I _ ⟨le_rfl,seen.le.trans (Nat.zero_le _)⟩)

theorem finishAll [DecidableEq G] (h : ℕ) :
    ∃ (p : Code) (c b : ℕ), ∀ v : Session G d h,
      ∃ t, Exec silent p ((prefixValue e v.1).pair (replies v.2)) t (solution e v) ∧
        t.time ≤ (dim v.1+2)^c ∧ t.bits ≤ (dim v.1+(assembled e v).width+2)^b := by
  obtain ⟨p,t,run,fit,_⟩ := after (d := d) (h := h) e
  have hu : Time (fun v : Session G d h ↦ dim v.1) (fun u ↦ unitCost (t u).time) :=
    (((Small.const 8).mul fit.time).add (.const 80)).pow 2
  obtain ⟨c,hc⟩ := Time.bound (fit.time.mul ((Small.const 64).mul hu))
  obtain ⟨b,hb⟩ := fit.bits.max (.const 3)
  refine ⟨.comp move p,c,b,fun v ↦ ?_⟩
  have hi : Trace silent false p (assembled e v) (t v) (solution e v) := run v
  obtain ⟨r,hr,rt,rb,rs⟩ := hi.simulate (le_max_right (t v).bits 3) le_rfl (le_max_left _ _)
  have pre : Short silent (t v).time (max (t v).bits 3)
      ((prefixValue e v.1).pair (replies v.2)) move ((seed false).pair (assembled e v)) 11 :=
    move_short hi.sized.2.1 (hi.sized.2.2.1.trans (le_max_left _ 3)) (le_max_right _ _)
  obtain ⟨s,hs,st,sb,ss⟩ := pre
  refine ⟨_,.comp hs hr, le_trans ?_ (hc v), ?_⟩
  · have := positiveCost (t v).time
    change s.time + r.time + 1 ≤ (t v).time * factor (t v).time
    omega
  · have seen := rs.symm.trans (noQueries hr).2
    exact (max_le sb rb).trans (hb v _ ⟨le_rfl,seen.le.trans (Nat.zero_le _)⟩)

def capacity (h : ℕ) (I : Instance G d) :=
  (front e h I).words + rowSize I.n + volume I.n h

theorem capTime (h : ℕ) : Time (@dim G d) (fun I ↦ unitCost (capacity e h I)) :=
  (((Small.const 8).mul (((before e h).words.add rowTime).add (volumeTime h))).add (.const 80)).pow 2

end GroupOptimization.GroupSFM.Machine.Seed.Bids
