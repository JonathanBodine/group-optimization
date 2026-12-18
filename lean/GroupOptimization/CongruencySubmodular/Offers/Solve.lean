import GroupOptimization.CongruencySubmodular.Offers.Bounds

noncomputable section
namespace GroupOptimization.CongruencySubmodular.Offers

open GroupSFM GroupSFM.Machine GroupSFM.Machine.Seed Seed.Bids GroupOptimization.Positive Tables

variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G] (e : Fin (Fintype.card G) ≃ G)

theorem bits {a u v : Cost} {d w z r s : ℕ}
    (ha : a.bits ≤ (d+w+2)^r) (hu : u.bits ≤ max w u.seen)
    (hv : v.bits ≤ (d+z+2)^s) (hz : z ≤ max w u.seen) :
    (a.join (u.join v)).bits ≤ (2+d+max w (a.join (u.join v)).seen)^(r+s+1) := by
  simp only [Cost.join]
  apply max_le
  · exact ha.trans (Nat.pow_le_pow_left (by omega) _ |>.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  · apply max_le
    · have h : max w u.seen ≤ (2+d+max w (max a.seen (max u.seen v.seen)))^1 := by
        rw [pow_one]; omega
      exact hu.trans (h.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    · exact hv.trans (Nat.pow_le_pow_left (by omega) _ |>.trans (Nat.pow_le_pow_right (by omega) (by omega)))

theorem solves (d h : ℕ) : ∃ (p : Code) (c b : ℕ),
    ∀ (n : ℕ) (L : Finset (Finset (Fin n))), RingFamily L →
    ∀ (g : Fin n → G) (a r : G) (k : ℕ) (T : Fin k → Tables.Table (Fin n) G ℚ d),
    (∀ j, (T j).Valid L) → ∀ f : Finset (Fin n) → ℚ, SubmodularOn L f →
      Covered L g a r T f h → Solves e h p c b L g a r T f := by
  obtain ⟨p,c,b,hp⟩ := prepareAll (d := d) e h
  obtain ⟨s,l,j,hs⟩ := finishAll (d := d) e h
  have y : Time (@dim G d) (fun I ↦ dim I + 2) := Small.base.add (.const 2)
  have bound : Time (@dim G d) (fun I ↦ (dim I+2)^c +
      (cost I.n h * unitCost (capacity e h I) + (dim I+2)^l + 1) + 1) :=
    ((y.pow c).add ((((costTime h).mul (capTime e h)).add (y.pow l)).add (.const 1))).add (.const 1)
  obtain ⟨C,hC⟩ := bound.bound
  refine ⟨.comp p (.comp collect s), C,b+j+1, ?_⟩
  intro n L hL g a r k T hT f hf cover
  let I : Instance G d := ⟨n,k,g,a,r,T,fun i _ ht ↦ ((hT i).2.2.2 _ ht).1⟩
  obtain ⟨t,ht,wt,bt⟩ := hp I
  have probes : Probe (oracleCall L f h) (capacity e h I) (raw e I).width (front e h I)
      collect (valid L f) (fun b : ReplyVec n h ↦ (prefixValue e I).pair (replies b))
      (cost I.n h) ((n+1)^(2*h+1)) :=
    work _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)) (front_width e I)
      ((Nat.le_add_left ..).trans (Nat.le_add_right ..)) (Nat.le_add_left ..)
  unfold Solves
  apply quiet ht
  rw [WithRequests,RunSpec.comp]
  apply probes
  intro v hv u hu
  obtain ⟨z,hz,wz,bz⟩ := hs ⟨I,v⟩
  apply quiet hz
  obtain ⟨soundness,all⟩ := coverage hL hf hv
  refine ⟨correct e soundness all cover,?_,?_,?_⟩
  · simp only [Cost.join,(noQueries ht).1,(noQueries hz).1,hu.calls,zero_add,add_zero,le_refl]
  · have wx := hu.work
    have htotal := hC I
    change t.time + (u.time + z.time + 1) + 1 ≤ (2+dim I)^C
    rw [Nat.add_comm 2]
    exact le_trans (Nat.succ_le_succ (Nat.add_le_add wt
      (Nat.succ_le_succ (Nat.add_le_add wx wz)))) htotal
  · have hw : (assembled e (d := d) (h := h) ⟨I,v⟩).width ≤ max (raw e I).width u.seen :=
      max_le ((width e I).le.trans (le_max_left _ _)) ((le_max_right _ _).trans hu.out)
    exact bits bt hu.bits bz hw

end GroupOptimization.CongruencySubmodular.Offers
