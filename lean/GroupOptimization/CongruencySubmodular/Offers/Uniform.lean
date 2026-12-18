import GroupOptimization.CongruencySubmodular.Offers.Runtime

noncomputable section
namespace GroupOptimization.CongruencySubmodular.Offers.Runtime.Task

open GroupSFM GroupSFM.Machine GroupSFM.Machine.Seed Seed.Bids Tables GroupOptimization.Positive

attribute [local instance] Task.add Task.fin Task.eq

theorem prepRun :
    ∃ (p : Code) (c b : ℕ), ∀ I : Task,
      ∃ t, Exec silent p (I.data) t (I.requests) ∧
        t.time ≤ (I.scale+2)^c ∧ t.bits ≤ (I.scale+(I.data).width+2)^b := by
  obtain ⟨p,t,run,fit,_⟩ := build
  have hu : Time scale (fun u ↦ unitCost (t u).time) :=
    (((Small.const 8).mul fit.time).add (.const 80)).pow 2
  have bound : Time scale (fun u ↦
      (t u).time * factor (t u).time + (6*(t u).time+58) * unitCost (t u).time) :=
    (fit.time.mul ((Small.const 64).mul hu)).add
      ((((Small.const 6).mul fit.time).add (.const 58)).mul hu)
  obtain ⟨c,hc⟩ := bound.bound
  obtain ⟨b,hb⟩ := fit.bits.max (.const 3)
  refine ⟨.comp (.pair right left) (.comp prepare p),c,b,fun I ↦ ?_⟩
  have hi : Trace silent false p (I.src) (t I) (I.requests) := run I
  obtain ⟨r,hr,rt,rb,rs⟩ := hi.simulate (le_max_right (t I).bits 3) le_rfl (le_max_left _ _)
  have prep : Short silent (t I).time (max (t I).bits 3) (I.src) prepare
      (prefixValue I.e I.I) (6*(t I).time+52) :=
    prepare_short (x := .pair (.pair (.groupIndex I.e I.I.a) (.groupIndex I.e I.I.r))
      (.vec I.I.k fun j ↦ tableInput I.e (I.I.T j))) (z := .labels I.e I.I.g)
      (v := fun i ↦ .vec (I.m) fun j ↦ .groupIndex I.e (I.e i + I.e j))
      (Fintype.card_pos (α := I.G)) hi.sized.2.1 (hi.sized.2.2.1.trans (le_max_left _ 3))
  have pre : Short silent (t I).time (max (t I).bits 3) (I.data) (.pair right left) (I.src) 4 :=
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

theorem finalRun :
    ∃ (p : Code) (c b : ℕ), ∀ v : Transcript,
      ∃ t, Exec silent p ((prefixValue v.1.e v.1.I).pair (replies v.2)) t (result v) ∧
        t.time ≤ (v.1.scale+2)^c ∧ t.bits ≤ (v.1.scale+(joint v).width+2)^b := by
  obtain ⟨p,t,run,fit,_⟩ := choose
  have hu : Time (fun v : Transcript ↦ v.1.scale) (fun u ↦ unitCost (t u).time) :=
    (((Small.const 8).mul fit.time).add (.const 80)).pow 2
  obtain ⟨c,hc⟩ := Time.bound (fit.time.mul ((Small.const 64).mul hu))
  obtain ⟨b,hb⟩ := fit.bits.max (.const 3)
  refine ⟨.comp move p,c,b,fun v ↦ ?_⟩
  have hi : Trace silent false p (joint v) (t v) (result v) := run v
  obtain ⟨r,hr,rt,rb,rs⟩ := hi.simulate (le_max_right (t v).bits 3) le_rfl (le_max_left _ _)
  have pre : Short silent (t v).time (max (t v).bits 3)
      ((prefixValue v.1.e v.1.I).pair (replies v.2)) move ((seed false).pair (joint v)) 11 :=
    move_short hi.sized.2.1 (hi.sized.2.2.1.trans (le_max_left _ 3)) (le_max_right _ _)
  obtain ⟨s,hs,st,sb,ss⟩ := pre
  refine ⟨_,.comp hs hr, le_trans ?_ (hc v), ?_⟩
  · have := positiveCost (t v).time
    change s.time + r.time + 1 ≤ (t v).time * factor (t v).time
    omega
  · have seen := rs.symm.trans (noQueries hr).2
    exact (max_le sb rb).trans (hb v _ ⟨le_rfl,seen.le.trans (Nat.zero_le _)⟩)

def degree (k : ℕ) (z : ℕ × ℕ) :=
  ((z.1 + z.2 + 1) * (2 * Tables.depth z.1 z.2 + 2 * z.1 + 1) + 1) * k

theorem computable (k : ℕ) : Computable (degree k) := by
  unfold degree Tables.depth beta nu
  apply Primrec.to_comp
  repeat' first
    | exact Primrec.fst | exact Primrec.snd | exact Primrec.const _
    | apply Primrec.nat_add.comp | apply Primrec.nat_mul.comp | apply Primrec.nat_sub.comp

theorem exponent (u : Task) (B k : ℕ) :
    (2 + u.scale + B)^k ≤ (2 + dim u.I + B)^degree k (u.m,u.d) := by
  let s := 2 + dim u.I + B
  have hs : 2 ≤ s := by unfold s; omega
  have ext (a : ℕ) : s + a ≤ s^(a+1) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ]
      exact le_trans (show s + (a+1) ≤ (s+a)*2 by omega) (Nat.mul_le_mul ih hs)
  have w : u.base ≤ s^(u.m + u.d + 1) :=
    le_trans (by unfold base s; omega) (ext (u.m+u.d))
  let r := (u.m+u.d+1)*u.power
  have h₁ : u.scale ≤ s^r := by
    unfold r; rw [pow_mul]; exact Nat.pow_le_pow_left w _
  have h₂ : s ≤ s^r := Nat.le_self_pow (by unfold r power; positivity) _
  change _ ≤ s^((r+1)*k)
  rw [pow_mul,pow_succ]
  apply Nat.pow_le_pow_left
  have : 2+B ≤ s := by unfold s; omega
  exact le_trans (show 2 + u.scale + B ≤ s^r * 2 by omega) (Nat.mul_le_mul_left _ hs)

theorem solve :
    ∃ (p : Code) (c b : ℕ), ∀ u : Task, ∀ H : ℕ, u.h ≤ H →
      ∀ (L : Finset (Finset (Fin u.I.n))), RingFamily L →
      ∀ f : Finset (Fin u.I.n) → ℚ, SubmodularOn L f →
      Covered L u.I.g u.I.a u.I.r u.I.T f u.h →
      Solves u.e H p (degree c (u.m,u.d)) (degree b (u.m,u.d)) L u.I.g u.I.a u.I.r u.I.T f := by
  obtain ⟨p,c,b,hp⟩ := prepRun
  obtain ⟨s,l,j,hs⟩ := finalRun
  have y : Time scale (fun u ↦ u.scale + 2) := Small.base.add (.const 2)
  have cap : Time scale (fun u ↦ unitCost (capacity u.e u.h u.I)) :=
    (((Small.const 8).mul (((build.words.add rows).add storage))).add (.const 80)).pow 2
  have bound : Time scale (fun u ↦ (u.scale+2)^c +
      (cost u.I.n u.h * unitCost (capacity u.e u.h u.I) + (u.scale+2)^l + 1) + 1) :=
    ((y.pow c).add (((charge.mul cap).add (y.pow l)).add (.const 1))).add (.const 1)
  obtain ⟨C,hC⟩ := bound.bound
  refine ⟨.comp p (.comp collect s), C,b+j+1, ?_⟩
  intro u H allow L hL f hf cover
  obtain ⟨t,ht,wt,bt⟩ := hp u
  have probes : Probe (oracleCall L f H) (capacity u.e u.h u.I) u.data.width u.requests
      collect (valid L f) (fun b : ReplyVec u.I.n u.h ↦ (prefixValue u.e u.I).pair (replies b))
      (cost u.I.n u.h) ((u.I.n+1)^(2*u.h+1)) :=
    workAt allow _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)) (front_width u.e u.I)
      ((Nat.le_add_left ..).trans (Nat.le_add_right ..)) (Nat.le_add_left ..)
  unfold Solves
  apply quiet ht
  rw [WithRequests,RunSpec.comp]
  apply probes
  intro v hv a ha
  obtain ⟨z,hz,wz,bz⟩ := hs ⟨u,v⟩
  apply quiet hz
  obtain ⟨soundness,all⟩ := coverage hL hf hv
  refine ⟨correct u.e soundness all cover,?_,?_,?_⟩
  · simp only [Cost.join,(noQueries ht).1,(noQueries hz).1,ha.calls,zero_add,add_zero]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · have h := le_trans (Nat.succ_le_succ (Nat.add_le_add wt
      (Nat.succ_le_succ (Nat.add_le_add ha.work wz)))) (hC u)
    exact h.trans (by simpa only [dim, Nat.add_zero, Nat.add_comm 2] using exponent u 0 C)
  · have hw : (joint ⟨u,v⟩).width ≤ max u.data.width a.seen :=
      max_le ((width u.e u.I).le.trans (le_max_left _ _)) ((le_max_right _ _).trans ha.out)
    exact (bits bt ha.bits bz hw).trans (exponent u _ _)

end GroupOptimization.CongruencySubmodular.Offers.Runtime.Task
