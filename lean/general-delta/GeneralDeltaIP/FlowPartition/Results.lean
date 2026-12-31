import GeneralDeltaIP.FlowPartition.Trial

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Partition

variable {G : Type} [AddCommGroup G] {n s g r : ℕ} {J : Instance G}


theorem captures {m : ℕ} (e : Fin g ≃ G) (w : Fin m → J.Word)
    (B : Fin (tasks J m g) → Marks.Bid J.T)
    (ok : J.Ready r) (rich : ∀ y, (Few.diff J y).card ≤ 2 → ∃ j, w j = y)
    (tested : ∀ j, matchGoal (proposal J w j) (e (Graphic.Grid.col j)) (B j))
    (z : J.Word) (hz : J.optimal z) (gap : J.excess z < 2 * J.q.R) :
    ∃ j, (B j).yes ∧ cost J.T (B j).x ≤ cost J.T z := by
  obtain ⟨i,active,small⟩ := ok.quoted.cover z hz.1.1 gap
  obtain ⟨c,hc⟩ := ((live J).range_orderEmbOfFin rfl).ge
    (show i ∈ live J from mem_filter.mpr ⟨mem_univ _,active⟩)
  change cuts J c = i at hc
  let S := J.q.shore i
  let D := side J S (patch J S z)
  obtain ⟨k,hk⟩ := rich (patch J S z) (size small)
  obtain ⟨x,y,hxy⟩ := cover ok.valid S z
  change D.join x y = z at hxy
  let a := mark D.menu x
  let j : Fin (tasks J m g) := Graphic.Grid.pack (Graphic.Grid.pack c k) (e.symm a)
  have hit : matchGoal D a (B j) := by
    have eq : proposal J w j = D := by simp [proposal,j,hc,hk,D,S]
    have key : e (Graphic.Grid.col j) = a := by simp [j]
    simpa only [eq,key] using tested j
  exact ⟨j,by simpa only [hxy] using hit.2 x y (hxy.symm ▸ hz.1) rfl⟩

variable {Ω : Type} {src : Ω → Value} {e : Fin g ≃ G} {K : Ω → Instance G}
    {m : Ω → ℕ} {B : ∀ i, Fin (m i) → Marks.Bid (K i).T}

omit [AddCommGroup G] in
theorem best (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (K i).input e))
    (list : Binary src (fun i ↦ .vec (m i) fun j ↦ (B i j).data)) :
    ∃ b : ∀ i, Marks.Bid (K i).T, Binary src (fun i ↦ (b i).data) ∧
      ∀ i, ((b i).yes → ∃ j, b i = B i j) ∧
        ∀ j, (B i j).yes → (b i).yes ∧ cost (K i).T (b i).x ≤ cost (K i).T (B i j).x := by
  let b (i : Ω) : Marks.Bid (K i).T :=
    if h : 0 < m i then B i (pick (Marks.winner (K i).s (B i) h))
    else ⟨False,(K i).x⟩
  refine ⟨b,?_,?_⟩
  · have test : Binary src (fun i ↦ .bit (decide (0 < m i))) :=
      Binary.map seed list fun E h ↦ (Run.zero E).lt h.len
    refine Binary.split (C := fun i ↦ 0 < m i) test ?_ ?_
    · let P := {i // 0 < m i}
      refine Binary.map (seed.pull Subtype.val) ((data.fst.snd.pair list).pull Subtype.val)
        fun _ h ↦ ?_
      refine (Marks.winnerCode (T := fun i : P ↦ (K i.1).T) (v := fun i ↦ B i.1)
        (e := e) h.fst h.fst.len h.snd (fun i ↦ i.2)).congr fun i ↦ ?_
      rw [show b i.1 = _ from dite_eq_left i.2]
    refine Binary.map (seed.pull Subtype.val) (data.snd.fst.pull Subtype.val) fun E h ↦ ?_
    exact ((Run.no E).both h).congr fun i ↦ by simp [b,i.2,Marks.Bid.data,output,Instance.keys]
  intro i
  by_cases ht : 0 < m i
  · have h : Marks.past (K i).s (K i).s = univ := by ext; simp [Marks.past]
    unfold b
    rw [dite_eq_left ht]
    exact ⟨fun _ ↦ ⟨_,rfl⟩,fun j hj ↦ by
      simpa only [Marks.price,h,cost] using pick_spec (Marks.winner (K i).s (B i) ht) j hj⟩
  exact ⟨by simp [b,ht],fun j ↦ (ht (Nat.zero_lt_of_lt j.isLt)).elim⟩

end Partition

open GroupOptimization.GeneralDeltaIP.Flow.Tables.Partition in
theorem cutPrice : CutPrice := by
  intro r G _ g e solve Ω src J seed data ok
  obtain ⟨m,w,code,rich⟩ := sparse 2 e (J := J) seed data
  have base := bitData_iff.mp seed
  have arg := bitData_iff.mp data
  obtain ⟨B,list,hB⟩ := trials (K := J) (W := w) solve base arg (bitData_iff.mp code) ok
  obtain ⟨b,out,hb⟩ := best (K := J) (B := B) base arg list
  refine ⟨fun i ↦ (b i).yes,fun i ↦ (b i).x,bitData_iff.mpr out,fun i ↦ ⟨?_,?_⟩⟩
  · intro yes
    obtain ⟨j,hj⟩ := (hb i).1 yes
    change (J i).feasible (b i).x
    rw [hj] at yes ⊢
    exact (hB i j).1 yes
  intro z hz gap
  obtain ⟨j,yes,le⟩ := captures e (w i) (B i) (ok i) (rich i) (hB i) z hz gap
  obtain ⟨win,lower⟩ := (hb i).2 j yes
  exact ⟨win,lower.trans le⟩

end GroupOptimization.GeneralDeltaIP.Flow.Tables
