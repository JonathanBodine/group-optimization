import GeneralDeltaIP.FlowJourney.Follow

/-! # Enumerating the exceptional tables and combining the path answers -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
    {Ω : Type} {E : Env Ω} {src : Ω → Value} {e : Fin g ≃ G} {K : Ω → Instance G}

theorem fromBoard : FromBoard := by
  intro build search sound covers bounds traces piece sparse restrict chain r G _ _ g e P C U c u
  obtain ⟨D,choose⟩ := bounds G
  obtain ⟨N,n,prices⟩ := build piece sparse restrict r e D
  obtain ⟨M,L,extract⟩ := choose P C U N c u n
  refine ⟨M,?_⟩
  intro B H proper smaller Ω src J t I R A hs hd ht ha ok pos full good
  have seed : Binary src (fun _ ↦ Seed.seed true) := bitData_iff.mp hs
  have data := bitData_iff.mp hd
  let τ := fun i ↦ (t i : ℚ) / U
  let b := fun i ↦ τ i / C
  have τcode : Binary src (fun i ↦ .rat (τ i)) :=
    Journey.ratio seed (bitData_iff.mp ht) u
  have bcode := Journey.ratio seed τcode c
  have tp (i) : 0 < τ i := div_pos (by exact_mod_cast pos i) (by positivity)
  have bp (i) : 0 < b i := div_pos (tp i) (by positivity)
  have le (i) : b i ≤ τ i := div_le_self (tp i).le (by exact_mod_cast c)
  obtain ⟨s,guess,list,rich⟩ := sparse L e (J := J) hs hd
  have arr := bitData_iff.mp list
  have size := Binary.map seed arr fun _ h ↦ h.len
  let arg := Binary.arg (fun i : Steps s ↦ src i.1) (fun i ↦ .idx i.2.val)
  have ss := arg.fst.seq (seed.pull Sigma.fst)
  have dd := arg.fst.seq (data.pull Sigma.fst)
  have aa := arg.fst.seq ((bitData_iff.mp ha).pull Sigma.fst)
  have tt := arg.fst.seq (τcode.pull Sigma.fst)
  have bb := arg.fst.seq (bcode.pull Sigma.fst)
  have gg := arg.fst.seq (arr.pull Sigma.fst)
  let d := fun i : Steps s ↦ guess i.1 i.2
  have base : Binary (fun i : Steps s ↦ .pair (src i.1) (.idx i.2.val))
      (fun i ↦ (J i.1).keys (d i)) :=
    Binary.map ss (gg.pair arg.snd) fun _ h ↦ h.fst.get (i := fun i ↦ i.2) h.snd
  obtain ⟨m,w,start,stop,offers,all⟩ := prices H proper smaller P M B
    (J := fun i : Steps s ↦ J i.1) (E := fun i ↦ I i.1) (R := fun i ↦ R i.1)
    (A := fun i ↦ A i.1) (τ := fun i ↦ τ i.1) (b := fun i ↦ b i.1) (d := d)
    ss.finish dd.finish aa.finish tt.finish bb.finish base.finish
    (fun i ↦ ok i.1) (fun i ↦ full i.1) (fun i ↦ bp i.1) (fun i ↦ le i.1) (fun i ↦ good i.1)
  obtain ⟨v,code,solved⟩ := Journey.follow search sound chain
    (K := fun i : Steps s ↦ J i.1) (w := w) (d := d) ss dd base start stop offers
    (fun i ↦ ok i.1) all
  obtain ⟨out,hout,best⟩ := Partition.best (K := J) (B := fun i j ↦ v ⟨i,j⟩)
    seed data (Binary.tab size code)
  refine ⟨fun i ↦ (out i).yes,fun i ↦ (out i).x,bitData_iff.mpr hout,fun i ↦ ⟨?_,?_⟩⟩
  · intro yes
    obtain ⟨j,hj⟩ := (best i).1 yes
    change (J i).feasible (out i).x
    rw [hj] at yes ⊢
    exact (solved ⟨i,j⟩).1 yes
  intro z opt big lo hi rare
  obtain ⟨y,Ls,tr⟩ := traces (R i) (full i) (ok i) z opt
  have eq : cost (J i).T y = cost (J i).T z :=
    le_antisymm (tr.best.2 z opt.1) (opt.2 y tr.best.1)
  have same : (J i).excess y = (J i).excess z := by rw [excess,excess,eq]
  rw [← same] at big lo hi
  obtain ⟨W,F,num,total,include',small,light⟩ :=
    extract (ok i) tr (pos i) big lo hi (good i) rare
  obtain ⟨j,hj⟩ := rich i ((J i).setAside F y) ((Journey.sparse F).trans small)
  let a : Steps s := ⟨i,j⟩
  have aside : d a = (J i).setAside F y := hj
  have cert := all a
  rw [aside] at cert
  obtain ⟨path,hpath,bound⟩ :=
    covers (ok i) tr (good i) cert num total include' light
  have win := (solved a).2
  rw [aside] at win
  obtain ⟨yes,low⟩ := win path hpath
  obtain ⟨tag,min⟩ := (best i).2 j yes
  exact ⟨tag,min.trans (low.trans (bound.trans eq.le))⟩

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
