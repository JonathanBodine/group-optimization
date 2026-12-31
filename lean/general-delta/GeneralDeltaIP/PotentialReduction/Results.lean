import GeneralDeltaChallenges.PotentialReduction
import GeneralDeltaIP.PanelSites.Results
import GeneralDeltaIP.PairPricing.Check
import GeneralDeltaIP.Preprocess.Results

/-! # Recover the physical proposal from a farm bid and test the original equations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Matrix Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


open Terminals Certificates TrimodularIP.Margin

namespace SiteProof

variable {J : Base} {I : Gain.Box J.n} {c : Fin J.n → ℤ} {q t : ℕ}
  {U : Farm t J.n} {π : ∀ i, Fin (U.N i) → Fin J.n} {r : U.Bid}

private theorem validate (assign : Assigned q J I c U π)
    (answer : U.Quality (U.parts π J.L.γ) J.L.r r) :
    let x := U.recover π r.word
    J.optimal I c (if r.yes ∧ J.T *ᵥ x = J.f then withResult (.integerVector x)
      else noResult) := by
  intro x
  have word : U.parts π x = r.word := Farm.parts_recover (U := U) assign.bijective r.word
  have win (y) (hy : J.feasible I y) : U.beats r (U.parts π y) := by
    obtain ⟨h,accept⟩ := assign.forward y hy.1 hy.2.1
    exact answer.2 h _ accept ((assign.gain J.L.γ y).trans hy.2.2)
  have exactness (consistent : ∃ z, J.T *ᵥ z = J.f) (yes : r.yes) : J.feasible I x := by
    obtain ⟨⟨h,accept⟩,mark⟩ := answer.1 yes
    rw [← word] at accept mark
    have hx := assign.reverse consistent h x accept
    exact ⟨hx.1,hx.2,(assign.gain J.L.γ x).symm.trans mark⟩
  split
  · rename_i ok
    refine .inr ⟨x,rfl,exactness ⟨x,ok.2⟩ ok.1,fun y hy ↦ ?_⟩
    have best := (win y hy).2
    rw [← word,assign.price,assign.price] at best
    exact neg_le_neg_iff.mp best
  · rename_i bad
    refine .inl ⟨rfl,?_⟩
    rintro ⟨y,hy⟩
    have yes := (win y hy).1
    exact bad ⟨yes,(exactness ⟨y,hy.2.1⟩ yes).2.1⟩

private theorem validateCode {Ω : Type} {src : Ω → Value} {J : Ω → Base}
    {I : ∀ i, Gain.Box (J i).n} {c x : ∀ i, Fin (J i).n → ℤ} {yes : Ω → Prop}
    (data : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (flag : Binary src (fun i ↦ .bit (decide (yes i))))
    (word : Binary src (fun i ↦ .integerVector (x i))) :
    Binary src (fun i ↦ if yes i ∧ (J i).T *ᵥ x i = (J i).f then
      withResult (.integerVector (x i)) else noResult) := by
  have test := Duo.checkCode (J := J) (I := I) (c := c) (x := x) data word
  refine Binary.map data.fst (flag.pair (test.pair word)) fun E h ↦ ?_
  exact (h.fst.conj h.snd.fst).ite ((Run.yes E).both h.snd.snd) ((Run.no E).both (Run.no E))

end SiteProof

theorem potentialReduction : PotentialReduction := by
  intro solve q C _ g
  apply Base.compile
  intro Ω J ready I c
  let src := fun i ↦ (J i).input (I i) (c i)
  have arg : Binary src src := Binary.arg _ _
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst
  choose F y info using fun i ↦ (ready i).display
  have datum : Binary src y := (arg.snd.snd.fst.congr (fun i ↦ (info i).2.2.2)).snd
  have supplied (i) : Shore.supplied q (J i).n (Binary.dual (Cap.rowSpace (J i).T)) (y i) := by
    have eq : Binary.dual (Cap.rowSpace (J i).T) = (F i).space := (info i).2.1
    rw [eq]
    exact (info i).2.2.1
  obtain ⟨t,U,π,farms,keys,labels,assign⟩ := prepareSites
    (J := J) (I := I) (c := c) (bitData_iff.mpr arg) (bitData_iff.mpr datum)
    (fun i ↦ (ready i).full) supplied
  have lim : Binary src (fun i ↦ .idx (panelBound (J i).n)) := by
    refine Binary.map seed (bitData_iff.mp keys) fun E d ↦ ?_
    have n := d.len
    exact n.mul ((n.mul (Run.const E 3)).mul (n.mul (n.mul (Run.const E 2))))
  obtain ⟨r,enc,quality⟩ := solve (F := U) (L := fun i ↦ (J i).L)
    (γ := fun i ↦ (U i).parts (π i) (J i).L.γ) (q := q) (g := g)
    (bitData_iff.mpr seed) farms (bitData_iff.mpr arg.snd.snd.snd.fst) labels
    (fun i ↦ (assign i).valid) (fun i ↦ (assign i).packed) (fun i ↦ (ready i).order)
    (bitData_iff.mpr lim) (fun i ↦ (assign i).limits)
  have bid := bitData_iff.mp enc
  have word := Farm.recoverBits (U := U) (π := π) (x := fun i ↦ (r i).word)
    (bitData_iff.mpr seed) keys (bitData_iff.mpr bid.snd)
  exact (SiteProof.validateCode (J := J) (I := I) (c := c)
    (x := fun i ↦ (U i).recover (π i) (r i).word) (yes := fun i ↦ (r i).yes)
    arg bid.fst (bitData_iff.mp word)).result
    fun i ↦ SiteProof.validate (assign i) (quality i)

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
