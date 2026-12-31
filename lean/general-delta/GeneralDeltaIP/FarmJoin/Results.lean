import GeneralDeltaIP.FarmJoin.Baseline
import GeneralDeltaIP.FarmJoin.Merge
import GeneralDeltaIP.FarmExceptions.Legal

/-! # Pricing by nested maximization over exceptions and trial centres -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open GroupSFM GroupSFM.Machine TrimodularIP.Margin

private theorem through {Ω : Type} {src x : Ω → Value} (m : Ω → ℕ) (h : BitData src x) :
    BitData (fun u : Steps m ↦ .pair (src u.1) (.idx u.2.val)) (fun u ↦ x u.1) := by
  let key := Binary.arg (fun i : Steps m ↦ src i.1) (fun i ↦ .idx i.2.val)
  exact bitData_iff.mpr (key.fst.seq ((bitData_iff.mp h).pull Sigma.fst))

private theorem entry {Ω : Type} {src : Ω → Value} {m : Ω → ℕ}
    {x : ∀ i, Fin (m i) → Value} (seed : BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)))
    (h : BitData src (fun i ↦ .vec (m i) (x i))) :
    BitData (fun u : Steps m ↦ .pair (src u.1) (.idx u.2.val)) (fun u ↦ x u.1 u.2) := by
  let key := Binary.arg (fun i : Steps m ↦ src i.1) (fun i ↦ .idx i.2.val)
  have data := bitData_iff.mp (through m h)
  exact bitData_iff.mpr (Binary.map (bitData_iff.mp (through m seed)) (data.pair key.snd)
    fun _ u ↦ u.fst.get (i := fun i ↦ i.2) u.snd)

private def BranchPricing (select : Site.Selector) : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {q g : ℕ} {n s p : Ω → ℕ}
    {F : ∀ i, Farm (n i) (s i)} {L : ∀ i, Labelling.{0} (p i)}
    {γ : ∀ i j, Fin ((F i).N j) → (L i).G} {B : Ω → ℕ},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (F i).input) →
    BitData src (fun i ↦ (L i).input) →
    BitData src (fun i ↦ .vec (s i) fun j ↦ .labels (L i).e (γ i j)) →
    (∀ i, (F i).Valid) → (∀ i, (F i).Packed q) → (∀ i, (L i).m ≤ g) →
    BitData src (fun i ↦ .idx (B i)) → (∀ i, (F i).Limits (B i)) →
    ∃ r : ∀ i, (F i).Bid, BitData src (fun i ↦ (r i).input) ∧
      ∀ i, (F i).BaselineAnswer select (γ i) (L i).r (r i)

private theorem branches (trials : FarmTrials) (rounds : FarmRound) :
    ∃ select, SelGood select ∧ BranchPricing select := by
  obtain ⟨select, good, solve⟩ := rounds
  refine ⟨select, good, ?_⟩
  intro Ω src q g n s p F L γ B seed farm labels tags valid packed small radius limits
  obtain ⟨m,y,list,cover⟩ := trials g seed farm radius valid limits
  have count : BitData src (fun i ↦ .idx (m i)) :=
    bitData_iff.mpr (Binary.map (bitData_iff.mp seed) (bitData_iff.mp list) fun _ u ↦ u.len)
  obtain ⟨v,code,ok⟩ := solve (F := fun i : Steps m ↦ F i.1) (L := fun i ↦ L i.1)
    (γ := fun i ↦ γ i.1) (y := fun i ↦ y i.1 i.2)
    (through m seed) (through m farm) (through m labels) (through m tags)
    (fun i ↦ valid i.1) (fun i ↦ packed i.1) (fun i ↦ small i.1) (entry seed list)
  obtain ⟨a,out,win⟩ := Farm.mergeTable (b := v) seed farm count code
  refine ⟨a,out,fun i ↦ ⟨?_,?_⟩⟩
  · intro yes
    obtain ⟨j,eq⟩ := (win i).1 yes
    rw [← eq] at yes ⊢
    exact (ok ⟨i,j⟩).1 yes
  · intro h start
    have card : Fintype.card (L i).G ≤ g := by
      rw [Fintype.card_congr (L i).e.symm, Fintype.card_fin]
      exact small i
    obtain ⟨j,better⟩ := Farm.cover_baseline (r := fun j ↦ v ⟨i,j⟩) (γ := γ i) (a := (L i).r)
      good (valid i) card (cover i) (fun j ↦ ok ⟨i,j⟩) h start
    exact (win i).2 j _ better

theorem farmJoin : FarmJoin := by
  intro exceptions trials rounds
  obtain ⟨select,good,solve⟩ := branches trials rounds
  intro Ω src q g n s p F L γ B seed farm labels tags valid packed small radius limits
  obtain ⟨m,I,count,list,narrow,cover⟩ := exceptions (γ := γ)
    seed farm radius labels tags valid limits small
  let R := fun i : Steps m ↦ (F i.1).restrict (I i.1 i.2)
  obtain ⟨v,code,ok⟩ := solve (F := R) (L := fun i ↦ L i.1) (γ := fun i ↦ γ i.1)
    (through m seed) (entry seed list) (through m labels) (through m tags)
    (fun i ↦ (narrow i.1 i.2).valid (valid i.1)) (fun i ↦ (narrow i.1 i.2).packed (packed i.1))
    (fun i ↦ small i.1) (through m radius) (fun i ↦ (narrow i.1 i.2).limits (limits i.1))
  let bids : ∀ i : Steps m, (F i.1).Bid := fun i ↦ ⟨(v i).yes, (v i).word⟩
  obtain ⟨a,out,win⟩ := Farm.mergeTable (b := bids) seed farm count code
  refine ⟨a,out,fun i ↦ ⟨?_,?_⟩⟩
  · intro yes
    obtain ⟨j,eq⟩ := (win i).1 yes
    rw [← eq] at yes ⊢
    obtain ⟨⟨h,ha⟩,same⟩ := (ok ⟨i,j⟩).1 yes
    exact ⟨⟨h,(narrow i j).accepts ha⟩,same⟩
  · intro h x accepts goal
    obtain ⟨j,hb,same,le⟩ := cover i select good h x accepts
    obtain ⟨yes,better⟩ := (ok ⟨i,j⟩).2 h ⟨hb,same.trans goal⟩
    exact (win i).2 j x ⟨yes, le.trans better⟩

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
