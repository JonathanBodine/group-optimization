import GeneralDeltaChallenges.TrackLists
import GeneralDeltaIP.TrackCells.Results

/-! # Grouping scores within each row output class -/

namespace GroupOptimization.GeneralDeltaIP.Track

open Function Relations Border
open scoped Classical

private theorem bit_count {S : Type} [Fintype S] {h : ℕ} (size : Fintype.card S ≤ h) :
    Fintype.card (Bits S) ≤ 2^h := by
  simp only [Bits,Fintype.card_fun,ZMod.card]
  exact Nat.pow_le_pow_right (by decide) size

private theorem pool_mono {k a b : ℕ} (le : a ≤ b) : pool k a ≤ pool k b :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul le le))
    (Nat.pow_le_pow_right (by decide) le)

private theorem combine {R Y K : Type} [Fintype Y] (out : R → Y) (x : K → R → ℤ)
    {n m : ℕ} (cap : Fintype.card Y * n ≤ m)
    (group : ∀ y, ∃ f : ↥(cell out y) → Fin n,
      ∀ l, oriented (fun d i ↦ x d i.val) (cell f l)) :
    ∃ c : R → Fin m, ∀ j, (∀ i ∈ cell c j, ∀ l ∈ cell c j, out i = out l) ∧
      oriented x (cell c j) := by
  choose f orient using group
  let L := Y × Fin n
  have count : Fintype.card L ≤ m := by simpa [L]
  let code (l : L) := Fin.castLE count (Fintype.equivFin L l)
  have inj : Injective code := fun _ _ eq ↦ (Fintype.equivFin L).injective
    (Fin.ext (congrArg (@Fin.val m) eq))
  let index (i : R) := f (out i) ⟨i,rfl⟩
  have atRow (i : R) (y : Y) (hy : out i = y) :
      f y ⟨i,hy⟩ = index i := by subst y; rfl
  let c (i : R) := code (out i,index i)
  refine ⟨c,fun j ↦ ?_⟩
  have same (i : R) (hi : i ∈ cell c j) (l : R) (hl : l ∈ cell c j) :
      out i = out l ∧ index i = index l :=
    Prod.mk.inj (inj ((show c i = j from hi).trans (show c l = j from hl).symm))
  refine ⟨fun i hi l hl ↦ (same i hi l hl).1,?_⟩
  rcases (cell c j).eq_empty_or_nonempty with empty | ⟨l,hl⟩
  · exact ⟨fun _ ↦ false,fun _ _ i hi ↦ (Set.notMem_empty i (empty.subset hi)).elim⟩
  obtain ⟨s,order⟩ := orient (out l) (index l)
  have mem (i : R) (hi : i ∈ cell c j) :
      (⟨i,(same i hi l hl).1⟩ : cell out (out l)) ∈ cell (f (out l)) (index l) :=
    (atRow i _ (same i hi l hl).1).trans (same i hi l hl).2
  exact ⟨s,fun a b i hi u hu ↦ order a b _ (mem i hi) _ (mem u hu)⟩

theorem rowClasses_of_scores (sp : SplitScores) : RowClasses := by
  intro h
  obtain ⟨k,test⟩ := sp h
  refine ⟨2^h * pool k (2^h),?_⟩
  intro R C S T _ _ _ _ hs ht A good
  let x (d : Bits T) (i : R) := ((score A d i).val : ℤ)
  have bound := Nat.mul_le_mul (bit_count hs) (pool_mono (k := k) (bit_count ht))
  refine combine A.out x bound (fun y ↦ ?_)
  exact groupAll (fun d (i : cell A.out y) ↦ x d i.val) k
    (test hs ht A Subtype.val good Subtype.val_injective
      (fun i j ↦ (show A.out i.val = y from i.property).trans
        (show A.out j.val = y from j.property).symm))

end GroupOptimization.GeneralDeltaIP.Track
