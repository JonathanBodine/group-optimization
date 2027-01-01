import GeneralDeltaChallenges.AstraDiskTables
import GeneralDeltaIP.Paper3.Repair
import GeneralDeltaIP.Paper3.BoundaryInterpolation
import GeneralDeltaIP.RepairUniform.Results
import GeneralDeltaIP.RepairFinish.Results

/-! # Uniform interpolation and explicit thinning -/

noncomputable section
set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Relations Paper.S3 PairRepair SquareTest Finset

theorem allBases : AllBases :=
  ⟨Interpolation.smallChange, Interpolation.findMinimal, Interpolation.betweenTables,
    Interpolation.uniform, Boundary.basisInterpolation⟩

theorem wholeChart : WholeChart := ⟨CyclicTest.sampleSparse, CyclicTest.sampleBoth⟩

theorem boundaryTests : BoundaryTests :=
  ⟨tableBound,matrixTables,fourTimes,evenRepair,simultaneousRepair,Boundary.gridBound⟩

/- Adapted from Paper II, GroupOptimization.Combinatorics.PairRamsey.
Its first-colour lemma is private. The last thinning here is sharp enough
for the displayed numerical threshold in D.43. -/
private def ramseyBound (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => c * ramseyBound c m + 1

/-- Thin the set successively until each edge color depends only on its first vertex. -/
private theorem first_color_subset {n c : ℕ} (hc : 0 < c) (color : Fin n → Fin n → Fin c)
    (m : ℕ) (A : Finset (Fin n)) (hA : ramseyBound c m ≤ A.card) :
    ∃ S ⊆ A, S.card = m ∧ ∃ label : Fin n → Fin c,
      ∀ i ∈ S, ∀ j ∈ S, i < j → color i j = label i := by
  classical
  let zero : Fin c := ⟨0, hc⟩
  induction m generalizing A with
  | zero => exact ⟨∅, by simp, rfl, fun _ => zero, by simp⟩
  | succ m ih =>
    change c * ramseyBound c m + 1 ≤ A.card at hA
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    let a := A.min' hne
    have ha : a ∈ A := Finset.min'_mem A hne
    have hsize : (Finset.univ : Finset (Fin c)).card * ramseyBound c m ≤ (A.erase a).card := by
      simp only [Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem ha]
      omega
    obtain ⟨k, _, hk⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      (fun j (_ : j ∈ A.erase a) => Finset.mem_univ (color a j))
      ⟨zero, Finset.mem_univ _⟩ hsize
    obtain ⟨T, hT, hcard, label, hl⟩ := ih _ hk
    have memT {i} (hi : i ∈ T) : i ∈ A.erase a ∧ color a i = k := Finset.mem_filter.mp (hT hi)
    have haT : a ∉ T := fun ha' => (Finset.mem_erase.mp (memT ha').1).1 rfl
    refine ⟨insert a T, Finset.insert_subset ha (fun i hi => (Finset.mem_erase.mp (memT hi).1).2),
      by rw [Finset.card_insert_of_notMem haT, hcard], fun i => if i = a then k else label i, ?_⟩
    intro i hi j hj hij
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (lt_irrefl _ hij).elim
      · simpa using (memT hj).2
    · have hia := (Finset.mem_erase.mp (memT hi).1).1
      rcases Finset.mem_insert.mp hj with rfl | hj
      · have hai : a ≤ i := Finset.min'_le A _ (Finset.mem_erase.mp (memT hi).1).2
        exact (not_lt_of_ge hai hij).elim
      · simpa [hia] using hl i hi j hj hij


private theorem cheap (b t : ℕ) : ramseyBound b t ≤ (b+1)^t := by
  induction t with
  | zero => simp [ramseyBound]
  | succ t ih =>
    rw [ramseyBound,pow_succ',add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.one_le_iff_ne_zero.mpr (by positivity))

theorem thinning : Thinning := by
  intro a b m n ha hb _ big term pair
  obtain ⟨x,_,hx⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (fun i (_ : i ∈ univ) ↦ mem_univ (term i))
    ⟨⟨0,ha⟩,mem_univ _⟩ (n := (b+1)^(b*m)) (by simpa using big)
  obtain ⟨T,sub,size,label,eq⟩ := first_color_subset hb pair (b*m) _ ((cheap _ _).trans hx)
  obtain ⟨y,_,hy⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (fun i (_ : i ∈ T) ↦ mem_univ (label i))
    ⟨⟨0,hb⟩,mem_univ _⟩ (n := m) (by simp [size])
  obtain ⟨S,hs,card⟩ := exists_subset_card_eq hy
  let e := S.orderEmbOfFin card
  have mem (i) : e i ∈ T ∧ label (e i) = y :=
    mem_filter.mp (hs (S.orderEmbOfFin_mem card i))
  exact ⟨e,x,y,fun i ↦ (mem_filter.mp (sub (mem i).1)).2, fun i j lt ↦
    (eq _ (mem i).1 _ (mem j).1 (e.strictMono lt)).trans (mem i).2⟩

private abbrev bit := ZMod 2

private def ok (a b c d : Bits (Fin 3)) :=
  (∀ i, (a i = 0 ∨ b i ≠ 0) ∧ (c i = 0 ∨ d i ≠ 0)) ∨
  (∀ i, (b i = 0 ∨ a i ≠ 0) ∧ (d i = 0 ∨ c i ≠ 0)) ∨
  (∀ i, (a i = 0 ∨ b i = 0) ∧ (c i = 0 ∨ d i = 0))

private instance (a b c d : Bits (Fin 3)) : Decidable (ok a b c d) := by
  unfold ok
  infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem conflict (a c : Bits (Fin 3)) :
    ¬ (ok a c (a + Laminar.triple false) (c + Laminar.triple true) ∧
       ok a c a (c + Laminar.triple true) ∧ ok a c (a + Laminar.triple false) c) := by
  have check : ∀ x y z u v w : bit,
      let a := ![x,y,z]
      let c := ![u,v,w]
      ¬ (ok a c (a + Laminar.triple false) (c + Laminar.triple true) ∧
       ok a c a (c + Laminar.triple true) ∧ ok a c (a + Laminar.triple false) c) := by decide
  have eq (x : Bits (Fin 3)) : ![x 0,x 1,x 2] = x := by ext i; fin_cases i <;> rfl
  simpa only [eq] using check (a 0) (a 1) (a 2) (c 0) (c 1) (c 2)

private theorem ok_of_nested {I : Type} {x y : Bits I} (nest : Interpolation.nested x y)
    (u v : Fin 3 → I) : ok (x ∘ u) (y ∘ u) (x ∘ v) (y ∘ v) := by
  rcases nest with h|h|h
  · exact .inl fun i ↦ ⟨or_iff_not_imp_left.mpr (fun e ↦ h e),
      or_iff_not_imp_left.mpr (fun e ↦ h e)⟩
  · exact .inr (.inl fun i ↦ ⟨or_iff_not_imp_left.mpr (fun e ↦ h e),
      or_iff_not_imp_left.mpr (fun e ↦ h e)⟩)
  have aux (i) : x i = 0 ∨ y i = 0 :=
    or_iff_not_imp_left.mpr fun e ↦ not_ne_iff.mp (Set.disjoint_left.mp h e)
  exact .inr (.inr fun i ↦ ⟨aux _,aux _⟩)

theorem threeCopies : ThreeCopies := by
  rintro I J f ⟨u,v,T,B,_,_,diag,up,_⟩ lam
  apply conflict (T false) (T true)
  have d (i a) : f (u i a) ∘ v i = T a + Laminar.triple a := funext (diag i a)
  have h (i j a) (lt : i < j) : f (u i a) ∘ v j = T a := funext (up i j lt a)
  have pair (i j l k) := ok_of_nested (lam (u i false) trivial (u j true) trivial) (v l) (v k)
  exact ⟨by simpa only [d,h 0 1 _ (by decide)] using pair 0 0 1 0,
    by simpa only [d,h 0 2 _ (by decide),h 1 2 _ (by decide),h 0 1 _ (by decide)]
      using pair 0 1 2 1,
    by simpa only [d,h 0 2 _ (by decide),h 1 2 _ (by decide),h 0 1 _ (by decide)]
      using pair 1 0 2 1⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
