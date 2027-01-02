import GroupOptimization.DeltaModularIP.Shared.RailOrder.RailOrientFirst
import GroupOptimization.DeltaModularIP.Shared.Rails.Sides

/-! # The second rail can run in either prescribed direction -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RailOrder

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest Records Rails RailPlan

variable {I J K X Y E M F R C S T W : Type}
    {d h k m n p r s t l b : ℕ}

theorem transformInvol (rev : Bool) : Involutive (transform (m := m) rev) := by
  intro i
  cases rev <;> simp [transform]

private theorem atSample {P : J → Bits (Rim n)} (q : Pattern P h (p*4))
    (rev : Bool) (i : Fin p) :
    Positions (fun j ↦ q.gaps (transform rev (item i j))) (q.diag - eraser q rev)
      (q.low - q.high) := by
  refine ⟨fun _ ↦ q.distinct _,?_,?_⟩
  · intro j k ne a b
    have neq : transform rev (item i j) ≠ transform rev (item i k) := by
      intro e
      exact ne (congrArg Prod.snd (finProdFinEquiv.injective ((transformInvol rev).injective e)))
    rcases neq.lt_or_gt with e | e
    · exact q.ordered.apart _ _ e a b
    · exact (q.ordered.apart _ _ e b a).symm
  · intro j a b he
    let z := transform rev (item i j)
    change ends q.gaps z a = ends q.gaps z b at he
    have all (u) : ends q.gaps u a = ends q.gaps u b := by
      refine le_antisymm (le_of_not_gt fun lt ↦ ?_) (le_of_not_gt fun lt ↦ ?_)
      · exact ((q.ordered.atOne u z b a).mp lt).ne he.symm
      · exact ((q.ordered.atOne u z a b).mp lt).ne he
    have d : q.diag a = q.diag b := by
      rw [← congrFun (q.constant.1 z) ()]
      exact congrArg (P (q.row z)) he
    have pair := q.constant.2 (item i 0) (item i 1)
      (by simp [item,Fin.lt_def,finProdFinEquiv])
    have high : q.high a = q.high b := by
      rw [← congrFun pair.1 ()]
      exact congrArg (P (q.row (item i 0))) (all _)
    have low : q.low a = q.low b := by
      rw [← congrFun pair.2 ()]
      exact congrArg (P (q.row (item i 1))) (all _)
    cases rev <;> simp [eraser,d,high,low]

theorem secondaryOf (flip : (
    ∀ {R : Type} {n m : ℕ} (v : Fin m → R → Rim n), 3 ≤ m → Orderly v → ∀ rev,
      Orderly (reverse v rev) ∧ together (reverse v rev) = together v ∧
        ∀ a, forward (reverse v rev) a = if rev then !(forward v a) else forward v a)) (pass : (
    ∀ {R : Type} {n p : ℕ} (v : Fin (p*4) → R → Rim n), Orderly v →
      ∀ (i : Fin p) (f : Fin 3 → Spot R) (dir : Bool),
      (∀ j k, j < k → before dir (group v i (f j)) (group v i (f k))) →
      Oriented dir v f)) :
    ∀ {J : Type} {n h p : ℕ} {P : J → Bits (Rim n)} (q : Pattern P h (p*4)),
      0 < p → ∀ dir, ∃ k rev a, ∃ u : Lower k, secondary q dir rev a u := by
  intro J n h p P q pos dir
  have size : 3 ≤ p*4 := by omega
  let v := ends q.gaps
  let i : Fin p := ⟨0,pos⟩
  obtain ⟨a,k,make⟩ := RailPlan.bottom (together v) _ _ _ (cohorts v size q.ordered).1
    (fun b x ↦ endpoints _ (by omega) q.ordered b x false) q.change
  let rev := decide (forward v (a,false) ≠ dir)
  obtain ⟨order,same,direction⟩ := flip v size q.ordered rev
  have face : forward (sampleCol q rev) (a,false) = dir := by
    rw [show sampleCol q rev = reverse v rev from rfl,direction]
    unfold rev
    cases dir <;> cases forward v (a,false) <;> decide
  obtain ⟨u,located,ordered,solves⟩ := make rev _ (atSample q rev i)
  refine ⟨k,rev,(a,false),u,order,face,?_,solves,pass _ order i _ _ ?_⟩
  · rw [show sampleCol q rev = reverse v rev from rfl,same]
    exact located
  · intro j l lt
    have ascending : StrictMono (group (sampleCol q rev) i ∘ u.target) := ordered
    generalize eq : dir = b
    cases b
    · exact ascending (show l.rev < j.rev by simpa using lt)
    · exact ascending lt

end GroupOptimization.DeltaModularIP.Shared.RailOrder

end

/-! # Opposite orientations and separation, using the order on each list -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RailOrder

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem secondaryResult :
    open Relations Block PairRepair CyclicTest SquareTest Records Rails RailPlan in
    ∀ {J : Type} {n h p : ℕ} {P : J → Bits (Rim n)} (q : Pattern P h (p*4)),
      0 < p → ∀ dir, ∃ k rev a, ∃ u : Lower k, secondary q dir rev a u := secondaryOf reversed propagate

theorem stripOrder :
    open Relations Block PairRepair CyclicTest SquareTest Records Rails RailPlan in
    ∀ {R : Type} {n p : ℕ} (v : Fin (p*4) → R → Rim n), Orderly v →
      ∀ (i j : Fin p) a b, (i ≠ j ∨ ¬together v a b) → Disjoint (strip v i a) (strip v j b) := stripOrderOf trackOrder

end GroupOptimization.DeltaModularIP.Shared.RailOrder

end

/-! # Locating each passage and each tie in its own strip -/

namespace GroupOptimization.DeltaModularIP.Shared.RailOrder

open Records SquareTest RailGrid Rails RailPlan

private theorem span_sub {n : ℕ} {S : Set (Rim n)} {x y : Rim n}
    (hx : x ∈ S) (hy : y ∈ S) : region x y ⊆ hull S := by
  intro z hz
  rcases le_total x y with le | le
  · rw [region,min_eq_left le,max_eq_right le] at hz
    exact ⟨x,hx,y,hy,hz⟩
  · rw [region,min_eq_right le,max_eq_left le] at hz
    exact ⟨y,hy,x,hx,hz⟩

theorem lay :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair CyclicTest in
    ∀ {R M W : Type} {n p k : ℕ} (v : Fin (p*4) → R → Rim n) (u : Plan R M W k)
      (a : R) (e : Fin 3 → Fin 3) (dir : Bool), Orderly v → (∀ i j, safe (p*3+1) (v i j)) →
      Located (together v) u a → forward v a = dir → Oriented dir v (u.target ∘ e) →
      Strand v dir (route v (u.target ∘ e)) (links v u) := by
  intro R M W n p k v u a e dir order margin loc orientation oriented
  let f := route v (u.target ∘ e)
  let g := links v u
  have outputs (i : Fin p) (j : Fin 3) : f (i,j) ∈ positions v i a :=
    ⟨u.target (e j),loc.outputs (e j),rfl⟩
  have path (i : Fin p) (j l : Fin 3) : passage f i j l ⊆ strip v i a :=
    span_sub (outputs i j) (outputs i l)
  have pins (i : Laces p k) : pinRange g i ⊆ strip v i.1 (u.start i.2).2 := by
    have big : 3 ≤ p*4 := by have := i.1.isLt; omega
    have eq := (cohorts v big order).1
    exact span_sub ⟨u.start i.2,eq.refl _,rfl⟩ ⟨u.stop i.2,eq.symm (loc.ties i.2),rfl⟩
  change Strand v dir f g
  constructor
  · intro i
    exact margin _ _
  · intro i j l
    have big : 3 ≤ p*4 := by have := i.isLt; omega
    have eq := (cohorts v big order).1
    exact sides v order _ _ (eq.trans (loc.outputs (e j)) (eq.symm (loc.outputs (e l)))) _ _
  · rintro ⟨i,j⟩ ⟨s,t⟩ lt
    simp [ord,Fin.lt_def,finProdFinEquiv] at lt
    by_cases same : i = s
    · subst s
      exact oriented i j t (by omega)
    have mem (x : Fin p) (y : Fin 3) : f (x,y) ∈ strip v x a :=
      ⟨_,outputs x y,_,outputs x y,le_rfl,le_rfl⟩
    rw [← orientation]
    exact inOrder v order i s (by omega) a _ (mem i j) _ (mem s t)
  · exact ⟨a,fun i j l ↦ (path i j l).trans (strip_sub _ _ _)⟩
  · intro i b
    have safe := margin (item i.1 (if b then u.stop i.2 else u.start i.2).1)
      (if b then u.stop i.2 else u.start i.2).2
    unfold Records.safe at safe ⊢
    unfold g links group
    omega
  · intro i
    exact sides v order _ _ (loc.ties i.2) _ _
  · exact fun i ↦ ⟨_,(pins i).trans (strip_sub _ _ _)⟩
  · intro i j ne
    apply Disjoint.mono (pins i) (pins j)
    apply stripOrder v order
    by_cases eq : i.1 = j.1
    · exact .inr (loc.apart _ _ (fun same ↦ ne (Prod.ext eq same)))
    · exact .inl eq
  · intro i j s t
    exact (stripOrder v order _ _ _ _ (.inr (loc.away i.2))).mono (pins i) (path j s t)

end GroupOptimization.DeltaModularIP.Shared.RailOrder
