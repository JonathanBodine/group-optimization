import GeneralDeltaIP.FlowTables.Local

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire


open Gain PortMap Terrain.Sorted

variable {J : Base} {t f q : ℕ} {S : Shore.Family J.n} {p : Fin J.n → ℕ}
    {D : Boards (Shore.Domain S) p} {F : PortMap.Panel J.n (J.n*3) f}
    {A : Matrix (Fin (J.n*3)) (Fin t) ℤ} {P : Fin J.n → Terminals.Path t}
    {e : Fin J.n ≃ Shore.Cells S} {I : Gain.Box J.n} {c : Fin J.n → ℤ}
    {b : ∀ i, Fin (p i) → ℤ} {d : Fin t → ℤ}
    {T : Fin J.n → Menu J.L.G} {x : ∀ i, Fin (T i).size → Shore.Domain S i → ℤ}

open Terrain.Sorted.SiteProof
open private sum_parts from GeneralDeltaIP.PanelSites.Assigned

theorem sound (part : Shore.Partition S) (valid : ∀ i, (D i).Valid)
    (he : ⇑e.symm = Shore.physical S) (hm : panelMatches D (Shore.ports J.n) e F)
    (ok : ∀ i, Placed (rows A i) (P i)) (pack : Stable.Clause.Packing (Reading.physical A) q)
    (rhs : Targets J D F A b d) (good : Good J D b I c T x) :
    (model J P T x d).Sound I c q := by
  let U := model J P T x d
  have small (i j k) : |(U.T i).q j k| ≤ (2:ℤ)*J.n := by
    have l : (S i).card ≤ J.n := by simpa using card_le_univ (S i)
    have e := bound (P i) ((T i).valid (index (P i) (T i) j)) ((good i).bounded _) k
    exact e.trans (by omega)
  constructor
  · intro ready
    refine ⟨ready,fun i ↦ exchange _ _ (stepExchange (valid i) (good i)),
      fun i ↦ separate _ (ok i),fun i k h j ↦ missing _ h _,packed ok pack⟩
  · intro z hz
    have sel (i) : ∃ j, (menu (P i) (T i)).q j =
        fuse (P i) (FlowPrivate.trace (D i) (z ∘ Shore.label S i)) ∧
        (menu (P i) (T i)).h j = Gain.label (J.L.γ ∘ Shore.label S i) (z ∘ Shore.label S i) ∧
        (menu (P i) (T i)).c j ≤ (c ∘ Shore.label S i) ⬝ᵥ (z ∘ Shore.label S i) := by
      obtain ⟨j,a,h,w⟩ := (good i).best _ (fun k ↦ hz.1 (Shore.label S i k))
        (rhs.localEq z hz.2.1 i)
      obtain ⟨l,g,r,v⟩ := choice (P i) (T i) j
      exact ⟨l,g.trans (congrArg _ a),r.trans h,v.trans w⟩
    choose y ys using sel
    have eq := public_eq (x := x) (d := d) part he hm ok z y (fun i ↦ (ys i).1)
    obtain ⟨k,target⟩ := U.demand small y fun v ↦ (eq v).trans (congrFun (rhs.globalEq z hz.2.1) v)
    refine ⟨k,y,target,?_,?_⟩
    · exact (sum_congr rfl fun i _ ↦ (ys i).2.1).trans
        ((sum_parts part (fun i ↦ z i • J.L.γ i)).trans hz.2.2)
    exact (sum_le_sum (s := univ) fun i _ ↦ (ys i).2.2).trans_eq
      (sum_parts part (fun i ↦ c i * z i))
  intro consistent k y target goal
  let z := U.word y
  have row (i) : (box S I i).Contains (z ∘ Shore.label S i) ∧
      (D i).T *ᵥ (z ∘ Shore.label S i) = b i ∧
      (T i).q (index (P i) (T i) (y i)) = FlowPrivate.trace (D i) (z ∘ Shore.label S i) ∧
      Gain.label (J.L.γ ∘ Shore.label S i) (z ∘ Shore.label S i) = (U.T i).h (y i) ∧
      (c ∘ Shore.label S i) ⬝ᵥ (z ∘ Shore.label S i) = (U.T i).c (y i) := by
    have h : z ∘ Shore.label S i = _ := word_part (P := P) (T := T) (x := x) (d := d) (D := D) (I := I) (c := c) part y i
    rw [h]
    obtain ⟨inside,eq,key,tag,value⟩ := (good i).row (index (P i) (T i) (y i))
    exact ⟨inside,eq,key.symm,tag,value⟩
  refine ⟨⟨?_,rhs.check consistent z (fun i ↦ (row i).2.1) ?_,?_⟩,?_⟩
  · intro j
    obtain ⟨⟨i,k⟩,rfl⟩ := (panelBijective part).2 j
    exact (row i).1 k
  · funext v
    exact (public_eq (x := x) (d := d) part he hm ok z y
      (fun i ↦ congrArg (fuse (P i)) (row i).2.2.1) v).symm.trans (congrFun target v.succ)
  · exact (sum_parts part (fun i ↦ z i • J.L.γ i)).symm.trans
      ((sum_congr rfl fun i _ ↦ (row i).2.2.2.1).trans goal)
  exact (sum_parts part (fun i ↦ c i * z i)).symm.trans
    (sum_congr rfl fun i _ ↦ (row i).2.2.2.2)

end Wire
end GroupOptimization.GeneralDeltaIP.Flow
