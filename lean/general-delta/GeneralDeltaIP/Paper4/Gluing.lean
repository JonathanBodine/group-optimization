import GeneralDeltaIP.Paper4.Interfaces
import GeneralDeltaIP.Paper4.Patch

/-! # Exact agreement between the center and all the incident wings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S4.Center

open PortChart Binary BinaryCode
open Pruning (Tree)
open DisplayTree (Model)
open scoped Classical

variable {n m k : ℕ} {A : Tree n m k} {u : Fin m} {j : Fin k}
    {W : DisplayTree.Space n}

abbrev Family (A : Tree n m k) (u : Fin m) := ∀ j, Tables (A.away u j).card

variable (A u) (F : Family A u)

def bundled : Bundle A u := fun j ↦ (F j).wing

def sound (W : DisplayTree.Space n) := ∀ j, A.meets u j →
  (F j).Presents (X := A.away u j) W

def localRead (j : Fin k) : (Fin n → Bin) →ₗ[Bin] Triple :=
  if A.meets u j then
    (F j).reading.comp (Replication.read Bin ((A.away u j).orderEmbOfFin rfl)) else 0

def observe : (Fin n → Bin) →ₗ[Bin] (Sites n k → Bin) :=
  let port := fun (i : Fin 3) (j : Fin k) ↦ (LinearMap.proj i).comp (localRead A u F j)
  LinearMap.pi (Fin.append (fun i ↦ if i ∈ native A u then LinearMap.proj i else 0)
    (Fin.append (port 0) (Fin.append (port 1) (port 2))))

def seen (W : DisplayTree.Space n) := W.map (observe A u F)

theorem observe_native (x : Fin n → Bin) (i : Fin n) :
    observe A u F x (label k i) = if i ∈ native A u then x i else 0 := by
  by_cases hi : i ∈ native A u <;> simp [observe,label,Fin.append_left,hi]

theorem observe_port (x : Fin n → Bin) (j : Fin k) :
    observe A u F x ∘ slot n j = localRead A u F j x := by
  funext i
  fin_cases i <;> simp [observe,slot,Fin.append_left,Fin.append_right]
  rw [show j.addNat k = Fin.natAdd k j by ext; simp [Nat.add_comm],Fin.append_right]
  rfl

theorem sites (s : Sites n k) :
    (∃ i, s = label k i) ∨ (∃ j t, s = slot n j t) := by
  cases s using Fin.addCases with
  | left i => exact .inl ⟨_,rfl⟩
  | right e =>
    right
    cases e using Fin.addCases with
    | left j => exact ⟨j,0,rfl⟩
    | right e =>
      cases e using Fin.addCases with
      | left j => exact ⟨j,1,rfl⟩
      | right j => exact ⟨j,2,rfl⟩

variable {A u F}

theorem observe_iff (ok : sound A u F W) {x : Fin n → Bin} (hx : x ∈ W)
    (y : Sites n k → Bin) : agrees A u (bundled A u F) x y ↔ observe A u F x = y := by
  have valid (j : Fin k) (inc : A.meets u j) :
      x ∘ (A.away u j).orderEmbOfFin rfl ∈ space (F j).P := by
    rw [(ok j inc).project_eq]
    exact (Shore.segment_word ..).mpr ⟨x,hx,by simp,rfl⟩
  constructor
  · rintro ⟨nat,h⟩
    ext i
    rcases sites i with ⟨a,rfl⟩|⟨l,t,rfl⟩
    · exact (observe_native ..).trans (nat a).symm
    suffices localRead A u F l x = y ∘ slot n l by
      exact congrFun ((observe_port A u F x l).trans this) t
    specialize h l
    unfold localRead
    split_ifs at * with inc
    · exact (((F l).reads_iff (ok l inc).cert _ _).mp h).2
    exact h.symm
  rintro rfl
  refine ⟨observe_native A u F x,fun l ↦ ?_⟩
  rw [observe_port]
  unfold localRead
  split_ifs with inc
  · exact ((F l).reads_iff (ok l inc).cert _ _).mpr ⟨valid l inc,rfl⟩
  rfl

private theorem covers {i} (hi : i ∉ native A u) :
    ∃ j, A.meets u j ∧ i ∈ A.away u j := by
  have ne : A.home i ≠ u := by simpa [native] using hi
  by_cases hd : A.home i ∈ A.T.down u
  · obtain ⟨j,hj,mem⟩ := A.T.split hd ne
    exact ⟨j,.inl hj,by simpa [Tree.away,hj,Tree.side]⟩
  rw [A.T.mem_down] at hd
  push Not at hd
  obtain ⟨j,hj,mem⟩ := hd
  have nj : A.T.parent j ≠ u := hj ▸ (A.T.distinct j).symm
  exact ⟨j,.inr hj,by simpa [Tree.away,nj,Tree.side]⟩

private theorem avoid {i} (hi : i ∈ native A u) (inc : A.meets u j) :
    i ∉ A.away u j := by
  have eq : A.home i = u := by simpa [native] using hi
  rcases inc with rfl|rfl
  · rw [Tree.from_parent]
    simp [Tree.side,eq,A.T.outside j]
  rw [Tree.from_child]
  simp [Tree.side,eq,A.T.inside j]

private theorem sectional {X : Finset (Fin n)} {x : Fin n → Bin}
    (hx : x ∘ X.orderEmbOfFin rfl ∈ DisplayTree.segment W X true) :
    (↑X : Set (Fin n)).indicator x ∈ W := by
  obtain ⟨w,hw,off,e⟩ := (Shore.segment_word ..).mp hx
  suffices (↑X : Set (Fin n)).indicator x = w by rwa [this]
  ext i
  by_cases hi : i ∈ X
  · rw [Set.indicator_of_mem hi]
    obtain ⟨t,rfl⟩ := (X.range_orderEmbOfFin rfl).ge hi
    exact (congrFun e t).symm
  rw [Set.indicator_of_notMem hi,off rfl i hi]

private theorem rebuild {x : Fin n → Bin} (hn : ∀ i ∈ native A u, x i = 0)
    (hs : ∀ j, A.meets u j →
      x ∘ (A.away u j).orderEmbOfFin rfl ∈ DisplayTree.segment W (A.away u j) true) :
    x ∈ W := by
  let f := fun j ↦ if A.meets u j then (↑(A.away u j) : Set (Fin n)).indicator x else 0
  have he : ∑ j, f j = x := by
    ext i
    rw [Finset.sum_apply]
    by_cases hi : i ∈ native A u
    · rw [hn i hi]
      apply Finset.sum_eq_zero
      intro j _
      by_cases inc : A.meets u j
      · exact (congrFun (ite_eq_left inc) i).trans (Set.indicator_of_notMem (avoid hi inc) _)
      exact congrFun (ite_eq_right inc) i
    obtain ⟨j,inc,hj⟩ := covers hi
    rw [Finset.sum_eq_single j]
    · exact (congrFun (ite_eq_left inc) i).trans (Set.indicator_of_mem hj _)
    · intro l _ ne
      by_cases meet : A.meets u l
      · exact (congrFun (ite_eq_left meet) i).trans
          (Set.indicator_of_notMem (Pruning.apart inc meet ne.symm hj) _)
      exact congrFun (ite_eq_right meet) i
    simp
  rw [← he]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases inc : A.meets u j
  · rw [show f j = _ from ite_eq_left inc]
    exact sectional (hs j inc)
  rw [show f j = 0 from ite_eq_right inc]
  exact W.zero_mem

theorem represents (ok : sound A u F W) :
    View A u (bundled A u F) W (seen A u F W) := by
  refine ⟨fun j inc ↦ (ok j inc).valid,fun x ↦ ?_,fun y ↦ ?_⟩
  · constructor
    · exact fun hx ↦ ⟨_,⟨x,hx,rfl⟩,(observe_iff ok hx _).mpr rfl⟩
    rintro ⟨_,⟨z,hz,rfl⟩,matchX⟩
    have matchZ := (observe_iff ok hz _).mpr rfl
    suffices x - z ∈ W from (sub_add_cancel x z) ▸ W.add_mem this hz
    refine rebuild (A := A) (u := u) ?_ ?_
    · intro i hi
      have eq := (matchX.1 i).symm.trans (matchZ.1 i)
      rw [ite_eq_left hi,ite_eq_left hi] at eq
      exact sub_eq_zero.mpr eq
    intro j inc
    have X := matchX.2 j
    have Z := matchZ.2 j
    rw [ite_eq_left inc] at X Z
    obtain ⟨px,ex⟩ := ((F j).reads_iff (ok j inc).cert _ _).mp X
    obtain ⟨pz,ez⟩ := ((F j).reads_iff (ok j inc).cert _ _).mp Z
    rw [← (ok j inc).section_eq,(F j).kernel_iff (ok j inc).cert]
    exact ⟨(space (F j).P).sub_mem px pz,(map_sub _ _ _).trans (sub_eq_zero.mpr (ex.trans ez.symm))⟩
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,(observe_iff ok hx _).mpr rfl⟩
  rintro ⟨x,hx,e⟩
  exact ⟨x,hx,(observe_iff ok hx _).mp e⟩

end GroupOptimization.GeneralDeltaIP.Paper.S4.Center
