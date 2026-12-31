import GeneralDeltaChallenges.WallRegionSlice
import GeneralDeltaIP.WallRegionLocal.Results
import GeneralDeltaIP.TableEquations.Results

/-! # Determining the constant potential of the annulus -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Binary Relations PotentialTable TableRegion Tracks Wall PortCut Perimeter Finset
open scoped Classical

/-- A factor that sees ground forces the common potential at all its other
active vertices to vanish whenever its physical entries are zero. -/
theorem force {F V : Type} [Fintype F] [Fintype V]
    {T : Relations.Rel F V} {q : F → F} {h : F} {o : V} {x : Bits (F ⊕ V)}
    {b : ZMod 2} (even : EvenMarks T) (sees : meets T q h o) (sol : x ∈ dual T)
    (ground : x (.inr o) = 0) (zero : ∀ i, q i = h → x (.inl i) = 0)
    (same : ∀ v, v ≠ o → meets T q h v → x (.inr v) = b) : b = 0 := by
  obtain ⟨z,hz,loc,nz⟩ := sees
  have physZero : phys F V z ⬝ᵥ phys F V x = 0 := by
    apply sum_eq_zero
    intro i _
    change z (.inl i) * x (.inl i) = 0
    by_cases eq : q i = h
    · rw [zero i eq,mul_zero]
    rw [loc i eq,zero_mul]
  have valid : Sum.elim (phys F V x) (marks F V x) ∈ dual T := by
    rw [show Sum.elim (phys F V x) (marks F V x) = x by ext (i|v) <;> rfl]
    exact sol
  have dotZero := (elim_dual.mp valid z hz).symm.trans physZero
  let k : Bits V := fun _ ↦ b
  have flat : marks F V z ⬝ᵥ k = 0 := by
    change ∑ v, z (.inr v) * b = 0
    rw [← sum_mul,even z hz,zero_mul]
  have eq : marks F V z ⬝ᵥ (k - marks F V x) = 0 := by
    rw [dotProduct_sub,flat,dotZero,sub_zero]
  change ∑ v, z (.inr v) * (b - x (.inr v)) = 0 at eq
  rw [sum_eq_single_of_mem o (mem_univ _),ground,sub_zero] at eq
  · exact (mul_eq_zero.mp eq).resolve_left nz
  intro v _ ne
  by_cases read : z (.inr v) = 0
  · rw [read,zero_mul]
  rw [same v ne ⟨z,hz,loc,read⟩,sub_self,mul_zero]

variable {a m t : ℕ} {P : Panel a m t} {c : Site P.r} {u : ℕ}

/-- A square set four radii to the right of the centre has enough
clearance that every nearby site belongs to the prescribed ring. -/
theorem odd_in_gap (large : 4*(a+m+10) ≤ u) (deep : P.deep c (8*u))
    (positive : m ≠ 0) :
    ∃ h ∈ P.partsUsed, ∃ v, v ≠ .inl P.o ∧ meets P.T P.q h v ∧
      meets P.T P.q h (.inl P.o) ∧
      ∀ w, far a (P.own v) w → w ∈ ring c (3*u) (5*u) := by
  have mode := P.mode
  rw [Mode,ite_eq_right positive] at mode
  have room' : room P.r (col c+4*u) (row c) m := by
    have bounds := deep.1
    unfold depth at bounds
    unfold room
    omega
  have sub : square P.r (col c+4*u) (row c) m ⊆ P.interior := by
    intro v hv
    apply deep.2
    simp only [square,Set.mem_ofPred_eq] at hv
    unfold far within close
    omega
  obtain ⟨v,hv,h,⟨w,rfl,hit⟩,ground⟩ := mode _ _ room' sub
  have inside := sub hv
  have ne : w ≠ .inl P.o := by
    rintro rfl
    exact P.outside inside
  refine ⟨h,⟨_,inside,w,rfl,hit⟩,w,ne,hit,ground,?_⟩
  intro y near
  simp only [square,Set.mem_ofPred_eq] at hv
  simp only [Panel.own,ring,Set.mem_ofPred_eq,far,within,close] at near ⊢
  omega

theorem admissible : Admissible := by
  intro a m t P c u S T large deep gap x hx off b ann h used ground
  by_cases pos : m = 0
  · have mode := P.mode
    rw [Mode,ite_eq_left pos] at mode
    obtain ⟨v,hv,active⟩ := used
    exact (Set.disjoint_left.mp mode hv ⟨h,active,ground⟩).elim
  obtain ⟨j,hj,v,ne,hit,sees,near⟩ := odd_in_gap large deep pos
  refine force P.even sees hx.1 (congrFun (LinearMap.mem_ker.mp hx.2) ⟨_,rfl⟩) ?_ ?_
  · intro i hi
    have mem : Sum.inl i ∈ P.labels :=
      .inl ⟨i,show P.q i ∈ P.partsUsed by rw [hi]; exact hj,rfl⟩
    let e : P.Labels := ⟨.inl i,mem⟩
    have atSite (A : Set P.Labels) (he : e ∈ A) : P.own v ∈ P.sites A := by
      exact .inl (.inl ⟨i,⟨e,he,rfl⟩,v,ne,rfl,by rw [hi]; exact hit⟩)
    have atRing := near (P.own v) (by simp [far,within,close])
    apply off e
    rintro (hs|ht)
    · have low := gap.1 _ (atSite _ hs)
      apply atRing.2
      unfold far within close at low ⊢
      omega
    have high := atRing.1
    apply gap.2 _ (atSite _ ht)
    unfold far within close at high ⊢
    omega
  intro w nw seen
  exact ann w (near _ ((locality a m t P j hj v ne hit).2 w nw seen))

end GroupOptimization.GeneralDeltaIP.WallRegion
