import GeneralDeltaChallenges.WallRegionSlice
import GeneralDeltaIP.WallRegionPrimal.Results

/-! # Cutting a panel word across a constant annulus -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Binary Relations Subdivision Tracks Wall PotentialTable Patchwork TableRegion
open scoped Classical

variable {a m t : ℕ} {P : Panel a m t} {S : Set P.Labels}

private theorem translate {x : Bits (P.F ⊕ Tracks.Mark P.D)} (hx : x ∈ dual P.T)
    (b : ZMod 2) : ∃ y ∈ dual P.T, P.output y = P.output x ∧
      ∀ v, y (.inr v) = x (.inr v) - b := by
  let p := marks P.F (Tracks.Mark P.D) x
  let w := phys P.F (Tracks.Mark P.D) x
  let k : Bits (Tracks.Mark P.D) := fun _ ↦ b
  refine ⟨Sum.elim w (p-k),?_,?_,fun v ↦ rfl⟩
  · have orig : Sum.elim w p ∈ dual P.T := by
      rwa [show Sum.elim w p = x by funext i; cases i <;> rfl]
    apply elim_dual.mpr
    intro d hd
    have zero : marks P.F (Tracks.Mark P.D) d ⬝ᵥ k = 0 := by
      change ∑ v, d (.inr v) * b = 0
      rw [← Finset.sum_mul,P.even d hd,zero_mul]
    rw [dotProduct_sub,zero,sub_zero]
    exact elim_dual.mp orig d hd
  apply congrArg (restrictCoords (ZMod 2) P.labels)
  funext i
  rcases i with i|i
  · rfl
  change p (target (hi P.r) P.D i) - b - (p (source (lo P.r) P.D i) - b) =
    p (target (hi P.r) P.D i) - p (source (lo P.r) P.D i)
  abel

private theorem common_part {T : Set P.Labels}
    (uniform : ∀ e d : P.Labels, P.loc e = P.loc d → e ∈ S → d ∉ T) :
    Disjoint (P.q '' P.physical S) (P.q '' P.physical T) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,⟨e,he,eq⟩,rfl⟩ ⟨j,⟨d,hd,eq'⟩,same⟩
  apply uniform e d _ he hd
  rw [physicalSites a m t P e i eq,physicalSites a m t P d j eq',same]

private theorem contact {h : P.F} (hh : h ∈ P.q '' P.physical S)
    {v : Tracks.Mark P.D} (hit : meets P.T P.q h v) :
    P.own v ∈ P.sites S ∨ (v = .inl P.o ∧ h ∈ P.partsUsed) := by
  obtain ⟨i,hi,rfl⟩ := hh
  by_cases ne : v = .inl P.o
  · exact .inr ⟨ne,physical_used hi⟩
  exact .inl (.inl (.inl ⟨i,hi,v,ne,rfl,hit⟩))

/-- Keep the selected physical factors and their potentials. At sites occupied
by both sets of labels the two prescriptions agree since the potential is zero. -/
private theorem mask_output {y : Bits (P.F ⊕ Tracks.Mark P.D)} (hy : y ∈ dual P.T)
    (dis : Disjoint (P.q '' P.physical S) (P.q '' P.physical Sᶜ))
    (u : Bits (Tracks.Mark P.D))
    (sameM : ∀ v, P.own v ∈ P.sites S → u v = y (.inr v))
    (offM : ∀ v, P.own v ∈ P.sites Sᶜ → u v = 0)
    (root : ∀ h ∈ P.partsUsed, meets P.T P.q h (.inl P.o) →
      y (.inr (.inl P.o)) = 0 ∧ u (.inl P.o) = 0) :
    S.indicator (P.output y) ∈ P.R := by
  have full : u ∈ (dual P.T).map (marks P.F (Tracks.Mark P.D)) := by
    rw [(faithful_iff_full P.T).mp P.faithful]
    exact Submodule.mem_top
  obtain ⟨z,hz,read⟩ := full
  let M := P.q '' P.physical S
  let N := P.q '' P.physical Sᶜ
  let w : Bits P.F := fun i ↦ if P.q i ∈ M then y (.inl i) else
    if P.q i ∈ N then 0 else z (.inl i)
  have same (i) (hi : P.q i ∈ M) : w i = y (.inl i) := by simp [w,hi]
  have off (i) (hi : P.q i ∈ N) : w i = 0 := by
    have out : P.q i ∉ M := Set.disjoint_right.mp dis hi
    simp only [w,ite_eq_right out,ite_eq_left hi]
  have valid : Sum.elim w u ∈ dual P.T := by
    apply paste P.T P.q P.faithful P.parts
    intro h
    by_cases sel : h ∈ M
    · refine ⟨y,hy,fun i eq ↦ (same i (eq.symm ▸ sel)).symm,?_⟩
      intro v hit
      rcases contact sel hit with hv|⟨rfl,used⟩
      · exact (sameM v hv).symm
      exact (root h used hit).1.trans (root h used hit).2.symm
    by_cases tag : h ∈ N
    · refine ⟨0,(dual P.T).zero_mem,fun i eq ↦ (off i (eq.symm ▸ tag)).symm,?_⟩
      intro v hit
      rcases contact tag hit with hv|⟨rfl,used⟩
      · exact (offM v hv).symm
      exact (root h used hit).2.symm
    exact ⟨z,hz,fun i eq ↦ by simp only [w,eq,ite_eq_right sel,ite_eq_right tag],
      fun v _ ↦ congrFun read v⟩
  rw [← (grounded a m t P).2]
  refine ⟨_,valid,?_⟩
  funext e
  by_cases he : e ∈ S
  · rw [Set.indicator_of_mem he]
    exact output_eq (fun i hi ↦ same i ⟨i,hi,rfl⟩) sameM e he
  rw [Set.indicator_of_notMem he]
  simpa only [map_zero,Pi.zero_apply] using
    (output_eq (P := P) (S := Sᶜ) (x := 0) (y := Sum.elim w u)
      (fun i hi ↦ off i ⟨i,hi,rfl⟩) offM e he)

theorem slice : Slice := by
  intro a m t P c u S T size _ gap x hx support b constant allowed
  let N : Set P.Labels := {e | ∃ v ∈ P.loc e, far (4*u) c v}
  have dis : Disjoint (P.q '' P.physical N) (P.q '' P.physical Nᶜ) := by
    apply common_part
    intro e d eq he
    change ∃ v ∈ P.loc e, far (4*u) c v at he
    rw [eq] at he
    exact fun h ↦ h he
  have sub : S ⊆ N := by
    intro e he
    obtain ⟨v,hv⟩ := (located a m t P e).1
    refine ⟨v,hv,?_⟩
    have near := gap.1 v (by rw [sites a m t P S]; exact Set.mem_iUnion₂.mpr ⟨e,he,hv⟩)
    unfold far within close at near ⊢
    omega
  have out : Disjoint N T := by
    apply Set.disjoint_left.mpr
    rintro e ⟨v,hv,near⟩ he
    apply gap.2 v (by rw [sites a m t P T]; exact Set.mem_iUnion₂.mpr ⟨e,he,hv⟩)
    unfold far within close at near ⊢
    omega
  obtain ⟨y,hy,eq,shift⟩ := translate (P := P) hx.1 b
  have replace : S.indicator (P.output x) = N.indicator (P.output y) := by
    rw [eq]
    funext e
    by_cases he : e ∈ S
    · rw [Set.indicator_of_mem he,Set.indicator_of_mem (sub he)]
    rw [Set.indicator_of_notMem he]
    by_cases hn : e ∈ N
    · rw [Set.indicator_of_mem hn]
      exact (support e (fun hit ↦ hit.elim he (Set.disjoint_left.mp out hn))).symm
    rw [Set.indicator_of_notMem hn]
  rw [replace]
  let w : Bits (Tracks.Mark P.D) := fun v ↦ if far (4*u) c (P.own v) then y (.inr v) else 0
  apply mask_output hy dis w
  · intro v hv
    by_cases inner : far (4*u) c (P.own v)
    · exact ite_eq_left inner
    rw [show w v = 0 from ite_eq_right inner,shift]
    rw [sites a m t P N] at hv
    obtain ⟨e,⟨d,hd,near⟩,here⟩ := Set.mem_iUnion₂.mp hv
    have short := (located a m t P e).2.2 d hd _ here
    have ann : P.own v ∈ ring c (3*u) (5*u) := by
      change far (5*u) c (P.own v) ∧ ¬ far (3*u) c (P.own v)
      unfold far within close at short near inner ⊢
      omega
    rw [constant v ann,sub_self]
  · intro v hv
    rw [sites a m t P Nᶜ] at hv
    obtain ⟨e,he,here⟩ := Set.mem_iUnion₂.mp hv
    exact ite_eq_right (fun h ↦ he ⟨_,here,h⟩)
  intro h used hit
  have zero : x (.inr (.inl P.o)) = 0 := (Wing.mem_center_iff.mp hx).2 _ rfl
  have fixed : y (.inr (.inl P.o)) = 0 := by rw [shift,zero,allowed h used hit,sub_zero]
  exact ⟨fixed,by simp [w,fixed]⟩

end GroupOptimization.GeneralDeltaIP.WallRegion
