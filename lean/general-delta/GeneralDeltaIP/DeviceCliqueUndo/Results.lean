import GeneralDeltaChallenges.DeviceClique
import GeneralDeltaIP.DeviceTouch.Pins
import GeneralDeltaIP.Replication.Read

/-! # Tracing a single retained triangle coordinate back to a spoke -/

namespace GroupOptimization.GeneralDeltaIP.DeviceClique

open Relations Device Device.Touch Block Replication Function
open scoped Classical

variable {E I : Type} {U : Space E} {e : Fin 3 → E} {q : I → E}

/-- If no pin lies on the triangle, the common shift can zero any one
spoke without changing the image or disturbing the other pins. -/
private theorem extra_pin (inj : Injective e) (free : shift e ∈ U)
    (P : Set E) (away : ∀ j, e j ∉ P) (j : Fin 3) :
    (center U (insert (e j) (touch e P))).map (omitOne e) =
      (center U (touch e P)).map (omitOne e) := by
  apply le_antisymm
  · apply Submodule.map_mono
    intro x hx
    obtain ⟨mem,zero⟩ := Wing.mem_center_iff.mp hx
    exact Wing.mem_center_iff.mpr ⟨mem,fun i hi ↦ zero i (.inr hi)⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨mem,zero⟩ := Wing.mem_center_iff.mp hx
  refine ⟨x + x (e j) • shift e,Wing.mem_center_iff.mpr
    ⟨U.add_mem mem (U.smul_mem _ free),?_⟩,?_⟩
  · rintro i (rfl|hi)
    · simp [shift_on,CharTwo.add_self_eq_zero]
    have out : i ∉ Set.range e := by
      rcases hi with ⟨out,_⟩|⟨_,l,hl,_⟩
      · exact out
      exact (away l hl).elim
    simp [zero i hi,shift,out]
  have skip : omitOne e (shift e) = 0 := by
    change shift e + parity e (shift e) • shift e = 0
    rw [parity_shift inj,one_smul]
    exact funext fun i ↦ CharTwo.add_self_eq_zero (shift e i)
  rw [map_add,map_smul,skip,smul_zero,add_zero]

private theorem pinned_mate (inj : Injective e) (free : shift e ∈ U)
    (P : Set E) (a : Fin 3) :
    ∃ (j : Fin 3) (P' : Set E), j ≠ a ∧ e j ∈ P' ∧
      center (U.map (omitOne e)) P = (center U P').map (omitOne e) := by
  rw [pins inj free]
  by_cases hit : ∃ l, e l ∈ P
  · obtain ⟨l,hl⟩ := hit
    obtain ⟨j,ja,jl⟩ := third a l
    exact ⟨j,touch e P,ja,.inr ⟨⟨j,rfl⟩,l,hl,inj.ne jl⟩,rfl⟩
  obtain ⟨j,ja⟩ := exists_ne a
  exact ⟨j,insert (e j) (touch e P),ja,Set.mem_insert _ _,
    (extra_pin inj free P (fun l hl ↦ hit ⟨l,hl⟩) j).symm⟩

private theorem selected (thin : Thin q e) :
    ∃ a, ∀ i, q i ∈ Set.range e → q i = e a := by
  by_cases hit : ∃ i, q i ∈ Set.range e
  · obtain ⟨i,a,eq⟩ := hit
    exact ⟨a,fun k hk ↦ (congrArg q (thin hk (show q i ∈ Set.range e from ⟨a,eq⟩))).trans eq.symm⟩
  exact ⟨0,fun i hi ↦ (hit ⟨i,hi⟩).elim⟩

theorem undo : Undo := by
  rintro E I _ _ U q P R e inj free ⟨iq,_,image⟩ thin active
  obtain ⟨a,chosen⟩ := selected thin
  obtain ⟨j,P',ja,pin,lift⟩ := pinned_mate inj free P a
  obtain ⟨k,ka,kj⟩ := third a j
  let q' := fun i ↦ if q i ∈ Set.range e then e k else q i
  have mono : Injective q' := by
    intro i l same
    unfold q' at same
    split_ifs at same with hi hl hl
    · exact thin hi hl
    · exact (hl ⟨k,same⟩).elim
    · exact (hi ⟨k,same.symm⟩).elim
    exact iq same
  have read_eq (x) (hx : x ∈ center U P') :
      read (ZMod 2) q (omitOne e x) = read (ZMod 2) q' x := by
    funext i
    by_cases hi : q i ∈ Set.range e
    · rw [read_apply,read_apply,show q' i = e k from ite_eq_left hi,chosen i hi,
        mate ja.symm ka.symm kj.symm,(Wing.mem_center_iff.mp hx).2 _ pin,zero_add]
    rw [read_apply,read_apply,other hi,show q' i = q i from ite_eq_right hi]
  have same : copies (center U P') q' = R := by
    rw [lift] at image
    refine Eq.trans ?_ image
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,read_eq x hx⟩
    rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,(read_eq x hx).symm⟩
  refine ⟨q',P',⟨mono,Set.disjoint_left.mpr ?_,same⟩,?_⟩
  · rintro _ ⟨i,rfl⟩ hi
    obtain ⟨z,hz,live⟩ := active i
    rw [← same] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    exact live ((Wing.mem_center_iff.mp hx).2 _ hi)
  intro i
  by_cases hi : q i ∈ Set.range e
  · exact .inr ⟨hi,k,(show q' i = e k from ite_eq_left hi).symm⟩
  exact .inl (ite_eq_right hi)

end GroupOptimization.GeneralDeltaIP.DeviceClique
