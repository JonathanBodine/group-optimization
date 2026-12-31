import GeneralDeltaChallenges.PartialDeviceAlign
import GeneralDeltaIP.PartialDeviceNarrow.Results
import GeneralDeltaIP.DeviceExtract.Combine

/-! # Shared projections and sections after narrowing a frame -/

namespace GroupOptimization.GeneralDeltaIP.PartialDevice

open Binary Relations Device

variable {E M C I : Type} {t : E → C} {s : M → C} {Y U : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M}

private theorem embed_read (S : Set E) (u : Bits E) :
    embed S (restrictCoords (ZMod 2) S u) = S.indicator u := by
  funext e
  by_cases he : e ∈ S <;> simp [embed,restrictCoords,Set.indicator,he]

private theorem read_embed (S : Set E) (x : Bits S) :
    restrictCoords (ZMod 2) S (embed S x) = x := by
  funext e
  simp [restrictCoords,embed,e.property]

private theorem extend (fr : Frame t s Y f) (X : Set C)
    {x : Bits (t ⁻¹' X)} (hx : x ∈ project Y (t ⁻¹' X)) :
    embed (t ⁻¹' X) x ∈ Y ∧ f (embed (t ⁻¹' X) x) = embed (s ⁻¹' X) (narrow t s X f x) := by
  obtain ⟨u,hu,rfl⟩ := hx
  rw [narrow_apply fr X hu,embed_read,embed_read,fr.blockMap X u hu]
  exact ⟨fr.blocks X u hu,rfl⟩

private theorem exterior_zero {z : Bits (I ⊕ E)} {w : Bits (I ⊕ M)}
    (eq : plus I f z = w) (off : ∀ i, w (.inl i) = 0) :
    Sum.elim (0 : Bits I) (marks I E z) = z := by
  funext j
  cases j with
  | inl i => exact ((congrFun eq (.inl i)).trans (off i)).symm
  | inr => rfl

theorem preserve : Preserve := by
  intro E M C I _ _ _ _ t s Y f U fr real X Z sh
  have proj {z} (hz : z ∈ Z) : marks I _ z ∈ project U (t ⁻¹' X) := by
    rw [← sh.1]
    exact ⟨z,hz,rfl⟩
  have sub : Z ≤ directSum ⊤ (project Y (t ⁻¹' X)) := by
    intro z hz
    exact ⟨Submodule.mem_top,Submodule.map_mono real.1 (proj hz)⟩
  refine ⟨⟨sub,?_⟩,?_,?_⟩
  · intro z hz
    have eq := LinearMap.mem_ker.mp hz.2
    rw [← exterior_zero eq (fun _ ↦ rfl)]
    apply (sh.2 _).mpr
    obtain ⟨mem,act⟩ := extend fr X (x := marks I _ z) hz.1.2
    have zero : narrow t s X f (marks I _ z) = 0 := funext fun j ↦ congrFun eq (.inr j)
    exact real.2 ⟨mem,LinearMap.mem_ker.mpr (by rw [act,zero,map_zero])⟩
  · apply le_antisymm
    · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
      obtain ⟨u,hu,eq⟩ := proj hz
      refine ⟨f u,⟨u,hu,rfl⟩,?_⟩
      change _ = narrow t s X f (marks I _ z)
      rw [← eq,narrow_apply fr X (real.1 hu)]
    rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    have mem : restrictCoords (ZMod 2) (t ⁻¹' X) u ∈ Z.map (marks I _) := by
      rw [sh.1]
      exact ⟨u,hu,rfl⟩
    obtain ⟨z,hz,eq⟩ := mem
    refine ⟨_,⟨z,hz,rfl⟩,?_⟩
    change narrow t s X f (marks I _ z) = _
    rw [eq,narrow_apply fr X (real.1 hu)]
  intro y
  constructor
  · rintro ⟨z,hz,eq⟩
    have mem := (sh.2 (marks I _ z)).mp (by rw [exterior_zero eq (fun _ ↦ rfl)]; exact hz)
    have val : narrow t s X f (marks I _ z) = y := funext fun j ↦ congrFun eq (.inr j)
    exact ⟨_,mem,((extend fr X (x := marks I _ z) (sub hz).2).2.trans (congrArg _ val))⟩
  rintro ⟨u,hu,eq⟩
  let x := restrictCoords (ZMod 2) (t ⁻¹' X) u
  have val : narrow t s X f x = y := by
    dsimp only [x]
    rw [narrow_apply fr X (real.1 hu),eq,read_embed]
  obtain ⟨mem,act⟩ := extend fr X (x := x) ⟨u,real.1 hu,rfl⟩
  rw [val,← eq] at act
  refine ⟨_,(sh.2 x).mpr (real.mem mem ⟨u,hu,act.symm⟩),?_⟩
  funext i
  cases i with
  | inl => rfl
  | inr j => exact congrFun val j

end GroupOptimization.GeneralDeltaIP.PartialDevice
