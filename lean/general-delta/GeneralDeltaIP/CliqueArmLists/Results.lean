import GeneralDeltaIP.CliqueArmLists.Systems
import GeneralDeltaIP.CliqueWireTriple.Results

/-! # Three wire lists realizing the chosen arm bits -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Function

namespace ArmLists

variable {E M : Type} [Fintype E] [Fintype M] {k l : ℕ}
    {U A W : Space E} {Q : Set E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {β : Fin k} {σ w : E → Bits M} {F : E → Set M}

omit [Fintype E] in
/-- Every pair of distinct contacts realizes the sum of the two selected arm bits. -/
theorem carries (sys : ScalarSystem A tag f g β σ F)
    (choice : Allowed (boundary A tag f) (offer σ F) w)
    {i : E} {u v : M} (hu : u ∈ boundary A tag f i) (hv : v ∈ boundary A tag f i)
    (ne : u ≠ v) :
    Carries (privateSpace A tag i) f ((LinearMap.proj β).comp g) u v (w i u + w i v) := by
  apply (sys.exactBits i u hu v hv ne _).mpr
  rcases choice i u hu with eq | hit
  · rcases choice i v hv with eq' | hit
    · exact .inl (by rw [eq,eq'])
    exact .inr (.inr hit)
  exact .inr (.inl hit)

theorem lift (disp : SplitDisplay U Q l tag A W f g) (sys : ScalarSystem A tag f g β σ F)
    (choice : Allowed (boundary A tag f) (offer σ F) w) (i : E) :
    LiftsBit (privateSpace A tag i) f g β (dotProductBilin (ZMod 2) (ZMod 2) (w i)) := by
  rintro _ ⟨x,hx,rfl⟩ nz
  obtain ⟨v,hv⟩ := Function.ne_iff.mp nz
  have active : (boundary A tag f i).Nonempty := ⟨v,_,⟨x,hx,rfl⟩,hv⟩
  obtain ⟨comp,small,even⟩ := disp.local_data i (boundary_fiber active)
  obtain ⟨u,hu,j,hj,ne,eq⟩ := (contactPairs A _ comp f even small).2.1 x hx nz
  obtain ⟨z,elem,read,val⟩ := carries sys choice hu hj ne
  rw [eq]
  exact ⟨z,elem,read,val.trans ((ScalarChoices.pair_dot u j (w i)).symm.trans
    (dotProduct_comm _ _))⟩

end ArmLists

theorem armLists : ArmLists := by
  intro E M _ _ _ k l U A W Q tag f g β σ F w r disp sys choice roots
  obtain ⟨J,h,lists,eq⟩ := wireTriple U A W Q tag f g β _ r disp roots
    (ArmLists.lift disp sys choice)
  refine ⟨J,fun t ↦ Wire.gain (h t),lists,?_⟩
  intro e
  have hu := roots e.val.1 ⟨_,e.property.1⟩
  obtain ⟨x,hx,read,_⟩ := ArmLists.carries sys choice hu e.property.1 e.property.2.symm
  exact (eq e.val.1 (pair e.source e.target) ⟨x,hx.1,read⟩).trans
    ((dotProduct_comm (w e.val.1) _).trans (ScalarChoices.pair_dot e.source e.target _))

end GroupOptimization.GeneralDeltaIP.Clique
