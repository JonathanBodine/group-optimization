import GeneralDeltaChallenges.CliqueTriple
import GeneralDeltaIP.CliqueScalar.Basic
import GeneralDeltaIP.Pair.Restrict

/-! # Three faithful sections for a prescribed scalar reading -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Function Block

namespace TripleSections

variable {E M : Type} {k : ℕ} {X : Space E} {S D : Set E} {w : Relations.Bits E}
  {f : Relations.Bits E →ₗ[ZMod 2] Relations.Bits M}

/-- Extend each gain coordinate from a faithful section to the ambient public space. -/
theorem extend [Fintype M] (sub : D ⊆ S) (p : PublicSection X f w D)
    (g : Relations.Bits E →ₗ[ZMod 2] Relations.Bits (Fin k)) :
    ∃ h, SectionGain X S D f g h := by
  let coord : Fin k → Relations.Bits (Fin k) →ₗ[ZMod 2] ZMod 2 := fun i ↦ LinearMap.proj i
  have kill (i : Fin k) : ∀ x ∈ center X Dᶜ, f x = 0 → (coord i).comp g x = 0 := by
    intro x hx zero
    rw [p.faithful x hx zero,map_zero]
  choose σ hσ using fun i ↦ Scalar.potential (kill i)
  let h : Reading M k := LinearMap.pi fun i ↦ dotProductBilin (ZMod 2) (ZMod 2) (σ i)
  refine ⟨h,sub,p.equal,p.faithful,p.slot,?_⟩
  intro x hx
  funext i
  exact (hσ i x hx).trans (dotProduct_comm (f x) (σ i))

/-- When the public image is zero the empty set has no slots to supply. -/
theorem empty (zero : ∀ y ∈ X.map f, y = 0)
    (g : Relations.Bits E →ₗ[ZMod 2] Relations.Bits (Fin k)) :
    SectionGain X S ∅ f g 0 := by
  have trivial (x : Relations.Bits E) (hx : x ∈ center X (∅ : Set E)ᶜ) : x = 0 := by
    have sub : support x ⊆ (∅ : Set E) := (Pair.mem_onSet.mp hx).2
    exact funext fun i ↦ by_contra fun hi ↦ sub (show i ∈ support x from hi)
  refine ⟨Set.empty_subset _,?_,fun x hx _ ↦ trivial x hx,?_,?_⟩
  · apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,hx.1,rfl⟩
    intro y hy
    rw [zero y hy]
    exact Submodule.zero_mem _
  · rintro i ⟨y,hy,ne⟩
    exact (ne (congrFun (zero y hy) i)).elim
  · intro x hx
    rw [trivial x hx,map_zero,map_zero,map_zero]

end TripleSections

theorem threeSections_of_tests (tests : ThreeTests) (sec : FindSection) : ThreeSections := by
  intro E M k _ _ A S comp X f g β a rank lifts
  let choices : Set (Relations.Bits M →ₗ[ZMod 2] ZMod 2) :=
    {b | ∃ D h, SectionGain X S D f g h ∧ ∀ y, h y β = b y}
  have agrees (y) (hy : y ∈ X.map f) (ny : y ≠ 0) : ∃ b ∈ choices, b y = a y := by
    obtain ⟨x,hx,rfl,val⟩ := lifts y hy ny
    obtain ⟨D,sub,pub⟩ := sec A S comp f rank x hx ny
    obtain ⟨h,gain⟩ := TripleSections.extend sub pub g
    let proj : Relations.Bits (Fin k) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj β
    exact ⟨proj.comp h,⟨D,h,gain,fun _ ↦ rfl⟩,(congrFun (gain.value x pub.kept) β).symm.trans val⟩
  have some : choices.Nonempty := by
    by_cases active : ∃ y ∈ X.map f, y ≠ 0
    · obtain ⟨y,hy,ny⟩ := active
      obtain ⟨b,hb,_⟩ := agrees y hy ny
      exact ⟨b,hb⟩
    push Not at active
    exact ⟨0,∅,0,TripleSections.empty active g,fun _ ↦ rfl⟩
  obtain ⟨q,allowed,eq⟩ := tests _ choices a rank some agrees
  change ∀ i, ∃ D h, SectionGain X S D f g h ∧ ∀ y, h y β = q i y at allowed
  choose D h spec using allowed
  refine ⟨D,h,fun i ↦ (spec i).1,fun y hy ↦ ?_⟩
  exact (Finset.sum_congr rfl (fun i _ ↦ (spec i).2 y)).trans (eq y hy)

end GroupOptimization.GeneralDeltaIP.Clique
