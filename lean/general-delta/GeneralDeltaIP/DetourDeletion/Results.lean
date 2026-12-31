import GeneralDeltaChallenges.DetourDeletion
import GeneralDeltaIP.DeviceOutside.Results
import GeneralDeltaIP.GridRead.Results
import GeneralDeltaIP.Minors.Descent
import GeneralDeltaIP.RationalWallClique.Results
import GeneralDeltaIP.Replication.Spectrum

/-! # Clique minors across deletion and rational repair -/

namespace GroupOptimization.GeneralDeltaIP.Detour

open Binary Cap Saturation Relations Replication
open scoped Classical

variable {E I : Type}

private theorem surviving (e : E) (z : E ⊕ I) (hz : z ≠ .inl e) :
    ∃ i, keep e I i = z := by
  cases z with
  | inl a => exact ⟨.inl ⟨a,fun h ↦ hz (congrArg Sum.inl h)⟩,rfl⟩
  | inr a => exact ⟨.inr a,rfl⟩

/-- A masked coordinate is absent even from a pinned reading of a clique,
since each edge sees a difference of two distinct potentials. -/
private theorem unmasked (e : E) (U : Space (E ⊕ I)) (p : ℕ) (S : Set (E ⊕ I))
    (f : Clique.Edge p → E ⊕ I)
    (eq : Grid.pinRead (U.map (Device.keep {Sum.inl e}ᶜ)) S f = Clique.gradient p)
    (i : Clique.Edge p) : f i ≠ .inl e := by
  let u : Fin p → ZMod 2 := Pi.single i.val.1 1
  have mem : Clique.difference p u ∈ Grid.pinRead (U.map (Device.keep {Sum.inl e}ᶜ)) S f := by
    rw [eq]
    exact ⟨u,rfl⟩
  obtain ⟨_,⟨v,_,rfl⟩,_,readout⟩ := Grid.mem_pinRead.mp mem
  intro h
  have zero := (congrFun readout i).symm
  rw [Function.comp_apply,h] at zero
  have bad : u i.val.1 - u i.val.2 = 0 :=
    zero.trans (Set.indicator_of_notMem (by simp) v)
  simp [u,Pi.single_eq_of_ne i.property.ne.symm] at bad

private theorem drop_mask (e : E) (U : Space (E ⊕ I)) (S : Set (E ⊕ I))
    {J : Type} (g : J → Others e ⊕ I) :
    Grid.pinRead (copies U (keep e I)) (keep e I ⁻¹' S) g =
      Grid.pinRead (U.map (Device.keep {Sum.inl e}ᶜ)) S (keep e I ∘ g) := by
  have same (x : Bits (E ⊕ I)) (i : Others e ⊕ I) :
      Device.keep {Sum.inl e}ᶜ x (keep e I i) = x (keep e I i) := by
    apply Set.indicator_of_mem
    cases i with
    | inl a => exact fun h ↦ a.property (Sum.inl.inj h)
    | inr a => simp [keep]
  ext z
  rw [Grid.mem_pinRead,Grid.mem_pinRead]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,zero,rfl⟩
    refine ⟨_,⟨x,hx,rfl⟩,?_,funext fun i ↦ same x (g i)⟩
    intro z hz
    by_cases h : z = .inl e
    · subst z
      exact Set.indicator_of_notMem (by simp) x
    obtain ⟨i,rfl⟩ := surviving e z h
    exact (same x i).trans (zero i hz)
  rintro ⟨_,⟨x,hx,rfl⟩,zero,rfl⟩
  exact ⟨_,⟨x,hx,rfl⟩,fun i hi ↦ (same x i).symm.trans (zero _ hi),
    funext fun i ↦ (same x (g i)).symm⟩

theorem oneDeletion : OneDeletion := by
  intro E I _ _ e U p large
  have dist := Device.distance_keep U {Sum.inl e}
  rw [Set.ncard_singleton] at dist
  obtain ⟨S,f,inj,off,eq⟩ := (Grid.readMinor _ _).mp
    (RationalWall.nearClique U _ p 1 dist large)
  choose g hg using fun i ↦ surviving e (f i) (unmasked e U p S f eq i)
  apply (Grid.readMinor _ _).mpr
  refine ⟨keep e I ⁻¹' S,g,?_,?_,?_⟩
  · intro i j h
    exact inj ((hg i).symm.trans ((congrArg (keep e I) h).trans (hg j)))
  · exact fun i hi ↦ off i ((hg i) ▸ (show keep e I (g i) ∈ S from hi))
  rw [drop_mask,show keep e I ∘ g = f from funext hg,eq]

theorem minorControl : MinorControl := by
  rintro E I _ _ L _ d p cap excl ⟨J,M,minor,e,rfl⟩
  let := Fintype.ofEquiv I e
  rw [rho_copies e.surjective,modTwo_copies e.surjective]
  refine ⟨minor.rho_le.trans cap,?_⟩
  obtain ⟨N,h⟩ := minor.pair_rational
  have dist := (distance_map_le (modTwo M) N (read (ZMod 2) e)).trans
    (h.distance_le_log (rho_le_iff.mp cap))
  exact fun large ↦ excl ((h.binary.has.relabel e).trans
    (RationalWall.nearClique _ _ p _ dist large))

theorem afterRepair : AfterRepair := by
  intro E I _ _ e U M d p dist excl large
  exact excl (RationalWall.nearClique _ _ p _ dist (oneDeletion e U _ large))

end GroupOptimization.GeneralDeltaIP.Detour
