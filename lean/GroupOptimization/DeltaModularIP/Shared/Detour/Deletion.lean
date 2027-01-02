import GroupOptimization.DeltaModularIP.Shared.Detour.Values
import GroupOptimization.DeltaModularIP.Shared.Device.Extract
import GroupOptimization.DeltaModularIP.Shared.RationalWall.Complete

/-! # Clique minors across deletion and rational repair -/

namespace GroupOptimization.DeltaModularIP.Shared.Detour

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

theorem oneDeletion :
    open Finset Matrix Module Function in
    open Subdivision BoxGrid Switch in
    ∀ {E I : Type} [Fintype E] [Fintype I] (e : E) (U : Space (E ⊕ I)) (p : ℕ),
      HasMinor U (Clique.gradient (3*p)) → HasMinor (copies U (keep e I)) (Clique.gradient p) := by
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

theorem minorControl :
    open Finset Matrix Module Function in
    open Subdivision BoxGrid Switch in
    ∀ {E I : Type} [Fintype E] [Fintype I] (L : Submodule ℚ (E → ℚ))
      (M : Submodule ℚ (I → ℚ)) (d p : ℕ),
      rho L ≤ d → ¬ HasMinor (modTwo L) (Clique.gradient p) → HasMinor L M →
        rho M ≤ d ∧ ¬ HasMinor (modTwo M) (Clique.gradient ((2*Nat.log 2 d+1)*p)) := by
  rintro E I _ _ L _ d p cap excl ⟨J,M,minor,e,rfl⟩
  let := Fintype.ofEquiv I e
  rw [rho_copies e.surjective,modTwo_copies e.surjective]
  refine ⟨minor.rho_le.trans cap,?_⟩
  obtain ⟨N,h⟩ := minor.pair_rational
  have dist := (distance_map_le (modTwo M) N (read (ZMod 2) e)).trans
    (h.distance_le_log (rho_le_iff.mp cap))
  exact fun large ↦ excl ((h.binary.has.relabel e).trans
    (RationalWall.nearClique _ _ p _ dist large))

theorem afterRepair :
    open Finset Matrix Module Function in
    open Subdivision BoxGrid Switch in
    ∀ {E I : Type} [Fintype E] [Fintype I] (e : E) (U : Space (E ⊕ I))
      (M : Submodule ℚ (Others e ⊕ I → ℚ)) (d p : ℕ),
      distance (copies U (keep e I)) (modTwo M) ≤ Nat.log 2 d →
      ¬ HasMinor (modTwo M) (Clique.gradient p) →
        ¬ HasMinor U (Clique.gradient (moved d p)) := by
  intro E I _ _ e U M d p dist excl large
  exact excl (RationalWall.nearClique _ _ p _ dist (oneDeletion e U _ large))

end GroupOptimization.DeltaModularIP.Shared.Detour

/-! # Projection rank for the rational model and the missing edge -/

namespace GroupOptimization.DeltaModularIP.Shared.Detour

open Module Binary Saturation Subdivision Replication Relations Switch RationalWall
open scoped Classical

theorem modelRank :
    open Finset Matrix Function Cap in
    open BoxGrid in
    ∀ {E V I : Type} [Fintype E] [Fintype V] [Fintype I] (a z : E → V) (e : E)
      (C : I → V → ℚ) (d : ℕ), Bypass a z e → Neutral C → rho (model a z e C) ≤ d →
      let U := modTwo (model a z e C)
      let G := tension (ZMod 2) (rest e a) (rest e z)
      finrank (ZMod 2) U = finrank (ZMod 2) G ∧
      distance (U.map (phys (Others e) I)) G ≤ Nat.log 2 d ∧
      finrank (ZMod 2) (U ⊓ LinearMap.ker (phys (Others e) I) : Space (Others e ⊕ I)) ≤ Nat.log 2 d := by
  intro E V I _ _ _ a z e C d bypass neutral cap
  let L := model a z e C
  let f := (Sum.inl : Others e → Others e ⊕ I)
  have image : copies L f = tension ℚ (rest e a) (rest e z) := by
    ext y
    constructor
    · rintro ⟨_,⟨w,rfl⟩,rfl⟩
      exact ⟨w,rfl⟩
    rintro ⟨w,rfl⟩
    exact ⟨_,⟨w,rfl⟩,rfl⟩
  have ker : L ⊓ LinearMap.ker (read ℚ f) = ⊥ := by
    apply eq_bot_iff.mpr
    rintro y ⟨hy,zero⟩
    exact determined a z e C bypass neutral y hy (fun i ↦ congrFun (LinearMap.mem_ker.mp zero) i)
  have dim := finrank_map_add_finrank_inf_ker L (read ℚ f)
  rw [ker,finrank_bot,add_zero] at dim
  let U := modTwo L
  let G := tension (ZMod 2) (rest e a) (rest e z)
  have same : modTwo (copies L f) = G := by rw [image,tensionReduction]
  have rank : finrank (ZMod 2) U = finrank (ZMod 2) G := by
    rw [← same,finrank_modTwo,finrank_modTwo]
    exact dim.symm
  obtain ⟨le,loss⟩ := projectionLoss L f Sum.inl_injective
  rw [same] at le loss
  have bound : distance (U.map (phys (Others e) I)) G ≤ Nat.log 2 d :=
    loss.trans (Nat.log_mono_right cap)
  refine ⟨rank,bound,?_⟩
  have sub : U.map (phys (Others e) I) ≤ G := le
  have count := finrank_map_add_finrank_inf_ker U (phys (Others e) I)
  rw [distance_of_le sub,← rank,← count,Nat.add_sub_cancel_left] at bound
  exact bound

theorem reinsert :
    open Finset Matrix Function Cap in
    open BoxGrid in
    ∀ {E V I : Type} [Fintype V] (a z : E → V) (e : E) (A : I → Bits V),
      copies (system a z A) (Detour.keep e I) = system (rest e a) (rest e z) A := by
  intro E V I _ a z e A
  ext y
  constructor
  · rintro ⟨_,⟨w,rfl⟩,rfl⟩
    exact ⟨w,by funext i; cases i <;> rfl⟩
  rintro ⟨w,rfl⟩
  exact ⟨_,⟨w,rfl⟩,by funext i; cases i <;> rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Detour

/-! # Selecting simultaneous columns in the binary reduction -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Detour

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision BoxGrid Switch

variable {E V I J R : Type} {a z : E → V} {e : E} {C : I → V → ℚ}
    {p b d h k m n : ℕ} {S : Set V}

theorem reduce :
    ∀ {E V I : Type} [Fintype E] [Fintype V] [Fintype I] (a z : E → V) (e : E)
      (C : I → V → ℚ) (S : Set V) (o : V) (d n : ℕ), o ∉ S →
      Bypass a z e → Neutral C → rho (model a z e C) ≤ d → Thin C S n →
      (∀ v ∈ S, detected C v ∧ (∑ i, C i v) = 0) →
      ∃ (A : I → Bits V) (Y : Set V), Y ⊆ S ∧ S.ncard ≤ Y.ncard + 2^(Nat.log 2 d)*n ∧
        Switch.Even A ∧ Thin A Y n ∧ (∀ v ∈ Y, column A v ≠ 0 ∧ (∑ i, A i v) = 0) ∧
        distance (copies (system a z A) (Detour.keep e I)) (modTwo (model a z e C)) ≤ Nat.log 2 d := by
  intro E V I _ _ _ a z e C S o d n outside bypass neutral cap thin tested
  let U := modTwo (model a z e C)
  obtain ⟨dim,loss,ker⟩ := modelRank a z e C d bypass neutral cap
  have select (v : V) :
      ∃ (c : ZMod 2) (y : Bits I), v ∈ S → candidates C v y ∧
        Sum.elim (c • point (rest e a) (rest e z) v) y ∈ U := by
    by_cases hv : v ∈ S
    · obtain ⟨c,y,h⟩ := reducePoint a z e C v (tested v hv).1
      exact ⟨c,y,fun _ ↦ h⟩
    exact ⟨0,0,fun h ↦ (hv h).elim⟩
  choose c y rule using select
  let Y := {v ∈ S | c v = 1}
  have sub : Y ⊆ S := fun _ h ↦ h.1
  have bad : (S \ Y).ncard ≤ 2^(Nat.log 2 d)*n := by
    have thin' : Thin C (S \ Y) n := by
      intro i
      exact (Set.ncard_le_ncard (show {v ∈ S \ Y | C i v ≠ 0} ⊆ {v ∈ S | C i v ≠ 0} from
        fun _ h ↦ ⟨h.1.1,h.2⟩)).trans (thin i)
    refine fewMissing U C _ y n _ ker thin' (fun v hv ↦ (rule v hv.1).1) ?_
    intro v hv
    have zero : c v = 0 := by
      have notOne : c v ≠ 1 := fun h ↦ hv.2 ⟨hv.1,h⟩
      exact (by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) _ notOne
    simpa [zero] using (rule v hv.1).2
  have compat : Compatible (rest e a) (rest e z) U Y y := by
    intro v hv
    simpa [hv.2] using (rule v hv.1).2
  obtain ⟨A,even,same,cover⟩ :=
    weave (rest e a) (rest e z) U Y y o (fun h ↦ outside (sub h)) compat
  have agree (v) (hv : v ∈ Y) : candidates C v (column A v) := by
    rw [same v hv]
    exact (rule v hv.1).1
  refine ⟨A,Y,sub,?_,even,?_,?_,?_⟩
  · have := Set.ncard_sdiff_add_ncard_of_subset sub
    omega
  · intro i
    refine (Set.ncard_le_ncard ?_).trans (thin i)
    exact fun v hv ↦ ⟨sub hv.1,fun eq ↦ hv.2 ((agree v hv.1).2.1 i eq)⟩
  · intro v hv
    exact ⟨(agree v hv).1,(agree v hv).2.2 (tested v (sub hv)).2⟩
  rw [reinsert]
  exact near _ _ _ _ _ dim loss even bypass cover

theorem sparseReadings :
    ∀ d p : ℕ, ∃ h b : ℕ, ∀ {E V I : Type} [Fintype E] [Fintype V] [Fintype I]
      (a z : E → V) (e : E) (C : I → V → ℚ) (S : Set V) (o : V), o ∉ S →
      Bypass a z e → Neutral C → rho (model a z e C) ≤ d →
      ¬ HasMinor (modTwo (model a z e C)) (Clique.gradient p) →
      Mobile a z S h → (∀ v ∈ S, detected C v ∧ (∑ i, C i v) = 0) →
        2*S.ncard ≤ Fintype.card I + b := by
  intro d p
  obtain ⟨h,n,thin⟩ := thinRows d
  obtain ⟨h',b,count⟩ := binaryLimit (moved d p) n
  refine ⟨max h h',b + 2 * (2^(Nat.log 2 d)*n),?_⟩
  intro E V I _ _ _ a z e C S o outside bypass neutral cap ban mobile test
  have domain : Mobile a z S h := by
    intro R J _ _ bound
    exact mobile (bound.trans (le_max_left h h'))
  obtain ⟨A,Y,sub,size,even,few,hit,price⟩ :=
    reduce a z e C S o d n outside bypass neutral cap (thin a z e C S bypass neutral cap domain) test
  have moves : Mobile a z Y h' := by
    intro R J _ _ bound x g inj inc
    exact mobile (bound.trans (le_max_right h h')) x g inj (inc.trans sub)
  have final := count a z A Y even moves (afterRepair e _ _ d p price ban) few hit
  omega

theorem onMinor :
    ∀ d p : ℕ, ∃ h b : ℕ, ∀ {E V I F : Type} [Fintype E] [Fintype V] [Fintype I] [Fintype F]
      (a z : E → V) (e : E) (C : I → V → ℚ) (S : Set V) (o : V)
      (L : Submodule ℚ (F → ℚ)), o ∉ S → rho L ≤ d → ¬ HasMinor (modTwo L) (Clique.gradient p) →
      Bypass a z e → Neutral C → HasMinor L (model a z e C) →
      Mobile a z S h → (∀ v ∈ S, detected C v ∧ (∑ i, C i v) = 0) →
        2*S.ncard ≤ Fintype.card I + b := by
  intro d p
  obtain ⟨h,b,solve⟩ := sparseReadings d ((2*Nat.log 2 d+1)*p)
  refine ⟨h,b,?_⟩
  intro E V I F _ _ _ _ a z e C S o L out cap ban bypass neutral minor
  obtain ⟨small,exclude⟩ := minorControl L _ d p cap ban minor
  exact solve a z e C S o out bypass neutral small exclude

end GroupOptimization.DeltaModularIP.Shared.Detour

end
