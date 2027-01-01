import GeneralDeltaIP.Paper3.KpRestrict
import GeneralDeltaIP.CliquePhysical.Results

/-! # Exterior changes keep the ordinary interior and the hub fixed -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

variable {m n b d s : ℕ} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y D : Set M} {I₀ P : Set E} {S : Set (M ⊕ E)} {F : Set (Hub Y k)}
    {j₀ : F → E} {r₀ : Poles S F m → M} {L₀ : Poles S F m → Set (M ⊕ E)}

def Localized (H X : Space E) (f : Bits E →ₗ[ZMod 2] Bits M) (J : Set E) (D : Set M) :=
  ∀ w ∈ H, Jᶜ.indicator w ∈ X ∧ support (f (Jᶜ.indicator w)) ⊆ D

theorem adjust_exterior (vis : Visible X t f g R Y)
    (lay : Layout X t f g R Y D I S F j₀ r₀ L₀) (pos : 0 < m) :
    ∃ a c : Bits E → Poles S F m ⊕ M,
      (∀ x p u, Traced (center X (t ⁻¹' I)) f g x p u →
        Checks (center X (t ⁻¹' I)) a c x (Clique.scores r₀ p u) p) ∧
      ∀ (p : Bits M) (u : Bits (Fin k)) (v : Bits M), ∃ q : Bits M,
        Set.EqOn p q (Y ∪ D) ∧ Clique.scores r₀ q u = Clique.scores r₀ p u ∧
        (∀ x, Traced (center X (t ⁻¹' I)ᶜ) f g x p u → Traced (center X (t ⁻¹' I)ᶜ) f g x q u) ∧
        (∀ x, Traced (center X (t ⁻¹' I)) f g x q u ↔
          Checks (center X (t ⁻¹' I)) a c x (Clique.scores r₀ p u) v) := by
  let J := t ⁻¹' I
  choose a c test using ExternalRead.endpoints vis lay pos
  refine ⟨a,c,?_,?_⟩
  · intro x p u tr y hy
    exact (tr y hy.1).trans ((test y hy).2.2 p u)
  intro p u v
  let q : Bits M := fun w ↦ if w ∈ ExternalRead.fixed r₀ D then p w else v w
  have agree : Set.EqOn p q (ExternalRead.fixed r₀ D) :=
    fun _ hw ↦ (ite_eq_left hw).symm
  have fresh : Set.EqOn v q (ExternalRead.fixed r₀ D)ᶜ :=
    fun _ hw ↦ (ite_eq_right hw).symm
  have same := ExternalRead.same_scores u agree
  refine ⟨q,fun _ h ↦ agree (.inl h),same,fun _ ↦ vis.transfer lay.inside
    (fun _ h ↦ agree (.inl (.inl h))) (fun _ h ↦ agree (.inl (.inr h.1))),?_⟩
  have read (y) (hy : Pair.Elementary (center X J) y) :
      f y ⬝ᵥ q + g y ⬝ᵥ u = Sum.elim (Clique.scores r₀ p u) v (a y) +
        Sum.elim (Clique.scores r₀ p u) v (c y) := by
    obtain ⟨ga,gc,eq⟩ := test y hy
    rw [eq,same,ga.read fresh,gc.read fresh]
  intro x
  exact ⟨fun tr y hy ↦ (tr y hy.1).trans (read y hy),
    fun checks ↦ ExternalRead.of_elementary fun y hy ↦ (checks y hy).trans (read y hy).symm⟩

theorem local_test {H : Space E} (loc : Localized H X f I D)
    {x y : Bits E} {p p' : Bits M} {u : Bits (Fin k)}
    (tr : Traced (center X I) f g x p u) (tr' : Traced (center X I) f g y p' u)
    (same : Set.EqOn x y I) (keep : Set.EqOn p p' D) :
    x ∈ dual H ↔ y ∈ dual H := by
  rw [mem_dual,mem_dual]
  apply forall_congr'
  intro w
  apply forall_congr'
  intro hw
  obtain ⟨mem,sub⟩ := loc w hw
  let z := Iᶜ.indicator w
  have hz : z ∈ center X I :=
    Wing.mem_center_iff.mpr ⟨mem,fun i h ↦ Set.indicator_of_notMem (show i ∉ Iᶜ from fun h' ↦ h' h) w⟩
  have eq : w = I.indicator w + z := by
    ext i
    by_cases hi : i ∈ I <;> simp [z,hi]
  rw [eq,add_dotProduct,add_dotProduct,Pasting.dot_eq (Set.support_indicator_subset ..) same,
    tr z hz,tr' z hz,Pasting.dot_eq sub keep]

theorem make_local {H : Space E} {q' : Arc (Poles S F m) → E}
    (vis : Visible X t f g R Y) (layout : Layout X t f g R Y D I S F j₀ r₀ L₀)
    (pos : 0 < m) (dualEq : dual U = X ⊓ LinearMap.ker f ⊓ LinearMap.ker g)
    (pot : Potentials (center U P) (Physical.rows U X P f g r₀) q')
    (retain : Retains X (t ⁻¹' I) f g r₀ (Physical.rows U X P f g r₀))
    (loc : Localized H X f (t ⁻¹' I) (Y ∪ D)) :
    ∃ (a c : Bits E → Poles S F m ⊕ M) (B : Relations.Rel E (Poles S F m)),
      Seam (U ⊓ dual H) (t ⁻¹' I) (center X (t ⁻¹' I)) a c B ∧
      Potentials (center (U ⊓ dual H) P) B q' ∧
      m ≤ finrank (ZMod 2) (B.map (marks E _)) + finrank (ZMod 2) H := by
  let J := t ⁻¹' I
  obtain ⟨a,c,check,adjust⟩ := adjust_exterior vis layout pos
  have split := vis.pieces.1
  have seam : Seam U J (center X J) a c (Physical.rows U X P f g r₀) := by
    refine ⟨?_,?_,?_⟩
    · intro z hz e he
      exact fun h ↦ he ((Wing.mem_center_iff.mp hz).2 _ h)
    · intro x
      rw [mem_iff_traced dualEq]
      constructor
      · rintro ⟨p,u,tr⟩
        obtain ⟨inside,outside⟩ := (split.traced_iff I).mp tr
        obtain ⟨z,hz,same,eq⟩ := (retain x (Clique.scores r₀ p u)).mpr ⟨p,u,inside,rfl⟩
        exact ⟨z,hz,p,same,eq.symm ▸ check _ _ _ outside⟩
      rintro ⟨z,hz,v,same,tests⟩
      obtain ⟨p,u,inside,eq⟩ := (retain x (marks E _ z)).mp ⟨z,hz,same,rfl⟩
      obtain ⟨q,_,_,keep,outside⟩ := adjust p u v
      rw [← eq] at tests
      exact ⟨q,u,(split.traced_iff I).mpr ⟨keep x inside,(outside x).mpr tests⟩⟩
    intro z hz v
    obtain ⟨p,u,_,eq⟩ := (retain (phys E _ z) (marks E _ z)).mp ⟨z,hz,Set.eqOn_refl _ _,rfl⟩
    obtain ⟨q,_,_,_,outside⟩ := adjust p u v
    obtain ⟨x,hx⟩ := exists_traced (center X J) f g q u
    let y := J.piecewise (phys E _ z) x
    have tr : Traced (center X J) f g y q u :=
      hx.congr_outside (fun _ he ↦ (Set.piecewise_eq_of_notMem _ _ _ he).symm)
    refine ⟨y,fun _ he ↦ (Set.piecewise_eq_of_mem _ _ _ he).symm,?_⟩
    rw [← eq]
    exact (outside y).mp tr
  have rank := poleRank X t f g R Y D I S F j₀ r₀ L₀ vis layout _ retain
  have agree (x z v) (hz : z ∈ Physical.rows U X P f g r₀)
      (fits : Fits J (center X J) a c x z v) : x ∈ dual H ↔ phys E _ z ∈ dual H := by
    obtain ⟨_,p,u,tr,eq⟩ := hz
    obtain ⟨q,fix,_,_,outside⟩ := adjust p u v
    have test := fits.2
    rw [← eq] at test
    exact (local_test loc ((split.traced_iff I).mp tr).2 ((outside _).mpr test) fits.1 fix).symm
  obtain ⟨B',seam',pot',loss⟩ := restrict_seam seam pot H agree
  exact ⟨a,c,B',seam',pot',rank.trans loss⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
