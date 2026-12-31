import GeneralDeltaChallenges.InteriorOpp
import GeneralDeltaIP.Binary.Projection

/-! # Contracting a maximal set of edges without identifying terminals -/

namespace GroupOptimization.GeneralDeltaIP.Interior

open Binary Function Relations
open scoped Classical

private theorem zero_iff {E V : Type} (a z : E → V) (w : Bits V) (e : E) :
    Clique.cuts a z w e = 0 ↔ w (a e) = w (z e) :=
  (by decide : ∀ x y : ZMod 2, x + y = 0 ↔ x = y) _ _

theorem maxPins : MaxPins := by
  intro E V J _ a z t inj
  let family : Set (Set E) := {P | ∀ u : Bits J, ∃ w : Bits V,
    w ∘ t = u ∧ ∀ e ∈ P, w (a e) = w (z e)}
  have empty : ∅ ∈ family := fun u ↦
    ⟨extend t u 0,funext (inj.extend_apply u 0),fun _ h ↦ h.elim⟩
  obtain ⟨P,hP,best⟩ := Set.exists_max_image family Set.ncard family.toFinite ⟨∅,empty⟩
  refine ⟨P,hP,?_⟩
  intro w vanish pin
  funext e
  apply (zero_iff a z w e).mpr
  by_contra ne
  have out : e ∉ P := fun h ↦ ne (pin e h)
  have more : insert e P ∈ family := by
    intro u
    obtain ⟨v,back,flat⟩ := hP u
    by_cases eq : v (a e) = v (z e)
    · exact ⟨v,back,by rintro i (rfl|hi); exact eq; exact flat i hi⟩
    refine ⟨v + w,?_,?_⟩
    · funext j
      exact (congrArg₂ (· + ·) (congrFun back j) (congrFun vanish j)).trans (add_zero _)
    rintro i (rfl|hi)
    · exact (by decide : ∀ b c d f : ZMod 2, b ≠ c → d ≠ f → b + d = c + f)
        _ _ _ _ eq ne
    exact congrArg₂ (· + ·) (flat i hi) (pin i hi)
  have h := best _ more
  rw [Set.ncard_insert_of_notMem out] at h
  omega

theorem rooted : Rooted := by
  intro E V J _ _ a z t inj
  obtain ⟨P,lift,kill⟩ := maxPins a z t inj
  let q := signatures a z P
  have mono : Injective (q ∘ t) := by
    intro i j same
    obtain ⟨u,back,flat⟩ := lift (Pi.single i 1)
    have eq : u (t i) = u (t j) := congrFun same
      ⟨u,fun e he ↦ (zero_iff a z u e).mpr (flat e he)⟩
    change (u ∘ t) i = (u ∘ t) j at eq
    by_contra ne
    rw [back,Pi.single_eq_same,Pi.single_eq_of_ne (Ne.symm ne)] at eq
    exact one_ne_zero eq
  let r := invFun (q ∘ t) ∘ q
  have back : LeftInverse r t := leftInverse_invFun mono
  have pin (e) (he : e ∈ P) : r (a e) = r (z e) := by
    apply congrArg (invFun (q ∘ t))
    exact funext fun u ↦ (zero_iff a z u.val e).mp (u.property e he)
  refine ⟨P,r,back,pin,?_⟩
  ext x
  rw [mem_sectionSpace,compl_compl]
  constructor
  · rintro ⟨_,⟨w,rfl⟩,zero,rfl⟩
    let w' := w ∘ t ∘ r
    have same : Clique.cuts a z w = Clique.cuts a z w' := by
      rw [← sub_eq_zero,← map_sub]
      apply kill
      · funext j
        simp [w',back j]
      intro e he
      have flat := (zero_iff a z w e).mp (congrFun zero ⟨e,he⟩)
      simp [w',pin e he,flat]
    exact ⟨w ∘ t,congrArg (restrictCoords (ZMod 2) Pᶜ) same.symm⟩
  rintro ⟨u,rfl⟩
  refine ⟨_,⟨u ∘ r,rfl⟩,?_,rfl⟩
  funext e
  exact (zero_iff _ _ _ _).mpr (congrArg u (pin e e.property))

end GroupOptimization.GeneralDeltaIP.Interior
