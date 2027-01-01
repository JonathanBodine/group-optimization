import GeneralDeltaIP.Paper3.KpOfferRelease

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Offer

open Binary Relations Clique Signed Function Block Matrix Kp.Gain
open scoped Classical

variable {E M : Type} {k l : ℕ} {U A W : Space E} {tag : E → E} {Q : Set E}
  {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
  {i : E} {u v : M} {h : E → M → Word k} {q : Reading M k}
  {D J : Set E} {X : Space E}


variable [Fintype E] [Fintype M] {β : Fin k} {σ : E → Bits M} {F : E → Set M}
  {P : Word k →ₗ[ZMod 2] Word k} {w : E → Bits M}

/-- Work in the spaces of the original display while choosing the scalar
lifts for a projected reading. -/
theorem lifts (disp : SplitDisplay U Q l tag A W f g)
    (sys : ScalarSystem A tag f (P.comp g) β σ F) (choice : Allowed (boundary A tag f) (offer σ F) w)
    (i : E) : LiftsBit (privateSpace A tag i) f (P.comp g) β
        (dotProductBilin (ZMod 2) (ZMod 2) (w i)) := by
  rintro _ ⟨x,hx,rfl⟩ nz
  obtain ⟨v,hv⟩ := Function.ne_iff.mp nz
  have active : (boundary A tag f i).Nonempty := ⟨v,_,⟨x,hx,rfl⟩,hv⟩
  obtain ⟨comp,small,even⟩ := disp.local_data i (boundary_fiber active)
  obtain ⟨u,hu,j,hj,ne,eq⟩ := (contactPairs A _ comp f even small).2.1 x hx nz
  obtain ⟨z,elem,read,val⟩ := ArmLists.carries sys choice hu hj ne
  rw [eq]
  exact ⟨z,elem,read,val.trans ((ScalarChoices.pair_dot u j (w i)).symm.trans
    (dotProduct_comm _ _))⟩

omit [Fintype E] in
theorem extend {S : Set E} (sec : SectionGain X S D f (P.comp g) q) :
    ∃ a, SectionGain X S D f g a ∧ ∀ y ∈ X.map f, P (a y) = q y := by
  have pub : PublicSection X f 0 D :=
    ⟨Submodule.zero_mem _,sec.equal,sec.faithful,sec.slot⟩
  obtain ⟨a,unprojected⟩ := TripleSections.extend sec.sub pub g
  refine ⟨a,unprojected,?_⟩
  intro y hy
  rw [← sec.equal] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  rw [← unprojected.value _ hx]
  exact sec.value _ hx

theorem local_triple (disp : SplitDisplay U Q l tag A W f g)
    (sys : ScalarSystem A tag f (P.comp g) β σ F)
    (choice : Allowed (boundary A tag f) (offer σ F) w) (i : E) :
    ∃ (a : Fin 3 → M → Word k) (z : ZMod 2), (∀ t, Good A tag f g i (a t)) ∧
      ∀ v ∈ boundary A tag f i, w i v = P (a 0 v + a 1 v + a 2 v) β + z := by
  rcases (boundary A tag f i).eq_empty_or_nonempty with empty|active
  · obtain ⟨a,good⟩ := live disp i
    exact ⟨fun _ ↦ a,0,fun _ ↦ good,fun v hv ↦ False.elim (by rw [empty] at hv; exact hv)⟩
  obtain ⟨comp,small,even⟩ := disp.local_data i (boundary_fiber active)
  obtain ⟨rank,_,pairs⟩ := contactPairs A _ comp f even small
  obtain ⟨D,y,sec,total⟩ := threeSections A _ comp f (P.comp g) β _ rank
    (lifts disp sys choice i)
  choose a actual eq using fun t ↦ extend (sec t)
  let c := fun v ↦ armsOf (a 0) v + armsOf (a 1) v + armsOf (a 2) v
  obtain ⟨u,hu⟩ := active
  refine ⟨fun t ↦ armsOf (a t),w i u + P (c u) β,fun t ↦ fromSection (actual t),?_⟩
  intro v hv
  have mem : pair u v ∈ (privateSpace A tag i).map f := by
    by_cases ne : u = v
    · rw [ne,show pair v v = 0 from funext fun _ ↦ CharTwo.add_self_eq_zero _]
      exact Submodule.zero_mem _
    obtain ⟨x,hx,fx⟩ := pairs _ hu _ hv ne
    exact ⟨x,hx.1,fx⟩
  have sum := total _ mem
  change ∑ t, y t (pair u v) β = w i ⬝ᵥ pair u v at sum
  rw [Fin.sum_univ_three,dotProduct_comm,ScalarChoices.pair_dot,
    ← eq 0 _ mem,← eq 1 _ mem,← eq 2 _ mem] at sum
  have rule : c u + c v = a 0 (pair u v) + a 1 (pair u v) + a 2 (pair u v) := by
    simp only [c,armsOf,pair,map_add]
    ac_rfl
  have bit : P (c u) β + P (c v) β = w i u + w i v := by
    rw [← Pi.add_apply,← map_add,rule,map_add,map_add,Pi.add_apply,Pi.add_apply]
    exact sum
  exact (by decide : ∀ a b c d : ZMod 2, a+b=c+d → d=b+(c+a)) _ _ _ _ bit

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Offer
