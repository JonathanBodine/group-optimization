import GroupOptimization.DeltaModularIP.GraphicHostReduction.CoordinatesAtASeparationHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open GraphicHost

/-- Lemma F.5 (Coordinates at a separation). For a minimum separation of order at
most two, exactly one span contains all anchors. If it is Y's span, anchors on X
lie in Uₓᵧ. Compute the integral unimodular basis of (ii) and the set Tₓᵧ of (iii)
in polynomial time, with TU augmented sides containing the unit vectors and all
host vectors in Uₓᵧ represented up to sign as in (iv). -/
theorem coordinatesAtASeparation :
    ∃ (q : Program) (a e : ℕ), ∀ {b : Block} (K : Configuration b) (ν : ℕ)
      (X : Finset (Fin K.H.h)), LeastSeparation K.H ν X →
      (SpansAnchors K.H X ↔ ¬ SpansAnchors K.H Xᶜ) ∧
      (SpansAnchors K.H Xᶜ → ∀ j k hjk, K.H.anchor j k hjk ∈ X →
        (overQ K.H.C).col (K.H.anchor j k hjk) ∈ shared K.H X) ∧
      BitRun q a e (K.H.h + K.H.d + b.m)
        (.pair K.H.input (.pair (.idx ν) (.mask X))) fun out ↦
          ∃ (D : Coordinates K.H X ν) (η : ℤˣ), D.Separator η ∧ out = D.encode η := by
  suffices alg : ∃ (q : Program) (a e : ℕ), ∀ {b : Block} (K : Configuration b) (ν : ℕ)
      (X : Finset (Fin K.H.h)), LeastSeparation K.H ν X →
      BitRun q a e (K.H.h + K.H.d + b.m)
        (.pair K.H.input (.pair (.idx ν) (.mask X))) fun out ↦
          ∃ (D : Coordinates K.H X ν) (η : ℤˣ), D.Separator η ∧ out = D.encode η by
    obtain ⟨q,a,e,run⟩ := alg
    refine ⟨q,a,e,?_⟩
    intro b K ν X least
    refine ⟨coordinatesAtASeparation_aux_unique K.H X ?_,?_,run K ν X least⟩
    · have dim : finrank ℚ (shared K.H X) = ν := least.2.1.1
      have many : 4 ≤ b.m := b.many
      have := least.1
      omega
    · exact fun h j k lt hx ↦ ⟨Submodule.subset_span ⟨_,hx,rfl⟩,h j k lt⟩
  let Ω := Σ b : Block, Σ K : Configuration b, Σ ν : ℕ,
    {X : Finset (Fin K.H.h) // LeastSeparation K.H ν X}
  let m : Ω → ℕ := fun u ↦ u.1.m
  let H : ∀ u, Host (m u) := fun u ↦ u.2.1.H
  let ν : Ω → ℕ := fun u ↦ u.2.2.1
  let X : ∀ u, Finset (Fin (H u).h) := fun u ↦ u.2.2.2.val
  let N := fun u ↦ (H u).h + (H u).d + m u
  let src := fun u ↦ Value.pair (H u).input (.pair (.idx (ν u)) (.mask (X u)))
  have dim : ∀ u, finrank ℚ (shared (H u) (X u)) = ν u := fun u ↦ u.2.2.2.property.2.1.1
  have words : Time N (fun u ↦ (src u).words) := by
    have hm : Time N m := Small.base.mono fun _ ↦ Nat.le_add_left _ _
    have hd : Time N (fun u ↦ (H u).d) := Small.base.mono fun u ↦ by unfold N; omega
    have hh : Time N (fun u ↦ (H u).h) := Small.base.mono fun u ↦ by unfold N; omega
    have hn : Time N (fun u ↦ (Value.idx (ν u)).words) :=
      (Small.const 3).mono fun u ↦ Nat.succ_le_succ u.2.2.2.property.1
    exact WordCost.pair (coordinatesAtASeparation_aux_words hm hd hh)
      (WordCost.pair hn (WordCost.vec hh (.const 1)))
  let E : Env Ω := ⟨fun _ ↦ silent,N,src,fun u B ↦ (start (src u)).width ≤ B,
    words,Small.budget fun _ _ h ↦ le_trans (le_max_right _ _) h⟩
  have prog := coordinatesAtASeparation_aux_program dim (Run.arg E).fst (Run.arg E).snd.snd
  obtain ⟨q,t,run,⟨a,ht⟩,e,hb⟩ := Seed.Integral.simulated (prog.integer fun _ ↦ rfl)
  refine ⟨.code q,a,e,?_⟩
  intro b K k S least
  let u : Ω := ⟨b,K,k,S,least⟩
  let D := coordinatesAtASeparation_aux_coordinates (dim u)
  refine ⟨t u,_,.code (run u),(Seed.Integral.noCalls (run u)).1,?_,?_,
    D,_,coordinatesAtASeparation_aux_correct K least D,rfl⟩
  · exact ht u (start (src u)).width trivial
  · exact hb u _ le_rfl

end GroupOptimization.DeltaModularIP
end
