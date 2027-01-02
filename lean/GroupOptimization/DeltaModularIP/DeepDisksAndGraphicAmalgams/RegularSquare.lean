import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.RegularPatches

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

open PlaneWall (Sphere)

/-- Theorem 8.7 (Regular square). A rational wall in any orientation with bounded
maximal-minor ratio and clique-free binary reduction has nearby local readings
and a regular square of side at least ηr avoiding the exceptions. -/
theorem regularSquare (D p : ℕ) (hD : 2 ≤ D) (hp : 5 ≤ p) :
    ∃ (a b r₀ : ℕ) (η : ℝ), 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ r₀ ∧ 0 < η ∧
    ∀ {U E F : Type} [Fintype U] [Fintype E] [Fintype F] {r : ℕ} {G : Graph U E},
    max 4 r₀ ≤ r → ∀ (H : Wall G r) (L : RationalSpace (E ⊕ F)),
    H.whole → H.omitted = ∅ → μ L ≤ D →
    L.map (read ℚ Sum.inl) = LinearMap.range (G.gradient ℚ) → excludes (bin L) p →
    ∃ (A : Readings (ZMod 2) U F) (V : BinarySpace (E ⊕ F)) (Q : Set (Set F))
      (X : Set (Point r)) (S : Square r) (o : Point r),
      Attached G A V ∧ dist (bin L) V ≤ b ∧ Parts A.T Q ∧ X.ncard ≤ a ∧
      localParts H A.P Q X a ∧ η*r ≤ S.side ∧ S.points.ncard = S.side^2 ∧
      S.points ⊆ central r 1000 ∧ Disjoint S.points X ∧
      (∃ c, corner c ∧ wallDist o c ≤ 5) ∧ regularOn H A.P V Q S o a := by
  obtain ⟨k,b,r₀,hk,_,_,localize⟩ := regularSquare_aux_local D p
  obtain ⟨η,B,r₁,hη,patch⟩ := (regularPatches D p b hD hp).2 k hk
  refine ⟨k+1,max B 1,max 20 (max r₀ r₁),η,by omega,by omega,by omega,hη,?_⟩
  intro U E F _ _ _ r G tall H L whole all cap grad none
  obtain ⟨s,M,full,forward,cost,red,eq,same⟩ := regularSquare_aux_normalize H whole L grad
  let W := regularSquare_aux_wall H s
  obtain ⟨A,V,Q,X,data,parts,few,loc⟩ :=
    localize (by omega : r₀ ≤ r) W M full all forward (cost.le.trans cap) eq (red.symm ▸ none)
  obtain ⟨Q',P,hz,o,S,V',parts',refinement,_,edit,near,size,area,box,off,att,reg,close⟩ :=
    patch W M A V (by omega) data Q X parts few loc
  refine ⟨⟨A.T,P,hz⟩,V',Q',insert o X,S,o,⟨whole.2.2,?_⟩,?_,parts',
    (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right few 1),
    regularSquare_aux_preserve W A loc refinement edit,size,area,box,?_,near,?_,reg.2⟩
  · intro x
    unfold ReadingEquations
    rw [← same]
    exact att.2 x
  · rw [← red]
    exact close.trans (le_max_left _ _)
  · refine Set.disjoint_left.mpr fun p hp hm ↦ ?_
    rcases hm with rfl|hm
    · exact regularSquare_aux_corner (by omega) near (box hp)
    exact Set.disjoint_left.mp off hp hm
  exact fun q hq hit x hx y hy ↦ (reg.1 q hq hit x hx y hy).trans (Nat.le_succ _)

end GroupOptimization.DeltaModularIP.Disk
end
