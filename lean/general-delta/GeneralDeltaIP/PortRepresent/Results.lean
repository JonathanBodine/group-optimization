import GeneralDeltaChallenges.PortWings
import GeneralDeltaIP.PortLinkPack.Results

/-! # A numbered private-block representation of an expanded display -/

namespace GroupOptimization.GeneralDeltaIP.PortLinks

open Matrix PortMinor

private theorem expanded_space {I Y : Type} {E : I → Type} {p : I → ℕ} {t n h : ℕ}
    (P : Parts E p t) (C : Matrix (Fin t) Y ℚ) (B : Matrix (Fin t) (Labels E Y) ℤ)
    (read : B.map (Int.castRingHom ℚ) = readingMat P C)
    (e : Fin h ≃ Rows p) (d : Fin n ≃ Labels E Y) :
    Display.space ((expanded P C).submatrix id d) =
      Cap.rowSpace ((privateMat P Y).submatrix e d) ⊔ Cap.rowSpace (B.submatrix id d) := by
  have bottom (r : Fin h) :
      (((privateMat P Y).submatrix e d).map (Int.castRingHom ℚ)).row r =
      ((expanded P C).submatrix id d).row (.inr (e r)) := by
    funext j
    change ((privateMat P Y (e r) (d j) : ℤ) : ℚ) = expanded P C (.inr (e r)) (d j)
    cases d j with
    | inl k =>
      by_cases h : (e r).1 = k.1 <;> simp [privateMat,expanded,privateRows,h]
    | inr k => simp [privateMat,expanded]
  have top (r : Fin t) : ((B.submatrix id d).map (Int.castRingHom ℚ)).row r =
      ((expanded P C).submatrix id d).row (.inl r) := by
    funext j
    change B.map (Int.castRingHom ℚ) r (d j) = expanded P C (.inl r) (d j)
    rw [read]
    cases d j <;> rfl
  rw [Display.space,Cap.rowSpace,Cap.rowSpace,← Submodule.span_union]
  congr 1
  ext x
  constructor
  · rintro ⟨r|r,rfl⟩
    · exact Or.inr ⟨r,top r⟩
    obtain ⟨s,rfl⟩ := e.surjective r
    exact Or.inl ⟨s,bottom s⟩
  rintro (⟨r,rfl⟩|⟨r,rfl⟩)
  · exact ⟨_,(bottom r).symm⟩
  exact ⟨_,(top r).symm⟩

theorem representOf (placeAll : Realize) (numbered : Number) : Represent := by
  intro I Y _ _ _ E _ p t N P C A σ q n d shows good simple bound
  obtain ⟨read,⟨data⟩⟩ := placeAll P C A σ shows good simple
  let e := (Fintype.equivFin (Rows p)).symm
  obtain ⟨D,eq⟩ := numbered own (privateMat P Y) (expand P A σ) (links A) data e d
  refine ⟨_,_,I ⊕ Y,inferInstance,_,_,D,?_,expanded_space P C _ read e d⟩
  rw [eq]
  exact packing A bound

end GroupOptimization.GeneralDeltaIP.PortLinks
