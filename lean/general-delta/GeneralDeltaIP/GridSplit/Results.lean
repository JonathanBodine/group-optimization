import GeneralDeltaIP.GridSplit.Quotient

/-! # Reading a cut by two surjective linear traces

Evaluate the quotient map on the left word padded with zeros, and on the
negative of the padded right word. Each quotient value is attained by a
single original word on both sides: take the difference of two original
words that lift the left and right parts of a representative.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Replication BoundarySplit

theorem boundarySplit : BoundarySplit := by
  intro K X Y _ _ _ U t ord
  obtain ⟨f,ker,onto⟩ := obstruction U t ord
  let L := f.comp ((joinWords K X Y).comp (LinearMap.inl K (X → K) (Y → K)))
  let R := -(f.comp ((joinWords K X Y).comp (LinearMap.inr K (X → K) (Y → K))))
  have value (x : X ⊕ Y → K) : L (x ∘ Sum.inl) - R (x ∘ Sum.inr) = f x := by
    change f (Sum.elim (x ∘ Sum.inl) (0 : Y → K)) -
      -f (Sum.elim (0 : X → K) (x ∘ Sum.inr)) = f x
    rw [sub_neg_eq_add,← map_add]
    congr 1
    funext i
    cases i <;> simp
  have same (x) (hx : x ∈ U) : L (x ∘ Sum.inl) = R (x ∘ Sum.inr) :=
    sub_eq_zero.mp ((value x).trans ((ker x (le_envelope U hx)).mpr hx))
  have realize (z) : ∃ x ∈ U, L (x ∘ Sum.inl) = z := by
    obtain ⟨r,hr,rfl⟩ := onto z
    obtain ⟨⟨x,hx,l⟩,⟨y,hy,k⟩⟩ := mem_directSum.mp hr
    change x ∘ Sum.inl = r ∘ Sum.inl at l
    change y ∘ Sum.inr = r ∘ Sum.inr at k
    refine ⟨x-y,U.sub_mem hx hy,?_⟩
    change L (x ∘ Sum.inl - y ∘ Sum.inl) = _
    rw [map_sub,l,same y hy,k,value]
  have left : (copies U Sum.inl).map L = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨x,hx,hz⟩ := realize z
    exact ⟨_,⟨x,hx,rfl⟩,hz⟩
  have right : (copies U Sum.inr).map R = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨x,hx,hz⟩ := realize z
    exact ⟨_,⟨x,hx,rfl⟩,(same x hx).symm.trans hz⟩
  refine ⟨⟨_,L,left⟩,⟨_,R,right⟩,?_⟩
  ext x
  rw [Trace.mem_glue]
  constructor
  · exact fun hx ↦ ⟨⟨x,hx,rfl⟩,⟨x,hx,rfl⟩,same x hx⟩
  rintro ⟨hx,hy,eq⟩
  exact (ker x (mem_directSum.mpr ⟨hx,hy⟩)).mp ((value x).symm.trans (sub_eq_zero.mpr eq))

end GroupOptimization.GeneralDeltaIP.Grid
