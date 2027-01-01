import GeneralDeltaIP.AstraWalks.Pairs

/-! # Splitting a matching family according to the next possible partner -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Pairings
open GeneralDeltaIP.Flow Wick Equality Matrix Finset
open scoped Classical

variable {K E U : Type} [Field K] {l r : E → U} {x y z : U}
  {A : Finset U} {S T : Finset E} {e f : E} {L X Y : List U}

variable [Fintype E]

def partners (l r : E → U) (x : U) (X Y : List U) :=
  (matchings l r (x :: (X ++ Y)).toFinset).filter fun S ↦
    ∃ e ∈ S, ∃ y ∈ Y, nodes l r e = {x,y}

theorem all_partners (ne : ∀ e, l e ≠ r e) :
    partners l r x [] L = matchings l r (x :: L).toFinset := by
  ext S
  simp only [partners,List.nil_append,mem_filter,and_iff_left_iff_imp,in_pm]
  intro h
  obtain ⟨e,m,u⟩ := h.cover (x := x) (by simp)
  obtain ⟨y,d,a⟩ := paired (ne e) u
  have z := h.has m (show y ∈ nodes l r e by simp [a])
  exact ⟨e,m,y,by simpa [d.symm] using z,a⟩

theorem split_partners (h : (x :: (X ++ y :: Y)).Nodup) :
    partners l r x X (y :: Y) =
      withPair l r x y (X ++ Y).toFinset ∪ partners l r x (X ++ [y]) Y ∧
    Disjoint (withPair l r x y (X ++ Y).toFinset) (partners l r x (X ++ [y]) Y) := by
  obtain ⟨a,b⟩ := List.nodup_cons.mp h
  obtain ⟨_,c,d⟩ := List.nodup_append.mp b
  obtain ⟨n,_⟩ := List.nodup_cons.mp c
  have t : y ∉ X := fun m ↦ d y m y (by simp) rfl
  have hx : x ∉ (X ++ Y).toFinset := by simp at a ⊢; tauto
  have hy : y ∉ (X ++ Y).toFinset := by simp [n,t]
  have ne : x ≠ y := fun e ↦ a (by simp [e])
  have eq : (x :: (X ++ y :: Y)).toFinset = insert x (insert y (X ++ Y).toFinset) := by
    ext; simp
  constructor
  · ext S
    simp only [mem_union,in_pair hx hy,partners,mem_filter,in_pm,List.append_assoc,
      List.singleton_append,eq,List.mem_cons]
    grind
  refine disjoint_left.mpr ?_
  intro S u v
  obtain ⟨p,e,m,w⟩ := (in_pair hx hy).mp u
  obtain ⟨_,f,k,z,lz,rz⟩ := mem_filter.mp v
  have q := p.unique m k (show x ∈ nodes l r e by rw [w];simp) (by rw [rz];simp)
  have ymem : y ∈ ({x,z} : Finset U) := by rw [← rz,← q,w]; simp
  simp [ne.symm] at ymem
  exact n (ymem.symm ▸ lz)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Pairings
