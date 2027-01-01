import GeneralDeltaIP.AstraWalks.Pairs
import GeneralDeltaIP.AstraWalks.Signed

/-! # The leading edge contributes its variable with the orientation sign -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Pairings
open GeneralDeltaIP.Flow Wick Equality Matrix Finset
open scoped Classical

variable {K E U : Type} [Field K] {l r : E → U} {x y z : U}
  {A : Finset U} {S T : Finset E} {e f : E} {L X Y : List U}

variable [Fintype E]

omit [Fintype E] in
theorem orientation (n : x ≠ y) (h : nodes l r e = {x,y}) :
    l e = x ∧ r e = y ∨ l e = y ∧ r e = x := by
  have a : x ∈ nodes l r e := by simp [h]
  have b : y ∈ nodes l r e := by simp [h]
  rw [mem_nodes] at a b
  grind

theorem leading {g : (E → K) → K} (n : x ≠ y) (hx : x ∉ A) (hy : y ∉ A)
    (h : Signed (matchings l r A) g) :
    Signed (withPair l r x y A) (fun w ↦ matrix l r w x y * g w) := by
  let B := univ.filter fun e ↦ nodes l r e = {x,y}
  let F (e : E) := (matchings l r A).image (Insert.insert e)
  let a (e : E) (w : E → K) := alt (l e) (r e) (w e) x y * g w
  have node (e) (m : e ∈ B) : x ∈ nodes l r e := by rw [(mem_filter.mp m).2]; simp
  have each (e) (m : e ∈ B) : Signed (F e) (a e) := by
    have pos := Signed.extra e h (fun T t u ↦ hx ((in_pm.mp t).has u (node e m)))
    rcases orientation n (mem_filter.mp m).2 with ⟨u,v⟩|⟨u,v⟩
    · exact pos.congr (fun w ↦ by simp [a,alt,u,v,n])
    exact pos.neg.congr (fun w ↦ by simp [a,alt,u,v,n.symm])
  have dis (e) (m : e ∈ B) (f) (k : f ∈ B) (z : e ≠ f) : Disjoint (F e) (F f) := by
    refine disjoint_left.mpr ?_
    intro S u v
    have p := ((in_pair hx hy).mp (mem_biUnion.mpr ⟨e,m,u⟩)).1
    obtain ⟨R,_,rfl⟩ := mem_image.mp u
    have j : f ∈ insert e R := by
      obtain ⟨T,_,t⟩ := mem_image.mp v
      rw [← t]
      exact mem_insert_self ..
    exact z (p.unique (mem_insert_self ..) j (node e m) (node f k))
  refine (Signed.collect B F a each dis).congr ?_
  intro w
  simp only [a,matrix,Matrix.sum_apply,Finset.sum_mul]
  refine sum_subset (subset_univ _) ?_
  intro e _ v
  have out : nodes l r e ≠ {x,y} := fun h ↦ v (mem_filter.mpr ⟨mem_univ _,h⟩)
  have t : ¬ (l e = x ∧ r e = y) := fun ⟨u,s⟩ ↦ out (by simp [nodes,u,s])
  have u : ¬ (l e = y ∧ r e = x) := fun ⟨u,s⟩ ↦ out (by rw [nodes,u,s,pair_comm])
  simp [alt,t,u]

end GroupOptimization.GeneralDeltaIP.AstraWalks.Pairings
