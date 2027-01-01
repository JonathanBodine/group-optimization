import GeneralDeltaIP.AstraWalks.Objects

/-! # Incidence and weight counting at a perfect matching -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
variable {e : Transition f p} {S : Finset (Link f p)} {F : Finset P}
  {A : Finset (I ⊕ P)} {u : I ⊕ P}

variable [Fintype I] [Fintype P]

private def site (S : Finset (Link f p)) (v : V) :=
  univ.filter fun e : Transition f p ↦ Sum.inl e ∈ S ∧ spot f p e.val.1 = some (v,true)

private def pickEnd (c : Bool) (e : Transition f p) := if c then e.val.1 else e.val.2

omit [Fintype I] [Fintype P] in
private theorem pick_mem (c : Bool) (e : Transition f p) :
    pickEnd c e ∈ pair f p (.inl e) := by
  rw [transMem]; unfold pickEnd; split <;> simp

private theorem at_site (h : S ∈ links f p F) (v : V) (c : Bool) :
    (endsAt f p (select f p S) (v,c)).card = (site S v).card := by
  have eq : endsAt f p (select f p S) (v,c) = (site S v).image (pickEnd c) := by
    ext x
    constructor
    · intro m
      obtain ⟨_,a,b⟩ := mem_filter.mp m
      obtain ⟨e,n,t⟩ := paired_end h a b
      obtain ⟨u,k,_⟩ := signs t b
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,n,k⟩,by cases c <;> exact u.symm⟩
    intro m
    obtain ⟨e,n,rfl⟩ := mem_image.mp m
    obtain ⟨_,j,k⟩ := mem_filter.mp n
    refine mem_filter.mpr ⟨mem_univ _,active h j (pick_mem c e),?_⟩
    cases c
    · exact (signs (e := e) (transMem.mpr (.inl rfl)) k).2.2
    exact k
  rw [eq]
  refine card_image_of_injOn ?_
  intro e m d n u
  have a := (mem_filter.mp m).2.1
  have b := (mem_filter.mp n).2.1
  exact Sum.inl.inj ((matched h).unique a b (pick_mem c e) (u.symm ▸ pick_mem c d))

theorem balance (h : S ∈ links f p F) : binary f p (select f p S) := by
  intro v
  rw [at_site h,at_site h]

private theorem total_label (A : Finset (I ⊕ P)) :
    ∑ x : Node I P, (if x.1 ∈ A then γ x else 0) = ∑ u ∈ A, label γ u := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have e (u : I ⊕ P) : (if u ∈ A then γ (u,true) else 0) +
      (if u ∈ A then γ (u,false) else 0) = if u ∈ A then label γ u else 0 := by
    unfold label; split <;> simp
  simp only [e,← sum_filter]
  simp

omit [Fintype I] [Fintype P] in
private theorem sum_pair {E U : Type} {l r : E → U} {e : E} (d : l e ≠ r e) (w : U → G) :
    ∑ x ∈ nodes l r e, w x = w (l e) + w (r e) := by
  rw [nodes,sum_insert (mt mem_singleton.mp d),sum_singleton]

theorem sum_label (zero : ∀ i, γ (leaf i) = 0) (h : S ∈ links f p F) :
    ∑ e ∈ S, charge (toll f p γ) e = ∑ u ∈ select f p S, label γ u := by
  let A := select f p S
  let w := fun x : Node I P ↦ if x.1 ∈ A then γ x else 0
  have eq (a : Link f p) (m : a ∈ S) :
      charge (toll f p γ) a = ∑ x ∈ pair f p a, w x := by
    rw [pair,sum_pair (different a)]
    cases a with
    | inl e =>
      have l : e.val.1.1 ∈ A := active h m (transMem.mpr (.inl rfl))
      have r : e.val.2.1 ∈ A := active h m (transMem.mpr (.inr rfl))
      simp [first,second,leftEnd,rightEnd,dirs,charge,toll,w,mate_twice,l,r]
    | inr u =>
      have n : u ∉ A := by simp [A,select,m]
      simp [charge,w,first,second,leftEnd,rightEnd,n]
  rw [sum_congr rfl eq,← sum_biUnion (fun _ m _ n d ↦ (matched h).2 _ m _ n d),
    ← total_label]
  change (∑ x ∈ S.biUnion (nodes (first f p) (second f p)), w x) = ∑ x, w x
  have t : S.biUnion (nodes (first f p) (second f p)) = univ \ F.image leaf := by
    convert (matched h).1 using 2
  rw [t]
  refine sum_subset (subset_univ _) ?_
  intro x m n
  obtain ⟨i,_,rfl⟩ := mem_image.mp (Classical.byContradiction fun d ↦ n (mem_sdiff.mpr ⟨m,d⟩))
  simp [w,zero]

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
