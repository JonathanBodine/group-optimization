import GeneralDeltaIP.Paper3.KpSecond

/-! # Two-stage gain balancing with a uniform edit budget -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

variable {j l n s : ℕ} {A R V₀ V₁ : Space E} {Q P : Set E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin j)}
    {e : Edge n → E}


/-- Refine a particular triangle display without changing its row space. -/
theorem refine_display {tag : E → C} (le : R ≤ V₀) (near : distance V₀ R ≤ j)
    (tri : TriangleDisplay R tag) (mark : Pair.Marked tag Q l) :
    ∃ (M : Type) (_ : Fintype M) (t : E → E) (A : Space E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin j)),
      SplitDisplay V₀ Q l t A R f g := by
  obtain ⟨M,im,A,f,cells,visible⟩ := tri
  obtain ⟨g,extra⟩ := gainSplit V₀ R j le near
  obtain ⟨t,refineTag,parts,comp⟩ := refineComponents A tag f cells
  refine ⟨M,im,t,A,f,g,le,near,visible,extra,parts,comp,?_⟩
  intro i
  by_cases occupied : i ∈ Set.range t
  · obtain ⟨x,rfl⟩ := occupied
    have bound := mark (tag x)
    rw [Nat.card_coe_set_eq] at bound ⊢
    exact (Set.ncard_le_ncard (show Q ∩ t ⁻¹' {t x} ⊆ Q ∩ tag ⁻¹' {tag x} from
      fun y hy ↦ ⟨hy.1,refineTag y x hy.2⟩)).trans bound
  have empty : Q ∩ t ⁻¹' {i} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx ↦ occupied ⟨x,hx.2⟩
  rw [Nat.card_coe_set_eq,empty,Set.ncard_empty]
  exact Nat.zero_le _

theorem balance (k : ℕ) : Balance k := by
  intro j _
  obtain ⟨z₁,select⟩ := first_region k j
  obtain ⟨z₂,select'⟩ := second_region (firstFlag k) j
  refine ⟨z₁+z₂,?_⟩
  intro l n hn
  obtain ⟨s,hs,second⟩ := select' n hn
  obtain ⟨N,first⟩ := select l s (hn.trans hs)
  refine ⟨thinSize j N,?_⟩
  intro E _ m U q P large flag spec input
  obtain ⟨C,ic,tag,R,tri,near,mark⟩ := input
  let V := U ⊔ R
  have a := Submodule.finrank_sup_add_finrank_inf_eq U R
  have dist : distance U V ≤ j := by
    rw [distance_of_le (show U ≤ V from le_sup_left)]
    unfold V
    have := ((distance_le_iff ..).mp near).2
    omega
  have dist' : distance V R ≤ j := by
    rw [distance_comm,distance_of_le (show R ≤ V from le_sup_right)]
    unfold V
    have := ((distance_le_iff ..).mp near).1
    omega
  obtain ⟨ι,J,kept⟩ := thin_extension spec (show U ≤ V from le_sup_left) dist large
  have tags : Pair.Marked tag (Set.range (q ∘ onEdges ι)) l := by
    intro i
    have bound := mark i
    rw [Nat.card_coe_set_eq] at bound ⊢
    exact (Set.ncard_le_ncard (Set.inter_subset_inter_left _ (Set.range_comp_subset_range _ _))).trans bound
  obtain ⟨M,im,t,A,f,g,disp⟩ := refine_display (show R ≤ V from le_sup_right) dist' tri tags
  obtain ⟨U₁,V₁,g₁,Y,B,b,p,r,small,price,join,close,reg,shown,clear⟩ :=
    first U V A R _ J t f g le_rfl flag kept disp rfl dist
  let _ : Nonempty M := ⟨r ⟨0,by omega⟩⟩
  let _ : Nonempty E := ⟨q (onEdges (b.trans ι) ⟨(⟨0,by omega⟩,⟨1,by omega⟩),by simp⟩)⟩
  obtain ⟨U₂,V₂,g₂,Z,B',c,r',tiny,cost,join',close',reg',shown',clear',through⟩ :=
    second U₁ V₁ A R _ J t f g₁ _ p r Y B (nearby_flag flag price) shown reg clear join close
  obtain ⟨X,t',D,v,L,model⟩ := ready shown' reg' hn clear' through
  have le : U₂ ≤ V₂ := join' ▸ le_sup_left
  obtain ⟨H,dim,same⟩ := quotient_words le close'
  refine ⟨M,im,V₂,H,X,t',f,g₂,D,Y ∪ Z,J,(c.trans b).trans ι,p,v,L,
    (Set.ncard_union_le ..).trans (Nat.add_le_add small tiny),model,dim,?_⟩
  rw [same]
  exact (distance_triangle ..).trans (Nat.add_le_add price cost)

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
