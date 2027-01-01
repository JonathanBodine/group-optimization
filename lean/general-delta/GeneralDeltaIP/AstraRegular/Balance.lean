import GeneralDeltaChallenges.AstraRegularBalance
import GeneralDeltaIP.Paper3.KpBalance
noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

variable {j l n s : ℕ} {A R V₀ V₁ : Space E} {Q P : Set E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin j)}
    {e : Edge n → E}

open Replication Paper.S3 Paper.S3.Kp Signed

/- A common additive shift on the edges of a clique vanishes on pinning a
triangle. Arbitrary potentials on the remaining vertices still extend. -/
omit [Fintype E] in
theorem exact_triangle {q : Edge (s+3) → E} (spec : Specified U q P) (le : U ≤ V₀)
    (constant : ∀ x ∈ center V₀ P, ∃ p c, ∀ i, x (q i) = difference (s+3) p i + c) :
    ∃ D ⊆ Set.range q, D.ncard = 3 ∧
    Specified V₀ (q ∘ onEdges (Fin.castAddOrderEmb 3 (n := s))) (P ∪ D) := by
  let a := Fin.castAddOrderEmb 3 (n := s)
  let b := Fin.natAddOrderEmb s (m := 3)
  let J := P ∪ Set.range (q ∘ onEdges b)
  refine ⟨_,Set.range_comp_subset_range (onEdges b) q,?_,specified_of ?_ ?_⟩
  · have inj := (spec.thin b).1
    rw [Set.ncard_range_of_injective inj]
    exact (show Nat.card (Edge 3) = 3 by rw [Nat.card_eq_fintype_card]; decide)
  · intro x hx
    have val := ((mem_center_iff ..).mp hx).2
    obtain ⟨p,c,eq⟩ := constant x ((mem_center_iff ..).mpr ⟨hx.1,fun i hi ↦ val i (.inl hi)⟩)
    have zero (i j : Fin 3) (lt : i < j) : p (b i) - p (b j) + c = 0 := by
      let e := onEdges b ⟨(i,j),lt⟩
      exact (eq e).symm.trans (val _ (.inr ⟨⟨(i,j),lt⟩,rfl⟩))
    have vanish : c = 0 := by
      linear_combination zero 0 1 (by decide) + zero 1 2 (by decide) - zero 0 2 (by decide)
    refine ⟨p ∘ a,fun i ↦ ?_⟩
    rw [Function.comp_apply,eq,vanish,add_zero]
    rfl
  intro p
  let u := extend a p 0
  have off (i) : u (b i) = 0 := by
    apply extend_apply'
    rintro ⟨j,eq⟩
    have h : j.val = s + i.val := congrArg Fin.val eq
    omega
  obtain ⟨x,hx,eq⟩ := lift_edges spec u
  refine ⟨x,(mem_center_iff ..).mpr ⟨le hx.1,?_⟩,fun i ↦ ?_⟩
  · rintro j (hj | ⟨i,rfl⟩)
    · exact ((mem_center_iff ..).mp hx).2 j hj
    rw [Function.comp_apply,eq]
    change u (b i.val.1) - u (b i.val.2) = 0
    rw [off,off,sub_zero]
  rw [Function.comp_apply,eq]
  change u (a i.val.1) - u (a i.val.2) = _
  unfold u
  rw [a.injective.extend_apply,a.injective.extend_apply]
  rfl


theorem exact_extension (spec : Specified U e P) (le : U ≤ V₀)
    (near : distance U V₀ ≤ j) (large : thinSize j s ≤ n) :
    ∃ (a : Fin s ↪o Fin n) (D : Set E), D ⊆ Set.range e ∧ D.ncard = 3 ∧
      Specified V₀ (e ∘ onEdges a) (P ∪ D) := by
  let Y := center U P
  let Z := center V₀ P
  have sub : Y ≤ Z := inf_le_inf le le_rfl
  have cost : distance Y Z ≤ j := (distance_inf_le ..).trans near
  obtain ⟨D,dim,sum⟩ := quotient_words (dual_antitone sub)
    (show distance (dual Z) (dual Y) ≤ j by rw [distance_dual,distance_comm]; exact cost)
  have cover : Y ⊔ D = Z := by simpa only [dual_inf,dual_dual] using congrArg dual sum
  obtain ⟨pad⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card D ≤ Fintype.card (Fin (2^j)) by
      rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card,Fintype.card_fin]
      exact Nat.pow_le_pow_right (by decide) dim)
  let color (i k : Fin n) : Bits (Fin (2^j)) :=
    if lt : i < k then extend pad (fun x : D ↦ x.val (e ⟨(i,k),lt⟩)) 0 else 0
  obtain ⟨a,c,same⟩ := Extraction.select (n := s+2) color large
  have constant (x) (hx : x ∈ center V₀ P) :
      ∃ p b, ∀ i, x ((e ∘ onEdges a) i) = difference (s+3) p i + b := by
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (cover.ge hx)
    obtain ⟨p,hp⟩ := read_edges spec y hy
    refine ⟨p ∘ a,c (pad ⟨z,hz⟩),fun i ↦ ?_⟩
    have val := congrFun (same _ _ i.property) (pad ⟨z,hz⟩)
    unfold color at val
    rw [dite_eq_left (a.strictMono i.property),pad.injective.extend_apply] at val
    rw [Function.comp_apply,Pi.add_apply,hp]
    exact congrArg (_ + ·) val
  obtain ⟨D,sub,card,h⟩ := exact_triangle (spec.thin a) le constant
  exact ⟨(Fin.castAddOrderEmb 3).trans a,D,sub.trans (Set.range_comp_subset_range _ _),card,h⟩

theorem uncut_region (k j : ℕ) :
    ∃ z : ℕ, ∀ l s : ℕ, 5 ≤ s → ∃ N : ℕ,
    ∀ {E M : Type} [Fintype E] [Fintype M] {n : ℕ}
      (U V A R : Space E) (e : Edge n → E) (P : Set E) (t : E → E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin j)),
      N ≤ n → nonregularity U ≤ k → Specified V e P →
      SplitDisplay V (Set.range e) l t A R f g → U ⊔ R = V → distance U V ≤ j →
      ∃ (Y : Set M) (B : Set (M ⊕ E)) (a : Fin s ↪o Fin n) (p : M → M) (v : Fin s → M)
        (Γ : Space (Fin j)) (d : Reading M j),
        Y.ncard ≤ z ∧ Region A P t f (e ∘ onEdges a) p v Y B ∧
        TwoConnected (stars (boundary A t f)) B ∧ finrank (ZMod 2) Γ ≤ cliqueBound k ∧
        ∀ i, ∀ u ∈ publicPart B, ∀ w ∈ publicPart B, u ≠ w → ∀ x,
          Pair.Elementary (privateSpace A t i) x → f x = pair u w → g x + d (f x) ∈ Γ := by
  obtain ⟨z,pick⟩ := Kp.Gain.chooseRegion j (modelSize j)
  refine ⟨z,?_⟩
  intro l s hs
  obtain ⟨m,hm,run⟩ := pick s hs
  obtain ⟨N,thin⟩ := markedSurvival m l j
  refine ⟨N,?_⟩
  intro E M _ _ n U V A R e P t f g large flag spec disp join near
  obtain ⟨a,visible,distinct⟩ := thin n large V R e P t spec disp.le disp.dist disp.marked
  obtain ⟨p,r,model⟩ := pinModel A R P t f m _ (hs.trans hm) disp.visible disp.cells visible distinct
  let _ : Nonempty E := ⟨e (onEdges a ⟨(⟨0,by omega⟩,⟨1,by omega⟩),by simp⟩)⟩
  let T := boundary A t f
  choose D c using fun Γ : Space (Fin j) ↦ Γ.exists_isCompl
  let proj := fun Γ ↦ (D Γ).projection Γ (c Γ).symm
  have ker : ∀ Γ, LinearMap.ker (proj Γ) = Γ := fun Γ ↦ Submodule.ker_projection (c Γ).symm
  choose V' le displays cost using fun Γ ↦ project_display disp (proj Γ)
  choose σ F sys using fun Γ ↦ scalarSystems (V' Γ) A R _ t f _ (displays Γ)
  obtain ⟨good,supply,release⟩ := first_supply disp proj ker σ F sys
  obtain ⟨L,full,align⟩ := classBranches A P t f _ p r model disp.boundary_small
  have dv := disp.extra.trans (congrArg (· ⊓ LinearMap.ker g) disp.visible)
  obtain ⟨Γ,Y,B,b,rank,_,size,sub,cl,bal,safe,cut⟩ := run (cliqueBound k)
    T Set.univ good proj _ L disp.boundary_small (fun _ ↦ Set.subset_univ _) supply full
    (exclude flag disp.boundary_small dv disp.visible join near release)
  have away (i : Fin s) (x : M) (eq : p x = p (r (b i))) : x ∉ Y :=
    fun hit ↦ safe i ((align _ _).mpr eq) ⟨x,hit,rfl⟩
  have ordinary (i : Fin s) (x : M) :
      Sum.inl x ∈ L (b i) ∩ B ↔ x ∈ publicPart B ∧ p x = p (r (b i)) :=
    and_comm.trans (and_congr_right fun _ ↦ align _ _)
  obtain ⟨v,reg⟩ := region_of_model (model.reselect b (r ∘ b) (fun _ ↦ rfl))
    disp.boundary_small hs sub cl away cut (fun _ ↦ Set.inter_subset_right) ordinary
  obtain ⟨d,split,clear⟩ := clearRegion _ A R _ t f _ Y B (σ Γ) (F Γ)
    (displays Γ) sub cl (sys Γ) bal
  obtain ⟨B',sub',v',reg',rob⟩ := core_region disp reg hs
  refine ⟨Y,B',b.trans a,p,v',Γ,d,size,reg',⟨rob.linked,rob.remove⟩,rank,?_⟩
  intro i u hu w hw ne x elem eq
  have h := clear.through i u (sub' hu) w (sub' hw) ne x elem eq
  change proj Γ (g x) + d (f x) = 0 at h
  apply (show LinearMap.ker (proj Γ) ≤ Γ from (ker Γ).le)
  rw [eq_neg_of_add_eq_zero_right h,LinearMap.mem_ker,map_add,map_neg]
  have idemp : proj Γ (proj Γ (g x)) = proj Γ (g x) :=
    Submodule.projection_apply_left (c Γ).symm
      ⟨_,Submodule.projection_apply_mem (c Γ).symm (g x)⟩
  exact (congrArg (fun y ↦ proj Γ (g x) + -y) idemp).trans (add_neg_cancel _)

theorem gainBalance : GainBalance := by
  intro k j
  obtain ⟨z,select⟩ := uncut_region k j
  refine ⟨z,?_⟩
  intro l s hs
  obtain ⟨N,first⟩ := select l s hs
  refine ⟨thinSize j N,?_⟩
  intro E M C _ _ _ n U A R e P tag f large flag spec cells visible near mark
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
  obtain ⟨ι,D,sub,card,kept⟩ := exact_extension spec (show U ≤ V from le_sup_left) dist large
  obtain ⟨g,extra⟩ := gainSplit V R j le_sup_right dist'
  obtain ⟨t,refineTag,parts,comp⟩ := refineComponents A tag f cells
  have disp : SplitDisplay V (Set.range e) l t A R f g := by
    refine ⟨le_sup_right,dist',visible,extra,parts,comp,?_⟩
    intro i
    by_cases occupied : i ∈ Set.range t
    · obtain ⟨x,rfl⟩ := occupied
      have bound := mark (tag x)
      rw [Nat.card_coe_set_eq] at bound ⊢
      exact (Set.ncard_le_ncard (show Set.range e ∩ t ⁻¹' {t x} ⊆ Set.range e ∩ tag ⁻¹' {tag x} from
        fun y hy ↦ ⟨hy.1,refineTag y x hy.2⟩)).trans bound
    have empty : Set.range e ∩ t ⁻¹' {i} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ occupied ⟨x,hx.2⟩
    rw [Nat.card_coe_set_eq,empty,Set.ncard_empty]
    exact Nat.zero_le _
  have tags : Pair.Marked t (Set.range (e ∘ onEdges ι)) l := by
    intro i
    have bound := disp.marked i
    rw [Nat.card_coe_set_eq] at bound ⊢
    exact (Set.ncard_le_ncard (Set.inter_subset_inter_left _ (Set.range_comp_subset_range _ _))).trans bound
  obtain ⟨Y,B,b,p,v,Γ,d,answer⟩ :=
    first U V A R _ _ t f g le_rfl flag kept {disp with marked := tags} rfl dist
  refine ⟨t,g,D,_,Y,B,b.trans ι,p,v,Γ,d,refineTag,disp,dist,sub,card,rfl,?_,answer⟩
  intro x hx
  have key : x ∈ Set.range (e ∘ onEdges ι) :=
    Set.range_comp_subset_range (onEdges b) (e ∘ onEdges ι) hx
  exact ⟨Set.range_comp_subset_range _ _ key,fun hit ↦ Set.disjoint_left.mp kept.2.1 key (.inr hit)⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular
