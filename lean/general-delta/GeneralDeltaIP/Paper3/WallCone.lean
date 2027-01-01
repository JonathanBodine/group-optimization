import GeneralDeltaIP.Paper3.WallSmall

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations WallGraph Subdivision Grid GroupOptimization.GeneralDeltaIP.Wall Tracks
open scoped Classical

/-! ## Passing from binary width to vertex branch-width

Adjoin one spoke per vertex. A loop is replaced by an additional spoke.
Restrict a layout to the old labels. On every cut, the cosets of the
elementary vertex gradients modulo the supported section distinguish a
boundary vertex from all but the ends of two fixed incident edges.
-/

namespace Cone

open Finset Module

variable {E V : Type} (a b : E → V)

def left : E ⊕ V → Option V := Sum.elim (some ∘ a) some

def right : E ⊕ V → Option V :=
  Sum.elim (fun e ↦ if a e = b e then none else some (b e)) (fun _ ↦ none)

def unit (v : V) : Bits (Option V) := fun x ↦ if x = some v then 1 else 0

abbrev read := Clique.cuts (left a) (right a b)

theorem pin (x v : V) (e : E) (hit : a e = v ∨ b e = v) (away : x ≠ a e) (away' : x ≠ b e)
    (q : Bits (Option V)) (flat : ∀ w, w ≠ v → w ≠ x → q (some w) + q none = 0) :
    read a b (unit v) (.inl e) - read a b (unit x) (.inl e) = 1 ∧
    read a b q (.inl e) = q (some v) + q none := by
  change unit v (some (a e)) + unit v (if a e = b e then none else some (b e)) -
    (unit x (some (a e)) + unit x (if a e = b e then none else some (b e))) = 1 ∧
    q (some (a e)) + q (if a e = b e then none else some (b e)) = _
  by_cases eq : a e = b e
  · have av : a e = v := hit.elim id (eq.trans ·)
    subst v
    simp [eq,unit,Ne.symm away']
  rw [ite_eq_right eq]
  rcases hit with rfl | rfl
  · have same : q (some (b e)) = q none := by
      have h := flat (b e) (Ne.symm eq) (Ne.symm away')
      calc
        _ = q (some (b e)) + q none + q none := by rw [add_assoc, CharTwo.add_self_eq_zero,add_zero]
        _ = _ := by rw [h,zero_add]
    simp [unit,Ne.symm eq,Ne.symm away,Ne.symm away',same]
  have same : q (some (a e)) = q none := by
    have h := flat (a e) eq (Ne.symm away)
    calc
      _ = q (some (a e)) + q none + q none := by rw [add_assoc, CharTwo.add_self_eq_zero,add_zero]
      _ = _ := by rw [h,zero_add]
  simp [unit,eq,Ne.symm away,Ne.symm away',same,add_comm]

variable [Fintype E] [Fintype V]

abbrev space := graph (left a) (right a b)
abbrev signal (S : Set (E ⊕ V)) := (project (space a b) S).map (sectionSpace (space a b) S).mkQ

def code (S : Set (E ⊕ V)) (v : V) : signal a b S :=
  ⟨_,_,mem_project.mpr ⟨_,⟨unit v,rfl⟩,rfl⟩,rfl⟩

theorem small (S : Set (E ⊕ V)) (w : ℕ) (cut : cutOrder (space a b) S ≤ w) :
    Fintype.card (signal a b S) ≤ 2^w := by
  let U := space a b
  let P := sectionSpace U S
  have d := distance_map_le P (project U S) P.mkQ
  have zero : P.map P.mkQ = ⊥ := by
    apply bot_unique
    rintro _ ⟨x,hx,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero P).mpr hx
  rw [zero,distance_of_le bot_le,finrank_bot,Nat.sub_zero,← cutOrder_eq_distance] at d
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  exact Nat.pow_le_pow_right (by decide) (d.trans cut)

omit [Fintype E] [Fintype V] in
theorem collide (S : Set (E ⊕ V)) (e f : E) (he : Sum.inl e ∈ S) (hf : Sum.inl f ∉ S)
    (v x : V) (ve : a e = v ∨ b e = v) (vf : a f = v ∨ b f = v)
    (eq : code a b S v = code a b S x) :
    x = a e ∨ x = b e ∨ x = a f ∨ x = b f := by
  by_contra! out
  let P := sectionSpace (space a b) S
  let z := fun w ↦ restrictCoords (ZMod 2) S (read a b (unit w))
  have same : P.mkQ (z v) = P.mkQ (z x) := congrArg Subtype.val eq
  have mem : z v - z x ∈ P := (Submodule.Quotient.mk_eq_zero P).mp
    (show P.mkQ (z v - z x) = 0 by rw [map_sub,same,sub_self])
  obtain ⟨_,⟨q,rfl⟩,outside,inside⟩ := mem_sectionSpace.mp mem
  have on (i) (hi : i ∈ S) : read a b q i = read a b (unit v) i - read a b (unit x) i :=
    congrFun inside ⟨i,hi⟩
  have off (i) (hi : i ∉ S) : read a b q i = 0 := congrFun outside ⟨i,hi⟩
  have flat (w) (hv : w ≠ v) (hx : w ≠ x) : q (some w) + q none = 0 := by
    by_cases h : Sum.inr w ∈ S
    · have eq := on _ h
      change q (some w) + q none = unit v (some w) + unit v none - (unit x (some w) + unit x none) at eq
      simpa [unit,hv,hx] using eq
    exact off _ h
  obtain ⟨one,first⟩ := pin a b x v e ve out.1 out.2.1 q flat
  obtain ⟨_,last⟩ := pin a b x v f vf out.2.2.1 out.2.2.2 q flat
  exact one_ne_zero (one.symm.trans ((on _ he).symm.trans
    (first.trans (last.symm.trans (off _ hf)))))

theorem vertexOrder (S : Set (E ⊕ V)) (w : ℕ) (cut : cutOrder (space a b) S ≤ w) :
    (separator a b (Sum.inl ⁻¹' S)).ncard ≤ 2^w*4 := by
  let B := separator a b (Sum.inl ⁻¹' S)
  by_contra! big
  have count : (univ : Finset (signal a b S)).card * 4 < B.toFinset.card := by
    rw [card_univ,Set.toFinset_card,← Nat.card_eq_fintype_card (α := ↥B),Nat.card_coe_set_eq]
    exact (Nat.mul_le_mul_right _ (small a b S w cut)).trans_lt big
  obtain ⟨u,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := code a b S) (fun _ _ ↦ mem_univ _) count
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 <
    (B.toFinset.filter fun x ↦ code a b S x = u).card)
  obtain ⟨vb,eq⟩ := mem_filter.mp hv
  have ends (A : Set E) (h : v ∈ vertices a b A) : ∃ e ∈ A, a e = v ∨ b e = v := by
    rcases h with ⟨e,he,h⟩|⟨e,he,h⟩
    · exact ⟨e,he,.inl h⟩
    exact ⟨e,he,.inr h⟩
  obtain ⟨e,he,ve⟩ := ends _ (Set.mem_toFinset.mp vb).1
  obtain ⟨f,hf,vf⟩ := ends _ (Set.mem_toFinset.mp vb).2
  have sub : (B.toFinset.filter fun x ↦ code a b S x = u) ⊆ {a e,b e,a f,b f} := by
    intro x hx
    simpa only [mem_insert,mem_singleton] using
      collide a b S e f he hf v x ve vf (eq.trans (mem_filter.mp hx).2.symm)
  have four : ({a e,b e,a f,b f} : Finset V).card ≤ 4 := by
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
  exact (not_le.mpr many) ((card_le_card sub).trans four)

theorem layout {S : Set (E ⊕ V)} {w : ℕ} (tree : Binary.Layout (space a b) w S) :
    VertexLayout a b (2^w*4) (Sum.inl ⁻¹' S) := by
  induction tree with
  | @leaf S small cut =>
    refine .leaf ?_ (vertexOrder a b S w cut)
    rw [← Nat.card_coe_set_eq]
    exact (Nat.card_le_card_of_injective
      (fun e : ↥(Sum.inl ⁻¹' S) ↦ (⟨Sum.inl e.val,e.property⟩ : S))
      (fun _ _ eq ↦ Subtype.ext (Sum.inl.inj (congrArg Subtype.val eq)))).trans small
  | fork sep _ _ cut l r =>
    exact .fork (sep.preimage _) l r (vertexOrder a b _ _ cut)

end Cone

end GroupOptimization.GeneralDeltaIP.Paper.S3
