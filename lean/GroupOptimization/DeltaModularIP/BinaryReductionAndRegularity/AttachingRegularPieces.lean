import Challenges.DeltaModularIP.Shared.Matroids
import Challenges.DeltaModularIP.Shared.ReadoutBounds
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.CoordinateMinors

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Matrix Function GroupSFM.Machine
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned
open BinaryReduction

variable {E : Type} [Fintype E]

open Shared

section Attach

open Binary

variable {I : Type} [Fintype I] {X Y : Type} [Fintype X] [Fintype Y]

private theorem attachingRegularPieces_aux_even (x : X → ZMod 2) :
    x ∈ evenSpace X ↔ ∑ i, x i = 0 := by
  simp [evenSpace, LinearMap.mem_ker, LinearMap.sum_apply]

private theorem attachingRegularPieces_aux_dim (h : Fintype.card X ≤ 3) :
    finrank (ZMod 2) (evenSpace X) ≤ 2 := by
  by_cases small : Fintype.card X ≤ 2
  · exact (evenSpace X).finrank_le.trans (by rw [finrank_pi]; exact small)
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  have lt : evenSpace X < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun e ↦ ?_
    have mem : Pi.single a (1 : ZMod 2) ∈ evenSpace X := e.symm ▸ Submodule.mem_top
    simp [attachingRegularPieces_aux_even, Pi.single_apply] at mem
  have dim := Submodule.finrank_lt_finrank_of_lt lt
  rw [finrank_top, finrank_pi] at dim
  omega

/-- Traces on either side may have smaller rank than the even plane. -/
private theorem attachingRegularPieces_aux_match (U : BinarySpace X) (W : BinarySpace Y)
    (a : I → X) (b : I → Y) (small : Fintype.card I ≤ 3)
    (u : Binary.Regular U) (w : Binary.Regular W)
    (ha : ∀ x ∈ U, ∑ i, x (a i) = 0) (hb : ∀ y ∈ W, ∑ i, y (b i) = 0) :
    Binary.Regular (matching U W a b) := by
  have indexed {n : ℕ} (h : Fintype.card I = n) : Nonempty (Fin n ≃ I) :=
    ⟨(Fintype.equivFinOfCardEq h).symm⟩
  have relation {n : ℕ} (e : Fin n ≃ I) (x : X ⊕ Y → ZMod 2)
      (hx : x ∈ Binary.directSum U W) :
      (∑ i, x (.inl (a (e i)))) = 0 ∧ (∑ i, x (.inr (b (e i)))) = 0 :=
    ⟨(e.sum_comp _).trans (ha _ hx.1), (e.sum_comp _).trans (hb _ hx.2)⟩
  by_cases few : Fintype.card I ≤ 1
  · have eq : matching U W a b = Binary.directSum U W := by
      ext x
      rw [mem_matching, and_iff_left_iff_imp]
      intro hx i
      have : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp few
      let _ : Unique I := ⟨⟨i⟩, fun _ ↦ Subsingleton.elim _ _⟩
      have h₁ := ha _ (mem_directSum.mp hx).1
      have h₂ := hb _ (mem_directSum.mp hx).2
      rw [Fintype.sum_unique] at h₁ h₂
      exact h₁.trans h₂.symm
    rw [eq]
    exact u.directSum w
  by_cases two : Fintype.card I = 2
  · obtain ⟨e⟩ := indexed two
    have eq : matching U W a b = matching U W (fun _ : Unit ↦ a (e 0)) (fun _ ↦ b (e 0)) := by
      ext x
      rw [mem_matching, mem_matching]
      refine ⟨fun h ↦ ⟨h.1, fun _ ↦ h.2 _⟩, fun h ↦ ⟨h.1, fun j ↦ ?_⟩⟩
      obtain ⟨l, r⟩ := relation e x h.1
      rw [Fin.sum_univ_two] at l r
      obtain ⟨i, rfl⟩ := e.surjective j
      fin_cases i
      · exact h.2 ()
      · exact add_left_cancel ((congrArg (· + x (.inl (a (e 1)))) (h.2 ()).symm).trans
          (l.trans r.symm))
    rw [eq]
    exact u.matching_edge w _ _
  obtain ⟨e⟩ := indexed (show Fintype.card I = 3 by omega)
  let c := a ∘ e
  let d := b ∘ e
  have eq : matching U W a b = matching U W (c ∘ Fin.castSucc) (d ∘ Fin.castSucc) := by
    ext x
    rw [mem_matching, mem_matching]
    refine ⟨fun h ↦ ⟨h.1, fun i ↦ h.2 (e i.castSucc)⟩, fun h ↦ ⟨h.1, fun j ↦ ?_⟩⟩
    obtain ⟨l, r⟩ := relation e x h.1
    rw [Fin.sum_univ_three] at l r
    obtain ⟨i, rfl⟩ := e.surjective j
    fin_cases i
    · exact h.2 0
    · exact h.2 1
    · have h₀ : x (.inl (a (e 0))) = x (.inr (b (e 0))) := h.2 0
      have h₁ : x (.inl (a (e 1))) = x (.inr (b (e 1))) := h.2 1
      rw [h₀, h₁] at l
      exact add_left_cancel (l.trans r.symm)
  rw [eq]
  have third {Z : Type} (m : I → Z) (x : Z → ZMod 2) (h : ∑ i, x (m i) = 0) :
      x ((m ∘ e) 2) = x ((m ∘ e) 0) + x ((m ∘ e) 1) := by
    rw [← e.sum_comp (fun i ↦ x (m i)), Fin.sum_univ_three] at h
    exact (by decide : ∀ a b c : ZMod 2, a + b + c = 0 → c = a + b) _ _ _ h
  obtain ⟨_, A, hA, rfl⟩ := u
  obtain ⟨_, B, hB, rfl⟩ := w
  obtain ⟨_, ca⟩ := Glue.compatible_of_relation hA (a := c) (fun x hx ↦ third a x (ha x hx))
  obtain ⟨_, cb⟩ := Glue.compatible_of_relation hB (a := d) (fun x hx ↦ third b x (hb x hx))
  exact Glue.regular_matching hA hB ca cb

private theorem attachingRegularPieces_aux_repair (V R : BinarySpace E) (S : I → Set E)
    (size : ∀ i, (S i).ncard ≤ 3) (even : ∀ i, project V (S i) ≤ evenSpace (S i))
    (reg : Binary.Regular R) :
    ∃ W : BinarySpace E, Binary.Regular W ∧ (∀ i, project W (S i) ≤ evenSpace (S i)) ∧
      deficit V W ≤ deficit V R + 2 * deficit R V ∧ deficit W V ≤ deficit R V := by
  induction hn : deficit R V using Nat.strong_induction_on generalizing R with
  | ind n ih =>
    by_cases good : ∀ i, project R (S i) ≤ evenSpace (S i)
    · exact ⟨R, reg, good, Nat.le_add_right _ _, hn.le⟩
    push Not at good
    obtain ⟨i, bad⟩ := good
    let f := restrictCoords (ZMod 2) (S i)
    let P := R ⊓ LinearMap.ker f
    have rp : Binary.Regular P := by
      have hp := reg.pin (S i).toFinset
      rw [Binary.pin, Set.coe_toFinset] at hp
      exact hp
    let C := (evenSpace (S i)).comap f
    have pc : P ≤ C := by
      intro x hx
      change f x ∈ evenSpace (S i)
      rw [LinearMap.mem_ker.mp hx.2]
      exact Submodule.zero_mem _
    have vc : V ≤ C := Submodule.map_le_iff_le_comap.mp (even i)
    have lt := (deficit_lt_of_constraint (show P ≤ R from inf_le_left) pc vc
      (fun h ↦ bad (Submodule.map_le_iff_le_comap.mpr h))).trans_eq hn
    have cost : deficit V P ≤ deficit V R + 2 := by
      have dim := finrank_map_add_finrank_inf_ker (V ⊓ R) f
      have bound : finrank (ZMod 2) ((V ⊓ R).map f) ≤ 2 :=
        (Submodule.finrank_mono ((project_mono inf_le_left _).trans (even i))).trans
          (attachingRegularPieces_aux_dim (by
            rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
            exact size i))
      unfold deficit P
      rw [← inf_assoc]
      omega
    obtain ⟨W, rw', even', first, second⟩ := ih _ lt P rp rfl
    exact ⟨W, rw', even', by omega, by omega⟩

private theorem attachingRegularPieces_aux_regular (V : BinarySpace E)
    (S : I → Set E) (B : I → Type) [∀ i, Fintype (B i)]
    (P : ∀ i, BinarySpace (↥(S i) ⊕ B i)) (size : ∀ i, (S i).ncard ≤ 3)
    (even : ∀ i, project V (S i) ≤ evenSpace (S i)) (reg : Binary.Regular V)
    (regular : ∀ i, Binary.Regular (P i))
    (trace : ∀ i, (P i).map (read (ZMod 2) Sum.inl) ≤ evenSpace (S i)) :
    Binary.Regular (attached V S B P) := by
  let Z := E ⊕ (Σ i, B i)
  let loc (i : I) : ↥(S i) ⊕ B i → Z := Sum.map Subtype.val (Sigma.mk i)
  let U (J : Finset I) : BinarySpace Z :=
    V.comap (read (ZMod 2) Sum.inl) ⊓ ⨅ i ∈ J, (P i).comap (read (ZMod 2) (loc i))
  have mem (J : Finset I) (x : Z → ZMod 2) :
      x ∈ U J ↔ x ∘ Sum.inl ∈ V ∧ ∀ i ∈ J, x ∘ loc i ∈ P i := by
    simp only [U, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap]
    rfl
  have step (J : Finset I) : Binary.Regular (U J) := by
    induction J using Finset.induction_on with
    | empty =>
      have eq : U ∅ = Binary.directSum V (⊤ : BinarySpace (Σ i, B i)) := by
        ext x
        rw [mem, Binary.mem_directSum]
        simp
      have top : Binary.Regular (⊤ : BinarySpace (Σ i, B i)) := by
        rw [← show Binary.dual (⊥ : BinarySpace (Σ i, B i)) = ⊤ by ext; simp [mem_dual]]
        exact regular_bot.dual
      rw [eq]
      exact reg.directSum top
    | @insert i J hi ih =>
      let a : ↥(S i) → Z := fun e ↦ .inl e.val
      let W := matching (U J) (P i) a Sum.inl
      have good : Binary.Regular W := by
        refine attachingRegularPieces_aux_match _ _ _ _ ?_ ih (regular i) ?_ ?_
        · rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
          exact size i
        · intro x hx
          exact (attachingRegularPieces_aux_even _).mp (even i
            ⟨_, ((mem J _).mp hx).1, rfl⟩)
        · intro y hy
          exact (attachingRegularPieces_aux_even _).mp (trace i ⟨y, hy, rfl⟩)
      let f : Z → Z ⊕ (↥(S i) ⊕ B i) := Sum.elim (fun e ↦ .inl (.inl e))
        (fun t ↦ if h : t.1 = i then .inr (.inr (h ▸ t.2)) else .inl (.inr t))
      have old (j : I) (ne : j ≠ i) (t : ↥(S j) ⊕ B j) :
          f (loc j t) = .inl (loc j t) := by
        cases t with
        | inl => rfl
        | inr => simp [loc, f, ne]
      have new (v : Z ⊕ (↥(S i) ⊕ B i) → ZMod 2) (hv : v ∈ W) :
          v ∘ f ∘ loc i = v ∘ Sum.inr := by
        funext t
        cases t with
        | inl e => exact (mem_matching.mp hv).2 e
        | inr b => simp [loc, f]
      have eq : U (insert i J) = Replication.copies W f := by
        ext x
        rw [mem]
        constructor
        · rintro ⟨hx, pieces⟩
          let v := Sum.elim x (x ∘ loc i)
          have hJ : x ∈ U J := (mem _ _).mpr
            ⟨hx, fun j hj ↦ pieces j (Finset.mem_insert_of_mem hj)⟩
          have hv : v ∈ W := mem_matching.mpr
            ⟨mem_directSum.mpr ⟨hJ, pieces i (Finset.mem_insert_self _ _)⟩, fun _ ↦ rfl⟩
          refine ⟨v, hv, funext fun t ↦ ?_⟩
          rcases t with e | ⟨j, b⟩
          · rfl
          by_cases ne : j = i
          · subst j
            exact congrFun (new v hv) (.inr b)
          · exact congrArg v (old j ne (.inr b))
        · rintro ⟨v, hv, rfl⟩
          obtain ⟨hj, hp⟩ := mem_directSum.mp (mem_matching.mp hv).1
          obtain ⟨center, rest⟩ := (mem J _).mp hj
          refine ⟨center, fun j hj ↦ ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | jmem
          · exact (new v hv).symm ▸ hp
          · have ne : j ≠ i := fun e ↦ hi (e ▸ jmem)
            have eqj : (v ∘ f) ∘ loc j = (v ∘ Sum.inl) ∘ loc j :=
              funext fun t ↦ congrArg v (old j ne t)
            exact eqj.symm ▸ rest j jmem
      rw [eq]
      exact Replication.regular _ good
  have eq : attached V S B P = U Finset.univ := by
    ext x
    rw [mem]
    simp only [attached, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap,
      Finset.mem_univ, forall_true_left]
    rfl
  rw [eq]
  exact step _

private theorem attachingRegularPieces_aux_bound (V : BinarySpace E)
    (S : I → Set E) (B : I → Type) [∀ i, Fintype (B i)]
    (P : ∀ i, BinarySpace (↥(S i) ⊕ B i)) (size : ∀ i, (S i).ncard ≤ 3)
    (even : ∀ i, project V (S i) ≤ evenSpace (S i)) (regular : ∀ i, Binary.Regular (P i))
    (trace : ∀ i, (P i).map (read (ZMod 2) Sum.inl) ≤ evenSpace (S i)) :
    dreg (attached V S B P) ≤ 3 * dreg V := by
  obtain ⟨R, reg, cost⟩ := exists_closest V
  obtain ⟨W, good, parity, a, b⟩ := attachingRegularPieces_aux_repair V R S size even reg
  have comparison := attachingRegularPieces_aux_regular W S B P size parity good regular trace
  refine (comparison.bound _).trans ?_
  unfold attached
  apply (distance_inf_le _ _ _).trans
  let f := read (ZMod 2) (Sum.inl : E → E ⊕ (Σ i, B i))
  have all (X : BinarySpace E) : X ≤ LinearMap.range f :=
    fun x _ ↦ ⟨Sum.elim x 0, rfl⟩
  rw [distance_eq_max_deficit, deficit_comap_of_le_range f (all V) (all W),
    deficit_comap_of_le_range f (all W) (all V), dreg_eq, ← cost,
    distance_eq_max_deficit]
  omega

end Attach

/-- Lemma 6.2 (Attaching regular pieces). Along possibly overlapping interfaces of
size at most three the center has even traces and each regular piece has every even
trace. The attachment has distance between the original distance and three times it. -/
theorem attachingRegularPieces {I : Type} [Fintype I] (V : BinarySpace E)
    (S : I → Set E) (B : I → Type) [∀ i, Fintype (B i)]
    (V' : ∀ i, BinarySpace (↥(S i) ⊕ B i)) (size : ∀ i, (S i).ncard ≤ 3)
    (even : ∀ i, proj V (S i) ≤ evenSpace (S i)) (regular : ∀ i, Regular (V' i))
    (full : ∀ i, (V' i).map (read (ZMod 2) Sum.inl) = evenSpace (S i)) :
    dreg V ≤ dreg (attached V S B V') ∧ dreg (attached V S B V') ≤ 3 * dreg V := by
  refine ⟨?_, attachingRegularPieces_aux_bound V S B V' size even regular
    (fun i ↦ (full i).le)⟩
  have eq : Replication.copies (attached V S B V') Sum.inl = V := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz.1
    · intro hx
      have lift (i : I) : ∃ y ∈ V' i,
          read (ZMod 2) Sum.inl y = read (ZMod 2) (Subtype.val : S i → E) x := by
        apply Submodule.mem_map.mp
        rw [full]
        exact even i ⟨x, hx, rfl⟩
      choose y hy he using lift
      let z := Sum.elim x (fun b : Σ i, B i ↦ y b.1 (.inr b.2))
      refine ⟨z, ⟨hx, (Submodule.mem_iInf _).mpr fun i ↦ ?_⟩, rfl⟩
      have e : read (ZMod 2) (Sum.map Subtype.val (Sigma.mk i)) z = y i := by
        funext j
        cases j with
        | inl a => exact congrFun (he i).symm a
        | inr => rfl
      exact Submodule.mem_comap.mpr (e.symm ▸ hy i)
  have lower := Replication.regularDistance_copies_le Sum.inl (attached V S B V')
  rw [eq] at lower
  exact lower

end GroupOptimization.DeltaModularIP
end
