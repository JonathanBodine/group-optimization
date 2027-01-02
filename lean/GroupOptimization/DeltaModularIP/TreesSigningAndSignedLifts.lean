import Challenges.DeltaModularIP.Shared.Ports
import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.SidesOfSumTree
import GroupOptimization.DeltaModularIP.Shared.PartialDevice.Append
import GroupOptimization.DeltaModularIP.Shared.PortChart.PortNormalize
import GroupOptimization.DeltaModularIP.Shared.SignTable.SignStages

/-!
# Trees, signing and signed lifts (Appendix E)

In E.1 the coordinates of a side are a disjoint sum, with the physical elements on
the left and the ports on the right. Both copies of the separator have the same labels.
For Claim E.A the two sides form a two-bag tree, so Corollary 6.5 computes
the connectivity. For Claim E.B we put the parity checks of the two sides on
the same ports. A binary kernel computation followed by deletion of the ports
gives a presentation of the join. Regularity of the matching allows the
signing algorithm to return a full-row-rank TU presentation.

In E.2 we use the forward terminal test to show that the private circuits
inside a stacked circuit are disjoint pieces. Each diagonal level set then
selects entire pieces. Cut stability for the two terminal readings upgrades
this to preservation of the stacked kernel.

In E.3 the forest edges are oriented from child to parent.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine Shared
open scoped Classical
open ApproxApp

/-- Equation (E.1), side properties in the proof of Lemma 10.5. For either side
of a tree edge, assume the projection and section of its binary kernel from
Corollary 6.5(2). The row space projects onto the allowed port values, and a word
vanishing on the physical elements also vanishes on the ports. -/
theorem sideProperties {X S : Type} [Fintype X] [Fintype S] (_hS : Separator S)
    (V : BinarySpace (X ⊕ S)) (hproj : portReadings (dual V) = ⊤)
    (hsect : ∀ z, Sum.elim (0 : X → ZMod 2) z ∈ dual V ↔ z ∈ dual (allowed S)) :
    SideProperties V := by
  have portDual (U : BinarySpace (X ⊕ S)) (z : S → ZMod 2) :
      z ∈ dual (portReadings U) ↔ Sum.elim (0 : X → ZMod 2) z ∈ dual U := by
    -- Apply (2.1) on the port subset, indexed by its original labels.
    let P : Set (X ⊕ S) := Set.range Sum.inr
    let e : S ≃ P := Equiv.ofInjective Sum.inr Sum.inr_injective
    have reindex : portReadings U = Replication.copies (proj U P) e := by
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨w, hw, rfl⟩
    rw [reindex, dual_eq, PartialDevice.dual_copies_equiv, proj_eq, Binary.dual_project,
      Replication.mem_copies, dual_eq]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨y, hy, hc, rfl⟩ := Binary.mem_sectionSpace.mp hv
      convert hy using 1
      funext i
      cases i with
      | inl a => exact (congrFun hc ⟨.inl a, by simp⟩).symm
      | inr => rfl
    · intro hz
      refine ⟨_, Binary.mem_sectionSpace.mpr ⟨_, hz, ?_, rfl⟩, rfl⟩
      funext i
      rcases i with ⟨a|b, hi⟩
      · rfl
      · exact False.elim (hi ⟨b, rfl⟩)
  constructor
  · have h : Binary.dual (portReadings V) = Binary.dual (allowed S) :=
      Submodule.ext fun z ↦ (portDual V z).trans (hsect z)
    simpa using congrArg Binary.dual h
  intro w hw hw0
  have hw' : Sum.elim (0 : X → ZMod 2) (w ∘ Sum.inr) = w := by
    funext i
    cases i with
    | inl x => exact (congrFun hw0 x).symm
    | inr => rfl
  have hz : w ∘ Sum.inr ∈ dual (portReadings (dual V)) := by
    rw [portDual, hw', dual_eq, dual_eq, Binary.dual_dual]
    exact hw
  rw [hproj, dual_eq, Binary.mem_dual] at hz
  exact dotProduct_eq_zero _ fun z ↦ (dotProduct_comm _ _).trans (hz z Submodule.mem_top)

section

variable {X Y S : Type} {U : BinarySpace (X ⊕ S)} {W : BinarySpace (Y ⊕ S)}

private theorem joiningRowSpaces_aux_mem (z : X ⊕ Y → ZMod 2) :
    z ∈ join U W ↔ ∃ d : S → ZMod 2,
      Sum.elim (z ∘ Sum.inl) d ∈ U ∧ Sum.elim (z ∘ Sum.inr) d ∈ W := by
  change z ∈ (Binary.matching U W Sum.inr Sum.inr).map
    (read (ZMod 2) (Sum.map Sum.inl Sum.inl)) ↔ _
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨mem,eq⟩ := Binary.mem_matching.mp hx
    obtain ⟨h₁,h₂⟩ := Binary.mem_directSum.mp mem
    refine ⟨fun i ↦ x (.inl (.inr i)), ?_, ?_⟩
    · convert h₁ using 1
      funext i
      cases i <;> rfl
    · convert h₂ using 1
      funext i
      cases i with
      | inl => rfl
      | inr j => exact eq j
  rintro ⟨d,h₁,h₂⟩
  refine ⟨Sum.elim (Sum.elim (z ∘ Sum.inl) d) (Sum.elim (z ∘ Sum.inr) d),
    Binary.mem_matching.mpr ⟨Binary.mem_directSum.mpr ⟨h₁,h₂⟩, fun _ ↦ rfl⟩,?_⟩
  funext i
  cases i <;> rfl

variable [Fintype X] [Fintype Y] [Fintype S]

/-- A functional on the pair of kernels vanishing on matched pairs factors
through their difference of port readings. -/
private theorem joiningRowSpaces_aux_factor {P : Type} [AddCommGroup P] [Module (ZMod 2) P]
    (f : P →ₗ[ZMod 2] (S → ZMod 2)) (g : P →ₗ[ZMod 2] ZMod 2)
    (h : LinearMap.ker f ≤ LinearMap.ker g) :
    ∃ d : S → ZMod 2, ∀ x, g x = f x ⬝ᵥ d := by
  let a := (f.ker.liftQ g h).comp f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨b,hb⟩ := a.exists_extend
  obtain ⟨d,rfl⟩ := (dotProductEquiv (ZMod 2) S).surjective b
  refine ⟨d,fun x ↦ ?_⟩
  rw [dotProduct_comm]
  have e := LinearMap.congr_fun hb (f.rangeRestrict x)
  change d ⬝ᵥ f x = f.ker.liftQ g h (f.quotKerEquivRange.symm ⟨f x,_⟩) at e
  rw [f.quotKerEquivRange_symm_apply_image] at e
  exact e.symm

private theorem joiningRowSpaces_aux_dual (U : BinarySpace (X ⊕ S))
    (W : BinarySpace (Y ⊕ S)) :
    Binary.dual (join U W) = join (Binary.dual U) (Binary.dual W) := by
  ext z
  rw [Binary.mem_dual, joiningRowSpaces_aux_mem]
  let l : U × W →ₗ[ZMod 2] (X ⊕ S → ZMod 2) := U.subtype.comp (LinearMap.fst ..)
  let r : U × W →ₗ[ZMod 2] (Y ⊕ S → ZMod 2) := W.subtype.comp (LinearMap.snd ..)
  let f := (read (ZMod 2) Sum.inr).comp l - (read (ZMod 2) Sum.inr).comp r
  let g := ((dotProductEquiv (ZMod 2) X (z ∘ Sum.inl)).comp
      ((read (ZMod 2) Sum.inl).comp l)) +
    ((dotProductEquiv (ZMod 2) Y (z ∘ Sum.inr)).comp ((read (ZMod 2) Sum.inl).comp r))
  constructor
  · intro hz
    have ker : f.ker ≤ g.ker := by
      rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩ h
      have eq : x ∘ Sum.inr = y ∘ Sum.inr := sub_eq_zero.mp (LinearMap.mem_ker.mp h)
      have mem : Sum.elim (x ∘ Sum.inl) (y ∘ Sum.inl) ∈ join U W := by
        rw [joiningRowSpaces_aux_mem]
        refine ⟨x ∘ Sum.inr, ?_, ?_⟩
        · convert hx using 1
          funext i
          cases i <;> rfl
        · rw [eq]
          convert hy using 1
          funext i
          cases i <;> rfl
      have a := hz _ mem
      rw [dotProduct_comm] at a
      change (z ∘ Sum.inl) ⬝ᵥ (x ∘ Sum.inl) + (z ∘ Sum.inr) ⬝ᵥ (y ∘ Sum.inl) = 0
      simpa [dotProduct, Fintype.sum_sum_type] using a
    obtain ⟨d,hd⟩ := joiningRowSpaces_aux_factor f g ker
    refine ⟨d, Binary.mem_dual.mpr fun x hx ↦ ?_, Binary.mem_dual.mpr fun y hy ↦ ?_⟩
    · have a := hd (⟨x,hx⟩,0)
      change (z ∘ Sum.inl) ⬝ᵥ (x ∘ Sum.inl) + (z ∘ Sum.inr) ⬝ᵥ 0 =
        (x ∘ Sum.inr - 0) ⬝ᵥ d at a
      rw [dotProduct_zero, add_zero, sub_zero, dotProduct_comm] at a
      change x ⬝ᵥ _ = 0
      rw [show x ⬝ᵥ Sum.elim (z ∘ Sum.inl) d =
          (x ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl) + (x ∘ Sum.inr) ⬝ᵥ d by
        simp [dotProduct,Fintype.sum_sum_type], a, ZModModule.add_self]
    · have a := hd (0,⟨y,hy⟩)
      change (z ∘ Sum.inl) ⬝ᵥ 0 + (z ∘ Sum.inr) ⬝ᵥ (y ∘ Sum.inl) =
        (0 - y ∘ Sum.inr) ⬝ᵥ d at a
      rw [dotProduct_zero, zero_add, zero_sub, neg_dotProduct, ZMod.neg_eq_self_mod_two,
        dotProduct_comm] at a
      rw [show y ⬝ᵥ Sum.elim (z ∘ Sum.inr) d =
          (y ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inr) + (y ∘ Sum.inr) ⬝ᵥ d by
        simp [dotProduct,Fintype.sum_sum_type], a, ZModModule.add_self]
  rintro ⟨d,hx,hy⟩ v hv
  obtain ⟨w,hw,hw'⟩ := (joiningRowSpaces_aux_mem v).mp hv
  have a := Binary.mem_dual.mp hx _ hw
  have b := Binary.mem_dual.mp hy _ hw'
  simp only [dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Function.comp_apply] at a b ⊢
  rw [eq_neg_of_add_eq_zero_left a,eq_neg_of_add_eq_zero_left b,ZModModule.add_self]

private theorem joiningRowSpaces_aux_line (S : Type) [Fintype S] :
    Binary.dual (allowed S) =
      if Fintype.card S = 3 then Submodule.span (ZMod 2) {1} else ⊥ := by
  apply_fun Binary.dual using fun _ _ h ↦ by simpa using congrArg Binary.dual h
  rw [Binary.dual_dual,allowed]
  split
  · ext d
    rw [LinearMap.mem_ker,Binary.mem_dual,LinearMap.sum_apply]
    simp only [Submodule.mem_span_singleton, LinearMap.proj_apply]
    constructor
    · rintro h _ ⟨a,rfl⟩
      simp [dotProduct,← Finset.mul_sum,h]
    · intro h
      simpa [dotProduct] using h 1 ⟨1,one_smul _ _⟩
  · ext
    simp [Binary.mem_dual]

private theorem joiningRowSpaces_aux_valid {m : ℕ}
    (e : X ⊕ S ≃ Fin m) (p : S ≃ Fin (Fintype.card S))
    (h : SideProperties U) :
    let K := (dual U).comap (read (ZMod 2) e)
    let f := e ∘ Sum.inr ∘ p.symm
    (∀ d, ∃ y ∈ K, y ∘ f = d) ∧
    ∀ d, d ∈ (if Fintype.card S = 3 then Submodule.span (ZMod 2) {1} else
      (⊥ : BinarySpace (Fin (Fintype.card S)))) ↔
        ∃ y ∈ K, Function.support y ⊆ Set.range f ∧ y ∘ f = d := by
  intro K f
  have polar (P : BinarySpace (X ⊕ S)) (d : S → ZMod 2) :
      d ∈ Binary.dual (portReadings P) ↔ Sum.elim (0 : X → ZMod 2) d ∈ Binary.dual P := by
    simp [Binary.mem_dual, portReadings, Submodule.mem_map, dotProduct, Fintype.sum_sum_type, read]
  have lift (d : Fin (Fintype.card S) → ZMod 2) (x : X ⊕ S → ZMod 2)
      (hx : x ∈ dual U) (hd : x ∘ Sum.inr = d ∘ p) :
      x ∘ e.symm ∈ K ∧ x ∘ e.symm ∘ f = d := by
    exact ⟨by simpa [K,read,Function.comp_def] using hx,
      funext fun i ↦ by simpa [f] using congrFun hd (p.symm i)⟩
  constructor
  · have full : portReadings (dual U) = ⊤ := by
      rw [← Binary.dual_dual (portReadings _)]
      apply top_unique
      intro x _
      apply Binary.mem_dual.mpr
      intro y hy
      have hy' := (polar _ _).mp hy
      rw [dual_eq, Binary.dual_dual] at hy'
      have z : y = 0 := h.2 _ hy' rfl
      simp [z]
    intro d
    have mem : d ∘ p ∈ portReadings (dual U) := by rw [full]; exact Submodule.mem_top
    obtain ⟨x,hx,hd⟩ := mem
    exact ⟨_,lift d x hx hd⟩
  intro d
  have line : d ∘ p ∈ Binary.dual (allowed S) ↔
      d ∈ (if Fintype.card S = 3 then Submodule.span (ZMod 2) {1} else
        (⊥ : BinarySpace (Fin (Fintype.card S)))) := by
    rw [joiningRowSpaces_aux_line]
    split
    · simp only [Submodule.mem_span_singleton, funext_iff, Pi.smul_apply, Pi.one_apply,
        smul_eq_mul, mul_one, Function.comp_apply, p.surjective.forall]
    · simp only [Submodule.mem_bot, funext_iff, Pi.zero_apply, Function.comp_apply,
        p.surjective.forall]
  rw [← line, ← h.1, polar]
  constructor
  · intro hd
    obtain ⟨hm,he⟩ := lift d _ hd rfl
    refine ⟨_,hm,?_,he⟩
    intro j hj
    obtain ⟨a|s,rfl⟩ := e.surjective j
    · simp at hj
    · exact ⟨p s,by simp [f]⟩
  rintro ⟨y,hy,hs,rfl⟩
  change y ∘ e ∈ Binary.dual U at hy
  convert hy using 1
  funext j
  cases j with
  | inr => simp [f]
  | inl i =>
    change 0 = y (e (.inl i))
    by_contra hne
    obtain ⟨s,eq⟩ := hs (Ne.symm hne)
    simp [f] at eq

private def joiningRowSpaces_aux_edge : Assembly.Rooted 2 1 where
  root := 1
  parent _ := 1
  child _ := 0
  branch _ := {0}
  inside _ := by simp
  outside _ := by simp
  start _ := by simp
  cut i j h := (h (Subsingleton.elim ..)).elim
  connected _ hp h i := by fin_cases i; exact (h 0).mp hp; exact hp

/-- Number the two bags and the two copies of their common separator.
The child is the left side, so its shore is exactly the range of `Sum.inl`. -/
private theorem joiningRowSpaces_aux_conn {m n : ℕ}
    (a : X ⊕ S ≃ Fin m) (b : Y ⊕ S ≃ Fin n) (p : S ≃ Fin (Fintype.card S))
    (hS : Separator S) (V : BinarySpace (X ⊕ Y))
    (hker : dual V = join (dual U) (dual W)) (h₁ : SideProperties U) (h₂ : SideProperties W) :
    conn V (Set.range Sum.inl) = finrank (ZMod 2) (allowed S) ∧
      finrank (ZMod 2) (allowed S) ≤ 2 := by
  let cols : Fin 2 → ℕ := ![m,n]
  let real : X ⊕ Y → Σ i, Fin (cols i) :=
    Sum.elim (fun x ↦ ⟨0,a (.inl x)⟩) (fun y ↦ ⟨1,b (.inl y)⟩)
  let cp : ∀ s, Fin (Fintype.card S) → Fin (cols (endpoint joiningRowSpaces_aux_edge 0 s))
    | false => b ∘ Sum.inr ∘ p.symm
    | true => a ∘ Sum.inr ∘ p.symm
  let cycles : ∀ i, BinarySpace (Fin (cols i)) :=
    Fin.cases ((dual U).comap (read (ZMod 2) a))
      (Fin.cases ((dual W).comap (read (ZMod 2) b)) (fun i ↦ Fin.elim0 i))
  let T : SumTree (X ⊕ Y) 2 1 :=
    { tree := joiningRowSpaces_aux_edge
      cols := cols
      cycles := cycles
      size := fun _ ↦ Fintype.card S
      arity := fun _ ↦ hS
      real := real
      copy := fun _ ↦ cp
      placement := by
        apply (Fintype.bijective_iff_surjective_and_card _).2
        constructor
        · rintro ⟨i,j⟩
          fin_cases i
          · obtain ⟨x|s,rfl⟩ := a.surjective j
            · exact ⟨.inl (.inl x),rfl⟩
            · refine ⟨.inr ⟨0,true,p s⟩,?_⟩
              change Sigma.mk (β := fun i ↦ Fin (cols i)) 0 (a (.inr (p.symm (p s)))) = _
              rw [p.symm_apply_apply]
              rfl
          · obtain ⟨y|s,rfl⟩ := b.surjective j
            · exact ⟨.inl (.inr y),rfl⟩
            · refine ⟨.inr ⟨0,false,p s⟩,?_⟩
              change Sigma.mk (β := fun i ↦ Fin (cols i)) 1 (b (.inr (p.symm (p s)))) = _
              rw [p.symm_apply_apply]
              rfl
        · have ha := Fintype.card_congr a
          have hb := Fintype.card_congr b
          simp [Fintype.card_sigma,Fin.sum_univ_two,cols] at ha hb ⊢
          omega }
  have copies : T.ValidCopies := by
    intro j s
    cases s
    · exact joiningRowSpaces_aux_valid b p h₂
    · exact joiningRowSpaces_aux_valid a p h₁
  have rep : T.Represents (dual V) := by
    intro x
    rw [hker,joiningRowSpaces_aux_mem]
    constructor
    · rintro ⟨d,hu,hw⟩
      let u := Sum.elim (x ∘ Sum.inl) d
      let w := Sum.elim (x ∘ Sum.inr) d
      let y : ∀ i, Fin (cols i) → ZMod 2 :=
        Fin.cases (u ∘ a.symm) (Fin.cases (w ∘ b.symm) (fun i ↦ Fin.elim0 i))
      refine ⟨y,?_,?_,?_⟩
      · intro i _
        fin_cases i
        · change (u ∘ a.symm) ∘ a ∈ dual U
          simpa [u,Function.comp_def] using hu
        · change (w ∘ b.symm) ∘ b ∈ dual W
          simpa [w,Function.comp_def] using hw
      · rintro (v|v) _
        · change u (a.symm (a (.inl v))) = _
          simp [u]
        · change w (b.symm (b (.inl v))) = _
          simp [w]
      · intro j _ _
        funext i
        change w (b.symm (b (.inr (p.symm i)))) = u (a.symm (a (.inr (p.symm i))))
        simp [w,u]
    rintro ⟨y,hy,hx,he⟩
    refine ⟨fun s ↦ y 0 (a (.inr s)), ?_, ?_⟩
    · have hu : y 0 ∘ a ∈ dual U := hy 0 trivial
      convert hu using 1
      funext i
      cases i with
      | inl v => exact (hx (.inl v) trivial).symm
      | inr => rfl
    · have hw : y 1 ∘ b ∈ dual W := hy 1 trivial
      convert hw using 1
      funext i
      cases i with
      | inl v => exact (hx (.inr v) trivial).symm
      | inr s =>
        have eq : y 1 (b (.inr (p.symm (p s)))) = y 0 (a (.inr (p.symm (p s)))) :=
          congrFun (he 0 trivial trivial) (p s)
        rw [p.symm_apply_apply] at eq
        exact eq.symm
  have shore : T.shore 0 true = Set.range Sum.inl := by
    ext i
    cases i <;> simp [SumTree.shore,SumTree.subtree,T,real,joiningRowSpaces_aux_edge]
  have ⟨_,h₀,h₁',h₃⟩ := (sidesOfSumTree T _ rep copies 0).2.2
  have dim := Binary.finrank_add_finrank_dual (allowed S)
  have line := joiningRowSpaces_aux_line S
  rw [shore,dual_eq,dual_eq,Binary.dual_dual] at h₀ h₁' h₃
  change Fintype.card S = 0 → _ at h₀
  change Fintype.card S = 1 → _ at h₁'
  change Fintype.card S = 3 → _ at h₃
  split at line
  next h =>
    have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
    rw [line,finrank_span_singleton (one_ne_zero : (1 : S → ZMod 2) ≠ 0)] at dim
    exact ⟨(h₃ h).trans (by omega),by omega⟩
  next hn =>
    rw [line,finrank_bot, Nat.add_zero] at dim
    rcases hS with h|h|h
    · exact ⟨(h₀ h).trans (by omega),by omega⟩
    · exact ⟨(h₁' h).trans (by omega),by omega⟩
    · contradiction

end

-- Matched families are closed under linear combinations, and only the restriction
-- of a real word to this shore enters its matching conditions.
private theorem sidePropertiesOfSumTree_aux_cycle {E : Type} [Fintype E] {b l : ℕ}
    (T : SumTree E b l) (j : Fin l) (s : Bool) (x : E → ZMod 2) (d : Fin (T.size j) → ZMod 2) :
    Sum.elim (fun e : T.shore j s ↦ x e) d ∈ dual (T.sideRows j s) ↔
      T.SideCycle j s x d := by
  rw [SumTree.sideRows, dual_eq, dual_eq, Binary.dual_dual]
  let L : BinarySpace (↥(T.shore j s) ⊕ Fin (T.size j)) :=
    { carrier := {w | ∃ u a, T.SideCycle j s u a ∧ w = Sum.elim (fun e : T.shore j s ↦ u e) a}
      zero_mem' := by
        refine ⟨0, 0, ⟨0, ⟨fun _ _ ↦ Submodule.zero_mem _, fun _ _ ↦ rfl,
          fun _ _ _ ↦ rfl⟩, rfl⟩, ?_⟩
        funext i
        cases i <;> rfl
      add_mem' := by
        rintro _ _ ⟨u, a, ⟨y, hy, ey⟩, rfl⟩ ⟨v, c, ⟨z, hz, ez⟩, rfl⟩
        refine ⟨u + v, a + c, ⟨y + z, ⟨fun w hw ↦ (T.cycles w).add_mem (hy.1 w hw) (hz.1 w hw),
          fun e he ↦ congrArg₂ (· + ·) (hy.2.1 e he) (hz.2.1 e he),
          fun k hp hc ↦ congrArg₂ (· + ·) (hy.2.2 k hp hc) (hz.2.2 k hp hc)⟩,
          congrArg₂ (· + ·) ey ez⟩, ?_⟩
        funext i
        cases i <;> rfl
      smul_mem' := by
        rintro c _ ⟨u, a, ⟨y, hy, ey⟩, rfl⟩
        refine ⟨c • u, c • a, ⟨c • y, ⟨fun w hw ↦ (T.cycles w).smul_mem c (hy.1 w hw),
          fun e he ↦ congrArg (c • ·) (hy.2.1 e he),
          fun k hp hc ↦ congrArg (c • ·) (hy.2.2 k hp hc)⟩, congrArg (c • ·) ey⟩, ?_⟩
        funext i
        cases i <;> rfl }
  change Sum.elim (fun e : T.shore j s ↦ x e) d ∈ Submodule.span (ZMod 2) (L : Set _) ↔ _
  rw [Submodule.span_eq]
  constructor
  · rintro ⟨u, a, ⟨y, hy, ey⟩, eq⟩
    refine ⟨y, ⟨hy.1, fun e he ↦ (hy.2.1 e he).trans (congrFun eq (.inl ⟨e, he⟩)).symm,
      hy.2.2⟩, ?_⟩
    exact ey.trans (funext fun i ↦ (congrFun eq (.inr i)).symm)
  · exact fun h ↦ ⟨x, d, h, rfl⟩

/-- Equation (E.1) in the proof of Lemma 10.5. Let `M` be the binary cycle space represented by `T`.
On either side `s` of edge `j`, dualizing Corollary 6.5(2) gives exactly the allowed readings on
the separator, and every row-space word zero on the real elements is zero on the separator. -/
theorem sidePropertiesOfSumTree {E : Type} [Fintype E] {b l : ℕ}
    (T : SumTree E b l) (M : BinarySpace E) (represents : T.Represents M)
    (copies : T.ValidCopies) (j : Fin l) (s : Bool) :
    SideProperties (T.sideRows j s) := by
  obtain ⟨full, line⟩ := (sidesOfSumTree T M represents copies j).2.1 s
  apply sideProperties (by simpa [Separator] using T.arity j)
  · apply top_unique
    intro d _
    obtain ⟨x, hx⟩ := full d
    exact ⟨_, (sidePropertiesOfSumTree_aux_cycle T j s x d).mpr hx, rfl⟩
  · intro d
    refine (sidePropertiesOfSumTree_aux_cycle T j s 0 d).trans ((line d).trans ?_)
    rw [dual_eq, joiningRowSpaces_aux_line, Fintype.card_fin, SumTree.separatorLine]

/-- Claim E.A (Joining row spaces), in the proof of Lemma 10.5. At an arbitrary
edge assume the kernel description of Corollary 6.5(1) and (E.1) on both sides.
Then V is the join of the two row spaces and the connectivity is the dimension
of the allowed readings, at most two. This includes every subtree, counting
the separators of edges leaving it among its physical elements X and Y. -/
theorem joiningRowSpaces {X Y S : Type} [Fintype X] [Fintype Y] [Fintype S]
    (hS : Separator S) (V : BinarySpace (X ⊕ Y))
    (V₁ : BinarySpace (X ⊕ S)) (V₂ : BinarySpace (Y ⊕ S))
    (hker : dual V = join (dual V₁) (dual V₂))
    (h₁ : SideProperties V₁) (h₂ : SideProperties V₂) :
    V = join V₁ V₂ ∧
      conn V (Set.range Sum.inl) = finrank (ZMod 2) (allowed S) ∧
      finrank (ZMod 2) (allowed S) ≤ 2 := by
  refine ⟨?_,joiningRowSpaces_aux_conn (Fintype.equivFin _) (Fintype.equivFin _)
    (Fintype.equivFin _) hS V hker h₁ h₂⟩
  rw [← Binary.dual_dual V, ← dual_eq V, hker, joiningRowSpaces_aux_dual,
    dual_eq, dual_eq, Binary.dual_dual, Binary.dual_dual]

section

open BinaryCode
variable {m l n p k : ℕ}

private def joiningTUMatrices_aux_flat (T : Matrix (Fin m) (Fin n ⊕ Fin k) ℤ) :=
  (T.submatrix id finSumFinEquiv.symm).map (Int.castRingHom (ZMod 2))

private theorem joiningTUMatrices_aux_flat_mem (T : Matrix (Fin m) (Fin n ⊕ Fin k) ℤ)
    (z : Fin (n+k) → ZMod 2) :
    z ∈ space (joiningTUMatrices_aux_flat T) ↔ z ∘ finSumFinEquiv ∈ row₂ T := by
  change z ∈ Binary.rowSpace (T.submatrix id finSumFinEquiv.symm) ↔ _
  rw [Binary.rowSpace,Replication.span_read]
  constructor
  · rintro ⟨v,hv,rfl⟩
    simpa [row₂,Function.comp_def] using hv
  intro h
  exact ⟨_,h,funext fun i ↦ congrArg z (finSumFinEquiv.apply_symm_apply i)⟩

/-- Place both systems of parity checks on a single set of port coordinates. -/
private def joiningTUMatrices_aux_rows (n p k : ℕ)
    (A : Matrix (Fin (n+k)) (Fin (n+k)) (ZMod 2))
    (B : Matrix (Fin (p+k)) (Fin (p+k)) (ZMod 2)) :
    Matrix (Fin (n+k+(p+k))) (Fin (n+p+k)) (ZMod 2) :=
  Matrix.of (Fin.append
    (fun i ↦ Fin.append (Fin.append (A i ∘ Fin.castAdd k) (0 : Fin p → ZMod 2))
      (A i ∘ Fin.natAdd n))
    (fun i ↦ Fin.append (Fin.append (0 : Fin n → ZMod 2) (B i ∘ Fin.castAdd k))
      (B i ∘ Fin.natAdd p)))

private def joiningTUMatrices_aux_matrix (T : Matrix (Fin m) (Fin n ⊕ Fin k) ℤ)
    (R : Matrix (Fin l) (Fin p ⊕ Fin k) ℤ) :=
  (checks (joiningTUMatrices_aux_rows n p k (checks (joiningTUMatrices_aux_flat T))
    (checks (joiningTUMatrices_aux_flat R)))).submatrix id (Fin.castAdd k : Fin (n+p) → _)

private theorem joiningTUMatrices_aux_check (T : Matrix (Fin m) (Fin n ⊕ Fin k) ℤ)
    (x : Fin n → ZMod 2) (d : Fin k → ZMod 2) :
    checks (joiningTUMatrices_aux_flat T) *ᵥ Fin.append x d = 0 ↔
      Sum.elim x d ∈ row₂ T := by
  rw [← mem_dual_space, BinaryCode.dual, Binary.dual_dual, joiningTUMatrices_aux_flat_mem]
  have eq : Fin.append x d ∘ finSumFinEquiv = Sum.elim x d := by
    funext i
    cases i with
    | inl i => exact Fin.append_left ..
    | inr i => exact Fin.append_right ..
  rw [eq]

private theorem joiningTUMatrices_aux_kernel (T : Matrix (Fin m) (Fin n ⊕ Fin k) ℤ)
    (R : Matrix (Fin l) (Fin p ⊕ Fin k) ℤ) (z : Fin (n+p+k) → ZMod 2) :
    z ∈ space (checks (joiningTUMatrices_aux_rows n p k (checks (joiningTUMatrices_aux_flat T))
      (checks (joiningTUMatrices_aux_flat R)))) ↔
    Sum.elim (fun i : Fin n ↦ z ((i.castAdd p).castAdd k)) (z ∘ Fin.natAdd (n+p)) ∈ row₂ T ∧
    Sum.elim (fun i : Fin p ↦ z ((i.natAdd n).castAdd k)) (z ∘ Fin.natAdd (n+p)) ∈ row₂ R := by
  rw [BinaryCode.dual,mem_dual_space,← joiningTUMatrices_aux_check,
    ← joiningTUMatrices_aux_check,funext_iff,Fin.forall_fin_add,funext_iff,funext_iff]
  simp [joiningTUMatrices_aux_rows,mulVec,dotProduct,Fin.sum_univ_add]

private theorem joiningTUMatrices_aux_space (T : Matrix (Fin m) (Fin n ⊕ Fin k) ℤ)
    (R : Matrix (Fin l) (Fin p ⊕ Fin k) ℤ) (z : Fin (n+p) → ZMod 2) :
    z ∈ space (joiningTUMatrices_aux_matrix T R) ↔
      z ∘ finSumFinEquiv ∈ join (row₂ T) (row₂ R) := by
  let B := checks (joiningTUMatrices_aux_rows n p k (checks (joiningTUMatrices_aux_flat T))
    (checks (joiningTUMatrices_aux_flat R)))
  have eq : space (joiningTUMatrices_aux_matrix T R) =
      Replication.copies (space B) (Fin.castAdd k : Fin (n+p) → _) := by
    rw [Replication.copies,space,space,Submodule.map_span,← Set.range_comp]
    rfl
  rw [eq,joiningRowSpaces_aux_mem]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,(joiningTUMatrices_aux_kernel T R y).mp hy⟩
  rintro ⟨d,hd⟩
  refine ⟨Fin.append z d,(joiningTUMatrices_aux_kernel T R _).mpr ?_,?_⟩
  · simp only [Function.comp_def, Fin.append_left, Fin.append_right]
    exact hd
  · funext i
    exact Fin.append_left ..

private theorem joiningTUMatrices_aux_even {X : Type} (U : BinarySpace (X ⊕ Fin 3))
    (h : portReadings U ≤ allowed (Fin 3)) (w) (hw : w ∈ U) :
    PortChart.even (w ∘ Sum.inr) := by
  have he : w ∘ Sum.inr ∈ allowed (Fin 3) := h ⟨w,hw,rfl⟩
  simp [allowed,Fin.sum_univ_three] at he
  exact (eq_neg_of_add_eq_zero_right he).trans (ZMod.neg_eq_self_mod_two _)

private theorem joiningTUMatrices_aux_regular (T : Matrix (Fin m) (Fin n ⊕ Fin k) ℤ)
    (R : Matrix (Fin l) (Fin p ⊕ Fin k) ℤ) (hk : Separator (Fin k)) (ht : TU T) (hr : TU R)
    (h₁ : portReadings (row₂ T) ≤ allowed (Fin k))
    (h₂ : portReadings (row₂ R) ≤ allowed (Fin k)) :
    Binary.Regular (space (joiningTUMatrices_aux_matrix T R)) := by
  have reg : Binary.Regular (Binary.matching (row₂ T) (row₂ R) Sum.inr Sum.inr) := by
    have a : Binary.Regular (row₂ T) := ⟨_,T,ht,rfl⟩
    have b : Binary.Regular (row₂ R) := ⟨_,R,hr,rfl⟩
    simp only [Separator,Fintype.card_fin] at hk
    rcases hk with rfl|rfl|rfl
    · convert a.directSum b using 1
      ext
      simp [Binary.mem_matching]
    · convert a.matching_edge b (.inr 0) (.inr 0) using 1
      ext
      simp [Binary.mem_matching,Fin.forall_fin_one]
    · exact PortChart.join _ _ _ _ a b (joiningTUMatrices_aux_even _ h₁)
        (joiningTUMatrices_aux_even _ h₂)
  have r : Binary.Regular (join (row₂ T) (row₂ R)) :=
    Replication.regular (Sum.map Sum.inl Sum.inl) reg
  convert Replication.regular finSumFinEquiv.symm r using 1
  ext z
  rw [joiningTUMatrices_aux_space]
  constructor
  · exact fun hz ↦ ⟨_,hz,funext fun i ↦ congrArg z (finSumFinEquiv.apply_symm_apply i)⟩
  rintro ⟨w,hw,rfl⟩
  simpa [Function.comp_def] using hw

private theorem joiningTUMatrices_aux_output (T : Matrix (Fin m) (Fin n ⊕ Fin k) ℤ)
    (R : Matrix (Fin l) (Fin p ⊕ Fin k) ℤ) (hk : Separator (Fin k)) (ht : TU T) (hr : TU R)
    (h₁ : portReadings (row₂ T) ≤ allowed (Fin k))
    (h₂ : portReadings (row₂ R) ≤ allowed (Fin k)) :
    ∃ (r : ℕ) (M : Matrix (Fin r) (Fin n ⊕ Fin p) ℤ),
      TU M ∧ LinearIndependent ℚ (overQ M).row ∧
      row₂ M = join (row₂ T) (row₂ R) ∧
      Value.integerMatrix (SignTable.witness (joiningTUMatrices_aux_matrix T R)) = columnArray M := by
  let A := joiningTUMatrices_aux_matrix T R
  let B := SignTable.witness A
  obtain ⟨tu,li,eq⟩ := (SignTable.witness_ok A).mp
    (joiningTUMatrices_aux_regular T R hk ht hr h₁ h₂)
  refine ⟨_, B.submatrix id finSumFinEquiv, tu.submatrix _ _, ?_, ?_, ?_⟩
  · exact li.map' (Replication.read ℚ finSumFinEquiv)
      (LinearMap.ker_eq_bot.mpr (Replication.read_injective finSumFinEquiv.surjective))
  · rw [row₂,Replication.span_read]
    change Replication.copies (Binary.rowSpace B) finSumFinEquiv = _
    rw [show Binary.rowSpace B = space A from eq]
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (joiningTUMatrices_aux_space T R z).mp hz
    · intro h
      refine ⟨x ∘ finSumFinEquiv.symm,(joiningTUMatrices_aux_space T R _).mpr ?_,?_⟩
      · simpa [Function.comp_def] using h
      · funext i
        exact congrArg x (finSumFinEquiv.symm_apply_apply i)
  · unfold columnArray
    congr 1
    ext i j
    exact congrArg (B i) (finSumFinEquiv.apply_symm_apply j).symm

end

section

open GroupSFM GroupConstrainedIP TrimodularIP.Margin TrimodularIP.Program BinaryCode

variable {Ω : Type} {E : Env Ω} {m n p k : Ω → ℕ}

private theorem joiningTUMatrices_aux_reduce
    {T : ∀ i, Matrix (Fin (m i)) (Fin (n i) ⊕ Fin (k i)) ℤ}
    (hT : ∀ i, TU (T i)) (data : SP E (fun i ↦ columnArray (T i))) :
    SP E (fun i ↦ matrix (joiningTUMatrices_aux_flat (T i))) := by
  refine data.len.vec fun _ l j ↦ ?_
  have row := (data.pull l).get (i := fun i ↦ i.2) j
  refine row.len.vec fun D t s ↦ ?_
  have entry := (row.pull t).get (i := fun i ↦ i.2) s
  refine (entry.eqQ (Run.zeroQ D)).neg.iff fun i ↦ ?_
  simp only [joiningTUMatrices_aux_flat,map_apply,submatrix_apply,id_eq,Int.coe_castRingHom]
  obtain ⟨a,ha⟩ := (hT i.1.1).apply i.1.2 (finSumFinEquiv.symm i.2)
  rw [← ha]
  cases a <;> decide

private theorem joiningTUMatrices_aux_append
    {x : ∀ i, Fin (n i) → ZMod 2} {y : ∀ i, Fin (p i) → ZMod 2}
    (hx : SP E (fun i ↦ vector (x i))) (hy : SP E (fun i ↦ vector (y i))) :
    SP E (fun i ↦ vector (Fin.append (x i) (y i))) :=
  Run.concat (U := fun _ ↦ ZMod 2) (encode := fun _ z ↦ .bit (decide (z ≠ 0)))
    (x := x) (y := y) hx hy

private theorem joiningTUMatrices_aux_split
    {x : ∀ i, Fin (n i + k i) → ZMod 2}
    (hn : SP E (fun i ↦ .idx (n i))) (hk : SP E (fun i ↦ .idx (k i)))
    (hx : SP E (fun i ↦ vector (x i))) :
    SP E (fun i ↦ vector (x i ∘ Fin.castAdd (k i))) ∧
    SP E (fun i ↦ vector (x i ∘ Fin.natAdd (n i))) := by
  constructor
  · refine hn.vec fun _ l j ↦ ?_
    exact (hx.pull l).get (i := fun i ↦ i.2.castAdd (k i.1)) j
  · refine hk.vec fun _ l j ↦ ?_
    exact (hx.pull l).get (i := fun i ↦ i.2.natAdd (n i.1)) ((hn.pull l).add j)

private theorem joiningTUMatrices_aux_zero (hn : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ vector (0 : Fin (n i) → ZMod 2)) := by
  refine hn.vec fun D _ _ ↦ ?_
  exact (Run.no D).congr fun _ ↦ by simp

private theorem joiningTUMatrices_aux_rowsCode
    {A : ∀ i, Matrix (Fin (n i+k i)) (Fin (n i+k i)) (ZMod 2)}
    {B : ∀ i, Matrix (Fin (p i+k i)) (Fin (p i+k i)) (ZMod 2)}
    (hn : SP E (fun i ↦ .idx (n i))) (hp : SP E (fun i ↦ .idx (p i)))
    (hk : SP E (fun i ↦ .idx (k i)))
    (ha : SP E (fun i ↦ matrix (A i))) (hb : SP E (fun i ↦ matrix (B i))) :
    SP E (fun i ↦ matrix (joiningTUMatrices_aux_rows (n i) (p i) (k i) (A i) (B i))) := by
  refine Run.concat (U := fun i ↦ Fin (n i+p i+k i) → ZMod 2)
    (encode := fun _ ↦ vector)
    (x := fun i j ↦ Fin.append (Fin.append (A i j ∘ Fin.castAdd (k i))
      (0 : Fin (p i) → ZMod 2)) (A i j ∘ Fin.natAdd (n i)))
    (y := fun i j ↦ Fin.append (Fin.append (0 : Fin (n i) → ZMod 2)
      (B i j ∘ Fin.castAdd (k i))) (B i j ∘ Fin.natAdd (p i))) ?_ ?_
  · refine ha.len.vec fun _ l j ↦ ?_
    have parts := joiningTUMatrices_aux_split (hn.pull l) (hk.pull l)
      ((ha.pull l).get (i := fun i ↦ i.2) j)
    exact joiningTUMatrices_aux_append
      (joiningTUMatrices_aux_append parts.1 (joiningTUMatrices_aux_zero (hp.pull l))) parts.2
  · refine hb.len.vec fun _ l j ↦ ?_
    have parts := joiningTUMatrices_aux_split (hp.pull l) (hk.pull l)
      ((hb.pull l).get (i := fun i ↦ i.2) j)
    exact joiningTUMatrices_aux_append
      (joiningTUMatrices_aux_append (joiningTUMatrices_aux_zero (hn.pull l)) parts.1) parts.2

private structure joiningTUMatrices_aux_Input where
  m : ℕ
  l : ℕ
  n : ℕ
  p : ℕ
  k : ℕ
  T : Matrix (Fin m) (Fin n ⊕ Fin k) ℤ
  R : Matrix (Fin l) (Fin p ⊕ Fin k) ℤ
  ht : TU T
  hr : TU R

private def joiningTUMatrices_aux_dim (i : joiningTUMatrices_aux_Input) :=
  i.m + i.l + i.n + i.p + i.k

private def joiningTUMatrices_aux_data (i : joiningTUMatrices_aux_Input) :=
  start (joinInput i.T i.R)

/-- Compute the checks on each side and take the kernel of their combined
array. Keep the physical columns, then sign a row basis of the result. -/
private theorem joiningTUMatrices_aux_code :
    Binary joiningTUMatrices_aux_data (fun i ↦
      .integerMatrix (SignTable.witness (joiningTUMatrices_aux_matrix i.T i.R))) := by
  have arg : Binary joiningTUMatrices_aux_data joiningTUMatrices_aux_data := Certificates.Act.arg _ rfl
  have src : Binary joiningTUMatrices_aux_data (fun i ↦
      SignTable.source (joiningTUMatrices_aux_matrix i.T i.R)) := by
    refine arg.fst.pair (Binary.map arg.fst arg.snd fun D h ↦ ?_)
    have hn := h.fst
    have hp := h.snd.fst
    have hk := h.snd.snd.fst
    have a := BinaryCode.dualCode (hn.add hk)
      (joiningTUMatrices_aux_reduce joiningTUMatrices_aux_Input.ht h.snd.snd.snd.fst)
    have b := BinaryCode.dualCode (hp.add hk)
      (joiningTUMatrices_aux_reduce joiningTUMatrices_aux_Input.hr h.snd.snd.snd.snd)
    have c := BinaryCode.dualCode ((hn.add hp).add hk) (joiningTUMatrices_aux_rowsCode hn hp hk a b)
    refine (hn.add hp).both (c.len.vec fun _ l j ↦ ?_)
    exact (joiningTUMatrices_aux_split ((hn.add hp).pull l) (hk.pull l)
      ((c.pull l).get (i := fun i ↦ i.2) j)).1
  exact (SignTable.answerCode src).snd

private theorem joiningTUMatrices_aux_size :
    Time joiningTUMatrices_aux_dim (fun i ↦ size (joiningTUMatrices_aux_data i)) := by
  have pair {x y : joiningTUMatrices_aux_Input → Value}
      (hx : Time joiningTUMatrices_aux_dim (fun i ↦ size (x i)))
      (hy : Time joiningTUMatrices_aux_dim (fun i ↦ size (y i))) :
      Time joiningTUMatrices_aux_dim (fun i ↦ size (.pair (x i) (y i))) :=
    ((hx.add hy).add (.const 1)).mono fun _ ↦ size_pair ..
  have idx {f : joiningTUMatrices_aux_Input → ℕ} (h : ∀ i, f i ≤ joiningTUMatrices_aux_dim i) :
      Time joiningTUMatrices_aux_dim (fun i ↦ size (.idx (f i))) :=
    ((Small.base.mono h).add (.const 1)).add (.const 0)
  refine pair (.const _) (pair (idx ?_) (pair (idx ?_) (pair (idx ?_) (pair ?_ ?_))))
  · intro i; unfold joiningTUMatrices_aux_dim; omega
  · intro i; unfold joiningTUMatrices_aux_dim; omega
  · intro i; unfold joiningTUMatrices_aux_dim; omega
  · refine SignTable.ternaryTime (Small.base.mono ?_) (Small.base.mono ?_) ?_
    · intro i; unfold joiningTUMatrices_aux_dim; omega
    · intro i; unfold joiningTUMatrices_aux_dim; omega
    intro i j k
    obtain ⟨s,hs⟩ := i.ht.apply j (finSumFinEquiv.symm k)
    change |i.T j (finSumFinEquiv.symm k)| ≤ 1
    rw [← hs]
    cases s <;> decide
  · refine SignTable.ternaryTime (Small.base.mono ?_) (Small.base.mono ?_) ?_
    · intro i; unfold joiningTUMatrices_aux_dim; omega
    · intro i; unfold joiningTUMatrices_aux_dim; omega
    intro i j k
    obtain ⟨s,hs⟩ := i.hr.apply j (finSumFinEquiv.symm k)
    change |i.R j (finSumFinEquiv.symm k)| ≤ 1
    rw [← hs]
    cases s <;> decide

private theorem joiningTUMatrices_aux_finish {N : Ω → ℕ} {input out : Ω → Value}
    (h : Binary (fun i ↦ start (input i)) out)
    (t : Time N (fun i ↦ size (start (input i)))) :
    ∃ (q : Program) (d e : ℕ), ∀ i, ∀ P : Value → Prop, P (out i) →
      BitRun q d e (N i) (input i) P := by
  have words : Time N (fun i ↦ (start (input i)).words) :=
    t.mono fun _ ↦ Nat.le_add_right ..
  have proc : Certificates.Act (Certificates.make N (fun i ↦ start (input i)) words) out :=
    h.rescale t
  obtain ⟨q,d,e,run⟩ := Certificates.Act.finish proc
    (accept := fun i z ↦ z = out i) (fun _ ↦ rfl)
  refine ⟨.code q,d,e,?_⟩
  intro i P hp
  obtain ⟨a,_,exec,calls,time,bits,rfl⟩ := run i
  rw [one_mul] at time bits
  exact ⟨a,out i,.code exec,calls,time.trans (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.le_add_right ..) _) _),bits,hp⟩

end

/-- Claim E.A (Joining row spaces). Read the dual of the represented cycle space `M` on the
child shore of edge `j` followed by the parent shore. It is the join of the two side row spaces.
The cut has order `r ≤ 2`, the dimension of the allowed readings. This also holds in a subtree
when its real elements `E` include the exposed copies of all outgoing separators. -/
theorem joiningRowSpacesOfSumTree {E : Type} [Fintype E] {b l : ℕ}
    (T : SumTree E b l) (M : BinarySpace E) (represents : T.Represents M)
    (copies : T.ValidCopies) (j : Fin l) :
    let V := dual M
    let r := finrank (ZMod 2) (allowed (Fin (T.size j)))
    V.map (read (ZMod 2) (Equiv.Set.sumCompl (T.shore j true))) =
        join (T.sideRows j true) (T.sideRows j false) ∧
      conn V (T.shore j true) = r ∧ r ≤ 2 := by
  intro V r
  let e : (↥(T.shore j true) ⊕ ↥(T.shore j false)) ≃ E :=
    Equiv.Set.sumCompl (T.shore j true)
  have cor := sidesOfSumTree T M represents copies j
  have hk : dual (V.map (read (ZMod 2) e)) =
      join (dual (T.sideRows j true)) (dual (T.sideRows j false)) := by
    change Binary.dual (Replication.copies (Binary.dual M) e) = _
    rw [PartialDevice.dual_copies_equiv, Binary.dual_dual]
    ext z
    obtain ⟨x, rfl⟩ : ∃ x : E → ZMod 2, z = x ∘ e :=
      ⟨z ∘ e.symm, funext fun i ↦ (congrArg z (e.symm_apply_apply i)).symm⟩
    have hx : x ∘ e ∈ Replication.copies M e ↔ x ∈ M := by
      constructor
      · rintro ⟨y, hy, eq⟩
        have he : y = x := Replication.read_injective e.surjective eq
        exact he ▸ hy
      · exact fun h ↦ ⟨x, h, rfl⟩
    rw [hx, cor.1, joiningRowSpaces_aux_mem]
    exact exists_congr fun d ↦ and_comm.trans (and_congr
      (sidePropertiesOfSumTree_aux_cycle T j true x d).symm
      (sidePropertiesOfSumTree_aux_cycle T j false x d).symm)
  have size : Separator (Fin (T.size j)) := by simpa [Separator] using T.arity j
  have joined := joiningRowSpaces size (V.map (read (ZMod 2) e))
    (T.sideRows j true) (T.sideRows j false) hk
    (sidePropertiesOfSumTree T M represents copies j true)
    (sidePropertiesOfSumTree T M represents copies j false)
  refine ⟨joined.1, ?_, joined.2.2⟩
  have h := Binary.finrank_dual (Binary.dual (allowed (Fin (T.size j))))
  rw [Binary.dual_dual, joiningRowSpaces_aux_line, Fintype.card_fin] at h
  exact cor.2.2.1.trans h.symm

/-- Claim E.B (Joining TU matrices), in the proof of Lemma 10.5. Each TU matrix Tᵢ has
mᵢ rows and nᵢ physical columns followed by k shared ports (0, 1 or 3). The first matrix
satisfies (E.1). The second need only have allowed port readings. One program computes
a full-row-rank TU matrix for the join on the physical elements in polynomial bit time.
In `BitRun`, d and e are the exponents for charged time and maximum register width,
respectively. Both bounds use the sum of the dimensions and the input width. -/
theorem joiningTUMatrices :
    ∃ (q : Program) (d e : ℕ), ∀ {m₁ m₂ n₁ n₂ k : ℕ}
      (T₁ : Matrix (Fin m₁) (Fin n₁ ⊕ Fin k) ℤ) (T₂ : Matrix (Fin m₂) (Fin n₂ ⊕ Fin k) ℤ),
      Separator (Fin k) → TU T₁ → TU T₂ → SideProperties (row₂ T₁) →
      portReadings (row₂ T₂) ≤ allowed (Fin k) →
      BitRun q d e (m₁ + m₂ + n₁ + n₂ + k) (joinInput T₁ T₂) fun out ↦
        ∃ (mOut : ℕ) (M : Matrix (Fin mOut) (Fin n₁ ⊕ Fin n₂) ℤ),
          TU M ∧ LinearIndependent ℚ (overQ M).row ∧
          row₂ M = join (row₂ T₁) (row₂ T₂) ∧ out = columnArray M := by
  obtain ⟨q,d,e,run⟩ := joiningTUMatrices_aux_finish
    (input := fun i : joiningTUMatrices_aux_Input ↦ joinInput i.T i.R)
    joiningTUMatrices_aux_code joiningTUMatrices_aux_size
  refine ⟨q,d,e,?_⟩
  intro m l n p k T R hk ht hr h₁ h₂
  exact run ⟨m,l,n,p,k,T,R,ht,hr⟩ _ (joiningTUMatrices_aux_output T R hk ht hr h₁.1.le h₂)

section

open PortSign Function

variable {Y : Type} [Fintype Y] {m r : ℕ}

/-- A rational TU matrix has the same uniform circuit magnitudes even when
its row index is a disjoint sum. -/
private theorem diagonalInvariance_aux_uniform {I : Type} [Fintype I]
    {M : Matrix I Y ℚ} (hu : M.IsTotallyUnimodular) :
    uniform (LinearMap.ker M.mulVecLin) := by
  let e := (Fintype.equivFin I).symm
  obtain ⟨U,hU,he⟩ := Saturation.integral_of_rational_tu (hu.submatrix e id)
  have h := uniformTU U hU
  rw [Cap.dual_rowSpace,he] at h
  have eq : (M.submatrix e id).mulVecLin.ker = M.mulVecLin.ker := by
    ext x
    simp only [LinearMap.mem_ker,mulVecLin_apply,funext_iff,Pi.zero_apply]
    exact (e.surjective.forall (p := fun i ↦ (M *ᵥ x) i = 0)).symm
  rwa [eq] at h

private theorem diagonalInvariance_aux_kernel {I : Type} [Fintype I] (M : Matrix I Y ℚ) :
    Binary.dual (rowQ M) = LinearMap.ker M.mulVecLin := by
  ext x
  rw [Binary.mem_dual,LinearMap.mem_ker,mulVecLin_apply]
  constructor
  · exact fun h ↦ funext fun i ↦ h _ (Submodule.subset_span ⟨i,rfl⟩)
  intro h y hy
  simp only [rowQ,Submodule.mem_span_range_iff_exists_fun] at hy
  obtain ⟨c,hc⟩ := hy
  have eq : c ᵥ* M = y := by rw [vecMul_eq_sum]; exact hc
  rw [← eq, ← dotProduct_mulVec,h,dotProduct_zero]

private theorem diagonalInvariance_aux_linked {T : Matrix (Fin m) Y ℤ} {B : Fin m ↪ Y}
    (hB : T.submatrix id B = 1) (hconn : (chartGraph (overQ T) B).Connected) :
    linked (kernel T) := by
  change linked (LinearMap.ker (T.map (Int.castRingHom ℚ)).mulVecLin)
  rw [← Cap.dual_rowSpace,chartLinked T B hB]
  intro S hs
  have edge (a b) (h : (chartGraph (overQ T) B).Adj a b) : a ∈ S ↔ b ∈ S := by
    rcases h.2 with ⟨i,rfl,_,hi⟩|⟨i,rfl,_,hi⟩
    · exact hs i b fun hz ↦ hi (by change (T i b : ℚ) = 0; simp [hz])
    · exact (hs i a fun hz ↦ hi (by change (T i a : ℚ) = 0; simp [hz])).symm
  rcases S.eq_empty_or_nonempty with h|⟨u,hu⟩
  · exact .inl h
  right
  apply Set.eq_univ_of_forall
  intro v
  obtain ⟨w⟩ := hconn.preconnected u v
  induction w with
  | nil => exact hu
  | cons h _ ih => exact ih ((edge _ _ h).mp hu)

private theorem diagonalInvariance_aux_ports (r : ℕ) (hr : r ≤ 2) :
    ∃ f : Fin (Approx.portCount r) → {p : Fin r × Fin r // p.1 ≤ p.2},
      overQ (Approx.J r) = (J r).submatrix id f := by
  interval_cases r
  · exact ⟨Fin.elim0,by ext i; exact Fin.elim0 i⟩
  · refine ⟨fun _ ↦ ⟨(0,0),le_rfl⟩,?_⟩
    ext i j
    fin_cases i
    change Fin 1 at j
    fin_cases j; decide
  · refine ⟨![⟨(0,0),le_rfl⟩,⟨(1,1),le_rfl⟩,⟨(0,1),by decide⟩],?_⟩
    ext i j
    change Fin 3 at j
    fin_cases i <;> fin_cases j <;> decide

private def diagonalInvariance_aux_readings (K : RationalSpace Y) (A : Matrix (Fin r) Y ℚ) :=
  ∀ z, atom K z → ∀ i, z i ≠ 0 →
    A *ᵥ z = 0 ∨ ∃ (t : Fin (Approx.portCount r)) (c : ℚ),
      |c| = |z i| ∧ A *ᵥ z = c • (overQ (Approx.J r)).col t

private theorem diagonalInvariance_aux_cast {I J : Type} {M : Matrix I J ℤ}
    (h : (overQ M).IsTotallyUnimodular) : TU M := by
  rw [TU,isTotallyUnimodular_iff]
  intro k f g
  obtain ⟨s,hs⟩ := (isTotallyUnimodular_iff _).mp h k f g
  refine ⟨s,Int.cast_injective (α := ℚ) ?_⟩
  rw [SignType.intCast_cast,Int.cast_det]
  exact hs

/-- The forward terminal test in the single-channel and triangular layouts
of Lemma 10.6, with the magnitude of the chosen circuit coordinate retained. -/
private theorem diagonalInvariance_aux_terminal {T : Matrix (Fin m) Y ℤ}
    {A : Matrix (Fin r) Y ℚ} (hr : r ≤ 2)
    (hu : (fromBlocks (overQ T) 0 A (overQ (Approx.J r))).IsTotallyUnimodular) :
    diagonalInvariance_aux_readings (kernel T) A := by
  have ta : A.IsTotallyUnimodular := hu.submatrix Sum.inr Sum.inl
  obtain ⟨U,_,rfl⟩ := Saturation.integral_of_rational_tu ta
  intro z hz i hi
  interval_cases r
  · left
    exact funext fun j ↦ Fin.elim0 j
  · have single : TU (PortSign.append T (U 0)) := by
      apply diagonalInvariance_aux_cast
      let a : Fin (m+1) → Fin m ⊕ Fin 1 := Fin.cons (.inr 0) Sum.inl
      convert hu.submatrix a Sum.inl using 1
      ext s j
      cases s using Fin.cases <;> rfl
    have ch := channelTU T _ single
    rw [Cap.dual_rowSpace] at ch
    rcases ch z hz i hi with h|h
    · left
      funext j
      fin_cases j
      exact h
    · right
      refine ⟨⟨0,by decide⟩,_,h,?_⟩
      funext j
      fin_cases j
      change observe (U 0) z = observe (U 0) z * ((1 : ℤ) : ℚ)
      simp
  · have pair : TU (layout T (U 0) (U 1)) := by
      apply diagonalInvariance_aux_cast
      let a : Fin (m+2) → Fin m ⊕ Fin 2 := Fin.cons (.inr 0) (Fin.cons (.inr 1) Sum.inl)
      convert hu.submatrix a (fun j : Y ⊕ Fin 3 ↦ j) using 1
      ext s j
      cases s using Fin.cases with
      | zero =>
        cases j with
        | inl => rfl
        | inr j => fin_cases j <;> rfl
      | succ s =>
        cases s using Fin.cases with
        | zero =>
          cases j with
          | inl => rfl
          | inr j => fin_cases j <;> rfl
        | succ s =>
          cases j with
          | inl => rfl
          | inr => exact Int.cast_zero
    have tri := readTriangle T _ _ pair
    rw [Cap.dual_rowSpace] at tri
    rcases directions tri z hz i hi with ⟨ha,hb⟩|⟨t,c,hc,eq⟩
    · left
      funext j
      fin_cases j
      · exact ha
      · exact hb
    · right
      refine ⟨t,c,hc,?_⟩
      have ec : (named t).1 = (overQ (Approx.J 2)) 0 t ∧
          (named t).2 = (overQ (Approx.J 2)) 1 t := by
        fin_cases t <;> decide
      funext j
      fin_cases j
      · exact (congrArg Prod.fst eq).trans (congrArg (c * ·) ec.1)
      · exact (congrArg Prod.snd eq).trans (congrArg (c * ·) ec.2)

private theorem diagonalInvariance_aux_stack {T : Matrix (Fin m) Y ℚ} {A : Matrix (Fin r) Y ℚ}
    {x : Y → ℚ} :
    x ∈ (T.fromRows A).mulVecLin.ker ↔ x ∈ T.mulVecLin.ker ∧ A *ᵥ x = 0 := by
  rw [LinearMap.mem_ker,mulVecLin_apply,fromRows_mulVec]
  exact ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (.inl i),funext fun i ↦ congrFun h (.inr i)⟩,
    fun h ↦ funext fun i ↦ by cases i with
      | inl j => exact congrFun (show T *ᵥ x = 0 from h.1) j
      | inr j => exact congrFun h.2 j⟩

/-- The one or two terminal row readings, padded by zero, are the triangular
channels. The same test applies to their difference. -/
private theorem diagonalInvariance_aux_triangle {T : Matrix (Fin m) Y ℚ}
    {A : Matrix (Fin r) Y ℚ} (hr : r ≤ 2)
    (h : diagonalInvariance_aux_readings T.mulVecLin.ker A) :
    ∃ f g, triangle T.mulVecLin.ker f g ∧
      (T.fromRows A).mulVecLin.ker = silent T.mulVecLin.ker f g := by
  let P (j : ℕ) : Form (Fin r) := if hj : j < r then LinearMap.proj ⟨j,hj⟩ else 0
  let L (j : ℕ) := (P j).comp A.mulVecLin
  have val (j : ℕ) (t : Fin (Approx.portCount r)) :
      P j ((overQ (Approx.J r)).col t) = 0 ∨ P j ((overQ (Approx.J r)).col t) = 1 := by
    by_cases hj : j < r
    · simp [P,hj,overQ,Approx.J]
      tauto
    · simp [P,hj]
  have ch (p : Form (Fin r))
      (hp : ∀ t, p ((overQ (Approx.J r)).col t) = 0 ∨
        |p ((overQ (Approx.J r)).col t)| = 1) :
      channel T.mulVecLin.ker (p.comp A.mulVecLin) := by
    intro z hz i hi
    change p (A *ᵥ z) = 0 ∨ |p (A *ᵥ z)| = |z i|
    rcases h z hz i hi with e|⟨t,c,hc,e⟩
    · simp [e]
    rw [e,map_smul,smul_eq_mul,abs_mul,hc]
    rcases hp t with a|a <;> simp [a]
  refine ⟨L 0,L 1,⟨ch (P 0) ?_,ch (P 1) ?_,ch (P 0 - P 1) ?_⟩,?_⟩
  · intro t; rcases val 0 t with a|a <;> simp [a]
  · intro t; rcases val 1 t with a|a <;> simp [a]
  · intro t
    rcases val 0 t with a|a <;> rcases val 1 t with b|b <;> simp [a,b]
  ext z
  rw [diagonalInvariance_aux_stack]
  change _ ↔ z ∈ T.mulVecLin.ker ∧ P 0 (A *ᵥ z) = 0 ∧ P 1 (A *ᵥ z) = 0
  refine and_congr_right fun _ ↦ ⟨fun e ↦ by simp [e], ?_⟩
  rintro ⟨h₀,h₁⟩
  funext i
  have eq : P i.val (A *ᵥ z) = 0 := by
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with e|e
    · rwa [e]
    · rwa [e]
  simpa [P,i.isLt] using eq

/-- A dependence using one port and a proper part of a stacked circuit is
elementary. Subtracting a multiple to clear the port would otherwise give a
smaller dependence in the physical columns. -/
private theorem diagonalInvariance_aux_slack {T : Matrix (Fin m) Y ℚ}
    {A : Matrix (Fin r) Y ℚ} {C : Type} [Fintype C] {D : Matrix (Fin r) C ℚ}
    (hu : (fromBlocks T 0 A D).IsTotallyUnimodular)
    {x : Y → ℚ} (hx : atom (T.fromRows A).mulVecLin.ker x)
    {y : Y → ℚ} (hy : y ∈ T.mulVecLin.ker) (sub : support y ⊆ support x)
    {i : Y} (hi : x i ≠ 0) (yi : y i = 0)
    {c : ℚ} (hc : c ≠ 0) {t : C} (he : A *ᵥ y = c • D.col t)
    {j : Y} (hj : y j ≠ 0) : |y j| = |c| := by
  let M := fromBlocks T 0 A D
  let w : Y ⊕ C → ℚ := Sum.elim y ((-c) • Pi.single t 1)
  have wt : w (.inr t) = -c := by simp [w]
  have wn : w (.inr t) ≠ 0 := wt ▸ neg_ne_zero.mpr hc
  have mem : w ∈ M.mulVecLin.ker := by
    rw [LinearMap.mem_ker,mulVecLin_apply,fromBlocks_mulVec]
    change Sum.elim (T *ᵥ y + (0 : Matrix (Fin m) C ℚ) *ᵥ ((-c) • Pi.single t 1))
      (A *ᵥ y + D *ᵥ ((-c) • Pi.single t 1)) = 0
    rw [show T *ᵥ y = 0 from hy, zero_mulVec, add_zero, he, mulVec_smul, mulVec_single_one,
      neg_smul, add_neg_cancel]
    funext s
    cases s <;> rfl
  have aw : atom M.mulVecLin.ker w := by
    refine ⟨mem,fun h ↦ wn (congrFun h _),?_⟩
    intro v hv sv
    let b := v (.inr t) / w (.inr t)
    let u := v - b • w
    have su : support u ⊆ support w := DetectionProof.supp Set.Subset.rfl sv b
    have right : u ∘ Sum.inr = 0 := by
      funext a
      by_cases e : a = t
      · subst a
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ wn).symm
      · exact by_contra fun ne ↦ su (show Sum.inr a ∈ support u from ne) (by simp [w,e])
    have left : u ∘ Sum.inl ∈ (T.fromRows A).mulVecLin.ker := by
      have hm : M *ᵥ u = 0 := M.mulVecLin.ker.sub_mem hv (M.mulVecLin.ker.smul_mem b mem)
      rw [fromBlocks_mulVec,right,mulVec_zero,mulVec_zero,add_zero,add_zero] at hm
      rwa [LinearMap.mem_ker,mulVecLin_apply,fromRows_mulVec]
    obtain ⟨a,ha⟩ := hx.2.2 _ left fun k hk ↦ sub (su (show Sum.inl k ∈ support u from hk))
    have ui : (u ∘ Sum.inl) i = 0 :=
      by_contra fun ne ↦ su (show Sum.inl i ∈ support u from ne) yi
    have az : a = 0 := (mul_eq_zero.mp ((congrFun ha i).symm.trans ui)).resolve_right hi
    rw [az,zero_smul] at ha
    refine ⟨b, sub_eq_zero.mp ?_⟩
    funext k
    cases k with
    | inl k => exact congrFun ha k
    | inr k => exact congrFun right k
  have eq := diagonalInvariance_aux_uniform hu w aw (.inl j) (.inr t) hj wn
  rw [wt,abs_neg] at eq
  exact eq

/-- After orienting a private circuit to agree with the stacked circuit
at one point, it agrees throughout its support. -/
private theorem diagonalInvariance_aux_piece {T : Matrix (Fin m) Y ℚ}
    {A : Matrix (Fin r) Y ℚ}
    (ut : uniform T.mulVecLin.ker)
    (hu : (fromBlocks T 0 A (overQ (Approx.J r))).IsTotallyUnimodular)
    (readings : diagonalInvariance_aux_readings T.mulVecLin.ker A)
    {x : Y → ℚ} (hx : atom (T.fromRows A).mulVecLin.ker x)
    {z : Y → ℚ} (hz : atom T.mulVecLin.ker z) (sz : support z ⊆ support x)
    {i : Y} (hi : z i ≠ 0) (eq : z i = x i) :
    ∀ j, z j ≠ 0 → z j = x j := by
  have xi := sz (show i ∈ support z from hi)
  obtain ⟨tx,ax⟩ := diagonalInvariance_aux_stack.mp hx.1
  rcases readings z hz i hi with h|⟨t,c,hc,he⟩
  · obtain ⟨a,ha⟩ := hx.2.2 z (diagonalInvariance_aux_stack.mpr ⟨hz.1,h⟩) sz
    have one : a = 1 := mul_right_cancel₀ (show x i ≠ 0 from xi)
      ((congrFun ha i).symm.trans (eq.trans (one_mul _).symm))
    rw [one,one_smul] at ha
    exact fun j _ ↦ congrFun ha j
  have nc : c ≠ 0 := abs_ne_zero.mp (hc.symm ▸ abs_ne_zero.mpr hi)
  have sub : support (z - x) ⊆ support x := by
    simpa using DetectionProof.supp Set.Subset.rfl sz 1
  intro j hj
  by_contra ne
  have mag := diagonalInvariance_aux_slack hu hx (T.mulVecLin.ker.sub_mem hz.1 tx)
    sub xi (sub_eq_zero.mpr eq) nc (t := t) (by rw [mulVec_sub,he,ax,sub_zero])
    (j := j) (sub_ne_zero.mpr ne)
  have stack : (T.fromRows A).IsTotallyUnimodular := by
    convert hu.submatrix id Sum.inl using 1
    ext i j
    cases i <;> rfl
  have sx := diagonalInvariance_aux_uniform stack x hx j i (sz hj) xi
  rw [← eq] at sx
  rw [Pi.sub_apply,hc] at mag
  have u := ut z hz j i hj hi
  have opposite := (abs_eq_abs.mp (u.trans sx.symm)).resolve_left ne
  rw [opposite,show -x j - x j = -(2 * x j) by ring,abs_neg,abs_mul,
    abs_of_pos (by norm_num : (0:ℚ) < 2)] at mag
  linarith [abs_pos.mpr hi]

/-- Transport the conformal circuit of Lemma 2.2 to rational dependencies
on the physical labels. -/
private theorem diagonalInvariance_aux_conformal {T : Matrix (Fin m) Y ℤ}
    {z : Y → ℚ} (hz : z ∈ kernel T) (nz : z ≠ 0) :
    ∃ y, atom (kernel T) y ∧ support y ⊆ support z ∧ ∀ j, 0 ≤ z j * y j := by
  let e := (Fintype.equivFin Y).symm
  let M := T.submatrix id e
  let lift (x : Y → ℚ) := fun j ↦ (x (e j) : ℝ)
  have mem (x : Y → ℚ) : lift x ∈ GroupConstrainedIP.kernel M ↔ x ∈ kernel T := by
    have eq (i) : (Circuits.realMat M *ᵥ lift x) i = ((overQ T *ᵥ x) i : ℝ) := by
      simp only [mulVec,dotProduct,lift,M,submatrix_apply,id_eq,overQ,Circuits.realMat,
        map_apply,Int.coe_castRingHom,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast]
      exact e.sum_comp (fun j ↦ (T i j : ℝ) * x j)
    simp only [GroupConstrainedIP.kernel,kernel,LinearMap.mem_ker,mulVecLin_apply,
      funext_iff,eq,Pi.zero_apply,Rat.cast_eq_zero]
  have ne (x : Y → ℚ) (h : x ≠ 0) : lift x ≠ 0 := by
    intro zero
    apply h
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact Rat.cast_eq_zero.mp (show (x (e j) : ℝ) = 0 from congrFun zero j)
  obtain ⟨k,_,f,a,⟨hf,hs⟩,_⟩ :=
    (GroupConstrainedIP.conformalDecomposition _ _
      (GroupConstrainedIP.Decomposition.of_kernel M).rational).1 _ ((mem z).mpr hz)
  have : Nonempty (Fin k) := by
    by_contra! hempty
    exact ne z nz (by simpa using hs)
  obtain ⟨i⟩ := this
  obtain ⟨⟨nf,mf,_,small⟩,sign⟩ := hf i
  let y : Y → ℚ := fun j ↦ f i (e.symm j)
  have yj (j) : y (e j) = f i j := by simp [y]
  have ky : y ∈ kernel T := by
    apply (mem y).mp
    have eq : lift y = Polyhedra.intVec ℝ (f i) := by
      funext j
      simp [lift,yj,Polyhedra.intVec]
    rw [eq]
    exact mf
  have ny : y ≠ 0 := by
    intro eq
    apply nf
    funext j
    simpa [eq] using (yj j).symm
  have minimal (w) (nw : w ≠ 0) (hw : w ∈ kernel T) (sub : support w ⊆ support y) :
      support y ⊆ support w := by
    have eq := small (lift w) (ne w nw) ((mem w).mpr hw) (by
      intro j hj
      have h := sub (show e j ∈ support w from fun he ↦ hj (by simp [lift,he]))
      simpa [mem_support,yj] using h)
    intro j hj
    obtain ⟨k,rfl⟩ := e.surjective j
    have h : k ∈ support (lift w) := eq.symm ▸ (show k ∈ support (f i) by
      simpa [mem_support,yj] using hj)
    simpa [lift,mem_support] using h
  refine ⟨y,⟨ky,ny,?_⟩,?_,?_⟩
  · intro w hw sub
    obtain ⟨j,hj⟩ : ∃ j, y j ≠ 0 := Function.ne_iff.mp ny
    refine ⟨w j / y j,sub_eq_zero.mp ?_⟩
    by_contra no
    exact minimal _ no ((kernel T).sub_mem hw ((kernel T).smul_mem _ ky))
      (DetectionProof.supp Set.Subset.rfl sub _) hj (sub_eq_zero.mpr (div_mul_cancel₀ _ hj).symm)
  · intro j hj
    obtain ⟨k,rfl⟩ := e.surjective j
    exact fun h ↦ hj (by rw [yj,(sign k).1 (by simp [lift,h]),Int.cast_zero])
  · intro j
    obtain ⟨k,rfl⟩ := e.surjective j
    rw [yj]
    have h : 0 ≤ (z (e k) : ℝ) * (f i k : ℝ) := (sign k).2
    exact_mod_cast h

/-- Two distinct pieces cannot overlap. A conformal circuit in the difference
of their indicators would be properly contained in one of them. -/
private theorem diagonalInvariance_aux_disjoint {T : Matrix (Fin m) Y ℤ} {x : Y → ℚ}
    (pieces : ∀ z, atom (kernel T) z → support z ⊆ support x →
      ∃ c : ℚ, c ≠ 0 ∧ ∀ j, z j ≠ 0 → c * z j = x j)
    {u v : Y → ℚ} (au : atom (kernel T) u) (av : atom (kernel T) v)
    (su : support u ⊆ support x) (sv : support v ⊆ support x)
    {j : Y} (uj : u j ≠ 0) (vj : v j ≠ 0) :
    support u ⊆ support v := by
  obtain ⟨a,na,ea⟩ := pieces _ au su
  obtain ⟨b,nb,eb⟩ := pieces _ av sv
  let w := a • u - b • v
  have wj : w j = 0 := sub_eq_zero.mpr ((ea j uj).trans (eb j vj).symm)
  suffices w = 0 by
    intro i hi zero
    have h : a * u i = b * v i := congrFun (sub_eq_zero.mp this) i
    exact mul_ne_zero na hi (h.trans (by rw [show v i = 0 from zero,mul_zero]))
  by_contra ne
  obtain ⟨z,hz,sz,sg⟩ := diagonalInvariance_aux_conformal
    ((kernel T).sub_mem ((kernel T).smul_mem a au.1) ((kernel T).smul_mem b av.1)) ne
  have zj : z j = 0 := by_contra fun h ↦ sz h wj
  have sw : support w ⊆ support x := by
    apply DetectionProof.supp sv
    intro i hi
    exact su (fun h ↦ hi (by simp [show u i = 0 from h]))
  obtain ⟨c,nc,ec⟩ := pieces z hz (sz.trans sw)
  have no {y : Y → ℚ} (ay : atom (kernel T) y) (yj : y j ≠ 0)
      (sub : support z ⊆ support y) : False := by
    obtain ⟨d,hd⟩ := ay.2.2 z hz.1 sub
    have e : d = 0 := (mul_eq_zero.mp ((congrFun hd j).symm.trans zj)).resolve_right yj
    exact hz.2.1 (by rw [hd,e,zero_smul])
  rcases lt_or_gt_of_ne nc with neg|pos
  · apply no av vj
    intro i zi vi
    have ui : u i ≠ 0 := fun h ↦ sz zi (by simp [h,show v i = 0 from vi])
    have ew : w i = c * z i := by
      simp [w,show v i = 0 from vi,ea i ui,ec i zi]
    have h : 0 ≤ w i * z i := sg i
    rw [ew,mul_assoc] at h
    exact (mul_neg_of_neg_of_pos neg (mul_self_pos.mpr zi)).not_ge h
  · apply no au uj
    intro i zi ui
    have vi : v i ≠ 0 := fun h ↦ sz zi (by simp [h,show u i = 0 from ui])
    have ew : w i = -(c * z i) := by
      simp [w,show u i = 0 from ui,eb i vi,ec i zi]
    have h : 0 ≤ w i * z i := sg i
    rw [ew,neg_mul,mul_assoc] at h
    exact (neg_neg_of_pos (mul_pos pos (mul_self_pos.mpr zi))).not_ge h

/-- Restricting a stacked circuit to a level set of the diagonal amounts to
keeping entire private pieces. This gives the hypothesis of cut stability. -/
private theorem diagonalInvariance_aux_level {T : Matrix (Fin m) Y ℤ}
    {H : RationalSpace Y} (sub : H ≤ kernel T)
    (pieces : ∀ x, atom H x → ∀ z, atom (kernel T) z → support z ⊆ support x →
      ∃ c : ℚ, c ≠ 0 ∧ ∀ j, z j ≠ 0 → c * z j = x j)
    {ψ : Y → ℚ} (hψ : ∀ x ∈ H, diagonal ψ *ᵥ x ∈ kernel T) (d : ℚ) :
    H ≤ inactive (kernel T) {i | ψ i = d} := by
  apply DetectionProof.of_atoms
  intro x hx
  by_contra no
  obtain ⟨z,hz,nz,sz⟩ := DetectionProof.inside (sub hx.1) no
  obtain ⟨⟨i,hi,zi⟩,⟨j,hj,zj⟩⟩ := cross hz nz
  let y := diagonal ψ *ᵥ x - d • x
  have ky : y ∈ kernel T :=
    (kernel T).sub_mem (hψ x hx.1) ((kernel T).smul_mem _ (sub hx.1))
  have yi : y i = 0 := by simp [y,mulVec_diagonal,show ψ i = d from hi]
  have yj : y j ≠ 0 := by
    simpa only [y,Pi.sub_apply,mulVec_diagonal,Pi.smul_apply,smul_eq_mul,← sub_mul]
      using mul_ne_zero (sub_ne_zero.mpr (show ψ j ≠ d from hj)) (show x j ≠ 0 from sz zj)
  obtain ⟨w,hw,nw,sw⟩ := DetectionProof.inside ky
    (show y ∉ LinearMap.ker (LinearMap.proj j : Form Y) from yj)
  have sx : support y ⊆ support x := by
    intro a ha zero
    exact ha (by simp [y,mulVec_diagonal,show x a = 0 from zero])
  exact sw (diagonalInvariance_aux_disjoint (pieces x hx) hz hw sz (sw.trans sx) zj nw zi) yi

private theorem diagonalInvariance_aux_stable {T : Matrix (Fin m) Y ℤ} {A : Matrix (Fin r) Y ℚ}
    (lk : linked (kernel T)) (ht : TU T) (hr : r ≤ 2)
    (hu : (fromBlocks (overQ T) 0 A (overQ (Approx.J r))).IsTotallyUnimodular)
    (readings : diagonalInvariance_aux_readings (kernel T) A)
    {ψ : Y → ℚ} (hψ : ∀ x ∈ ((overQ T).fromRows A).mulVecLin.ker, diagonal ψ *ᵥ x ∈ kernel T) :
    ∀ x ∈ ((overQ T).fromRows A).mulVecLin.ker,
      diagonal ψ *ᵥ x ∈ ((overQ T).fromRows A).mulVecLin.ker := by
  let H := ((overQ T).fromRows A).mulVecLin.ker
  have sub : H ≤ kernel T := fun _ hx ↦ (diagonalInvariance_aux_stack.mp hx).1
  have ut := uniformTU T ht
  rw [Cap.dual_rowSpace] at ut
  have pieces (x) (hx : atom H x) (z) (hz : atom (kernel T) z) (sz : support z ⊆ support x) :
      ∃ c : ℚ, c ≠ 0 ∧ ∀ j, z j ≠ 0 → c * z j = x j := by
    obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := Function.ne_iff.mp hz.2.1
    let c := x i / z i
    have nc : c ≠ 0 := div_ne_zero (sz hi) hi
    have ss : support (c • z) ⊆ support x := by
      intro j hj
      exact sz (fun h ↦ hj (by simp [show z j = 0 from h]))
    exact ⟨c,nc,fun j hj ↦ diagonalInvariance_aux_piece ut hu readings hx (hz.scale nc) ss
      (i := i) (mul_ne_zero nc hi) (div_mul_cancel₀ _ hi) j (mul_ne_zero nc hj)⟩
  obtain ⟨f,g,tri,eq⟩ := diagonalInvariance_aux_triangle (T := overQ T) hr readings
  have closed (d : ℚ) (x) (hx : x ∈ H) : {i | ψ i = d}.indicator x ∈ H := by
    have level := diagonalInvariance_aux_level sub pieces hψ d
    change H = silent (kernel T) f g at eq
    rw [eq] at level
    rcases stablePair lk tri level with all|keep
    · rcases lk _ (fun _ hz ↦ (all.ge hz).2) with e|e
      · rw [e,Set.indicator_empty]
        exact H.zero_mem
      · rwa [e,Set.indicator_univ]
    rw [eq] at hx ⊢
    exact keep x hx
  have le : H ≤ H.comap (diagonal ψ).mulVecLin := by
    apply DetectionProof.of_atoms
    intro x hx
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx.2.1
    obtain ⟨c,hc⟩ := hx.2.2 _ (closed (ψ i) x hx.1) (by
      intro j hj zero
      exact hj (by simp [Set.indicator,show x j = 0 from zero]))
    have one : c = 1 := by
      apply mul_right_cancel₀ hi
      exact (congrFun hc i).symm.trans (by simp)
    rw [one,one_smul] at hc
    have val : diagonal ψ *ᵥ x = ψ i • x := by
      funext j
      by_cases hj : ψ j = ψ i
      · simp [mulVec_diagonal,hj]
      have zero : x j = 0 := by simpa [hj] using (congrFun hc j).symm
      simp [mulVec_diagonal,zero]
    exact Submodule.mem_comap.mpr (show diagonal ψ *ᵥ x ∈ H by rw [val]; exact H.smul_mem _ hx.1)
  exact fun _ hx ↦ le hx

end

/-- Claim E.C (Diagonal invariance), in the proof of Lemma 10.8. Assume the
connected TU chart T with basis B, terminal rows A and full-row-rank stack
T̂ of that lemma. Every rational diagonal matrix sending row T into row T̂
also sends row T̂ into itself. Its diagonal entries ψ may include zeros. -/
theorem diagonalInvariance {Y : Type} [Fintype Y] {m r : ℕ} (T : Matrix (Fin m) Y ℚ)
    (B : Fin m ↪ Y) (A : Matrix (Fin r) Y ℚ) (hT : T.IsTotallyUnimodular)
    (hB : T.submatrix id B = 1) (hconn : (chartGraph T B).Connected)
    (hr : r ≤ 2) (hA : A.submatrix id B = 0)
    (hfull : LinearIndependent ℚ (T.fromRows A).row)
    (hTU : (Matrix.fromBlocks T 0 A (J r)).IsTotallyUnimodular)
    (ψ : Y → ℚ) (hψ : ∀ w ∈ rowQ T, w ᵥ* diagonal ψ ∈ rowQ (T.fromRows A)) :
    ∀ w ∈ rowQ (T.fromRows A), w ᵥ* diagonal ψ ∈ rowQ (T.fromRows A) := by
  obtain ⟨U,tu,rfl⟩ := Saturation.integral_of_rational_tu hT
  have hb : U.submatrix id B = 1 := by
    ext i j
    have h := congrArg (fun M ↦ M i j) hB
    simp only [submatrix_apply,id_eq,map_apply,Int.coe_castRingHom,Matrix.one_apply] at h ⊢
    by_cases he : i = j <;> simpa [he] using h
  obtain ⟨f,hf⟩ := diagonalInvariance_aux_ports r hr
  have hu : (fromBlocks (overQ U) 0 A (overQ (Approx.J r))).IsTotallyUnimodular := by
    rw [hf]
    convert hTU.submatrix id (Sum.map id f) using 1
    ext i j
    cases i <;> cases j <;> rfl
  have readings := diagonalInvariance_aux_terminal hr hu
  have lk := diagonalInvariance_aux_linked hb hconn
  let M := (overQ U).fromRows A
  have move (x) (hx : x ∈ M.mulVecLin.ker) : diagonal ψ *ᵥ x ∈ kernel U := by
    rw [← diagonalInvariance_aux_kernel] at hx
    change diagonal ψ *ᵥ x ∈ (overQ U).mulVecLin.ker
    rw [← diagonalInvariance_aux_kernel,Binary.mem_dual]
    intro w hw
    rw [dotProduct_mulVec]
    exact Binary.mem_dual.mp hx _ (hψ w hw)
  have stable := diagonalInvariance_aux_stable lk tu hr hu readings move
  intro w hw
  change w ᵥ* diagonal ψ ∈ rowQ M
  rw [← Binary.dual_dual (rowQ M),diagonalInvariance_aux_kernel,Binary.mem_dual]
  intro x hx
  rw [dotProduct_comm,← dotProduct_mulVec]
  have h := stable x hx
  rw [← diagonalInvariance_aux_kernel] at h
  exact Binary.mem_dual.mp h w hw

/-- Equation (E.2), pieces in Step 5 of the proof of Theorem 10.9. For any set Ξ
of marks and any mark ϑ on the path of a chord uv, the column splits into two
piece contributions and a root-path term at ϑ. The proof applies this identity
in all five charts with the same mark chosen in stage (ii). -/
theorem piecesOfChord {V Υ : Type} [Fintype V] [Fintype Υ] (F : LiftForest V Υ)
    (u v ϑ : V) (huv : u ≠ v) (Ξ : Set V) (hmark : ϑ ∈ Ξ)
    (hpath : ∃ P : (F.graph Set.univ).Path u v, ϑ ∈ P.val.support)
    (α : Υ → ℚ) (hα : ∀ t, Sign (α t)) (x y : ℚ) (hx : Sign x) (hy : Sign y) :
    Ψ α (x • F.τ u + y • F.τ v) =
      x • Ψ α (F.pathVector u ϑ) + y • Ψ α (F.pathVector v ϑ) + (x + y) • Ψ α (F.τ ϑ) := by
  funext t
  simp only [Ψ, LiftForest.pathVector, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

section

variable {V Υ : Type} (F : LiftForest V Υ)

/-- In any subforest, a walk to a vertex with no outgoing edge can be oriented
towards that vertex by cancelling backtracking steps. -/
private theorem contractedColumn_aux_up {D : Set Υ} {v o : V}
    (root : ∀ t ∈ D, F.child t ≠ o) (p : (F.graph D).Reachable v o) :
    Relation.ReflTransGen (fun a b ↦ ∃ t ∈ D, F.child t = a ∧ F.parent t = b) v o := by
  obtain ⟨w⟩ := p
  induction w with
  | nil => exact .refl
  | @cons a b c h _ ih =>
    specialize ih root
    rcases h.2 with h|⟨t,ht,et,pt⟩
    · exact ih.head h
    rcases ih.cases_head with rfl|⟨d,⟨s,hs,es,ps⟩,p⟩
    · exact (root t ht et).elim
    obtain rfl := F.uniqueParent (et.trans es.symm)
    rwa [← pt, ps]

private theorem contractedColumn_aux_edge {D : Set Υ} {t : Υ} (ht : t ∈ D) :
    (F.graph D).Adj (F.child t) (F.parent t) := by
  refine ⟨?_, .inl ⟨t,ht,rfl,rfl⟩⟩
  exact fun h ↦ (ne_of_lt (F.closer t)) (congrArg F.depth h.symm)

private theorem contractedColumn_aux_step (s t : Υ) :
    F.τ (F.child s) t = F.τ (F.parent s) t + if t = s then 1 else 0 := by
  unfold LiftForest.τ
  by_cases h : t = s
  · subst s
    have no : ¬ (F.graph {t}ᶜ).Reachable (F.parent t) (F.child t) := by
      intro p
      have path := contractedColumn_aux_up F (D := {t}ᶜ)
        (fun s hs he ↦ hs (F.uniqueParent he)) p
      have le : F.depth (F.child t) ≤ F.depth (F.parent t) := by
        generalize F.child t = a, F.parent t = b at path ⊢
        induction path with
        | refl => exact le_rfl
        | tail _ h ih =>
          obtain ⟨s,_,rfl,rfl⟩ := h
          exact (F.closer s).le.trans ih
      exact (F.closer t).not_ge le
    simp [no, SimpleGraph.Reachable.rfl]
  have e := (contractedColumn_aux_edge F (D := {t}ᶜ) (t := s) (Ne.symm h)).reachable
  have eq : (F.graph {t}ᶜ).Reachable (F.child s) (F.child t) ↔
      (F.graph {t}ᶜ).Reachable (F.parent s) (F.child t) :=
    ⟨e.symm.trans, e.trans⟩
  simp [eq, h]

/-- Contraction kills all omitted incidence columns. Sum along the root path. -/
private theorem contractedColumn_aux_incidence [Fintype Υ] (D : Set Υ)
    {u o : V} (ho : F.RootOf o u) (e : V → (F.graph Dᶜ).ConnectedComponent → ℚ)
    (he : ∀ v w, F.bar D v = F.bar D w → e v = e w) :
    ∑ t ∈ D.toFinset, F.τ u t • (e (F.child t) - e (F.parent t)) = e u - e o := by
  have path := contractedColumn_aux_up F (fun t _ ht ↦ ho.1 ⟨t,ht⟩) ho.2.symm
  have root := ho.1
  clear ho
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl =>
    have hz (t : Υ) : F.τ o t = 0 := by
      unfold LiftForest.τ
      apply ite_eq_right
      intro p
      have h := contractedColumn_aux_up F (D := {t}ᶜ)
        (fun s hs he ↦ hs (F.uniqueParent he)) p
      rcases h.cases_head with h|⟨v,⟨s,_,hs,_⟩,_⟩
      · exact root ⟨t,h.symm⟩
      · exact root ⟨s,hs⟩
    simp [hz]
  | head h _ ih =>
    obtain ⟨s,_,rfl,rfl⟩ := h
    simp only [contractedColumn_aux_step F s, add_smul, ite_smul, zero_smul, one_smul,
      Finset.sum_add_distrib, ih, Finset.sum_ite_eq', Set.mem_toFinset]
    split
    · abel
    next hs =>
      have eq := he _ _ (SimpleGraph.ConnectedComponent.sound
        (contractedColumn_aux_edge F (D := Dᶜ) (t := s) hs).reachable)
      rw [eq, add_zero]

end

/-- Equation (E.3), contracted column in Step 5(iii) of the proof of Theorem 10.9.
Take the signs in two charts containing the edge, with o the root at u. After
restricting the difference to Υθ, signing its rows by αᵢ and applying contracted
incidence, a chord has two endpoint terms. A leaving edge has just the first.
Here e w denotes the unit vector at the image of w after contraction. -/
theorem contractedColumn {V Υ : Type} [Fintype V] [Fintype Υ] (F : LiftForest V Υ)
    (u o : V) (ho : F.RootOf o u) (αᵢ αⱼ : Υ → ℚ)
    (hi : ∀ t, Sign (αᵢ t)) (hj : ∀ t, Sign (αⱼ t)) (θ : ℚ) (hθ : Sign θ)
    (xᵢ xⱼ : ℚ) (hxi : Sign xᵢ) (hxj : Sign xⱼ) :
    let Υθ := {t | αᵢ t = θ * αⱼ t}
    let e : V → (F.graph Υθᶜ).ConnectedComponent → ℚ := fun w ↦ Pi.single (F.bar Υθ w) 1
    (∀ v, v ≠ u → F.RootOf o v → ∀ yᵢ yⱼ, Sign yᵢ → Sign yⱼ →
      F.contracted Υθ αᵢ
        (Ψ αᵢ (xᵢ • F.τ u + yᵢ • F.τ v) - Ψ αⱼ (xⱼ • F.τ u + yⱼ • F.τ v)) =
        (xᵢ - θ * xⱼ) • (e u - e o) + (yᵢ - θ * yⱼ) • (e v - e o)) ∧
    F.contracted Υθ αᵢ (Ψ αᵢ (xᵢ • F.τ u) - Ψ αⱼ (xⱼ • F.τ u)) =
      (xᵢ - θ * xⱼ) • (e u - e o) := by
  intro D e
  have inc (w : V) (hw : F.RootOf o w) :=
    contractedColumn_aux_incidence F D hw e fun _ _ h ↦ congrArg (fun c ↦ Pi.single c (1 : ℚ)) h
  have coeff (t : Υ) (ht : t ∈ D) (x y : ℚ) :
      αᵢ t * (αᵢ t * x - αⱼ t * y) = x - θ * y := by
    have h : αᵢ t = θ * αⱼ t := ht
    rw [mul_sub, ← mul_assoc, ← mul_assoc (αᵢ t) (αⱼ t)]
    have h1 : αᵢ t * αᵢ t = 1 := by rcases hi t with H|H <;> rw [H] <;> norm_num
    have h2 : αᵢ t * αⱼ t = θ := by
      rw [h]
      rcases hj t with H|H <;> simp [H]
    rw [h1,h2,one_mul]
  constructor
  · intro v _ hv yᵢ yⱼ _ _
    rw [← inc u ho, ← inc v hv, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    simp only [Set.mem_toFinset] at ht
    simp only [Ψ, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, coeff t ht,
      smul_smul, ← add_smul]
    congr 1
    ring
  · rw [← inc u ho, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    simp only [Set.mem_toFinset] at ht
    simp only [Ψ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coeff t ht, smul_smul]
    congr 1
    ring

end GroupOptimization.DeltaModularIP
