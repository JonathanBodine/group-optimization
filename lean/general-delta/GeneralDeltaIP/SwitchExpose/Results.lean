import GeneralDeltaChallenges.SwitchExposure
import GeneralDeltaIP.GridRead.Results
import GeneralDeltaIP.MarkDualPanel.Results
import GeneralDeltaIP.TableEquations.Results

/-! # Reading the pivot equations as extra outputs of a potential display -/

namespace GroupOptimization.GeneralDeltaIP.Switch

open Function Matrix Relations Replication PotentialTable TableEdit Binary Wing
open scoped Classical

variable {F V I : Type} {T : Relations.Rel F V} {H : Set (F ⊕ V)}
  {p : I → F} {f : Chart I (F ⊕ V)}

private theorem off_pins (h : charted T H p f) (i : I ⊕ V) : Sum.map p id i ∉ H := by
  intro hit
  cases i with
  | inr v =>
    obtain ⟨j,eq⟩ := h.1 hit
    exact Sum.inl_ne_inr eq
  | inl i =>
    have mem : entry f i ∈ Block.center T H := h.2.2.2 ▸ LinearMap.mem_range_self f _
    have zero := (mem_center_iff.mp mem).2 _ hit
    have one : entry f i (Sum.inl (p i)) = 1 :=
      (h.2.2.1 (Pi.single i 1) i).trans (Pi.single_eq_same i 1)
    exact one_ne_zero (one.symm.trans zero)

/-- After retaining the pivots and vertices, the dual equations determine
every pivot output uniquely from the vertex potentials. -/
private theorem pivot_dual [Fintype V] [Fintype I] (h : charted T H p f)
    (w : Bits I) (u : Bits V) :
    Sum.elim w u ∈ dual (copies (Block.center T H) (Sum.map p id)) ↔
      w = applyRows (rows f) u := by
  rw [elim_dual,← h.2.2.2]
  have left (x : Bits I) :
      phys I V (read (ZMod 2) (Sum.map p id) (f x)) = x := funext (h.2.2.1 x)
  constructor
  · intro eq
    funext i
    have test := eq _ (mem_copies.mpr ⟨_,LinearMap.mem_range_self f (Pi.single i 1),rfl⟩)
    rw [left,single_dotProduct,one_mul] at test
    exact test
  rintro rfl _ ⟨_,⟨x,rfl⟩,rfl⟩
  rw [left]
  change x ⬝ᵥ applyRows (rows f) u = marks F V (f x) ⬝ᵥ u
  have decomp : f x = ∑ i, x i • entry f i := by
    have eq : x = ∑ i, x i • (Pi.single i 1 : Bits I) := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    exact (congrArg f eq).trans (by simp only [map_sum,map_smul,entry])
  rw [decomp,map_sum,sum_dotProduct]
  simp only [map_smul,smul_dotProduct,smul_eq_mul]
  rfl

theorem expose : Expose := by
  intro F V E I _ _ _ _ a z T H p f h
  let k : I ⊕ V → F ⊕ V := Sum.map p id
  let D := (H ∪ Set.range k)ᶜ
  let P : Set (F ⊕ E) := Sum.inl '' (Sum.inl ⁻¹' D)
  let l : E ⊕ I → F ⊕ E := Sum.elim Sum.inr (Sum.inl ∘ p)
  have inj : Injective l := by
    rintro (e|i) (d|j) eq
    · exact congrArg Sum.inl (Sum.inr.inj eq)
    · exact (Sum.inr_ne_inl eq).elim
    · exact (Sum.inl_ne_inr eq).elim
    exact congrArg Sum.inr (h.2.1 (Sum.inl.inj eq))
  have off (i) : l i ∉ P := by
    rintro ⟨j,hj,eq⟩
    cases i with
    | inl e => exact Sum.inl_ne_inr eq
    | inr i => exact hj (.inr ⟨.inl i,congrArg Sum.inl (Sum.inl.inj eq).symm⟩)
  have duality : dual (copies (Block.center T H) k) = copies (Block.center (dual T) D) k :=
    Mark.PanelDuality.dual_copies (h.2.1.sumMap injective_id) (off_pins h)
  refine (Grid.readMinor _ _).mpr ⟨P,l,inj,off,?_⟩
  ext y
  rw [Grid.mem_pinRead]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,pin,rfl⟩
    have mem : x ∈ Block.center (dual T) D := by
      refine mem_center_iff.mpr ⟨hx,?_⟩
      rintro (i|v) hi
      · exact pin _ ⟨i,hi,rfl⟩
      exact (hi (.inr ⟨.inr v,rfl⟩)).elim
    have test : Sum.elim (phys F V x ∘ p) (marks F V x) ∈ dual (copies (Block.center T H) k) := by
      rw [duality]
      exact mem_copies.mpr ⟨x,mem,by funext i; cases i <;> rfl⟩
    have eq := (pivot_dual h _ _).mp test
    refine ⟨marks F V x,?_⟩
    funext i
    cases i with
    | inl e => rfl
    | inr j => exact (congrFun eq j).symm
  rintro ⟨u,rfl⟩
  have test := (pivot_dual h (applyRows (rows f) u) u).mpr rfl
  rw [duality] at test
  obtain ⟨x,hx,eq⟩ := mem_copies.mp test
  obtain ⟨mem,pin⟩ := mem_center_iff.mp hx
  refine ⟨_,⟨x,mem,rfl⟩,?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact pin _ hi
  have same : marks F V x = u := funext fun v ↦ congrFun eq (.inr v)
  funext i
  cases i with
  | inl e => exact congrFun (congrArg (Subdivision.diff (ZMod 2) a z) same) e
  | inr j => exact congrFun eq (.inl j)

end GroupOptimization.GeneralDeltaIP.Switch
