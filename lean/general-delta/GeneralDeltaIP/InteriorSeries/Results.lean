import GeneralDeltaChallenges.InteriorLift
import GeneralDeltaIP.GridRead.Results
import GeneralDeltaIP.Replication.Read

/-! # Keeping pins whose lifts duplicate a marked coordinate -/

namespace GroupOptimization.GeneralDeltaIP.Interior

open Binary Relations Function Grid Matrix Replication
open scoped Classical

variable {E I : Type} [Fintype E] [Fintype I] {U : Space E} {P S : Set E}

private theorem of_lifts {x : P → Bits E} {w : Bits S}
    (mem : ∀ j, x j ∈ U) (pin : ∀ j : P, Set.EqOn (x j) (Pi.single j.val 1) P)
    (lifts : ∀ j, restrictCoords _ S (x j) ⬝ᵥ w = 0)
    (base : ∀ y ∈ U, (∀ i ∈ P, y i = 0) → restrictCoords _ S y ⬝ᵥ w = 0) :
    w ∈ dual (project U S) := by
  refine mem_dual.mpr fun z hz ↦ ?_
  obtain ⟨y,hy,rfl⟩ := mem_project.mp hz
  let v := ∑ j : P, y j.val • x j
  have hv : v ∈ U := U.sum_mem fun j _ ↦ U.smul_mem _ (mem j)
  have eq (i : P) : v i = y i := by
    unfold v
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simp [pin i i.property]
    · intro j _ ne
      simp [pin j i.property,Pi.single_eq_of_ne (mt Subtype.ext ne.symm)]
    · simp
  have zero := base (y - v) (U.sub_mem hy hv) (fun i hi ↦ sub_eq_zero.mpr (eq ⟨i,hi⟩).symm)
  rw [map_sub,sub_dotProduct,sub_eq_zero] at zero
  rw [zero]
  simp [v,map_sum,sum_dotProduct,smul_dotProduct,lifts]

theorem seriesOfUnits : SeriesOfUnits := by
  intro E I _ _ U P f inj off units
  choose x mem pin shape using fun j : P ↦ units j.val j.property
  let L : Set P := {j | x j ∘ f ≠ 0}
  have exists_label (j : L) : ∃ i, x j.val ∘ f = Pi.single i 1 :=
    (shape j.val).resolve_left j.property
  choose label marked using exists_label
  let h : I ⊕ L → E := Sum.elim f (fun j ↦ j.val.val)
  have hi : Injective h := by
    rintro (i|j) (k|l) eq
    · exact congrArg Sum.inl (inj eq)
    · exact (off i ((show f i = l.val.val from eq).symm ▸ l.val.property)).elim
    · exact (off k ((show j.val.val = f k from eq) ▸ j.val.property)).elim
    · exact congrArg Sum.inr (Subtype.ext (Subtype.ext eq))
  let S := Set.range h
  let _ : Fintype S := (fun s : Set E ↦ (inferInstance : Fintype s)) S
  let e : I ⊕ L ≃ S := Equiv.ofInjective h hi
  let g (i : I) := e (.inl i)
  let q (j : L) := e (.inr j)
  let r : S → I := Sum.elim id label ∘ e.symm
  have left (i) : r (g i) = i := by simp [r,g]
  have right (j) : r (q j) = label j := by simp [r,q]
  refine ⟨S,r,fun i ↦ ⟨g i,left i⟩,?_⟩
  have dot (y : Bits E) (w : Bits S) :
      restrictCoords _ S y ⬝ᵥ w =
        (y ∘ f) ⬝ᵥ (w ∘ g) + (fun j : L ↦ y j.val.val) ⬝ᵥ (w ∘ q) := by
    rw [dotProduct,← e.sum_comp,Fintype.sum_sum_type]
    rfl
  have base (y : Bits E) (zero : ∀ i ∈ P, y i = 0) (w : Bits S) :
      restrictCoords _ S y ⬝ᵥ w = (y ∘ f) ⬝ᵥ (w ∘ g) := by
    rw [dot,show (fun j : L ↦ y j.val.val) = 0 from funext fun j ↦ zero _ j.val.property,
        zero_dotProduct,add_zero]
  have lift (j : L) (w : Bits S) :
      restrictCoords _ S (x j.val) ⬝ᵥ w = w (g (label j)) + w (q j) := by
    have unit : (fun l : L ↦ x j.val l.val.val) = Pi.single j 1 := by
      funext l
      rw [pin j.val l.val.property]
      by_cases eq : l = j
      · subst l; simp
      simp [eq,Pi.single_eq_of_ne (show l.val.val ≠ j.val.val from
        fun h ↦ eq (Subtype.ext (Subtype.ext h)))]
    rw [dot,marked,unit,single_dotProduct,single_dotProduct,one_mul,one_mul]
    rfl
  apply le_antisymm
  · intro w hw
    refine mem_copies.mpr ⟨w ∘ g,mem_dual.mpr ?_,?_⟩
    · intro z hz
      obtain ⟨y,hy,zero,rfl⟩ := mem_pinRead.mp hz
      rw [← base y zero w]
      exact mem_dual.mp hw _ (mem_project.mpr ⟨y,hy,rfl⟩)
    funext s
    obtain ⟨i|j,rfl⟩ := e.surjective s
    · exact congrArg (w ∘ g) (left i)
    have orth := mem_dual.mp hw _ (mem_project.mpr ⟨_,mem j.val,rfl⟩)
    rw [lift] at orth
    change w (g (r (q j))) = w (q j)
    rw [right]
    exact add_right_cancel (orth.trans (CharTwo.add_self_eq_zero _).symm)
  intro w hw
  obtain ⟨t,ht,rfl⟩ := mem_copies.mp hw
  apply of_lifts mem pin
  · intro j
    by_cases hj : j ∈ L
    · rw [lift ⟨j,hj⟩,read_apply,read_apply,left,right,CharTwo.add_self_eq_zero]
    have zero : x j ∘ f = 0 := by_contra hj
    have gone : (fun l : L ↦ x j l.val.val) = 0 := by
      funext l
      rw [pin j l.val.property,Pi.single_eq_of_ne]
      · rfl
      · intro eq
        exact hj ((show l.val = j from Subtype.ext eq) ▸ l.property)
    rw [dot,zero,gone,zero_dotProduct,zero_dotProduct,add_zero]
  intro y hy zero
  rw [base y zero,show read (ZMod 2) r t ∘ g = t by funext i; simp [left]]
  exact mem_dual.mp ht _ (mem_pinRead.mpr ⟨_,hy,zero,rfl⟩)

end GroupOptimization.GeneralDeltaIP.Interior
