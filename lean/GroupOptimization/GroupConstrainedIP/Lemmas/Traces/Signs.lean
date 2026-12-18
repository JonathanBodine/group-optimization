import GroupOptimization.GroupConstrainedIP.Lemmas.Traces.Data
import GroupOptimization.TU.NetworkMatrices
noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Traces
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine StarRefinement Assembly Signed Circuits
open scoped Classical

variable {I : Type} [Fintype I] {e : ℕ}

/-- The column signing form of total unimodularity. -/
def SignedSums (A : Matrix I (Fin e) ℤ) : Prop :=
  ∀ s : Finset (Fin e), ∃ w : Vec ℤ e, (∀ j, |w j| = if j ∈ s then 1 else 0) ∧
    ∀ i, |(A *ᵥ w) i| ≤ 1

theorem by_signs (A : Matrix I (Fin e) ℤ) : TotallyUnimodular A ↔ SignedSums A := by
  let ρ := Fintype.equivFin I
  let M := A.submatrix ρ.symm id
  constructor
  · intro h s
    obtain ⟨p,hp,H⟩ := (ghouilaHouri _ _ M).1.mp (h.submatrix _ _) s
    let w (j : Fin e) : ℤ := (if j ∈ p then 1 else 0) - (if j ∈ s \ p then 1 else 0)
    refine ⟨w,?_,?_⟩
    · intro j
      by_cases h' : j ∈ p
      · simp [w,h',hp h']
      · by_cases t : j ∈ s <;> simp [w,h',t]
    intro i
    have hi := H (ρ i)
    simp only [M,submatrix_apply,Equiv.symm_apply_apply,id_eq] at hi
    simp [mulVec,dotProduct,w,mul_sub,Finset.sum_sub_distrib,mul_ite,-Finset.mem_sdiff]
    rcases hi with h'|h'|h' <;> simp [h']
  · intro h
    have hh : TotallyUnimodular M := by
      apply (ghouilaHouri _ _ M).1.mpr
      intro s
      obtain ⟨w,hw,bw⟩ := h s
      let p := s.filter (fun j ↦ w j = 1)
      refine ⟨p,Finset.filter_subset ..,fun i ↦ ?_⟩
      have we (j) : w j = (if j ∈ p then 1 else 0) - (if j ∈ s \ p then 1 else 0) := by
        have t := hw j
        by_cases m : j ∈ s
        · rw [ite_eq_left m] at t
          rcases eq_or_eq_neg_of_abs_eq t with q|q <;> simp [p,m,q]
        · simp [m] at t
          simp [m,p,t]
      have hi := abs_le.mp (bw (ρ.symm i))
      simp only [M,submatrix_apply,id_eq,Ternary]
      simp [mulVec,dotProduct,we,mul_sub,Finset.sum_sub_distrib,mul_ite,-Finset.mem_sdiff] at hi
      omega
    convert hh.submatrix ρ id using 1
    ext i j
    simp [M]

variable {n b k : ℕ} (S : SignedTree n b k) (u : Fin b)

def UniformSign (w : Fin (S.cols u) → ℤ) (j : Fin k) :=
  ∀ a ∈ (S.slot u j).uses, ∀ b ∈ (S.slot u j).uses, w a ≠ 0 → w b ≠ 0 → w a = w b

theorem few (j : Fin k) (s : Finset (Fin (S.cols u)))
    (h : ¬Set.Subsingleton {i | i ∈ (S.slot u j).uses ∧ i ∈ s}) :
    ¬(S.slot u j).short ∧ Set.Subsingleton {i | i ∈ (S.slot u j).uses ∧ i ∉ s} := by
  cases z : S.slot u j with
  | empty => exact (h (by simp [z,Slot.uses])).elim
  | single t => exact (h (by
      intro i hi a ha
      simp [z,Slot.uses] at hi ha
      exact hi.1.trans ha.1.symm)).elim
  | triple f =>
    refine ⟨id,?_⟩
    simp only [z,Slot.uses,Set.Subsingleton,Set.mem_ofPred_eq,Set.mem_range] at h ⊢
    push Not at h
    obtain ⟨x,⟨⟨i,rfl⟩,hx⟩,y,⟨⟨a,rfl⟩,hy⟩,hne⟩ := h
    rintro _ ⟨⟨c,rfl⟩,hc⟩ _ ⟨⟨d,rfl⟩,hd⟩
    have ac : a ≠ c := fun t ↦ hc (t ▸ hy)
    have ad : a ≠ d := fun t ↦ hd (t ▸ hy)
    have ic : i ≠ c := fun t ↦ hc (t ▸ hx)
    have id' : i ≠ d := fun t ↦ hd (t ▸ hx)
    have ia : i ≠ a := fun t ↦ hne (congrArg f t)
    exact congrArg f (by omega)

/-- If a triple has at least two selected positions, complement the selection there.
After signing the complement, add a constant supported on that triple. This preserves
the old matrix product and gives the selected positions a common sign. -/
theorem coherent (V : S.Valid) (A : Matrix I (Fin (S.cols u)) ℤ)
    (hA : TotallyUnimodular A)
    (H : ∀ x, A *ᵥ x = 0 ↔ Kernel (S.display u) x)
    (T : Finset (Fin k)) (s : Finset (Fin (S.cols u))) :
    ∃ w : Fin (S.cols u) → ℤ, (∀ i, |w i| = if i ∈ s then 1 else 0) ∧
      (∀ i, |(A *ᵥ w) i| ≤ 1) ∧ ∀ j ∈ T, UniformSign S u w j := by
  induction T using Finset.induction_on generalizing s with
  | empty =>
    obtain ⟨w,h,t⟩ := (by_signs A).mp hA s
    exact ⟨w,h,t,by simp⟩
  | @insert j T hj ih =>
    let L := (S.slot u j).uses
    by_cases hl : Set.Subsingleton {i | i ∈ L ∧ i ∈ s}
    · obtain ⟨w,h,t,hc⟩ := ih s
      refine ⟨w,h,t,?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · have mem (i) (hi : w i ≠ 0) : i ∈ s := by
          by_contra he
          exact hi (abs_eq_zero.mp (by simpa [he] using h i))
        intro i hi o ho ni no
        exact congrArg w (hl (x := i) (y := o) ⟨hi,mem _ ni⟩ ⟨ho,mem _ no⟩)
      exact hc a ha
    obtain ⟨ns,hm⟩ := few S u j s hl
    let s' := Finset.univ.filter fun i ↦ if i ∈ L then i ∉ s else i ∈ s
    obtain ⟨w,h,t,hc⟩ := ih s'
    obtain ⟨d,hd,hmiss⟩ : ∃ d : ℤ, |d| = 1 ∧ ∀ i ∈ L, i ∉ s → w i + d = 0 := by
      by_cases ho : ∃ a ∈ L, a ∉ s
      · obtain ⟨a,ha,na⟩ := ho
        refine ⟨-w a,by simpa [s',ha,na] using h a,?_⟩
        intro i hi ni
        rw [show i = a from hm ⟨hi,ni⟩ ⟨ha,na⟩,add_neg_cancel]
      exact ⟨1,by simp,fun a ha na ↦ (ho ⟨a,ha,na⟩).elim⟩
    let v := fun i ↦ if i ∈ L then d else 0
    have kv : A *ᵥ v = 0 := by
      apply (H _).mpr
      apply ((V.line u j ns).1 v (fun i hi ↦ by simp [v,show i ∉ L from hi])).mpr
      intro i hi a ha
      simp [v,L,hi,ha]
    have on (i) (hi : i ∈ L) : (w+v) i = if i ∈ s then d else 0 := by
      by_cases mem : i ∈ s
      · have z : w i = 0 := by simpa [s',hi,mem] using h i
        simp [v,z,hi,mem]
      simpa [v,hi,mem] using hmiss i hi mem
    refine ⟨w+v,?_,by simpa [mulVec_add,kv] using t,?_⟩
    · intro i
      by_cases hi : i ∈ L
      · rw [on i hi]
        split <;> simp [hd]
      simpa [s',v,hi] using h i
    intro a ha i hi o ho ni no
    rcases Finset.mem_insert.mp ha with rfl|ha
    · rw [on _ hi] at ni ⊢
      rw [on _ ho] at no ⊢
      split_ifs <;> first | rfl | simp_all
    · have off : ∀ x ∈ (S.slot u a).uses, (w+v) x = w x := fun x hx ↦ by
        simp [v,L,V.apart u a j (by rintro rfl; contradiction) x hx]
      rw [off i hi] at ni ⊢
      rw [off o ho] at no ⊢
      exact hc _ ha i hi o ho ni no

end GroupOptimization.GroupConstrainedIP.Traces
