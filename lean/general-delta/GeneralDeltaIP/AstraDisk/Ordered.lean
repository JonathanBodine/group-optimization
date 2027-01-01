import GeneralDeltaIP.AstraDisk.Thread

/-! # Inserting a single new block into a nonalternating linear order -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

namespace Book

variable {I J : Type} {k : I → J} {i j x y : I} {w : J} {A B C : List I}

def loc (A : List I) (x : I) := A.idxOf x

lemma loc_mem (m : i ∈ A) : loc A i < A.length := List.idxOf_lt_length_iff.mpr m

lemma loc_inj (m : i ∈ A) (e : loc A i = loc A j) : i = j := (List.idxOf_inj m).mp e

lemma loc_left (m : i ∈ A) : loc (A ++ B) i = loc A i :=
  List.idxOf_append_of_mem m

lemma loc_right (m : i ∉ A) : loc (A ++ B) i = A.length + loc B i :=
  List.idxOf_append_of_notMem m

lemma loc_single (m : i ∉ A) : loc (A ++ i :: B) i = A.length := by
  rw [loc_right m]
  simp [loc]

def Clear (k : I → J) (A : List I) :=
  ∀ i ∈ A, ∀ j ∈ A, ∀ x ∈ A, ∀ y ∈ A,
    loc A i < loc A j → loc A j < loc A x → loc A x < loc A y →
    k i = k x → k j = k y → k i = k j

def Close (k : I → J) (A : List I) (w : J) :=
  ∀ i ∈ A, ∀ j ∈ A, k i = w → k j = w → loc A i < loc A j → loc A j = loc A i + 1

structure Splice (A B C : List I) : Prop where
  fresh : ∀ i ∈ B, i ∉ A ++ C

lemma Splice.old (h : Splice A B C) (m : i ∈ A ++ C) :
    loc (A ++ B ++ C) i = loc (A ++ C) i ∧ loc (A ++ C) i < A.length ∨
    loc (A ++ B ++ C) i = loc (A ++ C) i + B.length ∧ A.length ≤ loc (A ++ C) i := by
  by_cases l : i ∈ A
  · left
    rw [List.append_assoc,loc_left l,loc_left l]
    exact ⟨rfl,loc_mem l⟩
  right
  have n : i ∉ B := fun g ↦ h.fresh i g m
  rw [List.append_assoc,loc_right l,loc_right l,loc_right n]
  omega

lemma Splice.ordered (h : Splice A B C) (m : i ∈ A ++ C) (n : j ∈ A ++ C)
    (lt : loc (A ++ B ++ C) i < loc (A ++ B ++ C) j) :
    loc (A ++ C) i < loc (A ++ C) j := by
  have := h.old m
  have := h.old n
  omega

lemma Splice.middle (h : Splice A B C) (m : i ∈ B) :
    A.length ≤ loc (A ++ B ++ C) i ∧ loc (A ++ B ++ C) i < A.length+B.length := by
  have n : i ∉ A := fun d ↦ h.fresh i m (List.mem_append_left _ d)
  rw [List.append_assoc,loc_right n,loc_left m]
  have := loc_mem m
  omega

lemma Splice.between (h : Splice A B C) (l : i ∈ B) (r : j ∈ B)
    (m : x ∈ A ++ B ++ C)
    (lt : loc (A ++ B ++ C) i < loc (A ++ B ++ C) x)
    (gt : loc (A ++ B ++ C) x < loc (A ++ B ++ C) j) : x ∈ B := by
  by_contra bad
  have n : x ∈ A ++ C := by simp only [List.mem_append] at *; tauto
  have := h.middle l
  have := h.middle r
  have := h.old n
  omega

lemma Splice.clear (h : Splice A B C) (c : Clear k (A ++ C))
    (new : ∀ z ∈ B, k z = w) (old : ∀ z ∈ A ++ C, k z ≠ w) :
    Clear k (A ++ B ++ C) := by
  have classify (z) (m : z ∈ A ++ B ++ C) : k z = w ∧ z ∈ B ∨ k z ≠ w ∧ z ∈ A ++ C := by
    by_cases r : z ∈ B
    · exact .inl ⟨new _ r,r⟩
    have e : z ∈ A ++ C := by simp only [List.mem_append] at *; tauto
    exact .inr ⟨old _ e,e⟩
  intro i hi j hj x hx y hy ij jx xy ix jy
  rcases classify _ hi with ⟨m,a⟩|⟨m,a⟩
  · rcases classify _ hx with ⟨_,b⟩|⟨n,b⟩
    · exact m.trans (new _ (h.between a b hj ij jx)).symm
    exact (n (ix.symm.trans m)).elim
  rcases classify _ hj with ⟨n,b⟩|⟨n,b⟩
  · rcases classify _ hy with ⟨_,d⟩|⟨k,d⟩
    · exact ix.trans ((new _ (h.between b d hx jx xy)).trans n.symm)
    exact (k (jy.symm.trans n)).elim
  obtain ⟨_,u⟩ := (classify _ hx).resolve_left (fun r ↦ m (ix.trans r.1))
  obtain ⟨_,v⟩ := (classify _ hy).resolve_left (fun r ↦ n (jy.trans r.1))
  exact c _ a _ b _ u _ v (h.ordered a b ij) (h.ordered b u jx) (h.ordered u v xy) ix jy

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
