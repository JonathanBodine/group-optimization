import GeneralDeltaChallenges.FlowRestrict
import GeneralDeltaIP.FlowRepair.Basic
import GeneralDeltaIP.FlowFixed.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Limit

variable {G : Type} [AddCommGroup G] {g n r D : ℕ} {J : Instance G}


structure Rule (J : Instance G) where
  F : Finset (Fin J.s)
  U : Fin J.s → Finset (Fin 3)
  π : Fin J.n → G
  σ : G
  T : ℚ

def bound (g D : ℕ) := Fintype.card ((Fin 3 → Fin (2*D+1)) × Fin g)

def level (T : ℚ) (k : ℕ) := T / 2^k

theorem anti {T : ℚ} (pos : 0 < T) : Antitone (level T) :=
  fun _ _ h ↦ div_le_div_of_nonneg_left pos.le (by positivity)
    (pow_le_pow_right₀ (by norm_num) h)

theorem gap {α : Type} (A : Finset α) (w : α → ℚ) (T : ℚ) (pos : 0 < T)
    {m : ℕ} (size : A.card ≤ m) :
    ∃ k : Fin (m+1), ∀ x ∈ A, w x ≤ 2*level T k → w x ≤ level T k := by
  by_contra! bad
  choose a mem le gt using bad
  have ne (i j : Fin (m+1)) (lt : i < j) : a i ≠ a j := by
    intro eq
    have d : 2*level T j ≤ level T i := by
      have := anti pos (show i.val+1 ≤ j.val from lt)
      have e : 2*level T (i.val+1) = level T i.val := by unfold level; rw [pow_succ]; field_simp
      linarith
    exact (gt i).not_ge (eq.symm ▸ (le j).trans d)
  have inj : Function.Injective a := fun i j eq ↦
    le_antisymm (not_lt.mp fun h ↦ ne j i h eq.symm) (not_lt.mp fun h ↦ ne i j h eq)
  have hi := card_le_card (show univ.image a ⊆ A from image_subset_iff.mpr fun i _ ↦ mem i)
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at hi
  omega

variable (e : Fin g ≃ G) (D : ℕ) (C : Rule J) (i : Fin J.s)

def box := univ.filter fun j ↦
  (∀ k, |J.move i j k| ≤ (D : ℤ)) ∧ ∀ k ∉ C.U i, J.move i j k = 0

omit [AddCommGroup G] in
include e in
theorem count : (box D C i).card ≤ bound g D := by
  let code (j : ↥(box D C i)) : (Fin 3 → Fin (2*D+1)) × Fin g :=
    (fun k ↦ ⟨(J.move i j k + D).toNat,by
      have := abs_le.mp ((mem_filter.mp j.2).2.1 k)
      omega⟩,e.symm ((J.T i).h j))
  have inj : Function.Injective code := by
    intro u v eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    apply Subtype.ext
    apply (J.T i).distinct
    refine Prod.ext ?_ (e.symm.injective b)
    change (J.T i).q u = (J.T i).q v
    funext k
    have p := abs_le.mp ((mem_filter.mp u.2).2.1 k)
    have q := abs_le.mp ((mem_filter.mp v.2).2.1 k)
    have h : (J.move i u k + D).toNat = (J.move i v k + D).toNat :=
      congrArg Fin.val (congrFun a k)
    simp only [Instance.move,Pi.sub_apply] at p q h
    omega
  simpa [bound] using Fintype.card_le_of_injective code inj

variable (pos : 0 < C.T)

def key := pick (gap (box D C i) (fun j ↦ (J.weight i j : ℚ)) C.T pos (count e D C i))
def cut := level C.T (key e D C i pos)
def kept := univ.filter fun j ↦ j = J.x i ∨
  i ∈ C.F ∧ (J.weight i (J.x i) : ℚ) ≤ cut e D C i pos ∧
    j ∈ box D C i ∧ (J.weight i j : ℚ) ≤ cut e D C i pos

omit [AddCommGroup G] in
theorem base : J.x i ∈ kept e D C i pos := mem_filter.mpr ⟨mem_univ _,.inl rfl⟩

omit [AddCommGroup G] in
theorem inside {j} (h : j ∈ kept e D C i pos) : j ∈ box D C i := by
  rcases (mem_filter.mp h).2 with eq | h
  · subst j; simp [box]
  exact h.2.2.1

omit [AddCommGroup G] in
theorem high : cut e D C i pos ≤ C.T :=
  (anti pos (Nat.zero_le _)).trans (by simp [level])

omit [AddCommGroup G] in
theorem low : C.T / ((2^bound g D : ℕ) : ℚ) ≤ cut e D C i pos := by
  push_cast
  exact anti pos (Nat.le_of_lt_succ (key e D C i pos).isLt)

end Limit

end GroupOptimization.GeneralDeltaIP.Flow.Tables
