import GeneralDeltaChallenges.TerminalStage
import GeneralDeltaIP.GroupLiteral.Basic

/-! # A linear space of pair words uses at most three vertices

Fix a nonzero pair with ends a and b. A word vanishing at both ends
must vanish everywhere, since adding it to the pair still has weight
at most two. Thus the words vanishing at a have at most one nonzero
member, and this member uses b.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Relations Function
open scoped Classical

variable {V : Type} [Fintype V]

omit [Fintype V] in
private theorem small {z : Bits V} (h : Simple z) : (support z).ncard ≤ 2 := by
  rcases h with rfl|⟨a,b,rfl⟩
  · simp
  by_cases ne : a = b
  · simp [ne,self_pair]
  rw [support_pair ne,Set.ncard_pair ne]

theorem simple_support (U : Space V) (h : ∀ x ∈ U, Simple x) :
    ∃ W : Set V, Nat.card W ≤ 3 ∧ ∀ x ∈ U, support x ⊆ W := by
  by_cases bot : U = ⊥
  · exact ⟨∅,by simp,by simp [bot]⟩
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot bot
  obtain ⟨a,b,rfl⟩ := (h x hx).resolve_left nz
  have ne : a ≠ b := by rintro rfl; exact nz (self_pair _)
  have kill (z : Bits V) (hz : z ∈ U) (ha : z a = 0) (hb : z b = 0) : z = 0 := by
    have sub : support (pair a b) ⊆ support (z + pair a b) := by
      rw [support_pair ne]
      rintro i (rfl|rfl)
      · simp [mem_support,ha,pair,ne]
      · simp [mem_support,hb,pair,ne.symm]
    have le := small (h _ (U.add_mem hz hx))
    have eq : support (pair a b) = support (z + pair a b) :=
      Set.eq_of_subset_of_ncard_le sub (by rwa [support_pair ne,Set.ncard_pair ne])
    exact add_right_cancel ((bits_equal eq).symm.trans (zero_add _).symm)
  have aux : ∃ W : Set V, W.ncard ≤ 2 ∧ b ∈ W ∧
      ∀ z ∈ U, z a = 0 → support z ⊆ W := by
    by_cases ex : ∃ y ∈ U, y a = 0 ∧ y b ≠ 0
    · obtain ⟨y,hy,ya,yb⟩ := ex
      refine ⟨support y,small (h _ hy),yb,?_⟩
      intro z hz za
      by_cases zb : z b = 0
      · simp [kill z hz za zb]
      have eq : z = y := sub_eq_zero.mp (kill _ (U.sub_mem hz hy)
        (by simp [za,ya]) (by simp [nz_one zb,nz_one yb]))
      rw [eq]
    refine ⟨{b},by simp,Set.mem_singleton _,?_⟩
    intro z hz za
    have zb := not_ne_iff.mp fun nz ↦ ex ⟨z,hz,za,nz⟩
    simp [kill z hz za zb]
  obtain ⟨W,bound,bw,sub⟩ := aux
  refine ⟨insert a W,?_,?_⟩
  · rw [Nat.card_coe_set_eq]
    exact (Set.ncard_insert_le ..).trans (Nat.add_le_add_right bound 1)
  intro z hz
  have supported := sub _ (U.sub_mem hz (U.smul_mem (z a) hx))
    (by simp [pair,ne])
  intro i hi
  by_contra miss
  have ia : i ≠ a := fun e ↦ miss (.inl e)
  have ib : i ≠ b := fun e ↦ miss (.inr (e.symm ▸ bw))
  apply miss
  apply Or.inr
  apply supported
  simpa [mem_support,pair,ia,ib] using hi

end GroupOptimization.GeneralDeltaIP.Terminal
