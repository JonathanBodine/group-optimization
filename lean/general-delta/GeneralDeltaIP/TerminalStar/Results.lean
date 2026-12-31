import GeneralDeltaChallenges.TerminalAmbient
import GeneralDeltaIP.GroupLiteral.Basic
import GeneralDeltaIP.CellOrder.Parity

/-! # A family of intersecting pairs of rank at least three is a star

A pair avoiding one endpoint of a fixed pair must use the other.
If both endpoints can be avoided, the three resulting pairs form a
triangle. Every pair meeting all three is supported on that triangle.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Relations Module Function
open scoped Classical

namespace Star

variable {M : Type} {a b : M} {x : Bits M}

theorem end_at (h : Simple x) (ha : a ∈ support x) : ∃ c, x = pair c a := by
  rcases h with rfl|⟨u,v,rfl⟩
  · exact (ha rfl).elim
  rcases mem_pair.mp ha with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact ⟨v,add_comm ..⟩
  exact ⟨u,rfl⟩

theorem meets [Fintype M] (ne : a ≠ b) (nz : x ≠ 0) (h : Simple (x + pair a b)) :
    a ∈ support x ∨ b ∈ support x := by
  by_contra! avoid
  have za : x a = 0 := not_ne_iff.mp avoid.1
  have zb : x b = 0 := not_ne_iff.mp avoid.2
  have sub : support (pair a b) ⊆ support (x + pair a b) := by
    rw [support_pair ne]
    rintro i (rfl|rfl)
    · simp [mem_support,za,pair,ne]
    · simp [mem_support,zb,pair,ne.symm]
  have le : (support (x + pair a b)).ncard ≤ 2 := by
    rcases h with eq|⟨u,v,eq⟩
    · simp [eq]
    by_cases uv : u = v
    · simp [eq,uv,self_pair]
    rw [eq,support_pair uv,Set.ncard_pair uv]
  have eq := Set.eq_of_subset_of_ncard_le sub (by rwa [support_pair ne,Set.ncard_pair ne])
  exact nz (add_right_cancel ((bits_equal eq).symm.trans (zero_add _).symm))

theorem rank_le [Fintype M] {D : Set (Bits M)} (one : ∀ x ∈ D, Simple x)
    (S : Set M) (size : S.ncard ≤ 3) (sub : ∀ x ∈ D, support x ⊆ S) :
    finrank (ZMod 2) (lin D) ≤ 2 := by
  have bound : lin D ≤ Pair.onSet (even M) S := by
    apply Submodule.span_le.mpr
    intro x hx
    refine Pair.mem_onSet.mpr ⟨LinearMap.mem_ker.mpr ?_,sub x hx⟩
    rcases one x hx with rfl|⟨u,v,rfl⟩
    · exact map_zero _
    exact parity_pair_zero.mpr (by simp)
  refine (Submodule.finrank_mono bound).trans
    (((Pair.supported_onSet (even M) S).finrank_even_le ?_).trans ?_)
  · intro x hx
    have hz : parity Set.univ x = 0 := LinearMap.mem_ker.mp (Pair.mem_onSet.mp hx).1
    simpa [parity] using hz
  rw [Nat.card_coe_set_eq]
  omega

end Star

theorem star {M : Type} [Fintype M] (D : Set (Bits M)) (one : ∀ x ∈ D, Simple x)
    (two : ∀ x ∈ D, ∀ y ∈ D, Simple (x+y)) (big : 3 ≤ finrank (ZMod 2) (lin D)) :
    ∃ c : M, ∀ x ∈ D, ∃ a, x = pair a c := by
  have exists_pair : ∃ x ∈ D, x ≠ 0 := by
    by_contra! zero
    have low := Star.rank_le one ∅ (by simp) (fun x hx ↦ by simp [zero x hx])
    omega
  obtain ⟨x,hx,nz⟩ := exists_pair
  obtain ⟨a,b,rfl⟩ := (one x hx).resolve_left nz
  have ab : a ≠ b := by rintro rfl; exact nz (self_pair _)
  by_contra! fail
  have miss (i : M) : ∃ y ∈ D, y ≠ 0 ∧ i ∉ support y := by
    obtain ⟨y,hy,no⟩ := fail i
    exact ⟨y,hy,fun h ↦ no i (h.trans (self_pair _).symm),fun hit ↦
      (Star.end_at (one _ hy) hit).elim fun c hc ↦ no c hc⟩
  obtain ⟨y,hy,ny,ya⟩ := miss a
  obtain ⟨z,hz,nz,zb⟩ := miss b
  have yb := (Star.meets ab ny (two _ hy _ hx)).resolve_left ya
  have za := (Star.meets ab nz (two _ hz _ hx)).resolve_right zb
  obtain ⟨c,rfl⟩ := Star.end_at (one _ hy) yb
  have cb : c ≠ b := by rintro rfl; exact ny (self_pair _)
  have ca : c ≠ a := by rintro rfl; exact ya (mem_pair.mpr (.inl ⟨rfl,cb⟩))
  have zc := (Star.meets cb nz (two _ hz _ hy)).resolve_right zb
  obtain ⟨d,rfl⟩ := Star.end_at (one _ hz) za
  have cd : c = d := (mem_pair.mp zc).elim And.left (fun h ↦ (ca h.1).elim)
  subst d
  have small : ({c,a,b} : Set M).ncard ≤ 3 :=
    (Set.ncard_insert_le ..).trans (by rw [Set.ncard_pair ab])
  have low : finrank (ZMod 2) (lin D) ≤ 2 := by
    apply Star.rank_le one _ small
    intro w hw m hm
    obtain ⟨l,rfl⟩ := Star.end_at (one _ hw) hm
    have n : pair l m ≠ 0 := fun eq ↦ hm (congrFun eq m)
    have p := Star.meets ab n (two _ hw _ hx)
    have q := Star.meets cb n (two _ hw _ hy)
    have r := Star.meets ca n (two _ hw _ hz)
    simp only [mem_pair,Set.mem_insert_iff,Set.mem_singleton_iff] at p q r ⊢
    grind
  omega

end GroupOptimization.GeneralDeltaIP.Terminal
