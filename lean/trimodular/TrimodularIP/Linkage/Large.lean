import TrimodularIP.Linkage.Pairs
import TrimodularIP.Linkage.Triangle

/-! # No improving selection with four tested deletions -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {p : τ → ι} {u : τ → Fin n → ℝ} {B : Set ι} {w : B → Fin n → ℝ}
  {s t : τ} {K : Finset τ}

variable [Fintype τ]

theorem Witness.hits_all (h : LocalData D F γ I) (hu : LiftFamily D I p u)
    (hw : Witness D I c p u K d) {k : κ} (hs : s ∈ K) (ht : t ∈ K) (hne : s ≠ t)
    (he : centered F k (u s) = 2/3) (he' : centered F k (u t) = 2/3)
    (l) (hl : l ∈ K) : centered F k (u l) = 2/3 := by
  have hn : K.Nonempty := ⟨s,hs⟩
  have hd := hw.edge.pair h hw.improves.1 (.hit k) (hw.hits s hs) (hw.hits t ht)
    hne (by linarith)
  have hb := abs_le.mp ((hw.edge.bordered h.rows hn hw.hits (singleton_subset_iff.mpr hl)).hit k)
  rw [sum_singleton,map_sub] at hb
  obtain ⟨r,hr,er⟩ := hu.lifts l
  rcases centered_lift h hr k with e|e <;> rw [er] at e <;> linarith

theorem Witness.noShared (h : LocalData D F γ I) (hu : LiftFamily D I p u)
    (hw : Witness D I c p u K d) (hk : 4 ≤ K.card) : ¬ SharedHit F u K := by
  rintro ⟨k,s,hs,t,ht,hne,he,he'⟩
  have all := hw.hits_all h hu hs ht hne he he'
  have hn : K.Nonempty := ⟨s,hs⟩
  have hb := abs_le.mp ((hw.edge.bordered h.rows hn hw.hits (Subset.refl _)).hit k)
  have hd := abs_le.mp ((hw.edge.bordered h.rows hn hw.hits (empty_subset _)).hit k)
  rw [sum_empty,sub_zero] at hd
  rw [map_sub,map_sum,sum_congr rfl all,sum_const,nsmul_eq_mul] at hb
  linarith [show 4 ≤ (K.card:ℝ) by exact_mod_cast hk]

theorem Tests.large [Fintype κ] (h : Tests D I c p u K) (hm : LocalData D F γ I)
    (hx : Excludes D F γ) (hk : 4 ≤ K.card) : Optimal D I c (∑ t, u t) := by
  by_contra hno
  have hs : ¬ SharedHit F u K := by
    intro he
    obtain ⟨d,hd⟩ := h.witness hm (by omega) hno (.inr (.inl he))
    exact hd.noShared hm h.toLiftFamily hk he
  have hpair (a) (ha : a ∈ K) (b) (hb : b ∈ K) (hne : a ≠ b) :
      ∃ i, position D i (u a) = 1 ∧ position D i (u b) = 1 := by
    refine (h.coverPair hm hx hne).resolve_right ?_
    rintro ⟨j,h₁,h₂⟩
    exact hs ⟨j,a,ha,b,hb,hne,h₁,h₂⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < K.card by omega)
  obtain ⟨b,hb,hb'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a} : Finset τ).card < K.card by simp;omega)
  have hba : b ≠ a := by simpa using hb'
  obtain ⟨l,hl,hlb,hla⟩ := third (by omega : 3 ≤ K.card) hba
  obtain ⟨m,hm',ho⟩ := exists_mem_notMem_of_card_lt_card
    (show ({l,b,a} : Finset τ).card < K.card by simp [hlb,hla,hba];omega)
  simp at ho
  obtain ⟨i,hb₁,ha₁⟩ := hpair b hb a ha hba
  have he : SharedPosition D u K := ⟨i,b,hb,a,ha,hba,hb₁,ha₁,.inl hk⟩
  obtain ⟨d,hd⟩ := h.witness hm (by omega) hno (.inr (.inr he))
  exact hd.triangle hm h.toLiftFamily hl hb ha hm' hlb hla hba ho.1 ho.2.1 ho.2.2 hpair

end GroupOptimization.TrimodularIP.Linkage
