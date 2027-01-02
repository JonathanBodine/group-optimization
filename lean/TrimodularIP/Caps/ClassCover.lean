import TrimodularIP.Caps.Swap
import TrimodularIP.Caps.Failure

/-! # Covering two singleton classes with one row (§7.4) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable [Fintype κ] {h : LocalData D F γ I} {i j k : ι} {r s : κ} {P : Form n}
variable {l a b e g : ι}


def groupSites (h : LocalData D F γ I) (S : Finset ι) (i : ι) :=
  I.filter (Tag h S i)

theorem groupMem : a ∈ groupSites h S i ↔ Tag h S i a :=
  ⟨fun h ↦ (mem_filter.mp h).2,fun t ↦ mem_filter.mpr ⟨t.inside,t⟩⟩

omit [Fintype κ] in
theorem subSingle (ht : Single D F I T) (hs : S ⊆ T) : Single D F I S := by
  obtain ⟨r,fr,hr⟩ := ht
  exact ⟨r,fr,fun i hi ↦ hr _ (hs hi)⟩

theorem Core.throughHit (A : Core h S) (hx : Excludes D F γ) (hc : Complete h)
    (ha : a ∈ I) (hi : i ∈ S) (hj : j ∈ S)
    (hr : PairRow D F I i j r) (hu : Through D F I r a) : Hit h {a,i,j} := by
  have ht : TripleFree D I (insert a S) := by
    by_cases hmem : a ∈ S
    · rw [insert_eq_of_mem hmem];exact A.ordinary.2
    exact A.addFree hx hc ha hmem
  have hs : ({a,i,j} : Finset ι) ⊆ insert a S :=
    insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem hi)
      (singleton_subset_iff.mpr (mem_insert_of_mem hj)))
  exact (ht.mono hs).hit h hx (hs.trans (insert_subset ha A.ordinary.1.inside))
    ⟨r,hr.free,by simp only [forall_mem_insert,mem_singleton,forall_eq];exact ⟨hu,hr.left,hr.right⟩⟩

theorem Core.classAnd (A : Core h S) (hx : Excludes D F γ) (hc : Complete h)
    (hj : j ∈ S) (hij : i ≠ j) : Single D F I (insert j (groupSites h S i)) := by
  obtain ⟨k,hk,hki,hkj⟩ := A.other i j
  obtain ⟨r,hr⟩ := pairRow (A.ordinary.1.pair _ hj _ hk hkj.symm)
  refine oneThrough h hx (filter_subset _ _) (A.ordinary.1.inside hj) hr.free hr.left ?_ ?_
  · intro a ha hu
    have t := groupMem.mp ha
    exact t.miss _ hj _ hk hkj.symm hij.symm hki (A.throughHit hx hc t.inside hj hk hr hu)
  intro T ht hn
  interval_cases n : T.card
  · rw [card_eq_zero.mp n]
    exact ⟨r,hr.free,by simp;exact hr.left⟩
  · obtain ⟨a,rfl⟩ := card_eq_one.mp n
    have t := groupMem.mp (ht (mem_singleton_self _))
    exact subSingle (hit_single h (t.hits A hc hj hij.symm)) (by intro x hx; simp at hx ⊢;tauto)
  obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp n
  have t := groupMem.mp (ht (show a ∈ ({a,b} : Finset ι) by simp))
  have u := groupMem.mp (ht (show b ∈ ({a,b} : Finset ι) by simp))
  exact subSingle (hit_single h (t.mixedHit u (A.tagSelf hj) A hx hc hij)) (by intro x hx; simp at hx ⊢;tauto)

theorem Core.classUnion (A : Core h S) (hx : Excludes D F γ) (hc : Complete h)
    (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    Single D F I (groupSites h S i ∪ groupSites h S j) := by
  refine oneRow h hx (union_subset (filter_subset _ _) (filter_subset _ _)) ?_
  intro T ht hn
  by_cases h₁ : T ⊆ groupSites h S i
  · exact subSingle (A.classAnd hx hc hj hij) (h₁.trans (subset_insert _ _))
  by_cases h₂ : T ⊆ groupSites h S j
  · exact subSingle (A.classAnd hx hc hi hij.symm) (h₂.trans (subset_insert _ _))
  obtain ⟨a,ha,ha'⟩ := not_subset.mp h₂
  obtain ⟨b,hb,hb'⟩ := not_subset.mp h₁
  have hai := (mem_union.mp (ht ha)).resolve_right ha'
  have hbj := (mem_union.mp (ht hb)).resolve_left hb'
  have t := groupMem.mp hai
  have u := groupMem.mp hbj
  have hab : b ≠ a := by rintro rfl;exact hb' hai
  have he : ((T.erase a).erase b).card ≤ 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab,hb⟩),card_erase_of_mem ha];omega
  have sub (c : ι) (hs : (T.erase a).erase b ⊆ {c}) : T ⊆ {c,a,b} := by
    intro x hx
    by_cases hxa : x = a
    · simp [hxa]
    by_cases hxb : x = b
    · simp [hxb]
    exact mem_insert.mpr (.inl (mem_singleton.mp (hs (mem_erase.mpr
      ⟨hxb,mem_erase.mpr ⟨hxa,hx⟩⟩))))
  rcases Nat.eq_zero_or_pos ((T.erase a).erase b).card with h0|h1
  · exact subSingle (hit_single h (t.mixedHit t u A hx hc hij))
      (sub a (by rw [card_eq_zero.mp h0];simp))
  obtain ⟨c,hc'⟩ := card_eq_one.mp (show ((T.erase a).erase b).card = 1 by omega)
  have hsub := sub c (by rw [hc'])
  have hct : c ∈ T := mem_of_mem_erase (mem_of_mem_erase
    (show c ∈ (T.erase a).erase b by rw [hc'];simp))
  rcases mem_union.mp (ht hct) with hci|hcj
  · exact subSingle (hit_single h (t.mixedHit (groupMem.mp hci) u A hx hc hij)) hsub
  rw [show ({c,a,b} : Finset ι) = {c,b,a} by ext; simp;tauto] at hsub
  exact subSingle (hit_single h (u.mixedHit (groupMem.mp hcj) t A hx hc hij.symm)) hsub

end GroupOptimization.TrimodularIP.Caps
