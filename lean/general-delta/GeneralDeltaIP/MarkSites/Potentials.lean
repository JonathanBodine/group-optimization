import GeneralDeltaChallenges.MarkSites

/-! # Potentials on connected sites

Pinning the internal edges makes the potential constant on each site.
Conversely, a common shift in each group makes the assigned potentials
agree at the possible shared vertex, so they extend to all vertices.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark.Contraction

open scoped Classical

variable {ι V : Type} {n : ℕ} {G : Ends ι V} {W : Set V} {S : Fin n → Site → Set V}

def pins (G : Ends ι V) (S : Fin n → Site → Set V) : Set ι :=
  {t | ∃ i j, G.tail t ∈ S i j ∧ G.head t ∈ S i j}

theorem constant (h : Sites G W S) {v : V → ZMod 2}
    (zero : ∀ t ∈ pins G S, G.diff v t = 0) (i : Fin n) (j : Site) :
    ∃ a, ∀ w ∈ S i j, v w = a := by
  by_cases ne : (S i j).Nonempty
  · obtain ⟨u,hu⟩ := ne
    refine ⟨v u,h.joined i j (fun w ↦ v w = v u) ?_ u hu rfl⟩
    rintro x hx y hy ⟨t,_,⟨tx,ty⟩|⟨ty,tx⟩⟩ eq
    · have mem : t ∈ pins G S := ⟨i,j,tx.symm ▸ hx,ty.symm ▸ hy⟩
      have same : v (G.head t) = v (G.tail t) := sub_eq_zero.mp (zero t mem)
      rw [ty,tx] at same
      exact same.trans eq
    have mem : t ∈ pins G S := ⟨i,j,ty.symm ▸ hy,tx.symm ▸ hx⟩
    have same : v (G.head t) = v (G.tail t) := sub_eq_zero.mp (zero t mem)
    rw [tx,ty] at same
    exact same.symm.trans eq
  exact ⟨0,fun w hw ↦ (ne ⟨w,hw⟩).elim⟩

theorem shift (h : Sites G W S) (q : Fin n → Site → ZMod 2) (i : Fin n) :
    ∃ k, ∀ j, ∀ w ∈ S i j, w ∈ W → q i j + k = 0 := by
  by_cases meets : ∃ j, ∃ w ∈ S i j, w ∈ W
  · obtain ⟨j,w,hw,old⟩ := meets
    refine ⟨-q i j,fun t u hu mem ↦ ?_⟩
    have same : w = u := h.small old mem
    have eq : j = t := by_contra fun ne ↦
      Set.disjoint_left.mp (h.apart i j t ne) hw (same.symm ▸ hu)
    rw [← eq,add_neg_cancel]
  exact ⟨0,fun j w hw old ↦ (meets ⟨j,w,hw,old⟩).elim⟩

theorem extend (h : Sites G W S) (q : Fin n → Site → ZMod 2) :
    ∃ (v : V → ZMod 2) (k : Fin n → ZMod 2),
      (∀ t ∈ pins G S, G.diff v t = 0) ∧ ∀ i j, ∀ w ∈ S i j, v w = q i j + k i := by
  choose k zero using shift h q
  have values (w : V) : ∃ a, ∀ i j, w ∈ S i j → a = q i j + k i := by
    by_cases used : ∃ i j, w ∈ S i j
    · obtain ⟨i,j,hw⟩ := used
      refine ⟨q i j + k i,fun l t ht ↦ ?_⟩
      by_cases same : i = l
      · subst l
        have eq : j = t := by_contra fun ne ↦ Set.disjoint_left.mp (h.apart i j t ne) hw ht
        rw [eq]
      have old := h.share i l j t same ⟨hw,ht⟩
      rw [zero i j w hw old,zero l t w ht old]
    exact ⟨0,fun i j hw ↦ (used ⟨i,j,hw⟩).elim⟩
  choose v val using values
  refine ⟨v,k,?_,fun i j w ↦ val w i j⟩
  rintro t ⟨i,j,tail,head⟩
  exact sub_eq_zero.mpr ((val _ i j head).trans (val _ i j tail).symm)

end GroupOptimization.GeneralDeltaIP.Mark.Contraction
