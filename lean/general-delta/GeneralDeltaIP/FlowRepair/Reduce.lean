import GeneralDeltaIP.FlowRepair.Compose

/-! # Reducing root lists at a single table -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical
open FlowPrivate Terminals ResiduePatterns

variable {G : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {t : ℚ}

variable {i : Fin J.s} {u v : Fin (J.T i).size} {H : AddSubgroup G}

def IsRoot (J : Instance G) (i) (u) := ∃ a b, J.move i u = rootKey a b

private def Fits (J : Instance G) (H : AddSubgroup G) (i) (u v) :=
  ∃ w, J.IsRoot i w ∧ J.move i w = J.move i u + J.move i v ∧
    (QuotientAddGroup.mk' H) (J.shift i w) = (QuotientAddGroup.mk' H) (J.shift i u) + (QuotientAddGroup.mk' H) (J.shift i v) ∧
    J.weight i w ≤ J.weight i u + J.weight i v

private theorem Fits.swap (f : J.Fits H i u v) : J.Fits H i v u := by
  unfold Fits at *
  simpa only [add_comm (J.move i v),add_comm ((QuotientAddGroup.mk' H) (J.shift i v)),add_comm (J.weight i v)] using f

private theorem fit_zero (h : J.Ready r) (base : J.baseline t H i)
    (lim : ((J.weight i u + J.weight i v : ℤ) : ℚ) ≤ t)
    (zero : J.move i u = 0) (root : J.IsRoot i v) : J.Fits H i u v := by
  have nu := weight_nonneg h i u
  have nv := weight_nonneg h i v
  have le := reduced_le h i u
  have gone : (QuotientAddGroup.mk' H) (J.shift i u) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr
    (base _ ⟨u,zero,rfl,le_trans (Int.cast_le.mpr
      (show J.reduced i u ≤ J.weight i u + J.weight i v by omega)) lim⟩)
  exact ⟨v,root,by rw [zero,zero_add],by rw [gone,zero_add],by omega⟩

private theorem fit_chain {a b c} (h : J.Ready r) (base : J.baseline t H i)
    (lim : ((J.weight i u + J.weight i v : ℤ) : ℚ) ≤ t)
    (ab : a ≠ b) (m : J.move i u = rootKey a b)
    (n : J.move i v = rootKey b c) : J.Fits H i u v := by
  obtain ⟨z,w,hz,hw,sh,cost⟩ := compose h ab m n
  have nz := base_nonneg h hz
  have nw := weight_nonneg h i w
  have gone : (QuotientAddGroup.mk' H) (J.shift i z) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr
    (base _ ⟨z,hz,rfl,le_trans (Int.cast_le.mpr
      (show J.reduced i z ≤ J.weight i u + J.weight i v by omega)) lim⟩)
  refine ⟨w,⟨a,c,hw⟩,by rw [hw,m,n,root_join],?_,by omega⟩
  rw [← map_add,← sh,map_add,gone,zero_add]

omit [AddCommGroup G] in
private theorem find_tail {a b : Fin 3} {L : List (Fin (J.T i).size)}
    (ne : L ≠ []) (ab : a ≠ b)
    (lim : ∀ k, |(rootKey a b + (L.map (J.move i)).sum) k| ≤ 1) :
    ∃ v ∈ L, J.move i v a ≤ J.move i v b := by
  by_contra! all
  have aux (M : List (Fin (J.T i).size)) (sub : ∀ v ∈ M, v ∈ L) :
      (M.map (J.move i)).sum b ≤ (M.map (J.move i)).sum a := by
    induction M with
    | nil => simp
    | cons u M ih =>
      simp only [List.map_cons,List.sum_cons,Pi.add_apply]
      exact add_le_add (all u (sub u (by simp))).le (ih fun v hv ↦ sub v (by simp [hv]))
  have ha := (abs_le.mp (lim a)).2
  have hb := (abs_le.mp (lim b)).1
  cases L with
  | nil => contradiction
  | cons v L =>
    have := aux L fun _ hv ↦ List.mem_cons_of_mem _ hv
    have := all v (by simp)
    simp [rootKey,ab,ab.symm] at ha hb
    omega

private theorem root_cases {a b c d : Fin 3}
    (ab : a ≠ b) (cd : c ≠ d) (le : rootKey c d a ≤ rootKey c d b) :
    c = b ∨ d = a := by
  by_contra! bad
  simp only [rootKey, Ne.symm bad.1,Ne.symm bad.2] at le
  split_ifs at le <;> omega

theorem recover (h : J.Ready r) (base : J.baseline t H i)
    (L : List (Fin (J.T i).size)) (roots : ∀ u ∈ L, J.IsRoot i u)
    (lim : ∀ k, |(L.map (J.move i)).sum k| ≤ 1)
    (cheap : ((L.map (J.weight i)).sum : ℚ) ≤ t) :
    ∃ w, J.move i w = (L.map (J.move i)).sum ∧
      (QuotientAddGroup.mk' H) (J.shift i w) = (QuotientAddGroup.mk' H) (L.map (J.shift i)).sum ∧
      J.reduced i w ≤ (L.map (J.weight i)).sum := by
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    cases L with
    | nil => exact ⟨J.x i,by simp⟩
    | cons u L =>
      by_cases ne : L = []
      · subst L
        exact ⟨u,by simpa using reduced_le h i u⟩
      obtain ⟨a,b,m⟩ := roots u (by simp)
      obtain ⟨v,hv,le⟩ : ∃ v ∈ L, J.move i v a ≤ J.move i v b := by
        by_cases ab : a = b
        · obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ ne
          exact ⟨v,hv,by rw [ab]⟩
        apply find_tail ne ab
        simpa only [List.map_cons,List.sum_cons,m] using lim
      obtain ⟨P,Q,rfl⟩ := List.mem_iff_append.mp hv
      have perm : (u :: (P ++ v :: Q)).Perm (u :: v :: (P ++ Q)) :=
        List.Perm.cons _ List.perm_middle
      have eq {A : Type} [AddCommMonoid A] (f : Fin (J.T i).size → A) :=
        (perm.map f).sum_eq
      rw [eq] at cheap
      rw [eq] at lim
      rw [eq (J.move i),eq (J.shift i),eq (J.weight i)]
      simp only [List.map_cons,List.sum_cons,← add_assoc] at cheap lim ⊢
      have rs : ∀ j ∈ u :: v :: (P ++ Q), J.IsRoot i j :=
        fun j hj ↦ roots j (perm.mem_iff.mpr hj)
      have rv := rs v (by simp)
      have small : ((J.weight i u + J.weight i v : ℤ) : ℚ) ≤ t := by
        have nn : 0 ≤ ((P ++ Q).map (J.weight i)).sum := List.sum_nonneg
          fun _ hj ↦ by obtain ⟨j,_,rfl⟩ := List.mem_map.mp hj; exact weight_nonneg h i j
        exact le_trans (Int.cast_le.mpr (le_add_of_nonneg_right nn)) cheap
      obtain ⟨w,rw',mw,sw,cw⟩ : J.Fits H i u v := by
        by_cases ab : a = b
        · exact fit_zero h base small (by rw [m,ab]; ext; simp [rootKey]) rv
        obtain ⟨c,d,mv⟩ := rv
        rw [mv] at le
        by_cases cd : c = d
        · exact (fit_zero h base (by rwa [add_comm]) (by rw [mv,cd]; ext; simp [rootKey])
            (rs u (by simp))).swap
        rcases root_cases ab cd le with rfl|rfl
        · exact fit_chain h base small ab m mv
        exact (fit_chain h base (by rwa [add_comm]) cd mv m).swap
      have len : (w :: (P ++ Q)).length < n := by simp at hn ⊢; omega
      obtain ⟨z,mz,sz,cz⟩ := ih _ len (w :: (P ++ Q))
        (by simp only [List.forall_mem_cons]; exact ⟨rw', fun _ hj ↦ rs _ (by simp [hj])⟩)
        (by simpa only [List.map_cons,List.sum_cons,mw] using lim)
        (by simp only [List.map_cons,List.sum_cons]; exact le_trans (Int.cast_le.mpr (add_le_add_left cw _)) cheap) rfl
      simp only [List.map_cons,List.sum_cons,mw,map_add,sw] at mz sz cz ⊢
      exact ⟨z,mz,sz,by omega⟩

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
