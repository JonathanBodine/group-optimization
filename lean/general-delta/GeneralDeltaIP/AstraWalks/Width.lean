import GeneralDeltaIP.AstraWalks.NetCharge
import GeneralDeltaIP.AstraWalks.Hub

/-! # Concatenating the component orders and restricting to the original graph -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


variable {S X Y : Finset I} {r t : V → ℕ} {w : ℕ}

theorem Width.append [Fintype V] (p : Width f X r w) (u : Width f Y t w)
    (d : Disjoint (vertices f X) (vertices f Y)) : ∃ v, Width f (X ∪ Y) v w := by
  let N := (∑ x, r x) + 1
  have lt (x : V) : r x < N :=
    Nat.lt_succ_of_le (single_le_sum (f := r) (fun _ _ ↦ Nat.zero_le _) (mem_univ x))
  let v x := if x ∈ vertices f X then r x else N + t x
  refine ⟨v,?_,?_⟩
  · intro x y eq
    have l := lt x
    have l' := lt y
    unfold v at eq
    split_ifs at eq
    · exact p.1 eq
    · omega
    · omega
    exact u.1 (Nat.add_left_cancel eq)
  intro k
  rcases le_total k N with h|h
  · refine (card_le_card ?_).trans (p.2 k)
    intro i hi
    obtain ⟨m,e⟩ := mem_filter.mp hi
    rcases mem_union.mp m with a|a
    · obtain ⟨x,y⟩ := incident (f := f) a
      exact mem_filter.mpr ⟨a,by simpa [crosses,v,x,y] using e⟩
    obtain ⟨x,y⟩ := incident (f := f) a
    have hx := disjoint_right.mp d x
    have hy := disjoint_right.mp d y
    simp [crosses,v,hx,hy] at e
    omega
  refine (card_le_card ?_).trans (u.2 (k-N))
  intro i hi
  obtain ⟨m,e⟩ := mem_filter.mp hi
  rcases mem_union.mp m with a|a
  · obtain ⟨x,y⟩ := incident (f := f) a
    simp [crosses,v,x,y,(lt _).trans_le h] at e
  obtain ⟨x,y⟩ := incident (f := f) a
  have hx := disjoint_right.mp d x
  have hy := disjoint_right.mp d y
  simp [crosses,v,hx,hy] at e
  refine mem_filter.mpr ⟨a,?_⟩
  unfold crosses
  omega

private theorem split_zero (sub : X ⊆ S) (z : ∑ i ∈ S, (f i).val = 0)
    (d : Disjoint (vertices f X) (vertices f (S \ X))) :
    (∑ i ∈ X, (f i).val) = 0 ∧ (∑ i ∈ S \ X, (f i).val) = 0 := by
  have e := sum_sdiff (f := fun i ↦ (f i).val) sub
  rw [z] at e
  have off {v : V} {D : Finset I} (h : v ∉ vertices f D) :
      (∑ i ∈ D, (f i).val) v = 0 := by
    rw [Finset.sum_apply]
    refine sum_eq_zero fun i hi ↦ ?_
    have a : v ≠ (f i).tail.1 := fun eq ↦ h (eq.symm ▸ (incident hi).1)
    have b : v ≠ (f i).head.1 := fun eq ↦ h (eq.symm ▸ (incident hi).2)
    simp [Dart.val,atom,a,b]
  have second : (∑ i ∈ S \ X, (f i).val) = 0 := by
    ext v
    by_cases h : v ∈ vertices f X
    · exact off (disjoint_left.mp d h)
    have eq := congrFun e v
    rw [Pi.add_apply,off h,add_zero] at eq
    exact eq
  rw [second,zero_add] at e
  exact ⟨e,second⟩

theorem width_zero [Fintype V] (pos : 1 ≤ a) (w : FewWords f a)
    (u : FewCycles f q) (z : ∑ i ∈ S, (f i).val = 0) :
    ∃ r, Width f S r (Tour.componentWidth a q) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|e
    · exact ⟨fun v ↦ (Fintype.equivFin V v).val,Fin.val_injective.comp (Fintype.equivFin V).injective,
        by simp [e]⟩
    by_cases h : Connected f S
    · obtain ⟨T⟩ := tour h ⟨e,z⟩
      exact T.component_order pos w u ⟨e,z⟩
    unfold Connected at h
    push Not at h
    obtain ⟨X,m,n,k,d⟩ := h
    obtain ⟨x,y⟩ := split_zero m z d
    obtain ⟨p,g⟩ := ih _ (Finset.ssubset_iff_subset_ne.mpr ⟨m,k⟩) x
    obtain ⟨r,t⟩ := ih _ (sdiff_ssubset m n) y
    simpa only [union_sdiff_of_subset m] using g.append t d

theorem cutwidth : Cutwidth := by
  intro V I _ _ f a q b w u h
  obtain ⟨U,E,_,_,v,_,g,_,_,_,z,p,r,le⟩ := extension f a q b w u h
  have total : ∑ i, (g i).val = 0 := by ext; rw [Finset.sum_apply]; exact z _
  obtain ⟨t,good⟩ := width_zero (le_max_left ..) p r total
  exact ⟨_,good.1.comp v.injective,fun k ↦ (le t k).trans (good.2 k)⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
