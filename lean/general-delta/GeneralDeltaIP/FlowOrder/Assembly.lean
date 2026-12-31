import GeneralDeltaIP.FlowOrder.Cells

/-! # Processing the cells consecutively -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

variable {n : ℕ} {d : Space n} {A B C : Finset (Fin n)} {k l : ℕ}
namespace Trace
variable {T : Trace d} {a : ℚ} {s : ℕ → Finset ℕ}

def Limited (T : Trace d) (A : Finset (Fin n)) (b : ℕ) (X : Finset (Fin n)) :=
  X ⊆ A ∧ T.changes X ≤ b

private theorem keep {X Y : Finset (Fin n)} {b : ℕ} (fc : Form d k C) (dis : Disjoint B C) (sub : B ⊆ A)
    (part : C ⊆ A) (bound : T.changes C ≤ l)
    (h : Chain d k (T.Limited B b) X Y) :
    Chain d (k+1) (T.Limited A (b+l)) (X ∪ C) (Y ∪ C) := by
  induction h with
  | refl => exact .refl
  | @tail U V _ e ih =>
    obtain ⟨f,g,⟨ub,c⟩,lt,u,nearby⟩ := e
    refine Relation.ReflTransGen.tail ih ⟨f.union fc,g.union fc,⟨?_,?_⟩,⟨?_,?_⟩,u,?_⟩
    · exact union_subset (ub.trans sub) part
    · exact (T.changes_union ..).trans (Nat.add_le_add c bound)
    · exact union_subset_union lt.1 Subset.rfl
    · intro bad
      exact lt.2 fun v hv ↦ (mem_union.mp (bad (mem_union_left _ hv))).resolve_right
        (disjoint_left.mp dis (ub hv))
    intro v hv
    simp only [mem_sdiff,mem_union] at hv
    exact nearby (mem_sdiff.mpr (by tauto))

private theorem assemble (step : ℕ) (b : ℕ) (j : ℕ) :
    ∀ l c : ℕ, ∃ K H : ℕ, ∀ {n : ℕ} {d : Space n} (T : Trace d)
      (A : Finset (Fin n)) (S : Finset (Finset (Fin n))),
      S.card ≤ j → Form d l A → T.changes A ≤ c →
      (∀ B ∈ S, T.Cut step B) →
      (∀ X ⊆ A, Uniform X S → Form d (l+j) X →
        Chain d (l+j+b) (T.Limited X (2*(T.changes X + step)+1)) X ∅) →
      Chain d K (T.Limited A H) A ∅ := by
  induction j with
  | zero =>
    intro l c
    refine ⟨l+b,2*(c+step)+1,?_⟩
    intro n d T A S sz form bound _ base
    have e : S = ∅ := card_eq_zero.mp (by omega)
    exact (base A Subset.rfl (by simp [e,Uniform]) form).raise le_rfl
      fun _ h ↦ ⟨h.1,by have := h.2; omega⟩
  | succ j ih =>
    intro l c
    obtain ⟨K,H,solve⟩ := ih (l+1) (c+(2*step+1))
    let M := K + (l+j+1+b)
    refine ⟨M+1,H+(c+(2*step+1))+2*(c+step)+1,?_⟩
    intro n d T A S sz form bound cuts base
    by_cases ne : S.Nonempty
    · obtain ⟨U,hu⟩ := ne
      let R := S.erase U
      have card : R.card ≤ j := by
        unfold R
        rw [card_erase_of_mem hu]; omega
      obtain ⟨fu,cu⟩ := cuts _ hu
      have recur (X : Finset (Fin n)) (sub : X ⊆ A) (uni : X ⊆ U ∨ Disjoint X U)
          (f : Form d (l+1) X) (cost : T.changes X ≤ T.changes A + T.changes U) :
          Chain d M (T.Limited X H) X ∅ := by
        refine (solve T X R card f (cost.trans (Nat.add_le_add bound cu))
          (fun _ h ↦ cuts _ (mem_erase.mp h).2) ?_).raise (Nat.le_add_right ..) fun _ h ↦ h
        intro Y y u fy
        have e : l+1+j = l+(j+1) := by omega
        rw [e] at fy ⊢
        refine base _ (y.trans sub) ?_ fy
        intro B hB v hv vb
        by_cases eq : B = U
        · subst B
          exact y.trans (uni.resolve_right (fun dis ↦ disjoint_left.mp dis (y hv) vb))
        exact u B (mem_erase.mpr ⟨eq,hB⟩) v hv vb
      have F := form.inter (fu.up (Nat.zero_le _))
      have G := form.diff (fu.up (Nat.zero_le _))
      have cf := T.changes_cut A U
      have x := recur _ inter_subset_left (.inl inter_subset_right) F cf.1
      have y := recur _ sdiff_subset (.inr (disjoint_left.mpr (fun _ h ↦ (mem_sdiff.mp h).2))) G cf.2
      have left := keep (C := A \ U) (G.up (l := M) (by unfold M; omega))
        (show Disjoint (A ∩ U) (A \ U) from disjoint_left.mpr (fun _ h g ↦
          (mem_sdiff.mp g).2 (mem_inter.mp h).2))
        inter_subset_left sdiff_subset (cf.2.trans (Nat.add_le_add bound cu)) x
      rw [show A ∩ U ∪ A \ U = A from by ext; simp,empty_union] at left
      refine Chain.join (left.raise le_rfl ?_) (y.raise (Nat.le_succ _) ?_)
      · exact fun _ h ↦ ⟨h.1,by have := h.2; omega⟩
      exact fun _ h ↦ ⟨h.1.trans sdiff_subset,by have := h.2; omega⟩
    exact (base A Subset.rfl (by simp [not_nonempty_iff_eq_empty.mp ne,Uniform]) form.up).raise
      (by unfold M; omega) (fun _ h ↦ ⟨h.1,by have := h.2; omega⟩)

theorem order (M : ℕ) : ∃ K H : ℕ, ∀ {n : ℕ} {d : Space n} (T : Trace d),
    T.t T.last ≤ M → Chain d K (fun X ↦ T.changes X ≤ H) univ ∅ := by
  obtain ⟨k,hk⟩ := exists_nat_gt (32*(M:ℚ))
  let a : ℚ := 1/(128*(k+1:ℚ))
  have pos : 0 < a := by unfold a; positivity
  have tiny : a ≤ 1/16 := by unfold a; field_simp; linarith [(Nat.cast_nonneg (α := ℚ) k)]
  have mass : k * (4*a) < 1/16 := by unfold a; field_simp; linarith
  obtain ⟨l,hl⟩ := exists_nat_gt ((M:ℚ)/a)
  obtain ⟨K,H,solve⟩ := assemble k (2*k+8) (2*l) 0 0
  refine ⟨K,H,?_⟩
  intro n d T bound
  obtain ⟨S,card,cuts,base⟩ := T.cells pos (k := k)
    (by linarith [T.nonneg T.last])
    ((div_le_div_of_nonneg_right bound pos.le).trans_lt hl)
  have all (i) (h : i ≤ T.last) : T.block i < k := by
    refine (Nat.floor_lt (by linarith [T.nonneg i] : 0 ≤ 32*T.t i)).mpr ?_
    linarith [T.mono h]
  refine (solve T univ S card Form.full (by simp [changes,jump]) cuts ?_).raise
    le_rfl (fun _ h ↦ h.2)
  intro A _ uni form
  rcases base A uni with small|⟨u,nearby⟩
  · refine (sweep small form pos mass tiny all).raise (by omega) ?_
    exact fun _ h ↦ ⟨h.1,T.via_suffix h.2 h.1 all⟩
  exact Chain.one form.up Form.none ⟨Subset.rfl,by omega⟩ (empty_subset _) u
    (sdiff_subset.trans nearby)

end Trace

end GroupOptimization.GeneralDeltaIP.Flow.Orders
