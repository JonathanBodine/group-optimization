import GeneralDeltaIP.AstraWalks.Thin

/-! # Counting the survivors for each fixed list -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}

namespace Tour

variable {S : Finset I} {T : Tour f S} {C : Series} {m i j k : ℕ} {R : ℕ → Bool}
  {L : Tracks} {X Y : Finset ℕ}

open Relation

variable {M : Tracks} {D E : Set ℕ} {z : ℕ}


variable {J : Type} {A : Finset J} {c h : ℕ}

theorem ClosedList.length (l : ClosedList M C m) : m ≤ M.card := by
  rw [← card_range m]
  exact card_le_card_of_injOn C (fun i t ↦ l.2.1.1 i (mem_range.mp t))
    (fun _ u _ v ↦ l.2.1.2 (mem_range.mp u) (mem_range.mp v))

abbrev Key (M : Tracks) := Fin (M.card+1) × (Fin M.card → ↥M)

def decode (X : Finset ℕ) (q : Key M) (i : ℕ) :=
  if h : i < q.1.val then (q.2 ⟨i,h.trans_le (Nat.le_of_lt_succ q.1.isLt)⟩).val else X

theorem keys (M : Tracks) : Fintype.card (Key M) ≤ (M.card+1)^(M.card+1) := by
  simp only [Key,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)

theorem Street.code {t : Thread} (x : X ∈ M) (w : T.Street M X z D C m t) :
    ∃ q : Key M, T.Street M X z D (decode X q) q.1.val t := by
  let v (i : Fin M.card) : ↥M :=
    if h : i.val < m then ⟨C i.val,w.valid.2.1.1 _ h⟩ else ⟨X,x⟩
  let q : Key M := (⟨m,Nat.lt_succ_of_le w.valid.length⟩,v)
  have same (i) (hi : i ≤ m) : decode X q i = C i := by
    rcases hi.eq_or_lt with eq|lt
    · subst i
      simp [decode,q,w.valid.2.2,w.root]
    simp [decode,q,v,lt]
  have c := w.valid
  refine ⟨q,⟨c.1,⟨?_,?_⟩,?_⟩,{w.chain with points := ?_},w.start,w.stop,w.runs,?_⟩
  · intro i u
    rw [same i (Nat.le_of_lt u)]
    exact c.2.1.1 _ u
  · intro i hi j hj e
    rw [same i (le_of_lt hi),same j (le_of_lt hj)] at e
    exact c.2.1.2 hi hj e
  · rw [same _ le_rfl,same _ (Nat.zero_le _),c.2.2]
  · intro i hi
    rw [same i (Nat.le_of_lt_succ hi)]
    exact w.chain.points _ hi
  rw [same _ (Nat.zero_le _),w.root]

variable {D : J → Set ℕ} {t : J → Thread}

theorem list_cost (s : M ⊆ L) (sep : Apart A D) (cap : T.Capacity (M.erase X) h)
    (few : T.FewReturns L c) (w : ∀ i ∈ A, T.Street M X z (D i) C m (t i)) :
    A.card ≤ c * (1+h)^M.card := by
  rcases A.eq_empty_or_nonempty with eq|⟨k,hk⟩
  · simp [eq]
  have cl := (w _ hk).valid
  obtain ⟨B,r,b,loose⟩ := thin sep cap w (range m) (fun _ hi ↦ (mem_range.mp hi).le)
  have small : B.card ≤ c := by
    let u (j : B) := w j.1 (r j.2)
    suffices Fintype.card B < c by simpa using this.le
    refine few m cl.1 C ⟨fun i hi ↦ s (cl.2.1.1 i hi),cl.2.1.2⟩ cl.2.2
      (fun i : B ↦ t i.1) ⟨⟨fun i ↦ (u i).chain,?_⟩,⟨z,.inl (fun i ↦
        ⟨(u i).start.2,(u i).stop.2⟩)⟩⟩
    intro i hi j l ne
    rcases Nat.le_of_lt_succ hi |>.eq_or_lt with e|e
    · subst i
      have eq (a : B) : (t a.val).span m = {(t a.val).arrive m} := by
        have last := (u a).chain.last
        rw [Nat.add_sub_cancel] at last
        simp [Thread.span,spanAt,← last]
      rw [eq j,eq l]
      exact disjoint_singleton.mpr fun e ↦
        Set.disjoint_left.mp (sep _ (r j.2) _ (r l.2) (mt Subtype.ext ne))
          (u j).stop.1 (e.symm ▸ (u l).stop.1)
    exact loose i (mem_range.mpr e) j.val j.2 l.val l.2 (mt Subtype.ext ne)
  rw [card_range] at b
  exact b.trans (Nat.mul_le_mul small (Nat.pow_le_pow_right (by omega) cl.length))

theorem excursion_cost (o : T.Orderly L) (s : M ⊆ L) (x : X ∈ M) (sep : Apart A D)
    (cap : T.Capacity (M.erase X) h) (few : T.FewReturns L c)
    (e : ∀ i ∈ A, T.Excursion M (D i) X z) :
    A.card ≤ (M.card+1)^(M.card+1) * (c * (1+h)^M.card) := by
  choose C m t w using fun i : A ↦ street o s x (e i.1 i.2)
  choose q valid using fun i : A ↦ (w i).code x
  let U (u : Key M) := univ.filter fun i : A ↦ q i = u
  have bound (u) : (U u).card ≤ c*(1+h)^M.card := by
    refine list_cost (z := z) (C := decode X u) (m := u.1.val) (t := t) (D := fun i ↦ D i.val)
      s (fun i _ j _ ne ↦ sep _ i.2 _ j.2 (mt Subtype.ext ne)) cap few ?_
    intro i h
    exact (mem_filter.mp h).2 ▸ valid i
  have sub : (univ : Finset A) ⊆ univ.biUnion U := fun i _ ↦
    mem_biUnion.mpr ⟨q i,mem_univ _,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have cost := (card_le_card sub).trans (card_biUnion_le_card_mul _ U _ (fun i _ ↦ bound i))
  rw [card_univ,card_univ,Fintype.card_coe] at cost
  exact cost.trans (Nat.mul_le_mul_right _ (keys M))

end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
