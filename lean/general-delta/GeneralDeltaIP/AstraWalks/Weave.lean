import GeneralDeltaIP.AstraWalks.Packets

/-! # Weaving one alternating closed trail inside a packet -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}

namespace Tour

variable {S : Finset I} {T : Tour f S} {C : Series} {m i j k : ℕ} {R : ℕ → Bool}
  {L : Tracks} {X Y : Finset ℕ}


namespace Packet

variable (P : Packet T C m X)

def zone (i : ℕ) := if i = m then X else P.rail i
def area (i : ℕ) := T.innerEdges (P.zone i)

theorem zone_interval (ok : Interval X) (i : ℕ) : Interval (P.zone i) := by
  unfold zone
  split
  · exact ok
  exact interval_span _ _

theorem area_sub (l : Layout S.card L) (c : ClosedList L C m) (sub : X ⊆ C 0) (u : i ≤ m) :
    P.area i ⊆ T.innerEdges (C i) := by
  apply T.inner_subset
  unfold zone
  split
  next h => rw [h,c.2.2]; exact sub
  exact (l.ok _ (c.mem u)).2.2.span
    ((P.returns.1.valid _).points _ (Nat.lt_succ_of_le u)).1
    ((P.returns.1.valid _).points _ (Nat.lt_succ_of_le u)).1

theorem tracksApart (l : Layout S.card L) (c : ClosedList L C m) (u : i < m) (v : j < m)
    (ne : i ≠ j) : Disjoint (T.innerEdges (C (i+1))) (T.innerEdges (C (j+1))) := by
  have a := c.mem u
  have b := c.mem v
  exact T.inner_disjoint (l.ok _ a).2.1 (l.ok _ b).2.1 (l.sep _ a _ b (mt (c.inject u v) ne))

theorem apart (Q : Packet T C m Y) (o : T.Orderly L) (c : ClosedList L C m)
    (x : X ⊆ C 0) (y : Y ⊆ C 0) (r : T.Reading C (m+1) R) (h₀ : R 0 = false)
    (b : Before X Y) (u : i < m) (v : j < m) : Disjoint (P.area (i+1)) (Q.area (j+1)) := by
  by_cases e : i = j
  · subst j
    refine T.inner_disjoint ?_ ?_ ?_
    · unfold zone
      split
      · exact x.trans (o.layout.ok _ (c.mem (Nat.zero_le _))).2.1
      exact ((o.layout.ok _ (c.mem u)).2.2.span
        ((P.returns.1.valid _).points _ (Nat.lt_succ_of_le u)).1
        ((P.returns.1.valid _).points _ (Nat.lt_succ_of_le u)).1).trans
          (o.layout.ok _ (c.mem u)).2.1
    · unfold zone
      split
      · exact y.trans (o.layout.ok _ (c.mem (Nat.zero_le _))).2.1
      exact ((o.layout.ok _ (c.mem u)).2.2.span
        ((Q.returns.1.valid _).points _ (Nat.lt_succ_of_le u)).1
        ((Q.returns.1.valid _).points _ (Nat.lt_succ_of_le u)).1).trans
          (o.layout.ok _ (c.mem u)).2.1
    unfold zone
    split
    · exact b.disjoint
    exact P.separate Q r h₀ b u
  exact (tracksApart o.layout c u v e).mono (P.area_sub o.layout c x u)
    (Q.area_sub o.layout c y v)

private def chooseRun (m : ℕ) (b : Bool) (i : ℕ) : Slot m :=
  ⟨if b then 2*m-i else m+1+min i m,by unfold bandSize; split <;> omega⟩

private theorem middleAt (b : Bool) (u : i < m) :
    lower m < chooseRun m b i ∧ chooseRun m b i < upper m := by
  cases b <;> simp [lower,upper,chooseRun] <;> omega

private def switch (b r : Bool) := if b then !r else r

private theorem pieces (r : T.Reading C (m+1) R) (h₀ : R 0 = false) (endR : R m = false)
    (u : i < m) (b : Bool) (front : ∀ j k, prior b ((P.seq j).arrive m) ((P.seq k).leave 0)) :
    let s := chooseRun m b
    let t j := P.seq (s j)
    let leave j := if j = m then (t 0).leave 0 else (t j).leave j
    let x := (t i).arrive (i+1)
    let y := leave (i+1)
    x ∈ P.zone (i+1) ∧ y ∈ P.zone (i+1) ∧ prior (switch b (R (i+1))) x y := by
  dsimp only [zone]
  split
  next last =>
    rw [last,endR]
    have a := P.inside (chooseRun m b i)
    have z := P.inside (chooseRun m b 0)
    rw [(P.returns.1.valid _).first] at z
    exact ⟨a.2,z.1,by cases b <;> exact front _ _⟩
  next ne =>
    have v : i+1 < m := by omega
    have a := middleAt b u
    have d := middleAt b v
    refine ⟨P.middle r h₀ u _ a.1 a.2 ((P.seq _).arr _),
      P.middle r h₀ u _ d.1 d.2 ((P.seq _).dep _),?_⟩
    cases b
    · have lt : chooseRun m false i < chooseRun m false (i+1) := by simp [chooseRun]; omega
      exact P.order r h₀ lt u _ ((P.seq _).arr _) _ ((P.seq _).dep _)
    have lt : chooseRun m true (i+1) < chooseRun m true i := by simp [chooseRun]; omega
    exact prior.flip.mpr (P.order r h₀ lt u _ ((P.seq _).dep _) _ ((P.seq _).arr _))

theorem cycle (o : T.Orderly L) (c : ClosedList L C m) (ok : Interval X) (sub : X ⊆ C 0)
    (r : T.Reading C (m+1) R) (h₀ : R 0 = false) (endR : R m = false) :
    ∃ W, Word f W ∧ ∀ e ∈ W, ∃ i < m, e ∈ P.area (i+1) := by
  obtain ⟨z,hz⟩ := P.returns.2
  have pos : 0 < m := lt_of_lt_of_le (by decide) c.1
  have front : ∃ b, ∀ j k, prior b ((P.seq j).arrive m) ((P.seq k).leave 0) := by
    rcases hz with a|a
    · exact ⟨true,fun j k ↦ (a k).1.trans_le (a j).2⟩
    exact ⟨false,fun j k ↦ (a j).1.trans_le (a k).2⟩
  obtain ⟨b,e⟩ := front
  let t j := P.seq (chooseRun m b j)
  let pre j := (t j).arrive (j+1)
  let post j := if j = m then (t 0).leave 0 else (t j).leave j
  let W i := T.run (pre i) (post (i+1))
  let label j := T.potential (switch b (R j)) (post j)
  have parts (j) (u : j < m) : pre j ∈ P.zone (j+1) ∧ post (j+1) ∈ P.zone (j+1) ∧
      prior (switch b (R (j+1))) (pre j) (post (j+1)) := P.pieces r h₀ endR u b e
  have inc (j) (u : j < m) : W j ⊆ P.area (j+1) :=
    T.run_inside (P.zone_interval ok _) (parts j u).1 (parts j u).2.1
  have sums (j) (u : j < m) : ∑ e ∈ W j, (f e).val = label j - label (j+1) := by
    have v := P.returns.1.valid (chooseRun m b j)
    have bound := (o.layout.ok _ (c.mem u)).2.1
    have a : pre j ∈ C (j+1) := (v.points _ (Nat.lt_succ_of_le u)).1
    have d : post (j+1) ∈ C (j+1) := by
      unfold post
      split
      next h => rw [h,c.2.2]; exact ((P.returns.1.valid _).points 0 (by omega)).2
      exact ((P.returns.1.valid _).points _ (Nat.lt_succ_of_le u)).2
    have link : T.Compatible (C j) (C (j+1)) (switch b (R j)) (switch b (R (j+1))) := by
      cases b
      · exact r j (Nat.lt_succ_of_le u)
      exact (r j (Nat.lt_succ_of_le u)).reverse
    have eq : T.potential (switch b (R j)) (post j) =
        T.potential (switch b (R (j+1))) (pre j) := by
      rw [show post j = (t j).leave j from ite_eq_right u.ne]
      exact congrArg atom (link.1 _ (v.points _ (by omega)).2 _ a (v.link _ (by omega)))
    exact (T.run_sum (mem_range.mp (bound a)) (mem_range.mp (bound d))
      (parts j u).2.2.weak).trans (congrArg (fun y ↦ y - label (j+1)) eq.symm)
  refine ⟨(range m).biUnion W,⟨?_,?_⟩,fun _ t ↦ ?_⟩
  · obtain ⟨e,he⟩ := T.run_ne (parts 0 pos).2.2
    exact ⟨e,mem_biUnion.mpr ⟨0,mem_range.mpr pos,he⟩⟩
  · rw [sum_biUnion]
    · rw [sum_congr rfl (fun i h ↦ sums i (mem_range.mp h))]
      have q : label 0 = label m := by simp [label,post,pos.ne,endR,h₀]
      simpa only [neg_sub_neg,q,sub_self] using sum_range_sub (fun i ↦ -label i) m
    intro i hi j hj n
    have u := mem_range.mp hi
    have v := mem_range.mp hj
    exact (tracksApart o.layout c u v n).mono ((inc _ u).trans (P.area_sub o.layout c sub u))
      ((inc _ v).trans (P.area_sub o.layout c sub v))
  obtain ⟨i,hi,v⟩ := mem_biUnion.mp t
  exact ⟨i,mem_range.mp hi,inc _ (mem_range.mp hi) v⟩

end Packet
end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
