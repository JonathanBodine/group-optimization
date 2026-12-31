import GeneralDeltaChallenges.RuralRails
import GeneralDeltaIP.WallGraphSector.Results
import GeneralDeltaIP.WallGraphTravel.Results

/-! # Cutting an exposed path at three contacts and comparing exit orders -/

namespace GroupOptimization.GeneralDeltaIP.Rural

open WallGraph Torso

variable {E V : Type} {a b : E → V} {H : Set E} {U B : Set V} {x : V}

theorem sections : Sections := by
  intro E V n a b H A p walk inside i j k ij jk
  let l : Fin (n+1) := ⟨i.val+1,by omega⟩
  let r : Fin (n+1) := ⟨k.val-1,by omega⟩
  have il : i < l := Nat.lt_succ_self _
  have lj : l ≤ j := ij
  have jr : j ≤ r := by change j.val ≤ k.val-1; omega
  have rk : r < k := by change k.val-1 < k.val; omega
  let part (u v : Fin (n+1)) := p '' Set.Icc u v
  have sub (u v) : part u v ⊆ A \ (A \ Set.range p) := by
    rintro _ ⟨q,_,rfl⟩
    exact ⟨inside ⟨q,rfl⟩,fun h ↦ h.2 ⟨q,rfl⟩⟩
  have apart (u v w z) (lt : v < w) : Disjoint (part u v) (part w z) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨q,hq,rfl⟩ ⟨d,hd,eq⟩
    exact lt.not_ge ((hd.1.trans (walk.1 eq).le).trans hq.2)
  have center := traceWalk a b H n p walk l r (lj.trans jr)
  have before : Adj a b H (p l) (p i) :=
    (walk.2 ⟨i.val,by omega⟩).flip
  have after : Adj a b H (p r) (p k) := by
    let u : Fin n := ⟨k.val-1,by omega⟩
    have eq : u.succ = k := Fin.ext (by rw [Fin.val_succ]; change k.val-1+1 = _; omega)
    exact eq ▸ walk.2 u
  exact ⟨part 0 i,part l r,part k (Fin.last n),sub _ _,sub _ _,sub _ _,
    apart _ _ _ _ il,apart _ _ _ _ rk,apart _ _ _ _ (ij.trans jk),
    ⟨0,⟨le_rfl,Fin.zero_le _⟩,rfl⟩,⟨_,⟨Fin.le_last _,le_rfl⟩,rfl⟩,
    ⟨i,⟨Fin.zero_le _,le_rfl⟩,rfl⟩,⟨j,⟨lj,jr⟩,rfl⟩,⟨k,⟨le_rfl,Fin.le_last _⟩,rfl⟩,
    traceWalk a b H n p walk 0 i (Fin.zero_le _),center,
    traceWalk a b H n p walk k _ (Fin.le_last _),
    center.adjoin ⟨l,⟨le_rfl,lj.trans jr⟩,rfl⟩ before,
    center.adjoin ⟨r,⟨lj.trans jr,le_rfl⟩,rfl⟩ after⟩

private theorem attach (tu : Tied a b H U) (hx : x ∈ U) (tb : Tied a b H (insert x B)) :
    Tied a b H (U ∪ B) := by
  have eq : U ∪ insert x B = U ∪ B := by
    ext i
    simp only [Set.mem_union,Set.mem_insert_iff]
    exact ⟨fun h ↦ h.elim Or.inl (fun e ↦ e.elim (by rintro rfl; exact Or.inl hx) Or.inr),
      fun h ↦ h.imp_right Or.inr⟩
  rw [← eq]
  exact tu.merge tb ⟨x,hx,Or.inl rfl⟩

private theorem via (tu : Tied a b H U) (hx : x ∈ U) (tb : Tied a b H B)
    (hit : hits a b H B x) : Tied a b H (U ∪ B) := by
  obtain ⟨y,hy,edge⟩ := hit
  exact attach tu hx (tb.adjoin hy edge)

theorem both : Both := by
  rintro E V n a b H A D s t x y z w P M Q S T sub rail fork ⟨_,hs,i,rfl⟩ unc
  obtain ⟨_,ht,j,rfl⟩ := fork.exits
  have block (L R B C : Set V) (u v : Fin n) (lt : u < v)
      (left : L ⊆ A \ D) (right : R ⊆ A \ D) (base : B ⊆ D) (top : C ⊆ D)
      (sep : Disjoint L R) (diff : Disjoint B C)
      (first : s ∈ L) (last : t ∈ R) (hu : w u ∈ B) (hv : w v ∈ C)
      (conn : Tied a b H (L ∪ B)) (conn' : Tied a b H (R ∪ C)) : False := by
    have apart : Disjoint (L ∪ B) (R ∪ C) := by
      apply Set.disjoint_left.mpr
      rintro p (hl | hb) (hr | hc)
      · exact Set.disjoint_left.mp sep hl hr
      · exact (left hl).2 (top hc)
      · exact (right hr).2 (base hb)
      exact Set.disjoint_left.mp diff hb hc
    have hit := unc _ (Set.union_subset (left.trans Set.sdiff_subset) (base.trans sub))
      _ (Set.union_subset (right.trans Set.sdiff_subset) (top.trans sub)) conn conn' apart
      0 (Fin.succ 0) u.succ.succ v.succ.succ (Fin.succ_pos _)
      (Fin.succ_lt_succ_iff.mpr (Fin.succ_pos _))
      (Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr lt))
    simp only [ring,Fin.cons_zero,Fin.cons_succ] at hit
    exact hit (Or.inl first) (Or.inl last) (Or.inr hu) (Or.inr hv)
  rcases lt_trichotomy i j with lt | eq | gt
  · exact block P (Q ∪ M) S T i j lt rail.one (Set.union_subset rail.three rail.two)
      fork.first fork.second (rail.pq.sup_right rail.pm) fork.apart
      rail.start (Or.inl rail.last) hs ht
      (via rail.left rail.first fork.tied fork.left)
      (via (attach rail.right rail.third rail.after) (Or.inr rail.middle) fork.connected fork.middle)
  · exact Set.disjoint_left.mp fork.apart hs (eq.symm ▸ ht)
  exact block (P ∪ M) Q T S j i gt (Set.union_subset rail.one rail.two) rail.three
    fork.second fork.first (rail.pq.sup_left rail.mq) fork.apart.symm
    (Or.inl rail.start) rail.last ht hs
    (via (attach rail.left rail.first rail.before) (Or.inr rail.middle) fork.connected fork.middle)
    (via rail.right rail.third fork.tied fork.right)

end GroupOptimization.GeneralDeltaIP.Rural
