import GeneralDeltaChallenges.Faces

/-! # Inserting an isolated vertex splits a rim gap into two copies -/

namespace GroupOptimization.GeneralDeltaIP.Faces

open Relations WallGraph Angular
open scoped Classical

variable {E V F : Type} {n : ℕ} {a b : E → V} {H : Set E} {s : V}
    {c d : E → F} {p : Fin (n+1) → V} {q : Fin (n+1) → F}

private theorem start (x : V) (p : Fin (n+1) → V) :
    (Fin.cons x p : Fin (n+2) → V) (finRotate _ 0) = p 0 := by
  have turn : finRotate (n+2) 0 = (0 : Fin (n+1)).succ := by
    change finRotate _ (Fin.castSucc 0) = _
    simp
  rw [turn,Fin.cons_succ]

private theorem next (x : V) (p : Fin (n+1) → V) (i : Fin n) :
    (Fin.cons x p : Fin (n+2) → V) (finRotate _ i.castSucc.succ) = p i.succ := by
  have turn (j : Fin (n+1)) : finRotate _ j.castSucc = j.succ := by simp
  rw [show i.castSucc.succ = i.succ.castSucc from rfl,turn i.succ,Fin.cons_succ]

private theorem back (x : V) (p : Fin (n+1) → V) :
    (Fin.cons x p : Fin (n+2) → V) (finRotate _ (Fin.last n).succ) = x := by
  rw [show (Fin.last n).succ = Fin.last (n+1) from rfl]
  simp

private theorem rim_add (s : V) (p : Fin (n+1) → V) (x : Bits V)
    (u : Bits (Fin (n+2))) :
    rim (Fin.cons s p) x u = rim p x (fun i ↦ u i.succ) +
      (x s + x (p 0)) * (u 0 + u (Fin.last n).succ) := by
  unfold rim
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  simp only [Fin.cons_zero,Fin.cons_succ,start,next,back]
  have turn (i : Fin n) : finRotate _ i.castSucc = i.succ := by simp
  have last : finRotate _ (Fin.last n) = 0 := by simp
  simp only [turn,last]
  ring_nf
  simp [show (2 : ZMod 2) = 0 by decide]

private theorem no_edge (off : s ∉ vertices a b H) (e : E) (he : e ∈ H) :
    ¬ incident a b s e := by
  rintro (h|h)
  · exact off (.inl ⟨e,he,h⟩)
  exact off (.inr ⟨e,he,h⟩)

private theorem gap_eq [Fintype E] (off : s ∉ vertices a b H) (fresh : s ∉ Set.range p)
    {z : Bits E} {u : Bits (Fin (n+2))} (bal : cycle a b H (Fin.cons s p) z u) :
    u 0 = u (Fin.last n).succ := by
  let x : Bits V := Pi.single s 1
  have edges : Surface.word a b H x = 0 := by
    funext e
    change H.indicator (Clique.cuts a b x) e = 0
    by_cases h : e ∈ H
    · rw [Set.indicator_of_mem h]
      change x (a e) + x (b e) = 0
      have left : a e ≠ s := fun eq ↦ no_edge off e h (.inl eq)
      have right : b e ≠ s := fun eq ↦ no_edge off e h (.inr eq)
      simp [x,left,right]
    exact Set.indicator_of_notMem h _
  have zero (i) : x (p i) = 0 := Pi.single_eq_of_ne (fun eq ↦ fresh ⟨i,eq⟩) _
  have eq := bal x
  rw [edges,zero_dotProduct,zero_add,rim_add] at eq
  have one : x s = 1 := Pi.single_eq_same _ _
  simp only [rim,zero,one,add_zero,zero_mul,Finset.sum_const_zero,zero_add,one_mul] at eq
  exact add_right_cancel (eq.trans (CharTwo.add_self_eq_zero _).symm)

private theorem around_cons (off : s ∉ vertices a b H) (fresh : s ∉ Set.range p)
    (old : adjacent a b H p c d q) :
    adjacent a b H (Fin.cons s p) c d (Fin.cons (q (Fin.last n)) q) := by
  intro v f flat
  by_cases eq : s = v
  · subst v
    refine ⟨f (q (Fin.last n)),fun e he h ↦ (no_edge off e he h).elim,?_⟩
    intro i hit
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      cases i using Fin.lastCases with
      | last => simp
      | cast i =>
        rw [Fin.cons_succ,next] at hit
        exact (hit.elim (fun h ↦ fresh ⟨_,h⟩) (fun h ↦ fresh ⟨_,h⟩)).elim
  obtain ⟨z,edges,faces⟩ := old v f flat
  refine ⟨z,edges,?_⟩
  intro i hit
  cases i using Fin.cases with
  | zero =>
    rw [Fin.cons_zero,start] at hit
    rw [Fin.cons_zero]
    exact faces _ (Or.inr (by simpa using hit.resolve_left eq))
  | succ i =>
    rw [Fin.cons_succ] at hit ⊢
    cases i using Fin.lastCases with
    | last =>
      rw [back] at hit
      exact faces _ (Or.inl (hit.resolve_right eq))
    | cast i =>
      rw [next] at hit
      apply faces
      simpa using hit

private theorem add_first [Fintype E] {p : Fin 0 → V} {q : Fin 0 → F}
    (off : s ∉ vertices a b H) (old : Witness a b H p c d q) (o : F) :
    Witness a b H (Fin.cons s p) c d (fun _ ↦ o) := by
  constructor
  · intro z u
    have eq : cycle a b H (Fin.cons s p) z u ↔ cycle a b H p z 0 := by
      simp [cycle,rim,CharTwo.add_self_eq_zero]
    rw [eq,old.law]
    constructor
    · rintro ⟨f,edges,_⟩
      refine ⟨fun v ↦ f v + (f o + u 0),?_,?_⟩
      · intro e he
        rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero,edges e he]
      funext i
      have eq : i = 0 := by omega
      rw [eq]
      change f o + (f o + u 0) = _
      rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add]
    rintro ⟨f,edges,_⟩
    exact ⟨f,edges,funext fun i ↦ Fin.elim0 i⟩
  intro v f flat
  by_cases eq : s = v
  · subst v
    exact ⟨f o,fun e he h ↦ (no_edge off e he h).elim,fun _ _ ↦ rfl⟩
  obtain ⟨z,edges,_⟩ := old.around v f flat
  refine ⟨z,edges,?_⟩
  intro i hit
  have all (j : Fin (0+1)) : (Fin.cons s p : Fin (0+1) → V) j = s := by
    rw [show j = 0 by omega,Fin.cons_zero]
  simp [all,eq] at hit

theorem isolated : Isolated := by
  rintro E V _ n a b p H s off fresh ⟨F,inst,live,c,d,q,old⟩
  cases n with
  | zero =>
    exact ⟨F,inst,live,c,d,_,add_first off old (Classical.choice live)⟩
  | succ n =>
    refine ⟨F,inst,live,c,d,_,?_,around_cons off fresh old.around⟩
    intro z u
    have balance (eq : u 0 = u (Fin.last n).succ) :
        cycle a b H (Fin.cons s p) z u ↔ cycle a b H p z (fun i ↦ u i.succ) := by
      simp only [cycle,rim_add,eq,CharTwo.add_self_eq_zero,mul_zero,add_zero]
    constructor
    · intro bal
      have eq := gap_eq off fresh bal
      obtain ⟨f,edges,read⟩ := (old.law _ _).mp ((balance eq).mp bal)
      refine ⟨f,edges,?_⟩
      funext i
      cases i using Fin.cases with
      | zero => exact (congrFun read (Fin.last n)).trans eq.symm
      | succ i => exact congrFun read i
    rintro ⟨f,edges,read⟩
    have eq : u 0 = u (Fin.last n).succ := by
      rw [← read]
      simp
    apply (balance eq).mpr
    exact (old.law _ _).mpr ⟨f,edges,funext fun i ↦ congrFun read i.succ⟩

end GroupOptimization.GeneralDeltaIP.Faces
