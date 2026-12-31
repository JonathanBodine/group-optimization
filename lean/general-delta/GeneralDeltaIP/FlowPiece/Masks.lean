import GeneralDeltaIP.FlowPiece.Potential

/-! # Selecting the unique repeated orientation when mates are separated -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Atlas

open Finset GainGraphs GroupSFM GroupSFM.Machine ResiduePatterns
open scoped Classical

variable {G : Type} [AddCommGroup G] {n r g P M B : ℕ}
  {J : Instance G} {E : Type} {R : J.Roots E} {A : Atlas J.n G}
  {b : ℚ} {H : AddSubgroup G}
  {o x y z : State (Fin J.n)} {X Y : Finset (State (Fin J.n))}

open Terminals

def Flag (A : Atlas n G) (X Y : Finset (State (Fin n))) (T : Path n) (k : Fin 3) (d : Bool) :=
  ∃ v s, T k = some (v,s) ∧ A.Fresh X Y v ∧ ((v,s) ∈ X \ Y ↔ d = true)

def mask (A : Atlas n G) (X Y : Finset (State (Fin n))) (T : Path n) :=
  univ.filter fun k ↦ ∃ d, A.Flag X Y T k d ∧
    (Paired (X \ Y) ∨ ∃ j, j ≠ k ∧ A.Flag X Y T j d)

omit [AddCommGroup G] in
theorem slots {i : Fin J.s} {k : Fin 3} (h : k ∈ A.mask X Y (J.A i)) :
    ∃ v s, J.A i k = some (v,s) ∧ A.Fresh X Y v := by
  obtain ⟨_,⟨v,s,eq,f,_⟩,_⟩ := (mem_filter.mp h).2
  exact ⟨v,s,eq,f⟩

theorem slots_cover (u : E) (left : A.Fresh X Y (R.dart u).tail.1)
    (right : A.Fresh X Y (R.dart u).head.1)
    (cx : ∀ a, ¬ crosses R.graph X (u,a)) (cy : ∀ a, ¬ crosses R.graph Y (u,a)) :
    R.plus u ∈ A.mask X Y (J.A (R.table u)) ∧
    R.minus u ∈ A.mask X Y (J.A (R.table u)) := by
  have ne : R.plus u ≠ R.minus u := by
    intro eq
    have h := R.atPlus u
    rw [eq,R.atMinus] at h
    exact (R.dart u).diff (congrArg Prod.fst (Option.some.inj h.symm))
  have mx : (R.dart u).tail ∈ X ↔ (R.dart u).head ∈ X := not_not.mp (cx true)
  have my : (R.dart u).tail ∈ Y ↔ (R.dart u).head ∈ Y := not_not.mp (cy true)
  let d := decide ((R.dart u).tail ∈ X \ Y)
  have l : A.Flag X Y (J.A (R.table u)) (R.plus u) d :=
    ⟨_,_,R.atPlus u,left,by simp [d]⟩
  have r : A.Flag X Y (J.A (R.table u)) (R.minus u) d :=
    ⟨_,_,R.atMinus u,right,by simp [d,mx,my]⟩
  exact ⟨mem_filter.mpr ⟨mem_univ _,d,l,Or.inr ⟨_,ne.symm,r⟩⟩,
    mem_filter.mpr ⟨mem_univ _,d,r,Or.inr ⟨_,ne,l⟩⟩⟩

omit [AddCommGroup G] in
private theorem flag_eq {i : Fin J.s} {k : Fin 3} {d e : Bool}
    (h : A.Flag X Y (J.A i) k d) (h' : A.Flag X Y (J.A i) k e) : d = e := by
  obtain ⟨v,s,p,_,q⟩ := h
  obtain ⟨w,t,p',_,q'⟩ := h'
  rw [Option.some.inj (p.symm.trans p')] at q
  exact Bool.eq_iff_iff.mpr (q.symm.trans q')

omit [AddCommGroup G] in
theorem align {i : Fin J.s} {k l : Fin 3} (left : J.A i k = some x) (right : J.A i l = some y)
    (hk : k ∈ A.mask X Y (J.A i)) (hl : l ∈ A.mask X Y (J.A i)) :
    A.Fresh X Y x.1 ∧ A.Fresh X Y y.1 ∧
      (Paired (X \ Y) ∨ (x ∈ X \ Y ↔ y ∈ X \ Y)) := by
  obtain ⟨d,hk,pk⟩ := (mem_filter.mp hk).2
  obtain ⟨e,hl,pl⟩ := (mem_filter.mp hl).2
  have info {a : Fin 3} {v : State (Fin J.n)} {d : Bool}
      (m : J.A i a = some v) (h : A.Flag X Y (J.A i) a d) :
      A.Fresh X Y v.1 ∧ (v ∈ X \ Y ↔ d = true) := by
    obtain ⟨w,s,p,q,g⟩ := h
    rw [Option.some.inj (m.symm.trans p)]
    exact ⟨q,g⟩
  obtain ⟨fx,hx⟩ := info left hk
  obtain ⟨fy,hy⟩ := info right hl
  refine ⟨fx,fy,?_⟩
  rcases pk with p | ⟨a,na,fa⟩
  · exact Or.inl p
  rcases pl with p | ⟨b,nb,fb⟩
  · exact Or.inl p
  right
  have eq : d = e := by
    have cases : k = l ∨ k = b ∨ a = l ∨ a = b := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact flag_eq hk hl
    · exact flag_eq hk fb
    · exact flag_eq fa hl
    exact flag_eq fa fb
  rw [hx,hy,eq]

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Atlas
