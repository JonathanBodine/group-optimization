import GeneralDeltaIP.FlowRestrict.Menu

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Limit

variable {G : Type} [AddCommGroup G] {g n r D : ℕ} {J : Instance G}


variable (e : Fin g ≃ G) (D : ℕ) {C : Rule J} {H : AddSubgroup G} (p : Good r C H)

def restore (y : Pick (menu e D p)) : J.Word := fun i ↦ read e D p i (y i)

theorem allowed (y : Pick (menu e D p)) : J.allowed C.F C.U (restore e D p y) := by
  intro i hi
  obtain ⟨h,_,b,_⟩ := (mem_filter.mp (mem e D p i (y i))).2.resolve_left hi
  exact ⟨h,(mem_filter.mp b).2.2⟩

theorem capture (y : J.Word) (h : J.allowed C.F C.U y)
    (l : J.inexpensive D (2^bound g D) C.T y) :
    ∃ x : Pick (menu e D p), restore e D p x = y := by
  have sel (i : Fin J.s) : ∃ j, read e D p i j = y i := by
    apply onto
    refine mem_filter.mpr ⟨mem_univ _,or_iff_not_imp_left.mpr fun ne ↦ ?_⟩
    obtain ⟨a,b⟩ := h i ne
    obtain ⟨c,d,u⟩ := l i ne
    exact ⟨a,u.trans (low e D C i p.pos),mem_filter.mpr ⟨mem_univ _,c,b⟩,
      d.trans (low e D C i p.pos)⟩
  choose x hx using sel
  exact ⟨x,funext hx⟩

theorem marks (y : Pick (menu e D p)) :
    ↑(mark (menu e D p) y) = (∑ j, J.shift j (restore e D p y j)) -
      correction C.π C.σ (total J.A (menu e D p) y) := by
  have ev (i) : even (emit (J.A i) ((menu e D p i).q (y i))) :=
    even_key i p.ok (read e D p i (y i))
  rw [mark,sub_sum,total,corr_sum C.π C.σ ev,← sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ mark_read e D p i (y i)

theorem solve {a : G} {d : Fin J.n → ℤ} {yes : Prop} {y : Pick (menu e D p)}
    (h : answer J.A (menu e D p) d (lower H (a - correction C.π C.σ d)) yes y) :
    let x := restore e D p y
    let b := yes ∧ a - correction C.π C.σ d ∈ H
    (b → (∑ i, J.contrib i (x i)) = d ∧ (∑ i, J.shift i (x i)) = a ∧ J.allowed C.F C.U x) ∧
      ∀ z : J.Word, (∑ i, J.contrib i (z i)) = d → (∑ i, J.shift i (z i)) = a →
        J.allowed C.F C.U z → J.inexpensive D (2^bound g D) C.T z →
        b ∧ cost J.T x ≤ cost J.T z := by
  constructor
  · rintro ⟨hy,mem⟩
    obtain ⟨t,m⟩ := h.1 hy
    have eq := marks e D p y
    rw [t,m,lower_val mem] at eq
    exact ⟨t,sub_left_inj.mp eq.symm,allowed e D p y⟩
  intro z t m hz cheap
  obtain ⟨w,rfl⟩ := capture e D p z hz cheap
  change total J.A (menu e D p) w = d at t
  have eq := marks e D p w
  rw [t,m] at eq
  have mem : a - correction C.π C.σ d ∈ H := eq ▸ (mark (menu e D p) w).property
  have lab : mark (menu e D p) w = lower H (a - correction C.π C.σ d) :=
    Subtype.ext (eq.trans (lower_val mem).symm)
  obtain ⟨ok,cost⟩ := h.2 w t lab
  exact ⟨⟨ok,mem⟩,cost⟩

end Limit

end GroupOptimization.GeneralDeltaIP.Flow.Tables
