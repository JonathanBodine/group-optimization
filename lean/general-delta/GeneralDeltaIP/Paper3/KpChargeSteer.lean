import GeneralDeltaIP.Paper3.KpChargeStar

/-!
# Forcing odd star-center charge without changing the exposed links
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Charge

open Matrix Binary Relations Block Clique Function
open Module (finrank)
open scoped Classical


variable {E M : Type} {k : ℕ} {X : Space E} {D : Set E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R T Y : Set M} {i : E} {j : M → E} {w : Bits E} {a b : M}

theorem replace (s : Slots X D f T j) {e : E} (he : e ∈ D) (off : e ∉ j '' T)
    (read : ∀ x ∈ X, x e = f x a) : Slots X D f T (update j a e) := by
  refine ⟨?_,?_,?_⟩
  · intro b hb
    by_cases h : b = a
    · simpa [h] using he
    simpa [h] using s.inside b hb
  · intro b hb c hc eq
    by_cases ba : b = a
    · by_cases ca : c = a
      · exact ba.trans ca.symm
      exact (off ⟨c,hc,by simpa [ba,ca] using eq.symm⟩).elim
    by_cases ca : c = a
    · exact (off ⟨b,hb,by simpa [ba,ca] using eq⟩).elim
    exact s.inj hb hc (by simpa [ba,ca] using eq)
  intro b hb x hx
  by_cases ba : b = a
  · simpa [ba] using read x hx
  simpa [ba] using s.value b hb x hx

variable [Fintype M]

/-- A star section is covered by alternative choices of slots. Only one
transversal needs to be chosen in advance. -/
structure Equipped (X : Space E) (D : Set E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R T : Set M) : Prop extends Frame X D f g R T where
  slots : ∃ j, Slots X D f T j
  cover : ∀ e ∈ D, ∃ a ∈ T, ∀ x ∈ X, x e = f x a

theorem all_even (d : Frame X D f g R T) {y : Bits M} (sub : support y ⊆ T)
    (even : ∑ a, y a = 0) : y ∈ X.map f := by
  obtain ⟨b,hb⟩ := d.many.nonempty
  have mem : ∑ a, y a • pair a b ∈ X.map f := by
    apply Submodule.sum_mem
    intro a _
    by_cases nz : y a ≠ 0
    · apply Submodule.smul_mem
      by_cases eq : a = b
      · have bb : pair b b = 0 := by ext t; simp [pair,CharTwo.add_self_eq_zero]
        rw [eq,bb]
        exact Submodule.zero_mem _
      obtain ⟨x,hx,e,_⟩ := d.through a (sub nz) b hb eq
      exact ⟨x,hx,e⟩
    rw [not_ne_iff.mp nz,zero_smul]
    exact Submodule.zero_mem _
  have form : ∑ a, y a • (Pi.single a 1 : Bits M) = y := by
    ext a
    simp [Finset.sum_apply,Pi.single_apply]
  simp only [pair,smul_add,Finset.sum_add_distrib,form,← Finset.sum_smul,
    even,zero_smul,add_zero] at mem
  exact mem

theorem changed {e : E} (ha : a ∈ T) (ne : w e ≠ w (j a)) (old : ∑ x, plot T j w x = 0) :
    ∑ x, plot T (update j a e) w x = 1 := by
  let j' := update j a e
  have diff : ∑ x, (plot T j' w x - plot T j w x) = 1 := by
    rw [Fintype.sum_eq_single a]
    · rw [plot_apply _ ha,plot_apply _ ha]
      apply nz_one
      rw [sub_ne_zero]
      simpa [j'] using ne
    intro x hx
    by_cases h : x ∈ T
    · rw [plot_apply _ h,plot_apply _ h,show j' x = j x from update_of_ne hx _ _,sub_self]
    rw [plot_off _ h,plot_off _ h,sub_self]
  rwa [Finset.sum_sub_distrib,old,sub_zero] at diff

/-- If the current choice sees an even word, match its contact values by
a section word. At a discrepancy, switching that single slot changes parity. -/
theorem steer (d : Equipped X D f g R T) (sub : support w ⊆ D) :
    ∃ j, Slots X D f T j ∧ (w ∉ X → ∑ a, plot T j w a = 1) := by
  obtain ⟨j,s⟩ := d.slots
  by_cases act : w ∉ X
  · by_cases ev : ∑ a, plot T j w a = 0
    · have le : support (plot T j w) ⊆ T := Set.support_indicator_subset ..
      obtain ⟨z,hz,eq⟩ := all_even d.toFrame le ev
      obtain ⟨e,ne⟩ := Function.ne_iff.mp (show w ≠ z from fun h ↦ act (h.symm ▸ hz))
      have de : e ∈ D := by
        by_contra out
        have a : w e = 0 := not_ne_iff.mp (fun n ↦ out (sub n))
        have b : z e = 0 := not_ne_iff.mp (fun n ↦ out (d.inside _ hz n))
        exact ne (a.trans b.symm)
      have outside : e ∉ j '' T := by
        rintro ⟨a,ha,rfl⟩
        exact ne ((s.value a ha z hz).trans ((congrFun eq a).trans (plot_apply _ ha))).symm
      obtain ⟨a,ha,reads⟩ := d.cover e de
      have diff : w e ≠ w (j a) := by rwa [reads _ hz,eq,plot_apply _ ha] at ne
      exact ⟨update j a e,replace s de outside reads,fun _ ↦ changed ha diff ev⟩
    exact ⟨j,s,fun _ ↦ nz_one ev⟩
  exact ⟨j,s,fun h ↦ (act h).elim⟩

variable [Fintype E] {t : E → E}

theorem armed (vis : Visible X t f g R Y) (part : D ⊆ t ⁻¹' {i})
    (d : Equipped (center (privateSpace X t i) Dᶜ) D f g R (sees X t f R i))
    (sub : support w ⊆ t ⁻¹' {i}) :
    ∃ c : Choice X t f g R Y i, w ∉ privateSpace X t i → c.resp w (.inr i) = 1 := by
  obtain ⟨a,ha⟩ := d.many.nonempty
  obtain ⟨j,s⟩ := d.slots
  obtain ⟨p,busy⟩ := pivot (Spokes.component vis ha) sub part ⟨j a,s.inside a ha⟩
  obtain ⟨b,slots,hit⟩ := steer d (p.supported w)
  refine ⟨expand p (starCore d.toFrame slots Y i) vis part,?_⟩
  intro act
  exact (expand_star p (starCore d.toFrame slots Y i) vis part w).trans
    ((star_apply (T := sees X t f R i) (j := b) (i := i) (p.residue w)).trans (hit (busy act)))

end Kp.Charge

end GroupOptimization.GeneralDeltaIP.Paper.S3
