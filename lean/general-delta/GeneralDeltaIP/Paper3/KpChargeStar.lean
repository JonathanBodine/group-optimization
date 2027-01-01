import GeneralDeltaIP.Paper3.KpChargeExpand

/-!
# A physical star from a system of contact slots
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

/-- One actual label for each contact and no label used twice. -/
structure Slots (X : Space E) (D : Set E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (T : Set M) (j : M → E) : Prop where
  inside : ∀ a ∈ T, j a ∈ D
  inj : Set.InjOn j T
  value : ∀ a ∈ T, ∀ x ∈ X, x (j a) = f x a

def plot (T : Set M) (j : M → E) : Bits E →ₗ[ZMod 2] Bits M :=
  (Pair.Presentation.mask T).comp (LinearMap.funLeft _ _ j)

theorem plot_apply (w : Bits E) (h : a ∈ T) : plot T j w a = w (j a) :=
  Set.indicator_of_mem h _

theorem plot_off (w : Bits E) (h : a ∉ T) : plot T j w a = 0 :=
  Set.indicator_of_notMem h _

theorem plot_single (s : Slots X D f T j) (ha : a ∈ T) :
    plot T j (Pi.single (j a) 1) = Pi.single a 1 := by
  ext b
  by_cases eq : b = a
  · subst b
    rw [plot_apply _ ha,Pi.single_eq_same,Pi.single_eq_same]
  rw [Pi.single_eq_of_ne eq]
  by_cases hb : b ∈ T
  · rw [plot_apply _ hb,Pi.single_eq_of_ne (fun h ↦ eq (s.inj hb ha h))]
  exact plot_off _ hb

theorem plot_hidden {e : E} (h : e ∉ j '' T) : plot T j (Pi.single e 1) = 0 := by
  ext a
  by_cases ha : a ∈ T
  · rw [plot_apply _ ha,Pi.single_eq_of_ne (fun eq ↦ h ⟨a,ha,eq⟩)]
    rfl
  exact plot_off _ ha

variable [Fintype M]

structure Frame (X : Space E) (D : Set E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R T : Set M) : Prop where
  many : T.Nontrivial
  sub : T ⊆ R
  inside : ∀ x ∈ X, support x ⊆ D
  live : ∀ x ∈ X, support (f x) ⊆ T
  even : ∀ x ∈ X, ∑ a, f x a = 0
  through : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∃ x ∈ X, f x = pair a b ∧ g x = 0

def star (T : Set M) (i : E) (j : M → E) : Bits E →ₗ[ZMod 2] Bits (M ⊕ E) where
  toFun w := Sum.elim (plot T j w) (Pi.single i (∑ a, plot T j w a))
  map_add' x y := by
    funext z
    rcases z with a|e
    · simp
    by_cases h : e = i <;> simp [h,Finset.sum_add_distrib]
  map_smul' r x := by
    funext z
    rcases z with a|e
    · simp
    by_cases h : e = i <;> simp [h,Finset.mul_sum]

theorem star_apply (w : Bits E) : star T i j w (.inr i) = ∑ a, plot T j w a :=
  Pi.single_eq_same ..

theorem star_support (w : Bits E) : support (star T i j w) ⊆ Sum.inl '' T ∪ {Sum.inr i} := by
  rintro (a|e) nz
  · exact .inl ⟨a,by_contra fun bad ↦ nz (plot_off _ bad),rfl⟩
  exact .inr (by_contra fun ne ↦ nz
    (Pi.single_eq_of_ne (show e ≠ i from fun eq ↦ ne (congrArg Sum.inr eq)) _))

theorem star_single (s : Slots X D f T j) (ha : a ∈ T) :
    star T i j (Pi.single (j a) 1) = pair (.inl a) (.inr i) := by
  change Sum.elim (plot T j (Pi.single (j a) 1)) (Pi.single i _) = _
  rw [plot_single s ha]
  ext z
  cases z <;> simp [pair,Pi.single_apply]

theorem star_hidden {e : E} (h : e ∉ j '' T) : star T i j (Pi.single e 1) = 0 := by
  change Sum.elim (plot T j (Pi.single e 1)) (Pi.single i _) = _
  rw [plot_hidden h]
  simp

theorem star_conserve (d : Frame X D f g R T) (s : Slots X D f T j) (hw : w ∈ X) :
    star T i j w = ordinary R f w := by
  have eq : plot T j w = f w := by
    ext a
    by_cases ha : a ∈ T
    · exact (plot_apply _ ha).trans (s.value _ ha _ hw)
    exact (plot_off _ ha).trans (not_ne_iff.mp (fun nz ↦ ha (d.live _ hw nz))).symm
  change Sum.elim (plot T j w) (Pi.single i _) = _
  rw [ordinary_eq,Set.indicator_eq_self.mpr ((d.live _ hw).trans d.sub),eq,d.even _ hw]
  simp

theorem pair_dot (a b : M) (p : Bits M) : pair a b ⬝ᵥ p = p a + p b := by
  rw [pair,add_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul]

variable [Fintype E]

theorem clean_prices (d : Frame X D f g R T) (s : Slots X D f T j)
    (p : Bits M) (u : Bits (Fin k)) (x : Bits E) (tr : Traced X f g x p u)
    (off : ∀ e ∈ D \ (j '' T), x e = 0) :
    ∃ c : ZMod 2, ∀ a ∈ T, x (j a) = p a + c := by
  obtain ⟨b,hb⟩ := d.many.nonempty
  refine ⟨x (j b) + p b,?_⟩
  intro a ha
  by_cases eq : a = b
  · subst a
    exact (by decide : ∀ s t : ZMod 2, s = t + (s + t)) _ _
  obtain ⟨z,hz,fz,gz⟩ := d.through a ha b hb eq
  have ab : z ⬝ᵥ x = pair (j a) (j b) ⬝ᵥ x := by
    apply Finset.sum_congr rfl
    intro e _
    by_cases mem : e ∈ j '' T
    · obtain ⟨v,hv,rfl⟩ := mem
      rw [s.value v hv z hz,fz]
      have va : j v = j a ↔ v = a := ⟨s.inj hv ha,congrArg j⟩
      have vb : j v = j b ↔ v = b := ⟨s.inj hv hb,congrArg j⟩
      simp [pair,Pi.single_apply,va,vb]
    by_cases ed : e ∈ D
    · rw [off e ⟨ed,mem⟩,mul_zero,mul_zero]
    have zero : z e = 0 := not_ne_iff.mp (fun nz ↦ ed (d.inside z hz nz))
    have ma : e ≠ j a := fun h ↦ mem ⟨a,ha,h.symm⟩
    have mb : e ≠ j b := fun h ↦ mem ⟨b,hb,h.symm⟩
    simp [zero,pair,ma,mb]
  rw [tr _ hz,fz,gz,zero_dotProduct,add_zero,pair_dot,pair_dot] at ab
  exact (by decide : ∀ a b c d : ZMod 2, a+b = c+d → c = a+(d+b)) _ _ _ _ ab

def starCore (d : Frame X D f g R T) (s : Slots X D f T j) (Y : Set M) (i : E) :
    Core X D f g R Y i T where
  pins := D \ (j '' T)
  inside := Set.sdiff_subset
  resp := star T i j
  support := star_support
  kills := fun _ h ↦ star_hidden h.2
  conserve := fun _ h ↦ star_conserve d s h
  graph := .inl ⟨d.many,j,fun a ha ↦ ⟨s.inside a ha,star_single s ha⟩,clean_prices d s⟩
  read := by
    intro p _ x tr off
    obtain ⟨c,price⟩ := clean_prices d s p 0 x tr off
    refine ⟨fun _ ↦ c,?_⟩
    intro e he
    by_cases mem : e ∈ j '' T
    · obtain ⟨a,ha,rfl⟩ := mem
      rw [star_single s ha,pair_dot]
      exact price a ha
    rw [star_hidden mem,zero_dotProduct]
    exact off _ ⟨he,mem⟩

end Kp.Charge

end GroupOptimization.GeneralDeltaIP.Paper.S3
