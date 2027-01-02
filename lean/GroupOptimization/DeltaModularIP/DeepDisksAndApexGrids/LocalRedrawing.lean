import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.LocalRedrawingHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open scoped Classical Sym2
open Deep
open PlaneWall (Sphere)

variable {α β ι : Type}

open Relation (ReflTransGen)
open Real (pi)
open Topology

private lemma localRedrawing_aux_det {o a b : ℂ} (ha : a ≠ o) :
    angle o a b ∈ Set.Ioo 0 pi ↔
      0 < (b-o).im * (a-o).re - (b-o).re * (a-o).im := by
  let u := (b-o)/(a-o)
  have eq : 0 < u.im ↔ 0 < (b-o).im * (a-o).re - (b-o).re * (a-o).im := by
    rw [show u = (b-o)/(a-o) from rfl, Complex.div_im, ← sub_div]
    exact div_pos_iff_of_pos_right (Complex.normSq_pos.mpr (sub_ne_zero.mpr ha))
  rw [← eq]
  change (if u.arg < 0 then u.arg + 2*pi else u.arg) ∈ Set.Ioo 0 pi ↔ _
  have hπ := Real.pi_pos
  constructor
  · intro h
    have h' : u.arg ∈ Set.Ioo 0 pi := by
      split at h
      · have := Complex.neg_pi_lt_arg u
        linarith [h.2]
      exact h
    have hs := Real.sin_pos_of_pos_of_lt_pi h'.1 h'.2
    have ne : u ≠ 0 := by
      rintro he
      have := h'.1
      simp [he] at this
    rw [← Complex.norm_mul_sin_arg u]
    exact mul_pos (norm_pos_iff.mpr ne) hs
  intro h
  have pos : 0 ≤ u.arg := Complex.arg_nonneg_iff.mpr h.le
  rw [ite_eq_right pos.not_gt]
  exact ⟨pos.lt_of_ne fun e ↦ h.ne (Complex.arg_eq_zero_iff.mp e.symm).2.symm,
    Complex.arg_lt_pi_iff.mpr (.inr h.ne')⟩

private lemma localRedrawing_aux_between {o a b z : ℂ} (ha : a ≠ o) (hb : b ≠ o)
    (h : angle o a b ∈ Set.Ioo 0 pi) (hz : z ∈ openSegment ℝ a b) :
    z ≠ o ∧ 0 < angle o a z ∧ angle o a z < angle o a b := by
  obtain ⟨s,t,hs,ht,sum,rfl⟩ := hz
  let z := s • a + t • b
  have eq : z-o = s • (a-o) + t • (b-o) := by
    simp only [z, smul_sub]
    rw [show s • a - s • o + (t • b - t • o) =
        s • a + t • b - (s • o + t • o) by abel, ← add_smul, sum, one_smul]
  have det := (localRedrawing_aux_det ha).mp h
  have left : angle o a z ∈ Set.Ioo 0 pi := by
    apply (localRedrawing_aux_det ha).mpr
    rw [eq]
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    linarith only [mul_pos ht det]
  have ne : z ≠ o := by
    intro e
    have := left.1
    simp [e, angle] at this
  have right : angle o z b ∈ Set.Ioo 0 pi := by
    apply (localRedrawing_aux_det ne).mpr
    rw [eq]
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    linarith only [mul_pos hs det]
  refine ⟨ne, left.1, ?_⟩
  rw [localRedrawing_aux_add ha ne hb (by linarith [left.2, right.2])]
  exact lt_add_of_pos_right _ right.1

private lemma localRedrawing_aux_sector {o a b m z : ℂ} (ha : a ≠ o) (hb : b ≠ o)
    (hm : m ≠ o) (h : angle o a m = angle o a b / 2) (pos : 0 < angle o a b)
    (hz : z ∈ segment ℝ m a ∨ z ∈ segment ℝ m b) (na : z ≠ a) (nb : z ≠ b) :
    z ≠ o ∧ angle o a z ∈ Set.Ioo 0 (angle o a b) := by
  have lt := (localRedrawing_aux_range o a b).2
  have h' : angle o m b = angle o a b / 2 := by
    apply localRedrawing_aux_real ⟨by linarith, by linarith⟩
    rw [← h, localRedrawing_aux_coe hm hb, localRedrawing_aux_coe ha hm]
    have eq : (angle o a b : Real.Angle) = angle o a m + (angle o a m : Real.Angle) := by
      rw [← Real.Angle.coe_add, show angle o a m + angle o a m = angle o a b by linarith]
    rw [localRedrawing_aux_coe ha hb, localRedrawing_aux_coe ha hm] at eq
    exact sub_eq_iff_eq_add.mpr (by
      rw [← sub_add_cancel ((b-o).arg : Real.Angle) ((a-o).arg : Real.Angle), eq]; abel)
  by_cases e : z = m
  · subst z
    exact ⟨hm, by constructor <;> linarith⟩
  have op {v} (h : z ∈ segment ℝ m v) (ne : z ≠ v) : z ∈ openSegment ℝ m v := by
    obtain ⟨s, t, hs, ht, sum, he⟩ := h
    refine ⟨s, t, hs.lt_of_ne ?_, ht.lt_of_ne ?_, sum, he⟩
    · rintro rfl
      simp at sum
      exact ne (by simpa [sum] using he.symm)
    rintro rfl
    simp at sum
    exact e (by simpa [sum] using he.symm)
  rcases hz with hz | hz
  · have hh := op hz na
    rw [openSegment_symm] at hh
    obtain ⟨ne, l, r⟩ := localRedrawing_aux_between ha hm ⟨by linarith, by linarith⟩ hh
    exact ⟨ne, l, by linarith⟩
  obtain ⟨ne, l, r⟩ := localRedrawing_aux_between hm hb ⟨by linarith, by linarith⟩ (op hz nb)
  rw [localRedrawing_aux_add ha hm ne (by linarith)]
  exact ⟨ne, by constructor <;> linarith⟩

private lemma localRedrawing_aux_stable {o a : ℂ} {S : Set ℂ} (closed : IsClosed S)
    (d : Disjoint (segment ℝ o a) S) :
    ∀ᶠ m in 𝓝 o, Disjoint (segment ℝ m a) S := by
  let f : ℂ × unitInterval → ℂ := fun p ↦ (1 - p.2.val) • p.1 + p.2.val • a
  have hf : Continuous f := by unfold f; fun_prop
  have h := isClosedMap_fst_of_compactSpace _ (closed.preimage hf)
  have out : o ∉ Prod.fst '' (f ⁻¹' S) := by
    rintro ⟨⟨m,t⟩, ht, rfl⟩
    apply Set.disjoint_left.mp d _ ht
    rw [segment_eq_image]
    exact ⟨_, t.property, rfl⟩
  filter_upwards [h.isOpen_compl.mem_nhds out] with m hm
  rw [segment_eq_image]
  apply Set.disjoint_left.mpr
  rintro _ ⟨t, ht, rfl⟩ hs
  exact hm ⟨(m, ⟨t, ht⟩), hs, rfl⟩

private lemma localRedrawing_aux_closed (a b : ℂ) : IsClosed (segment ℝ a b) := by
  rw [segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

private def localRedrawing_aux_safe (H : SimpleGraph α) (p : α → ℂ) (y : α) (m : ℂ) :=
  (∀ z, z ≠ y → m ≠ p z) ∧
  (∀ u v, u ≠ y → v ≠ y → H.Adj u v → m ∉ segment ℝ (p u) (p v)) ∧
  (∀ a z, H.Adj y a → z ≠ y → z ≠ a → p z ∉ segment ℝ m (p a)) ∧
  ∀ a u v, H.Adj y a → H.Adj u v → u ≠ y → v ≠ y → u ≠ a → v ≠ a →
    Disjoint (segment ℝ m (p a)) (segment ℝ (p u) (p v))

private lemma localRedrawing_aux_near [Finite α] {H : SimpleGraph α} {p : α → ℂ}
    (hp : Straight H p) (y : α) : ∀ᶠ m in 𝓝 (p y), localRedrawing_aux_safe H p y m := by
  unfold localRedrawing_aux_safe
  simp only [Filter.eventually_and, Filter.eventually_all]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z h
    exact isClosed_singleton.isOpen_compl.mem_nhds
      (show p y ∉ ({p z} : Set ℂ) from hp.1.ne h.symm)
  · intro u v a b h
    exact (localRedrawing_aux_closed _ _).isOpen_compl.mem_nhds
      (show p y ∉ segment ℝ (p u) (p v) from fun e ↦
        (hp.2.1 _ _ h y e).elim a.symm b.symm)
  · intro a z h b c
    have dis : Disjoint (segment ℝ (p y) (p a)) {p z} := by
      apply Set.disjoint_left.mpr
      rintro _ he rfl
      exact (hp.2.1 _ _ h _ he).elim b c
    filter_upwards [localRedrawing_aux_stable isClosed_singleton dis] with m hm
    exact fun hz ↦ Set.disjoint_left.mp hm hz rfl
  intro a u v ha huv uy vy ua va
  apply localRedrawing_aux_stable (localRedrawing_aux_closed _ _)
  apply Set.disjoint_left.mpr
  intro z hz hw
  have ne : s(y,a) ≠ s(u,v) := fun e ↦
    (Sym2.eq_iff.mp e).elim (fun h ↦ uy h.1.symm) (fun h ↦ vy h.1.symm)
  obtain ⟨h1, h2⟩ := hp.2.2 _ _ _ _ ha huv ne ⟨hz, hw⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with e | e
  · exact uy (hp.1 e).symm
  · exact vy (hp.1 e).symm
  · exact ua (hp.1 e).symm
  exact va (hp.1 e).symm

private lemma localRedrawing_aux_place {o a : ℂ} (ha : a ≠ o) (θ : ℝ)
    {U : Set ℂ} (hu : U ∈ 𝓝 o) (pos : 0 < θ) (lt : θ < pi) :
    ∃ m ∈ U, m ≠ o ∧ angle o a m = θ := by
  let w := Complex.exp (θ * Complex.I)
  let f (s : ℝ) := o + (s : ℂ) * w * (a-o)
  have cf : Continuous f := by unfold f; fun_prop
  have atO : Filter.Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 o) := by
    have h := cf.continuousWithinAt (x := 0) (s := Set.Ioi 0)
    simpa [ContinuousWithinAt, show f 0 = o by simp [f]] using h
  have ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioi 0 ∧ f s ∈ U :=
    Filter.Eventually.and self_mem_nhdsWithin (atO.eventually hu)
  obtain ⟨s, hs, hm⟩ := ev.exists
  change 0 < s at hs
  have nz : (s : ℂ) * w * (a-o) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') (Complex.exp_ne_zero _))
      (sub_ne_zero.mpr ha)
  refine ⟨f s, hm, fun h ↦ nz (add_left_cancel (h.trans (add_zero o).symm)), ?_⟩
  have ar : ((f s - o) / (a-o)).arg = θ := by
    rw [show f s - o = (s : ℂ) * w * (a-o) by simp [f], mul_div_cancel_right₀ _
      (sub_ne_zero.mpr ha), Complex.arg_real_mul w hs]
    rw [show w = Complex.exp (θ * Complex.I) from rfl, Complex.arg_exp_mul_I,
      ← Real.Angle.toReal_coe]
    exact Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith [Real.pi_pos], lt.le⟩
  simp [angle, ar, pos.not_gt]

private lemma localRedrawing_aux_orient {γ : Type} {H : SimpleGraph γ} {p : γ → ℂ}
    (r : γ → γ → Prop) (cases : ∀ a b, H.Adj a b → r a b ∨ r b a)
    (inj : Function.Injective p)
    (vert : ∀ x y, r x y → ∀ z, p z ∈ segment ℝ (p x) (p y) → z = x ∨ z = y)
    (cross : ∀ x y u v, r x y → r u v → x ≠ u → x ≠ v → y ≠ u → y ≠ v →
      Disjoint (segment ℝ (p x) (p y)) (segment ℝ (p u) (p v))) : Straight H p := by
  apply localRedrawing_aux_straight inj
  · intro a b h z hz
    rcases cases a b h with h | h
    · exact vert _ _ h _ hz
    rw [segment_symm] at hz
    exact (vert _ _ h _ hz).symm
  intro a b c d hab hcd ac ad bc bd
  rcases cases a b hab with h | h <;> rcases cases c d hcd with k | k
  · exact cross _ _ _ _ h k ac ad bc bd
  · rw [segment_symm ℝ (p c)]
    exact cross _ _ _ _ h k ad ac bd bc
  · rw [segment_symm ℝ (p a)]
    exact cross _ _ _ _ h k bc bd ac ad
  rw [segment_symm ℝ (p a), segment_symm ℝ (p c)]
  exact cross _ _ _ _ h k bd bc ad ac

/-- Lemma D.20 (Local redrawing). At a vertex of degree two or three, list the
neighbors counterclockwise. Delete the vertex and place the new vertices strictly
inside the chosen sectors, arbitrarily close to the old point, keeping the remaining
straight-edge drawing. At degree two at most one sector is selected. -/
theorem localRedrawing [Finite α] (H : SimpleGraph α) (p : α → ℂ) (hp : Straight H p)
    (y : α) (d : ℕ) (hd : d = 2 ∨ d = 3) (neighbor : Fin d ↪ α)
    (hNeighbors : Set.range neighbor = H.neighborSet y)
    (hOrder : ∀ k l, l ≠ k → l ≠ finRotate d k →
      angle (p y) (p (neighbor k)) (p (neighbor (finRotate d k))) <
        angle (p y) (p (neighbor k)) (p (neighbor l)))
    (P : Set (Fin d)) (hP : d = 2 → P.ncard ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∃ p' : ({v // v ≠ y} ⊕ ↥P) → ℂ,
      Straight (redrawn H y neighbor P) p' ∧
      (∀ v, p' (.inl v) = p v.val) ∧
      ∀ k : P, ‖p' (.inr k) - p y‖ < ε ∧
        angle (p y) (p (neighbor k.val)) (p' (.inr k)) ∈
          Set.Ioo 0 (angle (p y) (p (neighbor k.val)) (p (neighbor (finRotate d k.val)))) := by
  intro ε hε
  let o := p y
  let a (k : Fin d) := p (neighbor k)
  let b (k : Fin d) := neighbor (finRotate d k)
  let θ (k : Fin d) := angle o (a k) (p (b k))
  have adj (k) : H.Adj y (neighbor k) := by
    change neighbor k ∈ H.neighborSet y
    rw [← hNeighbors]
    exact ⟨k, rfl⟩
  have nz (k) : a k ≠ o := hp.1.ne (adj k).ne.symm
  have positive (k) : 0 < θ k := by
    have ne : neighbor k ≠ neighbor (finRotate d k) := by
      apply neighbor.injective.ne
      rcases hd with rfl | rfl <;> fin_cases k <;> decide
    exact localRedrawing_aux_positive (nz k)
      (fun h ↦ (hp.2.1 _ _ (adj (finRotate d k)) _ h).elim (adj k).ne.symm ne)
      (fun h ↦ (hp.2.1 _ _ (adj k) _ h).elim (adj (finRotate d k)).ne.symm ne.symm)
  have lt (k) : θ k < 2*pi := (localRedrawing_aux_range _ _ _).2
  let U := {m | localRedrawing_aux_safe H p y m ∧ ‖m - o‖ < ε}
  have near : U ∈ 𝓝 o := Filter.inter_mem (localRedrawing_aux_near hp y)
    (by simpa only [Metric.ball, dist_eq_norm] using Metric.ball_mem_nhds o hε)
  choose m prop using fun k : P ↦ localRedrawing_aux_place (nz k.val) (θ k.val / 2) near
    (half_pos (positive k.val)) (by linarith [lt k.val])
  have safe (k) : localRedrawing_aux_safe H p y (m k) := (prop k).1.1
  let inside (k : P) (z : ℂ) := z ≠ o ∧ angle o (a k.val) z ∈ Set.Ioo 0 (θ k.val)
  have placed (k : P) : inside k (m k) := by
    refine ⟨(prop k).2.1, ?_⟩
    rw [(prop k).2.2]
    exact ⟨half_pos (positive _), half_lt_self (positive _)⟩
  have next (i j : Fin d) (ne : i ≠ j) : θ i ≤ angle o (a i) (a j) := by
    by_cases e : j = finRotate d i
    · subst j
      exact le_rfl
    exact (hOrder i j ne.symm e).le
  have unique {k l : P} {z} (h : inside k z) (g : inside l z) : k = l := by
    by_contra ne
    have n : k.val ≠ l.val := fun e ↦ ne (Subtype.ext e)
    have r := localRedrawing_aux_order (nz _) (nz _) h.1 h.2.1
      (h.2.2.trans_le (next _ _ n))
    exact (g.2.2.trans_le (next _ _ n.symm)).asymm r
  let endpt (k : P) (z : α) := z = neighbor k.val ∨ z = b k.val
  have link {k z} (hz : endpt k z) : H.Adj y z := by
    rcases hz with rfl | rfl <;> exact adj _
  have sector {k v z} (hv : endpt k v) (hz : z ∈ segment ℝ (m k) (p v)) (ne : z ≠ p v) :
      inside k z := by
    have avoid (i) : z ≠ p (neighbor i) := by
      rintro rfl
      exact (safe k).2.2.1 v _ (link hv) (adj i).ne.symm (fun h ↦ ne (congrArg p h)) hz
    refine localRedrawing_aux_sector (nz k.val) (nz (finRotate d k.val)) (prop k).2.1
      (prop k).2.2 (positive _) ?_ (avoid _) (avoid _)
    rcases hv with rfl | rfl
    · exact .inl hz
    exact .inr hz
  let V := {v // v ≠ y}
  let p' : V ⊕ ↥P → ℂ := Sum.elim (fun v ↦ p v.val) m
  let r : V ⊕ ↥P → V ⊕ ↥P → Prop := fun u v ↦
    match u, v with
    | .inl x, .inl z => H.Adj x.val z.val
    | .inr k, .inl z => endpt k z.val
    | _, _ => False
  refine ⟨p', ?_, fun _ ↦ rfl, fun k ↦ ⟨(prop k).1.2, (placed k).2⟩⟩
  apply localRedrawing_aux_orient r
  · intro u v h
    cases u <;> cases v <;> exact h.2
  · rintro (x | k) (z | l) h
    · exact congrArg Sum.inl (Subtype.ext (hp.1 h))
    · exact ((safe l).1 _ x.property h.symm).elim
    · exact ((safe k).1 _ z.property h).elim
    change m k = m l at h
    exact congrArg Sum.inr (unique (placed k) (h.symm ▸ placed l : inside l (m k)))
  · rintro (x | k) (v | l) h (z | j) hz
    · exact (hp.2.1 _ _ h z.val hz).imp (fun e ↦ congrArg Sum.inl (Subtype.ext e))
        (fun e ↦ congrArg Sum.inl (Subtype.ext e))
    · exact ((safe j).2.1 _ _ x.property v.property h hz).elim
    · exact False.elim h
    · exact False.elim h
    · right
      apply congrArg Sum.inl
      apply Subtype.ext
      by_contra ne
      exact (safe k).2.2.1 _ _ (link h) z.property ne hz
    · left
      exact congrArg Sum.inr (unique (placed j) (sector h hz ((safe j).1 _ v.property)))
    · exact False.elim h
    exact False.elim h
  rintro (x | k) (u | j) (z | l) (v | i) ha hb xz xv uz uv <;>
    try exact False.elim ha
  all_goals try exact False.elim hb
  · have ne : s(x.val,u.val) ≠ s(z.val,v.val) := fun eq ↦
      (Sym2.eq_iff.mp eq).elim (fun h ↦ xz (congrArg Sum.inl (Subtype.ext h.1)))
        (fun h ↦ xv (congrArg Sum.inl (Subtype.ext h.1)))
    apply Set.disjoint_left.mpr
    intro w hw ht
    obtain ⟨h₁, h₂⟩ := hp.2.2 _ _ _ _ ha hb ne ⟨hw, ht⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with e | e
    · exact xz (congrArg Sum.inl (Subtype.ext (hp.1 e)))
    · exact xv (congrArg Sum.inl (Subtype.ext (hp.1 e)))
    · exact uz (congrArg Sum.inl (Subtype.ext (hp.1 e)))
    exact uv (congrArg Sum.inl (Subtype.ext (hp.1 e)))
  · exact ((safe l).2.2.2 _ _ _ (link hb) ha x.property u.property
      (fun h ↦ xv (congrArg Sum.inl (Subtype.ext h)))
      (fun h ↦ uv (congrArg Sum.inl (Subtype.ext h)))).symm
  · exact (safe k).2.2.2 _ _ _ (link ha) hb z.property v.property
      (fun h ↦ uz (congrArg Sum.inl (Subtype.ext h.symm)))
      (fun h ↦ uv (congrArg Sum.inl (Subtype.ext h.symm)))
  apply Set.disjoint_left.mpr
  intro w hw ht
  have diff : u.val ≠ v.val := fun h ↦ uv (congrArg Sum.inl (Subtype.ext h))
  have n₁ : w ≠ p u.val := fun eq ↦ (safe l).2.2.1 _ _ (link hb) u.property diff (eq ▸ ht)
  have n₂ : w ≠ p v.val := fun eq ↦ (safe k).2.2.1 _ _ (link ha) v.property diff.symm (eq ▸ hw)
  exact xz (congrArg Sum.inr (unique (sector ha hw n₁) (sector hb ht n₂)))

end GroupOptimization.DeltaModularIP
end
