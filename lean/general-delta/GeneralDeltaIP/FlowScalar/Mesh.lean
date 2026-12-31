import GeneralDeltaIP.FlowScalar.Interlace

/-! # Exact reconstruction of scalar prices from rectangle values -/

namespace GroupOptimization.GeneralDeltaIP.FlowScalar

open Finset

variable {p m a b c d : ℕ} {X S : Finset ℕ} {V W : Finset ℕ → ℤ}

private theorem demanded (p : ℕ) (lt : a < b) (na : a ∉ S) (nb : b ∉ S) (u : Node) :
    demand p (addPair S a b) u = demand p S u + unit (.inl a) u + unit (.inl b) u := by
  rcases u with k | u
  · simp only [demand,addPair,mem_insert,unit,Sum.inl.injEq]
    by_cases ha : a = k
    · subst k
      simp [na,lt.ne,lt.ne']
      omega
    by_cases hb : b = k
    · subst k
      simp [nb,lt.ne,lt.ne']
      omega
    simp [ha,hb,Ne.symm ha,Ne.symm hb]
  simp [demand,unit]

theorem Minima.lower (hw : Minima p m V W) (h : Slots p m S)
    {x : Arc p m → ℤ} (hx : ∀ e, Bit (x e)) (netx : net tail head x = demand p S) :
    W S ≤ value V x := by
  obtain ⟨H,g,rfl⟩ := (gridFlows x h).mp ⟨hx,netx⟩
  rw [value_eq]
  exact hw.below h g

theorem Minima.plucker (hw : Minima p m V W) : Plucker p m W := by
  intro X a b c d q
  refine (interlaced hw q).antisymm ?_
  obtain ⟨H,g,hH⟩ := hw.attains q.ac
  obtain ⟨K,f,hK⟩ := hw.attains q.bd
  obtain ⟨hx,nx⟩ := (gridFlows _ q.ac).mpr ⟨H,g,rfl⟩
  obtain ⟨hy,ny⟩ := (gridFlows _ q.bd).mpr ⟨K,f,rfl⟩
  have ac := demanded p (q.ab.trans q.bc) q.na q.nc
  have bd := demanded p (q.bc.trans q.cd) q.nb q.nd
  have surplus : net tail head (wire K : Arc p m → ℤ) (.inl a) <
      net tail head (wire H : Arc p m → ℤ) (.inl a) := by
    rw [nx,ny,ac,bd]
    simp [unit,q.ab.ne',(q.ab.trans (q.bc.trans q.cd)).ne',(q.ab.trans q.bc).ne']
  obtain ⟨v,x,y,lt,bx,by',eq,mx,my⟩ :=
    binaryExchange tail head _ _ _ hx hy surplus
  rw [nx,ny,ac,bd] at lt
  have dest : v = .inl b ∨ v = .inl d := by
    unfold unit at lt
    by_contra! no
    rw [ite_eq_right (Ne.symm no.1),ite_eq_right (Ne.symm no.2)] at lt
    split_ifs at lt <;> omega
  rw [← hH,← hK,← value_eq,← value_eq,← value_pair V eq]
  rw [add_comm (value V x)]
  rcases dest with rfl | rfl
  · refine min_le_of_right_le (add_le_add (hw.lower q.ad by' ?_) (hw.lower q.mid bx ?_))
    · funext w
      rw [my,ny,bd,demanded p (q.ab.trans (q.bc.trans q.cd)) q.na q.nd]
      ring
    funext w
    rw [mx,nx,ac,demanded p q.bc q.nb q.nc]
    ring
  refine min_le_of_left_le (add_le_add (hw.lower q.left by' ?_) (hw.lower q.right bx ?_))
  · funext w
    rw [my,ny,bd,demanded p q.ab q.na q.nb]
    ring
  funext w
  rw [mx,nx,ac,demanded p q.cd q.nc q.nd]
  ring

theorem meshPricing : MeshPricing := by
  intro p m V hv S h
  obtain ⟨W,hw⟩ := minima p m V
  let U := fun X ↦ V X - V (range p)
  have hu : Plucker p m U := by
    intro X a b c d q
    unfold U
    have := hv q
    omega
  have same : W S = U S := by
    refine arrayUnique hw.plucker hu ?_ S h
    intro r hr a ha
    obtain ⟨H,g,e⟩ := hw.attains (rect_slots hr ha)
    exact e.symm.trans (rect_price V hr ha g)
  rw [show V S - V (range p) = W S from same.symm]
  exact ⟨hw.attains h,fun _ g ↦ hw.below h g⟩

end GroupOptimization.GeneralDeltaIP.FlowScalar
