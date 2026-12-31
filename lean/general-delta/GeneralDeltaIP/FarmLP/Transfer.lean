import GeneralDeltaIP.FarmLP.Model

/-! # Exact comparison of the linear program and the doubled problem -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Farm

open Matrix Gain Terminals.PanelProof Finset

variable {s n k p : ℕ} {F : Farm n s} {lo hi w : Fin n → ℤ} {m : ℤ}

private theorem coefficients {D : Site n k} (ok : D.Valid) {y : Fin n → ℤ}
    (h : ∃ v, (realMatrix D.T)ᵀ *ᵥ v = realGain y) :
    ∃ a, D.Tᵀ *ᵥ a = y := by
  obtain ⟨_,_,_,g⟩ := ok
  obtain ⟨tu,full,_⟩ := private_data g
  obtain ⟨v,e⟩ := h
  let L := lift full
  have inv : Lᵀ * D.Tᵀ = 1 := by rw [← transpose_mul,rightLift full tu,transpose_one]
  have inv' : realMatrix Lᵀ * (realMatrix D.T)ᵀ = 1 := by
    rw [realMatrix,realMatrix,← transpose_map,← Matrix.map_mul,inv,Matrix.map_one] <;> simp
  have hv : realGain (Lᵀ *ᵥ y) = v := by
    rw [← real_image,← e,mulVec_mulVec,inv',one_mulVec]
  refine ⟨Lᵀ *ᵥ y,?_⟩
  rw [← hv,show (realMatrix D.T)ᵀ = realMatrix D.Tᵀ from rfl,real_image] at e
  exact funext fun i ↦ Int.cast_injective (α := ℝ) (congrFun e i)

private theorem all_fibers (F : Farm n s) (p : ℕ) (z : F.Cols → ℤ) (i : Fin s) :
    Fiber (F.site i).T (F.site i).a (F.site i).b (F.site i).c p
      (place (F.path i) (F.height z)) (F.physical p z i) := by
  refine ⟨realGain (F.localVar z i),?_⟩
  rw [physical,add_sub_cancel_left]
  exact real_image (F.site i).Tᵀ _

theorem holds_iff (F : Farm n s) (lo hi w : Fin n → ℤ) (m : ℤ) (p : ℕ) (z : F.Cols → ℤ) :
    (F.band lo hi w m).holds p z ↔ F.scaled lo hi p (F.height z) (F.physical p z) := by
  constructor
  · intro ok
    constructor
    · intro i
      have h : p*lo i ≤ (F.matrix *ᵥ z) (.inl i) ∧
          (F.matrix *ᵥ z) (.inl i) ≤ p*hi i := ok (.inl i)
      rwa [global_read] at h
    intro i
    refine ⟨fun j ↦ ?_,all_fibers _ _ _ _⟩
    have h := ok (.inr ⟨i,j⟩)
    simp only [band,Sum.elim_inr,local_read F p] at h
    constructor <;> linarith
  intro ok i
  rcases i with i | ⟨i,j⟩
  · simpa only [band,Sum.elim_inl,global_read] using ok.1 i
  simp only [band,Sum.elim_inr,local_read F p]
  constructor <;> linarith only [(ok.2 i).1 j]

theorem encode_point {h : Fin n → ℤ} (ok : F.Valid) (point : F.inBox lo hi h)
    (w : Fin n → ℤ) (m : ℤ) :
    ∃ y, (F.band lo hi w m).holds 2 y ∧
      F.value w m (F.height y) (F.physical 2 y) = 2 * F.tilted w m h := by
  obtain ⟨x,scaled,price⟩ := realize w m point
  choose a ha using fun i ↦ coefficients (ok i) (scaled.2 i).2
  let y : F.Cols → ℤ := Sum.elim h (fun j ↦ a j.1 j.2)
  have eq : F.physical 2 y = x := by
    funext i
    exact add_eq_of_eq_sub' (ha i)
  refine ⟨y,?_,?_⟩
  · rw [holds_iff,eq]
    exact scaled
  rw [eq]
  exact price

def offset (F : Farm n s) (m : ℤ) := 2*m * F.price (fun i ↦ (F.site i).c)

theorem band_price (F : Farm n s) (lo hi w : Fin n → ℤ) (m : ℤ) (p : ℕ) (z : F.Cols → ℤ) :
    (F.band lo hi w m).price z =
      F.value w m (F.height z) (F.physical p z) - p * F.offset m := by
  have phys :
      (∑ q : Index F.N, 2*m * (F.site q.1).w q.2 * (F.matrix *ᵥ z) (.inr q)) =
      2*m * F.price (F.physical p z) - p * F.offset m := by
    rw [Fintype.sum_sigma]
    simp only [price,dotProduct,offset,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [local_read F p]
    ring
  have global :
      (∑ i, w i * (F.matrix *ᵥ z) (.inl i)) = 2 * (w ⬝ᵥ F.height z) := by
    rw [dotProduct,mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [global_read]; ring
  rw [Band.price,dotProduct,Fintype.sum_sum_type]
  simp only [band,Sum.elim_inl,Sum.elim_inr,global,phys,value]
  ring

variable (F lo hi w m) (e : Stable.Numbering F.Rows) (f : Stable.Numbering F.Cols)

theorem feasible_lp (ok : F.Valid) (ex : ∃ y, F.inBox lo hi y) :
    ∃ q, ((F.band lo hi w m).model e f).holds q := by
  obtain ⟨h,point⟩ := ex
  obtain ⟨z,hz,_⟩ := encode_point ok point w m
  have eq : (z ∘ f.e) ∘ f.e.symm = z := by ext; simp
  exact ⟨_,((F.band lo hi w m).clear e f (p := 2) (by decide) (z ∘ f.e)).mpr (eq.symm ▸ hz)⟩

theorem decode_lp (ok : F.Valid) (hm : 0 < m) (sep : F.Separates lo hi w m)
    (pos : 0 < p) {z : Fin f.n → ℤ}
    (opt : ((F.band lo hi w m).model e f).maximizes (fun j ↦ (z j : ℚ) / p)) :
    F.Opt lo hi w m (fun i ↦ 2 * z (f.e.symm (.inl i)) / (p:ℤ)) := by
  have hz := ((F.band lo hi w m).clear e f pos z).mp opt.1
  have point := (F.holds_iff lo hi w m p _).mp hz
  refine scaled.round ok pos hm point ?_ sep
  intro y hy
  obtain ⟨u,hu,eq⟩ := encode_point ok hy w m
  have cmp := (F.band lo hi w m).compare e f pos opt hu
  rw [band_price F lo hi w m 2,band_price F lo hi w m p _ ,eq] at cmp
  push_cast at cmp
  change (p:ℤ) * F.tilted w m y ≤ F.value w m (F.height (z ∘ f.e.symm))
    (F.physical p (z ∘ f.e.symm))
  linarith only [cmp]

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Farm
