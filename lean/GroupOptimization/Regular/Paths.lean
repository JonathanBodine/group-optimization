import GroupOptimization.Regular.Cancellation

/-!
# Compatibility of scales along a shortest column path

For the next row, two nonzero entries in the same component must impose
the same ratio. Split at interior hits. In their absence the balanced signs
on the path make a null vector for all its edges and the new row. The lift
to the rational representation must be a single scaled copy along this path.
-/

namespace GroupOptimization.Regular

open Polyhedra Matrix Finset
open scoped Classical

variable {p n : ℕ} {M : Mat ℚ p n} {T : Mat ℤ p n} {a : Vec ℚ p} {b : Vec ℚ n}
  {R : Finset (Fin p)}

/-- Adjacency uses only rows which already have consistent scales. -/
def columnGraph (T : Mat ℤ p n) (R : Finset (Fin p)) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ∃ i ∈ R, T i x ≠ 0 ∧ T i y ≠ 0
  symm := ⟨fun _ _ ⟨h, i, hi, hx, hy⟩ ↦ ⟨h.symm, i, hi, hy, hx⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private theorem ratio_induced (h : Compatible T M) (hb : ∀ j, b j ≠ 0)
    (hs : ∀ i ∈ R, ∀ j, M i j * b j = a i * T i j)
    (r : Fin p) (x y : Fin n) (hne : x ≠ y) (hx : T r x ≠ 0) (hy : T r y ≠ 0)
    {ℓ : ℕ} (f : Fin (ℓ+1) → Fin n) (hf : Function.Injective f)
    (first : f 0 = x) (last : f (Fin.last ℓ) = y)
    (steps : ∀ j : Fin ℓ, ∃ i ∈ R, T i (f j.castSucc) ≠ 0 ∧ T i (f j.succ) ≠ 0 ∧
      ∀ k, k ≠ j.castSucc → k ≠ j.succ → T i (f k) = 0)
    (ends : ∀ k, f k ≠ x → f k ≠ y → T r (f k) = 0) :
    ratio M T b r x = ratio M T b r y := by
  let S := univ.image f
  obtain ⟨z, hz, hzero, hbal⟩ := signs_on h.tu S
  have hmem (j) : f j ∈ S := mem_image_of_mem _ (mem_univ j)
  have zn (j) : z (f j) ≠ 0 := abs_pos.mp (by rw [hz _ (hmem j)]; decide)
  have hz' : z ≠ 0 := fun e ↦ zn 0 (congrFun e _)
  obtain ⟨w, hw', hw, hl⟩ := h.lift z hz'
  have hin (k) (hk : z k ≠ 0) : ∃ j, f j = k := by
    have hk' : k ∈ S := by_contra fun hk' ↦ hk (hzero k hk')
    obtain ⟨j, _, e⟩ := mem_image.mp hk'
    exact ⟨j, e⟩
  let d := w (f 0) / (b (f 0) * z (f 0))
  have scale (j : Fin (ℓ+1)) : w (f j) = d * (b (f j) * z (f j)) := by
    induction j using Fin.induction with
    | zero => exact (div_mul_cancel₀ _ (mul_ne_zero (hb _) (Int.cast_ne_zero.mpr (zn 0)))).symm
    | succ j ih =>
      obtain ⟨i, hi, h₁, h₂, h₃⟩ := steps j
      have hne' : f j.castSucc ≠ f j.succ := by
        intro e
        have := congrArg Fin.val (hf e)
        simp at this
      have hc := pair_cancel h hbal hw hl hne' h₁ h₂ (hz _ (hmem _)) (hz _ (hmem _))
        (fun k hkc hks hk ↦ by
          obtain ⟨l, rfl⟩ := hin k hk
          exact h₃ l (fun e ↦ hkc (congrArg f e)) (fun e ↦ hks (congrArg f e)))
      exact propagate (hs i hi) ((h.pattern ..).not.mp h₂) hc ih
  have hd : d ≠ 0 := by
    intro e
    apply hw'
    funext k
    by_cases hk : z k = 0
    · exact hw k hk
    obtain ⟨j, rfl⟩ := hin k hk
    simp [scale, e]
  have hx' : x ∈ S := first ▸ hmem 0
  have hy' : y ∈ S := last ▸ hmem _
  have hc := pair_cancel h hbal hw hl hne hx hy (hz _ hx') (hz _ hy')
    (fun k h₁ h₂ hk ↦ by
      obtain ⟨j, rfl⟩ := hin k hk
      exact ends j h₁ h₂)
  exact equal_ratio hx hy (last ▸ zn (Fin.last ℓ)) hd hc (first ▸ scale 0)
    (last ▸ scale (Fin.last ℓ))

/-- The next row imposes a single ratio in every connected component. -/
theorem ratio_on_path (h : Compatible T M) (hb : ∀ j, b j ≠ 0)
    (hs : ∀ i ∈ R, ∀ j, M i j * b j = a i * T i j)
    (r : Fin p) (x y : Fin n) (hr : (columnGraph T R).Reachable x y)
    (hx : T r x ≠ 0) (hy : T r y ≠ 0) :
    ratio M T b r x = ratio M T b r y := by
  by_cases hxy : x = y
  · rw [hxy]
  let G := columnGraph T R
  obtain ⟨P, hP⟩ := hr.exists_walk_length_eq_dist
  let f (j : Fin (P.length+1)) := P.getVert j.val
  have hd (j) : G.dist x (f j) = j.val := by
    have he := SimpleGraph.length_eq_dist_of_subwalk hP (P.isSubwalk_take j.val)
    rw [P.take_length] at he
    exact he.symm.trans (Nat.min_eq_left (by omega))
  have hf : Function.Injective f := fun j k he ↦
    Fin.ext ((hd j).symm.trans ((congrArg (G.dist x) he).trans (hd k)))
  have hfirst : f 0 = x := P.getVert_zero
  have hlast : f (Fin.last P.length) = y := P.getVert_length
  by_cases hc : ∃ j, f j ≠ x ∧ f j ≠ y ∧ T r (f j) ≠ 0
  · obtain ⟨j, hjx, hjy, hz⟩ := hc
    have hj₁ : 0 < j.val := Fin.pos_iff_ne_zero.mpr fun e ↦ hjx (e ▸ hfirst)
    have hj₂ : j.val < P.length :=
      lt_of_le_of_ne (by omega) fun e ↦ hjy ((congrArg f (Fin.ext e)).trans hlast)
    have h₁ : G.dist x (f j) < G.dist x y := by rw [hd]; exact hj₂.trans_eq hP
    have h₂ : G.dist (f j) y < G.dist x y := by
      have he := SimpleGraph.dist_le (P.drop j.val)
      rw [P.drop_length] at he
      exact he.trans_lt ((Nat.sub_lt (hj₁.trans hj₂) hj₁).trans_eq hP)
    exact (ratio_on_path h hb hs r x (f j) (P.take j.val).reachable hx hz).trans
      (ratio_on_path h hb hs r (f j) y (P.drop j.val).reachable hz hy)
  apply ratio_induced h hb hs r x y hxy hx hy f hf hfirst hlast
  · intro j
    obtain ⟨_, i, hi, h₁, h₂⟩ := P.adj_getVert_succ j.isLt
    refine ⟨i, hi, h₁, h₂, fun k hk hk' ↦ ?_⟩
    by_contra hn
    have hl : G.Adj (f j.castSucc) (f k) := ⟨fun e ↦ hk (hf e.symm), i, hi, h₁, hn⟩
    have hr' : G.Adj (f j.succ) (f k) := ⟨fun e ↦ hk' (hf e.symm), i, hi, h₂, hn⟩
    have dl := hl.diff_dist_adj (u := x)
    have dr := hr'.diff_dist_adj (u := x)
    simp only [hd, Fin.val_castSucc, Fin.val_succ] at dl dr
    have hne : k.val ≠ j.val := fun e ↦ hk (Fin.ext e)
    have hne' : k.val ≠ j.val + 1 := fun e ↦ hk' (Fin.ext e)
    omega
  · exact fun k h₁ h₂ ↦ by_contra fun hn ↦ hc ⟨k, h₁, h₂, hn⟩
termination_by (columnGraph T R).dist x y

end GroupOptimization.Regular
