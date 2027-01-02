import TrimodularIP.Caps.Removal

/-! # The support determinants at a marked triple (Claim 7.E, Step 1) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u v : Option T → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable {h : LocalData D F γ I} {l : ι} {a b e : T} {r s : κ} {c : Form n}

variable {i j : ι} {q : Option T → ι}


omit [Fintype ι] in
theorem stackedPosition (i : ι) (x : Fin n → ℝ) :
    (stacked D F *ᵥ x) (.inl i) = position D i x := rfl

theorem spokeZero (h : LocalData D F γ I) (hd : Witness D I c q u (tested T) d)
    (tr : PrivateTrace F u (some a) (some b) (some e) none r) (hbe : b ≠ e) :
    centered F r d = 0 := by
  obtain ⟨i,_,hi⟩ := hd.hits _ (tested_mem a)
  obtain ⟨z,hz⟩ := (Reading.hit r).integral h hd.improves.1 (hd.edge.pivot hi)
  have hb := hd.edge.bordered h.rows ⟨_,tested_mem a⟩ hd.hits
    (singleton_subset_iff.mpr (tested_mem a))
  have hc := hd.edge.bordered h.rows ⟨_,tested_mem a⟩ hd.hits
    (insert_subset (tested_mem b) (singleton_subset_iff.mpr (tested_mem e)))
  have hl := abs_le.mp (hb.hit r)
  have hu := abs_le.mp (hc.hit r)
  rw [sum_singleton,map_sub,tr.1,hz] at hl
  rw [sum_pair (Option.some_injective T |>.ne hbe),map_sub,map_add,tr.2.1,tr.2.2.1,hz] at hu
  have h₁ : -1 < z := by exact_mod_cast (show -1 < (z:ℝ) by linarith)
  have h₂ : z < 1 := by exact_mod_cast (show (z:ℝ) < 1 by linarith)
  rw [hz,show z = 0 by omega,Int.cast_zero]

theorem removeFirst (h : LocalData D F γ I) (hd : Witness D I c q u (tested T) d)
    (tr : PrivateTrace F u (some e) (some a) (some b) none r) (hab : a ≠ b) (i : ι) :
    position D i (u (some a)) + position D i (u (some b)) + position D i (u none) -
      position D i d ≤ 3/2 := by
  have hz := spokeZero h hd tr hab
  obtain ⟨j,hj,he⟩ := hd.hits _ (tested_mem b)
  have hu := hd.edge.adjusted (hd.hits _ (tested_mem a))
  have m := hu.minor h.rows ![.inr r,.inl j,.inl i] ![some (some a),some (some b),some none]
  obtain ⟨_,ha,hb,ho⟩ := tr
  norm_num [Matrix.det_fin_three,attachDir,replaceLift,stacked_center,stackedPosition,
    ha,hb,ho,hz,he,hj _,hab,hab.symm] at m
  linarith only [abs_le.mp m]

theorem removeSecond (h : LocalData D F γ I) (hd : Witness D I c q u (tested T) d)
    (tr : PrivateTrace F u (some a) (some b) (some e) none r)
    (hab : a ≠ b) (hbe : b ≠ e) (i : ι) :
    position D i (u none) + position D i d - position D i (u (some a)) ≤ 3/2 := by
  have hz := spokeZero h hd tr hbe
  obtain ⟨j,hj,he⟩ := hd.hits _ (tested_mem a)
  have hu := hd.edge.adjusted (hd.hits _ (tested_mem b))
  have m := hu.minor h.rows ![.inr r,.inl j,.inl i] ![some (some a),some none,none]
  obtain ⟨ha,_,_,ho⟩ := tr
  norm_num [Matrix.det_fin_three,attachDir,replaceLift,stacked_center,stackedPosition,
    ha,ho,hz,he,hj _,hab.symm] at m
  linarith only [abs_le.mp m]

theorem removeThird (h : LocalData D F γ I) (hd : Witness D I c q u (tested T) d)
    (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) (i : ι) :
    position D i (u (some a)) + position D i (u (some b)) + position D i (u (some e)) -
      position D i d ≤ 1 := by
  have m := (hd.edge.bordered h.rows ⟨_,tested_mem a⟩ hd.hits
    (insert_subset (tested_mem a) (insert_subset (tested_mem b)
      (singleton_subset_iff.mpr (tested_mem e))))).pos i
  simp [hab,hae,hbe] at m
  linarith only [abs_le.mp m]

set_option maxHeartbeats 600000 in
theorem removeFourth (h : LocalData D F γ I) (hd : Witness D I c q u (tested T) d)
    (tr : PrivateTrace F u (some a) (some b) (some e) none r)
    (ts : PrivateTrace F u (some b) (some a) (some e) none s)
    (hae : a ≠ e) (hbe : b ≠ e) (i : ι)
    (hia : position D i (u (some a)) = 1) (hib : position D i (u (some b)) = 1)
    (hio : position D i (u none) = 0) : False := by
  have hz := spokeZero h hd tr hbe
  have hz' := spokeZero h hd ts hae
  obtain ⟨j,hj,he⟩ := hd.hits _ (tested_mem e)
  have hu := hd.edge.adjusted (hd.hits _ (tested_mem e))
  have m := hu.minor h.rows ![.inr r,.inr s,.inl j,.inl i]
    ![some (some a),some (some b),some none,none]
  obtain ⟨ha,hb,_,ho⟩ := tr
  obtain ⟨hbb,haa,_,hoo⟩ := ts
  norm_num [det4,Matrix.det_fin_three,attachDir,replaceLift,stacked_center,stackedPosition,
    ha,hb,ho,haa,hbb,hoo,hz,hz',he,hj _,hae.symm,hbe.symm,hia,hib,hio] at m

end GroupOptimization.TrimodularIP.Caps
