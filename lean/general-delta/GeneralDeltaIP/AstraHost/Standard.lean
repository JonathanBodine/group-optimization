import GeneralDeltaChallenges.AstraHostStandard
import GeneralDeltaIP.AstraHost.Cut
import GeneralDeltaIP.PortExport.Atom
import GeneralDeltaIP.PortFundamental.Results
import GeneralDeltaIP.ExportRegular.Fundamental
import GeneralDeltaIP.Saturation.Chart
import GeneralDeltaIP.PortRigidity.Vary

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

open PortMinor Circuits Function TrimodularIP.Sites
open private GroupOptimization.GeneralDeltaIP.PortMinor.independent_iff
  GroupOptimization.GeneralDeltaIP.PortMinor.basis_iff from GeneralDeltaIP.PortFundamental.Results

variable {p n : ℕ} {M : Matrix (Fin p) (Fin n) ℤ}

theorem fullMinors : FullMinors := by
  rintro p n M ⟨I,e⟩
  exact Saturation.isTotallyUnimodular_of_identity e

theorem unit_minor (tu : M.IsTotallyUnimodular) {k : ℕ} {I : Fin k → Fin p} {J : Fin k → Fin n}
    (h : (M.submatrix I J).det ≠ 0) : IsUnit (M.submatrix I J).det := by
  obtain ⟨s,eq⟩ := (Matrix.isTotallyUnimodular_iff M).mp tu _ I J
  rw [← eq] at h ⊢
  cases s <;> simp at h ⊢

theorem basis_tu (tu : M.IsTotallyUnimodular) {B : Fin p → Fin n}
    (h : (M.submatrix id B).det ≠ 0) : ((M.submatrix id B)⁻¹ * M).IsTotallyUnimodular := by
  apply tu_basis_coordinates _ _ _ (unit_minor tu h)
  have e : (M.submatrix id B).fromCols M = M.submatrix id (Sum.elim B id) := by
    ext i (j|j) <;> rfl
  rw [e]
  exact tu.submatrix _ _

theorem cast_det_ne {k : ℕ} (I : Fin k → Fin p) (J : Fin k → Fin n) :
    ((overQ M).submatrix I J).det ≠ 0 ↔ (M.submatrix I J).det ≠ 0 := by
  change ((M.submatrix I J).map (fun a ↦ (a : ℚ))).det ≠ 0 ↔ _
  rw [← Int.cast_det,Int.cast_ne_zero]

theorem fundamental : Fundamental := by
  intro p n M tu
  constructor
  · intro B b
    have u := unit_minor tu b
    refine ⟨u,basis_tu tu b,fun f hf ↦ ?_⟩
    have li := (GroupOptimization.GeneralDeltaIP.PortMinor.basis_iff (overQ M) B).mp ((cast_det_ne _ _).mpr b)
    have hi := li.injective.of_comp
    have ib := (linearIndepOn_range_iff hi (overQ M).col).mpr li
    let _ := invertibleOfIsUnitDet _ u
    obtain ⟨z,hz,formula⟩ := Flow.Export.fundamental tu hi hf (1 : Matrix (Fin n) (Fin n) ℤ)
    rw [one_mulVec,← mulVec_mulVec] at formula
    have coord (i : Fin n) (h : i ∉ Set.range B) : z i = if i = f then 1 else 0 := by
      rw [formula,Pi.sub_apply,col_apply,Matrix.one_apply]
      have t : ∀ j, i ≠ B j := fun j e ↦ h ⟨j,e.symm⟩
      simp [mulVec,dotProduct,t]
    have val : z f = 1 := by simp [coord f hf]
    have off : support z ⊆ insert f (Set.range B) := by
      intro i h
      by_contra miss
      simp only [Set.mem_insert_iff,not_or] at miss
      exact h (by simp [coord i miss.2,miss.1])
    have un (y : Fin n → ℚ) (ker : overQ M *ᵥ y = 0) (sub : support y ⊆ insert f (Set.range B)) :
        y = y f • (fun j ↦ (z j : ℚ)) := by
      apply sub_eq_zero.mp
      refine (GroupOptimization.GeneralDeltaIP.PortMinor.independent_iff (overQ M) _).mp ib _ ((PortMinor.dependencies (overQ M)).sub_mem ker
        ((PortMinor.dependencies (overQ M)).smul_mem _ (PortMinor.circuitAtom M z hz).1)) ?_
      intro i ne
      by_contra miss
      by_cases e : i = f
      · exact ne (by simp [e,val])
      have a : y i = 0 := not_not.mp fun h ↦ (sub h).elim e miss
      have b : z i = 0 := not_not.mp fun h ↦ (off h).elim e miss
      exact ne (by simp [a,b])
    refine ⟨z,hz,val,off,(UnitSpace.of_null tu).unit _ hz,un,fun y hy sub ↦ ?_⟩
    have atom := PortMinor.circuitAtom M y hy
    have e := un _ atom.1 (by intro j hj; exact sub (Int.cast_ne_zero.mp hj))
    have nz : y f ≠ 0 := by
      intro eq
      exact atom.2.1 (by rw [e,eq,Int.cast_zero,zero_smul])
    have bd := abs_le.mp ((UnitSpace.of_null tu).unit _ hy f)
    rcases show y f = 1 ∨ y f = -1 by omega with h|h
    · left
      ext i
      simpa [h] using congrFun e i
    right
    ext i
    apply Int.cast_injective (α := ℚ)
    simpa [h] using congrFun e i
  intro full z hz f hf
  have t := PortMinor.circuitAtom M z hz
  have ne := Int.cast_ne_zero (α := ℚ) |>.mpr (show z f ≠ 0 from hf)
  obtain ⟨B,hB,_,out,s⟩ := PortMinor.extend (overQ M) full _ (t.scale (inv_ne_zero ne)) f
    (inv_mul_cancel₀ ne)
  refine ⟨B,(cast_det_ne _ _).mp hB,out,fun i h ↦ s ?_⟩
  exact mul_ne_zero (inv_ne_zero ne) (Int.cast_ne_zero.mpr h)

theorem incidence : Incidence := by
  intro p n M bound pos neg
  let pick (x : ℤ) (j : Fin n) : Fin (p+1) :=
    if h : ∃ i, M i j = x then h.choose.succ else 0
  have test (x : ℤ) (h : ∀ j i k, M i j = x → M k j = x → i = k) (j : Fin n) (i : Fin p) :
      pick x j = i.succ ↔ M i j = x := by
    unfold pick
    split
    · rename_i ex
      rw [Fin.succ_inj]
      exact ⟨fun a ↦ a ▸ ex.choose_spec, h j _ _ ex.choose_spec⟩
    rename_i no
    simp [Ne.symm (Fin.succ_ne_zero i),show M i j ≠ x from fun e ↦ no ⟨i,e⟩]
  let G : Polyhedra.Digraph (p+1) n := ⟨pick (-1),pick 1⟩
  have eq : M = G.incidence.submatrix Fin.succ id := by
    ext i j
    simp only [submatrix_apply,id_eq,G,Digraph.incidence,test 1 pos,test (-1) neg]
    have := abs_le.mp (bound i j)
    split_ifs <;> omega
  rw [eq]
  exact (incidence_tu G).submatrix _ _

open BinaryMatroids findingSeparation_aux_search

theorem square (tu : M.IsTotallyUnimodular) (r : ℕ) (I : Fin r → Fin p) (J : Fin r → Fin n) :
    ((overQ M).submatrix I J).det ≠ 0 ↔ ((red M).submatrix I J).det ≠ 0 := by
  rw [cast_det_ne]
  change _ ↔ ((M.submatrix I J).map (fun x ↦ (x : ZMod 2))).det ≠ 0
  rw [← Int.cast_det]
  constructor
  · intro h
    exact ((unit_minor tu h).map (Int.castRingHom (ZMod 2))).ne_zero
  exact fun h e ↦ h (by rw [e,Int.cast_zero])

theorem pair_rows {i j : Fin n}
    (h : LinearIndependent ℚ ![(overQ M).col i,(overQ M).col j]) :
    ∃ I : Fin 2 → Fin p, ((overQ M).submatrix I ![i,j]).det ≠ 0 := by
  have e : ((overQ M).submatrix id ![i,j]).col = ![(overQ M).col i,(overQ M).col j] := by
    ext b; fin_cases b <;> rfl
  rw [← e, BinaryMatroids.independent_iff_square] at h
  exact h

theorem triple {i j k : Fin n} (tu : M.IsTotallyUnimodular) (h : Triple M i j k) :
    ∃ a b : ℤ, IsUnit a ∧ IsUnit b ∧ M.col k = a • M.col i + b • M.col j := by
  obtain ⟨li,x,y,hx,hy,e⟩ := h
  obtain ⟨I,ne⟩ := pair_rows li
  let d (i j : Fin n) := (M.submatrix I ![i,j]).det
  have u : IsUnit (d i j) := unit_minor tu ((cast_det_ne _ _).mp ne)
  have de (s t : Fin n) : (d s t : ℚ) = (overQ M) (I 0) s * (overQ M) (I 1) t -
      (overQ M) (I 0) t * (overQ M) (I 1) s := by unfold d; rw [Int.cast_det,det_fin_two]; rfl
  have ec (r : Fin p) : (overQ M) r k = x * (overQ M) r i + y * (overQ M) r j := congrFun e r
  have ex : (d k j : ℚ) = x * d i j := by rw [de,de,ec,ec]; ring
  have ey : (d i k : ℚ) = y * d i j := by rw [de,de,ec,ec]; ring
  have helper (s t : Fin n) (z : ℚ) (hz : z ≠ 0) (eq : (d s t : ℚ) = z * d i j) :
      ∃ a : ℤ, IsUnit a ∧ (a : ℚ) = z := by
    have hst : d s t ≠ 0 := by
      rw [← Int.cast_ne_zero (α := ℚ),eq]
      exact mul_ne_zero hz (Int.cast_ne_zero.mpr u.ne_zero)
    have sq : (d i j : ℚ) * d i j = 1 := by
      rcases Int.isUnit_iff.mp u with h|h <;> simp [h]
    exact ⟨d s t * d i j,(unit_minor tu hst).mul u,by rw [Int.cast_mul,eq,mul_assoc,sq,mul_one]⟩
  obtain ⟨a,ha,rfl⟩ := helper k j x hx ex
  obtain ⟨b,hb,rfl⟩ := helper i k y hy ey
  refine ⟨a,b,ha,hb,?_⟩
  ext r
  change M r k = a * M r i + b * M r j
  exact_mod_cast (show (M r k : ℚ) = a * (M r i : ℚ) + b * (M r j : ℚ) from ec r)

theorem reduction : Reduction := by
  intro p n M tu
  refine ⟨square tu,fun X ↦ ?_,fun i j h e ↦ ?_,fun _ _ _ ↦ triple tu⟩
  · have sub : X ⊆ (columnMatroid M).E := by simp
    exact ((findingSeparation_aux_rational_rep tu) X sub).symm.trans ((findingSeparation_aux_rep M) X sub)
  obtain ⟨I,ne⟩ := pair_rows h
  apply (square tu _ _ _).mp ne
  exact det_zero_of_column_eq (show (0 : Fin 2) ≠ 1 by decide) (fun l ↦ congrFun e (I l))

theorem standard : Standard := ⟨fullMinors,fundamental,incidence,reduction⟩

end GroupOptimization.GeneralDeltaIP.Astra.Host
