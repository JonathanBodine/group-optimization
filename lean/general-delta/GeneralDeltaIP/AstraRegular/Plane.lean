import GeneralDeltaChallenges.AstraRegularPlane
import GeneralDeltaIP.CliqueSection.Results
import GeneralDeltaIP.TerminalWitness.Results

/-! # Keeping one column of each type in a star plane -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Relations Block Function Terminal Clique Module
open scoped Classical

private theorem residual {E : Type} {x : Bits E} {a b c : E}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (xa : x a = 1) (xb : x b = 0) (xc : x c = 1)
    {D : Set E} (sub : support x ⊆ D) :
    Pi.single a 1 + Pi.single c 1 - x ∈ only (D \ {a,b,c}) := by
  apply mem_only.mpr
  intro i hi
  by_cases ia : i = a
  · subst i
    simp [xa, ac] at hi
  by_cases ib : i = b
  · subst i
    simp [xb, ab.symm, bc] at hi
  by_cases ic : i = c
  · subst i
    simp [xc, ac.symm] at hi
  have nz : x i ≠ 0 := fun eq ↦ hi (by simp [ia,ic,eq])
  exact ⟨sub nz, by simp [ia,ib,ic]⟩

theorem starPlane : StarPlane := by
  intro E M _ _ A S comp X f dim x hx nz
  let L := Submodule.span (ZMod 2) {f x}
  have rank : finrank (ZMod 2) L = 1 := finrank_span_singleton nz
  have notle : ¬ X.map f ≤ L := fun h ↦ by
    have := Submodule.finrank_mono h
    omega
  obtain ⟨z,hz,out⟩ := Set.not_subset.mp
    (show ¬ (X.map f : Set (Bits M)) ⊆ (L : Set (Bits M)) from notle)
  obtain ⟨g,live,ker⟩ := Submodule.exists_le_ker_of_notMem (show z ∉ L from out)
  obtain ⟨u,hu,rfl⟩ := hz
  have zero : (g.comp f) x = 0 :=
    LinearMap.mem_ker.mp (ker (Submodule.subset_span (Set.mem_singleton (f x))))
  obtain ⟨y,hy,away⟩ := growWord A S comp x hx (g.comp f) zero ⟨u,hu,live⟩
  let D := support x ∪ support y
  let Y := center X Dᶜ
  have kept : x ∈ Y := Section.mem.mpr ⟨hx.1,Set.subset_union_left⟩
  have other : y ∈ Y := Section.mem.mpr ⟨hy.1,Set.subset_union_right⟩
  have lower : 2 ≤ finrank (ZMod 2) (Y.map f) := by
    by_contra! small
    have incl : L ≤ Y.map f :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨x,kept,rfl⟩)
    have eq := Submodule.eq_of_le_of_finrank_le incl (by omega)
    have mem : f y ∈ L := eq.symm ▸ (show f y ∈ Y.map f from ⟨y,other,rfl⟩)
    exact away (LinearMap.mem_ker.mp (ker mem))
  obtain ⟨rankY,minimal⟩ := wordPlane X x y hx hy
  have data := Section.section_of_rank kept minimal rankY.le
    (rankY.le.trans lower) (dim.le.trans lower)
  refine ⟨y,hy.1,rankY,?_,data.equal,data.faithful,?_,?_⟩
  · intro z hz ne
    exact ⟨minimal z hz ne, by rw [add_comm x]; exact (WordPlane.four hx hy hz).resolve_left ne⟩
  · obtain ⟨a,ha,ya⟩ := hy.2.2.2
    obtain ⟨c,hc,yc⟩ := hy.2.2.1
    have outside : ¬ support y ⊆ support x :=
      fun h ↦ hy.2.1.2.1 ((WordPlane.erase_zero _ _).mpr h)
    obtain ⟨b,hb,xb⟩ := Set.not_subset.mp outside
    have one : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
    exact ⟨a,b,c,one _ ha,ya,not_ne_iff.mp xb,one _ hb,one _ hc,yc⟩
  rintro a b c ⟨xa,ya,xb,yb,xc,yc⟩
  have ab : a ≠ b := by rintro rfl; simp [xa] at xb
  have ac : a ≠ c := by rintro rfl; simp [ya] at yc
  have bc : b ≠ c := by rintro rfl; simp [xb] at xc
  constructor
  · intro z hz sub
    have mem : z ∈ Y := Section.mem.mpr ⟨hz,sub.trans Set.sdiff_subset⟩
    have za : z a = 0 := by_contra fun ne ↦ (sub ne).2 (by simp)
    have zb : z b = 0 := by_contra fun ne ↦ (sub ne).2 (by simp)
    rcases WordPlane.four hx hy mem with rfl|rfl|rfl|rfl
    · rfl
    · simp [xa] at za
    · simp [yb] at zb
    · simp [xa,ya] at za
  intro K _ _ m
  have rx := residual ab ac bc xa xb xc (D := D) Set.subset_union_left
  have ry := residual ab.symm bc ac yb ya yc (D := D) Set.subset_union_right
  rw [Set.insert_comm b a] at ry
  have first := Submodule.mem_map_of_mem (f := m) rx
  have second := Submodule.mem_map_of_mem (f := m) ry
  rw [map_sub,map_add] at first second
  refine ⟨first,second,?_⟩
  have tot := ((only (D \ {a,b,c})).map m).add_mem first second
  have twice : m (Pi.single c 1) + m (Pi.single c 1) = 0 := by
    rw [← map_add,← two_smul (ZMod 2),show (2 : ZMod 2) = 0 by decide,zero_smul,map_zero]
  convert tot using 1
  change m (Pi.single a 1) + m (Pi.single b 1) - (m x + m y) = _
  conv => lhs; rw [← add_zero (m _ + m _ - _),← twice]
  abel

end GroupOptimization.GeneralDeltaIP.Astra.Regular
