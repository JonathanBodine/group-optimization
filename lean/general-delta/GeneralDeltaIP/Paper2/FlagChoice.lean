import GeneralDeltaIP.Paper2.FlagPool
import GeneralDeltaIP.PanelBest.Results

/-! # The first positive pivot, with ties broken by norm and then by index -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag

open Matrix Module Saturation Cap GroupConstrainedIP Finset Polyhedra
open scoped Classical

variable {h k r n D : ℕ} {X Y : Submodule ℚ (Fin n → ℚ)}

namespace Frame

variable (F : Frame X Y h k r)

open GroupSFM GroupSFM.Machine

def Better (j : Fin r) (x y : Fin n → ℚ) :=
  F.coord x j ≤ F.coord y j ∧
  (F.coord x j = F.coord y j → ∀ i, ∃ t, |x i| ≤ |y t|)

def Wins (D : ℕ) (j : Fin r) (i : Fin (OptionCount h r D)) :=
  let x := F.option D i
  (Whole x ∧ F.Leads j x) ∧ ∀ t,
    (Whole (F.option D t) ∧ F.Leads j (F.option D t)) → F.Better j x (F.option D t)

structure Bound (F : Frame X Y h k r) (D : ℕ) : Prop where
  left : rho X ≤ D
  right : rho Y ≤ D

variable {F} (b : F.Bound D)

include b in
theorem exists_winner (j : Fin r) : ∃ i, F.Wins D j i := by
  obtain ⟨y,h,wh,lead⟩ := F.exists_lead j
  obtain ⟨w,z,hw,hz,ok,l,_⟩ := F.shorten h wh lead
  obtain ⟨i,e⟩ := F.listed D (hw.mono ((Nat.sub_le _ _).trans (F.A.le.trans b.left)))
    (hz.mono (F.B.le.trans b.right))
  let S := univ.filter fun t ↦ Whole (F.option D t) ∧ F.Leads j (F.option D t)
  have mem (t) : t ∈ S ↔ Whole (F.option D t) ∧ F.Leads j (F.option D t) := by simp [S]
  have hi : i ∈ S := (mem i).mpr (by rw [e]; exact ⟨ok,l⟩)
  let p := fun t ↦ F.coord (F.option D t) j
  obtain ⟨a,ha,lo⟩ := exists_min_image S p ⟨i,hi⟩
  let T := S.filter fun t ↦ p t = p a
  have th : a ∈ T := mem_filter.mpr ⟨ha,rfl⟩
  have N : (univ : Finset (Fin n)).Nonempty := ⟨F.col j,mem_univ _⟩
  let score := fun t ↦ univ.sup' N fun s ↦ |F.option D t s|
  obtain ⟨c,hc,cl⟩ := exists_min_image T score ⟨a,th⟩
  obtain ⟨cs,ce⟩ := mem_filter.mp hc
  refine ⟨c,(mem c).mp cs,fun t ht ↦ ?_⟩
  have ts := (mem t).mpr ht
  refine ⟨ce.trans_le (lo t ts),fun eq m ↦ ?_⟩
  have tin : t ∈ T := mem_filter.mpr ⟨ts,eq.symm.trans ce⟩
  obtain ⟨s,_,hs⟩ := Finset.exists_mem_eq_sup' N (fun s ↦ |F.option D t s|)
  exact ⟨s,(le_sup' (fun s ↦ |F.option D c s|) (mem_univ m)).trans ((cl t tin).trans_eq hs)⟩

def winner (j : Fin r) := Machine.pick (exists_winner b j)
def chosen (j : Fin r) := F.option D (winner b j)

theorem wins (j : Fin r) : F.Wins D j (winner b j) := Machine.pick_spec (exists_winner b j)

def U : Matrix (Fin r) (Fin n) ℤ := Matrix.of fun i ↦ (wins b i).1.1.choose

theorem cast_U (j : Fin r) : intVec ℚ (U b j) = chosen b j := (wins b j).1.1.choose_spec

theorem in_space (j : Fin r) : chosen b j ∈ Y := F.member _ _

theorem minimal (j : Fin r) {y} (hy : y ∈ Y) (wh : Whole y) (hl : F.Leads j y) :
    F.coord (chosen b j) j ≤ F.coord y j := by
  obtain ⟨w,z,hw,hz,ok,l,le⟩ := F.shorten hy wh hl
  obtain ⟨i,e⟩ := F.listed D (hw.mono ((Nat.sub_le _ _).trans (F.A.le.trans b.left)))
    (hz.mono (F.B.le.trans b.right))
  have hh := ((wins b j).2 i (by rw [e]; exact ⟨ok,l⟩)).1
  rw [e,F.coord_candidate] at hh
  exact hh.trans le

theorem norm (j : Fin r) (t : Fin n) :
    (U b j t).natAbs ≤ rho X - 1 + r * rho Y ∧ (X = ⊥ → (U b j t).natAbs ≤ rho Y) := by
  obtain ⟨wh,hl⟩ := (wins b j).1
  obtain ⟨w,z,hw,hz,ok,l,le⟩ := F.shorten (in_space b j) wh hl
  obtain ⟨i,e⟩ := F.listed D (hw.mono ((Nat.sub_le _ _).trans (F.A.le.trans b.left)))
    (hz.mono (F.B.le.trans b.right))
  have ht : F.Better j (chosen b j) (F.option D i) :=
    (wins b j).2 i (by rw [e]; exact ⟨ok,l⟩)
  have he : F.coord (F.option D i) j ≤ F.coord (chosen b j) j := by
    rw [e,F.coord_candidate]; exact le
  obtain ⟨s,hs⟩ := ht.2 (le_antisymm ht.1 he) t
  rw [e,← cast_U] at hs
  have h {a : ℕ} (ha : |F.candidate w z s| ≤ (a : ℚ)) : (U b j t).natAbs ≤ a := by
    have hx := hs.trans ha
    change |((U b j t : ℤ) : ℚ)| ≤ (a : ℚ) at hx
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at hx
    exact_mod_cast hx
  exact ⟨h (F.short_general hw hz _),fun eq ↦ h (F.short_zero eq hz _)⟩

end Frame
end GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag
