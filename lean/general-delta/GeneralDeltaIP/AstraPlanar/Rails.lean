import GeneralDeltaIP.AstraPlanar.Fans

/-! # Integer mesh coordinates for the corner drawing -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open FlowScalar ResiduePatterns FlowPrivate Paper.S6.Tables Paper.S6.Planar GroupSFM GroupSFM.Machine
open GroupConstrainedIP
open scoped Classical
namespace Network
open Set
variable {a b c z : Point} {U T : Set Point}
variable (D : Data)

def plane (z : Point) : Point := (z.1-z.2,1+min z.1 z.2)

theorem plane_chart : Chart plane := by
  refine ⟨by unfold plane; fun_prop,?_⟩
  rintro ⟨r,a⟩ ⟨s,b⟩ h
  simp only [plane,Prod.mk.injEq] at h ⊢
  simp only [min_def] at h
  split_ifs at h <;> constructor <;> linarith [h.1,h.2]

def basepoint (u : Cell D) : Grid := (u.2.val,u.1.val)
def spot (u : Cell D) := plane (pt (basepoint D u))

theorem spot_ge (u : Cell D) : 1 ≤ (spot D u).2 := by
  simp [spot,plane,pt,basepoint]

theorem anchor_y (i) : (spot D (anchor D i)).2 = 1 := by
  simp [spot,plane,pt,basepoint,anchor]
  by_cases h : D.p ≤ D.cut i
  · rw [Nat.sub_eq_zero_of_le h]; simp
  · rw [Nat.sub_eq_zero_of_le (not_le.mp h).le]; simp

theorem anchor_mono : Monotone fun i ↦ (spot D (anchor D i)).1 := by
  have h : Monotone D.cut := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [Data.cut] at hij ⊢
  intro i j hij
  have := h hij
  simp only [spot,plane,pt,basepoint,anchor]
  push_cast
  exact sub_le_sub (by exact_mod_cast (show min (D.cut i-D.p) D.m ≤ min (D.cut j-D.p) D.m by omega))
    (by exact_mod_cast (show D.p-D.cut j ≤ D.p-D.cut i by omega))

abbrev Tiles := Arc D.p D.m ⊕ Rim D
def lo : Tiles D → Grid := Sum.elim (basepoint D ∘ start D) (basepoint D ∘ first D)
def hi : Tiles D → Grid := Sum.elim (basepoint D ∘ stop D) (basepoint D ∘ last D)

theorem tile_step (e : Tiles D) : Step (lo D e) (hi D e) := by
  rcases e with ⟨r,a,k⟩|a
  · fin_cases k <;> simp [Step,lo,hi,basepoint,start,stop]
  · cases a <;> simp [Step,lo,hi,basepoint,first,last]

theorem tile_unique {e f : Tiles D} (h : lo D e = lo D f) (g : hi D e = hi D f) : e = f := by
  rcases e with ⟨r,a,k⟩|(a|r) <;> rcases f with ⟨s,b,l⟩|(b|s)
  · fin_cases k <;> fin_cases l <;> simp [lo,hi,basepoint,start,stop,Fin.ext_iff] at h g ⊢ <;> omega
  all_goals simp [lo,basepoint,start,first,Fin.ext_iff] at h ⊢
  all_goals omega

def path (e : Tiles D) := patch plane (lo D e) (hi D e)

theorem tile_ge {e z} (hz : z ∈ path D e) : 1 ≤ z.2 := by
  obtain ⟨q,hq,rfl⟩ := hz
  obtain ⟨ha,hb⟩ := (tile_step D e).bounds hq
  have h : 0 ≤ (lo D e).1 ∧ 0 ≤ (lo D e).2 := by
    rcases e with e|j <;> simp [lo,basepoint]
  simp only [plane,le_add_iff_nonneg_right,le_min_iff]
  exact ⟨le_trans (by exact_mod_cast h.1) ha.1,le_trans (by exact_mod_cast h.2) hb.1⟩

end Network

end GroupOptimization.GeneralDeltaIP.Astra.Planar
