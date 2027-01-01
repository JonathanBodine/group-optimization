import GeneralDeltaIP.AstraPlanar.Track

/-! # Nonintersection of unit lattice steps -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open FlowScalar ResiduePatterns FlowPrivate Paper.S6.Tables Paper.S6.Planar GroupSFM GroupSFM.Machine
open GroupConstrainedIP
open scoped Classical
namespace Network
open Set
variable {a b c z : Point} {U T : Set Point}

def between (a b t : ℝ) := a + t*(b-a)
def blend (a b : Point) (t : ℝ) : Point := (between a.1 b.1 t,between a.2 b.2 t)
def span (a b : Point) := blend a b '' Ioo 0 1

theorem span_track (ne : a ≠ b) : Track a b (span a b) := by
  refine ⟨blend a b,?_,?_,by simp [blend,between],by simp [blend,between],rfl⟩
  · unfold blend between
    fun_prop
  intro t _ s _ h
  simp only [blend,Prod.mk.injEq,between,add_right_inj] at h
  by_contra hn
  exact ne (Prod.ext (sub_eq_zero.mp ((mul_eq_mul_right_iff.mp h.1).resolve_left hn)).symm
    (sub_eq_zero.mp ((mul_eq_mul_right_iff.mp h.2).resolve_left hn)).symm)

abbrev Grid := ℤ × ℤ
def pt (i : Grid) : Point := (i.1,i.2)
def Step (i j : Grid) :=
  i ≠ j ∧ (i.1 ≤ j.1 ∧ j.1 ≤ i.1+1) ∧ (i.2 ≤ j.2 ∧ j.2 ≤ i.2+1)

def interval (r s : ℤ) (x : ℝ) :=
  (r:ℝ) ≤ x ∧ x < (r:ℝ)+1 ∧ (s:ℝ)-1 < x ∧ x ≤ (s:ℝ)

variable {i j k l : Grid} {r s u v : ℤ} {t x : ℝ}

theorem interval_of_step (h : r ≤ s ∧ s ≤ r+1) (ht : t ∈ Ioo (0:ℝ) 1) :
    interval r s (between r s t) := by
  rcases show s = r ∨ s = r+1 by omega with rfl|rfl <;>
    simp [between,interval]
  exact ⟨by linarith [ht.1],by linarith [ht.2],by linarith [ht.1],by linarith [ht.2]⟩

theorem unique_interval (h : interval r s x) (g : interval u v x) : r = u ∧ s = v := by
  obtain ⟨a,b,c,d⟩ := h
  obtain ⟨e,f,g,h⟩ := g
  have h₁ : r < u+1 := by exact_mod_cast (show (r:ℝ) < u+1 by linarith)
  have h₂ : u < r+1 := by exact_mod_cast (show (u:ℝ) < r+1 by linarith)
  have h₃ : s < v+1 := by exact_mod_cast (show (s:ℝ) < v+1 by linarith)
  have h₄ : v < s+1 := by exact_mod_cast (show (v:ℝ) < s+1 by linarith)
  omega

theorem pt_inj : Function.Injective pt := by
  rintro ⟨r,a⟩ ⟨s,b⟩
  simp [pt]

theorem Step.bounds (h : Step i j) (hz : z ∈ span (pt i) (pt j)) :
    interval i.1 j.1 z.1 ∧ interval i.2 j.2 z.2 := by
  obtain ⟨t,ht,rfl⟩ := hz
  exact ⟨interval_of_step h.2.1 ht,interval_of_step h.2.2 ht⟩

theorem Step.avoids (h : Step i j) (k : Grid) : pt k ∉ span (pt i) (pt j) := by
  intro hz
  obtain ⟨a,b⟩ := h.bounds hz
  obtain ⟨ha,hb⟩ := unique_interval a (show interval k.1 k.1 (pt k).1 by simp [interval,pt])
  obtain ⟨hc,hd⟩ := unique_interval b (show interval k.2 k.2 (pt k).2 by simp [interval,pt])
  exact h.1 (Prod.ext (ha.trans hb.symm) (hc.trans hd.symm))

theorem Step.cross (h : Step i j) (g : Step k l)
    (a : z ∈ span (pt i) (pt j)) (b : z ∈ span (pt k) (pt l)) : i = k ∧ j = l := by
  obtain ⟨ha,hb⟩ := h.bounds a
  obtain ⟨ga,gb⟩ := g.bounds b
  obtain ⟨f,r⟩ := unique_interval ha ga
  obtain ⟨s,t⟩ := unique_interval hb gb
  exact ⟨Prod.ext f s,Prod.ext r t⟩

structure Chart (F : Point → Point) : Prop where
  cont : Continuous F
  inj : Function.Injective F

def patch (F : Point → Point) (i j : Grid) := F '' span (pt i) (pt j)

variable {F : Point → Point}

theorem Chart.track (c : Chart F) (h : Step i j) :
    Track (F (pt i)) (F (pt j)) (patch F i j) :=
  (span_track (pt_inj.ne h.1)).apply c.cont c.inj

theorem Chart.avoids (c : Chart F) (h : Step i j) (k : Grid) :
    F (pt k) ∉ patch F i j :=
  fun ⟨_,hz,e⟩ ↦ h.avoids k (c.inj e ▸ hz)

theorem Chart.cross (c : Chart F) (h : Step i j) (g : Step k l)
    (a : z ∈ patch F i j) (b : z ∈ patch F k l) : i = k ∧ j = l := by
  obtain ⟨z,hz,rfl⟩ := a
  obtain ⟨_,hb,e⟩ := b
  exact h.cross g hz (c.inj e ▸ hb)

end Network

end GroupOptimization.GeneralDeltaIP.Astra.Planar
