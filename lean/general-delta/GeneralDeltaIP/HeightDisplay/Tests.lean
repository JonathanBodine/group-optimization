import GeneralDeltaIP.HeightDisplay.Graph
import TrimodularIP.Sites.Matrix

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.HeightsFrame

open Gain Terminals Circuits Matrix Function
open scoped Classical

variable {n q : ℕ} (F : Frame n)

def coord (p : Vertex F → ℝ) (v : Fin F.t) := p (some (v,false))

def signed (i : Fin n) : Vertex F → Prop
  | none => True
  | some (v,b) => v ∈ F.sites i ∧ b = tag F i v

structure Test where
  z : Fin n → ℤ
  circ : Circuit (null F.M) z
  block : Fin n
  supp : ∀ i ∉ F.S block, z i = 0
  a : Vertex F
  b : Vertex F
  left : signed F block a
  right : signed F block b
  read : ∀ p : Vertex F → ℝ, (∀ v, p (rev F v) = -p v) →
    realGain (F.P *ᵥ z) ⬝ᵥ coord F p = p a - p b

variable {F}

private theorem localBlock (h : F.Valid q) {z} (circ : Circuit (null F.M) z) :
    ∃ i, ∀ j ∉ F.S i, z j = 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (realVec_eq_zero.not.mp circ.elementary.ne)
  obtain ⟨i,hi,_⟩ := h.partition j
  let w := fun k ↦ if k ∈ F.S i then z k else 0
  have nz : w ≠ 0 := fun e ↦ hj (by simpa [w,hi] using congrFun e j)
  have ker : F.M *ᵥ w = 0 := by
    funext r
    obtain ⟨d,hd⟩ := h.privateRows r
    by_cases e : d = i
    · subst d
      refine Eq.trans ?_ (congrFun (mem_null.mp circ.elementary.mem) r)
      change ∑ k, F.M r k * w k = ∑ k, F.M r k * z k
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases s : k ∈ F.S i
      · simp [w,s]
      simp [hd k s]
    change ∑ k, F.M r k * w k = 0
    apply Finset.sum_eq_zero
    intro k _
    by_cases s : k ∈ F.S i
    · have miss : k ∉ F.S d := fun t ↦ e ((h.partition k).unique t s)
      simp [hd k miss]
    simp [w,s]
  have sub : support (realVec w) ⊆ support (realVec z) := by
    rw [support_realVec,support_realVec]
    intro k hk e
    exact hk (by simp [w,e])
  have same := circ.elementary.minimal _ (mem_null.mpr ker) (realVec_eq_zero.not.mpr nz) sub
  rw [support_realVec,support_realVec] at same
  refine ⟨i,fun k hk ↦ ?_⟩
  by_contra ne
  exact (show w k ≠ 0 from same.symm.subset ne) (ite_eq_right hk)

theorem zero {p : Vertex F → ℝ} (odd : ∀ v, p (rev F v) = -p v) : p none = 0 := by
  have h : p none = -p none := odd none
  linarith

private theorem endpoint {i : Fin n} {x : Fin F.t → ℤ} (hx : x ∈ F.terminals i) :
    ∃ a, signed F i a ∧ ∀ p : Vertex F → ℝ, (∀ v, p (rev F v) = -p v) →
      realGain x ⬝ᵥ coord F p = p a := by
  rcases hx with rfl | ⟨v,hv,rfl⟩
  · refine ⟨none,trivial,fun p odd ↦ ?_⟩
    simp [zero odd,realGain,dotProduct]
  refine ⟨some (v,tag F i v),⟨hv,rfl⟩,fun p odd ↦ ?_⟩
  have eq : realGain (F.site i v) ⬝ᵥ coord F p = (F.signs i v : ℝ) * coord F p v := by
    simp [realGain,dotProduct,Frame.site]
  rw [eq]
  by_cases h : v ∈ F.neg i
  · have e : p (some (v,true)) = -p (some (v,false)) := odd (some (v,false))
    simp [tag,h,Frame.signs,coord,e]
  simp [tag,h,Frame.signs,coord]

theorem hasTest (h : F.Valid q) {z} (circ : Circuit (null F.M) z) :
    ∃ j : Test F, j.z = z := by
  obtain ⟨i,sub⟩ := localBlock h circ
  obtain ⟨x,hx,y,hy,eq⟩ := h.exports i z circ sub
  obtain ⟨a,ha,va⟩ := endpoint hx
  obtain ⟨b,hb,vb⟩ := endpoint hy
  refine ⟨⟨z,circ,i,sub,a,b,ha,hb,fun p odd ↦ ?_⟩,rfl⟩
  have expand : realGain (x - y) = realGain x - realGain y := by
    ext j
    simp [realGain]
  rw [eq,expand,sub_dotProduct,va p odd,vb p odd]

def atlas (h : F.Valid q) : Atlas n where
  I := Fin n
  J := Test F
  V := Vertex F
  G := mirror F
  owner i := (h.partition i).choose
  block := Test.block
  left := Test.a
  right := Test.b
  z := Test.z
  sites := sites F

private theorem atSite {i : Fin n} {v : Vertex F} (s : signed F i v) : sites F i v := by
  rcases v with _ | ⟨v,b⟩
  · trivial
  exact s.1

private theorem active {i : Fin n} {v : Vertex F} (s : signed F i v)
    (ne : rev F v ≠ v) : ∃ t ∈ F.sites i, v = some (t,tag F i t) := by
  rcases v with _ | ⟨v,b⟩
  · exact (ne rfl).elim
  exact ⟨v,s.1,by rw [s.2]⟩

theorem localTests (h : F.Valid q) : (atlas h).Local where
  unit j := (TrimodularIP.Sites.UnitSpace.of_null h.tu).unit j.z j.circ
  support j i ne := (h.partition i).unique (h.partition i).choose_spec.1
    (by_contra fun e ↦ ne (j.supp i e))
  ends j := ⟨atSite j.left,atSite j.right⟩
  link j a b := by
    obtain ⟨v,hv,left⟩ := active j.left a
    obtain ⟨w,hw,right⟩ := active j.right b
    change j.a = j.b ∨ adj F j.a j.b
    rw [left,right]
    exact .inr ⟨j.block,hv,hw,iff_of_true rfl rfl⟩
  clique := clique F

end GroupOptimization.GeneralDeltaIP.Terrain.HeightsFrame
