import GeneralDeltaIP.AstraPlanar.Lattice
import GeneralDeltaIP.FlowScalar.Numbering

/-! # The split grid as an integer triangular lattice -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open FlowScalar ResiduePatterns FlowPrivate Paper.S6.Tables Paper.S6.Planar GroupSFM GroupSFM.Machine
open GroupConstrainedIP
open scoped Classical
namespace Network
open Set
variable {a b c z : Point} {U T : Set Point}
namespace GridFlow
variable {p m : ℕ} {e f : Arc p m} {u v : Node} {L : Layout}

def raw (p : ℕ) : Node → Grid
  | .inl i =>
    if i < p then (-((p-1-i:ℕ) : ℤ)-1, -2*((p-1-i:ℕ) : ℤ)-1)
    else (2*((i-p:ℕ) : ℤ)+1, ((i-p:ℕ) : ℤ)+1)
  | .inr (false,r,a) => (2*(a:ℤ)-r,(a:ℤ)-2*r-1)
  | .inr (true,r,a) => (2*(a:ℤ)-r+1,(a:ℤ)-2*r)

theorem raw_inj (p) : Function.Injective (raw p) := by
  rintro (i|⟨(_|_),r,a⟩) (j|⟨(_|_),s,b⟩) h <;>
    simp only [raw] at h <;> (try split_ifs at h) <;> simp at h ⊢ <;> omega

def face (z : Point) : Point := (z.1+z.2,2+min (2*z.1-z.2) (z.1-2*z.2))

theorem chart : Chart face := by
  refine ⟨by unfold face; fun_prop,?_⟩
  rintro ⟨r,a⟩ ⟨s,b⟩ h
  simp only [face,Prod.mk.injEq,min_def] at h ⊢
  split_ifs at h <;> constructor <;> linarith [h.1,h.2]

def loc (p : ℕ) (u : Node) := face (pt (raw p u))

theorem loc_inj (p) : Function.Injective (loc p) :=
  chart.inj.comp (pt_inj.comp (raw_inj p))

theorem step (e : Arc p m) : Step (raw p (tail e)) (raw p (head e)) := by
  rcases e with ⟨r,a,k⟩
  fin_cases k <;> simp [tail,head,west,south] <;>
    (try split_ifs) <;> simp only [raw,Step] <;> (try split_ifs) <;> simp <;> omega

theorem edge_eq (h : tail e = tail f) (g : head e = head f) : e = f := by
  rcases e with ⟨r,a,k⟩
  rcases f with ⟨s,b,l⟩
  fin_cases k <;> fin_cases l <;>
    simp [tail,head,south,west,ite_eq_iff,eq_ite_iff,Fin.ext_iff] at h g ⊢ <;> omega

def segment (e : Arc p m) := patch face (raw p (tail e)) (raw p (head e))

theorem track (e : Arc p m) : Track (loc p (tail e)) (loc p (head e)) (segment e) :=
  chart.track (step e)

theorem avoids (e : Arc p m) (u) : loc p u ∉ segment e := chart.avoids (step e) _

theorem cross (a : z ∈ segment e) (b : z ∈ segment f) : e = f := by
  obtain ⟨ht,hh⟩ := chart.cross (step e) (step f) a b
  exact edge_eq (raw_inj _ ht) (raw_inj _ hh)

theorem slot_eq {i} (h : tail e = .inl i ∨ head e = .inl i)
    (g : tail f = .inl i ∨ head f = .inl i) : e = f := by
  rcases e with ⟨r,a,k⟩
  rcases f with ⟨s,b,l⟩
  fin_cases k <;> fin_cases l <;>
    simp [tail,head,south,west,ite_eq_iff,Fin.ext_iff] at h g ⊢ <;> omega

end GridFlow
end Network

end GroupOptimization.GeneralDeltaIP.Astra.Planar
