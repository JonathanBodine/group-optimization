import GeneralDeltaIP.AstraPlanar.Frame
import GeneralDeltaIP.AstraPlanar.OpenGrid
import GeneralDeltaIP.AstraPlanar.Triangle

/-! # Enclosing the split grid by three terminal arcs -/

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

def branch (L : Layout) : (data L).Edge → Set Point :=
  Sum.elim (fun j ↦ inside L ((arcId L.p L.m).symm j)) (frame (bound L))

theorem not_frame {i} (h : window L.p L.m z) (g : z ∈ frame (bound L) i) : False := by
  obtain ⟨⟨x,y⟩,a,b⟩ := h
  rcases frame_shape (bound_pos L) g with e|⟨_,e|e|e⟩
  · exact a.ne' e
  · exact x.ne' e
  · exact y.ne e
  · exact b.ne e

theorem outside (L : Layout) : Outside (triangle (data L)) (port (data L)) := by
  refine ⟨place L,branch L,⟨place_inj L,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · rintro (j|i)
    · exact trace L ((arcId L.p L.m).symm j)
    · change Track (place L (i.castAdd L.n)) (place L ((i+1).castAdd L.n)) _
      rw [place_port,place_port]
      exact frame_track (bound_pos L) i
  · rintro (j|i) v
    · exact off_place (j:=(arcId L.p L.m).symm j) v
    · change Fin (3+L.n) at v
      change place L v ∉ frame (bound L) i
      induction v using Fin.addCases with
      | left k => rw [place_port]; exact frame_port (bound_pos L) k i
      | right k =>
        rw [place_internal]
        exact not_frame (loc_window ⟨(Fin.isLt _),(Fin.isLt _)⟩)
  · intro e f ne
    apply Set.disjoint_left.mpr
    intro z a b
    rcases e with j|i <;> rcases f with k|l <;> simp only [branch,Sum.elim_inl,Sum.elim_inr] at a b
    · exact ne (congrArg Sum.inl ((arcId L.p L.m).symm.injective (inside_unique a b)))
    · exact not_frame (inside_window a) b
    · exact not_frame (inside_window b) a
    · exact ne (congrArg Sum.inr (frame_unique (bound_pos L) a b))
  · intro v
    change Fin (3+L.n) at v
    induction v using Fin.addCases with
    | left i => rw [place_port]; exact le_rfl
    | right i => rw [place_internal]; exact zero_le_one.trans (loc_ge _)
  · rintro (j|i) z a
    · exact (inside_window (j:=(arcId L.p L.m).symm j) a).2.1.le
    · exact (frame_shape (bound_pos L) (i:=i) a).elim (fun h ↦ h.ge) (fun h ↦ h.1.le)
  · intro i
    change (place L (i.castAdd L.n)).2 = 0
    rw [place_port]
    rfl
  · intro i j ij
    change (place L (i.castAdd L.n)).1 < (place L (j.castAdd L.n)).1
    rw [place_port,place_port]
    exact stair_mono (bound_pos L) ij

end GridFlow

theorem Outside.loopless {E V : Type} {G : Paper.S6.Planar.Graph E V} {t}
    (h : Outside G t) : G.loopless := by
  obtain ⟨f,U,d,_⟩ := h
  exact fun e g ↦ (d.arcs e).ne (congrArg f g)

end Network

end GroupOptimization.GeneralDeltaIP.Astra.Planar
