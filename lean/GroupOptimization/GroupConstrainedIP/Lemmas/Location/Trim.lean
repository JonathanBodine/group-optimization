import GroupOptimization.GroupConstrainedIP.Lemmas.Location.Charge

/-!
# Restricting each cluster to its input-to-output paths
-/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Location

open GainGraphs Residual
open scoped Classical

variable {V E : Type} {D : GainMultidigraph V E Unit} {w l : ℕ} (C : Chain D w l true)

def reduced (i : Fin l) : Cluster D w := by
  let part : Region V E :=
    ⟨{v | ∃ p, C.Internal i p ∧ v ∈ p.toWalk.verts},{a | ∃ p, C.Internal i p ∧ a ∈ p.arcs}⟩
  refine ⟨part,(C.cluster i).I,(C.cluster i).O,(C.cluster i).size,(C.cluster i).apart,?_,?_⟩
  · rintro a ⟨p,hp,ha⟩
    exact ⟨⟨p,hp,tail_mem_verts _ ha⟩,⟨p,hp,head_mem_verts _ ha⟩⟩
  intro A B ha hb eq
  obtain ⟨L,hs,ht,hu⟩ := (C.cluster i).link A B ha hb eq
  have internal (j) : C.Internal i (L.path j) :=
    ⟨ha (by have t := initial L j; rw [hs] at t; exact t),hb (by rw [← ht]; exact terminal L j),fun _ h ↦ hu.2 ⟨j,h⟩,fun _ h ↦ hu.1 ⟨j,h⟩⟩
  refine ⟨L,hs,ht,?_,?_⟩
  · rintro x ⟨j,hx⟩
    exact ⟨_,internal j,hx⟩
  · rintro a ⟨j,ha⟩
    exact ⟨_,internal j,ha⟩

theorem trim : ∃ T : Chain D w l true, T.Trimmed ∧ ∀ i, (T.cluster i).I = (C.cluster i).I := by
  have sub (i) : (reduced C i).part.nodes ⊆ (C.cluster i).part.nodes := by
    rintro v ⟨p,hp,hv⟩
    exact hp.2.2.2 _ hv
  let T : Chain D w l true := {
    pos := C.pos
    cluster := reduced C
    apart := fun i j h ↦ (C.apart h).mono (sub i) (sub j)
    join := C.join
    existsJoin := C.existsJoin
    ends := C.ends
    separate := C.separate
    interiors := fun i L he a j v hv hm ↦ C.interiors i L he a j v hv (sub j hm) }
  have inside (i p) (h : C.Internal i p) : T.Internal i p :=
    ⟨h.1,h.2.1,fun _ h' ↦ ⟨p,h,h'⟩,fun _ h' ↦ ⟨p,h,h'⟩⟩
  refine ⟨T,⟨?_,?_⟩,fun _ ↦ rfl⟩
  · rintro i v ⟨p,hp,hv⟩
    exact ⟨p,inside _ _ hp,hv⟩
  · rintro i a ⟨p,hp,ha⟩
    exact ⟨p,inside _ _ hp,ha⟩

end GroupOptimization.GroupConstrainedIP.Location
