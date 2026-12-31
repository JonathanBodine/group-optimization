import GeneralDeltaChallenges.GridPorts
import GeneralDeltaIP.GridPatching.Results

/-! # Projecting the patched circuit words onto a bipartite code -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations Block
open scoped Classical

theorem portProjection : PortProjection := by
  intro E _ k U common C D K L p r e ports
  obtain ⟨J,allowed,patch⟩ :=
    patching U (Sum.elim C D) (Sum.elim K L) ports.inj ports.dir
  have read (x : Bits E) (hx : x ∈ center U J) (v : Ends k) (t : Fin k) :
      x (e v t) = x (p v t) + x (r (edge v t)) :=
    ports.read v t x hx.1 (allowed x hx (.inl v)) (allowed x hx (.inr (edge v t)))
  refine ⟨J,r,fun z ↦ e (.inl z.1) z.2,fun z ↦ e (.inr z.2) z.1,?_,?_⟩
  · intro x hx
    refine ⟨fun z ↦ x (p (.inl z.1) z.2),fun z ↦ x (p (.inr z.2) z.1),⟨?_,?_⟩,?_⟩
    · exact fun i ↦ ports.mode (.inl i) x (allowed x hx (.inl (.inl i)))
    · exact fun j ↦ ports.mode (.inr j) x (allowed x hx (.inl (.inr j)))
    rintro ⟨i,j⟩
    exact ⟨read x hx (.inl i) j,read x hx (.inr j) i⟩
  intro a b u fits
  let endpoint : Ends k → Bits (Fin k) :=
    Sum.elim (fun i j ↦ a (i,j)) (fun j i ↦ b (i,j))
  have mode (v : Ends k) : Mode common (endpoint v) := by
    cases v with
    | inl i => exact fits.1 i
    | inr j => exact fits.2 j
  choose left okLeft value using fun v ↦ ports.realize v (endpoint v) (mode v)
  choose right okRight bit using fun z ↦ ports.free z (u z)
  have ok (i : Ends k ⊕ Board k) :
      Allows (Sum.elim C D i) (Sum.elim K L i) (Sum.elim left right i) := by
    cases i with
    | inl v => exact okLeft v
    | inr z => exact okRight z
  obtain ⟨x,hx,same⟩ := patch (Sum.elim left right) ok
  have free (z : Board k) : x (r z) = u z :=
    (same (.inr z) _ (ports.right z)).trans (bit z)
  have eval (v : Ends k) (t : Fin k) : x (e v t) = endpoint v t + u (edge v t) := by
    have val : x (p v t) = endpoint v t :=
      (same (.inl v) _ (ports.left v t)).trans (value v t)
    rw [read x hx,val,free]
  refine ⟨x,hx,?_⟩
  rintro ⟨i,j⟩
  exact ⟨free (i,j),eval (.inl i) j,eval (.inr j) i⟩

end GroupOptimization.GeneralDeltaIP.Grid
