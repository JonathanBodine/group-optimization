import GeneralDeltaChallenges.TerminalBlock
import GeneralDeltaIP.TerminalTranslate.Results
import GeneralDeltaIP.TerminalAssign.Send
import GeneralDeltaIP.TerminalNeighbors.Results

/-! # Terminal-supported words, parity and restriction of a sketch -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {h : K →ₗ[ZMod 2] Bits (M ⊕ V)} {U : Set (M ⊕ V)}

theorem Sketch.restrict (d : Sketch S Q t h) (sub : X ⊆ S) : Sketch X Q t h :=
  ⟨d.inj.mono (show whole X Q ≤ whole S Q from sup_le_sup le_rfl (Submodule.span_mono sub)),
    d.acts,fun _ hx ↦ d.edges _ (sub hx)⟩

theorem terminal_support (z : Bits M) : support (terminal M V z) ⊆ roots M V := by
  rintro (i|i) hi
  · exact ⟨i,rfl⟩
  exact (hi rfl).elim

theorem on_roots {z : Bits (M ⊕ V)} (sub : support z ⊆ roots M V) :
    z = terminal M V (fun i ↦ z (.inl i)) := by
  funext i
  rcases i with i | i
  · rfl
  exact by_contra fun nz ↦ by obtain ⟨j,eq⟩ := sub (show Sum.inr i ∈ support z from nz); cases eq

theorem Simple.terminal_map {z : Bits M} (s : Simple z) (V : Type) :
    Simple (terminal M V z) := by
  rcases s with rfl|⟨a,b,rfl⟩
  · exact .inl (map_zero _)
  exact .inr ⟨.inl a,.inl b,by funext i; cases i <;> simp [terminal,pair,Pi.single_apply]⟩

theorem Simple.light {z : Bits V} (s : Simple z) : wt z ≤ 2 := by
  unfold wt
  rcases s with rfl|⟨a,b,rfl⟩
  · simp
  by_cases ne : a = b
  · simp [ne,self_pair]
  rw [support_pair ne,Set.ncard_pair ne]

variable [Fintype M] [Fintype V]

theorem of_light_even {z : Bits V} (ev : z ∈ even V) (small : wt z ≤ 2) : Simple z := by
  by_cases zero : z = 0
  · exact .inl zero
  obtain ⟨b,hb⟩ := Function.ne_iff.mp zero
  have sum : ∑ i, z i = 0 := by
    have eq : parity Set.univ z = 0 := LinearMap.mem_ker.mp ev
    simpa [parity] using eq
  obtain ⟨a,_,eq⟩ := light_pair sum small hb
  exact .inr ⟨a,b,eq⟩

theorem Sketch.parity (d : Sketch S Q t h) (pub : Public Q t) (hx : x ∈ whole S Q) :
    h x ∈ even (M ⊕ V) := by
  have incl : whole S Q ≤ (even (M ⊕ V)).comap h := by
    refine sup_le ?_ (Submodule.span_le.mpr fun y hy ↦ (d.edges y hy).mem_even)
    intro y hy
    change h y ∈ even (M ⊕ V)
    rw [d.acts _ hy,terminal_even,← pub.full]
    exact ⟨y,hy,rfl⟩
  exact incl hx

theorem Sketch.roots_iff (d : Sketch S Q t h) (pub : Public Q t) (hx : x ∈ whole S Q) :
    support (h x) ⊆ roots M V ↔ x ∈ Q := by
  refine ⟨fun sub ↦ ?_,fun hq ↦ by rw [d.acts _ hq]; exact terminal_support _⟩
  have eq := on_roots sub
  have mem := d.parity pub hx
  rw [eq,terminal_even,← pub.full] at mem
  obtain ⟨y,hy,read⟩ := mem
  have same : x = y := d.inj hx ((show Q ≤ whole S Q from le_sup_left) hy)
    (by rw [d.acts _ hy,read]; exact eq)
  exact same.symm ▸ hy

end GroupOptimization.GeneralDeltaIP.Terminal
