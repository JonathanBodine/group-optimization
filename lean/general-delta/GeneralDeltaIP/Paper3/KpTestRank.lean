import GeneralDeltaIP.Paper3.KpRetraction

/-! # Bounding the number of independent nonlocal quotient conditions -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

variable {P : Set E} {H : Space E} {s j d : ℕ}

theorem test_scores (pot : Potentials (center L P) B q)
    (full : B.map (marks E T) = ⊤) (H : Space E) :
    ∃ C ≤ B, Potentials (center (L ⊓ dual H) P) C q ∧
      Fintype.card T ≤ finrank (ZMod 2) (C.map (marks E T)) + finrank (ZMod 2) H := by
  let f := phys E T
  let C := B ⊓ (dual H).comap f
  have le : C ≤ B := inf_le_left
  refine ⟨C,le,⟨?_,⟨pot.constant,(dual H).zero_mem⟩,fun x hx ↦ pot.edges x hx.1⟩,?_⟩
  · ext x
    rw [mem_center_iff,Submodule.mem_inf]
    constructor
    · rintro ⟨z,⟨hz,mem⟩,rfl⟩
      have h : phys E T z ∈ center L P := by rw [← pot.columns]; exact ⟨z,hz,rfl⟩
      exact ⟨⟨h.1,mem⟩,(mem_center_iff ..).mp h |>.2⟩
    rintro ⟨⟨hx,mem⟩,zero⟩
    have h : x ∈ B.map (phys E T) := by rw [pot.columns]; exact (mem_center_iff ..).mpr ⟨hx,zero⟩
    obtain ⟨z,hz,rfl⟩ := h
    exact ⟨z,⟨hz,mem⟩,rfl⟩
  have rank : distance C B ≤ finrank (ZMod 2) H := by
    have loss := (distance_inf_le _ _ B).trans (Mark.distance_comap f (dual H) ⊤)
    rw [Submodule.comap_top,top_inf_eq,inf_comm,distance_of_le le_top,finrank_top,Module.finrank_pi] at loss
    have eq : finrank (ZMod 2) H + finrank (ZMod 2) (dual H) = Fintype.card E := finrank_add_finrank_dual H
    exact loss.trans (by omega)
  have bound := (distance_map_le C B (marks E T)).trans rank
  rw [distance_of_le (Submodule.map_mono le),full,finrank_top,Module.finrank_pi] at bound
  omega


theorem test_rank [DecidableEq T] (pot : Potentials (center L P) B q)
    (small : finrank (ZMod 2) ↥(B ⊓ LinearMap.ker (marks E T)) ≤ d)
    (A : Bits E →ₗ[ZMod 2] Bits T)
    (lift : ∀ v, ∃ x ∈ B, marks E T x = v ∧ ∀ h, h ⬝ᵥ phys E T x = A h ⬝ᵥ v)
    (light : ∀ e, wt (A (Pi.single e 1)) ≤ 4)
    (flag : nonregularity (L ⊓ dual H) ≤ s) (dim : finrank (ZMod 2) H ≤ j)
    (many : 2^cliqueBound s*3 + j < Fintype.card T)
    (low : ∀ h ∈ H, wt (A h) ≤ 4 * d + 2 * j → h ∈ U) :
    finrank (ZMod 2) H ≤ finrank (ZMod 2) U + cliqueBound s := by
  obtain ⟨J,B',p,shown,full,val,cost⟩ := gauge_prices pot small A lift light
  obtain ⟨C,sub,view,loss⟩ := test_scores shown full H
  obtain ⟨r,t,eq,basis⟩ := sample_basis C
  obtain ⟨p',u,sc⟩ := scores basis
  obtain ⟨D,α,bound,near⟩ := representatives view sc ((center_flag _ _).trans flag) (by omega)
  obtain ⟨β,back,near'⟩ := retract sc near
  let f := (collapse β).comp p
  have im : H.map f ≤ D := by
    rintro _ ⟨x,hx,rfl⟩
    refine collapsed sc near' (p x) (fun z hz ↦ ?_)
    rw [← val _ _ (sub hz)]
    have mem : phys E T z ∈ center (L ⊓ dual H) J := by rw [← view.columns]; exact ⟨z,hz,rfl⟩
    exact mem_dual.mp mem.1.2 x hx
  have ker : H ⊓ LinearMap.ker f ≤ U := by
    rintro x ⟨hx,zero⟩
    have tiny := retraction_weight back (p x) (LinearMap.mem_ker.mp zero)
    apply low x hx
    have := cost x
    omega
  have key := finrank_map_add_finrank_inf_ker H f
  exact key.symm.le.trans ((Nat.add_le_add ((Submodule.finrank_mono im).trans bound)
    (Submodule.finrank_mono ker)).trans (Nat.add_comm ..).le)

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
