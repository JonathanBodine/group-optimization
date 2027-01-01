import GeneralDeltaIP.Paper3.WallWindow
import GeneralDeltaIP.WallRegionBands.Results
import GeneralDeltaIP.WallRegionSupports.Results
import GeneralDeltaIP.WallRegionBarrier.Results
import GeneralDeltaIP.WallRegionEvery.Results

/-! # Concentric separated bands in the graph of marked coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.WallArrange

open WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : WallRegion.Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

variable {M : Type} {L : Space P.Labels} {z : P.Labels → P.Labels}
    {s : M → P.Labels} {f : Bits P.Labels →ₗ[ZMod 2] Bits M}

def Surround : Prop :=
  ∀ a m b n w : ℕ, ∃ t₀, ∀ t, t₀ ≤ t → ∀ (P : WallRegion.Panel a m t)
    {M : Type} [Fintype M] (L : Space P.Labels) (z : P.Labels → P.Labels)
    (s : M → P.Labels) (f : Bits P.Labels →ₗ[ZMod 2] Bits M),
    Brick.Model P.R L P.lengths P.steps z s f → 10 ≤ b →
      Nonempty (Bands (L.map f) (P.peripheral z s) n w)

theorem scales (d n : ℕ) :
    ∃ t₀ : ℕ, 81*d ≤ t₀ ∧ ∃ u : Fin n → ℕ,
      (∀ i, 4096*d ≤ u i ∧ 129*u i ≤ t₀) ∧ (∀ i j, i < j → 4096*u i ≤ u j) := by
  let v := fun k : ℕ ↦ d * 4096^(k+1)
  have mono : Monotone v := fun i j ij ↦
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ ij))
  have first : 4096*d = v 0 := by simp [v,Nat.mul_comm]
  refine ⟨129*v n,?_,fun i ↦ v i,?_,?_⟩
  · have step := mono (Nat.zero_le n)
    omega
  · intro i
    exact ⟨first.le.trans (mono (Nat.zero_le _)),Nat.mul_le_mul_left _ (mono i.isLt.le)⟩
  intro i j ij
  have next : 4096 * v i = v (i.val+1) := by
    unfold v
    rw [pow_succ _ (i.val+1)]
    ring
  exact next.le.trans (mono (show i.val+1 ≤ j.val from ij))

theorem surround_of_regions (diskOut : WallWidth.MarkedDisk) (bandOut : MarkedBand)
    (cut : Barrier) (sep : Remote) : Surround := by
  intro a m b n w
  let d := WallRegion.base a m b w
  have defD : d = 80*(start a m + Brick.height (b + 3*w + 1) + reach a m) := rfl
  obtain ⟨t₀,td,u,sizes,spaced⟩ := scales d n
  refine ⟨t₀,?_⟩
  intro t large P M _ L z s f model width
  obtain ⟨c,mid⟩ := hub a m t P
  obtain ⟨X,_,free,inside,joins,wide⟩ := diskOut a m t P L z s f c b w d model mid
    width le_rfl (td.trans large)
  have high (i) : 80*start a m + 2*reach a m ≤ u i := by have := (sizes i).1; omega
  have low (i) : 129*u i ≤ t := (sizes i).2.trans large
  choose Y encl _free loc linked using fun i ↦
    bandOut a m t P L z s f c (u i) model mid (high i) (low i)
  have ref := reflect L z s f model.clean model.shows
  have conn := whole _ _ z s ref (universal a m t P L
    (show start a m ≤ t by omega) model.polarity)
  have dis : Disjoint (s ⁻¹' X) (P.peripheral z s) :=
    Set.disjoint_left.mpr fun _ hx hp ↦ hp (free hx)
  have farOut (j) (k : ℕ) (le : 8*k ≤ u j/2) :
      ∀ v ∈ P.sites (z ⁻¹' Y j), ¬ far (8*k) c v := by
    intro v hv near
    apply (loc j hv).2
    unfold far within close at near ⊢
    omega
  refine ⟨⟨s ⁻¹' X,fun i ↦ s ⁻¹' Y i,ref.lives,conn,wide,joins,dis,linked,?_,?_,?_⟩⟩
  · intro i
    have first := (sizes i).1
    refine cut a m t P L z s f c (u i) X (Y i) model mid (high i) (low i) ?_ (encl i) (loc i)
    intro v hv
    have dist : far (81*d) c v := inside hv
    change far (u i / 2) c v
    unfold far within close at dist ⊢
    omega
  · intro i
    have first := (sizes i).1
    have room := low i
    exact (sep a m t P L z s f c (81*d) X (Y i) model mid (by omega) (by omega)
      (fun _ hv ↦ inside hv) (farOut i _ (by omega))).1
  have earlier (i j) (lt : i < j) : Apart (L.map f) (s ⁻¹' Y i) (s ⁻¹' Y j) := by
    have step := spaced i j lt
    have room := low j
    have first := high i
    exact (sep a m t P L z s f c (129*u i) (Y i) (Y j) model mid (by omega) (by omega)
      (fun _ hv ↦ (loc i hv).1) (farOut j _ (by omega))).1
  intro i j ne
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact earlier i j lt
  exact (earlier j i lt).symm

theorem surround : Surround := surround_of_regions WallWidth.markedDisk markedBand barrier remote

end GroupOptimization.GeneralDeltaIP.Paper.S3.WallArrange
