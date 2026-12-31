import GeneralDeltaIP.FlowBoard.Offer
import GeneralDeltaIP.FlowBoard.Trial

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix GainGraphs GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Board

variable {G : Type} [AddCommGroup G] {g n r D P M B N : ℕ} {J : Instance G}

theorem correctedLive {E : Type} {R : J.Roots E} {A : Atlas J.n G}
    {H : AddSubgroup G} {τ b : ℚ} {π : Fin J.n → G} {σ : G}
    {U : Fin J.s → Finset (Fin 3)} (t : J.Trial) (d : J.Word)
    (p : A.PieceData R H b t.X t.Y π σ U) (h : b ≤ τ) :
    J.corrected (t.live d H τ) U π σ (b/32) H := by
  intro i hi
  exact p.corrected τ h i (mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩)

end Board

open Board in
theorem boardPrice : BoardPrice := by
  intro piece sparse restrict r G _ g e D
  obtain ⟨N,hN,go⟩ := restrict r e D
  refine ⟨N,hN,?_⟩
  intro H proper sub P M B Ω src J E R A τ b d hs hj ha ht hb hd ready full pos le good
  obtain ⟨m,w,hw,rich⟩ := sparse (2*B) e (J := J) hs hj
  have seed : Binary src (fun _ ↦ Seed.seed true) := bitData_iff.mp hs
  have data := bitData_iff.mp hj
  have atlas := bitData_iff.mp ha
  have keys := bitData_iff.mp hd
  have list := bitData_iff.mp hw
  have mask := Binary.map seed ((data.pair atlas).pair (keys.pair list)) fun _ t ↦
    Board.maskCode (K := J) (A := A) (d := d) (w := w) t.fst.fst t.fst.snd t.snd.fst t.snd.snd
  let n (i) := (Board.mask e (A i) (w i) (d i)).card
  have count : Binary src (fun i ↦ .idx (n i)) := Binary.map seed mask fun _ x ↦ x.card
  let T := Steps n
  let L (i : T) := J i.1
  let W (i : T) := Board.choose e (A i.1) (w i.1) (d i.1) i.2
  let arg := Binary.arg (fun i : T ↦ src i.1) (fun i ↦ .idx i.2.val)
  have ss := arg.fst.seq (seed.pull Sigma.fst)
  have dd := arg.fst.seq (data.pull Sigma.fst)
  have aa := arg.fst.seq (atlas.pull Sigma.fst)
  have kk := arg.fst.seq (keys.pull Sigma.fst)
  have ττ := arg.fst.seq ((bitData_iff.mp ht).pull Sigma.fst)
  have bb := arg.fst.seq ((bitData_iff.mp hb).pull Sigma.fst)
  have ww := arg.fst.seq (list.pull Sigma.fst)
  have mask' := arg.fst.seq (mask.pull Sigma.fst)
  have hW := Binary.map ss ((aa.pair ww).pair (mask'.pair arg.snd)) fun _ x ↦
    Board.chooseCode (K := L) (A := fun i : T ↦ A i.1) (d := fun i ↦ d i.1)
      (w := fun i ↦ w i.1) (a := fun i ↦ i.2)
      x.fst.fst x.fst.snd x.snd.fst x.snd.snd
  have valid (i : T) := Board.selected e (A i.1) (w i.1) (d i.1) i.2
  obtain ⟨π,σ,U,hπ,hσ,hU,p⟩ := piece r e H P M B (J := L)
    (E := fun i : T ↦ E i.1) (R := fun i ↦ R i.1) (A := fun i ↦ A i.1)
    (b := fun i ↦ b i.1) (X := fun i ↦ (W i).X) (Y := fun i ↦ (W i).Y)
    ss.finish dd.finish aa.finish hW.fst.fst.finish hW.fst.snd.finish
    (fun i ↦ ready i.1) (fun i ↦ full i.1) (fun i ↦ pos i.1) (fun i ↦ good i.1)
    (fun i ↦ (valid i).1)
  have live := Binary.map ss ((dd.pair hW).pair (ττ.pair kk)) fun _ x ↦
    Board.liveCode (K := L) (W := W) (d := fun i : T ↦ d i.1) H
      x.fst.fst x.fst.snd x.snd.fst x.snd.snd
  have demand := Binary.map ss ((dd.pair hW).pair kk) fun _ x ↦
    Board.demandCode (K := L) (W := W) (d := fun i : T ↦ d i.1) x.fst.fst x.fst.snd x.snd
  have target := Binary.integer ss (dd.pair hW) fun _ h x ↦
    Board.targetCode (K := L) (W := W) h x.fst x.snd
  have price : Binary _ (fun i : T ↦ .rat (b i.1 / 32)) :=
    Binary.map ss bb fun F h ↦ (h.divQ (Run.const F 32).castQ fun _ ↦ by norm_num).congr
      fun _ ↦ by norm_num
  obtain ⟨yes,y,code,spec⟩ := go H proper sub (J := L)
    (F := fun i ↦ (W i).live (d i.1) H (τ i.1)) (U := U) (π := π) (σ := σ)
    (T := fun i ↦ b i.1 / 32) (d := fun i ↦ (W i).demand (d i.1)) (a := fun i ↦ (W i).target)
    ss.finish dd.finish live.finish hU hπ hσ price.finish demand.finish target.finish
    (fun i ↦ ready i.1) (fun i ↦ div_pos (pos i.1) (by norm_num))
    (fun i ↦ Board.correctedLive (W i) (d i.1) (p i) (le i.1))
  let out (i : T) : (L i).Offer := ⟨yes i,W i,y i⟩
  have result := Binary.map ss ((dd.pair hW).pair (bitData_iff.mp code)) fun _ x ↦
    Board.offerCode (K := L) (W := W) (yes := yes) (z := y) x.fst.fst x.fst.snd x.snd
  refine ⟨n,fun i j ↦ out ⟨i,j⟩,?_,?_,(Binary.tab count result).finish,fun i ↦ ⟨?_,?_⟩⟩
  · exact (Binary.map seed data fun _ x ↦ Board.startCode x).finish
  · exact (Binary.integer seed (data.pair keys) fun _ h x ↦
      Board.stopCode h x.fst x.snd).finish
  · intro j ok
    obtain ⟨f,h,acc⟩ := (spec ⟨i,j⟩).1 ok
    exact ⟨(valid ⟨i,j⟩).1,(valid ⟨i,j⟩).2,⟨f,h⟩,fun k ne ↦ (acc k ne).1⟩
  intro t edge sep sm
  obtain ⟨j,eq⟩ := Board.covers (B := B) e (A i) (w i) (d i) (rich i) t edge sep sm
  subst t
  exact ⟨j,rfl,π ⟨i,j⟩,σ ⟨i,j⟩,U ⟨i,j⟩,p ⟨i,j⟩,fun z h ↦
    (spec ⟨i,j⟩).2 z h.1 h.2⟩

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
