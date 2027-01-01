import GeneralDeltaIP.Paper6.ShoreSteps

/-! # One compact LP in the body of the prescribed residual loop -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Shore

open Finset Matrix GeneralDeltaIP.Flow Flow.Cone Flow.Cone.Tariff FiniteLP
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Moves Stable GroupConstrainedIP.Certificates TrimodularIP.Program TrimodularIP.Margin
open private orientCode priceCode toggleCode from GeneralDeltaIP.FlowMoves.Residual
open private loop power from GeneralDeltaIP.FlowMoves.Circulation

variable {Ω : Type} {src : Ω → Value} {E : Env Ω} {n m : Ω → ℕ}
    {f : ∀ i, Fin (m i) → Dart (Fin (n i))}
    {c x : ∀ i, Fin (m i) → ℤ}

theorem singleStep (seed : Binary src (fun _ ↦ Seed.seed true))
    (g : Binary src (fun i ↦ graphCode (f i)))
    (hc : Binary src (fun i ↦ .integerVector (c i)))
    (hx : Binary src (fun i ↦ .integerVector (x i))) :
    ∃ y : ∀ i, Fin (m i) → ℤ, Binary src (fun i ↦ .integerVector (y i)) ∧
      ∀ i, Next (f i) (c i) (x i) (y i) := by
  have gf := Binary.map seed (g.pair hx) fun _ h ↦ orientCode h.fst h.snd
  have cf := Binary.map seed (hc.pair hx) fun _ h ↦ priceCode h.fst h.snd
  have tilted := Binary.map seed cf fun _ a ↦ Stable.Box.tiltCode a.len a
  obtain ⟨Z,h,z⟩ := Tariff.solve true seed gf tilted (fun i ↦ trial_ok _ _)
  have use := Binary.map seed (cf.pair z.snd.snd) fun _ a ↦ usageCode a.fst.len a.snd
  have r := Binary.map seed z.fst.snd fun _ a ↦ rateCode a
  have u := Binary.map seed (r.pair use) fun _ a ↦ extractCode a.fst a.snd
  exact ⟨_,Binary.map seed (hx.pair u) fun _ a ↦ toggleCode a.fst a.snd,
    fun i ↦ ⟨Z i,h i,rfl⟩⟩

theorem transition (seed : Binary src (fun _ ↦ Seed.seed true))
    (g : Binary src (fun i ↦ graphCode (f i)))
    (hc : Binary src (fun i ↦ .integerVector (c i))) :
    ∃ next : ∀ i, (Fin (m i) → ℤ) → Fin (m i) → ℤ,
      Binary (query src m) (fun i ↦ .integerVector (next i.1 i.2)) ∧
      ∀ i x, Next (f i) (c i) x (next i x) := by
  have arg : Binary (query src m) (query src m) := Binary.arg _ _
  obtain ⟨y,code,h⟩ := singleStep (arg.fst.seq (seed.pull Sigma.fst))
    (arg.fst.seq (g.pull Sigma.fst)) (arg.fst.seq (hc.pull Sigma.fst)) arg.snd
  exact ⟨fun i x ↦ y ⟨i,x⟩,code,fun i x ↦ h ⟨i,x⟩⟩

namespace Job

def frame (J : Job) : Value :=
  .pair (.pair (.idx 1) (.rat 1))
    (.pair (.idx J.m) (.pair (graphCode J.reduce.f) (.integerVector J.reduce.c)))

theorem iterate :
    ∃ next : ∀ J : Job, (Fin J.reduce.N → ℤ) → Fin J.reduce.N → ℤ,
      (∀ J : Job, J.Steps (next J)) ∧ BitData frame (fun J : Job ↦ .integerVector (J.result (next J))) := by
  have arg : Binary frame frame := Binary.arg _ _
  have seed : Binary frame (fun _ ↦ Seed.seed true) := arg.fst
  obtain ⟨next,code,h⟩ := transition (f := fun J : Job ↦ J.reduce.f) (c := fun J : Job ↦ J.reduce.c)
    seed arg.snd.snd.fst arg.snd.snd.snd
  have steps (J : Job) : J.Steps (next J) := h J
  have count : Binary frame (fun J ↦ .idx (rounds J.m)) := by
    refine Binary.map seed arg.snd.fst fun D a ↦ ?_
    have b := a.add (Run.one D)
    exact (((Run.const D 8).mul a).add (.one D)).mul
      (((Run.const D 4).mul a).add ((Run.const D 32).mul (power 3 b)))
  have c0 : Binary frame (fun J ↦ .integerVector J.reduce.c) := arg.snd.snd.snd
  have c := Binary.map seed c0 fun _ a ↦ a.len
  have z := loop (next := next) seed c count code fun J t ↦ ((steps J).good t).1
  refine ⟨next,steps,bitData_iff.mpr ?_⟩
  exact Binary.map seed (arg.snd.fst.pair z) fun _ a ↦
    firstCode (n := Job.n) (m := Job.m) a.fst a.snd

end Job

end GroupOptimization.GeneralDeltaIP.Paper.S6.Shore
