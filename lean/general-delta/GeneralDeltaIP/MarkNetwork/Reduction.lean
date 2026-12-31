import GeneralDeltaChallenges.MarkNetwork
import GeneralDeltaIP.MarkBond.Results
import GeneralDeltaIP.MarkCycle.Results
import GeneralDeltaIP.MarkClassify.Results
import GeneralDeltaIP.MarkMinimal.Results
import GeneralDeltaIP.MarkRigid.Results
import GeneralDeltaIP.MarkSimple.Results

/-! # Reducing retained triangles to a network

Pass to a smallest tagged minor, classify its regular space and realize
every marked triple in that same graph. A panel found there lifts to
the original space without a change of comparison.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark.GraphReduction

open Finset Binary Function
open scoped Classical

variable {ι C V : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {e : C → Fin 3 → ι}

theorem side_card (e : C → Fin 3 → ι) (L : Finset C) (S : Set ι) :
    (side (fun c : ↥L ↦ e c.val) univ S).card = (side e L S).card := by
  let f : ↥L → C := Subtype.val
  have eq : (side (fun c : ↥L ↦ e c.val) univ S).image f = side e L S := by
    ext c
    simp only [mem_image,side,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨d,hd,rfl⟩
      exact ⟨d.property,hd⟩
    rintro ⟨hc,hv⟩
    exact ⟨⟨c,hc⟩,hv,rfl⟩
  rw [← eq,card_image_of_injective _ (show Injective f from Subtype.val_injective)]

theorem frame {L : Finset C} (many : 6 ≤ L.card) (sep : Separated e L)
    (inj : ∀ c ∈ L, Injective (e c)) (sums : ∀ c ∈ L, SumLaw B (e c))
    (links : Links B e L 0) : Frame B (fun c : ↥L ↦ e c.val) := by
  refine ⟨by rwa [Fintype.card_coe],?_,fun c ↦ inj c c.property,fun c ↦ sums c c.property,?_⟩
  · exact fun c _ d _ ne ↦ sep _ c.property _ d.property (fun h ↦ ne (Subtype.ext h))
  intro S
  rw [side_card,side_card]
  exact links S

theorem restore_labels {L : Finset C} {n : ℕ}
    (ex : Exhibits B (fun c : ↥L ↦ e c.val) univ n) : Exhibits B e L n := by
  obtain ⟨τ,f,H,b,inj,_,distinct,off,eq⟩ := ex
  exact ⟨Subtype.val ∘ τ,f,H,b,Subtype.val_injective.comp inj,
    fun i ↦ (τ i).property,distinct,off,eq⟩

variable [Fintype ι] [Fintype C] [Fintype V]

theorem lower (bound : BoundaryRank) (G : Ends ι V) (cog : Bool)
    (h : Frame (model G cog) e) (S : Set ι) :
    2 * min (side e univ S).card (side e univ Sᶜ).card ≤ width G S - 1 := by
  have le := h.links S
  cases cog <;> simp [model] at le <;> exact le.trans (bound G S)

theorem network (bound : BoundaryRank) (reg : Regular B) (small : Smallest B e) :
    ∃ (v : ℕ) (G : Ends ι (Fin v)) (cog : Bool) (a : C → Fin 3 → Fin v),
      B = model G cog ∧ Network G cog e a := by
  have conn := rigid B e small
  have frame := small.toFrame
  have large : 11 ≤ Fintype.card ι := (by decide : 11 ≤ 18).trans frame.size
  have tri := (tripleTest B e frame).1
  obtain ⟨v,G,hg|hc⟩ := classify B reg conn large
  · subst B
    choose a form using fun c ↦ cycle G (e c) (tri c)
    exact ⟨v,G,false,a,rfl,frame,form,lower bound G false frame⟩
  have eq : B = dual (tension G) := by rw [← hc,dual_dual]
  subst B
  have dual_conn : InternalFour (tension G) := by
    refine ⟨conn.1,fun S ↦ ?_⟩
    simpa only [cutOrder_dual] using conn.2 S
  choose u a form using fun c ↦ star G (e c) dual_conn large (tri c)
  exact ⟨v,G,true,a,rfl,frame,fun c ↦ ⟨u c,form c⟩,lower bound G true frame⟩

theorem via_graphs (bound : BoundaryRank) : ViaGraphs := by
  intro step n hn
  obtain ⟨l,run⟩ := step n hn
  refine ⟨max 6 l,?_⟩
  intro ι C _ R e L reg size sep inj sums links
  have h := frame (by omega : 6 ≤ L.card) sep inj sums links
  obtain ⟨κ,inst,U,r,regular,tag,small⟩ := minimize R _ reg h
  obtain ⟨v,G,cog,a,eq,net⟩ := network bound regular small
  have enough : l ≤ Fintype.card ↥L := by rw [Fintype.card_coe]; omega
  have ex := run G cog r a enough net
  rw [← eq] at ex
  refine ⟨R,by simp,restore_labels ?_⟩
  exact transport R _ U r univ n tag ex

end GroupOptimization.GeneralDeltaIP.Mark.GraphReduction
