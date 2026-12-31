import GeneralDeltaChallenges.RouteOffers
import GeneralDeltaIP.RouteRare.Results
import GeneralDeltaIP.RouteTags.Results

/-! # Separating infrequent marks and choosing distinct remaining centers -/

namespace GroupOptimization.GeneralDeltaIP.Routing

open Signed
open scoped Classical

theorem markSeparation_of_raise (sat : Saturate) (up : Raise) : MarkSeparation := by
  intro d
  refine ⟨4*markerBound d + 12*d + 2,?_⟩
  intro V I K _ _ _ G C R tag count size full ordinary markers
  have large : budget (3*d) (3*d) < Fintype.card I := by
    change markerBound d < _
    omega
  obtain ⟨F,a,budgetA,low,high⟩ :=
    rare G C (Offered G tag) (3*d) full (by omega) large
  change a ≤ markerBound d at budgetA
  let Z := marks (Offered G tag) Fᶜ
  have sub : Z ⊆ R := by
    intro x hx
    obtain ⟨k,_,mem⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨v,hv,nearby⟩ := Set.mem_iUnion₂.mp mem
    exact (ordinary v (markers k v hv).1).2 nearby
  obtain ⟨S,T,least,small,_⟩ := largest G C Z a full low (by omega)
  obtain ⟨A,B,best,sep,closed⟩ := sat G C Z R S T full ordinary sub least (by omega)
  have bound := (best.2 S T least.1).trans small
  have frequent (k) (v) (hv : tag k v) (out : v ∉ A) : k ∈ F := by
    by_contra no
    apply out
    apply closed v (markers k v hv).1
    intro x hx
    exact best.1.2.1 (Set.mem_iUnion₂.mpr ⟨k,no,Set.mem_iUnion₂.mpr ⟨v,hv,hx⟩⟩)
  obtain ⟨model,safeCount,free,_⟩ := outsideModel G C Z A B full best
  let offers (k : K) (v : V) := v ∉ A ∧ tag k v
  have outsideHigh (k) (hk : k ∈ F) :
      ¬ Low (outside G A) (safe C A) (⋃ v, ⋃ _ : offers k v, {v}) (a+4*d) := by
    intro localLow
    have eq : (⋃ v, ⋃ _ : offers k v, ({v} : Set V)) = {v | v ∉ A ∧ tag k v} := by
      ext v
      simp [offers]
    rw [eq] at localLow
    obtain ⟨X,Y,enc,num⟩ :=
      up G C Z R A B tag k (a+4*d) full best sep markers (by omega) localLow
    exact high k hk ⟨X,Y,enc,by omega⟩
  have enough : 2*a+5*d+1 < Fintype.card (Safe C A) := by omega
  obtain ⟨q,r,_,inj,_,valid,extend⟩ := chooseTags (outside G A) (safe C A) (A ∩ B)
    (fun v ↦ {v}) offers F a d model free bound count enough (by simp) outsideHigh
  have touched := (hitBound G C Z A B full best.1).trans (bound.trans budgetA)
  refine ⟨A,B,F,r,best.1.1,sep,bound.trans budgetA,touched,frequent,?_,inj,model,extend⟩
  intro k
  have eq : r k = q k := (valid k).2
  rw [eq]
  exact ⟨(valid k).1.2,(valid k).1.1⟩

end GroupOptimization.GeneralDeltaIP.Routing
