import GeneralDeltaIP.CliqueArrange.Results
import GeneralDeltaIP.Paper3.KpLocal

/-! # Reserving a routed boundary with a prescribed low-order interior -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

open Signed Routing

/-- Include the prescribed low-order set as an additional type. Its low
order forces it to be enclosed together with the rare spoke types. -/
theorem route_from {K I : Type} [Fintype I] [Fintype K]
    (G : Net V) (C : I → Set V) (R Z₀ : Set V) (tag : K → V → Prop) (d t : ℕ)
    (kinds : Fintype.card K ≤ d) (size : 8*markerBound d+20*d+t+5 ≤ Fintype.card I)
    (full : Full G C) (ordinary : Ordinary G R) (markers : Markers G R tag)
    (incl : Z₀ ⊆ R) (initial : Low G C Z₀ d) (pos : 0 < d) :
    ∃ (A B : Set V) (F : Set K) (q : F → V),
      Cut G A B ∧ A ∩ B ⊆ R ∧ Z₀ ⊆ A ∧
      (∀ v ∉ R, near G v ⊆ A → v ∈ A) ∧
      {i | ¬ Disjoint (C i) A}.ncard ≤ markerBound d ∧
      (∀ k v, tag k v → v ∉ A → k ∈ F) ∧
      (∀ k, tag k.val (q k) ∧ q k ∉ A) ∧ Injective q ∧
      Reserved (outside G A) (A ∩ B) q t := by
  let T₀ : Option K → Set V := fun i ↦ Option.elim i Z₀ (Offered G tag)
  have large : budget (3*d) (3*d) < Fintype.card I := by
    change markerBound d < _
    omega
  obtain ⟨F₀,a,budgetA,low,high⟩ :=
    rare G C T₀ (3*d) full (by rw [Fintype.card_option]; omega) large
  change a ≤ markerBound d at budgetA
  let Z := Routing.marks T₀ F₀ᶜ
  let F := some ⁻¹' F₀
  have first : Z₀ ⊆ Z := by
    have off : none ∉ F₀ := by
      intro h
      obtain ⟨A,B,enc,le⟩ := initial
      exact high _ h ⟨A,B,enc,by omega⟩
    intro v hv
    exact Set.mem_iUnion₂.mpr ⟨none,off,hv⟩
  have sub : Z ⊆ R := by
    intro x hx
    obtain ⟨_|k,_,mem⟩ := Set.mem_iUnion₂.mp hx
    · exact incl mem
    obtain ⟨v,hv,nearby⟩ := Set.mem_iUnion₂.mp mem
    exact (ordinary v (markers k v hv).1).2 nearby
  obtain ⟨S,T,least,small,_⟩ := largest G C Z a full low (by omega)
  obtain ⟨A,B,best,sep,closed⟩ := saturate G C Z R S T full ordinary sub least (by omega)
  have bound := (best.2 S T least.1).trans small
  have frequent (k) (v) (hv : tag k v) (out : v ∉ A) : k ∈ F := by
    by_contra no
    apply out
    apply closed v (markers k v hv).1
    intro x hx
    exact best.1.2.1 (Set.mem_iUnion₂.mpr ⟨some k,no,Set.mem_iUnion₂.mpr ⟨v,hv,hx⟩⟩)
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
      raise G C Z R A B tag k (a+4*d) full best sep markers (by omega) localLow
    exact high (some k) hk ⟨X,Y,enc,by omega⟩
  have enough : 2*a+5*d+1 < Fintype.card (Safe C A) := by omega
  obtain ⟨q,r,_,inj,_,valid,extend⟩ := chooseTags (outside G A) (safe C A) (A ∩ B)
    (fun v ↦ {v}) offers F a d model free bound kinds enough (by simp) outsideHigh
  have touched := (hitBound G C Z A B full best.1).trans (bound.trans budgetA)
  have chosen : ∀ k : F, tag k.val (r k) ∧ r k ∉ A := by
    intro k
    have eq : r k = q k := (valid k).2
    rw [eq]
    exact ⟨(valid k).1.2,(valid k).1.1⟩
  have count : Fintype.card I ≤ markerBound d + Fintype.card (Safe C A) := by
    have eq : {i | ¬ Disjoint (C i) A} = {i | Disjoint (C i) A}ᶜ := rfl
    rw [eq,Set.ncard_compl,Nat.card_eq_fintype_card] at touched
    have n : Fintype.card (Safe C A) = {i | Disjoint (C i) A}.ncard := by
      rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
      rfl
    omega
  have fsize : Fintype.card F ≤ d := (Fintype.card_subtype_le (fun i ↦ i ∈ F)).trans kinds
  have roots : ((A ∩ B) ∪ Set.range r).ncard ≤ markerBound d + d := by
    apply (Set.ncard_union_le _ _).trans
    apply Nat.add_le_add (bound.trans budgetA)
    rw [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card]; exact fsize
  refine ⟨A,B,F,r,best.1.1,sep,first.trans best.1.2.1,closed,touched,frequent,chosen,inj,
    shiftRoots _ _ _ _ inj (Set.disjoint_left.mpr ?_) (routeAll _ _ _ _ model extend ?_)⟩
  · rintro _ hx ⟨k,rfl⟩
    exact (chosen k).2 hx.1
  omega

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
