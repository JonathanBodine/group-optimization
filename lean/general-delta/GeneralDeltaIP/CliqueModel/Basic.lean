import GeneralDeltaIP.CliqueRead.Results

/-! # Each specified clique vertex has its own identification class -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C : Type} {U W A : Space E} {S P : Set E} {n k b l : ℕ}

theorem orient_pair {a b x y : M} (ne : x ≠ y) (eq : pair a b = pair x y) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  have mem := ScalarChoices.ends ne eq.symm
  rcases mem with ⟨(ha|hb),(hc|hd)⟩
  · exact (ne (ha.trans hc.symm)).elim
  · exact .inl ⟨ha.symm,Eq.symm hd⟩
  · exact .inr ⟨hc.symm,Eq.symm hb⟩
  exact (ne ((show x = b from hb).trans (Eq.symm hd))).elim

theorem representatives {p : M → M} {a b : Edge n → M} {s : Fin n → M}
    (hn : 5 ≤ n) (inj : Injective s)
    (eq : ∀ e, pair (p (a e)) (p (b e)) = pair (s e.val.1) (s e.val.2)) :
    ∃ r : Fin n → M, p ∘ r = s := by
  have all (e : Edge n) : s e.val.1 ∈ Set.range p ∧ s e.val.2 ∈ Set.range p := by
    rcases orient_pair (inj.ne e.property.ne) (eq e) with ⟨u,v⟩|⟨u,v⟩
    · exact ⟨⟨_,u⟩,⟨_,v⟩⟩
    exact ⟨⟨_,v⟩,⟨_,u⟩⟩
  have vertex (i : Fin n) : ∃ r, p r = s i := by
    by_cases h : i.val = 0
    · exact (all ⟨(i,⟨1,by omega⟩),show i.val < 1 by omega⟩).1
    exact (all ⟨(⟨0,by omega⟩,i),show 0 < i.val by omega⟩).2
  choose r good using vertex
  exact ⟨r,funext good⟩

theorem pinModel_of_edges (identify : IdentifyClique) (words : EdgeWords) (pins : PinClasses) :
    PinModel := by
  intro E M C _ _ _ A W P t f n q hn duality cells spec distinct
  obtain ⟨p,cls⟩ := pins A P t f cells
  obtain ⟨w,a,b,val⟩ := words W A P t f n q (by omega) duality cells spec distinct
  have rangeEq := classGraph A W P t f p n q w a b duality cls spec val
  obtain ⟨s,inj,eq⟩ := identify n _ _ hn rangeEq
  obtain ⟨r,rfl⟩ := representatives (p := p) (a := a) (b := b) hn inj eq
  refine ⟨p,r,cls,inj,distinct,?_⟩
  intro e
  obtain ⟨loc,_,read⟩ := val e
  rcases orient_pair (inj.ne e.property.ne) (eq e) with ⟨u,v⟩|⟨u,v⟩
  · exact ⟨_,_,_,loc,read,u,v⟩
  exact ⟨_,b e,a e,loc,read.trans (add_comm ..),v,u⟩

end GroupOptimization.GeneralDeltaIP.Clique
