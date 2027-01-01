import GeneralDeltaIP.AstraSystems.Links
import GeneralDeltaIP.AstraSystems.Scan
import GeneralDeltaIP.AstraApprox.Budget

/-! # Lemma 3.3. Two independent systems with the same combined packing budget. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Systems

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary DisplayTree Shore Terminals Circuits
open Approx


variable {n : ℕ}

namespace Bundle

variable {S T : Bundle n} {P Q : Factor n} {out : Fin n → Value}


theorem restrict {R : Rational n} (g : Good out S)
    (membership : ∀ x : Fin n → ℚ, x ∈ R ↔ ∀ P ∈ S, x ∘ P.labels ∈ polar P.p P.F.space)
    (b : Bool) (x : Fin n → ℚ) :
    restrictCoords ℚ (↑(S.side b).support) x ∈ project R (↑(S.side b).support) ↔
      (S.side b).reads x b := by
  let T := (↑(S.side b).support : Set (Fin n))
  rw [read_iff]
  constructor
  · rintro ⟨z,hz,eq⟩ P hP
    have e : z ∘ P.labels = x ∘ P.labels :=
      funext fun j ↦ congrFun eq ⟨_,subset hP (in_carrier.mpr ⟨j,rfl⟩)⟩
    obtain ⟨m,rfl⟩ := mem_filter.mp hP
    rw [← e]
    exact (membership _).mp hz P m
  intro h
  refine ⟨T.indicator x, (membership _).mpr ?_, funext fun i ↦ Set.indicator_of_mem i.2 _⟩
  intro P m
  by_cases he : P.p = b
  · have a : P ∈ S.side b := mem_filter.mpr ⟨m,he⟩
    have e : T.indicator x ∘ P.labels = x ∘ P.labels := funext fun j ↦
      Set.indicator_of_mem (show P.labels j ∈ T from subset a (in_carrier.mpr ⟨_,rfl⟩)) _
    rw [he,e]
    exact h _ a
  have e : T.indicator x ∘ P.labels = 0 := funext fun j ↦
    Set.indicator_of_notMem (show P.labels j ∉ T from fun hj ↦
      disjoint_left.mp (g.outside m he) (in_carrier.mpr ⟨j,rfl⟩) hj) _
  rw [e]
  exact zero_mem _

end Bundle

open GroupOptimization.GeneralDeltaIP.Astra.Systems.Bundle

theorem interface : Interface := by
  intro n q K R out f b
  obtain ⟨S,g,s,w,h⟩ := gather f strictMono_id
  have m : ∀ x, x ∈ R ↔ ∀ P ∈ S, x ∘ P.labels ∈ polar P.p P.F.space := h
  have all : S.support = univ := by simpa using s
  refine ⟨S,g.legal,fun v d u ↦ (g.packing v d u).trans (w.trans b),?_,?_,?_,?_⟩
  · apply eq_univ_of_forall
    intro i
    obtain ⟨P,hP,v⟩ := in_support.mp (show i ∈ S.support by simp [all])
    have z := subset (P := P) (S := S.side P.p) (mem_filter.mpr ⟨hP,rfl⟩) v
    cases a : P.p <;> rw [a] at z
    · exact mem_union_left _ z
    exact mem_union_right _ z
  · refine disjoint_left.mpr fun i a c ↦ ?_
    obtain ⟨P,hP,v⟩ := in_support.mp a
    obtain ⟨p,eq⟩ := mem_filter.mp hP
    exact disjoint_left.mp (g.outside (b := true) p (by simp [eq])) v c
  · intro x
    rw [m,read_iff,read_iff]
    have sub (r : ∀ P ∈ S, x ∘ P.labels ∈ polar P.p P.F.space) (p : Bool)
        (P) (m : P ∈ S.side p) : x ∘ P.labels ∈ polar p P.F.space := by
      obtain ⟨a,rfl⟩ := mem_filter.mp m
      exact r _ a
    refine ⟨fun r ↦ ⟨sub r false,sub r true⟩,fun r P hp ↦ ?_⟩
    cases e : P.p
    · exact r.1 P (mem_filter.mpr ⟨hp,e⟩)
    exact r.2 P (mem_filter.mpr ⟨hp,e⟩)
  intro p
  have valid := g.select p
  have cap := ((Route.bounds f).1.trans (Nat.pow_le_pow_right (by decide) b))
  have proj := (Cap.rho_le_iff.mp cap).project (↑(S.side p).support)
  exact ⟨⟨valid.labels.1,valid.labels.2,independent _ valid.legal,
    Cap.rho_le_iff.mpr proj,Bundle.restrict g m p⟩,Bundle.unique g p,
    recover g all p,work g all p⟩

end GroupOptimization.GeneralDeltaIP.Astra.Systems
