import GeneralDeltaIP.AstraSystems.Selection
import GeneralDeltaIP.Paper6.ArityCost

/-! # Lemma 18.1. The permitted catalogue after deleting rows. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Systems

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary DisplayTree Shore Terminals Circuits
open PortSign PortMinor Paper.S6 Gain.Reading
open Stable.Clause


variable {n h t s r q : ℕ} {F : Frame n}
    {M : Matrix (Fin h) (Fin n) ℤ} {P : Matrix (Fin t) (Fin n) ℤ}

namespace Catalogue

variable {B : Finset (Fin n)} {f : Fin s → Fin F.t} {i : Fin n} {u v : Fin s → ℤ}


def literal (F : Frame n) (f : Fin s → Fin F.t) (i : Fin n) (j : Fin s) : Literal (Fin s) :=
  (j,decide (f j ∉ F.neg i))

def entry (F : Frame n) (f : Fin s → Fin F.t) (i : Fin n) : Option (Fin s) → Fin s → ℤ
  | none => 0
  | some j => if f j ∈ F.sites i then unit (literal F f i j) else 0

def End (F : Frame n) (f : Fin s → Fin F.t) (i : Fin n) (u : Fin s → ℤ) :=
  u = 0 ∨ ∃ j, f j ∈ F.sites i ∧ u = unit (literal F f i j)

theorem endpoint (j : Option (Fin s)) : End F f i (entry F f i j) := by
  cases j with
  | none => exact .inl rfl
  | some j =>
    rw [entry]
    split
    · exact .inr ⟨_,by assumption,rfl⟩
    exact .inl rfl

theorem atSite (i : Fin n) (j k : Fin s) :
    unit (literal F f i j) k = if k = j then F.signs i (f j) else 0 := by
  by_cases h : f j ∈ F.neg i <;>
    simp [literal,Gain.Reading.unit,Frame.signs,Stable.Box.act,h]

theorem realize (inj : Injective f) {x : Fin F.t → ℤ} (h : x ∈ F.terminals i) :
    ∃ j, x ∘ f = entry F f i j := by
  rcases h with rfl | ⟨a,ha,rfl⟩
  · exact ⟨none,rfl⟩
  by_cases h : a ∈ Set.range f
  · obtain ⟨j,rfl⟩ := h
    refine ⟨some j,?_⟩
    have mem : f j ∈ F.sites i := ha
    ext k
    simp [entry,mem,atSite,Frame.site,inj.eq_iff]
  refine ⟨none,?_⟩
  ext k
  simp [entry,Frame.site,show f k ≠ a from fun e ↦ h ⟨k,e⟩]

open Paper.S6.Arity.Local.Splice (unit_neg)

theorem simple (a : End F f i u) (b : End F f i v) : Simple (u - v) := by
  rcases a with rfl | ⟨j,_,rfl⟩ <;> rcases b with rfl | ⟨k,_,rfl⟩
  · exact .inl (sub_zero _)
  · exact .inr (.inl ⟨_,by rw [zero_sub,unit_neg]⟩)
  · exact .inr (.inl ⟨_,sub_zero _⟩)
  by_cases e : j = k
  · subst k;exact .inl (sub_self _)
  refine .inr (.inr ⟨literal F f i j,(k,!(literal F f i k).2),e,?_⟩)
  rw [sub_eq_add_neg,unit_neg]
  rfl

def Allows (F : Frame n) (B : Finset (Fin n)) (f : Fin s → Fin F.t) (w : Fin s → ℤ) :=
  ∃ i ∈ B, ∃ u v, End F f i u ∧ End F f i v ∧ w = u - v

theorem build (B : Finset (Fin n)) (f : Fin s → Fin F.t) (inj : Injective f) :
    ∃ (m : ℕ) (L : Matrix (Fin m) (Fin s) ℤ), (∀ j, Allows F B f (L j)) ∧
      ∀ i ∈ B, ∀ x ∈ F.terminals i, ∀ y ∈ F.terminals i, ∃ j, L j = (x-y) ∘ f := by
  let Z := ↥B × Option (Fin s) × Option (Fin s)
  let e := (Fintype.equivFin Z).symm
  let L := Matrix.of fun j ↦ entry F f (e j).1.val (e j).2.1 - entry F f (e j).1.val (e j).2.2
  refine ⟨_,L,fun j ↦ ⟨_,(e j).1.property,_,_,endpoint _,endpoint _,rfl⟩,?_⟩
  intro i hi x hx y hy
  obtain ⟨a,ha⟩ := realize inj hx
  obtain ⟨b,hb⟩ := realize inj hy
  refine ⟨e.symm (⟨i,hi⟩,a,b),?_⟩
  change entry F f (e _).1.val (e _).2.1 - entry F f (e _).1.val (e _).2.2 = x ∘ f - y ∘ f
  simp only [ha,hb,e.apply_symm_apply]

end Catalogue

end GroupOptimization.GeneralDeltaIP.Astra.Systems
