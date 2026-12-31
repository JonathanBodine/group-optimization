import GeneralDeltaIP.FlowPiece.Routes

/-! # Extending tags on missing mates by a common sum -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Atlas

open Finset GainGraphs GroupSFM GroupSFM.Machine ResiduePatterns
open scoped Classical

variable {G : Type} [AddCommGroup G] {n r g P M B : ℕ}
  {J : Instance G} {E : Type} {R : J.Roots E} {A : Atlas J.n G}
  {b : ℚ} {H : AddSubgroup G}
  {o x y z : State (Fin J.n)} {X Y : Finset (State (Fin J.n))}

def Paired (D : Finset (State (Fin n))) := ∃ v, (v,true) ∈ D ∧ (v,false) ∈ D

def SumTag (A : Atlas n G) (o : State (Fin n)) (D : Finset (State (Fin n))) (σ : G) :=
  Paired D → ∃ v, (v,true) ∈ D ∧ (v,false) ∈ D ∧
    A.tag o (v,true) + A.tag o (v,false) = σ

def potential (A : Atlas n G) (o : State (Fin n)) (D : Finset (State (Fin n))) (σ : G)
    (v : Fin n) :=
  if (v,true) ∈ D then A.tag o (v,true) else σ - A.tag o (v,false)

def signed (π : Fin n → G) (σ : G) (x : State (Fin n)) :=
  if x.2 then π x.1 else σ - π x.1

theorem signed_mate (π : Fin n → G) (σ : G) (x : State (Fin n)) :
    signed π σ (mate x) = σ - signed π σ x := by
  rcases x with ⟨v,_|_⟩ <;> simp [signed,mate]

theorem eval_dart (π : Fin n → G) (σ : G) (d : Dart (Fin n)) :
    correction π σ d.val = signed π σ d.head - signed π σ d.tail := by
  have sum (x : State (Fin n)) : ∑ v, atom x v = sgn x.2 := by
    rw [sum_eq_single x.1] <;> simp [atom]
    intro i h
    simp [h]
  have dot (x : State (Fin n)) : ∑ v, atom x v • π v = sgn x.2 • π x.1 := by
    simp [atom,ite_smul]
  simp only [correction,Dart.val,Pi.sub_apply,sub_smul,sum_sub_distrib,dot,sum]
  cases a : d.head.2 <;> cases c : d.tail.2 <;>
    norm_num [signed,sgn,a,c] <;> abel

omit [AddCommGroup G] in
theorem Fresh.either (fresh : A.Fresh X Y x.1) : x ∈ X \ Y ∨ mate x ∈ X \ Y := by
  obtain ⟨v,_|_⟩ := x
  all_goals
    obtain ⟨pos,neg,_⟩ := fresh
    by_cases hy : (v,true) ∈ Y
    · have hn : (v,false) ∉ Y := by
        intro hf
        exact neg (by rintro (_|_); exact hf; exact hy)
      first | exact Or.inl (mem_sdiff.mpr ⟨pos _,hn⟩) | exact Or.inr (mem_sdiff.mpr ⟨pos _,hn⟩)
    first | exact Or.inl (mem_sdiff.mpr ⟨pos _,hy⟩) | exact Or.inr (mem_sdiff.mpr ⟨pos _,hy⟩)

variable {σ : G} {D : Finset (State (Fin J.n))}

theorem round_mate (good : A.Good R H b P M B) (near : D ⊆ A.close o)
    (hs : A.SumTag o D σ) (pair : Paired D) : A.Round R H b o (mate o) σ (2/16) := by
  obtain ⟨v,p,q,rfl⟩ := hs pair
  have rev : A.Round R H b (v,true) (mate o) (A.tag o (v,false)) (1/16) :=
    (round_tag good (near q)).flip
  exact ((round_tag good (near p)).add rev).weaken (by norm_num)

theorem round_signed (good : A.Good R H b P M B) (near : D ⊆ A.close o)
    (hs : A.SumTag o D σ) (ex : x ∈ D ∨ mate x ∈ D)
    (ok : x ∈ D ∨ Paired D) :
    A.Round R H b o x (signed (A.potential o D σ) σ x) (3/16) := by
  obtain ⟨v,a⟩ := x
  have via {u} (hu : mate u ∈ D) (pair : Paired D) :
      A.Round R H b o u (σ - A.tag o (mate u)) (3/16) := by
    have t := (round_tag good (near hu)).flip.symm
    have eq : mate (mate u) = u := by simp [mate]
    rw [eq] at t
    rw [sub_eq_add_neg]
    exact ((round_mate good near hs pair).add t).weaken (by norm_num)
  by_cases p : (v,true) ∈ D
  · cases a
    · simp [signed,potential,p]
      apply via (u := (v,false)) p
      exact ok.elim (fun h ↦ ⟨v,p,h⟩) id
    simp [signed,potential,p]
    exact (round_tag good (near p)).weaken (by norm_num)
  have q : (v,false) ∈ D := by
    cases a <;> simpa [mate,p] using ex
  cases a
  · simp [signed,potential,p]
    exact (round_tag good (near q)).weaken (by norm_num)
  simp [signed,potential,p]
  exact via (u := (v,true)) q (ok.resolve_left p)

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Atlas
