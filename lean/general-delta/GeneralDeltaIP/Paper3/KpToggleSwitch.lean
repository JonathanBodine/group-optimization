import GeneralDeltaIP.Paper3.KpToggleSplit

/-!
# An independent parity choice for one routed branch
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Toggle

open Signed Routing Function
open Module (finrank)
open scoped Classical


variable {V I J : Type} {G : Net V} {C : (I ⊕ J) → Set V} {i : I} {A : Set V}

/-- One of three private spares avoids two prescribed destinations. -/
theorem avoid_two (f : Fin 3 → J) (inj : Injective f) (a b : J) :
    ∃ j, f j ≠ a ∧ f j ≠ b := by
  have d₀₁ := inj.ne (show (0 : Fin 3) ≠ 1 by decide)
  have d₀₂ := inj.ne (show (0 : Fin 3) ≠ 2 by decide)
  have d₁₂ := inj.ne (show (1 : Fin 3) ≠ 2 by decide)
  by_contra! h
  have e₀ := h 0
  have e₁ := h 1
  have e₂ := h 2
  by_cases x : f 0 = a <;> by_cases y : f 1 = a <;> by_cases z : f 2 = a <;> grind

theorem exit_branch (cover : (⋃ j, C j) = Set.univ) (h : touch G A (C (.inl i))ᶜ) :
    ∃ k, k ≠ Sum.inl i ∧ touch G A (C k) := by
  obtain ⟨b,u,hu,v,hv,e⟩ := h
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (cover.symm ▸ Set.mem_univ v : v ∈ ⋃ j, C j)
  exact ⟨k,fun eq ↦ hv (eq ▸ hk),b,u,hu,v,hk,e⟩

theorem outside (h : Full G C) (j : J) : (C (.inl i))ᶜ.Nonempty := by
  obtain ⟨x,hx⟩ := h.1 (.inr j)
  exact ⟨x,fun k ↦ Set.disjoint_left.mp (h.2.1 (Sum.inr_ne_inl)) hx k⟩

variable [Fintype V] {w : V → ZMod 2}

/-- The branch at i is given either wholly to its private home, or divided
between this home and a different neighboring branch. -/
structure Switch (G : Net V) (C : (I ⊕ J) → Set V) (i : I) (w : V → ZMod 2) where
  home : J
  away : I ⊕ J
  source_ne : away ≠ .inl i
  home_ne : away ≠ .inr home
  held : Set V
  moved : Set V
  cover : held ∪ moved = C (.inl i)
  apart : Disjoint held moved
  stays : Connected G (C (.inr home) ∪ held)
  travels : Connected G moved
  meets : touch G moved (C away)
  odd : weight w moved ≠ 0

theorem make (c : Connected G Set.univ) (cut : ∀ v, Connected G {v}ᶜ)
    (full : Full G C) (cover : (⋃ j, C j) = Set.univ) {z : V}
    (hz : z ∈ C (.inl i)) (mark : w z ≠ 0) (f : Fin 3 → J) (inj : Injective f) :
    ∃ s : Switch G C i w, s.home ∈ Set.range f := by
  by_cases ev : weight w (C (.inl i)) = 0
  · obtain ⟨X,Y,xy,d,cx,cy,tx,ty,ox,oy⟩ := split_even c cut (full.2.2.1 _)
      (outside full (f 0)) hz mark ev
    obtain ⟨a,ai,ta⟩ := exit_branch cover tx
    obtain ⟨b,bi,tb⟩ := exit_branch cover ty
    obtain ⟨j,ja,jb⟩ := avoid_two (fun j ↦ Sum.inr (f j)) (Sum.inr_injective.comp inj) a b
    have e : touch G (C (.inr (f j))) (X ∪ Y) := by
      rw [xy]
      exact full.2.2.2 _ _ Sum.inr_ne_inl
    obtain ⟨k,u,hu,v,hv,e⟩ := e
    rcases hv with hx|hy
    · exact ⟨⟨f j,b,bi,jb.symm,X,Y,xy,d,
        (full.2.2.1 _).join cx (show Joins G _ X k from ⟨u,hu,v,hx,e⟩),cy,tb,oy⟩,j,rfl⟩
    exact ⟨⟨f j,a,ai,ja.symm,Y,X,(Set.union_comm _ _).trans xy,d.symm,
      (full.2.2.1 _).join cy (show Joins G _ Y k from ⟨u,hu,v,hy,e⟩),cx,ta,ox⟩,j,rfl⟩
  exact ⟨⟨f 0,.inr (f 1),Sum.inr_ne_inl,
    fun eq ↦ (inj.ne (show (1 : Fin 3) ≠ 0 by decide)) (Sum.inr.inj eq),∅,C (.inl i),
    Set.empty_union _,disjoint_bot_left,by simpa using full.2.2.1 (.inr (f 0)),
    full.2.2.1 _,full.2.2.2 _ _ Sum.inl_ne_inr,ev⟩,0,rfl⟩

variable {W : I → V → ZMod 2}

/-- Private homes may be fixed before selecting the active switches. -/
theorem all_switches (c : Connected G Set.univ) (cut : ∀ v, Connected G {v}ᶜ)
    (full : Full G C) (cover : (⋃ j, C j) = Set.univ) (marks : ∀ i, ∃ z ∈ C (.inl i), W i z ≠ 0)
    (f : I × Fin 3 → J) (inj : Injective f) :
    ∃ s : ∀ i, Switch G C i (W i), Injective fun i ↦ (s i).home := by
  have one (i) : ∃ s : Switch G C i (W i), s.home ∈ Set.range (fun j ↦ f (i,j)) := by
    obtain ⟨z,hz,mark⟩ := marks i
    exact make c cut full cover hz mark _ (fun _ _ eq ↦ (Prod.mk.inj (inj eq)).2)
  choose s h using one
  refine ⟨s,?_⟩
  intro i j eq
  obtain ⟨a,ha⟩ := h i
  obtain ⟨b,hb⟩ := h j
  exact (Prod.mk.inj (inj (ha.trans (eq.trans hb.symm)))).1

end Kp.Toggle

end GroupOptimization.GeneralDeltaIP.Paper.S3
