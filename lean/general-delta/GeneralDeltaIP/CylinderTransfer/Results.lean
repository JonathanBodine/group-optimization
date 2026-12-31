import GeneralDeltaChallenges.CylinderGraph
import GeneralDeltaIP.ReadoutMinor.Results

/-! # Transferring the exterior test through a graph model -/

namespace GroupOptimization.GeneralDeltaIP.Cylinder

open Relations LinkedTest WallGraph
open scoped Classical

variable {I J V H : Type} {a b : I → V} {l r : J → H} {S : Set I} {R : H → Set V}

private theorem read_edges (model : Model a b S l r R) :
    ∃ d : J → I, ∀ (x : Bits V) (y : Bits H), (∀ h, ∀ v ∈ R h, x v = y h) →
      Clique.cuts a b x ∘ d = Clique.cuts l r y := by
  have cross (j : J) : ∃ i, (a i ∈ R (l j) ∧ b i ∈ R (r j)) ∨
      (a i ∈ R (r j) ∧ b i ∈ R (l j)) := by
    obtain ⟨u,hu,v,hv,i,_,h⟩ := model.crosses j
    refine ⟨i, ?_⟩
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl ⟨hu,hv⟩
    · exact .inr ⟨hv,hu⟩
  choose d hd using cross
  refine ⟨d, fun x y flat ↦ ?_⟩
  funext j
  change x (a (d j)) + x (b (d j)) = y (l j) + y (r j)
  rcases hd j with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [flat _ _ ha,flat _ _ hb]
  · rw [flat _ _ ha,flat _ _ hb,add_comm]

private theorem descend (model : Model a b S l r R) (x : Bits V)
    (pin : ∀ i h, a i ∈ R h → b i ∈ R h → Clique.cuts a b x i = 0) :
    ∃ y : Bits H, ∀ h, ∀ v ∈ R h, x v = y h := by
  choose c hc using model.live
  refine ⟨x ∘ c, fun h v hv ↦ model.tied h x ?_ v hv (c h) (hc h)⟩
  rintro u hu w hw ⟨i,_,hit⟩
  have eq : ∀ t s : ZMod 2, t + s = 0 → t = s := by decide
  rcases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact eq _ _ (pin i h hu hw)
  · exact (eq _ _ (pin i h hw hu)).symm

private theorem extend (model : Model a b S l r R) (y : Bits H) :
    ∃ x : Bits V, ∀ h, ∀ v ∈ R h, x v = y h := by
  refine ⟨fun v ↦ if h : ∃ t, v ∈ R t then y h.choose else 0, ?_⟩
  intro h v hv
  have mem : ∃ t, v ∈ R t := ⟨h,hv⟩
  simp only [dite_eq_left mem]
  exact congrArg y (model.apart _ _ v mem.choose_spec hv)

theorem transfer : Transfer := by
  intro E I M J V H _ _ _ T a b S l r R u v k model own lim
  obtain ⟨d,read⟩ := read_edges model
  let A : Set (E ⊕ I) := {z | ∃ i h, z = .inr i ∧ a i ∈ R h ∧ b i ∈ R h}
  have attach (x : Bits V) (y : Bits H) (flat : ∀ h, ∀ w ∈ R h, x w = y h) :
      x ∘ u = y ∘ v := funext fun i ↦ flat _ _ (own i)
  apply Readout.inheritFlags _ _ _ k lim
  refine ⟨A, Sum.map id d, ?_, ?_⟩
  · rintro ⟨⟨z,x⟩,ok⟩ zero
    obtain ⟨y,flat⟩ := descend model x (fun i h ha hb ↦ zero _ ⟨i,h,rfl,ha,hb⟩)
    change Sum.elim z (x ∘ u) ∈ T at ok
    rw [attach x y flat] at ok
    refine ⟨⟨(z,y),ok⟩, ?_⟩
    funext e
    cases e with
    | inl => rfl
    | inr j => exact congrFun (read x y flat) j
  · rintro ⟨⟨z,y⟩,ok⟩
    obtain ⟨x,flat⟩ := extend model y
    change Sum.elim z (y ∘ v) ∈ T at ok
    rw [← attach x y flat] at ok
    refine ⟨⟨(z,x),ok⟩, ?_, ?_⟩
    · rintro _ ⟨i,h,rfl,ha,hb⟩
      change x (a i) + x (b i) = 0
      rw [flat _ _ ha,flat _ _ hb,CharTwo.add_self_eq_zero]
    · funext e
      cases e with
      | inl => rfl
      | inr j => exact congrFun (read x y flat) j

end GroupOptimization.GeneralDeltaIP.Cylinder
