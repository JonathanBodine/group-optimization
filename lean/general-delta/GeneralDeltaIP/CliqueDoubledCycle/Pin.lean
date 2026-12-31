import GeneralDeltaIP.CliqueDoubledCycle.Basic

/-! # Pinning the three connecting edges between consecutive doubled edges -/

namespace GroupOptimization.GeneralDeltaIP.Clique.Doubling

open Finset Matrix Function Relations Block
open scoped Classical

variable {E : Type} {U : Space E} {m k n : ℕ}

/-- Three sets of pinned labels are read as zero. -/
private theorem pins (x : Bits E) (a b c : Fin m → E) :
    x ∈ center U (Set.range a ∪ Set.range b ∪ Set.range c) ↔
      x ∈ U ∧ ∀ i, x (a i) = 0 ∧ x (b i) = 0 ∧ x (c i) = 0 := by
  rw [center,Submodule.mem_inf,LinearMap.mem_ker]
  refine and_congr_right fun _ ↦ ⟨fun h i ↦ ?_,fun h ↦ ?_⟩
  · exact ⟨congrFun h ⟨_,.inl (.inl ⟨i,rfl⟩)⟩,congrFun h ⟨_,.inl (.inr ⟨i,rfl⟩)⟩,
      congrFun h ⟨_,.inr ⟨i,rfl⟩⟩⟩
  · funext e
    change x e.val = 0
    rcases e with ⟨_,(⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,rfl⟩⟩
    · exact (h i).1
    · exact (h i).2.1
    · exact (h i).2.2

theorem pin (pos : 1 ≤ m) (even : Even m)
    (A B : Fin m ↪ Fin n) (dis : ∀ i j, A i ≠ B j)
    {h : Link n → Bits (Fin k)} (list : GraphList U src dst h)
    (a d b c e : Bits (Fin k)) (ne : a ≠ d)
    (ha : ∀ i, h (.inl (A i,A i)) = a) (hd : ∀ i, h (.inr (A i)) = d)
    (hb : ∀ i, h (.inl (B i,B i)) = b)
    (hc : ∀ i j, h (.inl (A i,B j)) = c)
    (he : ∀ i j, h (.inl (B j,A i)) = e) :
    ∃ P, DoubledCycle (center U P) m := by
  obtain ⟨next,total,realize⟩ := cyclic pos even
  obtain ⟨q,read,write⟩ := list
  let r := fun i ↦ q (.inl (A i,A i))
  let s := fun i ↦ q (.inr (A i))
  let z := fun i ↦ q (.inl (B i,A i))
  let y := fun i ↦ q (.inl (B i,B i))
  let w := fun i ↦ q (.inl (A (next i),B i))
  let P := Set.range z ∪ Set.range y ∪ Set.range w
  let offset (u : Bits (Fin k)) := c ⬝ᵥ u + b ⬝ᵥ u + e ⬝ᵥ u
  have values (x : Bits E) (p : Bits (Node n)) (u : Bits (Fin k))
      (evalAt : ∀ i, x (q i) = p (src i) + p (dst i) + h i ⬝ᵥ u) (i : Fin m) :
      x (r i) = p (A i,false) + p (A i,true) + a ⬝ᵥ u ∧
      x (s i) = p (A i,false) + p (A i,true) + d ⬝ᵥ u ∧
      x (z i) = p (B i,false) + p (A i,true) + e ⬝ᵥ u ∧
      x (y i) = p (B i,false) + p (B i,true) + b ⬝ᵥ u ∧
      x (w i) = p (A (next i),false) + p (B i,true) + c ⬝ᵥ u := by
    simp only [r,s,z,y,w,evalAt,src,dst,Sum.elim_inl,Sum.elim_inr,ha,hd,hb,hc,he,
      and_self]
  refine ⟨P,r,s,?_,?_⟩
  · intro x hx
    obtain ⟨mem,zero⟩ := (pins x z y w).mp hx
    obtain ⟨p,u,evalAt⟩ := read x mem
    have right (i) : p (A i,true) = p (A (next i),false) + offset u := by
      obtain ⟨_,_,ez,ey,ew⟩ := values x p u evalAt i
      have h0 := zero i
      rw [ez,ey,ew] at h0
      exact (by decide : ∀ l r v w b c e : ZMod 2,
        v + r + e = 0 ∧ v + w + b = 0 ∧ l + w + c = 0 → r = l + (c + b + e))
          _ _ _ _ _ _ _ h0
    constructor
    · refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
        (total (fun i ↦ p (A i,false)) (offset u + a ⬝ᵥ u))
      rw [(values x p u evalAt i).1,right]
      simp only [add_assoc]
    refine ⟨a ⬝ᵥ u + d ⬝ᵥ u,fun i ↦ ?_⟩
    obtain ⟨hr,hs,_⟩ := values x p u evalAt i
    rw [hr,hs]
    exact (by decide : ∀ x a d : ZMod 2, x + d = a + d + (x + a)) _ _ _
  intro v hv t
  obtain ⟨u,bit⟩ := choose_bit ne t
  obtain ⟨f,hf⟩ := realize v hv (offset u + a ⬝ᵥ u)
  obtain ⟨p,pa,pb⟩ := prescribe A B dis
    (fun i j ↦ if j then f (next i) + offset u else f i)
    (fun i j ↦ if j then f (next i) + c ⬝ᵥ u else f (next i) + c ⬝ᵥ u + b ⬝ᵥ u)
  obtain ⟨x,hx,evalAt⟩ := write p u
  refine ⟨x,(pins x z y w).mpr ⟨hx,fun i ↦ ?_⟩,fun i ↦ ?_⟩
  · obtain ⟨_,_,ez,ey,ew⟩ := values x p u evalAt i
    simp only [ez,ey,ew,pa,pb,offset,Bool.false_eq_true,ite_false,ite_true]
    exact (by decide : ∀ f b c e : ZMod 2,
      f+c+b+(f+(c+b+e))+e = 0 ∧ f+c+b+(f+c)+b = 0 ∧ f+(f+c)+c = 0) _ _ _ _
  · obtain ⟨hr,hs,_⟩ := values x p u evalAt i
    simp only [hr,hs,pa,Bool.false_eq_true,ite_false,ite_true,← hf,← bit]
    exact (by decide : ∀ l r b a d : ZMod 2,
      l + (r + b) + a = l+r+(b+a) ∧ l+(r+b)+d = a+d+(l+r+(b+a))) _ _ _ _ _

end GroupOptimization.GeneralDeltaIP.Clique.Doubling
