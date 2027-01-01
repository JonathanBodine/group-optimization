import GeneralDeltaIP.Paper3.KpGainGrow
import GeneralDeltaIP.SignedClosed.Results
import GeneralDeltaIP.SignedParallel.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain

open Binary Relations Clique Signed Function
open scoped Classical


variable {V : Type} {π : V → V} {G : Net V} {S B W : Set V} {x y : V}
    {a : ZMod 2} {p : V → ZMod 2} {d : ℕ}

theorem forget (conn : Signed.Connected G.clean S) : Signed.Connected G S := by
  intro x hx y hy
  obtain ⟨a,T,sub,path⟩ := conn _ hx _ hy
  exact ⟨a,T,sub,path.sub fun _ _ _ h ↦ h.1⟩

theorem preconn (conn : ∀ v, Signed.Connected G.clean (π ⁻¹' {v}))
    (path : Trip (G.image π) 0 x y a S d) : Signed.Connected G (π ⁻¹' S) := by
  induction path with
  | nil x => exact forget (conn x)
  | @step x z y a b S d edge _ tail ih =>
    obtain ⟨_,u,v,hu,hv,e⟩ := edge
    rw [Set.insert_eq,Set.preimage_union]
    exact (forget (conn x)).join ih ⟨u,hu,v,show π v ∈ S by rw [hv]; exact tail.left,e⟩

theorem const_fiber (closed : Closed G W B) (bal : Balanced G B p)
    (conn : Signed.Connected G.clean S) (sub : S ⊆ W) (xs : x ∈ S) (ys : y ∈ S)
    (xb : x ∈ B) (yb : y ∈ B) : p x = p y := by
  obtain ⟨a,T,inside,path⟩ := conn _ xs _ ys
  have orig : Signed.Path G x y a T := path.sub (fun _ _ _ h ↦ h.1)
  have eq := bal.value orig (closed _ xb _ yb _ _ orig (inside.trans sub))
  rw [path.clean_gain] at eq
  exact (by decide : ∀ u v : ZMod 2, 0 = u + v → u = v) _ _ eq

/-- A closed balanced region evaluates a contracted path between any two
representatives in that region. Only the preimage of the path must be safe. -/
theorem image_value (conn : ∀ v, Signed.Connected G.clean (π ⁻¹' {v}))
    (closed : Closed G W B) (bal : Balanced G B p)
    (path : Trip (G.image π) 0 x y a S d) (sub : π ⁻¹' S ⊆ W)
    {s t : V} (hs : π s = x) (ht : π t = y) (sb : s ∈ B) (tb : t ∈ B) :
    a = p s + p t := by
  induction path generalizing s with
  | nil x =>
    rw [const_fiber closed bal (conn x) sub hs ht sb tb,CharTwo.add_self_eq_zero]
  | @step x z y a b S d edge away tail ih =>
    obtain ⟨_,u,v,hu,hv,e⟩ := edge
    have left : π ⁻¹' {x} ⊆ W :=
      (Set.preimage_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))).trans sub
    have right := (Set.preimage_mono (Set.subset_insert x S) (f := π)).trans sub
    have dis : Disjoint (π ⁻¹' {x}) (π ⁻¹' S) :=
      (Set.disjoint_singleton_left.mpr away).preimage π
    obtain ⟨ub,vb⟩ := closed.link (forget (conn x)) (preconn conn tail) dis left right
      ⟨s,hs,sb⟩ ⟨t,show π t ∈ S by rw [ht]; exact tail.right,tb⟩
      hu (show π v ∈ S by rw [hv]; exact tail.left) e
    rw [bal _ ub _ vb _ e,ih right hv ht vb,const_fiber closed bal (conn x) left hu hs ub sb]
    exact (by decide : ∀ i j l : ZMod 2, i + j + (j + l) = i + l) _ _ _

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain
