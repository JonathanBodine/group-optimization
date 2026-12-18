import GroupOptimization.GroupConstrainedIP.Lemmas.Location.Propagation

/-!
# Shortening the ends of a path to cross between two different parts
-/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Location

open GainGraphs DirectedPaths Residual
open scoped Classical

variable {V U : Type}

private theorem firstHit (l : List V) (p : V → Prop) (hit : ∃ x ∈ l, p x) :
    ∃ a x b, l = a ++ x :: b ∧ p x ∧ ∀ y ∈ a, ¬p y := by
  induction l with
  | nil => simp at hit
  | cons x l ih =>
    by_cases h : p x
    · exact ⟨[],x,l,rfl,h,by simp⟩
    obtain ⟨a,y,b,e,hy,ha⟩ := ih (by simpa [h] using hit)
    exact ⟨x::a,y,b,by rw [e,List.cons_append],hy,by simpa using And.intro h ha⟩

private theorem lastHit (l : List V) (p : V → Prop) (hit : ∃ x ∈ l, p x) :
    ∃ a x b, l = a ++ x :: b ∧ p x ∧ ∀ y ∈ b, ¬p y := by
  obtain ⟨a,x,b,he,hx,ha⟩ := firstHit l.reverse p (by simpa using hit)
  refine ⟨b.reverse,x,a.reverse,?_,hx,by simpa using ha⟩
  simpa using congrArg List.reverse he

theorem crop {D : _root_.Digraph V} (P : DirPath D) (f : V → U)
    (h : f P.start ≠ f P.finish) :
    ∃ Q : DirPath D, Q.verts ⊆ P.verts ∧ f Q.start = f P.start ∧ f Q.finish = f P.finish ∧
      ∀ x ∈ Q.verts.tail.dropLast, f x ≠ f P.start ∧ f x ≠ f P.finish := by
  obtain ⟨a,y,b,eq,hy,ha⟩ := firstHit P.verts (fun x ↦ f x = f P.finish)
    ⟨P.finish,List.getLast_mem _,rfl⟩
  have hs : P.start ∈ a := by
    change P.verts.head _ ∈ a
    cases a with
    | nil =>
      exfalso
      apply h
      change f (P.verts.head _) = _
      simpa [eq] using hy
    | cons x a => simp [eq]
  obtain ⟨l,x,m,eq',hx,hm⟩ := lastHit a (fun z ↦ f z = f P.start) ⟨_,hs,rfl⟩
  have sub : (x :: (m ++ [y])) <:+: P.verts := ⟨l,b,by simp [eq,eq']⟩
  let Q : DirPath D := ⟨⟨_,List.cons_ne_nil _ _,P.chain.infix sub⟩,P.nodup.sublist sub.sublist⟩
  refine ⟨Q,sub.sublist.subset,hx,?_,?_⟩
  · have hlast : Q.finish = y := by
      change (x :: (m ++ [y])).getLast _ = _
      simp only [← List.cons_append,List.getLast_concat]
    exact hlast ▸ hy
  · intro z hz
    change z ∈ (m ++ [y]).dropLast at hz
    rw [List.dropLast_concat] at hz
    exact ⟨hm _ hz,ha _ (by rw [eq']; simp [hz])⟩

variable {V E : Type} {D : GainMultidigraph V E Unit}

theorem walkOfPath (P : DirPath D.digraph) :
    ∃ Q : ArcPath D, Q.start = P.start ∧ Q.finish = P.finish ∧ Q.toWalk.verts = P.verts := by
  obtain ⟨Q,hs,ht,hv,_⟩ := liftPath (D := D) (S := Set.univ)
    (fun _ _ h ↦ by obtain ⟨a,ha⟩ := h; exact ⟨a,Set.mem_univ _,ha⟩) P
  exact ⟨Q,hs,ht,hv⟩

theorem shorten (p : ArcPath D) (f : V → U) (hne : f p.start ≠ f p.finish) :
    ∃ q : ArcPath D, q.toWalk.verts ⊆ p.toWalk.verts ∧ f q.start = f p.start ∧
      f q.finish = f p.finish ∧
      ∀ x ∈ q.toWalk.verts.tail.dropLast, f x ≠ f p.start ∧ f x ≠ f p.finish := by
  have he : (projectPath p).finish = p.finish := by
    change p.toWalk.verts.getLast _ = _
    simp [walk_verts_eq]
  obtain ⟨R,sub,hs,ht,hm⟩ := crop (projectPath p) f (by rw [he]; exact hne)
  obtain ⟨Q,ha,hb,hv⟩ := walkOfPath R
  rw [he] at ht hm
  exact ⟨Q,hv.symm ▸ sub,ha.symm ▸ hs,hb.symm ▸ ht,by rw [hv]; exact hm⟩

end GroupOptimization.GroupConstrainedIP.Location
