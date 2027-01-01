import GeneralDeltaIP.Paper3.KpGainClosure

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain

open Binary Relations Clique Signed Function
open scoped Classical

variable {M C I J : Type} {k n m : ℕ} {T : C → Set M} {L : Fin n → Set (M ⊕ C)}
  {h : C → M → Word k} {p : M ⊕ C → Word k} {Γ : Space (Fin k)}
  {D : I → Set (M ⊕ C)} {r : I → M ⊕ C} {good : C → (M → Word k) → Prop}


variable {g : C → M → Word k} {φ : Coord k} {W U : Set (M ⊕ C)}

theorem local_net {x y : M ⊕ C} {b : ZMod 2} {δ : Word k}
    (eq : ∀ i, Sum.inr i ∈ W → h i = g i) (hx : x ∈ W) (hy : y ∈ W)
    (edge : (net T h p δ).adj x y b) : (net T g p δ).adj x y b := by
  cases x <;> cases y
  · exact False.elim edge
  · exact ⟨edge.1,edge.2.1,by rw [← eq _ hy]; exact edge.2.2⟩
  · exact ⟨edge.1,edge.2.1,by rw [← eq _ hx]; exact edge.2.2⟩
  · exact False.elim edge

theorem local_can (eq : ∀ i, Sum.inr i ∈ W → h i = g i)
    (can : Can T W U (scalar T h p φ)) : Can T W U (scalar T g p φ) := by
  obtain ⟨B,ub,bw,cl,q,bal⟩ := can
  refine ⟨B,ub,bw,cl,q,?_⟩
  rintro (x|i) hx (y|j) hy a e
  · exact False.elim e
  · refine bal _ hx _ hy _ ⟨e.1,?_⟩
    simp only [eq _ (bw hy)]
    exact e.2
  · refine bal _ hx _ hy _ ⟨e.1,?_⟩
    simp only [eq _ (bw hx)]
    exact e.2
  · exact False.elim e

theorem local_rich (rich : Rich T L Γ h p D) (root : Rooted (net T h p 0) D r)
    (e : J ↪ I) (eq : ∀ i j, Sum.inr i ∈ D (e j) → h i = g i) :
    Rich T L Γ g p (D ∘ e) ∧ Rooted (net T g p 0) (D ∘ e) (r ∘ e) := by
  have R := rich.reindex e
  have same : ∀ i, Sum.inr i ∈ ⋃ j, D (e j) → h i = g i := by
    intro i hi
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hi
    exact eq _ _ hj
  have sub (i) : D (e i) ⊆ ⋃ j, D (e j) := Set.subset_iUnion (fun j ↦ D (e j)) i
  have all (i j) (ne : i ≠ j) (δ) (mem : δ ∈ Γ) :
      Joins (net T g p δ) (D (e i)) (D (e j)) 0 := by
    obtain ⟨x,hx,y,hy,edge⟩ := R.all i j ne _ mem
    exact ⟨x,hx,y,hy,local_net same (sub i hx) (sub j hy) edge⟩
  have model : Model (net T g p 0) (D ∘ e) := by
    refine ⟨R.active,R.apart,?_,fun i j ne ↦ all i j ne _ Γ.zero_mem⟩
    intro i x hx y hy
    obtain ⟨a,S,isub,path⟩ := R.tree i x hx y hy
    exact ⟨a,S,isub,path.transfer fun _ hu _ hv _ edge ↦
      ⟨local_net same (sub i (isub hu)) (sub i (isub hv)) edge.1,edge.2⟩⟩
  refine ⟨⟨model,R.anchor,all⟩,model,fun i ↦ root.root _,?_⟩
  intro i j l ij il jl
  obtain ⟨x,y,S,path,ss,hit,⟨u,hu,first⟩,v,hv,last⟩ := root.cross _ _ _
    (e.injective.ne ij) (e.injective.ne il) (e.injective.ne jl)
  refine ⟨x,y,S,path.transfer ?_,ss,hit,
    ⟨u,hu,local_net same (sub j hu) (sub i (ss path.left)) first⟩,
    v,hv,local_net same (sub i (ss path.right)) (sub l hv) last⟩
  exact fun _ hu _ hv _ edge ↦ local_net same (sub i (ss hu)) (sub i (ss hv)) edge

theorem star_sub {δ : Word k} : (net T h p δ).Sub (stars T) := by
  rintro (x|i) (y|j) b e <;> first | exact False.elim e | exact ⟨e.1,trivial⟩

theorem shift_sub {V : Type} {A B : Net V} {q : Bits V} (sub : A.Sub B) :
    (A.shift q).Sub (B.shift q) := fun _ _ _ e ↦ sub e

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain
