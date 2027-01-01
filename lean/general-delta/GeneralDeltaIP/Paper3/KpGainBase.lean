import GeneralDeltaIP.Paper3.KpGain
import GeneralDeltaIP.SignedNormalize.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain

open Binary Relations Clique Signed Function
open scoped Classical

variable {M C I J : Type} {k n m : ℕ} {T : C → Set M} {L : Fin n → Set (M ⊕ C)}
  {h : C → M → Word k} {p : M ⊕ C → Word k} {Γ : Space (Fin k)}
  {D : I → Set (M ⊕ C)} {r : I → M ⊕ C} {good : C → (M → Word k) → Prop}


/-- Strengthening of saturation retaining one branch of the original model in
each branch. These inclusions let us return to the original model after deletion. -/
structure Rich (T : C → Set M) (L : Fin n → Set (M ⊕ C)) (Γ : Space (Fin k))
    (h : C → M → Word k) (p : M ⊕ C → Word k) (D : I → Set (M ⊕ C)) : Prop
    extends Model (net T h p 0) D where
  anchor : ∀ i, ∃ j, L j ⊆ D i
  all : ∀ i j, i ≠ j → ∀ γ ∈ Γ, Joins (net T h p γ) (D i) (D j) 0

theorem Rich.reindex (rich : Rich T L Γ h p D) (e : J ↪ I) :
    Rich T L Γ h p (D ∘ e) := by
  refine ⟨⟨fun i ↦ rich.active _,fun _ _ ne ↦ rich.apart (e.injective.ne ne),
    fun _ ↦ rich.tree _,fun _ _ ne ↦ rich.link _ _ (e.injective.ne ne)⟩,
    fun _ ↦ rich.anchor _,fun _ _ ne ↦ rich.all _ _ (e.injective.ne ne)⟩

theorem Rich.saturated (rich : Rich T L Γ h p D) (valid : Valid good h) (e : Fin m ↪ I) :
    Saturated T good Γ m := by
  have R := rich.reindex e
  refine ⟨h,p,_,valid,R.active,R.apart,?_,R.all⟩
  intro i x hx y hy
  obtain ⟨_,_,sub,path⟩ := R.tree i x hx y hy
  exact ⟨_,_,sub,path.sub fun _ _ _ h ↦ h.1⟩

theorem Rich.twins (rich : Rich T L Γ h p D) (e : J × Bool ↪ I) :
    ∃ (B : J → Set (M ⊕ C)), ∃ r, Rich T L Γ h p B ∧ Rooted (net T h p 0) B r := by
  have R := rich.reindex e
  obtain ⟨r,root⟩ := twinBranches _ _ R.toModel
  refine ⟨_,r,⟨root.toModel,?_,?_⟩,root⟩
  · intro i
    obtain ⟨j,s⟩ := R.anchor (i,false)
    exact ⟨j,s.trans Set.subset_union_left⟩
  intro i j ne γ hγ
  obtain ⟨x,hx,y,hy,edge⟩ := R.all (i,false) (j,false) (by simp [ne]) γ hγ
  exact ⟨x,.inl hx,y,.inl hy,edge⟩

def fixed (T : C → Set M) (w : C → Bits M) : Net (M ⊕ C) :=
  arms T (fun i x a ↦ a = w i x)

theorem fixed_parallel (T : C → Set M) (w : C → Bits M) :
    Parallel (stars T) (fixed T w) := by
  rintro (x|i) (y|j) <;> simp [stars,fixed,arms]

theorem common_sub (T : C → Set M) (h : C → M → Word k) (q : Fin k → Bits (M ⊕ C)) :
    (Normalizing.common (stars T) (fun β ↦ fixed T fun i x ↦ h i x β) q).Sub
      (net T h (fun x β ↦ q β x) 0) := by
  have key : ∀ u v a : ZMod 2, u + 0 + v = a → a + u + v = 0 := by decide
  rintro (x|i) (y|j) b ⟨rfl,⟨a,adj⟩,all⟩
  · exact False.elim adj
  · refine ⟨adj.1,rfl,?_⟩
    funext β
    exact key _ _ _ (by rw [show ∀ u v : ZMod 2, u + 0 + v = v + 0 + u by decide]
                        exact (all β).2)
  · refine ⟨adj.1,rfl,?_⟩
    funext β
    exact key _ _ _ (all β).2
  · exact False.elim adj

/-- Apply the simultaneous normalization construction before the last pairing. -/
theorem start (k m : ℕ) : ∃ a : ℕ, ∀ {M C : Type} [Fintype M] [Fintype C]
    {n : ℕ} (T : C → Set M) (L : Fin n → Set (M ⊕ C)) (h : C → M → Word k),
    a ≤ n → Full (stars T) L →
    ∃ p, ∃ D : Fin m → Set (M ⊕ C), Rich T L ⊥ h p D := by
  obtain ⟨a,select⟩ := Normalizing.select (Word k) (Fin m)
  refine ⟨a,?_⟩
  intro M C _ _ n T L h le full
  let e := Fin.castLEEmb le
  let H := fun β ↦ fixed T fun i x ↦ h i x β
  have parallel : ∀ β, Parallel (stars T) (H β) := fun _ ↦ fixed_parallel _ _
  have F : Full (stars T) (L ∘ e) :=
    ⟨fun _ ↦ full.1 _,fun _ _ ne ↦ full.2.1 (e.injective.ne ne),fun _ ↦ full.2.2.1 _,
    fun _ _ ne ↦ full.2.2.2 _ _ (e.injective.ne ne)⟩
  obtain ⟨J,p,sub,conn,zero⟩ := lineUp _ H _ parallel F
  obtain ⟨color,edges⟩ := Normalizing.paint H p parallel F
  obtain ⟨l,r,c,ne,same⟩ := select color
  obtain ⟨q,model⟩ := Normalizing.branches F sub conn zero l r ne c (by
    intro i j
    rw [← same i j]
    exact edges _ _ (ne i j))
  have inc := common_sub T h q
  have link (i j) (ij : i ≠ j) : Joins (net T h (fun x β ↦ q β x) 0)
      ((L ∘ e) (l i) ∪ (L ∘ e) (r i)) ((L ∘ e) (l j) ∪ (L ∘ e) (r j)) 0 := by
    obtain ⟨x,hx,y,hy,edge⟩ := model.link i j ij
    exact ⟨x,hx,y,hy,inc edge⟩
  refine ⟨_,_,⟨model.active,model.apart,?_,link⟩,fun i ↦ ⟨e (l i),Set.subset_union_left⟩,?_⟩
  · intro i x hx y hy
    obtain ⟨_,_,inside,path⟩ := model.tree i x hx y hy
    exact ⟨_,_,inside,path.sub fun _ _ _ h ↦ ⟨inc h.1,h.2⟩⟩
  intro i j ij γ hγ
  rw [show γ = 0 from hγ]
  exact link i j ij

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain
