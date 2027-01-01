import GeneralDeltaIP.AstraRegular.GFree

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

open scoped Classical

variable {Γ V : Type} [AddCommGroup Γ] {G : Net Γ V} {w : Cost Γ V}
  {D A : Set V} {p : V → Γ} {k : ℕ} {a b c : V × Γ}

variable {v : V} {g : Γ} {t : Track G 0}

theorem Matched.unmark (h : Matched D (insert v A) (Function.update p v g) t)
    (out : v ∉ t.S) : Matched D A p t := by
  have x : t.x ≠ v := fun e ↦ out (e ▸ t.trip.left)
  have y : t.y ≠ v := fun e ↦ out (e ▸ t.trip.right)
  exact ⟨⟨h.sub,h.start.resolve_left x,fun i hi ↦ h.only i (.inr hi)⟩,h.finish.resolve_left y,
    by simpa [Function.update_of_ne x,Function.update_of_ne y] using h.diff⟩

theorem Matched.expose (h : Matched D (insert v A) (Function.update p v g) t)
    (out : v ∉ A) (mem : v ∈ t.S) :
    ∃ u : Track G 0, u.S = t.S ∧ ∃ b : Γ, b ≠ g ∧ Loose D A p (v,b) u := by
  rcases h.only v (.inl rfl) mem with rfl|rfl
  · have y := h.finish.resolve_left h.ne.symm
    refine ⟨⟨_,_,_,_,_,t.trip.path.reverse (fun _ _ _ ↦ rfl)⟩,rfl,p t.y + -t.gain,?_,
      h.sub,y,?_,rfl,rfl⟩
    · intro eq
      apply h.diff
      simp [Function.update_of_ne h.ne.symm,← eq]
    · intro i hi hs
      exact (h.only i (.inr hi) hs).resolve_left (fun e ↦ out (e ▸ hi))
  · have x := h.start.resolve_left h.ne
    refine ⟨t,rfl,p t.x + t.gain,?_,h.sub,x,?_,rfl,rfl⟩
    · simpa [Function.update_of_ne h.ne] using h.diff
    · intro i hi hs
      exact (h.only i (.inr hi) hs).resolve_right (fun e ↦ out (e ▸ hi))

theorem mark (max : MaximalPack G D A p k) (out : v ∉ A)
    (P : Pack G 0 D (insert v A) (Function.update p v g) (k+1)) :
    ∃ b : Γ, b ≠ g ∧ Exposed G D A p k (v,b) := by
  have ex : ∃ i, v ∈ (P.path i).S := by
    by_contra! miss
    exact max.false ⟨P.path,fun i ↦ (P.good i).unmark (miss i),P.sep⟩
  obtain ⟨i,hi⟩ := ex
  obtain ⟨u,eq,b,ne,hu⟩ := (P.good i).expose out hi
  have sep (j : Fin k) : Disjoint (P.path i).S (P.path (i.succAbove j)).S :=
    P.sep (Fin.succAbove_ne i j).symm
  let Q : Pack G 0 D A p k := {
    path := fun j ↦ P.path (i.succAbove j)
    good := fun j ↦ (P.good _).unmark (Set.disjoint_left.mp (sep j) hi)
    sep := fun _ _ e ↦ P.sep (fun he ↦ e (Fin.succAbove_right_injective he)) }
  exact ⟨b,ne,Q,u,hu,fun j ↦ by rw [eq]; exact sep j⟩

def Block (G : Net Γ V) (D A : Set V) (p : V → Γ) (H : Set V) :=
  ∀ ⦃x y d S⦄, Path G x y d S → x ∈ A → y ∈ A → S ⊆ D \ H → p x + d = p y

theorem Block.unmark {H : Set V} (h : Block G D (insert v A) (Function.update p v g) H)
    (out : v ∉ A) : Block G D A p H := by
  intro x y d S q hx hy sub
  have ex : x ≠ v := fun e ↦ out (e ▸ hx)
  have ey : y ≠ v := fun e ↦ out (e ▸ hy)
  simpa [Function.update_of_ne ex,Function.update_of_ne ey] using h q (.inr hx) (.inr hy) sub

theorem blocker [Finite V] {k : ℕ} {A : Set V} {p : V → Γ} (max : MaximalPack G D A p k) :
    ∃ H : Set V, H.ncard ≤ 2*k ∧ Block G D A p H := by
  by_cases ex : Nonempty (Pack G 0 D A p k)
  · obtain ⟨P⟩ := ex
    by_cases flex : Flexible G D A p k
    · exact ⟨P.used ∩ A,P.card.le,fun _ _ _ _ path ↦ P.block max flex path⟩
    unfold Flexible at flex
    push Not at flex
    obtain ⟨x,dx,hx,g,bad⟩ := flex
    have lt : (D \ insert x A).ncard < (D \ A).ncard := by
      refine Set.ncard_lt_ncard ?_
      exact ⟨fun y h ↦ ⟨h.1,fun e ↦ h.2 (.inr e)⟩, fun sub ↦
        (sub (show x ∈ D \ A from ⟨dx,hx⟩)).2 (.inl rfl)⟩
    have m : MaximalPack G D (insert x A) (Function.update p x g) k := by
      constructor
      intro Q
      obtain ⟨b,ne,h⟩ := mark max hx Q
      exact bad b ne h
    obtain ⟨H,size,h⟩ := blocker m
    exact ⟨H,size,h.unmark hx⟩
  cases k with
  | zero =>
    exact False.elim (ex ⟨⟨Fin.elim0,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩⟩)
  | succ k =>
    have m : MaximalPack G D A p k := not_nonempty_iff.mp ex
    obtain ⟨H,size,h⟩ := blocker m
    exact ⟨H,by omega,h⟩
termination_by k + (D \ A).ncard

theorem packing : Packing := by
  intro Γ V _ _ G T k
  by_cases ex : Nonempty (Pack G 0 Set.univ T 0 k)
  · obtain ⟨P⟩ := ex
    refine .inl ⟨fun i ↦ (P.path i).S,?_,P.sep⟩
    intro i
    exact ⟨_,(P.good i).start,_,(P.good i).finish,_,by simpa using (P.good i).diff,
      (P.path i).trip.path⟩
  cases k with
  | zero =>
    exact False.elim (ex ⟨⟨Fin.elim0,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩⟩)
  | succ k =>
    have m : MaximalPack G Set.univ T 0 k := not_nonempty_iff.mp ex
    obtain ⟨H,size,h⟩ := blocker m
    refine .inr ⟨H,by omega,?_⟩
    rintro S ⟨x,hx,y,hy,d,ne,q⟩ dis
    exact ne (by simpa using h q hx hy (fun z hz ↦ ⟨Set.mem_univ _,Set.disjoint_left.mp dis hz⟩))

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen
