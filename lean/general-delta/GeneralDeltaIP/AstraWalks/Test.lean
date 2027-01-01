import GeneralDeltaIP.AstraWalks.Dijkstra

/-! # Charging or extracting a short cycle from settled paths -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.MW

open GainGraphs Finset
open scoped Classical

variable {n e : ℕ} {G : Type} [AddCommGroup G]
  {D : GainMultidigraph (Fin n) (Fin e) G} {d : Fin e → ℚ}

private theorem project {u v : Fin n × G} {l : List (Fin e × G)} (h : Follows (cover D) u l v) :
    Follows D u.1 (l.map Prod.fst) v.1 ∧
      v.2 = u.2 + ((l.map Prod.fst).map D.gain).sum := by
  induction l generalizing u with
  | nil => obtain rfl : u = v := h; exact ⟨rfl,by simp⟩
  | cons i l ih =>
    obtain ⟨rfl,h⟩ := h
    obtain ⟨p,g⟩ := ih h
    exact ⟨⟨rfl,p⟩,by simpa [cover,add_assoc] using g⟩

private theorem ascend {u v : Fin n} {l : List (Fin e)} (h : Follows D u l v) (g : G) :
    ∃ p, Follows (cover D) (u,g) p (v,g+(l.map D.gain).sum) ∧ p.map Prod.fst = l := by
  induction l generalizing u g with
  | nil =>
    obtain rfl : u = v := h
    exact ⟨[],by simp [Follows],rfl⟩
  | cons i l ih =>
    obtain ⟨rfl,h⟩ := h
    obtain ⟨p,hp,eq⟩ := ih h (g + D.gain i)
    exact ⟨(i,g)::p,⟨rfl,by simpa [cover,add_assoc] using hp⟩,by simp [eq]⟩

theorem runTest [Fintype G] (D : GainMultidigraph (Fin n) (Fin e) G) (hd : 0 ≤ d) :
    (Test D d none ∧
      ∀ W : Walk D, W.finish = W.start → W.gain ∉ (⊥ : AddSubgroup G) → 1 ≤ (W.arcs.map d).sum) ∨
      ∃ C : SimpleCycle D, Test D d (some C) := by
  let w (i : Fin e × G) := d i.1
  have nw : 0 ≤ w := fun _ ↦ hd _
  choose S p ok using fun r ↦ search (cover D) w (r,0)
  by_cases good : ∀ r g, g ≠ 0 → (r,g) ∈ S r → 1 ≤ ((p r (r,g)).map w).sum
  · refine .inl ⟨⟨S,p,ok,good⟩,fun W closed nz ↦ ?_⟩
    obtain ⟨l,hl,eq⟩ := ascend W.follows 0
    rw [closed,zero_add] at hl
    obtain ⟨mem,b⟩ := ((ok _).correct nw).2 _ _ hl
    have bound := (good _ _ (by simpa [Walk.gain] using nz) mem).trans b
    rw [← eq,List.map_map]
    exact bound
  push Not at good
  obtain ⟨r,g,nz,mem,lt⟩ := good
  obtain ⟨walk,gain⟩ := project (((ok _).correct nw).1 _ mem)
  have outside : RationalWalks.Outside D ⊥ ((p r (r,g)).map Prod.fst) := by
    refine ⟨⟨r,walk⟩,?_⟩
    have eq : g = (((p r (r,g)).map Prod.fst).map D.gain).sum := by simpa using gain
    rw [AddSubgroup.mem_bot,← eq]
    exact nz
  obtain ⟨C,_,ne,sub⟩ := RationalWalks.extract_correct outside
  exact .inr ⟨C,S,p,ok,r,g,nz,mem,lt,by simpa using ne,sub⟩

theorem testCost {C : SimpleCycle D} (hd : 0 ≤ d) (t : Test D d (some C)) :
    C.gain ≠ 0 ∧ (C.arcs.map d).sum < 1 := by
  obtain ⟨_,_,_,_,_,_,_,lt,nz,sub⟩ := t
  have mono {a b : List (Fin e)} (s : a.Sublist b) : (a.map d).sum ≤ (b.map d).sum := by
    induction s with
    | slnil => exact le_rfl
    | cons j _ ih => simpa using ih.trans (le_add_of_nonneg_left (show 0 ≤ d j from hd j))
    | cons_cons _ _ ih => simpa using ih
  refine ⟨nz,(mono sub).trans_lt ?_⟩
  rw [List.map_map]
  exact lt

end GroupOptimization.GeneralDeltaIP.AstraWalks.MW
