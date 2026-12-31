import GeneralDeltaIP.MarkZones.Intervals

/-! # Tripod, parallel, and flanked zone plans -/

namespace GroupOptimization.GeneralDeltaIP.Mark

namespace Zoning

variable {n d m : ℕ} {f : Fin (n * 3) → Fin 3 → ℕ}

theorem parallel (h : Positions (n * 3) d m f) (same : Consistent f)
    (first : Apart f 0 1) (last : Apart f 1 2) :
    ∃ Z, Zones f d m n idx Z := by
  have apart {a b : Fin 3} (ab : a < b) : Apart f a b := by
    have all : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 2) := by omega
    rcases all with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact first
    · exact last
    exact fun i j ↦ (first i j).trans (last j j)
  refine ⟨fun i j ↦ band f m j j i,idx_inj,fun _ _ ↦ interval,?_,?_⟩
  · intro i j k l ne
    rcases lt_trichotomy j l with jl | rfl | lj
    · exact separated (apart jl)
    · exact singles h same j (fun eq ↦ ne (Prod.ext eq rfl))
    exact (separated (apart lj)).symm
  exact fun i ↦ Or.inr (Or.inl fun j _ line ↦ contains h le_rfl le_rfl line i j)

theorem flanked (h : Positions (n * 3) d m f) (same : Consistent f)
    (a b c : Fin 3) (ab : a < b) (ac : a ≠ c) (bc : b ≠ c) (line : b.val < d)
    (run : Run f a b) (apart : Apart f b c ∨ Apart f c a) :
    ∃ Z, Zones f d m n idx Z := by
  let U := band f m a b
  let V := band f m c c
  have dis (i k : Fin n) : Disjoint (U i) (V k) := by
    rcases apart with right | left
    · exact separated right
    exact (separated left).symm
  refine ⟨fun i ↦ ![U i,V i,∅],idx_inj,?_,pairwise (fun _ _ ↦ runs run)
    (fun _ _ ↦ singles h same c) dis,?_⟩
  · intro i j
    fin_cases j
    · exact interval
    · exact interval
    exact empty_interval
  intro i
  refine Or.inr (Or.inr ⟨a,b,c,ab,ac,bc,line,run (idx_mono i (by decide : (0 : Fin 3) < 1)),
    run (idx_mono i (by decide : (1 : Fin 3) < 2)),?_,?_⟩)
  · exact fun j ↦ ⟨contains h le_rfl ab.le (by omega) i j,contains h ab.le le_rfl line i j⟩
  exact fun small j ↦ contains h le_rfl le_rfl small i j

theorem tripod (h : Positions (n * 3) d m f) (degree : d = 3) (run : Run f 0 2) :
    ∃ Z, Zones f d m n idx Z := by
  let U := band f m 0 2
  refine ⟨fun i ↦ ![U i,∅,∅],idx_inj,?_,pairwise (U := U) (V := fun _ ↦ ∅)
    (fun _ _ ↦ runs run) (fun _ _ _ ↦ Set.disjoint_empty _) (fun _ _ ↦ Set.disjoint_empty _),?_⟩
  · intro i j
    fin_cases j
    · exact interval
    · exact empty_interval
    exact empty_interval
  intro i
  refine .inl ⟨degree,fun j ↦ ?_⟩
  exact contains h (show (0 : Fin 3) ≤ j by omega) (show j ≤ 2 by omega) (by omega) i 1

theorem plan (hn : 1 ≤ n) (h : Positions (n * 3) d m f) (same : Consistent f)
    (up : StrictMono (fun i ↦ f i 1)) : ∃ Z, Zones f d m n idx Z := by
  have first := classify h same up (by decide : (0 : Fin 3) < 1) (by decide) le_rfl
  have last := classify h same up (by decide : (1 : Fin 3) < 2) le_rfl (by decide)
  rcases first with a | a <;> rcases last with b | b
  · exact parallel h same a b
  · have := degree_three hn h b
    exact flanked h same 1 2 0 (by decide) (by decide) (by decide) (by omega) b (.inr a)
  · have := h.degree
    exact flanked h same 0 1 2 (by decide) (by decide) (by decide) (by omega) a (.inl b)
  exact tripod h (degree_three hn h b) (combine hn same a b)

end Zoning

theorem findZones : FindZones := by
  intro n hn
  obtain ⟨s,large,choose⟩ := selectOrder (n * 3)
  refine ⟨s,large,fun d m f h ↦ ?_⟩
  obtain ⟨q,incr,same⟩ := choose f
  obtain ⟨r,inj,pattern,up⟩ := Zoning.orient h incr.injective same
  obtain ⟨Z,zones⟩ := Zoning.plan hn (Zoning.restrict h inj) pattern up
  exact ⟨fun i j ↦ r (Zoning.idx i j),Z,inj.comp zones.inj,zones.interval,zones.sep,zones.plan⟩

end GroupOptimization.GeneralDeltaIP.Mark
