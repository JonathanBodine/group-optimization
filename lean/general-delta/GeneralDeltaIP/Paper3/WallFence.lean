import GeneralDeltaChallenges.Paper3WallPlacement
import GeneralDeltaIP.FencesPlace.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.WallLevels

open WallGraph Scenery Rooms Terrace Fences
open scoped Classical

theorem assignFull {E V : Type} {a b : E → V} {H : Set E} {U X Y : Set V}
    {R : ℕ → Set V} {l : ℕ} (chain : Fences.Chain a b H U X Y R l) (pos : 0 < l)
    (inside : vertices a b H ⊆ U) :
    ∃ f, Fences.Levels a b H U X Y f l ∧ (∀ x, f x ≤ l) ∧
      (∀ x ∈ R l, f x = l) ∧
      (∀ x y, f x < l → l ≤ f y → y ∈ U → Adj a b H x y → y ∈ R l) := by
  let D := bank a b H U X R
  have step (i) (hi : 0 < i) (il : i < l) : D i ∪ R i ⊆ D (i+1) :=
    (banks chain i hi il.le).2.2.2.2 il
  obtain ⟨f,bound,mem⟩ := number D l (fun i hi il ↦ Set.subset_union_left.trans (step i hi il))
  have rise (x y : V) (hy : y ∈ U) (adj : Adj a b H x y) : f y ≤ f x + 1 := by
    by_cases lt : f x + 1 < l
    · have hx := (mem (f x+1) (by omega) lt.le x).mp (by omega)
      have move := (banks chain _ (by omega : 0 < f x+1) lt.le).2.2.2.1 x hx y hy adj
      exact Nat.le_of_lt_succ ((mem _ (by omega) lt y).mpr (step _ (by omega) lt move))
    exact (bound y).trans (le_of_not_gt lt)
  have live (e) (he : e ∈ H) : a e ∈ U ∧ b e ∈ U :=
    ⟨inside (.inl ⟨e,he,rfl⟩),inside (.inr ⟨e,he,rfl⟩)⟩
  obtain ⟨_,within,dis,move,_⟩ := banks chain l pos le_rfl
  have full (x) (off : x ∉ D l) : f x = l :=
    le_antisymm (bound x) (le_of_not_gt (fun lt ↦ off ((mem l pos le_rfl x).mp lt)))
  have atR (x) (hx : x ∈ R l) : f x = l :=
    full x (fun h ↦ (within h).2 hx)
  have hit (x y) (low : f x < l) (high : l ≤ f y) (hy : y ∈ U) (edge : Adj a b H x y) :
      y ∈ R l := by
    rcases move x ((mem _ pos le_rfl x).mp low) y hy edge with here|here
    · exact (high.not_gt ((mem _ pos le_rfl y).mpr here)).elim
    exact here
  refine ⟨f,⟨⟨live,?_⟩,?_,?_,?_,?_,?_⟩,bound,atR,hit⟩
  · intro e he
    exact ⟨rise _ _ (live e he).1 ⟨e,he,.inr ⟨rfl,rfl⟩⟩,
      rise _ _ (live e he).2 ⟨e,he,.inl ⟨rfl,rfl⟩⟩⟩
  · intro i hi il
    have eq : slice U f i = D (i+1) \ D i := by
      ext x
      constructor
      · rintro ⟨_,eq⟩
        exact ⟨(mem (i+1) (by omega) il x).mp (by omega),
          fun h ↦ (show ¬ f x < i by omega) ((mem i hi il.le x).mpr h)⟩
      rintro ⟨hx,off⟩
      have low := (mem (i+1) (by omega) il x).mpr hx
      have high := mt (mem i hi il.le x).mp off
      exact ⟨((banks chain (i+1) (by omega) il).2.1 hx).1,by omega⟩
    rw [eq]
    exact difference chain i hi il
  · intro v hv
    have lt := (mem 1 (by omega) pos v).mpr ((banks chain 1 (by omega) pos).1 (.inl hv))
    omega
  · exact fun v hv ↦ full v (Set.disjoint_right.mp dis (.inl hv))
  · exact fun v hv ↦ full v (fun h ↦ hv (within h).1)
  rintro v hv w ⟨e,he,join⟩
  apply full
  intro hw
  rcases move w hw v (chain.high hv) ⟨e,he,Or.symm join⟩ with low | hit
  · exact Set.disjoint_left.mp dis low (.inl hv)
  exact Set.disjoint_left.mp (chain.right l pos le_rfl) (.inl hv) hit

variable {E V : Type} {a b : E → V} {H : Set E} {G : Scene E V} {f : V → ℕ}
    {o : V} {l : ℕ} {B : Set V}

theorem keepTied {S : Set E} (conn : Tied a b H B)
    (keep : ∀ e ∈ H, a e ∈ B → b e ∈ B → e ∈ S) : Tied a b S B := by
  intro w hw
  apply conn w
  rintro x hx y hy ⟨e,he,edge⟩
  refine hw x hx y hy ⟨e,keep _ he ?_ ?_,edge⟩
  · rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption
  rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption

theorem outsideRows (rows : Rows G.a G.b H {o}ᶜ f l) (sub : H ⊆ G.graph) :
    Rows G.a G.b (G.graph \ high G f l) {o}ᶜ f l := by
  intro i pos lt
  obtain ⟨live,tied⟩ := rows i pos lt
  refine ⟨live,keepTied tied ?_⟩
  intro e he h _
  exact ⟨sub he,fun bad ↦ (lt.not_ge (h.2 ▸ (show l ≤ f (G.a e) from bad.2.1)))⟩

theorem insideModel {I J : Type} {src dst : I → J} {R : J → Set V}
    (model : Model G.a G.b G.graph src dst R) (sub : ∀ i, ∀ v ∈ R i, l ≤ f v) :
    Model G.a G.b (high G f l) src dst R := by
  refine ⟨model.live,model.apart,fun i ↦ keepTied (model.tied i)
    (fun e he ha hb ↦ ⟨he,sub i _ ha,sub i _ hb⟩),?_⟩
  intro i
  obtain ⟨x,hx,y,hy,e,he,edge⟩ := model.crosses i
  refine ⟨x,hx,y,hy,e,⟨he,?_⟩,edge⟩
  rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨sub _ _ hx,sub _ _ hy⟩
  exact ⟨sub _ _ hy,sub _ _ hx⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.WallLevels
