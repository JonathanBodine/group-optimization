import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.DrawingTheNodeGraphHelpers
import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.LocalRedrawing
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.StraightenDrawing

noncomputable section

namespace GroupOptimization.DeltaModularIP

open scoped Classical Sym2
open Deep
open PlaneWall (Sphere)

variable {α β ι : Type}

open Relation (ReflTransGen)
open Real (pi)
open Topology

private lemma drawingTheNodeGraph_aux_finite (R : RuralCompass α β ι) :
    Finite ι ∧ R.nodes.Finite := by
  have sub (A) : R.nd A ⊆ R.K.vertexSet := fun _ h ↦ (R.rural.subgraph A).1 h.1
  let _ := R.finiteVertices.powerset.fintype
  let f : ι → ↥(𝒫 R.K.vertexSet) := fun A ↦ ⟨R.nd A, sub A⟩
  exact ⟨Finite.of_injective f (fun _ _ e ↦ R.rural.different (congrArg Subtype.val e)),
    R.finiteVertices.subset (Set.iUnion_subset sub)⟩

private lemma drawingTheNodeGraph_aux_top (R : RuralCompass α β ι) :
    ∃ (v : ι ⊕ ↥R.nodes → ↥(Metric.closedBall (0 : ℂ) 1)) (C : drawingTheNodeGraph_aux_arm R →
      Set ↥(Metric.closedBall (0 : ℂ) 1)),
      PlaneWall.TopDrawing (drawingTheNodeGraph_aux_inc R) v C := by
  obtain ⟨D, vert, edge, _⟩ := R.rural.drawing
  let V := ι ⊕ ↥R.nodes
  let E := drawingTheNodeGraph_aux_arm R
  let G := drawingTheNodeGraph_aux_inc R
  let B := Metric.closedBall (0 : ℂ) 1
  let i : V → ι ⊕ α := Sum.map id Subtype.val
  let j : E → ι × α := fun e ↦ (e.val.1, e.val.2.val)
  have iv (x : V) : i x ∈ R.incidence.vertexSet := by
    cases x with
    | inl a => exact Or.inl ⟨a,rfl⟩
    | inr u => exact Or.inr ⟨_,u.property,rfl⟩
  have inj : Function.Injective i := by
    rintro (x | x) (y | y) h <;> simp [i] at h
    · exact congrArg Sum.inl h
    exact congrArg Sum.inr (Subtype.ext h)
  have je (e : E) : R.incidence.IsLink (j e) (i (G e false)) (i (G e true)) :=
    ⟨iv _, iv _, e.property, rfl⟩
  have ji : Function.Injective j := by
    intro e f eq
    exact Subtype.ext (Prod.ext (congrArg (fun t : ι × α ↦ t.1) eq)
      (Subtype.ext (congrArg (fun t : ι × α ↦ t.2) eq)))
  let v : V → ↥B := fun x ↦ ⟨D.point (i x), Metric.mem_closedBall.mpr
    (by rw [dist_zero_right]; exact vert _ (iv x))⟩
  let C : E → Set ↥B := fun e ↦ Subtype.val ⁻¹' D.arc (j e)
  have ends (e : E) (x) (hx : R.incidence.Inc (j e) (i x)) : x ∈ Set.range (G e) := by
    rcases hx.eq_or_eq_of_isLink (je e) with h | h
    · exact ⟨false, inj h.symm⟩
    exact ⟨true, inj h.symm⟩
  have arc (e : E) : PlaneWall.TopArc (C e) (v (G e false)) (v (G e true)) := by
    obtain ⟨p, hi, hp⟩ := D.joins _ _ _ (je e)
    have mem (t) : p t ∈ D.arc (j e) := by rw [← hp]; exact ⟨t,rfl⟩
    let f : unitInterval → ↥(C e) := fun t ↦
      ⟨⟨p t, edge _ (je e).edge_mem (mem t)⟩, mem t⟩
    have bij : Function.Bijective f := by
      refine ⟨fun _ _ eq ↦ hi (congrArg (fun x : ↥(C e) ↦ x.val.val) eq), ?_⟩
      intro z
      obtain ⟨t, ht⟩ := (show z.val.val ∈ Set.range p by rw [hp]; exact z.property)
      exact ⟨t, Subtype.ext (Subtype.ext ht)⟩
    have cf : Continuous f := (p.continuous.subtype_mk _).subtype_mk _
    exact ⟨(Equiv.ofBijective f bij).toHomeomorphOfContinuousClosed cf cf.isClosedMap,
      Subtype.ext p.source, Subtype.ext p.target⟩
  refine ⟨v, C, ?_⟩
  refine ⟨⟨fun x y h ↦ inj (D.distinct (iv x) (iv y) (congrArg Subtype.val h)), ?_, ?_⟩, ?_⟩
  · intro e x
    constructor
    · exact fun h ↦ ends e x (D.avoids _ (je e).edge_mem _ (iv x) h)
    rintro ⟨b,rfl⟩
    obtain ⟨p, h, k⟩ := arc e
    cases b
    · rw [← h]
      exact (p 0).property
    rw [← k]
    exact (p 1).property
  · intro e f ne z hz
    obtain ⟨x, hx, hy, h⟩ := D.meets _ (je e).edge_mem _ (je f).edge_mem (ji.ne ne) z.val hz
    obtain ⟨u, rfl⟩ : ∃ u, i u = x := by
      rcases hx.eq_or_eq_of_isLink (je e) with h | h <;> exact ⟨_, h.symm⟩
    exact ⟨_, ⟨ends e u hx, ends f u hy⟩, Subtype.ext h⟩
  intro e
  have ne : G e false ≠ G e true := by simp [G, drawingTheNodeGraph_aux_inc]
  rw [ite_eq_right ne]
  exact arc e

private lemma drawingTheNodeGraph_aux_order {H : SimpleGraph α} {p : α → ℂ}
    (hp : Straight H p) (y : α)
    (card : (H.neighborSet y).ncard = 2 ∨ (H.neighborSet y).ncard = 3) :
    ∃ (d : ℕ) (n : Fin d ↪ α), (d = 2 ∨ d = 3) ∧ Set.range n = H.neighborSet y ∧
      ∀ k l, l ≠ k → l ≠ finRotate d k →
      angle (p y) (p (n k)) (p (n (finRotate d k))) < angle (p y) (p (n k)) (p (n l)) := by
  rcases card with h | h
  · obtain ⟨a, b, ne, eq⟩ := Set.ncard_eq_two.mp h
    let n : Fin 2 ↪ α := ⟨![a,b], by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [ne, ne.symm]⟩
    refine ⟨2, n, .inl rfl, ?_, ?_⟩
    · rw [eq]
      ext x
      simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact or_congr eq_comm eq_comm
    intro k l h g
    exfalso
    revert h g
    fin_cases k <;> fin_cases l <;> decide
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := Set.ncard_eq_three.mp h
  have pos {u v} (hu : H.Adj y u) (hv : H.Adj y v) (ne : u ≠ v) :
      0 < angle (p y) (p u) (p v) :=
    localRedrawing_aux_positive (hp.1.ne hu.ne.symm)
      (fun h ↦ (hp.2.1 _ _ hv _ h).elim hu.ne.symm ne)
      (fun h ↦ (hp.2.1 _ _ hu _ h).elim hv.ne.symm ne.symm)
  have ha : H.Adj y a := show a ∈ H.neighborSet y by simp [eq]
  have hb : H.Adj y b := show b ∈ H.neighborSet y by simp [eq]
  have hc : H.Adj y c := show c ∈ H.neighborSet y by simp [eq]
  have diff : angle (p y) (p a) (p b) ≠ angle (p y) (p a) (p c) := by
    intro same
    have add := localRedrawing_aux_coe (hp.1.ne ha.ne.symm) (hp.1.ne hb.ne.symm)
    rw [same, localRedrawing_aux_coe (hp.1.ne ha.ne.symm) (hp.1.ne hc.ne.symm)] at add
    apply (pos hb hc bc).ne'
    apply localRedrawing_aux_real ⟨le_rfl, Real.two_pi_pos⟩
    rw [localRedrawing_aux_coe (hp.1.ne hb.ne.symm) (hp.1.ne hc.ne.symm),
      sub_left_inj.mp add, sub_self, Real.Angle.coe_zero]
  suffices ∀ u v, H.Adj y u → H.Adj y v → a ≠ u → a ≠ v → u ≠ v →
      H.neighborSet y = {a,u,v} →
      angle (p y) (p a) (p u) < angle (p y) (p a) (p v) →
      ∃ n : Fin 3 ↪ α, Set.range n = H.neighborSet y ∧ ∀ k l, l ≠ k → l ≠ finRotate 3 k →
        angle (p y) (p (n k)) (p (n (finRotate 3 k))) <
          angle (p y) (p (n k)) (p (n l)) by
    have get := lt_or_gt_of_ne diff
    obtain ⟨n, r, h⟩ := get.elim (this b c hb hc ab ac bc eq)
      (this c b hc hb ac ab bc.symm (by rw [eq, Set.pair_comm b c]))
    exact ⟨3,n,.inr rfl,r,h⟩
  intro u v hu hv au av uv set ord
  have h₁ := localRedrawing_aux_order (hp.1.ne ha.ne.symm) (hp.1.ne hv.ne.symm)
    (hp.1.ne hu.ne.symm) (pos ha hu au) ord
  have h₂ := localRedrawing_aux_order (hp.1.ne hv.ne.symm) (hp.1.ne hu.ne.symm)
    (hp.1.ne ha.ne.symm) (pos hv ha av.symm) h₁
  let n : Fin 3 ↪ α := ⟨![a,u,v], by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [au,av,uv,au.symm,av.symm,uv.symm]⟩
  refine ⟨n, ?_, ?_⟩
  · rw [set]
    ext z
    simp only [Set.mem_range, Fin.exists_fin_succ, Set.mem_insert_iff, Set.mem_singleton_iff,
      Fin.exists_fin_zero, or_false]
    exact or_congr eq_comm (or_congr eq_comm eq_comm)
  intro i j ne other
  fin_cases i <;> fin_cases j <;> try exact (ne (by decide)).elim
  all_goals try exact (other (by decide)).elim
  · exact ord
  · exact h₂
  exact h₁

private lemma drawingTheNodeGraph_aux_pair {d : ℕ} (hd : d = 2 ∨ d = 3)
    (n : Fin d ↪ α) (s : Set α) (hs : s.ncard = 2) (sub : s ⊆ Set.range n) :
    ∃ i, s = {n i, n (finRotate d i)} := by
  obtain ⟨x,y,ne,rfl⟩ := Set.ncard_eq_two.mp hs
  obtain ⟨i, rfl⟩ := sub (Set.mem_insert _ _)
  obtain ⟨j, rfl⟩ := sub (Set.mem_insert_of_mem _ rfl)
  have neq : i ≠ j := fun e ↦ ne (congrArg n e)
  have adj : finRotate d i = j ∨ finRotate d j = i := by
    rcases hd with rfl | rfl <;> revert neq <;> fin_cases i <;> fin_cases j <;> decide
  rcases adj with h | h
  · exact ⟨i, by rw [h]⟩
  exact ⟨j, by rw [h, Set.pair_comm]⟩

private lemma drawingTheNodeGraph_aux_split [Finite α] {H : SimpleGraph α} {p : α → ℂ}
    (hp : Straight H p) (y : α) (card : (H.neighborSet y).ncard = 2 ∨
       (H.neighborSet y).ncard = 3) (s : ι → Set α) (hs : ∀ i, (s i).ncard = 2)
    (sub : ∀ i, s i ⊆ H.neighborSet y) (inj : Function.Injective s) :
    ∃ m : ι → ℂ, Straight (SimpleGraph.fromRel
      (fun u v : {v // v ≠ y} ⊕ ι ↦ match u, v with
        | .inl x, .inl z => H.Adj x.val z.val
        | .inr k, .inl z => z.val ∈ s k
        | _, _ => False)) (Sum.elim (fun v ↦ p v.val) m) := by
  obtain ⟨d,n,hd,eq,ord⟩ := drawingTheNodeGraph_aux_order hp y card
  choose k hk using fun i ↦ drawingTheNodeGraph_aux_pair hd n (s i) (hs i) (eq.symm ▸ sub i)
  have small (h : d = 2) : (Set.range k).ncard ≤ 1 := by
    rw [Set.ncard_le_one_iff_subsingleton]
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    have same (l) : s l = H.neighborSet y :=
      Set.eq_of_subset_of_ncard_le (sub l) (by
        rw [hs, ← eq, Set.ncard_range_of_injective n.injective]
        simp [h])
    exact congrArg k (inj ((same i).trans (same j).symm))
  obtain ⟨g, hg, left, _⟩ := localRedrawing H p hp y d hd n eq ord (Set.range k) small 1 zero_lt_one
  let f : ι → ↥(Set.range k) := fun i ↦ ⟨k i,i,rfl⟩
  have fi : Function.Injective f := by
    intro i j same
    have e : k i = k j := congrArg Subtype.val same
    exact inj (by rw [hk i, hk j, e])
  let F : {v // v ≠ y} ⊕ ι → {v // v ≠ y} ⊕ ↥(Set.range k) := Sum.map id f
  have injF : Function.Injective F := by
    rintro (x|x) (z|z) h <;> simp [F, fi.eq_iff] at h ⊢ <;> assumption
  refine ⟨fun i ↦ g (.inr (f i)), ?_⟩
  have comp : Sum.elim (fun v : {v // v ≠ y} ↦ p v.val) (fun i ↦ g (.inr (f i))) = g ∘ F := by
    funext x
    cases x with
    | inl v => exact (left v).symm
    | inr => rfl
  rw [comp]
  generalize hL : SimpleGraph.fromRel _ = L
  have map {x z} (h : L.Adj x z) : (redrawn H y n (Set.range k)).Adj (F x) (F z) := by
    subst L
    refine ⟨injF.ne h.ne, ?_⟩
    cases x <;> cases z <;> simpa [F, f, hk, redrawn, SimpleGraph.fromRel_adj] using h.2
  refine ⟨hg.1.comp injF, fun x z h w hw ↦ (hg.2.1 _ _ (map h) (F w) hw).imp
    (fun e ↦ injF e) (fun e ↦ injF e), ?_⟩
  intro a b c e hab hce ne
  apply hg.2.2 _ _ _ _ (map hab) (map hce)
  simpa [Sym2.eq_iff, injF.eq_iff] using ne

-- During the redrawing different routes may still use the same bend.
-- The following conditions concern the underlying segments, before counting copies.
private def drawingTheNodeGraph_aux_segments (r : α → α → Prop) (p : α → ℂ) : Prop :=
  (∀ x y, r x y → p x ≠ p y) ∧
  (∀ x y, r x y → ∀ z, p z ∈ segment ℝ (p x) (p y) → p z = p x ∨ p z = p y) ∧
  ∀ x y u v, r x y → r u v → p x ≠ p u → p x ≠ p v → p y ≠ p u → p y ≠ p v →
    Disjoint (segment ℝ (p x) (p y)) (segment ℝ (p u) (p v))

private lemma drawingTheNodeGraph_aux_map {r : α → α → Prop} {H : SimpleGraph β} {p : β → ℂ}
    (hp : Straight H p) (f : α → β) (hf : ∀ x y, r x y → H.Adj (f x) (f y)) :
    drawingTheNodeGraph_aux_segments r (p ∘ f) := by
  refine ⟨fun x y h ↦ hp.1.ne (hf x y h).ne, ?_, ?_⟩
  · intro x y h z hz
    exact (hp.2.1 _ _ (hf x y h) (f z) hz).imp (congrArg p) (congrArg p)
  intro x y u v h k a b c d
  have ne : s(f x,f y) ≠ s(f u,f v) := fun e ↦ (Sym2.eq_iff.mp e).elim
    (fun e ↦ a (congrArg p e.1)) (fun e ↦ b (congrArg p e.1))
  apply Set.disjoint_left.mpr
  intro z hz hw
  obtain ⟨l,m⟩ := hp.2.2 _ _ _ _ (hf x y h) (hf u v k) ne ⟨hz,hw⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at l m
  rcases l with rfl | rfl <;> rcases m with e | e
  · exact a e
  · exact b e
  · exact c e
  exact d e

private def drawingTheNodeGraph_aux_fiber (b : α → ℂ) (c : α → ι) (o : ℂ) : Set ι :=
  {i | ∃ x, b x = o ∧ c x = i}

private def drawingTheNodeGraph_aux_exits (r : α → α → Prop) (b : α → ℂ) (c : α → ι)
    (o : ℂ) (p : α → ℂ) (i : ι) : Set ℂ :=
  {z | ∃ x y, b x = o ∧ c x = i ∧ r x y ∧ p y = z}

private def drawingTheNodeGraph_aux_ready (r : α → α → Prop) (b : α → ℂ) (c : α → ι)
    (o : ℂ) (p : α → ℂ) : Prop :=
  let A := drawingTheNodeGraph_aux_fiber b c o
  let N := drawingTheNodeGraph_aux_exits r b c o p
  (∀ i ∈ A, (N i).ncard = 2) ∧ Set.InjOn N A ∧ (⋃ i ∈ A, N i).ncard ≤ 3

private lemma drawingTheNodeGraph_aux_underlying {r : α → α → Prop}
    (sym : ∀ x y, r x y → r y x) {p : α → ℂ} (hp : drawingTheNodeGraph_aux_segments r p) :
    let f (x) : ↥(Set.range p) := ⟨p x,x,rfl⟩
    let a (u v : ↥(Set.range p)) := ∃ x y, r x y ∧ f x = u ∧ f y = v
    let H := SimpleGraph.fromRel a
    (∀ x y, r x y → H.Adj (f x) (f y)) ∧ (∀ {u v}, H.Adj u v → a u v) ∧
      Straight H Subtype.val := by
  let f (x) : ↥(Set.range p) := ⟨p x,x,rfl⟩
  let a (u v : ↥(Set.range p)) := ∃ x y, r x y ∧ f x = u ∧ f y = v
  let H := SimpleGraph.fromRel a
  have adj (x y) (h : r x y) : H.Adj (f x) (f y) :=
    ⟨fun e ↦ hp.1 _ _ h (congrArg Subtype.val e), Or.inl ⟨x,y,h,rfl,rfl⟩⟩
  have elim {u v} (h : H.Adj u v) : a u v := by
    rcases h.2 with h | ⟨x,y,h,k,l⟩
    · exact h
    exact ⟨y,x,sym _ _ h,l,k⟩
  have straight : Straight H Subtype.val := by
    apply localRedrawing_aux_straight Subtype.val_injective
    · intro u v h z hz
      obtain ⟨x,y,k,rfl,rfl⟩ := elim h
      obtain ⟨t,ht⟩ := z.property
      have eq : f t = z := Subtype.ext ht
      subst z
      exact (hp.2.1 _ _ k t hz).imp Subtype.ext Subtype.ext
    intro u v w z h k
    obtain ⟨x,y,h',rfl,rfl⟩ := elim h
    obtain ⟨s,t,k',rfl,rfl⟩ := elim k
    exact fun i j l m ↦ hp.2.2 _ _ _ _ h' k' (fun e ↦ i (Subtype.ext e))
      (fun e ↦ j (Subtype.ext e)) (fun e ↦ l (Subtype.ext e)) (fun e ↦ m (Subtype.ext e))
  exact ⟨adj,elim,straight⟩

private lemma drawingTheNodeGraph_aux_move [Finite α] {r : α → α → Prop}
    (sym : ∀ x y, r x y → r y x) (b : α → ℂ) (c : α → ι) (o : ℂ) (ho : o ∈ Set.range b)
    (p : α → ℂ) (hp : drawingTheNodeGraph_aux_segments r p)
    (coincide : ∀ x y, b x = o → (p x = p y ↔ b y = o))
    (ready : drawingTheNodeGraph_aux_ready r b c o p) :
    ∃ q, drawingTheNodeGraph_aux_segments r q ∧
      ∀ x y, q x = q y ↔ p x = p y ∧ (b x = o → c x = c y) := by
  obtain ⟨x₀,h₀⟩ := ho
  let V := Set.range p
  have : Finite ↥V := Set.finite_range p
  let f (x) : ↥V := ⟨p x,x,rfl⟩
  let a (u v : ↥V) := ∃ x y, r x y ∧ f x = u ∧ f y = v
  let H := SimpleGraph.fromRel a
  obtain ⟨adj,elim,straight⟩ := drawingTheNodeGraph_aux_underlying sym hp
  let A := drawingTheNodeGraph_aux_fiber b c o
  let N := drawingTheNodeGraph_aux_exits r b c o p
  let s (i : ↥A) : Set ↥V := Subtype.val ⁻¹' N i.val
  have img (i : ↥A) : Subtype.val '' (s i) = N i.val := by
    apply Set.Subset.antisymm
    · rintro _ ⟨v,h,rfl⟩
      exact h
    rintro _ ⟨x,y,h,k,l,rfl⟩
    exact ⟨f y, ⟨x,y,h,k,l,rfl⟩, rfl⟩
  have card (i) : (s i).ncard = 2 := by
    rw [← Set.ncard_image_of_injective (s i) Subtype.val_injective, img]
    exact ready.1 _ i.property
  have subset (i) : s i ⊆ H.neighborSet (f x₀) := by
    rintro v ⟨x,y,h,_,k,l⟩
    have e : f x₀ = f x := Subtype.ext ((coincide _ _ h₀).mpr h)
    have e' : f y = v := Subtype.ext l
    rw [e, ← e']
    exact adj _ _ k
  have inj : Function.Injective s := by
    intro i j eq
    exact Subtype.ext (ready.2.1 i.property j.property (by change N i = N j; rw [← img i, ← img j, eq]))
  have deg : (H.neighborSet (f x₀)).ncard = 2 ∨ (H.neighborSet (f x₀)).ncard = 3 := by
    let i : ↥A := ⟨c x₀,x₀,h₀,rfl⟩
    have low := Set.ncard_le_ncard (subset i)
    rw [card] at low
    have inc : Subtype.val '' H.neighborSet (f x₀) ⊆ ⋃ i ∈ A, N i := by
      rintro _ ⟨v,h,rfl⟩
      obtain ⟨x,y,k,hx,rfl⟩ := elim h
      have l := (coincide _ x h₀).mp (congrArg Subtype.val hx.symm)
      exact Set.mem_iUnion.mpr ⟨c x, Set.mem_iUnion.mpr
        ⟨⟨x,l,rfl⟩, x,y,l,rfl,k,rfl⟩⟩
    have fin : (⋃ i ∈ A, N i).Finite := (Set.finite_range p).subset (by
      apply Set.iUnion_subset
      intro i
      apply Set.iUnion_subset
      rintro _ _ ⟨x,y,_,_,_,e⟩
      exact ⟨y,e⟩)
    have upper := (Set.ncard_le_ncard inc fin).trans ready.2.2
    rw [Set.ncard_image_of_injective _ Subtype.val_injective] at upper
    omega
  obtain ⟨m, hm⟩ := drawingTheNodeGraph_aux_split straight _ deg s card subset inj
  have away {x} (h : b x ≠ o) : f x ≠ f x₀ :=
    fun e ↦ h ((coincide _ _ h₀).mp (congrArg Subtype.val e.symm))
  let F (x : α) : {v : ↥V // v ≠ f x₀} ⊕ ↥A :=
    if h : b x = o then .inr ⟨c x,x,h,rfl⟩ else .inl ⟨f x,away h⟩
  refine ⟨_, drawingTheNodeGraph_aux_map hm F ?_, ?_⟩
  · intro x y h
    have ne := hp.1 x y h
    by_cases hx : b x = o <;> by_cases hy : b y = o
    · exact (ne ((coincide x y hx).mpr hy)).elim
    · simp only [F, dite_eq_left hx, dite_eq_right hy]
      exact ⟨by simp, Or.inl ⟨x,y,hx,rfl,h,rfl⟩⟩
    · simp only [F, dite_eq_right hx, dite_eq_left hy]
      exact ⟨by simp, Or.inr ⟨y,x,hy,rfl,sym _ _ h,rfl⟩⟩
    simp only [F, dite_eq_right hx, dite_eq_right hy]
    exact ⟨fun e ↦ ne (congrArg (fun t ↦ t.val.val) (Sum.inl.inj e)), Or.inl (adj _ _ h)⟩
  intro x y
  rw [Function.comp_apply, Function.comp_apply, hm.1.eq_iff]
  by_cases hx : b x = o <;> by_cases hy : b y = o
  · simp [F, hx, hy, (coincide x y hx).mpr hy, Subtype.ext_iff]
  · simp [F, hx, hy, coincide x y hx]
  · simp [F, hx, hy, show p x ≠ p y from fun h ↦ hx ((coincide y x hy).mp h.symm)]
  simp [F, hx, hy, f, Subtype.ext_iff]

private lemma drawingTheNodeGraph_aux_unfold [Finite α] {r : α → α → Prop}
    (sym : ∀ x y, r x y → r y x) (b : α → ℂ) (c : α → ι)
    (valid : drawingTheNodeGraph_aux_segments r b) (move : α → Prop) (rank : α → ℕ)
    (consistent : ∀ x y, b x = b y → move x → move y ∧ rank x = rank y)
    (ready : ∀ x, move x → ∀ p : α → ℂ,
      (∀ u v, p u = p v → b u = b v) →
      (∀ u v, b u = b v → c u = c v → p u = p v) →
      (∀ u v, b u = b v → rank x < rank u → p u = p v) →
      (∀ u v, p u = p v → move u → rank u < rank x → c u = c v) →
      drawingTheNodeGraph_aux_ready r b c (b x) p) :
    ∃ p, drawingTheNodeGraph_aux_segments r p ∧
      ∀ x y, p x = p y ↔ b x = b y ∧ (move x → c x = c y) := by
  let D := b '' {x | move x}
  have fin : D.Finite := (Set.finite_range b).subset (Set.image_subset_range _ _)
  have mem (x) : b x ∈ D ↔ move x := by
    constructor
    · rintro ⟨y,hy,e⟩
      exact (consistent _ _ e hy).1
    exact fun h ↦ ⟨x,h,rfl⟩
  have run (S : Finset ℂ) (sub : (S : Set ℂ) ⊆ D)
      (closed : ∀ x y, b x ∈ S → move y → rank y < rank x → b y ∈ S) :
      ∃ p, drawingTheNodeGraph_aux_segments r p ∧
        ∀ x y, p x = p y ↔ b x = b y ∧ (b x ∈ S → c x = c y) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases empty : S = ∅
      · exact ⟨b, valid, by simp [empty]⟩
      let _ := Fintype.ofFinite α
      let T := Finset.univ.filter fun x ↦ b x ∈ S
      have ne : T.Nonempty := by
        obtain ⟨z,hz⟩ := Finset.nonempty_iff_ne_empty.mpr empty
        obtain ⟨x,_,rfl⟩ := sub hz
        exact ⟨x, by simp [T,hz]⟩
      obtain ⟨x, hx, max⟩ := T.exists_max_image rank ne
      have here := (Finset.mem_filter.mp hx).2
      have mx := (mem x).mp (sub here)
      have bound (u) (hu : b u ∈ S) : rank u ≤ rank x :=
        max u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)
      have earlier (v) (hv : move v) (lt : rank v < rank x) : b v ∈ S.erase (b x) :=
        Finset.mem_erase.mpr ⟨fun eq ↦ lt.ne (consistent _ _ eq hv).2, closed _ _ here hv lt⟩
      obtain ⟨p, hp, eq⟩ := ih (S.erase (b x)) (Finset.erase_ssubset here)
        (fun _ h ↦ sub (Finset.mem_of_mem_erase h)) (fun u v hu hv lt ↦
          earlier v hv (lt.trans_le (bound _ (Finset.mem_of_mem_erase hu))))
      have stage := ready x mx p (fun u v h ↦ ((eq _ _).mp h).1)
        (fun u v h e ↦ (eq _ _).mpr ⟨h,fun _ ↦ e⟩)
        (fun u v h lt ↦ (eq _ _).mpr ⟨h,fun h' ↦
          (lt.not_ge (bound u (Finset.mem_of_mem_erase h'))).elim⟩)
        (fun u v h hv lt ↦ ((eq _ _).mp h).2 (earlier u hv lt))
      have co (u v) (h : b u = b x) : p u = p v ↔ b v = b x := by simp [eq, h, eq_comm]
      obtain ⟨q, hq, eq'⟩ := drawingTheNodeGraph_aux_move sym b c _ ⟨x,rfl⟩ p hp co stage
      refine ⟨q,hq,?_⟩
      intro u v
      rw [eq', eq, Finset.mem_erase]
      by_cases h : b u = b x <;> simp [h, here]
  obtain ⟨p, hp, eq⟩ := run fin.toFinset (by simp) (by simp [mem]; tauto)
  exact ⟨p,hp,by simpa only [Set.Finite.mem_toFinset, mem] using eq⟩

private lemma drawingTheNodeGraph_aux_bend {P : PlaneWall.PolygonalPath} {a b}
    (arc : P.Arc a b) {i j : ℕ} (hi : i ≤ P.n) (hj : j < P.n)
    (h : P.w i ∈ PlaneWall.linePart (P.step j)) : i = j ∨ i = j+1 := by
  obtain ⟨adj, apart⟩ := arc.2.2.2.2
  by_contra! ne
  rcases lt_or_gt_of_ne ne.1 with l | l
  · have meet := apart i j l hj
      (show P.w i ∈ PlaneWall.linePart (P.step i) ∩ PlaneWall.linePart (P.step j) from
        ⟨left_mem_segment _ _ _,h⟩)
    rcases meet with ⟨rfl,e⟩ | ⟨f,_⟩
    · exact adj i (by omega) e
    exact f
  have eq : i = i-1+1 := by omega
  have meet := apart j (i-1) (by omega) (by omega)
    (show P.w i ∈ PlaneWall.linePart (P.step j) ∩ PlaneWall.linePart (P.step (i-1)) from
      ⟨h, by change P.w i ∈ segment ℝ (P.w (i-1)) (P.w (i-1+1))
             rw [← eq]
             exact right_mem_segment _ _ _⟩)
  rcases meet with ⟨_,e⟩ | ⟨f,_⟩
  · exact adj (i-1) (by omega) (by rw [← eq]; exact e.symm)
  exact f

private lemma drawingTheNodeGraph_aux_bends {P : PlaneWall.PolygonalPath} {a b}
    (arc : P.Arc a b) {i j : ℕ} (hi : i ≤ P.n) (hj : j ≤ P.n)
    (h : P.w i = P.w j) : i = j := by
  wlog le : i ≤ j generalizing i j
  · exact (this hj hi h.symm (by omega)).symm
  by_contra ne
  have sub : P.w j ∈ PlaneWall.linePart (P.step i) := h ▸ left_mem_segment ℝ _ _
  rcases drawingTheNodeGraph_aux_bend arc hj (by omega : i < P.n) sub with he | he
  · exact ne he.symm
  exact arc.2.2.2.2.1 i (by omega) (he ▸ h)

private lemma drawingTheNodeGraph_aux_locus (P : PlaneWall.PolygonalPath)
    {i : ℕ} (hi : i < P.n) : PlaneWall.linePart (P.step i) ⊆ PlaneWall.locus P.parts :=
  fun _ h ↦ Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr
    ⟨Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩,h⟩⟩

private lemma drawingTheNodeGraph_aux_on {P : PlaneWall.PolygonalPath} {a b}
    (arc : P.Arc a b) {i} (hi : i ≤ P.n) : P.w i ∈ PlaneWall.locus P.parts := by
  rcases hi.eq_or_lt with rfl | lt
  · have pos := arc.1
    apply drawingTheNodeGraph_aux_locus P (show P.n-1 < P.n by omega)
    change P.w P.n ∈ segment ℝ _ (P.w (P.n-1+1))
    rw [Nat.sub_add_cancel pos]
    exact right_mem_segment _ _ _
  exact drawingTheNodeGraph_aux_locus P lt (left_mem_segment _ _ _)

section

variable {R : RuralCompass α β ι}

local notation "Arm" => drawingTheNodeGraph_aux_arm R
local notation "Inc" => drawingTheNodeGraph_aux_inc R

variable {v : ι ⊕ ↥R.nodes → ℂ} {P : drawingTheNodeGraph_aux_arm R → PlaneWall.PolygonalPath}

private lemma drawingTheNodeGraph_aux_arc (d : PlaneWall.Drawing Inc v P) (a : Arm) :
    (P a).Arc (v (.inl a.val.1)) (v (.inr a.val.2)) := by
  simpa [drawingTheNodeGraph_aux_inc] using (d.2 a).2.2

private lemma drawingTheNodeGraph_aux_hit (d : PlaneWall.Drawing Inc v P) (a : Arm) (x)
    {i} (hi : i < (P a).n) (h : v x ∈ PlaneWall.linePart ((P a).step i)) :
    v x = (P a).w i ∨ v x = (P a).w (i+1) := by
  obtain ⟨b,rfl⟩ := (d.1.2.1 a x).mp (drawingTheNodeGraph_aux_locus _ hi h)
  have arc := drawingTheNodeGraph_aux_arc d a
  have endpt (j) (hj : j ≤ (P a).n) (e : (P a).w j = v (Inc a b)) :
      v (Inc a b) = (P a).w i ∨ v (Inc a b) = (P a).w (i+1) := by
    rw [← e] at h ⊢
    exact (drawingTheNodeGraph_aux_bend arc hj hi h).imp (congrArg _) (congrArg _)
  cases b
  · exact endpt 0 (Nat.zero_le _) arc.2.1
  exact endpt _ le_rfl arc.2.2.1

local notation "Tok" => drawingTheNodeGraph_aux_token R P
local notation "basePt" => drawingTheNodeGraph_aux_base (P := P)
local notation "routeOf" => drawingTheNodeGraph_aux_route (P := P)
local notation "stepTo" => drawingTheNodeGraph_aux_next (P := P)
local notation "tAdj" => drawingTheNodeGraph_aux_relation (P := P)
local notation "moving" => drawingTheNodeGraph_aux_inner (P := P)

private lemma drawingTheNodeGraph_aux_finTok (R : RuralCompass α β ι)
    (P : drawingTheNodeGraph_aux_arm R → PlaneWall.PolygonalPath) :
    Finite (drawingTheNodeGraph_aux_token R P) := by
  obtain ⟨fi,fn⟩ := drawingTheNodeGraph_aux_finite R
  let _ := fn.fintype
  let f (t : drawingTheNodeGraph_aux_token R P) :
      (Σ a : drawingTheNodeGraph_aux_arm R, Fin ((P a).n + 1)) × ↥R.nodes :=
    (⟨t.a,⟨t.k,Nat.lt_succ_of_le t.le⟩⟩, t.u)
  apply Finite.of_injective f
  rintro ⟨a,x,m,k,h,n⟩ ⟨a',x',m',k',h',n'⟩ eq
  simp only [f, Prod.mk.injEq, Sigma.mk.injEq] at eq
  obtain ⟨⟨rfl,e⟩,rfl⟩ := eq
  obtain rfl := congrArg Fin.val (eq_of_heq e)
  rfl

private lemma drawingTheNodeGraph_aux_endpoint (d : PlaneWall.Drawing Inc v P) (t : Tok)
    (h : ¬moving t) : basePt t = v (.inr t.a.val.2) := by
  unfold drawingTheNodeGraph_aux_base
  rw [t.le.antisymm (le_of_not_gt h)]
  exact (drawingTheNodeGraph_aux_arc d _).2.2.1

private lemma drawingTheNodeGraph_aux_coincide (d : PlaneWall.Drawing Inc v P)
    (t w : Tok) (eq : basePt t = basePt w) (ht : moving t) :
    moving w ∧ t.k = w.k ∧ t.a.val.1 = w.a.val.1 ∧ (t.k ≠ 0 → t.a = w.a) := by
  have at₁ := drawingTheNodeGraph_aux_arc d t.a
  have at₂ := drawingTheNodeGraph_aux_arc d w.a
  by_cases e : t.a = w.a
  · unfold drawingTheNodeGraph_aux_base at eq
    have k := drawingTheNodeGraph_aux_bends at₂ (e ▸ t.le) w.le (by rw [← eq, e])
    exact ⟨by unfold drawingTheNodeGraph_aux_inner at *; rwa [← k, ← e],
      k, by rw [e], fun _ ↦ e⟩
  obtain ⟨x,⟨⟨b,eb⟩,⟨c,ec⟩⟩,hx⟩ := d.1.2.2 _ _ e
    (show basePt t ∈ PlaneWall.locus (P t.a).parts ∩ PlaneWall.locus (P w.a).parts from
      ⟨drawingTheNodeGraph_aux_on at₁ t.le, eq.symm ▸ drawingTheNodeGraph_aux_on at₂ w.le⟩)
  subst x
  cases b
  · cases c
    · have ha := Sum.inl.inj (show Sum.inl (β := ↥R.nodes) w.a.val.1 = .inl t.a.val.1 from ec)
      have kt := drawingTheNodeGraph_aux_bends at₁ t.le (Nat.zero_le _) (hx.symm.trans at₁.2.1.symm)
      have kw := drawingTheNodeGraph_aux_bends at₂ w.le (Nat.zero_le _)
        (eq.symm.trans (hx.symm.trans ((congrArg v ec.symm).trans at₂.2.1.symm)))
      exact ⟨by unfold drawingTheNodeGraph_aux_inner; rw [kw]; exact at₂.1,
        kt.trans kw.symm,ha.symm,fun h ↦ (h kt).elim⟩
    simp [drawingTheNodeGraph_aux_inc] at ec
  have kt := drawingTheNodeGraph_aux_bends at₁ t.le le_rfl (hx.symm.trans at₁.2.2.1.symm)
  exact (ht.ne kt).elim

private lemma drawingTheNodeGraph_aux_step (x y : Tok) (h : stepTo x y) :
    moving x ∧ basePt y = (P x.a).w (x.k+1) ∧ routeOf x = routeOf y := by
  refine ⟨?_,by unfold drawingTheNodeGraph_aux_base; rw [h.1,h.2.2],?_⟩
  · change x.k+1 ≤ (P x.a).n
    rw [h.1,h.2.2]
    exact y.le
  unfold drawingTheNodeGraph_aux_route
  rw [h.1,h.2.1]

private lemma drawingTheNodeGraph_aux_valid (d : PlaneWall.Drawing Inc v P) :
    drawingTheNodeGraph_aux_segments tAdj basePt := by
  have avoid (x y : Tok) (h : stepTo x y) (z : Tok)
      (hz : basePt z ∈ segment ℝ (basePt x) (basePt y)) :
      basePt z = basePt x ∨ basePt z = basePt y := by
    obtain ⟨hx,eq,_⟩ := drawingTheNodeGraph_aux_step _ _ h
    rw [eq] at hz ⊢
    change basePt z ∈ PlaneWall.linePart ((P x.a).step x.k) at hz
    by_cases e : z.a = x.a
    · have le := z.le
      unfold drawingTheNodeGraph_aux_base at hz ⊢
      rw [e] at hz le ⊢
      exact (drawingTheNodeGraph_aux_bend (drawingTheNodeGraph_aux_arc d x.a) le hx hz).imp
        (congrArg _) (congrArg _)
    obtain ⟨u,_,hu⟩ := d.1.2.2 z.a x.a e
      ⟨drawingTheNodeGraph_aux_on (drawingTheNodeGraph_aux_arc d _) z.le,
        drawingTheNodeGraph_aux_locus _ hx hz⟩
    change v u = basePt z at hu
    rw [← hu] at hz ⊢
    exact drawingTheNodeGraph_aux_hit d x.a u hx hz
  have diff (x y : Tok) (h : stepTo x y) : basePt x ≠ basePt y := by
    rw [(drawingTheNodeGraph_aux_step _ _ h).2.1]
    exact (drawingTheNodeGraph_aux_arc d _).2.2.2.2.1 _ (drawingTheNodeGraph_aux_step _ _ h).1
  have disj (x y u w : Tok) (h : stepTo x y) (k : stepTo u w)
      (a : basePt x ≠ basePt u) (b : basePt x ≠ basePt w)
      (c : basePt y ≠ basePt u) (f : basePt y ≠ basePt w) :
      Disjoint (segment ℝ (basePt x) (basePt y)) (segment ℝ (basePt u) (basePt w)) := by
    obtain ⟨hx,ex,_⟩ := drawingTheNodeGraph_aux_step _ _ h
    obtain ⟨hu,eu,_⟩ := drawingTheNodeGraph_aux_step _ _ k
    rw [ex] at c f ⊢
    rw [eu] at b f ⊢
    apply Set.disjoint_left.mpr
    intro z hz hw
    change z ∈ PlaneWall.linePart ((P x.a).step x.k) at hz
    change z ∈ PlaneWall.linePart ((P u.a).step u.k) at hw
    by_cases e : u.a = x.a
    · unfold drawingTheNodeGraph_aux_inner at hu hx
      unfold drawingTheNodeGraph_aux_base at a b c
      rw [e] at hw hu a b c
      have simple := (drawingTheNodeGraph_aux_arc d x.a).2.2.2.2.2
      rcases lt_trichotomy x.k u.k with l | l | l
      · rcases simple _ _ l hu ⟨hz,hw⟩ with ⟨q,_⟩ | ⟨q,_⟩
        · exact c (congrArg _ q.symm)
        exact q
      · exact a (congrArg _ l)
      rcases simple _ _ l hx ⟨hw,hz⟩ with ⟨q,_⟩ | ⟨q,_⟩
      · exact b (congrArg _ q)
      exact q
    obtain ⟨s,_,rfl⟩ := d.1.2.2 _ _ e
      ⟨drawingTheNodeGraph_aux_locus _ hu hw,drawingTheNodeGraph_aux_locus _ hx hz⟩
    rcases drawingTheNodeGraph_aux_hit d x.a s hx hz with l | l <;>
      rcases drawingTheNodeGraph_aux_hit d u.a s hu hw with m | m
    · exact a (l.symm.trans m)
    · exact b (l.symm.trans m)
    · exact c (l.symm.trans m)
    exact f (l.symm.trans m)
  refine ⟨fun x y h ↦ h.elim (diff _ _) (fun k ↦ (diff _ _ k).symm), ?_, ?_⟩
  · rintro x y (h | h) z hz
    · exact avoid _ _ h _ hz
    rw [segment_symm] at hz
    exact (avoid _ _ h _ hz).symm
  rintro x y u w (h | h) (k | k) a b c f
  · exact disj _ _ _ _ h k a b c f
  · rw [segment_symm ℝ (basePt u)]
    exact disj _ _ _ _ h k b a f c
  · rw [segment_symm ℝ (basePt x)]
    exact disj _ _ _ _ h k c f a b
  rw [segment_symm ℝ (basePt x), segment_symm ℝ (basePt u)]
  exact disj _ _ _ _ h k f c b a

private lemma drawingTheNodeGraph_aux_positive (d : PlaneWall.Drawing Inc v P)
    (t w : Tok) (eq : basePt t = basePt w) (pos : t.k ≠ 0) :
    t.a.val.2 = w.a.val.2 := by
  by_cases ht : moving t
  · rw [(drawingTheNodeGraph_aux_coincide d _ _ eq ht).2.2.2 pos]
  have hw : ¬moving w := fun h ↦ ht (drawingTheNodeGraph_aux_coincide d _ _ eq.symm h).1
  rw [drawingTheNodeGraph_aux_endpoint d _ ht, drawingTheNodeGraph_aux_endpoint d _ hw] at eq
  exact Sum.inr.inj (d.1.1 eq)

local notation "armTag" => drawingTheNodeGraph_aux_tag (P := P)

private lemma drawingTheNodeGraph_aux_compare (d : PlaneWall.Drawing Inc v P)
    (t : Tok) (ht : moving t) (p : Tok → ℂ)
    (orig : ∀ u w, p u = p w → basePt u = basePt w)
    (later : ∀ u w, basePt u = basePt w → t.k < u.k → p u = p w)
    (prev : ∀ u w, p u = p w → moving u → u.k < t.k → routeOf u = routeOf w)
    (x y u w : Tok) (hx : basePt t = basePt x) (hy : tAdj x y)
    (hu : basePt t = basePt u) (hw : tAdj u w) :
    p y = p w ↔ armTag t y = armTag t w := by
  have front (x y : Tok) (h : basePt t = basePt x) (k : stepTo x y) :
      t.k+1 = y.k ∧ t.a.val.1 = y.a.val.1 ∧ (t.k ≠ 0 → t.a = y.a) := by
    obtain ⟨_,e,a,b⟩ := drawingTheNodeGraph_aux_coincide d _ _ h ht
    exact ⟨by rw [e,k.2.2], by rw [← k.1,a], fun n ↦ (b n).trans k.1⟩
  have back (x y : Tok) (h : basePt t = basePt x) (k : stepTo y x) :
      y.k+1 = t.k ∧ t.a = y.a ∧ moving y := by
    obtain ⟨_,e,_,b⟩ := drawingTheNodeGraph_aux_coincide d _ _ h ht
    have l := k.2.2.trans e.symm
    exact ⟨l,(b (by omega)).trans k.1.symm,(drawingTheNodeGraph_aux_step _ _ k).1⟩
  have opposite (y w : Tok) (a : t.k+1 = y.k ∧ t.a.val.1 = y.a.val.1 ∧ (t.k ≠ 0 → t.a = y.a))
      (b : w.k+1 = t.k ∧ t.a = w.a ∧ moving w) :
      p y = p w ↔ armTag t y = armTag t w := by
    obtain ⟨i,_,e⟩ := a
    obtain ⟨j,f,m⟩ := b
    have g := (e (by omega)).symm.trans f
    rw [drawingTheNodeGraph_aux_tag, drawingTheNodeGraph_aux_tag, ite_eq_left (by omega),
      ite_eq_right (by omega),g]
    have ne : w.a.val.2.val ≠ w.u.val := fun h ↦ w.ne m (Subtype.ext h)
    refine iff_of_false (fun h ↦ ?_) ne
    have eq := orig _ _ h
    have le := y.le
    unfold drawingTheNodeGraph_aux_base at eq
    rw [g] at le eq
    have := drawingTheNodeGraph_aux_bends (drawingTheNodeGraph_aux_arc d _) le w.le eq
    omega
  rcases hy with k | k <;> rcases hw with l | l
  · obtain ⟨i,a,_⟩ := front _ _ hx k
    obtain ⟨j,b,_⟩ := front _ _ hu l
    rw [drawingTheNodeGraph_aux_tag, drawingTheNodeGraph_aux_tag, ite_eq_left (by omega),
      ite_eq_left (by omega)]
    refine ⟨fun h ↦ congrArg Subtype.val
      (drawingTheNodeGraph_aux_positive d _ _ (orig _ _ h) (by omega)), fun h ↦ ?_⟩
    have e : y.a = w.a := Subtype.ext (Prod.ext (a.symm.trans b) (Subtype.ext h))
    apply later _ _ _ (by omega)
    unfold drawingTheNodeGraph_aux_base
    rw [e,← i,← j]
  · exact opposite _ _ (front _ _ hx k) (back _ _ hu l)
  · rw [eq_comm (a := p y), eq_comm (a := armTag t y)]
    exact opposite _ _ (front _ _ hu l) (back _ _ hx k)
  obtain ⟨i,a,m⟩ := back _ _ hx k
  obtain ⟨j,b,_⟩ := back _ _ hu l
  have e := a.symm.trans b
  rw [drawingTheNodeGraph_aux_tag, drawingTheNodeGraph_aux_tag, ite_eq_right (by omega),
    ite_eq_right (by omega)]
  constructor
  · intro h
    have q := congrArg Prod.snd (prev _ _ h m (by omega))
    simp only [drawingTheNodeGraph_aux_route,e,Sym2.eq_iff] at q
    exact q.elim And.right (fun q ↦ q.2.trans q.1)
  intro h
  have ik : y.k = w.k := by omega
  cases y
  cases w
  simp only at e h ik
  subst_vars
  have e' := Subtype.ext h
  subst_vars
  rfl

private lemma drawingTheNodeGraph_aux_label (t x y : Tok) (h : tAdj x y) (e : t.k = x.k) :
    armTag t y ∈ (routeOf x).2 := by
  rw [drawingTheNodeGraph_aux_tag, e, drawingTheNodeGraph_aux_route]
  apply Sym2.mem_iff.mpr
  rcases h with h | h
  · rw [← h.2.2, ite_eq_left (Nat.lt_succ_self _),h.1]
    exact Or.inl rfl
  rw [← h.2.2,ite_eq_right (by omega),h.2.1]
  exact Or.inr rfl

private lemma drawingTheNodeGraph_aux_readyAt (d : PlaneWall.Drawing Inc v P)
    (t : Tok) (ht : moving t) (p : Tok → ℂ)
    (orig : ∀ u w, p u = p w → basePt u = basePt w)
    (later : ∀ u w, basePt u = basePt w → t.k < u.k → p u = p w)
    (prev : ∀ u w, p u = p w → moving u → u.k < t.k → routeOf u = routeOf w) :
    drawingTheNodeGraph_aux_ready tAdj basePt routeOf (basePt t) p := by
  let N := drawingTheNodeGraph_aux_exits tAdj basePt routeOf (basePt t) p
  let W (z : ℂ) := ∃ x y : Tok, basePt t = basePt x ∧ tAdj x y ∧ p y = z
  let f (z : ℂ) := if h : W z then armTag t h.choose_spec.choose else t.u.val
  have val (x y) (e : basePt t = basePt x) (h : tAdj x y) : f (p y) = armTag t y := by
    have k : W (p y) := ⟨x,y,e,h,rfl⟩
    dsimp only [f]
    rw [dite_eq_left k]
    obtain ⟨a,b,c⟩ := k.choose_spec.choose_spec
    exact (drawingTheNodeGraph_aux_compare d t ht p orig later prev _ _ _ _ a b e h).mp c
  have inj : Set.InjOn f {z | W z} := by
    rintro _ ⟨x,y,e,h,rfl⟩ _ ⟨u,w,g,k,rfl⟩ eq
    rw [val x y e h, val u w g k] at eq
    exact (drawingTheNodeGraph_aux_compare d t ht p orig later prev _ _ _ _ e h g k).mpr eq
  have sub (i) : N i ⊆ {z | W z} := by
    rintro _ ⟨x,y,e,_,h,rfl⟩
    exact ⟨x,y,e.symm,h,rfl⟩
  have forward (x : Tok) (ex : basePt x = basePt t) : x.a.val.2.val ∈ f '' N (routeOf x) := by
    obtain ⟨m,eq,_⟩ := drawingTheNodeGraph_aux_coincide d _ _ ex.symm ht
    let y : Tok := ⟨x.a,x.u,x.mem,x.k+1,m,fun _ ↦ x.ne m⟩
    have h : tAdj x y := Or.inl ⟨rfl,rfl,rfl⟩
    exact ⟨p y,⟨x,y,ex,rfl,h,rfl⟩,by rw [val x y ex.symm h, drawingTheNodeGraph_aux_tag,
      ite_eq_left (show t.k < x.k+1 by omega)]⟩
  have pair (x : Tok) (ex : basePt x = basePt t) :
      f '' N (routeOf x) = {x.a.val.2.val,x.u.val} := by
    refine Set.Subset.antisymm ?_ (Set.insert_subset (forward x ex) (Set.singleton_subset_iff.mpr ?_))
    · rintro _ ⟨_,⟨u,y,e,q,k,rfl⟩,rfl⟩
      rw [val u y e.symm k]
      have g := drawingTheNodeGraph_aux_label t u y k
        (drawingTheNodeGraph_aux_coincide d _ _ e.symm ht).2.1
      rw [q] at g
      exact Sym2.mem_iff.mp g
    obtain ⟨m,eq,_⟩ := drawingTheNodeGraph_aux_coincide d _ _ ex.symm ht
    by_cases z : x.k = 0
    · let a : Arm := ⟨(x.a.val.1,x.u),x.mem⟩
      let w : Tok := ⟨a,x.a.val.2,x.a.property,0,Nat.zero_le _,fun _ ↦ (x.ne m).symm⟩
      have e : basePt w = basePt x := by
        change (P a).w 0 = (P x.a).w x.k
        rw [z,(drawingTheNodeGraph_aux_arc d a).2.1,(drawingTheNodeGraph_aux_arc d x.a).2.1]
      have q : routeOf x = routeOf w := Prod.ext rfl (Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩))
      rw [q]
      exact forward w (e.trans ex)
    let y : Tok := ⟨x.a,x.u,x.mem,x.k-1,(Nat.sub_le _ _).trans x.le,fun _ ↦ x.ne m⟩
    have h : tAdj x y := Or.inr ⟨rfl,rfl,Nat.sub_add_cancel (by omega)⟩
    exact ⟨p y,⟨x,y,ex,rfl,h,rfl⟩,by rw [val x y ex.symm h, drawingTheNodeGraph_aux_tag,
      ite_eq_right (show ¬t.k < x.k-1 by omega)]⟩
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨x,e,rfl⟩
    rw [← (inj.mono (sub (routeOf x))).ncard_image,pair x e]
    exact Set.ncard_pair (fun h ↦ x.ne (drawingTheNodeGraph_aux_coincide d _ _ e.symm ht).1
      (Subtype.ext h))
  · rintro _ ⟨x,e,rfl⟩ _ ⟨y,g,rfl⟩ eq
    have l := (drawingTheNodeGraph_aux_coincide d _ _ e.symm ht).2.2.1
    have r := (drawingTheNodeGraph_aux_coincide d _ _ g.symm ht).2.2.1
    refine Prod.ext (l.symm.trans r) ?_
    apply (Sym2.mem_and_mem_iff (show y.a.val.2.val ≠ y.u.val from fun h ↦
      y.ne (drawingTheNodeGraph_aux_coincide d _ _ g.symm ht).1 (Subtype.ext h))).mp
    have q := (pair y g).symm.trans ((congrArg (Set.image f) eq.symm).trans (pair x e))
    exact ⟨Sym2.mem_iff.mpr (q ▸ Set.mem_insert _ _ : y.a.val.2.val ∈ _),
      Sym2.mem_iff.mpr (show y.u.val ∈ ({x.a.val.2.val,x.u.val} : Set α) by rw [← q]; simp)⟩
  have fin := (drawingTheNodeGraph_aux_finite R).2.subset
    (show R.nd t.a.val.1 ⊆ R.nodes from Set.subset_iUnion _ _)
  refine (Set.ncard_le_ncard_of_injOn f ?_ (inj.mono (Set.iUnion₂_subset fun i _ ↦ sub i)) fin).trans
    (R.rural.small _)
  intro z hz
  obtain ⟨_,hz⟩ := Set.mem_iUnion.mp hz
  obtain ⟨⟨x,e,rfl⟩,h⟩ := Set.mem_iUnion.mp hz
  have mem := Set.mem_image_of_mem f h
  rw [pair x e] at mem
  rw [(drawingTheNodeGraph_aux_coincide d _ _ e.symm ht).2.2.1]
  exact mem.elim (fun q ↦ q.symm ▸ x.a.property) (fun q ↦ q.symm ▸ x.mem)

private lemma drawingTheNodeGraph_aux_meet {r : α → α → Prop}
    (sym : ∀ x y, r x y → r y x) {p : α → ℂ} (hp : drawingTheNodeGraph_aux_segments r p)
    (x y u w : α) (h : r x y) (k : r u w) (ne : s(p x,p y) ≠ s(p u,p w)) :
    segment ℝ (p x) (p y) ∩ segment ℝ (p u) (p w) ⊆ {p x,p y} ∩ {p u,p w} := by
  obtain ⟨adj,_,straight⟩ := drawingTheNodeGraph_aux_underlying sym hp
  apply straight.2.2 _ _ _ _ (adj _ _ h) (adj _ _ k)
  exact fun eq ↦ ne (congrArg (Sym2.map Subtype.val) eq)

private lemma drawingTheNodeGraph_aux_chain {n : ℕ} (hn : 0 < n) (q : Fin (n+1) ↪ ℂ)
    (cross : ∀ i j : Fin n, i < j → segment ℝ (q i.castSucc) (q i.succ) ∩
      segment ℝ (q j.castSucc) (q j.succ) =
        if i.val+1 = j.val then {q i.succ} else ∅) :
    ∃ g : Path (q 0) (q (Fin.last n)), Function.Injective g ∧
      Set.range g = ⋃ i : Fin n, segment ℝ (q i.castSucc) (q i.succ) := by
  let piece (i : Fin n) := segment ℝ (q i.castSucc) (q i.succ)
  have build (k : ℕ) (pos : 1 ≤ k) (le : k ≤ n) :
      ∃ g : Path (q 0) (q ⟨k,by omega⟩), Function.Injective g ∧
        Set.range g = ⋃ i : Fin n, ⋃ _ : i.val < k, piece i := by
    induction k, pos using Nat.le_induction with
    | base =>
      refine ⟨Path.segment _ _,Path.segment_injective_of_ne (q.injective.ne (by simp)),?_⟩
      rw [Path.range_segment]
      refine Set.Subset.antisymm (Set.subset_iUnion₂_of_subset ⟨0,hn⟩ (by simp) Set.Subset.rfl) ?_
      refine Set.iUnion₂_subset fun i hi ↦ ?_
      obtain rfl : i = ⟨0,hn⟩ := Fin.ext (by simp only; omega)
      exact Set.Subset.rfl
    | succ k pos ih =>
      obtain ⟨g,ig,rg⟩ := ih (by omega)
      let j : Fin n := ⟨k,le⟩
      let h := Path.segment (q j.castSucc) (q j.succ)
      have rh : Set.range h = piece j := Path.range_segment _ _
      refine ⟨g.trans h,drawingTheNodeGraph_aux_trans ig
        (Path.segment_injective_of_ne (q.injective.ne (show j.castSucc ≠ j.succ from
          fun e ↦ Nat.ne_of_lt (Nat.lt_succ_self j.val) (congrArg Fin.val e)))) ?_,?_⟩
      · rw [rg,rh]
        rintro z ⟨hz,hw⟩
        obtain ⟨i,hi,hm⟩ := Set.mem_iUnion₂.mp hz
        have e : z ∈ piece i ∩ piece j := ⟨hm,hw⟩
        unfold piece at e
        rw [cross i j (by exact hi)] at e
        split at e
        · exact (Set.mem_singleton_iff.mp e).trans (congrArg q (Fin.ext (by assumption)))
        exact e.elim
      rw [Path.trans_range,rg,rh]
      ext z
      simp only [Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (⟨i,l,m⟩ | m)
        · exact ⟨i,by omega,m⟩
        exact ⟨j,Nat.lt_succ_self k,m⟩
      rintro ⟨i,l,m⟩
      rcases (Nat.le_of_lt_succ l).eq_or_lt with e | e
      · exact Or.inr ((show i = j from Fin.ext e) ▸ m)
      exact Or.inl ⟨i,e,m⟩
  obtain ⟨g,ig,rg⟩ := build n hn le_rfl
  exact ⟨g,ig,by simpa [piece] using rg⟩

private def drawingTheNodeGraph_aux_parts {m : ℕ} (a : Fin (m+1) → ℂ) (z : Sym2 ℂ) :=
  ∃ i : Fin m, s(a i.castSucc,a i.succ) = z

private lemma drawingTheNodeGraph_aux_glue {m n : ℕ}
    (a : Fin (m+1) → ℂ) (b : Fin (n+1) → ℂ)
    (ia : Function.Injective a) (ib : Function.Injective b) (start : a 0 = b 0)
    (sep : ∀ i j, a i = b j → i = 0 ∧ j = 0) :
    ∃ q : Fin (m+n+1) ↪ ℂ, q 0 = a (Fin.last m) ∧ q (Fin.last (m+n)) = b (Fin.last n) ∧
      ∀ z, drawingTheNodeGraph_aux_parts q z ↔
        drawingTheNodeGraph_aux_parts a z ∨ drawingTheNodeGraph_aux_parts b z := by
  let f (i : Fin (m+n+1)) := if h : i.val ≤ m then a ⟨m-i.val,by omega⟩
    else b ⟨i.val-m,by omega⟩
  have left (i : Fin (m+n+1)) (hi : i.val ≤ m) : f i = a ⟨m-i.val,by omega⟩ := dite_eq_left hi
  have right (i : Fin (m+n+1)) (hi : m ≤ i.val) : f i = b ⟨i.val-m,by omega⟩ := by
    unfold f
    split
    · exact (congrArg a (show (⟨m-i.val,by omega⟩ : Fin (m+1)) = 0 from Fin.ext (by simp; omega))).trans
        (start.trans (congrArg b (Fin.ext (by simp; omega))))
    rfl
  have inj : Function.Injective f := by
    intro i j e
    unfold f at e
    split_ifs at e
    · have := congrArg Fin.val (ia e)
      dsimp at this
      omega
    · have := congrArg Fin.val (sep _ _ e).2
      simp only [Fin.val_zero] at this
      omega
    · have := congrArg Fin.val (sep _ _ e.symm).2
      simp only [Fin.val_zero] at this
      omega
    have := congrArg Fin.val (ib e)
    dsimp at this
    omega
  refine ⟨⟨f,inj⟩,left 0 (Nat.zero_le _), (right (Fin.last (m+n)) (by simp)).trans (congrArg b
    (Fin.ext (by simp))), ?_⟩
  intro z
  change (∃ i : Fin (m+n), s(f i.castSucc,f i.succ) = z) ↔ _
  constructor
  · rintro ⟨i,rfl⟩
    by_cases h : i.val < m
    · rw [left _ (by simp only [Fin.val_castSucc]; omega),left _ (by simp only [Fin.val_succ]; omega)]
      refine Or.inl ⟨⟨m-i.val-1,by omega⟩, Sym2.eq_iff.mpr (Or.inr ⟨?_,?_⟩)⟩ <;>
        apply congrArg a <;> apply Fin.ext <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
    rw [right _ (by simp only [Fin.val_castSucc]; omega),right _ (by simp only [Fin.val_succ]; omega)]
    refine Or.inr ⟨⟨i.val-m,by omega⟩,Sym2.eq_iff.mpr (Or.inl ⟨?_,?_⟩)⟩ <;>
      apply congrArg b <;> apply Fin.ext <;> simp only [Fin.val_castSucc, Fin.val_succ]; omega
  rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
  · refine ⟨⟨m-i.val-1,by omega⟩,?_⟩
    rw [left _ (by simp; omega),left _ (by simp; omega)]
    refine Sym2.eq_iff.mpr (Or.inr ⟨?_,?_⟩) <;>
      apply congrArg a <;> apply Fin.ext <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
  refine ⟨⟨m+i.val,by omega⟩,?_⟩
  rw [right _ (by simp),right _ (by simp; omega)]
  refine Sym2.eq_iff.mpr (Or.inl ⟨?_,?_⟩) <;>
    apply congrArg b <;> apply Fin.ext <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega

private def drawingTheNodeGraph_aux_marks (p : Tok → ℂ) : Prop :=
  ∀ x y, p x = p y ↔ basePt x = basePt y ∧ (moving x → routeOf x = routeOf y)

private def drawingTheNodeGraph_aux_trace (p : Tok → ℂ) (e : NodeEdge α ι) (z : Sym2 ℂ) :=
  ∃ x y, stepTo x y ∧ routeOf x = e ∧ s(p x,p y) = z

private lemma drawingTheNodeGraph_aux_points (d : PlaneWall.Drawing Inc v P)
    {p : Tok → ℂ} (eq : drawingTheNodeGraph_aux_marks p) :
    ∃ pt : α → ℂ, Set.InjOn pt R.nodes ∧
      (∀ t : Tok, ¬moving t → p t = pt t.a.val.2.val) ∧
      ∀ x ∈ R.nodes, ∀ t, pt x = p t → ¬moving t ∧ t.a.val.2.val = x := by
  have ex (x : ↥R.nodes) : ∃ t : Tok, ¬moving t ∧ t.a.val.2 = x := by
    obtain ⟨A,h⟩ := Set.mem_iUnion.mp x.property
    let a : Arm := ⟨(A,x),h⟩
    exact ⟨⟨a,x,h,(P a).n,le_rfl,fun lt ↦ (lt.ne rfl).elim⟩,lt_irrefl _,rfl⟩
  choose T ht hT using ex
  let pt (x : α) := if h : x ∈ R.nodes then p (T ⟨x,h⟩) else 0
  have last (x y : Tok) (hx : ¬moving x) (hy : ¬moving y) :
      p x = p y ↔ x.a.val.2 = y.a.val.2 := by
    simp [eq x y, hx, drawingTheNodeGraph_aux_endpoint d _ hx,
      drawingTheNodeGraph_aux_endpoint d _ hy,d.1.1.eq_iff]
  refine ⟨pt,?_,?_,?_⟩
  · intro x hx y hy e
    simpa [pt,hx,hy,last _ _ (ht _) (ht _),hT] using e
  · intro t h
    rw [show pt t.a.val.2.val = p (T t.a.val.2) from dite_eq_left t.a.val.2.property,
      last _ _ h (ht _),hT]
  intro x hx t e
  change (if h : x ∈ R.nodes then p (T ⟨x,h⟩) else 0) = p t at e
  rw [dite_eq_left hx] at e
  have n : ¬moving t := fun h ↦ ht _
    (drawingTheNodeGraph_aux_coincide d _ _ ((eq _ _).mp e.symm).1 h).1
  exact ⟨n,congrArg Subtype.val (((last _ _ n (ht _)).mp e.symm).trans (hT _))⟩

private lemma drawingTheNodeGraph_aux_traced (d : PlaneWall.Drawing Inc v P)
    {p : Tok → ℂ} (eq : drawingTheNodeGraph_aux_marks p)
    {pt : α → ℂ} (last : ∀ t : Tok, ¬moving t → p t = pt t.a.val.2.val)
    (e x y) (he : R.nodeGraph.IsLink e x y) :
    ∃ (n : ℕ) (q : Fin (n+1) ↪ ℂ), 1 ≤ n ∧ q 0 = pt x ∧ q (Fin.last n) = pt y ∧
      ∀ z, drawingTheNodeGraph_aux_parts q z ↔ drawingTheNodeGraph_aux_trace p e z := by
  obtain ⟨hx,hy,⟨ne,ends⟩,ee⟩ := he
  change e.2 = s(x,y) at ee
  rw [ee] at ne ends
  have xy : x ≠ y := fun h ↦ ne (by subst y; simp)
  let a : Arm := ⟨(e.1,⟨x,hx⟩),ends x (by simp)⟩
  let b : Arm := ⟨(e.1,⟨y,hy⟩),ends y (by simp)⟩
  let L (i : Fin ((P a).n+1)) : Tok :=
    ⟨a,b.val.2,b.property,i.val,Nat.le_of_lt_succ i.isLt,fun _ h ↦ xy (congrArg Subtype.val h)⟩
  let H (i : Fin ((P b).n+1)) : Tok :=
    ⟨b,a.val.2,a.property,i.val,Nat.le_of_lt_succ i.isLt,fun _ h ↦ xy (congrArg Subtype.val h.symm)⟩
  have l (i) : routeOf (L i) = e := Prod.ext rfl ee.symm
  have r (i) : routeOf (H i) = e := Prod.ext rfl (Sym2.eq_swap.trans ee.symm)
  have li : Function.Injective (p ∘ L) := fun i j h ↦ Fin.ext
    (drawingTheNodeGraph_aux_bends (drawingTheNodeGraph_aux_arc d a) (L i).le (L j).le
      ((eq _ _).mp h).1)
  have ri : Function.Injective (p ∘ H) := fun i j h ↦ Fin.ext
    (drawingTheNodeGraph_aux_bends (drawingTheNodeGraph_aux_arc d b) (H i).le (H j).le
      ((eq _ _).mp h).1)
  have start : p (L 0) = p (H 0) := by
    refine (eq _ _).mpr ⟨?_,fun _ ↦ (l _).trans (r _).symm⟩
    exact (drawingTheNodeGraph_aux_arc d a).2.1.trans (drawingTheNodeGraph_aux_arc d b).2.1.symm
  have sep (i j) (h : p (L i) = p (H j)) : i = 0 ∧ j = 0 := by
    have eqb := ((eq _ _).mp h).1
    have e₁ : (L i).k = 0 := by
      by_contra hn
      exact xy (congrArg Subtype.val (drawingTheNodeGraph_aux_positive d _ _ eqb hn))
    have e₂ : (H j).k = 0 := by
      by_contra hn
      exact xy (congrArg Subtype.val (drawingTheNodeGraph_aux_positive d _ _ eqb.symm hn).symm)
    exact ⟨Fin.ext e₁,Fin.ext e₂⟩
  obtain ⟨q,q₀,q₁,parts⟩ := drawingTheNodeGraph_aux_glue _ _ li ri start sep
  refine ⟨_,q,(drawingTheNodeGraph_aux_arc d a).1.trans (Nat.le_add_right _ _),
    q₀.trans (last _ (lt_irrefl _)),q₁.trans (last _ (lt_irrefl _)),?_⟩
  intro z
  rw [parts]
  constructor
  · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨L i.castSucc,L i.succ,⟨rfl,rfl,rfl⟩,l _,rfl⟩
    exact ⟨H i.castSucc,H i.succ,⟨rfl,rfl,rfl⟩,r _,rfl⟩
  rintro ⟨s,t,k,hs,rfl⟩
  obtain ⟨m,w,c⟩ := drawingTheNodeGraph_aux_step _ _ k
  have heq : s.a.val.1 = e.1 := congrArg Prod.fst hs
  have heq' : s(s.a.val.2.val,s.u.val) = s(x,y) := (congrArg Prod.snd hs).trans ee
  rcases Sym2.eq_iff.mp heq' with h | h
  · have E : s.a = a := Subtype.ext (Prod.ext heq (Subtype.ext h.1))
    let i : Fin (P a).n := ⟨s.k,by rw [← E]; exact m⟩
    refine Or.inl ⟨i,congrArg₂ Sym2.mk ?_ ?_⟩
    · apply (eq _ _).mpr
      exact ⟨show (P a).w s.k = (P s.a).w s.k by rw [E],fun _ ↦ (l _).trans hs.symm⟩
    apply (eq _ _).mpr
    exact ⟨show (P a).w (s.k+1) = basePt t by rw [w,E],fun _ ↦ (l _).trans (hs.symm.trans c)⟩
  have E : s.a = b := Subtype.ext (Prod.ext heq (Subtype.ext h.1))
  let i : Fin (P b).n := ⟨s.k,by rw [← E]; exact m⟩
  refine Or.inr ⟨i,congrArg₂ Sym2.mk ?_ ?_⟩
  · apply (eq _ _).mpr
    exact ⟨show (P b).w s.k = (P s.a).w s.k by rw [E],fun _ ↦ (r _).trans hs.symm⟩
  apply (eq _ _).mpr
  exact ⟨show (P b).w (s.k+1) = basePt t by rw [w,E],fun _ ↦ (r _).trans (hs.symm.trans c)⟩

private def drawingTheNodeGraph_aux_line : Sym2 ℂ → Set ℂ :=
  Sym2.lift ⟨segment ℝ, segment_symm ℝ⟩

private def drawingTheNodeGraph_aux_edge (p : Tok → ℂ) (e : NodeEdge α ι) : Set ℂ :=
  ⋃ z, ⋃ _ : drawingTheNodeGraph_aux_trace p e z, drawingTheNodeGraph_aux_line z

private lemma drawingTheNodeGraph_aux_realize {p : Tok → ℂ} (e : NodeEdge α ι) {a b : ℂ}
    (h : drawingTheNodeGraph_aux_trace p e s(a,b)) :
    ∃ x y : Tok, tAdj x y ∧ p x = a ∧ p y = b := by
  obtain ⟨x,y,h,_,eq⟩ := h
  rcases Sym2.eq_iff.mp eq with l | l
  · exact ⟨x,y,Or.inl h,l⟩
  exact ⟨y,x,Or.inr h,l.2,l.1⟩

private lemma drawingTheNodeGraph_aux_shape (d : PlaneWall.Drawing Inc v P)
    {p : Tok → ℂ} (eq : drawingTheNodeGraph_aux_marks p)
    (valid : drawingTheNodeGraph_aux_segments tAdj p)
    {pt : α → ℂ} (last : ∀ t : Tok, ¬moving t → p t = pt t.a.val.2.val)
    (e x y) (he : R.nodeGraph.IsLink e x y) :
    ∃ (n : ℕ) (q : Fin (n+1) ↪ ℂ), 1 ≤ n ∧ q 0 = pt x ∧ q (Fin.last n) = pt y ∧
      drawingTheNodeGraph_aux_edge p e = (⋃ i : Fin n, segment ℝ (q i.castSucc) (q i.succ)) ∧
      ∀ i j : Fin n, i < j → segment ℝ (q i.castSucc) (q i.succ) ∩
        segment ℝ (q j.castSucc) (q j.succ) =
          if i.val+1 = j.val then {q i.succ} else ∅ := by
  obtain ⟨n,q,hn,qa,qb,parts⟩ := drawingTheNodeGraph_aux_traced d eq last _ _ _ he
  have go (i : Fin n) := (parts s(q i.castSucc,q i.succ)).mp ⟨i,rfl⟩
  refine ⟨n,q,hn,qa,qb,?_,?_⟩
  · ext z
    simp only [drawingTheNodeGraph_aux_edge,Set.mem_iUnion]
    constructor
    · rintro ⟨s,h,hz⟩
      obtain ⟨i,rfl⟩ := (parts s).mpr h
      exact ⟨i,hz⟩
    rintro ⟨i,hz⟩
    exact ⟨_,go i,hz⟩
  intro i j lt
  obtain ⟨a,b,h,ha,hb⟩ := drawingTheNodeGraph_aux_realize e (go i)
  obtain ⟨u,w,k,hu,hw⟩ := drawingTheNodeGraph_aux_realize e (go j)
  have ne : s(p a,p b) ≠ s(p u,p w) := by
    rw [ha,hb,hu,hw,Ne,Sym2.eq_iff]
    simp only [q.injective.eq_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    omega
  have meet := drawingTheNodeGraph_aux_meet (fun _ _ h ↦ Or.symm h) valid _ _ _ _ h k ne
  rw [ha,hb,hu,hw] at meet
  refine Set.Subset.antisymm (meet.trans ?_) ?_
  · rintro z ⟨l,m⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at l m
    rcases l with rfl | rfl <;> rcases m with h | h <;>
      simp only [q.injective.eq_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h
    all_goals try omega
    simp [h]
  split
  · rename_i e
    refine Set.singleton_subset_iff.mpr ⟨right_mem_segment _ _ _,?_⟩
    rw [show i.succ = j.castSucc from Fin.ext e]
    exact left_mem_segment _ _ _
  exact Set.empty_subset _

private lemma drawingTheNodeGraph_aux_finish (d : PlaneWall.Drawing Inc v P) :
    ∃ D : Drawing R.nodeGraph, D.Polygonal := by
  have sym : ∀ x y, tAdj x y → tAdj y x := fun _ _ h ↦ Or.symm h
  let _ := drawingTheNodeGraph_aux_finTok R P
  obtain ⟨p,hp,eq⟩ := drawingTheNodeGraph_aux_unfold sym basePt routeOf
    (drawingTheNodeGraph_aux_valid d) moving (fun x ↦ x.k)
    (fun x y h k ↦ have g := drawingTheNodeGraph_aux_coincide d x y h k; ⟨g.1,g.2.1⟩)
    (fun t ht p a _ b c ↦ drawingTheNodeGraph_aux_readyAt d t ht p a b c)
  obtain ⟨pt,inj,last,only⟩ := drawingTheNodeGraph_aux_points d eq
  have shape := drawingTheNodeGraph_aux_shape d eq hp last
  let edge := drawingTheNodeGraph_aux_edge p
  have piece (e) (z) (h : z ∈ edge e) :
      ∃ x y, stepTo x y ∧ routeOf x = e ∧ z ∈ segment ℝ (p x) (p y) := by
    obtain ⟨_,⟨x,y,k,h,rfl⟩,hz⟩ := Set.mem_iUnion₂.mp h
    exact ⟨x,y,k,h,hz⟩
  have avoid (e) (he : e ∈ R.nodeGraph.edgeSet) (x) (hx : x ∈ R.nodes)
      (hz : pt x ∈ edge e) : R.nodeGraph.Inc e x := by
    obtain ⟨a,b,k,h,l⟩ := piece _ _ hz
    obtain ⟨A,hA⟩ := Set.mem_iUnion.mp hx
    let u : Arm := ⟨(A,⟨x,hx⟩),hA⟩
    let t : Tok := ⟨u,u.val.2,hA,(P u).n,le_rfl,fun lt ↦ (lt.ne rfl).elim⟩
    have e₀ : p t = pt x := last t (lt_irrefl _)
    rw [← e₀] at l
    rcases hp.2.1 _ _ (Or.inl k) t l with m | m
    · exact ((only x hx _ (e₀.symm.trans m)).1 (drawingTheNodeGraph_aux_step _ _ k).1).elim
    have xe := (only x hx _ (e₀.symm.trans m)).2
    obtain ⟨w,z,g⟩ := Graph.exists_isLink_of_mem_edgeSet he
    have ex : e.2 = s(x,b.u.val) := by
      rw [← h, drawingTheNodeGraph_aux_route,k.1,k.2.1,xe]
    rcases Sym2.eq_iff.mp (ex.symm.trans g.2.2.2) with eq | eq
    · exact eq.1.symm ▸ g.inc_left
    exact eq.1.symm ▸ g.inc_right
  have meet (e) (he : e ∈ R.nodeGraph.edgeSet) (f) (hf : f ∈ R.nodeGraph.edgeSet)
      (ne : e ≠ f) (z) (hz : z ∈ edge e ∩ edge f) :
      ∃ x, R.nodeGraph.Inc e x ∧ R.nodeGraph.Inc f x ∧ pt x = z := by
    obtain ⟨x,y,k,h,l⟩ := piece _ _ hz.1
    obtain ⟨u,w,m,g,b⟩ := piece _ _ hz.2
    have no (i j : Tok) (a : routeOf i = e) (c : routeOf j = f)
        (mi : moving i) : p i ≠ p j :=
      fun s ↦ ne (a.symm.trans ((((eq _ _).mp s).2 mi).trans c))
    have a := no x u h g (drawingTheNodeGraph_aux_step _ _ k).1
    have c := no x w h ((drawingTheNodeGraph_aux_step _ _ m).2.2.symm.trans g)
      (drawingTheNodeGraph_aux_step _ _ k).1
    have q := drawingTheNodeGraph_aux_meet sym hp x y u w (Or.inl k) (Or.inl m)
      (fun h ↦ (Sym2.eq_iff.mp h).elim (fun e ↦ a e.1) (fun e ↦ c e.1)) ⟨l,b⟩
    simp only [Set.mem_inter_iff, Set.mem_insert_iff,Set.mem_singleton_iff] at q
    have e₀ : z = p y := q.1.resolve_left (fun e ↦ q.2.elim
      (fun l ↦ a (e.symm.trans l)) (fun l ↦ c (e.symm.trans l)))
    have n : ¬moving y := fun hy ↦ q.2.elim
      (fun l ↦ no y u ((drawingTheNodeGraph_aux_step _ _ k).2.2.symm.trans h) g hy (e₀.symm.trans l))
      (fun l ↦ no y w ((drawingTheNodeGraph_aux_step _ _ k).2.2.symm.trans h)
        ((drawingTheNodeGraph_aux_step _ _ m).2.2.symm.trans g) hy (e₀.symm.trans l))
    have qz := (e₀.trans (last _ n)).symm
    exact ⟨_,avoid e he _ y.a.val.2.property (qz.symm ▸ hz.1),
      avoid f hf _ y.a.val.2.property (qz.symm ▸ hz.2),qz⟩
  refine ⟨⟨pt,edge,inj,?_,avoid,meet⟩,shape⟩
  intro e x y h
  obtain ⟨n,q,hn,a,b,c,k⟩ := shape _ _ _ h
  obtain ⟨g,ig,rg⟩ := drawingTheNodeGraph_aux_chain hn q k
  rw [← a,← b]
  exact ⟨g,ig,rg.trans c.symm⟩

end

/-- Lemma D.21 (Drawing the node graph). For the fixed rural compass with an apex,
the node graph admits a polygonal drawing in the plane. -/
theorem drawingTheNodeGraph (R : RuralCompass α β ι) :
    ∃ D : Drawing R.nodeGraph, D.Polygonal := by
  obtain ⟨fi,fn⟩ := drawingTheNodeGraph_aux_finite R
  let _ := Fintype.ofFinite ι
  let _ := fn.fintype
  obtain ⟨v,C,h⟩ := drawingTheNodeGraph_aux_top R
  obtain ⟨v',P,d⟩ := straightenDrawing _ (Homeomorph.refl _) v C h
  exact drawingTheNodeGraph_aux_finish d

end GroupOptimization.DeltaModularIP
end
