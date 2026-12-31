import GeneralDeltaIP.BoardMesh.Sheet
import GeneralDeltaIP.FlowEqualityGeometry.Track

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

open FenceClosure

variable {s : ℕ} {wrap : Bool}

abbrev Grid (s : ℕ) (wrap : Bool) := FenceClosure.Board (2*s) s (fun _ ↦ True) (fun j k ↦ wrap ∧ j = k)

abbrev Loc (s : ℕ) := Fin (2*s) × Fin s

def Anchors (f : I → Dart V) (R : Finset V) (l : ℕ) (root : Loc s → State V) :=
  ∀ X : Finset V, X.card ≤ l → ∀ T, Hub f (R \ X) T →
    (univ.filter fun j ↦ ∃ i, root (i,j) ∉ T).card ≤ 78*X.card

def Picture (f : I → Dart V) (R : Finset V) (l s : ℕ) (wrap : Bool) : Prop :=
  ∃ D ≤ inside f R, ∃ N : InModel D (Grid s wrap),
    Anchors f R l N.root ∧ ∀ i j, ∀ x ∈ N.bag i, ∀ y ∈ N.bag j, x.1 = y.1 → x = y

structure Deck (f : I → Dart V) (γ : I → G) (R : Finset V) (l s : ℕ) (wrap : Bool) where
  root : Loc s → State V
  row : V → ℕ
  col : V → ℕ
  mem : ∀ i, (root i).1 ∈ R
  row_root : ∀ i, row (root i).1 = i.1.val
  col_root : ∀ i, col (root i).1 = i.2.val
  anchor : Anchors f R l root
  step : ∀ i j, (Grid s wrap).Adj i j →
    ∃ g, Track f γ {v | v ∈ R ∧ row v = j.1.val ∧ col v = j.2.val} (root i) (root j) g

theorem deck [Fintype V] (γ : I → G) (pos : 2 ≤ s) (pic : Picture f R l s wrap) :
    Nonempty (Deck f γ R l s wrap) := by
  obtain ⟨D,sub,N,anchor,sheet⟩ := pic
  have le {i j} (e : (Grid s wrap).Adj i j) :
      i ≠ j ∧ Track.Direct f (N.bag j) (N.root i) (N.root j) := by
    constructor
    · rintro rfl
      rcases e with ⟨_,e⟩ | ⟨_,_,⟨_,e⟩|⟨_,e⟩⟩ | ⟨e,k,_⟩ <;> omega
    have lift {x y} (p : Route D (N.bag j) x y) : Track.Direct f (N.bag j) x y := by
      induction p with
      | refl => exact .refl
      | tail _ h ih => exact ih.tail ⟨(sub h.1).2.2,h.2⟩
    exact lift (N.route e)
  have mem (i : Loc s) : (N.root i).1 ∈ R := by
    have ends {x y} {A : Set (State V)} (p : Route D A x y) (ne : x ≠ y) : x.1 ∈ R ∧ y.1 ∈ R := by
      constructor
      · rcases p.cases_head with eq|⟨_,a,_⟩
        · contradiction
        exact (sub a.1).1
      cases p with
      | refl => contradiction
      | tail _ h => exact (sub h.1).2.1
    by_cases h : i.1.val + 1 < 2*s
    · let j : Loc s := (⟨_,h⟩,i.2)
      have e : (Grid s wrap).Adj i j := .inl ⟨rfl,rfl⟩
      exact (ends (N.route e) (N.root_injective.ne (le e).1)).1
    let j : Loc s := (⟨i.1.val-1,by omega⟩,i.2)
    have e : (Grid s wrap).Adj j i := .inl ⟨rfl,by dsimp [j]; omega⟩
    exact (ends (N.route e) (N.root_injective.ne (le e).1)).2
  let tag (v : V) : Loc s := if h : ∃ j, v ∈ Prod.fst '' N.bag j then h.choose
    else (⟨0,by omega⟩,⟨0,by omega⟩)
  have key {i} {v} (hit : v ∈ Prod.fst '' N.bag i) : tag v = i := by
    have yes : ∃ j, v ∈ Prod.fst '' N.bag j := ⟨i,hit⟩
    rw [show tag v = yes.choose by simp only [tag,dite_eq_left yes]]
    obtain ⟨x,hx,a⟩ := yes.choose_spec
    obtain ⟨y,hy,b⟩ := hit
    exact N.unique hx ((sheet _ _ x hx y hy (a.trans b.symm)).symm ▸ hy)
  have atRoot (i) : tag (N.root i).1 = i := key ⟨_,N.mem i,rfl⟩
  refine ⟨N.root,fun v ↦ (tag v).1.val,fun v ↦ (tag v).2.val,mem,
    fun i ↦ by rw [atRoot],fun i ↦ by rw [atRoot],anchor,fun i j e ↦ ?_⟩
  obtain ⟨ne,_⟩ := le e
  have safe : (N.root i).1 ∉ Prod.fst '' N.bag j :=
    fun h ↦ ne ((atRoot i).symm.trans (key h))
  have shrink {x y} (p : Route D (N.bag j) x y) :
      Track.Direct f {v | v ∈ N.bag j ∧ v.1 ∈ R} x y := by
    induction p with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail ⟨(sub h.1).2.2,h.2,(sub h.1).2.1⟩
  obtain ⟨g,t⟩ := Track.of_direct (S := {v | v ∈ N.bag j ∧ v.1 ∈ R}) (x := N.root i) (y := N.root j) γ (Set.toFinite _)
    (fun x hx y hy h ↦ sheet _ _ x hx.1 y hy.1 h)
    (fun h ↦ safe (Set.image_mono (show {v | v ∈ N.bag j ∧ v.1 ∈ R} ⊆ N.bag j from fun _ k ↦ k.1) h)) ⟨N.mem j,mem j⟩ (shrink (N.route e))
  refine ⟨g,t.mono ?_⟩
  rintro _ ⟨v,hv,rfl⟩
  have eq : tag v.1 = j := key ⟨v,hv.1,rfl⟩
  exact ⟨hv.2,by rw [eq],by rw [eq]⟩

theorem picture (hs : 2 ≤ s) (p : HubBoard f R l 78 s) : Picture f R l s false := by
  obtain ⟨D,sub,⟨A,free,sheet⟩,F,anc⟩ := p
  obtain ⟨N,root,cover⟩ := meshModel F
  let M : InModel D (Grid s false) :=
    ⟨N.bag,N.root,N.mem,N.unique,by
      intro i j h
      apply N.route
      rcases h with a|b|⟨_,_,absurd,_⟩
      · exact .inl a
      · exact .inr (.inl b)
      contradiction⟩
  refine ⟨D,sub,M,?_,?_⟩
  · intro X sz T hub
    apply le_trans (card_le_card _) (anc _ sz T hub)
    intro j hj
    obtain ⟨i,ne⟩ := (mem_filter.mp hj).2
    have mem : N.root (i,j) ∈ (F.cols.paths j).verts := by
      rw [root]
      exact (F.onCol i j).sublist.subset (List.getLast_mem _)
    exact mem_filter.mpr ⟨mem_univ _,_,mem,ne⟩
  intro i j x hx y hy eq
  have a := Mesh.on_sheet sheet hs F x (cover i x hx)
  have b := Mesh.on_sheet sheet hs F y (cover j y hy)
  exact (mate_cases eq).resolve_right (fun e ↦ free _ b (e ▸ a))

end GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry
