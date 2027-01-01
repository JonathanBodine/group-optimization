import GeneralDeltaIP.AstraWalks.Quarter
import GeneralDeltaIP.AstraWalks.Horizontals
import GeneralDeltaIP.SideCount.Results

/-! # A rectangle of contacts in one sheet supplies actual terminal paths -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts

open GeneralDeltaIP.Flow DirectedPaths Finset FenceClosure FenceTraversals Marks
open scoped Classical

variable {V I : Type} {f : I → Dart V} {X A : Finset V} {x y z : State V}
  {Ω : Finset V → Finset (State V)} {S : Finset (State V)} {L : List (State V)}
  {d q n F : ℕ} {D H : Digraph (State V)} {r b k w s m : ℕ} {P : Linkage D n} {Q : Linkage D r}

open LinkageWall
open private Flow.pull_indices from GeneralDeltaIP.CommonSide.Results
variable {B : Linkage D m} {u : State V → ℤ} {a l z N : ℕ}

private theorem clipped {C : Linkage D a} {E : Linkage D l} {Z : Set (State V)}
    (p : OnSide P Z C) (q : OnSide Q Z E) (pos : 0 < z) (many : N < r)
    (U : Finset (Fin n)) (card : U.card = z)
    (meet : ∀ i ∈ U, ∀ j, ∃ x ∈ (P.paths i).verts, x ∈ (Q.paths j).verts ∧ x ∈ Z) :
    CommonContacts C E z N := by
  obtain ⟨i₀,hi₀⟩ : U.Nonempty := card_pos.mp (card.symm ▸ pos)
  let j₀ : Fin r := ⟨0,by omega⟩
  obtain ⟨e,left,pe⟩ := p
  obtain ⟨g,right,qf⟩ := q
  obtain ⟨T,ht,ti⟩ := Flow.pull_indices e U (by
    intro i hi
    obtain ⟨x,hx,_,ax⟩ := meet i hi j₀
    exact pe i ⟨x,hx,ax⟩)
  obtain ⟨W,hw,_⟩ := Flow.pull_indices g univ (by
    intro j _
    obtain ⟨x,_,hx,ax⟩ := meet i₀ hi₀ j
    exact qf j ⟨x,hx,ax⟩)
  refine ⟨T,W,ht.trans card,by simpa [hw] using many.le,?_⟩
  intro i hi j _
  obtain ⟨x,hx,hy,ax⟩ := meet _ (ti i hi) (g j)
  exact ⟨x,(left i x).mpr ⟨hx,ax⟩,(right j x).mpr ⟨hy,ax⟩⟩

theorem rectangle [Fintype V] {r₀ b₀ k w : ℕ}
    (par : Adequate r₀ b₀ k w) (le : D ≤ directed f)
    (t : Timed B.arcGraph u P) (hn : 1 ≤ n)
    (ref : References f A Q) (e : Fin r ↪ Fin m)
    (eq : Q = Tracks.pick B e)
    (d : Bool) (J : Finset (Fin r))
    (clean : ∀ j ∈ J, ∀ x ∈ (Q.paths j).verts, tin u x ≤ 0 → 0 ≤ tout u x → ¬ tin u x < tout u x)
    (U : Finset (Fin n)) (card : U.card = horizontals r₀ b₀ k w)
    (many : budget r₀ b₀ k w n < J.card)
    (hit : ∀ j ∈ J, U ⊆ touches P B u d (e j)) :
    Rungs f A D r₀ b₀ 6 := by
  subst Q
  let Z := side u d
  let E := (J.orderEmbOfFin rfl).toEmbedding
  let R := Tracks.pick B (E.trans e)
  have quiet : Tracks.Clean R u := by
    rintro x ⟨j,hj⟩
    exact clean (E j) (J.orderEmbOfFin_mem rfl j) _ hj
  obtain ⟨a,C,p,hp⟩ := cutP t d
  obtain ⟨l,G,q,hq⟩ := Tracks.cut_clean quiet t (Tracks.pick_arcs B _) d
  have low : G.arcGraph ≤ B.arcGraph := by
    rw [hq]
    exact fun _ _ h ↦ Tracks.pick_arcs B _ h.1
  obtain ⟨pos,_,upper⟩ := counts par n
  have contacts := clipped p q pos (upper.trans_lt many) U card
    (fun i hi j ↦ (mem_filter.mp (hit (E j) (J.orderEmbOfFin_mem rfl j) hi)).2)
  obtain ⟨p₀,pm,_⟩ := p
  obtain ⟨q₀,qm,_⟩ := q
  have cert := dates t C G hp low (fun i ↦ ⟨p₀ i,fun x h ↦ ((pm i x).mp h).1⟩)
    (q₀.trans (E.trans e)) (fun i x h ↦ ((qm i x).mp h).1)
  have ci : ∀ x, C.UsesVertex x → x ∈ Z := fun x ⟨i,m⟩ ↦ ((pm i x).mp m).2
  have gi : ∀ x, G.UsesVertex x → x ∈ Z := fun x ⟨i,m⟩ ↦ ((qm i x).mp m).2
  have hw := par.hw
  obtain ⟨T⟩ := choosePaths k (reserve r₀ b₀ w) par.hk
    (by unfold reserve; omega) _ hn cert ci gi contacts
  obtain ⟨F,g,j,Y,W,inF,inW,ends⟩ := bridges (n := size r₀ b₀) (w := w) T (par.fence _ _)
  apply shrink (s := size r₀ b₀) (by unfold size; omega) (by unfold size; omega)
  refine ⟨F,fun x h m ↦ sheet t d x (inF _ h) (inF _ m),?_⟩
  apply attach le ref F (g.trans (q₀.trans E)) (j.trans (q₀.trans E)) Y W
    (simple (sheet t d) Y (fun x hx ↦ inW x (.inl hx)))
    (simple (sheet t d) W (fun x hx ↦ inW x (.inr hx)))
  intro i
  obtain ⟨l₁,l₂,l₃,l₄⟩ := ends i
  exact ⟨l₁,((qm _ _).mp l₂).1,l₃,((qm _ _).mp l₄).1⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts
