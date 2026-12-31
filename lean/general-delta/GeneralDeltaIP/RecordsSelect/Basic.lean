import GeneralDeltaChallenges.RecordsChoose

/-! # Passing to ordered subsequences of both lists -/

namespace GroupOptimization.GeneralDeltaIP.Records

open Function

private theorem shrinkInj {I J : Type} {m t : ℕ} {p : Fin m → I → J}
    (h : Injective (uncurry p)) (e : Fin t ↪o Fin m) :
    Injective (uncurry (p ∘ e)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  have both := h (a₁ := (e i,a)) (a₂ := (e j,b)) eq
  exact Prod.ext (e.injective (congrArg Prod.fst both)) (congrArg (@Prod.snd (Fin m) I) both)

theorem shrink : Shrink := by
  intro J n h m l t P f g e d
  let a : First P h t := {
    row := f.row ∘ e
    col := f.col ∘ e
    above := f.above
    below := f.below
    rows := shrinkInj f.rows e
    cols := shrinkInj f.cols e
    margin := fun i ↦ f.margin (e i)
    diag := fun i ↦ f.diag (e i)
    upper := fun _ _ lt ↦ f.upper _ _ (e.strictMono lt)
    lower := fun _ _ lt ↦ f.lower _ _ (e.strictMono lt) }
  let b : Second P a t := {
    item := g.item ∘ d
    different := fun i ↦ g.different (d i)
    margin := fun i ↦ g.margin (d i)
    distinct := fun _ _ lt ↦ g.distinct _ _ (d.strictMono lt)
    apart := fun i j ↦ g.apart (e i) (d j)
    rows := g.rows.comp d.injective
    away := fun i j ↦ g.away (e i) (d j)
    opposite := fun i ↦ g.opposite (d i)
    equal := fun _ _ lt ↦ g.equal _ _ (d.strictMono lt) }
  exact ⟨a,b,rfl,rfl,rfl⟩

theorem selectOf (raw : Raw) (arrange : Arrange) (choose : FilterGaps) (finish : Finish) :
    Select := by
  intro h t size
  obtain ⟨m,l,order⟩ := arrange Bool (Fin 3) Unit Endpoint t size
  obtain ⟨k,r,large,get⟩ := raw h m l
  refine ⟨k,r,large,?_⟩
  intro J _ n P bad fail
  obtain ⟨f,⟨g⟩⟩ := get P bad fail
  have apart (i j : Fin m) (lt : i < j) (a b : Fin 3) : f.col i a ≠ f.col j b := by
    intro eq
    have paired : (i,a) = (j,b) := f.cols eq
    exact lt.ne (congrArg Prod.fst paired)
  obtain ⟨e,d,first,second,ind,vert,horiz,H,D,L,bd⟩ :=
    order P f.row f.col (entries g.item) (endAt ∘ g.item) apart g.distinct g.apart
  obtain ⟨u,v,rows,cols,items⟩ := shrink P f g e d
  have blocks : board P (entries v.item) (endAt ∘ v.item) H D L := by
    rw [items]
    exact bd
  obtain ⟨b,filtered⟩ := choose P u v H D L size blocks
  apply finish P u v H D L b filtered _ _ _ _ _ blocks
  · rw [cols]; exact first
  · rw [items]; exact second
  · rw [cols,items]; exact ind
  · rw [rows,items]; exact vert
  · rw [items,cols]; exact horiz

end GroupOptimization.GeneralDeltaIP.Records
