import GeneralDeltaChallenges.RoomsFour
import GeneralDeltaIP.Torso.Results

/-! # Four disjoint exits force a retained vertex -/

namespace GroupOptimization.GeneralDeltaIP.Rooms

open WallGraph

theorem entry : Entry := by
  intro E V _ a b H A Z T B p small ta ba tied ends paths
  obtain ⟨D,apart,exits⟩ := paths
  by_contra miss
  have sub : B ⊆ A \ Z := fun x hx ↦ ⟨ba hx,fun hz ↦ miss ⟨x,hx,hz⟩⟩
  obtain ⟨U,reg,inc⟩ := (Torso.maximal a b H A Z).1 B sub
    ((exits 0).2.2.1.mono Set.inter_subset_right) tied
  have hit (i : Fin 4) : (D i ∩ Torso.fringe a b H Z U).Nonempty := by
    obtain ⟨dt,conn,⟨x,xd,xb⟩,last⟩ := exits i
    by_contra avoid
    have stay : D i ⊆ U := by
      apply conn.closed U xd (inc xb)
      intro v _ vu w wd edge
      exact reg.full v vu w ⟨ta (dt wd),fun wz ↦ avoid ⟨w,wd,wz,v,vu,edge⟩⟩ edge
    exact (reg.inside (stay last)).2 (ends (Set.mem_range_self i))
  let f (i : Fin 4) : Torso.fringe a b H Z U := ⟨(hit i).choose,(hit i).choose_spec.2⟩
  have mem (i : Fin 4) : (f i).val ∈ D i := (hit i).choose_spec.1
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    exact Set.disjoint_left.mp (apart ne) (mem i) (eq.symm ▸ mem j)
  have many : 4 ≤ (Torso.fringe a b H Z U).ncard := by
    simpa only [Nat.card_fin,Nat.card_coe_set_eq] using Nat.card_le_card_of_injective f inj
  exact (by decide : ¬ (4 : ℕ) ≤ 3) (many.trans (small U reg.inside reg.tied))

theorem both : Both := by
  rintro E V a b H A B ⟨x,hx⟩ ⟨y,hy⟩ dis tied
  by_contra miss
  have stay : A ∪ B ⊆ A := by
    apply tied.closed A (Or.inl hx) hx
    intro v _ va w hw edge
    exact hw.resolve_right (fun wb ↦ miss ⟨v,va,w,wb,edge⟩)
  exact Set.disjoint_left.mp dis (stay (Or.inr hy)) hy

end GroupOptimization.GeneralDeltaIP.Rooms
