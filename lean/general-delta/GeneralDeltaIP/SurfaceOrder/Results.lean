import GeneralDeltaChallenges.SurfaceOrder
import GeneralDeltaIP.TerraceDock.Results
import GeneralDeltaIP.TerraceInduced.Results

/-! # First contacts and the induced order on a barrier -/

namespace GroupOptimization.GeneralDeltaIP.Surface

open WallGraph Function

theorem trim : Trim := by
  intro E V m a b H p D K L inj paths
  have piece (i : K) : ∃ T ⊆ L i, Tied a b H T ∧ i.val ∈ T ∧
      ∃ j, T ∩ Set.range p = {p j} := by
    obtain ⟨whole,start,meet,_⟩ := paths.2 i
    obtain ⟨T,sub,tied,mem,x,eq⟩ := Terrace.first a b H _ _ _
      ((Terrace.restricted a b H _).mp whole) start meet
    have hx : x ∈ T ∩ Set.range p := eq.symm ▸ Set.mem_singleton _
    obtain ⟨j,rfl⟩ := hx.2
    exact ⟨T,sub,tied,mem,j,eq⟩
  choose T sub tied mem u eq using piece
  refine ⟨T,u,⟨fun i j ne ↦ (paths.1 ne).mono (sub i) (sub j),mem,
    fun i ↦ (sub i).trans (paths.2 i).2.2.2,?_,?_⟩,fun i ↦ ⟨sub i,tied i⟩⟩
  · intro i
    have h : p (u i) ∈ T i ∩ Set.range p := by rw [eq]; exact Set.mem_singleton _
    exact h.1
  intro i j hj
  have h : p j ∈ T i ∩ Set.range p := ⟨hj,⟨j,rfl⟩⟩
  rw [eq,Set.mem_singleton_iff] at h
  exact inj h.symm

theorem enumerate : Enumerate := by
  classical
  intro V _ m l p D K L u trimmed size
  have inj : Injective u := by
    intro i j eq
    by_contra ne
    exact Set.disjoint_left.mp (trimmed.dis ne) (trimmed.contact i)
      (eq.symm ▸ trimmed.contact j)
  let _ := LinearOrder.lift' u inj
  have card : Fintype.card K = l+1 := by
    rwa [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  let e := Fintype.orderIsoFinOfCardEq K card
  exact ⟨e.toEquiv,fun _ _ h ↦ e.strictMono h⟩

end GroupOptimization.GeneralDeltaIP.Surface
