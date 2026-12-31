import GeneralDeltaIP.GridBasis.Edges
import GeneralDeltaIP.GridTransfer.Minor

/-! # A grid restriction from independent labels and their pair sums

Choose one independent label per vertex. Arbitrary potentials extend to
ambient words by full projection rank, so two distinct edges cannot use
the same witness for their sum.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open GridBasis Relations Mark Binary Replication Function
open scoped Classical

theorem gridBasis : GridBasis := by
  intro E _ n U J rank size pairSum
  have enough : Nonempty (Vertex n ↪ J) := by
    apply Embedding.nonempty_of_card_le
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at size
    simpa [Vertex,pow_two] using size
  obtain ⟨v⟩ := enough
  have full : project U J = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact rank
  let pot (x : Bits E) (i : Vertex n) := x (v i)
  have lift (p : Vertex n → ZMod 2) : ∃ x ∈ U, pot x = p := by
    have mem : extend v p 0 ∈ project U J := full.ge Submodule.mem_top
    obtain ⟨x,hx,h⟩ := mem_project.mp mem
    exact ⟨x,hx,funext fun i ↦ (congrFun h (v i)).trans (v.injective.extend_apply p 0 i)⟩
  have edge (e : Edge n) : ∃ a : E, ∀ x ∈ U, x a = difference n (pot x) e := by
    have ne : (v (start e)).val ≠ (v (finish e)).val :=
      fun eq ↦ different e (v.injective (Subtype.ext eq))
    obtain ⟨a,ha⟩ := pairSum _ (v (start e)).property _ (v (finish e)).property ne
    exact ⟨a,fun x hx ↦ (ha x hx).trans (value (pot x) e).symm⟩
  choose f hf using edge
  have inj : Injective f := by
    intro e d eq
    apply distinguish
    intro p
    obtain ⟨x,hx,rfl⟩ := lift p
    rw [← hf _ _ hx,← hf _ _ hx,eq]
  have eq : copies U f = gradient n := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨pot x,funext fun i ↦ (hf i x hx).symm⟩
    rintro ⟨p,rfl⟩
    obtain ⟨x,hx,rfl⟩ := lift p
    exact ⟨x,hx,funext fun i ↦ hf i x hx⟩
  rw [← eq]
  exact (Minor.refl (U := U)).has.read_inj inj

end GroupOptimization.GeneralDeltaIP.Grid
