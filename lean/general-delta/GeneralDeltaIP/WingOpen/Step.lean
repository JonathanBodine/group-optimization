import GeneralDeltaIP.WingOpen.Private
import GeneralDeltaIP.Restore.Basic

/-! # Restoring one block by a triangle gluing

The augmented projection supplies the labels of the block. All other
labels and every public marker are read from the previous packet.
Locality keeps the unused markers unchanged throughout the splice.
-/

namespace GroupOptimization.GeneralDeltaIP.Wing.OpenPorts

open Binary Block Replication
open scoped Classical

variable {ι C : Type} {B W : Submodule (ZMod 2) (ι → ZMod 2)}
    {D I K : Set ι} {g : C → Ports ι} {c : C}

private theorem parity (bw : Between B W D) (good : GoodPorts B D (g c)) (K : Set ι)
    (z : ι ⊕ C × Fin 3 → ZMod 2) (hz : z ∈ packet (center W K) g) :
    z (.inr (c,2)) = z (.inr (c,0)) + z (.inr (c,1)) := by
  obtain ⟨x,hx,rfl⟩ := hz
  obtain ⟨a,ha,agree⟩ := lift bw hx.1
  change g c 2 x = g c 0 x + g c 1 x
  have eq := good.2.1 a x agree
  rw [← eq 2,← eq 0,← eq 1]
  exact (good.1.triangle.2 _ _ _).mp ⟨mark D (g c) a,⟨a,ha,rfl⟩,rfl,rfl,rfl⟩

private theorem preserve (others : ∀ d, d ≠ c → Local Dᶜ (g d))
    {x y : ι → ZMod 2} (out : ∀ i ∉ D, x i = y i) (eq : ∀ j, g c j x = g c j y)
    (d : C) (j : Fin 3) : g d j x = g d j y := by
  by_cases same : d = c
  · exact same.symm ▸ eq j
  exact others d same x y out j

theorem step [Fintype ι] [Fintype C] {η : Type} {A : Submodule (ZMod 2) (η → ZMod 2)}
    (hp : Private B D I) (bw : Between B W D) (good : GoodPorts B D (g c))
    (others : ∀ d, d ≠ c → Local Dᶜ (g d)) (dis : Disjoint D K)
    (prev : Expansion A (packet (center W (K ∪ (D ∩ I))) g)) :
    Expansion A (packet (center W K) g) := by
  let select : ι ⊕ C × Fin 3 → (D ⊕ Fin 3) ⊕ (ι ⊕ C × Fin 3) :=
    Sum.elim (fun i ↦ if hi : i ∈ D then .inl (.inl ⟨i,hi⟩) else .inr (.inl i))
      (fun pair ↦ .inr (.inr pair))
  let b := fun j : Fin 3 ↦ (Sum.inr (c,j) : ι ⊕ C × Fin 3)
  suffices eq : packet (center W K) g = copies
      (matching (B.map (mark D (g c))) (packet (center W (K ∪ (D ∩ I))) g) Sum.inr b)
      select by
    rw [eq]
    exact (prev.triangle good.2.2 good.1.triangle (b := b) (parity bw good _)).read select
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,ha,agree⟩ := lift bw hx.1
    obtain ⟨y,hy,out,same⟩ := prepare hp bw good dis hx
    have matched (j) : g c j a = g c j y := (good.2.1 a x agree j).trans (same j).symm
    refine mem_copies.mpr ⟨Sum.elim (mark D (g c) a) (packetMap g y),
      mem_matching_elim.mpr ⟨⟨a,ha,rfl⟩,⟨y,hy,rfl⟩,matched⟩,?_⟩
    funext l
    rcases l with i | ⟨d,j⟩
    · by_cases hi : i ∈ D
      · simpa [select,hi,mark,packetMap] using agree i hi
      simpa [select,hi,packetMap] using out i hi
    exact preserve others out same d j
  intro hz
  obtain ⟨v,hv,rfl⟩ := mem_copies.mp hz
  obtain ⟨both,matched⟩ := mem_matching.mp hv
  obtain ⟨⟨a,ha,left⟩,⟨y,hy,right⟩⟩ := mem_directSum.mp both
  have same (j) : g c j a = g c j y :=
    (congrFun left (.inr j)).trans ((matched j).trans (congrFun right (.inr (c,j))).symm)
  let x := fun i : ι ↦ v (select (.inl i))
  have inside (i) (hi : i ∈ D) : x i = a i := by
    simpa [x,select,hi,mark] using (congrFun left (.inl ⟨i,hi⟩)).symm
  have outside (i) (hi : i ∉ D) : x i = y i := by
    simpa [x,select,hi,packetMap] using (congrFun right (.inl i)).symm
  have hx := GoodExpansion.splice dis hy (difference bw good ha hy.1 same) inside outside
  refine ⟨x,hx,?_⟩
  funext l
  rcases l with i | ⟨d,j⟩
  · rfl
  have marker (k) : g c k x = g c k y := (good.2.1 x a inside k).trans (same k)
  exact (preserve others outside marker d j).trans (congrFun right (.inr (d,j)))

end GroupOptimization.GeneralDeltaIP.Wing.OpenPorts
