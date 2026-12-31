import GeneralDeltaChallenges.TerraceLayered
import GeneralDeltaIP.TerraceInduced.Results

/-! # Lowering the levels to match the grid parameter -/

namespace GroupOptimization.GeneralDeltaIP.Terrace

private theorem lowerTraffic {E V : Type} {a b : E → V} {H L : Set E}
    {U Y : Set V} {f : V → ℕ} {n : ℕ} (traffic : Traffic a b H U f Y (n+1))
    (sub : H ⊆ L) : Traffic a b L U (fun x ↦ f x - 2) Y n := by
  obtain ⟨P,⟨apart,cross⟩,size⟩ := traffic
  refine ⟨P,⟨apart,?_⟩,Nat.le_of_succ_le size⟩
  intro A hA
  obtain ⟨connected,⟨x,⟨hx,level⟩,ha⟩,last⟩ := cross A hA
  have tied := (restricted a b H A).mp connected
  have shifted : f x - 2 = 2*n := by omega
  exact ⟨(restricted a b L A).mpr (tied.more sub),⟨x,⟨hx,shifted⟩,ha⟩,last⟩

theorem adjust : Adjust := by
  intro E V M n G S p H U f o t R layer
  have rows : Rows G.a G.b H U (fun x ↦ f x - 2) (3*n) := by
    intro i hi lt
    have eq : slice U (fun x ↦ f x - 2) i = slice U f (i+2) := by
      ext x
      change (x ∈ U ∧ f x - 2 = i) ↔ x ∈ U ∧ f x = i+2
      exact and_congr_right fun _ ↦ by omega
    rw [eq]
    exact layer.rows (i+2) (by omega) (by omega)
  have deep (x : V) (hx : 3*(n+1) ≤ f x) : 3*n ≤ f x - 2 := by omega
  refine ⟨⟨layer.edges,layer.ordinary,⟨layer.route.live,?_⟩,rows,
    ⟨layer.grid,layer.apex,layer.tops,fun j x hx ↦ deep x (layer.inside j x hx),layer.touch⟩,
    lowerTraffic layer.paths (fun _ he ↦ he.1)⟩,
    ⟨?_,fun i ↦ deep _ (layer.margin.roots i),layer.margin.outer⟩,?_,lowerTraffic layer.paths ?_⟩
  · intro e he
    obtain ⟨l,r⟩ := layer.route.step e he
    dsimp only [Step]
    omega
  · intro x hx
    rcases layer.margin.border hx with rfl | ⟨hu,hf⟩
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ ⟨hu,show f x - 2 = 0 by omega⟩
  · intro e he
    obtain ⟨a,b⟩ := layer.deep e he
    exact ⟨deep _ a,deep _ b⟩
  rintro e ⟨he,ha,hb⟩
  change 2*(n+1) ≤ f (G.a e) at ha
  change 2*(n+1) ≤ f (G.b e) at hb
  exact ⟨he,by change 2*n ≤ f (G.a e) - 2; omega,by change 2*n ≤ f (G.b e) - 2; omega⟩

end GroupOptimization.GeneralDeltaIP.Terrace
