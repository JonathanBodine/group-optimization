import GeneralDeltaChallenges.Paper3WallPlacement
import GeneralDeltaIP.RectangleClean.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.WallRim

open Relations WallGraph Angular Carve Rooms Sectors Rectangle Scenery
open scoped Classical

def Find : Prop :=
  ∀ {E V F : Type} [Fintype E] {m k : ℕ} {a b : E → V} {H : Set E}
    {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {Z : Set V} {P : ℕ → ℕ → Set V},
    ArrayData a b H p c d q Z P k → ∀ {x y u v}, Fits k x y u v →
    ∃ R A, 4 ≤ R.ncard ∧ Window a b H p c d q Z P k x y u v R A

theorem findLarge : Find := by
  intro E V F _ m k a b H p c d q Z P tab x y u v fit
  obtain ⟨fr,hQ⟩ := sides_ok tab.layout fit
  obtain ⟨n,z,e,circ⟩ := draw fr
  have body := circ.sub.trans (le_of_eq hQ)
  have sub : Set.range z ⊆ rect P x y u v := fun _ h ↦ (body h).1
  have sep := tab.dis.symm.mono_right (sub.trans (fit.sub P))
  obtain ⟨t,A,pg,inZ⟩ := Carve.choose tab.disk tab.ends circ.loop sep
  have split := separate tab.disk pg fr circ (opposite tab.layout fit)
  rcases split with ⟨inside,ext⟩ | ⟨inv,_⟩
  · have lower : 4 ≤ (Set.range z).ncard := by
      obtain ⟨j,strict,_⟩ := circ.order
      have size := Fintype.card_le_of_injective j strict.injective
      rw [Set.ncard_range_of_injective circ.loop.points]
      simpa using size
    exact ⟨_,_,lower,fit,body,inside,ext,inZ,⟨n,z,e,t,rfl,pg⟩,Carve.connected pg inZ tab.feeds⟩
  obtain ⟨S,tied,⟨w,hw,hp⟩,⟨v',hv,ha⟩,miss⟩ := tab.anchor
  have small := miss.mono_right (fit.inner P)
  have meet : v' ∈ A := inv ⟨ha,Set.disjoint_left.mp small hv⟩
  have all := (attach pg.row pg.col pg.reg).2.2.1 S tied (small.mono_right sub) ⟨v',hv,meet⟩
  exact (Set.disjoint_left.mp pg.base hp (all hw)).elim

def Supply : Prop :=
  ∀ {E V F : Type} [Fintype E] {m k N : ℕ} {a b : E → V} {H : Set E}
    {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {Z : Set V} {P : ℕ → ℕ → Set V},
    ArrayData a b H p c d q Z P (size N k) →
    ∃ R A, Tiers.Stack a b H p c d q R A (2*N+1) ∧
      (∀ i, 0 < i → i ≤ 2*N+2 → 2 ≤ (R i).ncard) ∧
      Tiers.Square a b H (A (2*N+2)) k ∧
      Tiers.Square a b H (A (2*N+2) ∪ R (2*N+2))ᶜ k



theorem square_in {E V : Type} {n : ℕ} {a b : E → V} {H : Set E}
    {P : ℕ → ℕ → Set V} (layout : Layout a b H P n) (x k : ℕ) (bound : x+k ≤ n)
    {S : Set V} (sub : rect P x x (x+k) (x+k) ⊆ S) : Tiers.Square a b H S k := by
  obtain ⟨T,model,inside⟩ := square layout x x k bound bound
  exact ⟨T,model,fun i ↦ (inside i).trans sub⟩

theorem supplyLarge : Supply := by
  intro E V F _ m k N a b H p c d q Z P tab
  have windows (i : ℕ) (pos : 0 < i) (hi : i ≤ 2*N+2) :
      ∃ R A, 4 ≤ R.ncard ∧ Window a b H p c d q Z P (size N k)
        (k+i) (k+i) (size N k-i) (size N k-i) R A := by
    apply findLarge tab
    unfold Fits size
    omega
  choose! R A large win using windows
  refine ⟨R,A,⟨⟨?_,?_,?_⟩,fun i pos hi ↦ (win i pos hi).page,
    fun i pos hi ↦ (win i pos hi).tied⟩,fun i pos hi ↦ le_trans (by decide : 2 ≤ 4) (large i pos hi),?_,?_⟩
  · intro i pos hi
    obtain ⟨_,_,_,_,eq,page⟩ := (win i pos hi).page
    rw [← eq]
    exact page.reg.dis.symm
  · intro i pos hi
    obtain ⟨_,_,_,_,eq,page⟩ := (win i pos hi).page
    rw [← eq,Set.disjoint_union_right]
    exact ⟨page.sep,page.base⟩
  · intro i j pos lt hi
    apply below tab.layout (win i pos (by omega)) (win j (by omega) hi)
    unfold beneath size
    omega
  · have last := win (2*N+2) (by omega) le_rfl
    apply square_in tab.layout (k+(2*N+2)+1) k (by unfold size; omega)
    apply Set.Subset.trans _ last.inner
    rintro w ⟨i,j,xi,iu,yj,jv,hw⟩
    exact ⟨i,j,xi,by unfold size; omega,yj,by unfold size; omega,hw⟩
  have last := win (2*N+2) (by omega) le_rfl
  apply square_in tab.layout 0 k (by unfold size; omega)
  rintro w ⟨i,j,xi,iu,yj,jv,hw⟩
  apply Set.disjoint_left.mp last.aside
  have big : k ≤ size N k := by unfold size; omega
  refine ⟨⟨i,j,xi,by omega,yj,by omega,hw⟩,?_⟩
  rintro ⟨r,s,xr,ru,ys,sv,h⟩
  have eq := tab.layout.apart i j r s (by omega) (by omega) (by omega) (by omega) w hw h
  omega


end GroupOptimization.GeneralDeltaIP.Paper.S3.WallRim
