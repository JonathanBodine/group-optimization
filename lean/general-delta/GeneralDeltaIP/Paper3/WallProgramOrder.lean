import GeneralDeltaIP.Paper3.WallProgramTracks

/-! # Computing the height order of the retained tracks -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot


namespace Board
open Diamond

variable {n m : ℕ}


variable {w : Bits (Tile n)} {u : Bits (Place n)}

def column (w : Bits (Tile n)) (u : Bits (Place n))
    (D : Fin (m+1) → Set (Fin (count n))) (x : Fin (2*n+1)) :=
  Finset.univ.filter fun y ↦ ∃ j, num n (x,y) ∈ route w u (D j)

theorem ordered (wide : 0 < n) {D : Fin (m+1) → Set (Fin (count n))}
    (pack : TrackNet.pack (arcs w u) (west n) (east n) D) :
    ∃ H : Lines w u m, ∀ x, ∃ card : (column w u D x).card = m+1,
      ∀ i, H.h i x.val = ((column w u D x).orderEmbOfFin card i).val := by
  choose sub h path live using fun i ↦ exactRoute wide (pack.2 i)
  have inj (x) (bound : x ≤ 2*n) : Injective (fun i ↦ h i x) := by
    intro i j eq
    by_contra ne
    change h i x = h j x at eq
    have hit (k) : atCol n (h k) x ∈ D k := sub k ((live k).ge ⟨x,bound,rfl⟩)
    have p := hit i
    rw [atCol,eq] at p
    exact Set.disjoint_left.mp (pack.1 ne) p (hit j)
  let A := Finset.univ.image (fun i ↦ h i 0)
  have card : A.card = m+1 := by rw [Finset.card_image_of_injective _ (inj 0 (by omega))]; simp
  let f := A.orderEmbOfFin card
  have lift (i) : ∃ j, h j 0 = f i :=
    (Finset.mem_image.mp (A.orderEmbOfFin_mem card i)).imp fun _ h ↦ h.2
  choose j reads using lift
  have mono : StrictMono (fun i ↦ h (j i) 0) := by simp only [reads]; exact f.strictMono
  have ordered' (x) (bound : x ≤ 2*n) : StrictMono (fun i ↦ h (j i) x) := by
    intro i l lt
    change h (j i) x < h (j l) x
    have jl : j i ≠ j l := fun eq ↦ lt.ne (mono.injective (congrArg (fun p ↦ h p 0) eq))
    induction x with
    | zero => exact mono lt
    | succ x ih =>
      have ne : h (j i) (x+1) ≠ h (j l) (x+1) := (inj _ bound).ne jl
      have := ih (by omega)
      have := (path (j i)).even x (by omega)
      have := (path (j l)).even x (by omega)
      have := (path (j i)).speed x bound
      have := (path (j l)).speed x bound
      omega
  refine ⟨⟨fun i ↦ h (j i),fun i ↦ path (j i),ordered'⟩,fun x ↦ ?_⟩
  let y : Fin (m+1) → Fin (2*n+1) := fun i ↦
    ⟨h i x.val,Nat.lt_succ_of_le ((path i).valid _ (by omega))⟩
  have eq : column w u D x = Finset.univ.image y := by
    ext z
    simp only [column,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    exact exists_congr fun i ↦ by
      rw [live i,visits (path i)]
      rw [Fin.ext_iff]
  have count : (column w u D x).card = m+1 := by
    have yi : Injective y := fun _ _ e ↦ inj x.val (by omega) (congrArg Fin.val e)
    rw [eq,Finset.card_image_of_injective _ yi]
    simp
  have strict : StrictMono (y ∘ j) := fun _ _ lt ↦ ordered' x.val (by omega) lt
  have same : OrderEmbedding.ofStrictMono _ strict = (column w u D x).orderEmbOfFin count :=
    Finset.orderEmbOfFin_unique' count fun i ↦ by
      rw [eq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ (j i))
  exact ⟨count,fun i ↦ congrArg (fun e : Fin (m+1) ↪o Fin (2*n+1) ↦ (e i).val) same⟩

end Board

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
