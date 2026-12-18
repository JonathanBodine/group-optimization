import GroupOptimization.CongruencySubmodular.BoundedMasks

noncomputable section
namespace GroupOptimization.CongruencySubmodular.Requests
open GroupSFM GroupSFM.Machine

variable {n h N : ℕ} {p : Code} {x : Value}

/-- Iterate over the Cartesian product of the two vectors of allowable masks. -/
def cross : Code :=
  .comp (.pair generate generate)
    (collect left (transform (.comp left right) (.pair (.comp left right) right)))

def requirements (n h : ℕ) := bounded n h n ×ˢ bounded n h n

theorem bounded_iff {s : Finset (Fin n)} : s ∈ bounded n h n ↔ s.card ≤ h :=
  (members le_rfl).trans ⟨And.left,fun hc ↦ ⟨hc,fun i _ ↦ i.isLt⟩⟩

theorem reqLength : (requirements n h).length ≤ (n+1)^(2*h) := by
  have hsub : bounded n h n ⊆ choices (List.finRange n) h :=
    fun _ ha ↦ mem_choices (by simp) (bounded_iff.mp ha)
  have hl := (unique le_rfl).length_le_of_subset hsub
  rw [choices_length, List.length_finRange] at hl
  rw [requirements,List.length_product,two_mul,pow_add]
  exact Nat.mul_le_mul hl hl


namespace Limited

def row : Code :=
  right.pair (.tab (Requests.len (right.comp left))
    (((left.comp right).comp left).pair (includeAt ((left.comp right).comp right) right)))

def pre : Code := left.pair (Requests.transform cross row)

theorem preRun (hn : 0 < n) (hs : n+1 ≤ N) (sz : space n h ≤ N) :
    Limited N pre (.pair (.idx n) (.idx h))
      (.pair (.idx n) (.ofList Offers.askRow (requirements n h))) := by
  have cap : lengthBound n h ≤ N := by unfold space at sz; omega
  let xs := bounded n h n
  have l : xs.length ≤ N := (length_le' le_rfl).trans cap
  have crossRun : Limited N cross (.pair (.idx n) (.idx h))
      (.ofList masks (requirements n h)) := by
    have g := generateRun hn hs sz
    apply (g.pair g).comp
    change Limited N _ _ (.ofList masks (xs.flatMap fun s ↦ xs.map (Prod.mk s)))
    refine collect fst l ((fits (xs := requirements n h) (e := masks)
      reqLength (fun a _ ↦ by simp [masks,Value.words]; omega)).trans sz) ?_
    intro s _
    apply transform (fst.comp snd) l
    intro t _
    exact (fst.comp snd).pair snd
  apply fst.pair
  conv => rhs; arg 2; rw [← List.map_id (l := requirements n h)]
  refine transform crossRun (reqLength.trans cap) ?_
  intro a _
  apply snd.pair
  apply (snd.comp fst).len.tab (by omega)
  intro i
  exact ((fst.comp snd).comp fst).pair (includeAtRun hs ((fst.comp snd).comp snd) snd)

theorem valueRun {X : Finset (Fin n)} {z : ℚ}
    (hp : Limited N p x (.minimumReply (some (X,z)))) :
    Limited N (value p) x (.rat z) := by
  have hg : Limited N (op .get p (Requests.zero (Requests.len p))) x (.pair (.mask X) (.rat z)) :=
    hp.get hp.len.zero (by exact Nat.zero_lt_one)
  exact hg.comp snd

theorem compareRun (X : Finset (Fin n)) (z : ℚ) (a : Reply (Fin n) ℚ) :
    Limited N compareReply (.pair (.minimumReply (some (X,z))) (.minimumReply a))
      (.bit (raised z a)) := by
  rcases a with _|⟨Y,d⟩
  · exact (snd.len.op₂ snd.len.zero rfl).yes snd.len.truth
  · refine (snd.len.op₂ snd.len.zero rfl).no (Limited.comp
      (y := .bit (decide (d ≤ z))) ?_ ?_)
    · exact (valueRun (X := Y) (z := d) snd).op₂ (valueRun (X := X) (z := z) fst) rfl
    · apply simple rfl
      by_cases h : d ≤ z
      · simp [Prim.eval,raised,h,not_lt.mpr h]
      · simp [Prim.eval,raised,h,lt_of_not_ge h]

def decode : Code :=
  let step := ((left.comp left).pair (op .get (left.comp right) right)).comp compareReply
  .branch (isEmpty left) left (Requests.single (Requests.len left) ((Code.tab (Requests.len right) step).pair (value left)))

theorem decodeRun (hs : n+1 ≤ N) (b : Offers.Batch n) :
    Limited N decode (Offers.receipt b) (.minimumReply (Offers.decodeBatch b)) := by
  rcases b with ⟨_|⟨X,z⟩,t⟩
  · exact (fst.len.op₂ fst.len.zero rfl).yes fst
  · let S := Finset.univ.filter (fun i ↦ raised z (t i))
    have hr : Limited N left (Offers.receipt (some (X,z),t)) (.minimumReply (some (X,z))) := fst
    apply (hr.len.op₂ hr.len.zero rfl).no
    refine single (e := fun a : Finset (Fin n) × ℚ ↦ .pair (.mask a.1) (.rat a.2))
      (a := (S,z)) hr.len (pair ?_ (valueRun hr)) (by omega)
    apply snd.len.tab (by omega)
    intro i
    have eq : decide (i ∈ S) = raised z (t i) := by simp [S]
    change Limited _ _ _ (.bit (decide (i ∈ S)))
    rw [eq]
    exact ((fst.comp hr).pair ((fst.comp snd).get snd i.isLt)).comp (compareRun X z (t i))

def post : Code := Requests.collect right (right.comp decode)
def answers (bs : List (Offers.Batch n)) := bs.flatMap fun b ↦ (Offers.decodeBatch b).toList

theorem postRun (hs : n+1 ≤ N) (sz : space n h ≤ N) (bs : List (Offers.Batch n))
    (hl : bs.length ≤ lengthBound n h) :
    Limited N post (.pair (.idx n) (.ofList Offers.receipt bs))
      (.ofList (fun a ↦ .pair (.mask a.1) (.rat a.2)) (answers bs)) := by
  have l : (answers bs).length ≤ bs.length := by
    clear hl
    induction bs with
    | nil => exact le_rfl
    | cons b bs ih =>
      change ((Offers.decodeBatch b).toList ++ answers bs).length ≤ _
      rw [List.length_append,List.length_cons]
      have : (Offers.decodeBatch b).toList.length ≤ 1 := by
        cases Offers.decodeBatch b <;> simp
      omega
  refine collect snd (by unfold space at sz; omega)
    ((fits (l.trans hl) (fun _ _ ↦ by simp [Value.words]; omega)).trans sz) ?_
  exact fun a _ ↦ snd.comp (decodeRun hs a)

end Limited
end GroupOptimization.CongruencySubmodular.Requests
