import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.Systems
/-! # Replacing one real column of a flag sequence -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- Changing one column preserves all eventual scale and background
conditions. At that column the dependent backgrounds read the chosen
positive scales through the triangle relations.
Source: 02-flags.tex:17–51,288–336; 03-separation.tex:91–112. -/
def FlagSequence.replaceColumn (A : FlagSequence F) (q : ℕ) (scale : Space m)
    (positive : ∀ i, 0 < scale i) : FlagSequence F := by
  let values (r : ℕ) := if r = q then scale else A.scale r
  let newBackground (r : ℕ) := if r = q then
    fun i => Real.log (scale i) - ∑ j, F.coefficient i j * scale j else A.background r
  have far : ∀ᶠ r in atTop, q < r := eventually_gt_atTop q
  exact {
    scale := values
    positive := fun r i => by
      by_cases h : r = q
      · simpa only [values, if_pos h] using positive i
      · simpa only [values, if_neg h] using A.positive r i
    diverges := fun i => (A.diverges i).congr' (far.mono (fun r hr => by simp [values, ne_of_gt hr]))
    hierarchy := fun i j ij => (A.hierarchy i j ij).congr' (far.mono (fun r hr => by simp [values, ne_of_gt hr]))
    background := newBackground
    backgroundLimit := A.backgroundLimit
    background_converges := A.background_converges.congr' (far.mono (fun r hr => by simp [newBackground, ne_of_gt hr]))
    exact_dependency := fun r i dep => by
      by_cases h : r = q
      · simp only [values, newBackground, if_pos h]
        ring
      · simpa only [values, newBackground, if_neg h] using A.exact_dependency r i dep }

@[simp] theorem FlagSequence.replaceColumn_scale (A : FlagSequence F) (q : ℕ) (scale : Space m)
    (positive : ∀ i, 0 < scale i) :
    (A.replaceColumn q scale positive).scale q = scale := by
  simp [FlagSequence.replaceColumn]

theorem FlagSequence.replaceColumn_sameHeight (A : FlagSequence F) (q : ℕ) (scale : Space m)
    (positive : ∀ i, 0 < scale i) (i j : Fin m) :
    SameHeight (A.replaceColumn q scale positive) i j ↔ SameHeight A i j := by
  have columns : ∀ᶠ r in atTop, (A.replaceColumn q scale positive).scale r = A.scale r :=
    (eventually_gt_atTop q).mono fun _ past => by simp [FlagSequence.replaceColumn, ne_of_gt past]
  have order (a b : Fin m) (N : ℕ) :
      (∀ᶠ r in atTop, (A.replaceColumn q scale positive).scale r a ≤
        (Real.exp^[N]) ((A.replaceColumn q scale positive).scale r b)) ↔
      (∀ᶠ r in atTop, A.scale r a ≤ (Real.exp^[N]) (A.scale r b)) := by
    exact Filter.eventually_congr (columns.mono fun r equal => by rw [equal])
  unfold SameHeight
  exact and_congr (exists_congr fun N => order i j N) (exists_congr fun N => order j i N)

theorem FlagSequence.replaceColumn_capOwner (A : FlagSequence F) (q : ℕ) (scale : Space m)
    (positive : ∀ i, 0 < scale i) (i d : Fin m) (child : Fin k) :
    CapOwner (A.replaceColumn q scale positive) i d child ↔ CapOwner A i d child := by
  simp only [CapOwner, A.replaceColumn_sameHeight q scale positive]

#print axioms FlagSequence.replaceColumn
#print axioms FlagSequence.replaceColumn_sameHeight
#print axioms FlagSequence.replaceColumn_capOwner

end Hilbert16.Blueprint
