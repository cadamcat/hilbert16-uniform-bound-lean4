import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.FlagSequences.HeightBlockResolution
import Hilbert16.Separation.Flags
import Hilbert16.Separation.HeightBlocks
/-!
# The order of finite height blocks

Height classes are consecutive in the actual ordered scale family. Their
order determines which dependent nodes remain to be saturated.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- A node between two members of a height block is in the same block.
Source: 02-flags.tex:63–73. -/
theorem sameHeight_between {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) {i j l : Fin m} (hij : i ≤ j) (hjl : j ≤ l)
    (hil : SameHeight A i l) : SameHeight A i j ∧ SameHeight A j l := by
  have hijHeight : SameHeight A i j := by
    constructor
    · obtain ⟨N, hN⟩ := hil.1
      refine ⟨N, ?_⟩
      filter_upwards [hN, (orderedOfFlag A).eventually_le_of_le hjl] with q hq hle
      exact hq.trans ((Real.exp_monotone.iterate N) hle)
    · exact ⟨0, (orderedOfFlag A).eventually_le_of_le hij⟩
  exact ⟨hijHeight, sameHeight_transitive ⟨hijHeight.2, hijHeight.1⟩ hil⟩

/-- Every member of a later distinct block lies strictly after an earlier
node, and remains outside that node's block.
Source: 02-flags.tex:63–73,132–148. -/
theorem later_height_class {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) {p d r : Fin m} (hpd : p < d)
    (hnot : ¬ SameHeight A p d) (hclass : SameHeight A d r) :
    p < r ∧ ¬ SameHeight A p r := by
  constructor
  · by_contra h
    have hrp : r ≤ p := le_of_not_gt h
    exact hnot ((sameHeight_between A hrp hpd.le ⟨hclass.2, hclass.1⟩).2)
  · intro hpr
    exact hnot (sameHeight_transitive hpr ⟨hclass.2, hclass.1⟩)

/-- After entering a later block, every still smaller scale remains outside
the earlier block. Source: 02-flags.tex:63–73,132–148. -/
theorem after_later_height_class {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) {p d r a : Fin m} (hpd : p < d)
    (hnot : ¬ SameHeight A p d) (hclass : SameHeight A d r) (hra : r < a) :
    p < a ∧ ¬ SameHeight A p a := by
  obtain ⟨hpr, hnpr⟩ := later_height_class A hpd hnot hclass
  refine ⟨hpr.trans hra, ?_⟩
  intro hpa
  exact hnpr ((sameHeight_between A hpr.le hra.le hpa).1)

#print axioms sameHeight_between
#print axioms later_height_class
#print axioms after_later_height_class

end Hilbert16.FlagSequences
