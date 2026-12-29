import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.CleanRoom.JointRetest
/-! # The common ordinary arguments of the inserted rows

Before redoing the old calculation, the newly inserted logarithms
have bounded backgrounds on the added ordinary block. The ordinary
coordinates of the old chart can vary independently of this block.
Source: `02-flags.tex:94–130,159–188`, `04-calculus.tex:1121–1135`,
`05-elimination.tex:138–155,593–605`. -/

noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {O : OrdinaryFlag F n}

def additions (S : FlagSaturation O) :=
  coordinateSelector (𝕜 := ℝ) (Fin.castLE (Nat.sub_le S.ordinaryCount n))

theorem additions_apply (S : FlagSaturation O) (u : Space S.ordinaryCount)
    (j : Fin (S.ordinaryCount - n)) :
    additions S u j = u (Fin.castLE (Nat.sub_le S.ordinaryCount n) j) := rfl

/-- Only the added dependent rows need this comparison. An ordinary
function on the added block represents the row over the flag chart
near the limiting ordinary arguments. The second test reads this
same function on the chart before the old changes.
Source: `02-flags.tex:120–130`, `05-elimination.tex:593–605`. -/
def Rows (S : FlagSaturation O)
    (test : Fin S.scaleCount → (Space (S.ordinaryCount - n) → ℝ) → Prop) : Prop :=
  ∀ i, i ∉ range S.oldNode → i ∉ range S.signature.freeNode →
    ∃ f : Space (S.ordinaryCount - n) → ℝ, AnalyticAt ℝ f 0 ∧
      (∀ᶠ u in 𝓝 S.flag.ordinaryLimit, ∀ z, Fin.append u z ∈ S.flag.chart →
        S.flag.backgroundValue i (Fin.append u z) = f (additions S u)) ∧ test i f

/-- The extension is given before asking the library for a test.
The new bounded coordinates form an independent initial block.
Source: `02-flags.tex:94–130,159–188`, `04-calculus.tex:1109–1125`,
`05-elimination.tex:138–155,593–605`. -/
def eligible {O : OrdinaryFlag F n} (S : FlagSaturation O) (free : Fin k ↪o Fin S.freeCount) : Prop :=
  (∀ i, S.oldNode (F.freeNode i) = S.signature.freeNode (free i)) ∧
  S.OrdinaryAddedBackgrounds ∧
  (∀ i, (S.retainedOrdinary i).val = (S.ordinaryCount - n) + i.val) ∧
  (∀ j, j ∉ range S.retainedOrdinary → S.flag.ordinaryLimit j = 0) ∧
  Rows S (fun _ _ => True)

end Hilbert16.CleanRoom.FloorPlan
