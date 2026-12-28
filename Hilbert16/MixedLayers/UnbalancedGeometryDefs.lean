import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.LayerRawDefs
/-! # Primary clock geometry of unbalanced passages -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology BigOperators

variable {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {C : MixedCertificate K S}

/-- The other clock index. Source: `08-mixed.tex:67–92`. -/
def otherMixedClock (j : Fin 2) : Fin 2 := if j = 0 then 1 else 0

/-- The clock-order comparison selecting the larger primary action.
Source: `08-mixed.tex:67–92`. -/
def unbalancedMixedOrder (dominant : Fin 2) : Ordering := if dominant = 0 then .lt else .gt

/-- Primary actions, their leading nodes, and the stipulated primary ratio witness.
Source: `08-mixed.tex:105–127`. -/
structure MixedUnbalancedClockData (A : PrimitiveFlagMap (.mixed S C) D) (dominant : Fin 2) where
  /-- Source: `08-mixed.tex:105–111`. -/
  primaryIndex : Fin 2 → Fin A.primaryCount
  /-- Source: `08-mixed.tex:105–111`. -/
  primary_eq : ∀ j, A.clockExpression j = .primary (primaryIndex j)
  /-- Source: `08-mixed.tex:105–111`. -/
  leadingNode : Fin 2 → Fin m
  /-- Source: `08-mixed.tex:105–111`. -/
  leading_pos : ∀ j, 0 < (A.primary (primaryIndex j)).coefficient (leadingNode j)
  /-- Source: `08-mixed.tex:105–111`. -/
  leading_before : ∀ j l, l < leadingNode j → (A.primary (primaryIndex j)).coefficient l = 0
  /-- Source: `08-mixed.tex:105–111`. -/
  leading_dependent : ∀ j, leadingNode j ∉ Set.range F.freeNode
  /-- Source: `08-mixed.tex:118–127`. -/
  dominant_earlier : leadingNode dominant < leadingNode (otherMixedClock dominant)
  /-- Source: `08-mixed.tex:118–127`. -/
  ratioIndex : Fin A.primaryCount
  /-- Source: `08-mixed.tex:41–47,113–127,1401–1403`; the stipulated auxiliary primary agrees
  with the clock ratio on the reference, or carries the retained ratio rows of a replay. -/
  ratio_evidence : (∀ q, (A.primary ratioIndex).eval (D.reference q) =
    max ((PrimitiveCertificate.mixed S C).clock 0 (A.arguments (D.reference q)))
        ((PrimitiveCertificate.mixed S C).clock 1 (A.arguments (D.reference q))) /
      min ((PrimitiveCertificate.mixed S C).clock 0 (A.arguments (D.reference q)))
        ((PrimitiveCertificate.mixed S C).clock 1 (A.arguments (D.reference q)))) ∨
    MixedAuxiliaryRows A.clockExpression ratioIndex

/-- Retained ratio rows give the order and the logarithmic row identity of the
auxiliary leading node directly. Source: `08-mixed.tex:113–127`. -/
theorem MixedUnbalancedClockData.rows_facts {A : PrimitiveFlagMap (.mixed S C) D}
    {dominant : Fin 2} (g : MixedUnbalancedClockData A dominant)
    (rows : MixedAuxiliaryRows A.clockExpression g.ratioIndex) (i : Fin m)
    (hi : 0 < (A.primary g.ratioIndex).coefficient i)
    (hbefore : ∀ j, j < i → (A.primary g.ratioIndex).coefficient j = 0) :
    g.leadingNode dominant < i ∧
      F.coefficient (g.leadingNode dominant) =
        F.coefficient (g.leadingNode (otherMixedClock dominant)) + F.coefficient i := by
  have facts := rows (g.primaryIndex 0) (g.primaryIndex 1) (g.leadingNode 0) (g.leadingNode 1) i
    (g.primary_eq 0) (g.primary_eq 1) (And.intro (g.leading_pos 0) (g.leading_before 0))
    (And.intro (g.leading_pos 1) (g.leading_before 1)) (And.intro hi hbefore)
  have earlier := g.dominant_earlier
  fin_cases dominant
  · simpa [otherMixedClock] using facts.1 (by simpa [otherMixedClock] using earlier)
  · simpa [otherMixedClock] using facts.2 (by simpa [otherMixedClock] using earlier)

/-- The ratio node, its exact row identity, and its first later index.
Source: `08-mixed.tex:118–127,1166–1183`. -/
structure MixedUnbalancedGeometry (A : PrimitiveFlagMap (.mixed S C) D) (dominant : Fin 2)
    extends MixedUnbalancedClockData A dominant where
  /-- Source: `08-mixed.tex:118–127`. -/
  ratioNode : Fin m
  /-- Source: `08-mixed.tex:105–111,118–127`. -/
  ratio_pos : 0 < (A.primary ratioIndex).coefficient ratioNode
  /-- Source: `08-mixed.tex:105–111,118–127`. -/
  ratio_before : ∀ l, l < ratioNode → (A.primary ratioIndex).coefficient l = 0
  /-- Source: `08-mixed.tex:118–127`. -/
  ratio_dependent : ratioNode ∉ Set.range F.freeNode
  /-- Source: `08-mixed.tex:118–127`. -/
  leading_lt_ratio : leadingNode dominant < ratioNode
  /-- Source: `08-mixed.tex:120–127`: the remaining difference is bounded background data. -/
  log_row_tie : F.coefficient (leadingNode dominant) =
    F.coefficient (leadingNode (otherMixedClock dominant)) + F.coefficient ratioNode
  /-- Source: `08-mixed.tex:1166–1183`. -/
  retirementNode : Fin m
  /-- Source: `08-mixed.tex:1173–1183`. -/
  ratio_lt_retirement : ratioNode < retirementNode
  /-- Source: `08-mixed.tex:1173–1183`. -/
  retirement_pos : 0 < F.coefficient ratioNode retirementNode
  /-- Source: `08-mixed.tex:1173–1183`. -/
  retirement_before : ∀ l, l < retirementNode → F.coefficient ratioNode l = 0
  /-- Source: `08-mixed.tex:41–47,1173–1183`. -/
  retirement_dependent : retirementNode ∉ Set.range F.freeNode

namespace MixedUnbalancedGeometry

variable {A : PrimitiveFlagMap (.mixed S C) D} {dominant : Fin 2}

/-- The leading coefficient of a clock. Source: `08-mixed.tex:105–111`. -/
def leadingCoeff (g : MixedUnbalancedGeometry A dominant) (j : Fin 2) : ℝ :=
  (A.primary (g.primaryIndex j)).coefficient (g.leadingNode j)

/-- The source mechanism is retired when its logarithm is discarded.
Source: `08-mixed.tex:1185–1214`. -/
def sourceMechanism (g : MixedUnbalancedGeometry A dominant) (j : ℕ) : Option (Fin m × Option (Fin m)) :=
  if (g.leadingNode dominant).val < j ∧
      j ≤ min (g.leadingNode (otherMixedClock dominant)).val g.ratioNode.val then
    some (g.leadingNode dominant, some (g.leadingNode (otherMixedClock dominant)))
  else if g.ratioNode.val < j ∧ j ≤ g.retirementNode.val then some (g.ratioNode, none)
  else none

/-- The bounded nonzero factor in the exact ratio formula.
Source: `08-mixed.tex:120–126`. -/
def ratioUnit (g : MixedUnbalancedGeometry A dominant) (E : FlagChartExtension D)
    (x : ComplexSpace n) : ℂ :=
  ((g.leadingCoeff dominant / g.leadingCoeff (otherMixedClock dominant) : ℝ) : ℂ) *
    Complex.exp (E.background x (g.leadingNode dominant) -
      E.background x (g.leadingNode (otherMixedClock dominant)) - E.background x g.ratioNode)

/-- The normalized strict-small correction of a primary clock.
Source: `08-mixed.tex:105–111`. -/
def theta (g : MixedUnbalancedGeometry A dominant) {E : FlagChartExtension D}
    (Y : MixedChartData A E) (j : Fin 2) (x : ComplexSpace (n + k)) : ℂ :=
  (flagComplexClock E (A.clockExpression j) (Y.clock j) x -
      (g.leadingCoeff j : ℂ) * flagScales E x (g.leadingNode j)) /
    ((g.leadingCoeff j : ℂ) * flagScales E x (g.leadingNode j))

end MixedUnbalancedGeometry

end Hilbert16.MixedLayers
