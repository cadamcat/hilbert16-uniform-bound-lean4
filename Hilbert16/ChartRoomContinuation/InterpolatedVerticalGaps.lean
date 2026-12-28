import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.ChartVerticalNode
import Hilbert16.ChartRoomContinuation.DependentFreeGapJets
import Hilbert16.ChartRoomContinuation.DependentGapVertical
import Hilbert16.ChartRoomContinuation.DependentLogVertical
import Hilbert16.ChartRoomContinuation.FreeAdjacentVertical
import Hilbert16.ChartRoomContinuation.FreeDependentBoundaryLimits
import Hilbert16.ChartRoomContinuation.InterpolatedRealBounds
import Hilbert16.ChartRoomContinuation.InterpolatedVerticalNodes
import Hilbert16.ChartRoomContinuation.VerticalGapTransfers
import Hilbert16.FlagPaths.Blocks
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.VertCalc
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
/-! # Vertical jets of gaps on a mixed chart path -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PathSupply Hilbert16.InversePackets.DatumEstimates
open scoped Topology

/-- Vertical estimates at the interleaved dependent-to-free adjacent
steps. Source: `02-flags.tex:389–407,470–501,510–547`. -/
def InterleavedVerticalAdjacent {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (D : BandDetermination P) (N : ℕ) : Prop :=
  ∀ {d e j : Fin m}, e.val = d.val + 1 → e ∈ range F.freeNode → LeadingChild F d j →
    (¬ ∀ l, e ≤ l → l ≤ j → l ∈ range F.freeNode) → ChartVerticalGapJets D N d e

/-- Once the interleaved adjacent gaps are controlled, every gap has
finite-order vertical jets measured on its original angular slices.
Source: `02-flags.tex:389–407,426–501,510–547`. -/
theorem interpolatedPath_verticalGaps_of_interleaved
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (I : InterpolatedMember E t) {N : ℕ} (hN : 2 ≤ N)
    (rules : FollowsFreeRules t.path) :
    let D := chartDetermination E t.path I.formula.test.value
      I.formula.test.domain I.formula.test.domain_open I.formula.test.holomorphic
    InterleavedVerticalAdjacent D N → ∀ i l, i < l → ChartVerticalGapJets D N i l := by
  intro D interleaved
  let P := t.path
  have nodes := interpolatedPath_verticalNodes E I hN rules
  have adjacent (i l : Fin m) (next : l.val = i.val + 1) : ChartVerticalGapJets D N i l := by
    have order : i < l := Fin.lt_def.mpr (by omega)
    by_cases hi : i ∈ range F.freeNode
    · obtain ⟨a, rfl⟩ := hi
      by_cases hl : l ∈ range F.freeNode
      · obtain ⟨b, rfl⟩ := hl
        exact interpolatedPath_free_free_gap_vertical E I hN rules next (fun c _ => nodes c)
      · have limit := (interpolatedPath_free_dependent_boundary_limits E t I rules next hl).1
        apply interpolatedPath_verticalGap_of_comparable E I order (nodes _) (nodes _)
        filter_upwards [(tendsto_order.mp limit).2 (1 / 2) (by norm_num),
          (t.geometry.reference_diverges (F.freeNode a)).eventually_ge_atTop 1] with u hu hf
        have h := (div_lt_iff₀ (zero_lt_one.trans_le hf)).mp hu
        linarith
    · by_cases hl : l ∈ range F.freeNode
      · obtain ⟨lead, child⟩ := exists_leadingChild hi
        have leadOrder : l ≤ lead := Fin.le_def.mpr (by have := Fin.lt_def.mp child.2.1; omega)
        by_cases run : ∀ l', l ≤ l' → l' ≤ lead → l' ∈ range F.freeNode
        · exact interpolatedPath_verticalGap_of_comparable E I order (nodes _) (nodes _)
            (interpolatedPath_dependent_free_gap_comparable E I rules child leadOrder run)
        · exact interleaved next hl child run
      · obtain ⟨K, p, Knonneg, later⟩ := interpolatedPath_later_vertical_bounds E I hN i (fun j _ => nodes j)
        exact interpolatedPath_dependent_gap_vertical E I rules hi hl order K p Knonneg later
  have all : ∀ s : ℕ, ∀ i l : Fin m, i < l → l.val - i.val = s → ChartVerticalGapJets D N i l := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro i l order distance
      by_cases next : l.val = i.val + 1
      · exact adjacent i l next
      · have := l.isLt
        let j : Fin m := ⟨i.val + 1, by omega⟩
        have ij : i < j := Fin.lt_def.mpr (by simp [j])
        have jl : j < l := Fin.lt_def.mpr (by dsimp [j]; omega)
        exact interpolatedPath_verticalGap_add E I ij jl (adjacent i j rfl)
          (ih (l.val - j.val) (by dsimp [j]; omega) j l jl rfl)
  exact fun i l order => all _ i l order rfl

#print axioms interpolatedPath_verticalGaps_of_interleaved

end Hilbert16.FramePolynomial.ChartRoomAssembly
