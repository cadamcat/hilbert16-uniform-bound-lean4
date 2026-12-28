import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialOldRoomHeight
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.StripBackgrounds
/-! # Common background controls of selected chart packet tests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.InversePackets.DatumEstimates

/-- One compact range fixes a common background constant before the ordinary
functions and paths are chosen. On the forward rooms, the angular height bound
puts every point in the narrower strip used by the Taylor controls.
Source: `02-flags.tex:338–364,581–630` and `04-calculus.tex:46–57,751–786`. -/
theorem initialSelectedChart_backgrounds
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest m n k b}
    {compactRange : Set (ComplexSpace n)} (compact : IsCompact compactRange)
    (inside : compactRange ⊆ E.domain) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ {ι : Type} (test : ι → PacketTest F n b R),
      (∀ i, ChartTestRooms E (test i)) →
      (∀ i, (test i).ordinary.domain = interpolationStrip 1) →
      (∀ i, Set.MapsTo (test i).ordinary.value (interpolationStrip 1) compactRange) →
      (∀ i u, (test i).path.start < u → ∀ l,
        ((test i).path.referenceBackground u l : ℂ) = E.background ((test i).ordinary.value u) l) →
      (∀ i u, (test i).geometry.commonStart < u → (test i).geometry.error.value u ≤ 1 / 100) →
      (∀ i j u, (test i).geometry.commonStart < u → 4 < (test i).path.rate j u) →
      ∃ background : ι → Fin m → ControlledBackground R.taylorOrder,
        (∀ i sign j l, ((test i).geometry.room sign j).domain ⊆ (background i l).domain) ∧
        (∀ i sign j l, Set.EqOn (background i l).value
          (fun z => ((test i).geometry.determination sign j).background z l)
          ((test i).geometry.room sign j).domain) ∧
        (∀ i l u, (background i l).reference u = ((test i).path.referenceBackground u l : ℂ)) ∧
        ∀ i l, (background i l).constant ≤ bound := by
  obtain ⟨bound, positive, controls⟩ :=
    chartPath_controlledBackgrounds_of_compact_strip E compact inside R.taylorOrder
  refine ⟨bound, positive, ?_⟩
  intro ι test rooms domains range reference error rate
  have supply (i : ι) (l : Fin m) :=
    controls (test i).ordinary.value (test i).path
      ((domains i) ▸ (test i).ordinary.holomorphic) (range i) (reference i) l
  choose background bgDomain bgValue bgReference bgBound using supply
  refine ⟨background, ?_, ?_, bgReference, bgBound⟩
  · intro i sign j l z hz
    have past := ((test i).geometry.common_start sign j).symm.trans_lt hz.1
    have height := initialOldRoom_height_le_two_div_rate E (test i) (rooms i) hz (error i _ past)
    have thin : 2 / (test i).path.rate j z.re < 1 / 2 := by
      have fast := rate i j z.re past
      rw [div_lt_iff₀ (by linarith only [fast])]
      linarith only [fast]
    rw [bgDomain]
    exact ⟨(test i).geometry.path_start.trans_lt past, height.trans_lt thin⟩
  · intro i sign j l z hz
    rw [bgValue]
    exact ((rooms i).1 sign j z hz l).symm

#print axioms initialSelectedChart_backgrounds

end Hilbert16.FramePolynomial.ChartRoomAssembly
