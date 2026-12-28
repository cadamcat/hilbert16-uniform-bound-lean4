import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.PacketCalculus.LocalExponentSupport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The unused support of a retested weighted chart

The terminal comparison controls the support of the actual array.
The same coordinate vanishes throughout the presentation monoid if
it vanishes on the argument exponents generating that monoid.
Source: `03-separation.tex:62–76`, `04-calculus.tex:1107–1137`,
`08-mixed.tex:1138–1183,1381–1423`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.CleanRoom.Refinement

variable {Tag : Type} {m n k a : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core B)}
  {spec : MixedSpec} {K : ScalarKernel a} {C : MixedCertificate K spec}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed spec C) D}

/-- Read support vanishing for the literal weighted array and monoid
from its retested terminal coefficients and unused argument exponents. -/
theorem MixedWeightedChart.retest_support_unused (X : MixedWeightedChart word A)
    (array : PairedArray S.scaleCount S.ordinaryCount S.flag.ordinaryLimit)
    (old : PacketAtlas Tag F n b)
    (terminal : Terminal S old ((X.jet array).toCore X.nodes_pos).toPacketAtlas)
    (j : Fin S.scaleCount) (inserted : j ∉ range S.oldNode)
    (exponentUnused : ∀ ν (hν : 0 ≤ ν) t, (X.basePres ν hν).exponent t j = 0) :
    ∀ sign ν, exponentOfCoordinates S.scaleCount ν ∈ Function.support (array sign).coeff ∪ X.monoid →
      ν j = 0 := by
  have monoidUnused (e : Retest.FlagExponent S.scaleCount) (member : e ∈ X.monoid) :
      exponentCoordinates S.scaleCount e j = 0 := by
    change e ∈ AddSubmonoid.closure {e | ∃ ν ∈ X.chargeSet, ∃ hν : 0 ≤ ν, ∃ t,
      e = exponentOfCoordinates S.scaleCount ((X.basePres ν hν).exponent t)} at member
    induction member using AddSubmonoid.closure_induction with
    | mem e generated =>
      obtain ⟨ν, _, hν, t, rfl⟩ := generated
      simpa only [exponentCoordinates_ofCoordinates] using exponentUnused ν hν t
    | zero => exact PacketCalculus.coordinates_zero _
    | add e f _ _ he hf => rw [PacketCalculus.coordinates_add, he, hf, add_zero]
  intro sign ν member
  rcases member with active | monoid
  · by_contra nonzero
    exact active (terminal.2 sign ν j inserted nonzero)
  · simpa only [exponentCoordinates_ofCoordinates] using monoidUnused _ monoid

#print axioms MixedWeightedChart.retest_support_unused

end Hilbert16.MixedLayers
