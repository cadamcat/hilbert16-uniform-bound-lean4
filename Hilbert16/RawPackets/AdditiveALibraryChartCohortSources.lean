import Hilbert16.AdditiveA.ChargeDataExists
import Hilbert16.AdditiveA.ChargeDispersal
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.Pending.ChargeTerminalAdmissible
import Hilbert16.AdditiveA.Pending.LibrarySizeAperture
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.AdditiveA.TerminalRegular
import Hilbert16.AdditiveA.TerminalRetest
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveALibrarySize
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.Compatible
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveControlledFamilyEstimates
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.LocalElimination.Source.ForwardConcreteCohort
import Hilbert16.OneRateLayers.ChartDispersal
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.RawPackets.AdditiveACanonicalConcretePlanSources
import Hilbert16.RawPackets.AdditiveCohortResponses
import Hilbert16.RawPackets.ChartFrameCohortSource
import Hilbert16.RawPackets.ChartFrameRawSource
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.RawPackets.PrimitiveControlledFamilyEstimates
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
/-! # Additive libraries with retained chart response sources

The concrete chart capability follows the original terminal arrays through
the same packet selector and retest diagrams, with all original early bounds.
Source: `06-additive.tex:1065–1089,1173–1748`; `08-mixed.tex:1426–1469`.
-/

noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.AdditiveA

/-- Canonical terminal packets retain chart response sources on the arrays
of the same library selector and its original retest diagrams.
Source: `06-additive.tex:1436–1748`; `08-mixed.tex:1426–1469`. -/
theorem additiveA_library_of_canonical_chartCohortSources
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} {C : AdditiveACertificate K S}
    (X : AdditiveATerminalData a)
    (h : ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n) (D : RealFlagCoordinates F n b)
      (G : PrimitiveFlagMap (.additiveA S C) D) (word : List (Fin a)),
      AdditiveATerminalRegular X G word ∧ ChartFramed G word (additiveATerminalArray X G word) ∧
        ChartFramedWithRawSource G word (additiveATerminalArray X G word) ∧
        ChartFramedWithCohortSource G word (additiveATerminalArray X G word) ∧
        LocalElimination.PrimitiveSource.PrimitiveArrayControlledFamilyEstimates
          G word (additiveATerminalArray X G word) ∧
        ∃ P : PrimitivePacketConstruction G word, P.core.tree.array = additiveATerminalArray X G word) :
    ∃ L : RetestablePrimitiveLibrary (.additiveA S C), PrimitiveLibraryChartCohortSources L := by
  choose hreg hF hraw hsource controlled P hP using h
  let L : RetestablePrimitiveLibrary (.additiveA S C) := {
           packet := P
           descent := fun m n k m' n' k' F F' b b' D D' G G' R word =>
             additiveA_terminal_descent X R word _ _ (hP m n k F b D G word)
               (hP m' n' k' F' b' D' G' word) (hreg m n k F b D G word)
               (hreg m' n' k' F' b' D' G' word)
           chart_frame := fun m n k F b D G word => by
             rw [hP m n k F b D G word]
             exact hF m n k F b D G word
           controlled_family_estimates := fun m n k F b D G word => by
             rw [hP m n k F b D G word]
             exact controlled m n k F b D G word }
  refine ⟨L, ?_⟩
  intro m n k F b D G word
  change ChartFramedWithCohortSource G word (P m n k F b D G word).core.tree.array
  rw [hP m n k F b D G word]
  exact hsource m n k F b D G word

/-- The original early packet fraction and threshold retain chart response
sources on the resulting library's selected arrays.
Source: `06-additive.tex:1065–1089,1173–1748`; `08-mixed.tex:1426–1469`. -/
theorem additive_a_packets_of_small_inputs_with_chartCohortSources : ∃ c : AdditiveARoomData → ℝ, (∀ D, 0 < c D) ∧
    ∀ {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
      {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A),
      ∃ θ : ℝ, max 1 L.geometry.threshold < θ ∧
        ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveACertificate K S), θ ≤ C.threshold →
          C.amplitude ≤ c (additiveARoomData S) *
            min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt →
          C.parameterSlack ≤ c (additiveARoomData S) * P.parameterRadius →
          ∃ L : RetestablePrimitiveLibrary (.additiveA S C), PrimitiveLibraryChartCohortSources L := by
  obtain ⟨c, hc, hpackets⟩ := exists_additiveA_canonical_packets_with_forwardPlanSource
  refine ⟨c, hc, fun {S} {L} {A} P => ?_⟩
  obtain ⟨θ, hθ, hX⟩ := hpackets P
  exact ⟨θ, hθ, fun a K C hθC ha hp =>
    let ⟨X, hXC⟩ := hX a K C hθC ha hp
    additiveA_library_of_canonical_chartCohortSources X fun m n k F b D G word =>
      let ⟨regular, frame, raw, plan, packet⟩ := hXC m n k F b D G word
      ⟨regular, frame, raw, plan.concretePlan.cohortSource,
        LocalElimination.PrimitiveSource.primitiveArrayControlledFamilyEstimates_of_concretePlan plan.concretePlan, packet⟩⟩

/-- The original fixed-fraction library bounds precede all certificates,
with chart response sources retained on the same selected library.
Source: `06-additive.tex:1065–1089,1173–1748`; `08-mixed.tex:1426–1469`;
`10-terminal.tex:76–80`. -/
theorem additive_a_retestable_library_with_chartCohortSources :
    ∃ κ : AdditiveARoomData → ℝ, (∀ D, 0 < κ D) ∧ ∀ {S : AdditiveASpec}
      {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
      (P : AdditiveACommonPrimitives A), ∃ B : AdditiveALibrarySize P,
        κ (additiveARoomData S) *
            min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt ≤ B.amplitude ∧
        κ (additiveARoomData S) * P.parameterRadius ≤ B.parameterRadius ∧
        ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveACertificate K S), B.Compatible C →
          ∃ L : RetestablePrimitiveLibrary (.additiveA S C), PrimitiveLibraryChartCohortSources L := by
  obtain ⟨c, hc, hpackets⟩ := additive_a_packets_of_small_inputs_with_chartCohortSources
  let κ : AdditiveARoomData → ℝ := fun D => min (c D) (1 / 32)
  have hκ : ∀ D, 0 < κ D := fun D => lt_min (hc D) (by norm_num)
  refine ⟨κ, hκ, fun {S} {L} {A} P => ?_⟩
  obtain ⟨θ, hθ, hlib⟩ := hpackets P
  obtain ⟨B, hBθ, hBa, hBp⟩ := exists_library_size_aperture P (κ (additiveARoomData S)) θ (hκ _)
    (min_le_right _ _) hθ
  have hm : 0 ≤ min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt :=
    le_min (le_min P.profileRadius_positive.le A.formal.fiberRadius_positive.le)
      L.geometry.tilt_positive.le
  refine ⟨B, le_of_eq hBa.symm, le_of_eq hBp.symm, fun a K C hC => ?_⟩
  obtain ⟨hthreshold, hamplitude, hparameter⟩ := hC
  refine hlib a K C (hBθ ▸ hthreshold) ?_ ?_
  · exact hamplitude.trans (hBa ▸ mul_le_mul_of_nonneg_right (min_le_left _ _) hm)
  · exact hparameter.trans (hBp ▸ mul_le_mul_of_nonneg_right (min_le_left _ _)
      P.parameterRadius_positive.le)

end Hilbert16.RawPackets
