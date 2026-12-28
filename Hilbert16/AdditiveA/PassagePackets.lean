import Hilbert16.AdditiveA.ChargeDataExists
import Hilbert16.AdditiveA.ChargeDispersal
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.Pending.ChargeTerminalAdmissible
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.AdditiveA.TerminalRegular
import Hilbert16.AdditiveA.TerminalRetest
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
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
import Hilbert16.RawPackets.ChartFrameRawSource
import Hilbert16.RawPackets.PrimitiveControlledFamilyEstimates
/-!
# Retestable packets of the damped additive passage

For inputs below a fixed fraction of the common primitive and fiber rooms,
and clocks beyond a threshold fixed by the model, the actual passage output
continues analytically to the lateral working domains. Its finite expansion
in the transfer charge has coefficients built from the canonical slow
primitives with their exact inner endpoint values; prescribed anchor and
optimal-order retirements give full packets for every independent ambient
jet on every admitted flag chart, and the finite Taylor extraction of the
extracted source leaves describes every permitted retest, separately on both
lateral determinations.
Source: `06-additive.tex:129–170,1065–1089,1173–1434,1436–1748`;
`08-mixed.tex:1426–1469`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Every certificate of the damped additive model whose inputs fit a fixed
fraction of the common rooms, and whose amplitude also fits that fraction of the
lateral aperture, with a threshold beyond one fixed by the model,
has a retestable primitive library. The fraction depends only on the room
data. The packets are the canonical packets of one set of terminal coefficient data;
their retest diagrams are the finite Taylor extractions of the source arrays.
Source: `06-additive.tex:129–170,193–205,1065–1089,1173–1434,1436–1748`;
`08-mixed.tex:1426–1469`. -/
theorem additive_a_packets_of_small_inputs : ∃ c : AdditiveARoomData → ℝ, (∀ D, 0 < c D) ∧
    ∀ {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
      {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A),
      ∃ θ : ℝ, max 1 L.geometry.threshold < θ ∧
        ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveACertificate K S), θ ≤ C.threshold →
          C.amplitude ≤ c (additiveARoomData S) *
            min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt →
          C.parameterSlack ≤ c (additiveARoomData S) * P.parameterRadius →
          Nonempty (RetestablePrimitiveLibrary (.additiveA S C)) := by
  obtain ⟨c, hc, hpackets⟩ := RawPackets.exists_additiveA_canonical_packets_with_forwardPlanSource
  refine ⟨c, hc, fun {S} {L} {A} P => ?_⟩
  obtain ⟨θ, hθ, hX⟩ := hpackets P
  exact ⟨θ, hθ, fun a K C hθC ha hp =>
    let ⟨X, hXC⟩ := hX a K C hθC ha hp
    nonempty_additiveA_library X fun m n k F b D G word =>
      let ⟨regular, frame, _, plan, packet⟩ := hXC m n k F b D G word
      ⟨regular, frame, LocalElimination.PrimitiveSource.primitiveArrayControlledFamilyEstimates_of_concretePlan plan.concretePlan, packet⟩⟩

end Hilbert16.AdditiveA
