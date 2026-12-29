import Hilbert16.RawPackets.AdditiveBCanonicalConcretePlanSources
import Hilbert16.RawPackets.PrimitiveControlledFamilyEstimates
import Hilbert16.AdditiveB.Pending.TerminalLibrary
/-!
# Retestable primitive libraries of small residual additive certificates

The actual residual passage, continued analytically on its working domain,
is expanded finitely in the transfer charge; its charge coefficients are
built from the balanced drift, the initial inverse and the canonical
normalized primitives of the finite balanced words, and are expanded at the
flag indices where their small arguments first occur. Full packets of every
ambient jet and exact old-leaf Taylor descent on permitted retests follow.
Source: `06-additive.tex:1065–1089,1090–1434,1436–1748`; `08-mixed.tex:1426–1469`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.AdditiveA

/-- Every certificate of the residual additive model whose inputs fit a fixed fraction of the
common rooms, and whose amplitude also fits that fraction of the lateral aperture and of the
state-to-ordinary shift room, with a threshold beyond one fixed by the model, has a retestable
primitive library. The fraction depends only on the room data.
Source: `06-additive.tex:11–15,39–49,129–170,193–205,1065–1089,1090–1434,1436–1748`;
`08-mixed.tex:1426–1469`. -/
theorem additive_b_packets_of_small_inputs : ∃ c : AdditiveBRoomData → ℝ, (∀ D, 0 < c D) ∧
    ∀ {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
      {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A),
      ∃ θ : ℝ, max 1 T.geometry.threshold < θ ∧
        ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveBCertificate K S), θ ≤ C.threshold →
          C.amplitude ≤ c (additiveBRoomData S) *
            min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
              (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) →
          C.inputRadius ≤ c (additiveBRoomData S) * P.ordinaryRadius →
          C.parameterSlack ≤ c (additiveBRoomData S) * P.ordinaryRadius →
          Nonempty (RetestablePrimitiveLibrary (.additiveB S C)) := by
  obtain ⟨c, hc, hpackets⟩ := RawPackets.exists_additiveB_canonical_packets_with_forwardPlanSource
  refine ⟨c, hc, fun {S} {T} {A} P => ?_⟩
  obtain ⟨θ, hθ, hX⟩ := hpackets P
  exact ⟨θ, hθ, fun a K C hθC ha hi hp =>
    let ⟨X, hXC⟩ := hX a K C hθC ha hi hp
    nonempty_additiveB_library X fun m n k F b D G word =>
      let ⟨regular, frame, _, plan, packet⟩ := hXC m n k F b D G word
      ⟨regular, frame, LocalElimination.PrimitiveSource.primitiveArrayControlledFamilyEstimates_of_concretePlan plan.concretePlan, packet⟩⟩

end Hilbert16.AdditiveB
