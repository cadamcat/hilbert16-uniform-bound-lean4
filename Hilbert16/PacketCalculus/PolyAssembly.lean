import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolyRawAffineLoss
import Hilbert16.PacketCalculus.PolySources
/-!
# Assembly of the polynomial packet

The polynomial core is evaluated from one common prepared source request. Its
prepared evaluation map carries the growth and bounds transports; its plan
hands the base packet the prepared request with the side weight raised from
the base growth constant, so that the transports apply to the anchor families
the base produces.
Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

section Leaves

variable (A : LooseSourceTuple C s) (p : PacketPolynomial s)

/-- The raw part of the same fixed affine polynomial loss transport.
Source: 04-calculus.tex:245–313,407–415. -/
theorem polyRawLoss_exists {R Q : PacketRequest m n k b}
    (h_src : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (K : ℝ)
    (hG : PacketLabelGrowth A_base E_base (polyPrepReq A.toPacketTuple A.evaluationMap p R) K)
    (hside : polySideNeed A p R K ≤ R.minimumSideWeight) :
    ∃ kappa offset : ℝ, 0 ≤ kappa ∧ 0 ≤ offset ∧
      PolyRawLoss A.toPacketTuple A.evaluationMap p h_src A_base E_base B_base kappa offset := by
  obtain ⟨kappa, offset, hkappa, hoffset, hraw, _⟩ :=
    polyRawAffineLoss_join_exists A p h_src ι A_base E_base B_base K hG hside
  exact ⟨kappa, offset, hkappa, hoffset, hraw⟩

end Leaves

end Hilbert16.PacketCalculus
