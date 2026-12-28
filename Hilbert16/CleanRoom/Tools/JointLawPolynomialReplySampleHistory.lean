import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawAdditionalSampleHistories
import Hilbert16.CleanRoom.Tools.JointLawLiftFamilyReindex
import Hilbert16.CleanRoom.Tools.JointLawPolynomialLiftOnSampleReply
import Hilbert16.FramePolynomial.CutoffCore
/-! # Exact continued polynomial states on the selected sample reply -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {X : PacketTuple C s} {p : PacketPolynomial s}
  {Ctx : PacketData C} {Out : PacketData (framePolyCore X p)}
  {Q R : PacketRequest m n k b} {ι : Type}
  {A₀ : ControlledPacketTests F b (Ctx.plan Q).working ι}
  {E₀ : ∀ i, PacketEvaluation C (A₀.test i)}
  {atoms₀ : List (PacketAtom C)} {points : ι → ℂ} {K : ComplexPathLiftControl}

/-- Read the common quantitative controls already carried by an entire
family of candidate tests.
Source: 03-separation.tex:91–112; 04-calculus.tex:695–713,745–786. -/
def ControlledPacketTests.complexSampleControl {W : PacketRequest m n k b}
    (A : ControlledPacketTests F b W ι) : ComplexPathLiftControl where
  constant := A.commonBound
  constant_positive := A.commonBound_positive
  smallJets := A.smallJets
  geometryError := A.geometry_error
  polylogPower := A.polylogBound
  bufferPower := A.bufferBound

end Hilbert16.CleanRoom.JointGrowth
