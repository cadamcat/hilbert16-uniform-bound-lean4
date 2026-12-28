import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticOperationLift
import Hilbert16.Blueprint.FlagCalculus.Analytic.PacketAnalyticCoefficient
import Hilbert16.Blueprint.FlagCalculus.Analytic.PacketFunctionRestriction
import Hilbert16.Blueprint.FlagCalculus.Analytic.PacketLimitTuple
import Hilbert16.Blueprint.FlagCalculus.Analytic.RegularPacketOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport

/-!
# `AnalyticPacket`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Analytic`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- A regular analytic operation has actual central and band-prefix
identities on open independent-coordinate rooms, full differentiated packet
data and coherence, positive estimates, and the exact finite Taylor rule.
Source: 04-calculus.tex:623–652. -/
structure AnalyticPacket {A : PacketTuple C s}
    {B : ∀ i, PositivePacketEstimates (A.core i)} (H : RegularPacketOperation A B) where
  core : PacketCore Tag F n b
  data : PacketData core
  actual : PacketCentralOperation A core H.value
  primitive_type : core.PrimitiveLift = AnalyticOperationLift A
  primitive_lift : ∀ t, HEq (core.primitiveLift t)
    ((C.primitiveLift t, fun i => (A.core i).primitiveLift t) : AnalyticOperationLift A)
  central_room : ∀ r x, x ∈ core.central.domain r →
    ∀ rep : ∀ i, RepresentativeAt (A.core i).central (core.central.tag r) x,
      (fun i => (rep i).value) ∈ H.domain
  real_room : ∀ x hx,
    (fun i => ((A.core i).realCentral x (actual.input_room i hx)).value) ∈ H.domain
  zero_prefix : ∀ sign (j : Fin m) r x,
    x ∈ (core.raw sign ⟨j.castSucc, 0⟩).domain r →
    ∃ (W : Set (ComplexSpace (n + k)))
      (rep : ∀ i, ((A.core i).raw sign ⟨j.castSucc, 0⟩).Representative),
      IsOpen W ∧ x ∈ W ∧ W ⊆ (core.raw sign ⟨j.castSucc, 0⟩).domain r ∧
      (∀ i, ((A.core i).raw sign ⟨j.castSucc, 0⟩).tag (rep i) =
        (core.raw sign ⟨j.castSucc, 0⟩).tag r ∧
        W ⊆ ((A.core i).raw sign ⟨j.castSucc, 0⟩).domain (rep i)) ∧
      (∀ y ∈ W, (fun i => ((A.core i).raw sign ⟨j.castSucc, 0⟩).value (rep i) y) ∈ H.domain) ∧
      Set.EqOn ((core.raw sign ⟨j.castSucc, 0⟩).value r)
        (fun y => H.value (fun i => ((A.core i).raw sign ⟨j.castSucc, 0⟩).value (rep i) y)) W
  positive : core.tree.array.IsPositive
  bounds : PositivePacketEstimates core
  formal : ∀ sign ν, ((core.tree.array sign).coeff ν : Germ (𝓝 b) ℂ) =
    packetAnalyticCoefficient H sign ν
  zero_formula : ∀ sign, ((core.tree.array sign).coeff 0 : Germ (𝓝 b) ℂ) =
    ((fun t : Space n => H.value (packetLimitTuple B (fun j => (t j : ℂ)))) : Germ (𝓝 b) ℂ)
  common : PacketTuple core (s + 1)
  common_eval : ∀ i, PreparedPacketEvaluationMap core (common.core i)
  common_result : common.core 0 = core
  common_inputs : ∀ i : Fin s, PacketFunctionRestriction (A.core i) (common.core i.succ)
  common_positive : ∀ i, (common.core i).tree.array.IsPositive
  common_bounds : ∀ i, PositivePacketEstimates (common.core i)
