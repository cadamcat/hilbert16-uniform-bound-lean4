import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Agreement of complex tests apart from their total real references -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Agreement of all the data of a packet test except the total real
reference. The references already agree at the real points of their common
ordinary domain, by the real-agreement law of each ordinary test.
Source: 03-separation.tex:78–112; 04-calculus.tex:46–62,185–241. -/
structure PacketRoomAgreement {R S : PacketRequest m n k b}
    (T : PacketTest F n b R) (U : PacketTest F n b S) : Prop where
  path_eq : T.path = U.path
  domain_eq : T.ordinary.domain = U.ordinary.domain
  value_eq : T.ordinary.value = U.ordinary.value
  start_eq : T.ordinary.start = U.ordinary.start
  halfWidth_eq : T.ordinary.halfWidth = U.ordinary.halfWidth
  anchor_eq : T.workingAnchor = U.workingAnchor
  geometry_heq : HEq T.geometry U.geometry

/-- Agreement of the complex tests determines the real references wherever
the ordinary tests are defined. It makes no assertion on their complement. -/
theorem PacketRoomAgreement.real_reference_eq
    {R S : PacketRequest m n k b} {T : PacketTest F n b R} {U : PacketTest F n b S}
    (h : PacketRoomAgreement T U) (u : ℝ) (hu : (u : ℂ) ∈ T.ordinary.domain) :
    T.ordinary.real_reference u = U.ordinary.real_reference u := by
  funext j
  apply Complex.ofReal_injective
  calc
    (T.ordinary.real_reference u j : ℂ) = T.ordinary.value (u : ℂ) j :=
      (congrFun (T.ordinary.real_agreement u hu) j).symm
    _ = U.ordinary.value (u : ℂ) j := congrFun (congrFun h.value_eq (u : ℂ)) j
    _ = (U.ordinary.real_reference u j : ℂ) :=
      congrFun (U.ordinary.real_agreement u (h.domain_eq ▸ hu)) j

end Hilbert16.InversePackets.DatumEstimates
