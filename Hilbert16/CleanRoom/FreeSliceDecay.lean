import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OpeningCorrection
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionPolynomial
import Hilbert16.CleanRoom.Shift
import Hilbert16.CleanRoom.TrackingLimit
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Vanishing of a strict monomial on ordinary slices

Keep the free inputs of the chart anchors and vary the
ordinary argument in a fixed neighborhood. The zero
coefficient of a strict monomial vanishes on this whole
neighborhood, so the positive monomial tends to zero
at each of those arguments.
Source: `04-calculus.tex:197–205,561–586`,
`05-elimination.tex:264–281,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

def Endpoint.freeSlice (E : Endpoint source) (t : Space E.n) (i : ℕ) :=
  Fin.append t (packetFreeInput (E.anchors.point i))

theorem Endpoint.freeSlice_ordinary (E : Endpoint source) (t : Space E.n) (i : ℕ) :
    E.field.ordinaryInput (E.freeSlice t i) = t := funext fun _ => Fin.append_left _ _ _

theorem Endpoint.freeSlice_free (E : Endpoint source) (t : Space E.n) (i : ℕ) :
    E.field.freeInput (E.freeSlice t i) = E.field.freeInput (E.anchors.point i) :=
  funext fun _ => Fin.append_right _ _ _

theorem Endpoint.freeSlice_domain (E : Endpoint source) :
    ∀ᶠ t in 𝓝 E.b, ∀ i, E.freeSlice t i ∈ E.field.core.realDomain := by
  filter_upwards [E.field.core.ordinaryDomain_open.mem_nhds E.field.core.ordinary_contains]
    with t ht i
  apply (E.field.core.real_domain_product _).mpr
  change E.field.ordinaryInput (E.freeSlice t i) ∈ E.field.core.ordinaryDomain ∧
    E.field.freeInput (E.freeSlice t i) ∈ E.field.core.freeDomain
  rw [E.freeSlice_ordinary, E.freeSlice_free]
  exact ⟨ht, ((E.field.core.real_domain_product _).mp (E.anchors.admissible i)).2⟩

theorem Endpoint.freeSlice_monomial (E : Endpoint source)
    (calculus : Packages.FormulaPacketClosure source)
    (ν : Space E.m) (strict : 0 < exponentOfCoordinates E.m ν) :
    ∀ᶠ t in 𝓝 E.b, Tendsto (monomialValue E.field ν ∘ E.freeSlice t) atTop (𝓝 0) := by
  obtain ⟨ok, pos⟩ := E.nonnegative_packet calculus ν strict.le
  have act := (Option.some_get ok).symm
  have result := E.history.packet_result (.monomial ν) act
  obtain ⟨limit⟩ := E.history.formula_limit (.monomial ν) ok pos
  have zero := (PacketFormula.order_of_monomial E.slots E.anchors ν act true).1 0 strict
  rw [limit.zero_coefficient] at zero
  have germ : ((fun t : Space E.n => (limit.value t : ℂ)) : Germ (𝓝 E.b) ℂ) =
      ((fun _ : Space E.n => (0 : ℂ)) : Germ (𝓝 E.b) ℂ) := congrArg Subtype.val zero
  filter_upwards [result.pointwise_limit limit, Germ.coe_eq.mp germ] with t conv ht
  have eq : limit.value t = 0 := Complex.ofReal_injective (ht.trans Complex.ofReal_zero.symm)
  rw [eq] at conv
  exact conv

#print axioms Endpoint.freeSlice_ordinary
#print axioms Endpoint.freeSlice_free
#print axioms Endpoint.freeSlice_domain
#print axioms Endpoint.freeSlice_monomial

end Hilbert16.CleanRoom
