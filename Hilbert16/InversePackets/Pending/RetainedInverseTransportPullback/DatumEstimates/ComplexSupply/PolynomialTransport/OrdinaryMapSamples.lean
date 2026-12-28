import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.TransferAlgebra
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.MapSamples
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.BoundsTransport
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Map
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Overlay
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Requests
/-! # Local samples of the ordinary function map -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
  Hilbert16.CleanRoom Hilbert16.OrdinaryPacketPackages.FunctionSource
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem function_raw_sample (I : Input n b) (P : RealPacketField Tag F n b)
    {R S U V : PacketRequest m n k b}
    (old : (I.prepare R).Refines U) (next : (I.prepare S).Refines V)
    {t : PacketTest F n b U} {u : PacketTest F n b V}
    (E : PacketEvaluation P.core t) (G : PacketEvaluation P.core u) (z : ℂ)
    (side : Bool) (a : PacketLabel m)
    (input : u.input z = t.input z) (ordinary : z ∈ u.ordinary.domain)
    (here : z ∈ (I.overlayEvaluation P old E).domain side a)
    (source : z ∈ G.domain side a) :
    AtomSample (I.overlayEvaluation P old E) (I.overlayEvaluation P next G) z (.raw side a) := by
  have insideOld : t.input z ∈ I.liftedDomain k := by
    change (fun j => t.input z (Fin.castAdd k j)) ∈ I.domain
    have value : t.ordinary.value z ∈ I.domain := here.2.2
    simpa only [PacketTest.input, Fin.append_left] using value
  have insideNew : u.input z ∈ I.liftedDomain k := input.symm ▸ insideOld
  have value : u.ordinary.value z ∈ I.domain := by
    change (fun j => u.input z (Fin.castAdd k j)) ∈ I.domain at insideNew
    simpa only [PacketTest.input, Fin.append_left] using insideNew
  refine ⟨⟨source,ordinary,value⟩,?_⟩
  intro r
  obtain ⟨q,_⟩ := (G.raw side a).sample_representative source
  exact ⟨⟨q.representative,⟨input ▸ q.contains,insideOld⟩,q.same_lift⟩,EventuallyEq.rfl⟩

/-- An ordinary function copies the input raw representatives on its
holomorphic argument domain and uses its one ordinary raw formula.
Source: `04-calculus.tex:95–109,185–241,623–652`. -/
def ordinaryMapSamples (I : Input n b) (P : RealPacketField Tag F n b) :
    MapSampleTransport (I.map P).toLoose where
  reads a := [atomUnmap P I a]
  occurs := by
    intro R t a z occurrence e member
    obtain rfl : e = atomUnmap P I a := List.mem_singleton.mp member
    cases a <;> exact occurrence
  paid := by
    intro R U prepares t E a z old e member
    have eq : e = atomUnmap P I a := List.mem_singleton.mp member
    subst e
    cases a with
    | raw => exact old.1
    | backgroundRaw => exact old
    | background s j l =>
      exact t.weaken_domain_subset (PacketRequest.overlay_refines_right
        ((I.refines R).trans prepares)) old
    | logarithm s j l =>
      exact t.weaken_domain_subset (PacketRequest.overlay_refines_right
        ((I.refines R).trans prepares)) old
    | cutoff => exact old
  matchSample := by
    intro R S U V old next t u E G a z input ordinary rooms covered known
    let h := PacketRequest.overlay_refines_right ((I.refines S).trans next)
    cases a with
    | raw side a =>
      exact function_raw_sample I P old next E G z side a input ordinary covered
        (known (.raw side a) List.mem_cons_self).1
    | backgroundRaw l side a => exact known _ List.mem_cons_self
    | background side j l =>
      obtain ⟨inside,germ⟩ := known (.background side j l) List.mem_cons_self
      exact ⟨u.mem_weaken_domain_of_backstep h rfl inside,germ⟩
    | logarithm side j l =>
      obtain ⟨inside,germ⟩ := known (.logarithm side j l) List.mem_cons_self
      exact ⟨u.mem_weaken_domain_of_backstep h rfl inside,germ⟩
    | cutoff c => exact known _ List.mem_cons_self

#print axioms ordinaryMapSamples

end Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial
