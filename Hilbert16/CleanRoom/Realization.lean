import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformDatumLaw
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # Real fields on the datum of a calculated core -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Install the datum certified for this core, with the paths of
that very datum. Source: `04-calculus.tex:34–39,95–109,663–694`. -/
def prepare (P : RealPacketField Tag F n b) (law : ComplexDatumLaw P.core) :
    RealPacketField Tag F n b where
  core := P.core
  data := law.choose
  path_supply := law.choose.pathSupply
  value := P.value
  analytic := P.analytic
  actual := P.actual

/-- At the initial scalar choose the datum with its full forward
estimates before installing its paths. Source: `04-calculus.tex:46–84,110–122,223–241`. -/
def prepareUniform (P : RealPacketField Tag F n b) (law : UniformDatumLaw P.core) :
    RealPacketField Tag F n b where
  core := P.core
  data := law.choose
  path_supply := law.choose.pathSupply
  value := P.value
  analytic := P.analytic
  actual := P.actual

/-- A core with a real determination gives a real analytic field on
its own room. Source: `04-calculus.tex:95–109,185–241`. -/
def realize (K : PacketCore Tag F n b) (law : ComplexDatumLaw K)
    (real : ∀ x ∈ K.realDomain, (K.realFunction x).im = 0) : RealPacketField Tag F n b where
  core := K
  data := law.choose
  path_supply := law.choose.pathSupply
  value := fun x => (K.realFunction x).re
  analytic := fun x hx => (Complex.reCLM.analyticAt _).comp (K.realFunction_analytic x hx)
  actual := by
    intro x hx
    rw [K.realFunction_identity x hx]
    exact Complex.ext rfl (by simpa using real x hx)

#print axioms prepare
#print axioms prepareUniform
#print axioms realize

end Hilbert16.CleanRoom
