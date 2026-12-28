import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagCalculus.TailAtlasWitness
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # A literal affine source on a single free scale -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- A fixed affine source with actual global raw representatives, zero
backgrounds, the principal free logarithm and a genuine saturated regime.
The conclusion prescribes the original functions and their domains rather
than accepting a packet or a source-capability object as input.
Source: 02-flags.tex:25–49; 04-calculus.tex:95–109,141–158. -/
def AffineSourceCoreStatement : Prop :=
  ∃ (C : PacketCore Unit singleFreeSignature 1 (0 : Space 1)) (A : PacketRegimeWitness C),
    C.realDomain = {x | 0 < x (Fin.natAdd 1 (0 : Fin 1))} ∧
    C.ordinaryDomain = univ ∧ C.freeDomain = {x | 0 < x 0} ∧ IsEmpty C.Cutoff ∧
    (∀ x, C.realFunction x = (x (Fin.castAdd 1 (0 : Fin 1)) : ℂ)) ∧
    (∀ sign ν, (C.tree.array sign).coeff ν =
      if ν = 0 then ComplexOrdinaryGerm.ofFun (fun t : Space 1 => (t 0 : ℂ))
        (((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).analyticAt _).comp
          ((ContinuousLinearMap.proj (0 : Fin 1) : Space 1 →L[ℝ] ℝ).analyticAt _)) else 0) ∧
    (∀ sign ν, (C.coefficient sign ν).domain = univ ∧
      ∀ t, (C.coefficient sign ν).value t = if ν = 0 then t 0 else 0) ∧
    (∀ sign α x, Nonempty (RepresentativeAt (C.raw sign α) () x)) ∧
    (∀ sign α r x, x ∈ (C.raw sign α).domain r →
      (C.raw sign α).value r x = if α.2 = 0 then x (Fin.castAdd 1 (0 : Fin 1)) else 0) ∧
    (∀ l, (C.backgroundAtlas l).asLaterTail = zeroLaterTailAtlas Unit singleFreeSignature 1 0 0) ∧
    (∀ sign j l x, x (Fin.natAdd 1 (0 : Fin 1)) ∈ Complex.slitPlane →
      Nonempty (RepresentativeAt (C.logarithm sign j l) () x)) ∧
    (∀ sign j l r x, x ∈ (C.logarithm sign j l).domain r →
      (C.logarithm sign j l).value r x = Complex.log (x (Fin.natAdd 1 (0 : Fin 1)))) ∧
    (∀ q, A.point q = Fin.append (0 : Space 1)
      (fun _ : Fin 1 => Real.exp (Real.exp ((q : ℝ) + 3)))) ∧
    A.flag = singleFreeSequence

end Hilbert16.Blueprint
