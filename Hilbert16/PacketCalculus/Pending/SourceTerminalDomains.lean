import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.SourceRemainders
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-! # Ordinary domains at the actual recursive terminal source labels -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:46–49,95–109,280–304.
Take polyOrdinarySourceRoom_recursiveTerminal_compact at the actual
polyTransitionClosure A p R. Its transition list is R.transitions. Unpack
commonSourcePreparation's ordinary refinement, compose with hsrc and use
full_ordinary_range to put the actual ordinary value in the produced K.
Apply its domain containment at the given q/alpha/M/a. No new domain
hypothesis or separately prepared sub-expression is introduced.
-/
/-- Every actual terminal source coefficient is defined on the original
prepared test's entire owning-band domain.
Source: 04-calculus.tex:46–49,95–109,280–304. -/
theorem polySourceTerminalCoefficient_domain
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (hlast : t.band.val + 1 = m) (q : PacketPolynomial s)
    (α : Space t.band.val) (M : ℝ)
    (hq : (q, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
      t.prefixValues t.budget)
    (a : ℝ) (ha : a ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple q).tree
      t.sign t.band α M).terms)
    (i : ι) {z : ℂ}
    (hz : z ∈ ((A_base.test i).geometry.room t.sign t.band).domain) :
    (A_base.test i).ordinary.value z ∈
      (polyTerminalCoefficient A.toPacketTuple q t.sign
        (castLeaf (PacketLabel.child t.band α a) hlast)).domain := by
  let Rclose := polyTransitionClosure A.toPacketTuple p R
  let P := commonSourcePreparation A
    (polyOrdinarySourceRequest A.toPacketTuple p Rclose)
  change P.request.Refines Q at hsrc
  have hrequest :
      (polyOrdinarySourceRequest A.toPacketTuple p Rclose).Refines Q :=
    P.refines.trans hsrc
  obtain ⟨K, hKcompact, hroomK, hcoeffK⟩ :=
    polyOrdinarySourceRoom_recursiveTerminal_compact A.toPacketTuple p Rclose
  have htclose : t ∈ Rclose.transitions := by
    change t ∈ R.transitions
    exact ht
  have hvalueQ : (A_base.test i).ordinary.value z ∈ Q.ordinary.larger :=
    (A_base.test i).room_ordinary_range hz |>.2
  have hvalueRoom :
      (A_base.test i).ordinary.value z ∈
        (polyOrdinarySourceRoom A.toPacketTuple p Rclose).larger := by
    rcases hrequest with
      ⟨_, _, _, _, _, _, _, _, _, _, _, hsmaller, hlarger, _⟩
    exact hlarger hvalueQ
  have hvalueK : (A_base.test i).ordinary.value z ∈ K := hroomK hvalueRoom
  exact (hcoeffK t htclose hlast q α M hq a ha) hvalueK

end Hilbert16.PacketCalculus.SourceAlgebra
