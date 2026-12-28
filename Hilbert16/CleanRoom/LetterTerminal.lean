import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.PaidSamples
import Hilbert16.CleanRoom.SampleLetter
import Hilbert16.CleanRoom.TerminalBox
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.Retest.FormalArray
/-! # The two signed terminal representatives at an actual test point -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Filter Set Hilbert16.Blueprint Hilbert16.ExponentialMonomial
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
  {sign : Bool} {ν : Space m} {z : ℂ}

theorem projection_input (T : PacketTest F n b R) (z : ℂ) :
    ordinaryProjection (T.input z) = T.ordinary.value z :=
  funext fun i => Fin.append_left (T.ordinary.value z)
    (fun j => Complex.exp (T.path.freeLog z j)) i

/-- On the terminal room a paid letter agrees as a full
independent germ with the ordinary coefficient.
Source: `04-calculus.tex:95–109,128–134`. -/
theorem Paid.terminal_letter (pay : Paid T sign (PacketLabel.leaf m ν) z)
    (E : PacketEvaluation C T) (cover : T.CoverAt E.domain E.backgroundRawDomain z)
    (inside : T.ordinary.value z ∈ (C.coefficient sign ν).domain) :
    letter E sign (PacketLabel.leaf m ν) z =ᶠ[𝓝 (T.input z)]
      ordinaryCoefficientExtension (C.coefficient sign ν).value := by
  have dom := pay.domain T E cover
  let r := ((E.raw sign (PacketLabel.leaf m ν)).sample_representative dom).choose
  have cont : ContinuousAt (ordinaryProjection (k := k)) (T.input z) :=
    (ordinaryProjectionCLM n k).continuous.continuousAt
  have room := cont.eventually ((C.coefficient sign ν).domain_open.eventually_mem
    (show ordinaryProjection (T.input z) ∈ (C.coefficient sign ν).domain from
      (projection_input T z).symm ▸ inside))
  rw [letter,dite_eq_left (And.intro pay dom)]
  filter_upwards [room,((C.raw sign _).domain_open _).eventually_mem r.contains] with y hy mem
  exact C.terminal_identity sign ν r.representative y mem hy

#print axioms Paid.terminal_letter

end Hilbert16.CleanRoom.Refinement
