import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteBoundedJetReader
import Hilbert16.CleanRoom.Calculus.PreparedRouteFrozenLimit
import Hilbert16.CleanRoom.Calculus.RealOrdinaryDerivative
import Hilbert16.CleanRoom.DerivativeLaw
import Hilbert16.CleanRoom.DerivativeRule
import Hilbert16.CleanRoom.Direction
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.Realization
import Hilbert16.EliminationCharts.PacketRestrictionComposition
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Exact directional coefficients of the actual positive reading -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.LocalElimination Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {B : PacketRegimeWitness C}
  {Q : RealPacketField Tag F n b} {f : Space (n+k) → ℝ}

/-- The selected positive reading determines the finite independent
ordinary derivatives of its actual exponent-zero germ. The estimates
use the derivative packet of that reading on its own cut.
Source: `04-calculus.tex:197–205,356–402,561–586`; `05-elimination.tex:710–724`. -/
theorem selected_directional_jet_coefficient (law : ComplexDatumLaw Q.core)
    (cut : PacketRestriction C Q.core) (read : EqOn Q.value f Q.core.realDomain) (pos : Q.Positive)
    {g : Space n → ℝ} (an : AnalyticAt ℝ g b)
    (coeff : ∀ sign, (Q.core.tree.array sign).coeff 0 = realCoefficientGerm g an)
    (z : Fin n) (p : ℕ) :
    ∃ U : RealPacketField Tag F n b, ComplexDatumLaw U.core ∧ U.Positive ∧
      PacketRestriction C U.core ∧
      EqOn U.value (ambientJet (List.replicate p (Fin.castAdd k z)) f) U.core.realDomain ∧
      ∀ sign, (U.core.tree.array sign).coeff 0 = realCoefficientGerm (ambientJet (List.replicate p z) g)
        (analyticAt_ambientJet an (List.replicate p z)) := by
  induction p with
  | zero => exact ⟨Q, law, pos, cut, read, coeff⟩
  | succ p ih =>
    obtain ⟨X, Xlaw, Xpos, Xcut, Xread, Xcoeff⟩ := ih
    let j := Fin.castAdd k z
    let J := Calculation.selectedDerivative X.core Xlaw j
    let Jlaw := Calculation.derivative_law X.core Xlaw j
    have actual (x : Space (n+k)) (hx : x ∈ J.core.realDomain) :
        J.core.realFunction x = (ambientJet (List.replicate (p+1) j) f x : ℂ) :=
      Calculation.derivative_real_identity Xlaw j Xread x hx
    let U := realize J.core Jlaw (fun x hx => by rw [actual x hx, Complex.ofReal_im])
    refine ⟨U, Jlaw, J.positive Xpos, packetRestriction_comp Xcut J.restriction, ?_, ?_⟩
    · intro x hx
      exact (congrArg Complex.re (actual x hx)).trans (Complex.ofReal_re _)
    · intro sign
      exact derivativeRealField_zero_coefficient X z J Xpos (ambientJet (List.replicate p z) g)
        (analyticAt_ambientJet an (List.replicate p z)) sign (Xcoeff sign)

/-- On the selected free clock the ordinary directional jets read the
corresponding derivatives of the actual real leading germ.
Source: `04-calculus.tex:561–586`; `05-elimination.tex:710–724,766–790`. -/
theorem selected_directional_jet_tendsto_frozen (law : ComplexDatumLaw Q.core)
    (cut : PacketRestriction C Q.core) (read : EqOn Q.value f Q.core.realDomain) (pos : Q.Positive)
    {g : Space n → ℝ} (an : AnalyticAt ℝ g b)
    (coeff : ∀ sign, (Q.core.tree.array sign).coeff 0 = realCoefficientGerm g an)
    (z : Fin n) (p : ℕ) (x : ℕ → Space (n+k)) (clock : ℕ → ℕ) (grows : StrictMono clock)
    (ordinary : Tendsto (fun a => packetOrdinaryInput (x a)) atTop (𝓝 b))
    (free : ∀ a, packetFreeInput (x a) = packetFreeInput (B.point (clock a))) :
    Tendsto (fun a => ambientJet (List.replicate p (Fin.castAdd k z)) f (x a)) atTop
      (𝓝 (iteratedFDeriv ℝ p g b (fun _ => Pi.single z 1))) := by
  obtain ⟨U, Ulaw, Upos, Ucut, Uread, Ucoeff⟩ := selected_directional_jet_coefficient law cut read pos an coeff z p
  obtain ⟨L⟩ := limit_of_positive U Ulaw Upos
  have conv := OrdinaryPacketLimit.tendsto_of_frozen (A := B) L Ucut Uread x clock grows ordinary free
  have same := (L.zero_coefficient true).symm.trans (Ucoeff true)
  have germ : ((fun t => (L.value t : ℂ)) : Germ (𝓝 b) ℂ) =
      (fun t => (ambientJet (List.replicate p z) g t : ℂ)) := congrArg Subtype.val same
  have base : L.value b = ambientJet (List.replicate p z) g b :=
    Complex.ofReal_injective (Germ.coe_eq.mp germ).self_of_nhds
  rw [base, repeated_jet an z p] at conv
  exact conv

#print axioms selected_directional_jet_coefficient
#print axioms selected_directional_jet_tendsto_frozen

end Hilbert16.CleanRoom.Route
