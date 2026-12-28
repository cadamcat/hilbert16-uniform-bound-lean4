import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RealOrdinaryDerivative
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.DerivativeLaw
import Hilbert16.CleanRoom.DerivativeRule
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.TrackingPartials
import Hilbert16.CleanRoom.Unit
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.EliminationCharts.PacketRestrictionComposition
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The limit and regularity of the independent derivative -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.LocalElimination
open scoped Topology

variable {T Tag : Type} {m n k M N K d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core}

namespace StageHistory

def DerivativePowerCoefficient (H : StageHistory source Y B)
    (i : Fin (d + 1)) (z : Fin N) (g : Space N → ℝ)
    (an : AnalyticAt ℝ g c)
    (_ : ∀ sign, ((Y i).core.tree.array sign).coeff 0 = realCoefficientGerm g an)
    (p : ℕ) : Prop :=
  ∃ ok : (H.packet ((PacketFormula.deriv z)^[p] (.base i))).isSome,
      ((H.packet ((PacketFormula.deriv z)^[p] (.base i))).get ok).Positive ∧
      ∀ sign, (((H.packet ((PacketFormula.deriv z)^[p] (.base i))).get ok).core.tree.array sign).coeff 0 =
        realCoefficientGerm (ambientJet (List.replicate p z) g)
          (analyticAt_ambientJet an (List.replicate p z))

/-- Read the iterated zero-coefficient identity in a separate field for the derivative. -/
theorem derivative_power_field (H : StageHistory source Y B)
    (i : Fin (d + 1)) (z : Fin N) (g : Space N → ℝ)
    (an : AnalyticAt ℝ g c)
    (coeff : ∀ sign, ((Y i).core.tree.array sign).coeff 0 = realCoefficientGerm g an)
    (p : ℕ) :
    ∃ Q : RealPacketField Tag G N c, ComplexDatumLaw Q.core ∧ Q.Positive ∧
      PacketRestriction (Y 0).core Q.core ∧
      EqOn Q.value (H.value ((PacketFormula.deriv z)^[p] (.base i))) Q.core.realDomain ∧
      ∀ sign, (Q.core.tree.array sign).coeff 0 = realCoefficientGerm (ambientJet (List.replicate p z) g)
        (analyticAt_ambientJet an (List.replicate p z)) := by
  induction p with
  | zero => exact ⟨Y i, H.laws i, H.positive i, H.compatible i, fun _ _ => rfl, coeff⟩
  | succ p ih =>
    obtain ⟨Q, law, positive, cut, value, hCoeff⟩ := ih
    rw [Function.iterate_succ_apply']
    let J := Calculation.selectedDerivative Q.core law (Fin.castAdd K z)
    let D := Calculation.derivative_law Q.core law (Fin.castAdd K z)
    have actual (x) (hx : x ∈ J.core.realDomain) :
        J.core.realFunction x =
          (fderiv ℝ (H.value ((PacketFormula.deriv z)^[p] (.base i))) x
            (Pi.single (Fin.castAdd K z) 1) : ℂ) :=
      Calculation.derivative_real_identity law (Fin.castAdd K z) value x hx
    let Z := realize J.core D (fun x hx => by rw [actual x hx, Complex.ofReal_im])
    refine ⟨Z, D, J.positive positive, packetRestriction_comp cut J.restriction, ?_, ?_⟩
    · intro x hx
      exact (congrArg Complex.re (actual x hx)).trans (Complex.ofReal_re _)
    · intro sign
      exact derivativeRealField_zero_coefficient Q z J positive (ambientJet (List.replicate p z) g)
        (analyticAt_ambientJet an _) sign (hCoeff sign)

open private PacketFormula.operation_done from Hilbert16.CleanRoom.PacketFormula

/-- Read the signed coefficient of an iterated derivative from its actual execution. -/
theorem derivative_power_read (H : StageHistory source Y B)
    (i : Fin (d + 1)) (z : Fin N) (g : Space N → ℝ)
    (an : AnalyticAt ℝ g c)
    (coeff : ∀ sign, ((Y i).core.tree.array sign).coeff 0 = realCoefficientGerm g an)
    (p : ℕ) {Q : RealPacketField Tag G N c}
    (computed : H.packet ((PacketFormula.deriv z)^[p] (.base i)) = some Q) :
    Q.Positive ∧ ∀ sign, (Q.core.tree.array sign).coeff 0 =
      realCoefficientGerm (ambientJet (List.replicate p z) g) (analyticAt_ambientJet an _) := by
  induction p generalizing Q with
  | zero =>
    change some (Y i) = some Q at computed
    cases Option.some.inj computed
    exact ⟨H.positive i, coeff⟩
  | succ p ih =>
    rw [Function.iterate_succ_apply'] at computed
    obtain ⟨out, receipt, read⟩ := Option.map_eq_some_iff.mp computed
    rw [PacketFormula.interpretOn] at receipt
    obtain ⟨arg, hArg, finish⟩ := PacketFormula.from_bind receipt
    obtain ⟨last, hLast, final⟩ := PacketFormula.from_bind finish
    cases Option.some.inj final
    obtain ⟨Z, done, rfl, _⟩ := PacketFormula.operation_done hLast
    let S := PacketFormula.CurrentState.initial Y B
    let W := arg.result S
    have before : H.packet ((PacketFormula.deriv z)^[p] (.base i)) = some W := by
      change Option.map (PacketFormula.CurrentState.Execution.result S)
        (PacketFormula.interpretOn Y ((PacketFormula.deriv z)^[p] (.base i)) S) = some W
      rw [hArg]
      rfl
    obtain ⟨positive, prior⟩ := ih before
    change (arg.change.next.append Z done).result arg.change.next = Q at read
    rw [PacketFormula.CurrentState.append_result] at read
    obtain ⟨law, eq⟩ := done.2.2.2.2
    rw [← read]
    refine ⟨?_, fun sign => ?_⟩
    · change Z.tree.array.IsPositive
      rw [eq]
      exact (Calculation.selectedDerivative W.core law (Fin.castAdd K z)).positive positive
    · rw [Calculation.Done.field_core, eq]
      exact derivativeRealField_zero_coefficient W z (Calculation.selectedDerivative W.core law (Fin.castAdd K z))
        positive (ambientJet (List.replicate p z) g) (analyticAt_ambientJet an _) sign (prior sign)

end StageHistory

namespace InductionCases

variable {Y₀ : Endpoint source} {z : Fin Y₀.n} {r parent : ℕ}

/-- The next-to-top directional derivative tends to zero at the
actual normalized anchors. -/
theorem derivativeValues_tendsto_zero (h : Y₀.NormalizedDirection parent z r) (pos : 0 < r) :
    Tendsto (derivativeValues Y₀ z r) atTop (𝓝 0) := by
  obtain ⟨_, g, an, coeff, lower, _⟩ := h
  let f : Y₀.Expression := (PacketFormula.deriv z)^[r-1] (.base (Fin.last Y₀.d))
  obtain ⟨R, law, positive, cut, value, hcoeff⟩ :=
    Y₀.history.derivative_power_field (Fin.last Y₀.d) z g an coeff (r-1)
  obtain ⟨L⟩ := limit_of_positive R law positive
  have lim := limit_at_anchors (P := Y₀.field) (A := Y₀.anchors) cut L true
  rw [hcoeff true] at lim
  change Tendsto _ _ (𝓝 (ambientJet (List.replicate (r-1) z) g Y₀.b : ℂ)) at lim
  rw [ambientJet_replicate an, lower _ (by omega), Complex.ofReal_zero] at lim
  have real := (Complex.continuous_re.tendsto 0).comp lim
  change Tendsto _ atTop (𝓝 (0 : ℝ)) at real
  refine real.congr' ?_
  filter_upwards [packetRestriction_eventually_mem_regime cut Y₀.anchors
    (PacketRequest.nonempty Y₀.m Y₀.n Y₀.k Y₀.b).some] with a inside
  change R.value (Y₀.anchors.point a) = Y₀.history.value f (Y₀.anchors.point a)
  exact value inside

end InductionCases

#print axioms StageHistory.derivative_power_field
#print axioms StageHistory.derivative_power_read
#print axioms InductionCases.derivativeValues_tendsto_zero

end Hilbert16.CleanRoom
