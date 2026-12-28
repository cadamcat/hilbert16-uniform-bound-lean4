import Hilbert16.AnalyticOperations.FormalArray
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CoefficientRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.OrdinaryCoefficientComplex
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TerminalSources
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.RegularPacketOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.Retest.FormalArray
/-! # Complex rooms for the normalized terminal coefficient formula -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial Set Filter Metric
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s}
  {B : ∀ i, PositivePacketEstimates (A.core i)}

/-- The fixed normalized terminal representative and its exact finite
colored formula agree on a COMPLEX neighborhood, including zero coefficients. -/
theorem analyticTerminalCoefficient_complex_formula (H : RegularPacketOperation A B)
    (sign : Bool) (ν : Space m) :
    (analyticTerminalCoefficient H sign ν).value =ᶠ[𝓝 (fun i => (b i : ℂ))]
      analyticCoefficientValue H sign (exponentOfCoordinates m ν) := by
  simpa only [analyticOrdinaryCoefficient_value] using
    ordinaryCoefficient_complex_eventuallyEq (analyticTerminalCoefficient H sign ν)
      (analyticOrdinaryCoefficient H sign (exponentOfCoordinates m ν))

/-- An actual open ordinary room where the SAME normalized terminal
coefficient is admitted and retains the exact finite coefficient formula. -/
def analyticTerminalFormulaRoom (H : RegularPacketOperation A B)
    (sign : Bool) (ν : Space m) : Set (ComplexSpace n) :=
  interior ((analyticTerminalCoefficient H sign ν).domain ∩
    {x | (analyticTerminalCoefficient H sign ν).value x =
      analyticCoefficientValue H sign (exponentOfCoordinates m ν) x})

theorem analyticTerminalFormulaRoom_open (H : RegularPacketOperation A B)
    (sign : Bool) (ν : Space m) : IsOpen (analyticTerminalFormulaRoom H sign ν) :=
  isOpen_interior

/-- The complex formula room contains the specified ordinary base point. -/
theorem analyticTerminalFormulaRoom_contains (H : RegularPacketOperation A B)
    (sign : Bool) (ν : Space m) :
    (fun i => (b i : ℂ)) ∈ analyticTerminalFormulaRoom H sign ν := by
  apply mem_interior_iff_mem_nhds.mpr
  exact inter_mem
    ((analyticTerminalCoefficient H sign ν).domain_open.mem_nhds
      (analyticTerminalCoefficient H sign ν).contains_germ)
    (analyticTerminalCoefficient_complex_formula H sign ν)

/-- The common complex room gives actual domain membership and exact
value equality at every point, rather than only equality of real germs. -/
theorem analyticTerminalFormulaRoom_spec (H : RegularPacketOperation A B)
    (sign : Bool) (ν : Space m) {x : ComplexSpace n}
    (hx : x ∈ analyticTerminalFormulaRoom H sign ν) :
    x ∈ (analyticTerminalCoefficient H sign ν).domain ∧
      (analyticTerminalCoefficient H sign ν).value x =
        analyticCoefficientValue H sign (exponentOfCoordinates m ν) x :=
  interior_subset (s := (analyticTerminalCoefficient H sign ν).domain ∩
    {y | (analyticTerminalCoefficient H sign ν).value y =
      analyticCoefficientValue H sign (exponentOfCoordinates m ν) y}) hx

/-- Any fixed finite terminal request shares a positive complex ordinary
ball inside all of its actual normalized-formula rooms. -/
theorem exists_common_terminal_formula_ball (H : RegularPacketOperation A B)
    (leaves : Finset (Bool × Space m)) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ sign ν, (sign, ν) ∈ leaves →
      closedBall (fun i => (b i : ℂ)) radius ⊆ analyticTerminalFormulaRoom H sign ν := by
  let U : Set (ComplexSpace n) := ⋂ l : ↥leaves, analyticTerminalFormulaRoom H l.val.1 l.val.2
  have hU : IsOpen U := isOpen_iInter_of_finite fun l =>
    analyticTerminalFormulaRoom_open H l.val.1 l.val.2
  have hb : (fun i => (b i : ℂ)) ∈ U := mem_iInter.mpr fun l =>
    analyticTerminalFormulaRoom_contains H l.val.1 l.val.2
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU _ hb
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro sign ν hl x hx
  apply mem_iInter.mp (hball ?_) (⟨(sign, ν), hl⟩ : ↥leaves)
  exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith))

/-- Every independent terminal-source jet equals the jet of the exact
finite colored formula on its genuine complex ordinary restriction. -/
theorem analyticTerminalSource_jet_eq_formula (H : RegularPacketOperation A B)
    (sign : Bool) (ν : Space m) (r : Tag) {x : ComplexSpace (n + k)}
    (hx : ordinaryProjection x ∈ analyticTerminalFormulaRoom H sign ν)
    (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word ((analyticTerminalSource H sign ν).value r) x =
      complexIndependentJet word (fun y => analyticCoefficientValue H sign
        (exponentOfCoordinates m ν) (ordinaryProjection y)) x := by
  apply (complexIndependentJet_eventuallyEq ?_ word).self_of_nhds
  have hn : ∀ᶠ y in 𝓝 x, ordinaryProjection y ∈ analyticTerminalFormulaRoom H sign ν :=
    ((analyticTerminalFormulaRoom_open H sign ν).preimage
      (ordinaryProjectionCLM n k).continuous).mem_nhds hx
  filter_upwards [hn] with y hy
  exact (analyticTerminalFormulaRoom_spec H sign ν hy).2

end Hilbert16.AnalyticOperations
