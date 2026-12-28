import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticComposition
import Hilbert16.CleanRoom.AnalyticInput
import Hilbert16.CleanRoom.AnalyticZeroCoefficient
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.ComputedArray
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawInvariant
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawFormationState
import Hilbert16.EliminationCharts.PacketRestrictionComposition
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The formal pair at an admissible analytic call on a reached stage -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RawStack

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d s : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : RawStack source Y B)
  {fs : Fin s → PacketFormula (d+1) N M K} {f : ComplexSpace s → ℂ}
  {U : Set (ComplexSpace s)}
  (ok : ∀ i, (H.packet (fs i)).isSome) (adm : Stage.wellFormed Y B (.analytic s f U fs))

include adm in
theorem analytic_at_tuple :
    AnalyticAt ℂ f (Calculation.ordinaryTuple
      (fun i => ((H.packet (fs i)).get (ok i)).core) c) := by
  have inside := (H.analytic_inputs fs ok f U adm).2.2 true
  unfold Stage.wellFormed at adm
  rw [PacketFormula.Admissible] at adm
  exact adm.2.1 _ inside

/-- All input slots, exponents, coefficients and both signs
are read from the chart calculation. This construction needs
no prior output scalar.
Source: `04-calculus.tex:197–209,245–285,623–652`. -/
def analyticSeries (adm : Stage.wellFormed Y B (.analytic s f U fs)) : PairedArray M N c :=
  Calculation.computedArray _ f (H.analytic_at_tuple ok adm)

theorem analyticSeries_positive : (H.analyticSeries ok adm).IsPositive :=
  Calculation.computedArray_positive _ _ _

/-- Agreement with the series of independently calculated arguments. -/
def AnalyticSeriesAgrees {R : RealPacketField Tag G N c}
    (_ : H.packet (.analytic s f U fs) = some R) : Prop :=
  R.core.tree.array = H.analyticSeries ok adm

include adm in
/-- The retained analytic arguments and their original-stage evaluations have the same signed
ordinary limit germs. Source: `04-calculus.tex:197–241,561–586,623–652`. -/
theorem analytic_argument_germs {R : RealPacketField Tag G N c}
    (success : H.packet (.analytic s f U fs) = some R) :
    let Z := PacketFormula.selectedAnalyticArguments success
      ∀ i sign, ((Z.change.next.cores (Z.selected i)).tree.array sign).coeff 0 =
        ((((H.packet (fs i)).get (ok i)).core).tree.array sign).coeff 0 := by
  let S := PacketFormula.CurrentState.initial Y B
  let Z := PacketFormula.selectedAnalyticArguments success
  obtain ⟨collected, rule⟩ := PacketFormula.selectedAnalyticArguments_spec success
  change ∀ i sign, ((Z.change.next.cores (Z.selected i)).tree.array sign).coeff 0 = _
  intro i sign
  have room : S.SameRoom := H.ready.2.2.2
  have current := PacketFormula.collectCurrent_sameRoom fs room collected
  have joint := Z.change.listed H.ready.1
  have cut := packetRestriction_comp Z.change.context
    (Z.change.next.compatible joint current (Z.selected i))
  have values := PacketFormula.collectCurrent_values fs (PacketFormula.CurrentState.Change.same S) collected i
  have old := H.packet_result (fs i) (Option.some_get (ok i)).symm
  have positive := (H.analytic_inputs fs ok f U adm).2.1 i
  obtain ⟨L⟩ := limit_of_positive (Z.change.next.field (Z.selected i)) (joint.complex (Z.selected i))
    (rule.2.2.2.2.1 i).1
  obtain ⟨K⟩ := limit_of_positive _ old.complex positive
  exact OrdinaryPacketLimit.same_zero_of_value (A := B) L K cut old.1 values old.2.2.1 sign

#print axioms analytic_at_tuple
#print axioms analyticSeries
#print axioms analyticSeries_positive
#print axioms analytic_argument_germs

end Hilbert16.CleanRoom.RawStack
