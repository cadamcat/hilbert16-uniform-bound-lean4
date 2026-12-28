import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticZeroCoefficient
import Hilbert16.CleanRoom.FormationConsequences
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.JointLawFormationState
import Hilbert16.PacketCalculus.AnalyticArrayCoefficient
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Signed coefficient extraction at a calculated analytic call -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RawStack

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d s : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : RawStack source Y B)
  {fs : Fin s → PacketFormula (d+1) N M K} {f : ComplexSpace s → ℂ}
  {U : Set (ComplexSpace s)} {R : RealPacketField Tag G N c}

/-- The former analytic operation statement with separately computed arguments. -/
def AnalyticOperationFromSeparateArguments (_ : H.packet (.analytic s f U fs) = some R) : Prop :=
  ∃ ok : ∀ i, (H.packet (fs i)).isSome,
      Calculation.analyticStep (Y 0).core
        (fun i => ((H.packet (fs i)).get (ok i)).core) f U R.core

/-- The former formal array statement with separately computed arguments. -/
def AnalyticArrayFromSeparateArguments (_ : H.packet (.analytic s f U fs) = some R) : Prop :=
  ∃ ok : ∀ i, (H.packet (fs i)).isSome,
      let inputs := fun i => ((H.packet (fs i)).get (ok i)).core
      R.Positive ∧ ∀ sign,
        (((R.core.tree.array sign).coeff 0 : Germ (𝓝 c) ℂ) =
          ((fun t => f (Calculation.ordinaryTuple inputs t)) : Germ (𝓝 c) ℂ)) ∧
        ∀ ν, ((R.core.tree.array sign).coeff ν : Germ (𝓝 c) ℂ) =
          Hilbert16.PacketCalculus.arrayAnalyticCoefficient f (Calculation.ordinaryTuple inputs)
            (fun i => (inputs i).tree.array) sign ν

/-- The actual arguments determine both signed arrays of an analytic execution.
Source: `04-calculus.tex:197–209,223–241,245–285,623–652`. -/
theorem analytic_array_on (success : H.packet (.analytic s f U fs) = some R) :
    let Z := PacketFormula.selectedAnalyticArguments success
      let inputs := fun i => Z.change.next.cores (Z.selected i)
      R.Positive ∧ ∀ sign,
        (((R.core.tree.array sign).coeff 0 : Germ (𝓝 c) ℂ) =
          ((fun t => f (Calculation.ordinaryTuple inputs t)) : Germ (𝓝 c) ℂ)) ∧
        ∀ ν, ((R.core.tree.array sign).coeff ν : Germ (𝓝 c) ℂ) =
          Hilbert16.PacketCalculus.arrayAnalyticCoefficient f (Calculation.ordinaryTuple inputs)
            (fun i => (inputs i).tree.array) sign ν := by
  obtain ⟨_, step⟩ := PacketFormula.selectedAnalyticArguments_spec success
  obtain ⟨_,_,_,_,_,_,_,_,_,pos,coeff⟩ := step
  exact ⟨pos,fun sign => ⟨(coeff sign 0).trans (Calculation.coefficient_zero _ _ _),
    fun ν => (coeff sign ν).trans (Calculation.coefficient_as_array _ _ _ _)⟩⟩

#print axioms analytic_array_on

end Hilbert16.CleanRoom.RawStack
