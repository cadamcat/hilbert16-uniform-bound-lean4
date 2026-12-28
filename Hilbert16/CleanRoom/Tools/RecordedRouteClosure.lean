import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawAffineOpen
import Hilbert16.CleanRoom.Tools.JointLawLiveFormation
import Hilbert16.CleanRoom.Tools.OrphanMoves
import Hilbert16.CleanRoom.Tools.OrphanServedLists
import Hilbert16.CleanRoom.Tools.RawAngular
import Hilbert16.CleanRoom.Tools.StackGraphCases
/-! # The formula calculus of the prepared origin on the record of the calculation

The formula calculus of the prepared origin of a positive root certificate (`Packages.FormulaPacketClosure`), from
the inputs of `closure_of_graphs` on the record of the calculation, each reduced where a reduction is compiled:

* the joint law of a list from the law of the list (`ListedJoint`), so that no polynomial and no monomial law is asked;
* the joint pullbacks and the extra solve from the record of every solved list (`SolvedListsRecorded`), the served
  lists of every history and of the raw stacks which index no positive history, and the solver of served lists of every
  regular square;
* the ordinary moves from the record of the affine change and of the passive extension and the zero section;
* the angular estimates of the stored slots and the extra angular estimates from one premise, the angular datum laws of
  the positive slots of the raw stacks (`RawAngular`).

The local formation of the nonpolynomial operations stays a premise. The law of a list gives its joint law
(`ListedLaw.jointLaw`) and every solved list is recorded (`SolvedListsRecorded.of_law`); both are premises here, so that
this file reads neither.
Source: `04-calculus.tex:141–241,494–605,825–1105,1068–1133`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination Hilbert16.CleanRoom.StackCases

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- The formula calculus of the prepared origin on the record of the calculation, from its open leaves.
Premises: `joint` (the law of a list gives its joint law), `recorded` (every solved list is recorded), `formation`
(local formation of the nonpolynomial operations), `record` (the record of the affine change), `passive` and
`zeroSection` (the record of the passive extension and of the zero section, for the ordinary moves), `servedLists`
(served lists of every history), `solves` (the solver of served lists of every regular square),
`rawServed` (served lists of the raw stacks which index no positive history) and `raw` (angular datum laws of the
positive slots of the raw stacks).
Source: `04-calculus.tex:141–241,494–605,825–1105,1068–1133`. -/
theorem formulaClosure_of_records (source : RootCertificate P A) (joint : JointGrowth.ListedJoint)
    (recorded : SolvedListsRecorded)
    (formation : ∀ {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
      {Y : Fin (d + 1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core},
      RawStack source.prepared.prepared Y B → PacketFormula.OtherFormation Y B)
    (record : JointGrowth.AffineListedLaw) (passive : PassiveListedLaw) (zeroSection : SectionListedLaw)
    (servedLists : ∀ {Tag : Type} {M N K d q : ℕ} {G : FlagSignature M K} {c : Space N} {u : Space q}
      {Y : Fin (d + 1) → RealPacketField Tag G (N + q) (Fin.append c u)} {B : PacketRegimeWitness (Y 0).core}
      (H : StageHistory source.prepared.prepared Y B), H.ServedLists)
    (solves : SolvesEverySquare) (rawServed : RawServedLists source.prepared.prepared)
    (raw : RawAngular source.prepared.prepared) :
    Packages.FormulaPacketClosure source.prepared := by
  have pullbacks : JointPullbacks source.prepared.prepared := fun H idx reg =>
    H.rawSolve_of_listed recorded (servedLists H) idx reg (solves _)
  exact closure_of_graphs (root := source.prepared) joint formation
    (moves_of_listed record passive zeroSection) pullbacks (angular_of_rawAngular raw)
    (extraAngular_of_rawAngular raw) (extraSolve_of_listed recorded solves rawServed)

#print axioms formulaClosure_of_records

end Hilbert16.CleanRoom.Route
