import Hilbert16.AnalyticOperations.LiftedComposition
import Hilbert16.AnalyticOperations.LiftedRepresentatives
import Hilbert16.AnalyticOperations.Pending.LiftedRoom
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedRawTaylorRepresentatives
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticAdmission
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticLifts
import Hilbert16.CleanRoom.AnalyticPrefix
import Hilbert16.CleanRoom.AnalyticPrefixJets
import Hilbert16.CleanRoom.AnalyticRaw
import Hilbert16.CleanRoom.AnalyticSampleJets
import Hilbert16.CleanRoom.AnalyticSource
import Hilbert16.CleanRoom.AnalyticStability
import Hilbert16.CleanRoom.AnalyticTerminal
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InputLabels
import Hilbert16.CleanRoom.PrefixTransfer
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SampleDomain
import Hilbert16.CleanRoom.SampleJets
import Hilbert16.CleanRoom.StageArray
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.UsableAdmission
import Hilbert16.CleanRoom.UsableRead
import Hilbert16.CleanRoom.UsableWindows
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The independent jets of an analytic expression on its usable samples -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RawStack

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts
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

open Hilbert16.CleanRoom.Refinement Hilbert16.ExponentialMonomial Hilbert16.AnalyticOperations

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))
  {R : PacketRequest M N K c}
  {t : PacketTest G N c (H.inputPlan ok adm laws R).working}
  (E : PacketEvaluation (H.analyticContext ok adm) t)
  (args : ∀ i, PacketEvaluation (H.cutArgument ok adm i) t)

  (same : ∀ i, (args i).lift = E.lift)

/-- Read the analytic atlas at the selected mark on its
intrinsic open domain. The local value is taken at the actual
independent input. Source: `04-calculus.tex:95–109,632–652`. -/
def analyticSample (E : PacketEvaluation (H.analyticContext ok adm) t)
    (sign : Bool) (α : PacketLabel M) :=
  Seed.along ((H.analyticSource ok adm laws).raw sign α) t.input
    (H.analyticMark ok adm laws E sign α)

theorem analyticSample_jet_at (sign : Bool) (α : PacketLabel M) {z : ℂ}
    (paid : UsableRead (t.weaken (H.inputPlan ok adm laws R).refines) sign α z)
    {g : LiftedFunction Tag (N+K)} (eq : H.analyticRaw ok adm laws sign α = g)
    (r : RepresentativeAt g (H.analyticMark ok adm laws E sign α) (t.input z))
    (word : List (ComplexDerivativeSlot (N+K))) :
    (H.analyticSample ok adm laws E sign α).jet word z =
      complexIndependentJet word (g.value r.representative) (t.input z) := by
  subst g
  exact Seed.along_jet _ _ _ paid.paid.input_continuous r word

/-- At a terminal sample all derivative words are taken in
the ambient coordinates of the ordinary coefficient.
Source: `04-calculus.tex:95–109,128–134`. -/
theorem analyticSample_leaf_jet (fit : H.fitsTerminal ok adm R) (sign : Bool) (ν : Space M) {z : ℂ}
    (paid : UsableRead (t.weaken (H.inputPlan ok adm laws R).refines) sign (PacketLabel.leaf M ν) z)
    (word : List (ComplexDerivativeSlot (N+K))) :
    (H.analyticSample ok adm laws E sign
      (PacketLabel.leaf M ν)).jet word z =
      complexIndependentJet word (fun x => (H.terminalCoefficient ok adm sign ν).value
        (ordinaryProjection x)) (t.input z) := by
  have inside : ordinaryProjection (t.input z) ∈ (H.terminalCoefficient ok adm sign ν).domain := by
    have eq : ordinaryProjection (t.input z) = t.ordinary.value z :=
      funext fun i => Fin.append_left (t.ordinary.value z)
        (fun j => Complex.exp (t.path.freeLog z j)) i
    rw [eq]
    exact H.terminal_room ok adm fit ν paid.paid
  exact H.analyticSample_jet_at ok adm laws E sign _ paid
    (H.analyticRaw_leaf ok adm laws sign ν) ⟨_,inside,rfl⟩ word

variable {sign : Bool} {j : Fin M} {a : Space j.val} {z : ℂ}
  (paid : UsableRead (t.weaken (H.inputPlan ok adm laws R).refines) sign ⟨j.castSucc,a⟩ z)

include same in
/-- The entire zero-prefix jet is that of the operation on
the actual local input functions, in independent variables.
Source: `04-calculus.tex:95–109,623–652`. -/
theorem analyticSample_zero_jet
    (paid : UsableRead (t.weaken (H.inputPlan ok adm laws R).refines) sign ⟨j.castSucc,0⟩ z)
    (valid : H.sampledTuple ok adm laws args sign j z ∈ U)
    (cover : ∀ i, t.CoverAt (args i).domain (args i).backgroundRawDomain z)
    (word : List (ComplexDerivativeSlot (N+K))) :
    (H.analyticSample ok adm laws E sign ⟨j.castSucc,0⟩).jet word z =
      complexIndependentJet word (f ∘ H.sampleBase ok adm laws args paid.paid) (t.input z) := by
  let base (i) := (H.base_paid ok adm laws paid.paid).bandAt (args i) (cover i)
  have baseEq := H.sampleBase_covered ok adm laws args paid.paid cover
  let mark := H.analyticMark ok adm laws E sign ⟨j.castSucc,0⟩
  let input (i) : RepresentativeAt ((H.argument ok i).core.raw sign ⟨j.castSucc,0⟩) mark (t.input z) :=
    ⟨(base i).representative,(base i).contains,(base i).same_lift.trans
      ((congrFun (congrFun (same i) sign) j).trans (H.analyticMark_band ok adm laws E sign j 0).symm)⟩
  have inside : H.sampleBase ok adm laws args paid.paid (t.input z) ∈ U := by
    rw [H.sampleBase_value ok adm laws args paid.paid cover]
    exact valid
  rw [baseEq] at inside ⊢
  exact H.analyticSample_jet_at ok adm laws E sign _ paid
    (H.analyticRaw_band ok adm laws sign j)
    (analyticLiftedAt _ _ (analytic_open adm) _ (analytic_function adm) _ _ input inside) word

include same in
/-- All independent words use the same local input functions
and the same tuple of marks, including on an owning fringe.
Source: `04-calculus.tex:95–109,128–134,245–285,623–652`. -/
theorem analyticSample_prefix_jet
    (valid : H.sampledTuple ok adm laws args sign j z ∈ U) (cover : ∀ i, t.CoverAt (args i).domain (args i).backgroundRawDomain z)
    (nz : a ≠ 0) (word : List (ComplexDerivativeSlot (N+K))) :
    (H.analyticSample ok adm laws E sign ⟨j.castSucc,a⟩).jet word z =
      complexIndependentJet word (H.samplePrefix ok adm laws args paid.paid) (t.input z) := by
  let key : PacketLabel M := ⟨j.castSucc,a⟩
  let mark := H.analyticMark ok adm laws E sign key
  let Z := H.analyticTuple ok adm laws
  have link (i) : (args i).lift sign j = mark :=
    (congrFun (congrFun (same i) sign) j).trans (H.analyticMark_band ok adm laws E sign j a).symm
  let base (i) := (H.base_paid ok adm laws paid.paid).bandAt (args i) (cover i)
  let center : AnalyticLiftedRepresentative (fun i => (Z.core i).raw sign ⟨j.castSucc,0⟩) :=
    ⟨mark,fun i => (base i).representative,fun i => (base i).same_lift.trans (link i)⟩
  let atom (w : H.letters ok adm laws sign key) (l : Fin w.1.val.length) :=
    (H.letter_paid ok adm laws paid.paid w l).bandAt (args (w.2.val l)) (cover (w.2.val l))
  let r : CompletedRawTaylorRepresentative Z sign j.castSucc a :=
    ⟨center,fun w l => (atom w l).representative,
      fun w l => (atom w l).same_lift.trans (link (w.2.val l))⟩
  have room : t.input z ∈ center.room U := by
    rw [center.room_eq U (analytic_open adm)]
    refine ⟨mem_iInter.mpr fun i => (base i).contains,?_⟩
    have value := H.sampleBase_value ok adm laws args paid.paid cover
    rw [H.sampleBase_covered ok adm laws args paid.paid cover] at value
    apply (congrArg (fun x => x ∈ U) value).mpr
    exact valid
  have inside := (r.mem_domain U (t.input z)).mpr ⟨room,fun w l => (atom w l).contains⟩
  have eq : H.analyticRaw ok adm laws sign key = H.prefixRaw ok adm laws sign key := by
    have short : key.1.val ≠ M := j.isLt.ne
    have ne : key.2 ≠ 0 := nz
    simp only [analyticRaw,dite_eq_right short,ite_eq_right ne]
  have letters (w : H.letters ok adm laws sign ⟨j.castSucc,a⟩) (l : Fin w.1.val.length) :=
    (H.letter_paid ok adm laws paid.paid w l).bandGerm_eq (args (w.2.val l)) (cover (w.2.val l))
  unfold samplePrefix
  simp only [H.sampleBase_covered ok adm laws args paid.paid cover, letters]
  exact H.analyticSample_jet_at ok adm laws E sign key paid
    eq ⟨r,inside,rfl⟩ word

#print axioms analyticSample_leaf_jet
#print axioms analyticSample_zero_jet
#print axioms analyticSample_prefix_jet

end Hilbert16.CleanRoom.RawStack
