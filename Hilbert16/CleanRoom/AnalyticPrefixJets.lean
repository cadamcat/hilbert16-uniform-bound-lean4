import Hilbert16.AnalyticOperations.LiftedRepresentatives
import Hilbert16.AnalyticOperations.Pending.LiftedRoom
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedRawTaylorRepresentatives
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
import Hilbert16.CleanRoom.AnalyticEvaluate
import Hilbert16.CleanRoom.AnalyticLifts
import Hilbert16.CleanRoom.AnalyticPrefix
import Hilbert16.CleanRoom.AnalyticRaw
import Hilbert16.CleanRoom.AnalyticSampleJets
import Hilbert16.CleanRoom.AnalyticSource
import Hilbert16.CleanRoom.AnalyticTerminal
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InputLabels
import Hilbert16.CleanRoom.PaidSamples
import Hilbert16.CleanRoom.PrefixTransfer
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SampleJets
import Hilbert16.CleanRoom.Store
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.PrefixSupport
/-! # Jets of the finite colored sum on each paid nonzero prefix -/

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
  (fit : H.fitsTerminal ok adm R)
  (same : ∀ i, (args i).lift = E.lift)
  (valid : H.admitsInputs ok adm laws args)

variable {sign : Bool} {j : Fin M} {a : Space j.val} {z : ℂ}
  (paid : Paid (t.weaken (H.inputPlan ok adm laws R).refines) sign ⟨j.castSucc,a⟩ z)

theorem letter_paid (paid : Paid (t.weaken (H.inputPlan ok adm laws R).refines)
    sign ⟨j.castSucc,a⟩ z) (w : H.letters ok adm laws sign ⟨j.castSucc,a⟩)
    (l : Fin w.1.val.length) :
    Paid t sign ⟨j.castSucc,exponentCoordinates j.val (w.1.val.get l)⟩ z :=
  H.inputLabels_paid ok adm laws sign _ t paid _
    (H.inputLabels_factor ok adm laws sign _ j.isLt.ne w l)

/-- Evaluate the actual colored words in the ambient coordinates
at one fixed test member. Every letter comes from its own paid
input representative. Source: `04-calculus.tex:95–109,245–285,623–652`. -/
def samplePrefix (args : ∀ i, PacketEvaluation (H.cutArgument ok adm i) t)
    (paid : Paid (t.weaken (H.inputPlan ok adm laws R).refines) sign ⟨j.castSucc,a⟩ z)
    (x : ComplexSpace (N+K)) : ℂ :=
  ∑ w : H.letters ok adm laws sign ⟨j.castSucc,a⟩,
    (1 / (w.1.val.length.factorial : ℂ)) *
    analyticCoordinateJet (List.ofFn w.2.val) f (H.sampleBase ok adm laws args paid x) *
    ∏ l : Fin w.1.val.length,
      (H.letter_paid ok adm laws paid w l).bandGerm (args (w.2.val l)) x

/-- All independent words use the same local input functions
and the same tuple of marks, including on an owning fringe.
Source: `04-calculus.tex:95–109,128–134,245–285,623–652`. -/
theorem analyticEvaluation_prefix_jet (cover : ∀ i, t.CoverAt (args i).domain (args i).backgroundRawDomain z)
    (nz : a ≠ 0) (word : List (ComplexDerivativeSlot (N+K))) :
    ((H.analyticEvaluation ok adm laws E args fit same valid).raw sign ⟨j.castSucc,a⟩).jet word z =
      complexIndependentJet word (H.samplePrefix ok adm laws args paid) (t.input z) := by
  let key : PacketLabel M := ⟨j.castSucc,a⟩
  let mark := H.analyticMark ok adm laws E sign key
  let Z := H.analyticTuple ok adm laws
  have link (i) : (args i).lift sign j = mark :=
    (congrFun (congrFun (same i) sign) j).trans (H.analyticMark_band ok adm laws E sign j a).symm
  let base (i) := (H.base_paid ok adm laws paid).bandAt (args i) (cover i)
  let center : AnalyticLiftedRepresentative (fun i => (Z.core i).raw sign ⟨j.castSucc,0⟩) :=
    ⟨mark,fun i => (base i).representative,fun i => (base i).same_lift.trans (link i)⟩
  let atom (w : H.letters ok adm laws sign key) (l : Fin w.1.val.length) :=
    (H.letter_paid ok adm laws paid w l).bandAt (args (w.2.val l)) (cover (w.2.val l))
  let r : CompletedRawTaylorRepresentative Z sign j.castSucc a :=
    ⟨center,fun w l => (atom w l).representative,
      fun w l => (atom w l).same_lift.trans (link (w.2.val l))⟩
  have room : t.input z ∈ center.room U := by
    rw [center.room_eq U (analytic_open adm)]
    refine ⟨mem_iInter.mpr fun i => (base i).contains,?_⟩
    have value := H.sampleBase_value ok adm laws args paid cover
    rw [H.sampleBase_covered ok adm laws args paid cover] at value
    apply (congrArg (fun x => x ∈ U) value).mpr
    exact valid sign j a z paid cover
  have inside := (r.mem_domain U (t.input z)).mpr ⟨room,fun w l => (atom w l).contains⟩
  have eq : H.analyticRaw ok adm laws sign key = H.prefixRaw ok adm laws sign key := by
    have short : key.1.val ≠ M := j.isLt.ne
    have ne : key.2 ≠ 0 := nz
    simp only [analyticRaw,dite_eq_right short,ite_eq_right ne]
  have letters (w : H.letters ok adm laws sign ⟨j.castSucc,a⟩) (l : Fin w.1.val.length) :=
    (H.letter_paid ok adm laws paid w l).bandGerm_eq (args (w.2.val l)) (cover (w.2.val l))
  unfold samplePrefix
  simp only [H.sampleBase_covered ok adm laws args paid cover, letters]
  exact H.analyticEvaluation_jet_at ok adm laws E args fit same valid sign key paid
    eq ⟨r,inside,rfl⟩ word

include paid in
theorem analyticEvaluation_prefix (cover : ∀ i, t.CoverAt (args i).domain (args i).backgroundRawDomain z)
    (nz : a ≠ 0) :
    ((H.analyticEvaluation ok adm laws E args fit same valid).raw sign ⟨j.castSucc,a⟩).jet [] z =
    ∑ w : H.letters ok adm laws sign ⟨j.castSucc,a⟩,
      (1 / (w.1.val.length.factorial : ℂ)) *
      analyticCoordinateJet (List.ofFn w.2.val) f
        (fun i => ((args i).raw sign ⟨j.castSucc,0⟩).jet [] z) *
      ∏ l : Fin w.1.val.length,
        ((args (w.2.val l)).raw sign
          ⟨j.castSucc,exponentCoordinates j.val (w.1.val.get l)⟩).jet [] z := by
  apply (H.analyticEvaluation_prefix_jet ok adm laws E args fit same valid paid cover nz []).trans
  change H.samplePrefix ok adm laws args paid (t.input z) = _
  unfold samplePrefix
  rw [H.sampleBase_value ok adm laws args paid cover]
  apply Finset.sum_congr rfl
  intro w _
  exact congrArg₂ (· * ·) rfl (Finset.prod_congr rfl (fun l _ =>
    (H.letter_paid ok adm laws paid w l).bandGerm_value (args (w.2.val l)) (cover (w.2.val l))))

#print axioms letter_paid
#print axioms analyticEvaluation_prefix_jet
#print axioms analyticEvaluation_prefix

end Hilbert16.CleanRoom.RawStack
