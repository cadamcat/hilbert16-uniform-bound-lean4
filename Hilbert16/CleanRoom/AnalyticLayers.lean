import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.CleanRoom.AnalyticMargin
import Hilbert16.CleanRoom.AnalyticSampleJets
import Hilbert16.CleanRoom.AnalyticSource
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InputLabels
import Hilbert16.CleanRoom.PaidSamples
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SampleJets
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TerminalFormulaRoom
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
/-! # The tuple evaluated at any cleaned depth of an analytic expression -/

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

variable {sign : Bool} {z : ℂ} {l : Fin (M+1)}

/-- At the last depth the independent ordinary projection
supplies the limiting values. At each earlier depth use the
actual zero-prefix germs of that band.
Source: `04-calculus.tex:95–109,128–134,540–586,623–652`. -/
def layerTuple (args : ∀ i, PacketEvaluation (H.cutArgument ok adm i) t)
    (paid : Paid (t.weaken (H.inputPlan ok adm laws R).refines) sign ⟨l,0⟩ z) :
    ComplexSpace (N+K) → ComplexSpace s := by
  induction l using Fin.lastCases with
  | last => exact H.limitTuple ok ∘ ordinaryProjection
  | cast j => exact H.sampleBase ok adm laws args paid

theorem layerTuple_leaf
    (paid : Paid (t.weaken (H.inputPlan ok adm laws R).refines) sign ⟨Fin.last M,0⟩ z) :
    H.layerTuple ok adm laws args paid = H.limitTuple ok ∘ ordinaryProjection := by
  simp [layerTuple]

theorem layerTuple_band {j : Fin M}
    (paid : Paid (t.weaken (H.inputPlan ok adm laws R).refines) sign ⟨j.castSucc,0⟩ z) :
    H.layerTuple ok adm laws args paid = H.sampleBase ok adm laws args paid := by
  simp [layerTuple]

theorem layerTuple_jet
    (paid : Paid (t.weaken (H.inputPlan ok adm laws R).refines) sign ⟨l,0⟩ z)
    (cover : ∀ i, t.CoverAt (args i).domain (args i).backgroundRawDomain z)
    (v : List (ComplexDerivativeSlot (N+K))) :
    ((H.analyticEvaluation ok adm laws E args fit same valid).raw sign ⟨l,0⟩).jet v z =
      complexIndependentJet v (f ∘ H.layerTuple ok adm laws args paid) (t.input z) := by
  induction l using Fin.lastCases with
  | last =>
    rw [H.layerTuple_leaf]
    exact H.analyticEvaluation_leaf_zero ok adm laws E args fit same valid sign paid v
  | cast j =>
    rw [H.layerTuple_band]
    exact H.analyticEvaluation_zero_jet ok adm laws E args fit same valid paid cover v

theorem layerTuple_smooth
    (paid : Paid (t.weaken (H.inputPlan ok adm laws R).refines) sign ⟨l,0⟩ z)
    (terminal : ∀ i, t.ordinary.value z ∈ ((H.argument ok i).core.coefficient true 0).domain) :
    ∃ V : Set (ComplexSpace (N+K)), IsOpen V ∧ t.input z ∈ V ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (H.layerTuple ok adm laws args paid) V := by
  induction l using Fin.lastCases with
  | last =>
    rw [H.layerTuple_leaf]
    let O (i) := (H.argument ok i).core.coefficient true 0
    let V (i) := ordinaryProjection (k := K) ⁻¹' (O i).domain
    have eq : ordinaryProjection (t.input z) = t.ordinary.value z :=
      funext fun i => Fin.append_left (t.ordinary.value z)
        (fun j => Complex.exp (t.path.freeLog z j)) i
    refine ⟨⋂ i, V i,isOpen_iInter_of_finite (fun i =>
      (O i).domain_open.preimage (ordinaryProjectionCLM N K).continuous),
      mem_iInter.mpr (fun i => ?_),contDiffOn_pi.mpr (fun i x hx => ?_)⟩
    · exact show ordinaryProjection (t.input z) ∈ (O i).domain from eq.symm ▸ terminal i
    · have h : AnalyticAt ℂ ((O i).value ∘ ordinaryProjection) x :=
        ((O i).analytic _ (mem_iInter.mp hx i)).comp ((ordinaryProjectionCLM N K).analyticAt x)
      exact (h.restrictScalars (𝕜 := ℝ)).contDiffAt.contDiffWithinAt
  | cast j =>
    rw [H.layerTuple_band]
    choose V op mem sm using fun i => (H.base_paid ok adm laws paid).bandGerm_room (args i)
    exact ⟨⋂ i, V i,isOpen_iInter_of_finite op,mem_iInter.mpr mem,
      contDiffOn_pi.mpr fun i => (sm i).mono (iInter_subset V i)⟩

#print axioms layerTuple_jet
#print axioms layerTuple_smooth

end Hilbert16.CleanRoom.RawStack
