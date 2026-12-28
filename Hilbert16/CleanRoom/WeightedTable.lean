import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CleanedTransitionIdentity
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticDemand
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InputChildren
import Hilbert16.CleanRoom.LetterRoom
import Hilbert16.CleanRoom.PaidSamples
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SampleLetter
import Hilbert16.CleanRoom.SharedWeight
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.WeightedIncrement
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # The finite weighted input germs in one ambient room -/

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

open Hilbert16.CleanRoom.Refinement Hilbert16.PacketCalculus
open Hilbert16.ExponentialMonomial Hilbert16.AnalyticOperations

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))
  {R : PacketRequest M N K c} {r : ℕ}
  {t : PacketTest G N c (H.analyticDemand ok adm laws R r).working}
  (E : PacketEvaluation (H.analyticContext ok adm) t)
  (args : ∀ i, PacketEvaluation (H.cutArgument ok adm i) t)
  (same : ∀ i, (args i).lift = E.lift)
  (u : TransitionRequest M) (hu : u ∈ R.transitions)
  {z : ℂ} (fringe : z ∈ (t.geometry.room u.sign u.band).fringe)
  (zero : u.prefixValues = 0)

/-- Weights are evaluated at the current inner background
before the finite Taylor expansion in the outer tuple.
Source: `04-calculus.tex:141–173,280–313,632–652`. -/
def childSum (E : PacketEvaluation (H.analyticContext ok adm) t)
    (args : ∀ i, PacketEvaluation (H.cutArgument ok adm i) t)
    (u : TransitionRequest M) {z : ℂ} (fringe : z ∈ (t.geometry.room u.sign u.band).fringe)
    (x : ComplexSpace (N+K)) (i : Fin s) : ℂ :=
  ∑ a ∈ H.positiveChildren ok u i,
    Complex.exp (-(a : ℂ) * (H.owningRoom ok adm E u.sign u.band fringe.1).scaleValue u.band x) *
      letter (args i) u.sign (PacketLabel.child u.band 0 a) z x

include hu zero in
theorem childSum_room :
    let room := H.owningRoom ok adm E u.sign u.band fringe.1
    ∃ V : Set (ComplexSpace (N+K)), IsOpen V ∧ t.input z ∈ V ∧ V ⊆ room.domain ∧
      ∀ i, ∀ a ∈ H.positiveChildren ok u i, ContDiffOn ℝ (⊤ : ℕ∞)
        (letter (args i) u.sign (PacketLabel.child u.band 0 a) z) V := by
  intro room
  have inside := H.owningRoom_member ok adm E u.sign u.band fringe.1
  choose W opened member smooth using fun (i : Fin s) (a : ↥(H.positiveChildren ok u i)) =>
    (H.demand_positive_child ok adm laws u hu fringe zero i a.val a.property).letter_room (args i)
  refine ⟨room.domain ∩ ⋂ i, ⋂ a, W i a,room.domain_open.inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite (opened i)),
    ⟨inside,mem_iInter.mpr fun i => mem_iInter.mpr (member i)⟩,inter_subset_left,?_⟩
  intro i a ha
  exact (smooth i ⟨a,ha⟩).mono fun _ h => mem_iInter.mp (mem_iInter.mp h.2 i) ⟨a,ha⟩

include hu zero same in
/-- Derivatives of the assembled sum are the actual weighted
child jets, including all derivatives of the owning exponential.
Source: `04-calculus.tex:95–109,141–173,245–313`. -/
theorem childSum_jets
    (cover : ∀ i, t.CoverAt (args i).domain (args i).backgroundRawDomain z) :
    ∃ V : Set (ComplexSpace (N+K)), IsOpen V ∧ t.input z ∈ V ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (H.childSum ok adm laws E args u fringe) V ∧
      ∀ i w, complexIndependentJet w (fun x => H.childSum ok adm laws E args u fringe x i)
        (t.input z) = ∑ a ∈ H.positiveChildren ok u i,
          weightedRawChildJet (args i) u.sign u.band 0 a w z := by
  obtain ⟨V,op,mem,sub,smooth⟩ := H.childSum_room ok adm laws E args u hu fringe zero
  let room := H.owningRoom ok adm E u.sign u.band fringe.1
  let F (i a) := letter (args i) u.sign (PacketLabel.child u.band 0 a) z
  let G (a : ℝ) (x) := Complex.exp (-(a : ℂ) * room.scaleValue u.band x)
  have gs (a) : ContDiffOn ℝ (⊤ : ℕ∞) (G a) V :=
    ((contDiffOn_const.mul (room.scale_smooth _)).cexp).mono sub
  have product (i a) (ha : a ∈ H.positiveChildren ok u i) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => G a x * F i a x) V :=
    (gs a).mul (smooth i a ha)
  refine ⟨V,op,mem,contDiffOn_pi.mpr (fun i => ContDiffOn.sum (product i)),?_⟩
  intro i w
  refine (complexIndependentJet_finsum (H.positiveChildren ok u i)
    (fun a x => G a x * F i a x) V op
    (fun a ha => smooth_jets_differentiable _ _ op (product i a ha)) w _ mem).trans ?_
  apply Finset.sum_congr rfl
  intro a ha
  rw [complexIndependentJet_mul_all_explicit w (G a) (F i a) V op
    (smooth_jets_differentiable _ _ op (gs a))
    (smooth_jets_differentiable _ _ op (smooth i a ha)) _ mem]
  unfold weightedRawChildJet
  apply list_sum_congr
  intro uv _
  have paid := H.demand_positive_child ok adm laws (t := t) u hu fringe zero i a ha
  exact congrArg₂ (· * ·)
    ((H.owning_weight ok adm E u.sign u.band fringe.1 a uv.1).trans
      (H.argument_weight ok adm E args same u.sign u.band i a fringe.1 uv.1).symm)
    (paid.letter_jet (args i) (cover i) uv.2)

#print axioms childSum
#print axioms childSum_room
#print axioms childSum_jets

end Hilbert16.CleanRoom.RawStack
