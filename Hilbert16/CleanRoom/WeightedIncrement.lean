import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CleanedTransitionIdentity
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticDemand
import Hilbert16.CleanRoom.AnalyticWindows
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InputChildren
import Hilbert16.CleanRoom.InputLabels
import Hilbert16.CleanRoom.NextZeroJet
import Hilbert16.CleanRoom.PaidSamples
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TerminalBox
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.Retest.FormalArray
/-! # Separating the true adjacent increment and the weighted children -/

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

open Hilbert16.CleanRoom.Refinement Hilbert16.AnalyticOperations
open Hilbert16.ExponentialMonomial Hilbert16.PacketCalculus

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))
  {R : PacketRequest M N K c} {r : ℕ}
  {t : PacketTest G N c (H.analyticDemand ok adm laws R r).working}
  (u : TransitionRequest M) (hu : u ∈ R.transitions)
  {z : ℂ} (fringe : z ∈ (t.geometry.room u.sign u.band).fringe)
  (zero : u.prefixValues = 0)
  (args : ∀ i, PacketEvaluation (H.cutArgument ok adm i) t)

include hu fringe zero in
theorem demand_next :
    Paid t u.sign ⟨u.band.succ,0⟩ z := by
  let Q := H.analyticWindows ok adm laws R
  let I := H.inputPlan ok adm laws Q.working
  have ref : Q.working.Refines (H.analyticDemand ok adm laws R r).working :=
    I.refines.trans (H.demand_paid ok adm laws R r)
  have restrictedFringe : z ∈ ((t.weaken ref).geometry.room u.sign u.band).fringe := by
    rw [t.weaken_room_of_backstep ref rfl u.sign u.band]
    exact fringe
  have pay := (H.window_zero ok adm laws u hu (t.weaken ref) restrictedFringe zero).2
  exact (paid_iff_mainDemandAt _).mpr
    (PacketTest.mainDemandAt_of_weaken ref ((paid_iff_mainDemandAt _).mp pay))

include hu fringe zero in
theorem actual_increment
    (cover : ∀ i, t.CoverAt (args i).domain (args i).backgroundRawDomain z)
    (room : u.band.val + 1 = M → t.ordinary.value z ∈ H.terminalBox ok)
    (i : Fin s) (w : List (ComplexDerivativeSlot (N+K))) :
    ((args i).raw u.sign ⟨u.band.castSucc,0⟩).jet w z -
      nextZeroPrefixJet (args i) ((H.argument ok i).core.coefficient true 0).value
        u.sign u.band w z =
      transitionRemainderJet (args i) u ((H.inputTruncation ok u i).terms.filter (0 ≤ ·)) w z +
      ∑ a ∈ H.positiveChildren ok u i, weightedRawChildJet (args i) u.sign u.band 0 a w z := by
  have pay := H.demand_next ok adm laws (t := t) u hu fringe zero
  rw [← H.next_zero_jet ok adm args u.sign u.band pay cover room i w]
  rcases u with ⟨sign,j,α,L⟩
  change α = 0 at zero
  subst α
  have hz : z ∈ (args i).domain sign (PacketLabel.child j 0 0) := by
    rw [zero_child_eq]
    exact pay.domain t (args i) (cover i)
  exact nonnegative_transition_increment_jet (args i)
    ⟨sign,j,0,0⟩
    { cutoff := (H.inputTruncation ok ⟨sign,j,0,L⟩ i).cutoff
      deeper := sourcePrefixTruncation_positive (H.argument ok i).core.tree sign j 0 L
      terms := (H.inputTruncation ok ⟨sign,j,0,L⟩ i).terms
      exact_terms := (H.inputTruncation ok ⟨sign,j,0,L⟩ i).exact_terms }
    le_rfl w hz

include hu fringe zero in
/-- Use a single ambient neighborhood for the sum of all the
weighted child functions. The difference from the actual
increment is precisely the original cleaned error.
Source: `04-calculus.tex:95–109,141–173,280–313,632–652`. -/
theorem weighted_sum
    (cover : ∀ i, t.CoverAt (args i).domain (args i).backgroundRawDomain z)
    (room : u.band.val + 1 = M → t.ordinary.value z ∈ H.terminalBox ok)
    {S : Set (ComplexSpace (N+K))} (op : IsOpen S) (inside : t.input z ∈ S) :
    ∃ (V : Set (ComplexSpace (N+K))) (g : ComplexSpace (N+K) → ComplexSpace s),
      IsOpen V ∧ t.input z ∈ V ∧ V ⊆ S ∧ ContDiffOn ℝ (⊤ : ℕ∞) g V ∧
      ∀ i w, ((args i).raw u.sign ⟨u.band.castSucc,0⟩).jet w z -
        nextZeroPrefixJet (args i) ((H.argument ok i).core.coefficient true 0).value u.sign u.band w z -
        complexIndependentJet w (fun x => g x i) (t.input z) =
        transitionRemainderJet (args i) u ((H.inputTruncation ok u i).terms.filter (0 ≤ ·)) w z := by
  obtain ⟨V,Y,opened,mem,sub,smooth,values⟩ :=
    H.weighted_children ok adm laws u hu fringe zero args cover op inside
  let g := fun x i => ∑ a ∈ H.positiveChildren ok u i, Y i a x
  refine ⟨V,g,opened,mem,sub,contDiffOn_pi.mpr fun i => ContDiffOn.sum (fun a _ => smooth i a),?_⟩
  intro i w
  have sum : complexIndependentJet w (fun x => g x i) (t.input z) =
      ∑ a ∈ H.positiveChildren ok u i, weightedRawChildJet (args i) u.sign u.band 0 a w z :=
    (complexIndependentJet_finsum _ (Y i) V opened
      (fun a _ => smooth_jets_differentiable _ _ opened (smooth i a)) w _ mem).trans
      (Finset.sum_congr rfl fun a ha => values i a ha w)
  rw [H.actual_increment ok adm laws u hu fringe zero args cover room i w,sum,add_sub_cancel_right]

#print axioms demand_next
#print axioms actual_increment
#print axioms weighted_sum

end Hilbert16.CleanRoom.RawStack
