import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CleanedTransitionIdentity
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.WeightedChildRepresentatives
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticDemand
import Hilbert16.CleanRoom.AnalyticPrefix
import Hilbert16.CleanRoom.AnalyticWindows
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InputLabels
import Hilbert16.CleanRoom.PaidSamples
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
/-! # Input children of analytic transitions after arbitrary earlier zero choices -/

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

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))
  {R : PacketRequest M N K c} {r : ℕ}
  {t : PacketTest G N c (H.analyticDemand ok adm laws R r).working}
  (u : TransitionRequest M)

def inputTruncation (ok : ∀ i, (H.packet (fs i)).isSome) (u : TransitionRequest M) (i : Fin s) :=
  sourcePrefixTruncation (H.argument ok i).core.tree u.sign u.band 0 u.budget

def positiveChildren (ok : ∀ i, (H.packet (fs i)).isSome) (u : TransitionRequest M) (i : Fin s) :=
  (H.inputTruncation ok u i).terms.filter (0 < ·)

/-- Every positive child in an input's zero-prefix truncation
occurs in the simultaneous analytic demand on the very fringe
that consumes it. There is no separate requirement that the
previous zero path was an original child path.
Source: `04-calculus.tex:95–109,245–285,632–652`. -/
theorem demand_positive_child (hu : u ∈ R.transitions)
    {z : ℂ} (fringe : z ∈ (t.geometry.room u.sign u.band).fringe)
    (zero : u.prefixValues = 0) (i : Fin s) (a : ℝ) (ha : a ∈ H.positiveChildren ok u i) :
    Paid t u.sign (PacketLabel.child u.band 0 a) z := by
  let Q := H.analyticWindows ok adm laws R
  let I := H.inputPlan ok adm laws Q.working
  have ref : Q.working.Refines (H.analyticDemand ok adm laws R r).working :=
    I.refines.trans (H.demand_paid ok adm laws R r)
  obtain ⟨hit,pos⟩ := Finset.mem_filter.mp ha
  obtain ⟨child,small⟩ := ((H.inputTruncation ok u i).exact_terms a).mp hit
  have restrictedFringe : z ∈ ((t.weaken ref).geometry.room u.sign u.band).fringe := by
    rw [t.weaken_room_of_backstep ref rfl u.sign u.band]
    exact fringe
  have pay := H.window_child ok adm laws u hu (t.weaken ref) restrictedFringe a
    (((sourcePrefixTruncation _ _ _ _ _).exact_terms a).mpr ⟨by
      rw [zero]; exact H.analyticTree_owning ok adm laws _ _ i a pos child,small⟩)
  rw [zero] at pay
  exact (paid_iff_mainDemandAt _).mpr
    (PacketTest.mainDemandAt_of_weaken ref ((paid_iff_mainDemandAt _).mp pay))

/-- Simultaneous smooth representatives for weighted children
and every independent jet. The exponential uses the actual
owning logarithm. Source: `04-calculus.tex:141–173,280–313,632–652`. -/
theorem weighted_children (hu : u ∈ R.transitions)
    {z : ℂ} (fringe : z ∈ (t.geometry.room u.sign u.band).fringe)
    (zero : u.prefixValues = 0)
    (args : ∀ i, PacketEvaluation (H.cutArgument ok adm i) t)
    (cover : ∀ i, t.CoverAt (args i).domain (args i).backgroundRawDomain z)
    {S : Set (ComplexSpace (N+K))} (op : IsOpen S) (inside : t.input z ∈ S) :
    ∃ (V : Set (ComplexSpace (N+K))) (Y : Fin s → ℝ → ComplexSpace (N+K) → ℂ),
      IsOpen V ∧ t.input z ∈ V ∧ V ⊆ S ∧
      (∀ i a, ContDiffOn ℝ (⊤ : ℕ∞) (Y i a) V) ∧
      ∀ i a, a ∈ H.positiveChildren ok u i → ∀ w,
        complexIndependentJet w (Y i a) (t.input z) =
          weightedRawChildJet (args i) u.sign u.band 0 a w z :=
  exists_common_weighted_raw_child_jet_room (H.analyticTuple ok adm laws) args u.sign u.band
    (H.positiveChildren ok u) fringe.1
    (fun i a ha => (H.demand_positive_child ok adm laws u hu fringe zero i a ha).domain t (args i) (cover i))
    op inside

#print axioms demand_positive_child
#print axioms weighted_children

end Hilbert16.CleanRoom.RawStack
