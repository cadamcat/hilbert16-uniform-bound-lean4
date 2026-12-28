import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FirstLeafBackgroundDomains
import Hilbert16.CleanRoom.Calculus.PreparedLeafCut
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.ScheduledNegativeLabelSelection
import Hilbert16.CleanRoom.Calculus.ScheduledParentEntries
import Hilbert16.CleanRoom.Calculus.ScheduledPhaseChoices
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledScalarLater
import Hilbert16.CleanRoom.Calculus.TerminalRequestSchedule
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.TerminalRequestAt
/-! # Announcing the terminal coefficients on the first strip

The final comparison visits two main collars at the last band.
List its terminal coefficients before the first join. The terminal
request keeps that list. Its collar uses are local to the fresh band,
and the parents of its transitions come from the preceding step.
Source: `03-separation.tex:91–112,142–172,1118–1166,1335–1354`,
`04-calculus.tex:34–77,223–241,505–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier C}
  {growth : PacketRequest m n k b → ℝ} {P : ScheduledScalarData carrier Out growth}

open scoped Classical in
def terminalVisitLabels (C : PacketCore Tag F n b) (p : Fin m) (ell : Space m) :
    Finset (Bool × PacketLabel m) :=
  {(true, PacketLabel.child p (prefixCoefficients ell p) (ell p)),
    (false, PacketLabel.child p (prefixCoefficients ell p) (ell p))} ∪
      (laterChildLabels C p ell (ell p) true ∪ laterChildLabels C p ell (ell p) false)

theorem ScheduledPrefix.seedRefines {seed parent : P.Answer} {ell : Space m} {p : Fin m}
    (steps : ScheduledPrefix P seed ell p parent) :
    (P.working seed).Refines (P.working parent) := by
  induction steps with
  | first root => exact root.extension.1
  | advance _ _ _ along ih => exact ih.trans along.extension.1

theorem heldDemandsKept_terminalPhase (R : PacketRequest m n k b)
    (p : Fin m) (ell : Space m) (step : ℝ)
    (held : ∀ j ∈ R.retainedJoins, j < p) (phase : [] ∈ R.derivatives)
    (parents : PhaseParents R p ell)
    (_announced : terminalVisitLabels Out p ell ⊆ R.labels) :
    HeldDemandsKept R (withPhase (terminalRequestAt Out R p ell (ell p) R.ordinary) step) := by
  classical
  refine ⟨fun _ => ?_, ⟨fun _ _ _ label _ => label, ?_, fun _ _ _ hr => Or.inl hr, ?_, ?_⟩, ?_⟩
  · change insert [] R.derivatives ⊆ R.derivatives
    exact Finset.insert_subset_iff.mpr ⟨phase, Finset.Subset.rfl⟩
  · intro j hj u used position
    change u ∈ R.domainUses ++ [⟨true, PacketLabel.child p (prefixCoefficients ell p) (ell p), none, p, .collar⟩,
      ⟨false, PacketLabel.child p (prefixCoefficients ell p) (ell p), none, p, .collar⟩] at used
    rcases List.mem_append.mp used with old | new
    · exact old
    simp only [List.mem_cons, List.not_mem_nil, or_false] at new
    rcases new with rfl | rfl <;> simp [not_le_of_gt (held j hj)] at position
  · intro j _ t chosen _ fresh
    change t ∈ R.transitions ++ [⟨true, p, prefixCoefficients ell p, childBudget (ell p)⟩,
      ⟨false, p, prefixCoefficients ell p, childBudget (ell p)⟩] at chosen
    rcases List.mem_append.mp chosen with old | child
    · exact (fresh old).elim
    simp only [List.mem_cons, List.not_mem_nil, or_false] at child
    rcases child with rfl | rfl
    · exact parents p le_rfl true
    · exact parents p le_rfl false
  · intro j hj t chosen before
    change t ∈ R.transitions ++ [⟨true, p, prefixCoefficients ell p, childBudget (ell p)⟩,
      ⟨false, p, prefixCoefficients ell p, childBudget (ell p)⟩] at chosen
    rcases List.mem_append.mp chosen with old | child
    · exact old
    simp only [List.mem_cons, List.not_mem_nil, or_false] at child
    rcases child with rfl | rfl <;> exact (not_le_of_gt (held j hj) before).elim
  · intro j hj
    refine ⟨fun _ mem fresh => (fresh mem).elim, ?_,
      fun t mem fresh deep => parents.steps (a := childBudget (ell p)) mem fresh deep⟩
    intro u used fresh owned later
    change u ∈ R.domainUses ++ [⟨true, PacketLabel.child p (prefixCoefficients ell p) (ell p), none, p, .collar⟩,
      ⟨false, PacketLabel.child p (prefixCoefficients ell p) (ell p), none, p, .collar⟩] at used
    have extra := (List.mem_append.mp used).resolve_left fresh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at extra
    rcases extra with rfl | rfl
    · exact Or.inr (parents.collar true (ell p) (held j hj))
    · exact Or.inr (parents.collar false (ell p) (held j hj))

structure ScheduledTerminalVisit (P : ScheduledScalarData carrier Out growth)
    (seed : P.Answer) (ell : Space m) where
  parent : P.Answer
  chain : ScheduledPrefix P seed ell (packetLastBand Out) parent
  finish : ScheduledPhaseSelection P parent (terminalRequestAt Out (P.working parent) (packetLastBand Out) ell
    (ell (packetLastBand Out)) (P.working parent).ordinary)

theorem ScheduledScalarData.GuardedLater.terminalVisit (service : P.GuardedLater)
    (seed : P.Answer) (ν : Retest.FlagExponent m)
    (fits : ChainRootFitsAt Out (P.working seed) ν)
    (bg : PacketLeafBackgroundRoom Out (exponentCoordinates m ν) (closure (P.working seed).ordinary.larger))
    (joinless : (P.working seed).retainedJoins = ∅)
    (announced : terminalVisitLabels Out (packetLastBand Out) (exponentCoordinates m ν) ⊆ (P.working seed).labels)
    (ordinary : ∀ R : PacketRequest m n k b, R.ordinary.larger = (P.working seed).ordinary.larger →
      let ell := exponentCoordinates m ν
      OrdinaryRoomFits Out R (terminalRequestAt Out R (packetLastBand Out) ell (ell (packetLastBand Out)) R.ordinary)) :
    Nonempty (ScheduledTerminalVisit P seed (exponentCoordinates m ν)) := by
  let p := packetLastBand Out
  let ell := exponentCoordinates m ν
  obtain ⟨parent, joins, room, ⟨chain⟩⟩ := service.exists_finitePrefixSchedule seed ν fits joinless p
  let R := P.working parent
  let ask := terminalRequestAt Out R p ell (ell p) R.ordinary
  have before (j : Fin m) (held : j ∈ R.retainedJoins) : j < p := by
    rw [joins] at held
    exact (Finset.mem_filter.mp held).2
  have same : R.withRoom ask.ordinary = R := by
    change R.withRoom R.ordinary = R
    cases R
    rfl
  have extension := terminalRequestAt_extension (C := Out) R p ell before (ell p) R.ordinary subset_rfl subset_rfl
  have kept := heldDemandsKept_terminalPhase R p ell (R.backstep + 1) before chain.phase chain.parents
    (announced.trans chain.seedRefines.1)
  obtain ⟨last⟩ := service.exists_phaseSelection parent ask extension kept
    (by rw [same]; exact ordinary R room)
    (by rw [same]; exact bg.terminalFits R.refines_refl (by rw [room]) p R.ordinary)
  exact ⟨⟨parent, chain, last⟩⟩

#print axioms heldDemandsKept_terminalPhase
#print axioms ScheduledScalarData.GuardedLater.terminalVisit

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
