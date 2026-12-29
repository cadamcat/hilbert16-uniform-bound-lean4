import Hilbert16.CleanRoom.Calculus.ZeroLeafRootRooms
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalPhase
/-! # A terminal comparison room chosen before fitting the strip

A finite set of terminal coefficients and earlier siblings fixes a
neighbourhood of the ordinary germ. On every smaller first strip
the root, intermediate steps, and the final two collars fit.
Source: `03-separation.tex:91–112,142–172,1065–1166,1335–1354`,
`04-calculus.tex:34–77,223–241,505–537,561–605`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier C}
  {growth : PacketRequest m n k b → ℝ} {ell : Space m}

theorem exists_scheduledTerminalRoom (Out : PacketCore Tag F n b) (ell : Space m)
    (zero : ∀ p c, c < ell p → ZeroSubtree Out.tree (PacketLabel.child p (prefixCoefficients ell p) c)) :
    ∃ r : ℝ, 0 < r ∧ ∃ K : Set (ComplexSpace n), IsCompact K ∧
      Metric.closedBall (Blueprint.complexify b) r ⊆ K ∧
      TerminalRoomAt Out (packetLastBand Out) ell (ell (packetLastBand Out)) K ∧
      ∀ {C : PacketCore Tag F n b} {g : PacketRequest m n k b → ℝ} {carrier : FamilyCarrier C}
        (P : ScheduledScalarData carrier Out g), P.GuardedLater →
      ∀ seed : P.Answer, (P.working seed).retainedJoins = ∅ →
        (P.working seed).ordinary.larger ⊆ Metric.closedBall (Blueprint.complexify b) r →
        terminalVisitLabels Out (packetLastBand Out) ell ⊆ (P.working seed).labels →
        Nonempty (ScheduledTerminalVisit P seed ell) := by
  let ν := exponentOfCoordinates m ell
  have eq : exponentCoordinates m ν = ell := exponentCoordinates_ofCoordinates _ _
  rw [← eq] at zero ⊢
  obtain ⟨r, hr, room, items⟩ := exists_zero_earlier_rooms Out ν (zero (packetLastBand Out))
  obtain ⟨t, ht, chain⟩ := exists_chainRootFits_room Out ν
  let d := min r t
  let K := Metric.closedBall (Blueprint.complexify b) r
  have small : Metric.closedBall (Blueprint.complexify b) d ⊆ K :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  refine ⟨d, lt_min hr ht, K, isCompact_closedBall _ _, small, room, ?_⟩
  intro C g carrier P later seed joins fits announced
  have closed := closure_minimal fits Metric.isClosed_closedBall
  have chainFits := chain (P.working seed) (closed.trans (Metric.closedBall_subset_closedBall (min_le_right _ _)))
  have bg := items.2.2.2.mono (closed.trans small)
  refine later.terminalVisit seed ν chainFits bg joins announced ?_
  intro R same
  have within : closure R.ordinary.larger ⊆ K := by rw [same]; exact closed.trans small
  exact terminalRequestAt_roomFits R _ R.ordinary within room.1 (room.2.2 (packetLastBand Out))
    (items.2.2.1 R R.ordinary)

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
