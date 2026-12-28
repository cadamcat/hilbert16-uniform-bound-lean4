import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.GeneratedSteps
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedStart
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotionResponse
import Hilbert16.CleanRoom.QuietEnd
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.ThicknessEquation
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.ComparePlaced
import Hilbert16.CleanRoom.Tools.Sel.ComparisonRow
import Hilbert16.CleanRoom.Tools.Sel.FreezeClose
import Hilbert16.CleanRoom.Tools.Sel.GeneratorRoom
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.InputComparison
import Hilbert16.CleanRoom.Tools.Sel.LiftedThrough
import Hilbert16.CleanRoom.Tools.Sel.OpeningReadings
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PairedPrefix
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.PromotionReadings
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.SelectedComparison
import Hilbert16.CleanRoom.Tools.Sel.StartSlices
import Hilbert16.CleanRoom.Tools.Sel.TrialCompare
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.Retest.PrefixSupport
/-! # The initial pair of a chronological lift, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:233–245,254–281,319–332,345–400,425–435`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r order cnt : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 1500000 in

theorem lifted_start_projection_sel (calculus : Packages.FormulaPacketClosure source)
    {powers : Powers} (moderate : R.Moderate powers order) [R.LowerRoomAcross fr R.referenceTransverse powers.availableSource] [R.StartSlices]
    (γ : Fin cnt → Space J.m) (nonneg : ∀ i, 0 ≤ exponentOfCoordinates J.m (γ i))
    (budget accuracy pw : ℕ) (large : powers.availableSource ≤ pw) (one : 1 ≤ pw) :
    Reached source fun E =>
      ∃ (V : Segment X I E) (time : ℕ → ℕ)
        (p : CommonInputs J E R.mode.fresh) (proj : CommonInputs J I 1),
        R.liftedThroughSel fr V V.sameFree time R.ambientReferenceTransverse pw order accuracy 0 ∧
        R.generated E ∧ (R.mode.fresh = 1 → V.quietEnd) ∧ R.storedReverse V.earlier (2 * budget + 2) γ ∧
        (∀ x, proj.project (V.atStart x) = p.project x) ∧
        R.comparedSel fr V (Or.inl rfl : J.Earlier J) C.earlier p proj time
          R.ambientReferenceTransverse pw budget γ := by
  obtain ⟨step, mode⟩ : ∃ step, R.mode = step := ⟨_, rfl⟩
  cases step with
  | thickness a u floor =>
    obtain ⟨T', m', k', n', d', F', b', Y', B', H, V, time, p, proj, fresh, retain,
      _, reads, stored, valid, ordered, made, quiet, paired, equation, stable, reverseSlots, read, room, slices, row⟩ :=
      opening_with_readings_sel (fr := fr) calculus mode moderate γ nonneg budget accuracy pw large one
    refine ⟨T', m', k', n', d', F', b', Y', B', H, V, time, p, proj,
      ⟨reads, stored, valid, ordered, paired, V.earlier, Or.inl rfl, ?_, ?_, room, slices⟩, made, fun _ => quiet, reverseSlots,
      read, row⟩
    · rw [← retain]
      exact stable
    · rw [openingEquation, mode]
      exact ⟨fresh, equation⟩
  | promotion d a q ξ =>
    obtain ⟨T', m', k', n', d', F', b', Y', B', H, V, time, p, proj, retain,
      _, reads, stored, valid, ordered, made, paired, equation, stable, reverseSlots, read, room, slices, row⟩ :=
      promotion_with_readings_sel (fr := fr) calculus mode moderate γ nonneg budget accuracy pw large one
    refine ⟨T', m', k', n', d', F', b', Y', B', H, V, time, p, proj,
      ⟨reads, stored, valid, ordered, paired, V.earlier, Or.inl rfl, ?_, ?_, room, slices⟩, made, (by rw [mode]; intro h; cases h), reverseSlots,
      read, row⟩
    · rw [← retain]
      exact stable
    · rw [openingEquation, mode]
      exact equation

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.lifted_start_projection_sel
