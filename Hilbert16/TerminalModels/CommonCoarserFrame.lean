import Mathlib.Data.Finset.Max
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.TerminalModels.LaterFrameBasic
/-! # A common coarser frame for finitely many frames -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Finset

/-- Finitely many frames have a common coarser frame. -/
theorem exists_common_coarser_frame {n : ℕ} (G : Fin n → TerminalAnalyticFrame) :
    ∃ H : TerminalAnalyticFrame, ∀ j, FrameCoarser (G j) H := by
  by_cases hn : n = 0
  · refine ⟨unitFrame, fun j => (Fin.cast hn j).elim0⟩
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hpos⟩, mem_univ _⟩
    obtain ⟨jCount, -, hCount⟩ := exists_max_image univ
      (fun j => (G j).profileCountBound) hne
    obtain ⟨jArg, -, hArg⟩ := exists_max_image univ
      (fun j => (G j).argumentCountBound) hne
    obtain ⟨jBound, -, hBound⟩ := exists_max_image univ
      (fun j => (G j).analyticBound) hne
    obtain ⟨jRoom, -, hRoom⟩ := exists_min_image univ
      (fun j => (G j).room) hne
    obtain ⟨jMargin, -, hMargin⟩ := exists_min_image univ
      (fun j => (G j).regularMargin) hne
    obtain ⟨jRate, -, hRate⟩ := exists_min_image univ
      (fun j => (G j).rateMargin) hne
    refine ⟨{
      clockPowers := (univ : Finset (Fin n)).biUnion fun j => (G j).clockPowers
      statePowers := (univ : Finset (Fin n)).biUnion fun j => (G j).statePowers
      profilePowers := (univ : Finset (Fin n)).biUnion fun j => (G j).profilePowers
      profileCountBound := (G jCount).profileCountBound
      argumentCountBound := (G jArg).argumentCountBound
      analyticBound := (G jBound).analyticBound
      analyticBound_positive := (G jBound).analyticBound_positive
      room := (G jRoom).room
      room_positive := (G jRoom).room_positive
      regularMargin := (G jMargin).regularMargin
      regularMargin_positive := (G jMargin).regularMargin_positive
      rateMargin := (G jRate).rateMargin
      rateMargin_positive := (G jRate).rateMargin_positive }, ?_⟩
    intro j
    refine ⟨?_, ?_, ?_, hCount j (mem_univ j), hArg j (mem_univ j),
      hBound j (mem_univ j), hRoom j (mem_univ j), hMargin j (mem_univ j),
      hRate j (mem_univ j)⟩
    · intro q hq
      exact mem_biUnion.mpr ⟨j, mem_univ j, hq⟩
    · intro q hq
      exact mem_biUnion.mpr ⟨j, mem_univ j, hq⟩
    · intro q hq
      exact mem_biUnion.mpr ⟨j, mem_univ j, hq⟩

end Hilbert16.TerminalModels
