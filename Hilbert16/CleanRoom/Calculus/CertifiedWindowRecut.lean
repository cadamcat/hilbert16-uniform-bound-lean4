import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.BoundedStripReadback
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedPathWindowReads
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.PathCalibrationWindow
/-! # Exact certified points after a physical cut is advanced -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}

/-- The selected calibration is kept at every later physical cut of the
same test. -/
theorem CertifiedPathWindow.on_restriction {O : PacketTest F n b W} {T U : PacketTest F n b R} {s a : ℝ}
    (held : CertifiedPathWindow O T) (cut : PacketTestStartRestriction T U s a)
    (later : T.workingAnchor - R.backstep ≤ U.workingAnchor - R.backstep) : CertifiedPathWindow O U := by
  obtain ⟨column, tuning, old, selected⟩ := held.calibration
  obtain ⟨S, q, B, atColumn, rules, tune, marks, rising, reached⟩ := selected
  refine ⟨cut.path.symm ▸ held.free_log, cut.path.symm ▸ held.anchor_le, cut.path.symm ▸ held.anchor_shift,
    column, tuning, old, ?_⟩
  have ready : PathCalibrationAt T.path (U.workingAnchor - R.backstep) column tuning :=
    ⟨S, q, B, atColumn, rules, tune, marks, rising, reached.trans later⟩
  exact cut.path.symm ▸ ready

/-- A restriction does not change the exact comparison at a column in
its remaining room, including the read on the preceding side.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:795–817`. -/
theorem CertifiedPointClauses.on_restriction {O : PacketTest F n b W} {T U : PacketTest F n b R} {s a : ℝ}
    {E : PacketEvaluation C T} {E' : PacketEvaluation C U} {lift : Bool → Fin m → Tag}
    {sign : Bool} {j : Fin m} {z : ℂ} (held : CertifiedPointClauses O lift T E sign j z)
    (cut : PacketTestStartRestriction T U s a) (lifts : E'.lift = E.lift) (past : s < z.re) :
    CertifiedPointClauses O lift U E' sign j z := by
  obtain ⟨input, mark, rates, logs, room, error, previous⟩ := held
  refine ⟨?_, lifts.trans mark, cut.path.symm ▸ rates, cut.path.symm ▸ logs, ?_, ?_, fun hj high => ?_⟩
  · rwa [cut.input]
  · rw [cut.domains sign j]
    exact ⟨room, past⟩
  · rwa [cut.error]
  · rw [(cut.rooms sign ⟨j.val - 1, by omega⟩).1, cut.input]
    exact previous hj high

#print axioms CertifiedPathWindow.on_restriction
#print axioms CertifiedPointClauses.on_restriction

end Hilbert16.CleanRoom
