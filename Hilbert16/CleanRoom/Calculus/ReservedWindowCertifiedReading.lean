import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakeningData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.CertifiedWindowRecut
import Hilbert16.CleanRoom.Calculus.PathCalibrationWindow
/-! # Certified points of a literal reading -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W Q : PacketRequest m n k b}

/-- Cutting a prepared test down to the reading request keeps the same
calibration column and tuning. Source: `04-calculus.tex:42–57,795–797`. -/
theorem CertifiedPathWindow.on_weaker_request
    {O : PacketTest F n b W} {B : PacketTest F n b Q} (held : CertifiedPathWindow O B) (fit : R.Refines Q) :
    CertifiedPathWindow O (B.weaken fit) := by
  obtain ⟨column, tuning, old, selected⟩ := held.calibration
  obtain ⟨s, q, G, atColumn, rules, tune, marks, rising, reached⟩ := selected
  have cut : B.workingAnchor - Q.backstep ≤ B.workingAnchor - R.backstep :=
    sub_le_sub_left fit.2.2.2.2.2.2.2.2.2.2.1 _
  exact ⟨held.free_log, held.anchor_le, held.anchor_shift, column, tuning, old,
    s, q, G, atColumn, rules, tune, marks, rising, reached.trans cut⟩

/-- After the literal cut, weakening the admitted test keeps all
comparisons at the prescribed point, including its preceding side.
Source: `03-separation.tex:106–112,132–147`; `04-calculus.tex:795–817`. -/
theorem CertifiedPointClauses.on_weaker_request
    {O : PacketTest F n b W} {B : PacketTest F n b Q} {E : PacketEvaluation C B}
    {lift : Bool → Fin m → Tag} {sign : Bool} {j : Fin m} {z : ℂ}
    (held : CertifiedPointClauses O lift B E sign j z) (fit : R.Refines Q)
    {E' : PacketEvaluation C (B.weaken fit)} (lifts : E'.lift = E.lift)
    (past : B.workingAnchor - R.backstep < z.re) :
    CertifiedPointClauses O lift (B.weaken fit) E' sign j z := by
  obtain ⟨input, mark, rates, logs, room, error, previous⟩ := held
  exact ⟨input, lifts.trans mark, rates, logs, B.mem_weaken_domain fit room past, error, previous⟩

#print axioms CertifiedPathWindow.on_weaker_request
#print axioms CertifiedPointClauses.on_weaker_request

end Hilbert16.CleanRoom
