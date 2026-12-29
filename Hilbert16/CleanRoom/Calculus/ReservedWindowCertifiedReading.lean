import Hilbert16.CleanRoom.Calculus.CertifiedWindowRecut
/-! # Certified points of a literal reading -/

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

end Hilbert16.CleanRoom
