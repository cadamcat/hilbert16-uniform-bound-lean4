import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.ScheduledPricedLater
/-! # The later scalar on a fixed angular ceiling

A horizontal phase estimate may request the empty word in addition to
the announced words. It uses precisely the same items. Continue the
recorded occurrence on these items and then restrict its angle back
to the fixed ceiling.
Source: `03-separation.tex:91–147,191–205,1335–1354`,
`04-calculus.tex:34–77,199–241,795–817,1068–1087`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.Series

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier C} {growth : PacketRequest m n k b → ℝ}
  {V : ServedChart C} {Y : Fin v → FrameAtom C} {g : Fin v → PacketRequest m n k b → ℝ}
  {D : PreparedListAnswerData V Y g}

theorem PreparedListAnswerData.EntryContinuations.capped
    (serve : D.EntryContinuations) (shape : ∀ e R Q, R.SameGrowthShape Q → g e R = g e Q) (e : Fin v)
    (inside : (Y e).core.realDomain ⊆ C.realDomain)
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) :
    (D.cappedMember shape e inside cap positive).ItemContinuation := by
  have h : ((D.scheduledScalar shape e).withCarrier
      (V.toMember (Y e) inside).carrier rfl rfl rfl).ItemContinuation := serve.scalar shape e
  exact h.atCap (shape e) cap positive

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
