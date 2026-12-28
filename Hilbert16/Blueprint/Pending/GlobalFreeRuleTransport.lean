import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
/-! # Transport of explicit free rules with retained global functions -/

noncomputable section

namespace Hilbert16.Blueprint

/- Source: 02-flags.tex:288–336,389–392; 03-separation.tex:106–112,959–980.
Keep the same sequence/index/backstep/tunings and rewrite all four rule
alternatives along the four global equalities.
For scale at anchor-B unfold FreePath.scale and use referenceLog equality.
All identities are global, so no relation between path domains is needed. -/
theorem followsFreeRules_of_same_functions {m k : ℕ} {F : FlagSignature m k}
    (P Q : FreePath F) (hfree : P.freeLog = Q.freeLog)
    (hreference : P.referenceLog = Q.referenceLog)
    (huncapped : P.uncappedAnchor = Q.uncappedAnchor) (hanchor : P.anchor = Q.anchor) :
    FollowsFreeRules P → FollowsFreeRules Q := by
  rintro ⟨A, q, B, tuning, hP⟩
  refine ⟨A, q, B, tuning, fun l => ?_⟩
  -- the capped alternative reads the free-child scale only at the fixed anchor
  have hscale : ∀ c : Fin k,
      Q.scale (F.freeNode c) (P.anchor - B) = P.scale (F.freeNode c) (P.anchor - B) := by
    intro c
    simp only [FreePath.scale, hreference]
  simpa only [GlobalFreeNodeRule, ← hfree, ← huncapped, ← hanchor, hscale] using hP l

end Hilbert16.Blueprint
