import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Pending.CollarSmoothWidth
import Hilbert16.Separation.Pending.GoodSlopeOfPhase
import Hilbert16.Separation.Pending.StateHorizontalPhase
import Hilbert16.Separation.StateSeams
/-!
# Slope and width inputs of the seams of a path-supply state

Every state of the path supply has good contours whose slopes are eventually
exponentially bounded, and collars containing smooth widths with exponentially
bounded derivatives and reciprocals.
Source: 02-flags.tex:581–597; 03-separation.tex:280–290.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Assembly: the slopes from `good_slope_of_horizontal_phase` with the horizontal phase of the
state (`exists_state_horizontal_phase`, a read of the field `AngularGeometry.horizontal_phase`);
the widths from `exists_smooth_collar_width`. Source: 02-flags.tex:581–597; 03-separation.tex:280–290. -/
theorem exists_state_seam_inputs {D : PacketData C} (V : PacketPathSupply C D) (h : V.History)
    (p : Fin m) :
    (∀ sign (j : Fin m), j < p → ∃ c U : ℝ, ∀ u, U < u →
      |deriv (((V.state h).family.test ()).geometry.room sign j).good u| ≤
        Real.exp (c * ((V.state h).family.test ()).path.referenceLog j u)) ∧
    (∀ sign (j : Fin m), j < p → ∃ (w : ℝ → ℝ) (c : ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) w (Set.Ioi (((V.state h).family.test ()).geometry.room sign j).start) ∧
      ∀ u, (((V.state h).family.test ()).geometry.room sign j).start < u →
        0 < w u ∧ w u ≤ (((V.state h).family.test ()).geometry.room sign j).collarWidth u ∧
        |deriv w u| ≤ Real.exp (c * ((V.state h).family.test ()).path.referenceLog j u) ∧
        1 / w u ≤ Real.exp (c * ((V.state h).family.test ()).path.referenceLog j u)) :=
  ⟨fun sign j _ => good_slope_of_horizontal_phase ((V.state h).family.test ()).geometry sign j
      (exists_state_horizontal_phase V h sign j),
    fun sign j _ => exists_smooth_collar_width ((V.state h).family.test ()).geometry sign j⟩

end Hilbert16.Separation
