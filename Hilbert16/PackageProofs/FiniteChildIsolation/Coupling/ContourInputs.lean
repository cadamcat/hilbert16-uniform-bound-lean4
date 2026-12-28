import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.Coupling.GoodContourSlope
import Hilbert16.PackageProofs.FiniteChildIsolation.Coupling.SmoothCollarWidth
/-!
# Contour inputs of the actual forward state

Every retained state supplies the good-contour slopes and positive smooth
collar widths needed by its joins, before choosing a threshold for the packet
bounds.
Source: 02-flags.tex:581–597; 03-separation.tex:270–294,379–411.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.Coupling

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Slopes and smooth widths for all joins of the same retained state. -/
theorem exists_state_seam_inputs (S : PacketPathState C) (p : Fin m) :
    (∀ sign (j : Fin m), j < p → ∃ c U : ℝ, ∀ u, U < u →
      |deriv ((S.family.test ()).geometry.room sign j).good u| ≤
        Real.exp (c * (S.family.test ()).path.referenceLog j u)) ∧
    (∀ sign (j : Fin m), j < p → ∃ (w : ℝ → ℝ) (c : ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) w (Set.Ioi ((S.family.test ()).geometry.room sign j).start) ∧
      ∀ u, ((S.family.test ()).geometry.room sign j).start < u →
        0 < w u ∧ w u ≤ ((S.family.test ()).geometry.room sign j).collarWidth u ∧
        |deriv w u| ≤ Real.exp (c * (S.family.test ()).path.referenceLog j u) ∧
        1 / w u ≤ Real.exp (c * (S.family.test ()).path.referenceLog j u)) :=
  ⟨fun sign j _ => exists_good_slope (S.family.test ()).geometry sign j,
    fun sign j _ => exists_smooth_collar_width (S.family.test ()).geometry sign j⟩

end Hilbert16.PackageProofs.FiniteChildIsolation.Coupling
