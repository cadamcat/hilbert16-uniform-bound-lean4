import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.SolvedColumnCurves
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
/-! # The real sweeps in a smaller ordinary chart

The same real curves read the original sweep at their original values
when the smaller chart preserves the backgrounds.
Source: `04-calculus.tex:101–127,623–652,1077–1087`.
-/
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C D : PacketCore Tag F n b} {σ : Type}

/-- A sweep reads a smaller chart carrying the same real backgrounds.
The chosen value on that chart agrees with the original sweep along
every curve where the sweep is used. -/
def CurveSweeps.onSubchart (S : CurveSweeps C σ)
    (room : D.realDomain ⊆ C.realDomain)
    (background : ∀ x ∈ D.realDomain, D.realBackgroundFunction x = C.realBackgroundFunction x)
    (value : σ → Space (n + k) → ℝ)
    (same : ∀ c x, x ∈ D.realDomain → value c x = S.value c x) : CurveSweeps D σ where
  value := value
  owner := S.owner
  offset := S.offset
  period := S.period
  period_positive := S.period_positive
  near := S.near
  near_open := S.near_open
  near_mem := S.near_mem
  order := S.order
  far {n₁ b₁ R₁ ι} A jet taylor tuned box compact fit M := by
    obtain ⟨K, nonnegative, far⟩ := S.far A jet taylor tuned box compact fit M
    refine ⟨K, nonnegative, fun X V => ?_⟩
    obtain ⟨H, common, sweep⟩ := far X V
    refine ⟨H, common, fun i x a length past curve c s t hs ht => ?_⟩
    have larger (u : ℝ) (hu : u ∈ Icc a (a + length)) := (curve u hu).2
    have ref (u : ℝ) (hu : u ∈ Icc a (a + length)) : RealCurveAt C (A.test i).path x box S.order M u :=
      { larger u hu with
        real_room := room (larger u hu).real_room
        background := (larger u hu).background.trans (background _ (larger u hu).real_room) }
    obtain ⟨y, smooth, derivative, reads⟩ := sweep i x a length past (fun u hu => ⟨(curve u hu).1, ref u hu⟩) c s t hs ht
    refine ⟨y, smooth, derivative, fun u hu => ?_⟩
    obtain ⟨valueAt, rest⟩ := reads u hu
    have atCurve := larger u ⟨hs.le.trans hu.1, hu.2.trans ht.le⟩
    exact ⟨valueAt.trans (same c _ atCurve.real_room).symm, rest⟩

#print axioms CurveSweeps.onSubchart

end Hilbert16.CleanRoom
