import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.OneRateLayers.Pending.CompactComplexExtension
/-!
# Holomorphic chart backgrounds exist
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Pick `r > 0` with `closedBall b (2r) ⊆ C.ordinaryDomain` (open set, `Metric.isOpen_iff`), radius `r`. For each `l : Fin m` apply `exists_complexExtension_near_compact` (Pending/CompactComplexExtension.lean) to `t ↦ C.background t l` (`C.background_analytic` composed with the evaluation, analytic) on `U = C.ordinaryDomain`, `K = closedBall b r` (`isCompact_closedBall`); get `W l`, `V l`. Domain `⋂ l, W l` (finite intersection, open); background `w ↦ fun l => V l w`. `complexify = realIntoComplex`. Real agreement from the last clause. -/
/-- Every real flag chart has holomorphic backgrounds near a closed ordinary ball around its germ point. -/
theorem nonempty_flagChartExtension (C : RealFlagCoordinates F n b) :
    Nonempty (FlagChartExtension C) := by
  classical
  obtain ⟨ε, hε, hεball⟩ :=
    Metric.isOpen_iff.mp C.ordinary_open b C.ordinary_contains
  let r : ℝ := ε / 4
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have h2r : 2 * r < ε := by
    dsimp [r]
    linarith
  have hlarge : Metric.closedBall b (2 * r) ⊆ C.ordinaryDomain := by
    intro t ht
    apply hεball
    exact Metric.mem_ball.mpr
      (lt_of_le_of_lt (Metric.mem_closedBall.mp ht) h2r)
  have hK : Metric.closedBall b r ⊆ C.ordinaryDomain := by
    intro t ht
    apply hlarge
    apply Metric.mem_closedBall.mpr
    exact le_trans (Metric.mem_closedBall.mp ht) (by linarith [hr])
  have hbackground (l : Fin m) :
      AnalyticOnNhd ℝ (fun t => C.background t l) C.ordinaryDomain :=
    (analyticOnNhd_pi_iff.mp C.background_analytic) l
  have hext (l : Fin m) :
      ∃ (W : Set (ComplexSpace n)) (V : ComplexSpace n → ℂ), IsOpen W ∧
        (∀ t ∈ Metric.closedBall b r, Hilbert16.ComplexExtension.realIntoComplex t ∈ W) ∧
        AnalyticOnNhd ℂ V W ∧
        ∀ t : Space n, Hilbert16.ComplexExtension.realIntoComplex t ∈ W →
          t ∈ C.ordinaryDomain ∧
            V (Hilbert16.ComplexExtension.realIntoComplex t) = (C.background t l : ℂ) := by
    exact exists_complexExtension_near_compact C.ordinary_open (hbackground l)
      (isCompact_closedBall b r) hK
  choose W V hWopen hWK hVanalytic hVreal using hext
  let D : Set (ComplexSpace n) := ⋂ l : Fin m, W l
  have hDopen : IsOpen D := by
    exact isOpen_iInter_of_finite fun l => hWopen l
  refine ⟨⟨r, hr, hK, D, hDopen, ?_, (fun w l => V l w), ?_, ?_⟩⟩
  · intro t ht
    simp only [D, Set.mem_iInter]
    intro l
    rw [show complexify t = Hilbert16.ComplexExtension.realIntoComplex t from rfl]
    apply hWK l t
    apply Metric.mem_closedBall.mpr
    exact le_of_lt (Metric.mem_ball.mp ht)
  · intro l w hw
    have hwl : w ∈ W l := Set.mem_iInter.mp hw l
    simpa using hVanalytic l w hwl
  · intro t ht l
    have htl : t ∈ Metric.closedBall b r := by
      apply Metric.mem_closedBall.mpr
      exact le_of_lt (Metric.mem_ball.mp ht)
    rw [show complexify t = Hilbert16.ComplexExtension.realIntoComplex t from rfl]
    have hw : Hilbert16.ComplexExtension.realIntoComplex t ∈ W l := hWK l t htl
    simpa using (hVreal l t hw).2

end Hilbert16.OneRateLayers
