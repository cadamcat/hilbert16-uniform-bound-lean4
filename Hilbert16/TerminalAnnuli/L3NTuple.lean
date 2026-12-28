import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.L3Frame
import Hilbert16.TerminalAnnuli.L3FwdBwd
import Hilbert16.TerminalAnnuli.L3GridM
import Hilbert16.TerminalAnnuli.L3GridO
import Hilbert16.TerminalAnnuli.L3MxBase
import Hilbert16.TerminalAnnuli.L3PathData
import Hilbert16.TerminalAnnuli.L3PathFull
import Hilbert16.TerminalAnnuli.L3PathPack
import Hilbert16.TerminalAnnuli.L3RouteFacts
import Hilbert16.TerminalAnnuli.L3SpecData
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# One-rate tuples of interior stretches

The one-rate tuple (ordinary block and slope, slow amplitudes at the start,
clock-ratio length) of any interior stretch of an actual passage lies in the
one-rate center set, as for the main stretch of a long passage.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint
open scoped Real

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The actual one-rate tuple of an interior stretch lies in the one-rate
center set. -/
theorem l3_layer_tuple_mem (C : LogChartAtlas P) {ε : ℝ} {N : AnnulusData P ε}
    (F : TerminalAnalyticFrame) (Z : L3CellData C N) {κ : ℚ}
    (R : L3Rates Z.S0 (l3aq C N) N.profiles.statePower κ)
    {nL nR : ℕ} (I : LogLayerIdx nL nR Z.S0.card N.profiles.count)
    (hIβ : I.β = N.profiles.statePower) (hIκ : I.κ = κ)
    (hIs : ∀ s, I.τ (.inr (.inr s)) ∈ Z.S0)
    (q : Space N.factor.ordinaryCount) (sl : ℝ) (hRslope : R.slope = sl)
    (Wmax θa θb : ℝ)
    {i j : Fin C.count} {V : PolynomialVectorField} {γ : ℝ → Plane} {α β : ℝ}
    (PD : L3Path Z R i j V γ α β)
    (hord : ‖N.factor.ordinary (A.parameter V) - q‖ ≤ frameDelta F / 8)
    (ha : θa ∈ Icc ((C.sign : ℝ) * logClockAlong P V γ α) ((C.sign : ℝ) * logClockAlong P V γ β))
    (hb : θb ∈ Icc ((C.sign : ℝ) * logClockAlong P V γ α) ((C.sign : ℝ) * logClockAlong P V γ β))
    (hab : θa ≤ θb) (hW : PD.s * (θb - θa) ≤ Wmax) :
    (Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V)) ((κ : ℝ) * PD.s),
      (fun s' => annulusChiD N (A.parameter V) (I.τ (.inr (.inr s'))) *
        Real.exp ((l3aq C N (I.τ (.inr (.inr s'))) : ℝ) *
            θa +
          ((I.β (I.τ (.inr (.inr s')))) : ℝ) * PD.Wt θa)),
      (I.κ : ℝ) * ((κ : ℝ) * PD.s) * (θb - θa)) ∈
      l3OneSet F I q sl (Z.y0 * Real.exp (R.βmax * (2 * Z.Zb R.slope R.am))) Wmax := by
  set θα := (C.sign : ℝ) * logClockAlong P V γ α with hθα
  set θβ := (C.sign : ℝ) * logClockAlong P V γ β with hθβ
  have hκ2 : (κ : ℝ) * κ = 1 := by
    rcases R.κ_cases with h | h <;> simp [h]
  have hIκr : (I.κ : ℝ) = κ := by rw [hIκ]
  have hs0 := PD.s_pos.le
  have hW0 : 0 ≤ PD.s * (θb - θa) := mul_nonneg hs0 (by linarith)
  have hWe : (I.κ : ℝ) * ((κ : ℝ) * PD.s) * (θb - θa) =
      PD.s * (θb - θa) := by
    rw [hIκr, ← mul_assoc, hκ2, one_mul]
  have hZ : 0 ≤ Z.Zb R.slope R.am := by
    have := PD.disp θα (left_mem_Icc.mpr PD.inc.le)
    exact le_trans (abs_nonneg _) this
  refine ⟨⟨?_, ?_⟩, fun s' => ?_, ⟨?_, ?_⟩⟩
  · show ‖Fin.init (Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V))
      ((κ : ℝ) * PD.s)) - q‖ ≤ frameDelta F / 8
    rw [Fin.init_snoc]
    exact hord
  · show |Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V))
      ((κ : ℝ) * PD.s) (Fin.last _)| ≤ sl
    rw [Fin.snoc_last, abs_mul, R.κ_abs, one_mul, abs_of_pos PD.s_pos, ← hRslope]
    exact PD.s_le
  · show |annulusChiD N (A.parameter V) (I.τ (.inr (.inr s'))) *
        Real.exp ((l3aq C N (I.τ (.inr (.inr s'))) : ℝ) * (θa) +
          ((I.β (I.τ (.inr (.inr s')))) : ℝ) * PD.Wt (θa))| *
      Real.exp (max 0 (slowRate I s' * ((I.κ : ℝ) * ((κ : ℝ) * PD.s) *
        (θb - θa)))) ≤
      Z.y0 * Real.exp (R.βmax * (2 * Z.Zb R.slope R.am))
    have hm1 : θa ∈ Icc θα θβ := ha
    have hm2 : θb ∈ Icc θα θβ := hb
    have hrate : slowRate I s' * ((I.κ : ℝ) * ((κ : ℝ) * PD.s) * (θb - θa)) =
        ((N.profiles.statePower (I.τ (.inr (.inr s'))) : ℚ) : ℝ) * ((κ : ℝ) * PD.s) *
          (θb - θa) := by
      unfold slowRate
      rw [hIβ, hIκr]
      have e : ((N.profiles.statePower (I.τ (.inr (.inr s'))) : ℚ) : ℝ) * (κ : ℝ) *
          ((κ : ℝ) * ((κ : ℝ) * PD.s) * (θb - θa)) =
          ((N.profiles.statePower (I.τ (.inr (.inr s'))) : ℚ) : ℝ) * (((κ : ℝ) * κ) *
            ((κ : ℝ) * PD.s)) * (θb - θa) := by ring
      rw [e, hκ2, one_mul]
    rw [hrate, hIβ]
    have ha : ((l3aq C N (I.τ (.inr (.inr s'))) : ℚ) : ℝ) = 0 := by
      rw [R.a_slow _ (hIs s')]; simp
    have hy1 := PD.ybound (θa) hm1 (I.τ (.inr (.inr s')))
    have hy2 := PD.ybound (θb) hm2 (I.τ (.inr (.inr s')))
    have hd1 := PD.disp (θa) hm1
    have hd2 := PD.disp (θb) hm2
    simp only [logTrajProfiles] at hy1 hy2
    have hβm : 0 ≤ R.βmax := le_trans (abs_nonneg _) (R.β_le (I.τ (.inr (.inr s'))))
    exact slow_growth_le _ _ _ (θa) (θb) θα _ _ _ ((κ : ℝ) * PD.s) _ _ _ ha
      (R.β_le _) hd1 hd2 hy1 hy2 hβm hZ
  · rw [hWe]; exact hW0
  · rw [hWe]; exact hW

#print axioms l3_layer_tuple_mem

end Hilbert16.TerminalAnnuli
