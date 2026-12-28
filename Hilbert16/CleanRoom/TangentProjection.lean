import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.ComparedTangent
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutReadingJets
import Hilbert16.CleanRoom.LayoutTangent
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.ThicknessDrop
/-! # Eliminating the lower block by the selected center input

Estimate the old square derivative from the projected common input.
All ambient coordinates except the physical transverse coordinate
are compared in this way. That last coordinate is read directly from
the new square map.
Source: `05-elimination.tex:319–352,378–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e r}
  {i t : ℕ} {x : Space (X.n + e)} {y : Space (Y.n + e)} {δ B : ℝ}

theorem square_tangent_transverse (retain : V.retention = R.retention)
    (inside : x ∈ M.domain i) (v : Space (X.n + e)) :
    M.tangent i x v R.augmented.transverseIndex =
      fderiv ℝ (M.square i) x v (Fin.castAdd e (Fin.cast R.center.1.symm (Fin.last Y.n))) := by
  rw [M.square_tangent inside, Layout.squarePosition, Fin.addCases_left, retain]
  exact congrArg (M.tangent i x v) (Fin.ext R.transverse_input.symm)

theorem lower_tangent (retain : V.retention = R.retention)
    (extra : ∀ j, M.exogenous j = R.ambientSlot (L.exogenous j))
    (inside : x ∈ M.domain i) (there : y ∈ L.domain t) (hd : 0 ≤ δ)
    (near : ∀ v j, |M.tangent i x v (R.ambientSlot j) -
      L.tangent t y (R.dropParameter v) j| ≤ δ * ‖v‖) (v : Space (X.n + e)) :
    ‖fderiv ℝ (L.square t) y (R.dropParameter v)‖ ≤ ‖fderiv ℝ (M.square i) x v‖ + δ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  have h := norm_le_pi_norm (fderiv ℝ (M.square i) x v) (R.dropPosition j)
  rw [M.square_tangent inside, R.square_position_drop retain extra, Real.norm_eq_abs] at h
  rw [L.square_tangent there, Real.norm_eq_abs]
  have step := near v (L.squarePosition j)
  rw [abs_sub_comm] at step
  linarith [abs_sub_abs_le_abs_sub (L.tangent t y (R.dropParameter v) (L.squarePosition j))
    (M.tangent i x v (R.ambientSlot (L.squarePosition j)))]

theorem ambient_tangent (retain : V.retention = R.retention)
    (inside : x ∈ M.domain i) (hd : 0 ≤ δ) (hB : 0 ≤ B)
    (center : ‖L.tangent t y‖ ≤ B)
    (near : ∀ v j, |M.tangent i x v (R.ambientSlot j) -
      L.tangent t y (R.dropParameter v) j| ≤ δ * ‖v‖) (v : Space (X.n + e)) :
    ‖M.tangent i x v‖ ≤ ‖fderiv ℝ (M.square i) x v‖ + B * ‖R.dropParameter v‖ + δ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rcases R.augmented.cases_index j with rfl | ⟨l, rfl⟩
  · rw [square_tangent_transverse retain inside]
    exact (norm_le_pi_norm _ _).trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity)))
  · have h := (norm_le_pi_norm (L.tangent t y (R.dropParameter v)) l).trans
      (((L.tangent t y).le_opNorm _).trans (mul_le_mul_of_nonneg_right center (norm_nonneg _)))
    rw [Real.norm_eq_abs] at h
    change ‖M.tangent i x v (R.ambientSlot l)‖ ≤ _
    rw [Real.norm_eq_abs]
    have estimate := abs_sub_abs_le_abs_sub (M.tangent i x v (R.ambientSlot l))
      (L.tangent t y (R.dropParameter v) l)
    linarith [near v l, norm_nonneg (fderiv ℝ (M.square i) x v)]

#print axioms square_tangent_transverse
#print axioms lower_tangent
#print axioms ambient_tangent

end Hilbert16.CleanRoom.LiftRequest
