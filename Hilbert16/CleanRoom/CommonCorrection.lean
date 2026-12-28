import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonModerate
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InverseDisplacement
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.SmallerScale
/-! # Correction in the common width

Take the requested precision beyond the two radii of the
final profile. The corrected and approximate points then lie
in its inverse neighborhoods. Applying that inverse gives
the linear estimate with its own exponent.
Source: `05-elimination.tex:184–201,383–400,403–435,943–950`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r e' r' order acc prec threshold : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e' r'} {old out target : Powers}

set_option maxHeartbeats 1500000 in
theorem Corrected.in_width (calculus : Packages.FormulaPacketClosure source)
    (bounds : M.Bounds (V.hitScale R.ambientReferenceWidth) order target none)
    (given : R.Corrected M R.ambientReferenceTransverse old.smallerScale out prec)
    (sourceRoom : target.inverseSource < prec) (imageRoom : target.image < prec)
    (high : acc ≤ prec) :
    R.Corrected M R.ambientReferenceWidth old target acc := by
  obtain ⟨regular, time, p, K, layout, keep, hK, valid⟩ := given
  have clock := R.alignedWidth layout
  have ht := layout.2.2.choose_spec.choose_spec.1
  let w := R.referenceWidth ∘ time
  let s := R.referenceTransverse ∘ time
  let z := R.approximate M time
  obtain ⟨positive, tend⟩ := R.selected_width_limits calculus
  have pos : ∀ᶠ i in atTop, 0 < w i := ht.tendsto_atTop.eventually positive
  have lim : Tendsto w atTop (𝓝 0) := tend.comp ht.tendsto_atTop
  have units : ∀ᶠ i in atTop, 0 < s i ∧ s i ≤ w i ∧ s i ≤ 1 :=
    ht.tendsto_atTop.eventually (R.transverse_le_width calculus)
  have tail := valid 1 one_pos
  simp only [ambientReferenceTransverse_at] at tail
  have both : ∀ᶠ i in atTop, dist (z i) (M.anchor i) ≤ K * w i ^ prec ∧
      dist (M.square i (z i)) (M.square i (M.anchor i)) ≤ K * w i ^ prec := by
    filter_upwards [tail, units] with i hi hu
    obtain ⟨_, _, _, _, _, _, _, _, _, image, _, move, _⟩ := hi
    have le := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1.le hu.2.1 prec) hK.le
    rw [dist_comm, dist_eq_norm, dist_eq_norm]
    exact ⟨move.trans le, image.trans le⟩
  have move : PowerMove M.anchor z w target.inverseSource :=
    PowerMove.of_power sourceRoom lim pos (both.mono fun _ h => h.1)
  have image : PowerMove (fun i => M.square i (M.anchor i)) (fun i => M.square i (z i))
      w target.image := PowerMove.of_power imageRoom lim pos (both.mono fun _ h => h.2)
  rw [Segment.hitScale, clock] at bounds
  obtain ⟨H, hH, displacement⟩ := bounds.displacement move image
  refine ⟨regular, time, p, max K H, layout, keep, hK.trans_le (le_max_left _ _), ?_⟩
  intro c hc
  have term := valid c hc
  simp only [ambientReferenceTransverse_at] at term
  filter_upwards [term, pos, units, move c hc, image c hc, displacement] with i hi hp hu hm hy hd
  dsimp only
  rw [ambientReferenceWidth_at]
  obtain ⟨_, inside, center, projected, fixed, _, _, lower, square, err, _, close,
    lowerClose, first, difference, last⟩ := hi
  have raise (j l : ℕ) (le : j ≤ l) : s i ^ l ≤ w i ^ j :=
    (pow_le_pow_of_le_one hu.1.le hu.2.2 le).trans (pow_le_pow_left₀ hu.1.le hu.2.1 j)
  have cost : K * s i ^ prec ≤ max K H * w i ^ acc :=
    mul_le_mul (le_max_left _ _) (raise _ _ high) (pow_nonneg hu.1.le _) (hK.trans_le (le_max_left _ _)).le
  rw [dist_eq_norm] at hy
  refine ⟨hp, inside, center, projected, fixed, hm, hy, ?_, ?_, err.trans cost,
    hd.2.trans ?_, close.trans cost, lowerClose.trans cost, first.trans cost,
    difference.trans cost, last.trans cost⟩
  · exact lower.trans_le (mul_le_mul_of_nonneg_left (raise _ _ le_rfl) hc.le)
  · exact square.trans_le (mul_le_mul_of_nonneg_left (raise _ _ (le_max_left _ _)) hc.le)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr (pow_nonneg hp.le _)))
      (norm_nonneg _)

theorem correction.common_width (calculus : Packages.FormulaPacketClosure source)
    (thick : R.mode.fresh = 1)
    (bounds : M.Bounds (V.hitScale R.ambientReferenceWidth) order target none)
    (given : R.correction M R.ambientReferenceTransverse old.smallerScale out threshold prec)
    (sourceRoom : target.inverseSource < prec) (imageRoom : target.image < prec)
    (high : acc ≤ prec) :
    R.correction M R.ambientReferenceWidth old target 0 acc := by
  have calibrated (i : ℕ) : R.CalibratedAt i := by
    cases h : R.mode with
    | thickness => rw [CalibratedAt, h]; trivial
    | promotion => rw [h] at thick; cases thick
  intro cal
  obtain ⟨regular, corrected⟩ := given cal
  refine ⟨fun _ => regular (calibrated _), fun k le _ => ?_⟩
  exact (corrected prec le_rfl (calibrated _)).in_width calculus bounds
    sourceRoom imageRoom (le.trans high)

#print axioms Corrected.in_width
#print axioms correction.common_width

end Hilbert16.CleanRoom.LiftRequest
