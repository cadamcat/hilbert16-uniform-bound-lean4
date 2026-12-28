import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledBandBackstep
import Hilbert16.CleanRoom.Calculus.ScheduledBandPropagation
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeGeometry
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.Separation.Pending.InnerBarrierMaximum
/-! # A uniform left cut for the two-barrier estimate

Use two consecutive backward windows. The earlier reference
logarithm is then at most a ninth of its target value. After
normalizing by the desired boundary bound, every fixed growth
constant can be absorbed at a numerical threshold.
Source: `03-separation.tex:435–481,1197–1209,1335–1374`,
`04-calculus.tex:34–77,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.InversePackets.DatumEstimates

theorem wedgeMaximum {U : Set ℂ} {g L : ℂ → ℂ} {f : ℝ → ℝ} {a tilt K η : ℝ}
    (hol : DiffContOnCl ℂ g U) (coord : DiffContOnCl ℂ L U) (growth : 0 ≤ K) (tol : 0 < η)
    (pos : 0 < tilt) (after : ∀ w ∈ closure U, a ≤ w.re)
    (angle : ∀ w ∈ closure U, |(L w).im| < Real.pi / 2)
    (height : ∀ w ∈ closure U, |(L w).re - f w.re| ≤ 1) (mono : MonotoneOn f (Ici a))
    (rotate : ∀ w ∈ closure U,
      Real.exp (tilt * w.re) / 2 * (Complex.exp (L w)).re ≤
        (Complex.exp (L w) * Complex.exp ((tilt : ℂ) * w)).re)
    (large : ∀ w ∈ closure U, 1 ≤ (Complex.exp (L w)).re)
    (strip : ∀ w ∈ closure U, |w.im| ≤ 1)
    (bound : ∀ w ∈ closure U, ‖g w‖ ≤ Real.exp (K * (Complex.exp (L w)).re))
    (edge : ∀ w ∈ frontier U, w.re = a ∨ ‖g w‖ ≤ η)
    {z : ℂ} (hit : z ∈ U) (early : 9 * f a ≤ f z.re)
    (deep : 3 * (Real.log (4 * ((K + η⁻¹) * Real.exp 1)) + 1) ≤ f z.re) :
    ‖g z‖ ≤ Real.exp 1 * η := by
  let h (w : ℂ) := (η : ℂ)⁻¹ * g w
  let Z (w : ℂ) := Complex.exp (L w)
  let A := (K + η⁻¹) * Real.exp 1
  have price : 0 < A := by unfold A; positivity
  have value (w) : ‖h w‖ = η⁻¹ * ‖g w‖ := by
    simp [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos tol]
  have pay (w) (hw : w ∈ closure U) : ‖h w‖ ≤ Real.exp ((K + η⁻¹) * (Z w).re + 0) := by
    rw [value, add_zero, add_comm K, add_mul, Real.exp_add]
    refine mul_le_mul ?_ (bound w hw) (norm_nonneg _) (Real.exp_pos _).le
    exact (le_mul_of_one_le_right (inv_pos.mpr tol).le (large w hw)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have front (w) (hw : w ∈ frontier U) : ‖h w‖ ≤ Real.exp 0 ∨
      w.re = a ∧ ‖h w‖ ≤ Real.exp (A * Real.exp (f a)) := by
    rcases edge w hw with left | small
    · have hcl := frontier_subset_closure hw
      have re : (Z w).re ≤ Real.exp 1 * Real.exp (f a) := by
        refine (Complex.re_le_norm _).trans ?_
        unfold Z
        rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
        have h := (abs_le.mp (height w hcl)).2
        rw [left] at h
        linarith
      refine Or.inr ⟨left, (pay w hcl).trans (Real.exp_le_exp.mpr ?_)⟩
      rw [add_zero, show A = (K + η⁻¹) * Real.exp 1 from rfl, mul_assoc]
      exact mul_le_mul_of_nonneg_left re (by positivity)
    · left
      rw [value, Real.exp_zero, inv_mul_le_iff₀ tol, mul_one]
      exact small
  have estimate := norm_le_of_two_barriers (h := h) (Z := Z) (hol.const_smul (η : ℂ)⁻¹)
    (Complex.differentiable_exp.comp_diffContOnCl coord) coord le_rfl price.le (by positivity : 0 ≤ K + η⁻¹)
    pos after (fun _ _ => rfl) angle height mono rfl rotate large strip pay front hit
  have absorbed : 4 * A * Real.exp (3 / 2 * f a) * Real.exp (-(L z).re / 2) ≤ 1 := by
    rw [← Real.exp_log (by positivity : 0 < 4 * A), ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
    change 3 * (Real.log (4 * A) + 1) ≤ _ at deep
    linarith [(abs_le.mp (height z (subset_closure hit))).1]
  rw [value, inv_mul_le_iff₀ tol, mul_comm η, zero_add] at estimate
  exact estimate.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr absorbed) tol.le)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

theorem wedgeLeftColumn (regime : PacketRegimeWitness C) (O : FlagPacketResponse A seed)
    (rates : CommonFar A A.threshold)
    (explicit : ∀ i, ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - R.backstep))
    (short : R.safeIntervalLength ≤ 1) {H : RateThreshold m} (common : CommonFar A H) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∀ i u, (A.test i).geometry.commonStart + 2 * bandDelay ≤ u → gate.Ready (A.test i).path u →
        ∃ a : ℝ, (O.family.test i).geometry.commonStart < a ∧ u - 2 * bandSpan ≤ a ∧ a < u ∧
          SafeColumn (O.evaluation i) O.bounds.threshold O.bounds.constant a ∧
          (∀ j, 9 * (O.family.test i).path.referenceLog j a ≤ (O.family.test i).path.referenceLog j u) ∧
          ∀ t, a ≤ t → H.Ready (A.test i).path t := by
  obtain ⟨G, named, early⟩ := safeLeftColumn regime O rates explicit short common
  obtain ⟨N, numerical, pick⟩ := safeLeftColumn regime O rates explicit short named
  refine ⟨N, numerical, fun i u late ready => ?_⟩
  unfold bandDelay at late
  obtain ⟨v, _, later, before, _, factor, enough⟩ := pick i u (by linarith [bandSpan_pos]) ready
  obtain ⟨a, started, first, left, safe, small, after⟩ := early i v (by linarith) (enough _ le_rfl)
  exact ⟨a, started, by linarith, left.trans before, safe, fun j => by linarith [small j, factor j], after⟩

#print axioms wedgeMaximum
#print axioms wedgeLeftColumn

end Hilbert16.CleanRoom.Route
