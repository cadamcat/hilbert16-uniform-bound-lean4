import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AmbientError
import Hilbert16.CleanRoom.AnchorTests
import Hilbert16.CleanRoom.CalibratedError
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CorrectedInputs
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerError
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotedWidth
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
/-! # The transverse error of an approximately calibrated promotion

At the physical hit the specified residual already locates the
transverse coordinate to the chosen calibration precision. Compare
the two current widths on the segment with the same free inputs.
The derivative term can be absorbed into the full discrepancy.
Source: `05-elimination.tex:120–135,245–252,383–400,847–864`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw radius budget : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {time : ℕ → ℕ} {ρ : ℕ → ℝ}
  {d l : ℕ} {a : Space l} {q : Promotion l I.m I.k} {ξ : Fin e}

theorem promoted_residual (calculus : Packages.FormulaPacketClosure source)
    (mode : R.mode = .promotion d a q ξ) (cal : R.Calibrated) (approx : R.CalibratedAt budget)
    (lt : pw < budget) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ i in atTop, dist (R.physicalWidth (R.referenceIndex i))
      (R.hitScale i * lateralSign q.sign) < c * R.referenceTransverse i ^ pw := by
  rw [CalibratedAt, mode] at approx
  obtain ⟨K, hK, near⟩ := approx
  obtain ⟨unit, lim⟩ := R.reference_scale calculus
  have vanish : Tendsto (fun i => (K * 2 ^ budget) * R.referenceTransverse i ^ (budget - pw))
      atTop (𝓝 0) := by
    simpa only [zero_pow (show budget - pw ≠ 0 by omega), mul_zero] using
      (lim.pow (budget - pw)).const_mul (K * 2 ^ budget)
  filter_upwards [near, promotion_scale_bound calculus mode cal, (R.hitScale_limits calculus).1,
    unit, vanish.eventually (gt_mem_nhds hc)] with i hi hb hp hu hs
  rw [Real.dist_eq, mul_comm (R.hitScale i)]
  refine hi.trans_lt ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hb budget) hK.le).trans_lt ?_)
  rw [mul_pow, ← mul_assoc]
  have h := mul_lt_mul_of_pos_right hs (pow_pos hu.1 pw)
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel lt.le] at h
  exact h

theorem promotion_error (calculus : Packages.FormulaPacketClosure source)
    (mode : R.mode = .promotion d a q ξ) (cal : R.Calibrated) (approx : R.CalibratedAt budget)
    (p : CommonInputs D E R.mode.fresh) (keep : p.retains)
    (ht : Tendsto time atTop atTop)
    (clock : ∀ i, I.indexAt E V.earlier i = R.referenceIndex (time i))
    (aligned : ∀ᶠ i in atTop, p.project (E.anchors.point i) = D.anchors.point (time i))
    (equation : ∀ᶠ i in atTop, V.atStart (E.anchors.point i) R.augmented.transverseIndex =
        R.width.current I (V.atStart (E.anchors.point i)) ^ R.mode.power * lateralSign q.sign)
    (estimate : R.inputsAtAnchor V D E R.ambientReferenceTransverse radius order accuracy)
    (lt : pw < accuracy) (paid : pw < budget) :
    PowerMove (V.atStart ∘ E.anchors.point) (R.ambientHit ∘ time)
      (V.hitScale R.ambientReferenceTransverse) pw := by
  have scale := R.selected_scale V.earlier clock
  have unit := (R.reference_scale calculus).1
  have pos : ∀ᶠ i in atTop, 0 < V.hitScale R.ambientReferenceTransverse i := by
    rw [Segment.hitScale, scale]
    exact ht.eventually (unit.mono fun _ h => h.1)
  have lim : Tendsto (V.hitScale R.ambientReferenceTransverse) atTop (𝓝 0) := by
    rw [Segment.hitScale, scale]
    exact (R.reference_scale calculus).2.comp ht
  obtain ⟨proj, lower, move⟩ := estimate.lower_error p keep aligned lim pos lt
  let x := V.atStart ∘ E.anchors.point
  let y := R.ambientHit ∘ time
  have bound := ambient_width_contract (V := V) calculus p ht clock aligned
    (tendsto_const_nhds (x := lateralSign q.sign))
  intro c hc
  have residual := ht.eventually (promoted_residual calculus mode cal approx paid _ (half_pos hc))
  filter_upwards [move c hc, bound, residual, equation, pos] with i hm hb hr he hp
  by_contra! h
  have hd := (mul_pos hc (pow_pos hp pw)).trans_le h
  refine lt_irrefl _ (ambient_dist_lt (R := R) (t := time i) (x := V.atStart (E.anchors.point i))
    proj lower hd (hm.trans_le h) ?_)
  change dist (R.physicalWidth (R.referenceIndex (time i))) (x i R.augmented.transverseIndex) < _
  change x i R.augmented.transverseIndex = R.width.current I (x i) ^ R.mode.power * lateralSign q.sign at he
  rw [he]
  refine (dist_triangle _ (R.hitScale (time i) * lateralSign q.sign) _).trans_lt
    ((add_lt_add_of_lt_of_le hr hb).trans_le ?_)
  change c / 2 * R.referenceTransverse (time i) ^ pw + dist (y i) (x i) / 2 ≤ dist (y i) (x i)
  rw [Segment.hitScale, scale] at h
  change c * R.referenceTransverse (time i) ^ pw ≤ dist (y i) (x i) at h
  linarith

#print axioms promoted_residual
#print axioms promotion_error

end Hilbert16.CleanRoom.LiftRequest
