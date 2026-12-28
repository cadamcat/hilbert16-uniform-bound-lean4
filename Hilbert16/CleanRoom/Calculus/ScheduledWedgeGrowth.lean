import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledScaleWindow
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeOrder
import Hilbert16.Separation.BackwardWindows
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.Pending.InnerBarrierMaximum
import Hilbert16.Separation.Pending.InnerGoodSlab
/-! # Growth propagation across one good contour

Divide by the exponential of the next corrected scale. The
previous growth pays the right barrier. Only the safe estimate
at the left column enters the bound at the target. An arbitrary
path constant is thus allowed in the previous growth estimate.
Source: `03-separation.tex:435–481,1335–1374`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R} {p q : Fin m}
  {a x K M D c : ℝ} {S Z g : ℂ → ℂ} {z : ℂ}

def divideScale (g Z : ℂ → ℂ) (M : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (-(M : ℂ) * Z w) * g w

theorem divideScale_regular {U : Set ℂ} (hg : DiffContOnCl ℂ g U) (hz : DiffContOnCl ℂ Z U)
    (M : ℝ) : DiffContOnCl ℂ (divideScale g Z M) U :=
  (Complex.differentiable_exp.comp_diffContOnCl (hz.const_smul (-(M : ℂ)))).smul hg

theorem divideScale_le :
    ‖divideScale g Z M z‖ ≤ Real.exp c ↔ ‖g z‖ ≤ Real.exp (M * (Z z).re + c) := by
  rw [divideScale, norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _), Real.exp_add]

set_option maxHeartbeats 1300000 in
theorem WedgeCoordinate.endsBound (h : WedgeCoordinate T q x S) (past : T.geometry.commonStart < x)
    (hol : DiffContOnCl ℂ g (goodCut T q x)) (growth : 0 ≤ K) (price : 0 ≤ M)
    (bound : ∀ w ∈ closure (goodCut T q x), ‖g w‖ ≤ Real.exp (K * (S w).re + c))
    (left : ∀ w ∈ closure (goodCut T q x), w.re = x → ‖g w‖ ≤ Real.exp (K * (S w).re))
    (edge : ∀ w ∈ closure (goodCut T q x), ∀ s,
      signedHeight s w = (T.geometry.room s q).good w.re → ‖g w‖ ≤ Real.exp M)
    (hit : z ∈ goodCut T q x) :
    ‖g z‖ ≤ Real.exp (M + 4 * (K * Real.exp 1) * Real.exp (3 / 2 * T.path.referenceLog q x) *
      Real.exp (-(Complex.log (S z)).re / 2)) := by
  obtain ⟨tilt, pos, angle⟩ := h.tilt
  let A := K * Real.exp 1
  let U := goodCut T q x
  have mono : MonotoneOn (T.path.referenceLog q) (Ici x) :=
    (referenceLog_strictMonoOn T.geometry q).monotoneOn.mono (Ici_subset_Ioi.mpr past)
  obtain ⟨cl, fr⟩ := innerGoodDomain_slab_closure T.geometry q past
  have boundary (v) (hv : v ∈ frontier U) : ‖g v‖ ≤ Real.exp M ∨
      v.re = x ∧ ‖g v‖ ≤ Real.exp (A * Real.exp (T.path.referenceLog q x)) := by
    have closed := frontier_subset_closure hv
    rcases fr v hv with eq|⟨s, side⟩
    · refine Or.inr ⟨eq, (left v closed eq).trans (Real.exp_le_exp.mpr ?_)⟩
      unfold A
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ growth
      refine (Complex.re_le_norm _).trans ?_
      have hv' := (abs_le.mp (h.height v closed)).2
      rw [eq] at hv'
      exact (by rw [← h.lift v closed, Complex.norm_exp]; exact Real.exp_le_exp.mpr (by linarith))
    · exact Or.inl (edge v closed s side)
  exact norm_le_of_two_barriers (f := T.path.referenceLog q) (fb := T.path.referenceLog q x)
    hol h.regular h.logarithm price (mul_nonneg growth (Real.exp_pos 1).le) growth pos
    (fun w hw => (cl w hw).1) h.lift h.angle h.height mono rfl angle h.large h.strip bound boundary hit

set_option maxHeartbeats 1300000 in
theorem WedgeCoordinate.twoEnds (h : WedgeCoordinate T q x S) (past : T.geometry.commonStart < x)
    (hol : DiffContOnCl ℂ g (goodCut T q x)) (growth : 0 ≤ K) (price : 0 ≤ M)
    (bound : ∀ w ∈ closure (goodCut T q x), ‖g w‖ ≤ Real.exp (K * (S w).re + c))
    (left : ∀ w ∈ closure (goodCut T q x), w.re = x → ‖g w‖ ≤ Real.exp (K * (S w).re))
    (edge : ∀ w ∈ closure (goodCut T q x), ∀ s,
      signedHeight s w = (T.geometry.room s q).good w.re → ‖g w‖ ≤ Real.exp M)
    (hit : z ∈ goodCut T q x) (early : 9 * T.path.referenceLog q x ≤ T.path.referenceLog q z.re) :
    ‖g z‖ ≤ Real.exp (M + 4 * (K * Real.exp 1)) := by
  have pay := h.endsBound past hol growth price bound left edge hit
  apply pay.trans
  rw [Real.exp_le_exp, add_le_add_iff_left, mul_assoc (4 * _), ← Real.exp_add]
  apply mul_le_of_le_one_right (by positivity)
  have high := (abs_le.mp (h.height z (subset_closure hit))).1
  have large := T.geometry.reference_positive true q q x (by rwa [T.geometry.common_start])
  exact Real.exp_le_one_iff.mpr (by linarith)

set_option maxHeartbeats 1300000 in
theorem WedgeCoordinate.advance (h : WedgeCoordinate T q x S) (past : T.geometry.commonStart < x)
    (next : WedgeCoordinate T p x Z) (le : q ≤ p)
    (hol : DiffContOnCl ℂ g (goodCut T q x)) (growth : 0 ≤ K) (price : 0 ≤ M) (loss : 0 ≤ D)
    (bound : ∀ w ∈ closure (goodCut T q x), ‖g w‖ ≤ Real.exp (K * (S w).re + c))
    (left : ∀ w ∈ closure (goodCut T q x), w.re = x → ‖g w‖ ≤ Real.exp (K * (S w).re))
    (edge : ∀ w ∈ closure (goodCut T q x), ∀ s,
      signedHeight s w = (T.geometry.room s q).good w.re →
        ‖g w‖ ≤ Real.exp (M * (Z w).re + M * D))
    (hit : z ∈ goodCut T q x) (early : 9 * T.path.referenceLog q x ≤ T.path.referenceLog q z.re) :
    ‖g z‖ ≤ Real.exp (M * (Z z).re + (M * D + 4 * (K * Real.exp 1))) := by
  have sub : goodCut T q x ⊆ goodCut T p x := goodCut_mono _ le le_rfl
  have shrink (v) (hv : v ∈ closure (goodCut T q x)) : ‖divideScale g Z M v‖ ≤ ‖g v‖ := by
    rw [divideScale, norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg price (zero_le_one.trans (next.large _ (closure_mono sub hv))))))
  apply divideScale_le.mp
  exact h.twoEnds (c := c) past (divideScale_regular hol (next.regular.mono sub) M) growth (mul_nonneg price loss)
    (fun v hv => (shrink v hv).trans (bound v hv)) (fun v hv eq => (shrink v hv).trans (left v hv eq))
    (fun v hv s side => divideScale_le.mpr (edge v hv s side)) hit early

#print axioms divideScale_le
#print axioms WedgeCoordinate.twoEnds
#print axioms WedgeCoordinate.advance

end Hilbert16.CleanRoom.Route
