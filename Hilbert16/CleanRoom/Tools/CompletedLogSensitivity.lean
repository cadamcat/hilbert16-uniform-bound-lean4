import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.MoveSamples
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.CompletedWidthLogBound
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.WidthDerivative
import Hilbert16.CleanRoom.WidthScale
/-! # The direct derivative and feedback of an actual regular width -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Width
open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X : Endpoint source} {w : StageWidth X}

set_option backward.isDefEq.respectTransparency false in
/-- The physical feedback of the logarithmic derivative tends to
zero for every regular strict width, along its own actual references. -/
theorem Regular.feedback (reg : w.Regular X) (calculus : Packages.FormulaPacketClosure source)
    (z : Fin (X.n+X.k)) : Tendsto (fun a => w.current X (X.anchors.point a) *
      fderiv ℝ (Real.log ∘ w.current X) (X.anchors.point a) (Pi.single z 1)) atTop (𝓝 0) := by
  let x := X.anchors.point
  have track : Tracks X.anchors.point X.b x id := Tracks.self tendsto_id X.anchors.ordinary_converges
  have inside : ∀ᶠ a in atTop, x a ∈ X.field.core.realDomain := Eventually.of_forall X.anchors.admissible
  have free : ∀ᶠ a in atTop, x a ∈ frozenSlice id x a := Eventually.of_forall fun a => frozenSlice_anchor _ _ _
  have near : Tendsto (fun a => x a - x a) atTop (𝓝 0) := by simp
  obtain ⟨positive,_⟩ := reg.vanishes
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [reg.derivative_segment calculus (power := 1) (by decide) track inside free near (half_pos hε),positive] with a small pos
  have diff : DifferentiableAt ℝ (w.current X) (x a) := by
    have analytic : AnalyticAt ℝ (w.current X) (x a) := by simpa only [pow_one] using small.1
    exact analytic.differentiableAt
  have bound : ‖fderiv ℝ (w.current X) (x a)‖ ≤ ε/2 := by simpa only [pow_one] using small.2.1
  change 0 < w.current X (x a) at pos
  have derivative := (Real.hasDerivAt_log pos.ne').comp_hasFDerivAt (x a) diff.hasFDerivAt
  have eq : w.current X (x a) * fderiv ℝ (Real.log ∘ w.current X) (x a) (Pi.single z 1) =
      fderiv ℝ (w.current X) (x a) (Pi.single z 1) := by
    rw [derivative.fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul]
    field_simp [pos.ne']
  change dist (w.current X (x a) * fderiv ℝ (Real.log ∘ w.current X) (x a) (Pi.single z 1)) 0 < ε
  rw [eq,dist_zero_right]
  have h := (fderiv ℝ (w.current X) (x a)).le_opNorm (Pi.single z 1)
  simp only [Pi.norm_single,norm_one,mul_one] at h
  exact (h.trans bound).trans_lt (half_lt_self hε)

/-- A normalized direct logarithmic derivative tending to one along
a finite chain has the stated polylogarithmic upper bound whenever
each chain scale has its intrinsic regular-width bound. The lower
margin and the strict-width feedback then pay the full sensitivity. -/
theorem Regular.log_sensitivity_of_ratio (reg : w.Regular X) (calculus : Packages.FormulaPacketClosure source)
    (ξ z : Fin (X.n+X.k)) (node : Fin r ↪o Fin X.m) (margin : ℝ)
    (ratio : Tendsto (fun a => |fderiv ℝ (Real.log ∘ w.current X) (X.anchors.point a) (Pi.single ξ 1)| /
        ∏ i, X.field.scale (X.anchors.point a) (node i)) atTop (𝓝 1))
    (growth : ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, ∀ i,
      X.field.scale (X.anchors.point a) (node i) ≤ K * (1 + |Real.log (w.current X (X.anchors.point a))|))
    (lower : ∀ᶠ a in atTop, margin ≤ |fderiv ℝ (Real.log ∘ w.current X) (X.anchors.point a) (Pi.single ξ 1)|) :
    LogSensitivity X w ξ z margin := by
  obtain ⟨K,hK,bound⟩ := growth
  refine ⟨reg.feedback calculus z,2*K^r,by positivity,r,?_⟩
  filter_upwards [ratio.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),bound,lower] with a ha hb hl
  refine ⟨hl,?_⟩
  have pos (i : Fin r) : 0 < X.field.scale (X.anchors.point a) (node i) := by
    change 0 < (X.slots 0).scale (X.anchors.point a) (node i)
    rw [RealPacketField.scale,dite_eq_left (X.anchors.admissible a)]
    exact Real.exp_pos _
  have product : 0 < ∏ i : Fin r, X.field.scale (X.anchors.point a) (node i) := Finset.prod_pos fun i _ => pos i
  have direct := (div_lt_iff₀ product).mp ha
  have all : (∏ i : Fin r, X.field.scale (X.anchors.point a) (node i)) ≤
      (K * (1 + |Real.log (w.current X (X.anchors.point a))|)) ^ r := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      (Finset.prod_le_prod₀ (fun i (_ : i ∈ (Finset.univ : Finset (Fin r))) => (pos i).le) fun i _ => hb i)
  refine direct.le.trans ?_
  rw [mul_pow] at all
  simpa only [mul_assoc,Function.comp_apply] using mul_le_mul_of_nonneg_left all (by norm_num : (0:ℝ) ≤ 2)

#print axioms Regular.feedback
#print axioms Regular.log_sensitivity_of_ratio

end Hilbert16.CleanRoom.Width
