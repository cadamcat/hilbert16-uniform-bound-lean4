import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterExpansion
import Hilbert16.CleanRoom.CenterLine
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JetsNear
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StrictSegment
import Hilbert16.CleanRoom.ThicknessSmall
import Hilbert16.CleanRoom.Tools.PromotionDerivativeTracking
import Hilbert16.CleanRoom.Tools.PromotionTaylorStability
import Hilbert16.CleanRoom.Tools.UnboundedLineBounds
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrackingPartials
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The width of the regular derivative-coordinate displacement

The nonzero top directional derivative stays bounded away from
zero at tracking centers. The actual solved derivative is zero
at the center and equals the transverse input at the physical
point. Its first-order Taylor remainder gives a fixed bound on
the displacement in the old ordinary coordinate. Source:
`05-elimination.tex:719–748,766–780,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  (Y : Endpoint source) {parent r : ℕ} {z : Fin Y.n} {x y : ℕ → Space (Y.n+Y.k)} {s : ℕ → ℕ}

set_option maxHeartbeats 3200000 in
/-- The actual displacement along a normalized direction is bounded
by the prescribed derivative value, also on ordinary test inputs. -/
theorem normalized_axis_displacement (direction : Y.NormalizedDirection parent z r) (large : 1 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ {x y : ℕ → Space (Y.n+Y.k)} {s : ℕ → ℕ},
      Tracks Y.anchors.point Y.b x s →
      (∀ᶠ a in atTop, x a ∈ Y.field.core.realDomain) →
      (∀ᶠ a in atTop, ∀ i, i ≠ Fin.castAdd Y.k z → x a i = y a i) →
      Tendsto (fun a => y a-x a) atTop (𝓝 0) →
      ∀ w : ℕ → ℝ,
      (∀ᶠ a in atTop, ambientJet (List.replicate (r-1) (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value (x a) = 0) →
      (∀ᶠ a in atTop, ambientJet (List.replicate (r-1) (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value (y a) = w a) →
      ∀ᶠ a in atTop, dist (y a) (x a) ≤ K * |w a| := by
  obtain ⟨_,g,an,coeff,_,top⟩ := direction
  let formula : Y.Expression := (PacketFormula.deriv z)^[r] (.base (Fin.last Y.d))
  let gtop := ambientJet (List.replicate r z) g Y.b
  have gne : gtop ≠ 0 := by
    change ambientJet (List.replicate r z) g Y.b ≠ 0
    rwa [ambientJet_replicate an]
  let c := |gtop|/2
  have hc : 0 < c := half_pos (abs_pos.mpr gne)
  obtain ⟨rad,B,hrad,hB,jets⟩ := Y.history.words_near (.base (Fin.last Y.d)) rfl (Y.history.positive _) (r+1) 1
  refine ⟨2/c,by positivity,?_⟩
  intro x y s tr inside same near w gap physical
  let j := Fin.castAdd Y.k z
  let f := (Y.slots (Fin.last Y.d)).value
  let G := fun a t => f (coordinateLine j (x a) 1 t)
  let h := fun a => y a j - x a j
  let d := fun a => ambientJet (List.replicate r j) f (x a)
  have fixed : ∀ᶠ a in atTop, y a ∈ frozenSlice id x a := by
    filter_upwards [same] with a ha k
    exact (ha _ (by
      intro eq
      have val := congrArg Fin.val eq
      simp only [Fin.val_natAdd,Fin.val_castAdd,j] at val
      omega)).symm
  have small : Tendsto h atTop (𝓝 0) := (continuous_apply j).continuousAt.tendsto.comp near
  have geometry := tr.segment_near inside fixed near hrad
  have remainder : ∀ᶠ a in atTop, |w a - d a * h a| ≤ B * |h a|^2 := by
    filter_upwards [geometry,tr.1.eventually jets,same,inside,gap,physical] with a hg hj hs hi hz hp
    let line := coordinateLine j (x a) 1
    let U := line ⁻¹' (Y.slots (Fin.last Y.d)).core.realDomain
    have lineAn (t : ℝ) : AnalyticAt ℝ line t := by unfold line coordinateLine; fun_prop
    have insideLine (t : ℝ) (ht : t ∈ uIcc 0 (h a)) : line t ∈ (Y.slots (Fin.last Y.d)).core.realDomain := by
      rw [Y.history.slot_domain]
      exact (hg _ (axis_line_segment j _ _ hs ht)).1
    have analytic : AnalyticOnNhd ℝ (G a) U := fun t ht => ((Y.slots (Fin.last Y.d)).analytic _ ht).comp (lineAn t)
    have bound (t : ℝ) (ht : t ∈ uIcc 0 (h a)) : |iteratedDeriv (r+1) (G a) t| ≤ B := by
      rw [VisibleCenter.line_derivative f j _ _ _ ((Y.slots (Fin.last Y.d)).analytic _ (insideLine t ht))]
      have hb := hg _ (axis_line_segment j _ _ hs ht)
      exact hj _ (insideLine t ht) hb.2.1 hb.2.2 _ (by simp)
    have base (i : ℕ) : iteratedDeriv i (G a) 0 = ambientJet (List.replicate i j) f (x a) := by
      simpa only [G,coordinateLine,zero_smul,add_zero] using VisibleCenter.line_derivative f j (x a) 0 i
        ((Y.slots (Fin.last Y.d)).analytic _ (insideLine 0 left_mem_uIcc))
    have atEnd : iteratedDeriv (r-1) (G a) (h a) = w a := by
      rw [VisibleCenter.line_derivative f j _ _ _ ((Y.slots (Fin.last Y.d)).analytic _ (insideLine _ right_mem_uIcc)),axis_line_end j _ _ hs]
      exact hp
    have err := VisibleCenter.derivative_remainder
      ((Y.slots (Fin.last Y.d)).core.realDomain_open.preimage (continuous_iff_continuousAt.mpr fun t => (lineAn t).continuousAt))
      analytic large (fun t ht => insideLine t ht) ((base (r-1)).trans hz) bound
    rw [atEnd,base r,sub_zero] at err
    exact err
  have lim := Y.history.derivative_power_tracking (Fin.last Y.d) z g an coeff r tr inside
  have conv : Tendsto d atTop (𝓝 gtop) := by
    refine lim.congr fun a => ?_
    simp only [formula,d,f,j,StageHistory.value,PacketFormula.value,PacketFormula.eval_iterate_deriv,PacketFormula.eval]
  have boundSmall : Tendsto (fun a => 2 * B * |h a|) atTop (𝓝 0) := by
    simpa only [abs_zero,mul_zero] using small.abs.const_mul (2*B)
  filter_upwards [remainder,conv.abs.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr gne))),
    boundSmall.eventually (gt_mem_nhds hc),same] with a he ht hb hs
  have dis := displacement_bound hc ht.le hb.le he
  have dxy : dist (y a) (x a) ≤ |h a| := by
    apply (dist_pi_le_iff (abs_nonneg _)).mpr
    intro i
    by_cases hi : i = j
    · subst i
      rw [Real.dist_eq]
    · rw [← hs i hi,dist_self]
      exact abs_nonneg _
  refine dxy.trans (dis.trans_eq ?_)
  ring

#print axioms normalized_axis_displacement

end Hilbert16.CleanRoom.Endpoint
