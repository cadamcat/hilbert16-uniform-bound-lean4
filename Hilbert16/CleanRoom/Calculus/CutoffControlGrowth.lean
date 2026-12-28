import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CutoffCrossLoss
import Hilbert16.CleanRoom.Calculus.CutoffFactorControl
import Hilbert16.CleanRoom.Calculus.CutoffLosses
import Hilbert16.CleanRoom.Calculus.GraphFactorRegions
import Hilbert16.CleanRoom.Calculus.NormalizationGrowth
/-! # Cutoff control from growth alone

When the requested terminal coefficients and the retained backgrounds are bounded, every loss factor of a scalar at a
point at or below a side is affine in any bound of the scales of the rooms there and of the entering constants: the raws
grow with these, the normalizations are exponentials of the scales. No formula of the scalar is used.
Source: `03-separation.tex:149–158,174–191`; `04-calculus.tex:95–109,407–415`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.ScaleLoss

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.Series

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {ι : Type}
  {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ι)

/-- **Bounded terminal coefficients and backgrounds give the cutoff control** past the threshold of the bounds.
Source: `03-separation.tex:149–158,174–191`; `04-calculus.tex:95–109,407–415`. -/
theorem cutoffFactorControl_of_growth {K : PacketCore Tag F n b} {E : ∀ i, PacketEvaluation K (A.test i)}
    (B : DifferentiatedPacketBounds A E) {M : ℝ} (terminal : TerminalBounded E M) {B₀ : ℝ}
    (backs : BackgroundsBounded E B.threshold B₀) : CutoffFactorControl A B B.threshold := by
  classical
  let U := B.toUniformPacketBounds
  let Q := R.normalizations
  let N := R.derivatives.sup List.length
  let X : ℝ := ∑ r ∈ Q, ∑ l, |r.exponent l|
  have exponent (r : NormalizationRequest m) (hr : r ∈ Q) (l : Fin m) : |r.exponent l| ≤ X :=
    (Finset.single_le_sum (f := fun l => |r.exponent l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun r : NormalizationRequest m => ∑ l, |r.exponent l|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hr)
  obtain ⟨G, G0, norms⟩ := exists_normalization_growth (Tag := Tag) F n N (max X B₀)
  have U0 := U.constant_positive
  refine ⟨2 * U.constant + G, G + |M| + |B₀|, by positivity, by positivity, ?_⟩
  intro i sign j z V below ready scale entering
  let T := A.test i
  have cut : T.workingAnchor - R.backstep ≤ z.re := T.cut_le_re_of_mem_room below.1
  have window : T.InWindow U.threshold z.re := ⟨cut, ready⟩
  have plus (v : ℂ) : 0 ≤ logPlusNorm v := Real.log_nonneg (le_max_left _ _)
  have V0 : 0 ≤ V := (add_nonneg (abs_nonneg _) (plus _)).trans (scale sign j j le_rfl below.1)
  have own (sign' : Bool) (j' : Fin m) (hz : z ∈ (T.geometry.room sign' j').domain) :
      U.constant * ((T.geometry.determination sign' j').scale j' z).re ≤ U.constant * V := by
    refine mul_le_mul_of_nonneg_left ?_ U0.le
    have bound : |((T.geometry.determination sign' j').scale j' z).re| +
        logPlusNorm ((T.geometry.determination sign' j').scale j' z) ≤ V := scale sign' j' j' le_rfl hz
    linarith [le_abs_self ((T.geometry.determination sign' j').scale j' z).re,
      plus ((T.geometry.determination sign' j').scale j' z)]
  have enter (sign' : Bool) (j' : Fin m) (hz : z ∈ (T.geometry.room sign' j').belowSide)
      (out : z ∉ (T.geometry.room sign' j').fringe) :
      U.constant * T.path.enteringExceptional j' ≤ U.constant * V :=
    mul_le_mul_of_nonneg_left (entering sign' j' hz out) U0.le
  have UV : 0 ≤ U.constant * V := mul_nonneg U0.le V0
  have GV : 0 ≤ G * V := mul_nonneg G0 V0
  have pay {x : ℝ} (hx : x ≤ U.constant * V + U.constant * V) :
      x ≤ (2 * U.constant + G) * V + (G + |M| + |B₀|) := by
    nlinarith [abs_nonneg M, abs_nonneg B₀]
  have pay' {x : ℝ} (hx : x ≤ U.constant * V) : x ≤ (2 * U.constant + G) * V + (G + |M| + |B₀|) :=
    pay (hx.trans (le_add_of_nonneg_right UV))
  have fixed {x : ℝ} (hx : x ≤ |M| ∨ x ≤ |B₀|) : x ≤ (2 * U.constant + G) * V + (G + |M| + |B₀|) := by
    have : 0 ≤ (2 * U.constant + G) * V := mul_nonneg (by positivity) V0
    rcases hx with hx | hx <;> linarith [abs_nonneg M, abs_nonneg B₀]
  refine ⟨fun sign' α demand w hw inside => ?_, fun sign' j' α l asked w hw demand inside => ?_, fun l w hw => ?_,
    fun q hq band w hw => ?_⟩
  · obtain ⟨p, α⟩ := α
    revert α
    refine Fin.lastCases (fun α demand inside => ?_) (fun j' α demand inside => ?_) p
    · rw [PacketEvaluation.lossDomain_last] at inside
      exact fixed (Or.inl (logPlusNorm_le_abs (terminal i sign' ⟨Fin.last m, α⟩ rfl
        (PacketTest.MainLossDemandAt.requestedMainLabel demand) sign j z below.1 inside w hw)))
    · rw [PacketEvaluation.lossDomain_castSucc] at inside
      have main : T.MainDemandAt R sign' ⟨j'.castSucc, α⟩ z :=
        demand.resolve_right fun h => absurd h.1 (by have := j'.isLt; simp only [Fin.val_castSucc]; omega)
      by_cases fringe : z ∈ (T.geometry.room sign' j').fringe
      · exact pay' ((U.side_growth i sign' j' α w hw z ⟨fringe, window⟩ main).trans (own sign' j' inside.1.1))
      · exact pay ((U.raw_growth i sign' j' α w hw z ⟨⟨inside.1, window⟩, main⟩).trans
          (add_le_add (own sign' j' inside.1.1) (enter sign' j' inside.1 fringe)))
  · have low : z ∈ (T.geometry.room sign' j').belowSide :=
      backgroundDemandBelowSide (T := T) demand
    by_cases fringe : z ∈ (T.geometry.room sign' j').fringe
    · exact pay' ((U.background_raw_side i sign' j' α l asked w hw z fringe window demand).trans (own sign' j' low.1))
    · exact pay ((U.background_raw_growth i sign' j' α l asked w hw z low window demand).trans
        (add_le_add (own sign' j' low.1) (enter sign' j' low fringe)))
  · exact fixed (Or.inr (logPlusNorm_le_abs (backs i sign j l z below ready w (Finset.le_sup (f := List.length) hw))))
  · have room : z ∈ (T.geometry.room sign q.band).domain := band.symm ▸ below.1
    have low : z ∈ (T.geometry.room sign q.band).belowSide := band.symm ▸ below
    have bound := norms K T (E i) sign q (B.fixedSourceLossData.normalization i sign q hq) z
      room room (fun l => (exponent q hq l).trans (le_max_left _ _))
      (fun l _ w' hw' => (backs i sign q.band l z low ready w' hw').trans (le_max_right _ _)) V V0
      (fun l hl => scale sign q.band l hl room) w (Finset.le_sup (f := List.length) hw)
    refine bound.trans ?_
    nlinarith [abs_nonneg M, abs_nonneg B₀]

#print axioms cutoffFactorControl_of_growth

end Hilbert16.CleanRoom.ScaleLoss
