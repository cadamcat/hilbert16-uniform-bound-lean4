import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitGraph
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogArgsAnalytic
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLetter
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.ShortAct
import Hilbert16.TerminalAnnuli.ShortGraph
import Hilbert16.TerminalAnnuli.ShortIdx
import Hilbert16.TerminalAnnuli.ShortLetter
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.StepAct
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
/-!
# Admission of short-letter graph points

Under explicit numerical conditions on the step box and on the radius of the
exponential operation, every graph point over the admitted base of a short
letter satisfies all margins of the stepped passage. Hence the admitted base
lies in the base of the staged graph, and the output tie of the graph is the
physical mismatch of the letter.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count)
variable {nL nR r k : ℕ} (D : LogSpecData nL nR r k) (M1 : MixedRoom D.spec) (Lmax : ℝ)
variable (B : StepBox D.spec) (R : ℝ) (hR : 0 < R) (N : ℕ)

/-- Numerical conditions on the step box and the exponential radius. -/
structure ShortStepFit : Prop where
  N_pos : 0 < N
  len : Lmax ≤ N * B.wL
  slope : M1.maxSlope * Lmax ≤ N * B.wW
  amp : M1.amp ≤ B.wE
  param : M1.pSlack ≤ B.wP
  state : M1.inRad + (D.spec.stateRadius - M1.inRad) / 4 ≤ B.wZ
  rateL : ∀ l : Fin D.spec.left.count, (|(D.spec.left.intercept l : ℝ)| +
    |(D.spec.left.slope l : ℝ)| * M1.maxSlope) * Lmax < R
  rateR : ∀ l : Fin D.spec.right.count, (|(D.spec.right.intercept l : ℝ)| +
    |(D.spec.right.slope l : ℝ)| * M1.maxSlope) * Lmax < R
  drift : ∀ l : Fin D.spec.right.count, (D.κ : ℝ) ≠ 0 →
    |(D.β (D.σ (.inr l)) : ℝ)| * (M1.maxSlope * Lmax) ≤ R * |(D.κ : ℝ)|

/-- A rate of an admitted length and slope is bounded by the radius. -/
theorem rate_abs_lt {L W Lmax ms a b f R : ℝ} (hL0 : 0 < L) (hL : L < Lmax) (hW0 : 0 < W)
    (hW : W < ms * L) (hf : |f| ≤ 1) (h : (|a| + |b| * ms) * Lmax < R) :
    |(a * L + b * W) * f| < R := by
  have hms : 0 < ms := by
    by_contra hc
    push_neg at hc
    nlinarith
  have h1 : |a * L + b * W| ≤ |a| * L + |b| * W := by
    calc |a * L + b * W| ≤ |a * L| + |b * W| := abs_add_le _ _
      _ = |a| * L + |b| * W := by rw [abs_mul, abs_mul, abs_of_pos hL0, abs_of_pos hW0]
  have h2 : |a| * L + |b| * W ≤ (|a| + |b| * ms) * Lmax := by
    have ha : |a| * L ≤ |a| * Lmax := mul_le_mul_of_nonneg_left hL.le (abs_nonneg a)
    have hb : |b| * W ≤ |b| * (ms * Lmax) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg b)
      nlinarith
    nlinarith
  calc |(a * L + b * W) * f| = |a * L + b * W| * |f| := abs_mul _ _
    _ ≤ |a * L + b * W| * 1 := mul_le_mul_of_nonneg_left hf (abs_nonneg _)
    _ < R := by linarith

/-- The drift exponent of an admitted slope is bounded by the radius. -/
theorem drift_abs_lt {u W L Lmax ms β κ R : ℝ} (hR : 0 < R) (hWu : W = κ * u) (hW0 : 0 < W)
    (hW : W < ms * L) (hL : L < Lmax) (hL0 : 0 < L) (h : κ ≠ 0 → |β| * (ms * Lmax) ≤ R * |κ|) :
    |β * u| < R := by
  by_cases hβ : β = 0
  · rw [hβ, zero_mul, abs_zero]
    exact hR
  have hκ : κ ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hWu
    linarith
  have hκpos : 0 < |κ| := abs_pos.mpr hκ
  have hβpos : 0 < |β| := abs_pos.mpr hβ
  have hms : 0 < ms := by
    by_contra hc
    push_neg at hc
    nlinarith
  have hWabs : |κ| * |u| = W := by
    rw [← abs_mul, ← hWu, abs_of_pos hW0]
  have hlt : |β| * W < |β| * (ms * Lmax) := by
    apply mul_lt_mul_of_pos_left _ hβpos
    nlinarith
  have key : |β * u| * |κ| < R * |κ| := by
    rw [abs_mul]
    calc |β| * |u| * |κ| = |β| * W := by rw [← hWabs]; ring
      _ < |β| * (ms * Lmax) := hlt
      _ ≤ R * |κ| := h hκ
  exact lt_of_mul_lt_mul_right key hκpos.le

section Actual

variable {cc : ℕ} {Qc : Fin cc → PrimitiveCall (shortDim L0 hu i j (k := k) (r := r))}
variable (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4) (o : ℝ)

theorem driftRateE_at (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)
    (l : Fin D.spec.right.count) :
    ((driftRateE (Qc := Qc) L0 hu i j D l)).eval (shortPt L0 hu i j xp e bi bj lg o) =
      (D.β (D.σ (.inr l)) : ℝ) *
        (xp (Fin.natAdd (shortAtlas L0 hu).paramCount (Fin.castAdd r (Fin.last k))) *
          (lg 2 + -1 * lg 0)) := by
  simp [driftRateE, lenE, TerminalExpression.eval]

/-- Every graph point over the admitted base lies in the global margin set. -/
theorem shortUglob_actual (hfit : ShortStepFit D M1 Lmax B R N)
    (hx : Fin.append xp e ∈ shortBase (shortAtlas L0 hu) i j D M1 Lmax) :
    shortPt L0 hu i j xp e (bI L0 hu i (Fin.append xp e)) (bJ L0 hu j (Fin.append xp e))
      (lgv L0 hu i j (Fin.append xp e)) o ∈ Uglob (Qc := Qc) L0 hu i j D B R hR N ∧
    ∀ m < N, ActMargins B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m
      (shortPt L0 hu i j xp e (bI L0 hu i (Fin.append xp e)) (bJ L0 hu j (Fin.append xp e))
        (lgv L0 hu i j (Fin.append xp e)) o) := by
  set G := bundleShort (Qc := Qc) L0 hu i j D R hR
  set z := shortPt L0 hu i j xp e (bI L0 hu i (Fin.append xp e)) (bJ L0 hu j (Fin.append xp e))
    (lgv L0 hu i j (Fin.append xp e)) o with hz
  have hroom : bundleRoom G z = logArgsOf (shortAtlas L0 hu) i j D (Fin.append xp e) :=
    bundleRoom_actual L0 hu i j D R hR xp e o
  have hX : bundleRoom G z ∈ M1.domain := by rw [hroom]; exact hx.1.2
  have hLen : sLen D.spec (bundleRoom G z) < Lmax := by
    rw [hroom]
    exact hx.2
  have hX' := hX
  obtain ⟨hL0, hW0, hWs, -⟩ := hX'
  have hL0' : 0 < sLen D.spec (bundleRoom G z) := hL0
  have hW0' : 0 < sSl D.spec (bundleRoom G z) := hW0
  have hWs' : sSl D.spec (bundleRoom G z) < M1.maxSlope * sLen D.spec (bundleRoom G z) := hWs
  have hms : 0 < M1.maxSlope := by
    linarith [M1.maxSlope_large, D.spec.slopeLimit_nonnegative]
  have hLE : G.LE.eval z = sLen D.spec (bundleRoom G z) := (bundleLen G z).symm
  have hWE : G.WE.eval z = sSl D.spec (bundleRoom G z) := (bundleSlope G z).symm
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hfit.N_pos
  have hact : ∀ m < N, ActMargins B G R hR N m z := by
    intro m hm
    refine actMargins M1 B G R hR N hfit.N_pos z hX ?_ ?_ hfit.amp hfit.param hfit.state m hm
    · exact lt_of_lt_of_le hLen hfit.len
    · calc M1.maxSlope * sLen D.spec (bundleRoom G z) ≤ M1.maxSlope * Lmax :=
            mul_le_mul_of_nonneg_left hLen.le hms.le
        _ ≤ N * B.wW := hfit.slope
  refine ⟨?_, hact⟩
  have hfL : ∀ m : Fin N, |(-((m : ℝ) / (N : ℝ)))| ≤ 1 := by
    intro m
    rw [abs_neg, abs_of_nonneg (by positivity), div_le_one hNpos]
    exact_mod_cast m.isLt.le
  have hfR : ∀ m : Fin N, |(-(1 - ((m : ℝ) + 1) / (N : ℝ)))| ≤ 1 := by
    intro m
    have h1 : ((m : ℝ) + 1) / N ≤ 1 := by
      rw [div_le_one hNpos]
      exact_mod_cast m.isLt
    have h2 : 0 ≤ ((m : ℝ) + 1) / N := by positivity
    rw [abs_neg, abs_le]
    constructor <;> linarith
  have hdrift : ∀ l, |((driftRateE (Qc := Qc) L0 hu i j D l)).eval z| < R := by
    intro l
    rw [hz, driftRateE_at]
    refine drift_abs_lt hR ?_ hW0' hWs' hLen hL0' (hfit.drift l)
    rw [← hWE]
    show ((slopeE (Qc := Qc) L0 hu i j D)).eval z = _
    rw [hz, slopeE_at]
  have p1 : z ∈ UdriftN (Qc := Qc) L0 hu i j D R := mem_iInter.mpr fun l => by
    show 0 < ((mDriftNeg (Qc := Qc) L0 hu i j D R l)).eval z
    rw [mDriftNeg_eval]
    exact (ratePairs_of_abs hR (hdrift l)).1
  have p2 : z ∈ UdriftP (Qc := Qc) L0 hu i j D R := mem_iInter.mpr fun l => by
    show 0 < ((mDriftPos (Qc := Qc) L0 hu i j D R l)).eval z
    rw [mDriftPos_eval]
    exact (ratePairs_of_abs hR (hdrift l)).2
  have hrL : ∀ (m : Fin N) l, |((rateLeftX G N m.val l)).eval z| < R := by
    intro m l
    rw [rateLeftX_eval, hLE, hWE]
    exact rate_abs_lt hL0' hLen hW0' hWs' (hfL m) (hfit.rateL l)
  have hrR : ∀ (m : Fin N) l, |((rateRightX G N m.val l)).eval z| < R := by
    intro m l
    rw [rateRightX_eval, hLE, hWE]
    exact rate_abs_lt hL0' hLen hW0' hWs' (hfR m) (hfit.rateR l)
  have p3 : z ∈ UrateLN (Qc := Qc) L0 hu i j D R hR N :=
    mem_iInter.mpr fun m => mem_iInter.mpr fun l => by
      show 0 < ((mRateLNeg G R N m.val l)).eval z
      rw [mRateLNeg_eval]
      exact (ratePairs_of_abs hR (hrL m l)).1
  have p4 : z ∈ UrateLP (Qc := Qc) L0 hu i j D R hR N :=
    mem_iInter.mpr fun m => mem_iInter.mpr fun l => by
      show 0 < ((mRateLPos G R N m.val l)).eval z
      rw [mRateLPos_eval]
      exact (ratePairs_of_abs hR (hrL m l)).2
  have p5 : z ∈ UrateRN (Qc := Qc) L0 hu i j D R hR N :=
    mem_iInter.mpr fun m => mem_iInter.mpr fun l => by
      show 0 < ((mRateRNeg G R N m.val l)).eval z
      rw [mRateRNeg_eval]
      exact (ratePairs_of_abs hR (hrR m l)).1
  have p6 : z ∈ UrateRP (Qc := Qc) L0 hu i j D R hR N :=
    mem_iInter.mpr fun m => mem_iInter.mpr fun l => by
      show 0 < ((mRateRPos G R N m.val l)).eval z
      rw [mRateRPos_eval]
      exact (ratePairs_of_abs hR (hrR m l)).2
  have h0 := hact 0 hfit.N_pos
  have p7 : z ∈ UsubLN (Qc := Qc) L0 hu i j D B R hR N := h0.len.1
  have p8 : z ∈ UsubLP (Qc := Qc) L0 hu i j D B R hR N := h0.len.2
  have p9 : z ∈ UsubSN (Qc := Qc) L0 hu i j D B R hR N := h0.slope.1
  have p10 : z ∈ UsubSP (Qc := Qc) L0 hu i j D B R hR N := h0.slope.2
  have p11 : z ∈ UsubEN (Qc := Qc) L0 hu i j D B R hR N :=
    mem_iInter.mpr fun m => mem_iInter.mpr fun l => ((hact m.val m.isLt).left l).1
  have p12 : z ∈ UsubEP (Qc := Qc) L0 hu i j D B R hR N :=
    mem_iInter.mpr fun m => mem_iInter.mpr fun l => ((hact m.val m.isLt).left l).2
  have p13 : z ∈ UsubRN (Qc := Qc) L0 hu i j D B R hR N :=
    mem_iInter.mpr fun m => mem_iInter.mpr fun l => ((hact m.val m.isLt).right l).1
  have p14 : z ∈ UsubRP (Qc := Qc) L0 hu i j D B R hR N :=
    mem_iInter.mpr fun m => mem_iInter.mpr fun l => ((hact m.val m.isLt).right l).2
  have p15 : z ∈ UsubPN (Qc := Qc) L0 hu i j D B R hR :=
    mem_iInter.mpr fun l => (h0.param l).1
  have p16 : z ∈ UsubPP (Qc := Qc) L0 hu i j D B R hR :=
    mem_iInter.mpr fun l => (h0.param l).2
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩, p8⟩, p9⟩, p10⟩, p11⟩, p12⟩,
    p13⟩, p14⟩, p15⟩, p16⟩

/-- Every graph point over the admitted base lies in the top tower level. -/
theorem shortVtower_actual (hfit : ShortStepFit D M1 Lmax B R N)
    (hx : Fin.append xp e ∈ shortBase (shortAtlas L0 hu) i j D M1 Lmax) :
    ∀ m ≤ N, shortPt L0 hu i j xp e (bI L0 hu i (Fin.append xp e)) (bJ L0 hu j (Fin.append xp e))
      (lgv L0 hu i j (Fin.append xp e)) o ∈ Vtower (Qc := Qc) L0 hu i j D B R hR N m := by
  obtain ⟨hU, hact⟩ := shortUglob_actual (Qc := Qc) L0 hu i j D M1 Lmax B R hR N xp e o hfit hx
  intro m
  induction m with
  | zero => intro _; exact hU
  | succ m ih =>
      intro hm
      have hmN : m < N := hm
      exact ⟨⟨ih hmN.le, (hact m hmN).input.1⟩, (hact m hmN).input.2⟩

end Actual

section Base

/-- The admitted base lies in the base of the staged graph. -/
theorem shortBase_sub (hfit : ShortStepFit D M1 Lmax B R N) :
    shortBase (shortAtlas L0 hu) i j D M1 Lmax ⊆
      (shortStage2 L0 hu i j D B R hR N hfit.N_pos).base := by
  intro x hx
  rw [← blk_append_eq x] at hx ⊢
  set xp := blk1 (shortPDim L0 hu (k := k) (r := r)) 4 x
  set e := blk2 (shortPDim L0 hu (k := k) (r := r)) 4 x
  have hl : leftPt (C := shortAtlas L0 hu) (Fin.append xp e) ∈ L0.posDomain i := hx.1.1.1
  have hr : rightPt (C := shortAtlas L0 hu) (Fin.append xp e) ∈ L0.posDomain j := hx.1.1.2
  obtain ⟨t0, t1, t2, t3⟩ := shortTie_val L0 hu i j (Fin.append xp e)
    (bI L0 hu i (Fin.append xp e)) (bJ L0 hu j (Fin.append xp e))
  refine ⟨⟨⟨?_, ?_⟩, trivial, ?_⟩, ?_, fun _ => trivial⟩
  · show piL L0 hu (Fin.append xp e) ∈ (L0.chart i).graph.base
    rw [piL_eq]
    exact hl.1
  · show piR L0 hu (Fin.append xp e) ∈ (L0.chart j).graph.base
    rw [piR_eq]
    exact hr.1
  · intro t
    show 0 < shortTie L0 hu i j t (Fin.append (Fin.append xp e)
      (Fin.append (bI L0 hu i (Fin.append xp e)) (bJ L0 hu j (Fin.append xp e))))
    fin_cases t
    · show 0 < shortTie L0 hu i j 0 _
      rw [t0]
      simp only [bI, piL_eq]
      exact L0.slotA_pos hu.T _ _ hl
    · show 0 < shortTie L0 hu i j 1 _
      rw [t1]
      simp only [bI, piL_eq]
      exact L0.slotB_pos hu.T _ _ hl
    · show 0 < shortTie L0 hu i j 2 _
      rw [t2]
      simp only [bJ, piR_eq]
      exact L0.slotA_pos hu.T _ _ hr
    · show 0 < shortTie L0 hu i j 3 _
      rw [t3]
      simp only [bJ, piR_eq]
      exact L0.slotB_pos hu.T _ _ hr
  · show Fin.append (Fin.append xp e) ((shortStage1 L0 hu i j).branch (Fin.append xp e)) ∈
      shortU2 L0 hu i j D B R hR N
    rw [shortU2, mem_preimage, shortSys_actual]
    exact shortVtower_actual (Qc := shortNoCalls (shortDim L0 hu i j (k := k) (r := r)))
      L0 hu i j D M1 Lmax B R hR N xp e 0 hfit hx N le_rfl

/-- The output tie of the staged graph is the physical mismatch. -/
theorem shortOutput_actual (hfit : ShortStepFit D M1 Lmax B R N)
    (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4)
    (hx : Fin.append xp e ∈ shortBase (shortAtlas L0 hu) i j D M1 Lmax) :
    (shortStage2 L0 hu i j D B R hR N hfit.N_pos).branch (Fin.append xp e)
      (Fin.natAdd ((L0.aux i + L0.aux j) + 4) (0 : Fin 1)) =
      logMismatch (shortAtlas L0 hu) i j D M1 (Fin.append xp e) := by
  set G := bundleShort (Qc := shortNoCalls (shortDim L0 hu i j (k := k) (r := r)))
    L0 hu i j D R hR
  set z := shortPt L0 hu i j xp e (bI L0 hu i (Fin.append xp e)) (bJ L0 hu j (Fin.append xp e))
    (lgv L0 hu i j (Fin.append xp e)) 0 with hz
  have hb : (shortStage2 L0 hu i j D B R hR N hfit.N_pos).branch (Fin.append xp e)
      (Fin.natAdd ((L0.aux i + L0.aux j) + 4) (0 : Fin 1)) =
      (outputE (Qc := shortNoCalls (shortDim L0 hu i j (k := k) (r := r)))
        L0 hu i j D B R hR N).eval z := by
    rw [shortStage2, RegularGraph.stage_branch, Fin.append_right]
    simp only [RegularGraph.stageValue, stageInv, shortOut]
    rw [shortSys_actual]
  rw [hb]
  have hroom : bundleRoom G z = logArgsOf (shortAtlas L0 hu) i j D (Fin.append xp e) :=
    bundleRoom_actual L0 hu i j D R hR xp e 0
  have hX : logArgsOf (shortAtlas L0 hu) i j D (Fin.append xp e) ∈ M1.domain := hx.1.2
  have hLen : sLen D.spec (logArgsOf (shortAtlas L0 hu) i j D (Fin.append xp e)) < Lmax :=
    hx.2
  have hms : 0 < M1.maxSlope := by
    linarith [M1.maxSlope_large, D.spec.slopeLimit_nonnegative]
  have htr := iterTransferX B G R hR N hfit.N_pos M1 _ hX z hroom
    (lt_of_lt_of_le hLen hfit.len)
    (le_trans (mul_le_mul_of_nonneg_left hLen.le hms.le) hfit.slope) hfit.amp hfit.param
    (le_trans hfit.state (by linarith [B.wZ_pos]))
  obtain ⟨h0, h1, h2, h3⟩ := lgv_val L0 hu i j (k := k) (r := r) (Fin.append xp e)
  have hA0 : lA0 (C := shortAtlas L0 hu) (k := k) (r := r) (Fin.append xp e) =
      xp (Fin.natAdd (shortAtlas L0 hu).paramCount (Fin.castAdd r (Fin.last k))) := by
    simp only [lA0, leta_append]
  have ho : (outputE (Qc := shortNoCalls (shortDim L0 hu i j (k := k) (r := r)))
      L0 hu i j D B R hR N).eval z =
      (lgv L0 hu i j (Fin.append xp e) 3 + -1 * lgv L0 hu i j (Fin.append xp e) 1) +
      (-1 * (xp (Fin.natAdd (shortAtlas L0 hu).paramCount (Fin.castAdd r (Fin.last k))) *
        (lgv L0 hu i j (Fin.append xp e) 2 + -1 * lgv L0 hu i j (Fin.append xp e) 0)) +
        -1 * ((iterExprX B G R hR N N)).eval z) := by
    simp only [outputE, lenE, TerminalExpression.eval, hz, shortPt_tie, shortPt_a0]
    rfl
  rw [ho, htr, h0, h1, h2, h3, ← hA0]
  simp only [logMismatch, logOutput, lLen]
  ring

end Base

end Hilbert16.TerminalAnnuli
