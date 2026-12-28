import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.FarReads
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.HolomorphicDetermination
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.RealPathInput
import Hilbert16.CleanRoom.Calculus.RealRays
import Hilbert16.CleanRoom.Calculus.RecedingFarFamily
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.SquareRealReads
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.ExactZeroCharts.PacketRequestWitness
/-! # The side condition at real points

At the real points over a far region the logarithms of a served chart are real, and the first one is much larger
than the others. So these points lie inside every side contour of the chart.
Source: `02-flags.tex:33–71,305–336`; `03-separation.tex:36–54,114–147,276–284`; `04-calculus.tex:46–77,675–687`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {D : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀}

/-- The barrier of real logarithms with large gaps is positive. Source: `03-separation.tex:36–54`. -/
theorem logBarrier_real_positive {f : Fin m → ℂ} {r : Fin m → ℝ} (real : ∀ l, f l = (r l : ℂ)) {j : Fin m}
    {weight power g : ℝ} (weight0 : 0 ≤ weight) (low : 2 ≤ power) (large : 2 ≤ r j) (gap : ∀ l, j < l → g ≤ r j - r l)
    (paid : weight * m * Real.exp (-g) ≤ 1 / 4) : 0 < (logBarrier f j weight power).re := by
  have r0 : 0 < r j := by linarith
  have sum : ∑ l ∈ Finset.univ.filter (j < ·), Real.exp (r l) ≤ m * (Real.exp (r j) * Real.exp (-g)) := by
    calc ∑ l ∈ Finset.univ.filter (j < ·), Real.exp (r l)
        ≤ ∑ _l ∈ Finset.univ.filter (j < ·), Real.exp (r j) * Real.exp (-g) := Finset.sum_le_sum fun l hl => by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          linarith [gap l (Finset.mem_filter.mp hl).2]
      _ = (Finset.univ.filter (j < ·)).card * (Real.exp (r j) * Real.exp (-g)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ m * (Real.exp (r j) * Real.exp (-g)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := (Finset.card_filter_le (Finset.univ : Finset (Fin m)) (j < ·))
          rw [Finset.card_univ, Fintype.card_fin] at this
          exact_mod_cast this
  have value : logBarrier f j weight power = ((Real.exp (r j) - weight * ∑ l ∈ Finset.univ.filter (j < ·), Real.exp (r l) -
      Real.exp (r j) / Real.exp (power * Real.log (r j)) : ℝ) : ℂ) := by
    unfold logBarrier
    simp only [real]
    rw [← Complex.ofReal_log r0.le]
    push_cast
    rfl
  rw [value, Complex.ofReal_re]
  have deep : 4 ≤ Real.exp (power * Real.log (r j)) := by
    have log : Real.log 2 ≤ Real.log (r j) := Real.log_le_log two_pos large
    have log2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    calc (4 : ℝ) = Real.exp (2 * Real.log 2) := by
          rw [two_mul, Real.exp_add, Real.exp_log two_pos]
          norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul low log log2.le (by linarith))
  have last : Real.exp (r j) / Real.exp (power * Real.log (r j)) ≤ Real.exp (r j) / 4 :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) deep
  have middle : weight * ∑ l ∈ Finset.univ.filter (j < ·), Real.exp (r l) ≤ Real.exp (r j) / 4 := by
    calc _ ≤ weight * (m * (Real.exp (r j) * Real.exp (-g))) := mul_le_mul_of_nonneg_left sum weight0
      _ = weight * m * Real.exp (-g) * Real.exp (r j) := by ring
      _ ≤ 1 / 4 * Real.exp (r j) := mul_le_mul_of_nonneg_right paid (Real.exp_pos _).le
      _ = _ := by ring
  have := Real.exp_pos (r j)
  linarith

/-- The real points over a far region lie inside every side contour of a served chart.
Source: `02-flags.tex:33–71,305–336`; `03-separation.tex:114–147,276–284`; `04-calculus.tex:46–77,675–687`. -/
theorem ChartFrameServed.farSide (served : ChartFrameServed D) (slow : SlowBackgrounds D)
    (anchors : PacketRegimeWitness C₀) {T₁ : ℝ} (nonneg : 0 ≤ T₁) (wide : farFree F T₁ ⊆ D.freeDomain)
    {weight₀ power₀ : ℝ} (weight0 : 0 ≤ weight₀) (low : 2 ≤ power₀) :
    ∃ (N : Set (Space n)) (T : ℝ), IsOpen N ∧ b ∈ N ∧ 0 ≤ T ∧ ∀ v ∈ N, ∀ p ∈ farFree F T, ∀ sign,
      InsideSide D weight₀ power₀ sign D.firstBand (D.realLift (Fin.append v p))
        (Blueprint.complexify (Fin.append v p)) := by
  classical
  obtain ⟨mark, rays⟩ := served.realRays slow anchors
  let T₀ := max (ExactZeroCharts.packet_request_nonempty m n k b).some.jetOrder
    (ExactZeroCharts.packet_request_nonempty m n k b).some.taylorOrder
  let W : PacketRequest m n k b := { (ExactZeroCharts.packet_request_nonempty m n k b).some with
    maximumJoinEpsilon := rays.ceiling T₀
    maximumJoinEpsilon_positive := rays.ceiling_positive T₀ }
  obtain ⟨near, jets, gap, room, gap0, families⟩ := rays.at T₀ W (le_max_left _ _) (le_max_right _ _) fun _ => le_rfl
  have quarter : 0 < W.backstep / 4 + gap := by linarith [W.backstep_positive]
  obtain ⟨box, N, compact, fit, opened, inside, strips⟩ :=
    exists_pointStrips_slow b (room.opened.inter W.ordinary.larger_open)
      ⟨room.contains, W.ordinary.closure_inside (subset_closure W.ordinary.contains_germ)⟩
  by_contra none
  push Not at none
  choose v hv p hp sign bad using fun q : ℕ => none N (q : ℝ) opened inside (Nat.cast_nonneg q)
  let R₁ : PacketRequest m n k b := { W with
    jetOrder := jets
    taylorOrder := jets
    backstep := W.backstep / 2
    backstep_positive := by linarith [W.backstep_positive] }
  have hm : 0 < m := D.firstBand.pos
  obtain ⟨X⟩ := exists_recedingFarFamily anchors.flag_saturated hm R₁ tendsto_natCast_atTop_atTop hp
  let A := X.family
  -- the points lie a growing time after the anchors, so the served rays have their history
  let time (q : ℕ) : ℝ := (A.test q).path.anchor + X.lead q
  obtain ⟨O, range, value, started, flat⟩ := strips (W.backstep / 4 + gap) quarter ℕ time (fun q => v (X.point q))
    fun q => hv _
  obtain ⟨far, common, ⟨S⟩⟩ := families A le_rfl le_rfl
    (by change W.backstep / 2 < W.backstep; linarith [W.backstep_positive]) X.explicit O box
    compact (fit.trans inter_subset_left) (fit.trans inter_subset_right) range (flat _)
  -- the gap which pays the later logarithms
  have shrink : Tendsto (fun g : ℝ => weight₀ * m * Real.exp (-g)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (weight₀ * m)
  obtain ⟨g₀, small⟩ := eventually_atTop.mp (shrink.eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 4 by norm_num)))
  let g := max g₀ 0
  have g0 : 0 ≤ g := le_max_right _ _
  obtain ⟨late, commonLate, floors⟩ := controlledFamily_lateFloors S.actual (g + 4) one_pos
  obtain ⟨late', commonLate', target⟩ := S.targets commonLate
  obtain ⟨q, ready, readyLate, ray, long⟩ := ((X.ready far common).and ((X.ready late' commonLate').and
    ((X.region T₁ nonneg).and (X.lead_large.eventually (eventually_ge_atTop gap))))).exists
  have anchored := X.anchored q
  have cut : (A.test q).workingAnchor - R₁.backstep = (A.test q).path.anchor - W.backstep / 2 := by
    change (X.family.test q).workingAnchor - W.backstep / 2 = _
    rw [anchored]
  have lead0 := X.lead_nonneg q
  have timeAt : time q = (A.test q).path.anchor + X.lead q := rfl
  have history : (A.test q).workingAnchor - R₁.backstep < time q - W.backstep / 4 - gap := by
    rw [cut, timeAt]
    linarith [W.backstep_positive]
  have past : (A.test q).workingAnchor - R₁.backstep < time q := by linarith
  have startAt : O.start q = time q - W.backstep / 4 - gap := by rw [started q]; ring
  let a : RealPoint D A O far gap := {
    member := q
    time := time q
    lower := time q - W.backstep / 4
    before := by linarith [W.backstep_positive]
    cut := by linarith
    started := by rw [startAt]; linarith
    ray := fun t ht => wide (ray t (by change (A.test q).workingAnchor - R₁.backstep < t; linarith))
    ready := ready _ past
    early_cut := history
    early_started := startAt.le
    early_ray := fun t ht => wide (ray t (by change (A.test q).workingAnchor - R₁.backstep < t; linarith))
    early_ready := ready _ history }
  let U := S.actual.test a
  let s := sign (X.point q)
  let j := D.firstBand
  let z : ℂ := (a.time : ℂ)
  have timeRe : z.re = a.time := Complex.ofReal_re _
  have flat_ : z.im = 0 := Complex.ofReal_im _
  have after : U.workingAnchor - W.backstep < a.time := by
    rw [← U.geometry_backstep]
    exact S.before a
  have place : z ∈ (U.geometry.room s j).domain := (S.usable a s).1
  have begun : U.path.start < a.time := U.path_backstep.trans_lt after
  obtain ⟨error, nodes, gaps⟩ := floors a z.re (by rw [timeRe]; exact begun) (target a (readyLate _ past)).2.2
  -- the input of the served test at the column is the given real point
  have real : freePathInput (A.test q).path (O.reference q) a.time =
      Fin.append (v (X.point q)) (p (X.point q)) := by
    change Fin.append (O.reference q (time q)) (pathFreePoint (A.test q).path ((A.test q).path.anchor + X.lead q)) = _
    rw [value, X.hits]
  have input : U.input z = Blueprint.complexify (Fin.append (v (X.point q)) (p (X.point q))) := by
    have placed : (a.time : ℂ) ∈ U.ordinary.domain := by
      rw [S.ordinary, O.test_domain]
      exact real_mem_interpolationStrip O.width_positive _
    rw [show U.input z = _ from realPathInput_eq_of_domains _ placed begun, S.input a]
    change Blueprint.complexify (freePathInput (A.test q).path (O.reference q) a.time) = _
    rw [real]
  have tag : (S.seed a).lift s j = D.realLift (Fin.append (v (X.point q)) (p (X.point q))) := by
    have h := S.real_lift a s a.time after
    rw [S.input a] at h
    rw [h]
    exact congrArg D.realLift real
  have found (l : Fin m) : ∃ r : RepresentativeAt (D.logarithm s j l)
      (D.realLift (Fin.append (v (X.point q)) (p (X.point q))))
      (Blueprint.complexify (Fin.append (v (X.point q)) (p (X.point q)))),
      r.value = (U.geometry.determination s j).logarithm l z := by
    obtain ⟨V, r, openV, hz, tag', read⟩ := ((S.seed a).logarithm s j l).locally_represented z place
    obtain ⟨dom, jets⟩ := read z ⟨hz, place⟩
    refine ⟨⟨r, input ▸ dom, tag'.trans (((S.seed a).logarithm_lift s j l).trans tag)⟩, ?_⟩
    have h := (jets []).symm.trans ((S.seed a).logarithm_identity s j l z place)
    change (D.logarithm s j l).value r (U.input z) = _ at h
    rw [input] at h
    exact h
  choose f same using found
  let r (l : Fin m) : ℝ := ((U.geometry.determination s j).logarithm l z).re
  have order (l : Fin m) : j ≤ l := Fin.le_def.mpr (by rw [D.firstBand_zero]; exact Nat.zero_le _)
  have small' : U.geometry.error.value z.re ≤ 1 := (S.actual.geometry_error_le_of_mem_room place).trans error
  have realLog (l : Fin m) : (U.geometry.determination s j).logarithm l z = (r l : ℂ) := by
    refine Complex.ext rfl ?_
    have h := U.geometry.angular_imaginary s j l z (order l) place
    rw [flat_, zero_mul, abs_zero, mul_zero, zero_mul, sub_zero] at h
    rw [Complex.ofReal_im]
    exact abs_nonpos_iff.mp h
  have nearLog (l : Fin m) : |r l - U.path.referenceLog l z.re| ≤ 1 :=
    (U.geometry.angular_real s j l z (order l) place).trans small'
  have own := abs_le.mp (nearLog j)
  have height := (nodes j).1
  have large : 2 ≤ r j := by linarith [own.1]
  refine bad (X.point q) ⟨f, ?_, ?_⟩
  · rw [same, realLog, Complex.ofReal_re]
    linarith
  · refine logBarrier_real_positive (r := r) (g := g) (fun l => (same l).trans (realLog l)) weight0 low large
      (fun l lt => ?_) (small g (le_max_left _ _))
    have h₁ := gaps j l lt
    have h₂ := abs_le.mp (nearLog l)
    linarith [own.1, h₂.2]

#print axioms logBarrier_real_positive
#print axioms ChartFrameServed.farSide

end Hilbert16.CleanRoom
