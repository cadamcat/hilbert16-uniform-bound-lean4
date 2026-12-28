import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AngularControlsDomainRestriction
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialSampleAtomGerms
import Hilbert16.CleanRoom.Calculus.CanonicalFlagSeed
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.FlagContours.Slice
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.LeftCompleteReferences
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartDomain
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.ChartRooms
import Hilbert16.OneRateLayers.PathSupply.GoodUnique
import Hilbert16.RequestRooms.AngularRooms
/-! # The initial chart is read at the marks of the free paths

The marks of the initial chart are free paths. Far out the determination of any mark which evaluates a test has the free
logarithms of the test, and so has the determination of the free path of the test. Each free logarithm is a branch of the
logarithm of its input, so two determinations with equal values at one input have the same germs there.
Source: `02-flags.tex:33–71,289–336,581–634,656–657`; `03-separation.tex:114–120`;
`04-calculus.tex:93–109,141–158,223–241,663–694`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagContours
open Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply Hilbert16.CleanRoom.JointGrowth
open Hilbert16.InversePackets.DatumEstimates
open private chartLogarithms_same_germ from Hilbert16.ChartRoomContinuation.InitialSampleAtomGerms
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-! ### The rooms of a band -/

/-- Positive heights of a band room lie below a quarter turn of its own determination.
Source: `02-flags.tex:581–634`; `03-separation.tex:114–120`. -/
theorem AngularGeometry.height_in_room {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j : Fin m) {u t : ℝ}
    (late : G.commonStart < u) (small : G.error.value u ≤ 1 / 2) (up : 0 < t)
    (here : atHeight sign u t ∈ (G.room sign j).domain) : t * P.rate j u * (1 - G.error.value u) < Real.pi / 2 := by
  have began : (G.room sign j).start < u := by rw [G.common_start]; exact late
  have rate := G.rates_positive sign j u began
  obtain ⟨good0, -, phase0, phase1, -⟩ := good_contour_facts G (D := G.determination) (fun _ _ => rfl) sign j late small
  set D₀ := G.determination sign j with hD
  set g := (G.room sign j).good u with hg
  have order := (G.room sign j).ordered u began
  have collar := (G.room sign j).collar_positive u began
  have width := (G.room sign j).side_positive u began
  have square := lateralSign_sq sign
  have lower (s : ℝ) (hs : 0 < s) (hz : atHeight sign u s ∈ (G.room sign j).domain) :
      s * P.rate j u * (1 - G.error.value u) ≤ th D₀ sign j u s := by
    have im := G.angular_imaginary sign j j (atHeight sign u s) le_rfl hz
    rw [← hD, atHeight_re, atHeight_im, abs_mul, abs_lateralSign, one_mul, abs_of_pos hs] at im
    have read : th D₀ sign j u s - s * P.rate j u = lateralSign sign *
        ((D₀.logarithm j (atHeight sign u s)).im - lateralSign sign * s * P.rate j u) := by
      change lateralSign sign * (D₀.logarithm j (atHeight sign u s)).im - s * P.rate j u = _
      linear_combination (s * P.rate j u) * square
    have near : |th D₀ sign j u s - s * P.rate j u| ≤ G.error.value u * s * P.rate j u := by
      rw [read, abs_mul, abs_lateralSign, one_mul]; exact im
    have := (abs_le.1 near).1
    nlinarith
  have left : 0 < 1 - G.error.value u := by linarith
  rcases le_or_gt t g with below | above
  · have first := lower g good0 (by
      refine ⟨by rw [atHeight_re]; exact began, ?_, ?_⟩ <;> rw [atHeight_re, signedHeight_atHeight] <;> linarith)
    have : t * P.rate j u * (1 - G.error.value u) ≤ g * P.rate j u * (1 - G.error.value u) := by
      have := mul_pos rate left
      nlinarith
    linarith
  · have segment (s : ℝ) (hs : s ∈ Icc g t) : atHeight sign u s ∈ (G.room sign j).domain := by
      have top := here.2
      rw [atHeight_re, signedHeight_atHeight] at top
      refine ⟨by rw [atHeight_re]; exact began, ?_, ?_⟩ <;> rw [atHeight_re, signedHeight_atHeight] <;>
        linarith [hs.1, hs.2, top.2]
    have continuous : ContinuousOn (th D₀ sign j u) (Icc g t) := fun s hs =>
      (th_hasDerivAt D₀ sign j (G.domain_inside sign j (segment s hs))).continuousAt.continuousWithinAt
    have quarter : th D₀ sign j u t < Real.pi / 2 := by
      by_contra! beyond
      obtain ⟨s, hs, equal⟩ := intermediate_value_Icc above.le continuous ⟨phase1.le, beyond⟩
      have buffer := G.retained_buffer sign j j (atHeight sign u s) le_rfl (segment s hs)
      rw [← hD] at buffer
      have positive : 0 < P.scale j (atHeight sign u s).re /
          (1 + P.referenceLog j (atHeight sign u s).re) ^ G.bufferPower := by
        have log := G.reference_positive sign j j u began
        rw [atHeight_re]
        exact div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
      have zero : (D₀.scale j (atHeight sign u s)).re = 0 := by
        have im : (D₀.logarithm j (atHeight sign u s)).im = lateralSign sign * (Real.pi / 2) := by
          have h : lateralSign sign * (D₀.logarithm j (atHeight sign u s)).im = Real.pi / 2 := equal
          linear_combination (-(D₀.logarithm j (atHeight sign u s)).im) * square + lateralSign sign * h
        unfold BandDetermination.scale
        rw [Complex.exp_re, im]
        cases sign <;> simp [lateralSign, Real.cos_neg]
      linarith
    have := lower t up here
    linarith

/-- Far out every point of a band room, whose first rooms reach below the real ray only within the reciprocal of the rate,
lies in the region of the chart logarithms. Source: `02-flags.tex:581–634,656–657`; `03-separation.tex:114–120`. -/
theorem AngularGeometry.room_logRegion {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j : Fin m)
    (low : j.val = 0 → ∀ u, G.commonStart < u → -(1 / P.rate j u) ≤ (G.room sign j).lower u) {z : ℂ}
    (here : z ∈ (G.room sign j).domain) (small : G.error.value z.re < 1 / 4) (fast : 4 ≤ P.rate j z.re) :
    ChartLogRegion P j z := by
  have late : G.commonStart < z.re := (G.common_start sign j).symm.trans_lt here.1
  set u := z.re with hu
  set t := signedHeight sign z with ht
  have back : atHeight sign u t = z := atHeight_signedHeight sign z
  have rate : 0 < P.rate j u := by linarith
  have error0 := G.error.nonnegative u
  have absolute : |z.im| = |t| := by rw [ht, signedHeight, abs_mul, abs_lateralSign, one_mul]
  have height (up : 0 < t) : t * P.rate j u < 2 * Real.pi / 3 := by
    have h := AngularGeometry.height_in_room G sign j late (by linarith) up (by rw [back]; exact here)
    have := mul_pos up rate
    have := Real.pi_pos
    nlinarith
  refine ⟨fun zero l => ?_, fun later => ?_⟩
  · rw [← (G.determination sign j).free_identity z (G.domain_inside sign j here) l]
    have order : j ≤ F.freeNode l := by rw [Fin.le_def]; omega
    have im := G.angular_imaginary sign j (F.freeNode l) z order here
    have began : (G.room sign j).start < u := here.1
    have slower : P.rate (F.freeNode l) u ≤ P.rate j u := by
      rcases order.lt_or_eq with less | equal
      · exact (G.real_rate_order sign j j (F.freeNode l) u began less).le
      · rw [equal]
    have rate' : 0 < P.rate (F.freeNode l) u :=
      G.rates_positive sign (F.freeNode l) u (by rw [G.common_start]; exact late)
    have bound : |((G.determination sign j).logarithm (F.freeNode l) z).im| ≤ |t| * P.rate j u * (1 + G.error.value u) := by
      have h₁ := abs_sub_abs_le_abs_sub ((G.determination sign j).logarithm (F.freeNode l) z).im
        (z.im * P.rate (F.freeNode l) z.re)
      rw [abs_mul, abs_of_pos rate', ← hu, absolute] at h₁
      rw [← hu, absolute] at im
      have h₂ : |t| * P.rate (F.freeNode l) u ≤ |t| * P.rate j u := mul_le_mul_of_nonneg_left slower (abs_nonneg t)
      nlinarith [abs_nonneg t]
    have pi := Real.pi_gt_three
    rcases lt_or_ge 0 t with up | down
    · have := height up
      rw [abs_of_pos up] at bound
      nlinarith
    · have edge := low zero u late
      have above := here.2.1
      rw [← hu, ← ht] at above
      have h₁ : |t| * P.rate j u < 1 := by
        rw [abs_of_nonpos down]
        have h : -(1 / P.rate j u) < t := edge.trans_lt above
        have : -(1 / P.rate j u) * P.rate j u = -1 := by field_simp
        nlinarith
      nlinarith [abs_nonneg t]
  · have positive : 0 < j.val := Nat.pos_of_ne_zero later
    have boundary := G.entering_boundary sign j positive u late
    have collar := (G.room sign ⟨j.val - 1, by omega⟩).collar_small u (by rw [G.common_start]; exact late)
    have above := here.2.1
    rw [← hu, ← ht, boundary] at above
    have up : 0 < t := by linarith [collar.1, collar.2]
    have tall := height up
    have pi := Real.pi_gt_three
    have low' : t < Real.pi / 2 := by nlinarith [mul_le_mul_of_nonneg_left fast up.le]
    refine ⟨by rw [absolute, abs_of_pos up]; exact low', ?_⟩
    rw [Complex.exp_im, abs_mul, abs_of_pos (Real.exp_pos _)]
    have sine : |Real.sin z.im| ≤ t := by
      rw [← abs_of_pos up, ← absolute]; exact Real.abs_sin_le_abs
    have := mul_le_mul (exp_le_rate G sign j late) sine (abs_nonneg _) rate.le
    nlinarith

/-! ### The germs of the initial chart -/

/-- The background raw functions of the initial chart do not depend on the mark. Source: `04-calculus.tex:141–158`. -/
theorem flagFrameBackgroundRaw_sameGerm (E : FlagChartExtension C) (reg : FlagChartRegular E) (l : Fin m) (α : PacketLabel m)
    (t t' : FlagLift F) (y : ComplexSpace (n + k)) : SameGermAt (flagFrameBackgroundRaw E reg l α) t t' y :=
  fun r => ⟨⟨t', r.contains, rfl⟩, EventuallyEq.rfl⟩

/-- Two determinations of the initial chart with equal free logarithms at one input have the same logarithm germs there.
Source: `04-calculus.tex:93–109,223–241`. -/
theorem flagFrameLogarithm_sameGerm (E : FlagChartExtension C) (reg : FlagChartRegular E) (i : Fin m) {t t' : FlagLift F}
    {y : ComplexSpace (n + k)} (here : y ∈ flagLogDomain E t')
    (same : ∀ l, flagLogarithms E t y (F.freeNode l) = flagLogarithms E t' y (F.freeNode l)) :
    SameGermAt (flagFrameLogarithm E reg i) t t' y := by
  intro r
  have tag : r.representative = t := r.same_lift
  refine ⟨⟨t', here, rfl⟩, ?_⟩
  change (fun x => flagLogarithms E r.representative x i) =ᶠ[𝓝 y] fun x => flagLogarithms E t' x i
  rw [tag]
  exact chartLogarithms_same_germ E (tag ▸ r.contains) here same i

private theorem logarithm_value (E : FlagChartExtension C) (reg : FlagChartRegular E) (i : Fin m)
    {g : LiftedFunction (FlagLift F) (n + k)} (own : g = flagFrameLogarithm E reg i) {t : FlagLift F}
    {y : ComplexSpace (n + k)} (r : RepresentativeAt g t y) :
    y ∈ flagLogDomain E t ∧ g.value r.representative y = flagLogarithms E t y i := by
  subst own
  have tag : r.representative = t := r.same_lift
  refine ⟨tag ▸ r.contains, ?_⟩
  change flagLogarithms E r.representative y i = _
  rw [tag]

/-- A scalar of the initial chart whose own raw functions do not depend on the mark is read at the marks of the free paths.
Source: `02-flags.tex:33–71,289–336,581–634`; `04-calculus.tex:93–109,141–158,223–241,663–694,839–855`. -/
theorem RootFrame.readsAtMarks {K : PacketCore (FlagLift F) F n b} (h : RootFrame C K) (chart : FamilyCarrier K)
    (raws : ∀ sign α t t' y, SameGermAt (K.raw sign α) t t' y) : ReadsAtMarks chart (RootFrame.rootMark F) K := by
  obtain ⟨_, E, reg, logs, atlas, _⟩ := h
  have logs := eq_of_heq logs
  have atlas := eq_of_heq atlas
  intro W ι A angular _ seed
  obtain ⟨far, common, late⟩ := controlledFamily_lateFloors A 4 (ε := 1 / 8) (by norm_num)
  refine ⟨far, common, fun i sign j z here ready => ?_⟩
  let T := A.test i
  have began : T.path.start < z.re := T.path_backstep.trans_lt (T.cut_lt_re_of_mem_room here)
  obtain ⟨error, floors, _⟩ := late i z.re began ready
  have small : T.geometry.error.value z.re < 1 / 4 :=
    (A.geometry_error_le_of_mem_room here).trans_lt (error.trans_lt (by norm_num))
  obtain ⟨_, _, rooms⟩ := angular
  have region : ChartLogRegion T.path j z := AngularGeometry.room_logRegion T.geometry sign j
    (fun zero u past => (rooms i).2.2.2.2 sign j zero u ((T.geometry.common_start sign j).trans_lt past)) here small
    (floors j).2
  -- the determination of the free path of the test
  obtain ⟨Q, named, free, whole, rules⟩ := RootFrame.canonicalPath_spec T.path (A.free_rules i)
  have mark : RootFrame.rootMark F T.path.freeLog sign j = flagBandLift Q j := by
    unfold RootFrame.rootMark flagBandLift
    split
    · rfl
    · exact named
  have input : T.input = chartInput Q T.ordinary.value := by
    funext w
    unfold PacketTest.input chartInput
    rw [free]
  have smallest : ∀ w ∈ Q.domain, Q.freeLog w (pathSmallestFree Q) = Complex.exp w := by
    obtain ⟨l, equal, formula⟩ := followsFreeRules_smallest_global Q rules
    have index : pathSmallestFree Q = l := F.freeNode.injective ((freeNode_pathSmallestFree Q).trans equal.symm)
    intro w _
    rw [index]
    exact formula w
  -- the values of the given determination
  have given (l : Fin m) : T.input z ∈ flagLogDomain E ((seed i).lift sign j) ∧
      flagLogarithms E ((seed i).lift sign j) (T.input z) l = (T.geometry.determination sign j).logarithm l z := by
    obtain ⟨r, jet⟩ := ((seed i).logarithm sign j l).sample_representative here
    have own : K.logarithm sign j l = flagFrameLogarithm E reg l := by rw [logs]
    have read := logarithm_value E reg l own ⟨r.representative, r.contains, r.same_lift.trans ((seed i).logarithm_lift sign j l)⟩
    exact ⟨read.1, read.2.symm.trans ((jet []).symm.trans ((seed i).logarithm_identity sign j l z here))⟩
  have ordinary : T.ordinary.value z ∈ E.domain := by
    have h := (given j).1.2
    change complexOrdinaryPart (T.input z) ∈ E.domain at h
    rwa [input, complexOrdinaryPart_chartInput] at h
  have domain : z ∈ chartDomain E Q T.ordinary.value T.ordinary.domain :=
    ⟨whole.symm ▸ mem_univ z, (T.room_ordinary_range here).1, ordinary⟩
  have regionQ : ChartLogRegion Q j z := by
    unfold ChartLogRegion at region ⊢
    rw [free]
    exact region
  obtain ⟨inside, values⟩ := flagLogarithms_chartInput E Q T.ordinary.value T.ordinary.domain_open T.ordinary.holomorphic
    smallest domain regionQ
  rw [← input] at inside values
  have same (l : Fin k) : flagLogarithms E ((seed i).lift sign j) (T.input z) (F.freeNode l) =
      flagLogarithms E (flagBandLift Q j) (T.input z) (F.freeNode l) := by
    rw [(given (F.freeNode l)).2, values (F.freeNode l),
      (T.geometry.determination sign j).free_identity z (T.geometry.domain_inside sign j here) l,
      (chartDetermination E Q T.ordinary.value T.ordinary.domain T.ordinary.domain_open T.ordinary.holomorphic).free_identity
        z domain l, free]
  refine ⟨fun α _ => raws sign α _ _ _, fun l α _ => ?_, fun l => ?_, fun l => ?_⟩
  · rw [atlas]
    exact flagFrameBackgroundRaw_sameGerm E reg l α _ _ _
  · rw [K.background_raw_identity, atlas]
    exact flagFrameBackgroundRaw_sameGerm E reg l _ _ _ _
  · rw [mark, logs]
    exact flagFrameLogarithm_sameGerm E reg l inside same

#print axioms AngularGeometry.height_in_room
#print axioms AngularGeometry.room_logRegion
#print axioms RootFrame.readsAtMarks

end Hilbert16.CleanRoom
