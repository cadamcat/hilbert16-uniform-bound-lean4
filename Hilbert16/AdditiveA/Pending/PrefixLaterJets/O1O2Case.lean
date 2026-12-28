import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixBallBoundedInner
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BoundedPrefactorOrdAnalytic
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.RetainedLogMotion
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.BandModuli
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.BinFamilyRoomCase
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.BoundedShiftBelow
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FringeRatioOrd
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FringeRooms
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LastValues
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LiftedArgs
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.NoEarlyExtract
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.NoEarlySlots
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O1Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O1Defs
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O1Kernel
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O1O2Core
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O1O2Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O2Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O2Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O2Kernel
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.OuterLeadLower
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.PrefixDomainCoverage
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.SBandArgsOrd
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.ShiftSplitBelow
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.SideWeightLater
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.Retest.PrefixSupport
/-! # The later transition jets at the outer retirement of an ordinary inner clock -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

private theorem o12_pow_exp_bound (P : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x → (1 + x) ^ P * Real.exp (-(c * x)) ≤ K := by
  classical
  set f : ℝ → ℝ := fun x => (1 + x) ^ P * Real.exp (-(c * x)) with hf
  have hcont : Continuous f := by
    rw [hf]; fun_prop
  have hbase := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (P : ℝ) c hc
  have hupper : Filter.Tendsto
      (fun x : ℝ => (2 : ℝ) ^ P * (x ^ (P : ℝ) * Real.exp (-(c * x))))
      Filter.atTop (nhds 0) := by
    simpa using hbase.const_mul ((2 : ℝ) ^ P)
  have htend : Filter.Tendsto f Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [hf]
      exact mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + x) P) (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : (0 : ℝ) ≤ x := by linarith
      have hle : (1 + x) ^ P ≤ (2 * x) ^ P :=
        pow_le_pow_left₀ (by linarith) (by linarith) P
      calc (1 + x) ^ P * Real.exp (-(c * x)) ≤ (2 * x) ^ P * Real.exp (-(c * x)) := by
            gcongr
        _ = (2 : ℝ) ^ P * (x ^ P * Real.exp (-(c * x))) := by rw [mul_pow]; ring
        _ = (2 : ℝ) ^ P * (x ^ (P : ℝ) * Real.exp (-(c * x))) := by rw [Real.rpow_natCast]
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, ∀ x : ℝ, R₀ ≤ x → f x ≤ 1 := by
    have hev : ∀ᶠ x : ℝ in Filter.atTop, f x ∈ Metric.closedBall (0 : ℝ) 1 :=
      htend (Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num))
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.1 hev
    refine ⟨R₀, fun x hx => ?_⟩
    have h := hR₀ x hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h
    have := (abs_le.1 h).2
    linarith
  set R := max R₀ 0 with hRdef
  have hRle : ∀ x : ℝ, R ≤ x → f x ≤ 1 := fun x hx => hR₀ x ((le_max_left _ _).trans hx)
  obtain ⟨x₀, -, hx₀max⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (0 : ℝ) R).Nonempty from ⟨0, le_refl 0, le_max_right _ _⟩)
    hcont.continuousOn
  refine ⟨max 1 (f x₀), le_trans zero_le_one (le_max_left _ _), fun x hx => ?_⟩
  rcases lt_or_ge x R with h | h
  · exact (hx₀max ⟨hx, le_of_lt h⟩).trans (le_max_right _ _)
  · exact (hRle x h).trans (le_max_left _ _)


/-- No small argument is early at a band `j ≤ σ(i)`. -/
private theorem o12_not_early (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) {j : ℕ}
    (hj : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) (t : Fin (5 + 6 * m)) :
    ¬ (additiveGeomPresentation hmodel X G).Early j t := by
  intro h
  have h1 : flagFirstIndex ((additiveGeomPresentation hmodel X G).exponent t) < j := h
  have h2 := additiveGeom_firstIndex_ge hmodel X G t
  omega

set_option maxHeartbeats 16000000 in
/-- Later transition jets at the outer retirement `j = s = σ(i)` of an ordinary inner clock (any band with `j + 1 ≤ m`):
in the outer bins, the family transition of the bounded formal kernels of a common order `Nc`, plus the difference of the
fringe and bounded formal families at band `s`, read at the actual arguments (no argument is early at `s`) and bounded by the
lifted bounded transition. Source: `06-additive.tex:1385–1410`; `07-regular.tex:478–509,535–557`. -/
theorem later_jets_O1O2_gen (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (t : TransitionRequest m)
    (ht : t ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.transitions)
    (hband : additiveOuterLeadNode hmodel G < t.band)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v)
    (hlast : t.band.val + 1 ≤ m) (hj : t.band.val = flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) :
    EventuallyInThreshold T fun K H =>
      ∀ i word', word' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
      ‖complexIndependentJet word'
          (additivePrefixTransitionFun hmodel X G word t hlast
            ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms)
          ((T.test i).input z)‖ ≤
        K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  set P := additiveGeomPresentation hmodel X G with hPdef
  have hP0 : 0 < P.count := by show 0 < 5 + 6 * m; omega
  set n' := additiveCharge hmodel G t.prefixValues with hn'
  set tr := (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht
    with htr
  set S := boundedTermIndex X word t.sign n' with hSdef
  have hρo := additiveOrdRadius_pos X G
  have hjs : t.band.val ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := hj.le
  have hnoE : ∀ u, ¬ P.Early t.band.val u := fun u => o12_not_early hmodel X G hjs u
  have hpt : ∀ (j' : ℕ) (y : ComplexSpace (n + k)) (u : Fin P.count),
      ¬ P.Early j' u → (P.pointAt j' y).1 u = P.argument u y := by
    intro j' y u hu
    simp only [FlagPresentation.pointAt]
    exact if_neg hu
  have hgeomPt : ∀ y : ComplexSpace (n + k), P.pointAt t.band.val y = additiveGeomPoint hmodel X G y := by
    intro y
    refine Prod.ext (funext fun u => hpt _ y u (hnoE u)) rfl
  let νf : (Σ π : ℤ × ℕ, Fin π.2 → Option (Fin m)) → Space m :=
    fun e => boundedPrefactorShift hmodel X G n' e.1.1 e.2
  -- the outer rate and the arguments at the band
  obtain ⟨hcl, -, -⟩ := outerLeadLog_re_lower hmodel X G word R' t.band hj
  set cl := F.coefficient (additiveOuterLeadNode hmodel G) t.band with hcldef
  obtain ⟨Mz, CΛ, hCΛ0, hargs⟩ := additive_sBand_smallArgs_ordinary hmodel X G word R' hc t.sign t.band hj
  obtain ⟨P', bβ, hbβ, hSF⟩ := ordinary_sBand_charge_remainder hmodel X G hc word t.sign n'
  -- the growth of the charge factor
  set Sc : ℝ := ∑ u : Fin m, |chargeBaseShift hmodel G u| with hScdef
  have hSc0 : 0 ≤ Sc := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨Kord, hKord0, hKord⟩ : ∃ Kord : ℝ, 0 ≤ Kord ∧ ∀ w ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G),
      ‖chartClock1Ord G w - chartClock0Ord G w‖ ≤ Kord := by
    have hsub : Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G) ⊆
        Metric.ball (complexify b) (4 * additiveOrdRadius X G) :=
      Metric.closedBall_subset_ball (by linarith)
    have hcont : ContinuousOn (fun w => chartClock1Ord G w - chartClock0Ord G w)
        (Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G)) := fun w hw =>
      ((analyticAt_chartClock1Ord G (ball_four_additiveOrdRadius_subset X G (hsub hw)).1.1.1.2).sub
        (analyticAt_chartClock0Ord G
          (ball_four_additiveOrdRadius_subset X G (hsub hw)).1.1.1.1.2)).continuousAt.continuousWithinAt
    obtain ⟨C, hC⟩ := (isCompact_closedBall (complexify b)
      (3 / 2 * additiveOrdRadius X G)).exists_bound_of_continuousOn hcont
    exact ⟨max C 0, le_max_right _ _,
      fun w hw => (hC w (Metric.ball_subset_closedBall hw)).trans (le_max_left _ _)⟩
  -- the common order of the bounded formal kernels
  set target : ℝ := max 0 t.budget + 1 / 2 + (n' : ℝ) * Sc + 1 with htarget
  have htarget0 : 0 < target := by
    have := le_max_left 0 t.budget
    have : 0 ≤ (n' : ℝ) * Sc := mul_nonneg (Nat.cast_nonneg _) hSc0
    rw [htarget]; linarith
  set dd : ℝ := (X.denominator : ℝ) with hdd
  have hdd0 : 0 < dd := Nat.cast_pos.mpr X.denominator_pos
  let N₀ : ℕ := ⌈dd * (bβ + 4 / 3 * target / cl)⌉₊ + 1
  let Nb : (Σ π : ℤ × ℕ, Fin π.2 → Option (Fin m)) → ℕ := fun e =>
    tr.terms.sup fun c => matchesBoundAux P (t.band.val + 1) hlast
      ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
        restrictSpacePrefix (t.band.val + 1) hlast (νf e))
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1)
  let Nc : ℕ := max N₀ (S.sup Nb)
  have hNcpos : 0 < Nc := lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _)
  have hNch : ∀ e ∈ S, ∀ c ∈ tr.terms,
      matchesBoundAux P (t.band.val + 1) hlast
        ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
          restrictSpacePrefix (t.band.val + 1) hlast (νf e))
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤ Nc := by
    intro e he c hc'
    exact (Finset.le_sup (f := fun c => matchesBoundAux P (t.band.val + 1) hlast
      ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
        restrictSpacePrefix (t.band.val + 1) hlast (νf e))
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1)) hc').trans
      ((Finset.le_sup (f := Nb) he).trans (le_max_right _ _))
  have hNrate : target ≤ ((Nc : ℝ) / dd - bβ) * (3 / 4 * cl) := by
    have h1 : (N₀ : ℝ) ≤ Nc := by exact_mod_cast le_max_left _ _
    have h2 : dd * (bβ + 4 / 3 * target / cl) ≤ (N₀ : ℝ) := by
      have := Nat.le_ceil (dd * (bβ + 4 / 3 * target / cl))
      have h3 : ((⌈dd * (bβ + 4 / 3 * target / cl)⌉₊ + 1 : ℕ) : ℝ) =
          (⌈dd * (bβ + 4 / 3 * target / cl)⌉₊ : ℝ) + 1 := by push_cast; ring
      show dd * (bβ + 4 / 3 * target / cl) ≤ ((⌈dd * (bβ + 4 / 3 * target / cl)⌉₊ + 1 : ℕ) : ℝ)
      rw [h3]; linarith
    have h4 : bβ + 4 / 3 * target / cl ≤ (Nc : ℝ) / dd := by
      rw [le_div_iff₀ hdd0]; nlinarith
    have h5 : 4 / 3 * target / cl * (3 / 4 * cl) = target := by field_simp
    nlinarith
  have hNbb : 0 ≤ (Nc : ℝ) / dd - bβ := by
    have h5 : 0 < 4 / 3 * target / cl := by positivity
    have h1 : (N₀ : ℝ) ≤ Nc := by exact_mod_cast le_max_left _ _
    have h2 : dd * (bβ + 4 / 3 * target / cl) ≤ (N₀ : ℝ) := by
      have := Nat.le_ceil (dd * (bβ + 4 / 3 * target / cl))
      have h3 : ((⌈dd * (bβ + 4 / 3 * target / cl)⌉₊ + 1 : ℕ) : ℝ) =
          (⌈dd * (bβ + 4 / 3 * target / cl)⌉₊ : ℝ) + 1 := by push_cast; ring
      show dd * (bβ + 4 / 3 * target / cl) ≤ ((⌈dd * (bβ + 4 / 3 * target / cl)⌉₊ + 1 : ℕ) : ℝ)
      rw [h3]; linarith
    have h4 : bβ + 4 / 3 * target / cl ≤ (Nc : ℝ) / dd := by
      rw [le_div_iff₀ hdd0]; nlinarith
    linarith
  obtain ⟨Tc, Cc, hCc0, hcore⟩ := hSF Nc hNcpos
  -- the remainders
  let remF : ℤ → ComplexSpace (n + k) → ℂ := fun p x =>
    (∑ e ∈ fringeTermIndex X word t.sign n',
        boundedPrefactorOrd hmodel X G n' e.1.2.1 e.2 (complexOrdinaryPart x) *
          (flagShiftFrom (additiveChartExtension G) t.band.val (boundedPrefactorShift hmodel X G n' e.1.2.1 e.2) x *
            paramExtract P (additivePrefix_boundedFringeKernel hmodel X G word t.sign n' e.1 (logChoiceUnitCount e.2) p)
              (fun _ => 0) t.band.val t.band.isLt.le
              (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le
                (boundedPrefactorShift hmodel X G n' e.1.2.1 e.2)) x)) -
      ∑ e ∈ S, boundedPrefactorOrd hmodel X G n' e.1.1 e.2 (complexOrdinaryPart x) *
        (flagShiftFrom (additiveChartExtension G) t.band.val (boundedPrefactorShift hmodel X G n' e.1.1 e.2) x *
          paramExtract P (additiveBoundedInner hmodel X G word t.sign n' e.1 (logChoiceUnitCount e.2) Nc)
            (fun _ => 0) t.band.val t.band.isLt.le
            (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le
              (boundedPrefactorShift hmodel X G n' e.1.1 e.2)) x)
  have hUopen : IsOpen {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) |
      (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G} :=
    (isOpen_additiveGeomRoom_aux hmodel X G (1 / 8) X.radius (by norm_num)).preimage
      (continuous_fst.prodMk continuous_snd.snd)
  obtain ⟨LlQ, hLlQ0, hLlQ⟩ := nodeScaleLog_lipschitz_retained X G t.band.val (additiveOuterLeadNode hmodel G) hjs
  have hLQlip : ∀ x₀ x : ComplexSpace (n + k),
      complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      ‖outerLeadLog hmodel G x - outerLeadLog hmodel G x₀‖ ≤ LlQ * (‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ +
        ∑ l : Fin m, if t.band.val ≤ l.val then
          ‖flagScales (additiveChartExtension G) x l - flagScales (additiveChartExtension G) x₀ l‖ else 0) := by
    intro x₀ x h₀ h₁
    have h := hLlQ x₀ x h₀ h₁
    have heq : outerLeadLog hmodel G x - outerLeadLog hmodel G x₀ =
        nodeScaleLog (additiveChartExtension G) (additiveOuterLeadNode hmodel G) x -
          nodeScaleLog (additiveChartExtension G) (additiveOuterLeadNode hmodel G) x₀ := by
      simp only [outerLeadLog]; ring
    rw [heq]; exact h
  -- the fringe room at the band point of a nearby bin
  have hroomBand : ∀ (x : ComplexSpace (n + k)) (p : ℤ),
      (((P.pointAt t.band.val x).1, complexOrdinaryPart x) ∈ additiveGeomWideRoom hmodel X G) →
      ‖chartClock0Ord G (complexOrdinaryPart x)‖ < 3 / 5 * Real.exp (outerLeadLog hmodel G x).re →
      |16 * (outerLeadLog hmodel G x).re - p| ≤ 4 →
      ((P.pointAt t.band.val x).1, ((fun _ : ComplexSpace (n + k) => (0 : ℂ)) x, complexOrdinaryPart x)) ∈
        additiveFringeRoomOrd hmodel X G p := by
    intro x p h0 hq35 hwin
    have hanchor : ‖chartClock0Ord G (complexOrdinaryPart x)‖ < binAnchor p := by
      have hw2 : (outerLeadLog hmodel G x).re - 1 / 4 ≤ (p : ℝ) / 16 := by
        rw [abs_le] at hwin; linarith [hwin.1]
      have he : 3 / 4 * Real.exp (outerLeadLog hmodel G x).re ≤ binAnchor p := by
        unfold binAnchor
        have h1 : Real.exp ((outerLeadLog hmodel G x).re - 1 / 4) ≤ Real.exp ((p : ℝ) / 16) :=
          Real.exp_le_exp.mpr hw2
        have h2 : 3 / 4 ≤ Real.exp (-(1 / 4 : ℝ)) := by
          have := Real.add_one_le_exp (-(1 / 4 : ℝ)); linarith
        have h3 : Real.exp ((outerLeadLog hmodel G x).re - 1 / 4) =
            Real.exp (outerLeadLog hmodel G x).re * Real.exp (-(1 / 4 : ℝ)) := by
          rw [← Real.exp_add]; ring_nf
        have hE0 := Real.exp_pos (outerLeadLog hmodel G x).re
        nlinarith
      have hE0 := Real.exp_pos (outerLeadLog hmodel G x).re
      linarith
    exact ⟨h0, hanchor, additiveFringeRatio_ordinary hmodel X G hc x p _ h0
      (hpt _ x _ (hnoE _)) hwin⟩
  refine later_jets_of_binned_family_room_fun hmodel X G word R' T hrooms t ht hlast
    (additivePrefixTransitionFun hmodel X G word t hlast tr.terms) S νf
    (fun e => boundedPrefactorOrd hmodel X G n' e.1.1 e.2)
    (fun _ e => additiveBoundedInner hmodel X G word t.sign n' e.1 (logChoiceUnitCount e.2) Nc)
    (outerLeadLog hmodel G) (fun _ => 0) (fun _ _ => analyticAt_const)
    (fun _ => {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G}) (fun _ => hUopen)
    (fun r y => ‖chartClock0Ord G (complexOrdinaryPart y)‖ < 3 / 5 * Real.exp (outerLeadLog hmodel G y).re ∧
      (∀ u : Fin m, t.band ≤ u → ‖flagScales (additiveChartExtension G) y u‖ ≤ (2 + r) ^ 2))
    ?hgood ?han ⟨LlQ, hLlQ0, hLQlip⟩
    (fun e he => Set.mem_union_left _ (Set.mem_union_right _
      ⟨t.sign, n', e.1, e.2, (Finset.mem_sigma.mp he).1, rfl⟩))
    (fun e => analyticOnNhd_boundedPrefactorOrd hmodel X G n' e.1.1 e.2)
    (fun _ e => analyticOnNhd_additiveBoundedInner_wideRoom hmodel X G hc word t.sign n' e.1 _ _)
    ?hkbd
    (fun e he => laterTermLoss_le_sideWeight hmodel X G word R' t ht _
      (boundedTerm_count_le hmodel X G word t e he))
    ?hroom remF ?hremAn ?hremBd ?hid
  case han =>
    intro x hx
    have hE : complexOrdinaryPart x ∈ (additiveChartExtension G).domain :=
      (additiveGeomOrdDomain_subset_target X G hx).1.1.1.1.1
    exact analyticAt_const.add (analyticAt_nodeScaleLog _ _ hE)
  case hkbd =>
    intro Y e _
    obtain ⟨M, c, hM, hc0, hb⟩ := exists_additiveBoundedInner_bound hmodel X G hc word t.sign n' e.1
      (logChoiceUnitCount e.2) Nc
    refine ⟨M * (1 + max Y 0) ^ c, mul_nonneg hM (Real.rpow_nonneg (by linarith [le_max_right Y 0]) _), ?_⟩
    intro y p y' _ _ hmid _ hnorm _ _ _
    refine (hb (y'.1, ((fun _ : ComplexSpace (n + k) => (0 : ℂ)) y, y'.2)) hmid).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hM
    exact Real.rpow_le_rpow (by positivity) (by linarith [le_max_left Y 0]) hc0
  case hroom =>
    refine ⟨0, fun ρ hρ hρ1 r sw p y _ _ _ _ _ hpoly hcur _ _ _ _ _ => ?_⟩
    refine ⟨?_, ?_, fun y' hy'2 hy'd hy'l => ?_⟩
    · refine additiveGeomMidRoom_subset_wideRoom hmodel X G (hpoly _ rfl fun u => ?_)
      rw [presentation_pointAt_succ_sub P t.band.val y u]
      split_ifs with hu
      · exact (hcur u hu).trans (by linarith)
      · rw [norm_zero]; exact hρ.le
    · refine additiveGeomMidRoom_subset_wideRoom hmodel X G (hpoly _ rfl fun u => ?_)
      rw [sub_self, norm_zero]; exact hρ.le
    · refine additiveGeomMidRoom_subset_wideRoom hmodel X G (hpoly y' hy'2 fun u => ?_)
      by_cases hu : P.Early (t.band.val + 1) u
      · exact hy'd u hu
      · rw [hy'l u hu, sub_self, norm_zero]; exact hρ.le
  case hid =>
    intro x _ _ _ h1
    rw [additivePrefixTransitionFun_O1O2_family hmodel X G word hc t hband hj hlast tr.terms
      (fun c hc' => ((tr.exact_terms c).mp hc').1) Nc hNch x h1]
    refine finsum_congr fun p => ?_
    simp only [remF]
    ring
  case hremAn =>
    intro p x hx32 hgx hwin h0 _ hU0 _
    obtain ⟨r', hg⟩ := hgx
    have hgeom : complexOrdinaryPart x ∈ additiveGeomOrdDomain X G :=
      Metric.ball_subset_ball (by linarith) hx32
    have hE : complexOrdinaryPart x ∈ (additiveChartExtension G).domain :=
      (additiveGeomOrdDomain_subset_target X G hgeom).1.1.1.1.1
    have hband0 := hroomBand x p h0 hg.1 hwin
    refine AnalyticAt.sub (Finset.analyticAt_fun_sum _ fun e _ => ?_) (Finset.analyticAt_fun_sum _ fun e _ => ?_)
    · refine (analyticAt_comp_of (analyticAt_complexOrdinaryPart_local x)
        (analyticOnNhd_boundedPrefactorOrd hmodel X G n' e.1.2.1 e.2 _ hgeom)).mul
        ((analyticAt_flagShiftFrom_local _ _ _ hE).mul ?_)
      exact analyticAt_paramExtract P
        (additivePrefix_boundedFringeKernel_room hmodel X G hc word t.sign n' e.1 _ p).2 _ _ _ hgeom
        analyticAt_const hband0
    · refine (analyticAt_comp_of (analyticAt_complexOrdinaryPart_local x)
        (analyticOnNhd_boundedPrefactorOrd hmodel X G n' e.1.1 e.2 _ hgeom)).mul
        ((analyticAt_flagShiftFrom_local _ _ _ hE).mul ?_)
      exact analyticAt_paramExtract P
        (analyticOnNhd_additiveBoundedInner_wideRoom hmodel X G hc word t.sign n' e.1 _ _) _ _ _ hgeom
        analyticAt_const hU0
  case hgood =>
    obtain ⟨Hc, hHc, hcov⟩ :=
      additive_band_prefixDomain_coverage hmodel X G word R' T hrooms t.sign t.band hband
    have hana : AnalyticOnNhd ℂ (chartClock0Ord G)
        (Metric.ball (complexify b) (4 * additiveOrdRadius X G)) := fun w hw =>
      analyticAt_chartClock0Ord G (ball_four_additiveOrdRadius_subset X G hw).1.1.1.1.2
    obtain ⟨Lq, hLq0, hLq⟩ := exists_lipschitz_on_double_ball_local hρo hana
    obtain ⟨Hmod, hHmod, hmod⟩ :=
      additive_bandFringe_moduli hmodel X G word R' T hrooms t.sign t.band 0 1 1 one_pos
    refine ⟨min (1 / (64 * (LlQ + 1))) (1 / (8 * (Lq + 1))), ⟨Hc.comparisons ++ Hmod.comparisons⟩,
      by positivity, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with h | h
      · exact hHc e h
      · exact hHmod e h
    intro i' z hz hready0 y hy32 hmotion
    have hready : Hc.Ready (T.test i').path z.re := fun e he => hready0 e (List.mem_append_left _ he)
    have hrm : Hmod.Ready (T.test i').path z.re := fun e he => hready0 e (List.mem_append_right _ he)
    obtain ⟨hdom, hball0⟩ := hcov i' z hz.1 hready
    set x₀ := (T.test i').input z with hx₀def
    have hq0 : ‖chartClock0Val G x₀‖ < 1 / 2 * Real.exp (outerLeadLog hmodel G x₀).re := by
      unfold additivePrefixDomain at hdom
      simp only [hc] at hdom
      rw [if_pos hjs] at hdom
      exact hdom.2.1
    rw [chartClock0Val_ordinary_eq G hc] at hq0
    have hx₀32 : complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) :=
      Metric.ball_subset_ball (by linarith) hball0
    have hx₀geom : complexOrdinaryPart x₀ ∈ additiveGeomOrdDomain X G :=
      Metric.ball_subset_ball (by linarith) hball0
    have hq1 : 1 < ‖chartClock0Ord G (complexOrdinaryPart x₀)‖ := by
      have hin := (ordinary_clock0_mem_innerRoom_on_geomOrd X G hc t.sign hx₀geom).1
      have h1 := hin.1
      have h2 := Complex.re_le_norm (chartClock0Ord G (complexOrdinaryPart x₀))
      linarith [X.threshold_large]
    set mot := ‖complexOrdinaryPart y - complexOrdinaryPart x₀‖ +
      ∑ l : Fin m, (if t.band.val ≤ l.val then ‖flagScales (additiveChartExtension G) y l -
        flagScales (additiveChartExtension G) x₀ l‖ else 0) with hmot
    have hmot0 : 0 ≤ mot := add_nonneg (norm_nonneg _)
      (Finset.sum_nonneg fun l _ => by split_ifs <;> positivity)
    have hmotHalf : mot ≤ 1 / 2 := by
      have h1 : 1 / (64 * (LlQ + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      exact (hmotion.trans (min_le_left _ _)).trans h1
    refine ⟨?_, ?_⟩
    rotate_left
    · -- the scales from `j` on
      obtain ⟨hscale, hM0, hZj, hdecr, -, -, -, -⟩ := hmod i' z hz hrm
      have hRe : (flagScales (additiveChartExtension G) x₀ t.band).re =
          (((T.test i').geometry.determination t.sign t.band).scale t.band z).re := by rw [hscale t.band]
      intro v hv
      have hv0 : ‖flagScales (additiveChartExtension G) x₀ v‖ ≤
          (1 + (((T.test i').geometry.determination t.sign t.band).scale t.band z).re) ^ 2 := by
        rcases eq_or_lt_of_le hv with h | h
        · rw [← h, ← hRe]; exact hZj
        · have := hdecr t.band v le_rfl h
          rw [one_mul] at this
          rw [← hRe]; linarith [hZj]
      have hr0 : 0 ≤ (((T.test i').geometry.determination t.sign t.band).scale t.band z).re := by
        rw [← hRe]; exact hM0
      have hvm : ‖flagScales (additiveChartExtension G) y v - flagScales (additiveChartExtension G) x₀ v‖ ≤ 1 / 2 := by
        have hle : (if t.band.val ≤ v.val then ‖flagScales (additiveChartExtension G) y v -
            flagScales (additiveChartExtension G) x₀ v‖ else 0) ≤
            ∑ l : Fin m, (if t.band.val ≤ l.val then ‖flagScales (additiveChartExtension G) y l -
              flagScales (additiveChartExtension G) x₀ l‖ else 0) :=
          Finset.single_le_sum (f := fun l : Fin m => if t.band.val ≤ l.val then
              ‖flagScales (additiveChartExtension G) y l - flagScales (additiveChartExtension G) x₀ l‖ else 0)
            (fun l _ => by split_ifs <;> positivity) (Finset.mem_univ v)
        rw [if_pos (show t.band.val ≤ v.val from hv)] at hle
        have := norm_nonneg (complexOrdinaryPart y - complexOrdinaryPart x₀)
        linarith
      have := norm_sub_norm_le (flagScales (additiveChartExtension G) y v) (flagScales (additiveChartExtension G) x₀ v)
      nlinarith
    have hLm : ‖outerLeadLog hmodel G y - outerLeadLog hmodel G x₀‖ ≤ 1 / 64 := by
      refine (hLQlip x₀ y hx₀32 hy32).trans ?_
      have h1 := mul_le_mul_of_nonneg_left (hmotion.trans (min_le_left _ _)) hLlQ0
      have h2 : LlQ * (1 / (64 * (LlQ + 1))) ≤ 1 / 64 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have hqm : ‖chartClock0Ord G (complexOrdinaryPart y)‖ ≤
        ‖chartClock0Ord G (complexOrdinaryPart x₀)‖ + 1 / 8 := by
      have hy2 : complexOrdinaryPart y ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G) :=
        Metric.ball_subset_ball (by linarith) hy32
      have hx2 : complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G) :=
        Metric.ball_subset_ball (by linarith) hx₀32
      have h1 := hLq _ _ hx2 hy2
      have h2 : ‖complexOrdinaryPart y - complexOrdinaryPart x₀‖ ≤ mot := by
        rw [hmot]; linarith [Finset.sum_nonneg fun (l : Fin m) (_ : l ∈ Finset.univ) =>
          (by split_ifs <;> positivity : (0 : ℝ) ≤ (if t.band.val ≤ l.val then
            ‖flagScales (additiveChartExtension G) y l - flagScales (additiveChartExtension G) x₀ l‖ else 0))]
      have h3 : Lq * mot ≤ 1 / 8 := by
        have := mul_le_mul_of_nonneg_left (hmotion.trans (min_le_right _ _)) hLq0
        have h4 : Lq * (1 / (8 * (Lq + 1))) ≤ 1 / 8 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith
      have h5 := norm_sub_norm_le (chartClock0Ord G (complexOrdinaryPart y))
        (chartClock0Ord G (complexOrdinaryPart x₀))
      have h6 := mul_le_mul_of_nonneg_left h2 hLq0
      linarith
    have hre : (outerLeadLog hmodel G x₀).re ≤ (outerLeadLog hmodel G y).re + 1 / 64 := by
      have h1 := (Complex.abs_re_le_norm (outerLeadLog hmodel G y - outerLeadLog hmodel G x₀)).trans hLm
      rw [Complex.sub_re] at h1
      linarith [(abs_le.mp h1).1]
    have he64 : Real.exp (1 / 64 : ℝ) ≤ 64 / 63 := by
      have hx : 63 / 64 ≤ Real.exp (-(1 / 64 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 64 : ℝ))]
      have hprod : Real.exp (1 / 64 : ℝ) * Real.exp (-(1 / 64 : ℝ)) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 64 : ℝ)]
    have hE : Real.exp (outerLeadLog hmodel G x₀).re ≤ 64 / 63 * Real.exp (outerLeadLog hmodel G y).re := by
      calc Real.exp (outerLeadLog hmodel G x₀).re ≤ Real.exp ((outerLeadLog hmodel G y).re + 1 / 64) :=
            Real.exp_le_exp.mpr hre
        _ = Real.exp (outerLeadLog hmodel G y).re * Real.exp (1 / 64) := Real.exp_add _ _
        _ ≤ Real.exp (outerLeadLog hmodel G y).re * (64 / 63) :=
            mul_le_mul_of_nonneg_left he64 (Real.exp_pos _).le
        _ = 64 / 63 * Real.exp (outerLeadLog hmodel G y).re := by ring
    linarith
  case hremBd =>
    have hthr : 0 < 3 / 4 * cl := by positivity
    obtain ⟨Kb, hKb0, hKb⟩ := o12_pow_exp_bound (2 * (P' + Nc)) one_pos
    set Ar : ℝ := Cc * Real.exp ((n' : ℝ) * (Sc + Kord)) * (2 * (1 + CΛ)) ^ (2 * (P' + Nc)) *
      Real.exp (((Nc : ℝ) / dd - bβ) * CΛ) * Kb with hAr
    have hAr0 : 0 ≤ Ar := by rw [hAr]; positivity
    refine ⟨max (max Mz 0) ((Tc + CΛ) / (3 / 4 * cl) + 1), fun ρ Kf hρ hρ1 hKf1 => ⟨Ar, hAr0, ?_⟩⟩
    intro r sw p y hsw0 hswmin hMr hr0 hy32 hpoly hcur hlat hRj hRjup hfac hpwin hg
    obtain ⟨hq35, hZb⟩ := hg
    have hMzr : Mz ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hMr)
    have hTr : (Tc + CΛ) / (3 / 4 * cl) + 1 ≤ r := (le_max_right _ _).trans hMr
    -- the side weight is at least 16
    have hsw16 : 16 ≤ sw := by
      let Pinit := buildInitialPlan_local
        ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
          (additiveMap_nodes_pos hmodel G)) R'
      have hwplan : additivePrefixSideWeight hmodel X G word Pinit.working ≤
          (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight :=
        le_max_right _ _
      exact (additivePrefixSideWeight_bounds hmodel X G word Pinit.working hwplan).1.trans hswmin
    -- the real parts from band `j` on
    have hscl : ∀ l : Fin m, t.band.val ≤ l.val →
        |(flagScales (additiveChartExtension G) y l).re| ≤ r + 1 := by
      intro l hl
      rcases eq_or_lt_of_le hl with h | h
      · have hl' : l = t.band := Fin.ext h.symm
        subst hl'
        rw [abs_le]; constructor <;> linarith
      · have h1 := hlat l (Fin.lt_def.mpr h)
        have h2 : r / sw ≤ r := div_le_self hr0 (by linarith)
        linarith
    -- the band point is the geometric point, in the middle room
    have hall : ∀ u, ‖(P.pointAt t.band.val y).1 u - (P.pointAt (t.band.val + 1) y).1 u‖ ≤ ρ := by
      intro u
      rw [presentation_pointAt_succ_sub P t.band.val y u]
      split_ifs with hu
      · exact (hcur u hu).trans (by linarith)
      · rw [norm_zero]; exact hρ.le
    have hmidP := hpoly ((P.pointAt t.band.val y).1, complexOrdinaryPart y) rfl hall
    have hpair : ((P.pointAt t.band.val y).1, complexOrdinaryPart y) = additiveGeomPoint hmodel X G y := by
      rw [← hgeomPt y]; exact Prod.ext rfl rfl
    have hmidG : additiveGeomPoint hmodel X G y ∈ additiveGeomMidRoom hmodel X G := by
      rw [← hpair]; exact hmidP.1
    have hwide := additiveGeomMidRoom_subset_wideRoom hmodel X G hmidP.1
    obtain ⟨hΛlow, -, hΛnorm, hball⟩ := hargs r sw y hsw0 hswmin hr0 hy32 hmidG hlat hRj hRjup hZb
    have hsa := hball hMzr
    have hΛT : Tc < (outerLiftedLog hmodel X G y).re := by
      have h1 : Tc + CΛ < 3 / 4 * cl * r := by
        have := (div_le_iff₀ hthr).mp (show (Tc + CΛ) / (3 / 4 * cl) ≤ r - 1 by linarith)
        nlinarith
      linarith
    -- the anchor of the bin
    have hanchor : ‖chartClock0Val G y‖ < binAnchor p := by
      have hroomP := hroomBand y p hwide hq35 hpwin
      rw [chartClock0Val_ordinary_eq G hc]; exact hroomP.2.1
    -- the extractions at the band are evaluations
    have hlab : ∀ (bpow : ℤ) {fpow : ℕ} (δ : Fin fpow → Option (Fin m)),
        t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (boundedPrefactorShift hmodel X G n' bpow δ) =
          t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le
            (fun u => (n' : ℝ) * chargeBaseShift hmodel G u) := by
      intro bpow fpow δ
      funext l
      simp only [restrictSpacePrefix, Pi.sub_apply]
      rw [boundedPrefactorShift_below hmodel X G n' bpow δ ⟨l.val, lt_of_lt_of_le l.isLt t.band.isLt.le⟩
        (by show l.val < _; have := l.isLt; omega)]
    set αs := t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le
      (fun u => (n' : ℝ) * chargeBaseShift hmodel G u) with hαs
    have hpe : ∀ (f : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ) (bpow : ℤ) {fpow : ℕ}
        (δ : Fin fpow → Option (Fin m)),
        paramExtract P f (fun _ => 0) t.band.val t.band.isLt.le
          (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (boundedPrefactorShift hmodel X G n' bpow δ)) y =
        if αs = 0 then f ((additiveGeomPoint hmodel X G y).1, ((0 : ℂ), complexOrdinaryPart y)) else 0 := by
      intro f bpow fpow δ
      rw [hlab, paramExtract_eq_of_noEarly P hP0 f _ _ _ _ y hnoE, hgeomPt y]
    set Eb : ℂ := Complex.exp (∑ l : Fin m, if l.val < t.band.val then
      (((n' : ℝ) * chargeBaseShift hmodel G l : ℝ) : ℂ) * flagScales (additiveChartExtension G) y l else 0) with hEb
    have hshift : ∀ (bpow : ℤ) {fpow : ℕ} (δ : Fin fpow → Option (Fin m)),
        flagShiftFrom (additiveChartExtension G) t.band.val (boundedPrefactorShift hmodel X G n' bpow δ) y =
          flagShiftFrom (additiveChartExtension G) 0 (boundedPrefactorShift hmodel X G n' bpow δ) y * Eb := by
      intro bpow fpow δ
      rw [flagShiftFrom_eq_mul_exp_below, hEb]
      congr 2
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs with hl
      · rw [boundedPrefactorShift_below hmodel X G n' bpow δ l (by omega)]
      · rfl
    -- the charge factor
    have hEQ : ‖Eb‖ * ‖Complex.exp (-(n' : ℂ) * (chartClock1Val G y - chartClock0Val G y))‖ ≤
        Real.exp ((n' : ℝ) * (Sc * (r + 1) + Kord)) := by
      rw [← norm_mul, hEb, ← Complex.exp_add, Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      rw [clockDiff_eq_chargeBaseShift_sum_local hmodel G y]
      have hsum : (∑ u : Fin m, (chargeBaseShift hmodel G u : ℂ) * flagScales (additiveChartExtension G) y u) =
          (∑ l : Fin m, if l.val < t.band.val then
            (chargeBaseShift hmodel G l : ℂ) * flagScales (additiveChartExtension G) y l else 0) +
          ∑ l : Fin m, if t.band.val ≤ l.val then
            (chargeBaseShift hmodel G l : ℂ) * flagScales (additiveChartExtension G) y l else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l.val < t.band.val
        · rw [if_pos hl, if_neg (by omega), add_zero]
        · rw [if_neg hl, if_pos (by omega), zero_add]
      have hlow : (∑ l : Fin m, if l.val < t.band.val then
          (((n' : ℝ) * chargeBaseShift hmodel G l : ℝ) : ℂ) * flagScales (additiveChartExtension G) y l else 0) =
          (n' : ℂ) * ∑ l : Fin m, if l.val < t.band.val then
            (chargeBaseShift hmodel G l : ℂ) * flagScales (additiveChartExtension G) y l else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        split_ifs
        · push_cast; ring
        · ring
      rw [hsum, hlow]
      set Aup : ℂ := ∑ l : Fin m, if t.band.val ≤ l.val then
        (chargeBaseShift hmodel G l : ℂ) * flagScales (additiveChartExtension G) y l else 0 with hAup
      set od : ℂ := chartClock1Ord G (complexOrdinaryPart y) - chartClock0Ord G (complexOrdinaryPart y) with hod
      have hexpr : (n' : ℂ) * (∑ l : Fin m, if l.val < t.band.val then
            (chargeBaseShift hmodel G l : ℂ) * flagScales (additiveChartExtension G) y l else 0) +
          -(n' : ℂ) * ((∑ l : Fin m, if l.val < t.band.val then
            (chargeBaseShift hmodel G l : ℂ) * flagScales (additiveChartExtension G) y l else 0) + Aup + od) =
          -((n' : ℂ) * (Aup + od)) := by ring
      rw [hexpr]
      have hAre : |Aup.re| ≤ Sc * (r + 1) := by
        rw [hAup, Complex.re_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [hScdef, Finset.sum_mul]
        refine Finset.sum_le_sum fun l _ => ?_
        split_ifs with hl
        · rw [Complex.re_ofReal_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hscl l hl) (abs_nonneg _)
        · rw [Complex.zero_re, abs_zero]
          exact mul_nonneg (abs_nonneg _) (by linarith)
      have hodn : ‖od‖ ≤ Kord := hKord _ hy32
      have hodre : |od.re| ≤ Kord := (Complex.abs_re_le_norm od).trans hodn
      have hre : (-((n' : ℂ) * (Aup + od))).re = -((n' : ℝ) * (Aup.re + od.re)) := by
        simp [Complex.mul_re]
      rw [hre]
      have hn0 : (0 : ℝ) ≤ n' := Nat.cast_nonneg _
      have h1 : -(Aup.re + od.re) ≤ Sc * (r + 1) + Kord := by
        have := neg_abs_le Aup.re; have := neg_abs_le od.re; linarith
      nlinarith
    -- the polynomial and exponential factors
    have hΛpoly : (1 + ‖outerLiftedLog hmodel X G y‖) ^ (P' + Nc) ≤
        (2 * (1 + CΛ)) ^ (2 * (P' + Nc)) * (1 + r) ^ (2 * (P' + Nc)) := by
      have h1 : 1 + ‖outerLiftedLog hmodel X G y‖ ≤ (2 * (1 + CΛ)) ^ 2 * (1 + r) ^ 2 := by
        have h2 : (2 + r) ^ 2 ≤ 4 * (1 + r) ^ 2 := by nlinarith
        have h3 : 1 + CΛ * (2 + r) ^ 2 ≤ (1 + CΛ) * (2 + r) ^ 2 := by nlinarith
        have h4 : (1 + CΛ) ≤ (1 + CΛ) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 + CΛ),
          mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ 4 * (1 + r) ^ 2)]
      calc (1 + ‖outerLiftedLog hmodel X G y‖) ^ (P' + Nc) ≤ ((2 * (1 + CΛ)) ^ 2 * (1 + r) ^ 2) ^ (P' + Nc) :=
            pow_le_pow_left₀ (by positivity) h1 _
        _ = (2 * (1 + CΛ)) ^ (2 * (P' + Nc)) * (1 + r) ^ (2 * (P' + Nc)) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
    have hΛexp : Real.exp (-(((Nc : ℝ) / dd - bβ) * (outerLiftedLog hmodel X G y).re)) ≤
        Real.exp (((Nc : ℝ) / dd - bβ) * CΛ) * Real.exp (-(target * r)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_left hΛlow hNbb
      have h2 := mul_le_mul_of_nonneg_right hNrate hr0
      nlinarith
    have hpw := hKb r hr0
    -- assemble
    by_cases hα : αs = 0
    · have hrem : remF p y = Eb *
          ((∑ e ∈ fringeTermIndex X word t.sign n',
            flagShiftFrom (additiveChartExtension G) 0 (boundedPrefactorShift hmodel X G n' e.1.2.1 e.2) y *
              boundedPrefactorOrd hmodel X G n' e.1.2.1 e.2 (complexOrdinaryPart y) *
              additivePrefix_boundedFringeKernel hmodel X G word t.sign n' e.1 (logChoiceUnitCount e.2) p
                ((additiveGeomPoint hmodel X G y).1, ((0 : ℂ), complexOrdinaryPart y))) -
          ∑ e ∈ boundedTermIndex X word t.sign n',
            flagShiftFrom (additiveChartExtension G) 0 (boundedPrefactorShift hmodel X G n' e.1.1 e.2) y *
              boundedPrefactorOrd hmodel X G n' e.1.1 e.2 (complexOrdinaryPart y) *
              additiveBoundedInner hmodel X G word t.sign n' e.1 (logChoiceUnitCount e.2) Nc
                ((additiveGeomPoint hmodel X G y).1, ((0 : ℂ), complexOrdinaryPart y))) := by
        simp only [remF, hpe, if_pos hα, hshift, mul_sub, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun e _ => by ring
        · exact Finset.sum_congr rfl fun e _ => by ring
      have hc1 := hcore p y hy32 hmidG hsa hΛT hpwin hanchor
      rw [hrem, norm_mul]
      calc ‖Eb‖ * ‖_‖ ≤ ‖Eb‖ * (Cc * ‖Complex.exp (-(n' : ℂ) * (chartClock1Val G y - chartClock0Val G y))‖ *
            (1 + ‖outerLiftedLog hmodel X G y‖) ^ (P' + Nc) *
            Real.exp (-(((Nc : ℝ) / dd - bβ) * (outerLiftedLog hmodel X G y).re))) :=
            mul_le_mul_of_nonneg_left hc1 (norm_nonneg _)
        _ = Cc * (‖Eb‖ * ‖Complex.exp (-(n' : ℂ) * (chartClock1Val G y - chartClock0Val G y))‖) *
            (1 + ‖outerLiftedLog hmodel X G y‖) ^ (P' + Nc) *
            Real.exp (-(((Nc : ℝ) / dd - bβ) * (outerLiftedLog hmodel X G y).re)) := by ring
        _ ≤ Cc * Real.exp ((n' : ℝ) * (Sc * (r + 1) + Kord)) *
            ((2 * (1 + CΛ)) ^ (2 * (P' + Nc)) * (1 + r) ^ (2 * (P' + Nc))) *
            (Real.exp (((Nc : ℝ) / dd - bβ) * CΛ) * Real.exp (-(target * r))) := by
            gcongr
        _ = (Cc * Real.exp ((n' : ℝ) * (Sc + Kord)) * (2 * (1 + CΛ)) ^ (2 * (P' + Nc)) *
              Real.exp (((Nc : ℝ) / dd - bβ) * CΛ)) *
            ((1 + r) ^ (2 * (P' + Nc)) * Real.exp (-(1 * r))) *
            Real.exp (-((max 0 t.budget + 1 / 2) * r)) := by
            have hex : Real.exp ((n' : ℝ) * (Sc * (r + 1) + Kord)) * Real.exp (-(target * r)) =
                Real.exp ((n' : ℝ) * (Sc + Kord)) *
                  (Real.exp (-(1 * r)) * Real.exp (-((max 0 t.budget + 1 / 2) * r))) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, htarget]; congr 1; ring
            calc _ = Cc * (2 * (1 + CΛ)) ^ (2 * (P' + Nc)) * (1 + r) ^ (2 * (P' + Nc)) *
                  Real.exp (((Nc : ℝ) / dd - bβ) * CΛ) *
                  (Real.exp ((n' : ℝ) * (Sc * (r + 1) + Kord)) * Real.exp (-(target * r))) := by ring
              _ = _ := by rw [hex]; ring
        _ ≤ (Cc * Real.exp ((n' : ℝ) * (Sc + Kord)) * (2 * (1 + CΛ)) ^ (2 * (P' + Nc)) *
              Real.exp (((Nc : ℝ) / dd - bβ) * CΛ)) * Kb * Real.exp (-((t.budget + 1 / 2) * r)) := by
            have hA0 : 0 ≤ Cc * Real.exp ((n' : ℝ) * (Sc + Kord)) * (2 * (1 + CΛ)) ^ (2 * (P' + Nc)) *
                Real.exp (((Nc : ℝ) / dd - bβ) * CΛ) := by positivity
            refine mul_le_mul (mul_le_mul_of_nonneg_left hpw hA0)
              (Real.exp_le_exp.mpr (by nlinarith [le_max_right 0 t.budget])) (Real.exp_pos _).le
              (mul_nonneg hA0 hKb0)
        _ = Ar * Real.exp (-((t.budget + 1 / 2) * r)) := by rw [hAr]
    · have hrem : remF p y = 0 := by
        simp only [remF, hpe, if_neg hα, mul_zero, Finset.sum_const_zero, sub_self]
      rw [hrem, norm_zero]
      positivity

end Hilbert16.AdditiveA
