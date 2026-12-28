import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.UniformProxyGoodness
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.IndependentAnchorDivergence
import Hilbert16.Blueprint.Pending.RootProxyCentralAnchors
import Hilbert16.Blueprint.Systems
import Hilbert16.RootTargets.Pending.RootProxyHeights
import Hilbert16.RootTargets.RootAnalytic
import Hilbert16.RootTargets.RootControl
import Hilbert16.RootTargets.RootFamily
import Hilbert16.RootTargets.RootJoint
import Hilbert16.RootTargets.RootRequest
import Hilbert16.RootTargets.RootSupply
import Hilbert16.RootTargets.RootTail
import Hilbert16.Separation.GoodPhase
/-
Eventual goodness of the enlarged first-band package.

The enlarged family keeps the paths, working anchors and threshold list of
the joint family, so it inherits uniform forward thresholds, and its
anchors diverge. Every test already has geometric room before its backstep
window, so backstep eligibility for any far threshold of this family holds
on a final tail. On that tail the anchors lie in the narrowed domain and
are central, the anchor height dominates twice every left height on a
factor-four column, and the barrier is regular on every cut of the window.
At the first band the narrowed domain lies between its two outer sides:
a lateral room reaching the opposite side would contain an opposite side
point, where the barrier vanishes, against its positivity on the domain.
Hence every cut frontier point lies on the cut or on a side.
Source: 03-separation.tex:91–112,321–433,807–848,888–898,1335–1374.
-/
noncomputable section

namespace Hilbert16.RootTargets

open Set Filter
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- At the first band, the narrowed full domain of any proxy family lies
strictly between its two outer side graphs.
Source: 03-separation.tex:321–433 (the positive component of the side
function, bounded by its two sides). -/
theorem rootProxy_twoSided {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    (B : CoupledProxyFamily G) (hp : p.val = 0) (i : ι) :
    B.TwoSidedGraphDomain i := by
  rintro z ⟨s, j, hjp, hroom, hcond⟩ sign
  let Q := (B.narrowing i).geometry
  have hj : j = p := Fin.ext (by have := Fin.le_iff_val_le_val.mp hjp; omega)
  rw [hj] at hroom
  rw [if_neg (by rw [hj]; exact lt_irrefl p)] at hcond
  have hflip : ∀ y : ℂ, signedHeight (!s) y = -signedHeight s y := by
    intro y
    cases s <;> simp [signedHeight, lateralSign]
  have hstart : Q.commonStart < z.re := by
    have h := hroom.1
    rwa [Q.common_start] at h
  by_cases hsign : sign = s
  · rw [hsign]
    exact hcond
  · have hsn : sign = !s := by
      cases s <;> cases sign <;> simp_all
    rw [hsn]
    by_contra hcon
    rw [not_lt] at hcon
    set u := z.re with hu
    let w := atHeight (!s) u ((Q.room (!s) p).side u)
    have hw0 : B.x i w = 0 := B.x_atHeight_side_eq_zero i (!s) hstart
    have hwh : signedHeight s w = -(Q.room (!s) p).side u := by
      have h := Hilbert16.Separation.signedHeight_atHeight (!s) u ((Q.room (!s) p).side u)
      rw [hflip] at h
      linarith
    have hwre : w.re = u := Hilbert16.Separation.atHeight_re _ _ _
    have hrs : (Q.room s p).start < u := by rw [Q.common_start]; exact hstart
    have hrn : (Q.room (!s) p).start < u := by rw [Q.common_start]; exact hstart
    have hord_s := (Q.room s p).ordered u hrs
    have hord_n := (Q.room (!s) p).ordered u hrn
    have hgood_n := ((Q.room (!s) p).collar_small u hrn).1
    have hcw_n := (Q.room (!s) p).collar_positive u hrn
    have hsw_n := (Q.room (!s) p).side_positive u hrn
    have hgood_s := ((Q.room s p).collar_small u hrs).1
    have hcw_s := (Q.room s p).collar_positive u hrs
    have hsw_s := (Q.room s p).side_positive u hrs
    have hzlow : (Q.room s p).lower u < signedHeight s z := hroom.2.1
    have hzn : (Q.room (!s) p).side u ≤ -signedHeight s z := by
      rw [← hflip]
      exact hcon
    have hwdom : w ∈ B.domain i := by
      show w ∈ fullCoupledDomain Q p
      refine ⟨s, p, le_rfl, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [hwre]
        exact hrs
      · rw [hwre, hwh]
        linarith
      · rw [hwre, hwh]
        linarith [hord_s.2.2, hord_s.2.1, hord_n.2.1]
      · rw [if_neg (lt_irrefl p), hwre, hwh]
        linarith [hord_s.2.1, hord_n.2.1]
    have hpos : 0 < B.x i w := B.positive i w hwdom
    linarith

/-- Uniform forward thresholds give backstep eligibility on a final tail,
for any threshold built from the family's comparison expressions.
Source: 03-separation.tex:91–112,1335–1374. -/
theorem rootForward_eventually_eligible {R : PacketRequest m n k b}
    {A : ControlledPacketTests F b R ℕ} (forward : A.UniformForwardThresholds)
    (j : Fin m) (H : RateThreshold m)
    (hH : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) :
    ∀ᶠ q in atTop, (A.test q).BackstepEligible H := by
  obtain ⟨N, hN⟩ := forward H hH (R.backstep + 1) le_rfl
  refine eventually_atTop.mpr ⟨N, fun q hq => ⟨?_, fun u hu => hN q hq u (by linarith)⟩⟩
  exact (A.test q).commonStart_lt_workingAnchor

variable {D : PacketData C}
  {targets : PacketTargets C (D.plan (rootRequest D)).working}
  {S : RootAnchorSupply D targets} {J : RootJointFamily S}

/-- The enlarged family inherits uniform forward thresholds. -/
theorem jointEnlarge_forward (hfwd : J.A.UniformForwardThresholds) :
    (jointEnlargeFamily J).UniformForwardThresholds :=
  hfwd.of_subsequence (jointTailShift J)
    (fun _ _ h => Nat.add_lt_add_right h _) rfl
    (fun q => (jointEnlarge_spec J q).1) (fun q => (jointEnlarge_spec J q).2.1) le_rfl

/-- The enlarged anchors diverge. -/
theorem jointEnlarge_anchors_tendsto (En : RootEnlargedFamily J) :
    Tendsto (fun q => ((jointEnlargeFamily J).test q).workingAnchor) atTop atTop := by
  have hidx : Tendsto (fun q => J.idx (q + jointTailCount J)) atTop atTop :=
    (J.idx_strict.comp (fun _ _ h => Nat.add_lt_add_right h _)).tendsto_atTop
  have h := S.tests.workingAnchor_tendsto_atTop.comp hidx
  refine h.congr (fun q => ?_)
  exact (En.anchor_eq q).symm

/-- The enlarged package is good on a final tail.
Source: 03-separation.tex:321–433,807–848,888–898,1335–1374. -/
theorem rootEnlarged_eventually_good (En : RootEnlargedFamily J)
    (hfwd : J.A.UniformForwardThresholds) :
    ∃ N, ∀ q, N ≤ q → RootProxyGoodAt (rootEnlargedPackage En) q := by
  let P0 := rootEnlargedPackage En
  have hforward := jointEnlarge_forward hfwd
  have hanch := jointEnlarge_anchors_tendsto En
  have heg := rootForward_eventually_eligible hforward C.firstBand
    P0.growth.far.threshold P0.growth.far.expressions
  have hep := rootForward_eventually_eligible hforward C.firstBand
    P0.proxy.far.threshold P0.proxy.far.expressions
  have unit : 1 ≤ (J.Rq.withBackstep (jointTargetBackstep J)
      (jointTargetBackstep_le J)).backstep := by
    have pos := mul_pos J.rateConstant_positive (Real.log_pos (show (1 : ℝ) < 4 by norm_num))
    have len := (J.Rq.withBackstep (jointTargetBackstep J)
      (jointTargetBackstep_le J)).safeIntervalLength_positive
    linarith [En.backstep_cleared]
  have hadm : ∀ᶠ q in atTop, ((((jointEnlargeFamily J).test q).workingAnchor : ℝ) : ℂ) ∈
      P0.proxy.domain q := by
    filter_upwards [hep] with q hq
    exact P0.proxy.full_forward_of_eligible q hq _ (by linarith)
      (fun h => absurd h (by rw [C.firstBand_zero]; exact lt_irrefl 0))
  have hcent := P0.proxy.eventually_root_central_anchors C.firstBand_zero hanch hadm
  have hfrac := P0.proxy.eventually_column_height_fraction P0.ratios hforward hcent
    (ρ := 1 / 2) (by norm_num)
  have hbar := P0.proxy.eventually_barrier_regular hforward
    (J.Rq.withBackstep (jointTargetBackstep J) (jointTargetBackstep_le J)).backstep
    (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (heg.and (hep.and (hfrac.and hbar)))
  refine ⟨N, fun q hq => ?_⟩
  obtain ⟨hg, hp, hf, hb⟩ := hN q hq
  exact {
    eligible := hg
    narrow_start := P0.proxy.commonStart_lt_workingAnchor_of_backstepEligible q hp
      (fun h => absurd h (by rw [C.firstBand_zero]; exact lt_irrefl 0)) unit
    anchor_positive := hf.1
    fraction := fun col h1 h2 => hf.2 hp col h1 (fun h => absurd h (by rw [C.firstBand_zero]; exact lt_irrefl 0)) h2
    barrier_regular := hb
    heights_bounded := fun col hcol => (rootProxy_heights P0.proxy q hp col hcol (fun h => absurd h (by rw [C.firstBand_zero]; exact lt_irrefl 0))).1
    heights_nonempty := fun col hcol => (rootProxy_heights P0.proxy q hp col hcol (fun h => absurd h (by rw [C.firstBand_zero]; exact lt_irrefl 0))).2.1
    height_nonnegative := fun col hcol => (rootProxy_heights P0.proxy q hp col hcol (fun h => absurd h (by rw [C.firstBand_zero]; exact lt_irrefl 0))).2.2
    frontier := fun left hleft z hz =>
      (rootProxy_twoSided P0.proxy C.firstBand_zero q).cut_frontier_of_backstepEligible
        hp (fun h => absurd h (by rw [C.firstBand_zero]; exact lt_irrefl 0)) hleft hz }

#print axioms rootProxy_twoSided
#print axioms rootForward_eventually_eligible
#print axioms jointEnlarge_forward
#print axioms jointEnlarge_anchors_tendsto
#print axioms rootEnlarged_eventually_good

end Hilbert16.RootTargets
