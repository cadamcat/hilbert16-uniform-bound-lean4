import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRectangleCriticalCosts
import Hilbert16.CleanRoom.Calculus.AngularRectangleFarSourceCosts
import Hilbert16.CleanRoom.Calculus.NumberRectangleCosts
import Hilbert16.CleanRoom.Calculus.NumberTubeGeometry
import Hilbert16.Separation.BoundedWeights
import Hilbert16.Separation.PrecedingTubeAdmissible
import Hilbert16.Separation.WeightedHeights
/-! # The common rectangle cost from the critical sources

A fixed precision-cost product is required for joins and for the
small-reference later-child cutoffs. The other cutoffs absorb the
chosen coefficient by increasing the far threshold. Their actual
precision and cost still pay the strip weight.
Source: 03-separation.tex:959–1053,1335–1389.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The rectangle comparison reads these mechanisms at the given point. -/
def CriticalRectangleMechanism (p : Fin m) (hp : 0 < p.val) (path : FreePath F) (z : ℂ)
    {j : Fin m} (mechanism : SourceMechanism C j) : Prop :=
  match mechanism with
  | .join _ _ => True
  | .cutoff _ r _ _ _ _ _ =>
    ∃ child : Fin m, p ≤ child ∧ 0 < F.coefficient r child ∧
      (∀ l, l < child → F.coefficient r l = 0) ∧
      path.referenceLog r z.re ≤ Real.rpow (path.referenceLog (previousLevel p hp) z.re) ((3 : ℝ) / 2)

/-- The source cases which need a fixed numerical rate in the dependent
preceding rectangle estimate. -/
def CriticalRectangleSource (G : CoupledFamily A E p ell) (hp : 0 < p.val)
    (i : ι) (sign : Bool) (q : Fin (G.packet i sign).sourceCount) (z : ℂ) : Prop :=
  CriticalRectangleMechanism p hp (A.test i).path z ((G.packet i sign).source q).mechanism

/-- The coordinate cost at the proxy, measured in time at the preceding rate. -/
private def precedingProxyCost (B : CoupledProxyFamily G) (hp : 0 < p.val) (i : ι) (z : ℂ) : ℝ :=
  Real.exp (B.logarithm i (previousLevel p hp) z).re / (A.test i).path.rate (previousLevel p hp) z.re

/-- A fixed lower rate on the critical sources gives a fixed measured
cost at every actual source of the preceding rectangle. -/
theorem exists_preceding_proxy_measured_cost
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (base : CoupledFarThreshold G)
    {W ε σ elow : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W)
    (σ0 : 0 < σ) (elow0 : 0 < elow) (angles : ∀ i j, j < p → elow ≤ (A.test i).geometry.epsilon j)
    (paid : ∀ i sign (hp : 0 < p.val) q z, ((G.packet i sign).source q).value z ≠ 0 →
      CriticalRectangleSource G hp i sign q z →
      σ ≤ ((G.packet i sign).source q).precision * ((G.packet i sign).source q).costLower) :
    ∃ (d : ℝ), d = σ * min (Real.exp (-ε)) (smallReferenceCost 1 elow * Real.exp (-ε)) ∧ 0 < d ∧
    ∃ (far : CoupledFarThreshold G) (M : ℝ), 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount) (z : ℂ),
        z ∈ coupledDomain (B.narrowing i).geometry sign p →
        PrecedingTubeAdmissible A p i hp →
        (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        ((G.packet i sign).source q).value z ≠ 0 →
        d * precedingProxyCost B hp i z ≤
          ((G.packet i sign).source q).precision * ((G.packet i sign).source q).cost z := by
  obtain ⟨joinFar, Mj, _, Mj0, Mj64, ready0, joinBase⟩ :=
    exists_joinSource_preceding_proxy_baseline Q B base hW hε hεW
  obtain ⟨small, smallEq, smallPos, smallFar, Ms, _, _, _, readyJoin, smallBase⟩ :=
    exists_small_reference_cutoffSource_proxy_baseline Q B joinFar hW hε hεW elow elow0 angles
  let d := σ * min (Real.exp (-ε)) small
  have d0 : 0 < d := mul_pos σ0 (lt_min (Real.exp_pos _) smallPos)
  let requested := d / G.sourcePrecision
  have requested0 : 0 < requested := div_pos d0 G.sourcePrecision_positive
  obtain ⟨earlyFar, Me, _, _, _, readySmall, earlyCost⟩ :=
    exists_early_cutoffSource_arbitrary_cost Q B smallFar requested0 hW hε hεW
  obtain ⟨far, Ml, _, _, _, readyEarly, largeCost⟩ :=
    exists_large_reference_cutoffSource_arbitrary_cost Q B earlyFar requested0 hW hε hεW
  let M := max Mj (max Ms (max Me Ml))
  have Mj_le : Mj ≤ M := le_max_left _ _
  have Ms_le : Ms ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have Me_le : Me ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have Ml_le : Ml ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨d, by rw [show d = σ * min (Real.exp (-ε)) small from rfl, smallEq], d0,
    far, M, Mj0.trans_le Mj_le, Mj64.trans Mj_le, ?_, ?_⟩
  · intro i u h
    exact ready0 i u (readyJoin i u (readySmall i u (readyEarly i u h)))
  intro i sign hp q z hz hin start ready margin slope height active
  let src := (G.packet i sign).source q
  let x := precedingProxyCost B hp i z
  have rate := rate_pos_of_proxy_mem B (previousLevel p hp) ⟨sign, hz⟩
  have x0 : 0 ≤ x := div_nonneg (Real.exp_pos _).le rate.le
  have cost0 : 0 ≤ src.cost z := (proxy_source_cost_positive B hz active).le
  have readyE := readyEarly i z.re ready
  have readyS := readySmall i z.re readyE
  have readyJ := readyJoin i z.re readyS
  have baseCost : src.costLower * src.mechanism.baseline sign (A.test i) z ≤ src.cost z :=
    src.cost_comparison z ((G.packet i sign).source_in_band q active) (far.packet_ready i z.re ready) active
  have fromLarge (cost : requested * x ≤ src.cost z) : d * x ≤ src.precision * src.cost z := by
    have cancel : G.sourcePrecision * requested = d := by
      dsimp only [requested]
      field_simp [G.sourcePrecision_positive.ne']
    calc
      d * x = G.sourcePrecision * (requested * x) := by rw [← mul_assoc, cancel]
      _ ≤ G.sourcePrecision * src.cost z := mul_le_mul_of_nonneg_left cost G.sourcePrecision_positive.le
      _ ≤ src.precision * src.cost z := mul_le_mul_of_nonneg_right (G.source_precision i sign q) cost0
  have fromCritical {c : ℝ} (c_ge : min (Real.exp (-ε)) small ≤ c)
      (baseline : c * x ≤ src.mechanism.baseline sign (A.test i) z)
      (hcritical : CriticalRectangleSource G hp i sign q z) : d * x ≤ src.precision * src.cost z := by
    have basenonneg : 0 ≤ src.mechanism.baseline sign (A.test i) z := by
      have c0 := (le_min (Real.exp_pos (-ε)).le smallPos.le).trans c_ge
      exact (mul_nonneg c0 x0).trans baseline
    calc
      d * x ≤ σ * (c * x) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c_ge σ0.le) x0
      _ ≤ σ * src.mechanism.baseline sign (A.test i) z := mul_le_mul_of_nonneg_left baseline σ0.le
      _ ≤ (src.precision * src.costLower) * src.mechanism.baseline sign (A.test i) z :=
        mul_le_mul_of_nonneg_right (paid i sign hp q z active hcritical) basenonneg
      _ ≤ src.precision * src.cost z := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left baseCost src.precision_positive.le
  cases mechanism : src.mechanism with
  | join j hj =>
    apply fromCritical (min_le_left _ _)
    · rw [mechanism]
      exact joinBase i sign hp q j hj z hin start readyJ margin (Mj_le.trans slope) height active
    · unfold CriticalRectangleSource CriticalRectangleMechanism
      have h : ((G.packet i sign).source q).mechanism = .join j hj := mechanism
      rw [h]
      trivial
  | cutoff rule r hrj hr hbefore cosine later =>
    obtain ⟨child, _, coefficient, before⟩ := F.leading r hr
    by_cases soon : child < p
    · exact fromLarge (earlyCost i sign hp q rule r hrj hr hbefore cosine later mechanism
        child coefficient before soon z hz hin start readyE margin (Me_le.trans slope) height active)
    · have hpchild := le_of_not_gt soon
      by_cases smallRef : (A.test i).path.referenceLog r z.re ≤
          Real.rpow ((A.test i).path.referenceLog (previousLevel p hp) z.re) ((3 : ℝ) / 2)
      · apply fromCritical (min_le_right _ _)
        · rw [mechanism]
          simpa only [x, precedingProxyCost, mul_div_assoc] using smallBase i sign hp q rule r hrj hr hbefore
            cosine later mechanism child coefficient before hpchild z hz hin start readyS margin
            (Ms_le.trans slope) height smallRef active
        · unfold CriticalRectangleSource CriticalRectangleMechanism
          have h : ((G.packet i sign).source q).mechanism = .cutoff rule r hrj hr hbefore cosine later := mechanism
          rw [h]
          exact ⟨child, hpchild, coefficient, before, smallRef⟩
      · exact fromLarge (largeCost i sign hp q rule r hrj hr hbefore cosine later mechanism
          child coefficient before hpchild z hz hin start ready margin (Ml_le.trans slope) height
          (lt_of_not_ge smallRef) active)

#print axioms exists_preceding_proxy_measured_cost

end Hilbert16.CleanRoom
