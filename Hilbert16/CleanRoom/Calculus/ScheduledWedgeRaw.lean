import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.ScheduledJetPrice
import Hilbert16.CleanRoom.Calculus.ScheduledJetWeight
import Hilbert16.CleanRoom.Calculus.ScheduledLocalJets
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeData
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.CleanRoom.Calculus.ScheduledWedgePrice
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeProximity
import Hilbert16.CleanRoom.Calculus.SourcePayments
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.InnerMaximum
/-! # The initial bounds for the corrected jet in its own band

Use one price for the raw estimate, the estimate on a safe column
and the estimate on its entering collar. The price includes the
terminal jet and the errors of both analytic corrections.
Source: `03-separation.tex:149–172,435–499,1335–1374`,
`04-calculus.tex:34–77,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.Series
open private comparisonPrice from Hilbert16.CleanRoom.Calculus.ScheduledJetPrice

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {T : PacketTest F n b R} {p j : Fin m}
  {w : List (ComplexDerivativeSlot (n + k))}

def correctedPrice (K M : ℝ) := (1 + (K + M)) * 2 + 1

private theorem correctGrowth {a b f v : ℂ} {X Y K M D : ℝ}
    (pos : 0 < K) (nonneg : 0 ≤ M) (loss : 0 ≤ D) (large : 1 ≤ Y)
    (close : X ≤ Y + 1) (weight : ‖f‖ ≤ Real.exp (1 * X))
    (raw : logPlusNorm a ≤ K * X + K * D) (term : ‖b‖ ≤ M)
    (near : ‖v - f * (a - b)‖ ≤ 1) :
    ‖v‖ ≤ Real.exp (correctedPrice K M * Y + correctedPrice K M * D) := by
  let L := 2 * (Y + D)
  have one : 1 ≤ L := by unfold L; linarith
  have dominate : X + D ≤ L := by unfold L; linarith
  have bound := comparisonPrice (P := 1) pos nonneg one
    (weight.trans (Real.exp_le_exp.mpr (by linarith)))
    (raw.trans (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left dominate pos.le)) term
  have first := (norm_le_norm_sub_add v (f * (a - b))).trans (add_le_add near bound)
  rw [add_comm (1 : ℝ)] at first
  refine first.trans ((exp_add_one_le_exp_add_one
    (mul_nonneg (by positivity) (zero_le_one.trans one))).trans (Real.exp_le_exp.mpr ?_))
  unfold correctedPrice L
  linarith

structure WedgeRaw (E : PacketEvaluation C T) (H : RateThreshold m) (K J : ℝ)
    (j : Fin m) (z : ℂ) (v : ℂ) (y : ℝ) : Prop where
  bound : ‖v‖ ≤ Real.exp (J * y + J * T.path.enteringExceptional j)
  safe : SafeColumn E H K z.re → ‖v‖ ≤ Real.exp (J * y)
  side : z ∈ (T.geometry.room (wedgeSign z) j).fringe → ‖v‖ ≤ Real.exp (J * y)
  entering : ∀ q : Fin m, q.val + 1 = j.val → ∀ u, SafeColumn E H K u →
    wedgeThreshold T j u < T.path.enteringExceptional j →
    signedHeight (wedgeSign z) z = (T.geometry.room (wedgeSign z) q).good z.re →
    |T.path.referenceLog q z.re - T.path.referenceLog q u| ≤ 4 * Real.log (2 + T.path.enteringExceptional j) →
    ‖v‖ ≤ Real.exp (J * y)

set_option maxHeartbeats 2200000 in
theorem JetWeight.wedgeRaw (W : JetWeight F p) (O : FlagPacketResponse A seed)
    (rates : CommonFar A A.threshold) (wide : 4 ≤ R.collarWindowConstant)
    (hw : w ∈ R.derivatives) (labels : ∀ s (j : Fin m), (s, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ R.labels)
    (coeff : closure R.ordinary.larger ⊆ (C.coefficient true 0).domain) :
    ∃ (H : RateThreshold m) (K : ℝ), CommonFar A H ∧ 0 ≤ K ∧
      ∀ i j, j ≤ p → ∀ z ∈ ((O.family.test i).geometry.room (wedgeSign z) j).belowSide,
        H.Ready (A.test i).path z.re → ∀ v Z : ℂ, 1 ≤ Z.re →
        ‖Z - ((O.family.test i).geometry.determination (wedgeSign z) j).scale j z‖ ≤ 1 →
        ‖v - W.error (O.evaluation i) (wedgeSign z) j w z‖ ≤ 1 →
        WedgeRaw (O.evaluation i) O.bounds.threshold O.bounds.constant K j z v Z.re := by
  classical
  choose gate common pay using fun l : {j : Fin m // j ≤ p} => W.factorBelow O.family l.property
  obtain ⟨H, named, read⟩ := exists_common_threshold_of_finite O.family gate common
  obtain ⟨M, M0, term⟩ := terminalJet_bound C coeff w
  let B := O.bounds
  have far : CommonFar A B.threshold := by
    intro e he
    obtain ⟨d, hd, eq⟩ := B.threshold_expressions e he
    obtain ⟨x, hx, ex⟩ := O.family_threshold_expressions d hd
    rw [eq, ex]
    exact rates x hx
  have pos := B.constant_positive
  refine ⟨⟨H.comparisons ++ B.threshold.comparisons⟩, correctedPrice B.constant M,
    CommonFar.append (A := A) named far, by unfold correctedPrice; positivity, ?_⟩
  intro i j hj z hit ready v Z large close near
  let T := O.family.test i
  let s := wedgeSign z
  let X := (T.geometry.determination s j).scale j z
  obtain ⟨rh, rb⟩ := (RateThreshold.ready_append H B.threshold).mp ready
  have win : T.InWindow B.threshold z.re := ⟨T.cut_le_re_of_mem_room hit.1, (O.ready_iff i _ _).mpr rb⟩
  have demand : T.MainDemandAt R s ⟨j.castSucc, 0⟩ z := Or.inl ⟨j, 0, rfl, labels s j, hit⟩
  have weight := (pay ⟨j, hj⟩ i s z hit.1 (read ((O.ready_iff i _ _).mpr rh) _)).2.2
  have upper : X.re ≤ Z.re + 1 := by
    have le : (X - Z).re ≤ 1 := (Complex.re_le_norm (X - Z)).trans (by rw [norm_sub_rev]; exact close)
    rw [Complex.sub_re] at le
    linarith
  have small (raw : logPlusNorm (((O.evaluation i).raw s ⟨j.castSucc, 0⟩).jet w z) ≤ B.constant * X.re) :
      ‖v‖ ≤ Real.exp (correctedPrice B.constant M * Z.re) := by
    have bound := correctGrowth pos M0 (le_refl (0 : ℝ)) large upper weight
      (by rw [mul_zero, add_zero]; exact raw) (term T s j z hit.1) (v := v) near
    simpa only [mul_zero, add_zero] using bound
  refine ⟨correctGrowth pos M0 (wedgeLoss_nonneg T j) large upper weight
    (B.raw_growth i s j 0 w hw z ⟨⟨hit, win⟩, demand⟩) (term T s j z hit.1) near,
    fun safe => small (safe.growth s j 0 w hw z hit rfl win demand),
    fun fringe => small (B.side_growth i s j 0 w hw z ⟨fringe, win⟩ demand), ?_⟩
  intro q next u safe big edge window
  have earlier : 0 < j.val := by omega
  have before : (⟨j.val - 1, by omega⟩ : Fin m) = q := Fin.ext (by simp only; omega)
  have past := T.geometry.commonStart_lt_of_mem_room hit.1
  have width := (T.geometry.room s q).collar_positive z.re (by rwa [T.geometry.common_start])
  apply small
  refine safe.entering s j earlier 0 big w hw z ?_ hit.1 win demand ?_
  · rw [before]
    apply pointOnCollar (T := T) past
    · exact (sub_lt_self _ width).trans_eq edge.symm
    · exact edge.trans_lt (lt_add_of_pos_right _ width)
  · rw [before]
    exact window.trans (mul_le_mul_of_nonneg_right wide
      (Real.log_nonneg (by linarith [wedgeLoss_nonneg T j])))

#print axioms JetWeight.wedgeRaw

end Hilbert16.CleanRoom.Route
