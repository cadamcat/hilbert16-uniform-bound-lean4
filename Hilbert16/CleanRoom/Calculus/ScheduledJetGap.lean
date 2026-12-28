import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveGapTransfer
import Hilbert16.CleanRoom.Calculus.PositiveInsideFree
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.ScheduledJetWeight
import Hilbert16.CleanRoom.Calculus.ScheduledLocalJets
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.Retest.FormalArray
/-! # The common weighted gap at an entering or terminal fringe

The retained buffer absorbs the real weight of every fixed
derivative. The same tolerance can be used at the preceding
transition and, when needed, at the terminal transition.
Source: `02-flags.tex:602–630`, `04-calculus.tex:561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {O : FlagPacketResponse A seed} {s : Bool} {p j node : Fin m}
  {w : List (ComplexDerivativeSlot (n + k))} {lead η : ℝ}

/-- The gap of a single word is needed only at earlier joins for
the propagation of growth through the present band. -/
def JetGapsBelow (O : FlagPacketResponse A seed) (w : List (ComplexDerivativeSlot (n + k)))
    (lead : ℝ) (level : ℕ) : Prop :=
  ∃ (M c : ℝ) (far : RateThreshold m), 0 < M ∧ 0 < c ∧ CommonFar A far ∧
    ∀ i sign (j : Fin m), j.val < level → ∀ z, z ∈ ((O.family.test i).geometry.room sign j).fringe →
      ForwardTarget A far i z → lead ≤ familyLead A i z →
      ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet w z -
        nextZeroPrefixJet (O.evaluation i) (C.coefficient true 0).value sign j w z‖ ≤ M * Real.exp
          (-c * (((O.family.test i).geometry.determination sign j).scale j z).re)

theorem jetGapsBelow (gaps : ZeroPrefixGapsOn Q O (fun i z => lead ≤ familyLead A i z))
    (hw : w ∈ Q.derivatives) (level : ℕ) : JetGapsBelow O w lead level := by
  obtain ⟨M, c, far, M0, c0, named, read⟩ := gaps
  exact ⟨M, c, far, M0, c0, named, fun i sign j _ => read w hw i sign j⟩

namespace JetWeight

variable (W : JetWeight F node)

/-- Use the reference logarithm for the numerical comparison. -/
def cost {T : PacketTest F n b R} (E : PacketEvaluation C T) (s : Bool) (j : Fin m)
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℝ :=
  Real.exp (W.power * T.path.referenceLog node z.re) * ‖jetError E s j w z‖

theorem error_compare {T : PacketTest F n b R} (E : PacketEvaluation C T)
    (w : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (retained : j ≤ node) (room : z ∈ (T.geometry.room s j).domain)
    (small : T.geometry.error.value z.re ≤ 1) :
    ‖W.error E s j w z‖ ≤ Real.exp |W.power| * W.cost E s j w z ∧
    W.cost E s j w z ≤ Real.exp |W.power| * ‖W.error E s j w z‖ := by
  obtain ⟨le, ge⟩ := W.compare T.geometry s j z retained room small
  unfold cost error
  rw [norm_mul, ← mul_assoc, ← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right le (norm_nonneg _), mul_le_mul_of_nonneg_right ge (norm_nonneg _)⟩

theorem weightedGapBelow (D : ℝ) {level : ℕ} (limit : level ≤ node.val + 1)
    (gaps : JetGapsBelow O w lead level)
    (rates : CommonFar A A.threshold) (tol : 0 < η) :
    ∃ H, CommonFar A H ∧ ∀ i s (j : Fin m), j.val < level → ∀ z ∈ ((O.family.test i).geometry.room s j).fringe,
      H.Ready (A.test i).path z.re → lead ≤ familyLead A i z →
        ‖W.factor (O.family.test i).path z *
          (((O.evaluation i).raw s ⟨j.castSucc, 0⟩).jet w z -
            nextZeroPrefixJet (O.evaluation i) (C.coefficient true 0).value s j w z)‖ ≤ η *
              Real.exp (-(D * (O.family.test i).path.referenceLog j z.re)) := by
  obtain ⟨M, c, far, M0, c0, named, read⟩ := gaps
  obtain ⟨limit, pay⟩ := exists_log_absorb O.family.bufferBound (Real.exp |W.power| * M) (D + |W.power|) c0 tol
  obtain ⟨L, cl, time⟩ := bandClockThreshold O.family 0
  let H := rateGapLevelThreshold m limit
  refine ⟨⟨A.threshold.comparisons ++ far.comparisons ++ L.comparisons ++ H.comparisons⟩, ?_, ?_⟩
  · intro e he
    simp only [List.mem_append] at he
    rcases he with ((h | h) | h) | h
    · exact rates e h
    · exact named e h
    · exact cl e h
    · exact rateGapLevelThreshold_commonFar A limit e h
  intro i s j before z fringe ready large
  have retained : j ≤ node := Fin.le_def.mpr (by omega)
  let T := O.family.test i
  obtain ⟨r, high⟩ := (RateThreshold.ready_append _ H).mp ready
  obtain ⟨r, low⟩ := (RateThreshold.ready_append _ L).mp r
  obtain ⟨base, enough⟩ := (RateThreshold.ready_append A.threshold far).mp r
  have clock := time i z.re (T.geometry.commonStart_lt_of_mem_room fringe.1) ((O.ready_iff i _ _).mpr low)
  have cut : (A.test i).workingAnchor - R.backstep ≤ z.re :=
    (A.test i).cut_le_re_of_mem_room (O.domain_subset i s j fringe.1)
  have gap := read i s j before z fringe ⟨cut, RateThreshold.Ready.rateReady base, enough⟩ large
  let x := T.path.referenceLog j z.re
  let y := T.path.referenceLog node z.re
  let Z := ((T.geometry.determination s j).scale j z).re
  have x0 : 0 ≤ x := zero_le_one.trans (T.geometry.reference_positive s j j z.re fringe.1.1).le
  have y0 : 0 ≤ y := zero_le_one.trans (T.geometry.reference_positive s j node z.re fringe.1.1).le
  have later : limit ≤ x := rateGapLevelThreshold_log_ge ((O.ready_iff i _ _).mpr high) j
  have buffer : Real.exp x / (1 + x) ^ O.family.bufferBound ≤ Z := by
    refine le_trans ?_ (T.geometry.retained_buffer s j j z le_rfl fringe.1)
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos (by linarith : 0 < 1 + x) _)
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + x) (O.family.buffer_bound i))
  have multiplier := (W.compare T.geometry s j z retained fringe.1 clock.accurate.le).1
  rw [norm_mul]
  refine (mul_le_mul multiplier gap (norm_nonneg _) (by positivity)).trans ?_
  have exponent : W.power * y ≤ |W.power| * x :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) y0).trans
      (mul_le_mul_of_nonneg_left (clock.ordered retained) (abs_nonneg _))
  have raised := Real.exp_le_exp.mpr exponent
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left raised (Real.exp_pos _).le)
    (show 0 ≤ M * Real.exp (-c * Z) by positivity)).trans ?_
  have result := mul_le_mul_of_nonneg_right (pay x x Z later le_rfl x0 buffer)
    (Real.exp_pos (-(D * x))).le
  rw [add_mul, Real.exp_add] at result
  convert result using 1
  rw [Real.exp_neg (D * x)]
  field_simp

theorem weightedGapAtPower (D : ℝ) (gaps : ZeroPrefixGapsOn Q O (fun i z => lead ≤ familyLead A i z))
    (rates : CommonFar A A.threshold) (hw : w ∈ Q.derivatives) (tol : 0 < η) :
    ∃ H, CommonFar A H ∧ ∀ i s j, j ≤ node → ∀ z ∈ ((O.family.test i).geometry.room s j).fringe,
      H.Ready (A.test i).path z.re → lead ≤ familyLead A i z →
        ‖W.factor (O.family.test i).path z *
          (((O.evaluation i).raw s ⟨j.castSucc, 0⟩).jet w z -
            nextZeroPrefixJet (O.evaluation i) (C.coefficient true 0).value s j w z)‖ ≤ η *
              Real.exp (-(D * (O.family.test i).path.referenceLog j z.re)) := by
  obtain ⟨H, common, read⟩ := W.weightedGapBelow D le_rfl (jetGapsBelow gaps hw (node.val + 1)) rates tol
  exact ⟨H, common, fun i s j hj => read i s j (Nat.lt_succ_of_le hj)⟩

theorem weightedGap (gaps : ZeroPrefixGapsOn Q O (fun i z => lead ≤ familyLead A i z))
    (rates : CommonFar A A.threshold) (hw : w ∈ Q.derivatives) (tol : 0 < η) :
    ∃ H, CommonFar A H ∧ ∀ i s j, j ≤ node → ∀ z ∈ ((O.family.test i).geometry.room s j).fringe,
      H.Ready (A.test i).path z.re → lead ≤ familyLead A i z →
        ‖W.factor (O.family.test i).path z *
          (((O.evaluation i).raw s ⟨j.castSucc, 0⟩).jet w z -
            nextZeroPrefixJet (O.evaluation i) (C.coefficient true 0).value s j w z)‖ ≤ η := by
  obtain ⟨H, common, bound⟩ := W.weightedGapAtPower 0 gaps rates hw tol
  exact ⟨H, common, fun i s j hj z hz ready late => by
    simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one] using bound i s j hj z hz ready late⟩

#print axioms weightedGapBelow
#print axioms weightedGapAtPower
#print axioms error_compare
#print axioms weightedGap

end JetWeight
end Hilbert16.CleanRoom.Route
