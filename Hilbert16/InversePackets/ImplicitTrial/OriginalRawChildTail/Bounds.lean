import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.RequestBoundsRestriction
/-! # Differentiated bounds on a smaller finite request -/

noncomputable section

namespace Hilbert16.InversePackets

open Hilbert16.Blueprint
open Hilbert16.Blueprint.RequestBoundsRestriction

set_option linter.defProp false

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}

/-- A source term of the smaller request: the same term, read past the cut of the smaller
request, where its rooms and collars lie. -/
def PacketSource.weaken {T : PacketTest F n b O} {E : PacketEvaluation C T}
    {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (S : PacketSource E sign j H) (h : R.Refines O) :
    PacketSource (E.weaken h) sign j H where
  mechanism := S.mechanism
  value := fun z => if T.workingAnchor - R.backstep < z.re then S.value z else 0
  support := by
    intro z hz
    have hcut : T.workingAnchor - R.backstep < z.re := by
      by_contra hc
      exact hz (by simp only [if_neg hc])
    have hS : z ∈ S.mechanism.region E sign := S.support (by
      show S.value z ≠ 0
      intro h0
      exact hz (by simp only [if_pos hcut, h0]))
    revert hS
    cases S.mechanism with
    | cutoff => exact id
    | join i _ =>
      intro hS
      show z ∈ ((T.geometry.restrictStart (T.workingAnchor - R.backstep)
        (T.commonStart_le_weakenCut h)).room sign i).collar
      rw [AngularGeometry.restrictStart_collar]
      exact ⟨hS, hcut⟩
  cost := S.cost
  costLower := S.costLower
  costLower_positive := S.costLower_positive
  cost_comparison := by
    intro z hz hready hne
    have hcut : T.workingAnchor - R.backstep < z.re := hz.1
    exact S.cost_comparison z (T.weaken_domain_subset h hz) hready
      (by simpa only [if_pos hcut] using hne)
  cost_positive := by
    intro z hz hready hne
    have hcut : T.workingAnchor - R.backstep < z.re := hz.1
    exact S.cost_positive z (T.weaken_domain_subset h hz) hready
      (by simpa only [if_pos hcut] using hne)
  prefactor := S.prefactor
  prefactor_positive := S.prefactor_positive
  precision := S.precision
  precision_positive := S.precision_positive
  estimate := by
    intro z hz hready
    have hcut : T.workingAnchor - R.backstep < z.re := hz.1
    simpa only [if_pos hcut] using S.estimate z (T.weaken_domain_subset h hz) hready

theorem PacketSource.weaken_value_of_lt {T : PacketTest F n b O} {E : PacketEvaluation C T}
    {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (S : PacketSource E sign j H) (h : R.Refines O) {z : ℂ}
    (hz : T.workingAnchor - R.backstep < z.re) :
    (PacketSource.weaken S h).value z = S.value z := if_pos hz

def SourceDecomposition.weaken {T : PacketTest F n b O} {E : PacketEvaluation C T}
    {sign : Bool} {j : Fin m} {a : PacketAtom C}
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    {H : RateThreshold m} (D : SourceDecomposition E sign j a word direction H)
    (h : R.Refines O) :
    SourceDecomposition (E.weaken h) sign j a word direction H where
  count := D.count
  source := fun q => PacketSource.weaken (D.source q) h
  atom_domain := by
    intro z hz
    have hz' : z ∈ T.sourceRegion H sign j a :=
      sourceRegion_refines h (T.ownerRegion_weaken_subset h) le_rfl (fun _ hu => hu) hz
    exact PacketAtom.mem_domain_weaken E h a (D.atom_domain hz')
      (T.cut_lt_of_mem_weaken_domain h hz.1.1.1)
  exact_sum := by
    intro z hz
    have hz' : z ∈ T.sourceRegion H sign j a :=
      sourceRegion_refines h (T.ownerRegion_weaken_subset h) le_rfl (fun _ hu => hu) hz
    have hcut := T.cut_lt_of_mem_weaken_domain h hz.1.1.1
    rw [Finset.sum_congr rfl (fun q _ => PacketSource.weaken_value_of_lt (D.source q) h hcut)]
    have hjet : (a.evaluation (E.weaken h)).jet = (a.evaluation E).jet := by
      cases a <;> rfl
    cases direction <;>
      simpa [liftedDefect, hjet] using D.exact_sum z hz'
  root_count := D.root_count

private theorem enteringExceptional_nonnegative_onPath (P : FreePath F) (j : Fin m) :
    0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · unfold FreePath.exceptional
    split
    · norm_num
    · rename_i x hx
      exact Real.log_nonneg (by linarith [P.uncapped_positive _ x hx])
  · exact le_rfl

def SafeColumn.weakenCollar {T : PacketTest F n b O} {E : PacketEvaluation C T}
    {H : RateThreshold m} {K u : ℝ} (S : SafeColumn E H K u) (h : R.Refines O)
    (hderiv : R.derivatives ⊆ O.derivatives)
    (hcollar : R.collarWindowConstant ≤ O.collarWindowConstant) :
    SafeColumn (E.weaken h) H K u where
  growth := fun sign j α word hw z hz hzu hwin hdem =>
    S.growth sign j α word (hderiv hw) z ⟨T.weaken_domain_subset h hz.1, hz.2⟩ hzu
      ⟨(sub_le_sub_left (refines_backstep h) _).trans hwin.1, hwin.2⟩
      (mainDemandAt_refines h (T.ownerRegion_weaken_subset h) hdem)
  entering := fun sign j hj α henter word hw z hcollar' hz hwin hdem hwindow =>
    S.entering sign j hj α henter word (hderiv hw) z
      (T.weaken_collar_subset h hcollar') (T.weaken_domain_subset h hz)
      ⟨(sub_le_sub_left (refines_backstep h) _).trans hwin.1, hwin.2⟩
      (mainDemandAt_refines h (T.ownerRegion_weaken_subset h) hdem)
      (hwindow.trans (mul_le_mul_of_nonneg_right hcollar
        (Real.log_nonneg (show 1 ≤ 2 + T.path.enteringExceptional j by
          linarith [enteringExceptional_nonnegative_onPath T.path j]))))
  background_growth := fun sign j α l hα word hw z hz hzu hwin hdem =>
    S.background_growth sign j α l (RequestedBackgroundLabel.mono h hα) word (hderiv hw) z ⟨T.weaken_domain_subset h hz.1, hz.2⟩ hzu
      ⟨(sub_le_sub_left (refines_backstep h) _).trans hwin.1, hwin.2⟩
      (backgroundDemandAt_refines h (T.ownerRegion_weaken_subset h) hdem)
  background_entering := fun sign j hj α l hα henter word hw z hcollar' hz hwin hdem hwindow =>
    S.background_entering sign j hj α l (RequestedBackgroundLabel.mono h hα) henter word
      (hderiv hw) z
      (T.weaken_collar_subset h hcollar') (T.weaken_domain_subset h hz)
      ⟨(sub_le_sub_left (refines_backstep h) _).trans hwin.1, hwin.2⟩
      (backgroundDemandAt_refines h (T.ownerRegion_weaken_subset h) hdem)
      (hwindow.trans (mul_le_mul_of_nonneg_right hcollar
        (Real.log_nonneg (show 1 ≤ 2 + T.path.enteringExceptional j by
          linarith [enteringExceptional_nonnegative_onPath T.path j]))))

def SafeColumn.weaken {T : PacketTest F n b O} {E : PacketEvaluation C T}
    {H : RateThreshold m} {K u : ℝ} (S : SafeColumn E H K u) (h : R.Refines O)
    (hderiv : R.derivatives ⊆ O.derivatives)
    (hcollar : R.collarWindowConstant = O.collarWindowConstant) :
    SafeColumn (E.weaken h) H K u :=
  SafeColumn.weakenCollar S h hderiv hcollar.le

def UniformTransition.weaken {ι : Type} {A : ControlledPacketTests F b O ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {t : TransitionRequest m}
    {H : RateThreshold m} {K : ℝ} (U : UniformTransition A E t H K)
    (h : R.Refines O) (htaylor : R.taylorOrder = O.taylorOrder)
    (hderiv : R.derivatives ⊆ O.derivatives) :
    UniformTransition (A.weaken h htaylor) (fun i => (E i).weaken h) t H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation := fun i => (U.evaluation i).weaken h
    (fun _ hz => ⟨(A.test i).weaken_fringe_subset h hz.1,
      (sub_le_sub_left (refines_backstep h) _).trans hz.2.1, hz.2.2⟩)
    (fun _ hz => (A.test i).cut_lt_of_mem_weaken_domain h hz.1.1)
  estimate := fun i word hw z hz =>
    U.estimate i word (hderiv hw) z
      ⟨(A.test i).weaken_fringe_subset h hz.1,
        (sub_le_sub_left (refines_backstep h) _).trans hz.2.1, hz.2.2⟩

/-- A source object of the smaller request is a source object of the larger one. -/
theorem RequestedSourceObject.mono {a : PacketAtom C}
    (h : R.Refines O) {sign : Bool} {j : Fin m}
    (ha : RequestedSourceObject R sign j a) : RequestedSourceObject O sign j a :=
  requestedSourceObject_refines h ha

/-- Uniform bounds survive when only labels, uses and transitions are forgotten
and the safe interval widens while the collar window shrinks. -/
def UniformPacketBounds.weakenWider {ι : Type} {A : ControlledPacketTests F b O ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (B : UniformPacketBounds A E)
    (h : R.Refines O) (htaylor : R.taylorOrder = O.taylorOrder)
    (hsafe : O.safeIntervalLength ≤ R.safeIntervalLength)
    (hcollar : R.collarWindowConstant ≤ O.collarWindowConstant) :
    UniformPacketBounds (A.weaken h htaylor) (fun i => (E i).weaken h) where
  constant := B.constant
  constant_positive := B.constant_positive
  threshold := B.threshold
  threshold_expressions := B.threshold_expressions
  coverage := fun i z hwin =>
    coverAt_refines h ((A.test i).ownerRegion_weaken_subset h) (B.coverage i z (inWindow_refines h le_rfl rfl hwin))
  comparisons_diverge := B.comparisons_diverge
  raw_growth := fun i sign j α word hword z hz =>
    B.raw_growth i sign j α word (h.2.2.1 hword) z
      ⟨⟨(A.test i).ownerRegion_weaken_subset h sign j .band hz.1.1, inWindow_refines h le_rfl rfl hz.1.2⟩,
        mainDemandAt_refines h ((A.test i).ownerRegion_weaken_subset h) hz.2⟩
  side_growth := fun i sign j α word hword z hz hdem =>
    B.side_growth i sign j α word (h.2.2.1 hword) z ⟨(A.test i).weaken_fringe_subset h hz.1, inWindow_refines h le_rfl rfl hz.2⟩
      (mainDemandAt_refines h ((A.test i).ownerRegion_weaken_subset h) hdem)
  background_raw_growth := fun i sign j α l hlabel word hword z hz hwin hdem =>
    B.background_raw_growth i sign j α l (RequestedBackgroundLabel.mono h hlabel) word
      (h.2.2.1 hword) z ((A.test i).ownerRegion_weaken_subset h sign j .band hz)
      (inWindow_refines h le_rfl rfl hwin)
      (backgroundDemandAt_refines h ((A.test i).ownerRegion_weaken_subset h) hdem)
  background_raw_side := fun i sign j α l hlabel word hword z hz hwin hdem =>
    B.background_raw_side i sign j α l (RequestedBackgroundLabel.mono h hlabel) word
      (h.2.2.1 hword) z ((A.test i).ownerRegion_weaken_subset h sign j .fringe hz)
      (inWindow_refines h le_rfl rfl hwin)
      (backgroundDemandAt_refines h ((A.test i).ownerRegion_weaken_subset h) hdem)
  background_jets := by
    obtain ⟨K, hK⟩ := B.background_jets
    exact ⟨K, fun i sign j l word hword z hz hready =>
      hK i sign j l word (h.2.2.1 hword) z ((A.test i).ownerRegion_weaken_subset h sign j .band hz) hready⟩
  safe_columns := by
    intro i a ha hready
    have on : Set.Icc a (a + O.safeIntervalLength) ⊆ Set.Icc a (a + R.safeIntervalLength) :=
      Set.Icc_subset_Icc le_rfl (add_le_add le_rfl hsafe)
    have haO : (A.test i).geometry.commonStart < a :=
      lt_of_le_of_lt ((A.test i).commonStart_le_weakenCut h) ha
    obtain ⟨u, hu, column⟩ := B.safe_columns i a haO (fun u hu => hready u (on hu))
    exact ⟨u, on hu, SafeColumn.weakenCollar column h (h.2.2.1) hcollar⟩
  transition := fun t ht =>
    UniformTransition.weaken (B.transition t (h.2.2.2.2.2.2.1 t ht)) h htaylor (h.2.2.1)
  joinPrecision := B.joinPrecision
  joinPrecision_positive := B.joinPrecision_positive
  fringePrecision := B.fringePrecision
  fringePrecision_positive := B.fringePrecision_positive
  background_join := fun i sign j hj l z hz hready =>
    B.background_join i sign j hj l z ((A.test i).ownerRegion_weaken_subset h sign j .collar hz) hready
  background_fringe := fun i sign j hj l z hz hready =>
    B.background_fringe i sign j hj l z ((A.test i).ownerRegion_weaken_subset h sign j .fringe hz) hready
  sourceCount := B.sourceCount
  sourcePrecision := B.sourcePrecision
  sourcePrecision_positive := B.sourcePrecision_positive
  sources := fun i sign j a ha word hword direction =>
    SourceDecomposition.weaken (B.sources i sign j a (RequestedSourceObject.mono h ha) word
      (h.2.2.1 hword) direction) h
  source_count := fun i sign j a ha word hword direction =>
    B.source_count i sign j a (RequestedSourceObject.mono h ha) word (h.2.2.1 hword) direction
  source_precision := fun i sign j a ha word hword direction q =>
    B.source_precision i sign j a (RequestedSourceObject.mono h ha) word (h.2.2.1 hword) direction q
  source_prefactor := fun i sign j a ha word hword direction q =>
    B.source_prefactor i sign j a (RequestedSourceObject.mono h ha) word (h.2.2.1 hword) direction q
  source_cost_lower := fun i sign j a ha word hword direction q =>
    B.source_cost_lower i sign j a (RequestedSourceObject.mono h ha) word (h.2.2.1 hword) direction q

def UniformPacketBounds.weaken {ι : Type} {A : ControlledPacketTests F b O ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (B : UniformPacketBounds A E)
    (h : R.Refines O) (htaylor : R.taylorOrder = O.taylorOrder)
    (hsafe : R.safeIntervalLength = O.safeIntervalLength)
    (hcollar : R.collarWindowConstant = O.collarWindowConstant) :
    UniformPacketBounds (A.weaken h htaylor) (fun i => (E i).weaken h) :=
  UniformPacketBounds.weakenWider B h htaylor hsafe.ge hcollar.le

end Hilbert16.InversePackets
