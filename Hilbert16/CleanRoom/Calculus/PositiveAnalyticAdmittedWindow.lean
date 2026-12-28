import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PlainWindowBandReads
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticAdmittedLiteralCleanup
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticAdmittedPlainReads
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEarlierWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralPlainReads
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralReference
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralTrialCover
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindowAtMarks
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The admitted zero-prefix window and its canonical cleaned transitions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Metric Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.InversePackets.DatumEstimates
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation ordinaryLimitTuple)

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ e, ZeroCoefficientData (A.core e)}

/-- The admitted native replies supply the zero-prefix estimates and
canonical cleaned transitions on the same literal reference. -/
abbrev LiteralAdmittedWindowAndCleanupIn (H : RegularOperation A B) (V : ServedChart C)
    (room : Fin s → Set (ComplexSpace n)) (U : Set (ComplexSpace n)) : Prop :=
    ∀ {R : PacketRequest m n k b}
      (datum : ∀ e, PacketData (A.core e)) (continuation : ∀ e, RoomComplexPathSupply (A.core e) (datum e))
      (probe prepared : Fin s → PacketRequest m n k b)
      {power : ℝ} (_ : V.power < power) {join : Fin m → ℝ}
      (near : Fin s → Set (ComplexSpace n)) (jets : Fin s → ℕ) (side back lead : Fin s → ℝ)
      (_ : ∀ e, IsOpen (near e)) (_ : ∀ e, Blueprint.complexify b ∈ near e)
      (_ : ∀ e, room e ⊆ ((datum e).plan (prepared e)).working.ordinary.larger ∩ near e)
      (_ : ∀ e, (A.core e).background = V.chart.background)
      (_ : ∀ e, (A.core e).logarithm = V.chart.logarithm)
      (_ : ∀ e, (probe e).Refines ((datum e).plan (prepared e)).working)
      (_ : ∀ e, R.backstep ≤ (probe e).backstep) (_ : ∀ e, R.derivatives ⊆ (probe e).derivatives)
      (_ : ∀ e j, 4 * join j ≤ ((datum e).plan (prepared e)).working.maximumJoinEpsilon j)
      (_ : ∀ e, FullForwardData (datum e))
      (_ : ∀ e {κ : Type} {fam : ControlledPacketTests F b
        (((datum e).plan (prepared e)).working.familyAdmission ((datum e).familyReserve (prepared e))
          ((datum e).familyReserve_nonnegative (prepared e))) κ},
        ChartCarries V.chart power fam → (datum e).carrier.Carries fam)
      (_ : ∀ e, RepliesAfterUsing .bounded (datum e) (continuation e) V.mark (prepared e) (probe e)
        (sourceCleanupCut (A.core e) (probe e)) (lead e))
      (_ : ∀ e, 0 ≤ back e)
      (_ : ∀ e, WindowServesStartsAt V.chart V.mark V.order power (near e) (jets e)
        (((datum e).plan (prepared e)).working.familyAdmission ((datum e).familyReserve (prepared e))
          ((datum e).familyReserve_nonnegative (prepared e))) (side e) (back e))
      (_ : ∀ e, ReadsAtMarks V.carrier V.mark (A.core e))
      {span step reserve : ℝ} (reserve0 : 0 ≤ reserve) (_ : 0 < span) (_ : 0 ≤ step)
      (_ : (∑ e, |back e|) ≤ step) (_ : (∑ e, |back e|) < span)
      (_ : (∑ e, (|lead e| + (datum e).familyReserve (prepared e))) < span) (_ : span + step + 1 < reserve)
      (r : ℕ) (_ : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r → w ∈ R.derivatives),
    ∀ {O : PacketRequest m n k b},
      V.order + 2 ≤ O.taylorOrder → (∑ e, |side e|) ≤ O.minimumSideWeight →
      (∀ j, O.maximumJoinEpsilon j ≤ join j) →
      (∑ e, jets e) ≤ O.jetOrder → (∑ e, jets e) ≤ O.taylorOrder →
      O.backstep + reserve < R.backstep → O.derivatives ⊆ R.derivatives →
    ∀ {ι : Type} (fam : ControlledPacketTests F b O ι), O.ordinary.larger ⊆ U →
      fam.InAngularRooms → V.carrier.Carries fam →
      ∀ (_ : AnalyticLiteralReference fam reserve reserve0),
        ∀ (E₀ : ∀ i, PacketEvaluation C (fam.test i)) (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i))
          (bounds : ∀ e, DifferentiatedPacketBounds fam (fun i => Em i e)),
          (∀ i e, (Em i e).lift = (E₀ i).lift) →
          (∃ (far : RateThreshold m) (window : ZeroPrefixWindow H fam Em far r),
            (∀ d ∈ far.comparisons, ∃ t ∈ fam.threshold.comparisons, d.1 = t.1) ∧
              window.center = ordinaryLimitTuple B (Blueprint.complexify b) ∧ window.radius = admissionBall H) ∧
          (∀ e (t : TransitionRequest m) (ht : t ∈ O.transitions), t.band.val + 1 < m → t.prefixValues = 0 →
            t ∈ (probe e).transitions →
            ((bounds e).transition t ht).truncation.terms =
              (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms →
            ∃ (M : ℝ) (far : RateThreshold m), 0 ≤ M ∧
              (∀ d ∈ far.comparisons, ∃ u ∈ fam.threshold.comparisons, d.1 = u.1) ∧
              Cleanup.CleanedTransition fam (fun i => Em i e) t ((bounds e).transition t ht).truncation.terms M far)

/-- Read the zero-prefix window and the canonical cleaned transitions in a
supplied ordinary trial room. Its smaller box contains the real reference values,
and the operation admits the ordinary set used by the tests.
Source: `04-calculus.tex:40–77,95–109,494–537,540–605,795–855`. -/
theorem literalAdmittedWindowAndCleanup_inRoom (H : RegularOperation A B) (V : ServedChart C)
    (room : Fin s → Set (ComplexSpace n)) (trial : OrdinaryRoom n b)
    (fitRoom : closure trial.larger ⊆
      (⋂ e, room e) ∩ {z | (fun j => (z j).re) ∈ V.chart.ordinaryDomain})
    {U : Set (ComplexSpace n)}
    (realFit : ∀ x : Space n, Blueprint.complexify x ∈ U → Blueprint.complexify x ∈ trial.smaller)
    (admitted : U ⊆ closedBall (Blueprint.complexify b) (admissionRadius H))
    {S : FlagSequence F} (sat : Saturated S) : LiteralAdmittedWindowAndCleanupIn H V room U := by
  intro R datum continuation probe prepared power powerFit join near jets side back lead opened contains roomFit
    background logarithm into time words angles full onChart reply back0 service reads span step reserve
    reserve0 span0 step0 backStep backEarly leadEarly enough r wordCover
  let working (e : Fin s) := ((datum e).plan (prepared e)).working
  have shape := LeftSlack.blockShape_of_saturated sat
  obtain ⟨_, _, plain⟩ :=
    plainWindowBandReadsIn_of_admittedNativeProbes (R := R) datum continuation probe prepared near jets side back lead
      opened contains background logarithm into time words angles full onChart
      (fun e => sourceCleanupCut (A.core e) (probe e)) reply shape back0 service
  intro O orders sideFit joinFit jetFit taylorFit shorter originalWords ι fam fit angular carried P E₀ Em bounds aligned
  have fitsOrder : V.order ≤ O.taylorOrder - 2 := by omega
  have taylorOrder : O.taylorOrder - 2 + 2 = O.taylorOrder := Nat.sub_add_cancel (by omega)
  obtain ⟨control⟩ := carried.taylor
  have control' : OrdinaryTaylorControl fam (O.taylorOrder - 2 + 2) := by rwa [taylorOrder]
  obtain ⟨base, κ, member, X, baseCommon, box, cover, start, slow, ordinary, ray, input⟩ :=
    literalTrialCover_inRoom (D := V.chart) (order := V.order) (near := univ) (room := ⋂ e, room e)
      trial (by simpa only [univ_inter] using fitRoom) sat V.level_nonneg V.region
      reserve0 span0 step0 enough _ fitsOrder fam (fun x hx => realFit x (fit hx))
      carried.references control' P
  have sumLe (f : Fin s → ℝ) (e : Fin s) : f e ≤ ∑ a, |f a| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun a _ => abs_nonneg (f a)) (Finset.mem_univ e))
  have leadFits (e : Fin s) : max (lead e) 0 + (datum e).familyReserve (prepared e) < span :=
    (admittedProbeLead_le_total lead (fun a => (datum a).familyReserve (prepared a))
      (fun a => (datum a).familyReserve_nonnegative (prepared a)) e).trans_lt leadEarly
  have jetLe (e : Fin s) : jets e ≤ ∑ a, jets a :=
    Finset.single_le_sum (fun a _ => Nat.zero_le (jets a)) (Finset.mem_univ e)
  have boxFits (e : Fin s) : X.box ⊆ (working e).ordinary.larger ∩ near e :=
    box.trans ((iInter_subset room e).trans (roomFit e))
  have plainBox : X.box ⊆ ⋂ e, (working e).ordinary.larger ∩ near e := subset_iInter boxFits
  choose markGate markCommon markRead using fun e =>
    reads e fam angular carried (fun i => (E₀ i).flagAtoms.toPacketFlagEvaluation)
  refine ⟨?_, ?_⟩
  · have accuracy0 : 0 < min (admissionBall H / 8) 1 / 2 :=
      div_pos (lt_min (div_pos (admission_spec H).1 (by norm_num)) zero_lt_one) two_pos
    obtain ⟨M, gate, _, gateCommon, bands⟩ :=
      plainReads_atAccuracy_of_literalWindowTrials fam P member V.mark plain accuracy0
        shape sideFit joinFit jetFit taylorFit shorter powerFit carried.side_power X plainBox
        span0.le step0 backStep leadEarly enough start slow ordinary ray input
    let far : RateThreshold m := ⟨base.comparisons ++ gate.comparisons⟩
    have common : CommonFar fam far := baseCommon.append (show CommonFar fam gate from gateCommon)
    refine zeroPrefixWindow_of_plainMarkReads (M := M) H V fam angular carried E₀ Em aligned reads
      (fit.trans admitted) r wordCover far common ?_
    intro i e sign j z window upward inBand
    obtain ⟨baseReady, gateReady⟩ := (RateThreshold.ready_append base gate).mp window.2
    obtain ⟨a, rfl, rfl, signEq, bandEq⟩ := cover i sign j z ⟨window.1, baseReady⟩ upward inBand
    let atBand (sgn : Bool) (band : Fin m) : Prop :=
      ∃ rep : RepresentativeAt ((A.core e).raw sgn ⟨band.castSucc, 0⟩)
          (V.mark (fam.test (member a)).path.freeLog sgn band) ((fam.test (member a)).input (X.point a)),
        BandRead (A.core e) R M 0 (min (admissionBall H / 8) 1 / 2)
          (fun l => (fam.test (member a)).path.referenceLog (F.freeNode l) (X.point a).re) rep
    exact (congrArg₂ atBand signEq bandEq).mp (bands a window.1 gateReady e)
  · intro e t ht next zero asked terms
    have strict := shorter.trans_le ((time e).trans (refines_iff.mp (into e)).1.backstep)
    have probeFit (j : Fin m) : 4 * O.maximumJoinEpsilon j ≤ (working e).maximumJoinEpsilon j :=
      (mul_le_mul_of_nonneg_left (joinFit j) (by norm_num)).trans (angles e j)
    refine cleanedTransition_of_admittedLiteralWindowTrials fam (bounds e) ht next
      (full e) (background e) (logarithm e) (onChart e)
      P member X base baseCommon cover input span0.le step0
      ((sumLe back e).trans backStep) ((sumLe back e).trans_lt backEarly) (leadFits e)
      enough strict start slow ordinary ray shape (service e) ((sumLe side e).trans sideFit) probeFit
      ((jetLe e).trans jetFit) ((jetLe e).trans taylorFit) powerFit carried.side_power
      ((boxFits e).trans inter_subset_right) ((boxFits e).trans inter_subset_left)
      asked zero terms.symm (originalWords.trans (words e)) (reply e) (markGate e) (markCommon e) ?_
    intro i sign j z inRoom ready
    rw [aligned i e]
    exact markRead e i sign j z inRoom ready

/-- Read the zero-prefix window and the canonical cleaned transitions in the
caller's ordinary box, compactly contained in the common argument domain.
Source: `04-calculus.tex:46–77,494–537,540–605,795–855`. -/
theorem literalAdmittedWindowAndCleanup_of_compactRoom (H : RegularOperation A B) (V : ServedChart C)
    (room : Fin s → Set (ComplexSpace n)) (caller : OrdinaryRoom n b) (openRoom : ∀ e, IsOpen (room e))
    (callerFit : closure caller.larger ⊆
      (⋂ e, room e) ∩ {z | (fun j => (z j).re) ∈ V.chart.ordinaryDomain})
    (admitted : caller.larger ⊆ closedBall (Blueprint.complexify b) (admissionRadius H))
    {S : FlagSequence F} (sat : Saturated S) : LiteralAdmittedWindowAndCleanupIn H V room caller.larger := by
  intro R
  have openTrial : IsOpen ((⋂ e, room e) ∩ {z | (fun j => (z j).re) ∈ V.chart.ordinaryDomain}) :=
    (isOpen_iInter_of_finite openRoom).inter
      (V.chart.ordinaryDomain_open.preimage (continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j)))
  obtain ⟨trial, covers, trialIn⟩ := exists_literalTrialRoom_of_compact caller openTrial callerFit
  exact literalAdmittedWindowAndCleanup_inRoom H V room trial trialIn (U := caller.larger)
    (fun _ hx => covers (subset_closure hx)) admitted sat (R := R)

#print axioms literalAdmittedWindowAndCleanup_inRoom
#print axioms literalAdmittedWindowAndCleanup_of_compactRoom

end Hilbert16.CleanRoom.PositiveAnalytic
