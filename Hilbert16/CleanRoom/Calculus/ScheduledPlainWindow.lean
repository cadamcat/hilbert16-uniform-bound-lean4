import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PlainWindowBandReads
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticAdmittedWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEarlierWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralPlainReads
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralReference
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralTrialCover
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindowAtMarks
import Hilbert16.CleanRoom.Calculus.ScheduledPlainGaps
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawGrowthReaders
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The zero-prefix window on the literal reference

The reference retains the marks and the logarithms of each trial
point. The derivative words enter only in the order of the plain
band estimates and the resulting numerical bounds.
Source: `03-separation.tex:91–147`, `04-calculus.tex:46–77,494–537,540–605,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Metric Hilbert16.Blueprint JointGrowth
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation ordinaryLimitTuple)

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  {room : Set (ComplexSpace n)} {R O : PacketRequest m n k b} {jets : ℕ} {cap : Fin m → ℝ}
  {side step lead span reserve power : ℝ} {reserve0 : 0 ≤ reserve} {ι : Type}

set_option maxHeartbeats 3200000 in
theorem literalZeroWindow (H : RegularOperation A B) (wide : V.power < power)
    (plain : PlainWindowBandReadsIn V.chart V.mark V.order power A.core R side step cap jets room lead)
    {seq : FlagSequence F} (sat : Saturated seq) (reads : ∀ e, ReadsAtMarks V.carrier V.mark (A.core e))
    (span0 : 0 < span) (step0 : 0 ≤ step) (early : lead < span) (enough : span + step + 1 < reserve)
    (r : ℕ) (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r → w ∈ R.derivatives)
    (openRoom : IsOpen room)
    (fit : closure O.ordinary.larger ⊆ room ∩ {z | (fun j => (z j).re) ∈ V.chart.ordinaryDomain})
    (admitted : O.ordinary.larger ⊆ closedBall (Blueprint.complexify b) (admissionRadius H))
    (order : V.order + 2 ≤ O.taylorOrder) (sideFit : side ≤ O.minimumSideWeight)
    (joinFit : ∀ j, O.maximumJoinEpsilon j ≤ cap j)
    (jetFit : jets ≤ O.jetOrder) (taylorFit : jets ≤ O.taylorOrder) (shorter : O.backstep + reserve < R.backstep)
    (fam : ControlledPacketTests F b O ι) (angular : fam.InAngularRooms) (carried : V.carrier.Carries fam)
    (P : AnalyticLiteralReference fam reserve reserve0)
    (E₀ : ∀ i, PacketEvaluation C (fam.test i)) (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i))
    (aligned : ∀ i e, (Em i e).lift = (E₀ i).lift) :
    ∃ (far : RateThreshold m) (window : ZeroPrefixWindow H fam Em far r),
      (∀ d ∈ far.comparisons, ∃ t ∈ fam.threshold.comparisons, d.1 = t.1) ∧
        window.center = ordinaryLimitTuple B (Blueprint.complexify b) ∧ window.radius = admissionBall H := by
  have openTrial : IsOpen (room ∩ {z | (fun j => (z j).re) ∈ V.chart.ordinaryDomain}) := openRoom.inter
    (V.chart.ordinaryDomain_open.preimage (continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j)))
  obtain ⟨trial, covers, trialIn⟩ := exists_literalTrialRoom_of_compact O.ordinary openTrial fit
  have fitsOrder : V.order ≤ O.taylorOrder - 2 := by omega
  have taylorOrder : O.taylorOrder - 2 + 2 = O.taylorOrder := Nat.sub_add_cancel (by omega)
  obtain ⟨control⟩ := carried.taylor
  have control' : OrdinaryTaylorControl fam (O.taylorOrder - 2 + 2) := by rwa [taylorOrder]
  obtain ⟨base, κ, member, X, baseCommon, box, cover, start, slow, ordinary, ray, input⟩ :=
    literalTrialCover_inRoom (D := V.chart) (order := V.order) (near := univ) (room := room)
      trial (by rw [univ_inter]; exact trialIn) sat V.level_nonneg V.region
      reserve0 span0 step0 enough _ fitsOrder fam (fun x hx => covers (subset_closure hx))
      carried.references control' P
  have accuracy0 : 0 < min (admissionBall H / 8) 1 / 2 :=
    div_pos (lt_min (div_pos (admission_spec H).1 (by norm_num)) zero_lt_one) two_pos
  obtain ⟨M, gate, _, gateCommon, bands⟩ :=
    plainReads_atAccuracy_of_literalWindowTrials fam P member V.mark plain accuracy0
      (LeftSlack.blockShape_of_saturated sat) sideFit joinFit jetFit taylorFit shorter wide carried.side_power X box
      span0.le step0 le_rfl early enough start slow ordinary ray input
  let far : RateThreshold m := ⟨base.comparisons ++ gate.comparisons⟩
  have common : CommonFar fam far := baseCommon.append (show CommonFar fam gate from gateCommon)
  refine zeroPrefixWindow_of_plainMarkReads (M := M) H V fam angular carried E₀ Em aligned reads admitted r words
    far common ?_
  intro i e sign j z window upward inBand
  obtain ⟨baseReady, gateReady⟩ := (RateThreshold.ready_append base gate).mp window.2
  obtain ⟨a, rfl, rfl, signEq, bandEq⟩ := cover i sign j z ⟨window.1, baseReady⟩ upward inBand
  let atBand (sgn : Bool) (band : Fin m) : Prop :=
    ∃ rep : RepresentativeAt ((A.core e).raw sgn ⟨band.castSucc, 0⟩)
        (V.mark (fam.test (member a)).path.freeLog sgn band) ((fam.test (member a)).input (X.point a)),
      BandRead (A.core e) R M 0 (min (admissionBall H / 8) 1 / 2)
        (fun l => (fam.test (member a)).path.referenceLog (F.freeNode l) (X.point a).re) rep
  exact (congrArg₂ atBand signEq bandEq).mp (bands a window.1 gateReady e)

#print axioms literalZeroWindow

end Hilbert16.CleanRoom.PositiveAnalytic
