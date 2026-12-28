import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ArgumentAdmission
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.DiscardedFreeJets
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticAdmission
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEarlierWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLossEvent
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningFamily
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The analytic window from pointwise angular reads

At a band point the zero prefix has the estimates of its representative. On an owning fringe the
seam bounds the difference to the next zero prefix. The terminal zero prefix instead has the jets
of its ordinary coefficient. Together these estimates admit the analytic operation on its window.
Source: `04-calculus.tex:197–205,540–605,623–640`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Metric Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open Hilbert16.CleanRoom.JointGrowth
open scoped BigOperators Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  {O R : PacketRequest m n k b} {T : PacketTest F n b O} {K : PacketCore Tag F n b}

/-- At clear points past its lead the angular law gives both a band read and an owning seam to any fixed accuracy.
Only the rate and gap bounds and the scale floor enter the additional threshold for the seam. -/
theorem angularBandReads_smallSeams {Tag' : Type} {chart : PacketCore Tag' F n b} {power : ℝ}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag} {W : PacketRequest m n k b}
    (law : AngularBandReadsAt K chart power mark R W) (hard : FamilyControls m)
    {ι : Type} (aux : ControlledPacketTests F b W ι) (seed : ∀ i, PacketFlagEvaluation K (aux.test i))
    (controls : aux.WithinControls hard) (taylor : Nonempty (OrdinaryTaylorControl aux W.taylorOrder))
    (carried : ChartCarries chart power aux) (lifts : ∀ i, (seed i).lift = mark (aux.test i).path.freeLog)
    {ε : ℝ} (accuracy : 0 < ε) :
    ∃ (M lead : ℝ) (H : RateThreshold m), 0 < M ∧ 0 ≤ lead ∧
      (∀ e ∈ H.comparisons, ∃ d ∈ aux.threshold.comparisons, e.1 = d.1) ∧
      ∀ i sign j z, ClearPoint (aux.test i) sign j z →
        (aux.test i).workingAnchor - W.backstep + lead < z.re → H.Ready (aux.test i).path z.re →
        ∃ r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) ((seed i).lift sign j) ((aux.test i).input z),
          BandRead K R M 0 ε (fun q => (aux.test i).path.referenceLog (F.freeNode q) z.re) r ∧
          (((aux.test i).geometry.room sign j).good z.re < signedHeight sign z →
            BandSeam K R ε (seed i).lift r) := by
  obtain ⟨M, p, lead, hM, hp, hn, bands⟩ := law hard
  obtain ⟨far, common, read⟩ := bands aux seed controls taylor carried lifts 0 ε accuracy
  obtain ⟨floor, named, scale⟩ := exists_scale_threshold aux (Real.log (M / ε) / p)
  refine ⟨M, lead 0 ε, ⟨(aux.threshold.comparisons ++ far.comparisons) ++ floor.comparisons⟩,
    hM, hn 0 ε, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with before | hf
    · rcases List.mem_append.mp before with old | new
      · exact ⟨e, old, rfl⟩
      · exact common.expressions e new
    · exact named e hf
  · intro i sign j z clear past h
    obtain ⟨before, floorReady⟩ := (RateThreshold.ready_append
      ⟨aux.threshold.comparisons ++ far.comparisons⟩ floor).mp h
    obtain ⟨baseReady, farReady⟩ := (RateThreshold.ready_append aux.threshold far).mp before
    obtain ⟨r, band, seam⟩ := read i sign j z clear past
      ⟨clear.past.le, RateThreshold.Ready.rateReady baseReady, farReady⟩
    refine ⟨r, band, fun high => ?_⟩
    set x := (((aux.test i).geometry.determination sign j).scale j z).re
    have lower : Real.log (M / ε) ≤ p * x := by
      rw [mul_comm]
      exact (div_le_iff₀ hp).mp (scale i sign j z clear.usable.1 floorReady)
    have ratio : M / ε ≤ Real.exp (p * x) := by
      rw [← Real.exp_log (div_pos hM accuracy)]
      exact Real.exp_le_exp.mpr lower
    have small : M * Real.exp (-p * x) ≤ ε := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      simpa only [mul_comm ε] using (div_le_iff₀ accuracy).mp ratio
    refine ⟨fun next => ?_, fun last w mem => ((seam high).last last w mem).trans small⟩
    obtain ⟨nextRep, diff⟩ := (seam high).next next
    exact ⟨nextRep, fun w mem => (diff w mem).trans small⟩

/-- The terminal zero-prefix jet is the jet of the zero coefficient projected to the ordinary inputs. -/
theorem terminalZeroPrefix_jet_eq (E : PacketEvaluation K T) (sign : Bool) {z : ℂ}
    (inside : z ∈ E.domain sign ⟨Fin.last m, 0⟩)
    (ordinary : T.ordinary.value z ∈ (K.coefficient sign 0).domain)
    (word : List (ComplexDerivativeSlot (n + k))) :
    (E.raw sign ⟨Fin.last m, 0⟩).jet word z = complexIndependentJet word
      ((K.coefficient sign 0).value ∘ ordinaryProjection n k) (T.input z) := by
  obtain ⟨r, jets⟩ := (E.raw sign ⟨Fin.last m, 0⟩).representative_at inside rfl rfl
  rw [jets word]
  have hit : T.input z ∈ (ordinaryProjection n k) ⁻¹' (K.coefficient sign 0).domain := by
    change ordinaryProjection n k (T.input z) ∈ (K.coefficient sign 0).domain
    rwa [ordinaryProjection_input]
  have germ : (K.raw sign ⟨Fin.last m, 0⟩).value r.representative =ᶠ[𝓝 (T.input z)]
      (K.coefficient sign 0).value ∘ ordinaryProjection n k := by
    have openOrd := (K.coefficient sign 0).domain_open.preimage (ordinaryProjection n k).continuous
    filter_upwards [((K.raw sign ⟨Fin.last m, 0⟩).domain_open r.representative).mem_nhds r.contains,
      openOrd.mem_nhds hit] with x hx ho
    exact K.terminal_identity sign 0 r.representative x hx ho
  exact (complexIndependentJet_eventuallyEq germ word).eq_of_nhds

private theorem control_of_bandRead (E : PacketEvaluation K T) {r : ℕ} {M ε : ℝ} (accuracy : 0 ≤ ε)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r → w ∈ R.derivatives)
    {sign : Bool} {j l : Fin m} (levels : j ≤ l) {z : ℂ} {tag : Tag} {logs : Fin k → ℝ}
    (rep : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) tag (T.input z))
    (read : BandRead K R M 0 ε logs rep) (inside : z ∈ E.domain sign ⟨l.castSucc, 0⟩)
    (near : ∀ w ∈ R.derivatives, ‖(E.raw sign ⟨l.castSucc, 0⟩).jet w z -
        complexIndependentJet w ((K.raw sign ⟨j.castSucc, 0⟩).value rep.representative) (T.input z)‖ ≤ ε) :
    ‖(E.raw sign ⟨l.castSucc, 0⟩).jet [] z - (K.coefficient true 0).value (T.ordinary.value z)‖ ≤ ε + ε ∧
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r →
        ‖(E.raw sign ⟨l.castSucc, 0⟩).jet w z‖ ≤ max M ε + ε := by
  have nilMem : ([] : List (ComplexDerivativeSlot (n + k))) ∈ R.derivatives := words [] (Nat.zero_le _)
  have close := read.close [] nilMem (by simp [OrdinaryDerivativeWord])
  have coef : ordinaryCoefficientExtension (K.coefficient true 0).value (T.input z) =
      (K.coefficient true 0).value (T.ordinary.value z) := by
    rw [ordinaryCoefficientExtension, input_castAdd]
  refine ⟨?_, fun w hw => ?_⟩
  · have h := add_le_add (near [] nilMem) close
    simp only [complexIndependentJet, coef] at h
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans h
  · have mem := words w hw
    have transfer (h : ‖complexIndependentJet w
        ((K.raw sign ⟨j.castSucc, 0⟩).value rep.representative) (T.input z)‖ ≤ max M ε) :
        ‖(E.raw sign ⟨l.castSucc, 0⟩).jet w z‖ ≤ max M ε + ε := by
      have triangle := norm_sub_norm_le ((E.raw sign ⟨l.castSucc, 0⟩).jet w z)
        (complexIndependentJet w ((K.raw sign ⟨j.castSucc, 0⟩).value rep.representative) (T.input z))
      linarith [near w mem]
    rcases ordinary_or_earliestFree (F := F) w with ord | ⟨q, first⟩
    · exact transfer ((read.ordinary w mem ord).trans (le_max_left _ _))
    · rcases lt_or_ge (F.freeNode q) l with earlier | later
      · obtain ⟨im, contains⟩ := first.1
        rw [evaluation_jet_discarded_free _ _ (K.raw_independent sign ⟨l.castSucc, 0⟩)
          (E.raw sign ⟨l.castSucc, 0⟩) w q im contains
          (Fin.lt_def.mp earlier) inside, norm_zero]
        exact add_nonneg (accuracy.trans (le_max_right _ _)) accuracy
      · apply transfer
        have h := read.free w mem q first (levels.trans later)
        simp only [zero_mul, Real.exp_zero, one_mul] at h
        exact h.trans (le_max_right _ _)

private theorem zeroPrefixJet_of_markedRepresentative (E : PacketEvaluation K T) {sign : Bool} {j : Fin m}
    {z : ℂ} {mark : Tag} (inside : z ∈ E.domain sign ⟨j.castSucc, 0⟩)
    (same : SameGermAt (K.raw sign ⟨j.castSucc, 0⟩) (E.lift sign j) mark (T.input z))
    (rep : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) mark (T.input z))
    (w : List (ComplexDerivativeSlot (n + k))) :
    (E.raw sign ⟨j.castSucc, 0⟩).jet w z =
      complexIndependentJet w ((K.raw sign ⟨j.castSucc, 0⟩).value rep.representative) (T.input z) := by
  obtain ⟨here, jets⟩ := (E.raw sign ⟨j.castSucc, 0⟩).representative_at inside (E.raw_lift sign j 0) rfl
  obtain ⟨there, germ⟩ := same here
  let g := K.raw sign ⟨j.castSucc, 0⟩
  have agree : g.value there.representative =ᶠ[𝓝 (T.input z)] g.value rep.representative := by
    filter_upwards [(g.domain_open there.representative).mem_nhds there.contains,
      (g.domain_open rep.representative).mem_nhds rep.contains] with x hx hx'
    exact g.overlap there.representative rep.representative (there.same_lift.trans rep.same_lift.symm) ⟨hx, hx'⟩
  exact (jets w).trans (complexIndependentJet_eventuallyEq (germ.trans agree) w).eq_of_nhds

/-- Pointwise reads at the chart marks give a zero-prefix window on the original tests. At the
fringe only the child needs to be evaluated there. The parent estimate is read at the representative
provided with the seam. At the terminal depth only ordinary admission and the terminal raw are used. -/
theorem zeroPrefixWindow_of_bandReads (H : RegularOperation A B) {ι : Type}
    (fam : ControlledPacketTests F b O ι) (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i))
    (Hw : RateThreshold m) (r : ℕ) {M : ℝ} (marks : ι → Bool → Fin m → Tag)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r → w ∈ R.derivatives)
    (ordinary : ∀ i sign j z, (fam.test i).InWindow Hw z.re → z ∈ ((fam.test i).geometry.room sign j).domain →
      dist ((fam.test i).ordinary.value z) (fun j => (b j : ℂ)) ≤ admissionRadius H)
    (germs : ∀ i (e : Fin s) sign (j : Fin m) z, (fam.test i).InWindow Hw z.re →
      z ∈ ((fam.test i).geometry.room sign j).domain →
      SameGermAt ((A.core e).raw sign ⟨j.castSucc, 0⟩) ((Em i e).lift sign j) (marks i sign j) ((fam.test i).input z))
    (read : ∀ i (e : Fin s) sign (j : Fin m) z, (fam.test i).InWindow Hw z.re →
      z ∈ ((fam.test i).geometry.room sign j).belowSide →
      (z ∈ (Em i e).domain sign ⟨j.castSucc, 0⟩ ∨ z ∈ ((fam.test i).geometry.room sign j).fringe) →
      ∃ rep : RepresentativeAt ((A.core e).raw sign ⟨j.castSucc, 0⟩) (marks i sign j) ((fam.test i).input z),
        BandRead (A.core e) R M 0 (min (admissionBall H / 8) 1)
          (fun q => (fam.test i).path.referenceLog (F.freeNode q) z.re) rep ∧
        (z ∈ ((fam.test i).geometry.room sign j).fringe →
          BandSeam (A.core e) R (min (admissionBall H / 8) 1) (marks i) rep)) :
    ∃ W : ZeroPrefixWindow H fam Em Hw r,
      W.center = ordinaryLimitTuple B (fun j => (b j : ℂ)) ∧ W.radius = admissionBall H := by
  classical
  obtain ⟨radiusPos, _, ball, domains, limit⟩ := admission_spec H
  let ε := min (admissionBall H / 8) 1
  have ε0 : 0 ≤ ε := le_min (by positivity) zero_le_one
  have ε2 : ε + ε ≤ admissionBall H / 4 := by linarith [min_le_left (admissionBall H / 8) (1 : ℝ)]
  choose Mt _ bound using fun p : Fin s × Bool =>
    exists_projection_jet_bound (k := k) ((A.core p.1).coefficient p.2 0).domain_open
      ((A.core p.1).coefficient p.2 0).analytic (domains p.1 p.2) r
  let boundTotal := max 1 (max M ε + ε) + ∑ p, |Mt p|
  have partialBound : max M ε + ε ≤ boundTotal :=
    (le_max_right _ _).trans (le_add_of_nonneg_right (sum_abs_nonneg Mt))
  have terminalBound : ∑ p, |Mt p| ≤ boundTotal :=
    le_add_of_nonneg_left (zero_le_one.trans (le_max_left _ _))
  have control : ∀ i sign (d : Fin (m + 1)) z, (fam.test i).InWindow Hw z.re →
      ZeroPrefixReadAt (fam.test i) (Em i) sign d z →
      dist (fun e => ((Em i e).raw sign ⟨d, 0⟩).jet [] z)
          (ordinaryLimitTuple B (fun j => (b j : ℂ))) ≤ admissionBall H / 2 ∧
        ∀ e (w : List (ComplexDerivativeSlot (n + k))), w.length ≤ r →
          ‖((Em i e).raw sign ⟨d, 0⟩).jet w z‖ ≤ boundTotal := by
    intro i sign d z win readable
    have roomPoint : ∃ (sg : Bool) (j : Fin m), z ∈ ((fam.test i).geometry.room sg j).domain := by
      rcases readable.2 with ⟨h, hz⟩ | ⟨j, _, hz⟩ | ⟨_, sg, j, hz⟩
      · exact ⟨sign, ⟨d.val, h⟩, hz.1⟩
      · exact ⟨sign, j, hz.1⟩
      · exact ⟨sg, j, hz⟩
    obtain ⟨sg, j, hz⟩ := roomPoint
    have admission := ordinary i sg j z win hz
    have adm := mem_closedBall.mpr admission
    have coordinate e : ((A.core e).coefficient true 0).value ((fam.test i).ordinary.value z) =
        (B e).zero.value ((fam.test i).ordinary.value z) := (limit _ admission).2 e true
    have point : ∀ e,
        ‖((Em i e).raw sign ⟨d, 0⟩).jet [] z - (B e).zero.value ((fam.test i).ordinary.value z)‖ ≤
          admissionBall H / 4 ∧
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r →
          ‖((Em i e).raw sign ⟨d, 0⟩).jet w z‖ ≤ boundTotal := by
      intro e
      by_cases last : d.val = m
      · obtain rfl : d = Fin.last m := Fin.ext last
        have jets := terminalZeroPrefix_jet_eq (Em i e) sign (readable.1 e) (domains e sign adm)
        refine ⟨?_, fun w hw => ?_⟩
        · rw [jets [], complexIndependentJet]
          change ‖((A.core e).coefficient sign 0).value (ordinaryProjection n k ((fam.test i).input z)) - _‖ ≤ _
          rw [ordinaryProjection_input, (limit _ admission).2 e sign, sub_self, norm_zero]
          positivity
        · rw [jets w]
          exact ((bound (e, sign) _ (by rwa [ordinaryProjection_input]) w hw).trans
            (le_sum_abs Mt (e, sign))).trans terminalBound
      rcases readable.2 with ⟨hd, below⟩ | ⟨owner, depth, fringe⟩ | ⟨hd, _, _, _⟩
      · obtain ⟨band, rfl⟩ : ∃ band : Fin m, d = band.castSucc := ⟨⟨d.val, hd⟩, Fin.ext rfl⟩
        obtain ⟨rep, bandRead, -⟩ := read i e sign band z win below (Or.inl (readable.1 e))
        let actual := (Em i e).raw sign ⟨band.castSucc, 0⟩
        have near : ∀ w ∈ R.derivatives, ‖actual.jet w z - complexIndependentJet w
            (((A.core e).raw sign ⟨band.castSucc, 0⟩).value rep.representative) ((fam.test i).input z)‖ ≤ ε := by
          intro w _
          rw [zeroPrefixJet_of_markedRepresentative (Em i e) (readable.1 e) (germs i e sign band z win below.1) rep w,
            sub_self, norm_zero]
          exact ε0
        obtain ⟨close, jets⟩ := control_of_bandRead (Em i e) ε0 words le_rfl rep bandRead (readable.1 e) near
        rw [coordinate e] at close
        exact ⟨close.trans ε2, fun w hw => (jets w hw).trans partialBound⟩
      · have next : owner.val + 1 < m := by
          have := d.isLt
          omega
        let child : Fin m := ⟨owner.val + 1, next⟩
        have hd : d = child.castSucc := Fin.ext depth.symm
        subst d
        obtain ⟨rep, bandRead, seam⟩ := read i e sign owner z win (BandRoom.fringe_subset_belowSide _ fringe)
          (Or.inr fringe)
        obtain ⟨other, seamRead⟩ := (seam fringe).next next
        let actual := (Em i e).raw sign ⟨child.castSucc, 0⟩
        have childRoom : z ∈ ((fam.test i).geometry.room sign child).domain :=
          (fam.test i).geometry.fringe_overlap sign owner next fringe
        have near : ∀ w ∈ R.derivatives, ‖actual.jet w z - complexIndependentJet w
            (((A.core e).raw sign ⟨owner.castSucc, 0⟩).value rep.representative) ((fam.test i).input z)‖ ≤ ε := by
          intro w mem
          rw [zeroPrefixJet_of_markedRepresentative (Em i e) (readable.1 e) (germs i e sign child z win childRoom) other w,
            norm_sub_rev]
          exact seamRead w mem
        have levels : owner ≤ child := Fin.le_def.mpr (Nat.le_succ _)
        obtain ⟨close, jets⟩ := control_of_bandRead (Em i e) ε0 words levels rep bandRead (readable.1 e) near
        rw [coordinate e] at close
        exact ⟨close.trans ε2, fun w hw => (jets w hw).trans partialBound⟩
      · exact (last hd).elim
    let value : ComplexSpace s := fun e => ((Em i e).raw sign ⟨d, 0⟩).jet [] z
    let center := ordinaryLimitTuple B ((fam.test i).ordinary.value z)
    have close : dist value center ≤ admissionBall H / 4 :=
      (dist_pi_le_iff (by positivity)).mpr fun e => by rw [dist_eq_norm]; exact (point e).1
    refine ⟨?_, fun e w => (point e).2 w⟩
    have tri := dist_triangle value center (ordinaryLimitTuple B (fun j => (b j : ℂ)))
    change dist value (ordinaryLimitTuple B (fun j => (b j : ℂ))) ≤ admissionBall H / 2
    exact tri.trans (by linarith [close, (limit _ admission).1])
  exact ⟨⟨_, _, radiusPos, ball, boundTotal,
    (le_max_left _ _).trans (le_add_of_nonneg_right (sum_abs_nonneg Mt)),
    fun i sign d z win valid => mem_closedBall.mpr (control i sign d z win valid).1,
    fun i sign d z win valid e w _ len => (control i sign d z win valid).2 e w len⟩, rfl, rfl⟩

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.terminalZeroPrefix_jet_eq
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.zeroPrefixWindow_of_bandReads
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.angularBandReads_smallSeams
