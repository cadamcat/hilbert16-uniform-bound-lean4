import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.CutoffLosses
import Hilbert16.CleanRoom.Calculus.DefectSources
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.ScaleLoss
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.PacketCalculus.BandFormulaEvaluation
import Hilbert16.RequestRooms.AngularRooms
/-! # Differentiated bounds from estimates at points

On one controlled family let the raw functions of a scalar and of its backgrounds be evaluated at all requested occurrences,
with sizes below the exponential of the own scale and of the exceptional constant, and with defects below the sum of the
exponentials of the admitted cutoff costs. With the transitions, the joins of the backgrounds and the safe columns this is all
which the differentiated bounds ask: the sources are cutoffs, one for each admitted cost, and their losses follow from the
growth.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–158,407–489`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.ScaleLoss

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.Series
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {ι : Type}

/-- One evaluated function at one point: its requested derivatives are below a size, their independent defects below a mass. -/
def PointBound (R : PacketRequest m n k b) {g : LiftedFunction Tag (n + k)} {D : Set ℂ} {input : ℂ → ComplexSpace (n + k)}
    (V : LiftedEvaluation g D input) (z : ℂ) (size mass : ℝ) : Prop :=
  ∀ w ∈ R.derivatives, ‖V.jet w z‖ ≤ size ∧ ∀ c, ‖liftedDefect V w (.independent c) z‖ ≤ mass

/-- Estimates of a scalar and its backgrounds beyond a threshold in the
rates and gaps. The collar precision may depend on the chosen contour.
Source: `03-separation.tex:91–205`; `04-calculus.tex:90–158,417–429`. -/
structure PointEstimates {K : PacketCore Tag F n b} {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation K (A.test i)) (H : RateThreshold m) (c p : ℝ) (joinPrecision : ℝ := p) : Prop where
  common : CommonFar A H
  positive : 0 < c
  precision : 0 < p
  coverage : ∀ i (z : ℂ), (A.test i).InWindow H z.re → (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z
  raw : ∀ i sign (j : Fin m) (α : Space j.val), ∀ z ∈ (A.test i).mainRegion R H sign j α,
    PointBound R ((E i).raw sign ⟨j.castSucc, α⟩) z (Real.exp (growthSize ((A.test i).geometry.determination sign j) j c z))
      (c * defectSize ((A.test i).geometry.determination sign j) j p z)
  raw_side : ∀ i sign (j : Fin m) (α : Space j.val), ∀ w ∈ R.derivatives, ∀ z ∈ (A.test i).admittedRegion H sign j .fringe,
    (A.test i).MainDemandAt R sign ⟨j.castSucc, α⟩ z →
      ‖((E i).raw sign ⟨j.castSucc, α⟩).jet w z‖ ≤ Real.exp (c * (((A.test i).geometry.determination sign j).scale j z).re)
  label : ∀ i sign (j : Fin m) (α : Space j.val) l, ∀ z ∈ (A.test i).admittedRegion H sign j .band,
    (A.test i).BackgroundDemandAt R l sign ⟨j.castSucc, α⟩ z →
      PointBound R ((E i).backgroundRaw l sign ⟨j.castSucc, α⟩) z
        (Real.exp (growthSize ((A.test i).geometry.determination sign j) j c z))
        (c * defectSize ((A.test i).geometry.determination sign j) j p z)
  label_side : ∀ i sign (j : Fin m) (α : Space j.val) l, ∀ w ∈ R.derivatives, ∀ z ∈ (A.test i).admittedRegion H sign j .fringe,
    (A.test i).BackgroundDemandAt R l sign ⟨j.castSucc, α⟩ z →
      ‖((E i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w z‖ ≤ Real.exp (c * (((A.test i).geometry.determination sign j).scale j z).re)
  background : ∀ i sign (j l : Fin m), ∀ z ∈ (A.test i).admittedRegion H sign j .band,
    PointBound R ((E i).background sign j l) z c (c * defectSize ((A.test i).geometry.determination sign j) j p z)
  backgrounds : BackgroundsBounded E H c
  join : ∀ i sign (j : Fin m) (h : j.val + 1 < m) l, ∀ z ∈ ((A.test i).geometry.room sign j).collar,
    H.Ready (A.test i).path z.re → ∀ w : List (ComplexDerivativeSlot (n + k)), w = [] ∨ w ∈ R.derivatives →
      ‖((E i).background sign j l).jet w z - ((E i).background sign ⟨j.val + 1, h⟩ l).jet w z‖ ≤
        c * Real.exp (-joinPrecision * (A.test i).path.joinCost j z.re)
  fringe : ∀ i sign (j : Fin m) (h : j.val + 1 < m) l, ∀ z ∈ ((A.test i).geometry.room sign j).fringe,
    H.Ready (A.test i).path z.re → ‖((E i).background sign j l).jet [] z - ((E i).background sign ⟨j.val + 1, h⟩ l).jet [] z‖ ≤
      c * Real.exp (-p * (((A.test i).geometry.determination sign j).scale j z).re)
  terminal : TerminalBounded E c
  columns : ∀ i a, (A.test i).geometry.commonStart < a →
    (∀ u ∈ Icc a (a + R.safeIntervalLength), H.Ready (A.test i).path u) →
      ∃ u ∈ Icc a (a + R.safeIntervalLength), SafeColumn (E i) H c u

/-- A safe column at a stronger threshold and a larger constant. -/
theorem SafeColumn.mono {K : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation K T}
    {H H' : RateThreshold m} {c c' u : ℝ} (h : SafeColumn E H c u) (weaker : ∀ u, H'.Ready T.path u → H.Ready T.path u)
    (le : c ≤ c') : SafeColumn E H' c' u := by
  have up (sign : Bool) (j : Fin m) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
      c * ((T.geometry.determination sign j).scale j z).re ≤ c' * ((T.geometry.determination sign j).scale j z).re :=
    mul_le_mul_of_nonneg_right le (T.geometry.scale_re_positive le_rfl hz).le
  exact
  { growth := fun sign j α w hw z hz e ready demand =>
      (h.growth sign j α w hw z hz e ⟨ready.1, weaker _ ready.2⟩ demand).trans (up sign j hz.1)
    entering := fun sign j pos α large w hw z collar hz ready demand near =>
      (h.entering sign j pos α large w hw z collar hz ⟨ready.1, weaker _ ready.2⟩ demand near).trans (up sign j hz)
    background_growth := fun sign j α l asked w hw z hz e ready demand =>
      (h.background_growth sign j α l asked w hw z hz e ⟨ready.1, weaker _ ready.2⟩ demand).trans (up sign j hz.1)
    background_entering := fun sign j pos α l asked large w hw z collar hz ready demand near =>
      (h.background_entering sign j pos α l asked large w hw z collar hz ⟨ready.1, weaker _ ready.2⟩ demand near).trans (up sign j hz) }

theorem logPlusNorm_le_of_exp {v : ℂ} {M : ℝ} (M0 : 0 ≤ M) (h : ‖v‖ ≤ Real.exp M) : logPlusNorm v ≤ M :=
  (Real.log_le_iff_le_exp (zero_lt_one.trans_le (le_max_left _ _))).mpr (max_le (Real.one_le_exp M0) h)

theorem enteringExceptional_nonneg (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional FreePath.exceptional
  split_ifs with h
  · cases e : P.uncappedAnchor ⟨j.val - 1, by omega⟩ with
    | none => exact zero_le_one
    | some x => exact Real.log_nonneg (by linarith [P.uncapped_positive _ _ e])
  · exact le_rfl

section Build

variable {K : PacketCore Tag F n b} {R : PacketRequest m n k b} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation K (A.test i)} {H : RateThreshold m} {c p : ℝ}

/-- The transitions of a scalar and of its backgrounds, at every stronger threshold and every larger constant.
Source: `03-separation.tex:132–147`; `04-calculus.tex:101–109,141–158`. -/
structure PointTransitions (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation K (A.test i)) (H : RateThreshold m) (c : ℝ)
    (cuts : WorkingCuts K R) : Prop where
  main : ∀ H' c', (∀ i u, H'.Ready (A.test i).path u → H.Ready (A.test i).path u) → c ≤ c' → ∀ t ht,
    ∃ U : UniformTransition A E t H' c', U.truncation = cuts.truncation t ht
  background : ∀ H' c', (∀ i u, H'.Ready (A.test i).path u → H.Ready (A.test i).path u) → c ≤ c' → ∀ l sign j t ht matchAt,
    ∃ U : UniformBackgroundTransition A E l sign j t.budget H' c', U.truncation = cuts.backgroundTruncation l sign j t ht matchAt
  label : ∀ H' c', (∀ i u, H'.Ready (A.test i).path u → H.Ready (A.test i).path u) → c ≤ c' → ∀ l sign (j : Fin m) (α : Space j.val) t,
    t ∈ R.transitions → α ≠ 0 → RequestedBackgroundTransition R l sign j α t →
      Nonempty (UniformBackgroundLabelTransition A E l sign j α t.budget H' c')

/-- The defect of a requested object along every direction. -/
def ObjectBound (E : ∀ i, PacketEvaluation K (A.test i)) (H : RateThreshold m) (c p : ℝ) : Prop :=
  ∀ i sign j (a : PacketAtom K), RequestedSourceObject R sign j a → ∀ w ∈ R.derivatives, ∀ d,
    (A.test i).sourceRegion H sign j a ⊆ a.domain (E i) ∧ ∀ z ∈ (A.test i).sourceRegion H sign j a,
      ‖liftedDefect (a.evaluation (E i)) w d z‖ ≤ c * defectSize ((A.test i).geometry.determination sign j) j p z

/-- The defects of the requested objects in all directions, at half of the precision and beyond a later level.
Source: `03-separation.tex:174–205`; `04-calculus.tex:101–127`. -/
theorem PointEstimates.objects {joinPrecision : ℝ} (P : PointEstimates A E H c p joinPrecision)
    (rooms : A.InAngularRooms) (order : m + 3 ≤ R.taylorOrder) :
    ∃ (L : ℝ) (c' : ℝ), c ≤ c' ∧ ObjectBound E ⟨H.comparisons ++ (farThreshold m L).comparisons⟩ c' (p / 2) := by
  obtain ⟨L, K₁, K0, path⟩ := exists_path_loss (Tag := Tag) A rooms order P.precision
  refine ⟨L, c * (1 + K₁), by nlinarith [mul_pos P.positive K0], fun i sign j a asked w hw d => ?_⟩
  let H' : RateThreshold m := ⟨H.comparisons ++ (farThreshold m L).comparisons⟩
  let T := A.test i
  have split {u : ℝ} (h : H'.Ready T.path u) : H.Ready T.path u ∧ Far T.path L u :=
    ⟨((RateThreshold.ready_append H (farThreshold m L)).mp h).1, farThreshold_ready ((RateThreshold.ready_append H (farThreshold m L)).mp h).2⟩
  have half {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
      defectSize (T.geometry.determination sign j) j p z ≤ defectSize (T.geometry.determination sign j) j (p / 2) z := by
    refine Finset.sum_le_sum fun x hx => Real.exp_le_exp.mpr ?_
    have := cutoffCost_nonneg T.geometry hz x.1 (mem_admissible.mp hx).cosine
    nlinarith [P.precision]
  have c0 := P.positive.le
  -- one evaluated function with its independence
  have one {g : LiftedFunction Tag (n + k)} {D : Set ℂ} (V : LiftedEvaluation g D T.input) (openD : IsOpen D)
      (free : g.IndependentBefore (fun l => (F.freeNode l).val) j.val) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) (zD : z ∈ D)
      (far : Far T.path L z.re) (bounds : ∀ e, ‖liftedDefect V w (.independent e) z‖ ≤
        c * defectSize (T.geometry.determination sign j) j p z) :
      ‖liftedDefect V w d z‖ ≤ c * (1 + K₁) * defectSize (T.geometry.determination sign j) j (p / 2) z := by
    have d0 := defectSize_nonneg (T.geometry.determination sign j) j (p / 2) z
    cases d with
    | independent e =>
      refine (bounds e).trans ?_
      have := mul_le_mul_of_nonneg_left (half hz) c0
      nlinarith [mul_nonneg (mul_nonneg c0 K0.le) d0]
    | path =>
      refine (path i sign j z hz far g free D V openD zD w c c0 bounds).trans ?_
      nlinarith [mul_nonneg c0 d0]
  rcases asked with ⟨α, rfl, _⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, label⟩
  · have inside : T.sourceRegion H' sign j (.raw sign ⟨j.castSucc, α⟩ : PacketAtom K) ⊆ (E i).domain sign ⟨j.castSucc, α⟩ :=
      fun z hz => (P.coverage i z ⟨hz.1.2.1, (split hz.1.2.2).1⟩).1 _ _ hz.2
    refine ⟨inside, fun z hz => ?_⟩
    exact one ((E i).raw sign ⟨j.castSucc, α⟩) ((E i).domain_open _ _) (K.raw_independent sign ⟨j.castSucc, α⟩) hz.1.1.1 (inside hz)
      (split hz.1.2.2).2 (P.raw i sign j α z ⟨⟨hz.1.1, hz.1.2.1, (split hz.1.2.2).1⟩, hz.2⟩ w hw).2
  · have inside : T.sourceRegion H' sign j (.background sign j l : PacketAtom K) ⊆ (T.geometry.room sign j).domain := fun z hz => hz.1.1.1
    refine ⟨inside, fun z hz => ?_⟩
    exact one ((E i).background sign j l) (BandRoom.isOpen_domain _) (K.background_independent sign j l) (inside hz) (inside hz)
      (split hz.1.2.2).2 (P.background i sign j l z ⟨hz.1.1, hz.1.2.1, (split hz.1.2.2).1⟩ w hw).2
  · have inside : T.sourceRegion H' sign j (.backgroundRaw l sign ⟨j.castSucc, α⟩ : PacketAtom K) ⊆
        (E i).backgroundRawDomain l sign ⟨j.castSucc, α⟩ := fun z hz => by
      obtain ⟨v, hv, same, node, lab, owned, here⟩ := hz.2
      have := (P.coverage i z ⟨hz.1.2.1, (split hz.1.2.2).1⟩).2 v hv l node owned here
      rwa [same, lab] at this
    refine ⟨inside, fun z hz => ?_⟩
    exact one ((E i).backgroundRaw l sign ⟨j.castSucc, α⟩) ((E i).backgroundRawDomain_open _ _ _)
      ((K.backgroundAtlas l).raw_independent sign ⟨j.castSucc, α⟩) hz.1.1.1 (inside hz) (split hz.1.2.2).2
      (P.label i sign j α l z ⟨hz.1.1, hz.1.2.1, (split hz.1.2.2).1⟩ hz.2 w hw).2

/-- The normalizations of a band on its room. Source: `03-separation.tex:187–204`; `04-calculus.tex:407–429`. -/
def normalizationOn {T : PacketTest F n b R} (E : PacketEvaluation K T) (sign : Bool) (r : NormalizationRequest m) :
    FormulaEvaluation E (Hilbert16.Blueprint.PacketFormula.normalization sign r.band r.exponent) (T.geometry.room sign r.band).domain := by
  simpa only [neg_neg] using Hilbert16.PacketCalculus.bandMonomialFormulaEvaluation E sign r.band (fun l => -r.exponent l)

/-- The pointwise defect precision fixes the precision of the cutoff
sources. The background collars retain the precision of the chosen contour.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–158,407–489`. -/
theorem PointEstimates.exists_boundsWithPrecisions {joinPrecision : ℝ}
    (P : PointEstimates A E H c p joinPrecision) (joinPositive : 0 < joinPrecision)
    {cuts : WorkingCuts K R} (T : PointTransitions A E H c cuts)
    (rooms : A.InAngularRooms) (order : m + 3 ≤ R.taylorOrder) {rule : K.Cutoff} (live : ∀ i, Live (E i) rule) {M : ℝ}
    (rules : ∀ i c z, z ∈ (E i).cutoffDomain c → ∀ w ∈ R.derivatives, ‖((E i).cutoff c).jet w z‖ ≤ M) :
    ∃ B : DifferentiatedPacketBounds A E, B.sourcePrecision = min (p / 2) 1 ∧
      B.joinPrecision = joinPrecision ∧ B.fringePrecision = p ∧ CommonFar A B.threshold ∧
      (∀ i u, B.threshold.Ready (A.test i).path u → H.Ready (A.test i).path u) ∧ c ≤ B.constant ∧
      CutoffOnly B.toUniformPacketBounds ∧ NumericalSourceLossesOn E B ∧
      (∀ t ht, (B.transition t ht).truncation = cuts.truncation t ht) ∧
      ∀ l sign j t ht matchAt, (B.background_transition l sign j t ht matchAt).truncation = cuts.backgroundTruncation l sign j t ht matchAt := by
  obtain ⟨L, c', cc', objects⟩ := P.objects rooms order
  let H' : RateThreshold m := ⟨H.comparisons ++ (farThreshold m L).comparisons⟩
  have common : CommonFar A H' := P.common.append (farThreshold_common A L)
  have weaker (i : ι) (u : ℝ) (h : H'.Ready (A.test i).path u) : H.Ready (A.test i).path u :=
    ((RateThreshold.ready_append H (farThreshold m L)).mp h).1
  have c0 : 0 < c' := P.positive.trans_le cc'
  have p0 : 0 < p / 2 := half_pos P.precision
  let C := c' * Real.exp (p / 2)
  have C' : c' ≤ C := le_mul_of_one_le_right c0.le (Real.one_le_exp p0.le)
  have cC : c ≤ C := cc'.trans C'
  have scale0 {i : ι} {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain) :
      0 ≤ (((A.test i).geometry.determination sign j).scale j z).re := ((A.test i).geometry.scale_re_positive le_rfl hz).le
  have grow {i : ι} {sign : Bool} {j : Fin m} {z : ℂ} {v : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain)
      (h : ‖v‖ ≤ Real.exp (growthSize ((A.test i).geometry.determination sign j) j c z)) :
      logPlusNorm v ≤ C * (((A.test i).geometry.determination sign j).scale j z).re + C * (A.test i).path.enteringExceptional j := by
    have e0 := enteringExceptional_nonneg (A.test i).path j
    refine (logPlusNorm_le_of_exp (add_nonneg (mul_nonneg P.positive.le (scale0 hz)) (mul_nonneg P.positive.le e0)) h).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_right cC (scale0 hz)) (mul_le_mul_of_nonneg_right cC e0)
  have side {i : ι} {sign : Bool} {j : Fin m} {z : ℂ} {v : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain)
      (h : ‖v‖ ≤ Real.exp (c * (((A.test i).geometry.determination sign j).scale j z).re)) :
      logPlusNorm v ≤ C * (((A.test i).geometry.determination sign j).scale j z).re :=
    (logPlusNorm_le_of_exp (mul_nonneg P.positive.le (scale0 hz)) h).trans (mul_le_mul_of_nonneg_right cC (scale0 hz))
  have hmain := T.main H' C weaker cC
  have hback := T.background H' C weaker cC
  have hlab := T.label H' C weaker cC
  choose main main_cut using hmain
  choose back back_cut using hback
  let U : UniformPacketBounds A E :=
    { constant := C
      constant_positive := c0.trans_le C'
      threshold := H'
      threshold_expressions := common.expressions
      coverage := fun i z hz => P.coverage i z ⟨hz.1, weaker i _ hz.2⟩
      comparisons_diverge := fun i e he => by
        obtain ⟨d, hd, same⟩ := common.expressions e he
        rw [same]
        exact A.comparisons_diverge i d hd
      raw_growth := fun i sign j α w hw z hz => grow hz.1.1.1 (P.raw i sign j α z ⟨⟨hz.1.1, hz.1.2.1, weaker i _ hz.1.2.2⟩, hz.2⟩ w hw).1
      side_growth := fun i sign j α w hw z hz demand => side hz.1.1 (P.raw_side i sign j α w hw z ⟨hz.1, hz.2.1, weaker i _ hz.2.2⟩ demand)
      background_raw_growth := fun i sign j α l _ w hw z hz window demand =>
        grow hz.1 (P.label i sign j α l z ⟨hz, window.1, weaker i _ window.2⟩ demand w hw).1
      background_raw_side := fun i sign j α l _ w hw z hz window demand =>
        side hz.1 (P.label_side i sign j α l w hw z ⟨hz, window.1, weaker i _ window.2⟩ demand)
      background_jets := ⟨c, fun i sign j l w hw z hz ready =>
        P.backgrounds i sign j l z hz (weaker i _ ready) w (Finset.le_sup (f := List.length) hw)⟩
      safe_columns := fun i a after ready => by
        obtain ⟨u, hu, column⟩ := P.columns i a after fun u hu => weaker i u (ready u hu)
        exact ⟨u, hu, SafeColumn.mono column (weaker i) cC⟩
      transition := fun t ht => main t ht
      joinPrecision := joinPrecision
      joinPrecision_positive := joinPositive
      fringePrecision := p
      fringePrecision_positive := P.precision
      background_join := fun i sign j h l z hz ready => (P.join i sign j h l z hz (weaker i _ ready) [] (Or.inl rfl)).trans
        (mul_le_mul_of_nonneg_right cC (Real.exp_pos _).le)
      background_fringe := fun i sign j h l z hz ready => (P.fringe i sign j h l z hz (weaker i _ ready)).trans
        (mul_le_mul_of_nonneg_right cC (Real.exp_pos _).le)
      sourceCount := (Finset.univ : Finset (Fin m × Option (Fin m))).card
      sourcePrecision := min (p / 2) 1
      sourcePrecision_positive := lt_min p0 one_pos
      sources := fun i sign j a asked w hw d => decomposition H' (live i) c0 p0 (objects i sign j a asked w hw d).1 (objects i sign j a asked w hw d).2
      source_count := fun i sign j a asked w hw d => Finset.card_le_card (Finset.subset_univ _)
      source_precision := fun i sign j a asked w hw d q => min_le_left _ _
      source_prefactor := fun i sign j a asked w hw d q => le_rfl
      source_cost_lower := fun i sign j a asked w hw d q => min_le_right _ _ }
  have cutoffs : CutoffOnly U := fun src => ⟨rfl, _, _, mem_admissible.mp ((admissible F src.band).equivFin.symm src.index).property,
    fun z => (lt_add_one _).le⟩
  let D : FixedSourceLossData A E U :=
    { normalization := fun i sign r _ => normalizationOn (E i) sign r
      joinWeight := 0
      joinWeight_nonnegative := le_rfl
      joinReserve := 1 / 2
      joinReserve_positive := by norm_num
      joinReserve_lt_one := by norm_num
      join_precision_room := fun s j _ => by
        have := mul_pos s.term.precision_positive s.term.costLower_positive
        rw [zero_mul, zero_mul]
        positivity }
  have losses {ε : ℝ} (hε : 0 < ε) := exists_own_losses A rooms order U D P.terminal (B₀ := c)
    (fun i sign j l z hz ready w hw => P.backgrounds i sign j l z hz (weaker i _ ready) w hw) cutoffs rules hε
  let B : DifferentiatedPacketBounds A E :=
    { U with
      fixedSourceLossData := D
      sourceLossEvent := fun ε hε => by
        obtain ⟨c₀, L', c₀0, event⟩ := losses hε
        refine ⟨c₀, farThreshold m L', (farThreshold_common A L').expressions, fun c₁ G le sub => ⟨c₀0.trans le, fun base => event c₁ G le ?_⟩⟩
        exact fun i u ready => ⟨fun e he => ready e (base e he), farThreshold_ready fun e he => ready e (sub e he)⟩
      background_transition := fun l sign j t ht matchAt => back l sign j t ht matchAt
      background_label_transition := fun l sign j α t ht nz asked => (hlab l sign j α t ht nz asked).some
      differentiated_background_join := fun i sign j h l w hw z hz ready => (P.join i sign j h l z hz (weaker i _ ready) w (Or.inr hw)).trans
        (mul_le_mul_of_nonneg_right cC (Real.exp_pos _).le) }
  refine ⟨B, rfl, rfl, rfl, common, weaker, cC, cutoffs, fun ε hε => ?_,
    fun t ht => main_cut t ht, fun l sign j t ht matchAt => back_cut l sign j t ht matchAt⟩
  obtain ⟨c₀, L', c₀0, event⟩ := losses hε
  refine ⟨c₀, farThreshold m L', c₀0, farThreshold_common A L', event c₀ _ le_rfl fun i u ready => ?_⟩
  have := (RateThreshold.ready_append B.threshold (farThreshold m L')).mp ready
  exact ⟨this.1, farThreshold_ready this.2⟩

/-- A single precision for the defects and the collars is sufficient for
the differentiated bounds. -/
theorem PointEstimates.exists_bounds (P : PointEstimates A E H c p) {cuts : WorkingCuts K R} (T : PointTransitions A E H c cuts)
    (rooms : A.InAngularRooms) (order : m + 3 ≤ R.taylorOrder) {rule : K.Cutoff} (live : ∀ i, Live (E i) rule) {M : ℝ}
    (rules : ∀ i c z, z ∈ (E i).cutoffDomain c → ∀ w ∈ R.derivatives, ‖((E i).cutoff c).jet w z‖ ≤ M) :
    ∃ B : DifferentiatedPacketBounds A E, CommonFar A B.threshold ∧
      (∀ i u, B.threshold.Ready (A.test i).path u → H.Ready (A.test i).path u) ∧ c ≤ B.constant ∧
      CutoffOnly B.toUniformPacketBounds ∧ NumericalSourceLossesOn E B ∧
      (∀ t ht, (B.transition t ht).truncation = cuts.truncation t ht) ∧
      ∀ l sign j t ht matchAt, (B.background_transition l sign j t ht matchAt).truncation = cuts.backgroundTruncation l sign j t ht matchAt := by
  obtain ⟨B, _, _, _, bounds⟩ := P.exists_boundsWithPrecisions P.precision T rooms order live rules
  exact ⟨B, bounds⟩

end Build

#print axioms PointEstimates.objects
#print axioms PointEstimates.exists_boundsWithPrecisions
#print axioms PointEstimates.exists_bounds

end Hilbert16.CleanRoom.ScaleLoss
