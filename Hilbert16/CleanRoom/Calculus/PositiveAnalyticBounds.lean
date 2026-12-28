import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticBackgrounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCoefBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFrameFields
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLossData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLossEvent
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberLosses
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputColumns
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputSources
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRawSourceTools
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
/-! # The differentiated bounds of the output on a controlled family

On a controlled family whose frame and members carry joint estimates, with the zero prefixes of
the members controlled on a window and the output's transitions given, the output of a regular
analytic operation has differentiated packet bounds: one threshold lists the comparisons of the
frame's bounds, of the output's growth and columns, of the transitions, of the members' cross
losses at a level fixed by the members' precisions, of the zero-prefix window, of the windows of
the output and of the common columns; one constant dominates the growth, column, transition and
source constants. The sources are the output sources, the loss data and the loss event the
output's, and the background fields the frame's.
Source: `03-separation.tex:91–205`, `04-calculus.tex:59–158,407–452`, `07-regular.tex:559–601`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-! ## Thresholds listing a list of thresholds -/

/-- The threshold listing the comparisons of a list of thresholds. -/
def listThreshold (L : List (RateThreshold m)) : RateThreshold m :=
  ⟨L.flatMap RateThreshold.comparisons⟩

theorem mem_listThreshold {L : List (RateThreshold m)} {T : RateThreshold m} (hT : T ∈ L)
    {c : RateExpression m × ℝ} (hc : c ∈ T.comparisons) : c ∈ (listThreshold L).comparisons :=
  List.mem_flatMap.mpr ⟨T, hT, hc⟩

theorem exists_of_mem_listThreshold {L : List (RateThreshold m)} {c : RateExpression m × ℝ}
    (hc : c ∈ (listThreshold L).comparisons) : ∃ T ∈ L, c ∈ T.comparisons :=
  List.mem_flatMap.mp hc

/-- A threshold listing the comparisons of another is ready only where the other is. -/
theorem ready_of_comparisons {H₀ H₁ : RateThreshold m}
    (hsub : ∀ c ∈ H₀.comparisons, c ∈ H₁.comparisons) {P : FreePath F} {u : ℝ}
    (hr : H₁.Ready P u) : H₀.Ready P u :=
  fun c hc => hr c (hsub c hc)

theorem ready_of_listThreshold {L : List (RateThreshold m)} {T : RateThreshold m} (hT : T ∈ L)
    {P : FreePath F} {u : ℝ} (hr : (listThreshold L).Ready P u) : T.Ready P u :=
  ready_of_comparisons (fun _ hc => mem_listThreshold hT hc) hr

/-! ## Raising a uniform transition -/

/-- A uniform transition at a threshold is one at every threshold ready only where it is, with
every larger constant: the same truncation, its evaluation restricted to the smaller fringe. -/
def uniformTransition_raise {C' : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {fam : ControlledPacketTests F b R ι} {E' : ∀ i, PacketEvaluation C' (fam.test i)}
    {t : TransitionRequest m} {H₀ H₁ : RateThreshold m} {K₀ K₁ : ℝ}
    (V : UniformTransition fam E' t H₀ K₀)
    (hH : ∀ i u, H₁.Ready (fam.test i).path u → H₀.Ready (fam.test i).path u) (hK : K₀ ≤ K₁) :
    UniformTransition fam E' t H₁ K₁ :=
  have hsub : ∀ i, (fam.test i).admittedRegion H₁ t.sign t.band .fringe ⊆
      (fam.test i).admittedRegion H₀ t.sign t.band .fringe :=
    fun i _ hz => ⟨hz.1, hz.2.1, hH i _ hz.2.2⟩
  { truncation := V.truncation
    truncation_terms := V.truncation_terms
    evaluation := fun i => (V.evaluation i).restrict (hsub i)
    estimate := fun i word hw z hz =>
      (V.estimate i word hw z (hsub i hz)).trans
        (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le) }

/-! ## The bounds of the output -/

section Bounds

variable (H : RegularOperation A B) (rm : Room A H.domain) {R O : PacketRequest m n k b}
  (h : R.Refines O) (hB : R.backstep = O.backstep) (htay : R.taylorOrder = O.taylorOrder)
  (hsrc : (sourceRequest A R).Refines O)
  {ι : Type} (fam : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation C (fam.test i))
  (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i)) (window : ι → RateThreshold m)
  (ready : ∀ i, ∀ᶠ u in atTop, (window i).Ready ((fam.weaken h htay).test i).path u)
  (covers : ∀ i sign α z, ((fam.weaken h htay).test i).InWindow (window i) z.re →
    ((fam.weaken h htay).test i).MainDemandAt R sign α z →
    z ∈ outputDomain H ((fam.weaken h htay).test i) ((E i).weaken h)
      (fun e => (Em i e).weaken h) sign α)
  (J : AnalyticJointEstimates fam E Em)
  {Hw : RateThreshold m} (W : ZeroPrefixWindow H fam Em Hw (R.derivatives.sup List.length))
  (hwords : ∀ w : List (ComplexDerivativeSlot (n + k)),
    w.length ≤ R.derivatives.sup List.length → w ∈ O.derivatives)
  (hlift : ∀ i e sign j, (Em i e).lift sign j = (E i).lift sign j)
  (hterm : ∀ i e sign, (Em i e).terminalLift sign = (E i).terminalLift sign)
  (hcollar : R.collarWindowConstant ≤ O.collarWindowConstant)
  (hsafe : O.safeIntervalLength ≤ R.safeIntervalLength)

local notation "Out" => outputEvaluation H rm h htay fam E Em window ready covers

include hB hsrc hwords hcollar hsafe in
/-- **The uniform bounds of the output** at a threshold readying the frame's bounds, the common
columns and the windows of the output, with a constant at least the frame's: given the output's
growth, columns and transitions there, and source decompositions of the requested raws from the
members' sources, the sources are the output sources, the background fields the frame's. -/
def outputBounds {Hout : RateThreshold m} {Kout : ℝ} (hKout : 0 < Kout)
    (hexpr : ∀ c ∈ Hout.comparisons, ∃ t ∈ fam.threshold.comparisons, c.1 = t.1)
    (hctx : ∀ i u, Hout.Ready (fam.test i).path u → J.context.threshold.Ready (fam.test i).path u)
    (hcommon : ∀ i u, Hout.Ready (fam.test i).path u →
      J.commonThreshold.Ready (fam.test i).path u)
    (hwin : ∀ i u, Hout.Ready (fam.test i).path u → (window i).Ready (fam.test i).path u)
    (hKctx : J.context.constant ≤ Kout)
    (hgrowth : ∀ x ∈ requestedPairs R,
      RawGrowthAt H rm h htay fam E Em window ready covers x Hout Kout ∧
        SideGrowthAt H rm h htay fam E Em window ready covers x Hout Kout)
    (hcol : ∀ x ∈ requestedPairs R, ColumnGrowthAt H rm h htay fam E Em window ready covers
      (∑ e, (J.member e).constant) x Hout Kout)
    (htrans : ∀ t ∈ R.transitions, UniformTransition (fam.weaken h htay) Out t Hout Kout)
    {pm : ℝ} (hpm0 : 0 < pm) (hpmM : ∀ e, pm ≤ (J.member e).sourcePrecision) {N : ℕ} {cB : ℝ}
    (hex : ∀ i sign (j : Fin m) (a : PacketAtom (core H rm)), RequestedSourceObject R sign j a →
      IsRaw a → ∀ word ∈ R.derivatives, ∀ dir : DefectDirection (n + k),
      ∃ D : SourceDecomposition (Out i) sign j a word dir Hout,
        RawSourcesGood H rm h htay fam E Em window ready covers J N cB (outputReserve J) D)
    (hpref : J.context.constant + (∑ e, (J.member e).constant) * Real.exp cB ≤ Kout) :
    UniformPacketBounds (fam.weaken h htay) Out where
  constant := Kout
  constant_positive := hKout
  threshold := Hout
  threshold_expressions := hexpr
  coverage := output_coverage H rm h htay fam E Em window ready covers J.context hctx hwin
  comparisons_diverge := fun i c hc => by
    obtain ⟨t, ht, hct⟩ := hexpr c hc
    rw [hct]
    exact fam.comparisons_diverge i t ht
  raw_growth := output_raw_growth H rm h htay fam E Em window ready covers
    fun x hx => (hgrowth x hx).1
  side_growth := output_side_growth H rm h htay fam E Em window ready covers
    fun x hx => (hgrowth x hx).2
  background_raw_growth := output_background_raw_growth H rm h hB htay fam E Em window ready covers
    J.context hctx hKctx
  background_raw_side := output_background_raw_side H rm h hB htay fam E Em window ready covers
    J.context hctx hKctx
  background_jets := output_background_jets H rm h hB htay fam E Em window ready covers
    J.context hctx
  safe_columns := output_safe_columns H rm h hB htay hsrc fam E Em window ready covers J hwords
    hcol hcommon hKctx hcollar hsafe
  transition := htrans
  joinPrecision := J.context.joinPrecision
  joinPrecision_positive := J.context.joinPrecision_positive
  fringePrecision := J.context.fringePrecision
  fringePrecision_positive := J.context.fringePrecision_positive
  background_join := output_background_join H rm h hB htay fam E Em window ready covers
    J.context hctx hKctx
  background_fringe := output_background_fringe H rm h hB htay fam E Em window ready covers
    J.context hctx hKctx
  sourceCount := N + J.context.sourceCount
  sourcePrecision := min (outputReserve J * pm) J.context.sourcePrecision
  sourcePrecision_positive :=
    lt_min (mul_pos (outputReserve_pos J) hpm0) J.context.sourcePrecision_positive
  sources := outputSources H rm h hB htay fam E Em window ready covers J J.context hctx N cB
    (outputReserve J) hex
  source_count := outputSources_count H rm h hB htay fam E Em window ready covers J J.context hctx
    N cB (outputReserve J) hex
  source_precision := fun i sign j a ha word hw dir q =>
    outputSourceOf_precision H rm h htay fam E Em window ready covers J J.context cB
      (outputReserve J) hpmM (outputReserve_pos J)
      (outputSources_sourceOf H rm h hB htay fam E Em window ready covers J J.context hctx N cB
        (outputReserve J) hex i sign j a ha word hw dir q)
  source_prefactor := fun i sign j a ha word hw dir q =>
    (outputSourceOf_prefactor H rm h htay fam E Em window ready covers J J.context cB
      (outputReserve J)
      (outputSources_sourceOf H rm h hB htay fam E Em window ready covers J J.context hctx N cB
        (outputReserve J) hex i sign j a ha word hw dir q)).trans hpref
  source_cost_lower := fun i sign j a ha word hw dir q =>
    outputSourceOf_costLower H rm h htay fam E Em window ready covers J J.context cB
      (outputReserve J) hpm0 hpmM (outputReserve_lt_one J).le
      (outputSources_sourceOf H rm h hB htay fam E Em window ready covers J J.context hctx N cB
        (outputReserve J) hex i sign j a ha word hw dir q)

/-- **What the output's bounds are made of.** Every source of the output comes from a member's source or from a frame
source; a column safe for the frame and for every member is safe for the output; the threshold of the bounds readies
the frame's bounds, the common columns, every member's bounds, the zero-prefix window and the output's windows; the
normalizations are read as the frame's; every transition is cut canonically; and the background transitions are cut as
the frame's. -/
structure OutputBoundsSpec (D : DifferentiatedPacketBounds (fam.weaken h htay) Out) : Prop where
  /-- Half of a common input floor up to one survives the Taylor products. -/
  source_floor : ∀ r : ℝ, 0 < r → r ≤ 1 → r ≤ J.context.sourcePrecision →
    (∀ e, r ≤ (J.member e).sourcePrecision) → r / 2 ≤ D.sourcePrecision
  sources : ∀ src : PacketSourceIndex D.toUniformPacketBounds, ∃ cB lam : ℝ,
    OutputSourceOf H rm h htay fam E Em window ready covers J J.context cB lam src.member src.sign src.band
      src.atom src.term
  column : ∀ i u, SafeColumn (E i) J.context.threshold J.context.constant u →
    (∀ e, SafeColumn (Em i e) (J.member e).threshold (J.member e).constant u) →
    SafeColumn (Out i) D.threshold D.constant u
  context_ready : ∀ i u, D.threshold.Ready (fam.test i).path u → J.context.threshold.Ready (fam.test i).path u
  common_ready : ∀ i u, D.threshold.Ready (fam.test i).path u → J.commonThreshold.Ready (fam.test i).path u
  member_ready : ∀ e i u, D.threshold.Ready (fam.test i).path u →
    (J.member e).threshold.Ready (fam.test i).path u
  window_ready : ∀ i u, D.threshold.Ready (fam.test i).path u → Hw.Ready (fam.test i).path u
  windows_ready : ∀ i u, D.threshold.Ready (fam.test i).path u → (window i).Ready (fam.test i).path u
  normalization : ∀ i sign (r : NormalizationRequest m) (hr : r ∈ R.normalizations),
    (D.fixedSourceLossData.normalization i sign r hr).jet =
      (J.context.fixedSourceLossData.normalization i sign r (h.2.2.2.2.2.2.2.1 hr)).jet
  transitions : ∀ t ht, (D.transition t ht).truncation =
    sourcePrefixTruncation (core H rm).tree t.sign t.band t.prefixValues t.budget
  backgrounds : ∀ l sign j t (ht : t ∈ R.transitions) (hm : t.Matches sign j 0),
    (D.background_transition l sign j t ht hm).truncation =
      (J.context.background_transition l sign j t (h.2.2.2.2.2.2.1 t ht) hm).truncation

set_option maxHeartbeats 1600000 in
include hB hsrc J W hwords hlift hterm hcollar hsafe in
/-- **The differentiated bounds of the output, with what they are made of.** On a controlled family whose frame and
members carry joint estimates, with the members' zero prefixes controlled on a window `Hw`, the windows of the output
readied by one threshold of the family and the output's transitions uniform at one threshold and constant, the output
has differentiated packet bounds whose sources come from the members' and the frame's sources, whose columns are the
common ones and whose threshold readies those of the joint estimates and of the window (`OutputBoundsSpec`). -/
theorem output_differentiatedBounds_spec
    (hHw : ∀ c ∈ Hw.comparisons, ∃ t ∈ fam.threshold.comparisons, c.1 = t.1)
    (hwindow : ∃ Hwin : RateThreshold m,
      (∀ c ∈ Hwin.comparisons, ∃ t ∈ fam.threshold.comparisons, c.1 = t.1) ∧
      ∀ i u, Hwin.Ready (fam.test i).path u → (window i).Ready (fam.test i).path u)
    (htransitions : ∃ (Ht : RateThreshold m) (Kt : ℝ),
      (∀ c ∈ Ht.comparisons, ∃ t ∈ fam.threshold.comparisons, c.1 = t.1) ∧
      ∀ t ∈ R.transitions, ∃ V : UniformTransition (fam.weaken h htay) Out t Ht Kt,
        V.truncation = sourcePrefixTruncation (core H rm).tree t.sign t.band t.prefixValues t.budget) :
    ∃ D : DifferentiatedPacketBounds (fam.weaken h htay) Out,
      OutputBoundsSpec H rm h htay fam E Em window ready covers J (Hw := Hw) D := by
  classical
  obtain ⟨Hwin, hHwin, hwin⟩ := hwindow
  obtain ⟨Ht, Kt, hHt, htr⟩ := htransitions
  -- the least source precision of the members and the level of their cross losses
  let pm : ℝ := Finset.univ.fold min 1 fun e => (J.member e).sourcePrecision
  have hpm0 : 0 < pm :=
    (Finset.lt_fold_min _).mpr ⟨one_pos, fun e _ => (J.member e).sourcePrecision_positive⟩
  have hpmM (e) : pm ≤ (J.member e).sourcePrecision :=
    (Finset.fold_min_le _).mpr (Or.inr ⟨e, Finset.mem_univ e, le_rfl⟩)
  have keepFloor (r : ℝ) (pos : 0 < r) (one : r ≤ 1) (base : r ≤ J.context.sourcePrecision)
      (paid : ∀ e, r ≤ (J.member e).sourcePrecision) :
      r / 2 ≤ min (outputReserve J * pm) J.context.sourcePrecision := by
    have le : r ≤ pm := (Finset.le_fold_min _).mpr ⟨one, fun e _ => paid e⟩
    have half : 1 / 2 ≤ outputReserve J := by unfold outputReserve; linarith [maxReserve_pos J]
    refine le_min ?_ ((half_lt_self pos).le.trans base)
    calc
      _ = 1 / 2 * r := by ring
      _ ≤ _ := mul_le_mul half le pos.le (outputReserve_pos J).le
  have hlam0 := outputReserve_pos J
  have hlam1 := outputReserve_lt_one J
  have hX : 0 < (1 - outputReserve J) * pm := mul_pos (by linarith) hpm0
  have hp1 : 0 < min 1 pm := lt_min one_pos hpm0
  have hN : (0 : ℝ) < wordBound A R + 1 := by positivity
  obtain ⟨ε, hε, habs⟩ : ∃ ε : ℝ, 0 < ε ∧
      (wordBound A R : ℝ) * (ε / min 1 pm) ≤ (1 - outputReserve J) * pm := by
    refine ⟨(1 - outputReserve J) * pm / (wordBound A R + 1) * min 1 pm,
      mul_pos (div_pos hX hN) hp1, ?_⟩
    rw [mul_div_cancel_right₀ _ hp1.ne', mul_div_assoc', div_le_iff₀ hN]
    nlinarith
  obtain ⟨Hc, K', hK', hHc, hHcM, hcross⟩ := exists_member_cross_level J hε
  -- growth and columns at a threshold readying the zero prefixes, the windows and the members
  have hHb : ∀ c ∈ (listThreshold [Hw, Hwin, Hc]).comparisons,
      ∃ t ∈ fam.threshold.comparisons, c.1 = t.1 := by
    intro c hc
    obtain ⟨T, hT, hcT⟩ := exists_of_mem_listThreshold hc
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hT
    rcases hT with hT | hT | hT <;> rw [hT] at hcT
    · exact hHw c hcT
    · exact hHwin c hcT
    · exact hHc c hcT
  have hbW : ∀ i u, (listThreshold [Hw, Hwin, Hc]).Ready (fam.test i).path u →
      Hw.Ready (fam.test i).path u :=
    fun i u hu => ready_of_listThreshold (by simp) hu
  have hbwin : ∀ i u, (listThreshold [Hw, Hwin, Hc]).Ready (fam.test i).path u →
      (window i).Ready (fam.test i).path u :=
    fun i u hu => hwin i u (ready_of_listThreshold (by simp) hu)
  have hbM : ∀ e i u, (listThreshold [Hw, Hwin, Hc]).Ready (fam.test i).path u →
      (J.member e).threshold.Ready (fam.test i).path u :=
    fun e i u hu => ready_of_comparisons (hHcM e)
      (ready_of_listThreshold (L := [Hw, Hwin, Hc]) (by simp) hu)
  obtain ⟨Hg, Kg, hKg, hHg, hg⟩ := output_growth_exists H rm h hB htay hsrc fam E Em window ready
    covers (fun e => J.member e) W hwords hlift hHb hbW hbM hbwin
  obtain ⟨Hcol, Kcol, hKcol, hHcol, hcol⟩ := output_columns_exists H rm h hB htay fam E Em window
    ready covers J W hlift hHb hbW hbwin
  -- the coefficient constants of the requested raws
  choose Kc hKc0 hKc using fun x : Bool × PacketLabel m =>
    exists_coeffJetBound H W.ball x.1 x.2.1 x.2.2 (R.derivatives.sup List.length)
      (zero_le_one.trans W.jetBound_one)
  -- the constant
  have hsum : 0 ≤ ∑ e, (J.member e).constant :=
    Finset.sum_nonneg fun e _ => (J.member e).constant_positive.le
  have hprod : 0 ≤ (∑ e, (J.member e).constant) *
      Real.exp (constantBound A R (R.derivatives.sup List.length) Kc K') :=
    mul_nonneg hsum (Real.exp_pos _).le
  obtain ⟨Kout, hKg', hKcol', hKt', hpref, hKout⟩ : ∃ K : ℝ, Kg ≤ K ∧ Kcol ≤ K ∧ Kt ≤ K ∧
      J.context.constant + (∑ e, (J.member e).constant) *
        Real.exp (constantBound A R (R.derivatives.sup List.length) Kc K') ≤ K ∧ 0 < K := by
    have hc0 := J.context.constant_positive
    refine ⟨Kg + Kcol + |Kt| + (J.context.constant + (∑ e, (J.member e).constant) *
      Real.exp (constantBound A R (R.derivatives.sup List.length) Kc K')), ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [le_abs_self Kt, abs_nonneg Kt]
  have hKctx : J.context.constant ≤ Kout := by linarith
  -- the threshold
  have hexpr : ∀ c ∈ (listThreshold [J.context.threshold, Hg, Hcol, Ht, Hc, Hw, Hwin,
      J.commonThreshold]).comparisons, ∃ t ∈ fam.threshold.comparisons, c.1 = t.1 := by
    intro c hc
    obtain ⟨T, hT, hcT⟩ := exists_of_mem_listThreshold hc
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hT
    rcases hT with hT | hT | hT | hT | hT | hT | hT | hT <;> rw [hT] at hcT
    · exact J.context.threshold_expressions c hcT
    · exact hHg c hcT
    · exact hHcol c hcT
    · exact hHt c hcT
    · exact hHc c hcT
    · exact hHw c hcT
    · exact hHwin c hcT
    · exact J.common_expressions c hcT
  have hr : ∀ T ∈ [J.context.threshold, Hg, Hcol, Ht, Hc, Hw, Hwin, J.commonThreshold], ∀ i u,
      (listThreshold [J.context.threshold, Hg, Hcol, Ht, Hc, Hw, Hwin,
        J.commonThreshold]).Ready (fam.test i).path u → T.Ready (fam.test i).path u :=
    fun T hT i u hu => ready_of_listThreshold hT hu
  have hctx := hr J.context.threshold (by simp)
  have hrg := hr Hg (by simp)
  have hrcol := hr Hcol (by simp)
  have hrt := hr Ht (by simp)
  have hcommon := hr J.commonThreshold (by simp)
  have hsW := hr Hw (by simp)
  have hwinO : ∀ i u, (listThreshold [J.context.threshold, Hg, Hcol, Ht, Hc, Hw, Hwin,
      J.commonThreshold]).Ready (fam.test i).path u → (window i).Ready (fam.test i).path u :=
    fun i u hu => hwin i u (hr Hwin (by simp) i u hu)
  have hsM : ∀ e i u, (listThreshold [J.context.threshold, Hg, Hcol, Ht, Hc, Hw, Hwin,
      J.commonThreshold]).Ready (fam.test i).path u →
      (J.member e).threshold.Ready (fam.test i).path u :=
    fun e i u hu => ready_of_comparisons (hHcM e) (hr Hc (by simp) i u hu)
  have hcrossO := hcross (listThreshold [J.context.threshold, Hg, Hcol, Ht, Hc, Hw, Hwin,
    J.commonThreshold]) (fun c hc => mem_listThreshold (by simp) hc)
  -- growth, columns and transitions there
  have hgrowth : ∀ x ∈ requestedPairs R,
      RawGrowthAt H rm h htay fam E Em window ready covers x (listThreshold [J.context.threshold,
        Hg, Hcol, Ht, Hc, Hw, Hwin, J.commonThreshold]) Kout ∧
      SideGrowthAt H rm h htay fam E Em window ready covers x (listThreshold [J.context.threshold,
        Hg, Hcol, Ht, Hc, Hw, Hwin, J.commonThreshold]) Kout :=
    fun x hx => ⟨rawGrowthAt_mono H rm h htay fam E Em window ready covers x Hg _ Kg Kout hrg hKg'
      (hg x hx).1, sideGrowthAt_mono H rm h htay fam E Em window ready covers x Hg _ Kg Kout hrg
      hKg' (hg x hx).2⟩
  have hcolumns : ∀ x ∈ requestedPairs R, ColumnGrowthAt H rm h htay fam E Em window ready covers
      (∑ e, (J.member e).constant) x (listThreshold [J.context.threshold, Hg, Hcol, Ht, Hc, Hw,
        Hwin, J.commonThreshold]) Kout :=
    fun x hx => columnGrowthAt_mono H rm h htay fam E Em window ready covers _ x Hcol _ Kcol Kout
      hrcol hKcol' (hcol x hx)
  let htrans : ∀ t ∈ R.transitions, UniformTransition (fam.weaken h htay) Out t
      (listThreshold [J.context.threshold, Hg, Hcol, Ht, Hc, Hw, Hwin, J.commonThreshold]) Kout :=
    fun t ht => uniformTransition_raise (Classical.choose (htr t ht)) hrt hKt'
  -- the sources of the requested raws
  have hex := output_raw_sources H rm h hB htay hsrc fam E Em window ready covers J W hwords hlift
    hsW hsM hwinO hε.le hK' hcrossO hpm0 hpmM hKc0 hKc hlam0 hlam1.le habs
  -- the bounds
  let U := outputBounds H rm h hB htay hsrc fam E Em window ready covers J hwords hcollar hsafe
    hKout hexpr hctx hcommon hwinO hKctx hgrowth hcolumns htrans hpm0 hpmM hex hpref
  have hU : ∀ s : PacketSourceIndex U, OutputSourceOf H rm h htay fam E Em window ready covers J
      J.context (constantBound A R (R.derivatives.sup List.length) Kc K') (outputReserve J)
      s.member s.sign s.band s.atom s.term :=
    fun s => outputSources_sourceOf H rm h hB htay fam E Em window ready covers J J.context hctx _ _
      _ hex s.member s.sign s.band s.atom s.requested s.word s.word_requested s.direction s.index
  exact ⟨{ toUniformPacketBounds := U
           fixedSourceLossData := outputLossData H rm h hB htay fam E Em window ready covers J _ U hU
           sourceLossEvent := output_lossEvent H rm h hB htay hsrc fam E Em window ready covers J _ W
             hwords hlift hterm U hU hsW
           background_transition := outputBackgroundTransition H rm h hB htay fam E Em window ready
             covers J.context hctx hKctx
           background_label_transition := outputBackgroundLabelTransition H rm h hB htay fam E Em
             window ready covers J.context hctx hKctx
           differentiated_background_join := output_differentiated_background_join H rm h hB htay
             fam E Em window ready covers J.context hctx hKctx }, ⟨keepFloor, fun s => ⟨_, _, hU s⟩, fun i u hc hm =>
    output_safeColumn H rm h hB htay hsrc fam E Em window ready covers J hwords hcolumns hcommon hKctx hcollar i u hc hm,
    hctx, hcommon, hsM, hsW, hwinO, fun _ _ _ _ => rfl, fun t ht => Classical.choose_spec (htr t ht),
    fun _ _ _ _ _ _ => rfl⟩⟩

include hB hsrc J W hwords hlift hterm hcollar hsafe in
/-- **The differentiated bounds of the output.** On a controlled family whose frame and members
carry joint estimates, with the members' zero prefixes controlled on a window `Hw`, the windows of
the output readied by one threshold of the family and the output's transitions uniform at one
threshold and constant, the output has differentiated packet bounds. -/
theorem output_differentiatedBounds
    (hHw : ∀ c ∈ Hw.comparisons, ∃ t ∈ fam.threshold.comparisons, c.1 = t.1)
    (hwindow : ∃ Hwin : RateThreshold m,
      (∀ c ∈ Hwin.comparisons, ∃ t ∈ fam.threshold.comparisons, c.1 = t.1) ∧
      ∀ i u, Hwin.Ready (fam.test i).path u → (window i).Ready (fam.test i).path u)
    (htransitions : ∃ (Ht : RateThreshold m) (Kt : ℝ),
      (∀ c ∈ Ht.comparisons, ∃ t ∈ fam.threshold.comparisons, c.1 = t.1) ∧
      ∀ t ∈ R.transitions, ∃ V : UniformTransition (fam.weaken h htay) Out t Ht Kt,
        V.truncation = sourcePrefixTruncation (core H rm).tree t.sign t.band t.prefixValues t.budget) :
    Nonempty (DifferentiatedPacketBounds (fam.weaken h htay) Out) :=
  let ⟨D, _⟩ := output_differentiatedBounds_spec H rm h hB htay hsrc fam E Em window ready covers J W hwords hlift
    hterm hcollar hsafe hHw hwindow htransitions
  ⟨D⟩

end Bounds

#print axioms mem_listThreshold
#print axioms exists_of_mem_listThreshold
#print axioms ready_of_comparisons
#print axioms ready_of_listThreshold
#print axioms uniformTransition_raise
#print axioms outputBounds
#print axioms output_differentiatedBounds_spec
#print axioms output_differentiatedBounds

end Hilbert16.CleanRoom.PositiveAnalytic
