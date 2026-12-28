import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.SourceLossOperations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeKept
import Hilbert16.CleanRoom.Calculus.DerivativeMember
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsRead
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.IndependentDerivatives.Basic
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DerivFixedSourceData
import Hilbert16.IndependentDerivatives.EvalSpec
import Hilbert16.IndependentDerivatives.Pending.DerivBoundsTransport
import Hilbert16.IndependentDerivatives.Pending.FringeTail
import Hilbert16.IndependentDerivatives.RetainedTailHeld
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeSourceOrigins
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeWindow
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.IndependentDerivatives.SourceControls.TailTransport
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The estimates of the explicit derivative of a member

The explicit derivative of a member in one slot (`DerivativeRule.keptAtom`) is the core of `derivativeKept` with the
retained owning symbols of the slot. Its estimates at the overlay of a prepared request come from those of the member
(`DerivativeRule.keptEstimates`): the bounds of the derivative tail and of the fixed derivative sources give the bounds of
the derivative with the source truncations and the background cutoffs of the member, and its normalizations are those of
the member. The derivative retains the safe columns of the member.

The bounds of a scalar on the overlay of a prepared request transport the controlled losses of the operand
(`PreparedBoundsOutput.loss_transport`). When the scalar keeps the normalizations of the operand, they transport its cross
factors as well (`crossFactorTransport_of_boundsOutput`): at a point where the factors of the operand are bounded by a
nonnegative budget, the separate budget of the scales is added to it, and the losses are transported at the sum; a negative
budget leaves no word to bound. The join factors are transported by the same coefficient, the normalizations being those
of the operand, and the join costs being nonnegative on the rooms.
Source: `03-separation.tex:174–204`; `04-calculus.tex:305–310,407–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.OwningSymbols Hilbert16.PacketCalculus
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The factor bounds at a loss level hold at every larger budget. -/
theorem numericalLossFactorsAt_budget {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)} {U : UniformPacketBounds A E}
    {D : FixedSourceLossData A E U} {eta eta' c c' cost : ℝ} (budget : eta * cost + c ≤ eta' * cost + c') {i : ι}
    {sign : Bool} {j : Fin m} {z : ℂ} (h : NumericalLossFactorsAt U D eta c i sign j z cost) :
    NumericalLossFactorsAt U D eta' c' i sign j z cost := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨fun sign' α hα word hw hdom => (h1 sign' α hα word hw hdom).trans budget,
    fun sign' j' α l hl word hw hdem hdom => (h2 sign' j' α l hl word hw hdem hdom).trans budget,
    fun l word hw => (h3 l word hw).trans budget,
    fun r hr hb word hw => (h4 r hr hb word hw).trans budget⟩

/-- The factor bounds of a request without words hold at every level. -/
theorem numericalLossFactorsAt_of_noWords {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)} {U : UniformPacketBounds A E}
    {D : FixedSourceLossData A E U} (none : R.derivatives = ∅) (eta c : ℝ) (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (cost : ℝ) : NumericalLossFactorsAt U D eta c i sign j z cost := by
  refine ⟨fun _ _ _ word hw => ?_, fun _ _ _ _ _ word hw => ?_, fun _ word hw => ?_, fun _ _ _ word hw => ?_⟩ <;>
  · rw [none] at hw
    exact absurd hw (Finset.notMem_empty _)

/-- The later-band factors stay bounded under a bound which is larger at the points of the rooms. -/
theorem joinFactorsBoundedAt_onRooms {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)} {i : ι} {j : Fin m} {z : ℂ}
    {V V' : ℝ} (h : JoinFactorsBoundedAt A E i j z V)
    (larger : ∀ sign (l : Fin m), z ∈ ((A.test i).geometry.room sign l).domain → V ≤ V') :
    JoinFactorsBoundedAt A E i j z V' :=
  ⟨fun sign l α hjl hα word hw hz hd => (h.1 sign l α hjl hα word hw hz hd).trans (larger sign l hz),
    fun sign l α l' hjl hl word hw hz hd hdom => (h.2.1 sign l α l' hjl hl word hw hz hd hdom).trans (larger sign l hz),
    fun sign l l' hjl word hw hz => (h.2.2.1 sign l l' hjl word hw hz).trans (larger sign l hz),
    fun sign l l' hjl hll hz => (h.2.2.2 sign l l' hjl hll hz).trans (larger sign l hz)⟩

/-- On a room, every band's join cost is nonnegative: past the start of the rooms every rate is positive. -/
theorem joinCost_nonneg_of_room {W : PacketRequest m n k b} (T : PacketTest F n b W) (sign : Bool) (j l : Fin m)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) : 0 ≤ T.path.joinCost l z.re := by
  have hstart : (T.geometry.room sign j).start < z.re := hz.1
  have hlog := T.geometry.reference_positive sign j l z.re hstart
  have hrate := (T.geometry.real_rate_bounds sign j l z.re hstart).1
  have hrate_pos : 0 < T.path.rate l z.re :=
    lt_of_lt_of_le (div_pos (lt_trans zero_lt_one hlog) T.geometry.constant_positive) hrate
  exact (div_pos (Real.exp_pos _) hrate_pos).le

/-- The size of a scale is nonnegative. -/
theorem abs_add_logPlusNorm_nonneg (a : ℝ) (x : ℂ) : 0 ≤ |a| + logPlusNorm x :=
  add_nonneg (abs_nonneg a) (Real.log_nonneg (le_max_left _ _))

/-- Bounds of a scalar on the overlay of a request which transport the controlled losses of the operand and keep its
normalizations transport its cross factors. Source: `03-separation.tex:174–204`; `04-calculus.tex:305–310,407–429`. -/
theorem crossFactorTransport_of_boundsOutput {C Q : PacketCore Tag F n b} {S O : PacketRequest m n k b} {ι : Type}
    (h : S.Refines O) {A : ControlledPacketTests F b O ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {E' : ∀ i, PacketEvaluation Q ((A.weaken (PacketRequest.overlay_refines_right h) rfl).test i)}
    {B : DifferentiatedPacketBounds A E}
    {B' : DifferentiatedPacketBounds (A.weaken (PacketRequest.overlay_refines_right h) rfl) E'}
    (hm : 0 < m) (out : PreparedBoundsOutput B B')
    (normalization : ∀ i sign r (hr : r ∈ (S.overlay O).normalizations) word z,
      (B'.fixedSourceLossData.normalization i sign r hr).jet word z =
        (B.fixedSourceLossData.normalization i sign r hr).jet word z) :
    CrossFactorTransport B B' := by
  obtain ⟨κ, c0, hκ, hc0, losses, joins⟩ := out.loss_transport
  have ge : κ ≤ max κ 1 := le_max_left _ _
  have one : 1 ≤ max κ 1 := le_max_right _ _
  refine ⟨max κ 1, c0, zero_le_one.trans one, hc0, ?_, ?_⟩
  · intro eta c etaS cS heta hc hetaS hcS i sign j z cost room scale factors
    have slack : 0 ≤ etaS * cost + cS := (abs_add_logPlusNorm_nonneg _ _).trans (scale sign j j le_rfl room)
    by_cases nonneg : 0 ≤ eta * cost + c
    · have controlled : B.LossControlledAt (eta + etaS) (c + cS) i sign j z cost :=
        ⟨numericalLossFactorsAt_budget (by linarith) factors,
          fun sign' j' l hjl hz' => (scale sign' j' l hjl hz').trans (by linarith)⟩
      have moved := (losses (eta + etaS) (c + cS) (by linarith) (by linarith) i sign j z cost room controlled).1
      refine numericalLossFactorsAt_budget ?_ moved
      have total : 0 ≤ (eta + etaS) * cost + (c + cS) := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr ge) total]
    · have none : O.derivatives = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro word hw
        exact nonneg ((Real.log_nonneg (le_max_left _ _)).trans (factors.2.2.1 ⟨0, hm⟩ word hw))
      have words : S.derivatives = ∅ := Finset.subset_empty.mp (none ▸ h.2.2.1)
      exact numericalLossFactorsAt_of_noWords (R := S.overlay O) words _ _ i sign j z cost
  · intro eta c heta hc w i sign j z factors
    obtain ⟨current, later, rest⟩ := factors
    refine ⟨fun r hr hb word hw hz => ?_, fun r hr hl word hw hz => ?_,
      joinFactorsBoundedAt_onRooms (joins eta c heta hc i j z rest) fun sign' l hz => ?_⟩
    · rw [normalization]
      have hz' := (A.test i).weaken_collar_subset (PacketRequest.overlay_refines_right h) hz
      have cost := joinCost_nonneg_of_room (A.test i) sign j j hz'.1
      have bound := current r hr hb word (h.2.2.1 hw) hz'
      change _ ≤ w * (((A.test i).geometry.determination sign j).scale j z).re +
        max κ 1 * eta * (A.test i).path.joinCost j z.re + (max κ 1 * c + c0)
      nlinarith [mul_nonneg (sub_nonneg.mpr one) (add_nonneg (mul_nonneg heta cost) hc)]
    · rw [normalization]
      have hz' := (A.test i).weaken_domain_subset (PacketRequest.overlay_refines_right h) hz
      have cost := joinCost_nonneg_of_room (A.test i) sign r.band j hz'
      have bound := later r hr hl word (h.2.2.1 hw) hz'
      change _ ≤ max κ 1 * eta * (A.test i).path.joinCost j z.re + (max κ 1 * c + c0)
      nlinarith [mul_nonneg (sub_nonneg.mpr one) (add_nonneg (mul_nonneg heta cost) hc)]
    · have cost : 0 ≤ (A.test i).path.joinCost j z.re :=
        joinCost_nonneg_of_room ((A.weaken (PacketRequest.overlay_refines_right h) rfl).test i) sign' l j hz
      change κ * eta * (A.test i).path.joinCost j z.re + (κ * c + c0) ≤
        max κ 1 * eta * (A.test i).path.joinCost j z.re + (max κ 1 * c + c0)
      nlinarith [mul_nonneg (sub_nonneg.mpr ge) (add_nonneg (mul_nonneg heta cost) hc)]

/-- Prefix truncations of one tree with the same cutoff are equal: the terms are the children below the cutoff. -/
theorem PrefixTruncation.ext_cutoff {T : PacketTree m n b} {sign : Bool} {j : Fin m} {α : Space j.val} {M : ℝ}
    {τ τ' : PrefixTruncation T sign j α M} (h : τ.cutoff = τ'.cutoff) : τ = τ' := by
  obtain ⟨c, deeper, terms, exact⟩ := τ
  obtain ⟨c', deeper', terms', exact'⟩ := τ'
  dsimp only at h
  subst h
  obtain rfl : terms = terms' := Finset.ext fun a => (exact a).trans (exact' a).symm
  rfl

/-- Moving a truncation to an equal atlas keeps its cutoff. -/
theorem moveCut_cutoff {P P' : Fin m → PacketAtlas Tag F n b} (h : P = P') {l : Fin m} {sign : Bool} {j : Fin m}
    {B : ℝ} (τ : PrefixTruncation (P l).tree sign j 0 B) : (moveCut h τ).cutoff = τ.cutoff := by
  subst h
  rfl

namespace DerivativeRule

variable {C : PacketCore Tag F n b}

/-- A core has a first band, so the bands are not empty. -/
theorem bands_positive (P : FrameAtom C) : 0 < m :=
  Fin.pos P.core.firstBand

/-- The transports of the retained owning symbols of a slot. -/
theorem retainedSources (P : FrameAtom C) (law : Hilbert16.LocalElimination.ComplexDatumLaw P.core)
    (slot : ComplexDerivativeSlot (n + k)) : SymbolSources P.core (Calculation.symbols P.core law) slot :=
  fun q => Hilbert16.RetestCompatibility.DerivativePassive.retainedSymbols_sources P.core law.choose q slot

/-- The explicit construction of the derivative of a member with the retained owning symbols of the slot. -/
abbrev keptConstruction (P : FrameAtom C) (law : Hilbert16.LocalElimination.ComplexDatumLaw P.core)
    (slot : ComplexDerivativeSlot (n + k)) : DerivativeConstruction P.core (Calculation.symbols P.core law) slot :=
  derivativeKept P.core law.choose (bands_positive P) (Calculation.symbols P.core law) slot (retainedSources P law slot)
    (retainedSymbols_derivativeTailHeld P.core law.choose slot)

/-- The derivative of a member as the core of the explicit construction, on the frame of the member.
Source: `04-calculus.tex:95–109,356–402`. -/
def keptAtom (P : FrameAtom C) (law : Hilbert16.LocalElimination.ComplexDatumLaw P.core)
    (slot : ComplexDerivativeSlot (n + k)) : FrameAtom C :=
  ⟨(keptConstruction P law slot).core,
    (keptConstruction P law slot).restriction.backgroundAtlas.trans P.backgroundAtlas_frame,
    (keptConstruction P law slot).restriction.background.trans P.background_frame,
    (keptConstruction P law slot).restriction.logarithm.trans P.logarithm_frame,
    (keptConstruction P law slot).restriction.lift.trans P.realLift_frame,
    (keptConstruction P law slot).free_domain.trans P.freeDomain_frame⟩

/-- The derivative core selected from the given packet data, on the same frame. -/
def retainedStepAtom (P : FrameAtom C) (D : PacketData P.core)
    (slot : ComplexDerivativeSlot (n + k)) : FrameAtom C :=
  let construction := retainedKept (bands_positive P) P.core D slot
  ⟨construction.core, construction.restriction.backgroundAtlas.trans P.backgroundAtlas_frame,
    construction.restriction.background.trans P.background_frame,
    construction.restriction.logarithm.trans P.logarithm_frame,
    construction.restriction.lift.trans P.realLift_frame, construction.free_domain.trans P.freeDomain_frame⟩

/-- The columns of the explicit derivative grow, at a point past a threshold of the family, at most like those of the
member there, with another constant: the open part of its estimates. Source: `03-separation.tex:149–172`;
`04-calculus.tex:95–127,356–402`. -/
def KeptColumns (P : FrameAtom C) (law : Hilbert16.LocalElimination.ComplexDatumLaw P.core)
    (slot : ComplexDerivativeSlot (n + k)) : Prop :=
  ∀ {ι : Type} (R O : PacketRequest m n k b) (paid : ((keptConstruction P law slot).evaluationMap.prepare R).Refines O)
    (A : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation P.core (A.test i)) (c : ℝ)
    (_B : DifferentiatedPacketBounds A E),
    PacketLabelGrowth A E ((keptConstruction P law slot).evaluationMap.prepare R) c →
    (keptConstruction P law slot).evaluationMap.sideNeed R c ≤ R.minimumSideWeight →
    ∃ tail : RateThreshold m, (∀ d ∈ tail.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1) ∧
      ∀ c₁ : ℝ, ∃ c₂ : ℝ, ∀ i z, (A.test i).workingAnchor - O.backstep ≤ z.re → tail.Ready (A.test i).path z.re →
        ColumnGrowth O (E i) c₁ z →
        ColumnGrowth (R.overlay O) (preparedOverlayEvaluation (keptConstruction P law slot).evaluationMap.prepare
          (keptConstruction P law slot).evaluationMap.refines (keptConstruction P law slot).evaluationMap.evaluateOn paid
          (E i)) c₂ z

set_option maxHeartbeats 600000 in
/-- The estimates of the explicit derivative of a member at the overlay of a prepared request come from those of the
member: the bounds of the derivative from the bounds of its tail and of its fixed sources, with the source truncations,
the background cutoffs and the normalizations of the member, so with the cross factors transported; the cutoffs of the
member; and the growth and safe columns transported.
Source: `03-separation.tex:132–205`; `04-calculus.tex:95–127,288–354,356–402,407–489`. -/
theorem retainedKeptEstimates {P : FrameAtom C} {D : PacketData P.core}
    {slot : ComplexDerivativeSlot (n + k)} {ι : Type} (R O : PacketRequest m n k b)
    (paid : ((retainedKept (bands_positive P) P.core D slot).evaluationMap.prepare R).Refines O)
    (A : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation P.core (A.test i)) (c : ℝ)
    (B : DifferentiatedPacketBounds A E)
    (grows : PacketLabelGrowth A E ((retainedKept (bands_positive P) P.core D slot).evaluationMap.prepare R) c)
    (side : (retainedKept (bands_positive P) P.core D slot).evaluationMap.sideNeed R c ≤ R.minimumSideWeight) :
    ∃ (E' : ∀ i, PacketEvaluation (retainedStepAtom P D slot).core
        ((A.weaken (PacketRequest.overlay_refines_right
          (((retainedKept (bands_positive P) P.core D slot).evaluationMap.refines R).trans paid)) rfl).test i))
      (B' : DifferentiatedPacketBounds
        (A.weaken (PacketRequest.overlay_refines_right
          (((retainedKept (bands_positive P) P.core D slot).evaluationMap.refines R).trans paid)) rfl) E'),
      OperandOutput (P := P) (Z := retainedStepAtom P D slot) B B' ∧
      (∀ i c', (E' i).cutoffDomain c' ⊆ (E i).cutoffDomain (Equiv.cast (retainedKept (bands_positive P) P.core D slot).cutoffType c') ∧
        ∀ word z, z ∈ (E' i).cutoffDomain c' →
          ((E' i).cutoff c').jet word z =
            ((E i).cutoff (Equiv.cast (retainedKept (bands_positive P) P.core D slot).cutoffType c')).jet word z) ∧
      ∀ Q c'', Q.GrowthExtension R → PacketLabelGrowth A E ((retainedKept (bands_positive P) P.core D slot).evaluationMap.prepare Q) c'' →
        PacketLabelGrowth (A.weaken (PacketRequest.overlay_refines_right
          (((retainedKept (bands_positive P) P.core D slot).evaluationMap.refines R).trans paid)) rfl) E' Q
          ((retainedKept (bands_positive P) P.core D slot).evaluationMap.growthTransport Q c'') := by
  have hm := bands_positive P
  let symbols := retainedSymbols P.core D
  let hs := retainedSymbolSources P.core D slot
  have spec := (keptEvaluate_spec P.core D hm symbols slot hs).1
  obtain ⟨TB, W, _, _, hjoin, _, _, _⟩ := derivFixedSourceData_with_source_controls hm
    (derivativeFringeTail P.core D hm symbols slot hs)
    (fun R => keptTheta P.core D hm symbols slot hs
      (fringeTailSourceRequest (derivativeTail P.core D hm symbols slot hs).atlas R))
    (fringeTail_truncatedFactorTransport hm (derivativeTail P.core D hm symbols slot hs)
      (keptTheta P.core D hm symbols slot hs)
      (keptControls P.core D hm symbols slot hs))
    (keptStable P.core D hm symbols slot hs)
    (keptCore P.core D hm symbols slot hs) rfl rfl rfl rfl rfl
    (keptCore_cutoff P.core D hm symbols slot hs)
    (keptEvaluate P.core D hm symbols slot hs) spec
    (keptEvaluate_spec P.core D hm symbols slot hs).2.2.1
    (fringeTailCoreOf_spec hm (derivativeTail P.core D hm symbols slot hs)
      (keptTruncated P.core D hm symbols slot hs)).2 paid ι A E c B grows side
  obtain ⟨B', ⟨out, transitions, backgrounds⟩, hU, -, hfixed, -⟩ := derivBoundsTransport_retaining_fixedSourceData hm
    (derivativeFringeTail P.core D hm symbols slot hs)
    (keptCore P.core D hm symbols slot hs) rfl rfl rfl rfl rfl
    (keptCore_cutoff P.core D hm symbols slot hs)
    (keptEvaluate P.core D hm symbols slot hs) spec
    (keptEvaluate_spec P.core D hm symbols slot hs).2.2.1
    (keptStable P.core D hm symbols slot hs) paid ι A E B TB W hjoin
  have key : ∀ (U : UniformPacketBounds _ _) (Dd : FixedSourceLossData _ _ U), U = W.uniform → HEq Dd W.fixed →
      ∀ i sign r (hr : r ∈ (R.overlay O).normalizations) word z,
        (Dd.normalization i sign r hr).jet word z = (B.fixedSourceLossData.normalization i sign r hr).jet word z := by
    intro U Dd hU' hD
    subst hU'
    rw [eq_of_heq hD]
    exact W.normalization_jet
  refine ⟨_, B', {
      lift := fun i => spec.1 R O paid (A.test i) (E i)
      safe := out.safe_columns
      sources := out.sources
      joins := out.joins
      cross := crossFactorTransport_of_boundsOutput (((retainedKept hm P.core D slot).evaluationMap.refines R).trans paid)
        hm out (key B'.toUniformPacketBounds B'.fixedSourceLossData hU hfixed)
      transition := transitions
      background := fun l sign j t ht _ matchAt => PrefixTruncation.ext_cutoff
        ((backgrounds l sign j t ht matchAt).trans (moveCut_cutoff (sameAtlas P (retainedStepAtom P D slot)) _).symm) },
    fun i c' => ⟨(spec.2.2.2.2 R O paid (A.test i) (E i) c').1.subset,
      fun word z _ => (spec.2.2.2.2 R O paid (A.test i) (E i) c').2 word z⟩,
    fun Q c'' extension grown => (retainedKept hm P.core D slot).evaluationMap.growthOfBase ι R O paid A E Q c''
      extension grown⟩

/-- The estimates of the explicit derivative of a member selected by the datum law. -/
theorem keptEstimates {P : FrameAtom C} {law : Hilbert16.LocalElimination.ComplexDatumLaw P.core}
    {slot : ComplexDerivativeSlot (n + k)} {ι : Type} (R O : PacketRequest m n k b)
    (paid : ((keptConstruction P law slot).evaluationMap.prepare R).Refines O)
    (A : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation P.core (A.test i)) (c : ℝ)
    (B : DifferentiatedPacketBounds A E)
    (grows : PacketLabelGrowth A E ((keptConstruction P law slot).evaluationMap.prepare R) c)
    (side : (keptConstruction P law slot).evaluationMap.sideNeed R c ≤ R.minimumSideWeight) :
    ∃ (E' : ∀ i, PacketEvaluation (keptAtom P law slot).core
        ((A.weaken (PacketRequest.overlay_refines_right
          (((keptConstruction P law slot).evaluationMap.refines R).trans paid)) rfl).test i))
      (B' : DifferentiatedPacketBounds
        (A.weaken (PacketRequest.overlay_refines_right
          (((keptConstruction P law slot).evaluationMap.refines R).trans paid)) rfl) E'),
      OperandOutput (P := P) (Z := keptAtom P law slot) B B' ∧
      (∀ i c', (E' i).cutoffDomain c' ⊆ (E i).cutoffDomain (Equiv.cast (keptConstruction P law slot).cutoffType c') ∧
        ∀ word z, z ∈ (E' i).cutoffDomain c' →
          ((E' i).cutoff c').jet word z =
            ((E i).cutoff (Equiv.cast (keptConstruction P law slot).cutoffType c')).jet word z) ∧
      ∀ Q c'', Q.GrowthExtension R → PacketLabelGrowth A E ((keptConstruction P law slot).evaluationMap.prepare Q) c'' →
        PacketLabelGrowth (A.weaken (PacketRequest.overlay_refines_right
          (((keptConstruction P law slot).evaluationMap.refines R).trans paid)) rfl) E' Q
          ((keptConstruction P law slot).evaluationMap.growthTransport Q c'') := by
  obtain ⟨evaluation, estimates, reads⟩ := retainedKeptEstimates (P := P) (D := law.choose)
    (slot := slot) R O paid A E c B grows side
  exact ⟨evaluation, estimates, reads⟩

end DerivativeRule

#print axioms crossFactorTransport_of_boundsOutput
#print axioms DerivativeRule.retainedKeptEstimates
#print axioms DerivativeRule.keptEstimates

end Hilbert16.CleanRoom.JointGrowth
