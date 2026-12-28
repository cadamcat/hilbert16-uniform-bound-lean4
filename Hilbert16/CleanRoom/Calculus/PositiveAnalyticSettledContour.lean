import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CutoffFactorControl
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAskedGrowth
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.RequestRooms.AngularRooms
/-! # List replies at settled analytic contours -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

abbrev settledControls (R : PacketRequest m n k b) (side : ℝ)
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) :=
  capAngles (R.raiseSideWeight side) cap positive

/-- A later settlement at the same backstep and with the same finite
request before the ceiling is a side raise and a cap on free angles.
The angles at the selected joins are already fixed by the extension.
Source: `03-separation.tex:91–112,142–147,191–205` and
`04-calculus.tex:34–77,494–537`. -/
theorem settledControls_eq_of_later {W : PacketRequest m n k b}
    (same : R.SameBeforeCeiling W) (later : LaterRequestExtension R W)
    (backstep : W.backstep = R.backstep) :
    settledControls R W.minimumSideWeight W.maximumJoinEpsilon W.maximumJoinEpsilon_positive = W := by
  have controls := (refines_iff.mp later.1).1
  have side : max R.minimumSideWeight W.minimumSideWeight = W.minimumSideWeight := max_eq_right controls.side
  have angles : (settledControls R W.minimumSideWeight W.maximumJoinEpsilon
      W.maximumJoinEpsilon_positive).maximumJoinEpsilon = W.maximumJoinEpsilon := by
    funext j
    change (if j ∈ R.retainedJoins then R.maximumJoinEpsilon j
      else min (R.maximumJoinEpsilon j) (W.maximumJoinEpsilon j)) = W.maximumJoinEpsilon j
    split_ifs with held
    · exact le_antisymm (later.2.1 j held) (controls.angle j)
    · exact min_eq_right (controls.angle j)
  obtain ⟨labels, joins, uses, words, transitions, normalizations, jet, taylor, buffers, safe, collar, ordinary, named⟩ := same
  cases R
  cases W
  dsimp only [settledControls, capAngles, PacketRequest.raiseSideWeight] at side angles ⊢
  dsimp only at labels joins uses words transitions normalizations jet taylor buffers safe collar ordinary named backstep
  subst labels joins uses words transitions normalizations jet taylor buffers safe collar ordinary named backstep
  congr 1

#print axioms settledControls_eq_of_later

variable {side : ℝ} {cap : Fin m → ℝ} {positive : ∀ j, 0 < cap j}

/-- Reading a test at weaker contour guards keeps its entire angular
geometry and ordinary test, including the original start.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:34–77`. -/
def originalContourTest (T : PacketTest F n b (settledControls R side cap positive)) : PacketTest F n b R :=
  { T with
    side_weight_guard := (le_max_left R.minimumSideWeight side).trans T.side_weight_guard
    join_epsilon_guard := fun j => (T.join_epsilon_guard j).trans (capAngles_le _ cap positive j) }

/-- Forget only the strengthened side and free-angle guards of a family. -/
def originalContourFamily (A : ControlledPacketTests F b (settledControls R side cap positive) ι) :
    ControlledPacketTests F b R ι :=
  { A with test := fun i => originalContourTest (A.test i) }

private def originalContourSeed {T : PacketTest F n b (settledControls R side cap positive)}
    (E : PacketFlagEvaluation C T) : PacketFlagEvaluation C (originalContourTest T) :=
  { E with }

private def settledContourEvaluation {T : PacketTest F n b (settledControls R side cap positive)}
    (E : PacketEvaluation C (originalContourTest T)) : PacketEvaluation C T :=
  { E with }

/-- Copy the bounds of the old request to the same tests under the
settled contour guards. This keeps the original safe columns, finite
truncations, differentiated remainders and source decomposition.
Source: `03-separation.tex:91–112,142–147,191–205` and
`04-calculus.tex:34–77,95–158,407–429`. -/
def settledContourUniform {A : ControlledPacketTests F b (settledControls R side cap positive) ι}
    {E : ∀ i, PacketEvaluation C ((originalContourFamily A).test i)}
    (B : UniformPacketBounds (originalContourFamily A) E) :
    UniformPacketBounds A (fun i => settledContourEvaluation (positive := positive) (T := A.test i) (E i)) :=
  { B with
    safe_columns := fun i a start ready => (B.safe_columns i a start ready).imp fun _ h => ⟨h.1, { h.2 with }⟩
    transition := fun t ht =>
      { B.transition t ht with evaluation := fun i => { (B.transition t ht).evaluation i with } }
    sources := fun i sign j a ha word hw direction =>
      let D := B.sources i sign j a ha word hw direction
      { D with source := fun q => { D.source q with } } }

#print axioms settledContourUniform

private def originalContourSource {A : ControlledPacketTests F b (settledControls R side cap positive) ι}
    {E : ∀ i, PacketEvaluation C ((originalContourFamily A).test i)}
    (U : UniformPacketBounds (originalContourFamily A) E)
    (s : PacketSourceIndex (settledContourUniform (A := A) U)) : PacketSourceIndex U :=
  { s with }

private def settledContourFixed {A : ControlledPacketTests F b (settledControls R side cap positive) ι}
    {E : ∀ i, PacketEvaluation C ((originalContourFamily A).test i)}
    {U : UniformPacketBounds (originalContourFamily A) E}
    (D : FixedSourceLossData (originalContourFamily A) E U) :
    FixedSourceLossData A (fun i => settledContourEvaluation (positive := positive) (T := A.test i) (E i))
      (settledContourUniform (A := A) U) :=
  { D with
    normalization := fun i sign r hr => { D.normalization i sign r hr with }
    join_precision_room := fun s => D.join_precision_room (originalContourSource (A := A) U s) }

private theorem settledContourNumerical {A : ControlledPacketTests F b (settledControls R side cap positive) ι}
    {E : ∀ i, PacketEvaluation C ((originalContourFamily A).test i)}
    {U : UniformPacketBounds (originalContourFamily A) E}
    {D : FixedSourceLossData (originalContourFamily A) E U} {ε K : ℝ} {H : RateThreshold m}
    (B : NumericalSourceLossBounds (originalContourFamily A) E U D ε K H) :
    NumericalSourceLossBounds A (fun i => settledContourEvaluation (positive := positive) (T := A.test i) (E i))
      (settledContourUniform (A := A) U) (settledContourFixed (A := A) D) ε K H := by
  let old := originalContourSource (A := A) U
  exact {
    cost_large := fun s => B.cost_large (old s)
    cutoff_raw_loss := fun s => B.cutoff_raw_loss (old s)
    cutoff_background_raw_loss := fun s => B.cutoff_background_raw_loss (old s)
    cutoff_background_loss := fun s => B.cutoff_background_loss (old s)
    cutoff_rule_loss := fun s => B.cutoff_rule_loss (old s)
    cutoff_normalization_loss := fun s => B.cutoff_normalization_loss (old s)
    cutoff_scale_loss := fun s => B.cutoff_scale_loss (old s)
    join_normalization_loss := fun s => B.join_normalization_loss (old s)
    later_join_normalization_loss := fun s => B.later_join_normalization_loss (old s)
    join_factor_loss := fun s => B.join_factor_loss (old s) }

private theorem settledContourLossEvent {A : ControlledPacketTests F b (settledControls R side cap positive) ι}
    {E : ∀ i, PacketEvaluation C ((originalContourFamily A).test i)}
    {U : UniformPacketBounds (originalContourFamily A) E}
    {D : FixedSourceLossData (originalContourFamily A) E U}
    (h : FixedSourceLossEvent (originalContourFamily A) E U D) :
    FixedSourceLossEvent A (fun i => settledContourEvaluation (positive := positive) (T := A.test i) (E i))
      (settledContourUniform (A := A) U) (settledContourFixed (A := A) D) := by
  intro ε positiveLoss
  obtain ⟨K₀, H₀, comparisons, tail⟩ := h ε positiveLoss
  refine ⟨K₀, H₀, comparisons, fun K H hK hH => ?_⟩
  obtain ⟨nonnegative, bounds⟩ := tail K H hK hH
  exact ⟨nonnegative, fun included => settledContourNumerical (A := A) (bounds included)⟩

/-- The original normalization jets, numerical loss event and background
transitions are valid at the settled contour guards on the same tests.
Source: `03-separation.tex:91–112,142–147,191–205` and
`04-calculus.tex:34–77,95–158,407–429`. -/
def settledContourDifferentiated {A : ControlledPacketTests F b (settledControls R side cap positive) ι}
    {E : ∀ i, PacketEvaluation C ((originalContourFamily A).test i)}
    (B : DifferentiatedPacketBounds (originalContourFamily A) E) :
    DifferentiatedPacketBounds A (fun i => settledContourEvaluation (positive := positive) (T := A.test i) (E i)) where
  toUniformPacketBounds := settledContourUniform (A := A) B.toUniformPacketBounds
  fixedSourceLossData := settledContourFixed (A := A) B.fixedSourceLossData
  sourceLossEvent := settledContourLossEvent (A := A) B.sourceLossEvent
  background_transition l sign j t ht matchAt :=
    let U := B.background_transition l sign j t ht matchAt
    { U with evaluation := fun i => { U.evaluation i with } }
  background_label_transition l sign j α t ht nonzero requested :=
    let U := B.background_label_transition l sign j α t ht nonzero requested
    { U with evaluation := fun i => { U.evaluation i with } }
  differentiated_background_join := B.differentiated_background_join

#print axioms settledContourDifferentiated

abbrev settledListRequest (W : ListRequest m n k v b) (side : ℝ) (cap : Fin m → ℝ)
    (positive : ∀ j, 0 < cap j) : ListRequest m n k v b :=
  ⟨settledControls W.controls side cap positive, W.items⟩

/-- Settling the side and free angles extends the old finite request at
the original cut, with its held angles and transition demands.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:34–77`. -/
theorem settledContour_later (R : PacketRequest m n k b) (side : ℝ) (cap : Fin m → ℝ)
    (positive : ∀ j, 0 < cap j) : LaterRequestExtension R (settledControls R side cap positive) := by
  obtain ⟨controls, demands⟩ := pays_iff.mp (pays_capAngles R side cap positive)
  refine later_iff.mpr ⟨⟨controls, fun j held => ?_⟩,
    ⟨demands, fun r present fresh => (fresh present).elim, fun _ present _ => present⟩⟩
  exact (capAngles_joined (R.raiseSideWeight side) cap positive held).ge

/-- A later working request which pays the settled parent extends that
parent. Its held angles and finite demands are those of the original
parent.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:34–77`. -/
theorem laterExtension_fromSettledContour {W : PacketRequest m n k b}
    (later : LaterRequestExtension R W)
    (paid : PaysFiniteRequest (settledControls R side cap positive) W) :
    LaterRequestExtension (settledControls R side cap positive) W := by
  obtain ⟨controls, demands⟩ := pays_iff.mp paid
  obtain ⟨original, kept⟩ := later_iff.mp later
  have settled := (refines_iff.mp (settledContour_later R side cap positive).1).1
  exact later_iff.mpr ⟨⟨controls, fun j held => (settled.angle j).trans (original.ceilings j held)⟩,
    ⟨demands, kept.new_normalizations, kept.joined⟩⟩

#print axioms laterExtension_fromSettledContour

/-- Retype the chosen finite truncations at the same demands with settled
contour guards. Their terms and all the background truncations are kept. -/
def settledContourCuts {K : PacketCore Tag F n b} (cuts : WorkingCuts K R) :
    WorkingCuts K (settledControls R side cap positive) :=
  { cuts with }

/-- The old coefficient, background and named-domain fits are read at
the settled guards on their original ordinary room.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:46–77,141–158`. -/
theorem settledContourFits {K : PacketCore Tag F n b}
    (fit : FitsAll K R.ordinary R ∧ BackgroundRoomFits K (PacketRequest.empty R.ordinary) R ∧ RoomInRequirements R) :
    let O := settledControls R side cap positive
    FitsAll K O.ordinary O ∧ BackgroundRoomFits K (PacketRequest.empty O.ordinary) O ∧ RoomInRequirements O :=
  fit

/-- The settled working request of a selected old answer keeps the
canonical choices of its members and all their ordinary fits. -/
theorem ListAnswers.fits_atSettledContour {V : ServedChart C} {L : Fin v → FrameAtom C}
    {G : Fin v → PacketRequest m n k b → ℝ} (S : ListAnswers V L G)
    (a : S.Answer) (e : Fin v) (on : S.On a {e}) (side : ℝ) (cap : Fin m → ℝ)
    (positive : ∀ j, 0 < cap j) :
    let O := settledListRequest (S.working a) side cap positive
    let cuts : WorkingCuts (L e).core (O.member e) :=
      settledContourCuts (side := side) (positive := positive) (S.cuts a e on)
    LaterRequestExtension ((S.working a).member e) (O.member e) ∧
      (∀ t ht, (cuts.truncation t ht).terms =
        (sourcePrefixTruncation (L e).core.tree t.sign t.band t.prefixValues t.budget).terms) ∧
      FitsAll (L e).core O.controls.ordinary (O.member e) ∧
      BackgroundRoomFits (L e).core (PacketRequest.empty O.controls.ordinary) (O.member e) ∧
      RoomInRequirements (O.member e) :=
  ⟨settledContour_later ((S.working a).member e) side cap positive, S.cuts_canonical a e on,
    settledContourFits (side := side) (positive := positive) (S.fits a e on)⟩

#print axioms ListAnswers.fits_atSettledContour

private theorem settledContourGrowth {A : ControlledPacketTests F b (settledControls R side cap positive) ι}
    {E : ∀ i, PacketEvaluation C ((originalContourFamily A).test i)}
    {Q : PacketRequest m n k b} {G : PacketRequest m n k b → ℝ}
    (shape : ∀ P Q, P.SameGrowthShape Q → G P = G Q)
    (growth : ∀ P, P.Refines R → PacketLabelGrowth (originalContourFamily A) E P (G P))
    (items : DemandsIn Q R) :
    PacketLabelGrowth A (fun i => settledContourEvaluation (positive := positive) (T := A.test i) (E i)) Q (G Q) := by
  obtain ⟨H, comparison, estimates⟩ := labelGrowth_of_asked shape growth items.labels items.uses items.words items.transitions
  exact ⟨H, comparison, { estimates with }⟩

/-- The selected old list reply pays the label growth at the settled
contour guards on the identical path and angular geometry. The growth
constant depends on the finite shape of the new ask.
Source: `03-separation.tex:91–112,142–147,191–205` and
`04-calculus.tex:34–77,95–158,288–304`. -/
theorem listReply_growth_atSettledContour (W : ListRequest m n k v b) {L : Fin v → FrameAtom C}
    (A : ControlledPacketTests F b (settledControls W.controls side cap positive) ι)
    (cuts : ∀ e, WorkingCuts (L e).core (W.member e))
    (seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i))
    (G : Fin v → PacketRequest m n k b → ℝ)
    (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q)
    (good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k)))
    (reply : ListReply W (originalContourFamily A) L cuts (fun e i =>
      originalContourSeed (R := W.member e) (positive := positive)
        (T := (A.withItems (W.items e)).test i) (seed e i)) G good) :
    ∃ J : OwnEstimates W (originalContourFamily A) L,
      ∀ e Q, Q.Refines ((settledListRequest W side cap positive).member e) →
        PacketLabelGrowth (A.withItems (W.items e)) (fun i =>
          settledContourEvaluation (R := W.member e) (positive := positive)
            (T := (A.withItems (W.items e)).test i) (J.evaluation e i))
          Q (G e Q) := by
  obtain ⟨J, _, _, _, _, growth, _⟩ := reply
  refine ⟨J, ?_⟩
  intro e Q paid
  have d := demands_of_member (refines_iff.mp paid).2
  exact settledContourGrowth (R := W.member e) (A := A.withItems (W.items e)) (shape e) (growth e)
    ⟨d.labels, d.words, d.uses, d.transitions, d.normalizations, d.named⟩

#print axioms listReply_growth_atSettledContour

private def settledContourOwn {W : ListRequest m n k v b} {L : Fin v → FrameAtom C}
    {A : ControlledPacketTests F b (settledControls W.controls side cap positive) ι}
    (J : OwnEstimates W (originalContourFamily A) L) :
    OwnEstimates (settledListRequest W side cap positive) A L := by
  let B (e : Fin v) := settledContourDifferentiated (R := W.member e) (positive := positive)
    (A := A.withItems (W.items e)) (J.bounds e)
  let old (e : Fin v) (s : PacketSourceIndex (B e).toUniformPacketBounds) :=
    originalContourSource (R := W.member e) (positive := positive) (A := A.withItems (W.items e))
      (J.bounds e).toUniformPacketBounds s
  refine {
    J with
    evaluation := fun e i => settledContourEvaluation (R := W.member e) (positive := positive)
      (T := (A.withItems (W.items e)).test i) (J.evaluation e i)
    bounds := B
    join_room := fun e s => J.join_room e (old e s)
    own_losses := ?_
    cross_losses := ?_
    safe_columns := fun i a start ready => (J.safe_columns i a start ready).imp fun _ h =>
      ⟨h.1, fun e => { h.2 e with }⟩
    cutoff_sources := fun e s => J.cutoff_sources e (old e s) }
  · intro e ε positiveLoss
    obtain ⟨K, H, nonnegative, far, losses⟩ := J.own_losses e ε positiveLoss
    exact ⟨K, H, nonnegative, far, settledContourNumerical (R := W.member e) (positive := positive)
      (A := A.withItems (W.items e)) losses⟩
  · intro ε positiveLoss
    obtain ⟨c, H, nonnegative, far, losses⟩ := J.cross_losses ε positiveLoss
    exact ⟨c, H, nonnegative, far, fun e e' s => losses e e' (old e' s)⟩

/-- The selected good-window width also serves the settled contour.
The request uses the old cuts, retained angles and backstep, and the
family uses the same tests and seed evaluations.
Source: `03-separation.tex:91–112,142–147,191–205` and
`04-calculus.tex:34–77,95–158,407–429`. -/
theorem listReplyWithinAt_atSettledContour (W : ListRequest m n k v b) {L : Fin v → FrameAtom C}
    (A : ControlledPacketTests F b (settledControls W.controls side cap positive) ι)
    (cuts : ∀ e, WorkingCuts (L e).core (W.member e))
    (seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i))
    (G : Fin v → PacketRequest m n k b → ℝ)
    (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q)
    (good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k)))
    {width : ℝ} {J : OwnEstimates W (originalContourFamily A) L}
    (reply : ListReplyWithinAt W (originalContourFamily A) L cuts (fun e i =>
      originalContourSeed (R := W.member e) (positive := positive)
        (T := (A.withItems (W.items e)).test i) (seed e i)) G good width J) :
    ListReplyWithinAt (settledListRequest W side cap positive) A L (fun e => { cuts e with }) seed G good width
      (settledContourOwn (A := A) J) := by
  obtain ⟨lifts, cutoffs, transitions, backgrounds, growth, far, common, ready, safe⟩ := reply
  refine ⟨lifts, cutoffs, transitions, backgrounds, ?_, far, common, ready, ?_⟩
  · intro e Q paid
    have d := demands_of_member (refines_iff.mp paid).2
    exact settledContourGrowth (R := W.member e) (A := A.withItems (W.items e)) (shape e) (growth e)
      ⟨d.labels, d.words, d.uses, d.transitions, d.normalizations, d.named⟩
  · intro e i u start atTarget windows
    exact { safe e i u start atTarget { windows with } with }

#print axioms listReplyWithinAt_atSettledContour

theorem listReplyWithin_atSettledContour (W : ListRequest m n k v b) {L : Fin v → FrameAtom C}
    (A : ControlledPacketTests F b (settledControls W.controls side cap positive) ι)
    (cuts : ∀ e, WorkingCuts (L e).core (W.member e))
    (seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i))
    (G : Fin v → PacketRequest m n k b → ℝ)
    (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q)
    (good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k)))
    {width : ℝ}
    (reply : ListReplyWithin W (originalContourFamily A) L cuts (fun e i =>
      originalContourSeed (R := W.member e) (positive := positive)
        (T := (A.withItems (W.items e)).test i) (seed e i)) G good width) :
    ListReplyWithin (settledListRequest W side cap positive) A L (fun e => { cuts e with }) seed G good width := by
  obtain ⟨J, within⟩ := reply
  exact ⟨settledContourOwn (A := A) J, listReplyWithinAt_atSettledContour W A cuts seed G shape good within⟩

/-- Read the old list's full response at the settled contour guards. The
new request uses the old cuts, retained angles and backstep, and the
family uses the same tests and seed evaluations.
Source: `03-separation.tex:91–112,142–147,191–205` and
`04-calculus.tex:34–77,95–158,407–429`. -/
theorem listReply_atSettledContour (W : ListRequest m n k v b) {L : Fin v → FrameAtom C}
    (A : ControlledPacketTests F b (settledControls W.controls side cap positive) ι)
    (cuts : ∀ e, WorkingCuts (L e).core (W.member e))
    (seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i))
    (G : Fin v → PacketRequest m n k b → ℝ)
    (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q)
    (good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k)))
    (reply : ListReply W (originalContourFamily A) L cuts (fun e i =>
      originalContourSeed (R := W.member e) (positive := positive)
        (T := (A.withItems (W.items e)).test i) (seed e i)) G good) :
    ListReply (settledListRequest W side cap positive) A L (fun e => { cuts e with }) seed G good :=
  listReplyWithin_atSettledContour W A cuts seed G shape good
    (width := W.controls.safeIntervalLength) reply

#print axioms listReplyWithin_atSettledContour
#print axioms listReply_atSettledContour

private theorem refinesWithBackstep (R : PacketRequest m n k b) {back : ℝ} (longer : R.backstep ≤ back) :
    R.Refines (R.withBackstep back longer) :=
  ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
    fun _ h => h, subset_rfl, le_rfl, le_rfl, longer, subset_rfl, subset_rfl, fun _ h => h⟩

/-- Forgetting contour guards and cutting back an admitted family
produce the same reading tests in either order.
Source: `04-calculus.tex:34–77,795–855`. -/
theorem originalContourFamily_weakenBackstep {back : ℝ} (longer : R.backstep ≤ back)
    (A : ControlledPacketTests F b ((settledControls R side cap positive).withBackstep back longer) ι) :
    originalContourFamily (R := R) (side := side) (positive := positive)
        (A.weaken (refinesWithBackstep (settledControls R side cap positive) longer) rfl) =
      (originalContourFamily (R := R.withBackstep back longer) (side := side) (positive := positive) A).weaken
        (refinesWithBackstep R longer) rfl := rfl

#print axioms originalContourFamily_weakenBackstep

/-- Read the old reply at the same good-window width on the literal
restriction of the admitted family, preserving both cuts.
Source: `03-separation.tex:91–112,142–147,191–205` and
`04-calculus.tex:34–77,95–158,407–429,795–855`. -/
theorem listReplyWithin_atSettledContour_fromAdmission (V : ServedChart C)
    (W : ListRequest m n k v b) (L : Fin v → FrameAtom C)
    (G : Fin v → PacketRequest m n k b → ℝ)
    (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q)
    (cuts : ∀ e, WorkingCuts (L e).core (W.member e))
    (good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k)))
    {back : ℝ} (longer : W.controls.backstep ≤ back) {width : ℝ}
    (reply : ∀ (old : ControlledPacketTests F b (W.controls.withBackstep back longer) ι),
      old.InAngularRooms → V.carrier.Carries old →
      let reading := old.weaken (refinesWithBackstep W.controls longer) rfl
      ∀ seed : ∀ e i, PacketFlagEvaluation (L e).core ((reading.withItems (W.items e)).test i),
        (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ListReplyWithin W reading L cuts seed G good width)
    (reference : ControlledPacketTests F b ((settledControls W.controls side cap positive).withBackstep back longer) ι)
    (rooms : reference.InAngularRooms) (carried : V.carrier.Carries reference) :
    let O := settledControls W.controls side cap positive
    let reading := reference.weaken (refinesWithBackstep O longer) rfl
    ∀ seed : ∀ e i, PacketFlagEvaluation (L e).core ((reading.withItems (W.items e)).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) →
      ListReplyWithin (settledListRequest W side cap positive) reading L (fun e => { cuts e with }) seed G good width := by
  intro O reading seed lifts
  let old := originalContourFamily (R := W.controls.withBackstep back longer) (positive := positive) reference
  have oldRooms : old.InAngularRooms := by
    obtain ⟨p, weight, h⟩ := rooms
    exact ⟨p, (le_max_left _ _).trans weight, h⟩
  have oldCarried : V.carrier.Carries old :=
    ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  exact listReplyWithin_atSettledContour W reading cuts seed G shape good
    (reply old oldRooms oldCarried (fun e i =>
      originalContourSeed (R := W.member e) (positive := positive)
        (T := (reading.withItems (W.items e)).test i) (seed e i)) lifts)

/-- Read the old reply on the literal restriction of the same admitted
family. Settling the contour guards does not alter either cut.
Source: `03-separation.tex:91–112,142–147,191–205` and
`04-calculus.tex:34–77,95–158,407–429,795–855`. -/
theorem listReply_atSettledContour_fromAdmission (V : ServedChart C)
    (W : ListRequest m n k v b) (L : Fin v → FrameAtom C)
    (G : Fin v → PacketRequest m n k b → ℝ)
    (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q)
    (cuts : ∀ e, WorkingCuts (L e).core (W.member e))
    (good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k)))
    {back : ℝ} (longer : W.controls.backstep ≤ back)
    (reply : ∀ (old : ControlledPacketTests F b (W.controls.withBackstep back longer) ι),
      old.InAngularRooms → V.carrier.Carries old →
      let reading := old.weaken (refinesWithBackstep W.controls longer) rfl
      ∀ seed : ∀ e i, PacketFlagEvaluation (L e).core ((reading.withItems (W.items e)).test i),
        (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ListReply W reading L cuts seed G good)
    (reference : ControlledPacketTests F b ((settledControls W.controls side cap positive).withBackstep back longer) ι)
    (rooms : reference.InAngularRooms) (carried : V.carrier.Carries reference) :
    let O := settledControls W.controls side cap positive
    let reading := reference.weaken (refinesWithBackstep O longer) rfl
    ∀ seed : ∀ e i, PacketFlagEvaluation (L e).core ((reading.withItems (W.items e)).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) →
      ListReply (settledListRequest W side cap positive) reading L (fun e => { cuts e with }) seed G good :=
  listReplyWithin_atSettledContour_fromAdmission V W L G shape cuts good longer
    (width := W.controls.safeIntervalLength) reply reference rooms carried

#print axioms listReplyWithin_atSettledContour_fromAdmission
#print axioms listReply_atSettledContour_fromAdmission

/-- Read a selected old answer at the settled contour guards using its
original response, cuts, and real good sets. The answer's reading cut
is the cut of both requests.
Source: `03-separation.tex:91–112,142–147,191–205` and
`04-calculus.tex:34–77,95–158,407–429`. -/
theorem ListAnswers.reply_atSettledContour {V : ServedChart C} {L : Fin v → FrameAtom C}
    {G : Fin v → PacketRequest m n k b → ℝ} (S : ListAnswers V L G)
    (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q)
    (a : S.Answer) {u : ℕ} (index : Fin (u + 1) → Fin v) (on : S.On a (range index))
    (A : ControlledPacketTests F b (settledControls (S.working a).controls side cap positive) ι)
    (rooms : A.InAngularRooms) (carried : V.carrier.Carries A)
    (seed : ∀ e i, PacketFlagEvaluation (L (index e)).core ((A.withItems ((S.working a).items (index e))).test i))
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift) (δ : ℝ) (positiveδ : 0 < δ) :
    ListReply (settledListRequest ((S.working a).select index) side cap positive) A (fun e => L (index e))
      (fun e => { S.cuts a (index e) (S.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on) with })
      seed (fun e => G (index e)) (fun _ => (S.good a).sets δ) := by
  let old := originalContourFamily (positive := positive) A
  have oldRooms : old.InAngularRooms := by
    obtain ⟨p, weight, h⟩ := rooms
    exact ⟨p, (le_max_left _ _).trans weight, h⟩
  have oldCarried : V.carrier.Carries old :=
    ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  have reply := S.reply a index on ι old oldRooms oldCarried
    (fun e i => originalContourSeed (R := (S.working a).member (index e)) (positive := positive)
      (T := (A.withItems ((S.working a).items (index e))).test i) (seed e i)) lifts δ positiveδ
  exact listReply_atSettledContour ((S.working a).select index) A _ seed _
    (fun e => shape (index e)) _ reply

#print axioms ListAnswers.reply_atSettledContour

end Hilbert16.CleanRoom.JointGrowth
