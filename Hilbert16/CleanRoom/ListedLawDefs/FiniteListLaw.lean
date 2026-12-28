import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CutoffFactorControl
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.RequestRooms.AngularRooms
/-! # Definitions of the law of a finite list

The definitions of `Hilbert16.CleanRoom.Calculus.FiniteListLaw`: requests with the demands of each member, working cuts,
joint estimates and replies of a list on one family, the background labels and rooms of the demands, the answered
requests of a list and the law of a finite list. They stand below the joint law (`Hilbert16.CleanRoom.JointLaw`); the
theorems about them stay in `Hilbert16.CleanRoom.Calculus.FiniteListLaw`.
Source: `03-separation.tex:78–205,1107–1115,1146–1162,1211–1254`;
`04-calculus.tex:34–77,90–158,223–241,280–313,407–429,663–713,1068–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- The finite demands of `S` at the numerical controls, the selected joins and the ordinary room of `Q`. The
ordinary domains which the evaluation of the demands reads belong to the demands.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77`. -/
def PacketRequest.withItems (Q S : PacketRequest m n k b) : PacketRequest m n k b :=
  { Q with
    labels := S.labels
    domainUses := S.domainUses
    derivatives := S.derivatives
    derivatives_sublist := S.derivatives_sublist
    transitions := S.transitions
    normalizations := S.normalizations
    ordinaryDomainRequirements := S.ordinaryDomainRequirements }

/-- The requests have the same labels, selected joins, uses, transitions, normalizations, named domains and ordinary room.
The numerical controls and the derivative words are free.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77`. -/
structure PacketRequest.SameItems (R R' : PacketRequest m n k b) : Prop where
  labels : R'.labels = R.labels
  retainedJoins : R'.retainedJoins = R.retainedJoins
  domainUses : R'.domainUses = R.domainUses
  transitions : R'.transitions = R.transitions
  normalizations : R'.normalizations = R.normalizations
  ordinary : R'.ordinary = R.ordinary
  ordinaryDomainRequirements : R'.ordinaryDomainRequirements = R.ordinaryDomainRequirements

variable {F : FlagSignature m k} {Q : PacketRequest m n k b} {ι : Type}

/-- A test reads the numerical controls and the ordinary room of its request. -/
def PacketTest.withItems (T : PacketTest F n b Q) (S : PacketRequest m n k b) : PacketTest F n b (Q.withItems S) :=
  { T with }

/-- A controlled family at other finite demands. -/
def ControlledPacketTests.withItems (A : ControlledPacketTests F b Q ι) (S : PacketRequest m n k b) :
    ControlledPacketTests F b (Q.withItems S) ι :=
  { A with test := fun i => (A.test i).withItems S }

end Hilbert16.Blueprint

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The families of a served chart as the families which packet data carry. The chart contains a far region, so
every saturated real sequence of the frame enters its real room.
Source: `02-flags.tex:33–71,597–617,659–697`; `04-calculus.tex:36–77,223–241,663–694`. -/
def ServedChart.carrier (V : ServedChart C) : FamilyCarrier C where
  room := V.chart.realDomain
  background := V.chart.realBackgroundFunction
  agrees x here common := realBackground_at V.background (V.lift x here) here common
  reached x S inside converges saturated scales _ := by
    have near : ∀ᶠ q in atTop, (fun j : Fin n => x q (Fin.castAdd k j)) ∈ V.chart.ordinaryDomain :=
      converges.eventually (V.chart.ordinaryDomain_open.mem_nhds V.chart.ordinary_contains)
    filter_upwards [near, saturated_farFree saturated V.level] with q ordinary far
    refine (V.chart.real_domain_product _).mpr ⟨ordinary, V.region ?_⟩
    have free : (fun j => x q (Fin.natAdd n j)) = fun l => S.scale q (F.freeNode l) := by
      funext l
      rw [scales q]
      exact ((C.realScale_identity _ (inside q) _).trans
        (Hilbert16.EliminationCharts.packet_real_free_scale C (inside q) l)).symm
    rw [free]
    exact far
  sidePower := V.power
  side_room := V.room

end Hilbert16.CleanRoom

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {ι : Type}

/-- A finite request of a list. The numerical controls, the selected joins and the ordinary room are common. Every
member has its own finite demands. The demands of `controls` are not read.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77`. -/
structure ListRequest (m n k v : ℕ) (b : Space n) where
  controls : PacketRequest m n k b
  items : Fin v → PacketRequest m n k b

namespace ListRequest

/-- The request of one member. -/
def member (W : ListRequest m n k v b) (e : Fin v) : PacketRequest m n k b := W.controls.withItems (W.items e)

/-- The request of the listed members. -/
def select {u : ℕ} (W : ListRequest m n k v b) (index : Fin u → Fin v) : ListRequest m n k u b :=
  ⟨W.controls, fun e => W.items (index e)⟩

end ListRequest

/-- The finite truncations of the transitions of a request, for one scalar and for the backgrounds of its frame. They
are chosen before every family. The request contains the uses of all retained children on the fringe of their parent.
Source: `03-separation.tex:91–98,132–147`; `04-calculus.tex:46–57,141–158,280–304`. -/
structure WorkingCuts (K : PacketCore Tag F n b) (W : PacketRequest m n k b) where
  truncation : ∀ t ∈ W.transitions, PrefixTruncation K.tree t.sign t.band t.prefixValues t.budget
  truncation_terms : ∀ t ht, ∀ a ∈ (truncation t ht).terms, a < max 0 t.budget + 1
  child_use : ∀ t ht a, a ∈ (truncation t ht).terms →
    ({ sign := t.sign, label := PacketLabel.child t.band t.prefixValues a, backgroundNode := none,
       owner := t.band, region := .fringe } : PacketDomainUse m) ∈ W.domainUses
  backgroundTruncation : ∀ l sign j t, t ∈ W.transitions → t.Matches sign j 0 →
    PrefixTruncation (K.backgroundAtlas l).tree sign j 0 t.budget
  backgroundTruncation_terms : ∀ l sign j t ht matchAt,
    ∀ a ∈ (backgroundTruncation l sign j t ht matchAt).terms, a < max 0 t.budget + 1
  background_child_use : ∀ l sign j t ht matchAt a, a ∈ (backgroundTruncation l sign j t ht matchAt).terms →
    ({ sign := sign, label := PacketLabel.child j 0 a, backgroundNode := some l, owner := j,
       region := .fringe } : PacketDomainUse m) ∈ W.domainUses

section Losses

variable {K K' : PacketCore Tag F n b} {Q S S' : PacketRequest m n k b} {A : ControlledPacketTests F b Q ι}
  {E : ∀ i, PacketEvaluation K ((A.withItems S).test i)} {E' : ∀ i, PacketEvaluation K' ((A.withItems S').test i)}

/-- The factors of one scalar at an active source of another one on the same family, each at its own demands. The cost
and the join band are those of the source. At equal demands this is `NumericalCrossLossAt`.
Source: `03-separation.tex:174–204`; `04-calculus.tex:407–429`. -/
def CrossLossBetween (B : DifferentiatedPacketBounds (A.withItems S) E) (B' : DifferentiatedPacketBounds (A.withItems S') E')
    (src : PacketSourceIndex B'.toUniformPacketBounds) (H : RateThreshold m) (ε c w : ℝ) : Prop :=
  (src.term.mechanism.joinIndex = none → ∀ z ∈ src.active, H.Ready (A.test src.member).path z.re →
    NumericalLossFactorsAt B.toUniformPacketBounds B.fixedSourceLossData ε c src.member src.sign src.band z
      (src.term.cost z)) ∧
  ∀ j, src.term.mechanism.joinIndex = some j → ∀ z ∈ src.active, H.Ready (A.test src.member).path z.re →
    NumericalJoinLossFactorsAt B.toUniformPacketBounds B.fixedSourceLossData ε c w src.member src.sign j z

end Losses

/-- A threshold whose comparisons are named by those of a family threshold which reads rates and gaps only reads rates
and gaps only. -/
theorem commonFar_of_names {R R' : PacketRequest m n k b} {ι' : Type} {A : ControlledPacketTests F b R ι}
    {A' : ControlledPacketTests F b R' ι'} {H : RateThreshold m} (rates : CommonFar A A.threshold)
    (names : ∀ d ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1) : CommonFar A' H := fun d held => by
  obtain ⟨t, member, same⟩ := names d held
  rw [same]
  exact rates t member

/-- Joint estimates of a list on one controlled family, evaluated on this very family. Every member has the
differentiated bounds of its own demands. One threshold readies all members, one join weight is paid by the reserve
of every join source, the losses of each member at the sources of every member use the rate and gap inequalities of the
family alone, and every safe interval contains one column which is safe for all members. The thresholds of the bounds
of the members read rates and gaps only, so they ask no anchor clock. Every member has only cutoff sources, and past the threshold of the list its factors at points at or below a side are affine in the scales and
entering constants there.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,149–158,407–429`. -/
structure OwnEstimates (W : ListRequest m n k v b) (A : ControlledPacketTests F b W.controls ι)
    (L : Fin v → FrameAtom C) where
  evaluation : ∀ e i, PacketEvaluation (L e).core ((A.withItems (W.items e)).test i)
  bounds : ∀ e, DifferentiatedPacketBounds (A.withItems (W.items e)) (evaluation e)
  threshold : RateThreshold m
  threshold_expressions : ∀ d ∈ threshold.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1
  bounds_ready : ∀ e i u, threshold.Ready (A.test i).path u → (bounds e).threshold.Ready (A.test i).path u
  bounds_rates : ∀ e, CommonFar A (bounds e).threshold
  joinWeight : ℝ
  joinWeight_nonnegative : 0 ≤ joinWeight
  join_room : ∀ e (src : PacketSourceIndex (bounds e).toUniformPacketBounds) j,
    src.term.mechanism.joinIndex = some j →
      joinWeight * (A.test src.member).geometry.constant * (A.test src.member).geometry.epsilon j ≤
        (bounds e).joinReserve * (src.term.precision * src.term.costLower)
  own_losses : ∀ e, NumericalSourceLossesOn (evaluation e) (bounds e)
  cross_losses : ∀ ε : ℝ, 0 < ε → ∃ (c : ℝ) (H : RateThreshold m), 0 ≤ c ∧ CommonFar A H ∧
    ∀ e e' (src : PacketSourceIndex (bounds e').toUniformPacketBounds), CrossLossBetween (bounds e) (bounds e') src
      ⟨(bounds e).threshold.comparisons ++ (bounds e').threshold.comparisons ++ H.comparisons⟩ ε c joinWeight
  safe_columns : ∀ i a, (A.test i).geometry.commonStart < a →
    (∀ u ∈ Icc a (a + W.controls.safeIntervalLength), threshold.Ready (A.test i).path u) →
    ∃ u ∈ Icc a (a + W.controls.safeIntervalLength),
      ∀ e, SafeColumn (evaluation e i) (bounds e).threshold (bounds e).constant u
  cutoff_sources : ∀ e (src : PacketSourceIndex (bounds e).toUniformPacketBounds), src.term.mechanism.joinIndex = none
  cutoff_control : ∀ e, CutoffFactorControl (A.withItems (W.items e)) (bounds e) threshold

/-- The reply of an answered request on one controlled family: joint estimates at the marks and with the cutoffs of
the given determinations, with the chosen truncations and the fixed growth constants. Past a common far threshold,
every time after the common start whose column window, with the collar window constant of the request, has good real
inputs band by band (`GoodWindows`) within the safe interval length of it is a safe column of each member, at the
threshold and the constant of its own bounds: there the member has no exceptional growth, on the line and in the
entering collars of the window.
Source: `03-separation.tex:78–205`; `04-calculus.tex:46–77,95–134,407–429,1077–1087`. -/
def ListReply (W : ListRequest m n k v b) (A : ControlledPacketTests F b W.controls ι) (L : Fin v → FrameAtom C)
    (cuts : ∀ e, WorkingCuts (L e).core (W.member e))
    (seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i))
    (G : Fin v → PacketRequest m n k b → ℝ) (Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))) :
    Prop :=
  ∃ J : OwnEstimates W A L,
    (∀ e i, (J.evaluation e i).lift = (seed e i).lift) ∧
    (∀ e i c word z, z ∈ (J.evaluation e i).cutoffDomain c → z ∈ (seed e i).cutoffDomain c →
      ((J.evaluation e i).cutoff c).jet word z = ((seed e i).cutoff c).jet word z) ∧
    (∀ e t ht, ((J.bounds e).transition t ht).truncation = (cuts e).truncation t ht) ∧
    (∀ e l sign j t ht matchAt, ((J.bounds e).background_transition l sign j t ht matchAt).truncation =
      (cuts e).backgroundTruncation l sign j t ht matchAt) ∧
    (∀ e Q, Q.Refines (W.member e) → PacketLabelGrowth (A.withItems (W.items e)) (J.evaluation e) Q (G e Q)) ∧
    ∃ far : RateThreshold m, CommonFar A far ∧
      (∀ i z, ForwardTarget A far i z → J.threshold.Ready (A.test i).path z.re) ∧
      ∀ e i (u : ℝ), (A.test i).geometry.commonStart < u → ForwardTarget A far i u →
        GoodWindows (A.test i) W.controls.collarWindowConstant
          (Icc (u - W.controls.safeIntervalLength) (u + W.controls.safeIntervalLength))
          (packetRealSourcePath (A.test i)) (Good (seed e i).lift) u →
        SafeColumn (J.evaluation e i) (J.bounds e).threshold (J.bounds e).constant u

export Hilbert16.Blueprint (NewBackgroundLabel BackgroundRoomFits)

/-- The closed room of a request lies in each of its named requirements which is a neighbourhood of the ordinary point.
Source: `03-separation.tex:91–98`; `04-calculus.tex:46–57`. -/
def RoomInRequirements (R : PacketRequest m n k b) : Prop :=
  ∀ U ∈ R.ordinaryDomainRequirements, U ∈ nhds (complexify b) → closure R.ordinary.larger ⊆ U

/-- The answered requests of a list with fixed growth constants over the served chart of its frame. A request is
answered for some members of the list, and then for all parts of them.
* Every finite request is paid by one which is answered for the whole list at common demands, with the same selected
  joins and with their ceilings and transitions. The finite request comes first: one positive ceiling of the angles is
  fixed with its items (labels, selected joins, uses, transitions, normalizations, named domains, ordinary room), before
  its derivative words and orders (`03-separation.tex:142–147,1211–1218`; `04-calculus.tex:513–534`); then for every
  request with these items, after its derivative words and orders, one room is fixed (the ordinary neighbourhoods may
  depend on the finite request, `04-calculus.tex:34–37`) and a bound of the orders of the answers, which serve every
  request differing from it only in its angles, side weight and backstep whose retained joins have their angles below
  the ceiling.
  What is answered then depends, before the ceiling, only on the data before the ceiling: the answers of these
  requests agree with one request apart from their angles, side weights and backsteps.
* Every later request on an answered one is answered for the same members, by a later extension at the demands of each
  member, with the joins of the later request. If the later ordinary room fits the new demands of each member, then
  this room is kept and fits the new answer.
* The room of an answer lies in the ordinary domains which the evaluation of the demands of its members reads, also in
  the domains of the coefficients, in their own background atlases, of the terminal background labels which the
  demands may use (`03-separation.tex:91–105`; the record's fit `Hilbert16.Blueprint.OrdinaryRoomFits` leaves these
  out), and in every named requirement of a member which is a neighbourhood of the ordinary point; its real points lie in
  the ordinary domains of the members.
* The truncations of the members of every answer are the canonical ones: at a transition with budget `M` they keep the
  children of its prefix below `max 0 M + 1` (`sourcePrefixTruncation`, `03-separation.tex:62–76,132–147`).
* Each answer fixes its good real inputs by finitely many real sweeps of the chart with lattices and owner bands
  (`GoodSweeps`): at a detuning a column is good when every sweep is safe there, and a time on the entering window of a
  band when the sweeps owned by that band are safe there. The sweeps of an answer carry their own neighbourhood of the
  ordinary point and number of jets, fixed after the request; every slow real curve over a tuned free path in that
  neighbourhood meets the good inputs in each real interval far along the path (`03-separation.tex:155–160`,
  `ListAnswers.columns`). The replies hold at every detuning, since the source chooses the detuning after the finite
  family.
* The members of an answer have their joint reply on every controlled family of the answer which the chart carries in
  the angular rooms, also with repetitions. The members have common lifts in the bands. Their cutoffs may have
  different determinations: a scalar which is read at two determinations of its cutoffs is repeated.
Source: `03-separation.tex:91–112,132–172,187–205,1107–1115,1146–1162,1211–1254`;
`04-calculus.tex:34–77,95–134,223–241,280–313,407–429,1068–1105`. -/
structure ListAnswers (V : ServedChart C) (L : Fin v → FrameAtom C)
    (G : Fin v → PacketRequest m n k b → ℝ) where
  Answer : Type
  working : Answer → ListRequest m n k v b
  On : Answer → Set (Fin v) → Prop
  on_subset : ∀ a P P', P' ⊆ P → On a P → On a P'
  cuts : ∀ a e, On a {e} → WorkingCuts (L e).core ((working a).member e)
  /-- The truncations of every answer keep the children of the canonical ones. -/
  cuts_canonical : ∀ a e (on : On a {e}) t ht, ((cuts a e on).truncation t ht).terms =
    (sourcePrefixTruncation (L e).core.tree t.sign t.band t.prefixValues t.budget).terms
  ordinary : ∀ a e, On a {e} → ∀ t : Space n, (fun j => (t j : ℂ)) ∈ (working a).controls.ordinary.larger →
    t ∈ (L e).core.ordinaryDomain
  fits : ∀ a e, On a {e} → OrdinaryRoomFits (L e).core (PacketRequest.empty (working a).controls.ordinary)
    { (working a).member e with ordinaryDomainRequirements := [] } ∧
    BackgroundRoomFits (L e).core (PacketRequest.empty (working a).controls.ordinary) ((working a).member e) ∧
    RoomInRequirements ((working a).member e)
  initial : ∀ R : PacketRequest m n k b, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
    ∀ Rw : PacketRequest m n k b, R.SameItems Rw → ∃ room : Set (ComplexSpace n), IsOpen room ∧
    complexify b ∈ room ∧ ∃ bound : ℕ, ∃ W₀ : PacketRequest m n k b,
      ∀ R', Rw.SameBeforeCeiling R' → (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ ceiling j) →
        ∃ a W, On a univ ∧ (∀ e, (working a).member e = W) ∧ LaterRequestExtension R' W ∧
          W.retainedJoins = R'.retainedJoins ∧ room ⊆ W.ordinary.larger ∧ W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧
          W₀.SameBeforeCeiling W
  later : ∀ a P (R : ListRequest m n k v b), P.Nonempty → On a P →
    (∀ e ∈ P, LaterRequestExtension ((working a).member e) (R.member e)) → ∃ a', On a' P ∧
      (∀ e ∈ P, PaysFiniteRequest (R.member e) ((working a').member e) ∧
        LaterRequestExtension ((working a).member e) ((working a').member e)) ∧
      (working a').controls.retainedJoins = R.controls.retainedJoins ∧
      ((∀ e ∈ P, OrdinaryRoomFits (L e).core (((working a).member e).withRoom R.controls.ordinary) (R.member e)) →
        R.controls.ordinary.larger ⊆ (working a').controls.ordinary.larger ∧
        ∀ e ∈ P, OrdinaryRoomFits (L e).core (((working a).member e).withRoom R.controls.ordinary)
          ((working a').member e))
  /-- The later answers of an answer without retained joins: for the items of a later request and a bound of its
  orders, one bound of the orders of the answers of the later requests with these items (the items of their members)
  and these selected joins, and with orders at most the bound; their rooms are free. Constants may depend on the finite
  request; before a join the orders of the later requests are not kept, so the answers bound them through those of
  the requests and their items.
  Source: `03-separation.tex:91–112,132–147,191–204`; `04-calculus.tex:34–77,494–537`. -/
  later_bounded : ∀ a P, P.Nonempty → On a P → (working a).controls.retainedJoins = ∅ →
    ∀ (R₀ : ListRequest m n k v b) (T : ℕ), ∃ bound : ℕ,
    ∀ R : ListRequest m n k v b, R.controls.retainedJoins = R₀.controls.retainedJoins →
      (∀ e ∈ P, R.items e = R₀.items e) → R.controls.jetOrder ≤ T → R.controls.taylorOrder ≤ T →
      (∀ e ∈ P, LaterRequestExtension ((working a).member e) (R.member e)) → ∃ a', On a' P ∧
      (∀ e ∈ P, PaysFiniteRequest (R.member e) ((working a').member e) ∧
        LaterRequestExtension ((working a).member e) ((working a').member e)) ∧
      (working a').controls.retainedJoins = R.controls.retainedJoins ∧
      ((∀ e ∈ P, OrdinaryRoomFits (L e).core (((working a).member e).withRoom R.controls.ordinary) (R.member e)) →
        R.controls.ordinary.larger ⊆ (working a').controls.ordinary.larger ∧
        ∀ e ∈ P, OrdinaryRoomFits (L e).core (((working a).member e).withRoom R.controls.ordinary)
          ((working a').member e)) ∧
      (working a').controls.jetOrder ≤ bound ∧ (working a').controls.taylorOrder ≤ bound
  /-- The good real inputs of every answer, carried by finitely many sweeps of the chart. -/
  good : Answer → GoodSweeps V.chart
  reply : ∀ a {u : ℕ} (index : Fin (u + 1) → Fin v) (on : On a (range index)) (ι : Type)
    (A : ControlledPacketTests F b (working a).controls ι), A.InAngularRooms → V.carrier.Carries A →
    ∀ seed : ∀ e i, PacketFlagEvaluation (L (index e)).core ((A.withItems ((working a).items (index e))).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
      ListReply ((working a).select index) A (fun e => L (index e))
        (fun e => cuts a (index e) (on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on)) seed
        (fun e => G (index e)) (fun _ => (good a).sets δ)

/-- The law of a finite list over a served chart of its frame. The chart serves every finite request in one
neighbourhood of the ordinary point. The terminal raw functions of the backgrounds and of the members are ordinary
coefficients, which are read at any mark. In the bands the frame and every member are read at the marks of the free
paths, whatever the marks of an evaluation are. The answers of the list read the chart alone. The germs of every member are
determined by one finite number of real jets, which is fixed with the chart. The chart, the neighbourhood and this
number belong to the frame: all lists over the frame are answered over them. The real room of every member lies in
that of the frame.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`;
`04-calculus.tex:34–77,90–158,223–241,407–429,663–713,1068–1105`. -/
structure FiniteListLaw (V : ServedChart C) (near : Set (ComplexSpace n)) (order : ℕ) (L : Fin v → FrameAtom C) :
    Prop where
  service : RoomService V near
  background_marks : ∀ l, TerminalMarksFree (C.backgroundAtlas l)
  marks : ∀ e, TerminalMarksFree (L e).core.toPacketAtlas
  reads : ReadsAtMarks V.carrier V.mark C ∧ ∀ e, ReadsAtMarks V.carrier V.mark (L e).core
  coherent : ∀ e, ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (L e).core R,
    PacketCoherence (L e).core order plan
  answered : ∃ G : Fin v → PacketRequest m n k b → ℝ,
    (∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) ∧ Nonempty (ListAnswers V L G)
  inside : ∀ e, (L e).core.realDomain ⊆ C.realDomain
  /-- The tree of every member is pruned at its zero prefixes: a zero prefix with a child is reachable, so the inserted
  zero packets are the member's own raws. Source: `04-calculus.tex:494–499,571–573`. -/
  zero_pruned : ∀ e, ZeroPrefixPruned (L e).core

end Hilbert16.CleanRoom.JointGrowth
